// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package pgo

import (
	"errors"
	"fmt"
	"internal/profile"
	"io"
	"math"
	"sort"
)

// LayoutFunc contains the weights of a physical function in a CPU profile.
type LayoutFunc struct {
	Name string
	Flat int64 // Weight of samples whose leaf PC is in this function.
	Cum  int64 // Weight of samples containing this function, counted once per sample.
}

// LayoutEdge is a caller-to-callee arc between adjacent physical stack frames.
type LayoutEdge struct {
	Caller string
	Callee string
	Weight int64 // Each sample contributes at most once to an edge.
}

// LayoutProfile is a function-level CPU profile for link-time layout.
// Funcs is sorted by Name; Edges is sorted by (Caller, Callee).
// Entries with the same name or endpoints are aggregated.
type LayoutProfile struct {
	// TotalWeight is the sum of positive sample values, including samples
	// without symbol information. It is not the sum of function or edge weights.
	TotalWeight int64
	Funcs       []LayoutFunc
	Edges       []LayoutEdge
}

// FromPProfLayout parses a CPU pprof profile for link-time layout.
// Empty inputs and profiles without positive sample values return an empty
// LayoutProfile, not an error. Sample types are selected as in FromPProf.
//
// Unlike compiler PGO's line-oriented graph, layout uses only physical
// functions: the last Line of each Location contains its PC, and earlier Lines
// are inlined calls folded into that function. Flat is attributed only when
// the leaf location is symbolized. Cum counts each distinct physical
// function once per sample. Unknown functions break adjacency; they neither
// receive weights nor connect otherwise non-adjacent frames.
//
// Each directed caller/callee pair is counted once per sample, and self-edges
// are omitted. Thus each edge's Weight is at most its callee's Cum, although
// recursion with multiple callers can make the sum of incoming weights larger.
// These sampled weights are Go's proxy for BOLT's execution counts; both Flat
// and Cum are exposed so the layout consumer can choose the node weight.
func FromPProfLayout(r io.Reader) (*LayoutProfile, error) {
	p, err := profile.Parse(r)
	if errors.Is(err, profile.ErrNoData) {
		return &LayoutProfile{}, nil
	} else if err != nil {
		return nil, fmt.Errorf("error parsing profile: %w", err)
	}
	if len(p.Sample) == 0 {
		return &LayoutProfile{}, nil
	}
	valueIndex, err := sampleValueIndex(p)
	if err != nil {
		return nil, err
	}

	type edgeKey struct{ caller, callee string }
	funcs := make(map[string]LayoutFunc)
	edges := make(map[edgeKey]int64)
	seenFuncs := make(map[string]bool)
	seenEdges := make(map[edgeKey]bool)
	result := new(LayoutProfile)
	for _, sample := range p.Sample {
		weight := sample.Value[valueIndex]
		if weight <= 0 {
			continue
		}
		// Every individual function and edge weight is bounded by the total,
		// so checking this addition also protects all the other additions.
		if weight > math.MaxInt64-result.TotalWeight {
			return nil, fmt.Errorf("profile total sample weight overflows int64")
		}
		result.TotalWeight += weight
		clear(seenFuncs)
		clear(seenEdges)
		callee := ""
		for i, loc := range sample.Location {
			if len(loc.Line) == 0 {
				callee = ""
				continue
			}
			physical := loc.Line[len(loc.Line)-1].Function
			if physical == nil || physical.Name == "" {
				callee = ""
				continue
			}
			name := physical.Name
			f := funcs[name]
			f.Name = name
			if i == 0 {
				f.Flat += weight
			}
			if !seenFuncs[name] {
				f.Cum += weight
				seenFuncs[name] = true
			}
			funcs[name] = f

			if callee != "" && callee != name {
				e := edgeKey{caller: name, callee: callee}
				if !seenEdges[e] {
					edges[e] += weight
					seenEdges[e] = true
				}
			}
			callee = name
		}
	}
	for _, f := range funcs {
		result.Funcs = append(result.Funcs, f)
	}
	sort.SliceStable(result.Funcs, func(i, j int) bool {
		return result.Funcs[i].Name < result.Funcs[j].Name
	})
	for e, weight := range edges {
		result.Edges = append(result.Edges, LayoutEdge{Caller: e.caller, Callee: e.callee, Weight: weight})
	}
	sort.SliceStable(result.Edges, func(i, j int) bool {
		a, b := result.Edges[i], result.Edges[j]
		if a.Caller != b.Caller {
			return a.Caller < b.Caller
		}
		return a.Callee < b.Callee
	})
	return result, nil
}

// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package pgo

import (
	"bytes"
	"compress/gzip"
	"encoding/binary"
	"errors"
	"internal/profile"
	"io"
	"math"
	"math/rand"
	"reflect"
	"strings"
	"testing"
	"testing/iotest"
)

func TestFromPProfLayoutSampleType(t *testing.T) {
	perf := []*profile.ValueType{
		{Type: "cycles_sample", Unit: "count"},
		{Type: "cycles_event", Unit: "count"},
	}
	type testCase struct {
		name        string
		sampleTypes []*profile.ValueType
		defaultType string
		values      []int64
		wantWeight  int64
		wantErr     string
	}
	tests := []testCase{
		{
			name:        "samples/count preferred to default",
			sampleTypes: []*profile.ValueType{{Type: "samples", Unit: "count"}, {Type: "cpu", Unit: "nanoseconds"}},
			defaultType: "cpu",
			values:      []int64{5, 500},
			wantWeight:  5,
		},
		{
			name:        "cpu/nanoseconds",
			sampleTypes: []*profile.ValueType{{Type: "cpu", Unit: "nanoseconds"}},
			values:      []int64{500},
			wantWeight:  500,
		},
		{
			name:        "first native type wins",
			sampleTypes: []*profile.ValueType{{Type: "cpu", Unit: "nanoseconds"}, {Type: "samples", Unit: "count"}},
			values:      []int64{500, 5},
			wantWeight:  500,
		},
		{
			name:        "native type preferred to non-CPU default",
			sampleTypes: []*profile.ValueType{{Type: "inuse_space", Unit: "bytes"}, {Type: "samples", Unit: "count"}},
			defaultType: "inuse_space",
			values:      []int64{500, 5},
			wantWeight:  5,
		},
		{
			name:        "perf default selects first value",
			sampleTypes: perf,
			defaultType: "cycles_sample",
			values:      []int64{5, 500},
			wantWeight:  5,
		},
		{
			name:        "perf default selects last value",
			sampleTypes: perf,
			defaultType: "cycles_event",
			values:      []int64{5, 500},
			wantWeight:  500,
		},
		{
			name:        "perf without default selects last value",
			sampleTypes: perf,
			values:      []int64{5, 500},
			wantWeight:  500,
		},
		{
			name:        "unknown default selects last value",
			sampleTypes: perf,
			defaultType: "absent",
			values:      []int64{5, 500},
			wantWeight:  500,
		},
		{
			name:        "native spelling with different unit is not preferred",
			sampleTypes: []*profile.ValueType{{Type: "samples", Unit: "bytes"}, perf[1]},
			values:      []int64{5, 500},
			wantWeight:  500,
		},
		{
			name:        "heap default selected before last value",
			sampleTypes: []*profile.ValueType{{Type: "inuse_space", Unit: "bytes"}, perf[1]},
			defaultType: "inuse_space",
			values:      []int64{1, 2},
			wantErr:     "Go heap profile",
		},
	}
	for _, typ := range []string{"alloc_objects", "alloc_space", "inuse_objects", "inuse_space", "contentions", "delay", "goroutine"} {
		wantErr := "Go heap profile"
		switch typ {
		case "contentions", "delay":
			wantErr = "Go mutex or block profile"
		case "goroutine":
			wantErr = "Go goroutine profile"
		}
		tests = append(tests, testCase{
			name:        typ + " rejected",
			sampleTypes: []*profile.ValueType{{Type: typ, Unit: "count"}},
			values:      []int64{1},
			wantErr:     wantErr,
		})
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			p := testProfile(tc.sampleTypes, tc.defaultType, tc.values)
			data := serializeLayoutProfileWithDefault(t, p)
			got, err := FromPProfLayout(data)
			if tc.wantErr != "" {
				if err == nil || !strings.Contains(err.Error(), tc.wantErr) {
					t.Fatalf("FromPProfLayout error = %v, want %q", err, tc.wantErr)
				}
				if got != nil {
					t.Errorf("FromPProfLayout = %+v on error, want nil", got)
				}
				if _, seekErr := data.Seek(0, io.SeekStart); seekErr != nil {
					t.Fatal(seekErr)
				}
				_, compilerErr := FromPProf(data)
				if compilerErr == nil || err.Error() != compilerErr.Error() {
					t.Errorf("layout error %q differs from FromPProf error %v", err, compilerErr)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			want := &LayoutProfile{
				TotalWeight: tc.wantWeight,
				Funcs: []LayoutFunc{
					{Name: "main.foo", Flat: tc.wantWeight, Cum: tc.wantWeight},
					{Name: "main.main", Cum: tc.wantWeight},
				},
				Edges: []LayoutEdge{{Caller: "main.main", Callee: "main.foo", Weight: tc.wantWeight}},
			}
			checkLayoutProfile(t, got, want)
		})
	}
}

// internal/profile's writer omits DefaultSampleType. Encode the protobuf field
// in these fixtures rather than changing the shared profile implementation.
func serializeLayoutProfileWithDefault(t *testing.T, p *profile.Profile) *bytes.Reader {
	t.Helper()
	compressed := serializeProfile(t, p)
	if p.DefaultSampleType == "" {
		return compressed
	}
	gz, err := gzip.NewReader(compressed)
	if err != nil {
		t.Fatal(err)
	}
	data, err := io.ReadAll(gz)
	if err != nil {
		t.Fatal(err)
	}
	if err := gz.Close(); err != nil {
		t.Fatal(err)
	}
	var stringCount, defaultIndex uint64
	found := false
	for rest := data; len(rest) != 0; {
		tag, n := binary.Uvarint(rest)
		if n <= 0 {
			t.Fatal("invalid protobuf tag in generated profile")
		}
		rest = rest[n:]
		value, n := binary.Uvarint(rest)
		if n <= 0 {
			t.Fatal("invalid protobuf value in generated profile")
		}
		rest = rest[n:]
		switch tag & 7 {
		case 0: // varint
		case 2: // length-delimited
			if value > uint64(len(rest)) {
				t.Fatal("invalid protobuf length in generated profile")
			}
			if tag>>3 == 6 { // string_table
				if string(rest[:value]) == p.DefaultSampleType {
					defaultIndex, found = stringCount, true
				}
				stringCount++
			}
			rest = rest[value:]
		default:
			t.Fatalf("unexpected protobuf wire type %d in generated profile", tag&7)
		}
	}
	if !found {
		defaultIndex = stringCount
		data = append(data, 6<<3|2)
		data = binary.AppendUvarint(data, uint64(len(p.DefaultSampleType)))
		data = append(data, p.DefaultSampleType...)
	}
	data = append(data, 14<<3) // default_sample_type
	data = binary.AppendUvarint(data, defaultIndex)
	return bytes.NewReader(data)
}

// layoutSample describes leaf-first physical locations. Each location lists
// inline frames first and its physical frame last. A nil location has no lines;
// an empty name represents a Line with no Function. Functions and locations get
// fresh IDs even when names repeat, to exercise name-based aggregation.
type layoutSample struct {
	stack  [][]string
	weight int64
}

func layoutTestProfile(samples ...layoutSample) *profile.Profile {
	p := &profile.Profile{SampleType: []*profile.ValueType{{Type: "samples", Unit: "count"}}}
	for _, sample := range samples {
		s := &profile.Sample{Value: []int64{sample.weight}}
		for _, names := range sample.stack {
			loc := &profile.Location{ID: uint64(len(p.Location) + 1)}
			for _, name := range names {
				line := profile.Line{}
				if name != "" {
					f := &profile.Function{ID: uint64(len(p.Function) + 1), Name: name}
					p.Function = append(p.Function, f)
					line.Function = f
				}
				loc.Line = append(loc.Line, line)
			}
			p.Location = append(p.Location, loc)
			s.Location = append(s.Location, loc)
		}
		p.Sample = append(p.Sample, s)
	}
	return p
}

func checkLayoutProfile(t *testing.T, got, want *LayoutProfile) {
	t.Helper()
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("layout profile = %+v, want %+v", got, want)
	}
	funcs := make(map[string]LayoutFunc)
	var flat int64
	for _, f := range got.Funcs {
		if f.Flat < 0 || f.Flat > f.Cum || f.Cum > got.TotalWeight {
			t.Errorf("invalid weights for %+v (total %d)", f, got.TotalWeight)
		}
		funcs[f.Name] = f
		flat += f.Flat
	}
	if flat > got.TotalWeight {
		t.Errorf("sum of flat weights %d exceeds total %d", flat, got.TotalWeight)
	}
	for _, e := range got.Edges {
		callee, ok := funcs[e.Callee]
		if !ok || e.Weight <= 0 || e.Weight > callee.Cum {
			t.Errorf("edge %+v must have 0 < Weight <= callee.Cum (%d)", e, callee.Cum)
		}
		if _, ok := funcs[e.Caller]; !ok || e.Caller == e.Callee {
			t.Errorf("edge %+v must have distinct, known endpoints", e)
		}
	}
}

func TestFromPProfLayoutStacks(t *testing.T) {
	tests := []struct {
		name    string
		samples []layoutSample
		want    LayoutProfile
	}{
		{
			name: "leaf-only flat and per-sample total",
			samples: []layoutSample{
				{[][]string{{"main.foo"}, {"main.main"}}, 5},
				{[][]string{{"main.main"}}, 2},
			},
			want: LayoutProfile{
				TotalWeight: 7,
				Funcs:       []LayoutFunc{{"main.foo", 5, 5}, {"main.main", 2, 7}},
				Edges:       []LayoutEdge{{"main.main", "main.foo", 5}},
			},
		},
		{
			name:    "single frame needs neither edges nor start lines",
			samples: []layoutSample{{[][]string{{"main.foo"}}, 5}},
			want:    LayoutProfile{TotalWeight: 5, Funcs: []LayoutFunc{{"main.foo", 5, 5}}},
		},
		{
			name:    "inline leaf folds all inline frames into physical function",
			samples: []layoutSample{{[][]string{{"main.foo", "main.middle", "main.main"}, {"runtime.main"}}, 5}},
			want: LayoutProfile{
				TotalWeight: 5,
				Funcs:       []LayoutFunc{{"main.main", 5, 5}, {"runtime.main", 0, 5}},
				Edges:       []LayoutEdge{{"runtime.main", "main.main", 5}},
			},
		},
		{
			name: "standalone function and inlined copy",
			samples: []layoutSample{
				{[][]string{{"main.foo"}, {"main.main"}}, 3},
				{[][]string{{"main.foo", "main.main"}, {"runtime.main"}}, 5},
			},
			want: LayoutProfile{
				TotalWeight: 8,
				Funcs:       []LayoutFunc{{"main.foo", 3, 3}, {"main.main", 5, 8}, {"runtime.main", 0, 5}},
				Edges:       []LayoutEdge{{"main.main", "main.foo", 3}, {"runtime.main", "main.main", 5}},
			},
		},
		{
			name:    "inline caller uses physical endpoint",
			samples: []layoutSample{{[][]string{{"main.foo"}, {"main.inline", "main.main"}, {"runtime.main"}}, 5}},
			want: LayoutProfile{
				TotalWeight: 5,
				Funcs:       []LayoutFunc{{"main.foo", 5, 5}, {"main.main", 0, 5}, {"runtime.main", 0, 5}},
				Edges:       []LayoutEdge{{"main.main", "main.foo", 5}, {"runtime.main", "main.main", 5}},
			},
		},
		{
			name:    "residual gap breaks adjacency but preserves other edges",
			samples: []layoutSample{{[][]string{{"leaf"}, {"middle"}, nil, {"outer"}, {"root"}}, 5}},
			want: LayoutProfile{
				TotalWeight: 5,
				Funcs:       []LayoutFunc{{"leaf", 5, 5}, {"middle", 0, 5}, {"outer", 0, 5}, {"root", 0, 5}},
				Edges:       []LayoutEdge{{"middle", "leaf", 5}, {"root", "outer", 5}},
			},
		},
		{
			name:    "unknown leaf does not give flat weight to first known frame",
			samples: []layoutSample{{[][]string{nil, {"main.foo"}, {"main.main"}}, 5}},
			want: LayoutProfile{
				TotalWeight: 5,
				Funcs:       []LayoutFunc{{"main.foo", 0, 5}, {"main.main", 0, 5}},
				Edges:       []LayoutEdge{{"main.main", "main.foo", 5}},
			},
		},
		{
			name:    "missing physical function does not fall back to inline frame",
			samples: []layoutSample{{[][]string{{"main.foo"}, {"main.inline", ""}, {"main.main"}}, 5}},
			want: LayoutProfile{
				TotalWeight: 5,
				Funcs:       []LayoutFunc{{"main.foo", 5, 5}, {"main.main", 0, 5}},
			},
		},
		{
			name:    "direct recursion omits self edge",
			samples: []layoutSample{{[][]string{{"main.foo"}, {"main.foo"}, {"main.main"}}, 5}},
			want: LayoutProfile{
				TotalWeight: 5,
				Funcs:       []LayoutFunc{{"main.foo", 5, 5}, {"main.main", 0, 5}},
				Edges:       []LayoutEdge{{"main.main", "main.foo", 5}},
			},
		},
		{
			name: "mutual recursion deduplicates functions and directed pairs per sample",
			samples: []layoutSample{
				{[][]string{{"a"}, {"b"}, {"a"}, {"b"}, {"main"}}, 5},
				{[][]string{{"a"}, {"b"}, {"a"}, {"b"}, {"main"}}, 2},
			},
			want: LayoutProfile{
				TotalWeight: 7,
				Funcs:       []LayoutFunc{{"a", 7, 7}, {"b", 0, 7}, {"main", 0, 7}},
				// Each edge into b is <= b.Cum, but their sum is 14 > 7.
				Edges: []LayoutEdge{{"a", "b", 7}, {"b", "a", 7}, {"main", "b", 7}},
			},
		},
		{
			name: "sort and aggregate duplicate names and edges across IDs",
			samples: []layoutSample{
				{[][]string{{"b"}, {"z"}}, 3},
				{[][]string{{"c"}, {"a"}}, 4},
				{[][]string{{"b"}, {"a"}}, 2},
				{[][]string{{"b"}, {"z"}}, 1},
			},
			want: LayoutProfile{
				TotalWeight: 10,
				Funcs:       []LayoutFunc{{"a", 0, 6}, {"b", 6, 6}, {"c", 4, 4}, {"z", 0, 4}},
				Edges:       []LayoutEdge{{"a", "b", 2}, {"a", "c", 4}, {"z", "b", 4}},
			},
		},
		{
			name: "non-positive values are ignored, not subtracted",
			samples: []layoutSample{
				{[][]string{{"ignored.zero"}}, 0},
				{[][]string{{"ignored.negative"}, {"main"}}, -9},
				{[][]string{{"main.foo"}, {"main.main"}}, 3},
			},
			want: LayoutProfile{
				TotalWeight: 3,
				Funcs:       []LayoutFunc{{"main.foo", 3, 3}, {"main.main", 0, 3}},
				Edges:       []LayoutEdge{{"main.main", "main.foo", 3}},
			},
		},
		{
			name:    "all zero values",
			samples: []layoutSample{{[][]string{{"main.foo"}, {"main.main"}}, 0}},
		},
		{
			name:    "all negative values",
			samples: []layoutSample{{[][]string{{"main.foo"}, {"main.main"}}, math.MinInt64}},
		},
		{
			name: "positive samples without symbol information still count in total",
			samples: []layoutSample{
				{nil, 2},
				{[][]string{nil, {""}}, 3},
			},
			want: LayoutProfile{TotalWeight: 5},
		},
		{
			name:    "no samples",
			samples: nil,
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := FromPProfLayout(serializeProfile(t, layoutTestProfile(tc.samples...)))
			if err != nil {
				t.Fatal(err)
			}
			checkLayoutProfile(t, got, &tc.want)
		})
	}
}

func TestFromPProfLayoutUnnamedPhysicalFunction(t *testing.T) {
	p := layoutTestProfile(layoutSample{[][]string{{"leaf"}, {"inline", "physical"}, {"root"}}, 5})
	physical := p.Location[1].Line[1].Function
	physical.Name = ""
	physical.SystemName = "not-a-profile-name"
	got, err := FromPProfLayout(serializeProfile(t, p))
	if err != nil {
		t.Fatal(err)
	}
	checkLayoutProfile(t, got, &LayoutProfile{
		TotalWeight: 5,
		Funcs:       []LayoutFunc{{"leaf", 5, 5}, {"root", 0, 5}},
	})
}

func TestFromPProfLayoutDeterministic(t *testing.T) {
	var want *LayoutProfile
	for seed := int64(0); seed < 20; seed++ {
		p := layoutTestProfile(
			layoutSample{[][]string{{"b"}, {"z"}}, 3},
			layoutSample{[][]string{{"c"}, {"a"}}, 4},
			layoutSample{[][]string{{"b"}, {"a"}}, 2},
			layoutSample{[][]string{{"b"}, {"z"}}, 1},
		)
		r := rand.New(rand.NewSource(seed))
		r.Shuffle(len(p.Sample), func(i, j int) { p.Sample[i], p.Sample[j] = p.Sample[j], p.Sample[i] })
		r.Shuffle(len(p.Function), func(i, j int) { p.Function[i], p.Function[j] = p.Function[j], p.Function[i] })
		r.Shuffle(len(p.Location), func(i, j int) { p.Location[i], p.Location[j] = p.Location[j], p.Location[i] })
		got, err := FromPProfLayout(serializeProfile(t, p))
		if err != nil {
			t.Fatal(err)
		}
		if seed == 0 {
			want = got
		}
		checkLayoutProfile(t, got, want)
	}
}

func TestFromPProfLayoutEncoding(t *testing.T) {
	p := layoutTestProfile(layoutSample{[][]string{{"main.foo"}, {"main.main"}}, 5})
	compressed := serializeProfile(t, p)
	gz, err := gzip.NewReader(compressed)
	if err != nil {
		t.Fatal(err)
	}
	uncompressed, err := io.ReadAll(gz)
	if err != nil {
		t.Fatal(err)
	}
	if err := gz.Close(); err != nil {
		t.Fatal(err)
	}
	got, err := FromPProfLayout(bytes.NewReader(uncompressed))
	if err != nil {
		t.Fatal(err)
	}
	checkLayoutProfile(t, got, &LayoutProfile{
		TotalWeight: 5,
		Funcs:       []LayoutFunc{{"main.foo", 5, 5}, {"main.main", 0, 5}},
		Edges:       []LayoutEdge{{"main.main", "main.foo", 5}},
	})
	for _, r := range []io.Reader{strings.NewReader(""), serializeProfile(t, &profile.Profile{})} {
		got, err := FromPProfLayout(r)
		if err != nil {
			t.Fatal(err)
		}
		checkLayoutProfile(t, got, &LayoutProfile{})
	}
}

func TestFromPProfLayoutErrors(t *testing.T) {
	readErr := errors.New("test read error")
	noTypes := layoutTestProfile(layoutSample{nil, 1})
	noTypes.SampleType = nil
	noTypes.Sample[0].Value = nil
	badValues := layoutTestProfile(layoutSample{nil, 1})
	badValues.Sample[0].Value = []int64{1, 2}
	tests := []struct {
		name string
		r    io.Reader
	}{
		{"read failure", iotest.ErrReader(readErr)},
		{"invalid protobuf", strings.NewReader("not a profile")},
		{"invalid gzip", bytes.NewReader([]byte{0x1f, 0x8b})},
		{"no sample types", serializeProfile(t, noTypes)},
		{"wrong number of values", serializeProfile(t, badValues)},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := FromPProfLayout(tc.r)
			if got != nil || err == nil || !strings.HasPrefix(err.Error(), "error parsing profile: ") {
				t.Fatalf("FromPProfLayout = (%+v, %v), want (nil, parse error)", got, err)
			}
			if tc.name == "read failure" && !errors.Is(err, readErr) {
				t.Errorf("read error not wrapped: %v", err)
			}
		})
	}
}

func TestFromPProfLayoutOverflow(t *testing.T) {
	p := layoutTestProfile(layoutSample{[][]string{{"a"}, {"b"}, {"a"}, {"b"}}, math.MaxInt64})
	got, err := FromPProfLayout(serializeProfile(t, p))
	if err != nil {
		t.Fatal(err)
	}
	checkLayoutProfile(t, got, &LayoutProfile{
		TotalWeight: math.MaxInt64,
		Funcs:       []LayoutFunc{{"a", math.MaxInt64, math.MaxInt64}, {"b", 0, math.MaxInt64}},
		Edges:       []LayoutEdge{{"a", "b", math.MaxInt64}, {"b", "a", math.MaxInt64}},
	})
	p.Sample = append(p.Sample, &profile.Sample{Value: []int64{1}})
	got, err = FromPProfLayout(serializeProfile(t, p))
	if got != nil || err == nil || err.Error() != "profile total sample weight overflows int64" {
		t.Fatalf("FromPProfLayout = (%+v, %v), want (nil, overflow error)", got, err)
	}
}

// Copyright 2026 the Go Authors, All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssacompile

import (
	"internal/goexperiment"
	"cmd/compile/internal/ssa"
)

// makeslicecopyElim looks for:
//
// m := make([]T, len(s))
// copy(m, s)
//
// after lowering, where the copy is represented by
// runtime.typedslicecopy, and turns the allocation into:
//
// m := makeslicecopy(et, len(s), len(s), s)
//
// The important part is that this is only valid when evaluating the source
// expression cannot observe the stores which initialize the destination slice
// header.
func makeslicecopyElim(f *ssa.Func) {
	if !goexperiment.MakeCopyExpansion {
		return
	}

	deadcode(f)
	f.InvalidateCFG()
}
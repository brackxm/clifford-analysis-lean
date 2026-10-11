/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import Lake
open Lake DSL

package «clifford-analysis-lean» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib CliffordAnalysis where
  -- The library builds warning-free; keep it that way.  Note that a mathlib
  -- bump introducing new deprecations will fail the build until they are
  -- addressed, which is the intended behaviour.
  leanOptions := #[⟨`warningAsError, true⟩]

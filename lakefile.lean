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
    "1e043bcd56469cb8cf2bdcddfd3c943dd691ad6d"

@[default_target]
lean_lib CliffordAnalysis where
  -- The library builds warning-free; keep it that way.  Note that a mathlib
  -- bump introducing new deprecations will fail the build until they are
  -- addressed, which is the intended behaviour.
  leanOptions := #[⟨`warningAsError, true⟩]

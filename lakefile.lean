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
    "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

-- The Clifford-free analysis the library builds on (decision D26): mathlib only, never importing
-- `CliffordAnalysis`.  Its declarations live in the namespace `ClassicalAnalysis`.
@[default_target]
lean_lib ClassicalAnalysis where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib CliffordAnalysis where
  -- The library builds warning-free; keep it that way.  Note that a mathlib
  -- bump introducing new deprecations will fail the build until they are
  -- addressed, which is the intended behaviour.
  leanOptions := #[⟨`warningAsError, true⟩]

-- The statements `lake comparator` judges (`comparator.json`): `Comparator/Challenge.lean` restates
-- the paper's headline theorems with `sorry`, `Comparator/Solution.lean` proves each by the
-- library's own declaration.  Not a default target, and without `warningAsError`: the challenge's
-- `sorry`s are its point.
lean_lib Comparator where
  globs := #[.submodules `Comparator]

-- The sources' numbered results the library does not yet prove, stated as the sources state them
-- and proved by `sorry` (decision D24): `Open/F.lean` beside `CliffordAnalysis/Literature/F.lean`,
-- each named by the source's authors, year and topic (decision D23).  Not a default target and without `warningAsError`;
-- CI builds it so that every statement keeps elaborating.
lean_lib Open where
  globs := #[.andSubmodules `Open]

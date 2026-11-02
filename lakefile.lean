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
    "56a005855ea17e0b0958f73ec801ae140b0a1679"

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
-- and proved by `sorry` (decision D24): `Open/K.lean` for the source `K`, next to its
-- `CliffordAnalysis/Literature/K.lean`.  Not a default target and without `warningAsError`;
-- CI builds it so that every statement keeps elaborating.
lean_lib Open where
  globs := #[.andSubmodules `Open]

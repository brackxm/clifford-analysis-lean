/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis
import ClassicalAnalysis

/-!
# The axiom gate

Every theorem declared in a `CliffordAnalysis` or `ClassicalAnalysis` module (both roots are imported, so a
Clifford-free module that no Clifford module imports is checked too) may depend only on the
three axioms of mathlib's classical logic: `propext`, `Classical.choice` and `Quot.sound`. Anything
else — `sorryAx` from a `sorry` that slipped past the build, an `axiom` declared in the library, a
native-code axiom from `native_decide` — fails the check. Run from the repository root after
`lake build`:

    lake env lean scripts/check_axioms.lean

The check fails as well if it finds no theorems at all, so that a change in how the modules are
found cannot make it pass vacuously.
-/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Array Name) := #[]
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`CliffordAnalysis).isPrefixOf mod || (`ClassicalAnalysis).isPrefixOf mod do continue
    unless ci matches .thmInfo _ do continue
    count := count + 1
    let extra := (← collectAxioms n).filter (fun a => !allowed.contains a)
    unless extra.isEmpty do bad := bad.push (n, extra)
  IO.println s!"theorems checked: {count}"
  if count == 0 then
    throwError "no CliffordAnalysis theorems found; the axiom check would pass vacuously"
  unless bad.isEmpty do
    for (n, e) in bad do IO.println s!"{n} depends on {e}"
    throwError "{bad.size} theorem(s) depend on axioms beyond propext, Classical.choice, Quot.sound"

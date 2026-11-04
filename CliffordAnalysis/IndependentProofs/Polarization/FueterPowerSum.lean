/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Algebra.NoncommutativePowerSum
public import CliffordAnalysis.CK.Symmetrized

/-!
# Powers of sums of Fueter variables, as ordered words

The Fueter specializations of `pow_finset_sum_eq_orderedSubtypeFunctionSum`
(`ClassicalAnalysis/Algebra/NoncommutativePowerSum.lean`) that the polarization proof of `V_α = CK(x^α)` expands
with: a power of the sum of the Fueter variables at a selected set of positions is the sum of the
ordered words in those positions, in subtype form and in the indicator form used by
inclusion–exclusion.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

/-- Polarization-ready specialization: a power of the sum over a selected set
of positions expands into ordered words entirely contained in that selected
set. -/
theorem ckFueterPositionSetSum_pow_eq_orderedSubtypeFunctionSum
    {n : ℕ} (l : List (Fin n)) (s : Finset (Fin l.length)) (d : ℕ) :
    (∑ p ∈ s, ckFueterVariable (l.get p)) ^ d =
      ∑ w : Fin d → {p : Fin l.length // p ∈ s},
        ckFueterWordProduct (List.ofFn (fun k => l.get (w k).1)) := by
  simpa [ckFueterWordProduct, List.map_ofFn, Function.comp_def] using
    (pow_finset_sum_eq_orderedSubtypeFunctionSum
      (R := CKPolynomial n) s
      (fun p : Fin l.length => ckFueterVariable (l.get p)) d)

/-- The selected-position expansion in the global indexing form used by
inclusion-exclusion.  A global ordered word contributes exactly when every one
of its positions lies in the selected finset. -/
theorem ckFueterPositionSetSum_pow_eq_orderedFunctionSum
    {n : ℕ} (l : List (Fin n)) (s : Finset (Fin l.length)) (d : ℕ) :
    (∑ p ∈ s, ckFueterVariable (l.get p)) ^ d =
      ∑ w : Fin d → Fin l.length,
        if (∀ k, w k ∈ s) then
          ckFueterWordProduct (List.ofFn (fun k => l.get (w k)))
        else 0 := by
  rw [ckFueterPositionSetSum_pow_eq_orderedSubtypeFunctionSum]
  simpa using
    (sum_piSubtype_eq_sum_ite
      (ι := Fin d) (α := Fin l.length) (M := CKPolynomial n)
      (p := fun p : Fin l.length => p ∈ s)
      (F := fun w =>
        ckFueterWordProduct (List.ofFn (fun k => l.get (w k)))))

end CliffordAnalysis

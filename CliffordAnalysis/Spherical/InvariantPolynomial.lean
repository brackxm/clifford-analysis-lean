/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Spin.Rotation
public import ClassicalAnalysis.SphericalHarmonics.InvariantPolynomial

/-!
# Powers of a vector in `Cl_{0,n}`

`vᵇ = (−|v|²)^{⌊b/2⌋}(1 or v)` in `Cl_{0,n}`, by the parity of `b` (`ι_pow_eq_parity`): the Clifford
tool of the invariant polynomials of [BDS10, §§3–4], used by `Spherical/Spin/SpinInvariantPolynomial.lean`
and `Axial/AppellPolynomial.lean`.  The `O(n)`-invariant real polynomials themselves, the polynomials
in `|x|²`, are `ClassicalAnalysis/SphericalHarmonics/InvariantPolynomial.lean`, split from this file on
2026-12-02 (decision D26).
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Matrix

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `vᵇ = (−|v|²)^{⌊b/2⌋} (1 or v)`. -/
theorem ι_pow_eq_parity (v : Fin n → ℝ) (b : ℕ) :
    ιₙ v ^ b = (-(v ⬝ᵥ v)) ^ (b / 2) • (if Even b then 1 else ιₙ v) := by
  have hsq : ιₙ v ^ 2 = (-(v ⬝ᵥ v)) • (1 : EuclideanCliffordAlgebra n) := by
    rw [sq, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum,
      Algebra.algebraMap_eq_smul_one]
    congr 1
    simp [dotProduct, sq]
  rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
  · rw [pow_mul, hsq, smul_pow, one_pow, ite_eq_left (even_two_mul j),
      show 2 * j / 2 = j by omega]
  · rw [pow_succ, pow_mul, hsq, smul_pow, one_pow, smul_mul_assoc, one_mul,
      ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j)),
      show (2 * j + 1) / 2 = j by omega]

end CliffordAnalysis

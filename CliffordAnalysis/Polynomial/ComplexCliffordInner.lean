/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.FischerScalarPart
public import Mathlib.Basic.Complex.BigOperators


/-!
# The inner product of the complex Clifford algebra `ℂ_n`

[DSS92, I.3.3.1–I.3.3.2, pp. 86–87]: on `ℂ_n = ℂ ⊗ Cl_{0,n}` the bar-map `c ⊗ a ↦ c̄ ⊗ ā` and the
inner product `(x, y) = [x̄ y]₀`, with `|x|² = ∑_A |x_A|²`. Here:

* `scalarCoord_cliffordConj_mul_eq_sum_repr` — the real case `[ā b]₀ = ∑_S a_S b_S`, from the
  orthonormality of the monomials (`cliffordScalarCoord_cliffordConj_euclideanCliffordMonomial_mul`);
* `complexCliffordCoord`, `complexCliffordConj` — the complex monomial coordinates `x_S` and the
  bar-map of `ℂ ⊗ Cl_{0,n}`;
* `complexCliffordCoord_empty_conj_mul` — **`(x, y) = [x̄ y]₀ = ∑_S conj(x_S) y_S`**, and
  `complexCliffordCoord_empty_conj_mul_self` — `|x|² = ∑_S |x_S|²`.

The bar-map of every signature, its anti-automorphism property and the complex Clifford algebras
are `Euclidean/ComplexSignature.lean`; this module is in the polynomial layer, where the
monomial orthonormality is.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct Complex

namespace CliffordAnalysis

variable (n : ℕ)

/-- `[ā b]₀ = ∑_S a_S b_S` in the monomial coordinates of `Cl_{0,n}`. -/
theorem scalarCoord_cliffordConj_mul_eq_sum_repr (a b : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (cliffordConj a * b) =
      ∑ S : Finset (Fin n), (euclideanCliffordBasis n).repr a S *
        (euclideanCliffordBasis n).repr b S := by
  classical
  have hexp : ∀ c : EuclideanCliffordAlgebra n,
      c = ∑ S, (euclideanCliffordBasis n).repr c S • euclideanCliffordMonomial n S := by
    intro c
    conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr c]
    simp only [euclideanCliffordBasis_eq_monomial]
  conv_lhs => rw [hexp a, hexp b]
  simp only [map_sum, map_smul, Finset.sum_mul_sum, smul_mul_smul_comm,
    cliffordScalarCoord_cliffordConj_euclideanCliffordMonomial_mul, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The complex monomial coordinate `x_S` of `x ∈ ℂ ⊗ Cl_{0,n}`. -/
def complexCliffordCoord (S : Finset (Fin n)) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n →ₗ[ℝ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun (c : ℂ) a => c * ((euclideanCliffordBasis n).repr a S : ℂ))
    (fun c c' a => by ring) (fun r c a => by simp [Complex.real_smul]; ring)
    (fun c a a' => by simp [mul_add]) (fun r c a => by simp [Complex.real_smul]; ring))

theorem complexCliffordCoord_tmul (S : Finset (Fin n)) (c : ℂ) (a : EuclideanCliffordAlgebra n) :
    complexCliffordCoord n S (c ⊗ₜ a) = c * (euclideanCliffordBasis n).repr a S := rfl

/-- The bar-map `c ⊗ a ↦ c̄ ⊗ ā` of `ℂ ⊗ Cl_{0,n}` [DSS92, I.3.3.1, p. 86]. -/
def complexCliffordConj : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n →ₗ[ℝ] ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  TensorProduct.map Complex.conjAe.toLinearMap cliffordConj

theorem complexCliffordConj_tmul (c : ℂ) (a : EuclideanCliffordAlgebra n) :
    complexCliffordConj n (c ⊗ₜ a) = (starRingEnd ℂ c) ⊗ₜ cliffordConj a := rfl

/-- **The inner product of `ℂ_n`** [DSS92, I.3.3.2, pp. 86–87]: `(x, y) = [x̄ y]₀ = ∑_S conj(x_S) y_S`
in the complex monomial coordinates. -/
theorem complexCliffordCoord_empty_conj_mul (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexCliffordCoord n ∅ (complexCliffordConj n x * y) =
      ∑ S : Finset (Fin n), starRingEnd ℂ (complexCliffordCoord n S x) * complexCliffordCoord n S y := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, add_mul, hu, hv, ← Finset.sum_add_distrib]
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, mul_add, hu, hv, ← Finset.sum_add_distrib]
    | tmul d b =>
      rw [complexCliffordConj_tmul, Algebra.TensorProduct.tmul_mul_tmul, complexCliffordCoord_tmul]
      have h := scalarCoord_cliffordConj_mul_eq_sum_repr n a b
      rw [cliffordScalarCoord] at h
      simp only [Module.Basis.coord_apply] at h
      rw [h]
      simp only [complexCliffordCoord_tmul, map_mul, Complex.conj_ofReal]
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by push_cast; ring

/-- `|x|² = [x̄ x]₀ = ∑_S |x_S|²`, real and nonnegative. -/
theorem complexCliffordCoord_empty_conj_mul_self (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexCliffordCoord n ∅ (complexCliffordConj n x * x) =
      ((Finset.univ.sum fun S => Complex.normSq (complexCliffordCoord n S x) : ℝ) : ℂ) := by
  rw [complexCliffordCoord_empty_conj_mul]
  push_cast
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_comm, Complex.mul_conj]

end CliffordAnalysis

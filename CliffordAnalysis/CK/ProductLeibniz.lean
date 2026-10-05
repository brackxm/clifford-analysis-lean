/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CK.Product
import CliffordAnalysis.CK.Uniqueness
import CliffordAnalysis.CK.ConjugateDirac

/-!
# Leibniz's rule for the CK product

[BDS82, 14.15, p. 115]: the spatial derivatives `∂ⱼ` of the CK product `F ⋆ G = CK(F|₀ G|₀)` obey
Leibniz's rule, `∂ⱼ (F ⋆ G) = ∂ⱼ F ⋆ G + F ⋆ ∂ⱼ G`, and `∂ⱼᵏ (F ⋆ G) = ∑ᵢ C(k, i) ∂ⱼⁱ F ⋆ ∂ⱼᵏ⁻ⁱ G`.
The spatial derivatives commute with the CK operator `∂₀ + D` and with evaluation at `x₀ = 0`, so
`∂ⱼ CK(f) = CK(∂ⱼ f)` (`ckExtension_unique`), and the rule is that of the pointwise product of the
boundary values.

## Main results

* `polynomialPartialDerivative_mul` — the product rule for Clifford-valued polynomials.
* `ckBoundaryEval_ckSpatialPartialDerivative`, `ckDirac_ckSpatialPartialDerivative` — `∂ⱼ` commutes
  with `x₀ = 0` and with `∂₀ + D`.
* `ckSpatialPartialDerivative_ckExtension` — `∂ⱼ CK(f) = CK(∂ⱼ f)`.
* `ckSpatialPartialDerivative_ckProduct` — **Leibniz's rule** for `⋆`.
* `ckSpatialPartialDerivative_iterate_ckProduct` — its iterated, binomial form.

See the reference key in `references.md`.
-/

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The product rule for Clifford-valued polynomials**. -/
theorem polynomialPartialDerivative_mul (j : Fin n) (f g : CliffordPolynomial n) :
    polynomialPartialDerivative j (f * g) =
      polynomialPartialDerivative j f * g + f * polynomialPartialDerivative j g := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      induction g using TensorProduct.inductionOn with
      | tmul b q =>
          change polynomialPartialDerivative j
              (CliffordPolynomial.tmul a p * CliffordPolynomial.tmul b q) =
            polynomialPartialDerivative j (CliffordPolynomial.tmul a p) * CliffordPolynomial.tmul b q +
              CliffordPolynomial.tmul a p * polynomialPartialDerivative j (CliffordPolynomial.tmul b q)
          rw [polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul]
          change polynomialPartialDerivative j ((a ⊗ₜ[ℝ] p) * (b ⊗ₜ[ℝ] q)) =
            (a ⊗ₜ[ℝ] MvPolynomial.pderiv j p) * (b ⊗ₜ[ℝ] q) +
              (a ⊗ₜ[ℝ] p) * (b ⊗ₜ[ℝ] MvPolynomial.pderiv j q)
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul]
          change polynomialPartialDerivative j (CliffordPolynomial.tmul (a * b) (p * q)) = _
          rw [polynomialPartialDerivative_tmul, MvPolynomial.pderiv_mul]
          exact TensorProduct.tmul_add _ _ _
      | add x y hx hy =>
          simp only [mul_add, map_add, hx, hy]
          abel
  | add x y hx hy =>
      simp only [add_mul, map_add, hx, hy]
      abel

/-- Setting `x₀ = 0` commutes with the spatial derivatives, for scalar polynomials. -/
theorem ckBoundaryScalarEval_pderiv (j : Fin n) (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckBoundaryScalarEval n (MvPolynomial.pderiv (some j) p) =
      MvPolynomial.pderiv j (ckBoundaryScalarEval n p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ckBoundaryScalarEval]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
      rw [MvPolynomial.pderiv_mul, map_add, ckBoundaryScalarEval_mul, ckBoundaryScalarEval_mul,
        hp, ckBoundaryScalarEval_mul, MvPolynomial.pderiv_mul]
      congr 1
      cases v with
      | none => simp
      | some i =>
          simp only [ckBoundaryScalarEval_X_some, MvPolynomial.pderiv_X]
          by_cases hij : j = i
          · subst hij
            simp [ckBoundaryScalarEval]
          · simp [Ne.symm hij]

/-- **Setting `x₀ = 0` commutes with the spatial derivatives**. -/
theorem ckBoundaryEval_ckSpatialPartialDerivative (j : Fin n) (F : CKPolynomial n) :
    ckBoundaryEval (ckSpatialPartialDerivative j F) =
      polynomialPartialDerivative j (ckBoundaryEval F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      change ckBoundaryEval (ckSpatialPartialDerivative j (CKPolynomial.tmul a p)) =
        polynomialPartialDerivative j (ckBoundaryEval (CKPolynomial.tmul a p))
      rw [ckSpatialPartialDerivative_tmul]
      change CliffordPolynomial.tmul a (ckBoundaryScalarEval n (MvPolynomial.pderiv (some j) p)) =
        polynomialPartialDerivative j (CliffordPolynomial.tmul a (ckBoundaryScalarEval n p))
      rw [polynomialPartialDerivative_tmul, ckBoundaryScalarEval_pderiv]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The CK operator commutes with the spatial derivatives**. -/
theorem ckDirac_ckSpatialPartialDerivative (j : Fin n) (F : CKPolynomial n) :
    ckDirac (ckSpatialPartialDerivative j F) = ckSpatialPartialDerivative j (ckDirac F) := by
  unfold ckDirac
  rw [map_add, ckSpatialDirac_eq_sum, ckSpatialDirac_eq_sum, map_sum]
  congr 1
  · exact ckPartialDerivative_comm_apply none (some j) F
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    exact ckPartialDerivative_comm_apply (some i) (some j) F

/-- **`∂ⱼ CK(f) = CK(∂ⱼ f)`**: `∂ⱼ CK(f)` is CK-monogenic with boundary value `∂ⱼ f`. -/
theorem ckSpatialPartialDerivative_ckExtension (j : Fin n) (f : CliffordPolynomial n) :
    ckSpatialPartialDerivative j (ckExtension f) = ckExtension (polynomialPartialDerivative j f) :=
  ckExtension_unique _ _ (by rw [ckDirac_ckSpatialPartialDerivative, ckDirac_ckExtension, map_zero])
    (by rw [ckBoundaryEval_ckSpatialPartialDerivative, ckBoundaryEval_ckExtension])

/-- **Leibniz's rule for the CK product** [BDS82, 14.15, p. 115]:
`∂ⱼ (F ⋆ G) = ∂ⱼ F ⋆ G + F ⋆ ∂ⱼ G`. -/
theorem ckSpatialPartialDerivative_ckProduct (j : Fin n) (F G : CKPolynomial n) :
    ckSpatialPartialDerivative j (ckProduct F G) =
      ckProduct (ckSpatialPartialDerivative j F) G + ckProduct F (ckSpatialPartialDerivative j G) := by
  unfold ckProduct
  rw [ckSpatialPartialDerivative_ckExtension, polynomialPartialDerivative_mul, ckExtension_add,
    ckBoundaryEval_ckSpatialPartialDerivative, ckBoundaryEval_ckSpatialPartialDerivative]

/-- **Leibniz's rule, iterated** [BDS82, 14.15, p. 115]:
`∂ⱼᵏ (F ⋆ G) = ∑_{i ≤ k} C(k, i) ∂ⱼⁱ F ⋆ ∂ⱼᵏ⁻ⁱ G`. -/
theorem ckSpatialPartialDerivative_iterate_ckProduct (j : Fin n) (k : ℕ) (F G : CKPolynomial n) :
    (ckSpatialPartialDerivative j)^[k] (ckProduct F G) =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) •
        ckProduct ((ckSpatialPartialDerivative j)^[i] F)
          ((ckSpatialPartialDerivative j)^[k - i] G) := by
  have hD : ∀ (i : ℕ) (H : CKPolynomial n), ckSpatialPartialDerivative j
      ((ckSpatialPartialDerivative j)^[i] H) = (ckSpatialPartialDerivative j)^[i + 1] H :=
    fun i H => (Function.iterate_succ_apply' _ i H).symm
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      simp only [LinearMap.map_smul_of_tower, ckSpatialPartialDerivative_ckProduct, smul_add,
        Finset.sum_add_distrib, hD]
      -- the right side, split by Pascal's rule
      rw [Finset.sum_range_succ' _ (k + 1)]
      simp only [Nat.choose_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib,
        Nat.succ_sub_succ]
      rw [add_assoc]
      congr 1
      -- the remaining terms: shift the index
      rw [Finset.sum_range_succ' (fun i => ((k.choose i : ℕ) : ℝ) • ckProduct
          ((ckSpatialPartialDerivative j)^[i] F) ((ckSpatialPartialDerivative j)^[k - i + 1] G)),
        Finset.sum_range_succ (fun i => ((k.choose (i + 1) : ℕ) : ℝ) •
          ckProduct ((ckSpatialPartialDerivative j)^[i + 1] F) ((ckSpatialPartialDerivative j)^[k - i] G)),
        Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero]
      simp only [Nat.choose_zero_right, Nat.sub_zero, Function.iterate_zero, id]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show k - (i + 1) + 1 = k - i by omega]

end CliffordAnalysis

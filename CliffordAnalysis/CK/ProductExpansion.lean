/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CK.Algebra
import CliffordAnalysis.CK.RepeatedProduct
import CliffordAnalysis.CK.RightModule

/-!
# The CK product in the book's Fueter polynomials

[BDS82, 14.13.1–14.13.4, pp. 113–114; 14.14, pp. 114–115] compute the Cauchy–Kowalewski product
`f ⊙ g = CK(f|₀ · g|₀)` (`ckProduct`) on the Fueter polynomials in the book's normalization
`V_α = CK(x^α/α!)` ([BDS82, 11.2.2–11.2.3, p. 68], restriction `x^α/α!` on p. 70), which is
`(α!)⁻¹` times this library's Fueter monomial `CK(x^α)` (`ckFueterMonomial 1 α`). Here
`α! = ∏ᵢ αᵢ!` (`ckExponentFactorial`) and `V_α` is `ckBookFueterPolynomial α`.

## Main results

* `ckExtension_tmul_one`, `ckProduct_tmul_one` — [BDS82, 14.13.1, p. 113]: the CK extension of a
  Clifford number `λ` is `λ` itself, and `λ ⊙ μ = λμ`.
* `ckFueterRepeatedProduct_eq_factorial_smul`, `ckProduct_ckFueterVariable_of_ne`,
  `ckProduct_ckFueterVariable_self` — [BDS82, 14.13.2, p. 113] in the book's normalization:
  `z₁^{⊙n₁} ⊙ ⋯ ⊙ zₘ^{⊙nₘ} = n₁!⋯nₘ! V_{l₁…l_k}`, `zᵢ ⊙ zⱼ = V_{ij}` for `i ≠ j`, and
  `zᵢ ⊙ zᵢ = 2! V_{ii}`.
* `ckProduct_ckBookFueterPolynomial` — [BDS82, 14.13.3, p. 114]:
  `V_α ⊙ V_β = [∏ᵢ C(αᵢ + βᵢ, αᵢ)] V_{α+β}`; with right Clifford coefficients
  (`ckProduct_ckRightMul_ckBookFueterPolynomial`),
  `(V_α a) ⊙ (V_β b) = [∏ᵢ C(αᵢ + βᵢ, αᵢ)] V_{α+β} ab`.
* `ckProduct_sum_ckBookFueterPolynomial` — [BDS82, 14.13.4, p. 114]: the product of two Fueter
  expansions `f = ∑_α V_α a_α`, `g = ∑_β V_β b_β` is
  `f ⊙ g = ∑_{α,β} [∏ᵢ C(αᵢ + βᵢ, αᵢ)] V_{α+β} a_α b_β`.
* `ckExtension_sum_eq_sum_ckBookFueterPolynomial`,
  `sum_ckBookFueterPolynomial_eq_sum_ckFueterRepeatedProduct` — [BDS82, 14.14, pp. 114–115], the
  second and last lines of the expansion of `f*`: for `f = ∑_α (x^α/α!) λ_α`,
  `f* = ∑_α V_α λ_α = ∑_α (α!)⁻¹ z₁^{⊙α₁} ⊙ ⋯ ⊙ zₘ^{⊙αₘ} λ_α`.

All of this is for polynomials (finite sums), where the source has left entire functions and
convergent Taylor series; the coefficients are arbitrary Clifford numbers, not identified with
the Taylor coefficients `∂^α f(0)` of the source. The first line of 14.14,
`f* = ∑_k (1/k!) ∑_{l₁,…,l_k} z_{l₁}⋯z_{l_k} λ_{l₁…l_k}` with ambient products, is not stated.
The right product `⊙_R` of 14.13.1–14.13.2 is not defined in this library.

The remark cited here as 14.14 is printed as "14.4 Remark" on p. 114, between 14.13.4 and 14.15
(14.4 is the Proposition on p. 110); the numbering is the evident one.

See the reference key in `references.md`.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### The multi-index factorial and the book's Fueter polynomials -/

/-- The factorial of a spatial multi-index, `α! = α₁! ⋯ αₘ!`. -/
def ckExponentFactorial {n : ℕ} (α : Fin n →₀ ℕ) : ℕ :=
  ∏ i, (α i).factorial

theorem ckExponentFactorial_pos {n : ℕ} (α : Fin n →₀ ℕ) : 0 < ckExponentFactorial α :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (α i)

theorem ckExponentFactorial_cast_ne_zero {n : ℕ} (α : Fin n →₀ ℕ) :
    (ckExponentFactorial α : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (ckExponentFactorial_pos α).ne'

/-- `(α + β)! = [∏ᵢ C(αᵢ + βᵢ, αᵢ)] α! β!`: the multinomial coefficient of 14.13.3 is a
product of binomial coefficients. -/
theorem ckExponentFactorial_add {n : ℕ} (α β : Fin n →₀ ℕ) :
    ckExponentFactorial (α + β) =
      (∏ i, (α i + β i).choose (α i)) * ckExponentFactorial α * ckExponentFactorial β := by
  simp only [ckExponentFactorial, Finsupp.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_assoc, ← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_symm_add]
  ring

/-- **The Fueter polynomial in the normalization of [BDS82, 11.2.2–11.2.3, p. 68]**:
`V_α = CK(x^α/α!)`, `α!⁻¹` times this library's `ckFueterMonomial 1 α = CK(x^α)`. -/
def ckBookFueterPolynomial {n : ℕ} (α : Fin n →₀ ℕ) : CKPolynomial n :=
  ((ckExponentFactorial α : ℝ))⁻¹ • ckFueterMonomial 1 α

/-- `V_α` is the CK extension of `x^α/α!` [BDS82, 11.2.3, p. 70]. -/
theorem ckBookFueterPolynomial_eq_ckExtension {n : ℕ} (α : Fin n →₀ ℕ) :
    ckBookFueterPolynomial α =
      ckExtension (CliffordPolynomial.tmul 1
        (MvPolynomial.monomial α ((ckExponentFactorial α : ℝ))⁻¹)) := by
  rw [ckBookFueterPolynomial, ckFueterMonomial, ← ckExtension_real_smul]
  congr 1
  rw [CliffordPolynomial.tmul, CliffordPolynomial.tmul, ← TensorProduct.tmul_smul,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- `V_α` is CK-monogenic. -/
@[simp]
theorem ckDirac_ckBookFueterPolynomial {n : ℕ} (α : Fin n →₀ ℕ) :
    ckDirac (ckBookFueterPolynomial α) = 0 := by
  rw [ckBookFueterPolynomial_eq_ckExtension]
  exact ckDirac_ckExtension _

/-! ### 14.13.1: Clifford numbers -/

/-- **The CK extension of a Clifford number is the number itself** [BDS82, 14.13.1, p. 113]:
`CK(λ) = λ`. -/
theorem ckExtension_tmul_one {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    ckExtension (CliffordPolynomial.tmul a 1) = CKPolynomial.tmul a 1 := by
  have h : CKPolynomial.tmul a 1 = ckRightMul a (1 : CKPolynomial n) := by
    rw [ckRightMul_eq_mul_const, one_mul]
  refine (ckExtension_unique _ _ ?_ ?_).symm
  · rw [h, ← ckRightMul_ckDirac, ckDirac_one, map_zero]
  · rw [h, ckBoundaryEval_ckRightMul, ckBoundaryEval_one]
    change polynomialRightMul a (CliffordPolynomial.tmul 1 1) = _
    rw [polynomialRightMul_tmul, one_mul]

/-- **The CK product of two Clifford numbers is their Clifford product**
[BDS82, 14.13.1, p. 113]: `λ ⊙ μ = λμ`, for the constant CK polynomials `λ`, `μ`. -/
theorem ckProduct_tmul_one {n : ℕ} (a b : EuclideanCliffordAlgebra n) :
    ckProduct (CKPolynomial.tmul a 1) (CKPolynomial.tmul b 1) =
      CKPolynomial.tmul a 1 * CKPolynomial.tmul b 1 := by
  have hc : ∀ c : EuclideanCliffordAlgebra n,
      CKPolynomial.tmul c 1 = ckExtension (CliffordPolynomial.tmul c 1) :=
    fun c => (ckExtension_tmul_one c).symm
  have hb : CliffordPolynomial.tmul a 1 * CliffordPolynomial.tmul b 1 =
      CliffordPolynomial.tmul (a * b) (1 : MvPolynomial (Fin n) ℝ) := by
    simp only [CliffordPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hk : CKPolynomial.tmul a 1 * CKPolynomial.tmul b 1 =
      CKPolynomial.tmul (a * b) (1 : MvPolynomial (Option (Fin n)) ℝ) := by
    simp only [CKPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [hk, hc a, hc b, ckProduct_ckExtension, hb, ckExtension_tmul_one]

/-! ### 14.13.2–14.13.3: products of Fueter polynomials -/

/-- **The CK product of the book's Fueter polynomials** [BDS82, 14.13.3, p. 114]:
`V_α ⊙ V_β = [∏ᵢ C(αᵢ + βᵢ, αᵢ)] V_{α+β}`. -/
theorem ckProduct_ckBookFueterPolynomial {n : ℕ} (α β : Fin n →₀ ℕ) :
    ckProduct (ckBookFueterPolynomial α) (ckBookFueterPolynomial β) =
      ((∏ i, (α i + β i).choose (α i) : ℕ) : ℝ) • ckBookFueterPolynomial (α + β) := by
  rw [ckBookFueterPolynomial, ckBookFueterPolynomial, ckBookFueterPolynomial,
    ckProduct_real_smul_left, ckProduct_real_smul_right, ckProduct_ckFueterMonomial, one_mul,
    smul_smul, smul_smul, ckExponentFactorial_add]
  congr 1
  have ha := ckExponentFactorial_cast_ne_zero α
  have hb := ckExponentFactorial_cast_ne_zero β
  have hc : ((∏ i, (α i + β i).choose (α i) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
      (Nat.choose_pos (Nat.le_add_right _ _)).ne')
  push_cast at hc ⊢
  field_simp

/-- **The repeated CK product of the Fueter variables in the book's normalization**
[BDS82, 14.13.2, p. 113]: `z₁^{⊙α₁} ⊙ ⋯ ⊙ zₘ^{⊙αₘ} = α₁!⋯αₘ! V_α`. -/
theorem ckFueterRepeatedProduct_eq_factorial_smul {n : ℕ} (α : Fin n →₀ ℕ) :
    ckFueterRepeatedProduct α = (ckExponentFactorial α : ℝ) • ckBookFueterPolynomial α := by
  rw [ckFueterRepeatedProduct_eq_monomial, ckBookFueterPolynomial, smul_smul,
    mul_inv_cancel₀ (ckExponentFactorial_cast_ne_zero α), one_smul]

theorem ckFueterVariable_eq_ckBookFueterPolynomial {n : ℕ} (i : Fin n) :
    ckFueterVariable i = ckBookFueterPolynomial (Finsupp.single i 1) := by
  have hfac : ckExponentFactorial (Finsupp.single i 1) = 1 :=
    Finset.prod_eq_one fun k _ => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [Ne.symm hk]
  rw [ckFueterVariable_eq_ckExtension_coordinate, ckBookFueterPolynomial_eq_ckExtension, hfac]
  simp [CliffordPolynomial.coordinate, CliffordPolynomial.ofMvPolynomial, MvPolynomial.X]

/-- **`zᵢ ⊙ zⱼ = V_{ij}` for `i ≠ j`** [BDS82, 14.13.2, p. 113]. -/
theorem ckProduct_ckFueterVariable_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ckProduct (ckFueterVariable i) (ckFueterVariable j) =
      ckBookFueterPolynomial (Finsupp.single i 1 + Finsupp.single j 1) := by
  rw [ckFueterVariable_eq_ckBookFueterPolynomial, ckFueterVariable_eq_ckBookFueterPolynomial,
    ckProduct_ckBookFueterPolynomial]
  have h : (∏ k, ((Finsupp.single i 1 : Fin n →₀ ℕ) k + (Finsupp.single j 1 : Fin n →₀ ℕ) k).choose
      ((Finsupp.single i 1 : Fin n →₀ ℕ) k)) = 1 := by
    refine Finset.prod_eq_one fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [hij]
    · simp [Ne.symm hk]
  rw [h, Nat.cast_one, one_smul]

/-- **`zᵢ ⊙ zᵢ = 2! V_{ii}`** [BDS82, 14.13.2, p. 113]. -/
theorem ckProduct_ckFueterVariable_self {n : ℕ} (i : Fin n) :
    ckProduct (ckFueterVariable i) (ckFueterVariable i) =
      ((Nat.factorial 2 : ℕ) : ℝ) • ckBookFueterPolynomial (Finsupp.single i 2) := by
  rw [ckFueterVariable_eq_ckBookFueterPolynomial, ckProduct_ckBookFueterPolynomial,
    ← Finsupp.single_add]
  congr 2
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [Ne.symm hk])
    (by simp)]
  simp [Nat.factorial]

/-- **14.13.3 with Clifford coefficients on the right** [BDS82, 14.13.3–14.13.4, p. 114]:
`(V_α a) ⊙ (V_β b) = [∏ᵢ C(αᵢ + βᵢ, αᵢ)] V_{α+β} ab`. -/
theorem ckProduct_ckRightMul_ckBookFueterPolynomial {n : ℕ}
    (a b : EuclideanCliffordAlgebra n) (α β : Fin n →₀ ℕ) :
    ckProduct (ckRightMul a (ckBookFueterPolynomial α)) (ckRightMul b (ckBookFueterPolynomial β)) =
      ((∏ i, (α i + β i).choose (α i) : ℕ) : ℝ) •
        ckRightMul (a * b) (ckBookFueterPolynomial (α + β)) := by
  have hV : ∀ (c : EuclideanCliffordAlgebra n) (γ : Fin n →₀ ℕ),
      ckRightMul c (ckBookFueterPolynomial γ) =
        ((ckExponentFactorial γ : ℝ))⁻¹ • ckFueterMonomial c γ := fun c γ => by
    rw [ckBookFueterPolynomial, LinearMap.map_smul, ← ckFueterMonomial_eq_ckRightMul]
  rw [hV, hV, hV, ckProduct_real_smul_left, ckProduct_real_smul_right,
    ckProduct_ckFueterMonomial, smul_smul, smul_smul, ckExponentFactorial_add]
  congr 1
  have ha := ckExponentFactorial_cast_ne_zero α
  have hb := ckExponentFactorial_cast_ne_zero β
  have hc : ((∏ i, (α i + β i).choose (α i) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
      (Nat.choose_pos (Nat.le_add_right _ _)).ne')
  push_cast at hc ⊢
  field_simp

/-! ### 14.13.4: the product of two Fueter expansions -/

theorem ckProduct_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → CKPolynomial n)
    (G : CKPolynomial n) : ckProduct (∑ i ∈ s, F i) G = ∑ i ∈ s, ckProduct (F i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ckProduct_add_left, ih]

theorem ckProduct_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (F : CKPolynomial n)
    (G : ι → CKPolynomial n) : ckProduct F (∑ i ∈ s, G i) = ∑ i ∈ s, ckProduct F (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ckProduct_add_right, ih]

/-- **The CK product of two Fueter expansions** [BDS82, 14.13.4, p. 114]: for
`f = ∑_α V_α a_α` and `g = ∑_β V_β b_β`,
`f ⊙ g = ∑_{α,β} [∏ᵢ C(αᵢ + βᵢ, αᵢ)] V_{α+β} a_α b_β`. Finite sums here; the source's
coefficients are the Taylor coefficients `a_α = ∂^α f(0)`, `b_β = ∂^β g(0)` of left entire
`f`, `g`. -/
theorem ckProduct_sum_ckBookFueterPolynomial {n : ℕ} (s t : Finset (Fin n →₀ ℕ))
    (a b : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) :
    ckProduct (∑ α ∈ s, ckRightMul (a α) (ckBookFueterPolynomial α))
        (∑ β ∈ t, ckRightMul (b β) (ckBookFueterPolynomial β)) =
      ∑ α ∈ s, ∑ β ∈ t, ((∏ i, (α i + β i).choose (α i) : ℕ) : ℝ) •
        ckRightMul (a α * b β) (ckBookFueterPolynomial (α + β)) := by
  rw [ckProduct_sum_left]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ckProduct_sum_right]
  exact Finset.sum_congr rfl fun β _ => ckProduct_ckRightMul_ckBookFueterPolynomial _ _ _ _

/-! ### 14.14: the expansion of the CK extension -/

/-- **The expansion of the CK extension** [BDS82, 14.14, pp. 114–115], its second line: for
`f = ∑_α (x^α/α!) λ_α`, `f* = ∑_α V_α λ_α`. Finite sums here; the source's `λ_α = ∂^α f(0)` are
the Taylor coefficients of an analytic `f` on the whole of `ℝᵐ`. -/
theorem ckExtension_sum_eq_sum_ckBookFueterPolynomial {n : ℕ} (s : Finset (Fin n →₀ ℕ))
    (c : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) :
    ckExtension (∑ α ∈ s, CliffordPolynomial.tmul (c α)
        (MvPolynomial.monomial α ((ckExponentFactorial α : ℝ))⁻¹)) =
      ∑ α ∈ s, ckRightMul (c α) (ckBookFueterPolynomial α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ckExtension_zero]
  | insert γ s hγ ih =>
    rw [Finset.sum_insert hγ, Finset.sum_insert hγ, ckExtension_add, ih]
    congr 1
    rw [ckBookFueterPolynomial_eq_ckExtension, ← ckExtension_ckRightMul]
    congr 1
    rw [polynomialRightMul_tmul, one_mul]

/-- **The expansion of the CK extension in CK products** [BDS82, 14.14, p. 115], its last
line: `∑_α V_α λ_α = ∑_α (α!)⁻¹ z₁^{⊙α₁} ⊙ ⋯ ⊙ zₘ^{⊙αₘ} λ_α`. -/
theorem sum_ckBookFueterPolynomial_eq_sum_ckFueterRepeatedProduct {n : ℕ}
    (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) :
    ∑ α ∈ s, ckRightMul (c α) (ckBookFueterPolynomial α) =
      ∑ α ∈ s, ((ckExponentFactorial α : ℝ))⁻¹ •
        ckRightMul (c α) (ckFueterRepeatedProduct α) := by
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ckFueterRepeatedProduct_eq_factorial_smul, LinearMap.map_smul, smul_smul,
    inv_mul_cancel₀ (ckExponentFactorial_cast_ne_zero α), one_smul]

end CliffordAnalysis

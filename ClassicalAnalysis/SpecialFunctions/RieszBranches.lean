/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.Sphere.EuclideanPoint

/-!
# The branches `1^α`, `(−1)^α` and the coefficients `F(α)`, `G(α)` of the Riesz symbol

[DSS92, III.5.2, pp. 349–355] writes the symbol of the Riesz potentials of the Dirac operator as
`(−iy)^α = F(α) ρ^α + G(α) (−iy) ρ^{α−1}` (5.9) with `F(α) = ½(1^α + (−1)^α)`,
`G(α) = ½(1^α − (−1)^α)`, `ρ = |y|`, `1^α = e^{2lπiα}` and `(−1)^α = e^{(2l'+1)πiα}`, `l, l' ∈ ℤ`
(p. 349).  Here the scalar part: the branches `branchOnePow a`, `branchNegOnePow b`, the coefficients
`rieszF a b`, `rieszG a b`, and `ρ = rieszRadius y`.

* `rieszF_add`, `rieszG_add` — the source's computation on pp. 352–353:
  `F(α)F(β) + G(α)G(β) = F(α + β)` and `F(α)G(β) + G(α)F(β) = G(α + β)`
  (`rieszF_mul_add_rieszG_mul`, `rieszF_mul_rieszG_add_rieszG_mul_rieszF`).
* `rieszF_eq_zero_iff`, `rieszG_eq_zero_iff` — for one branch `l = l'`, `F(α) = 0` exactly at the
  odd integers and `G(α) = 0` exactly at the even ones [DSS92, III.5.2, p. 351].

The branches enter as two integers `a` (for `1^α`) and `b` (for `(−1)^α`), the same for every
exponent: the law (5.5) needs `1^α 1^β = 1^{α+β}`.  Split out of
`CliffordAnalysis/Harmonic/Riesz/RieszSymbol.lean` on 2026-12-02 (decision D26), where the symbol in
`ℂ ⊗ Cl_{0,n}` stays.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real

namespace ClassicalAnalysis

variable {n : ℕ}

/-- The branch `1^α = e^{2aπiα}` [DSS92, III.5.2, p. 349]. -/
def branchOnePow (a : ℤ) (α : ℂ) : ℂ :=
  Complex.exp (2 * a * π * Complex.I * α)

/-- The branch `(−1)^α = e^{(2b+1)πiα}` [DSS92, III.5.2, p. 349]. -/
def branchNegOnePow (b : ℤ) (α : ℂ) : ℂ :=
  Complex.exp ((2 * b + 1) * π * Complex.I * α)

/-- `F(α) = ½(1^α + (−1)^α)` [DSS92, III.5.2, p. 351]. -/
def rieszF (a b : ℤ) (α : ℂ) : ℂ :=
  (branchOnePow a α + branchNegOnePow b α) / 2

/-- `G(α) = ½(1^α − (−1)^α)` [DSS92, III.5.2, p. 351]. -/
def rieszG (a b : ℤ) (α : ℂ) : ℂ :=
  (branchOnePow a α - branchNegOnePow b α) / 2

theorem branchOnePow_add (a : ℤ) (α β : ℂ) :
    branchOnePow a (α + β) = branchOnePow a α * branchOnePow a β := by
  rw [branchOnePow, branchOnePow, branchOnePow, ← Complex.exp_add]
  ring_nf

theorem branchNegOnePow_add (b : ℤ) (α β : ℂ) :
    branchNegOnePow b (α + β) = branchNegOnePow b α * branchNegOnePow b β := by
  rw [branchNegOnePow, branchNegOnePow, branchNegOnePow, ← Complex.exp_add]
  ring_nf

theorem branchOnePow_zero (a : ℤ) : branchOnePow a 0 = 1 := by
  simp [branchOnePow]

theorem branchNegOnePow_zero (b : ℤ) : branchNegOnePow b 0 = 1 := by
  simp [branchNegOnePow]

/-- `1^1 = 1` on every branch. -/
theorem branchOnePow_one (a : ℤ) : branchOnePow a 1 = 1 := by
  rw [branchOnePow, show 2 * (a : ℂ) * π * Complex.I * 1 = a * (2 * π * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I a

/-- `(−1)^1 = −1` on every branch. -/
theorem branchNegOnePow_one (b : ℤ) : branchNegOnePow b 1 = -1 := by
  rw [branchNegOnePow, show (2 * (b : ℂ) + 1) * π * Complex.I * 1 =
    b * (2 * π * Complex.I) + π * Complex.I by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- **`F(α)F(β) + G(α)G(β) = ½(1^α 1^β + (−1)^α (−1)^β)`** [DSS92, III.5.2, p. 352]. -/
theorem rieszF_mul_add_rieszG_mul (a b : ℤ) (α β : ℂ) :
    rieszF a b α * rieszF a b β + rieszG a b α * rieszG a b β =
      (branchOnePow a α * branchOnePow a β + branchNegOnePow b α * branchNegOnePow b β) / 2 := by
  unfold rieszF rieszG
  ring

/-- **`F(α)G(β) + G(α)F(β) = ½(1^α 1^β − (−1)^α (−1)^β)`** [DSS92, III.5.2, p. 353]. -/
theorem rieszF_mul_rieszG_add_rieszG_mul_rieszF (a b : ℤ) (α β : ℂ) :
    rieszF a b α * rieszG a b β + rieszG a b α * rieszF a b β =
      (branchOnePow a α * branchOnePow a β - branchNegOnePow b α * branchNegOnePow b β) / 2 := by
  unfold rieszF rieszG
  ring

/-- **`F(α + β) = F(α)F(β) + G(α)G(β)`** [DSS92, III.5.2, pp. 352–353], for one choice of the
branches for all exponents. -/
theorem rieszF_add (a b : ℤ) (α β : ℂ) :
    rieszF a b (α + β) = rieszF a b α * rieszF a b β + rieszG a b α * rieszG a b β := by
  rw [rieszF_mul_add_rieszG_mul, rieszF, branchOnePow_add, branchNegOnePow_add]

/-- **`G(α + β) = F(α)G(β) + G(α)F(β)`** [DSS92, III.5.2, pp. 352–353], for one choice of the
branches for all exponents. -/
theorem rieszG_add (a b : ℤ) (α β : ℂ) :
    rieszG a b (α + β) = rieszF a b α * rieszG a b β + rieszG a b α * rieszF a b β := by
  rw [rieszF_mul_rieszG_add_rieszG_mul_rieszF, rieszG, branchOnePow_add, branchNegOnePow_add]

@[simp] theorem rieszF_zero (a b : ℤ) : rieszF a b 0 = 1 := by
  simp [rieszF, branchOnePow_zero, branchNegOnePow_zero]

@[simp] theorem rieszG_zero (a b : ℤ) : rieszG a b 0 = 0 := by
  simp [rieszG, branchOnePow_zero, branchNegOnePow_zero]

@[simp] theorem rieszF_one (a b : ℤ) : rieszF a b 1 = 0 := by
  simp [rieszF, branchOnePow_one, branchNegOnePow_one]

@[simp] theorem rieszG_one (a b : ℤ) : rieszG a b 1 = 1 := by
  rw [rieszG, branchOnePow_one, branchNegOnePow_one]
  norm_num

/-- On one branch `l`, `(−1)^α = 1^α e^{πiα}`. -/
theorem branchNegOnePow_eq (l : ℤ) (α : ℂ) :
    branchNegOnePow l α = branchOnePow l α * Complex.exp (π * Complex.I * α) := by
  rw [branchNegOnePow, branchOnePow, ← Complex.exp_add]
  ring_nf

/-- `e^{πi(α − c)} = 1` exactly when `α ∈ c + 2ℤ`. -/
private theorem exp_pi_mul_I_eq_iff (c α : ℂ) :
    Complex.exp (π * Complex.I * (α - c)) = 1 ↔ ∃ k : ℤ, α = 2 * k + c := by
  rw [Complex.exp_eq_one_iff]
  have hpi : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : α - c = 2 * k := by
      apply mul_left_cancel₀ hpi
      rw [hk]
      ring
    linear_combination this
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- **`F(α) = 0` exactly at the odd integers** [DSS92, III.5.2, p. 351], on one branch
`1^α = e^{2lπiα}`, `(−1)^α = e^{(2l+1)πiα}` as on p. 349. -/
theorem rieszF_eq_zero_iff (l : ℤ) (α : ℂ) :
    rieszF l l α = 0 ↔ ∃ k : ℤ, α = 2 * k + 1 := by
  rw [← exp_pi_mul_I_eq_iff, rieszF, branchNegOnePow_eq, div_eq_zero_iff, ← mul_one_add]
  simp only [mul_eq_zero, branchOnePow, Complex.exp_ne_zero, false_or, two_ne_zero, or_false]
  rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_pi_mul_I, div_neg, div_one,
    neg_eq_iff_eq_neg, add_eq_zero_iff_eq_neg', eq_comm]

/-- **`G(α) = 0` exactly at the even integers** [DSS92, III.5.2, p. 351], on one branch
`1^α = e^{2lπiα}`, `(−1)^α = e^{(2l+1)πiα}` as on p. 349. -/
theorem rieszG_eq_zero_iff (l : ℤ) (α : ℂ) :
    rieszG l l α = 0 ↔ ∃ k : ℤ, α = 2 * k := by
  have h := exp_pi_mul_I_eq_iff 0 α
  simp only [sub_zero, add_zero] at h
  rw [← h, rieszG, branchNegOnePow_eq, div_eq_zero_iff, ← mul_one_sub]
  simp only [mul_eq_zero, branchOnePow, Complex.exp_ne_zero, false_or, two_ne_zero, or_false]
  rw [sub_eq_zero, eq_comm]

/-- `ρ = |y|` as a complex number. -/
def rieszRadius (y : EuclideanPoint n) : ℂ :=
  (Real.sqrt (euclideanNormSq y) : ℂ)

theorem rieszRadius_ne_zero {y : EuclideanPoint n} (hy : y ≠ 0) : rieszRadius y ≠ 0 := by
  rw [rieszRadius, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
  exact lt_of_le_of_ne (euclideanNormSq_nonneg y) (euclideanNormSq_ne_zero hy).symm

theorem rieszRadius_sq (y : EuclideanPoint n) :
    rieszRadius y ^ 2 = (euclideanNormSq y : ℂ) := by
  rw [rieszRadius, ← Complex.ofReal_pow, Real.sq_sqrt (euclideanNormSq_nonneg y)]

/-- The unit vector `ω = y/|y|` has `|ω|² = 1`. -/
theorem euclideanNormSq_inv_sqrt_smul {y : EuclideanPoint n} (hy : y ≠ 0) :
    euclideanNormSq ((Real.sqrt (euclideanNormSq y))⁻¹ • y) = 1 := by
  have hpos : 0 < euclideanNormSq y :=
    lt_of_le_of_ne (euclideanNormSq_nonneg y) (euclideanNormSq_ne_zero hy).symm
  have hsum : euclideanNormSq ((Real.sqrt (euclideanNormSq y))⁻¹ • y) =
      ((Real.sqrt (euclideanNormSq y))⁻¹) ^ 2 * euclideanNormSq y := by
    simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- `F(−1) = ½(1^{−1} + (−1)^{−1}) = 0` on every branch. -/
theorem rieszF_neg_one (a b : ℤ) : rieszF a b (-1) = 0 := by
  have h1 := branchOnePow_add a 1 (-1)
  have h2 := branchNegOnePow_add b 1 (-1)
  rw [add_neg_cancel, branchOnePow_zero, branchOnePow_one, one_mul] at h1
  rw [add_neg_cancel, branchNegOnePow_zero, branchNegOnePow_one] at h2
  rw [rieszF, ← h1]
  linear_combination h2 / 2

/-- `G(−1) = ½(1^{−1} − (−1)^{−1}) = 1` on every branch. -/
theorem rieszG_neg_one (a b : ℤ) : rieszG a b (-1) = 1 := by
  have h1 := branchOnePow_add a 1 (-1)
  have h2 := branchNegOnePow_add b 1 (-1)
  rw [add_neg_cancel, branchOnePow_zero, branchOnePow_one, one_mul] at h1
  rw [add_neg_cancel, branchNegOnePow_zero, branchNegOnePow_one] at h2
  rw [rieszG, ← h1]
  linear_combination -h2 / 2

end ClassicalAnalysis

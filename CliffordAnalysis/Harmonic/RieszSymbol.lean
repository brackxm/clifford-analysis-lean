/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.WeightedAlmansi
import CliffordAnalysis.Axial.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The symbol `(−iy)^α` of the Riesz potentials of the Dirac operator

[DSS92, III.5.2, pp. 349–355]: the source defines the powers `∂^α` of the Dirac operator as
convolution with `R^{(α)} = F⁻¹(−iy)^α` (5.4), and the distribution `(−iy)^α` by (5.9),

`(−iy)^α = F(α) ρ^α + G(α) (−iy) ρ^{α−1}`,  `F(α) = ½(1^α + (−1)^α)`,  `G(α) = ½(1^α − (−1)^α)`,

with `ρ = |y|`, `1^α = e^{2lπiα}` and `(−1)^α = e^{(2l'+1)πiα}`, `l, l' ∈ ℤ` (p. 349). This module
treats the symbol pointwise, at `y ≠ 0`, in the complexified Clifford algebra `ℂ ⊗ Cl_{0,n}`; the
distributions `ρ^α`, their continuation and residues (5.8), (5.10) are
`Spherical/RadialPowerResidues.lean`, `Spherical/RadialPowerResidueLaplacianIterate.lean` and
`Harmonic/RieszSymbolResidues.lean`.

* `rieszF_add`, `rieszG_add` — the source's computation on pp. 352–353:
  `F(α)F(β) + G(α)G(β) = ½(1^α 1^β + (−1)^α (−1)^β) = F(α + β)` and
  `F(α)G(β) + G(α)F(β) = G(α + β)` (`rieszF_mul_add_rieszG_mul`,
  `rieszF_mul_rieszG_add_rieszG_mul_rieszF`).
* `rieszF_eq_zero_iff`, `rieszG_eq_zero_iff` — for one branch `l = l'`, `F(α) = 0` exactly at the
  odd integers and `G(α) = 0` exactly at the even ones [DSS92, III.5.2, p. 351].
* `rieszSymbol_mul` — **the law (5.5)** `(−iy)^α (−iy)^β = (−iy)^{α+β}` at `y ≠ 0`
  [DSS92, III.5.2, (5.5), p. 348; pp. 352–353]; with `(−iy)^0 = 1` and `(−iy)^1 = −iy`
  (`rieszSymbol_zero`, `rieszSymbol_one`) it gives the symbol of (5.3),
  `(−iy)(−iy)^α = (−iy)^{α+1}` (`negIVec_mul_rieszSymbol`), and `(−iy)^k` for `k ∈ ℕ`
  (`rieszSymbol_natCast`).
* `rieszIdempotentPos`, `rieszIdempotentNeg` — `Ω± = ½(1 ∓ iω)` for a unit vector `ω`: idempotent,
  mutually annihilating, `Ω₊ + Ω₋ = 1` and `−iω Ω± = ±Ω±` [DSS92, III.5.2, p. 349], and the
  decomposition `(−iy)^α = 1^α ρ^α Ω₊ + (−1)^α ρ^α Ω₋`, `y = ρω`, with
  `(−iy)^α Ω₊ = 1^α ρ^α Ω₊` and `(−iy)^α Ω₋ = (−1)^α ρ^α Ω₋`
  (`rieszSymbol_eq_idempotent`, `rieszSymbol_mul_rieszIdempotentPos`,
  `rieszSymbol_mul_rieszIdempotentNeg`).
* `rieszKernel_eq_smoothDirac` — [DSS92, III.5.3, p. 356]: the kernel
  `R^{(α)}_m(x) = 2^α π^{−n/2} |x|^{−α−n} [F(α)Γ((n+α)/2)/Γ(−α/2) −
  G(α)Γ((n+α+1)/2)/Γ((1−α)/2) · x/|x|]` (`rieszKernel`) equals the first form
  `2^α π^{−n/2} [F(α)Γ((n+α)/2)/Γ(−α/2) |x|^{−α−n} + G(α)Γ((n+α−1)/2)/(2Γ((1−α)/2)) ∂|x|^{1−α−n}]`
  at `x ≠ 0`, for real `α ≠ 1 − n`, the Dirac derivative taken pointwise
  (`smoothDirac_euclideanNormSq_rpow`: `∂|x|^{1−α−n} = −(n + α − 1)|x|^{−α−n} x/|x|`). The
  inverse Fourier transforms that give the first form are not formalized. The source's last display
  prints `|x|^{α−m}`; the display before it and `∂|x|^{1−α−m}` give `|x|^{−α−m}`, used here.

The source prints `Ω± = ½(1 ∓ ω)` on p. 349; with that, `−iω Ω± = ±Ω±` fails. Its definition in
III.2.3 (p. 318) and its next display on p. 349 have `½(1 ∓ iω)`, which is used here.

The branches enter as two integers `a` (for `1^α`) and `b` (for `(−1)^α`), the same for every
exponent: the law (5.5) needs `1^α 1^β = 1^{α+β}`, which fails for the independent branches
`1^α = e^{2lπiα}`, `1^β = e^{2nπiβ}` written on p. 353.

See the reference key in `references.md`.
-/

noncomputable section

open Real TensorProduct

namespace CliffordAnalysis

/-! ### The branches `1^α`, `(−1)^α` and the coefficients `F`, `G` -/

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

/-! ### The symbol `(−iy)^α` in `ℂ ⊗ Cl_{0,n}` -/

variable {n : ℕ}

/-- The vector `−iy` in the complexified Clifford algebra `ℂ ⊗ Cl_{0,n}`. -/
def negIVec (y : EuclideanPoint n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  (-Complex.I) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) y

/-- **`(−iy)² = |y|²`**. -/
theorem negIVec_mul_self (y : EuclideanPoint n) :
    negIVec y * negIVec y =
      (euclideanNormSq y : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) := by
  rw [negIVec, Algebra.TensorProduct.tmul_mul_tmul, ι_mul_ι_self, tmul_smul,
    Algebra.TensorProduct.one_def, smul_tmul', smul_tmul']
  congr 1
  rw [smul_eq_mul, euclideanSqNorm, Complex.real_smul]
  push_cast
  linear_combination (-(euclideanNormSq y : ℂ)) * Complex.I_mul_I

theorem negIVec_smul (r : ℝ) (y : EuclideanPoint n) :
    negIVec (r • y) = (r : ℂ) • negIVec y := by
  rw [negIVec, negIVec, map_smul, tmul_smul, smul_tmul', smul_tmul', Complex.real_smul,
    smul_eq_mul]

/-- `ρ = |y|` as a complex number. -/
def rieszRadius (y : EuclideanPoint n) : ℂ :=
  (Real.sqrt (euclideanNormSq y) : ℂ)

theorem rieszRadius_ne_zero {y : EuclideanPoint n} (hy : y ≠ 0) : rieszRadius y ≠ 0 := by
  rw [rieszRadius, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
  exact lt_of_le_of_ne (euclideanNormSq_nonneg y) (euclideanNormSq_ne_zero hy).symm

theorem rieszRadius_sq (y : EuclideanPoint n) :
    rieszRadius y ^ 2 = (euclideanNormSq y : ℂ) := by
  rw [rieszRadius, ← Complex.ofReal_pow, Real.sq_sqrt (euclideanNormSq_nonneg y)]

/-- **The symbol `(−iy)^α = F(α) ρ^α + G(α) (−iy) ρ^{α−1}`** [DSS92, III.5.2, (5.9), p. 350],
`ρ = |y|`, on the branches `1^α = e^{2aπiα}`, `(−1)^α = e^{(2b+1)πiα}`. -/
def rieszSymbol (a b : ℤ) (α : ℂ) (y : EuclideanPoint n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  (rieszF a b α * rieszRadius y ^ α) • 1 + (rieszG a b α * rieszRadius y ^ (α - 1)) • negIVec y

/-- `(−iy)^0 = 1`. -/
theorem rieszSymbol_zero (a b : ℤ) (y : EuclideanPoint n) : rieszSymbol a b 0 y = 1 := by
  simp [rieszSymbol]

/-- `(−iy)^1 = −iy`, on every branch. -/
theorem rieszSymbol_one (a b : ℤ) (y : EuclideanPoint n) :
    rieszSymbol a b 1 y = negIVec y := by
  simp [rieszSymbol]

/-- **The law (5.5): `(−iy)^α (−iy)^β = (−iy)^{α+β}`** at `y ≠ 0` [DSS92, III.5.2, (5.5), p. 348;
pp. 352–353], for complex `α`, `β` and one choice of the branches for all exponents. The source
proves it in this form for `m` odd and continues analytically for `m` even; pointwise at `y ≠ 0`
the computation needs no parity. -/
theorem rieszSymbol_mul (a b : ℤ) (α β : ℂ) {y : EuclideanPoint n} (hy : y ≠ 0) :
    rieszSymbol a b α y * rieszSymbol a b β y = rieszSymbol a b (α + β) y := by
  have hρ := rieszRadius_ne_zero hy
  set ρ := rieszRadius y
  have e1 : ρ ^ α * ρ ^ β = ρ ^ (α + β) := (Complex.cpow_add _ _ hρ).symm
  have e2 : ρ ^ (α - 1) * ρ ^ (β - 1) * (euclideanNormSq y : ℂ) = ρ ^ (α + β) := by
    rw [← rieszRadius_sq, ← Complex.cpow_add _ _ hρ, ← Complex.cpow_natCast,
      ← Complex.cpow_add _ _ hρ]
    congr 1
    push_cast
    ring
  have e3 : ρ ^ α * ρ ^ (β - 1) = ρ ^ (α + β - 1) := by
    rw [← Complex.cpow_add _ _ hρ]
    ring_nf
  have e4 : ρ ^ (α - 1) * ρ ^ β = ρ ^ (α + β - 1) := by
    rw [← Complex.cpow_add _ _ hρ]
    ring_nf
  have hF : rieszF a b α * ρ ^ α * (rieszF a b β * ρ ^ β) +
      rieszG a b α * ρ ^ (α - 1) * (rieszG a b β * ρ ^ (β - 1)) * (euclideanNormSq y : ℂ) =
      rieszF a b (α + β) * ρ ^ (α + β) := by
    rw [rieszF_add]
    linear_combination (rieszF a b α * rieszF a b β) * e1 + (rieszG a b α * rieszG a b β) * e2
  have hG : rieszF a b α * ρ ^ α * (rieszG a b β * ρ ^ (β - 1)) +
      rieszG a b α * ρ ^ (α - 1) * (rieszF a b β * ρ ^ β) =
      rieszG a b (α + β) * ρ ^ (α + β - 1) := by
    rw [rieszG_add]
    linear_combination (rieszF a b α * rieszG a b β) * e3 + (rieszG a b α * rieszF a b β) * e4
  simp only [rieszSymbol]
  rw [← hF, ← hG]
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, negIVec_mul_self,
    smul_smul]
  module

/-- **The symbol of (5.3): `(−iy)(−iy)^α = (−iy)^{α+1}`** at `y ≠ 0`
[DSS92, III.5.1, (5.3), p. 348]. -/
theorem negIVec_mul_rieszSymbol (a b : ℤ) (α : ℂ) {y : EuclideanPoint n} (hy : y ≠ 0) :
    negIVec y * rieszSymbol a b α y = rieszSymbol a b (α + 1) y := by
  rw [← rieszSymbol_one a b y, rieszSymbol_mul a b _ _ hy, add_comm]

/-- **`(−iy)^k` for `k ∈ ℕ` is the `k`th power of `−iy`** at `y ≠ 0`, on every branch. -/
theorem rieszSymbol_natCast (a b : ℤ) (k : ℕ) {y : EuclideanPoint n} (hy : y ≠ 0) :
    rieszSymbol a b k y = negIVec y ^ k := by
  induction k with
  | zero => simpa using rieszSymbol_zero a b y
  | succ k ih =>
    rw [pow_succ', ← ih, negIVec_mul_rieszSymbol a b _ hy]
    push_cast
    rfl

/-! ### The idempotents `Ω± = ½(1 ∓ iω)` -/

/-- `Ω₊ = ½(1 − iω)` [DSS92, III.5.2, p. 349; III.2.3, p. 318]. -/
def rieszIdempotentPos (u : EuclideanPoint n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  (1 / 2 : ℂ) • (1 + negIVec u)

/-- `Ω₋ = ½(1 + iω)` [DSS92, III.5.2, p. 349; III.2.3, p. 318]. -/
def rieszIdempotentNeg (u : EuclideanPoint n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  (1 / 2 : ℂ) • (1 - negIVec u)

/-- **`Ω₊ + Ω₋ = 1`** [DSS92, III.5.2, p. 349]. -/
theorem rieszIdempotentPos_add_rieszIdempotentNeg (u : EuclideanPoint n) :
    rieszIdempotentPos u + rieszIdempotentNeg u = 1 := by
  rw [rieszIdempotentPos, rieszIdempotentNeg]
  module

/-- **`−iω Ω₊ = Ω₊`** for a unit vector `ω` [DSS92, III.5.2, p. 349]. -/
theorem negIVec_mul_rieszIdempotentPos {u : EuclideanPoint n} (hu : euclideanNormSq u = 1) :
    negIVec u * rieszIdempotentPos u = rieszIdempotentPos u := by
  rw [rieszIdempotentPos, mul_smul_comm, mul_add, mul_one, negIVec_mul_self, hu,
    Complex.ofReal_one, one_smul, add_comm]

/-- **`−iω Ω₋ = −Ω₋`** for a unit vector `ω` [DSS92, III.5.2, p. 349]. -/
theorem negIVec_mul_rieszIdempotentNeg {u : EuclideanPoint n} (hu : euclideanNormSq u = 1) :
    negIVec u * rieszIdempotentNeg u = -rieszIdempotentNeg u := by
  rw [rieszIdempotentNeg, mul_smul_comm, mul_sub, mul_one, negIVec_mul_self, hu,
    Complex.ofReal_one, one_smul]
  module

/-- **`Ω₊² = Ω₊`** for a unit vector `ω` [DSS92, III.2.3, p. 318]. -/
theorem rieszIdempotentPos_mul_self {u : EuclideanPoint n} (hu : euclideanNormSq u = 1) :
    rieszIdempotentPos u * rieszIdempotentPos u = rieszIdempotentPos u := by
  nth_rewrite 1 [rieszIdempotentPos]
  rw [smul_mul_assoc, add_mul, one_mul, negIVec_mul_rieszIdempotentPos hu]
  module

/-- **`Ω₋² = Ω₋`** for a unit vector `ω` [DSS92, III.2.3, p. 318]. -/
theorem rieszIdempotentNeg_mul_self {u : EuclideanPoint n} (hu : euclideanNormSq u = 1) :
    rieszIdempotentNeg u * rieszIdempotentNeg u = rieszIdempotentNeg u := by
  nth_rewrite 1 [rieszIdempotentNeg]
  rw [smul_mul_assoc, sub_mul, one_mul, negIVec_mul_rieszIdempotentNeg hu]
  module

/-- **`Ω₊ Ω₋ = 0`** for a unit vector `ω` [DSS92, III.2.3, p. 318]. -/
theorem rieszIdempotentPos_mul_rieszIdempotentNeg {u : EuclideanPoint n}
    (hu : euclideanNormSq u = 1) : rieszIdempotentPos u * rieszIdempotentNeg u = 0 := by
  rw [rieszIdempotentPos, smul_mul_assoc, add_mul, one_mul, negIVec_mul_rieszIdempotentNeg hu,
    add_neg_cancel, smul_zero]

/-- **`Ω₋ Ω₊ = 0`** for a unit vector `ω` [DSS92, III.2.3, p. 318]. -/
theorem rieszIdempotentNeg_mul_rieszIdempotentPos {u : EuclideanPoint n}
    (hu : euclideanNormSq u = 1) : rieszIdempotentNeg u * rieszIdempotentPos u = 0 := by
  rw [rieszIdempotentNeg, smul_mul_assoc, sub_mul, one_mul, negIVec_mul_rieszIdempotentPos hu,
    sub_self, smul_zero]

/-- The unit vector `ω = y/|y|` has `|ω|² = 1`. -/
theorem euclideanNormSq_inv_sqrt_smul {y : EuclideanPoint n} (hy : y ≠ 0) :
    euclideanNormSq ((Real.sqrt (euclideanNormSq y))⁻¹ • y) = 1 := by
  have hpos : 0 < euclideanNormSq y :=
    lt_of_le_of_ne (euclideanNormSq_nonneg y) (euclideanNormSq_ne_zero hy).symm
  have hsum : euclideanNormSq ((Real.sqrt (euclideanNormSq y))⁻¹ • y) =
      ((Real.sqrt (euclideanNormSq y))⁻¹) ^ 2 * euclideanNormSq y := by
    simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- **`(−iy)^α = 1^α ρ^α Ω₊ + (−1)^α ρ^α Ω₋`**, `y = ρω`, `ρ = |y| > 0`
[DSS92, III.5.2, p. 349]. -/
theorem rieszSymbol_eq_idempotent (a b : ℤ) (α : ℂ) {y : EuclideanPoint n} (hy : y ≠ 0) :
    rieszSymbol a b α y =
      (branchOnePow a α * rieszRadius y ^ α) •
          rieszIdempotentPos ((Real.sqrt (euclideanNormSq y))⁻¹ • y) +
        (branchNegOnePow b α * rieszRadius y ^ α) •
          rieszIdempotentNeg ((Real.sqrt (euclideanNormSq y))⁻¹ • y) := by
  have hρ := rieszRadius_ne_zero hy
  have hpow : rieszRadius y ^ α * ((Real.sqrt (euclideanNormSq y))⁻¹ : ℝ) =
      rieszRadius y ^ (α - 1) := by
    rw [Complex.cpow_sub _ _ hρ, Complex.cpow_one, Complex.ofReal_inv, div_eq_mul_inv]
    rfl
  rw [rieszIdempotentPos, rieszIdempotentNeg, negIVec_smul, rieszSymbol, rieszF, rieszG,
    ← hpow]
  module

/-- **`(−iy)^α Ω₊ = 1^α ρ^α Ω₊`**, `y = ρω` [DSS92, III.5.2, p. 349]. -/
theorem rieszSymbol_mul_rieszIdempotentPos (a b : ℤ) (α : ℂ) {y : EuclideanPoint n}
    (hy : y ≠ 0) :
    rieszSymbol a b α y * rieszIdempotentPos ((Real.sqrt (euclideanNormSq y))⁻¹ • y) =
      (branchOnePow a α * rieszRadius y ^ α) •
        rieszIdempotentPos ((Real.sqrt (euclideanNormSq y))⁻¹ • y) := by
  have hu := euclideanNormSq_inv_sqrt_smul hy
  rw [rieszSymbol_eq_idempotent a b α hy, add_mul, smul_mul_assoc, smul_mul_assoc,
    rieszIdempotentPos_mul_self hu, rieszIdempotentNeg_mul_rieszIdempotentPos hu, smul_zero,
    add_zero]

/-- **`(−iy)^α Ω₋ = (−1)^α ρ^α Ω₋`**, `y = ρω` [DSS92, III.5.2, p. 349]. -/
theorem rieszSymbol_mul_rieszIdempotentNeg (a b : ℤ) (α : ℂ) {y : EuclideanPoint n}
    (hy : y ≠ 0) :
    rieszSymbol a b α y * rieszIdempotentNeg ((Real.sqrt (euclideanNormSq y))⁻¹ • y) =
      (branchNegOnePow b α * rieszRadius y ^ α) •
        rieszIdempotentNeg ((Real.sqrt (euclideanNormSq y))⁻¹ • y) := by
  have hu := euclideanNormSq_inv_sqrt_smul hy
  rw [rieszSymbol_eq_idempotent a b α hy, add_mul, smul_mul_assoc, smul_mul_assoc,
    rieszIdempotentNeg_mul_self hu, rieszIdempotentPos_mul_rieszIdempotentNeg hu, smul_zero,
    zero_add]

/-! ### The kernel `R^{(α)}_m` -/

/-- **`D|x|^{1−α−n} = −(n + α − 1) |x|^{−α−n} x/|x|`** at `x ≠ 0`, `α` real
[DSS92, III.5.3, p. 356], with `|x|^s = (|x|²)^{s/2}`. -/
theorem smoothDirac_euclideanNormSq_rpow (α : ℝ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac (fun y => euclideanNormSq y ^ ((1 - α - n) / 2) •
        (1 : EuclideanCliffordAlgebra n)) x =
      (-(n + α - 1) * euclideanNormSq x ^ ((-α - n) / 2) *
        (Real.sqrt (euclideanNormSq x))⁻¹) • CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
  have hpos : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx).symm
  rw [smoothDirac_rpow_smul_apply hx (differentiableAt_const _)]
  have h0 : smoothDirac (fun _ : EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) x = 0 := by
    simp [smoothDirac]
  rw [h0, smul_zero, add_zero, mul_one]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, mul_assoc (-((n : ℝ) + α - 1)),
    ← Real.rpow_add hpos, show (-α - n) / 2 + -(1 / 2) = (1 - α - n) / 2 - 1 by ring]
  ring

/-- The coefficient identity behind the two forms of `R^{(α)}_m` [DSS92, III.5.3, p. 356]:
`Γ((n+α−1)/2)/(2Γ((1−α)/2)) · (−(n + α − 1)) = −Γ((n+α+1)/2)/Γ((1−α)/2)` for `α ≠ 1 − n`. -/
theorem gamma_div_mul_rieszKernel (α : ℂ) (h : (n : ℂ) + α - 1 ≠ 0) :
    Complex.Gamma ((n + α - 1) / 2) / (2 * Complex.Gamma ((1 - α) / 2)) * (-(n + α - 1)) =
      -(Complex.Gamma ((n + α + 1) / 2) / Complex.Gamma ((1 - α) / 2)) := by
  have hs : ((n : ℂ) + α - 1) / 2 ≠ 0 := div_ne_zero h two_ne_zero
  rw [show ((n : ℂ) + α + 1) / 2 = (n + α - 1) / 2 + 1 by ring, Complex.Gamma_add_one _ hs]
  ring

/-- **The kernel `R^{(α)}_m(x) = 2^α π^{−n/2} |x|^{−α−n} [F(α)Γ((n+α)/2)/Γ(−α/2) −
G(α)Γ((n+α+1)/2)/Γ((1−α)/2) · x/|x|]`** [DSS92, III.5.3, p. 356], at `x ≠ 0`, with the exponent
`−α − n` of the display before it (the last display prints `α − m`). -/
def rieszKernel (a b : ℤ) (α : ℂ) (x : EuclideanPoint n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  ((2 : ℂ) ^ α * (π : ℂ) ^ (-(n : ℂ) / 2) * rieszRadius x ^ (-α - n)) •
    ((rieszF a b α * Complex.Gamma ((n + α) / 2) / Complex.Gamma (-α / 2)) • 1 -
      (rieszG a b α * Complex.Gamma ((n + α + 1) / 2) / Complex.Gamma ((1 - α) / 2) *
        (rieszRadius x)⁻¹) • ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) x))

/-- **The two forms of `R^{(α)}_m` agree** [DSS92, III.5.3, p. 356]: at `x ≠ 0`, for real
`α ≠ 1 − n`, `R^{(α)}_m(x)` is
`2^α π^{−n/2} [F(α)Γ((n+α)/2)/Γ(−α/2) |x|^{−α−n} + G(α)Γ((n+α−1)/2)/(2Γ((1−α)/2)) D|x|^{1−α−n}]`,
the Dirac derivative taken pointwise. -/
theorem rieszKernel_eq_smoothDirac (a b : ℤ) (α : ℝ) (hα : (n : ℝ) + α - 1 ≠ 0)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    rieszKernel a b α x =
      ((2 : ℂ) ^ (α : ℂ) * (π : ℂ) ^ (-(n : ℂ) / 2)) •
        ((rieszF a b α * Complex.Gamma ((n + α) / 2) / Complex.Gamma (-α / 2) *
            rieszRadius x ^ (-(α : ℂ) - n)) • 1 +
          (rieszG a b α * Complex.Gamma ((n + α - 1) / 2) /
              (2 * Complex.Gamma ((1 - α) / 2))) •
            ((1 : ℂ) ⊗ₜ[ℝ] smoothDirac (fun y => euclideanNormSq y ^ ((1 - α - n) / 2) •
              (1 : EuclideanCliffordAlgebra n)) x)) := by
  have hpos : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx).symm
  have hρ := rieszRadius_ne_zero hx
  have hγ := gamma_div_mul_rieszKernel (n := n) (α : ℂ) (by exact_mod_cast hα)
  have hpow : ((euclideanNormSq x ^ ((-α - n) / 2) : ℝ) : ℂ) = rieszRadius x ^ (-(α : ℂ) - n) := by
    rw [rieszRadius, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
    congr 2
    ring
  have hsm : ∀ (r : ℝ) (v : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n), r • v = (r : ℂ) • v :=
    fun r v => (algebraMap_smul ℂ r v).symm
  rw [smoothDirac_euclideanNormSq_rpow α hx, tmul_smul, hsm, smul_smul]
  have hc : rieszG a b α * Complex.Gamma ((n + α - 1) / 2) / (2 * Complex.Gamma ((1 - α) / 2)) *
      ((-(n + α - 1) * euclideanNormSq x ^ ((-α - n) / 2) *
        (Real.sqrt (euclideanNormSq x))⁻¹ : ℝ) : ℂ) =
      rieszRadius x ^ (-(α : ℂ) - n) *
        -(rieszG a b α * Complex.Gamma ((n + α + 1) / 2) / Complex.Gamma ((1 - α) / 2) *
          (rieszRadius x)⁻¹) := by
    push_cast
    rw [hpow, rieszRadius]
    linear_combination (rieszG a b α * ((Real.sqrt (euclideanNormSq x) : ℂ)) ^ (-(α : ℂ) - n) *
      ((Real.sqrt (euclideanNormSq x) : ℂ))⁻¹) * hγ
  rw [hc, rieszKernel]
  module

end CliffordAnalysis

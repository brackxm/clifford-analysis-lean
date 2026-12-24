/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.Signum
public import CliffordAnalysis.Harmonic.Riesz.RieszSymbol
public import CliffordAnalysis.Polynomial.ComplexCliffordInner
public import Mathlib.RingTheory.TensorProduct.Free
public import CliffordAnalysis.Distribution.Basic

/-!
# The Clifford–Heaviside functions and functions of `ix`

[BDeSS05, §§2–3]: in the complex Clifford algebra `ℂ_m = ℂ ⊗ ℝ_{0,m}` the vector variable `x` gives
`ix` (`iVec`), with `(ix)² = |x|²` (`iVec_mul_self`), and the **Clifford–Heaviside functions**

`P⁺ = ½(1 + i x/|x|)`,  `P⁻ = ½(1 − i x/|x|)`

(`cliffordHeavisidePos`, `cliffordHeavisideNeg`), the idempotents `Ω∓` of
`Harmonic/Riesz/RieszSymbol.lean` at `ω = x/|x|` (`cliffordHeavisidePos_eq_rieszIdempotentNeg`).
For `x ≠ 0`: `P⁺ + P⁻ = 1`, `P⁺P⁻ = P⁻P⁺ = 0`, `(P^±)² = P^±`, `iω P^± = ±P^±` and `ix P^± = ±r P^±`,
`r = |x|`.

Hence `ix = r P⁺ − r P⁻` and `(ix)ʲ = rʲ P⁺ + (−r)ʲ P⁻` (`iVec_pow`), and for a polynomial `p` with
complex coefficients `p(ix) = p(r) P⁺ + p(−r) P⁻` (`aeval_iVec`); this holds at `x = 0` too, where
`ω = 0` and `P^± = ½`. For a power series `W(r) = ∑ bⱼ rʲ` converging at `±r`, the series
`W(ix) = ∑ bⱼ (ix)ʲ` (`iVecSeries`) converges to `W(r) P⁺ + W(−r) P⁻` (`hasSum_iVecSeries`), so
that `W(ix) P^± = P^± W(ix) = W(±r) P^±`: [BDeSS05, Proposition, (ii)–(iv)]; and `W(ix)` is
real-analytic in `B(0, ρ)` (`analyticOnNhd_iVecSeries`, Proposition (i)), its coordinates being
`E(|x|²) + O(|x|²) ix` for the even and odd parts `E`, `O` of the series. The topology on `ℂ_m`
is the one carried over from the coordinates in the basis `1 ⊗ e_A` (`complexCliffordBasis`), the
only Hausdorff vector topology of a finite-dimensional space.

The conjugation `c ⊗ a ↦ c̄ ⊗ ā` (`complexCliffordConj`) fixes `ix`, hence `P^±`, and sends
`p(ix)` to `p̄(ix)`, the conjugate coefficients (`complexCliffordConj_aeval_iVec`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℂₙ" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra n

/-! ### The vector `ix` and the direction `ω = x/|x|` (`unitDirection`, `0` at `x = 0`) -/

/-- The vector `ix = i ⊗ x` of the complex Clifford algebra `ℂ ⊗ ℝ_{0,n}`. -/
def iVec (x : EuclideanPoint n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  Complex.I ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) x

theorem iVec_eq_neg_negIVec (x : EuclideanPoint n) : iVec x = -negIVec x := by
  rw [iVec, negIVec, neg_tmul, neg_neg]

theorem iVec_eq_smul_negIVec (x : EuclideanPoint n) : iVec x = (-1 : ℂ) • negIVec x := by
  rw [iVec_eq_neg_negIVec, neg_one_smul]

/-- **`(ix)² = |x|²`**. -/
theorem iVec_mul_self (x : EuclideanPoint n) :
    iVec x * iVec x = (euclideanNormSq x : ℂ) • (1 : ℂₙ) := by
  rw [iVec_eq_smul_negIVec, smul_mul_smul_comm, negIVec_mul_self, smul_smul]
  norm_num

theorem iVec_smul (r : ℝ) (x : EuclideanPoint n) : iVec (r • x) = (r : ℂ) • iVec x := by
  rw [iVec_eq_neg_negIVec, iVec_eq_neg_negIVec, negIVec_smul, smul_neg]

@[simp]
theorem iVec_zero : iVec (0 : EuclideanPoint n) = 0 := by
  simp [iVec]

theorem iVec_neg (x : EuclideanPoint n) : iVec (-x) = -iVec x := by
  rw [iVec, iVec, map_neg, tmul_neg]

theorem euclideanNormSq_unitDirection {x : EuclideanPoint n} (hx : x ≠ 0) :
    euclideanNormSq (unitDirection x) = 1 :=
  euclideanNormSq_inv_sqrt_smul hx

/-- `x = r ω`, also at `x = 0`. -/
theorem euclideanNorm_smul_unitDirection (x : EuclideanPoint n) :
    euclideanNorm x • unitDirection x = x := by
  by_cases hx : x = 0
  · simp [hx, unitDirection]
  · rw [unitDirection, smul_smul, mul_inv_cancel₀ (euclideanNorm_ne_zero hx), one_smul]

theorem unitDirection_neg (x : EuclideanPoint n) : unitDirection (-x) = -unitDirection x := by
  rw [unitDirection, unitDirection, euclideanNorm_neg, smul_neg]

/-- `ix = r · iω`. -/
theorem iVec_eq_smul_iVec_unitDirection (x : EuclideanPoint n) :
    iVec x = (euclideanNorm x : ℂ) • iVec (unitDirection x) := by
  rw [← iVec_smul, euclideanNorm_smul_unitDirection]

/-! ### The Clifford–Heaviside functions -/

/-- **The Clifford–Heaviside function `P⁺ = ½(1 + i x/|x|)`** [BDeSS05, §2]. -/
def cliffordHeavisidePos (x : EuclideanPoint n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  (1 / 2 : ℂ) • (1 + iVec (unitDirection x))

/-- **The Clifford–Heaviside function `P⁻ = ½(1 − i x/|x|)`** [BDeSS05, §2]. -/
def cliffordHeavisideNeg (x : EuclideanPoint n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  (1 / 2 : ℂ) • (1 - iVec (unitDirection x))

/-- `P⁺` is the idempotent `Ω₋ = ½(1 + iω)` of [DSS92, III.5.2]. -/
theorem cliffordHeavisidePos_eq_rieszIdempotentNeg (x : EuclideanPoint n) :
    cliffordHeavisidePos x = rieszIdempotentNeg (unitDirection x) := by
  rw [cliffordHeavisidePos, rieszIdempotentNeg, iVec_eq_neg_negIVec, sub_eq_add_neg]

/-- `P⁻` is the idempotent `Ω₊ = ½(1 − iω)` of [DSS92, III.5.2]. -/
theorem cliffordHeavisideNeg_eq_rieszIdempotentPos (x : EuclideanPoint n) :
    cliffordHeavisideNeg x = rieszIdempotentPos (unitDirection x) := by
  rw [cliffordHeavisideNeg, rieszIdempotentPos, iVec_eq_neg_negIVec, sub_neg_eq_add]

/-- **`P⁺ + P⁻ = 1`**. -/
theorem cliffordHeavisidePos_add_cliffordHeavisideNeg (x : EuclideanPoint n) :
    cliffordHeavisidePos x + cliffordHeavisideNeg x = 1 := by
  rw [cliffordHeavisidePos, cliffordHeavisideNeg]
  module

/-- `P⁺ − P⁻ = iω`. -/
theorem cliffordHeavisidePos_sub_cliffordHeavisideNeg (x : EuclideanPoint n) :
    cliffordHeavisidePos x - cliffordHeavisideNeg x = iVec (unitDirection x) := by
  rw [cliffordHeavisidePos, cliffordHeavisideNeg]
  module

theorem cliffordHeavisidePos_mul_self {x : EuclideanPoint n} (hx : x ≠ 0) :
    cliffordHeavisidePos x * cliffordHeavisidePos x = cliffordHeavisidePos x := by
  rw [cliffordHeavisidePos_eq_rieszIdempotentNeg,
    rieszIdempotentNeg_mul_self (euclideanNormSq_unitDirection hx)]

theorem cliffordHeavisideNeg_mul_self {x : EuclideanPoint n} (hx : x ≠ 0) :
    cliffordHeavisideNeg x * cliffordHeavisideNeg x = cliffordHeavisideNeg x := by
  rw [cliffordHeavisideNeg_eq_rieszIdempotentPos,
    rieszIdempotentPos_mul_self (euclideanNormSq_unitDirection hx)]

theorem cliffordHeavisidePos_mul_cliffordHeavisideNeg {x : EuclideanPoint n} (hx : x ≠ 0) :
    cliffordHeavisidePos x * cliffordHeavisideNeg x = 0 := by
  rw [cliffordHeavisidePos_eq_rieszIdempotentNeg, cliffordHeavisideNeg_eq_rieszIdempotentPos,
    rieszIdempotentNeg_mul_rieszIdempotentPos (euclideanNormSq_unitDirection hx)]

theorem cliffordHeavisideNeg_mul_cliffordHeavisidePos {x : EuclideanPoint n} (hx : x ≠ 0) :
    cliffordHeavisideNeg x * cliffordHeavisidePos x = 0 := by
  rw [cliffordHeavisidePos_eq_rieszIdempotentNeg, cliffordHeavisideNeg_eq_rieszIdempotentPos,
    rieszIdempotentPos_mul_rieszIdempotentNeg (euclideanNormSq_unitDirection hx)]

/-- **`iω P⁺ = P⁺`**. -/
theorem iVec_unitDirection_mul_cliffordHeavisidePos {x : EuclideanPoint n} (hx : x ≠ 0) :
    iVec (unitDirection x) * cliffordHeavisidePos x = cliffordHeavisidePos x := by
  rw [iVec_eq_smul_negIVec, cliffordHeavisidePos_eq_rieszIdempotentNeg, smul_mul_assoc,
    negIVec_mul_rieszIdempotentNeg (euclideanNormSq_unitDirection hx), smul_neg, neg_one_smul,
    neg_neg]

/-- **`iω P⁻ = −P⁻`**. -/
theorem iVec_unitDirection_mul_cliffordHeavisideNeg {x : EuclideanPoint n} (hx : x ≠ 0) :
    iVec (unitDirection x) * cliffordHeavisideNeg x = -cliffordHeavisideNeg x := by
  rw [iVec_eq_smul_negIVec, cliffordHeavisideNeg_eq_rieszIdempotentPos, smul_mul_assoc,
    negIVec_mul_rieszIdempotentPos (euclideanNormSq_unitDirection hx), neg_one_smul]

/-- **`ix P⁺ = r P⁺`**. -/
theorem iVec_mul_cliffordHeavisidePos {x : EuclideanPoint n} (hx : x ≠ 0) :
    iVec x * cliffordHeavisidePos x = (euclideanNorm x : ℂ) • cliffordHeavisidePos x := by
  rw [iVec_eq_smul_iVec_unitDirection, smul_mul_assoc,
    iVec_unitDirection_mul_cliffordHeavisidePos hx]

/-- **`ix P⁻ = −r P⁻`**. -/
theorem iVec_mul_cliffordHeavisideNeg {x : EuclideanPoint n} (hx : x ≠ 0) :
    iVec x * cliffordHeavisideNeg x = -((euclideanNorm x : ℂ) • cliffordHeavisideNeg x) := by
  rw [iVec_eq_smul_iVec_unitDirection, smul_mul_assoc,
    iVec_unitDirection_mul_cliffordHeavisideNeg hx, smul_neg]

/-- **The relations of the Clifford–Heaviside functions** [BDeSS05, §2]: for `x ≠ 0`,
`P⁺ + P⁻ = 1`, `P⁺P⁻ = P⁻P⁺ = 0`, `(P⁺)² = P⁺`, `(P⁻)² = P⁻`. -/
theorem cliffordHeaviside_relations {x : EuclideanPoint n} (hx : x ≠ 0) :
    cliffordHeavisidePos x + cliffordHeavisideNeg x = 1 ∧
      cliffordHeavisidePos x * cliffordHeavisideNeg x = 0 ∧
      cliffordHeavisideNeg x * cliffordHeavisidePos x = 0 ∧
      cliffordHeavisidePos x * cliffordHeavisidePos x = cliffordHeavisidePos x ∧
      cliffordHeavisideNeg x * cliffordHeavisideNeg x = cliffordHeavisideNeg x :=
  ⟨cliffordHeavisidePos_add_cliffordHeavisideNeg x, cliffordHeavisidePos_mul_cliffordHeavisideNeg hx,
    cliffordHeavisideNeg_mul_cliffordHeavisidePos hx, cliffordHeavisidePos_mul_self hx,
    cliffordHeavisideNeg_mul_self hx⟩

/-- **`iω P^± = ±P^±` and `ix P^± = ±r P^±`** [BDeSS05, §2], `x ≠ 0`. -/
theorem cliffordHeaviside_eigen {x : EuclideanPoint n} (hx : x ≠ 0) :
    iVec (unitDirection x) * cliffordHeavisidePos x = cliffordHeavisidePos x ∧
      iVec (unitDirection x) * cliffordHeavisideNeg x = -cliffordHeavisideNeg x ∧
      iVec x * cliffordHeavisidePos x = (euclideanNorm x : ℂ) • cliffordHeavisidePos x ∧
      iVec x * cliffordHeavisideNeg x = -((euclideanNorm x : ℂ) • cliffordHeavisideNeg x) :=
  ⟨iVec_unitDirection_mul_cliffordHeavisidePos hx, iVec_unitDirection_mul_cliffordHeavisideNeg hx,
    iVec_mul_cliffordHeavisidePos hx, iVec_mul_cliffordHeavisideNeg hx⟩

/-- `ix = r P⁺ − r P⁻`, also at `x = 0`. -/
theorem iVec_eq_cliffordHeaviside (x : EuclideanPoint n) :
    iVec x = (euclideanNorm x : ℂ) • cliffordHeavisidePos x -
      (euclideanNorm x : ℂ) • cliffordHeavisideNeg x := by
  rw [← smul_sub, cliffordHeavisidePos_sub_cliffordHeavisideNeg, iVec_eq_smul_iVec_unitDirection]

/-! ### Polynomials in `ix` -/

/-- **`(ix)ʲ = rʲ P⁺ + (−r)ʲ P⁻`**, also at `x = 0`. -/
theorem iVec_pow (x : EuclideanPoint n) (j : ℕ) :
    iVec x ^ j = ((euclideanNorm x : ℂ) ^ j) • cliffordHeavisidePos x +
      ((-(euclideanNorm x : ℂ)) ^ j) • cliffordHeavisideNeg x := by
  by_cases hx : x = 0
  · subst hx
    rcases j with _ | j
    · simp [cliffordHeavisidePos_add_cliffordHeavisideNeg]
    · simp [euclideanNorm, euclideanNormSq]
  induction j with
  | zero => simp [cliffordHeavisidePos_add_cliffordHeavisideNeg]
  | succ j ih =>
    rw [pow_succ', ih, mul_add, mul_smul_comm, mul_smul_comm, iVec_mul_cliffordHeavisidePos hx,
      iVec_mul_cliffordHeavisideNeg hx, smul_smul, smul_neg, smul_smul, pow_succ, pow_succ]
    module

/-- **`p(ix) = p(r) P⁺ + p(−r) P⁻`** for a polynomial with complex coefficients, also at `x = 0`. -/
theorem aeval_iVec (p : ℂ[X]) (x : EuclideanPoint n) :
    aeval (iVec x) p = p.eval (euclideanNorm x : ℂ) • cliffordHeavisidePos x +
      p.eval (-(euclideanNorm x : ℂ)) • cliffordHeavisideNeg x := by
  rw [aeval_eq_sum_range, eval_eq_sum_range, eval_eq_sum_range, Finset.sum_smul, Finset.sum_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iVec_pow, smul_add, smul_smul, smul_smul]

/-- `P^±` commute with `p(ix)` and pick out `p(±r)`: `p(ix) P⁺ = P⁺ p(ix) = p(r) P⁺`. -/
theorem aeval_iVec_mul_cliffordHeavisidePos (p : ℂ[X]) {x : EuclideanPoint n} (hx : x ≠ 0) :
    aeval (iVec x) p * cliffordHeavisidePos x =
      p.eval (euclideanNorm x : ℂ) • cliffordHeavisidePos x := by
  rw [aeval_iVec, add_mul, smul_mul_assoc, smul_mul_assoc, cliffordHeavisidePos_mul_self hx,
    cliffordHeavisideNeg_mul_cliffordHeavisidePos hx, smul_zero, add_zero]

theorem cliffordHeavisidePos_mul_aeval_iVec (p : ℂ[X]) {x : EuclideanPoint n} (hx : x ≠ 0) :
    cliffordHeavisidePos x * aeval (iVec x) p =
      p.eval (euclideanNorm x : ℂ) • cliffordHeavisidePos x := by
  rw [aeval_iVec, mul_add, mul_smul_comm, mul_smul_comm, cliffordHeavisidePos_mul_self hx,
    cliffordHeavisidePos_mul_cliffordHeavisideNeg hx, smul_zero, add_zero]

theorem aeval_iVec_mul_cliffordHeavisideNeg (p : ℂ[X]) {x : EuclideanPoint n} (hx : x ≠ 0) :
    aeval (iVec x) p * cliffordHeavisideNeg x =
      p.eval (-(euclideanNorm x : ℂ)) • cliffordHeavisideNeg x := by
  rw [aeval_iVec, add_mul, smul_mul_assoc, smul_mul_assoc, cliffordHeavisideNeg_mul_self hx,
    cliffordHeavisidePos_mul_cliffordHeavisideNeg hx, smul_zero, zero_add]

theorem cliffordHeavisideNeg_mul_aeval_iVec (p : ℂ[X]) {x : EuclideanPoint n} (hx : x ≠ 0) :
    cliffordHeavisideNeg x * aeval (iVec x) p =
      p.eval (-(euclideanNorm x : ℂ)) • cliffordHeavisideNeg x := by
  rw [aeval_iVec, mul_add, mul_smul_comm, mul_smul_comm, cliffordHeavisideNeg_mul_self hx,
    cliffordHeavisideNeg_mul_cliffordHeavisidePos hx, smul_zero, zero_add]

/-- Two elements `a P⁺ + b P⁻` multiply coordinatewise. -/
theorem cliffordHeaviside_mul {x : EuclideanPoint n} (hx : x ≠ 0) (a b c d : ℂ) :
    (a • cliffordHeavisidePos x + b • cliffordHeavisideNeg x) *
        (c • cliffordHeavisidePos x + d • cliffordHeavisideNeg x) =
      (a * c) • cliffordHeavisidePos x + (b * d) • cliffordHeavisideNeg x := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, cliffordHeavisidePos_mul_self hx,
    cliffordHeavisideNeg_mul_self hx, cliffordHeavisidePos_mul_cliffordHeavisideNeg hx,
    cliffordHeavisideNeg_mul_cliffordHeavisidePos hx, smul_zero, add_zero, zero_add]

/-! ### The conjugation -/

theorem complexCliffordConj_smul (c : ℂ) (y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexCliffordConj n (c • y) = starRingEnd ℂ c • complexCliffordConj n y := by
  induction y using TensorProduct.inductionOn with
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
  | tmul d a =>
    rw [smul_tmul', complexCliffordConj_tmul, complexCliffordConj_tmul, smul_tmul', smul_eq_mul,
      smul_eq_mul, map_mul]

@[simp]
theorem complexCliffordConj_one : complexCliffordConj n (1 : ℂₙ) = 1 := by
  rw [Algebra.TensorProduct.one_def, complexCliffordConj_tmul, map_one, cliffordConj_one]

/-- **`ix` is self-conjugate**: `\overline{i x} = (−i)(−x) = ix`. -/
@[simp]
theorem complexCliffordConj_iVec (x : EuclideanPoint n) : complexCliffordConj n (iVec x) = iVec x := by
  rw [iVec, complexCliffordConj_tmul, cliffordConj_ι, Complex.conj_I, tmul_neg, neg_tmul, neg_neg]

theorem complexCliffordConj_cliffordHeavisidePos (x : EuclideanPoint n) :
    complexCliffordConj n (cliffordHeavisidePos x) = cliffordHeavisidePos x := by
  rw [cliffordHeavisidePos, complexCliffordConj_smul, map_add, complexCliffordConj_one,
    complexCliffordConj_iVec, map_div₀, map_one, map_ofNat]

theorem complexCliffordConj_cliffordHeavisideNeg (x : EuclideanPoint n) :
    complexCliffordConj n (cliffordHeavisideNeg x) = cliffordHeavisideNeg x := by
  rw [cliffordHeavisideNeg, complexCliffordConj_smul, map_sub, complexCliffordConj_one,
    complexCliffordConj_iVec, map_div₀, map_one, map_ofNat]

/-- **`\overline{p(ix)} = p̄(r) P⁺ + p̄(−r) P⁻`**, the conjugate coefficients. -/
theorem complexCliffordConj_aeval_iVec (p : ℂ[X]) (x : EuclideanPoint n) :
    complexCliffordConj n (aeval (iVec x) p) =
      starRingEnd ℂ (p.eval (euclideanNorm x : ℂ)) • cliffordHeavisidePos x +
        starRingEnd ℂ (p.eval (-(euclideanNorm x : ℂ))) • cliffordHeavisideNeg x := by
  rw [aeval_iVec, map_add, complexCliffordConj_smul, complexCliffordConj_smul,
    complexCliffordConj_cliffordHeavisidePos, complexCliffordConj_cliffordHeavisideNeg]

/-! ### Power series in `ix` -/

/-- The basis `1 ⊗ e_A` of `ℂ ⊗ ℝ_{0,n}` over `ℂ`. -/
def complexCliffordBasis (n : ℕ) :
    Module.Basis (Finset (Fin n)) ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :=
  Algebra.TensorProduct.basis ℂ (euclideanCliffordBasis n)

/-- The topology of `ℂ ⊗ ℝ_{0,n}`, carried over from its coordinates in the basis `1 ⊗ e_A`. -/
instance : TopologicalSpace (ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :=
  TopologicalSpace.induced (complexCliffordBasis n).equivFun inferInstance

theorem isInducing_complexCliffordBasis_equivFun :
    IsInducing (complexCliffordBasis n).equivFun :=
  IsInducing.induced _

instance : T2Space (ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :=
  (IsEmbedding.mk isInducing_complexCliffordBasis_equivFun
    (complexCliffordBasis n).equivFun.injective).t2Space

/-- A `ℂ`-linear map into `ℂ ⊗ ℝ_{0,n}` from a finite-dimensional normed space is continuous. -/
theorem LinearMap.continuous_into_complexClifford {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : E →ₗ[ℂ] ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    Continuous L :=
  continuous_induced_rng.2
    (((complexCliffordBasis n).equivFun.toLinearMap.comp L).continuous_of_finiteDimensional)

/-- **`W(ix) = ∑ⱼ bⱼ (ix)ʲ`** [BDeSS05, §3, Definition], the power series `W(r) = ∑ bⱼ rʲ`
evaluated at `ix`. -/
def iVecSeries (b : ℕ → ℂ) (x : EuclideanPoint n) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  ∑' j, b j • iVec x ^ j

/-- **`W(ix) = W(r) P⁺ + W(−r) P⁻`**: where the series of `W` converges at `r` and `−r`, the
series `∑ bⱼ (ix)ʲ` converges to `W(r) P⁺ + W(−r) P⁻`. -/
theorem hasSum_iVecSeries {b : ℕ → ℂ} {W : ℝ → ℂ} (x : EuclideanPoint n)
    (hp : HasSum (fun j => b j * (euclideanNorm x : ℂ) ^ j) (W (euclideanNorm x)))
    (hm : HasSum (fun j => b j * (-(euclideanNorm x : ℂ)) ^ j) (W (-euclideanNorm x))) :
    HasSum (fun j => b j • iVec x ^ j)
      (W (euclideanNorm x) • cliffordHeavisidePos x +
        W (-euclideanNorm x) • cliffordHeavisideNeg x) := by
  set L : ℂ × ℂ →ₗ[ℂ] ℂₙ := (LinearMap.toSpanSingleton ℂ ℂₙ (cliffordHeavisidePos x)).coprod
    (LinearMap.toSpanSingleton ℂ ℂₙ (cliffordHeavisideNeg x))
  have hL : ∀ u v : ℂ, L (u, v) = u • cliffordHeavisidePos x + v • cliffordHeavisideNeg x :=
    fun u v => rfl
  have h := (hp.prodMk hm).map L (LinearMap.continuous_into_complexClifford L)
  rw [hL] at h
  convert h using 1
  funext j
  simp only [Function.comp_apply, hL, iVec_pow, smul_add, smul_smul]

/-- The value of `W(ix)`, by `hasSum_iVecSeries`. -/
theorem iVecSeries_eq {b : ℕ → ℂ} {W : ℝ → ℂ} (x : EuclideanPoint n)
    (hp : HasSum (fun j => b j * (euclideanNorm x : ℂ) ^ j) (W (euclideanNorm x)))
    (hm : HasSum (fun j => b j * (-(euclideanNorm x : ℂ)) ^ j) (W (-euclideanNorm x))) :
    iVecSeries b x = W (euclideanNorm x) • cliffordHeavisidePos x +
      W (-euclideanNorm x) • cliffordHeavisideNeg x :=
  (hasSum_iVecSeries x hp hm).tsum_eq

/-- The value of `W(ix)` for a series converging on the whole line. -/
theorem iVecSeries_eq_of_forall {b : ℕ → ℂ} {W : ℝ → ℂ}
    (hW : ∀ r : ℝ, HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) (x : EuclideanPoint n) :
    iVecSeries b x = W (euclideanNorm x) • cliffordHeavisidePos x +
      W (-euclideanNorm x) • cliffordHeavisideNeg x := by
  have hm := hW (-euclideanNorm x)
  push_cast at hm
  exact iVecSeries_eq x (hW _) hm

/-- `−(r : ℂ) = ((−r : ℝ) : ℂ)`, to feed the series hypothesis at `−r`. -/
theorem hasSum_neg_of_forall {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {r : ℝ} (hr : |r| < ρ) :
    HasSum (fun j => b j * (-(r : ℂ)) ^ j) (W (-r)) := by
  have h := hW (-r) (by rwa [abs_neg])
  push_cast at h
  exact h

/-- [BDeSS05, Proposition (iv)]: `W(ix) = W(r) P⁺ + W(−r) P⁻` in `B(0, ρ)` when `∑ bⱼ rʲ = W(r)`
on `]−ρ, ρ[`. -/
theorem iVecSeries_eq_of_lt {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {x : EuclideanPoint n}
    (hx : euclideanNorm x < ρ) :
    iVecSeries b x = W (euclideanNorm x) • cliffordHeavisidePos x +
      W (-euclideanNorm x) • cliffordHeavisideNeg x := by
  have h0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  have hr : |euclideanNorm x| < ρ := by rwa [abs_of_nonneg h0]
  exact iVecSeries_eq x (hW _ hr) (hasSum_neg_of_forall hW hr)

/-- [BDeSS05, Proposition (ii)]: `W(ix) P⁺ = P⁺ W(ix) = W(r) P⁺` in `B(0, ρ)`, `x ≠ 0`. -/
theorem iVecSeries_mul_cliffordHeavisidePos {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {x : EuclideanPoint n}
    (hx : euclideanNorm x < ρ) (hx0 : x ≠ 0) :
    iVecSeries b x * cliffordHeavisidePos x = cliffordHeavisidePos x * iVecSeries b x ∧
      cliffordHeavisidePos x * iVecSeries b x = W (euclideanNorm x) • cliffordHeavisidePos x := by
  rw [iVecSeries_eq_of_lt hW hx]
  have e1 := cliffordHeaviside_mul hx0 (W (euclideanNorm x)) (W (-euclideanNorm x)) 1 0
  have e2 := cliffordHeaviside_mul hx0 1 0 (W (euclideanNorm x)) (W (-euclideanNorm x))
  simp only [one_smul, zero_smul, add_zero, mul_one, mul_zero, one_mul, zero_mul] at e1 e2
  exact ⟨e1.trans e2.symm, e2⟩

/-- [BDeSS05, Proposition (iii)]: `W(ix) P⁻ = P⁻ W(ix) = W(−r) P⁻` in `B(0, ρ)`, `x ≠ 0`. -/
theorem iVecSeries_mul_cliffordHeavisideNeg {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {x : EuclideanPoint n}
    (hx : euclideanNorm x < ρ) (hx0 : x ≠ 0) :
    iVecSeries b x * cliffordHeavisideNeg x = cliffordHeavisideNeg x * iVecSeries b x ∧
      cliffordHeavisideNeg x * iVecSeries b x = W (-euclideanNorm x) • cliffordHeavisideNeg x := by
  rw [iVecSeries_eq_of_lt hW hx]
  have e1 := cliffordHeaviside_mul hx0 (W (euclideanNorm x)) (W (-euclideanNorm x)) 0 1
  have e2 := cliffordHeaviside_mul hx0 0 1 (W (euclideanNorm x)) (W (-euclideanNorm x))
  simp only [one_smul, zero_smul, zero_add, mul_one, mul_zero, one_mul, zero_mul] at e1 e2
  exact ⟨e1.trans e2.symm, e2⟩

/-! ### Proposition (i): `W(ix)` is real-analytic -/

/-- A power series `∑ cₖ sᵏ` with `∑ cₖ t^{2k+e}` summable, `t > 0`, has radius at least `t²`. -/
private theorem le_radius_ofScalars_of_summable {c : ℕ → ℂ} {t : ℝ} (ht : 0 < t) (e : ℕ)
    (hc : Summable fun k => c k * (t : ℂ) ^ (2 * k + e)) :
    ((t ^ 2).toNNReal : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
  have h := (hc.tendsto_atTop_zero.norm).div_const (t ^ e)
  rw [norm_zero, zero_div] at h
  refine h.congr fun k => ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ (sq_nonneg t), norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg ht.le, pow_add, pow_mul]
  field_simp

/-- `W(ix) = E(|x|²) + O(|x|²) ix` in `B(0, ρ)`, `E(s) = ∑ b_{2k} sᵏ`, `O(s) = ∑ b_{2k+1} sᵏ`. -/
private theorem iVecSeries_eq_even_odd {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) {y : EuclideanPoint n}
    (hy : euclideanNorm y < ρ) :
    iVecSeries b y = (∑' k, b (2 * k) * (euclideanNormSq y : ℂ) ^ k) • (1 : ℂₙ) +
      (∑' k, b (2 * k + 1) * (euclideanNormSq y : ℂ) ^ k) • iVec y := by
  have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
  have hr : |euclideanNorm y| < ρ := by rwa [abs_of_nonneg h0]
  have hsq : (euclideanNormSq y : ℂ) = (euclideanNorm y : ℂ) ^ 2 := by
    rw [← sq_euclideanNorm]; push_cast; rfl
  set r := euclideanNorm y
  have hp := hW r hr
  have hm := hasSum_neg_of_forall hW hr
  set SE := ∑' k, b (2 * k) * (r : ℂ) ^ (2 * k)
  set SO := ∑' k, b (2 * k + 1) * (r : ℂ) ^ (2 * k + 1)
  have hE : HasSum (fun k => b (2 * k) * (r : ℂ) ^ (2 * k)) SE :=
    (hp.summable.comp_injective (i := fun k => 2 * k)
      (fun a b (h : 2 * a = 2 * b) => by omega)).hasSum
  have hO : HasSum (fun k => b (2 * k + 1) * (r : ℂ) ^ (2 * k + 1)) SO :=
    (hp.summable.comp_injective (i := fun k => 2 * k + 1)
      (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)).hasSum
  have hW1 : W r = SE + SO := hp.unique (hE.even_add_odd hO)
  have hW2 : W (-r) = SE - SO := by
    refine hm.unique ?_
    rw [sub_eq_add_neg]
    refine HasSum.even_add_odd (f := fun j => b j * (-(r : ℂ)) ^ j) ?_ ?_
    · have e : (fun k => b (2 * k) * (-(r : ℂ)) ^ (2 * k)) =
          fun k => b (2 * k) * (r : ℂ) ^ (2 * k) :=
        funext fun k => by rw [(even_two_mul k).neg_pow]
      exact e ▸ hE
    · have e : (fun k => b (2 * k + 1) * (-(r : ℂ)) ^ (2 * k + 1)) =
          fun k => -(b (2 * k + 1) * (r : ℂ) ^ (2 * k + 1)) :=
        funext fun k => by rw [(odd_two_mul_add_one k).neg_pow, mul_neg]
      exact e ▸ hO.neg
  have hP : ∀ a c : ℂ, a • cliffordHeavisidePos y + c • cliffordHeavisideNeg y =
      ((a + c) / 2) • (1 : ℂₙ) + ((a - c) / 2) • iVec (unitDirection y) := fun a c => by
    rw [cliffordHeavisidePos, cliffordHeavisideNeg]; module
  rw [iVecSeries_eq_of_lt hW hy, hP, iVec_eq_smul_iVec_unitDirection y, smul_smul, hW1, hW2, hsq, ← tsum_mul_right,
    show (∑' k, b (2 * k) * ((r : ℂ) ^ 2) ^ k) = SE from tsum_congr fun k => by rw [← pow_mul],
    show (∑' k, b (2 * k + 1) * ((r : ℂ) ^ 2) ^ k * r) = SO from
      tsum_congr fun k => by rw [← pow_mul, pow_succ, mul_assoc]]
  congr 2 <;> ring

/-- **[BDeSS05, Proposition (i)]**, also [BDeSS04d, Proposition (i)]: if `W(r) = ∑ bⱼ rʲ` on `]−ρ, ρ[`, then `W(ix)` is
real-analytic in `(x₁, …, x_m)` on `B(0, ρ)`: its coordinates in the basis `1 ⊗ e_A`
(`complexCliffordBasis`) are. By `W(ix) = E(|x|²) + O(|x|²) ix` with the even and odd parts
`E(s) = ∑ b_{2k} sᵏ`, `O(s) = ∑ b_{2k+1} sᵏ`, power series of radius at least `ρ²`. -/
theorem analyticOnNhd_iVecSeries {b : ℕ → ℂ} {W : ℝ → ℂ} {ρ : ℝ}
    (hW : ∀ r : ℝ, |r| < ρ → HasSum (fun j => b j * (r : ℂ) ^ j) (W r)) :
    AnalyticOnNhd ℝ (fun x => (complexCliffordBasis n).equivFun (iVecSeries b x))
      {x : EuclideanPoint n | euclideanNorm x < ρ} := by
  intro x hx
  obtain ⟨t, hxt, htρ⟩ := exists_between (show euclideanNorm x < ρ from hx)
  have ht0 : 0 < t := lt_of_le_of_lt (Real.sqrt_nonneg _) hxt
  have hs := (hW t (by rwa [abs_of_pos ht0])).summable
  have hsE : Summable fun k => b (2 * k) * (t : ℂ) ^ (2 * k + 0) :=
    hs.comp_injective (i := fun k => 2 * k) (fun a b (h : 2 * a = 2 * b) => by omega)
  have hsO : Summable fun k => b (2 * k + 1) * (t : ℂ) ^ (2 * k + 1) :=
    hs.comp_injective (i := fun k => 2 * k + 1) fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega
  have hq : AnalyticAt ℝ (Complex.ofRealCLM ∘ euclideanNormSq (n := n)) x := by
    have h : AnalyticAt ℝ (fun y : EuclideanPoint n => ∑ i, y i ^ 2) x :=
      Finset.analyticAt_fun_sum _ fun i _ =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt x).pow 2
    exact (Complex.ofRealCLM.analyticAt _).comp h
  have hmem : ∀ e : ℕ, ((t ^ 2).toNNReal : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ fun k => b (2 * k + e)).radius →
      AnalyticAt ℝ (fun y : EuclideanPoint n => FormalMultilinearSeries.ofScalarsSum
        (E := ℂ) (fun k => b (2 * k + e)) (euclideanNormSq y : ℂ)) x := by
    intro e he
    have hz : ((euclideanNormSq x : ℂ)) ∈ Metric.eball (0 : ℂ)
        (FormalMultilinearSeries.ofScalars ℂ fun k => b (2 * k + e)).radius := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ?_) he
      rw [Real.lt_toNNReal_iff_coe_lt, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (euclideanNormSq_nonneg x), ← sq_euclideanNorm]
      exact pow_lt_pow_left₀ hxt (Real.sqrt_nonneg _) two_ne_zero
    have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ fun k => b (2 * k + e)).radius :=
      lt_of_le_of_lt bot_le hz
    have ha := ((FormalMultilinearSeries.ofScalars ℂ fun k => b (2 * k + e)).hasFPowerSeriesOnBall
      hpos).analyticAt_of_mem hz
    exact (ha.restrictScalars (𝕜 := ℝ)).comp_of_eq hq rfl
  have hE := hmem 0 (le_radius_ofScalars_of_summable ht0 0 hsE)
  have hO := hmem 1 (le_radius_ofScalars_of_summable ht0 1 hsO)
  let L : EuclideanPoint n →ₗ[ℝ] (Finset (Fin n) → ℂ) :=
    ((complexCliffordBasis n).equivFun.toLinearMap.restrictScalars ℝ) ∘ₗ
      (TensorProduct.mk ℝ ℂ (EuclideanCliffordAlgebra n) Complex.I) ∘ₗ
        CliffordAlgebra.ι (euclideanQuadraticForm n)
  have hL : AnalyticAt ℝ (fun y => (complexCliffordBasis n).equivFun (iVec y)) x :=
    (LinearMap.toContinuousLinearMap L).analyticAt x
  refine ((hE.smul (analyticAt_const (v := (complexCliffordBasis n).equivFun 1))).add
    (hO.smul hL)).congr ?_
  filter_upwards [(isOpen_lt continuous_euclideanNorm continuous_const).mem_nhds hx] with y hy
  rw [iVecSeries_eq_even_odd hW hy, map_add, map_smul, map_smul]
  simp only [Pi.add_apply, FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul, add_zero]
  rfl

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordGegenbauer
public import CliffordAnalysis.Polynomial.LinearSubstitution
public import CliffordAnalysis.Smooth.Rodrigues

/-!
# Rodrigues' formula for the Clifford–Gegenbauer polynomials

[DSS92, III.1.1.4, Theorem 1 (1.9), p. 287]: on the open unit ball,

`C^α_s(P)(x) = (1 + x²)^{−α} ∂ˢ((1 + x²)^{α+s} P(x))`,

with `1 + x² = 1 − |x|²` (`cliffordPolynomialRealize_cliffordGegenbauer_eq_rodrigues`).  Here it
holds for every real `α` and every Clifford polynomial `P`, not only for `α > −1` and an inner
spherical monogenic `P`: on the open ball `1 − |x|² > 0`, and the formula is a statement about
`D_α`, not about `P`.

## The argument

The source's (1.5) `D_β f = (1 + x²)^{−β} ∂((1 + x²)^{β+1} f)` and its algebraic form (1.6)
`D_β = −2(β + 1) x + (1 + x²) ∂`, which `Polynomial/CliffordGegenbauer.lean` takes as the
definition, agree on the ball: `∂ᵢ (1 − |x|²)^{β+1} = −2(β + 1) xᵢ (1 − |x|²)^β`, so
`∂((1 − |x|²)^{β+1} f) = (1 − |x|²)^β (−2(β + 1) x f + (1 − |x|²) ∂f)`
(`smoothDirac_rodriguesBallWeight_smul`), and `1 − |x|² = 1 + x²` by `x² = −|x|²`.  Then
`∂^{s+1}((1 − |x|²)^{α+s+1} P) = ∂((1 − |x|²)^{α+1} C^{α+1}_s(P)) = (1 − |x|²)^α C^α_{s+1}(P)`
by induction on `s`, for all `α` at once (`rodriguesBallWeight_smul_realize_cliffordGegenbauer`) — the
source's proof, which telescopes the factors `(1 + x²)^{±(α+j)}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The open unit ball `{x : |x| < 1}`. -/
def openUnitBall (n : ℕ) : Set (EuclideanPoint n) := {x | euclideanNormSq x < 1}

theorem isOpen_openUnitBall : IsOpen (openUnitBall n) :=
  isOpen_lt (contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous continuous_const

/-- The weight `(1 − |x|²)^β`. -/
def rodriguesBallWeight (β : ℝ) (x : EuclideanPoint n) : ℝ := (1 - euclideanNormSq x) ^ β

/-- `∂ᵢ (1 − |x|²)^{β+1} = −2(β + 1) xᵢ (1 − |x|²)^β` along the coordinate line, in the ball. -/
theorem hasDerivAt_rodriguesBallWeight_update {x : EuclideanPoint n} (hx : x ∈ openUnitBall n) (β : ℝ)
    (i : Fin n) :
    HasDerivAt (fun t : ℝ => rodriguesBallWeight (β + 1) (Function.update x i t))
      (-2 * (β + 1) * x i * rodriguesBallWeight β x) (x i) := by
  have hpos : 0 < 1 - euclideanNormSq x := by
    have : euclideanNormSq x < 1 := hx
    linarith
  have h := ((hasDerivAt_euclideanNormSq_update x i).const_sub 1).rpow_const
    (p := β + 1) (Or.inl (by simpa using hpos.ne'))
  convert h using 1
  · rfl
  · rw [Function.update_eq_self, add_sub_cancel_right]
    simp only [rodriguesBallWeight]
    ring

/-- **The product rule at the ball weight**:
`∂ᵢ ((1 − |x|²)^{β+1} f) = −2(β + 1) xᵢ (1 − |x|²)^β f + (1 − |x|²)^{β+1} ∂ᵢ f`. -/
theorem smoothPartial_rodriguesBallWeight_smul {x : EuclideanPoint n} (hx : x ∈ openUnitBall n) (β : ℝ)
    (i : Fin n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (fun y => rodriguesBallWeight (β + 1) y • f y) x =
      (-2 * (β + 1) * x i * rodriguesBallWeight β x) • f x + rodriguesBallWeight (β + 1) x • smoothPartial i f x := by
  have hpos : 0 < 1 - euclideanNormSq x := by
    have : euclideanNormSq x < 1 := hx
    linarith
  have hmul : (fun y => rodriguesBallWeight (β + 1) y • f y) =
      fun y => (rodriguesBallWeight (β + 1) y • (1 : EuclideanCliffordAlgebra n)) * f y := by
    funext y; rw [smul_mul_assoc, one_mul]
  have hdiff : DifferentiableAt ℝ (cliffordCoordinates
      (fun y : EuclideanPoint n => rodriguesBallWeight (β + 1) y • (1 : EuclideanCliffordAlgebra n))) x := by
    have hc : cliffordCoordinates
        (fun y : EuclideanPoint n => rodriguesBallWeight (β + 1) y • (1 : EuclideanCliffordAlgebra n)) =
        fun y => rodriguesBallWeight (β + 1) y • euclideanCliffordCoordinateEquiv n 1 := by
      funext y
      simp [cliffordCoordinates_apply, map_smul]
    rw [hc]
    refine DifferentiableAt.smul_const ?_ _
    exact (((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).differentiable (by simp) x).const_sub 1).rpow_const
      (Or.inl hpos.ne')
  have hG : smoothPartial i
      (fun y : EuclideanPoint n => rodriguesBallWeight (β + 1) y • (1 : EuclideanCliffordAlgebra n)) x =
        (-2 * (β + 1) * x i * rodriguesBallWeight β x) • (1 : EuclideanCliffordAlgebra n) := by
    have h := smoothPartial_sum_smul_apply (ι := Unit) i x (fun _ => rodriguesBallWeight (β + 1))
      (fun _ => -2 * (β + 1) * x i * rodriguesBallWeight β x) (fun _ => (1 : EuclideanCliffordAlgebra n))
      (fun _ => hasDerivAt_rodriguesBallWeight_update hx β i)
    simpa using h
  rw [hmul, smoothPartial_mul_apply i hdiff hf, hG, smul_mul_assoc, one_mul, smul_mul_assoc,
    one_mul]

/-- **(1.5) is (1.6) on the ball**:
`∂((1 − |x|²)^{β+1} f) = (1 − |x|²)^β (−2(β + 1) x f + (1 − |x|²) ∂f)`. -/
theorem smoothDirac_rodriguesBallWeight_smul {x : EuclideanPoint n} (hx : x ∈ openUnitBall n) (β : ℝ)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun y => rodriguesBallWeight (β + 1) y • f y) x =
      rodriguesBallWeight β x • ((-(2 * (β + 1))) • (CliffordAlgebra.ι (euclideanQuadraticForm n) x * f x) +
        (1 - euclideanNormSq x) • smoothDirac f x) := by
  have hpos : 0 < 1 - euclideanNormSq x := by
    have : euclideanNormSq x < 1 := hx
    linarith
  have hw : rodriguesBallWeight (β + 1) x = rodriguesBallWeight β x * (1 - euclideanNormSq x) := by
    simp only [rodriguesBallWeight]
    rw [Real.rpow_add hpos, Real.rpow_one]
  simp only [smoothDirac, smoothPartial_rodriguesBallWeight_smul hx β _ hf, smul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [ι_eq_sum_smul_generator x, Finset.sum_mul]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, mul_smul_comm, smul_mul_assoc]
    module
  · simp only [Finset.smul_sum, hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, mul_smul_comm, smul_smul]

/-- On the ball, the algebraic `D_β` of `Polynomial/CliffordGegenbauer.lean` realizes to
`−2(β + 1) x f + (1 − |x|²) ∂f`. -/
theorem cliffordPolynomialRealize_cliffordGegenbauerStep (β : ℝ) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (cliffordGegenbauerStep β P) x =
      (-(2 * (β + 1))) • (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          cliffordPolynomialRealize n P x) +
        (1 - euclideanNormSq x) • smoothDirac (cliffordPolynomialRealize n P) x := by
  rw [cliffordGegenbauerStep_apply, map_add, map_add, map_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, cliffordPolynomialRealize_polynomialPosition,
    cliffordPolynomialRealize_polynomialPosition, cliffordPolynomialRealize_polynomialPosition,
    ← smoothDirac_cliffordPolynomialRealize]
  simp only [smoothPosition]
  rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    show euclideanNormSq x = ∑ k, x k ^ 2 from rfl]
  module

/-- **Rodrigues' formula, multiplied out**: on the open unit ball,
`(1 − |x|²)^α C^α_s(P) = ∂ˢ((1 − |x|²)^{α+s} P)`, for every real `α` and every Clifford
polynomial `P`. -/
theorem rodriguesBallWeight_smul_realize_cliffordGegenbauer (P : CliffordPolynomial n) (s : ℕ) :
    ∀ α : ℝ, Set.EqOn
      (fun x => rodriguesBallWeight α x • cliffordPolynomialRealize n (cliffordGegenbauer α s P) x)
      (smoothDirac^[s] (fun y => rodriguesBallWeight (α + s) y • cliffordPolynomialRealize n P y))
      (openUnitBall n) := by
  induction s with
  | zero => intro α x _; simp
  | succ s ih =>
      intro α x hx
      rw [Function.iterate_succ_apply']
      have hev : smoothDirac^[s]
          (fun y => rodriguesBallWeight (α + (s + 1 : ℕ)) y • cliffordPolynomialRealize n P y) =ᶠ[𝓝 x]
          fun y => rodriguesBallWeight (α + 1) y •
            cliffordPolynomialRealize n (cliffordGegenbauer (α + 1) s P) y := by
        filter_upwards [isOpen_openUnitBall.mem_nhds hx] with y hy
        rw [show α + ((s + 1 : ℕ) : ℝ) = (α + 1) + s by push_cast; ring]
        exact (ih (α + 1) hy).symm
      rw [smoothDirac_congr_of_eventuallyEq hev, smoothDirac_rodriguesBallWeight_smul hx α
        ((cliffordPolynomialRealize_smooth _).differentiable_cliffordCoordinates x)]
      simp only [cliffordGegenbauer_succ, cliffordPolynomialRealize_cliffordGegenbauerStep]

/-- **Rodrigues' formula** ([DSS92, III.1.1.4, Theorem 1 (1.9), p. 287]): on the open unit ball,
`C^α_s(P)(x) = (1 − |x|²)^{−α} ∂ˢ((1 − |x|²)^{α+s} P)(x)` — the source's
`(1 + x²)^{−α} ∂ₓⁿ((1 + x²)^{α+n} P_k(x))` with `1 + x² = 1 − |x|²` — for every real `α` and every
Clifford polynomial `P`. -/
theorem cliffordPolynomialRealize_cliffordGegenbauer_eq_rodrigues (α : ℝ) (s : ℕ)
    (P : CliffordPolynomial n) {x : EuclideanPoint n} (hx : x ∈ openUnitBall n) :
    cliffordPolynomialRealize n (cliffordGegenbauer α s P) x =
      (1 - euclideanNormSq x) ^ (-α) •
        (smoothDirac^[s] (fun y => (1 - euclideanNormSq y) ^ (α + s) •
          cliffordPolynomialRealize n P y)) x := by
  have hpos : 0 < 1 - euclideanNormSq x := by
    have : euclideanNormSq x < 1 := hx
    linarith
  have h := rodriguesBallWeight_smul_realize_cliffordGegenbauer P s α hx
  simp only [rodriguesBallWeight] at h
  rw [← h, smul_smul, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_smul]

end CliffordAnalysis

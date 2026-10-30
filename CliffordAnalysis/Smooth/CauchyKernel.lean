/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Local
public import CliffordAnalysis.Smooth.RightDirac
public import CliffordAnalysis.Smooth.TwoSided
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Cauchy kernel is monogenic away from the origin

[DSS92, II.0.2.2, p. 146]: the fundamental solution of the Dirac operator on `ℝ^{m+1}`,
`E(x) = x̄ / (A_{m+1} |x|^{m+1})`, is left and right monogenic on `ℝ^{m+1} ∖ {0}`, property (1).
With `m + 1 = n` this is the library's `ℝⁿ` and its Dirac operator `smoothDirac`.  For a vector
`x̄ = −x`, so the kernel here, `x / |x|ⁿ`, is `−A_n · E`: the constant and the sign are
irrelevant to monogenicity, but not to `D E = δ` (property (4)), which picks up both:

`cauchyKernel n x = ∑ⱼ xⱼ |x|⁻ⁿ eⱼ`,  and  `SmoothMonogenicOnNhd (cauchyKernel n) {0}ᶜ`.

`[BDS82, 8.8 (i), pp. 50–51]` states the same, also with `x̄`, for its `D` on `ℝ^{m+1}` with
`e₀ = 1`, which is not this library's operator; `[DSS92]`'s Dirac operator is.

## The norm

`EuclideanPoint n` is `Fin n → ℝ`, whose mathlib norm is the sup norm, so `‖x‖` is the wrong
`|x|`.  The kernel is written with `euclideanNormSq x = ∑ᵢ xᵢ²` and the real power
`(∑ᵢ xᵢ²)^(−n/2) = |x|⁻ⁿ`, which is smooth where `∑ᵢ xᵢ² ≠ 0`, i.e. off the origin.

## The computation

Writing `φⱼ = xⱼ ρ^a` with `ρ = ∑ xᵢ²` and `a = −n/2`, the coordinate derivatives are

`∂ᵢ φⱼ = δᵢⱼ ρ^a + 2a xᵢ xⱼ ρ^(a−1)`,

a **symmetric** matrix, so `D E = ∑ᵢⱼ ∂ᵢφⱼ eᵢeⱼ = −∑ᵢ ∂ᵢφᵢ` by the frame contraction
(`CliffordFrame.sum_smul_mul_of_symm`), and `∑ᵢ ∂ᵢφᵢ = n ρ^a + 2a ρ · ρ^(a−1) = (n + 2a) ρ^a = 0`.

## Right monogenicity

`E D = 0` too, as the source states.  It costs nothing beyond the left statement: reversion
fixes the generators, hence fixes `E` (`smoothReverse_cauchyKernel`), and reversion exchanges
left and right monogenicity (`Smooth/RightDirac.lean`).

## The distributional statement

`D E = δ` (property (4), `[BDS82, 8.8 (ii)]`) is `Distribution/FundamentalSolution.lean`, for the
kernel normalized by `−σ(S^{n−1})⁻¹`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

theorem euclideanNormSq_ne_zero {x : EuclideanPoint n} (hx : x ≠ 0) : euclideanNormSq x ≠ 0 := by
  intro h
  refine hx (funext fun i => ?_)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp h i
    (Finset.mem_univ i)
  simpa using this

/-- The scalar coefficient `xⱼ |x|⁻ⁿ` of the Cauchy kernel. -/
def cauchyKernelCoeff (n : ℕ) (j : Fin n) (x : EuclideanPoint n) : ℝ :=
  x j * euclideanNormSq x ^ (-(n : ℝ) / 2)

/-- The Cauchy kernel `x / |x|ⁿ = ∑ⱼ xⱼ |x|⁻ⁿ eⱼ` (without the normalizing constant). -/
def cauchyKernel (n : ℕ) (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ∑ j, cauchyKernelCoeff n j x • CliffordAlgebra.ι (euclideanQuadraticForm n)
    (standardBasisVector j)

/-! ### Derivatives along coordinate lines -/

/-- The coordinate line through `x` in direction `i`, at parameter `x i`, has velocity `eᵢ`,
coordinatewise. -/
theorem hasDerivAt_update_apply (x : EuclideanPoint n) (i k : Fin n) :
    HasDerivAt (fun t : ℝ => Function.update x i t k) (standardBasisVector i k) (x i) :=
  hasDerivAt_pi.mp (hasDerivAt_update x i (x i)) k

theorem hasDerivAt_euclideanNormSq_update (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => euclideanNormSq (Function.update x i t)) (2 * x i) (x i) := by
  have h : HasDerivAt (fun t : ℝ => euclideanNormSq (Function.update x i t))
      (∑ k, (2 : ℕ) * Function.update x i (x i) k ^ (2 - 1) * standardBasisVector i k) (x i) :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_update_apply x i k).pow 2
  convert h using 1
  simp [Function.update_eq_self, standardBasisVector, Pi.single_apply]

/-- `∂ᵢ φⱼ = δᵢⱼ ρ^a + 2a xᵢ xⱼ ρ^(a−1)` along the coordinate line. -/
theorem hasDerivAt_cauchyKernelCoeff_update {x : EuclideanPoint n} (hx : x ≠ 0) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => cauchyKernelCoeff n j (Function.update x i t))
      (standardBasisVector i j * euclideanNormSq x ^ (-(n : ℝ) / 2) +
        x j * (2 * x i * (-(n : ℝ) / 2) * euclideanNormSq x ^ (-(n : ℝ) / 2 - 1))) (x i) := by
  have hρ := (hasDerivAt_euclideanNormSq_update x i).rpow_const (p := -(n : ℝ) / 2)
    (Or.inl (by rw [Function.update_eq_self]; exact euclideanNormSq_ne_zero hx))
  have h := (hasDerivAt_update_apply x i j).mul hρ
  simp only [Function.update_eq_self] at h
  exact h

/-! ### Coordinate derivatives of `∑ⱼ gⱼ · aⱼ` -/

/-- A coordinate derivative of a finite sum `∑ⱼ gⱼ(y) aⱼ` with scalar `gⱼ` and constant Clifford
`aⱼ`, computed pointwise from the line derivatives of the `gⱼ`. -/
theorem smoothPartial_sum_smul_apply {ι : Type*} [Fintype ι] (i : Fin n) (x : EuclideanPoint n)
    (g : ι → EuclideanPoint n → ℝ) (g' : ι → ℝ) (a : ι → EuclideanCliffordAlgebra n)
    (hg : ∀ j, HasDerivAt (fun t : ℝ => g j (Function.update x i t)) (g' j) (x i)) :
    smoothPartial i (fun y => ∑ j, g j y • a j) x = ∑ j, g' j • a j := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]
  funext s
  have hs : HasDerivAt
      (fun t : ℝ => ∑ j, g j (Function.update x i t) * euclideanCliffordCoordinateEquiv n (a j) s)
      (∑ j, g' j * euclideanCliffordCoordinateEquiv n (a j) s) (x i) :=
    HasDerivAt.fun_sum fun j _ => (hg j).mul_const _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact hs.deriv

/-! ### The theorem -/

/-- The Jacobian of the Cauchy kernel is symmetric. -/
private theorem jacobian_symm (x : EuclideanPoint n) (i j : Fin n) :
    standardBasisVector i j * euclideanNormSq x ^ (-(n : ℝ) / 2) +
        x j * (2 * x i * (-(n : ℝ) / 2) * euclideanNormSq x ^ (-(n : ℝ) / 2 - 1)) =
      standardBasisVector j i * euclideanNormSq x ^ (-(n : ℝ) / 2) +
        x i * (2 * x j * (-(n : ℝ) / 2) * euclideanNormSq x ^ (-(n : ℝ) / 2 - 1)) := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [standardBasisVector, Pi.single_apply, hij, Ne.symm hij, ite_false]
    ring

/-- The trace of the Jacobian vanishes: `∑ᵢ ∂ᵢ φᵢ = (n + 2a) ρ^a = 0`. -/
private theorem jacobian_trace {x : EuclideanPoint n} (hx : x ≠ 0) :
    ∑ i, (standardBasisVector i i * euclideanNormSq x ^ (-(n : ℝ) / 2) +
        x i * (2 * x i * (-(n : ℝ) / 2) * euclideanNormSq x ^ (-(n : ℝ) / 2 - 1))) = 0 := by
  have hρ := euclideanNormSq_ne_zero hx
  have hsum : ∑ i, x i * (2 * x i * (-(n : ℝ) / 2) *
      euclideanNormSq x ^ (-(n : ℝ) / 2 - 1)) =
      -(n : ℝ) * (euclideanNormSq x * euclideanNormSq x ^ (-(n : ℝ) / 2 - 1)) := by
    rw [euclideanNormSq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [Finset.sum_add_distrib, hsum, Real.rpow_sub_one hρ]
  simp only [standardBasisVector, Pi.single_eq_same, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-- **The Cauchy kernel is annihilated by the Dirac operator off the origin.** -/
theorem smoothDirac_cauchyKernel {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac (cauchyKernel n) x = 0 := by
  set J : Fin n → Fin n → ℝ := fun i j =>
    standardBasisVector i j * euclideanNormSq x ^ (-(n : ℝ) / 2) +
      x j * (2 * x i * (-(n : ℝ) / 2) * euclideanNormSq x ^ (-(n : ℝ) / 2 - 1)) with hJ
  set e : Fin n → EuclideanCliffordAlgebra n := fun j =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) with he
  have hp : ∀ i, smoothPartial i (cauchyKernel n) x = ∑ j, J i j • e j := fun i =>
    smoothPartial_sum_smul_apply i x (cauchyKernelCoeff n) (J i) e
      (fun j => hasDerivAt_cauchyKernelCoeff_update hx i j)
  have key := (standardCliffordFrame n).sum_smul_mul_of_symm J
    (fun i j => by simp only [hJ]; rw [jacobian_symm])
  change ∑ i, e i • smoothPartial i (cauchyKernel n) x = 0
  simp_rw [hp]
  calc ∑ i, e i • ∑ j, J i j • e j
      = ∑ i, ∑ j, J i j • (e i * e j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, mul_smul_comm]
    _ = -algebraMap ℝ (EuclideanCliffordAlgebra n) (∑ i, J i i) := key
    _ = 0 := by rw [jacobian_trace hx, map_zero, neg_zero]

/-- The Cauchy kernel is smooth off the origin. -/
theorem cliffordSmoothAt_cauchyKernel {x : EuclideanPoint n} (hx : x ≠ 0) :
    CliffordSmoothAt (cauchyKernel n) x := by
  have hρ : ContDiff ℝ ∞ (euclideanNormSq (n := n)) :=
    ContDiff.sum fun k _ => (contDiff_apply ℝ (fun _ => ℝ) k).pow 2
  have hcoeff : ∀ j, ContDiffAt ℝ ∞ (cauchyKernelCoeff n j) x := fun j =>
    (contDiff_apply ℝ (fun _ => ℝ) j).contDiffAt.mul
      (hρ.contDiffAt.rpow_const_of_ne (euclideanNormSq_ne_zero hx))
  have hcoord : cliffordCoordinates (cauchyKernel n) = fun y =>
      ∑ j, cauchyKernelCoeff n j y • euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) := by
    funext y
    simp only [cliffordCoordinates_apply, cauchyKernel, map_sum, map_smul]
  rw [cliffordSmoothAt_iff, hcoord]
  exact ContDiffAt.sum fun j _ => (hcoeff j).smul contDiffAt_const

/-- **The Cauchy kernel is monogenic on `ℝⁿ ∖ {0}`** ([DSS92, II.0.2.2, (1), p. 146], left
monogenicity, with `m + 1 = n`). -/
theorem smoothMonogenicOnNhd_cauchyKernel :
    SmoothMonogenicOnNhd (cauchyKernel n) {0}ᶜ :=
  fun _ hx => ⟨cliffordSmoothAt_cauchyKernel hx, smoothDirac_cauchyKernel hx⟩

/-- Consequently the Cauchy kernel is **harmonic** off the origin, in mathlib's sense
(`InnerProductSpace.HarmonicOnNhd` of the coordinate representation on `EuclideanSpace`). -/
theorem harmonicOnNhd_cauchyKernel :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (cauchyKernel n))
      ((euclideanSpaceEquiv n) ⁻¹' {0}ᶜ) :=
  smoothMonogenicOnNhd_cauchyKernel.harmonicOnNhd isClosed_singleton.isOpen_compl

/-- Reversion fixes the Cauchy kernel: it is a sum of scalar multiples of generators, and
reversion fixes generators. -/
@[simp]
theorem smoothReverse_cauchyKernel : smoothReverse (cauchyKernel n) = cauchyKernel n := by
  funext x
  change CliffordAlgebra.reverse (cauchyKernel n x) = cauchyKernel n x
  rw [cauchyKernel, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, CliffordAlgebra.reverse_ι]

/-- **The Cauchy kernel is right monogenic on `ℝⁿ ∖ {0}`** as well
([DSS92, II.0.2.2, (1), p. 146]: `E` is both left and right monogenic there). -/
theorem smoothRightMonogenicOnNhd_cauchyKernel :
    SmoothRightMonogenicOnNhd (cauchyKernel n) {0}ᶜ := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse,
    smoothReverse_cauchyKernel]
  exact smoothMonogenicOnNhd_cauchyKernel

/-- **The Cauchy kernel is two-sided monogenic off the origin**, which is what
[DSS92, II.0.2.2, (1), p. 146] states of it. -/
theorem smoothTwoSidedMonogenicOnNhd_cauchyKernel :
    SmoothTwoSidedMonogenicOnNhd (cauchyKernel n) {0}ᶜ :=
  fun x hx => ⟨smoothMonogenicOnNhd_cauchyKernel x hx,
    (smoothRightMonogenicOnNhd_cauchyKernel x hx).2⟩

/-- The kernel is not the zero function: at the unit point `eᵢ` its value is the generator `eᵢ`.
So `smoothMonogenicOnNhd_cauchyKernel` is not about `0`. -/
theorem cauchyKernel_standardBasisVector (i : Fin n) :
    cauchyKernel n (standardBasisVector i) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  have hρ : euclideanNormSq (standardBasisVector i) = 1 := by
    simp [euclideanNormSq, standardBasisVector, Pi.single_apply]
  rw [cauchyKernel, Finset.sum_eq_single i]
  · rw [cauchyKernelCoeff, hρ, Real.one_rpow, mul_one]
    simp [standardBasisVector]
  · intro j _ hj
    simp [cauchyKernelCoeff, standardBasisVector, hj]
  · simp

theorem cauchyKernel_ne_zero (i : Fin n) : cauchyKernel n (standardBasisVector i) ≠ 0 := by
  rw [cauchyKernel_standardBasisVector]
  exact generator_ne_zero i

end CliffordAnalysis

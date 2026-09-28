/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Smooth.CauchyKernel
import CliffordAnalysis.Smooth.LinearSubstitution

/-!
# The chain rule for a differentiable change of variables, and the inversion

`Smooth/LinearSubstitution.lean` differentiates `f ∘ A` for a *linear* `A`.  This file drops
linearity: for any `φ : ℝⁿ → ℝⁿ` differentiable at `x`,

`∂ᵢ (f ∘ φ) (x) = ∑ⱼ (∂ᵢ φⱼ)(x) (∂ⱼ f)(φ x)`   (`smoothPartial_comp_apply`),

with the Jacobian entries given as line derivatives, the form in which the library computes
them.  It is again mathlib's `HasFDerivAt.comp`, read through the coordinate representation.

The application is the **inversion** of [DSS92, II.1.9.2, eq. (1.31), p. 201],

`I* f (x) = x / |x|^{m+1} · f(x / |x|²)`,

which with `m + 1 = n` is `E(x) f(x/|x|²)` for the Cauchy kernel `E` of
`Smooth/CauchyKernel.lean` (`smoothInversion`).  For `I*` the source says only that it preserves
monogenicity "just as in Theorem 0.2.14" (p. 202): the theorem of p. 155 on the conjugated
inversion `(0.23)`, `I f(x) = x̄ / |x|^{m+1} f(x̄ / |x|²)` (with `I² = 1`), proved by the Kelvin transform of `Δ` and the criterion
`Df = 0 ⟺ Δf = 0 ∧ Δ(xf) = 0` (Kelvin's formula: `Spherical/Kelvin.lean`).  The proof here is direct
and needs neither: by the product rule,

`D (E g) = (D E) g + ∑ᵢ eᵢ E ∂ᵢ g`,

the first term vanishes off the origin because `E` is monogenic there
(`smoothDirac_cauchyKernel`), and with the Jacobian `Jᵢⱼ = δᵢⱼ/ρ − 2xᵢxⱼ/ρ²` of `x ↦ x/ρ`,
`ρ = |x|²`, the second is the Clifford identity

`∑ᵢ Jᵢⱼ eᵢ x = −x eⱼ / ρ`   (`sum_inversionJacobian_smul_mul`),

which uses only `x² = −ρ` and `eⱼ x + x eⱼ = −2xⱼ`.  Hence

`D (I* f) (x) = −|x|^{−n−2} · x · (D f)(x / |x|²)`   (`smoothDirac_smoothInversion_apply`),

so `I* f` is monogenic at `x ≠ 0` whenever `f` is monogenic at `x/|x|²`, and
`I*² = −1` (`smoothInversion_smoothInversion`), as the source says.  For `n ≥ 2`, `I* f` vanishes
at infinity, coordinatewise, when `f` is continuous at `0` (`tendsto_smoothInversion_cocompact`).
-/

noncomputable section

open scoped BigOperators ContDiff

namespace CliffordAnalysis

variable {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
  {Ω : Set (EuclideanPoint n)} {x : EuclideanPoint n}

/-! ## The chain rule -/

/-- A Fréchet derivative applied to a basis vector is the line derivative along that coordinate:
the Jacobian entry `(Dφ)(x) eᵢ` at `j` is the derivative of `t ↦ φ(x + (t − xᵢ) eᵢ)ⱼ`. -/
theorem fderiv_standardBasisVector_apply_eq {φ : EuclideanPoint n → EuclideanPoint n}
    (hφ : DifferentiableAt ℝ φ x) (i j : Fin n) {c : ℝ}
    (hc : HasDerivAt (fun t : ℝ => φ (Function.update x i t) j) c (x i)) :
    fderiv ℝ φ x (standardBasisVector i) j = c := by
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (Function.update x i (x i)) := by
    rw [hx]; exact hφ.hasFDerivAt
  have hline := hφ'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  exact (hasDerivAt_pi.mp hline j).unique hc

/-- **The chain rule for a differentiable change of variables**, at a point:
`∂ᵢ (f ∘ φ) (x) = ∑ⱼ Jⱼ (∂ⱼ f)(φ x)`, where `Jⱼ` is the line derivative of `φⱼ` along the
`i`-th coordinate, wherever `φ` is differentiable at `x` and `f` at `φ x`. -/
theorem smoothPartial_comp_apply (i : Fin n) {φ : EuclideanPoint n → EuclideanPoint n}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ (cliffordCoordinates f) (φ x))
    {J : Fin n → ℝ}
    (hJ : ∀ j, HasDerivAt (fun t : ℝ => φ (Function.update x i t) j) (J j) (x i)) :
    smoothPartial i (fun y => f (φ y)) x = ∑ j, J j • smoothPartial j f (φ x) := by
  have hcomp : cliffordCoordinates (fun y => f (φ y)) = cliffordCoordinates f ∘ φ := rfl
  have hd : DifferentiableAt ℝ (cliffordCoordinates (fun y => f (φ y))) x := by
    rw [hcomp]; exact hf.comp x hφ
  have hvec : fderiv ℝ φ x (standardBasisVector i) = ∑ j, J j • standardBasisVector j := by
    funext k
    rw [fderiv_standardBasisVector_apply_eq hφ i k (hJ k), Finset.sum_apply]
    simp [standardBasisVector, Pi.single_apply]
  apply (euclideanCliffordCoordinateEquiv n).injective
  have h1 := cliffordCoordinates_smoothPartial_apply i _ x hd
  simp only [cliffordCoordinates_apply] at h1
  rw [h1, hcomp, (hf.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    hvec, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := cliffordCoordinates_smoothPartial_apply j f (φ x) hf
  simp only [cliffordCoordinates_apply] at h2
  rw [map_smul, map_smul, h2]

/-! ## The inversion `x ↦ x / |x|²` -/

/-- The inversion in the unit sphere, `x ↦ x / |x|²`, with `|x|² = ∑ xᵢ²`.  At `0` it is `0`,
by mathlib's `0⁻¹ = 0`; nothing below uses that value. -/
def inversionMap (x : EuclideanPoint n) : EuclideanPoint n :=
  fun j => x j * (euclideanNormSq x)⁻¹

theorem euclideanNormSq_nonneg (x : EuclideanPoint n) : 0 ≤ euclideanNormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem contDiff_euclideanNormSq : ContDiff ℝ ∞ (euclideanNormSq (n := n)) :=
  ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).pow 2

theorem contDiffAt_inversionMap (hx : x ≠ 0) : ContDiffAt ℝ ∞ inversionMap x :=
  contDiffAt_pi.mpr fun j => (contDiff_apply ℝ ℝ j).contDiffAt.mul
    (contDiff_euclideanNormSq.contDiffAt.inv (euclideanNormSq_ne_zero hx))

theorem differentiableAt_inversionMap (hx : x ≠ 0) : DifferentiableAt ℝ inversionMap x :=
  (contDiffAt_inversionMap hx).differentiableAt (by simp)

/-- `|x / |x|²|² = 1 / |x|²`. -/
theorem euclideanNormSq_inversionMap (x : EuclideanPoint n) :
    euclideanNormSq (inversionMap x) = (euclideanNormSq x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    simp [inversionMap, euclideanNormSq]
  · have h := euclideanNormSq_ne_zero hx
    have hsum : euclideanNormSq (inversionMap x) =
        euclideanNormSq x * ((euclideanNormSq x)⁻¹) ^ 2 := by
      simp only [euclideanNormSq, inversionMap, mul_pow, ← Finset.sum_mul]
    rw [hsum]
    field_simp

theorem inversionMap_ne_zero (hx : x ≠ 0) : inversionMap x ≠ 0 := by
  intro h
  have := euclideanNormSq_inversionMap x
  rw [h] at this
  have h0 : euclideanNormSq (0 : EuclideanPoint n) = 0 := by simp [euclideanNormSq]
  rw [h0] at this
  exact euclideanNormSq_ne_zero hx (inv_eq_zero.mp this.symm)

/-- **The inversion is an involution** off the origin. -/
theorem inversionMap_inversionMap (hx : x ≠ 0) : inversionMap (inversionMap x) = x := by
  have hρ := euclideanNormSq_ne_zero hx
  funext j
  rw [inversionMap, euclideanNormSq_inversionMap, inv_inv, inversionMap, mul_assoc,
    inv_mul_cancel₀ hρ, mul_one]

/-- The Jacobian of the inversion: `∂ᵢ (xⱼ / ρ) = δᵢⱼ / ρ − 2 xᵢ xⱼ / ρ²`. -/
def inversionJacobian (x : EuclideanPoint n) (i j : Fin n) : ℝ :=
  standardBasisVector i j * (euclideanNormSq x)⁻¹ +
    x j * (-(2 * x i) / euclideanNormSq x ^ 2)

theorem hasDerivAt_inversionMap_update (hx : x ≠ 0) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => inversionMap (Function.update x i t) j)
      (inversionJacobian x i j) (x i) := by
  have hρ : euclideanNormSq (Function.update x i (x i)) ≠ 0 := by
    rw [Function.update_eq_self]; exact euclideanNormSq_ne_zero hx
  have h := (hasDerivAt_update_apply x i j).mul
    ((hasDerivAt_euclideanNormSq_update x i).inv hρ)
  convert h using 1
  · rfl
  · rw [Pi.inv_apply, Function.update_eq_self, inversionJacobian]

/-! ## The Clifford identity -/

/-- The Cauchy kernel is `|x|⁻ⁿ x`. -/
theorem cauchyKernel_eq_smul_ι (x : EuclideanPoint n) :
    cauchyKernel n x =
      euclideanNormSq x ^ (-(n : ℝ) / 2) • CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
  rw [ι_eq_sum_smul_generator, Finset.smul_sum, cauchyKernel]
  exact Finset.sum_congr rfl fun j _ => by rw [cauchyKernelCoeff, smul_smul, mul_comm]

/-- **The contraction the inversion needs**: `∑ᵢ Jᵢⱼ eᵢ x = −x eⱼ / ρ` off the origin.  It uses
only `x² = −ρ` and `eⱼ x + x eⱼ = −2xⱼ`. -/
theorem sum_inversionJacobian_smul_mul (hx : x ≠ 0) (j : Fin n) :
    (∑ i, inversionJacobian x i j •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) x)) =
      -(euclideanNormSq x)⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) := by
  classical
  set ρ := euclideanNormSq x with hρdef
  have hρ : ρ ≠ 0 := euclideanNormSq_ne_zero hx
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x with hX
  set e : Fin n → EuclideanCliffordAlgebra n := fun i =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) with he
  have hsq : X * X = algebraMap ℝ (EuclideanCliffordAlgebra n) (-ρ) := by
    rw [hX, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply']
    rfl
  have hswap : e j * X = algebraMap ℝ (EuclideanCliffordAlgebra n) (-2 * x j) - X * e j := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) x
      (standardBasisVector j)
    rw [polar_euclideanQuadraticForm_standardBasisVector] at h
    rw [← h]
    abel
  have h1 : ∑ i, (standardBasisVector i j * ρ⁻¹) • (e i * X) = ρ⁻¹ • (e j * X) := by
    rw [Finset.sum_eq_single j]
    · simp [standardBasisVector]
    · intro i _ hij
      simp [standardBasisVector, Ne.symm hij]
    · simp
  have h2 : ∑ i, (x j * (-(2 * x i) / ρ ^ 2)) • (e i * X) = (-(2 * x j) / ρ ^ 2) • (X * X) := by
    have hE : X = ∑ i, x i • e i := ι_eq_sum_smul_generator x
    calc ∑ i, (x j * (-(2 * x i) / ρ ^ 2)) • (e i * X)
        = ∑ i, (-(2 * x j) / ρ ^ 2) • ((x i • e i) * X) :=
          Finset.sum_congr rfl fun i _ => by
            rw [smul_mul_assoc, smul_smul]
            congr 1
            ring
      _ = (-(2 * x j) / ρ ^ 2) • ((∑ i, x i • e i) * X) := by
          rw [Finset.sum_mul, Finset.smul_sum]
      _ = _ := by rw [← hE]
  have hc : (-(2 * x j) / ρ ^ 2) * -ρ = -(ρ⁻¹ * (-2 * x j)) := by
    field_simp
  simp only [inversionJacobian, add_smul, Finset.sum_add_distrib]
  rw [h1, h2, hsq, hswap, smul_sub,
    Algebra.smul_def ρ⁻¹ (algebraMap ℝ (EuclideanCliffordAlgebra n) (-2 * x j)),
    Algebra.smul_def (-(2 * x j) / ρ ^ 2) (algebraMap ℝ (EuclideanCliffordAlgebra n) (-ρ)),
    ← (algebraMap ℝ (EuclideanCliffordAlgebra n)).map_mul,
    ← (algebraMap ℝ (EuclideanCliffordAlgebra n)).map_mul, hc,
    (algebraMap ℝ (EuclideanCliffordAlgebra n)).map_neg, neg_smul]
  abel

/-! ## The inversion of a function -/

/-- **The inversion** of [DSS92, II.1.9.2, eq. (1.31), p. 201], with `m + 1 = n`:
`I* f (x) = x / |x|ⁿ · f(x / |x|²)`, the Cauchy kernel times `f` composed with `inversionMap`. -/
def smoothInversion (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => cauchyKernel n y * f (inversionMap y)

/-- The inversion of the constant `1` is the Cauchy kernel. -/
@[simp]
theorem smoothInversion_one : smoothInversion (fun _ => (1 : EuclideanCliffordAlgebra n)) =
    cauchyKernel n := by
  funext y
  simp [smoothInversion]

/-- **The Dirac operator under the inversion**: for `x ≠ 0`, wherever `f` is differentiable at
`x / |x|²`,

`D (I* f) (x) = −|x|^(−n−2) · x · (D f)(x / |x|²)`.

Proved directly — product rule, `D E = 0` off the origin, the chain rule for `x ↦ x/|x|²` and
`sum_inversionJacobian_smul_mul` — with no Kelvin transform. -/
theorem smoothDirac_smoothInversion_apply (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (inversionMap x)) :
    smoothDirac (smoothInversion f) x =
      -(euclideanNormSq x ^ (-(n : ℝ) / 2 - 1)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x * smoothDirac f (inversionMap x)) := by
  classical
  set e : Fin n → EuclideanCliffordAlgebra n := fun i =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) with he
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x with hX
  set ρ := euclideanNormSq x with hρdef
  set a : ℝ := -(n : ℝ) / 2 with ha
  have hρ : ρ ≠ 0 := euclideanNormSq_ne_zero hx
  have hu : DifferentiableAt ℝ (cliffordCoordinates (cauchyKernel n)) x :=
    (cliffordSmoothAt_cauchyKernel hx).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (cliffordCoordinates (fun y => f (inversionMap y))) x :=
    hf.comp x (differentiableAt_inversionMap hx)
  have hpart : ∀ i, smoothPartial i (smoothInversion f) x =
      smoothPartial i (cauchyKernel n) x * f (inversionMap x) +
        cauchyKernel n x * ∑ j, inversionJacobian x i j • smoothPartial j f (inversionMap x) :=
    fun i => by
      change smoothPartial i (fun y => cauchyKernel n y * f (inversionMap y)) x = _
      rw [smoothPartial_mul_apply i hu hg, smoothPartial_comp_apply i
        (differentiableAt_inversionMap hx) hf (hasDerivAt_inversionMap_update hx i)]
  have hDE : ∑ i, e i * smoothPartial i (cauchyKernel n) x = 0 := smoothDirac_cauchyKernel hx
  have hDf : smoothDirac f (inversionMap x) =
      ∑ j, e j * smoothPartial j f (inversionMap x) := rfl
  -- the contraction, with the kernel written as `ρ^a x`
  have hrow : ∀ j, (∑ i, inversionJacobian x i j • (e i * cauchyKernel n x)) =
      -(ρ ^ (a - 1)) • (X * e j) := fun j => by
    rw [cauchyKernel_eq_smul_ι]
    simp only [mul_smul_comm]
    rw [Finset.sum_congr rfl fun i _ => smul_comm (inversionJacobian x i j) _ _,
      ← Finset.smul_sum, sum_inversionJacobian_smul_mul hx j, smul_smul, Real.rpow_sub_one hρ]
    congr 1
    ring
  change ∑ i, e i • smoothPartial i (smoothInversion f) x = _
  simp only [hpart, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [show (∑ i, e i * (smoothPartial i (cauchyKernel n) x * f (inversionMap x))) = 0 by
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, hDE, zero_mul], zero_add]
  calc ∑ i, e i * (cauchyKernel n x *
        ∑ j, inversionJacobian x i j • smoothPartial j f (inversionMap x))
      = ∑ j, (∑ i, inversionJacobian x i j • (e i * cauchyKernel n x)) *
          smoothPartial j f (inversionMap x) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = ∑ j, (-(ρ ^ (a - 1)) • (X * e j)) * smoothPartial j f (inversionMap x) := by
        simp only [hrow]
    _ = _ := by
        rw [hDf, Finset.mul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, mul_assoc]

/-- The product of two functions smooth at a point is smooth there. -/
theorem CliffordSmoothAt.mul {u g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : CliffordSmoothAt u x) (hg : CliffordSmoothAt g x) :
    CliffordSmoothAt (fun y => u y * g y) x := by
  have hcoord : cliffordCoordinates (fun y => u y * g y) = fun y =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n)) (cliffordCoordinates u y))
        (cliffordCoordinates g y) := by
    funext y
    simp only [LinearMap.coe_toContinuousLinearMap', cliffordCoordinates_apply,
      cliffordCoordinateMul_apply]
  rw [cliffordSmoothAt_iff, hcoord]
  exact ((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))).contDiff.contDiffAt.comp
    x hu).clm_apply hg

/-- The inversion of a function smooth at `x / |x|²` is smooth at `x ≠ 0`. -/
theorem CliffordSmoothAt.smoothInversion (hx : x ≠ 0)
    (hf : CliffordSmoothAt f (inversionMap x)) : CliffordSmoothAt (smoothInversion f) x := by
  have hg : CliffordSmoothAt (fun y => f (inversionMap y)) x :=
    ContDiffAt.comp (g := cliffordCoordinates f) x hf (contDiffAt_inversionMap hx)
  exact (cliffordSmoothAt_cauchyKernel hx).mul hg

/-- **The inversion preserves monogenicity at a point** ([DSS92, II.1.9.2, p. 202]): if `f` is
monogenic at `x / |x|²` and `x ≠ 0`, then `I* f` is monogenic at `x`. -/
theorem SmoothMonogenicAt.smoothInversion (hx : x ≠ 0)
    (hf : SmoothMonogenicAt f (inversionMap x)) : SmoothMonogenicAt (smoothInversion f) x :=
  ⟨hf.1.smoothInversion hx, by
    rw [smoothDirac_smoothInversion_apply hx (hf.1.differentiableAt (by simp)), hf.2, mul_zero,
      smul_zero]⟩

/-- **The inversion preserves monogenicity on a neighbourhood**: if `f` is monogenic near `Ω`,
then `I* f` is monogenic near the inverted set `{x ≠ 0 : x / |x|² ∈ Ω}`. -/
theorem SmoothMonogenicOnNhd.smoothInversion (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothMonogenicOnNhd (smoothInversion f) ({0}ᶜ ∩ inversionMap ⁻¹' Ω) :=
  fun _ hy => (hf _ hy.2).smoothInversion hy.1

/-- A globally monogenic function inverts to one monogenic on `ℝⁿ ∖ {0}`. -/
theorem SmoothMonogenic.smoothInversion (hf : SmoothMonogenic f) :
    SmoothMonogenicOnNhd (smoothInversion f) {0}ᶜ :=
  fun _ hy => (hf.smoothMonogenicAt _).smoothInversion hy

/-- `E(x) E(x / |x|²) = −1` off the origin. -/
theorem cauchyKernel_mul_cauchyKernel_inversionMap (hx : x ≠ 0) :
    cauchyKernel n x * cauchyKernel n (inversionMap x) = -1 := by
  have hρ := euclideanNormSq_ne_zero hx
  have hρpos : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm hρ)
  have hιinv : CliffordAlgebra.ι (euclideanQuadraticForm n) (inversionMap x) =
      (euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
    rw [← map_smul]
    congr 1
    funext j
    simp [inversionMap, mul_comm]
  have hsq : CliffordAlgebra.ι (euclideanQuadraticForm n) x *
      CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (-euclideanNormSq x) := by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply']
    rfl
  have hpow : euclideanNormSq x ^ (-(n : ℝ) / 2) *
      ((euclideanNormSq x)⁻¹ ^ (-(n : ℝ) / 2) * (euclideanNormSq x)⁻¹) * -euclideanNormSq x =
      -1 := by
    rw [Real.inv_rpow hρpos.le]
    have hne : euclideanNormSq x ^ (-(n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hρpos _).ne'
    field_simp
  rw [cauchyKernel_eq_smul_ι, cauchyKernel_eq_smul_ι, euclideanNormSq_inversionMap, hιinv,
    smul_smul, smul_mul_smul_comm, hsq, Algebra.smul_def, ← map_mul, hpow, map_neg, map_one]

/-- **`I*² = −1`** off the origin ([DSS92, II.1.9.2, p. 201]: "Clearly `I*² = −1`"). -/
theorem smoothInversion_smoothInversion (hx : x ≠ 0) :
    smoothInversion (smoothInversion f) x = -f x := by
  change cauchyKernel n x * (cauchyKernel n (inversionMap x) * f (inversionMap (inversionMap x)))
    = -f x
  rw [inversionMap_inversionMap hx, ← mul_assoc, cauchyKernel_mul_cauchyKernel_inversionMap hx,
    neg_one_mul]

/-! ## Homogeneity -/

/-- `|t y|² = t² |y|²`. -/
theorem euclideanNormSq_smul (t : ℝ) (y : EuclideanPoint n) :
    euclideanNormSq (t • y) = t ^ 2 * euclideanNormSq y := by
  simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- The inversion scales inversely: `(t y) / |t y|² = t⁻¹ (y / |y|²)`. -/
theorem inversionMap_smul {t : ℝ} (ht : t ≠ 0) (y : EuclideanPoint n) :
    inversionMap (t • y) = t⁻¹ • inversionMap y := by
  funext j
  simp only [inversionMap, euclideanNormSq_smul, Pi.smul_apply, smul_eq_mul, mul_inv]
  field_simp

/-- The Cauchy kernel is homogeneous of degree `1 − n`: `E(t y) = t^(1−n) E(y)` for `t > 0`. -/
theorem cauchyKernel_smul {t : ℝ} (ht : 0 < t) (y : EuclideanPoint n) :
    cauchyKernel n (t • y) = t ^ (1 - (n : ℝ)) • cauchyKernel n y := by
  rw [cauchyKernel_eq_smul_ι, cauchyKernel_eq_smul_ι, map_smul, smul_smul, smul_smul,
    euclideanNormSq_smul, Real.mul_rpow (by positivity) (euclideanNormSq_nonneg y)]
  congr 1
  have h2 : (t ^ 2) ^ (-(n : ℝ) / 2) = t ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  rw [h2, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
  ring

/-- **The inversion turns degree `k` into degree `1 − n − k`**: if `f` is positively homogeneous
of degree `k`, then `I* f (t y) = t^(1−n−k) I* f (y)` for `t > 0`. -/
theorem smoothInversion_smul {k : ℝ}
    (hf : ∀ t : ℝ, 0 < t → ∀ y, f (t • y) = t ^ k • f y) {t : ℝ} (ht : 0 < t)
    (y : EuclideanPoint n) :
    smoothInversion f (t • y) = t ^ (1 - (n : ℝ) - k) • smoothInversion f y := by
  change cauchyKernel n (t • y) * f (inversionMap (t • y)) =
    t ^ (1 - (n : ℝ) - k) • (cauchyKernel n y * f (inversionMap y))
  rw [cauchyKernel_smul ht, inversionMap_smul ht.ne', hf t⁻¹ (inv_pos.mpr ht),
    smul_mul_assoc, mul_smul_comm, smul_smul, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
    ← Real.rpow_add ht, ← sub_eq_add_neg]

/-! ## Decay at infinity -/

open Filter Topology in
/-- The sup norm of `ℝⁿ` against the Euclidean one: `‖x‖² ≤ ∑ xᵢ²`. -/
theorem sq_norm_le_euclideanNormSq (x : EuclideanPoint n) : ‖x‖ ^ 2 ≤ euclideanNormSq x := by
  have h : ‖x‖ ≤ Real.sqrt (euclideanNormSq x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
      (Finset.mem_univ i))
  calc ‖x‖ ^ 2 ≤ Real.sqrt (euclideanNormSq x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = euclideanNormSq x := Real.sq_sqrt (euclideanNormSq_nonneg x)

open Filter Topology in
/-- A coordinate times `|x|^(2a)` tends to `0` at infinity when `1 + 2a < 0`: it is bounded by
`‖x‖^(1+2a)`. -/
theorem tendsto_coord_mul_rpow_cocompact {a : ℝ} (ha : 1 + 2 * a < 0) (j : Fin n) :
    Tendsto (fun x : EuclideanPoint n => x j * euclideanNormSq x ^ a) (cocompact _) (𝓝 0) := by
  have hlim : Tendsto (fun x : EuclideanPoint n => ‖x‖ ^ (1 + 2 * a)) (cocompact _) (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := -(1 + 2 * a)) (by linarith)).comp
      (tendsto_norm_cocompact_atTop (E := EuclideanPoint n))
    simpa [Function.comp_def] using h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanPoint n)).eventually_gt_atTop 0]
    with x hx
  have hρ : ‖x‖ ^ 2 ≤ euclideanNormSq x := sq_norm_le_euclideanNormSq x
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have ha0 : a ≤ 0 := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (euclideanNormSq_nonneg x) a)]
  calc |x j| * euclideanNormSq x ^ a ≤ ‖x‖ * (‖x‖ ^ 2) ^ a := by
        apply mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x j)
          (Real.rpow_le_rpow_of_nonpos hpos hρ ha0)
          (Real.rpow_nonneg (euclideanNormSq_nonneg x) a) (norm_nonneg _)
    _ = ‖x‖ ^ (1 + 2 * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Real.rpow_add hx,
          Real.rpow_one]
        norm_num

open Filter Topology in
/-- The inversion sends the neighbourhood of infinity into every neighbourhood of `0`. -/
theorem tendsto_inversionMap_cocompact :
    Tendsto (inversionMap (n := n)) (cocompact _) (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have h := tendsto_coord_mul_rpow_cocompact (n := n) (a := -1) (by norm_num) j
  simpa [inversionMap, Real.rpow_neg_one] using h

open Filter Topology in
/-- For `n ≥ 2` the Cauchy kernel vanishes at infinity, coordinatewise.  (For `n = 1` it is
`x / |x|`, which does not.) -/
theorem tendsto_cauchyKernel_cocompact (hn : 2 ≤ n) :
    Tendsto (cliffordCoordinates (cauchyKernel n)) (cocompact _) (𝓝 0) := by
  have hcoord : cliffordCoordinates (cauchyKernel n) = fun y =>
      ∑ j, cauchyKernelCoeff n j y • euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) := by
    funext y
    simp only [cliffordCoordinates_apply, cauchyKernel, map_sum, map_smul]
  have ha : 1 + 2 * (-(n : ℝ) / 2) < 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hcoord]
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
    (tendsto_coord_mul_rpow_cocompact ha j).smul_const (euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)))
  simpa [cauchyKernelCoeff] using h

open Filter Topology in
/-- **`I* f` vanishes at infinity**, coordinatewise, for `n ≥ 2` and any `f` whose coordinates
are continuous at `0` — in particular for `f` monogenic near `0`.  This is the decay
[DSS92, II.0.2.5, Theorem (i), p. 155] states for the conjugated inversion `(0.23)`, which differs
from `I*` by a sign and `x ↦ −x`, and to which [DSS92, II.1.9.2, p. 202] refers `I*`. -/
theorem tendsto_smoothInversion_cocompact (hn : 2 ≤ n)
    (hf : ContinuousAt (cliffordCoordinates f) 0) :
    Tendsto (cliffordCoordinates (smoothInversion f)) (cocompact _) (𝓝 0) := by
  set B := LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
  have hcoord : cliffordCoordinates (smoothInversion f) = fun y =>
      B (cliffordCoordinates (cauchyKernel n) y) (cliffordCoordinates f (inversionMap y)) := by
    funext y
    simp only [B, LinearMap.coe_toContinuousLinearMap', cliffordCoordinates_apply,
      cliffordCoordinateMul_apply]
    rfl
  have hg : Tendsto (fun y => cliffordCoordinates f (inversionMap y)) (cocompact _)
      (𝓝 (cliffordCoordinates f 0)) :=
    hf.tendsto.comp tendsto_inversionMap_cocompact
  have hB := (B.continuous₂.tendsto (0, cliffordCoordinates f 0)).comp
    ((tendsto_cauchyKernel_cocompact hn).prodMk_nhds hg)
  rw [hcoord]
  simpa [Function.comp_def] using hB

end CliffordAnalysis

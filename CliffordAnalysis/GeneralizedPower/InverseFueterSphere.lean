/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.BiaxialFueter
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The sphere means of the Cauchy kernel and their Fueter primitives

[CPSS14, Example 2], pp. 10–12, the case `m = 3`, `k = 0` of the integrals `F^±_{k,m}` of the
introduction (p. 3): the means over the unit sphere `S² ⊂ ℝ³` of the Cauchy kernel
`G(x₀ + x) = (1/A₄) (x₀ − x)/|x₀ + x|⁴` of `ℝ⁴`, `A₄ = σ(S³) = 2π²`,

`N⁺(q) = ∫_{S²} G(q − ω) dS(ω)`,  `N⁻(q) = ∫_{S²} G(q − ω) ω dS(ω)`

(`cauchySphereMeanPlus`, `cauchySphereMeanMinus`), all in `Cl_{0,3}`, at `q = x₀ + x`,
`r = |x|`, `ω = x/r`, `z = x₀ + ir`. Every display of the example is proved:

* `cauchySphereMeanPlus_eq_radialAxialMul`, `cauchySphereMeanMinus_eq_radialAxialMul` — the
  axial forms `N^± = A^±(x₀, r) + ω B^±(x₀, r)` with the four coefficients as printed
  (`cauchySphereMeanPlusA`, `cauchySphereMeanPlusB`, `cauchySphereMeanMinusA`,
  `cauchySphereMeanMinusB`), at every `q` with `r > 0` off the sphere `{x₀ = 0, r = 1}`;
* `cauchySphereMeanPlus_slicePoint`, `cauchySphereMeanMinus_slicePoint` — the closed forms
  `N⁺(q) = (ω/(πr)) (1/(1 + q²) − (1/r) Im(arctan q))` and
  `N⁻(q) = (ω/(πr)) (arctan q + q/(1 + q²) − (1/r) Im(q arctan q))`, read on the slice through
  `sliceHom` (`a + ib ↦ a + bω`), at every `z ≠ i` with `Im z > 0`;
* `integral_mul_cauchySphereMeanPlusA`, `integral_cauchySphereMeanPlusB`,
  `integral_mul_cauchySphereMeanMinusA`, `integral_cauchySphereMeanMinusB` — the integrals
  `2π I₁ = 2π ∫_c^r t A(x₀, t) dt` and `2π I₂ = 2πr ∫_c^r B(x₀, t) dt` ((13), (14) with `N = 1`)
  as printed: the antiderivatives at `t = c`, `t = r`, and the values at `t = r` as
  `2 Re(arctan z)`, `2 Im(arctan z)`, `2 Re(z arctan z)`, `2 Im(z arctan z)`;
* `smoothCKLaplacian_radialAxialMul_arctan`, `smoothCKLaplacian_radialAxialMul_mul_arctan` —
  **the Fueter primitives**: `W⁺(z) = arctan z/(2π)` and `W⁻(z) = z arctan z/(2π)` are mapped to
  `N⁺` and `N⁻` by the Fueter map `Δ[u(x₀, r) + ω v(x₀, r)]` (`m = 3`, `k = 0`), `W^± = u + iv`,
  on `{q : x₀ + ir ∈ Ξ}`, `Ξ` the upper half plane minus the cut `{x₀ = 0, r ≥ 1}` of the
  principal `arctan`.

## The argument

At `q = x₀ + rη`, `η ∈ S²`, `G(q − ω) A₄ = φ(⟨ω, η⟩) (x₀ − rη + ω)` with
`φ(t) = (x₀² + r² + 1 − 2rt)⁻²`; for `N⁻` the factor `ω² = −1` turns the integrand into
`(x₀ − rη) φ ω − φ`, so no bivector part has to be integrated separately. Funk–Hecke on `S²`
(`sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic` and
`sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic` with `M = 1`, `σ(S¹) = 2π`)
gives `∫ φ(⟨ω, η⟩) dS = 2π ∫_{−1}^{1} φ` and `∫ φ(⟨ω, η⟩) ω dS = 2π (∫_{−1}^{1} t φ) η`, two
elementary integrals with explicit antiderivatives. The closed forms follow from the real and
imaginary parts of `1/(1 + z²)`, `z/(1 + z²)` and
`Im(arctan z) = (1/4) ln((x₀² + (r + 1)²)/(x₀² + (r − 1)²))`; the integrals from explicit
antiderivatives and `2 Re(arctan z) = arctan(2x₀/(1 − |z|²))` for `|z| < 1`. The Fueter primitives use the closed form of `Δ^{k+(m−1)/2}` on `(u + ωv) Pₖ`
(`smoothCKLaplacian_iterate_radialAxialMul_holomorphic_eqOn`, `K = 0`, `P = 1`):
`Δ[u + ωv] = −2r⁻¹ Im W' + ω 2(Re W'/r − Im W/r²)`, with `arctan' z = 1/(1 + z²)` on `Ξ` (through
`Complex.log` on the slit plane).

## Departures

* The integral identities with `arctan(2x₀/(1 − x₀² − t²))` need `1 − x₀² − t² ≠ 0` on `[c, r]`,
  which the source leaves implicit; they are stated for `0 < c ≤ r` and `x₀² + r² < 1`, which also
  puts `z` in the disc where `2 Re(arctan z) = arctan(2x₀/(1 − |z|²))` for the principal branch.
  The `B⁺` integral involves no `arctan` and is stated whenever `[c, r]` avoids the singular point
  `(x₀, t) = (0, 1)`.
* The closed form of `N⁻` holds for the principal `Complex.arctan` also on its cut `x₀ = 0`,
  `r > 1`: the real part of `arctan z` cancels. The axis `r = 0`, where `ω` is undefined, is
  excluded throughout; on the sphere `(x₀, r) = (0, 1)` the integrals diverge.
* The source obtains `W^±` from its formulas (8), (9) through `α₀`, `β₀` of (10)–(12); here the
  integrals are given in closed form and the Fueter primitives are verified directly.
* `coordDeriv_one_eq` and `hasDerivAt_line` repeat two private helpers of
  `Polyaxial/FueterFunkHeckeExamples.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex MeasureTheory Polynomial
open scoped ContDiff Real

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The two sphere means -/

/-- **`N⁺(q) = ∫_{S²} G(q − ω) dS(ω)`** [CPSS14, Example 2], p. 10, with
`G(x₀ + x) = (1/A₄) (x₀ − x)/|x₀ + x|⁴` the Cauchy kernel of `ℝ⁴` (p. 4), `A₄ = σ(S³) = 2π²`;
the library's `ckCauchyKernel` is `(x₀ − x)/|x₀ + x|⁴`. -/
def cauchySphereMeanPlus (p : ℝ × EuclideanPoint 3) : EuclideanCliffordAlgebra 3 :=
  ((sphereMeasure 4).real univ)⁻¹ • sphereIntegral fun ξ : unitSphere 3 =>
    ckCauchyKernel 3 (p.1, p.2 - spherePoint ξ)

/-- **`N⁻(q) = ∫_{S²} G(q − ω) ω dS(ω)`** [CPSS14, Example 2], p. 10, the unit vector `ω`
multiplied on the right. -/
def cauchySphereMeanMinus (p : ℝ × EuclideanPoint 3) : EuclideanCliffordAlgebra 3 :=
  ((sphereMeasure 4).real univ)⁻¹ • sphereIntegral fun ξ : unitSphere 3 =>
    ckCauchyKernel 3 (p.1, p.2 - spherePoint ξ) * sliceUnit ξ

/-! ## The kernel on the sphere -/

/-- `A₄ = σ(S³) = 2π²`. -/
private theorem sphereMeasure_real_univ_four : (sphereMeasure 4).real univ = 2 * π ^ 2 :=
  ClassicalAnalysis.SzegoDiagonals.ExistingNormalization.realSphereArea_four

private theorem ckCauchyKernel_three (y₀ : ℝ) (y : EuclideanPoint 3) :
    ckCauchyKernel 3 (y₀, y) = ((y₀ ^ 2 + euclideanNormSq y) ^ 2)⁻¹ •
      (y₀ • (1 : EuclideanCliffordAlgebra 3) - CliffordAlgebra.ι (euclideanQuadraticForm 3) y) := by
  have h0 : 0 ≤ y₀ ^ 2 + euclideanNormSq y := by positivity [euclideanNormSq_nonneg y]
  have hp : (y₀ ^ 2 + euclideanNormSq y) ^ (-(((3 : ℕ) : ℝ) + 1) / 2) =
      ((y₀ ^ 2 + euclideanNormSq y) ^ 2)⁻¹ := by
    rw [show (-(((3 : ℕ) : ℝ) + 1) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h0,
      Real.rpow_natCast]
  simp only [ckCauchyKernel, smoothAxial, ckKernelA, ckKernelB, hp]
  module

private theorem euclideanNormSq_smul_spherePoint_sub (r : ℝ) (η ξ : unitSphere 3) :
    euclideanNormSq (r • spherePoint η - spherePoint ξ) =
      r ^ 2 + 1 - 2 * r * inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η := by
  have he : r • spherePoint η - spherePoint ξ =
      euclideanSpaceEquiv 3 (r • (η : EuclideanSpace ℝ (Fin 3)) - ξ) := by
    simp [spherePoint, map_sub, map_smul]
  rw [he, ← norm_sq_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply,
    norm_sub_sq_real, norm_smul, norm_coe_unitSphere, norm_coe_unitSphere, inner_smul_left,
    real_inner_comm]
  simp only [Real.norm_eq_abs, conj_trivial, mul_one, one_pow, sq_abs]
  ring

/-- The profile `φ(t) = 1/(x₀² + r² + 1 − 2rt)²` of `|q − ω|⁻⁴` along `t = ⟨ω, η⟩`. -/
private def kernelProfile (x₀ r t : ℝ) : ℝ := ((x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * t)) ^ 2)⁻¹

private theorem kernelProfile_base_pos {x₀ r t : ℝ} (hr : 0 ≤ r) (hq : 0 < x₀ ^ 2 + (r - 1) ^ 2)
    (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * t) := by
  nlinarith [ht.2, mul_le_mul_of_nonneg_left ht.2 hr]

private theorem continuousOn_kernelProfile {x₀ r : ℝ} (hr : 0 ≤ r)
    (hq : 0 < x₀ ^ 2 + (r - 1) ^ 2) : ContinuousOn (kernelProfile x₀ r) (Icc (-1) 1) := by
  unfold kernelProfile
  exact (Continuous.continuousOn (by fun_prop)).inv₀ fun t ht =>
    pow_ne_zero 2 (kernelProfile_base_pos hr hq ht).ne'

private theorem continuousOn_mul_kernelProfile {x₀ r : ℝ} (hr : 0 ≤ r)
    (hq : 0 < x₀ ^ 2 + (r - 1) ^ 2) :
    ContinuousOn (fun t => t * kernelProfile x₀ r t) (Icc (-1) 1) :=
  continuousOn_id.mul (continuousOn_kernelProfile hr hq)

/-- The integrand of `N⁺` at `q = x₀ + rη`: `G(q − ω) A₄ = φ(⟨ω, η⟩) (x₀ − rη) + φ(⟨ω, η⟩) ω`. -/
private theorem ckCauchyKernel_smul_spherePoint_sub (x₀ r : ℝ) (η ξ : unitSphere 3) :
    ckCauchyKernel 3 (x₀, r • spherePoint η - spherePoint ξ) =
      kernelProfile x₀ r (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) •
          (x₀ • (1 : EuclideanCliffordAlgebra 3) - r • sliceUnit η) +
        kernelProfile x₀ r (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) • sliceUnit ξ := by
  rw [ckCauchyKernel_three, euclideanNormSq_smul_spherePoint_sub, map_sub, map_smul]
  simp only [kernelProfile, sliceUnit]
  module

/-! ## Funk–Hecke on `S²` -/

private theorem cliffordPolynomialRealize_one_three (x : EuclideanPoint 3) :
    cliffordPolynomialRealize 3 1 x = 1 :=
  cliffordPolynomialRealize_ofClifford_one x

private theorem continuous_comp_inner {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1))
    (η : unitSphere 3) :
    Continuous fun ξ : unitSphere 3 => F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) :=
  hF.comp_continuous (continuous_subtype_val.inner continuous_const) fun ξ =>
    inner_unitSphere_mem_Icc ξ η

private theorem continuous_sphereCoordinates_sliceUnit :
    Continuous (sphereCoordinates fun ξ : unitSphere 3 => sliceUnit ξ) := by
  have hL : Continuous ((euclideanCliffordCoordinateEquiv 3).toLinearMap ∘ₗ
      CliffordAlgebra.ι (euclideanQuadraticForm 3)) := LinearMap.continuous_of_finiteDimensional _
  exact hL.comp continuous_spherePoint

private theorem integrable_comp_inner_smul_const {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1))
    (η : unitSphere 3) (c : EuclideanCliffordAlgebra 3) :
    Integrable (sphereCoordinates fun ξ : unitSphere 3 =>
      F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) • c) (sphereMeasure 3) :=
  integrable_sphereCoordinates_smul (continuous_comp_inner hF η)
    (integrable_sphereCoordinates (by unfold sphereCoordinates; exact continuous_const))

private theorem integrable_comp_inner_smul_sliceUnit {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (η : unitSphere 3) :
    Integrable (sphereCoordinates fun ξ : unitSphere 3 =>
      F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) • sliceUnit ξ) (sphereMeasure 3) :=
  integrable_sphereCoordinates_smul (continuous_comp_inner hF η)
    (integrable_sphereCoordinates continuous_sphereCoordinates_sliceUnit)

/-- Funk–Hecke on `S²` for the constant `1`: `∫ F(⟨ω, η⟩) dS(ω) = 2π ∫_{−1}^{1} F`. -/
private theorem sphereIntegral_comp_inner_smul_one {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (η : unitSphere 3) :
    sphereIntegral (fun ξ : unitSphere 3 =>
        F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) • (1 : EuclideanCliffordAlgebra 3)) =
      (2 * π * ∫ t in (-1 : ℝ)..1, F t) • 1 := by
  have h := sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic hF
    one_mem_homogeneousMonogenicSubmodule η
  simp only [sphereRestrict_apply, cliffordPolynomialRealize_one_three] at h
  rw [h, funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn le_rfl hF,
    show (3 - 1 : ℕ) = 2 from rfl, sphereMeasure_real_univ_two]
  congr 2
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp

/-- `∫ F(⟨ω, η⟩) c dS(ω) = 2π (∫_{−1}^{1} F) c` for a constant `c`. -/
private theorem sphereIntegral_comp_inner_smul_const {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (η : unitSphere 3) (c : EuclideanCliffordAlgebra 3) :
    sphereIntegral (fun ξ : unitSphere 3 => F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) • c) =
      (2 * π * ∫ t in (-1 : ℝ)..1, F t) • c := by
  have e : (fun ξ : unitSphere 3 => F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) • c) =
      fun ξ : unitSphere 3 =>
        (F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) • (1 : EuclideanCliffordAlgebra 3)) * c := by
    funext ξ; rw [smul_one_mul]
  rw [e, sphereIntegral_mul_right _ (integrable_comp_inner_smul_const hF η 1),
    sphereIntegral_comp_inner_smul_one hF η, smul_one_mul]

/-- Funk–Hecke on `S²` for `ω`: `∫ F(⟨ω, η⟩) ω dS(ω) = 2π (∫_{−1}^{1} t F(t) dt) η`. -/
private theorem sphereIntegral_comp_inner_smul_sliceUnit {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (η : unitSphere 3) :
    sphereIntegral (fun ξ : unitSphere 3 =>
        F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) • sliceUnit ξ) =
      (2 * π * ∫ t in (-1 : ℝ)..1, t * F t) • sliceUnit η := by
  have h := sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic hF
    one_mem_homogeneousMonogenicSubmodule η
  simp only [sphereRestrict_apply, cliffordPolynomialRealize_one_three, mul_one] at h
  rw [show (fun ξ : unitSphere 3 => F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) • sliceUnit ξ) =
    fun ξ : unitSphere 3 => F (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) •
      CliffordAlgebra.ι (euclideanQuadraticForm 3) (euclideanSpaceEquiv 3 ξ) from rfl, h,
    funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn le_rfl hF,
    show (3 - 1 : ℕ) = 2 from rfl, sphereMeasure_real_univ_two]
  congr 2
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [zero_add, gegenbauerPolynomial_one, eval_mul, eval_C, eval_X]
  norm_num
  ring

/-! ## The elementary integrals -/

private theorem integral_kernelProfile {x₀ r : ℝ} (hr : 0 < r) (hq : 0 < x₀ ^ 2 + (r - 1) ^ 2) :
    ∫ t in (-1 : ℝ)..1, kernelProfile x₀ r t =
      2 / ((x₀ ^ 2 + (r - 1) ^ 2) * (x₀ ^ 2 + (r + 1) ^ 2)) := by
  have hb : ∀ t ∈ uIcc (-1 : ℝ) 1, 0 < x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * t) := fun t ht =>
    kernelProfile_base_pos hr.le hq (by rwa [uIcc_of_le (by norm_num)] at ht)
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun t => (2 * r * (x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * t)))⁻¹) (kernelProfile x₀ r t) t := by
    intro t ht
    have hb' := (hb t ht).ne'
    have h1 : HasDerivAt (fun t => 2 * r * (x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * t)))
        (-(4 * r ^ 2)) t := by
      have := ((((hasDerivAt_id t).const_mul (2 * r)).const_sub (r ^ 2 + 1)).const_add
        (x₀ ^ 2)).const_mul (2 * r)
      convert this using 1 <;> simp; ring
    convert h1.inv (by positivity) using 1
    simp only [kernelProfile]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuousOn_kernelProfile hr.le hq).mono
    (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable]
  have hp : 0 < x₀ ^ 2 + (r + 1) ^ 2 := by positivity
  rw [show x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * 1) = x₀ ^ 2 + (r - 1) ^ 2 by ring,
    show x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * -1) = x₀ ^ 2 + (r + 1) ^ 2 by ring]
  field_simp
  ring

/-- `L(x₀, r) = ln((x₀² + (r + 1)²)/(x₀² + (r − 1)²))`. -/
private def logRatio (x₀ r : ℝ) : ℝ := Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2))

private theorem integral_mul_kernelProfile {x₀ r : ℝ} (hr : 0 < r)
    (hq : 0 < x₀ ^ 2 + (r - 1) ^ 2) :
    ∫ t in (-1 : ℝ)..1, t * kernelProfile x₀ r t =
      (x₀ ^ 2 + r ^ 2 + 1) / (r * ((x₀ ^ 2 + (r - 1) ^ 2) * (x₀ ^ 2 + (r + 1) ^ 2))) -
        logRatio x₀ r / (4 * r ^ 2) := by
  have hb : ∀ t ∈ uIcc (-1 : ℝ) 1, 0 < x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * t) := fun t ht =>
    kernelProfile_base_pos hr.le hq (by rwa [uIcc_of_le (by norm_num)] at ht)
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun t => (x₀ ^ 2 + r ^ 2 + 1) / (4 * r ^ 2 * (x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * t))) +
        Real.log (x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * t)) / (4 * r ^ 2))
      (t * kernelProfile x₀ r t) t := by
    intro t ht
    have hb' := (hb t ht).ne'
    have h0 : HasDerivAt (fun t => x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * t)) (-(2 * r)) t := by
      have := (((hasDerivAt_id t).const_mul (2 * r)).const_sub (r ^ 2 + 1)).const_add (x₀ ^ 2)
      convert this using 1 <;> simp
    have h1 := ((h0.const_mul (4 * r ^ 2)).inv (by positivity)).const_mul (x₀ ^ 2 + r ^ 2 + 1)
    have h2 := (h0.log hb').div_const (4 * r ^ 2)
    convert h1.add h2 using 1
    · funext s; simp only [Pi.add_apply, Pi.inv_apply, div_eq_mul_inv]
    · simp only [kernelProfile]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuousOn_mul_kernelProfile hr.le
    hq).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable]
  have hp : 0 < x₀ ^ 2 + (r + 1) ^ 2 := by positivity
  rw [logRatio, Real.log_div hp.ne' hq.ne',
    show x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * 1) = x₀ ^ 2 + (r - 1) ^ 2 by ring,
    show x₀ ^ 2 + (r ^ 2 + 1 - 2 * r * -1) = x₀ ^ 2 + (r + 1) ^ 2 by ring]
  field_simp
  ring

/-! ## The axial coefficients -/

/-- The denominator `(1 + x₀² − r²)² + 4x₀²r² = (x₀² + (r − 1)²)(x₀² + (r + 1)²)` of
[CPSS14, Example 2]. -/
private abbrev axialDenom (t : Fin 2 → ℝ) : ℝ := (1 + t 0 ^ 2 - t 1 ^ 2) ^ 2 + 4 * t 0 ^ 2 * t 1 ^ 2

/-- **`A⁺(x₀, r) = (1/π) 2x₀/((1 + x₀² − r²)² + 4x₀²r²)`** [CPSS14, Example 2], p. 11,
the scalar coefficient of `N⁺`, at `t = (x₀, r)`. -/
def cauchySphereMeanPlusA (t : Fin 2 → ℝ) : ℝ :=
  1 / π * (2 * t 0 / ((1 + t 0 ^ 2 - t 1 ^ 2) ^ 2 + 4 * t 0 ^ 2 * t 1 ^ 2))

/-- **`B⁺(x₀, r) = (1/(2πr)) (2(1 + x₀² − r²)/((1 + x₀² − r²)² + 4x₀²r²)
− (1/(2r)) ln((x₀² + (r + 1)²)/(x₀² + (r − 1)²)))`** [CPSS14, Example 2], p. 11, the vector
coefficient of `N⁺`. -/
def cauchySphereMeanPlusB (t : Fin 2 → ℝ) : ℝ :=
  1 / (2 * π * t 1) * (2 * (1 + t 0 ^ 2 - t 1 ^ 2) /
      ((1 + t 0 ^ 2 - t 1 ^ 2) ^ 2 + 4 * t 0 ^ 2 * t 1 ^ 2) -
    1 / (2 * t 1) * Real.log ((t 0 ^ 2 + (t 1 + 1) ^ 2) / (t 0 ^ 2 + (t 1 - 1) ^ 2)))

/-- **`A⁻(x₀, r) = (1/(2π)) ((1/(2r)) ln((x₀² + (r − 1)²)/(x₀² + (r + 1)²))
+ 2(x₀² + r² − 1)/((1 + x₀² − r²)² + 4x₀²r²))`** [CPSS14, Example 2], pp. 11–12, the scalar
coefficient of `N⁻`. -/
def cauchySphereMeanMinusA (t : Fin 2 → ℝ) : ℝ :=
  1 / (2 * π) * (1 / (2 * t 1) * Real.log ((t 0 ^ 2 + (t 1 - 1) ^ 2) / (t 0 ^ 2 + (t 1 + 1) ^ 2)) +
    2 * (t 0 ^ 2 + t 1 ^ 2 - 1) / ((1 + t 0 ^ 2 - t 1 ^ 2) ^ 2 + 4 * t 0 ^ 2 * t 1 ^ 2))

/-- **`B⁻(x₀, r) = (x₀/(2πr)) ((1/(2r)) ln((x₀² + (r − 1)²)/(x₀² + (r + 1)²))
+ 2(1 + x₀² + r²)/((1 + x₀² − r²)² + 4x₀²r²))`** [CPSS14, Example 2], p. 12, the vector
coefficient of `N⁻`. -/
def cauchySphereMeanMinusB (t : Fin 2 → ℝ) : ℝ :=
  t 0 / (2 * π * t 1) * (1 / (2 * t 1) *
      Real.log ((t 0 ^ 2 + (t 1 - 1) ^ 2) / (t 0 ^ 2 + (t 1 + 1) ^ 2)) +
    2 * (1 + t 0 ^ 2 + t 1 ^ 2) / ((1 + t 0 ^ 2 - t 1 ^ 2) ^ 2 + 4 * t 0 ^ 2 * t 1 ^ 2))

private theorem log_ratio_swap {x₀ r : ℝ} (hq : 0 < x₀ ^ 2 + (r - 1) ^ 2)
    (hp : 0 < x₀ ^ 2 + (r + 1) ^ 2) :
    Real.log ((x₀ ^ 2 + (r - 1) ^ 2) / (x₀ ^ 2 + (r + 1) ^ 2)) = -logRatio x₀ r := by
  rw [logRatio, Real.log_div hq.ne' hp.ne', Real.log_div hp.ne' hq.ne']
  ring

private theorem axialDenom_eq (x₀ r : ℝ) :
    (1 + x₀ ^ 2 - r ^ 2) ^ 2 + 4 * x₀ ^ 2 * r ^ 2 =
      (x₀ ^ 2 + (r - 1) ^ 2) * (x₀ ^ 2 + (r + 1) ^ 2) := by ring

/-! ## The sphere means off the axis -/

/-- **The core computation for `N⁺`**: at `q = x₀ + rη`, `r > 0`, `q ∉ S²`. -/
private theorem cauchySphereMeanPlus_smul_spherePoint {x₀ r : ℝ} (hr : 0 < r)
    (hq : 0 < x₀ ^ 2 + (r - 1) ^ 2) (η : unitSphere 3) :
    cauchySphereMeanPlus (x₀, r • spherePoint η) =
      cauchySphereMeanPlusA ![x₀, r] • 1 + cauchySphereMeanPlusB ![x₀, r] • sliceUnit η := by
  have hF := continuousOn_kernelProfile hr.le hq
  unfold cauchySphereMeanPlus
  simp only [ckCauchyKernel_smul_spherePoint_sub]
  rw [sphereIntegral_add (integrable_comp_inner_smul_const hF η _)
      (integrable_comp_inner_smul_sliceUnit hF η), sphereIntegral_comp_inner_smul_const hF η,
    sphereIntegral_comp_inner_smul_sliceUnit hF η, integral_kernelProfile hr hq,
    integral_mul_kernelProfile hr hq, sphereMeasure_real_univ_four]
  have hp : 0 < x₀ ^ 2 + (r + 1) ^ 2 := by positivity
  have hA : cauchySphereMeanPlusA ![x₀, r] = (2 * π ^ 2)⁻¹ *
      (2 * π * (2 / ((x₀ ^ 2 + (r - 1) ^ 2) * (x₀ ^ 2 + (r + 1) ^ 2))) * x₀) := by
    simp only [cauchySphereMeanPlusA, Matrix.cons_val_zero, Matrix.cons_val_one,
      axialDenom_eq]
    field_simp
  have hB : cauchySphereMeanPlusB ![x₀, r] = (2 * π ^ 2)⁻¹ *
      (2 * π * ((x₀ ^ 2 + r ^ 2 + 1) / (r * ((x₀ ^ 2 + (r - 1) ^ 2) * (x₀ ^ 2 + (r + 1) ^ 2))) -
        logRatio x₀ r / (4 * r ^ 2)) -
        2 * π * (2 / ((x₀ ^ 2 + (r - 1) ^ 2) * (x₀ ^ 2 + (r + 1) ^ 2))) * r) := by
    simp only [cauchySphereMeanPlusB, Matrix.cons_val_zero, Matrix.cons_val_one,
      axialDenom_eq, logRatio]
    field_simp
    ring
  rw [hA, hB]
  module

/-- **The core computation for `N⁻`**: at `q = x₀ + rη`, `r > 0`, `q ∉ S²`. -/
private theorem cauchySphereMeanMinus_smul_spherePoint {x₀ r : ℝ} (hr : 0 < r)
    (hq : 0 < x₀ ^ 2 + (r - 1) ^ 2) (η : unitSphere 3) :
    cauchySphereMeanMinus (x₀, r • spherePoint η) =
      cauchySphereMeanMinusA ![x₀, r] • 1 + cauchySphereMeanMinusB ![x₀, r] • sliceUnit η := by
  have hF := continuousOn_kernelProfile hr.le hq
  set c : EuclideanCliffordAlgebra 3 := x₀ • (1 : EuclideanCliffordAlgebra 3) - r • sliceUnit η
  have e : ∀ ξ : unitSphere 3, ckCauchyKernel 3 (x₀, r • spherePoint η - spherePoint ξ) *
      sliceUnit ξ = c * (kernelProfile x₀ r (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) •
        sliceUnit ξ) -
      kernelProfile x₀ r (inner ℝ (ξ : EuclideanSpace ℝ (Fin 3)) η) •
        (1 : EuclideanCliffordAlgebra 3) := by
    intro ξ
    rw [ckCauchyKernel_smul_spherePoint_sub, add_mul, smul_mul_assoc, smul_mul_assoc,
      sliceUnit_mul_self, mul_smul_comm]
    module
  unfold cauchySphereMeanMinus
  simp only [e]
  rw [sphereIntegral_sub (integrable_sphereCoordinates_mul_left c
      (integrable_comp_inner_smul_sliceUnit hF η)) (integrable_comp_inner_smul_const hF η 1),
    sphereIntegral_mul_left c (integrable_comp_inner_smul_sliceUnit hF η),
    sphereIntegral_comp_inner_smul_const hF η, sphereIntegral_comp_inner_smul_sliceUnit hF η,
    integral_kernelProfile hr hq, integral_mul_kernelProfile hr hq,
    sphereMeasure_real_univ_four, mul_smul_comm]
  simp only [c, sub_mul, smul_mul_assoc, one_mul, sliceUnit_mul_self]
  have hp : 0 < x₀ ^ 2 + (r + 1) ^ 2 := by positivity
  have hA : cauchySphereMeanMinusA ![x₀, r] = (2 * π ^ 2)⁻¹ *
      (2 * π * ((x₀ ^ 2 + r ^ 2 + 1) / (r * ((x₀ ^ 2 + (r - 1) ^ 2) * (x₀ ^ 2 + (r + 1) ^ 2))) -
        logRatio x₀ r / (4 * r ^ 2)) * r -
        2 * π * (2 / ((x₀ ^ 2 + (r - 1) ^ 2) * (x₀ ^ 2 + (r + 1) ^ 2)))) := by
    simp only [cauchySphereMeanMinusA, Matrix.cons_val_zero, Matrix.cons_val_one,
      axialDenom_eq, log_ratio_swap hq hp]
    field_simp
    ring
  have hB : cauchySphereMeanMinusB ![x₀, r] = (2 * π ^ 2)⁻¹ *
      (2 * π * ((x₀ ^ 2 + r ^ 2 + 1) / (r * ((x₀ ^ 2 + (r - 1) ^ 2) * (x₀ ^ 2 + (r + 1) ^ 2))) -
        logRatio x₀ r / (4 * r ^ 2)) * x₀) := by
    simp only [cauchySphereMeanMinusB, Matrix.cons_val_zero, Matrix.cons_val_one,
      axialDenom_eq, log_ratio_swap hq hp]
    field_simp
    ring
  rw [hA, hB]
  module

/-- `(u + ωv) · 1` at `x₀ + rη`, `r > 0`, is `u(x₀, r) + η v(x₀, r)`. -/
private theorem radialAxialMul_smul_spherePoint (u v : (Fin 2 → ℝ) → ℝ) {x₀ r : ℝ} (hr : 0 < r)
    (η : unitSphere 3) :
    radialAxialMul 3 u v (fun _ => 1) (x₀, r • spherePoint η) =
      u ![x₀, r] • 1 + v ![x₀, r] • sliceUnit η := by
  have hn : Real.sqrt (euclideanNormSq (r • spherePoint η)) = r := by
    have := euclideanNorm_smul_spherePoint r η
    rw [euclideanNorm, abs_of_pos hr] at this
    exact this
  simp only [radialAxialMul, mul_one, hn, map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem pos_of_ne_axisPoint {x₀ r : ℝ} (h : (![x₀, r] : Fin 2 → ℝ) ≠ ![0, 1]) :
    0 < x₀ ^ 2 + (r - 1) ^ 2 := by
  rcases (by positivity : 0 ≤ x₀ ^ 2 + (r - 1) ^ 2).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have hx : x₀ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg (r - 1)]
    have hr : r = 1 := by nlinarith [sq_nonneg x₀, sq_nonneg (r - 1)]
    exact h (by rw [hx, hr])

private theorem eq_smul_spherePoint_of_mem {p : ℝ × EuclideanPoint 3}
    (hp : 0 < Real.sqrt (euclideanNormSq p.2)) :
    ∃ η : unitSphere 3, p = (p.1, Real.sqrt (euclideanNormSq p.2) • spherePoint η) := by
  have h2 : p.2 ≠ 0 := by
    rintro h; simp [h, euclideanNormSq] at hp
  obtain ⟨η, hη⟩ := exists_slicePoint_eq p h2
  refine ⟨η, ?_⟩
  conv_lhs => rw [← hη]
  simp [slicePoint, euclideanNorm]

/-! ## The axial forms -/

/-- **[CPSS14, Example 2], p. 11**: `N⁺(q) = A⁺(x₀, r) + ω B⁺(x₀, r)` with the printed
`A⁺ = (1/π) 2x₀/((1 + x₀² − r²)² + 4x₀²r²)` and
`B⁺ = (1/(2πr)) (2(1 + x₀² − r²)/((1 + x₀² − r²)² + 4x₀²r²) − (1/(2r)) ln((x₀² + (r + 1)²)/(x₀² +
(r − 1)²)))`, at every `q = x₀ + x` with `r = |x| > 0` off the sphere (`(x₀, r) ≠ (0, 1)`). -/
theorem cauchySphereMeanPlus_eq_radialAxialMul :
    EqOn cauchySphereMeanPlus
      (radialAxialMul 3 cauchySphereMeanPlusA cauchySphereMeanPlusB fun _ => 1)
      (radialAxialDomain 3 {t | 0 < t 1 ∧ t ≠ ![0, 1]}) := by
  intro p ⟨hr, hne⟩
  simp only [radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_zero] at hr hne
  obtain ⟨η, hη⟩ := eq_smul_spherePoint_of_mem hr
  rw [hη, cauchySphereMeanPlus_smul_spherePoint hr (pos_of_ne_axisPoint hne),
    radialAxialMul_smul_spherePoint _ _ hr]

/-- **[CPSS14, Example 2], pp. 11–12**: `N⁻(q) = A⁻(x₀, r) + ω B⁻(x₀, r)` with the printed
`A⁻ = (1/(2π)) ((1/(2r)) ln((x₀² + (r − 1)²)/(x₀² + (r + 1)²)) + 2(x₀² + r² − 1)/((1 + x₀² − r²)² +
4x₀²r²))` and `B⁻ = (x₀/(2πr)) ((1/(2r)) ln((x₀² + (r − 1)²)/(x₀² + (r + 1)²)) + 2(1 + x₀² + r²)/
((1 + x₀² − r²)² + 4x₀²r²))`, at every `q` with `r > 0` off the sphere. -/
theorem cauchySphereMeanMinus_eq_radialAxialMul :
    EqOn cauchySphereMeanMinus
      (radialAxialMul 3 cauchySphereMeanMinusA cauchySphereMeanMinusB fun _ => 1)
      (radialAxialDomain 3 {t | 0 < t 1 ∧ t ≠ ![0, 1]}) := by
  intro p ⟨hr, hne⟩
  simp only [radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_zero] at hr hne
  obtain ⟨η, hη⟩ := eq_smul_spherePoint_of_mem hr
  rw [hη, cauchySphereMeanMinus_smul_spherePoint hr (pos_of_ne_axisPoint hne),
    radialAxialMul_smul_spherePoint _ _ hr]

/-! ## The complex numbers `1/(1 + z²)`, `z/(1 + z²)`, `arctan z` -/

private theorem re_one_div_one_add_sq (z : ℂ) :
    (1 / (1 + z ^ 2)).re =
      (1 + z.re ^ 2 - z.im ^ 2) / ((1 + z.re ^ 2 - z.im ^ 2) ^ 2 + 4 * z.re ^ 2 * z.im ^ 2) := by
  simp only [div_re, normSq_apply, one_re, one_im, add_re, add_im, sq, mul_re, mul_im]
  ring

private theorem im_one_div_one_add_sq (z : ℂ) :
    (1 / (1 + z ^ 2)).im =
      -(2 * z.re * z.im) / ((1 + z.re ^ 2 - z.im ^ 2) ^ 2 + 4 * z.re ^ 2 * z.im ^ 2) := by
  simp only [div_im, normSq_apply, one_re, one_im, add_re, add_im, sq, mul_re, mul_im]
  ring

private theorem re_div_one_add_sq (z : ℂ) :
    (z / (1 + z ^ 2)).re =
      z.re * (1 + z.re ^ 2 + z.im ^ 2) /
        ((1 + z.re ^ 2 - z.im ^ 2) ^ 2 + 4 * z.re ^ 2 * z.im ^ 2) := by
  simp only [div_re, normSq_apply, one_re, one_im, add_re, add_im, sq, mul_re, mul_im]
  ring

private theorem im_div_one_add_sq (z : ℂ) :
    (z / (1 + z ^ 2)).im =
      z.im * (1 - z.re ^ 2 - z.im ^ 2) /
        ((1 + z.re ^ 2 - z.im ^ 2) ^ 2 + 4 * z.re ^ 2 * z.im ^ 2) := by
  simp only [div_im, normSq_apply, one_re, one_im, add_re, add_im, sq, mul_re, mul_im]
  ring

private theorem normSq_one_add_mul_I (z : ℂ) :
    normSq (1 + z * I) = z.re ^ 2 + (z.im - 1) ^ 2 := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im, I_re, I_im]
  ring

private theorem normSq_one_sub_mul_I (z : ℂ) :
    normSq (1 - z * I) = z.re ^ 2 + (z.im + 1) ^ 2 := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im, I_re, I_im]
  ring

/-- `Im arctan z = (1/4) ln((x₀² + (r + 1)²)/(x₀² + (r − 1)²))` off `±i`, for every branch. -/
private theorem im_arctan {z : ℂ} (h₁ : 0 < z.re ^ 2 + (z.im - 1) ^ 2)
    (h₂ : 0 < z.re ^ 2 + (z.im + 1) ^ 2) : (arctan z).im = logRatio z.re z.im / 4 := by
  have hn : ∀ u : ℂ, Real.log ‖u‖ = Real.log (normSq u) / 2 := fun u => by
    rw [← Complex.sq_norm, Real.log_pow]; push_cast; ring
  have ha : (1 + z * I) ≠ 0 := fun h => by
    have := normSq_one_add_mul_I z; rw [h, map_zero] at this; linarith
  have hb : (1 - z * I) ≠ 0 := fun h => by
    have := normSq_one_sub_mul_I z; rw [h, map_zero] at this; linarith
  rw [arctan, mul_im, log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 ha)
    (norm_ne_zero_iff.2 hb), hn, hn, normSq_one_add_mul_I, normSq_one_sub_mul_I, logRatio,
    Real.log_div h₂.ne' h₁.ne']
  simp
  ring

/-- `2 Re arctan z = arctan(2x₀/(1 − x₀² − r²))` in the open unit disc. -/
private theorem two_mul_re_arctan {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 < 1) :
    2 * (arctan z).re = Real.arctan (2 * z.re / (1 - z.re ^ 2 - z.im ^ 2)) := by
  set w := (1 + z * I) / (1 - z * I)
  have hb : 0 < normSq (1 - z * I) := by
    rw [normSq_one_sub_mul_I]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hwre : w.re = (1 - z.re ^ 2 - z.im ^ 2) / normSq (1 - z * I) := by
    simp only [w, div_re, sub_re, sub_im, add_re, add_im, mul_re, mul_im, one_re, one_im, I_re,
      I_im]
    rw [← add_div]; congr 1; ring
  have hwim : w.im = 2 * z.re / normSq (1 - z * I) := by
    simp only [w, div_im, sub_re, sub_im, add_re, add_im, mul_re, mul_im, one_re, one_im, I_re,
      I_im]
    rw [div_sub_div_same]; congr 1; ring
  have hre : 0 < w.re := by rw [hwre]; exact div_pos (by linarith) hb
  have harg := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have h2 : 2 * (arctan z).re = w.arg := by
    simp [arctan, w, mul_re, log_im]
    ring
  rw [h2, ← Real.arctan_tan (abs_lt.1 harg).1 (abs_lt.1 harg).2, tan_arg, hwre, hwim,
    div_div_div_cancel_right₀ hb.ne']

/-! ## The coefficients through `z = x₀ + ir` -/

private theorem planeToC_re' (t : Fin 2 → ℝ) : (planeToC t).re = t 0 := by simp [planeToC]

private theorem planeToC_im' (t : Fin 2 → ℝ) : (planeToC t).im = t 1 := by simp [planeToC]

private theorem axialDenom_pos {t : Fin 2 → ℝ} (hr : 0 < t 1)
    (hq : 0 < t 0 ^ 2 + (t 1 - 1) ^ 2) :
    0 < (1 + t 0 ^ 2 - t 1 ^ 2) ^ 2 + 4 * t 0 ^ 2 * t 1 ^ 2 := by
  rw [axialDenom_eq]; exact mul_pos hq (by nlinarith [sq_nonneg (t 0)])

/-- `A⁺ = −(πr)⁻¹ Im (1/(1 + z²))`. -/
private theorem plusA_eq {t : Fin 2 → ℝ} (hr : 0 < t 1) (hq : 0 < t 0 ^ 2 + (t 1 - 1) ^ 2) :
    cauchySphereMeanPlusA t = -(π * t 1)⁻¹ * (1 / (1 + planeToC t ^ 2)).im := by
  have hD := (axialDenom_pos hr hq).ne'
  rw [im_one_div_one_add_sq, planeToC_re', planeToC_im', cauchySphereMeanPlusA]
  field_simp

/-- `B⁺ = (πr)⁻¹ (Re (1/(1 + z²)) − Im arctan z / r)`. -/
private theorem plusB_eq {t : Fin 2 → ℝ} (hr : 0 < t 1) (hq : 0 < t 0 ^ 2 + (t 1 - 1) ^ 2) :
    cauchySphereMeanPlusB t =
      (π * t 1)⁻¹ * ((1 / (1 + planeToC t ^ 2)).re - (arctan (planeToC t)).im / t 1) := by
  have hD := (axialDenom_pos hr hq).ne'
  rw [re_one_div_one_add_sq, im_arctan (by rwa [planeToC_re', planeToC_im'])
    (by rw [planeToC_re', planeToC_im']; nlinarith [sq_nonneg (t 0)]), planeToC_re', planeToC_im',
    cauchySphereMeanPlusB, logRatio]
  field_simp
  ring

/-- `A⁻ = −(πr)⁻¹ Im (arctan z + z/(1 + z²))`. -/
private theorem minusA_eq {t : Fin 2 → ℝ} (hr : 0 < t 1) (hq : 0 < t 0 ^ 2 + (t 1 - 1) ^ 2) :
    cauchySphereMeanMinusA t =
      -(π * t 1)⁻¹ * (arctan (planeToC t) + planeToC t / (1 + planeToC t ^ 2)).im := by
  have hD := (axialDenom_pos hr hq).ne'
  have hp : 0 < t 0 ^ 2 + (t 1 + 1) ^ 2 := by nlinarith [sq_nonneg (t 0)]
  rw [add_im, im_div_one_add_sq, im_arctan (by rwa [planeToC_re', planeToC_im'])
    (by rwa [planeToC_re', planeToC_im']), planeToC_re', planeToC_im',
    cauchySphereMeanMinusA, log_ratio_swap hq hp]
  field_simp
  ring

/-- `B⁻ = (πr)⁻¹ (Re (arctan z + z/(1 + z²)) − Im (z arctan z)/r)`. -/
private theorem minusB_eq {t : Fin 2 → ℝ} (hr : 0 < t 1) (hq : 0 < t 0 ^ 2 + (t 1 - 1) ^ 2) :
    cauchySphereMeanMinusB t =
      (π * t 1)⁻¹ * ((arctan (planeToC t) + planeToC t / (1 + planeToC t ^ 2)).re -
        (planeToC t * arctan (planeToC t)).im / t 1) := by
  have hD := (axialDenom_pos hr hq).ne'
  have hp : 0 < t 0 ^ 2 + (t 1 + 1) ^ 2 := by nlinarith [sq_nonneg (t 0)]
  rw [add_re, mul_im, re_div_one_add_sq, im_arctan (by rwa [planeToC_re', planeToC_im'])
    (by rwa [planeToC_re', planeToC_im']), planeToC_re', planeToC_im',
    cauchySphereMeanMinusB, log_ratio_swap hq hp]
  field_simp
  ring

private theorem planeToC_cons (a b : ℝ) : planeToC ![a, b] = (a : ℂ) + (b : ℂ) * I := rfl

private theorem planeToC_re_im (z : ℂ) : planeToC ![z.re, z.im] = z := by
  rw [planeToC_cons, re_add_im]

private theorem pos_of_ne_I {z : ℂ} (hz : z ≠ I) : 0 < z.re ^ 2 + (z.im - 1) ^ 2 :=
  pos_of_ne_axisPoint fun h => hz (Complex.ext (by simpa using congrFun h 0)
    (by simpa using congrFun h 1))

/-! ## The closed forms -/

/-- **[CPSS14, Example 2], p. 11**: `N⁺(q) = (ω/(πr)) (1/(1 + q²) − (1/r) Im(arctan q))`, read on
the slice `ℂ_η` (`η = ω = x/r`): for `z = x₀ + ir` with `r > 0` and `q = x₀ + rη` off the sphere
(`z ≠ i`), `1/(1 + q²)` is `ψ_η(1/(1 + z²))` (`sliceHom`) and `Im(arctan q)` is the real number
`Im(arctan z)`, the same for every branch of `arctan`. -/
theorem cauchySphereMeanPlus_slicePoint (η : unitSphere 3) {z : ℂ} (hz : 0 < z.im) (hzI : z ≠ I) :
    cauchySphereMeanPlus (slicePoint η z) = (π * z.im)⁻¹ •
      (sliceUnit η * (sliceHom η (1 / (1 + z ^ 2)) - ((arctan z).im / z.im) • 1)) := by
  have hq := pos_of_ne_I hzI
  have hz' : 0 < (![z.re, z.im] : Fin 2 → ℝ) 1 := hz
  rw [show slicePoint η z = (z.re, z.im • spherePoint η) from rfl,
    cauchySphereMeanPlus_smul_spherePoint hz hq, plusA_eq hz' hq, plusB_eq hz' hq,
    planeToC_re_im, sliceHom_apply, Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_sub, mul_add, mul_smul_comm, mul_one,
    sliceUnit_mul_self]
  module

/-- **[CPSS14, Example 2], p. 11**:
`N⁻(q) = (ω/(πr)) (arctan q + q/(1 + q²) − (1/r) Im(q arctan q))`, on the slice `ℂ_η`
(`η = ω = x/r`), for `z = x₀ + ir`, `r > 0`, `z ≠ i`, with the principal `Complex.arctan`. The
real part of `arctan z` cancels, so the formula holds also on the cut `x₀ = 0`, `r > 1`, where
the principal branch jumps. -/
theorem cauchySphereMeanMinus_slicePoint (η : unitSphere 3) {z : ℂ} (hz : 0 < z.im) (hzI : z ≠ I) :
    cauchySphereMeanMinus (slicePoint η z) = (π * z.im)⁻¹ •
      (sliceUnit η * (sliceHom η (arctan z + z / (1 + z ^ 2)) -
        ((z * arctan z).im / z.im) • 1)) := by
  have hq := pos_of_ne_I hzI
  have hz' : 0 < (![z.re, z.im] : Fin 2 → ℝ) 1 := hz
  rw [show slicePoint η z = (z.re, z.im • spherePoint η) from rfl,
    cauchySphereMeanMinus_smul_spherePoint hz hq, minusA_eq hz' hq, minusB_eq hz' hq,
    planeToC_re_im, sliceHom_apply, Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_sub, mul_add, mul_smul_comm, mul_one,
    sliceUnit_mul_self]
  module

/-! ## The integrals of `A`, `B` in `r`, `N = 1` -/

private theorem two_pi_mul_integral_eq {f F : ℝ → ℝ} {c r : ℝ} (hcr : c ≤ r)
    (hF : ∀ t ∈ Icc c r, HasDerivAt F (2 * π * f t) t) (hf : ContinuousOn f (Icc c r)) :
    2 * π * ∫ t in c..r, f t = F r - F c := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hcr])
    ((continuousOn_const.mul hf).intervalIntegrable_of_Icc hcr)

/-- `d/dt arctan(2x₀/(1 − x₀² − t²)) = 4x₀t/((1 + x₀² − t²)² + 4x₀²t²)`. -/
private theorem hasDerivAt_arctan_quot (x₀ : ℝ) {t : ℝ} (h : 1 - x₀ ^ 2 - t ^ 2 ≠ 0) :
    HasDerivAt (fun t => Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - t ^ 2)))
      (4 * x₀ * t / ((1 + x₀ ^ 2 - t ^ 2) ^ 2 + 4 * x₀ ^ 2 * t ^ 2)) t := by
  have hg : HasDerivAt (fun t => 1 - x₀ ^ 2 - t ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub (1 - x₀ ^ 2))
  have := ((hasDerivAt_const t (2 * x₀)).div hg h).arctan
  convert this using 1
  have hD : (1 - x₀ ^ 2 - t ^ 2) ^ 2 + (2 * x₀) ^ 2 ≠ 0 := by positivity
  have hD' : (1 + x₀ ^ 2 - t ^ 2) ^ 2 + 4 * x₀ ^ 2 * t ^ 2 ≠ 0 := by
    rw [show (1 + x₀ ^ 2 - t ^ 2) ^ 2 + 4 * x₀ ^ 2 * t ^ 2 =
      (1 - x₀ ^ 2 - t ^ 2) ^ 2 + (2 * x₀) ^ 2 by ring]
    exact hD
  simp only [Pi.div_apply]
  field_simp
  ring

/-- `d/dt ln((x₀² + (t + 1)²)/(x₀² + (t − 1)²)) = 4(1 + x₀² − t²)/((1 + x₀² − t²)² + 4x₀²t²)`. -/
private theorem hasDerivAt_logRatio (x₀ : ℝ) {t : ℝ} (hm : 0 < x₀ ^ 2 + (t - 1) ^ 2)
    (hp : 0 < x₀ ^ 2 + (t + 1) ^ 2) :
    HasDerivAt (fun t => Real.log ((x₀ ^ 2 + (t + 1) ^ 2) / (x₀ ^ 2 + (t - 1) ^ 2)))
      (4 * (1 + x₀ ^ 2 - t ^ 2) / ((1 + x₀ ^ 2 - t ^ 2) ^ 2 + 4 * x₀ ^ 2 * t ^ 2)) t := by
  have hP : HasDerivAt (fun t => x₀ ^ 2 + (t + 1) ^ 2) (2 * (t + 1)) t := by
    simpa using (((hasDerivAt_id t).add_const 1).pow 2).const_add (x₀ ^ 2)
  have hM : HasDerivAt (fun t => x₀ ^ 2 + (t - 1) ^ 2) (2 * (t - 1)) t := by
    simpa using (((hasDerivAt_id t).sub_const 1).pow 2).const_add (x₀ ^ 2)
  have := (hP.div hM hm.ne').log (div_pos hp hm).ne'
  convert this using 1
  simp only [Pi.div_apply]
  rw [axialDenom_eq]
  field_simp
  ring

private theorem axialDenom_ne {x₀ t : ℝ} (hm : 0 < x₀ ^ 2 + (t - 1) ^ 2)
    (hp : 0 < x₀ ^ 2 + (t + 1) ^ 2) : (1 + x₀ ^ 2 - t ^ 2) ^ 2 + 4 * x₀ ^ 2 * t ^ 2 ≠ 0 := by
  rw [axialDenom_eq]; positivity

private theorem continuousAt_axial {x₀ t : ℝ} (ht : t ≠ 0) (hm : 0 < x₀ ^ 2 + (t - 1) ^ 2)
    (hp : 0 < x₀ ^ 2 + (t + 1) ^ 2) :
    ContinuousAt (fun t : ℝ => cauchySphereMeanPlusA ![x₀, t]) t ∧
      ContinuousAt (fun t : ℝ => cauchySphereMeanPlusB ![x₀, t]) t ∧
      ContinuousAt (fun t : ℝ => cauchySphereMeanMinusA ![x₀, t]) t ∧
      ContinuousAt (fun t : ℝ => cauchySphereMeanMinusB ![x₀, t]) t := by
  have hD := axialDenom_ne hm hp
  have hπ := Real.pi_ne_zero
  have hm' := hm.ne'
  have hp' := hp.ne'
  have h1 : (x₀ ^ 2 + (t + 1) ^ 2) / (x₀ ^ 2 + (t - 1) ^ 2) ≠ 0 := div_ne_zero hp' hm'
  have h2 : (x₀ ^ 2 + (t - 1) ^ 2) / (x₀ ^ 2 + (t + 1) ^ 2) ≠ 0 := div_ne_zero hm' hp'
  have h3 : 2 * π * t ≠ 0 := by positivity
  have h4 : 2 * t ≠ 0 := by positivity
  simp only [cauchySphereMeanPlusA, cauchySphereMeanPlusB, cauchySphereMeanMinusA,
    cauchySphereMeanMinusB, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop (disch := assumption)

private theorem disc_facts {x₀ c r t : ℝ} (hc : 0 < c) (h : x₀ ^ 2 + r ^ 2 < 1)
    (ht : t ∈ Icc c r) :
    0 < t ∧ 1 - x₀ ^ 2 - t ^ 2 ≠ 0 ∧ 0 < x₀ ^ 2 + (t - 1) ^ 2 ∧ 0 < x₀ ^ 2 + (t + 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := ht
  have ht0 : 0 < t := hc.trans_le h1
  have htr : t ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ht0.le h2 2
  refine ⟨ht0, by nlinarith, ?_, by positivity⟩
  have : t < 1 := by nlinarith [sq_nonneg x₀]
  nlinarith [sq_nonneg x₀]

private theorem re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + b * I).re = a := by simp

private theorem im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + b * I).im = b := by simp

/-- **[CPSS14, Example 2], p. 11**, the first integral for `N⁺` (`N = 1`):
`2π I₁ = 2π ∫_c^r t A⁺(x₀, t) dt = arctan(2x₀/(1 − x₀² − t²))|_{t=c}^{t=r}
= 2 Re(arctan z) − arctan(2x₀/(1 − x₀² − c²))`, `z = x₀ + ir`, for `0 < c ≤ r` and
`x₀² + r² < 1`. The source leaves the last condition implicit; it is what keeps
`1 − x₀² − t²` from vanishing on `[c, r]` and puts `z` in the disc where the principal `arctan`
satisfies `2 Re(arctan z) = arctan(2x₀/(1 − |z|²))`. -/
theorem integral_mul_cauchySphereMeanPlusA {x₀ c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (h : x₀ ^ 2 + r ^ 2 < 1) :
    2 * π * ∫ t in c..r, t * cauchySphereMeanPlusA ![x₀, t] =
        Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - r ^ 2)) -
          Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2)) ∧
      2 * π * ∫ t in c..r, t * cauchySphereMeanPlusA ![x₀, t] =
        2 * (arctan ((x₀ : ℂ) + r * I)).re - Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2)) := by
  have key := two_pi_mul_integral_eq (f := fun t => t * cauchySphereMeanPlusA ![x₀, t])
    (F := fun t => Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - t ^ 2))) hcr (fun t ht => by
      obtain ⟨ht0, h1, hm, hp⟩ := disc_facts hc h ht
      have hD := axialDenom_ne hm hp
      convert hasDerivAt_arctan_quot x₀ h1 using 1
      simp only [cauchySphereMeanPlusA, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring)
    (fun t ht => by
      obtain ⟨ht0, -, hm, hp⟩ := disc_facts hc h ht
      exact (continuousAt_id.mul (continuousAt_axial ht0.ne' hm hp).1).continuousWithinAt)
  refine ⟨key, key.trans ?_⟩
  rw [two_mul_re_arctan (by rwa [re_ofReal_add_mul_I, im_ofReal_add_mul_I]),
    re_ofReal_add_mul_I, im_ofReal_add_mul_I]

/-- **[CPSS14, Example 2], p. 11**, the second integral for `N⁺` (`N = 1`):
`2π I₂ = 2πr ∫_c^r B⁺(x₀, t) dt = (r/(2t)) ln((x₀² + (t + 1)²)/(x₀² + (t − 1)²))|_{t=c}^{t=r}
= 2 Im(arctan z) − (r/(2c)) ln((x₀² + (c + 1)²)/(x₀² + (c − 1)²))`, `z = x₀ + ir`, for `0 < c ≤ r`
and `[c, r]` avoiding the singular point `(0, 1)` of `B⁺` (`x₀ ≠ 0`, or `r < 1`, or `1 < c`); no
branch condition is needed, as `Im(arctan z)` does not depend on the branch. -/
theorem integral_cauchySphereMeanPlusB {x₀ c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (hx : x₀ ≠ 0 ∨ r < 1 ∨ 1 < c) :
    2 * π * r * ∫ t in c..r, cauchySphereMeanPlusB ![x₀, t] =
        r / (2 * r) * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2)) -
          r / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) ∧
      2 * π * r * ∫ t in c..r, cauchySphereMeanPlusB ![x₀, t] =
        2 * (arctan ((x₀ : ℂ) + r * I)).im -
          r / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) := by
  have hfacts : ∀ t ∈ Icc c r, 0 < t ∧ 0 < x₀ ^ 2 + (t - 1) ^ 2 ∧ 0 < x₀ ^ 2 + (t + 1) ^ 2 := by
    intro t ⟨h1, h2⟩
    have ht0 : 0 < t := hc.trans_le h1
    refine ⟨ht0, ?_, by positivity⟩
    rcases hx with hx | hx | hx
    · have := pow_pos (abs_pos.2 hx) 2; rw [sq_abs] at this; positivity
    · have : t - 1 < 0 := by linarith
      nlinarith [sq_nonneg x₀]
    · have : 0 < t - 1 := by linarith
      nlinarith [sq_nonneg x₀]
  have key := two_pi_mul_integral_eq (f := fun t => cauchySphereMeanPlusB ![x₀, t])
    (F := fun t => Real.log ((x₀ ^ 2 + (t + 1) ^ 2) / (x₀ ^ 2 + (t - 1) ^ 2)) / (2 * t)) hcr
    (fun t ht => by
      obtain ⟨ht0, hm, hp⟩ := hfacts t ht
      have hD := axialDenom_ne hm hp
      have := (hasDerivAt_logRatio x₀ hm hp).div ((hasDerivAt_id' t).const_mul 2) (by positivity)
      refine this.congr_deriv ?_
      simp only [cauchySphereMeanPlusB, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring)
    (fun t ht => by
      obtain ⟨ht0, hm, hp⟩ := hfacts t ht
      exact (continuousAt_axial ht0.ne' hm hp).2.1.continuousWithinAt)
  have hr : 0 < r := hc.trans_le hcr
  have e : 2 * π * r * ∫ t in c..r, cauchySphereMeanPlusB ![x₀, t] =
      r / (2 * r) * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2)) -
        r / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) := by
    rw [mul_right_comm, key]; ring
  refine ⟨e, e.trans ?_⟩
  obtain ⟨-, hm, hp⟩ := hfacts r ⟨hcr, le_rfl⟩
  rw [im_arctan (by rwa [re_ofReal_add_mul_I, im_ofReal_add_mul_I])
    (by rwa [re_ofReal_add_mul_I, im_ofReal_add_mul_I]), re_ofReal_add_mul_I,
    im_ofReal_add_mul_I, logRatio]
  field_simp
  ring

/-- **[CPSS14, Example 2], p. 12**, the first integral for `N⁻` (`N = 1`):
`2π I₁ = 2π ∫_c^r t A⁻(x₀, t) dt = (x₀ arctan(2x₀/(1 − x₀² − t²))
− (t/2) ln((x₀² + (t + 1)²)/(x₀² + (t − 1)²)))|_{t=c}^{t=r} = 2 Re(z arctan z) − (…)|_{t=c}`,
`z = x₀ + ir`, for `0 < c ≤ r` and `x₀² + r² < 1` (left implicit in the source, as for `N⁺`). -/
theorem integral_mul_cauchySphereMeanMinusA {x₀ c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (h : x₀ ^ 2 + r ^ 2 < 1) :
    2 * π * ∫ t in c..r, t * cauchySphereMeanMinusA ![x₀, t] =
        (x₀ * Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - r ^ 2)) -
            r / 2 * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2))) -
          (x₀ * Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2)) -
            c / 2 * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2))) ∧
      2 * π * ∫ t in c..r, t * cauchySphereMeanMinusA ![x₀, t] =
        2 * (((x₀ : ℂ) + r * I) * arctan ((x₀ : ℂ) + r * I)).re -
          (x₀ * Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2)) -
            c / 2 * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2))) := by
  have key := two_pi_mul_integral_eq (f := fun t => t * cauchySphereMeanMinusA ![x₀, t])
    (F := fun t => x₀ * Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - t ^ 2)) -
      t / 2 * Real.log ((x₀ ^ 2 + (t + 1) ^ 2) / (x₀ ^ 2 + (t - 1) ^ 2))) hcr (fun t ht => by
      obtain ⟨ht0, h1, hm, hp⟩ := disc_facts hc h ht
      have hD := axialDenom_ne hm hp
      have := ((hasDerivAt_arctan_quot x₀ h1).const_mul x₀).sub
        (((hasDerivAt_id t).div_const 2).mul (hasDerivAt_logRatio x₀ hm hp))
      refine this.congr_deriv ?_
      simp only [cauchySphereMeanMinusA, Matrix.cons_val_zero, Matrix.cons_val_one, id,
        log_ratio_swap hm hp, logRatio]
      field_simp
      ring)
    (fun t ht => by
      obtain ⟨ht0, -, hm, hp⟩ := disc_facts hc h ht
      exact (continuousAt_id.mul (continuousAt_axial ht0.ne' hm hp).2.2.1).continuousWithinAt)
  refine ⟨key, key.trans ?_⟩
  obtain ⟨-, -, hm, hp⟩ := disc_facts hc h ⟨hcr, le_rfl⟩
  have hα := two_mul_re_arctan (z := (x₀ : ℂ) + r * I)
    (by rwa [re_ofReal_add_mul_I, im_ofReal_add_mul_I])
  have hβ := im_arctan (z := (x₀ : ℂ) + r * I) (by rwa [re_ofReal_add_mul_I, im_ofReal_add_mul_I])
    (by rwa [re_ofReal_add_mul_I, im_ofReal_add_mul_I])
  rw [re_ofReal_add_mul_I, im_ofReal_add_mul_I] at hα hβ
  rw [mul_re, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  unfold logRatio at hβ
  linear_combination (-x₀) * hα + (2 * r) * hβ

/-- **[CPSS14, Example 2], p. 12**, the second integral for `N⁻` (`N = 1`):
`2π I₂ = 2πr ∫_c^r B⁻(x₀, t) dt = r ((x₀/(2t)) ln((x₀² + (t + 1)²)/(x₀² + (t − 1)²))
+ arctan(2x₀/(1 − x₀² − t²)))|_{t=c}^{t=r} = 2 Im(z arctan z) − r (…)|_{t=c}`, `z = x₀ + ir`, for
`0 < c ≤ r` and `x₀² + r² < 1` (left implicit in the source). -/
theorem integral_cauchySphereMeanMinusB {x₀ c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (h : x₀ ^ 2 + r ^ 2 < 1) :
    2 * π * r * ∫ t in c..r, cauchySphereMeanMinusB ![x₀, t] =
        r * (x₀ / (2 * r) * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2)) +
            Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - r ^ 2))) -
          r * (x₀ / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) +
            Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2))) ∧
      2 * π * r * ∫ t in c..r, cauchySphereMeanMinusB ![x₀, t] =
        2 * (((x₀ : ℂ) + r * I) * arctan ((x₀ : ℂ) + r * I)).im -
          r * (x₀ / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) +
            Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2))) := by
  have key := two_pi_mul_integral_eq (f := fun t => cauchySphereMeanMinusB ![x₀, t])
    (F := fun t => x₀ / (2 * t) * Real.log ((x₀ ^ 2 + (t + 1) ^ 2) / (x₀ ^ 2 + (t - 1) ^ 2)) +
      Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - t ^ 2))) hcr (fun t ht => by
      obtain ⟨ht0, h1, hm, hp⟩ := disc_facts hc h ht
      have hD := axialDenom_ne hm hp
      have h2t : HasDerivAt (fun t : ℝ => x₀ / (2 * t)) (-(x₀ * 2) / (2 * t) ^ 2) t := by
        have := (hasDerivAt_const t x₀).div ((hasDerivAt_id' t).const_mul 2) (by positivity)
        refine this.congr_deriv ?_
        ring
      have := (h2t.mul (hasDerivAt_logRatio x₀ hm hp)).add (hasDerivAt_arctan_quot x₀ h1)
      refine this.congr_deriv ?_
      simp only [cauchySphereMeanMinusB, Matrix.cons_val_zero, Matrix.cons_val_one,
        log_ratio_swap hm hp, logRatio]
      field_simp
      ring)
    (fun t ht => by
      obtain ⟨ht0, -, hm, hp⟩ := disc_facts hc h ht
      exact (continuousAt_axial ht0.ne' hm hp).2.2.2.continuousWithinAt)
  have hr : 0 < r := hc.trans_le hcr
  have e : 2 * π * r * ∫ t in c..r, cauchySphereMeanMinusB ![x₀, t] =
      r * (x₀ / (2 * r) * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2)) +
          Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - r ^ 2))) -
        r * (x₀ / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) +
          Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2))) := by
    rw [mul_right_comm, key]; ring
  refine ⟨e, e.trans ?_⟩
  obtain ⟨-, -, hm, hp⟩ := disc_facts hc h ⟨hcr, le_rfl⟩
  have hα := two_mul_re_arctan (z := (x₀ : ℂ) + r * I)
    (by rwa [re_ofReal_add_mul_I, im_ofReal_add_mul_I])
  have hβ := im_arctan (z := (x₀ : ℂ) + r * I) (by rwa [re_ofReal_add_mul_I, im_ofReal_add_mul_I])
    (by rwa [re_ofReal_add_mul_I, im_ofReal_add_mul_I])
  rw [re_ofReal_add_mul_I, im_ofReal_add_mul_I] at hα hβ
  rw [mul_im, re_ofReal_add_mul_I, im_ofReal_add_mul_I,
    show r * (x₀ / (2 * r) * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2)) +
      Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - r ^ 2))) =
      x₀ / 2 * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2)) +
        r * Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - r ^ 2)) by field_simp]
  unfold logRatio at hβ
  linear_combination (-r) * hα + (-(2 * x₀)) * hβ

/-! ## The Fueter primitives -/

/-- The upper half plane minus the cut `{iy : y ≥ 1}`, where the principal `arctan` is
holomorphic. -/
private abbrev arctanUpper : Set ℂ := {z : ℂ | 0 < z.im ∧ (z.re ≠ 0 ∨ z.im < 1)}

private theorem isOpen_arctanUpper : IsOpen arctanUpper :=
  (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_ne_fun continuous_re continuous_const).union
      (isOpen_lt continuous_im continuous_const))

/-- `arctan' z = 1/(1 + z²)` off the cuts, in the upper half plane. -/
private theorem hasDerivAt_arctan_of_mem {z : ℂ} (hz : z ∈ arctanUpper) :
    HasDerivAt arctan (1 / (1 + z ^ 2)) z := by
  obtain ⟨him, hcut⟩ := hz
  have hb : 1 - z * I ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hN : 0 < normSq (1 - z * I) := normSq_pos.2 hb
  have hs : (1 + z * I) / (1 - z * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    have hre : ((1 + z * I) / (1 - z * I)).re =
        (1 - z.re ^ 2 - z.im ^ 2) / normSq (1 - z * I) := by
      simp only [div_re, sub_re, sub_im, add_re, add_im, mul_re, mul_im, one_re, one_im, I_re,
        I_im]
      rw [← add_div]; congr 1; ring
    have him' : ((1 + z * I) / (1 - z * I)).im = 2 * z.re / normSq (1 - z * I) := by
      simp only [div_im, sub_re, sub_im, add_re, add_im, mul_re, mul_im, one_re, one_im, I_re,
        I_im]
      rw [div_sub_div_same]; congr 1; ring
    rcases hcut with h | h
    · exact Or.inr (by rw [him']; exact div_ne_zero (by simpa using h) hN.ne')
    · by_cases h0 : z.re = 0
      · left; rw [hre, h0]; exact div_pos (by nlinarith) hN
      · exact Or.inr (by rw [him']; exact div_ne_zero (by simpa using h0) hN.ne')
  have ha : 1 + z * I ≠ 0 := by
    intro h; rw [h, zero_div] at hs; exact slitPlane_ne_zero hs rfl
  have hg : HasDerivAt (fun w => (1 + w * I) / (1 - w * I))
      ((I * (1 - z * I) - (1 + z * I) * (-I)) / (1 - z * I) ^ 2) z := by
    have h1 : HasDerivAt (fun w => 1 + w * I) I z := by
      simpa using ((hasDerivAt_id z).mul_const I).const_add 1
    have h2 : HasDerivAt (fun w => 1 - w * I) (-I) z := by
      simpa using ((hasDerivAt_id z).mul_const I).const_sub 1
    exact h1.div h2 hb
  have := (hg.clog hs).const_mul (-I / 2)
  refine HasDerivAt.congr_deriv (f := arctan) (by exact this) ?_
  have h2 : 1 + z ^ 2 = (1 + z * I) * (1 - z * I) := by
    ring_nf; rw [I_sq]; ring
  have hz2 : 1 + z ^ 2 ≠ 0 := by rw [h2]; exact mul_ne_zero ha hb
  rw [h2]
  field_simp
  ring_nf
  rw [I_sq]
  ring

private theorem differentiableOn_of_hasDerivAt {W W' : ℂ → ℂ}
    (hW : ∀ z ∈ arctanUpper, HasDerivAt W (W' z) z) : DifferentiableOn ℂ W arctanUpper :=
  fun z hz => (hW z hz).differentiableAt.differentiableWithinAt

private theorem coordDeriv_one_eq {f : (Fin 2 → ℝ) → ℝ} {s : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f s) {f' : ℝ} (h : HasDerivAt (fun y => f ![s 0, y]) f' (s 1)) :
    coordDeriv 1 f s = f' := by
  have hl : HasDerivAt (fun y : ℝ => (![s 0, y] : Fin 2 → ℝ)) (Pi.single 1 1) (s 1) := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using hasDerivAt_const (s 1) (s 0)
    · simpa using hasDerivAt_id' (s 1)
  have hs : (![s 0, s 1] : Fin 2 → ℝ) = s := by
    funext i; fin_cases i <;> rfl
  have hf' : HasFDerivAt f (fderiv ℝ f s) (![s 0, s 1]) := by rw [hs]; exact hf.hasFDerivAt
  rw [coordDeriv]
  exact (hf'.comp_hasDerivAt (s 1) hl).unique h

private theorem hasDerivAt_line {h : ℂ → ℂ} {a y : ℝ} {h' : ℂ}
    (hd : HasDerivAt h h' ((a : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => h ((a : ℂ) + (t : ℂ) * I)) (h' * I) y := by
  have hl : HasDerivAt (fun t : ℝ => (a : ℂ) + (t : ℂ) * I) I y := by
    simpa using ((hasDerivAt_id (y : ℝ)).ofReal_comp.mul_const I).const_add (a : ℂ)
  exact hd.comp y hl

/-- `2 r⁻¹ ∂ᵣ u = −2 r⁻¹ Im W'` and `2 ∂ᵣ(v/r) = 2 (Re W' r − Im W)/r²` for `u + iv = W`
holomorphic. -/
private theorem coordDeriv_holPlane {W W' : ℂ → ℂ}
    (hW : ∀ z ∈ arctanUpper, HasDerivAt W (W' z) z) {s : Fin 2 → ℝ}
    (hs : planeToC s ∈ arctanUpper) :
    invCoordDeriv 1 (holPlaneRe W) s = (s 1)⁻¹ * -(W' (planeToC s)).im ∧
      derivInvCoord 1 (holPlaneIm W) s =
        ((W' (planeToC s)).re * s 1 - (W (planeToC s)).im) / s 1 ^ 2 := by
  have hd := hW _ hs
  have hdiff := differentiableOn_of_hasDerivAt hW
  have hΞ' := isOpen_preimage_planeToC isOpen_arctanUpper
  have hs1 : s 1 ≠ 0 := by
    have := hs.1; rw [planeToC_im'] at this; exact this.ne'
  have hsc : planeToC s = (s 0 : ℂ) + (s 1 : ℂ) * I := rfl
  rw [hsc] at hd
  refine ⟨?_, ?_⟩
  · rw [invCoordDeriv]
    congr 1
    refine coordDeriv_one_eq (((contDiffOn_holPlaneRe isOpen_arctanUpper hdiff).differentiableOn
      (by simp)).differentiableAt (hΞ'.mem_nhds hs)) ?_
    have := reCLM.hasFDerivAt.comp_hasDerivAt (s 1) (hasDerivAt_line (a := s 0) (y := s 1) hd)
    simpa [holPlaneRe, planeToC_cons, Function.comp_def, hsc] using this
  · have hv : DifferentiableAt ℝ (holPlaneIm W) s :=
      ((contDiffOn_holPlaneIm isOpen_arctanUpper hdiff).differentiableOn (by simp)).differentiableAt
        (hΞ'.mem_nhds hs)
    have hdf : DifferentiableAt ℝ (fun t : Fin 2 → ℝ => holPlaneIm W t / t 1) s := by
      fun_prop (disch := exact hs1)
    rw [derivInvCoord]
    refine coordDeriv_one_eq hdf ?_
    have h1 := imCLM.hasFDerivAt.comp_hasDerivAt (s 1) (hasDerivAt_line (a := s 0) (y := s 1) hd)
    have h2 := h1.div (hasDerivAt_id' (s 1)) hs1
    simp only [Function.comp_def, imCLM_apply, mul_im, I_re, mul_zero, I_im, mul_one,
      add_zero] at h2
    have h3 : HasDerivAt (fun y : ℝ => (W ((s 0 : ℂ) + (y : ℂ) * I)).im / y)
        (((W' ((s 0 : ℂ) + (s 1 : ℂ) * I)).re * s 1 - (W ((s 0 : ℂ) + (s 1 : ℂ) * I)).im) /
          s 1 ^ 2) (s 1) := h2
    simpa [holPlaneIm, planeToC_cons, hsc] using h3

/-- **The Fueter map for `m = 3`, `k = 0`** on `W = u + iv` holomorphic on `Ξ`:
`Δ[(u + ωv)] = 2 r⁻¹ ∂ᵣu + ω 2 ∂ᵣ(v/r) = −2 r⁻¹ Im W' + ω 2 (Re W'/r − Im W/r²)`. -/
private theorem smoothCKLaplacian_radialAxialMul_eqOn {W W' : ℂ → ℂ}
    (hW : ∀ z ∈ arctanUpper, HasDerivAt W (W' z) z) :
    EqOn (smoothCKLaplacian (radialAxialMul 3 (holPlaneRe W) (holPlaneIm W) fun _ => 1))
      (radialAxialMul 3 (fun t => 2 * ((t 1)⁻¹ * -(W' (planeToC t)).im))
        (fun t => 2 * (((W' (planeToC t)).re * t 1 - (W (planeToC t)).im) / t 1 ^ 2))
        fun _ => 1)
      (radialAxialDomain 3 (planeToC ⁻¹' arctanUpper)) := by
  have e := smoothCKLaplacian_iterate_radialAxialMul_holomorphic_eqOn (m := 3) ⟨1, rfl⟩ (K := 0)
    isOpen_arctanUpper (fun z hz => hz.1) (differentiableOn_of_hasDerivAt hW)
    one_mem_homogeneousMonogenicSubmodule
  have hQ : cliffordPolynomialRealize 3 (1 : CliffordPolynomial 3) = fun _ => 1 :=
    funext cliffordPolynomialRealize_one_three
  rw [hQ] at e
  refine e.trans (radialAxialMul_congr (fun t ht => ?_) (fun t ht => ?_) _)
  · simp only [show 0 + (3 - 1) / 2 = 1 from rfl, Function.iterate_one,
      (coordDeriv_holPlane hW ht).1]
    norm_num [Nat.doubleFactorial]
  · simp only [show 0 + (3 - 1) / 2 = 1 from rfl, Function.iterate_one,
      (coordDeriv_holPlane hW ht).2]
    norm_num [Nat.doubleFactorial]

private theorem mem_of_mem_arctanUpper {t : Fin 2 → ℝ} (ht : planeToC t ∈ arctanUpper) :
    0 < t 1 ∧ 0 < t 0 ^ 2 + (t 1 - 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := ht
  rw [planeToC_im'] at h1
  rw [planeToC_re', planeToC_im'] at h2
  refine ⟨h1, ?_⟩
  rcases h2 with h2 | h2
  · have := pow_pos (abs_pos.2 h2) 2; rw [sq_abs] at this; positivity
  · have : t 1 - 1 < 0 := by linarith
    nlinarith [sq_nonneg (t 0)]

private theorem radialAxialDomain_subset :
    radialAxialDomain 3 (planeToC ⁻¹' arctanUpper) ⊆
      radialAxialDomain 3 {t | 0 < t 1 ∧ t ≠ ![0, 1]} := fun p hp => by
  obtain ⟨h1, h2⟩ := mem_of_mem_arctanUpper hp
  refine ⟨h1, fun h => ?_⟩
  rw [h] at h2
  norm_num at h2

/-- **[CPSS14, Example 2], p. 11**: `W⁺(z) = arctan z/(2π)` is a Fueter primitive of `N⁺`:
with `W⁺ = u + iv`, `Δ[u(x₀, r) + ω v(x₀, r)] = N⁺` (`m = 3`, `k = 0`, the Fueter map is `Δ¹`)
on `{q : x₀ + ir ∈ Ξ}`, `Ξ` the upper half plane minus the cut `{x₀ = 0, r ≥ 1}` of the
principal `arctan`. -/
theorem smoothCKLaplacian_radialAxialMul_arctan :
    EqOn (smoothCKLaplacian (radialAxialMul 3 (holPlaneRe fun z => arctan z / (2 * π))
        (holPlaneIm fun z => arctan z / (2 * π)) fun _ => 1)) cauchySphereMeanPlus
      (radialAxialDomain 3 (planeToC ⁻¹' {z : ℂ | 0 < z.im ∧ (z.re ≠ 0 ∨ z.im < 1)})) := by
  have hW : ∀ z ∈ arctanUpper, HasDerivAt (fun z => arctan z / (2 * π))
      (1 / (1 + z ^ 2) / (2 * π)) z := fun z hz =>
    (hasDerivAt_arctan_of_mem hz).div_const _
  intro p hp
  rw [smoothCKLaplacian_radialAxialMul_eqOn hW hp, cauchySphereMeanPlus_eq_radialAxialMul
    (radialAxialDomain_subset hp)]
  refine radialAxialMul_congr (fun t ht => ?_) (fun t ht => ?_) _ hp
  · obtain ⟨h1, hq⟩ := mem_of_mem_arctanUpper ht
    rw [plusA_eq h1 hq, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      div_ofReal_im]
    field_simp
  · obtain ⟨h1, hq⟩ := mem_of_mem_arctanUpper ht
    rw [plusB_eq h1 hq, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      div_ofReal_im, div_ofReal_re]
    field_simp

/-- **[CPSS14, Example 2], p. 12**: `W⁻(z) = z arctan z/(2π)` is a Fueter primitive of `N⁻`:
`Δ[u(x₀, r) + ω v(x₀, r)] = N⁻` for `W⁻ = u + iv`, on `{q : x₀ + ir ∈ Ξ}`, `Ξ` the upper half
plane minus the cut `{x₀ = 0, r ≥ 1}`. -/
theorem smoothCKLaplacian_radialAxialMul_mul_arctan :
    EqOn (smoothCKLaplacian (radialAxialMul 3 (holPlaneRe fun z => z * arctan z / (2 * π))
        (holPlaneIm fun z => z * arctan z / (2 * π)) fun _ => 1)) cauchySphereMeanMinus
      (radialAxialDomain 3 (planeToC ⁻¹' {z : ℂ | 0 < z.im ∧ (z.re ≠ 0 ∨ z.im < 1)})) := by
  have hW : ∀ z ∈ arctanUpper, HasDerivAt (fun z => z * arctan z / (2 * π))
      ((arctan z + z / (1 + z ^ 2)) / (2 * π)) z := fun z hz => by
    have := ((hasDerivAt_id z).mul (hasDerivAt_arctan_of_mem hz)).div_const (2 * (π : ℂ))
    refine this.congr_deriv ?_
    simp only [id, one_mul, mul_one_div]
  intro p hp
  rw [smoothCKLaplacian_radialAxialMul_eqOn hW hp, cauchySphereMeanMinus_eq_radialAxialMul
    (radialAxialDomain_subset hp)]
  refine radialAxialMul_congr (fun t ht => ?_) (fun t ht => ?_) _ hp
  · obtain ⟨h1, hq⟩ := mem_of_mem_arctanUpper ht
    rw [minusA_eq h1 hq, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      div_ofReal_im]
    field_simp
  · obtain ⟨h1, hq⟩ := mem_of_mem_arctanUpper ht
    rw [minusB_eq h1 hq, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      div_ofReal_im, div_ofReal_re]
    field_simp

end CliffordAnalysis

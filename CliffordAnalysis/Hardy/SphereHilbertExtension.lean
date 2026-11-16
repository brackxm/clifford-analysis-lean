/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereHilbertTransform
public import CliffordAnalysis.Hardy.SphereFluxPairing
public import CliffordAnalysis.Harmonic.MonogenicMeanValue
public import CliffordAnalysis.Spherical.CauchyKernelSingularity

/-!
# Harmonic extensions, the Poisson integrals and the Cauchy integral of the sphere

[BDeS09, §§4–5, 7]: the Cauchy integral `C[f](x) = (1/a_m) ∫ (1 + xζ)/|x − ζ|ᵐ f(ζ) dS(ζ)`
(`cauchyTransform`), the Poisson integral `P[F](x) = ∫ (1 − |x|²)/|x − ζ|ᵐ F(ζ) dS(ζ)`
(`ballPoissonIntegral`) and the Cauchy integral of [BVA89] (`ballCauchyIntegral`) are compared:
`ballCauchyIntegral f = a_m C[f]` (`ballCauchyIntegral_sphereL2Clifford`), so `C` is additive off the
sphere, and for `x` off the sphere

`a_m (C[f](x) + ε x C[ζf](x)) = ∫ ((xζ + 1) + ε(|x|² + xζ)) f(ζ)/|x − ζ|ᵐ dS(ζ)`

(`smul_cauchyTransform_add_ι_mul`), from `(x − ζ)ζ = 1 + xζ` and `x(x − ζ)ζζ = |x|² + xζ`.

## Main results

* `harmonicExtension_interior`, `harmonicExtension_exterior` — **the harmonic extensions**
  `f⁺ = C[P[f]] − x C[P[ζf]] = ⟨P, f⟩` and `H[f]⁺ = C[P[f]] + x C[P[ζf]] = ⟨Q̄, f⟩` in `B⁺`,
  `f⁻ = x C[P^⊥[ζf]] − C[P^⊥[f]] = ⟨−P, f⟩` and `H[f]⁻ = x C[P^⊥[ζf]] + C[P^⊥[f]] = ⟨Q̄, f⟩` in `B⁻`,
  `m ≥ 3` [BDeS09, §5, pp. 11–13].
* `sphereContinuousL2_cauchyKernel_mem_hardyOuterL2` — **for `x ∈ B⁻` the Cauchy kernel `C(·, x)`
  lies in `H₂⁻`**, being orthogonal to `H₂⁺` because `C[g](x) = 0` for `g ∈ H₂⁺`, `m ≥ 3`
  [BDeS09, §4 (ii), p. 9].
* `sphereIntegral_sub_div_norm_pow` — **`(1/a_m) ∫ (x − ζ)/|x − ζ|ᵐ dS(ζ) = x/|x|ᵐ`** for
  `|x| > 1`, by the mean value property of the Cauchy kernel `E(· − x)`, harmonic on the closed
  ball, `m ≥ 2` [BDeS09, §4 (iii), p. 9].
* `ballPoisson_add_sphereInteriorHilbert_monogenic`, `kelvin_ballPoisson_add_sphereExteriorHilbert_monogenic`
  — **[BDeS09, Propositions 7.2 (ii), 7.4 (ii)]**: the Poisson integrals of `f` and `H⁺[f]` add up to
  a monogenic function in `B⁺`, and their Kelvin inversions for `H⁻` to one in `B⁻` vanishing at
  infinity, `m ≥ 3`: `f + H^±[f] ∈ H₂^±` (`add_sphereInteriorHilbert_mem`), and on `H₂⁺` the Poisson
  integral is `a_m C` ([BVA89, Theorem 3.5]), on `H₂⁻` its Kelvin inversion is `−a_m C`
  (`ballPoissonIntegral_eq_sub`, `C[h] = 0` in `B⁺`).

The paper's own statements: `Literature/BrackxDeSchepper2009HilbertTransformSphere.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Representatives -/

theorem sphereL2Clifford_add (f g : CliffordSphereL2 n) :
    sphereL2Clifford (f + g) =ᵐ[sphereMeasure n]
      fun η => sphereL2Clifford f η + sphereL2Clifford g η := by
  filter_upwards [Lp.coeFn_add f g] with η h
  simp only [sphereL2Clifford, h, Pi.add_apply, map_add]

theorem sphereL2Clifford_smul (c : ℝ) (f : CliffordSphereL2 n) :
    sphereL2Clifford (c • f) =ᵐ[sphereMeasure n] fun η => c • sphereL2Clifford f η := by
  filter_upwards [Lp.coeFn_smul c f] with η h
  simp only [sphereL2Clifford, h, Pi.smul_apply, map_smul]

/-- The class `ζ f` is represented by `ζ ↦ ζ f(ζ)`. -/
theorem sphereL2Clifford_spherePositionL2 (f : CliffordSphereL2 n) :
    sphereL2Clifford (spherePositionL2 n f) =ᵐ[sphereMeasure n]
      fun η => ιₙ (𝔢 η) * sphereL2Clifford f η := by
  filter_upwards [spherePositionL2_ae_eq f] with η h
  obtain ⟨a, ha⟩ := (cliffordEuclideanCoord n).surjective (f η)
  simp only [sphereL2Clifford, h, ← ha, cliffordMulLeftIsometry_cliffordEuclideanCoord,
    LinearEquiv.symm_apply_apply, coe_spherePointUnitary]

theorem integrable_coord_sphereL2Clifford (f : CliffordSphereL2 n) :
    Integrable (fun u => 𝔈 (sphereL2Clifford f u)) (sphereMeasure n) :=
  integrable_sphereCoordinates_sphereL2Clifford f

/-! ## The two Cauchy integrals -/

/-- `‖x − ζ‖` in the two models of `ℝⁿ`. -/
theorem norm_symm_sub_eq (z : EuclideanPoint n) (η : unitSphere n) :
    ‖(𝔢).symm z - (η : 𝔼)‖ = euclideanNorm (𝔢 η - z) := by
  rw [← norm_euclideanSpaceEquiv_symm, map_sub, ContinuousLinearEquiv.symm_apply_apply,
    norm_sub_rev]

/-- **`ballCauchyIntegral f = a_m C[f]`**, `a_m = σ(S^{n−1})`. -/
theorem ballCauchyIntegral_sphereL2Clifford (hn : 1 ≤ n) (f : CliffordSphereL2 n)
    (z : EuclideanPoint n) :
    ballCauchyIntegral (sphereL2Clifford f) z =
      (sphereMeasure n).real Set.univ • 𝔈 (cauchyTransform n f z) := by
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  rw [cauchyTransform, euclideanCliffordCoordinateEquiv_sphereIntegral, ← integral_smul,
    ballCauchyIntegral]
  refine integral_congr_ae (.of_forall fun η => ?_)
  simp only [sphereCoordinates_apply]
  rw [ι_sub_mul_ι_of_normSq_eq_one (euclideanNormSq_euclideanSpaceEquiv η), norm_symm_sub_eq,
    smul_mul_assoc, map_smul, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]

/-- `C[c f] = c C[f]`. -/
theorem cauchyTransform_smul_class (c : ℝ) (f : CliffordSphereL2 n) (z : EuclideanPoint n) :
    cauchyTransform n (c • f) z = c • cauchyTransform n f z := by
  rw [cauchyTransform, cauchyTransform, ← sphereIntegral_smul]
  refine sphereIntegral_congr_ae ?_
  filter_upwards [sphereL2Clifford_smul c f] with η h
  rw [h, mul_smul_comm]

/-- `C[−f] = −C[f]`. -/
theorem cauchyTransform_neg (f : CliffordSphereL2 n) (z : EuclideanPoint n) :
    cauchyTransform n (-f) z = -cauchyTransform n f z := by
  rw [← neg_one_smul ℝ f, cauchyTransform_smul_class, neg_one_smul]

/-- A point of the open ball is off the sphere. -/
theorem euclideanNormSq_ne_one_of_lt {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    euclideanNormSq x ≠ 1 := by
  rw [← sq_euclideanNorm]; nlinarith [euclideanNorm_nonneg x]

/-- **`C` is additive off the sphere.** -/
theorem cauchyTransform_add (hn : 1 ≤ n) (f g : CliffordSphereL2 n) {z : EuclideanPoint n}
    (hz : euclideanNormSq z ≠ 1) :
    cauchyTransform n (f + g) z = cauchyTransform n f z + cauchyTransform n g z := by
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  apply (𝔈).injective
  apply smul_right_injective _ hσ
  beta_reduce
  simp only [map_add, smul_add]
  rw [← ballCauchyIntegral_sphereL2Clifford hn, ← ballCauchyIntegral_sphereL2Clifford hn,
    ← ballCauchyIntegral_sphereL2Clifford hn, ballCauchyIntegral, ballCauchyIntegral,
    ballCauchyIntegral, ← integral_add
      (integrable_ballCauchyIntegrand (integrable_coord_sphereL2Clifford f) hz)
      (integrable_ballCauchyIntegrand (integrable_coord_sphereL2Clifford g) hz)]
  refine integral_congr_ae ?_
  filter_upwards [sphereL2Clifford_add f g] with η h
  rw [h, mul_add, map_add, smul_add]

/-- Outside the ball `C[P^⊥ f] = C[f]`, `n ≥ 3`. -/
theorem cauchyTransform_hardyOuterProjection (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    {z : EuclideanPoint n} (hz : 1 < euclideanNorm z) :
    cauchyTransform n (hardyOuterProjection n f) z = cauchyTransform n f z := by
  have hz' : euclideanNormSq z ≠ 1 := by
    rw [← sq_euclideanNorm]; nlinarith
  conv_rhs => rw [← hardyProjection_add_hardyOuterProjection f]
  rw [cauchyTransform_add (by omega) _ _ hz',
    cauchyTransform_eq_zero_of_mem_hardyL2 hn
      (show hardyProjection n f ∈ hardyL2 n from Submodule.starProjection_apply_mem _ _) hz,
    zero_add]

/-- The two Clifford identities behind §5: `(x − ζ)ζ = xζ + 1`, `x(x − ζ)ζζ = |x|² + xζ`. -/
theorem kernel_combination {ζ : EuclideanPoint n} (hζ : euclideanNormSq ζ = 1)
    (x : EuclideanPoint n) (ε : ℝ) (a : EuclideanCliffordAlgebra n) :
    ιₙ (x - ζ) * ιₙ ζ * a + ε • (ιₙ x * (ιₙ (x - ζ) * ιₙ ζ * (ιₙ ζ * a))) =
      (ιₙ x * ιₙ ζ + 1 + ε • (euclideanNormSq x • 1 + ιₙ x * ιₙ ζ)) * a := by
  have hu := ι_mul_ι_self_of_euclideanNormSq_eq_one hζ
  have hx := ι_mul_ι_self_eq_neg_normSq x
  have e1 : ιₙ (x - ζ) * ιₙ ζ = ιₙ x * ιₙ ζ + 1 := by
    rw [map_sub, sub_mul, hu, sub_neg_eq_add]
  have e2 : ιₙ x * (ιₙ (x - ζ) * ιₙ ζ * (ιₙ ζ * a)) =
      (euclideanNormSq x • 1 + ιₙ x * ιₙ ζ) * a := by
    rw [show ιₙ (x - ζ) * ιₙ ζ * (ιₙ ζ * a) = ιₙ (x - ζ) * (ιₙ ζ * ιₙ ζ) * a by
      simp only [mul_assoc], hu, mul_neg_one, map_sub, neg_sub]
    simp only [sub_mul, mul_sub, ← mul_assoc, hx, add_mul, smul_mul_assoc, one_mul, neg_smul,
      neg_mul, sub_neg_eq_add]
    abel
  rw [e2, e1, add_mul (ιₙ x * ιₙ ζ + 1), smul_mul_assoc]

/-- **`a_m (C[f](x) + ε x C[ζf](x)) = ∫ ((xζ + 1) + ε(|x|² + xζ)) f(ζ)/|x − ζ|ᵐ`**, `x` off the
sphere. -/
theorem smul_cauchyTransform_add_ι_mul (hn : 1 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNormSq x ≠ 1) (ε : ℝ) :
    (sphereMeasure n).real Set.univ •
        𝔈 (cauchyTransform n f x + ε • (ιₙ x * cauchyTransform n (spherePositionL2 n f) x)) =
      ∫ u, (euclideanNorm (𝔢 u - x) ^ n)⁻¹ •
        𝔈 ((ιₙ x * ιₙ (𝔢 u) + 1 + ε • (euclideanNormSq x • 1 + ιₙ x * ιₙ (𝔢 u))) *
          sphereL2Clifford f u) ∂sphereMeasure n := by
  set σ := (sphereMeasure n).real Set.univ
  set L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ LinearMap.mulLeft ℝ (ιₙ x) ∘ₗ
      (𝔈).symm.toLinearMap) with hL
  have hLa : ∀ a, L (𝔈 a) = 𝔈 (ιₙ x * a) := fun a => by simp [hL]
  have h1 := integrable_ballCauchyIntegrand (integrable_coord_sphereL2Clifford f) hx
  have h2 := integrable_ballCauchyIntegrand
    (integrable_coord_sphereL2Clifford (spherePositionL2 n f)) hx
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  have hC : σ • 𝔈 (ιₙ x * cauchyTransform n (spherePositionL2 n f) x) =
      L (ballCauchyIntegral (sphereL2Clifford (spherePositionL2 n f)) x) := by
    rw [ballCauchyIntegral_sphereL2Clifford hn, map_smul, hLa]
  have h3 : Integrable (fun u : unitSphere n => ε • L ((euclideanNorm (𝔢 u - x) ^ n)⁻¹ •
      𝔈 (ιₙ (x - 𝔢 u) * ιₙ (𝔢 u) * sphereL2Clifford (spherePositionL2 n f) u)))
      (sphereMeasure n) := (L.integrable_comp h2).smul ε
  rw [map_add, map_smul, smul_add, smul_comm σ ε, hC, ← ballCauchyIntegral_sphereL2Clifford hn,
    ballCauchyIntegral, ballCauchyIntegral, ← L.integral_comp_comm h2, ← integral_smul,
    ← integral_add h1 h3]
  refine integral_congr_ae ?_
  filter_upwards [sphereL2Clifford_spherePositionL2 f] with u hu
  rw [hu, map_smul, hLa, smul_comm ε, ← smul_add]
  congr 1
  rw [← kernel_combination (euclideanNormSq_euclideanSpaceEquiv u), map_add, map_smul]

/-- `a_m ∫ K(ζ) f(ζ) dσ/(a_m |x − ζ|ᵐ) = ∫ K(ζ) f(ζ)/|x − ζ|ᵐ`, for a kernel `K`. -/
theorem smul_sphereIntegral_kernel (hn : 1 ≤ n) (f : CliffordSphereL2 n) (x : EuclideanPoint n)
    (K : unitSphere n → EuclideanCliffordAlgebra n) :
    (sphereMeasure n).real Set.univ • 𝔈 (sphereIntegral fun u =>
        ((sphereMeasure n).real Set.univ * euclideanNorm (𝔢 u - x) ^ n)⁻¹ • K u *
          sphereL2Clifford f u) =
      ∫ u, (euclideanNorm (𝔢 u - x) ^ n)⁻¹ • 𝔈 (K u * sphereL2Clifford f u) ∂sphereMeasure n := by
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, ← integral_smul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [sphereCoordinates_apply]
  rw [smul_mul_assoc, map_smul, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]

/-! ## §5: the harmonic extensions -/

/-- **[BDeS09, §5], pp. 11–12**: in `B⁺`, `f⁺ = C[P[f]] − x C[P[ζf]] = ⟨P(x, ζ), f⟩` and
`H[f]⁺ = C[P[f]] + x C[P[ζf]] = ⟨Q̄(x, ζ), f⟩`, `n ≥ 3`. -/
theorem harmonicExtension_interior (hn : 3 ≤ n) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    cauchyTransform n (hardyProjection n f) x -
        ιₙ x * cauchyTransform n (hardyProjection n (spherePositionL2 n f)) x =
      (sphereIntegral fun ζ : unitSphere n =>
        algebraMap ℝ (EuclideanCliffordAlgebra n)
          ((1 - euclideanNormSq x) / ((sphereMeasure n).real Set.univ *
            euclideanNorm (𝔢 ζ - x) ^ n)) * sphereL2Clifford f ζ) ∧
    cauchyTransform n (hardyProjection n f) x +
        ιₙ x * cauchyTransform n (hardyProjection n (spherePositionL2 n f)) x =
      (sphereIntegral fun ζ : unitSphere n =>
        ((sphereMeasure n).real Set.univ * euclideanNorm (𝔢 ζ - x) ^ n)⁻¹ •
          (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ (𝔢 ζ))) * sphereL2Clifford f ζ) := by
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  have hx1 := euclideanNormSq_ne_one_of_lt hx
  have hP := fun g => cauchyTransform_sphereCauchyPlus hn g hx
  simp only [sphereCauchyPlus_eq_hardyProjection] at hP
  rw [hP, hP]
  have key := smul_cauchyTransform_add_ι_mul (by omega) f hx1
  constructor
  · apply (𝔈).injective
    apply smul_right_injective _ hσ
    beta_reduce
    have h := key (-1)
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
    rw [h]
    simp_rw [Algebra.algebraMap_eq_smul_one, div_eq_mul_inv, mul_comm (1 - euclideanNormSq x),
      ← smul_smul]
    rw [smul_sphereIntegral_kernel (by omega)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    beta_reduce
    congr 3
    module
  · apply (𝔈).injective
    apply smul_right_injective _ hσ
    beta_reduce
    have h := key 1
    simp only [one_smul] at h
    rw [h, smul_sphereIntegral_kernel (by omega)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    rw [ι_mul_ι_self_eq_neg_normSq]
    beta_reduce
    congr 3
    module

/-- **[BDeS09, §5], p. 13**: in `B⁻`, `f⁻ = x C[P^⊥[ζf]] − C[P^⊥[f]] = ⟨−P(x, ζ), f⟩` and
`H[f]⁻ = x C[P^⊥[ζf]] + C[P^⊥[f]] = ⟨Q̄(x, ζ), f⟩`, `n ≥ 3`. -/
theorem harmonicExtension_exterior (hn : 3 ≤ n) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : 1 < euclideanNorm x) :
    ιₙ x * cauchyTransform n (hardyOuterProjection n (spherePositionL2 n f)) x -
        cauchyTransform n (hardyOuterProjection n f) x =
      -(sphereIntegral fun ζ : unitSphere n =>
        algebraMap ℝ (EuclideanCliffordAlgebra n)
          ((1 - euclideanNormSq x) / ((sphereMeasure n).real Set.univ *
            euclideanNorm (𝔢 ζ - x) ^ n)) * sphereL2Clifford f ζ) ∧
    ιₙ x * cauchyTransform n (hardyOuterProjection n (spherePositionL2 n f)) x +
        cauchyTransform n (hardyOuterProjection n f) x =
      (sphereIntegral fun ζ : unitSphere n =>
        ((sphereMeasure n).real Set.univ * euclideanNorm (𝔢 ζ - x) ^ n)⁻¹ •
          (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ (𝔢 ζ))) * sphereL2Clifford f ζ) := by
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  have hx1 : euclideanNormSq x ≠ 1 := by
    rw [← sq_euclideanNorm]; nlinarith
  rw [cauchyTransform_hardyOuterProjection hn _ hx, cauchyTransform_hardyOuterProjection hn _ hx]
  have key := smul_cauchyTransform_add_ι_mul (by omega) f hx1
  constructor
  · apply (𝔈).injective
    apply smul_right_injective _ hσ
    beta_reduce
    have h := key (-1)
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
    rw [show ιₙ x * cauchyTransform n (spherePositionL2 n f) x - cauchyTransform n f x =
      -(cauchyTransform n f x - ιₙ x * cauchyTransform n (spherePositionL2 n f) x) by abel,
      map_neg, map_neg, smul_neg, smul_neg, h, neg_inj]
    simp_rw [Algebra.algebraMap_eq_smul_one, div_eq_mul_inv, mul_comm (1 - euclideanNormSq x),
      ← smul_smul]
    rw [smul_sphereIntegral_kernel (by omega)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    beta_reduce
    congr 3
    module
  · apply (𝔈).injective
    apply smul_right_injective _ hσ
    beta_reduce
    have h := key 1
    simp only [one_smul] at h
    rw [add_comm, h, smul_sphereIntegral_kernel (by omega)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    rw [ι_mul_ι_self_eq_neg_normSq]
    beta_reduce
    congr 3
    module

/-! ## §4 (ii)–(iii) -/

/-- **[BDeS09, §4 (ii)], p. 9**: for `x = rω ∈ B⁻` the Cauchy kernel `C(ζ, x)` lies in
`H₂⁺^⊥ = H₂⁻`: its pairing with `g ∈ H₂⁺` is `C[g](x) = 0`, `n ≥ 3`. -/
theorem sphereContinuousL2_cauchyKernel_mem_hardyOuterL2 (hn : 3 ≤ n) (ω : unitSphere n)
    {r : ℝ} (hr : 1 < |r|) (S : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hS : ∀ η, S η = 𝔈 (cliffordConj
      ((((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (ιₙ (𝔢 ω) * ιₙ (𝔢 η))))))) :
    sphereContinuousL2 n S ∈ hardyOuterL2 n := by
  rw [← orthogonal_hardyL2]
  refine (Submodule.mem_orthogonal' _ _).2 fun g hg => ?_
  have hrep : sphereL2Clifford (sphereContinuousL2 n S) =ᵐ[sphereMeasure n] fun η =>
      cliffordConj ((((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (ιₙ (𝔢 ω) * ιₙ (𝔢 η))))) := by
    filter_upwards [sphereContinuousL2_ae_eq S] with η h
    simp [sphereL2Clifford, h, hS, cliffordEuclideanCoord]
  have hnorm : 1 < euclideanNorm (𝔢 (r • (ω : 𝔼))) := by
    rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, Real.norm_eq_abs]
    have hω : ‖(ω : 𝔼)‖ = 1 := by simp
    rw [hω, mul_one]; exact hr
  rw [← cliffordScalarCoord_cliffordSphereInnerL2, cliffordSphereInnerL2_eq_sphereInner,
    sphereInner, sphereIntegral_congr_ae (G := fun η : unitSphere n =>
      (((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (ιₙ (𝔢 ω) * ιₙ (𝔢 η)))) * sphereL2Clifford g η), ← cauchyTransform_smul,
    cauchyTransform_eq_zero_of_mem_hardyL2 hn hg hnorm, map_zero]
  filter_upwards [hrep] with η h
  rw [h, cliffordConj_cliffordConj]

/-- `E(y) = y/|y|ⁿ`. -/
theorem cauchyKernel_eq_inv_norm_pow_smul (y : EuclideanPoint n) :
    cauchyKernel n y = (euclideanNorm y ^ n)⁻¹ • ιₙ y := by
  have h0 := euclideanNormSq_nonneg y
  rw [cauchyKernel_eq_smul_ι, euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul h0, ← Real.rpow_neg h0]
  congr 2
  ring

/-- **[BDeS09, §4 (iii)], p. 9**: `(1/a_m) ∫ (x − ζ)/|x − ζ|ᵐ dS(ζ) = x/|x|ᵐ` for `x ∈ B⁻`, by the
mean value property of `E(· − x)`, harmonic off `x`, `n ≥ 2`. -/
theorem sphereIntegral_sub_div_norm_pow (hn : 2 ≤ n) {x : EuclideanPoint n}
    (hx : 1 < euclideanNorm x) :
    (sphereIntegral fun ζ : unitSphere n =>
      ((sphereMeasure n).real Set.univ * euclideanNorm (x - 𝔢 ζ) ^ n)⁻¹ • ιₙ (x - 𝔢 ζ)) =
      (euclideanNorm x ^ n)⁻¹ • ιₙ x := by
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  have hmon : SmoothMonogenicOnNhd (fun y => cauchyKernel n (y - x)) {y | y ≠ x} :=
    fun _ hy => smoothMonogenicAt_cauchyKernel_sub hy
  have hmv := sphereIntegral_add_smul_of_harmonicOnNhd hn (hmon.harmonicOnNhd isOpen_ne)
    (c := 0) one_pos fun y hy h => by
      rw [sub_zero, h] at hy; linarith
  simp only [zero_add, one_smul, zero_sub] at hmv
  have hpt : ∀ ζ : unitSphere n,
      ((sphereMeasure n).real Set.univ * euclideanNorm (x - 𝔢 ζ) ^ n)⁻¹ • ιₙ (x - 𝔢 ζ) =
        (-((sphereMeasure n).real Set.univ)⁻¹) • cauchyKernel n (𝔢 ζ - x) := fun ζ => by
    rw [cauchyKernel_eq_inv_norm_pow_smul, euclideanNorm_sub_comm (𝔢 ζ) x, ← neg_sub x, map_neg,
      smul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_inv]
  rw [show (fun ζ : unitSphere n =>
      ((sphereMeasure n).real Set.univ * euclideanNorm (x - 𝔢 ζ) ^ n)⁻¹ • ιₙ (x - 𝔢 ζ)) =
      fun ζ : unitSphere n => (-((sphereMeasure n).real Set.univ)⁻¹) • cauchyKernel n (𝔢 ζ - x) from funext hpt,
    sphereIntegral_smul, hmv, smul_smul, neg_mul, inv_mul_cancel₀ hσ, neg_one_smul,
    cauchyKernel_eq_inv_norm_pow_smul, map_neg, smul_neg, neg_neg,
    show euclideanNorm (-x) = euclideanNorm x by
      rw [← zero_sub, euclideanNorm_sub_comm, sub_zero]]

/-! ## Propositions 7.2 (ii) and 7.4 (ii) -/

theorem euclideanNorm_sub_sphere_ne_zero {x : EuclideanPoint n} (hx : euclideanNormSq x ≠ 1)
    (u : unitSphere n) : euclideanNorm (x - 𝔢 u) ≠ 0 := fun h => by
  rw [← norm_euclideanSpaceEquiv_symm, norm_eq_zero, map_sub, sub_eq_zero] at h
  have h' : x = 𝔢 u := by
    have := congrArg 𝔢 h
    simpa using this
  exact hx (h' ▸ euclideanNormSq_euclideanSpaceEquiv u)

theorem integrable_ballPoissonIntegrand {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (fun u => 𝔈 (F u)) (sphereMeasure n)) {x : EuclideanPoint n}
    (hx : euclideanNormSq x ≠ 1) :
    Integrable (fun u : unitSphere n =>
      ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ n) • 𝔈 (F u)) (sphereMeasure n) := by
  have hc : Continuous fun u : unitSphere n =>
      (1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ n :=
    continuous_const.div ((continuous_euclideanNorm.comp (continuous_const.sub
      ((𝔢).continuous.comp continuous_subtype_val))).pow n)
      fun u => pow_ne_zero _ (euclideanNorm_sub_sphere_ne_zero hx u)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hF.bdd_smul C hc.aestronglyMeasurable (.of_forall fun u => hC u (Set.mem_univ _))

theorem ballPoissonIntegral_congr_ae {F G : unitSphere n → EuclideanCliffordAlgebra n}
    (h : F =ᵐ[sphereMeasure n] G) (x : EuclideanPoint n) :
    ballPoissonIntegral F x = ballPoissonIntegral G x :=
  integral_congr_ae (h.mono fun u hu => by simp only [hu])

/-- `P[f] + P[g] = P[f + g]` for `L²` classes, off the sphere. -/
theorem ballPoissonIntegral_sphereL2Clifford_add (f g : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNormSq x ≠ 1) :
    ballPoissonIntegral (sphereL2Clifford f) x + ballPoissonIntegral (sphereL2Clifford g) x =
      ballPoissonIntegral (sphereL2Clifford (f + g)) x := by
  rw [ballPoissonIntegral_congr_ae (sphereL2Clifford_add f g), ballPoissonIntegral,
    ballPoissonIntegral, ballPoissonIntegral, ← integral_add
      (integrable_ballPoissonIntegrand (integrable_coord_sphereL2Clifford f) hx)
      (integrable_ballPoissonIntegrand (integrable_coord_sphereL2Clifford g) hx)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [map_add, smul_add]

/-- **[BDeS09, Proposition 7.2 (ii)], p. 20**: the harmonic extensions of `f` and `H⁺[f]` to `B⁺`
add up to a left-monogenic function, `n ≥ 3`: `P[f] + P[H⁺f] = P[f + H⁺f] = a_m C[f + H⁺f]`,
`f + H⁺f ∈ H₂⁺` ([BVA89, Theorem 3.5]). -/
theorem ballPoisson_add_sphereInteriorHilbert_monogenic (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    CliffordContDiffOn 2 (fun x => (𝔈).symm (ballPoissonIntegral (sphereL2Clifford f) x +
        ballPoissonIntegral (sphereL2Clifford (sphereInteriorHilbert n f)) x))
        {x | euclideanNorm x < 1} ∧
      Set.EqOn (smoothDirac fun x => (𝔈).symm (ballPoissonIntegral (sphereL2Clifford f) x +
        ballPoissonIntegral (sphereL2Clifford (sphereInteriorHilbert n f)) x)) 0
        {x | euclideanNorm x < 1} := by
  set σ := (sphereMeasure n).real Set.univ
  set g := f + sphereInteriorHilbert n f
  have hg : g ∈ hardyL2 n := (add_sphereInteriorHilbert_mem (by omega) f).1
  have hplus : IsBallHardyPlus (sphereL2Clifford g) :=
    ⟨integrable_coord_sphereL2Clifford g, fun z hz => by
      have hz' : 1 < euclideanNorm z := by
        rw [euclideanNorm]; exact (Real.lt_sqrt zero_le_one).2 (by simpa using hz)
      rw [ballCauchyIntegral_sphereL2Clifford (by omega),
        cauchyTransform_eq_zero_of_mem_hardyL2 hn hg hz', map_zero, smul_zero]⟩
  have key : Set.EqOn (fun x => (𝔈).symm (ballPoissonIntegral (sphereL2Clifford f) x +
      ballPoissonIntegral (sphereL2Clifford (sphereInteriorHilbert n f)) x))
      (cauchyTransform n (σ • g)) {x | euclideanNorm x < 1} := fun x hx => by
    have hx2 : euclideanNormSq x < 1 := by
      rw [← sq_euclideanNorm]
      have := euclideanNorm_nonneg x
      have hx' : euclideanNorm x < 1 := hx
      nlinarith
    simp only
    rw [ballPoissonIntegral_sphereL2Clifford_add _ _ hx2.ne,
      ballPoissonIntegral_eq_ballCauchyIntegral hplus hx2,
      ballCauchyIntegral_sphereL2Clifford (by omega), cauchyTransform_smul_class, map_smul,
      LinearEquiv.symm_apply_apply]
  have hB : IsOpen {x : EuclideanPoint n | euclideanNorm x < 1} :=
    isOpen_lt continuous_euclideanNorm continuous_const
  obtain ⟨hC, hD⟩ := cauchyTransform_monogenic_ball hn (σ • g)
  refine ⟨hC.congr fun x hx => congrArg 𝔈 (key hx), fun x hx => ?_⟩
  rw [smoothDirac_eqOn_of_eqOn hB key hx]
  exact hD hx

/-- **[BDeS09, Proposition 7.4 (ii)], p. 21**: the harmonic extensions of `f` and `H⁻[f]` to `B⁻`
vanishing at infinity, the Kelvin inversions `|x|^{2−m} P[·](x/|x|²)`, add up to a left-monogenic
function in `B⁻` vanishing at infinity, `n ≥ 3`: for `h = f + H⁻f ∈ H₂⁻`,
`|x|^{2−m} P[h](x/|x|²) = −a_m C[h](x)` (`ballPoissonIntegral_eq_sub`, `C[h] = 0` in `B⁺`). -/
theorem kelvin_ballPoisson_add_sphereExteriorHilbert_monogenic (hn : 3 ≤ n)
    (f : CliffordSphereL2 n) {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : g = fun x : EuclideanPoint n => (euclideanNorm x ^ (n - 2))⁻¹ •
      (𝔈).symm (ballPoissonIntegral (sphereL2Clifford f) ((euclideanNormSq x)⁻¹ • x) +
        ballPoissonIntegral (sphereL2Clifford (sphereExteriorHilbert n f))
          ((euclideanNormSq x)⁻¹ • x))) :
    CliffordContDiffOn 2 g {x | 1 < euclideanNorm x} ∧
      Set.EqOn (smoothDirac g) 0 {x | 1 < euclideanNorm x} ∧
      Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0) := by
  set σ := (sphereMeasure n).real Set.univ with hσdef
  set h := f + sphereExteriorHilbert n f
  have hh : h ∈ hardyOuterL2 n := (add_sphereInteriorHilbert_mem (by omega) f).2
  have key : Set.EqOn g (cauchyTransform n (-σ • h)) {x | 1 < euclideanNorm x} := fun x hx => by
    have hx' : 1 < euclideanNorm x := hx
    set r := euclideanNorm x with hr
    set s := euclideanNormSq x with hs
    have hr0 : 0 < r := by linarith
    have hsr : s = r ^ 2 := (sq_euclideanNorm x).symm
    have hs1 : 1 < s := by rw [hsr]; nlinarith
    have hx0 : x ≠ 0 := fun h0 => by
      have : euclideanNorm x = 0 := by rw [h0]; simp [euclideanNorm, euclideanNormSq]
      linarith
    have hxs : euclideanNormSq (s⁻¹ • x) = s⁻¹ := euclideanNormSq_normSq_inv_smul x
    have hxs1 : euclideanNormSq (s⁻¹ • x) ≠ 1 := by rw [hxs]; exact (inv_lt_one_of_one_lt₀ hs1).ne
    have hxs0 : s⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero (by linarith)) hx0
    have hrs : euclideanNorm (s⁻¹ • x) = r⁻¹ := by
      rw [euclideanNorm, hxs, Real.sqrt_inv, hsr, Real.sqrt_sq hr0.le]
    have hxx : (euclideanNormSq (s⁻¹ • x))⁻¹ • s⁻¹ • x = x := by
      rw [hxs, inv_inv, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    have hin : euclideanNorm (s⁻¹ • x) < 1 := by rw [hrs]; exact inv_lt_one_of_one_lt₀ hx'
    have hC0 : ballCauchyIntegral (sphereL2Clifford h) (s⁻¹ • x) = 0 := by
      rw [ballCauchyIntegral_sphereL2Clifford (by omega),
        cauchyTransform_eq_zero_of_mem_hardyOuterL2 hn hh hin, map_zero, smul_zero]
    rw [hg]
    simp only
    rw [← hr, ballPoissonIntegral_sphereL2Clifford_add _ _ hxs1,
      ballPoissonIntegral_eq_sub (integrable_coord_sphereL2Clifford h) hxs0 hxs1, hC0, zero_sub,
      hxx, ballCauchyIntegral_sphereL2Clifford (by omega), cauchyTransform_smul_class, hxs, hrs,
      smul_smul, ← neg_smul, map_smul, LinearEquiv.symm_apply_apply, smul_smul]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [Nat.add_sub_cancel, hsr, ← hσdef]
    have := hr0.ne'
    field_simp
    rw [one_div, inv_pow, show r ^ k * r ^ 2 = r ^ (k + 2) by ring,
      mul_inv_cancel₀ (pow_ne_zero _ this), one_mul]
  have hO : IsOpen {x : EuclideanPoint n | 1 < euclideanNorm x} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  obtain ⟨hC, hD, hlim⟩ := cauchyTransform_monogenic_outer hn (-σ • h)
  refine ⟨hC.congr fun x hx => congrArg 𝔈 (key hx), fun x hx => ?_, ?_⟩
  · rw [smoothDirac_eqOn_of_eqOn hO key hx]
    exact hD hx
  · have hmem : {y : EuclideanPoint n | 1 < euclideanNorm y} ∈ Filter.cocompact _ := by
      have hcomp : IsCompact ((𝔢) '' Metric.closedBall (0 : 𝔼) 1) :=
        (isCompact_closedBall 0 1).image (𝔢).continuous
      filter_upwards [hcomp.compl_mem_cocompact] with y hy
      by_contra hc
      exact hy ⟨(𝔢).symm y, by
        rw [mem_closedBall_zero_iff, ← euclideanNorm_euclideanSpaceEquiv,
          ContinuousLinearEquiv.apply_symm_apply]
        exact not_lt.1 hc, by simp⟩
    exact hlim.congr' (Filter.eventuallyEq_of_mem hmem fun x hx =>
      congrArg 𝔈 (key hx).symm)

end CliffordAnalysis

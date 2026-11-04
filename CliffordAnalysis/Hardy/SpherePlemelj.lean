/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereSmoothBoundary

/-!
# The Plemelj–Sokhotzki formulae on the unit sphere

[BDeS09, (3.2)–(3.4)]: for `u` the trace of a smooth function, `n ≥ 3`, the principal value
`H[u](ξ) = (2/a_n) Pv ∫ (1 + ξζ)/|ξ − ζ|ⁿ u(ζ) dS(ζ)` exists at every point of the sphere, the
Cauchy integral tends to `½u(ξ) + ½H[u](ξ)` from inside and to `−½u(ξ) + ½H[u](ξ)` from outside,
and `H[u]` represents the Hilbert transform `P u − P^⊥ u` of `u` in `L²`.

## The argument

* A point of the sphere is a null set (`sphereMeasure_singleton`), and
  `∫_{S^{n−1}} |ω − ξ|^{2−n} dσ(ω) = a_n`: the Newtonian potential `|y − sξ|^{2−n}`, `s > 1`, is
  harmonic on the closed ball, so its mean is `s^{2−n}`, and monotone convergence lets `s ↓ 1`
  (`integrable_norm_sub_rpow`).
* `1 + ξζ = ½|ξ − ζ|² + ξ ∧ ζ`, and `ξ ∧ ζ` is odd under the reflection `ζ ↦ 2⟨ξ, ζ⟩ξ − ζ`,
  which fixes `ξ` and preserves `σ`: the truncated integrals of the bivector part vanish
  (`integral_indicator_wedge_eq_zero`), so the principal value of the constant is `1`.
* `|1 + yζ| ≤ c|y − ζ|` and `|u(ζ) − u(ξ)| ≤ L|ζ − ξ|`, with `|rξ − ζ|² ≥ r|ξ − ζ|²`, dominate
  `K(rξ, ζ)(u(ζ) − u(ξ))` by `|ξ − ζ|^{2−n}`, uniformly for `r ≥ ½`: the integrals converge as
  `r → 1` and as the truncation `ε → 0`.
* With `C[1] = 1` in the ball and `0` outside, `C[u](rξ) → u(ξ) + ∫ K(ξ, ζ)(u(ζ) − u(ξ))` from
  inside and `→ ∫ K(ξ, ζ)(u(ζ) − u(ξ))` from outside; the continuous extensions of
  `Hardy/SphereSmoothBoundary.lean` make these the unrestricted limits and identify the boundary
  value inside with `P u`.

The paper's own statements: `Literature/BrackxDeSchepper2009HilbertTransformSphere.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace
open scoped Pointwise

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The Newtonian potential of the sphere -/

/-- **A point of the sphere is a null set**, `n ≥ 2`: the cone over it is a segment. -/
theorem sphereMeasure_singleton (hn : 2 ≤ n) (ξ : unitSphere n) : sphereMeasure n {ξ} = 0 := by
  rw [sphereMeasure, Measure.toSphere_apply' (μ := volume) (measurableSet_singleton ξ)]
  have hsub : (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ({ξ} : Set (unitSphere n))) : Set 𝔼) ⊆
      ((ℝ ∙ (ξ : 𝔼) : Submodule ℝ 𝔼) : Set 𝔼) := by
    intro y hy
    obtain ⟨r, -, z, ⟨η, hη, rfl⟩, rfl⟩ := Set.mem_smul.1 hy
    rw [Set.mem_singleton_iff] at hη
    subst hη
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hne : (ℝ ∙ (ξ : 𝔼)) ≠ ⊤ := by
    intro h
    have h1 := finrank_span_le_card (R := ℝ) ({(ξ : 𝔼)} : Set 𝔼)
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
    simp at h1
    omega
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume _ hne), mul_zero]

/-- **The mean of the Newtonian potential**: `∫_{S^{n−1}} |ω − sξ|^{2−n} dσ = a_n s^{2−n}` for
`s > 1`, `n ≥ 2`. -/
theorem integral_norm_sub_smul_rpow (hn : 2 ≤ n) (ξ : unitSphere n) {s : ℝ} (hs : 1 < s) :
    ∫ ω, ‖(ω : 𝔼) - s • (ξ : 𝔼)‖ ^ ((2 : ℝ) - n) ∂sphereMeasure n =
      (sphereMeasure n).real Set.univ * s ^ ((2 : ℝ) - n) := by
  have hξ : ‖(ξ : 𝔼)‖ = 1 := by simp
  have hfin : (Module.finrank ℝ 𝔼 : ℝ) = n := by simp
  set N : 𝔼 → ℝ := fun y => (‖y‖ ^ 2) ^ ((2 - Module.finrank ℝ 𝔼) / 2 : ℝ)
  have hNeq : ∀ y : 𝔼, N y = ‖y‖ ^ ((2 : ℝ) - n) := fun y => by
    simp only [N, hfin]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
    congr 1
    push_cast
    ring
  set u : 𝔼 → ℝ := fun z => N (-(s • (ξ : 𝔼)) + (1 : ℝ) • z)
  have hne : ∀ z : 𝔼, ‖z‖ ≤ 1 → -(s • (ξ : 𝔼)) + (1 : ℝ) • z ≠ 0 := fun z hz h => by
    rw [one_smul, neg_add_eq_zero] at h
    rw [← h, norm_smul, hξ, Real.norm_eq_abs, abs_of_pos (by linarith), mul_one] at hz
    linarith
  have hharm : ∀ z : 𝔼, ‖z‖ ≤ 1 → HarmonicAt u z := fun z hz =>
    harmonicAt_comp_add_smul (harmonicOnNhd_norm_sq_rpow (E := 𝔼) _ (hne z hz))
  have hmv := eq_inv_smul_integral_of_harmonicOnNhd hn (c := 0) one_pos
    (fun z hz => (hharm z (by simpa using hz)).1.continuousAt.continuousWithinAt)
    (fun z hz => hharm z (by simpa using (mem_ball_zero_iff.1 hz).le))
  have hu0 : u 0 = s ^ ((2 : ℝ) - n) := by
    simp only [u, hNeq, smul_zero, add_zero, norm_neg, norm_smul, hξ, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < s), mul_one]
  have hint : (fun ω : unitSphere n => u (0 + (1 : ℝ) • (ω : 𝔼))) =
      fun ω : unitSphere n => ‖(ω : 𝔼) - s • (ξ : 𝔼)‖ ^ ((2 : ℝ) - n) := by
    funext ω
    simp only [u, hNeq, zero_add, one_smul, neg_add_eq_sub]
  rw [hint, hu0] at hmv
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  rw [hmv, smul_eq_mul, mul_inv_cancel_left₀ hσ]

theorem norm_sphere_sub_smul_sq (ω ξ : unitSphere n) (t : ℝ) :
    ‖(ω : 𝔼) - t • (ξ : 𝔼)‖ ^ 2 = 1 - 2 * t * inner ℝ (ω : 𝔼) ξ + t ^ 2 := by
  have hω : ‖(ω : 𝔼)‖ = 1 := by simp
  have hξ : ‖(ξ : 𝔼)‖ = 1 := by simp
  rw [norm_sub_sq_real, norm_smul, inner_smul_right, hω, hξ, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem inner_sphere_le_one (ω ξ : unitSphere n) : inner ℝ (ω : 𝔼) ξ ≤ 1 := by
  have h := real_inner_le_norm (ω : 𝔼) ξ
  simpa using h

/-- **`|ω − ξ|^{2−n}` is integrable on the sphere, with integral `a_n`**, `n ≥ 3`. -/
theorem integrable_norm_sub_rpow (hn : 3 ≤ n) (ξ : unitSphere n) :
    Integrable (fun ω : unitSphere n => ‖(ω : 𝔼) - ξ‖ ^ ((2 : ℝ) - n)) (sphereMeasure n) ∧
      ∫ ω, ‖(ω : 𝔼) - ξ‖ ^ ((2 : ℝ) - n) ∂sphereMeasure n =
        (sphereMeasure n).real Set.univ := by
  set a : ℝ := (2 : ℝ) - n
  have ha : a < 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [a]; linarith
  set σ := (sphereMeasure n).real Set.univ
  have hσ0 : 0 ≤ σ := ENNReal.toReal_nonneg
  set s : ℕ → ℝ := fun j => 1 + 1 / ((j : ℝ) + 1)
  have hs1 : ∀ j, 1 < s j := fun j => by
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    simp only [s]; linarith
  have hslim : Tendsto s atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (1 : ℝ)
    simpa [s] using h
  have hpos : ∀ j (ω : unitSphere n), 0 < ‖(ω : 𝔼) - s j • (ξ : 𝔼)‖ := fun j ω => by
    have h := norm_sub_norm_le (s j • (ξ : 𝔼)) (ω : 𝔼)
    rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs1 j])] at h
    simp only [norm_eq_of_mem_sphere ξ, norm_eq_of_mem_sphere ω, mul_one] at h
    linarith [hs1 j]
  set f : ℕ → unitSphere n → ℝ := fun j ω => ‖(ω : 𝔼) - s j • (ξ : 𝔼)‖ ^ a
  set F : unitSphere n → ℝ := fun ω => ‖(ω : 𝔼) - ξ‖ ^ a
  have hint : ∀ j, Integrable (f j) (sphereMeasure n) := fun j =>
    integrable_sphereMeasure_of_continuous ((continuous_subtype_val.sub continuous_const).norm.rpow_const
      fun ω => Or.inl (hpos j ω).ne')
  have hval : ∀ j, ∫ ω, f j ω ∂sphereMeasure n = σ * s j ^ a := fun j =>
    integral_norm_sub_smul_rpow (by omega) ξ (hs1 j)
  have hae : ∀ᵐ ω ∂sphereMeasure n, ω ≠ ξ :=
    measure_eq_zero_iff_ae_notMem.1 (sphereMeasure_singleton (by omega) ξ)
  have hmono : ∀ᵐ ω ∂sphereMeasure n, Monotone fun j => ENNReal.ofReal (f j ω) :=
    .of_forall fun ω i j hij => by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (hpos j ω) ?_ ha.le)
      have hsij : s j ≤ s i := by
        simp only [s]; gcongr
      have h1 := hs1 j
      have ht := inner_sphere_le_one ω ξ
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_sphere_sub_smul_sq, norm_sphere_sub_smul_sq]
      nlinarith
  have htend : ∀ᵐ ω ∂sphereMeasure n,
      Tendsto (fun j => ENNReal.ofReal (f j ω)) atTop (𝓝 (ENNReal.ofReal (F ω))) := by
    filter_upwards [hae] with ω hω
    have hne : ‖(ω : 𝔼) - (1 : ℝ) • (ξ : 𝔼)‖ ≠ 0 := by
      rw [one_smul, norm_ne_zero_iff, sub_ne_zero]
      exact fun h => hω (Subtype.ext h)
    have hc : ContinuousAt (fun t : ℝ => ‖(ω : 𝔼) - t • (ξ : 𝔼)‖ ^ a) 1 :=
      ((continuous_const.sub (continuous_id.smul continuous_const)).norm.continuousAt).rpow_const
        (Or.inl hne)
    have h := (ENNReal.continuous_ofReal.tendsto _).comp (hc.tendsto.comp hslim)
    simpa only [Function.comp_def, one_smul] using h
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun j => (hint j).aemeasurable.ennreal_ofReal) hmono htend
  have hlint : ∀ j, ∫⁻ ω, ENNReal.ofReal (f j ω) ∂sphereMeasure n = ENNReal.ofReal (σ * s j ^ a) :=
    fun j => by
      rw [← hval j, ofReal_integral_eq_lintegral_ofReal (hint j)
        (.of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) _)]
  have hlim2 : Tendsto (fun j => ENNReal.ofReal (σ * s j ^ a)) atTop (𝓝 (ENNReal.ofReal σ)) := by
    have hc : ContinuousAt (fun t : ℝ => σ * t ^ a) 1 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero))
    have h := (ENNReal.continuous_ofReal.tendsto _).comp (hc.tendsto.comp hslim)
    simpa only [Function.comp_def, Real.one_rpow, mul_one] using h
  have hF : ∫⁻ ω, ENNReal.ofReal (F ω) ∂sphereMeasure n = ENNReal.ofReal σ := by
    refine tendsto_nhds_unique ?_ hlim2
    simpa only [hlint] using hlim
  have hFm : Measurable F :=
    ((continuous_subtype_val.sub continuous_const).norm.measurable).pow_const a
  have hF0 : 0 ≤ᵐ[sphereMeasure n] F := .of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have hFint : Integrable F (sphereMeasure n) :=
    ⟨hFm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hF0).2 (by
      rw [hF]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hFint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hF0 hFm.aestronglyMeasurable, hF,
    ENNReal.toReal_ofReal hσ0]

/-! ## The bivector part is odd -/

/-- The reflection `ω ↦ 2⟨ξ, ω⟩ξ − ω` through the line of `ξ`. -/
theorem reflection_span_singleton_apply (ξ : unitSphere n) (ω : 𝔼) :
    (ℝ ∙ (ξ : 𝔼)).reflection ω = (2 * inner ℝ (ξ : 𝔼) ω) • (ξ : 𝔼) - ω := by
  have hξ : ‖(ξ : 𝔼)‖ = 1 := by simp
  rw [Submodule.reflection_apply, Submodule.starProjection_singleton, hξ, one_pow,
    RCLike.ofReal_one, div_one]
  module

/-- **The truncated integrals of `ξ ∧ ζ = ξζ + ⟨ξ, ζ⟩` against a radial weight vanish**: the
reflection through the line of `ξ` preserves `σ`, `|ζ − ξ|` and `⟨ξ, ζ⟩`, and changes the sign of
`ξ ∧ ζ`. -/
theorem integral_indicator_wedge_eq_zero (ξ : unitSphere n) (ε : ℝ) (g : ℝ → ℝ) :
    ∫ ω, {ω : unitSphere n | ε < ‖(ω : 𝔼) - ξ‖}.indicator (fun ω => g ‖(ω : 𝔼) - ξ‖ •
      𝔈 (ιₙ (𝔢 ξ) * ιₙ (𝔢 ω) + inner ℝ (ξ : 𝔼) ω • 1)) ω ∂sphereMeasure n = 0 := by
  set R : 𝔼 ≃ₗᵢ[ℝ] 𝔼 := (ℝ ∙ (ξ : 𝔼)).reflection
  have hξ := ι_mul_ι_self_of_euclideanNormSq_eq_one (euclideanNormSq_euclideanSpaceEquiv ξ)
  have hRξ : R ξ = ξ :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  set Ψ : unitSphere n → EuclideanCliffordCoordinates n := fun ω =>
    {ω : unitSphere n | ε < ‖(ω : 𝔼) - ξ‖}.indicator (fun ω => g ‖(ω : 𝔼) - ξ‖ •
      𝔈 (ιₙ (𝔢 ξ) * ιₙ (𝔢 ω) + inner ℝ (ξ : 𝔼) ω • 1)) ω
  have hodd : ∀ ω, Ψ (linearIsometrySphereHomeomorph R ω) = -Ψ ω := fun ω => by
    have hn : ‖(R ω : 𝔼) - ξ‖ = ‖(ω : 𝔼) - ξ‖ := by
      conv_lhs => rw [← hRξ]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have hi : inner ℝ (ξ : 𝔼) (R ω) = inner ℝ (ξ : 𝔼) ω := by
      conv_lhs => rw [← hRξ]
      rw [LinearIsometryEquiv.inner_map_map]
    have hw : ιₙ (𝔢 ξ) * ιₙ (𝔢 (R ω)) + inner ℝ (ξ : 𝔼) (R ω) • 1 =
        -(ιₙ (𝔢 ξ) * ιₙ (𝔢 ω) + inner ℝ (ξ : 𝔼) ω • 1) := by
      rw [hi, reflection_span_singleton_apply, map_sub, map_smul, map_sub, map_smul, mul_sub,
        mul_smul_comm, hξ]
      module
    simp only [Ψ, coe_linearIsometrySphereHomeomorph, Set.indicator, Set.mem_ofPred_eq, hn, hw,
      map_neg, smul_neg]
    split_ifs <;> simp
  have h := integral_comp_linearIsometrySphereHomeomorph R Ψ
  rw [funext hodd, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ ω, Ψ ω ∂sphereMeasure n = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ## The Cauchy kernel at a point -/

/-- The Cauchy kernel `C(η, y) = (1 + yη)/(a_n |y − η|ⁿ)` of `cauchyTransform`, as a function of the
point `η` of the sphere. -/
def sphereCauchyKernel (y : EuclideanPoint n) (η : unitSphere n) : EuclideanCliffordAlgebra n :=
  (((sphereMeasure n).real Set.univ * ‖(𝔢).symm y - η‖ ^ n)⁻¹ • (1 + ιₙ y * ιₙ (𝔢 η)))

theorem cauchyTransform_eq_sphereIntegral_kernel (f : CliffordSphereL2 n) (y : EuclideanPoint n) :
    cauchyTransform n f y = sphereIntegral fun η => sphereCauchyKernel y η * sphereL2Clifford f η :=
  rfl

theorem sphereL2Clifford_sphereContinuousL2 (G : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    sphereL2Clifford (sphereContinuousL2 n G) =ᵐ[sphereMeasure n] fun η => (𝔈).symm (G η) := by
  filter_upwards [sphereContinuousL2_ae_eq G] with η h
  simp [sphereL2Clifford, h, cliffordEuclideanCoord]

theorem sphereL2Clifford_sphereSmoothL2 {U : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : CliffordSmooth U) :
    sphereL2Clifford (sphereSmoothL2 hU) =ᵐ[sphereMeasure n] fun η => U (𝔢 η) := by
  filter_upwards [sphereL2Clifford_sphereContinuousL2
    ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hU⟩] with η h
  rw [sphereSmoothL2, h]
  simp [sphereCoordinates_apply]

/-- The kernel is continuous on the sphere for `y` off it. -/
theorem continuous_sphereCoordinates_kernel_mul {y : EuclideanPoint n}
    (hy : euclideanNormSq y ≠ 1) {A : unitSphere n → EuclideanCliffordAlgebra n}
    (hA : Continuous (sphereCoordinates A)) :
    Continuous (sphereCoordinates fun η => sphereCauchyKernel y η * A η) := by
  set L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    ((𝔈).toLinearMap ∘ₗ LinearMap.mulLeft ℝ (ιₙ y) ∘ₗ ιₙ ∘ₗ (𝔢).toLinearMap) with hL
  have hne : ∀ η : unitSphere n, ‖(𝔢).symm y - η‖ ≠ 0 := fun η h => by
    rw [norm_eq_zero, sub_eq_zero] at h
    apply hy
    rw [← ContinuousLinearEquiv.apply_symm_apply (𝔢) y, h]
    exact euclideanNormSq_euclideanSpaceEquiv η
  have h : sphereCoordinates (fun η => sphereCauchyKernel y η * A η) = fun η : unitSphere n =>
      (((sphereMeasure n).real Set.univ * ‖(𝔢).symm y - η‖ ^ n)⁻¹) •
        cliffordMulCoord n (𝔈 1 + L η) (sphereCoordinates A η) := by
    funext η
    simp [sphereCauchyKernel, sphereCoordinates_apply, ← cliffordMulCoord_apply, hL]
  rw [h]
  have hc : Continuous fun η : unitSphere n =>
      ((sphereMeasure n).real Set.univ * ‖(𝔢).symm y - η‖ ^ n)⁻¹ :=
    (continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.pow n)).inv₀
      fun η => mul_ne_zero (sphereMeasure_real_univ_pos (by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · have h1 : ‖(η : EuclideanSpace ℝ (Fin 0))‖ = 1 := norm_eq_of_mem_sphere η
          rw [Subsingleton.elim (η : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h1
          exact absurd h1 zero_ne_one
        · exact h)).ne' (pow_ne_zero _ (hne η))
  have hr : Continuous fun η : unitSphere n =>
      cliffordMulCoord n (𝔈 1 + L η) (sphereCoordinates A η) :=
    (cliffordMulCoord n).continuous₂.comp₂
      (continuous_const.add (L.continuous.comp continuous_subtype_val)) hA
  exact hc.smul hr

/-- The constant `1` on the sphere is represented by `1`. -/
theorem sphereL2Clifford_one :
    sphereL2Clifford (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)) =ᵐ[sphereMeasure n]
      fun _ => 1 := by
  filter_upwards [sphereL2Clifford_sphereContinuousL2
    (sphereRestrictCoord n (CliffordPolynomial.ofClifford 1))] with η h
  rw [show sphereRestrictL2 n (CliffordPolynomial.ofClifford 1) =
    sphereContinuousL2 n (sphereRestrictCoord n (CliffordPolynomial.ofClifford 1)) from rfl, h]
  simp [sphereRestrictCoord, sphereRestrict, sphereCoordinates_apply, CliffordPolynomial.ofClifford,
    cliffordPolynomialRealize_tmul]

/-- **`C[1] = 1` in the ball**, `n ≥ 3`: Cauchy's formula for the constant `1`. -/
theorem sphereIntegral_sphereCauchyKernel_of_lt (hn : 3 ≤ n) {y : EuclideanPoint n}
    (hy : euclideanNorm y < 1) : sphereIntegral (sphereCauchyKernel y) = 1 := by
  set P := CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)
  have hC : cauchyTransform n (sphereRestrictL2 n P) y = sphereIntegral (sphereCauchyKernel y) := by
    rw [cauchyTransform_eq_sphereIntegral_kernel]
    refine sphereIntegral_congr_ae ?_
    filter_upwards [sphereL2Clifford_one] with η h
    rw [h, mul_one]
  rw [← hC]
  obtain ⟨ω, r, hr0, hrx, rfl⟩ := exists_eq_euclideanSpaceEquiv_smul (by omega) y
  have hr : |r| < 1 := by rw [abs_of_nonneg hr0, hrx]; exact hy
  have hP1 : ∀ v : unitSphere n, sphereRestrictCoord n P v = 𝔈 1 := fun v => by
    simp [P, sphereRestrictCoord, sphereRestrict, sphereCoordinates_apply,
      CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
  have h := cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel hn (g := fun _ => 1)
    (Ω := Set.univ) isOpen_univ
    (by unfold CliffordContDiffOn; exact contDiffOn_const)
    (fun x _ => by simp [smoothDirac, smoothPartial_const]) (by simp)
    (fun _ => sphereRestrictCoord n P) (fun r _ _ ω => by
      rw [hP1]; simp [cliffordCoordinatesL2, cliffordCoordinates_apply])
    (f := sphereRestrictL2 n P) tendsto_const_nhds ω hr
  apply (𝔈).injective
  rw [cauchyTransform_smul, ← h]
  simp [cliffordCoordinatesL2, cliffordCoordinates_apply]

/-- **`C[1] = 0` outside the ball**, `n ≥ 3`. -/
theorem sphereIntegral_sphereCauchyKernel_of_gt (hn : 3 ≤ n) {y : EuclideanPoint n}
    (hy : 1 < euclideanNorm y) : sphereIntegral (sphereCauchyKernel y) = 0 := by
  have h := cauchyTransform_eq_zero_of_mem_hardyL2 hn
    (sphericalMonogenicL2_le_hardyL2 0 (sphereRestrictL2_ofClifford_mem 1)) hy
  rw [cauchyTransform_eq_sphereIntegral_kernel] at h
  rw [← h]
  refine sphereIntegral_congr_ae ?_
  filter_upwards [sphereL2Clifford_one] with η hη
  rw [hη, mul_one]

/-- **`C[u](y) = ∫ C(η, y)(u(η) − u(ξ)) + C[1](y) u(ξ)`** off the sphere. -/
theorem cauchyTransform_sphereSmoothL2_eq {U : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : CliffordSmooth U) {y : EuclideanPoint n} (hy : euclideanNormSq y ≠ 1)
    (ξ : unitSphere n) :
    cauchyTransform n (sphereSmoothL2 hU) y =
      (sphereIntegral fun η => sphereCauchyKernel y η * (U (𝔢 η) - U (𝔢 ξ))) +
        sphereIntegral (sphereCauchyKernel y) * U (𝔢 ξ) := by
  have hV : Continuous (sphereCoordinates fun η : unitSphere n => U (𝔢 η) - U (𝔢 ξ)) := by
    have h1 := continuous_sphereCoordinates_of_cliffordSmooth hU
    have h : sphereCoordinates (fun η : unitSphere n => U (𝔢 η) - U (𝔢 ξ)) =
        fun η => sphereCoordinates (fun v : unitSphere n => U (𝔢 v)) η - 𝔈 (U (𝔢 ξ)) := by
      funext η; simp [sphereCoordinates_apply]
    rw [h]; exact h1.sub continuous_const
  have h1 := integrable_sphereMeasure_of_continuous (continuous_sphereCoordinates_kernel_mul hy hV)
  have hK := integrable_sphereMeasure_of_continuous (continuous_sphereCoordinates_kernel_mul hy
    (A := fun _ => 1) continuous_const)
  simp only [mul_one] at hK
  rw [cauchyTransform_eq_sphereIntegral_kernel, sphereIntegral_congr_ae
      (G := fun η => sphereCauchyKernel y η * U (𝔢 η))
      ((sphereL2Clifford_sphereSmoothL2 hU).mono fun η h => by rw [h]),
    ← sphereIntegral_mul_right _ hK, ← sphereIntegral_add h1
      (by simpa only [sphereCoordinates_apply, ← cliffordMulCoord_apply] using
        (integrable_sphereMeasure_of_continuous (continuous_sphereCoordinates_kernel_mul hy
          (A := fun _ => U (𝔢 ξ)) continuous_const)))]
  congr 1
  funext η
  rw [mul_sub, sub_add_cancel]

/-! ## Domination and convergence -/

/-- `|u(η) − u(ξ)| ≤ K|η − ξ|` on the sphere, for `u` the trace of a smooth function. -/
theorem exists_lipschitz_sphere {U : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : CliffordSmooth U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η ξ : unitSphere n,
      ‖𝔈 (U (𝔢 η)) - 𝔈 (U (𝔢 ξ))‖ ≤ K * ‖(η : 𝔼) - ξ‖ := by
  have hc := hU.comp (𝔢).contDiff
  obtain ⟨K, hK⟩ := hc.contDiffOn.exists_lipschitzOnWith (s := closedBall (0 : 𝔼) 1) (by simp)
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
  refine ⟨K, K.coe_nonneg, fun η ξ => ?_⟩
  have h := hK.dist_le_mul (η : 𝔼) (mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere η).le)
    (ξ : 𝔼) (mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere ξ).le)
  simpa [dist_eq_norm] using h

theorem rpow_two_sub_nat_eq {d : ℝ} (hd : 0 < d) (hn : 1 ≤ n) :
    d ^ ((2 : ℝ) - n) = d / d ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show (2 : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 - k by push_cast; ring, Real.rpow_sub hd,
    Real.rpow_one, Real.rpow_natCast, Nat.add_sub_cancel]

/-- **The domination**: `|C(η, rξ)(u(η) − u(ξ))| ≤ A |η − ξ|^{2−n}` for `½ ≤ r ≤ 2`. -/
theorem exists_norm_kernel_mul_sub_le (hn : 3 ≤ n)
    {U : EuclideanPoint n → EuclideanCliffordAlgebra n} (hU : CliffordSmooth U)
    (ξ : unitSphere n) :
    ∃ A, 0 ≤ A ∧ ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ η : unitSphere n,
      ‖𝔈 (sphereCauchyKernel (𝔢 (r • (ξ : 𝔼))) η * (U (𝔢 η) - U (𝔢 ξ)))‖ ≤
        A * ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n) := by
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz_sphere hU
  set σ := (sphereMeasure n).real Set.univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  set M := ‖cliffordMulCoord n‖
  set L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ιₙ ∘ₗ (𝔢).toLinearMap) with hL
  have hLa : ∀ v, L v = 𝔈 (ιₙ (𝔢 v)) := fun v => by simp [hL]
  refine ⟨M * (σ⁻¹ * (M * ‖L‖ * ‖L‖)) * 2 ^ (n - 1) * K, by positivity, fun r hr η => ?_⟩
  by_cases hη : η = ξ
  · subst hη
    simp only [sub_self, mul_zero, map_zero, norm_zero]
    positivity
  have hd : 0 < ‖(η : 𝔼) - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hη (Subtype.ext h))
  have h1 : ‖r • (ξ : 𝔼) - η‖ ^ 2 = 1 - 2 * r * inner ℝ (η : 𝔼) ξ + r ^ 2 := by
    rw [norm_sub_rev]; exact norm_sphere_sub_smul_sq η ξ r
  have h2 : ‖(η : 𝔼) - ξ‖ ^ 2 = 1 - 2 * 1 * inner ℝ (η : 𝔼) ξ + 1 ^ 2 := by
    have := norm_sphere_sub_smul_sq η ξ 1
    rwa [one_smul] at this
  have ht := inner_sphere_le_one η ξ
  have hr1 := hr.1
  have hr2 := hr.2
  have hDd : ‖(η : 𝔼) - ξ‖ / 2 ≤ ‖r • (ξ : 𝔼) - η‖ := by
    have hsq : (‖(η : 𝔼) - ξ‖ / 2) ^ 2 ≤ ‖r • (ξ : 𝔼) - η‖ ^ 2 := by
      rw [div_pow, h1, h2]
      nlinarith [mul_nonneg (sub_nonneg.2 ht) (by linarith : (0 : ℝ) ≤ r - 1 / 4),
        sq_nonneg (1 - r)]
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq
  set d := ‖(η : 𝔼) - ξ‖ with hddef
  set D := ‖r • (ξ : 𝔼) - η‖ with hDdef
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hDd
  have hK1 : sphereCauchyKernel (𝔢 (r • (ξ : 𝔼))) η =
      (σ * D ^ n)⁻¹ • (ιₙ (𝔢 (r • (ξ : 𝔼) - η)) * ιₙ (𝔢 η)) := by
    rw [sphereCauchyKernel, ContinuousLinearEquiv.symm_apply_apply, map_sub (𝔢),
      ι_sub_mul_ι_of_normSq_eq_one (euclideanNormSq_euclideanSpaceEquiv η)]
  have hw : ‖𝔈 (U (𝔢 η) - U (𝔢 ξ))‖ ≤ K * d := by rw [map_sub]; exact hK η ξ
  have hkn : ‖𝔈 (ιₙ (𝔢 (r • (ξ : 𝔼) - η)) * ιₙ (𝔢 η))‖ ≤ M * (‖L‖ * D) * ‖L‖ := by
    rw [← cliffordMulCoord_apply, ← hLa, ← hLa]
    refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
    have h1 := L.le_opNorm (r • (ξ : 𝔼) - η)
    have h2 := L.le_opNorm (η : 𝔼)
    rw [norm_eq_of_mem_sphere η, mul_one] at h2
    gcongr
  have hpow : D ^ n = D ^ (n - 1) * D := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hle : (D ^ (n - 1))⁻¹ ≤ ((d / 2) ^ (n - 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hDd _)
  calc ‖𝔈 (sphereCauchyKernel (𝔢 (r • (ξ : 𝔼))) η * (U (𝔢 η) - U (𝔢 ξ)))‖
      = ‖cliffordMulCoord n (𝔈 (sphereCauchyKernel (𝔢 (r • (ξ : 𝔼))) η))
          (𝔈 (U (𝔢 η) - U (𝔢 ξ)))‖ := by rw [cliffordMulCoord_apply]
    _ ≤ M * ‖𝔈 (sphereCauchyKernel (𝔢 (r • (ξ : 𝔼))) η)‖ * ‖𝔈 (U (𝔢 η) - U (𝔢 ξ))‖ :=
        (cliffordMulCoord n).le_opNorm₂ _ _
    _ ≤ M * ((σ * D ^ n)⁻¹ * (M * (‖L‖ * D) * ‖L‖)) * (K * d) := by
        rw [hK1, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
    _ = M * (σ⁻¹ * (M * ‖L‖ * ‖L‖)) * K * ((D ^ (n - 1))⁻¹ * d) := by
        rw [hpow]; field_simp
    _ ≤ M * (σ⁻¹ * (M * ‖L‖ * ‖L‖)) * K * (((d / 2) ^ (n - 1))⁻¹ * d) := by gcongr
    _ = M * (σ⁻¹ * (M * ‖L‖ * ‖L‖)) * 2 ^ (n - 1) * K * d ^ ((2 : ℝ) - n) := by
        rw [rpow_two_sub_nat_eq hd (by omega), div_pow]
        field_simp

/-- The integrand `C(η, y)(u(η) − u(ξ))` is measurable for every `y`. -/
theorem aestronglyMeasurable_kernel_mul (y : EuclideanPoint n)
    {A : unitSphere n → EuclideanCliffordAlgebra n} (hA : Continuous (sphereCoordinates A)) :
    AEStronglyMeasurable (fun η => 𝔈 (sphereCauchyKernel y η * A η)) (sphereMeasure n) := by
  set L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    ((𝔈).toLinearMap ∘ₗ LinearMap.mulLeft ℝ (ιₙ y) ∘ₗ ιₙ ∘ₗ (𝔢).toLinearMap) with hL
  have h : (fun η => 𝔈 (sphereCauchyKernel y η * A η)) = fun η : unitSphere n =>
      (((sphereMeasure n).real Set.univ * ‖(𝔢).symm y - η‖ ^ n)⁻¹) •
        cliffordMulCoord n (𝔈 1 + L η) (sphereCoordinates A η) := by
    funext η
    simp [sphereCauchyKernel, sphereCoordinates_apply, ← cliffordMulCoord_apply, hL]
  rw [h]
  have hc : Measurable fun η : unitSphere n =>
      ((sphereMeasure n).real Set.univ * ‖(𝔢).symm y - η‖ ^ n)⁻¹ :=
    (measurable_const.mul ((continuous_const.sub continuous_subtype_val).norm.measurable.pow_const
      n)).inv
  have hr : Continuous fun η : unitSphere n =>
      cliffordMulCoord n (𝔈 1 + L η) (sphereCoordinates A η) :=
    (cliffordMulCoord n).continuous₂.comp₂
      (continuous_const.add (L.continuous.comp continuous_subtype_val)) hA
  exact (hc.smul hr.measurable).aestronglyMeasurable

theorem continuous_sphereCoordinates_sub {U : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : CliffordSmooth U) (ξ : unitSphere n) :
    Continuous (sphereCoordinates fun η : unitSphere n => U (𝔢 η) - U (𝔢 ξ)) := by
  have h1 := continuous_sphereCoordinates_of_cliffordSmooth hU
  have h : sphereCoordinates (fun η : unitSphere n => U (𝔢 η) - U (𝔢 ξ)) =
      fun η => sphereCoordinates (fun v : unitSphere n => U (𝔢 v)) η - 𝔈 (U (𝔢 ξ)) := by
    funext η; simp [sphereCoordinates_apply]
  rw [h]; exact h1.sub continuous_const

/-- **The radial limit of the regular part**: `∫ C(η, rξ)(u(η) − u(ξ)) → ∫ C(η, ξ)(u(η) − u(ξ))`
as `r → 1`, `n ≥ 3`. -/
theorem tendsto_sphereIntegral_kernel_mul_sub (hn : 3 ≤ n)
    {U : EuclideanPoint n → EuclideanCliffordAlgebra n} (hU : CliffordSmooth U)
    (ξ : unitSphere n) :
    Tendsto (fun r : ℝ => 𝔈 (sphereIntegral fun η =>
        sphereCauchyKernel (𝔢 (r • (ξ : 𝔼))) η * (U (𝔢 η) - U (𝔢 ξ)))) (𝓝 1)
      (𝓝 (𝔈 (sphereIntegral fun η => sphereCauchyKernel (𝔢 ξ) η * (U (𝔢 η) - U (𝔢 ξ))))) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_kernel_mul_sub_le hn hU ξ
  simp_rw [euclideanCliffordCoordinateEquiv_sphereIntegral, sphereCoordinates_apply]
  have hae : ∀ᵐ η ∂sphereMeasure n, η ≠ ξ :=
    measure_eq_zero_iff_ae_notMem.1 (sphereMeasure_singleton (by omega) ξ)
  set F : ℝ → unitSphere n → EuclideanCliffordCoordinates n := fun r η =>
    𝔈 (sphereCauchyKernel (𝔢 (r • (ξ : 𝔼))) η * (U (𝔢 η) - U (𝔢 ξ))) with hF
  have h : Tendsto (fun r => ∫ η, F r η ∂sphereMeasure n) (𝓝 1)
      (𝓝 (∫ η, F 1 η ∂sphereMeasure n)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun η => A * ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n))
      (.of_forall fun r => aestronglyMeasurable_kernel_mul _ (continuous_sphereCoordinates_sub hU ξ))
      ?_ ((integrable_norm_sub_rpow hn ξ).1.const_mul A) ?_
    · filter_upwards [Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      exact .of_forall fun η => hA r hr η
    · filter_upwards [hae] with η hη
      have hne : ‖(1 : ℝ) • (ξ : 𝔼) - η‖ ≠ 0 := by
        rw [one_smul, norm_ne_zero_iff, sub_ne_zero]
        exact fun h => hη (Subtype.ext h.symm)
      have hform : ∀ r : ℝ, F r η =
          ((sphereMeasure n).real Set.univ * ‖r • (ξ : 𝔼) - η‖ ^ n)⁻¹ •
            (𝔈 (U (𝔢 η) - U (𝔢 ξ)) +
              r • 𝔈 (ιₙ (𝔢 ξ) * ιₙ (𝔢 η) * (U (𝔢 η) - U (𝔢 ξ)))) := fun r => by
        simp only [hF, sphereCauchyKernel, ContinuousLinearEquiv.symm_apply_apply, map_smul,
          smul_mul_assoc, add_mul, one_mul, map_add]
      have hc : ContinuousAt (fun r : ℝ =>
          ((sphereMeasure n).real Set.univ * ‖r • (ξ : 𝔼) - η‖ ^ n)⁻¹ •
            (𝔈 (U (𝔢 η) - U (𝔢 ξ)) +
              r • 𝔈 (ιₙ (𝔢 ξ) * ιₙ (𝔢 η) * (U (𝔢 η) - U (𝔢 ξ))))) 1 := by
        have hc2 : ContinuousAt (fun r : ℝ => 𝔈 (U (𝔢 η) - U (𝔢 ξ)) +
            r • 𝔈 (ιₙ (𝔢 ξ) * ιₙ (𝔢 η) * (U (𝔢 η) - U (𝔢 ξ)))) 1 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hc1 : ContinuousAt (fun r : ℝ =>
            ((sphereMeasure n).real Set.univ * ‖r • (ξ : 𝔼) - η‖ ^ n)⁻¹) 1 :=
          ((continuous_const.mul (((continuous_id.smul continuous_const).sub
            continuous_const).norm.pow n)).continuousAt).inv₀
            (mul_ne_zero (sphereMeasure_real_univ_pos (by omega)).ne' (pow_ne_zero _ hne))
        exact hc1.smul hc2
      have := hc.tendsto
      simp only [← hform] at this
      exact this
  simpa only [hF, one_smul] using h

/-- **The truncations of the regular part converge**: as `ε → 0⁺`,
`∫_{|η − ξ| > ε} C(η, ξ)(u(η) − u(ξ)) → ∫ C(η, ξ)(u(η) − u(ξ))`, `n ≥ 3`. -/
theorem tendsto_integral_indicator_kernel_mul_sub (hn : 3 ≤ n)
    {U : EuclideanPoint n → EuclideanCliffordAlgebra n} (hU : CliffordSmooth U)
    (ξ : unitSphere n) :
    Tendsto (fun ε : ℝ => ∫ η, {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
        (fun η => 𝔈 (sphereCauchyKernel (𝔢 ξ) η * (U (𝔢 η) - U (𝔢 ξ)))) η ∂sphereMeasure n)
      (𝓝[>] 0)
      (𝓝 (∫ η, 𝔈 (sphereCauchyKernel (𝔢 ξ) η * (U (𝔢 η) - U (𝔢 ξ))) ∂sphereMeasure n)) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_kernel_mul_sub_le hn hU ξ
  have hA1 := hA 1 ⟨by norm_num, by norm_num⟩
  simp only [one_smul] at hA1
  have hae : ∀ᵐ η ∂sphereMeasure n, η ≠ ξ :=
    measure_eq_zero_iff_ae_notMem.1 (sphereMeasure_singleton (by omega) ξ)
  have hmeas : ∀ ε : ℝ, MeasurableSet {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖} := fun ε =>
    measurableSet_lt measurable_const
      ((continuous_subtype_val.sub continuous_const).norm.measurable)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun η => A * ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n))
    (.of_forall fun ε => (aestronglyMeasurable_kernel_mul _
      (continuous_sphereCoordinates_sub hU ξ)).indicator (hmeas ε))
    (.of_forall fun ε => .of_forall fun η => (norm_indicator_le_norm_self _ _).trans (hA1 η))
    ((integrable_norm_sub_rpow hn ξ).1.const_mul A) ?_
  filter_upwards [hae] with η hη
  have hd : 0 < ‖(η : 𝔼) - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hη (Subtype.ext h))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
  rw [Set.indicator_of_mem (show η ∈ {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖} from hε.2)]

/-- **The principal value of the constant**: `(2/a_n) ∫_{|η − ξ| > ε} (1 + ξη)/|ξ − η|ⁿ dS → 1` as
`ε → 0⁺`, `n ≥ 3`: the scalar part `½|ξ − η|^{2−n}` integrates to `½a_n` in the limit, the bivector
part to `0` for every `ε`. -/
theorem tendsto_two_smul_integral_indicator_kernel (hn : 3 ≤ n) (ξ : unitSphere n) :
    Tendsto (fun ε : ℝ => (2 : ℝ) • ∫ η, {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
        (fun η => 𝔈 (sphereCauchyKernel (𝔢 ξ) η)) η ∂sphereMeasure n) (𝓝[>] 0) (𝓝 (𝔈 1)) := by
  set σ := (sphereMeasure n).real Set.univ with hσdef
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  obtain ⟨hint, hval⟩ := integrable_norm_sub_rpow hn ξ
  have hval' : ∫ η, ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n) ∂sphereMeasure n = σ := hval
  have hae : ∀ᵐ η ∂sphereMeasure n, η ≠ ξ :=
    measure_eq_zero_iff_ae_notMem.1 (sphereMeasure_singleton (by omega) ξ)
  have hmeas : ∀ ε : ℝ, MeasurableSet {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖} := fun ε =>
    measurableSet_lt measurable_const
      ((continuous_subtype_val.sub continuous_const).norm.measurable)
  have hξ := ι_mul_ι_self_of_euclideanNormSq_eq_one (euclideanNormSq_euclideanSpaceEquiv ξ)
  -- the bivector part is bounded on the sphere
  have hWc : Continuous fun η : unitSphere n =>
      𝔈 (ιₙ (𝔢 ξ) * ιₙ (𝔢 η) + inner ℝ (ξ : 𝔼) η • 1) := by
    set L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
      ((𝔈).toLinearMap ∘ₗ LinearMap.mulLeft ℝ (ιₙ (𝔢 ξ)) ∘ₗ ιₙ ∘ₗ (𝔢).toLinearMap) with hL
    have h : (fun η : unitSphere n => 𝔈 (ιₙ (𝔢 ξ) * ιₙ (𝔢 η) + inner ℝ (ξ : 𝔼) η • 1)) =
        fun η : unitSphere n => L η + inner ℝ (ξ : 𝔼) η • 𝔈 1 := by
      funext η; simp [hL]
    rw [h]
    have hi : Continuous fun η : unitSphere n => inner ℝ (ξ : 𝔼) (η : 𝔼) :=
      continuous_const.inner continuous_subtype_val
    exact (L.continuous.comp continuous_subtype_val).add (hi.smul continuous_const)
  obtain ⟨Cw, hCw⟩ := isCompact_univ.exists_bound_of_continuousOn hWc.continuousOn
  have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw ξ (Set.mem_univ _))
  -- the decomposition on the truncated region, `ε > 0`
  have hdec : ∀ ε : ℝ, 0 < ε → ∀ η : unitSphere n,
      {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
          (fun η => 𝔈 (sphereCauchyKernel (𝔢 ξ) η)) η =
        ({η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
          (fun η => (2 * σ)⁻¹ * ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n)) η) • 𝔈 1 +
        {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator (fun η =>
          (fun d : ℝ => (σ * d ^ n)⁻¹) ‖(η : 𝔼) - ξ‖ •
            𝔈 (ιₙ (𝔢 ξ) * ιₙ (𝔢 η) + inner ℝ (ξ : 𝔼) η • 1)) η := fun ε hε η => by
    by_cases hη : η ∈ {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}
    · rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη, Set.indicator_of_mem hη]
      have hd : 0 < ‖(η : 𝔼) - ξ‖ := lt_trans hε hη
      have h2 : ‖(η : 𝔼) - ξ‖ ^ 2 = 1 - 2 * 1 * inner ℝ (η : 𝔼) ξ + 1 ^ 2 := by
        have := norm_sphere_sub_smul_sq η ξ 1
        rwa [one_smul] at this
      rw [real_inner_comm] at h2
      have hsplit : (1 : EuclideanCliffordAlgebra n) + ιₙ (𝔢 ξ) * ιₙ (𝔢 η) =
          ((1 / 2 : ℝ) * ‖(η : 𝔼) - ξ‖ ^ 2) • 1 +
            (ιₙ (𝔢 ξ) * ιₙ (𝔢 η) + inner ℝ (ξ : 𝔼) η • 1) := by
        rw [h2]; module
      rw [sphereCauchyKernel, ContinuousLinearEquiv.symm_apply_apply, norm_sub_rev, hsplit,
        smul_add, map_add, smul_smul, map_smul, map_smul, rpow_two_sub_nat_eq hd (by omega)]
      rw [← hσdef]
      congr 1
      congr 1
      have hdn : ‖(η : 𝔼) - ξ‖ ^ n = ‖(η : 𝔼) - ξ‖ ^ (n - 1) * ‖(η : 𝔼) - ξ‖ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hdn]
      field_simp
    · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem hη, Set.indicator_of_notMem hη,
        zero_smul, add_zero]
  have hint2 : ∀ ε : ℝ, 0 < ε → Integrable ({η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
      (fun η => (fun d : ℝ => (σ * d ^ n)⁻¹) ‖(η : 𝔼) - ξ‖ •
        𝔈 (ιₙ (𝔢 ξ) * ιₙ (𝔢 η) + inner ℝ (ξ : 𝔼) η • 1))) (sphereMeasure n) := fun ε hε => by
    refine Integrable.mono' (integrable_const ((σ * ε ^ n)⁻¹ * Cw)) ?_ (.of_forall fun η => ?_)
    · exact (((measurable_const.mul ((continuous_subtype_val.sub continuous_const).norm.measurable.pow_const
        n)).inv.smul hWc.measurable).aestronglyMeasurable).indicator (hmeas ε)
    · by_cases hη : η ∈ {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}
      · rw [Set.indicator_of_mem hη, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hη' : ε < ‖(η : 𝔼) - ξ‖ := hη
        refine mul_le_mul ?_ (hCw η (Set.mem_univ _)) (norm_nonneg _) (by positivity)
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hε.le hη'.le n) hσ.le)
      · rw [Set.indicator_of_notMem hη, norm_zero]; positivity
  have hint1 : ∀ ε : ℝ, Integrable (fun η => ({η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
      (fun η => (2 * σ)⁻¹ * ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n)) η) • 𝔈 1) (sphereMeasure n) :=
    fun ε => ((hint.const_mul (2 * σ)⁻¹).indicator (hmeas ε)).smul_const _
  have hI : ∀ ε : ℝ, 0 < ε → (2 : ℝ) • ∫ η, {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
      (fun η => 𝔈 (sphereCauchyKernel (𝔢 ξ) η)) η ∂sphereMeasure n =
      ((2 : ℝ) * ((2 * σ)⁻¹ * ∫ η, {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
        (fun η => ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n)) η ∂sphereMeasure n)) • 𝔈 1 := fun ε hε => by
    rw [integral_congr_ae (.of_forall (hdec ε hε)), integral_add (hint1 ε) (hint2 ε hε),
      integral_indicator_wedge_eq_zero ξ ε (fun d => (σ * d ^ n)⁻¹), add_zero, integral_smul_const, smul_smul]
    congr 2
    rw [← integral_const_mul]
    congr 1
    funext η
    by_cases hη : η ∈ {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}
    · rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη]
    · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem hη, mul_zero]
  have hlim : Tendsto (fun ε : ℝ => ∫ η, {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
      (fun η => ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n)) η ∂sphereMeasure n) (𝓝[>] 0) (𝓝 σ) := by
    rw [← hval']
    refine tendsto_integral_filter_of_dominated_convergence
      (fun η => ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n))
      (.of_forall fun ε => hint.aestronglyMeasurable.indicator (hmeas ε))
      (.of_forall fun ε => .of_forall fun η => (norm_indicator_le_norm_self _ _).trans
        (le_of_eq (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)))) hint ?_
    filter_upwards [hae] with η hη
    have hd : 0 < ‖(η : 𝔼) - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hη (Subtype.ext h))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
    rw [Set.indicator_of_mem (show η ∈ {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖} from hε.2)]
  have hlim2 : Tendsto (fun ε : ℝ => ((2 : ℝ) * ((2 * σ)⁻¹ * ∫ η,
      {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
        (fun η => ‖(η : 𝔼) - ξ‖ ^ ((2 : ℝ) - n)) η ∂sphereMeasure n)) • 𝔈 1) (𝓝[>] 0)
      (𝓝 (((2 : ℝ) * ((2 * σ)⁻¹ * σ)) • 𝔈 1)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.mul hlim)).smul tendsto_const_nhds)
  have hone : ((2 : ℝ) * ((2 * σ)⁻¹ * σ)) • 𝔈 (1 : EuclideanCliffordAlgebra n) = 𝔈 1 := by
    rw [show (2 : ℝ) * ((2 * σ)⁻¹ * σ) = 1 by field_simp, one_smul]
  rw [hone] at hlim2
  refine hlim2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hI ε hε).symm

/-! ## The Plemelj–Sokhotzki formulae -/

theorem integrable_indicator_kernel (hn : 3 ≤ n) (ξ : unitSphere n) {ε : ℝ} (hε : 0 < ε) :
    Integrable ({η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
      (fun η => 𝔈 (sphereCauchyKernel (𝔢 ξ) η))) (sphereMeasure n) := by
  set σ := (sphereMeasure n).real Set.univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  set L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    ((𝔈).toLinearMap ∘ₗ LinearMap.mulLeft ℝ (ιₙ (𝔢 ξ)) ∘ₗ ιₙ ∘ₗ (𝔢).toLinearMap) with hL
  have hW : Continuous fun η : unitSphere n => 𝔈 1 + L η :=
    continuous_const.add (L.continuous.comp continuous_subtype_val)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hW.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ξ (Set.mem_univ _))
  have hmeas : MeasurableSet {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖} :=
    measurableSet_lt measurable_const
      ((continuous_subtype_val.sub continuous_const).norm.measurable)
  have hm := aestronglyMeasurable_kernel_mul (𝔢 ξ) (A := fun _ => 1) continuous_const
  simp only [mul_one] at hm
  refine Integrable.mono' (integrable_const ((σ * ε ^ n)⁻¹ * C)) (hm.indicator hmeas)
    (.of_forall fun η => ?_)
  by_cases hη : η ∈ {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}
  · rw [Set.indicator_of_mem hη, sphereCauchyKernel, ContinuousLinearEquiv.symm_apply_apply,
      map_smul, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    have hη' : ε < ‖(η : 𝔼) - ξ‖ := hη
    have hval : 𝔈 (1 + ιₙ (𝔢 ξ) * ιₙ (𝔢 η)) = 𝔈 1 + L η := by simp [hL]
    rw [hval]
    exact mul_le_mul (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hε.le hη'.le n) hσ.le)) (hC η (Set.mem_univ _)) (norm_nonneg _)
      (by positivity)
  · rw [Set.indicator_of_notMem hη, norm_zero]; positivity

/-- The class of `ζ u` is the trace of `x ↦ x U(x)`. -/
theorem spherePositionL2_sphereSmoothL2 {U : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : CliffordSmooth U) (hU' : CliffordSmooth fun x => ιₙ x * U x) :
    spherePositionL2 n (sphereSmoothL2 hU) = sphereSmoothL2 hU' := by
  have h : sphereL2Clifford (spherePositionL2 n (sphereSmoothL2 hU)) =ᵐ[sphereMeasure n]
      sphereL2Clifford (sphereSmoothL2 hU') := by
    filter_upwards [sphereL2Clifford_spherePositionL2 (sphereSmoothL2 hU),
      sphereL2Clifford_sphereSmoothL2 hU, sphereL2Clifford_sphereSmoothL2 hU'] with η h1 h2 h3
    rw [h1, h2, h3]
  exact Lp.ext (h.mono fun η hη => (cliffordEuclideanCoord n).symm.injective hη)

theorem cliffordSmooth_ι : CliffordSmooth fun x : EuclideanPoint n => ιₙ x :=
  (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ιₙ)).contDiff

/-- **[BDeS09, (3.2)–(3.4)] (the Plemelj–Sokhotzki formulae)**, `n ≥ 3`: for `u` the trace of a
smooth `U`, the principal value `H[u](ξ) = (2/a_n) Pv ∫ (1 + ξζ)/|ξ − ζ|ⁿ u(ζ) dS(ζ)` exists at every
`ξ` of the sphere, the Cauchy integral tends to `½u(ξ) + ½H[u](ξ)` from the ball and to
`−½u(ξ) + ½H[u](ξ)` from outside, and `H[u]` represents the Hilbert transform of `u`. -/
theorem plemelj_sokhotzki (hn : 3 ≤ n) {U : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : CliffordSmooth U) (u : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hu : ∀ ζ, u ζ = 𝔈 (U (𝔢 ζ))) :
    ∃ Hu : unitSphere n → EuclideanCliffordAlgebra n,
      (∀ ξ : unitSphere n, Tendsto (fun ε : ℝ => 𝔈 ((2 : ℝ) • sphereIntegral fun ζ : unitSphere n =>
          {ζ : unitSphere n | ε < ‖(ζ : 𝔼) - ξ‖}.indicator (fun ζ =>
            (((sphereMeasure n).real Set.univ * ‖(ξ : 𝔼) - ζ‖ ^ n)⁻¹ •
              (1 + ιₙ (𝔢 ξ) * ιₙ (𝔢 ζ))) * U (𝔢 ζ)) ζ))
        (𝓝[>] 0) (𝓝 (𝔈 (Hu ξ)))) ∧
      (∀ ξ : unitSphere n, Tendsto (fun x => 𝔈 (cauchyTransform n (sphereContinuousL2 n u) x))
        (𝓝[{x | euclideanNorm x < 1}] (𝔢 ξ))
        (𝓝 (𝔈 ((1 / 2 : ℝ) • U (𝔢 ξ) + (1 / 2 : ℝ) • Hu ξ)))) ∧
      (∀ ξ : unitSphere n, Tendsto (fun x => 𝔈 (cauchyTransform n (sphereContinuousL2 n u) x))
        (𝓝[{x | 1 < euclideanNorm x}] (𝔢 ξ))
        (𝓝 (𝔈 (-((1 / 2 : ℝ) • U (𝔢 ξ)) + (1 / 2 : ℝ) • Hu ξ)))) ∧
      ∀ᵐ ξ ∂sphereMeasure n,
        sphereL2Clifford (sphereHilbert n (sphereContinuousL2 n u)) ξ = Hu ξ := by
  have hf : sphereContinuousL2 n u = sphereSmoothL2 hU := by
    rw [sphereSmoothL2]
    congr 1
    ext ζ
    simp [hu, sphereCoordinates_apply]
  rw [hf]
  set f := sphereSmoothL2 hU
  set J : unitSphere n → EuclideanCliffordAlgebra n := fun ξ =>
    sphereIntegral fun η => sphereCauchyKernel (𝔢 ξ) η * (U (𝔢 η) - U (𝔢 ξ)) with hJ
  obtain ⟨F, hFc, hFin, G, hG, hGf⟩ := exists_continuousOn_cauchyTransform hn hU
  have hξn : ∀ ξ : unitSphere n, euclideanNorm (𝔢 ξ) = 1 := fun ξ => by
    rw [euclideanNorm_euclideanSpaceEquiv]; exact norm_eq_of_mem_sphere ξ
  have hrn : ∀ (ξ : unitSphere n) {r : ℝ}, 0 < r →
      euclideanNorm (𝔢 (r • (ξ : 𝔼))) = r := fun ξ r hr => by
    rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
      Real.norm_of_nonneg hr.le]
  have hrsq : ∀ (ξ : unitSphere n) {r : ℝ}, 0 < r → r ≠ 1 →
      euclideanNormSq (𝔢 (r • (ξ : 𝔼))) ≠ 1 := fun ξ r hr hr1 h => by
    apply hr1
    have h2 := sq_euclideanNorm (𝔢 (r • (ξ : 𝔼)))
    rw [hrn ξ hr, h] at h2
    nlinarith
  -- the radial formula
  have hrad : ∀ (ξ : unitSphere n) {r : ℝ}, 0 < r → r ≠ 1 →
      cauchyTransform n f (𝔢 (r • (ξ : 𝔼))) =
        (sphereIntegral fun η => sphereCauchyKernel (𝔢 (r • (ξ : 𝔼))) η * (U (𝔢 η) - U (𝔢 ξ))) +
          sphereIntegral (sphereCauchyKernel (𝔢 (r • (ξ : 𝔼)))) * U (𝔢 ξ) :=
    fun ξ r hr hr1 => cauchyTransform_sphereSmoothL2_eq hU (hrsq ξ hr hr1) ξ
  have hJlim := fun ξ : unitSphere n => tendsto_sphereIntegral_kernel_mul_sub hn hU ξ
  -- the boundary value from inside
  have hFξ : ∀ ξ : unitSphere n, F (𝔢 ξ) = 𝔈 (J ξ + U (𝔢 ξ)) := fun ξ => by
    have hpath : Tendsto (fun r : ℝ => 𝔢 (r • (ξ : 𝔼))) (𝓝[<] 1)
        (𝓝[{x | euclideanNorm x ≤ 1}] (𝔢 ξ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun r : ℝ => 𝔢 (r • (ξ : 𝔼)) :=
          (𝔢).continuous.comp (continuous_id.smul continuous_const)
        have h := hc.tendsto 1
        simpa using h.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
        show euclideanNorm _ ≤ 1
        rw [hrn ξ hr.1]; exact hr.2.le
    have h1 := (hFc (𝔢 ξ) (by simp [hξn ξ])).tendsto.comp hpath
    have h2 : Tendsto (fun r : ℝ => F (𝔢 (r • (ξ : 𝔼)))) (𝓝[<] 1)
        (𝓝 (𝔈 (J ξ) + 𝔈 (U (𝔢 ξ)))) := by
      refine ((hJlim ξ).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds |>.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      rw [← hFin _ (by rw [hrn ξ hr.1]; exact hr.2), hrad ξ hr.1 hr.2.ne,
        sphereIntegral_sphereCauchyKernel_of_lt hn (by rw [hrn ξ hr.1]; exact hr.2), one_mul,
        map_add]
    rw [map_add]
    exact tendsto_nhds_unique h1 h2
  refine ⟨fun ξ => (2 : ℝ) • J ξ + U (𝔢 ξ), fun ξ => ?_, fun ξ => ?_, fun ξ => ?_, ?_⟩
  · -- the principal value
    set R : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
      (cliffordMulCoord n).flip (𝔈 (U (𝔢 ξ)))
    have hRa : ∀ a, R (𝔈 a) = 𝔈 (a * U (𝔢 ξ)) := fun a => by
      simp [R, cliffordMulCoord_apply]
    have hmeas : ∀ ε : ℝ, MeasurableSet {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖} := fun ε =>
      measurableSet_lt measurable_const
        ((continuous_subtype_val.sub continuous_const).norm.measurable)
    obtain ⟨A, hA0, hA⟩ := exists_norm_kernel_mul_sub_le hn hU ξ
    have hA1 := hA 1 ⟨by norm_num, by norm_num⟩
    simp only [one_smul] at hA1
    have hint1 : ∀ ε : ℝ, Integrable ({η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
        (fun η => 𝔈 (sphereCauchyKernel (𝔢 ξ) η * (U (𝔢 η) - U (𝔢 ξ))))) (sphereMeasure n) :=
      fun ε => Integrable.mono' ((integrable_norm_sub_rpow hn ξ).1.const_mul A)
        ((aestronglyMeasurable_kernel_mul _ (continuous_sphereCoordinates_sub hU ξ)).indicator
          (hmeas ε))
        (.of_forall fun η => (norm_indicator_le_norm_self _ _).trans (hA1 η))
    have hsplit : ∀ ε : ℝ, 0 < ε → 𝔈 ((2 : ℝ) • sphereIntegral fun ζ : unitSphere n =>
        {ζ : unitSphere n | ε < ‖(ζ : 𝔼) - ξ‖}.indicator (fun ζ =>
          (((sphereMeasure n).real Set.univ * ‖(ξ : 𝔼) - ζ‖ ^ n)⁻¹ •
            (1 + ιₙ (𝔢 ξ) * ιₙ (𝔢 ζ))) * U (𝔢 ζ)) ζ) =
        (2 : ℝ) • (∫ η, {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
          (fun η => 𝔈 (sphereCauchyKernel (𝔢 ξ) η * (U (𝔢 η) - U (𝔢 ξ)))) η ∂sphereMeasure n) +
        R ((2 : ℝ) • ∫ η, {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}.indicator
          (fun η => 𝔈 (sphereCauchyKernel (𝔢 ξ) η)) η ∂sphereMeasure n) := fun ε hε => by
      rw [map_smul, map_smul, euclideanCliffordCoordinateEquiv_sphereIntegral,
        ← R.integral_comp_comm (integrable_indicator_kernel hn ξ hε), ← smul_add,
        ← integral_add (hint1 ε) (R.integrable_comp (integrable_indicator_kernel hn ξ hε))]
      congr 1
      refine integral_congr_ae (.of_forall fun η => ?_)
      by_cases hη : η ∈ {η : unitSphere n | ε < ‖(η : 𝔼) - ξ‖}
      · simp only [sphereCoordinates_apply, Set.indicator_of_mem hη, hRa]
        rw [← map_add, sphereCauchyKernel, ContinuousLinearEquiv.symm_apply_apply, mul_sub,
          sub_add_cancel]
      · simp only [sphereCoordinates_apply, Set.indicator_of_notMem hη, map_zero, add_zero]
    have hlim := ((tendsto_integral_indicator_kernel_mul_sub hn hU ξ).const_smul (2 : ℝ)).add
      ((R.continuous.tendsto _).comp (tendsto_two_smul_integral_indicator_kernel hn ξ))
    have hval : (2 : ℝ) • (∫ η, 𝔈 (sphereCauchyKernel (𝔢 ξ) η * (U (𝔢 η) - U (𝔢 ξ)))
        ∂sphereMeasure n) + R (𝔈 1) = 𝔈 ((2 : ℝ) • J ξ + U (𝔢 ξ)) := by
      rw [hRa, one_mul, map_add, map_smul, hJ]
      simp only [euclideanCliffordCoordinateEquiv_sphereIntegral, sphereCoordinates_apply]
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hsplit ε hε).symm
  · -- from inside
    have hval : 𝔈 ((1 / 2 : ℝ) • U (𝔢 ξ) + (1 / 2 : ℝ) • ((2 : ℝ) • J ξ + U (𝔢 ξ))) =
        F (𝔢 ξ) := by
      rw [hFξ]; congr 1; module
    rw [hval]
    refine ((hFc (𝔢 ξ) (by simp [hξn ξ])).mono fun x (hx : euclideanNorm x < 1) =>
      show euclideanNorm x ≤ 1 from hx.le).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hFin x hx).symm
  · -- from outside, through the inversion
    have hU' : CliffordSmooth fun x => ιₙ x * U x := cliffordSmooth_ι.mul hU
    obtain ⟨F', hF'c, hF'in, -⟩ := exists_continuousOn_cauchyTransform hn hU'
    have hΩ := spherePositionL2_sphereSmoothL2 hU hU'
    set L : EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
      LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ιₙ) with hL
    have hLa : ∀ x, L x = 𝔈 (ιₙ x) := fun x => by simp [hL]
    set Φ : EuclideanPoint n → EuclideanCliffordCoordinates n := fun x =>
      (euclideanNorm x ^ n)⁻¹ • cliffordMulCoord n (L x) (F' ((euclideanNormSq x)⁻¹ • x))
    have hξsq : euclideanNormSq (𝔢 ξ) = 1 := euclideanNormSq_euclideanSpaceEquiv ξ
    have hinv : Tendsto (fun x : EuclideanPoint n => (euclideanNormSq x)⁻¹ • x)
        (𝓝[{x | 1 < euclideanNorm x}] (𝔢 ξ)) (𝓝[{x | euclideanNorm x ≤ 1}] (𝔢 ξ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun x : EuclideanPoint n => (euclideanNormSq x)⁻¹ • x) (𝔢 ξ) :=
          (((show Continuous fun x : EuclideanPoint n => euclideanNormSq x by
            unfold euclideanNormSq; fun_prop).continuousAt).inv₀ (by rw [hξsq]; norm_num)).smul
            continuousAt_id
        have h := hc.tendsto
        rw [hξsq, inv_one, one_smul] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < euclideanNorm x)
        show euclideanNorm _ ≤ 1
        have hs : 1 < euclideanNormSq x := by
          rw [← sq_euclideanNorm]; nlinarith
        rw [euclideanNorm, euclideanNormSq_normSq_inv_smul]
        exact (Real.sqrt_le_sqrt (inv_lt_one_of_one_lt₀ hs).le).trans_eq Real.sqrt_one
    have hΦlim : Tendsto Φ (𝓝[{x | 1 < euclideanNorm x}] (𝔢 ξ))
        (𝓝 (cliffordMulCoord n (L (𝔢 ξ)) (F' (𝔢 ξ)))) := by
      have h1 : Tendsto (fun x : EuclideanPoint n => (euclideanNorm x ^ n)⁻¹)
          (𝓝[{x | 1 < euclideanNorm x}] (𝔢 ξ)) (𝓝 1) := by
        have hc : ContinuousAt (fun x : EuclideanPoint n => (euclideanNorm x ^ n)⁻¹) (𝔢 ξ) :=
          (continuous_euclideanNorm.continuousAt.pow n).inv₀ (by simp [hξn ξ])
        have h := hc.tendsto
        rw [hξn ξ, one_pow, inv_one] at h
        exact h.mono_left nhdsWithin_le_nhds
      have h2 := (hF'c (𝔢 ξ) (by simp [hξn ξ])).tendsto.comp hinv
      have h3 := (L.continuous.tendsto (𝔢 ξ)).mono_left
        (nhdsWithin_le_nhds (s := {x | 1 < euclideanNorm x}))
      have h := h1.smul ((cliffordMulCoord n).continuous₂.tendsto _ |>.comp (h3.prodMk_nhds h2))
      rw [one_smul] at h
      exact h
    have hev : ∀ᶠ x in 𝓝[{x | 1 < euclideanNorm x}] (𝔢 ξ),
        𝔈 (cauchyTransform n f x) = Φ x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < euclideanNorm x)
      have hs : 1 < euclideanNormSq x := by
        rw [← sq_euclideanNorm]; nlinarith
      have hx0 : x ≠ 0 := fun h => by
        have : euclideanNorm x = 0 := by rw [h]; simp [euclideanNorm, euclideanNormSq]
        linarith
      have hin : euclideanNorm ((euclideanNormSq x)⁻¹ • x) < 1 := by
        rw [euclideanNorm, euclideanNormSq_normSq_inv_smul, Real.sqrt_lt' one_pos, one_pow]
        exact inv_lt_one_of_one_lt₀ hs
      rw [cauchyTransform_eq_inversion (by omega) f hx0 hs.ne', map_smul, ← cliffordMulCoord_apply,
        ← hLa, hΩ, hF'in _ hin]
    have hlimΦ := hΦlim.congr' (hev.mono fun x h => h.symm)
    -- the radial limit identifies the value
    have hpath : Tendsto (fun r : ℝ => 𝔢 (r • (ξ : 𝔼))) (𝓝[>] 1)
        (𝓝[{x | 1 < euclideanNorm x}] (𝔢 ξ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun r : ℝ => 𝔢 (r • (ξ : 𝔼)) :=
          (𝔢).continuous.comp (continuous_id.smul continuous_const)
        have h := hc.tendsto 1
        simpa using h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
        show 1 < euclideanNorm _
        rw [hrn ξ (by linarith)]; exact hr
    have h2 : Tendsto (fun r : ℝ => 𝔈 (cauchyTransform n f (𝔢 (r • (ξ : 𝔼))))) (𝓝[>] 1)
        (𝓝 (𝔈 (J ξ))) := by
      refine ((hJlim ξ).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      rw [hrad ξ (by linarith) hr.ne',
        sphereIntegral_sphereCauchyKernel_of_gt hn (by rw [hrn ξ (by linarith)]; exact hr),
        zero_mul, add_zero]
    have hval : 𝔈 (-((1 / 2 : ℝ) • U (𝔢 ξ)) + (1 / 2 : ℝ) • ((2 : ℝ) • J ξ + U (𝔢 ξ))) =
        cliffordMulCoord n (L (𝔢 ξ)) (F' (𝔢 ξ)) := by
      rw [tendsto_nhds_unique (hlimΦ.comp hpath) h2]
      congr 1; module
    rw [hval]
    exact hlimΦ
  · -- the class
    have hH : sphereHilbert n f = (2 : ℝ) • sphereContinuousL2 n G - f := by
      rw [hGf, sphereHilbert_apply,
        eq_sub_of_add_eq' (hardyProjection_add_hardyOuterProjection f)]
      module
    rw [hH]
    filter_upwards [Lp.coeFn_sub ((2 : ℝ) • sphereContinuousL2 n G) f,
      Lp.coeFn_smul (2 : ℝ) (sphereContinuousL2 n G), sphereL2Clifford_sphereContinuousL2 G,
      sphereL2Clifford_sphereSmoothL2 hU] with η h1 h2 h3 h4
    have h5 : sphereL2Clifford ((2 : ℝ) • sphereContinuousL2 n G - f) η =
        (2 : ℝ) • sphereL2Clifford (sphereContinuousL2 n G) η - sphereL2Clifford f η := by
      simp only [sphereL2Clifford, h1, h2, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
    rw [h5, h3, h4, hG, hFξ, LinearEquiv.symm_apply_apply]
    module

end CliffordAnalysis

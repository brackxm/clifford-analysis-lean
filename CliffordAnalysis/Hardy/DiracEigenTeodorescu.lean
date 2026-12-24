/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceEigenPompeiu

/-!
# The Teodorescu transform of `D + ν`

For real `ν` and `g` the singular solution of the radial Helmholtz equation on `(0, ∞)`
(`ClassicalAnalysis.exists_radial_singular_global`), the kernel `K_ν(z) = (g'(r)/r) z − ν g(r)`
(`eigenKernel`) satisfies `D K_ν = −ν K_ν` off the origin and `K_ν ≈ σ E` at the origin, so
`(D + ν) K_ν = σ δ`. For a density `v` with bounded support, bounded, integrable, and of class `C¹`
near a point `x₀`, the transform `V(x) = ∫ K_ν(x − y) v(y) dy` satisfies

`D V(x₀) = −ν V(x₀) + σ v(x₀)` (`smoothDirac_eigenTransform`).

Near `x₀` a cutoff splits `v`: the part `w` of class `C¹` with compact support is differentiated
through mathlib's convolution (`HasCompactSupport.hasFDerivAt_convolution_right`), and
`Σᵢ eᵢ ∫ K_ν(x₀ − y) ∂ᵢ w(y) dy = −ν ∫ K_ν(x₀ − y) w(y) dy + σ w(x₀)`
(`integral_sum_eigenKernel_smoothPartial`) is Stokes' theorem between two spheres for `1` and
`K_ν(x₀ − ·) w` (`ballFluxMul_eq_integral_diff_add`), the flux through the small sphere tending to
`−σ w(x₀)`; the part vanishing near `x₀` is differentiated under the integral sign.

For a bounded open `Ω` and `u` of class `C¹` on `Ω`, bounded and continuous there, this gives the
Teodorescu inversion `(D + ν) ∫_Ω K_ν(x − y) u(y) dy = σ u(x)` in `Ω` and `0` off `closure Ω`
(`smoothDirac_eigenTeodorescu`, `smoothDirac_eigenTeodorescu_of_notMem`), Proposition 3 of
[ABBDeSS12b] in the Euclidean form.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Convolution

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝕏" => EuclideanPoint (n + 1)
local notation "ℜ" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔠" => EuclideanCliffordCoordinates (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "σₙ" => MeasureTheory.Measure.real (sphereMeasure (n + 1)) univ

/-! ## The Dirac operator through a derivative -/

/-- `D f(x) = Σᵢ eᵢ (L eᵢ)` for `L` the derivative of the coordinates of `f` at `x`. -/
private theorem smoothDirac_eq_sum_of_hasFDerivAt {f : 𝕏 → ℜ} {L : 𝕏 →L[ℝ] 𝔠} {x : 𝕏}
    (h : HasFDerivAt (cliffordCoordinates f) L x) :
    smoothDirac f x = ∑ i, ιₙ (standardBasisVector i) * (𝔈).symm (L (Pi.single i 1)) := by
  simp only [smoothDirac]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_eq_fderiv i h.differentiableAt, smul_eq_mul]
  change _ * (𝔈).symm (fderiv ℝ (cliffordCoordinates f) x _) = _
  rw [h.fderiv]

theorem eigenKernel_neg (μ : ℝ) (g g' : ℝ → ℝ) (z : 𝕏) :
    eigenKernel μ g g' (-z) = -eigenKernel (-μ) g g' z := by
  rw [eigenKernel_eq, eigenKernel_eq, euclideanNorm_neg, map_neg]
  simp only [smul_neg, neg_mul, neg_smul, neg_sub]
  abel

/-- `ω K_ν(−ρω) = g'(ρ) − ν g(ρ) ω` on the unit sphere. -/
private theorem ι_mul_eigenKernel_neg_smul {ν ρ : ℝ} (hρ : 0 < ρ) (g g' : ℝ → ℝ) (u : unitSphere (n + 1)) :
    ιₙ (𝔢 u) * eigenKernel ν g g' (-(ρ • 𝔢 u)) = g' ρ • 1 - (ν * g ρ) • ιₙ (𝔢 u) := by
  have hu : euclideanNormSq (𝔢 u) = 1 := by
    rw [← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv, norm_eq_of_mem_sphere u, one_pow]
  rw [eigenKernel_neg, eigenKernel_smul hρ, mul_neg, mul_sub, mul_smul_comm, ι_mul_ι_self, hu,
    mul_smul_comm, mul_one]
  simp only [neg_mul, neg_smul, one_smul, smul_neg]
  abel

/-! ## The averages over small spheres -/

/-- For `f` continuous near `t`, `a ρ ∫ f(t + ρω) + b ρ ∫ ω f(t + ρω) → α σ f(t)` when `a → α`,
`b → 0`. -/
private theorem tendsto_sphere_average {t : 𝕏} {f : 𝕏 → ℜ} {U : Set 𝕏} (hU : IsOpen U) (ht : t ∈ U)
    (hfc : ContinuousOn (cliffordCoordinates f) U) {a b : ℝ → ℝ} {α : ℝ}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 α)) (hb : Tendsto b (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ => a ρ • (∫ u, cliffordCoordinates f (t + ρ • 𝔢 u) ∂sphereMeasure (n + 1)) +
        b ρ • ∫ u, 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u)) ∂sphereMeasure (n + 1)) (𝓝[>] 0)
      (𝓝 (α • σₙ • cliffordCoordinates f t)) := by
  obtain ⟨ρ₀, hρ₀0, hBt⟩ := exists_euclideanClosedBall_subset hU ht
  obtain ⟨C, hC⟩ := (isCompact_euclideanClosedBall t ρ₀).exists_bound_of_continuousOn
    (hfc.mono hBt)
  have hpt : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u : unitSphere (n + 1), t + ρ • 𝔢 u ∈ euclideanClosedBall t ρ₀ :=
    fun ρ h0 h1 u => by
      show euclideanNorm (t + ρ • 𝔢 u - t) ≤ ρ₀
      rw [euclideanNorm_sphere_point h0]; exact h1
  have hcont : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ →
      Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (t + ρ • 𝔢 u) := by
    intro ρ h0 h1
    have hv : Continuous fun u : unitSphere (n + 1) => 𝔢 u := (𝔢).continuous.comp continuous_subtype_val
    exact (hfc.mono hBt).comp_continuous (continuous_const.add (hv.const_smul ρ))
      fun u => hpt ρ h0 h1 u
  have hAlim : Tendsto (fun ρ : ℝ => ∫ u, cliffordCoordinates f (t + ρ • 𝔢 u) ∂sphereMeasure (n + 1))
      (𝓝[>] 0) (𝓝 (σₙ • cliffordCoordinates f t)) := by
    rw [← integral_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
      exact (hcont ρ hρ.1.le hρ.2).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
      exact .of_forall fun u => hC _ (hpt ρ hρ.1.le hρ.2 u)
    · refine .of_forall fun u => ?_
      have htc : ContinuousAt (cliffordCoordinates f) t := hfc.continuousAt (hU.mem_nhds ht)
      have hpath : Tendsto (fun ρ : ℝ => t + ρ • 𝔢 u) (𝓝[>] 0) (𝓝 t) := by
        have : Tendsto (fun ρ : ℝ => t + ρ • 𝔢 u) (𝓝 0) (𝓝 (t + (0 : ℝ) • 𝔢 u)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact htc.tendsto.comp hpath
  have hBb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (Norm.norm ∘ fun ρ : ℝ =>
      ∫ u, 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u)) ∂sphereMeasure (n + 1)) := by
    refine ⟨‖𝕄‖ * ‖cliffordVectorCoord (n + 1)‖ * C * σₙ, ?_⟩
    rw [eventually_map]
    filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
    refine norm_integral_le_of_norm_le_const (.of_forall fun u => ?_)
    have hu : ‖𝔢 u‖ ≤ 1 := (norm_le_euclideanNorm _).trans
      (by rw [euclideanNorm_euclideanSpaceEquiv, norm_eq_of_mem_sphere u])
    have h1 : 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u)) = 𝕄
        (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (t + ρ • 𝔢 u)) := by
      simp [cliffordVectorCoord_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
    rw [h1]
    calc ‖𝕄 (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (t + ρ • 𝔢 u))‖
        ≤ ‖𝕄‖ * ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ * ‖cliffordCoordinates f (t + ρ • 𝔢 u)‖ :=
          (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * (‖cliffordVectorCoord (n + 1)‖ * 1) * C := by
          gcongr
          · exact (cliffordVectorCoord (n + 1)).le_opNorm_of_le hu
          · exact hC _ (hpt ρ hρ.1.le hρ.2 u)
      _ = _ := by ring
  have h2 := hb.zero_smul_isBoundedUnder_le hBb
  simpa using (ha.smul hAlim).add h2

/-- **The flux of `1`, `K_ν(t − ·) w` through `|y − t| = ρ`**:
`ρⁿ g'(ρ) ∫ w(t + ρω) − ν ρⁿ g(ρ) ∫ ω w(t + ρω)`. -/
private theorem ballFluxMul_one_eigenKernel_sub {ν ρ : ℝ} (hρ : 0 < ρ) (g g' : ℝ → ℝ) (t : 𝕏)
    {w : 𝕏 → ℜ} (hc : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates w (t + ρ • 𝔢 u)) :
    ballFluxMul t ρ (fun _ => 1) (fun y => eigenKernel ν g g' (t - y) * w y) =
      (ρ ^ n * g' ρ) • (∫ u, cliffordCoordinates w (t + ρ • 𝔢 u) ∂sphereMeasure (n + 1)) +
        (-(ν * (ρ ^ n * g ρ))) • ∫ u, 𝔈 (ιₙ (𝔢 u) * w (t + ρ • 𝔢 u)) ∂sphereMeasure (n + 1) := by
  have hc2 : Continuous fun u : unitSphere (n + 1) => 𝔈 (ιₙ (𝔢 u) * w (t + ρ • 𝔢 u)) := by
    have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
      (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
    have h := ((𝕄).continuous.comp hv).clm_apply hc
    convert h using 1
    funext u
    simp [cliffordVectorCoord_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
  have hi1 : Integrable (fun u : unitSphere (n + 1) =>
      (ρ ^ n * g' ρ) • cliffordCoordinates w (t + ρ • 𝔢 u)) (sphereMeasure (n + 1)) :=
    (hc.const_smul (ρ ^ n * g' ρ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun u : unitSphere (n + 1) =>
      (-(ν * (ρ ^ n * g ρ))) • 𝔈 (ιₙ (𝔢 u) * w (t + ρ • 𝔢 u))) (sphereMeasure (n + 1)) :=
    (hc2.const_smul (-(ν * (ρ ^ n * g ρ)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_smul, ← integral_smul, ← integral_add hi1 hi2, ballFluxMul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  simp only [cliffordCoordinates_apply, one_mul, sub_add_cancel_left]
  rw [← mul_assoc, ι_mul_eigenKernel_neg_smul hρ, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul]
  module

/-! ## Calculus -/

private theorem cliffordMulCoord_eq (a b : 𝔠) : 𝕄 a b = 𝔈 ((𝔈).symm a * (𝔈).symm b) := by
  rw [← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **The product rule** for `D`: `D (A B) = Σᵢ eᵢ (∂ᵢA B + A ∂ᵢB)`. -/
private theorem smoothDirac_mul_apply {A B : 𝕏 → ℜ} {y : 𝕏}
    (hA : DifferentiableAt ℝ (cliffordCoordinates A) y)
    (hB : DifferentiableAt ℝ (cliffordCoordinates B) y) :
    smoothDirac (fun y => A y * B y) y =
      ∑ i, ιₙ (standardBasisVector i) * (smoothPartial i A y * B y + A y * smoothPartial i B y) := by
  have h := (𝕄).hasFDerivAt_of_bilinear hA.hasFDerivAt hB.hasFDerivAt
  rw [← cliffordCoordinates_mul_eq] at h
  rw [smoothDirac_eq_sum_of_hasFDerivAt h]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [smoothPartial_eq_fderiv i hA, smoothPartial_eq_fderiv i hB]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    map_add, cliffordMulCoord_eq, LinearEquiv.symm_apply_apply, cliffordCoordinates_apply]
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, cliffordMulCoord_eq,
    LinearEquiv.symm_apply_apply]
  exact add_comm _ _

private theorem smoothPartial_comp_const_sub_apply {f : 𝕏 → ℜ} {t y : 𝕏}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (t - y)) (i : Fin (n + 1)) :
    smoothPartial i (fun y => f (t - y)) y = -smoothPartial i f (t - y) := by
  have h : HasFDerivAt (cliffordCoordinates fun y => f (t - y))
      ((fderiv ℝ (cliffordCoordinates f) (t - y)).comp (-ContinuousLinearMap.id ℝ 𝕏)) y :=
    hf.hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub t)
  rw [smoothPartial_eq_fderiv i h.differentiableAt, smoothPartial_eq_fderiv i hf]
  change (𝔈).symm (fderiv ℝ (cliffordCoordinates fun y => f (t - y)) y _) = -(𝔈).symm
    (fderiv ℝ (cliffordCoordinates f) (t - y) _)
  rw [h.fderiv]
  simp [map_neg]

/-! ## The flux identity -/

section Flux

variable {ν : ℝ} {g g' : ℝ → ℝ}

private theorem differentiableAt_eigenKernel
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - ν ^ 2 * g r) r)
    {z : 𝕏} (hz : z ≠ 0) :
    DifferentiableAt ℝ (cliffordCoordinates (eigenKernel (n := n) ν g g')) z :=
  (cliffordContDiffOn_eigenKernel_ne hd).differentiableAt isOpen_ne hz

/-- `D [K_ν(t − ·) w] = ν K_ν(t − ·) w + Σᵢ eᵢ K_ν(t − ·) ∂ᵢ w` off `t`. -/
private theorem smoothDirac_eigenKernel_const_sub_mul
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - ν ^ 2 * g r) r)
    {t y : 𝕏} (hy : y ≠ t) {w : 𝕏 → ℜ} (hw : DifferentiableAt ℝ (cliffordCoordinates w) y) :
    smoothDirac (fun y => eigenKernel ν g g' (t - y) * w y) y =
      ν • (eigenKernel ν g g' (t - y) * w y) +
        ∑ i, ιₙ (standardBasisVector i) * (eigenKernel ν g g' (t - y) * smoothPartial i w y) := by
  have hz : t - y ≠ 0 := sub_ne_zero.2 hy.symm
  have hk := differentiableAt_eigenKernel hd hz
  have hk' : DifferentiableAt ℝ (cliffordCoordinates fun y => eigenKernel ν g g' (t - y)) y := by
    have : cliffordCoordinates (fun y => eigenKernel ν g g' (t - y)) =
        fun y => cliffordCoordinates (eigenKernel ν g g') (t - y) := rfl
    rw [this]
    exact hk.comp y ((differentiableAt_const t).sub differentiableAt_id)
  have hr := hd (euclideanNorm (t - y)) (euclideanNorm_pos_of_ne_zero hz)
  have hD := smoothDirac_eigenKernel hz hr.1 hr.2 hk
  rw [smoothDirac_mul_apply hk' hw]
  simp only [smoothPartial_comp_const_sub_apply hk, mul_add, Finset.sum_add_distrib]
  congr 1
  have hD' : ∑ i, ιₙ (standardBasisVector i) * smoothPartial i (eigenKernel ν g g') (t - y) =
      -(ν • eigenKernel ν g g' (t - y)) := by
    rw [← hD]; simp only [smoothDirac, smul_eq_mul]
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul, hD',
    neg_neg, smul_mul_assoc]

private theorem cliffordContDiffOn_eigenKernel_const_sub_mul
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - ν ^ 2 * g r) r)
    (t : 𝕏) {U : Set 𝕏} {w : 𝕏 → ℜ} (hw : CliffordContDiffOn 1 w U) :
    CliffordContDiffOn 1 (fun y => eigenKernel ν g g' (t - y) * w y) (U \ {t}) := by
  have hK0 : ContDiffOn ℝ 1 (cliffordCoordinates (eigenKernel (n := n) ν g g')) {z | z ≠ 0} :=
    cliffordContDiffOn_eigenKernel_ne hd
  have hK : ContDiffOn ℝ 1 (fun y => cliffordCoordinates (eigenKernel ν g g') (t - y))
      (U \ {t}) :=
    hK0.comp ((contDiff_const.sub contDiff_id).contDiffOn) fun y hy => sub_ne_zero.2 (Ne.symm hy.2)
  have hW : ContDiffOn ℝ 1 (cliffordCoordinates w) (U \ {t}) :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates w) U from hw).mono sdiff_subset
  have h := (𝕄).isBoundedBilinearMap.contDiff.comp_contDiffOn (hK.prodMk hW)
  unfold CliffordContDiffOn
  rw [cliffordCoordinates_mul_eq]
  exact h

/-- `K_ν(t − ·) F`, left-multiplied by a constant, is integrable on bounded sets. -/
private theorem integrableOn_eigenKernel_const_sub_mul
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - ν ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) (t : 𝕏) {S : Set 𝕏}
    (hS : MeasurableSet S) {L : ℝ} (hSb : ∀ y ∈ S, euclideanNorm (y - t) ≤ L) {F : 𝕏 → ℜ}
    (hF : AEStronglyMeasurable (cliffordCoordinates F) (volume.restrict S)) {M : ℝ}
    (hFb : ∀ y ∈ S, ‖𝔈 (F y)‖ ≤ M) (A : ℜ) : IntegrableOn (fun y => 𝔈 (A * (eigenKernel ν g g' (t - y) * F y))) S := by
  have hd' : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧
      HasDerivAt g' (-(n / r) * g' r - (-ν) ^ 2 * g r) r := fun r hr => by
    rw [neg_sq]; exact hd r hr
  have h := integrableOn_eigenKernel_sub_mul (μ := -ν) hd' hlim' hlim t hS hSb hF hFb
  refine ((𝕄 (𝔈 (-A))).integrable_comp h).congr (.of_forall fun y => ?_)
  dsimp only
  rw [cliffordMulCoord_apply, show t - y = -(y - t) by abel, eigenKernel_neg]
  simp only [neg_mul, mul_neg]

/-- **The flux identity** `Σᵢ eᵢ ∫ K_ν(t − y) ∂ᵢ w(y) dy = −ν ∫ K_ν(t − y) w(y) dy + σ w(t)` for
`w` of class `C¹` with compact support: Stokes' theorem between `|y − t| = R` (where `w` vanishes)
and `|y − t| = ρ → 0` for `1`, `K_ν(t − ·) w`. -/
theorem integral_sum_eigenKernel_smoothPartial
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - ν ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) (t : 𝕏) {w : 𝕏 → ℜ}
    (hw : CliffordContDiffOn 1 w univ) (hws : HasCompactSupport w) :
    ∫ y, ∑ i, 𝔈 (ιₙ (standardBasisVector i) * (eigenKernel ν g g' (t - y) * smoothPartial i w y)) =
      -ν • (∫ y, 𝔈 (eigenKernel ν g g' (t - y) * w y)) + σₙ • 𝔈 (w t) := by
  have hwc : ContDiff ℝ 1 (cliffordCoordinates w) := contDiffOn_univ.1 hw
  have hwd : ∀ y, DifferentiableAt ℝ (cliffordCoordinates w) y := fun y =>
    hwc.differentiable one_ne_zero y
  obtain ⟨L₀, hL₀⟩ := (hws.isCompact.image (f := fun y : 𝕏 => euclideanNorm (y - t))
    (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))).isBounded.bddAbove
  set L := max L₀ 0
  set R := L + 1
  have hR : 0 < R := by positivity
  have hw0 : ∀ y, L < euclideanNorm (y - t) → w y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hL₀ ⟨y, h, rfl⟩; simp only at this; linarith [le_max_left L₀ 0]
  have hOpen : IsOpen {z : 𝕏 | L < euclideanNorm (z - t)} :=
    isOpen_lt continuous_const (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
  have hpw0 : ∀ y i, L < euclideanNorm (y - t) → smoothPartial i w y = 0 := fun y i hy => by
    have hev : w =ᶠ[𝓝 y] fun _ => 0 := Filter.eventually_of_mem (hOpen.mem_nhds hy) hw0
    rw [smoothPartial_congr_of_eventuallyEq i hev, smoothPartial_const]
  -- the pieces
  set P : 𝕏 → 𝔠 := fun y => 𝔈 (eigenKernel ν g g' (t - y) * w y) with hP
  set Q : 𝕏 → 𝔠 := fun y => ∑ i, 𝔈 (ιₙ (standardBasisVector i) *
    (eigenKernel ν g g' (t - y) * smoothPartial i w y)) with hQ
  have hBc : IsCompact (euclideanClosedBall t R) := isCompact_euclideanClosedBall t R
  have hball : ∀ y ∈ euclideanBall t R, euclideanNorm (y - t) ≤ R := fun y hy => le_of_lt hy
  have hwC : ContinuousOn (cliffordCoordinates w) (euclideanBall t R) := hwc.continuous.continuousOn
  obtain ⟨Mw, hMw⟩ := hBc.exists_bound_of_continuousOn hwc.continuous.continuousOn
  have hpC : ∀ i, Continuous (cliffordCoordinates (smoothPartial i w)) := fun i => by
    have : cliffordCoordinates (smoothPartial i w) =
        fun y => fderiv ℝ (cliffordCoordinates w) y (standardBasisVector i) :=
      funext fun y => cliffordCoordinates_smoothPartial_apply i w y (hwd y)
    rw [this]
    exact (hwc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hPi : IntegrableOn P (euclideanBall t R) := by
    have := integrableOn_eigenKernel_const_sub_mul hd hlim' hlim t (measurableSet_euclideanBall t R)
      hball (hwC.aestronglyMeasurable (measurableSet_euclideanBall t R)) (M := Mw) (fun y hy => by
        simpa [cliffordCoordinates_apply] using
          hMw y (euclideanBall_subset_euclideanClosedBall _ _ hy)) 1
    simpa only [one_mul] using this
  have hQi : IntegrableOn Q (euclideanBall t R) := by
    refine integrable_finsetSum _ fun i _ => ?_
    obtain ⟨Mi, hMi⟩ := hBc.exists_bound_of_continuousOn (hpC i).continuousOn
    exact integrableOn_eigenKernel_const_sub_mul hd hlim' hlim t (measurableSet_euclideanBall t R)
      hball ((hpC i).continuousOn.aestronglyMeasurable (measurableSet_euclideanBall t R)) (M := Mi) (fun y hy => by
        simpa [cliffordCoordinates_apply] using
          hMi y (euclideanBall_subset_euclideanClosedBall _ _ hy)) _
  set H : 𝕏 → 𝔠 := fun y => ν • P y + Q y with hH
  have hHi : IntegrableOn H (euclideanBall t R) := (hPi.smul ν).add hQi
  -- outside the ball everything vanishes
  have hout : ∀ y, y ∉ euclideanBall t R → P y = 0 ∧ Q y = 0 := fun y hy => by
    have hy' : L < euclideanNorm (y - t) := by
      have : R ≤ euclideanNorm (y - t) := not_lt.1 hy
      linarith
    refine ⟨by simp [hP, hw0 y hy'], ?_⟩
    simp [hQ, hpw0 y _ hy']
  have hPint : Integrable P := (integrableOn_iff_integrable_of_support_subset fun y hy => by
    by_contra h; exact hy (hout y h).1).1 hPi
  have hQint : Integrable Q := (integrableOn_iff_integrable_of_support_subset fun y hy => by
    by_contra h; exact hy (hout y h).2).1 hQi
  -- the Stokes identity on the shells
  set F : 𝕏 → ℜ := fun y => eigenKernel ν g g' (t - y) * w y
  have hFc : CliffordContDiffOn 1 F (univ \ {t}) :=
    cliffordContDiffOn_eigenKernel_const_sub_mul hd t hw
  have h1c : CliffordContDiffOn 1 (fun _ : 𝕏 => (1 : ℜ)) (univ \ {t}) := contDiffOn_const
  have hstokes : ∀ y, y ≠ t → cliffordCoordinates (fun y => smoothRightDirac (fun _ => (1 : ℜ)) y *
      F y + 1 * smoothDirac F y) y = H y := fun y hy => by
    rw [cliffordCoordinates_apply]
    simp only [smoothRightDirac, smoothPartial_const, zero_mul, Finset.sum_const_zero, one_mul,
      zero_add, F]
    rw [smoothDirac_eigenKernel_const_sub_mul hd hy (hwd y), map_add, map_smul, map_sum]
  have hzero : ballFluxMul t R (fun _ => 1) F = 0 := by
    have hc : ballFluxMul t R (fun _ => 1) F = ballFluxMul t R (fun _ => 1) (fun _ => 0) :=
      ballFluxMul_congr fun u => ⟨rfl, by
        simp only [F]
        rw [hw0 _ (by rw [euclideanNorm_sphere_point hR.le]; linarith), mul_zero]⟩
    rw [hc]
    simp [ballFluxMul, cliffordCoordinates_apply]
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (0 : 𝔠) =
      ((∫ y in euclideanBall t R, H y) - ∫ y in euclideanBall t ρ, (euclideanBall t R).indicator H y) +
        ((ρ ^ n * g' ρ) • (∫ u, cliffordCoordinates w (t + ρ • 𝔢 u) ∂sphereMeasure (n + 1)) +
          (-(ν * (ρ ^ n * g ρ))) • ∫ u, 𝔈 (ιₙ (𝔢 u) * w (t + ρ • 𝔢 u)) ∂sphereMeasure (n + 1)) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
    have hin : euclideanClosedBall t ρ ⊆ euclideanBall t R := fun y hy =>
      show euclideanNorm (y - t) < R from (show euclideanNorm (y - t) ≤ ρ from hy).trans_lt hρ.2
    have hBs : euclideanBall t ρ ⊆ euclideanBall t R :=
      (euclideanBall_subset_euclideanClosedBall _ _).trans hin
    have h := ballFluxMul_eq_integral_diff_add hR hρ.1 hin isOpen_univ (subset_univ _) h1c hFc
    rw [hzero, ballFluxMul_one_eigenKernel_sub hρ.1 g g' t
      (hwc.continuous.comp (continuous_const.add (((𝔢).continuous.comp
        continuous_subtype_val).const_smul ρ)))] at h
    rw [h]
    congr 1
    rw [setIntegral_congr_fun (μ := volume) ((measurableSet_euclideanBall t R).diff
      (measurableSet_euclideanBall t ρ)) fun y hy => hstokes y (fun h' => by
        apply hy.2; rw [h']; show euclideanNorm (t - t) < ρ
        rw [sub_self]; simp only [euclideanNorm, euclideanNormSq]; simp; exact hρ.1),
      setIntegral_sdiff (measurableSet_euclideanBall _ _) hHi hBs]
    congr 1
    exact setIntegral_congr_fun (measurableSet_euclideanBall _ _) fun y hy =>
      (indicator_of_mem (hBs hy) H).symm
  have hl1 := tendsto_setIntegral_euclideanBall
    ((integrable_indicator_iff (measurableSet_euclideanBall t R)).2 hHi) t
  have hl2 := tendsto_sphere_average (t := t) isOpen_univ (mem_univ t) hwc.continuous.continuousOn
    (a := fun ρ => ρ ^ n * g' ρ) (b := fun ρ => -(ν * (ρ ^ n * g ρ))) hlim'
    (by simpa using (hlim.const_mul ν).neg)
  have hlim3 := ((tendsto_const_nhds (x := ∫ y in euclideanBall t R, H y)).sub hl1).add hl2
  rw [sub_zero] at hlim3
  have hfin := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim3
  have hHall : ∫ y in euclideanBall t R, H y = ∫ y, H y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [hH, (hout y hy).1, (hout y hy).2]
  have hsum : ∫ y, H y = ν • (∫ y, P y) + ∫ y, Q y := by
    rw [integral_add (f := fun y => ν • P y) (hPint.smul ν) hQint, integral_smul]
  rw [hHall, hsum, cliffordCoordinates_apply] at hfin
  linear_combination (norm := module) -hfin

end Flux

/-! ## The transform -/

section Transform

variable {ν : ℝ} {g g' : ℝ → ℝ}

/-- **The transform** `V(x) = ∫ K_ν(x − y) v(y) dy`, in coordinates. -/
def eigenTransform (ν : ℝ) (g g' : ℝ → ℝ) (v : 𝕏 → ℜ) (x : 𝕏) : 𝔠 :=
  ∫ y, 𝔈 (eigenKernel ν g g' (x - y) * v y)

/-- The Dirac operator read off a derivative of the coordinates. -/
def diracOfCoordDeriv (L : 𝕏 →L[ℝ] 𝔠) : ℜ :=
  ∑ i, ιₙ (standardBasisVector i) * (𝔈).symm (L (Pi.single i 1))

private theorem diracOfCoordDeriv_add (L₁ L₂ : 𝕏 →L[ℝ] 𝔠) :
    diracOfCoordDeriv (L₁ + L₂) = diracOfCoordDeriv L₁ + diracOfCoordDeriv L₂ := by
  simp only [diracOfCoordDeriv, add_apply, map_add, mul_add,
    Finset.sum_add_distrib]

theorem locallyIntegrable_eigenKernel
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - ν ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) :
    LocallyIntegrable (cliffordCoordinates (eigenKernel (n := n) ν g g')) := by
  intro x
  refine ⟨euclideanBall x 1, (isOpen_euclideanBall x 1).mem_nhds (show euclideanNorm (x - x) < 1 by
    rw [sub_self]; simp [euclideanNorm, euclideanNormSq]), ?_⟩
  have h := integrableOn_eigenKernel_sub_mul (μ := ν) hd hlim' hlim 0
    (measurableSet_euclideanBall x 1) (L := euclideanNorm x + 1) (fun y hy => by
      have h1 : euclideanNorm (y - x) < 1 := hy
      have h2 := euclideanNorm_add_le (y - x) x
      rw [sub_add_cancel] at h2
      rw [sub_zero]; linarith)
    (F := fun _ => 1) aestronglyMeasurable_const (M := ‖𝔈 (1 : ℜ)‖) fun _ _ => le_rfl
  refine h.congr (.of_forall fun y => ?_)
  simp [cliffordCoordinates_apply]

/-- `K_ν(x − ·) u` is integrable for `u` bounded with bounded support. -/
private theorem integrable_eigenKernel_const_sub_mul
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - ν ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) (x : 𝕏) {u : 𝕏 → ℜ}
    (hum : AEStronglyMeasurable (cliffordCoordinates u) volume) {L M : ℝ}
    (huL : ∀ y, L < euclideanNorm y → u y = 0) (huM : ∀ y, ‖𝔈 (u y)‖ ≤ M) (A : ℜ) :
    Integrable (fun y => 𝔈 (A * (eigenKernel ν g g' (x - y) * u y))) := by
  have hS : MeasurableSet {y : 𝕏 | euclideanNorm y ≤ L} :=
    measurableSet_le continuous_euclideanNorm.measurable measurable_const
  have h := integrableOn_eigenKernel_const_sub_mul hd hlim' hlim x hS
    (L := L + euclideanNorm x) (fun y hy => by
      have h2 := euclideanNorm_add_le y (-x)
      rw [euclideanNorm_neg, ← sub_eq_add_neg] at h2
      have : euclideanNorm y ≤ L := hy
      linarith)
    hum.restrict (fun y _ => huM y) A
  refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h
  by_contra h'
  exact hy (by simp [huL y (not_le.1 h')])

/-- **The derivative of the transform**: for `v` bounded with bounded support and of class `C¹`
on an open `N ∋ x₀`, `V` has a derivative `L` at `x₀` with `Σᵢ eᵢ (L eᵢ) = −ν V(x₀) + σ v(x₀)`. -/
theorem exists_hasFDerivAt_eigenTransform
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - ν ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) {v : 𝕏 → ℜ}
    (hvm : AEStronglyMeasurable (cliffordCoordinates v) volume) {L M : ℝ}
    (hvL : ∀ y, L < euclideanNorm y → v y = 0) (hvM : ∀ y, ‖𝔈 (v y)‖ ≤ M) {x₀ : 𝕏} {N : Set 𝕏}
    (hN : IsOpen N) (hx₀ : x₀ ∈ N) (hvN : CliffordContDiffOn 1 v N) :
    ∃ D : 𝕏 →L[ℝ] 𝔠, HasFDerivAt (eigenTransform ν g g' v) D x₀ ∧
      diracOfCoordDeriv D = -ν • (𝔈).symm (eigenTransform ν g g' v x₀) + σₙ • v x₀ := by
  obtain ⟨ρ, hρ, hρN⟩ := exists_euclideanClosedBall_subset hN hx₀
  set δ := ρ / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  set ψ := ballCutoff x₀ δ (2 * δ) with hψ
  have hψs : ContDiff ℝ ∞ ψ := contDiff_ballCutoff _ _ _
  have hψ0 : ∀ y, euclideanNorm (y - x₀) ≤ δ → ψ y = 0 := fun y hy =>
    ballCutoff_eq_zero (by linarith) hδ0.le hy
  have hψ1 : ∀ y, 2 * δ ≤ euclideanNorm (y - x₀) → ψ y = 1 := fun y hy =>
    ballCutoff_eq_one (by linarith) hδ0.le hy
  have hψb : ∀ y, |ψ y| ≤ 1 ∧ |1 - ψ y| ≤ 1 := fun y => by
    have h0 : 0 ≤ ψ y := Real.smoothTransition.nonneg _
    have h1 : ψ y ≤ 1 := Real.smoothTransition.le_one _
    exact ⟨abs_le.2 ⟨by linarith, h1⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  -- the pieces `v₁ = (1 − ψ) v`, `v₂ = ψ v`
  set v₁ : 𝕏 → ℜ := fun y => (1 - ψ y) • v y with hv₁
  set v₂ : 𝕏 → ℜ := fun y => ψ y • v y with hv₂
  have hsupp : tsupport (fun y => 1 - ψ y) ⊆ euclideanClosedBall x₀ (2 * δ) := by
    refine closure_minimal (fun y hy => ?_) (isCompact_euclideanClosedBall _ _).isClosed
    by_contra h
    exact hy (by simp only; rw [hψ1 y (not_le.1 h).le, sub_self])
  have hcs : HasCompactSupport (fun y => 1 - ψ y) :=
    HasCompactSupport.intro (isCompact_euclideanClosedBall x₀ (2 * δ)) fun y hy => by
      rw [hψ1 y (not_le.1 hy).le, sub_self]
  have hBρ : euclideanClosedBall x₀ (2 * δ) ⊆ N := fun y hy =>
    hρN (show euclideanNorm (y - x₀) ≤ ρ from (show euclideanNorm (y - x₀) ≤ 2 * δ from hy).trans
      (by rw [hδ]; linarith))
  have hw₁c : ContDiff ℝ 1 (cliffordCoordinates v₁) :=
    contDiff_cliffordCoordinates_smul_of_tsupport_subset (contDiff_const.sub hψs) hN
      (hsupp.trans hBρ) hvN
  have hv₁s : HasCompactSupport v₁ := hasCompactSupport_smul_of_hasCompactSupport hcs v
  have hcoordS : ∀ {u : 𝕏 → ℜ}, HasCompactSupport u → HasCompactSupport (cliffordCoordinates u) :=
    fun hu => hu.mono fun y hy => by
      simp only [Function.mem_support, cliffordCoordinates_apply] at hy ⊢
      exact fun h' => hy (by rw [h', map_zero])
  have hw₁s := hcoordS hv₁s
  have hv₁d : ∀ y, DifferentiableAt ℝ (cliffordCoordinates v₁) y := fun y =>
    hw₁c.differentiable one_ne_zero y
  -- the coordinates of the partial derivatives of `v₁`
  have hpart : ∀ i y, fderiv ℝ (cliffordCoordinates v₁) y (Pi.single i 1) =
      𝔈 (smoothPartial i v₁ y) := fun i y => by
    rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i v₁ y (hv₁d y)]
    rfl
  have hpC : ∀ i, Continuous (cliffordCoordinates (smoothPartial i v₁)) := fun i => by
    have : cliffordCoordinates (smoothPartial i v₁) =
        fun y => fderiv ℝ (cliffordCoordinates v₁) y (Pi.single i 1) :=
      funext fun y => by rw [hpart, cliffordCoordinates_apply]
    rw [this]
    exact (hw₁c.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpS : ∀ i, HasCompactSupport (smoothPartial i v₁) := fun i =>
    HasCompactSupport.intro hv₁s.isCompact fun y hy => by
      have hev : v₁ =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      rw [smoothPartial_congr_of_eventuallyEq i hev, smoothPartial_const]
  -- integrability of kernels against compactly supported continuous densities
  have hintc : ∀ (x : 𝕏) {u : 𝕏 → ℜ}, Continuous (cliffordCoordinates u) → HasCompactSupport u →
      ∀ A : ℜ, Integrable (fun y => 𝔈 (A * (eigenKernel ν g g' (x - y) * u y))) := by
    intro x u hu hus A
    obtain ⟨Lu, hLu⟩ := (hus.isCompact.image continuous_euclideanNorm).isBounded.bddAbove
    obtain ⟨Mu, hMu⟩ := (hcoordS hus).exists_bound_of_continuous hu
    refine integrable_eigenKernel_const_sub_mul hd hlim' hlim x hu.aestronglyMeasurable
      (L := Lu) (fun y hy => image_eq_zero_of_notMem_tsupport fun h => by
        have := hLu ⟨y, h, rfl⟩; linarith) (M := Mu)
      (fun y => by simpa [cliffordCoordinates_apply] using hMu y) A
  -- the near part, a convolution
  set k := cliffordCoordinates (eigenKernel (n := n) ν g g') with hkdef
  have hk := locallyIntegrable_eigenKernel hd hlim' hlim
  have hconv : ∀ x, (∫ y, 𝔈 (eigenKernel ν g g' (x - y) * v₁ y)) =
      (k ⋆[𝕄, volume] cliffordCoordinates v₁) x := fun x => by
    rw [convolution_def, ← integral_sub_left_eq_self _ volume x]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [sub_sub_cancel, hkdef, cliffordCoordinates_apply, cliffordMulCoord_apply]
  have hD₁ := hw₁s.hasFDerivAt_convolution_right 𝕄 hk hw₁c x₀
  set D₁ := (k ⋆[ContinuousLinearMap.precompR 𝕏 𝕄, volume] fderiv ℝ (cliffordCoordinates v₁)) x₀ with hD₁def
  have hD₁app : ∀ i, D₁ (Pi.single i 1) =
      ∫ y, 𝔈 (eigenKernel ν g g' (x₀ - y) * smoothPartial i v₁ y) := by
    intro i
    have hint : Integrable (fun t => (ContinuousLinearMap.precompR 𝕏 𝕄) (k t)
        (fderiv ℝ (cliffordCoordinates v₁) (x₀ - t))) :=
      (hw₁s.fderiv (𝕜 := ℝ)).convolutionExists_right (ContinuousLinearMap.precompR 𝕏 𝕄) hk
        (hw₁c.continuous_fderiv one_ne_zero) x₀
    rw [hD₁def, convolution_def, ContinuousLinearMap.integral_apply hint,
      ← integral_sub_left_eq_self _ volume x₀]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.precompR_apply, sub_sub_cancel, hkdef,
      cliffordCoordinates_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
    rw [hpart, cliffordMulCoord_apply]
  have hdir₁ : diracOfCoordDeriv D₁ = -ν • (𝔈).symm (∫ y, 𝔈 (eigenKernel ν g g' (x₀ - y) * v₁ y)) +
      σₙ • v₁ x₀ := by
    have hP := integral_sum_eigenKernel_smoothPartial hd hlim' hlim x₀ (w := v₁)
      hw₁c.contDiffOn hv₁s
    have hi : ∀ i, Integrable (fun y => 𝔈 (ιₙ (standardBasisVector i) *
        (eigenKernel ν g g' (x₀ - y) * smoothPartial i v₁ y))) := fun i =>
      hintc x₀ (hpC i) (hpS i) _
    rw [integral_finsetSum _ fun i _ => hi i] at hP
    unfold diracOfCoordDeriv
    apply (𝔈).injective
    rw [map_sum]
    simp only [hD₁app]
    have e : ∀ i, 𝔈 (ιₙ (standardBasisVector i) *
        (𝔈).symm (∫ y, 𝔈 (eigenKernel ν g g' (x₀ - y) * smoothPartial i v₁ y))) =
        ∫ y, 𝔈 (ιₙ (standardBasisVector i) *
          (eigenKernel ν g g' (x₀ - y) * smoothPartial i v₁ y)) := fun i => by
      have h1 := hintc x₀ (hpC i) (hpS i) 1
      simp only [one_mul] at h1
      rw [← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply,
        ← ContinuousLinearMap.integral_comp_comm _ h1]
      simp only [cliffordMulCoord_apply]
    simp only [e, hP, map_add, map_smul, LinearEquiv.apply_symm_apply]
  -- the far part, differentiated under the integral sign
  set w₂ := cliffordCoordinates v₂ with hw₂def
  have hw₂eq : w₂ = fun y => ψ y • cliffordCoordinates v y := funext fun y => by
    simp [hw₂def, hv₂, cliffordCoordinates_apply, map_smul]
  have hw₂m : AEStronglyMeasurable w₂ volume := by
    rw [hw₂eq]; exact hψs.continuous.aestronglyMeasurable.smul hvm
  have hv₂0 : ∀ y, euclideanNorm (y - x₀) ≤ δ → v₂ y = 0 := fun y hy => by
    simp [hv₂, hψ0 y hy]
  have hv₂L : ∀ y, L < euclideanNorm y → v₂ y = 0 := fun y hy => by simp [hv₂, hvL y hy]
  have hv₂M : ∀ y, ‖𝔈 (v₂ y)‖ ≤ M := fun y => by
    rw [hv₂, map_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψb y).1).trans (hvM y)
  have hv₁L : ∀ y, L < euclideanNorm y → v₁ y = 0 := fun y hy => by simp [hv₁, hvL y hy]
  have hv₁M : ∀ y, ‖𝔈 (v₁ y)‖ ≤ M := fun y => by
    rw [hv₁, map_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψb y).2).trans (hvM y)
  have hv₁m : AEStronglyMeasurable (cliffordCoordinates v₁) volume :=
    hw₁c.continuous.aestronglyMeasurable
  have hw₂int : Integrable w₂ := by
    have hS : MeasurableSet {y : 𝕏 | euclideanNorm y ≤ L} :=
      measurableSet_le continuous_euclideanNorm.measurable measurable_const
    have hfin : volume {y : 𝕏 | euclideanNorm y ≤ L} < ⊤ := by
      have : {y : 𝕏 | euclideanNorm y ≤ L} = euclideanClosedBall 0 L := by
        ext y; simp [euclideanClosedBall]
      rw [this]; exact (isCompact_euclideanClosedBall 0 L).measure_lt_top
    refine Integrable.mono' ((integrable_indicator_iff hS).2 (integrableOn_const hfin.ne
      (C := M))) hw₂m (.of_forall fun y => ?_)
    by_cases hy : euclideanNorm y ≤ L
    · rw [indicator_of_mem (show y ∈ {y : 𝕏 | euclideanNorm y ≤ L} from hy)]
      simpa [hw₂def, cliffordCoordinates_apply] using hv₂M y
    · rw [indicator_of_notMem (show y ∉ {y : 𝕏 | euclideanNorm y ≤ L} from hy)]
      simp [hw₂def, cliffordCoordinates_apply, hv₂L y (not_le.1 hy)]
  set Lz := L + euclideanNorm x₀ + δ with hLz
  set A : Set 𝕏 := {z | δ / 2 ≤ euclideanNorm z ∧ euclideanNorm z ≤ Lz} with hA
  have hAc : IsCompact A := (isCompact_euclideanClosedBall (0 : 𝕏) Lz).of_isClosed_subset
    ((isClosed_le continuous_const continuous_euclideanNorm).inter
      (isClosed_le continuous_euclideanNorm continuous_const))
    fun z hz => show euclideanNorm (z - 0) ≤ Lz by rw [sub_zero]; exact hz.2
  have hA0 : A ⊆ {z | z ≠ 0} := fun z hz h => by
    have := hz.1; rw [h] at this; simp [euclideanNorm, euclideanNormSq] at this; linarith
  have hk1 : ContDiffOn ℝ 1 k {z | z ≠ 0} := cliffordContDiffOn_eigenKernel_ne hd
  obtain ⟨Mk, hMk⟩ := hAc.exists_bound_of_continuousOn
    ((hk1.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl).mono hA0)
  set s := euclideanBall x₀ (δ / 2) with hsdef
  have hs : s ∈ 𝓝 x₀ := (isOpen_euclideanBall _ _).mem_nhds (show euclideanNorm (x₀ - x₀) < δ / 2 by
    rw [sub_self]; simp [euclideanNorm, euclideanNormSq]; positivity)
  have hgeom : ∀ x ∈ s, ∀ y, v₂ y ≠ 0 → x - y ∈ A := fun x hx y hy => by
    have h1 : δ < euclideanNorm (y - x₀) := by
      by_contra h; exact hy (hv₂0 y (not_lt.1 h))
    have h2 : euclideanNorm y ≤ L := by by_contra h; exact hy (hv₂L y (not_le.1 h))
    have hx' : euclideanNorm (x - x₀) < δ / 2 := hx
    have t1 := euclideanNorm_add_le (x - y) (y - x₀)
    have t2 := euclideanNorm_add_le (x - x₀) x₀
    have t3 := euclideanNorm_add_le x (-y)
    rw [sub_add_sub_cancel] at t1
    rw [sub_add_cancel] at t2
    rw [euclideanNorm_neg, ← sub_eq_add_neg] at t3
    rw [euclideanNorm_sub_comm] at t1
    have t4 : euclideanNorm (x - x₀) = euclideanNorm (x₀ - x) := euclideanNorm_sub_comm _ _
    constructor
    · rw [euclideanNorm_sub_comm] at t1 ⊢
      have := euclideanNorm_add_le (y - x) (x - x₀)
      rw [sub_add_sub_cancel] at this
      linarith
    · linarith
  set F : 𝕏 → 𝕏 → 𝔠 := fun x y => 𝕄 (k (x - y)) (w₂ y) with hFdef
  set F' : 𝕏 → 𝕏 → 𝕏 →L[ℝ] 𝔠 := fun x y => ((𝕄).flip (w₂ y)).comp (fderiv ℝ k (x - y))
    with hF'def
  have hw₂zero : ∀ y, v₂ y = 0 → w₂ y = 0 := fun y hy => by
    simp [hw₂def, cliffordCoordinates_apply, hy]
  have h_diff : ∀ y, ∀ x ∈ s, HasFDerivAt (F · y) (F' x y) x := fun y x hx => by
    by_cases hy : v₂ y = 0
    · have h0 := hw₂zero y hy
      simp only [hFdef, hF'def, h0, map_zero, ContinuousLinearMap.zero_comp]
      exact hasFDerivAt_const _ _
    · have hz := hA0 (hgeom x hx y hy)
      have hkd : HasFDerivAt k (fderiv ℝ k (x - y)) (x - y) :=
        ((hk1.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
      have h2 := ((𝕄).flip (w₂ y)).hasFDerivAt.comp x (hkd.comp x ((hasFDerivAt_id x).sub_const y))
      simpa [hFdef, hF'def, ContinuousLinearMap.comp_id] using h2
  have h_bound : ∀ y, ∀ x ∈ s, ‖F' x y‖ ≤ ‖𝕄‖ * Mk * ‖w₂ y‖ := fun y x hx => by
    by_cases hy : v₂ y = 0
    · simp [hF'def, hw₂zero y hy]
    · have hMk' := hMk _ (hgeom x hx y hy)
      calc ‖F' x y‖ ≤ ‖(𝕄).flip (w₂ y)‖ * ‖fderiv ℝ k (x - y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖𝕄‖ * ‖w₂ y‖) * Mk := by
            gcongr
            · exact ((𝕄).flip.le_opNorm _).trans (by rw [ContinuousLinearMap.opNorm_flip])
        _ = _ := by ring
  have hkm : ∀ x, AEStronglyMeasurable (fun y => k (x - y)) volume := fun x =>
    hk.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume x)
  have hF_int : Integrable (F x₀) := by
    have h := integrable_eigenKernel_const_sub_mul hd hlim' hlim x₀ (u := v₂) hw₂m hv₂L hv₂M 1
    refine h.congr (.of_forall fun y => ?_)
    simp [hFdef, hkdef, hw₂def, cliffordCoordinates_apply, cliffordMulCoord_apply]
  have hF'm : AEStronglyMeasurable (F' x₀) volume := by
    have h1 : AEStronglyMeasurable (fun y => (𝕄).flip (w₂ y)) volume :=
      (𝕄).flip.continuous.comp_aestronglyMeasurable hw₂m
    have h2 : AEStronglyMeasurable (fun y => fderiv ℝ k (x₀ - y)) volume :=
      ((measurable_fderiv ℝ k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    exact (ContinuousLinearMap.compL ℝ 𝕏 𝔠 𝔠).aestronglyMeasurable_comp₂ h1 h2
  have hD₂ := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (F := F) (F' := F')
    (bound := fun y => ‖𝕄‖ * Mk * ‖w₂ y‖) hs
    (.of_forall fun x => (𝕄).aestronglyMeasurable_comp₂ (hkm x) hw₂m) hF_int hF'm
    (.of_forall h_bound) (hw₂int.norm.const_mul _) (.of_forall h_diff)
  set D₂ := ∫ y, F' x₀ y with hD₂def
  have hF'int : Integrable (F' x₀) :=
    (hw₂int.norm.const_mul (‖𝕄‖ * Mk)).mono' hF'm (.of_forall fun y => h_bound y x₀
      (mem_of_mem_nhds hs))
  have hdir₂ : diracOfCoordDeriv D₂ =
      -ν • (𝔈).symm (∫ y, 𝔈 (eigenKernel ν g g' (x₀ - y) * v₂ y)) := by
    unfold diracOfCoordDeriv
    apply (𝔈).injective
    rw [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    have e : ∀ i, 𝔈 (ιₙ (standardBasisVector i) * (𝔈).symm (D₂ (Pi.single i 1))) =
        ∫ y, 𝕄 (𝔈 (ιₙ (standardBasisVector i))) (F' x₀ y (Pi.single i 1)) := fun i => by
      rw [hD₂def, ContinuousLinearMap.integral_apply hF'int, ← cliffordMulCoord_apply,
        LinearEquiv.apply_symm_apply, ← ContinuousLinearMap.integral_comp_comm _
          (hF'int.apply_continuousLinearMap _)]
    simp only [e]
    rw [← integral_finsetSum _ fun i _ =>
      ((𝕄 (𝔈 (ιₙ (standardBasisVector i)))).integrable_comp
        (hF'int.apply_continuousLinearMap _)), ← integral_smul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : v₂ y = 0
    · simp [hF'def, hw₂zero y hy, hy]
    · have hz : x₀ - y ≠ 0 := hA0 (hgeom x₀ (mem_of_mem_nhds hs) y hy)
      have hr := hd (euclideanNorm (x₀ - y)) (euclideanNorm_pos_of_ne_zero hz)
      have hdk : DifferentiableAt ℝ k (x₀ - y) :=
        (hk1.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt one_ne_zero
      have hD := smoothDirac_eigenKernel hz hr.1 hr.2 hdk
      have hD' : ∑ i, ιₙ (standardBasisVector i) *
          (𝔈).symm (fderiv ℝ k (x₀ - y) (Pi.single i 1)) = -(ν • eigenKernel ν g g' (x₀ - y)) := by
        rw [← hD, smoothDirac_eq_sum_of_hasFDerivAt hdk.hasFDerivAt]
      simp only [hF'def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        hw₂def, cliffordMulCoord_eq, LinearEquiv.symm_apply_apply, cliffordCoordinates_apply]
      have hsum : ∑ i, ιₙ (standardBasisVector i) *
          ((𝔈).symm (fderiv ℝ k (x₀ - y) (Pi.single i 1)) * v₂ y) =
          -ν • (eigenKernel ν g g' (x₀ - y) * v₂ y) := by
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, hD', neg_mul, smul_mul_assoc, neg_smul]
      rw [← map_sum, hsum, map_smul]
  -- assembling
  have hsplit : eigenTransform ν g g' v = fun x =>
      (k ⋆[𝕄, volume] cliffordCoordinates v₁) x + ∫ y, F x y := by
    funext x
    have hFx : (∫ y, F x y) = ∫ y, 𝔈 (eigenKernel ν g g' (x - y) * v₂ y) :=
      integral_congr_ae (.of_forall fun y => by
        simp [hFdef, hkdef, hw₂def, cliffordCoordinates_apply, cliffordMulCoord_apply])
    rw [eigenTransform, ← hconv, hFx]
    have h1 := integrable_eigenKernel_const_sub_mul hd hlim' hlim x (u := v₁) hv₁m hv₁L hv₁M 1
    have h2 := integrable_eigenKernel_const_sub_mul hd hlim' hlim x (u := v₂) hw₂m hv₂L hv₂M 1
    simp only [one_mul] at h1 h2
    rw [← integral_add h1 h2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [← map_add, ← mul_add, hv₁, hv₂, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨D₁ + D₂, ?_, ?_⟩
  · rw [hsplit]; exact hD₁.add hD₂
  · rw [diracOfCoordDeriv_add, hdir₁, hdir₂, hsplit]
    simp only
    have hψx₀ : ψ x₀ = 0 := hψ0 x₀ (by rw [sub_self]; simp [euclideanNorm, euclideanNormSq]; positivity)
    have hv₁x₀ : v₁ x₀ = v x₀ := by simp [hv₁, hψx₀]
    rw [hv₁x₀, ← hconv, map_add, smul_add]
    have hF0 : (∫ y, F x₀ y) = ∫ y, 𝔈 (eigenKernel ν g g' (x₀ - y) * v₂ y) :=
      integral_congr_ae (.of_forall fun y => by
        simp [hFdef, hkdef, hw₂def, cliffordCoordinates_apply, cliffordMulCoord_apply])
    rw [hF0]
    abel

/-- **The Teodorescu transform of `D + ν`** over a bounded open `Ω`: for `u` of class `C¹` on `Ω`
and bounded there, `V = ∫_Ω K_ν(· − y) u(y) dy` is differentiable at `x₀` and
`D V(x₀) = −ν V(x₀) + σ u(x₀)` for `x₀ ∈ Ω`, `D V(x₀) = −ν V(x₀)` for `x₀ ∉ closure Ω`
(the indicator `𝟏_Ω u` at `x₀`). -/
theorem eigenTeodorescu_spec
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - ν ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) {Ω : Set 𝕏} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {u : 𝕏 → ℜ} (hu : CliffordContDiffOn 1 u Ω) {M : ℝ}
    (huM : ∀ y ∈ Ω, ‖𝔈 (u y)‖ ≤ M) {x₀ : 𝕏} (hx₀ : x₀ ∈ Ω ∨ x₀ ∉ closure Ω) :
    DifferentiableAt ℝ (eigenTransform ν g g' (Ω.indicator u)) x₀ ∧
      smoothDirac (fun x => (𝔈).symm (eigenTransform ν g g' (Ω.indicator u) x)) x₀ =
        -ν • (𝔈).symm (eigenTransform ν g g' (Ω.indicator u) x₀) + σₙ • Ω.indicator u x₀ := by
  have hM0 : ∀ y, ‖𝔈 (Ω.indicator u y)‖ ≤ max M 0 := fun y => by
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]; exact (huM y hy).trans (le_max_left _ _)
    · rw [indicator_of_notMem hy, map_zero, norm_zero]; exact le_max_right _ _
  have hL : ∀ y, L < euclideanNorm y → Ω.indicator u y = 0 := fun y hy =>
    indicator_of_notMem (fun h => by linarith [hΩL y h]) u
  have hcoord : cliffordCoordinates (Ω.indicator u) = Ω.indicator (cliffordCoordinates u) := by
    funext y; by_cases hy : y ∈ Ω <;> simp [hy, cliffordCoordinates_apply]
  have hm : AEStronglyMeasurable (cliffordCoordinates (Ω.indicator u)) volume := by
    rw [hcoord]
    exact (aestronglyMeasurable_indicator_iff hΩ.measurableSet).2
      (hu.continuousOn.aestronglyMeasurable hΩ.measurableSet)
  obtain ⟨N, hN, hx₀N, hNc⟩ : ∃ N, IsOpen N ∧ x₀ ∈ N ∧ CliffordContDiffOn 1 (Ω.indicator u) N := by
    rcases hx₀ with h | h
    · refine ⟨Ω, hΩ, h, ?_⟩
      unfold CliffordContDiffOn
      rw [hcoord]
      exact (show ContDiffOn ℝ 1 (cliffordCoordinates u) Ω from hu).congr fun y hy => by
        rw [indicator_of_mem hy]
    · refine ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl, h, ?_⟩
      unfold CliffordContDiffOn
      rw [hcoord]
      exact contDiffOn_const.congr fun y hy =>
        indicator_of_notMem (fun h' => hy (subset_closure h')) _
  obtain ⟨D, hD, hdir⟩ := exists_hasFDerivAt_eigenTransform (ν := ν) hd hlim' hlim hm hL hM0 hN
    hx₀N hNc
  refine ⟨hD.differentiableAt, ?_⟩
  have hD' : HasFDerivAt (cliffordCoordinates fun x => (𝔈).symm
      (eigenTransform ν g g' (Ω.indicator u) x)) D x₀ := by
    have : (cliffordCoordinates fun x => (𝔈).symm (eigenTransform ν g g' (Ω.indicator u) x)) =
        eigenTransform ν g g' (Ω.indicator u) := funext fun x => by
      simp [cliffordCoordinates_apply]
    rw [this]; exact hD
  rw [smoothDirac_eq_sum_of_hasFDerivAt hD']
  exact hdir

/-- **The kernel is linear in the profile**: `K` of `(g₁ − g₂, g₁' − g₂')` is `K₁ − K₂`. -/
theorem eigenKernel_sub_profile (μ : ℝ) (g₁ g₁' g₂ g₂' : ℝ → ℝ) (z : 𝕏) :
    eigenKernel μ (fun r => g₁ r - g₂ r) (fun r => g₁' r - g₂' r) z =
      eigenKernel μ g₁ g₁' z - eigenKernel μ g₂ g₂' z := by
  rw [eigenKernel_eq, eigenKernel_eq, eigenKernel_eq, sub_div, mul_sub, sub_smul, sub_smul]
  abel

/-- **The transform is linear in the profile**: for two profiles with the singular specification
and `u` continuous and bounded on a bounded open `Ω`, the transform of `𝟏_Ω u` for the difference
of the profiles is the difference of the transforms. -/
theorem eigenTransform_sub_profile {g₁ g₁' g₂ g₂' : ℝ → ℝ}
    (hd₁ : ∀ r ∈ Ioi 0, HasDerivAt g₁ (g₁' r) r ∧
      HasDerivAt g₁' (-(n / r) * g₁' r - ν ^ 2 * g₁ r) r)
    (hl₁' : Tendsto (fun r => r ^ n * g₁' r) (𝓝[>] 0) (𝓝 (-1)))
    (hl₁ : Tendsto (fun r => r ^ n * g₁ r) (𝓝[>] 0) (𝓝 0))
    (hd₂ : ∀ r ∈ Ioi 0, HasDerivAt g₂ (g₂' r) r ∧
      HasDerivAt g₂' (-(n / r) * g₂' r - ν ^ 2 * g₂ r) r)
    (hl₂' : Tendsto (fun r => r ^ n * g₂' r) (𝓝[>] 0) (𝓝 (-1)))
    (hl₂ : Tendsto (fun r => r ^ n * g₂ r) (𝓝[>] 0) (𝓝 0)) {Ω : Set 𝕏} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {u : 𝕏 → ℜ}
    (hu : ContinuousOn (cliffordCoordinates u) Ω) {M : ℝ} (huM : ∀ y ∈ Ω, ‖𝔈 (u y)‖ ≤ M)
    (x : 𝕏) :
    eigenTransform ν (fun r => g₁ r - g₂ r) (fun r => g₁' r - g₂' r) (Ω.indicator u) x =
      eigenTransform ν g₁ g₁' (Ω.indicator u) x - eigenTransform ν g₂ g₂' (Ω.indicator u) x := by
  have hM0 : ∀ y, ‖𝔈 (Ω.indicator u y)‖ ≤ max M 0 := fun y => by
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]; exact (huM y hy).trans (le_max_left _ _)
    · rw [indicator_of_notMem hy, map_zero, norm_zero]; exact le_max_right _ _
  have hL : ∀ y, L < euclideanNorm y → Ω.indicator u y = 0 := fun y hy =>
    indicator_of_notMem (fun h => by linarith [hΩL y h]) u
  have hcoord : cliffordCoordinates (Ω.indicator u) = Ω.indicator (cliffordCoordinates u) := by
    funext y; by_cases hy : y ∈ Ω <;> simp [hy, cliffordCoordinates_apply]
  have hm : AEStronglyMeasurable (cliffordCoordinates (Ω.indicator u)) volume := by
    rw [hcoord]
    exact (aestronglyMeasurable_indicator_iff hΩ.measurableSet).2
      (hu.aestronglyMeasurable hΩ.measurableSet)
  have i₁ := integrable_eigenKernel_const_sub_mul hd₁ hl₁' hl₁ x hm hL hM0 1
  have i₂ := integrable_eigenKernel_const_sub_mul hd₂ hl₂' hl₂ x hm hL hM0 1
  simp only [one_mul] at i₁ i₂
  rw [eigenTransform, eigenTransform, eigenTransform, ← integral_sub i₁ i₂]
  congr 1
  funext y
  rw [eigenKernel_sub_profile, sub_mul, map_sub]

end Transform

end CliffordAnalysis

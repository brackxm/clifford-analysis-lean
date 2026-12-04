/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.WeaklyMonogenic
public import CliffordAnalysis.Harmonic.RadialMeanValue
public import CliffordAnalysis.Harmonic.CauchyBall

/-!
# Locally integrable distributional solutions of `D f = 0` are monogenic

[BDS82, 17.4.2, p. 144]: every distributional solution of `D T = 0` in an open `Ω` is a left
monogenic function in `Ω`. Here for `T` a locally integrable function, Weyl's lemma for `D`:

* `exists_ball_smoothMonogenicOnNhd_ae_eq_of_integral_sum_fderiv_smul_eq_zero` — for `n + 1 ≥ 2`
  and `f` with coordinates locally integrable on an open `U ⊆ ℝ^{n+1}` and
  `∫ ∑ᵢ ∂ᵢψ(x) eᵢ f(x) dx = 0` for every smooth real `ψ` with compact support in `U`, each point
  of `U` is the centre of a ball in `U` on which `f` agrees almost everywhere with a monogenic
  function;
* `exists_smoothMonogenicOnNhd_ae_eq_of_integral_sum_fderiv_smul_eq_zero` — **the global form**:
  there is a function monogenic on `U` equal to `f` almost everywhere on `U`; the local
  representatives agree on overlaps, being continuous and almost everywhere equal, and countably
  many balls cover `U`.

## The argument

Cut `f` off outside `B̄(x₀, 3r) ⊆ U` to an integrable `h`. Every mollification `ψ₀ ⋆ h` with
`ψ₀` supported in `B̄(0, r)` is monogenic on `B(x₀, r)`
(`sum_cliffordCoordinateMulι_fderiv_convolution_eq_zero`); in particular `H = ρ ⋆ h`, `ρ` a
normalized Euclidean radial bump of radius `r/2`. A monogenic function is harmonic and equals its
mean against `ρ` (`integral_radial_smul_eq_of_harmonicOnNhd`), so on `B(x₀, r/2)`
`φ ⋆ h = ρ ⋆ (φ ⋆ h) = φ ⋆ (ρ ⋆ h) = φ ⋆ H` for every bump `φ` supported in `B̄(0, r)`, scalar
mollifications commuting (`convolution_assoc`). Along bumps shrinking to `0`, `φ ⋆ H → H`
pointwise, `H` being continuous, and `φ ⋆ h → h` almost everywhere by the Lebesgue
differentiation theorem (`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`); so
`h = H` almost everywhere on `B(x₀, r/2)`.

## Deviations from the source

The source invokes the general theory of elliptic operators for distributions; here `T` is a
locally integrable function, `D T = 0` is read against real smooth test functions with compact
support, and the proof is the classical mollifier proof of Weyl's lemma above. The space is
`ℝ^{n+1}` with `D = ∑ eᵢ ∂ᵢ` and `Cl_{0,n+1}`, the library's model, and `n + 1 ≥ 2`. Balls are
those of the sup norm of `EuclideanPoint (n + 1)`, except the support of the radial bump.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The radial profile `Φ_ε(s) = S(1 − 2 (s/ε)²)`, `S` the smooth transition. -/
private def radialProfile (ε : ℝ) (s : ℝ) : ℝ := Real.smoothTransition (1 - 2 * (ε⁻¹ * s) ^ 2)

/-- The Euclidean radial bump `ρ_ε(z) = Φ_ε(|z|)` on `ℝ^{n+1}`, supported in `|z| ≤ ε/√2`. -/
private def radialBump (ε : ℝ) (z : EuclideanPoint (n + 1)) : ℝ :=
  radialProfile ε (euclideanNorm z)

private theorem radialBump_eq (ε : ℝ) (z : EuclideanPoint (n + 1)) :
    radialBump ε z = Real.smoothTransition (1 - 2 * ε⁻¹ ^ 2 * euclideanNormSq z) := by
  rw [radialBump, radialProfile, mul_pow, sq_euclideanNorm, mul_assoc]

private theorem contDiff_radialProfile (ε : ℝ) : ContDiff ℝ 1 (radialProfile ε) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_const.mul contDiff_id).pow 2)))

private theorem radialProfile_eq_zero {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : ε ≤ s) :
    radialProfile ε s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 1 ≤ ε⁻¹ * s := by rw [← div_eq_inv_mul, one_le_div hε]; exact hs
  nlinarith

private theorem contDiff_radialBump (ε : ℝ) : ContDiff ℝ ∞ (radialBump (n := n) ε) := by
  rw [show radialBump (n := n) ε = _ from funext (radialBump_eq ε)]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_euclideanNormSq))

private theorem radialBump_eq_zero {ε : ℝ} (hε : 0 < ε) {z : EuclideanPoint (n + 1)}
    (hz : ε ≤ euclideanNorm z) : radialBump ε z = 0 :=
  radialProfile_eq_zero hε hz

private theorem tsupport_radialBump {ε : ℝ} (hε : 0 < ε) :
    tsupport (radialBump (n := n) ε) ⊆ closedBall 0 ε := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hz (radialBump_eq_zero hε ((not_le.1 h).le.trans (norm_le_euclideanNorm z)))

private theorem hasCompactSupport_radialBump {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialBump (n := n) ε) :=
  (isCompact_closedBall 0 ε).of_isClosed_subset (isClosed_tsupport _) (tsupport_radialBump hε)

private theorem integral_radialBump_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ z, radialBump (n := n) ε z := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    (contDiff_radialBump ε).continuous (hasCompactSupport_radialBump hε)
    (fun z => Real.smoothTransition.nonneg _) ?_
  simp [radialBump, radialProfile, euclideanNorm, euclideanNormSq, Real.smoothTransition.one]

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The mean value against the Euclidean radial bump**: for `G` the coordinates of a `C²`
monogenic function on an open `Ω` containing the Euclidean ball `|y − x| ≤ ε`,
`(ρ_ε ⋆ G)(x) = (∫ ρ_ε) G(x)`. -/
private theorem convolution_radialBump_eq (hn : 2 ≤ n + 1) {ε : ℝ} (hε : 0 < ε)
    {G : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hG : CliffordContDiffOn 2 (fun y => (𝔈).symm (G y)) Ω)
    (hD : EqOn (smoothDirac fun y => (𝔈).symm (G y)) 0 Ω)
    {x : EuclideanPoint (n + 1)} (hball : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ Ω) :
    (radialBump ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x =
      (∫ z, radialBump (n := n) ε z) • G x := by
  have hharm := CliffordContDiffOn.harmonicOnNhd hG hΩ hD
  set u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordCoordinates (n + 1) :=
    cliffordCoordinatesL2 fun y => (𝔈).symm (G y) with hudef
  have hu : ∀ v, u v = G (𝔢 v) := fun v => by
    simp [hudef, cliffordCoordinatesL2, cliffordCoordinates_apply]
  set x' := (𝔢).symm x
  have hnorm : ∀ v, euclideanNorm (𝔢 v - x) = ‖v - x'‖ := fun v => by
    rw [show 𝔢 v - x = 𝔢 (v - x') by simp [x'], euclideanNorm_euclideanSpaceEquiv]
  have hsymm : ∀ s, radialBump ε (x - s) = radialProfile ε (euclideanNorm (s - x)) := by
    intro s
    rw [radialBump, show x - s = -(s - x) by abel]
    simp only [euclideanNorm, euclideanNormSq, Pi.neg_apply, neg_sq]
  have hsub : closedBall x' ε ⊆ 𝔢 ⁻¹' Ω := fun v hv => by
    refine hball _ ?_
    rw [hnorm]; rwa [mem_closedBall, dist_eq_norm] at hv
  have hmean := integral_radial_smul_eq_of_harmonicOnNhd hn (contDiff_radialProfile ε)
    (fun s hs => radialProfile_eq_zero hε hs) (u := u) (x := x')
    (fun v hv => (hharm v (hsub hv)).1.continuousAt.continuousWithinAt)
    (fun v hv => hharm v (hsub (ball_subset_closedBall hv)))
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  have hcv : ∫ t, radialBump ε t • G (x - t) = ∫ s, radialBump ε (x - s) • G s := by
    rw [← integral_sub_left_eq_self (fun s => radialBump ε (x - s) • G s) volume x]
    simp only [sub_sub_cancel]
  rw [hcv]
  simp_rw [hsymm]
  rw [← integral_euclideanSpaceEquiv]
  simp_rw [hnorm, ← hu]
  rw [hmean, hu, show 𝔢 x' = x by simp [x']]
  congr 1
  rw [← integral_sub_right_eq_self (radialBump (n := n) ε) x, ← integral_euclideanSpaceEquiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [radialBump, hnorm]


/-- Two scalar mollifications commute: `ρ ⋆ (φ ⋆ h) = φ ⋆ (ρ ⋆ h)` for `ρ`, `φ` continuous with
compact support and `h` integrable. -/
private theorem convolution_lsmul_left_comm {ρ φ : EuclideanPoint (n + 1) → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hh : Integrable h volume) (x : EuclideanPoint (n + 1)) :
    (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h)) x =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h)) x := by
  have hL : ∀ (a b : ℝ) (c : EuclideanCliffordCoordinates (n + 1)),
      ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ a b) c =
        ContinuousLinearMap.lsmul ℝ ℝ a (ContinuousLinearMap.lsmul ℝ ℝ b c) := fun a b c => by
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_smul]
  have hassoc : ∀ {α β : EuclideanPoint (n + 1) → ℝ}, Continuous α → HasCompactSupport α →
      Continuous β → HasCompactSupport β →
      ((α ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] β) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x
        = (α ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (β ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h)) x := by
    intro α β hα hαc hβ hβc
    refine convolution_assoc _ _ _ _ hL hα.aestronglyMeasurable hβ.aestronglyMeasurable
      hh.aestronglyMeasurable
      (Filter.Eventually.of_forall (hαc.convolutionExists_left _ hα hβ.locallyIntegrable))
      (Filter.Eventually.of_forall
        (hβc.norm.convolutionExists_left _ hβ.norm hh.norm.locallyIntegrable)) ?_
    exact hαc.norm.convolutionExists_left _ hα.norm
      (hβc.norm.continuous_convolution_left _ hβ.norm hh.norm.locallyIntegrable).locallyIntegrable
      x
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    ext; simp
  have hcomm : ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ =
      φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ := by
    rw [← convolution_flip, hflip]
  rw [← hassoc hρ hρc hφ hφc, hcomm, hassoc hφ hφc hρ hρc]

/-- The coordinates of `y ↦ 𝔈⁻¹ (g y)` are `g`. -/
private theorem cliffordCoordinates_symm (g : EuclideanPoint (n + 1) →
    EuclideanCliffordCoordinates (n + 1)) :
    cliffordCoordinates (fun y => (𝔈).symm (g y)) = g := by
  funext y; simp [cliffordCoordinates_apply]

/-- Mollifications of a weak solution, as Clifford-valued functions, are `C²` and monogenic on
`B(x₀, r)`. -/
private theorem mollification_monogenic
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))}
    (hweak : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates f x)
        = 0)
    {x₀ : EuclideanPoint (n + 1)} {r : ℝ} (hKU : closedBall x₀ (3 * r) ⊆ U)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hh : LocallyIntegrable h volume) (hhK : EqOn h (cliffordCoordinates f) (closedBall x₀ (3 * r)))
    {ψ₀ : EuclideanPoint (n + 1) → ℝ} (hψ₀ : ContDiff ℝ ∞ ψ₀) (hψ₀c : HasCompactSupport ψ₀)
    (hψ₀s : tsupport ψ₀ ⊆ closedBall 0 r) :
    CliffordContDiffOn 2 (fun y => (𝔈).symm
        ((ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y)) (ball x₀ r) ∧
      EqOn (smoothDirac fun y => (𝔈).symm
        ((ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y)) 0 (ball x₀ r) := by
  have hgs : ContDiff ℝ ∞ (ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) :=
    hψ₀c.contDiff_convolution_left _ hψ₀ hh
  have hFc := cliffordCoordinates_symm (ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h)
  refine ⟨?_, fun y hy => ?_⟩
  · unfold CliffordContDiffOn
    rw [hFc]; exact (hgs.of_le (by simp)).contDiffOn
  · have hDF : DifferentiableAt ℝ (cliffordCoordinates (fun y => (𝔈).symm
        ((ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y))) y := by
      rw [hFc]; exact (hgs.differentiable (by simp)) y
    have key := sum_cliffordCoordinateMulι_fderiv_convolution_eq_zero hweak hKU hh hhK hψ₀
      hψ₀c hψ₀s hy
    have h2 := cliffordCoordinates_smoothDirac_apply hDF
    rw [hFc] at h2
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [key, cliffordCoordinates_apply] at h2
    simpa using h2

/-- Normed bumps of outer radius `r/(k + 2)` and inner radius half of it. -/
private def shrinkingBump {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ContDiffBump (0 : EuclideanPoint (n + 1)) :=
  ⟨r / (k + 2) / 2, r / (k + 2), by positivity, by
    have : 0 < r / (k + 2) := by positivity
    linarith⟩

private theorem shrinkingBump_rOut_le {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (shrinkingBump (n := n) hr k).rOut ≤ r := by
  change r / (k + 2) ≤ r
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private theorem tendsto_shrinkingBump_rOut {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k => (shrinkingBump (n := n) hr k).rOut) atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => r / ((k : ℝ) + 2)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

private theorem shrinkingBump_rOut_le_rIn {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (shrinkingBump (n := n) hr k).rOut ≤ 2 * (shrinkingBump (n := n) hr k).rIn := by
  change r / (k + 2) ≤ 2 * (r / (k + 2) / 2)
  linarith

/-- **[BDS82, 17.4.2, p. 144], for locally integrable functions, locally**: for `n + 1 ≥ 2` and `f`
with coordinates locally integrable on an open `U`, solving `D f = 0` in the sense of
distributions in `U`, every point of `U` is the centre of a ball on which `f` agrees almost
everywhere with a monogenic function. -/
theorem exists_ball_smoothMonogenicOnNhd_ae_eq_of_integral_sum_fderiv_smul_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hf : LocallyIntegrableOn (cliffordCoordinates f) U volume)
    (hweak : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates f x)
        = 0)
    {x₀ : EuclideanPoint (n + 1)} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd F (ball x₀ r) ∧
        ∀ᵐ x ∂(volume.restrict (ball x₀ r)), cliffordCoordinates F x = cliffordCoordinates f x := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  obtain ⟨r, hrdef⟩ : ∃ r, r = R / 4 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have hKU : closedBall x₀ (3 * r) ⊆ U :=
    (closedBall_subset_ball (by rw [hrdef]; linarith)).trans hball
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      h = (closedBall x₀ (3 * r)).indicator (cliffordCoordinates f) := ⟨_, rfl⟩
  have hhint : Integrable h := by
    rw [hhdef]
    exact (integrable_indicator_iff measurableSet_closedBall).2
      (hf.integrableOn_compact_subset hKU (isCompact_closedBall _ _))
  have hh : LocallyIntegrable h volume := hhint.locallyIntegrable
  have hhK : EqOn h (cliffordCoordinates f) (closedBall x₀ (3 * r)) := fun x hx => by
    rw [hhdef]; exact indicator_of_mem hx _
  -- the normalized radial bump of radius `r / 2`
  have hε : 0 < r / 2 := by positivity
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ z, radialBump (n := n) (r / 2) z := ⟨_, rfl⟩
  have hI : 0 < I := by rw [hIdef]; exact integral_radialBump_pos hε
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : EuclideanPoint (n + 1) → ℝ, ρ = I⁻¹ • radialBump (r / 2) :=
    ⟨_, rfl⟩
  have hρ : ContDiff ℝ ∞ ρ := by rw [hρdef]; exact (contDiff_radialBump (r / 2)).const_smul I⁻¹
  have hρc : HasCompactSupport ρ := by
    rw [hρdef]; exact (hasCompactSupport_radialBump hε).smul_left
  have hρs : tsupport ρ ⊆ closedBall 0 r := by
    rw [hρdef]
    exact (tsupport_smul_subset_right (fun _ : EuclideanPoint (n + 1) => I⁻¹)
      (radialBump (r / 2))).trans
      ((tsupport_radialBump hε).trans (closedBall_subset_closedBall (show r / 2 ≤ r by linarith)))
  -- the candidate `H = ρ ⋆ h`
  obtain ⟨H, hHdef⟩ : ∃ H : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      H = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h := ⟨_, rfl⟩
  have hHc : Continuous H := by rw [hHdef]; exact hρc.continuous_convolution_left _ hρ.continuous hh
  have hHs : ContDiff ℝ ∞ H := by rw [hHdef]; exact hρc.contDiff_convolution_left _ hρ hh
  have hHD : EqOn (smoothDirac fun y => (𝔈).symm (H y)) 0 (ball x₀ r) := by
    rw [hHdef]; exact (mollification_monogenic hweak hKU hh hhK hρ hρc hρs).2
  refine ⟨r / 2, by positivity,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hKU,
    fun y => (𝔈).symm (H y), ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ ball x₀ r := ball_subset_ball (by linarith) hy
    refine ⟨?_, hHD hy'⟩
    unfold CliffordSmoothAt
    rw [cliffordCoordinates_symm]
    exact hHs.contDiffAt
  -- the mean value turns every monogenic mollification into a mollification of `H`
  have hmean : ∀ ψ₀ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ₀ → HasCompactSupport ψ₀ →
      tsupport ψ₀ ⊆ closedBall 0 r → ∀ x ∈ ball x₀ (r / 2),
      (ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x =
        (ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) x := by
    intro ψ₀ hψ₀ hψ₀c hψ₀s x hx
    obtain ⟨hG2, hGD⟩ := mollification_monogenic hweak hKU hh hhK hψ₀ hψ₀c hψ₀s
    have hsub : ∀ y, euclideanNorm (y - x) ≤ r / 2 → y ∈ ball x₀ r := by
      intro y hy
      have h1 : dist y x ≤ r / 2 := by
        rw [dist_eq_norm]; exact (norm_le_euclideanNorm _).trans hy
      have h2 : dist x x₀ < r / 2 := hx
      rw [mem_ball]; linarith [dist_triangle y x x₀]
    have hmv := convolution_radialBump_eq hn hε isOpen_ball hG2 hGD hsub
    have hρmv : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h)) x =
        (ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x := by
      rw [hρdef, smul_convolution, Pi.smul_apply, hmv, ← hIdef, smul_smul,
        inv_mul_cancel₀ hI.ne', one_smul]
    rw [← hρmv, convolution_lsmul_left_comm hρ.continuous hρc hψ₀.continuous hψ₀c hhint x, hHdef]
  -- the limit along shrinking bumps
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (tendsto_shrinkingBump_rOut (n := n) hr)
    (Filter.Eventually.of_forall (shrinkingBump_rOut_le_rIn hr)) hh
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with x hx hxb
  have hlim : Tendsto (fun k => ((shrinkingBump (n := n) hr k).normed volume ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x) atTop (𝓝 (H x)) := by
    have := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (tendsto_shrinkingBump_rOut (n := n) hr) hHc x
    refine this.congr fun k => (hmean _ (shrinkingBump hr k).contDiff_normed
      (shrinkingBump hr k).hasCompactSupport_normed ?_ x hxb).symm
    rw [(shrinkingBump hr k).tsupport_normed_eq (μ := volume)]
    exact closedBall_subset_closedBall (shrinkingBump_rOut_le hr k)
  have hHx : H x = h x := tendsto_nhds_unique hlim hx
  have hxK : x ∈ closedBall x₀ (3 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hxb
  rw [cliffordCoordinates_symm, hHx, hhK hxK]

/-- **[BDS82, 17.4.2, p. 144], for locally integrable functions**: for `n + 1 ≥ 2` and `f` with
coordinates locally integrable on an open `U`, solving `D f = 0` in the sense of distributions in
`U`, there is a function monogenic on `U` equal to `f` almost everywhere on `U`. -/
theorem exists_smoothMonogenicOnNhd_ae_eq_of_integral_sum_fderiv_smul_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hf : LocallyIntegrableOn (cliffordCoordinates f) U volume)
    (hweak : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates f x)
        = 0) :
    ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd F U ∧
        ∀ᵐ x ∂(volume.restrict U), cliffordCoordinates F x = cliffordCoordinates f x := by
  have hloc := fun (x : U) =>
    exists_ball_smoothMonogenicOnNhd_ae_eq_of_integral_sum_fderiv_smul_eq_zero hn hU hf hweak x.2
  choose r hr hrU G hG hGae using hloc
  -- two local representatives agree where both are defined
  have hagree : ∀ (x y : U) (z : EuclideanPoint (n + 1)),
      z ∈ ball (x : EuclideanPoint (n + 1)) (r x) →
        z ∈ ball (y : EuclideanPoint (n + 1)) (r y) → G x z = G y z := by
    intro x y z hzx hzy
    set V := ball (x : EuclideanPoint (n + 1)) (r x) ∩ ball (y : EuclideanPoint (n + 1)) (r y)
    have hV : IsOpen V := isOpen_ball.inter isOpen_ball
    have hcont : ∀ w : U, ContinuousOn (cliffordCoordinates (G w))
        (ball (w : EuclideanPoint (n + 1)) (r w)) := fun w p hp =>
      ((hG w p hp).1.continuousAt).continuousWithinAt
    have hae : cliffordCoordinates (G x) =ᵐ[volume.restrict V] cliffordCoordinates (G y) := by
      have h1 := ae_restrict_of_ae_restrict_of_subset
        (show V ⊆ ball (x : EuclideanPoint (n + 1)) (r x) from inter_subset_left) (hGae x)
      have h2 := ae_restrict_of_ae_restrict_of_subset
        (show V ⊆ ball (y : EuclideanPoint (n + 1)) (r y) from inter_subset_right) (hGae y)
      filter_upwards [h1, h2] with p hp1 hp2
      rw [hp1, hp2]
    simpa [cliffordCoordinates_apply] using Measure.eqOn_open_of_ae_eq hae hV
      ((hcont x).mono inter_subset_left) ((hcont y).mono inter_subset_right) ⟨hzx, hzy⟩
  classical
  set F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun z =>
    if hz : z ∈ U then G ⟨z, hz⟩ z else 0 with hFdef
  have hFG : ∀ (x : U) (z : EuclideanPoint (n + 1)),
      z ∈ ball (x : EuclideanPoint (n + 1)) (r x) → F z = G x z := by
    intro x z hz
    have hzU : z ∈ U := hrU x hz
    simp only [hFdef, hzU, ↓reduceDIte]
    exact hagree ⟨z, hzU⟩ x z (mem_ball_self (hr ⟨z, hzU⟩)) hz
  refine ⟨F, fun z hz => ?_, ?_⟩
  · have hev : G ⟨z, hz⟩ =ᶠ[𝓝 z] F := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hr ⟨z, hz⟩))] with w hw
      exact (hFG ⟨z, hz⟩ w hw).symm
    exact (hG ⟨z, hz⟩ z (mem_ball_self (hr ⟨z, hz⟩))).congr_of_eventuallyEq hev
  · obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : U => ball (x : EuclideanPoint (n + 1)) (r x)) fun _ => isOpen_ball
    have hU' : U = ⋃ x ∈ T, ball (x : EuclideanPoint (n + 1)) (r x) := by
      rw [hTU]
      ext z
      simp only [mem_iUnion]
      exact ⟨fun hz => ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩, fun ⟨x, hx⟩ => hrU x hx⟩
    rw [hU', ae_restrict_biUnion_iff _ hT]
    intro x _
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 (hGae x)] with z hz hzb
    rw [← hz hzb]
    simp only [cliffordCoordinates_apply, hFG x z hzb]

end CliffordAnalysis

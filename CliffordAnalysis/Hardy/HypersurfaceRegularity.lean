/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfacePlemelj

/-!
# Regularity of the Cauchy integral on a smooth hypersurface

[BDeS08, §5, p. 7]: *the Cauchy integral operator `C` maps `C^∞(∂Ω)` into `M^∞(Ω⁺)` as well as
into `M^∞(Ω⁻)`, while `H` and `C^±` map `C^∞(∂Ω)` into itself.* For a smooth domain
`Ω⁺ = {ρ < 0}` of `ℝ^{n+1}`, `n + 1 ≥ 2` (`ClassicalAnalysis.SmoothDomain`), with the Cauchy
integral `C[u](x) = ∫_{∂Ω} E(ζ − x) ν(ζ) u(ζ) dσ(ζ)` (`hypersurfaceCauchy`), the Hilbert
transform `H` (`hypersurfaceHilbert`) and the extensions `C^±[u]` (`C[u]` in `Ω^±`,
`±½u + ½H[u]` on `∂Ω`; `hypersurfaceCauchyInnerExt`, `hypersurfaceCauchyOuterExt`), all in
coordinates:

* **the Teodorescu transform over a set** `T_S[Φ](x) = ∫_S E(y − x) Φ(y) dy` (`setTeodorescu`),
  differentiable under the integral away from `S` (`hasFDerivAt_setTeodorescu`), on the whole
  space a convolution commuting with derivatives (`hasFDerivAt_setTeodorescu_univ`),
  `T_{ℝ^{n+1}} = T_{Ω⁺} + T_{Ω⁻}` (`setTeodorescu_univ_eq_add`);
* **directional divergence theorems** `∫_{Ω^±} ∂_v G = ±∫_{∂Ω} ⟪ν, v⟫ G dσ`
  (`setIntegral_fderiv_domainInner`, `setIntegral_fderiv_domainOuter`);
* **the derivative formula** off `∂Ω`, for `Φ` of class `C¹`:
  `∂_v T_{Ω⁺}[Φ] = T_{Ω⁺}[∂_v Φ] − ∫_{∂Ω} ⟪ν, v⟫ E(ζ − ·) Φ(ζ) dσ(ζ)`
  (`hasFDerivAt_setTeodorescu_domainInner`): for `x ∈ Ω⁻` by differentiation under the integral
  and the divergence theorem on `Ω⁺`, for `x ∈ Ω⁺` through `T_{Ω⁺} = T_{ℝ^{n+1}} − T_{Ω⁻}` and the
  divergence theorem on `Ω⁻`; the boundary term is the Cauchy integral `C[W_v]` of the smooth
  density `W_v = −⟪N, v⟫ N Φ`, `N` the collar extension of `ν`, since `ν² = −1`
  (`teodorescuBoundaryTerm_eq_boundaryFlux`), hence `W_v + T_{Ω⁺}[D W_v]` in `Ω⁺` and
  `T_{Ω⁺}[D W_v]` in `Ω⁻` by the Cauchy–Pompeiu formula
  (`teodorescuBoundaryTerm_of_mem_domainInner`, `…_of_mem_domainOuter`);
* **the classes** `𝒜^± = {S + T_{Ω⁺}[Φ] on Ω^± : S, Φ smooth}` (`TeodorescuInnerClass`,
  `TeodorescuOuterClass`) are closed under derivatives (`TeodorescuInnerClass.deriv`, …), and
  their members extend continuously to `closure Ω^±` (`TeodorescuInnerClass.exists_continuousOn`,
  …): `T_{Ω⁺}[Φ] = C[f] − f` in `Ω⁺` and `= C[f]` in `Ω⁻` for a Teodorescu solution `D f = Φ`,
  and `C[f]` extends by the Plemelj–Sokhotzki formulas (`exists_continuousOn_setTeodorescu`);
  by an induction over operator-valued families (`exists_continuousOn_iteratedFDeriv_of_forall`)
  every derivative of a member extends continuously;
* **`C` maps `C^∞(∂Ω)` into `M^∞(Ω^±)`**: `M^∞(Ω⁺)` (`MInfinityInner`) is the class of the
  functions monogenic in `Ω⁺` all of whose derivatives extend continuously to `closure Ω⁺`,
  `M^∞(Ω⁻)` (`MInfinityOuter`) the same on `Ω⁻` with decay at infinity; for `U` smooth,
  `C[U|∂Ω] = U + T_{Ω⁺}[D U]` in `Ω⁺` and `= T_{Ω⁺}[D U]` in `Ω⁻`
  (`mInfinityInner_hypersurfaceCauchy`, `mInfinityOuter_hypersurfaceCauchy`);
* **smoothness up to the boundary**: under a segment condition (`SegmentCondition`), which a
  smooth domain satisfies on both sides (`exists_segment_sign`, `segmentCondition_of_sign`), a
  function continuous on `closure s` whose derivative extends continuously is differentiable
  within `closure s` (`hasFDerivWithinAt_closure_of_segmentCondition`), so the continuous
  extensions of the derivatives form a Taylor series on `closure s`
  (`contDiffOn_closure_of_iteratedFDeriv`): `C^±[U|∂Ω]` is `C^∞` on `closure Ω^±`
  (`contDiffOn_hypersurfaceCauchyInnerExt`, `contDiffOn_hypersurfaceCauchyOuterExt`);
* **`H` and `C^±` map `C^∞(∂Ω)` into itself**: `C^∞(∂Ω)` (`BoundarySmooth`) is the class of the
  traces of smooth functions on `ℝ^{n+1}`; a function `C^∞` on `closure Ω^±` agrees on `∂Ω` with
  a smooth function, `ψ (G ∘ p)` for the squash map `p(y) = y − ((ρ ± βρ²)/‖∇ρ‖²) ∇ρ`, which maps a
  collar of `∂Ω` into `closure Ω^±` and fixes `∂Ω` (`exists_squashMap`,
  `exists_cliffordSmooth_eq_of_contDiffOn`), and a cutoff `ψ`; hence `C^±[u] ∈ C^∞(∂Ω)` and
  `H[u] = C⁺[u] + C⁻[u] ∈ C^∞(∂Ω)` (`BoundarySmooth.cauchyInner`, `BoundarySmooth.cauchyOuter`,
  `BoundarySmooth.hilbert`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff Convolution

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## The Teodorescu transform over a set -/

section SetTeodorescu

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝐄" => cliffordCoordinates (fundamentalSolution (n + 1))

/-- The Teodorescu transform over a set `S`, in coordinates:
`T_S[Φ](x) = ∫_S E(y − x) Φ(y) dy`. -/
def setTeodorescu (S : Set 𝕏) (Φ : 𝕏 → ℭ) (x : 𝕏) : ℭ :=
  ∫ y in S, 𝕄 (𝐄 (y - x)) (Φ y)

/-- The coordinates of the fundamental solution are smooth off the origin. -/
theorem contDiffAt_fundamentalSolution {z : 𝕏} (hz : z ≠ 0) : ContDiffAt ℝ ∞ 𝐄 z := by
  rw [cliffordCoordinates_fundamentalSolution]
  exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).const_smul _

/-- The coordinates of the fundamental solution are smooth on `{0}ᶜ`. -/
theorem contDiffOn_fundamentalSolution : ContDiffOn ℝ ∞ 𝐄 {0}ᶜ :=
  fun _ hz => (contDiffAt_fundamentalSolution hz).contDiffWithinAt

/-- The derivative of the coordinates of the fundamental solution is continuous off the
origin. -/
theorem continuousOn_fderiv_fundamentalSolution : ContinuousOn (fderiv ℝ 𝐄) {0}ᶜ :=
  contDiffOn_fundamentalSolution.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
    (by simp)

/-- A continuous function on a compact set of the punctured space is bounded. -/
theorem exists_bound_annulus {W : Type*} [NormedAddCommGroup W] {g : 𝕏 → W}
    (hg : ContinuousOn g {0}ᶜ) {r R : ℝ} (hr : 0 < r) :
    ∃ B, 0 ≤ B ∧ ∀ z : 𝕏, r ≤ ‖z‖ → ‖z‖ ≤ R → ‖g z‖ ≤ B := by
  have hK : IsCompact {z : 𝕏 | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
    (isCompact_closedBall (0 : 𝕏) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun z hz => by simpa using hz.2
  have hsub : {z : 𝕏 | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} ⊆ {0}ᶜ := fun z hz h => by
    have : (z : 𝕏) = 0 := h
    have := hz.1
    simp_all
    linarith
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hg.mono hsub)
  exact ⟨max B 0, le_max_right _ _, fun z h1 h2 => (hB z ⟨h1, h2⟩).trans (le_max_left _ _)⟩

/-- **Differentiation of the Teodorescu transform away from the set**: for `Φ` continuous of
compact support and `x` at distance `≥ δ > 0` from `S`, `T_S[Φ]` is differentiable at `x` with
derivative `v ↦ −∫_S E'(y − x)(v) Φ(y) dy`. -/
theorem hasFDerivAt_setTeodorescu {S : Set 𝕏} (hS : MeasurableSet S) {Φ : 𝕏 → ℭ}
    (hΦ : Continuous Φ) (hΦs : HasCompactSupport Φ) {x : 𝕏} {δ : ℝ} (hδ : 0 < δ)
    (hSx : ∀ y ∈ S, δ ≤ ‖y - x‖) :
    ∃ L : 𝕏 →L[ℝ] ℭ, HasFDerivAt (setTeodorescu S Φ) L x ∧
      ∀ v, L v = -∫ y in S, 𝕄 (fderiv ℝ 𝐄 (y - x) v) (Φ y) := by
  set μ := volume.restrict S
  obtain ⟨R₀, hR₀⟩ := hΦs.isCompact.isBounded.subset_closedBall x
  set R := R₀ + δ
  obtain ⟨B, hB0, hB⟩ := exists_bound_annulus continuousOn_fderiv_fundamentalSolution
    (half_pos hδ) (R := R)
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_bound_annulus
    (continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution (n := n))
    (half_pos hδ) (R := R)
  set F' : 𝕏 → 𝕏 → 𝕏 →L[ℝ] ℭ := fun z y =>
    ((𝕄).flip (Φ y)).comp ((fderiv ℝ 𝐄 (y - z)).comp (-ContinuousLinearMap.id ℝ 𝕏))
  -- points of `S` stay away from the ball `B(x, δ/2)`
  have hfar : ∀ z ∈ ball x (δ / 2), ∀ y ∈ S, δ / 2 ≤ ‖y - z‖ := fun z hz y hy => by
    have h1 := hSx y hy
    have h2 : ‖z - x‖ < δ / 2 := by rw [← dist_eq_norm]; exact hz
    have : ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := by
      calc ‖y - x‖ = ‖(y - z) + (z - x)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hnear : ∀ z ∈ ball x (δ / 2), ∀ y, Φ y ≠ 0 → ‖y - z‖ ≤ R := fun z hz y hy => by
    have h1 : y ∈ closedBall x R₀ := hR₀ (subset_tsupport _ hy)
    rw [mem_closedBall, dist_eq_norm] at h1
    have h2 : ‖z - x‖ < δ / 2 := by rw [← dist_eq_norm]; exact hz
    calc ‖y - z‖ = ‖(y - x) - (z - x)‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖z - x‖ := norm_sub_le _ _
      _ ≤ R := by simp only [R]; linarith
  have hne : ∀ z ∈ ball x (δ / 2), ∀ y ∈ S, y - z ≠ 0 := fun z hz y hy h => by
    have := hfar z hz y hy
    rw [h, norm_zero] at this
    linarith
  -- measurability
  have hFmeas : ∀ z ∈ ball x (δ / 2),
      AEStronglyMeasurable (fun y => 𝕄 (𝐄 (y - z)) (Φ y)) μ := fun z hz => by
    refine ContinuousOn.aestronglyMeasurable ?_ hS
    intro y hy
    have hc : ContinuousAt (fun w => 𝐄 (w - z)) y :=
      ContinuousAt.comp (g := 𝐄) (f := fun w => w - z)
        (contDiffAt_fundamentalSolution (hne z hz y hy)).continuousAt (by fun_prop)
    exact (((𝕄).continuous₂.continuousAt.comp (hc.prodMk hΦ.continuousAt))).continuousWithinAt
  have hF'meas : AEStronglyMeasurable (F' x) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ hS
    intro y hy
    have hc : ContinuousAt (fun w => fderiv ℝ 𝐄 (w - x)) y :=
      ContinuousAt.comp (g := fderiv ℝ 𝐄) (f := fun w => w - x)
        (continuousOn_fderiv_fundamentalSolution.continuousAt
          (isOpen_compl_singleton.mem_nhds (hne x (mem_ball_self (half_pos hδ)) y hy)))
        (by fun_prop)
    have hflip : Continuous fun y => (𝕄).flip (Φ y) := (𝕄).flip.continuous.comp hΦ
    exact (hflip.continuousAt.clm_comp (hc.clm_comp continuousAt_const)).continuousWithinAt
  -- bounds
  have hbound : ∀ᵐ y ∂μ, ∀ z ∈ ball x (δ / 2), ‖F' z y‖ ≤ ‖𝕄‖ * B * ‖Φ y‖ := by
    filter_upwards [ae_restrict_mem hS] with y hy z hz
    by_cases hΦy : Φ y = 0
    · simp [F', hΦy]
    have h1 : ‖fderiv ℝ 𝐄 (y - z)‖ ≤ B := hB _ (hfar z hz y hy) (hnear z hz y hΦy)
    calc ‖F' z y‖ ≤ ‖(𝕄).flip (Φ y)‖ * (‖fderiv ℝ 𝐄 (y - z)‖ * ‖-ContinuousLinearMap.id ℝ 𝕏‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (‖𝕄‖ * ‖Φ y‖) * (B * 1) := by
          gcongr
          · exact ((𝕄).flip.le_opNorm _).trans (by rw [ContinuousLinearMap.opNorm_flip])
          · rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
      _ = ‖𝕄‖ * B * ‖Φ y‖ := by ring
  have hint_bound : Integrable (fun y => ‖𝕄‖ * B * ‖Φ y‖) μ :=
    ((hΦ.integrable_of_hasCompactSupport hΦs).norm.const_mul _).restrict
  have hFint : Integrable (fun y => 𝕄 (𝐄 (y - x)) (Φ y)) μ := by
    refine Integrable.mono' (((hΦ.integrable_of_hasCompactSupport hΦs).norm.const_mul
      (‖𝕄‖ * B₀)).restrict) (hFmeas x (mem_ball_self (half_pos hδ))) ?_
    filter_upwards [ae_restrict_mem hS] with y hy
    by_cases hΦy : Φ y = 0
    · simp [hΦy]
    have h1 : ‖𝐄 (y - x)‖ ≤ B₀ := hB₀ _ (hfar x (mem_ball_self (half_pos hδ)) y hy)
      (hnear x (mem_ball_self (half_pos hδ)) y hΦy)
    calc ‖𝕄 (𝐄 (y - x)) (Φ y)‖ ≤ ‖𝕄‖ * ‖𝐄 (y - x)‖ * ‖Φ y‖ := (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * B₀ * ‖Φ y‖ := by gcongr
  -- the derivative of the integrand
  have hdiff : ∀ᵐ y ∂μ, ∀ z ∈ ball x (δ / 2),
      HasFDerivAt (fun z => 𝕄 (𝐄 (y - z)) (Φ y)) (F' z y) z := by
    filter_upwards [ae_restrict_mem hS] with y hy z hz
    have hE : HasFDerivAt 𝐄 (fderiv ℝ 𝐄 (y - z)) (y - z) :=
      ((contDiffAt_fundamentalSolution (hne z hz y hy)).differentiableAt (by simp)).hasFDerivAt
    have hsub : HasFDerivAt (fun z : 𝕏 => y - z) (-ContinuousLinearMap.id ℝ 𝕏) z := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) z).const_sub y
    exact (((𝕄).flip (Φ y)).hasFDerivAt.comp z (hE.comp z hsub))
  refine ⟨_, hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x (half_pos hδ))
    (eventually_of_mem (ball_mem_nhds x (half_pos hδ)) hFmeas) hFint hF'meas hbound hint_bound
    hdiff, fun v => ?_⟩
  have hF'int : Integrable (F' x) μ := hint_bound.mono' hF'meas (by
    filter_upwards [hbound] with y hy using hy x (mem_ball_self (half_pos hδ)))
  rw [ContinuousLinearMap.integral_apply hF'int, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [F']

end SetTeodorescu

/-! ## Directional divergence theorems -/

section DirectionalDivergence

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- The divergence of the operator field `z ↦ ⟪w, ·⟫ H(z)` is the directional derivative
`∂_w H`. -/
theorem ballDiv_innerSL_smulRight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : 𝔼) {H : 𝔼 → V} {z : 𝔼} (hH : DifferentiableAt ℝ H z) :
    ballDiv (fun z => (innerSL ℝ w).smulRight (H z)) z = fderiv ℝ H z w := by
  have hF : HasFDerivAt (fun z => (innerSL ℝ w).smulRight (H z))
      ((ContinuousLinearMap.smulRightL ℝ 𝔼 V (innerSL ℝ w)).comp (fderiv ℝ H z)) z :=
    (ContinuousLinearMap.smulRightL ℝ 𝔼 V (innerSL ℝ w)).hasFDerivAt.comp z hH.hasFDerivAt
  rw [ballDiv, hF.fderiv]
  conv_rhs => rw [eq_sum_single w, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [EuclideanSpace.inner_single_right]

/-- `fderiv (G ∘ 𝔢) z w = fderiv G (𝔢 z) (𝔢 w)`. -/
theorem fderiv_comp_euclideanSpaceEquiv_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : 𝕏 → V} {z : 𝔼} (hG : DifferentiableAt ℝ G (𝔢 z)) (w : 𝔼) :
    fderiv ℝ (fun z => G (𝔢 z)) z w = fderiv ℝ G (𝔢 z) (𝔢 w) := by
  have h : HasFDerivAt (fun z => G (𝔢 z))
      ((fderiv ℝ G (𝔢 z)).comp ((𝔢 : 𝔼 ≃L[ℝ] 𝕏) : 𝔼 →L[ℝ] 𝕏)) z :=
    hG.hasFDerivAt.comp z (𝔢).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- **The directional divergence theorem on `Ω⁺`**: for `G` of class `C¹` near `closure Ω⁺`,
`∫_{Ω⁺} ∂_v G = ∫_{∂Ω} ⟪ν, v⟫ G dσ`. -/
theorem setIntegral_fderiv_domainInner {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {G : 𝕏 → V} {U : Set 𝕏} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) (hG : ContDiffOn ℝ 1 G U) (v : 𝕏) :
    ∫ y in domainInner D, fderiv ℝ G y v =
      ∫ ζ, ⟪D.normal ζ, (𝔢).symm v⟫_ℝ • G (𝔢 ζ) ∂D.surfaceMeasure := by
  set w := (𝔢).symm v
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hsub' : {x | D.ρ x ≤ 0} ⊆ 𝔢 ⁻¹' U := fun x hx => hsub (by
    rw [closure_domainInner]; simpa using hx)
  have hGd : ∀ y ∈ U, DifferentiableAt ℝ G y := fun y hy =>
    (hG.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hF : ContDiffOn ℝ 1 (fun z => (innerSL ℝ w).smulRight (G (𝔢 z))) (𝔢 ⁻¹' U) :=
    (ContinuousLinearMap.smulRightL ℝ 𝔼 V (innerSL ℝ w)).contDiff.comp_contDiffOn
      (hG.comp (𝔢).contDiff.contDiffOn fun _ hz => hz)
  have h := integral_inner_ballDiv D hU' hsub' hF
  have hL : ∫ x in D.inner, ballDiv (fun z => (innerSL ℝ w).smulRight (G (𝔢 z))) x =
      ∫ x in D.inner, fderiv ℝ G (𝔢 x) v := by
    refine setIntegral_congr_fun D.isOpen_inner.measurableSet fun x hx => ?_
    have hx' : 𝔢 x ∈ U := hsub' (le_of_lt (show D.ρ x < 0 from hx))
    rw [ballDiv_innerSL_smulRight (H := fun z => G (𝔢 z)) w
        ((hGd _ hx').comp x (𝔢).differentiableAt),
      fderiv_comp_euclideanSpaceEquiv_apply (hGd _ hx')]
    simp [w]
  rw [hL, setIntegral_euclideanSpaceEquiv (fun y => fderiv ℝ G y v) D.inner] at h
  rw [show domainInner D = (𝔢).symm ⁻¹' D.inner from rfl, h]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp [real_inner_comm]

/-- **The directional divergence theorem on `Ω⁻`**: for `G` vanishing off a compact `K` and of
class `C¹` on an open `U ⊇ closure Ω⁻ ∩ K`, `∫_{Ω⁻} ∂_v G = −∫_{∂Ω} ⟪ν, v⟫ G dσ`. -/
theorem setIntegral_fderiv_domainOuter {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {G : 𝕏 → V} {U K : Set 𝕏} (hU : IsOpen U) (hK : IsCompact K)
    (hGK : ∀ y ∉ K, G y = 0) (hsub : closure (domainOuter D) ∩ K ⊆ U)
    (hG : ContDiffOn ℝ 1 G U) (v : 𝕏) :
    ∫ y in domainOuter D, fderiv ℝ G y v =
      -∫ ζ, ⟪D.normal ζ, (𝔢).symm v⟫_ℝ • G (𝔢 ζ) ∂D.surfaceMeasure := by
  set w := (𝔢).symm v
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hK' : IsCompact (𝔢 ⁻¹' K) := (𝔢).toHomeomorph.isCompact_preimage.2 hK
  have hsub' : {x | 0 ≤ D.ρ x} ∩ 𝔢 ⁻¹' K ⊆ 𝔢 ⁻¹' U := fun x hx => hsub ⟨by
    rw [closure_domainOuter]; simpa using hx.1, hx.2⟩
  have hGd : ∀ y ∈ U, DifferentiableAt ℝ G y := fun y hy =>
    (hG.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hF : ContDiffOn ℝ 1 (fun z => (innerSL ℝ w).smulRight (G (𝔢 z))) (𝔢 ⁻¹' U) :=
    (ContinuousLinearMap.smulRightL ℝ 𝔼 V (innerSL ℝ w)).contDiff.comp_contDiffOn
      (hG.comp (𝔢).contDiff.contDiffOn fun _ hz => hz)
  have hFK : ∀ x ∉ 𝔢 ⁻¹' K, (fun z => (innerSL ℝ w).smulRight (G (𝔢 z))) x = 0 :=
    fun x hx => by simp [hGK _ hx]
  have h := integral_outer_ballDiv D hU' hK' hFK hsub' hF
  -- off `K` the field vanishes near the point, inside `U` it is differentiable
  have hL : ∫ x in D.outer, ballDiv (fun z => (innerSL ℝ w).smulRight (G (𝔢 z))) x =
      ∫ x in D.outer, fderiv ℝ G (𝔢 x) v := by
    refine setIntegral_congr_fun D.isOpen_outer.measurableSet fun x hx => ?_
    by_cases hxK : 𝔢 x ∈ K
    · have hx' : 𝔢 x ∈ U := hsub' ⟨le_of_lt (show 0 < D.ρ x from hx), hxK⟩
      rw [ballDiv_innerSL_smulRight (H := fun z => G (𝔢 z)) w
        ((hGd _ hx').comp x (𝔢).differentiableAt),
        fderiv_comp_euclideanSpaceEquiv_apply (hGd _ hx')]
      simp [w]
    · have hev : G =ᶠ[𝓝 (𝔢 x)] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy using hGK y hy
      have hev' : (fun z => (innerSL ℝ w).smulRight (G (𝔢 z))) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(𝔢).continuous.continuousAt.preimage_mem_nhds
          (hK.isClosed.isOpen_compl.mem_nhds hxK)] with y hy
        simp [hGK _ hy]
      rw [ballDiv_of_eventuallyEq_zero hev', hev.fderiv_eq]
      simp
  rw [hL, setIntegral_euclideanSpaceEquiv (fun y => fderiv ℝ G y v) D.outer] at h
  rw [show domainOuter D = (𝔢).symm ⁻¹' D.outer from rfl, h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp [real_inner_comm]

end DirectionalDivergence

/-! ## The derivative of the Teodorescu transform over `Ω⁺` -/

section TeodorescuDerivative

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝐄" => cliffordCoordinates (fundamentalSolution (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- The whole-space transform is minus a convolution: `T_{ℝ^{n+1}}[Ψ] = −E ⋆ Ψ`. -/
theorem setTeodorescu_univ_eq (Ψ : 𝕏 → ℭ) (x : 𝕏) :
    setTeodorescu univ Ψ x = -(𝐄 ⋆[𝕄, volume] Ψ) x := by
  rw [setTeodorescu, Measure.restrict_univ, convolution_def, ← integral_neg,
    ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [show x - y - x = -y by abel, cliffordCoordinates_fundamentalSolution_neg, map_neg,
    neg_apply]

/-- For `Ψ` continuous of compact support, `y ↦ E(y − x) Ψ(y)` is integrable. -/
theorem integrable_fundamentalSolution_sub_mul {Ψ : 𝕏 → ℭ} (hΨ : Continuous Ψ)
    (hΨs : HasCompactSupport Ψ) (x : 𝕏) : Integrable (fun y => 𝕄 (𝐄 (y - x)) (Ψ y)) := by
  have h := (hΨs.convolutionExists_right 𝕄
    (locallyIntegrable_cliffordCoordinates_fundamentalSolution (n := n + 1)) hΨ x).neg.comp_sub_left
    x
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [sub_sub_cancel, Pi.neg_apply]
  rw [show y - x = -(x - y) by abel, cliffordCoordinates_fundamentalSolution_neg, map_neg,
    neg_apply]

/-- **The Teodorescu transform over the whole space commutes with derivatives**: for `Ψ` of
class `C¹` with compact support, `∂_v T_{ℝ^{n+1}}[Ψ] = T_{ℝ^{n+1}}[∂_v Ψ]`. -/
theorem hasFDerivAt_setTeodorescu_univ {Ψ : 𝕏 → ℭ} (hΨ : ContDiff ℝ 1 Ψ)
    (hΨs : HasCompactSupport Ψ) (x : 𝕏) :
    ∃ L : 𝕏 →L[ℝ] ℭ, HasFDerivAt (setTeodorescu univ Ψ) L x ∧
      ∀ v, L v = setTeodorescu univ (fun y => fderiv ℝ Ψ y v) x := by
  have hli := locallyIntegrable_cliffordCoordinates_fundamentalSolution (n := n + 1)
  have hfun : setTeodorescu univ Ψ = fun x => -(𝐄 ⋆[𝕄, volume] Ψ) x :=
    funext (setTeodorescu_univ_eq Ψ)
  refine ⟨-(𝐄 ⋆[ContinuousLinearMap.precompR 𝕏 𝕄, volume] fderiv ℝ Ψ) x, ?_, fun v => ?_⟩
  · rw [hfun]; exact (hΨs.hasFDerivAt_convolution_right 𝕄 hli hΨ x).neg
  rw [neg_apply, convolution_precompR_apply 𝕄 hli (hΨs.fderiv (𝕜 := ℝ))
    (hΨ.continuous_fderiv one_ne_zero), setTeodorescu_univ_eq]

variable (D : SmoothDomain (n + 1))

/-- `∂Ω` is a null set. -/
theorem volume_domainBoundary : volume (domainBoundary D) = 0 := by
  rw [domainBoundary, measurePreserving_euclideanSpaceEquiv_symm.measure_preimage
    D.isClosed_boundary.measurableSet.nullMeasurableSet]
  exact D.volume_boundary

/-- `ℝ^{n+1} ∖ Ω⁺ = Ω⁻` up to a null set. -/
theorem compl_domainInner_ae_eq : ((domainInner D)ᶜ : Set 𝕏) =ᵐ[volume] domainOuter D := by
  have h : ((domainInner D)ᶜ : Set 𝕏) = domainOuter D ∪ domainBoundary D := by
    ext y
    simp only [mem_compl_iff, mem_union, domainInner, domainOuter, domainBoundary, mem_preimage,
      SmoothDomain.inner, SmoothDomain.outer, SmoothDomain.boundary, mem_ofPred_eq, not_lt]
    constructor
    · intro h; rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact h.le
      · exact h.ge
  rw [h]
  exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (volume_domainBoundary D))

/-- `T_{ℝ^{n+1}} = T_{Ω⁺} + T_{Ω⁻}` on continuous densities of compact support. -/
theorem setTeodorescu_univ_eq_add {Ψ : 𝕏 → ℭ} (hΨ : Continuous Ψ) (hΨs : HasCompactSupport Ψ)
    (x : 𝕏) :
    setTeodorescu univ Ψ x =
      setTeodorescu (domainInner D) Ψ x + setTeodorescu (domainOuter D) Ψ x := by
  rw [setTeodorescu, setTeodorescu, setTeodorescu, Measure.restrict_univ,
    ← integral_add_compl (isOpen_domainInner D).measurableSet
      (integrable_fundamentalSolution_sub_mul hΨ hΨs x),
    setIntegral_congr_set (compl_domainInner_ae_eq D)]

/-- The boundary term of the derivative of `T_{Ω⁺}`:
`B_v[Φ](x) = ∫_{∂Ω} ⟪ν, v⟫ E(ζ − x) Φ(ζ) dσ(ζ)`. -/
def teodorescuBoundaryTerm (Φ : 𝕏 → ℭ) (v x : 𝕏) : ℭ :=
  ∫ ζ, ⟪D.normal ζ, (𝔢).symm v⟫_ℝ • 𝕄 (𝐄 (𝔢 ζ - x)) (Φ (𝔢 ζ)) ∂D.surfaceMeasure

/-- The product rule for `y ↦ E(y − x) Φ(y)` off `x`. -/
theorem fderiv_kernel_mul_apply {Φ : 𝕏 → ℭ} {x y : 𝕏} (hxy : y ≠ x)
    (hΦ : DifferentiableAt ℝ Φ y) (v : 𝕏) :
    fderiv ℝ (fun y => 𝕄 (𝐄 (y - x)) (Φ y)) y v =
      𝕄 (fderiv ℝ 𝐄 (y - x) v) (Φ y) + 𝕄 (𝐄 (y - x)) (fderiv ℝ Φ y v) := by
  have hE : HasFDerivAt (fun y => 𝐄 (y - x)) (fderiv ℝ 𝐄 (y - x)) y := by
    have := ((contDiffAt_fundamentalSolution (sub_ne_zero.2 hxy)).differentiableAt
      (by simp)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)
    simpa using this
  have h := ((𝕄).hasFDerivAt.comp y hE).clm_apply hΦ.hasFDerivAt
  rw [show fderiv ℝ (fun y => 𝕄 (𝐄 (y - x)) (Φ y)) y = _ from h.fderiv]
  simp [add_comm]

/-- `y ↦ E(y − x) Φ(y)` is `C¹` off `x`. -/
theorem contDiffOn_kernel_mul {Φ : 𝕏 → ℭ} (hΦ : ContDiff ℝ 1 Φ) (x : 𝕏) :
    ContDiffOn ℝ 1 (fun y => 𝕄 (𝐄 (y - x)) (Φ y)) {x}ᶜ := by
  have hE : ContDiffOn ℝ 1 (fun y => 𝐄 (y - x)) {x}ᶜ := fun y hy =>
    ((contDiffAt_fundamentalSolution (sub_ne_zero.2 hy)).of_le (by simp)).comp y
      ((contDiffAt_id (𝕜 := ℝ)).sub contDiffAt_const) |>.contDiffWithinAt
  exact ((𝕄).contDiff.comp_contDiffOn hE).clm_apply hΦ.contDiffOn

/-- `y ↦ E'(y − x)(v) Φ(y)` is continuous off `x`. -/
theorem continuousOn_fderiv_kernel_mul {Φ : 𝕏 → ℭ} (hΦ : Continuous Φ) (x v : 𝕏) :
    ContinuousOn (fun y => 𝕄 (fderiv ℝ 𝐄 (y - x) v) (Φ y)) {x}ᶜ := by
  have h : ContinuousOn (fun y => fderiv ℝ 𝐄 (y - x)) {x}ᶜ :=
    continuousOn_fderiv_fundamentalSolution.comp (by fun_prop) fun y hy =>
      sub_ne_zero.2 hy
  exact ((𝕄).continuous.comp_continuousOn (h.clm_apply continuousOn_const)).clm_apply
    hΦ.continuousOn

/-- A point off the closure of `S` keeps a positive distance from `S`. -/
theorem exists_le_norm_sub_of_notMem_closure {S : Set 𝕏} {x : 𝕏} (hx : x ∉ closure S) :
    ∃ δ, 0 < δ ∧ ∀ y ∈ S, δ ≤ ‖y - x‖ := by
  rw [Metric.mem_closure_iff] at hx
  push Not at hx
  obtain ⟨δ, hδ, h⟩ := hx
  exact ⟨δ, hδ, fun y hy => by rw [← dist_eq_norm, dist_comm]; exact h y hy⟩

/-- The derivative formula on `Ω⁻` for `Φ` of class `C¹` (with compact support):
`∂_v T_{Ω⁺}[Φ] = T_{Ω⁺}[∂_v Φ] − B_v[Φ]`. -/
theorem hasFDerivAt_setTeodorescu_domainInner_of_mem_domainOuter {Φ : 𝕏 → ℭ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦs : HasCompactSupport Φ) {x : 𝕏} (hx : x ∈ domainOuter D) :
    ∃ L : 𝕏 →L[ℝ] ℭ, HasFDerivAt (setTeodorescu (domainInner D) Φ) L x ∧
      ∀ v, L v = setTeodorescu (domainInner D) (fun y => fderiv ℝ Φ y v) x -
        teodorescuBoundaryTerm D Φ v x := by
  have hxc := notMem_closure_domainInner_of_mem_domainOuter D hx
  obtain ⟨δ, hδ, hδS⟩ := exists_le_norm_sub_of_notMem_closure hxc
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_setTeodorescu (isOpen_domainInner D).measurableSet
    hΦ.continuous hΦs hδ hδS
  refine ⟨L, hL, fun v => ?_⟩
  have hsub : closure (domainInner D) ⊆ {x}ᶜ := fun y hy h => hxc (h ▸ hy)
  have hIBP := setIntegral_fderiv_domainInner D isOpen_compl_singleton hsub
    (contDiffOn_kernel_mul hΦ x) v
  have hcpt := isCompact_closure_domainInner D
  have hint1 : IntegrableOn (fun y => 𝕄 (fderiv ℝ 𝐄 (y - x) v) (Φ y)) (domainInner D) :=
    (((continuousOn_fderiv_kernel_mul hΦ.continuous x v).mono hsub).integrableOn_compact
      hcpt).mono_set subset_closure
  have hint2 : IntegrableOn (fun y => 𝕄 (𝐄 (y - x)) (fderiv ℝ Φ y v)) (domainInner D) := by
    refine ((ContinuousOn.clm_apply ?_ ?_).integrableOn_compact hcpt).mono_set subset_closure
    · exact ((𝕄).continuous.comp_continuousOn
        ((continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution (n := n)).comp
          (by fun_prop) fun y hy => sub_ne_zero.2 (hsub hy))).mono subset_rfl
    · exact ((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  rw [setIntegral_congr_fun (isOpen_domainInner D).measurableSet (g := fun y =>
      𝕄 (fderiv ℝ 𝐄 (y - x) v) (Φ y) + 𝕄 (𝐄 (y - x)) (fderiv ℝ Φ y v)) (fun y hy =>
      fderiv_kernel_mul_apply (fun h => hsub (subset_closure hy) h)
        (hΦ.differentiable one_ne_zero y) v), integral_add hint1 hint2] at hIBP
  rw [hLv, teodorescuBoundaryTerm, ← hIBP, setTeodorescu]
  abel

/-- The derivative formula on `Ω⁺` for `Φ` of class `C¹` with compact support, through
`T_{Ω⁺} = T_{ℝ^{n+1}} − T_{Ω⁻}`. -/
theorem hasFDerivAt_setTeodorescu_domainInner_of_mem_domainInner {Φ : 𝕏 → ℭ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦs : HasCompactSupport Φ) {x : 𝕏} (hx : x ∈ domainInner D) :
    ∃ L : 𝕏 →L[ℝ] ℭ, HasFDerivAt (setTeodorescu (domainInner D) Φ) L x ∧
      ∀ v, L v = setTeodorescu (domainInner D) (fun y => fderiv ℝ Φ y v) x -
        teodorescuBoundaryTerm D Φ v x := by
  have hxc := notMem_closure_domainOuter_of_mem_domainInner D hx
  obtain ⟨δ, hδ, hδS⟩ := exists_le_norm_sub_of_notMem_closure hxc
  obtain ⟨L₂, hL₂, hL₂v⟩ := hasFDerivAt_setTeodorescu (isOpen_domainOuter D).measurableSet
    hΦ.continuous hΦs hδ hδS
  obtain ⟨L₁, hL₁, hL₁v⟩ := hasFDerivAt_setTeodorescu_univ hΦ hΦs x
  have hfun : setTeodorescu (domainInner D) Φ =
      fun y => setTeodorescu univ Φ y - setTeodorescu (domainOuter D) Φ y := by
    funext y
    rw [setTeodorescu_univ_eq_add D hΦ.continuous hΦs]
    abel
  refine ⟨L₁ - L₂, ?_, fun v => ?_⟩
  · rw [hfun]; exact hL₁.sub hL₂
  have hdc : Continuous fun y => fderiv ℝ Φ y v :=
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hds : HasCompactSupport fun y => fderiv ℝ Φ y v :=
    (hΦs.fderiv (𝕜 := ℝ)).mono fun y hy => by
      simp only [Function.mem_support] at hy ⊢
      exact fun h => hy (by rw [h, zero_apply])
  have hsub : closure (domainOuter D) ∩ tsupport Φ ⊆ {x}ᶜ := fun y hy h =>
    hxc (h ▸ hy.1)
  have hIBP := setIntegral_fderiv_domainOuter D isOpen_compl_singleton hΦs.isCompact
    (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) hsub
    ((contDiffOn_kernel_mul hΦ x)) v
  -- integrability over `Ω⁻`, through the compact support
  have hK : IsCompact (closure (domainOuter D) ∩ tsupport Φ) :=
    hΦs.isCompact.inter_left isClosed_closure
  have hint : ∀ {g : 𝕏 → ℭ}, ContinuousOn g (closure (domainOuter D) ∩ tsupport Φ) →
      (∀ y, y ∉ tsupport Φ → g y = 0) → IntegrableOn g (domainOuter D) := by
    intro g hg h0
    refine (integrableOn_of_continuousOn_inter_of_eq_zero isClosed_closure hΦs.isCompact hg
      fun y _ hy => h0 y hy).mono_set subset_closure
  have hint1 : IntegrableOn (fun y => 𝕄 (fderiv ℝ 𝐄 (y - x) v) (Φ y)) (domainOuter D) :=
    hint ((continuousOn_fderiv_kernel_mul hΦ.continuous x v).mono hsub)
      fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have hint2 : IntegrableOn (fun y => 𝕄 (𝐄 (y - x)) (fderiv ℝ Φ y v)) (domainOuter D) := by
    refine hint ?_ fun y hy => ?_
    · exact ((𝕄).continuous.comp_continuousOn
        ((continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution (n := n)).comp
          (by fun_prop) fun y hy => sub_ne_zero.2 (hsub hy))).clm_apply hdc.continuousOn
    · have : fderiv ℝ Φ y = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.1 hy).fderiv_eq]; simp
      simp [this]
  rw [setIntegral_congr_fun (isOpen_domainOuter D).measurableSet (g := fun y =>
      𝕄 (fderiv ℝ 𝐄 (y - x) v) (Φ y) + 𝕄 (𝐄 (y - x)) (fderiv ℝ Φ y v)) (fun y hy =>
      fderiv_kernel_mul_apply (fun h => hxc (by rw [← h]; exact subset_closure hy))
        (hΦ.differentiable one_ne_zero y) v), integral_add hint1 hint2] at hIBP
  have ha : ∫ y in domainOuter D, 𝕄 (fderiv ℝ 𝐄 (y - x) v) (Φ y) =
      -teodorescuBoundaryTerm D Φ v x -
        ∫ y in domainOuter D, 𝕄 (𝐄 (y - x)) (fderiv ℝ Φ y v) := by
    rw [teodorescuBoundaryTerm, ← hIBP]; abel
  rw [sub_apply, hL₁v, hL₂v, setTeodorescu_univ_eq_add D hdc hds, ha]
  simp only [setTeodorescu]
  abel

end TeodorescuDerivative

/-! ## The derivative formula and the boundary term as a Cauchy integral -/

section DerivativeFormula

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝐄" => cliffordCoordinates (fundamentalSolution (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- A smooth cutoff of compact support, equal to `1` on an open neighbourhood of
`closure Ω⁺`. -/
theorem exists_cutoff_domainInner : ∃ χ : 𝕏 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    ∃ V : Set 𝕏, IsOpen V ∧ closure (domainInner D) ⊆ V ∧ ∀ y ∈ V, χ y = 1 := by
  obtain ⟨δ, hδ, -, χ, hχ, hχs, -, -, hχ1⟩ :=
    exists_contDiff_cutoff (isCompact_closure_domainInner D) isOpen_univ (subset_univ _)
  exact ⟨χ, hχ, hχs, _, isOpen_thickening, self_subset_thickening hδ _, hχ1⟩

/-- For `f` continuous, `y ↦ E(y − x) f(y)` is integrable on `Ω⁺`. -/
theorem integrableOn_kernel_mul_domainInner {f : 𝕏 → ℭ} (hf : Continuous f) (x : 𝕏) :
    IntegrableOn (fun y => 𝕄 (𝐄 (y - x)) (f y)) (domainInner D) := by
  obtain ⟨χ, hχ, hχs, V, -, hV, hχ1⟩ := exists_cutoff_domainInner D
  have h := (integrable_fundamentalSolution_sub_mul (hχ.continuous.smul hf) (hχs.smul_right)
    x).integrableOn (s := domainInner D)
  refine h.congr_fun (fun y hy => ?_) (isOpen_domainInner D).measurableSet
  simp [hχ1 y (hV (subset_closure hy))]

/-- `T_{Ω⁺}` is additive on continuous densities. -/
theorem setTeodorescu_domainInner_sub {f g : 𝕏 → ℭ} (hf : Continuous f) (hg : Continuous g)
    (x : 𝕏) :
    setTeodorescu (domainInner D) (fun y => f y - g y) x =
      setTeodorescu (domainInner D) f x - setTeodorescu (domainInner D) g x := by
  simp only [setTeodorescu, map_sub]
  exact integral_sub (integrableOn_kernel_mul_domainInner D hf x)
    (integrableOn_kernel_mul_domainInner D hg x)

/-- `T_{Ω⁺}[Φ]` only depends on `Φ` on `Ω⁺`. -/
theorem setTeodorescu_domainInner_congr {f g : 𝕏 → ℭ} (h : EqOn f g (domainInner D)) :
    setTeodorescu (domainInner D) f = setTeodorescu (domainInner D) g := by
  funext x
  exact setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun y hy => by
    simp only [h hy]

/-- **The derivative formula**: for `Φ` of class `C¹` and `x ∉ ∂Ω`,
`∂_v T_{Ω⁺}[Φ](x) = T_{Ω⁺}[∂_v Φ](x) − ∫_{∂Ω} ⟪ν, v⟫ E(ζ − x) Φ(ζ) dσ(ζ)`. -/
theorem hasFDerivAt_setTeodorescu_domainInner {Φ : 𝕏 → ℭ} (hΦ : ContDiff ℝ 1 Φ) {x : 𝕏}
    (hx : x ∉ domainBoundary D) :
    ∃ L : 𝕏 →L[ℝ] ℭ, HasFDerivAt (setTeodorescu (domainInner D) Φ) L x ∧
      ∀ v, L v = setTeodorescu (domainInner D) (fun y => fderiv ℝ Φ y v) x -
        teodorescuBoundaryTerm D Φ v x := by
  obtain ⟨χ, hχ, hχs, V, hVo, hV, hχ1⟩ := exists_cutoff_domainInner D
  set Φ' : 𝕏 → ℭ := fun y => χ y • Φ y
  have hΦ' : ContDiff ℝ 1 Φ' := (hχ.of_le (by simp)).smul hΦ
  have hΦ's : HasCompactSupport Φ' := hχs.smul_right
  have heqV : EqOn Φ' Φ V := fun y hy => by simp [Φ', hχ1 y hy]
  have hT : setTeodorescu (domainInner D) Φ' = setTeodorescu (domainInner D) Φ :=
    setTeodorescu_domainInner_congr D fun y hy => heqV (hV (subset_closure hy))
  have hd : ∀ y ∈ V, fderiv ℝ Φ' y = fderiv ℝ Φ y := fun y hy =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hVo.mem_nhds hy) heqV)
  have hTd : ∀ v, setTeodorescu (domainInner D) (fun y => fderiv ℝ Φ' y v) =
      setTeodorescu (domainInner D) (fun y => fderiv ℝ Φ y v) := fun v =>
    setTeodorescu_domainInner_congr D fun y hy => by
      simp only [hd y (hV (subset_closure hy))]
  have hB : ∀ v, teodorescuBoundaryTerm D Φ' v x = teodorescuBoundaryTerm D Φ v x := by
    intro v
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    have := hV (domainBoundary_subset_closure_domainInner D
      ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ))
    simp only [heqV this]
  have key : ∃ L : 𝕏 →L[ℝ] ℭ, HasFDerivAt (setTeodorescu (domainInner D) Φ') L x ∧
      ∀ v, L v = setTeodorescu (domainInner D) (fun y => fderiv ℝ Φ' y v) x -
        teodorescuBoundaryTerm D Φ' v x := by
    rcases lt_trichotomy (D.ρ ((𝔢).symm x)) 0 with h | h | h
    · exact hasFDerivAt_setTeodorescu_domainInner_of_mem_domainInner D hΦ' hΦ's h
    · exact absurd h hx
    · exact hasFDerivAt_setTeodorescu_domainInner_of_mem_domainOuter D hΦ' hΦ's h
  obtain ⟨L, hL, hLv⟩ := key
  refine ⟨L, hT ▸ hL, fun v => ?_⟩
  rw [hLv, hTd, hB]

/-- The smooth Clifford vector field `y ↦ N(y)`, the collar extension of the normal. -/
def collarCliffordField (y : 𝕏) : 𝔸 :=
  CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 (D.collarField ((𝔢).symm y)))

/-- The density of the boundary term: `W_v[Φ] = −⟪N, v⟫ N Φ`, smooth, with `ν W_v[Φ] = ⟪ν, v⟫ Φ`
on `∂Ω`. -/
def boundaryTermDensity (Φ : 𝕏 → ℭ) (v : 𝕏) (y : 𝕏) : 𝔸 :=
  -(⟪D.collarField ((𝔢).symm y), (𝔢).symm v⟫_ℝ • (collarCliffordField D y * (𝔈).symm (Φ y)))

/-- `W_v[Φ]` in coordinates. -/
theorem cliffordCoordinates_boundaryTermDensity (Φ : 𝕏 → ℭ) (v y : 𝕏) :
    cliffordCoordinates (boundaryTermDensity D Φ v) y =
      -(⟪D.collarField ((𝔢).symm y), (𝔢).symm v⟫_ℝ •
        𝕄 (ckVectorCoordCLM (n + 1) (𝔢 (D.collarField ((𝔢).symm y)))) (Φ y)) := by
  rw [cliffordCoordinates_apply, boundaryTermDensity, map_neg, map_smul, ckVectorCoordCLM_apply,
    ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply, collarCliffordField]

/-- `W_v[Φ]` is smooth for `Φ` smooth. -/
theorem cliffordSmooth_boundaryTermDensity {Φ : 𝕏 → ℭ} (hΦ : ContDiff ℝ ∞ Φ) (v : 𝕏) :
    CliffordSmooth (boundaryTermDensity D Φ v) := by
  rw [cliffordSmooth_iff]
  have hN : ContDiff ℝ ∞ fun y : 𝕏 => D.collarField ((𝔢).symm y) :=
    D.contDiff_collarField.comp (𝔢).symm.contDiff
  have h : cliffordCoordinates (boundaryTermDensity D Φ v) = fun y =>
      -(⟪D.collarField ((𝔢).symm y), (𝔢).symm v⟫_ℝ •
        𝕄 (ckVectorCoordCLM (n + 1) (𝔢 (D.collarField ((𝔢).symm y)))) (Φ y)) :=
    funext (cliffordCoordinates_boundaryTermDensity D Φ v)
  rw [h]
  exact ((hN.inner ℝ contDiff_const).smul (((𝕄).contDiff.comp
    ((ckVectorCoordCLM (n + 1)).contDiff.comp ((𝔢).contDiff.comp hN))).clm_apply hΦ)).neg

/-- `ι(u)² = −‖u‖²` for `u ∈ ℝ^{n+1}`. -/
theorem ι_euclideanSpaceEquiv_mul_self (u : 𝔼) :
    CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) =
      algebraMap ℝ 𝔸 (-‖u‖ ^ 2) := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  simp [euclideanSpaceEquiv]

/-- On `∂Ω`, `E(ζ − x) ν(ζ) W_v[Φ](ζ) = ⟪ν, v⟫ E(ζ − x) Φ(ζ)` (in coordinates). -/
theorem coord_mul_cliffordNormal_boundaryTermDensity (Φ : 𝕏 → ℭ) (v x : 𝕏) {ζ : 𝔼}
    (hζ : ζ ∈ D.boundary) :
    𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - x) * cliffordNormal D ζ *
        boundaryTermDensity D Φ v (𝔢 ζ)) =
      ⟪D.normal ζ, (𝔢).symm v⟫_ℝ • 𝕄 (𝐄 (𝔢 ζ - x)) (Φ (𝔢 ζ)) := by
  have hN : D.collarField ζ = D.normal ζ := by
    rw [SmoothDomain.collarField, D.collarCutoff_eq_one (by
      rw [show D.ρ ζ = 0 from hζ, abs_zero]; exact (half_pos D.collarRadius_pos).le), one_smul]
  have hν := D.norm_normal_of_mem_boundary hζ
  simp only [boundaryTermDensity, collarCliffordField, ContinuousLinearEquiv.symm_apply_apply,
    hN, cliffordNormal]
  rw [mul_neg, mul_smul_comm, show ∀ a b c : 𝔸, a * b * (b * c) = a * (b * b) * c from
    fun a b c => by simp only [mul_assoc], ι_euclideanSpaceEquiv_mul_self, hν]
  rw [map_neg, map_smul, cliffordCoordinates_apply, ← cliffordMulCoord_apply,
    LinearEquiv.apply_symm_apply]
  simp [Algebra.algebraMap_eq_smul_one]

/-- **The boundary term is a Cauchy integral**: `B_v[Φ](x)` is the flux `∫ E(ζ − x) ν W_v[Φ] dσ`,
that is `C[W_v[Φ]](x)`. -/
theorem teodorescuBoundaryTerm_eq_boundaryFlux (Φ : 𝕏 → ℭ) (v x : 𝕏) :
    teodorescuBoundaryTerm D Φ v x =
      boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x))
        (boundaryTermDensity D Φ v) := by
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  exact (coord_mul_cliffordNormal_boundaryTermDensity D Φ v x hζ).symm

/-- The volume term of the Cauchy–Pompeiu formula is `T_{Ω⁺}` of the Dirac derivative. -/
theorem setIntegral_cliffordCoordinates_fundamentalSolution_mul (f : 𝕏 → 𝔸) (x : 𝕏) :
    ∫ y in domainInner D, cliffordCoordinates
        (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y =
      setTeodorescu (domainInner D) (cliffordCoordinates (smoothDirac f)) x := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cliffordCoordinates_apply, cliffordMulCoord_apply]

/-- `B_v[Φ] = W_v[Φ] + T_{Ω⁺}[D W_v[Φ]]` in `Ω⁺` (the Cauchy–Pompeiu formula). -/
theorem teodorescuBoundaryTerm_of_mem_domainInner {Φ : 𝕏 → ℭ} (hΦ : ContDiff ℝ ∞ Φ) (v : 𝕏)
    {x : 𝕏} (hx : x ∈ domainInner D) :
    teodorescuBoundaryTerm D Φ v x = cliffordCoordinates (boundaryTermDensity D Φ v) x +
      setTeodorescu (domainInner D) (cliffordCoordinates
        (smoothDirac (boundaryTermDensity D Φ v))) x := by
  have hW := cliffordSmooth_boundaryTermDensity D hΦ v
  have h := cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub D hx isOpen_univ
    (subset_univ _) (show CliffordContDiffOn 1 _ univ from (hW.of_le (by simp)).contDiffOn)
  rw [setIntegral_cliffordCoordinates_fundamentalSolution_mul] at h
  rw [teodorescuBoundaryTerm_eq_boundaryFlux, h]
  abel

/-- `B_v[Φ] = T_{Ω⁺}[D W_v[Φ]]` in `Ω⁻` (the Cauchy–Pompeiu formula). -/
theorem teodorescuBoundaryTerm_of_mem_domainOuter {Φ : 𝕏 → ℭ} (hΦ : ContDiff ℝ ∞ Φ) (v : 𝕏)
    {x : 𝕏} (hx : x ∈ domainOuter D) :
    teodorescuBoundaryTerm D Φ v x =
      setTeodorescu (domainInner D) (cliffordCoordinates
        (smoothDirac (boundaryTermDensity D Φ v))) x := by
  have hW := cliffordSmooth_boundaryTermDensity D hΦ v
  have h := boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter D hx isOpen_univ
    (subset_univ _) (show CliffordContDiffOn 1 _ univ from (hW.of_le (by simp)).contDiffOn)
  rw [setIntegral_cliffordCoordinates_fundamentalSolution_mul, sub_eq_zero] at h
  rw [teodorescuBoundaryTerm_eq_boundaryFlux, h]

end DerivativeFormula

/-! ## Derivatives extending to the closure: an induction scheme -/

section Induction

variable {m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous linear map on `ℝᵐ` in coordinates: `L v = ∑ⱼ vⱼ L eⱼ`. -/
theorem clm_apply_eq_sum_single {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (Fin m → ℝ) →L[ℝ] W) (v : Fin m → ℝ) :
    L v = ∑ j, v j • L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul]
  congr 1
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- **Derivatives extending to the closure, by induction**: let `P` be a class of functions on
an open `s ⊆ ℝᵐ`, differentiable on `s`, closed under the partial derivatives on `s`, whose
members extend continuously to `closure s`. Then every iterated derivative `D^k g` of a member
`g` extends continuously to `closure s`. The induction runs over finite families
`y ↦ A (g₁ y, …, g_N y)`, `A` continuous linear with values in any normed space, to absorb the
operator-valued derivatives. -/
theorem exists_continuousOn_iteratedFDeriv_of_forall {s : Set (Fin m → ℝ)} (hs : IsOpen s)
    (P : ((Fin m → ℝ) → V) → Prop)
    (hdiff : ∀ g, P g → ∀ y ∈ s, DifferentiableAt ℝ g y)
    (hderiv : ∀ g, P g → ∀ j : Fin m, ∃ g', P g' ∧
      ∀ y ∈ s, fderiv ℝ g y (Pi.single j 1) = g' y)
    (hext : ∀ g, P g → ∃ G : (Fin m → ℝ) → V, ContinuousOn G (closure s) ∧ EqOn g G s)
    {g : (Fin m → ℝ) → V} (hg : P g) (k : ℕ) :
    ∃ G : (Fin m → ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin m → ℝ) V,
      ContinuousOn G (closure s) ∧ EqOn (iteratedFDeriv ℝ k g) G s := by
  have key : ∀ k : ℕ, ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : Type)
      [Fintype ι] (A : (ι → V) →L[ℝ] F) (g : ι → (Fin m → ℝ) → V), (∀ i, P (g i)) →
      ∀ f : (Fin m → ℝ) → F, EqOn f (fun y => A fun i => g i y) s →
      ∃ G : (Fin m → ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin m → ℝ) F,
        ContinuousOn G (closure s) ∧ EqOn (iteratedFDeriv ℝ k f) G s := by
    intro k
    induction k with
    | zero =>
      intro F _ _ ι _ A g hg f hf
      choose G hGc hGe using fun i => hext (g i) (hg i)
      refine ⟨fun y => (continuousMultilinearCurryFin0 ℝ (Fin m → ℝ) F).symm (A fun i => G i y),
        ?_, fun y hy => ?_⟩
      · exact (continuousMultilinearCurryFin0 ℝ (Fin m → ℝ) F).symm.continuous.comp_continuousOn
          (A.continuous.comp_continuousOn (continuousOn_pi.2 hGc))
      · rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hf hy]
        simp only [fun i => hGe i hy]
    | succ k ih =>
      intro F _ _ ι _ A g hg f hf
      choose g' hg' hg'e using fun p : ι × Fin m => hderiv (g p.1) (hg p.1) p.2
      set A' : (ι × Fin m → V) →L[ℝ] ((Fin m → ℝ) →L[ℝ] F) :=
        ∑ j, (ContinuousLinearMap.smulRightL ℝ (Fin m → ℝ) F (ContinuousLinearMap.proj j)).comp
          (A.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i, j)))
      have hfd : EqOn (fderiv ℝ f) (fun y => A' fun p => g' p y) s := by
        intro y hy
        have hev : f =ᶠ[𝓝 y] fun y => A fun i => g i y :=
          Filter.eventuallyEq_of_mem (hs.mem_nhds hy) hf
        have hpi : HasFDerivAt (fun y i => g i y)
            (ContinuousLinearMap.pi fun i => fderiv ℝ (g i) y) y :=
          hasFDerivAt_pi.2 fun i => (hdiff (g i) (hg i) y hy).hasFDerivAt
        rw [hev.fderiv_eq, show fderiv ℝ (fun y => A fun i => g i y) y = _ from
          (A.hasFDerivAt.comp y hpi).fderiv]
        ext1 v
        simp only [A', ContinuousLinearMap.comp_apply, FunLike.coe_sum,
          Finset.sum_apply]
        simp
        have : (fun i => fderiv ℝ (g i) y v) = ∑ j, v j • fun i => g' (i, j) y := by
          ext i
          rw [clm_apply_eq_sum_single, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hg'e (i, j) y hy]
          rfl
        rw [this, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
      obtain ⟨G, hGc, hGe⟩ := ih ((Fin m → ℝ) →L[ℝ] F) (ι × Fin m) A' g' hg' (fderiv ℝ f) hfd
      refine ⟨fun y => (continuousMultilinearCurryRightEquiv' ℝ k (Fin m → ℝ) F).symm (G y),
        (continuousMultilinearCurryRightEquiv' ℝ k (Fin m → ℝ) F).symm.continuous.comp_continuousOn
          hGc, fun y hy => ?_⟩
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      exact congrArg _ (hGe hy)
  exact key k V Unit (ContinuousLinearMap.proj ()) (fun _ => g) (fun _ => hg) g fun _ _ => rfl

end Induction

/-! ## The classes `S + T_{Ω⁺}[Φ]` on `Ω⁺` and on `Ω⁻` -/

section Classes

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝐄" => cliffordCoordinates (fundamentalSolution (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- A `C¹` function is Lipschitz on the compact boundary. -/
theorem exists_lipschitzOnWith_boundary {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {h : 𝔼 → W} (hh : ContDiff ℝ 1 h) : ∃ L, LipschitzOnWith L h D.boundary := by
  obtain ⟨R, hR⟩ := D.isCompact_boundary.isBounded.subset_closedBall (0 : 𝔼)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔼) R).exists_bound_of_continuousOn
    (hh.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C.toNNReal, (Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ => hh.differentiable one_ne_zero x) (fun x hx => ?_) (convex_closedBall 0 R)).mono
    hR⟩
  rw [Real.le_toNNReal_iff_coe_le ((norm_nonneg _).trans (hC x hx)), coe_nnNorm]
  exact hC x hx

/-- The trace on `∂Ω` of a `C¹` function on `ℝ^{n+1}` is Lipschitz (in coordinates). -/
theorem exists_lipschitzOnWith_boundary_comp {f : 𝕏 → 𝔸} (hf : CliffordContDiff 1 f) :
    ∃ L, LipschitzOnWith L (fun ζ => 𝔈 (f (𝔢 ζ))) D.boundary :=
  exists_lipschitzOnWith_boundary D (h := fun ζ => cliffordCoordinates f (𝔢 ζ))
    ((cliffordContDiff_iff.1 hf).comp (𝔢).contDiff)

/-- **`T_{Ω⁺}[Φ]` extends continuously to `closure Ω⁺` and to `closure Ω⁻`**, `n + 1 ≥ 2`, `Φ` of
class `C¹`: with `D f = Φ` near `closure Ω⁺` (the Teodorescu transform), the Cauchy–Pompeiu
formula gives `T_{Ω⁺}[Φ] = C[f] − f` in `Ω⁺` and `T_{Ω⁺}[Φ] = C[f]` in `Ω⁻`, and `C[f]`
extends by the Plemelj–Sokhotzki formulas. -/
theorem exists_continuousOn_setTeodorescu (hn : 2 ≤ n + 1) {Φ : 𝕏 → ℭ}
    (hΦ : ContDiff ℝ 1 Φ) :
    (∃ G : 𝕏 → ℭ, ContinuousOn G (closure (domainInner D)) ∧
      EqOn (setTeodorescu (domainInner D) Φ) G (domainInner D)) ∧
    (∃ G : 𝕏 → ℭ, ContinuousOn G (closure (domainOuter D)) ∧
      EqOn (setTeodorescu (domainInner D) Φ) G (domainOuter D)) := by
  have hg : CliffordContDiffOn 1 (fun y => (𝔈).symm (Φ y)) univ := by
    have : cliffordCoordinates (fun y => (𝔈).symm (Φ y)) = Φ := by
      funext y; simp [cliffordCoordinates_apply]
    unfold CliffordContDiffOn; rw [this]; exact hΦ.contDiffOn
  obtain ⟨V, -, hKV, -, f, hf, hDf⟩ :=
    exists_smoothDirac_eq_of_compact (isCompact_closure_domainInner D) isOpen_univ
      (subset_univ _) hg
  have hf' : CliffordContDiff 1 f := cliffordContDiffOn_univ.1 hf
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_boundary_comp D hf'
  have hT : setTeodorescu (domainInner D) (cliffordCoordinates (smoothDirac f)) =
      setTeodorescu (domainInner D) Φ :=
    setTeodorescu_domainInner_congr D fun y hy => by
      simp [cliffordCoordinates_apply, hDf y (hKV (subset_closure hy))]
  have hfc : Continuous (cliffordCoordinates f) := (cliffordContDiff_iff.1 hf').continuous
  constructor
  · refine ⟨fun y => cliffordCoordinates (hypersurfaceCauchyInnerExt D fun ζ => f (𝔢 ζ)) y -
      cliffordCoordinates f y, (continuousOn_hypersurfaceCauchyInnerExt D hn hL).sub
        hfc.continuousOn, fun y hy => ?_⟩
    have h := cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub D hy isOpen_univ
      (subset_univ _) hf
    rw [setIntegral_cliffordCoordinates_fundamentalSolution_mul, hT,
      ← cliffordCoordinates_hypersurfaceCauchy_comp] at h
    have hyb : (𝔢).symm y ∉ D.boundary := notMem_domainBoundary_of_mem_domainInner D hy
    have hE : hypersurfaceCauchyInnerExt D (fun ζ => f (𝔢 ζ)) y =
        hypersurfaceCauchy D (fun ζ => f (𝔢 ζ)) y := by
      simp only [hypersurfaceCauchyInnerExt, hyb, ite_false]
    show _ = cliffordCoordinates _ y - _
    rw [cliffordCoordinates_apply, hE, ← cliffordCoordinates_apply, h]; abel
  · refine ⟨cliffordCoordinates (hypersurfaceCauchyOuterExt D fun ζ => f (𝔢 ζ)),
      continuousOn_hypersurfaceCauchyOuterExt D hn hL, fun y hy => ?_⟩
    have h := boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter D hy isOpen_univ
      (subset_univ _) hf
    rw [setIntegral_cliffordCoordinates_fundamentalSolution_mul, hT,
      ← cliffordCoordinates_hypersurfaceCauchy_comp, sub_eq_zero] at h
    have hyb : (𝔢).symm y ∉ D.boundary := notMem_domainBoundary_of_mem_domainOuter D hy
    simp only [cliffordCoordinates_apply, hypersurfaceCauchyOuterExt, hyb, ite_false] at h ⊢
    exact h.symm

/-- The class `𝒜⁺` of functions equal in `Ω⁺` to `S + T_{Ω⁺}[Φ]`, `S` and `Φ` smooth on
`ℝ^{n+1}`. -/
def TeodorescuInnerClass (g : 𝕏 → ℭ) : Prop :=
  ∃ S Φ : 𝕏 → ℭ, ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ Φ ∧
    ∀ y ∈ domainInner D, g y = S y + setTeodorescu (domainInner D) Φ y

/-- The class `𝒜⁻` of functions equal in `Ω⁻` to `S + T_{Ω⁺}[Φ]`, `S` and `Φ` smooth on
`ℝ^{n+1}`. -/
def TeodorescuOuterClass (g : 𝕏 → ℭ) : Prop :=
  ∃ S Φ : 𝕏 → ℭ, ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ Φ ∧
    ∀ y ∈ domainOuter D, g y = S y + setTeodorescu (domainInner D) Φ y

/-- The derivative of a smooth function in a fixed direction is smooth. -/
theorem contDiff_fderiv_apply_of_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : 𝕏 → W} (hS : ContDiff ℝ ∞ S) (v : 𝕏) : ContDiff ℝ ∞ fun y => fderiv ℝ S y v :=
  (hS.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The derivative of `S + T_{Ω⁺}[Φ]` off `∂Ω`, with the boundary term
`B_v[Φ] = C[W_v[Φ]]` expanded by the Cauchy–Pompeiu formula. -/
theorem hasFDerivAt_add_setTeodorescu {S Φ : 𝕏 → ℭ} (hS : ContDiff ℝ ∞ S)
    (hΦ : ContDiff ℝ ∞ Φ) {x : 𝕏} (hx : x ∉ domainBoundary D) :
    ∃ L : 𝕏 →L[ℝ] ℭ, HasFDerivAt (fun y => S y + setTeodorescu (domainInner D) Φ y) L x ∧
      ∀ v, L v = fderiv ℝ S x v + setTeodorescu (domainInner D) (fun y => fderiv ℝ Φ y v) x -
        teodorescuBoundaryTerm D Φ v x := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_setTeodorescu_domainInner D (hΦ.of_le (by simp)) hx
  refine ⟨fderiv ℝ S x + L, ((hS.differentiable (by simp)) x).hasFDerivAt.add hL,
    fun v => ?_⟩
  rw [add_apply, hLv]
  abel

/-- **`𝒜⁺` is closed under differentiation**, with differentiable members. -/
theorem TeodorescuInnerClass.deriv {g : 𝕏 → ℭ} (hg : TeodorescuInnerClass D g) :
    (∀ y ∈ domainInner D, DifferentiableAt ℝ g y) ∧
      ∀ v, ∃ g', TeodorescuInnerClass D g' ∧ ∀ y ∈ domainInner D, fderiv ℝ g y v = g' y := by
  obtain ⟨S, Φ, hS, hΦ, hg⟩ := hg
  have hev : ∀ y ∈ domainInner D,
      g =ᶠ[𝓝 y] fun y => S y + setTeodorescu (domainInner D) Φ y := fun y hy =>
    Filter.eventuallyEq_of_mem ((isOpen_domainInner D).mem_nhds hy) hg
  refine ⟨fun y hy => ?_, fun v => ?_⟩
  · obtain ⟨L, hL, -⟩ := hasFDerivAt_add_setTeodorescu D hS hΦ
      (notMem_domainBoundary_of_mem_domainInner D hy)
    exact (hL.congr_of_eventuallyEq (hev y hy)).differentiableAt
  have hW := cliffordSmooth_boundaryTermDensity D hΦ v
  have hDW : ContDiff ℝ ∞ (cliffordCoordinates (smoothDirac (boundaryTermDensity D Φ v))) :=
    hW.smoothDirac
  refine ⟨fun y => (fderiv ℝ S y v - cliffordCoordinates (boundaryTermDensity D Φ v) y) +
      setTeodorescu (domainInner D) (fun y => fderiv ℝ Φ y v -
        cliffordCoordinates (smoothDirac (boundaryTermDensity D Φ v)) y) y,
    ⟨_, _, (contDiff_fderiv_apply_of_contDiff hS v).sub hW,
      (contDiff_fderiv_apply_of_contDiff hΦ v).sub hDW,
      fun _ _ => rfl⟩, fun y hy => ?_⟩
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_add_setTeodorescu D hS hΦ
    (notMem_domainBoundary_of_mem_domainInner D hy)
  rw [(hL.congr_of_eventuallyEq (hev y hy)).fderiv, hLv,
    teodorescuBoundaryTerm_of_mem_domainInner D hΦ v hy]
  beta_reduce
  rw [setTeodorescu_domainInner_sub D ((contDiff_fderiv_apply_of_contDiff hΦ v).continuous)
    hDW.continuous]
  abel

/-- **`𝒜⁻` is closed under differentiation**, with differentiable members. -/
theorem TeodorescuOuterClass.deriv {g : 𝕏 → ℭ} (hg : TeodorescuOuterClass D g) :
    (∀ y ∈ domainOuter D, DifferentiableAt ℝ g y) ∧
      ∀ v, ∃ g', TeodorescuOuterClass D g' ∧ ∀ y ∈ domainOuter D, fderiv ℝ g y v = g' y := by
  obtain ⟨S, Φ, hS, hΦ, hg⟩ := hg
  have hev : ∀ y ∈ domainOuter D,
      g =ᶠ[𝓝 y] fun y => S y + setTeodorescu (domainInner D) Φ y := fun y hy =>
    Filter.eventuallyEq_of_mem ((isOpen_domainOuter D).mem_nhds hy) hg
  refine ⟨fun y hy => ?_, fun v => ?_⟩
  · obtain ⟨L, hL, -⟩ := hasFDerivAt_add_setTeodorescu D hS hΦ
      (notMem_domainBoundary_of_mem_domainOuter D hy)
    exact (hL.congr_of_eventuallyEq (hev y hy)).differentiableAt
  have hW := cliffordSmooth_boundaryTermDensity D hΦ v
  have hDW : ContDiff ℝ ∞ (cliffordCoordinates (smoothDirac (boundaryTermDensity D Φ v))) :=
    hW.smoothDirac
  refine ⟨fun y => fderiv ℝ S y v + setTeodorescu (domainInner D) (fun y => fderiv ℝ Φ y v -
        cliffordCoordinates (smoothDirac (boundaryTermDensity D Φ v)) y) y,
    ⟨_, _, contDiff_fderiv_apply_of_contDiff hS v, (contDiff_fderiv_apply_of_contDiff hΦ v).sub hDW,
      fun _ _ => rfl⟩, fun y hy => ?_⟩
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_add_setTeodorescu D hS hΦ
    (notMem_domainBoundary_of_mem_domainOuter D hy)
  rw [(hL.congr_of_eventuallyEq (hev y hy)).fderiv, hLv,
    teodorescuBoundaryTerm_of_mem_domainOuter D hΦ v hy]
  beta_reduce
  rw [setTeodorescu_domainInner_sub D ((contDiff_fderiv_apply_of_contDiff hΦ v).continuous)
    hDW.continuous]
  abel

/-- Members of `𝒜⁺` extend continuously to `closure Ω⁺`, `n + 1 ≥ 2`. -/
theorem TeodorescuInnerClass.exists_continuousOn (hn : 2 ≤ n + 1) {g : 𝕏 → ℭ}
    (hg : TeodorescuInnerClass D g) :
    ∃ G : 𝕏 → ℭ, ContinuousOn G (closure (domainInner D)) ∧ EqOn g G (domainInner D) := by
  obtain ⟨S, Φ, hS, hΦ, hg⟩ := hg
  obtain ⟨⟨G, hGc, hGe⟩, -⟩ := exists_continuousOn_setTeodorescu D hn (hΦ.of_le (by simp))
  exact ⟨fun y => S y + G y, hS.continuous.continuousOn.add hGc, fun y hy => by
    rw [hg y hy, hGe hy]⟩

/-- Members of `𝒜⁻` extend continuously to `closure Ω⁻`, `n + 1 ≥ 2`. -/
theorem TeodorescuOuterClass.exists_continuousOn (hn : 2 ≤ n + 1) {g : 𝕏 → ℭ}
    (hg : TeodorescuOuterClass D g) :
    ∃ G : 𝕏 → ℭ, ContinuousOn G (closure (domainOuter D)) ∧ EqOn g G (domainOuter D) := by
  obtain ⟨S, Φ, hS, hΦ, hg⟩ := hg
  obtain ⟨-, ⟨G, hGc, hGe⟩⟩ := exists_continuousOn_setTeodorescu D hn (hΦ.of_le (by simp))
  exact ⟨fun y => S y + G y, hS.continuous.continuousOn.add hGc, fun y hy => by
    rw [hg y hy, hGe hy]⟩

/-- **Every derivative of a member of `𝒜⁺` extends continuously to `closure Ω⁺`.** -/
theorem TeodorescuInnerClass.exists_continuousOn_iteratedFDeriv (hn : 2 ≤ n + 1) {g : 𝕏 → ℭ}
    (hg : TeodorescuInnerClass D g) (k : ℕ) :
    ∃ G : 𝕏 → ContinuousMultilinearMap ℝ (fun _ : Fin k => 𝕏) ℭ,
      ContinuousOn G (closure (domainInner D)) ∧
        EqOn (iteratedFDeriv ℝ k g) G (domainInner D) :=
  exists_continuousOn_iteratedFDeriv_of_forall (isOpen_domainInner D) (TeodorescuInnerClass D)
    (fun _ h => (h.deriv D).1) (fun _ h _ => (h.deriv D).2 _)
    (fun _ h => h.exists_continuousOn D hn) hg k

/-- **Every derivative of a member of `𝒜⁻` extends continuously to `closure Ω⁻`.** -/
theorem TeodorescuOuterClass.exists_continuousOn_iteratedFDeriv (hn : 2 ≤ n + 1) {g : 𝕏 → ℭ}
    (hg : TeodorescuOuterClass D g) (k : ℕ) :
    ∃ G : 𝕏 → ContinuousMultilinearMap ℝ (fun _ : Fin k => 𝕏) ℭ,
      ContinuousOn G (closure (domainOuter D)) ∧
        EqOn (iteratedFDeriv ℝ k g) G (domainOuter D) :=
  exists_continuousOn_iteratedFDeriv_of_forall (isOpen_domainOuter D) (TeodorescuOuterClass D)
    (fun _ h => (h.deriv D).1) (fun _ h _ => (h.deriv D).2 _)
    (fun _ h => h.exists_continuousOn D hn) hg k

end Classes

/-! ## `C` maps `C^∞(∂Ω)` into `M^∞(Ω^±)` -/

section MInfinity

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **`M^∞(Ω⁺)`** [BDeS08, p. 7]: the functions monogenic in `Ω⁺` all of whose derivatives
extend continuously to `closure Ω⁺` (`C^∞(closure Ω⁺)` in the textbook sense, in coordinates). -/
def MInfinityInner (g : 𝕏 → 𝔸) : Prop :=
  SmoothMonogenicOnNhd g (domainInner D) ∧ ∀ k : ℕ,
    ∃ G : 𝕏 → ContinuousMultilinearMap ℝ (fun _ : Fin k => 𝕏) ℭ,
      ContinuousOn G (closure (domainInner D)) ∧
        EqOn (iteratedFDeriv ℝ k (cliffordCoordinates g)) G (domainInner D)

/-- **`M^∞(Ω⁻)`** [BDeS08, p. 7]: the functions monogenic in `Ω⁻`, vanishing at infinity, all
of whose derivatives extend continuously to `closure Ω⁻`. -/
def MInfinityOuter (g : 𝕏 → 𝔸) : Prop :=
  SmoothMonogenicOnNhd g (domainOuter D) ∧ (∀ k : ℕ,
    ∃ G : 𝕏 → ContinuousMultilinearMap ℝ (fun _ : Fin k => 𝕏) ℭ,
      ContinuousOn G (closure (domainOuter D)) ∧
        EqOn (iteratedFDeriv ℝ k (cliffordCoordinates g)) G (domainOuter D)) ∧
    Tendsto (cliffordCoordinates g) (cocompact 𝕏) (𝓝 0)

/-- The trace of a smooth function is integrable for the surface measure. -/
theorem integrable_coord_comp {U : 𝕏 → 𝔸} (hU : CliffordSmooth U) :
    Integrable (fun ζ => 𝔈 (U (𝔢 ζ))) D.surfaceMeasure :=
  D.integrable_of_continuousOn
    (((cliffordSmooth_iff.1 hU).continuous.comp (𝔢).continuous).continuousOn)

/-- In `Ω⁺`, `C[U|∂Ω] = U + T_{Ω⁺}[D U]` (the Cauchy–Pompeiu formula). -/
theorem teodorescuInnerClass_hypersurfaceCauchy {U : 𝕏 → 𝔸} (hU : CliffordSmooth U) :
    TeodorescuInnerClass D (cliffordCoordinates (hypersurfaceCauchy D fun ζ => U (𝔢 ζ))) := by
  refine ⟨cliffordCoordinates U, cliffordCoordinates (smoothDirac U), hU, hU.smoothDirac,
    fun y hy => ?_⟩
  have h := cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub D hy isOpen_univ
    (subset_univ _) (show CliffordContDiffOn 1 U univ from
      ((cliffordSmooth_iff.1 hU).of_le (by simp)).contDiffOn)
  rw [setIntegral_cliffordCoordinates_fundamentalSolution_mul,
    ← cliffordCoordinates_hypersurfaceCauchy_comp] at h
  rw [h]; abel

/-- In `Ω⁻`, `C[U|∂Ω] = T_{Ω⁺}[D U]` (the Cauchy–Pompeiu formula). -/
theorem teodorescuOuterClass_hypersurfaceCauchy {U : 𝕏 → 𝔸} (hU : CliffordSmooth U) :
    TeodorescuOuterClass D (cliffordCoordinates (hypersurfaceCauchy D fun ζ => U (𝔢 ζ))) := by
  refine ⟨0, cliffordCoordinates (smoothDirac U), contDiff_const, hU.smoothDirac,
    fun y hy => ?_⟩
  have h := boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter D hy isOpen_univ
    (subset_univ _) (show CliffordContDiffOn 1 U univ from
      ((cliffordSmooth_iff.1 hU).of_le (by simp)).contDiffOn)
  rw [setIntegral_cliffordCoordinates_fundamentalSolution_mul,
    ← cliffordCoordinates_hypersurfaceCauchy_comp, sub_eq_zero] at h
  rw [h, Pi.zero_apply, zero_add]

/-- **The Cauchy integral maps `C^∞(∂Ω)` into `M^∞(Ω⁺)`** [BDeS08, p. 7], `n + 1 ≥ 2`: for `U`
smooth on `ℝ^{n+1}`, `C[U|∂Ω]` is monogenic in `Ω⁺` and all its derivatives extend continuously
to `closure Ω⁺`. -/
theorem mInfinityInner_hypersurfaceCauchy (hn : 2 ≤ n + 1) {U : 𝕏 → 𝔸} (hU : CliffordSmooth U) :
    MInfinityInner D (hypersurfaceCauchy D fun ζ => U (𝔢 ζ)) :=
  ⟨(smoothMonogenicOnNhd_hypersurfaceCauchy D hn (integrable_coord_comp D hU)).mono
      fun _ hy => notMem_domainBoundary_of_mem_domainInner D hy,
    (teodorescuInnerClass_hypersurfaceCauchy D hU).exists_continuousOn_iteratedFDeriv D hn⟩

/-- **The Cauchy integral maps `C^∞(∂Ω)` into `M^∞(Ω⁻)`** [BDeS08, p. 7], `n + 1 ≥ 2`: for `U`
smooth on `ℝ^{n+1}`, `C[U|∂Ω]` is monogenic in `Ω⁻`, vanishes at infinity, and all its
derivatives extend continuously to `closure Ω⁻`. -/
theorem mInfinityOuter_hypersurfaceCauchy (hn : 2 ≤ n + 1) {U : 𝕏 → 𝔸} (hU : CliffordSmooth U) :
    MInfinityOuter D (hypersurfaceCauchy D fun ζ => U (𝔢 ζ)) :=
  ⟨(smoothMonogenicOnNhd_hypersurfaceCauchy D hn (integrable_coord_comp D hU)).mono
      fun _ hy => notMem_domainBoundary_of_mem_domainOuter D hy,
    (teodorescuOuterClass_hypersurfaceCauchy D hU).exists_continuousOn_iteratedFDeriv D hn,
    tendsto_hypersurfaceCauchy_cocompact D hn (integrable_coord_comp D hU)⟩

end MInfinity

/-! ## Smoothness up to the boundary -/

section UpToBoundary

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- **The segment condition** for `s` at `x` with direction `e`: for `y₁, y₂ ∈ closure s` near `x`
and `K ‖y₁ − y₂‖² ≤ τ ≤ r`, `τ > 0`, the segment `[y₁ − τe, y₂ − τe]` lies in `s`. -/
def SegmentCondition (s : Set X) (x e : X) (K r : ℝ) : Prop :=
  ∀ y₁ ∈ closure s, ∀ y₂ ∈ closure s, ‖y₁ - x‖ < r → ‖y₂ - x‖ < r → ∀ τ : ℝ, 0 < τ → τ ≤ r →
    K * ‖y₁ - y₂‖ ^ 2 ≤ τ → segment ℝ (y₁ - τ • e) (y₂ - τ • e) ⊆ s

/-- A normal segment estimate: for `F` continuous on `{y − σe : 0 ≤ σ ≤ τ}` and differentiable
with `‖F'‖ ≤ M` on `{y − σe : 0 < σ ≤ τ}`, `‖F y − F(y − τe)‖ ≤ M ‖e‖ τ`. -/
theorem norm_sub_le_of_normal_segment {F : X → Y} {L : X → X →L[ℝ] Y} {y e : X} {τ M : ℝ}
    (hτ : 0 ≤ τ) (hFc : ContinuousOn (fun σ : ℝ => F (y - σ • e)) (Icc 0 τ))
    (hd : ∀ σ ∈ Ioc 0 τ, HasFDerivAt F (L (y - σ • e)) (y - σ • e))
    (hM : ∀ σ ∈ Ioc 0 τ, ‖L (y - σ • e)‖ ≤ M) :
    ‖F y - F (y - τ • e)‖ ≤ M * ‖e‖ * τ := by
  set ψ : ℝ → Y := fun t => F (y - (τ - t) • e)
  have hψc : ContinuousOn ψ (Icc 0 τ) := by
    have h := hFc.comp (continuous_const.sub continuous_id).continuousOn
      (fun t (ht : t ∈ Icc 0 τ) =>
        show τ - t ∈ Icc 0 τ from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    exact h
  have hψd : ∀ t ∈ Ico 0 τ, HasDerivWithinAt ψ (L (y - (τ - t) • e) e) (Ici t) t := by
    intro t ht
    have hσ : τ - t ∈ Ioc 0 τ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hp : HasDerivAt (fun t : ℝ => y - (τ - t) • e) e t := by
      have := ((hasDerivAt_id t).const_sub τ).smul_const e
      simpa using this.const_sub y
    exact ((hd _ hσ).comp_hasDerivAt t hp).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hψc hψd (fun t ht =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hM _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (norm_nonneg _))) τ ⟨hτ, le_rfl⟩
  simpa [ψ] using h

/-- **Differentiability up to the boundary under the segment condition**: for `F` continuous on
`closure s`, differentiable on `s` with derivative `L` continuous on `closure s`, and `s`
satisfying the segment condition at `x ∈ closure s`, `F` has derivative `L x` within
`closure s` at `x`. The increment `F y − F x` is compared with the increment between the shifted
points `y − τe`, `x − τe`, `τ = K ‖y − x‖²`, whose segment lies in `s`. -/
theorem hasFDerivWithinAt_closure_of_segmentCondition {s : Set X} {F : X → Y}
    {L : X → X →L[ℝ] Y} {x e : X} {K r : ℝ} (hx : x ∈ closure s) (hK : 0 < K) (hr : 0 < r)
    (hseg : SegmentCondition s x e K r) (hF : ∀ z ∈ s, HasFDerivAt F (L z) z)
    (hFc : ContinuousOn F (closure s)) (hLc : ContinuousOn L (closure s)) :
    HasFDerivWithinAt F (L x) (closure s) x := by
  refine HasFDerivWithinAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  -- a bound for `L` and the modulus of continuity at `x`
  obtain ⟨ρ₀, hρ₀, hL₀⟩ := Metric.continuousWithinAt_iff.1 (hLc x hx) 1 one_pos
  obtain ⟨ρ₁, hρ₁, hL₁⟩ := Metric.continuousWithinAt_iff.1 (hLc x hx) (c / 2) (half_pos hc)
  set M := ‖L x‖ + 1
  have hM : ∀ z ∈ closure s, ‖z - x‖ < ρ₀ → ‖L z‖ ≤ M := fun z hz hzx => by
    have := hL₀ hz (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at this
    have h2 : ‖L z‖ ≤ ‖L z - L x‖ + ‖L x‖ := by
      calc ‖L z‖ = ‖(L z - L x) + L x‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    simp only [M]; linarith
  set A := ‖e‖
  -- the radius
  set ρ := min ρ₀ ρ₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  obtain ⟨η, hη, hηr, hηK, hηρ, hηc⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ r ∧ K * η ^ 2 ≤ r ∧
      η + K * η ^ 2 * A < ρ ∧ 2 * M * A * K * η ≤ c / 2 := by
    have hM0 : 0 < M := by positivity
    set η₀ := min (min r (min (r / K).sqrt 1)) (min (ρ / (2 * (1 + K * A)))
      (c / (4 * M * (A + 1) * K)))
    have hη₀ : 0 < η₀ := by positivity
    have hη₁ : η₀ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨η₀, hη₀, (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
    · have h : η₀ ≤ (r / K).sqrt :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : η₀ ^ 2 ≤ r / K := by
        calc η₀ ^ 2 ≤ (r / K).sqrt ^ 2 := pow_le_pow_left₀ hη₀.le h 2
          _ = r / K := Real.sq_sqrt (by positivity)
      rw [le_div_iff₀ hK] at h2
      linarith
    · have h : η₀ ≤ ρ / (2 * (1 + K * A)) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : η₀ ^ 2 ≤ η₀ := by nlinarith
      have hA : 0 ≤ A := norm_nonneg _
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hK.le hA)]
    · have h : η₀ ≤ c / (4 * M * (A + 1) * K) := (min_le_right _ _).trans (min_le_right _ _)
      have hA : 0 ≤ A := norm_nonneg _
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds x hη] with y hyx hy
  rw [mem_ball, dist_eq_norm] at hyx
  by_cases hyx0 : y = x
  · subst hyx0; simp
  have hd0 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx0)
  set τ := K * ‖y - x‖ ^ 2
  have hτ : 0 < τ := by positivity
  have hτη : τ ≤ K * η ^ 2 := by
    show K * ‖y - x‖ ^ 2 ≤ K * η ^ 2
    gcongr
  have hτr : τ ≤ r := hτη.trans hηK
  have hxx : ‖x - x‖ < r := by simp [hr]
  have hyr : ‖y - x‖ < r := hyx.trans_le hηr
  -- the distance to `x` of the shifted points
  have hshift : ∀ z : X, ‖z - x‖ ≤ ‖y - x‖ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ τ →
      ‖(z - σ • e) - x‖ < ρ := fun z hz σ hσ0 hστ => by
    calc ‖(z - σ • e) - x‖ = ‖(z - x) - σ • e‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖σ • e‖ := norm_sub_le _ _
      _ ≤ ‖y - x‖ + τ * A := by
          rw [norm_smul, Real.norm_of_nonneg hσ0]
          gcongr
      _ ≤ η + K * η ^ 2 * A := by gcongr
      _ < ρ := hηρ
  -- the normal segments
  have hnormal : ∀ z ∈ closure s, ‖z - x‖ ≤ ‖y - x‖ → ‖F z - F (z - τ • e)‖ ≤ M * A * τ := by
    intro z hz hzx
    have hzr : ‖z - x‖ < r := hzx.trans_lt hyr
    have hmem : ∀ σ ∈ Ioc (0 : ℝ) τ, z - σ • e ∈ s := fun σ hσ => by
      have h := hseg z hz z hz hzr hzr σ hσ.1 (hσ.2.trans hτr) (by simp [hσ.1.le])
      rw [segment_same] at h
      exact h rfl
    refine norm_sub_le_of_normal_segment hτ.le ?_ (fun σ hσ => hF _ (hmem σ hσ))
      (fun σ hσ => hM _ (subset_closure (hmem σ hσ))
        ((hshift z hzx σ hσ.1.le hσ.2).trans_le (min_le_left _ _)))
    refine hFc.comp (by fun_prop) fun σ hσ => ?_
    rcases hσ.1.eq_or_lt with h | h
    · simp [← h, hz]
    · exact subset_closure (hmem σ ⟨h, hσ.2⟩)
  -- the shifted segment
  have hseg' := hseg x hx y hy hxx hyr τ hτ hτr (by rw [norm_sub_rev])
  have hmid : ‖(F (y - τ • e) - L x (y - τ • e)) - (F (x - τ • e) - L x (x - τ • e))‖ ≤
      c / 2 * ‖(y - τ • e) - (x - τ • e)‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => F z - L x z)
      (f' := fun z => L z - L x) (fun z hz => ((hF z (hseg' hz)).sub
        (L x).hasFDerivAt).hasFDerivWithinAt) (fun z hz => ?_) (convex_segment _ _)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have hzx : ‖z - x‖ < ρ := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have : a • (x - τ • e) + b • (y - τ • e) - x = b • (y - x) - τ • e := by
        rw [show a = 1 - b by linarith]
        module
      rw [this]
      calc ‖b • (y - x) - τ • e‖ ≤ ‖b • (y - x)‖ + ‖τ • e‖ := norm_sub_le _ _
        _ ≤ ‖y - x‖ + τ * A := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg hτ.le]
            gcongr
            nlinarith [norm_nonneg (y - x)]
        _ ≤ η + K * η ^ 2 * A := by gcongr
        _ < ρ := hηρ
    have hzx1 : ‖z - x‖ < ρ₁ := hzx.trans_le (min_le_right _ _)
    have := hL₁ (subset_closure (hseg' hz)) (by rw [dist_eq_norm]; exact hzx1)
    rw [dist_eq_norm] at this
    exact this.le
  have h1 := hnormal y hy le_rfl
  have h2 := hnormal x hx (by simp)
  rw [sub_sub_sub_cancel_right] at hmid
  calc ‖F y - F x - L x (y - x)‖
      = ‖(F y - F (y - τ • e)) - (F x - F (x - τ • e)) +
          ((F (y - τ • e) - L x (y - τ • e)) - (F (x - τ • e) - L x (x - τ • e)))‖ := by
        congr 1
        rw [map_sub, map_sub, map_sub]
        abel
    _ ≤ ‖F y - F (y - τ • e)‖ + ‖F x - F (x - τ • e)‖ +
          ‖(F (y - τ • e) - L x (y - τ • e)) - (F (x - τ • e) - L x (x - τ • e))‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ M * A * τ + M * A * τ + c / 2 * ‖y - x‖ := by gcongr
    _ = 2 * M * A * K * ‖y - x‖ * ‖y - x‖ + c / 2 * ‖y - x‖ := by simp only [τ]; ring
    _ ≤ c / 2 * ‖y - x‖ + c / 2 * ‖y - x‖ := by
        gcongr
        calc 2 * M * A * K * ‖y - x‖ ≤ 2 * M * A * K * η := by
              have : 0 ≤ 2 * M * A * K := by positivity
              exact mul_le_mul_of_nonneg_left hyx.le this
          _ ≤ c / 2 := hηc
    _ = c * ‖y - x‖ := by ring

end UpToBoundary

/-! ## `C^∞` up to the boundary -/

section SmoothClosure

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- `fderiv (D^k f) = (D^{k+1} f).curryLeft` where `f` is smooth on an open set. -/
theorem hasFDerivAt_iteratedFDeriv_of_contDiffOn {s : Set X} (hs : IsOpen s) {f : X → Y}
    (hf : ContDiffOn ℝ ∞ f s) (k : ℕ) {z : X} (hz : z ∈ s) :
    HasFDerivAt (iteratedFDeriv ℝ k f) (iteratedFDeriv ℝ (k + 1) f z).curryLeft z := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) z := by
    have h := (hf.differentiableOn_iteratedFDerivWithin (m := k)
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k)) hs.uniqueDiffOn) z hz
    have hev : iteratedFDerivWithin ℝ k f s =ᶠ[𝓝 z] iteratedFDeriv ℝ k f :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds hz) (iteratedFDerivWithin_of_isOpen k hs)
    exact ((h.differentiableAt (hs.mem_nhds hz)).congr_of_eventuallyEq hev.symm)
  convert hd.hasFDerivAt using 1
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
  ext v w
  simp

/-- **`C^∞` up to the boundary**: for `f` smooth on an open `s` all of whose derivatives `D^k f`
extend continuously (`G k`) to `closure s`, and `s` satisfying the segment condition at every
point of `closure s ∖ s`, the extension `G 0` of `f` is `C^∞` on `closure s` (within
`closure s`), with Taylor series `G`. -/
theorem contDiffOn_closure_of_iteratedFDeriv {s : Set X} (hs : IsOpen s) {f : X → Y}
    (hf : ContDiffOn ℝ ∞ f s) (G : ∀ k : ℕ, X → ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)
    (hGc : ∀ k, ContinuousOn (G k) (closure s)) (hGe : ∀ k, EqOn (iteratedFDeriv ℝ k f) (G k) s)
    (hseg : ∀ x ∈ closure s \ s, ∃ e K r, 0 < K ∧ 0 < r ∧ SegmentCondition s x e K r) :
    ContDiffOn ℝ ∞ (fun y => (G 0 y).curry0) (closure s) := by
  have hL : ∀ k, ContinuousOn (fun z => (G (k + 1) z).curryLeft) (closure s) := fun k =>
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) Y).continuous
      |>.comp_continuousOn (hGc (k + 1))
  have hin : ∀ k, ∀ z ∈ s, HasFDerivAt (G k) (G (k + 1) z).curryLeft z := fun k z hz => by
    have hev : iteratedFDeriv ℝ k f =ᶠ[𝓝 z] G k :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds hz) (hGe k)
    rw [← hGe (k + 1) hz]
    exact (hasFDerivAt_iteratedFDeriv_of_contDiffOn hs hf k hz).congr_of_eventuallyEq hev.symm
  have hT : HasFTaylorSeriesUpToOn (((⊤ : ℕ∞)) : WithTop ℕ∞) (fun y => (G 0 y).curry0)
      (fun y k => G k y) (closure s) := by
    refine ⟨fun _ _ => rfl, fun k _ x hx => ?_, fun k _ => hGc k⟩
    by_cases hxs : x ∈ s
    · exact (hin k x hxs).hasFDerivWithinAt
    · obtain ⟨e, K, r, hK, hr, hseg⟩ := hseg x ⟨hx, hxs⟩
      exact hasFDerivWithinAt_closure_of_segmentCondition hx hK hr hseg (hin k) (hGc k) (hL k)
  exact hT.contDiffOn

end SmoothClosure

/-! ## The segment condition for a smooth domain -/

section SmoothDomainSegment

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The segment condition for `{σρ < 0}`**, `σ = ±1`: there are `K, r > 0` such that for
`ξ ∈ ∂Ω`, `y₁, y₂ ∈ {σρ ≤ 0}` within `r` of `ξ` and `K ‖y₁ − y₂‖² ≤ τ ≤ r`, `τ > 0`, the segment
`[y₁ − τσν(ξ), y₂ − τσν(ξ)]` lies in `{σρ < 0}`. -/
theorem exists_segment_sign {σ : ℝ} (hσ : σ * σ = 1) : ∃ K r : ℝ, 0 < K ∧ 0 < r ∧
    ∀ ξ ∈ D.boundary, ∀ y₁ y₂ : 𝔼, σ * D.ρ y₁ ≤ 0 → σ * D.ρ y₂ ≤ 0 → ‖y₁ - ξ‖ < r →
      ‖y₂ - ξ‖ < r → ∀ τ : ℝ, 0 < τ → τ ≤ r → K * ‖y₁ - y₂‖ ^ 2 ≤ τ →
        ∀ z ∈ segment ℝ (y₁ - τ • (σ • D.normal ξ)) (y₂ - τ • (σ • D.normal ξ)),
          σ * D.ρ z < 0 := by
  obtain ⟨δ, hδ, -, c, hc, hcol⟩ := D.exists_collar
  obtain ⟨R, -, hR, L, hL, hgradL, htay⟩ := D.exists_taylor_bound
  have hσa : |σ| = 1 := by
    have : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  have hσt : ∀ {a b w : 𝔼}, a ∈ closedBall (0 : 𝔼) (R + 1) → b ∈ closedBall (0 : 𝔼) (R + 1) →
      |σ * D.ρ b - σ * D.ρ a - ⟪σ • gradient D.ρ a, b - a⟫_ℝ| ≤ L * ‖b - a‖ ^ 2 := by
    intro a b _ ha hb
    rw [real_inner_smul_left, ← mul_sub, ← mul_sub, abs_mul, hσa, one_mul]
    exact htay a ha b hb
  refine ⟨4 * L / c, min (1 / 2) (c / (4 * L)), by positivity, by positivity,
    fun ξ hξ y₁ y₂ h₁ h₂ hy₁ hy₂ τ hτ hτr hKτ z hz => ?_⟩
  set r := min (1 / 2 : ℝ) (c / (4 * L))
  have hr2 : r ≤ 1 / 2 := min_le_left _ _
  have hrc : r ≤ c / (4 * L) := min_le_right _ _
  set ν := D.normal ξ
  have hν : ‖ν‖ = 1 := D.norm_normal_of_mem_boundary hξ
  have hgξ : c ≤ ‖gradient D.ρ ξ‖ := D.le_norm_gradient_of_mem_boundary hδ hcol hξ
  have hξB : ‖ξ‖ < R := by
    have := hR (show D.ρ ξ ≤ 1 from le_of_eq_of_le hξ zero_le_one)
    rwa [mem_ball, dist_zero_right] at this
  have hball : ∀ w : 𝔼, ‖w - ξ‖ ≤ 1 → w ∈ closedBall (0 : 𝔼) (R + 1) := fun w hw => by
    rw [mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(w - ξ) + ξ‖ := by abel_nf
      _ ≤ ‖w - ξ‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  set z₀ := a • y₁ + b • y₂
  have hz : a • (y₁ - τ • (σ • ν)) + b • (y₂ - τ • (σ • ν)) = z₀ - (τ * σ) • ν := by
    simp only [z₀, smul_sub, smul_smul, mul_comm a, mul_comm b]
    rw [show a = 1 - b by linarith]
    module
  rw [hz]
  -- distances
  have hz₀ξ : ‖z₀ - ξ‖ < r := by
    have : z₀ - ξ = a • (y₁ - ξ) + b • (y₂ - ξ) := by
      simp only [z₀]; rw [show a = 1 - b by linarith]; module
    rw [this]
    calc ‖a • (y₁ - ξ) + b • (y₂ - ξ)‖ ≤ a * ‖y₁ - ξ‖ + b * ‖y₂ - ξ‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < r := by
          rcases ha.lt_or_eq with ha' | ha'
          · have := mul_lt_mul_of_pos_left hy₁ ha'
            nlinarith [mul_le_mul_of_nonneg_left hy₂.le hb]
          · subst ha'
            have hb1 : b = 1 := by linarith
            simp [hb1, hy₂]
  have hστ : ‖(τ * σ) • ν‖ = τ := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_mul, hσa, mul_one, abs_of_pos hτ]
  have hzξ : ‖(z₀ - (τ * σ) • ν) - ξ‖ ≤ 1 := by
    calc ‖(z₀ - (τ * σ) • ν) - ξ‖ = ‖(z₀ - ξ) - (τ * σ) • ν‖ := by abel_nf
      _ ≤ ‖z₀ - ξ‖ + ‖(τ * σ) • ν‖ := norm_sub_le _ _
      _ ≤ 1 := by rw [hστ]; linarith
  have hz₀B := hball z₀ (by linarith)
  have hy₁B := hball y₁ (by linarith)
  have hy₂B := hball y₂ (by linarith)
  have hzB := hball _ hzξ
  -- `σρ(z₀) ≤ L ‖y₁ − y₂‖²`
  have hy₁z : y₁ - z₀ = b • (y₁ - y₂) := by
    simp only [z₀]; rw [show a = 1 - b by linarith]; module
  have hy₂z : y₂ - z₀ = -(a • (y₁ - y₂)) := by
    simp only [z₀]; rw [show a = 1 - b by linarith]; module
  have t₁ := hσt hz₀B hy₁B (w := ξ)
  have t₂ := hσt hz₀B hy₂B (w := ξ)
  rw [hy₁z, inner_smul_right, norm_smul, Real.norm_of_nonneg hb] at t₁
  rw [hy₂z, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg ha] at t₂
  set d := ‖y₁ - y₂‖
  set P := ⟪σ • gradient D.ρ z₀, y₁ - y₂⟫_ℝ
  have hρz₀ : σ * D.ρ z₀ ≤ L * d ^ 2 := by
    have e₁ := (abs_le.1 t₁).1
    have e₂ := (abs_le.1 t₂).1
    have f₁ := mul_le_mul_of_nonneg_left e₁ ha
    have f₂ := mul_le_mul_of_nonneg_left e₂ hb
    have g₁ : a * (σ * D.ρ y₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha h₁
    have g₂ : b * (σ * D.ρ y₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb h₂
    have hsum : σ * D.ρ z₀ ≤ L * d ^ 2 * (a * b) := by
      have key : a * (σ * D.ρ y₁ - σ * D.ρ z₀ - b * P) +
          b * (σ * D.ρ y₂ - σ * D.ρ z₀ - -(a * P)) =
          a * (σ * D.ρ y₁) + b * (σ * D.ρ y₂) - (a + b) * (σ * D.ρ z₀) := by ring
      have key2 : a * -(L * (b * d) ^ 2) + b * -(L * (a * d) ^ 2) =
          -(L * d ^ 2 * (a * b)) * (a + b) := by ring
      rw [hab, one_mul] at key
      rw [hab, mul_one] at key2
      linarith
    have hab' : a * b ≤ 1 := by nlinarith
    have hLd : 0 ≤ L * d ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hab' hLd
    linarith
  -- the normal step
  have t₃ := hσt hz₀B hzB (w := ξ)
  rw [show z₀ - (τ * σ) • ν - z₀ = -((τ * σ) • ν) by abel, inner_neg_right, inner_smul_right,
    norm_neg, hστ, real_inner_smul_left] at t₃
  have hin : c - L * r ≤ ⟪gradient D.ρ z₀, ν⟫_ℝ := by
    have h1 : ⟪gradient D.ρ ξ, ν⟫_ℝ = ‖gradient D.ρ ξ‖ := by
      rw [real_inner_comm]; exact D.inner_normal_gradient ξ
    have h2 : |⟪gradient D.ρ z₀ - gradient D.ρ ξ, ν⟫_ℝ| ≤ L * r := by
      calc |⟪gradient D.ρ z₀ - gradient D.ρ ξ, ν⟫_ℝ|
          ≤ ‖gradient D.ρ z₀ - gradient D.ρ ξ‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ ≤ L * ‖z₀ - ξ‖ * 1 := by
            rw [hν]; gcongr; exact hgradL z₀ hz₀B ξ (hball ξ (by simp))
        _ ≤ L * r := by rw [mul_one]; gcongr
    rw [inner_sub_left, h1] at h2
    linarith [(abs_le.1 h2).1]
  have hLr : L * r ≤ c / 4 := by
    calc L * r ≤ L * (c / (4 * L)) := by gcongr
      _ = c / 4 := by field_simp
  have hKd : L * d ^ 2 ≤ c / 4 * τ := by
    have h := hKτ
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h
    linarith
  have hτL : L * τ ^ 2 ≤ c / 4 * τ := by
    have : L * τ ≤ c / 4 := (mul_le_mul_of_nonneg_left hτr hL.le).trans hLr
    have := mul_le_mul_of_nonneg_right this hτ.le
    linarith
  have e₃ := (abs_le.1 t₃).2
  set I := ⟪gradient D.ρ z₀, ν⟫_ℝ
  have hI : τ * (c - L * r) ≤ τ * I := mul_le_mul_of_nonneg_left hin hτ.le
  have hσσ : τ * σ * (σ * I) = τ * I := by
    rw [show τ * σ * (σ * I) = τ * (σ * σ) * I by ring, hσ, mul_one]
  have hLrτ : τ * (L * r) ≤ τ * (c / 4) := mul_le_mul_of_nonneg_left hLr hτ.le
  rw [hσσ] at e₃
  nlinarith

end SmoothDomainSegment

/-! ## Smooth extensions from `closure Ω^±` and the boundary values -/

section Extension

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- The segment condition, transported to the coordinates `EuclideanPoint`, for a set `s` read
as `{σρ < 0}` with closure `{σρ ≤ 0}`, `σ = ±1`. -/
theorem segmentCondition_of_sign {σ : ℝ} (hσ : σ * σ = 1) {s : Set 𝕏}
    (hs : ∀ y, y ∈ s ↔ σ * D.ρ ((𝔢).symm y) < 0)
    (hcl : ∀ y, y ∈ closure s ↔ σ * D.ρ ((𝔢).symm y) ≤ 0) :
    ∀ x ∈ closure s \ s, ∃ e K r, 0 < K ∧ 0 < r ∧ SegmentCondition s x e K r := by
  rintro x ⟨hx, hxs⟩
  set ξ := (𝔢).symm x
  have hξ : ξ ∈ D.boundary := by
    have h1 := (hcl x).1 hx
    have h2 : ¬ σ * D.ρ ξ < 0 := fun h => hxs ((hs x).2 h)
    have h3 : σ * D.ρ ξ = 0 := le_antisymm h1 (not_lt.1 h2)
    have hσ0 : σ ≠ 0 := fun h => by rw [h, zero_mul] at hσ; exact zero_ne_one hσ
    exact (mul_eq_zero.1 h3).resolve_left hσ0
  obtain ⟨K, r, hK, hr, hseg⟩ := exists_segment_sign D hσ
  set C := ‖((𝔢).symm : 𝕏 →L[ℝ] 𝔼)‖ + 1
  have hC : 1 ≤ C := by simp only [C]; linarith [norm_nonneg ((𝔢).symm : 𝕏 →L[ℝ] 𝔼)]
  have hCle : ∀ w : 𝕏, ‖(𝔢).symm w‖ ≤ C * ‖w‖ := fun w =>
    (((𝔢).symm : 𝕏 →L[ℝ] 𝔼).le_opNorm w).trans (by gcongr; simp [C])
  refine ⟨𝔢 (σ • D.normal ξ), K * C ^ 2, r / C, by positivity, by positivity,
    fun y₁ hy₁ y₂ hy₂ h₁ h₂ τ hτ hτr hKτ z hz => ?_⟩
  have hτr' : τ ≤ r := hτr.trans (div_le_self hr.le hC)
  have hdist : ∀ y : 𝕏, ‖y - x‖ < r / C → ‖(𝔢).symm y - ξ‖ < r := fun y hy => by
    calc ‖(𝔢).symm y - ξ‖ = ‖(𝔢).symm (y - x)‖ := by rw [map_sub]
      _ ≤ C * ‖y - x‖ := hCle _
      _ < C * (r / C) := by gcongr
      _ = r := by field_simp
  have hK' : K * ‖(𝔢).symm y₁ - (𝔢).symm y₂‖ ^ 2 ≤ τ := by
    calc K * ‖(𝔢).symm y₁ - (𝔢).symm y₂‖ ^ 2 = K * ‖(𝔢).symm (y₁ - y₂)‖ ^ 2 := by
          rw [map_sub]
      _ ≤ K * (C * ‖y₁ - y₂‖) ^ 2 := by gcongr; exact hCle _
      _ = K * C ^ 2 * ‖y₁ - y₂‖ ^ 2 := by ring
      _ ≤ τ := hKτ
  have hmem : (𝔢).symm z ∈ segment ℝ ((𝔢).symm y₁ - τ • (σ • D.normal ξ))
      ((𝔢).symm y₂ - τ • (σ • D.normal ξ)) := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    exact ⟨a, b, ha, hb, hab, by simp [map_add, map_sub, map_smul]⟩
  exact (hs z).2 (hseg ξ hξ _ _ ((hcl y₁).1 hy₁) ((hcl y₂).1 hy₂) (hdist y₁ h₁) (hdist y₂ h₂)
    τ hτ hτr' hK' _ hmem)

/-- The squash map `p(y) = y − ((ρ + σβρ²)/‖∇ρ‖²) ∇ρ`, which pushes a collar of `∂Ω` into
`{σρ ≤ 0}` and fixes `∂Ω`. -/
def squashMap (σ β : ℝ) (y : 𝔼) : 𝔼 :=
  y - ((D.ρ y + σ * β * D.ρ y ^ 2) / ‖gradient D.ρ y‖ ^ 2) • gradient D.ρ y

/-- The squash map fixes the boundary. -/
theorem squashMap_of_mem_boundary (σ β : ℝ) {ξ : 𝔼} (hξ : ξ ∈ D.boundary) :
    squashMap D σ β ξ = ξ := by
  simp [squashMap, show D.ρ ξ = 0 from hξ]

/-- The squash map is smooth where `∇ρ ≠ 0`. -/
theorem contDiffOn_squashMap (σ β : ℝ) :
    ContDiffOn ℝ ∞ (squashMap D σ β) {y | gradient D.ρ y ≠ 0} := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  have hg := D.contDiff_gradient.contDiffAt (x := y)
  have hρ := D.contDiff.contDiffAt (x := y)
  have hn : ContDiffAt ℝ ∞ (fun y => ‖gradient D.ρ y‖ ^ 2) y := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact hg.inner ℝ hg
  exact contDiffAt_id.sub (((hρ.add (contDiffAt_const.mul (hρ.pow 2))).div hn
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))).smul hg)

/-- **The squash map pushes a collar into `{σρ ≤ 0}`**, `σ = ±1`: there are `β` and `δ > 0`
with `∇ρ ≠ 0` and `σρ(p(y)) ≤ 0` wherever `|ρ(y)| < δ`. By Taylor's formula,
`σρ(p(y)) ≤ −βρ² + L‖p(y) − y‖² ≤ (−β + 4L/c²) ρ² ≤ 0`. -/
theorem exists_squashMap {σ : ℝ} (hσ : σ * σ = 1) : ∃ β δ : ℝ, 0 < δ ∧
    (∀ y, |D.ρ y| < δ → gradient D.ρ y ≠ 0) ∧
    ∀ y, |D.ρ y| < δ → σ * D.ρ (squashMap D σ β y) ≤ 0 := by
  obtain ⟨δ₀, hδ₀, hδ₁, c, hc, hcol⟩ := D.exists_collar
  obtain ⟨R, -, hR, L, hL, -, htay⟩ := D.exists_taylor_bound
  have hσa : |σ| = 1 := by
    have : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  set β := 4 * L / c ^ 2
  have hβ : 0 < β := by positivity
  refine ⟨β, min δ₀ (min (1 / β) (c / 2)), by positivity, fun y hy => ?_, fun y hy => ?_⟩
  · exact norm_pos_iff.1 (hc.trans_le (hcol y (hy.le.trans (min_le_left _ _))))
  set a := D.ρ y
  set g := gradient D.ρ y
  have hgc : c ≤ ‖g‖ := hcol y (hy.le.trans (min_le_left _ _))
  have hg0 : 0 < ‖g‖ := hc.trans_le hgc
  have ha1 : |a| ≤ 1 := hy.le.trans ((min_le_left _ _).trans hδ₁)
  have haβ : β * |a| ≤ 1 := by
    have : |a| ≤ 1 / β := hy.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hβ] at this; linarith
  have hac : |a| ≤ c / 2 := hy.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  set q := (a + σ * β * a ^ 2) / ‖g‖ ^ 2
  set h := -(q • g)
  have hp : squashMap D σ β y = y + h := by simp [squashMap, h, q, a, g, sub_eq_add_neg]
  have hnum : |a + σ * β * a ^ 2| ≤ 2 * |a| := by
    calc |a + σ * β * a ^ 2| ≤ |a| + |σ * β * a ^ 2| := abs_add_le _ _
      _ = |a| + β * |a| * |a| := by
          rw [abs_mul, abs_mul, hσa, abs_of_pos hβ, abs_pow, sq]; ring
      _ ≤ |a| + 1 * |a| := by gcongr
      _ = 2 * |a| := by ring
  have hh : ‖h‖ ≤ 2 * |a| / c := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖g‖ ^ 2)]
    calc |a + σ * β * a ^ 2| / ‖g‖ ^ 2 * ‖g‖ = |a + σ * β * a ^ 2| / ‖g‖ := by
          field_simp
      _ ≤ 2 * |a| / c := by
          rw [div_le_div_iff₀ hg0 hc]
          calc |a + σ * β * a ^ 2| * c ≤ 2 * |a| * c := by gcongr
            _ ≤ 2 * |a| * ‖g‖ := by gcongr
  have hh1 : ‖h‖ ≤ 1 := hh.trans (by rw [div_le_one hc]; linarith)
  have hyB : y ∈ closedBall (0 : 𝔼) (R + 1) := by
    have := hR (show D.ρ y ≤ 1 from (le_abs_self _).trans ha1)
    rw [mem_ball, dist_zero_right] at this
    rw [mem_closedBall, dist_zero_right]; linarith
  have hyhB : y + h ∈ closedBall (0 : 𝔼) (R + 1) := by
    have := hR (show D.ρ y ≤ 1 from (le_abs_self _).trans ha1)
    rw [mem_ball, dist_zero_right] at this
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_add_le y h]
  have ht := htay y hyB (y + h) hyhB
  rw [add_sub_cancel_left] at ht
  have hinner : ⟪g, h⟫_ℝ = -(a + σ * β * a ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [q]; field_simp
  rw [hinner] at ht
  have hst : σ * (D.ρ (y + h) - a - -(a + σ * β * a ^ 2)) ≤ L * ‖h‖ ^ 2 :=
    (le_abs_self _).trans (by rw [abs_mul, hσa, one_mul]; exact ht)
  have hh2 : ‖h‖ ^ 2 ≤ 4 * a ^ 2 / c ^ 2 := by
    calc ‖h‖ ^ 2 ≤ (2 * |a| / c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ = 4 * a ^ 2 / c ^ 2 := by rw [div_pow, mul_pow, sq_abs]; ring
  have hL2 : L * ‖h‖ ^ 2 ≤ β * a ^ 2 := by
    calc L * ‖h‖ ^ 2 ≤ L * (4 * a ^ 2 / c ^ 2) := by gcongr
      _ = β * a ^ 2 := by simp only [β]; ring
  rw [hp]
  have hσσ : σ * (σ * β * a ^ 2) = β * a ^ 2 := by
    rw [← mul_assoc, ← mul_assoc, hσ, one_mul]
  nlinarith

/-- **A smooth extension from `closure Ω^±` to `ℝ^{n+1}`, through `∂Ω`**: for `s = {σρ < 0}`
(`σ = ±1`) and `G` of class `C^∞` on `closure s`, there is a smooth `U` on `ℝ^{n+1}` with
`U = G` on `∂Ω`: `U = ψ (G ∘ p)` for the squash map `p` and a cutoff `ψ = 1` near `∂Ω`. -/
theorem exists_cliffordSmooth_eq_of_contDiffOn {σ : ℝ} (hσ : σ * σ = 1) {s : Set 𝕏}
    (hcl : ∀ y, y ∈ closure s ↔ σ * D.ρ ((𝔢).symm y) ≤ 0) {G : 𝕏 → ℭ}
    (hG : ContDiffOn ℝ ∞ G (closure s)) :
    ∃ U : 𝕏 → 𝔸, CliffordSmooth U ∧ ∀ ξ ∈ D.boundary, 𝔈 (U (𝔢 ξ)) = G (𝔢 ξ) := by
  obtain ⟨β, δ, hδ, hgrad, hsq⟩ := exists_squashMap D hσ
  set O : Set 𝕏 := (𝔢).symm ⁻¹' {y | |D.ρ y| < δ}
  have hO : IsOpen O :=
    (isOpen_lt (continuous_abs.comp D.continuous) continuous_const).preimage
      (𝔢).symm.continuous
  set P : 𝕏 → 𝕏 := fun y => 𝔢 (squashMap D σ β ((𝔢).symm y))
  have hP : ContDiffOn ℝ ∞ P O :=
    (𝔢).contDiff.comp_contDiffOn ((contDiffOn_squashMap D σ β).comp (𝔢).symm.contDiff.contDiffOn
      fun y hy => hgrad _ hy)
  have hPs : MapsTo P O (closure s) := fun y hy => by
    rw [hcl]
    simpa [P] using hsq _ hy
  set bump : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set ψ : 𝕏 → ℝ := fun y => bump (D.ρ ((𝔢).symm y))
  have hψ : ContDiff ℝ ∞ ψ := bump.contDiff.comp (D.contDiff.comp (𝔢).symm.contDiff)
  have hψO : tsupport ψ ⊆ O := by
    refine (tsupport_subset_of_eq_zero (s := (𝔢).symm ⁻¹' {y | |D.ρ y| ≤ δ / 2})
      ((isClosed_le (continuous_abs.comp D.continuous) continuous_const).preimage
        (𝔢).symm.continuous) fun y hy => ?_).trans fun y hy => ?_
    · exact bump.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]; exact (not_le.1 hy).le)
    · have : |D.ρ ((𝔢).symm y)| ≤ δ / 2 := hy
      show |D.ρ ((𝔢).symm y)| < δ
      linarith
  have hU : ContDiff ℝ ∞ fun y => ψ y • G (P y) :=
    ClassicalAnalysis.contDiff_smul_of_tsupport_subset hO hψ hψO (hG.comp hP hPs)
  refine ⟨fun y => (𝔈).symm (ψ y • G (P y)), ?_, fun ξ hξ => ?_⟩
  · rw [cliffordSmooth_iff]
    convert hU using 1
    funext y; simp [cliffordCoordinates_apply]
  · have h1 : ψ (𝔢 ξ) = 1 := by
      simp only [ψ, ContinuousLinearEquiv.symm_apply_apply, show D.ρ ξ = 0 from hξ]
      exact bump.one_of_mem_closedBall (by simp; positivity)
    have h2 : P (𝔢 ξ) = 𝔢 ξ := by
      simp [P, squashMap_of_mem_boundary D σ β hξ]
    simp [h1, h2]

end Extension

/-! ## `H` and `C^±` map `C^∞(∂Ω)` into itself -/

section BoundarySmooth

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **`C^∞(∂Ω)`**: a density on `∂Ω` is smooth when it is the trace of a smooth function on
`ℝ^{n+1}`. -/
def BoundarySmooth (u : 𝔼 → 𝔸) : Prop :=
  ∃ U : 𝕏 → 𝔸, CliffordSmooth U ∧ ∀ ζ ∈ D.boundary, u ζ = U (𝔢 ζ)

/-- `C^∞(∂Ω)` is closed under addition. -/
theorem BoundarySmooth.add {u v : 𝔼 → 𝔸} (hu : BoundarySmooth D u) (hv : BoundarySmooth D v) :
    BoundarySmooth D (u + v) := by
  obtain ⟨U, hU, hUe⟩ := hu
  obtain ⟨V, hV, hVe⟩ := hv
  exact ⟨fun y => U y + V y, hU.add hV, fun ζ hζ => by simp [hUe ζ hζ, hVe ζ hζ]⟩

/-- The Cauchy integral depends only on the density on `∂Ω`. -/
theorem hypersurfaceCauchy_eq_of_eqOn_boundary {u v : 𝔼 → 𝔸} (h : EqOn u v D.boundary) :
    hypersurfaceCauchy D u = hypersurfaceCauchy D v := by
  funext x
  simp only [hypersurfaceCauchy]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [h hζ]

/-- The Hilbert transform at `ξ ∈ ∂Ω` depends only on the density on `∂Ω`. -/
theorem hypersurfaceHilbert_eq_of_eqOn_boundary {u v : 𝔼 → 𝔸} (h : EqOn u v D.boundary) {ξ : 𝔼}
    (hξ : ξ ∈ D.boundary) : hypersurfaceHilbert D u ξ = hypersurfaceHilbert D v ξ := by
  simp only [hypersurfaceHilbert, h hξ]
  refine congrArg (fun I => v ξ + (2 : ℝ) • (𝔈).symm I) (integral_congr_ae ?_)
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [h hζ]

/-- **The continuous extension of a monogenic function with extending derivatives is `C^∞` up to
the boundary**: for `g` monogenic on an open `s` satisfying the segment condition, all of whose
derivatives extend continuously to `closure s`, every continuous extension `F` of `g` to
`closure s` is `C^∞` on `closure s`. -/
theorem contDiffOn_closure_of_mInfinity {s : Set 𝕏} (hs : IsOpen s) {g : 𝕏 → 𝔸}
    (hgs : SmoothMonogenicOnNhd g s)
    (hk : ∀ k : ℕ, ∃ G : 𝕏 → ContinuousMultilinearMap ℝ (fun _ : Fin k => 𝕏) ℭ,
      ContinuousOn G (closure s) ∧ EqOn (iteratedFDeriv ℝ k (cliffordCoordinates g)) G s)
    (hseg : ∀ x ∈ closure s \ s, ∃ e K r, 0 < K ∧ 0 < r ∧ SegmentCondition s x e K r)
    {F : 𝕏 → ℭ} (hFc : ContinuousOn F (closure s)) (hFe : EqOn (cliffordCoordinates g) F s) :
    ContDiffOn ℝ ∞ F (closure s) := by
  choose G hGc hGe using hk
  have hsm : ContDiffOn ℝ ∞ (cliffordCoordinates g) s :=
    ((smoothMonogenicOnNhd_iff_of_isOpen hs).1 hgs).1
  have h := contDiffOn_closure_of_iteratedFDeriv hs hsm G hGc hGe hseg
  have heq : EqOn (fun y => (G 0 y).curry0) F (closure s) := by
    refine EqOn.of_subset_closure (fun y hy => ?_) h.continuousOn hFc subset_closure le_rfl
    rw [← hGe 0 hy, ← hFe hy]
    simp
  exact h.congr fun y hy => (heq hy).symm

/-- `closure Ω⁺` as `{1 · ρ ≤ 0}`. -/
theorem mem_closure_domainInner_iff (y : 𝕏) :
    y ∈ closure (domainInner D) ↔ 1 * D.ρ ((𝔢).symm y) ≤ 0 := by
  rw [closure_domainInner, one_mul]; rfl

/-- `closure Ω⁻` as `{−1 · ρ ≤ 0}`. -/
theorem mem_closure_domainOuter_iff (y : 𝕏) :
    y ∈ closure (domainOuter D) ↔ -1 * D.ρ ((𝔢).symm y) ≤ 0 := by
  rw [closure_domainOuter, neg_one_mul, neg_nonpos]; rfl

/-- `Ω⁺` as `{1 · ρ < 0}`. -/
theorem mem_domainInner_iff (y : 𝕏) : y ∈ domainInner D ↔ 1 * D.ρ ((𝔢).symm y) < 0 := by
  rw [one_mul]; rfl

/-- `Ω⁻` as `{−1 · ρ < 0}`. -/
theorem mem_domainOuter_iff (y : 𝕏) : y ∈ domainOuter D ↔ -1 * D.ρ ((𝔢).symm y) < 0 := by
  rw [neg_one_mul, neg_neg_iff_pos]; rfl

/-- **`C[U|∂Ω]` is `C^∞` on `closure Ω⁺`, with boundary values `C⁺[U|∂Ω]`**, `n + 1 ≥ 2`:
for `U` smooth on `ℝ^{n+1}`, the extension `C⁺[u]` (`C[u]` in `Ω⁺`, `½u + ½H[u]` on `∂Ω`) is
of class `C^∞` on `closure Ω⁺` (in coordinates, derivatives within `closure Ω⁺`). -/
theorem contDiffOn_hypersurfaceCauchyInnerExt (hn : 2 ≤ n + 1) {U : 𝕏 → 𝔸}
    (hU : CliffordSmooth U) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (hypersurfaceCauchyInnerExt D fun ζ => U (𝔢 ζ)))
      (closure (domainInner D)) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_boundary_comp D (hU.of_le (by simp))
  obtain ⟨hmono, hk⟩ := mInfinityInner_hypersurfaceCauchy D hn hU
  refine contDiffOn_closure_of_mInfinity (isOpen_domainInner D) hmono hk
    (segmentCondition_of_sign D (by norm_num) (mem_domainInner_iff D)
      (mem_closure_domainInner_iff D)) (continuousOn_hypersurfaceCauchyInnerExt D hn hL)
    fun y hy => ?_
  have hyb : (𝔢).symm y ∉ D.boundary := notMem_domainBoundary_of_mem_domainInner D hy
  simp [cliffordCoordinates_apply, hypersurfaceCauchyInnerExt, hyb]

/-- **`C[U|∂Ω]` is `C^∞` on `closure Ω⁻`, with boundary values `C⁻[U|∂Ω]`**, `n + 1 ≥ 2`:
for `U` smooth on `ℝ^{n+1}`, the extension `C⁻[u]` (`C[u]` in `Ω⁻`, `−½u + ½H[u]` on `∂Ω`) is
of class `C^∞` on `closure Ω⁻`. -/
theorem contDiffOn_hypersurfaceCauchyOuterExt (hn : 2 ≤ n + 1) {U : 𝕏 → 𝔸}
    (hU : CliffordSmooth U) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (hypersurfaceCauchyOuterExt D fun ζ => U (𝔢 ζ)))
      (closure (domainOuter D)) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_boundary_comp D (hU.of_le (by simp))
  obtain ⟨hmono, hk, -⟩ := mInfinityOuter_hypersurfaceCauchy D hn hU
  refine contDiffOn_closure_of_mInfinity (isOpen_domainOuter D) hmono hk
    (segmentCondition_of_sign D (by norm_num) (mem_domainOuter_iff D)
      (mem_closure_domainOuter_iff D)) (continuousOn_hypersurfaceCauchyOuterExt D hn hL)
    fun y hy => ?_
  have hyb : (𝔢).symm y ∉ D.boundary := notMem_domainBoundary_of_mem_domainOuter D hy
  simp [cliffordCoordinates_apply, hypersurfaceCauchyOuterExt, hyb]

/-- **`C⁺` maps `C^∞(∂Ω)` into itself** [BDeS08, p. 7], `n + 1 ≥ 2`:
`C⁺[u] = ½u + ½H[u]` is the trace of a smooth function. -/
theorem BoundarySmooth.cauchyInner (hn : 2 ≤ n + 1) {u : 𝔼 → 𝔸} (hu : BoundarySmooth D u) :
    BoundarySmooth D fun ξ => (2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ := by
  obtain ⟨U, hU, hUe⟩ := hu
  obtain ⟨V, hV, hVe⟩ := exists_cliffordSmooth_eq_of_contDiffOn D (by norm_num)
    (mem_closure_domainInner_iff D) (contDiffOn_hypersurfaceCauchyInnerExt D hn hU)
  refine ⟨V, hV, fun ξ hξ => (𝔈).injective ?_⟩
  rw [hVe ξ hξ, cliffordCoordinates_apply]
  simp only [hypersurfaceCauchyInnerExt, ContinuousLinearEquiv.symm_apply_apply, hξ,
    ite_true, hUe ξ hξ, hypersurfaceHilbert_eq_of_eqOn_boundary D (fun ζ hζ => hUe ζ hζ) hξ]

/-- **`C⁻` maps `C^∞(∂Ω)` into itself** [BDeS08, p. 7], `n + 1 ≥ 2`:
`C⁻[u] = −½u + ½H[u]` is the trace of a smooth function. -/
theorem BoundarySmooth.cauchyOuter (hn : 2 ≤ n + 1) {u : 𝔼 → 𝔸} (hu : BoundarySmooth D u) :
    BoundarySmooth D fun ξ => -((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ := by
  obtain ⟨U, hU, hUe⟩ := hu
  obtain ⟨V, hV, hVe⟩ := exists_cliffordSmooth_eq_of_contDiffOn D (by norm_num)
    (mem_closure_domainOuter_iff D) (contDiffOn_hypersurfaceCauchyOuterExt D hn hU)
  refine ⟨V, hV, fun ξ hξ => (𝔈).injective ?_⟩
  rw [hVe ξ hξ, cliffordCoordinates_apply]
  simp only [hypersurfaceCauchyOuterExt, ContinuousLinearEquiv.symm_apply_apply, hξ,
    ite_true, hUe ξ hξ, hypersurfaceHilbert_eq_of_eqOn_boundary D (fun ζ hζ => hUe ζ hζ) hξ]

/-- **`H` maps `C^∞(∂Ω)` into itself** [BDeS08, p. 7], `n + 1 ≥ 2`: `H[u] = C⁺[u] + C⁻[u]`. -/
theorem BoundarySmooth.hilbert (hn : 2 ≤ n + 1) {u : 𝔼 → 𝔸} (hu : BoundarySmooth D u) :
    BoundarySmooth D (hypersurfaceHilbert D u) := by
  have h := (hu.cauchyInner D hn).add D (hu.cauchyOuter D hn)
  convert h using 1
  funext ξ
  simp only [Pi.add_apply]
  abel_nf
  rw [show (2 : ℤ) • ((2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ) = hypersurfaceHilbert D u ξ by
    rw [two_zsmul, ← add_smul]; norm_num]

end BoundarySmooth

end CliffordAnalysis

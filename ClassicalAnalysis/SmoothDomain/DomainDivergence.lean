/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SmoothDomain.SurfaceMeasure
public import ClassicalAnalysis.Sphere.BallDivergence

/-!
# The divergence theorem for operator fields on a smooth domain

For a bounded domain `Ω⁺ = {ρ < 0}` of `ℝᵐ` with smooth defining function `ρ` (`SmoothDomain`),
exterior `Ω⁻ = {ρ > 0}`, boundary `∂Ω = {ρ = 0}`, surface measure `σ` and outward unit normal `ν`
(`SmoothDomain/SurfaceMeasure.lean`):

* **the divergence theorem for operator fields** `F : ℝᵐ → L(ℝᵐ, V)`, `div F = ∑ᵢ ∂ᵢ F eᵢ`
  (`ballDiv`), on `Ω⁺`, on `Ω⁻` and between `∂Ω` and a large sphere (`integral_inner_ballDiv`,
  `integral_outer_ballDiv`, `integral_shell_ballDiv`), from the scalar divergence theorems through
  the fields `⟪G, v⟫ = ℓ (F v)` (`dualField`) and a smooth bump;
* boundary integrals of bilinear products, integrable and continuous in a parameter
  (`integrable_bilinear_surfaceMeasure`, `continuousOn_integral_bilinear_surfaceMeasure`);
* the domains read in the coordinates `EuclideanPoint m` through `euclideanSpaceEquiv`
  (`domainInner`, `domainOuter`, `domainBoundary`): open, closed and compact as they should be,
  their closures `{ρ ≤ 0}`, `{ρ ≥ 0}`, and their position against the Euclidean balls
  `|y| < R` (`eventually_closure_domainInner_subset_euclideanBall`).

These are the Clifford-free half of `CliffordAnalysis/Hardy/HypersurfaceCauchy.lean`, which
builds the Clifford–Stokes theorem and the Cauchy integral formulas on them (moved here
2026-12-03).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff

namespace ClassicalAnalysis

/-! ## Operator-valued fields: the divergence theorem -/

section VectorDivergence

variable {m : ℕ} (D : SmoothDomain m)

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-- The product `B (k ζ) (h ζ)` of a function continuous on the boundary and an integrable one is
integrable for the surface measure. -/
theorem integrable_bilinear_surfaceMeasure {V₁ V₂ W : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (B : V₁ →L[ℝ] V₂ →L[ℝ] W) {k : 𝔼 → V₁} {h : 𝔼 → V₂}
    (hk : ContinuousOn k D.boundary) (hh : Integrable h D.surfaceMeasure) :
    Integrable (fun ζ => B (k ζ) (h ζ)) D.surfaceMeasure := by
  obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hk
  refine Integrable.mono' (hh.norm.const_mul (‖B‖ * M))
    (B.aestronglyMeasurable_comp₂ (D.integrable_of_continuousOn hk).1 hh.1) ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  refine (B.le_opNorm₂ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM ζ hζ) (norm_nonneg B))
    (norm_nonneg _)

/-- **Parametric integrals over the boundary are continuous**: for `k` continuous on
`U × ∂Ω`, `U` open, and `h` integrable, `x ↦ ∫ B (k x ζ) (h ζ) dσ(ζ)` is continuous on `U`. -/
theorem continuousOn_integral_bilinear_surfaceMeasure {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [FirstCountableTopology X] {V₁ V₂ W : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (B : V₁ →L[ℝ] V₂ →L[ℝ] W) {k : X → 𝔼 → V₁} {h : 𝔼 → V₂} {U : Set X}
    (hU : IsOpen U) (hk : ContinuousOn (fun p : X × 𝔼 => k p.1 p.2) (U ×ˢ D.boundary))
    (hh : Integrable h D.surfaceMeasure) :
    ContinuousOn (fun x => ∫ ζ, B (k x ζ) (h ζ) ∂D.surfaceMeasure) U := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨N, hN, hNU, hNc⟩ := local_compact_nhds (hU.mem_nhds hx₀)
  obtain ⟨M, hM⟩ := (hNc.prod D.isCompact_boundary).exists_bound_of_continuousOn
    (hk.mono (prod_mono hNU subset_rfl))
  have hkx : ∀ x ∈ U, ContinuousOn (k x) D.boundary := fun x hx =>
    hk.comp (continuousOn_const.prodMk continuousOn_id) fun ζ hζ => ⟨hx, hζ⟩
  refine continuousAt_of_dominated (bound := fun ζ => ‖B‖ * M * ‖h ζ‖) ?_ ?_
    (hh.norm.const_mul _) ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact B.aestronglyMeasurable_comp₂ (D.integrable_of_continuousOn (hkx x hx)).1
      hh.1
  · filter_upwards [hN] with x hx
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    refine (B.le_opNorm₂ _ _).trans ?_
    have := hM (x, ζ) ⟨hx, hζ⟩
    gcongr
  · filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hc : ContinuousOn (fun x => k x ζ) U :=
      hk.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hζ⟩
    exact ((B.continuous.continuousAt.comp (hc.continuousAt (hU.mem_nhds hx₀))).clm_apply
      continuousAt_const)

/-- A function `C^k` on an open `U` and zero on an open `W` is `C^k` on `U ∪ W`. -/
theorem contDiffOn_union_of_eqOn_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : WithTop ℕ∞} {F : X → Y} {U W : Set X}
    (hU : IsOpen U) (hW : IsOpen W) (hF : ContDiffOn ℝ k F U) (h0 : EqOn F 0 W) :
    ContDiffOn ℝ k F (U ∪ W) := by
  rintro x (hx | hx)
  · exact (hF.contDiffAt (hU.mem_nhds hx)).contDiffWithinAt
  · refine (contDiffAt_const (c := (0 : Y)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hW.mem_nhds hx] with y hy using h0 hy

/-- A function continuous on `T ∩ K`, `T` closed and `K` compact, and zero on `T \ K`, is
integrable on `T`. -/
theorem integrableOn_of_continuousOn_inter_of_eq_zero {X W : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup W]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → W} {T K : Set X} (hT : IsClosed T)
    (hK : IsCompact K) (hf : ContinuousOn f (T ∩ K)) (h0 : ∀ x ∈ T, x ∉ K → f x = 0) :
    IntegrableOn f T μ := by
  have h1 : IntegrableOn f (T ∩ K) μ := hf.integrableOn_compact (hK.inter_left hT)
  have h2 : IntegrableOn f (T \ K) μ :=
    (integrableOn_zero : IntegrableOn (fun _ : X => (0 : W)) (T \ K) μ).congr_fun
      (fun x hx => (h0 x hx.1 hx.2).symm)
      (hT.measurableSet.diff hK.isClosed.measurableSet)
  refine (h1.union h2).mono_set fun x hx => ?_
  by_cases hxK : x ∈ K
  · exact Or.inl ⟨hx, hxK⟩
  · exact Or.inr ⟨hx, hxK⟩

/-- `ballDiv F` vanishes where `F` vanishes near the point. -/
theorem ballDiv_of_eventuallyEq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : 𝔼 → 𝔼 →L[ℝ] V} {x : 𝔼} (h : F =ᶠ[𝓝 x] 0) : ballDiv F x = 0 := by
  rw [ballDiv, h.fderiv_eq]
  simp

/-- `ballDiv` is additive at points where both fields are differentiable. -/
theorem ballDiv_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F G : 𝔼 → 𝔼 →L[ℝ] V} {x : 𝔼} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    ballDiv (fun y => F y + G y) x = ballDiv F x + ballDiv G x := by
  simp only [ballDiv]
  rw [show (fun y => F y + G y) = F + G from rfl, fderiv_add hF hG, ← Finset.sum_add_distrib]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vector field `G` with `⟪G x, v⟫ = ℓ (F x v)`, for a functional `ℓ` and an operator
field `F`. -/
def dualField (ℓ : StrongDual ℝ V) (F : 𝔼 → 𝔼 →L[ℝ] V) (x : 𝔼) : 𝔼 :=
  (toDual ℝ 𝔼).symm (ℓ.comp (F x))

/-- The linear map behind `dualField`. -/
def dualFieldCLM (ℓ : StrongDual ℝ V) : (𝔼 →L[ℝ] V) →L[ℝ] 𝔼 :=
  (toDual ℝ 𝔼).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ 𝔼 V ℝ ℓ)

/-- `dualField` through `dualFieldCLM`. -/
theorem dualField_eq (ℓ : StrongDual ℝ V) (F : 𝔼 → 𝔼 →L[ℝ] V) :
    dualField ℓ F = fun x => dualFieldCLM ℓ (F x) := rfl

/-- `⟪dualField ℓ F x, v⟫ = ℓ (F x v)`. -/
theorem inner_dualField (ℓ : StrongDual ℝ V) (F : 𝔼 → 𝔼 →L[ℝ] V) (x v : 𝔼) :
    ⟪dualField ℓ F x, v⟫_ℝ = ℓ (F x v) := by
  rw [dualField, toDual_symm_apply]
  rfl

/-- The coordinates of `dualFieldCLM ℓ T` are `ℓ (T eᵢ)`. -/
theorem dualFieldCLM_apply_apply (ℓ : StrongDual ℝ V) (T : 𝔼 →L[ℝ] V) (i : Fin m) :
    dualFieldCLM ℓ T i = ℓ (T (EuclideanSpace.single i 1)) := by
  have h := inner_dualField ℓ (fun _ => T) 0 (EuclideanSpace.single i 1)
  rw [real_inner_comm, EuclideanSpace.inner_single_left] at h
  simpa [dualField_eq] using h

/-- `dualField` is `C^k` where `F` is. -/
theorem contDiffOn_dualField (ℓ : StrongDual ℝ V) {F : 𝔼 → 𝔼 →L[ℝ] V} {k : WithTop ℕ∞} {U : Set 𝔼}
    (hF : ContDiffOn ℝ k F U) : ContDiffOn ℝ k (dualField ℓ F) U := by
  rw [dualField_eq]
  exact (dualFieldCLM ℓ).contDiff.comp_contDiffOn hF

/-- `div (dualField ℓ F) = ℓ (ballDiv F)`. -/
theorem divergence_dualField (ℓ : StrongDual ℝ V) {F : 𝔼 → 𝔼 →L[ℝ] V} {x : 𝔼}
    (hF : DifferentiableAt ℝ F x) : divergence (dualField ℓ F) x = ℓ (ballDiv F x) := by
  have h : HasFDerivAt (dualField ℓ F) ((dualFieldCLM ℓ).comp (fderiv ℝ F x)) x := by
    rw [dualField_eq]
    exact (dualFieldCLM ℓ).hasFDerivAt.comp x hF.hasFDerivAt
  rw [divergence_eq_sum, h.fderiv, ballDiv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, dualFieldCLM_apply_apply]

variable [CompleteSpace V]

/-- **The divergence theorem on `Ω⁺` for operator fields**: for `F : ℝᵐ → L(ℝᵐ, V)` of class `C¹`
near `{ρ ≤ 0}`, `∫_{Ω⁺} div F = ∫ F(ζ) ν(ζ) dσ(ζ)`, `div F = ∑ᵢ ∂ᵢ F eᵢ`. -/
theorem integral_inner_ballDiv {F : 𝔼 → 𝔼 →L[ℝ] V} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : {x | D.ρ x ≤ 0} ⊆ U) (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in D.inner, ballDiv F x = ∫ ζ, F ζ (D.normal ζ) ∂D.surfaceMeasure := by
  have hcpt : IsCompact {x | D.ρ x ≤ 0} := D.isCompact_le zero_le_one
  have hin : D.inner ⊆ {x | D.ρ x ≤ 0} := fun x (hx : D.ρ x < 0) => le_of_lt hx
  have hdiv : IntegrableOn (ballDiv F) D.inner :=
    (((continuousOn_ballDiv hU hF).mono hsub).integrableOn_compact hcpt).mono_set hin
  have hbd : ContinuousOn (fun ζ => F ζ (D.normal ζ)) D.boundary :=
    (hF.continuousOn.mono fun x (hx : x ∈ {x | D.ρ x = 0}) => hsub (le_of_eq hx)).clm_apply
      (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx)
  have hint := D.integrable_of_continuousOn hbd
  have hdF : ∀ x ∈ U, DifferentiableAt ℝ F x := fun x hx =>
    (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  rw [← ℓ.integral_comp_comm hdiv, ← ℓ.integral_comp_comm hint]
  have hG := contDiffOn_dualField ℓ hF
  have hGint : IntegrableOn (divergence (dualField ℓ F)) D.inner :=
    (ℓ.integrableOn_comp hdiv).congr_fun (fun x hx => (divergence_dualField ℓ
      (hdF x (hsub (hin hx)))).symm) D.isOpen_inner.measurableSet
  have hmain := D.integral_divergence_inner_of_continuousOn (hG.mono (hin.trans hsub))
    (hG.continuousOn.mono hsub) hGint
  rw [setIntegral_congr_fun D.isOpen_inner.measurableSet fun x hx =>
    divergence_dualField ℓ (hdF x (hsub (hin hx)))] at hmain
  rw [hmain]
  exact integral_congr_ae (Eventually.of_forall fun ζ => inner_dualField ℓ F ζ _)

/-- **The divergence theorem on `Ω⁻` for operator fields**: for `F : ℝᵐ → L(ℝᵐ, V)` vanishing off a
compact `K` and of class `C¹` on an open `U ⊇ {ρ ≥ 0} ∩ K`, `∫_{Ω⁻} div F = −∫ F(ζ) ν(ζ) dσ(ζ)`. -/
theorem integral_outer_ballDiv {F : 𝔼 → 𝔼 →L[ℝ] V} {U K : Set 𝔼} (hU : IsOpen U)
    (hK : IsCompact K) (hFK : ∀ x ∉ K, F x = 0) (hsub : {x | 0 ≤ D.ρ x} ∩ K ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in D.outer, ballDiv F x = -∫ ζ, F ζ (D.normal ζ) ∂D.surfaceMeasure := by
  set W := U ∪ Kᶜ
  have hWo : IsOpen W := hU.union hK.isClosed.isOpen_compl
  have hFW : ContDiffOn ℝ 1 F W :=
    contDiffOn_union_of_eqOn_zero hU hK.isClosed.isOpen_compl hF fun x hx => hFK x hx
  have hTW : {x | 0 ≤ D.ρ x} ⊆ W := fun x hx => by
    by_cases hxK : x ∈ K
    · exact Or.inl (hsub ⟨hx, hxK⟩)
    · exact Or.inr hxK
  have hT : IsClosed {x | 0 ≤ D.ρ x} := isClosed_le continuous_const D.continuous
  have hout : D.outer ⊆ {x | 0 ≤ D.ρ x} := fun x (hx : 0 < D.ρ x) => le_of_lt hx
  have hloc : ∀ x, x ∉ K → F =ᶠ[𝓝 x] 0 := fun x hx => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hFK y hy
  have hdiv : IntegrableOn (ballDiv F) D.outer :=
    (integrableOn_of_continuousOn_inter_of_eq_zero hT hK
      (((continuousOn_ballDiv hWo hFW).mono hTW).mono inter_subset_left)
      fun x _ hx => ballDiv_of_eventuallyEq_zero (hloc x hx)).mono_set hout
  have hbd : ContinuousOn (fun ζ => F ζ (D.normal ζ)) D.boundary :=
    (hFW.continuousOn.mono fun x (hx : x ∈ {x | D.ρ x = 0}) => hTW (ge_of_eq hx)).clm_apply
      (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx)
  have hint := D.integrable_of_continuousOn hbd
  have hdF : ∀ x ∈ W, DifferentiableAt ℝ F x := fun x hx =>
    (hFW.contDiffAt (hWo.mem_nhds hx)).differentiableAt one_ne_zero
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  rw [map_neg, ← ℓ.integral_comp_comm hdiv, ← ℓ.integral_comp_comm hint]
  have hG := contDiffOn_dualField ℓ hFW
  have hGint : IntegrableOn (divergence (dualField ℓ F)) D.outer :=
    (ℓ.integrableOn_comp hdiv).congr_fun (fun x hx => (divergence_dualField ℓ
      (hdF x (hTW (hout hx)))).symm) D.isOpen_outer.measurableSet
  have hcs : HasCompactSupport (dualField ℓ F) :=
    HasCompactSupport.intro hK fun x hx => by simp [dualField, hFK x hx]
  have hmain := D.integral_divergence_outer_of_continuousOn (hG.mono (hout.trans hTW))
    (hG.continuousOn.mono hTW) hcs hGint
  rw [setIntegral_congr_fun D.isOpen_outer.measurableSet fun x hx =>
    divergence_dualField ℓ (hdF x (hTW (hout hx)))] at hmain
  rw [hmain]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ζ => inner_dualField ℓ F ζ _)

end VectorDivergence

/-! ## The domains in the coordinates `EuclideanPoint m` -/

section Domains

variable {m : ℕ} (D : SmoothDomain m)

/-- The interior domain `Ω⁺` in the coordinates `EuclideanPoint m` of the Clifford library. -/
def domainInner : Set (EuclideanPoint m) := (euclideanSpaceEquiv m).symm ⁻¹' D.inner

/-- The exterior domain `Ω⁻` in the coordinates `EuclideanPoint m`. -/
def domainOuter : Set (EuclideanPoint m) := (euclideanSpaceEquiv m).symm ⁻¹' D.outer

/-- The boundary `∂Ω` in the coordinates `EuclideanPoint m`. -/
def domainBoundary : Set (EuclideanPoint m) := (euclideanSpaceEquiv m).symm ⁻¹' D.boundary

/-- Membership in the boundary, read in either model. -/
theorem mem_domainBoundary_euclideanSpaceEquiv {ζ : EuclideanSpace ℝ (Fin m)} :
    euclideanSpaceEquiv m ζ ∈ domainBoundary D ↔ ζ ∈ D.boundary := by
  simp [domainBoundary]

/-- A point off the boundary differs from every boundary point: `ζ − Y ≠ 0`. -/
theorem sub_ne_zero_of_mem_boundary {Y : EuclideanPoint m} (hY : Y ∉ domainBoundary D)
    {ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ∈ D.boundary) : euclideanSpaceEquiv m ζ - Y ≠ 0 :=
  fun h => hY (by rw [← sub_eq_zero.1 h]; exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)

/-- `Ω⁺` is open. -/
theorem isOpen_domainInner : IsOpen (domainInner D) :=
  D.isOpen_inner.preimage (euclideanSpaceEquiv m).symm.continuous

/-- `Ω⁻` is open. -/
theorem isOpen_domainOuter : IsOpen (domainOuter D) :=
  D.isOpen_outer.preimage (euclideanSpaceEquiv m).symm.continuous

/-- `∂Ω` is closed. -/
theorem isClosed_domainBoundary : IsClosed (domainBoundary D) :=
  D.isClosed_boundary.preimage (euclideanSpaceEquiv m).symm.continuous

/-- `closure Ω⁺ = {ρ ≤ 0}`. -/
theorem closure_domainInner :
    closure (domainInner D) = (euclideanSpaceEquiv m).symm ⁻¹' {x | D.ρ x ≤ 0} := by
  have h := (euclideanSpaceEquiv m).symm.toHomeomorph.preimage_closure D.inner
  rw [D.closure_inner] at h
  exact h.symm

/-- `closure Ω⁻ = {ρ ≥ 0}`. -/
theorem closure_domainOuter :
    closure (domainOuter D) = (euclideanSpaceEquiv m).symm ⁻¹' {x | 0 ≤ D.ρ x} := by
  have h := (euclideanSpaceEquiv m).symm.toHomeomorph.preimage_closure D.outer
  rw [D.closure_outer] at h
  exact h.symm

/-- `closure Ω⁺` is compact. -/
theorem isCompact_closure_domainInner : IsCompact (closure (domainInner D)) := by
  rw [closure_domainInner]
  exact (euclideanSpaceEquiv m).symm.toHomeomorph.isCompact_preimage.2 (D.isCompact_le zero_le_one)

/-- `∂Ω` is compact. -/
theorem isCompact_domainBoundary : IsCompact (domainBoundary D) :=
  (euclideanSpaceEquiv m).symm.toHomeomorph.isCompact_preimage.2 D.isCompact_boundary

/-- `∂Ω ⊆ closure Ω⁺`. -/
theorem domainBoundary_subset_closure_domainInner :
    domainBoundary D ⊆ closure (domainInner D) := by
  rw [closure_domainInner]
  exact fun x (hx : D.ρ _ = 0) => le_of_eq hx

/-- `∂Ω ⊆ closure Ω⁻`. -/
theorem domainBoundary_subset_closure_domainOuter :
    domainBoundary D ⊆ closure (domainOuter D) := by
  rw [closure_domainOuter]
  exact fun x (hx : D.ρ _ = 0) => ge_of_eq hx

/-- Points of `Ω⁺` are off the boundary. -/
theorem notMem_domainBoundary_of_mem_domainInner {x : EuclideanPoint m}
    (hx : x ∈ domainInner D) :
    x ∉ domainBoundary D := fun h => (ne_of_lt (show D.ρ _ < 0 from hx)) h

/-- Points of `Ω⁻` are off the boundary. -/
theorem notMem_domainBoundary_of_mem_domainOuter {x : EuclideanPoint m}
    (hx : x ∈ domainOuter D) :
    x ∉ domainBoundary D := fun h => (ne_of_gt (show 0 < D.ρ _ from hx)) h

/-- Points of `Ω⁺` are off `closure Ω⁻`. -/
theorem notMem_closure_domainOuter_of_mem_domainInner {x : EuclideanPoint m}
    (hx : x ∈ domainInner D) : x ∉ closure (domainOuter D) := by
  rw [closure_domainOuter]
  exact fun h => not_le.2 (show D.ρ _ < 0 from hx) h

/-- Points of `Ω⁻` are off `closure Ω⁺`. -/
theorem notMem_closure_domainInner_of_mem_domainOuter {x : EuclideanPoint m}
    (hx : x ∈ domainOuter D) : x ∉ closure (domainInner D) := by
  rw [closure_domainInner]
  exact fun h => not_le.2 (show 0 < D.ρ _ from hx) h

/-- Every point lies in `Ω⁺` or in `closure Ω⁻`. -/
theorem mem_domainInner_or_mem_closure_domainOuter (x : EuclideanPoint m) :
    x ∈ domainInner D ∨ x ∈ closure (domainOuter D) := by
  rw [closure_domainOuter]
  exact lt_or_ge (D.ρ ((euclideanSpaceEquiv m).symm x)) 0

/-- Set integrals on `EuclideanSpace` may be computed on `EuclideanPoint`. -/
theorem setIntegral_euclideanSpaceEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : EuclideanPoint m → F) (A : Set (EuclideanSpace ℝ (Fin m))) :
    ∫ x in A, S (euclideanSpaceEquiv m x) = ∫ y in (euclideanSpaceEquiv m).symm ⁻¹' A, S y := by
  have h := measurePreserving_euclideanSpaceEquiv.setIntegral_preimage_emb
    (euclideanSpaceEquiv m).toHomeomorph.measurableEmbedding S ((euclideanSpaceEquiv m).symm ⁻¹' A)
  have hs : euclideanSpaceEquiv m ⁻¹' ((euclideanSpaceEquiv m).symm ⁻¹' A) = A := by
    ext x; simp
  rw [hs] at h
  exact h

end Domains

/-! ## Between the boundary and a large sphere -/

section ShellField

variable {m : ℕ} (D : SmoothDomain m)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-- A compact set inside the open ball `B(0, R)` lies in a smaller ball `B(0, r)`, `0 < r < R`. -/
theorem exists_lt_subset_ball_zero {K : Set 𝔼} (hK : IsCompact K) (hKn : K.Nonempty) {R : ℝ}
    (hKR : K ⊆ ball 0 R) : ∃ M, 0 ≤ M ∧ M < R ∧ ∀ x ∈ K, ‖x‖ ≤ M := by
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKn continuous_norm.continuousOn
  exact ⟨‖x₀‖, norm_nonneg _, by simpa using hKR hx₀, fun x hx => hmax hx⟩

/-- **The divergence theorem between `∂Ω` and a sphere, for operator fields**: for `{ρ ≤ 0}` inside
the ball `B(0, R)` and `F` of class `C¹` near `{ρ ≥ 0} ∩ B̄(0, R)`,
`∫_{Ω⁻ ∩ B(0, R)} div F = R^{m−1} ∫_{S^{m−1}} F(Rω) ω dσ(ω) − ∫ F(ζ) ν(ζ) dσ(ζ)`, by a smooth
bump splitting `F` into a field near `∂Ω` (the divergence theorem on `Ω⁻`) and a field near the
sphere (the divergence theorem on the ball). -/
theorem integral_shell_ballDiv (hm : 0 < m) {F : 𝔼 → 𝔼 →L[ℝ] V} {U : Set 𝔼} {R : ℝ}
    (hU : IsOpen U) (hR : {x | D.ρ x ≤ 0} ⊆ ball 0 R)
    (hsub : {x | 0 ≤ D.ρ x} ∩ closedBall 0 R ⊆ U) (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in D.outer ∩ ball 0 R, ballDiv F x =
      sphereFlux (fun y => F (0 + y)) R - ∫ ζ, F ζ (D.normal ζ) ∂D.surfaceMeasure := by
  obtain ⟨M, hM0, hMR, hM⟩ := exists_lt_subset_ball_zero (D.isCompact_le zero_le_one)
    (D.nonempty_inner.mono fun x (hx : x ∈ {x | D.ρ x < 0}) => show D.ρ x ≤ 0 from le_of_lt hx) hR
  set r₁ := (2 * M + R) / 3
  set r₂ := (M + 2 * R) / 3
  have hMr₁ : M < r₁ := by simp only [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by simp only [r₁, r₂]; linarith
  have hr₂R : r₂ < R := by simp only [r₂]; linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨χ, hχin, hχout⟩ : ∃ χ : ContDiffBump (0 : 𝔼), χ.rIn = r₁ ∧ χ.rOut = r₂ :=
    ⟨⟨r₁, r₂, by linarith, hr₁₂⟩, rfl, rfl⟩
  have hχ1 : ∀ x, ‖x‖ ≤ r₁ → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by rw [hχin]; simpa using hx)
  have hχ0 : ∀ x, r₂ ≤ ‖x‖ → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by rw [hχout]; simpa using hx)
  have hin : ∀ x, D.ρ x ≤ 0 → ‖x‖ < r₁ := fun x hx => (hM x hx).trans_lt hMr₁
  obtain ⟨F₁, hF₁def⟩ : ∃ F₁ : 𝔼 → 𝔼 →L[ℝ] V, F₁ = fun x => χ x • F x := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂def⟩ : ∃ F₂ : 𝔼 → 𝔼 →L[ℝ] V, F₂ = fun x => (1 - χ x) • F x := ⟨_, rfl⟩
  have hχc : ContDiff ℝ 1 (fun x => χ x) := χ.contDiff
  have hF₁ : ContDiffOn ℝ 1 F₁ U := hF₁def ▸ hχc.contDiffOn.smul hF
  have hF₂U : ContDiffOn ℝ 1 F₂ U := hF₂def ▸ (contDiffOn_const.sub hχc.contDiffOn).smul hF
  have hF₂ : ContDiffOn ℝ 1 F₂ (U ∪ ball 0 r₁) :=
    contDiffOn_union_of_eqOn_zero hU isOpen_ball hF₂U fun x hx => by
      simp [hF₂def, hχ1 x (le_of_lt (by simpa using hx))]
  have hcl : IsCompact ({x | 0 ≤ D.ρ x} ∩ closedBall 0 R) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const D.continuous)
  have hshell : D.outer ∩ ball 0 R ⊆ {x | 0 ≤ D.ρ x} ∩ closedBall 0 R := fun x hx =>
    ⟨le_of_lt (show 0 < D.ρ x from hx.1), ball_subset_closedBall hx.2⟩
  have hdF : ∀ G : 𝔼 → 𝔼 →L[ℝ] V, ContDiffOn ℝ 1 G U → ∀ x ∈ U, DifferentiableAt ℝ G x :=
    fun G hG x hx => (hG.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hint : ∀ G : 𝔼 → 𝔼 →L[ℝ] V, ContDiffOn ℝ 1 G U →
      IntegrableOn (ballDiv G) (D.outer ∩ ball 0 R) := fun G hG =>
    (((continuousOn_ballDiv hU hG).mono hsub).integrableOn_compact hcl).mono_set hshell
  -- near the boundary: the divergence theorem on `Ω⁻`
  have h₁ : ∫ x in D.outer, ballDiv F₁ x = -∫ ζ, F ζ (D.normal ζ) ∂D.surfaceMeasure := by
    rw [integral_outer_ballDiv D hU (isCompact_closedBall (0 : 𝔼) r₂)
      (fun x hx => by
        have : r₂ < ‖x‖ := by simpa using hx
        simp [hF₁def, hχ0 x this.le])
      (fun x hx => hsub ⟨hx.1, closedBall_subset_closedBall hr₂R.le hx.2⟩) hF₁]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    simp [hF₁def, hχ1 ζ (le_of_lt (hin ζ (le_of_eq hζ)))]
  have h₁' : ∫ x in D.outer, ballDiv F₁ x = ∫ x in D.outer ∩ ball 0 R, ballDiv F₁ x := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero D.isOpen_outer.measurableSet
      inter_subset_left fun x hx => ballDiv_of_eventuallyEq_zero ?_
    have hxR : R ≤ ‖x‖ := by
      by_contra h
      exact hx.2 ⟨hx.1, by simpa using not_le.1 h⟩
    have ho : IsOpen {y : 𝔼 | r₂ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhds (show r₂ < ‖x‖ by linarith)] with y hy
    simp [hF₁def, hχ0 y (le_of_lt hy)]
  -- near the sphere: the divergence theorem on the ball
  have hball : closedBall (0 : 𝔼) R ⊆ U ∪ ball 0 r₁ := fun x hx => by
    by_cases hρ : 0 ≤ D.ρ x
    · exact Or.inl (hsub ⟨hρ, hx⟩)
    · exact Or.inr (by simpa using hin x (le_of_lt (not_le.1 hρ)))
  have h₂ := integral_ball_ballDiv_center hm (hU.union isOpen_ball) hF₂ 0 hR0 hball
  have hsph : sphereFlux (fun y => F₂ (0 + y)) R = sphereFlux (fun y => F (0 + y)) R := by
    unfold sphereFlux
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have : χ (0 + R • (u : 𝔼)) = 0 :=
      hχ0 _ (by rw [zero_add, norm_smul_coe_unitSphere hR0.le]; exact hr₂R.le)
    rw [zero_add] at this
    simp [hF₂def, this]
  have h₂' : ∫ x in ball 0 R, ballDiv F₂ x = ∫ x in D.outer ∩ ball 0 R, ballDiv F₂ x := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      inter_subset_right fun x hx => ballDiv_of_eventuallyEq_zero ?_
    have hρ : D.ρ x ≤ 0 := not_lt.1 fun h => hx.2 ⟨h, hx.1⟩
    filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : 𝔼) r₁ by simpa using hin x hρ)]
      with y hy
    simp [hF₂def, hχ1 y (le_of_lt (by simpa using hy))]
  -- the two pieces add up to `F`
  have hsum : ∫ x in D.outer ∩ ball 0 R, ballDiv F x =
      (∫ x in D.outer ∩ ball 0 R, ballDiv F₁ x) + ∫ x in D.outer ∩ ball 0 R, ballDiv F₂ x := by
    refine Eq.trans ?_ (integral_add (hint F₁ hF₁) (hint F₂ hF₂U))
    refine setIntegral_congr_fun (D.isOpen_outer.inter isOpen_ball).measurableSet fun x hx => ?_
    have hxU := hsub (hshell hx)
    have hF12 : (fun y => F₁ y + F₂ y) = F := by
      funext y; simp only [hF₁def, hF₂def, ← add_smul, add_sub_cancel, one_smul]
    rw [← ballDiv_add (hdF F₁ hF₁ x hxU) (hdF F₂ hF₂U x hxU), hF12]
  rw [hsum, ← h₁', h₁, ← h₂', h₂, hsph]
  abel

end ShellField

section Shell

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- `Ω⁻ ∩ B(0, R)` read in the coordinates `EuclideanPoint`. -/
theorem symm_preimage_inter_ball (R : ℝ) :
    (𝔢).symm ⁻¹' (D.outer ∩ ball 0 R) = domainOuter D ∩ euclideanBall 0 R := by
  ext y
  have h := mem_euclideanBall_iff (c := (0 : EuclideanPoint (n + 1))) (R := R) (y := (𝔢).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h
  exact ⟨fun hy => ⟨hy.1, h.2 hy.2⟩, fun hy => ⟨hy.1, h.1 hy.2⟩⟩

/-- `closure Ω⁻ ∩ {|y| ≤ R}` is compact. -/
theorem isCompact_closure_domainOuter_inter (R : ℝ) :
    IsCompact (closure (domainOuter D) ∩ euclideanClosedBall 0 R) :=
  (isCompact_euclideanClosedBall 0 R).inter_left isClosed_closure

/-- For `closure Ω⁺ ⊆ {|y| < R}`, the sphere `|y| = R` lies in
`closure Ω⁻ ∩ {|y| ≤ R}`. -/
theorem sphere_subset_closure_domainOuter_inter {R : ℝ}
    (hR : closure (domainInner D) ⊆ euclideanBall 0 R) :
    {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = R} ⊆
      closure (domainOuter D) ∩ euclideanClosedBall 0 R := fun y (hy : _ = R) =>
  ⟨(mem_domainInner_or_mem_closure_domainOuter D y).resolve_left fun h =>
    (ne_of_lt (hR (subset_closure h))) hy, le_of_eq hy⟩

/-- For `closure Ω⁺ ⊆ {|y| < R}`, `∂Ω ⊆ closure Ω⁻ ∩ {|y| ≤ R}`. -/
theorem domainBoundary_subset_closure_domainOuter_inter {R : ℝ}
    (hR : closure (domainInner D) ⊆ euclideanBall 0 R) :
    domainBoundary D ⊆ closure (domainOuter D) ∩ euclideanClosedBall 0 R := fun _ hy =>
  ⟨domainBoundary_subset_closure_domainOuter D hy,
    euclideanBall_subset_euclideanClosedBall 0 R
      (hR (domainBoundary_subset_closure_domainInner D hy))⟩

/-- A ball `|y| < R` containing `closure Ω⁺` and a given point exists for all large `R`. -/
theorem eventually_closure_domainInner_subset_euclideanBall (x : EuclideanPoint (n + 1)) :
    ∀ᶠ R in atTop, closure (domainInner D) ⊆ euclideanBall 0 R ∧ x ∈ euclideanBall 0 R := by
  obtain ⟨M, hM⟩ := (isCompact_closure_domainInner D).exists_bound_of_continuousOn
    continuous_euclideanNorm.continuousOn
  filter_upwards [eventually_gt_atTop (max M (euclideanNorm x))] with R hR
  refine ⟨fun y hy => ?_, ?_⟩
  · show euclideanNorm (y - 0) < R
    rw [sub_zero]
    exact ((le_abs_self _).trans (hM y hy)).trans_lt ((le_max_left _ _).trans_lt hR)
  · show euclideanNorm (x - 0) < R
    rw [sub_zero]
    exact (le_max_right _ _).trans_lt hR

end Shell

end ClassicalAnalysis

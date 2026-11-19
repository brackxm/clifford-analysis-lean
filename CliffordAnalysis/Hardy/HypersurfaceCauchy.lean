/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyTransform
public import ClassicalAnalysis.SmoothDomain.SurfaceMeasure

/-!
# The Clifford–Stokes theorem and the Cauchy integral formulas on a smooth domain

For a bounded domain `Ω⁺ = {ρ < 0}` of `ℝ^{n+1}` with smooth defining function `ρ`
(`ClassicalAnalysis.SmoothDomain`), exterior `Ω⁻ = {ρ > 0}`, boundary `∂Ω = {ρ = 0}`, surface
measure `σ` and outward unit normal `ν` (`ClassicalAnalysis/SmoothDomain/SurfaceMeasure.lean`),
read in the coordinates of the Clifford library through `euclideanSpaceEquiv` (`domainInner`,
`domainOuter`, `domainBoundary`), with the Clifford normal `ν(ζ) = ∑ⱼ νⱼ(ζ) eⱼ`
(`cliffordNormal`) and the flux `∫_{∂Ω} g ν f dσ` (`boundaryFlux`):

* **the divergence theorem for operator fields** `F : ℝᵐ → L(ℝᵐ, V)`, `div F = ∑ᵢ ∂ᵢ F eᵢ`, on
  `Ω⁺`, on `Ω⁻` and between `∂Ω` and a large sphere (`integral_inner_ballDiv`,
  `integral_outer_ballDiv`, `integral_shell_ballDiv`), from the scalar divergence theorems through
  the fields `⟪G, v⟫ = ℓ (F v)` (`dualField`) and a smooth bump;
* **the Clifford–Stokes theorem** `∫_{∂Ω} g ν f dσ = ∫_{Ω⁺} ((g ∂) f + g (∂ f))`
  (`boundaryFlux_eq_integral_inner`), on `Ω⁻` for `f` of compact support with the opposite sign
  (`boundaryFlux_eq_neg_integral_outer`), and between `∂Ω` and a sphere
  (`ballFluxMul_sub_boundaryFlux_eq_integral`);
* **the Cauchy–Pompeiu formula** `f(x) = ∫_{∂Ω} E(ζ − x) ν f dσ − ∫_{Ω⁺} E(y − x) ∂f(y) dy` for
  `x ∈ Ω⁺` (`cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub`), `0` for `x ∈ Ω⁻`
  (`boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter`), through the library's
  `cauchyPompeiu_of_stokes`; hence **the Cauchy integral formula**: for `f` of class `C¹` near
  `closure Ω⁺` and monogenic in `Ω⁺`, `∫_{∂Ω} E(ζ − x) ν f dσ` is `f(x)` in `Ω⁺` and `0` in `Ω⁻`
  (`boundaryFlux_fundamentalSolution_sub_of_mem_domainInner`, `…_of_mem_domainOuter`,
  `…_of_cliffordContDiff`);
* **the exterior Cauchy formula**: for `f` of class `C¹` near `closure Ω⁻`, monogenic in `Ω⁻` and
  vanishing at infinity, `∫_{∂Ω} E(ζ − x) ν f dσ` is `−f(x)` in `Ω⁻` and `0` in `Ω⁺`
  (`boundaryFlux_fundamentalSolution_sub_eq_neg_of_tendsto`,
  `boundaryFlux_fundamentalSolution_sub_eq_zero_of_tendsto`), from the Cauchy formula between `∂Ω`
  and the sphere `|y| = R` and the flux through the large spheres tending to `0`;
* **the Cauchy integral** `C[f](x) = ∫_{∂Ω} E(ζ − x) ν(ζ) f(ζ) dσ(ζ)` of a density
  (`hypersurfaceCauchy`): monogenic off `∂Ω` for `f ∈ L¹(σ)` by Morera's theorem with spheres and
  Fubini (`smoothMonogenicOnNhd_hypersurfaceCauchy`), vanishing at infinity
  (`tendsto_hypersurfaceCauchy_cocompact`), reproducing monogenic functions
  (`hypersurfaceCauchy_of_mem_domainInner`, …), and `C[1] = 1` in `Ω⁺`, `0` in `Ω⁻`
  (`hypersurfaceCauchy_one_of_mem_domainInner`, `hypersurfaceCauchy_one_of_mem_domainOuter`).

Here `E(z) = −z/(σ(Sⁿ) |z|^{n+1}) = z̄/(σ(Sⁿ) |z|^{n+1})` is `fundamentalSolution`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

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

/-! ## The Clifford normal and the boundary flux -/

section Flux

variable {m : ℕ} (D : SmoothDomain m)

/-- The Clifford normal `ν(ζ) = ∑ⱼ νⱼ(ζ) eⱼ`. -/
def cliffordNormal (ζ : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m :=
  CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (D.normal ζ))

/-- The interior domain `Ω⁺` in the coordinates `EuclideanPoint m` of the Clifford library. -/
def domainInner : Set (EuclideanPoint m) := (euclideanSpaceEquiv m).symm ⁻¹' D.inner

/-- The exterior domain `Ω⁻` in the coordinates `EuclideanPoint m`. -/
def domainOuter : Set (EuclideanPoint m) := (euclideanSpaceEquiv m).symm ⁻¹' D.outer

/-- The boundary `∂Ω` in the coordinates `EuclideanPoint m`. -/
def domainBoundary : Set (EuclideanPoint m) := (euclideanSpaceEquiv m).symm ⁻¹' D.boundary

/-- The flux `∫_{∂Ω} g(ζ) ν(ζ) f(ζ) dσ(ζ)` of the pair `g`, `f` through the boundary, in
coordinates. -/
def boundaryFlux (g f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EuclideanCliffordCoordinates m :=
  ∫ ζ, euclideanCliffordCoordinateEquiv m
    (g (euclideanSpaceEquiv m ζ) * cliffordNormal D ζ * f (euclideanSpaceEquiv m ζ))
    ∂D.surfaceMeasure

/-- Membership in the boundary, read in either model. -/
theorem mem_domainBoundary_euclideanSpaceEquiv {ζ : EuclideanSpace ℝ (Fin m)} :
    euclideanSpaceEquiv m ζ ∈ domainBoundary D ↔ ζ ∈ D.boundary := by
  simp [domainBoundary]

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

/-- The flux is real linear in `g`. -/
theorem boundaryFlux_smul_left (r : ℝ) (g f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    boundaryFlux D (fun y => r • g y) f = r • boundaryFlux D g f := by
  simp only [boundaryFlux, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [smul_mul_assoc, map_smul]

/-- The flux depends only on the values of `g` and `f` on the boundary. -/
theorem boundaryFlux_congr {g₁ g₂ f₁ f₂ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : EqOn g₁ g₂ (domainBoundary D)) (hf : EqOn f₁ f₂ (domainBoundary D)) :
    boundaryFlux D g₁ f₁ = boundaryFlux D g₂ f₂ := by
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  have h := (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ
  simp only [hg h, hf h]

end Flux

/-! ## Stokes' theorem -/

section Stokes

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- The flux in terms of Clifford products in coordinates. -/
theorem boundaryFlux_eq_integral_cliffordMulCoord
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    boundaryFlux D g f = ∫ ζ, 𝕄 (𝕄 (cliffordCoordinates g (𝔢 ζ))
      (cliffordVectorCoord (n + 1) (𝔢 (D.normal ζ)))) (cliffordCoordinates f (𝔢 ζ))
      ∂D.surfaceMeasure := by
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [cliffordCoordinates_apply, cliffordVectorCoord_apply, cliffordMulCoord_apply,
    cliffordNormal]

/-- The boundary flux of the field `v ↦ g v f` is `∫ g ν f dσ`. -/
theorem integral_mulFieldBilin_normal
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ∫ ζ, mulFieldBilin n (cliffordCoordinates g (𝔢 ζ)) (cliffordCoordinates f (𝔢 ζ))
      (D.normal ζ) ∂D.surfaceMeasure = boundaryFlux D g f := by
  rw [boundaryFlux_eq_integral_cliffordMulCoord]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [mulFieldBilin_apply]

/-- **The Clifford–Stokes theorem on `Ω⁺`**:
`∫_{∂Ω} g ν f dσ = ∫_{Ω⁺} ((g ∂) f + g (∂ f))` for `g`, `f` of class `C¹` near `closure Ω⁺`. -/
theorem boundaryFlux_eq_integral_inner
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    boundaryFlux D g f = ∫ x in domainInner D,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hsub' : {x | D.ρ x ≤ 0} ⊆ 𝔢 ⁻¹' U := fun x hx => hsub (by
    rw [closure_domainInner]; simpa using hx)
  have h := integral_inner_ballDiv D hU' hsub' (contDiffOn_mulFieldBilin_comp hg hf)
  rw [integral_mulFieldBilin_normal] at h
  rw [← h]
  refine (setIntegral_congr_fun D.isOpen_inner.measurableSet fun x hx => ?_).trans
    (setIntegral_euclideanSpaceEquiv _ D.inner)
  have hx' : 𝔢 x ∈ U := hsub' (le_of_lt (show D.ρ x < 0 from hx))
  exact ballDiv_mulFieldBilin
    (((show ContDiffOn ℝ 1 _ U from hg).contDiffAt (hU.mem_nhds hx')).differentiableAt one_ne_zero)
    (((show ContDiffOn ℝ 1 _ U from hf).contDiffAt (hU.mem_nhds hx')).differentiableAt one_ne_zero)

/-- **The Clifford–Stokes theorem on `Ω⁻`**: `∫_{∂Ω} g ν f dσ = −∫_{Ω⁻} ((g ∂) f + g (∂ f))` for
`f` vanishing off a compact `K`, and `g`, `f` of class `C¹` on an open `U ⊇ closure Ω⁻ ∩ K`. -/
theorem boundaryFlux_eq_neg_integral_outer
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U K : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : IsCompact K)
    (hfK : ∀ y ∉ K, f y = 0) (hsub : closure (domainOuter D) ∩ K ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    boundaryFlux D g f = -∫ x in domainOuter D,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hK' : IsCompact (𝔢 ⁻¹' K) := (𝔢).toHomeomorph.isCompact_preimage.2 hK
  have hFK : ∀ x ∉ 𝔢 ⁻¹' K,
      mulFieldBilin n (cliffordCoordinates g (𝔢 x)) (cliffordCoordinates f (𝔢 x)) = 0 :=
    fun x hx => by simp [cliffordCoordinates_apply, hfK _ hx]
  have hsub' : {x | 0 ≤ D.ρ x} ∩ 𝔢 ⁻¹' K ⊆ 𝔢 ⁻¹' U := fun x hx => hsub
    ⟨by rw [closure_domainOuter]; simpa using hx.1, hx.2⟩
  have h := integral_outer_ballDiv D hU' hK' hFK hsub' (contDiffOn_mulFieldBilin_comp hg hf)
  rw [integral_mulFieldBilin_normal] at h
  rw [← neg_neg (boundaryFlux D g f), ← h]
  congr 1
  refine (setIntegral_congr_fun D.isOpen_outer.measurableSet fun x hx => ?_).trans
    (setIntegral_euclideanSpaceEquiv _ D.outer)
  by_cases hxK : 𝔢 x ∈ K
  · have hx' : 𝔢 x ∈ U := hsub' ⟨le_of_lt (show 0 < D.ρ x from hx), hxK⟩
    exact ballDiv_mulFieldBilin
      (((show ContDiffOn ℝ 1 _ U from hg).contDiffAt (hU.mem_nhds hx')).differentiableAt
        one_ne_zero)
      (((show ContDiffOn ℝ 1 _ U from hf).contDiffAt (hU.mem_nhds hx')).differentiableAt
        one_ne_zero)
  · have h1 : (fun x => mulFieldBilin n (cliffordCoordinates g (𝔢 x))
        (cliffordCoordinates f (𝔢 x))) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hxK] with y hy using hFK y hy
    have h2 : f =ᶠ[𝓝 (𝔢 x)] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy using hfK y hy
    rw [ballDiv_of_eventuallyEq_zero h1, cliffordCoordinates_apply,
      smoothDirac_congr_of_eventuallyEq h2, smoothDirac_zero, hfK _ hxK]
    simp

/-- The flux of the regularized kernel `E_ε(· − x)` is continuous in `ε`, `ε = 0` included, for `x`
off the boundary and `f` continuous on it. -/
theorem continuous_boundaryFlux_regularizedCauchyKernel {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) (domainBoundary D)) :
    Continuous fun ε => boundaryFlux D (fun y => regularizedCauchyKernel (n + 1) ε (y - x)) f := by
  have hne : ∀ ζ ∈ D.boundary, 𝔢 ζ - x ≠ 0 := fun ζ hζ h => hx (by
    rw [← sub_eq_zero.1 h]; exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
  have hz : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => 𝔢 p.2 - x := by fun_prop
  have hN : Continuous fun z : EuclideanPoint (n + 1) => euclideanNormSq z := by
    simp only [euclideanNormSq]; fun_prop
  have hK : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝔈 (regularizedCauchyKernel (n + 1) p.1 (𝔢 p.2 - x))) (univ ×ˢ D.boundary) := by
    have : (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
        𝔈 (regularizedCauchyKernel (n + 1) p.1 (𝔢 p.2 - x))) = fun p =>
        (euclideanNormSq (𝔢 p.2 - x) + p.1 ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) •
          cliffordVectorCoord (n + 1) (𝔢 p.2 - x) := by
      funext p; rw [regularizedCauchyKernel_eq_smul, map_smul]; rfl
    rw [this]
    have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
        (euclideanNormSq (𝔢 p.2 - x) + p.1 ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2))
        (univ ×ˢ D.boundary) :=
      (((hN.comp hz).add (continuous_fst.pow 2)).continuousOn).rpow_const fun p hp =>
        Or.inl (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (euclideanNormSq_nonneg _)
          (euclideanNormSq_ne_zero (hne p.2 hp.2)).symm) (sq_nonneg _)).ne'
    exact h1.smul ((cliffordVectorCoord (n + 1)).continuous.comp hz).continuousOn
  have hk : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝕄 (𝔈 (regularizedCauchyKernel (n + 1) p.1 (𝔢 p.2 - x)))
        (cliffordVectorCoord (n + 1) (𝔢 (D.normal p.2)))) (univ ×ˢ D.boundary) :=
    ((𝕄).continuous.comp_continuousOn hK).clm_apply
      (((cliffordVectorCoord (n + 1)).continuous.comp (𝔢).continuous).comp_continuousOn
        (D.continuousOn_normal.comp continuous_snd.continuousOn
          fun p hp => D.gradient_ne_zero _ hp.2))
  have hh : Integrable (fun ζ => cliffordCoordinates f (𝔢 ζ)) D.surfaceMeasure :=
    D.integrable_of_continuousOn (hf.comp (𝔢).continuous.continuousOn
      fun ζ hζ => (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
  have h := continuousOn_integral_bilinear_surfaceMeasure D 𝕄 (k := fun ε ζ =>
    𝕄 (𝔈 (regularizedCauchyKernel (n + 1) ε (𝔢 ζ - x)))
      (cliffordVectorCoord (n + 1) (𝔢 (D.normal ζ)))) isOpen_univ hk hh
  refine (continuousOn_univ.1 h).congr fun ε => ?_
  rw [boundaryFlux_eq_integral_cliffordMulCoord]
  simp only [cliffordCoordinates_apply]

end Stokes

/-! ## The Cauchy–Pompeiu formula on `Ω⁺` -/

section Interior

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- The Cauchy–Pompeiu formula on `Ω⁺`, unnormalized: `∫_{∂Ω} K(ζ − x) ν f dσ =
−σ(Sⁿ) f(x) + ∫_{Ω⁺} K(y − x) ∂f(y) dy`, `K(z) = z/|z|^{n+1}`, for `x ∈ Ω⁺` and `f` of class `C¹`
near `closure Ω⁺`. -/
theorem boundaryFlux_cauchyKernel_sub_eq {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    boundaryFlux D (fun y => cauchyKernel (n + 1) (y - x)) f =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) +
        ∫ y in domainInner D,
          cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y :=
  cauchyPompeiu_of_stokes (isOpen_domainInner D) (isCompact_closure_domainInner D)
    subset_closure hU hsub hx hf (fun g => boundaryFlux D g f)
    (fun _ hg => boundaryFlux_eq_integral_inner D hU hsub hg hf)
    (continuous_boundaryFlux_regularizedCauchyKernel D
      (notMem_domainBoundary_of_mem_domainInner D hx)
      ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn.mono
        ((domainBoundary_subset_closure_domainInner D).trans hsub)))

/-- **The Cauchy–Pompeiu formula on `Ω⁺`**:
`f(x) = ∫_{∂Ω} E(ζ − x) ν(ζ) f(ζ) dσ(ζ) − ∫_{Ω⁺} E(y − x) ∂f(y) dy` for `x ∈ Ω⁺` and `f` of class
`C¹` near `closure Ω⁺`, `E(z) = −z/(σ(Sⁿ) |z|^{n+1})` the fundamental solution. -/
theorem cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    cliffordCoordinates f x = boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in domainInner D,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y := by
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  rw [integral_fundamentalSolution_sub_mul]
  unfold fundamentalSolution
  rw [boundaryFlux_smul_left, boundaryFlux_cauchyKernel_sub_eq D hx hU hsub hf, smul_add,
    smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul,
    add_sub_cancel_right]

/-- For `x ∈ Ω⁻`: `∫_{∂Ω} K(ζ − x) ν f dσ = ∫_{Ω⁺} K(y − x) ∂f(y) dy`, `f` of class `C¹` near
`closure Ω⁺`. -/
theorem boundaryFlux_cauchyKernel_sub_of_mem_domainOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    boundaryFlux D (fun y => cauchyKernel (n + 1) (y - x)) f =
      ∫ y in domainInner D,
        cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hsubV : closure (domainInner D) ⊆ U ∩ {x}ᶜ := fun y hy =>
    ⟨hsub hy, fun h => notMem_closure_domainInner_of_mem_domainOuter D hx (h ▸ hy)⟩
  rw [boundaryFlux_eq_integral_inner D (hU.inter isOpen_compl_singleton) hsubV
    ((show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub x).mono inter_subset_right)
    ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).mono inter_subset_left)]
  refine setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun y hy => ?_
  simp [cliffordCoordinates_apply,
    smoothRightDirac_cauchyKernel_sub x (hsubV (subset_closure hy)).2]

/-- **The Cauchy–Pompeiu formula on `Ω⁻`**: for `x ∈ Ω⁻` and `f` of class `C¹` near
`closure Ω⁺`, `∫_{∂Ω} E(ζ − x) ν f dσ − ∫_{Ω⁺} E(y − x) ∂f(y) dy = 0`. -/
theorem boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in domainInner D, cliffordCoordinates
        (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y = 0 := by
  rw [integral_fundamentalSolution_sub_mul]
  unfold fundamentalSolution
  rw [boundaryFlux_smul_left, boundaryFlux_cauchyKernel_sub_of_mem_domainOuter D hx hU hsub hf,
    sub_self]

/-- **The Cauchy integral formula on `Ω⁺`**: `∫_{∂Ω} E(ζ − x) ν(ζ) f(ζ) dσ(ζ) = f(x)` for
`x ∈ Ω⁺`, `f` of class `C¹` near `closure Ω⁺` and monogenic in `Ω⁺` (only inside: the volume
term of the Cauchy–Pompeiu formula vanishes). -/
theorem boundaryFlux_fundamentalSolution_sub_of_mem_domainInner {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainInner D)) :
    boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f =
      cliffordCoordinates f x := by
  rw [cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub D hx hU hsub hf,
    setIntegral_congr_fun (isOpen_domainInner D).measurableSet (g := fun _ => 0) fun y hy => by
      simp [cliffordCoordinates_apply, hD hy]]
  simp

/-- **Cauchy's theorem for the exterior point**: `∫_{∂Ω} E(ζ − x) ν(ζ) f(ζ) dσ(ζ) = 0` for
`x ∈ Ω⁻`, `f` of class `C¹` near `closure Ω⁺` and monogenic in `Ω⁺`. -/
theorem boundaryFlux_fundamentalSolution_sub_of_mem_domainOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainInner D)) :
    boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f = 0 := by
  have h := boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter D hx hU hsub hf
  rwa [setIntegral_congr_fun (isOpen_domainInner D).measurableSet (g := fun _ => 0) fun y hy => by
      simp [cliffordCoordinates_apply, hD hy], integral_zero, sub_zero] at h

/-- The Cauchy integral formula for `f` of class `C¹` on all of `ℝ^{n+1}` and monogenic in `Ω⁺`:
`∫_{∂Ω} E(ζ − x) ν f dσ` is `f(x)` in `Ω⁺` and `0` in `Ω⁻`. -/
theorem boundaryFlux_fundamentalSolution_sub_of_cliffordContDiff
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiff 1 f)
    (hD : EqOn (smoothDirac f) 0 (domainInner D)) {x : EuclideanPoint (n + 1)} :
    (x ∈ domainInner D →
      boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x) ∧
    (x ∈ domainOuter D → boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f = 0) :=
  ⟨fun hx => boundaryFlux_fundamentalSolution_sub_of_mem_domainInner D hx isOpen_univ
      (subset_univ _) (cliffordContDiffOn_univ.2 hf) hD,
    fun hx => boundaryFlux_fundamentalSolution_sub_of_mem_domainOuter D hx isOpen_univ
      (subset_univ _) (cliffordContDiffOn_univ.2 hf) hD⟩

end Interior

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

/-- **The Clifford–Stokes theorem between `∂Ω` and a sphere**: for `closure Ω⁺` inside the ball
`|y| < R` and `g`, `f` of class `C¹` near `closure Ω⁻ ∩ {|y| ≤ R}`,
`∫_{|y| = R} g dσ f − ∫_{∂Ω} g ν f dσ = ∫_{Ω⁻ ∩ {|y| < R}} ((g ∂) f + g (∂ f))`. -/
theorem ballFluxMul_sub_boundaryFlux_eq_integral {R : ℝ}
    (hR : closure (domainInner D) ⊆ euclideanBall 0 R)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : closure (domainOuter D) ∩ euclideanClosedBall 0 R ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    ballFluxMul 0 R g f - boundaryFlux D g f = ∫ x in domainOuter D ∩ euclideanBall 0 R,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hR' : {x | D.ρ x ≤ 0} ⊆ ball 0 R := fun x hx => by
    have h : 𝔢 x ∈ euclideanBall 0 R := hR (by rw [closure_domainInner]; simpa using hx)
    simpa using mem_euclideanBall_iff.1 h
  have hsub' : {x | 0 ≤ D.ρ x} ∩ closedBall 0 R ⊆ 𝔢 ⁻¹' U := fun x hx => hsub
    ⟨by rw [closure_domainOuter]; simpa using hx.1,
      mem_euclideanClosedBall_iff.2 (by simpa using hx.2)⟩
  have h := integral_shell_ballDiv D (Nat.succ_pos n) hU' hR' hsub'
    (contDiffOn_mulFieldBilin_comp hg hf)
  rw [integral_mulFieldBilin_normal] at h
  rw [ballFluxMul_eq_sphereFlux, map_zero, ← h, ← symm_preimage_inter_ball]
  refine (setIntegral_congr_fun (D.isOpen_outer.inter isOpen_ball).measurableSet
    fun x hx => ?_).trans (setIntegral_euclideanSpaceEquiv _ _)
  have hx' : 𝔢 x ∈ U := hsub' ⟨le_of_lt (show 0 < D.ρ x from hx.1), ball_subset_closedBall hx.2⟩
  exact ballDiv_mulFieldBilin
    (((show ContDiffOn ℝ 1 _ U from hg).contDiffAt (hU.mem_nhds hx')).differentiableAt one_ne_zero)
    (((show ContDiffOn ℝ 1 _ U from hf).contDiffAt (hU.mem_nhds hx')).differentiableAt one_ne_zero)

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

/-- The Cauchy–Pompeiu formula between `∂Ω` and the sphere `|y| = R`, unnormalized, for `x`
between them. -/
theorem ballFluxMul_sub_boundaryFlux_cauchyKernel_sub_eq {R : ℝ}
    (hR : closure (domainInner D) ⊆ euclideanBall 0 R) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D ∩ euclideanBall 0 R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : closure (domainOuter D) ∩ euclideanClosedBall 0 R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    ballFluxMul 0 R (fun y => cauchyKernel (n + 1) (y - x)) f -
        boundaryFlux D (fun y => cauchyKernel (n + 1) (y - x)) f =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) +
        ∫ y in domainOuter D ∩ euclideanBall 0 R,
          cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hR0 : 0 < R := lt_of_le_of_lt (euclideanNorm_nonneg _) hx.2
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  exact cauchyPompeiu_of_stokes ((isOpen_domainOuter D).inter (isOpen_euclideanBall 0 R))
    (isCompact_closure_domainOuter_inter D R)
    (fun y hy => ⟨subset_closure hy.1, euclideanBall_subset_euclideanClosedBall 0 R hy.2⟩)
    hU hsub hx hf (fun g => ballFluxMul 0 R g f - boundaryFlux D g f)
    (fun _ hg => ballFluxMul_sub_boundaryFlux_eq_integral D hR hU hsub hg hf)
    ((continuous_ballFluxMul_regularizedCauchyKernel hR0.le (ne_of_lt hx.2)
      (hfc.mono ((sphere_subset_closure_domainOuter_inter D hR).trans hsub))).sub
      (continuous_boundaryFlux_regularizedCauchyKernel D
        (notMem_domainBoundary_of_mem_domainOuter D hx.1)
        (hfc.mono ((domainBoundary_subset_closure_domainOuter_inter D hR).trans hsub))))

/-- **The Cauchy integral formula between `∂Ω` and a sphere**: for `f` monogenic between them,
`∫_{|y| = R} E(y − x) dσ_y f(y) − ∫_{∂Ω} E(ζ − x) ν f dσ = f(x)`. -/
theorem ballFluxMul_sub_boundaryFlux_fundamentalSolution_sub {R : ℝ}
    (hR : closure (domainInner D) ⊆ euclideanBall 0 R) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D ∩ euclideanBall 0 R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : closure (domainOuter D) ∩ euclideanClosedBall 0 R ⊆ U)
    (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 (domainOuter D ∩ euclideanBall 0 R)) :
    ballFluxMul 0 R (fun y => fundamentalSolution (n + 1) (y - x)) f -
      boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f =
        cliffordCoordinates f x := by
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  unfold fundamentalSolution
  rw [ballFluxMul_smul_left, boundaryFlux_smul_left, ← smul_sub,
    ballFluxMul_sub_boundaryFlux_cauchyKernel_sub_eq D hR hx hU hsub hf,
    setIntegral_congr_fun ((isOpen_domainOuter D).inter (isOpen_euclideanBall 0 R)).measurableSet
      (g := fun _ => 0) fun y hy => by simp [cliffordCoordinates_apply, hD hy],
    integral_zero, add_zero, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hσ.ne',
    one_smul]

/-- **Cauchy's theorem between `∂Ω` and a sphere**, for `x ∈ Ω⁺`: the fluxes of
`E(· − x) dσ f` through `|y| = R` and through `∂Ω` agree, `f` monogenic between them. -/
theorem ballFluxMul_fundamentalSolution_sub_eq_boundaryFlux {R : ℝ}
    (hR : closure (domainInner D) ⊆ euclideanBall 0 R) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : closure (domainOuter D) ∩ euclideanClosedBall 0 R ⊆ U)
    (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 (domainOuter D ∩ euclideanBall 0 R)) :
    ballFluxMul 0 R (fun y => fundamentalSolution (n + 1) (y - x)) f =
      boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f := by
  have hsubV : closure (domainOuter D) ∩ euclideanClosedBall 0 R ⊆ U ∩ {x}ᶜ := fun y hy =>
    ⟨hsub hy, fun h => notMem_closure_domainOuter_of_mem_domainInner D hx (h ▸ hy.1)⟩
  have h := ballFluxMul_sub_boundaryFlux_eq_integral D hR (hU.inter isOpen_compl_singleton) hsubV
    ((show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub x).mono inter_subset_right)
    ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).mono inter_subset_left)
  rw [setIntegral_congr_fun ((isOpen_domainOuter D).inter (isOpen_euclideanBall 0 R)).measurableSet
    (g := fun _ => 0) fun y hy => by
      have hy' := hsubV ⟨subset_closure hy.1, euclideanBall_subset_euclideanClosedBall 0 R hy.2⟩
      simp [cliffordCoordinates_apply, smoothRightDirac_cauchyKernel_sub x hy'.2, hD hy],
    integral_zero, sub_eq_zero] at h
  unfold fundamentalSolution
  rw [ballFluxMul_smul_left, boundaryFlux_smul_left, h]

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

/-- **The exterior Cauchy integral formula**: for `f` of class `C¹` near `closure Ω⁻`, monogenic
in `Ω⁻` and vanishing at infinity, `∫_{∂Ω} E(ζ − x) ν(ζ) f(ζ) dσ(ζ) = −f(x)` for `x ∈ Ω⁻`. -/
theorem boundaryFlux_fundamentalSolution_sub_eq_neg_of_tendsto {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainOuter D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainOuter D))
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f = -cliffordCoordinates f x := by
  have hev : ∀ᶠ R in atTop, ballFluxMul 0 R (fun y => fundamentalSolution (n + 1) (y - x)) f =
      cliffordCoordinates f x +
        boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f := by
    filter_upwards [eventually_closure_domainInner_subset_euclideanBall D x] with R hR
    rw [← ballFluxMul_sub_boundaryFlux_fundamentalSolution_sub D hR.1 ⟨hx, hR.2⟩ hU
      (inter_subset_left.trans hsub) hf (hD.mono inter_subset_left), sub_add_cancel]
  have h0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun R h => h.symm))
    (tendsto_ballFluxMul_fundamentalSolution_atTop 0 x hlim)
  exact eq_neg_of_add_eq_zero_right h0

/-- **Cauchy's theorem on `Ω⁻`**: for `f` of class `C¹` near `closure Ω⁻`, monogenic in `Ω⁻` and
vanishing at infinity, `∫_{∂Ω} E(ζ − x) ν(ζ) f(ζ) dσ(ζ) = 0` for `x ∈ Ω⁺`. -/
theorem boundaryFlux_fundamentalSolution_sub_eq_zero_of_tendsto {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainOuter D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainOuter D))
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f = 0 := by
  have hev : ∀ᶠ R in atTop, ballFluxMul 0 R (fun y => fundamentalSolution (n + 1) (y - x)) f =
      boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f := by
    filter_upwards [eventually_closure_domainInner_subset_euclideanBall D x] with R hR
    exact ballFluxMul_fundamentalSolution_sub_eq_boundaryFlux D hR.1 hx hU
      (inter_subset_left.trans hsub) hf (hD.mono inter_subset_left)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun R h => h.symm))
    (tendsto_ballFluxMul_fundamentalSolution_atTop 0 x hlim)

end Shell

/-! ## The Cauchy integral of a density on the boundary -/

section CauchyIntegral

/-- **The Cauchy integral** `C[f](x) = ∫_{∂Ω} E(ζ − x) ν(ζ) f(ζ) dσ(ζ)` of a density `f` on the
boundary, `E` the fundamental solution. -/
def hypersurfaceCauchy {m : ℕ} (D : SmoothDomain m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm (∫ ζ, euclideanCliffordCoordinateEquiv m
    (fundamentalSolution m (euclideanSpaceEquiv m ζ - x) * cliffordNormal D ζ * f ζ)
    ∂D.surfaceMeasure)

/-- The Cauchy integral in coordinates. -/
theorem cliffordCoordinates_hypersurfaceCauchy {m : ℕ} (D : SmoothDomain m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    cliffordCoordinates (hypersurfaceCauchy D f) x = ∫ ζ, euclideanCliffordCoordinateEquiv m
      (fundamentalSolution m (euclideanSpaceEquiv m ζ - x) * cliffordNormal D ζ * f ζ)
      ∂D.surfaceMeasure := by
  simp [hypersurfaceCauchy, cliffordCoordinates_apply]

/-- The Cauchy integral of the trace of `f` is the flux of `E(· − x) dσ f`. -/
theorem cliffordCoordinates_hypersurfaceCauchy_comp {m : ℕ} (D : SmoothDomain m)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    cliffordCoordinates (hypersurfaceCauchy D fun ζ => f (euclideanSpaceEquiv m ζ)) x =
      boundaryFlux D (fun y => fundamentalSolution m (y - x)) f := by
  rw [cliffordCoordinates_hypersurfaceCauchy]
  rfl

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The Cauchy integral formula on `Ω⁺`**: `C[f|∂Ω] = f` in `Ω⁺` for `f` of class `C¹` near
`closure Ω⁺` and monogenic in `Ω⁺`. -/
theorem hypersurfaceCauchy_of_mem_domainInner {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainInner D)) :
    hypersurfaceCauchy D (fun ζ => f (𝔢 ζ)) x = f x :=
  (𝔈).injective ((cliffordCoordinates_hypersurfaceCauchy_comp D f x).trans
    (boundaryFlux_fundamentalSolution_sub_of_mem_domainInner D hx hU hsub hf hD))

/-- `C[f|∂Ω] = 0` in `Ω⁻` for `f` of class `C¹` near `closure Ω⁺` and monogenic in `Ω⁺`. -/
theorem hypersurfaceCauchy_of_mem_domainOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainInner D)) :
    hypersurfaceCauchy D (fun ζ => f (𝔢 ζ)) x = 0 :=
  (𝔈).injective (((cliffordCoordinates_hypersurfaceCauchy_comp D f x).trans
    (boundaryFlux_fundamentalSolution_sub_of_mem_domainOuter D hx hU hsub hf hD)).trans
      (map_zero _).symm)

/-- **The exterior Cauchy integral formula**: `C[f|∂Ω] = −f` in `Ω⁻` for `f` of class `C¹` near
`closure Ω⁻`, monogenic in `Ω⁻` and vanishing at infinity. -/
theorem hypersurfaceCauchy_of_mem_domainOuter_of_tendsto {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainOuter D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainOuter D))
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    hypersurfaceCauchy D (fun ζ => f (𝔢 ζ)) x = -f x :=
  (𝔈).injective (((cliffordCoordinates_hypersurfaceCauchy_comp D f x).trans
    (boundaryFlux_fundamentalSolution_sub_eq_neg_of_tendsto D hx hU hsub hf hD hlim)).trans
      (map_neg _ _).symm)

/-- `C[f|∂Ω] = 0` in `Ω⁺` for `f` of class `C¹` near `closure Ω⁻`, monogenic in `Ω⁻` and
vanishing at infinity. -/
theorem hypersurfaceCauchy_of_mem_domainInner_of_tendsto {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainOuter D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 (domainOuter D))
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    hypersurfaceCauchy D (fun ζ => f (𝔢 ζ)) x = 0 :=
  (𝔈).injective (((cliffordCoordinates_hypersurfaceCauchy_comp D f x).trans
    (boundaryFlux_fundamentalSolution_sub_eq_zero_of_tendsto D hx hU hsub hf hD hlim)).trans
      (map_zero _).symm)

/-- Constants are monogenic. -/
theorem smoothDirac_const (a : EuclideanCliffordAlgebra (n + 1)) :
    smoothDirac (fun _ : EuclideanPoint (n + 1) => a) = 0 := by
  funext y; simp [smoothDirac, smoothPartial_const]

/-- **`C[1] = 1` in `Ω⁺`.** -/
theorem hypersurfaceCauchy_one_of_mem_domainInner {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) : hypersurfaceCauchy D (fun _ => 1) x = 1 :=
  hypersurfaceCauchy_of_mem_domainInner D hx (f := fun _ => 1) isOpen_univ (subset_univ _)
    (by unfold CliffordContDiffOn; exact contDiffOn_const)
    (fun y _ => by rw [smoothDirac_const])

/-- **`C[1] = 0` in `Ω⁻`.** -/
theorem hypersurfaceCauchy_one_of_mem_domainOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) : hypersurfaceCauchy D (fun _ => 1) x = 0 :=
  hypersurfaceCauchy_of_mem_domainOuter D hx (f := fun _ => 1) isOpen_univ (subset_univ _)
    (by unfold CliffordContDiffOn; exact contDiffOn_const)
    (fun y _ => by rw [smoothDirac_const])

/-- The coordinates of the fundamental solution are continuous off the origin. -/
theorem continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution :
    ContinuousOn (cliffordCoordinates (fundamentalSolution (n + 1))) {0}ᶜ := by
  rw [cliffordCoordinates_fundamentalSolution]
  intro z hz
  have h := (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel (n := n + 1) hz)).continuousAt
  exact (h.const_smul (-((sphereMeasure (n + 1)).real univ)⁻¹)).continuousWithinAt

/-- The kernel `(x, ζ) ↦ E(ζ − x) ν(ζ)` of the Cauchy integral, in coordinates. -/
def hypersurfaceCauchyKernel (x : EuclideanPoint (n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanCliffordCoordinates (n + 1) :=
  𝕄 (𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - x))) (cliffordVectorCoord (n + 1) (𝔢 (D.normal ζ)))

/-- The Cauchy integral through its kernel `hypersurfaceCauchyKernel`. -/
theorem cliffordCoordinates_hypersurfaceCauchy_eq
    (f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (x : EuclideanPoint (n + 1)) :
    cliffordCoordinates (hypersurfaceCauchy D f) x =
      ∫ ζ, 𝕄 (hypersurfaceCauchyKernel D x ζ) (𝔈 (f ζ)) ∂D.surfaceMeasure := by
  rw [cliffordCoordinates_hypersurfaceCauchy]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [hypersurfaceCauchyKernel, cliffordVectorCoord_apply, cliffordMulCoord_apply,
    cliffordNormal]

/-- The kernel is continuous off the boundary. -/
theorem continuousOn_hypersurfaceCauchyKernel :
    ContinuousOn (fun p : EuclideanPoint (n + 1) × EuclideanSpace ℝ (Fin (n + 1)) =>
      hypersurfaceCauchyKernel D p.1 p.2) ((domainBoundary D)ᶜ ×ˢ D.boundary) := by
  have hz : Continuous fun p : EuclideanPoint (n + 1) × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝔢 p.2 - p.1 := by fun_prop
  have hE : ContinuousOn (fun p : EuclideanPoint (n + 1) × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝔈 (fundamentalSolution (n + 1) (𝔢 p.2 - p.1))) ((domainBoundary D)ᶜ ×ˢ D.boundary) :=
    continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution.comp hz.continuousOn
      fun p hp h => hp.1 (by
        rw [show p.1 = 𝔢 p.2 from (sub_eq_zero.1 h).symm]
        exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hp.2)
  exact ((𝕄).continuous.comp_continuousOn hE).clm_apply
    (((cliffordVectorCoord (n + 1)).continuous.comp (𝔢).continuous).comp_continuousOn
      (D.continuousOn_normal.comp continuous_snd.continuousOn
        fun p hp => D.gradient_ne_zero _ hp.2))

/-- **The Cauchy integral is monogenic off the boundary**, `n + 1 ≥ 2`: for `f` integrable for
the surface measure, `C[f]` is monogenic on `ℝ^{n+1} ∖ ∂Ω` — continuous by dominated convergence,
with vanishing fluxes through small spheres by Fubini and Cauchy's theorem for `E(ζ − ·)`, so
monogenic by Morera's theorem (`smoothMonogenicOnNhd_of_ballFluxMul_eq_zero`). -/
theorem smoothMonogenicOnNhd_hypersurfaceCauchy (hn : 2 ≤ n + 1)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Integrable (fun ζ => 𝔈 (f ζ)) D.surfaceMeasure) :
    SmoothMonogenicOnNhd (hypersurfaceCauchy D f) (domainBoundary D)ᶜ := by
  have hU : IsOpen (domainBoundary D)ᶜ := (isClosed_domainBoundary D).isOpen_compl
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hE : ∀ x y, fundamentalSolution (n + 1) (y - x) = σ⁻¹ • cauchyKernel (n + 1) (x - y) :=
    fun x y => by
      rw [fundamentalSolution, ← neg_sub x y, cauchyKernel_neg, smul_neg, neg_smul, neg_neg, hσdef]
  have hk := continuousOn_hypersurfaceCauchyKernel D
  have hcont : ContinuousOn (cliffordCoordinates (hypersurfaceCauchy D f)) (domainBoundary D)ᶜ :=
    (continuousOn_integral_bilinear_surfaceMeasure D 𝕄
      (k := hypersurfaceCauchyKernel D) hU hk hf).congr fun x _ =>
        cliffordCoordinates_hypersurfaceCauchy_eq D f x
  refine smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hU hcont fun c ρ hρ hsub => ?_
  have hpU : ∀ u : unitSphere (n + 1), c + ρ • 𝔢 u ∈ (domainBoundary D)ᶜ := fun u =>
    hsub (show euclideanNorm _ ≤ ρ by rw [euclideanNorm_sphere_point hρ.le u])
  have hp : Continuous fun u : unitSphere (n + 1) => c + ρ • 𝔢 u := by fun_prop
  -- the kernel along the small sphere
  obtain ⟨g, hgdef⟩ : ∃ g : unitSphere (n + 1) × EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanPoint (n + 1) × EuclideanSpace ℝ (Fin (n + 1)),
      g = fun q => (c + ρ • 𝔢 q.1, q.2) := ⟨_, rfl⟩
  have hmap : Continuous g := hgdef ▸ (hp.comp continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo g (univ ×ˢ D.boundary) ((domainBoundary D)ᶜ ×ˢ D.boundary) :=
    fun q hq => by rw [hgdef]; exact ⟨hpU q.1, hq.2⟩
  obtain ⟨kk, hkkdef⟩ : ∃ kk : unitSphere (n + 1) × EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordCoordinates (n + 1),
      kk = (fun p : EuclideanPoint (n + 1) × EuclideanSpace ℝ (Fin (n + 1)) =>
        hypersurfaceCauchyKernel D p.1 p.2) ∘ g := ⟨_, rfl⟩
  have hkkapp : ∀ q, kk q = hypersurfaceCauchyKernel D (c + ρ • 𝔢 q.1) q.2 := fun q => by
    rw [hkkdef, hgdef]; rfl
  have hkkc : ContinuousOn kk (univ ×ˢ D.boundary) := hkkdef ▸ hk.comp hmap.continuousOn hmaps
  have hcpt : IsCompact ((univ : Set (unitSphere (n + 1))) ×ˢ D.boundary) :=
    isCompact_univ.prod D.isCompact_boundary
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hkkc
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  obtain ⟨Cv, hCv⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨J, hJdef⟩ : ∃ J : unitSphere (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordCoordinates (n + 1), J = fun (u : unitSphere (n + 1)) ζ =>
        ρ ^ n • 𝕄 (cliffordVectorCoord (n + 1) (𝔢 (u : EuclideanSpace ℝ (Fin (n + 1)))))
          (𝕄 (kk (u, ζ)) (𝔈 (f ζ))) := ⟨_, rfl⟩
  -- integrability on the product
  have hae : ∀ᵐ q ∂(sphereMeasure (n + 1)).prod D.surfaceMeasure, q ∈ univ ×ˢ D.boundary := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae D.ae_mem_boundary] with q hq
    exact ⟨trivial, hq⟩
  have hkkm : AEStronglyMeasurable kk ((sphereMeasure (n + 1)).prod D.surfaceMeasure) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hkkc.aestronglyMeasurable (MeasurableSet.univ.prod D.isClosed_boundary.measurableSet)
  have hJm : AEStronglyMeasurable (Function.uncurry J)
      ((sphereMeasure (n + 1)).prod D.surfaceMeasure) := by
    have h1 : AEStronglyMeasurable
        (fun q : unitSphere (n + 1) × EuclideanSpace ℝ (Fin (n + 1)) => 𝔈 (f q.2))
        ((sphereMeasure (n + 1)).prod D.surfaceMeasure) :=
      hf.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 := (𝕄).aestronglyMeasurable_comp₂ hkkm h1
    have h3 : AEStronglyMeasurable
        (fun q : unitSphere (n + 1) × EuclideanSpace ℝ (Fin (n + 1)) =>
          cliffordVectorCoord (n + 1) (𝔢 (q.1 : EuclideanSpace ℝ (Fin (n + 1)))))
        ((sphereMeasure (n + 1)).prod D.surfaceMeasure) :=
      (hv.comp continuous_fst).aestronglyMeasurable
    have h4 := ((𝕄).aestronglyMeasurable_comp₂ h3 h2).const_smul (ρ ^ n)
    have hJu : Function.uncurry J = fun q =>
        ρ ^ n • 𝕄 (cliffordVectorCoord (n + 1) (𝔢 (q.1 : EuclideanSpace ℝ (Fin (n + 1)))))
          (𝕄 (kk q) (𝔈 (f q.2))) := by
      funext ⟨u, ζ⟩; simp only [hJdef, Function.uncurry_apply_pair]
    rw [hJu]
    exact h4
  have hJi : Integrable (Function.uncurry J) ((sphereMeasure (n + 1)).prod D.surfaceMeasure) := by
    refine Integrable.mono' ((hf.norm.const_mul (‖ρ ^ n‖ * (‖𝕄‖ * Cv * (‖𝕄‖ * M)))).comp_snd
      (sphereMeasure (n + 1))) hJm ?_
    filter_upwards [hae] with q hq
    simp only [hJdef, Function.uncurry, norm_smul]
    have h1 := hCv q.1 trivial
    have h2 := hM q hq
    have h3 : ‖𝕄 (cliffordVectorCoord (n + 1) (𝔢 q.1)) (𝕄 (kk (q.1, q.2)) (𝔈 (f q.2)))‖ ≤
        ‖𝕄‖ * Cv * (‖𝕄‖ * M * ‖𝔈 (f q.2)‖) := by
      refine ((𝕄).le_opNorm₂ _ _).trans ?_
      have h4 : ‖𝕄 (kk (q.1, q.2)) (𝔈 (f q.2))‖ ≤ ‖𝕄‖ * M * ‖𝔈 (f q.2)‖ :=
        ((𝕄).le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h4 (norm_nonneg _)
        (mul_nonneg (by positivity) ((norm_nonneg _).trans h1))
    calc ‖ρ ^ n‖ * ‖𝕄 (cliffordVectorCoord (n + 1) (𝔢 q.1)) (𝕄 (kk (q.1, q.2)) (𝔈 (f q.2)))‖
        ≤ ‖ρ ^ n‖ * (‖𝕄‖ * Cv * (‖𝕄‖ * M * ‖𝔈 (f q.2)‖)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖ρ ^ n‖ * (‖𝕄‖ * Cv * (‖𝕄‖ * M)) * ‖𝔈 (f q.2)‖ := by ring
  -- the flux of `C[f]` through the small sphere, by Fubini
  have hflux1 : ballFluxMul c ρ (fun _ => 1) (hypersurfaceCauchy D f) =
      ∫ u, ∫ ζ, J u ζ ∂D.surfaceMeasure ∂sphereMeasure (n + 1) := by
    unfold ballFluxMul
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hint : Integrable (fun ζ => 𝕄 (kk (u, ζ)) (𝔈 (f ζ))) D.surfaceMeasure :=
      integrable_bilinear_surfaceMeasure D 𝕄 (hkkc.comp (continuousOn_const.prodMk continuousOn_id)
        fun ζ hζ => ⟨trivial, hζ⟩) hf
    simp only [hJdef]
    rw [integral_smul, ContinuousLinearMap.integral_comp_comm _ hint]
    have hΦ := cliffordCoordinates_hypersurfaceCauchy_eq D f (c + ρ • 𝔢 u)
    simp only [hkkapp] at hint ⊢
    rw [← hΦ]
    simp [cliffordCoordinates_apply, cliffordVectorCoord_apply, cliffordMulCoord_apply]
  rw [hflux1, integral_integral_swap hJi]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  -- for fixed `ζ` on the boundary, the flux of `x ↦ E(ζ − x) ν(ζ) f(ζ)` vanishes
  obtain ⟨y, hy⟩ : ∃ y, y = 𝔢 ζ := ⟨_, rfl⟩
  have hsubV : euclideanClosedBall c ρ ⊆ {y}ᶜ := fun x hx h => by
    have := hsub hx
    rw [show x = y from h, hy] at this
    exact this ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
  have hzero := ballFluxMul_eq_zero hρ isOpen_compl_singleton hsubV
    (g := fun _ => 1) (f := fun x => cauchyKernel (n + 1) (x - y) *
      (σ⁻¹ • (cliffordNormal D ζ * f ζ)))
    (by unfold CliffordContDiffOn; exact contDiffOn_const)
    (cliffordContDiffOn_cauchyKernel_sub_mul y _)
    (fun _ _ => by simp [smoothRightDirac, smoothPartial_const])
    (smoothDirac_cauchyKernel_sub_mul y _)
  show ∫ u, J u ζ ∂sphereMeasure (n + 1) = 0
  rw [← hzero, ballFluxMul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hJdef, hkkapp, hypersurfaceCauchyKernel, cliffordCoordinates_apply,
    cliffordVectorCoord_apply, cliffordMulCoord_apply, hE, cliffordNormal, hy]
  congr 2
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, one_mul]

/-- **The Cauchy integral vanishes at infinity**, `n + 1 ≥ 2`: for `f` integrable for the surface
measure, `C[f](x) → 0` as `x → ∞`. -/
theorem tendsto_hypersurfaceCauchy_cocompact (hn : 2 ≤ n + 1)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Integrable (fun ζ => 𝔈 (f ζ)) D.surfaceMeasure) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D f)) (cocompact _) (𝓝 0) := by
  have hv : ContinuousOn (fun ζ => cliffordVectorCoord (n + 1) (𝔢 (D.normal ζ))) D.boundary :=
    ((cliffordVectorCoord (n + 1)).continuous.comp (𝔢).continuous).comp_continuousOn
      (D.continuousOn_normal.mono fun ζ hζ => D.gradient_ne_zero _ hζ)
  obtain ⟨Cv₀, hCv₀⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hv
  set Cv := max Cv₀ 0
  have hCv : ∀ ζ ∈ D.boundary, ‖cliffordVectorCoord (n + 1) (𝔢 (D.normal ζ))‖ ≤ Cv :=
    fun ζ hζ => le_max_of_le_left (hCv₀ ζ hζ)
  set A := ∫ ζ, ‖𝔈 (f ζ)‖ ∂D.surfaceMeasure
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  set K₀ := ‖𝕄‖ * ‖𝕄‖ * Cv * A
  have hK₀ : 0 ≤ K₀ := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε / (K₀ + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨Kε, hKc, hKs⟩ := mem_cocompact.1
    ((tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn).eventually
      (ball_mem_nhds (0 : EuclideanCliffordCoordinates (n + 1)) hε'))
  set L := (fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => q.1 - q.2) ''
    ((𝔢 '' D.boundary) ×ˢ Kε)
  have hL : IsCompact L :=
    ((D.isCompact_boundary.image (𝔢).continuous).prod hKc).image
      (continuous_fst.sub continuous_snd)
  filter_upwards [hL.compl_mem_cocompact] with x hx
  rw [dist_zero_right, cliffordCoordinates_hypersurfaceCauchy_eq]
  have hbd : ∀ᵐ ζ ∂D.surfaceMeasure, ‖𝕄 (hypersurfaceCauchyKernel D x ζ) (𝔈 (f ζ))‖ ≤
      ‖𝕄‖ * (‖𝕄‖ * ε' * Cv) * ‖𝔈 (f ζ)‖ := by
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hz : 𝔢 ζ - x ∉ Kε := fun h => hx ⟨(𝔢 ζ, 𝔢 ζ - x), ⟨⟨ζ, hζ, rfl⟩, h⟩, by simp⟩
    have hE : ‖𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - x))‖ ≤ ε' := by
      have := hKs hz
      simp only [dist_zero_right] at this
      exact this.le
    have hk : ‖hypersurfaceCauchyKernel D x ζ‖ ≤ ‖𝕄‖ * ε' * Cv :=
      ((𝕄).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity))
        (hCv ζ hζ) (by positivity) (by positivity))
    exact ((𝕄).le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity))
  refine (norm_integral_le_of_norm_le (hf.norm.const_mul _) hbd).trans_lt ?_
  rw [integral_const_mul]
  have : ‖𝕄‖ * (‖𝕄‖ * ε' * Cv) * A = K₀ * ε' := by simp only [K₀]; ring
  rw [this]
  calc K₀ * ε' < (K₀ + 1) * ε' := by nlinarith
    _ = ε := by simp only [ε']; field_simp

end CauchyIntegral

end CliffordAnalysis

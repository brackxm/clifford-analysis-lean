/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SmoothDomain.SurfaceBounds

/-!
# Images of smooth domains under diffeomorphisms, and parallel domains

For a `SmoothDomain m` (`ClassicalAnalysis/SmoothDomain/DefiningFunction.lean`) with surface
measure `σ` (`ClassicalAnalysis/SmoothDomain/SurfaceMeasure.lean`):

* **Images under diffeomorphisms** (`EuclideanDiffeo`, `SmoothDomain.map`): for a smooth
  homeomorphism `Φ` of `ℝᵐ` with invertible derivative, `ρ ∘ Φ⁻¹` is again a defining function
  (the inverse is smooth by the inverse function theorem, `Homeomorph.contDiff_symm`), with
  `⟪∇ρ(z), v⟫ = ⟪∇(ρ ∘ Φ⁻¹)(Φ z), DΦ(z) v⟫` (`inner_gradient_map`).
* **Transport of the surface measure** (`integral_map_surfaceMeasure`): for `g` continuous on an
  open neighbourhood of `Φ(∂Ω)`, `∫ g dσ_Φ = ∫ J(ζ) g(Φ ζ) dσ(ζ)` with the continuous Jacobian
  `J = ‖∇(ρ ∘ Φ⁻¹) ∘ Φ‖ |det DΦ| / ‖∇ρ‖` (`mapJacobian`): both sides are limits of slab functionals,
  and at each slab width the two slab integrals agree by the change of variables formula
  (`slab_map`, from `integral_image_eq_integral_abs_det_fderiv_smul`).
* **Parallel maps** `Φ_s = id − s N` (`parallelMap`), `N` the collar extension `ψ ν` of the normal
  (`collarField`, `N = ν` on `∂Ω`, `parallelMap_of_mem_boundary`): a diffeomorphism for
  `|s| Lip(N) < 1` (`parallelDiffeo`, a perturbation of the identity), so the parallel domains
  `Ω_s = Φ_s(Ω⁺)` are smooth domains (`parallelDomain`); `∇ρ_s(Φ_s ζ) → ∇ρ(ζ)` and the Jacobian
  `J_s(ζ) → 1` as `s → 0` (`tendsto_gradient_parallelDomain`, `tendsto_parallelJacobian`), the
  Jacobians are bounded uniformly (`exists_abs_parallelJacobian_le`), and for small `s > 0`
  `closure Ω_s ⊆ Ω⁺`, `closure Ω⁻_{−s} ⊆ Ω⁻` (`exists_parallelRadius`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology InnerProductSpace MeasureTheory
open scoped ContDiff NNReal

namespace ClassicalAnalysis

/-- **A diffeomorphism of `ℝᵐ`**: a smooth homeomorphism whose derivative is a continuous linear
equivalence at every point. -/
structure EuclideanDiffeo (m : ℕ) where
  /-- The underlying homeomorphism. -/
  toHomeomorph : EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin m)
  /-- The derivative at each point. -/
  deriv : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ toHomeomorph
  /-- `deriv x` is the derivative at `x`. -/
  hasFDerivAt : ∀ x, HasFDerivAt toHomeomorph
    (deriv x : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) x

namespace EuclideanDiffeo

variable {m : ℕ} (Ψ : EuclideanDiffeo m)

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The inverse of a diffeomorphism is smooth. -/
theorem contDiff_symm : ContDiff ℝ ∞ Ψ.toHomeomorph.symm :=
  Ψ.toHomeomorph.contDiff_symm Ψ.hasFDerivAt Ψ.contDiff

/-- The derivative is `fderiv`. -/
theorem fderiv_eq (x : E) : fderiv ℝ Ψ.toHomeomorph x = Ψ.deriv x := (Ψ.hasFDerivAt x).fderiv

/-- The derivative is continuous. -/
theorem continuous_deriv : Continuous fun x => (Ψ.deriv x : E →L[ℝ] E) := by
  have h := Ψ.contDiff.continuous_fderiv (by simp)
  have he : (fun x => (Ψ.deriv x : E →L[ℝ] E)) = fderiv ℝ Ψ.toHomeomorph :=
    funext fun x => (Ψ.fderiv_eq x).symm
  rw [he]
  exact h

end EuclideanDiffeo

namespace SmoothDomain

variable {m : ℕ} (D : SmoothDomain m)

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## Images under diffeomorphisms -/

/-- `⟪∇f(x), v⟫ = Df(x) v`. -/
theorem inner_gradient_eq_fderiv (f : E → ℝ) (x v : E) :
    ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- The chain rule for `ρ = (ρ ∘ Φ⁻¹) ∘ Φ` in gradient form:
`⟪∇ρ(z), v⟫ = ⟪∇(ρ ∘ Φ⁻¹)(Φ z), DΦ(z) v⟫`. -/
theorem inner_gradient_comp_symm (Ψ : EuclideanDiffeo m) (z v : E) :
    ⟪gradient D.ρ z, v⟫_ℝ = ⟪gradient (fun y => D.ρ (Ψ.toHomeomorph.symm y))
      (Ψ.toHomeomorph z), Ψ.deriv z v⟫_ℝ := by
  have hd : DifferentiableAt ℝ (fun y => D.ρ (Ψ.toHomeomorph.symm y)) (Ψ.toHomeomorph z) :=
    ((D.contDiff.comp Ψ.contDiff_symm).differentiable (by simp)) _
  have hc := hd.hasFDerivAt.comp z (Ψ.hasFDerivAt z)
  have heq : ((fun y => D.ρ (Ψ.toHomeomorph.symm y)) ∘ Ψ.toHomeomorph) = D.ρ :=
    funext fun x => by simp
  rw [heq] at hc
  rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, hc.fderiv,
    ContinuousLinearMap.comp_apply]
  rfl

/-- **The image of a smooth domain under a diffeomorphism** `Φ`: the defining function
`ρ ∘ Φ⁻¹`, so that `Φ(Ω^±) = (Φ Ω)^±` and `Φ(∂Ω) = ∂(Φ Ω)`. -/
def map (Ψ : EuclideanDiffeo m) : SmoothDomain m where
  ρ y := D.ρ (Ψ.toHomeomorph.symm y)
  contDiff := D.contDiff.comp Ψ.contDiff_symm
  isCompact_le_one := by
    have h : {y | D.ρ (Ψ.toHomeomorph.symm y) ≤ 1} = Ψ.toHomeomorph '' {x | D.ρ x ≤ 1} := by
      rw [Homeomorph.image_eq_preimage_symm]
      rfl
    rw [h]
    exact D.isCompact_le_one.image Ψ.toHomeomorph.continuous
  gradient_ne_zero y hy hg := by
    have hz : D.ρ (Ψ.toHomeomorph.symm y) = 0 := hy
    apply D.gradient_ne_zero _ hz
    refine ext_inner_right ℝ fun v => ?_
    rw [D.inner_gradient_comp_symm Ψ, Homeomorph.apply_symm_apply, hg, inner_zero_left,
      inner_zero_left]
  exists_neg := by
    obtain ⟨x, hx⟩ := D.exists_neg
    exact ⟨Ψ.toHomeomorph x, by simpa using hx⟩

variable (Ψ : EuclideanDiffeo m)

/-- The defining function of the image; true by `rfl`. -/
theorem map_ρ (y : E) : (D.map Ψ).ρ y = D.ρ (Ψ.toHomeomorph.symm y) := rfl

/-- `ρ_Φ(Φ z) = ρ(z)`. -/
theorem map_ρ_apply (z : E) : (D.map Ψ).ρ (Ψ.toHomeomorph z) = D.ρ z := by
  simp [map_ρ]

/-- The boundary of the image is the image of the boundary. -/
theorem map_boundary : (D.map Ψ).boundary = Ψ.toHomeomorph '' D.boundary := by
  rw [Homeomorph.image_eq_preimage_symm]
  rfl

/-- The chain rule through the image: `⟪∇ρ(z), v⟫ = ⟪∇ρ_Φ(Φ z), DΦ(z) v⟫`. -/
theorem inner_gradient_map (z v : E) :
    ⟪gradient D.ρ z, v⟫_ℝ = ⟪gradient (D.map Ψ).ρ (Ψ.toHomeomorph z), Ψ.deriv z v⟫_ℝ :=
  D.inner_gradient_comp_symm Ψ z v

/-- **The Jacobian of the surface measure under a diffeomorphism**:
`J(ζ) = ‖∇ρ_Φ(Φ ζ)‖ |det DΦ(ζ)| / ‖∇ρ(ζ)‖`. -/
def mapJacobian (ζ : E) : ℝ :=
  ‖gradient (D.map Ψ).ρ (Ψ.toHomeomorph ζ)‖ * |(Ψ.deriv ζ : E →L[ℝ] E).det| /
    ‖gradient D.ρ ζ‖

/-- The Jacobian is continuous where `∇ρ ≠ 0`. -/
theorem continuousOn_mapJacobian :
    ContinuousOn (D.mapJacobian Ψ) {x | gradient D.ρ x ≠ 0} := by
  have h1 : Continuous fun ζ => ‖gradient (D.map Ψ).ρ (Ψ.toHomeomorph ζ)‖ :=
    ((D.map Ψ).continuous_gradient.comp Ψ.toHomeomorph.continuous).norm
  have h2 : Continuous fun ζ => |(Ψ.deriv ζ : E →L[ℝ] E).det| :=
    (ContinuousLinearMap.continuous_det.comp Ψ.continuous_deriv).abs
  exact ((h1.mul h2).continuousOn).div D.continuous_gradient.norm.continuousOn
    fun x hx => norm_ne_zero_iff.2 hx

/-- **The slab functionals of the image**: at small slab widths,
`slab_Φ q ε g = slab q ε (J · g ∘ Φ)`, by the change of variables `y = Φ z`. -/
theorem slab_map {q : ℝ → ℝ} {a b : ℝ} (hq : IsSlabProfile q a b) {ε : ℝ} (hε : 0 < ε)
    (hεδ : (|a| + |b|) * ε ≤ D.collarRadius) (g : E → ℝ) :
    (D.map Ψ).slab q ε g = D.slab q ε (fun z => D.mapJacobian Ψ z * g (Ψ.toHomeomorph z)) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E)
    MeasurableSet.univ (fun x _ => (Ψ.hasFDerivAt x).hasFDerivWithinAt)
    Ψ.toHomeomorph.injective.injOn (fun y => g y * (D.map Ψ).slabWeight q ε y)
  rw [image_univ, Ψ.toHomeomorph.range_coe, Measure.restrict_univ] at h
  rw [slab, slab, h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [slabWeight, map_ρ_apply, smul_eq_mul, mapJacobian]
  by_cases hz : gradient D.ρ z = 0
  · have hρ : ¬ |D.ρ z| ≤ D.collarRadius := fun h => D.gradient_ne_zero_of_collar h hz
    have hq0 : deriv q (D.ρ z / ε) = 0 := by
      refine hq.deriv_eq_zero _ fun hm => hρ ?_
      have h1 : |D.ρ z / ε| ≤ |a| + |b| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le a, abs_nonneg b, hm.1]
        · linarith [le_abs_self b, abs_nonneg a, hm.2]
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε] at h1
      linarith
    simp [hz, hq0]
  · have hn : ‖gradient D.ρ z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    field_simp

/-- The transported integrand is continuous on an open neighbourhood of `∂Ω`. -/
theorem exists_isOpen_continuousOn_mapJacobian_mul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Set E} (hU : IsOpen U) (hbU : (D.map Ψ).boundary ⊆ U) {g : E → V}
    (hg : ContinuousOn g U) : ∃ U' : Set E, IsOpen U' ∧ D.boundary ⊆ U' ∧
      ContinuousOn (fun z => D.mapJacobian Ψ z • g (Ψ.toHomeomorph z)) U' := by
  refine ⟨Ψ.toHomeomorph ⁻¹' U ∩ {x | gradient D.ρ x ≠ 0},
    (hU.preimage Ψ.toHomeomorph.continuous).inter D.isOpen_gradient_ne_zero,
    fun ζ hζ => ⟨hbU ?_, D.gradient_ne_zero ζ hζ⟩, ?_⟩
  · rw [map_boundary]
    exact mem_image_of_mem _ hζ
  · exact ((D.continuousOn_mapJacobian Ψ).mono inter_subset_right).smul
      (hg.comp Ψ.toHomeomorph.continuous.continuousOn fun z hz => hz.1)

/-- **Transport of the surface measure, real version**: for `g` continuous on an open
neighbourhood of `Φ(∂Ω)`, `∫ g dσ_Φ = ∫ J(ζ) g(Φ ζ) dσ(ζ)`. -/
theorem integral_map_surfaceMeasure_real {U : Set E} (hU : IsOpen U)
    (hbU : (D.map Ψ).boundary ⊆ U) {g : E → ℝ} (hg : ContinuousOn g U) :
    ∫ y, g y ∂(D.map Ψ).surfaceMeasure =
      ∫ ζ, D.mapJacobian Ψ ζ * g (Ψ.toHomeomorph ζ) ∂D.surfaceMeasure := by
  have h1 := (D.map Ψ).tendsto_slab_integral_of_continuousOn_isOpen isSlabProfile_neg_chi hU hbU hg
  obtain ⟨U', hU', hbU', hG⟩ := D.exists_isOpen_continuousOn_mapJacobian_mul Ψ hU hbU hg
  have h2 := D.tendsto_slab_integral_of_continuousOn_isOpen isSlabProfile_neg_chi hU' hbU' hG
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (D.map Ψ).slab (fun s => -chi s) ε g =
      D.slab (fun s => -chi s) ε (fun z => D.mapJacobian Ψ z • g (Ψ.toHomeomorph z)) := by
    filter_upwards [Ioc_mem_nhdsGT D.collarRadius_pos] with ε hε
    exact D.slab_map Ψ isSlabProfile_neg_chi hε.1 (by norm_num; exact hε.2) g
  have := tendsto_nhds_unique (h1.congr' heq) h2
  simpa [chi_of_nonneg le_rfl, chi_of_le le_rfl] using this

/-- **Transport of the surface measure**: for `g` continuous on an open neighbourhood of
`Φ(∂Ω)` with values in a Banach space, `∫ g dσ_Φ = ∫ J(ζ) • g(Φ ζ) dσ(ζ)`. -/
theorem integral_map_surfaceMeasure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {U : Set E} (hU : IsOpen U) (hbU : (D.map Ψ).boundary ⊆ U) {g : E → V}
    (hg : ContinuousOn g U) :
    ∫ y, g y ∂(D.map Ψ).surfaceMeasure =
      ∫ ζ, D.mapJacobian Ψ ζ • g (Ψ.toHomeomorph ζ) ∂D.surfaceMeasure := by
  obtain ⟨U', -, hbU', hG⟩ := D.exists_isOpen_continuousOn_mapJacobian_mul Ψ hU hbU hg
  have hi1 : Integrable g (D.map Ψ).surfaceMeasure := (D.map Ψ).integrable_of_continuousOn
    (hg.mono hbU)
  have hi2 : Integrable (fun ζ => D.mapJacobian Ψ ζ • g (Ψ.toHomeomorph ζ)) D.surfaceMeasure :=
    D.integrable_of_continuousOn (hG.mono hbU')
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ℓ
  rw [← ℓ.integral_comp_comm hi1, ← ℓ.integral_comp_comm hi2]
  simp only [map_smul, smul_eq_mul]
  exact D.integral_map_surfaceMeasure_real Ψ hU hbU (ℓ.continuous.comp_continuousOn hg)

/-! ## Parallel maps and parallel domains -/

/-- The collar field is Lipschitz (smooth with compact support). -/
theorem exists_lipschitzWith_collarField : ∃ K, LipschitzWith K D.collarField :=
  ContDiff.lipschitzWith_of_hasCompactSupport D.hasCompactSupport_collarField
    D.contDiff_collarField (by simp)

/-- A Lipschitz constant of the collar field `N = ψ ν`. -/
def collarLip : ℝ≥0 := D.exists_lipschitzWith_collarField.choose

/-- The collar field is `collarLip`-Lipschitz. -/
theorem lipschitzWith_collarField : LipschitzWith D.collarLip D.collarField :=
  D.exists_lipschitzWith_collarField.choose_spec

/-- `‖DN‖ ≤ Lip(N)`. -/
theorem norm_fderiv_collarField_le (x : E) : ‖fderiv ℝ D.collarField x‖ ≤ D.collarLip :=
  norm_fderiv_le_of_lipschitz ℝ D.lipschitzWith_collarField

/-- **The parallel map** `Φ_s(x) = x − s N(x)`, `N` the collar extension of the normal. -/
def parallelMap (s : ℝ) (x : E) : E := x - s • D.collarField x

/-- `‖Φ_s(x) − x‖ ≤ |s|`. -/
theorem norm_parallelMap_sub_le (s : ℝ) (x : E) : ‖D.parallelMap s x - x‖ ≤ |s| := by
  rw [parallelMap, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg s) (D.norm_collarField_le x)

/-- On the boundary the parallel map is `ζ ↦ ζ − s ν(ζ)`. -/
theorem parallelMap_of_mem_boundary {ζ : E} (hζ : ζ ∈ D.boundary) (s : ℝ) :
    D.parallelMap s ζ = ζ - s • D.normal ζ := by
  have h0 : D.ρ ζ = 0 := hζ
  have h1 : |D.ρ ζ| ≤ D.collarRadius / 2 := by
    rw [h0, abs_zero]; exact (half_pos D.collarRadius_pos).le
  rw [parallelMap, collarField, D.collarCutoff_eq_one h1, one_smul]

/-- The parallel map is smooth. -/
theorem contDiff_parallelMap (s : ℝ) : ContDiff ℝ ∞ (D.parallelMap s) :=
  contDiff_id.sub (D.contDiff_collarField.const_smul s)

/-- The derivative of the parallel map: `DΦ_s(x) = 1 − s DN(x)`. -/
theorem hasFDerivAt_parallelMap (s : ℝ) (x : E) :
    HasFDerivAt (D.parallelMap s)
      (ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField x) x :=
  (hasFDerivAt_id x).sub
    (((D.contDiff_collarField.differentiable (by simp)) x).hasFDerivAt.const_smul s)

/-- `DΦ_s(x)` is the identity minus an operator of norm `≤ |s| Lip(N)`. -/
theorem norm_smul_fderiv_collarField_le (s : ℝ) (x : E) :
    ‖s • fderiv ℝ D.collarField x‖ ≤ |s| * D.collarLip := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (D.norm_fderiv_collarField_le x) (abs_nonneg s)

/-- `1 − s DN(x)` is injective for `|s| Lip(N) < 1`. -/
theorem injective_parallelDeriv {s : ℝ} (hs : |s| * D.collarLip < 1) (x : E) :
    Function.Injective (ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField x) := by
  intro v₁ v₂ hv₁₂
  rw [← sub_eq_zero]
  set v := v₁ - v₂
  have hv' : v = (s • fderiv ℝ D.collarField x) v := by
    have h0 : (ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField x) v = 0 := by
      rw [map_sub, hv₁₂, sub_self]
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at h0
    exact h0
  have h1 : ‖v‖ ≤ |s| * D.collarLip * ‖v‖ := by
    calc ‖v‖ = ‖(s • fderiv ℝ D.collarField x) v‖ := by rw [← hv']
      _ ≤ ‖s • fderiv ℝ D.collarField x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ |s| * D.collarLip * ‖v‖ := by
        gcongr; exact D.norm_smul_fderiv_collarField_le s x
  have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.1 this

/-- The derivative of the parallel map as a linear equivalence (`|s| Lip(N) < 1`). -/
def parallelDeriv {s : ℝ} (hs : |s| * D.collarLip < 1) (x : E) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo _ (D.injective_parallelDeriv hs x)).toContinuousLinearEquiv

/-- The derivative equivalence is `1 − s DN(x)`. -/
theorem coe_parallelDeriv {s : ℝ} (hs : |s| * D.collarLip < 1) (x : E) :
    (D.parallelDeriv hs x : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField x := by
  ext v
  rfl

/-- `DΦ_s(x) v = v − s DN(x) v`; true by `rfl`. -/
theorem parallelDeriv_apply {s : ℝ} (hs : |s| * D.collarLip < 1) (x v : E) :
    D.parallelDeriv hs x v = v - (s • fderiv ℝ D.collarField x) v := rfl

/-- The parallel map approximates the identity with constant `|s| Lip(N)`. -/
theorem approximatesLinearOn_parallelMap (s : ℝ) :
    ApproximatesLinearOn (D.parallelMap s)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (‖s‖₊ * D.collarLip) := by
  rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
  have h : (D.parallelMap s - ⇑((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)) =
      fun x => (-s) • D.collarField x := funext fun x => by
    simp [parallelMap, sub_eq_add_neg, add_comm]
  rw [h]
  have := (lipschitzWith_smul (-s)).comp D.lipschitzWith_collarField
  rw [nnnorm_neg] at this
  exact this.lipschitzOnWith

/-- The constant `|s| Lip(N) < 1` is admissible for the inverse function theorem. -/
theorem parallel_admissible {s : ℝ} (hs : |s| * D.collarLip < 1) :
    Subsingleton E ∨ ‖s‖₊ * D.collarLip <
      ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact Or.inl h
  · right
    have h1 : ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) :
        E →L[ℝ] E)‖₊ = 1 := by
      rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
        ContinuousLinearMap.nnnorm_id]
    rw [h1, inv_one, ← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]
    exact_mod_cast hs

/-- **The parallel map as a diffeomorphism** for `|s| Lip(N) < 1`. -/
def parallelDiffeo {s : ℝ} (hs : |s| * D.collarLip < 1) : EuclideanDiffeo m where
  toHomeomorph := (D.approximatesLinearOn_parallelMap s).toHomeomorph _
    (D.parallel_admissible hs)
  deriv := D.parallelDeriv hs
  contDiff := D.contDiff_parallelMap s
  hasFDerivAt x := by
    rw [D.coe_parallelDeriv hs]
    exact D.hasFDerivAt_parallelMap s x

/-- The parallel diffeomorphism is the parallel map; true by `rfl`. -/
theorem parallelDiffeo_apply {s : ℝ} (hs : |s| * D.collarLip < 1) (x : E) :
    (D.parallelDiffeo hs).toHomeomorph x = D.parallelMap s x := rfl

/-- The derivative of the parallel diffeomorphism; true by `rfl`. -/
theorem parallelDiffeo_deriv {s : ℝ} (hs : |s| * D.collarLip < 1) :
    (D.parallelDiffeo hs).deriv = D.parallelDeriv hs := rfl

/-- `‖Φ_s⁻¹(y) − y‖ ≤ |s|`. -/
theorem norm_parallelDiffeo_symm_sub_le {s : ℝ} (hs : |s| * D.collarLip < 1) (y : E) :
    ‖(D.parallelDiffeo hs).toHomeomorph.symm y - y‖ ≤ |s| := by
  set z := (D.parallelDiffeo hs).toHomeomorph.symm y
  have hz : D.parallelMap s z = y := by
    rw [← D.parallelDiffeo_apply hs]; exact Homeomorph.apply_symm_apply _ y
  rw [← hz, norm_sub_rev]
  exact D.norm_parallelMap_sub_le s z

open Classical in
/-- **The parallel domain** `Ω_s = Φ_s(Ω⁺)`, defined by `ρ ∘ Φ_s⁻¹` (for `|s| Lip(N) < 1`;
`Ω` itself otherwise). -/
def parallelDomain (s : ℝ) : SmoothDomain m :=
  if hs : |s| * D.collarLip < 1 then D.map (D.parallelDiffeo hs) else D

/-- The parallel domain is the image under the parallel diffeomorphism. -/
theorem parallelDomain_eq {s : ℝ} (hs : |s| * D.collarLip < 1) :
    D.parallelDomain s = D.map (D.parallelDiffeo hs) := by
  simp only [parallelDomain, hs, ↓reduceDIte]

/-- `ρ_s(Φ_s z) = ρ(z)`. -/
theorem parallelDomain_ρ_parallelMap {s : ℝ} (hs : |s| * D.collarLip < 1) (z : E) :
    (D.parallelDomain s).ρ (D.parallelMap s z) = D.ρ z := by
  rw [D.parallelDomain_eq hs, ← D.parallelDiffeo_apply hs]
  exact D.map_ρ_apply _ z

/-- `ρ_s(y) = ρ(Φ_s⁻¹ y)`. -/
theorem parallelDomain_ρ {s : ℝ} (hs : |s| * D.collarLip < 1) (y : E) :
    (D.parallelDomain s).ρ y = D.ρ ((D.parallelDiffeo hs).toHomeomorph.symm y) := by
  rw [D.parallelDomain_eq hs]
  rfl

/-- The boundary of the parallel domain is `Φ_s(∂Ω)`. -/
theorem parallelDomain_boundary {s : ℝ} (hs : |s| * D.collarLip < 1) :
    (D.parallelDomain s).boundary = D.parallelMap s '' D.boundary := by
  rw [D.parallelDomain_eq hs, map_boundary]
  rfl

/-- **The Jacobian of the parallel surface** `J_s(ζ) = ‖∇ρ_s(Φ_s ζ)‖ |det DΦ_s(ζ)| / ‖∇ρ(ζ)‖`. -/
def parallelJacobian (s : ℝ) (ζ : E) : ℝ :=
  ‖gradient (D.parallelDomain s).ρ (D.parallelMap s ζ)‖ *
    |(ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField ζ).det| / ‖gradient D.ρ ζ‖

/-- The parallel Jacobian is the Jacobian of the parallel diffeomorphism. -/
theorem parallelJacobian_eq_mapJacobian {s : ℝ} (hs : |s| * D.collarLip < 1) :
    D.parallelJacobian s = D.mapJacobian (D.parallelDiffeo hs) := by
  funext ζ
  simp only [mapJacobian, parallelJacobian, D.parallelDiffeo_deriv hs, D.coe_parallelDeriv hs,
    D.parallelDiffeo_apply hs, ← D.parallelDomain_eq hs]

/-- The parallel Jacobian is continuous where `∇ρ ≠ 0`. -/
theorem continuousOn_parallelJacobian {s : ℝ} (hs : |s| * D.collarLip < 1) :
    ContinuousOn (D.parallelJacobian s) {x | gradient D.ρ x ≠ 0} := by
  rw [D.parallelJacobian_eq_mapJacobian hs]
  exact D.continuousOn_mapJacobian _

/-- **Points off the parallel surfaces**: `ρ_s(z) → ρ(z)` as `s → 0`. -/
theorem tendsto_parallelDomain_ρ (z : E) :
    Tendsto (fun s => (D.parallelDomain s).ρ z) (𝓝 0) (𝓝 (D.ρ z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hρ⟩ := Metric.continuous_iff.1 D.continuous z ε hε
  have hev : ∀ᶠ s : ℝ in 𝓝 0, |s| < min δ (1 / ((D.collarLip : ℝ) + 1)) := by
    have hc : Continuous fun s : ℝ => |s| := continuous_abs
    exact (hc.tendsto 0).eventually
      (gt_mem_nhds (by rw [abs_zero]; exact lt_min hδ (by positivity)))
  filter_upwards [hev] with s hs
  have hs1 : |s| * D.collarLip < 1 := by
    have h1 : |s| < 1 / ((D.collarLip : ℝ) + 1) := hs.trans_le (min_le_right _ _)
    have h2 : (0 : ℝ) ≤ D.collarLip := D.collarLip.2
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg s]
  rw [D.parallelDomain_ρ hs1]
  refine hρ _ ?_
  rw [dist_eq_norm]
  exact (D.norm_parallelDiffeo_symm_sub_le hs1 z).trans_lt (hs.trans_le (min_le_left _ _))

/-- **Transport of the surface measure to a parallel surface**: for `g` continuous on an open
neighbourhood of `∂Ω_s`, `∫ g dσ_s = ∫ J_s(ζ) • g(Φ_s ζ) dσ(ζ)`. -/
theorem integral_parallelDomain_surfaceMeasure {s : ℝ} (hs : |s| * D.collarLip < 1)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {U : Set E}
    (hU : IsOpen U) (hbU : (D.parallelDomain s).boundary ⊆ U) {g : E → V}
    (hg : ContinuousOn g U) :
    ∫ y, g y ∂(D.parallelDomain s).surfaceMeasure =
      ∫ ζ, D.parallelJacobian s ζ • g (D.parallelMap s ζ) ∂D.surfaceMeasure := by
  have h := D.integral_map_surfaceMeasure (D.parallelDiffeo hs) hU
    (by rw [← D.parallelDomain_eq hs]; exact hbU) hg
  rw [← D.parallelDomain_eq hs] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [mapJacobian, parallelJacobian, D.parallelDiffeo_deriv hs, D.coe_parallelDeriv hs,
    D.parallelDiffeo_apply hs, ← D.parallelDomain_eq hs]

/-- **The gradient on the parallel surface**: for `|s| Lip(N) ≤ ½`,
`‖∇ρ_s(Φ_s ζ)‖ ≤ 2 ‖∇ρ(ζ)‖` and `‖∇ρ_s(Φ_s ζ) − ∇ρ(ζ)‖ ≤ 2 |s| Lip(N) ‖∇ρ(ζ)‖`. -/
theorem norm_gradient_parallelDomain_le {s : ℝ} (hs : |s| * D.collarLip ≤ 1 / 2) (ζ : E) :
    ‖gradient (D.parallelDomain s).ρ (D.parallelMap s ζ)‖ ≤ 2 * ‖gradient D.ρ ζ‖ ∧
      ‖gradient (D.parallelDomain s).ρ (D.parallelMap s ζ) - gradient D.ρ ζ‖ ≤
        2 * (|s| * D.collarLip) * ‖gradient D.ρ ζ‖ := by
  have hs' : |s| * D.collarLip < 1 := by linarith
  set w := gradient (D.parallelDomain s).ρ (D.parallelMap s ζ)
  set B := fderiv ℝ D.collarField ζ
  set k := |s| * (D.collarLip : ℝ)
  have hk0 : 0 ≤ k := by positivity
  have hrel : ∀ v, ⟪w - gradient D.ρ ζ, v⟫_ℝ = s * ⟪w, B v⟫_ℝ := by
    intro v
    have h := D.inner_gradient_map (D.parallelDiffeo hs') ζ v
    rw [← D.parallelDomain_eq hs', D.parallelDiffeo_apply hs', D.parallelDiffeo_deriv hs',
      D.parallelDeriv_apply hs'] at h
    simp only [smul_apply, inner_sub_right, real_inner_smul_right] at h
    rw [inner_sub_left, h]
    ring
  set d := w - gradient D.ρ ζ
  have hd : ‖d‖ ≤ k * ‖w‖ := by
    have h1 : ‖d‖ ^ 2 ≤ k * ‖w‖ * ‖d‖ := by
      rw [← real_inner_self_eq_norm_sq, hrel d]
      calc s * ⟪w, B d⟫_ℝ ≤ |s * ⟪w, B d⟫_ℝ| := le_abs_self _
        _ = |s| * |⟪w, B d⟫_ℝ| := abs_mul _ _
        _ ≤ |s| * (‖w‖ * (D.collarLip * ‖d‖)) := by
          gcongr
          refine (abs_real_inner_le_norm _ _).trans ?_
          gcongr
          exact (B.le_opNorm d).trans (by gcongr; exact D.norm_fderiv_collarField_le ζ)
        _ = k * ‖w‖ * ‖d‖ := by ring
    rcases (norm_nonneg d).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  have hw : ‖w‖ ≤ 2 * ‖gradient D.ρ ζ‖ := by
    have : ‖w‖ ≤ ‖gradient D.ρ ζ‖ + ‖d‖ := by
      calc ‖w‖ = ‖gradient D.ρ ζ + d‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith [norm_nonneg w]
  refine ⟨hw, hd.trans ?_⟩
  calc k * ‖w‖ ≤ k * (2 * ‖gradient D.ρ ζ‖) := by gcongr
    _ = 2 * k * ‖gradient D.ρ ζ‖ := by ring

/-- `∇ρ_s(Φ_s ζ) → ∇ρ(ζ)` as `s → 0`. -/
theorem tendsto_gradient_parallelDomain (ζ : E) :
    Tendsto (fun s => gradient (D.parallelDomain s).ρ (D.parallelMap s ζ)) (𝓝 0)
      (𝓝 (gradient D.ρ ζ)) := by
  have hev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), |s| * (D.collarLip : ℝ) ≤ 1 / 2 := by
    have hc : Continuous fun s : ℝ => |s| * (D.collarLip : ℝ) := by fun_prop
    exact (hc.tendsto 0).eventually (ge_mem_nhds (by simp))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hev.mono fun s hs => (D.norm_gradient_parallelDomain_le hs ζ).2) ?_
  have hc : Continuous fun s : ℝ => 2 * (|s| * D.collarLip) * ‖gradient D.ρ ζ‖ := by fun_prop
  simpa using hc.tendsto 0

/-- `det(1 − s DN(ζ)) → 1` as `s → 0`. -/
theorem tendsto_det_parallel (ζ : E) :
    Tendsto (fun s : ℝ => (ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField ζ).det)
      (𝓝 0) (𝓝 1) := by
  have hc : Continuous fun s : ℝ => (ContinuousLinearMap.id ℝ E -
      s • fderiv ℝ D.collarField ζ).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.sub
      (continuous_id.smul continuous_const))
  have h := hc.tendsto 0
  have h1 : (ContinuousLinearMap.id ℝ E - (0 : ℝ) • fderiv ℝ D.collarField ζ).det = 1 := by
    have h0 : (0 : ℝ) • fderiv ℝ D.collarField ζ = 0 := by ext v; simp
    rw [h0, sub_zero, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  rwa [h1] at h

/-- **The Jacobian of the parallel surface tends to `1`** at points where `∇ρ ≠ 0`. -/
theorem tendsto_parallelJacobian {ζ : E} (hζ : gradient D.ρ ζ ≠ 0) :
    Tendsto (fun s => D.parallelJacobian s ζ) (𝓝 0) (𝓝 1) := by
  have h := (((D.tendsto_gradient_parallelDomain ζ).norm).mul
    (D.tendsto_det_parallel ζ).abs).div_const ‖gradient D.ρ ζ‖
  rw [abs_one, mul_one, div_self (norm_ne_zero_iff.2 hζ)] at h
  exact h

/-- **The Jacobians of the parallel surfaces are bounded** uniformly for `|s| ≤ 1`,
`|s| Lip(N) ≤ ½`. -/
theorem exists_abs_parallelJacobian_le : ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 1 →
    |s| * D.collarLip ≤ 1 / 2 → ∀ ζ, |D.parallelJacobian s ζ| ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (ContinuousLinearMap.id ℝ E)
    (D.collarLip : ℝ)).exists_bound_of_continuousOn
    (ContinuousLinearMap.continuous_det.continuousOn :
      ContinuousOn (fun f : E →L[ℝ] E => f.det) _)
  refine ⟨2 * max M 0, by positivity, fun s hs1 hs ζ => ?_⟩
  have hdet : |(ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField ζ).det| ≤ max M 0 := by
    refine (Real.norm_eq_abs _ ▸ hM _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    refine (D.norm_smul_fderiv_collarField_le s ζ).trans ?_
    calc |s| * (D.collarLip : ℝ) ≤ 1 * D.collarLip := by gcongr
      _ = D.collarLip := one_mul _
  have hJ0 : 0 ≤ D.parallelJacobian s ζ := by unfold parallelJacobian; positivity
  rw [abs_of_nonneg hJ0, parallelJacobian]
  by_cases hz : gradient D.ρ ζ = 0
  · rw [hz, norm_zero, div_zero]; positivity
  have hpos : 0 < ‖gradient D.ρ ζ‖ := norm_pos_iff.2 hz
  rw [div_le_iff₀ hpos]
  have hw := (D.norm_gradient_parallelDomain_le hs ζ).1
  calc ‖gradient (D.parallelDomain s).ρ (D.parallelMap s ζ)‖ *
        |(ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField ζ).det|
      ≤ (2 * ‖gradient D.ρ ζ‖) * max M 0 := by gcongr
    _ = 2 * max M 0 * ‖gradient D.ρ ζ‖ := by ring

/-- **Small parallel maps move the closed domains inward and outward**: there is `s₁ > 0` with
`s₁ ≤ 1`, `s₁ Lip(N) ≤ ½`, and for `0 < s ≤ s₁`: `ρ(Φ_s z) < 0` whenever `ρ z ≤ 0`, and
`ρ(Φ_{−s} z) > 0` whenever `ρ z ≥ 0`. -/
theorem exists_parallelRadius : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ s₁ * D.collarLip ≤ 1 / 2 ∧
    ∀ s, 0 < s → s ≤ s₁ → (∀ z, D.ρ z ≤ 0 → D.ρ (D.parallelMap s z) < 0) ∧
      ∀ z, 0 ≤ D.ρ z → 0 < D.ρ (D.parallelMap (-s) z) := by
  obtain ⟨R, hR, hRsub, L, hL, -, hTay⟩ := D.exists_taylor_bound
  obtain ⟨c, hc, hcol⟩ := D.exists_le_norm_gradient_of_collar
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    D.continuous_gradient.continuousOn
  set δ := D.collarRadius
  have hδ := D.collarRadius_pos
  set G' := max G 1
  have hG' : 0 < G' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set s₁ : ℝ := min (min 1 (1 / (2 * ((D.collarLip : ℝ) + 1))))
    (min (c / (2 * L)) (δ / (4 * (G' + L))))
  have hs₁ : 0 < s₁ := by positivity
  have hs₁1 : s₁ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hs₁L : s₁ * D.collarLip ≤ 1 / 2 := by
    have h1 : s₁ ≤ 1 / (2 * ((D.collarLip : ℝ) + 1)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h2 : (0 : ℝ) ≤ D.collarLip := D.collarLip.2
    calc s₁ * D.collarLip ≤ 1 / (2 * ((D.collarLip : ℝ) + 1)) * (D.collarLip + 1) := by
          gcongr; linarith
      _ = 1 / 2 := by field_simp
  have hs₁c : s₁ ≤ c / (2 * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hs₁δ : s₁ ≤ δ / (4 * (G' + L)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s₁, hs₁, hs₁1, hs₁L, fun s hs hss => ?_⟩
  have hs1 : s ≤ 1 := hss.trans hs₁1
  have hsc : 2 * L * s ≤ c := by
    have := hss.trans hs₁c; rw [le_div_iff₀ (by positivity)] at this; linarith
  have hsδ : 4 * (G' + L) * s ≤ δ := by
    have := hss.trans hs₁δ; rw [le_div_iff₀ (by positivity)] at this; linarith
  have hLs : L * s ^ 2 ≤ L * s := by
    have : s ^ 2 ≤ s := by nlinarith
    gcongr
  -- the Taylor bound at `z ∈ ball 0 R` for `‖y − z‖ ≤ s`
  have hTay' : ∀ z ∈ ball (0 : E) R, ∀ y, ‖y - z‖ ≤ s →
      z ∈ closedBall (0 : E) (R + 1) ∧
        |D.ρ y - D.ρ z - ⟪gradient D.ρ z, y - z⟫_ℝ| ≤ L * s ^ 2 := by
    intro z hzR y hyz
    have hzR' : z ∈ closedBall (0 : E) (R + 1) := by
      rw [mem_closedBall]; rw [mem_ball] at hzR; linarith
    have hyR : y ∈ closedBall (0 : E) (R + 1) := by
      rw [mem_closedBall, dist_zero_right]; rw [mem_ball, dist_zero_right] at hzR
      calc ‖y‖ = ‖z + (y - z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
        _ ≤ R + 1 := by linarith
    exact ⟨hzR', (hTay z hzR' y hyR).trans (by gcongr)⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · -- inward
    have hzR : z ∈ ball (0 : E) R := hRsub (show D.ρ z ≤ 1 by linarith)
    set y := D.parallelMap s z
    have hyz : ‖y - z‖ ≤ s := by
      have := D.norm_parallelMap_sub_le s z; rwa [abs_of_pos hs] at this
    obtain ⟨hzR', hT⟩ := hTay' z hzR y hyz
    have hT := abs_le.1 hT
    by_cases hcz : |D.ρ z| ≤ δ / 2
    · have hN : D.collarField z = D.normal z := by
        rw [collarField, D.collarCutoff_eq_one hcz, one_smul]
      have hinner : ⟪gradient D.ρ z, y - z⟫_ℝ = -s * ‖gradient D.ρ z‖ := by
        have : y - z = -(s • D.normal z) := by
          simp only [y, parallelMap, hN]; abel
        rw [this, inner_neg_right, real_inner_smul_right, real_inner_comm,
          D.inner_normal_gradient]
        ring
      have hcg : c ≤ ‖gradient D.ρ z‖ := hcol z (hcz.trans (half_le_self hδ.le))
      nlinarith
    · have hneg : D.ρ z < -(δ / 2) := by
        rw [not_le, abs_of_nonpos hz] at hcz; linarith
      have hGz : ‖gradient D.ρ z‖ ≤ G' := (hG z hzR').trans (le_max_left _ _)
      have hin : |⟪gradient D.ρ z, y - z⟫_ℝ| ≤ G' * s :=
        (abs_real_inner_le_norm _ _).trans (by gcongr)
      nlinarith [abs_le.1 hin]
  · -- outward
    set y := D.parallelMap (-s) z
    have hyz : ‖y - z‖ ≤ s := by
      have := D.norm_parallelMap_sub_le (-s) z; rwa [abs_neg, abs_of_pos hs] at this
    by_cases hzR : z ∈ ball (0 : E) R
    · obtain ⟨hzR', hT⟩ := hTay' z hzR y hyz
      have hT := abs_le.1 hT
      by_cases hcz : |D.ρ z| ≤ δ / 2
      · have hN : D.collarField z = D.normal z := by
          rw [collarField, D.collarCutoff_eq_one hcz, one_smul]
        have hinner : ⟪gradient D.ρ z, y - z⟫_ℝ = s * ‖gradient D.ρ z‖ := by
          have : y - z = s • D.normal z := by
            simp only [y, parallelMap, hN, neg_smul, sub_neg_eq_add]; abel
          rw [this, real_inner_smul_right, real_inner_comm, D.inner_normal_gradient]
        have hcg : c ≤ ‖gradient D.ρ z‖ := hcol z (hcz.trans (half_le_self hδ.le))
        nlinarith
      · have hpos : δ / 2 < D.ρ z := by
          rw [not_le, abs_of_nonneg hz] at hcz; linarith
        have hGz : ‖gradient D.ρ z‖ ≤ G' := (hG z hzR').trans (le_max_left _ _)
        have hin : |⟪gradient D.ρ z, y - z⟫_ℝ| ≤ G' * s :=
          (abs_real_inner_le_norm _ _).trans (by gcongr)
        nlinarith [abs_le.1 hin]
    · -- far away the collar field vanishes
      have hρ1 : 1 < D.ρ z := by
        by_contra h
        exact hzR (hRsub (not_lt.1 h))
      have hN : D.collarField z = 0 := by
        have h0 : D.collarCutoff z = 0 := by
          by_contra h0
          have := D.tsupport_collarCutoff_subset (subset_tsupport _ h0)
          have hle : |D.ρ z| ≤ δ := this
          rw [abs_of_pos (by linarith)] at hle
          linarith [D.collarRadius_le_one]
        rw [collarField, h0, zero_smul]
      have : y = z := by simp [y, parallelMap, hN]
      rw [this]
      linarith

/-- **The closed parallel domains lie in `Ω^±`**: for `0 < s ≤ s₁`, `{ρ_s ≤ 0} ⊆ Ω⁺` and
`{ρ_{−s} ≥ 0} ⊆ Ω⁻`; moreover `|s| ≤ 1` and `|s| Lip(N) ≤ ½` there. -/
theorem exists_parallelDomain_subset : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ s₁ * D.collarLip ≤ 1 / 2 ∧
    ∀ s, 0 < s → s ≤ s₁ → {y | (D.parallelDomain s).ρ y ≤ 0} ⊆ D.inner ∧
      {y | 0 ≤ (D.parallelDomain (-s)).ρ y} ⊆ D.outer := by
  obtain ⟨s₁, hs₁, hs₁1, hs₁L, h⟩ := D.exists_parallelRadius
  refine ⟨s₁, hs₁, hs₁1, hs₁L, fun s hs hss => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · have hsL : |s| * D.collarLip < 1 := by
      rw [abs_of_pos hs]
      nlinarith [D.collarLip.2]
    have hy' : D.ρ ((D.parallelDiffeo hsL).toHomeomorph.symm y) ≤ 0 := by
      rw [← D.parallelDomain_ρ hsL]; exact hy
    have := (h s hs hss).1 _ hy'
    rw [← D.parallelDiffeo_apply hsL, Homeomorph.apply_symm_apply] at this
    exact this
  · have hsL : |(-s)| * D.collarLip < 1 := by
      rw [abs_neg, abs_of_pos hs]
      nlinarith [D.collarLip.2]
    have hy' : 0 ≤ D.ρ ((D.parallelDiffeo hsL).toHomeomorph.symm y) := by
      rw [← D.parallelDomain_ρ hsL]; exact hy
    have := (h s hs hss).2 _ hy'
    rw [← D.parallelDiffeo_apply hsL, Homeomorph.apply_symm_apply] at this
    exact this

end SmoothDomain

end ClassicalAnalysis

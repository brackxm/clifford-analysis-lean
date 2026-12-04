/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.PlateauReflections
public import ClassicalAnalysis.DistributionTheory.MeasureTestFunction
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.LocalizedFamilies

@[expose] public section

/-!
# Surface measure and normal covariance for a genuine domain symmetry

The surface measure is the reference library's slab-limit measure.
An isometry preserving the defining function preserves its gradient norm
and the slab weight, and the change of variables in ambient Lebesgue
measure proves invariance of all smooth tests. Compact-boundary measure
uniqueness then gives an actual measure-preserving map. In particular the
pullback on the full boundary L² space is an isometric equivalence.

No covariance of the Szego kernel or invariance of its Hardy space is
assumed in these results.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperSurfaceSymmetry

open ExistingRadialFamily ExistingPaperGeometry

variable {m : ℕ}

/-- A linear isometry `e` is a symmetry of the domain when it preserves the defining function,
`ρ ∘ e = ρ`. -/
abbrev DomainSymmetry (D : SmoothDomain m) (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) : Prop :=
  ∀ x, D.ρ (e x) = D.ρ x

/-- The gradient transforms as a vector under a defining-function symmetry. -/
theorem gradient_symmetry (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e)
    (x : Ambient m) :
    gradient D.ρ (e x) = e (gradient D.ρ x) := by
  have hd : DifferentiableAt ℝ D.ρ (e x) :=
    D.contDiff.differentiable (by simp) (e x)
  have hc := hd.hasFDerivAt.comp x
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hfun : D.ρ ∘ e = D.ρ := funext he
  change HasFDerivAt (D.ρ ∘ e)
    ((fderiv ℝ D.ρ (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap) x at hc
  rw [hfun] at hc
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨u,rfl⟩ := e.surjective v
  rw [e.inner_map_map, SmoothDomain.inner_gradient_eq_fderiv,
    SmoothDomain.inner_gradient_eq_fderiv]
  have hf := congrArg (fun L : Ambient m →L[ℝ] ℝ => L u) hc.fderiv
  exact hf.symm

theorem gradient_norm_symmetry (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e)
    (x : Ambient m) :
    ‖gradient D.ρ (e x)‖ = ‖gradient D.ρ x‖ := by
  rw [gradient_symmetry D e he, e.norm_map]

/-- The actual outward normal, defined by the normalized gradient, transforms
without any orientation-dependent sign. -/
theorem normal_symmetry (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e)
    (x : Ambient m) :
    D.normal (e x) = e (D.normal x) := by
  unfold SmoothDomain.normal
  rw [gradient_symmetry D e he, e.norm_map, map_smul]

theorem surfaceSlab_comp_symmetry (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e)
    (ε : ℝ) (g : Ambient m → ℝ) :
    D.surfaceSlab ε (fun x => g (e x)) = D.surfaceSlab ε g := by
  let F : Ambient m → ℝ := fun x =>
    g x * (‖gradient D.ρ x‖ * (-deriv chi (D.ρ x / ε) / ε))
  rw [D.surfaceSlab_eq, D.surfaceSlab_eq]
  calc
    (∫ x, g (e x) * (‖gradient D.ρ x‖ * (-deriv chi (D.ρ x / ε) / ε))) =
        ∫ x, F (e x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [F, he x, gradient_norm_symmetry D e he x]
    _ = ∫ x, F x :=
      e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding F

theorem integral_surfaceMeasure_comp_symmetry (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e)
    {g : Ambient m → ℝ} (hg : Continuous g) :
    (∫ x, g (e x) ∂D.surfaceMeasure) = ∫ x, g x ∂D.surfaceMeasure := by
  have h₁ := D.tendsto_surfaceSlab_integral (hg.comp e.continuous)
  have h₂ := D.tendsto_surfaceSlab_integral hg
  have hfun : (fun ε => D.surfaceSlab ε (g ∘ (e : Ambient m → Ambient m))) =
      fun ε => D.surfaceSlab ε g :=
    funext fun ε => surfaceSlab_comp_symmetry D e he ε g
  rw [hfun] at h₁
  exact tendsto_nhds_unique h₁ h₂

/-- Equality of actual measures, not only equality of integrals for a
particular class of functions. -/
theorem surfaceMeasurePreserving (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e) :
    MeasurePreserving e D.surfaceMeasure D.surfaceMeasure := by
  refine ⟨e.continuous.measurable, ?_⟩
  symm
  apply ext_of_forall_integral_contDiff_eq D.isCompact_boundary D.surfaceMeasure_compl_boundary
  · rw [Measure.map_apply e.continuous.measurable D.isClosed_boundary.measurableSet.compl]
    have hpre : e ⁻¹' D.boundaryᶜ = D.boundaryᶜ := by
      ext x
      change (¬ D.ρ (e x) = 0) ↔ (¬ D.ρ x = 0)
      rw [he x]
    rw [hpre,D.surfaceMeasure_compl_boundary]
  · intro φ hφ _
    rw [integral_map e.continuous.measurable.aemeasurable hφ.continuous.aestronglyMeasurable]
    exact (integral_surfaceMeasure_comp_symmetry D e he hφ.continuous).symm

theorem domainSymmetry_symm (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e) :
    DomainSymmetry D e.symm := by
  intro x
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (he (e.symm x)).symm

/-- Pullback by the symmetry on the genuine boundary Hilbert space. -/
def boundaryPullback (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e) :
    HypersurfaceL2 D →ₗᵢ[ℝ] HypersurfaceL2 D :=
  Lp.compMeasurePreservingₗᵢ ℝ e (surfaceMeasurePreserving D e he)

theorem boundaryPullback_surjective (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e) :
    Function.Surjective (boundaryPullback D e he) := by
  intro f
  refine ⟨boundaryPullback D e.symm (domainSymmetry_symm D e he) f,?_⟩
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hcomp : (e.symm : Ambient m → Ambient m) ∘ e = id :=
    funext e.symm_apply_apply
  simp only [hcomp,Lp.compMeasurePreserving_id_apply]

/-- The pullback `f ↦ f ∘ e` by a domain symmetry, as a linear isometric equivalence of the
boundary `L²` space. -/
def boundaryPullbackEquiv (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e) :
    HypersurfaceL2 D ≃ₗᵢ[ℝ] HypersurfaceL2 D :=
  LinearIsometryEquiv.ofSurjective (boundaryPullback D e he)
    (boundaryPullback_surjective D e he)

theorem boundaryPullbackEquiv_ae (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e)
    (f : HypersurfaceL2 D) :
    boundaryPullbackEquiv D e he f =ᵐ[D.surfaceMeasure] fun x => f (e x) :=
  Lp.coeFn_compMeasurePreserving f (surfaceMeasurePreserving D e he)

/-- Actual boundary classes are transformed by composition, not just
formal representatives. -/
theorem boundaryPullback_boundaryL2 (D : SmoothDomain m)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m) (he : DomainSymmetry D e)
    {u : Ambient m → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun x => cliffordEuclideanCoord m (u x)) 2 D.surfaceMeasure) :
    boundaryPullbackEquiv D e he (boundaryL2 D u) =
      boundaryL2 D (fun x => u (e x)) := by
  have hmp := surfaceMeasurePreserving D e he
  have hu' : MemLp (fun x => cliffordEuclideanCoord m (u (e x))) 2 D.surfaceMeasure :=
    hu.comp_measurePreserving hmp
  apply Lp.ext
  filter_upwards [boundaryPullbackEquiv_ae D e he (boundaryL2 D u),
    hmp.quasiMeasurePreserving.ae_eq_comp (boundaryL2_ae_eq hu),
    boundaryL2_ae_eq hu'] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

/-- Apply the measure theorem to the actual localized family. -/
theorem radial_surfaceMeasurePreserving (v : Fin 4 → unitSphere m)
    (k : ℕ) (t : Parameters) (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hfix : ∀ i, t i ≠ 0 → e (v i : Ambient m) = v i) :
    MeasurePreserving e (radialDomain v k t).surfaceMeasure
      (radialDomain v k t).surfaceMeasure :=
  surfaceMeasurePreserving _ e (radialDomain_rho_isometry_fix_active v k t e hfix)

end CliffordAnalysis.SzegoDiagonals.ExistingPaperSurfaceSymmetry

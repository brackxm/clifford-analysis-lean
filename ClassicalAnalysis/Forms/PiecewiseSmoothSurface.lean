/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.PiecewiseSmoothDomain
public import ClassicalAnalysis.SmoothDomain.DomainDivergence

/-!
# Piecewise-smooth domains against smooth domains

Plan item 7, stage 1:
where a piecewise-smooth domain (`ClassicalAnalysis/Forms/PiecewiseSmoothDomain.lean`) is also a
domain with a smooth defining function (`ClassicalAnalysis/SmoothDomain/SurfaceMeasure.lean`), its
boundary chain integral is the surface-measure integral.

* `coordField` — a family `V = (V₀, …, V_n)` on `EuclideanPoint (n + 1)` as the operator field
  `v ↦ ∑ⱼ vⱼ Vⱼ` on `EuclideanSpace`, with `div` the divergence `familyDiv V`
  (`ballDiv_coordField`);
* `PiecewiseSmoothDomain.cubeChainIntegral_fluxForm_eq_surfaceMeasure` — **the two divergence
  theorems agree**: if the closed piecewise-smooth domain `Ω̄` is a.e. the interior `{ρ < 0}` of a
  smooth domain, then `∫_{∂Ω} ι_V dx = ∫_{∂Ω} ⟨V, ν⟩ dσ` for every `C¹` family `V`, the flux through
  the outer boundary chain being the flux of the surface measure `σ` and the outward unit normal
  `ν`; written out on the faces, `∑_τ n_τ ∫_{Iⁿ} ⟨N^τ(u), V(τ u)⟩ du = ∫ ⟨V, ν⟩ dσ`
  (`PiecewiseSmoothDomain.sum_faces_eq_surfaceMeasure`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- A family `V = (V₀, …, V_n)` on `EuclideanPoint (n + 1)` as the operator field
`ζ ↦ (v ↦ ∑ⱼ vⱼ Vⱼ(ζ))` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
def coordField (V : Fin (n + 1) → EuclideanPoint (n + 1) → F) (ζ : 𝔼) : 𝔼 →L[ℝ] F :=
  ∑ j, ContinuousLinearMap.smulRightL ℝ 𝔼 F (EuclideanSpace.proj j) (V j (𝔢 ζ))

private theorem coordField_apply (V : Fin (n + 1) → EuclideanPoint (n + 1) → F) (ζ v : 𝔼) :
    coordField V ζ v = ∑ j, v j • V j (𝔢 ζ) := by
  simp [coordField]

theorem contDiffOn_coordField {V : Fin (n + 1) → EuclideanPoint (n + 1) → F}
    {U : Set (EuclideanPoint (n + 1))} (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    ContDiffOn ℝ 1 (coordField V) (𝔢 ⁻¹' U) :=
  ContDiffOn.sum fun j _ => (ContinuousLinearMap.smulRightL ℝ 𝔼 F
    (EuclideanSpace.proj j)).contDiff.comp_contDiffOn
    ((hV j).comp (𝔢).contDiff.contDiffOn fun _ h => h)

/-- **The divergence of the operator field is the divergence of the family**. -/
theorem ballDiv_coordField {V : Fin (n + 1) → EuclideanPoint (n + 1) → F} {ζ : 𝔼}
    (hV : ∀ j, DifferentiableAt ℝ (V j) (𝔢 ζ)) :
    ballDiv (coordField V) ζ = familyDiv V (𝔢 ζ) := by
  have hd : HasFDerivAt (coordField V) (∑ j, (ContinuousLinearMap.smulRightL ℝ 𝔼 F
      (EuclideanSpace.proj j)).comp ((fderiv ℝ (V j) (𝔢 ζ)).comp (𝔢 : 𝔼 →L[ℝ] _))) ζ :=
    HasFDerivAt.fun_sum fun j _ => (ContinuousLinearMap.smulRightL ℝ 𝔼 F
      (EuclideanSpace.proj j)).hasFDerivAt.comp ζ
      ((hV j).hasFDerivAt.comp ζ (𝔢).hasFDerivAt)
  rw [ballDiv, hd.fderiv, familyDiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.smulRightL_apply_apply]
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (by simp)]
  simp only [ContinuousLinearMap.smulRight_apply]
  simp

namespace PiecewiseSmoothDomain

variable (D : PiecewiseSmoothDomain n) (S : SmoothDomain (n + 1))

/-- **The divergence theorem of a piecewise-smooth domain is that of the smooth domain** it is a.e.
equal to: `∫_{∂Ω} ι_V dx = ∫ ⟨V, ν⟩ dσ` for `V` of class `C¹` near both, the chain integral over
the outer boundary on the left, the surface measure and the outward unit normal of `{ρ = 0}` on the
right. -/
theorem cubeChainIntegral_fluxForm_eq_surfaceMeasure [FiniteDimensional ℝ F]
    (hDS : D.carrier =ᵐ[volume] domainInner S) {V : Fin (n + 1) → EuclideanPoint (n + 1) → F}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hS : closure (domainInner S) ⊆ U) (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    cubeChainIntegral D.boundary (fluxForm V) =
      ∫ ζ, ∑ j, S.normal ζ j • V j (𝔢 ζ) ∂S.surfaceMeasure := by
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hsub' : {x | S.ρ x ≤ 0} ⊆ 𝔢 ⁻¹' U := fun x hx => hS (by
    rw [closure_domainInner]; simpa using hx)
  have hdV : ∀ y ∈ U, ∀ j, DifferentiableAt ℝ (V j) y := fun y hy j =>
    ((hV j).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hR : (∫ ζ, ∑ j, S.normal ζ j • V j (𝔢 ζ) ∂S.surfaceMeasure) =
      ∫ ζ, coordField V ζ (S.normal ζ) ∂S.surfaceMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall fun ζ => (coordField_apply V ζ _).symm)
  rw [hR, ← integral_inner_ballDiv S hU' hsub' (contDiffOn_coordField hV),
    ← D.setIntegral_familyDiv hU hK hV, setIntegral_congr_set hDS,
    show domainInner S = (𝔢).symm ⁻¹' S.inner from rfl,
    ← setIntegral_euclideanSpaceEquiv (fun y => familyDiv V y) S.inner]
  exact setIntegral_congr_fun S.isOpen_inner.measurableSet fun ζ hζ =>
    (ballDiv_coordField (hdV _ (hsub' (le_of_lt (show S.ρ ζ < 0 from hζ))))).symm

/-- The agreement on the faces: `∑_τ n_τ ∫_{Iⁿ} ⟨N^τ(u), V(τ u)⟩ du = ∫ ⟨V, ν⟩ dσ`. -/
theorem sum_faces_eq_surfaceMeasure [FiniteDimensional ℝ F]
    (hDS : D.carrier =ᵐ[volume] domainInner S) {V : Fin (n + 1) → EuclideanPoint (n + 1) → F}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hS : closure (domainInner S) ⊆ U) (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    D.boundary.sum (fun τ k => (k : ℝ) • ∫ u in cubeSet n, ∑ j, faceNormal τ.1 u j • V j (τ.1 u)) =
      ∫ ζ, ∑ j, S.normal ζ j • V j (𝔢 ζ) ∂S.surfaceMeasure := by
  rw [← D.cubeChainIntegral_fluxForm_eq_surfaceMeasure S hDS hU hK hS hV, cubeChainIntegral]
  simp only [singularCubeIntegral_fluxForm]

end PiecewiseSmoothDomain

end ClassicalAnalysis

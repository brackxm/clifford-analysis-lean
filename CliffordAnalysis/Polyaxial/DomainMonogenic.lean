/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.MonogenicComponent
public import CliffordAnalysis.Harmonic.Polyaxial.PolyaxialDomainCommutation

/-!
# `Π_{(k)} f` on `L₂(Ω_D; V)` has a monogenic representative

[DSS92, II.2.3.3, Theorem, pp. 237–238]: for `f` monogenic in `Ω`, each `Π_{(k)} f` of the
decomposition `f = ∑_{(k)} Π_{(k)} f` of `L₂(Ω; V)` (Lemma 2.3.1) is monogenic in `Ω`. With the
projections `polyDomainMonogenicProjection` of `Harmonic/Polyaxial/PolyaxialDomainL2.lean` and the
monogenic component `polyComponent` of `Polyaxial/MonogenicComponent.lean`:

* `polyDomainMonogenicProjection_ae_eq_polyComponent` — if `f ∈ L₂(Ω_D; V)` is represented on
  `Ω_D` by `f₀`, of class `C¹` and monogenic on an open set containing the products of spheres
  of radii in an open `W ⊇ D ∩ (0, ∞)ᴺ`, then `Π_{(k)} f` is represented on `Ω_D` by
  `polyComponent`, which is monogenic at every point of those products
  (`smoothDirac_polyComponent_eq_zero`).
* `hasSum_polySphereRadialClassFn_polyComponent` — on every product of spheres of positive radii,
  `f = ∑_{(k)} polyComponent f k` in `L₂(S; V)`.

## Deviations from the source

The source's convergence `f = ∑_{(k)} Π_{(k)} f` uniformly on compact sets is not proved; the
expansion is in `L₂(Ω_D; V)` (`hasSum_polyDomainMonogenicProjection`), each term now with a
monogenic representative.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ} {D : Set (Fin N → ℝ)}

/-- **`Π_{(k)} f` is represented by the monogenic component** ([DSS92, II.2.3.3, Theorem,
pp. 237–238]), `m_j ≥ 1`: if `f ∈ L₂(Ω_D; V)` equals `f₀` almost everywhere on `Ω_D`, `f₀` of
class `C¹` and monogenic on an open `U` containing the products of spheres of radii in an open
`W ⊆ (0, ∞)ᴺ` with `D ∩ (0, ∞)ᴺ ⊆ W`, then `Π_{(k)} f = polyComponent f₀` almost everywhere on
`Ω_D`; `polyComponent f₀` is monogenic on those products (`smoothDirac_polyComponent_eq_zero`). -/
theorem polyDomainMonogenicProjection_ae_eq_polyComponent (hm : ∀ j, 0 < m j)
    (hD : MeasurableSet D) {f₀ : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f₀ y)) U)
    {W : Set (Fin N → ℝ)} (hW : IsOpen W) (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j)
    (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (hDW : ∀ r ∈ polyRadiusSet D, (fun j => (r j : ℝ)) ∈ W) {F : PolyDomainL2 m D}
    (hF : (F : EuclideanPoint (polyDim m) → _) =ᵐ[volume.restrict (polyDomain m D)]
      fun x => cliffordCoordinatesEuclideanEquiv (polyDim m)
        (euclideanCliffordCoordinateEquiv (polyDim m) (f₀ x))) (k : Fin N → ℕ) :
    (polyDomainMonogenicProjection hm hD k F : EuclideanPoint (polyDim m) → _)
      =ᵐ[volume.restrict (polyDomain m D)] fun x => cliffordCoordinatesEuclideanEquiv
        (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m) (polyComponent hm f₀ k x)) := by
  refine ae_eq_of_comp_polyPolar hm hD ?_
  have hq := (measurePreserving_polyPolar_restrict hm hD).quasiMeasurePreserving
  have h1 := polyDomainPolarL2_ae_eq hm hD (polyDomainMonogenicProjection hm hD k F)
  rw [polyDomainPolarL2_polyDomainMonogenicProjection] at h1
  refine h1.symm.trans ?_
  -- the component's domain
  obtain ⟨UR, hURdef⟩ : ∃ UR, UR = polyBlockRadiusSq m ⁻¹' polySqRadiusSet W := ⟨_, rfl⟩
  have hR : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m)
      (polyComponent hm f₀ k y)) UR := hURdef ▸ contDiffOn_polyComponent hU hf hW hS
  have hSR : ∀ ρ' ∈ W, ∀ q, polySphereRadialPoint m ρ' q ∈ UR := fun ρ' hρ' q => by
    rw [hURdef, mem_preimage, funext (polyBlockRadiusSq_polySphereRadialPoint ρ' q)]
    refine ⟨fun j => pow_pos (hpos ρ' hρ' j) 2, ?_⟩
    have : (fun j => √(ρ' j ^ 2)) = ρ' := funext fun j => Real.sqrt_sq (hpos ρ' hρ' j).le
    rw [this]
    exact hρ'
  -- measurability of the component in polar coordinates
  have hmeas : AEStronglyMeasurable (fun z => cliffordCoordinatesEuclideanEquiv (polyDim m)
      (euclideanCliffordCoordinateEquiv (polyDim m) (polyComponent hm f₀ k (polyPolar m z))))
      ((polyDomainRadiusMeasure m D).prod (polySphereMeasure m)) := by
    rw [polyDomainRadiusMeasure, ← Measure.restrict_univ (μ := polySphereMeasure m),
      Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_
      ((measurableSet_polyRadiusSet hD).prod MeasurableSet.univ)
    refine (cliffordCoordinatesEuclideanEquiv (polyDim m)).continuous.comp_continuousOn
      (hR.continuousOn.comp continuous_polyPolar.continuousOn fun z hz => ?_)
    exact hSR _ (hDW z.1 hz.1) z.2
  -- the fibres of `F` in polar coordinates
  have hFΦ : (polyDomainPolarL2 hm hD F : _ → _) =ᵐ[(polyDomainRadiusMeasure m D).prod
      (polySphereMeasure m)] fun z => cliffordCoordinatesEuclideanEquiv (polyDim m)
        (euclideanCliffordCoordinateEquiv (polyDim m) (f₀ (polyPolar m z))) :=
    (polyDomainPolarL2_ae_eq hm hD F).trans (hq.ae_eq_comp hF)
  have hfib : ∀ᵐ r ∂polyDomainRadiusMeasure m D, r ∈ polyRadiusSet D →
      l2Fibre (polyDomainPolarL2 hm hD F) r =
        polySphereRadialClassFn m (fun j => (r j : ℝ)) f₀ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hFΦ, ae_l2Fibre_ae_eq (polyDomainPolarL2 hm hD F)]
      with r h₁ h₂ hr
    have hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
        (f₀ (polySphereRadialPoint m (fun j => (r j : ℝ)) q)) :=
      hf.continuousOn.comp_continuous (continuous_polySphereRadialPoint _) (hS _ (hDW r hr))
    rw [polySphereRadialClassFn_eq _ hc]
    refine Lp.ext ?_
    filter_upwards [h₁, h₂, polySphereContinuousL2_ae_eq ⟨_, hc⟩] with q e₁ e₂ e₃
    rw [e₂, e₁]
    exact e₃.symm
  refine ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable _) hmeas ?_
  filter_upwards [ae_l2Fibre_ae_eq ((polyFibreMonogenicL2 (polyDomainRadiusMeasure m D) m
      k).starProjection (polyDomainPolarL2 hm hD F)),
    ae_l2Fibre_starProjection_polyFibreMonogenicL2 k (polyDomainPolarL2 hm hD F), hfib,
    ae_restrict_mem (measurableSet_polyRadiusSet hD)] with r h₁ h₂ h₃ hr
  have hrpos : ∀ j, 0 < (r j : ℝ) := fun j => (r j).2
  have hcR : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (polyComponent hm f₀ k (polySphereRadialPoint m (fun j => (r j : ℝ)) q)) :=
    continuous_coord_polyComponent hm f₀ k hrpos
  rw [h₂, h₃ hr, ← polySphereRadialClassFn_polyComponent hm f₀ k hrpos,
    polySphereRadialClassFn_eq _ hcR] at h₁
  filter_upwards [h₁, polySphereContinuousL2_ae_eq ⟨_, hcR⟩] with q e₁ e₂
  rw [← e₁]
  exact e₂

/-- **`f = ∑_{(k)} Π_{(k)} f` on every product of spheres** ([DSS92, II.2.3.3, Theorem,
pp. 237–238], in `L₂`), `m_j ≥ 1`: on the product of spheres of radii `ρ_j > 0`, the monogenic
components `polyComponent f k` sum to `f` in `L₂(S; V)`. -/
theorem hasSum_polySphereRadialClassFn_polyComponent (hm : ∀ j, 0 < m j)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) {ρ : Fin N → ℝ}
    (hρ : ∀ j, 0 < ρ j) :
    HasSum (fun k => polySphereRadialClassFn m ρ (polyComponent hm f k))
      (polySphereRadialClassFn m ρ f) := by
  simp only [polySphereRadialClassFn_polyComponent hm f _ hρ]
  exact hasSum_polySphereMonogenicProjection hm _

end CliffordAnalysis

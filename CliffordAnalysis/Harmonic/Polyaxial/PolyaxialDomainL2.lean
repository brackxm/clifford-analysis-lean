/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereFibreL2
public import ClassicalAnalysis.Sphere.PolySpherePolar

/-!
# The decomposition of `L₂(Ω; V)` on a polyaxial domain

[DSS92, II.2.3.1, Lemma, p. 235]: for `Ω ⊆ ℝ^{m_1} × ⋯ × ℝ^{m_n}` away from the block axes and
described by its block radii, every `f ∈ L₂(Ω; V)` is `f = ∑_{(k)} Π_{(k)} f`, the `Π_{(k)} f`
mutually orthogonal and computed in the polar coordinates `Ω̃ × S` fibrewise over the radii;
[DSS92, II.2.3.2, (2.4)–(2.5), p. 236]: `Π_{(k)} = ∑_σ P^σ_{(k)}` and, for almost every radius,
`Π_{(k)} f(r_1ω_1, …, r_nω_n) = ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(r_1η_1, …, r_nη_n) dΣ(η)`.

Here `Ω = Ω_D = {x : |x_j| > 0 for all j, (|x_1|, …, |x_N|) ∈ D}` for a measurable `D ⊆ ℝᴺ`
(`polyDomain`), `Ω̃ = D ∩ (0, ∞)ᴺ` with `μ = ∏_j r_j^{m_j−1} dr_j`.

* `polyDomainPolarL2` — **`L₂(Ω_D; V) ≅ L₂(Ω̃ × S, μ ⊗ Σ; V)`**, `f ↦ f ∘ polyPolar`, a linear
  isometric equivalence (`measurePreserving_polyPolar_restrict`, with the inverse
  `polyPolarInv` for surjectivity).
* `polyDomainMonogenicProjection` — `Π_{(k)}` on `L₂(Ω_D; V)`: the fibrewise projection onto
  `M_{(k)}` (`polyFibreMonogenicL2`) read back on `Ω_D`;
  `polyDomainPolarL2_polyDomainMonogenicProjection` — in polar coordinates it is the fibrewise
  projection.
* `hasSum_polyDomainMonogenicProjection`, `inner_polyDomainMonogenicProjection_eq_zero`,
  `hasSum_norm_sq_polyDomainMonogenicProjection` — **the Lemma**: `f = ∑_{(k)} Π_{(k)} f` in
  `L₂(Ω_D; V)`, the `Π_{(k)} f` mutually orthogonal, with Parseval.
* `polyDomainMonogenicProjection_eq_sum` — **(2.4)**: `Π_{(k)} f = ∑_σ P^σ_{(k)} f`.
* `polyDomainMonogenicProjection_polyPolar_ae_eq` — **(2.4)–(2.5)**: for almost every
  `r ∈ Ω̃` and almost every `ω ∈ S`, `Π_{(k)} f(r_1ω_1, …, r_Nω_N) =
  ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(r_1η_1, …, r_Nη_N) dΣ(η)`.

## Deviations from the source

As in `Harmonic/Polyaxial/PolySphereFibreL2.lean`: `V = Cl_{0,m}`, `m_j ≥ 1`, and (2.5) needs
`2k_j + m_j − 2 ≠ 0`. The source's `Ω` is open and `Spin(m_1) × ⋯ × Spin(m_n)`-invariant; here
`Ω_D` is any domain described by its block radii (`ClassicalAnalysis/Sphere/PolySpherePolar.lean`), which is
how the source uses its hypothesis. The source's inner product on `L₂(Ω; V)` is written in the
coordinates `Ω̃ × S`; here the two are related by the measure-preserving polar map. Statement
(2.5) holds for almost every radius, not for every fixed radius as the source's
`(r_1, …, r_n) ∈ Ω̃ fixed` reads: for an `L₂` class only almost every fibre is defined.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ} {D : Set (Fin N → ℝ)}

variable (m D) in
/-- **`L₂(Ω_D; V)`** for `Ω_D = {x : |x_j| > 0, (|x_1|, …, |x_N|) ∈ D}`
([DSS92, II.2.3.1, p. 235]). -/
abbrev PolyDomainL2 :=
  Lp (EuclideanSpace ℝ (Finset (Fin (polyDim m)))) 2 (volume.restrict (polyDomain m D))

variable (m D) in
/-- The radial measure `∏_j r_j^{m_j−1} dr_j` on the radii `Ω̃ = D ∩ (0, ∞)ᴺ`. -/
abbrev polyDomainRadiusMeasure : Measure (Fin N → Ioi (0 : ℝ)) :=
  (polyRadiusMeasure m).restrict (polyRadiusSet D)

/-- **`L₂(Ω_D; V)` in polar coordinates** ([DSS92, II.2.3.1, p. 235]), `m_j ≥ 1`: `f ↦ f ∘ Φ`,
`Φ(r, ω) = (r_1ω_1, …, r_Nω_N)`, is a linear isometric equivalence
`L₂(Ω_D; V) ≅ L₂(Ω̃ × S, μ ⊗ Σ; V)`. -/
def polyDomainPolarL2 (hm : ∀ j, 0 < m j) (hD : MeasurableSet D) :
    PolyDomainL2 m D ≃ₗᵢ[ℝ] PolyFibreL2 (polyDomainRadiusMeasure m D) m :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℝ (polyPolar m) (measurePreserving_polyPolar_restrict hm hD))
    (by
      obtain ⟨p₀⟩ := nonempty_polyPolarDomain hm
      intro F
      refine ⟨Lp.compMeasurePreserving (polyPolarInv m p₀)
        (measurePreserving_polyPolarInv hm hD p₀) F, Lp.ext ?_⟩
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (polyPolarInv m p₀)
          (measurePreserving_polyPolarInv hm hD p₀) F) (measurePreserving_polyPolar_restrict hm hD),
        (measurePreserving_polyPolar_restrict hm hD).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving F (measurePreserving_polyPolarInv hm hD p₀))]
        with z h₁ h₂
      simp only [Function.comp_apply, polyPolarInv_polyPolar] at h₁ h₂
      exact h₁.trans h₂)

/-- `polyDomainPolarL2 f` is represented by `f ∘ Φ`. -/
theorem polyDomainPolarL2_ae_eq (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    (f : PolyDomainL2 m D) :
    polyDomainPolarL2 hm hD f =ᵐ[(polyDomainRadiusMeasure m D).prod (polySphereMeasure m)]
      f ∘ polyPolar m :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_polyPolar_restrict hm hD)

/-- **`Π_{(k)}` on `L₂(Ω_D; V)`** ([DSS92, II.2.3.1, p. 235]): the fibrewise projection onto
`M_{(k)}` in polar coordinates. -/
def polyDomainMonogenicProjection (hm : ∀ j, 0 < m j) (hD : MeasurableSet D) (k : Fin N → ℕ)
    (f : PolyDomainL2 m D) : PolyDomainL2 m D :=
  (polyDomainPolarL2 hm hD).symm
    ((polyFibreMonogenicL2 (polyDomainRadiusMeasure m D) m k).starProjection
      (polyDomainPolarL2 hm hD f))

/-- **`P^σ_{(k)}` on `L₂(Ω_D; V)`**: the fibrewise projection onto `M^σ_{(k)}`. -/
def polyDomainPieceProjection (hm : ∀ j, 0 < m j) (hD : MeasurableSet D) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (f : PolyDomainL2 m D) : PolyDomainL2 m D :=
  (polyDomainPolarL2 hm hD).symm
    ((polyFibrePieceL2 (polyDomainRadiusMeasure m D) m σ k).starProjection
      (polyDomainPolarL2 hm hD f))

/-- In polar coordinates `Π_{(k)}` is the projection onto the functions with fibres in
`M_{(k)}`, which acts fibrewise (`ae_l2Fibre_starProjection_polyFibreMonogenicL2`). -/
theorem polyDomainPolarL2_polyDomainMonogenicProjection (hm : ∀ j, 0 < m j)
    (hD : MeasurableSet D) (k : Fin N → ℕ) (f : PolyDomainL2 m D) :
    polyDomainPolarL2 hm hD (polyDomainMonogenicProjection hm hD k f) =
      (polyFibreMonogenicL2 (polyDomainRadiusMeasure m D) m k).starProjection
        (polyDomainPolarL2 hm hD f) :=
  LinearIsometryEquiv.apply_symm_apply _ _

/-- **The Lemma of II.2.3.1** ([DSS92, II.2.3.1, Lemma, p. 235]), `m_j ≥ 1`: every
`f ∈ L₂(Ω_D; V)` is `f = ∑_{(k)} Π_{(k)} f`, convergent in `L₂(Ω_D; V)`. -/
theorem hasSum_polyDomainMonogenicProjection (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    (f : PolyDomainL2 m D) :
    HasSum (fun k => polyDomainMonogenicProjection hm hD k f) f := by
  have h := (hasSum_polyFibreMonogenicProjection hm (polyDomainPolarL2 hm hD f)).map
    (polyDomainPolarL2 hm hD).symm (polyDomainPolarL2 hm hD).symm.continuous
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

/-- **`Π_{(k)} f ⊥ Π_{(l)} g` for `(k) ≠ (l)`** ([DSS92, II.2.3.1, p. 235]), `m_j ≥ 1`. -/
theorem inner_polyDomainMonogenicProjection_eq_zero (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    {k l : Fin N → ℕ} (hkl : k ≠ l) (f g : PolyDomainL2 m D) :
    ⟪polyDomainMonogenicProjection hm hD k f, polyDomainMonogenicProjection hm hD l g⟫ = 0 := by
  rw [← (polyDomainPolarL2 hm hD).inner_map_map,
    polyDomainPolarL2_polyDomainMonogenicProjection,
    polyDomainPolarL2_polyDomainMonogenicProjection]
  exact inner_polyFibreMonogenicProjection_eq_zero hm hkl _ _

/-- **Parseval on `Ω_D`**: `‖f‖² = ∑_{(k)} ‖Π_{(k)} f‖²`, `m_j ≥ 1`. -/
theorem hasSum_norm_sq_polyDomainMonogenicProjection (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    (f : PolyDomainL2 m D) :
    HasSum (fun k => ‖polyDomainMonogenicProjection hm hD k f‖ ^ 2) (‖f‖ ^ 2) := by
  have h := hasSum_norm_sq_polyFibreMonogenicProjection hm (polyDomainPolarL2 hm hD f)
  simp only [← polyDomainPolarL2_polyDomainMonogenicProjection hm hD,
    LinearIsometryEquiv.norm_map] at h
  exact h

/-- **(2.4) on `Ω_D`** ([DSS92, II.2.3.2, (2.4), p. 236]), `m_j ≥ 1`:
`Π_{(k)} f = ∑_σ P^σ_{(k)} f`. -/
theorem polyDomainMonogenicProjection_eq_sum (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    (k : Fin N → ℕ) (f : PolyDomainL2 m D) :
    polyDomainMonogenicProjection hm hD k f = ∑ σ, polyDomainPieceProjection hm hD σ k f := by
  simp only [polyDomainMonogenicProjection, polyDomainPieceProjection,
    starProjection_polyFibreMonogenicL2_eq_sum hm, map_sum]

/-- `f`, read as a Clifford-valued function on `Ω_D`. -/
def polyDomainClifford (f : PolyDomainL2 m D) (x : EuclideanPoint (polyDim m)) :
    EuclideanCliffordAlgebra (polyDim m) :=
  (euclideanCliffordCoordinateEquiv (polyDim m)).symm
    ((cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (f x))

/-- **(2.4)–(2.5) on `Ω_D`** ([DSS92, II.2.3.2, (2.4)–(2.5), p. 236]), `m_j ≥ 1`,
`2k_j + m_j − 2 ≠ 0`: for almost every `r ∈ Ω̃` and almost every `ω ∈ S`,
`Π_{(k)} f(r_1ω_1, …, r_Nω_N) = ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(r_1η_1, …, r_Nη_N) dΣ(η)`. -/
theorem polyDomainMonogenicProjection_polyPolar_ae_eq (hm : ∀ j, 0 < m j)
    (hD : MeasurableSet D) {k : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0)
    (f : PolyDomainL2 m D) :
    ∀ᵐ r ∂polyDomainRadiusMeasure m D, ∀ᵐ ω ∂polySphereMeasure m,
      polyDomainMonogenicProjection hm hD k f (polyPolar m (r, ω)) =
        cliffordCoordinatesEuclideanEquiv (polyDim m)
          (euclideanCliffordCoordinateEquiv (polyDim m)
            (∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
              polySphereMonogenicKernel m k ω η *
                (cliffordConj (polySphereSign m σ η) *
                  polyDomainClifford f (polyPolar m (r, η))))) := by
  have hP := polyDomainPolarL2_ae_eq hm hD (polyDomainMonogenicProjection hm hD k f)
  rw [polyDomainPolarL2_polyDomainMonogenicProjection] at hP
  have hF : ∀ᵐ z ∂(polyDomainRadiusMeasure m D).prod (polySphereMeasure m),
      polyFibreClifford (polyDomainPolarL2 hm hD f) z = polyDomainClifford f (polyPolar m z) := by
    filter_upwards [polyDomainPolarL2_ae_eq hm hD f] with z hz
    simp only [polyFibreClifford, polyDomainClifford, hz, Function.comp_apply]
  filter_upwards [Measure.ae_ae_of_ae_prod hP, Measure.ae_ae_of_ae_prod hF,
    polyFibreMonogenicProjection_ae_eq hm hc (polyDomainPolarL2 hm hD f)] with r h₁ h₂ h₃
  filter_upwards [h₁, h₃] with ω e₁ e₃
  rw [← Function.comp_apply (f := polyDomainMonogenicProjection hm hD k f), ← e₁, e₃]
  have hσ : ∀ σ, cliffordCoordIntegral (polySphereMeasure m) (fun η =>
      polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) *
        polyFibreClifford (polyDomainPolarL2 hm hD f) (r, η))) =
      cliffordCoordIntegral (polySphereMeasure m) (fun η => polySphereMonogenicKernel m k ω η *
        (cliffordConj (polySphereSign m σ η) * polyDomainClifford f (polyPolar m (r, η)))) :=
    fun σ => cliffordCoordIntegral_congr_ae (h₂.mono fun η hη => by simp only [hη])
  simp only [hσ]

end CliffordAnalysis

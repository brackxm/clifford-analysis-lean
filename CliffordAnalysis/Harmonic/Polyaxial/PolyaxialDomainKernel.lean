/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolyaxialDomainCommutation
public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereRadialDerivative

/-!
# The integral form of `Π_{(k)}` on `Ω̃ × S` and on `Ω_D`, jointly almost everywhere

[DSS92, II.2.3.1, p. 235]: "using the definition of `Π_{(k)}` in `L₂(S; V)` given in (2.2) and the
integral representation of the projection operators involved, we obtain that `Π_{(k)} f` is
measurable in `Ω̃ × S`". `Harmonic/Polyaxial/PolySphereFibreL2.lean` gives (2.5) for almost every radius
and then almost every `ω`; this file makes it a statement almost everywhere on `Ω̃ × S` and
on `Ω_D`:

* `cliffordCoordIntegral_mul_polySphereL2Clifford_eq_sum` — for a separable kernel
  `G(ω, η) = ∑ᵢ wᵢ(η) bᵢ(ω)`, `∫_S G(ω, η) f(η) dΣ(η) = ∑ᵢ bᵢ(ω) ∫_S wᵢ f dΣ`.
* `polyFibreKernel`, `exists_polyFibreKernel_ae_eq` — **measurability on `X × S`**: by
  separability the integral form `(x, ω) ↦ ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(x, η) dΣ(η)` agrees,
  for almost every `x` and every `ω`, with `∑ᵢ bᵢ(ω) ∫_S wᵢ(η) f(x, η) dΣ(η)`, measurable on
  `X × S`.
* `polyFibreMonogenicProjection_ae_eq_prod` — **(2.4)–(2.5) on `X × S`**:
  `Π_{(k)} f(x, ω) = ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(x, η) dΣ(η)` for `μ ⊗ Σ`-almost every
  `(x, ω)`.
* `polyDomainMonogenicProjection_ae_eq_kernel` — **(2.4)–(2.5) on `Ω_D`**: for almost every
  `x ∈ Ω_D` with polar coordinates `(r, ω)`,
  `Π_{(k)} f(x) = ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(r_1η_1, …, r_Nη_N) dΣ(η)`.
* `starProjection_polySphereMonogenicL2_blockAngular` — **(iii) on polynomials**:
  `Π_{(k)}(Γ_{ω_j} P)|_S = Γ_{ω_j}(Π_{(k)} P)|_S` in `L₂(S; V)`, from
  `polyaxialProjection_blockAngular`.

## Deviations from the source

As in `Harmonic/Polyaxial/PolySphereFibreL2.lean`: `V = Cl_{0,m}`, `m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`. The
source's (iii) on `L₂(Ω; V) ∩ C(Ω; V)` is stated here on restrictions of polynomials only:
`Γ_{ω_j}` is a differential operator, not defined on `L₂(S; V)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- **A separable kernel against an `L₂` class**: for `G(ω, η) = ∑ᵢ wᵢ(η) bᵢ(ω)`,
`∫_S G(ω, η) f(η) dΣ(η) = ∑ᵢ bᵢ(ω) ∫_S wᵢ(η) f(η) dΣ(η)`. -/
theorem cliffordCoordIntegral_mul_polySphereL2Clifford_eq_sum {ι : Type*} [Fintype ι]
    {w : ι → PolySphere m → ℝ} {b : ι → PolySphere m → EuclideanCliffordAlgebra (polyDim m)}
    (hw : ∀ i, Continuous (w i))
    {G : PolySphere m → PolySphere m → EuclideanCliffordAlgebra (polyDim m)}
    (hGe : ∀ ω η, G ω η = ∑ i, w i η • b i ω) (ω : PolySphere m) (f : PolySphereL2 m) :
    cliffordCoordIntegral (polySphereMeasure m) (fun η => G ω η * polySphereL2Clifford f η) =
      ∑ i, b i ω * (euclideanCliffordCoordinateEquiv (polyDim m)).symm
        (∫ η, w i η • (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (f η)
          ∂polySphereMeasure m) := by
  have hfun : (fun η => G ω η * polySphereL2Clifford f η) = fun η => ∑ i,
      b i ω * (w i η • polySphereL2Clifford f η) := by
    funext η
    rw [hGe, Finset.sum_mul]
    simp only [smul_mul_assoc, mul_smul_comm]
  rw [hfun, cliffordCoordIntegral_finset_sum
    (F := fun i η => b i ω * (w i η • polySphereL2Clifford f η)) _
    fun i _ => integrable_coord_linearMap
    (LinearMap.mulLeft ℝ (b i ω)) (integrable_coord_smul_polySphereL2Clifford (hw i) f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordCoordIntegral_mul_left _ (integrable_coord_smul_polySphereL2Clifford (hw i) f),
    cliffordCoordIntegral]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp [coord_polySphereL2Clifford]

section Fibre

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- The integral form `∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(x, η) dΣ(η)` on `X × S`, in Euclidean
coordinates. -/
def polyFibreKernel (k : Fin N → ℕ) (F : PolyFibreL2 μ m) (z : X × PolySphere m) :
    EuclideanSpace ℝ (Finset (Fin (polyDim m))) :=
  cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m)
    (∑ σ, polySphereSign m σ z.2 * cliffordCoordIntegral (polySphereMeasure m) fun η =>
      polySphereMonogenicKernel m k z.2 η *
        (cliffordConj (polySphereSign m σ η) * polyFibreClifford F (z.1, η))))

/-- **The integral form is measurable on `X × S`** ([DSS92, II.2.3.1, p. 235]): with
`∑_σ ω^σ K_{(k)}(ω, η) η̄^σ = ∑ᵢ wᵢ(η) bᵢ(ω)`, it agrees for almost every `x` and every `ω` with
`∑ᵢ bᵢ(ω) ∫_S wᵢ(η) f(x, η) dΣ(η)`, a finite sum of continuous functions of `ω` times
measurable functions of `x`. -/
theorem exists_polyFibreKernel_ae_eq (k : Fin N → ℕ) (F : PolyFibreL2 μ m) :
    ∃ g : X × PolySphere m → EuclideanSpace ℝ (Finset (Fin (polyDim m))),
      AEStronglyMeasurable g (μ.prod (polySphereMeasure m)) ∧
        ∀ᵐ x ∂μ, ∀ ω, polyFibreKernel k F (x, ω) = g (x, ω) := by
  obtain ⟨ι, _, w, b, hw, hb, hGe⟩ := isSeparableKernel_sum (X := PolySphere m)
    (Y := PolySphere m) Finset.univ fun σ => isSeparableKernel_polySphereSignKernel (m := m) k σ
  have hc : ∀ i, AEStronglyMeasurable (fun x => ∫ η, w i η •
      (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (F (x, η)) ∂polySphereMeasure m) μ :=
    fun i => ((hw i).aestronglyMeasurable.comp_snd.smul
      ((cliffordCoordinatesEuclideanEquiv (polyDim m)).symm.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable F))).integral_prod_right'
  have hcont : ∀ i, Continuous fun p : PolySphere m × EuclideanCliffordCoordinates (polyDim m) =>
      euclideanCliffordCoordinateEquiv (polyDim m)
        (b i p.1 * (euclideanCliffordCoordinateEquiv (polyDim m)).symm p.2) := fun i =>
    continuous_coord_mul ((hb i).comp continuous_fst) (by
      simp only [LinearEquiv.apply_symm_apply]
      exact continuous_snd)
  have hterm : ∀ i, AEStronglyMeasurable (fun z : X × PolySphere m =>
      euclideanCliffordCoordinateEquiv (polyDim m) (b i z.2 *
        (euclideanCliffordCoordinateEquiv (polyDim m)).symm (∫ η, w i η •
          (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (F (z.1, η))
            ∂polySphereMeasure m))) (μ.prod (polySphereMeasure m)) := fun i =>
    Continuous.comp_aestronglyMeasurable₂ (g := fun (ω : PolySphere m)
      (v : EuclideanCliffordCoordinates (polyDim m)) => euclideanCliffordCoordinateEquiv (polyDim m)
        (b i ω * (euclideanCliffordCoordinateEquiv (polyDim m)).symm v))
      (f := fun z : X × PolySphere m => z.2) (hcont i)
      (measurable_snd.aestronglyMeasurable) (hc i).comp_fst
  refine ⟨fun z => cliffordCoordinatesEuclideanEquiv (polyDim m)
    (∑ i, euclideanCliffordCoordinateEquiv (polyDim m) (b i z.2 *
      (euclideanCliffordCoordinateEquiv (polyDim m)).symm (∫ η, w i η •
        (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (F (z.1, η))
          ∂polySphereMeasure m))), ?_, ?_⟩
  · exact (cliffordCoordinatesEuclideanEquiv (polyDim m)).continuous.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => hterm i)
  · filter_upwards [ae_polySphereL2Clifford_l2Fibre F, ae_l2Fibre_ae_eq F] with x h₁ h₂ ω
    simp only [polyFibreKernel]
    have hσ : ∀ σ, cliffordCoordIntegral (polySphereMeasure m) (fun η =>
        polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) *
          polyFibreClifford F (x, η))) =
        cliffordCoordIntegral (polySphereMeasure m) (fun η => polySphereMonogenicKernel m k ω η *
          (cliffordConj (polySphereSign m σ η) * polySphereL2Clifford (l2Fibre F x) η)) :=
      fun σ => cliffordCoordIntegral_congr_ae (h₁.mono fun η hη => by simp only [hη])
    simp only [hσ]
    rw [← cliffordCoordIntegral_sum_polySphereSignKernel_mul k
      (fun g hg => integrable_coord_mul_polySphereL2Clifford hg (l2Fibre F x)) ω,
      cliffordCoordIntegral_mul_polySphereL2Clifford_eq_sum hw (G := fun ω η => ∑ σ ∈ Finset.univ,
        polySphereSign m σ ω *
          (polySphereMonogenicKernel m k ω η * cliffordConj (polySphereSign m σ η))) hGe ω]
    rw [map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have hint : ∫ η, w i η • (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm
        (l2Fibre F x η) ∂polySphereMeasure m = ∫ η, w i η •
          (cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (F (x, η))
            ∂polySphereMeasure m := by
      refine integral_congr_ae ?_
      filter_upwards [h₂] with η hη
      rw [hη]
    rw [hint]

/-- **(2.4)–(2.5) on `X × S`, jointly** ([DSS92, II.2.3.1, p. 235; II.2.3.2, (2.4)–(2.5),
p. 236]), `m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`: `Π_{(k)} f(x, ω) =
∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(x, η) dΣ(η)` for `μ ⊗ Σ`-almost every `(x, ω)`. -/
theorem polyFibreMonogenicProjection_ae_eq_prod (hm : ∀ j, 0 < m j) {k : Fin N → ℕ}
    (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (F : PolyFibreL2 μ m) :
    ((polyFibreMonogenicL2 μ m k).starProjection F : X × PolySphere m → _)
      =ᵐ[μ.prod (polySphereMeasure m)] polyFibreKernel k F := by
  obtain ⟨g, hg, hgood⟩ := exists_polyFibreKernel_ae_eq k F
  have hP : ((polyFibreMonogenicL2 μ m k).starProjection F : X × PolySphere m → _)
      =ᵐ[μ.prod (polySphereMeasure m)] g := by
    refine ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable _) hg ?_
    filter_upwards [polyFibreMonogenicProjection_ae_eq hm hc F, hgood] with x h₁ h₂
    filter_upwards [h₁] with ω e
    rw [e, ← h₂ ω]
    rfl
  filter_upwards [hP, Measure.quasiMeasurePreserving_fst.ae hgood] with z e₁ e₂
  rw [e₁, ← e₂ z.2]

end Fibre

/-! ## On `Ω_D` -/

variable {D : Set (Fin N → ℝ)}

/-- **(2.4)–(2.5) on `Ω_D`** ([DSS92, II.2.3.2, (2.4)–(2.5), p. 236]), `m_j ≥ 1`,
`2k_j + m_j − 2 ≠ 0`: for almost every `x ∈ Ω_D`, with polar coordinates `(r, ω)`,
`Π_{(k)} f(x) = ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(r_1η_1, …, r_Nη_N) dΣ(η)`. -/
theorem polyDomainMonogenicProjection_ae_eq_kernel (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    {k : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (f : PolyDomainL2 m D) :
    (polyDomainMonogenicProjection hm hD k f : EuclideanPoint (polyDim m) → _)
      =ᵐ[volume.restrict (polyDomain m D)] fun x =>
        cliffordCoordinatesEuclideanEquiv (polyDim m)
          (euclideanCliffordCoordinateEquiv (polyDim m)
            (∑ σ, polySphereSign m σ (polyPolarInv m (polyPolarBase hm) x).2 *
              cliffordCoordIntegral (polySphereMeasure m) fun η =>
                polySphereMonogenicKernel m k (polyPolarInv m (polyPolarBase hm) x).2 η *
                  (cliffordConj (polySphereSign m σ η) *
                    polyDomainClifford f
                      (polyPolar m ((polyPolarInv m (polyPolarBase hm) x).1, η))))) := by
  refine ae_eq_of_comp_polyPolar hm hD ?_
  have hF : ∀ᵐ z ∂(polyDomainRadiusMeasure m D).prod (polySphereMeasure m),
      polyFibreClifford (polyDomainPolarL2 hm hD f) z = polyDomainClifford f (polyPolar m z) := by
    filter_upwards [polyDomainPolarL2_ae_eq hm hD f] with z hz
    simp only [polyFibreClifford, polyDomainClifford, hz, Function.comp_apply]
  have hF' := Measure.ae_ae_of_ae_prod hF
  filter_upwards [polyDomainPolarL2_ae_eq hm hD (polyDomainMonogenicProjection hm hD k f),
    polyFibreMonogenicProjection_ae_eq_prod hm hc (polyDomainPolarL2 hm hD f),
    Measure.quasiMeasurePreserving_fst.ae hF'] with z h₁ h₂ h₃
  rw [polyDomainPolarL2_polyDomainMonogenicProjection] at h₁
  rw [← h₁, h₂]
  simp only [Function.comp_apply, polyPolarInv_polyPolar, polyFibreKernel]
  have hσ : ∀ σ, cliffordCoordIntegral (polySphereMeasure m) (fun η =>
      polySphereMonogenicKernel m k z.2 η * (cliffordConj (polySphereSign m σ η) *
        polyFibreClifford (polyDomainPolarL2 hm hD f) (z.1, η))) =
      cliffordCoordIntegral (polySphereMeasure m) (fun η => polySphereMonogenicKernel m k z.2 η *
        (cliffordConj (polySphereSign m σ η) * polyDomainClifford f (polyPolar m (z.1, η)))) :=
    fun σ => cliffordCoordIntegral_congr_ae (h₃.mono fun η hη => by simp only [hη])
  simp only [hσ]

/-! ## `(iii)` on restrictions of polynomials -/

/-- **(iii) on polynomials** ([DSS92, II.2.3.2, Lemma (iii), p. 236]), `m_j ≥ 1`:
`Π_{(k)} (Γ_{ω_j} P)|_S = (Γ_{ω_j} Π_{(k)} P)|_S` in `L₂(S; V)`, from
`polyaxialProjection_blockAngular`. -/
theorem starProjection_polySphereMonogenicL2_blockAngular (hm : ∀ j, 0 < m j) (k : Fin N → ℕ)
    (j : Fin N) (P : CliffordPolynomial (polyDim m)) :
    (polySphereMonogenicL2 m k).starProjection
        (polySphereRestrictL2 m (blockAngular (polyBlock m j) P)) =
      polySphereRestrictL2 m (blockAngular (polyBlock m j)
        (polyaxialProjection (polyBlock m) k P)) := by
  rw [starProjection_polySphereRestrictL2 hm,
    polyaxialProjection_blockAngular (polyBlock_disjoint m) (polyBlock_nonempty hm)]

end CliffordAnalysis

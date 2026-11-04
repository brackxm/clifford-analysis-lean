/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolyaxialDomainL2
public import ClassicalAnalysis.FibreCommutation

/-!
# Commutation relations for `Π_{(k)}` on `L₂(Ω_D; V)`

[DSS92, II.2.3.2, Lemma, pp. 236–237] states that on `L₂(Ω; V) ∩ C(Ω; V)` the projections
`Π_{(k)}` commute with `∂_{r_j}` (i), with `R_j : f ↦ r_j f` (ii), with `Γ_{ω_j}` (iii) and with
`Ω_j : f ↦ ω_j f` (iv). This file proves (ii) and (iv) on all of `L₂(Ω_D; V)`
(`Harmonic/Polyaxial/PolyaxialDomainL2.lean`).

* `starProjection_polySphereMonogenicL2_polySphereVecL2` — **(iv) on `S`**: `Ω_j f = ω_j f` is a
  continuous operator on `L₂(S; V)` (`polySphereVecL2`) commuting with `Π_{(k)}`; on
  restrictions of polynomials this is `[Π_{(k)}, x_j] = 0` (`polyaxialProjection_blockPosition`),
  and the restrictions are dense.
* `polyDomainVecL2`, `polyDomainVecL2_ae_eq`, `polyDomainMonogenicProjection_polyDomainVecL2` —
  **(iv) on `Ω_D`**: `Ω_j f(x) = ω_j(x) f(x)`, `ω_j(x) = x_j/|x_j|` the angular coordinate of the
  block `j` (`polyPolarInv`), commutes with `Π_{(k)}`.
* `polyDomainMonogenicProjection_ae_eq_smul`, `polyDomainMonogenicProjection_ae_eq_radius_smul` —
  **(ii) on `Ω_D`**: if `f` and `g = φ(r_1, …, r_N) f` are in `L₂(Ω_D; V)`, `φ` measurable, then
  `Π_{(k)} g = φ(r_1, …, r_N) Π_{(k)} f`; in particular `[Π_{(k)}, R_j] = 0` wherever `r_j f` is
  square integrable.
* `ae_polyPolar_polyPolarInv`, `ae_eq_of_comp_polyPolar` — almost every `x ∈ Ω_D` is
  `(r_1ω_1, …, r_Nω_N)` for its polar coordinates, so equalities on `Ω̃ × S` descend to `Ω_D`.

## Deviations from the source

`V = Cl_{0,m}`, `m_j ≥ 1`. The source proves (i)–(ii) "immediately from the integral
representation" and (iii)–(iv) on the sphere; here (ii) and (iv) are proved through the fibre
identity `(Π_{(k)} f)(r, ·) = Π_{(k)}(f(r, ·))` of `ClassicalAnalysis/FibreCommutation.lean`, and (iv) on
the sphere by density from the polynomial statement. (ii) is stated for any measurable radial
multiplier, `R_j` being unbounded on `L₂`. Not here: (i), which needs differentiability in the
radii, and (iii), `Γ_{ω_j}` being a differential operator on the sphere; both are proved on
polynomials in `Spherical/Polyaxial/PolyaxialProjection.lean` (`polyaxialProjection_blockEuler`,
`polyaxialProjection_blockAngular`); (i) for `C¹` data is
`Harmonic/Polyaxial/PolyaxialDomainRadialDerivative.lean` and (iii) for `C¹` functions on each product of
spheres `Harmonic/Polyaxial/PolySphereAngularProjection.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-! ## Left multiplication by a vector in coordinates -/

section VecMul

variable {M : ℕ}

/-- Left multiplication by `a ∈ Cl_{0,M}` on the Euclidean coordinates. -/
def cliffordLeftCLM (a : EuclideanCliffordAlgebra M) :
    EuclideanSpace ℝ (Finset (Fin M)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin M)) :=
  LinearMap.toContinuousLinearMap ((cliffordCoordinatesEuclideanEquiv M).toLinearEquiv.toLinearMap
    ∘ₗ (euclideanCliffordCoordinateEquiv M).toLinearMap ∘ₗ LinearMap.mulLeft ℝ a ∘ₗ
    (euclideanCliffordCoordinateEquiv M).symm.toLinearMap ∘ₗ
    (cliffordCoordinatesEuclideanEquiv M).toLinearEquiv.symm.toLinearMap)

theorem cliffordLeftCLM_apply (a : EuclideanCliffordAlgebra M)
    (v : EuclideanSpace ℝ (Finset (Fin M))) :
    cliffordLeftCLM a v = cliffordCoordinatesEuclideanEquiv M (euclideanCliffordCoordinateEquiv M
      (a * (euclideanCliffordCoordinateEquiv M).symm
        ((cliffordCoordinatesEuclideanEquiv M).symm v))) :=
  rfl

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}

/-- **Left multiplication by the vector `v(z) = ∑_{i ∈ S} c_i(z) e_i`** on `L₂(ρ; Cl_{0,M})`,
for bounded measurable `c_i`. -/
def lpVecMul (S : Finset (Fin M)) {c : Fin M → Z → ℝ} (hc : ∀ i, AEStronglyMeasurable (c i) ρ)
    {C : ℝ} (hC : ∀ i z, |c i z| ≤ C) :
    Lp (EuclideanSpace ℝ (Finset (Fin M))) 2 ρ →L[ℝ] Lp (EuclideanSpace ℝ (Finset (Fin M))) 2 ρ :=
  ∑ i ∈ S, (lpMulReal (hc i) (hC i)).comp
    ((cliffordLeftCLM (euclideanCliffordGenerator i)).compLpL 2 ρ)

/-- `lpVecMul` is the pointwise left multiplication by `v(z) = ∑_{i ∈ S} c_i(z) e_i`. -/
theorem lpVecMul_ae_eq (S : Finset (Fin M)) {c : Fin M → Z → ℝ}
    (hc : ∀ i, AEStronglyMeasurable (c i) ρ) {C : ℝ} (hC : ∀ i z, |c i z| ≤ C)
    (H : Lp (EuclideanSpace ℝ (Finset (Fin M))) 2 ρ) :
    lpVecMul S hc hC H =ᵐ[ρ] fun z =>
      cliffordLeftCLM (∑ i ∈ S, c i z • euclideanCliffordGenerator i) (H z) := by
  have h₂ : ∀ᵐ z ∂ρ, ∀ i, lpMulReal (hc i) (hC i)
      ((cliffordLeftCLM (euclideanCliffordGenerator i)).compLpL 2 ρ H) z =
        c i z • cliffordLeftCLM (euclideanCliffordGenerator i) (H z) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [lpMulReal_ae_eq (hc i) (hC i)
      ((cliffordLeftCLM (euclideanCliffordGenerator i)).compLpL 2 ρ H),
      (cliffordLeftCLM (euclideanCliffordGenerator i)).coeFn_compLpL (μ := ρ) (p := 2) H]
      with z e₁ e₂
    rw [e₁, e₂]
  filter_upwards [Lp.coeFn_fun_finsetSum S fun i => (lpMulReal (hc i) (hC i)).comp
    ((cliffordLeftCLM (euclideanCliffordGenerator i)).compLpL 2 ρ) H, h₂] with z h₁ h₂
  simp only [lpVecMul, FunLike.coe_sum, Finset.sum_apply] at h₁ ⊢
  rw [h₁]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, h₂, cliffordLeftCLM_apply,
    Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]

/-- `lpVecMul` by a vector depending on `y` only acts fibrewise on `L₂(μ × ν; Cl_{0,M})`. -/
theorem ae_l2Fibre_lpVecMul_snd (S : Finset (Fin M)) {c : Fin M → Y → ℝ}
    (hc : ∀ i, AEStronglyMeasurable (c i) ν) {C : ℝ} (hC : ∀ i y, |c i y| ≤ C)
    (F : Lp (EuclideanSpace ℝ (Finset (Fin M))) 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, l2Fibre (lpVecMul (c := fun i (z : X × Y) => c i z.2) S (fun i => (hc i).comp_snd)
      (fun i z => hC i z.2) F) x = lpVecMul S hc hC (l2Fibre F x) := by
  have h₂ : ∀ᵐ x ∂μ, ∀ i, l2Fibre (lpMulReal (c := fun z : X × Y => c i z.2) (hc i).comp_snd
      (fun z => hC i z.2) ((cliffordLeftCLM (euclideanCliffordGenerator i)).compLpL 2 (μ.prod ν)
        F)) x = lpMulReal (hc i) (hC i)
          (l2Fibre ((cliffordLeftCLM (euclideanCliffordGenerator i)).compLpL 2 (μ.prod ν) F) x) :=
    ae_all_iff.2 fun i => ae_l2Fibre_lpMulReal_snd (hc i) (hC i) _
  have h₃ : ∀ᵐ x ∂μ, ∀ i, l2Fibre ((cliffordLeftCLM (euclideanCliffordGenerator i)).compLpL 2
      (μ.prod ν) F) x = (cliffordLeftCLM (euclideanCliffordGenerator i)).compLpL 2 ν
        (l2Fibre F x) :=
    ae_all_iff.2 fun i => ae_l2Fibre_compLpL _ F
  filter_upwards [ae_l2Fibre_sum S fun i => (lpMulReal (c := fun z : X × Y => c i z.2)
    (hc i).comp_snd (fun z => hC i z.2)).comp
      ((cliffordLeftCLM (euclideanCliffordGenerator i)).compLpL 2 (μ.prod ν)) F, h₂, h₃]
    with x h₁ h₂ h₃
  simp only [lpVecMul, FunLike.coe_sum, Finset.sum_apply] at h₁ ⊢
  rw [h₁]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, h₂, h₃]

end VecMul

/-! ## `Ω_j` on `L₂(S; V)` -/

/-- The coordinates of `S` are bounded by `C_S = ∑ᵢ ‖ωᵢ‖_∞`. -/
theorem abs_polySpherePoint_le (i : Fin (polyDim m)) (ω : PolySphere m) :
    |polySpherePoint m ω i| ≤ ∑ i', ‖polySphereCoordinate m i'‖ :=
  ((polySphereCoordinate m i).norm_coe_le_norm ω).trans
    (Finset.single_le_sum (f := fun i' => ‖polySphereCoordinate m i'‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

theorem aestronglyMeasurable_polySpherePoint {ρ : Measure (PolySphere m)}
    (i : Fin (polyDim m)) : AEStronglyMeasurable (fun ω => polySpherePoint m ω i) ρ :=
  ((continuous_apply i).comp (continuous_polySpherePoint m)).aestronglyMeasurable

variable (m) in
/-- **`Ω_j : f ↦ ω_j f` on `L₂(S; V)`** ([DSS92, II.2.3.2, p. 236]). -/
def polySphereVecL2 (j : Fin N) : PolySphereL2 m →L[ℝ] PolySphereL2 m :=
  lpVecMul (polyBlock m j) (c := fun i ω => polySpherePoint m ω i)
    aestronglyMeasurable_polySpherePoint abs_polySpherePoint_le

/-- `Ω_j f(ω) = ω_j f(ω)` almost everywhere. -/
theorem polySphereVecL2_ae_eq (j : Fin N) (f : PolySphereL2 m) :
    polySphereVecL2 m j f =ᵐ[polySphereMeasure m] fun ω =>
      cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m)
        (polySphereVec m j ω * polySphereL2Clifford f ω)) :=
  lpVecMul_ae_eq _ _ _ f

/-- On restrictions of polynomials, `Ω_j (P|_S) = (x_j P)|_S`. -/
theorem polySphereVecL2_polySphereRestrictL2 (j : Fin N) (P : CliffordPolynomial (polyDim m)) :
    polySphereVecL2 m j (polySphereRestrictL2 m P) =
      polySphereRestrictL2 m (blockPosition (polyBlock m j) P) := by
  refine Lp.ext ?_
  change _ =ᵐ[_] (polySphereContinuousL2 m (polySphereRestrictCoord m _) : _ → _)
  filter_upwards [polySphereVecL2_ae_eq j (polySphereRestrictL2 m P),
    polySphereL2Clifford_polySphereRestrictL2 P,
    polySphereContinuousL2_ae_eq (polySphereRestrictCoord m (blockPosition (polyBlock m j) P))]
    with ω h₁ h₂ h₃
  rw [h₁, h₃, h₂, polySphereRestrictCoord_apply, polySphereRestrict_blockPosition]

/-- **(iv) on `S`** ([DSS92, II.2.3.2, Lemma (iv), p. 237]), `m_j ≥ 1`: `Π_{(k)} Ω_j = Ω_j Π_{(k)}`
on `L₂(S; V)`. On polynomials this is `[Π_{(k)}, x_j] = 0`
(`polyaxialProjection_blockPosition`); the restrictions of polynomials are dense. -/
theorem starProjection_polySphereMonogenicL2_polySphereVecL2 (hm : ∀ j, 0 < m j)
    (k : Fin N → ℕ) (j : Fin N) (f : PolySphereL2 m) :
    (polySphereMonogenicL2 m k).starProjection (polySphereVecL2 m j f) =
      polySphereVecL2 m j ((polySphereMonogenicL2 m k).starProjection f) := by
  have hP : ∀ P, (polySphereMonogenicL2 m k).starProjection
      (polySphereVecL2 m j (polySphereRestrictL2 m P)) =
      polySphereVecL2 m j ((polySphereMonogenicL2 m k).starProjection
        (polySphereRestrictL2 m P)) := by
    intro P
    rw [polySphereVecL2_polySphereRestrictL2, starProjection_polySphereRestrictL2 hm,
      starProjection_polySphereRestrictL2 hm, polySphereVecL2_polySphereRestrictL2,
      polyaxialProjection_blockPosition (polyBlock_disjoint m) (polyBlock_nonempty hm)]
  have h := denseRange_polySphereRestrictL2.equalizer
    ((polySphereMonogenicL2 m k).starProjection.comp (polySphereVecL2 m j)).continuous
    ((polySphereVecL2 m j).comp (polySphereMonogenicL2 m k).starProjection).continuous
    (funext hP)
  exact congrFun h f

/-! ## `Ω_j` on `L₂(μ × Σ; V)` -/

section Fibre

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

variable (μ m) in
/-- `Ω_j` on `L₂(μ × Σ; V)`: left multiplication by `ω_j`, `ω` the second coordinate. -/
def polyFibreVecL2 (j : Fin N) : PolyFibreL2 μ m →L[ℝ] PolyFibreL2 μ m :=
  lpVecMul (c := fun i (z : X × PolySphere m) => polySpherePoint m z.2 i) (polyBlock m j)
    (fun i => (aestronglyMeasurable_polySpherePoint i).comp_snd)
    (fun i z => abs_polySpherePoint_le i z.2)

omit [SFinite μ] in
theorem polyFibreVecL2_ae_eq (j : Fin N) (F : PolyFibreL2 μ m) :
    polyFibreVecL2 m μ j F =ᵐ[μ.prod (polySphereMeasure m)] fun z =>
      cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m)
        (polySphereVec m j z.2 * polyFibreClifford F z)) :=
  lpVecMul_ae_eq _ _ _ F

/-- **(iv) on `X × S`**, `m_j ≥ 1`: `Π_{(k)} Ω_j = Ω_j Π_{(k)}`, fibre by fibre. -/
theorem starProjection_polyFibreMonogenicL2_polyFibreVecL2 (hm : ∀ j, 0 < m j) (k : Fin N → ℕ)
    (j : Fin N) (F : PolyFibreL2 μ m) :
    (polyFibreMonogenicL2 μ m k).starProjection (polyFibreVecL2 m μ j F) =
      polyFibreVecL2 m μ j ((polyFibreMonogenicL2 μ m k).starProjection F) :=
  starProjection_fibreLift_comm _ (T := polySphereVecL2 m j)
    (fun F => ae_l2Fibre_lpVecMul_snd (polyBlock m j) aestronglyMeasurable_polySpherePoint
      abs_polySpherePoint_le F)
    (fun f => (starProjection_polySphereMonogenicL2_polySphereVecL2 hm k j f).symm) F

end Fibre

/-! ## Back to `Ω_D` -/

variable {D : Set (Fin N → ℝ)}

/-- A base point of `(0, ∞)ᴺ × S`, the value of the inverse polar map on the block axes. -/
def polyPolarBase (hm : ∀ j, 0 < m j) : (Fin N → Ioi (0 : ℝ)) × PolySphere m :=
  (nonempty_polyPolarDomain hm).some

/-- **Almost every `x ∈ Ω_D` is `(r_1ω_1, …, r_Nω_N)` for its polar coordinates.** -/
theorem ae_polyPolar_polyPolarInv (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    (p₀ : (Fin N → Ioi (0 : ℝ)) × PolySphere m) :
    ∀ᵐ x ∂volume.restrict (polyDomain m D), polyPolar m (polyPolarInv m p₀ x) = x := by
  rw [← (measurePreserving_polyPolar_restrict hm hD).map_eq,
    ae_map_iff (measurePreserving_polyPolar_restrict hm hD).measurable.aemeasurable
      (show MeasurableSet {x | polyPolar m (polyPolarInv m p₀ x) = x} from
        measurableSet_eq_fun (continuous_polyPolar.measurable.comp (measurable_polyPolarInv p₀))
          measurable_id)]
  exact Filter.Eventually.of_forall fun z => by
    simp only [polyPolarInv_polyPolar]

/-- **Equalities in polar coordinates descend to `Ω_D`.** -/
theorem ae_eq_of_comp_polyPolar (hm : ∀ j, 0 < m j) (hD : MeasurableSet D) {β : Type*}
    {h₁ h₂ : EuclideanPoint (polyDim m) → β}
    (h : h₁ ∘ polyPolar m =ᵐ[(polyDomainRadiusMeasure m D).prod (polySphereMeasure m)]
      h₂ ∘ polyPolar m) :
    h₁ =ᵐ[volume.restrict (polyDomain m D)] h₂ := by
  obtain ⟨p₀⟩ := nonempty_polyPolarDomain hm
  filter_upwards [ae_polyPolar_polyPolarInv hm hD p₀,
    (measurePreserving_polyPolarInv hm hD p₀).quasiMeasurePreserving.ae_eq_comp h] with x e₁ e₂
  simp only [Function.comp_apply, e₁] at e₂
  exact e₂

/-- **`Ω_j` on `L₂(Ω_D; V)`** ([DSS92, II.2.3.2, p. 236]), `m_j ≥ 1`: left multiplication by
`ω_j(x) = x_j/|x_j|`, read from the inverse polar map. -/
def polyDomainVecL2 (hm : ∀ j, 0 < m j) (j : Fin N) : PolyDomainL2 m D →L[ℝ] PolyDomainL2 m D :=
  lpVecMul (c := fun i x => polySpherePoint m (polyPolarInv m (polyPolarBase hm) x).2 i)
    (polyBlock m j)
    (fun i => ((continuous_apply i).comp (continuous_polySpherePoint m)).comp_aestronglyMeasurable
      (measurable_snd.comp (measurable_polyPolarInv _)).aemeasurable.aestronglyMeasurable)
    (fun i _ => abs_polySpherePoint_le i _)

/-- `Ω_j f(x) = ω_j(x) f(x)` almost everywhere on `Ω_D`, `ω(x)` the angular polar coordinate. -/
theorem polyDomainVecL2_ae_eq (hm : ∀ j, 0 < m j) (j : Fin N) (f : PolyDomainL2 m D) :
    polyDomainVecL2 hm j f =ᵐ[volume.restrict (polyDomain m D)] fun x =>
      cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m)
        (polySphereVec m j (polyPolarInv m (polyPolarBase hm) x).2 * polyDomainClifford f x)) :=
  lpVecMul_ae_eq _ _ _ f

/-- In polar coordinates `Ω_j` on `Ω_D` is `Ω_j` on `Ω̃ × S`. -/
theorem polyDomainPolarL2_polyDomainVecL2 (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    (j : Fin N) (f : PolyDomainL2 m D) :
    polyDomainPolarL2 hm hD (polyDomainVecL2 hm j f) =
      polyFibreVecL2 m (polyDomainRadiusMeasure m D) j (polyDomainPolarL2 hm hD f) := by
  refine Lp.ext ?_
  have hq := (measurePreserving_polyPolar_restrict hm hD).quasiMeasurePreserving
  filter_upwards [polyDomainPolarL2_ae_eq hm hD (polyDomainVecL2 hm j f),
    hq.ae_eq_comp (polyDomainVecL2_ae_eq hm j f), polyDomainPolarL2_ae_eq hm hD f,
    polyFibreVecL2_ae_eq j (polyDomainPolarL2 hm hD f)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  simp only [Function.comp_apply] at h₂ h₃ ⊢
  rw [h₂]
  simp only [polyPolarInv_polyPolar, polyFibreClifford, polyDomainClifford, h₃]

/-- **(iv) on `Ω_D`** ([DSS92, II.2.3.2, Lemma (iv), p. 237]), `m_j ≥ 1`:
`Π_{(k)} Ω_j = Ω_j Π_{(k)}` on `L₂(Ω_D; V)`. -/
theorem polyDomainMonogenicProjection_polyDomainVecL2 (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    (k : Fin N → ℕ) (j : Fin N) (f : PolyDomainL2 m D) :
    polyDomainMonogenicProjection hm hD k (polyDomainVecL2 hm j f) =
      polyDomainVecL2 hm j (polyDomainMonogenicProjection hm hD k f) := by
  apply (polyDomainPolarL2 hm hD).injective
  rw [polyDomainPolarL2_polyDomainMonogenicProjection, polyDomainPolarL2_polyDomainVecL2,
    polyDomainPolarL2_polyDomainVecL2, polyDomainPolarL2_polyDomainMonogenicProjection,
    starProjection_polyFibreMonogenicL2_polyFibreVecL2 hm]

/-! ## Radial multipliers on `Ω_D` -/

/-- **(ii) on `Ω_D`** ([DSS92, II.2.3.2, Lemma (ii), p. 236]), `m_j ≥ 1`: for a measurable
`φ : ℝᴺ → ℝ` and `f, g ∈ L₂(Ω_D; V)` with `g(x) = φ(|x_1|, …, |x_N|) f(x)` almost everywhere,
`Π_{(k)} g = φ(|x_1|, …, |x_N|) Π_{(k)} f` almost everywhere. -/
theorem polyDomainMonogenicProjection_ae_eq_smul (hm : ∀ j, 0 < m j) (hD : MeasurableSet D)
    (k : Fin N → ℕ) {φ : (Fin N → ℝ) → ℝ} (hφ : Measurable φ) {f g : PolyDomainL2 m D}
    (hg : g =ᵐ[volume.restrict (polyDomain m D)] fun x => φ (polyRadius m x) • f x) :
    (polyDomainMonogenicProjection hm hD k g : EuclideanPoint (polyDim m) → _)
      =ᵐ[volume.restrict (polyDomain m D)]
      fun x => φ (polyRadius m x) • polyDomainMonogenicProjection hm hD k f x := by
  have hq := (measurePreserving_polyPolar_restrict hm hD).quasiMeasurePreserving
  have hφ' : Measurable fun r : Fin N → Ioi (0 : ℝ) => φ fun j => (r j : ℝ) :=
    hφ.comp (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j))
  have hG : (polyDomainPolarL2 hm hD g : _ → _) =ᵐ[(polyDomainRadiusMeasure m D).prod
      (polySphereMeasure m)] fun z => φ (fun j => (z.1 j : ℝ)) • polyDomainPolarL2 hm hD f z := by
    filter_upwards [polyDomainPolarL2_ae_eq hm hD g, hq.ae_eq_comp hg,
      polyDomainPolarL2_ae_eq hm hD f] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp only [Function.comp_apply, funext (polyRadius_polyPolar z)]
  have h := starProjection_fibreLift_ae_eq_smul (polySphereMonogenicL2 m k)
    hφ'.aestronglyMeasurable hG
  refine ae_eq_of_comp_polyPolar hm hD ?_
  filter_upwards [h, polyDomainPolarL2_ae_eq hm hD (polyDomainMonogenicProjection hm hD k g),
    polyDomainPolarL2_ae_eq hm hD (polyDomainMonogenicProjection hm hD k f)] with z h₁ h₂ h₃
  rw [polyDomainPolarL2_polyDomainMonogenicProjection] at h₂ h₃
  rw [Function.comp_apply, ← Function.comp_apply (f := ⇑(polyDomainMonogenicProjection hm hD k g)),
    ← h₂, h₁, h₃]
  simp only [Function.comp_apply, funext (polyRadius_polyPolar z)]

/-- **`[Π_{(k)}, R_j] = 0`** ([DSS92, II.2.3.2, Lemma (ii), p. 236]), `m_j ≥ 1`: if `f` and
`g = r_j f` are in `L₂(Ω_D; V)`, then `Π_{(k)} g = r_j Π_{(k)} f`. -/
theorem polyDomainMonogenicProjection_ae_eq_radius_smul (hm : ∀ j, 0 < m j)
    (hD : MeasurableSet D) (k : Fin N → ℕ) (j : Fin N) {f g : PolyDomainL2 m D}
    (hg : g =ᵐ[volume.restrict (polyDomain m D)] fun x => polyRadius m x j • f x) :
    (polyDomainMonogenicProjection hm hD k g : EuclideanPoint (polyDim m) → _)
      =ᵐ[volume.restrict (polyDomain m D)]
      fun x => polyRadius m x j • polyDomainMonogenicProjection hm hD k f x :=
  polyDomainMonogenicProjection_ae_eq_smul hm hD k (φ := fun r => r j) (measurable_pi_apply j) hg

end CliffordAnalysis

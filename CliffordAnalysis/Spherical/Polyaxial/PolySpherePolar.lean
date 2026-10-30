/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialHilbertSum
public import CliffordAnalysis.Spherical.Polar

/-!
# Polyaxial polar coordinates `x = (r_1ω_1, …, r_Nω_N)`

[DSS92, II.2.3.1, p. 235] takes an open `Ω ⊆ ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_n}`, invariant under
`Spin(m_1) × ⋯ × Spin(m_n)` and meeting no `ℝ^{m_j}`-axis, sets
`Ω̃ = {(r_1, …, r_n) : r_j > 0, ∑_j r_jω_j ∈ Ω}` and observes that `Ω̃ × S`,
`S = S^{m_1−1} × ⋯ × S^{m_n−1}`, "is determining a coordinate system in `Ω`", the volume element
becoming `∏_j r_j^{m_j−1} dr_j dΣ(ω)`. This file proves that change of variables.

* `spherePolar`, `measurePreserving_spherePolar` — one block: `(ω, r) ↦ rω` carries
  `σ ⊗ r^{n−1} dr` on `S^{n−1} × (0, ∞)` to Lebesgue measure on `ℝⁿ`, `n ≥ 1` (mathlib's
  `Measure.measurePreserving_homeomorphUnitSphereProd`, off the null set `{0}`).
* `arrowProdMeasurableEquiv`, `measurePreserving_arrowProdMeasurableEquiv` — the dependent form of
  `(ι → α × β) ≃ (ι → α) × (ι → β)` for product measures.
* `polyRadiusMeasure`, `polyPolar`, `measurePreserving_polyPolar` — **polyaxial polar
  coordinates**: `(r, ω) ↦ (r_1ω_1, …, r_Nω_N)` carries `∏_j r_j^{m_j−1} dr_j ⊗ dΣ(ω)` on
  `(0, ∞)ᴺ × S` to Lebesgue measure on `ℝ^m`, all `m_j ≥ 1`.
* `polyRadius`, `polyDomain`, `preimage_polyPolar_polyDomain`,
  `measurePreserving_polyPolar_restrict` — for `D ⊆ ℝᴺ` measurable, the domain
  `Ω_D = {x : |x_j| > 0 for all j, (|x_1|, …, |x_N|) ∈ D}` has polar coordinates
  `Ω̃ × S`, `Ω̃ = D ∩ (0, ∞)ᴺ`, and the change of variables restricts to it.
* `spherePolarInv`, `polyPolarInv`, `polyPolarInv_polyPolar`, `measurePreserving_polyPolarInv` —
  the inverse `x ↦ ((|x_j|)_j, (x_j/|x_j|)_j)`, measurable and measure preserving from `Ω_D`
  to `Ω̃ × S`.

## Deviations from the source

The source's `Ω` is open and invariant; here `Ω_D` is any set determined by the block radii
through a measurable `D`, which is what the coordinate system uses. Invariance under
`Spin(m_1) × ⋯ × Spin(m_n)` makes an open `Ω` of this form, the orbits being the products of
spheres, but that identification is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

/-! ## One block -/

/-- **Polar coordinates on one block**, `(ω, r) ↦ rω`. -/
def spherePolar (n : ℕ) (p : unitSphere n × Ioi (0 : ℝ)) : EuclideanPoint n :=
  (p.2 : ℝ) • euclideanSpaceEquiv n p.1

theorem continuous_spherePolar (n : ℕ) : Continuous (spherePolar n) := by
  unfold spherePolar
  fun_prop

/-- **Polar coordinates on `ℝⁿ`**, `n ≥ 1`: `(ω, r) ↦ rω` carries `σ ⊗ r^{n−1} dr` to `dx`. -/
theorem measurePreserving_spherePolar {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (spherePolar n)
      ((sphereMeasure n).prod (Measure.volumeIoiPow (n - 1))) volume := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have h := MeasurePreserving.symm (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))
    ).toMeasurableEquiv μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at h
  have hval : MeasurePreserving (Subtype.val : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) → _)
      (μ.comap Subtype.val) μ :=
    ⟨measurable_subtype_coe, by
      rw [map_comap_subtype_coe (measurableSet_singleton 0).compl, restrict_compl_singleton]⟩
  have hc := measurePreserving_euclideanSpaceEquiv.comp (hval.comp h)
  rw [sphereMeasure]
  convert hc using 1
  funext p
  simp only [spherePolar, Function.comp_apply, Homeomorph.toMeasurableEquiv_symm_coe,
    homeomorphUnitSphereProd_symm_apply_coe, map_smul]

/-! ## Products of pairs -/

section ArrowProd

variable {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, MeasurableSpace (β i)]

/-- `((i : ι) → α i × β i) ≃ᵐ ((i : ι) → α i) × ((i : ι) → β i)`. -/
def arrowProdMeasurableEquiv : ((i : ι) → α i × β i) ≃ᵐ ((i : ι) → α i) × ((i : ι) → β i) where
  __ := Equiv.arrowProdEquivProdArrow ι α β
  measurable_toFun := by
    dsimp [Equiv.arrowProdEquivProdArrow]
    fun_prop
  measurable_invFun := by
    dsimp [Equiv.arrowProdEquivProdArrow]
    fun_prop

/-- The product of the measures `μᵢ ⊗ νᵢ` is `(∏ᵢ μᵢ) ⊗ (∏ᵢ νᵢ)`; mathlib's
`measurePreserving_arrowProdEquivProdArrow` for dependent families. -/
theorem measurePreserving_arrowProdMeasurableEquiv (μ : (i : ι) → Measure (α i))
    (ν : (i : ι) → Measure (β i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (arrowProdMeasurableEquiv (α := α) (β := β))
      (.pi fun i => (μ i).prod (ν i)) ((Measure.pi fun i => μ i).prod (Measure.pi fun i => ν i))
      where
  measurable := arrowProdMeasurableEquiv.measurable
  map_eq := by
    refine (Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
      (Measure.FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn))) ?_).symm
    · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
      · exact (Measure.FiniteSpanningSetsIn.pi
          (fun i => (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
      · exact (Measure.FiniteSpanningSetsIn.pi
          (fun i => (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
    · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
      rw [MeasurableEquiv.map_apply]
      rw [show (arrowProdMeasurableEquiv (α := α) (β := β)) ⁻¹' (univ.pi s ×ˢ univ.pi t) =
          (univ.pi fun i => s i ×ˢ t i) by
          ext; simp [arrowProdMeasurableEquiv, Equiv.arrowProdEquivProdArrow, Set.mem_pi,
            forall_and]]
      simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

end ArrowProd

/-! ## Polyaxial polar coordinates -/

section PolyPolar

variable {N : ℕ} {m : Fin N → ℕ}

variable (m) in
/-- The radial measure `∏_j r_j^{m_j−1} dr_j` on `(0, ∞)ᴺ` ([DSS92, II.2.3.1, p. 235]). -/
def polyRadiusMeasure : Measure (Fin N → Ioi (0 : ℝ)) :=
  Measure.pi fun j => Measure.volumeIoiPow (m j - 1)

instance : SigmaFinite (polyRadiusMeasure m) := by
  unfold polyRadiusMeasure
  infer_instance

variable (m) in
/-- **Polyaxial polar coordinates** `(r, ω) ↦ (r_1ω_1, …, r_Nω_N)` ([DSS92, II.2.3.1, p. 235]). -/
def polyPolar (z : (Fin N → Ioi (0 : ℝ)) × PolySphere m) : EuclideanPoint (polyDim m) :=
  polyFlattenEquiv m fun j => spherePolar (m j) (z.2 j, z.1 j)

theorem continuous_polyPolar : Continuous (polyPolar m) := by
  unfold polyPolar
  refine (continuous_polyFlattenEquiv m).comp (continuous_pi fun j => ?_)
  exact (continuous_spherePolar (m j)).comp (by fun_prop)

/-- **Polyaxial polar coordinates preserve measure** ([DSS92, II.2.3.1, p. 235]), `m_j ≥ 1`:
`(r, ω) ↦ (r_1ω_1, …, r_Nω_N)` carries `∏_j r_j^{m_j−1} dr_j ⊗ dΣ(ω)` to `dx` on `ℝ^m`. -/
theorem measurePreserving_polyPolar (hm : ∀ j, 0 < m j) :
    MeasurePreserving (polyPolar m) ((polyRadiusMeasure m).prod (polySphereMeasure m)) volume := by
  have h₁ := (Measure.measurePreserving_swap (μ := polyRadiusMeasure m)
    (ν := polySphereMeasure m))
  have h₂ := (measurePreserving_arrowProdMeasurableEquiv (α := fun j => unitSphere (m j))
    (β := fun _ => Ioi (0 : ℝ)) (fun j => sphereMeasure (m j))
    (fun j => Measure.volumeIoiPow (m j - 1))).symm arrowProdMeasurableEquiv
  have h₃ := measurePreserving_pi _ (fun j => (volume : Measure (EuclideanPoint (m j))))
    fun j => measurePreserving_spherePolar (hm j)
  exact (measurePreserving_polyFlattenEquiv m).comp (h₃.comp (h₂.comp h₁))

variable (m) in
/-- The `j`-th block `x_j ∈ ℝ^{m_j}` of `x ∈ ℝ^m`. -/
def polyBlockPoint (x : EuclideanPoint (polyDim m)) (j : Fin N) : EuclideanPoint (m j) :=
  (polyFlattenEquiv m).symm x j

variable (m) in
/-- The block radii `r_j = |x_j|`. -/
def polyRadius (x : EuclideanPoint (polyDim m)) (j : Fin N) : ℝ :=
  euclideanNorm (polyBlockPoint m x j)

theorem measurable_polyRadius : Measurable (polyRadius m) := by
  refine measurable_pi_iff.2 fun j => ?_
  have hc : Continuous (euclideanNorm (n := m j)) := by
    unfold euclideanNorm euclideanNormSq
    fun_prop
  exact hc.measurable.comp ((measurable_pi_apply j).comp (polyFlattenEquiv m).symm.measurable)

/-- The block radii of `(r_1ω_1, …, r_Nω_N)` are the `r_j`. -/
theorem polyRadius_polyPolar (z : (Fin N → Ioi (0 : ℝ)) × PolySphere m) (j : Fin N) :
    polyRadius m (polyPolar m z) j = z.1 j := by
  simp only [polyRadius, polyBlockPoint, polyPolar, MeasurableEquiv.symm_apply_apply,
    spherePolar, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
    Real.norm_eq_abs, abs_of_pos (mem_Ioi.1 (z.1 j).2)]
  rw [show ‖((z.2 j : unitSphere (m j)) : EuclideanSpace ℝ (Fin (m j)))‖ = 1 from
    mem_sphere_zero_iff_norm.1 (z.2 j).2, mul_one]

variable (m) in
/-- **The domain `Ω_D`** of the block radii in `D ⊆ ℝᴺ`, away from the block axes:
`{x : |x_j| > 0 for all j, (|x_1|, …, |x_N|) ∈ D}`. -/
def polyDomain (D : Set (Fin N → ℝ)) : Set (EuclideanPoint (polyDim m)) :=
  {x | (∀ j, 0 < polyRadius m x j) ∧ polyRadius m x ∈ D}

/-- The radii `Ω̃ = D ∩ (0, ∞)ᴺ` of `Ω_D`, as a set of `(0, ∞)ᴺ`. -/
def polyRadiusSet {N : ℕ} (D : Set (Fin N → ℝ)) : Set (Fin N → Ioi (0 : ℝ)) :=
  {r | (fun j => (r j : ℝ)) ∈ D}

theorem measurableSet_polyDomain {D : Set (Fin N → ℝ)} (hD : MeasurableSet D) :
    MeasurableSet (polyDomain m D) := by
  have h : polyDomain m D = polyRadius m ⁻¹' ((univ.pi fun _ => Ioi 0) ∩ D) := by
    ext x
    simp [polyDomain, Set.mem_pi]
  rw [h]
  exact measurable_polyRadius ((MeasurableSet.univ_pi fun _ => measurableSet_Ioi).inter hD)

theorem measurableSet_polyRadiusSet {D : Set (Fin N → ℝ)} (hD : MeasurableSet D) :
    MeasurableSet (polyRadiusSet D) :=
  (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j)) hD

/-- **`Ω̃ × S` are coordinates on `Ω_D`**: the preimage of `Ω_D` under the polar coordinates is
`Ω̃ × S`. -/
theorem preimage_polyPolar_polyDomain (D : Set (Fin N → ℝ)) :
    polyPolar m ⁻¹' polyDomain m D = polyRadiusSet D ×ˢ univ := by
  ext z
  simp only [mem_preimage, polyDomain, mem_ofPred_eq, polyRadiusSet, mem_prod, mem_univ,
    and_true]
  have h : polyRadius m (polyPolar m z) = fun j => (z.1 j : ℝ) :=
    funext (polyRadius_polyPolar z)
  rw [h]
  exact and_iff_right fun j => (z.1 j).2

/-- **The change of variables on `Ω_D`** ([DSS92, II.2.3.1, p. 235]), `m_j ≥ 1`: polar
coordinates carry `∏_j r_j^{m_j−1} dr_j ⊗ dΣ` on `Ω̃ × S` to `dx` on `Ω_D`. -/
theorem measurePreserving_polyPolar_restrict (hm : ∀ j, 0 < m j) {D : Set (Fin N → ℝ)}
    (hD : MeasurableSet D) :
    MeasurePreserving (polyPolar m)
      (((polyRadiusMeasure m).restrict (polyRadiusSet D)).prod (polySphereMeasure m))
      (volume.restrict (polyDomain m D)) := by
  have h := (measurePreserving_polyPolar hm).restrict_preimage (measurableSet_polyDomain hD)
  rwa [preimage_polyPolar_polyDomain, ← Measure.prod_restrict, Measure.restrict_univ] at h

end PolyPolar

/-! ## The inverse of the polar coordinates -/

/-- The inverse `x ↦ (x/|x|, |x|)` of `(ω, r) ↦ rω` on `ℝⁿ ∖ {0}`, with the value `p₀` at `0`. -/
def spherePolarInv {n : ℕ} (p₀ : unitSphere n × Ioi (0 : ℝ)) (y : EuclideanSpace ℝ (Fin n)) :
    unitSphere n × Ioi (0 : ℝ) := by
  classical
  exact if hy : y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) then
    homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) ⟨y, hy⟩ else p₀

theorem measurable_spherePolarInv {n : ℕ} (p₀ : unitSphere n × Ioi (0 : ℝ)) :
    Measurable (spherePolarInv p₀) := by
  unfold spherePolarInv
  exact Measurable.dite (homeomorphUnitSphereProd _).measurable (g := fun _ => p₀)
    measurable_const (measurableSet_singleton 0).compl

theorem spherePolarInv_spherePolar {n : ℕ} (p₀ p : unitSphere n × Ioi (0 : ℝ)) :
    spherePolarInv p₀ ((euclideanSpaceEquiv n).symm (spherePolar n p)) = p := by
  have hy : (euclideanSpaceEquiv n).symm (spherePolar n p) ∈
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    simp only [spherePolar, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    exact smul_ne_zero (mem_Ioi.1 p.2.2).ne' (Metric.ne_of_mem_sphere p.1.2 one_ne_zero)
  simp only [spherePolarInv, hy, ↓reduceDIte]
  have h : (⟨_, hy⟩ : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) =
      (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm p :=
    Subtype.ext (by simp [spherePolar, homeomorphUnitSphereProd_symm_apply_coe])
  rw [h, Homeomorph.apply_symm_apply]

section PolyInverse

variable {N : ℕ} {m : Fin N → ℕ}

theorem polyBlockPoint_polyPolar (z : (Fin N → Ioi (0 : ℝ)) × PolySphere m) (j : Fin N) :
    polyBlockPoint m (polyPolar m z) j = spherePolar (m j) (z.2 j, z.1 j) := by
  simp only [polyBlockPoint, polyPolar, MeasurableEquiv.symm_apply_apply]

/-- `(0, ∞)ᴺ × S` is nonempty when all `m_j ≥ 1`. -/
theorem nonempty_polyPolarDomain (hm : ∀ j, 0 < m j) :
    Nonempty ((Fin N → Ioi (0 : ℝ)) × PolySphere m) :=
  ⟨(fun _ => ⟨1, mem_Ioi.2 one_pos⟩, fun j => ⟨EuclideanSpace.single ⟨0, hm j⟩ 1, by
    simp [unitSphere]⟩)⟩

variable (m) in
/-- **The inverse of the polar coordinates**, `x ↦ ((|x_j|)_j, (x_j/|x_j|)_j)` off the block axes,
with the value `p₀` elsewhere. -/
def polyPolarInv (p₀ : (Fin N → Ioi (0 : ℝ)) × PolySphere m) (x : EuclideanPoint (polyDim m)) :
    (Fin N → Ioi (0 : ℝ)) × PolySphere m :=
  (fun j => (spherePolarInv (p₀.2 j, p₀.1 j)
      ((euclideanSpaceEquiv (m j)).symm (polyBlockPoint m x j))).2,
    fun j => (spherePolarInv (p₀.2 j, p₀.1 j)
      ((euclideanSpaceEquiv (m j)).symm (polyBlockPoint m x j))).1)

theorem measurable_polyPolarInv (p₀ : (Fin N → Ioi (0 : ℝ)) × PolySphere m) :
    Measurable (polyPolarInv m p₀) := by
  have hb : ∀ j, Measurable fun x : EuclideanPoint (polyDim m) => spherePolarInv (p₀.2 j, p₀.1 j)
      ((euclideanSpaceEquiv (m j)).symm (polyBlockPoint m x j)) := fun j =>
    (measurable_spherePolarInv _).comp ((euclideanSpaceEquiv (m j)).symm.continuous.measurable.comp
      ((measurable_pi_apply j).comp (polyFlattenEquiv m).symm.measurable))
  exact (measurable_pi_iff.2 fun j => measurable_snd.comp (hb j)).prodMk
    (measurable_pi_iff.2 fun j => measurable_fst.comp (hb j))

/-- `polyPolarInv` inverts the polar coordinates. -/
theorem polyPolarInv_polyPolar (p₀ z : (Fin N → Ioi (0 : ℝ)) × PolySphere m) :
    polyPolarInv m p₀ (polyPolar m z) = z := by
  simp only [polyPolarInv, polyBlockPoint_polyPolar, spherePolarInv_spherePolar]

/-- **The inverse change of variables** on `Ω_D`, `m_j ≥ 1`. -/
theorem measurePreserving_polyPolarInv (hm : ∀ j, 0 < m j) {D : Set (Fin N → ℝ)}
    (hD : MeasurableSet D) (p₀ : (Fin N → Ioi (0 : ℝ)) × PolySphere m) :
    MeasurePreserving (polyPolarInv m p₀) (volume.restrict (polyDomain m D))
      (((polyRadiusMeasure m).restrict (polyRadiusSet D)).prod (polySphereMeasure m)) := by
  have h := measurePreserving_polyPolar_restrict hm hD
  refine ⟨measurable_polyPolarInv p₀, ?_⟩
  rw [← h.map_eq, Measure.map_map (measurable_polyPolarInv p₀) h.measurable]
  have hid : polyPolarInv m p₀ ∘ polyPolar m = id := funext (polyPolarInv_polyPolar p₀)
  rw [hid, Measure.map_id]

end PolyInverse

end CliffordAnalysis

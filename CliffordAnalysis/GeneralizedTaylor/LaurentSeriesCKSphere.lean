/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentSeriesCKTerms

/-!
# The generalized Laurent series on the spheres of the `(x₀, x)` model

[DSS92, II.5.3.2, Theorem 5.3.4, p. 273; II.5.2, Theorem 5.2.2 (i), p. 269], the `L²` half of the
generalized Laurent series in the `(x₀, x)` model: on every sphere `{x₀} × S_ρ`, `ρ > 0`, of `(ℝ ×
ℝⁿ) ∖ (L × {0})`, the terms `(F¹_k, F²_k)` of `GeneralizedTaylor/LaurentSeriesCKTerms.lean` sum to
`(F, 0)` in `L²(S^{n−1}; Cl_{0,n})` — the space of the monogenic Hilbert sum `⨁̂_k M(k)`
(`Spherical/HilbertSum.lean`) used by `GeneralizedTaylor/LaurentOrder.lean`.

* `ckAxisLastMap_xSpherePoint`, `ckAxisLastInv_xSphere` — the sphere `{(ρu, y)}` with the axis
  last is `{y₀} × S_ρ` in the `(x₀, x)` model.
* `ckCoordL2`, `ckCoordL2_compLp_xSphereContinuousL2`, `hasSum_sphereContinuousL2_comp` — a
  coordinate map `Cl_{0,n+1} → Cl_{0,n}` acting on `L²(S^{n−1})` classes of continuous slices,
  and on their series.
* `ckSphereSliceL2`, `ckSphereSliceL2_of_continuous` — the class of `u ↦ G(x₀, ρu)` in
  `L²(S^{n−1}; Cl_{0,n})`.
* `hasSum_ckSphereSliceL2_ckGeneralizedLaurentTerm` — **`F = ∑_k F¹_k` and `0 = ∑_k F²_k` on every
  sphere `{x₀} × S_ρ`** in `L²(S^{n−1}; Cl_{0,n})`.

## Deviations from the source

The source's series converges uniformly on compact subsets of `ℝ^m ∖ K`; here in `L²` on every
sphere (and pointwise on the axis region, `hasSum_ckGeneralizedLaurentTerm`). That the slices of
`F¹_k`, `F²_k` lie in `M(k)` is `GeneralizedTaylor/LaurentOrderUnique.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The sphere point `(ρu, y)` with the axis last is `(y₀, ρu)` in the `(x₀, x)` model. -/
theorem ckAxisLastMap_xSpherePoint (ρ : ℝ) (y : EuclideanPoint 1) (u : unitSphere n) :
    ckAxisLastMap n (xSpherePoint (a := n) (b := 1) ρ y u) =
      (y 0, ρ • euclideanSpaceEquiv n u) := by
  rw [ckAxisLastMap_apply]
  refine Prod.ext ?_ ?_
  · show xSpherePoint (a := n) (b := 1) ρ y u (Fin.natAdd n 0) = y 0
    simp [xSpherePoint]
  · funext j
    show xSpherePoint (a := n) (b := 1) ρ y u (Fin.castAdd 1 j) = _
    simp [xSpherePoint]

theorem ckAxisLastInv_xSphere (ρ : ℝ) (x₀ : ℝ) (u : unitSphere n) :
    ckAxisLastInv n (x₀, ρ • euclideanSpaceEquiv n u) =
      xSpherePoint (a := n) (b := 1) ρ (fun _ => x₀) u := by
  have h := congrArg (ckAxisLastInv n)
    (ckAxisLastMap_xSpherePoint (n := n) ρ (fun _ => x₀) u)
  rw [ckAxisLastInv_ckAxisLastMap] at h
  exact h.symm

/-- A coordinate map `Cl_{0,n+1} → Cl_{0,n}` on the `L²` coordinates. -/
def ckCoordL2 (L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates n) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap.comp
    (L.comp (cliffordCoordinatesEuclideanEquiv (n + 1)).symm.toContinuousLinearMap)

/-- A continuous function on the sphere, carried by a coordinate map, in `L²`. -/
theorem ckCoordL2_compLp_xSphereContinuousL2
    (L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates n)
    (g : C(unitSphere n, EuclideanCliffordCoordinates (n + 1))) :
    (ckCoordL2 L).compLp (xSphereContinuousL2 n 1 g) =
      sphereContinuousL2 n ((L : C(EuclideanCliffordCoordinates (n + 1),
        EuclideanCliffordCoordinates n)).comp g) := by
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp (p := 2) (μ := sphereMeasure n) (ckCoordL2 L)
      (xSphereContinuousL2 n 1 g), xSphereContinuousL2_ae_eq (a := n) (b := 1) g,
    sphereContinuousL2_ae_eq ((L : C(EuclideanCliffordCoordinates (n + 1),
        EuclideanCliffordCoordinates n)).comp g)] with u h1 h2 h3
  rw [h1, h3, h2]
  simp [ckCoordL2]

open Classical in
/-- **The slice `u ↦ G(x₀, ρu)` in `L²(S^{n−1}; Cl_{0,n})`** (`0` when it is not continuous). -/
def ckSphereSliceL2 (G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (x₀ ρ : ℝ) :
    CliffordSphereL2 n :=
  if h : Continuous fun u : unitSphere n =>
      euclideanCliffordCoordinateEquiv n (G (x₀, ρ • euclideanSpaceEquiv n u)) then
    sphereContinuousL2 n ⟨_, h⟩ else 0

theorem ckSphereSliceL2_of_continuous {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x₀ ρ : ℝ} (h : Continuous fun u : unitSphere n =>
      euclideanCliffordCoordinateEquiv n (G (x₀, ρ • euclideanSpaceEquiv n u))) :
    ckSphereSliceL2 G x₀ ρ = sphereContinuousL2 n ⟨_, h⟩ := by
  simp only [ckSphereSliceL2, h, ↓reduceDIte]


/-- Series of continuous slices are carried by a coordinate map. -/
theorem hasSum_sphereContinuousL2_comp
    {g : ℕ → C(unitSphere n, EuclideanCliffordCoordinates (n + 1))}
    {g₀ : C(unitSphere n, EuclideanCliffordCoordinates (n + 1))}
    (h : HasSum (fun k => xSphereContinuousL2 n 1 (g k)) (xSphereContinuousL2 n 1 g₀))
    (L₀ : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates n) :
    HasSum (fun k => sphereContinuousL2 n ((L₀ : C(EuclideanCliffordCoordinates (n + 1),
        EuclideanCliffordCoordinates n)).comp (g k)))
      (sphereContinuousL2 n ((L₀ : C(EuclideanCliffordCoordinates (n + 1),
        EuclideanCliffordCoordinates n)).comp g₀)) := by
  have h1 := ((ckCoordL2 L₀).compLpL 2 (sphereMeasure n)).hasSum h
  change HasSum (fun k => (ckCoordL2 L₀).compLp (xSphereContinuousL2 n 1 (g k)))
    ((ckCoordL2 L₀).compLp (xSphereContinuousL2 n 1 g₀)) at h1
  simp only [ckCoordL2_compLp_xSphereContinuousL2] at h1
  exact h1

/-- **`F = ∑_k F¹_k` and `0 = ∑_k F²_k` on every sphere `{x₀} × S_ρ`** [DSS92, II.5.3.2,
Theorem 5.3.4, p. 273]: for `F` CK-monogenic off `L × {0}`, `L` closed, `ρ > 0`, in
`L²(S^{n−1}; Cl_{0,n})`. -/
theorem hasSum_ckSphereSliceL2_ckGeneralizedLaurentTerm (hn : 0 < n) {L : Set ℝ} (hL : IsClosed L)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F (ckAxisComplement n L)) (x₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasSum (fun k => ckSphereSliceL2 (fun p => (ckGeneralizedLaurentTerm hn L F k p).1) x₀ ρ)
        (ckSphereSliceL2 F x₀ ρ) ∧
      HasSum (fun k => ckSphereSliceL2 (fun p => (ckGeneralizedLaurentTerm hn L F k p).2) x₀
          ρ) 0 := by
  have hL' := isClosed_axisLastSet hL
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : Set (EuclideanPoint (n + 1)), Ω = axisComplement n (axisLastSet L) :=
    ⟨_, rfl⟩
  have hΩ : IsOpen Ω := hΩdef ▸ isOpen_axisComplement (a := n) hL'
  obtain ⟨H, hHdef⟩ : ∃ H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      H = ckAxisLast F := ⟨_, rfl⟩
  have hH : SmoothMonogenicOnNhd H Ω := by
    rw [hΩdef, hHdef, ← preimage_ckAxisComplement]
    exact hF.ckAxisLast
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hH
  have hf2 : CliffordContDiffOn 2 H Ω := hs.of_le (by simp)
  obtain ⟨y, hy⟩ : ∃ y : EuclideanPoint 1, y = fun _ => x₀ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      ∀ k, f k = generalizedTaylorFunctionDomain (a := n) (b := 1) hn one_pos Ω H k :=
    ⟨_, fun _ => rfl⟩
  have h := hasSum_xSphereFunctionL2_generalizedLaurentTerm (a := n) (b := 1) hn one_pos hL'
    (hΩdef ▸ hf2) (hΩdef ▸ hD) hρ y
  simp only [← hΩdef, ← hf] at h
  have hmem : ∀ u : unitSphere n, xSpherePoint (a := n) (b := 1) ρ y u ∈ Ω := fun u => by
    rw [hΩdef]
    exact Or.inl ((norm_axialXPart_xSpherePoint hρ _ _).trans_ne hρ.ne')
  have hcont : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 2 G Ω →
      Continuous fun u : unitSphere n =>
        euclideanCliffordCoordinateEquiv (n + 1) (G (xSpherePoint (a := n) (b := 1) ρ y u)) :=
    fun G hG => hG.continuousOn.comp_continuous (continuous_xSpherePoint _ _) hmem
  have hk : ∀ k, CliffordContDiffOn 2 (f k) Ω := fun k => by
    rw [hf k, hΩdef]
    exact (generalizedLaurentTerm_monogenic (a := n) (b := 1) hn one_pos hL' (hΩdef ▸ hf2)
      (hΩdef ▸ hD) k).1
  have e1 : (fun k => xSphereFunctionL2 (f k) ρ y) =
      fun k => xSphereContinuousL2 n 1 ⟨_, hcont _ (hk k)⟩ :=
    funext fun k => xSphereFunctionL2_of_continuous _
  rw [e1, xSphereFunctionL2_of_continuous (hcont _ hf2)] at h
  have hval : ∀ u : unitSphere n, ckAxisLastComponents n
      (H (xSpherePoint (a := n) (b := 1) ρ y u)) =
        (F (x₀, ρ • euclideanSpaceEquiv n u), 0) := fun u => by
    rw [hHdef, ckAxisLast, ckAxisLastMap_xSpherePoint, hy,
      show ckIdentification n (F (x₀, ρ • euclideanSpaceEquiv n u)) =
        ckIdentification n (F (x₀, ρ • euclideanSpaceEquiv n u)) +
          ckIdentification n 0 * ckE0 n by simp]
    exact ckAxisLastComponents_apply_permCliffordHom _ _
  have hterm : ∀ k (u : unitSphere n),
      ckGeneralizedLaurentTerm hn L F k (x₀, ρ • euclideanSpaceEquiv n u) =
        ckAxisLastComponents n (f k (xSpherePoint (a := n) (b := 1) ρ y u)) := fun k u => by
    rw [ckGeneralizedLaurentTerm, ckAxisLastInv_xSphere, hf k, hΩdef, hHdef, hy]
  have slice : ∀ (L₀ : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates n)
      (π : EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n → EuclideanCliffordAlgebra n),
      (∀ c, L₀ (euclideanCliffordCoordinateEquiv (n + 1) c) =
        euclideanCliffordCoordinateEquiv n (π (ckAxisLastComponents n c))) → ∀ k,
      sphereContinuousL2 n ((L₀ : C(EuclideanCliffordCoordinates (n + 1),
        EuclideanCliffordCoordinates n)).comp ⟨_, hcont _ (hk k)⟩) =
          ckSphereSliceL2 (fun p => π (ckGeneralizedLaurentTerm hn L F k p)) x₀ ρ := by
    intro L₀ π hL₀ k
    have hc : Continuous fun u : unitSphere n => euclideanCliffordCoordinateEquiv n
        (π (ckGeneralizedLaurentTerm hn L F k (x₀, ρ • euclideanSpaceEquiv n u))) :=
      (L₀.continuous.comp (hcont _ (hk k))).congr fun u => by
        simp only [Function.comp_apply, hL₀, hterm]
    rw [ckSphereSliceL2_of_continuous (G := fun p => π (ckGeneralizedLaurentTerm hn L F k p)) hc]
    congr 1
    ext1 u
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hL₀, hterm]
  constructor
  · have h1 := hasSum_sphereContinuousL2_comp h (ckAxisLastFstCoord n)
    simp only [slice (ckAxisLastFstCoord n) Prod.fst ckAxisLastFstCoord_apply] at h1
    convert h1 using 1
    have hc : Continuous fun u : unitSphere n =>
        euclideanCliffordCoordinateEquiv n (F (x₀, ρ • euclideanSpaceEquiv n u)) :=
      ((ckAxisLastFstCoord n).continuous.comp (hcont _ hf2)).congr fun u => by
        simp only [Function.comp_apply, ckAxisLastFstCoord_apply, hval]
    rw [ckSphereSliceL2_of_continuous (G := F) hc]
    congr 1
    ext1 u
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ckAxisLastFstCoord_apply, hval]
  · have h2 := hasSum_sphereContinuousL2_comp h (ckAxisLastSndCoord n)
    simp only [slice (ckAxisLastSndCoord n) Prod.snd ckAxisLastSndCoord_apply] at h2
    convert h2 using 1
    have : ((ckAxisLastSndCoord n : C(EuclideanCliffordCoordinates (n + 1),
        EuclideanCliffordCoordinates n)).comp ⟨_, hcont _ hf2⟩) = 0 := by
      ext1 u
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        ckAxisLastSndCoord_apply, hval, map_zero, ContinuousMap.zero_apply]
    rw [this, map_zero]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereKernelL2
public import CliffordAnalysis.Spherical.BallDivergence
public import CliffordAnalysis.Spherical.Polyaxial.PolySphereRadialProjection

/-!
# Angular derivatives integrate to zero on a product of spheres

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}` and the product of spheres of radii `ρ_j`, the rotations in a
coordinate plane `(a, b)` inside one block preserve the measure, so the angular derivatives
`L_{ab} = x_a ∂_b − x_b ∂_a` of a `C¹` function integrate to zero over the product: the one-sphere
statement `integral_fderiv_angularField_eq_zero` (`Spherical/BallDivergence.lean`) in the block,
by Fubini over the other blocks. This is the integration by parts behind the symmetry of the
spherical Dirac operators `Γ_{ω_j}` used in [DSS92, II.2.3.2, proof of the Lemma (iii), p. 237].

* `polyFlattenEquiv_add`, `polyFlattenEquiv_smul` — the flattening is linear.
* `polyBlockLin`, `polyBlockEmbed` — the block `j` of `ℝ^m` as a linear embedding of
  `ℝ^{m_j}`, and the affine embedding with the other blocks fixed.
* `polyAngularField` — `L_{ab}(x) = x_a e_b − x_b e_a` on `ℝ^m`.
* `integral_fderiv_polyAngularField_eq_zero` — **for `G` of class `C¹` near the product of spheres
  of radii `ρ_j`, `∫_S DG(ρω)(L_{ab}(ρω)) dΣ(ω) = 0`** for `a ≠ b` in one block.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

/-! ## The flattening is linear -/

theorem polyFlattenEquiv_add {N : ℕ} (m : Fin N → ℕ) (x y : (j : Fin N) → EuclideanPoint (m j)) :
    polyFlattenEquiv m (x + y) = polyFlattenEquiv m x + polyFlattenEquiv m y := by
  funext i
  obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
  simp [polyFlattenEquiv_polyIndex]

theorem polyFlattenEquiv_smul {N : ℕ} (m : Fin N → ℕ) (c : ℝ)
    (x : (j : Fin N) → EuclideanPoint (m j)) :
    polyFlattenEquiv m (c • x) = c • polyFlattenEquiv m x := by
  funext i
  obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
  simp [polyFlattenEquiv_polyIndex]

theorem polyFlattenEquiv_zero {N : ℕ} (m : Fin N → ℕ) : polyFlattenEquiv m 0 = 0 := by
  simpa using polyFlattenEquiv_smul m 0 0

/-! ## One block as an embedding -/

section Block

variable {N : ℕ} {m : Fin (N + 1) → ℕ}

variable (m) in
/-- The block `j` of `ℝ^m`: `u ↦ (0, …, u, …, 0)`. -/
def polyBlockLin (j : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin (m j)) →L[ℝ] EuclideanPoint (polyDim m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => polyFlattenEquiv m
        (Fin.insertNth (α := fun i => EuclideanPoint (m i)) j (euclideanSpaceEquiv (m j) u) 0)
      map_add' := fun u v => by
        rw [← polyFlattenEquiv_add, map_add]
        congr 1
        funext i
        refine Fin.succAboveCases j ?_ (fun i => ?_) i
        · simp
        · simp
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← polyFlattenEquiv_smul, map_smul]
        congr 1
        funext i
        refine Fin.succAboveCases j ?_ (fun i => ?_) i
        · simp
        · simp }

theorem polyBlockLin_apply (j : Fin (N + 1)) (u : EuclideanSpace ℝ (Fin (m j))) :
    polyBlockLin m j u = polyFlattenEquiv m
      (Fin.insertNth (α := fun i => EuclideanPoint (m i)) j (euclideanSpaceEquiv (m j) u) 0) :=
  rfl

variable (m) in
/-- The block `j` with the other blocks fixed at `ρ_i y_i`. -/
def polyBlockEmbed (j : Fin (N + 1)) (ρ : Fin (N + 1) → ℝ)
    (y : (i : Fin N) → unitSphere (m (j.succAbove i))) (u : EuclideanSpace ℝ (Fin (m j))) :
    EuclideanPoint (polyDim m) :=
  polyFlattenEquiv m (Fin.insertNth (α := fun i => EuclideanPoint (m i)) j
    (euclideanSpaceEquiv (m j) u)
    fun i => ρ (j.succAbove i) • euclideanSpaceEquiv _ (y i : EuclideanSpace ℝ _))

theorem polyBlockEmbed_eq (j : Fin (N + 1)) (ρ : Fin (N + 1) → ℝ)
    (y : (i : Fin N) → unitSphere (m (j.succAbove i))) (u : EuclideanSpace ℝ (Fin (m j))) :
    polyBlockEmbed m j ρ y u = polyBlockEmbed m j ρ y 0 + polyBlockLin m j u := by
  rw [polyBlockEmbed, polyBlockEmbed, polyBlockLin_apply, ← polyFlattenEquiv_add]
  congr 1
  funext i
  refine Fin.succAboveCases j ?_ (fun i => ?_) i
  · simp
  · simp

/-- The point `(ρ_1ω_1, …, ρ_Nω_N)` with `ω = (ω_j, y)` is the embedding at `ρ_j ω_j`. -/
theorem polySphereRadialPoint_insertNth (j : Fin (N + 1)) (ρ : Fin (N + 1) → ℝ)
    (ω : unitSphere (m j)) (y : (i : Fin N) → unitSphere (m (j.succAbove i))) :
    polySphereRadialPoint m ρ
        (Fin.insertNth (α := fun i => unitSphere (m i)) j ω y) =
      polyBlockEmbed m j ρ y (ρ j • (ω : EuclideanSpace ℝ (Fin (m j)))) := by
  rw [polySphereRadialPoint, polyBlockEmbed]
  congr 1
  funext i
  refine Fin.succAboveCases j ?_ (fun i => ?_) i
  · simp [map_smul]
  · simp

end Block

/-! ## The angular field and the integral -/

/-- **The angular field** `L_{ab}(x) = x_a e_b − x_b e_a` on `ℝⁿ`. -/
def polyAngularField {n : ℕ} (a b : Fin n) (x : EuclideanPoint n) : EuclideanPoint n :=
  x a • Pi.single b 1 - x b • Pi.single a 1

theorem continuous_polyAngularField {n : ℕ} (a b : Fin n) :
    Continuous (polyAngularField a b) := by
  unfold polyAngularField
  fun_prop

section Block

variable {N : ℕ} {m : Fin (N + 1) → ℕ}

/-- The block embedding carries the angular field of the block to that of `ℝ^m`. -/
theorem polyBlockLin_angularField (j : Fin (N + 1)) (ρ : Fin (N + 1) → ℝ)
    (y : (i : Fin N) → unitSphere (m (j.succAbove i))) (a b : Fin (m j))
    (v : EuclideanSpace ℝ (Fin (m j))) :
    polyBlockLin m j (angularField a b v) =
      polyAngularField (polyIndex m j a) (polyIndex m j b) (polyBlockEmbed m j ρ y v) := by
  funext i
  obtain ⟨i', r, rfl⟩ := exists_polyIndex_eq m i
  have hne : ∀ (i'' : Fin N) (r' : Fin (m (j.succAbove i''))) (c : Fin (m j)),
      polyIndex m (j.succAbove i'') r' ≠ polyIndex m j c := fun i'' r' c h =>
    Fin.succAbove_ne j i'' (polyIndex_block_eq m h)
  revert r
  refine Fin.succAboveCases j ?_ (fun i'' => ?_) i'
  · intro r
    simp only [polyBlockLin_apply, polyBlockEmbed, polyAngularField, polyFlattenEquiv_polyIndex,
      Fin.insertNth_apply_same, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      (polyIndex_injective m j).eq_iff, angularField, map_sub, map_smul]
    simp [euclideanSpaceEquiv]
  · intro r
    simp only [polyBlockLin_apply, polyBlockEmbed, polyAngularField, polyFlattenEquiv_polyIndex,
      Fin.insertNth_apply_succAbove, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      hne, ↓reduceIte, Pi.zero_apply]
    simp

theorem hasFDerivAt_polyBlockEmbed (j : Fin (N + 1)) (ρ : Fin (N + 1) → ℝ)
    (y : (i : Fin N) → unitSphere (m (j.succAbove i))) (v : EuclideanSpace ℝ (Fin (m j))) :
    HasFDerivAt (polyBlockEmbed m j ρ y) (polyBlockLin m j) v := by
  have h : polyBlockEmbed m j ρ y = fun u => polyBlockEmbed m j ρ y 0 + polyBlockLin m j u :=
    funext (polyBlockEmbed_eq j ρ y)
  rw [h]
  exact (polyBlockLin m j).hasFDerivAt.const_add _

theorem contDiff_polyBlockEmbed (j : Fin (N + 1)) (ρ : Fin (N + 1) → ℝ)
    (y : (i : Fin N) → unitSphere (m (j.succAbove i))) :
    ContDiff ℝ 1 (polyBlockEmbed m j ρ y) := by
  have h : polyBlockEmbed m j ρ y = fun u => polyBlockEmbed m j ρ y 0 + polyBlockLin m j u :=
    funext (polyBlockEmbed_eq j ρ y)
  rw [h]
  exact contDiff_const.add (polyBlockLin m j).contDiff

/-- The statement for `N + 1` blocks. -/
theorem integral_fderiv_polyAngularField_eq_zero_succ {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : EuclideanPoint (polyDim m) → V} {U : Set (EuclideanPoint (polyDim m))}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (ρ : Fin (N + 1) → ℝ)
    (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U) (j : Fin (N + 1)) {a b : Fin (m j)}
    (hab : a ≠ b) :
    ∫ q, fderiv ℝ G (polySphereRadialPoint m ρ q) (polyAngularField (polyIndex m j a)
      (polyIndex m j b) (polySphereRadialPoint m ρ q)) ∂polySphereMeasure m = 0 := by
  have hcont : Continuous fun q => fderiv ℝ G (polySphereRadialPoint m ρ q) (polyAngularField
      (polyIndex m j a) (polyIndex m j b) (polySphereRadialPoint m ρ q)) :=
    ((hG.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous
      (continuous_polySphereRadialPoint ρ) hS).clm_apply
      ((continuous_polyAngularField _ _).comp (continuous_polySphereRadialPoint ρ))
  have hmp := (measurePreserving_piFinSuccAbove (fun i => sphereMeasure (m i)) j).symm
    (MeasurableEquiv.piFinSuccAbove (fun i => unitSphere (m i)) j)
  have hc := hmp.integral_comp' (g := fun q : PolySphere m => fderiv ℝ G
    (polySphereRadialPoint m ρ q) (polyAngularField (polyIndex m j a) (polyIndex m j b)
      (polySphereRadialPoint m ρ q)))
  rw [polySphereMeasure, ← hc]
  have hint := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := Measure.pi fun i => sphereMeasure (m i)))
  simp only [Function.comp_def] at hint
  rw [integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have hU' : IsOpen (polyBlockEmbed m j ρ y ⁻¹' U) :=
    hU.preimage (contDiff_polyBlockEmbed j ρ y).continuous
  have hh : ContDiffOn ℝ 1 (G ∘ polyBlockEmbed m j ρ y) (polyBlockEmbed m j ρ y ⁻¹' U) :=
    hG.comp (contDiff_polyBlockEmbed j ρ y).contDiffOn fun _ hu => hu
  have hS' : ∀ ω : unitSphere (m j), ρ j • (ω : EuclideanSpace ℝ (Fin (m j))) ∈
      polyBlockEmbed m j ρ y ⁻¹' U := fun ω => by
    rw [mem_preimage, ← polySphereRadialPoint_insertNth]
    exact hS _
  have key := integral_fderiv_angularField_eq_zero hU' hh hS' hab
  change _ = (0 : V)
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hGd : DifferentiableAt ℝ G (polyBlockEmbed m j ρ y (ρ j • (ω : EuclideanSpace ℝ _))) :=
    (hG.contDiffAt (hU.mem_nhds (hS' ω))).differentiableAt one_ne_zero
  have heq : (MeasurableEquiv.piFinSuccAbove (fun i => unitSphere (m i)) j).symm (ω, y) =
      Fin.insertNth (α := fun i => unitSphere (m i)) j ω y := rfl
  dsimp only
  rw [heq, polySphereRadialPoint_insertNth,
    ((hGd.hasFDerivAt).comp _ (hasFDerivAt_polyBlockEmbed j ρ y _)).fderiv,
    ContinuousLinearMap.comp_apply, polyBlockLin_angularField j ρ y]

end Block

/-- **Angular derivatives integrate to zero on a product of spheres**: for `G` of class `C¹` on
an open set containing the product of spheres of radii `ρ_j`, and `a ≠ b` in the block `j`,
`∫_S DG(ρω)(L_{ab}(ρω)) dΣ(ω) = 0`, `L_{ab}(x) = x_a e_b − x_b e_a`. -/
theorem integral_fderiv_polyAngularField_eq_zero {N : ℕ} {m : Fin N → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : EuclideanPoint (polyDim m) → V}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    (ρ : Fin N → ℝ) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U) (j : Fin N) {a b : Fin (m j)}
    (hab : a ≠ b) :
    ∫ q, fderiv ℝ G (polySphereRadialPoint m ρ q) (polyAngularField (polyIndex m j a)
      (polyIndex m j b) (polySphereRadialPoint m ρ q)) ∂polySphereMeasure m = 0 := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := j.pos; omega⟩
  exact integral_fderiv_polyAngularField_eq_zero_succ hU hG ρ hS j hab

end CliffordAnalysis

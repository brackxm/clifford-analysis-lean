/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.CubeDivergence
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Piecewise-smooth domains: interior, boundary and faces

Plan item 7, stage 1: for finitely many singular
`(n + 1)`-cubes `φₖ` of `ℝ^{n+1}` (`ClassicalAnalysis/Forms/CubeStokes.lean`) with `det Dφₖ > 0` on
`I^{n+1}`, the facts about the domain `K = ⋃ₖ φₖ(I^{n+1})` that the Cauchy formulas need:

* `isCompact_cubeUnion` — `K` is compact; `cubeInterior p = (0, 1)ᵖ`, and
  `volume_cubeSet_diff_cubeInterior` — `Iᵖ` minus it is null;
* `isOpen_image_cubeInterior` — **the image of the open cube is open**, by the inverse function
  theorem;
* `interior_ae_eq_cubeUnion` — **`K` and its interior differ by a null set**, contained in the
  images of the boundaries of the cubes (null as `C¹` images of null sets);
* `exists_face_of_mem_support_cubeChainBoundary` — every cube of a boundary chain `∂c` is a face
  `σ ∘ Fᵢᵗ` of a cube `σ` of `c`; `image_subset_cubeUnion_of_mem_support` — so the faces of
  `∂(∑ₖ φₖ)` lie in `K`; `notMem_image_of_mem_support_cubeChainBoundary_single` — for one injective
  cube, the image of the open cube misses every face of the boundary.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace ClassicalAnalysis


/-- The open cube `(0, 1)ᵖ`. -/
def cubeInterior (p : ℕ) : Set (Fin p → ℝ) := Set.pi univ fun _ => Ioo 0 1

theorem cubeInterior_subset (p : ℕ) : cubeInterior p ⊆ cubeSet p := fun _ hu =>
  ⟨fun i => (hu i trivial).1.le, fun i => (hu i trivial).2.le⟩

theorem volume_cubeSet_diff_cubeInterior (p : ℕ) : volume (cubeSet p \ cubeInterior p) = 0 := by
  have h : (cubeInterior p) =ᵐ[volume] cubeSet p := by
    rw [cubeInterior, cubeSet, volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  exact (ae_eq_set.1 h).2

/-- The union of finitely many cube images is compact. -/
theorem isCompact_cubeUnion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}
    {ι : Type*} [Finite ι] (φ : ι → SingularCube E p) :
    IsCompact (⋃ k, (φ k).1 '' cubeSet p) :=
  isCompact_iUnion fun k => (isCompact_cubeSet _).image (φ k).2.continuous

variable {n : ℕ}

/-- **The image of the open cube is open**, for `φ` of class `C²` with `det Dφ > 0` on `I^{n+1}`. -/
theorem isOpen_image_cubeInterior (φ : SingularCube (Fin (n + 1) → ℝ) (n + 1))
    (hdet : ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ φ.1 u).det) :
    IsOpen (φ.1 '' cubeInterior (n + 1)) := by
  have hO : IsOpen (cubeInterior (n + 1)) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have hd : (fderiv ℝ φ.1 u).det ≠ 0 := (hdet u (cubeInterior_subset _ hu)).ne'
  have h0 : HasStrictFDerivAt φ.1 (fderiv ℝ φ.1 u) u :=
    (φ.2.contDiffAt (x := u)).hasStrictFDerivAt_fderiv (by norm_num)
  have hs : HasStrictFDerivAt φ.1
      ((fderiv ℝ φ.1 u).toContinuousLinearEquivOfDetNeZero hd : _ →L[ℝ] _) u := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact h0
  rw [← HasStrictFDerivAt.map_nhds_eq_of_equiv hs]
  exact image_mem_map (hO.mem_nhds hu)

/-- **The union of the cube images and its interior differ by a null set.** -/
theorem interior_ae_eq_cubeUnion {ι : Type*} [Fintype ι]
    (φ : ι → SingularCube (Fin (n + 1) → ℝ) (n + 1))
    (hdet : ∀ k, ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det) :
    interior (⋃ k, (φ k).1 '' cubeSet (n + 1)) =ᵐ[volume] ⋃ k, (φ k).1 '' cubeSet (n + 1) := by
  refine ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 interior_subset, measure_empty], ?_⟩
  refine measure_mono_null (t := ⋃ k, (φ k).1 '' (cubeSet (n + 1) \ cubeInterior (n + 1)))
    ?_ (measure_iUnion_null fun k => addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume ((φ k).2.differentiable (by norm_num)).differentiableOn
      (volume_cubeSet_diff_cubeInterior _))
  rintro y ⟨hy, hyi⟩
  obtain ⟨k, u, hu, rfl⟩ := by simpa only [mem_iUnion, mem_image] using hy
  refine mem_iUnion.2 ⟨k, u, ⟨hu, fun hui => hyi ?_⟩, rfl⟩
  exact interior_maximal (subset_iUnion_of_subset k (image_mono (cubeInterior_subset _)))
    (isOpen_image_cubeInterior (φ k) (hdet k)) ⟨u, hui, rfl⟩


/-- **Every singular cube of `∂c` is a face** `σ ∘ Fᵢᵗ`, `t ∈ {0, 1}`, of a cube `σ` of `c`. -/
theorem exists_face_of_mem_support_cubeChainBoundary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℕ} {c : CubeChain E (p + 1)} {τ : SingularCube E p}
    (hτ : τ ∈ (cubeChainBoundary c).support) :
    ∃ σ ∈ c.support, ∃ i, ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ τ = σ.face i t := by
  classical
  by_contra hne
  simp only [not_exists, not_and] at hne
  refine Finsupp.mem_support_iff.1 hτ ?_
  rw [cubeChainBoundary, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [Finsupp.smul_apply, singularCubeBoundary, Finset.sum_apply']
  rw [Finset.sum_eq_zero fun i _ => ?_, smul_zero]
  rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (hne σ hσ i 1 (Or.inr rfl)),
    Finsupp.single_eq_of_ne (hne σ hσ i 0 (Or.inl rfl)), sub_zero]


/-- **The faces of the boundary chain lie in the domain**: every singular cube of
`∂(∑ₖ φₖ)` maps `Iⁿ` into `⋃ₖ φₖ(I^{n+1})`. -/
theorem image_subset_cubeUnion_of_mem_support {ι : Type*} [Fintype ι]
    (φ : ι → SingularCube (Fin (n + 1) → ℝ) (n + 1)) {τ : SingularCube (Fin (n + 1) → ℝ) n}
    (hτ : τ ∈ (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1)).support) :
    τ.1 '' cubeSet n ⊆ ⋃ k, (φ k).1 '' cubeSet (n + 1) := by
  classical
  obtain ⟨σ, hσ, i, t, ht, rfl⟩ := exists_face_of_mem_support_cubeChainBoundary hτ
  have hσφ : ∃ k, σ = φ k := by
    by_contra hne
    simp only [not_exists] at hne
    refine Finsupp.mem_support_iff.1 hσ ?_
    rw [Finset.sum_apply']
    exact Finset.sum_eq_zero fun k _ => Finsupp.single_eq_of_ne (hne k)
  obtain ⟨k, rfl⟩ := hσφ
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact mem_iUnion.2 ⟨k, _, cubeFace_mem_cubeSet i ht' hu, rfl⟩

/-- **A point of the open cube is on no face of the boundary**: for `φ` injective on `I^{n+1}`,
`φ(u)`, `u ∈ (0, 1)^{n+1}`, lies on no singular cube of `∂φ`. -/
theorem notMem_image_of_mem_support_cubeChainBoundary_single
    {φ : SingularCube (Fin (n + 1) → ℝ) (n + 1)} (hinj : InjOn φ.1 (cubeSet (n + 1)))
    {u : Fin (n + 1) → ℝ} (hu : u ∈ cubeInterior (n + 1)) {τ : SingularCube (Fin (n + 1) → ℝ) n}
    (hτ : τ ∈ (cubeChainBoundary (Finsupp.single φ 1)).support) : φ.1 u ∉ τ.1 '' cubeSet n := by
  classical
  obtain ⟨σ, hσ, i, t, ht, rfl⟩ := exists_face_of_mem_support_cubeChainBoundary hτ
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hσ
  subst hσ
  rintro ⟨y, hy, hyu⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h := hinj (cubeFace_mem_cubeSet i ht' hy) (cubeInterior_subset _ hu) hyu
  have hi := hu i trivial
  rw [← h] at hi
  simp only [cubeFace, Fin.insertNth_apply_same, mem_Ioo] at hi
  rcases ht with rfl | rfl
  · exact lt_irrefl _ hi.1
  · exact lt_irrefl _ hi.2

end ClassicalAnalysis

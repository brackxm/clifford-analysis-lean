/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Grid.GridDifference
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The graph Laplacian and the grid `ℤᵐ`

[BDeSSV09b, §2, Definition 1, p. 58]: on a locally finite graph the discrete Laplacian is
`Δf(x) = ∑_{y ∼ x} (f(y) − f(x)) = ∑_{y ∼ x} f(y) − (#𝒩ₓ) f(x)`. Here:

* `graphLaplacian`, `graphLaplacian_eq` — the two forms;
* `gridGraph m` — the graph of `ℤᵐ`, `x ∼ x ± eⱼ`; `card_neighborFinset_gridGraph` — each vertex
  has `2m` neighbours (`m ≥ 1`); `graphLaplacian_gridGraph` — **its Laplacian is the star
  Laplacian** (2);
* `pi_single_eq_prod`, `pi_single_sub_eq_prod` — `δ(x) = ∏ⱼ δ_{0xⱼ}`, `δ(x − y) = ∏ⱼ δ_{xⱼyⱼ}`
  ((4)–(5), p. 64).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-! ## The graph Laplacian -/

section Graph

variable {V M : Type*} [AddCommGroup M] (G : SimpleGraph V) [G.LocallyFinite]

/-- **The discrete Laplacian of a graph** [BDeSSV09b, Definition 1, p. 58]:
`Δf(x) = ∑_{y ∼ x} (f(y) − f(x))`. -/
def graphLaplacian (f : V → M) (x : V) : M :=
  ∑ y ∈ G.neighborFinset x, (f y - f x)

/-- **[BDeSSV09b, Definition 1], p. 58**: `Δf(x) = ∑_{y ∼ x} f(y) − (#𝒩ₓ) f(x)`. -/
theorem graphLaplacian_eq (f : V → M) (x : V) :
    graphLaplacian G f x = ∑ y ∈ G.neighborFinset x, f y - (G.neighborFinset x).card • f x := by
  rw [graphLaplacian, sum_sub_distrib, sum_const]

end Graph

/-! ## The grid graph -/

variable {m : ℕ}

/-- **The graph of the grid `ℤᵐ`**: `x ∼ x ± eⱼ`. -/
def gridGraph (m : ℕ) : SimpleGraph (Fin m → ℤ) where
  Adj x y := ∃ j, y = x + gridUnit j ∨ y = x - gridUnit j
  symm := ⟨fun x y => by
    rintro ⟨j, h | h⟩
    · exact ⟨j, Or.inr (by rw [h]; abel)⟩
    · exact ⟨j, Or.inl (by rw [h]; abel)⟩⟩
  loopless := ⟨fun x => by
    rintro ⟨j, h | h⟩
    · have := congrFun h j; simp at this
    · have := congrFun h j; simp at this; omega⟩

theorem gridGraph_adj {x y : Fin m → ℤ} :
    (gridGraph m).Adj x y ↔ ∃ j, y = x + gridUnit j ∨ y = x - gridUnit j := Iff.rfl

/-- The neighbours `x ± eⱼ` of `x`. -/
def gridNeighbours (x : Fin m → ℤ) : Finset (Fin m → ℤ) :=
  univ.image (fun j => x + gridUnit j) ∪ univ.image (fun j => x - gridUnit j)

theorem mem_gridNeighbours {x y : Fin m → ℤ} :
    y ∈ gridNeighbours x ↔ (gridGraph m).Adj x y := by
  simp only [gridNeighbours, mem_union, mem_image, mem_univ, true_and, gridGraph_adj]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨j, Or.inr rfl⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

instance : (gridGraph m).LocallyFinite := fun x =>
  Fintype.ofFinset (gridNeighbours x) fun _ => by
    rw [mem_gridNeighbours, SimpleGraph.mem_neighborSet]

theorem neighborFinset_gridGraph (x : Fin m → ℤ) :
    (gridGraph m).neighborFinset x = gridNeighbours x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, mem_gridNeighbours]

theorem gridUnit_injective : Function.Injective (gridUnit (m := m)) := fun j k h => by
  by_contra hjk
  have := congrFun h j
  simp [gridUnit, hjk] at this

theorem disjoint_gridNeighbours (x : Fin m → ℤ) :
    Disjoint (univ.image fun j => x + gridUnit j) (univ.image fun j => x - gridUnit j) := by
  rw [Finset.disjoint_left]
  simp only [mem_image, mem_univ, true_and, not_exists]
  rintro _ ⟨j, rfl⟩ k h
  have := congrFun h j
  by_cases hjk : k = j
  · subst hjk; simp at this; omega
  · simp [gridUnit, hjk] at this

/-- **Each vertex of `ℤᵐ` has `2m` neighbours**. -/
theorem card_neighborFinset_gridGraph (x : Fin m → ℤ) :
    ((gridGraph m).neighborFinset x).card = 2 * m := by
  rw [neighborFinset_gridGraph, gridNeighbours, card_union_of_disjoint (disjoint_gridNeighbours x),
    card_image_of_injective _ fun j k h => gridUnit_injective (add_left_cancel h),
    card_image_of_injective _ fun j k h => gridUnit_injective (sub_right_injective h),
    card_univ, Fintype.card_fin]
  ring

/-- **The graph Laplacian of `ℤᵐ` is the star Laplacian** [BDeSSV09b, (2), p. 58]:
`∑_{y ∼ x} (f(y) − f(x)) = ∑ⱼ (f(x + eⱼ) + f(x − eⱼ)) − 2m f(x)`. -/
theorem graphLaplacian_gridGraph {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : graphLaplacian (gridGraph m) f x = gridStarLaplacian f x := by
  rw [graphLaplacian_eq, card_neighborFinset_gridGraph, gridStarLaplacian,
    neighborFinset_gridGraph, gridNeighbours, sum_union (disjoint_gridNeighbours x),
    sum_image fun j _ k _ h => gridUnit_injective (add_left_cancel h),
    sum_image fun j _ k _ h => gridUnit_injective (sub_right_injective h), sum_add_distrib]

/-! ## The discrete delta -/

/-- **`δ(x) = ∏ⱼ δ_{0xⱼ}`** [BDeSSV09b, (4), p. 64]. -/
theorem pi_single_eq_prod {R : Type*} [CommSemiring R] (x : Fin m → ℤ) :
    (Pi.single 0 1 : (Fin m → ℤ) → R) x = ∏ j, if x j = 0 then 1 else 0 := by
  classical
  rw [prod_boole, Pi.single_apply]
  simp [funext_iff]

/-- **`δ(x − y) = ∏ⱼ δ_{xⱼyⱼ}`** [BDeSSV09b, (5), p. 64]. -/
theorem pi_single_sub_eq_prod {R : Type*} [CommSemiring R] (x y : Fin m → ℤ) :
    (Pi.single 0 1 : (Fin m → ℤ) → R) (x - y) = ∏ j, if x j = y j then 1 else 0 := by
  rw [pi_single_eq_prod]
  simp [sub_eq_zero]

end ClassicalAnalysis

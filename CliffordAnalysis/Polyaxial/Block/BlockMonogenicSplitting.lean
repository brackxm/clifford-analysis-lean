/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockMonogenicDimension
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialProjection
public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereMonogenicKernel
public import CliffordAnalysis.Polyaxial.Block.BlockLaurentProfile

/-!
# The splitting of `M⁺(m; s)` along the `M⁺_{(k)}`, `N` blocks

[DSS92, II.4, (4.1)–(4.2), p. 256]: for `ℝ^m = ℝ^{m₁} × ℝ^{m₂}`, every `P_s ∈ M⁺(m; s)` is
`∑_{k+l≤s} M_{k,l}` with `M_{k,l}` a radial factor times an element of `M⁺_{(k,l)}`, so that
`M⁺(m; s)` splits along the `M⁺_{(k,l)}`. This file gives the splitting for `N` blocks through
the projections `Π_{(k)}` of `Spherical/Polyaxial/PolyaxialProjection.lean`: the piece of degree `(k)` is
`W_{s,(k)} = M⁺(m; s) ∩ D_{(k)}`, `D_{(k)}` the polynomials `∑_{i,σ} r^{2i} x^σ P_{i,σ}` with
`P_{i,σ} ∈ M⁺_{(k)}` (`polyaxialDegreeSpace`).

* `polyMonogenicSplitPiece m s k` — the piece `W_{s,(k)}`.
* `polyaxialProjection_mem_homogeneousMonogenic` — `Π_{(k)}` preserves `M⁺(m; s)`.
* `iSup_polyMonogenicSplitPiece`, `iSupIndep_polyMonogenicSplitPiece` — **the splitting**:
  `M⁺(m; s) = ⊕_{(k)} W_{s,(k)}`.
* `polyMonogenicSplitPiece_eq_bot` — `W_{s,(k)} = 0` unless `|k| ≤ s`;
  `polyMonogenicSplitPiece_sum_eq` — `W_{|k|,(k)} = M⁺_{(k)}`, the member with radial factor `1`.
* `polyaxialFischerPiece_mem_homogeneous`, `cliffordHomogeneousComponent_of_mem_degreeSpace`,
  `blockMonogenicSubmodule_polyBlock` — the degrees of the pieces `r^{2i} x^σ P`, and
  `M⁺_{(k)}` of `Polynomial/PolyaxialFischer.lean` is `polySepMonogenicSubmodule`.

## Deviations from the source

The pieces are defined as intersections, not as images of explicit radial factors: the source's
`M_{k,l}` of (4.1) are `Π_{(k,l)} P_s`, and Lemma 4.3 describes them through Jacobi polynomials
(for two blocks, `Spherical/Polyaxial/SeparatelyMonogenicBasis.lean`). The dimension
`dim W_{s,(k)} = ((N − 1) multichoose (s − |k|)) dim M⁺_{(k)}`, which the count
`finrank_homogeneousMonogenic_eq_sum_polySepMonogenic` suggests, is
`Polyaxial/Block/BlockMonogenicSplittingDimension.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- `M⁺_{(k)}` of `Polynomial/PolyaxialFischer.lean` over the blocks `polyBlock m` is
`polySepMonogenicSubmodule`. -/
theorem blockMonogenicSubmodule_polyBlock (m k : Fin N → ℕ) :
    blockMonogenicSubmodule (polyBlock m) k = polySepMonogenicSubmodule m k := by
  ext P
  rw [mem_polySepMonogenicSubmodule]
  rfl

/-- **The pieces of the splitting of `M⁺(m; s)`**: `W_{s,(k)} = M⁺(m; s) ∩ D_{(k)}`, `D_{(k)}` the
polynomials `∑_{i,σ} r^{2i} x^σ P_{i,σ}` with `P_{i,σ} ∈ M⁺_{(k)}` (`polyaxialDegreeSpace`): the
homogeneous monogenics of degree `s` that are radial factors times elements of `M⁺_{(k)}`. -/
def polyMonogenicSplitPiece (m : Fin N → ℕ) (s : ℕ) (k : Fin N → ℕ) :
    Submodule ℝ (CliffordPolynomial (polyDim m)) :=
  homogeneousMonogenicSubmodule (polyDim m) s ⊓ polyaxialDegreeSpace (polyBlock m) k

variable (hm : ∀ j, 0 < m j)
include hm

/-- `Π_{(k)}` preserves the homogeneous monogenics of degree `s`. -/
theorem polyaxialProjection_mem_homogeneousMonogenic {s : ℕ} {f : CliffordPolynomial (polyDim m)}
    (hf : f ∈ homogeneousMonogenicSubmodule (polyDim m) s) (k : Fin N → ℕ) :
    polyaxialProjection (polyBlock m) k f ∈ homogeneousMonogenicSubmodule (polyDim m) s := by
  rw [mem_homogeneousMonogenicSubmodule] at hf ⊢
  refine ⟨mem_homogeneous_of_polynomialEuler_eq ?_,
    polynomialMonogenic_polyaxialProjection (polyBlock_disjoint m) (polyBlock_nonempty hm)
      polyBlock_cover k hf.2⟩
  rw [polynomialEuler_eq_sum_blockEuler_polyBlock]
  simp only [← polyaxialProjection_blockEuler (polyBlock_disjoint m) (polyBlock_nonempty hm)]
  rw [← map_sum, ← polynomialEuler_eq_sum_blockEuler_polyBlock,
    polynomialEuler_eq_nsmul_of_mem_homogeneous hf.1, map_nsmul, Nat.cast_smul_eq_nsmul]

/-- **The pieces exhaust `M⁺(m; s)`**: `M⁺(m; s) = ∑_{(k)} W_{s,(k)}`, through
`f = ∑_{(k)} Π_{(k)} f`. -/
theorem iSup_polyMonogenicSplitPiece (s : ℕ) :
    ⨆ k, polyMonogenicSplitPiece m s k = homogeneousMonogenicSubmodule (polyDim m) s := by
  refine le_antisymm (iSup_le fun k => inf_le_left) fun f hf => ?_
  obtain ⟨hfin, hsum⟩ := polyaxialProjection_finsum (polyBlock_disjoint m)
    (polyBlock_nonempty hm) f
  rw [← hsum, finsum_eq_sum _ hfin]
  exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k
    ⟨polyaxialProjection_mem_homogeneousMonogenic hm hf k,
      polyaxialProjection_mem (polyBlock_disjoint m) (polyBlock_nonempty hm) k f⟩

/-- **The pieces are independent**: `W_{s,(k)} ∩ ∑_{(l) ≠ (k)} W_{s,(l)} = 0`, since `Π_{(k)}` is
the identity on `W_{s,(k)}` and kills the `W_{s,(l)}`. Together with
`iSup_polyMonogenicSplitPiece`, `M⁺(m; s) = ⊕_{(k)} W_{s,(k)}`. -/
theorem iSupIndep_polyMonogenicSplitPiece (s : ℕ) :
    iSupIndep fun k => polyMonogenicSplitPiece m s k := by
  intro k
  rw [Submodule.disjoint_def]
  intro f hk hl
  have h1 : polyaxialProjection (polyBlock m) k f = f := by
    rw [polyaxialProjection_of_mem_degreeSpace (polyBlock_disjoint m) (polyBlock_nonempty hm) k k
      hk.2]
    simp
  have hle : (⨆ l, ⨆ (_ : l ≠ k), polyMonogenicSplitPiece m s l) ≤
      LinearMap.ker (polyaxialProjection (polyBlock m) k) :=
    iSup₂_le fun l hlk g hg => by
      rw [LinearMap.mem_ker, polyaxialProjection_of_mem_degreeSpace (polyBlock_disjoint m)
        (polyBlock_nonempty hm) k l hg.2]
      simp [hlk]
  have h2 := hle hl
  rw [LinearMap.mem_ker, h1] at h2
  exact h2

omit hm in
/-- A piece `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`, is homogeneous of degree
`|k| + ∑ⱼ (2 i_j + σ_j)`. -/
theorem polyaxialFischerPiece_mem_homogeneous {k : Fin N → ℕ} {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k) (i : Fin N →₀ ℕ) (σ : Fin N → Bool) :
    polyaxialFischerPiece (polyBlock m) i σ P ∈
      homogeneousCliffordSubmodule (polyDim m) (∑ j, (2 * i j + (σ j).toNat + k j)) := by
  refine mem_homogeneous_of_polynomialEuler_eq ?_
  rw [polynomialEuler_eq_sum_blockEuler_polyBlock, Finset.sum_congr rfl fun j _ =>
    blockEuler_polyaxialFischerPiece (polyBlock_disjoint m) k (fun j => (hP j).2) i σ j,
    ← Finset.sum_smul, ← Nat.cast_sum]

omit hm in
/-- **The degree-`s` component of a polynomial of spherical degree `(k)` vanishes for
`s < |k|`.** -/
theorem cliffordHomogeneousComponent_of_mem_degreeSpace {k : Fin N → ℕ} {s : ℕ}
    (hs : s < ∑ j, k j) {f : CliffordPolynomial (polyDim m)}
    (hf : f ∈ polyaxialDegreeSpace (polyBlock m) k) : cliffordHomogeneousComponent s f = 0 := by
  refine Submodule.iSup_induction _ (motive := fun f => cliffordHomogeneousComponent s f = 0) hf
    (fun p x hx => ?_) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  obtain ⟨P, hP, rfl⟩ := hx
  rw [cliffordHomogeneousComponent_of_mem (polyaxialFischerPiece_mem_homogeneous hP p.1 p.2) s]
  have : ∑ j, k j ≤ ∑ j, (2 * p.1 j + (p.2 j).toNat + k j) :=
    Finset.sum_le_sum fun j _ => Nat.le_add_left _ _
  have hne : s ≠ ∑ j, (2 * p.1 j + (p.2 j).toNat + k j) := by omega
  simp only [hne, ↓reduceIte]

omit hm in
/-- **No piece below the degree**: `W_{s,(k)} = 0` for `s < |k|`; the splitting runs over
`|k| ≤ s`. -/
theorem polyMonogenicSplitPiece_eq_bot {k : Fin N → ℕ} {s : ℕ} (hs : s < ∑ j, k j) :
    polyMonogenicSplitPiece m s k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  have h := cliffordHomogeneousComponent_of_mem
    ((mem_homogeneousMonogenicSubmodule f).1 hf.1).1 s
  simp only [↓reduceIte] at h
  rw [cliffordHomogeneousComponent_of_mem_degreeSpace hs hf.2] at h
  exact h.symm

omit hm in
/-- **The member of codegree `0`**: `W_{|k|,(k)} = M⁺_{(k)}`, the radial factor being `1`
([DSS92, II.4, (4.1), p. 256, the sum with `i + j = 0`]). -/
theorem polyMonogenicSplitPiece_sum_eq (k : Fin N → ℕ) :
    polyMonogenicSplitPiece m (∑ j, k j) k = polySepMonogenicSubmodule m k := by
  refine le_antisymm (fun f hf => ?_)
    (fun P hP => ⟨polySepMonogenicSubmodule_le_homogeneousMonogenic m k hP, ?_⟩)
  · have hhom := ((mem_homogeneousMonogenicSubmodule f).1 hf.1).1
    have hf' : f = cliffordHomogeneousComponent (∑ j, k j) f := by
      rw [cliffordHomogeneousComponent_of_mem hhom]
      simp only [↓reduceIte]
    rw [hf', ← blockMonogenicSubmodule_polyBlock]
    refine Submodule.iSup_induction _ (motive := fun f => cliffordHomogeneousComponent
      (∑ j, k j) f ∈ blockMonogenicSubmodule (polyBlock m) k) hf.2 (fun p x hx => ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    obtain ⟨P, hP, rfl⟩ := hx
    rw [cliffordHomogeneousComponent_of_mem (polyaxialFischerPiece_mem_homogeneous hP p.1 p.2)]
    split_ifs with h
    · have h0 : ∀ j, 2 * p.1 j + (p.2 j).toNat = 0 := by
        intro j
        have hle : ∀ j ∈ (Finset.univ : Finset (Fin N)), k j ≤ 2 * p.1 j + (p.2 j).toNat + k j :=
          fun j _ => Nat.le_add_left _ _
        have := (Finset.sum_eq_sum_iff_of_le hle).1 h j (Finset.mem_univ _)
        omega
      have hi : p.1 = 0 := Finsupp.ext fun j => by have := h0 j; simp; omega
      have hσ : p.2 = fun _ => false := funext fun j => by
        have := h0 j
        cases hj : p.2 j
        · rfl
        · rw [hj] at this
          simp at this
      rw [hi, hσ, polyaxialFischerPiece_zero, blockPositionMonomial_false]
      exact hP
    · exact Submodule.zero_mem _
  · rw [← blockMonogenicSubmodule_polyBlock] at hP
    have := polyaxialFischerPiece_mem_degreeSpace (M := polyBlock m) 0 (fun _ => false) hP
    rwa [polyaxialFischerPiece_zero, blockPositionMonomial_false] at this

end CliffordAnalysis

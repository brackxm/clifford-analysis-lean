/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockMonogenicSplittingDimension
public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicBasis

/-!
# Two blocks: the Jacobi factors give the splitting by `Π_{(k,l)}`

[DSS92, II.4, (4.1)–(4.2), p. 256, Lemmas 4.3–4.4, pp. 256–260, Theorem 4.5, p. 262]: for
`ℝ^m = ℝ^{m₁} × ℝ^{m₂}` the members of the splitting of `M⁺(m; s)` are `S_{s,k,l} M⁺_{(k,l)}`,
`S_{s,k,l}` the Jacobi factor (`jacobiFactor`, `Spherical/Polyaxial/SeparatelyMonogenicBasis.lean`). The
`N`-block splitting of `Polyaxial/Block/BlockMonogenicSplitting.lean` defines the members as
`W_{s,(k)} = M⁺(m; s) ∩ D_{(k)}`. This file identifies the two for `N = 2`.

* `polyBlock_two_eq_twoBlocks` — the blocks of `![a + 1, b + 1]` are `twoBlocks (a + 1) (b + 1)`.
* `sepSpan_le_polyaxialDegreeSpace` — the span `W_{k,l,c}` of the pieces `x^σ r^{2i} f`,
  `f ∈ M⁺_{(k,l)}`, lies in `D_{(k,l)}`.
* `finrank_map_jacobiFactorLinearMap` — `dim S_{s,k,l} M⁺_{(k,l)} = dim M⁺_{(k,l)}`.
* `map_jacobiFactorLinearMap_eq_polyMonogenicSplitPiece` — **the identification**: for
  `k + l ≤ s`, `S_{s,k,l} M⁺_{(k,l)} = W_{s,(k,l)}`.

## Deviations from the source

The blocks have dimensions `a + 1`, `b + 1`. The equality is proved by inclusion and equal
dimensions (`finrank_polyMonogenicSplitPiece`, weight `1 multichoose (s − k − l) = 1`), not by
comparing the Jacobi recurrence with `Π_{(k,l)}` directly.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

/-- The blocks of `![a + 1, b + 1]` are `twoBlocks (a + 1) (b + 1)`. -/
theorem polyBlock_two_eq_twoBlocks (a b : ℕ) :
    polyBlock (fun j => ![a, b] j + 1) = twoBlocks (a + 1) (b + 1) := by
  funext j
  fin_cases j
  · exact polyBlock_two_zero a b
  · exact polyBlock_two_one a b

/-- The pieces `x^σ r^{2i} f`, `f ∈ M⁺_{(k,l)}`, have spherical degree `(k, l)`:
`W_{k,l,c} ⊆ D_{(k,l)}`. -/
theorem sepSpan_le_polyaxialDegreeSpace (a b k l c : ℕ) :
    sepSpan (a + 1) (b + 1) k l c ≤
      polyaxialDegreeSpace (polyBlock (fun j => ![a, b] j + 1)) ![k, l] := by
  rw [polyBlock_two_eq_twoBlocks]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, j, e₁, e₂, f, hf, -, rfl⟩
  exact polyaxialFischerPiece_mem_degreeSpace _ _ (mem_blockMonogenicSubmodule_of_mem hf)

/-- `f ↦ S_{s,k,l} f` preserves the dimension of `M⁺_{(k,l)}`. -/
theorem finrank_map_jacobiFactorLinearMap (a b : ℕ) {s k l : ℕ} (hkl : k + l ≤ s) :
    Module.finrank ℝ ((separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
      (secondBlock (a + 1) (b + 1)) k l).map
        (jacobiFactorLinearMap (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) s k l)) =
      Module.finrank ℝ (separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
        (secondBlock (a + 1) (b + 1)) k l) := by
  set g := (jacobiFactorLinearMap (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1))
    s k l).domRestrict (separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
      (secondBlock (a + 1) (b + 1)) k l)
  have hinj : Function.Injective g := by
    intro x y hxy
    have h0 : jacobiFactorLinearMap (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1))
        s k l (x.1 - y.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hxy
    exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_jacobiFactor_eq_zero (Nat.succ_pos a)
      (Nat.succ_pos b) (sub_mem x.2 y.2) hkl h0))
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective g hinj).finrank_eq.symm

/-- **For two blocks the Jacobi construction is the splitting by `Π_{(k,l)}`** [DSS92, II.4,
(4.1)–(4.2), p. 256, Lemma 4.3, pp. 256–258, Theorem 4.5, p. 262]: for `ℝ^{a+1} × ℝ^{b+1}` and
`k + l ≤ s`, `S_{s,k,l} M⁺_{(k,l)}` (`jacobiFactor`, Lemma 4.4 corrected) is
`W_{s,(k,l)} = M⁺(m; s) ∩ D_{(k,l)}`. The inclusion is `jacobiFactor_mem` and
`jacobiFactor_mem_sepSpan`; equality, since both have dimension `dim M⁺_{(k,l)}`
(`eq_zero_of_jacobiFactor_eq_zero`, `finrank_polyMonogenicSplitPiece` with weight
`1 multichoose (s − k − l) = 1`). -/
theorem map_jacobiFactorLinearMap_eq_polyMonogenicSplitPiece (a b : ℕ) {s k l : ℕ}
    (hkl : k + l ≤ s) :
    (separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1))
        k l).map
      (jacobiFactorLinearMap (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) s k l) =
      polyMonogenicSplitPiece (fun j => ![a, b] j + 1) s ![k, l] := by
  have hm : ∀ j, 0 < (fun j => ![a, b] j + 1) j := fun j => Nat.succ_pos _
  have hle : (separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
      (secondBlock (a + 1) (b + 1)) k l).map
        (jacobiFactorLinearMap (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1))
          s k l) ≤ polyMonogenicSplitPiece (fun j => ![a, b] j + 1) s ![k, l] := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨jacobiFactor_mem firstBlock_disjoint_secondBlock firstBlock_union_secondBlock hf hkl,
      sepSpan_le_polyaxialDegreeSpace a b k l _ (jacobiFactor_mem_sepSpan hf hkl)⟩
  have hFD : FiniteDimensional ℝ (polyMonogenicSplitPiece (fun j => ![a, b] j + 1) s ![k, l]) :=
    have := finiteDimensional_homogeneousClifford
      (polyDim_pos_of_pos hm (by norm_num : 0 < 2)) s
    Submodule.finiteDimensional_of_le
      (S₂ := (homogeneousCliffordSubmodule (polyDim fun j => ![a, b] j + 1) s).restrictScalars ℝ)
      (fun f hf => ((mem_homogeneousMonogenicSubmodule f).1 hf.1).1)
  refine @Submodule.eq_of_le_of_finrank_eq ℝ (CliffordPolynomial (polyDim fun j => ![a, b] j + 1))
    _ _ _ _ _ hFD hle ?_
  have hsum : ∑ j, (![k, l] : Fin 2 → ℕ) j ≤ s := by simpa using hkl
  have h1 := finrank_map_jacobiFactorLinearMap a b hkl
  have h2 := finrank_polyMonogenicSplitPiece (by norm_num) ![a, b] hsum
  rw [polySepMonogenicSubmodule_two] at h2
  have hw : ∀ t, ((Nat.succ 0).succ - 1).multichoose t = 1 := fun t => Nat.multichoose_one t
  simp only [hw, one_mul] at h2
  exact h1.trans h2.symm

end CliffordAnalysis

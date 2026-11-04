/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockMonogenicSplitting

/-!
# The splitting of `M⁺(m; s)` with dimensions, `N` blocks

[DSS92, II.4, (4.1)–(4.2), p. 256, and Lemma 4.2, p. 255]: `M⁺(m; s)` splits along the
`M⁺_{(k)}`, `|k| ≤ s`, each `M⁺_{(k)}` entering with as many radial factors of degree `s − |k|`
as there are monomials of that degree in `N − 1` variables. `Polyaxial/Block/BlockMonogenicSplitting.lean`
gives the splitting `M⁺(m; s) = ⊕_{(k)} W_{s,(k)}`; this file computes the dimensions.

* `polyRadialIndex`, `polyRadialIndex_degree`, `polyRadialIndex_of_degree`,
  `card_antidiagonalTuple` — the indices `(i, σ)` of the pieces `r^{2i} x^σ` of degree `c` are
  the `x ∈ ℕᴺ` with `|x| = c` (`x_j = 2 i_j + σ_j`), `N multichoose c` of them.
* `polyDegreePart m k c` — the part of `D_{(k)}` homogeneous of degree `|k| + c`;
  `polyDegreePartMap`, `polyDegreePartMap_injective`, `polyDegreePart_le_range` — it is
  `⊕_{2|i|+|σ|=c} r^{2i} x^σ M⁺_{(k)}` (uniqueness of the block Fischer decomposition);
  `finrank_polyDegreePart` — `dim = (N multichoose c) dim M⁺_{(k)}`.
* `polynomialDirac_mem_polyDegreePart`, `polyMonogenicSplitPiece_eq_inf_ker` — `∂ₓ` maps the
  part `c + 1` to the part `c`, and `W_{|k|+c,(k)}` is its kernel on the part `c`;
  `finrank_polyDegreePart_succ_le`, `multichoose_mul_le_finrank_polyMonogenicSplitPiece` — by
  rank–nullity, `dim W_{|k|+c,(k)} ≥ ((N − 1) multichoose c) dim M⁺_{(k)}`.
* `finrank_biSup_eq_sum_of_iSupIndep` — dimensions add over independent subspaces.
* `finrank_polyMonogenicSplitPiece` — **the dimensions of the splitting**: for the blocks
  `ℝ^{a_j+1}` and `|k| ≤ s`, `dim W_{s,(k)} = ((N − 1) multichoose (s − |k|)) dim M⁺_{(k)}`; the
  lower bounds add up to `dim M⁺(m; s)` (`finrank_homogeneousMonogenic_eq_sum_polySepMonogenic`),
  so each is attained.
* `sum_polySepMonogenic_two_eq_sum_separatelyMonogenic` — for `N = 2` the `N`-block count is the
  two-block count of `finrank_homogeneousMonogenic_eq_sum_separatelyMonogenic`.

## Deviations from the source

The source builds the members `M_{k,l}` of (4.1) with explicit Jacobi factors (Lemmas 4.3–4.4, two
blocks); here the pieces `W_{s,(k)}` are intersections, and their dimensions come from
rank–nullity for `∂ₓ` together with the global count, not from explicit radial factors. The
radial factors themselves (a basis of the kernel of `∂ₓ` on the coefficient vectors indexed by
`|x| = s − |k|`) are not exhibited.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

open ClassicalAnalysis

section Index

variable {N : ℕ}

/-- The index `(i, σ)` of the piece `r^{2i} x^σ` of degree `x_j = 2 i_j + σ_j` in block `j`. -/
def polyRadialIndex (x : Fin N → ℕ) : (Fin N →₀ ℕ) × (Fin N → Bool) :=
  (Finsupp.equivFunOnFinite.symm fun j => x j / 2, fun j => decide (x j % 2 = 1))

/-- The degree of the index: `2 i_j + σ_j = x_j`. -/
theorem polyRadialIndex_degree (x : Fin N → ℕ) (j : Fin N) :
    2 * (polyRadialIndex x).1 j + ((polyRadialIndex x).2 j).toNat = x j := by
  simp only [polyRadialIndex, Finsupp.coe_equivFunOnFinite_symm]
  rcases Nat.mod_two_eq_zero_or_one (x j) with h | h <;> simp [h] <;> omega

theorem polyRadialIndex_injective : Function.Injective (polyRadialIndex (N := N)) := by
  intro x y h
  funext j
  rw [← polyRadialIndex_degree x j, ← polyRadialIndex_degree y j, h]

/-- Every index is `polyRadialIndex` of its degrees. -/
theorem polyRadialIndex_of_degree (p : (Fin N →₀ ℕ) × (Fin N → Bool)) :
    polyRadialIndex (fun j => 2 * p.1 j + (p.2 j).toNat) = p := by
  obtain ⟨i, σ⟩ := p
  refine Prod.ext (Finsupp.ext fun j => ?_) (funext fun j => ?_)
  · simp only [polyRadialIndex, Finsupp.coe_equivFunOnFinite_symm]
    obtain h | h : σ j = false ∨ σ j = true := by cases σ j <;> simp
    · rw [h]; simp
    · rw [h]; simp; omega
  · simp only [polyRadialIndex]
    obtain h | h : σ j = false ∨ σ j = true := by cases σ j <;> simp
    · simp [h]
    · simp [h, Nat.add_mod]

/-- The number of indices of degree `c` is `N multichoose c`. -/
theorem card_antidiagonalTuple (c : ℕ) : (Nat.antidiagonalTuple N c).card = N.multichoose c := by
  have h := sum_antidiagonalTuple_prod_multichoose N (fun _ => 1) c
  simp only [Nat.multichoose_one, Finset.prod_const_one, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

end Index


section Part

variable {N : ℕ} {m : Fin N → ℕ}

/-- **The part of degree `|k| + c` of `D_{(k)}`**: the homogeneous polynomials of degree
`|k| + c` of spherical degree `(k)`, the sums of `r^{2i} x^σ P_{i,σ}`, `2|i| + |σ| = c`. -/
def polyDegreePart (m k : Fin N → ℕ) (c : ℕ) : Submodule ℝ (CliffordPolynomial (polyDim m)) :=
  (homogeneousCliffordSubmodule (polyDim m) (∑ j, k j + c)).restrictScalars ℝ ⊓
    polyaxialDegreeSpace (polyBlock m) k

/-- The sum map `(P_x)_{|x| = c} ↦ ∑_x r^{2i(x)} x^{σ(x)} P_x` onto the part of degree
`|k| + c`. -/
def polyDegreePartMap (m k : Fin N → ℕ) (c : ℕ) :
    ((x : Nat.antidiagonalTuple N c) → blockMonogenicSubmodule (polyBlock m) k) →ₗ[ℝ]
      CliffordPolynomial (polyDim m) :=
  ∑ x : Nat.antidiagonalTuple N c, (polyaxialFischerPiece (polyBlock m) (polyRadialIndex x.1).1
    (polyRadialIndex x.1).2) ∘ₗ (blockMonogenicSubmodule (polyBlock m) k).subtype ∘ₗ
      LinearMap.proj x

theorem polyDegreePartMap_apply (k : Fin N → ℕ) (c : ℕ)
    (f : (x : Nat.antidiagonalTuple N c) → blockMonogenicSubmodule (polyBlock m) k) :
    polyDegreePartMap m k c f = ∑ x : Nat.antidiagonalTuple N c,
      polyaxialFischerPiece (polyBlock m) (polyRadialIndex x.1).1 (polyRadialIndex x.1).2
        (f x) := by
  simp [polyDegreePartMap]

variable (hm : ∀ j, 0 < m j)
include hm

/-- **The sum map is injective**: the block Fischer decomposition is unique, its pieces of
distinct indices being Fischer-orthogonal. -/
theorem polyDegreePartMap_injective (k : Fin N → ℕ) (c : ℕ) :
    Function.Injective (polyDegreePartMap m k c) := by
  intro f g hfg
  have hf : polyDegreePartMap m k c (f - g) = 0 := by
    have := (polyDegreePartMap m k c).map_sub f g
    rw [hfg, sub_self] at this
    exact this
  rw [← sub_eq_zero]
  generalize f - g = f at hf ⊢
  rw [polyDegreePartMap_apply] at hf
  funext x
  have h := congrArg (cliffordFischerInner (polyaxialFischerPiece (polyBlock m)
    (polyRadialIndex x.1).1 (polyRadialIndex x.1).2 (f x))) hf
  rw [cliffordFischerInner_sum_right, cliffordFischerInner_zero_right,
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun y _ hyx =>
      cliffordFischerInner_polyaxialFischerPiece_eq_zero (polyBlock_disjoint m)
        (polyBlock_nonempty hm)
        (t := ((polyRadialIndex x.1).1, (polyRadialIndex x.1).2, k))
        (t' := ((polyRadialIndex y.1).1, (polyRadialIndex y.1).2, k))
        (fun h => hyx (Subtype.ext (polyRadialIndex_injective (Prod.ext
          (congrArg Prod.fst h).symm (congrArg (fun t => t.2.1) h).symm))))
        (f x).2 (f y).2] at h
  have h0 := (cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff _).1
    (by rw [h, map_zero])
  exact Subtype.ext (polyaxialFischerPiece_injective (polyBlock_nonempty hm) _ _
    (h0.trans (map_zero _).symm))

omit hm in
/-- The sum map lands in the part of degree `|k| + c`. -/
theorem polyDegreePartMap_mem (k : Fin N → ℕ) (c : ℕ)
    (f : (x : Nat.antidiagonalTuple N c) → blockMonogenicSubmodule (polyBlock m) k) :
    polyDegreePartMap m k c f ∈ polyDegreePart m k c := by
  rw [polyDegreePartMap_apply]
  refine Submodule.sum_mem _ fun x _ => ⟨?_, polyaxialFischerPiece_mem_degreeSpace _ _ (f x).2⟩
  have h := polyaxialFischerPiece_mem_homogeneous (f x).2 (polyRadialIndex x.1).1
    (polyRadialIndex x.1).2
  have hdeg : ∑ j, (2 * (polyRadialIndex x.1).1 j + ((polyRadialIndex x.1).2 j).toNat + k j) =
      ∑ j, k j + c := by
    rw [Finset.sum_congr rfl fun j _ => by rw [polyRadialIndex_degree], Finset.sum_add_distrib,
      add_comm, (Nat.mem_antidiagonalTuple.1 x.2)]
  rw [hdeg] at h
  exact h

omit hm in
/-- **The sum map is onto the part of degree `|k| + c`**: the degree-`(|k| + c)` component of
a polynomial of spherical degree `(k)` collects its pieces with `2|i| + |σ| = c`. -/
theorem polyDegreePart_le_range (k : Fin N → ℕ) (c : ℕ) :
    polyDegreePart m k c ≤ LinearMap.range (polyDegreePartMap m k c) := by
  intro f hf
  have hf' : f = cliffordHomogeneousComponent (∑ j, k j + c) f := by
    rw [cliffordHomogeneousComponent_of_mem hf.1]
    simp only [↓reduceIte]
  rw [hf']
  refine Submodule.iSup_induction _ (motive := fun f => cliffordHomogeneousComponent
    (∑ j, k j + c) f ∈ LinearMap.range (polyDegreePartMap m k c)) hf.2 (fun p g hg => ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun g h hg hh => by rw [map_add]; exact Submodule.add_mem _ hg hh)
  obtain ⟨P, hP, rfl⟩ := hg
  rw [cliffordHomogeneousComponent_of_mem (polyaxialFischerPiece_mem_homogeneous hP p.1 p.2)]
  split_ifs with h
  · classical
    have hx : (fun j => 2 * p.1 j + (p.2 j).toNat) ∈ Nat.antidiagonalTuple N c := by
      rw [Nat.mem_antidiagonalTuple]
      rw [Finset.sum_add_distrib, add_comm] at h
      omega
    refine ⟨Pi.single ⟨_, hx⟩ ⟨P, hP⟩, ?_⟩
    rw [polyDegreePartMap_apply, Finset.sum_eq_single_of_mem ⟨_, hx⟩ (Finset.mem_univ _)
      fun y _ hy => by rw [Pi.single_eq_of_ne hy, ZeroMemClass.coe_zero, map_zero]]
    simp only [Pi.single_eq_same, polyRadialIndex_of_degree]
  · exact Submodule.zero_mem _

end Part


/-- The homogeneous Clifford polynomials of degree `d` on `ℝⁿ`, `n ≥ 1`, are finite-dimensional
over `ℝ`. -/
theorem finiteDimensional_homogeneousClifford {n : ℕ} (hn : 0 < n) (d : ℕ) :
    FiniteDimensional ℝ ((homogeneousCliffordSubmodule n d).restrictScalars ℝ) := by
  have h : 0 < Module.finrank ℝ (HomogeneousCliffordPolynomial n d) := by
    rw [finrank_homogeneousCliffordPolynomial_closedForm]
    exact Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))
  have : Module.Free ℝ ((homogeneousCliffordSubmodule n d).restrictScalars ℝ) :=
    Module.Free.of_divisionRing ℝ ((homogeneousCliffordSubmodule n d).restrictScalars ℝ)
  exact Module.finite_of_finrank_pos h

section Dimension

variable {N : ℕ} {m : Fin N → ℕ} (hm : ∀ j, 0 < m j) (hN : 0 < N)
include hm hN

theorem polyDim_pos_of_pos : 0 < polyDim m := by
  rw [polyDim_eq_sum]
  exact lt_of_lt_of_le (hm ⟨0, hN⟩) (Finset.single_le_sum (fun j _ => Nat.zero_le _)
    (Finset.mem_univ _))

/-- The parts `polyDegreePart m k c` are finite-dimensional. -/
theorem finiteDimensional_polyDegreePart (k : Fin N → ℕ) (c : ℕ) :
    FiniteDimensional ℝ (polyDegreePart m k c) :=
  have := finiteDimensional_homogeneousClifford (polyDim_pos_of_pos hm hN) (∑ j, k j + c)
  Submodule.finiteDimensional_of_le inf_le_left

/-- `M⁺_{(k)}` is finite-dimensional. -/
theorem finiteDimensional_blockMonogenicSubmodule (k : Fin N → ℕ) :
    FiniteDimensional ℝ (blockMonogenicSubmodule (polyBlock m) k) := by
  have := finiteDimensional_homogeneousClifford (polyDim_pos_of_pos hm hN) (∑ j, k j)
  refine Submodule.finiteDimensional_of_le
    (S₂ := (homogeneousCliffordSubmodule (polyDim m) (∑ j, k j)).restrictScalars ℝ)
    (fun P hP => ?_)
  rw [blockMonogenicSubmodule_polyBlock] at hP
  exact ((mem_homogeneousMonogenicSubmodule P).1
    (polySepMonogenicSubmodule_le_homogeneousMonogenic m k hP)).1

/-- **The part of degree `|k| + c` of `D_{(k)}` has dimension
`(N multichoose c) dim M⁺_{(k)}`**: it is `⊕_{2|i|+|σ|=c} r^{2i} x^σ M⁺_{(k)}`. -/
theorem finrank_polyDegreePart (k : Fin N → ℕ) (c : ℕ) :
    Module.finrank ℝ (polyDegreePart m k c) =
      N.multichoose c * Module.finrank ℝ (blockMonogenicSubmodule (polyBlock m) k) := by
  have := finiteDimensional_blockMonogenicSubmodule hm hN k
  have : Module.Free ℝ (blockMonogenicSubmodule (polyBlock m) k) :=
    Module.Free.of_divisionRing ℝ (blockMonogenicSubmodule (polyBlock m) k)
  have hr : LinearMap.range (polyDegreePartMap m k c) = polyDegreePart m k c :=
    le_antisymm (fun _ ⟨f, hf⟩ => hf ▸ polyDegreePartMap_mem k c f)
      (polyDegreePart_le_range k c)
  rw [← hr, ← (LinearEquiv.ofInjective _ (polyDegreePartMap_injective hm k c)).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    card_antidiagonalTuple, smul_eq_mul]


omit hN in
/-- **`∂ₓ` lowers the part of degree `|k| + c + 1` to that of degree `|k| + c`**: it lowers the
degree and commutes with `Π_{(k)}`. -/
theorem polynomialDirac_mem_polyDegreePart {k : Fin N → ℕ} {c : ℕ}
    {f : CliffordPolynomial (polyDim m)} (hf : f ∈ polyDegreePart m k (c + 1)) :
    polynomialDiracLinearMap f ∈ polyDegreePart m k c := by
  rw [polynomialDiracLinearMap_apply]
  refine ⟨?_, ?_⟩
  · have := polynomialDirac_mem_homogeneous (show f ∈ homogeneousCliffordSubmodule _ _ from hf.1)
    rwa [show ∑ j, k j + (c + 1) - 1 = ∑ j, k j + c by omega] at this
  · have hP : polyaxialProjection (polyBlock m) k f = f := by
      rw [polyaxialProjection_of_mem_degreeSpace (polyBlock_disjoint m) (polyBlock_nonempty hm)
        k k hf.2]
      simp
    rw [← hP, ← polyaxialProjection_polynomialDirac (polyBlock_disjoint m)
      (polyBlock_nonempty hm) polyBlock_cover]
    exact polyaxialProjection_mem (polyBlock_disjoint m) (polyBlock_nonempty hm) k _

omit hm hN in
/-- `W_{|k|+c,(k)}` is the kernel of `∂ₓ` on the part of degree `|k| + c`. -/
theorem polyMonogenicSplitPiece_eq_inf_ker (k : Fin N → ℕ) (c : ℕ) :
    polyMonogenicSplitPiece m (∑ j, k j + c) k =
      polyDegreePart m k c ⊓ LinearMap.ker polynomialDiracLinearMap := by
  rw [polyMonogenicSplitPiece, polyDegreePart, homogeneousMonogenicSubmodule, inf_right_comm]

/-- **One step of the count**: `dim D_{c+1} ≤ dim D_c + dim W_{|k|+c+1,(k)}`, by rank–nullity
for `∂ₓ : D_{c+1} → D_c`. -/
theorem finrank_polyDegreePart_succ_le (k : Fin N → ℕ) (c : ℕ) :
    Module.finrank ℝ (polyDegreePart m k (c + 1)) ≤ Module.finrank ℝ (polyDegreePart m k c) +
      Module.finrank ℝ (polyMonogenicSplitPiece m (∑ j, k j + (c + 1)) k) := by
  have := finiteDimensional_polyDegreePart hm hN k (c + 1)
  have := finiteDimensional_polyDegreePart hm hN k c
  set g := (polynomialDiracLinearMap (n := polyDim m)).domRestrict (polyDegreePart m k (c + 1))
  have hrange : LinearMap.range g ≤ polyDegreePart m k c := by
    rintro _ ⟨f, rfl⟩
    exact polynomialDirac_mem_polyDegreePart hm f.2
  have hker : Module.finrank ℝ (LinearMap.ker g) =
      Module.finrank ℝ (polyMonogenicSplitPiece m (∑ j, k j + (c + 1)) k) := by
    rw [polyMonogenicSplitPiece_eq_inf_ker, ← Submodule.map_comap_subtype,
      LinearMap.ker_domRestrict]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := ↥(polyDegreePart m k (c + 1))) g
  have h1 : Module.finrank ℝ (LinearMap.range g) ≤ Module.finrank ℝ (polyDegreePart m k c) :=
    Submodule.finrank_mono hrange
  calc Module.finrank ℝ (polyDegreePart m k (c + 1))
      = Module.finrank ℝ (LinearMap.range g) + Module.finrank ℝ (LinearMap.ker g) := hrn.symm
    _ ≤ _ := by rw [hker]; exact Nat.add_le_add_right h1 _

/-- **The lower bound**: `dim W_{|k|+c,(k)} ≥ ((N − 1) multichoose c) dim M⁺_{(k)}`. -/
theorem multichoose_mul_le_finrank_polyMonogenicSplitPiece (k : Fin N → ℕ) (c : ℕ) :
    (N - 1).multichoose c * Module.finrank ℝ (blockMonogenicSubmodule (polyBlock m) k) ≤
      Module.finrank ℝ (polyMonogenicSplitPiece m (∑ j, k j + c) k) := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases c with
  | zero =>
    rw [add_zero, polyMonogenicSplitPiece_sum_eq, blockMonogenicSubmodule_polyBlock]
    simp
  | succ c =>
    have h := finrank_polyDegreePart_succ_le hm hN k c
    rw [finrank_polyDegreePart hm hN, finrank_polyDegreePart hm hN,
      Nat.multichoose_succ_succ, add_mul] at h
    simp only [Nat.add_sub_cancel]
    omega

end Dimension


/-- The dimension of a finite sum of independent subspaces of a finite-dimensional subspace is
the sum of their dimensions. -/
theorem finrank_biSup_eq_sum_of_iSupIndep {n : ℕ} {ι : Type*} [DecidableEq ι]
    {W : ι → Submodule ℝ (CliffordPolynomial n)} (hW : iSupIndep W)
    {T : Submodule ℝ (CliffordPolynomial n)} [FiniteDimensional ℝ T] (hT : ∀ i, W i ≤ T)
    (S : Finset ι) :
    Module.finrank ℝ (⨆ i ∈ S, W i : Submodule ℝ (CliffordPolynomial n)) =
      ∑ i ∈ S, Module.finrank ℝ (W i) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by simp
    rw [h, Finset.sum_empty]
    simp
  | insert a S ha ih =>
    have hA : FiniteDimensional ℝ (W a) := Submodule.finiteDimensional_of_le (hT a)
    have hB : FiniteDimensional ℝ (⨆ i ∈ S, W i : Submodule ℝ (CliffordPolynomial n)) :=
      Submodule.finiteDimensional_of_le (iSup₂_le fun i _ => hT i)
    have hd : Disjoint (W a) (⨆ i ∈ S, W i) := by
      simpa using hW.disjoint_biSup (y := (S : Set ι)) (by simpa using ha)
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih,
      ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]

/-- **The splitting of `M⁺(m; s)` along the `M⁺_{(k)}`, with dimensions** [DSS92, II.4,
(4.1)–(4.2), p. 256, and Lemma 4.2, p. 255, for `N` blocks]: for the blocks `ℝ^{a_j+1}` and
`|k| ≤ s`, `dim W_{s,(k)} = ((N − 1) multichoose (s − |k|)) dim M⁺_{(k)}`: the radial factors
of degree `s − |k|` in `N − 1` free parameters times `M⁺_{(k)}`. The lower bound is rank–nullity
for `∂ₓ` on the parts of `D_{(k)}`; equality follows from the count of
`finrank_homogeneousMonogenic_eq_sum_polySepMonogenic`, since `M⁺(m; s) = ⊕_{(k)} W_{s,(k)}`. -/
theorem finrank_polyMonogenicSplitPiece {N : ℕ} (hN : 0 < N) (a : Fin N → ℕ) {s : ℕ}
    {k : Fin N → ℕ} (hks : ∑ j, k j ≤ s) :
    Module.finrank ℝ (polyMonogenicSplitPiece (fun j => a j + 1) s k) =
      (N - 1).multichoose (s - ∑ j, k j) *
        Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) := by
  classical
  have hm : ∀ j, 0 < (fun j => a j + 1) j := fun j => Nat.succ_pos (a j)
  set W := fun l => polyMonogenicSplitPiece (fun j => a j + 1) s l with hW
  set S := (Finset.range (s + 1)).biUnion fun t => Nat.antidiagonalTuple N t with hS
  have hmemS : ∀ l, l ∈ S ↔ ∑ j, l j ≤ s := fun l => by
    simp [hS, Nat.mem_antidiagonalTuple]
  have hFD : FiniteDimensional ℝ (homogeneousMonogenicSubmodule
      (polyDim fun j => a j + 1) s) := by
    have := finiteDimensional_homogeneousClifford (polyDim_pos_of_pos hm hN) s
    exact Submodule.finiteDimensional_of_le
      (S₂ := (homogeneousCliffordSubmodule (polyDim fun j => a j + 1) s).restrictScalars ℝ)
      (fun f hf => ((mem_homogeneousMonogenicSubmodule f).1 hf).1)
  have hsup : (⨆ l, W l) = ⨆ l ∈ S, W l := by
    refine le_antisymm (iSup_le fun l => ?_) (iSup₂_le fun l _ => le_iSup W l)
    by_cases hl : l ∈ S
    · exact le_biSup W hl
    · rw [hmemS, not_le] at hl
      show polyMonogenicSplitPiece _ s l ≤ _
      rw [polyMonogenicSplitPiece_eq_bot hl]
      exact bot_le
  have htot : Module.finrank ℝ (homogeneousMonogenicSubmodule (polyDim fun j => a j + 1) s) =
      ∑ l ∈ S, Module.finrank ℝ (W l) := by
    rw [← iSup_polyMonogenicSplitPiece hm s, ← hW, hsup]
    exact finrank_biSup_eq_sum_of_iSupIndep (iSupIndep_polyMonogenicSplitPiece hm s)
      (fun l => inf_le_left) S
  have hcount : Module.finrank ℝ (homogeneousMonogenicSubmodule
      (polyDim fun j => a j + 1) s) = ∑ l ∈ S, (N - 1).multichoose (s - ∑ j, l j) *
        Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) l) := by
    change Module.finrank ℝ (HomogeneousMonogenicPolynomial _ s) = _
    rw [finrank_homogeneousMonogenic_eq_sum_polySepMonogenic hN a s, hS, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [(Nat.mem_antidiagonalTuple.1 hl)]
    · intro t _ t' _ htt'
      exact Finset.disjoint_left.2 fun l hl hl' => htt'
        ((Nat.mem_antidiagonalTuple.1 hl).symm.trans (Nat.mem_antidiagonalTuple.1 hl'))
  have hle : ∀ l ∈ S, (N - 1).multichoose (s - ∑ j, l j) *
      Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) l) ≤
        Module.finrank ℝ (W l) := by
    intro l hl
    have h := multichoose_mul_le_finrank_polyMonogenicSplitPiece hm hN l (s - ∑ j, l j)
    rw [blockMonogenicSubmodule_polyBlock,
      show ∑ j, l j + (s - ∑ j, l j) = s by rw [hmemS] at hl; omega] at h
    exact h
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (hcount.symm.trans htot)
  exact (heq k ((hmemS k).2 hks)).symm


/-- **The two counts of Lemma 4.2 agree for `N = 2`**: the `N`-block count of
`finrank_homogeneousMonogenic_eq_sum_polySepMonogenic` with blocks `ℝ^{a+1}`, `ℝ^{b+1}` (weight
`1 multichoose (s − t) = 1`) is the two-block count of
`finrank_homogeneousMonogenic_eq_sum_separatelyMonogenic`; both are `dim M⁺(a + b + 2; s)`. -/
theorem sum_polySepMonogenic_two_eq_sum_separatelyMonogenic (a b s : ℕ) :
    ∑ t ∈ range (s + 1), (2 - 1).multichoose (s - t) *
      ∑ k ∈ Nat.antidiagonalTuple 2 t,
        Module.finrank ℝ (polySepMonogenicSubmodule (fun j => ![a, b] j + 1) k) =
      ∑ k ∈ range (s + 1), ∑ l ∈ range (s + 1 - k),
        Module.finrank ℝ (separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
          (secondBlock (a + 1) (b + 1)) k l) := by
  rw [← finrank_homogeneousMonogenic_eq_sum_polySepMonogenic (by norm_num) ![a, b] s,
    ← finrank_homogeneousMonogenic_eq_sum_separatelyMonogenic (Nat.succ_pos a)
      (Nat.succ_pos b) s]
  rfl

end CliffordAnalysis

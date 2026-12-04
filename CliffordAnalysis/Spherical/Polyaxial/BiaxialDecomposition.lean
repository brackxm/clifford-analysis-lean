/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicBasis

/-!
# The biaxial decomposition of bihomogeneous polynomials

**Theorem 3.3.3** of [DSS92, II.3.3, p. 246, proof pp. 247–248]: for `ℝ^m = ℝ^{m₁} × ℝ^{m₂}`, a polynomial
`R(x₁, x₂)` homogeneous of degree `(k, ℓ)` admits the canonical decomposition
`R = ∑_{i=0}^{k} ∑_{j=0}^{ℓ} x₁^i x₂^j P_{k−i,ℓ−j}` with `P_{k−i,ℓ−j} ∈ M⁺_{(k−i,ℓ−j)}`, the inner
separately spherical monogenics of degree `(k − i, ℓ − j)`. The source applies the Fischer
decomposition in `x₁` and then in `x₂` (pp. 247–248). Here, for `ℝ^{a+b} = ℝ^a × ℝ^b`
(`firstBlock`, `secondBlock`), `a, b ≥ 1`, it is read off the block Fischer decomposition
(`polyaxialFischer_isInternal`), which is that procedure carried out once and for all.

* `sepPiece_eq_pow`, `pow_pow_eq_sepPiece` — the pieces
  `x₁^{ε₁} x₂^{ε₂} r₁^{2i} r₂^{2j} f` of the block Fischer decomposition are, up to the sign
  `(−1)^{i+j}`, the monomials `x₁^{2i+ε₁} x₂^{2j+ε₂} f`: `r_j² = −x_j²` (`blockRadiusSqMap_pow_apply`)
  and `x₂ x₁² = x₁² x₂` (`blockPosition_second_pow_first`).
* `exists_biaxial_decomposition` — **the decomposition**: the pieces of `R` of block degrees other
  than `(k, ℓ)` vanish, being eigenvectors of the block Euler operators
  (`blockEuler_polyaxialFischerPiece`) with distinct indices, mutually Fischer-orthogonal
  (`eq_zero_or_eq_zero_of_sum_smul_polyaxialFischerPiece`); the rest are grouped by the exponents
  of `x₁` and `x₂`.
* `eq_zero_of_biaxial_sum_eq_zero` — **canonical**: the factors `P_{i,j}` are unique.

## Deviations from the source

Values are in `Cl_{0,a+b}` itself, as in `Spherical/Polyaxial/SeparatelyMonogenicBasis.lean`, not in a
general `V`. "Homogeneous of degree `(k, ℓ)`" is read as `E₁ R = k R`, `E₂ R = ℓ R` for the block
Euler operators. The source's `P_{k−i,ℓ−j}` is `P i j`. The route is through the block Fischer
decomposition rather than the source's two successive one-block Fischer decompositions; its
intermediate identities (3.1)–(3.3) are not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "X₁" => blockPosition (firstBlock a b)
local notation "X₂" => blockPosition (secondBlock a b)

/-- `r_S^{2i} g = (−1)^i x_S^{2i} g`. -/
theorem blockRadiusSqMap_pow_apply {n : ℕ} (S : Finset (Fin n)) (i : ℕ) (g : CliffordPolynomial n) :
    (blockRadiusSqMap S ^ i) g = ((-1 : ℝ) ^ i) • (blockPosition S ^ (2 * i)) g := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, blockRadiusSqMap_apply,
      show 2 * (i + 1) = 2 * i + 1 + 1 by ring, pow_succ' (blockPosition S) (2 * i + 1),
      pow_succ' (blockPosition S) (2 * i), mul_apply_eq_comp, mul_apply_eq_comp, pow_succ,
      mul_smul, neg_one_smul, smul_neg]

/-- `x₂ x₁^{2i} = x₁^{2i} x₂`: `x₁` and `x₂` anticommute. -/
theorem blockPosition_second_pow_first (i : ℕ) (g : CliffordPolynomial (a + b)) :
    X₂ ((X₁ ^ (2 * i)) g) = (X₁ ^ (2 * i)) (X₂ g) := by
  induction i generalizing g with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, pow_succ, pow_succ, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      blockPosition_blockPosition_of_disjoint firstBlock_disjoint_secondBlock.symm, map_neg,
      blockPosition_blockPosition_of_disjoint firstBlock_disjoint_secondBlock.symm]
    simp only [neg_neg]

/-- **The pieces as monomials in `x₁`, `x₂`**:
`x₁^{ε₁} x₂^{ε₂} r₁^{2i} r₂^{2j} f = (−1)^{i+j} x₁^{2i+ε₁} x₂^{2j+ε₂} f`, from `x_j² = −r_j²` and
`x₂ x₁² = x₁² x₂`. -/
theorem sepPiece_eq_pow (i j : ℕ) (e₁ e₂ : Bool) (f : CliffordPolynomial (a + b)) :
    sepPiece a b i j e₁ e₂ f =
      ((-1 : ℝ) ^ (i + j)) • (X₁ ^ (2 * i + e₁.toNat)) ((X₂ ^ (2 * j + e₂.toNat)) f) := by
  have hcomm : ∀ g, (X₂ ^ e₂.toNat) ((X₁ ^ (2 * i)) g) = (X₁ ^ (2 * i)) ((X₂ ^ e₂.toNat) g) := by
    intro g
    cases e₂
    · simp
    · simpa using blockPosition_second_pow_first i g
  rw [sepPiece_apply, radialMonomial, blockRadiusSqMap_pow_apply, blockRadiusSqMap_pow_apply,
    map_smul, ← FunLike.coe_pow_eq_iterate, ← FunLike.coe_pow_eq_iterate, map_smul, map_smul,
    map_smul, map_smul, smul_smul, ← pow_add, hcomm, ← mul_apply_eq_comp (X₁ ^ e₁.toNat), ← pow_add,
    ← mul_apply_eq_comp (X₂ ^ e₂.toNat), ← pow_add, add_comm e₁.toNat, add_comm e₂.toNat]

/-- **Fischer orthogonality of the pieces**: if `∑_t c_t P_t = 0` for pieces `P_t` of the block
Fischer decomposition with distinct indices `t`, then `c_t = 0` or `P_t = 0` for every `t`. -/
theorem eq_zero_or_eq_zero_of_sum_smul_polyaxialFischerPiece (ha : 0 < a) (hb : 0 < b)
    {F : Finset ((Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ))}
    {Q : (Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ) → CliffordPolynomial (a + b)}
    (hQ : ∀ t, Q t ∈ blockMonogenicSubmodule (twoBlocks a b) t.2.2) (c : _ → ℝ)
    (h : ∑ t ∈ F, c t • polyaxialFischerPiece (twoBlocks a b) t.1 t.2.1 (Q t) = 0) :
    ∀ t ∈ F, c t = 0 ∨ polyaxialFischerPiece (twoBlocks a b) t.1 t.2.1 (Q t) = 0 := by
  intro t ht
  have h' := congrArg
    (cliffordFischerInner (polyaxialFischerPiece (twoBlocks a b) t.1 t.2.1 (Q t))) h
  rw [cliffordFischerInner_sum_right, cliffordFischerInner_zero_right,
    Finset.sum_eq_single_of_mem t ht fun s _ hst => by
      rw [cliffordFischerInner_real_smul_right,
        cliffordFischerInner_polyaxialFischerPiece_eq_zero (twoBlocks_disjoint a b)
          (twoBlocks_nonempty ha hb) (Ne.symm hst) (hQ t) (hQ s), smul_zero],
    cliffordFischerInner_real_smul_right] at h'
  rcases smul_eq_zero.1 h' with hc | h0
  · exact Or.inl hc
  · exact Or.inr ((cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff _).1
      (by rw [h0, map_zero]))

/-- **Theorem 3.3.3, the biaxial decomposition** [DSS92, II.3.3, Theorem 3.3.3, pp. 246–248]:
for `ℝ^{a+b} = ℝ^a × ℝ^b`, `a, b ≥ 1`, a Clifford polynomial `R` homogeneous of degree `(k, ℓ)`
is `R = ∑_{i ≤ k} ∑_{j ≤ ℓ} x₁^i x₂^j P_{i,j}` with `P_{i,j} ∈ M⁺_{(k−i, ℓ−j)}`. The block Fischer
decomposition (`polyaxialFischer_isInternal`) restricted to the pieces of degree `(k, ℓ)`, the
others vanishing by the block Euler operators and Fischer orthogonality, and
`r_j^{2i} = (−1)^i x_j^{2i}` (`sepPiece_eq_pow`). -/
theorem exists_biaxial_decomposition (ha : 0 < a) (hb : 0 < b) {k l : ℕ}
    {R : CliffordPolynomial (a + b)} (hR₁ : blockEuler (firstBlock a b) R = (k : ℝ) • R)
    (hR₂ : blockEuler (secondBlock a b) R = (l : ℝ) • R) :
    ∃ P : ℕ → ℕ → CliffordPolynomial (a + b),
      (∀ i j, P i j ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) (k - i) (l - j)) ∧
      R = ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1), (X₁ ^ i) ((X₂ ^ j) (P i j)) := by
  classical
  -- the block Fischer decomposition of `R`
  have hR : R ∈ ⨆ t : (Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ),
      (blockMonogenicSubmodule (twoBlocks a b) t.2.2).map
        (polyaxialFischerPiece (twoBlocks a b) t.1 t.2.1) := by
    rw [(polyaxialFischer_isInternal (twoBlocks a b) (twoBlocks_disjoint a b)
      (twoBlocks_nonempty ha hb)).submodule_iSup_eq_top]
    trivial
  obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.1 hR
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hF
  have hex : ∀ t, ∃ Q, Q ∈ blockMonogenicSubmodule (twoBlocks a b) t.2.2 ∧
      polyaxialFischerPiece (twoBlocks a b) t.1 t.2.1 Q = μ t := fun t => (μ t).2
  choose Q hQ hQμ using hex
  -- the degrees of the pieces
  set p : (Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ) → ℕ := fun t => 2 * t.1 0 + (t.2.1 0).toNat
  set q : (Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ) → ℕ := fun t => 2 * t.1 1 + (t.2.1 1).toNat
  have hE : ∀ t (j : Fin 2), blockEuler (twoBlocks a b j) (μ t : CliffordPolynomial (a + b)) =
      ((2 * t.1 j + (t.2.1 j).toNat + t.2.2 j : ℕ) : ℝ) • (μ t : CliffordPolynomial (a + b)) := by
    intro t j
    rw [← hQμ]
    exact blockEuler_polyaxialFischerPiece (twoBlocks_disjoint a b) t.2.2 (fun j => (hQ t j).2)
      t.1 t.2.1 j
  have hRsum : R = ∑ t ∈ F, (μ t : CliffordPolynomial (a + b)) := hμ.symm
  -- the pieces of the wrong degree vanish
  have hvan : ∀ (j : Fin 2) (d : ℕ), blockEuler (twoBlocks a b j) R = (d : ℝ) • R →
      ∀ t ∈ F, 2 * t.1 j + (t.2.1 j).toNat + t.2.2 j ≠ d → (μ t : CliffordPolynomial (a + b)) = 0 := by
    intro j d hd t ht hne
    have hsum : ∑ s ∈ F, (((2 * s.1 j + (s.2.1 j).toNat + s.2.2 j : ℕ) : ℝ) - d) •
        polyaxialFischerPiece (twoBlocks a b) s.1 s.2.1 (Q s) = 0 := by
      simp only [hQμ]
      have h1 : ∑ s ∈ F, (((2 * s.1 j + (s.2.1 j).toNat + s.2.2 j : ℕ) : ℝ) - d) •
          (μ s : CliffordPolynomial (a + b)) =
          blockEuler (twoBlocks a b j) R - (d : ℝ) • R := by
        rw [hRsum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by rw [hE]; module
      rw [h1, hd, sub_self]
    rcases eq_zero_or_eq_zero_of_sum_smul_polyaxialFischerPiece ha hb hQ _ hsum t ht with h | h
    · exact absurd (by exact_mod_cast sub_eq_zero.1 h) hne
    · rw [← hQμ, h]
  have hv₁ := hvan 0 k hR₁
  have hv₂ := hvan 1 l hR₂
  -- the factors
  set G := F.filter fun t => p t + t.2.2 0 = k ∧ q t + t.2.2 1 = l
  refine ⟨fun i j => ∑ t ∈ G with p t = i ∧ q t = j, ((-1 : ℝ) ^ (t.1 0 + t.1 1)) • Q t,
    fun i j => Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_, ?_⟩
  · obtain ⟨htG, hpi, hqj⟩ := (mem_filter.1 ht)
    obtain ⟨_, hk, hl⟩ := mem_filter.1 htG
    have h := mem_separatelyMonogenicSubmodule_of_mem (hQ t)
    rwa [show t.2.2 0 = k - i by omega, show t.2.2 1 = l - j by omega] at h
  · have hpiece : ∀ t, (μ t : CliffordPolynomial (a + b)) =
        ((-1 : ℝ) ^ (t.1 0 + t.1 1)) • (X₁ ^ p t) ((X₂ ^ q t) (Q t)) := fun t => by
      rw [← hQμ, polyaxialFischerPiece_twoBlocks, sepPiece_eq_pow]
    have hRG : R = ∑ t ∈ G, ((-1 : ℝ) ^ (t.1 0 + t.1 1)) • (X₁ ^ p t) ((X₂ ^ q t) (Q t)) := by
      rw [hRsum, ← Finset.sum_filter_of_ne
        (p := fun t => p t + t.2.2 0 = k ∧ q t + t.2.2 1 = l) fun t ht hne => ?_]
      · exact Finset.sum_congr rfl fun t _ => hpiece t
      · by_contra hG
        rw [not_and_or] at hG
        rcases hG with h | h
        · exact hne (hv₁ t ht (by simp only [p] at h; omega))
        · exact hne (hv₂ t ht (by simp only [q] at h; omega))
    have hmaps : ∀ t ∈ G, (p t, q t) ∈ range (k + 1) ×ˢ range (l + 1) := fun t ht => by
      obtain ⟨_, hk, hl⟩ := mem_filter.1 ht
      simp only [mem_product, mem_range]
      omega
    rw [hRG, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, map_sum, Finset.filter_filter]
    refine Finset.sum_congr (by simp only [Prod.mk.injEq, G, Finset.filter_filter]) fun t ht => ?_
    obtain ⟨_, hpi, hqj⟩ := mem_filter.1 ht
    rw [map_smul, map_smul, hpi, hqj]


/-- `x₁^i x₂^j f` as a piece of the block Fischer decomposition:
`(−1)^{⌊i/2⌋ + ⌊j/2⌋} x₁^{i mod 2} x₂^{j mod 2} r₁^{2⌊i/2⌋} r₂^{2⌊j/2⌋} f`. -/
theorem pow_pow_eq_sepPiece (i j : ℕ) (f : CliffordPolynomial (a + b)) :
    (X₁ ^ i) ((X₂ ^ j) f) = ((-1 : ℝ) ^ (i / 2 + j / 2)) •
      sepPiece a b (i / 2) (j / 2) (decide (i % 2 = 1)) (decide (j % 2 = 1)) f := by
  have hi : 2 * (i / 2) + (decide (i % 2 = 1)).toNat = i := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega
  have hj : 2 * (j / 2) + (decide (j % 2 = 1)).toNat = j := by
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega
  rw [sepPiece_eq_pow, hi, hj, smul_smul, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **Theorem 3.3.3, uniqueness**: the decomposition is canonical — if
`∑_{i ≤ k} ∑_{j ≤ ℓ} x₁^i x₂^j P_{i,j} = 0` with `P_{i,j} ∈ M⁺_{(k−i, ℓ−j)}`, then every
`P_{i,j}` vanishes. The terms are pieces of the block Fischer decomposition with distinct
indices (`pow_pow_eq_sepPiece`), mutually Fischer-orthogonal. -/
theorem eq_zero_of_biaxial_sum_eq_zero (ha : 0 < a) (hb : 0 < b) {k l : ℕ}
    {P : ℕ → ℕ → CliffordPolynomial (a + b)}
    (hP : ∀ i ≤ k, ∀ j ≤ l,
      P i j ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) (k - i) (l - j))
    (h : ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1), (X₁ ^ i) ((X₂ ^ j) (P i j)) = 0) :
    ∀ i ≤ k, ∀ j ≤ l, P i j = 0 := by
  intro i₀ hi₀ j₀ hj₀
  set piece : ℕ × ℕ → CliffordPolynomial (a + b) := fun u =>
    sepPiece a b (u.1 / 2) (u.2 / 2) (decide (u.1 % 2 = 1)) (decide (u.2 % 2 = 1)) (P u.1 u.2)
  have hsum : ∑ u ∈ range (k + 1) ×ˢ range (l + 1), ((-1 : ℝ) ^ (u.1 / 2 + u.2 / 2)) • piece u = 0 := by
    rw [Finset.sum_product, ← h]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (pow_pow_eq_sepPiece i j (P i j)).symm
  have hmem : (i₀, j₀) ∈ range (k + 1) ×ˢ range (l + 1) := by
    simp only [mem_product, mem_range]; omega
  have h' := congrArg (cliffordFischerInner (piece (i₀, j₀))) hsum
  rw [cliffordFischerInner_sum_right, cliffordFischerInner_zero_right,
    Finset.sum_eq_single_of_mem (i₀, j₀) hmem fun u hu hne => by
      have hu' : u.1 ≤ k ∧ u.2 ≤ l := by
        simp only [mem_product, mem_range] at hu; omega
      rw [cliffordFischerInner_real_smul_right,
        cliffordFischerInner_sepPiece_eq_zero ha hb (hP i₀ hi₀ j₀ hj₀) (hP u.1 hu'.1 u.2 hu'.2)
          (fun he => hne ?_), smul_zero]
      simp only [Prod.mk.injEq, decide_eq_decide] at he
      obtain ⟨-, -, h1, h2, h3, h4⟩ := he
      ext
      · rcases Nat.mod_two_eq_zero_or_one i₀ with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one u.1 with h' | h' <;> simp_all <;> omega
      · rcases Nat.mod_two_eq_zero_or_one j₀ with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one u.2 with h' | h' <;> simp_all <;> omega,
    cliffordFischerInner_real_smul_right] at h'
  have h0 := (smul_eq_zero.1 h').resolve_left (pow_ne_zero _ (by norm_num))
  have hz := (cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff _).1 (by rw [h0, map_zero])
  exact sepPiece_injective ha hb _ _ _ _ (hz.trans (map_zero _).symm)

end CliffordAnalysis

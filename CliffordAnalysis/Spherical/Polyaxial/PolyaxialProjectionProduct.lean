/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialProjection

/-!
# `Π_{(k)}` as a product of one-block projections

[DSS92, II.2.2, Remarks 2.2.2 (2), p. 235] observes that the projection onto the polyaxial degree
`(k)` factors through the blocks, `Π_{(k)} = Π(k_n) ⋯ Π(k₁)`, `Π(k_j)` acting on the variables of
the block `j` alone. This file proves it on polynomials, for any family of disjoint nonempty blocks
(`polyaxialProjection`).

* `blockProjection` — `Π(c)` of the block `j`: `polyaxialProjection` for the single block `M j`,
  whose pieces `r_j^{2i} x_j^σ P` have `∂_{x_j} P = 0`, `E_j P = c P` and are free in the other
  variables.
* `polyaxialFischerPiece_eq_singleBlock`, `polyaxialFischerPiece_update_mem` — **a piece is a piece
  of each block**: `r^{2i} x^σ Q = ± r_j^{2i_j} x_j^{σ_j} Q'`, `Q' = r^{2i'} x^{σ'} Q` with the
  exponents of the block `j` removed, monogenic of degree `l_j` in that block for `Q ∈ M⁺_{(l)}`;
  the sign is that of moving `x_j` to the front.
* `blockProjection_piece` — `Π(c)` of the block `j` keeps `r^{2i} x^σ Q` when `l_j = c` and kills it
  otherwise.
* `polyaxialProjection_eq_prod_blockProjection` — **`Π_{(k)} = Π(k_1) ⋯ Π(k_N)`**, in any order;
  `blockProjection_comm` — the one-block projections commute; `finsum_blockProjection` —
  `∑_c Π(c) f = f` for each block.
* `blockProjection_twoBlocks_eq_finsum` — for `ℝ^a × ℝ^b`, `Π(k₁) = ∑_{k₂} Π_{(k₁,k₂)}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n N : ℕ} {M : Fin N → Finset (Fin n)}

/-- **`Π(k)` of the block `j`** ([DSS92, II.2.2, Remarks 2.2.2 (2), p. 235]): the projection of the
block Fischer decomposition for the single block `M j` onto the pieces `r_j^{2i} x_j^σ P` with
`∂_{x_j} P = 0`, `E_j P = c P`, the other variables free. -/
def blockProjection (M : Fin N → Finset (Fin n)) (j : Fin N) (c : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  polyaxialProjection (fun _ : Fin 1 => M j) fun _ => c

theorem singleBlock_disjoint (S : Finset (Fin n)) :
    ∀ j j' : Fin 1, j ≠ j' → Disjoint ((fun _ : Fin 1 => S) j) ((fun _ : Fin 1 => S) j') :=
  fun j j' h => absurd (Subsingleton.elim j j') h

/-- The pieces of one block: `r_S^{2m} x_S^σ F`. -/
theorem polyaxialFischerPiece_singleBlock (S : Finset (Fin n)) (m : ℕ) (σ : Bool)
    (F : CliffordPolynomial n) :
    polyaxialFischerPiece (fun _ : Fin 1 => S) (Finsupp.single 0 m) (fun _ => σ) F =
      polynomialScalarMul (blockRadiusSq S ^ m) ((blockPosition S)^[σ.toNat] F) := by
  simp [polyaxialFischerPiece_apply, blockRadial_monomial, blockPositionMonomial, blockPositionProd,
    List.finRange_succ]

/-- **A piece is a piece of the block `j`**: `r^{2i} x^σ Q = ± r_j^{2i_j} x_j^{σ_j} Q'` with
`Q' = r^{2i'} x^{σ'} Q`, `i'`, `σ'` the exponents with `i'_j = 0`, `σ'_j = 0`. -/
theorem polyaxialFischerPiece_eq_singleBlock (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    (i : Fin N →₀ ℕ) (s : Fin N → Bool) (j : Fin N) (Q : CliffordPolynomial n) :
    polyaxialFischerPiece M i s Q =
      ((-1 : ℝ) ^ ((s j).toNat * blockSignExponent s j)) •
        polyaxialFischerPiece (fun _ : Fin 1 => M j) (Finsupp.single 0 (i j)) (fun _ => s j)
          (polyaxialFischerPiece M (Finsupp.update i j 0) (Function.update s j false) Q) := by
  classical
  rw [polyaxialFischerPiece_singleBlock]
  simp only [polyaxialFischerPiece_apply, blockRadial_monomial]
  have hprod : ∀ e : Fin N →₀ ℕ, ∏ j', blockRadiusSq (M j') ^ e j' =
      blockRadiusSq (M j) ^ e j * ∏ j' ∈ Finset.univ.erase j, blockRadiusSq (M j') ^ e j' :=
    fun e => (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hrest : ∏ j' ∈ Finset.univ.erase j, blockRadiusSq (M j') ^ (Finsupp.update i j 0) j' =
      ∏ j' ∈ Finset.univ.erase j, blockRadiusSq (M j') ^ i j' :=
    Finset.prod_congr rfl fun j' hj' => by
      rw [Finsupp.update_apply]
      simp [Finset.ne_of_mem_erase hj']
  have hj0 : (Finsupp.update i j 0) j = 0 := by simp
  rw [hprod i, hprod (Finsupp.update i j 0), hrest, hj0, pow_zero, one_mul, polynomialScalarMul_mul,
    ← LinearMap.map_smul_of_tower]
  congr 1
  cases hs : s j
  · rw [Function.update_eq_self_iff.2 hs.symm]
    simp
  · rw [blockPositionMonomial_of_true M hdisj hs]
    simp only [Bool.toNat_true, one_mul, Function.iterate_one]
    rw [LinearMap.map_smul_of_tower, polynomialScalarMul_blockPosition]

/-- The inner factor `Q' = r^{2i'} x^{σ'} Q`, `Q ∈ M⁺_{(l)}`, is monogenic of degree `l_j` in the
block `j`. -/
theorem polyaxialFischerPiece_update_mem (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    {l : Fin N → ℕ} {Q : CliffordPolynomial n} (hQ : Q ∈ blockMonogenicSubmodule M l)
    (i : Fin N →₀ ℕ) (s : Fin N → Bool) (j : Fin N) :
    polyaxialFischerPiece M (Finsupp.update i j 0) (Function.update s j false) Q ∈
      blockMonogenicSubmodule (fun _ : Fin 1 => M j) fun _ => l j := by
  classical
  have hD : ∀ j, blockDirac (M j) Q = 0 := fun j => (hQ j).1
  have hE : ∀ j, blockEuler (M j) Q = (l j : ℝ) • Q := fun j => (hQ j).2
  intro j'
  refine ⟨?_, ?_⟩
  · rw [polyaxialFischerPiece_apply, blockDirac_blockRadial_mul _ hdisj,
      blockDirac_blockPositionMonomial _ hdisj l hD hE]
    have hG : MvPolynomial.pderiv j (MvPolynomial.monomial (Finsupp.update i j 0) (1 : ℝ)) = 0 := by
      rw [MvPolynomial.pderiv_monomial]; simp
    have h0 : blockRadial M (0 : MvPolynomial (Fin N) ℝ) = 0 := by simp [blockRadial]
    simp only [hG, h0, Function.update_self, Bool.false_eq_true, ↓reduceIte, map_zero]
    rw [← MvPolynomial.C_0, polynomialScalarMul_C, zero_smul, smul_zero, add_zero]
  · simpa using blockEuler_polyaxialFischerPiece hdisj l hE (Finsupp.update i j 0)
      (Function.update s j false) j

/-- **`Π(c)` of the block `j` on a piece**: `r^{2i} x^σ Q`, `Q ∈ M⁺_{(l)}`, is kept when `l_j = c`
and killed otherwise. -/
theorem blockProjection_piece (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    (hne : ∀ j, (M j).Nonempty) (j : Fin N) (c : ℕ) {l : Fin N → ℕ} {Q : CliffordPolynomial n}
    (hQ : Q ∈ blockMonogenicSubmodule M l) (i : Fin N →₀ ℕ) (s : Fin N → Bool) :
    blockProjection M j c (polyaxialFischerPiece M i s Q) =
      if l j = c then polyaxialFischerPiece M i s Q else 0 := by
  rw [polyaxialFischerPiece_eq_singleBlock hdisj i s j, map_smul, blockProjection,
    polyaxialProjection_piece (singleBlock_disjoint (M j)) (fun _ => hne j) _ _ _ _
      (polyaxialFischerPiece_update_mem hdisj hQ i s j)]
  by_cases h : l j = c
  · simp [h]
  · have h' : ¬((fun _ : Fin 1 => l j) = fun _ => c) := fun e => h (congrFun e 0)
    simp [h, h']

/-- **`Π_{(k)} = Π(k_1) ⋯ Π(k_N)`** ([DSS92, II.2.2, Remarks 2.2.2 (2), p. 235,
`Π_{(k)} = Π(k_n) ⋯ Π(k₁)`]), on polynomials, for disjoint nonempty blocks: the product of the
one-block projections, in any order — each keeps a piece of degree `(l)` exactly when `l_j = k_j`. -/
theorem polyaxialProjection_eq_prod_blockProjection
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) (L : List (Fin N)) (hL : ∀ j, j ∈ L) :
    polyaxialProjection M k = (L.map fun j => blockProjection M j (k j)).prod := by
  classical
  refine LinearMap.ext fun f => ?_
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l Q hQ =>
      rw [polyaxialProjection_piece hdisj hne k l i s hQ]
      have hprod : ∀ L' : List (Fin N), (L'.map fun j => blockProjection M j (k j)).prod
          (polyaxialFischerPiece M i s Q) =
          if ∀ j ∈ L', l j = k j then polyaxialFischerPiece M i s Q else 0 := by
        intro L'
        induction L' with
        | nil => simp
        | cons j L' ih =>
            rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih]
            split_ifs with h1 h2 h2
            · rw [blockProjection_piece hdisj hne j (k j) hQ]
              simp [h2 j List.mem_cons_self]
            · rw [blockProjection_piece hdisj hne j (k j) hQ]
              have h : ¬l j = k j := fun h => h2 (fun j' hj' => by
                rcases List.mem_cons.1 hj' with rfl | hj'
                · exact h
                · exact h1 j' hj')
              simp [h]
            · exact absurd (fun j' hj' => h2 j' (List.mem_cons_of_mem _ hj')) h1
            · exact map_zero _
      rw [hprod L]
      congr 1
      exact propext ⟨fun h j _ => congrFun h j, fun h => funext fun j => h j (hL j)⟩
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]

/-- **The one-block projections commute**, for disjoint nonempty blocks. -/
theorem blockProjection_comm (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    (hne : ∀ j, (M j).Nonempty) (j j' : Fin N) (c c' : ℕ) (f : CliffordPolynomial n) :
    blockProjection M j c (blockProjection M j' c' f) =
      blockProjection M j' c' (blockProjection M j c f) := by
  induction f using polyaxialFischer_induction hdisj hne with
  | piece i s l Q hQ =>
      simp only [blockProjection_piece hdisj hne _ _ hQ]
      split_ifs <;> simp [blockProjection_piece hdisj hne _ _ hQ, *]
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]

/-- **`∑_c Π(c) f = f`** for one block, a finite sum. -/
theorem finsum_blockProjection {j : Fin N} (hne : (M j).Nonempty) (f : CliffordPolynomial n) :
    (Function.support fun c => blockProjection M j c f).Finite ∧
      ∑ᶠ c, blockProjection M j c f = f := by
  obtain ⟨hfin, hsum⟩ := polyaxialProjection_finsum (singleBlock_disjoint (M j)) (fun _ => hne) f
  set e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
  refine ⟨(hfin.preimage e.injective.injOn).subset fun c h => h, ?_⟩
  conv_rhs => rw [← hsum, ← finsum_comp_equiv e]
  rfl

/-- **`Π(k₁) = ∑_{k₂} Π_{(k₁,k₂)}`** for `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`
([DSS92, II.2.2, Remarks 2.2.2 (2), p. 235], summed over `k₂`). -/
theorem blockProjection_twoBlocks_eq_finsum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (P : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k P = ∑ᶠ k₂, polyaxialProjection (twoBlocks a b) ![k, k₂] P := by
  have hd := twoBlocks_disjoint a b
  have hne := twoBlocks_nonempty ha hb
  have hinj : Function.Injective fun k₂ : ℕ => (![k, k₂] : Fin 2 → ℕ) := fun x y h => by
    simpa using congrFun h 1
  induction P using polyaxialFischer_induction hd hne with
  | piece i s l Q hQ =>
      rw [blockProjection_piece hd hne 0 k hQ]
      simp only [fun k₂ => polyaxialProjection_piece hd hne ![k, k₂] l i s hQ]
      by_cases hk : l 0 = k
      · have hl : l = ![k, l 1] := by ext j; fin_cases j <;> simp [hk]
        rw [finsum_eq_single _ (l 1) fun k₂ hk₂ => by
          simp only [ite_eq_right_iff]
          intro h; exact absurd (by simpa using (congrFun h 1).symm) hk₂]
        simp [hk, ← hl]
      · simp only [hk, ↓reduceIte]
        exact (finsum_eq_zero_of_forall_eq_zero fun k₂ => by
          simp only [ite_eq_right_iff]
          intro h; exact absurd (by simpa using congrFun h 0) hk).symm
  | zero => simp
  | add f g hf hg =>
      have hfin : ∀ F : CliffordPolynomial (a + b),
          (Function.support fun k₂ => polyaxialProjection (twoBlocks a b) ![k, k₂] F).Finite :=
        fun F => ((polyaxialProjection_finsum hd hne F).1.preimage hinj.injOn).subset fun k₂ h => h
      rw [map_add, hf, hg]
      simp only [map_add]
      exact (finsum_add_distrib (hfin f) (hfin g)).symm

end CliffordAnalysis

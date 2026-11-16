/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureMatrix

/-!
# The monomial basis and the centre of `ℝ_{p,q}`

The library has the monomial basis and the centre of `Cl_{0,n}` (`Euclidean/Basis.lean`,
`Euclidean/Centre.lean`).  Here every signature, with `n = p + q`:

* `sigVec`, `sigVecBasis` — the orthonormal basis `e₁, …, e_n` of `ℝ^{p,q}`, `e_i² = ±1`
  (`sigQuadraticForm_sigVec`), pairwise orthogonal (`sigVec_isOrtho`).
* `sigMonomial`, `sigCliffordBasis`, `sigCliffordBasis_eq_sigMonomial` — **the monomials
  `e_S = e_{i₁} ⋯ e_{i_k}`, `S = {i₁ < ⋯ < i_k}`, form a basis of `ℝ_{p,q}`** [DSS92, I.1.3, p. 53],
  through `equivExterior` and the library's `changeForm_list_prod_ι`.
* `sigGen_mul_sigMonomial` — `e_i e_S = (−1)^{|S ∖ {i}|} e_S e_i`.
* `mem_center_sigCliffordAlgebra_iff` — **the centre, coefficientwise** [DSS92, I.1.8.1, p. 66]: `x`
  is central exactly when its only nonzero coefficients are those of `1` and, for `n` odd, of `e_N`;
  `center_sigCliffordAlgebra_eq_bot_of_even` — `Z(ℝ_{p,q}) = ℝ` for `n` even;
  `mem_center_sigCliffordAlgebra_iff_of_odd`, `sigMonomial_univ_mem_center` —
  `Z(ℝ_{p,q}) = ℝ ⊕ ℝ e_N` for `n` odd.

## Deviations from the source

The source's orthonormal basis lists the positive generators first, as here.  The argument is the
library's for `Cl_{0,n}`, with `e_i² = ±1` in place of `−1`: conjugating by `e_i` multiplies `e_S`
by `(−1)^{|S ∖ {i}|}`.  The top monomial `sigMonomial p q univ` is the pseudoscalar `e_N`; that it
equals `sigPseudoscalar p q` (the same product over a differently built list) is
`sigMonomial_univ_eq_sigPseudoscalar` (`Euclidean/SignatureSplit.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Finset

namespace CliffordAnalysis

variable {p q : ℕ}

/-! ### The orthonormal basis of `ℝ^{p,q}` indexed by `Fin (p + q)` -/

/-- The `i`-th basis vector of `ℝ^{p,q}`, `i : Fin (p + q)`: the first `p` square to `1`, the
last `q` to `−1`. -/
def sigVec (p q : ℕ) (i : Fin (p + q)) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (finAppendLinearEquiv p q).symm (Pi.single i 1)

/-- The basis `sigVec` of `ℝ^{p,q}`. -/
def sigVecBasis (p q : ℕ) : Module.Basis (Fin (p + q)) ℝ ((Fin p → ℝ) × (Fin q → ℝ)) :=
  (Pi.basisFun ℝ (Fin (p + q))).map (finAppendLinearEquiv p q).symm

theorem sigVecBasis_apply (i : Fin (p + q)) : sigVecBasis p q i = sigVec p q i := by
  simp [sigVecBasis, sigVec]

theorem sigVec_fst (i : Fin (p + q)) (k : Fin p) :
    (sigVec p q i).1 k = (Pi.single i (1 : ℝ) : Fin (p + q) → ℝ) (Fin.castAdd q k) := rfl

theorem sigVec_snd (i : Fin (p + q)) (k : Fin q) :
    (sigVec p q i).2 k = (Pi.single i (1 : ℝ) : Fin (p + q) → ℝ) (Fin.natAdd p k) := rfl

theorem sigVec_isOrtho {i j : Fin (p + q)} (h : i ≠ j) :
    (sigQuadraticForm p q).IsOrtho (sigVec p q i) (sigVec p q j) :=
  sigQuadraticForm_isOrtho (fun _ => single_mul_single_of_ne h _)
    (fun _ => single_mul_single_of_ne h _)

theorem sigVec_injective : Function.Injective (sigVec p q) := fun i j h => by
  have := congrArg (finAppendLinearEquiv p q) h
  simp only [sigVec, LinearEquiv.apply_symm_apply] at this
  by_contra hij
  have h1 := congrFun this i
  simp [Ne.symm hij] at h1

/-- The generators square to `±1`. -/
theorem sigQuadraticForm_sigVec (i : Fin (p + q)) :
    sigQuadraticForm p q (sigVec p q i) = 1 ∨ sigQuadraticForm p q (sigVec p q i) = -1 := by
  rw [sigQuadraticForm_apply]
  refine Fin.addCases (fun a => Or.inl ?_) (fun b => Or.inr ?_) i
  · have hne : ∀ x : Fin q, Fin.natAdd p x ≠ Fin.castAdd q a := fun x h =>
      absurd h (Fin.ne_of_gt (by simp [Fin.lt_def]; omega))
    simp [sigVec_fst, sigVec_snd, Pi.single_apply, Fin.castAdd_inj, hne]
  · have hne : ∀ x : Fin p, Fin.castAdd q x ≠ Fin.natAdd p b := fun x h =>
      absurd h (Fin.ne_of_lt (by simp [Fin.lt_def]; omega))
    simp [sigVec_fst, sigVec_snd, Pi.single_apply, Fin.natAdd_inj, hne]

/-- In `ℝ_{n,0}` the basis vectors are `(eᵢ, 0)`. -/
theorem sigVec_zero {n : ℕ} (i : Fin n) : sigVec n 0 i = (Pi.single i 1, 0) :=
  Prod.ext (funext fun _ => rfl) (Subsingleton.elim _ _)

/-- In `ℝ_{n,0}` every basis vector squares to `1`. -/
theorem sigQuadraticForm_sigVec_zero {n : ℕ} (i : Fin n) :
    sigQuadraticForm n 0 (sigVec n 0 i) = 1 := by
  rcases sigQuadraticForm_sigVec (p := n) (q := 0) i with h | h
  · exact h
  · rw [sigQuadraticForm_apply] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
    have : (0 : ℝ) ≤ ∑ k, (sigVec n 0 i).1 k * (sigVec n 0 i).1 k :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    linarith

theorem sigQuadraticForm_sigVec_ne_zero (i : Fin (p + q)) :
    sigQuadraticForm p q (sigVec p q i) ≠ 0 := by
  rcases sigQuadraticForm_sigVec i with h | h <;> rw [h] <;> norm_num

/-! ### The monomial basis of `ℝ_{p,q}` -/

/-- The list of generators `e_{i₁}, …, e_{i_k}` over `S = {i₁ < ⋯ < i_k}`. -/
def sigMonomialList (p q : ℕ) (S : Finset (Fin (p + q))) : List ((Fin p → ℝ) × (Fin q → ℝ)) :=
  (S.sort (· ≤ ·)).map (sigVec p q)

/-- **The Clifford monomial** `e_S = e_{i₁} ⋯ e_{i_k}` of `ℝ_{p,q}`, `S = {i₁ < ⋯ < i_k}`. -/
def sigMonomial (p q : ℕ) (S : Finset (Fin (p + q))) : SigCliffordAlgebra p q :=
  cliffordListProd (sigQuadraticForm p q) (sigMonomialList p q S)

theorem sigMonomialList_pairwise (S : Finset (Fin (p + q))) :
    (sigMonomialList p q S).Pairwise (sigQuadraticForm p q).IsOrtho :=
  List.pairwise_map.2 ((Finset.sort_nodup S _).imp fun hij => sigVec_isOrtho hij)

theorem length_sigMonomialList (S : Finset (Fin (p + q))) :
    (sigMonomialList p q S).length = S.card := by
  simp [sigMonomialList]

theorem sigVec_mem_sigMonomialList {S : Finset (Fin (p + q))} {i : Fin (p + q)} :
    sigVec p q i ∈ sigMonomialList p q S ↔ i ∈ S := by
  simp [sigMonomialList, sigVec_injective.eq_iff]

/-- **`e_i e_S = (−1)^{|S ∖ {i}|} e_S e_i`.** -/
theorem sigGen_mul_sigMonomial (i : Fin (p + q)) (S : Finset (Fin (p + q))) :
    ι (sigQuadraticForm p q) (sigVec p q i) * sigMonomial p q S =
      ((-1 : ℝ) ^ (S.erase i).card) •
        (sigMonomial p q S * ι (sigQuadraticForm p q) (sigVec p q i)) := by
  by_cases hi : i ∈ S
  · rw [sigMonomial, ι_mul_cliffordListProd_of_mem (sigMonomialList_pairwise S)
      (sigVec_mem_sigMonomialList.2 hi), length_sigMonomialList, card_erase_of_mem hi]
    congr 1
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by
      have := card_pos.2 ⟨i, hi⟩; omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ, pow_succ, mul_assoc]
    norm_num
  · rw [sigMonomial, ι_mul_cliffordListProd_of_isOrtho (fun w hw => ?_), length_sigMonomialList,
      erase_eq_of_notMem hi]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
    exact sigVec_isOrtho fun h => hi (h ▸ (Finset.mem_sort _).1 hj)

/-- `ℝ_{p,q}` as a vector space: the exterior basis transported by `equivExterior`. -/
def sigCliffordBasis (p q : ℕ) :
    Module.Basis (Finset (Fin (p + q))) ℝ (SigCliffordAlgebra p q) :=
  (sigVecBasis p q).ExteriorAlgebra.map
    (CliffordAlgebra.equivExterior (sigQuadraticForm p q)).symm

/-- **The basis is the monomial basis** [DSS92, I.1.3, p. 53]: the vector indexed by `S` is
`e_S`. -/
theorem sigCliffordBasis_eq_sigMonomial (S : Finset (Fin (p + q))) :
    sigCliffordBasis p q S = sigMonomial p q S := by
  have hext : (sigVecBasis p q).ExteriorAlgebra S =
      ((sigMonomialList p q S).map (ι (0 : QuadraticForm ℝ ((Fin p → ℝ) × (Fin q → ℝ))))).prod := by
    rw [ExteriorAlgebra.basis_apply]
    simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map,
      Function.comp_apply, sigVecBasis_apply, sigMonomialList, List.map_map]
    rw [← S.listMap_orderEmbOfFin_finRange rfl, List.map_map]
    rfl
  rw [sigCliffordBasis, Module.Basis.map_apply, hext, equivExterior, changeFormEquiv_symm,
    changeFormEquiv_apply, changeForm_list_prod_ι, sigMonomial, cliffordListProd]
  refine List.pairwise_map.2 ((Finset.sort_nodup S _).imp fun {i j} hij => ?_)
  have hp := (sigVec_isOrtho (p := p) (q := q) hij).polar_eq_zero
  simp only [QuadraticMap.polar] at hp
  simp only [LinearMap.neg_apply, QuadraticMap.associated_apply, neg_apply,
    neg_eq_zero]
  rw [show -(sigQuadraticForm p q) (sigVec p q i + sigVec p q j) -
      -(sigQuadraticForm p q) (sigVec p q i) - -(sigQuadraticForm p q) (sigVec p q j) = 0 by
    linarith, smul_zero]

/-! ### The centre of `ℝ_{p,q}` -/

/-- An element commuting with every generator is central. -/
theorem mem_center_sigCliffordAlgebra_of_forall_commute {x : SigCliffordAlgebra p q}
    (hx : ∀ i, Commute (ι (sigQuadraticForm p q) (sigVec p q i)) x) :
    x ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  rw [← (sigCliffordBasis p q).sum_repr y]
  refine (Commute.sum_left _ _ _ fun S _ => ?_).eq
  refine Commute.smul_left ?_ _
  rw [sigCliffordBasis_eq_sigMonomial, sigMonomial, cliffordListProd]
  exact Commute.list_prod_left _ _ fun z hz => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
    exact hx i

/-- **The centre of `ℝ_{p,q}`, coefficientwise** [DSS92, I.1.8.1, p. 66]: `x` is central exactly
when its only nonzero coefficients are those of `1` and, for odd `p + q`, of `e_N`. -/
theorem mem_center_sigCliffordAlgebra_iff (x : SigCliffordAlgebra p q) :
    x ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) ↔
      ∀ S, (sigCliffordBasis p q).repr x S ≠ 0 → S = ∅ ∨ (S = univ ∧ Odd (p + q)) := by
  have hstep : x ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) ↔
      ∀ S, (sigCliffordBasis p q).repr x S ≠ 0 → ∀ i, Even (S.erase i).card := by
    constructor
    · intro hx S hS i
      set g := ι (sigQuadraticForm p q) (sigVec p q i)
      set c := sigQuadraticForm p q (sigVec p q i)
      have hgg : g * g = algebraMap ℝ _ c := ι_sq_scalar _ _
      have hc : g * x * g = c • x := by
        rw [Subalgebra.mem_center_iff.mp hx, mul_assoc, hgg, ← Algebra.commutes,
          ← Algebra.smul_def]
      have hsum : g * x * g = ∑ T, ((sigCliffordBasis p q).repr x T *
          ((-1 : ℝ) ^ (T.erase i).card * c)) • sigCliffordBasis p q T := by
        conv_lhs => rw [← (sigCliffordBasis p q).sum_repr x]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun T _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, sigCliffordBasis_eq_sigMonomial, sigGen_mul_sigMonomial,
          smul_mul_assoc, mul_assoc, hgg, ← Algebra.commutes, ← Algebra.smul_def, smul_smul,
          smul_smul, mul_assoc]
      have hcoeff := congrArg (fun y => (sigCliffordBasis p q).repr y S) (hc.symm.trans hsum)
      simp only [map_smul, Finsupp.smul_apply, map_sum, Module.Basis.repr_self,
        Finsupp.finsetSum_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcoeff
      rw [← neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)]
      have hc0 : c ≠ 0 := sigQuadraticForm_sigVec_ne_zero i
      have : (sigCliffordBasis p q).repr x S * c * ((-1 : ℝ) ^ (S.erase i).card - 1) = 0 := by
        linear_combination -hcoeff
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hS hc0))
    · intro h
      refine mem_center_sigCliffordAlgebra_of_forall_commute fun i => ?_
      rw [← (sigCliffordBasis p q).sum_repr x]
      refine Commute.sum_right _ _ _ fun S _ => ?_
      by_cases hS : (sigCliffordBasis p q).repr x S = 0
      · rw [hS, zero_smul]
        exact Commute.zero_right _
      · refine Commute.smul_right ?_ _
        rw [sigCliffordBasis_eq_sigMonomial, Commute, SemiconjBy, sigGen_mul_sigMonomial,
          (neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)).2 (h S hS i), one_smul]
  rw [hstep]
  exact forall_congr' fun S => imp_congr_right fun _ => forall_even_card_erase_iff S

theorem sigCliffordBasis_empty : sigCliffordBasis p q ∅ = 1 := by
  rw [sigCliffordBasis_eq_sigMonomial]
  simp [sigMonomial, sigMonomialList]

/-- **For `p + q` even the centre of `ℝ_{p,q}` is `ℝ`** [DSS92, I.1.8.1 (1), p. 66]. -/
theorem center_sigCliffordAlgebra_eq_bot_of_even (hn : Even (p + q)) :
    Subalgebra.center ℝ (SigCliffordAlgebra p q) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [Algebra.mem_bot]
  refine ⟨(sigCliffordBasis p q).repr x ∅, ?_⟩
  have hz : ∀ S, S ≠ ∅ → (sigCliffordBasis p q).repr x S = 0 := fun S hS => not_not.1 fun h =>
    ((mem_center_sigCliffordAlgebra_iff x).mp hx S h).elim hS
      fun ⟨_, h'⟩ => Nat.not_odd_iff_even.mpr hn h'
  conv_rhs => rw [← (sigCliffordBasis p q).sum_repr x]
  rw [Finset.sum_eq_single ∅ (fun S _ hS => by rw [hz S hS, zero_smul])
    (fun h => absurd (mem_univ _) h), sigCliffordBasis_empty, Algebra.algebraMap_eq_smul_one]

/-- For odd `p + q` the top monomial `e_N` is central. -/
theorem sigMonomial_univ_mem_center (hn : Odd (p + q)) :
    sigMonomial p q univ ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) := by
  rw [mem_center_sigCliffordAlgebra_iff, ← sigCliffordBasis_eq_sigMonomial]
  intro S hS
  rw [Module.Basis.repr_self, Finsupp.single_apply] at hS
  split_ifs at hS with h
  exacts [Or.inr ⟨h.symm, hn⟩, absurd rfl hS]

/-- **For `p + q` odd the centre of `ℝ_{p,q}` is `ℝ ⊕ ℝ e_N`** [DSS92, I.1.8.1 (2), p. 66]. -/
theorem mem_center_sigCliffordAlgebra_iff_of_odd (hn : Odd (p + q)) (x : SigCliffordAlgebra p q) :
    x ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) ↔
      ∃ a b : ℝ, x = algebraMap ℝ _ a + b • sigMonomial p q univ := by
  constructor
  · intro hx
    have hne : (∅ : Finset (Fin (p + q))) ≠ univ := fun h => by
      obtain ⟨m, hm⟩ := hn
      exact notMem_empty _ (h ▸ mem_univ (⟨0, by omega⟩ : Fin (p + q)))
    refine ⟨(sigCliffordBasis p q).repr x ∅, (sigCliffordBasis p q).repr x univ, ?_⟩
    conv_lhs => rw [← (sigCliffordBasis p q).sum_repr x]
    rw [Fintype.sum_eq_add ∅ univ hne fun S ⟨h1, h2⟩ => not_not.1 fun h =>
        ((mem_center_sigCliffordAlgebra_iff x).mp hx S
          (fun h0 => h (by rw [h0, zero_smul]))).elim h1 fun ⟨h', _⟩ => h2 h',
      sigCliffordBasis_empty, sigCliffordBasis_eq_sigMonomial, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.smul_mem _ (sigMonomial_univ_mem_center hn) b)

end CliffordAnalysis

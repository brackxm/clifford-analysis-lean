/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Symmetrized

/-!
# The general classical Fueter theorem: `D V_α = 0`

`CK/Symmetrized.lean` defines the classical symmetrized Fueter polynomial
`V_l = (1/d!) ∑_{σ} z_{l_{σ 1}} ⋯ z_{l_{σ d}}` and proves the identification `V_α = CK(x^α)`
*conditionally on* `D V_α = 0`, together with that monogenicity for words of length at most three
and for a single repeated letter.  This file proves the monogenicity for every word, which
closes audit finding `R2`: the classical Fueter polynomials **are** the library's Fueter
monomials `CK(x^α)`.

## The argument

Write `S l = ∑_{w ∈ l.permutations} z_{w₁} ⋯ z_{w_d}` for the unnormalised symmetrized sum.

1. **Choosing the first letter** (`ckFueterSymmetrizedSum_cons`).  As a multiset, the
   permutations of a nonempty word are obtained by choosing a first letter `b`, counted with
   multiplicity, and following it by a permutation of the word with that occurrence of `b`
   erased (`multiset_permutations'_cons`).  Hence `S l = ∑_{b ∈ l} z_b · S (l.erase b)`.
2. **Differentiating** (`ckPartialDerivative_ckFueterSymmetrizedSum`).  By induction on the
   length, `∂ᵢ S l = |l| · ∑_{b ∈ l, b = i} S (l.erase b)`: the symmetrized sum is a
   "divided power" for the coordinate derivatives.
3. **The Dirac operator** (`ckDirac_ckFueterSymmetrizedSum`).  Multiplying on the left by a
   Fueter variable, `D (z_b G) = z_b D G + ∑ᵢ [eᵢ, z_b] ∂ᵢ G`
   (`ckDirac_ckFueterVariable_mul_left`).  With 1, 2 and the induction hypothesis,
   `D S l = (|l| - 1) ∑_{b ∈ l} ∑_{c ∈ l.erase b} [e_c, z_b] · S ((l.erase b).erase c)`.
   The double sum runs over ordered pairs of distinct positions; exchanging the two positions
   (`list_sum_erase_comm`) negates the commutator (`ckGeneratorCommutator_ckFueterVariable_swap`)
   and fixes the remaining factor (`List.erase_comm`), so the sum is its own negative, hence
   zero.

No polarization, no generating function in a formal variable, and no coefficient extraction is
needed: the cancellation is the antisymmetry `[eᵢ, z_j] = -[e_j, zᵢ]`, exactly as the docstring of
`CK/Symmetrized.lean` says, organised so that it happens inside a sum over ordered pairs.

## Result

* `ckDirac_ckFueterSymmetrized`: `D V_l = 0` for every word `l`;
* `ckFueterPolynomial_eq_ckFueterMonomial`: `V_α = CK(x^α)` for every exponent `α`.

Nothing here is specific to the Cauchy–Kovalevskaya setting beyond the three identities named
above; the combinatorial lemmas are stated for arbitrary lists.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Two list-combinatorial lemmas -/

/-- **Choosing the first letter.**  As a multiset, the permutations of a nonempty word `a :: l`
are the words `b :: m` with `b` a letter of `a :: l`, counted with multiplicity, and `m` a
permutation of `a :: l` with that occurrence of `b` erased.  Stated for `List.permutations'`,
whose insertion recursion is what makes the induction go through. -/
theorem multiset_permutations'_cons
    {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    ((a :: l).permutations' : Multiset (List α)) =
      ((a :: l : List α) : Multiset α).bind fun b =>
        (((a :: l).erase b).permutations' : Multiset (List α)).map (b :: ·) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
      have hL : ((a :: b :: l).permutations' : Multiset (List α)) =
          ((b :: l).permutations' : Multiset (List α)).bind
            fun m => ((List.permutations'Aux a m : List (List α)) : Multiset (List α)) := by
        rw [List.permutations', ← Multiset.coe_bind]
      have hAux : ∀ (c : α) (m : List α),
          ((List.permutations'Aux a (c :: m) : List (List α)) : Multiset (List α)) =
            ({a :: c :: m} : Multiset (List α)) +
              ((List.permutations'Aux a m : List (List α)) : Multiset (List α)).map (c :: ·) := by
        intro c m
        rw [List.permutations'Aux, ← Multiset.cons_coe, ← Multiset.singleton_add,
          Multiset.map_coe]
      have hIns : ∀ c : α,
          (((b :: l).erase c).permutations' : Multiset (List α)).bind
              (fun m => (((List.permutations'Aux a m : List (List α)) :
                Multiset (List α)).map (c :: ·))) =
            ((a :: (b :: l).erase c).permutations' : Multiset (List α)).map (c :: ·) := by
        intro c
        rw [← Multiset.map_bind, List.permutations', ← Multiset.coe_bind]
      have hFirst :
          (((b :: l : List α) : Multiset α).bind fun c =>
              (((b :: l).erase c).permutations' : Multiset (List α)).map
                fun m => a :: c :: m) =
            ((b :: l).permutations' : Multiset (List α)).map (a :: ·) := by
        rw [ih b, Multiset.map_bind]
        refine Multiset.bind_congr fun c _ => ?_
        rw [Multiset.map_map]
        rfl
      rw [hL, ih b, Multiset.bind_assoc]
      have hpt : ∀ c ∈ ((b :: l : List α) : Multiset α),
          (((((b :: l).erase c).permutations' : Multiset (List α)).map (c :: ·)).bind
              fun m => ((List.permutations'Aux a m : List (List α)) : Multiset (List α))) =
            ((((b :: l).erase c).permutations' : Multiset (List α)).map fun m => a :: c :: m) +
              ((a :: (b :: l).erase c).permutations' : Multiset (List α)).map (c :: ·) := by
        intro c _
        rw [Multiset.bind_map, ← hIns c, ← Multiset.bind_singleton _ (fun m => a :: c :: m),
          ← Multiset.bind_add]
        exact Multiset.bind_congr fun m _ => hAux c m
      rw [Multiset.bind_congr hpt, Multiset.bind_add, hFirst, ← Multiset.cons_coe a (b :: l),
        Multiset.cons_bind]
      simp only [List.erase_cons_head]
      refine congrArg (HAdd.hAdd _) (Multiset.bind_congr fun c hc => ?_)
      refine congrArg (Multiset.map _) ?_
      rw [Multiset.coe_eq_coe]
      refine List.Perm.permutations' ?_
      by_cases hac : a = c
      · subst hac
        rw [List.erase_cons_head]
        exact (List.perm_cons_erase (Multiset.mem_coe.mp hc)).symm
      · rw [List.erase_cons_tail (a := c) (b := a) (l := b :: l) (by simpa using hac)]

/-- **Exchanging the two positions** in a sum over ordered pairs of distinct positions of a
list: summing `F b c` over `b ∈ l` and `c ∈ l.erase b` is the same as summing over `c ∈ l` and
`b ∈ l.erase c`. -/
theorem list_sum_erase_comm
    {α β : Type*} [DecidableEq α] [AddCommMonoid β] (l : List α) (F : α → α → β) :
    (l.map fun b => ((l.erase b).map fun c => F b c).sum).sum =
      (l.map fun c => ((l.erase c).map fun b => F b c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have hperm : ∀ b ∈ l, List.Perm ((a :: l).erase b) (a :: l.erase b) := by
        intro b hb
        by_cases hab : a = b
        · subst hab
          rw [List.erase_cons_head]
          exact List.perm_cons_erase hb
        · rw [List.erase_cons_tail (by simpa using hab)]
      have hL : ∀ b ∈ l, (((a :: l).erase b).map fun c => F b c).sum =
          F b a + ((l.erase b).map fun c => F b c).sum := by
        intro b hb
        rw [((hperm b hb).map _).sum_eq, List.map_cons, List.sum_cons]
      have hR : ∀ c ∈ l, (((a :: l).erase c).map fun b => F b c).sum =
          F a c + ((l.erase c).map fun b => F b c).sum := by
        intro c hc
        rw [((hperm c hc).map _).sum_eq, List.map_cons, List.sum_cons]
      simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
      rw [List.map_congr_left hL, List.map_congr_left hR, List.sum_map_add, List.sum_map_add, ih]
      abel

/-- A finite sum of list sums is the list sum of the finite sums. -/
theorem finset_sum_list_sum_comm
    {ι α β : Type*} [AddCommMonoid β] (s : Finset ι) (L : List α) (g : ι → α → β) :
    ∑ i ∈ s, (L.map fun c => g i c).sum = (L.map fun c => ∑ i ∈ s, g i c).sum := by
  induction L with
  | nil => simp
  | cons c L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- Pulling a left factor out of a list sum. -/
theorem list_sum_map_mul_left'
    {α R : Type*} [NonUnitalNonAssocSemiring R] (L : List α) (r : R) (f : α → R) :
    (L.map fun c => r * f c).sum = r * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons c L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- Pulling a natural scalar out of a list sum. -/
theorem list_sum_map_nsmul'
    {α β : Type*} [AddCommMonoid β] (L : List α) (k : ℕ) (f : α → β) :
    (L.map fun c => k • f c).sum = k • (L.map f).sum := by
  induction L with
  | nil => simp
  | cons c L ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

/-- Pulling a negation out of a list sum. -/
theorem list_sum_map_neg'
    {α β : Type*} [AddCommGroup β] (L : List α) (f : α → β) :
    (L.map fun c => -f c).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons c L ih => simp only [List.map_cons, List.sum_cons, neg_add, ih]

/-- Pulling a condition out of a list sum. -/
theorem list_sum_map_ite'
    {α β : Type*} [AddCommMonoid β] (L : List α) (p : Prop) [Decidable p] (f : α → β) :
    (L.map fun c => if p then f c else 0).sum = if p then (L.map f).sum else 0 := by
  split_ifs <;> simp

/-! ### Choosing the first letter of a symmetrized sum -/

/-- The unnormalised symmetrized sum, as a multiset sum over `List.permutations'`. -/
theorem ckFueterSymmetrizedSum_eq_multiset {n : ℕ} (l : List (Fin n)) :
    ckFueterSymmetrizedSum l =
      ((l.permutations' : Multiset (List (Fin n))).map ckFueterWordProduct).sum := by
  rw [ckFueterSymmetrizedSum, ← Multiset.sum_coe, ← Multiset.map_coe,
    Multiset.coe_eq_coe.mpr (List.permutations_perm_permutations' l)]

/-- The symmetrized sum of the empty word is `1`. -/
@[simp]
theorem ckFueterSymmetrizedSum_nil {n : ℕ} :
    ckFueterSymmetrizedSum ([] : List (Fin n)) = 1 := by
  simp [ckFueterSymmetrizedSum]

/-- **Choosing the first letter.**  The symmetrized sum of a nonempty word is the sum, over its
letters `b` counted with multiplicity, of `z_b` times the symmetrized sum of the word with that
occurrence of `b` erased. -/
theorem ckFueterSymmetrizedSum_cons {n : ℕ} (a : Fin n) (l : List (Fin n)) :
    ckFueterSymmetrizedSum (a :: l) =
      ((a :: l).map fun b =>
        ckFueterVariable b * ckFueterSymmetrizedSum ((a :: l).erase b)).sum := by
  rw [ckFueterSymmetrizedSum_eq_multiset, multiset_permutations'_cons, Multiset.map_bind,
    Multiset.sum_bind, ← Multiset.sum_coe, ← Multiset.map_coe]
  congr 1
  refine Multiset.map_congr rfl fun b _ => ?_
  rw [Multiset.map_map, ckFueterSymmetrizedSum_eq_multiset, ← Multiset.sum_map_mul_left]
  congr 1

/-- The same, for any nonempty word. -/
theorem ckFueterSymmetrizedSum_eq_of_ne_nil {n : ℕ} {l : List (Fin n)} (hl : l ≠ []) :
    ckFueterSymmetrizedSum l =
      (l.map fun b => ckFueterVariable b * ckFueterSymmetrizedSum (l.erase b)).sum := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  exact ckFueterSymmetrizedSum_cons a l'

/-! ### Differentiating a symmetrized sum -/

/-- The `i`-th **erasure sum** of a word: the symmetrized sums of the word with one occurrence
of `i` erased, one summand per occurrence. -/
def ckFueterErasureSum {n : ℕ} (i : Fin n) (l : List (Fin n)) : CKPolynomial n :=
  (l.map fun b => if i = b then ckFueterSymmetrizedSum (l.erase b) else 0).sum

/-- A CK partial derivative kills `1`. -/
theorem ckPartialDerivative_one {n : ℕ} (v : Option (Fin n)) :
    ckPartialDerivative v (1 : CKPolynomial n) = 0 := by
  rw [Algebra.TensorProduct.one_def]
  show ckPartialDerivative v (CKPolynomial.tmul 1 1) = 0
  rw [ckPartialDerivative_tmul, MvPolynomial.pderiv_one]
  simp [CKPolynomial.tmul]

/-- **Differentiating a symmetrized sum**: `∂ᵢ S l = |l| • ∑_{b ∈ l, b = i} S (l.erase b)`.
The symmetrized sums behave like divided powers for the coordinate derivatives. -/
theorem ckPartialDerivative_ckFueterSymmetrizedSum
    {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    ckPartialDerivative (some i) (ckFueterSymmetrizedSum l) =
      l.length • ckFueterErasureSum i l := by
  obtain ⟨d, hd⟩ : ∃ d, l.length = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing l with
  | _ d ih =>
  rcases l with _ | ⟨a, l⟩
  · simp [ckPartialDerivative_one, ckFueterErasureSum]
  rcases l with _ | ⟨b, l⟩
  · -- a single letter: `S [a] = z_a`
    rw [ckFueterSymmetrizedSum_cons]
    simp [ckFueterErasureSum, ckPartialDerivative_ckFueterVariable]
  -- at least two letters: every erasure is nonempty
  set L := a :: b :: l with hL
  have hlen : ∀ c ∈ L, (L.erase c).length = l.length + 1 := by
    intro c hc
    rw [List.length_erase_of_mem hc]
    simp [hL]
  have hne : ∀ c ∈ L, L.erase c ≠ [] := by
    intro c hc h
    have := hlen c hc
    rw [h] at this
    simp at this
  have hih : ∀ c ∈ L, ckPartialDerivative (some i) (ckFueterSymmetrizedSum (L.erase c)) =
      (l.length + 1) • ckFueterErasureSum i (L.erase c) := by
    intro c hc
    rw [ih (l.length + 1) (by simp [hL] at hd; omega) (L.erase c) (hlen c hc), hlen c hc]
  rw [ckFueterSymmetrizedSum_eq_of_ne_nil (by simp [hL]), map_list_sum, List.map_map]
  have hterm : ∀ c ∈ L,
      ((ckPartialDerivative (some i)) ∘ fun b =>
          ckFueterVariable b * ckFueterSymmetrizedSum (L.erase b)) c =
        (if i = c then ckFueterSymmetrizedSum (L.erase c) else 0) +
          (l.length + 1) • (ckFueterVariable c * ckFueterErasureSum i (L.erase c)) := by
    intro c hc
    rw [Function.comp_apply, ckPartialDerivative_mul, ckPartialDerivative_ckFueterVariable,
      hih c hc, mul_smul_comm, ite_mul, one_mul, zero_mul]
  rw [List.map_congr_left hterm, List.sum_map_add, list_sum_map_nsmul']
  -- the second summand is again the erasure sum, by exchanging the two erased positions
  have hswap : (L.map fun c => ckFueterVariable c * ckFueterErasureSum i (L.erase c)).sum =
      ckFueterErasureSum i L := by
    simp only [ckFueterErasureSum]
    have h1 : ∀ c, ckFueterVariable c *
        ((L.erase c).map fun e =>
          if i = e then ckFueterSymmetrizedSum ((L.erase c).erase e) else 0).sum =
        ((L.erase c).map fun e =>
          if i = e then ckFueterVariable c * ckFueterSymmetrizedSum ((L.erase c).erase e)
          else 0).sum := by
      intro c
      rw [← list_sum_map_mul_left']
      congr 1
      exact List.map_congr_left fun e _ => by rw [mul_ite, mul_zero]
    simp only [h1]
    rw [list_sum_erase_comm L fun c e =>
      if i = e then ckFueterVariable c * ckFueterSymmetrizedSum ((L.erase c).erase e) else 0]
    congr 1
    refine List.map_congr_left fun e he => ?_
    rw [list_sum_map_ite']
    split_ifs with hie
    · rw [ckFueterSymmetrizedSum_eq_of_ne_nil (hne e he)]
      congr 1
      exact List.map_congr_left fun c _ => by rw [List.erase_comm]
    · rfl
  rw [hswap]
  have hlenL : L.length = l.length + 1 + 1 := by simp [hL]
  show ckFueterErasureSum i L + (l.length + 1) • ckFueterErasureSum i L =
    L.length • ckFueterErasureSum i L
  rw [hlenL, succ_nsmul _ (l.length + 1), add_comm]

/-! ### The Dirac operator on a symmetrized sum -/

/-- Multiplying on the **left** by a Fueter variable:
`D (z_a G) = z_a D G + ∑ᵢ [eᵢ, z_a] ∂ᵢ G`.  The mirror image of `ckDirac_mul_ckFueterVariable`. -/
theorem ckDirac_ckFueterVariable_mul_left
    {n : ℕ} (a : Fin n) (G : CKPolynomial n) :
    ckDirac (ckFueterVariable a * G) =
      ckFueterVariable a * ckDirac G +
        ∑ i, ckGeneratorCommutator i (ckFueterVariable a) * ckPartialDerivative (some i) G := by
  rw [ckDirac_mul, ckDirac_ckFueterVariable, zero_mul, zero_add]
  have hcomm : ∀ i : Fin n, ckGenerator i * ckFueterVariable a =
      ckFueterVariable a * ckGenerator i + ckGeneratorCommutator i (ckFueterVariable a) := by
    intro i
    rw [ckGeneratorCommutator, add_sub_cancel]
  simp only [hcomm, add_mul, Finset.sum_add_distrib]
  rw [ckDirac, ckSpatialDirac_eq_sum_mul, mul_add, Finset.mul_sum]
  simp only [mul_assoc]
  abel

/-- **The general cancellation.**  The unnormalised symmetrized sum of every word is
CK-monogenic. -/
theorem ckDirac_ckFueterSymmetrizedSum {n : ℕ} (l : List (Fin n)) :
    ckDirac (ckFueterSymmetrizedSum l) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, l.length = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing l with
  | _ d ih =>
  rcases l with _ | ⟨a, l⟩
  · simp
  set L := a :: l with hL
  have hlen : ∀ c ∈ L, (L.erase c).length = l.length := by
    intro c hc
    rw [List.length_erase_of_mem hc]
    simp [hL]
  have hih : ∀ c ∈ L, ckDirac (ckFueterSymmetrizedSum (L.erase c)) = 0 := by
    intro c hc
    exact ih l.length (by simp [hL] at hd; omega) (L.erase c) (hlen c hc)
  rw [ckFueterSymmetrizedSum_cons, ← ckDiracRealLinearMap_apply, map_list_sum, List.map_map]
  -- each summand, by the left product rule and the induction hypotheses
  have hterm : ∀ c ∈ L,
      (ckDiracRealLinearMap ∘ fun b =>
          ckFueterVariable b * ckFueterSymmetrizedSum (L.erase b)) c =
        l.length • ((L.erase c).map fun e =>
          ckGeneratorCommutator e (ckFueterVariable c) *
            ckFueterSymmetrizedSum ((L.erase c).erase e)).sum := by
    intro c hc
    rw [Function.comp_apply, ckDiracRealLinearMap_apply, ckDirac_ckFueterVariable_mul_left, hih c hc,
      mul_zero, zero_add]
    have h1 : ∀ i : Fin n,
        ckGeneratorCommutator i (ckFueterVariable c) *
          ckPartialDerivative (some i) (ckFueterSymmetrizedSum (L.erase c)) =
        l.length • ((L.erase c).map fun e =>
          if i = e then ckGeneratorCommutator i (ckFueterVariable c) *
            ckFueterSymmetrizedSum ((L.erase c).erase e) else 0).sum := by
      intro i
      rw [ckPartialDerivative_ckFueterSymmetrizedSum, hlen c hc, ckFueterErasureSum,
        mul_smul_comm, ← list_sum_map_mul_left']
      congr 2
      exact List.map_congr_left fun e _ => by rw [mul_ite, mul_zero]
    simp only [h1]
    rw [← Finset.smul_sum, finset_sum_list_sum_comm]
    congr 2
    refine List.map_congr_left fun e _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  rw [List.map_congr_left hterm, list_sum_map_nsmul']
  -- the double sum over ordered pairs of distinct positions is its own negative
  set Y := (L.map fun c => ((L.erase c).map fun e =>
    ckGeneratorCommutator e (ckFueterVariable c) *
      ckFueterSymmetrizedSum ((L.erase c).erase e)).sum).sum with hY
  have hneg : Y = -Y := by
    conv_lhs => rw [hY, list_sum_erase_comm]
    rw [hY, ← list_sum_map_neg']
    congr 1
    refine List.map_congr_left fun c _ => ?_
    rw [← list_sum_map_neg']
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [ckGeneratorCommutator_ckFueterVariable_swap, List.erase_comm, ckNegMul']
  have h2 : (2 : ℝ) • Y = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact hneg
  have hY0 : Y = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hY0, smul_zero]
where
  /-- `neg_mul`, with the instances that occur in these goals. -/
  ckNegMul' {n : ℕ} (F G : CKPolynomial n) : (-F) * G = -(F * G) := neg_mul F G

/-- **General monogenicity of the classical symmetrized Fueter product**: `D V_l = 0` for
every word `l`. -/
theorem ckDirac_ckFueterSymmetrized {n : ℕ} (l : List (Fin n)) :
    ckDirac (ckFueterSymmetrized l) = 0 := by
  rw [ckFueterSymmetrized_eq_inv_smul_sum, ckDirac_real_smul, ckDirac_ckFueterSymmetrizedSum,
    smul_zero]

/-- **The general classical Fueter identification** `V_α = CK(x^α)`: every symmetrized ambient
Fueter polynomial is the Cauchy–Kovalevskaya extension of its boundary monomial.  This closes
audit finding `R2`. -/
theorem ckFueterPolynomial_eq_ckFueterMonomial
    {n : ℕ} (α : Fin n →₀ ℕ) :
    ckFueterPolynomial α = ckFueterMonomial 1 α :=
  ckFueterPolynomial_eq_ckFueterMonomial_of_ckDirac_eq_zero α
    (ckDirac_ckFueterSymmetrized (ckFueterExponentWord α))

/-- The same for words: `V_l = CK(x^{α(l)})`. -/
theorem ckFueterSymmetrized_eq_ckFueterMonomial {n : ℕ} (l : List (Fin n)) :
    ckFueterSymmetrized l = ckFueterMonomial 1 (ckWordExponent l) :=
  ckFueterSymmetrized_eq_ckFueterMonomial_of_ckDirac_eq_zero l (ckDirac_ckFueterSymmetrized l)

/-! ### The classical derivative law -/

/-- Counting the matches of a condition in a list sum. -/
theorem list_sum_map_ite_eq
    {α β : Type*} [DecidableEq α] [AddCommMonoid β] (l : List α) (i : α) (f : α → β) :
    (l.map fun b => if i = b then f b else 0).sum = l.count i • f i := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases h : i = a
      · subst h
        simp [succ_nsmul, add_comm]
      · simp [h, Ne.symm h]

/-- **The classical derivative law for the symmetrized Fueter product**:
`∂ᵢ V_l = (count i l) · V_{l.erase i}`, the normalised form of
`ckPartialDerivative_ckFueterSymmetrizedSum`. -/
theorem ckPartialDerivative_ckFueterSymmetrized
    {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    ckPartialDerivative (some i) (ckFueterSymmetrized l) =
      l.count i • ckFueterSymmetrized (l.erase i) := by
  rw [ckFueterSymmetrized_eq_inv_smul_sum, ckFueterSymmetrized_eq_inv_smul_sum,
    LinearMap.map_smul_of_tower, ckPartialDerivative_ckFueterSymmetrizedSum, ckFueterErasureSum,
    list_sum_map_ite_eq]
  by_cases hi : i ∈ l
  · have hlen : l.length = (l.erase i).length + 1 := by
      rw [List.length_erase_of_mem hi]
      have := List.length_pos_of_mem hi
      omega
    rw [hlen]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  · simp [List.count_eq_zero.mpr hi]

/-- The word of an exponent vector counts each coordinate with its multiplicity. -/
theorem count_ckFueterExponentWord {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) :
    (ckFueterExponentWord α).count i = α i := by
  rw [ckFueterExponentWord, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]

/-- Erasing a letter from the word of `α` gives a permutation of the word of `α - εᵢ`. -/
theorem ckFueterExponentWord_erase_perm {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) :
    ((ckFueterExponentWord α).erase i).Perm (ckFueterExponentWord (α - Finsupp.single i 1)) := by
  rw [← Multiset.coe_eq_coe, ckFueterExponentWord, ckFueterExponentWord, ← Multiset.coe_erase,
    Multiset.coe_toList, Multiset.coe_toList]
  refine Multiset.ext' fun j => ?_
  rw [Finsupp.count_toMultiset, Finsupp.tsub_apply]
  by_cases hj : j = i
  · subst hj
    rw [Multiset.count_erase_self, Finsupp.count_toMultiset, Finsupp.single_eq_same]
  · rw [Multiset.count_erase_of_ne hj, Finsupp.count_toMultiset, Finsupp.single_eq_of_ne hj,
      Nat.sub_zero]

/-- **`∂ᵢ V_α = αᵢ · V_{α-εᵢ}`**: the classical derivative law for the Fueter polynomials, in
the exponent indexing.  For `αᵢ = 0` both sides vanish. -/
theorem ckPartialDerivative_ckFueterPolynomial {n : ℕ} (i : Fin n) (α : Fin n →₀ ℕ) :
    ckPartialDerivative (some i) (ckFueterPolynomial α) =
      α i • ckFueterPolynomial (α - Finsupp.single i 1) := by
  rw [ckFueterPolynomial, ckFueterPolynomial, ckPartialDerivative_ckFueterSymmetrized,
    count_ckFueterExponentWord, ckFueterSymmetrized_of_perm (ckFueterExponentWord_erase_perm α i)]

end CliffordAnalysis

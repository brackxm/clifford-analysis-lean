/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.FueterClassical

/-!
# The Fueter polynomials over the distinct rearrangements

`CK/Symmetrized.lean` defines the classical Fueter polynomial as the mean over all `|α|!` orderings
of a word, repeated orderings counted with multiplicity, and `CK/SymmetrizedGeneral.lean` proves it
is `CK(x^α)`. [Del07, p. 1055] sums instead over the distinct rearrangements: the maps
`s : {1, …, k} → {1, …, m}` taking each value `j` exactly `αⱼ` times. Each distinct rearrangement
is counted `α! = α₁! ⋯ αₘ!` times among the orderings, so
`(1/k!) ∑_s z_{s(1)} ⋯ z_{s(k)} = CK(x^α)/α!` (`inv_factorial_smul_ckFueterRearrangementSum`).

## The argument

Both sums satisfy the recursion of choosing the first letter. For the orderings it is
`ckFueterSymmetrizedSum_eq_of_ne_nil`, `S l = ∑_{b ∈ l} z_b S(l.erase b)`, where a letter `i`
occurs `αᵢ` times. For the rearrangements, `s = (i, t)` with `t` a rearrangement of `α − εᵢ`
(`ckFueterRearrangementSum_succ`). Since `αᵢ (α − εᵢ)! = α!` for `αᵢ ≥ 1`
(`factorial_prod_eq_mul_sub_single`), induction on the length gives `S l = α! T(α)`
(`ckFueterSymmetrizedSum_eq_smul_ckFueterRearrangementSum`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

/-- The sum of the ordered ambient products `z_{s(1)} ⋯ z_{s(k)}` over the distinct rearrangements
of exponent `β`: the maps `s : Fin k → Fin n` taking each value `j` exactly `βⱼ` times. -/
def ckFueterRearrangementSum (k : ℕ) (β : Fin n →₀ ℕ) : CKPolynomial n :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin k → Fin n => ∑ i, Finsupp.single (s i) 1 = β),
    ckFueterWordProduct (List.ofFn s)

theorem ckFueterRearrangementSum_zero (β : Fin n →₀ ℕ) :
    ckFueterRearrangementSum 0 β = if β = 0 then 1 else 0 := by
  rw [ckFueterRearrangementSum, Finset.sum_filter, Fintype.sum_unique]
  simp [eq_comm]

/-- `εᵢ + c = β` exactly when `βᵢ ≥ 1` and `c = β − εᵢ`. -/
theorem single_add_eq_iff (i : Fin n) (c β : Fin n →₀ ℕ) :
    Finsupp.single i 1 + c = β ↔ 0 < β i ∧ c = β - Finsupp.single i 1 := by
  constructor
  · rintro rfl
    refine ⟨by simp, ?_⟩
    rw [add_tsub_cancel_left]
  · rintro ⟨hi, rfl⟩
    rw [add_comm, tsub_add_cancel_of_le]
    rw [Finsupp.single_le_iff]
    omega

/-- **Choosing the first letter**: `T_{k+1}(β) = ∑_{βᵢ ≥ 1} zᵢ T_k(β − εᵢ)`. -/
theorem ckFueterRearrangementSum_succ (k : ℕ) (β : Fin n →₀ ℕ) :
    ckFueterRearrangementSum (k + 1) β =
      ∑ i, if 0 < β i then
        ckFueterVariable i * ckFueterRearrangementSum k (β - Finsupp.single i 1) else 0 := by
  rw [ckFueterRearrangementSum, Finset.sum_filter,
    ← (Fin.consEquiv fun _ : Fin (k + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    List.ofFn_succ, ckFueterWordProduct_cons, single_add_eq_iff]
  split_ifs with hi
  · rw [ckFueterRearrangementSum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hi, true_and]
    split_ifs <;> simp
  · simp [hi]

/-- `α! = αᵢ (α − εᵢ)!` for `αᵢ ≥ 1`. -/
theorem factorial_prod_eq_mul_sub_single {β : Fin n →₀ ℕ} {i : Fin n} (hi : 0 < β i) :
    (∏ j, ((β j).factorial : ℝ)) =
      (β i : ℝ) * ∏ j, (((β - Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℝ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _
      (fun j => (((β - Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℝ))
      (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_mul, Nat.mul_factorial_pred hi.ne']
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]

/-- The exponent of a word counts its letters. -/
theorem ckWordExponent_apply (l : List (Fin n)) (i : Fin n) : ckWordExponent l i = l.count i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [ckWordExponent_cons, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : a = i
    · subst h
      simp [add_comm]
    · simp [h]

/-- Erasing a letter of a word lowers its exponent. -/
theorem ckWordExponent_erase {l : List (Fin n)} {b : Fin n} (hb : b ∈ l) :
    ckWordExponent (l.erase b) = ckWordExponent l - Finsupp.single b 1 := by
  rw [ckWordExponent_of_perm (List.perm_cons_erase hb), ckWordExponent_cons, add_tsub_cancel_left]

/-- **The orderings count each rearrangement `α!` times**: `S l = α! T_{|l|}(α)`, `α` the exponent
of the word `l`. -/
theorem ckFueterSymmetrizedSum_eq_smul_ckFueterRearrangementSum (l : List (Fin n)) :
    ckFueterSymmetrizedSum l =
      (∏ j, ((ckWordExponent l j).factorial : ℝ)) •
        ckFueterRearrangementSum l.length (ckWordExponent l) := by
  induction hk : l.length generalizing l with
  | zero =>
    rw [List.length_eq_zero_iff.mp hk]
    simp [ckFueterRearrangementSum_zero]
  | succ k ih =>
    have hl : l ≠ [] := by rintro rfl; simp at hk
    set α := ckWordExponent l with hα
    have hcount : ∀ b, l.count b = α b := fun b => (ckWordExponent_apply l b).symm
    have hrec : ∀ b ∈ l, ckFueterVariable b * ckFueterSymmetrizedSum (l.erase b) =
        (α b : ℝ)⁻¹ • ((∏ j, ((α j).factorial : ℝ)) •
          (ckFueterVariable b * ckFueterRearrangementSum k (α - Finsupp.single b 1))) := by
      intro b hb
      have hb' : 0 < α b := by rw [← hcount]; exact List.count_pos_iff.mpr hb
      have hlen : (l.erase b).length = k := by
        rw [List.length_erase_of_mem hb, hk, Nat.add_sub_cancel]
      rw [ih (l.erase b) hlen, ckWordExponent_erase hb, ← hα, mul_smul_comm,
        factorial_prod_eq_mul_sub_single hb', smul_smul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast hb'.ne'), one_mul]
    rw [ckFueterSymmetrizedSum_eq_of_ne_nil hl, List.map_congr_left hrec,
      Finset.sum_list_map_count, ckFueterRearrangementSum_succ, Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ l.toFinset)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb' : 0 < α b := by
        rw [← hcount]; exact List.count_pos_iff.mpr (List.mem_toFinset.mp hb)
      simp only [hb', ↓reduceIte]
      rw [hcount, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hb'.ne'), one_smul]
    · intro b _ hb
      have : ¬ 0 < α b := by
        rw [← hcount, List.count_pos_iff, ← List.mem_toFinset]; exact hb
      simp only [this, ↓reduceIte, smul_zero]

/-- **[Del07, p. 1055]**: the mean of the ambient products over the distinct rearrangements is
`CK(x^α)/α!`: `(1/k!) ∑_s z_{s(1)} ⋯ z_{s(k)} = V_α/α!` with `V_α = CK(x^α)`, `|α| = k`. -/
theorem inv_factorial_smul_ckFueterRearrangementSum {k : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree = k) :
    ((k.factorial : ℝ)⁻¹ • ckFueterRearrangementSum k α) =
      (∏ j, ((α j).factorial : ℝ))⁻¹ • ckFueterMonomial 1 α := by
  have hlen : (ckFueterExponentWord α).length = k := by
    rw [ckFueterExponentWord, Multiset.length_toList, Finsupp.card_toMultiset, ← hα, Finsupp.degree,
      Finsupp.sum]
    rfl
  have hS := ckFueterSymmetrizedSum_eq_smul_ckFueterRearrangementSum (ckFueterExponentWord α)
  rw [ckWordExponent_ckFueterExponentWord, hlen] at hS
  have hfac : (∏ j, ((α j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  rw [← ckFueterPolynomial_eq_ckFueterMonomial, ckFueterPolynomial,
    ckFueterSymmetrized_eq_inv_smul_sum, hlen, hS, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The same in the source's terms, `zⱼ = xⱼ − x₀eⱼ` written out and `α! = ∏ⱼ αⱼ!` as a
`Finsupp.prod`. -/
theorem inv_factorial_smul_sum_ofFn_prod_eq {k : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree = k) :
    ((k.factorial : ℝ)⁻¹ • ∑ s ∈ Finset.univ.filter
        (fun s : Fin k → Fin n => ∑ i, Finsupp.single (s i) 1 = α),
      (List.ofFn fun i => CKPolynomial.spatialCoordinate (s i) -
        CKPolynomial.tmul (euclideanCliffordGenerator (s i)) (MvPolynomial.X none)).prod) =
      (α.prod fun _ a => (a.factorial : ℝ))⁻¹ • ckFueterMonomial 1 α := by
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp),
    ← inv_factorial_smul_ckFueterRearrangementSum hα, ckFueterRearrangementSum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ckFueterWordProduct, List.map_ofFn]
  congr 2
  funext i
  exact (ckFueterVariable_eq_spatial_sub_time_generator (s i)).symm

end CliffordAnalysis

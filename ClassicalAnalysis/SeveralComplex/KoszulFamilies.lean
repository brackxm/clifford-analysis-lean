/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.DbarForms

/-!
# Coefficient families: exterior multiplication, contraction and the Koszul Laplacian

The fourth step of the `∂̄`-problem, its algebra. A form `∑_K f_K w_K` in the basis
`w_K = w_{k₁} ∧ ⋯ ∧ w_{k_q}` (`k₁ < ⋯ < k_q`) of `⋀ℂᵐ` with coefficients in a complex vector space
`V` is the family `f : Finset (Fin m) → V`. On the families:

* `kWedge k` — the exterior multiplication `w_k ∧`, `(w_k ∧ f)_K = ε(k, K) f_{K ∖ k}` for `k ∈ K`,
  with the Koszul sign `ε(k, K) = (−1)^{#{i ∈ K, i < k}}` of `DbarForms.lean`;
* `kContr k` — the contraction `w_k*⌋`, `(w_k*⌋f)_K = ε(k, K ∪ k) f_{K ∪ k}` for `k ∉ K`;
* the canonical anticommutation relations `{w_k ∧, w_l ∧} = 0`, `{w_k*⌋, w_l*⌋} = 0`,
  `{w_k ∧, w_l*⌋} = δ_{kl}` (`kWedge_anticomm`, `kContr_anticomm`, `kWedge_mul_kContr_add`);
* `famL a` — an operator `a` of `V` acting on every coefficient, commuting with both;
* **the Koszul Laplacian** (`koszul_sq_eq_zero`, `koszul_mul_add`): for pairwise commuting
  `aₖ`, `bₖ`, `X = ∑ w_k ∧ aₖ` and `Y = ∑ w_k*⌋ bₖ` satisfy `X² = Y² = 0` and
  `XY + YX = ∑ aₖbₖ` on every coefficient — the algebra of `∂̄² = 0` and `∂̄∂̄* + ∂̄*∂̄ = −½Δ`;
* `degProj d` — the part of degree `d` (`#K = d`), shifted by `w_k ∧` and `w_k*⌋`;
* `kComp` — the complement map `(⋆f)_K = σ(K) f_{Kᶜ}`, `σ(K) = (−1)^{∑_{i ∈ K} i}`, with
  `⋆ w_k*⌋ = w_k ∧ ⋆` and `⋆⋆ = ±1` (`kComp_mul_kContr`, `kComp_kComp`): a Hodge star of the
  families, which turns a contraction complex into an exterior one.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis.SeveralComplex

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ## Signs -/

theorem koszulSign_mul_self (k : Fin m) (K : Finset (Fin m)) :
    koszulSign k K * koszulSign k K = 1 := by
  simp only [koszulSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The sign of `{w_k ∧, w_l*⌋} = 0`, `k ≠ l`, `k ∈ K`, `l ∉ K`. -/
private theorem koszulSign_wedge_contr {k l : Fin m} (hkl : k ≠ l) {K : Finset (Fin m)} (hk : k ∈ K)
    (hl : l ∉ K) :
    koszulSign k K * koszulSign l (insert l (K.erase k)) =
      -(koszulSign l (insert l K) * koszulSign k (insert l K)) := by
  have h := koszulSign_mul_koszulSign_erase hkl (mem_insert_of_mem hk) (mem_insert_self l K)
  rw [erase_insert hl, erase_insert_of_ne (Ne.symm hkl)] at h
  have ea := koszulSign_mul_self k K
  have ec := koszulSign_mul_self k (insert l K)
  linear_combination koszulSign k K * koszulSign k (insert l K) * h -
    koszulSign k K * koszulSign l (insert l (K.erase k)) * ec -
    koszulSign l (insert l K) * koszulSign k (insert l K) * ea

/-- The sign of `{w_k*⌋, w_l*⌋} = 0`, `k ≠ l`, `k, l ∉ K`. -/
private theorem koszulSign_contr_contr {k l : Fin m} (hkl : k ≠ l) {K : Finset (Fin m)} (hk : k ∉ K)
    (hl : l ∉ K) :
    koszulSign k (insert k K) * koszulSign l (insert l (insert k K)) =
      -(koszulSign l (insert l K) * koszulSign k (insert k (insert l K))) := by
  have hk' : k ∈ insert l (insert k K) := mem_insert_of_mem (mem_insert_self k K)
  have hl' : l ∉ insert k K := fun h => hl ((mem_insert.1 h).resolve_left (Ne.symm hkl))
  have h := koszulSign_mul_koszulSign_erase hkl hk' (mem_insert_self l _)
  rw [erase_insert_of_ne (Ne.symm hkl), erase_insert hk, erase_insert hl'] at h
  rw [insert_comm k l K]
  linear_combination h

/-! ## The operators -/

/-- **The exterior multiplication `w_k ∧`** on coefficient families. -/
def kWedge (k : Fin m) : Module.End ℂ (Finset (Fin m) → V) where
  toFun f K := if k ∈ K then koszulSign k K • f (K.erase k) else 0
  map_add' f g := funext fun K => by by_cases h : k ∈ K <;> simp [h, smul_add]
  map_smul' c f := funext fun K => by by_cases h : k ∈ K <;> simp [h, smul_comm c]

/-- **The contraction `w_k*⌋`** on coefficient families. -/
def kContr (k : Fin m) : Module.End ℂ (Finset (Fin m) → V) where
  toFun f K := if k ∈ K then 0 else koszulSign k (insert k K) • f (insert k K)
  map_add' f g := funext fun K => by by_cases h : k ∈ K <;> simp [h, smul_add]
  map_smul' c f := funext fun K => by by_cases h : k ∈ K <;> simp [h, smul_comm c]

theorem kWedge_apply (k : Fin m) (f : Finset (Fin m) → V) (K : Finset (Fin m)) :
    kWedge k f K = if k ∈ K then koszulSign k K • f (K.erase k) else 0 := rfl

theorem kContr_apply (k : Fin m) (f : Finset (Fin m) → V) (K : Finset (Fin m)) :
    kContr k f K = if k ∈ K then 0 else koszulSign k (insert k K) • f (insert k K) := rfl

/-- **`{w_k ∧, w_l ∧} = 0`**. -/
theorem kWedge_anticomm (k l : Fin m) :
    (kWedge k * kWedge l + kWedge l * kWedge k : Module.End ℂ (Finset (Fin m) → V)) = 0 := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp only [LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, kWedge_apply,
    LinearMap.zero_apply,
    Pi.zero_apply, mem_erase]
  by_cases hkl : k = l
  · subst hkl; simp
  by_cases hk : k ∈ K
  swap
  · simp [hk]
  by_cases hl : l ∈ K
  swap
  · simp [hl]
  simp only [hk, hl, Ne.symm hkl, hkl, ne_eq, not_false_eq_true, true_and, ite_true, smul_smul]
  rw [erase_right_comm, ← add_smul, koszulSign_mul_koszulSign_erase hkl hk hl, neg_add_cancel,
    zero_smul]

/-- **`{w_k*⌋, w_l*⌋} = 0`**. -/
theorem kContr_anticomm (k l : Fin m) :
    (kContr k * kContr l + kContr l * kContr k : Module.End ℂ (Finset (Fin m) → V)) = 0 := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp only [LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, kContr_apply,
    LinearMap.zero_apply,
    Pi.zero_apply, mem_insert]
  by_cases hkl : k = l
  · subst hkl; simp
  by_cases hk : k ∈ K
  · simp [hk]
  by_cases hl : l ∈ K
  · simp [hl]
  simp only [hk, hl, hkl, Ne.symm hkl, or_false, ite_false, smul_smul]
  have h := koszulSign_contr_contr hkl hk hl
  rw [insert_comm k l K] at h ⊢
  rw [← add_smul, h, neg_add_cancel, zero_smul]

/-- **`{w_k ∧, w_l*⌋} = δ_{kl}`**. -/
theorem kWedge_mul_kContr_add (k l : Fin m) :
    (kWedge k * kContr l + kContr l * kWedge k : Module.End ℂ (Finset (Fin m) → V)) =
      if k = l then 1 else 0 := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp only [LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, kWedge_apply, kContr_apply,
    mem_erase,
    mem_insert]
  by_cases hkl : k = l
  · subst hkl
    by_cases hk : k ∈ K
    · simp [hk, smul_smul, koszulSign_mul_self, insert_erase hk]
    · simp [hk, smul_smul, koszulSign_mul_self, erase_insert hk]
  · simp only [hkl, ite_false, LinearMap.zero_apply, Pi.zero_apply]
    by_cases hk : k ∈ K
    swap
    · simp [hk]
    by_cases hl : l ∈ K
    · simp [hl, Ne.symm hkl]
    simp only [hk, hl, Ne.symm hkl, ne_eq, not_false_eq_true, and_false, or_true, ite_true,
      ite_false, smul_smul]
    rw [erase_insert_of_ne (Ne.symm hkl), ← add_smul, koszulSign_wedge_contr hkl hk hl,
      neg_add_cancel, zero_smul]

/-! ## Operators on every coefficient -/

/-- An operator `a` of `V` acting on every coefficient. -/
def famL (a : Module.End ℂ V) : Module.End ℂ (Finset (Fin m) → V) where
  toFun f K := a (f K)
  map_add' _ _ := funext fun _ => map_add a _ _
  map_smul' _ _ := funext fun _ => map_smul a _ _

theorem famL_apply (a : Module.End ℂ V) (f : Finset (Fin m) → V) (K : Finset (Fin m)) :
    famL a f K = a (f K) := rfl

theorem famL_mul (a b : Module.End ℂ V) :
    (famL (a * b) : Module.End ℂ (Finset (Fin m) → V)) = famL a * famL b := rfl

private theorem famL_sum {ι : Type*} (s : Finset ι) (a : ι → Module.End ℂ V) :
    (famL (∑ i ∈ s, a i) : Module.End ℂ (Finset (Fin m) → V)) = ∑ i ∈ s, famL (a i) := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp [famL_apply, LinearMap.sum_apply]

theorem kWedge_mul_famL (k : Fin m) (a : Module.End ℂ V) :
    (kWedge k * famL a : Module.End ℂ (Finset (Fin m) → V)) = famL a * kWedge k := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp only [mul_apply_eq_comp, kWedge_apply, famL_apply]
  split_ifs <;> simp

theorem kContr_mul_famL (k : Fin m) (a : Module.End ℂ V) :
    (kContr k * famL a : Module.End ℂ (Finset (Fin m) → V)) = famL a * kContr k := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp only [mul_apply_eq_comp, kContr_apply, famL_apply]
  split_ifs <;> simp

/-! ## The Koszul Laplacian -/

/-- **`X² = 0`** for `X = ∑ w_k ∧ aₖ`, the `aₖ` commuting. -/
theorem koszul_sq_eq_zero (a : Fin m → Module.End ℂ V) (ha : ∀ j k, a j * a k = a k * a j) :
    (∑ k, kWedge k * famL (a k)) * (∑ k, kWedge k * famL (a k)) = 0 := by
  rw [Finset.sum_mul_sum]
  have e : ∀ j k : Fin m, kWedge j * famL (a j) * (kWedge k * famL (a k)) =
      (kWedge j * kWedge k : Module.End ℂ (Finset (Fin m) → V)) * famL (a j * a k) := by
    intro j k
    rw [famL_mul, mul_assoc, ← mul_assoc (famL (a j)), ← kWedge_mul_famL]
    simp only [mul_assoc]
  simp_rw [e]
  refine sum_sum_eq_zero_of_antisymm_on ℂ _ _ fun j _ k _ => ?_
  rw [ha j k, eq_neg_iff_add_eq_zero, ← add_mul, kWedge_anticomm, zero_mul]

/-- **`Y² = 0`** for `Y = ∑ w_k*⌋ bₖ`, the `bₖ` commuting. -/
theorem koszulContr_sq_eq_zero (b : Fin m → Module.End ℂ V) (hb : ∀ j k, b j * b k = b k * b j) :
    (∑ k, kContr k * famL (b k)) * (∑ k, kContr k * famL (b k)) = 0 := by
  rw [Finset.sum_mul_sum]
  have e : ∀ j k : Fin m, kContr j * famL (b j) * (kContr k * famL (b k)) =
      (kContr j * kContr k : Module.End ℂ (Finset (Fin m) → V)) * famL (b j * b k) := by
    intro j k
    rw [famL_mul, mul_assoc, ← mul_assoc (famL (b j)), ← kContr_mul_famL]
    simp only [mul_assoc]
  simp_rw [e]
  refine sum_sum_eq_zero_of_antisymm_on ℂ _ _ fun j _ k _ => ?_
  rw [hb j k, eq_neg_iff_add_eq_zero, ← add_mul, kContr_anticomm, zero_mul]

/-- **`XY + YX = ∑ aₖbₖ`** for `X = ∑ w_k ∧ aₖ`, `Y = ∑ w_k*⌋ bₖ`, the `aⱼ` commuting with the
`bₖ`. -/
theorem koszul_mul_add (a b : Fin m → Module.End ℂ V) (hab : ∀ j k, b k * a j = a j * b k) :
    (∑ k, kWedge k * famL (a k)) * (∑ k, kContr k * famL (b k)) +
        (∑ k, kContr k * famL (b k)) * (∑ k, kWedge k * famL (a k)) =
      famL (∑ k, a k * b k) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := univ) (t := univ)
    (f := fun k j => kContr k * famL (b k) * (kWedge j * famL (a j))), ← Finset.sum_add_distrib]
  have e : ∀ j k : Fin m, kWedge j * famL (a j) * (kContr k * famL (b k)) +
      kContr k * famL (b k) * (kWedge j * famL (a j)) =
      (kWedge j * kContr k + kContr k * kWedge j : Module.End ℂ (Finset (Fin m) → V)) *
        famL (a j * b k) := by
    intro j k
    have e1 : kWedge j * famL (a j) * (kContr k * famL (b k)) =
        (kWedge j * kContr k : Module.End ℂ (Finset (Fin m) → V)) * famL (a j * b k) := by
      rw [famL_mul, mul_assoc, ← mul_assoc (famL (a j)), ← kContr_mul_famL]
      simp only [mul_assoc]
    have e2 : kContr k * famL (b k) * (kWedge j * famL (a j)) =
        (kContr k * kWedge j : Module.End ℂ (Finset (Fin m) → V)) * famL (a j * b k) := by
      rw [← hab, famL_mul, mul_assoc, ← mul_assoc (famL (b k)), ← kWedge_mul_famL]
      simp only [mul_assoc]
    rw [e1, e2, ← add_mul]
  simp_rw [← Finset.sum_add_distrib, e, kWedge_mul_kContr_add, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, famL_sum]

/-! ## Degrees -/

/-- **The part of degree `d`**: the coefficients with `#K = d`. -/
def degProj (d : ℕ) : Module.End ℂ (Finset (Fin m) → V) where
  toFun f K := if K.card = d then f K else 0
  map_add' f g := funext fun K => by by_cases h : K.card = d <;> simp [h]
  map_smul' c f := funext fun K => by by_cases h : K.card = d <;> simp [h]

private theorem degProj_apply (d : ℕ) (f : Finset (Fin m) → V) (K : Finset (Fin m)) :
    degProj d f K = if K.card = d then f K else 0 := rfl

/-- `f` has degree `d`: every coefficient with `#K ≠ d` vanishes. -/
def IsDeg (d : ℕ) (f : Finset (Fin m) → V) : Prop := ∀ K, K.card ≠ d → f K = 0

theorem isDeg_iff_degProj (d : ℕ) (f : Finset (Fin m) → V) : IsDeg d f ↔ degProj d f = f := by
  refine ⟨fun h => funext fun K => ?_, fun h K hK => ?_⟩
  · rw [degProj_apply]; split_ifs with hK
    · rfl
    · exact (h K hK).symm
  · rw [← h, degProj_apply]; simp [hK]

theorem isDeg_degProj (d : ℕ) (f : Finset (Fin m) → V) : IsDeg d (degProj d f) :=
  fun K hK => by simp [degProj_apply, hK]

private theorem kWedge_mul_degProj (k : Fin m) (d : ℕ) :
    (kWedge k * degProj d : Module.End ℂ (Finset (Fin m) → V)) = degProj (d + 1) * kWedge k := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp only [mul_apply_eq_comp, kWedge_apply, degProj_apply]
  by_cases hk : k ∈ K
  · have := card_erase_add_one hk
    by_cases hd : K.card = d + 1
    · simp [hk, hd]
    · simp [hk, hd]; omega
  · simp [hk]

private theorem kContr_mul_degProj (k : Fin m) (d : ℕ) :
    (kContr k * degProj (d + 1) : Module.End ℂ (Finset (Fin m) → V)) = degProj d * kContr k := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp only [mul_apply_eq_comp, kContr_apply, degProj_apply]
  by_cases hk : k ∈ K
  · simp [hk]
  · have := card_insert_of_notMem hk
    by_cases hd : K.card = d <;> simp [hk, hd, this]

theorem famL_mul_degProj (a : Module.End ℂ V) (d : ℕ) :
    (famL a * degProj d : Module.End ℂ (Finset (Fin m) → V)) = degProj d * famL a := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp only [mul_apply_eq_comp, famL_apply, degProj_apply]
  split_ifs <;> simp

/-- `X = ∑ w_k ∧ aₖ` raises the degree by one. -/
theorem koszul_mul_degProj (a : Fin m → Module.End ℂ V) (d : ℕ) :
    (∑ k, kWedge k * famL (a k)) * degProj d =
      degProj (d + 1) * (∑ k, kWedge k * famL (a k) : Module.End ℂ (Finset (Fin m) → V)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, famL_mul_degProj]
  simp only [← mul_assoc, kWedge_mul_degProj]

/-- `Y = ∑ w_k*⌋ bₖ` lowers the degree by one. -/
private theorem koszulContr_mul_degProj (b : Fin m → Module.End ℂ V) (d : ℕ) :
    (∑ k, kContr k * famL (b k)) * degProj (d + 1) =
      degProj d * (∑ k, kContr k * famL (b k) : Module.End ℂ (Finset (Fin m) → V)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, famL_mul_degProj]
  simp only [← mul_assoc, kContr_mul_degProj]

/-- `X = ∑ w_k ∧ aₖ` maps degree `d` to degree `d + 1`. -/
private theorem isDeg_koszul (a : Fin m → Module.End ℂ V) {d : ℕ} {f : Finset (Fin m) → V}
    (hf : IsDeg d f) :
    IsDeg (d + 1) ((∑ k, kWedge k * famL (a k) : Module.End ℂ (Finset (Fin m) → V)) f) := by
  rw [isDeg_iff_degProj] at hf ⊢
  rw [← mul_apply_eq_comp, ← koszul_mul_degProj, mul_apply_eq_comp, hf]

/-- `Y = ∑ w_k*⌋ bₖ` maps degree `d + 1` to degree `d`. -/
private theorem isDeg_koszulContr (b : Fin m → Module.End ℂ V) {d : ℕ} {f : Finset (Fin m) → V}
    (hf : IsDeg (d + 1) f) :
    IsDeg d ((∑ k, kContr k * famL (b k) : Module.End ℂ (Finset (Fin m) → V)) f) := by
  rw [isDeg_iff_degProj] at hf ⊢
  rw [← mul_apply_eq_comp, ← koszulContr_mul_degProj, mul_apply_eq_comp, hf]

/-- `Y = ∑ w_k*⌋ bₖ` vanishes in degree `0`. -/
private theorem koszulContr_eq_zero_of_isDeg_zero (b : Fin m → Module.End ℂ V)
    {f : Finset (Fin m) → V} (hf : IsDeg 0 f) :
    (∑ k, kContr k * famL (b k) : Module.End ℂ (Finset (Fin m) → V)) f = 0 := by
  funext K
  simp only [LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp, kContr_apply, famL_apply,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hk
  · rfl
  · rw [hf (insert k K) (by simp [card_insert_of_notMem hk]), map_zero, smul_zero]

/-- `XY` preserves the degree. -/
theorem isDeg_koszul_koszulContr (a b : Fin m → Module.End ℂ V) {d : ℕ}
    {f : Finset (Fin m) → V} (hf : IsDeg d f) :
    IsDeg d ((∑ k, kWedge k * famL (a k) : Module.End ℂ (Finset (Fin m) → V))
      ((∑ k, kContr k * famL (b k) : Module.End ℂ (Finset (Fin m) → V)) f)) := by
  rcases d with _ | d
  · rw [koszulContr_eq_zero_of_isDeg_zero b hf, map_zero]
    exact fun _ _ => rfl
  · exact isDeg_koszul a (isDeg_koszulContr b hf)

/-- `YX` preserves the degree. -/
theorem isDeg_koszulContr_koszul (a b : Fin m → Module.End ℂ V) {d : ℕ}
    {f : Finset (Fin m) → V} (hf : IsDeg d f) :
    IsDeg d ((∑ k, kContr k * famL (b k) : Module.End ℂ (Finset (Fin m) → V))
      ((∑ k, kWedge k * famL (a k) : Module.End ℂ (Finset (Fin m) → V)) f)) :=
  isDeg_koszulContr b (isDeg_koszul a hf)

/-! ## The harmonic primitive -/

/-- **The proof of [BDeSLS13, Theorem 5']**, with a projection: for `A`, `B` of square zero with
`AB + BA` onto, a projection `P` commuting with `AB + BA` and preserved by `AB`, and `Aα = φ`,
`Pα = α`, the form `ψ = α + AB β`, `(AB + BA) β = −α`, `Pβ = β`, has `Pψ = ψ`, `Aψ = φ`,
`Bψ = 0`. -/
theorem exists_harmonic_primitive {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A B P : Module.End ℂ M} (hA : A * A = 0) (hB : B * B = 0)
    (hL : Function.Surjective (A * B + B * A)) (hPP : P * P = P)
    (hPL : P * (A * B + B * A) = (A * B + B * A) * P) (hP : ∀ x, P x = x → P (A (B x)) = A (B x))
    {α φ : M} (hα : A α = φ) (hPα : P α = α) : ∃ ψ, P ψ = ψ ∧ A ψ = φ ∧ B ψ = 0 := by
  obtain ⟨β', hβ'⟩ := hL (-α)
  have hβ : (A * B + B * A) (P β') = -α := by
    rw [← mul_apply_eq_comp, ← hPL, mul_apply_eq_comp, hβ', map_neg, hPα]
  have hPβ : P (P β') = P β' := by rw [← mul_apply_eq_comp, hPP]
  refine ⟨α + A (B (P β')), ?_, ?_, ?_⟩
  · rw [map_add, hPα, hP _ hPβ]
  · rw [map_add, hα, ← mul_apply_eq_comp A A, hA, LinearMap.zero_apply, add_zero]
  · have h1 : B (A (B (P β'))) = -B α := by
      have := congrArg B hβ
      rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_add, map_neg,
        ← mul_apply_eq_comp B B, hB, LinearMap.zero_apply, add_zero] at this
      exact this
    rw [map_add, h1, add_neg_cancel]

/-! ## The complement map -/

/-- The sign `σ(K) = (−1)^{∑_{i ∈ K} i}`. -/
def compSign (K : Finset (Fin m)) : ℂ := (-1) ^ (∑ i ∈ K, (i : ℕ))

theorem compSign_mul_self (K : Finset (Fin m)) : compSign K * compSign K = 1 := by
  simp only [compSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **The complement map** `(⋆f)_K = σ(K) f_{Kᶜ}`. -/
def kComp : Module.End ℂ (Finset (Fin m) → V) where
  toFun f K := compSign K • f Kᶜ
  map_add' f g := funext fun K => by simp [smul_add]
  map_smul' c f := funext fun K => by simp [smul_comm c]

theorem kComp_apply (f : Finset (Fin m) → V) (K : Finset (Fin m)) : kComp f K = compSign K • f Kᶜ :=
  rfl

private theorem card_filter_lt_add_compl (K : Finset (Fin m)) (k : Fin m) :
    (K.filter (· < k)).card + (Kᶜ.filter (· < k)).card = k.val := by
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
    union_compl]
  rw [show (univ.filter fun x : Fin m => x < k) = Iio k by ext; simp]
  exact Fin.card_Iio k

/-- `σ(K) ε(k, Kᶜ ∪ k) = ε(k, K) σ(K ∖ k)` for `k ∈ K`. -/
private theorem compSign_koszulSign {k : Fin m} {K : Finset (Fin m)} (hk : k ∈ K) :
    compSign K * koszulSign k (insert k Kᶜ) = koszulSign k K * compSign (K.erase k) := by
  have h1 : compSign K = (-1) ^ (k : ℕ) * compSign (K.erase k) := by
    rw [compSign, compSign, ← sum_erase_add _ _ hk, pow_add, mul_comm]
  have h2 : (insert k Kᶜ).filter (· < k) = Kᶜ.filter (· < k) := by
    simp [filter_insert]
  have h3 : koszulSign k K * koszulSign k (insert k Kᶜ) = (-1) ^ (k : ℕ) := by
    rw [koszulSign, koszulSign, h2, ← pow_add, card_filter_lt_add_compl]
  have eb := koszulSign_mul_self k (insert k Kᶜ)
  linear_combination koszulSign k (insert k Kᶜ) * h1 +
    compSign (K.erase k) * koszulSign k K * eb -
    compSign (K.erase k) * koszulSign k (insert k Kᶜ) * h3

/-- **`⋆ w_k*⌋ = w_k ∧ ⋆`**. -/
theorem kComp_mul_kContr (k : Fin m) :
    (kComp * kContr k : Module.End ℂ (Finset (Fin m) → V)) = kWedge k * kComp := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp only [mul_apply_eq_comp, kComp_apply, kContr_apply, kWedge_apply, mem_compl]
  by_cases hk : k ∈ K
  · simp only [hk, not_true_eq_false, ite_false, ite_true, smul_smul]
    rw [compSign_koszulSign hk, ← compl_erase]
  · simp [hk]

/-- **`⋆⋆ = κ`**, `κ = (−1)^{∑ i} = ±1`. -/
theorem kComp_kComp (f : Finset (Fin m) → V) :
    kComp (kComp f) = compSign (univ : Finset (Fin m)) • f := by
  funext K
  simp only [kComp_apply, compl_compl, smul_smul, Pi.smul_apply]
  congr 1
  rw [compSign, compSign, compSign, ← pow_add, ← sum_union disjoint_compl_right, union_compl]

/-- `⋆` is invertible. -/
theorem kComp_injective : Function.Injective (kComp : Module.End ℂ (Finset (Fin m) → V)) := by
  intro f g h
  have := congrArg kComp h
  rw [kComp_kComp, kComp_kComp] at this
  have hu := compSign_mul_self (univ : Finset (Fin m))
  have h' := congrArg (compSign (univ : Finset (Fin m)) • ·) this
  simpa [smul_smul, hu] using h'

theorem kComp_mul_famL (a : Module.End ℂ V) :
    (kComp * famL a : Module.End ℂ (Finset (Fin m) → V)) = famL a * kComp := by
  refine LinearMap.ext fun f => funext fun K => ?_
  simp [kComp_apply, famL_apply]

/-- `⋆` maps the part of degree `d` to the part of degree `m − d`. -/
theorem isDeg_kComp {d : ℕ} {f : Finset (Fin m) → V} (hf : IsDeg d f) :
    IsDeg (m - d) (kComp f) := fun K hK => by
  rw [kComp_apply, hf Kᶜ (fun h => hK ?_), smul_zero]
  rw [← h, card_compl, Fintype.card_fin]
  have := card_le_univ K
  simp only [Fintype.card_fin] at this
  omega

end ClassicalAnalysis.SeveralComplex

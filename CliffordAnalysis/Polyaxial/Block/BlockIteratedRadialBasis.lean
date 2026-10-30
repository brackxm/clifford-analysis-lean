/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialCompat
public import CliffordAnalysis.Polyaxial.Block.BlockRadialSlice
public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicBasis

/-!
# The iterated Jacobi factors are a basis of the radial factors

[DSS92, II.4, (4.1)–(4.2), p. 256; Lemmas 4.3–4.4, pp. 256–260; Theorem 4.5, p. 262], iterated
along `ℝ^m = ℝ^{m₀} × ℝ^{m − m₀}`: for `N + 1` blocks, a radial factor `u` of codegree `t ≤ c`
of the tail, extended by `x₀ = 0`, is sent by the two-block Jacobi factor
`S_{s,k₀,|k'|+t}`, `s = k₀ + |k'| + c`, to a radial factor of codegree `c`
(`exists_iterated_polyRadialFactor`). This file shows that these iterated factors, over all
`t ≤ c`, give every radial factor of codegree `c` exactly once:
`R_c(m, k) ≅ ⨁_{t ≤ c} R_t(m ∘ succ, k ∘ succ)`.

* `eq_zero_of_sum_jacobiFactor_eq_zero` — **two blocks**: `∑_t S_{s,k,l_t} f_t = 0` with distinct
  `l_t` and `f_t ∈ M⁺_{(k,l_t)}` forces every `f_t = 0`: the `S_{s,k,l_t} f_t` lie in the mutually
  Fischer-orthogonal spaces `W_{k,l_t,s−k−l_t}` (`cliffordFischerInner_sepSpan_eq_zero`), and
  `S_{s,k,l}` is injective on `M⁺_{(k,l)}` (`eq_zero_of_jacobiFactor_eq_zero`).
* `eq_zero_of_polyRadialCombination_eq_zero` — `R_v P = 0` with `P ≠ 0` forces `v = 0`.
* `polyJacobiVec`, `polyJacobiVec_spec` — the coefficient map of the Jacobi factor
  (`polyRadialCompat_jacobiFactor`).
* `polyIteratedVec`, `polyRadialCombination_polyIteratedVec`, `polyIteratedVec_mem` — **the
  iterated factor** `u ↦ w`, `R_w P = S_{s,k₀,|k'|+t}(R_{(0,u)} P)`, linear in `u`, a radial factor
  of codegree `c`.
* `polyIteratedMap`, `injective_polyIteratedMap` — `(u_t)_{t ≤ c} ↦ ∑_t w(u_t)`, injective.
* `finrank_polySepMonogenicSubmodule_ne_zero` — a nonzero `P₀ ∈ M⁺_{(k)}` gives `dim M⁺_{(k)} ≠ 0`.
* `polyIteratedEquiv`, `polyIteratedBasis` — **the iterated factors give a basis**: for blocks
  `ℝ^{a_j+1}`, `N ≥ 1`, `M⁺_{(k)} ≠ 0` and `M⁺_{(k')} ≠ 0` for the tail, the map is a linear
  isomorphism `⨁_{t ≤ c} R_t(tail) ≃ R_c`, both of dimension `N multichoose c`; bases of the tail
  radial factors give the basis of `ker D` by the iterated Jacobi factors.

## Deviations from the source

The source states the splitting for two blocks and iterates it informally; here the iteration is
along the first block and the rest, with the tail treated by its radial factors, and requires
`M⁺_{(k)} ≠ 0` for the given and for the tail degrees, so that the dimension formula
`finrank_polyRadialFactors_mul` applies to both.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

/-! ## Two blocks -/

/-- **Jacobi factors of different degrees are independent** ([DSS92, II.4, Theorem 4.5,
pp. 262–263]): for `ℝ^{a+b}`, `a, b ≥ 1`, distinct `l_t` with `k + l_t ≤ s` and
`f_t ∈ M⁺_{(k,l_t)}`, `∑_t S_{s,k,l_t} f_t = 0` forces every `f_t = 0`. -/
theorem eq_zero_of_sum_jacobiFactor_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {s k : ℕ}
    {ι : Type*} (T : Finset ι) (l : ι → ℕ) (hl : Set.InjOn l T) (hls : ∀ t ∈ T, k + l t ≤ s)
    {f : ι → CliffordPolynomial (a + b)}
    (hf : ∀ t ∈ T, f t ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k (l t))
    (h : ∑ t ∈ T, jacobiFactor (firstBlock a b) (secondBlock a b) s k (l t) (f t) = 0) :
    ∀ t ∈ T, f t = 0 := by
  intro t₀ ht₀
  have hsum : cliffordFischerInner
      (jacobiFactor (firstBlock a b) (secondBlock a b) s k (l t₀) (f t₀))
      (∑ t ∈ T, jacobiFactor (firstBlock a b) (secondBlock a b) s k (l t) (f t)) =
      cliffordFischerInner (jacobiFactor (firstBlock a b) (secondBlock a b) s k (l t₀) (f t₀))
        (jacobiFactor (firstBlock a b) (secondBlock a b) s k (l t₀) (f t₀)) := by
    rw [← cliffordFischerBilin_apply, map_sum, Finset.sum_eq_single t₀]
    · rfl
    · intro t ht hne
      rw [cliffordFischerBilin_apply]
      refine cliffordFischerInner_sepSpan_eq_zero ha hb ?_
        (jacobiFactor_mem_sepSpan (hf t₀ ht₀) (hls t₀ ht₀))
        (jacobiFactor_mem_sepSpan (hf t ht) (hls t ht))
      intro he
      simp only [Prod.mk.injEq] at he
      exact hne (hl ht₀ ht he.2.1).symm
    · intro hn
      exact absurd ht₀ hn
  rw [h, ← cliffordFischerBilin_apply, map_zero] at hsum
  have hJ := (cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff _).1
    (by rw [← hsum, map_zero])
  exact eq_zero_of_jacobiFactor_eq_zero ha hb (hf t₀ ht₀) (hls t₀ ht₀) hJ

/-! ## `N + 1` blocks -/

section Iterated

variable {N : ℕ} {m : Fin (N + 1) → ℕ}

/-- **`R_v P = 0` with `P ≠ 0` forces `v = 0`**: the block Fischer decomposition is unique. -/
theorem eq_zero_of_polyRadialCombination_eq_zero {N : ℕ} {m : Fin N → ℕ} (hm : ∀ j, 0 < m j)
    {k : Fin N → ℕ} {c : ℕ} {v : Nat.antidiagonalTuple N c → ℝ}
    {P : blockMonogenicSubmodule (polyBlock m) k} (hP : P ≠ 0)
    (h : polyRadialCombination m c (polyRadialExtend v) P = 0) : v = 0 := by
  rw [polyRadialCombination_extend_eq_polyDegreePartMap] at h
  have h0 := polyDegreePartMap_injective hm k c (h.trans (map_zero _).symm)
  funext x
  have hx := congrFun h0 x
  exact (smul_eq_zero.1 hx).resolve_right hP

variable (m) in
/-- The coefficient map of the Jacobi factor `S_{s,k₀,l}` from codegree `d`
(`polyRadialCompat_jacobiFactor`). -/
def polyJacobiVec (s k₀ l d : ℕ) (hs : k₀ + l ≤ s) :
    ((Fin (N + 1) → ℕ) → ℝ) →ₗ[ℝ] ((Fin (N + 1) → ℕ) → ℝ) :=
  (polyRadialCompat_jacobiFactor (m := m) hs d).choose

theorem polyJacobiVec_spec (s k₀ l d : ℕ) (hs : k₀ + l ≤ s) (u : (Fin (N + 1) → ℕ) → ℝ)
    (P : CliffordPolynomial (polyDim m)) :
    jacobiFactor (polySplitFirst m) (polySplitSecond m) s k₀ l (polyRadialCombination m d u P) =
      polyRadialCombination m (d + (s - (k₀ + l))) (polyJacobiVec m s k₀ l d hs u) P :=
  (polyRadialCompat_jacobiFactor (m := m) hs d).choose_spec u P

/-- `u ↦ (0, u)` is linear. -/
theorem polyRadialConsZero_add {c : ℕ} (u v : Nat.antidiagonalTuple N c → ℝ) :
    polyRadialConsZero (u + v) = polyRadialConsZero u + polyRadialConsZero v := by
  funext x
  simp only [polyRadialConsZero, Pi.add_apply, polyRadialExtend_add]
  split_ifs <;> simp

theorem polyRadialConsZero_smul {c : ℕ} (r : ℝ) (u : Nat.antidiagonalTuple N c → ℝ) :
    polyRadialConsZero (r • u) = r • polyRadialConsZero u := by
  funext x
  simp only [polyRadialConsZero, Pi.smul_apply, polyRadialExtend_smul, smul_eq_mul]
  split_ifs <;> simp

variable (m) in
/-- **The iterated factor** of codegree `c` of a coefficient vector `u` of codegree `t ≤ c` of
the tail: `w = S_{s,k₀,|k'|+t}` applied to `(0, u)`, `s = k₀ + |k'| + c`, on coefficients. -/
def polyIteratedVec (k : Fin (N + 1) → ℕ) {c : ℕ} (t : Fin (c + 1)) :
    (Nat.antidiagonalTuple N t → ℝ) →ₗ[ℝ] (Nat.antidiagonalTuple (N + 1) c → ℝ) where
  toFun u x := polyJacobiVec m (k 0 + ∑ j : Fin N, k j.succ + c) (k 0)
    (∑ j : Fin N, k j.succ + t) t (by have := t.is_le; omega)
    (polyRadialExtend (polyRadialConsZero u)) x.1
  map_add' u v := by
    funext x
    simp only [polyRadialConsZero_add, polyRadialExtend_add, map_add, Pi.add_apply]
  map_smul' r u := by
    funext x
    simp only [polyRadialConsZero_smul, polyRadialExtend_smul, map_smul, Pi.smul_apply,
      RingHom.id_apply]

/-- **The defining property of the iterated factor**:
`R_w P = S_{s,k₀,|k'|+t}(R_{(0,u)} P)`, `s = k₀ + |k'| + c`. -/
theorem polyRadialCombination_polyIteratedVec (k : Fin (N + 1) → ℕ) {c : ℕ} (t : Fin (c + 1))
    (u : Nat.antidiagonalTuple N t → ℝ) (P : CliffordPolynomial (polyDim m)) :
    polyRadialCombination m c (polyRadialExtend (polyIteratedVec m k t u)) P =
      jacobiFactor (polySplitFirst m) (polySplitSecond m) (k 0 + ∑ j : Fin N, k j.succ + c)
        (k 0) (∑ j : Fin N, k j.succ + t)
        (polyRadialCombination m t (polyRadialExtend (polyRadialConsZero u)) P) := by
  have hs : k 0 + (∑ j : Fin N, k j.succ + t) ≤ k 0 + ∑ j : Fin N, k j.succ + c := by
    have := t.is_le; omega
  rw [polyJacobiVec_spec _ _ _ _ hs]
  have he : (t : ℕ) + (k 0 + ∑ j : Fin N, k j.succ + c - (k 0 + (∑ j : Fin N, k j.succ + t))) =
      c := by have := t.is_le; omega
  have key : ∀ (d : ℕ) (hd : d = c) (w : (Fin (N + 1) → ℕ) → ℝ),
      polyRadialCombination m d w P =
        polyRadialCombination m c (polyRadialExtend fun x : Nat.antidiagonalTuple (N + 1) c =>
          w x.1) P := by
    rintro d rfl w
    rw [polyRadialCombination_extend_restrict]
  rw [key _ he]
  rfl

/-- **The iterated factor is a radial factor** of codegree `c`, for a radial factor `u` of the
tail and `M⁺_{(k)} ≠ 0`. -/
theorem polyIteratedVec_mem (hm : ∀ j, 0 < m j) (k : Fin (N + 1) → ℕ) {c : ℕ} (t : Fin (c + 1))
    {u : Nat.antidiagonalTuple N t → ℝ}
    (hu : u ∈ polyRadialFactors (fun i => m i.succ) (fun i => k i.succ) t)
    {P₀ : CliffordPolynomial (polyDim m)} (hP₀ : P₀ ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hP₀0 : P₀ ≠ 0) : polyIteratedVec m k t u ∈ polyRadialFactors m k c := by
  have hv := (polyRadialConsZero_mem_iff k u).2 hu
  have hv0 : ∀ x : Nat.antidiagonalTuple (N + 1) t, x.1 0 ≠ 0 → polyRadialConsZero u x = 0 :=
    fun x hx => by simp [polyRadialConsZero, hx]
  have hW := jacobiFactor_polyRadialCombination_mem hm hv hv0 ⟨P₀, hP₀⟩ (c - t)
  have hs : k 0 + (∑ j : Fin N, k j.succ + t) + (c - t) = k 0 + ∑ j : Fin N, k j.succ + c := by
    have := t.is_le; omega
  rw [hs] at hW
  have hmono := ((mem_homogeneousMonogenicSubmodule _).1 hW.1).2
  rw [← polyRadialCombination_polyIteratedVec] at hmono
  have hr := restrict_mem_polyRadialFactors hm hP₀ hP₀0 hmono
  have hfun : (fun x : Nat.antidiagonalTuple (N + 1) c =>
      polyRadialExtend (polyIteratedVec m k t u) x.1) = polyIteratedVec m k t u := by
    funext x
    simp [polyRadialExtend, x.2]
  rw [hfun] at hr
  exact hr

variable (m) in
/-- **The iterated map** `(u_t)_{t ≤ c} ↦ ∑_t w(u_t)` on the radial factors of the tail. -/
def polyIteratedMap (k : Fin (N + 1) → ℕ) (c : ℕ) :
    ((t : Fin (c + 1)) → polyRadialFactors (fun i => m i.succ) (fun i => k i.succ) t) →ₗ[ℝ]
      (Nat.antidiagonalTuple (N + 1) c → ℝ) where
  toFun u := ∑ t, polyIteratedVec m k t (u t).1
  map_add' u v := by
    simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, Submodule.coe_smul, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- `R_{∑ wᵢ} P = ∑ R_{wᵢ} P`. -/
theorem polyRadialCombination_extend_finsetSum {N : ℕ} {m : Fin N → ℕ} {c : ℕ} {ι : Type*}
    (T : Finset ι) (w : ι → Nat.antidiagonalTuple N c → ℝ) (P : CliffordPolynomial (polyDim m)) :
    polyRadialCombination m c (polyRadialExtend (∑ i ∈ T, w i)) P =
      ∑ i ∈ T, polyRadialCombination m c (polyRadialExtend (w i)) P := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : polyRadialExtend (0 : Nat.antidiagonalTuple N c → ℝ) = 0 := by
      funext x; simp [polyRadialExtend]
    rw [this]
    simp [polyRadialCombination]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, polyRadialExtend_add,
      polyRadialCombination_add, ih]

/-- **The iterated factors over `t ≤ c` are independent** ([DSS92, II.4, Theorem 4.5,
pp. 262–263], iterated): `∑_t w(u_t) = 0` for radial factors `u_t` of the tail forces every
`u_t = 0`, for `m_j ≥ 1`, `N ≥ 1` and `M⁺_{(k)} ≠ 0`. -/
theorem injective_polyIteratedMap (hm : ∀ j, 0 < m j) (hN : 0 < N) (k : Fin (N + 1) → ℕ)
    (c : ℕ) {P₀ : CliffordPolynomial (polyDim m)}
    (hP₀ : P₀ ∈ blockMonogenicSubmodule (polyBlock m) k) (hP₀0 : P₀ ≠ 0) :
    Function.Injective (polyIteratedMap m k c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hsum : ∑ t : Fin (c + 1), jacobiFactor (polySplitFirst m) (polySplitSecond m)
      (k 0 + ∑ j : Fin N, k j.succ + c) (k 0) (∑ j : Fin N, k j.succ + t)
      (polyRadialCombination m t (polyRadialExtend (polyRadialConsZero (u t).1)) P₀) = 0 := by
    have h := congrArg (fun w => polyRadialCombination m c (polyRadialExtend w) P₀) hu
    simp only [polyIteratedMap, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [polyRadialCombination_extend_finsetSum] at h
    simp only [polyRadialCombination_polyIteratedVec] at h
    rw [h]
    have : polyRadialExtend (0 : Nat.antidiagonalTuple (N + 1) c → ℝ) = 0 := by
      funext x; simp [polyRadialExtend]
    rw [this]
    simp [polyRadialCombination]
  have hb : 0 < polyDim fun j : Fin N => m j.succ := by
    rw [polyDim_eq_sum]
    exact Finset.sum_pos (fun j _ => hm j.succ) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hf : ∀ t ∈ (Finset.univ : Finset (Fin (c + 1))),
      polyRadialCombination m t (polyRadialExtend (polyRadialConsZero (u t).1)) P₀ ∈
        separatelyMonogenicSubmodule (polySplitFirst m) (polySplitSecond m) (k 0)
          (∑ j : Fin N, k j.succ + t) := fun t _ =>
    polyRadialCombination_mem_separatelyMonogenic ((polyRadialConsZero_mem_iff k _).2 (u t).2)
      (fun x hx => by simp [polyRadialConsZero, hx]) ⟨P₀, hP₀⟩
  have h0 := eq_zero_of_sum_jacobiFactor_eq_zero (a := m 0)
    (b := polyDim fun j : Fin N => m j.succ) (hm 0) hb Finset.univ
    (fun t : Fin (c + 1) => ∑ j : Fin N, k j.succ + t)
    (fun t _ t' _ h => Fin.ext (by simpa using h))
    (fun t _ => by have := t.is_le; omega) hf hsum
  funext t
  have ht := h0 t (Finset.mem_univ _)
  have hz := eq_zero_of_polyRadialCombination_eq_zero hm
    (P := ⟨P₀, hP₀⟩) (fun h => hP₀0 (congrArg Subtype.val h)) ht
  refine Subtype.ext (funext fun x => ?_)
  have := congrFun hz ⟨Fin.cons 0 x.1, (cons_zero_mem_antidiagonalTuple_iff _ _).2 x.2⟩
  simp only [polyRadialConsZero, Fin.cons_zero, ↓reduceIte, Fin.tail_cons,
    Pi.zero_apply] at this
  simpa [polyRadialExtend, x.2] using this

end Iterated

section Basis

variable {N : ℕ}

/-- `M⁺_{(k)} ≠ 0` as soon as it has a nonzero element: its dimension is positive. -/
theorem finrank_polySepMonogenicSubmodule_ne_zero (a k : Fin (N + 1) → ℕ)
    {P₀ : CliffordPolynomial (polyDim fun j => a j + 1)}
    (hP₀ : P₀ ∈ blockMonogenicSubmodule (polyBlock fun j => a j + 1) k) (hP₀0 : P₀ ≠ 0) :
    Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) ≠ 0 := by
  have := finiteDimensional_blockMonogenicSubmodule (m := fun j => a j + 1)
    (fun j => Nat.succ_pos _) (Nat.succ_pos N) k
  rw [← blockMonogenicSubmodule_polyBlock]
  exact ((Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
    (M := blockMonogenicSubmodule (polyBlock fun j => a j + 1) k)).2
    ⟨⟨P₀, hP₀⟩, fun h => hP₀0 (congrArg Subtype.val h)⟩).ne'

/-- **The iterated Jacobi factors are a basis of the radial factors** ([DSS92, II.4,
(4.1)–(4.2), p. 256; Lemmas 4.3–4.4, pp. 256–260; Theorem 4.5, p. 262], iterated): for blocks
`ℝ^{a_j+1}`, `N + 1 ≥ 2` of them, `M⁺_{(k)} ≠ 0` and `M⁺_{(k')} ≠ 0` for the tail degrees, the
iterated map `(u_t)_{t ≤ c} ↦ ∑_t S_{s,k₀,|k'|+t}(0, u_t)` is a linear isomorphism from
`⨁_{t ≤ c} R_t(tail)` onto the radial factors `R_c` of codegree `c`; both have dimension
`N multichoose c = ∑_{t ≤ c} (N − 1) multichoose t`. -/
def polyIteratedEquiv (hN : 0 < N) (a k : Fin (N + 1) → ℕ) (c : ℕ)
    {P₀ : CliffordPolynomial (polyDim fun j => a j + 1)}
    (hP₀ : P₀ ∈ blockMonogenicSubmodule (polyBlock fun j => a j + 1) k) (hP₀0 : P₀ ≠ 0)
    (hk' : Module.finrank ℝ (polySepMonogenicSubmodule (fun j : Fin N => a j.succ + 1)
      (fun i => k i.succ)) ≠ 0) :
    ((t : Fin (c + 1)) → polyRadialFactors (fun i : Fin N => a i.succ + 1)
      (fun i => k i.succ) t) ≃ₗ[ℝ] polyRadialFactors (fun j => a j + 1) k c :=
  LinearMap.linearEquivOfInjective
    ((polyIteratedMap (fun j => a j + 1) k c).codRestrict _ fun u => by
      change ∑ t, polyIteratedVec (fun j => a j + 1) k t (u t).1 ∈ _
      exact Submodule.sum_mem _ fun t _ =>
        polyIteratedVec_mem (fun j => Nat.succ_pos _) k t (u t).2 hP₀ hP₀0)
    (by
      intro u v h
      exact injective_polyIteratedMap (fun j => Nat.succ_pos _) hN k c hP₀ hP₀0
        (congrArg Subtype.val h))
    (by
      have hR : ∀ t : ℕ, Module.finrank ℝ (polyRadialFactors (fun i : Fin N => a i.succ + 1)
          (fun i => k i.succ) t) = (N - 1).multichoose t := fun t =>
        Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk')
          (finrank_polyRadialFactors_mul hN (fun i => a i.succ) (fun i => k i.succ) t)
      have hR' : Module.finrank ℝ (polyRadialFactors (fun j => a j + 1) k c) =
          N.multichoose c := by
        have h := finrank_polyRadialFactors_mul (Nat.succ_pos N) a k c
        rw [Nat.succ_sub_one] at h
        exact Nat.eq_of_mul_eq_mul_right
          (Nat.pos_of_ne_zero (finrank_polySepMonogenicSubmodule_ne_zero a k hP₀ hP₀0)) h
      rw [Module.finrank_pi_fintype, hR', Fin.sum_univ_eq_sum_range
        (fun t => Module.finrank ℝ (polyRadialFactors (fun i : Fin N => a i.succ + 1)
          (fun i => k i.succ) t)) (c + 1)]
      simp only [hR]
      rw [sum_range_multichoose_eq, Nat.sub_add_cancel hN])

/-- **The basis of `ker D` by iterated Jacobi factors**: bases `b_t` of the radial factors of the
tail of codegree `t ≤ c` give the basis `(t, ν) ↦ S_{s,k₀,|k'|+t}(0, b_{t,ν})` of the radial
factors of codegree `c`. -/
def polyIteratedBasis (hN : 0 < N) (a k : Fin (N + 1) → ℕ) (c : ℕ)
    {P₀ : CliffordPolynomial (polyDim fun j => a j + 1)}
    (hP₀ : P₀ ∈ blockMonogenicSubmodule (polyBlock fun j => a j + 1) k) (hP₀0 : P₀ ≠ 0)
    (hk' : Module.finrank ℝ (polySepMonogenicSubmodule (fun j : Fin N => a j.succ + 1)
      (fun i => k i.succ)) ≠ 0)
    {ι : Fin (c + 1) → Type*}
    (b : (t : Fin (c + 1)) → Module.Basis (ι t) ℝ
      (polyRadialFactors (fun i : Fin N => a i.succ + 1) (fun i => k i.succ) t)) :
    Module.Basis (Σ t, ι t) ℝ (polyRadialFactors (fun j => a j + 1) k c) :=
  (Pi.basis b).map (polyIteratedEquiv hN a k c hP₀ hP₀0 hk')

/-- The basis vector at `(t, ν)` is the iterated factor of `b_{t,ν}`. -/
theorem polyIteratedBasis_apply (hN : 0 < N) (a k : Fin (N + 1) → ℕ) (c : ℕ)
    {P₀ : CliffordPolynomial (polyDim fun j => a j + 1)}
    (hP₀ : P₀ ∈ blockMonogenicSubmodule (polyBlock fun j => a j + 1) k) (hP₀0 : P₀ ≠ 0)
    (hk' : Module.finrank ℝ (polySepMonogenicSubmodule (fun j : Fin N => a j.succ + 1)
      (fun i => k i.succ)) ≠ 0)
    {ι : Fin (c + 1) → Type*}
    (b : (t : Fin (c + 1)) → Module.Basis (ι t) ℝ
      (polyRadialFactors (fun i : Fin N => a i.succ + 1) (fun i => k i.succ) t))
    (p : Σ t, ι t) :
    (polyIteratedBasis hN a k c hP₀ hP₀0 hk' b p : Nat.antidiagonalTuple (N + 1) c → ℝ) =
      polyIteratedVec (fun j => a j + 1) k p.1 (b p.1 p.2) := by
  classical
  simp only [polyIteratedBasis, Module.Basis.map_apply, Pi.basis_apply]
  change polyIteratedMap (fun j => a j + 1) k c (Pi.single p.1 (b p.1 p.2)) = _
  simp only [polyIteratedMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro t _ ht
    rw [Pi.single_eq_of_ne ht]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

end Basis

end CliffordAnalysis

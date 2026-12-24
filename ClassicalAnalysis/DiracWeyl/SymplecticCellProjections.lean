/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.SymplecticCells
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Projections on the symplectic cells and the action of odd operators

[BDeSELS14, §§4.4–4.5], for a graded `𝔰𝔩(2)`-module with a positive form (`GradedSlTwo`,
`SymplecticCells.lean`), finite-dimensional:

* the projections of §4.4 by direct calculation: `Qᵏ Pᵏ = ∏_{i<k} α_s^i` on `S^{s+2k}_s` and
  `= 0` on the cells `S^{s'+2k'}_{s'}` with `k' < k` (`Q_pow_P_pow_of_mem_cell`,
  `Q_pow_P_pow_eq_zero`), whence (10), (11) and the formula for `Π^{2j}_2`;
* the Casimir operator `C = QP + ¼H(H + 2)`, `H = p − β`, equal to `c_s = ¼(p − s)(p + 2 − s)` on
  every cell `S^{s+2k}_s` (`casimir_apply_of_mem_cell`), the `c_s`, `s ≤ p`, pairwise distinct;
  the Lagrange products `∏_{t ≠ s} (C − c_t)/(c_s − c_t)` are the projections on the cells, (12)
  (`lagrange_apply_of_mem_cell`), and over all `t ≤ p` they give the projections `Π_s` on the
  rows `⊕ₖ S^{s+2k}_s` of the triangular scheme (`isoProj`), orthogonal idempotents summing to `1`;
* **Proposition 10**: an operator `F` commuting with `Q`, raising the degree by one and with
  `P²F = 0` on `ker P` (as `𝔣ⱼ†`) maps `S^{s+2k}_s` into `S^{s+2k+1}_{s−1} ⊕ S^{s+2k+1}_{s+1}`
  (`raising_decomp`), and its mirror image for `𝔣ⱼ` (`lowering_decomp`); **Proposition 11** and
  **Corollary 3**: the two components are `(1/γ) Q^{k+1}P^{k+1}F` and the rest
  (`raising_component`, `lowering_component`);
* the components `F₋ = ∑ₛ Π_s F Π_{s+1}`, `F₊ = ∑ₛ Π_{s+1} F Π_s` (`lowPart`, `highPart`) and
  **Lemmas 8–11**: for two such operators with `FG + GF = c`, `F₋G₋ + G₋F₋ = 0`,
  `F₊G₊ + G₊F₊ = 0` and `F₋G₊ + F₊G₋ + G₋F₊ + G₊F₋ = c` (`lowPart_anticomm`,
  `highPart_anticomm`, `lowPart_highPart_anticomm`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ClassicalAnalysis

namespace GradedSlTwo

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (T : GradedSlTwo V)

/-! ## Projections by direct calculation -/

/-- `Qᵏ Pᵏ = ∏_{i<k} α_s^i` on `S^{s+2k}_s`. -/
theorem Q_pow_P_pow_of_mem_cell {s k : ℕ} {x : V} (hx : x ∈ T.cell s k) :
    (T.Q ^ k) ((T.P ^ k) x) = (∏ i ∈ range k, T.alpha s i) • x := by
  obtain ⟨y, hy, rfl⟩ := hx
  have e := T.P_pow_Q_pow hy k 0
  simp only [zero_add, pow_zero, one_apply_eq_self] at e
  rw [e, map_smul]

/-- `Qᵏ Pᵏ = 0` on the cells `S^{s'+2k'}_{s'}` with `k' < k`. -/
theorem Q_pow_P_pow_eq_zero {s k k' : ℕ} (hk : k' < k) {x : V} (hx : x ∈ T.cell s k') :
    (T.Q ^ k) ((T.P ^ k) x) = 0 := by
  rw [T.pow_P_eq_zero_of_mem_cell hk hx, map_zero]

/-! ## The Casimir operator -/

/-- **The Casimir operator** `C = QP + ¼H(H + 2)`, `H = [P, Q] = p − β` [BDeSELS14, p. 25]. -/
def casimir : Module.End ℂ V :=
  T.Q * T.P + (1 / 4 : ℂ) • (((T.p : ℂ) • 1 - T.β) * (((T.p : ℂ) • 1 - T.β) + (2 : ℂ) • 1))

/-- **Its eigenvalue** `c_s = ¼(p − s)(p + 2 − s)`. -/
def casimirValue (s : ℕ) : ℂ := ((T.p : ℂ) - s) * ((T.p : ℂ) - s + 2) / 4

/-- **[BDeSELS14, p. 25]**: every cell `S^{s+2k}_s` lies in the eigenspace of `C` for `c_s`. -/
theorem casimir_apply_of_mem_cell {s k : ℕ} {x : V} (hx : x ∈ T.cell s k) :
    T.casimir x = T.casimirValue s • x := by
  have hβ : T.β x = ((s : ℂ) + 2 * k) • x := (T.mem_S).1 (T.cell_le_S s k hx)
  have hH : ((T.p : ℂ) • (1 : Module.End ℂ V) - T.β) x = ((T.p : ℂ) - s - 2 * k) • x := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hβ, ← sub_smul]
    ring_nf
  have hQP : T.Q (T.P x) = (if k = 0 then 0 else T.alpha s (k - 1)) • x := by
    rcases k with _ | k
    · rw [T.P_eq_zero_of_mem_cell_zero hx, map_zero, ite_eq_left rfl, zero_smul]
    · rw [T.Q_P_of_mem_cell hx, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  simp only [casimir, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, map_add, map_smul, hH, hQP]
  rcases k with _ | k
  · simp only [casimirValue]
    push_cast
    match_scalars
    ring
  · simp only [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, alpha, casimirValue]
    push_cast
    match_scalars
    ring

/-- The `c_s`, `s ≤ p`, are pairwise distinct. -/
theorem casimirValue_injOn {s t : ℕ} (hs : s ≤ T.p) (ht : t ≤ T.p)
    (h : T.casimirValue s = T.casimirValue t) : s = t := by
  unfold casimirValue at h
  have e : ((t : ℂ) - s) * ((2 * T.p + 2 : ℂ) - s - t) = 0 := by linear_combination 4 * h
  rcases mul_eq_zero.1 e with e | e
  · exact (Nat.cast_injective (R := ℂ) (sub_eq_zero.1 e)).symm
  · have : ((2 * T.p + 2 : ℕ) : ℂ) = ((s + t : ℕ) : ℂ) := by push_cast; linear_combination e
    have := Nat.cast_injective (R := ℂ) this
    omega

private theorem aeval_casimir_of_mem_cell (q : Polynomial ℂ) {s k : ℕ} {x : V}
    (hx : x ∈ T.cell s k) : Polynomial.aeval T.casimir q x = q.eval (T.casimirValue s) • x := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, smul_zero]
  · exact Module.End.aeval_apply_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2
        (T.casimir_apply_of_mem_cell hx), h0⟩)

/-- **The Lagrange product** `∏_{t ∈ Ts, t ≠ s} (C − c_t)/(c_s − c_t)` of (12). -/
def lagrange (Ts : Finset ℕ) (s : ℕ) : Module.End ℂ V :=
  Polynomial.aeval T.casimir (∏ t ∈ Ts.erase s,
    (Polynomial.C (T.casimirValue s - T.casimirValue t)⁻¹ *
      (Polynomial.X - Polynomial.C (T.casimirValue t))))

/-- The Lagrange product is `1` on the cells of row `s` and `0` on the other rows of `Ts`. -/
theorem lagrange_apply_of_mem_cell {Ts : Finset ℕ} (hTs : ∀ t ∈ Ts, t ≤ T.p) {s t k : ℕ}
    (hs : s ∈ Ts) (ht : t ∈ Ts) {x : V} (hx : x ∈ T.cell t k) :
    T.lagrange Ts s x = if t = s then x else 0 := by
  rw [lagrange, T.aeval_casimir_of_mem_cell _ hx, Polynomial.eval_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  split_ifs with hts
  · subst hts
    rw [prod_eq_one, one_smul]
    intro u hu
    refine inv_mul_cancel₀ (sub_ne_zero.2 fun e => (mem_erase.1 hu).1 ?_)
    exact (T.casimirValue_injOn (hTs _ hs) (hTs u (mem_erase.1 hu).2) e).symm
  · rw [prod_eq_zero (i := t) (mem_erase.2 ⟨hts, ht⟩) (by rw [sub_self, mul_zero]), zero_smul]

omit [AddCommGroup V] [Module ℂ V] in
/-- The rows of degree `r`: `{r − 2i : i ≤ r/2}`. -/
def degRows (r : ℕ) : Finset ℕ := (range (r / 2 + 1)).image fun i => r - 2 * i

omit [AddCommGroup V] [Module ℂ V] in
private theorem mem_degRows {r s k : ℕ} (h : s + 2 * k = r) : s ∈ degRows r :=
  mem_image.2 ⟨k, mem_range.2 (by omega), by omega⟩

/-- **[BDeSELS14, (12)]**: for `r ≤ p`, on `Sʳ = ⊕ S^r_{r−2i}` the product
`∏_{t ≠ s} (C − c_t)/(c_s − c_t)` over the rows `t = r − 2i` is the projection on `S^r_s`. -/
theorem lagrange_degRows {r s t k : ℕ} (hr : r ≤ T.p) (hs : s ∈ degRows r)
    (htk : t + 2 * k = r) {x : V} (hx : x ∈ T.cell t k) :
    T.lagrange (degRows r) s x = if t = s then x else 0 :=
  T.lagrange_apply_of_mem_cell (fun u hu => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hu; omega) hs (mem_degRows htk) hx

/-- **The projection `Π_s` on the row `⊕ₖ S^{s+2k}_s`**: the Lagrange product over all `t ≤ p`. -/
def isoProj (s : ℕ) : Module.End ℂ V := T.lagrange (range (T.p + 1)) s

theorem isoProj_apply_of_mem_cell {s t k : ℕ} (hs : s ≤ T.p) {x : V} (hx : x ∈ T.cell t k) :
    T.isoProj s x = if t = s then x else 0 := by
  rcases le_or_gt t T.p with ht | ht
  · exact T.lagrange_apply_of_mem_cell (fun u hu => by rw [mem_range] at hu; omega)
      (mem_range.2 (by omega)) (mem_range.2 (by omega)) hx
  · rw [T.cell_eq_bot (by omega), Submodule.mem_bot] at hx
    rw [hx, map_zero]; split_ifs <;> rfl

/-- Two operators agreeing on every cell agree. -/
theorem ext_cell [FiniteDimensional ℂ V] {A B : Module.End ℂ V}
    (h : ∀ s k, ∀ x ∈ T.cell s k, A x = B x) : A = B := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ sk : ℕ × ℕ, T.cell sk.1 sk.2 := by rw [T.iSup_cell]; trivial
  exact Submodule.iSup_induction _ (motive := fun x => A x = B x) hx
    (fun sk x hx => h _ _ x hx) (by rw [map_zero, map_zero])
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])

/-- **The `Π_s` sum to the identity**. -/
theorem sum_isoProj [FiniteDimensional ℂ V] : ∑ s ∈ range (T.p + 1), T.isoProj s = 1 := by
  refine T.ext_cell fun t k x hx => ?_
  rw [LinearMap.sum_apply, one_apply_eq_self]
  rw [sum_congr rfl fun s hs => T.isoProj_apply_of_mem_cell (by rw [mem_range] at hs; omega) hx,
    sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range, not_lt] at h
    rw [T.cell_eq_bot (by omega), Submodule.mem_bot] at hx
    exact hx.symm

/-- **The `Π_s` are orthogonal idempotents**. -/
theorem isoProj_mul_isoProj [FiniteDimensional ℂ V] {s u : ℕ} (hs : s ≤ T.p) (hu : u ≤ T.p) :
    T.isoProj s * T.isoProj u = if s = u then T.isoProj s else 0 := by
  refine T.ext_cell fun t k x hx => ?_
  rw [mul_apply_eq_comp, T.isoProj_apply_of_mem_cell hu hx]
  split_ifs with h1 h2 h2
  · rw [T.isoProj_apply_of_mem_cell hs hx, ite_eq_left (h1.trans h2.symm)]
  · rw [T.isoProj_apply_of_mem_cell hs hx, ite_eq_right (fun e => h2 (e.symm.trans h1)),
      LinearMap.zero_apply]
  · rw [map_zero, T.isoProj_apply_of_mem_cell hs hx, ite_eq_right (fun e => h1 (e.trans h2))]
  · rw [map_zero, LinearMap.zero_apply]

/-! ## Proposition 10: the action of odd operators on the cells -/

private theorem pow_Q_mem_cell {s i : ℕ} {x : V} (hx : x ∈ T.cell s i) (k : ℕ) :
    (T.Q ^ k) x ∈ T.cell s (i + k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ← add_assoc]
    exact T.Q_mem_cell ih

/-- **[BDeSELS14, Proposition 10 (i)]**: an operator `F` commuting with `Q`, raising the degree by
one (`βF − Fβ = F`) and with `P²F = 0` on `ker P` maps `S^{s+2k}_s` into
`S^{s+2k+1}_{s−1} ⊕ S^{s+2k+1}_{s+1}`, the first summand absent for `s = 0`. -/
theorem raising_decomp [FiniteDimensional ℂ V] {F : Module.End ℂ V}
    (hFQ : F * T.Q = T.Q * F) (hFβ : T.β * F - F * T.β = F)
    (hFP : ∀ x, T.P x = 0 → T.P (T.P (F x)) = 0) {s k : ℕ} {x : V} (hx : x ∈ T.cell s k) :
    ∃ u v, u ∈ T.cell (s - 1) (k + 1) ∧ (s = 0 → u = 0) ∧ v ∈ T.cell (s + 1) k ∧
      F x = u + v := by
  obtain ⟨μ, hμ, rfl⟩ := hx
  obtain ⟨hPμ, hSμ⟩ := Submodule.mem_inf.1 hμ
  have hcomm : F * T.Q ^ k = T.Q ^ k * F := (Commute.pow_right hFQ k).eq
  -- `Fμ ∈ S^{s+1}`
  have hFS : F μ ∈ T.S ((s + 1 : ℕ) : ℂ) := by
    rw [mem_S]
    have h := LinearMap.congr_fun hFβ μ
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h, (T.mem_S).1 hSμ, map_smul]
    push_cast
    module
  rw [T.S_eq_degCells] at hFS
  set Low := ⨆ (sk : ℕ × ℕ) (_ : sk.1 + 2 * sk.2 = s + 1 ∧ sk.2 ≤ 1), T.cell sk.1 sk.2
  set High := ⨆ (sk : ℕ × ℕ) (_ : sk.1 + 2 * sk.2 = s + 1 ∧ 2 ≤ sk.2), T.cell sk.1 sk.2
  have hsplit : T.degCells (s + 1) ≤ Low ⊔ High := iSup₂_le fun sk hsk => by
    rcases le_or_gt sk.2 1 with h | h
    · exact le_sup_of_le_left (le_iSup₂_of_le sk ⟨hsk, h⟩ le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le sk ⟨hsk, h⟩ le_rfl)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hsplit hFS)
  have hLowP : Low ≤ LinearMap.ker (T.P ^ 2) := iSup₂_le fun sk hsk y hy =>
    T.pow_P_eq_zero_of_mem_cell (by omega) hy
  have hHighQ : High ≤ LinearMap.range (T.Q ^ 2) := iSup₂_le fun sk hsk => by
    obtain ⟨i, hi⟩ : ∃ i, sk.2 = i + 2 := ⟨sk.2 - 2, by omega⟩
    rw [hi, add_comm, cell, pow_add, Module.End.mul_eq_comp, Submodule.map_comp]
    exact LinearMap.map_le_range (f := T.Q ^ 2)
  have hb0 : b = 0 := by
    obtain ⟨z, rfl⟩ := hHighQ hb
    apply T.form_self_eq_zero
    rw [T.form_pow_Q]
    have h1 : (T.P ^ 2) a = 0 := hLowP ha
    have h2 : (T.P ^ 2) (F μ) = 0 := by rw [sq, mul_apply_eq_comp]; exact hFP μ hPμ
    rw [← hab, map_add, h1, zero_add] at h2
    rw [h2, map_zero]
  rw [hb0, add_zero] at hab
  -- `a ∈ S^{s+1}_{s+1} ⊕ S^{s+1}_{s−1}`
  have hLow : Low ≤ T.cell (s + 1) 0 ⊔ ⨆ (_ : 1 ≤ s), T.cell (s - 1) 1 := iSup₂_le fun sk hsk => by
    rcases Nat.lt_or_ge sk.2 1 with h | h
    · have e : sk = (s + 1, 0) := Prod.ext (by omega) (by omega)
      rw [e]; exact le_sup_left
    · have e : sk = (s - 1, 1) := Prod.ext (by omega) (by omega)
      rw [e]; exact le_sup_of_le_right (le_iSup_of_le (by omega : 1 ≤ s) le_rfl)
  obtain ⟨v', hv', u', hu', huv⟩ := Submodule.mem_sup.1 (hLow ha)
  refine ⟨(T.Q ^ k) u', (T.Q ^ k) v', ?_, fun hs => ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge s 1 with hs | hs
    · rw [iSup_neg (by omega), Submodule.mem_bot] at hu'
      rw [hu', map_zero]; exact Submodule.zero_mem _
    · rw [iSup_pos hs] at hu'
      have := T.pow_Q_mem_cell hu' k
      rwa [add_comm 1 k] at this
  · rw [hs, iSup_neg (by omega), Submodule.mem_bot] at hu'
    rw [hu', map_zero]
  · simpa using T.pow_Q_mem_cell hv' k
  · rw [← mul_apply_eq_comp F, hcomm, mul_apply_eq_comp, ← hab, ← huv, map_add, add_comm]

/-- `S^{s+2k}_s = P^{p−s−k}(ker Q ∩ S^{2p−s})`, the mirrored cell. -/
theorem cell_eq_swap_cell {s k : ℕ} (h : s + k ≤ T.p) :
    T.cell s k = T.swap.cell s (T.p - s - k) := by
  rw [T.swap_cell (by omega) (by omega)]
  congr 1
  omega

/-- **[BDeSELS14, Proposition 10 (ii)]**: an operator `F` commuting with `P`, lowering the degree
by one and with `Q²F = 0` on `ker Q` (as `𝔣ⱼ`) maps `S^{s+2k}_s` into
`S^{s+2k−1}_{s−1} ⊕ S^{s+2k−1}_{s+1}`, the first summand absent for `s = 0`, the second for
`k = 0`. -/
theorem lowering_decomp [FiniteDimensional ℂ V] {F : Module.End ℂ V}
    (hFP : F * T.P = T.P * F) (hFβ : T.β * F - F * T.β = -F)
    (hFQ : ∀ x, T.Q x = 0 → T.Q (T.Q (F x)) = 0) {s k : ℕ} {x : V} (hx : x ∈ T.cell s k) :
    ∃ u v, u ∈ T.cell (s - 1) k ∧ (s = 0 → u = 0) ∧ v ∈ T.cell (s + 1) (k - 1) ∧
      (k = 0 → v = 0) ∧ F x = u + v := by
  rcases le_or_gt (s + k) T.p with hsk | hsk
  swap
  · rw [T.cell_eq_bot hsk, Submodule.mem_bot] at hx
    exact ⟨0, 0, Submodule.zero_mem _, fun _ => rfl, Submodule.zero_mem _, fun _ => rfl,
      by rw [hx, map_zero, add_zero]⟩
  rw [T.cell_eq_swap_cell hsk] at hx
  have hβ' : T.swap.β * F - F * T.swap.β = F := by
    change ((((2 * T.p : ℕ) : ℂ) • 1 - T.β) * F - F * (((2 * T.p : ℕ) : ℂ) • 1 - T.β)) = F
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      show ((2 * T.p : ℕ) : ℂ) • F - T.β * F - (((2 * T.p : ℕ) : ℂ) • F - F * T.β) =
        -(T.β * F - F * T.β) by abel, hFβ, neg_neg]
  obtain ⟨u, v, hu, hu0, hv, huv⟩ := T.swap.raising_decomp hFP hβ' hFQ hx
  refine ⟨u, v, ?_, hu0, ?_, fun hk => ?_, huv⟩
  · rcases Nat.lt_or_ge s 1 with hs | hs
    · rw [hu0 (by omega)]; exact Submodule.zero_mem _
    · rw [T.swap_cell (by omega) (by omega)] at hu
      convert hu using 2; omega
  · rcases Nat.lt_or_ge k 1 with hk | hk
    · rw [T.swap.cell_eq_bot (by simp only [swap_p]; omega), Submodule.mem_bot] at hv
      rw [hv]; exact Submodule.zero_mem _
    · rw [T.swap_cell (by omega) (by omega)] at hv
      convert hv using 2; omega
  · rw [hk, Nat.sub_zero] at hv
    rw [T.swap.cell_eq_bot (by simp only [swap_p]; omega), Submodule.mem_bot] at hv
    exact hv

/-- **[BDeSELS14, Proposition 11 (i) and Corollary 3]**: for `F` as in Proposition 10 (i) and
`x ∈ S^{s+2k}_s`, `s ≥ 1`, the component of `Fx` in `S^{s+2k+1}_{s−1}` is
`(1/γ) Q^{k+1}P^{k+1}Fx`, `γ = ∏_{i ≤ k} α_{s−1}^i`, and the rest lies in `S^{s+2k+1}_{s+1}`. -/
theorem raising_component [FiniteDimensional ℂ V] {F : Module.End ℂ V}
    (hFQ : F * T.Q = T.Q * F) (hFβ : T.β * F - F * T.β = F)
    (hFP : ∀ x, T.P x = 0 → T.P (T.P (F x)) = 0) {s k : ℕ} (hs : 1 ≤ s) (hsk : s + k ≤ T.p)
    {x : V} (hx : x ∈ T.cell s k) :
    (∏ i ∈ range (k + 1), T.alpha (s - 1) i)⁻¹ • (T.Q ^ (k + 1)) ((T.P ^ (k + 1)) (F x)) ∈
        T.cell (s - 1) (k + 1) ∧
      F x - (∏ i ∈ range (k + 1), T.alpha (s - 1) i)⁻¹ •
        (T.Q ^ (k + 1)) ((T.P ^ (k + 1)) (F x)) ∈ T.cell (s + 1) k := by
  obtain ⟨u, v, hu, -, hv, huv⟩ := T.raising_decomp hFQ hFβ hFP hx
  have hγ : ∏ i ∈ range (k + 1), T.alpha (s - 1) i ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => T.alpha_ne_zero (by rw [mem_range] at hi; omega)
  have e : (∏ i ∈ range (k + 1), T.alpha (s - 1) i)⁻¹ • (T.Q ^ (k + 1)) ((T.P ^ (k + 1)) (F x)) =
      u := by
    rw [huv, map_add, map_add, T.Q_pow_P_pow_of_mem_cell hu,
      T.Q_pow_P_pow_eq_zero (Nat.lt_succ_self k) hv, add_zero, smul_smul,
      inv_mul_cancel₀ hγ, one_smul]
  rw [e, huv, add_sub_cancel_left]
  exact ⟨hu, hv⟩

/-- **[BDeSELS14, Proposition 11 (iii) and Corollary 3]**: for `F` as in Proposition 10 (ii) and
`x ∈ S^{s+2k}_s`, `s ≥ 1`, the component of `Fx` in `S^{s+2k−1}_{s−1}` is
`(1/γ) QᵏPᵏFx`, `γ = ∏_{i<k} α_{s−1}^i`, and the rest lies in `S^{s+2k−1}_{s+1}`. -/
theorem lowering_component [FiniteDimensional ℂ V] {F : Module.End ℂ V}
    (hFP : F * T.P = T.P * F) (hFβ : T.β * F - F * T.β = -F)
    (hFQ : ∀ x, T.Q x = 0 → T.Q (T.Q (F x)) = 0) {s k : ℕ} (hs : 1 ≤ s) (hsk : s + k ≤ T.p)
    {x : V} (hx : x ∈ T.cell s k) :
    (∏ i ∈ range k, T.alpha (s - 1) i)⁻¹ • (T.Q ^ k) ((T.P ^ k) (F x)) ∈ T.cell (s - 1) k ∧
      F x - (∏ i ∈ range k, T.alpha (s - 1) i)⁻¹ • (T.Q ^ k) ((T.P ^ k) (F x)) ∈
        T.cell (s + 1) (k - 1) := by
  obtain ⟨u, v, hu, -, hv, hv0, huv⟩ := T.lowering_decomp hFP hFβ hFQ hx
  have hγ : ∏ i ∈ range k, T.alpha (s - 1) i ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => T.alpha_ne_zero (by rw [mem_range] at hi; omega)
  have hPv : (T.Q ^ k) ((T.P ^ k) v) = 0 := by
    rcases Nat.lt_or_ge k 1 with hk | hk
    · rw [hv0 (by omega), map_zero, map_zero]
    · exact T.Q_pow_P_pow_eq_zero (by omega) hv
  have e : (∏ i ∈ range k, T.alpha (s - 1) i)⁻¹ • (T.Q ^ k) ((T.P ^ k) (F x)) = u := by
    rw [huv, map_add, map_add, T.Q_pow_P_pow_of_mem_cell hu, hPv, add_zero, smul_smul,
      inv_mul_cancel₀ hγ, one_smul]
  rw [e, huv, add_sub_cancel_left]
  exact ⟨hu, hv⟩

/-! ## The components `F₋`, `F₊` and Lemmas 8–11 -/

/-- An operator shifting the rows by one: `Fx ∈ S_{s−1} ⊕ S_{s+1}` for `x` in a cell of row `s`
(Proposition 10). -/
def ShiftsRows (F : Module.End ℂ V) : Prop :=
  ∀ s k, ∀ x ∈ T.cell s k, ∃ u v, (∃ k', u ∈ T.cell (s - 1) k') ∧ (s = 0 → u = 0) ∧
    (∃ k', v ∈ T.cell (s + 1) k') ∧ F x = u + v

theorem shiftsRows_of_raising [FiniteDimensional ℂ V] {F : Module.End ℂ V}
    (hFQ : F * T.Q = T.Q * F) (hFβ : T.β * F - F * T.β = F)
    (hFP : ∀ x, T.P x = 0 → T.P (T.P (F x)) = 0) : T.ShiftsRows F := fun _ k _ hx => by
  obtain ⟨u, v, hu, hu0, hv, huv⟩ := T.raising_decomp hFQ hFβ hFP hx
  exact ⟨u, v, ⟨k + 1, hu⟩, hu0, ⟨k, hv⟩, huv⟩

theorem shiftsRows_of_lowering [FiniteDimensional ℂ V] {F : Module.End ℂ V}
    (hFP : F * T.P = T.P * F) (hFβ : T.β * F - F * T.β = -F)
    (hFQ : ∀ x, T.Q x = 0 → T.Q (T.Q (F x)) = 0) : T.ShiftsRows F := fun _ k _ hx => by
  obtain ⟨u, v, hu, hu0, hv, -, huv⟩ := T.lowering_decomp hFP hFβ hFQ hx
  exact ⟨u, v, ⟨k, hu⟩, hu0, ⟨k - 1, hv⟩, huv⟩

/-- **The component `F₋ = ∑ₛ Π_s F Π_{s+1}`** of an operator shifting the rows. -/
def lowPart (F : Module.End ℂ V) : Module.End ℂ V :=
  ∑ s ∈ range T.p, T.isoProj s * F * T.isoProj (s + 1)

/-- **The component `F₊ = ∑ₛ Π_{s+1} F Π_s`**. -/
def highPart (F : Module.End ℂ V) : Module.End ℂ V :=
  ∑ s ∈ range T.p, T.isoProj (s + 1) * F * T.isoProj s

private theorem isoProj_eq_zero_of_mem {s t k : ℕ} (hs : s ≤ T.p) (h : t ≠ s) {x : V}
    (hx : x ∈ T.cell t k) : T.isoProj s x = 0 := by
  rw [T.isoProj_apply_of_mem_cell hs hx, ite_eq_right h]

private theorem isoProj_eq_self_of_mem {s k : ℕ} (hs : s ≤ T.p) {x : V}
    (hx : x ∈ T.cell s k) : T.isoProj s x = x := by
  rw [T.isoProj_apply_of_mem_cell hs hx, ite_eq_left rfl]

private theorem cell_eq_zero_of_lt {s k : ℕ} (h : T.p < s) {x : V} (hx : x ∈ T.cell s k) :
    x = 0 := by
  rw [T.cell_eq_bot (by omega), Submodule.mem_bot] at hx; exact hx

/-- On a cell of row `s`, `F = F₋ + F₊` with `F₋x` in row `s − 1` (zero for `s = 0`) and `F₊x`
in row `s + 1`. -/
theorem parts_of_mem_cell {F : Module.End ℂ V} (hF : T.ShiftsRows F) {s k : ℕ} {x : V}
    (hx : x ∈ T.cell s k) :
    F x = T.lowPart F x + T.highPart F x ∧ (∃ k', T.lowPart F x ∈ T.cell (s - 1) k') ∧
      (s = 0 → T.lowPart F x = 0) ∧ ∃ k', T.highPart F x ∈ T.cell (s + 1) k' := by
  rcases le_or_gt s T.p with hsp | hsp
  swap
  · rw [T.cell_eq_zero_of_lt hsp hx]
    exact ⟨by simp, ⟨0, by simp⟩, fun _ => by simp, ⟨0, by simp⟩⟩
  obtain ⟨u, v, ⟨ku, hu⟩, hu0, ⟨kv, hv⟩, huv⟩ := hF s k x hx
  have hlow : T.lowPart F x = u := by
    rw [lowPart, LinearMap.sum_apply]
    rcases Nat.lt_or_ge s 1 with hs0 | hs0
    · rw [hu0 (by omega)]
      refine sum_eq_zero fun t ht => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp,
        T.isoProj_eq_zero_of_mem (by rw [mem_range] at ht; omega) (by omega) hx, map_zero, map_zero]
    · rw [sum_eq_single (s - 1)]
      · rw [mul_apply_eq_comp, mul_apply_eq_comp, Nat.sub_add_cancel hs0,
          T.isoProj_eq_self_of_mem hsp hx, huv, map_add, T.isoProj_eq_self_of_mem (by omega) hu,
          T.isoProj_eq_zero_of_mem (by omega) (by omega) hv, add_zero]
      · intro t ht hts
        rw [mul_apply_eq_comp, mul_apply_eq_comp,
          T.isoProj_eq_zero_of_mem (by rw [mem_range] at ht; omega) (by omega) hx, map_zero,
          map_zero]
      · intro h; rw [mem_range] at h; omega
  have hhigh : T.highPart F x = v := by
    rw [highPart, LinearMap.sum_apply]
    rcases Nat.lt_or_ge s T.p with hsp | hsp
    · rw [sum_eq_single s]
      · rw [mul_apply_eq_comp, mul_apply_eq_comp, T.isoProj_eq_self_of_mem (by omega) hx, huv,
          map_add, T.isoProj_eq_self_of_mem (by omega) hv]
        rcases Nat.lt_or_ge s 1 with hs0 | hs0
        · rw [hu0 (by omega), map_zero, zero_add]
        · rw [T.isoProj_eq_zero_of_mem (by omega) (by omega) hu, zero_add]
      · intro t ht hts
        rw [mul_apply_eq_comp, mul_apply_eq_comp,
          T.isoProj_eq_zero_of_mem (by rw [mem_range] at ht; omega) (Ne.symm hts) hx, map_zero,
          map_zero]
      · intro h; rw [mem_range] at h; omega
    · rw [T.cell_eq_zero_of_lt (by omega) hv]
      refine sum_eq_zero fun t ht => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp,
        T.isoProj_eq_zero_of_mem (by rw [mem_range] at ht; omega) (by rw [mem_range] at ht; omega)
          hx, map_zero, map_zero]
  rw [hlow, hhigh]
  exact ⟨huv, ⟨ku, hu⟩, hu0, ⟨kv, hv⟩⟩

/-- **[BDeSELS14, Lemmas 8–11 (i)]**: for operators `F`, `G` shifting the rows with
`FG + GF = c`, `F₋G₋ + G₋F₋ = 0`. -/
theorem lowPart_anticomm [FiniteDimensional ℂ V] {F G : Module.End ℂ V} (hF : T.ShiftsRows F)
    (hG : T.ShiftsRows G) {c : ℂ} (h : F * G + G * F = c • 1) :
    T.lowPart F * T.lowPart G + T.lowPart G * T.lowPart F = 0 := by
  refine T.ext_cell fun s k x hx => ?_
  rw [LinearMap.zero_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  obtain ⟨hGx, ⟨kG, hGl⟩, hGl0, ⟨kG', hGh⟩⟩ := T.parts_of_mem_cell hG hx
  obtain ⟨hFx, ⟨kF, hFl⟩, hFl0, ⟨kF', hFh⟩⟩ := T.parts_of_mem_cell hF hx
  rcases Nat.lt_or_ge s 2 with hs | hs
  · have a1 := (T.parts_of_mem_cell hF hGl).2.2.1
    have a2 := (T.parts_of_mem_cell hG hFl).2.2.1
    rcases Nat.lt_or_ge s 1 with hs1 | hs1
    · rw [hGl0 (by omega), hFl0 (by omega), map_zero, map_zero, add_zero]
    · rw [a1 (by omega), a2 (by omega), add_zero]
  rcases le_or_gt s T.p with hsp | hsp
  swap
  · rw [T.cell_eq_zero_of_lt hsp hx]; simp
  have e := LinearMap.congr_fun h x
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self] at e
  obtain ⟨eF1, ⟨kF1, hF1l⟩, -, ⟨kF1', hF1h⟩⟩ := T.parts_of_mem_cell hF hGl
  obtain ⟨eF2, ⟨kF2, hF2l⟩, -, ⟨kF2', hF2h⟩⟩ := T.parts_of_mem_cell hF hGh
  obtain ⟨eG1, ⟨kG1, hG1l⟩, -, ⟨kG1', hG1h⟩⟩ := T.parts_of_mem_cell hG hFl
  obtain ⟨eG2, ⟨kG2, hG2l⟩, -, ⟨kG2', hG2h⟩⟩ := T.parts_of_mem_cell hG hFh
  have e2 := congrArg (T.isoProj (s - 2)) e
  rw [hGx, hFx] at e2
  simp only [map_add] at e2
  rw [eF1, eF2, eG1, eG2] at e2
  simp only [map_add, map_smul] at e2
  rw [T.isoProj_apply_of_mem_cell (by omega) hF1l, T.isoProj_apply_of_mem_cell (by omega) hF1h,
    T.isoProj_apply_of_mem_cell (by omega) hF2l, T.isoProj_apply_of_mem_cell (by omega) hF2h,
    T.isoProj_apply_of_mem_cell (by omega) hG1l, T.isoProj_apply_of_mem_cell (by omega) hG1h,
    T.isoProj_apply_of_mem_cell (by omega) hG2l, T.isoProj_apply_of_mem_cell (by omega) hG2h,
    T.isoProj_apply_of_mem_cell (by omega) hx] at e2
  simp only [show s - 1 - 1 = s - 2 by omega, show ¬ (s - 1 + 1 = s - 2) by omega,
    show ¬ (s + 1 - 1 = s - 2) by omega, show ¬ (s + 1 + 1 = s - 2) by omega,
    show ¬ (s = s - 2) by omega, ite_true, ite_false, add_zero, smul_zero] at e2
  exact e2

/-- **[BDeSELS14, Lemmas 8–11 (ii)]**: `F₊G₊ + G₊F₊ = 0`. -/
theorem highPart_anticomm [FiniteDimensional ℂ V] {F G : Module.End ℂ V} (hF : T.ShiftsRows F)
    (hG : T.ShiftsRows G) {c : ℂ} (h : F * G + G * F = c • 1) :
    T.highPart F * T.highPart G + T.highPart G * T.highPart F = 0 := by
  refine T.ext_cell fun s k x hx => ?_
  rw [LinearMap.zero_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  obtain ⟨hGx, -, -, ⟨kG', hGh⟩⟩ := T.parts_of_mem_cell hG hx
  obtain ⟨hFx, -, -, ⟨kF', hFh⟩⟩ := T.parts_of_mem_cell hF hx
  obtain ⟨hGx', ⟨kG, hGl⟩, -, -⟩ := T.parts_of_mem_cell hG hx
  obtain ⟨hFx', ⟨kF, hFl⟩, -, -⟩ := T.parts_of_mem_cell hF hx
  obtain ⟨-, -, -, ⟨kF2', hF2h⟩⟩ := T.parts_of_mem_cell hF hGh
  obtain ⟨-, -, -, ⟨kG2', hG2h⟩⟩ := T.parts_of_mem_cell hG hFh
  rcases le_or_gt (s + 2) T.p with hsp | hsp
  swap
  · rw [T.cell_eq_zero_of_lt (by omega) hF2h, T.cell_eq_zero_of_lt (by omega) hG2h, add_zero]
  have e := LinearMap.congr_fun h x
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self] at e
  obtain ⟨eF1, ⟨kF1, hF1l⟩, -, ⟨kF1', hF1h⟩⟩ := T.parts_of_mem_cell hF hGl
  obtain ⟨eF2, ⟨kF3, hF2l⟩, -, -⟩ := T.parts_of_mem_cell hF hGh
  obtain ⟨eG1, ⟨kG1, hG1l⟩, -, ⟨kG1', hG1h⟩⟩ := T.parts_of_mem_cell hG hFl
  obtain ⟨eG2, ⟨kG3, hG2l⟩, -, -⟩ := T.parts_of_mem_cell hG hFh
  have e2 := congrArg (T.isoProj (s + 2)) e
  rw [hGx, hFx] at e2
  simp only [map_add] at e2
  rw [eF1, eF2, eG1, eG2] at e2
  simp only [map_add, map_smul] at e2
  rw [T.isoProj_apply_of_mem_cell hsp hF1l, T.isoProj_apply_of_mem_cell hsp hF1h,
    T.isoProj_apply_of_mem_cell hsp hF2l, T.isoProj_apply_of_mem_cell hsp hF2h,
    T.isoProj_apply_of_mem_cell hsp hG1l, T.isoProj_apply_of_mem_cell hsp hG1h,
    T.isoProj_apply_of_mem_cell hsp hG2l, T.isoProj_apply_of_mem_cell hsp hG2h,
    T.isoProj_apply_of_mem_cell hsp hx] at e2
  simp only [show ¬ (s - 1 - 1 = s + 2) by omega, show ¬ (s - 1 + 1 = s + 2) by omega,
    show ¬ (s + 1 - 1 = s + 2) by omega, show s + 1 + 1 = s + 2 by omega,
    show ¬ (s = s + 2) by omega, ite_true, ite_false, add_zero, zero_add, smul_zero] at e2
  exact e2

/-- **[BDeSELS14, Lemmas 8–11 (iii)]**: `F₋G₊ + F₊G₋ + G₋F₊ + G₊F₋ = c`. -/
theorem lowPart_highPart_anticomm [FiniteDimensional ℂ V] {F G : Module.End ℂ V}
    (hF : T.ShiftsRows F) (hG : T.ShiftsRows G) {c : ℂ} (h : F * G + G * F = c • 1) :
    T.lowPart F * T.highPart G + T.highPart F * T.lowPart G + T.lowPart G * T.highPart F +
      T.highPart G * T.lowPart F = c • 1 := by
  refine T.ext_cell fun s k x hx => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self]
  rcases le_or_gt s T.p with hsp | hsp
  swap
  · rw [T.cell_eq_zero_of_lt hsp hx]; simp
  obtain ⟨hGx, ⟨kG, hGl⟩, hGl0, ⟨kG', hGh⟩⟩ := T.parts_of_mem_cell hG hx
  obtain ⟨hFx, ⟨kF, hFl⟩, hFl0, ⟨kF', hFh⟩⟩ := T.parts_of_mem_cell hF hx
  have e := LinearMap.congr_fun h x
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self] at e
  obtain ⟨eF1, ⟨kF1, hF1l⟩, -, ⟨kF1', hF1h⟩⟩ := T.parts_of_mem_cell hF hGl
  obtain ⟨eF2, ⟨kF2, hF2l⟩, -, ⟨kF2', hF2h⟩⟩ := T.parts_of_mem_cell hF hGh
  obtain ⟨eG1, ⟨kG1, hG1l⟩, -, ⟨kG1', hG1h⟩⟩ := T.parts_of_mem_cell hG hFl
  obtain ⟨eG2, ⟨kG2, hG2l⟩, -, ⟨kG2', hG2h⟩⟩ := T.parts_of_mem_cell hG hFh
  have e2 := congrArg (T.isoProj s) e
  rw [hGx, hFx] at e2
  simp only [map_add] at e2
  rw [eF1, eF2, eG1, eG2] at e2
  simp only [map_add, map_smul] at e2
  rw [T.isoProj_apply_of_mem_cell hsp hF1l, T.isoProj_apply_of_mem_cell hsp hF1h,
    T.isoProj_apply_of_mem_cell hsp hF2l, T.isoProj_apply_of_mem_cell hsp hF2h,
    T.isoProj_apply_of_mem_cell hsp hG1l, T.isoProj_apply_of_mem_cell hsp hG1h,
    T.isoProj_apply_of_mem_cell hsp hG2l, T.isoProj_apply_of_mem_cell hsp hG2h,
    T.isoProj_apply_of_mem_cell hsp hx] at e2
  rcases Nat.lt_or_ge s 1 with hs0 | hs0
  · have h1 : T.lowPart G x = 0 := hGl0 (by omega)
    have h2 : T.lowPart F x = 0 := hFl0 (by omega)
    rw [hGx, hFx, h1, h2, zero_add, zero_add, eF2, eG2] at e
    have e3 := congrArg (T.isoProj s) e
    simp only [map_add, map_smul] at e3
    rw [T.isoProj_apply_of_mem_cell hsp hF2l, T.isoProj_apply_of_mem_cell hsp hF2h,
      T.isoProj_apply_of_mem_cell hsp hG2l, T.isoProj_apply_of_mem_cell hsp hG2h,
      T.isoProj_apply_of_mem_cell hsp hx] at e3
    simp only [show s + 1 - 1 = s by omega, show ¬ (s + 1 + 1 = s) by omega, ite_true, ite_false,
      add_zero] at e3
    rw [h1, h2, map_zero, map_zero, add_zero, add_zero]
    exact e3
  · simp only [show ¬ (s - 1 - 1 = s) by omega, show s - 1 + 1 = s by omega,
      show s + 1 - 1 = s by omega, show ¬ (s + 1 + 1 = s) by omega, ite_true, ite_false,
      add_zero, zero_add] at e2
    rw [← e2]
    abel

end GradedSlTwo

end ClassicalAnalysis

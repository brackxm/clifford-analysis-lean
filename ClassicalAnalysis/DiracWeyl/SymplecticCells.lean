/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianHoweDual
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The symplectic cells of a graded `𝔰𝔩(2)`-module with a positive form

[BDeSELS14, §§4.3–4.5], abstractly: a complex vector space `V` with operators `P`, `Q`, `β` and an
integer `p` such that `[P, Q] = p − β`, `[P, β] = 2P`, `[Q, β] = −2Q` (Lemma 1), a positive definite
sesquilinear form for which `P` and `Q` are adjoint (Lemma 6) and `β` self-adjoint, and `β`
diagonalizable with eigenvalues `0, …, 2p` (`GradedSlTwo`). The homogeneous parts are the
eigenspaces `Sʳ = ker(β − r)` (`S`); `P : Sʳ → Sʳ⁻²`, `Q : Sʳ → Sʳ⁺²`.

* `form_Q_Q`: `⟨Qx, Qx⟩ = ⟨Px, Px⟩ + (p − r)⟨x, x⟩` on `Sʳ`, whence **Lemma 3**:
  `ker P ∩ Sʳ = 0` for `r > p`, `ker Q ∩ Sʳ = 0` for `r < p`, `ker P ∩ Sᵖ = ker Q ∩ Sᵖ`;
* the cells `S^{s+2k}_s = Qᵏ(ker P ∩ Sˢ)` (`cell s k`) and, through the `𝔰𝔩(2)`-triple
  `(β − p, Q, P)` (`IsSlTwoTriple` of `HermitianHoweDual.lean`), `P Q^{k+1} = α_s^k Qᵏ` on
  `ker P ∩ Sˢ` with `α_s^k = (k + 1)(p − s − k)` (`alpha`): **Lemma 5** and **Corollary 1**,
  and the cells vanish for `s + k > p` (`cell_eq_bot`);
* **Proposition 7**: `Sʳ = (ker P ∩ Sʳ) ⊕ Q Sʳ⁻²` orthogonally, for `r ≤ p + 1`;
* the mirror structure `(Q, P, 2p − β)` (`swap`), whose cells are the paper's
  `S^{2p−s−2k}_s = Pᵏ(ker Q ∩ S^{2p−s})`, the same cells (`swap_cell`): the two definitions of
  the paper are compatible, and every statement proved for `(P, Q)` holds mirrored
  (**Proposition 8**, **Lemma 5 (ii)**);
* **Proposition 9**: `Sʳ` is the direct sum of the cells of degree `r` (`S_eq_iSup_cellDeg`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ClassicalAnalysis

/-- **A graded `𝔰𝔩(2)`-module with a positive form** [BDeSELS14, §4.3]: `[P, Q] = p − β`,
`[P, β] = 2P`, `[Q, β] = −2Q`, a positive definite sesquilinear form for which `P` and `Q` are
adjoint and `β` is self-adjoint, and `β` diagonalizable with eigenvalues among `0, …, 2p`. -/
structure GradedSlTwo (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The lowering operator `P`. -/
  P : Module.End ℂ V
  /-- The raising operator `Q`. -/
  Q : Module.End ℂ V
  /-- The degree operator `β`. -/
  β : Module.End ℂ V
  /-- The integer `p`: `[P, Q] = p − β`. -/
  p : ℕ
  comm_PQ : P * Q - Q * P = (p : ℂ) • 1 - β
  comm_Pβ : P * β - β * P = (2 : ℂ) • P
  comm_Qβ : Q * β - β * Q = (-2 : ℂ) • Q
  /-- The positive form `⟨x, y⟩`. -/
  form : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  form_P : ∀ x y, form (P x) y = form x (Q y)
  form_Q : ∀ x y, form (Q x) y = form x (P y)
  form_β : ∀ x y, form (β x) y = form x (β y)
  form_self_im : ∀ x, (form x x).im = 0
  form_self_re : ∀ x, 0 ≤ (form x x).re
  form_self_eq_zero : ∀ x, form x x = 0 → x = 0
  iSup_eigenspace : ⨆ r : Fin (2 * p + 1), Module.End.eigenspace β (r : ℂ) = ⊤

namespace GradedSlTwo

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (T : GradedSlTwo V)

/-! ## The homogeneous parts -/

/-- **The homogeneous part `S^c = ker(β − c)`**. -/
def S (c : ℂ) : Submodule ℂ V := Module.End.eigenspace T.β c

theorem mem_S {c : ℂ} {x : V} : x ∈ T.S c ↔ T.β x = c • x := Module.End.mem_eigenspace_iff

private theorem apply_of_mul {a b c : Module.End ℂ V} (h : a * b = c) (x : V) : a (b x) = c x := by
  rw [← h]; rfl

private theorem β_P (x : V) : T.β (T.P x) = T.P (T.β x) - (2 : ℂ) • T.P x := by
  have h := LinearMap.congr_fun T.comm_Pβ x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp] at h
  rw [← h]; abel

private theorem β_Q (x : V) : T.β (T.Q x) = T.Q (T.β x) + (2 : ℂ) • T.Q x := by
  have h := LinearMap.congr_fun T.comm_Qβ x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]; module

private theorem P_Q (x : V) : T.P (T.Q x) = T.Q (T.P x) + (T.p : ℂ) • x - T.β x := by
  have h := LinearMap.congr_fun T.comm_PQ x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    one_apply_eq_self] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]; abel

theorem P_mem_S {c : ℂ} {x : V} (hx : x ∈ T.S c) : T.P x ∈ T.S (c - 2) := by
  rw [mem_S] at hx ⊢
  rw [β_P, hx, map_smul, sub_smul]

theorem Q_mem_S {c : ℂ} {x : V} (hx : x ∈ T.S c) : T.Q x ∈ T.S (c + 2) := by
  rw [mem_S] at hx ⊢
  rw [β_Q, hx, map_smul, add_smul]

private theorem pow_Q_mem_S {c : ℂ} {x : V} (hx : x ∈ T.S c) (k : ℕ) : (T.Q ^ k) x ∈ T.S (c + 2 * k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := T.Q_mem_S ih
    convert this using 2; push_cast; ring

private theorem pow_P_mem_S {c : ℂ} {x : V} (hx : x ∈ T.S c) (k : ℕ) : (T.P ^ k) x ∈ T.S (c - 2 * k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := T.P_mem_S ih
    convert this using 2; push_cast; ring

/-- The homogeneous parts of degree outside `0, …, 2p` vanish. -/
theorem S_eq_bot {c : ℂ} (hc : ∀ r : Fin (2 * T.p + 1), c ≠ (r : ℂ)) : T.S c = ⊥ := by
  have hind := Module.End.eigenspaces_iSupIndep T.β
  have hdis := hind c
  have hle : (⨆ r : Fin (2 * T.p + 1), Module.End.eigenspace T.β (r : ℂ)) ≤
      ⨆ (μ : ℂ) (_ : μ ≠ c), Module.End.eigenspace T.β μ :=
    iSup_le fun r => le_iSup₂_of_le (r : ℂ) (hc r).symm le_rfl
  rw [T.iSup_eigenspace, top_le_iff] at hle
  rw [hle] at hdis
  exact disjoint_top.mp hdis

/-! ## The positive form -/

private theorem form_self_eq_re (x : V) : T.form x x = ((T.form x x).re : ℂ) :=
  Complex.ext rfl (by simp [T.form_self_im x])

theorem form_self_re_pos {x : V} (hx : x ≠ 0) : 0 < (T.form x x).re := by
  rcases (T.form_self_re x).lt_or_eq with h | h
  · exact h
  · exact absurd (T.form_self_eq_zero x (by rw [form_self_eq_re, ← h, Complex.ofReal_zero])) hx

private theorem eq_zero_of_form_self_re {x : V} (hx : (T.form x x).re = 0) : x = 0 :=
  T.form_self_eq_zero x (by rw [form_self_eq_re, hx, Complex.ofReal_zero])

/-- **`⟨Qx, Qx⟩ = ⟨Px, Px⟩ + (p − c)⟨x, x⟩`** on `S^c`, Lemmas 1 and 6. -/
theorem form_Q_Q {c : ℂ} {x : V} (hx : x ∈ T.S c) :
    T.form (T.Q x) (T.Q x) = T.form (T.P x) (T.P x) + ((T.p : ℂ) - c) * T.form x x := by
  rw [T.form_Q, P_Q, (T.mem_S).1 hx, map_sub, map_add, ← T.form_P, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **[BDeSELS14, Lemma 3 (i)]**: `ker P ∩ Sʳ = 0` for `r > p`. -/
theorem eq_zero_of_P_eq_zero {r : ℕ} (hr : T.p < r) {x : V} (hx : x ∈ T.S r) (hP : T.P x = 0) :
    x = 0 := by
  have h := congrArg Complex.re (T.form_Q_Q hx)
  simp only [hP, map_zero, zero_add, Complex.mul_re] at h
  simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im, sub_zero,
    T.form_self_im, mul_zero, sub_zero] at h
  have h1 := T.form_self_re (T.Q x)
  have h2 := T.form_self_re x
  have hlt : ((T.p : ℝ) - r) < 0 := by
    have : (T.p : ℝ) < r := by exact_mod_cast hr
    linarith
  exact T.eq_zero_of_form_self_re (le_antisymm (by nlinarith) h2)

/-- **[BDeSELS14, Lemma 3 (ii)]**: `ker Q ∩ Sʳ = 0` for `r < p`. -/
theorem eq_zero_of_Q_eq_zero {r : ℕ} (hr : r < T.p) {x : V} (hx : x ∈ T.S r) (hQ : T.Q x = 0) :
    x = 0 := by
  have h := congrArg Complex.re (T.form_Q_Q hx)
  simp only [hQ, map_zero, Complex.zero_re, Complex.add_re,
    Complex.mul_re] at h
  simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im, sub_zero,
    T.form_self_im, mul_zero, sub_zero] at h
  have h1 := T.form_self_re (T.P x)
  have h2 := T.form_self_re x
  have hlt : 0 < ((T.p : ℝ) - r) := by
    have : (r : ℝ) < T.p := by exact_mod_cast hr
    linarith
  exact T.eq_zero_of_form_self_re (le_antisymm (by nlinarith) h2)

/-- **[BDeSELS14, Lemma 3 (iii)]**: `ker P ∩ Sᵖ = ker Q ∩ Sᵖ`. -/
theorem ker_P_inf_S_p : LinearMap.ker T.P ⊓ T.S T.p = LinearMap.ker T.Q ⊓ T.S T.p := by
  have key : ∀ x ∈ T.S T.p, T.form (T.Q x) (T.Q x) = T.form (T.P x) (T.P x) := fun x hx => by
    rw [T.form_Q_Q hx, sub_self, zero_mul, add_zero]
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hP, hx⟩
    refine ⟨T.form_self_eq_zero _ ?_, hx⟩
    rw [key x hx, hP]; simp
  · rintro ⟨hQ, hx⟩
    refine ⟨T.form_self_eq_zero _ ?_, hx⟩
    rw [← key x hx, hQ]; simp

/-! ## The `𝔰𝔩(2)`-triple and the cells -/

/-- `(β − p, Q, P)` is an `𝔰𝔩(2)`-triple. -/
theorem isSlTwoTriple : IsSlTwoTriple (T.β - (T.p : ℂ) • 1) T.Q T.P where
  hx := by
    have h := T.comm_Qβ
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [show T.β * T.Q - (T.p : ℂ) • T.Q - (T.Q * T.β - (T.p : ℂ) • T.Q) =
      -(T.Q * T.β - T.β * T.Q) by abel, h, neg_smul, neg_neg]
  hy := by
    have h := T.comm_Pβ
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [show T.β * T.P - (T.p : ℂ) • T.P - (T.P * T.β - (T.p : ℂ) • T.P) =
      -(T.P * T.β - T.β * T.P) by abel, h, ← neg_smul]
  xy := by
    rw [show T.Q * T.P - T.P * T.Q = -(T.P * T.Q - T.Q * T.P) by abel, T.comm_PQ]
    abel

/-- **The cell `S^{s+2k}_s = Qᵏ(ker P ∩ Sˢ)`** [BDeSELS14, §4.3]. -/
def cell (s k : ℕ) : Submodule ℂ V := (LinearMap.ker T.P ⊓ T.S s).map (T.Q ^ k)

/-- **The constant `α_s^k = (k + 1)(p − s − k)`** of Lemma 5. -/
def alpha (s k : ℕ) : ℂ := ((k : ℂ) + 1) * ((T.p : ℂ) - s - k)

private theorem lowest {s : ℕ} {x : V} (hx : x ∈ LinearMap.ker T.P ⊓ T.S s) :
    (T.β - (T.p : ℂ) • 1) x = ((s : ℂ) - T.p) • x ∧ T.P x = 0 := by
  obtain ⟨hP, hS⟩ := Submodule.mem_inf.1 hx
  refine ⟨?_, hP⟩
  rw [LinearMap.sub_apply, (T.mem_S).1 hS, LinearMap.smul_apply, one_apply_eq_self, sub_smul]

/-- **`P Q^{k+1} x = α_s^k Qᵏ x`** for `x ∈ ker P ∩ Sˢ` [BDeSELS14, proof of Lemma 5]. -/
theorem P_Q_pow_succ {s : ℕ} {x : V} (hx : x ∈ LinearMap.ker T.P ⊓ T.S s) (k : ℕ) :
    T.P ((T.Q ^ (k + 1)) x) = T.alpha s k • (T.Q ^ k) x := by
  obtain ⟨h1, h2⟩ := T.lowest hx
  rw [T.isSlTwoTriple.Y_X_pow_succ h1 h2 k, alpha]
  congr 1
  ring

/-- `P^j Q^{k+j} x = (∏_{i<j} α_s^{k+i}) Qᵏ x` for `x ∈ ker P ∩ Sˢ`. -/
theorem P_pow_Q_pow {s : ℕ} {x : V} (hx : x ∈ LinearMap.ker T.P ⊓ T.S s) (j k : ℕ) :
    (T.P ^ j) ((T.Q ^ (k + j)) x) = (∏ i ∈ range j, T.alpha s (k + i)) • (T.Q ^ k) x := by
  obtain ⟨h1, h2⟩ := T.lowest hx
  rw [T.isSlTwoTriple.Y_pow_X_pow_add h1 h2 j k]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [alpha]; push_cast; ring

theorem cell_le_S (s k : ℕ) : T.cell s k ≤ T.S ((s : ℂ) + 2 * k) := by
  rintro _ ⟨x, hx, rfl⟩
  exact T.pow_Q_mem_S (Submodule.mem_inf.1 hx).2 k

theorem cell_zero (s : ℕ) : T.cell s 0 = LinearMap.ker T.P ⊓ T.S s := by
  rw [cell, pow_zero, Module.End.one_eq_id, Submodule.map_id]

theorem Q_mem_cell {s k : ℕ} {x : V} (hx : x ∈ T.cell s k) : T.Q x ∈ T.cell s (k + 1) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, by rw [pow_succ', mul_apply_eq_comp]⟩

private theorem P_mem_cell {s k : ℕ} {x : V} (hx : x ∈ T.cell s (k + 1)) : T.P x ∈ T.cell s k := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [T.P_Q_pow_succ hy]
  exact Submodule.smul_mem _ _ ⟨y, hy, rfl⟩

theorem P_eq_zero_of_mem_cell_zero {s : ℕ} {x : V} (hx : x ∈ T.cell s 0) : T.P x = 0 := by
  rw [cell_zero] at hx
  exact (Submodule.mem_inf.1 hx).1

/-- **[BDeSELS14, Corollary 1 (i)]**: `PQ = α_s^k` on `S^{s+2k}_s`. -/
theorem P_Q_of_mem_cell {s k : ℕ} {x : V} (hx : x ∈ T.cell s k) :
    T.P (T.Q x) = T.alpha s k • x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← mul_apply_eq_comp T.Q, ← pow_succ', T.P_Q_pow_succ hy]

/-- **[BDeSELS14, Corollary 1 (ii)]**: `QP = α_s^k` on `S^{s+2k+2}_s`. -/
theorem Q_P_of_mem_cell {s k : ℕ} {x : V} (hx : x ∈ T.cell s (k + 1)) :
    T.Q (T.P x) = T.alpha s k • x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [T.P_Q_pow_succ hy, map_smul, ← mul_apply_eq_comp T.Q, ← pow_succ']

theorem alpha_ne_zero {s k : ℕ} (h : s + k < T.p) : T.alpha s k ≠ 0 := by
  rw [alpha]
  refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) ?_
  rw [sub_sub, sub_ne_zero]
  exact_mod_cast (Nat.ne_of_lt h).symm

theorem alpha_eq_zero (s : ℕ) : T.alpha s (T.p - s) = 0 ∨ T.p < s := by
  rcases le_or_gt s T.p with h | h
  · left
    rw [alpha, Nat.cast_sub h]
    ring
  · exact Or.inr h

/-- **The cells vanish beyond the turning point**: `S^{s+2k}_s = 0` for `s + k > p`. -/
theorem cell_eq_bot {s k : ℕ} (h : T.p < s + k) : T.cell s k = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨y, hy, rfl⟩
  rw [Submodule.mem_bot]
  rcases le_or_gt s T.p with hs | hs
  · -- `Q^{p − s + 1} y = 0`
    have hm : T.alpha s (T.p - s) = 0 := by
      rw [alpha, Nat.cast_sub hs]; ring
    have hz : (T.Q ^ (T.p - s + 1)) y = 0 := by
      apply T.form_self_eq_zero
      rw [pow_succ', mul_apply_eq_comp, T.form_Q, ← mul_apply_eq_comp T.Q, ← pow_succ',
        T.P_Q_pow_succ hy, hm, zero_smul, map_zero]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (show T.p - s < k by omega)
    rw [show T.p - s + j + 1 = j + (T.p - s + 1) by ring, pow_add, mul_apply_eq_comp, hz,
      map_zero]
  · rw [T.eq_zero_of_P_eq_zero hs (Submodule.mem_inf.1 hy).2 (Submodule.mem_inf.1 hy).1, map_zero]

private theorem map_Q_cell (s k : ℕ) : (T.cell s k).map T.Q = T.cell s (k + 1) := by
  rw [cell, cell, pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]

/-- `Q` is injective on `S^{s+2k}_s` for `s + k < p`. -/
theorem Q_injOn {s k : ℕ} (h : s + k < T.p) {x : V} (hx : x ∈ T.cell s k) (hQ : T.Q x = 0) :
    x = 0 := by
  have := T.P_Q_of_mem_cell hx
  rw [hQ, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left (T.alpha_ne_zero h)

/-- `P` is injective on `S^{s+2k+2}_s` for `s + k < p`. -/
theorem P_injOn {s k : ℕ} (h : s + k < T.p) {x : V} (hx : x ∈ T.cell s (k + 1))
    (hP : T.P x = 0) : x = 0 := by
  have := T.Q_P_of_mem_cell hx
  rw [hP, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left (T.alpha_ne_zero h)

/-- `P` maps `S^{s+2k+2}_s` onto `S^{s+2k}_s` for `s + k < p`. -/
theorem map_P_cell {s k : ℕ} (h : s + k < T.p) : (T.cell s (k + 1)).map T.P = T.cell s k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => T.P_mem_cell hx) ?_
  intro x hx
  refine ⟨(T.alpha s k)⁻¹ • T.Q x, Submodule.smul_mem _ _ (T.Q_mem_cell hx), ?_⟩
  rw [map_smul, T.P_Q_of_mem_cell hx, smul_smul, inv_mul_cancel₀ (T.alpha_ne_zero h), one_smul]

/-- **[BDeSELS14, Lemma 5 (i)]**: for `s + k < p`, `Q` maps `S^{s+2k}_s` isomorphically onto
`S^{s+2k+2}_s`, with inverse `(α_s^k)⁻¹ P`. -/
theorem lemma_5_Q {s k : ℕ} (h : s + k < T.p) :
    (T.cell s k).map T.Q = T.cell s (k + 1) ∧
      (∀ x ∈ T.cell s k, (T.alpha s k)⁻¹ • T.P (T.Q x) = x) ∧
      ∀ x ∈ T.cell s (k + 1), T.Q ((T.alpha s k)⁻¹ • T.P x) = x := by
  refine ⟨T.map_Q_cell s k, fun x hx => ?_, fun x hx => ?_⟩
  · rw [T.P_Q_of_mem_cell hx, smul_smul, inv_mul_cancel₀ (T.alpha_ne_zero h), one_smul]
  · rw [map_smul, T.Q_P_of_mem_cell hx, smul_smul, inv_mul_cancel₀ (T.alpha_ne_zero h),
      one_smul]

/-- **`α_s^k = α_s^{p−s−k−1}`** [BDeSELS14, Lemma 5]. -/
theorem alpha_symm {s k : ℕ} (h : s + k < T.p) : T.alpha s k = T.alpha s (T.p - s - k - 1) := by
  rw [alpha, alpha, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-! ## Proposition 7 -/

/-- `ker P ∩ Sʳ` and `Q Sʳ⁻²` are orthogonal. -/
theorem form_ker_P_range_Q {x y : V} (hx : T.P x = 0) : T.form x (T.Q y) = 0 ∧
    T.form (T.Q y) x = 0 := by
  rw [← T.form_P, hx, map_zero, LinearMap.zero_apply, T.form_Q, hx, map_zero]
  exact ⟨rfl, rfl⟩

/-- `PQ` is injective on `S^c` for `c < p + 2`... in the form: `⟨x, PQx⟩` dominates. -/
private theorem eq_zero_of_P_Q {r : ℕ} (hr : r ≤ T.p + 1) {x : V}
    (hx : x ∈ T.S ((r : ℂ) - 2)) (h : T.P (T.Q x) = 0) : x = 0 := by
  have e := congrArg Complex.re (T.form_Q_Q hx)
  rw [T.form_Q, h, map_zero, Complex.zero_re, Complex.add_re, Complex.mul_re] at e
  simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im,
    T.form_self_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at e
  have h1 := T.form_self_re (T.P x)
  have h2 := T.form_self_re x
  have hlt : 0 < ((T.p : ℝ) - (r - 2)) := by
    have : (r : ℝ) ≤ T.p + 1 := by exact_mod_cast hr
    linarith
  exact T.eq_zero_of_form_self_re (le_antisymm (by nlinarith) h2)

/-- **[BDeSELS14, Proposition 7]**: for `r ≤ p` (indeed `r ≤ p + 1`), `Sʳ = (ker P ∩ Sʳ) ⊕ Q Sʳ⁻²`,
the two summands orthogonal; `ker P ∩ Sʳ` is the orthogonal complement of `Q Sʳ⁻²` in `Sʳ`. -/
theorem proposition_7 [FiniteDimensional ℂ V] {r : ℕ} (hr : r ≤ T.p + 1) :
    LinearMap.ker T.P ⊓ T.S r ⊔ (T.S ((r : ℂ) - 2)).map T.Q = T.S r ∧
      LinearMap.ker T.P ⊓ T.S r ⊓ (T.S ((r : ℂ) - 2)).map T.Q = ⊥ ∧
      (∀ x ∈ T.S r, (∀ y ∈ (T.S ((r : ℂ) - 2)).map T.Q, T.form y x = 0) ↔ T.P x = 0) := by
  refine ⟨le_antisymm (sup_le inf_le_right ?_) ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := T.Q_mem_S hy
    rwa [sub_add_cancel] at this
  · intro x hx
    -- `PQ` is bijective on `Sʳ⁻²`
    set W := T.S ((r : ℂ) - 2)
    have hmaps : ∀ y ∈ W, (T.P * T.Q) y ∈ W := fun y hy => by
      have := T.P_mem_S (T.Q_mem_S hy)
      rwa [add_sub_cancel_right] at this
    have hinj : Function.Injective ((T.P * T.Q).restrict hmaps) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.restrict_apply] at hy
      exact (Submodule.mem_bot ℂ).2 (Subtype.ext (T.eq_zero_of_P_Q hr y.2 hy))
    obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj
      ⟨T.P x, by have := T.P_mem_S hx; exact this⟩
    rw [Subtype.ext_iff, LinearMap.restrict_apply] at hy
    have hy' : T.P (T.Q y) = T.P x := hy
    refine Submodule.mem_sup.2 ⟨x - T.Q y, ?_, T.Q y, ⟨y, y.2, rfl⟩, sub_add_cancel _ _⟩
    refine Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hx ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hy', sub_self]
    · have := T.Q_mem_S y.2
      rwa [sub_add_cancel] at this
  · rw [eq_bot_iff]
    rintro x ⟨⟨hP, -⟩, ⟨y, -, rfl⟩⟩
    rw [Submodule.mem_bot]
    exact T.form_self_eq_zero _ (T.form_ker_P_range_Q hP).2
  · intro x hx
    constructor
    · intro h
      have hPx := T.P_mem_S hx
      apply T.form_self_eq_zero
      rw [← T.form_Q]
      exact h _ ⟨T.P x, hPx, rfl⟩
    · rintro hP _ ⟨y, -, rfl⟩
      exact (T.form_ker_P_range_Q hP).2

/-! ## The mirror structure `(Q, P, 2p − β)` -/

private theorem form_smul_nat_left (a : ℕ) (x y : V) : T.form ((a : ℂ) • x) y = (a : ℂ) * T.form x y := by
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_natCast]

private theorem eigenspace_sub (a : ℕ) (c : ℂ) :
    Module.End.eigenspace ((a : ℂ) • (1 : Module.End ℂ V) - T.β) c =
      Module.End.eigenspace T.β ((a : ℂ) - c) := by
  ext x
  simp only [Module.End.mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self]
  constructor <;> intro h
  · rw [sub_smul, ← h]; abel
  · rw [h, sub_smul]; abel

/-- **The mirror structure** `(Q, P, 2p − β)`: its cells `Pᵏ(ker Q ∩ S^{2p−s})` are the
paper's `S^{2p−s−2k}_s`. -/
def swap : GradedSlTwo V where
  P := T.Q
  Q := T.P
  β := ((2 * T.p : ℕ) : ℂ) • 1 - T.β
  p := T.p
  comm_PQ := by
    rw [show T.Q * T.P - T.P * T.Q = -(T.P * T.Q - T.Q * T.P) by abel, T.comm_PQ]
    push_cast
    module
  comm_Pβ := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      show ((2 * T.p : ℕ) : ℂ) • T.Q - T.Q * T.β - (((2 * T.p : ℕ) : ℂ) • T.Q - T.β * T.Q) =
        -(T.Q * T.β - T.β * T.Q) by abel, T.comm_Qβ]
    module
  comm_Qβ := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      show ((2 * T.p : ℕ) : ℂ) • T.P - T.P * T.β - (((2 * T.p : ℕ) : ℂ) • T.P - T.β * T.P) =
        -(T.P * T.β - T.β * T.P) by abel, T.comm_Pβ]
    module
  form := T.form
  form_P := T.form_Q
  form_Q := T.form_P
  form_β x y := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
      T.form_smul_nat_left, map_smul, smul_eq_mul, T.form_β]
  form_self_im := T.form_self_im
  form_self_re := T.form_self_re
  form_self_eq_zero := T.form_self_eq_zero
  iSup_eigenspace := by
    have e : ∀ r : Fin (2 * T.p + 1), Module.End.eigenspace
        (((2 * T.p : ℕ) : ℂ) • 1 - T.β) (r : ℂ) = Module.End.eigenspace T.β ((r.rev : ℕ) : ℂ) := by
      intro r
      rw [T.eigenspace_sub, Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring_nf
    simp only [e]
    exact (Equiv.iSup_comp (g := fun r : Fin (2 * T.p + 1) =>
      Module.End.eigenspace T.β ((r : ℕ) : ℂ)) Fin.revPerm).trans T.iSup_eigenspace

@[simp] theorem swap_P : T.swap.P = T.Q := rfl
@[simp] theorem swap_Q : T.swap.Q = T.P := rfl
@[simp] theorem swap_p : T.swap.p = T.p := rfl
@[simp] theorem swap_form : T.swap.form = T.form := rfl

theorem swap_S (c : ℂ) : T.swap.S c = T.S (2 * T.p - c) := by
  change Module.End.eigenspace (((2 * T.p : ℕ) : ℂ) • 1 - T.β) c = _
  rw [T.eigenspace_sub]
  push_cast
  rfl

theorem swap_alpha (s k : ℕ) : T.swap.alpha s k = T.alpha s k := rfl

/-- **The two definitions of the cells agree** [BDeSELS14, p. 18]: for `s ≤ p`, `k ≤ p − s`,
`Pᵏ(ker Q ∩ S^{2p−s}) = Q^{p−s−k}(ker P ∩ Sˢ)`; in particular `ker Q ∩ S^{2p−s}` is the cell
`S^{2p−s}_s = Q^{p−s}(ker P ∩ Sˢ)`. -/
theorem swap_cell {s k : ℕ} (hs : s ≤ T.p) (hk : k ≤ T.p - s) :
    T.swap.cell s k = T.cell s (T.p - s - k) := by
  have base : T.swap.cell s 0 = T.cell s (T.p - s) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have hx' : x ∈ LinearMap.ker T.swap.P ⊓ T.swap.S s := by rwa [cell_zero] at hx
      have hxS : x ∈ T.S (2 * T.p - s) := by
        have := (Submodule.mem_inf.1 hx').2
        rwa [swap_S] at this
      have hprod : ∏ i ∈ range (T.p - s), T.alpha s i ≠ 0 :=
        prod_ne_zero_iff.2 fun i hi => T.alpha_ne_zero (by rw [mem_range] at hi; omega)
      have key : (T.Q ^ (T.p - s)) ((T.P ^ (0 + (T.p - s))) x) =
          (∏ i ∈ range (T.p - s), T.alpha s (0 + i)) • (T.P ^ 0) x :=
        T.swap.P_pow_Q_pow hx' (T.p - s) 0
      simp only [zero_add, pow_zero, one_apply_eq_self] at key
      have hmem : (T.P ^ (T.p - s)) x ∈ LinearMap.ker T.P ⊓ T.S s := by
        refine Submodule.mem_inf.2 ⟨?_, ?_⟩
        · have h1 : (T.P ^ (T.p - s + 1)) x ∈ T.swap.cell s (T.p - s + 1) := ⟨x, hx', rfl⟩
          rw [T.swap.cell_eq_bot (by rw [swap_p]; omega), Submodule.mem_bot] at h1
          rw [LinearMap.mem_ker, ← mul_apply_eq_comp T.P, ← pow_succ']
          exact h1
        · have h2 := T.pow_P_mem_S hxS (T.p - s)
          convert h2 using 2
          push_cast [Nat.cast_sub hs]; ring
      refine ⟨(∏ i ∈ range (T.p - s), T.alpha s i)⁻¹ • (T.P ^ (T.p - s)) x,
        Submodule.smul_mem _ _ hmem, ?_⟩
      rw [map_smul, key, smul_smul, inv_mul_cancel₀ hprod, one_smul]
    · rintro _ ⟨y, hy, rfl⟩
      rw [cell_zero]
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · have h1 : (T.Q ^ (T.p - s + 1)) y ∈ T.cell s (T.p - s + 1) := ⟨y, hy, rfl⟩
        rw [T.cell_eq_bot (by omega), Submodule.mem_bot] at h1
        show T.Q ((T.Q ^ (T.p - s)) y) = 0
        rw [← mul_apply_eq_comp T.Q, ← pow_succ']
        exact h1
      · rw [swap_S]
        have h2 := T.pow_Q_mem_S (Submodule.mem_inf.1 hy).2 (T.p - s)
        convert h2 using 2
        push_cast [Nat.cast_sub hs]; ring
  induction k with
  | zero => simpa using base
  | succ k ih =>
    rw [cell, pow_succ', Module.End.mul_eq_comp, Submodule.map_comp, ← cell, ih (by omega),
      swap_Q, show T.p - s - k = (T.p - s - (k + 1)) + 1 by omega, T.map_P_cell (by omega)]

/-! ## Orthogonality of the cells and Proposition 9 -/

private theorem form_pow_P (j : ℕ) (x y : V) : T.form ((T.P ^ j) x) y = T.form x ((T.Q ^ j) y) := by
  induction j generalizing x y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, T.form_P, ← mul_apply_eq_comp T.Q, ← pow_succ']

theorem form_pow_Q (j : ℕ) (x y : V) : T.form ((T.Q ^ j) x) y = T.form x ((T.P ^ j) y) :=
  T.swap.form_pow_P j x y

/-- `P^{j}` kills `S^{s+2k}_s` for `j > k`. -/
theorem pow_P_eq_zero_of_mem_cell {s k j : ℕ} (hkj : k < j) {x : V} (hx : x ∈ T.cell s k) :
    (T.P ^ j) x = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hkj
  have e := T.P_pow_Q_pow hy k 0
  rw [zero_add] at e
  rw [show k + i + 1 = (i + 1) + k by ring, pow_add, mul_apply_eq_comp, e, pow_zero,
    one_apply_eq_self, map_smul, pow_succ, mul_apply_eq_comp, (Submodule.mem_inf.1 hy).1,
    map_zero, smul_zero]

/-- **The cells are pairwise orthogonal**. -/
theorem form_cell_cell {s k s' k' : ℕ} (h : (s, k) ≠ (s', k')) {x y : V} (hx : x ∈ T.cell s k)
    (hy : y ∈ T.cell s' k') : T.form x y = 0 := by
  by_cases hd : s + 2 * k = s' + 2 * k'
  · have hkk : k ≠ k' := fun e => h (by rw [Prod.mk.injEq]; omega)
    rcases lt_or_gt_of_ne hkk with hlt | hlt
    · obtain ⟨y0, hy0, rfl⟩ := hy
      rw [← T.form_pow_P, T.pow_P_eq_zero_of_mem_cell hlt hx, map_zero, LinearMap.zero_apply]
    · obtain ⟨x0, hx0, rfl⟩ := hx
      rw [T.form_pow_Q, T.pow_P_eq_zero_of_mem_cell hlt hy, map_zero]
  · have h1 := (T.mem_S).1 (T.cell_le_S s k hx)
    have h2 := (T.mem_S).1 (T.cell_le_S s' k' hy)
    have e := T.form_β x y
    rw [h1, h2, show ((s : ℂ) + 2 * k) = ((s + 2 * k : ℕ) : ℂ) by push_cast; ring,
      show ((s' : ℂ) + 2 * k') = ((s' + 2 * k' : ℕ) : ℂ) by push_cast; ring,
      T.form_smul_nat_left, (T.form x).map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul,
      mul_eq_zero] at e
    exact e.resolve_left (sub_ne_zero.2 (by exact_mod_cast hd))

/-- Pairwise orthogonal subspaces for a positive form are independent. -/
theorem iSupIndep_of_form {ι : Type*} {W : ι → Submodule ℂ V}
    (h : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, T.form x y = 0) : iSupIndep W := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  apply T.form_self_eq_zero
  have : (⨆ (j) (_ : j ≠ i), W j) ≤ LinearMap.ker (T.form x) :=
    iSup₂_le fun j hj y hy => h i j (Ne.symm hj) x hx y hy
  exact this hx'

/-- **The cells form an independent family**. -/
theorem iSupIndep_cell : iSupIndep fun sk : ℕ × ℕ => T.cell sk.1 sk.2 :=
  T.iSupIndep_of_form fun _ _ h _ hx _ hy => T.form_cell_cell h hx hy

/-- The cells of degree `r`: `⨆_{s + 2k = r} S^{s+2k}_s`. -/
def degCells (r : ℕ) : Submodule ℂ V :=
  ⨆ (sk : ℕ × ℕ) (_ : sk.1 + 2 * sk.2 = r), T.cell sk.1 sk.2

private theorem degCells_le_S (r : ℕ) : T.degCells r ≤ T.S r :=
  iSup₂_le fun sk hsk => by
    have := T.cell_le_S sk.1 sk.2
    rwa [show ((sk.1 : ℂ) + 2 * sk.2) = (r : ℂ) by rw [← hsk]; push_cast; ring] at this

theorem cell_le_degCells (s k : ℕ) : T.cell s k ≤ T.degCells (s + 2 * k) :=
  le_iSup₂_of_le (s, k) rfl le_rfl

private theorem S_sub_two_eq_bot {r : ℕ} (hr : r < 2) : T.S ((r : ℂ) - 2) = ⊥ :=
  T.S_eq_bot fun t h => by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.natCast_re, Complex.re_ofNat] at this
    have : (r : ℝ) < 2 := by exact_mod_cast hr
    have : (0 : ℝ) ≤ (t : ℕ) := Nat.cast_nonneg _
    linarith

/-- **[BDeSELS14, Proposition 9]**, first half: `Sʳ = ⊕_j S^r_{r−2j}` for `r ≤ p` (indeed
`r ≤ p + 1`). -/
theorem S_eq_degCells_of_le [FiniteDimensional ℂ V] {r : ℕ} (hr : r ≤ T.p + 1) :
    T.S r = T.degCells r := by
  refine le_antisymm ?_ (T.degCells_le_S r)
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rw [← (T.proposition_7 hr).1]
    refine sup_le ?_ ?_
    · rw [← cell_zero]; exact T.cell_le_degCells r 0
    · rcases lt_or_ge r 2 with h2 | h2
      · rw [T.S_sub_two_eq_bot h2, Submodule.map_bot]; exact bot_le
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
        rw [show ((2 + m : ℕ) : ℂ) - 2 = (m : ℂ) by push_cast; ring]
        refine (Submodule.map_mono (ih m (by omega) (by omega))).trans ?_
        rw [degCells, Submodule.map_iSup]
        refine iSup_le fun sk => ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hsk => ?_
        rw [T.map_Q_cell]
        exact le_iSup₂_of_le (sk.1, sk.2 + 1) (by simp only; omega) le_rfl

/-- **[BDeSELS14, Proposition 9]**: every homogeneous part is the direct sum of its cells,
`Sʳ = ⊕_{s + 2k = r} S^{s+2k}_s`. -/
theorem S_eq_degCells [FiniteDimensional ℂ V] (r : ℕ) : T.S r = T.degCells r := by
  rcases le_or_gt r (T.p + 1) with hr | hr
  · exact T.S_eq_degCells_of_le hr
  refine le_antisymm ?_ (T.degCells_le_S r)
  rcases le_or_gt r (2 * T.p) with hr2 | hr2
  · have e : T.S r = T.swap.S ((2 * T.p - r : ℕ) : ℂ) := by
      rw [swap_S, Nat.cast_sub hr2]; push_cast; ring_nf
    rw [e, T.swap.S_eq_degCells_of_le (by simp only [swap_p]; omega)]
    refine iSup₂_le fun sk hsk => ?_
    rcases le_or_gt (sk.1 + sk.2) T.p with hle | hgt
    · rw [T.swap_cell (by omega) (by omega)]
      refine (T.cell_le_degCells sk.1 _).trans (le_of_eq ?_)
      congr 1
      omega
    · rw [T.swap.cell_eq_bot (by simpa using hgt)]; exact bot_le
  · rw [T.S_eq_bot fun t h => by
      have := congrArg Complex.re h
      simp only [Complex.natCast_re] at this
      have : r = (t : ℕ) := by exact_mod_cast this
      omega]
    exact bot_le

/-- **The cells span `V`**. -/
theorem iSup_cell [FiniteDimensional ℂ V] : ⨆ sk : ℕ × ℕ, T.cell sk.1 sk.2 = ⊤ := by
  rw [eq_top_iff, ← T.iSup_eigenspace]
  refine iSup_le fun r => ?_
  change T.S ((r : ℕ) : ℂ) ≤ _
  rw [T.S_eq_degCells]
  exact iSup₂_le fun sk _ => le_iSup (fun sk : ℕ × ℕ => T.cell sk.1 sk.2) sk

/-- **[BDeSELS14, Lemma 4]**: `ker P = ⊕_{r ≤ p} S^r_r`. -/
theorem ker_P_eq [FiniteDimensional ℂ V] :
    LinearMap.ker T.P = ⨆ s : Fin (T.p + 1), T.cell s 0 := by
  refine le_antisymm ?_ (iSup_le fun s x hx => T.P_eq_zero_of_mem_cell_zero hx)
  intro x hx
  set U := ⨆ s : Fin (T.p + 1), T.cell s 0
  set W := ⨆ sk : ℕ × ℕ, T.cell sk.1 (sk.2 + 1)
  have hUW : U ⊔ W = ⊤ := by
    rw [eq_top_iff, ← T.iSup_cell]
    refine iSup_le fun ⟨s, k⟩ => ?_
    rcases k with _ | k
    · rcases le_or_gt s T.p with hs | hs
      · exact le_sup_of_le_left (le_iSup_of_le (⟨s, by omega⟩ : Fin (T.p + 1)) le_rfl)
      · rw [T.cell_eq_bot (by omega)]; exact bot_le
    · exact le_sup_of_le_right (le_iSup_of_le (s, k) le_rfl)
  have hW : W ≤ LinearMap.range T.Q :=
    iSup_le fun sk => by rw [← T.map_Q_cell]; exact LinearMap.map_le_range
  have hU : U ≤ LinearMap.ker T.P := iSup_le fun s y hy => T.P_eq_zero_of_mem_cell_zero hy
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hUW ▸ Submodule.mem_top : x ∈ U ⊔ W)
  have hPu : T.P u = 0 := hU hu
  have hPw : T.P w = 0 := by
    rw [LinearMap.mem_ker, map_add, hPu, zero_add] at hx; exact hx
  obtain ⟨z, rfl⟩ := hW hw
  have : T.Q z = 0 := T.form_self_eq_zero _ (by rw [T.form_Q, hPw, map_zero])
  rw [this, add_zero]
  exact hu

/-- **[BDeSELS14, Lemma 4]**, mirrored: `ker Q = ⊕_{r ≤ p} S^{2p−r}_r`. -/
theorem ker_Q_eq [FiniteDimensional ℂ V] :
    LinearMap.ker T.Q = ⨆ s : Fin (T.p + 1), T.cell s (T.p - s) := by
  have := T.swap.ker_P_eq
  simp only [swap_P, swap_p] at this
  rw [this]
  exact iSup_congr fun s => by rw [T.swap_cell (by omega) (by omega), Nat.sub_zero]

/-! ## Corollary 2: the dimensions of the cells -/

private theorem finrank_map_of_injOn (f : Module.End ℂ V)
    (W : Submodule ℂ V) (h : ∀ x ∈ W, f x = 0 → x = 0) : finrank ℂ (W.map f) = finrank ℂ W := by
  have hinj : Function.Injective (f.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
    exact (Submodule.mem_bot ℂ).2 (Subtype.ext (h x x.2 hx))
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm

/-- `dim S^{s+2k}_s = dim S^s_s` for `s + k ≤ p`. -/
theorem finrank_cell {s k : ℕ} (hk : s + k ≤ T.p) :
    finrank ℂ (T.cell s k) = finrank ℂ (T.cell s 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← T.map_Q_cell, finrank_map_of_injOn _ _ fun x hx h => T.Q_injOn (by omega) hx h,
      ih (by omega)]

/-- **[BDeSELS14, Corollary 2 (i)]**: `dim S^{s+2k}_s = dim Sˢ − dim Sˢ⁻²` for `s + k ≤ p`. -/
theorem finrank_cell_eq [FiniteDimensional ℂ V] {s k : ℕ} (hk : s + k ≤ T.p) :
    finrank ℂ (T.cell s k) + finrank ℂ (T.S ((s : ℂ) - 2)) = finrank ℂ (T.S s) := by
  rw [T.finrank_cell hk, cell_zero]
  obtain ⟨h1, h2, -⟩ := T.proposition_7 (r := s) (by omega)
  have hinj : finrank ℂ ((T.S ((s : ℂ) - 2)).map T.Q) = finrank ℂ (T.S ((s : ℂ) - 2)) := by
    refine finrank_map_of_injOn _ _ fun x hx hQ => ?_
    rcases lt_or_ge s 2 with hs | hs
    · rw [T.S_sub_two_eq_bot hs] at hx; exact (Submodule.mem_bot ℂ).1 hx
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
      rw [show ((2 + m : ℕ) : ℂ) - 2 = (m : ℂ) by push_cast; ring] at hx
      exact T.eq_zero_of_Q_eq_zero (by omega) hx hQ
  have e := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker T.P ⊓ T.S s)
    ((T.S ((s : ℂ) - 2)).map T.Q)
  rw [h1, h2, finrank_bot, add_zero, hinj] at e
  omega

/-- **[BDeSELS14, Corollary 2 (ii)]**: `dim S^{2p−s−2k}_s = dim S^{s+2k}_s` for `s + k ≤ p`. -/
theorem finrank_cell_symm {s k : ℕ} (hk : s + k ≤ T.p) :
    finrank ℂ (T.cell s (T.p - s - k)) = finrank ℂ (T.cell s k) := by
  rw [T.finrank_cell (by omega), T.finrank_cell hk]

end GradedSlTwo

end ClassicalAnalysis

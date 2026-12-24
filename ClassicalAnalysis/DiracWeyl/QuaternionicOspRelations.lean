/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicOsp

/-!
# The commutation relations of `osp(4|2)`

[BDeSELS16, §6, pp. 13–16]. In a Dirac–Weyl system `S` on `ℝ^{4p}` (complex dimension `p + p`),
the 17 generators of `osp(4|2) = 𝒢₋₂ ⊕ 𝒢₋₁ ⊕ 𝒢₀ ⊕ 𝒢₁ ⊕ 𝒢₂`: `|z|²`; `z, z†, z^J, z^{†J}`; the
Cartan elements `H₁ = E_z + E_z† + 2p`, `H₂ = E_z − E_z†`, `H₃ = p − β` with `𝓔, 𝓔†, P, Q`;
`∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}`; `Δ`. The commutators of the table of pp. 14–15, all as printed:

* within `𝒢₀` (`osp_even_relations`), between `𝒢₀` and `𝒢₁` (`osp_even_odd_dirac_relations`),
  between `𝒢₀` and `𝒢₋₁` (`osp_even_odd_var_relations`), between `𝒢₀` and `𝒢_{±2}`
  (`osp_even_laplacian_relations`), between the odd generators and `Δ`, `|z|²`
  (`osp_odd_quadratic_relations`), and `[Δ, |z|²] = 4(E_z + E_z† + 2p)` (`osp_laplacian_normSq`);
  one theorem `<A>_comm_<B>` per entry (`ospH1`, `ospH2`, `ospH3` for `H₁`, `H₂`, `H₃`);
* the anticommutators of the eight odd generators are in `QuaternionicTwistedVariables.lean`,
  `QuaternionicOsp.lean` and `HermitianDiracWeyl.lean`;
* **Lemma 6**: the `𝔰𝔩(2)`-triples `(H₁, |z|², Δ)`, `(H₂, 𝓔, 𝓔†)`, `(H₃, P, Q)` mutually commute
  (`osp_triples_commute`);
* **Proposition 6**: `𝓔F`, `𝓔†F`, `PF`, `QF` are quaternionic monogenic with `F`
  (`IsQuaternionicMonogenic.sympE`, `.sympEDagger`, `.sympP`, `.sympQ`).

The proofs go through the graded Jacobi identities from the odd anticommutators, the brackets of
`P`, `Q` with `z, z†, ∂_z, ∂_z†` (computed on the Witt basis) and those of `E_z`, `E_z†`, `β`;
the twisted operators are `z^J = [Q, z]`, `z^{†J} = −[P, z†]`, `∂_z^J = −[P, ∂_z]`,
`∂_z^{†J} = [Q, ∂_z†]` (`sympQ_comm_hz`, ...).

**Signs.** The library's Witt basis is the negative of the paper's, so the odd generators are the
negatives of the paper's; every relation is quadratic in them or linear on both sides, so all hold
as printed. The `𝓔†` of the table is the library's `sympEDagger`, `{∂_z, z^{†J}}` (p. 15); the
display of `𝓔†` on p. 13, `∑ₖ z̄_{2k−1}∂_{z_{2k}} − z̄_{2k}∂_{z_{2k−1}}`, is its negative, the
misprint of [BDeSELS15, p. 4] (`sympEDagger_printed_eq`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

/-! ## Graded Jacobi identities -/

section Jacobi

variable {R : Type*} [Ring R]

/-- `[X, [Y, A]] = [[X, Y], A] + [Y, [X, A]]`. -/
private theorem jac_even {X Y A T a b : R} (hT : Y * A - A * Y = T) (hXY : X * Y - Y * X = a)
    (hXA : X * A - A * X = b) : X * T - T * X = a * A - A * a + (Y * b - b * Y) := by
  subst hT hXY hXA; noncomm_ring

/-- `[X, {A, B}] = {[X, A], B} + {A, [X, B]}`. -/
private theorem jac_mixed {X A B T a b : R} (hT : A * B + B * A = T) (hXA : X * A - A * X = a)
    (hXB : X * B - B * X = b) : X * T - T * X = a * B + B * a + (A * b + b * A) := by
  subst hT hXA hXB; noncomm_ring

/-- `[{A, B}, C] = [A, {B, C}] + [B, {A, C}]`. -/
private theorem jac_odd {A B C T a b : R} (hT : A * B + B * A = T) (hBC : B * C + C * B = a)
    (hAC : A * C + C * A = b) : T * C - C * T = A * a - a * A + (B * b - b * B) := by
  subst hT hBC hAC; noncomm_ring

/-- `[{A, B}, C] = −([A, {B, C}] + [B, {A, C}])` for `{A, B} = −T`. -/
private theorem jac_odd_neg {A B C T a b : R} (hT : A * B + B * A = -T) (hBC : B * C + C * B = a)
    (hAC : A * C + C * A = b) : T * C - C * T = -(A * a - a * A + (B * b - b * B)) := by
  rw [← neg_neg T, ← hT]; subst hBC hAC; noncomm_ring

/-- `[X, [Y, A]]` for `[Y, A] = −T`. -/
private theorem jac_even_neg {X Y A T a b : R} (hT : Y * A - A * Y = -T)
    (hXY : X * Y - Y * X = a) (hXA : X * A - A * X = b) :
    X * T - T * X = -(a * A - A * a + (Y * b - b * Y)) := by
  rw [← neg_neg T, ← hT]; subst hXY hXA; noncomm_ring

end Jacobi

/-- Distribute, rewrite with the given rules, and close the linear goal. -/
local syntax "osp_close" " [" term,* "]" : tactic

macro_rules
  | `(tactic| osp_close [$hs,*]) =>
    `(tactic| (simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_zero, zero_mul,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, $[$hs:term],*] <;> module))

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p)))

/-! ## Commuting with the Witt basis -/

omit [Algebra ℝ R] in
/-- `P` commutes with every element commuting with the `𝔣ⱼ`. -/
theorem commute_sympP {a : R} (h : ∀ k, Commute (S.witt k) a) :
    Commute S.wittPair.sympP a :=
  Commute.sum_left _ _ _ fun _ _ => (h _).mul_left (h _)

omit [Algebra ℝ R] in
/-- `Q` commutes with every element commuting with the `𝔣ⱼ†`. -/
theorem commute_sympQ {a : R} (h : ∀ k, Commute (S.wittDagger k) a) :
    Commute S.wittPair.sympQ a :=
  Commute.sum_left _ _ _ fun _ _ => (h _).mul_left (h _)

omit [Algebra ℝ R] in
/-- `β` commutes with every element commuting with the `𝔣ⱼ` and the `𝔣ⱼ†`. -/
theorem commute_spinEuler {a : R} (h : ∀ k, Commute (S.witt k) a)
    (h' : ∀ k, Commute (S.wittDagger k) a) : Commute S.spinEuler a :=
  Commute.sum_left _ _ _ fun _ _ => (h' _).mul_left (h _)

omit [Algebra ℝ R] in
private theorem witt_commute_hEuler (k : Fin (p + p)) : Commute (S.witt k) S.hEuler :=
  Commute.sum_right _ _ _ fun j _ =>
    Commute.mul_right (S.witt_commute_zCoord k j) (S.witt_commute_dz k j)

omit [Algebra ℝ R] in
private theorem wittDagger_commute_hEuler (k : Fin (p + p)) :
    Commute (S.wittDagger k) S.hEuler :=
  Commute.sum_right _ _ _ fun j _ =>
    Commute.mul_right (S.wittDagger_commute_zCoord k j) (S.wittDagger_commute_dz k j)

omit [Algebra ℝ R] in
private theorem witt_commute_hEulerDagger (k : Fin (p + p)) :
    Commute (S.witt k) S.hEulerDagger :=
  Commute.sum_right _ _ _ fun j _ =>
    Commute.mul_right (S.witt_commute_zcCoord k j) (S.witt_commute_dzc k j)

omit [Algebra ℝ R] in
private theorem wittDagger_commute_hEulerDagger (k : Fin (p + p)) :
    Commute (S.wittDagger k) S.hEulerDagger :=
  Commute.sum_right _ _ _ fun j _ =>
    Commute.mul_right (S.wittDagger_commute_zcCoord k j) (S.wittDagger_commute_dzc k j)

omit [Algebra ℝ R] in
/-- `𝔣ₖ` commutes with `𝓔`. -/
theorem witt_commute_sympE (k : Fin (p + p)) : Commute (S.witt k) S.sympE :=
  Commute.sum_right _ _ _ fun _ _ =>
    (Commute.mul_right (S.witt_commute_zCoord k _) (S.witt_commute_dzc k _)).sub_right
      (Commute.mul_right (S.witt_commute_zCoord k _) (S.witt_commute_dzc k _))

omit [Algebra ℝ R] in
/-- `𝔣ₖ†` commutes with `𝓔`. -/
theorem wittDagger_commute_sympE (k : Fin (p + p)) : Commute (S.wittDagger k) S.sympE :=
  Commute.sum_right _ _ _ fun _ _ =>
    (Commute.mul_right (S.wittDagger_commute_zCoord k _) (S.wittDagger_commute_dzc k _)).sub_right
      (Commute.mul_right (S.wittDagger_commute_zCoord k _) (S.wittDagger_commute_dzc k _))

omit [Algebra ℝ R] in
/-- `𝔣ₖ` commutes with `𝓔†`. -/
theorem witt_commute_sympEDagger (k : Fin (p + p)) :
    Commute (S.witt k) S.sympEDagger :=
  Commute.sum_right _ _ _ fun _ _ =>
    (Commute.mul_right (S.witt_commute_zcCoord k _) (S.witt_commute_dz k _)).sub_right
      (Commute.mul_right (S.witt_commute_zcCoord k _) (S.witt_commute_dz k _))

omit [Algebra ℝ R] in
/-- `𝔣ₖ†` commutes with `𝓔†`. -/
theorem wittDagger_commute_sympEDagger (k : Fin (p + p)) :
    Commute (S.wittDagger k) S.sympEDagger :=
  Commute.sum_right _ _ _ fun _ _ =>
    (Commute.mul_right (S.wittDagger_commute_zcCoord k _) (S.wittDagger_commute_dz k _)).sub_right
      (Commute.mul_right (S.wittDagger_commute_zcCoord k _) (S.wittDagger_commute_dz k _))

omit [Algebra ℝ R] in
/-- `𝔣ₖ` commutes with `|z|²`. -/
theorem witt_commute_hNormSq (k : Fin (p + p)) : Commute (S.witt k) S.hNormSq :=
  Commute.sum_right _ _ _ fun j _ =>
    Commute.mul_right (S.witt_commute_zCoord k j) (S.witt_commute_zcCoord k j)

omit [Algebra ℝ R] in
/-- `𝔣ₖ†` commutes with `|z|²`. -/
theorem wittDagger_commute_hNormSq (k : Fin (p + p)) :
    Commute (S.wittDagger k) S.hNormSq :=
  Commute.sum_right _ _ _ fun j _ =>
    Commute.mul_right (S.wittDagger_commute_zCoord k j) (S.wittDagger_commute_zcCoord k j)

/-! ## `P`, `Q` against the odd operators -/

omit [Algebra ℝ R] [Algebra ℂ R] in
/-- `[X, ∑ aⱼcⱼ] = ∑ dⱼcⱼ` when `[X, aⱼ] = dⱼ` and `X` commutes with the `cⱼ`. -/
private theorem bracket_sum {ι : Type*} [Fintype ι] {X : R} (a c d : ι → R)
    (ha : ∀ j, X * a j = a j * X + d j) (hc : ∀ j, Commute X (c j)) :
    X * ∑ j, a j * c j - (∑ j, a j * c j) * X = ∑ j, d j * c j := by
  simp only [mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ha, add_mul, mul_assoc (a j), (hc j).eq]
  noncomm_ring

omit [Algebra ℝ R] in
private theorem sympP_commute_witt (k : Fin (p + p)) : Commute S.wittPair.sympP (S.witt k) :=
  S.wittPair.sympP_commute_f k

omit [Algebra ℝ R] in
private theorem sympQ_commute_wittDagger (k : Fin (p + p)) :
    Commute S.wittPair.sympQ (S.wittDagger k) :=
  S.wittPair.sympQ_commute_fp k

/-- **[BDeSELS16, p. 14]**: `[P, z†] = −z^{†J}`. -/
theorem sympP_comm_hzDagger :
    S.wittPair.sympP * S.hzDagger - S.hzDagger * S.wittPair.sympP =
      -S.twistHzDagger (twistJ p) := by
  rw [hzDagger, bracket_sum S.wittDagger _ _ (fun j => S.wittPair.sympP_mul_fp j)
    (fun j => S.commute_sympP fun k => S.witt_commute_zcCoord k j), twistHzDagger_twistJ,
    ← sum_neg_distrib, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [GrassmannDualPair.sympPComm_castAdd, GrassmannDualPair.sympPComm_natAdd, wittPair_f]
  noncomm_ring

/-- **[BDeSELS16, p. 14]**: `[P, ∂_z] = −∂_z^J`. -/
theorem sympP_comm_hDirac :
    S.wittPair.sympP * S.hDirac - S.hDirac * S.wittPair.sympP =
      -S.twistHDirac (twistJ p) := by
  rw [hDirac, bracket_sum S.wittDagger _ _ (fun j => S.wittPair.sympP_mul_fp j)
    (fun j => S.commute_sympP fun k => S.witt_commute_dz k j), twistHDirac_twistJ,
    ← sum_neg_distrib, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [GrassmannDualPair.sympPComm_castAdd, GrassmannDualPair.sympPComm_natAdd, wittPair_f]
  noncomm_ring

/-- **[BDeSELS16, p. 15]**: `[Q, z] = z^J`. -/
theorem sympQ_comm_hz :
    S.wittPair.sympQ * S.hz - S.hz * S.wittPair.sympQ = S.twistHz (twistJ p) := by
  rw [hz, bracket_sum S.witt _ _ (fun j => S.wittPair.sympQ_mul_f j)
    (fun j => S.commute_sympQ fun k => S.wittDagger_commute_zCoord k j), twistHz_twistJ,
    Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [GrassmannDualPair.sympQComm_castAdd, GrassmannDualPair.sympQComm_natAdd, wittPair_fp]
  noncomm_ring

/-- **[BDeSELS16, p. 14]**: `[Q, ∂_z†] = ∂_z^{†J}`. -/
theorem sympQ_comm_hDiracDagger :
    S.wittPair.sympQ * S.hDiracDagger - S.hDiracDagger * S.wittPair.sympQ =
      S.twistHDiracDagger (twistJ p) := by
  rw [hDiracDagger, bracket_sum S.witt _ _ (fun j => S.wittPair.sympQ_mul_f j)
    (fun j => S.commute_sympQ fun k => S.wittDagger_commute_dzc k j), twistHDiracDagger_twistJ,
    Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [GrassmannDualPair.sympQComm_castAdd, GrassmannDualPair.sympQComm_natAdd, wittPair_fp]
  noncomm_ring


omit [Algebra ℝ R] [Algebra ℂ R] in
private theorem commute_of_comm {a b : R} (h : a * b - b * a = 0) : Commute a b :=
  sub_eq_zero.mp h

omit [Algebra ℝ R] [Algebra ℂ R] in
private theorem comm_of_commute {a b : R} (h : Commute a b) : a * b - b * a = 0 :=
  sub_eq_zero.mpr h.eq

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[P, z] = 0`. -/
theorem sympP_comm_hz : S.wittPair.sympP * S.hz - S.hz * S.wittPair.sympP = 0 :=
  comm_of_commute <| Commute.sum_right _ _ _ fun j _ =>
    (S.sympP_commute_witt j).mul_right (S.commute_sympP fun k => S.witt_commute_zCoord k j)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[P, ∂_z†] = 0`. -/
theorem sympP_comm_hDiracDagger :
    S.wittPair.sympP * S.hDiracDagger - S.hDiracDagger * S.wittPair.sympP = 0 :=
  comm_of_commute <| Commute.sum_right _ _ _ fun j _ =>
    (S.sympP_commute_witt j).mul_right (S.commute_sympP fun k => S.witt_commute_dzc k j)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[Q, z†] = 0`. -/
theorem sympQ_comm_hzDagger :
    S.wittPair.sympQ * S.hzDagger - S.hzDagger * S.wittPair.sympQ = 0 :=
  comm_of_commute <| Commute.sum_right _ _ _ fun j _ =>
    (S.sympQ_commute_wittDagger j).mul_right
      (S.commute_sympQ fun k => S.wittDagger_commute_zcCoord k j)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[Q, ∂_z] = 0`. -/
theorem sympQ_comm_hDirac : S.wittPair.sympQ * S.hDirac - S.hDirac * S.wittPair.sympQ = 0 :=
  comm_of_commute <| Commute.sum_right _ _ _ fun j _ =>
    (S.sympQ_commute_wittDagger j).mul_right
      (S.commute_sympQ fun k => S.wittDagger_commute_dz k j)

/-- **[BDeSELS16, p. 15]**: `[P, z^{†J}] = 0`. -/
theorem sympP_comm_twistHzDagger :
    S.wittPair.sympP * S.twistHzDagger (twistJ p) -
      S.twistHzDagger (twistJ p) * S.wittPair.sympP = 0 := by
  rw [twistHzDagger_twistJ]
  exact comm_of_commute <| Commute.sum_right _ _ _ fun _ _ =>
    ((S.sympP_commute_witt _).mul_right
      (S.commute_sympP fun k => S.witt_commute_zcCoord k _)).sub_right
      ((S.sympP_commute_witt _).mul_right (S.commute_sympP fun k => S.witt_commute_zcCoord k _))

/-- **[BDeSELS16, p. 14]**: `[P, ∂_z^J] = 0`. -/
theorem sympP_comm_twistHDirac :
    S.wittPair.sympP * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.wittPair.sympP =
      0 := by
  rw [twistHDirac_twistJ]
  exact comm_of_commute <| Commute.sum_right _ _ _ fun _ _ =>
    ((S.sympP_commute_witt _).mul_right
      (S.commute_sympP fun k => S.witt_commute_dz k _)).sub_right
      ((S.sympP_commute_witt _).mul_right (S.commute_sympP fun k => S.witt_commute_dz k _))

/-- **[BDeSELS16, p. 15]**: `[Q, z^J] = 0`. -/
theorem sympQ_comm_twistHz :
    S.wittPair.sympQ * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.wittPair.sympQ = 0 := by
  rw [twistHz_twistJ]
  exact comm_of_commute <| Commute.sum_right _ _ _ fun _ _ =>
    ((S.sympQ_commute_wittDagger _).mul_right
      (S.commute_sympQ fun k => S.wittDagger_commute_zCoord k _)).sub_right
      ((S.sympQ_commute_wittDagger _).mul_right
        (S.commute_sympQ fun k => S.wittDagger_commute_zCoord k _))

/-- **[BDeSELS16, p. 14]**: `[Q, ∂_z^{†J}] = 0`. -/
theorem sympQ_comm_twistHDiracDagger :
    S.wittPair.sympQ * S.twistHDiracDagger (twistJ p) -
      S.twistHDiracDagger (twistJ p) * S.wittPair.sympQ = 0 := by
  rw [twistHDiracDagger_twistJ]
  exact comm_of_commute <| Commute.sum_right _ _ _ fun _ _ =>
    ((S.sympQ_commute_wittDagger _).mul_right
      (S.commute_sympQ fun k => S.wittDagger_commute_dzc k _)).sub_right
      ((S.sympQ_commute_wittDagger _).mul_right
        (S.commute_sympQ fun k => S.wittDagger_commute_dzc k _))

omit [Algebra ℝ R] in
private theorem sympQ_comm_sympP :
    S.wittPair.sympQ * S.wittPair.sympP - S.wittPair.sympP * S.wittPair.sympQ =
      -((p : ℂ) • (1 : R) - S.spinEuler) := by
  rw [← S.wittPair_sympP_comm_sympQ]; noncomm_ring

omit [Algebra ℝ R] in
private theorem spinEuler_comm_sympP :
    S.spinEuler * S.wittPair.sympP - S.wittPair.sympP * S.spinEuler =
      (-2 : ℂ) • S.wittPair.sympP := by
  have h : S.wittPair.sympP * S.spinEuler - S.spinEuler * S.wittPair.sympP =
      (2 : ℂ) • S.wittPair.sympP := S.wittPair.sympP_comm_spinEuler
  rw [← neg_sub, h, neg_smul]

omit [Algebra ℝ R] in
/-- `[β, Q] = 2Q`. -/
theorem spinEuler_comm_sympQ :
    S.spinEuler * S.wittPair.sympQ - S.wittPair.sympQ * S.spinEuler =
      (2 : ℂ) • S.wittPair.sympQ := by
  have h : S.wittPair.sympQ * S.spinEuler - S.spinEuler * S.wittPair.sympQ =
      (-2 : ℂ) • S.wittPair.sympQ := S.wittPair.sympQ_comm_spinEuler
  rw [← neg_sub, h, neg_smul, neg_neg]

/-- **[BDeSELS16, p. 15]**: `[P, z^J] = z`. -/
theorem sympP_comm_twistHz :
    S.wittPair.sympP * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.wittPair.sympP = S.hz := by
  rw [jac_even S.sympQ_comm_hz S.wittPair_sympP_comm_sympQ S.sympP_comm_hz]
  osp_close [S.spinEuler_mul_hz]

/-- **[BDeSELS16, p. 14]**: `[P, ∂_z^{†J}] = ∂_z†`. -/
theorem sympP_comm_twistHDiracDagger :
    S.wittPair.sympP * S.twistHDiracDagger (twistJ p) -
      S.twistHDiracDagger (twistJ p) * S.wittPair.sympP = S.hDiracDagger := by
  rw [jac_even S.sympQ_comm_hDiracDagger S.wittPair_sympP_comm_sympQ S.sympP_comm_hDiracDagger]
  osp_close [S.spinEuler_mul_hDiracDagger]

/-- **[BDeSELS16, p. 15]**: `[Q, z^{†J}] = −z†`. -/
theorem sympQ_comm_twistHzDagger :
    S.wittPair.sympQ * S.twistHzDagger (twistJ p) -
      S.twistHzDagger (twistJ p) * S.wittPair.sympQ = -S.hzDagger := by
  rw [jac_even_neg S.sympP_comm_hzDagger S.sympQ_comm_sympP S.sympQ_comm_hzDagger]
  osp_close [S.spinEuler_mul_hzDagger]

/-- **[BDeSELS16, p. 14]**: `[Q, ∂_z^J] = −∂_z`. -/
theorem sympQ_comm_twistHDirac :
    S.wittPair.sympQ * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.wittPair.sympQ =
      -S.hDirac := by
  rw [jac_even_neg S.sympP_comm_hDirac S.sympQ_comm_sympP S.sympQ_comm_hDirac]
  osp_close [S.spinEuler_mul_hDirac]

/-! ## `E_z`, `E_z†`, `β` against the odd operators -/

omit [Algebra ℝ R] in
private theorem hEuler_comm_sympP :
    S.hEuler * S.wittPair.sympP - S.wittPair.sympP * S.hEuler = 0 :=
  comm_of_commute (S.commute_sympP S.witt_commute_hEuler).symm

omit [Algebra ℝ R] in
/-- `[E_z, Q] = 0`. -/
theorem hEuler_comm_sympQ :
    S.hEuler * S.wittPair.sympQ - S.wittPair.sympQ * S.hEuler = 0 :=
  comm_of_commute (S.commute_sympQ S.wittDagger_commute_hEuler).symm

omit [Algebra ℝ R] in
private theorem hEulerDagger_comm_sympP :
    S.hEulerDagger * S.wittPair.sympP - S.wittPair.sympP * S.hEulerDagger = 0 :=
  comm_of_commute (S.commute_sympP S.witt_commute_hEulerDagger).symm

omit [Algebra ℝ R] in
/-- `[E_z†, Q] = 0`. -/
theorem hEulerDagger_comm_sympQ :
    S.hEulerDagger * S.wittPair.sympQ - S.wittPair.sympQ * S.hEulerDagger = 0 :=
  comm_of_commute (S.commute_sympQ S.wittDagger_commute_hEulerDagger).symm

omit [Algebra ℝ R] in
/-- `[E_z, z] = z`. -/
theorem hEuler_comm_hz : S.hEuler * S.hz - S.hz * S.hEuler = S.hz := by
  rw [S.hEuler_mul_hz]; abel

omit [Algebra ℝ R] in
/-- `[E_z, z†] = 0`. -/
theorem hEuler_comm_hzDagger : S.hEuler * S.hzDagger - S.hzDagger * S.hEuler = 0 := by
  rw [S.hEuler_mul_hzDagger, sub_self]

omit [Algebra ℝ R] in
private theorem hEuler_comm_hDirac : S.hEuler * S.hDirac - S.hDirac * S.hEuler = -S.hDirac := by
  rw [S.hDirac_mul_hEuler]; abel

omit [Algebra ℝ R] in
private theorem hEuler_comm_hDiracDagger :
    S.hEuler * S.hDiracDagger - S.hDiracDagger * S.hEuler = 0 := by
  rw [S.hDiracDagger_mul_hEuler, sub_self]

omit [Algebra ℝ R] in
/-- `[E_z†, z] = 0`. -/
theorem hEulerDagger_comm_hz : S.hEulerDagger * S.hz - S.hz * S.hEulerDagger = 0 := by
  rw [S.hEulerDagger_mul_hz, sub_self]

omit [Algebra ℝ R] in
/-- `[E_z†, z†] = z†`. -/
theorem hEulerDagger_comm_hzDagger :
    S.hEulerDagger * S.hzDagger - S.hzDagger * S.hEulerDagger = S.hzDagger := by
  rw [S.hEulerDagger_mul_hzDagger]; abel

omit [Algebra ℝ R] in
private theorem hEulerDagger_comm_hDirac :
    S.hEulerDagger * S.hDirac - S.hDirac * S.hEulerDagger = 0 := by
  rw [S.hDirac_mul_hEulerDagger, sub_self]

omit [Algebra ℝ R] in
private theorem hEulerDagger_comm_hDiracDagger :
    S.hEulerDagger * S.hDiracDagger - S.hDiracDagger * S.hEulerDagger = -S.hDiracDagger := by
  rw [S.hDiracDagger_mul_hEulerDagger]; abel

omit [Algebra ℝ R] in
/-- `[β, z] = −z`. -/
theorem spinEuler_comm_hz : S.spinEuler * S.hz - S.hz * S.spinEuler = -S.hz := by
  rw [S.spinEuler_mul_hz]; abel

omit [Algebra ℝ R] in
/-- `[β, z†] = z†`. -/
theorem spinEuler_comm_hzDagger :
    S.spinEuler * S.hzDagger - S.hzDagger * S.spinEuler = S.hzDagger := by
  rw [S.spinEuler_mul_hzDagger]; abel

omit [Algebra ℝ R] in
private theorem spinEuler_comm_hDirac :
    S.spinEuler * S.hDirac - S.hDirac * S.spinEuler = S.hDirac := by
  rw [S.spinEuler_mul_hDirac]; abel

omit [Algebra ℝ R] in
private theorem spinEuler_comm_hDiracDagger :
    S.spinEuler * S.hDiracDagger - S.hDiracDagger * S.spinEuler = -S.hDiracDagger := by
  rw [S.spinEuler_mul_hDiracDagger]; abel

/-- `[E_z, z^J] = z^J`. -/
theorem hEuler_comm_twistHz :
    S.hEuler * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.hEuler = S.twistHz (twistJ p) := by
  rw [jac_even S.sympQ_comm_hz S.hEuler_comm_sympQ S.hEuler_comm_hz, ← S.sympQ_comm_hz]
  noncomm_ring

/-- `[E_z, z^{†J}] = 0`. -/
theorem hEuler_comm_twistHzDagger :
    S.hEuler * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.hEuler = 0 := by
  rw [jac_even_neg S.sympP_comm_hzDagger S.hEuler_comm_sympP S.hEuler_comm_hzDagger]
  noncomm_ring

/-- `[E_z, ∂_z^J] = −∂_z^J`. -/
theorem hEuler_comm_twistHDirac :
    S.hEuler * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.hEuler =
      -S.twistHDirac (twistJ p) := by
  rw [jac_even_neg S.sympP_comm_hDirac S.hEuler_comm_sympP S.hEuler_comm_hDirac,
    ← S.sympP_comm_hDirac]
  noncomm_ring

/-- `[E_z, ∂_z^{†J}] = 0`. -/
theorem hEuler_comm_twistHDiracDagger :
    S.hEuler * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) * S.hEuler = 0 := by
  rw [jac_even S.sympQ_comm_hDiracDagger S.hEuler_comm_sympQ S.hEuler_comm_hDiracDagger]
  noncomm_ring

/-- `[E_z†, z^J] = 0`. -/
theorem hEulerDagger_comm_twistHz :
    S.hEulerDagger * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.hEulerDagger = 0 := by
  rw [jac_even S.sympQ_comm_hz S.hEulerDagger_comm_sympQ S.hEulerDagger_comm_hz]
  noncomm_ring

/-- `[E_z†, z^{†J}] = z^{†J}`. -/
theorem hEulerDagger_comm_twistHzDagger :
    S.hEulerDagger * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.hEulerDagger =
      S.twistHzDagger (twistJ p) := by
  rw [jac_even_neg S.sympP_comm_hzDagger S.hEulerDagger_comm_sympP S.hEulerDagger_comm_hzDagger,
    ← neg_neg (S.twistHzDagger _), ← S.sympP_comm_hzDagger]
  noncomm_ring

/-- `[E_z†, ∂_z^J] = 0`. -/
theorem hEulerDagger_comm_twistHDirac :
    S.hEulerDagger * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.hEulerDagger = 0 := by
  rw [jac_even_neg S.sympP_comm_hDirac S.hEulerDagger_comm_sympP S.hEulerDagger_comm_hDirac]
  noncomm_ring

/-- `[E_z†, ∂_z^{†J}] = −∂_z^{†J}`. -/
theorem hEulerDagger_comm_twistHDiracDagger :
    S.hEulerDagger * S.twistHDiracDagger (twistJ p) -
      S.twistHDiracDagger (twistJ p) * S.hEulerDagger = -S.twistHDiracDagger (twistJ p) := by
  rw [jac_even S.sympQ_comm_hDiracDagger S.hEulerDagger_comm_sympQ
    S.hEulerDagger_comm_hDiracDagger, ← S.sympQ_comm_hDiracDagger]
  noncomm_ring

/-- `[β, z^J] = z^J`. -/
theorem spinEuler_comm_twistHz :
    S.spinEuler * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.spinEuler =
      S.twistHz (twistJ p) := by
  rw [jac_even S.sympQ_comm_hz S.spinEuler_comm_sympQ S.spinEuler_comm_hz]
  osp_close [eq_add_of_sub_eq' S.sympQ_comm_hz]

/-- `[β, z^{†J}] = −z^{†J}`. -/
theorem spinEuler_comm_twistHzDagger :
    S.spinEuler * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.spinEuler =
      -S.twistHzDagger (twistJ p) := by
  rw [jac_even_neg S.sympP_comm_hzDagger S.spinEuler_comm_sympP S.spinEuler_comm_hzDagger]
  osp_close [eq_add_of_sub_eq' S.sympP_comm_hzDagger]

/-- `[β, ∂_z^J] = −∂_z^J`. -/
theorem spinEuler_comm_twistHDirac :
    S.spinEuler * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.spinEuler =
      -S.twistHDirac (twistJ p) := by
  rw [jac_even_neg S.sympP_comm_hDirac S.spinEuler_comm_sympP S.spinEuler_comm_hDirac]
  osp_close [eq_add_of_sub_eq' S.sympP_comm_hDirac]

/-- `[β, ∂_z^{†J}] = ∂_z^{†J}`. -/
theorem spinEuler_comm_twistHDiracDagger :
    S.spinEuler * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) * S.spinEuler =
      S.twistHDiracDagger (twistJ p) := by
  rw [jac_even S.sympQ_comm_hDiracDagger S.spinEuler_comm_sympQ S.spinEuler_comm_hDiracDagger]
  osp_close [eq_add_of_sub_eq' S.sympQ_comm_hDiracDagger]

/-! ## The Cartan elements `H₁`, `H₂`, `H₃` -/

omit [Algebra ℝ R] in
private theorem comm_H1 {X a b : R} (ha : S.hEuler * X - X * S.hEuler = a)
    (hb : S.hEulerDagger * X - X * S.hEulerDagger = b) :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * X -
      X * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = a + b := by
  rw [← ha, ← hb]; osp_close []

omit [Algebra ℝ R] in
private theorem comm_H2 {X a b : R} (ha : S.hEuler * X - X * S.hEuler = a)
    (hb : S.hEulerDagger * X - X * S.hEulerDagger = b) :
    (S.hEuler - S.hEulerDagger) * X - X * (S.hEuler - S.hEulerDagger) = a - b := by
  rw [← ha, ← hb]; osp_close []

omit [Algebra ℝ R] in
private theorem comm_H3 {X c : R} (h : S.spinEuler * X - X * S.spinEuler = c) :
    ((p : ℂ) • (1 : R) - S.spinEuler) * X - X * ((p : ℂ) • (1 : R) - S.spinEuler) = -c := by
  rw [← h]; osp_close []

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[H₁, ∂_z] = −∂_z`. -/
theorem ospH1_comm_hDirac :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hDirac - S.hDirac *
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = -S.hDirac :=
  (S.comm_H1 S.hEuler_comm_hDirac S.hEulerDagger_comm_hDirac).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[H₂, ∂_z] = −∂_z`. -/
theorem ospH2_comm_hDirac :
    (S.hEuler - S.hEulerDagger) * S.hDirac - S.hDirac * (S.hEuler - S.hEulerDagger) = -S.hDirac :=
  (S.comm_H2 S.hEuler_comm_hDirac S.hEulerDagger_comm_hDirac).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[H₃, ∂_z] = −∂_z`. -/
theorem ospH3_comm_hDirac :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.hDirac - S.hDirac * ((p : ℂ) • (1 : R) - S.spinEuler) =
      -S.hDirac :=
  (S.comm_H3 S.spinEuler_comm_hDirac).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[H₁, ∂_z†] = −∂_z†`. -/
theorem ospH1_comm_hDiracDagger :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hDiracDagger - S.hDiracDagger *
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = -S.hDiracDagger :=
  (S.comm_H1 S.hEuler_comm_hDiracDagger S.hEulerDagger_comm_hDiracDagger).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[H₂, ∂_z†] = ∂_z†`. -/
theorem ospH2_comm_hDiracDagger :
    (S.hEuler - S.hEulerDagger) * S.hDiracDagger - S.hDiracDagger * (S.hEuler - S.hEulerDagger) =
      S.hDiracDagger :=
  (S.comm_H2 S.hEuler_comm_hDiracDagger S.hEulerDagger_comm_hDiracDagger).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[H₃, ∂_z†] = ∂_z†`. -/
theorem ospH3_comm_hDiracDagger :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.hDiracDagger - S.hDiracDagger *
      ((p : ℂ) • (1 : R) - S.spinEuler) = S.hDiracDagger :=
  (S.comm_H3 S.spinEuler_comm_hDiracDagger).trans (by abel)

/-- **[BDeSELS16, p. 14]**: `[H₁, ∂_z^J] = −∂_z^J`. -/
theorem ospH1_comm_twistHDirac :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHDirac (twistJ p) -
      S.twistHDirac (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
      -S.twistHDirac (twistJ p) :=
  (S.comm_H1 S.hEuler_comm_twistHDirac S.hEulerDagger_comm_twistHDirac).trans (by abel)

/-- **[BDeSELS16, p. 14]**: `[H₂, ∂_z^J] = −∂_z^J`. -/
theorem ospH2_comm_twistHDirac :
    (S.hEuler - S.hEulerDagger) * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) *
      (S.hEuler - S.hEulerDagger) = -S.twistHDirac (twistJ p) :=
  (S.comm_H2 S.hEuler_comm_twistHDirac S.hEulerDagger_comm_twistHDirac).trans (by abel)

/-- **[BDeSELS16, p. 14]**: `[H₃, ∂_z^J] = ∂_z^J`. -/
theorem ospH3_comm_twistHDirac :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) *
      ((p : ℂ) • (1 : R) - S.spinEuler) = S.twistHDirac (twistJ p) :=
  (S.comm_H3 S.spinEuler_comm_twistHDirac).trans (by abel)

/-- **[BDeSELS16, p. 14]**: `[H₁, ∂_z^{†J}] = −∂_z^{†J}`. -/
theorem ospH1_comm_twistHDiracDagger :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHDiracDagger (twistJ p) -
      S.twistHDiracDagger (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
      -S.twistHDiracDagger (twistJ p) :=
  (S.comm_H1 S.hEuler_comm_twistHDiracDagger S.hEulerDagger_comm_twistHDiracDagger).trans (by abel)

/-- **[BDeSELS16, p. 14]**: `[H₂, ∂_z^{†J}] = ∂_z^{†J}`. -/
theorem ospH2_comm_twistHDiracDagger :
    (S.hEuler - S.hEulerDagger) * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) *
      (S.hEuler - S.hEulerDagger) = S.twistHDiracDagger (twistJ p) :=
  (S.comm_H2 S.hEuler_comm_twistHDiracDagger S.hEulerDagger_comm_twistHDiracDagger).trans (by abel)

/-- **[BDeSELS16, p. 14]**: `[H₃, ∂_z^{†J}] = −∂_z^{†J}`. -/
theorem ospH3_comm_twistHDiracDagger :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHDiracDagger (twistJ p) -
      S.twistHDiracDagger (twistJ p) * ((p : ℂ) • (1 : R) - S.spinEuler) =
      -S.twistHDiracDagger (twistJ p) :=
  (S.comm_H3 S.spinEuler_comm_twistHDiracDagger).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₁, z] = z`. -/
theorem ospH1_comm_hz :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hz - S.hz *
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = S.hz :=
  (S.comm_H1 S.hEuler_comm_hz S.hEulerDagger_comm_hz).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₂, z] = z`. -/
theorem ospH2_comm_hz :
    (S.hEuler - S.hEulerDagger) * S.hz - S.hz * (S.hEuler - S.hEulerDagger) = S.hz :=
  (S.comm_H2 S.hEuler_comm_hz S.hEulerDagger_comm_hz).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₃, z] = z`. -/
theorem ospH3_comm_hz :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.hz - S.hz * ((p : ℂ) • (1 : R) - S.spinEuler) = S.hz :=
  (S.comm_H3 S.spinEuler_comm_hz).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₁, z†] = z†`. -/
theorem ospH1_comm_hzDagger :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hzDagger - S.hzDagger *
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = S.hzDagger :=
  (S.comm_H1 S.hEuler_comm_hzDagger S.hEulerDagger_comm_hzDagger).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₂, z†] = −z†`. -/
theorem ospH2_comm_hzDagger :
    (S.hEuler - S.hEulerDagger) * S.hzDagger - S.hzDagger * (S.hEuler - S.hEulerDagger) =
      -S.hzDagger :=
  (S.comm_H2 S.hEuler_comm_hzDagger S.hEulerDagger_comm_hzDagger).trans (by abel)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₃, z†] = −z†`. -/
theorem ospH3_comm_hzDagger :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.hzDagger - S.hzDagger *
      ((p : ℂ) • (1 : R) - S.spinEuler) = -S.hzDagger :=
  (S.comm_H3 S.spinEuler_comm_hzDagger).trans (by abel)

/-- **[BDeSELS16, p. 15]**: `[H₁, z^J] = z^J`. -/
theorem ospH1_comm_twistHz :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHz (twistJ p) -
      S.twistHz (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
      S.twistHz (twistJ p) :=
  (S.comm_H1 S.hEuler_comm_twistHz S.hEulerDagger_comm_twistHz).trans (by abel)

/-- **[BDeSELS16, p. 15]**: `[H₂, z^J] = z^J`. -/
theorem ospH2_comm_twistHz :
    (S.hEuler - S.hEulerDagger) * S.twistHz (twistJ p) - S.twistHz (twistJ p) *
      (S.hEuler - S.hEulerDagger) = S.twistHz (twistJ p) :=
  (S.comm_H2 S.hEuler_comm_twistHz S.hEulerDagger_comm_twistHz).trans (by abel)

/-- **[BDeSELS16, p. 15]**: `[H₃, z^J] = −z^J`. -/
theorem ospH3_comm_twistHz :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHz (twistJ p) - S.twistHz (twistJ p) *
      ((p : ℂ) • (1 : R) - S.spinEuler) = -S.twistHz (twistJ p) :=
  (S.comm_H3 S.spinEuler_comm_twistHz).trans (by abel)

/-- **[BDeSELS16, p. 15]**: `[H₁, z^{†J}] = z^{†J}`. -/
theorem ospH1_comm_twistHzDagger :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHzDagger (twistJ p) -
      S.twistHzDagger (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
      S.twistHzDagger (twistJ p) :=
  (S.comm_H1 S.hEuler_comm_twistHzDagger S.hEulerDagger_comm_twistHzDagger).trans (by abel)

/-- **[BDeSELS16, p. 15]**: `[H₂, z^{†J}] = −z^{†J}`. -/
theorem ospH2_comm_twistHzDagger :
    (S.hEuler - S.hEulerDagger) * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
      (S.hEuler - S.hEulerDagger) = -S.twistHzDagger (twistJ p) :=
  (S.comm_H2 S.hEuler_comm_twistHzDagger S.hEulerDagger_comm_twistHzDagger).trans (by abel)

/-- **[BDeSELS16, p. 15]**: `[H₃, z^{†J}] = z^{†J}`. -/
theorem ospH3_comm_twistHzDagger :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
      ((p : ℂ) • (1 : R) - S.spinEuler) = S.twistHzDagger (twistJ p) :=
  (S.comm_H3 S.spinEuler_comm_twistHzDagger).trans (by abel)

/-! ## `|z|²` and `Δ` against the odd operators -/

omit [Algebra ℝ R] in
private theorem hDirac_anticomm_hDiracDagger :
    S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac = (1 / 4 : ℂ) • S.laplacian := by
  rw [laplacian_eq, smul_smul]; norm_num

omit [Algebra ℝ R] in
/-- `[X, Δ] = 4[X, {∂_z, ∂_z†}]`. -/
private theorem comm_laplacian (X : R) :
    X * S.laplacian - S.laplacian * X =
      (4 : ℂ) • (X * (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) -
        (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) * X) := by
  rw [laplacian_eq, mul_smul_comm, smul_mul_assoc, ← smul_sub]

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[∂_z, |z|²] = z†`. -/
theorem hDirac_comm_hNormSq : S.hDirac * S.hNormSq - S.hNormSq * S.hDirac = S.hzDagger := by
  rw [S.hDirac_mul_hNormSq]; abel

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[∂_z†, |z|²] = z`. -/
theorem hDiracDagger_comm_hNormSq :
    S.hDiracDagger * S.hNormSq - S.hNormSq * S.hDiracDagger = S.hz := by
  rw [S.hDiracDagger_mul_hNormSq]; abel

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[z, |z|²] = 0`. -/
theorem hz_comm_hNormSq : S.hz * S.hNormSq - S.hNormSq * S.hz = 0 := by
  rw [S.hz_mul_hNormSq, sub_self]

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[z†, |z|²] = 0`. -/
theorem hzDagger_comm_hNormSq : S.hzDagger * S.hNormSq - S.hNormSq * S.hzDagger = 0 := by
  rw [S.hzDagger_mul_hNormSq, sub_self]

omit [Algebra ℝ R] in
/-- `[|z|², P] = 0`. -/
theorem hNormSq_comm_sympP :
    S.hNormSq * S.wittPair.sympP - S.wittPair.sympP * S.hNormSq = 0 :=
  comm_of_commute (S.commute_sympP S.witt_commute_hNormSq).symm

omit [Algebra ℝ R] in
/-- `[|z|², Q] = 0`. -/
theorem hNormSq_comm_sympQ :
    S.hNormSq * S.wittPair.sympQ - S.wittPair.sympQ * S.hNormSq = 0 :=
  comm_of_commute (S.commute_sympQ S.wittDagger_commute_hNormSq).symm

/-- **[BDeSELS16, p. 15]**: `[∂_z^J, |z|²] = z^{†J}`. -/
theorem twistHDirac_comm_hNormSq :
    S.twistHDirac (twistJ p) * S.hNormSq - S.hNormSq * S.twistHDirac (twistJ p) =
      S.twistHzDagger (twistJ p) := by
  rw [← neg_sub, jac_even_neg S.sympP_comm_hDirac S.hNormSq_comm_sympP
    (by rw [← neg_sub, hDirac_comm_hNormSq])]
  osp_close [eq_add_of_sub_eq' S.sympP_comm_hzDagger]

/-- **[BDeSELS16, p. 15]**: `[∂_z^{†J}, |z|²] = z^J`. -/
theorem twistHDiracDagger_comm_hNormSq :
    S.twistHDiracDagger (twistJ p) * S.hNormSq - S.hNormSq * S.twistHDiracDagger (twistJ p) =
      S.twistHz (twistJ p) := by
  rw [← neg_sub, jac_even S.sympQ_comm_hDiracDagger S.hNormSq_comm_sympQ
    (by rw [← neg_sub, hDiracDagger_comm_hNormSq])]
  osp_close [eq_add_of_sub_eq' S.sympQ_comm_hz]

/-- **[BDeSELS16, p. 15]**: `[z^J, |z|²] = 0`. -/
theorem twistHz_comm_hNormSq :
    S.twistHz (twistJ p) * S.hNormSq - S.hNormSq * S.twistHz (twistJ p) = 0 := by
  rw [← neg_sub, jac_even S.sympQ_comm_hz S.hNormSq_comm_sympQ
    (by rw [← neg_sub, hz_comm_hNormSq, neg_zero])]
  noncomm_ring

/-- **[BDeSELS16, p. 15]**: `[z^{†J}, |z|²] = 0`. -/
theorem twistHzDagger_comm_hNormSq :
    S.twistHzDagger (twistJ p) * S.hNormSq - S.hNormSq * S.twistHzDagger (twistJ p) = 0 := by
  rw [← neg_sub, jac_even_neg S.sympP_comm_hzDagger S.hNormSq_comm_sympP
    (by rw [← neg_sub, hzDagger_comm_hNormSq, neg_zero])]
  noncomm_ring

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[∂_z, Δ] = 0`. -/
theorem hDirac_comm_laplacian : S.hDirac * S.laplacian - S.laplacian * S.hDirac = 0 := by
  rw [comm_laplacian, show S.hDirac * (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) -
    (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) * S.hDirac =
      S.hDirac * S.hDirac * S.hDiracDagger - S.hDiracDagger * (S.hDirac * S.hDirac) by
    noncomm_ring, hDirac_mul_hDirac]
  simp

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[∂_z†, Δ] = 0`. -/
theorem hDiracDagger_comm_laplacian :
    S.hDiracDagger * S.laplacian - S.laplacian * S.hDiracDagger = 0 := by
  rw [comm_laplacian, show S.hDiracDagger * (S.hDirac * S.hDiracDagger +
      S.hDiracDagger * S.hDirac) - (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) *
        S.hDiracDagger =
      S.hDiracDagger * S.hDiracDagger * S.hDirac - S.hDirac * (S.hDiracDagger * S.hDiracDagger) by
    noncomm_ring, hDiracDagger_mul_hDiracDagger]
  simp

/-- `[P, Δ] = 0`. -/
private theorem sympP_comm_laplacian :
    S.wittPair.sympP * S.laplacian - S.laplacian * S.wittPair.sympP = 0 := by
  rw [comm_laplacian, jac_mixed rfl S.sympP_comm_hDirac S.sympP_comm_hDiracDagger,
    show -S.twistHDirac (twistJ p) * S.hDiracDagger + S.hDiracDagger * -S.twistHDirac (twistJ p) +
      (S.hDirac * 0 + 0 * S.hDirac) = -(S.hDiracDagger * S.twistHDirac (twistJ p) +
        S.twistHDirac (twistJ p) * S.hDiracDagger) by noncomm_ring,
    hDiracDagger_mul_twistHDirac_add]
  simp

/-- `[Q, Δ] = 0`. -/
theorem sympQ_comm_laplacian :
    S.wittPair.sympQ * S.laplacian - S.laplacian * S.wittPair.sympQ = 0 := by
  rw [comm_laplacian, jac_mixed rfl S.sympQ_comm_hDirac S.sympQ_comm_hDiracDagger,
    show 0 * S.hDiracDagger + S.hDiracDagger * 0 + (S.hDirac * S.twistHDiracDagger (twistJ p) +
      S.twistHDiracDagger (twistJ p) * S.hDirac) = S.hDirac * S.twistHDiracDagger (twistJ p) +
        S.twistHDiracDagger (twistJ p) * S.hDirac by noncomm_ring,
    hDirac_mul_twistHDiracDagger_add]
  simp

omit [Algebra ℝ R] in
/-- `[β, Δ] = 0`. -/
private theorem spinEuler_comm_laplacian :
    S.spinEuler * S.laplacian - S.laplacian * S.spinEuler = 0 := by
  rw [comm_laplacian, jac_mixed rfl S.spinEuler_comm_hDirac S.spinEuler_comm_hDiracDagger]
  osp_close []

omit [Algebra ℝ R] in
private theorem hEuler_comm_laplacian :
    S.hEuler * S.laplacian - S.laplacian * S.hEuler = -S.laplacian := by
  rw [comm_laplacian, jac_mixed rfl S.hEuler_comm_hDirac S.hEuler_comm_hDiracDagger,
    laplacian_eq]
  osp_close []

omit [Algebra ℝ R] in
private theorem hEulerDagger_comm_laplacian :
    S.hEulerDagger * S.laplacian - S.laplacian * S.hEulerDagger = -S.laplacian := by
  rw [comm_laplacian, jac_mixed rfl S.hEulerDagger_comm_hDirac S.hEulerDagger_comm_hDiracDagger,
    laplacian_eq]
  osp_close []

omit [Algebra ℝ R] in
/-- `[E_z, |z|²] = |z|²`. -/
theorem hEuler_comm_hNormSq : S.hEuler * S.hNormSq - S.hNormSq * S.hEuler = S.hNormSq := by
  rw [S.hEuler_mul_hNormSq]; abel

omit [Algebra ℝ R] in
/-- `[E_z†, |z|²] = |z|²`. -/
theorem hEulerDagger_comm_hNormSq :
    S.hEulerDagger * S.hNormSq - S.hNormSq * S.hEulerDagger = S.hNormSq := by
  rw [S.hEulerDagger_mul_hNormSq]; abel

/-- **[BDeSELS16, p. 15]**: `[∂_z^J, Δ] = 0`. -/
theorem twistHDirac_comm_laplacian :
    S.twistHDirac (twistJ p) * S.laplacian - S.laplacian * S.twistHDirac (twistJ p) = 0 := by
  rw [← neg_sub, jac_even_neg (X := S.laplacian) S.sympP_comm_hDirac
    (by rw [← neg_sub, sympP_comm_laplacian, neg_zero])
    (by rw [← neg_sub, hDirac_comm_laplacian, neg_zero])]
  noncomm_ring

/-- **[BDeSELS16, p. 15]**: `[∂_z^{†J}, Δ] = 0`. -/
theorem twistHDiracDagger_comm_laplacian :
    S.twistHDiracDagger (twistJ p) * S.laplacian - S.laplacian * S.twistHDiracDagger (twistJ p) =
      0 := by
  rw [← neg_sub, jac_even (X := S.laplacian) S.sympQ_comm_hDiracDagger
    (by rw [← neg_sub, sympQ_comm_laplacian, neg_zero])
    (by rw [← neg_sub, hDiracDagger_comm_laplacian, neg_zero])]
  noncomm_ring

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[z, Δ] = −4∂_z†`. -/
theorem hz_comm_laplacian :
    S.hz * S.laplacian - S.laplacian * S.hz = (-4 : ℂ) • S.hDiracDagger := by
  rw [comm_laplacian, ← neg_sub, jac_odd (A := S.hDirac) (B := S.hDiracDagger) rfl
    ((add_comm _ _).trans S.hz_mul_hDiracDagger_add) ((add_comm _ _).trans S.hz_mul_hDirac_add)]
  osp_close [S.spinEuler_mul_hDiracDagger, S.hDiracDagger_mul_hEuler.symm]

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[z†, Δ] = −4∂_z`. -/
theorem hzDagger_comm_laplacian :
    S.hzDagger * S.laplacian - S.laplacian * S.hzDagger = (-4 : ℂ) • S.hDirac := by
  rw [comm_laplacian, ← neg_sub, jac_odd (A := S.hDirac) (B := S.hDiracDagger) rfl
    ((add_comm _ _).trans S.hzDagger_mul_hDiracDagger_add)
    ((add_comm _ _).trans S.hzDagger_mul_hDirac_add)]
  osp_close [S.spinEuler_mul_hDirac, S.hDirac_mul_hEulerDagger, Nat.cast_comm (p + p) S.hDirac]

/-- **[BDeSELS16, p. 15]**: `[z^J, Δ] = −4∂_z^{†J}`. -/
theorem twistHz_comm_laplacian :
    S.twistHz (twistJ p) * S.laplacian - S.laplacian * S.twistHz (twistJ p) =
      (-4 : ℂ) • S.twistHDiracDagger (twistJ p) := by
  rw [← neg_sub, jac_even (X := S.laplacian) S.sympQ_comm_hz
    (by rw [← neg_sub, sympQ_comm_laplacian, neg_zero])
    (by rw [← neg_sub, hz_comm_laplacian])]
  osp_close [eq_add_of_sub_eq' S.sympQ_comm_hDiracDagger]

/-- **[BDeSELS16, p. 15]**: `[z^{†J}, Δ] = −4∂_z^J`. -/
theorem twistHzDagger_comm_laplacian :
    S.twistHzDagger (twistJ p) * S.laplacian - S.laplacian * S.twistHzDagger (twistJ p) =
      (-4 : ℂ) • S.twistHDirac (twistJ p) := by
  rw [← neg_sub, jac_even_neg (X := S.laplacian) S.sympP_comm_hzDagger
    (by rw [← neg_sub, sympP_comm_laplacian, neg_zero])
    (by rw [← neg_sub, hzDagger_comm_laplacian])]
  osp_close [eq_add_of_sub_eq' S.sympP_comm_hDirac]

omit [Algebra ℝ R] in
/-- `p + p = 2p` in `R`. -/
theorem natCast_add_self : ((p + p : ℕ) : R) = (2 * p : ℂ) • (1 : R) := by
  simp [Algebra.smul_def, two_mul]

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[Δ, |z|²] = 4(E_z + E_z† + 2p)`. -/
theorem laplacian_comm_hNormSq :
    S.laplacian * S.hNormSq - S.hNormSq * S.laplacian =
      (4 : ℂ) • (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) := by
  rw [← neg_sub, comm_laplacian,
    jac_mixed (X := S.hNormSq) (A := S.hDirac) (B := S.hDiracDagger) rfl
    (by rw [← neg_sub, hDirac_comm_hNormSq])
    (by rw [← neg_sub, hDiracDagger_comm_hNormSq]),
    show -S.hzDagger * S.hDiracDagger + S.hDiracDagger * -S.hzDagger +
      (S.hDirac * -S.hz + -S.hz * S.hDirac) =
        -((S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger) +
          (S.hz * S.hDirac + S.hDirac * S.hz)) by noncomm_ring,
    hzDagger_mul_hDiracDagger_add, hz_mul_hDirac_add, natCast_add_self]
  module

/-! ## `𝓔`, `𝓔†` against the odd operators -/

/-- **[BDeSELS16, p. 14]**: `[𝓔, ∂_z] = −∂_z^{†J}`. -/
theorem sympE_comm_hDirac :
    S.sympE * S.hDirac - S.hDirac * S.sympE = -S.twistHDiracDagger (twistJ p) := by
  rw [jac_odd S.twistHDiracDagger_mul_hz_add S.hz_mul_hDirac_add
    ((add_comm _ _).trans S.hDirac_mul_twistHDiracDagger_add)]
  osp_close [eq_add_of_sub_eq' S.spinEuler_comm_twistHDiracDagger,
    eq_add_of_sub_eq' S.hEuler_comm_twistHDiracDagger]

/-- **[BDeSELS16, p. 14]**: `[𝓔, ∂_z†] = 0`. -/
theorem sympE_comm_hDiracDagger :
    S.sympE * S.hDiracDagger - S.hDiracDagger * S.sympE = 0 := by
  rw [jac_odd S.twistHDiracDagger_mul_hz_add S.hz_mul_hDiracDagger_add
    ((add_comm _ _).trans S.hDiracDagger_mul_twistHDiracDagger_add)]
  noncomm_ring

/-- **[BDeSELS16, p. 14]**: `[𝓔, ∂_z^J] = ∂_z†`. -/
theorem sympE_comm_twistHDirac :
    S.sympE * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.sympE =
      S.hDiracDagger := by
  rw [jac_odd S.twistHDiracDagger_mul_hz_add S.hz_mul_twistHDirac_add
    ((add_comm _ _).trans S.twistHDirac_mul_twistHDiracDagger_add)]
  osp_close [eq_add_of_sub_eq' S.sympP_comm_twistHDiracDagger,
    eq_add_of_sub_eq' S.hz_comm_laplacian]

/-- **[BDeSELS16, p. 14]**: `[𝓔, ∂_z^{†J}] = 0`. -/
theorem sympE_comm_twistHDiracDagger :
    S.sympE * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) * S.sympE = 0 := by
  rw [jac_odd_neg S.hDiracDagger_mul_twistHz_add
    ((add_comm _ _).trans S.twistHDiracDagger_mul_twistHz_add)
    S.hDiracDagger_mul_twistHDiracDagger_add]
  noncomm_ring

/-- **[BDeSELS16, p. 15]**: `[𝓔, z] = 0`. -/
theorem sympE_comm_hz : S.sympE * S.hz - S.hz * S.sympE = 0 := by
  rw [jac_odd_neg (C := S.hz) S.hDiracDagger_mul_twistHz_add
    ((add_comm _ _).trans S.hz_mul_twistHz_add)
    ((add_comm _ _).trans S.hz_mul_hDiracDagger_add)]
  noncomm_ring

/-- **[BDeSELS16, p. 15]**: `[𝓔, z†] = −z^J`. -/
theorem sympE_comm_hzDagger :
    S.sympE * S.hzDagger - S.hzDagger * S.sympE = -S.twistHz (twistJ p) := by
  rw [jac_odd S.twistHDiracDagger_mul_hz_add S.hz_mul_hzDagger_add
    ((add_comm _ _).trans S.hzDagger_mul_twistHDiracDagger_add)]
  osp_close [eq_add_of_sub_eq' S.twistHDiracDagger_comm_hNormSq, eq_add_of_sub_eq' S.sympQ_comm_hz]

/-- **[BDeSELS16, p. 15]**: `[𝓔, z^J] = 0`. -/
theorem sympE_comm_twistHz :
    S.sympE * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.sympE = 0 := by
  rw [jac_odd S.twistHDiracDagger_mul_hz_add S.hz_mul_twistHz_add
    S.twistHDiracDagger_mul_twistHz_add]
  noncomm_ring

/-- **[BDeSELS16, p. 15]**: `[𝓔, z^{†J}] = z`. -/
theorem sympE_comm_twistHzDagger :
    S.sympE * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.sympE = S.hz := by
  rw [jac_odd S.twistHDiracDagger_mul_hz_add S.hz_mul_twistHzDagger_add
    S.twistHDiracDagger_mul_twistHzDagger_add]
  osp_close [S.hEulerDagger_mul_hz, S.spinEuler_mul_hz]

/-- **[BDeSELS16, p. 14]**: `[𝓔†, ∂_z] = 0`. -/
theorem sympEDagger_comm_hDirac :
    S.sympEDagger * S.hDirac - S.hDirac * S.sympEDagger = 0 := by
  rw [jac_odd_neg S.twistHDirac_mul_hzDagger_add S.hzDagger_mul_hDirac_add
    ((add_comm _ _).trans S.hDirac_mul_twistHDirac_add)]
  noncomm_ring

/-- **[BDeSELS16, p. 14]**: `[𝓔†, ∂_z†] = ∂_z^J`. -/
theorem sympEDagger_comm_hDiracDagger :
    S.sympEDagger * S.hDiracDagger - S.hDiracDagger * S.sympEDagger =
      S.twistHDirac (twistJ p) := by
  rw [jac_odd S.hDirac_mul_twistHzDagger_add
    ((add_comm _ _).trans S.hDiracDagger_mul_twistHzDagger_add)
    S.hDirac_anticomm_hDiracDagger]
  osp_close [eq_add_of_sub_eq' S.sympP_comm_hDirac,
    eq_add_of_sub_eq' S.twistHzDagger_comm_laplacian]

/-- **[BDeSELS16, p. 14]**: `[𝓔†, ∂_z^J] = 0`. -/
theorem sympEDagger_comm_twistHDirac :
    S.sympEDagger * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.sympEDagger = 0 := by
  rw [jac_odd S.hDirac_mul_twistHzDagger_add
    ((add_comm _ _).trans S.twistHDirac_mul_twistHzDagger_add)
    S.hDirac_mul_twistHDirac_add]
  noncomm_ring

/-- **[BDeSELS16, p. 14]**: `[𝓔†, ∂_z^{†J}] = −∂_z`. -/
theorem sympEDagger_comm_twistHDiracDagger :
    S.sympEDagger * S.twistHDiracDagger (twistJ p) -
      S.twistHDiracDagger (twistJ p) * S.sympEDagger = -S.hDirac := by
  rw [jac_odd S.hDirac_mul_twistHzDagger_add
    ((add_comm _ _).trans S.twistHDiracDagger_mul_twistHzDagger_add)
    S.hDirac_mul_twistHDiracDagger_add]
  osp_close [S.hDirac_mul_hEulerDagger, S.spinEuler_mul_hDirac]

/-- **[BDeSELS16, p. 15]**: `[𝓔†, z] = z^{†J}`. -/
theorem sympEDagger_comm_hz :
    S.sympEDagger * S.hz - S.hz * S.sympEDagger = S.twistHzDagger (twistJ p) := by
  rw [jac_odd (C := S.hz) S.hDirac_mul_twistHzDagger_add
    ((add_comm _ _).trans S.hz_mul_twistHzDagger_add)
    ((add_comm _ _).trans S.hz_mul_hDirac_add)]
  osp_close [eq_add_of_sub_eq' S.spinEuler_comm_twistHzDagger,
    eq_add_of_sub_eq' S.hEuler_comm_twistHzDagger]

/-- **[BDeSELS16, p. 15]**: `[𝓔†, z†] = 0`. -/
theorem sympEDagger_comm_hzDagger :
    S.sympEDagger * S.hzDagger - S.hzDagger * S.sympEDagger = 0 := by
  rw [jac_odd (C := S.hzDagger) S.hDirac_mul_twistHzDagger_add
    ((add_comm _ _).trans S.hzDagger_mul_twistHzDagger_add)
    ((add_comm _ _).trans S.hzDagger_mul_hDirac_add)]
  noncomm_ring

/-- **[BDeSELS16, p. 15]**: `[𝓔†, z^J] = −z†`. -/
theorem sympEDagger_comm_twistHz :
    S.sympEDagger * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.sympEDagger =
      -S.hzDagger := by
  rw [jac_odd S.hDirac_mul_twistHzDagger_add
    ((add_comm _ _).trans S.twistHz_mul_twistHzDagger_add)
    S.hDirac_mul_twistHz_add]
  osp_close [S.hDirac_mul_hNormSq, eq_add_of_sub_eq' S.sympQ_comm_twistHzDagger]

/-- **[BDeSELS16, p. 15]**: `[𝓔†, z^{†J}] = 0`. -/
theorem sympEDagger_comm_twistHzDagger :
    S.sympEDagger * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.sympEDagger =
      0 := by
  rw [jac_odd_neg S.twistHDirac_mul_hzDagger_add S.hzDagger_mul_twistHzDagger_add
    S.twistHDirac_mul_twistHzDagger_add]
  noncomm_ring

/-! ## Within `𝒢₀` -/

private theorem hEuler_comm_sympE : S.hEuler * S.sympE - S.sympE * S.hEuler = S.sympE := by
  rw [jac_mixed S.twistHDiracDagger_mul_hz_add S.hEuler_comm_twistHDiracDagger S.hEuler_comm_hz,
    ← S.twistHDiracDagger_mul_hz_add]
  noncomm_ring

private theorem hEulerDagger_comm_sympE :
    S.hEulerDagger * S.sympE - S.sympE * S.hEulerDagger = -S.sympE := by
  rw [jac_mixed S.twistHDiracDagger_mul_hz_add S.hEulerDagger_comm_twistHDiracDagger
    S.hEulerDagger_comm_hz, ← S.twistHDiracDagger_mul_hz_add]
  noncomm_ring

/-- `[E_z, 𝓔†] = −𝓔†`. -/
theorem hEuler_comm_sympEDagger :
    S.hEuler * S.sympEDagger - S.sympEDagger * S.hEuler = -S.sympEDagger := by
  rw [jac_mixed S.hDirac_mul_twistHzDagger_add S.hEuler_comm_hDirac S.hEuler_comm_twistHzDagger,
    ← S.hDirac_mul_twistHzDagger_add]
  noncomm_ring

/-- `[E_z†, 𝓔†] = 𝓔†`. -/
theorem hEulerDagger_comm_sympEDagger :
    S.hEulerDagger * S.sympEDagger - S.sympEDagger * S.hEulerDagger = S.sympEDagger := by
  rw [jac_mixed S.hDirac_mul_twistHzDagger_add S.hEulerDagger_comm_hDirac
    S.hEulerDagger_comm_twistHzDagger, ← S.hDirac_mul_twistHzDagger_add]
  noncomm_ring

/-- **[BDeSELS16, p. 14]**: `[H₁, 𝓔] = 0`. -/
theorem ospH1_comm_sympE :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.sympE -
      S.sympE * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = 0 :=
  (S.comm_H1 S.hEuler_comm_sympE S.hEulerDagger_comm_sympE).trans (by abel)

/-- **[BDeSELS16, p. 14]**: `[H₁, 𝓔†] = 0`. -/
theorem ospH1_comm_sympEDagger :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.sympEDagger -
      S.sympEDagger * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = 0 :=
  (S.comm_H1 S.hEuler_comm_sympEDagger S.hEulerDagger_comm_sympEDagger).trans (by abel)

/-- **[BDeSELS16, p. 14]**: `[H₂, 𝓔] = 2𝓔`. -/
theorem ospH2_comm_sympE :
    (S.hEuler - S.hEulerDagger) * S.sympE - S.sympE * (S.hEuler - S.hEulerDagger) =
      (2 : ℂ) • S.sympE :=
  (S.comm_H2 S.hEuler_comm_sympE S.hEulerDagger_comm_sympE).trans (by module)

/-- **[BDeSELS16, p. 14]**: `[H₂, 𝓔†] = −2𝓔†`. -/
theorem ospH2_comm_sympEDagger :
    (S.hEuler - S.hEulerDagger) * S.sympEDagger - S.sympEDagger * (S.hEuler - S.hEulerDagger) =
      (-2 : ℂ) • S.sympEDagger :=
  (S.comm_H2 S.hEuler_comm_sympEDagger S.hEulerDagger_comm_sympEDagger).trans (by module)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[H₃, P] = 2P`. -/
theorem ospH3_comm_sympP :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.wittPair.sympP -
      S.wittPair.sympP * ((p : ℂ) • (1 : R) - S.spinEuler) = (2 : ℂ) • S.wittPair.sympP :=
  (S.comm_H3 S.spinEuler_comm_sympP).trans (by module)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 14]**: `[H₃, Q] = −2Q`. -/
theorem ospH3_comm_sympQ :
    ((p : ℂ) • (1 : R) - S.spinEuler) * S.wittPair.sympQ -
      S.wittPair.sympQ * ((p : ℂ) • (1 : R) - S.spinEuler) = (-2 : ℂ) • S.wittPair.sympQ :=
  (S.comm_H3 S.spinEuler_comm_sympQ).trans (by module)

/-- **[BDeSELS16, p. 14]**: `[𝓔, 𝓔†] = E_z − E_z†`. -/
theorem sympE_comm_sympEDagger :
    S.sympE * S.sympEDagger - S.sympEDagger * S.sympE = S.hEuler - S.hEulerDagger := by
  rw [jac_mixed S.hDirac_mul_twistHzDagger_add S.sympE_comm_hDirac S.sympE_comm_twistHzDagger,
    show -S.twistHDiracDagger (twistJ p) * S.twistHzDagger (twistJ p) +
      S.twistHzDagger (twistJ p) * -S.twistHDiracDagger (twistJ p) + (S.hDirac * S.hz +
        S.hz * S.hDirac) = -(S.twistHDiracDagger (twistJ p) * S.twistHzDagger (twistJ p) +
          S.twistHzDagger (twistJ p) * S.twistHDiracDagger (twistJ p)) +
            (S.hz * S.hDirac + S.hDirac * S.hz) by noncomm_ring,
    twistHDiracDagger_mul_twistHzDagger_add, hz_mul_hDirac_add]
  abel

/-! ## Between `𝒢₀` and `𝒢_{±2}` -/

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₁, Δ] = −2Δ`. -/
theorem ospH1_comm_laplacian :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.laplacian -
      S.laplacian * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
        (-2 : ℂ) • S.laplacian :=
  (S.comm_H1 S.hEuler_comm_laplacian S.hEulerDagger_comm_laplacian).trans (by module)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₂, Δ] = 0`. -/
theorem ospH2_comm_laplacian :
    (S.hEuler - S.hEulerDagger) * S.laplacian - S.laplacian * (S.hEuler - S.hEulerDagger) = 0 :=
  (S.comm_H2 S.hEuler_comm_laplacian S.hEulerDagger_comm_laplacian).trans (by abel)

/-- **[BDeSELS16, p. 15]**: `[𝓔, Δ] = 0`. -/
theorem sympE_comm_laplacian : S.sympE * S.laplacian - S.laplacian * S.sympE = 0 := by
  rw [comm_laplacian, jac_mixed rfl S.sympE_comm_hDirac S.sympE_comm_hDiracDagger,
    show -S.twistHDiracDagger (twistJ p) * S.hDiracDagger +
      S.hDiracDagger * -S.twistHDiracDagger (twistJ p) + (S.hDirac * 0 + 0 * S.hDirac) =
        -(S.hDiracDagger * S.twistHDiracDagger (twistJ p) +
          S.twistHDiracDagger (twistJ p) * S.hDiracDagger) by noncomm_ring,
    hDiracDagger_mul_twistHDiracDagger_add]
  simp

/-- **[BDeSELS16, p. 15]**: `[𝓔†, Δ] = 0`. -/
theorem sympEDagger_comm_laplacian :
    S.sympEDagger * S.laplacian - S.laplacian * S.sympEDagger = 0 := by
  rw [comm_laplacian, jac_mixed rfl S.sympEDagger_comm_hDirac S.sympEDagger_comm_hDiracDagger,
    show 0 * S.hDiracDagger + S.hDiracDagger * 0 + (S.hDirac * S.twistHDirac (twistJ p) +
      S.twistHDirac (twistJ p) * S.hDirac) = S.hDirac * S.twistHDirac (twistJ p) +
        S.twistHDirac (twistJ p) * S.hDirac by noncomm_ring,
    hDirac_mul_twistHDirac_add]
  simp

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₁, |z|²] = 2|z|²`. -/
theorem ospH1_comm_hNormSq :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hNormSq -
      S.hNormSq * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = (2 : ℂ) • S.hNormSq :=
  (S.comm_H1 S.hEuler_comm_hNormSq S.hEulerDagger_comm_hNormSq).trans (by module)

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[H₂, |z|²] = 0`. -/
theorem ospH2_comm_hNormSq :
    (S.hEuler - S.hEulerDagger) * S.hNormSq - S.hNormSq * (S.hEuler - S.hEulerDagger) = 0 :=
  (S.comm_H2 S.hEuler_comm_hNormSq S.hEulerDagger_comm_hNormSq).trans (by abel)

/-- **[BDeSELS16, p. 15]**: `[𝓔, |z|²] = 0`. -/
theorem sympE_comm_hNormSq : S.sympE * S.hNormSq - S.hNormSq * S.sympE = 0 := by
  rw [jac_mixed S.hz_mul_hzDagger_add S.sympE_comm_hz S.sympE_comm_hzDagger,
    show 0 * S.hzDagger + S.hzDagger * 0 + (S.hz * -S.twistHz (twistJ p) +
      -S.twistHz (twistJ p) * S.hz) = -(S.hz * S.twistHz (twistJ p) +
        S.twistHz (twistJ p) * S.hz) by noncomm_ring,
    hz_mul_twistHz_add]
  simp

/-- **[BDeSELS16, p. 15]**: `[𝓔†, |z|²] = 0`. -/
theorem sympEDagger_comm_hNormSq :
    S.sympEDagger * S.hNormSq - S.hNormSq * S.sympEDagger = 0 := by
  rw [jac_mixed S.hz_mul_hzDagger_add S.sympEDagger_comm_hz S.sympEDagger_comm_hzDagger,
    show S.twistHzDagger (twistJ p) * S.hzDagger + S.hzDagger * S.twistHzDagger (twistJ p) +
      (S.hz * 0 + 0 * S.hz) = S.hzDagger * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.hzDagger by noncomm_ring,
    hzDagger_mul_twistHzDagger_add]

/-! ## The blocks of the table -/

/-- **[BDeSELS16, p. 14]: within `𝒢₀`**: `[H₁, 𝓔] = [H₁, 𝓔†] = 0`, `[H₂, 𝓔] = 2𝓔`,
`[H₂, 𝓔†] = −2𝓔†`, `[H₃, P] = 2P`, `[H₃, Q] = −2Q`, `[𝓔, 𝓔†] = E_z − E_z†`, `[P, Q] = p − β`,
with `H₁ = E_z + E_z† + 2p`, `H₂ = E_z − E_z†`, `H₃ = p − β`. -/
theorem osp_even_relations :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.sympE -
        S.sympE * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = 0 ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.sympEDagger -
        S.sympEDagger * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = 0 ∧
      (S.hEuler - S.hEulerDagger) * S.sympE - S.sympE * (S.hEuler - S.hEulerDagger) =
        (2 : ℂ) • S.sympE ∧
      (S.hEuler - S.hEulerDagger) * S.sympEDagger - S.sympEDagger * (S.hEuler - S.hEulerDagger) =
        (-2 : ℂ) • S.sympEDagger ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.wittPair.sympP -
        S.wittPair.sympP * ((p : ℂ) • (1 : R) - S.spinEuler) = (2 : ℂ) • S.wittPair.sympP ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.wittPair.sympQ -
        S.wittPair.sympQ * ((p : ℂ) • (1 : R) - S.spinEuler) = (-2 : ℂ) • S.wittPair.sympQ ∧
      S.sympE * S.sympEDagger - S.sympEDagger * S.sympE = S.hEuler - S.hEulerDagger ∧
      S.wittPair.sympP * S.wittPair.sympQ - S.wittPair.sympQ * S.wittPair.sympP =
        (p : ℂ) • (1 : R) - S.spinEuler :=
  ⟨S.ospH1_comm_sympE, S.ospH1_comm_sympEDagger, S.ospH2_comm_sympE, S.ospH2_comm_sympEDagger,
    S.ospH3_comm_sympP, S.ospH3_comm_sympQ, S.sympE_comm_sympEDagger, S.wittPair_sympP_comm_sympQ⟩

/-- **[BDeSELS16, p. 14]: between `𝒢₀` and `𝒢₁`**: the brackets of `H₁`, `H₂`, `H₃`, `𝓔`, `𝓔†`, `P`,
`Q` with `∂_z`, `∂_z†`, `∂_z^J`, `∂_z^{†J}`, as printed. -/
theorem osp_even_odd_dirac_relations :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hDirac - S.hDirac *
        (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = -S.hDirac ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hDiracDagger - S.hDiracDagger *
        (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = -S.hDiracDagger ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHDirac (twistJ p) -
        S.twistHDirac (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
        -S.twistHDirac (twistJ p) ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHDiracDagger (twistJ p) -
        S.twistHDiracDagger (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
        -S.twistHDiracDagger (twistJ p) ∧
      (S.hEuler - S.hEulerDagger) * S.hDirac - S.hDirac * (S.hEuler - S.hEulerDagger) = -S.hDirac ∧
      (S.hEuler - S.hEulerDagger) * S.hDiracDagger - S.hDiracDagger * (S.hEuler - S.hEulerDagger) =
        S.hDiracDagger ∧
      (S.hEuler - S.hEulerDagger) * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) *
        (S.hEuler - S.hEulerDagger) = -S.twistHDirac (twistJ p) ∧
      (S.hEuler - S.hEulerDagger) * S.twistHDiracDagger (twistJ p) -
        S.twistHDiracDagger (twistJ p) * (S.hEuler - S.hEulerDagger) =
        S.twistHDiracDagger (twistJ p) ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.hDirac - S.hDirac * ((p : ℂ) • (1 : R) - S.spinEuler) =
        -S.hDirac ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.hDiracDagger - S.hDiracDagger *
        ((p : ℂ) • (1 : R) - S.spinEuler) = S.hDiracDagger ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) *
        ((p : ℂ) • (1 : R) - S.spinEuler) = S.twistHDirac (twistJ p) ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHDiracDagger (twistJ p) -
        S.twistHDiracDagger (twistJ p) * ((p : ℂ) • (1 : R) - S.spinEuler) =
        -S.twistHDiracDagger (twistJ p) ∧
      S.sympE * S.hDirac - S.hDirac * S.sympE = -S.twistHDiracDagger (twistJ p) ∧
      S.sympE * S.hDiracDagger - S.hDiracDagger * S.sympE = 0 ∧
      S.sympE * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.sympE = S.hDiracDagger ∧
      S.sympE * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) * S.sympE = 0 ∧
      S.sympEDagger * S.hDirac - S.hDirac * S.sympEDagger = 0 ∧
      S.sympEDagger * S.hDiracDagger - S.hDiracDagger * S.sympEDagger = S.twistHDirac (twistJ p) ∧
      S.sympEDagger * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.sympEDagger = 0 ∧
      S.sympEDagger * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) *
        S.sympEDagger = -S.hDirac ∧
      S.wittPair.sympP * S.hDirac - S.hDirac * S.wittPair.sympP = -S.twistHDirac (twistJ p) ∧
      S.wittPair.sympP * S.hDiracDagger - S.hDiracDagger * S.wittPair.sympP = 0 ∧
      S.wittPair.sympP * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.wittPair.sympP =
        0 ∧
      S.wittPair.sympP * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) *
        S.wittPair.sympP = S.hDiracDagger ∧
      S.wittPair.sympQ * S.hDirac - S.hDirac * S.wittPair.sympQ = 0 ∧
      S.wittPair.sympQ * S.hDiracDagger - S.hDiracDagger * S.wittPair.sympQ =
        S.twistHDiracDagger (twistJ p) ∧
      S.wittPair.sympQ * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.wittPair.sympQ =
        -S.hDirac ∧
      S.wittPair.sympQ * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) *
        S.wittPair.sympQ = 0 :=
  ⟨S.ospH1_comm_hDirac, S.ospH1_comm_hDiracDagger, S.ospH1_comm_twistHDirac,
    S.ospH1_comm_twistHDiracDagger, S.ospH2_comm_hDirac, S.ospH2_comm_hDiracDagger,
    S.ospH2_comm_twistHDirac, S.ospH2_comm_twistHDiracDagger, S.ospH3_comm_hDirac,
    S.ospH3_comm_hDiracDagger, S.ospH3_comm_twistHDirac, S.ospH3_comm_twistHDiracDagger,
    S.sympE_comm_hDirac, S.sympE_comm_hDiracDagger, S.sympE_comm_twistHDirac,
    S.sympE_comm_twistHDiracDagger, S.sympEDagger_comm_hDirac, S.sympEDagger_comm_hDiracDagger,
    S.sympEDagger_comm_twistHDirac, S.sympEDagger_comm_twistHDiracDagger, S.sympP_comm_hDirac,
    S.sympP_comm_hDiracDagger, S.sympP_comm_twistHDirac, S.sympP_comm_twistHDiracDagger,
    S.sympQ_comm_hDirac, S.sympQ_comm_hDiracDagger, S.sympQ_comm_twistHDirac,
    S.sympQ_comm_twistHDiracDagger⟩

/-- **[BDeSELS16, p. 15]: between `𝒢₀` and `𝒢₋₁`**: the brackets of `H₁`, `H₂`, `H₃`, `𝓔`, `𝓔†`,
`P`, `Q` with `z`, `z†`, `z^J`, `z^{†J}`, as printed. -/
theorem osp_even_odd_var_relations :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hz - S.hz *
        (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = S.hz ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hzDagger - S.hzDagger *
        (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = S.hzDagger ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHz (twistJ p) -
        S.twistHz (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
        S.twistHz (twistJ p) ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHzDagger (twistJ p) -
        S.twistHzDagger (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
        S.twistHzDagger (twistJ p) ∧
      (S.hEuler - S.hEulerDagger) * S.hz - S.hz * (S.hEuler - S.hEulerDagger) = S.hz ∧
      (S.hEuler - S.hEulerDagger) * S.hzDagger - S.hzDagger * (S.hEuler - S.hEulerDagger) =
        -S.hzDagger ∧
      (S.hEuler - S.hEulerDagger) * S.twistHz (twistJ p) - S.twistHz (twistJ p) *
        (S.hEuler - S.hEulerDagger) = S.twistHz (twistJ p) ∧
      (S.hEuler - S.hEulerDagger) * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
        (S.hEuler - S.hEulerDagger) = -S.twistHzDagger (twistJ p) ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.hz - S.hz * ((p : ℂ) • (1 : R) - S.spinEuler) = S.hz ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.hzDagger - S.hzDagger *
        ((p : ℂ) • (1 : R) - S.spinEuler) = -S.hzDagger ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHz (twistJ p) - S.twistHz (twistJ p) *
        ((p : ℂ) • (1 : R) - S.spinEuler) = -S.twistHz (twistJ p) ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
        ((p : ℂ) • (1 : R) - S.spinEuler) = S.twistHzDagger (twistJ p) ∧
      S.sympE * S.hz - S.hz * S.sympE = 0 ∧
      S.sympE * S.hzDagger - S.hzDagger * S.sympE = -S.twistHz (twistJ p) ∧
      S.sympE * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.sympE = 0 ∧
      S.sympE * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.sympE = S.hz ∧
      S.sympEDagger * S.hz - S.hz * S.sympEDagger = S.twistHzDagger (twistJ p) ∧
      S.sympEDagger * S.hzDagger - S.hzDagger * S.sympEDagger = 0 ∧
      S.sympEDagger * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.sympEDagger = -S.hzDagger ∧
      S.sympEDagger * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.sympEDagger = 0 ∧
      S.wittPair.sympP * S.hz - S.hz * S.wittPair.sympP = 0 ∧
      S.wittPair.sympP * S.hzDagger - S.hzDagger * S.wittPair.sympP = -S.twistHzDagger (twistJ p) ∧
      S.wittPair.sympP * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.wittPair.sympP = S.hz ∧
      S.wittPair.sympP * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
        S.wittPair.sympP = 0 ∧
      S.wittPair.sympQ * S.hz - S.hz * S.wittPair.sympQ = S.twistHz (twistJ p) ∧
      S.wittPair.sympQ * S.hzDagger - S.hzDagger * S.wittPair.sympQ = 0 ∧
      S.wittPair.sympQ * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.wittPair.sympQ = 0 ∧
      S.wittPair.sympQ * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
        S.wittPair.sympQ = -S.hzDagger :=
  ⟨S.ospH1_comm_hz, S.ospH1_comm_hzDagger, S.ospH1_comm_twistHz, S.ospH1_comm_twistHzDagger,
    S.ospH2_comm_hz, S.ospH2_comm_hzDagger, S.ospH2_comm_twistHz, S.ospH2_comm_twistHzDagger,
    S.ospH3_comm_hz, S.ospH3_comm_hzDagger, S.ospH3_comm_twistHz, S.ospH3_comm_twistHzDagger,
    S.sympE_comm_hz, S.sympE_comm_hzDagger, S.sympE_comm_twistHz, S.sympE_comm_twistHzDagger,
    S.sympEDagger_comm_hz, S.sympEDagger_comm_hzDagger, S.sympEDagger_comm_twistHz,
    S.sympEDagger_comm_twistHzDagger, S.sympP_comm_hz, S.sympP_comm_hzDagger, S.sympP_comm_twistHz,
    S.sympP_comm_twistHzDagger, S.sympQ_comm_hz, S.sympQ_comm_hzDagger, S.sympQ_comm_twistHz,
    S.sympQ_comm_twistHzDagger⟩

/-- **[BDeSELS16, p. 15]: between `𝒢₀` and `𝒢₂`, between `𝒢₀` and `𝒢₋₂`**: `[H₁, Δ] = −2Δ`,
`[H₂, Δ] = [𝓔, Δ] = [𝓔†, Δ] = 0`, `[H₁, |z|²] = 2|z|²`,
`[H₂, |z|²] = [𝓔, |z|²] = [𝓔†, |z|²] = 0`. -/
theorem osp_even_laplacian_relations :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.laplacian -
        S.laplacian * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
          (-2 : ℂ) • S.laplacian ∧
      (S.hEuler - S.hEulerDagger) * S.laplacian - S.laplacian * (S.hEuler - S.hEulerDagger) = 0 ∧
      S.sympE * S.laplacian - S.laplacian * S.sympE = 0 ∧
      S.sympEDagger * S.laplacian - S.laplacian * S.sympEDagger = 0 ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hNormSq -
        S.hNormSq * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = (2 : ℂ) • S.hNormSq ∧
      (S.hEuler - S.hEulerDagger) * S.hNormSq - S.hNormSq * (S.hEuler - S.hEulerDagger) = 0 ∧
      S.sympE * S.hNormSq - S.hNormSq * S.sympE = 0 ∧
      S.sympEDagger * S.hNormSq - S.hNormSq * S.sympEDagger = 0 :=
  ⟨S.ospH1_comm_laplacian, S.ospH2_comm_laplacian, S.sympE_comm_laplacian,
    S.sympEDagger_comm_laplacian, S.ospH1_comm_hNormSq, S.ospH2_comm_hNormSq, S.sympE_comm_hNormSq,
    S.sympEDagger_comm_hNormSq⟩

/-- **[BDeSELS16, p. 15]: the odd operators against `Δ` and `|z|²`**: `𝒢₁` and `𝒢₂` commute;
`[∂_z, |z|²] = z†`, `[∂_z†, |z|²] = z`, `[∂_z^J, |z|²] = z^{†J}`, `[∂_z^{†J}, |z|²] = z^J`;
`[z, Δ] = −4∂_z†`, `[z†, Δ] = −4∂_z`, `[z^J, Δ] = −4∂_z^{†J}`, `[z^{†J}, Δ] = −4∂_z^J`; `𝒢₋₁` and
`𝒢₋₂` commute. -/
theorem osp_odd_quadratic_relations :
    S.hDirac * S.laplacian - S.laplacian * S.hDirac = 0 ∧
      S.hDiracDagger * S.laplacian - S.laplacian * S.hDiracDagger = 0 ∧
      S.twistHDirac (twistJ p) * S.laplacian - S.laplacian * S.twistHDirac (twistJ p) = 0 ∧
      S.twistHDiracDagger (twistJ p) * S.laplacian -
        S.laplacian * S.twistHDiracDagger (twistJ p) = 0 ∧
      S.hDirac * S.hNormSq - S.hNormSq * S.hDirac = S.hzDagger ∧
      S.hDiracDagger * S.hNormSq - S.hNormSq * S.hDiracDagger = S.hz ∧
      S.twistHDirac (twistJ p) * S.hNormSq - S.hNormSq * S.twistHDirac (twistJ p) =
        S.twistHzDagger (twistJ p) ∧
      S.twistHDiracDagger (twistJ p) * S.hNormSq - S.hNormSq * S.twistHDiracDagger (twistJ p) =
        S.twistHz (twistJ p) ∧
      S.hz * S.laplacian - S.laplacian * S.hz = (-4 : ℂ) • S.hDiracDagger ∧
      S.hzDagger * S.laplacian - S.laplacian * S.hzDagger = (-4 : ℂ) • S.hDirac ∧
      S.twistHz (twistJ p) * S.laplacian - S.laplacian * S.twistHz (twistJ p) =
        (-4 : ℂ) • S.twistHDiracDagger (twistJ p) ∧
      S.twistHzDagger (twistJ p) * S.laplacian - S.laplacian * S.twistHzDagger (twistJ p) =
        (-4 : ℂ) • S.twistHDirac (twistJ p) ∧
      S.hz * S.hNormSq - S.hNormSq * S.hz = 0 ∧
      S.hzDagger * S.hNormSq - S.hNormSq * S.hzDagger = 0 ∧
      S.twistHz (twistJ p) * S.hNormSq - S.hNormSq * S.twistHz (twistJ p) = 0 ∧
      S.twistHzDagger (twistJ p) * S.hNormSq - S.hNormSq * S.twistHzDagger (twistJ p) = 0 :=
  ⟨S.hDirac_comm_laplacian, S.hDiracDagger_comm_laplacian, S.twistHDirac_comm_laplacian,
    S.twistHDiracDagger_comm_laplacian, S.hDirac_comm_hNormSq, S.hDiracDagger_comm_hNormSq,
    S.twistHDirac_comm_hNormSq, S.twistHDiracDagger_comm_hNormSq, S.hz_comm_laplacian,
    S.hzDagger_comm_laplacian, S.twistHz_comm_laplacian, S.twistHzDagger_comm_laplacian,
    S.hz_comm_hNormSq, S.hzDagger_comm_hNormSq, S.twistHz_comm_hNormSq,
    S.twistHzDagger_comm_hNormSq⟩

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]: between `𝒢₂` and `𝒢₋₂`**: `[Δ, |z|²] = 4(E_z + E_z† + 2p)`. -/
theorem osp_laplacian_normSq :
    S.laplacian * S.hNormSq - S.hNormSq * S.laplacian =
      (4 : ℂ) • (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) :=
  S.laplacian_comm_hNormSq

/-! ## Lemma 6: the three `𝔰𝔩(2)`-triples commute -/

omit [Algebra ℝ R] in
private theorem commute_H1 {X : R} (h1 : Commute S.hEuler X) (h2 : Commute S.hEulerDagger X) :
    Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) X :=
  (h1.add_left h2).add_left ((Commute.one_left X).smul_left _)

omit [Algebra ℝ R] in
private theorem commute_H3 {X : R} (h : Commute S.spinEuler X) :
    Commute ((p : ℂ) • (1 : R) - S.spinEuler) X :=
  ((Commute.one_left X).smul_left _).sub_left h

omit [Algebra ℝ R] in
private theorem commute_hEuler_H3 : Commute S.hEuler ((p : ℂ) • (1 : R) - S.spinEuler) :=
  (S.commute_H3 S.nf_spinEuler_hEuler).symm

omit [Algebra ℝ R] in
private theorem commute_hEulerDagger_H3 :
    Commute S.hEulerDagger ((p : ℂ) • (1 : R) - S.spinEuler) :=
  (S.commute_H3 S.nf_spinEuler_hEulerDagger).symm

/-- **[BDeSELS16, Lemma 6]**: the three `𝔰𝔩(2)`-triples `(H₁, |z|², Δ)`, `(H₂, 𝓔, 𝓔†)`,
`(H₃, P, Q)` (the paper's `(E_z + E_z† + 2p, ½|z|², −½Δ)`, `(E_z − E_z†, 𝓔, 𝓔†)`, `(p − β, P, Q)`)
are mutually commuting: every element of one commutes with every element of another. -/
theorem osp_triples_commute :
    Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) (S.hEuler - S.hEulerDagger) ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) S.sympE ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) S.sympEDagger ∧
      Commute S.hNormSq (S.hEuler - S.hEulerDagger) ∧ Commute S.hNormSq S.sympE ∧
      Commute S.hNormSq S.sympEDagger ∧
      Commute S.laplacian (S.hEuler - S.hEulerDagger) ∧ Commute S.laplacian S.sympE ∧
      Commute S.laplacian S.sympEDagger ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R))
        ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) S.wittPair.sympP ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) S.wittPair.sympQ ∧
      Commute S.hNormSq ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute S.hNormSq S.wittPair.sympP ∧ Commute S.hNormSq S.wittPair.sympQ ∧
      Commute S.laplacian ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute S.laplacian S.wittPair.sympP ∧ Commute S.laplacian S.wittPair.sympQ ∧
      Commute (S.hEuler - S.hEulerDagger) ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute (S.hEuler - S.hEulerDagger) S.wittPair.sympP ∧
      Commute (S.hEuler - S.hEulerDagger) S.wittPair.sympQ ∧
      Commute S.sympE ((p : ℂ) • (1 : R) - S.spinEuler) ∧ Commute S.sympE S.wittPair.sympP ∧
      Commute S.sympE S.wittPair.sympQ ∧
      Commute S.sympEDagger ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute S.sympEDagger S.wittPair.sympP ∧ Commute S.sympEDagger S.wittPair.sympQ := by
  have hEEd : Commute S.hEuler S.hEulerDagger := S.nf_hEulerDagger_hEuler.symm
  have hEP := (S.commute_sympP S.witt_commute_hEuler).symm
  have hEQ := (S.commute_sympQ S.wittDagger_commute_hEuler).symm
  have hEdP := (S.commute_sympP S.witt_commute_hEulerDagger).symm
  have hEdQ := (S.commute_sympQ S.wittDagger_commute_hEulerDagger).symm
  refine ⟨S.commute_H1 ((Commute.refl _).sub_right hEEd) (hEEd.symm.sub_right (Commute.refl _)),
    commute_of_comm S.ospH1_comm_sympE, commute_of_comm S.ospH1_comm_sympEDagger,
    (commute_of_comm S.ospH2_comm_hNormSq).symm, (commute_of_comm S.sympE_comm_hNormSq).symm,
    (commute_of_comm S.sympEDagger_comm_hNormSq).symm,
    (commute_of_comm S.ospH2_comm_laplacian).symm, (commute_of_comm S.sympE_comm_laplacian).symm,
    (commute_of_comm S.sympEDagger_comm_laplacian).symm,
    S.commute_H1 S.commute_hEuler_H3 S.commute_hEulerDagger_H3, S.commute_H1 hEP hEdP,
    S.commute_H1 hEQ hEdQ,
    (S.commute_H3 (S.commute_spinEuler S.witt_commute_hNormSq
      S.wittDagger_commute_hNormSq)).symm,
    (S.commute_sympP S.witt_commute_hNormSq).symm,
    (S.commute_sympQ S.wittDagger_commute_hNormSq).symm,
    (S.commute_H3 (commute_of_comm S.spinEuler_comm_laplacian)).symm,
    (commute_of_comm S.sympP_comm_laplacian).symm, (commute_of_comm S.sympQ_comm_laplacian).symm,
    S.commute_hEuler_H3.sub_left S.commute_hEulerDagger_H3, hEP.sub_left hEdP, hEQ.sub_left hEdQ,
    (S.commute_H3 (S.commute_spinEuler S.witt_commute_sympE S.wittDagger_commute_sympE)).symm,
    (S.commute_sympP S.witt_commute_sympE).symm, (S.commute_sympQ S.wittDagger_commute_sympE).symm,
    (S.commute_H3 (S.commute_spinEuler S.witt_commute_sympEDagger
      S.wittDagger_commute_sympEDagger)).symm,
    (S.commute_sympP S.witt_commute_sympEDagger).symm,
    (S.commute_sympQ S.wittDagger_commute_sympEDagger).symm⟩

/-! ## Proposition 6 -/

section Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

omit [Algebra ℝ R] [Algebra ℂ R] [Module ℂ V] [IsScalarTower ℂ R V] in
private theorem smul_smul_eq_zero {X D c : R} {F : V} (h : X * D - D * X = c) (hD : D • F = 0)
    (hc : c • F = 0) : D • X • F = 0 := by
  rw [← mul_smul, show D * X = X * D - c by rw [← h]; abel, sub_smul, mul_smul, hD, smul_zero, hc,
    sub_zero]

/-- **[BDeSELS16, Proposition 6]** for `𝓔`: if `F` is quaternionic monogenic, so is `𝓔F`. -/
theorem IsQuaternionicMonogenic.sympE {F : V} (hF : S.IsQuaternionicMonogenic F) :
    S.IsQuaternionicMonogenic (S.sympE • F) := by
  rw [isQuaternionicMonogenic_iff] at hF ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hF
  exact ⟨smul_smul_eq_zero S.sympE_comm_hDirac h1 (by rw [neg_smul, h4, neg_zero]),
    smul_smul_eq_zero S.sympE_comm_hDiracDagger h2 (zero_smul _ _),
    smul_smul_eq_zero S.sympE_comm_twistHDirac h3 h2,
    smul_smul_eq_zero S.sympE_comm_twistHDiracDagger h4 (zero_smul _ _)⟩

/-- **[BDeSELS16, Proposition 6]** for `𝓔†`: if `F` is quaternionic monogenic, so is `𝓔†F`. -/
theorem IsQuaternionicMonogenic.sympEDagger {F : V} (hF : S.IsQuaternionicMonogenic F) :
    S.IsQuaternionicMonogenic (S.sympEDagger • F) := by
  rw [isQuaternionicMonogenic_iff] at hF ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hF
  exact ⟨smul_smul_eq_zero S.sympEDagger_comm_hDirac h1 (zero_smul _ _),
    smul_smul_eq_zero S.sympEDagger_comm_hDiracDagger h2 h3,
    smul_smul_eq_zero S.sympEDagger_comm_twistHDirac h3 (zero_smul _ _),
    smul_smul_eq_zero S.sympEDagger_comm_twistHDiracDagger h4 (by rw [neg_smul, h1, neg_zero])⟩

/-- **[BDeSELS16, Proposition 6]** for `P`: if `F` is quaternionic monogenic, so is `PF`. -/
theorem IsQuaternionicMonogenic.sympP {F : V} (hF : S.IsQuaternionicMonogenic F) :
    S.IsQuaternionicMonogenic (S.wittPair.sympP • F) := by
  rw [isQuaternionicMonogenic_iff] at hF ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hF
  exact ⟨smul_smul_eq_zero S.sympP_comm_hDirac h1 (by rw [neg_smul, h3, neg_zero]),
    smul_smul_eq_zero S.sympP_comm_hDiracDagger h2 (zero_smul _ _),
    smul_smul_eq_zero S.sympP_comm_twistHDirac h3 (zero_smul _ _),
    smul_smul_eq_zero S.sympP_comm_twistHDiracDagger h4 h2⟩

/-- **[BDeSELS16, Proposition 6]** for `Q`: if `F` is quaternionic monogenic, so is `QF`. -/
theorem IsQuaternionicMonogenic.sympQ {F : V} (hF : S.IsQuaternionicMonogenic F) :
    S.IsQuaternionicMonogenic (S.wittPair.sympQ • F) := by
  rw [isQuaternionicMonogenic_iff] at hF ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hF
  exact ⟨smul_smul_eq_zero S.sympQ_comm_hDirac h1 (zero_smul _ _),
    smul_smul_eq_zero S.sympQ_comm_hDiracDagger h2 h4,
    smul_smul_eq_zero S.sympQ_comm_twistHDirac h3 (by rw [neg_smul, h1, neg_zero]),
    smul_smul_eq_zero S.sympQ_comm_twistHDiracDagger h4 (zero_smul _ _)⟩

end Module

end DiracWeylSystem

end ClassicalAnalysis

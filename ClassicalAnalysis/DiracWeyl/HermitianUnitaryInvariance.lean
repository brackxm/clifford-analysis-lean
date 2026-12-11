/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianDiracWeyl
public import ClassicalAnalysis.Algebra.WittUnitaryLie

/-!
# The Hermitean Dirac operators and the infinitesimal unitary action

In a Dirac–Weyl system on `ℝ^{2n}` [BDeSS08b, §3.2], for a constant `b` in the complex span of the
`𝔣ⱼ𝔣ₖ†` and `1` (`CliffordGens.wittBilinSpan`, which contains `s̃u(n) ⊆ ũ(n)`):

* the anticommutators `{A, ∂̇_z} = A ∂_z + ∑ⱼ 𝔣ⱼ† A ∂_{zⱼ}` and `{A, ∂̇_z†} = A ∂_z† + ∑ⱼ 𝔣ⱼ A ∂_{z̄ⱼ}`,
  the dot marking that `∂` acts on the function only (`anticommDot`, `anticommDotDagger`);
* for `b = 𝔣_p𝔣_q†`: `[b, z] = 𝔣_p z_q`, `[b, z†] = −𝔣_q† z̄_p`, `{[b, z], ∂̇_z} = z_q ∂_{z_p}`,
  `{[b, z†], ∂̇_z†} = −z̄_p ∂_{z̄_q}`, `[∂_z, b] = 𝔣_q† ∂_{z_p}`, `[∂_z†, b] = −𝔣_p ∂_{z̄_q}`;
* **[BDeSS08b, Lemma 13]**: `[∂_z, {[b, z†], ∂̇_z†}] = 0` and `[∂_z, {[b, z], ∂̇_z}] = [∂_z, b]`
  (`hDirac_comm_anticommDotDagger`, `hDirac_comm_anticommDot`);
* **[BDeSS08b, Lemma 14]**, corrected: `[∂_z†, {[b, z], ∂̇_z}] = 0` and
  `[∂_z†, {[b, z†], ∂̇_z†}] = [∂_z†, b]` (`hDiracDagger_comm_anticommDot`,
  `hDiracDagger_comm_anticommDotDagger`); the printed Lemma 14 interchanges `z` and `z†`;
* the operator `dL(b) = {−[b, z], ∂̇_z} + {−[b, z†], ∂̇_z†} + b` of (3.5) commutes with `∂_z` and
  `∂_z†` (`hDirac_comm_dL`, `hDiracDagger_comm_dL`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- `{A, ∂̇_z} = A ∂_z + ∑ⱼ 𝔣ⱼ† A ∂_{zⱼ}`: the derivatives act on the function only. -/
def anticommDot (A : R) : R := A * S.hDirac + ∑ j, S.wittDagger j * A * S.dz j

/-- `{A, ∂̇_z†} = A ∂_z† + ∑ⱼ 𝔣ⱼ A ∂_{z̄ⱼ}`. -/
def anticommDotDagger (A : R) : R := A * S.hDiracDagger + ∑ j, S.witt j * A * S.dzc j

/-- The operator `dL(b) = {−[b, z], ∂̇_z} + {−[b, z†], ∂̇_z†} + b` of [BDeSS08b, (3.5)]. -/
def dL (b : R) : R :=
  S.anticommDot (-(b * S.hz - S.hz * b)) + S.anticommDotDagger (-(b * S.hzDagger - S.hzDagger * b)) + b

private theorem anticommDot_add (A B : R) : S.anticommDot (A + B) = S.anticommDot A + S.anticommDot B := by
  simp only [anticommDot, add_mul, mul_add, sum_add_distrib]
  abel

private theorem anticommDot_smul (c : ℂ) (A : R) : S.anticommDot (c • A) = c • S.anticommDot A := by
  simp only [anticommDot, smul_mul_assoc, mul_smul_comm, smul_add, smul_sum]

private theorem anticommDotDagger_add (A B : R) :
    S.anticommDotDagger (A + B) = S.anticommDotDagger A + S.anticommDotDagger B := by
  simp only [anticommDotDagger, add_mul, mul_add, sum_add_distrib]
  abel

private theorem anticommDotDagger_smul (c : ℂ) (A : R) :
    S.anticommDotDagger (c • A) = c • S.anticommDotDagger A := by
  simp only [anticommDotDagger, smul_mul_assoc, mul_smul_comm, smul_add, smul_sum]

omit [Algebra ℂ R] in
theorem comm_sub_right (T A B : R) :
    T * (A - B) - (A - B) * T = (T * A - A * T) - (T * B - B * T) := by noncomm_ring

/-! ## The generator `𝔣_p𝔣_q†` -/

/-- `E_{pq} = 𝔣_p𝔣_q†`. -/
def wittBilin (p q : Fin n) : R := S.witt p * S.wittDagger q

private theorem wittBilin_mul_witt (p q l : Fin n) :
    S.wittBilin p q * S.witt l = S.witt l * S.wittBilin p q + if q = l then S.witt p else 0 := by
  have h : S.wittDagger q * S.witt l = (if l = q then 1 else 0) - S.witt l * S.wittDagger q :=
    S.gens.wittDagger_mul_witt l q
  have h2 : S.witt p * S.witt l = -(S.witt l * S.witt p) := S.gens.witt_mul_witt p l
  rw [wittBilin, mul_assoc, h, mul_sub, ← mul_assoc, h2]
  by_cases hql : q = l
  · subst hql; simp only [ite_true, mul_one, neg_mul, sub_neg_eq_add, mul_assoc]; abel
  · simp only [hql, Ne.symm hql, ite_false, mul_zero, neg_mul, sub_neg_eq_add, zero_add, add_zero,
      mul_assoc]

private theorem wittBilin_mul_wittDagger (p q l : Fin n) :
    S.wittBilin p q * S.wittDagger l =
      S.wittDagger l * S.wittBilin p q - if p = l then S.wittDagger q else 0 := by
  have h : S.wittDagger q * S.wittDagger l = -(S.wittDagger l * S.wittDagger q) :=
    S.gens.wittDagger_mul_wittDagger q l
  have h2 : S.wittDagger l * S.witt p = (if p = l then 1 else 0) - S.witt p * S.wittDagger l :=
    S.gens.wittDagger_mul_witt p l
  rw [wittBilin, mul_assoc, h, mul_neg, ← mul_assoc, ← mul_assoc]
  rw [show S.witt p * S.wittDagger l = (if p = l then 1 else 0) - S.wittDagger l * S.witt p by
    rw [h2]; abel]
  split_ifs <;> simp [sub_mul, mul_assoc]

private theorem wittBilin_commute_zCoord (p q k : Fin n) :
    S.wittBilin p q * S.zCoord k = S.zCoord k * S.wittBilin p q := by
  rw [wittBilin, mul_assoc, S.wittDagger_commute_zCoord, ← mul_assoc, S.witt_commute_zCoord,
    mul_assoc]

private theorem wittBilin_commute_zcCoord (p q k : Fin n) :
    S.wittBilin p q * S.zcCoord k = S.zcCoord k * S.wittBilin p q := by
  rw [wittBilin, mul_assoc, S.wittDagger_commute_zcCoord, ← mul_assoc, S.witt_commute_zcCoord,
    mul_assoc]

private theorem wittBilin_commute_dz (p q k : Fin n) :
    S.wittBilin p q * S.dz k = S.dz k * S.wittBilin p q := by
  rw [wittBilin, mul_assoc, S.wittDagger_commute_dz, ← mul_assoc, S.witt_commute_dz, mul_assoc]

private theorem wittBilin_commute_dzc (p q k : Fin n) :
    S.wittBilin p q * S.dzc k = S.dzc k * S.wittBilin p q := by
  rw [wittBilin, mul_assoc, S.wittDagger_commute_dzc, ← mul_assoc, S.witt_commute_dzc, mul_assoc]

/-- `[𝔣_p𝔣_q†, z] = 𝔣_p z_q`. -/
private theorem wittBilin_comm_hz (p q : Fin n) :
    S.wittBilin p q * S.hz - S.hz * S.wittBilin p q = S.witt p * S.zCoord q := by
  have h : ∀ l, S.wittBilin p q * (S.witt l * S.zCoord l) - S.witt l * S.zCoord l * S.wittBilin p q
      = if q = l then S.witt p * S.zCoord l else 0 := by
    intro l
    rw [← mul_assoc, S.wittBilin_mul_witt, add_mul, mul_assoc (S.witt l) (S.wittBilin p q),
      mul_assoc (S.witt l) (S.zCoord l), ← S.wittBilin_commute_zCoord]
    split_ifs <;> simp
  simp only [hz, mul_sum, sum_mul, ← sum_sub_distrib, h, sum_ite_eq, mem_univ, ite_true]

/-- `[𝔣_p𝔣_q†, z†] = −𝔣_q† z̄_p`. -/
private theorem wittBilin_comm_hzDagger (p q : Fin n) :
    S.wittBilin p q * S.hzDagger - S.hzDagger * S.wittBilin p q =
      -(S.wittDagger q * S.zcCoord p) := by
  have h : ∀ l, S.wittBilin p q * (S.wittDagger l * S.zcCoord l) -
      S.wittDagger l * S.zcCoord l * S.wittBilin p q
      = if p = l then -(S.wittDagger q * S.zcCoord l) else 0 := by
    intro l
    rw [← mul_assoc, S.wittBilin_mul_wittDagger, sub_mul, mul_assoc (S.wittDagger l) (S.wittBilin p q),
      mul_assoc (S.wittDagger l) (S.zcCoord l), ← S.wittBilin_commute_zcCoord]
    split_ifs <;> simp
  simp only [hzDagger, mul_sum, sum_mul, ← sum_sub_distrib, h, sum_ite_eq, mem_univ, ite_true]

/-- `{𝔣_p z_q, ∂̇_z} = z_q ∂_{z_p}`. -/
private theorem anticommDot_witt_mul_zCoord (p q : Fin n) :
    S.anticommDot (S.witt p * S.zCoord q) = S.zCoord q * S.dz p := by
  have h : ∀ j, S.witt p * S.zCoord q * (S.wittDagger j * S.dz j) +
      S.wittDagger j * (S.witt p * S.zCoord q) * S.dz j =
        if p = j then S.zCoord q * S.dz j else 0 := by
    intro j
    have hw := S.witt_mul_wittDagger_add p j
    rw [show S.witt p * S.zCoord q * (S.wittDagger j * S.dz j) +
        S.wittDagger j * (S.witt p * S.zCoord q) * S.dz j =
        (S.witt p * S.wittDagger j + S.wittDagger j * S.witt p) * S.zCoord q * S.dz j by
      rw [mul_assoc (S.witt p) (S.zCoord q), ← mul_assoc (S.zCoord q), ← S.wittDagger_commute_zCoord]
      noncomm_ring, hw]
    split_ifs <;> simp
  simp only [anticommDot, hDirac, mul_sum, ← sum_add_distrib, h, sum_ite_eq, mem_univ, ite_true]

/-- `{𝔣_q† z̄_p, ∂̇_z†} = z̄_p ∂_{z̄_q}`. -/
private theorem anticommDotDagger_wittDagger_mul_zcCoord (p q : Fin n) :
    S.anticommDotDagger (S.wittDagger q * S.zcCoord p) = S.zcCoord p * S.dzc q := by
  have h : ∀ j, S.wittDagger q * S.zcCoord p * (S.witt j * S.dzc j) +
      S.witt j * (S.wittDagger q * S.zcCoord p) * S.dzc j =
        if j = q then S.zcCoord p * S.dzc j else 0 := by
    intro j
    have hw := S.witt_mul_wittDagger_add j q
    rw [show S.wittDagger q * S.zcCoord p * (S.witt j * S.dzc j) +
        S.witt j * (S.wittDagger q * S.zcCoord p) * S.dzc j =
        (S.wittDagger q * S.witt j + S.witt j * S.wittDagger q) * S.zcCoord p * S.dzc j by
      rw [mul_assoc (S.wittDagger q), ← mul_assoc (S.zcCoord p), ← S.witt_commute_zcCoord]
      noncomm_ring, add_comm (S.wittDagger q * S.witt j), hw]
    split_ifs <;> simp
  simp only [anticommDotDagger, hDiracDagger, mul_sum, ← sum_add_distrib, h, sum_ite_eq',
    mem_univ, ite_true]

/-- `[∂_z, z_q ∂_{z_p}] = 𝔣_q† ∂_{z_p}`. -/
private theorem hDirac_comm_zCoord_mul_dz (p q : Fin n) :
    S.hDirac * (S.zCoord q * S.dz p) - S.zCoord q * S.dz p * S.hDirac = S.wittDagger q * S.dz p := by
  have h : ∀ j, S.wittDagger j * S.dz j * (S.zCoord q * S.dz p) -
      S.zCoord q * S.dz p * (S.wittDagger j * S.dz j) =
        if j = q then S.wittDagger j * S.dz p else 0 := by
    intro j
    have e : S.dz j * (S.zCoord q * S.dz p) =
        S.zCoord q * (S.dz j * S.dz p) + (if j = q then S.dz p else 0) := by
      rw [← mul_assoc, S.dz_mul_zCoord, add_mul, mul_assoc]; split_ifs <;> simp
    have c : S.zCoord q * S.dz p * (S.wittDagger j * S.dz j) =
        S.wittDagger j * (S.zCoord q * (S.dz p * S.dz j)) := by
      simp only [mul_assoc]
      rw [← mul_assoc (S.dz p) (S.wittDagger j), ← S.wittDagger_commute_dz, mul_assoc,
        ← mul_assoc (S.zCoord q) (S.wittDagger j), ← S.wittDagger_commute_zCoord, mul_assoc]
    rw [mul_assoc (S.wittDagger j), e, mul_add, S.dz_comm j p, c]
    split_ifs <;> simp
  simp only [hDirac, sum_mul, mul_sum, ← sum_sub_distrib, h, sum_ite_eq', mem_univ, ite_true]

/-- `[∂_z, z̄_p ∂_{z̄_q}] = 0`. -/
private theorem hDirac_comm_zcCoord_mul_dzc (p q : Fin n) :
    S.hDirac * (S.zcCoord p * S.dzc q) - S.zcCoord p * S.dzc q * S.hDirac = 0 := by
  have h : ∀ j, S.wittDagger j * S.dz j * (S.zcCoord p * S.dzc q) =
      S.zcCoord p * S.dzc q * (S.wittDagger j * S.dz j) := by
    intro j
    rw [mul_assoc, ← mul_assoc (S.dz j), S.dz_mul_zcCoord, mul_assoc, S.dz_mul_dzc,
      ← mul_assoc, ← mul_assoc, S.wittDagger_commute_zcCoord, mul_assoc, mul_assoc,
      ← mul_assoc (S.wittDagger j), S.wittDagger_commute_dzc]
    simp only [mul_assoc]
  simp only [hDirac, sum_mul, mul_sum, h, sub_self]

/-- `[∂_z†, z̄_p ∂_{z̄_q}] = 𝔣_p ∂_{z̄_q}`. -/
private theorem hDiracDagger_comm_zcCoord_mul_dzc (p q : Fin n) :
    S.hDiracDagger * (S.zcCoord p * S.dzc q) - S.zcCoord p * S.dzc q * S.hDiracDagger =
      S.witt p * S.dzc q := by
  have h : ∀ j, S.witt j * S.dzc j * (S.zcCoord p * S.dzc q) -
      S.zcCoord p * S.dzc q * (S.witt j * S.dzc j) =
        if j = p then S.witt j * S.dzc q else 0 := by
    intro j
    have e : S.dzc j * (S.zcCoord p * S.dzc q) =
        S.zcCoord p * (S.dzc j * S.dzc q) + (if j = p then S.dzc q else 0) := by
      rw [← mul_assoc, S.dzc_mul_zcCoord, add_mul, mul_assoc]; split_ifs <;> simp
    have c : S.zcCoord p * S.dzc q * (S.witt j * S.dzc j) =
        S.witt j * (S.zcCoord p * (S.dzc q * S.dzc j)) := by
      simp only [mul_assoc]
      rw [← mul_assoc (S.dzc q) (S.witt j), ← S.witt_commute_dzc, mul_assoc,
        ← mul_assoc (S.zcCoord p) (S.witt j), ← S.witt_commute_zcCoord, mul_assoc]
    rw [mul_assoc (S.witt j), e, mul_add, S.dzc_comm j q, c]
    split_ifs <;> simp
  simp only [hDiracDagger, sum_mul, mul_sum, ← sum_sub_distrib, h, sum_ite_eq', mem_univ, ite_true]

/-- `[∂_z†, z_q ∂_{z_p}] = 0`. -/
private theorem hDiracDagger_comm_zCoord_mul_dz (p q : Fin n) :
    S.hDiracDagger * (S.zCoord q * S.dz p) - S.zCoord q * S.dz p * S.hDiracDagger = 0 := by
  have h : ∀ j, S.witt j * S.dzc j * (S.zCoord q * S.dz p) =
      S.zCoord q * S.dz p * (S.witt j * S.dzc j) := by
    intro j
    rw [mul_assoc, ← mul_assoc (S.dzc j), S.dzc_mul_zCoord, mul_assoc, ← S.dz_mul_dzc,
      ← mul_assoc, ← mul_assoc, S.witt_commute_zCoord, mul_assoc, mul_assoc,
      ← mul_assoc (S.witt j), S.witt_commute_dz]
    simp only [mul_assoc]
  simp only [hDiracDagger, sum_mul, mul_sum, h, sub_self]

/-- `[∂_z, 𝔣_p𝔣_q†] = 𝔣_q† ∂_{z_p}`. -/
private theorem hDirac_comm_wittBilin (p q : Fin n) :
    S.hDirac * S.wittBilin p q - S.wittBilin p q * S.hDirac = S.wittDagger q * S.dz p := by
  have h : ∀ j, S.wittDagger j * S.dz j * S.wittBilin p q - S.wittBilin p q * (S.wittDagger j * S.dz j)
      = if p = j then S.wittDagger q * S.dz j else 0 := by
    intro j
    rw [mul_assoc, ← S.wittBilin_commute_dz, ← mul_assoc, ← mul_assoc, S.wittBilin_mul_wittDagger]
    split_ifs <;> simp [sub_mul]
  simp only [hDirac, sum_mul, mul_sum, ← sum_sub_distrib, h, sum_ite_eq, mem_univ, ite_true]

/-- `[∂_z†, 𝔣_p𝔣_q†] = −𝔣_p ∂_{z̄_q}`. -/
theorem hDiracDagger_comm_wittBilin (p q : Fin n) :
    S.hDiracDagger * S.wittBilin p q - S.wittBilin p q * S.hDiracDagger = -(S.witt p * S.dzc q) := by
  have h : ∀ j, S.witt j * S.dzc j * S.wittBilin p q - S.wittBilin p q * (S.witt j * S.dzc j)
      = if q = j then -(S.witt p * S.dzc j) else 0 := by
    intro j
    rw [mul_assoc, ← S.wittBilin_commute_dzc, ← mul_assoc, ← mul_assoc, S.wittBilin_mul_witt]
    split_ifs <;> simp [add_mul]
  simp only [hDiracDagger, sum_mul, mul_sum, ← sum_sub_distrib, h, sum_ite_eq, mem_univ, ite_true]

/-! ## Lemmas 13–14 and Theorem 2 -/

/-- The four commutator identities of Lemmas 13–14 hold for `b` in the complex span of the
`𝔣ⱼ𝔣ₖ†` and `1`. -/
theorem lemma13_14 {b : R} (hb : b ∈ S.gens.wittBilinSpan) :
    (S.hDirac * S.anticommDotDagger (b * S.hzDagger - S.hzDagger * b) -
        S.anticommDotDagger (b * S.hzDagger - S.hzDagger * b) * S.hDirac = 0) ∧
    (S.hDirac * S.anticommDot (b * S.hz - S.hz * b) - S.anticommDot (b * S.hz - S.hz * b) * S.hDirac
        = S.hDirac * b - b * S.hDirac) ∧
    (S.hDiracDagger * S.anticommDot (b * S.hz - S.hz * b) -
        S.anticommDot (b * S.hz - S.hz * b) * S.hDiracDagger = 0) ∧
    (S.hDiracDagger * S.anticommDotDagger (b * S.hzDagger - S.hzDagger * b) -
        S.anticommDotDagger (b * S.hzDagger - S.hzDagger * b) * S.hDiracDagger =
          S.hDiracDagger * b - b * S.hDiracDagger) := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨p, q⟩, rfl⟩ | rfl
    · rw [show (fun p : Fin n × Fin n => S.gens.witt p.1 * S.gens.wittDagger p.2) (p, q) =
        S.wittBilin p q from rfl]
      rw [S.wittBilin_comm_hz, S.wittBilin_comm_hzDagger, S.hDirac_comm_wittBilin,
        S.hDiracDagger_comm_wittBilin, ← neg_one_smul ℂ (S.wittDagger q * S.zcCoord p),
        S.anticommDotDagger_smul, S.anticommDot_witt_mul_zCoord,
        S.anticommDotDagger_wittDagger_mul_zcCoord]
      simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, S.hDirac_comm_zcCoord_mul_dzc,
        S.hDirac_comm_zCoord_mul_dz, S.hDiracDagger_comm_zCoord_mul_dz,
        S.hDiracDagger_comm_zcCoord_mul_dzc, smul_zero]
      simp
    · simp [anticommDot, anticommDotDagger]
  | zero => simp [anticommDot, anticommDotDagger]
  | add x y _ _ hx hy =>
    have ex : (x + y) * S.hz - S.hz * (x + y) = (x * S.hz - S.hz * x) + (y * S.hz - S.hz * y) := by
      noncomm_ring
    have ey : (x + y) * S.hzDagger - S.hzDagger * (x + y) =
        (x * S.hzDagger - S.hzDagger * x) + (y * S.hzDagger - S.hzDagger * y) := by noncomm_ring
    rw [ex, ey, S.anticommDot_add, S.anticommDotDagger_add]
    obtain ⟨h1, h2, h3, h4⟩ := hx
    obtain ⟨k1, k2, k3, k4⟩ := hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← add_zero 0]; nth_rw 1 [← h1, ← k1]; noncomm_ring
    · rw [show S.hDirac * (x + y) - (x + y) * S.hDirac =
        (S.hDirac * x - x * S.hDirac) + (S.hDirac * y - y * S.hDirac) by noncomm_ring, ← h2, ← k2]
      noncomm_ring
    · rw [← add_zero 0]; nth_rw 1 [← h3, ← k3]; noncomm_ring
    · rw [show S.hDiracDagger * (x + y) - (x + y) * S.hDiracDagger =
        (S.hDiracDagger * x - x * S.hDiracDagger) + (S.hDiracDagger * y - y * S.hDiracDagger) by
          noncomm_ring, ← h4, ← k4]
      noncomm_ring
  | smul c x _ hx =>
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      S.anticommDot_smul, S.anticommDotDagger_smul]
    obtain ⟨h1, h2, h3, h4⟩ := hx
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, h1, h2, h3, h4, smul_zero, and_self]

/-- **Theorem 2** in the operator form of (3.5): `[∂_z, dL(b)] = 0 = [∂_z†, dL(b)]`. -/
theorem hDirac_comm_dL {b : R} (hb : b ∈ S.gens.wittBilinSpan) :
    S.hDirac * S.dL b - S.dL b * S.hDirac = 0 ∧
      S.hDiracDagger * S.dL b - S.dL b * S.hDiracDagger = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := S.lemma13_14 hb
  have e1 : S.anticommDot (-(b * S.hz - S.hz * b)) = -S.anticommDot (b * S.hz - S.hz * b) := by
    rw [← neg_one_smul ℂ, S.anticommDot_smul, neg_one_smul]
  have e2 : S.anticommDotDagger (-(b * S.hzDagger - S.hzDagger * b)) =
      -S.anticommDotDagger (b * S.hzDagger - S.hzDagger * b) := by
    rw [← neg_one_smul ℂ, S.anticommDotDagger_smul, neg_one_smul]
  simp only [dL, e1, e2]
  constructor
  · rw [show ∀ A B : R, S.hDirac * (-A + -B + b) - (-A + -B + b) * S.hDirac =
        -(S.hDirac * A - A * S.hDirac) - (S.hDirac * B - B * S.hDirac) +
          (S.hDirac * b - b * S.hDirac) from fun A B => by noncomm_ring, h1, h2]
    abel
  · rw [show ∀ A B : R, S.hDiracDagger * (-A + -B + b) - (-A + -B + b) * S.hDiracDagger =
        -(S.hDiracDagger * A - A * S.hDiracDagger) - (S.hDiracDagger * B - B * S.hDiracDagger) +
          (S.hDiracDagger * b - b * S.hDiracDagger) from fun A B => by noncomm_ring, h3, h4]
    abel

/-! ## Lemma 12 -/

/-- `{𝔣_p L, ∂̇_z} = L ∂_{z_p}` for a combination `L` of the `z_q`. -/
private theorem anticommDot_witt_mul_sum (p : Fin n) (c : Fin n → ℂ) :
    S.anticommDot (S.witt p * ∑ q, c q • S.zCoord q) = (∑ q, c q • S.zCoord q) * S.dz p := by
  have h : ∀ s : Finset (Fin n), S.anticommDot (S.witt p * ∑ q ∈ s, c q • S.zCoord q) =
      (∑ q ∈ s, c q • S.zCoord q) * S.dz p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [anticommDot]
    | insert q s hq ih =>
      rw [sum_insert hq, mul_add, S.anticommDot_add, ih, mul_smul_comm, S.anticommDot_smul,
        S.anticommDot_witt_mul_zCoord, add_mul, smul_mul_assoc]
  exact h univ

/-- `{𝔣_q† L, ∂̇_z†} = L ∂_{z̄_q}` for a combination `L` of the `z̄_p`. -/
private theorem anticommDotDagger_wittDagger_mul_sum (q : Fin n) (c : Fin n → ℂ) :
    S.anticommDotDagger (S.wittDagger q * ∑ p, c p • S.zcCoord p) =
      (∑ p, c p • S.zcCoord p) * S.dzc q := by
  have h : ∀ s : Finset (Fin n), S.anticommDotDagger (S.wittDagger q * ∑ p ∈ s, c p • S.zcCoord p) =
      (∑ p ∈ s, c p • S.zcCoord p) * S.dzc q := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [anticommDotDagger]
    | insert p s hp ih =>
      rw [sum_insert hp, mul_add, S.anticommDotDagger_add, ih, mul_smul_comm,
        S.anticommDotDagger_smul, S.anticommDotDagger_wittDagger_mul_zcCoord, add_mul,
        smul_mul_assoc]
  exact h univ

/-- **[BDeSS08b, Lemma 12]**, the Wirtinger reading: for `b` in the complex span of the `𝔣ⱼ𝔣ₖ†`
and `1` (which contains `s̃u(n)`), `[b, z] = ∑ₚ 𝔣ₚ Lₚ` with `Lₚ` linear in `z`, and
`{[b, z], ∂̇_z} = ∑ₚ Lₚ ∂_{zₚ}`, the derivative of `g` in the direction of the `h`-vector `[b, z]`;
likewise `[b, z†] = ∑_q 𝔣_q† L'_q` with `L'_q` linear in `z̄` and `{[b, z†], ∂̇_z†} = ∑_q L'_q ∂_{z̄_q}`. -/
private theorem comm_hz_eq_sum {b : R} (hb : b ∈ S.gens.wittBilinSpan) :
    ∃ c d : Fin n → Fin n → ℂ,
      b * S.hz - S.hz * b = ∑ p, S.witt p * ∑ q, c p q • S.zCoord q ∧
      b * S.hzDagger - S.hzDagger * b = ∑ q, S.wittDagger q * ∑ p, d q p • S.zcCoord p := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨p₀, q₀⟩, rfl⟩ | hx
    · refine ⟨fun p q => if p = p₀ ∧ q = q₀ then 1 else 0, fun q p => if p = p₀ ∧ q = q₀ then -1 else 0,
        ?_, ?_⟩
      · change S.wittBilin p₀ q₀ * S.hz - S.hz * S.wittBilin p₀ q₀ = _
        rw [S.wittBilin_comm_hz]
        simp [ite_smul, Finset.sum_ite_eq', ite_and]
      · change S.wittBilin p₀ q₀ * S.hzDagger - S.hzDagger * S.wittBilin p₀ q₀ = _
        rw [S.wittBilin_comm_hzDagger]
        simp [ite_smul, Finset.sum_ite_eq', ite_and]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨0, 0, by simp, by simp⟩
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, d, h1, h2⟩ := hx
    obtain ⟨c', d', h1', h2'⟩ := hy
    refine ⟨c + c', d + d', ?_, ?_⟩
    · rw [show (x + y) * S.hz - S.hz * (x + y) = (x * S.hz - S.hz * x) + (y * S.hz - S.hz * y) by
        noncomm_ring, h1, h1', ← sum_add_distrib]
      simp [add_smul, sum_add_distrib, mul_add]
    · rw [show (x + y) * S.hzDagger - S.hzDagger * (x + y) =
          (x * S.hzDagger - S.hzDagger * x) + (y * S.hzDagger - S.hzDagger * y) by
        noncomm_ring, h2, h2', ← sum_add_distrib]
      simp [add_smul, sum_add_distrib, mul_add]
  | smul a x _ hx =>
    obtain ⟨c, d, h1, h2⟩ := hx
    refine ⟨a • c, a • d, ?_, ?_⟩
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h1, smul_sum]
      exact sum_congr rfl fun p _ => by
        rw [← mul_smul_comm, smul_sum]; simp only [smul_smul, Pi.smul_apply, smul_eq_mul]
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h2, smul_sum]
      exact sum_congr rfl fun p _ => by
        rw [← mul_smul_comm, smul_sum]; simp only [smul_smul, Pi.smul_apply, smul_eq_mul]

/-- **[BDeSS08b, Lemma 12]**: `{−[b, z], ∂̇_z} = ∑ₚ (−Lₚ) ∂_{zₚ}` and
`{−[b, z†], ∂̇_z†} = ∑_q (−L'_q) ∂_{z̄_q}`, for `[b, z] = ∑ₚ 𝔣ₚ Lₚ`, `[b, z†] = ∑_q 𝔣_q† L'_q`. -/
theorem lemma12 {b : R} (hb : b ∈ S.gens.wittBilinSpan) :
    ∃ c d : Fin n → Fin n → ℂ,
      -(b * S.hz - S.hz * b) = ∑ p, S.witt p * ∑ q, -c p q • S.zCoord q ∧
      S.anticommDot (-(b * S.hz - S.hz * b)) = ∑ p, (∑ q, -c p q • S.zCoord q) * S.dz p ∧
      -(b * S.hzDagger - S.hzDagger * b) = ∑ q, S.wittDagger q * ∑ p, -d q p • S.zcCoord p ∧
      S.anticommDotDagger (-(b * S.hzDagger - S.hzDagger * b)) =
        ∑ q, (∑ p, -d q p • S.zcCoord p) * S.dzc q := by
  obtain ⟨c, d, h1, h2⟩ := S.comm_hz_eq_sum hb
  have e1 : -(b * S.hz - S.hz * b) = ∑ p, S.witt p * ∑ q, -c p q • S.zCoord q := by
    rw [h1, ← sum_neg_distrib]
    simp [neg_smul, sum_neg_distrib, mul_neg]
  have e2 : -(b * S.hzDagger - S.hzDagger * b) = ∑ q, S.wittDagger q * ∑ p, -d q p • S.zcCoord p := by
    rw [h2, ← sum_neg_distrib]
    simp [neg_smul, sum_neg_distrib, mul_neg]
  refine ⟨c, d, e1, ?_, e2, ?_⟩
  · rw [e1]
    have := map_sum (⟨⟨S.anticommDot, S.anticommDot_add⟩, S.anticommDot_smul⟩ : R →ₗ[ℂ] R)
      (fun p => S.witt p * ∑ q, -c p q • S.zCoord q) univ
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this]
    exact sum_congr rfl fun p _ => S.anticommDot_witt_mul_sum p _
  · rw [e2]
    have := map_sum (⟨⟨S.anticommDotDagger, S.anticommDotDagger_add⟩, S.anticommDotDagger_smul⟩ :
      R →ₗ[ℂ] R) (fun q => S.wittDagger q * ∑ p, -d q p • S.zcCoord p) univ
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this]
    exact sum_congr rfl fun q _ => S.anticommDotDagger_wittDagger_mul_sum q _

end DiracWeylSystem

end ClassicalAnalysis

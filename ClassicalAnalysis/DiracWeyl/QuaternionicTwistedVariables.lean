/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicHermitianDirac
public import ClassicalAnalysis.DiracWeyl.SymplecticHarmonic
public import ClassicalAnalysis.Algebra.SymplecticWitt

/-!
# The twisted Hermitean variables and the operators `𝓔`, `𝓔†`

[BDeSELS14b, §3, pp. 7–9]. In a Dirac–Weyl system `S` on `ℝ^{4p}`, complex dimension `p + p`
(the complex indices `Fin.castAdd p k`, `Fin.natAdd p k` are the paper's `z_{2k−1}`, `z_{2k}`):

* the images `M[z] = ∑ⱼ M[𝔣ⱼ] zⱼ`, `M[z†] = ∑ⱼ M[𝔣ⱼ†] z̄ⱼ` of the Hermitean vector variables
  (`twistHz`, `twistHzDagger`), the companions of `M[∂_z]`, `M[∂_z†]` (`twistHDirac`,
  `twistHDiracDagger` of `QuaternionicHermitianDirac.lean`); for `M = 𝕁` the twisted variables
  `z^J = ∑ₖ 𝔣†_{2k−1} z_{2k} − 𝔣†_{2k} z_{2k−1}`, `z^{†J} = ∑ₖ 𝔣_{2k−1} z̄_{2k} − 𝔣_{2k} z̄_{2k−1}`
  (`twistHz_twistJ`, `twistHzDagger_twistJ`);
* **Lemma 2**: `{z^J, z^{†J}} = |z|²`, `{∂_z^J, ∂_z^{†J}} = ¼Δ`, `{∂_z^J, z^J} = E_z + 2p − β`,
  `{∂_z^{†J}, z^{†J}} = E_{z̄} + β`, `{∂_z^J, z^{†J}} = 0 = {∂_z^{†J}, z^J}`
  (`twisted_anticomm_relations`);
* the operators `𝓔 = ∑ₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}`,
  `𝓔† = ∑ₖ z̄_{2k}∂_{z_{2k−1}} − z̄_{2k−1}∂_{z_{2k}}` of the system (`sympE`, `sympEDagger`) and the
  displays of p. 9: `𝓔 = {∂_z^{†J}, z}`, `𝓔† = −{∂_z^J, z†}`, `{∂_z†, z^J} = −𝓔`,
  `{∂_z, z^{†J}} = 𝓔†` (`mixed_anticomm_relations`); in the polynomial model they are the
  `sympE`, `sympEDagger` of `SymplecticHarmonic.lean` (`hPolyDW_sympE`, `hPolyDW_sympEDagger`);
* Definitions 1 and 2: Hermitean and quaternionic monogenicity (`IsHermitianMonogenic`,
  `isQuaternionicMonogenic_iff_isHermitianMonogenic`).

**Signs.** The library's Witt basis is the negative of the paper's (see
`QuaternionicHermitianDirac.lean`), so `z`, `z†`, `∂_z`, `∂_z†` and their `𝕁`-twists are the
negatives of the paper's. Every relation here is quadratic in them, so all hold exactly as
printed. Lemma 1 is in `HermitianDiracWeyl.lean` (`hz_mul_hzDagger_add`, `laplacian_eq`,
`hz_mul_hDirac_add`, `hzDagger_mul_hDiracDagger_add`, `hzDagger_mul_hDirac_add`,
`hz_mul_hDiracDagger_add`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

/-! ## Definition 1: Hermitean monogenicity -/

section HermitianMonogenic

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))
  {V : Type*} [AddCommGroup V] [Module R V]

/-- **[BDeSELS14b, Definition 1]: Hermitean monogenicity**, `∂_z F = 0 = ∂_z† F`. -/
def IsHermitianMonogenic (F : V) : Prop := S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0

end HermitianMonogenic

/-! ## The twisted Hermitean variables -/

section Twist

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **`M[z] = ∑ⱼ M[𝔣ⱼ] zⱼ`**: `M` applied to the vector parts of `z = ∑ⱼ 𝔣ⱼ zⱼ`
[BDeSELS14b, §3]; `z^J = 𝕁_{4p}[z]` for `M = 𝕁`. -/
def twistHz (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) : R :=
  ∑ j, S.twistWitt M j * S.zCoord j

/-- **`M[z†] = ∑ⱼ M[𝔣ⱼ†] z̄ⱼ`** [BDeSELS14b, §3]; `z^{†J} = 𝕁_{4p}[z†]` for `M = 𝕁`. -/
def twistHzDagger (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) : R :=
  ∑ j, S.twistWittDagger M j * S.zcCoord j

/-- `1[z] = z`. -/
private theorem twistHz_one : S.twistHz 1 = S.hz := by
  simp only [twistHz, twistWitt_one, hz]

/-- `1[z†] = z†`. -/
private theorem twistHzDagger_one : S.twistHzDagger 1 = S.hzDagger := by
  simp only [twistHzDagger, twistWittDagger_one, hzDagger]

end Twist

/-! ## The Witt basis as a Grassmann dual pair -/

section WittPair

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **The Witt basis `𝔣ⱼ`, `𝔣ⱼ†` of the system as a Grassmann dual pair**, so that the operators
`P`, `Q`, `β` of `SymplecticWitt.lean` act in the system's ring. -/
def wittPair : GrassmannDualPair R n where
  f := S.witt
  fp := S.wittDagger
  f_anticomm := S.witt_anticomm
  fp_anticomm := S.wittDagger_anticomm
  duality := S.witt_mul_wittDagger_add

@[simp] theorem wittPair_f : S.wittPair.f = S.witt := rfl

@[simp] theorem wittPair_fp : S.wittPair.fp = S.wittDagger := rfl

end WittPair

section Quaternionic

variable {R : Type*} [Ring R] {p : ℕ}

/-- The family `v` re-indexed by the pairing `2k − 1 ↔ 2k` of `𝕁`, with a sign:
`(J v)_{2k−1} = v_{2k}`, `(J v)_{2k} = −v_{2k−1}`. -/
private def jTw (v : Fin (p + p) → R) : Fin (p + p) → R :=
  Fin.append (fun k => v (Fin.natAdd p k)) (fun k => -v (Fin.castAdd p k))

private theorem jTw_castAdd (v : Fin (p + p) → R) (k : Fin p) :
    jTw v (Fin.castAdd p k) = v (Fin.natAdd p k) := Fin.append_left _ _ _

private theorem jTw_natAdd (v : Fin (p + p) → R) (k : Fin p) :
    jTw v (Fin.natAdd p k) = -v (Fin.castAdd p k) := Fin.append_right _ _ _

private theorem sum_mul_jTw (a v : Fin (p + p) → R) :
    ∑ j, a j * jTw v j =
      ∑ k, (a (Fin.castAdd p k) * v (Fin.natAdd p k) - a (Fin.natAdd p k) * v (Fin.castAdd p k)) := by
  rw [Fin.sum_univ_add, ← sum_add_distrib]
  simp only [jTw_castAdd, jTw_natAdd, mul_neg, sub_eq_add_neg]

private theorem sum_jTw_mul (u v : Fin (p + p) → R) :
    ∑ j, jTw u j * v j =
      ∑ k, (u (Fin.natAdd p k) * v (Fin.castAdd p k) - u (Fin.castAdd p k) * v (Fin.natAdd p k)) := by
  rw [Fin.sum_univ_add, ← sum_add_distrib]
  simp only [jTw_castAdd, jTw_natAdd, neg_mul, sub_eq_add_neg]

private theorem sum_jTw_mul_jTw (u v : Fin (p + p) → R) :
    ∑ j, jTw u j * jTw v j = ∑ j, u j * v j := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, add_comm]
  simp only [jTw_castAdd, jTw_natAdd, neg_mul_neg]

private theorem jTw_commute_of {x : R} {v : Fin (p + p) → R} (h : ∀ a, x * v a = v a * x)
    (j : Fin (p + p)) : jTw v j * x = x * jTw v j := by
  induction j using Fin.addCases <;>
    simp only [jTw_castAdd, jTw_natAdd, neg_mul, mul_neg, h]

open CliffordGens (castAdd_ne_natAdd natAdd_ne_castAdd castAdd_eq_castAdd_iff) in
private theorem jTw_mul_jTw {u v : Fin (p + p) → R} {c : R}
    (h : ∀ a b, u a * v b = v b * u a + if a = b then c else 0) (j k : Fin (p + p)) :
    jTw u j * jTw v k = jTw v k * jTw u j + if j = k then c else 0 := by
  induction j using Fin.addCases <;> induction k using Fin.addCases <;>
    simp only [jTw_castAdd, jTw_natAdd, neg_mul, mul_neg, neg_neg, h, Fin.natAdd_inj,
      castAdd_eq_castAdd_iff, castAdd_ne_natAdd, natAdd_ne_castAdd, ite_false, add_zero]

private theorem jTw_commute {u v : Fin (p + p) → R} (h : ∀ a b, u a * v b = v b * u a)
    (j k : Fin (p + p)) : jTw u j * jTw v k = jTw v k * jTw u j := by
  induction j using Fin.addCases <;> induction k using Fin.addCases <;>
    simp only [jTw_castAdd, jTw_natAdd, neg_mul, mul_neg, neg_neg, h]

omit [Ring R] in
/-- `{∑ aⱼPⱼ, ∑ bₖQₖ} = ∑ⱼₖ (aⱼbₖ[Pⱼ, Qₖ] + {aⱼ, bₖ} QₖPⱼ)` when `a` commutes with `Q` and `b`
with `P`. -/
private theorem sum_mul_sum_anticomm' {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    (a b P Q : ι → R) (hbP : ∀ j k, P j * b k = b k * P j) (haQ : ∀ j k, Q k * a j = a j * Q k) :
    (∑ j, a j * P j) * (∑ k, b k * Q k) + (∑ k, b k * Q k) * (∑ j, a j * P j) =
      ∑ j, ∑ k, (a j * b k * (P j * Q k - Q k * P j) + (a j * b k + b k * a j) * (Q k * P j)) := by
  rw [sum_mul_sum, sum_mul_sum, sum_comm (f := fun k j => b k * Q k * (a j * P j)),
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have e1 : a j * P j * (b k * Q k) = a j * b k * (P j * Q k) := by
    rw [mul_assoc, ← mul_assoc (P j), hbP]; simp only [mul_assoc]
  have e2 : b k * Q k * (a j * P j) = b k * a j * (Q k * P j) := by
    rw [mul_assoc, ← mul_assoc (Q k), haQ]; simp only [mul_assoc]
  rw [e1, e2]
  noncomm_ring

/-- `∑ⱼₖ {aⱼ, bₖ} Pⱼₖ = ∑ⱼ Pⱼⱼ` for `{aⱼ, bₖ} = δⱼₖ`. -/
private theorem sum_sum_delta {P c : Fin (p + p) → Fin (p + p) → R}
    (hc : ∀ j k, c j k = if k = j then 1 else 0) :
    ∑ j, ∑ k, c j k * P j k = ∑ j, P j j := by
  simp_rw [hc, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

private theorem sum_sum_delta' {P c : Fin (p + p) → Fin (p + p) → R}
    (hc : ∀ j k, c j k = if j = k then 1 else 0) :
    ∑ j, ∑ k, c j k * P j k = ∑ j, P j j := by
  simp_rw [hc, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

variable [Algebra ℂ R]

/-! ## The operators `𝓔`, `𝓔†` of the system -/

section SympE

variable (S : DiracWeylSystem R (p + p + (p + p)))

/-- **`𝓔 = ∑ₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}`** [BDeSELS14b, §3, p. 9]. -/
def sympE : R :=
  ∑ k, (S.zCoord (Fin.castAdd p k) * S.dzc (Fin.natAdd p k) -
    S.zCoord (Fin.natAdd p k) * S.dzc (Fin.castAdd p k))

/-- **`𝓔† = ∑ₖ z̄_{2k}∂_{z_{2k−1}} − z̄_{2k−1}∂_{z_{2k}}`** [BDeSELS14b, §3, p. 9]. -/
def sympEDagger : R :=
  ∑ k, (S.zcCoord (Fin.natAdd p k) * S.dz (Fin.castAdd p k) -
    S.zcCoord (Fin.castAdd p k) * S.dz (Fin.natAdd p k))

end SympE

variable [Algebra ℝ R] (S : DiracWeylSystem R (p + p + (p + p)))

/-- **[BDeSELS14b, §3, p. 8]: `z^J = 𝕁_{4p}[z] = ∑ₖ 𝔣†_{2k−1} z_{2k} − 𝔣†_{2k} z_{2k−1}`**
(the same form in the library's Witt basis, the negative of the paper's). -/
theorem twistHz_twistJ :
    S.twistHz (twistJ p) =
      ∑ k, (S.wittDagger (Fin.castAdd p k) * S.zCoord (Fin.natAdd p k) -
        S.wittDagger (Fin.natAdd p k) * S.zCoord (Fin.castAdd p k)) := by
  rw [twistHz, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [(S.twistWitt_twistJ j).1, (S.twistWitt_twistJ j).2.1, neg_mul]
  abel

/-- **[BDeSELS14b, §3, p. 8]: `z^{†J} = 𝕁_{4p}[z†] = ∑ₖ 𝔣_{2k−1} z̄_{2k} − 𝔣_{2k} z̄_{2k−1}`**
(the bars are printed on the page; the text layer drops them). -/
theorem twistHzDagger_twistJ :
    S.twistHzDagger (twistJ p) =
      ∑ k, (S.witt (Fin.castAdd p k) * S.zcCoord (Fin.natAdd p k) -
        S.witt (Fin.natAdd p k) * S.zcCoord (Fin.castAdd p k)) := by
  rw [twistHzDagger, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [(S.twistWitt_twistJ j).2.2.1, (S.twistWitt_twistJ j).2.2.2, neg_mul]
  abel

private theorem twistHz_eq : S.twistHz (twistJ p) = ∑ j, S.wittDagger j * jTw S.zCoord j := by
  rw [twistHz_twistJ, sum_mul_jTw]

private theorem twistHzDagger_eq :
    S.twistHzDagger (twistJ p) = ∑ j, S.witt j * jTw S.zcCoord j := by
  rw [twistHzDagger_twistJ, sum_mul_jTw]

private theorem twistHDirac_eq' : S.twistHDirac (twistJ p) = ∑ j, S.witt j * jTw S.dz j := by
  rw [twistHDirac_twistJ, sum_mul_jTw]

private theorem twistHDiracDagger_eq' :
    S.twistHDiracDagger (twistJ p) = ∑ j, S.wittDagger j * jTw S.dzc j := by
  rw [twistHDiracDagger_twistJ, sum_mul_jTw]

omit [Algebra ℝ R] in
private theorem wittDagger_mul_witt_add (j k : Fin (p + p)) :
    S.wittDagger j * S.witt k + S.witt k * S.wittDagger j = if k = j then 1 else 0 := by
  rw [add_comm, S.witt_mul_wittDagger_add]

/-! ## Lemma 2 -/

/-- **[BDeSELS14b, Lemma 2]**: `{z^J, z^{†J}} = |z|²`. -/
theorem twistHz_mul_twistHzDagger_add :
    S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) +
      S.twistHzDagger (twistJ p) * S.twistHz (twistJ p) = S.hNormSq := by
  rw [twistHz_eq, twistHzDagger_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.witt_commute_zCoord k a) j)
    (fun j k => (jTw_commute_of (fun a => S.wittDagger_commute_zcCoord j a) k))
    (jTw_commute S.zCoord_mul_zcCoord),
    sum_sum_delta (P := fun j k => jTw S.zCoord j * jTw S.zcCoord k) (S.wittDagger_mul_witt_add),
    sum_jTw_mul_jTw, hNormSq]

/-- **[BDeSELS14b, Lemma 2]**: `{∂_z^J, ∂_z^{†J}} = ¼Δ`. -/
theorem twistHDirac_mul_twistHDiracDagger_add :
    S.twistHDirac (twistJ p) * S.twistHDiracDagger (twistJ p) +
      S.twistHDiracDagger (twistJ p) * S.twistHDirac (twistJ p) = (1 / 4 : ℂ) • S.laplacian := by
  have h1 : S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac = ∑ j, S.dz j * S.dzc j := by
    rw [hDirac, hDiracDagger, sum_mul_sum_anticomm _ _ _ _
      (fun j k => (S.witt_commute_dz k j).symm) (fun j k => (S.wittDagger_commute_dzc j k).symm)
      S.dz_mul_dzc]
    exact sum_sum_delta (P := fun j k => S.dz j * S.dzc k) S.wittDagger_mul_witt_add
  rw [laplacian_eq, smul_smul, show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_smul, h1,
    twistHDirac_eq', twistHDiracDagger_eq', sum_mul_sum_anticomm _ _ _ _
      (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_dz k a) j)
      (fun j k => jTw_commute_of (fun a => S.witt_commute_dzc j a) k)
      (jTw_commute S.dz_mul_dzc),
    sum_sum_delta' (P := fun j k => jTw S.dz j * jTw S.dzc k) S.witt_mul_wittDagger_add,
    sum_jTw_mul_jTw]

omit [Algebra ℝ R] in
/-- `∑ⱼ 𝔣ⱼ𝔣ⱼ† = n − β`. -/
private theorem sum_witt_mul_wittDagger' :
    ∑ j, S.witt j * S.wittDagger j = ((p + p : ℕ) : R) - S.spinEuler := by
  have h : ∀ j, S.witt j * S.wittDagger j = 1 - S.wittDagger j * S.witt j := fun j => by
    have := S.witt_mul_wittDagger_add j j
    simp only [↓reduceIte] at this
    rw [← this]; abel
  simp_rw [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_one, spinEuler]

/-- **[BDeSELS14b, Lemma 2]**: `{∂_z^J, z^J} = E_z + 2p − β`. -/
theorem twistHDirac_mul_twistHz_add :
    S.twistHDirac (twistJ p) * S.twistHz (twistJ p) +
      S.twistHz (twistJ p) * S.twistHDirac (twistJ p) =
        S.hEuler + ((p + p : ℕ) : R) - S.spinEuler := by
  rw [twistHDirac_eq', twistHz_eq, sum_mul_sum_anticomm' _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_dz k a) j)
    (fun j k => jTw_commute_of (fun a => S.witt_commute_zCoord j a) k)]
  have hc := jTw_mul_jTw (u := S.dz) (v := S.zCoord) (c := 1) S.dz_mul_zCoord
  simp only [hc, add_sub_cancel_left, S.witt_mul_wittDagger_add, mul_ite, ite_mul, mul_one,
    one_mul, mul_zero, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [sum_witt_mul_wittDagger', sum_jTw_mul_jTw, hEuler]
  abel

/-- **[BDeSELS14b, Lemma 2]**: `{∂_z^{†J}, z^{†J}} = E_{z̄} + β`. -/
theorem twistHDiracDagger_mul_twistHzDagger_add :
    S.twistHDiracDagger (twistJ p) * S.twistHzDagger (twistJ p) +
      S.twistHzDagger (twistJ p) * S.twistHDiracDagger (twistJ p) =
        S.hEulerDagger + S.spinEuler := by
  rw [twistHDiracDagger_eq', twistHzDagger_eq, sum_mul_sum_anticomm' _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.witt_commute_dzc k a) j)
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_zcCoord j a) k)]
  have hc := jTw_mul_jTw (u := S.dzc) (v := S.zcCoord) (c := 1) S.dzc_mul_zcCoord
  simp only [hc, add_sub_cancel_left, S.wittDagger_mul_witt_add, mul_ite, ite_mul, mul_one,
    one_mul, mul_zero, zero_mul, sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  rw [sum_jTw_mul_jTw, hEulerDagger, spinEuler, add_comm]

/-- **[BDeSELS14b, Lemma 2]**: `{∂_z^J, z^{†J}} = 0`. -/
theorem twistHDirac_mul_twistHzDagger_add :
    S.twistHDirac (twistJ p) * S.twistHzDagger (twistJ p) +
      S.twistHzDagger (twistJ p) * S.twistHDirac (twistJ p) = 0 := by
  rw [twistHDirac_eq', twistHzDagger_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.witt_commute_dz k a) j)
    (fun j k => jTw_commute_of (fun a => S.witt_commute_zcCoord j a) k)
    (jTw_commute S.dz_mul_zcCoord)]
  simp [S.witt_anticomm]

/-- **[BDeSELS14b, Lemma 2]**: `{∂_z^{†J}, z^J} = 0`. -/
theorem twistHDiracDagger_mul_twistHz_add :
    S.twistHDiracDagger (twistJ p) * S.twistHz (twistJ p) +
      S.twistHz (twistJ p) * S.twistHDiracDagger (twistJ p) = 0 := by
  rw [twistHDiracDagger_eq', twistHz_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_dzc k a) j)
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_zCoord j a) k)
    (jTw_commute S.dzc_mul_zCoord)]
  simp [S.wittDagger_anticomm]

/-- **[BDeSELS14b, Lemma 2]: the anticommutators of the twisted Hermitean variables and Dirac
operators** `z^J = 𝕁[z]`, `z^{†J} = 𝕁[z†]`, `∂_z^J = 𝕁[∂_z]`, `∂_z^{†J} = 𝕁[∂_z†]`:
`{z^J, z^{†J}} = |z|²`, `{∂_z^J, ∂_z^{†J}} = ¼Δ`, `{∂_z^J, z^J} = E_z + 2p − β`,
`{∂_z^{†J}, z^{†J}} = E_{z̄} + β`, `{∂_z^J, z^{†J}} = 0 = {∂_z^{†J}, z^J}`; as printed (the
library's signs of `z`, `∂_z`, … are the negatives of the paper's, and the relations are
quadratic). -/
theorem twisted_anticomm_relations :
    S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHz (twistJ p) = S.hNormSq ∧
      S.twistHDirac (twistJ p) * S.twistHDiracDagger (twistJ p) +
        S.twistHDiracDagger (twistJ p) * S.twistHDirac (twistJ p) = (1 / 4 : ℂ) • S.laplacian ∧
      S.twistHDirac (twistJ p) * S.twistHz (twistJ p) +
        S.twistHz (twistJ p) * S.twistHDirac (twistJ p) =
          S.hEuler + ((p + p : ℕ) : R) - S.spinEuler ∧
      S.twistHDiracDagger (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHDiracDagger (twistJ p) =
          S.hEulerDagger + S.spinEuler ∧
      S.twistHDirac (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHDirac (twistJ p) = 0 ∧
      S.twistHDiracDagger (twistJ p) * S.twistHz (twistJ p) +
        S.twistHz (twistJ p) * S.twistHDiracDagger (twistJ p) = 0 :=
  ⟨S.twistHz_mul_twistHzDagger_add, S.twistHDirac_mul_twistHDiracDagger_add,
    S.twistHDirac_mul_twistHz_add, S.twistHDiracDagger_mul_twistHzDagger_add,
    S.twistHDirac_mul_twistHzDagger_add, S.twistHDiracDagger_mul_twistHz_add⟩

/-! ## The mixed anticommutators: `𝓔`, `𝓔†` -/

/-- **[BDeSELS14b, §3, p. 9]**: `𝓔 = {∂_z^{†J}, z}`. -/
theorem twistHDiracDagger_mul_hz_add :
    S.twistHDiracDagger (twistJ p) * S.hz + S.hz * S.twistHDiracDagger (twistJ p) = S.sympE := by
  rw [twistHDiracDagger_eq', hz, sum_mul_sum_anticomm _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.witt_commute_dzc k a) j)
    (fun j k => (S.wittDagger_commute_zCoord j k).symm)
    (fun j k => by
      induction j using Fin.addCases <;>
        simp only [jTw_castAdd, jTw_natAdd, neg_mul, mul_neg, S.dzc_mul_zCoord]),
    sum_sum_delta (P := fun j k => jTw S.dzc j * S.zCoord k) (S.wittDagger_mul_witt_add),
    sum_jTw_mul, sympE]
  refine sum_congr rfl fun k _ => ?_
  rw [S.dzc_mul_zCoord, S.dzc_mul_zCoord]

/-- **[BDeSELS14b, §3, p. 9]**: `𝓔† = −{∂_z^J, z†}`. -/
theorem twistHDirac_mul_hzDagger_add :
    S.twistHDirac (twistJ p) * S.hzDagger + S.hzDagger * S.twistHDirac (twistJ p) =
      -S.sympEDagger := by
  rw [twistHDirac_eq', hzDagger, sum_mul_sum_anticomm _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_dz k a) j)
    (fun j k => (S.witt_commute_zcCoord j k).symm)
    (fun j k => by
      induction j using Fin.addCases <;>
        simp only [jTw_castAdd, jTw_natAdd, neg_mul, mul_neg, S.dz_mul_zcCoord]),
    sum_sum_delta' (P := fun j k => jTw S.dz j * S.zcCoord k) S.witt_mul_wittDagger_add,
    sum_jTw_mul, sympEDagger, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [S.dz_mul_zcCoord, S.dz_mul_zcCoord]
  abel

/-- **[BDeSELS14b, §3, p. 9]**: `{∂_z†, z^J} = −𝓔`. -/
theorem hDiracDagger_mul_twistHz_add :
    S.hDiracDagger * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hDiracDagger = -S.sympE := by
  rw [hDiracDagger, twistHz_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.wittDagger_commute_dzc k j).symm)
    (fun j k => jTw_commute_of (fun a => S.witt_commute_zCoord j a) k)
    (fun j k => by
      induction k using Fin.addCases <;>
        simp only [jTw_castAdd, jTw_natAdd, neg_mul, mul_neg, S.dzc_mul_zCoord]),
    sum_sum_delta' (P := fun j k => S.dzc j * jTw S.zCoord k) S.witt_mul_wittDagger_add,
    sum_mul_jTw, sympE, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [S.dzc_mul_zCoord, S.dzc_mul_zCoord]
  abel

/-- **[BDeSELS14b, §3, p. 9]**: `{∂_z, z^{†J}} = 𝓔†`. -/
theorem hDirac_mul_twistHzDagger_add :
    S.hDirac * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hDirac =
      S.sympEDagger := by
  rw [hDirac, twistHzDagger_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.witt_commute_dz k j).symm)
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_zcCoord j a) k)
    (fun j k => by
      induction k using Fin.addCases <;>
        simp only [jTw_castAdd, jTw_natAdd, neg_mul, mul_neg, S.dz_mul_zcCoord]),
    sum_sum_delta (P := fun j k => S.dz j * jTw S.zcCoord k) (S.wittDagger_mul_witt_add),
    sum_mul_jTw, sympEDagger]
  refine sum_congr rfl fun k _ => ?_
  rw [S.dz_mul_zcCoord, S.dz_mul_zcCoord]

/-- **[BDeSELS14b, §3, p. 9]: the operators `𝓔`, `𝓔†` as mixed anticommutators**:
`𝓔 = {∂_z^{†J}, z}`, `𝓔† = −{∂_z^J, z†}`, `{∂_z†, z^J} = −𝓔`, `{∂_z, z^{†J}} = 𝓔†`, with
`𝓔 = ∑ₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}`, `𝓔† = ∑ₖ z̄_{2k}∂_{z_{2k−1}} − z̄_{2k−1}∂_{z_{2k}}`
(`sympE`, `sympEDagger`; the printed `−∑ₖ z̄_{2k−1}∂_{z_{2k}} − z̄_{2k}∂_{z_{2k−1}}` read with the
minus sign applied to the whole sum). -/
theorem mixed_anticomm_relations :
    S.twistHDiracDagger (twistJ p) * S.hz + S.hz * S.twistHDiracDagger (twistJ p) = S.sympE ∧
      -(S.twistHDirac (twistJ p) * S.hzDagger + S.hzDagger * S.twistHDirac (twistJ p)) =
        S.sympEDagger ∧
      S.hDiracDagger * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hDiracDagger =
        -S.sympE ∧
      S.hDirac * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hDirac =
        S.sympEDagger :=
  ⟨S.twistHDiracDagger_mul_hz_add, by rw [twistHDirac_mul_hzDagger_add, neg_neg],
    S.hDiracDagger_mul_twistHz_add, S.hDirac_mul_twistHzDagger_add⟩

/-! ## The multiplicative operators `P`, `Q` and the remaining anticommutators -/

omit [Algebra ℝ R] in
/-- **`P = ∑ⱼ 𝔣_{2j}𝔣_{2j−1}`** of the system [BDeSELS15, §3] (the same in the library's Witt
basis, the negative of the paper's: `P` is quadratic). -/
theorem sympP_eq : S.wittPair.sympP =
    ∑ j, S.witt (Fin.natAdd p j) * S.witt (Fin.castAdd p j) := rfl

omit [Algebra ℝ R] in
/-- **`Q = ∑ⱼ 𝔣_{2j−1}†𝔣_{2j}†`** of the system [BDeSELS15, §3]. -/
theorem sympQ_eq : S.wittPair.sympQ =
    ∑ j, S.wittDagger (Fin.castAdd p j) * S.wittDagger (Fin.natAdd p j) := rfl

omit [Algebra ℝ R] in
/-- **`[P, Q] = p − β`** in the system ([BDeSELS14, Lemma 1]). -/
theorem wittPair_sympP_comm_sympQ :
    S.wittPair.sympP * S.wittPair.sympQ - S.wittPair.sympQ * S.wittPair.sympP =
      (p : ℂ) • (1 : R) - S.spinEuler :=
  S.wittPair.sympP_comm_sympQ

omit [Algebra ℝ R] in
private theorem sum_jTw_witt_mul_witt :
    ∑ j, jTw S.witt j * S.witt j = (2 : ℂ) • S.wittPair.sympP := by
  rw [sum_jTw_mul, sympP_eq, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [eq_neg_of_add_eq_zero_left (S.witt_anticomm (Fin.castAdd p k) (Fin.natAdd p k)),
    sub_neg_eq_add, two_smul]

omit [Algebra ℝ R] in
private theorem sum_jTw_wittDagger_mul_wittDagger :
    ∑ j, jTw S.wittDagger j * S.wittDagger j = (-2 : ℂ) • S.wittPair.sympQ := by
  rw [sum_jTw_mul, sympQ_eq, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [eq_neg_of_add_eq_zero_left (S.wittDagger_anticomm (Fin.natAdd p k) (Fin.castAdd p k)),
    neg_smul, two_smul]
  abel

omit [Algebra ℝ R] in
private theorem jTw_witt_anticomm (j k : Fin (p + p)) :
    jTw S.witt j * S.witt k + S.witt k * jTw S.witt j = 0 := by
  induction j using Fin.addCases <;>
    simp only [jTw_castAdd, jTw_natAdd, neg_mul, mul_neg, ← neg_add, S.witt_anticomm, neg_zero]

omit [Algebra ℝ R] in
private theorem jTw_wittDagger_anticomm (j k : Fin (p + p)) :
    jTw S.wittDagger j * S.wittDagger k + S.wittDagger k * jTw S.wittDagger j = 0 := by
  induction j using Fin.addCases <;>
    simp only [jTw_castAdd, jTw_natAdd, neg_mul, mul_neg, ← neg_add, S.wittDagger_anticomm,
      neg_zero]

omit [Algebra ℂ R] [Algebra ℝ R] in
private theorem sum_mul_jTw_self_eq_zero {v : Fin (p + p) → R}
    (hv : ∀ a b, v a * v b = v b * v a) : ∑ j, v j * jTw v j = 0 := by
  rw [sum_mul_jTw]
  exact sum_eq_zero fun k _ => by rw [hv, sub_self]

/-- **[BDeSELS15, §3]: `{z, ∂_z^J} = −2P`**. -/
theorem hz_mul_twistHDirac_add :
    S.hz * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hz =
      (-2 : ℂ) • S.wittPair.sympP := by
  rw [hz, ← sum_jTw_mul_jTw S.witt S.zCoord, twistHDirac_eq', sum_mul_sum_anticomm' _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.witt_commute_zCoord k a) j)
    (fun j k => jTw_commute (fun a b => (S.witt_commute_dz b a).symm) k j)]
  have hc := jTw_mul_jTw (u := S.dz) (v := S.zCoord) (c := 1) S.dz_mul_zCoord
  simp only [hc, jTw_witt_anticomm, zero_mul, add_zero, sub_add_cancel_left, mul_neg, mul_ite,
    mul_one, mul_zero, sum_neg_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [sum_jTw_witt_mul_witt, neg_smul]

/-- **[BDeSELS15, §3]: `{z†, ∂_z^{†J}} = 2Q`**. -/
theorem hzDagger_mul_twistHDiracDagger_add :
    S.hzDagger * S.twistHDiracDagger (twistJ p) + S.twistHDiracDagger (twistJ p) * S.hzDagger =
      (2 : ℂ) • S.wittPair.sympQ := by
  rw [hzDagger, ← sum_jTw_mul_jTw S.wittDagger S.zcCoord, twistHDiracDagger_eq',
    sum_mul_sum_anticomm' _ _ _ _
      (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_zcCoord k a) j)
      (fun j k => jTw_commute (fun a b => (S.wittDagger_commute_dzc b a).symm) k j)]
  have hc := jTw_mul_jTw (u := S.dzc) (v := S.zcCoord) (c := 1) S.dzc_mul_zcCoord
  simp only [hc, jTw_wittDagger_anticomm, zero_mul, add_zero, sub_add_cancel_left, mul_neg,
    mul_ite, mul_one, mul_zero, sum_neg_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [sum_jTw_wittDagger_mul_wittDagger, ← neg_smul, neg_neg]

/-- **[BDeSELS15, §3]: `{∂_z, z^J} = −2Q`**. -/
theorem hDirac_mul_twistHz_add :
    S.hDirac * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hDirac =
      (-2 : ℂ) • S.wittPair.sympQ := by
  rw [hDirac, ← sum_jTw_mul_jTw S.wittDagger S.dz, twistHz_eq, sum_mul_sum_anticomm' _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_dz k a) j)
    (fun j k => jTw_commute (fun a b => (S.wittDagger_commute_zCoord b a).symm) k j)]
  have hc := jTw_mul_jTw (u := S.dz) (v := S.zCoord) (c := 1) S.dz_mul_zCoord
  simp only [hc, jTw_wittDagger_anticomm, zero_mul, add_zero, add_sub_cancel_left, mul_ite,
    mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [sum_jTw_wittDagger_mul_wittDagger]

/-- **[BDeSELS15, §3]: `{∂_z†, z^{†J}} = 2P`**. -/
theorem hDiracDagger_mul_twistHzDagger_add :
    S.hDiracDagger * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hDiracDagger =
      (2 : ℂ) • S.wittPair.sympP := by
  rw [hDiracDagger, ← sum_jTw_mul_jTw S.witt S.dzc, twistHzDagger_eq,
    sum_mul_sum_anticomm' _ _ _ _
      (fun j k => jTw_commute_of (fun a => S.witt_commute_dzc k a) j)
      (fun j k => jTw_commute (fun a b => (S.witt_commute_zcCoord b a).symm) k j)]
  have hc := jTw_mul_jTw (u := S.dzc) (v := S.zcCoord) (c := 1) S.dzc_mul_zcCoord
  simp only [hc, jTw_witt_anticomm, zero_mul, add_zero, add_sub_cancel_left, mul_ite,
    mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [sum_jTw_witt_mul_witt]

/-- **[BDeSELS15, §3]: `{z, z^J} = 0`**. -/
theorem hz_mul_twistHz_add :
    S.hz * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hz = 0 := by
  rw [hz, twistHz_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.wittDagger_commute_zCoord k j).symm)
    (fun j k => jTw_commute_of (fun a => S.witt_commute_zCoord j a) k)
    (fun j k => (jTw_commute_of (fun a => S.zCoord_comm j a) k).symm),
    sum_sum_delta' (P := fun j k => S.zCoord j * jTw S.zCoord k) S.witt_mul_wittDagger_add]
  exact sum_mul_jTw_self_eq_zero S.zCoord_comm

/-- **[BDeSELS15, §3]: `{z†, z^{†J}} = 0`**. -/
theorem hzDagger_mul_twistHzDagger_add :
    S.hzDagger * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hzDagger = 0 := by
  rw [hzDagger, twistHzDagger_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.witt_commute_zcCoord k j).symm)
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_zcCoord j a) k)
    (fun j k => (jTw_commute_of (fun a => S.zcCoord_comm j a) k).symm),
    sum_sum_delta (P := fun j k => S.zcCoord j * jTw S.zcCoord k) S.wittDagger_mul_witt_add]
  exact sum_mul_jTw_self_eq_zero S.zcCoord_comm

/-- **[BDeSELS15, §3]: `{∂_z, ∂_z^J} = 0`**. -/
theorem hDirac_mul_twistHDirac_add :
    S.hDirac * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hDirac = 0 := by
  rw [hDirac, twistHDirac_eq', sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.witt_commute_dz k j).symm)
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_dz j a) k)
    (fun j k => (jTw_commute_of (fun a => S.dz_comm j a) k).symm),
    sum_sum_delta (P := fun j k => S.dz j * jTw S.dz k) S.wittDagger_mul_witt_add]
  exact sum_mul_jTw_self_eq_zero S.dz_comm

/-- **[BDeSELS15, §3]: `{∂_z†, ∂_z^{†J}} = 0`**. -/
theorem hDiracDagger_mul_twistHDiracDagger_add :
    S.hDiracDagger * S.twistHDiracDagger (twistJ p) +
      S.twistHDiracDagger (twistJ p) * S.hDiracDagger = 0 := by
  rw [hDiracDagger, twistHDiracDagger_eq', sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.wittDagger_commute_dzc k j).symm)
    (fun j k => jTw_commute_of (fun a => S.witt_commute_dzc j a) k)
    (fun j k => (jTw_commute_of (fun a => S.dzc_comm j a) k).symm),
    sum_sum_delta' (P := fun j k => S.dzc j * jTw S.dzc k) S.witt_mul_wittDagger_add]
  exact sum_mul_jTw_self_eq_zero S.dzc_comm

/-- **[BDeSELS15, §3]: `{z, z^{†J}} = 0`**. -/
theorem hz_mul_twistHzDagger_add :
    S.hz * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hz = 0 := by
  rw [hz, twistHzDagger_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.witt_commute_zCoord k j).symm)
    (fun j k => jTw_commute_of (fun a => S.witt_commute_zcCoord j a) k)
    (fun j k => (jTw_commute_of (fun a => S.zCoord_mul_zcCoord j a) k).symm)]
  simp [S.witt_anticomm]

/-- **[BDeSELS15, §3]: `{z†, z^J} = 0`**. -/
theorem hzDagger_mul_twistHz_add :
    S.hzDagger * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hzDagger = 0 := by
  rw [hzDagger, twistHz_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.wittDagger_commute_zcCoord k j).symm)
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_zCoord j a) k)
    (fun j k => (jTw_commute_of (fun a => (S.zCoord_mul_zcCoord a j).symm) k).symm)]
  simp [S.wittDagger_anticomm]

/-- **[BDeSELS15, §3]: `{∂_z, ∂_z^{†J}} = 0`**. -/
theorem hDirac_mul_twistHDiracDagger_add :
    S.hDirac * S.twistHDiracDagger (twistJ p) + S.twistHDiracDagger (twistJ p) * S.hDirac = 0 := by
  rw [hDirac, twistHDiracDagger_eq', sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.wittDagger_commute_dz k j).symm)
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_dzc j a) k)
    (fun j k => (jTw_commute_of (fun a => S.dz_mul_dzc j a) k).symm)]
  simp [S.wittDagger_anticomm]

/-- **[BDeSELS15, §3]: `{∂_z†, ∂_z^J} = 0`**. -/
theorem hDiracDagger_mul_twistHDirac_add :
    S.hDiracDagger * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hDiracDagger = 0 := by
  rw [hDiracDagger, twistHDirac_eq', sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.witt_commute_dzc k j).symm)
    (fun j k => jTw_commute_of (fun a => S.witt_commute_dz j a) k)
    (fun j k => (jTw_commute_of (fun a => (S.dz_mul_dzc a j).symm) k).symm)]
  simp [S.witt_anticomm]

/-- **`(z^J)² = 0`**. -/
theorem twistHz_mul_self : S.twistHz (twistJ p) * S.twistHz (twistJ p) = 0 := by
  refine self_add_self_eq_zero ?_
  rw [twistHz_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_zCoord k a) j)
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_zCoord j a) k)
    (jTw_commute S.zCoord_comm)]
  simp [S.wittDagger_anticomm]

/-- **`(z^{†J})² = 0`**. -/
theorem twistHzDagger_mul_self :
    S.twistHzDagger (twistJ p) * S.twistHzDagger (twistJ p) = 0 := by
  refine self_add_self_eq_zero ?_
  rw [twistHzDagger_eq, sum_mul_sum_anticomm _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.witt_commute_zcCoord k a) j)
    (fun j k => jTw_commute_of (fun a => S.witt_commute_zcCoord j a) k)
    (jTw_commute S.zcCoord_comm)]
  simp [S.witt_anticomm]

/-- **`(∂_z^J)² = 0`**. -/
theorem twistHDirac_mul_self : S.twistHDirac (twistJ p) * S.twistHDirac (twistJ p) = 0 := by
  refine self_add_self_eq_zero ?_
  rw [twistHDirac_eq', sum_mul_sum_anticomm _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.witt_commute_dz k a) j)
    (fun j k => jTw_commute_of (fun a => S.witt_commute_dz j a) k)
    (jTw_commute S.dz_comm)]
  simp [S.witt_anticomm]

/-- **`(∂_z^{†J})² = 0`**. -/
theorem twistHDiracDagger_mul_self :
    S.twistHDiracDagger (twistJ p) * S.twistHDiracDagger (twistJ p) = 0 := by
  refine self_add_self_eq_zero ?_
  rw [twistHDiracDagger_eq', sum_mul_sum_anticomm _ _ _ _
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_dzc k a) j)
    (fun j k => jTw_commute_of (fun a => S.wittDagger_commute_dzc j a) k)
    (jTw_commute S.dzc_comm)]
  simp [S.wittDagger_anticomm]

/-! ## Definition 2 -/

section Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

/-- **[BDeSELS14b, Definition 2]**: `F` is quaternionic monogenic (`IsQuaternionicMonogenic`, the
system `∂F = 𝕀[∂]F = 𝕁[∂]F = 𝕂[∂]F = 0` of [BDeSELS14]) iff it is a null solution of the four
operators `∂_z`, `∂_z†`, `∂_z^J`, `∂_z^{†J}`, i.e. Hermitean monogenic with
`∂_z^J F = 0 = ∂_z^{†J} F`. -/
theorem isQuaternionicMonogenic_iff_isHermitianMonogenic (F : V) :
    S.IsQuaternionicMonogenic F ↔
      S.IsHermitianMonogenic F ∧ S.twistHDirac (twistJ p) • F = 0 ∧
        S.twistHDiracDagger (twistJ p) • F = 0 := by
  rw [isQuaternionicMonogenic_iff, IsHermitianMonogenic, and_assoc]

end Module

end Quaternionic

end DiracWeylSystem

/-! ## The polynomial model -/

section Model

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} (𝔊 : CliffordGens A (p + p + (p + p)))

/-- In the polynomial model `hPolyDW`, the system's `𝓔` is the `sympE` of
`SymplecticHarmonic.lean` acting on the polynomial factor. -/
theorem hPolyDW_sympE : (hPolyDW 𝔊).sympE = hzPolyOp A (sympE p) := by
  have h : sympE p = ∑ k : Fin p, (zVarMul (zOdd k) * zVarDer (zbEven k) -
      zVarMul (zEven k) * zVarDer (zbOdd k)) := by
    refine LinearMap.ext fun f => ?_
    simp [sympE, sympEDer, hzVecField_apply, zVarMul_apply, zVarDer_apply, LinearMap.sum_apply]
  simp only [DiracWeylSystem.sympE, h, hzPolyOp_sum, hzPolyOp_sub, hzPolyOp_mul, zCoord_hPolyDW,
    dzc_hPolyDW]
  rfl

/-- In the polynomial model `hPolyDW`, the system's `𝓔†` is the `sympEDagger` of
`SymplecticHarmonic.lean` acting on the polynomial factor. -/
theorem hPolyDW_sympEDagger : (hPolyDW 𝔊).sympEDagger = hzPolyOp A (sympEDagger p) := by
  have h : sympEDagger p = ∑ k : Fin p, (zVarMul (zbEven k) * zVarDer (zOdd k) -
      zVarMul (zbOdd k) * zVarDer (zEven k)) := by
    refine LinearMap.ext fun f => ?_
    simp [sympEDagger, sympEDaggerDer, hzVecField_apply, zVarMul_apply, zVarDer_apply,
      LinearMap.sum_apply]
  simp only [DiracWeylSystem.sympEDagger, h, hzPolyOp_sum, hzPolyOp_sub, hzPolyOp_mul,
    zcCoord_hPolyDW, dz_hPolyDW]
  rfl

end Model

end ClassicalAnalysis

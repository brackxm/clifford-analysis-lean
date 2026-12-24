/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.GrassmannClifford
import ClassicalAnalysis.Algebra.CliffordGenerators

/-!
# The symplectic operators `P`, `Q`, `β` and the bivectors of `𝔰𝔭_{2p}(ℂ)` in a Witt basis

[BDeSELS14, §§4.2–4.3, 4.5]: for Grassmann generators `𝔣ₖ` and their duals `𝔣ₖ†` with
`𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ` (`GrassmannDualPair`, here with `2p = p + p` of each), the paper's indices
`2j − 1` and `2j` being `Fin.castAdd p j` and `Fin.natAdd p j`:

* the left multiplication operators `P = ∑ⱼ 𝔣_{2j}𝔣_{2j−1}`, `Q = ∑ⱼ 𝔣_{2j−1}†𝔣_{2j}†` and the
  spin-Euler operator `β = ∑ₖ 𝔣ₖ†𝔣ₖ` (`sympP`, `sympQ`, `spinEuler`), with **Lemma 1**
  `[P, Q] = p − β`, `[P, β] = 2P`, `[Q, β] = −2Q` (`sympP_comm_sympQ`, `sympP_comm_spinEuler`,
  `sympQ_comm_spinEuler`), from `[P, 𝔣ₖ] = 0`, `[P, 𝔣_{2j−1}†] = 𝔣_{2j}`, `[P, 𝔣_{2j}†] = −𝔣_{2j−1}`
  and their mirror images for `Q`;
* the bivectors of §4.2 spanning `𝔰𝔭_{2p}(ℂ)`: the Cartan elements
  `H_j = 𝔣_{2j}𝔣_{2j}† − 𝔣_{2j−1}𝔣_{2j−1}†` (`spCartan`) and the root vectors
  `𝔣_{2j−1}†𝔣_{2j}`, `𝔣_{2j}†𝔣_{2j−1}`, `𝔣_{2k}†𝔣_{2j} + 𝔣_{2k−1}𝔣_{2j−1}†`,
  `𝔣_{2j}𝔣_{2k−1}† − 𝔣_{2j−1}†𝔣_{2k}`, `𝔣_{2k−1}𝔣_{2j}† − 𝔣_{2k}†𝔣_{2j−1}` (`spRootLong`,
  `spRootLongNeg`, `spRootDiff`, `spRootSum`, `spRootSumNeg`), of the roots `2Lⱼ`, `−2Lⱼ`,
  `Lⱼ − Lₖ`, `Lⱼ + Lₖ`, `−Lⱼ − Lₖ`; **Lemma 2**: `P` and `Q` commute with all of them
  (`sympP_commute_spGen`, `sympQ_commute_spGen`), and so does `β` (`spinEuler_commute_spGen`);
* **Lemma 7 (i)**: `[P, 𝔣ₖ] = 0 = [Q, 𝔣ₖ†]` (`sympP_commute_f`, `sympQ_commute_fp`); Lemma 7 (ii)
  as printed, `[Q², 𝔣ₖ] = 0 = [P², 𝔣ₖ†]`, fails: `[P², 𝔣ₖ†] = 2[P, 𝔣ₖ†]P` and
  `[Q², 𝔣ₖ] = 2[Q, 𝔣ₖ]Q` (`sympP_sq_comm_fp`, `sympQ_sq_comm_f`), which vanish on `ker P`, resp.
  `ker Q`, the form in which the proof of Proposition 10 uses them.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace GrassmannDualPair

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} (W : GrassmannDualPair A (p + p))

local notation "c" j:max => Fin.castAdd p j
local notation "d" j:max => Fin.natAdd p j

/-! ## The operators -/

/-- **`P = ∑ⱼ 𝔣_{2j}𝔣_{2j−1}`** [BDeSELS14, §4.3]. -/
def sympP : A := ∑ j : Fin p, W.f (d j) * W.f (c j)

/-- **`Q = ∑ⱼ 𝔣_{2j−1}†𝔣_{2j}†`** [BDeSELS14, §4.3]. -/
def sympQ : A := ∑ j : Fin p, W.fp (c j) * W.fp (d j)

/-- **The spin-Euler operator `β = ∑ₖ 𝔣ₖ†𝔣ₖ`** [BDeSELS14, §4.3]. -/
def spinEuler : A := ∑ k : Fin (p + p), W.fp k * W.f k

/-! ## Anticommutation rules -/

private theorem f_mul_f (a b : Fin (p + p)) : W.f a * W.f b = -(W.f b * W.f a) :=
  eq_neg_of_add_eq_zero_left (W.f_anticomm a b)

private theorem fp_mul_fp (a b : Fin (p + p)) : W.fp a * W.fp b = -(W.fp b * W.fp a) :=
  eq_neg_of_add_eq_zero_left (W.fp_anticomm a b)

private theorem f_mul_fp (a b : Fin (p + p)) :
    W.f a * W.fp b = (if a = b then 1 else 0) - W.fp b * W.f a :=
  eq_sub_of_add_eq (W.duality a b)

theorem f_mul_f_self (a : Fin (p + p)) : W.f a * W.f a = 0 := by
  have h := W.f_anticomm a a
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem fp_mul_fp_self (a : Fin (p + p)) : W.fp a * W.fp a = 0 := by
  have h := W.fp_anticomm a a
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

omit [Algebra ℂ A] in
/-- The commutator of `x` with a product: `x(ab) − (ab)x = (xa + ax)b − a(xb + bx)`. -/
private theorem comm_mul_of_anticomm (x a b : A) :
    x * (a * b) - a * b * x = (x * a + a * x) * b - a * (x * b + b * x) := by
  noncomm_ring

/-- `𝔣ₖ` commutes with a product `𝔣ₐ𝔣_b`. -/
private theorem f_commute_f_mul_f (k a b : Fin (p + p)) :
    W.f k * (W.f a * W.f b) = W.f a * W.f b * W.f k := by
  rw [← sub_eq_zero, comm_mul_of_anticomm, W.f_anticomm, W.f_anticomm, zero_mul, mul_zero,
    sub_zero]

/-- `𝔣ₖ†` commutes with a product `𝔣ₐ†𝔣_b†`. -/
private theorem fp_commute_fp_mul_fp (k a b : Fin (p + p)) :
    W.fp k * (W.fp a * W.fp b) = W.fp a * W.fp b * W.fp k := by
  rw [← sub_eq_zero, comm_mul_of_anticomm, W.fp_anticomm, W.fp_anticomm, zero_mul, mul_zero,
    sub_zero]

/-- `[𝔣ₐ𝔣_b, 𝔣ₖ†] = δ_{bk} 𝔣ₐ − δ_{ak} 𝔣_b`. -/
private theorem f_mul_f_comm_fp (a b k : Fin (p + p)) :
    W.f a * W.f b * W.fp k - W.fp k * (W.f a * W.f b) =
      (if b = k then W.f a else 0) - if a = k then W.f b else 0 := by
  have h : W.f a * W.f b * W.fp k - W.fp k * (W.f a * W.f b) =
      W.f a * (W.f b * W.fp k + W.fp k * W.f b) - (W.f a * W.fp k + W.fp k * W.f a) * W.f b := by
    noncomm_ring
  rw [h, W.duality, W.duality]
  split_ifs <;> simp

/-- `[𝔣ₐ†𝔣_b†, 𝔣ₖ] = δ_{bk} 𝔣ₐ† − δ_{ak} 𝔣_b†`. -/
private theorem fp_mul_fp_comm_f (a b k : Fin (p + p)) :
    W.fp a * W.fp b * W.f k - W.f k * (W.fp a * W.fp b) =
      (if k = b then W.fp a else 0) - if k = a then W.fp b else 0 := by
  have h : W.fp a * W.fp b * W.f k - W.f k * (W.fp a * W.fp b) =
      W.fp a * (W.fp b * W.f k + W.f k * W.fp b) - (W.fp a * W.f k + W.f k * W.fp a) * W.fp b := by
    noncomm_ring
  have e1 : W.fp b * W.f k + W.f k * W.fp b = if k = b then 1 else 0 := by
    rw [add_comm, W.duality]
  have e2 : W.fp a * W.f k + W.f k * W.fp a = if k = a then 1 else 0 := by
    rw [add_comm, W.duality]
  rw [h, e1, e2]
  split_ifs <;> simp

/-! ## The commutators of `P` and `Q` with the Witt vectors -/

/-- **[BDeSELS14, Lemma 7 (i)]**: `[P, 𝔣ₖ] = 0`. -/
theorem sympP_commute_f (k : Fin (p + p)) : W.sympP * W.f k = W.f k * W.sympP := by
  rw [sympP, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (W.f_commute_f_mul_f k _ _).symm

/-- **[BDeSELS14, Lemma 7 (i)]**: `[Q, 𝔣ₖ†] = 0`. -/
theorem sympQ_commute_fp (k : Fin (p + p)) : W.sympQ * W.fp k = W.fp k * W.sympQ := by
  rw [sympQ, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (W.fp_commute_fp_mul_fp k _ _).symm

/-- `[P, 𝔣ₖ†]`: `𝔣_{2j}` for `k = 2j − 1`, `−𝔣_{2j−1}` for `k = 2j`. -/
def sympPComm (k : Fin (p + p)) : A :=
  Fin.addCases (fun j => W.f (d j)) (fun j => -W.f (c j)) k

theorem sympPComm_castAdd (j : Fin p) : W.sympPComm (c j) = W.f (d j) := by
  simp only [sympPComm, Fin.addCases_left]

theorem sympPComm_natAdd (j : Fin p) : W.sympPComm (d j) = -W.f (c j) := by
  simp only [sympPComm, Fin.addCases_right]

private theorem sum_comm_fp (k : Fin (p + p)) :
    ∑ j : Fin p, ((if (c j) = k then W.f (d j) else 0) - if (d j) = k then W.f (c j) else 0) =
      W.sympPComm k := by
  induction k using Fin.addCases with
  | left i =>
    rw [sympPComm_castAdd, Finset.sum_sub_distrib]
    simp only [Fin.castAdd_inj, fun j => (CliffordGens.castAdd_ne_natAdd i j).symm, ite_false,
      Finset.sum_const_zero, sub_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | right i =>
    rw [sympPComm_natAdd, Finset.sum_sub_distrib]
    simp only [Fin.natAdd_inj, CliffordGens.castAdd_ne_natAdd, ite_false, Finset.sum_const_zero, zero_sub,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `P 𝔣ₖ† = 𝔣ₖ† P + [P, 𝔣ₖ†]`. -/
theorem sympP_mul_fp (k : Fin (p + p)) :
    W.sympP * W.fp k = W.fp k * W.sympP + W.sympPComm k := by
  rw [← sub_eq_iff_eq_add', sympP, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← sum_comm_fp]
  exact Finset.sum_congr rfl fun j _ => W.f_mul_f_comm_fp _ _ _

/-- `[Q, 𝔣ₖ]`: `−𝔣_{2j}†` for `k = 2j − 1`, `𝔣_{2j−1}†` for `k = 2j`. -/
def sympQComm (k : Fin (p + p)) : A :=
  Fin.addCases (fun j => -W.fp (d j)) (fun j => W.fp (c j)) k

theorem sympQComm_castAdd (j : Fin p) : W.sympQComm (c j) = -W.fp (d j) := by
  simp only [sympQComm, Fin.addCases_left]

theorem sympQComm_natAdd (j : Fin p) : W.sympQComm (d j) = W.fp (c j) := by
  simp only [sympQComm, Fin.addCases_right]

private theorem sum_comm_f (k : Fin (p + p)) :
    ∑ j : Fin p, ((if k = (d j) then W.fp (c j) else 0) - if k = (c j) then W.fp (d j) else 0) =
      W.sympQComm k := by
  induction k using Fin.addCases with
  | left i =>
    rw [sympQComm_castAdd, Finset.sum_sub_distrib]
    simp only [Fin.castAdd_inj, CliffordGens.castAdd_ne_natAdd, ite_false, Finset.sum_const_zero, zero_sub,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  | right i =>
    rw [sympQComm_natAdd, Finset.sum_sub_distrib]
    simp only [Fin.natAdd_inj, fun j => (CliffordGens.castAdd_ne_natAdd j i).symm, ite_false,
      Finset.sum_const_zero, sub_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `Q 𝔣ₖ = 𝔣ₖ Q + [Q, 𝔣ₖ]`. -/
theorem sympQ_mul_f (k : Fin (p + p)) :
    W.sympQ * W.f k = W.f k * W.sympQ + W.sympQComm k := by
  rw [← sub_eq_iff_eq_add', sympQ, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← sum_comm_f]
  exact Finset.sum_congr rfl fun j _ => W.fp_mul_fp_comm_f _ _ _

/-- `[P, 𝔣ₖ†]` is a combination of the `𝔣`'s, so it commutes with `P`. -/
private theorem sympP_commute_sympPComm (k : Fin (p + p)) :
    W.sympP * W.sympPComm k = W.sympPComm k * W.sympP := by
  induction k using Fin.addCases with
  | left i => rw [sympPComm_castAdd, sympP_commute_f]
  | right i => rw [sympPComm_natAdd, mul_neg, neg_mul, sympP_commute_f]

/-- `[Q, 𝔣ₖ]` is a combination of the `𝔣†`'s, so it commutes with `Q`. -/
private theorem sympQ_commute_sympQComm (k : Fin (p + p)) :
    W.sympQ * W.sympQComm k = W.sympQComm k * W.sympQ := by
  induction k using Fin.addCases with
  | left i => rw [sympQComm_castAdd, mul_neg, neg_mul, sympQ_commute_fp]
  | right i => rw [sympQComm_natAdd, sympQ_commute_fp]

/-- **[BDeSELS14, Lemma 7 (ii)], corrected**: `[P², 𝔣ₖ†] = 2[P, 𝔣ₖ†]P`, which vanishes on
`ker P`. -/
theorem sympP_sq_comm_fp (k : Fin (p + p)) :
    W.sympP * W.sympP * W.fp k - W.fp k * (W.sympP * W.sympP) =
      (2 : ℂ) • (W.sympPComm k * W.sympP) := by
  rw [mul_assoc, sympP_mul_fp, mul_add, ← mul_assoc, sympP_mul_fp, sympP_commute_sympPComm,
    two_smul]
  noncomm_ring

/-- **[BDeSELS14, Lemma 7 (ii)], corrected**: `[Q², 𝔣ₖ] = 2[Q, 𝔣ₖ]Q`, which vanishes on
`ker Q`. -/
theorem sympQ_sq_comm_f (k : Fin (p + p)) :
    W.sympQ * W.sympQ * W.f k - W.f k * (W.sympQ * W.sympQ) =
      (2 : ℂ) • (W.sympQComm k * W.sympQ) := by
  rw [mul_assoc, sympQ_mul_f, mul_add, ← mul_assoc, sympQ_mul_f, sympQ_commute_sympQComm,
    two_smul]
  noncomm_ring

/-! ## Lemma 1 -/

/-- `[β, 𝔣ₖ†] = 𝔣ₖ†`. -/
theorem spinEuler_mul_fp (k : Fin (p + p)) :
    W.spinEuler * W.fp k = W.fp k * W.spinEuler + W.fp k := by
  have h : ∀ a, W.fp a * W.f a * W.fp k - W.fp k * (W.fp a * W.f a) =
      W.fp a * (W.f a * W.fp k + W.fp k * W.f a) := fun a => by
    have := W.fp_mul_fp k a
    rw [mul_add, ← mul_assoc, ← mul_assoc, this]
    noncomm_ring
  rw [← sub_eq_iff_eq_add', spinEuler, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [h, W.duality, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- `[β, 𝔣ₖ] = −𝔣ₖ`. -/
theorem spinEuler_mul_f (k : Fin (p + p)) :
    W.spinEuler * W.f k = W.f k * W.spinEuler - W.f k := by
  have h : ∀ a, W.fp a * W.f a * W.f k - W.f k * (W.fp a * W.f a) =
      -((W.f k * W.fp a + W.fp a * W.f k) * W.f a) := fun a => by
    have := W.f_mul_f a k
    rw [add_mul, mul_assoc (W.fp a), this]
    noncomm_ring
  have key : W.spinEuler * W.f k - W.f k * W.spinEuler = -W.f k := by
    rw [spinEuler, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [h, W.duality, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sub_eq_iff_eq_add'] at key
  rw [key, sub_eq_add_neg]

/-- **[BDeSELS14, Lemma 1 (i)]**: `[P, Q] = p − β`. -/
theorem sympP_comm_sympQ :
    W.sympP * W.sympQ - W.sympQ * W.sympP = (p : ℂ) • (1 : A) - W.spinEuler := by
  have h : ∀ j : Fin p, W.sympP * (W.fp (c j) * W.fp (d j)) - W.fp (c j) * W.fp (d j) * W.sympP =
      W.f (d j) * W.fp (d j) - W.fp (c j) * W.f (c j) := fun j => by
    rw [← mul_assoc, sympP_mul_fp, add_mul, mul_assoc, sympP_mul_fp, sympPComm_castAdd,
      sympPComm_natAdd]
    noncomm_ring
  rw [sympQ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [h, W.f_mul_fp, ite_true]
  rw [spinEuler, Fin.sum_univ_add]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  abel

/-- **[BDeSELS14, Lemma 1 (ii)]**: `[P, β] = 2P`. -/
theorem sympP_comm_spinEuler :
    W.sympP * W.spinEuler - W.spinEuler * W.sympP = (2 : ℂ) • W.sympP := by
  have h : ∀ j : Fin p, W.spinEuler * (W.f (d j) * W.f (c j)) =
      W.f (d j) * W.f (c j) * W.spinEuler - (2 : ℂ) • (W.f (d j) * W.f (c j)) := fun j => by
    rw [← mul_assoc, spinEuler_mul_f, sub_mul, mul_assoc, spinEuler_mul_f, two_smul]
    noncomm_ring
  rw [sympP, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp only [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  abel

/-- **[BDeSELS14, Lemma 1 (iii)]**: `[Q, β] = −2Q`. -/
theorem sympQ_comm_spinEuler :
    W.sympQ * W.spinEuler - W.spinEuler * W.sympQ = (-2 : ℂ) • W.sympQ := by
  have h : ∀ j : Fin p, W.spinEuler * (W.fp (c j) * W.fp (d j)) =
      W.fp (c j) * W.fp (d j) * W.spinEuler + (2 : ℂ) • (W.fp (c j) * W.fp (d j)) := fun j => by
    rw [← mul_assoc, spinEuler_mul_fp, add_mul, mul_assoc, spinEuler_mul_fp, two_smul]
    noncomm_ring
  rw [sympQ, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp only [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, neg_smul, two_smul]
  abel

/-! ## The bivectors of `𝔰𝔭_{2p}(ℂ)` (§4.2) -/

/-- **The Cartan element `H_j = 𝔣_{2j}𝔣_{2j}† − 𝔣_{2j−1}𝔣_{2j−1}†`** of `𝔰𝔭_{2p}(ℂ)`. -/
def spCartan (j : Fin p) : A := W.f (d j) * W.fp (d j) - W.f (c j) * W.fp (c j)

/-- The root vector `𝔣_{2j−1}†𝔣_{2j}` of the root `2Lⱼ`. -/
def spRootLong (j : Fin p) : A := W.fp (c j) * W.f (d j)

/-- The root vector `𝔣_{2j}†𝔣_{2j−1}` of the root `−2Lⱼ`. -/
def spRootLongNeg (j : Fin p) : A := W.fp (d j) * W.f (c j)

/-- The root vector `𝔣_{2k}†𝔣_{2j} + 𝔣_{2k−1}𝔣_{2j−1}†` of the root `Lⱼ − Lₖ` (`j ≠ k`). -/
def spRootDiff (j k : Fin p) : A := W.fp (d k) * W.f (d j) + W.f (c k) * W.fp (c j)

/-- The root vector `𝔣_{2j}𝔣_{2k−1}† − 𝔣_{2j−1}†𝔣_{2k}` of the root `Lⱼ + Lₖ` (`j < k`). -/
def spRootSum (j k : Fin p) : A := W.f (d j) * W.fp (c k) - W.fp (c j) * W.f (d k)

/-- The root vector `𝔣_{2k−1}𝔣_{2j}† − 𝔣_{2k}†𝔣_{2j−1}` of the root `−Lⱼ − Lₖ` (`j < k`). -/
def spRootSumNeg (j k : Fin p) : A := W.f (c k) * W.fp (d j) - W.fp (d k) * W.f (c j)

/-- **The basis of `𝔰𝔭_{2p}(ℂ)` of [BDeSELS14, §4.2]**: the `H_j`, `𝔣_{2j−1}†𝔣_{2j}`,
`𝔣_{2j}†𝔣_{2j−1}`, and for `j ≠ k`, `j < k` the root vectors of `Lⱼ − Lₖ`, `±(Lⱼ + Lₖ)`. -/
def spGens : Set A :=
  Set.range W.spCartan ∪ Set.range W.spRootLong ∪ Set.range W.spRootLongNeg ∪
    {x | ∃ j k, j ≠ k ∧ x = W.spRootDiff j k} ∪ {x | ∃ j k, j < k ∧ x = W.spRootSum j k} ∪
    {x | ∃ j k, j < k ∧ x = W.spRootSumNeg j k}

/-- The positive root vectors: those of `2Lⱼ`, `Lⱼ − Lₖ` and `Lⱼ + Lₖ`, `j < k`. -/
def spRaising : Set A :=
  Set.range W.spRootLong ∪ {x | ∃ j k, j < k ∧ x = W.spRootDiff j k} ∪
    {x | ∃ j k, j < k ∧ x = W.spRootSum j k}

theorem spRaising_subset_spGens : W.spRaising ⊆ W.spGens := by
  rintro x ((hx | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  · exact Or.inl (Or.inl (Or.inr ⟨j, k, hjk.ne, rfl⟩))
  · exact Or.inl (Or.inr ⟨j, k, hjk, rfl⟩)

/-! ## Lemma 2 -/

/-- `P` past `𝔣ₐ†𝔣_b`. -/
private theorem sympP_mul_fp_mul_f (a b : Fin (p + p)) :
    W.sympP * (W.fp a * W.f b) = W.fp a * W.f b * W.sympP + W.sympPComm a * W.f b := by
  rw [← mul_assoc, sympP_mul_fp, add_mul, mul_assoc, sympP_commute_f, mul_assoc]

/-- `P` past `𝔣_b𝔣ₐ†`. -/
private theorem sympP_mul_f_mul_fp (a b : Fin (p + p)) :
    W.sympP * (W.f b * W.fp a) = W.f b * W.fp a * W.sympP + W.f b * W.sympPComm a := by
  rw [← mul_assoc, sympP_commute_f, mul_assoc, sympP_mul_fp, mul_add, mul_assoc]

/-- `Q` past `𝔣ₐ†𝔣_b`. -/
private theorem sympQ_mul_fp_mul_f (a b : Fin (p + p)) :
    W.sympQ * (W.fp a * W.f b) = W.fp a * W.f b * W.sympQ + W.fp a * W.sympQComm b := by
  rw [← mul_assoc, sympQ_commute_fp, mul_assoc, sympQ_mul_f, mul_add, mul_assoc]

/-- `Q` past `𝔣_b𝔣ₐ†`. -/
private theorem sympQ_mul_f_mul_fp (a b : Fin (p + p)) :
    W.sympQ * (W.f b * W.fp a) = W.f b * W.fp a * W.sympQ + W.sympQComm b * W.fp a := by
  rw [← mul_assoc, sympQ_mul_f, add_mul, mul_assoc, sympQ_commute_fp, mul_assoc]

/-- **[BDeSELS14, Lemma 2]**: `P` commutes with the basis of `𝔰𝔭_{2p}(ℂ)`. -/
theorem sympP_commute_spGen {x : A} (hx : x ∈ W.spGens) : W.sympP * x = x * W.sympP := by
  rcases hx with ((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, k, -, rfl⟩) | ⟨j, k, -, rfl⟩) |
    ⟨j, k, -, rfl⟩
  · simp only [spCartan, mul_sub, sub_mul, sympP_mul_f_mul_fp, sympPComm_castAdd,
      sympPComm_natAdd, mul_neg, W.f_mul_f (d j) (c j)]
    abel
  · simp only [spRootLong, sympP_mul_fp_mul_f, sympPComm_castAdd, W.f_mul_f_self, add_zero]
  · simp only [spRootLongNeg, sympP_mul_fp_mul_f, sympPComm_natAdd, neg_mul, W.f_mul_f_self,
      neg_zero, add_zero]
  · simp only [spRootDiff, mul_add, add_mul, sympP_mul_fp_mul_f, sympP_mul_f_mul_fp,
      sympPComm_castAdd, sympPComm_natAdd, neg_mul, W.f_mul_f (c k) (d j)]
    abel
  · simp only [spRootSum, mul_sub, sub_mul, sympP_mul_fp_mul_f, sympP_mul_f_mul_fp,
      sympPComm_castAdd]
    abel
  · simp only [spRootSumNeg, mul_sub, sub_mul, sympP_mul_fp_mul_f, sympP_mul_f_mul_fp,
      sympPComm_natAdd, mul_neg, neg_mul]
    abel

/-- **[BDeSELS14, Lemma 2]**: `Q` commutes with the basis of `𝔰𝔭_{2p}(ℂ)`. -/
theorem sympQ_commute_spGen {x : A} (hx : x ∈ W.spGens) : W.sympQ * x = x * W.sympQ := by
  rcases hx with ((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, k, -, rfl⟩) | ⟨j, k, -, rfl⟩) |
    ⟨j, k, -, rfl⟩
  · simp only [spCartan, mul_sub, sub_mul, sympQ_mul_f_mul_fp, sympQComm_castAdd,
      sympQComm_natAdd, neg_mul, W.fp_mul_fp (c j) (d j)]
    abel
  · simp only [spRootLong, sympQ_mul_fp_mul_f, sympQComm_natAdd, W.fp_mul_fp_self, add_zero]
  · simp only [spRootLongNeg, sympQ_mul_fp_mul_f, sympQComm_castAdd, mul_neg, W.fp_mul_fp_self,
      neg_zero, add_zero]
  · simp only [spRootDiff, mul_add, add_mul, sympQ_mul_fp_mul_f, sympQ_mul_f_mul_fp,
      sympQComm_castAdd, sympQComm_natAdd, neg_mul, W.fp_mul_fp (d k) (c j)]
    abel
  · simp only [spRootSum, mul_sub, sub_mul, sympQ_mul_fp_mul_f, sympQ_mul_f_mul_fp,
      sympQComm_natAdd]
    abel
  · simp only [spRootSumNeg, mul_sub, sub_mul, sympQ_mul_fp_mul_f, sympQ_mul_f_mul_fp,
      sympQComm_castAdd, mul_neg, neg_mul]
    abel

/-- `β` commutes with `𝔣ₐ†𝔣_b`. -/
private theorem spinEuler_commute_fp_mul_f (a b : Fin (p + p)) :
    W.spinEuler * (W.fp a * W.f b) = W.fp a * W.f b * W.spinEuler := by
  rw [← mul_assoc, spinEuler_mul_fp, add_mul, mul_assoc, spinEuler_mul_f]
  noncomm_ring

/-- `β` commutes with `𝔣_b𝔣ₐ†`. -/
private theorem spinEuler_commute_f_mul_fp (a b : Fin (p + p)) :
    W.spinEuler * (W.f b * W.fp a) = W.f b * W.fp a * W.spinEuler := by
  rw [← mul_assoc, spinEuler_mul_f, sub_mul, mul_assoc, spinEuler_mul_fp]
  noncomm_ring

/-- The bivectors of `𝔰𝔭_{2p}(ℂ)` keep the spin degree: `β` commutes with each. -/
theorem spinEuler_commute_spGen {x : A} (hx : x ∈ W.spGens) :
    W.spinEuler * x = x * W.spinEuler := by
  rcases hx with ((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, k, -, rfl⟩) | ⟨j, k, -, rfl⟩) |
    ⟨j, k, -, rfl⟩ <;>
  simp only [spCartan, spRootLong, spRootLongNeg, spRootDiff, spRootSum, spRootSumNeg, mul_sub,
    sub_mul, mul_add, add_mul, spinEuler_commute_fp_mul_f, spinEuler_commute_f_mul_fp]

end GrassmannDualPair

end ClassicalAnalysis

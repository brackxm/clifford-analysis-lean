/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianMultivectorForms
public import ClassicalAnalysis.Algebra.WittPseudoscalar

/-!
# The Hodge star of the multi-vector functions on `ℝ^{2n}`

[BDeSS11, §6]. In a `FormCalculus` on `ℝ^{2n}` with complex coefficients (the multi-vector
functions, `eᵢ ∧ = dxⁱ ∧`, `eᵢ • = −∂_{xᵢ}⌋`), with the number operators `Nᵢ = dxⁱ ∧ ∂_{xᵢ}⌋`
(`numOp`, commuting idempotents):

* `∏ᵢ (1 + a Nᵢ)` (`parityProd a`), which is `(1 + a)ʳ` on the forms of degree `r`
  (`parityProd_apply_of_degree`); the main involution `γ = ∏ (1 − 2Nᵢ) = (−1)ʳ` (`mainInv`) and the
  sign `κ = ½(1 + i) iᴺ + ½(1 − i)(−i)ᴺ = (−1)^{r(r+1)/2}` of the Clifford conjugation
  (`cliffordConj`);
* the pseudoscalar `e_M = e₁ ⋯ e_{2n}` acting from the left (`pseudo`), with `e_M dxⁱ ∧ = ∂_{xᵢ}⌋ e_M`
  and `e_M ∂_{xᵢ}⌋ = dxⁱ ∧ e_M`;
* the Hodge star `∗ = e_M κ` (`hodge`): `∗F_r = (−1)^{r(r+1)/2} e_M F_r` ([BDS05]'s form of the
  star), `∗ dxⁱ ∧ = −∂_{xᵢ}⌋ γ ∗`, `∗ ∂_{xᵢ}⌋ = dxⁱ ∧ γ ∗`, `∗² = γ = (−1)^{r(2n−r)}`, `∗⁻¹ = γ∗`,
  `∗ : 𝓔^r → 𝓔^{2n−r}`, `∗ : 𝓔^{p,q} → 𝓔^{n−q,n−p}`;
* `d* = ∗d∗` but `∗d*∗ = −d`; `d|* = ∗d|∗`, `∗d|*∗ = −d|`; `∂_z • = ∗(∂_z ∧)∗`,
  `∗(∂_z •)∗ = −∂_z ∧`, and the same for `∂_z†`, `∂`, `∂̄`, `∂*`, `∂̄*` (`hodge_conj_d`, …);
* on a vacuum `ψ` (`∂_{xᵢ}⌋ψ = ∂ᵢψ = 0`, `ψ ≠ 0`, the constant form `1`), `d`, `d|`, `∂`, `∂̄` and
  the four Hermitean operators are nonzero, so `d = ∗d*∗` and its relatives fail.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace FormCalculus

section NumOp

variable {R : Type*} [Ring R] {n : ℕ} (T : FormCalculus R (n + n))

/-! ## The number operators -/

/-- **The number operator `Nᵢ = dxⁱ ∧ ∂_{xᵢ}⌋`**. -/
def numOp (i : Fin (n + n)) : R := T.W i * T.C i

theorem C_mul_W_self (i : Fin (n + n)) : T.C i * T.W i = 1 - T.W i * T.C i := by
  have h := T.C_W i i
  simp only [↓reduceIte] at h
  rw [← h]; abel

private theorem C_mul_W_of_ne {i j : Fin (n + n)} (h : i ≠ j) : T.C i * T.W j = -(T.W j * T.C i) := by
  have h' := T.C_W i j
  simp only [h, ↓reduceIte] at h'
  exact eq_neg_of_add_eq_zero_left h'

private theorem numOp_mul_self (i : Fin (n + n)) : T.numOp i * T.numOp i = T.numOp i := by
  simp only [numOp]
  rw [mul_assoc, ← mul_assoc (T.C i), C_mul_W_self]
  simp only [mul_sub, sub_mul, one_mul, ← mul_assoc, T.W_sq, zero_mul, sub_zero]

theorem numOp_mul_W_self (i : Fin (n + n)) : T.numOp i * T.W i = T.W i := by
  simp only [numOp]
  rw [mul_assoc, C_mul_W_self]
  simp only [mul_sub, mul_one, ← mul_assoc, T.W_sq, zero_mul, sub_zero]

theorem W_mul_numOp_self (i : Fin (n + n)) : T.W i * T.numOp i = 0 := by
  rw [numOp, ← mul_assoc, T.W_sq, zero_mul]

theorem numOp_mul_C_self (i : Fin (n + n)) : T.numOp i * T.C i = 0 := by
  rw [numOp, mul_assoc, T.C_sq, mul_zero]

theorem C_mul_numOp_self (i : Fin (n + n)) : T.C i * T.numOp i = T.C i := by
  simp only [numOp]
  rw [← mul_assoc, C_mul_W_self]
  simp only [sub_mul, one_mul, mul_assoc, T.C_sq, mul_zero, sub_zero]

theorem numOp_mul_W_of_ne {i j : Fin (n + n)} (h : i ≠ j) :
    T.numOp i * T.W j = T.W j * T.numOp i := by
  simp only [numOp]
  rw [mul_assoc, C_mul_W_of_ne T h, mul_neg, ← mul_assoc, T.W_anticomm i j h, neg_mul, neg_neg,
    mul_assoc]

theorem numOp_mul_C_of_ne {i j : Fin (n + n)} (h : i ≠ j) :
    T.numOp i * T.C j = T.C j * T.numOp i := by
  simp only [numOp]
  rw [mul_assoc, T.C_anticomm i j h, mul_neg, ← mul_assoc, ← neg_mul,
    ← C_mul_W_of_ne T (Ne.symm h), mul_assoc]

private theorem numOp_comm (i j : Fin (n + n)) : T.numOp i * T.numOp j = T.numOp j * T.numOp i := by
  by_cases h : i = j
  · rw [h]
  · calc T.numOp i * T.numOp j = T.numOp i * (T.W j * T.C j) := rfl
      _ = T.W j * T.C j * T.numOp i := by
        rw [← mul_assoc, numOp_mul_W_of_ne T h, mul_assoc, numOp_mul_C_of_ne T h, ← mul_assoc]

private theorem numOp_commute_D (i j : Fin (n + n)) : T.numOp i * T.D j = T.D j * T.numOp i := by
  simp only [numOp]
  rw [mul_assoc, T.C_D, ← mul_assoc, T.W_D, mul_assoc]

private theorem numOp_commute_X (i j : Fin (n + n)) : T.numOp i * T.X j = T.X j * T.numOp i := by
  simp only [numOp]
  rw [mul_assoc, T.C_X, ← mul_assoc, T.W_X, mul_assoc]

theorem degreeOp_eq_sum_numOp : T.degreeOp = ∑ i, T.numOp i := rfl

end NumOp

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (T : FormCalculus R (n + n))

/-! ## The products `∏ (1 + a Nᵢ)` -/

/-- **`∏ᵢ (1 + a Nᵢ)`**, the operator `(1 + a)^{degree}`. -/
def parityProd (a : ℂ) : R := (List.ofFn fun i => 1 + a • T.numOp i).prod

/-- **The main involution `γ = ∏ (1 − 2Nᵢ) = (−1)^{degree}`**. -/
def mainInv : R := T.parityProd (-2)

/-- **The sign `κ = ½(1 + i) iᴺ + ½(1 − i)(−i)ᴺ = (−1)^{r(r+1)/2}` of the Clifford conjugation**. -/
def cliffordConj : R :=
  ((1 + Complex.I) / 2) • T.parityProd (Complex.I - 1) +
    ((1 - Complex.I) / 2) • T.parityProd (-Complex.I - 1)

private theorem factor_mul_W (a : ℂ) (i j : Fin (n + n)) :
    (1 + a • T.numOp i) * T.W j = T.W j * ((if i = j then 1 + a else 1) • (1 + a • T.numOp i)) := by
  split_ifs with h
  · subst h
    simp only [add_mul, one_mul, smul_mul_assoc, numOp_mul_W_self, mul_smul_comm, mul_add, mul_one,
      W_mul_numOp_self, smul_zero, add_zero, add_smul, one_smul]
  · simp only [one_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, numOp_mul_W_of_ne T h,
      mul_smul_comm]

private theorem C_mul_factor (a : ℂ) (i j : Fin (n + n)) :
    T.C j * (1 + a • T.numOp i) = ((if i = j then 1 + a else 1) • (1 + a • T.numOp i)) * T.C j := by
  split_ifs with h
  · subst h
    simp only [mul_add, mul_one, mul_smul_comm, C_mul_numOp_self, smul_mul_assoc, add_mul, one_mul,
      numOp_mul_C_self, smul_zero, add_zero, add_smul, one_smul]
  · simp only [one_smul, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
      numOp_mul_C_of_ne T h]

private theorem prod_ite_eq_one_add (a : ℂ) (j : Fin (n + n)) :
    ∏ i, (if i = j then 1 + a else 1) = 1 + a := by
  simp [prod_ite_eq']

/-- `∏(1 + aNᵢ) dxʲ ∧ = (1 + a) dxʲ ∧ ∏(1 + aNᵢ)`. -/
private theorem parityProd_mul_W (a : ℂ) (j : Fin (n + n)) :
    T.parityProd a * T.W j = (1 + a) • (T.W j * T.parityProd a) := by
  rw [parityProd, ofFn_prod_mul_eq _ _ (T.W j) (fun i => T.factor_mul_W a i j), ofFn_prod_smul,
    prod_ite_eq_one_add, mul_smul_comm]

/-- `∂_{xⱼ}⌋ ∏(1 + aNᵢ) = (1 + a) ∏(1 + aNᵢ) ∂_{xⱼ}⌋`. -/
private theorem C_mul_parityProd (a : ℂ) (j : Fin (n + n)) :
    T.C j * T.parityProd a = (1 + a) • (T.parityProd a * T.C j) := by
  rw [parityProd, mul_ofFn_prod_eq _ _ (T.C j) (fun i => T.C_mul_factor a i j), ofFn_prod_smul,
    prod_ite_eq_one_add, smul_mul_assoc]

private theorem factor_comm (a b : ℂ) (i j : Fin (n + n)) :
    (1 + a • T.numOp i) * (1 + b • T.numOp j) = (1 + b • T.numOp j) * (1 + a • T.numOp i) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, T.numOp_comm i j]
  module

private theorem factor_mul_factor (a b : ℂ) (i : Fin (n + n)) :
    (1 + a • T.numOp i) * (1 + b • T.numOp i) = 1 + (a + b + a * b) • T.numOp i := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, numOp_mul_self]
  module

private theorem parityProd_mul_parityProd (a b : ℂ) :
    T.parityProd a * T.parityProd b = T.parityProd (a + b + a * b) := by
  rw [parityProd, parityProd, ofFn_prod_mul_ofFn_prod _ _ fun i j => T.factor_comm a b i j,
    parityProd]
  simp only [factor_mul_factor]

private theorem parityProd_comm (a b : ℂ) : T.parityProd a * T.parityProd b = T.parityProd b * T.parityProd a := by
  rw [parityProd_mul_parityProd, parityProd_mul_parityProd]
  congr 1
  ring

private theorem parityProd_zero : T.parityProd 0 = 1 := by
  simp [parityProd]

private theorem parityProd_commute_D (a : ℂ) (i : Fin (n + n)) :
    T.parityProd a * T.D i = T.D i * T.parityProd a := by
  rw [parityProd, ofFn_prod_mul_eq (fun k => 1 + a • T.numOp k) (fun k => 1 + a • T.numOp k) (T.D i)
    (fun k => by simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, numOp_commute_D,
      mul_smul_comm])]

private theorem parityProd_commute_X (a : ℂ) (i : Fin (n + n)) :
    T.parityProd a * T.X i = T.X i * T.parityProd a := by
  rw [parityProd, ofFn_prod_mul_eq (fun k => 1 + a • T.numOp k) (fun k => 1 + a • T.numOp k) (T.X i)
    (fun k => by simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, numOp_commute_X,
      mul_smul_comm])]

private theorem mainInv_mul_W (j : Fin (n + n)) : T.mainInv * T.W j = -(T.W j * T.mainInv) := by
  rw [mainInv, parityProd_mul_W]; norm_num

private theorem C_mul_mainInv (j : Fin (n + n)) : T.C j * T.mainInv = -(T.mainInv * T.C j) := by
  rw [mainInv, C_mul_parityProd]; norm_num

private theorem mainInv_mul_C (j : Fin (n + n)) : T.mainInv * T.C j = -(T.C j * T.mainInv) := by
  rw [C_mul_mainInv, neg_neg]

private theorem mainInv_mul_self : T.mainInv * T.mainInv = 1 := by
  rw [mainInv, parityProd_mul_parityProd, ← T.parityProd_zero]; norm_num

private theorem mainInv_mul_parityProd_I : T.mainInv * T.parityProd (Complex.I - 1) =
    T.parityProd (-Complex.I - 1) := by
  rw [mainInv, parityProd_mul_parityProd]; congr 1; ring

private theorem mainInv_mul_parityProd_negI : T.mainInv * T.parityProd (-Complex.I - 1) =
    T.parityProd (Complex.I - 1) := by
  rw [mainInv, parityProd_mul_parityProd]; congr 1; ring

private theorem cliffordConj_mul_W (j : Fin (n + n)) :
    T.cliffordConj * T.W j = -(T.W j * T.mainInv * T.cliffordConj) := by
  simp only [cliffordConj, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, parityProd_mul_W,
    mul_assoc, mainInv_mul_parityProd_I, mainInv_mul_parityProd_negI, smul_smul, neg_add, ← neg_smul]
  rw [add_comm]
  congr 1 <;> congr 1 <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem cliffordConj_mul_C (j : Fin (n + n)) :
    T.cliffordConj * T.C j = T.C j * T.mainInv * T.cliffordConj := by
  have h1 : T.parityProd (Complex.I - 1) * T.C j =
      (-Complex.I) • (T.C j * T.parityProd (Complex.I - 1)) := by
    rw [C_mul_parityProd, smul_smul]; ring_nf; simp [Complex.I_sq]
  have h2 : T.parityProd (-Complex.I - 1) * T.C j =
      Complex.I • (T.C j * T.parityProd (-Complex.I - 1)) := by
    rw [C_mul_parityProd, smul_smul]; ring_nf; simp [Complex.I_sq]
  simp only [cliffordConj, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, h1, h2,
    mainInv_mul_parityProd_I, mainInv_mul_parityProd_negI, smul_smul]
  rw [add_comm]
  congr 1 <;> congr 1 <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem parityProd_I_mul_self : T.parityProd (Complex.I - 1) * T.parityProd (Complex.I - 1) =
    T.mainInv := by
  rw [parityProd_mul_parityProd, mainInv]; congr 1; ring_nf; simp [Complex.I_sq]; ring

private theorem parityProd_negI_mul_self :
    T.parityProd (-Complex.I - 1) * T.parityProd (-Complex.I - 1) = T.mainInv := by
  rw [parityProd_mul_parityProd, mainInv]; congr 1; ring_nf; simp [Complex.I_sq]; ring

private theorem parityProd_I_mul_negI : T.parityProd (Complex.I - 1) * T.parityProd (-Complex.I - 1) = 1 := by
  rw [parityProd_mul_parityProd, ← T.parityProd_zero]; congr 1; ring_nf; simp [Complex.I_sq]

private theorem parityProd_negI_mul_I : T.parityProd (-Complex.I - 1) * T.parityProd (Complex.I - 1) = 1 := by
  rw [parityProd_comm, parityProd_I_mul_negI]

/-- **`κ² = 1`**. -/
private theorem cliffordConj_mul_self : T.cliffordConj * T.cliffordConj = 1 := by
  simp only [cliffordConj, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, parityProd_I_mul_self,
    parityProd_negI_mul_self, parityProd_I_mul_negI, parityProd_negI_mul_I]
  rw [← one_smul ℂ (1 : R)]
  herm_scalars

private theorem mainInv_commute_cliffordConj : T.mainInv * T.cliffordConj = T.cliffordConj * T.mainInv := by
  simp only [cliffordConj, mainInv, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    T.parityProd_comm (-2)]

/-! ## The pseudoscalar -/

/-- **The left multiplication by the pseudoscalar `e_M = e₁ ⋯ e_{2n}`**, `eᵢ = dxⁱ ∧ − ∂_{xᵢ}⌋`. -/
def pseudo : R := T.cliffordSystem.gens.pseudoscalar

omit [Algebra ℂ R] in
private theorem pseudo_eq : T.pseudo = (List.ofFn fun i => T.W i - T.C i).prod := rfl

omit [Algebra ℂ R] in
/-- `eᵢ = dxⁱ ∧ − ∂_{xᵢ}⌋` anticommutes with `dxʲ ∧ + ∂_{xⱼ}⌋`. -/
private theorem G_mul_H_add (i j : Fin (n + n)) :
    (T.W i - T.C i) * (T.W j + T.C j) + (T.W j + T.C j) * (T.W i - T.C i) = 0 := by
  have e : (T.W i - T.C i) * (T.W j + T.C j) + (T.W j + T.C j) * (T.W i - T.C i) =
      (T.W i * T.W j + T.W j * T.W i) - (T.C i * T.C j + T.C j * T.C i) +
        (T.C j * T.W i + T.W i * T.C j) - (T.C i * T.W j + T.W j * T.C i) := by noncomm_ring
  rw [e, T.W_mul_W_add, T.C_mul_C_add, T.C_W j i, T.C_W i j]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem pseudo_mul_H (j : Fin (n + n)) : T.pseudo * (T.W j + T.C j) = (T.W j + T.C j) * T.pseudo := by
  rw [pseudo_eq, ofFn_prod_mul_eq (fun i => T.W i - T.C i) (fun i => (-1 : ℂ) • (T.W i - T.C i))
    (T.W j + T.C j) fun i => by
      rw [neg_one_smul, mul_neg]; exact eq_neg_of_add_eq_zero_left (T.G_mul_H_add i j),
    ofFn_prod_smul, prod_const, card_univ, Fintype.card_fin,
    show (-1 : ℂ) ^ (n + n) = 1 by rw [← two_mul, pow_mul]; norm_num, one_smul]

private theorem pseudo_mul_G (j : Fin (n + n)) :
    T.pseudo * (T.W j - T.C j) = -((T.W j - T.C j) * T.pseudo) := by
  have h := T.cliffordSystem.gens.pseudoscalar_mul_G j
  rw [show (-1 : ℂ) ^ (n + n + 1) = -1 by rw [pow_succ, ← two_mul, pow_mul]; norm_num,
    neg_one_smul] at h
  exact h

/-- **`e_M dxʲ ∧ = ∂_{xⱼ}⌋ e_M`**. -/
theorem pseudo_mul_W (j : Fin (n + n)) : T.pseudo * T.W j = T.C j * T.pseudo := by
  have : T.pseudo * T.W j =
      (1 / 2 : ℂ) • (T.pseudo * (T.W j - T.C j) + T.pseudo * (T.W j + T.C j)) := by
    rw [← mul_add, ← mul_smul_comm]; congr 1; module
  rw [this, pseudo_mul_G, pseudo_mul_H]
  simp only [sub_mul, add_mul]
  module

/-- **`e_M ∂_{xⱼ}⌋ = dxʲ ∧ e_M`**. -/
private theorem pseudo_mul_C (j : Fin (n + n)) : T.pseudo * T.C j = T.W j * T.pseudo := by
  have : T.pseudo * T.C j =
      (1 / 2 : ℂ) • (T.pseudo * (T.W j + T.C j) - T.pseudo * (T.W j - T.C j)) := by
    rw [← mul_sub, ← mul_smul_comm]; congr 1; module
  rw [this, pseudo_mul_G, pseudo_mul_H]
  simp only [sub_mul, add_mul]
  module

omit [Algebra ℂ R] in
private theorem pseudo_commute_D (i : Fin (n + n)) : T.pseudo * T.D i = T.D i * T.pseudo := by
  rw [pseudo_eq, ofFn_prod_mul_eq (fun k => T.W k - T.C k) (fun k => T.W k - T.C k) (T.D i)
    fun k => by rw [sub_mul, mul_sub, T.W_D, T.C_D]]

omit [Algebra ℂ R] in
private theorem pseudo_commute_X (i : Fin (n + n)) : T.pseudo * T.X i = T.X i * T.pseudo := by
  rw [pseudo_eq, ofFn_prod_mul_eq (fun k => T.W k - T.C k) (fun k => T.W k - T.C k) (T.X i)
    fun k => by rw [sub_mul, mul_sub, T.W_X, T.C_X]]

omit [Algebra ℂ R] in
private theorem neg_one_pow_half (n : ℕ) : (-1 : ℂ) ^ ((n + n) * (n + n + 1) / 2) = (-1) ^ n := by
  rw [show (n + n) * (n + n + 1) / 2 = (2 * n + 1) * n by
    rw [show (n + n) * (n + n + 1) = 2 * ((2 * n + 1) * n) by ring]
    exact Nat.mul_div_cancel_left _ two_pos, pow_mul, Odd.neg_one_pow ⟨n, rfl⟩]

/-- **`e_M² = (−1)^{2n(2n+1)/2} = (−1)ⁿ`**. -/
private theorem pseudo_mul_self : T.pseudo * T.pseudo = ((-1 : ℂ) ^ n) • (1 : R) := by
  rw [pseudo, CliffordGens.pseudoscalar_mul_self, neg_one_pow_half]

private theorem pseudo_mul_numOp (j : Fin (n + n)) : T.pseudo * T.numOp j = (1 - T.numOp j) * T.pseudo := by
  rw [numOp, ← mul_assoc, pseudo_mul_W, mul_assoc, pseudo_mul_C, ← mul_assoc, C_mul_W_self]

private theorem pseudo_mul_parityProd (a a' : ℂ) (h : (1 + a) * a' = -a) :
    T.pseudo * T.parityProd a = ((1 + a) ^ (n + n)) • (T.parityProd a' * T.pseudo) := by
  rw [parityProd, mul_ofFn_prod_eq (fun i => 1 + a • T.numOp i)
    (fun i => (1 + a) • (1 + a' • T.numOp i)) T.pseudo fun i => by
      simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pseudo_mul_numOp,
        sub_mul, smul_add, smul_smul, h]
      module,
    ofFn_prod_smul, prod_const, card_univ, Fintype.card_fin, smul_mul_assoc, parityProd]

private theorem pseudo_mul_parityProd_I :
    T.pseudo * T.parityProd (Complex.I - 1) =
      ((-1 : ℂ) ^ n) • (T.parityProd (-Complex.I - 1) * T.pseudo) := by
  rw [T.pseudo_mul_parityProd (Complex.I - 1) (-Complex.I - 1) (by ring_nf; rw [Complex.I_sq]; ring)]
  congr 1
  rw [show 1 + (Complex.I - 1) = Complex.I by ring, ← two_mul, pow_mul, Complex.I_sq]

private theorem pseudo_mul_parityProd_negI :
    T.pseudo * T.parityProd (-Complex.I - 1) =
      ((-1 : ℂ) ^ n) • (T.parityProd (Complex.I - 1) * T.pseudo) := by
  rw [T.pseudo_mul_parityProd (-Complex.I - 1) (Complex.I - 1) (by ring_nf; rw [Complex.I_sq]; ring)]
  congr 1
  rw [show 1 + (-Complex.I - 1) = -Complex.I by ring, ← two_mul, pow_mul, neg_sq, Complex.I_sq]

private theorem pseudo_commute_mainInv : T.pseudo * T.mainInv = T.mainInv * T.pseudo := by
  rw [mainInv, T.pseudo_mul_parityProd (-2) (-2) (by norm_num), ← two_mul, pow_mul]
  norm_num

private theorem pseudo_mul_cliffordConj :
    T.pseudo * T.cliffordConj = ((-1 : ℂ) ^ n) • (T.mainInv * T.cliffordConj * T.pseudo) := by
  simp only [cliffordConj, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, pseudo_mul_parityProd_I,
    pseudo_mul_parityProd_negI, mainInv_mul_parityProd_I, mainInv_mul_parityProd_negI, smul_add,
    smul_smul]
  module

/-! ## The Hodge star -/

/-- **The Hodge star `∗ = e_M κ`**: `∗F_r = (−1)^{r(r+1)/2} e_M F_r` ([BDeSS11, §6], [BDS05]). -/
def hodge : R := T.pseudo * T.cliffordConj

/-- **`∗ dxʲ ∧ = −∂_{xⱼ}⌋ γ ∗`**. -/
theorem hodge_mul_W (j : Fin (n + n)) : T.hodge * T.W j = -(T.C j * T.mainInv * T.hodge) := by
  rw [hodge, mul_assoc, cliffordConj_mul_W, mul_neg, ← mul_assoc, ← mul_assoc, pseudo_mul_W,
    mul_assoc (T.C j), pseudo_commute_mainInv]
  simp only [mul_assoc]

/-- **`∗ ∂_{xⱼ}⌋ = dxʲ ∧ γ ∗`**. -/
theorem hodge_mul_C (j : Fin (n + n)) : T.hodge * T.C j = T.W j * T.mainInv * T.hodge := by
  rw [hodge, mul_assoc, cliffordConj_mul_C, ← mul_assoc, ← mul_assoc, pseudo_mul_C,
    mul_assoc (T.W j), pseudo_commute_mainInv]
  simp only [mul_assoc]

private theorem hodge_commute_D (i : Fin (n + n)) : T.hodge * T.D i = T.D i * T.hodge := by
  have hκ : T.cliffordConj * T.D i = T.D i * T.cliffordConj := by
    simp only [cliffordConj, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, parityProd_commute_D]
  rw [hodge, mul_assoc, hκ, ← mul_assoc, pseudo_commute_D, mul_assoc]

private theorem hodge_commute_X (i : Fin (n + n)) : T.hodge * T.X i = T.X i * T.hodge := by
  have hκ : T.cliffordConj * T.X i = T.X i * T.cliffordConj := by
    simp only [cliffordConj, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, parityProd_commute_X]
  rw [hodge, mul_assoc, hκ, ← mul_assoc, pseudo_commute_X, mul_assoc]

private theorem hodge_commute_mainInv : T.hodge * T.mainInv = T.mainInv * T.hodge := by
  rw [hodge, mul_assoc, ← mainInv_commute_cliffordConj, ← mul_assoc, pseudo_commute_mainInv,
    mul_assoc]

/-- **`∗² = γ`**, i.e. `∗² = (−1)^{r(2n−r)} = (−1)ʳ` on `r`-forms. -/
theorem hodge_mul_hodge : T.hodge * T.hodge = T.mainInv := by
  have h1 : T.hodge * T.hodge =
      ((-1 : ℂ) ^ n) • (T.mainInv * T.cliffordConj * (T.pseudo * T.pseudo) * T.cliffordConj) := by
    rw [hodge, ← mul_assoc, pseudo_mul_cliffordConj, smul_mul_assoc, smul_mul_assoc]
    simp only [mul_assoc]
  rw [h1, pseudo_mul_self, mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, ← two_mul, pow_mul,
    mul_one, mul_assoc, cliffordConj_mul_self]
  norm_num

/-- **`∗⁻¹ = γ∗`**. -/
theorem hodge_mul_mainInv_hodge : T.hodge * (T.mainInv * T.hodge) = 1 ∧
    T.mainInv * T.hodge * T.hodge = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, hodge_commute_mainInv, mul_assoc, hodge_mul_hodge, mainInv_mul_self]
  · rw [mul_assoc, hodge_mul_hodge, mainInv_mul_self]

private theorem hodge_conj_W (j : Fin (n + n)) : T.hodge * T.W j * T.hodge = -T.C j := by
  rw [hodge_mul_W, neg_mul, mul_assoc, hodge_mul_hodge, mul_assoc, mainInv_mul_self, mul_one]

private theorem hodge_conj_C (j : Fin (n + n)) : T.hodge * T.C j * T.hodge = T.W j := by
  rw [hodge_mul_C, mul_assoc, hodge_mul_hodge, mul_assoc, mainInv_mul_self, mul_one]

private theorem hodge_conj_smul (c : ℂ) (a : R) :
    T.hodge * (c • a) * T.hodge = c • (T.hodge * a * T.hodge) := by
  rw [mul_smul_comm, smul_mul_assoc]

private theorem hodge_conj_sum {ι : Type*} (s : Finset ι) (a : ι → R) :
    T.hodge * (∑ i ∈ s, a i) * T.hodge = ∑ i ∈ s, T.hodge * a i * T.hodge := by
  rw [mul_sum, sum_mul]

private theorem hodge_conj_mul_of_commute (a b : R) (hb : b * T.hodge = T.hodge * b) :
    T.hodge * (a * b) * T.hodge = T.hodge * a * T.hodge * b := by
  rw [mul_assoc, mul_assoc, hb, ← mul_assoc, ← mul_assoc]

private theorem derivVec_commute_hodge (u : Fin (n + n) → ℂ) :
    T.derivVec u * T.hodge = T.hodge * T.derivVec u := by
  simp only [derivVec, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, hodge_commute_D]

private theorem hodge_conj_wedgeVec (u : Fin (n + n) → ℂ) :
    T.hodge * T.wedgeVec u * T.hodge = -T.contractVec u := by
  simp only [wedgeVec, contractVec, hodge_conj_sum, hodge_conj_smul, hodge_conj_W, smul_neg,
    sum_neg_distrib]

private theorem hodge_conj_contractVec (u : Fin (n + n) → ℂ) :
    T.hodge * T.contractVec u * T.hodge = T.wedgeVec u := by
  simp only [wedgeVec, contractVec, hodge_conj_sum, hodge_conj_smul, hodge_conj_C]

private theorem smul_wedgeVec (c : ℂ) (u : Fin (n + n) → ℂ) : c • T.wedgeVec u = T.wedgeVec (c • u) := by
  simp only [wedgeVec, smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

omit [Algebra ℂ R] in
private theorem dzCoeff_eq (j : Fin n) : dzCoeff j = (2 : ℂ) • pzcCoeff j := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [dzCoeff, pzcCoeff, Fin.append_left, Fin.append_right, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul] <;> split_ifs <;> ring

omit [Algebra ℂ R] in
private theorem dzcCoeff_eq (j : Fin n) : dzcCoeff j = (2 : ℂ) • pzCoeff j := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [dzcCoeff, pzCoeff, Fin.append_left, Fin.append_right, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul] <;> split_ifs <;> ring

private theorem Dz_commute_hodge (j : Fin n) : T.Dz j * T.hodge = T.hodge * T.Dz j :=
  T.derivVec_commute_hodge _

private theorem Dzc_commute_hodge (j : Fin n) : T.Dzc j * T.hodge = T.hodge * T.Dzc j :=
  T.derivVec_commute_hodge _

/-! ### `d* = ∗d∗`, `∗d*∗ = −d` and their Hermitean refinements ([BDeSS11, Propositions 6.2–6.3]) -/

private theorem hodge_conj_W_mul_D (i j : Fin (n + n)) :
    T.hodge * (T.W i * T.D j) * T.hodge = -(T.C i * T.D j) := by
  rw [T.hodge_conj_mul_of_commute _ _ (T.hodge_commute_D j).symm, hodge_conj_W, neg_mul]

private theorem hodge_conj_C_mul_D (i j : Fin (n + n)) :
    T.hodge * (T.C i * T.D j) * T.hodge = T.W i * T.D j := by
  rw [T.hodge_conj_mul_of_commute _ _ (T.hodge_commute_D j).symm, hodge_conj_C]

/-- **`d* = ∗d∗`**. -/
theorem hodge_conj_d : T.hodge * T.d * T.hodge = T.dStar := by
  simp only [d, dStar, hodge_conj_sum, hodge_conj_W_mul_D, sum_neg_distrib]

/-- **`∗d*∗ = −d`**. -/
theorem hodge_conj_dStar : T.hodge * T.dStar * T.hodge = -T.d := by
  simp only [d, dStar, mul_neg, neg_mul, hodge_conj_sum, hodge_conj_C_mul_D]

/-- **`d|* = ∗d|∗`**. -/
theorem hodge_conj_dTw : T.hodge * T.dTw * T.hodge = T.dStarTw := by
  simp only [dTw, dStarTw, hodge_conj_sum, mul_sub, sub_mul, hodge_conj_W_mul_D,
    ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by abel

/-- **`∗d|*∗ = −d|`**. -/
theorem hodge_conj_dStarTw : T.hodge * T.dStarTw * T.hodge = -T.dTw := by
  simp only [dTw, dStarTw, mul_neg, neg_mul, hodge_conj_sum, mul_sub, sub_mul, hodge_conj_C_mul_D]

/-- **`∂̄* = ∗∂∗`** (`∂*ᶜ = ∗(∂∧)∗`). -/
theorem hodge_conj_del : T.hodge * T.del * T.hodge = T.delBarStar := by
  simp only [del, delBarStar, hodge_conj_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [T.hodge_conj_mul_of_commute _ _ (T.Dz_commute_hodge j), dzW, hodge_conj_wedgeVec,
    dzCoeff_eq, ← smul_contractVec, czcC]
  simp only [neg_mul, smul_mul_assoc, neg_smul]

/-- **`∗∂̄*∗ = −∂`**. -/
theorem hodge_conj_delBarStar : T.hodge * T.delBarStar * T.hodge = -T.del := by
  simp only [del, delBarStar, hodge_conj_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [T.hodge_conj_mul_of_commute _ _ (T.Dz_commute_hodge j), hodge_conj_smul, czcC,
    hodge_conj_contractVec, dzW, dzCoeff_eq, ← smul_wedgeVec, smul_mul_assoc, smul_mul_assoc,
    ← neg_smul]

/-- **`∂* = ∗∂̄∗`** (`∂* = ∗(∂ᶜ∧)∗`). -/
theorem hodge_conj_delBar : T.hodge * T.delBar * T.hodge = T.delStar := by
  simp only [delBar, delStar, hodge_conj_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [T.hodge_conj_mul_of_commute _ _ (T.Dzc_commute_hodge j), dzcW, hodge_conj_wedgeVec,
    dzcCoeff_eq, ← smul_contractVec, czC]
  simp only [neg_mul, smul_mul_assoc, neg_smul]

/-- **`∗∂*∗ = −∂̄`**. -/
theorem hodge_conj_delStar : T.hodge * T.delStar * T.hodge = -T.delBar := by
  simp only [delBar, delStar, hodge_conj_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [T.hodge_conj_mul_of_commute _ _ (T.Dzc_commute_hodge j), hodge_conj_smul, czC,
    hodge_conj_contractVec, dzcW, dzcCoeff_eq, ← smul_wedgeVec, smul_mul_assoc, smul_mul_assoc,
    ← neg_smul]

/-- **`∂_z • = ∗(∂_z ∧)∗`**. -/
theorem hodge_conj_hWedge : T.hodge * T.hWedge * T.hodge = T.hDot := by
  rw [hWedge_eq_del, hodge_conj_smul, hodge_conj_del, hDot_eq_delBarStar]

/-- **`∗(∂_z •)∗ = −∂_z ∧`**. -/
theorem hodge_conj_hDot : T.hodge * T.hDot * T.hodge = -T.hWedge := by
  rw [hDot_eq_delBarStar, hodge_conj_smul, hodge_conj_delBarStar, hWedge_eq_del, smul_neg]

/-- **`∂_z† • = ∗(∂_z† ∧)∗`**. -/
theorem hodge_conj_hWedgeDagger : T.hodge * T.hWedgeDagger * T.hodge = T.hDotDagger := by
  rw [hWedgeDagger_eq_delBar, hodge_conj_smul, hodge_conj_delBar, hDotDagger_eq_delStar]

/-- **`∗(∂_z† •)∗ = −∂_z† ∧`**. -/
theorem hodge_conj_hDotDagger : T.hodge * T.hDotDagger * T.hodge = -T.hWedgeDagger := by
  rw [hDotDagger_eq_delStar, hodge_conj_smul, hodge_conj_delStar, hWedgeDagger_eq_delBar, smul_neg]

/-! ### The degree and the bidegree under `∗` -/

private theorem mainInv_mul_mainInv_mul (x : R) : T.mainInv * (T.mainInv * x) = x := by
  rw [← mul_assoc, mainInv_mul_self, one_mul]

private theorem hodge_mul_W_mul (j : Fin (n + n)) (x : R) :
    T.hodge * (T.W j * x) = -(T.C j * (T.mainInv * (T.hodge * x))) := by
  rw [← mul_assoc, hodge_mul_W]; simp only [neg_mul, mul_assoc]

private theorem hodge_mul_C_mul (j : Fin (n + n)) (x : R) :
    T.hodge * (T.C j * x) = T.W j * (T.mainInv * (T.hodge * x)) := by
  rw [← mul_assoc, hodge_mul_C]; simp only [mul_assoc]

private theorem mainInv_mul_W_mul (j : Fin (n + n)) (x : R) :
    T.mainInv * (T.W j * x) = -(T.W j * (T.mainInv * x)) := by
  rw [← mul_assoc, mainInv_mul_W]; simp only [neg_mul, mul_assoc]

/-- `∗ dxᵃ ∧ ∂_{x_b}⌋ = ∂_{xₐ}⌋ dxᵇ ∧ ∗`. -/
private theorem hodge_mul_W_mul_C (a b : Fin (n + n)) :
    T.hodge * (T.W a * T.C b) = T.C a * T.W b * T.hodge := by
  rw [← mul_one (T.C b), hodge_mul_W_mul, hodge_mul_C_mul, mainInv_mul_W_mul,
    mainInv_mul_mainInv_mul, mul_one]
  simp only [mul_neg, neg_neg, mul_assoc]

private theorem hodge_mul_wedgeVec_mul_contractVec (u v : Fin (n + n) → ℂ) :
    T.hodge * (T.wedgeVec u * T.contractVec v) = T.contractVec u * T.wedgeVec v * T.hodge := by
  simp only [wedgeVec, contractVec, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm,
    hodge_mul_W_mul_C]

private theorem hodge_mul_dzW_mul_czC (j : Fin n) :
    T.hodge * (T.dzW j * T.czC j) = (1 - T.dzcW j * T.czcC j) * T.hodge := by
  rw [dzW, czC, hodge_mul_wedgeVec_mul_contractVec, dzCoeff_eq, ← smul_contractVec, smul_mul_assoc,
    ← mul_smul_comm, smul_wedgeVec, ← dzcCoeff_eq]
  congr 1
  have h := T.czcC_dzcW j j
  simp only [↓reduceIte] at h
  exact eq_sub_of_add_eq h

private theorem hodge_mul_dzcW_mul_czcC (j : Fin n) :
    T.hodge * (T.dzcW j * T.czcC j) = (1 - T.dzW j * T.czC j) * T.hodge := by
  rw [dzcW, czcC, hodge_mul_wedgeVec_mul_contractVec, dzcCoeff_eq, ← smul_contractVec,
    smul_mul_assoc, ← mul_smul_comm, smul_wedgeVec, ← dzCoeff_eq]
  congr 1
  have h := T.czC_dzW j j
  simp only [↓reduceIte] at h
  exact eq_sub_of_add_eq h

omit [Algebra ℂ R] in
theorem sum_one_eq_natCast : ∑ _j : Fin n, (1 : R) = (n : R) := by
  simp

/-- **`∗P = (n − Q)∗`**. -/
theorem hodge_mul_numP : T.hodge * T.numP = ((n : R) - T.numQ) * T.hodge := by
  rw [numP, mul_sum, sum_congr rfl fun j _ => T.hodge_mul_dzW_mul_czC j, ← sum_mul, sum_sub_distrib,
    sum_one_eq_natCast, numQ]

/-- **`∗Q = (n − P)∗`**. -/
private theorem hodge_mul_numQ : T.hodge * T.numQ = ((n : R) - T.numP) * T.hodge := by
  rw [numQ, mul_sum, sum_congr rfl fun j _ => T.hodge_mul_dzcW_mul_czcC j, ← sum_mul,
    sum_sub_distrib, sum_one_eq_natCast, numP]

/-- **`∗ d⌋ = (2n − d⌋)∗`**. -/
private theorem hodge_mul_degreeOp : T.hodge * T.degreeOp = (((n + n : ℕ) : R) - T.degreeOp) * T.hodge := by
  rw [← T.degreeOp_add_codegreeOp, add_sub_cancel_left, degreeOp, codegreeOp, mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => T.hodge_mul_W_mul_C i i

private theorem pseudo_mul_degreeOp : T.pseudo * T.degreeOp = (((n + n : ℕ) : R) - T.degreeOp) * T.pseudo := by
  rw [degreeOp_eq_sum_numOp, mul_sum, sum_congr rfl fun i _ => T.pseudo_mul_numOp i, ← sum_mul,
    sum_sub_distrib]
  simp

/-! ### The vacuum: `d`, `d|`, `∂`, `∂̄` do not vanish -/

theorem not_eq_hodge_conj_of_neg {A B : R} (hB : T.hodge * B * T.hodge = -A) (hA : A ≠ 0) :
    A ≠ T.hodge * B * T.hodge := by
  intro h
  rw [hB, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
  exact hA ((smul_eq_zero.1 h).resolve_left two_ne_zero)

section Module

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (T : FormCalculus (Module.End ℂ M) (n + n))

private theorem neg_one_zpow_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [show a = b + (a - b) by ring, zpow_add₀ (by norm_num), h.neg_one_zpow, mul_one]

private theorem numOp_apply_numOp (i : Fin (n + n)) (F : M) : T.numOp i (T.numOp i F) = T.numOp i F := by
  rw [← mul_apply_eq_comp, numOp_mul_self]

private theorem listSum_numOp_comm (l : List (Fin (n + n))) (k : Fin (n + n)) :
    (l.map T.numOp).sum * T.numOp k = T.numOp k * (l.map T.numOp).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, add_mul, mul_add, ih, T.numOp_comm i k]

/-- `∏_{i ∈ l} (1 + a Nᵢ) F = (1 + a)ʳ F` when `∑_{i ∈ l} Nᵢ F = r F`. -/
private theorem listProd_apply_of_listSum (a : ℂ) (ha : 1 + a ≠ 0) (l : List (Fin (n + n))) :
    ∀ (r : ℤ) (F : M), (l.map T.numOp).sum F = (r : ℂ) • F →
      (l.map fun i => 1 + a • T.numOp i).prod F = ((1 + a) ^ r) • F := by
  induction l with
  | nil =>
    intro r F h
    simp only [List.map_nil, List.sum_nil, LinearMap.zero_apply, List.prod_nil,
      one_apply_eq_self] at h ⊢
    by_cases hr : r = 0
    · simp [hr]
    · have : F = 0 := (smul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast hr)
      simp [this]
  | cons k l ih =>
    intro r F h
    simp only [List.map_cons, List.sum_cons, List.prod_cons, LinearMap.add_apply] at h ⊢
    set S := (l.map T.numOp).sum
    set P := (l.map fun i => 1 + a • T.numOp i).prod
    have hSF : S F = (r : ℂ) • F - T.numOp k F := by rw [← h]; abel
    have hcomm : ∀ x, S (T.numOp k x) = T.numOp k (S x) := fun x => by
      rw [← mul_apply_eq_comp, T.listSum_numOp_comm, mul_apply_eq_comp]
    have hS1 : S (T.numOp k F) = ((r - 1 : ℤ) : ℂ) • T.numOp k F := by
      rw [hcomm, hSF, map_sub, map_smul, numOp_apply_numOp]; push_cast; module
    have hS0 : S (F - T.numOp k F) = (r : ℂ) • (F - T.numOp k F) := by
      rw [map_sub, hSF, hS1]; push_cast; module
    have h1 := ih (r - 1) _ hS1
    have h0 := ih r _ hS0
    have hP : P F = ((1 + a) ^ r) • (F - T.numOp k F) + ((1 + a) ^ (r - 1)) • T.numOp k F := by
      rw [← h0, ← h1, ← map_add, sub_add_cancel]
    rw [mul_apply_eq_comp, hP]
    simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, map_add, map_smul,
      map_sub, numOp_apply_numOp, zpow_sub_one₀ ha]
    have e : ∀ x : M, ((1 + a) ^ r * (1 + a)⁻¹) • (x + a • x) = (1 + a) ^ r • x := fun x => by
      rw [show x + a • x = (1 + a) • x by module, smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    rw [e]
    module

/-- **`∏ (1 + a Nᵢ) = (1 + a)ʳ` on the forms of degree `r`**. -/
theorem parityProd_apply_of_degree (a : ℂ) (ha : 1 + a ≠ 0) {r : ℤ} {F : M}
    (hF : T.degreeOp F = (r : ℂ) • F) : T.parityProd a F = ((1 + a) ^ r) • F := by
  have h := T.listProd_apply_of_listSum a ha (List.finRange (n + n)) r F (by
    rw [← List.ofFn_eq_map, List.sum_ofFn]; exact hF)
  rwa [← List.ofFn_eq_map] at h

/-- **`γ = (−1)ʳ` on the forms of degree `r`**. -/
private theorem mainInv_apply_of_degree {r : ℤ} {F : M} (hF : T.degreeOp F = (r : ℂ) • F) :
    T.mainInv F = ((-1 : ℂ) ^ r) • F := by
  rw [mainInv, T.parityProd_apply_of_degree _ (by norm_num) hF]; norm_num

/-- `½(1 + i) iʳ + ½(1 − i)(−i)ʳ = (−1)^{r(r+1)/2}`. -/
private theorem clifford_sign (r : ℕ) :
    (1 + Complex.I) / 2 * Complex.I ^ r + (1 - Complex.I) / 2 * (-Complex.I) ^ r =
      (-1) ^ (r * (r + 1) / 2) := by
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 4 ∧ r = 4 * q + s :=
    ⟨r / 4, r % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod r 4).symm⟩
  have hI : Complex.I ^ (4 * q) = 1 := by rw [pow_mul, Complex.I_pow_four, one_pow]
  have hI' : (-Complex.I) ^ (4 * q) = 1 := by rw [pow_mul, neg_pow, Complex.I_pow_four]; norm_num
  have e : (4 * q + s) * (4 * q + s + 1) / 2 = s * (s + 1) / 2 + 2 * (4 * q * q + 2 * q * s + q) := by
    rw [show (4 * q + s) * (4 * q + s + 1) = s * (s + 1) + 2 * (2 * (4 * q * q + 2 * q * s + q)) by
      ring, Nat.add_mul_div_left _ _ two_pos]
  rw [pow_add, pow_add, hI, hI', e, pow_add, pow_mul]
  interval_cases s <;> simp [pow_succ, Complex.ext_iff] <;> norm_num

/-- **`κ = (−1)^{r(r+1)/2}` on the forms of degree `r`**. -/
theorem cliffordConj_apply_of_degree {r : ℕ} {F : M} (hF : T.degreeOp F = (r : ℂ) • F) :
    T.cliffordConj F = ((-1 : ℂ) ^ (r * (r + 1) / 2)) • F := by
  have hF' : T.degreeOp F = ((r : ℤ) : ℂ) • F := by exact_mod_cast hF
  rw [cliffordConj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    T.parityProd_apply_of_degree _ (by ring_nf; exact Complex.I_ne_zero) hF',
    T.parityProd_apply_of_degree _ (by ring_nf; simp [Complex.I_ne_zero]) hF', smul_smul, smul_smul,
    ← add_smul, ← clifford_sign]
  congr 1
  rw [show 1 + (Complex.I - 1) = Complex.I by ring, show 1 + (-Complex.I - 1) = -Complex.I by ring,
    zpow_natCast, zpow_natCast]

/-- **`∗F_r = (−1)^{r(r+1)/2} e_M F_r`**. -/
theorem hodge_apply_of_degree {r : ℕ} {F : M} (hF : T.degreeOp F = (r : ℂ) • F) :
    T.hodge F = ((-1 : ℂ) ^ (r * (r + 1) / 2)) • T.pseudo F := by
  rw [hodge, mul_apply_eq_comp, T.cliffordConj_apply_of_degree hF, map_smul]

/-- **`∗ : 𝓔^r → 𝓔^{2n−r}`**. -/
theorem degreeOp_hodge {r : ℂ} {F : M} (hF : T.degreeOp F = r • F) :
    T.degreeOp (T.hodge F) = (((n + n : ℕ) : ℂ) - r) • T.hodge F := by
  have h := congrArg (fun L : Module.End ℂ M => L F) T.hodge_mul_degreeOp
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, natCast_apply_eq_smul, hF,
    map_smul] at h
  rw [sub_smul, Nat.cast_smul_eq_nsmul]
  rw [h]; abel

private theorem degreeOp_pseudo {r : ℂ} {F : M} (hF : T.degreeOp F = r • F) :
    T.degreeOp (T.pseudo F) = (((n + n : ℕ) : ℂ) - r) • T.pseudo F := by
  have h := congrArg (fun L : Module.End ℂ M => L F) T.pseudo_mul_degreeOp
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, natCast_apply_eq_smul, hF,
    map_smul] at h
  rw [sub_smul, Nat.cast_smul_eq_nsmul]
  rw [h]; abel

/-- **`∗² = (−1)^{r(2n−r)}`, `∗⁻¹ = (−1)^{r(2n−r)} ∗` on `r`-forms**. -/
theorem hodge_hodge_apply_of_degree {r : ℕ} (hr : r ≤ n + n) {F : M}
    (hF : T.degreeOp F = (r : ℂ) • F) :
    T.hodge (T.hodge F) = ((-1 : ℂ) ^ (r * (n + n - r))) • F ∧
      (T.mainInv * T.hodge) F = ((-1 : ℂ) ^ (r * (n + n - r))) • T.hodge F := by
  have hF' : T.degreeOp F = ((r : ℤ) : ℂ) • F := by exact_mod_cast hF
  have hp : (-1 : ℂ) ^ (r * (n + n - r)) = (-1) ^ r :=
    neg_one_pow_congr (by rcases Nat.even_or_odd r with h | h <;>
      simp [Nat.even_sub hr, Nat.even_mul, h, parity_simps])
  have hd := T.degreeOp_hodge hF
  have hd' : T.degreeOp (T.hodge F) = (((n + n - r : ℕ) : ℤ) : ℂ) • T.hodge F := by
    rw [hd]; push_cast [Nat.cast_sub hr]; ring_nf
  refine ⟨?_, ?_⟩
  · rw [← mul_apply_eq_comp, hodge_mul_hodge, T.mainInv_apply_of_degree hF', hp, zpow_natCast]
  · rw [mul_apply_eq_comp, T.mainInv_apply_of_degree hd', zpow_natCast,
      neg_one_pow_congr (R := ℂ) (m := n + n - r) (n := r * (n + n - r))
        (by rcases Nat.even_or_odd r with h | h <;>
      simp [Nat.even_sub hr, Nat.even_mul, h, parity_simps])]

/-- **`d* ω_r = (−1)ʳ ∗d∗⁻¹ ω_r = (−1)^{r(2n+1−r)} ∗d∗ ω_r`**. -/
theorem dStar_apply_of_degree {r : ℕ} (hr : r ≤ n + n) {F : M} (hF : T.degreeOp F = (r : ℂ) • F) :
    T.dStar F = ((-1 : ℂ) ^ r) • T.hodge (T.d ((T.mainInv * T.hodge) F)) ∧
      T.dStar F = ((-1 : ℂ) ^ (r * (n + n + 1 - r))) • T.hodge (T.d (T.hodge F)) := by
  have hc : T.dStar F = T.hodge (T.d (T.hodge F)) := by
    rw [← hodge_conj_d]; rfl
  have h2 := (T.hodge_hodge_apply_of_degree hr hF).2
  have hp : (-1 : ℂ) ^ (r * (n + n - r)) = (-1) ^ r :=
    neg_one_pow_congr (by rcases Nat.even_or_odd r with h | h <;>
      simp [Nat.even_sub hr, Nat.even_mul, h, parity_simps])
  have hq : (-1 : ℂ) ^ (r * (n + n + 1 - r)) = 1 := by
    rw [neg_one_pow_congr (R := ℂ) (n := 0) (by
      rcases Nat.even_or_odd r with h | h <;>
        simp [Nat.even_sub (show r ≤ n + n + 1 by omega), h, parity_simps])]
    simp
  refine ⟨?_, ?_⟩
  · rw [h2, hp, map_smul, map_smul, smul_smul, ← pow_add, (Even.add_self r).neg_one_pow,
      one_smul, hc]
  · rw [hq, one_smul, hc]

/-- **`∗1 = e_M`**, `∗` on vectors is `−e_M`, and **`∗e_M = 1`**. -/
theorem hodge_vacuum {ψ : M} (hψ : T.degreeOp ψ = 0) :
    T.hodge ψ = T.pseudo ψ ∧ T.hodge (T.pseudo ψ) = ψ := by
  have h0 : T.degreeOp ψ = ((0 : ℕ) : ℂ) • ψ := by rw [hψ]; simp
  refine ⟨by rw [T.hodge_apply_of_degree h0]; simp, ?_⟩
  have hd : T.degreeOp (T.pseudo ψ) = ((n + n : ℕ) : ℂ) • T.pseudo ψ := by
    rw [T.degreeOp_pseudo h0]; simp
  rw [T.hodge_apply_of_degree hd, ← mul_apply_eq_comp T.pseudo, pseudo_mul_self, neg_one_pow_half]
  simp only [LinearMap.smul_apply, one_apply_eq_self, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

theorem hodge_apply_of_degree_one {F : M} (hF : T.degreeOp F = (1 : ℂ) • F) :
    T.hodge F = -T.pseudo F := by
  rw [T.hodge_apply_of_degree (r := 1) (by exact_mod_cast hF)]; simp

/-- **`∗ : 𝓔^{p,q} → 𝓔^{n−q,n−p}`**. -/
theorem IsBidegree.hodge {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree (n - q) (n - p) (T.hodge F) := by
  have hP := congrArg (fun L : Module.End ℂ M => L F) T.hodge_mul_numQ
  have hQ := congrArg (fun L : Module.End ℂ M => L F) T.hodge_mul_numP
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, natCast_apply_eq_smul, hF.1, hF.2,
    map_smul] at hP hQ
  refine ⟨?_, ?_⟩
  · push_cast
    rw [sub_smul, Nat.cast_smul_eq_nsmul ℂ, hP]; abel
  · push_cast
    rw [sub_smul, Nat.cast_smul_eq_nsmul ℂ, hQ]; abel

/-- **`∗² = (−1)^{(p+q)²}` and `∗⁻¹ = (−1)^{(p+q)²} ∗` on `𝓔^{p,q}`**. -/
theorem hodge_hodge_apply_of_bidegree {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.hodge (T.hodge F) = ((-1 : ℂ) ^ ((p + q) ^ 2)) • F ∧
      (T.mainInv * T.hodge) F = ((-1 : ℂ) ^ ((p + q) ^ 2)) • T.hodge F := by
  have hd : ∀ {a b : ℤ} {G : M}, T.IsBidegree a b G → T.degreeOp G = ((a + b : ℤ) : ℂ) • G :=
    fun hG => by rw [← numP_add_numQ, LinearMap.add_apply, hG.1, hG.2]; push_cast; rw [add_smul]
  have e1 : (-1 : ℂ) ^ ((p + q) ^ 2) = (-1) ^ (p + q) :=
    neg_one_zpow_eq_of_even_sub (by
      rw [show (p + q) ^ 2 - (p + q) = (p + q) * (p + q - 1) by ring]
      exact Int.even_mul_pred_self _)
  refine ⟨?_, ?_⟩
  · rw [← mul_apply_eq_comp, hodge_mul_hodge, T.mainInv_apply_of_degree (hd hF), e1]
  · rw [mul_apply_eq_comp, T.mainInv_apply_of_degree (hd hF.hodge), e1]
    rw [neg_one_zpow_eq_of_even_sub (a := (n : ℤ) - q + (n - p)) (b := p + q)
      ⟨n - p - q, by ring⟩]

section Vacuum

variable {ψ : M} (hC : ∀ i, T.C i ψ = 0) (hD : ∀ i, T.D i ψ = 0) (hψ : ψ ≠ 0)
include hC hψ

private theorem W_apply_vacuum_ne_zero (i : Fin (n + n)) : T.W i ψ ≠ 0 := by
  intro h
  have := congrArg (fun L : Module.End ℂ M => L ψ) (T.C_W i i)
  simp only [↓reduceIte, LinearMap.add_apply, mul_apply_eq_comp, h, hC, map_zero, add_zero,
    one_apply_eq_self] at this
  exact hψ this.symm

omit hψ in
private theorem contractVec_apply_vacuum (u : Fin (n + n) → ℂ) : T.contractVec u ψ = 0 := by
  simp [contractVec, hC]

private theorem dzW_apply_vacuum_ne_zero (j : Fin n) : T.dzW j ψ ≠ 0 := by
  intro h
  have := congrArg (fun L : Module.End ℂ M => L ψ) (T.czC_dzW j j)
  simp only [↓reduceIte, LinearMap.add_apply, mul_apply_eq_comp, h, map_zero, czC,
    T.contractVec_apply_vacuum hC, zero_add, one_apply_eq_self] at this
  exact hψ this.symm

private theorem dzcW_apply_vacuum_ne_zero (j : Fin n) : T.dzcW j ψ ≠ 0 := by
  intro h
  have := congrArg (fun L : Module.End ℂ M => L ψ) (T.czcC_dzcW j j)
  simp only [↓reduceIte, LinearMap.add_apply, mul_apply_eq_comp, h, map_zero, czcC,
    T.contractVec_apply_vacuum hC, zero_add, one_apply_eq_self] at this
  exact hψ this.symm

include hD

omit hC hψ in
private theorem D_X_apply_vacuum (k i : Fin (n + n)) :
    T.D k (T.X i ψ) = if k = i then ψ else 0 := by
  have := congrArg (fun L : Module.End ℂ M => L ψ) (T.D_X k i)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hD, map_zero, zero_add] at this
  rw [this]; split_ifs <;> simp

/-- **`d ≠ 0`**: `d(xᵢ ψ) = dxⁱ ψ`. -/
theorem d_ne_zero (i : Fin (n + n)) : T.d ≠ 0 := by
  intro h
  have : T.d (T.X i ψ) = T.W i ψ := by
    simp only [d, LinearMap.sum_apply, mul_apply_eq_comp, T.D_X_apply_vacuum hD,
      apply_ite, map_zero]
    simp
  exact T.W_apply_vacuum_ne_zero hC hψ i (by rw [← this, h]; rfl)

/-- **`d| ≠ 0`**: `d|(yⱼ ψ) = dxⱼ ψ`. -/
theorem dTw_ne_zero (j : Fin n) : T.dTw ≠ 0 := by
  intro h
  have : T.dTw (T.X (Fin.natAdd n j) ψ) = T.W (Fin.castAdd n j) ψ := by
    simp only [dTw, LinearMap.sum_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      T.D_X_apply_vacuum hD, apply_ite, map_zero, Fin.natAdd_inj,
      CliffordGens.castAdd_ne_natAdd, ite_false, sub_zero]
    simp
  exact T.W_apply_vacuum_ne_zero hC hψ _ (by rw [← this, h]; rfl)

omit hC hψ in
private theorem Dz_apply_zCoord_vacuum (k j : Fin n) :
    T.Dz k (T.cliffordSystem.zCoord j ψ) = if k = j then ψ else 0 := by
  have := congrArg (fun L : Module.End ℂ M => L ψ) (T.cliffordSystem.dz_mul_zCoord k j)
  have hz : T.Dz k ψ = 0 := by simp [Dz, derivVec, hD]
  simp only [LinearMap.add_apply, mul_apply_eq_comp, cliffordSystem_dz, hz, map_zero,
    zero_add] at this
  rw [this]; split_ifs <;> simp

omit hC hψ in
private theorem Dzc_apply_zcCoord_vacuum (k j : Fin n) :
    T.Dzc k (T.cliffordSystem.zcCoord j ψ) = if k = j then ψ else 0 := by
  have := congrArg (fun L : Module.End ℂ M => L ψ) (T.cliffordSystem.dzc_mul_zcCoord k j)
  have hz : T.Dzc k ψ = 0 := by simp [Dzc, derivVec, hD]
  simp only [LinearMap.add_apply, mul_apply_eq_comp, cliffordSystem_dzc, hz, map_zero,
    zero_add] at this
  rw [this]; split_ifs <;> simp

/-- **`∂ ≠ 0`**: `∂(zⱼ ψ) = dzⱼ ψ`. -/
theorem del_ne_zero (j : Fin n) : T.del ≠ 0 := by
  intro h
  have : T.del (T.cliffordSystem.zCoord j ψ) = T.dzW j ψ := by
    simp only [del, LinearMap.sum_apply, mul_apply_eq_comp, T.Dz_apply_zCoord_vacuum hD,
      apply_ite, map_zero]
    simp
  exact T.dzW_apply_vacuum_ne_zero hC hψ j (by rw [← this, h]; rfl)

/-- **`∂̄ ≠ 0`**: `∂̄(z̄ⱼ ψ) = dz̄ⱼ ψ`. -/
theorem delBar_ne_zero (j : Fin n) : T.delBar ≠ 0 := by
  intro h
  have : T.delBar (T.cliffordSystem.zcCoord j ψ) = T.dzcW j ψ := by
    simp only [delBar, LinearMap.sum_apply, mul_apply_eq_comp,
      T.Dzc_apply_zcCoord_vacuum hD, apply_ite, map_zero]
    simp
  exact T.dzcW_apply_vacuum_ne_zero hC hψ j (by rw [← this, h]; rfl)

theorem hWedge_ne_zero (j : Fin n) : T.hWedge ≠ 0 := by
  rw [hWedge_eq_del]
  exact smul_ne_zero (by norm_num) (T.del_ne_zero hC hD hψ j)

theorem hWedgeDagger_ne_zero (j : Fin n) : T.hWedgeDagger ≠ 0 := by
  rw [hWedgeDagger_eq_delBar]
  exact smul_ne_zero (by norm_num) (T.delBar_ne_zero hC hD hψ j)

end Vacuum

end Module

end FormCalculus

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianPolynomial
public import ClassicalAnalysis.Algebra.WittIdempotent

/-!
# The fundamental form, the derivation `𝒥` and the squeeze operators

[BDeSES08c], [BDeSS11, §5]. For anticommuting square roots `eₐ` of `−1` (`CliffordGens`) with the
Witt elements `𝔣ⱼ`, `𝔣ⱼ†`:

* the spin-Euler elements `β = ∑ 𝔣ⱼ†𝔣ⱼ` (`spinElt`) and `βᶜ = ∑ 𝔣ⱼ𝔣ⱼ† = n − β` (`spinEltC`), the
  fundamental bivector `Ω = ∑ eⱼ e_{n+j}` (`fundForm`): `β = n/2 + (i/2)Ω`, `βᶜ = n/2 − (i/2)Ω`,
  `ω = Ω/(2i) = n/2 − β = βᶜ − n/2 = ∑ 𝔣ⱼ ∧ 𝔣ⱼ†`, and `[𝔣ₖ, β] = 𝔣ₖ`, `[𝔣ₖ†, β] = −𝔣ₖ†`;
* the derivation `𝒥[λ] = [λ, β] = [ω, λ] = [βᶜ, λ]` (`derivJ`), `𝒥[𝔣ⱼ] = 𝔣ⱼ`, `𝒥[𝔣ⱼ†] = −𝔣ⱼ†`, so
  a product of `p` of the `𝔣†`'s and `q` of the `𝔣`'s has eigenvalue `q − p` (`derivJ_prod`);
* the squeeze operators `ℒ[λ] = ∑ 𝔣ⱼ λ 𝔣ⱼ†`, `ℒᶜ[λ] = ∑ 𝔣ⱼ† λ 𝔣ⱼ` and `𝒦 = [ℒ, ℒᶜ]`:
  `𝒦[λ] = nλ − {β, λ} = {βᶜ, λ} − nλ = βᶜλ − λβ` (`squeezeK_eq`), `[𝒦, ℒ] = 2ℒ`,
  `[𝒦, ℒᶜ] = −2ℒᶜ` (`sl(2, ℂ)`);
* `𝔣ⱼ†` lowers and `𝔣ⱼ` raises both eigenvalues of `𝒥`, `𝒦` by one, so on `ℂ_{2n}`-valued
  polynomials `∂_z : ℂ_{2n}^{(j,k)} → ℂ_{2n}^{(j−1,k−1)}` and `∂_z† : ℂ_{2n}^{(j,k)} → ℂ_{2n}^{(j+1,k+1)}`
  (`derivJ_hDirac`, …); for `λβ = sλ`, `βᶜλ = tλ`: `𝒥[λ] = (s + t − n)λ`, `𝒦[λ] = (t − s)λ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace CliffordGens

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : CliffordGens R (n + n))

/-- **`βᶜ = ∑ 𝔣ⱼ𝔣ⱼ†`**. -/
def spinEltC : R := ∑ j, S.witt j * S.wittDagger j

/-- **The fundamental bivector `Ω = ∑ eⱼ e_{n+j} = ∑ eⱼ ∧ e_{n+j}`**. -/
def fundForm : R := ∑ j, S.G (Fin.castAdd n j) * S.G (Fin.natAdd n j)

theorem spinEltC_eq : S.spinEltC = (n : R) - S.spinElt := by
  have h : ∀ j, S.witt j * S.wittDagger j + S.wittDagger j * S.witt j = 1 := fun j => by
    simpa using S.witt_mul_wittDagger_add j j
  rw [spinEltC, spinElt, eq_sub_iff_add_eq, ← sum_add_distrib]
  simp [h]

private theorem wittDagger_mul_witt_self (j : Fin n) :
    S.wittDagger j * S.witt j =
      (1 / 2 : ℂ) • (1 : R) + (Complex.I / 2) • (S.G (Fin.castAdd n j) * S.G (Fin.natAdd n j)) := by
  rw [S.witt_eq, S.wittDagger_eq]
  simp only [neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, smul_sub, smul_add,
    smul_smul, S.G_sq, S.G_anticomm (Fin.natAdd n j) (Fin.castAdd n j) (natAdd_ne_castAdd j j)]
  herm_scalars

/-- **`β = n/2 + (i/2)Ω`**. -/
theorem spinElt_eq_fundForm : S.spinElt = (n / 2 : ℂ) • (1 : R) + (Complex.I / 2) • S.fundForm := by
  rw [spinElt, fundForm, smul_sum]
  simp_rw [S.wittDagger_mul_witt_self]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  congr 2
  ring

/-- **`βᶜ = n/2 − (i/2)Ω`**. -/
theorem spinEltC_eq_fundForm :
    S.spinEltC = (n / 2 : ℂ) • (1 : R) - (Complex.I / 2) • S.fundForm := by
  rw [spinEltC_eq, spinElt_eq_fundForm, show (n : R) = (n : ℂ) • (1 : R) by
    rw [Nat.cast_smul_eq_nsmul, nsmul_one]]
  module

/-- **`ω = Ω/(2i) = n/2 − β = βᶜ − n/2`**. -/
theorem fundForm_div (n' : ℂ) (hn : n' = n) :
    (1 / (2 * Complex.I)) • S.fundForm = (n' / 2) • (1 : R) - S.spinElt ∧
      (1 / (2 * Complex.I)) • S.fundForm = S.spinEltC - (n' / 2) • (1 : R) := by
  subst hn
  have hI : (1 / (2 * Complex.I)) = -(Complex.I / 2) := by
    field_simp; rw [Complex.I_sq]; ring
  refine ⟨?_, ?_⟩
  · rw [spinElt_eq_fundForm, hI]; module
  · rw [spinEltC_eq_fundForm, hI]; module

/-- **`ω = ∑ 𝔣ⱼ ∧ 𝔣ⱼ†`**. -/
theorem fundForm_div_eq_wedge :
    (1 / (2 * Complex.I)) • S.fundForm = ∑ j, wedgeProd (S.witt j) (S.wittDagger j) := by
  have hI : (1 / (2 * Complex.I)) = -(Complex.I / 2) := by
    field_simp; rw [Complex.I_sq]; ring
  rw [hI, fundForm, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [wedgeProd, S.witt_eq, S.wittDagger_eq]
  simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_sub, sub_mul,
    smul_sub, smul_add, smul_smul, smul_neg, S.G_sq,
    S.G_anticomm (Fin.natAdd n j) (Fin.castAdd n j) (natAdd_ne_castAdd j j)]
  herm_scalars

/-- `β 𝔣ⱼ = 𝔣ⱼ β − 𝔣ⱼ`. -/
private theorem spinElt_mul_witt (j : Fin n) : S.spinElt * S.witt j = S.witt j * S.spinElt - S.witt j := by
  have h : ∀ k, S.wittDagger k * S.witt k * S.witt j =
      S.witt j * (S.wittDagger k * S.witt k) - if k = j then S.witt k else 0 := by
    intro k
    rw [mul_assoc, S.witt_mul_witt k j, mul_neg, ← mul_assoc,
      show S.wittDagger k * S.witt j = (if j = k then 1 else 0) - S.witt j * S.wittDagger k by
        rw [← S.witt_mul_wittDagger_add j k]; abel, sub_mul, mul_assoc]
    split_ifs with h1 h2 h2
    · subst h1; simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [spinElt, sum_mul, mul_sum, h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

/-- **`[𝔣ₖ, β] = 𝔣ₖ`, `[𝔣ₖ†, β] = −𝔣ₖ†`**. -/
theorem witt_comm_spinElt (k : Fin n) :
    S.witt k * S.spinElt - S.spinElt * S.witt k = S.witt k ∧
      S.wittDagger k * S.spinElt - S.spinElt * S.wittDagger k = -S.wittDagger k := by
  rw [S.spinElt_mul_witt, S.spinElt_mul_wittDagger]
  exact ⟨by abel, by abel⟩

/-- **`[𝔣ₖ†, βᶜ] = 𝔣ₖ†`, `[𝔣ₖ, βᶜ] = −𝔣ₖ`**. -/
theorem witt_comm_spinEltC (k : Fin n) :
    S.wittDagger k * S.spinEltC - S.spinEltC * S.wittDagger k = S.wittDagger k ∧
      S.witt k * S.spinEltC - S.spinEltC * S.witt k = -S.witt k := by
  rw [spinEltC_eq, mul_sub, sub_mul, mul_sub, sub_mul, S.spinElt_mul_witt, S.spinElt_mul_wittDagger,
    ← Nat.cast_comm, ← Nat.cast_comm (n := n) (S.witt k)]
  exact ⟨by abel, by abel⟩

/-! ## The derivation `𝒥` -/

/-- **`𝒥[λ] = [λ, β]`**, the derivation induced by `J` (`𝒥[𝔣ⱼ] = 𝔣ⱼ`, `𝒥[𝔣ⱼ†] = −𝔣ⱼ†`). -/
def derivJ : R →ₗ[ℂ] R := LinearMap.mulRight ℂ S.spinElt - LinearMap.mulLeft ℂ S.spinElt

theorem derivJ_apply (x : R) : S.derivJ x = x * S.spinElt - S.spinElt * x := rfl

theorem derivJ_mul (x y : R) : S.derivJ (x * y) = S.derivJ x * y + x * S.derivJ y := by
  simp only [derivJ_apply]; noncomm_ring

theorem derivJ_witt (j : Fin n) : S.derivJ (S.witt j) = S.witt j := (S.witt_comm_spinElt j).1

theorem derivJ_wittDagger (j : Fin n) : S.derivJ (S.wittDagger j) = -S.wittDagger j :=
  (S.witt_comm_spinElt j).2

/-- **`𝒥[λ] = [ω, λ] = [βᶜ, λ] = [λ, β]`**, `ω = n/2 − β`. -/
theorem derivJ_eq (x : R) :
    S.derivJ x = ((n / 2 : ℂ) • (1 : R) - S.spinElt) * x - x * ((n / 2 : ℂ) • (1 : R) - S.spinElt) ∧
      S.derivJ x = S.spinEltC * x - x * S.spinEltC := by
  rw [derivJ_apply, spinEltC_eq]
  refine ⟨?_, ?_⟩
  · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
  · rw [sub_mul, mul_sub, ← Nat.cast_comm]; abel

/-- The Witt element of a sign: `𝔣ⱼ†` for `true`, `𝔣ⱼ` for `false`. -/
def wittOf (b : Bool) (j : Fin n) : R := if b then S.wittDagger j else S.witt j

/-- **`𝒥[𝔣†_{a₁} ⋯ 𝔣_{bq}] = (q − p) 𝔣†_{a₁} ⋯ 𝔣_{bq}`**: a product of `p` of the `𝔣†`'s and `q` of
the `𝔣`'s, in any order. -/
theorem derivJ_prod (l : List (Bool × Fin n)) :
    S.derivJ (l.map fun x => S.wittOf x.1 x.2).prod =
      (((l.countP fun x => !x.1 : ℕ) : ℂ) - ((l.countP fun x => x.1 : ℕ) : ℂ)) •
        (l.map fun x => S.wittOf x.1 x.2).prod := by
  induction l with
  | nil => simp [derivJ_apply]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, S.derivJ_mul, ih, List.countP_cons]
    obtain ⟨b, j⟩ := a
    cases b <;> simp [wittOf, derivJ_witt, derivJ_wittDagger] <;> module

/-! ## The squeeze operators -/

/-- **`ℒ[λ] = ∑ 𝔣ⱼ λ 𝔣ⱼ†`**. -/
def squeezeL : R →ₗ[ℂ] R := ∑ j, LinearMap.mulLeft ℂ (S.witt j) ∘ₗ LinearMap.mulRight ℂ (S.wittDagger j)

/-- **`ℒᶜ[λ] = ∑ 𝔣ⱼ† λ 𝔣ⱼ`**. -/
def squeezeLC : R →ₗ[ℂ] R :=
  ∑ j, LinearMap.mulLeft ℂ (S.wittDagger j) ∘ₗ LinearMap.mulRight ℂ (S.witt j)

/-- **`𝒦 = [ℒ, ℒᶜ]`**. -/
def squeezeK : R →ₗ[ℂ] R := S.squeezeL ∘ₗ S.squeezeLC - S.squeezeLC ∘ₗ S.squeezeL

private theorem squeezeL_apply (x : R) : S.squeezeL x = ∑ j, S.witt j * x * S.wittDagger j := by
  simp [squeezeL, LinearMap.sum_apply, mul_assoc]

private theorem squeezeLC_apply (x : R) : S.squeezeLC x = ∑ j, S.wittDagger j * x * S.witt j := by
  simp [squeezeLC, LinearMap.sum_apply, mul_assoc]

/-- `ℒᶜℒ[λ] = nλ − βᶜλ − λβᶜ + ℒℒᶜ[λ]`. -/
theorem squeezeLC_squeezeL (x : R) :
    S.squeezeLC (S.squeezeL x) =
      (n : R) * x - S.spinEltC * x - x * S.spinEltC + S.squeezeL (S.squeezeLC x) := by
  simp only [squeezeL_apply, squeezeLC_apply, mul_sum, sum_mul, spinEltC]
  have h : ∀ j k, S.wittDagger k * (S.witt j * x * S.wittDagger j) * S.witt k =
      (if j = k then x else 0) - (if j = k then S.witt j * S.wittDagger j * x else 0) -
        (if j = k then x * (S.witt j * S.wittDagger j) else 0) +
        S.witt j * (S.wittDagger k * x * S.witt k) * S.wittDagger j := by
    intro j k
    have e1 := S.wittDagger_mul_witt j k
    have e2 := S.wittDagger_mul_witt k j
    rw [show S.wittDagger k * (S.witt j * x * S.wittDagger j) * S.witt k =
      (S.wittDagger k * S.witt j) * x * (S.wittDagger j * S.witt k) by noncomm_ring, e1, e2]
    by_cases h : j = k
    · subst h; simp only [↓reduceIte]; noncomm_ring
    · simp only [h, Ne.symm h, ↓reduceIte]; noncomm_ring
  simp_rw [h]
  rw [sum_comm]
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **`𝒦[λ] = {βᶜ, λ} − nλ`**. -/
private theorem squeezeK_apply (x : R) :
    S.squeezeK x = S.spinEltC * x + x * S.spinEltC - (n : R) * x := by
  rw [squeezeK, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    squeezeLC_squeezeL]
  abel

/-- **`𝒦[λ] = nλ − {β, λ} = {βᶜ, λ} − nλ = βᶜλ − λβ`**, and `= {ω̃, λ}` with `ω̃ = n/2 − β`. -/
theorem squeezeK_eq (x : R) :
    S.squeezeK x = (n : R) * x - (S.spinElt * x + x * S.spinElt) ∧
      S.squeezeK x = S.spinEltC * x + x * S.spinEltC - (n : R) * x ∧
      S.squeezeK x = S.spinEltC * x - x * S.spinElt ∧
      S.squeezeK x = ((n / 2 : ℂ) • (1 : R) - S.spinElt) * x +
        x * ((n / 2 : ℂ) • (1 : R) - S.spinElt) := by
  have hn : (n : R) = (n : ℂ) • (1 : R) := by rw [Nat.cast_smul_eq_nsmul, nsmul_one]
  rw [squeezeK_apply, spinEltC_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hn]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  · rfl
  · rw [hn]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  · rw [hn]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module

private theorem spinEltC_mul_witt (j : Fin n) : S.spinEltC * S.witt j = S.witt j * S.spinEltC + S.witt j := by
  have := (S.witt_comm_spinEltC j).2
  rw [← sub_eq_zero] at this ⊢
  rw [← neg_eq_zero, ← this]; abel

private theorem wittDagger_mul_spinEltC (j : Fin n) :
    S.wittDagger j * S.spinEltC = S.spinEltC * S.wittDagger j + S.wittDagger j := by
  have := (S.witt_comm_spinEltC j).1
  rw [← sub_eq_zero] at this ⊢
  rw [← this]; abel

private theorem witt_mul_spinEltC (j : Fin n) : S.witt j * S.spinEltC = S.spinEltC * S.witt j - S.witt j := by
  rw [spinEltC_mul_witt]; abel

private theorem spinEltC_mul_wittDagger (j : Fin n) :
    S.spinEltC * S.wittDagger j = S.wittDagger j * S.spinEltC - S.wittDagger j := by
  rw [wittDagger_mul_spinEltC]; abel

/-- **`[𝒦, ℒ] = 2ℒ`**. -/
theorem squeezeK_squeezeL (x : R) :
    S.squeezeK (S.squeezeL x) - S.squeezeL (S.squeezeK x) = (2 : ℂ) • S.squeezeL x := by
  rw [squeezeK_apply, squeezeK_apply, map_sub, map_add, squeezeL_apply, squeezeL_apply,
    squeezeL_apply, squeezeL_apply]
  simp only [mul_sum, sum_mul, smul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h1 := S.spinEltC_mul_witt j
  have h2 := S.wittDagger_mul_spinEltC j
  rw [show S.spinEltC * (S.witt j * x * S.wittDagger j) = (S.spinEltC * S.witt j) * x *
      S.wittDagger j by noncomm_ring, h1,
    show S.witt j * x * S.wittDagger j * S.spinEltC = S.witt j * x * (S.wittDagger j * S.spinEltC)
      by noncomm_ring, h2]
  rw [DiracWeylSystem.natCast_eq_smul_one R (m := n)]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_assoc, two_smul]
  module

/-- **`[𝒦, ℒᶜ] = −2ℒᶜ`**. -/
theorem squeezeK_squeezeLC (x : R) :
    S.squeezeK (S.squeezeLC x) - S.squeezeLC (S.squeezeK x) = (-2 : ℂ) • S.squeezeLC x := by
  rw [squeezeK_apply, squeezeK_apply, map_sub, map_add, squeezeLC_apply, squeezeLC_apply,
    squeezeLC_apply, squeezeLC_apply]
  simp only [mul_sum, sum_mul, smul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h1 := S.spinEltC_mul_wittDagger j
  have h2 := S.witt_mul_spinEltC j
  rw [show S.spinEltC * (S.wittDagger j * x * S.witt j) = (S.spinEltC * S.wittDagger j) * x *
      S.witt j by noncomm_ring, h1,
    show S.wittDagger j * x * S.witt j * S.spinEltC = S.wittDagger j * x * (S.witt j * S.spinEltC)
      by noncomm_ring, h2]
  rw [DiracWeylSystem.natCast_eq_smul_one R (m := n)]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_assoc, two_smul, neg_smul]
  module

/-! ## The shifts by the Witt elements -/

/-- `𝒥[𝔣ⱼ†λ] = 𝔣ⱼ†(𝒥[λ] − λ)`. -/
private theorem derivJ_wittDagger_mul (j : Fin n) (x : R) :
    S.derivJ (S.wittDagger j * x) = S.wittDagger j * (S.derivJ x - x) := by
  rw [derivJ_mul, derivJ_wittDagger, mul_sub, neg_mul]; abel

/-- `𝒥[𝔣ⱼλ] = 𝔣ⱼ(𝒥[λ] + λ)`. -/
private theorem derivJ_witt_mul (j : Fin n) (x : R) :
    S.derivJ (S.witt j * x) = S.witt j * (S.derivJ x + x) := by
  rw [derivJ_mul, derivJ_witt, mul_add]; abel

/-- `𝒦[𝔣ⱼ†λ] = 𝔣ⱼ†(𝒦[λ] − λ)`. -/
private theorem squeezeK_wittDagger_mul (j : Fin n) (x : R) :
    S.squeezeK (S.wittDagger j * x) = S.wittDagger j * (S.squeezeK x - x) := by
  rw [squeezeK_apply, squeezeK_apply, ← mul_assoc, S.spinEltC_mul_wittDagger]
  rw [DiracWeylSystem.natCast_eq_smul_one R (m := n)]
  simp only [mul_add, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_assoc]
  module

/-- `𝒦[𝔣ⱼλ] = 𝔣ⱼ(𝒦[λ] + λ)`. -/
private theorem squeezeK_witt_mul (j : Fin n) (x : R) :
    S.squeezeK (S.witt j * x) = S.witt j * (S.squeezeK x + x) := by
  rw [squeezeK_apply, squeezeK_apply, ← mul_assoc, S.spinEltC_mul_witt]
  rw [DiracWeylSystem.natCast_eq_smul_one R (m := n)]
  simp only [mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_assoc]
  module

/-- **The eigenvalues of `𝒥`, `𝒦` from those of `β` on the right and `βᶜ` on the left**: for
`λβ = sλ` and `βᶜλ = tλ`, `𝒥[λ] = (s + t − n)λ` and `𝒦[λ] = (t − s)λ`. -/
private theorem derivJ_squeezeK_of_eigen {x : R} {s t : ℂ} (hs : x * S.spinElt = s • x)
    (ht : S.spinEltC * x = t • x) :
    S.derivJ x = (s + t - n) • x ∧ S.squeezeK x = (t - s) • x := by
  have hβ : S.spinElt * x = ((n : ℂ) - t) • x := by
    have h := ht
    rw [spinEltC_eq, sub_mul, show (n : R) * x = (n : ℂ) • x by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]] at h
    rw [sub_smul, ← h]; abel
  refine ⟨?_, ?_⟩
  · rw [derivJ_apply, hs, hβ]; module
  · rw [(S.squeezeK_eq x).2.2.1, ht, hs]; module

/-- `I β = 0` and `βᶜ I = n I`. -/
theorem hermIdem_spinElt :
    S.hermIdem * S.spinElt = (0 : ℂ) • S.hermIdem ∧ S.spinEltC * S.hermIdem = (n : ℂ) • S.hermIdem := by
  refine ⟨?_, ?_⟩
  · simp [spinElt, mul_sum, ← mul_assoc, S.hermIdem_mul_wittDagger]
  · rw [spinEltC_eq, sub_mul, S.spinElt_mul_hermIdem, sub_zero, Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul]

theorem eq_of_smul_eq_smul {x : R} (hx : x ≠ 0) {a b : ℂ} (h : a • x = b • x) : a = b := by
  rw [← sub_eq_zero, ← sub_smul] at h
  exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hx)

/-- **The diagonal and anti-diagonal schemes**: on a joint eigenvector `λ ≠ 0` of `𝒥`, `𝒦`
(eigenvalues `j`, `k`), of `β` from the right (`s`) and of `βᶜ` from the left (`t`),
`j − k = 2s − n` and `j + k = 2t − n`. -/
theorem diagonal_of_eigen {x : R} (hx : x ≠ 0) {s t j k : ℂ} (hs : x * S.spinElt = s • x)
    (ht : S.spinEltC * x = t • x) (hj : S.derivJ x = j • x) (hk : S.squeezeK x = k • x) :
    j - k = 2 * s - n ∧ j + k = 2 * t - n := by
  obtain ⟨h1, h2⟩ := S.derivJ_squeezeK_of_eigen hs ht
  have e1 := eq_of_smul_eq_smul hx (hj.symm.trans h1)
  have e2 := eq_of_smul_eq_smul hx (hk.symm.trans h2)
  exact ⟨by linear_combination e1 - e2, by linear_combination e1 + e2⟩

/-- **The printed diagonal and anti-diagonal schemes**: `j − k = 2t − n` (or `j + k = 2s − n`) on
every joint eigenvector `λ ≠ 0` of `𝒥` (`j`), `𝒦` (`k`), of `β` from the right (`s`) and of `βᶜ`
from the left (`t`). -/
def DiagonalPrinted : Prop :=
  (∀ (x : R) (s t j k : ℂ), x ≠ 0 → x * S.spinElt = s • x → S.spinEltC * x = t • x →
      S.derivJ x = j • x → S.squeezeK x = k • x → j - k = 2 * t - n) ∨
    (∀ (x : R) (s t j k : ℂ), x ≠ 0 → x * S.spinElt = s • x → S.spinEltC * x = t • x →
      S.derivJ x = j • x → S.squeezeK x = k • x → j + k = 2 * s - n)

/-- **The printed diagonal scheme forces `n = 0`**: it fails at `λ = I` (`s = 0`, `t = n`, `j = 0`,
`k = n`) when `I ≠ 0`. -/
theorem diagonal_printed (hI : S.hermIdem ≠ 0) (h : S.DiagonalPrinted) : n = 0 := by
  obtain ⟨hs, ht⟩ := S.hermIdem_spinElt
  obtain ⟨hj, hk⟩ := S.derivJ_squeezeK_of_eigen hs ht
  have : (n : ℂ) = 0 := by
    rcases h with h | h
    · have := h _ _ _ _ _ hI hs ht hj hk; linear_combination -this / 2
    · have := h _ _ _ _ _ hI hs ht hj hk; linear_combination this / 2
  exact_mod_cast this

end CliffordGens

/-! ## On `ℂ_{2n}`-valued polynomials: the shifts of `∂_z`, `∂_z†` -/

section Polynomial

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- An operator on the values. -/
def valueOp (f : A →ₗ[ℂ] A) : Module.End ℂ (HPoly A n) := f.lTensor (HZPoly n)

private theorem valueOp_mul_coefOp {f g : A →ₗ[ℂ] A} {a : A} (h : ∀ x, f (a * x) = a * g x) :
    valueOp (n := n) f * coefOp a = coefOp a * valueOp g :=
  TensorProduct.ext' fun p x => by simp [valueOp, coefOp, mul_apply_eq_comp, h]

private theorem valueOp_commute_hzPolyOp (f : A →ₗ[ℂ] A) (T : Module.End ℂ (HZPoly n)) :
    valueOp f * hzPolyOp A T = hzPolyOp A T * valueOp f := by
  rw [valueOp, hzPolyOp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

private theorem valueOp_sub_id (f : A →ₗ[ℂ] A) (c : ℂ) :
    valueOp (n := n) (f + c • LinearMap.id) = valueOp f + c • 1 := by
  simp [valueOp, LinearMap.lTensor_add, LinearMap.lTensor_smul]
  rfl

variable (𝔊 : CliffordGens A (n + n))

private theorem valueOp_commute_D (f : A →ₗ[ℂ] A) (i : Fin (n + n)) :
    valueOp f * (hPolyDW 𝔊).D i = (hPolyDW 𝔊).D i * valueOp f :=
  valueOp_commute_hzPolyOp f _

/-- `𝒱 ∂_z = ∂_z (𝒱 + c)` when `𝒱[𝔣ⱼ†λ] = 𝔣ⱼ†(𝒱 + c)[λ]`. -/
private theorem valueOp_mul_hDirac {f : A →ₗ[ℂ] A} {c : ℂ}
    (h : ∀ j x, f (𝔊.wittDagger j * x) = 𝔊.wittDagger j * (f x + c • x)) :
    valueOp f * (hPolyDW 𝔊).hDirac = (hPolyDW 𝔊).hDirac * (valueOp f + c • 1) := by
  rw [DiracWeylSystem.hDirac, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [hPolyDW_wittDagger, ← mul_assoc, valueOp_mul_coefOp (g := f + c • LinearMap.id)
    (fun x => by simp [h]), valueOp_sub_id, mul_assoc, mul_assoc]
  congr 1
  have hX : ∀ i, Commute (valueOp f + c • (1 : Module.End ℂ (HPoly A n))) ((hPolyDW 𝔊).D i) :=
    fun i => (show Commute _ _ from valueOp_commute_D 𝔊 f i).add_left ((Commute.one_left _).smul_left c)
  have key : Commute (valueOp f + c • (1 : Module.End ℂ (HPoly A n))) ((hPolyDW 𝔊).dz j) := by
    have e : (hPolyDW 𝔊).dz j = hzPolyOp A ((1 / 2 : ℂ) •
        (hPolyD (Fin.castAdd n j) - Complex.I • hPolyD (Fin.natAdd n j))) := by
      rw [hzPolyOp_smul, hzPolyOp_sub, hzPolyOp_smul]; rfl
    rw [e]
    exact (show Commute _ _ from valueOp_commute_hzPolyOp f _).add_left
      ((Commute.one_left _).smul_left c)
  exact key.eq

private theorem valueOp_mul_hDiracDagger {f : A →ₗ[ℂ] A} {c : ℂ}
    (h : ∀ j x, f (𝔊.witt j * x) = 𝔊.witt j * (f x + c • x)) :
    valueOp f * (hPolyDW 𝔊).hDiracDagger = (hPolyDW 𝔊).hDiracDagger * (valueOp f + c • 1) := by
  rw [DiracWeylSystem.hDiracDagger, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [hPolyDW_witt, ← mul_assoc, valueOp_mul_coefOp (g := f + c • LinearMap.id)
    (fun x => by simp [h]), valueOp_sub_id, mul_assoc, mul_assoc]
  congr 1
  have hX : ∀ i, Commute (valueOp f + c • (1 : Module.End ℂ (HPoly A n))) ((hPolyDW 𝔊).D i) :=
    fun i => (show Commute _ _ from valueOp_commute_D 𝔊 f i).add_left ((Commute.one_left _).smul_left c)
  have key : Commute (valueOp f + c • (1 : Module.End ℂ (HPoly A n))) ((hPolyDW 𝔊).dzc j) := by
    unfold DiracWeylSystem.dzc
    exact ((hX _).add_right ((hX _).smul_right _)).smul_right _
  exact key.eq

private theorem valueOp_apply_shift {f : A →ₗ[ℂ] A} {c a : ℂ} {L : Module.End ℂ (HPoly A n)}
    (h : valueOp f * L = L * (valueOp f + c • 1)) {F : HPoly A n} (hF : valueOp f F = a • F) :
    valueOp f (L F) = (a + c) • L F := by
  have := congrArg (fun T : Module.End ℂ (HPoly A n) => T F) h
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    hF] at this
  rw [this, map_add, map_smul, map_smul, add_smul]

/-- **`∂_z : ℂ_{2n}^{(j,k)} → ℂ_{2n}^{(j−1,k−1)}`, `∂_z† : ℂ_{2n}^{(j,k)} → ℂ_{2n}^{(j+1,k+1)}`** on
`A`-valued polynomials: `𝒥`, `𝒦` acting on the values. -/
theorem hDirac_shift {F : HPoly A n} {j k : ℂ} (hj : valueOp 𝔊.derivJ F = j • F)
    (hk : valueOp 𝔊.squeezeK F = k • F) :
    (valueOp 𝔊.derivJ ((hPolyDW 𝔊).hDirac F) = (j - 1) • (hPolyDW 𝔊).hDirac F ∧
      valueOp 𝔊.squeezeK ((hPolyDW 𝔊).hDirac F) = (k - 1) • (hPolyDW 𝔊).hDirac F) ∧
    (valueOp 𝔊.derivJ ((hPolyDW 𝔊).hDiracDagger F) = (j + 1) • (hPolyDW 𝔊).hDiracDagger F ∧
      valueOp 𝔊.squeezeK ((hPolyDW 𝔊).hDiracDagger F) = (k + 1) • (hPolyDW 𝔊).hDiracDagger F) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact valueOp_apply_shift (valueOp_mul_hDirac 𝔊 fun j x => by
      rw [𝔊.derivJ_wittDagger_mul]; simp only [mul_add, mul_sub, mul_smul_comm]; module) hj
  · rw [sub_eq_add_neg]
    exact valueOp_apply_shift (valueOp_mul_hDirac 𝔊 fun j x => by
      rw [𝔊.squeezeK_wittDagger_mul]; simp only [mul_add, mul_sub, mul_smul_comm]; module) hk
  · exact valueOp_apply_shift (valueOp_mul_hDiracDagger 𝔊 fun j x => by
      rw [𝔊.derivJ_witt_mul]; simp only [mul_add, mul_smul_comm]; module) hj
  · exact valueOp_apply_shift (valueOp_mul_hDiracDagger 𝔊 fun j x => by
      rw [𝔊.squeezeK_witt_mul]; simp only [mul_add, mul_smul_comm]; module) hk

end Polynomial

end ClassicalAnalysis

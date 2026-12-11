/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.CliffordGenerators

/-!
# The Witt basis: wedge products, `h`-vectors, the primitive idempotent

For anticommuting square roots `Gₐ` of `−1` in a complex algebra (`CliffordGens`), `m = n + n`, with
the Witt basis `𝔣ⱼ`, `𝔣ⱼ†` [BDeSS08b, §2]:

* the wedge products of the Witt elements in terms of the `eₐ` (Lemma 2);
* the `h`-vectors `z = ∑ 𝔣ⱼ zⱼ`, `z† = ∑ 𝔣ⱼ† z̄ⱼ` with constant coefficients and their dot, wedge and
  Clifford products (Lemmas 7–9);
* the idempotents `Iⱼ = 𝔣ⱼ𝔣ⱼ† = ½(1 − i eⱼe_{n+j})` and `I = I₁ ⋯ Iₙ`, the conversion relations
  `𝔣ⱼ I = 0`, `I 𝔣ⱼ† = 0`, `eⱼ I = i e_{n+j} I = −𝔣ⱼ† I`, `I eⱼ = −i I e_{n+j} = I 𝔣ⱼ`, and, when
  `I ≠ 0`, the characterizations of the Grassmann vectors by `αI = 0` and `Iα = 0` (Propositions 1–2);
* `β = ∑ 𝔣ⱼ†𝔣ⱼ` with `β λ I = k λ I` for `λ` a combination of products of `k` of the `𝔣ⱼ†`
  (Lemma 26);
* a nonzero vector `τ` with `τλ = 0` divides `λ` on the left (Lemma 23, which needs `τ ≠ 0`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace CliffordGens

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-! ## Lemma 23: left division by a nonzero vector -/

section Division

variable {m : ℕ} (S : CliffordGens R m)

/-- **[BDeSS08b, Lemma 23]**, with `τ ≠ 0`: if `τλ = 0` for a nonzero vector `τ`, then `λ = τμ`. -/
theorem exists_eq_vecG_mul {u : Fin m → ℂ} (hu : u ≠ 0) {lam : R} (h : S.vecG u * lam = 0) :
    ∃ μ, lam = S.vecG u * μ := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hu
  have ha' : u a ≠ 0 := ha
  have hσ : S.vecG u * S.vecG (Pi.single a (-(1 / (2 * u a)))) +
      S.vecG (Pi.single a (-(1 / (2 * u a)))) * S.vecG u = 1 := by
    rw [S.vecG_anticomm, Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (by simp), Pi.single_eq_same]
    rw [show -(2 * (u a * -(1 / (2 * u a)))) = (1 : ℂ) by field_simp, one_smul]
  refine ⟨S.vecG (Pi.single a (-(1 / (2 * u a)))) * lam, ?_⟩
  calc lam = (S.vecG u * S.vecG (Pi.single a (-(1 / (2 * u a)))) +
        S.vecG (Pi.single a (-(1 / (2 * u a)))) * S.vecG u) * lam := by rw [hσ, one_mul]
    _ = _ := by rw [add_mul, mul_assoc, mul_assoc, h, mul_zero, add_zero]

/-- **[BDeSS08b, Lemma 23] as printed fails at `τ = 0`**: `τ² = 0` and `τ · 1 = 0`, but `1 ≠ τμ`. -/
theorem not_forall_exists_eq_vecG_mul [Nontrivial R] :
    ¬ ∀ u : Fin m → ℂ, S.vecG u * S.vecG u = 0 → ∀ lam : R, S.vecG u * lam = 0 →
      ∃ μ, lam = S.vecG u * μ := by
  intro h
  have h0 : S.vecG 0 = 0 := by simp [vecG]
  obtain ⟨μ, hμ⟩ := h 0 (by rw [h0, zero_mul]) 1 (by rw [h0, zero_mul])
  rw [h0, zero_mul] at hμ
  exact one_ne_zero hμ

end Division

variable {n : ℕ} (S : CliffordGens R (n + n))

/-! ## Lemma 2: the wedge products in terms of the `eₐ` -/

local notation "e" => S.G
local notation "c" j => Fin.castAdd n j
local notation "d" j => Fin.natAdd n j

/-- **[BDeSS08b, Lemma 2 (i)]**: `𝔣ⱼ ∧ 𝔣ₖ = ¼(eⱼeₖ − i eⱼe_{n+k} + i eₖe_{n+j} − e_{n+j}e_{n+k})`,
`j ≠ k`. -/
theorem wedgeProd_witt_witt_eq {j k : Fin n} (_h : j ≠ k) :
    wedgeProd (S.witt j) (S.witt k) = (1 / 4 : ℂ) • (e (c j) * e (c k) -
      Complex.I • (e (c j) * e (d k)) + Complex.I • (e (c k) * e (d j)) - e (d j) * e (d k)) := by
  rw [S.wedgeProd_witt_witt, S.witt_eq, S.witt_eq]
  have h1 : e (d j) * e (c k) = -(e (c k) * e (d j)) := S.G_anticomm _ _ (natAdd_ne_castAdd j k)
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, smul_sub,
    smul_neg, smul_smul]
  herm_scalars

/-- **[BDeSS08b, Lemma 2 (ii)]**: `𝔣ⱼ† ∧ 𝔣ₖ† = ¼(eⱼeₖ + i eⱼe_{n+k} − i eₖe_{n+j} − e_{n+j}e_{n+k})`,
`j ≠ k`. -/
theorem wedgeProd_wittDagger_wittDagger_eq {j k : Fin n} (_h : j ≠ k) :
    wedgeProd (S.wittDagger j) (S.wittDagger k) = (1 / 4 : ℂ) • (e (c j) * e (c k) +
      Complex.I • (e (c j) * e (d k)) - Complex.I • (e (c k) * e (d j)) - e (d j) * e (d k)) := by
  rw [S.wedgeProd_wittDagger_wittDagger, S.wittDagger_eq, S.wittDagger_eq]
  have h1 : e (d j) * e (c k) = -(e (c k) * e (d j)) := S.G_anticomm _ _ (natAdd_ne_castAdd j k)
  simp only [neg_mul_neg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1,
    smul_add, smul_neg, smul_smul]
  herm_scalars

/-- **[BDeSS08b, Lemma 2 (iii)]**: `𝔣ⱼ ∧ 𝔣ₖ† = −¼(eⱼeₖ + i eⱼe_{n+k} + i eₖe_{n+j} + e_{n+j}e_{n+k})`,
`j ≠ k`. -/
theorem wedgeProd_witt_wittDagger_eq {j k : Fin n} (h : j ≠ k) :
    wedgeProd (S.witt j) (S.wittDagger k) = -((1 / 4 : ℂ) • (e (c j) * e (c k) +
      Complex.I • (e (c j) * e (d k)) + Complex.I • (e (c k) * e (d j)) + e (d j) * e (d k))) := by
  rw [S.wedgeProd_witt_wittDagger_of_ne h, S.witt_eq, S.wittDagger_eq]
  have h1 : e (d j) * e (c k) = -(e (c k) * e (d j)) := S.G_anticomm _ _ (natAdd_ne_castAdd j k)
  simp only [mul_neg, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1,
    smul_add, smul_sub, smul_neg, smul_smul]
  herm_scalars

/-- **[BDeSS08b, Lemma 2, second part (i)–(ii)]**: `𝔣ⱼ ∧ 𝔣ⱼ = 0 = 𝔣ⱼ† ∧ 𝔣ⱼ†`. -/
theorem wedgeProd_witt_self (j : Fin n) :
    wedgeProd (S.witt j) (S.witt j) = 0 ∧ wedgeProd (S.wittDagger j) (S.wittDagger j) = 0 := by
  simp [wedgeProd]

/-- `𝔣ⱼ 𝔣ⱼ† = ½(1 − i eⱼ e_{n+j})`. -/
theorem witt_mul_wittDagger_self (j : Fin n) :
    S.witt j * S.wittDagger j = (1 / 2 : ℂ) • (1 - Complex.I • (e (c j) * e (d j))) := by
  rw [S.witt_eq, S.wittDagger_eq]
  have h1 : e (d j) * e (c j) = -(e (c j) * e (d j)) := S.G_anticomm _ _ (natAdd_ne_castAdd j j)
  simp only [mul_neg, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1,
    S.G_sq, smul_add, smul_sub, smul_neg, smul_smul]
  herm_scalars

/-- **[BDeSS08b, Lemma 2, second part (iii)]**: `𝔣ⱼ ∧ 𝔣ⱼ† = −𝔣ⱼ† ∧ 𝔣ⱼ = −(i/2) eⱼ e_{n+j}`. -/
theorem wedgeProd_witt_wittDagger_self (j : Fin n) :
    wedgeProd (S.witt j) (S.wittDagger j) = -wedgeProd (S.wittDagger j) (S.witt j) ∧
      wedgeProd (S.witt j) (S.wittDagger j) = (-(Complex.I / 2)) • (e (c j) * e (d j)) := by
  refine ⟨wedgeProd_comm _ _, ?_⟩
  have h := S.witt_mul_wittDagger_add j j
  simp only [↓reduceIte] at h
  rw [wedgeProd, show S.wittDagger j * S.witt j = 1 - S.witt j * S.wittDagger j by rw [← h]; abel,
    S.witt_mul_wittDagger_self]
  simp only [smul_sub, smul_smul]
  herm_scalars

/-! ## Lemmas 7–9: `h`-vectors with constant coefficients -/

/-- The `h`-vector `z = ∑ 𝔣ⱼ zⱼ` of constant coefficients `z ∈ ℂⁿ`. -/
def hvec (z : Fin n → ℂ) : R := ∑ j, z j • S.witt j

/-- Its `h`-conjugate `z† = ∑ 𝔣ⱼ† z̄ⱼ`. -/
def hvecDagger (z : Fin n → ℂ) : R := ∑ j, starRingEnd ℂ (z j) • S.wittDagger j

omit [Algebra ℂ R] in
private theorem dotProd_def [Algebra ℂ R] (a b : R) : dotProd a b = (1 / 2 : ℂ) • (a * b + b * a) := rfl

private theorem dotProd_sum_sum (a b : Fin n → ℂ) (x y : Fin n → R) :
    dotProd (∑ j, a j • x j) (∑ k, b k • y k) = ∑ j, ∑ k, (a j * b k) • dotProd (x j) (y k) := by
  rw [dotProd, sum_mul_sum, sum_mul_sum,
    sum_comm (f := fun k j => (b k • y k) * (a j • x j)), ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [dotProd, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (b k)]
  module

private theorem wedgeProd_sum_sum (a b : Fin n → ℂ) (x y : Fin n → R) :
    wedgeProd (∑ j, a j • x j) (∑ k, b k • y k) = ∑ j, ∑ k, (a j * b k) • wedgeProd (x j) (y k) := by
  rw [wedgeProd, sum_mul_sum, sum_mul_sum,
    sum_comm (f := fun k j => (b k • y k) * (a j • x j)), ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [wedgeProd, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (b k)]
  module

/-- **[BDeSS08b, Lemma 7]**: `z₁ · z₂ = 0`, `z₁† · z₂† = 0`,
`z₁ · z₂† = z₂† · z₁ = ½ ∑ z₁ⱼ z̄₂ⱼ`, `z₁† · z₂ = z₂ · z₁† = ½ ∑ z̄₁ⱼ z₂ⱼ`. -/
theorem dotProd_hvec (z₁ z₂ : Fin n → ℂ) :
    dotProd (S.hvec z₁) (S.hvec z₂) = 0 ∧
    dotProd (S.hvecDagger z₁) (S.hvecDagger z₂) = 0 ∧
    dotProd (S.hvec z₁) (S.hvecDagger z₂) = ((1 / 2 : ℂ) * ∑ j, z₁ j * starRingEnd ℂ (z₂ j)) • 1 ∧
    dotProd (S.hvecDagger z₂) (S.hvec z₁) = ((1 / 2 : ℂ) * ∑ j, z₁ j * starRingEnd ℂ (z₂ j)) • 1 ∧
    dotProd (S.hvecDagger z₁) (S.hvec z₂) = ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (z₁ j) * z₂ j) • 1 ∧
    dotProd (S.hvec z₂) (S.hvecDagger z₁) = ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (z₁ j) * z₂ j) • 1 := by
  have hs : ∀ (a b : Fin n → ℂ), dotProd (S.hvec a) (S.hvecDagger b) =
      ((1 / 2 : ℂ) * ∑ j, a j * starRingEnd ℂ (b j)) • 1 := by
    intro a b
    rw [hvec, hvecDagger, dotProd_sum_sum]
    simp only [S.dotProd_witt_wittDagger, ite_smul, zero_smul, smul_ite, smul_zero, sum_ite_eq,
      mem_univ, ite_true]
    rw [← sum_smul, smul_smul]
    congr 1
    ring
  have hc : ∀ x y : R, dotProd x y = dotProd y x := fun x y => by rw [dotProd, dotProd, add_comm]
  refine ⟨?_, ?_, hs z₁ z₂, (hc _ _).trans (hs z₁ z₂), ?_, ?_⟩
  · rw [hvec, hvec, dotProd_sum_sum]; simp [S.dotProd_witt_witt]
  · rw [hvecDagger, hvecDagger, dotProd_sum_sum]; simp [S.dotProd_wittDagger_wittDagger]
  · rw [hc, hs]; congr 2; exact sum_congr rfl fun j _ => mul_comm _ _
  · rw [hs]; congr 2; exact sum_congr rfl fun j _ => mul_comm _ _

/-- **[BDeSS08b, Lemma 8]**: `z₁ ∧ z₂ = −z₂ ∧ z₁ = ∑ⱼₖ z₁ⱼ z₂ₖ 𝔣ⱼ ∧ 𝔣ₖ`, `z ∧ z = 0`, the same for
`z†`, `z₁ ∧ z₂† = −z₂† ∧ z₁ = ∑ⱼₖ z₁ⱼ z̄₂ₖ 𝔣ⱼ ∧ 𝔣ₖ†` (printed as a sum over `j` alone), and
`z ∧ z† + z† ∧ z = 0`. -/
theorem wedgeProd_hvec (z z₁ z₂ : Fin n → ℂ) :
    (wedgeProd (S.hvec z₁) (S.hvec z₂) = -wedgeProd (S.hvec z₂) (S.hvec z₁) ∧
      wedgeProd (S.hvec z₁) (S.hvec z₂) =
        ∑ j, ∑ k, (z₁ j * z₂ k) • wedgeProd (S.witt j) (S.witt k) ∧
      wedgeProd (S.hvec z) (S.hvec z) = 0) ∧
    (wedgeProd (S.hvecDagger z₁) (S.hvecDagger z₂) = -wedgeProd (S.hvecDagger z₂) (S.hvecDagger z₁) ∧
      wedgeProd (S.hvecDagger z₁) (S.hvecDagger z₂) = ∑ j, ∑ k,
        (starRingEnd ℂ (z₁ j) * starRingEnd ℂ (z₂ k)) • wedgeProd (S.wittDagger j) (S.wittDagger k) ∧
      wedgeProd (S.hvecDagger z) (S.hvecDagger z) = 0) ∧
    (wedgeProd (S.hvec z₁) (S.hvecDagger z₂) = -wedgeProd (S.hvecDagger z₂) (S.hvec z₁) ∧
      wedgeProd (S.hvec z₁) (S.hvecDagger z₂) =
        ∑ j, ∑ k, (z₁ j * starRingEnd ℂ (z₂ k)) • wedgeProd (S.witt j) (S.wittDagger k) ∧
      wedgeProd (S.hvec z) (S.hvecDagger z) + wedgeProd (S.hvecDagger z) (S.hvec z) = 0) := by
  refine ⟨⟨wedgeProd_comm _ _, by rw [hvec, hvec, wedgeProd_sum_sum],
      by rw [wedgeProd, sub_self, smul_zero]⟩,
    ⟨wedgeProd_comm _ _, by rw [hvecDagger, hvecDagger, wedgeProd_sum_sum],
      by rw [wedgeProd, sub_self, smul_zero]⟩,
    ⟨wedgeProd_comm _ _, by rw [hvec, hvecDagger, wedgeProd_sum_sum], ?_⟩⟩
  rw [wedgeProd_comm (S.hvecDagger z), add_neg_cancel]

private theorem dotProd_add_wedgeProd (a b : R) : a * b = dotProd a b + wedgeProd a b := by
  rw [dotProd, wedgeProd, ← smul_add]
  module

/-- **[BDeSS08b, Lemma 9]**: `z₁ z₂ = −z₂ z₁ = z₁ ∧ z₂`, `z² = 0`, the same for `z†`,
`z₁ z₂† = z₁ · z₂† + z₁ ∧ z₂†`, `z₁† z₂ = z₁† · z₂ + z₁† ∧ z₂`, and `z z† + z† z = |z|²`. -/
theorem mul_hvec (z z₁ z₂ : Fin n → ℂ) :
    (S.hvec z₁ * S.hvec z₂ = -(S.hvec z₂ * S.hvec z₁) ∧
      S.hvec z₁ * S.hvec z₂ = wedgeProd (S.hvec z₁) (S.hvec z₂) ∧ S.hvec z * S.hvec z = 0) ∧
    (S.hvecDagger z₁ * S.hvecDagger z₂ = -(S.hvecDagger z₂ * S.hvecDagger z₁) ∧
      S.hvecDagger z₁ * S.hvecDagger z₂ = wedgeProd (S.hvecDagger z₁) (S.hvecDagger z₂) ∧
      S.hvecDagger z * S.hvecDagger z = 0) ∧
    (S.hvec z₁ * S.hvecDagger z₂ =
        dotProd (S.hvec z₁) (S.hvecDagger z₂) + wedgeProd (S.hvec z₁) (S.hvecDagger z₂) ∧
      S.hvecDagger z₁ * S.hvec z₂ =
        dotProd (S.hvecDagger z₁) (S.hvec z₂) + wedgeProd (S.hvecDagger z₁) (S.hvec z₂) ∧
      S.hvec z * S.hvecDagger z + S.hvecDagger z * S.hvec z =
        (∑ j, z j * starRingEnd ℂ (z j)) • 1) := by
  have hd1 := (S.dotProd_hvec z₁ z₂).1
  have hd2 := (S.dotProd_hvec z₁ z₂).2.1
  have anti : ∀ x y : R, dotProd x y = 0 → x * y = -(y * x) := fun x y h => by
    rw [dotProd, smul_eq_zero] at h
    exact eq_neg_of_add_eq_zero_left (h.resolve_left (by norm_num))
  have hz : ∀ x : R, dotProd x x = 0 → x * x = 0 := fun x h => by
    rw [dotProd, smul_eq_zero] at h
    have := h.resolve_left (by norm_num)
    rw [← two_smul ℂ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  refine ⟨⟨anti _ _ hd1, by rw [dotProd_add_wedgeProd, hd1, zero_add],
      hz _ (S.dotProd_hvec z z).1⟩,
    ⟨anti _ _ hd2, by rw [dotProd_add_wedgeProd, hd2, zero_add], hz _ (S.dotProd_hvec z z).2.1⟩,
    dotProd_add_wedgeProd _ _, dotProd_add_wedgeProd _ _, ?_⟩
  have h := (S.dotProd_hvec z z).2.2.1
  rw [dotProd] at h
  calc S.hvec z * S.hvecDagger z + S.hvecDagger z * S.hvec z =
      (2 : ℂ) • ((1 / 2 : ℂ) • (S.hvec z * S.hvecDagger z + S.hvecDagger z * S.hvec z)) := by
        rw [smul_smul]; norm_num
    _ = _ := by rw [h, smul_smul]; congr 1; ring

/-! ## Propositions 1–2: the primitive idempotent and the conversion relations -/

/-- The idempotent `Iⱼ = 𝔣ⱼ 𝔣ⱼ†`. -/
def wittIdem (j : Fin n) : R := S.witt j * S.wittDagger j

/-- **The primitive idempotent `I = I₁ ⋯ Iₙ`**. -/
def hermIdem : R := (List.ofFn S.wittIdem).prod

/-- **`Iⱼ = ½(1 − i eⱼ e_{n+j})`**. -/
theorem wittIdem_eq (j : Fin n) : S.wittIdem j = (1 / 2 : ℂ) • (1 - Complex.I • (e (c j) * e (d j))) :=
  S.witt_mul_wittDagger_self j

private theorem witt_mul_wittIdem_self (j : Fin n) : S.witt j * S.wittIdem j = 0 := by
  rw [wittIdem, ← mul_assoc, S.witt_mul_self, zero_mul]

private theorem wittIdem_mul_wittDagger_self (j : Fin n) : S.wittIdem j * S.wittDagger j = 0 := by
  rw [wittIdem, mul_assoc, S.wittDagger_mul_self, mul_zero]

theorem witt_commute_wittIdem {j k : Fin n} (h : j ≠ k) :
    S.witt j * S.wittIdem k = S.wittIdem k * S.witt j := by
  have h2 := S.witt_mul_wittDagger_add j k
  simp only [h, ↓reduceIte] at h2
  rw [wittIdem, ← mul_assoc, S.witt_mul_witt j k, neg_mul, mul_assoc, eq_neg_of_add_eq_zero_left h2,
    mul_neg, neg_neg, ← mul_assoc]

theorem wittDagger_commute_wittIdem {j k : Fin n} (h : j ≠ k) :
    S.wittDagger j * S.wittIdem k = S.wittIdem k * S.wittDagger j := by
  have h2 := S.witt_mul_wittDagger_add k j
  simp only [Ne.symm h, ↓reduceIte] at h2
  rw [wittIdem, ← mul_assoc, eq_neg_of_add_eq_zero_right h2, neg_mul, mul_assoc,
    S.wittDagger_mul_wittDagger j k, mul_neg, neg_neg, ← mul_assoc]

omit [Algebra ℂ R] in
private theorem mul_list_prod_eq_zero (f : R) :
    ∀ l : List R, (∀ x ∈ l, f * x = x * f ∨ f * x = 0) → (∃ x ∈ l, f * x = 0) → f * l.prod = 0
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, h, ⟨x, hx, hfx⟩ => by
    rw [List.prod_cons, ← mul_assoc]
    rcases h a (List.mem_cons_self) with ha | ha
    · rw [ha, mul_assoc]
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [← mul_assoc, ← ha, hfx, zero_mul]
      · rw [mul_list_prod_eq_zero f l (fun y hy => h y (List.mem_cons_of_mem _ hy)) ⟨x, hx, hfx⟩,
          mul_zero]
    · rw [ha, zero_mul]

omit [Algebra ℂ R] in
private theorem list_prod_mul_eq_zero (f : R) :
    ∀ l : List R, (∀ x ∈ l, x * f = f * x ∨ x * f = 0) → (∃ x ∈ l, x * f = 0) → l.prod * f = 0
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, h, ⟨x, hx, hfx⟩ => by
    rw [List.prod_cons, mul_assoc]
    by_cases hl : ∃ y ∈ l, y * f = 0
    · rw [list_prod_mul_eq_zero f l (fun y hy => h y (List.mem_cons_of_mem _ hy)) hl, mul_zero]
    · push Not at hl
      have hcomm : l.prod * f = f * l.prod := by
        clear hx hfx
        induction l with
        | nil => simp
        | cons b l ih =>
          rw [List.prod_cons, mul_assoc, ih (fun y hy => h y (List.mem_cons.2 ((List.mem_cons.1 hy).imp_right
            (List.mem_cons_of_mem _))))
            (fun y hy => hl y (List.mem_cons_of_mem _ hy)), ← mul_assoc, ← mul_assoc]
          rcases h b (by simp) with hb | hb
          · rw [hb]
          · exact absurd hb (hl b List.mem_cons_self)
      rw [hcomm, ← mul_assoc]
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hfx, zero_mul]
      · exact absurd hfx (hl x hx)

/-- **The conversion relation `𝔣ⱼ I = 0`**. -/
theorem witt_mul_hermIdem (j : Fin n) : S.witt j * S.hermIdem = 0 := by
  refine mul_list_prod_eq_zero _ _ (fun x hx => ?_) ⟨S.wittIdem j, by simp, S.witt_mul_wittIdem_self j⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  by_cases h : j = k
  · subst h; exact Or.inr (S.witt_mul_wittIdem_self j)
  · exact Or.inl (S.witt_commute_wittIdem h)

/-- **The idempotent `K = 𝔣₁†𝔣₁ ⋯ 𝔣ₙ†𝔣ₙ`** of the holomorphic functions `F K` of
[BBDeSESS07c, §1]. -/
def dualIdem : R := (List.ofFn fun j => S.wittDagger j * S.witt j).prod

/-- **`𝔣ⱼ† K = 0`**: `𝔣ⱼ†` commutes with the factors `𝔣ₖ†𝔣ₖ`, `k ≠ j`, and `𝔣ⱼ†𝔣ⱼ†𝔣ⱼ = 0`. -/
theorem wittDagger_mul_dualIdem (j : Fin n) : S.wittDagger j * S.dualIdem = 0 := by
  refine mul_list_prod_eq_zero _ _ (fun x hx => ?_)
    ⟨S.wittDagger j * S.witt j, by simp, by rw [← mul_assoc, S.wittDagger_mul_self, zero_mul]⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  by_cases h : j = k
  · subst h
    exact Or.inr (by rw [← mul_assoc, S.wittDagger_mul_self, zero_mul])
  · left
    have h2 := S.witt_mul_wittDagger_add k j
    simp only [Ne.symm h, ↓reduceIte] at h2
    rw [← mul_assoc, S.wittDagger_mul_wittDagger j k, neg_mul, mul_assoc,
      eq_neg_of_add_eq_zero_right h2, mul_neg, neg_neg, ← mul_assoc]

/-- **The conversion relation `I 𝔣ⱼ† = 0`**. -/
theorem hermIdem_mul_wittDagger (j : Fin n) : S.hermIdem * S.wittDagger j = 0 := by
  refine list_prod_mul_eq_zero _ _ (fun x hx => ?_)
    ⟨S.wittIdem j, by simp, S.wittIdem_mul_wittDagger_self j⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  by_cases h : j = k
  · subst h; exact Or.inr (S.wittIdem_mul_wittDagger_self j)
  · exact Or.inl (S.wittDagger_commute_wittIdem h).symm

/-- **The conversion relations** [BDeSS08b, §2.3]: `eⱼ I = i e_{n+j} I = −𝔣ⱼ† I`, `𝔣ⱼ I = 0`,
`I eⱼ = −i I e_{n+j} = I 𝔣ⱼ`, `I 𝔣ⱼ† = 0`. -/
theorem conversion (j : Fin n) :
    (e (c j) * S.hermIdem = Complex.I • (e (d j) * S.hermIdem) ∧
      Complex.I • (e (d j) * S.hermIdem) = -(S.wittDagger j * S.hermIdem) ∧
      S.witt j * S.hermIdem = 0) ∧
    (S.hermIdem * e (c j) = (-Complex.I) • (S.hermIdem * e (d j)) ∧
      (-Complex.I) • (S.hermIdem * e (d j)) = S.hermIdem * S.witt j ∧
      S.hermIdem * S.wittDagger j = 0) := by
  have h1 := S.witt_mul_hermIdem j
  have h2 := S.hermIdem_mul_wittDagger j
  have hc : e (c j) * S.hermIdem = -(S.wittDagger j * S.hermIdem) := by
    rw [S.G_castAdd_eq, sub_mul, h1, zero_sub]
  have hd : Complex.I • (e (d j) * S.hermIdem) = -(S.wittDagger j * S.hermIdem) := by
    rw [S.G_natAdd_eq, smul_mul_assoc, add_mul, h1, zero_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hc' : S.hermIdem * e (c j) = S.hermIdem * S.witt j := by
    rw [S.G_castAdd_eq, mul_sub, h2, sub_zero]
  have hd' : (-Complex.I) • (S.hermIdem * e (d j)) = S.hermIdem * S.witt j := by
    rw [S.G_natAdd_eq, mul_smul_comm, mul_add, h2, add_zero, smul_smul]
    simp
  exact ⟨⟨hc.trans hd.symm, hd, h1⟩, ⟨hc'.trans hd'.symm, hd', h2⟩⟩

/-- A complex vector in Witt coordinates: `∑ uₐ eₐ = ∑ (uⱼ + i u_{n+j}) 𝔣ⱼ + ∑ (−uⱼ + i u_{n+j}) 𝔣ⱼ†`. -/
theorem vecG_eq_witt (u : Fin (n + n) → ℂ) :
    S.vecG u = ∑ j, (u (c j) + Complex.I * u (d j)) • S.witt j +
      ∑ j, (-u (c j) + Complex.I * u (d j)) • S.wittDagger j := by
  rw [vecG, Fin.sum_univ_add, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [S.G_castAdd_eq, S.G_natAdd_eq]
  simp only [smul_sub, smul_add, smul_smul]
  module

private theorem sum_wittDagger_mul_hermIdem_eq_zero (hI : S.hermIdem ≠ 0) {b : Fin n → ℂ}
    (h : (∑ j, b j • S.wittDagger j) * S.hermIdem = 0) : b = 0 := by
  funext k
  have : S.witt k * ((∑ j, b j • S.wittDagger j) * S.hermIdem) = b k • S.hermIdem := by
    simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
    have hk : ∀ j, S.witt k * (S.wittDagger j * S.hermIdem) =
        if k = j then S.hermIdem else 0 := by
      intro j
      rw [← mul_assoc, show S.witt k * S.wittDagger j = (if k = j then 1 else 0) -
        S.wittDagger j * S.witt k by rw [← S.witt_mul_wittDagger_add k j]; abel, sub_mul,
        mul_assoc, S.witt_mul_hermIdem, mul_zero, sub_zero, ite_mul, one_mul, zero_mul]
    simp_rw [hk, smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [h, mul_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_right hI

private theorem hermIdem_mul_sum_witt_eq_zero (hI : S.hermIdem ≠ 0) {a : Fin n → ℂ}
    (h : S.hermIdem * (∑ j, a j • S.witt j) = 0) : a = 0 := by
  funext k
  have : (S.hermIdem * (∑ j, a j • S.witt j)) * S.wittDagger k = a k • S.hermIdem := by
    simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
    have hk : ∀ j, S.hermIdem * S.witt j * S.wittDagger k =
        if j = k then S.hermIdem else 0 := by
      intro j
      rw [mul_assoc, show S.witt j * S.wittDagger k = (if j = k then 1 else 0) -
        S.wittDagger k * S.witt j by rw [← S.witt_mul_wittDagger_add j k]; abel, mul_sub,
        ← mul_assoc, S.hermIdem_mul_wittDagger, zero_mul, sub_zero, mul_ite, mul_one, mul_zero]
    simp_rw [hk, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [h, zero_mul] at this
  exact (smul_eq_zero.1 this.symm).resolve_right hI

/-- **[BDeSS08b, Proposition 2]**: when `I ≠ 0`, a complex vector `α` lies in `ℂΛₙ¹`, the span of the
`𝔣ⱼ`, iff `αI = 0`, and in `ℂΛₙ†¹`, the span of the `𝔣ⱼ†`, iff `Iα = 0`. -/
theorem vecG_mem_iff (hI : S.hermIdem ≠ 0) (u : Fin (n + n) → ℂ) :
    ((∃ a : Fin n → ℂ, S.vecG u = ∑ j, a j • S.witt j) ↔ S.vecG u * S.hermIdem = 0) ∧
    ((∃ b : Fin n → ℂ, S.vecG u = ∑ j, b j • S.wittDagger j) ↔ S.hermIdem * S.vecG u = 0) := by
  rw [S.vecG_eq_witt]
  have hW : (∑ j, (u (c j) + Complex.I * u (d j)) • S.witt j) * S.hermIdem = 0 := by
    simp [sum_mul, S.witt_mul_hermIdem]
  have hWd : S.hermIdem * ∑ j, (-u (c j) + Complex.I * u (d j)) • S.wittDagger j = 0 := by
    simp [mul_sum, S.hermIdem_mul_wittDagger]
  constructor
  · constructor
    · rintro ⟨a, ha⟩
      rw [ha]; simp [sum_mul, S.witt_mul_hermIdem]
    · intro h
      rw [add_mul, hW, zero_add] at h
      have hb := congrFun (S.sum_wittDagger_mul_hermIdem_eq_zero hI h)
      refine ⟨fun j => u (c j) + Complex.I * u (d j), ?_⟩
      simp only [Pi.zero_apply] at hb
      simp only [hb, zero_smul, sum_const_zero, add_zero]
  · constructor
    · rintro ⟨b, hb⟩
      rw [hb]; simp [mul_sum, S.hermIdem_mul_wittDagger]
    · intro h
      rw [mul_add, hWd, add_zero] at h
      have ha := congrFun (S.hermIdem_mul_sum_witt_eq_zero hI h)
      refine ⟨fun j => -u (c j) + Complex.I * u (d j), ?_⟩
      simp only [Pi.zero_apply] at ha
      simp only [ha, zero_smul, sum_const_zero, zero_add]

/-- The vectors `εⱼ = i e_{n+j}` of `ℝ_{n,n} ⊂ ℂ_{2n}`. -/
def eps (j : Fin n) : R := Complex.I • e (d j)

/-- **[BDeSS08b, Proposition 1]**: when `I ≠ 0`, a real vector `v = ∑ (cⱼ eⱼ + dⱼ εⱼ)` of
`ℝ_{n,n}` lies in `ℝΛₙ¹`, the real span of the `fⱼ = ½(eⱼ − εⱼ) = 𝔣ⱼ`, iff `vI = 0`, and in `ℝΛₙ'¹`,
the real span of the `fⱼ' = ½(eⱼ + εⱼ) = −𝔣ⱼ†`, iff `Iv = 0`. -/
theorem real_vec_mem_iff (hI : S.hermIdem ≠ 0) (cc dd : Fin n → ℝ) :
    ((∃ a : Fin n → ℝ, ∑ j, ((cc j : ℂ) • e (c j) + (dd j : ℂ) • S.eps j) =
        ∑ j, (a j : ℂ) • ((1 / 2 : ℂ) • (e (c j) - S.eps j))) ↔
      (∑ j, ((cc j : ℂ) • e (c j) + (dd j : ℂ) • S.eps j)) * S.hermIdem = 0) ∧
    ((∃ a : Fin n → ℝ, ∑ j, ((cc j : ℂ) • e (c j) + (dd j : ℂ) • S.eps j) =
        ∑ j, (a j : ℂ) • ((1 / 2 : ℂ) • (e (c j) + S.eps j))) ↔
      S.hermIdem * (∑ j, ((cc j : ℂ) • e (c j) + (dd j : ℂ) • S.eps j)) = 0) := by
  have hv : ∑ j, ((cc j : ℂ) • e (c j) + (dd j : ℂ) • S.eps j) =
      ∑ j, ((cc j : ℂ) - dd j) • S.witt j + ∑ j, (-((cc j : ℂ) + dd j)) • S.wittDagger j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [eps, S.G_castAdd_eq, S.G_natAdd_eq]
    simp only [smul_sub, smul_add, smul_smul, Complex.I_mul_I]
    module
  have hf : ∀ j, (1 / 2 : ℂ) • (e (c j) - S.eps j) = S.witt j := fun j => by
    rw [eps, S.witt_eq]
  have hf' : ∀ j, (1 / 2 : ℂ) • (e (c j) + S.eps j) = -S.wittDagger j := fun j => by
    rw [eps, S.wittDagger_eq, neg_neg]
  simp_rw [hf, hf']
  have hW : ∀ a : Fin n → ℂ, (∑ j, a j • S.witt j) * S.hermIdem = 0 := fun a => by
    simp [sum_mul, S.witt_mul_hermIdem]
  have hWd : ∀ b : Fin n → ℂ, S.hermIdem * ∑ j, b j • S.wittDagger j = 0 := fun b => by
    simp [mul_sum, S.hermIdem_mul_wittDagger]
  constructor
  · constructor
    · rintro ⟨a, ha⟩; rw [ha]; exact hW _
    · intro h
      rw [hv, add_mul, hW, zero_add] at h
      have hb := congrFun (S.sum_wittDagger_mul_hermIdem_eq_zero hI h)
      refine ⟨fun j => cc j - dd j, ?_⟩
      simp only [Pi.zero_apply] at hb
      rw [hv]
      simp only [hb, zero_smul, sum_const_zero, add_zero]
      push_cast; rfl
  · constructor
    · rintro ⟨a, ha⟩
      rw [ha, show ∑ j, (a j : ℂ) • -S.wittDagger j = ∑ j, (-(a j : ℂ)) • S.wittDagger j by
        simp [neg_smul, smul_neg]]
      exact hWd _
    · intro h
      rw [hv, mul_add, hWd, add_zero] at h
      have ha := congrFun (S.hermIdem_mul_sum_witt_eq_zero hI h)
      refine ⟨fun j => cc j + dd j, ?_⟩
      simp only [Pi.zero_apply] at ha
      rw [hv]
      simp only [ha, zero_smul, sum_const_zero, zero_add]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      rw [smul_neg, neg_smul]

/-! ## Lemma 26: `β` on the spinor space -/

/-- The `h`-spin-Euler element `β = ∑ 𝔣ⱼ† 𝔣ⱼ`. -/
def spinElt : R := ∑ j, S.wittDagger j * S.witt j

theorem spinElt_mul_hermIdem : S.spinElt * S.hermIdem = 0 := by
  simp [spinElt, sum_mul, mul_assoc, S.witt_mul_hermIdem]

theorem spinElt_mul_wittDagger (j : Fin n) :
    S.spinElt * S.wittDagger j = S.wittDagger j * S.spinElt + S.wittDagger j := by
  have h : ∀ k, S.wittDagger k * S.witt k * S.wittDagger j =
      S.wittDagger j * (S.wittDagger k * S.witt k) + if k = j then S.wittDagger k else 0 := by
    intro k
    rw [mul_assoc, show S.witt k * S.wittDagger j = (if k = j then 1 else 0) -
      S.wittDagger j * S.witt k by rw [← S.witt_mul_wittDagger_add k j]; abel, mul_sub, ← mul_assoc,
      S.wittDagger_mul_wittDagger k j]
    split_ifs <;> simp only [mul_one, mul_zero, neg_mul, mul_assoc] <;> abel
  simp only [spinElt, sum_mul, mul_sum, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- `𝔣ⱼ 𝔣ₖ† I = δⱼₖ I`. -/
theorem witt_mul_wittDagger_mul_hermIdem (j k : Fin n) :
    S.witt j * (S.wittDagger k * S.hermIdem) = if j = k then S.hermIdem else 0 := by
  rw [← mul_assoc, show S.witt j * S.wittDagger k = (if j = k then 1 else 0) -
    S.wittDagger k * S.witt j by rw [← S.witt_mul_wittDagger_add j k]; abel, sub_mul, mul_assoc,
    S.witt_mul_hermIdem, mul_zero, sub_zero]
  split_ifs <;> simp

/-- `β 𝔣ⱼ† I = 𝔣ⱼ† I`. -/
theorem spinElt_mul_wittDagger_mul_hermIdem (j : Fin n) :
    S.spinElt * (S.wittDagger j * S.hermIdem) = S.wittDagger j * S.hermIdem := by
  rw [← mul_assoc, S.spinElt_mul_wittDagger, add_mul, mul_assoc, S.spinElt_mul_hermIdem, mul_zero,
    zero_add]

private theorem spinElt_mul_prod (l : List (Fin n)) :
    S.spinElt * (l.map S.wittDagger).prod =
      (l.map S.wittDagger).prod * S.spinElt + (l.length : ℂ) • (l.map S.wittDagger).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, S.spinElt_mul_wittDagger, add_mul, mul_assoc, ih, mul_add, mul_smul_comm,
      ← mul_assoc]
    push_cast
    module

/-- **[BDeSS08b, Lemma 26]**: `β [λ I] = k λ I` for `λ` a combination of products of `k` of the
`𝔣ⱼ†`, the source's `ℂΛₙ†ᵏ`. -/
theorem spinElt_mul_mul_hermIdem {k : ℕ} {lam : R}
    (hlam : lam ∈ Submodule.span ℂ {x | ∃ l : List (Fin n), l.length = k ∧
      x = (l.map S.wittDagger).prod}) :
    S.spinElt * (lam * S.hermIdem) = (k : ℂ) • (lam * S.hermIdem) := by
  induction hlam using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    rw [← mul_assoc, S.spinElt_mul_prod, add_mul, mul_assoc, S.spinElt_mul_hermIdem, mul_zero,
      zero_add, smul_mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy, smul_add]
  | smul a x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx, smul_comm]

end CliffordGens

end ClassicalAnalysis

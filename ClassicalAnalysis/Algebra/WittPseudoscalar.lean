/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.FiniteSums
public import ClassicalAnalysis.Algebra.WittIdempotent

/-!
# The pseudoscalar in the Witt basis

For anticommuting square roots `Gₐ` of `−1` in a complex algebra (`CliffordGens`):

* ordered products `(List.ofFn f).prod` moved past an element (`ofFn_prod_mul_eq`,
  `mul_ofFn_prod_eq`), with scalars (`ofFn_prod_smul`), and multiplied factorwise
  (`ofFn_prod_mul_ofFn_prod`);
* the pseudoscalar `e_M = G₁ ⋯ G_m` (`pseudoscalar`), `e_M Gⱼ = (−1)^{m+1} Gⱼ e_M`
  (`pseudoscalar_mul_G`) and `e_M² = (−1)^{m(m+1)/2}` (`pseudoscalar_mul_self`);
* for `m = 2n`, [BDeSS11, §6]: `e_M = ∏ⱼ (𝔣ⱼ − 𝔣ⱼ†) ∏ⱼ i(𝔣ⱼ + 𝔣ⱼ†)
  = iⁿ (−1)^{n(n−1)/2} ∏ⱼ (𝔣ⱼ𝔣ⱼ† − 𝔣ⱼ†𝔣ⱼ) = 2ⁿ iⁿ (−1)^{n(n−1)/2} ∏ⱼ 𝔣ⱼ ∧ 𝔣ⱼ†`
  (`pseudoscalar_eq_witt`), a product of `n` bivectors `𝔣ⱼ ∧ 𝔣ⱼ†`, so of bidegree `(n, n)`;
* for `m = 4`, `−e_M eⱼ` and `−e_M 𝔣ⱼ`, `−e_M 𝔣ⱼ†` explicitly (`neg_pseudoscalar_mul_G_four`,
  `neg_pseudoscalar_mul_witt_four`), the images of the vectors under the Hodge star of [BDeSS11, §6].

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

section Products

variable {R : Type*} [Ring R]

/-- Moving `x` to the left through an ordered product, factor by factor: `f i x = x g i`. -/
theorem ofFn_prod_mul_eq {m : ℕ} (f g : Fin m → R) (x : R) (h : ∀ i, f i * x = x * g i) :
    (List.ofFn f).prod * x = x * (List.ofFn g).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [mul_assoc, ih (fun i => f i.succ) (fun i => g i.succ) fun i => h i.succ, ← mul_assoc, h 0,
      mul_assoc]

/-- Moving `x` to the right through an ordered product, factor by factor: `x f i = g i x`. -/
theorem mul_ofFn_prod_eq {m : ℕ} (f g : Fin m → R) (x : R) (h : ∀ i, x * f i = g i * x) :
    x * (List.ofFn f).prod = (List.ofFn g).prod * x :=
  (ofFn_prod_mul_eq g f x fun i => (h i).symm).symm

/-- The product of two ordered products of mutually commuting families, factor by factor. -/
theorem ofFn_prod_mul_ofFn_prod {m : ℕ} (f g : Fin m → R) (h : ∀ i j, f i * g j = g j * f i) :
    (List.ofFn f).prod * (List.ofFn g).prod = (List.ofFn fun i => f i * g i).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    have hc : (List.ofFn fun i => f i.succ).prod * g 0 = g 0 * (List.ofFn fun i => f i.succ).prod :=
      ofFn_prod_mul_eq _ _ _ fun i => h i.succ 0
    rw [← ih (fun i => f i.succ) (fun i => g i.succ) fun i j => h i.succ j.succ]
    simp only [mul_assoc]
    rw [← mul_assoc _ (g 0), hc, mul_assoc]

variable [Algebra ℂ R]

/-- `∏ cᵢ fᵢ = (∏ cᵢ) ∏ fᵢ` for an ordered product. -/
theorem ofFn_prod_smul {m : ℕ} (c : Fin m → ℂ) (f : Fin m → R) :
    (List.ofFn fun i => c i • f i).prod = (∏ i, c i) • (List.ofFn f).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    rw [ih, smul_mul_smul_comm]

/-- `∏_{i} (−1)^{[i ≠ j]} = (−1)^{m+1}`. -/
private theorem prod_neg_one_ite {m : ℕ} (j : Fin m) :
    ∏ i, (if i = j then (1 : ℂ) else -1) = (-1) ^ (m + 1) := by
  have : ∀ i, (if i = j then (1 : ℂ) else -1) = -1 * (if i = j then -1 else 1) := fun i => by
    split_ifs <;> ring
  simp only [this, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_eq',
    mem_univ, ite_true, pow_succ]

end Products

namespace CliffordGens

variable {R : Type*} [Ring R] [Algebra ℂ R]

section Pseudoscalar

variable {m : ℕ} (S : CliffordGens R m)

/-- **The pseudoscalar `e_M = G₁ ⋯ G_m`**. -/
def pseudoscalar : R := (List.ofFn S.G).prod

/-- **`e_M Gⱼ = (−1)^{m+1} Gⱼ e_M`**. -/
theorem pseudoscalar_mul_G (j : Fin m) :
    S.pseudoscalar * S.G j = ((-1 : ℂ) ^ (m + 1)) • (S.G j * S.pseudoscalar) := by
  rw [pseudoscalar, ofFn_prod_mul_eq S.G (fun i => (if i = j then (1 : ℂ) else -1) • S.G i) (S.G j)
    fun i => ?_, ofFn_prod_smul, prod_neg_one_ite, mul_smul_comm]
  split_ifs with h
  · subst h; rw [one_smul]
  · rw [S.G_anticomm i j h, neg_one_smul, mul_neg]

/-- `(G₁ ⋯ G_m)² = (−1)^{m(m+1)/2}` for any anticommuting square roots of `−1`. -/
theorem ofFn_prod_mul_self {m : ℕ} (G : Fin m → R) (hsq : ∀ i, G i * G i = -1)
    (ha : ∀ i j, i ≠ j → G i * G j = -(G j * G i)) :
    (List.ofFn G).prod * (List.ofFn G).prod = ((-1 : ℂ) ^ (m + 1).choose 2) • (1 : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : G 0 * (List.ofFn fun i => G i.succ).prod =
        ((-1 : ℂ) ^ m) • ((List.ofFn fun i => G i.succ).prod * G 0) := by
      rw [mul_ofFn_prod_eq (fun i => G i.succ) (fun i => (-1 : ℂ) • G i.succ) (G 0)
        fun i => by rw [ha 0 i.succ (Fin.succ_ne_zero i).symm, neg_one_smul, neg_mul],
        ofFn_prod_smul]
      simp
    simp only [List.ofFn_succ, List.prod_cons]
    have e : (m + 1 + 1).choose 2 = (m + 1) + (m + 1).choose 2 := by
      rw [Nat.choose_succ_succ']; simp
    rw [show G 0 * (List.ofFn fun i => G i.succ).prod * (G 0 * (List.ofFn fun i => G i.succ).prod) =
        G 0 * (List.ofFn fun i => G i.succ).prod * G 0 * (List.ofFn fun i => G i.succ).prod by
      simp only [mul_assoc], hc, smul_mul_assoc, smul_mul_assoc]
    simp only [mul_assoc]
    rw [← mul_assoc (G 0) (G 0), hsq, neg_one_mul, mul_neg, ih (fun i => G i.succ) (fun i => hsq _)
        (fun i j h => ha _ _ (fun h' => h (Fin.succ_injective _ h'))), smul_neg, smul_smul, e,
      pow_add, ← neg_smul]
    congr 1
    ring

/-- **`e_M² = (−1)^{m(m+1)/2}`**. -/
theorem pseudoscalar_mul_self :
    S.pseudoscalar * S.pseudoscalar = ((-1 : ℂ) ^ (m * (m + 1) / 2)) • (1 : R) := by
  rw [pseudoscalar, ofFn_prod_mul_self S.G S.G_sq S.G_anticomm, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

end Pseudoscalar

/-- Interleaving two ordered products of mutually anticommuting families:
`(a₁ ⋯ aₙ)(b₁ ⋯ bₙ) = (−1)^{n(n−1)/2} (a₁b₁) ⋯ (aₙbₙ)`, `aⱼbₖ = −bₖaⱼ` for `j ≠ k`. -/
theorem ofFn_prod_mul_ofFn_prod_interleave {n : ℕ} (a b : Fin n → R)
    (h : ∀ j k, j ≠ k → a j * b k = -(b k * a j)) :
    (List.ofFn a).prod * (List.ofFn b).prod =
      ((-1 : ℂ) ^ n.choose 2) • (List.ofFn fun j => a j * b j).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (List.ofFn fun i => a i.succ).prod * b 0 =
        ((-1 : ℂ) ^ n) • (b 0 * (List.ofFn fun i => a i.succ).prod) := by
      rw [ofFn_prod_mul_eq (fun i => a i.succ) (fun i => (-1 : ℂ) • a i.succ) (b 0)
        fun i => by rw [h i.succ 0 (Fin.succ_ne_zero i), neg_one_smul, mul_neg],
        ofFn_prod_smul]
      simp
    simp only [List.ofFn_succ, List.prod_cons]
    rw [show a 0 * (List.ofFn fun i => a i.succ).prod * (b 0 * (List.ofFn fun i => b i.succ).prod) =
        a 0 * ((List.ofFn fun i => a i.succ).prod * b 0) * (List.ofFn fun i => b i.succ).prod by
      simp only [mul_assoc], hc, mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc (a 0 * b 0),
      ih (fun i => a i.succ) (fun i => b i.succ) fun j k hjk => h _ _ (fun h' => hjk (Fin.succ_injective _ h')),
      mul_smul_comm, smul_smul, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]

section Witt

variable {n : ℕ} (S : CliffordGens R (n + n))

private theorem G_castAdd_mul_G_natAdd (j : Fin n) :
    S.G (Fin.castAdd n j) * S.G (Fin.natAdd n j) =
      Complex.I • ((S.witt j - S.wittDagger j) * (S.witt j + S.wittDagger j)) := by
  rw [S.G_castAdd_eq, S.G_natAdd_eq, mul_smul_comm]

/-- `(𝔣ⱼ − 𝔣ⱼ†)(𝔣ⱼ + 𝔣ⱼ†) = 𝔣ⱼ𝔣ⱼ† − 𝔣ⱼ†𝔣ⱼ = 2 𝔣ⱼ ∧ 𝔣ⱼ†`. -/
private theorem witt_sub_mul_witt_add (j : Fin n) :
    (S.witt j - S.wittDagger j) * (S.witt j + S.wittDagger j) =
        S.witt j * S.wittDagger j - S.wittDagger j * S.witt j ∧
      S.witt j * S.wittDagger j - S.wittDagger j * S.witt j =
        (2 : ℂ) • wedgeProd (S.witt j) (S.wittDagger j) := by
  have h1 := S.witt_anticomm j j
  have h2 := S.wittDagger_anticomm j j
  rw [← two_smul ℂ] at h1 h2
  have h1' : S.witt j * S.witt j = 0 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have h2' : S.wittDagger j * S.wittDagger j = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨?_, ?_⟩
  · rw [sub_mul, mul_add, mul_add, h1', h2']; abel
  · rw [wedgeProd, smul_smul]; norm_num

/-- **[BDeSS11, §6]**: `e_M = ∏ⱼ (𝔣ⱼ − 𝔣ⱼ†) ∏ⱼ i(𝔣ⱼ + 𝔣ⱼ†) = iⁿ (−1)^{n(n−1)/2} ∏ⱼ (𝔣ⱼ − 𝔣ⱼ†)(𝔣ⱼ + 𝔣ⱼ†)
`= iⁿ (−1)^{n(n−1)/2} ∏ⱼ (𝔣ⱼ𝔣ⱼ† − 𝔣ⱼ†𝔣ⱼ) = 2ⁿ iⁿ (−1)^{n(n−1)/2} ∏ⱼ 𝔣ⱼ ∧ 𝔣ⱼ†`. -/
theorem pseudoscalar_eq_witt :
    S.pseudoscalar = (List.ofFn fun j => S.witt j - S.wittDagger j).prod *
        (List.ofFn fun j => Complex.I • (S.witt j + S.wittDagger j)).prod ∧
      S.pseudoscalar = (Complex.I ^ n * (-1) ^ (n * (n - 1) / 2)) •
        (List.ofFn fun j => (S.witt j - S.wittDagger j) * (S.witt j + S.wittDagger j)).prod ∧
      S.pseudoscalar = (Complex.I ^ n * (-1) ^ (n * (n - 1) / 2)) •
        (List.ofFn fun j => S.witt j * S.wittDagger j - S.wittDagger j * S.witt j).prod ∧
      S.pseudoscalar = (2 ^ n * Complex.I ^ n * (-1) ^ (n * (n - 1) / 2)) •
        (List.ofFn fun j => wedgeProd (S.witt j) (S.wittDagger j)).prod := by
  have hs : S.pseudoscalar = (List.ofFn fun j => S.G (Fin.castAdd n j)).prod *
      (List.ofFn fun j => S.G (Fin.natAdd n j)).prod := by
    rw [pseudoscalar, List.ofFn_add, List.prod_append]; rfl
  have h0 : S.pseudoscalar = (List.ofFn fun j => S.witt j - S.wittDagger j).prod *
      (List.ofFn fun j => Complex.I • (S.witt j + S.wittDagger j)).prod := by
    rw [hs]; simp only [S.G_castAdd_eq, S.G_natAdd_eq]
  have h1 : S.pseudoscalar = (Complex.I ^ n * (-1) ^ (n * (n - 1) / 2)) •
      (List.ofFn fun j => (S.witt j - S.wittDagger j) * (S.witt j + S.wittDagger j)).prod := by
    rw [hs, ofFn_prod_mul_ofFn_prod_interleave _ _ fun j k h => S.G_anticomm _ _ (castAdd_ne_natAdd j k)]
    simp only [G_castAdd_mul_G_natAdd, ofFn_prod_smul, prod_const, card_univ, Fintype.card_fin,
      smul_smul, Nat.choose_two_right, mul_comm]
  have h2 : (List.ofFn fun j => (S.witt j - S.wittDagger j) * (S.witt j + S.wittDagger j)).prod =
      (List.ofFn fun j => S.witt j * S.wittDagger j - S.wittDagger j * S.witt j).prod := by
    simp only [fun j => (S.witt_sub_mul_witt_add j).1]
  refine ⟨h0, h1, h2 ▸ h1, ?_⟩
  rw [h1, h2]
  simp only [fun j => (S.witt_sub_mul_witt_add j).2, ofFn_prod_smul, prod_const, card_univ,
    Fintype.card_fin, smul_smul]
  congr 1
  ring

end Witt

/-! ## The vector and the twisted vector ([BDeSS11, Lemma 2.1]) -/

section Twisted

variable {n : ℕ} (S : CliffordGens R (n + n))

/-- **[BDeSS11, Lemma 2.1]**, `X = ∑ (xⱼ eⱼ + yⱼ e_{n+j})`, `X| = ∑ (yⱼ eⱼ − xⱼ e_{n+j})`:
(i) `X • X| = 0`; (ii) `X ∧ X| = ∑_{j≠k} xⱼyₖ(eⱼeₖ − e_{n+k}e_{n+j}) − ∑_{j,k} eⱼe_{n+k}(xⱼxₖ + yⱼyₖ)`;
(iii) `X| ∧ X = ∑_{j≠k} xⱼyₖ(eₖeⱼ − e_{n+j}e_{n+k}) − ∑_{j,k} e_{n+k}eⱼ(xⱼxₖ + yⱼyₖ)`;
(iv) `X X| + X| X = X ∧ X| + X| ∧ X = 0`. -/
theorem lemma_2_1 (x y : Fin n → ℂ) :
    dotProd (S.vecG (Fin.append x y)) (S.vecG (Fin.append y (-x))) = 0 ∧
      wedgeProd (S.vecG (Fin.append x y)) (S.vecG (Fin.append y (-x))) =
        ∑ j, ∑ k, (if j = k then 0 else (x j * y k) •
          (S.G (Fin.castAdd n j) * S.G (Fin.castAdd n k) - S.G (Fin.natAdd n k) * S.G (Fin.natAdd n j))) -
        ∑ j, ∑ k, (x j * x k + y j * y k) • (S.G (Fin.castAdd n j) * S.G (Fin.natAdd n k)) ∧
      wedgeProd (S.vecG (Fin.append y (-x))) (S.vecG (Fin.append x y)) =
        ∑ j, ∑ k, (if j = k then 0 else (x j * y k) •
          (S.G (Fin.castAdd n k) * S.G (Fin.castAdd n j) - S.G (Fin.natAdd n j) * S.G (Fin.natAdd n k))) -
        ∑ j, ∑ k, (x j * x k + y j * y k) • (S.G (Fin.natAdd n k) * S.G (Fin.castAdd n j)) ∧
      (S.vecG (Fin.append x y) * S.vecG (Fin.append y (-x)) +
          S.vecG (Fin.append y (-x)) * S.vecG (Fin.append x y) = 0 ∧
        wedgeProd (S.vecG (Fin.append x y)) (S.vecG (Fin.append y (-x))) +
          wedgeProd (S.vecG (Fin.append y (-x))) (S.vecG (Fin.append x y)) = 0) := by
  set X := S.vecG (Fin.append x y)
  set Y := S.vecG (Fin.append y (-x))
  have hac : X * Y + Y * X = 0 := by
    rw [S.vecG_anticomm, sum_append_mul_append]
    simp [mul_comm]
  have hw : wedgeProd X Y = X * Y := by
    rw [wedgeProd, show Y * X = -(X * Y) from eq_neg_of_add_eq_zero_right hac, sub_neg_eq_add,
      ← two_smul ℂ, smul_smul]; norm_num
  have e : ∀ a b : Fin (n + n), a ≠ b → S.G a * S.G b = -(S.G b * S.G a) := S.G_anticomm
  have hXY : X * Y = ∑ j, ∑ k, ((x j * y k) • (S.G (Fin.castAdd n j) * S.G (Fin.castAdd n k)) +
      (x j * -x k) • (S.G (Fin.castAdd n j) * S.G (Fin.natAdd n k)) +
      (y j * y k) • (S.G (Fin.natAdd n j) * S.G (Fin.castAdd n k)) +
      (y j * -x k) • (S.G (Fin.natAdd n j) * S.G (Fin.natAdd n k))) := by
    simp only [X, Y, vecG_append, add_mul, mul_add, sum_mul_sum, smul_mul_smul_comm, Pi.neg_apply,
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    abel
  have main : wedgeProd X Y = ∑ j, ∑ k, (if j = k then 0 else (x j * y k) •
      (S.G (Fin.castAdd n j) * S.G (Fin.castAdd n k) - S.G (Fin.natAdd n k) * S.G (Fin.natAdd n j))) -
      ∑ j, ∑ k, (x j * x k + y j * y k) • (S.G (Fin.castAdd n j) * S.G (Fin.natAdd n k)) := by
    rw [hw, hXY, ← sub_eq_zero, ← sum_sub_distrib, ← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    refine sum_sum_eq_zero_of_antisymm _ (fun j => ?_) fun j k hjk => ?_
    · simp only [↓reduceIte, S.G_sq, e _ _ (natAdd_ne_castAdd j j)]
      module
    · simp only [hjk, Ne.symm hjk, ↓reduceIte, e (Fin.natAdd n k) (Fin.castAdd n j)
        (natAdd_ne_castAdd k j), e (Fin.castAdd n k) (Fin.castAdd n j)
        (fun h => hjk ((castAdd_eq_castAdd_iff k j).1 h).symm), e (Fin.natAdd n k) (Fin.natAdd n j)
        (fun h => hjk ((Fin.natAdd_inj n).1 h).symm), e (Fin.natAdd n j) (Fin.castAdd n k)
        (natAdd_ne_castAdd j k)]
      module
  refine ⟨?_, main, ?_, hac, by rw [wedgeProd_comm X Y, neg_add_cancel]⟩
  · rw [dotProd, hac, smul_zero]
  · rw [wedgeProd_comm, main]
    simp only [← sum_sub_distrib, ← sum_neg_distrib, neg_sub]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, e _ _ (castAdd_ne_natAdd j j)]
      module
    · simp only [hjk, ↓reduceIte, e (Fin.castAdd n j) (Fin.natAdd n k) (castAdd_ne_natAdd j k),
        e (Fin.castAdd n j) (Fin.castAdd n k) (fun h => hjk ((castAdd_eq_castAdd_iff j k).1 h)),
        e (Fin.natAdd n k) (Fin.natAdd n j) (fun h => hjk ((Fin.natAdd_inj n).1 h).symm)]
      module

end Twisted

/-! ## `m = 4` -/

section Four

variable (S : CliffordGens R (2 + 2))

omit [Algebra ℂ R] in
private theorem pseudoscalar_four : S.pseudoscalar = S.G 0 * S.G 1 * S.G 2 * S.G 3 := by
  simp [pseudoscalar, List.ofFn_succ, mul_assoc]

/-- **[BDeSS11, §6]**, `m = 4`: `−e_M e₁ = −e₂e₃e₄`, `−e_M e₂ = e₁e₃e₄`, `−e_M e₃ = −e₁e₂e₄`,
`−e_M e₄ = e₁e₂e₃`. -/
theorem neg_pseudoscalar_mul_G_four :
    -(S.pseudoscalar * S.G 0) = -(S.G 1 * S.G 2 * S.G 3) ∧
      -(S.pseudoscalar * S.G 1) = S.G 0 * S.G 2 * S.G 3 ∧
      -(S.pseudoscalar * S.G 2) = -(S.G 0 * S.G 1 * S.G 3) ∧
      -(S.pseudoscalar * S.G 3) = S.G 0 * S.G 1 * S.G 2 := by
  have a : ∀ i j : Fin (2 + 2), i ≠ j → S.G i * S.G j = -(S.G j * S.G i) := S.G_anticomm
  have s := S.G_sq
  have key : ∀ j, -(S.pseudoscalar * S.G j) = S.G j * (S.G 0 * S.G 1 * S.G 2 * S.G 3) := fun j => by
    rw [S.pseudoscalar_mul_G, pseudoscalar_four]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key]; simp only [← mul_assoc, s, neg_mul, one_mul]
  · rw [key]
    simp only [← mul_assoc]
    rw [a 1 0 (by decide), neg_mul, neg_mul, neg_mul, mul_assoc (S.G 0), s]
    simp only [mul_neg, mul_one, neg_mul, neg_neg]
  · rw [key]
    simp only [← mul_assoc]
    rw [a 2 0 (by decide), neg_mul, neg_mul, neg_mul, mul_assoc (S.G 0), a 2 1 (by decide)]
    simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc]
    rw [mul_assoc (S.G 0 * S.G 1), s]
    simp only [mul_neg, mul_one, neg_mul]
  · rw [key]
    simp only [← mul_assoc]
    rw [a 3 0 (by decide), neg_mul, neg_mul, neg_mul, mul_assoc (S.G 0), a 3 1 (by decide)]
    simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc]
    rw [mul_assoc (S.G 0 * S.G 1), a 3 2 (by decide)]
    simp only [mul_neg, neg_mul, ← mul_assoc]
    rw [mul_assoc (S.G 0 * S.G 1 * S.G 2), s]
    simp only [mul_neg, mul_one, neg_neg]

/-- `𝔣ⱼ ∧ 𝔣ⱼ† = −(i/2) eⱼ e_{n+j}` for `m = 4`. -/
private theorem wedgeProd_witt_wittDagger_four (j : Fin 2) :
    wedgeProd (S.witt j) (S.wittDagger j) =
      (-(Complex.I / 2)) • (S.G (Fin.castAdd 2 j) * S.G (Fin.natAdd 2 j)) :=
  (S.wedgeProd_witt_wittDagger_self j).2

/-- **[BDeSS11, §6]**, `m = 4`: `−e_M 𝔣₁ = −2 𝔣₁ ∧ 𝔣₂ ∧ 𝔣₂†`, `−e_M 𝔣₂ = −2 𝔣₁ ∧ 𝔣₁† ∧ 𝔣₂`,
`−e_M 𝔣₁† = 2 𝔣₁† ∧ 𝔣₂ ∧ 𝔣₂†`, `−e_M 𝔣₂† = 2 𝔣₁ ∧ 𝔣₁† ∧ 𝔣₂†`, the wedge of a vector and a
bivector of disjoint indices being their product. -/
theorem neg_pseudoscalar_mul_witt_four :
    -(S.pseudoscalar * S.witt 0) = (-2 : ℂ) • (S.witt 0 * wedgeProd (S.witt 1) (S.wittDagger 1)) ∧
      -(S.pseudoscalar * S.witt 1) =
        (-2 : ℂ) • (wedgeProd (S.witt 0) (S.wittDagger 0) * S.witt 1) ∧
      -(S.pseudoscalar * S.wittDagger 0) =
        (2 : ℂ) • (S.wittDagger 0 * wedgeProd (S.witt 1) (S.wittDagger 1)) ∧
      -(S.pseudoscalar * S.wittDagger 1) =
        (2 : ℂ) • (wedgeProd (S.witt 0) (S.wittDagger 0) * S.wittDagger 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := S.neg_pseudoscalar_mul_G_four
  have p0 : S.pseudoscalar * S.G 0 = S.G 1 * (S.G 2 * S.G 3) := by
    rw [← neg_neg (S.pseudoscalar * S.G 0), h0, neg_neg, mul_assoc]
  have p1 : S.pseudoscalar * S.G 1 = -(S.G 0 * (S.G 2 * S.G 3)) := by
    rw [← neg_neg (S.pseudoscalar * S.G 1), h1, mul_assoc]
  have p2 : S.pseudoscalar * S.G 2 = S.G 0 * (S.G 1 * S.G 3) := by
    rw [← neg_neg (S.pseudoscalar * S.G 2), h2, neg_neg, mul_assoc]
  have p3 : S.pseudoscalar * S.G 3 = -(S.G 0 * (S.G 1 * S.G 2)) := by
    rw [← neg_neg (S.pseudoscalar * S.G 3), h3, mul_assoc]
  have a : ∀ i j : Fin (2 + 2), i ≠ j → S.G i * S.G j = -(S.G j * S.G i) := S.G_anticomm
  have r1 : S.G 2 * (S.G 1 * S.G 3) = -(S.G 1 * (S.G 2 * S.G 3)) := by
    rw [← mul_assoc, a 2 1 (by decide), neg_mul, mul_assoc]
  have r2 : S.G 0 * (S.G 2 * S.G 1) = -(S.G 0 * (S.G 1 * S.G 2)) := by
    rw [a 2 1 (by decide), mul_neg]
  have w0 := S.wedgeProd_witt_wittDagger_four 0
  have w1 := S.wedgeProd_witt_wittDagger_four 1
  have e0 := S.witt_eq 0
  have e1 := S.witt_eq 1
  have d0 := S.wittDagger_eq 0
  have d1 := S.wittDagger_eq 1
  simp only [show Fin.castAdd 2 (0 : Fin 2) = 0 from rfl, show Fin.natAdd 2 (0 : Fin 2) = 2 from rfl,
    show Fin.castAdd 2 (1 : Fin 2) = 1 from rfl, show Fin.natAdd 2 (1 : Fin 2) = 3 from rfl]
    at e0 e1 d0 d1 w0 w1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [w0, w1]
    simp only [e0, e1, d0, d1, mul_sub, mul_add, sub_mul, add_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc, p0, p1, p2, p3, r1, r2, neg_mul, mul_neg, smul_neg, smul_sub,
      smul_add, neg_sub, neg_add, neg_neg, smul_smul]
    herm_scalars

/-- **[BDeSS11, §6]**, `m = 4`, as printed: `−e_M 𝔣₂† = 2 𝔣₁ ∧ 𝔣₂ ∧ 𝔣₂†` is `e_M 𝔣₁`, so it forces
`𝔣₁ + 𝔣₂† = 0`, impossible as `𝔣₁𝔣₁† + 𝔣₁†𝔣₁ = 1` when `1 ≠ 0`. -/
theorem neg_pseudoscalar_mul_wittDagger_one_ne [Nontrivial R] :
    -(S.pseudoscalar * S.wittDagger 1) ≠
      (2 : ℂ) • (S.witt 0 * wedgeProd (S.witt 1) (S.wittDagger 1)) := by
  intro h
  rw [show (2 : ℂ) • (S.witt 0 * wedgeProd (S.witt 1) (S.wittDagger 1)) =
      S.pseudoscalar * S.witt 0 by
    rw [← neg_neg (S.pseudoscalar * S.witt 0), (S.neg_pseudoscalar_mul_witt_four).1, neg_smul,
      neg_neg]] at h
  have h' : S.pseudoscalar * (S.witt 0 + S.wittDagger 1) = 0 := by
    rw [mul_add, ← h]; abel
  have hsq := S.pseudoscalar_mul_self
  have hu : S.witt 0 + S.wittDagger 1 = 0 := by
    have := congrArg (S.pseudoscalar * ·) h'
    simp only [mul_zero, ← mul_assoc, hsq, smul_mul_assoc, one_mul] at this
    exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))
  have h1 := S.witt_mul_wittDagger_add 0 0
  have h2 := S.wittDagger_anticomm 0 1
  simp only [↓reduceIte] at h1
  have : S.witt 0 = -S.wittDagger 1 := eq_neg_of_add_eq_zero_left hu
  rw [this, neg_mul, mul_neg, ← neg_add, add_comm, h2, neg_zero] at h1
  exact zero_ne_one h1

end Four

end CliffordGens

end ClassicalAnalysis

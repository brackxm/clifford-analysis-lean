/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Anticommuting square roots of `−1` and their Witt basis

In a complex algebra `R`, elements `Gₐ` (`a < m`) with `Gₐ² = −1` and `GₐG_b = −G_bGₐ` for `a ≠ b`
(`CliffordGens`), the generators of a Clifford algebra of signature `(0, m)` or their left
multiplications, give:

* `vecG u = ∑ₐ uₐ Gₐ` for complex `u`, with `u v + v u = −2 ∑ₐ uₐ vₐ` (`vecG_anticomm`);
* for `m = n + n`, the Witt elements `𝔣ⱼ = ½(Gⱼ − i G_{n+j})`, `𝔣ⱼ† = −½(Gⱼ + i G_{n+j})`
  [BDeSS08b, §2.2] (`witt`, `wittDagger`), with the Grassmann identities `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0`,
  `𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ† = 0` and the duality identity `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ` (`witt_anticomm`,
  `wittDagger_anticomm`, `witt_mul_wittDagger_add`), and `Gⱼ = 𝔣ⱼ − 𝔣ⱼ†`,
  `G_{n+j} = i(𝔣ⱼ + 𝔣ⱼ†)` (`G_castAdd_eq`, `G_natAdd_eq`).

Clifford-free: the generators are any anticommuting square roots of `−1`; they are realized by the
`Gᵢ` of a Dirac–Weyl system (`DiracWeylSystem.gens`) and by the vectors of `ℂ ⊗ Cl_{0,n+n}`. See the
reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-- `[ab, x] = a{b, x} − {a, x}b`. -/
theorem mul_mul_sub_eq_anticomm {R : Type*} [Ring R] (a b x : R) :
    a * b * x - x * (a * b) = a * (b * x + x * b) - (a * x + x * a) * b := by
  noncomm_ring

/-- Closes an equality of `ℂ`-linear combinations whose coefficients agree once `i² = −1`. -/
macro (name := hermScalars) "herm_scalars" : tactic =>
  `(tactic| (match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)))


/-- **The sum of an anticommuting family squares to zero**: `(∑ⱼ yⱼ)² = 0` when
`yⱼyₖ + yₖyⱼ = 0` for all `j`, `k`. -/
theorem sum_mul_self_eq_zero_of_anticomm {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    {y : Fin n → R} (h : ∀ j k, y j * y k + y k * y j = 0) : (∑ j, y j) * (∑ j, y j) = 0 := by
  have e : (∑ j, y j) * (∑ j, y j) + (∑ j, y j) * (∑ j, y j) = 0 := by
    conv_lhs => arg 2; rw [sum_mul_sum, sum_comm]
    rw [sum_mul_sum, ← sum_add_distrib]
    exact sum_eq_zero fun j _ => by rw [← sum_add_distrib]; exact sum_eq_zero fun k _ => h j k
  have h2 : (2 : ℂ) • ((∑ j, y j) * (∑ j, y j)) = 0 := by rw [two_smul]; exact e
  simpa using h2

/-- **Anticommuting square roots of `−1`** in a ring. -/
structure CliffordGens (R : Type*) [Ring R] (m : ℕ) where
  /-- The generators. -/
  G : Fin m → R
  G_sq : ∀ i, G i * G i = -1
  G_anticomm : ∀ i j, i ≠ j → G i * G j = -(G j * G i)

namespace CliffordGens

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (S : CliffordGens R m)

/-! ## Complex combinations of the generators -/

/-- The vector `∑ₐ uₐ Gₐ` of complex coefficients `u`. -/
def vecG (u : Fin m → ℂ) : R := ∑ a, u a • S.G a

/-- **`u v + v u = −2 ∑ₐ uₐ vₐ`** for complex combinations of the generators. -/
theorem vecG_anticomm (u v : Fin m → ℂ) :
    S.vecG u * S.vecG v + S.vecG v * S.vecG u = (-(2 * ∑ a, u a * v a)) • (1 : R) := by
  have hG : ∀ a b, S.G a * S.G b + S.G b * S.G a = if a = b then (-2 : ℂ) • (1 : R) else 0 := by
    intro a b
    split_ifs with h
    · subst h
      rw [S.G_sq]
      module
    · rw [S.G_anticomm a b h]
      abel
  calc S.vecG u * S.vecG v + S.vecG v * S.vecG u
      = ∑ a, ∑ b, (u a * v b) • (S.G a * S.G b + S.G b * S.G a) := by
        simp only [vecG, sum_mul, mul_sum, smul_mul_smul_comm, smul_add, sum_add_distrib]
        conv_lhs => arg 1; rw [sum_comm]
        simp only [mul_comm]
    _ = (-(2 * ∑ a, u a * v a)) • (1 : R) := by
        simp_rw [hG, smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true, smul_smul, ← sum_smul]
        congr 1
        rw [mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun a _ => by ring

private theorem vecG_mul_self (u : Fin m → ℂ) : S.vecG u * S.vecG u = (-∑ a, u a * u a) • (1 : R) := by
  have h := S.vecG_anticomm u u
  rw [← two_smul ℂ (S.vecG u * S.vecG u)] at h
  have h2 : (2 : ℂ) • (S.vecG u * S.vecG u) = (2 : ℂ) • ((-∑ a, u a * u a) • (1 : R)) := by
    rw [h, smul_smul]
    congr 1
    ring
  exact smul_right_injective R (two_ne_zero) h2


section Witt

variable {n : ℕ} (S : CliffordGens R (n + n))

omit [Algebra ℂ R] in
theorem castAdd_ne_natAdd (j k : Fin n) : Fin.castAdd n j ≠ Fin.natAdd n k := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

omit [Algebra ℂ R] in
theorem castAdd_eq_castAdd_iff (j k : Fin n) : Fin.castAdd n j = Fin.castAdd n k ↔ j = k :=
  ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩

/-- The pairing `∑ₐ uₐ vₐ` of two vectors `(u, u')`, `(v, v')` of `ℂ^{n+n}`. -/
theorem sum_append_mul_append (u u' v v' : Fin n → ℂ) :
    ∑ a, Fin.append u u' a * Fin.append v v' a = ∑ j, u j * v j + ∑ j, u' j * v' j := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem sum_single_mul_single (j k : Fin n) (c d : ℂ) :
    ∑ i, Pi.single (M := fun _ => ℂ) j c i * Pi.single (M := fun _ => ℂ) k d i =
      if j = k then c * d else 0 := by
  by_cases h : j = k
  · subst h
    simp [Pi.single_apply]
  · simp [Pi.single_apply, h, ite_mul]
    intro hk
    exact absurd hk.symm h

omit [Algebra ℂ R] in
theorem natAdd_ne_castAdd (j k : Fin n) : Fin.natAdd n j ≠ Fin.castAdd n k :=
  fun h => castAdd_ne_natAdd k j h.symm


/-- The coefficients of `𝔣ⱼ = ½(eⱼ − i e_{n+j})`. -/
def wittCoeff (j : Fin n) : Fin (n + n) → ℂ :=
  Fin.append (Pi.single j (1 / 2)) (Pi.single j (-(Complex.I / 2)))

/-- The coefficients of `𝔣ⱼ† = −½(eⱼ + i e_{n+j})`. -/
def wittDaggerCoeff (j : Fin n) : Fin (n + n) → ℂ :=
  Fin.append (Pi.single j (-(1 / 2))) (Pi.single j (-(Complex.I / 2)))

/-- **The Witt element `𝔣ⱼ = ½(eⱼ − i e_{n+j})`**. -/
def witt (j : Fin n) : R := S.vecG (wittCoeff j)

/-- **The Witt element `𝔣ⱼ† = −½(eⱼ + i e_{n+j})`**. -/
def wittDagger (j : Fin n) : R := S.vecG (wittDaggerCoeff j)

theorem vecG_append (u u' : Fin n → ℂ) :
    S.vecG (Fin.append u u') =
      ∑ j, u j • S.G (Fin.castAdd n j) + ∑ j, u' j • S.G (Fin.natAdd n j) := by
  rw [vecG, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem witt_eq (j : Fin n) :
    S.witt j = (1 / 2 : ℂ) • (S.G (Fin.castAdd n j) - Complex.I • S.G (Fin.natAdd n j)) := by
  rw [witt, wittCoeff, vecG_append]
  simp only [Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  module

theorem wittDagger_eq (j : Fin n) :
    S.wittDagger j = -((1 / 2 : ℂ) • (S.G (Fin.castAdd n j) + Complex.I • S.G (Fin.natAdd n j))) := by
  rw [wittDagger, wittDaggerCoeff, vecG_append]
  simp only [Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  module

/-- **The Grassmann identity** `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0`. -/
theorem witt_anticomm (j k : Fin n) : S.witt j * S.witt k + S.witt k * S.witt j = 0 := by
  rw [witt, witt, vecG_anticomm, wittCoeff, wittCoeff, sum_append_mul_append,
    sum_single_mul_single, sum_single_mul_single]
  split_ifs
  · ring_nf
    rw [Complex.I_sq]
    simp
  · simp

/-- **The Grassmann identity** `𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ† = 0`. -/
theorem wittDagger_anticomm (j k : Fin n) :
    S.wittDagger j * S.wittDagger k + S.wittDagger k * S.wittDagger j = 0 := by
  rw [wittDagger, wittDagger, vecG_anticomm, wittDaggerCoeff, wittDaggerCoeff,
    sum_append_mul_append, sum_single_mul_single, sum_single_mul_single]
  split_ifs
  · ring_nf
    rw [Complex.I_sq]
    simp
  · simp

/-- **The duality identity** `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem witt_mul_wittDagger_add (j k : Fin n) :
    S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 := by
  rw [witt, wittDagger, vecG_anticomm, wittCoeff, wittDaggerCoeff, sum_append_mul_append,
    sum_single_mul_single, sum_single_mul_single]
  split_ifs
  · ring_nf
    rw [Complex.I_sq]
    norm_num
  · simp

theorem witt_mul_self (j : Fin n) : S.witt j * S.witt j = 0 := by
  have h := S.witt_anticomm j j
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

theorem wittDagger_mul_self (j : Fin n) : S.wittDagger j * S.wittDagger j = 0 := by
  have h := S.wittDagger_anticomm j j
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

theorem witt_mul_witt (j k : Fin n) : S.witt j * S.witt k = -(S.witt k * S.witt j) :=
  eq_neg_of_add_eq_zero_left (S.witt_anticomm j k)

theorem wittDagger_mul_wittDagger (j k : Fin n) :
    S.wittDagger j * S.wittDagger k = -(S.wittDagger k * S.wittDagger j) :=
  eq_neg_of_add_eq_zero_left (S.wittDagger_anticomm j k)

theorem wittDagger_mul_witt (j k : Fin n) :
    S.wittDagger k * S.witt j = (if j = k then 1 else 0) - S.witt j * S.wittDagger k := by
  rw [← S.witt_mul_wittDagger_add j k]
  abel

/-- `eⱼ = 𝔣ⱼ − 𝔣ⱼ†`. -/
theorem G_castAdd_eq (j : Fin n) : S.G (Fin.castAdd n j) = S.witt j - S.wittDagger j := by
  rw [witt_eq, wittDagger_eq]
  module

/-- `e_{n+j} = i(𝔣ⱼ + 𝔣ⱼ†)`. -/
theorem G_natAdd_eq (j : Fin n) :
    S.G (Fin.natAdd n j) = Complex.I • (S.witt j + S.wittDagger j) := by
  rw [witt_eq, wittDagger_eq]
  simp only [smul_sub, smul_add, smul_neg, smul_smul]
  ring_nf
  rw [Complex.I_sq]
  module


/-! ### Dot and wedge products of the Witt elements [BDeSS08b, Lemmas 1–2] -/

omit S in
/-- The dot product `a · b = ½(ab + ba)` of two vectors, the `[a b]₀` of [BDeSS08b, §2.2]. -/
def dotProd (a b : R) : R := (1 / 2 : ℂ) • (a * b + b * a)

omit S in
/-- The wedge product `a ∧ b = ½(ab − ba)` of two vectors, the `[a b]₂` of [BDeSS08b, §2.2]. -/
def wedgeProd (a b : R) : R := (1 / 2 : ℂ) • (a * b - b * a)

theorem dotProd_witt_witt (j k : Fin n) : dotProd (S.witt j) (S.witt k) = 0 := by
  rw [dotProd, S.witt_anticomm, smul_zero]

theorem dotProd_wittDagger_wittDagger (j k : Fin n) :
    dotProd (S.wittDagger j) (S.wittDagger k) = 0 := by
  rw [dotProd, S.wittDagger_anticomm, smul_zero]

theorem dotProd_witt_wittDagger (j k : Fin n) :
    dotProd (S.witt j) (S.wittDagger k) = (if j = k then (1 / 2 : ℂ) else 0) • (1 : R) := by
  rw [dotProd, S.witt_mul_wittDagger_add]
  split_ifs <;> simp

theorem dotProd_wittDagger_witt (j k : Fin n) :
    dotProd (S.wittDagger k) (S.witt j) = (if j = k then (1 / 2 : ℂ) else 0) • (1 : R) := by
  rw [dotProd, add_comm, S.witt_mul_wittDagger_add]
  split_ifs <;> simp

theorem wedgeProd_comm (a b : R) : wedgeProd a b = -wedgeProd b a := by
  rw [wedgeProd, wedgeProd, ← smul_neg, neg_sub]

theorem wedgeProd_witt_witt (j k : Fin n) : wedgeProd (S.witt j) (S.witt k) = S.witt j * S.witt k := by
  rw [wedgeProd, S.witt_mul_witt k j]
  module

theorem wedgeProd_wittDagger_wittDagger (j k : Fin n) :
    wedgeProd (S.wittDagger j) (S.wittDagger k) = S.wittDagger j * S.wittDagger k := by
  rw [wedgeProd, S.wittDagger_mul_wittDagger k j]
  module

theorem wedgeProd_witt_wittDagger_of_ne {j k : Fin n} (h : j ≠ k) :
    wedgeProd (S.witt j) (S.wittDagger k) = S.witt j * S.wittDagger k := by
  have h2 := S.witt_mul_wittDagger_add j k
  simp only [h, ↓reduceIte] at h2
  rw [wedgeProd, eq_neg_of_add_eq_zero_right h2]
  module

end Witt

end CliffordGens

end ClassicalAnalysis

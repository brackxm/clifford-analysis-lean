/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianDiracWeyl

/-!
# The Dirac operators as generalized gradients

[BBDeSESS07c, §3]: for anticommuting square roots `Gₐ` of `−1` in a complex algebra `R`
(`CliffordGens R m`), an element `v = ∑ₐ eₐ ⊗ σₐ` of `ℂᵐ ⊗ R` is the tuple `(σₐ)`. The tuples
`V₁ = {(Gₐ τ)ₐ}` (`gradV1`) and `V₂ = {σ : ∑ₐ Gₐ σₐ = 0}` (`gradV2`) split every tuple
(`existsUnique_add_gradV1_gradV2`): the projection on `V₁` along `V₂` is
`π₁[σ]_γ = G_γ (−(1/m) ∑ₐ Gₐ σₐ)` (`gradProj`; `gradProj_of_mem_gradV1`,
`gradProj_eq_zero_iff`, `sub_gradProj_mem_gradV2`), from `∑ₐ Gₐ Gₐ τ = −m τ`, and
`φ : (Gₐ τ)ₐ ↦ τ` is well defined (`eq_of_forall_G_mul_eq`). For a Dirac–Weyl system the gradient
is the tuple `∇ = (∂ₐ)ₐ` and `π₁[∇]_γ = G_γ (−(1/m) ∂_X)` (`DiracWeylSystem.gradProj_D`): `∂_X` is
the generalized gradient of Stein and Weiss.

For `m = n + n` the complex structure `J`, `J eⱼ = −e_{n+j}`, `J e_{n+j} = eⱼ`, acts on the first
factor (`tupleJ`), and `π^± = ½(1 ± iJ)` (`plusProj`, `minusProj`) are complementary projections with
`π⁺[σ] = ∑ⱼ 𝔣ⱼ ⊗ (σⱼ + iσ_{n+j})` and `π⁻[σ] = ∑ⱼ 𝔣ⱼᶜ ⊗ (σⱼ − iσ_{n+j})`, `𝔣ⱼᶜ = ½(eⱼ + i e_{n+j})
= −𝔣ⱼ†` (`plusProj_eq_wittTuple`, `minusProj_eq_wittConjTuple`). Then `φ ∘ π₁` sends them to
`−(1/2n) ∑ⱼ 𝔣ⱼ(σⱼ + iσ_{n+j})` and `−(1/2n) ∑ⱼ 𝔣ⱼᶜ(σⱼ − iσ_{n+j})`, elements of `V₁^±`
(`gradProj_plusProj`, `gradProj_minusProj`, `gradProj_plusProj_mem`, `gradProj_minusProj_mem`), and
for the gradient `π⁺[∇] = 2 ∑ⱼ 𝔣ⱼ ⊗ ∂_{z̄ⱼ}`, `π⁻[∇] = 2 ∑ⱼ 𝔣ⱼᶜ ⊗ ∂_{zⱼ}`, with
`φ ∘ π₁` giving `−(1/2n) 2 ∂_z†` and `−(1/2n)(−2 ∂_z)` (`DiracWeylSystem.gradProj_plusProj_D`,
`DiracWeylSystem.gradProj_minusProj_D`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace CliffordGens

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (S : CliffordGens R m)

/-! ## `V₁`, `V₂` and the projection `π₁` -/

/-- **`V₁ = {∑ₐ eₐ ⊗ eₐ τ}`**, as tuples. -/
def gradV1 : Set (Fin m → R) := {σ | ∃ τ, ∀ a, σ a = S.G a * τ}

/-- **`V₂ = {∑ₐ eₐ ⊗ σₐ : ∑ₐ eₐ σₐ = 0}`**, as tuples. -/
def gradV2 : Set (Fin m → R) := {σ | ∑ a, S.G a * σ a = 0}

/-- **`π₁[∑ₐ eₐ ⊗ σₐ] = −(1/m) ∑_γ e_γ ⊗ e_γ (∑ₐ eₐ σₐ)`**. -/
def gradProj (σ : Fin m → R) : Fin m → R :=
  fun γ => S.G γ * ((-(1 / (m : ℂ))) • ∑ a, S.G a * σ a)

/-- `∑ₐ eₐ eₐ τ = −m τ`. -/
private theorem sum_G_mul_G_mul (τ : R) : ∑ a, S.G a * (S.G a * τ) = (-(m : ℂ)) • τ := by
  simp only [← mul_assoc, S.G_sq, neg_one_mul, sum_neg_distrib, sum_const, card_univ,
    Fintype.card_fin]
  rw [neg_smul, ← Nat.cast_smul_eq_nsmul ℂ]

theorem gradProj_mem_gradV1 (σ : Fin m → R) : S.gradProj σ ∈ S.gradV1 :=
  ⟨_, fun _ => rfl⟩

/-- **`π₁` is the identity on `V₁`.** -/
theorem gradProj_of_mem_gradV1 (hm : m ≠ 0) {σ : Fin m → R} (hσ : σ ∈ S.gradV1) :
    S.gradProj σ = σ := by
  obtain ⟨τ, hτ⟩ := hσ
  funext γ
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  simp only [gradProj, hτ, sum_G_mul_G_mul, smul_smul]
  rw [show -(1 / (m : ℂ)) * -(m : ℂ) = 1 by field_simp, one_smul]

omit [Algebra ℂ R] in
private theorem G_mul_eq_zero_iff (a : Fin m) (x : R) : S.G a * x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  have := congrArg (S.G a * ·) h
  simpa [← mul_assoc, S.G_sq] using this

omit [Algebra ℂ R] in
/-- **`φ : ∑ₐ eₐ ⊗ eₐ τ ↦ τ` is well defined.** -/
theorem eq_of_forall_G_mul_eq (hm : m ≠ 0) {τ τ' : R} (h : ∀ a, S.G a * τ = S.G a * τ') :
    τ = τ' := by
  have ha := h ⟨0, Nat.pos_of_ne_zero hm⟩
  rw [← sub_eq_zero, ← S.G_mul_eq_zero_iff ⟨0, Nat.pos_of_ne_zero hm⟩, mul_sub, ha, sub_self]

/-- **`π₁` vanishes exactly on `V₂`.** -/
theorem gradProj_eq_zero_iff (hm : m ≠ 0) (σ : Fin m → R) : S.gradProj σ = 0 ↔ σ ∈ S.gradV2 := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  constructor
  · intro h
    have h0 := congrFun h ⟨0, Nat.pos_of_ne_zero hm⟩
    simp only [gradProj, Pi.zero_apply, G_mul_eq_zero_iff, smul_eq_zero, neg_eq_zero, one_div,
      inv_eq_zero, hm', false_or] at h0
    exact h0
  · intro h
    funext γ
    simp only [gradProj, show ∑ a, S.G a * σ a = 0 from h, smul_zero, mul_zero, Pi.zero_apply]

/-- **`σ − π₁[σ] ∈ V₂`.** -/
private theorem sub_gradProj_mem_gradV2 (hm : m ≠ 0) (σ : Fin m → R) : σ - S.gradProj σ ∈ S.gradV2 := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  change ∑ a, S.G a * (σ a - S.gradProj σ a) = 0
  simp only [mul_sub, sum_sub_distrib, gradProj, sum_G_mul_G_mul, smul_smul]
  rw [show -(m : ℂ) * -(1 / (m : ℂ)) = 1 by field_simp, one_smul, sub_self]

private theorem eq_zero_of_mem_gradV1_of_mem_gradV2 (hm : m ≠ 0) {σ : Fin m → R} (h₁ : σ ∈ S.gradV1)
    (h₂ : σ ∈ S.gradV2) : σ = 0 := by
  rw [← S.gradProj_of_mem_gradV1 hm h₁]
  exact (S.gradProj_eq_zero_iff hm σ).2 h₂

/-- **`ℂᵐ ⊗ R = V₁ ⊕ V₂`.** -/
theorem existsUnique_add_gradV1_gradV2 (hm : m ≠ 0) (σ : Fin m → R) :
    ∃! p : (Fin m → R) × (Fin m → R), p.1 ∈ S.gradV1 ∧ p.2 ∈ S.gradV2 ∧ σ = p.1 + p.2 := by
  refine ⟨(S.gradProj σ, σ - S.gradProj σ), ⟨S.gradProj_mem_gradV1 σ,
    S.sub_gradProj_mem_gradV2 hm σ, (add_sub_cancel _ _).symm⟩, ?_⟩
  rintro ⟨v₁, v₂⟩ ⟨h₁, h₂, h⟩
  have h₁' : v₁ ∈ S.gradV1 := h₁
  have hv₂ : ∑ a, S.G a * v₂ a = 0 := h₂
  have hσ : σ = v₁ + v₂ := h
  have hp : S.gradProj σ = v₁ := by
    rw [← S.gradProj_of_mem_gradV1 hm h₁']
    funext γ
    simp only [gradProj, hσ, Pi.add_apply, mul_add, sum_add_distrib, hv₂, add_zero]
  refine Prod.ext hp.symm ?_
  change v₂ = σ - S.gradProj σ
  rw [hp, hσ, add_sub_cancel_left]

/-! ## The complex structure on the first factor and `π^±` -/

section Hermitean

variable {n : ℕ} (S : CliffordGens R (n + n))

/-- `J` on the first factor: `J eⱼ = −e_{n+j}`, `J e_{n+j} = eⱼ`, so
`(J σ)ⱼ = σ_{n+j}`, `(J σ)_{n+j} = −σⱼ`. -/
def tupleJ (σ : Fin (n + n) → R) : Fin (n + n) → R :=
  Fin.append (fun j => σ (Fin.natAdd n j)) (fun j => -σ (Fin.castAdd n j))

/-- **`π⁺ = ½(1 + iJ)`** on the first factor. -/
def plusProj (σ : Fin (n + n) → R) : Fin (n + n) → R :=
  (1 / 2 : ℂ) • (σ + Complex.I • tupleJ σ)

/-- **`π⁻ = ½(1 − iJ)`** on the first factor. -/
def minusProj (σ : Fin (n + n) → R) : Fin (n + n) → R :=
  (1 / 2 : ℂ) • (σ - Complex.I • tupleJ σ)

/-- The tuple of `∑ⱼ 𝔣ⱼ ⊗ τⱼ`, `𝔣ⱼ = ½(eⱼ − i e_{n+j})`. -/
def wittTuple (τ : Fin n → R) : Fin (n + n) → R :=
  Fin.append (fun j => (1 / 2 : ℂ) • τ j) (fun j => (-(Complex.I / 2)) • τ j)

/-- The tuple of `∑ⱼ 𝔣ⱼᶜ ⊗ τⱼ`, `𝔣ⱼᶜ = ½(eⱼ + i e_{n+j})`. -/
def wittConjTuple (τ : Fin n → R) : Fin (n + n) → R :=
  Fin.append (fun j => (1 / 2 : ℂ) • τ j) (fun j => (Complex.I / 2) • τ j)

omit [Algebra ℂ R] in
private theorem tupleJ_castAdd (σ : Fin (n + n) → R) (j : Fin n) :
    tupleJ σ (Fin.castAdd n j) = σ (Fin.natAdd n j) := by
  rw [tupleJ, Fin.append_left]

omit [Algebra ℂ R] in
private theorem tupleJ_natAdd (σ : Fin (n + n) → R) (j : Fin n) :
    tupleJ σ (Fin.natAdd n j) = -σ (Fin.castAdd n j) := by
  rw [tupleJ, Fin.append_right]

omit [Algebra ℂ R] in
private theorem tupleJ_tupleJ (σ : Fin (n + n) → R) : tupleJ (tupleJ σ) = -σ := by
  funext a
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · rw [tupleJ_castAdd, tupleJ_natAdd, Pi.neg_apply]
  · rw [tupleJ_natAdd, tupleJ_castAdd, Pi.neg_apply]

omit [Algebra ℂ R] in
private theorem tupleJ_add (σ τ : Fin (n + n) → R) : tupleJ (σ + τ) = tupleJ σ + tupleJ τ := by
  funext a
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · rw [Pi.add_apply, tupleJ_castAdd, tupleJ_castAdd, tupleJ_castAdd, Pi.add_apply]
  · rw [Pi.add_apply, tupleJ_natAdd, tupleJ_natAdd, tupleJ_natAdd, Pi.add_apply, neg_add]

private theorem tupleJ_smul (c : ℂ) (σ : Fin (n + n) → R) : tupleJ (c • σ) = c • tupleJ σ := by
  funext a
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · rw [Pi.smul_apply, tupleJ_castAdd, tupleJ_castAdd, Pi.smul_apply]
  · rw [Pi.smul_apply, tupleJ_natAdd, tupleJ_natAdd, Pi.smul_apply, smul_neg]

private theorem tupleJ_sub (σ τ : Fin (n + n) → R) : tupleJ (σ - τ) = tupleJ σ - tupleJ τ := by
  rw [sub_eq_add_neg, tupleJ_add, show -τ = (-1 : ℂ) • τ by simp, tupleJ_smul]
  simp [sub_eq_add_neg]

/-- **`π⁺[∑ₐ eₐ ⊗ σₐ] = ∑ⱼ 𝔣ⱼ ⊗ (σⱼ + iσ_{n+j})`.** -/
theorem plusProj_eq_wittTuple (σ : Fin (n + n) → R) :
    plusProj σ = wittTuple (fun j => σ (Fin.castAdd n j) + Complex.I • σ (Fin.natAdd n j)) := by
  funext a
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · simp only [plusProj, wittTuple, Pi.smul_apply, Pi.add_apply, tupleJ_castAdd, Fin.append_left]
  · simp only [plusProj, wittTuple, Pi.smul_apply, Pi.add_apply, tupleJ_natAdd, Fin.append_right,
      smul_add, smul_neg, smul_smul]
    herm_scalars

/-- **`π⁻[∑ₐ eₐ ⊗ σₐ] = ∑ⱼ 𝔣ⱼᶜ ⊗ (σⱼ − iσ_{n+j})`.** -/
theorem minusProj_eq_wittConjTuple (σ : Fin (n + n) → R) :
    minusProj σ = wittConjTuple (fun j => σ (Fin.castAdd n j) - Complex.I • σ (Fin.natAdd n j)) := by
  funext a
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · simp only [minusProj, wittConjTuple, Pi.smul_apply, Pi.sub_apply, tupleJ_castAdd,
      Fin.append_left]
  · simp only [minusProj, wittConjTuple, Pi.smul_apply, Pi.sub_apply, tupleJ_natAdd,
      Fin.append_right, smul_sub, smul_neg, smul_smul]
    herm_scalars

/-- **`π⁺ + π⁻ = 1`.** -/
theorem plusProj_add_minusProj (σ : Fin (n + n) → R) : plusProj σ + minusProj σ = σ := by
  rw [plusProj, minusProj, ← smul_add]
  rw [show σ + Complex.I • tupleJ σ + (σ - Complex.I • tupleJ σ) = (2 : ℂ) • σ by
    rw [two_smul]; abel, smul_smul]
  norm_num

/-- **`π⁺` is a projection.** -/
theorem plusProj_plusProj (σ : Fin (n + n) → R) : plusProj (plusProj σ) = plusProj σ := by
  simp only [plusProj, tupleJ_smul, tupleJ_add, tupleJ_tupleJ, smul_add, smul_neg, smul_smul]
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
  herm_scalars

/-- **`π⁻` is a projection.** -/
theorem minusProj_minusProj (σ : Fin (n + n) → R) : minusProj (minusProj σ) = minusProj σ := by
  simp only [minusProj, tupleJ_smul, tupleJ_sub, tupleJ_tupleJ, smul_sub, smul_neg, smul_smul]
  funext a
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply]
  herm_scalars

/-- **`π⁺ π⁻ = 0`.** -/
theorem plusProj_minusProj (σ : Fin (n + n) → R) : plusProj (minusProj σ) = 0 := by
  simp only [plusProj, minusProj, tupleJ_smul, tupleJ_sub, tupleJ_tupleJ, smul_sub, smul_add,
    smul_neg, smul_smul]
  funext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply]
  herm_scalars

/-- `φ` of `∑ⱼ 𝔣ⱼ ⊗ τⱼ`: `∑ₐ eₐ σₐ = ∑ⱼ 𝔣ⱼ τⱼ`. -/
private theorem sum_G_mul_wittTuple (τ : Fin n → R) :
    ∑ a, S.G a * wittTuple τ a = ∑ j, S.witt j * τ j := by
  rw [Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [wittTuple, Fin.append_left, Fin.append_right, S.witt_eq, mul_smul_comm, smul_mul_assoc,
    sub_mul, smul_sub]
  herm_scalars

/-- `φ` of `∑ⱼ 𝔣ⱼᶜ ⊗ τⱼ`: `∑ₐ eₐ σₐ = ∑ⱼ 𝔣ⱼᶜ τⱼ = −∑ⱼ 𝔣ⱼ† τⱼ`. -/
private theorem sum_G_mul_wittConjTuple (τ : Fin n → R) :
    ∑ a, S.G a * wittConjTuple τ a = -∑ j, S.wittDagger j * τ j := by
  rw [Fin.sum_univ_add, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [wittConjTuple, Fin.append_left, Fin.append_right, S.wittDagger_eq, mul_smul_comm,
    smul_mul_assoc, add_mul, smul_add, neg_mul, neg_neg]
  herm_scalars

/-- **`V₁⁺ = {∑ₐ eₐ ⊗ eₐ w : w = ∑ⱼ 𝔣ⱼ ρⱼ}`**. -/
def gradV1Plus : Set (Fin (n + n) → R) :=
  {σ | ∃ ρ : Fin n → R, ∀ a, σ a = S.G a * ∑ j, S.witt j * ρ j}

/-- **`V₁⁻ = {∑ₐ eₐ ⊗ eₐ w : w = ∑ⱼ 𝔣ⱼ† ρⱼ}`**. -/
def gradV1Minus : Set (Fin (n + n) → R) :=
  {σ | ∃ ρ : Fin n → R, ∀ a, σ a = S.G a * ∑ j, S.wittDagger j * ρ j}

/-- **`π₁ π⁺[σ] = −(1/2n) ∑_γ e_γ ⊗ e_γ ∑ⱼ 𝔣ⱼ(σⱼ + iσ_{n+j})`**: `φ ∘ π₁ ∘ π⁺` sends `σ` to
`−(1/2n) ∑ⱼ 𝔣ⱼ (σⱼ + iσ_{n+j})`. -/
theorem gradProj_plusProj (σ : Fin (n + n) → R) :
    S.gradProj (plusProj σ) = fun γ => S.G γ * ((-(1 / ((n + n : ℕ) : ℂ))) •
      ∑ j, S.witt j * (σ (Fin.castAdd n j) + Complex.I • σ (Fin.natAdd n j))) := by
  rw [plusProj_eq_wittTuple]
  funext γ
  rw [gradProj, sum_G_mul_wittTuple]

/-- **`π₁ π⁻[σ] = −(1/2n) ∑_γ e_γ ⊗ e_γ ∑ⱼ 𝔣ⱼᶜ(σⱼ − iσ_{n+j})`**, `𝔣ⱼᶜ = −𝔣ⱼ†`. -/
theorem gradProj_minusProj (σ : Fin (n + n) → R) :
    S.gradProj (minusProj σ) = fun γ => S.G γ * ((-(1 / ((n + n : ℕ) : ℂ))) •
      ∑ j, (-S.wittDagger j) * (σ (Fin.castAdd n j) - Complex.I • σ (Fin.natAdd n j))) := by
  rw [minusProj_eq_wittConjTuple]
  funext γ
  rw [gradProj, sum_G_mul_wittConjTuple]
  simp only [neg_mul, sum_neg_distrib]

/-- **`π₁ π⁺` lands in `V₁⁺`.** -/
theorem gradProj_plusProj_mem (σ : Fin (n + n) → R) :
    S.gradProj (plusProj σ) ∈ S.gradV1Plus := by
  refine ⟨fun j => (-(1 / ((n + n : ℕ) : ℂ))) •
    (σ (Fin.castAdd n j) + Complex.I • σ (Fin.natAdd n j)), fun a => ?_⟩
  rw [gradProj_plusProj, smul_sum]
  simp only [mul_smul_comm]

/-- **`π₁ π⁻` lands in `V₁⁻`.** -/
theorem gradProj_minusProj_mem (σ : Fin (n + n) → R) :
    S.gradProj (minusProj σ) ∈ S.gradV1Minus := by
  refine ⟨fun j => (1 / ((n + n : ℕ) : ℂ)) •
    (σ (Fin.castAdd n j) - Complex.I • σ (Fin.natAdd n j)), fun a => ?_⟩
  rw [gradProj_minusProj, smul_sum]
  simp only [neg_mul, mul_smul_comm, smul_neg, neg_smul, neg_neg]

end Hermitean

end CliffordGens

/-! ## The gradient of a Dirac–Weyl system -/

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (S : DiracWeylSystem R m)

/-- **`π₁[∇] = −(1/m) ∑_γ e_γ ⊗ e_γ ∂_X`**: `φ ∘ π₁` sends the gradient to `−(1/m) ∂_X`, the
Dirac operator as a generalized gradient. -/
theorem gradProj_D : S.gens.gradProj S.D = fun γ => S.G γ * ((-(1 / (m : ℂ))) • S.dirac) := rfl

section Hermitean

variable {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **`π⁺[∇] = 2 ∑ⱼ 𝔣ⱼ ⊗ ∂_{z̄ⱼ}`.** -/
theorem plusProj_D :
    CliffordGens.plusProj S.D = CliffordGens.wittTuple (fun j => (2 : ℂ) • S.dzc j) := by
  rw [CliffordGens.plusProj_eq_wittTuple]
  congr 1
  funext j
  rw [dzc, smul_smul]
  norm_num

/-- **`π⁻[∇] = 2 ∑ⱼ 𝔣ⱼᶜ ⊗ ∂_{zⱼ}`.** -/
theorem minusProj_D :
    CliffordGens.minusProj S.D = CliffordGens.wittConjTuple (fun j => (2 : ℂ) • S.dz j) := by
  rw [CliffordGens.minusProj_eq_wittConjTuple]
  congr 1
  funext j
  rw [dz, smul_smul]
  norm_num

/-- **`φ ∘ π₁ ∘ π⁺` sends `∇` to `2 ∑ⱼ 𝔣ⱼ ∂_{z̄ⱼ} = 2 ∂_z†`**, up to the factor `−1/2n` of `π₁`. -/
theorem gradProj_plusProj_D :
    S.gens.gradProj (CliffordGens.plusProj S.D) =
      fun γ => S.G γ * ((-(1 / ((n + n : ℕ) : ℂ))) • ((2 : ℂ) • S.hDiracDagger)) := by
  rw [plusProj_D]
  funext γ
  rw [CliffordGens.gradProj, CliffordGens.sum_G_mul_wittTuple]
  change S.G γ * ((-(1 / ((n + n : ℕ) : ℂ))) • ∑ j, S.witt j * ((2 : ℂ) • S.dzc j)) = _
  rw [hDiracDagger]
  simp only [mul_smul_comm, smul_sum, mul_sum]

/-- **`φ ∘ π₁ ∘ π⁻` sends `∇` to `2 ∑ⱼ 𝔣ⱼᶜ ∂_{zⱼ} = −2 ∂_z`**, up to the factor `−1/2n` of
`π₁`. -/
theorem gradProj_minusProj_D :
    S.gens.gradProj (CliffordGens.minusProj S.D) =
      fun γ => S.G γ * ((-(1 / ((n + n : ℕ) : ℂ))) • ((-2 : ℂ) • S.hDirac)) := by
  rw [minusProj_D]
  funext γ
  rw [CliffordGens.gradProj, CliffordGens.sum_G_mul_wittConjTuple]
  change S.G γ * ((-(1 / ((n + n : ℕ) : ℂ))) • -∑ j, S.wittDagger j * ((2 : ℂ) • S.dz j)) = _
  rw [hDirac, smul_sum, ← sum_neg_distrib]
  simp only [mul_smul_comm, neg_smul]

end Hermitean

end DiracWeylSystem

end ClassicalAnalysis

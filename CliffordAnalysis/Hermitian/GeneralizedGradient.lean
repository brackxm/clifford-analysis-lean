/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.ComplexStructureSpin

/-!
# The invariant subspaces of `V ⊗ ℂ_{2n}`

[BBDeSESS07, §3]: an element `v = ∑ₐ eₐ ⊗ σₐ` of `V ⊗ ℂ_{2n}` is the tuple `(σₐ)` (`TensorTuple`),
on which `s ∈ Spin(2n)` acts by `s · (eₐ ⊗ σₐ) = s eₐ s̄ ⊗ s σₐ`, that is
`(s · σ)_γ = ∑ₐ g_{aγ} s σₐ` with `s eₐ s̄ = ∑_γ g_{aγ} e_γ` (`spinTensorAct`, `spinMatrix`). The
subspaces `V₁ = {∑ₐ eₐ ⊗ eₐ σ}` (`tensorV1`) and `V₂ = {∑ₐ eₐ ⊗ σₐ : ∑ₐ eₐ σₐ = 0}` (`tensorV2`) are
invariant (`spinTensorAct_mem_tensorV1`, `spinTensorAct_mem_tensorV2`): for `V₂`,
`∑_γ e_γ (s·σ)_γ = ∑ₐ (s eₐ s̄) s σₐ = s ∑ₐ eₐ σₐ`; for `V₁`, `(s·σ)_γ = ∑ₐ g_{aγ} (s eₐ s̄) s σ`
and the matrix `g` is orthogonal (`of_spinMatrix_mem_orthogonalGroup`), so `(s·σ)_γ = e_γ s σ`.
The isomorphism `V₁ ≅ ℂ_{2n}`, `∑ eₐ ⊗ eₐ σ ↦ σ`, intertwines the actions (`φ(s·v₁) = s φ(v₁)`).

The subspaces `V₁^± = {∑ₐ eₐ ⊗ eₐ w : w ∈ 𝔣 ℂ_{2n}}`, `w = ∑ 𝔣ⱼ σⱼ`, resp. `w = ∑ 𝔣ⱼ† σⱼ`
(`tensorV1Plus`, `tensorV1Minus`) are invariant under `Spin_J(2n)` (`spinTensorAct_mem_tensorV1Plus`,
`spinTensorAct_mem_tensorV1Minus`): `s w = ∑ (s 𝔣ⱼ s̄) s σⱼ` and conjugation by `s ∈ Ũ(n)` keeps the
span of the `𝔣ⱼ` and that of the `𝔣ⱼ†` ([BDeSS08b, Lemma 11]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.CliffordGens

open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)
local notation "𝔈" => complexEucGens (n + n)

variable (n) in
/-- `V ⊗ ℂ_{2n}`, the element `∑ₐ eₐ ⊗ σₐ` being the tuple `(σₐ)`. -/
abbrev TensorTuple := Fin (n + n) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)

/-- **The action of `Spin(2n)` on `V ⊗ ℂ_{2n}`**, `s · (eₐ ⊗ σₐ) = s eₐ s̄ ⊗ s σₐ`. -/
def spinTensorAct (s : spinGroup (euclideanQuadraticForm (n + n))) (σ : TensorTuple n) : TensorTuple n :=
  fun γ => ∑ a, spinMatrix s a γ • (oneTmul (s : EuclideanCliffordAlgebra (n + n)) * σ a)

variable (n) in
/-- **`V₁ = {∑ₐ eₐ ⊗ eₐ σ}`**. -/
def tensorV1 : Set (TensorTuple n) := {σ | ∃ τ, ∀ a, σ a = (𝔈).G a * τ}

variable (n) in
/-- **`V₂ = {∑ₐ eₐ ⊗ σₐ : ∑ₐ eₐ σₐ = 0}`**. -/
def tensorV2 : Set (TensorTuple n) := {σ | ∑ a, (𝔈).G a * σ a = 0}

private theorem sum_spinMatrix_smul_G (s : spinGroup (euclideanQuadraticForm (n + n))) (a : Fin (n + n)) :
    ∑ γ, spinMatrix s a γ • (𝔈).G γ =
      oneTmul (s : EuclideanCliffordAlgebra (n + n)) * (𝔈).G a * oneTmul (star (s : EuclideanCliffordAlgebra (n + n))) := by
  have h := congrArg oneTmul (spinMatrix_spec s a)
  rw [oneTmul, TensorProduct.tmul_sum] at h
  simp only [TensorProduct.tmul_smul] at h
  rw [show oneTmul (s : EuclideanCliffordAlgebra (n + n)) * (𝔈).G a *
      oneTmul (star (s : EuclideanCliffordAlgebra (n + n))) =
      oneTmul ((s : EuclideanCliffordAlgebra (n + n)) * euclideanCliffordGenerator a *
        star (s : EuclideanCliffordAlgebra (n + n))) by
      show oneTmul (s : EuclideanCliffordAlgebra (n + n)) * oneTmul (euclideanCliffordGenerator a) *
        oneTmul (star (s : EuclideanCliffordAlgebra (n + n))) = _
      rw [oneTmul_mul, oneTmul_mul]]
  exact h

/-- **[BBDeSESS07, Proposition 3.1]**, `V₂`: invariant under `Spin(2n)`. -/
theorem spinTensorAct_mem_tensorV2 (s : spinGroup (euclideanQuadraticForm (n + n))) {σ : TensorTuple n}
    (hσ : σ ∈ tensorV2 n) : spinTensorAct s σ ∈ tensorV2 n := by
  have e1 : oneTmul (star (s : EuclideanCliffordAlgebra (n + n))) * oneTmul (s : EuclideanCliffordAlgebra (n + n)) = (1 : 𝔸) :=
    oneTmul_star_mul_oneTmul s.2
  change ∑ γ, (𝔈).G γ * ∑ a, spinMatrix s a γ • (oneTmul (s : EuclideanCliffordAlgebra (n + n)) * σ a) = 0
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  calc ∑ a, ∑ γ, spinMatrix s a γ • ((𝔈).G γ * (oneTmul (s : EuclideanCliffordAlgebra (n + n)) * σ a)) =
      ∑ a, (∑ γ, spinMatrix s a γ • (𝔈).G γ) * (oneTmul (s : EuclideanCliffordAlgebra (n + n)) * σ a) := by
        simp only [Finset.sum_mul, smul_mul_assoc]
    _ = oneTmul (s : EuclideanCliffordAlgebra (n + n)) * ∑ a, (𝔈).G a * σ a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_spinMatrix_smul_G]
        calc oneTmul (s : EuclideanCliffordAlgebra (n + n)) * (𝔈).G a *
              oneTmul (star (s : EuclideanCliffordAlgebra (n + n))) *
              (oneTmul (s : EuclideanCliffordAlgebra (n + n)) * σ a) =
            oneTmul (s : EuclideanCliffordAlgebra (n + n)) * (𝔈).G a *
              (oneTmul (star (s : EuclideanCliffordAlgebra (n + n))) *
                oneTmul (s : EuclideanCliffordAlgebra (n + n))) * σ a := by simp only [mul_assoc]
          _ = _ := by rw [e1, mul_one, mul_assoc]
    _ = 0 := by rw [show ∑ a, (𝔈).G a * σ a = 0 from hσ, mul_zero]

/-- **[BBDeSESS07, Proposition 3.1]**, `V₁`: invariant under `Spin(2n)`, with
`φ(s · v₁) = s φ(v₁)`. -/
theorem spinTensorAct_mem_tensorV1 (s : spinGroup (euclideanQuadraticForm (n + n))) {τ : 𝔸} :
    spinTensorAct s (fun a => (𝔈).G a * τ) =
      fun a => (𝔈).G a * (oneTmul (s : EuclideanCliffordAlgebra (n + n)) * τ) := by
  have e1 : oneTmul (star (s : EuclideanCliffordAlgebra (n + n))) * oneTmul (s : EuclideanCliffordAlgebra (n + n)) = (1 : 𝔸) :=
    oneTmul_star_mul_oneTmul s.2
  have horth := (Matrix.mem_orthogonalGroup_iff' _ _).mp (of_spinMatrix_mem_orthogonalGroup s)
  funext γ
  have hstep : ∀ a, oneTmul (s : EuclideanCliffordAlgebra (n + n)) * ((𝔈).G a * τ) =
      (∑ δ, spinMatrix s a δ • (𝔈).G δ) * (oneTmul (s : EuclideanCliffordAlgebra (n + n)) * τ) := fun a => by
    rw [sum_spinMatrix_smul_G]
    calc oneTmul (s : EuclideanCliffordAlgebra (n + n)) * ((𝔈).G a * τ) =
        oneTmul (s : EuclideanCliffordAlgebra (n + n)) * (𝔈).G a *
          (oneTmul (star (s : EuclideanCliffordAlgebra (n + n))) *
            oneTmul (s : EuclideanCliffordAlgebra (n + n))) * τ := by rw [e1, mul_one, mul_assoc]
      _ = _ := by simp only [mul_assoc]
  simp only [spinTensorAct, hstep, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single γ]
  · rw [← Finset.sum_smul]
    have := congrFun (congrFun horth γ) γ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq] at this
    rw [this, one_smul]
  · intro δ _ hδ
    have := congrFun (congrFun horth γ) δ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply_ne (Ne.symm hδ)] at this
    rw [← Finset.sum_smul, this, zero_smul]
  · simp

/-- `V₁ ⊆ V ⊗ ℂ_{2n}` is invariant. -/
theorem spinTensorAct_mem_tensorV1' (s : spinGroup (euclideanQuadraticForm (n + n))) {σ : TensorTuple n}
    (hσ : σ ∈ tensorV1 n) : spinTensorAct s σ ∈ tensorV1 n := by
  obtain ⟨τ, hτ⟩ := hσ
  rw [show σ = fun a => (𝔈).G a * τ from funext hτ, spinTensorAct_mem_tensorV1]
  exact ⟨_, fun a => rfl⟩

variable (n) in
/-- **`V₁⁺ = {∑ₐ eₐ ⊗ eₐ w : w = ∑ 𝔣ⱼ σⱼ}`**. -/
def tensorV1Plus : Set (TensorTuple n) :=
  {σ | ∃ ρ : Fin n → 𝔸, ∀ a, σ a = (𝔈).G a * ∑ j, (𝔈).witt j * ρ j}

variable (n) in
/-- **`V₁⁻ = {∑ₐ eₐ ⊗ eₐ w : w = −∑ 𝔣ⱼ† σⱼ}`**. -/
def tensorV1Minus : Set (TensorTuple n) :=
  {σ | ∃ ρ : Fin n → 𝔸, ∀ a, σ a = (𝔈).G a * ∑ j, (𝔈).wittDagger j * ρ j}

private theorem oneTmul_mul_sum_witt {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n)
    (ρ : Fin n → 𝔸) : ∃ ρ' : Fin n → 𝔸,
      oneTmul s * ∑ j, (𝔈).witt j * ρ j = ∑ j, (𝔈).witt j * ρ' j := by
  have e1 : oneTmul (star s) * oneTmul s = (1 : 𝔸) := oneTmul_star_mul_oneTmul hs.1
  have hk : ∀ k, ∃ a : Fin n → ℂ, oneTmul s * (𝔈).witt k * oneTmul (star s) = ∑ j, a j • (𝔈).witt j :=
    fun k => by
      obtain ⟨a, ha⟩ := exists_conj_hvec_eq hs (Pi.single k 1)
      exact ⟨a, by rw [← ha]; congr 2; simp [CliffordGens.hvec, Pi.single_apply]⟩
  choose a ha using hk
  refine ⟨fun j => ∑ k, a k j • (oneTmul s * ρ k), ?_⟩
  rw [Finset.mul_sum]
  calc ∑ k, oneTmul s * ((𝔈).witt k * ρ k) =
      ∑ k, (oneTmul s * (𝔈).witt k * oneTmul (star s)) * (oneTmul s * ρ k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        calc oneTmul s * ((𝔈).witt k * ρ k) =
            oneTmul s * (𝔈).witt k * (oneTmul (star s) * oneTmul s) * ρ k := by
              rw [e1, mul_one, mul_assoc]
          _ = _ := by simp only [mul_assoc]
    _ = ∑ j, (𝔈).witt j * ∑ k, a k j • (oneTmul s * ρ k) := by
        simp only [ha, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
        rw [Finset.sum_comm]

private theorem oneTmul_mul_sum_wittDagger {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n)
    (ρ : Fin n → 𝔸) : ∃ ρ' : Fin n → 𝔸,
      oneTmul s * ∑ j, (𝔈).wittDagger j * ρ j = ∑ j, (𝔈).wittDagger j * ρ' j := by
  have e1 : oneTmul (star s) * oneTmul s = (1 : 𝔸) := oneTmul_star_mul_oneTmul hs.1
  have hk : ∀ k, ∃ a : Fin n → ℂ,
      oneTmul s * (𝔈).wittDagger k * oneTmul (star s) = ∑ j, a j • (𝔈).wittDagger j := fun k => by
    obtain ⟨a, ha⟩ := exists_conj_hvecDagger_eq hs (Pi.single k 1)
    exact ⟨a, by rw [← ha]; congr 2; simp [CliffordGens.hvecDagger, Pi.single_apply]⟩
  choose a ha using hk
  refine ⟨fun j => ∑ k, a k j • (oneTmul s * ρ k), ?_⟩
  rw [Finset.mul_sum]
  calc ∑ k, oneTmul s * ((𝔈).wittDagger k * ρ k) =
      ∑ k, (oneTmul s * (𝔈).wittDagger k * oneTmul (star s)) * (oneTmul s * ρ k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        calc oneTmul s * ((𝔈).wittDagger k * ρ k) =
            oneTmul s * (𝔈).wittDagger k * (oneTmul (star s) * oneTmul s) * ρ k := by
              rw [e1, mul_one, mul_assoc]
          _ = _ := by simp only [mul_assoc]
    _ = ∑ j, (𝔈).wittDagger j * ∑ k, a k j • (oneTmul s * ρ k) := by
        simp only [ha, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
        rw [Finset.sum_comm]

/-- **[BBDeSESS07, Proposition 3.2]**, `V₁⁺`: invariant under `Spin_J(2n) = Ũ(n)`. -/
theorem spinTensorAct_mem_tensorV1Plus (s : spinGroup (euclideanQuadraticForm (n + n)))
    (hs : (s : EuclideanCliffordAlgebra (n + n)) ∈ spinJ n) {σ : TensorTuple n}
    (hσ : σ ∈ tensorV1Plus n) : spinTensorAct s σ ∈ tensorV1Plus n := by
  obtain ⟨ρ, hρ⟩ := hσ
  have hU : (s : EuclideanCliffordAlgebra (n + n)) ∈ unitarySpin n := by
    obtain ⟨hs', θ, hθ, h⟩ := mem_spinJ_iff.1 hs
    exact ⟨hs', θ, hθ.le, h⟩
  obtain ⟨ρ', hρ'⟩ := oneTmul_mul_sum_witt hU ρ
  refine ⟨ρ', fun a => ?_⟩
  rw [show σ = fun a => (𝔈).G a * ∑ j, (𝔈).witt j * ρ j from funext hρ, spinTensorAct_mem_tensorV1,
    hρ']

/-- **[BBDeSESS07, Proposition 3.2]**, `V₁⁻`: invariant under `Spin_J(2n) = Ũ(n)`. -/
theorem spinTensorAct_mem_tensorV1Minus (s : spinGroup (euclideanQuadraticForm (n + n)))
    (hs : (s : EuclideanCliffordAlgebra (n + n)) ∈ spinJ n) {σ : TensorTuple n}
    (hσ : σ ∈ tensorV1Minus n) : spinTensorAct s σ ∈ tensorV1Minus n := by
  obtain ⟨ρ, hρ⟩ := hσ
  have hU : (s : EuclideanCliffordAlgebra (n + n)) ∈ unitarySpin n := by
    obtain ⟨hs', θ, hθ, h⟩ := mem_spinJ_iff.1 hs
    exact ⟨hs', θ, hθ.le, h⟩
  obtain ⟨ρ', hρ'⟩ := oneTmul_mul_sum_wittDagger hU ρ
  refine ⟨ρ', fun a => ?_⟩
  rw [show σ = fun a => (𝔈).G a * ∑ j, (𝔈).wittDagger j * ρ j from funext hρ,
    spinTensorAct_mem_tensorV1, hρ']

end CliffordAnalysis

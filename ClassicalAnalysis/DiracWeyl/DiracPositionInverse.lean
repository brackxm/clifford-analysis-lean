/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

/-!
# `∂x` is invertible on homogeneous polynomials

Linear algebra behind [BDeSSV09b, Proposition 2, p. 67]. Let `D`, `X` be linear maps of a vector
space over a field of characteristic zero, and `H k` (`k ∈ ℕ`) subspaces, with the relations of
the Dirac operator `∂ₓ`, the vector variable `x` and the spaces of homogeneous polynomials of
degree `k` (`IsDiracPositionGrading`): `D` maps `H (k + 1)` into `H k` and kills `H 0`, `X` maps
`H k` into `H (k + 1)`, and `XD + DX = −(2k + m)` on `H k`, the relation
`x∂ₓ + ∂ₓx = −2E − m` with the Euler operator `E` equal to `k` on `H k`. Then:

* `IsDiracPositionGrading.bijOn` — for `λ` none of `−1, …, −(2k + m)`, `DX − λ` is injective on
  `H k` and maps it onto `H k`; in particular (`dirac_pos_injective`, `exists_dirac_pos_eq`)
  **`∂ₓx` is a bijection of `H k`**.

The proof is an induction on `k`: on `H k`, `XD = −(2k + m) − DX`, and `D` carries an eigenvector
of `DX` on `H k` to one of `DX` on `H (k − 1)` with the eigenvalue `−(2k + m) − λ`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **The relations of `∂ₓ`, `x` and the homogeneous polynomials**: `D` lowers and `X` raises
the degree, `D` kills `H 0`, and `XD + DX = −(2k + m)` on `H k`. -/
structure IsDiracPositionGrading (D X : V →ₗ[K] V) (H : ℕ → Submodule K V) (m : ℕ) : Prop where
  /-- `D` kills the constants. -/
  dirac_zero : ∀ v ∈ H 0, D v = 0
  /-- `D` lowers the degree. -/
  dirac_mem : ∀ k, ∀ v ∈ H (k + 1), D v ∈ H k
  /-- `X` raises the degree. -/
  pos_mem : ∀ k, ∀ v ∈ H k, X v ∈ H (k + 1)
  /-- `XD + DX = −(2k + m)` on `H k`. -/
  anticomm : ∀ k, ∀ v ∈ H k, X (D v) + D (X v) = -((2 * k + m : ℕ) : K) • v

namespace IsDiracPositionGrading

variable {D X : V →ₗ[K] V} {H : ℕ → Submodule K V} {m : ℕ}

/-- The shifted eigenvalue `−(2k + m) − λ` avoids the forbidden values one degree lower. -/
theorem shifted_admissible {k : ℕ} {l : K}
    (hl : ∀ n : ℕ, 0 < n → n ≤ 2 * (k + 1) + m → l ≠ -(n : K)) :
    ∀ n : ℕ, 0 < n → n ≤ 2 * k + m →
      -((2 * (k + 1) + m : ℕ) : K) - l ≠ -(n : K) := by
  intro n hn hnk h
  apply hl (2 * (k + 1) + m - n) (by omega) (by omega)
  rw [Nat.cast_sub (by omega)]
  linear_combination -h

/-- **`DX − λ` is a bijection of `H k`** for `λ ∉ {−1, …, −(2k + m)}`. -/
theorem bijOn (h : IsDiracPositionGrading D X H m) (hm : 0 < m) (k : ℕ) :
    ∀ l : K, (∀ n : ℕ, 0 < n → n ≤ 2 * k + m → l ≠ -(n : K)) →
      (∀ v ∈ H k, D (X v) = l • v → v = 0) ∧
        ∀ f ∈ H k, ∃ v ∈ H k, D (X v) - l • v = f := by
  induction k with
  | zero =>
    intro l hl
    have hμ : -((2 * 0 + m : ℕ) : K) - l ≠ 0 := by
      intro h0
      exact hl (2 * 0 + m) (by omega) le_rfl (by linear_combination -h0)
    refine ⟨fun v hv hDX => ?_, fun f hf => ?_⟩
    · have ha := h.anticomm 0 v hv
      rw [h.dirac_zero v hv, map_zero, zero_add, hDX] at ha
      have : (-((2 * 0 + m : ℕ) : K) - l) • v = 0 := by rw [sub_smul, ← ha]; simp
      rw [← one_smul K v, ← inv_mul_cancel₀ hμ, mul_smul, this, smul_zero]
    · refine ⟨(-((2 * 0 + m : ℕ) : K) - l)⁻¹ • f, Submodule.smul_mem _ _ hf, ?_⟩
      have hv := Submodule.smul_mem (H 0) (-((2 * 0 + m : ℕ) : K) - l)⁻¹ hf
      have ha := h.anticomm 0 _ hv
      rw [h.dirac_zero _ hv, map_zero, zero_add] at ha
      rw [ha, ← sub_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  | succ k ih =>
    intro l hl
    set μ := -((2 * (k + 1) + m : ℕ) : K) - l with hμdef
    have hμ : μ ≠ 0 := by
      intro h0
      exact hl (2 * (k + 1) + m) (by omega) le_rfl (by linear_combination -h0)
    have hIH := ih μ (shifted_admissible hl)
    refine ⟨fun v hv hDX => ?_, fun f hf => ?_⟩
    · have ha := h.anticomm (k + 1) v hv
      have hXD : X (D v) = μ • v := by
        rw [hμdef, sub_smul, ← hDX]; linear_combination (norm := module) ha
      have hw : D (X (D v)) = μ • D v := by rw [hXD, map_smul]
      have hw0 := hIH.1 (D v) (h.dirac_mem k v hv) hw
      rw [hw0, map_zero] at hXD
      rw [← one_smul K v, ← inv_mul_cancel₀ hμ, mul_smul, ← hXD, smul_zero]
    · obtain ⟨u, hu, hDu⟩ := hIH.2 (-D f) (Submodule.neg_mem _ (h.dirac_mem k f hf))
      have hv : μ⁻¹ • (f + X u) ∈ H (k + 1) :=
        Submodule.smul_mem _ _ (Submodule.add_mem _ hf (h.pos_mem k u hu))
      refine ⟨μ⁻¹ • (f + X u), hv, ?_⟩
      have hDv : D (μ⁻¹ • (f + X u)) = u := by
        rw [map_smul, map_add]
        have : D (X u) = μ • u - D f := by linear_combination (norm := module) hDu
        rw [this, add_sub_cancel, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      have ha := h.anticomm (k + 1) _ hv
      rw [hDv] at ha
      have hDX : D (X (μ⁻¹ • (f + X u))) =
          -((2 * (k + 1) + m : ℕ) : K) • (μ⁻¹ • (f + X u)) - X u := by
        rw [← ha]; abel
      have e1 : -((2 * (k + 1) + m : ℕ) : K) • (μ⁻¹ • (f + X u)) - l • (μ⁻¹ • (f + X u)) =
          f + X u := by
        rw [← sub_smul, smul_smul, show (-((2 * (k + 1) + m : ℕ) : K) - l) * μ⁻¹ = μ * μ⁻¹ by
          rw [hμdef], mul_inv_cancel₀ hμ, one_smul]
      rw [hDX]
      linear_combination (norm := module) e1

/-- `λ = 0` avoids the forbidden values `−1, …, −N`. -/
theorem zero_admissible [CharZero K] (N : ℕ) : ∀ n : ℕ, 0 < n → n ≤ N → (0 : K) ≠ -(n : K) :=
  fun n hn _ e => hn.ne' (by exact_mod_cast (by linear_combination e : (n : K) = 0))

/-- **`∂ₓx` is injective on `H k`** (`m ≥ 1`). -/
theorem dirac_pos_injective [CharZero K] (h : IsDiracPositionGrading D X H m) (hm : 0 < m)
    {k : ℕ} {v : V} (hv : v ∈ H k) (h0 : D (X v) = 0) : v = 0 :=
  (h.bijOn hm k 0 (zero_admissible _)).1 v hv (by rw [h0, zero_smul])

/-- **`∂ₓx` maps `H k` onto `H k`** (`m ≥ 1`). -/
theorem exists_dirac_pos_eq [CharZero K] (h : IsDiracPositionGrading D X H m) (hm : 0 < m)
    {k : ℕ} {f : V} (hf : f ∈ H k) : ∃ v ∈ H k, D (X v) = f := by
  obtain ⟨v, hv, e⟩ := (h.bijOn hm k 0 (zero_admissible _)).2 f hf
  exact ⟨v, hv, by rwa [zero_smul, sub_zero] at e⟩

end IsDiracPositionGrading

end ClassicalAnalysis

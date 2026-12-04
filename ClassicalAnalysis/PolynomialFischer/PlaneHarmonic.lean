/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PolynomialFischer.HarmonicDimension

/-!
# The harmonic polynomials of the plane: `Re zᵏ`, `Im zᵏ`

[Del07, Remark 1, p. 1053; p. 1051]: for `k ≥ 1`, `W(2; k) = {Re zᵏ, Im zᵏ}`, `z = x₁ + i x₂`, is a
basis of the harmonic polynomials of degree `k` in two variables (`planeHarmonicBasis`), the
starting point the source recommends for its basis algorithm (`CK/SolidHarmonicLift.lean`).

`Re zᵏ` and `Im zᵏ` are defined as real polynomials by `z^{k+1} = z zᵏ` (`planePow`). They satisfy
the Cauchy–Riemann relations `∂₁ Re z^{k+1} = (k + 1) Re zᵏ = ∂₂ Im z^{k+1}`,
`∂₂ Re z^{k+1} = −(k + 1) Im zᵏ = −∂₁ Im z^{k+1}` (`pderiv_planePow`), hence are harmonic; at
`z = 1` they are `1` and `0`, and `∂₂ Im zᵏ = k` there, which gives independence; the dimension
`2` is `C(k + 1, k) − C(k − 1, k − 2)` (`finrank_scalarHarmonicSubmodule_two`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial

/-- `(Re zᵏ, Im zᵏ)` for `z = x₁ + i x₂`, as real polynomials, by `z^{k+1} = z · zᵏ`. -/
def planePow : ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ
  | 0 => (1, 0)
  | k + 1 => (X 0 * (planePow k).1 - X 1 * (planePow k).2, X 1 * (planePow k).1 + X 0 * (planePow k).2)

/-- `Re zᵏ`. -/
def planeRe (k : ℕ) : MvPolynomial (Fin 2) ℝ := (planePow k).1

/-- `Im zᵏ`. -/
def planeIm (k : ℕ) : MvPolynomial (Fin 2) ℝ := (planePow k).2

@[simp] theorem planeRe_zero : planeRe 0 = 1 := rfl
@[simp] theorem planeIm_zero : planeIm 0 = 0 := rfl

theorem planeRe_succ (k : ℕ) : planeRe (k + 1) = X 0 * planeRe k - X 1 * planeIm k := rfl
theorem planeIm_succ (k : ℕ) : planeIm (k + 1) = X 1 * planeRe k + X 0 * planeIm k := rfl

/-- The Cauchy–Riemann relations and the derivatives of `zᵏ`:
`∂₁ Re z^{k+1} = (k+1) Re zᵏ`, `∂₂ Re z^{k+1} = −(k+1) Im zᵏ`, `∂₁ Im z^{k+1} = (k+1) Im zᵏ`,
`∂₂ Im z^{k+1} = (k+1) Re zᵏ`. -/
theorem pderiv_planePow (k : ℕ) :
    pderiv 0 (planeRe (k + 1)) = ((k : ℝ) + 1) • planeRe k ∧
      pderiv 1 (planeRe (k + 1)) = -(((k : ℝ) + 1) • planeIm k) ∧
      pderiv 0 (planeIm (k + 1)) = ((k : ℝ) + 1) • planeIm k ∧
      pderiv 1 (planeIm (k + 1)) = ((k : ℝ) + 1) • planeRe k := by
  induction k with
  | zero => simp [planeRe_succ, planeIm_succ, pderiv_X]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e0 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℝ) = 1 := by simp [pderiv_X]
    have e1 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℝ) = 0 := by simp [pderiv_X]
    have e2 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℝ) = 0 := by simp [pderiv_X]
    have e3 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℝ) = 1 := by simp [pderiv_X]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [planeRe_succ (k + 1), planeIm_succ (k + 1)]
      simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, e0, e1, e2, e3, h1, h2, h3, h4]
      simp only [planeRe_succ k, planeIm_succ k, Algebra.smul_def, map_add, map_one, map_natCast]
      push_cast
      ring

/-- `Re zᵏ` and `Im zᵏ` are homogeneous of degree `k`. -/
theorem isHomogeneous_planePow (k : ℕ) :
    (planeRe k).IsHomogeneous k ∧ (planeIm k).IsHomogeneous k := by
  induction k with
  | zero => exact ⟨isHomogeneous_one _ _, isHomogeneous_zero _ _ _⟩
  | succ k ih =>
    have hX : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ
    rw [planeRe_succ, planeIm_succ, add_comm k 1]
    exact ⟨((hX 0).mul ih.1).sub ((hX 1).mul ih.2), ((hX 1).mul ih.1).add ((hX 0).mul ih.2)⟩

/-- **`Re zᵏ` is harmonic.** -/
theorem scalarLaplacian_planeRe (k : ℕ) : scalarLaplacian (planeRe k) = 0 := by
  rw [scalarLaplacian_apply, Fin.sum_univ_two]
  rcases k with _ | _ | k
  · simp
  · simp [planeRe_succ, pderiv_X]
  · rw [(pderiv_planePow (k + 1)).1, (pderiv_planePow (k + 1)).2.1, Derivation.map_smul, map_neg,
      Derivation.map_smul, (pderiv_planePow k).1, (pderiv_planePow k).2.2.2]
    module

/-- **`Im zᵏ` is harmonic.** -/
theorem scalarLaplacian_planeIm (k : ℕ) : scalarLaplacian (planeIm k) = 0 := by
  rw [scalarLaplacian_apply, Fin.sum_univ_two]
  rcases k with _ | _ | k
  · simp
  · simp [planeIm_succ, pderiv_X]
  · rw [(pderiv_planePow (k + 1)).2.2.1, (pderiv_planePow (k + 1)).2.2.2, Derivation.map_smul,
      Derivation.map_smul, (pderiv_planePow k).2.2.1, (pderiv_planePow k).2.1]
    module

theorem planeRe_mem_scalarHarmonicSubmodule (k : ℕ) : planeRe k ∈ scalarHarmonicSubmodule 2 k :=
  (mem_scalarHarmonicSubmodule _).mpr ⟨(isHomogeneous_planePow k).1, scalarLaplacian_planeRe k⟩

theorem planeIm_mem_scalarHarmonicSubmodule (k : ℕ) : planeIm k ∈ scalarHarmonicSubmodule 2 k :=
  (mem_scalarHarmonicSubmodule _).mpr ⟨(isHomogeneous_planePow k).2, scalarLaplacian_planeIm k⟩

/-- At `z = 1`: `Re zᵏ = 1`, `Im zᵏ = 0`. -/
theorem eval_planePow (k : ℕ) :
    eval ![1, 0] (planeRe k) = 1 ∧ eval ![1, 0] (planeIm k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [planeRe_succ, planeIm_succ, ih.1, ih.2]

/-- For `k ≥ 1`, `Re zᵏ` and `Im zᵏ` are linearly independent. -/
theorem linearIndependent_planePow {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℝ ![planeRe k, planeIm k] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have ha : a = 0 := by
    simpa [(eval_planePow (j + 1)).1, (eval_planePow (j + 1)).2] using congrArg (eval ![1, 0]) hab
  subst ha
  have hd := congrArg (fun p => eval ![1, 0] (pderiv 1 p)) hab
  simp only [zero_smul, zero_add, Derivation.map_smul, (pderiv_planePow j).2.2.2, map_zero] at hd
  simp only [smul_eval, (eval_planePow j).1] at hd
  refine ⟨rfl, ?_⟩
  have : ((j : ℝ) + 1) ≠ 0 := by positivity
  simpa [this] using hd

/-- For `k ≥ 1` the harmonics of degree `k` in the plane form a space of dimension `2`. -/
theorem finrank_scalarHarmonicSubmodule_two {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (scalarHarmonicSubmodule 2 k) = 2 := by
  rcases k with _ | _ | d
  · omega
  · exact finrank_scalarHarmonic_degree_one (by norm_num)
  · rw [finrank_scalarHarmonic_closedForm (by norm_num) d,
      show 2 + d + 1 = d + 2 + 1 by omega, Nat.choose_succ_self_right,
      show 2 + d - 1 = d + 1 by omega, Nat.choose_succ_self_right]
    omega

/-- **[Del07, Remark 1, p. 1053]**: for `k ≥ 1`, `{Re zᵏ, Im zᵏ}`, `z = x₁ + i x₂`, is a basis of the
harmonic polynomials of degree `k` in the plane. -/
def planeHarmonicBasis {k : ℕ} (hk : 1 ≤ k) :
    Module.Basis (Fin 2) ℝ (scalarHarmonicSubmodule 2 k) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := ![⟨planeRe k, planeRe_mem_scalarHarmonicSubmodule k⟩,
      ⟨planeIm k, planeIm_mem_scalarHarmonicSubmodule k⟩])
    (LinearIndependent.of_comp (scalarHarmonicSubmodule 2 k).subtype (by
      convert linearIndependent_planePow hk using 1
      ext i : 1
      fin_cases i <;> rfl))
    (by rw [Fintype.card_fin, finrank_scalarHarmonicSubmodule_two hk])

theorem planeHarmonicBasis_apply {k : ℕ} (hk : 1 ≤ k) (i : Fin 2) :
    (planeHarmonicBasis hk i : MvPolynomial (Fin 2) ℝ) = ![planeRe k, planeIm k] i := by
  rw [planeHarmonicBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases i <;> rfl

end ClassicalAnalysis

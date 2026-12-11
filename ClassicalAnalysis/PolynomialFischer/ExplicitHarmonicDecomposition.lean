/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PolynomialFischer.PseudoHarmonicFischer
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Explicit harmonic decompositions of `x₁³ + x₂³`

The harmonic decomposition `f = h₃ + r² h₁` of the cubic `x₁³ + x₂³` in two variables, computed
out: for the Laplacian (`h₃ = ¼x₁³ + ¼x₂³ − ¾x₁²x₂ − ¾x₁x₂²`, `h₁ = ¾(x₁ + x₂)`), for the
non-homogeneous `x₁ + x₂ + x₁³ + x₂³`, and for the pseudo-Laplacian `Δ̃ = −a₁⁻¹∂₁² + a₂⁻¹∂₂²` of
signature `(1, 1)`, with `r̃² = −a₁x₁² + a₂x₂²`; and the inverse of the Laplacian on `x₁³ + x₂³`
of the form `r² g'`, `g = r²h₃/16 + r⁴h₁/24`.  These are the worked examples of [BCRS89],
§§1, 4 and 5, where the REDUCE procedures `HHD`, `HD`, `HGHD` and `IL` print them; by the
uniqueness of the decompositions (`scalarHarmonicFischer_expansion_unique`,
`scalarAlmansi_unique`, `pseudoHarmonic_decomposition_unique`, `existsUnique_pseudoLaplacian_eq`)
each is *the* decomposition.

## Main results

* `sum_cubes_harmonic_decomposition`: `x₁³ + x₂³ = h₃ + r²h₁`, `hⱼ ∈ ℋⱼ`.
* `sum_cubes_add_linear_harmonic_expansion`: the expansion (2) of `x₁ + x₂ + x₁³ + x₂³`.
* `sum_cubes_pseudoHarmonic_decomposition`: `x₁³ + x₂³ = h̃₃ + r̃²h̃₁`, `Δ̃h̃ⱼ = 0`.
* `sum_cubes_laplacian_inverse`: `Δg = x₁³ + x₂³` with `g = r²g'` homogeneous of degree `5`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial

/-- Homogeneity of a product with the degree as a side goal. -/
theorem IsHomogeneous.mul_of_add_eq {σ : Type*} {p q : MvPolynomial σ ℝ} {a b d : ℕ}
    (hp : p.IsHomogeneous a) (hq : q.IsHomogeneous b) (h : a + b = d) :
    (p * q).IsHomogeneous d :=
  h ▸ hp.mul hq

/-- Homogeneity is kept by real multiples. -/
theorem IsHomogeneous.real_smul {σ : Type*} {p : MvPolynomial σ ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (c : ℝ) : (c • p).IsHomogeneous n := by
  rw [smul_eq_C_mul]
  exact hp.C_mul c

/-- Homogeneity of an explicit polynomial built from `C`, `X`, `0`, `1`, `+`, `−`, `*`, `^` and
real multiples. -/
macro (name := isHomogeneousTactic) "is_homogeneous" : tactic =>
  `(tactic| repeat' (first
    | with_reducible_and_instances apply IsHomogeneous.add
    | with_reducible_and_instances apply IsHomogeneous.sub
    | with_reducible_and_instances apply IsHomogeneous.neg
    | with_reducible_and_instances apply IsHomogeneous.real_smul
    | with_reducible_and_instances apply IsHomogeneous.mul_of_add_eq
    | with_reducible_and_instances exact isHomogeneous_X_pow _ _
    | with_reducible_and_instances exact isHomogeneous_X _ _
    | with_reducible_and_instances exact isHomogeneous_C _ _
    | with_reducible_and_instances exact isHomogeneous_one _ _
    | with_reducible_and_instances exact isHomogeneous_zero _ _ _
    | rfl))

/-- An identity of explicit real polynomials, checked pointwise: `MvPolynomial.funext`, then
`simp`. -/
macro (name := polyEvalTactic) "poly_eval" : tactic =>
  `(tactic| (apply MvPolynomial.funext; intro x; simp))

/-- `poly_eval`, closed by `ring`. -/
macro (name := polyFunextTactic) "poly_funext" : tactic =>
  `(tactic| (poly_eval; ring))

/-- Compute the second partial derivatives of an explicit polynomial. -/
macro (name := laplacianSimpTactic) "laplacian_simp" : tactic =>
  `(tactic| simp [ScalarHarmonic, scalarLaplacian_apply, polyLaplacian_apply, Fin.sum_univ_two,
    Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply])

/-! ### The Laplacian: `HHD` and `HD` -/

/-- The harmonic decomposition (1) of `x₁³ + x₂³` in `ℝ²`: `x₁³ + x₂³ = h₃ + r²h₁` with
`h₃ = ¼x₁³ + ¼x₂³ − ¾x₁²x₂ − ¾x₁x₂²` and `h₁ = ¾x₁ + ¾x₂`, both homogeneous harmonic. -/
theorem sum_cubes_harmonic_decomposition (h₃ h₁ : MvPolynomial (Fin 2) ℝ)
    (h₃_eq : h₃ = C (1 / 4) * X 0 ^ 3 + C (1 / 4) * X 1 ^ 3 - C (3 / 4) * X 0 ^ 2 * X 1 -
      C (3 / 4) * X 0 * X 1 ^ 2)
    (h₁_eq : h₁ = C (3 / 4) * X 0 + C (3 / 4) * X 1) :
    X 0 ^ 3 + X 1 ^ 3 = h₃ + scalarRadiusSq 2 * h₁ ∧
      h₃ ∈ scalarHarmonicSubmodule 2 3 ∧ h₁ ∈ scalarHarmonicSubmodule 2 1 := by
  subst h₃_eq h₁_eq
  refine ⟨?_, ?_, ?_⟩
  · (simp only [polyRadiusSq, Fin.sum_univ_two]; poly_funext)
  · rw [mem_scalarHarmonicSubmodule]
    exact ⟨by is_homogeneous, by laplacian_simp; poly_funext⟩
  · rw [mem_scalarHarmonicSubmodule]
    exact ⟨by is_homogeneous, by laplacian_simp⟩

/-- The harmonic expansion (2) of the non-homogeneous `x₁ + x₂ + x₁³ + x₂³` in `ℝ²`:
`h + r²h'` with `h = ¼x₂³ − ¾x₂²x₁ − ¾x₂x₁² + x₂ + ¼x₁³ + x₁` of degree at most `3` and
`h' = ¾x₂ + ¾x₁` of degree at most `1`, both harmonic. -/
theorem sum_cubes_add_linear_harmonic_expansion (h h' : MvPolynomial (Fin 2) ℝ)
    (h_eq : h = C (1 / 4) * X 1 ^ 3 - C (3 / 4) * X 1 ^ 2 * X 0 - C (3 / 4) * X 1 * X 0 ^ 2 +
      X 1 + C (1 / 4) * X 0 ^ 3 + X 0)
    (h'_eq : h' = C (3 / 4) * X 1 + C (3 / 4) * X 0) :
    X 0 + X 1 + X 0 ^ 3 + X 1 ^ 3 = h + scalarRadiusSq 2 * h' ∧
      (ScalarHarmonic h ∧ h.totalDegree ≤ 3) ∧ (ScalarHarmonic h' ∧ h'.totalDegree ≤ 1) := by
  subst h_eq h'_eq
  have h₃ : (C (1 / 4) * X 1 ^ 3 - C (3 / 4) * X 1 ^ 2 * X 0 - C (3 / 4) * X 1 * X 0 ^ 2 :
      MvPolynomial (Fin 2) ℝ) + C (1 / 4) * X 0 ^ 3 |>.IsHomogeneous 3 := by is_homogeneous
  have h₁ : (X 1 + X 0 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := by is_homogeneous
  have h₁' : (C (3 / 4) * X 1 + C (3 / 4) * X 0 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := by
    is_homogeneous
  refine ⟨by (simp only [polyRadiusSq, Fin.sum_univ_two]; poly_funext), ⟨?_, ?_⟩, ?_,
    h₁'.totalDegree_le⟩
  · laplacian_simp; poly_funext
  · rw [show (C (1 / 4) * X 1 ^ 3 - C (3 / 4) * X 1 ^ 2 * X 0 - C (3 / 4) * X 1 * X 0 ^ 2 + X 1 +
        C (1 / 4) * X 0 ^ 3 + X 0 : MvPolynomial (Fin 2) ℝ) =
        (C (1 / 4) * X 1 ^ 3 - C (3 / 4) * X 1 ^ 2 * X 0 - C (3 / 4) * X 1 * X 0 ^ 2 +
          C (1 / 4) * X 0 ^ 3) + (X 1 + X 0) by ring]
    exact (totalDegree_add _ _).trans
      (max_le h₃.totalDegree_le (h₁.totalDegree_le.trans (by norm_num)))
  · laplacian_simp

/-! ### The pseudo-Laplacian: `HGHD` -/

/-- The pseudo-harmonic decomposition of `x₁³ + x₂³` for signature `(p, q) = (1, 1)`,
`β = (−a₁, a₂)`, `aᵢ > 0`: `x₁³ + x₂³ = h̃₃ + r̃²h̃₁` with
`h̃₃ = (¾a₂²x₂²x₁ + ¼a₂a₁x₂³ + ¼a₂a₁x₁³ + ¾a₁²x₂x₁²)/(a₁a₂)` and
`h̃₁ = (−¾a₂x₁ + ¾a₁x₂)/(a₁a₂)`, both homogeneous with `Δ̃h̃ⱼ = 0`. -/
theorem sum_cubes_pseudoHarmonic_decomposition {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₃ h₁ : MvPolynomial (Fin 2) ℝ)
    (h₃_eq : h₃ = C (a₁ * a₂)⁻¹ * (C (3 / 4 * a₂ ^ 2) * X 1 ^ 2 * X 0 +
      C (1 / 4 * a₂ * a₁) * X 1 ^ 3 + C (1 / 4 * a₂ * a₁) * X 0 ^ 3 +
      C (3 / 4 * a₁ ^ 2) * X 1 * X 0 ^ 2))
    (h₁_eq : h₁ = C (a₁ * a₂)⁻¹ * (C (-(3 / 4) * a₂) * X 0 + C (3 / 4 * a₁) * X 1)) :
    X 0 ^ 3 + X 1 ^ 3 = h₃ + pseudoRadiusSq ![-a₁, a₂] * h₁ ∧
      (h₃.IsHomogeneous 3 ∧ pseudoLaplacian ![-a₁, a₂] h₃ = 0) ∧
        (h₁.IsHomogeneous 1 ∧ pseudoLaplacian ![-a₁, a₂] h₁ = 0) := by
  subst h₃_eq h₁_eq
  refine ⟨?_, ⟨by is_homogeneous, ?_⟩, ⟨by is_homogeneous, ?_⟩⟩
  · simp only [pseudoRadiusSq, Fin.sum_univ_two]; poly_eval
    field_simp
    ring
  · rw [pseudoLaplacian_apply]; laplacian_simp; poly_eval
    field_simp
    ring
  · rw [pseudoLaplacian_apply]; laplacian_simp

/-! ### The inverse of the Laplacian: `IL` -/

/-- The inverse of the Laplacian on `x₁³ + x₂³` in `ℝ²`:
`g = 3/64 x₂⁵ − 1/64 x₂⁴x₁ + 1/32 x₂³x₁² + 1/32 x₂²x₁³ − 1/64 x₂x₁⁴ + 3/64 x₁⁵` is homogeneous of
degree `5`, of the form `g = r²g'`, and `Δg = x₁³ + x₂³`. -/
theorem sum_cubes_laplacian_inverse (g : MvPolynomial (Fin 2) ℝ)
    (g_eq : g = C (3 / 64) * X 1 ^ 5 - C (1 / 64) * X 1 ^ 4 * X 0 + C (1 / 32) * X 1 ^ 3 * X 0 ^ 2 +
      C (1 / 32) * X 1 ^ 2 * X 0 ^ 3 - C (1 / 64) * X 1 * X 0 ^ 4 + C (3 / 64) * X 0 ^ 5) :
    g.IsHomogeneous 5 ∧ (∃ g', g = scalarRadiusSq 2 * g') ∧
      scalarLaplacian g = X 0 ^ 3 + X 1 ^ 3 := by
  subst g_eq
  refine ⟨by is_homogeneous, ⟨C (1 / 64) * (3 * X 0 ^ 3 - X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2 +
    3 * X 1 ^ 3), by (simp only [polyRadiusSq, Fin.sum_univ_two]; poly_funext)⟩, ?_⟩
  laplacian_simp
  poly_funext

end ClassicalAnalysis

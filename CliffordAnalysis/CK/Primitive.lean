/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.ConjugateHarmonic
public import CliffordAnalysis.CK.ProductLeibniz
public import ClassicalAnalysis.Algebra.PderivSurjective
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Primitives of monogenic polynomials

[BDS82, 20.3–20.5, pp. 166–167]: a monogenic function has monogenic primitives in every variable,
and so `G = ∂^α F` for some monogenic `F`, for every multi-index `α`. Here on `ℝ^{n+1}`, for
polynomials, `0 < n`.

## The argument

For a spatial variable `xⱼ`, with `G` monogenic and `∂ⱼ φ = G|_{x₀=0}`, `F = CK(φ)` has
`∂ⱼ F = CK(∂ⱼ φ) = G` (`ckSpatialPartialDerivative_ckExtension`, `ckExtension_unique`); `∂ⱼ` is onto
the Clifford polynomials since it is onto the scalar ones (`pderiv_surjective`). For `x₀`, the
source's Lemma 20.3, solving `D φ = −G|_{x₀=0}` (`exists_ckDirac_eq_zero_ckTimeDerivative_eq`, `D`
being onto the polynomials for `0 < n`). Iterating gives any word in the partial derivatives.

## Main results

* `polynomialPartialDerivative_surjective` — `∂ⱼ` is onto the Clifford polynomials.
* `exists_ckDirac_eq_zero_ckSpatialPartialDerivative_eq`,
  `exists_ckDirac_eq_zero_ckPartialDerivative_eq` — **monogenic primitives** in each variable.
* `exists_ckDirac_eq_zero_list_ckPartialDerivative_eq` — **`G = ∂_{v₁} ⋯ ∂_{vₖ} F`** with `F`
  monogenic, for any word, in particular `∂^α`.
* `exists_harmonic_eq_add` — **a harmonic polynomial is `F₁ + F₂`, `D F₁ = 0`, `D̄ F₂ = 0`**
  [BDS82, 28.2].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

open MvPolynomial

variable {n : ℕ}

/-- **`∂ⱼ` is onto the Clifford polynomials**: `id ⊗ ∂ⱼ` with `∂ⱼ` onto the scalar ones. -/
theorem polynomialPartialDerivative_surjective (j : Fin n) :
    Function.Surjective (polynomialPartialDerivative j : CliffordPolynomial n → CliffordPolynomial n) := by
  have h := LinearMap.lTensor_surjective (EuclideanCliffordAlgebra n)
    (g := (pderiv j : Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ)).toLinearMap)
    (by exact pderiv_surjective j)
  exact h

/-- **A monogenic polynomial has a monogenic `xⱼ`-primitive** [BDS82, 20.4, p. 167]: with
`∂ⱼ φ = G|_{x₀=0}`, `∂ⱼ CK(φ) = CK(∂ⱼ φ) = G`. -/
theorem exists_ckDirac_eq_zero_ckSpatialPartialDerivative_eq (j : Fin n) {G : CKPolynomial n}
    (hG : ckDirac G = 0) :
    ∃ F, ckDirac F = 0 ∧ ckSpatialPartialDerivative j F = G := by
  obtain ⟨φ, hφ⟩ := polynomialPartialDerivative_surjective j (ckBoundaryEval G)
  refine ⟨ckExtension φ, ckDirac_ckExtension φ, ?_⟩
  rw [ckSpatialPartialDerivative_ckExtension, hφ]
  exact (ckExtension_unique _ G hG rfl).symm

/-- **Monogenic primitives in every variable** [BDS82, 20.3–20.4, pp. 166–167], `0 < n`: `x₀` by
`exists_ckDirac_eq_zero_ckTimeDerivative_eq`, `xⱼ` by the above. -/
theorem exists_ckDirac_eq_zero_ckPartialDerivative_eq (hn : 0 < n) (v : Option (Fin n))
    {G : CKPolynomial n} (hG : ckDirac G = 0) :
    ∃ F, ckDirac F = 0 ∧ ckPartialDerivative v F = G := by
  cases v with
  | none => exact exists_ckDirac_eq_zero_ckTimeDerivative_eq hn hG
  | some j => exact exists_ckDirac_eq_zero_ckSpatialPartialDerivative_eq j hG

/-- **`G = ∂^α F` with `F` monogenic** [BDS82, 20.5, p. 167], `0 < n`: for any word
`∂_{v₁} ⋯ ∂_{vₖ}` in the partial derivatives, `∂^α` among them, by taking primitives one letter at a
time. -/
theorem exists_ckDirac_eq_zero_list_ckPartialDerivative_eq (hn : 0 < n) (L : List (Option (Fin n)))
    {G : CKPolynomial n} (hG : ckDirac G = 0) :
    ∃ F, ckDirac F = 0 ∧ (L.map ckPartialDerivative).foldr (fun D H => D H) F = G := by
  induction L generalizing G with
  | nil => exact ⟨G, hG, rfl⟩
  | cons v L ih =>
      obtain ⟨Ψ, hΨ, hΨG⟩ := exists_ckDirac_eq_zero_ckPartialDerivative_eq hn v hG
      obtain ⟨F, hF, hFΨ⟩ := ih hΨ
      exact ⟨F, hF, by simp [hFΨ, hΨG]⟩

/-! ## Harmonic polynomials as sums -/

/-- `D̄` commutes with real scalars. -/
theorem ckConjugateDirac_real_smul (c : ℝ) (f : CKPolynomial n) :
    ckConjugateDirac (c • f) = c • ckConjugateDirac f := by
  unfold ckConjugateDirac
  have htime : ckTimeDerivative (c • f) = c • ckTimeDerivative f :=
    ((ckTimeDerivative (n := n)).restrictScalars ℝ).map_smul c f
  rw [htime, ckSpatialDirac_real_smul, smul_sub]

/-- `D̄` is additive under subtraction. -/
theorem ckConjugateDirac_sub (f g : CKPolynomial n) :
    ckConjugateDirac (f - g) = ckConjugateDirac f - ckConjugateDirac g := by
  simp only [ckConjugateDirac, map_sub, ckSpatialDirac_sub]
  abel

/-- **A harmonic polynomial is a sum of a left monogenic and a left anti-monogenic one**
[BDS82, 28.2, Lemma 1, p. 215], `0 < n`: `F = F₁ + F₂` with `(∂₀ + D) F₁ = 0` and `(∂₀ − D) F₂ = 0`.
`g = D̄ F` is monogenic (`D D̄ = Δ`); a monogenic `h` with `∂₀ h = g` (20.3) has `D̄ h = 2 ∂₀ h = 2 g`,
so `F₁ = h/2`, `F₂ = F − h/2`. -/
theorem exists_harmonic_eq_add (hn : 0 < n) {F : CKPolynomial n} (hF : ckLaplacian F = 0) :
    ∃ F₁ F₂, F = F₁ + F₂ ∧ ckDirac F₁ = 0 ∧ ckConjugateDirac F₂ = 0 := by
  have hg : ckDirac (ckConjugateDirac F) = 0 := by rw [ckDirac_ckConjugateDirac, hF]
  obtain ⟨h, hh, hht⟩ := exists_ckDirac_eq_zero_ckTimeDerivative_eq hn hg
  have hbar : ckConjugateDirac h = (2 : ℝ) • ckConjugateDirac F := by
    have hs : ckSpatialDirac h = -ckTimeDerivative h := by
      rw [ckDirac] at hh; exact eq_neg_of_add_eq_zero_right hh
    rw [ckConjugateDirac, hs, sub_neg_eq_add, hht, two_smul]
  refine ⟨(2 : ℝ)⁻¹ • h, F - (2 : ℝ)⁻¹ • h, by abel, ?_, ?_⟩
  · rw [ckDirac_real_smul, hh, smul_zero]
  · rw [ckConjugateDirac_sub, ckConjugateDirac_real_smul, hbar, smul_smul,
      inv_mul_cancel₀ (two_ne_zero), one_smul, sub_self]

end CliffordAnalysis

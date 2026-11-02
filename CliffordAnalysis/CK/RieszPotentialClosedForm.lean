/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.HarmonicScalarPart
public import CliffordAnalysis.CK.RieszPotential
public import CliffordAnalysis.Scalar.Almansi

/-!
# The harmonic potentials of the Fueter polynomials in closed form

[Del07, (3.4)–(3.6), p. 1055]. For `|α| = k`, the Fueter polynomial `V_α` (the CK extension of
`x^α`, `ckFueterMonomial 1 α`) is `D̄ H̃_α` for a unique solid harmonic `H̃_α` of degree `k + 1`
(`CK/RieszBasis.lean`, `rieszPotentialFamily`), with scalar part `u_α = ∂₀ H̃_α` and vector part
`v_α = −∂_x H̃_α`. Here, with `Δ_x` the Laplacian in the spatial variables:

* `rieszPotentialFamily_inl_eq_closedForm` — (3.5): `H̃_α = ∑ₗ x₀^{2l+1}/(2l+1)! (−Δ_x)ˡ x^α`
  (`rieszPotentialClosedForm`);
* `ckCoord_empty_ckFueterMonomial` — (3.4): `u_α = ∑ₗ x₀^{2l}/(2l)! (−Δ_x)ˡ x^α`
  (`rieszScalarClosedForm`);
* `ckCoord_singleton_ckFueterMonomial` — (3.6), coordinatewise: the `eⱼ`-coordinate of `V_α` is
  `−∑ₗ x₀^{2l+1}/(2l+1)! ∂ⱼ (−Δ_x)ˡ x^α`.

(3.5) is printed with `x^{2l+1}`, the subscript of `x₀` missing: `x` is the paravector
`x₀ + x̲` there, and `H̃_α` is real-valued, as (3.4) and (3.6) show; `x₀^{2l+1}` is meant. As
printed it fails already at `k = 0`, where the sum is `x` itself, whose `e₁`-coordinate `x₁` no
real polynomial has (`ofMvPolynomial_ne_printedRieszPotential`).

## The argument

The candidate is harmonic: `∂₀²` lowers `x₀^{2l+1}/(2l+1)!` to `x₀^{2l−1}/(2l−1)!`, so `∂₀² H̃`
and `Δ_x H̃` cancel term by term (`sum_pderiv_pderiv_rieszPotentialClosedForm`), up to
`(−Δ_x)^{k+1} x^α = 0` (`scalarLaplacian_iterate_eq_zero`); it is homogeneous of degree `k + 1`
(`isHomogeneous_rieszPotentialClosedForm`). So `D̄ H̃` is monogenic, and at `x₀ = 0` it is
`∂₀ H̃ = x^α`, the odd powers of `x₀` vanishing there; by the uniqueness of the CK extension
`D̄ H̃ = V_α` (`ckConjugateDirac_rieszPotentialClosedForm`), and by the injectivity of `D̄` on solid
harmonics `H̃` is the potential. (3.4) and (3.6) are then the coordinates of `D̄ H̃`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-- `Δᵃ` kills a homogeneous polynomial of degree `d < 2a`. -/
theorem scalarLaplacian_iterate_eq_zero {d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) {a : ℕ} (ha : d < 2 * a) : scalarLaplacian^[a] p = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = d / 2 + 1 + b := ⟨a - (d / 2 + 1), by omega⟩
  rw [add_comm, Function.iterate_add_apply, Function.iterate_succ_apply',
    scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (hp.scalarLaplacian_iterate (d / 2))
      (by omega)]
  exact Function.iterate_fixed (map_zero _) b

/-- **The harmonic potential of `V_α` in closed form** [Del07, (3.5), p. 1055]:
`H̃_α = ∑ₗ x₀^{2l+1}/(2l+1)! (−Δ_x)ˡ x^α`. -/
def rieszPotentialClosedForm (k : ℕ) (α : Fin n →₀ ℕ) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ l ∈ Finset.range (k + 1), C ((-1) ^ l / ((2 * l + 1).factorial : ℝ)) * X none ^ (2 * l + 1) *
    rename some (scalarLaplacian^[l] (monomial α 1))

/-- `∂₀ (x₀^{m+1} f(x)) = (m + 1) x₀ᵐ f(x)`. -/
theorem pderiv_none_X_pow_mul_rename (m : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    pderiv none (X none ^ (m + 1) * rename some f) =
      C ((m : ℝ) + 1) * X none ^ m * rename some f := by
  rw [Derivation.leibniz, pderiv_none_rename_some, smul_zero, zero_add, Derivation.leibniz_pow,
    pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one, add_tsub_cancel_right]
  rw [nsmul_eq_mul, show (C ((m : ℝ) + 1) : MvPolynomial (Option (Fin n)) ℝ) = ((m + 1 : ℕ) : _) by
    simp [map_add, map_natCast]]
  push_cast
  ring

/-- `∂ⱼ (x₀ᵐ f(x)) = x₀ᵐ ∂ⱼ f(x)`. -/
theorem pderiv_some_X_pow_mul_rename (j : Fin n) (m : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    pderiv (some j) (X none ^ m * rename some f) = X none ^ m * rename some (pderiv j f) := by
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne (Option.some_ne_none j).symm,
    pderiv_rename (Option.some_injective _)]

/-- `Δ_x (c x₀ᵐ f(x)) = c x₀ᵐ Δf(x)`. -/
theorem sum_pderiv_some_C_mul_X_pow_mul_rename (c : ℝ) (m : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    ∑ j : Fin n, pderiv (some j) (pderiv (some j) (C c * X none ^ m * rename some f)) =
      C c * X none ^ m * rename some (scalarLaplacian f) := by
  simp only [mul_assoc, pderiv_C_mul, pderiv_some_X_pow_mul_rename, ← Finset.mul_sum, ← map_sum,
    scalarLaplacian_apply]

/-- The scalar part `u_α = ∑ₗ x₀^{2l}/(2l)! (−Δ_x)ˡ x^α` of `V_α` [Del07, (3.4), p. 1055]. -/
def rieszScalarClosedForm (k : ℕ) (α : Fin n →₀ ℕ) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ l ∈ Finset.range (k + 1), C ((-1) ^ l / ((2 * l).factorial : ℝ)) * X none ^ (2 * l) *
    rename some (scalarLaplacian^[l] (monomial α 1))

/-- `∂₀ H̃_α = u_α`. -/
theorem pderiv_none_rieszPotentialClosedForm (k : ℕ) (α : Fin n →₀ ℕ) :
    pderiv none (rieszPotentialClosedForm k α) = rieszScalarClosedForm k α := by
  rw [rieszPotentialClosedForm, rieszScalarClosedForm, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, pderiv_C_mul, pderiv_none_X_pow_mul_rename, ← mul_assoc, ← mul_assoc, ← map_mul]
  congr 3
  rw [Nat.factorial_succ]
  push_cast
  have h : ((2 * l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

/-- `∂₀ u_α = −∑_{l<k} x₀^{2l+1}/(2l+1)! (−Δ_x)^{l+1} x^α`. -/
theorem pderiv_none_rieszScalarClosedForm (k : ℕ) (α : Fin n →₀ ℕ) :
    pderiv none (rieszScalarClosedForm k α) =
      -∑ l ∈ Finset.range k, C ((-1) ^ l / ((2 * l + 1).factorial : ℝ)) * X none ^ (2 * l + 1) *
        rename some (scalarLaplacian^[l + 1] (monomial α 1)) := by
  rw [rieszScalarClosedForm, map_sum, Finset.sum_range_succ', ← Finset.sum_neg_distrib]
  simp only [mul_zero, pow_zero, mul_one, pderiv_C_mul, pderiv_none_rename_some, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, pderiv_C_mul, show 2 * (l + 1) = (2 * l + 1) + 1 by ring,
    pderiv_none_X_pow_mul_rename, ← mul_assoc, ← mul_assoc, ← map_mul, ← neg_mul, ← neg_mul,
    ← map_neg]
  congr 3
  rw [Nat.factorial_succ]
  push_cast
  have h : ((2 * l + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  ring

/-- **`H̃_α` is harmonic** in the `n + 1` variables. -/
theorem sum_pderiv_pderiv_rieszPotentialClosedForm {k : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree = k) :
    ∑ v, pderiv v (pderiv v (rieszPotentialClosedForm k α)) = 0 := by
  have hhom : (monomial α (1 : ℝ)).IsHomogeneous k :=
    isHomogeneous_monomial _ (by rw [← hα, Finsupp.degree])
  rw [Fintype.sum_option, pderiv_none_rieszPotentialClosedForm,
    pderiv_none_rieszScalarClosedForm, rieszPotentialClosedForm]
  simp only [map_sum]
  rw [Finset.sum_comm]
  simp only [sum_pderiv_some_C_mul_X_pow_mul_rename, ← Function.iterate_succ_apply' scalarLaplacian]
  rw [Finset.sum_range_succ, scalarLaplacian_iterate_eq_zero hhom (a := k + 1) (by omega)]
  simp

/-- `H̃_α` is homogeneous of degree `k + 1`. -/
theorem isHomogeneous_rieszPotentialClosedForm {k : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree = k) :
    (rieszPotentialClosedForm k α).IsHomogeneous (k + 1) := by
  have hhom : (monomial α (1 : ℝ)).IsHomogeneous k :=
    isHomogeneous_monomial _ (by rw [← hα, Finsupp.degree])
  refine IsHomogeneous.sum _ _ _ fun l _ => ?_
  by_cases hl : k < 2 * l
  · rw [scalarLaplacian_iterate_eq_zero hhom hl, map_zero, mul_zero]
    exact isHomogeneous_zero _ _ _
  · have h := ((isHomogeneous_C (Option (Fin n))
        ((-1) ^ l / ((2 * l + 1).factorial : ℝ))).mul
        ((isHomogeneous_X ℝ none).pow (2 * l + 1))).mul
      ((hhom.scalarLaplacian_iterate l).rename_isHomogeneous (f := some))
    convert h using 1
    omega

/-- `H̃_α` is a solid harmonic of degree `k + 1`. -/
theorem rieszPotentialClosedForm_mem_solidHarmonicSubmodule {k : ℕ} (α : HomogeneousExponent n k) :
    rieszPotentialClosedForm k α.1 ∈ solidHarmonicSubmodule n (k + 1) :=
  mem_solidHarmonicSubmodule.2 ⟨isHomogeneous_rieszPotentialClosedForm α.2,
    sum_pderiv_pderiv_rieszPotentialClosedForm α.2⟩

/-- `x₀^{m+1}` vanishes at `x₀ = 0`. -/
theorem ckBoundaryScalarEval_X_none_pow_succ (m : ℕ) :
    ckBoundaryScalarEval n (X none ^ (m + 1)) = 0 := by
  rw [pow_succ, ckBoundaryScalarEval_mul, ckBoundaryScalarEval_X_none, mul_zero]

/-- At `x₀ = 0`, `u_α = x^α`. -/
theorem ckBoundaryScalarEval_rieszScalarClosedForm (k : ℕ) (α : Fin n →₀ ℕ) :
    ckBoundaryScalarEval n (rieszScalarClosedForm k α) = monomial α 1 := by
  rw [rieszScalarClosedForm, map_sum, Finset.sum_range_succ']
  simp [ckBoundaryScalarEval_mul, show ∀ x : ℕ, 2 * (x + 1) = 2 * x + 1 + 1 from fun x => by ring,
    ckBoundaryScalarEval_X_none_pow_succ]

/-- At `x₀ = 0`, `∂ⱼ H̃_α = 0`. -/
theorem ckBoundaryScalarEval_pderiv_some_rieszPotentialClosedForm (k : ℕ) (α : Fin n →₀ ℕ)
    (j : Fin n) : ckBoundaryScalarEval n (pderiv (some j) (rieszPotentialClosedForm k α)) = 0 := by
  rw [rieszPotentialClosedForm, map_sum, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [mul_assoc, pderiv_C_mul, pderiv_some_X_pow_mul_rename, ckBoundaryScalarEval_mul,
    ckBoundaryScalarEval_mul, ckBoundaryScalarEval_X_none_pow_succ, zero_mul, mul_zero]

/-- **`D̄ H̃_α = V_α`**: the CK extension of `x^α`, by uniqueness from its value at `x₀ = 0`. -/
theorem ckConjugateDirac_rieszPotentialClosedForm {k : ℕ} (α : HomogeneousExponent n k) :
    ckConjugateDirac (CKPolynomial.ofMvPolynomial (rieszPotentialClosedForm k α.1)) =
      ckFueterMonomial 1 α.1 := by
  have hmem := ckConjugateDiracScalarLinearMap_mem
    (rieszPotentialClosedForm_mem_solidHarmonicSubmodule α)
  rw [ckConjugateDiracScalarLinearMap_apply, mem_paravectorMonogenicSubmodule] at hmem
  refine ckExtension_unique _ _ hmem.2 ?_
  rw [ckConjugateDirac_ofMvPolynomial, map_sub, map_sum, CKPolynomial.ofMvPolynomial,
    ckBoundaryEval_tmul, pderiv_none_rieszPotentialClosedForm,
    ckBoundaryScalarEval_rieszScalarClosedForm]
  simp only [ckBoundaryEval_tmul, ckBoundaryScalarEval_pderiv_some_rieszPotentialClosedForm]
  simp [CliffordPolynomial.tmul]

/-- **The harmonic potential of `V_α` in closed form** [Del07, (3.5), p. 1055]: for `|α| = k`,
the solid harmonic `H̃_α` of degree `k + 1` with `D̄ H̃_α = V_α` is
`∑ₗ x₀^{2l+1}/(2l+1)! (−Δ_x)ˡ x^α`. -/
theorem rieszPotentialFamily_inl_eq_closedForm {k : ℕ} (α : HomogeneousExponent n k) :
    (rieszPotentialFamily n k (Sum.inl α) : MvPolynomial (Option (Fin n)) ℝ) =
      rieszPotentialClosedForm k α.1 :=
  solidHarmonicEquivParavectorMonogenic_symm_eq _
    (rieszPotentialClosedForm_mem_solidHarmonicSubmodule α)
    (ckConjugateDirac_rieszPotentialClosedForm α)

/-- **The printed (3.5) fails** [Del07, (3.5), p. 1055]: with `x = x₀ + x̲` the paravector, as
printed, `∑ₗ x^{2l+1}/(2l+1)! (−Δ_x)ˡ x^α` is, for `|α| = 0` and `n ≥ 1`, not a real polynomial
(in particular not `H̃_α`): at `k = 0` it is `x`, whose `e₁`-coordinate is `x₁ ≠ 0`. -/
theorem ofMvPolynomial_ne_printedRieszPotential (hn : 0 < n) (α : HomogeneousExponent n 0)
    (H : MvPolynomial (Option (Fin n)) ℝ) :
    CKPolynomial.ofMvPolynomial H ≠
      ∑ l ∈ Finset.range (0 + 1), CKPolynomial.ofMvPolynomial
        (C ((-1) ^ l / ((2 * l + 1).factorial : ℝ))) * ckPosition n ^ (2 * l + 1) *
          CKPolynomial.ofMvPolynomial (rename some (scalarLaplacian^[l] (monomial α.1 1))) := by
  classical
  intro h
  have hα : α.1 = 0 := (Finsupp.degree_eq_zero_iff _).1 α.2
  have h1 := congrArg (ckCoord {(⟨0, hn⟩ : Fin n)}) h
  have hone : CKPolynomial.ofMvPolynomial (1 : MvPolynomial (Option (Fin n)) ℝ) = 1 := rfl
  simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, hα, mul_zero, pow_one,
    Nat.factorial_one, Nat.cast_one, pow_zero, div_one, map_one, one_mul, mul_one, ← C_apply,
    hone] at h1
  rw [CKPolynomial.ofMvPolynomial, ckCoord_tmul, euclideanCliffordBasis_repr_one_eq_single,
    ckPosition, map_add, CKPolynomial.ofMvPolynomial, ckCoord_tmul,
    euclideanCliffordBasis_repr_one_eq_single, map_sum] at h1
  simp [ckCoord_tmul, euclideanCliffordBasis_repr_generator, Finsupp.single_apply] at h1
  exact X_ne_zero _ h1.symm

/-- **The scalar part of `V_α`** [Del07, (3.4), p. 1055]: `u_α = ∑ₗ x₀^{2l}/(2l)! (−Δ_x)ˡ x^α`. -/
theorem ckCoord_empty_ckFueterMonomial {k : ℕ} (α : HomogeneousExponent n k) :
    ckCoord ∅ (ckFueterMonomial 1 α.1) = rieszScalarClosedForm k α.1 := by
  rw [← ckConjugateDirac_rieszPotentialClosedForm α,
    ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField, ckCoord_empty_ckParavectorField,
    rieszField_none, ckGradient, pderiv_none_rieszPotentialClosedForm]

/-- **[Del07, Lemma 3.1], p. 1056**, in degree `0`: the single scalar part `u₀ = 1` is linearly
independent. -/
theorem linearIndependent_ckCoord_empty_ckFueterMonomial_zero :
    LinearIndependent ℝ fun α : HomogeneousExponent n 0 => ckCoord ∅ (ckFueterMonomial 1 α.1) := by
  have : Subsingleton (HomogeneousExponent n 0) := ⟨fun a b => Subtype.ext (by
    rw [(Finsupp.degree_eq_zero_iff a.1).mp a.2, (Finsupp.degree_eq_zero_iff b.1).mp b.2])⟩
  rw [linearIndependent_subsingleton_index_iff]
  intro α
  rw [ckCoord_empty_ckFueterMonomial, (Finsupp.degree_eq_zero_iff α.1).mp α.2]
  simp [rieszScalarClosedForm]

/-- **The vector part of `V_α`** [Del07, (3.6), p. 1055]: its `eⱼ`-coordinate is
`−∑ₗ x₀^{2l+1}/(2l+1)! ∂ⱼ (−Δ_x)ˡ x^α`. -/
theorem ckCoord_singleton_ckFueterMonomial {k : ℕ} (α : HomogeneousExponent n k) (j : Fin n) :
    ckCoord {j} (ckFueterMonomial 1 α.1) =
      -∑ l ∈ Finset.range (k + 1), C ((-1) ^ l / ((2 * l + 1).factorial : ℝ)) *
        X none ^ (2 * l + 1) * rename some (pderiv j (scalarLaplacian^[l] (monomial α.1 1))) := by
  rw [← ckConjugateDirac_rieszPotentialClosedForm α,
    ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField, ckCoord_singleton_ckParavectorField,
    rieszField_some, ckGradient, rieszPotentialClosedForm, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, pderiv_C_mul, pderiv_some_X_pow_mul_rename, mul_assoc]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FueterMonomial
public import CliffordAnalysis.CK.RieszSystem
public import CliffordAnalysis.Polynomial.PolymonogenicFischer

/-!
# The CK extension of real data is paravector-valued

For a real polynomial `p` on `ℝⁿ`, the CK extension of `p` takes its values in
`span {1, e₁, …, eₙ}`: it is `F₀ + ∑ⱼ eⱼ Fⱼ` with real polynomials `Fⱼ` on `ℝ^{n+1}`
(`exists_ckExtension_ofMvPolynomial_eq_ckParavectorField`).  This is [BDS82, 14.9, p. 112], there
for real-analytic `f`, here for polynomials.  In particular the Fueter polynomials with coefficient
`1` are paravector-valued (`exists_ckFueterMonomial_one_eq_ckParavectorField`), which is
[BDS82, 11.2.7 (ii), p. 70] for the polynomials `V_α`.

## The argument

The CK series is `∑ⱼ cⱼ x₀ʲ Dʲ p`.  Since `D² = −Δ` and `Δ` preserves real polynomials,
`D^{2k} p = (−1)^k Δ^k p` is real (`polynomialDiracIterate_two_mul_ofMvPolynomial`), and
`D^{2k+1} p = ∑ᵢ eᵢ ∂ᵢ ((−1)^k Δ^k p)` is a vector (`polynomialDirac_ofMvPolynomial`, in
`Polynomial/HarmonicScalarPart.lean`).  Both the lift to `ℝ^{n+1}` and multiplication by the real
factor `cⱼ x₀ʲ` act on the polynomial factor only, so every term of the series, and hence the sum, is paravector-valued
(`ckSeriesTerm_ofMvPolynomial_mem_range`).
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- `Δ^k` on a real polynomial is the real `Δ^k`. -/
theorem polynomialLaplacian_iterate_ofMvPolynomial (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian^[k] (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarLaplacian^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, polynomialLaplacian_ofMvPolynomial,
        Function.iterate_succ_apply']

/-- `D^{2k} p = (−1)^k Δ^k p` is real for real `p`. -/
theorem polynomialDiracIterate_two_mul_ofMvPolynomial (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    polynomialDiracIterate (2 * k) (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (((-1 : ℝ) ^ k) • scalarLaplacian^[k] p) := by
  rw [polynomialDiracIterate_two_mul, polynomialLaplacian_iterate_ofMvPolynomial,
    CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.ofMvPolynomial,
    CliffordPolynomial.tmul, CliffordPolynomial.tmul, TensorProduct.tmul_smul]

/-- A real polynomial on `ℝ^{n+1}`, as a CK polynomial, is a paravector field. -/
theorem ckTmul_one_mem_range (q : MvPolynomial (Option (Fin n)) ℝ) :
    CKPolynomial.tmul 1 q ∈ LinearMap.range (ckParavectorLinearMap n) :=
  ⟨fun o => o.elim q fun _ => 0, by
    show ckParavectorField (fun o => o.elim q fun _ => 0) = _
    simp [ckParavectorField, CKPolynomial.ofMvPolynomial, CKPolynomial.tmul]⟩

/-- Every term `cⱼ x₀ʲ Dʲ p` of the CK series of a real polynomial is paravector-valued. -/
theorem ckSeriesTerm_ofMvPolynomial_mem_range (j : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    ckSeriesTerm j (CliffordPolynomial.ofMvPolynomial p) ∈
      LinearMap.range (ckParavectorLinearMap n) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [ckSeriesTerm, polynomialDiracIterate_two_mul_ofMvPolynomial,
      CliffordPolynomial.ofMvPolynomial, ckBoundaryLift_tmul, ckScalarPolynomialMul_tmul]
    exact ckTmul_one_mem_range _
  · rw [ckSeriesTerm, polynomialDiracIterate, polynomialDiracIterate_two_mul_ofMvPolynomial,
      polynomialDirac_ofMvPolynomial, map_sum, map_sum]
    obtain ⟨F, hF⟩ : ∃ F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ,
        F = fun o => o.elim 0 fun i => ckSeriesScalar (2 * k + 1) *
          MvPolynomial.rename (fun i : Fin n => some i)
            (MvPolynomial.pderiv i (((-1 : ℝ) ^ k) • scalarLaplacian^[k] p)) := ⟨_, rfl⟩
    refine ⟨F, ?_⟩
    show ckParavectorField F = _
    subst hF
    simp only [ckParavectorField, Option.elim, CKPolynomial.ofMvPolynomial, CKPolynomial.tmul,
      TensorProduct.tmul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ckBoundaryLift_tmul, ckScalarPolynomialMul_tmul]

/-- **The CK extension of real data is paravector-valued** [BDS82, 14.9, p. 112]: for a real
polynomial `p`, `CK(p) = F₀ + ∑ⱼ eⱼ Fⱼ` with real polynomials `Fⱼ`. -/
theorem ckExtension_ofMvPolynomial_mem_range (p : MvPolynomial (Fin n) ℝ) :
    ckExtension (CliffordPolynomial.ofMvPolynomial p) ∈
      LinearMap.range (ckParavectorLinearMap n) := by
  rw [ckExtension_eq_sum]
  exact Submodule.sum_mem _ fun j _ => ckSeriesTerm_ofMvPolynomial_mem_range j p

/-- `CK(p) = F₀ + ∑ⱼ eⱼ Fⱼ` for real `p`, as an equation with `ckParavectorField`. -/
theorem exists_ckExtension_ofMvPolynomial_eq_ckParavectorField (p : MvPolynomial (Fin n) ℝ) :
    ∃ F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ,
      ckExtension (CliffordPolynomial.ofMvPolynomial p) = ckParavectorField F :=
  let ⟨F, hF⟩ := ckExtension_ofMvPolynomial_mem_range p
  ⟨F, hF.symm⟩

/-- **The Fueter polynomials are paravector-valued** [BDS82, 11.2.7 (ii), p. 70]: `V_α`, the CK
extension of `x^α`, is `F₀ + ∑ⱼ eⱼ Fⱼ` with real polynomials `Fⱼ`. -/
theorem exists_ckFueterMonomial_one_eq_ckParavectorField (α : Fin n →₀ ℕ) :
    ∃ F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ,
      ckFueterMonomial 1 α = ckParavectorField F :=
  exists_ckExtension_ofMvPolynomial_eq_ckParavectorField (MvPolynomial.monomial α 1)

end CliffordAnalysis

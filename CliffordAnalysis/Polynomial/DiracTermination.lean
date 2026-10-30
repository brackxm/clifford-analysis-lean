/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.DiracIterate
public import CliffordAnalysis.Polynomial.HomogeneousDirac

/-!
# Termination of iterated polynomial Dirac differentiation

Repeated Dirac differentiation of a Clifford-valued polynomial eventually
vanishes.  The proof uses the finite homogeneous decomposition of the scalar
polynomial tensor factor and the fact that the Dirac operator lowers homogeneous
degree by one.  The resulting nilpotence index is what the polynomial
Cauchy–Kovalevskaya extension truncates at.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- Iterated polynomial Dirac differentiation preserves finite sums. -/
theorem polynomialDiracIterate_add
    {n : ℕ} (j : ℕ) (f g : CliffordPolynomial n) :
    polynomialDiracIterate j (f + g) =
      polynomialDiracIterate j f + polynomialDiracIterate j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialDiracIterate_succ, polynomialDiracIterate_succ,
        polynomialDiracIterate_succ, ih, polynomialDirac_add]

@[simp]
theorem polynomialDiracIterate_zero_value
    {n : ℕ} (j : ℕ) :
    polynomialDiracIterate j (0 : CliffordPolynomial n) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialDiracIterate_succ, ih, polynomialDirac_zero]

/-- Iterated polynomial Dirac differentiation commutes with a finite sum. -/
theorem polynomialDiracIterate_sum
    {n : ℕ} {ι : Type*} (j : ℕ) (s : Finset ι)
    (f : ι → CliffordPolynomial n) :
    polynomialDiracIterate j (∑ i ∈ s, f i) =
      ∑ i ∈ s, polynomialDiracIterate j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        polynomialDiracIterate_add, ih]

/-- The polynomial Dirac operator vanishes on degree-zero homogeneous data. -/
theorem polynomialDirac_eq_zero_of_mem_homogeneous_zero
    {n : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n 0) :
    polynomialDirac f = 0 := by
  classical
  rw [polynomialDirac_eq_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero i hf]
  simp

/-- The `j`th iterated Dirac derivative of degree-`k` homogeneous data lies in
degree `k-j`. -/
theorem polynomialDiracIterate_mem_homogeneous
    {n k : ℕ} (j : ℕ) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialDiracIterate j f ∈ homogeneousCliffordSubmodule n (k - j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
      rw [polynomialDiracIterate_succ]
      have h := polynomialDirac_mem_homogeneous (n := n) (k := k - j) ih
      simpa [Nat.sub_sub] using h

/-- A degree-`k` homogeneous Clifford polynomial is killed by `k+1` Dirac
derivatives. -/
theorem polynomialDiracIterate_succ_degree_eq_zero
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialDiracIterate (k + 1) f = 0 := by
  rw [polynomialDiracIterate_succ]
  apply polynomialDirac_eq_zero_of_mem_homogeneous_zero
  simpa using polynomialDiracIterate_mem_homogeneous (j := k) hf

/-- Once an iterated Dirac derivative vanishes, every later iterate also vanishes. -/
theorem polynomialDiracIterate_eq_zero_add
    {n j : ℕ} {f : CliffordPolynomial n}
    (h : polynomialDiracIterate j f = 0) (r : ℕ) :
    polynomialDiracIterate (j + r) f = 0 := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
      rw [Nat.add_succ, polynomialDiracIterate_succ, ih,
        polynomialDirac_zero]

/-- Vanishing of an iterate propagates to every larger index. -/
theorem polynomialDiracIterate_eq_zero_of_le
    {n j N : ℕ} {f : CliffordPolynomial n}
    (h : polynomialDiracIterate j f = 0) (hjn : j ≤ N) :
    polynomialDiracIterate N f = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjn
  exact polynomialDiracIterate_eq_zero_add h r

/-- A pure tensor is killed after one more Dirac derivative than the total
degree of its scalar polynomial factor. -/
theorem polynomialDiracIterate_tmul_totalDegree_succ_eq_zero
    {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialDiracIterate (p.totalDegree + 1)
        (CliffordPolynomial.tmul a p) = 0 := by
  classical
  let d := p.totalDegree
  change polynomialDiracIterate (d + 1)
      (CliffordPolynomial.tmul a p) = 0
  have hp :
      (∑ i ∈ Finset.range (d + 1),
        MvPolynomial.homogeneousComponent i p) = p := by
    simpa [d] using MvPolynomial.sum_homogeneousComponent (φ := p)
  rw [← hp]
  change polynomialDiracIterate (d + 1)
      (a ⊗ₜ[ℝ]
        (∑ i ∈ Finset.range (d + 1),
          MvPolynomial.homogeneousComponent i p)) = 0
  rw [TensorProduct.tmul_sum]
  rw [polynomialDiracIterate_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i + 1 ≤ d + 1 := by
    exact Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hhom :
      CliffordPolynomial.tmul a (MvPolynomial.homogeneousComponent i p) ∈
        homogeneousCliffordSubmodule n i :=
    CliffordPolynomial.tmul_mem_homogeneous a
      (MvPolynomial.homogeneousComponent_isHomogeneous i p)
  exact polynomialDiracIterate_eq_zero_of_le
    (polynomialDiracIterate_succ_degree_eq_zero hhom) hi_le

/-- Every Clifford-valued polynomial is annihilated by a sufficiently high
iterate of the polynomial Dirac operator. -/
theorem exists_polynomialDiracIterate_eq_zero
    {n : ℕ} (f : CliffordPolynomial n) :
    ∃ N : ℕ, polynomialDiracIterate N f = 0 := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      rcases hx with ⟨Nx, hx⟩
      rcases hy with ⟨Ny, hy⟩
      refine ⟨max Nx Ny, ?_⟩
      rw [polynomialDiracIterate_add,
        polynomialDiracIterate_eq_zero_of_le hx (Nat.le_max_left _ _),
        polynomialDiracIterate_eq_zero_of_le hy (Nat.le_max_right _ _),
        add_zero]
  | tmul a p =>
      exact ⟨p.totalDegree + 1,
        polynomialDiracIterate_tmul_totalDegree_succ_eq_zero a p⟩

/-- Every Clifford polynomial has a truncation index `N` for which the next
Dirac iterate vanishes, matching the finite CK telescoping theorem. -/
theorem exists_polynomialDiracIterate_succ_eq_zero
    {n : ℕ} (f : CliffordPolynomial n) :
    ∃ N : ℕ, polynomialDiracIterate (N + 1) f = 0 := by
  rcases exists_polynomialDiracIterate_eq_zero f with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  rw [polynomialDiracIterate_succ, hN, polynomialDirac_zero]

/-- A truncation index after which the next iterated boundary Dirac derivative
vanishes. -/
noncomputable def polynomialDiracNilpotenceIndex
    {n : ℕ} (f : CliffordPolynomial n) : ℕ := by
  classical
  exact Nat.find (exists_polynomialDiracIterate_succ_eq_zero f)

/-- The defining property of the chosen Dirac-nilpotence index. -/
theorem polynomialDiracNilpotenceIndex_spec
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialDiracIterate (polynomialDiracNilpotenceIndex f + 1) f = 0 := by
  classical
  exact Nat.find_spec (exists_polynomialDiracIterate_succ_eq_zero f)

end CliffordAnalysis

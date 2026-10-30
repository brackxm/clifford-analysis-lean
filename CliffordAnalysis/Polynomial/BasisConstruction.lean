/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.Basis
public import CliffordAnalysis.Polynomial.MonogenicDimension
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Constructing bases of `M⁺(m; s)`: the dimension count and the plane

[DSS92, II.4, pp. 254–264] builds an orthogonal basis of the space `M⁺(m; s; C)` of homogeneous
monogenic polynomials of degree `s` on `ℝ^m` from the splitting `ℝ^m = ℝ^{m₁} × ℝ^{m₂}`: every
`P_s ∈ M⁺(m; s; C)` is a sum `∑_{k+ℓ≤s} M_{k,ℓ}` whose restrictions to `S^{m₁−1} × S^{m₂−1}` are
separately spherical monogenic of degree `(k, ℓ)`, and by recurrence the construction comes down
to the cases `m = 1` and `m = 2`. This file proves two pieces of it.

* **The dimension count** [DSS92, II.4, Lemmas 4.1–4.2, pp. 254–255]: Lemma 4.1 says
  `dim M^{00}_{(k,ℓ)} = dim M⁺(m₁; k; C) dim M⁺(m₂; ℓ; C)` and Lemma 4.2 says
  `dim M⁺(m; s; C) = ∑_{k+ℓ≤s} dim M^{00}_{(k,ℓ)}`; together,
  `dim M⁺(m; s) = ∑_{k+ℓ≤s} dim M⁺(m₁; k) dim M⁺(m₂; ℓ)`. Counted over `C`, the three
  dimensions are the multiset numbers `(m − 1) multichoose s` and so on
  (`sum_multichoose_mul_multichoose`, a Vandermonde identity, `sum_antidiagonal_multichoose`);
  counted over `ℝ` with values in `Cl_{0,m}`, `Cl_{0,m₁}` and `Cl_{0,m₂}`, the identity holds as
  stated, since `2^m = 2^{m₁} 2^{m₂}` (`finrank_homogeneousMonogenic_add_eq_sum`). Lemma 4.1 for
  the space `M⁺_{(k,ℓ)}` itself is `Spherical/Polyaxial/SeparatelyMonogenicDimension.lean`.
* **The plane** [DSS92, II.4 (II), p. 264]: with `z₁ = x₂ + x₁ e₁e₂` (`planeVariable`),
  `z₁ = (−x₂e₂ + x₁e₁) e₂` (`planeVariable_eq`), each `z₁^ℓ a` is homogeneous monogenic of degree
  `ℓ` (`planeVariable_pow_mul_mem`), and every element of `M⁺(2; ℓ)` is `z₁^ℓ a` for exactly one
  `a ∈ Cl_{0,2}` (`mem_homogeneousMonogenicSubmodule_two_iff`, `planeVariable_pow_mul_injective`):
  `{z₁^ℓ}` is a basis of `M⁺(2; ℓ)` as a right `Cl_{0,2}`-module.

The case `m = 1`, [DSS92, II.4 (I), p. 263] (`M⁺(1; k) = 0` for `k ≥ 1`), is
`finrank_homogeneousMonogenic_one_dim`.

## Conventions and deviations

The source's `C` is one Clifford algebra for all three spaces, and its `dim` counts a basis over
`C`: with real dimensions and a fixed `C`, the right-hand side of Lemma 4.1 carries an extra factor
`dim C`. Here the `C`-count is stated as the binomial identity, and the real count with each space
taking values in the Clifford algebra of its own variables. The source's indices `1, 2` are `0, 1`
here: `x₁, x₂, e₁, e₂` are `X 0, X 1, e₀, e₁`. The polynomial `z₁^ℓ a` is the ring product
`z₁^ℓ · a` in `Cl_{0,2} ⊗ ℝ[x]`. The separately monogenic pieces `M_{k,ℓ}`, their Jacobi forms
(Lemmas 4.3–4.4, pp. 256–262) for codegree at most `3` and the polar form of `z₁^ℓ` are
`Polynomial/SeparatelyMonogenic.lean` (every codegree in `SeparatelyMonogenicJacobi`); the
orthogonality of Theorem 4.5 (p. 262) for different `(k, ℓ)` is
`Spherical/Polyaxial/SeparatelyMonogenicBasis.lean`; nor is the orthogonality of `{z₁^ℓ}` on `S¹`, which for
distinct degrees is that of spherical monogenics of distinct degrees.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace CliffordAnalysis

/-! ### The dimension count -/

/-- **A Vandermonde identity for multiset numbers**:
`∑_{i+j=s} (a multichoose i)(b multichoose j) = (a + b) multichoose s`. -/
theorem sum_antidiagonal_multichoose (a b s : ℕ) :
    ∑ p ∈ antidiagonal s, a.multichoose p.1 * b.multichoose p.2 = (a + b).multichoose s := by
  induction b generalizing s with
  | zero =>
      cases s with
      | zero => simp
      | succ s =>
          rw [Finset.Nat.sum_antidiagonal_succ']
          simp [Nat.multichoose_zero_succ]
  | succ b ihb =>
      induction s with
      | zero => simp
      | succ s ihs =>
          rw [Finset.Nat.sum_antidiagonal_succ', ← add_assoc, Nat.multichoose_succ_succ,
            ← ihb (s + 1), add_assoc, ← ihs, Finset.Nat.sum_antidiagonal_succ']
          simp only [Nat.multichoose_succ_succ, mul_add, sum_add_distrib,
            Nat.multichoose_zero_right]
          ring

/-- `∑_{ℓ≤n} (b multichoose ℓ) = (b + 1) multichoose n`. -/
theorem sum_range_multichoose_eq (b n : ℕ) :
    ∑ l ∈ range (n + 1), b.multichoose l = (b + 1).multichoose n := by
  rw [Nat.sum_range_multichoose, Nat.multichoose_eq, show b + 1 + n - 1 = n + b by omega,
    Nat.choose_symm_add]

/-- **The dimension count over `C`** [DSS92, II.4, Lemmas 4.1–4.2, pp. 254–255]: with
`dim_C M⁺(m; s; C) = dim P(m − 1; s) = (m − 1) multichoose s`,
`∑_{k+ℓ≤s} (a multichoose k)(b multichoose ℓ) = (a + b + 1) multichoose s`, for `a = m₁ − 1`,
`b = m₂ − 1` and `a + b + 1 = m − 1`. -/
theorem sum_multichoose_mul_multichoose (a b s : ℕ) :
    ∑ k ∈ range (s + 1), ∑ l ∈ range (s + 1 - k), a.multichoose k * b.multichoose l =
      (a + b + 1).multichoose s := by
  rw [add_assoc, ← sum_antidiagonal_multichoose, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => a.multichoose i * (b + 1).multichoose j)]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum, show s + 1 - k = s - k + 1 by
    have := mem_range.mp hk
    omega, sum_range_multichoose_eq]

/-- The closed form of `finrank_homogeneousMonogenic_closedForm` as a multiset number:
`(n + d − 2).choose d = (n − 1) multichoose d` for `0 < n`. -/
theorem choose_eq_multichoose {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (n + d - 2).choose d = (n - 1).multichoose d := by
  rw [Nat.multichoose_eq, show n - 1 + d - 1 = n + d - 2 by omega]

/-- **The dimension count** [DSS92, II.4, Lemmas 4.1–4.2, pp. 254–255]: for `ℝ^m = ℝ^{m₁} × ℝ^{m₂}`,
`dim M⁺(m; s) = ∑_{k+ℓ≤s} dim M⁺(m₁; k) dim M⁺(m₂; ℓ)`, the real dimensions of the homogeneous
monogenic polynomials with values in `Cl_{0,m}`, `Cl_{0,m₁}` and `Cl_{0,m₂}`. -/
theorem finrank_homogeneousMonogenic_add_eq_sum {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (s : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial (m₁ + m₂) s) =
      ∑ k ∈ range (s + 1), ∑ l ∈ range (s + 1 - k),
        Module.finrank ℝ (HomogeneousMonogenicPolynomial m₁ k) *
          Module.finrank ℝ (HomogeneousMonogenicPolynomial m₂ l) := by
  simp only [finrank_homogeneousMonogenic_closedForm (by omega : 0 < m₁ + m₂),
    finrank_homogeneousMonogenic_closedForm h₁, finrank_homogeneousMonogenic_closedForm h₂,
    choose_eq_multichoose h₁, choose_eq_multichoose h₂,
    choose_eq_multichoose (by omega : 0 < m₁ + m₂)]
  rw [show m₁ + m₂ - 1 = m₁ - 1 + (m₂ - 1) + 1 by omega, ← sum_multichoose_mul_multichoose,
    mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [pow_add]
  ring

/-! ### Products of homogeneous polynomials -/

/-- The product of homogeneous Clifford polynomials of degrees `j` and `k` is homogeneous of
degree `j + k`. -/
theorem mul_mem_homogeneousCliffordSubmodule {n j k : ℕ} {f g : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n j) (hg : g ∈ homogeneousCliffordSubmodule n k) :
    f * g ∈ homogeneousCliffordSubmodule n (j + k) := by
  obtain ⟨t, rfl⟩ := hf
  obtain ⟨u, rfl⟩ := hg
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, add_mul]; exact Submodule.add_mem _ hx hy
  | tmul a p =>
      induction u using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, mul_add]; exact Submodule.add_mem _ hx hy
      | tmul b q =>
          rw [homogeneousCliffordInclusion_tmul, homogeneousCliffordInclusion_tmul]
          change (a ⊗ₜ[ℝ] p.1) * (b ⊗ₜ[ℝ] q.1) ∈ _
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact CliffordPolynomial.tmul_mem_homogeneous _
            ((mem_homogeneousSubmodule _ _).mp p.2 |>.mul ((mem_homogeneousSubmodule _ _).mp q.2))

/-- Powers: `f ∈ P_j` gives `f ^ ℓ ∈ P_{jℓ}`. -/
theorem pow_mem_homogeneousCliffordSubmodule {n j : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n j) (l : ℕ) :
    f ^ l ∈ homogeneousCliffordSubmodule n (j * l) := by
  induction l with
  | zero =>
      rw [pow_zero, mul_zero, Algebra.TensorProduct.one_def]
      exact CliffordPolynomial.tmul_mem_homogeneous _ (isHomogeneous_one _ _)
  | succ l ih =>
      rw [pow_succ, mul_add, mul_one]
      exact mul_mem_homogeneousCliffordSubmodule ih hf

/-! ### Ring-theoretic helpers -/

namespace CliffordPolynomial

/-- The left Clifford action is left multiplication by the constant `a`. -/
theorem smul_eq_ofClifford_mul {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) : a • f = ofClifford a * f := by
  induction f using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, hx, hy, mul_add]
  | tmul b q =>
      change a • (b ⊗ₜ[ℝ] q) = (a ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ)) * (b ⊗ₜ[ℝ] q)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]

/-- Constants multiply as Clifford numbers. -/
theorem ofClifford_mul_ofClifford {n : ℕ} (a b : EuclideanCliffordAlgebra n) :
    ofClifford a * ofClifford b = ofClifford (a * b) := by
  change (a ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ)) * (b ⊗ₜ[ℝ] 1) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

/-- A pure tensor is a constant times a scalar polynomial. -/
theorem tmul_eq_ofClifford_mul {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) : tmul a p = ofClifford a * ofMvPolynomial p := by
  change a ⊗ₜ[ℝ] p = (a ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ)) * ((1 : EuclideanCliffordAlgebra n)
    ⊗ₜ[ℝ] p)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Scalar polynomials are central. -/
theorem commute_ofMvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (f : CliffordPolynomial n) :
    Commute (ofMvPolynomial p) f := by
  induction f using TensorProduct.inductionOn with
  | add x y hx hy => exact hx.add_right hy
  | tmul b q =>
      change ((1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ] p) * (b ⊗ₜ[ℝ] q) =
        (b ⊗ₜ[ℝ] q) * ((1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ] p)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, mul_comm p q]

end CliffordPolynomial

/-- `∂(z^{ℓ+1}) = (ℓ + 1) z^ℓ ∂z` when `z` commutes with `∂z`. -/
theorem polynomialPartialDerivative_pow_succ {n : ℕ} (j : Fin n) {z : CliffordPolynomial n}
    (hz : Commute z (polynomialPartialDerivative j z)) (l : ℕ) :
    polynomialPartialDerivative j (z ^ (l + 1)) =
      (l + 1) • (z ^ l * polynomialPartialDerivative j z) := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [pow_succ, polynomialPartialDerivative_mul, ih, smul_mul_assoc, mul_assoc,
        ← hz.eq, ← mul_assoc, ← pow_succ, ← succ_nsmul]

/-! ### The plane -/

/-- The generators `e₀, e₁` of `Cl_{0,2}` (the source's `e₁, e₂`). -/
local notation "𝐞" => (euclideanCliffordGenerator : Fin 2 → EuclideanCliffordAlgebra 2)

/-- **The variable `z₁ = x₂ + x₁ e₁e₂`** of the plane [DSS92, II.4 (II), p. 264], indices shifted
by one: `X 1 + e₀e₁ X 0`. -/
def planeVariable : CliffordPolynomial 2 :=
  CliffordPolynomial.ofMvPolynomial (X 1) + CliffordPolynomial.tmul (𝐞 0 * 𝐞 1) (X 0)

/-- `z̄₁ = x₂ − x₁ e₁e₂`, which `e₁` and `e₂` carry `z₁` to. -/
def planeVariableConj : CliffordPolynomial 2 :=
  CliffordPolynomial.ofMvPolynomial (X 1) + CliffordPolynomial.tmul (-(𝐞 0 * 𝐞 1)) (X 0)

/-- **`z₁ = (−x₂e₂ + x₁e₁) e₂`** [DSS92, II.4 (II), p. 264]. -/
theorem planeVariable_eq :
    planeVariable =
      (CliffordPolynomial.tmul (-𝐞 1) (X 1) + CliffordPolynomial.tmul (𝐞 0) (X 0)) *
        CliffordPolynomial.ofClifford (𝐞 1) := by
  simp only [planeVariable, CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.ofClifford,
    CliffordPolynomial.tmul, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, neg_mul,
    euclideanCliffordGenerator_sq, neg_neg]

/-- `z₁` is homogeneous of degree one. -/
theorem planeVariable_mem_homogeneous : planeVariable ∈ homogeneousCliffordSubmodule 2 1 :=
  Submodule.add_mem _ (CliffordPolynomial.tmul_mem_homogeneous _ (isHomogeneous_X ℝ 1))
    (CliffordPolynomial.tmul_mem_homogeneous _ (isHomogeneous_X ℝ 0))

/-- `∂ₓ₁ z₁ = e₁e₂`. -/
theorem polynomialPartialDerivative_zero_planeVariable :
    polynomialPartialDerivative 0 planeVariable = CliffordPolynomial.ofClifford (𝐞 0 * 𝐞 1) := by
  simp [planeVariable, CliffordPolynomial.ofMvPolynomial, polynomialPartialDerivative_tmul,
    CliffordPolynomial.ofClifford]

/-- `∂ₓ₂ z₁ = 1`. -/
theorem polynomialPartialDerivative_one_planeVariable :
    polynomialPartialDerivative 1 planeVariable = 1 := by
  simp [planeVariable, CliffordPolynomial.ofMvPolynomial, polynomialPartialDerivative_tmul,
    Algebra.TensorProduct.one_def]

/-- `z₁` commutes with `e₁e₂`. -/
theorem commute_planeVariable_ofClifford :
    Commute planeVariable (CliffordPolynomial.ofClifford (𝐞 0 * 𝐞 1)) := by
  refine (CliffordPolynomial.commute_ofMvPolynomial _ _).add_left ?_
  rw [CliffordPolynomial.tmul_eq_ofClifford_mul]
  exact (Commute.refl _).mul_left (CliffordPolynomial.commute_ofMvPolynomial _ _)

/-- `eᵢ z₁ = z̄₁ eᵢ`. -/
theorem ofClifford_mul_planeVariable (i : Fin 2) :
    CliffordPolynomial.ofClifford (𝐞 i) * planeVariable =
      planeVariableConj * CliffordPolynomial.ofClifford (𝐞 i) := by
  have h01 : 𝐞 1 * 𝐞 0 = -(𝐞 0 * 𝐞 1) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (by decide))
  have key : 𝐞 i * (𝐞 0 * 𝐞 1) = -(𝐞 0 * 𝐞 1 * 𝐞 i) := by
    fin_cases i
    · simp only [Fin.zero_eta, ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]
      rw [mul_assoc, h01, mul_neg, ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul,
        neg_neg]
    · simp only [Fin.mk_one, ← mul_assoc, h01, neg_mul]
  simp only [planeVariable, planeVariableConj, CliffordPolynomial.ofMvPolynomial,
    CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, mul_add, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, key, neg_mul]

/-- **`z₁^ℓ a` is monogenic** [DSS92, II.4 (II), p. 264]: `∂ₓ (z₁^ℓ a) = 0` for every
`a ∈ Cl_{0,2}`. -/
theorem polynomialMonogenic_planeVariable_pow_mul (l : ℕ) (a : EuclideanCliffordAlgebra 2) :
    PolynomialMonogenic (planeVariable ^ l * CliffordPolynomial.ofClifford a) := by
  have hconst : ∀ j : Fin 2, polynomialPartialDerivative j (CliffordPolynomial.ofClifford a) = 0 :=
    fun j => by simp [CliffordPolynomial.ofClifford, polynomialPartialDerivative_tmul]
  rw [PolynomialMonogenic, polynomialDirac_eq_sum, Fin.sum_univ_two]
  simp only [polynomialPartialDerivative_mul, hconst, mul_zero, add_zero]
  change 𝐞 0 • _ + 𝐞 1 • _ = (0 : CliffordPolynomial 2)
  simp only [CliffordPolynomial.smul_eq_ofClifford_mul, ← mul_assoc, ← add_mul]
  cases l with
  | zero =>
      have hc : ∀ j : Fin 2, polynomialPartialDerivative j (1 : CliffordPolynomial 2) = 0 :=
        fun j => by
          rw [Algebra.TensorProduct.one_def]
          simp [polynomialPartialDerivative_tmul]
      simp [hc]
  | succ l =>
      rw [polynomialPartialDerivative_pow_succ 0
          (polynomialPartialDerivative_zero_planeVariable ▸ commute_planeVariable_ofClifford),
        polynomialPartialDerivative_pow_succ 1
          (polynomialPartialDerivative_one_planeVariable ▸ Commute.one_right _),
        polynomialPartialDerivative_zero_planeVariable,
        polynomialPartialDerivative_one_planeVariable,
        mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc,
        (SemiconjBy.pow_right (ofClifford_mul_planeVariable 0) l).eq,
        (SemiconjBy.pow_right (ofClifford_mul_planeVariable 1) l).eq, mul_assoc, mul_assoc,
        CliffordPolynomial.ofClifford_mul_ofClifford, ← mul_assoc (𝐞 0),
        euclideanCliffordGenerator_sq, mul_one, ← smul_add, ← mul_add,
        show CliffordPolynomial.ofClifford (-1 * 𝐞 1) + CliffordPolynomial.ofClifford (𝐞 1) = 0 by
          simp [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, ← TensorProduct.add_tmul]]
      simp

/-- **`z₁^ℓ a ∈ M⁺(2; ℓ)`** [DSS92, II.4 (II), p. 264]. -/
theorem planeVariable_pow_mul_mem (l : ℕ) (a : EuclideanCliffordAlgebra 2) :
    planeVariable ^ l * CliffordPolynomial.ofClifford a ∈ homogeneousMonogenicSubmodule 2 l := by
  refine (mem_homogeneousMonogenicSubmodule _).mpr
    ⟨?_, polynomialMonogenic_planeVariable_pow_mul l a⟩
  have h := mul_mem_homogeneousCliffordSubmodule
    (pow_mem_homogeneousCliffordSubmodule planeVariable_mem_homogeneous l)
    (CliffordPolynomial.tmul_mem_homogeneous a (isHomogeneous_one (Fin 2) ℝ))
  rwa [one_mul, add_zero] at h

/-- Evaluation at `(x₁, x₂) = (0, 1)`, where `z₁ = 1`. -/
def planeEvalAlgHom : CliffordPolynomial 2 →ₐ[ℝ] EuclideanCliffordAlgebra 2 :=
  (Algebra.TensorProduct.rid ℝ ℝ (EuclideanCliffordAlgebra 2)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℝ _) (MvPolynomial.aeval ![(0 : ℝ), 1]))

/-- `z₁^ℓ a` takes the value `a` at `(0, 1)`. -/
theorem planeEvalAlgHom_planeVariable_pow_mul (l : ℕ) (a : EuclideanCliffordAlgebra 2) :
    planeEvalAlgHom (planeVariable ^ l * CliffordPolynomial.ofClifford a) = a := by
  simp [planeEvalAlgHom, planeVariable, CliffordPolynomial.ofMvPolynomial,
    CliffordPolynomial.ofClifford, CliffordPolynomial.tmul]

/-- **Uniqueness of the coefficient**: `z₁^ℓ a = z₁^ℓ b` forces `a = b`. -/
theorem planeVariable_pow_mul_injective (l : ℕ) :
    Function.Injective fun a : EuclideanCliffordAlgebra 2 =>
      planeVariable ^ l * CliffordPolynomial.ofClifford a := fun a b h => by
  simpa [planeEvalAlgHom_planeVariable_pow_mul] using congrArg planeEvalAlgHom h

/-- The real-linear map `a ↦ z₁^ℓ a` into `M⁺(2; ℓ)`. -/
def planeMonogenicLinearMap (l : ℕ) :
    EuclideanCliffordAlgebra 2 →ₗ[ℝ] HomogeneousMonogenicPolynomial 2 l where
  toFun a := ⟨planeVariable ^ l * CliffordPolynomial.ofClifford a, planeVariable_pow_mul_mem l a⟩
  map_add' a b := by
    ext1
    simp [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, TensorProduct.add_tmul, mul_add]
  map_smul' r a := by
    ext1
    change planeVariable ^ l * ((r • a) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin 2) ℝ)) =
      r • (planeVariable ^ l * (a ⊗ₜ[ℝ] 1))
    rw [← TensorProduct.smul_tmul', mul_smul_comm]

/-- **`M⁺(2; ℓ) = z₁^ℓ Cl_{0,2}`** [DSS92, II.4 (II), p. 264]: a homogeneous monogenic polynomial of
degree `ℓ` in the plane is `z₁^ℓ a` for some `a ∈ Cl_{0,2}`, unique by
`planeVariable_pow_mul_injective`. -/
theorem mem_homogeneousMonogenicSubmodule_two_iff (l : ℕ) (f : CliffordPolynomial 2) :
    f ∈ homogeneousMonogenicSubmodule 2 l ↔
      ∃ a : EuclideanCliffordAlgebra 2,
        f = planeVariable ^ l * CliffordPolynomial.ofClifford a := by
  refine ⟨fun hf => ?_, fun ⟨a, ha⟩ => ha ▸ planeVariable_pow_mul_mem l a⟩
  have hinj : Function.Injective (planeMonogenicLinearMap l) := fun a b h =>
    planeVariable_pow_mul_injective l (congrArg Subtype.val h)
  have hdim : Module.finrank ℝ (EuclideanCliffordAlgebra 2) =
      Module.finrank ℝ (HomogeneousMonogenicPolynomial 2 l) := by
    rw [finrank_euclideanCliffordAlgebra, finrank_homogeneousMonogenic_closedForm two_pos,
      show 2 + l - 2 = l by omega, Nat.choose_self, mul_one]
  have hsurj : Function.Surjective (planeMonogenicLinearMap l) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (V := EuclideanCliffordAlgebra 2) (V₂ := HomogeneousMonogenicPolynomial 2 l) hdim).mp hinj
  obtain ⟨a, ha⟩ := hsurj ⟨f, hf⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

end CliffordAnalysis

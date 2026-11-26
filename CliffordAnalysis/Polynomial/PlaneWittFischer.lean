/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.SpinorFischer
public import CliffordAnalysis.Euclidean.ComplexClifford
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The spinor Fischer decomposition in the plane: the Witt basis and `x² 𝔣𝔣†`

[Bra20, p. 2] illustrates the Fischer decomposition `P(ℝ²; S) = ⨁_k ⨁_p X^p M_k` by
`X₁² 𝔣𝔣† = M₂ + X M₁ + X² M₀`, `z = x + iy`, `z^c = x − iy`.  In `ℂ₂ = ℂ ⊗ Cl_{0,2}` the Witt
basis is `𝔣 = ½(e₁ − i e₂)`, `𝔣† = −½(e₁ + i e₂)` ([Bra10, p. 1] with `n = 1`), and the spinor space
is `S = ℂ₂ 𝔣𝔣†`.

* `complexCliffordConst`, `complexScalarPolynomial`, `complexPolynomialConst` — the constants
  `ℂ_n`, the complex polynomials `ℂ[x]`, and **the `ℂ_n`-valued polynomial `p(x) a`**, in the
  algebra `ℂ ⊗ (Cl_{0,n} ⊗ ℝ[x])`; `complexPolynomialConst_mul` — `(p a)(q b) = (pq)(ab)`.
* `complexPolynomialPosition_eq_mul`, `complexPolynomialPositionPower_eq_mul`,
  `complexRightMul_eq_mul` — `X`, `X^s` and right multiplication are multiplications in that
  algebra; `complexPolynomialDirac_complexPolynomialConst` — **`∂(p a) = ∑ⱼ (∂ⱼp) eⱼ a`**;
  `complexPolynomialConst_mem_complexHomogeneousSubmodule` — `p a` is homogeneous with `p`;
  `complexCliffordPolynomialEval_complexPolynomialConst` — evaluation at a point, an algebra map.
* `planeWitt`, `planeWittDagger` — **`𝔣`, `𝔣†`**, with `𝔣² = (𝔣†)² = 0`, `𝔣𝔣† + 𝔣†𝔣 = 1`,
  `e₁ = 𝔣 − 𝔣†`, `e₂ = i(𝔣 + 𝔣†)`; `planeWittIdempotent_mul_self`,
  `planeWittIdempotent_ne_zero`, `planeWittIdempotent_primitive` — **`𝔣𝔣†` is a primitive
  idempotent**, `𝔣𝔣† ℂ₂ 𝔣𝔣† = ℂ 𝔣𝔣†` (`𝔣𝔣†`, `𝔣†𝔣`, `𝔣`, `𝔣†` span `ℂ₂`).
* `complexPositionVector_two` — **`X = z 𝔣 − z^c 𝔣†`**;
  `complexPolynomialConst_X_sq_planeWitt` — **`x² 𝔣𝔣† = M₂ + X M₁ + X² M₀`** with
  `M₂ = ¼ (z^c)² 𝔣𝔣†`, `M₁ = ¼ z 𝔣†`, `M₀ = −½ 𝔣𝔣†`; `planeFischer_M₂_mem`, `planeFischer_M₁_mem`,
  `planeFischer_M₀_mem` — each `M_k` is a spinor-valued spherical monogenic of degree `k`;
  `complexPolynomialConst_X_sq_planeWitt_ne` — with the printed `M₁ = −¼ z 𝔣` the identity fails.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct MvPolynomial ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The ring structure of `ℂ_n = ℂ ⊗ Cl_{0,n}`, named so that instance search for its
distributivity and signs finds it (`-1 * x = -x` is otherwise not found by `rw` and `simp`). -/
local instance : Ring (ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) := Algebra.TensorProduct.instRing

/-- The ring structure of `ℂ ⊗ (Cl_{0,n} ⊗ ℝ[x])`, named for the same reason (the nested tensor
product otherwise defeats the search for its distributivity). -/
local instance : Ring (ComplexCliffordPolynomial n) := Algebra.TensorProduct.instRing

/-! ### Complex scalar polynomials times constants -/

/-- The constant `ℂ_n`-valued polynomials: `ℂ_n = ℂ ⊗ Cl_{0,n}` in `ℂ ⊗ (Cl_{0,n} ⊗ ℝ[x])`, an
algebra map. -/
def complexCliffordConst (n : ℕ) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra n →ₐ[ℂ] ComplexCliffordPolynomial n :=
  Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) Algebra.TensorProduct.includeLeft

/-- The complex-valued polynomials `ℂ[x₁, …, xₙ] = ℂ ⊗ ℝ[x]` in the `ℂ_n`-valued ones, an algebra
map. -/
def complexScalarPolynomial (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] ComplexCliffordPolynomial n :=
  (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) Algebra.TensorProduct.includeRight).comp
    (MvPolynomial.algebraTensorAlgEquiv ℝ ℂ).symm.toAlgHom

/-- **The `ℂ_n`-valued polynomial `p(x) a`** of a complex polynomial `p` and a constant
`a ∈ ℂ_n`. -/
def complexPolynomialConst (p : MvPolynomial (Fin n) ℂ) (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    ComplexCliffordPolynomial n :=
  complexScalarPolynomial n p * complexCliffordConst n a

theorem complexCliffordConst_tmul (z : ℂ) (a : EuclideanCliffordAlgebra n) :
    complexCliffordConst n (z ⊗ₜ a) = z ⊗ₜ (a ⊗ₜ 1) := rfl

theorem complexScalarPolynomial_monomial (d : Fin n →₀ ℕ) (z : ℂ) :
    complexScalarPolynomial n (monomial d z) = z ⊗ₜ (1 ⊗ₜ monomial d 1) := by
  simp [complexScalarPolynomial, MvPolynomial.algebraTensorAlgEquiv_symm_monomial]

theorem complexPolynomialConst_monomial_tmul (d : Fin n →₀ ℕ) (z w : ℂ)
    (a : EuclideanCliffordAlgebra n) :
    complexPolynomialConst (monomial d z) (w ⊗ₜ a) = (z * w) ⊗ₜ (a ⊗ₜ monomial d 1) := by
  rw [complexPolynomialConst, complexScalarPolynomial_monomial, complexCliffordConst_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- A real coefficient of a monomial moves to the complex factor. -/
theorem tmul_tmul_monomial_real (c : ℂ) (x : EuclideanCliffordAlgebra n) (m : Fin n →₀ ℕ) (r : ℝ) :
    c ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] monomial m r) = (c * r) ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] monomial m 1) := by
  have h : monomial m r = r • monomial m (1 : ℝ) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, tmul_smul, tmul_smul, smul_tmul', Complex.real_smul, mul_comm]

theorem complexPolynomialConst_add_left (p q : MvPolynomial (Fin n) ℂ)
    (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst (p + q) a = complexPolynomialConst p a + complexPolynomialConst q a := by
  simp [complexPolynomialConst, add_mul]

theorem complexPolynomialConst_add_right (p : MvPolynomial (Fin n) ℂ)
    (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst p (a + b) = complexPolynomialConst p a + complexPolynomialConst p b := by
  simp [complexPolynomialConst, mul_add]

theorem complexPolynomialConst_sub_left (p q : MvPolynomial (Fin n) ℂ)
    (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst (p - q) a = complexPolynomialConst p a - complexPolynomialConst q a := by
  simp [complexPolynomialConst, sub_mul]

theorem complexPolynomialConst_sub_right (p : MvPolynomial (Fin n) ℂ)
    (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst p (a - b) = complexPolynomialConst p a - complexPolynomialConst p b := by
  simp [complexPolynomialConst, mul_sub]

theorem complexPolynomialConst_smul_left (z : ℂ) (p : MvPolynomial (Fin n) ℂ)
    (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst (z • p) a = z • complexPolynomialConst p a := by
  simp [complexPolynomialConst, smul_mul_assoc]

theorem complexPolynomialConst_smul_right (z : ℂ) (p : MvPolynomial (Fin n) ℂ)
    (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst p (z • a) = z • complexPolynomialConst p a := by
  simp [complexPolynomialConst, mul_smul_comm]

theorem complexPolynomialConst_zero_right (p : MvPolynomial (Fin n) ℂ) :
    complexPolynomialConst p (0 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) = 0 := by
  simp [complexPolynomialConst]

/-- The scalar polynomials commute with the constants. -/
theorem commute_complexScalarPolynomial_complexCliffordConst (p : MvPolynomial (Fin n) ℂ)
    (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    Commute (complexScalarPolynomial n p) (complexCliffordConst n a) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial d z =>
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
    | tmul w a =>
      rw [complexScalarPolynomial_monomial, complexCliffordConst_tmul, Commute,
        SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm z w]
      simp only [one_mul, mul_one]

/-- `(p a)(q b) = (pq)(ab)`. -/
theorem complexPolynomialConst_mul (p q : MvPolynomial (Fin n) ℂ)
    (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst p a * complexPolynomialConst q b =
      complexPolynomialConst (p * q) (a * b) := by
  rw [complexPolynomialConst, complexPolynomialConst, complexPolynomialConst, map_mul, map_mul,
    mul_assoc, ← mul_assoc (complexCliffordConst n a),
    (commute_complexScalarPolynomial_complexCliffordConst q a).eq.symm, mul_assoc, mul_assoc]

/-! ### The operators on `p(x) a` -/

/-- The position vector `X = ∑ⱼ xⱼ eⱼ` as a `ℂ_n`-valued polynomial. -/
def complexPositionVector (n : ℕ) : ComplexCliffordPolynomial n :=
  ∑ j : Fin n, complexPolynomialConst (X j) ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator j)

/-- The operator `X` is left multiplication by the position vector. -/
theorem complexPolynomialPosition_eq_mul (F : ComplexCliffordPolynomial n) :
    complexPolynomialPosition n F = complexPositionVector n * F := by
  induction F using TensorProduct.inductionOn with
  | add F G hF hG => rw [map_add, hF, hG, mul_add]
  | tmul z g =>
    induction g using TensorProduct.inductionOn with
    | add g h hg hh => rw [tmul_add, map_add, hg, hh, mul_add]
    | tmul a p =>
      rw [complexPolynomialPosition, LinearMap.baseChange_tmul]
      change z ⊗ₜ polynomialPosition (CliffordPolynomial.tmul a p) = _
      rw [polynomialPosition_tmul, complexPositionVector, Finset.sum_mul, tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (X j : MvPolynomial (Fin n) ℂ) = monomial (Finsupp.single j 1) 1 from rfl,
        complexPolynomialConst_monomial_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      simp only [one_mul]
      rfl

/-- `X^s` is left multiplication by the `s`-th power of the position vector. -/
theorem complexPolynomialPositionPower_eq_mul (s : ℕ) (F : ComplexCliffordPolynomial n) :
    complexPolynomialPositionPower n s F = complexPositionVector n ^ s * F := by
  induction s generalizing F with
  | zero =>
    rw [pow_zero, one_mul, complexPolynomialPositionPower]
    exact congrArg (fun T : ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n => T F)
      LinearMap.baseChange_id
  | succ s ih =>
    rw [complexPolynomialPositionPower, polynomialPositionPowerLinearMap, LinearMap.baseChange_comp,
      LinearMap.comp_apply, ← complexPolynomialPosition, complexPolynomialPosition_eq_mul,
      ← complexPolynomialPositionPower, ih, pow_succ', mul_assoc]

/-- Right multiplication by `c ∈ ℂ_n` is multiplication by the constant `c`. -/
theorem complexRightMul_eq_mul (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n)
    (F : ComplexCliffordPolynomial n) : complexRightMul n c F = F * complexCliffordConst n c := by
  induction c using TensorProduct.inductionOn with
  | add c d hc hd => rw [map_add, LinearMap.add_apply, hc, hd, map_add, mul_add]
  | tmul z a =>
    induction F using TensorProduct.inductionOn with
    | add F G hF hG => rw [map_add, hF, hG, add_mul]
    | tmul w g =>
      induction g using TensorProduct.inductionOn with
      | add g h hg hh => rw [tmul_add, map_add, hg, hh, add_mul]
      | tmul b p =>
        rw [complexRightMul_tmul, LinearMap.baseChange_tmul, complexCliffordConst_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          smul_tmul', smul_eq_mul, mul_comm]
        rfl

/-- **`∂(p a) = ∑ⱼ (∂ⱼp) eⱼ a`**: the Dirac operator on `p(x) a`. -/
theorem complexPolynomialDirac_complexPolynomialConst (p : MvPolynomial (Fin n) ℂ)
    (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialDirac n (complexPolynomialConst p a) =
      ∑ j : Fin n, complexPolynomialConst (pderiv j p)
        (((1 : ℂ) ⊗ₜ euclideanCliffordGenerator j) * a) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [complexPolynomialConst_add_left, map_add, hp, hq, Finset.sum_add_distrib]
  | monomial d z =>
    induction a using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [complexPolynomialConst_add_right, map_add, ha, hb, mul_add,
        Finset.sum_add_distrib]
    | tmul w b =>
      rw [complexPolynomialConst_monomial_tmul, complexPolynomialDirac, LinearMap.baseChange_tmul]
      rw [polynomialDiracLinearMap_apply]
      change (z * w) ⊗ₜ[ℝ] polynomialDirac (CliffordPolynomial.tmul b (monomial d 1)) = _
      rw [polynomialDirac_tmul_monomial, tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv_monomial, Algebra.TensorProduct.tmul_mul_tmul, complexPolynomialConst_monomial_tmul,
        one_mul, CliffordPolynomial.tmul, tmul_tmul_monomial_real]
      congr 1
      push_cast
      ring

/-- `p(x) a` is homogeneous of degree `k` when `p` is. -/
theorem complexPolynomialConst_mem_complexHomogeneousSubmodule {k : ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous k) (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst p a ∈ complexHomogeneousSubmodule n k := by
  rw [complexPolynomialConst, p.as_sum, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hdk : (monomial d (1 : ℝ)).IsHomogeneous k :=
    isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hd))
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, mul_add]; exact add_mem ha hb
  | tmul w b =>
    rw [← complexPolynomialConst, complexPolynomialConst_monomial_tmul]
    exact tmul_mem_complexifySubmodule _ (CliffordPolynomial.tmul_mem_homogeneous b hdk)

/-! ### Evaluation -/

/-- Evaluation of `ℂ_n`-valued polynomials at a point `v ∈ ℝⁿ`, an algebra map to `ℂ_n`. -/
def complexCliffordPolynomialEval (v : Fin n → ℝ) :
    ComplexCliffordPolynomial n →ₐ[ℂ] ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  Algebra.TensorProduct.map (AlgHom.id ℂ ℂ)
    (Algebra.TensorProduct.lift (AlgHom.id ℝ _) ((Algebra.ofId ℝ _).comp (aeval v))
      (by intro x y; exact Algebra.commute_algebraMap_right (aeval v y) x))

/-- The value of `p(x) a` at `v` is `p(v) a`. -/
theorem complexCliffordPolynomialEval_complexPolynomialConst (v : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℂ) (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexCliffordPolynomialEval v (complexPolynomialConst p a) =
      aeval (fun j => (v j : ℂ)) p • a := by
  have hp : (complexCliffordPolynomialEval v).comp (complexScalarPolynomial n) =
      (Algebra.ofId ℂ _).comp (aeval fun j => (v j : ℂ)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, Algebra.ofId_apply,
      show complexScalarPolynomial n (X i) = (1 : ℂ) ⊗ₜ[ℝ] ((1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ]
        (X i : MvPolynomial (Fin n) ℝ)) by
          simp [complexScalarPolynomial, MvPolynomial.algebraTensorAlgEquiv_symm_X]]
    simp only [complexCliffordPolynomialEval, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, one_mul,
      Algebra.algebraMap_eq_smul_one, tmul_smul, Algebra.TensorProduct.one_def]
    rw [Complex.coe_smul]
    rfl
  have ha : complexCliffordPolynomialEval v (complexCliffordConst n a) = a := by
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul w b =>
      simp only [complexCliffordPolynomialEval, complexCliffordConst_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, map_one, map_one,
        mul_one]
  rw [complexPolynomialConst, map_mul, ha, ← AlgHom.comp_apply, hp, AlgHom.comp_apply,
    Algebra.ofId_apply, ← Algebra.smul_def]

/-! ### The Witt basis of `ℂ₂` -/

/-- **The Witt basis element** `𝔣 = ½(e₁ − i e₂)` of `ℂ₂` ([Bra10, p. 1] with `n = 1`). -/
def planeWitt : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2 :=
  (1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator 0 -
    Complex.I • (1 : ℂ) ⊗ₜ euclideanCliffordGenerator 1)

/-- **The Witt basis element** `𝔣† = −½(e₁ + i e₂)` of `ℂ₂`. -/
def planeWittDagger : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2 :=
  -(1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator 0 +
    Complex.I • (1 : ℂ) ⊗ₜ euclideanCliffordGenerator 1)

theorem one_tmul_generator_mul_self (j : Fin 2) :
    ((1 : ℂ) ⊗ₜ[ℝ] euclideanCliffordGenerator j) * ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator j) =
      -1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, euclideanCliffordGenerator_sq, tmul_neg,
    Algebra.TensorProduct.one_def]

theorem one_tmul_generator_mul_mul_self (j : Fin 2) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2) :
    ((1 : ℂ) ⊗ₜ[ℝ] euclideanCliffordGenerator j) * (((1 : ℂ) ⊗ₜ euclideanCliffordGenerator j) * x) =
      -x := by
  rw [← mul_assoc, one_tmul_generator_mul_self, neg_one_mul]

theorem one_tmul_generator_one_mul_zero :
    ((1 : ℂ) ⊗ₜ[ℝ] euclideanCliffordGenerator (n := 2) 1) *
        ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator 0) =
      -(((1 : ℂ) ⊗ₜ euclideanCliffordGenerator 0) * ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator 1)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← tmul_neg,
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (n := 2) (by decide))]

/-- `𝔣² = 0`. -/
theorem planeWitt_mul_self : planeWitt * planeWitt = 0 := by
  simp only [planeWitt, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_tmul_generator_mul_self, one_tmul_generator_one_mul_zero, smul_smul]
  match_scalars
  · linear_combination (-1 / 4 : ℂ) * Complex.I_sq
  ring

/-- `(𝔣†)² = 0`. -/
theorem planeWittDagger_mul_self : planeWittDagger * planeWittDagger = 0 := by
  simp only [planeWittDagger, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_tmul_generator_mul_self, one_tmul_generator_one_mul_zero, smul_smul]
  match_scalars
  · linear_combination (-1 / 4 : ℂ) * Complex.I_sq
  ring

/-- `𝔣𝔣† + 𝔣†𝔣 = 1`. -/
theorem planeWitt_mul_dagger_add : planeWitt * planeWittDagger + planeWittDagger * planeWitt = 1 := by
  simp only [planeWitt, planeWittDagger, sub_mul, mul_sub, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_tmul_generator_mul_self, one_tmul_generator_one_mul_zero,
    smul_smul]
  match_scalars
  · linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  ring

/-- `e₁ = 𝔣 − 𝔣†`. -/
theorem one_tmul_generator_zero_eq :
    (1 : ℂ) ⊗ₜ[ℝ] euclideanCliffordGenerator (n := 2) 0 = planeWitt - planeWittDagger := by
  simp only [planeWitt, planeWittDagger]
  module

/-- `e₂ = i(𝔣 + 𝔣†)`. -/
theorem one_tmul_generator_one_eq :
    (1 : ℂ) ⊗ₜ[ℝ] euclideanCliffordGenerator (n := 2) 1 =
      Complex.I • (planeWitt + planeWittDagger) := by
  simp only [planeWitt, planeWittDagger]
  match_scalars
  · linear_combination (1 : ℂ) * Complex.I_sq
  ring

theorem planeWitt_mul_planeWitt_mul (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2) :
    planeWitt * (planeWitt * x) = 0 := by
  rw [← mul_assoc, planeWitt_mul_self, zero_mul]

theorem planeWittDagger_mul_planeWittDagger_mul (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2) :
    planeWittDagger * (planeWittDagger * x) = 0 := by
  rw [← mul_assoc, planeWittDagger_mul_self, zero_mul]

/-- `𝔣𝔣†𝔣 = 𝔣`. -/
theorem planeWitt_mul_planeWittDagger_mul_planeWitt :
    planeWitt * (planeWittDagger * planeWitt) = planeWitt := by
  rw [eq_sub_of_add_eq' planeWitt_mul_dagger_add, mul_sub, mul_one,
    planeWitt_mul_planeWitt_mul, sub_zero]

/-- `𝔣†𝔣𝔣† = 𝔣†`. -/
theorem planeWittDagger_mul_planeWitt_mul_planeWittDagger :
    planeWittDagger * (planeWitt * planeWittDagger) = planeWittDagger := by
  rw [eq_sub_of_add_eq planeWitt_mul_dagger_add, mul_sub, mul_one,
    planeWittDagger_mul_planeWittDagger_mul, sub_zero]

/-- **`𝔣𝔣†` is an idempotent**. -/
theorem planeWittIdempotent_mul_self :
    planeWitt * planeWittDagger * (planeWitt * planeWittDagger) = planeWitt * planeWittDagger := by
  rw [mul_assoc, planeWittDagger_mul_planeWitt_mul_planeWittDagger]

theorem nontrivial_complexClifford_two : Nontrivial (ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2) :=
  (complexCliffordEquiv 1).toEquiv.nontrivial

theorem planeWitt_ne_zero : planeWitt ≠ 0 := by
  have := nontrivial_complexClifford_two
  intro h
  have h1 := planeWitt_mul_dagger_add
  rw [h, zero_mul, mul_zero, add_zero] at h1
  exact zero_ne_one h1

/-- **`𝔣𝔣† ≠ 0`**: if `𝔣𝔣† = 0` then `𝔣 = 𝔣𝔣†𝔣 = 0`. -/
theorem planeWittIdempotent_ne_zero : planeWitt * planeWittDagger ≠ 0 := by
  intro h
  apply planeWitt_ne_zero
  rw [← planeWitt_mul_planeWittDagger_mul_planeWitt, ← mul_assoc, h, zero_mul]

/-- The `ℂ`-span of `𝔣𝔣†`, `𝔣†𝔣`, `𝔣`, `𝔣†`. -/
private def wittSpan : Submodule ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2) :=
  Submodule.span ℂ {planeWitt * planeWittDagger, planeWittDagger * planeWitt, planeWitt,
    planeWittDagger}

private theorem mul_mem_wittSpan {a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2}
    (ha : a = planeWitt ∨ a = planeWittDagger) {t : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2}
    (ht : t ∈ wittSpan) : a * t ∈ wittSpan := by
  induction ht using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    have hs : ∀ y, y = planeWitt * planeWittDagger ∨ y = planeWittDagger * planeWitt ∨
        y = planeWitt ∨ y = planeWittDagger → y ∈ wittSpan := fun y hy =>
      Submodule.subset_span (by simpa using hy)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases ha with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl
    · rw [planeWitt_mul_planeWitt_mul]; exact zero_mem _
    · rw [planeWitt_mul_planeWittDagger_mul_planeWitt]; exact hs _ (by simp)
    · rw [planeWitt_mul_self]; exact zero_mem _
    · exact hs _ (by simp)
    · rw [planeWittDagger_mul_planeWitt_mul_planeWittDagger]; exact hs _ (by simp)
    · rw [planeWittDagger_mul_planeWittDagger_mul]; exact zero_mem _
    · exact hs _ (by simp)
    · rw [planeWittDagger_mul_self]; exact zero_mem _

/-- `𝔣𝔣†`, `𝔣†𝔣`, `𝔣`, `𝔣†` span `ℂ₂`. -/
private theorem mem_wittSpan (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2) : c ∈ wittSpan := by
  have hone : ∀ a : EuclideanCliffordAlgebra 2, (1 : ℂ) ⊗ₜ[ℝ] a ∈ wittSpan := by
    intro a
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, tmul_smul, ← Algebra.TensorProduct.one_def,
        ← planeWitt_mul_dagger_add]
      exact Submodule.smul_of_tower_mem _ _ (add_mem (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp)))
    | add x y hx hy => rw [tmul_add]; exact add_mem hx hy
    | ι_mul x m hx =>
      have hm : CliffordAlgebra.ι (euclideanQuadraticForm 2) m =
          m 0 • euclideanCliffordGenerator 0 + m 1 • euclideanCliffordGenerator 1 := by
        rw [euclideanCliffordGenerator, euclideanCliffordGenerator, ← map_smul, ← map_smul,
          ← map_add]
        congr 1
        ext i
        fin_cases i <;> simp [standardBasisVector]
      rw [← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul, hm, tmul_add, tmul_smul,
        tmul_smul, add_mul, smul_mul_assoc, smul_mul_assoc, one_tmul_generator_zero_eq,
        one_tmul_generator_one_eq, sub_mul, smul_mul_assoc, add_mul]
      refine add_mem (Submodule.smul_of_tower_mem _ _ (sub_mem (mul_mem_wittSpan (Or.inl rfl) hx)
        (mul_mem_wittSpan (Or.inr rfl) hx))) (Submodule.smul_of_tower_mem _ _
          (Submodule.smul_mem _ _ (add_mem (mul_mem_wittSpan (Or.inl rfl) hx)
            (mul_mem_wittSpan (Or.inr rfl) hx))))
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul z a =>
    rw [← mul_one z, ← smul_eq_mul, ← smul_tmul']
    exact Submodule.smul_mem _ z (hone a)

/-- **`𝔣𝔣†` is a primitive idempotent of `ℂ₂`**: `𝔣𝔣† ℂ₂ 𝔣𝔣† = ℂ 𝔣𝔣†`. -/
theorem planeWittIdempotent_primitive (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2) :
    ∃ z : ℂ, planeWitt * planeWittDagger * c * (planeWitt * planeWittDagger) =
      z • (planeWitt * planeWittDagger) := by
  induction mem_wittSpan c using Submodule.span_induction with
  | zero => exact ⟨0, by rw [mul_zero, zero_mul, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨z + w, by rw [mul_add, add_mul, hz, hw, add_smul]⟩
  | smul c x _ hx =>
    obtain ⟨z, hz⟩ := hx
    exact ⟨c * z, by rw [mul_smul_comm, smul_mul_assoc, hz, smul_smul]⟩
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [one_smul, planeWittIdempotent_mul_self, planeWittIdempotent_mul_self]⟩
    · refine ⟨0, ?_⟩
      rw [zero_smul, mul_assoc planeWitt, planeWittDagger_mul_planeWittDagger_mul, mul_zero,
        zero_mul]
    · refine ⟨0, ?_⟩
      rw [zero_smul, mul_assoc, mul_assoc, ← mul_assoc planeWitt planeWitt,
        planeWitt_mul_self, zero_mul, mul_zero, mul_zero]
    · refine ⟨0, ?_⟩
      rw [zero_smul, mul_assoc planeWitt, planeWittDagger_mul_self, mul_zero, zero_mul]

/-- **`𝔣𝔣†` is a nonzero primitive idempotent of `ℂ₂`**, so `S = ℂ₂ 𝔣𝔣†` is a spinor space. -/
theorem planeWittIdempotent_isPrimitive :
    planeWitt * planeWittDagger * (planeWitt * planeWittDagger) = planeWitt * planeWittDagger ∧
      planeWitt * planeWittDagger ≠ 0 ∧
      ∀ c, ∃ z : ℂ, planeWitt * planeWittDagger * c * (planeWitt * planeWittDagger) =
        z • (planeWitt * planeWittDagger) :=
  ⟨planeWittIdempotent_mul_self, planeWittIdempotent_ne_zero, planeWittIdempotent_primitive⟩

/-! ### The example `x² 𝔣𝔣† = M₂ + X M₁ + X² M₀` -/

theorem complexPolynomialConst_C_mul (c : ℂ) (p : MvPolynomial (Fin n) ℂ)
    (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst (C c * p) a = c • complexPolynomialConst p a := by
  rw [← smul_eq_C_mul, complexPolynomialConst_smul_left]

theorem complexPolynomialConst_mul_C (p : MvPolynomial (Fin n) ℂ) (c : ℂ)
    (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst (p * C c) a = complexPolynomialConst p (c • a) := by
  rw [mul_comm, complexPolynomialConst_C_mul, complexPolynomialConst_smul_right]

theorem complexPolynomialConst_one (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    complexPolynomialConst 1 a = complexCliffordConst n a := by
  rw [complexPolynomialConst, map_one, one_mul]

/-- **`X = z 𝔣 − z^c 𝔣†`** in the plane, `z = x + iy`, `z^c = x − iy`. -/
theorem complexPositionVector_two :
    complexPositionVector 2 =
      complexPolynomialConst (X 0 + C Complex.I * X 1) planeWitt -
        complexPolynomialConst (X 0 - C Complex.I * X 1) planeWittDagger := by
  rw [complexPositionVector, Fin.sum_univ_two, one_tmul_generator_zero_eq,
    one_tmul_generator_one_eq]
  simp only [complexPolynomialConst_add_left, complexPolynomialConst_sub_left,
    complexPolynomialConst_C_mul, complexPolynomialConst_sub_right,
    complexPolynomialConst_add_right, complexPolynomialConst_smul_right]
  module

/-- **The decomposition of `x² 𝔣𝔣†`** in the spinor Fischer decomposition of the plane:
`x² 𝔣𝔣† = M₂ + X M₁ + X² M₀` with `M₂ = ¼ (z^c)² 𝔣𝔣†`, `M₁ = ¼ z 𝔣†`, `M₀ = −½ 𝔣𝔣†`,
`z = x + iy`, `z^c = x − iy`. -/
theorem complexPolynomialConst_X_sq_planeWitt :
    complexPolynomialConst (X 0 ^ 2) (planeWitt * planeWittDagger) =
      (1 / 4 : ℂ) • complexPolynomialConst ((X 0 - C Complex.I * X 1) ^ 2)
          (planeWitt * planeWittDagger) +
        complexPolynomialPosition 2
          ((1 / 4 : ℂ) • complexPolynomialConst (X 0 + C Complex.I * X 1) planeWittDagger) +
        complexPolynomialPositionPower 2 2
          (-(1 / 2 : ℂ) • complexPolynomialConst 1 (planeWitt * planeWittDagger)) := by
  set z : MvPolynomial (Fin 2) ℂ := X 0 + C Complex.I * X 1 with hz
  set zc : MvPolynomial (Fin 2) ℂ := X 0 - C Complex.I * X 1 with hzc
  have h1 : ∀ p : MvPolynomial (Fin 2) ℂ, complexPositionVector 2 *
      complexPolynomialConst p planeWittDagger =
        complexPolynomialConst (z * p) (planeWitt * planeWittDagger) := fun p => by
    rw [complexPositionVector_two, sub_mul, complexPolynomialConst_mul, complexPolynomialConst_mul,
      planeWittDagger_mul_self, complexPolynomialConst_zero_right, sub_zero]
  have h2 : complexPositionVector 2 * complexPolynomialConst 1 (planeWitt * planeWittDagger) =
      -complexPolynomialConst zc planeWittDagger := by
    rw [complexPositionVector_two, sub_mul, complexPolynomialConst_mul, complexPolynomialConst_mul,
      planeWitt_mul_planeWitt_mul, planeWittDagger_mul_planeWitt_mul_planeWittDagger,
      complexPolynomialConst_zero_right, zero_sub, mul_one]
  have hpoly : C 4 * X 0 ^ 2 = zc ^ 2 + z * z + C 2 * (z * zc) := by
    rw [hz, hzc, show (C 4 : MvPolynomial (Fin 2) ℂ) = 4 from map_ofNat C 4,
      show (C 2 : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat C 2]
    ring
  have h4 := congrArg (fun p => complexPolynomialConst p (planeWitt * planeWittDagger)) hpoly
  simp only [complexPolynomialConst_add_left, complexPolynomialConst_C_mul] at h4
  rw [complexPolynomialPosition_eq_mul, complexPolynomialPositionPower_eq_mul,
    pow_two (complexPositionVector 2), mul_assoc,
    mul_smul_comm, mul_smul_comm, mul_smul_comm, h1, h2, mul_neg, h1,
    show complexPolynomialConst (X 0 ^ 2) (planeWitt * planeWittDagger) = (1 / 4 : ℂ) •
      (4 : ℂ) • complexPolynomialConst (X 0 ^ 2) (planeWitt * planeWittDagger) by
        rw [smul_smul]; norm_num, h4]
  module

/-- `p(x) a` with `a 𝔣𝔣† = a` takes its values in the spinor space `ℂ₂𝔣𝔣†`. -/
theorem complexPolynomialConst_mem_spinorPolynomialSubmodule (p : MvPolynomial (Fin 2) ℂ)
    {a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2} (ha : a * (planeWitt * planeWittDagger) = a) :
    complexPolynomialConst p a ∈ spinorPolynomialSubmodule (planeWitt * planeWittDagger) := by
  rw [mem_spinorPolynomialSubmodule, complexRightMul_eq_mul, ← complexPolynomialConst_one,
    complexPolynomialConst_mul, mul_one, ha]

/-- **`M₂ = ¼ (z^c)² 𝔣𝔣†` is a spinor-valued spherical monogenic of degree 2.** -/
theorem planeFischer_M₂_mem :
    (1 / 4 : ℂ) • complexPolynomialConst ((X 0 - C Complex.I * X 1) ^ 2)
        (planeWitt * planeWittDagger) ∈
      spinorMonogenicSubmodule (planeWitt * planeWittDagger) 2 := by
  refine Submodule.smul_mem _ _ ⟨mem_complexMonogenicSubmodule.2 ⟨?_, ?_⟩,
    complexPolynomialConst_mem_spinorPolynomialSubmodule _ planeWittIdempotent_mul_self⟩
  · exact complexPolynomialConst_mem_complexHomogeneousSubmodule
      (((isHomogeneous_X ℂ 0).sub ((isHomogeneous_C_mul_X _ _))).pow 2) _
  · have h0 : pderiv 0 ((X 0 - C Complex.I * X 1 : MvPolynomial (Fin 2) ℂ) ^ 2) =
        (X 0 - C Complex.I * X 1) * C 2 := by
      rw [show (C 2 : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat C 2]
      simp [pderiv_X]
      ring
    have h1 : pderiv 1 ((X 0 - C Complex.I * X 1 : MvPolynomial (Fin 2) ℂ) ^ 2) =
        (X 0 - C Complex.I * X 1) * C (-2 * Complex.I) := by
      rw [map_mul, map_neg, show (C 2 : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat C 2]
      simp [pderiv_X]
      ring
    rw [complexPolynomialDirac_complexPolynomialConst, Fin.sum_univ_two, h0, h1,
      complexPolynomialConst_mul_C, complexPolynomialConst_mul_C,
      ← complexPolynomialConst_add_right, one_tmul_generator_zero_eq, one_tmul_generator_one_eq,
      sub_mul, smul_mul_assoc, add_mul, planeWitt_mul_planeWitt_mul,
      planeWittDagger_mul_planeWitt_mul_planeWittDagger, zero_sub, zero_add, smul_neg, smul_smul]
    convert complexPolynomialConst_zero_right _ using 2
    match_scalars
    linear_combination (-2 : ℂ) * Complex.I_sq

/-- **`M₁ = ¼ z 𝔣†` is a spinor-valued spherical monogenic of degree 1.** -/
theorem planeFischer_M₁_mem :
    (1 / 4 : ℂ) • complexPolynomialConst (X 0 + C Complex.I * X 1) planeWittDagger ∈
      spinorMonogenicSubmodule (planeWitt * planeWittDagger) 1 := by
  refine Submodule.smul_mem _ _ ⟨mem_complexMonogenicSubmodule.2 ⟨?_, ?_⟩,
    complexPolynomialConst_mem_spinorPolynomialSubmodule _
      planeWittDagger_mul_planeWitt_mul_planeWittDagger⟩
  · exact complexPolynomialConst_mem_complexHomogeneousSubmodule
      ((isHomogeneous_X ℂ 0).add (isHomogeneous_C_mul_X _ _)) _
  · have h0 : pderiv 0 (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 2) ℂ) = 1 * C 1 := by
      simp [pderiv_X]
    have h1 : pderiv 1 (X 0 + C Complex.I * X 1 : MvPolynomial (Fin 2) ℂ) = 1 * C Complex.I := by
      simp [pderiv_X]
    rw [complexPolynomialDirac_complexPolynomialConst, Fin.sum_univ_two, h0, h1,
      complexPolynomialConst_mul_C, complexPolynomialConst_mul_C,
      ← complexPolynomialConst_add_right, one_tmul_generator_zero_eq, one_tmul_generator_one_eq,
      sub_mul, smul_mul_assoc, add_mul, planeWittDagger_mul_self, sub_zero, add_zero, one_smul,
      smul_smul]
    convert complexPolynomialConst_zero_right _ using 2
    match_scalars
    linear_combination Complex.I_sq

/-- **`M₀ = −½ 𝔣𝔣†` is a spinor-valued spherical monogenic of degree 0.** -/
theorem planeFischer_M₀_mem :
    -(1 / 2 : ℂ) • complexPolynomialConst 1 (planeWitt * planeWittDagger) ∈
      spinorMonogenicSubmodule (planeWitt * planeWittDagger) 0 := by
  refine Submodule.smul_mem _ _ ⟨mem_complexMonogenicSubmodule.2 ⟨?_, ?_⟩,
    complexPolynomialConst_mem_spinorPolynomialSubmodule _ planeWittIdempotent_mul_self⟩
  · exact complexPolynomialConst_mem_complexHomogeneousSubmodule (isHomogeneous_one _ _) _
  · rw [complexPolynomialDirac_complexPolynomialConst]
    simp [complexPolynomialConst]

/-- The position vector at `(1, 0)` is `e₁`. -/
theorem complexCliffordPolynomialEval_complexPositionVector_two :
    complexCliffordPolynomialEval (Pi.single 0 1) (complexPositionVector 2) =
      (1 : ℂ) ⊗ₜ[ℝ] euclideanCliffordGenerator (n := 2) 0 := by
  simp [complexPositionVector, complexCliffordPolynomialEval_complexPolynomialConst,
    Fin.sum_univ_two]

/-- **The decomposition with `M₁ = −¼ z 𝔣` fails**: `x² 𝔣𝔣† ≠ M₂ + X(−¼ z 𝔣) + X² M₀`.  At
`(x, y) = (1, 0)` it would read `𝔣𝔣† = ¼ + ½ 𝔣𝔣†` in `ℂ₂`, and multiplying by `𝔣` on the left
gives `0 = ¼ 𝔣`. -/
theorem complexPolynomialConst_X_sq_planeWitt_ne :
    complexPolynomialConst (X 0 ^ 2) (planeWitt * planeWittDagger) ≠
      (1 / 4 : ℂ) • complexPolynomialConst ((X 0 - C Complex.I * X 1) ^ 2)
          (planeWitt * planeWittDagger) +
        complexPolynomialPosition 2
          (-(1 / 4 : ℂ) • complexPolynomialConst (X 0 + C Complex.I * X 1) planeWitt) +
        complexPolynomialPositionPower 2 2
          (-(1 / 2 : ℂ) • complexPolynomialConst 1 (planeWitt * planeWittDagger)) := by
  intro h
  have h' := congrArg (fun y => planeWitt * complexCliffordPolynomialEval (Pi.single 0 1) y) h
  simp only [complexPolynomialPosition_eq_mul, complexPolynomialPositionPower_eq_mul, map_add,
    map_smul, map_mul, map_pow, complexCliffordPolynomialEval_complexPolynomialConst,
    complexCliffordPolynomialEval_complexPositionVector_two] at h'
  simp only [map_sub, map_mul, aeval_X, aeval_C, map_one, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), Complex.ofReal_one, Complex.ofReal_zero,
    mul_zero, sub_zero, add_zero, one_pow, one_smul] at h'
  rw [pow_two, mul_assoc, one_tmul_generator_mul_mul_self] at h'
  simp [one_tmul_generator_zero_eq, mul_add, sub_mul, planeWitt_mul_planeWitt_mul,
    planeWitt_mul_self, planeWitt_mul_planeWittDagger_mul_planeWitt] at h'
  exact planeWitt_ne_zero ((smul_eq_zero.1 h'.symm).resolve_left (by norm_num))

end CliffordAnalysis

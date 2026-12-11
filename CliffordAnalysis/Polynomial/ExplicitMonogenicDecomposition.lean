/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.DiracIterate
public import CliffordAnalysis.Polynomial.FischerPositionPower
public import CliffordAnalysis.Polynomial.PseudoMonogenicFischer
public import ClassicalAnalysis.PolynomialFischer.ExplicitHarmonicDecomposition

/-!
# Explicit monogenic decompositions of `x₁³ + x₂³`

The monogenic decomposition (Fischer decomposition) `f = x³m₀ + x²m₁ + xm₂ + m₃` of
`(x₁³ + x₂³)e₀` in `R₂ = Cl_{0,2}`, computed out, and its regroupings into `(2)`- and
`(3)`-monogenic parts; and the pseudo-monogenic decomposition of `x₁³ + x₂³` in `R_{1,1}`, read
off the pseudo-harmonic one through `x² = r̃²` and `D̃² = Δ̃`.  These are the worked examples
of [BCRS89], §§2–4, where the REDUCE procedures `HMD`, `HPMD` and `HPGMD` print them; by the
uniqueness of the decompositions (`almansi_unique`, `polymonogenicFischer_isInternal`,
`pseudoPolymonogenic_expansion_unique`) each is *the* decomposition.  The regrouping into
`(3)`-monogenic parts as [BCRS89] prints it fails: its degree-`3` part, with `⅜e₀` for `⅝e₀` in
front of `x₁³` and of `x₂³`, is not `(3)`-monogenic (`polynomialDiracIterate_three_ne_zero`).

The computations run in the coordinates `p₀ + e₁p₁ + e₂p₂ + e₁e₂p₁₂` of `R₂ ⊗ ℝ[x₁, x₂]`
(`planeCliffordPolynomial`), on which `x` and `D` act by explicit formulas
(`polynomialPosition_planeCliffordPolynomial`, `polynomialDirac_planeCliffordPolynomial`).

## Main results

* `sum_cubes_monogenic_decomposition`: `(x₁³ + x₂³)e₀ = x³m₀ + x²m₁ + xm₂ + m₃`, `mⱼ ∈ 𝓜ⱼ`.
* `sum_cubes_biharmonic_decomposition`: `x₁³ + x₂³ = x²v₁ + v₃` with `D²vⱼ = 0`.
* `sum_cubes_trimonogenic_decomposition`: `(x₁³ + x₂³)e₀ = x³v₀ + v₃` with `D³vⱼ = 0`.
* `polynomialDiracIterate_three_ne_zero`: the printed `v₃` has `D³v₃ ≠ 0`.
* `sum_cubes_pseudoMonogenic_decomposition`: `x₁³ + x₂³ = x²ṽ₁ + ṽ₃` in `R_{1,1}`, `D̃²ṽⱼ = 0`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The coordinates `p₀ + e₁p₁ + e₂p₂ + e₁e₂p₁₂` of a polynomial with values in `R₂`, the
generators `e₁, e₂` being `euclideanCliffordGenerator 0, 1`. -/
def planeCliffordPolynomial (p₀ p₁ p₂ p₁₂ : MvPolynomial (Fin 2) ℝ) : CliffordPolynomial 2 :=
  (1 : EuclideanCliffordAlgebra 2) ⊗ₜ p₀ + euclideanCliffordGenerator 0 ⊗ₜ p₁ +
    euclideanCliffordGenerator 1 ⊗ₜ p₂ +
      (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) ⊗ₜ p₁₂

namespace PlaneCliffordPolynomial

/-- `e₁e₁ = −1`. -/
private theorem e₁_mul_e₁ :
    euclideanCliffordGenerator (0 : Fin 2) * euclideanCliffordGenerator 0 = -1 :=
  euclideanCliffordGenerator_sq 0

/-- `e₂e₂ = −1`. -/
private theorem e₂_mul_e₂ :
    euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 1 = -1 :=
  euclideanCliffordGenerator_sq 1

/-- `e₂e₁ = −e₁e₂`. -/
private theorem e₂_mul_e₁ :
    euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0 =
      -(euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) :=
  eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (by decide))

/-- `e₁(e₁e₂) = −e₂`. -/
private theorem e₁_mul_e₁e₂ :
    euclideanCliffordGenerator (0 : Fin 2) *
        (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) =
      -euclideanCliffordGenerator 1 := by
  rw [← mul_assoc, e₁_mul_e₁, neg_one_mul]

/-- `e₂(e₁e₂) = e₁`. -/
private theorem e₂_mul_e₁e₂ :
    euclideanCliffordGenerator (1 : Fin 2) *
        (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) =
      euclideanCliffordGenerator 0 := by
  rw [← mul_assoc, e₂_mul_e₁, neg_mul, mul_assoc, e₂_mul_e₂, mul_neg_one, neg_neg]

end PlaneCliffordPolynomial

open PlaneCliffordPolynomial

@[simp]
theorem planeCliffordPolynomial_zero : planeCliffordPolynomial 0 0 0 0 = 0 := by
  simp [planeCliffordPolynomial]

@[simp]
theorem planeCliffordPolynomial_add (p₀ p₁ p₂ p₁₂ q₀ q₁ q₂ q₁₂ : MvPolynomial (Fin 2) ℝ) :
    planeCliffordPolynomial p₀ p₁ p₂ p₁₂ + planeCliffordPolynomial q₀ q₁ q₂ q₁₂ =
      planeCliffordPolynomial (p₀ + q₀) (p₁ + q₁) (p₂ + q₂) (p₁₂ + q₁₂) := by
  simp only [planeCliffordPolynomial, tmul_add]
  abel

@[simp]
theorem planeCliffordPolynomial_neg (p₀ p₁ p₂ p₁₂ : MvPolynomial (Fin 2) ℝ) :
    -planeCliffordPolynomial p₀ p₁ p₂ p₁₂ = planeCliffordPolynomial (-p₀) (-p₁) (-p₂) (-p₁₂) := by
  simp only [planeCliffordPolynomial, tmul_neg]
  abel

@[simp]
theorem planeCliffordPolynomial_sub (p₀ p₁ p₂ p₁₂ q₀ q₁ q₂ q₁₂ : MvPolynomial (Fin 2) ℝ) :
    planeCliffordPolynomial p₀ p₁ p₂ p₁₂ - planeCliffordPolynomial q₀ q₁ q₂ q₁₂ =
      planeCliffordPolynomial (p₀ - q₀) (p₁ - q₁) (p₂ - q₂) (p₁₂ - q₁₂) := by
  simp only [planeCliffordPolynomial, tmul_sub]
  abel

@[simp]
theorem planeCliffordPolynomial_smul (c : ℝ) (p₀ p₁ p₂ p₁₂ : MvPolynomial (Fin 2) ℝ) :
    c • planeCliffordPolynomial p₀ p₁ p₂ p₁₂ =
      planeCliffordPolynomial (c • p₀) (c • p₁) (c • p₂) (c • p₁₂) := by
  simp only [planeCliffordPolynomial, smul_add, tmul_smul]

@[simp]
theorem one_tmul_eq_planeCliffordPolynomial (p : MvPolynomial (Fin 2) ℝ) :
    (1 : EuclideanCliffordAlgebra 2) ⊗ₜ p = planeCliffordPolynomial p 0 0 0 := by
  simp [planeCliffordPolynomial]

@[simp]
theorem e₁_tmul_eq_planeCliffordPolynomial (p : MvPolynomial (Fin 2) ℝ) :
    euclideanCliffordGenerator (0 : Fin 2) ⊗ₜ p = planeCliffordPolynomial 0 p 0 0 := by
  simp [planeCliffordPolynomial]

@[simp]
theorem e₂_tmul_eq_planeCliffordPolynomial (p : MvPolynomial (Fin 2) ℝ) :
    euclideanCliffordGenerator (1 : Fin 2) ⊗ₜ p = planeCliffordPolynomial 0 0 p 0 := by
  simp [planeCliffordPolynomial]

@[simp]
theorem e₁e₂_tmul_eq_planeCliffordPolynomial (p : MvPolynomial (Fin 2) ℝ) :
    (euclideanCliffordGenerator (0 : Fin 2) * euclideanCliffordGenerator 1) ⊗ₜ p =
      planeCliffordPolynomial 0 0 0 p := by
  simp [planeCliffordPolynomial]

/-- `x(p₀ + e₁p₁ + e₂p₂ + e₁e₂p₁₂)`, with `x = e₁x₁ + e₂x₂`. -/
theorem polynomialPosition_planeCliffordPolynomial (p₀ p₁ p₂ p₁₂ : MvPolynomial (Fin 2) ℝ) :
    polynomialPosition (planeCliffordPolynomial p₀ p₁ p₂ p₁₂) =
      planeCliffordPolynomial (-(X 0 * p₁) - X 1 * p₂) (X 0 * p₀ + X 1 * p₁₂)
        (X 1 * p₀ - X 0 * p₁₂) (X 0 * p₂ - X 1 * p₁) := by
  have hx (a : EuclideanCliffordAlgebra 2) (p : MvPolynomial (Fin 2) ℝ) :
      polynomialPositionLinearMap (a ⊗ₜ[ℝ] p) =
        (euclideanCliffordGenerator 0 * a) ⊗ₜ (X 0 * p) +
          (euclideanCliffordGenerator 1 * a) ⊗ₜ (X 1 * p) := by
    rw [← Fin.sum_univ_two (fun i => (euclideanCliffordGenerator i * a) ⊗ₜ[ℝ] (X i * p))]
    exact polynomialPosition_tmul a p
  simp only [planeCliffordPolynomial, polynomialPosition, map_add, hx, mul_one, e₁_mul_e₁,
    e₂_mul_e₂, e₂_mul_e₁, e₁_mul_e₁e₂, e₂_mul_e₁e₂, neg_tmul, tmul_add, tmul_sub, tmul_neg]
  abel

/-- `D(p₀ + e₁p₁ + e₂p₂ + e₁e₂p₁₂)`, with `D = e₁∂₁ + e₂∂₂`. -/
theorem polynomialDirac_planeCliffordPolynomial (p₀ p₁ p₂ p₁₂ : MvPolynomial (Fin 2) ℝ) :
    polynomialDirac (planeCliffordPolynomial p₀ p₁ p₂ p₁₂) =
      planeCliffordPolynomial (-pderiv 0 p₁ - pderiv 1 p₂) (pderiv 0 p₀ + pderiv 1 p₁₂)
        (pderiv 1 p₀ - pderiv 0 p₁₂) (pderiv 0 p₂ - pderiv 1 p₁) := by
  have hD (a : EuclideanCliffordAlgebra 2) (p : MvPolynomial (Fin 2) ℝ) :
      polynomialDirac (a ⊗ₜ[ℝ] p) =
        (euclideanCliffordGenerator 0 * a) ⊗ₜ pderiv 0 p +
          (euclideanCliffordGenerator 1 * a) ⊗ₜ pderiv 1 p := by
    rw [polynomialDirac_eq_sum, Fin.sum_univ_two]
    rfl
  simp only [planeCliffordPolynomial, polynomialDirac_add, hD, mul_one, e₁_mul_e₁,
    e₂_mul_e₂, e₂_mul_e₁, e₁_mul_e₁e₂, e₂_mul_e₁e₂, neg_tmul, tmul_add, tmul_sub, tmul_neg]
  abel

/-- `p₀ + e₁p₁ + e₂p₂ + e₁e₂p₁₂` is homogeneous of degree `k` when its coordinates are. -/
private theorem planeCliffordPolynomial_mem_homogeneous {k : ℕ} {p₀ p₁ p₂ p₁₂ : MvPolynomial (Fin 2) ℝ}
    (h₀ : p₀.IsHomogeneous k) (h₁ : p₁.IsHomogeneous k) (h₂ : p₂.IsHomogeneous k)
    (h₁₂ : p₁₂.IsHomogeneous k) :
    planeCliffordPolynomial p₀ p₁ p₂ p₁₂ ∈ homogeneousCliffordSubmodule 2 k :=
  Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (CliffordPolynomial.tmul_mem_homogeneous _ h₀) (CliffordPolynomial.tmul_mem_homogeneous _ h₁))
    (CliffordPolynomial.tmul_mem_homogeneous _ h₂)) (CliffordPolynomial.tmul_mem_homogeneous _ h₁₂)

/-- Equal coordinates give equal polynomials. -/
private theorem planeCliffordPolynomial_congr {p₀ p₁ p₂ p₁₂ q₀ q₁ q₂ q₁₂ : MvPolynomial (Fin 2) ℝ}
    (h₀ : p₀ = q₀) (h₁ : p₁ = q₁) (h₂ : p₂ = q₂) (h₁₂ : p₁₂ = q₁₂) :
    planeCliffordPolynomial p₀ p₁ p₂ p₁₂ = planeCliffordPolynomial q₀ q₁ q₂ q₁₂ := by
  rw [h₀, h₁, h₂, h₁₂]

/-- A polynomial with values in `R₂` whose `e₁`-coordinate is nonzero is nonzero. -/
theorem planeCliffordPolynomial_ne_zero_of_e₁ {p₀ p₁ p₂ p₁₂ : MvPolynomial (Fin 2) ℝ}
    (h : p₁ ≠ 0) : planeCliffordPolynomial p₀ p₁ p₂ p₁₂ ≠ 0 := by
  classical
  intro h0
  have hc := congrArg
    (fun f => TensorProduct.equivFinsuppOfBasisLeft (euclideanCliffordBasis 2) f {0}) h0
  have e₀ : (1 : EuclideanCliffordAlgebra 2) = euclideanCliffordBasis 2 ∅ :=
    (euclideanCliffordBasis_empty 2).symm
  have e₁ : euclideanCliffordGenerator (0 : Fin 2) = euclideanCliffordBasis 2 {0} :=
    (euclideanCliffordBasis_singleton 0).symm
  have e₂ : euclideanCliffordGenerator (1 : Fin 2) = euclideanCliffordBasis 2 {1} :=
    (euclideanCliffordBasis_singleton 1).symm
  have e₁₂ : euclideanCliffordGenerator (0 : Fin 2) * euclideanCliffordGenerator 1 =
      euclideanCliffordBasis 2 {0, 1} := by
    rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial,
      Finset.sort_insert (r := fun a b : Fin 2 => a ≤ b) (s := {1}) (a := 0) (by simp) (by simp),
      Finset.sort_singleton]
    simp [euclideanCliffordGenerator]
  simp only [planeCliffordPolynomial] at hc
  rw [e₁₂, e₀, e₁, e₂] at hc
  simp only [map_add, Finsupp.add_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply,
    Module.Basis.repr_self, Finsupp.single_apply, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hc
  simp [show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide] at hc
  exact h hc

/-- Normalize an explicit `R₂`-valued polynomial to its coordinates. -/
macro (name := planeSimpTactic) "plane_simp" : tactic =>
  `(tactic| simp only [polynomialPositionPower, polynomialDiracIterate, add_tmul, sub_tmul,
    neg_tmul, ← smul_tmul', one_tmul_eq_planeCliffordPolynomial, e₁_tmul_eq_planeCliffordPolynomial,
    e₂_tmul_eq_planeCliffordPolynomial, e₁e₂_tmul_eq_planeCliffordPolynomial,
    planeCliffordPolynomial_add, planeCliffordPolynomial_neg, planeCliffordPolynomial_sub,
    planeCliffordPolynomial_smul, polynomialPosition_planeCliffordPolynomial,
    polynomialDirac_planeCliffordPolynomial, ← planeCliffordPolynomial_zero])

/-- Close `planeCliffordPolynomial p₀ p₁ p₂ p₁₂ = planeCliffordPolynomial q₀ q₁ q₂ q₁₂`
coordinate by coordinate. -/
macro (name := planeCoordsTactic) "plane_coords" : tactic =>
  `(tactic| (refine planeCliffordPolynomial_congr ?_ ?_ ?_ ?_ <;>
    (apply MvPolynomial.funext; intro x
     simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply] <;>
     ring)))

/-! ### The monogenic decomposition: `HMD` -/

/-- The monogenic decomposition (3) of `(x₁³ + x₂³)e₀` in `R₂`:
`(x₁³ + x₂³)e₀ = x³m₀ + x²m₁ + xm₂ + m₃` with `m₀ = ⅜e₁ + ⅜e₂`,
`m₁ = ⅜e₁e₂(x₂ − x₁) − ⅜e₀(x₁ + x₂)`, `m₂ = ⅛e₂(x₁² − x₂²) + ⅛e₁(x₂² − x₁²) + ¼(e₁ + e₂)x₁x₂`,
`m₃ = ⅛(e₁e₂ + e₀)x₂³ + ⅛(−e₁e₂ + e₀)x₁³ + ⅜e₁e₂(x₁x₂² − x₁²x₂) − ⅜e₀(x₁x₂² + x₁²x₂)`, each
`mⱼ ∈ 𝓜ⱼ`. -/
theorem sum_cubes_monogenic_decomposition (m₀ m₁ m₂ m₃ : CliffordPolynomial 2)
    (m₀_eq : m₀ = ((3 / 8 : ℝ) • euclideanCliffordGenerator 0 +
      (3 / 8 : ℝ) • euclideanCliffordGenerator 1) ⊗ₜ 1)
    (m₁_eq : m₁ = ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ
      (X 1 - X 0) - ((3 / 8 : ℝ) • 1) ⊗ₜ (X 0 + X 1))
    (m₂_eq : m₂ = ((1 / 8 : ℝ) • euclideanCliffordGenerator 1) ⊗ₜ (X 0 ^ 2 - X 1 ^ 2) +
      ((1 / 8 : ℝ) • euclideanCliffordGenerator 0) ⊗ₜ (X 1 ^ 2 - X 0 ^ 2) +
      ((1 / 4 : ℝ) • (euclideanCliffordGenerator 0 + euclideanCliffordGenerator 1)) ⊗ₜ
        (X 0 * X 1))
    (m₃_eq : m₃ = ((1 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1 + 1))
        ⊗ₜ (X 1 ^ 3) +
      ((1 / 8 : ℝ) • (-(euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) + 1)) ⊗ₜ
        (X 0 ^ 3) +
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ
        (X 0 * X 1 ^ 2 - X 0 ^ 2 * X 1) -
      ((3 / 8 : ℝ) • 1) ⊗ₜ (X 0 * X 1 ^ 2 + X 0 ^ 2 * X 1)) :
    (1 : EuclideanCliffordAlgebra 2) ⊗ₜ (X 0 ^ 3 + X 1 ^ 3) =
        polynomialPositionPower 3 m₀ + polynomialPositionPower 2 m₁ + polynomialPosition m₂ + m₃ ∧
      m₀ ∈ homogeneousMonogenicSubmodule 2 0 ∧ m₁ ∈ homogeneousMonogenicSubmodule 2 1 ∧
        m₂ ∈ homogeneousMonogenicSubmodule 2 2 ∧ m₃ ∈ homogeneousMonogenicSubmodule 2 3 := by
  subst m₀_eq m₁_eq m₂_eq m₃_eq
  simp only [mem_homogeneousMonogenicSubmodule, PolynomialMonogenic]
  plane_simp
  refine ⟨by plane_coords, ⟨?_, by plane_coords⟩, ⟨?_, by plane_coords⟩, ⟨?_, by plane_coords⟩,
    ⟨?_, by plane_coords⟩⟩ <;>
  exact planeCliffordPolynomial_mem_homogeneous (by is_homogeneous) (by is_homogeneous)
    (by is_homogeneous) (by is_homogeneous)

/-! ### The polymonogenic decompositions: `HPMD` -/

/-- The `(2)`-monogenic decomposition (4), `l = 2`, of `x₁³ + x₂³` in `R₂`:
`x₁³ + x₂³ = x²v₁ + v₃` with `v₁ = −¾x₁ − ¾x₂` and `v₃ = ¼(x₁³ + x₂³) − ¾(x₁²x₂ + x₁x₂²)`, both
homogeneous with `D²vⱼ = 0`. -/
theorem sum_cubes_biharmonic_decomposition (v₁ v₃ : CliffordPolynomial 2)
    (v₁_eq : v₁ = (1 : EuclideanCliffordAlgebra 2) ⊗ₜ ((-(3 / 4) : ℝ) • X 0 - (3 / 4 : ℝ) • X 1))
    (v₃_eq : v₃ = (1 : EuclideanCliffordAlgebra 2) ⊗ₜ ((1 / 4 : ℝ) • (X 0 ^ 3 + X 1 ^ 3) -
      (3 / 4 : ℝ) • (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2))) :
    (1 : EuclideanCliffordAlgebra 2) ⊗ₜ (X 0 ^ 3 + X 1 ^ 3) = polynomialPositionPower 2 v₁ + v₃ ∧
      (v₁ ∈ homogeneousCliffordSubmodule 2 1 ∧ polynomialDiracIterate 2 v₁ = 0) ∧
        (v₃ ∈ homogeneousCliffordSubmodule 2 3 ∧ polynomialDiracIterate 2 v₃ = 0) := by
  subst v₁_eq v₃_eq
  plane_simp
  refine ⟨by plane_coords, ⟨?_, by plane_coords⟩, ⟨?_, by plane_coords⟩⟩ <;>
  exact planeCliffordPolynomial_mem_homogeneous (by is_homogeneous) (by is_homogeneous)
    (by is_homogeneous) (by is_homogeneous)

/-- The `(3)`-monogenic decomposition (4), `l = 3`, of `(x₁³ + x₂³)e₀` in `R₂`:
`(x₁³ + x₂³)e₀ = x³v₀ + v₃` with `v₀ = ⅜e₁ + ⅜e₂` and
`v₃ = (⅝e₀ − ⅜e₁e₂)x₂³ + (⅝e₀ + ⅜e₁e₂)x₁³ + (⅜e₁e₂ − ⅜e₀)x₁x₂² − (⅜e₁e₂ + ⅜e₀)x₁²x₂`, both
homogeneous with `D³vⱼ = 0`. -/
theorem sum_cubes_trimonogenic_decomposition (v₀ v₃ : CliffordPolynomial 2)
    (v₀_eq : v₀ = ((3 / 8 : ℝ) • euclideanCliffordGenerator 0 +
      (3 / 8 : ℝ) • euclideanCliffordGenerator 1) ⊗ₜ 1)
    (v₃_eq : v₃ = ((5 / 8 : ℝ) • 1 -
        (3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ (X 1 ^ 3) +
      ((5 / 8 : ℝ) • 1 +
        (3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ (X 0 ^ 3) +
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) -
        (3 / 8 : ℝ) • 1) ⊗ₜ (X 0 * X 1 ^ 2) -
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) +
        (3 / 8 : ℝ) • 1) ⊗ₜ (X 0 ^ 2 * X 1)) :
    (1 : EuclideanCliffordAlgebra 2) ⊗ₜ (X 0 ^ 3 + X 1 ^ 3) = polynomialPositionPower 3 v₀ + v₃ ∧
      (v₀ ∈ homogeneousCliffordSubmodule 2 0 ∧ polynomialDiracIterate 3 v₀ = 0) ∧
        (v₃ ∈ homogeneousCliffordSubmodule 2 3 ∧ polynomialDiracIterate 3 v₃ = 0) := by
  subst v₀_eq v₃_eq
  plane_simp
  refine ⟨by plane_coords, ⟨?_, by plane_coords⟩, ⟨?_, by plane_coords⟩⟩ <;>
  exact planeCliffordPolynomial_mem_homogeneous (by is_homogeneous) (by is_homogeneous)
    (by is_homogeneous) (by is_homogeneous)

/-- The degree-`3` part of the `(3)`-monogenic decomposition of `(x₁³ + x₂³)e₀` with `⅜e₀` for
`⅝e₀` in front of `x₂³` and `x₁³`,
`(⅜e₀ − ⅜e₁e₂)x₂³ + (⅜e₀ + ⅜e₁e₂)x₁³ + (⅜e₁e₂ − ⅜e₀)x₁x₂² − (⅜e₁e₂ + ⅜e₀)x₁²x₂`, is not
`(3)`-monogenic: `D³` of it is `³⁄₂(e₁ + e₂)`. -/
theorem polynomialDiracIterate_three_ne_zero (v₃ : CliffordPolynomial 2)
    (v₃_eq : v₃ = ((3 / 8 : ℝ) • 1 -
        (3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ (X 1 ^ 3) +
      ((3 / 8 : ℝ) • 1 +
        (3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ (X 0 ^ 3) +
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) -
        (3 / 8 : ℝ) • 1) ⊗ₜ (X 0 * X 1 ^ 2) -
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) +
        (3 / 8 : ℝ) • 1) ⊗ₜ (X 0 ^ 2 * X 1)) :
    polynomialDiracIterate 3 v₃ ≠ 0 := by
  subst v₃_eq
  plane_simp
  rw [planeCliffordPolynomial_zero]
  refine planeCliffordPolynomial_ne_zero_of_e₁ fun h => ?_
  have := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, map_ofNat] at this

/-! ### The pseudo-monogenic decomposition: `HPGMD` -/

/-- The `(2)`-pseudo-monogenic decomposition (§4 (c)) of `x₁³ + x₂³` in `R_{1,1}`,
`β = (−a₁, a₂)`, `aᵢ > 0`: `x₁³ + x₂³ = x²ṽ₁ + ṽ₃` with `ṽ₁ = (−¾a₂x₁ + ¾a₁x₂)/(a₁a₂)` and
`ṽ₃ = (¾a₂²x₂²x₁ + ¼a₂a₁x₂³ + ¼a₂a₁x₁³ + ¾a₁²x₂x₁²)/(a₁a₂)`, both homogeneous with
`D̃²ṽⱼ = 0`: read off `sum_cubes_pseudoHarmonic_decomposition` through `x² = r̃²` and
`D̃² = Δ̃`. -/
theorem sum_cubes_pseudoMonogenic_decomposition {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₃ h₁ : MvPolynomial (Fin 2) ℝ)
    (h₃_eq : h₃ = C (a₁ * a₂)⁻¹ * (C (3 / 4 * a₂ ^ 2) * X 1 ^ 2 * X 0 +
      C (1 / 4 * a₂ * a₁) * X 1 ^ 3 + C (1 / 4 * a₂ * a₁) * X 0 ^ 3 +
      C (3 / 4 * a₁ ^ 2) * X 1 * X 0 ^ 2))
    (h₁_eq : h₁ = C (a₁ * a₂)⁻¹ * (C (-(3 / 4) * a₂) * X 0 + C (3 / 4 * a₁) * X 1)) :
    (1 : CliffordAlgebra (pseudoQuadraticForm ![-a₁, a₂])) ⊗ₜ (X 0 ^ 3 + X 1 ^ 3) =
        pseudoPosition ![-a₁, a₂] ^ 2 * (1 ⊗ₜ h₁) + 1 ⊗ₜ h₃ ∧
      ((1 ⊗ₜ h₁ : PseudoCliffordPolynomial ![-a₁, a₂]) ∈ pseudoHomogeneous ![-a₁, a₂] 1 ∧
        (pseudoDirac ![-a₁, a₂] ^ 2) (1 ⊗ₜ h₁) = 0) ∧
      ((1 ⊗ₜ h₃ : PseudoCliffordPolynomial ![-a₁, a₂]) ∈ pseudoHomogeneous ![-a₁, a₂] 3 ∧
        (pseudoDirac ![-a₁, a₂] ^ 2) (1 ⊗ₜ h₃) = 0) := by
  obtain ⟨hsum, ⟨hh₃, hΔ₃⟩, ⟨hh₁, hΔ₁⟩⟩ :=
    sum_cubes_pseudoHarmonic_decomposition ha₁ ha₂ h₃ h₁ h₃_eq h₁_eq
  have hβ : ∀ i, (![-a₁, a₂] : Fin 2 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> simp [ha₁.ne', ha₂.ne']
  have hD (h : MvPolynomial (Fin 2) ℝ) (hΔ : pseudoLaplacian ![-a₁, a₂] h = 0) :
      (pseudoDirac ![-a₁, a₂] ^ 2) (1 ⊗ₜ h) = 0 := by
    rw [pow_two, pseudoDirac_mul_self hβ, LinearMap.lTensor_tmul, hΔ, tmul_zero]
  refine ⟨?_, ⟨tmul_mem_pseudoHomogeneous _ hh₁, hD h₁ hΔ₁⟩,
    ⟨tmul_mem_pseudoHomogeneous _ hh₃, hD h₃ hΔ₃⟩⟩
  rw [pow_two, pseudoPosition_mul_self, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← tmul_add,
    add_comm (_ * h₁), ← hsum]

end CliffordAnalysis

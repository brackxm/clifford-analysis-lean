/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Exponential
public import CliffordAnalysis.Polynomial.CliffordHStar

/-!
# Elementary monogenic functions: the exponential for `n = 1, 2`, and the norm of `p(x, t)`

[BDS82, 15.6, pp. 125–126]: the decompositions `E = K cosh(|t| x₀) + L sinh(|t| x₀)/|t|` and
`E = E₂ − E₁` of the exponential function of `CKSmooth/Exponential.lean`, made explicit in the
two cases `n = 1` and `n = 2`; and [BDS82, 15.7.2, p. 127], the norm of `p(x, t)`. The source's
`t₁, t₂`, `x₁, x₂` are `t 0, t 1`, `x 0, x 1` here, its `e₁, e₂` the generators
`ι(standardBasisVector 0)`, `ι(standardBasisVector 1)`, and its `e₀` the unit `1`.

## `n = 1` [BDS82, 15.6.1, p. 125]

`K(t, x) = cos(t₁ x₁) + sin(t₁ x₁) e₁` and `L = −D K = t₁ sin(t₁ x₁) e₁ + t₁ cos(t₁ x₁)`
(`cliffordExpBoundary_one`, `neg_smoothDirac_cliffordExpBoundary_one`), so `L = t₁ K` and
`E(t, x) = e^{t₁ x₀} (cos(t₁ x₁) + sin(t₁ x₁) e₁)` (`cliffordExp_one`), which is
`exp(t₁ z₁ e₁)`, `z₁ e₁ = x₁ e₁ + x₀`, in `Cl_{0,1} ≅ ℂ`; the parts are
`−E₁ = ½ (1 + t₁/|t₁|) K e^{|t₁| x₀}` and `E₂ = ½ (1 − t₁/|t₁|) K e^{−|t₁| x₀}`
(`neg_cliffordExpLower_one`, `cliffordExpUpper_one`), the decomposition of `e^{−itz}`: for
`t₁ ≠ 0` one of the two parts vanishes.

## `n = 2` [BDS82, 15.6.2, p. 126]

With `cⱼ = cos(tⱼ xⱼ)`, `sⱼ = sin(tⱼ xⱼ)`, `K = c₁c₂ + s₁c₂ e₁ + c₁s₂ e₂ + s₁s₂ e₁e₂`
(`cliffordExpBoundary_two`) and
`D K = −(t₁ + t₂) c₁c₂ − (t₁ − t₂) s₁c₂ e₁ − (t₁ + t₂) c₁s₂ e₂ − (t₁ − t₂) s₁s₂ e₁e₂`
(`smoothDirac_cliffordExpBoundary_two`): `e₁ ∂₁ K = −t₁ K`, while `e₂` passes the first factor
as `e₂ (c₁ + s₁ e₁) = (c₁ − s₁ e₁) e₂`. Hence the source's formulae
`−E₁ = ½ e^{|t| x₀} [(1 + (t₁ + t₂)/|t|) c₁c₂ + (1 + (t₁ − t₂)/|t|) s₁c₂ e₁`
`+ (1 + (t₁ + t₂)/|t|) c₁s₂ e₂ + (1 + (t₁ − t₂)/|t|) s₁s₂ e₁e₂]` and the same for
`E₂` with `e^{−|t| x₀}` and `1 − ⋯` (`neg_cliffordExpLower_two`, `cliffordExpUpper_two`),
`|t| = (t₁² + t₂²)^{1/2}`. The source does not give `L` for `n = 2`; it is `−D K` above.

The printed formulae read `−E(t, x)` for `−E₁(t, x)`, and, in `E₂`, `(1 − (t + t₂)/|t|)` and
`e sin(t₁x₁)` in the first two terms, for `(1 − (t₁ + t₂)/|t|)` and `e₁ sin(t₁x₁)`.

## The norm of `p(x, t)` [BDS82, 15.7.2, p. 127]

`|p(x, t)|₀² = (p, p)₀ = 2ⁿ (⟨x, t⟩² + x₀² |t|²)` for `p(x, t) = ⟨x, t⟩ − x₀ t`
(`cliffordInnerZero_planeWavePoly`), `(·, ·)₀` the inner product of [BDS82, 1.11]
(`Polynomial/CliffordHStar.lean`); the source's `|p(x, t)|₀ = 2^{n/2} |p(x, t)|` is its square
root.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ### `n = 1` -/

section One

/-- The generator `e₁` of `Cl_{0,1}`. -/
local notation "𝕖" => CliffordAlgebra.ι (euclideanQuadraticForm 1) (standardBasisVector 0)

/-- `e₁² = −1` in `Cl_{0,1}`. -/
theorem cl1_gen_mul_self : 𝕖 * 𝕖 = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector, map_neg, map_one]

/-- **`K(t, x) = cos(t₁ x₁) + sin(t₁ x₁) e₁`** [BDS82, 15.6.1, p. 125], `n = 1`. -/
theorem cliffordExpBoundary_one (t x : EuclideanPoint 1) :
    cliffordExpBoundary t x = cliffordExpFactor t 0 x := by
  simp [cliffordExpBoundary, cliffordExpProduct, List.finRange_succ]

/-- `K = exp(t₁ x₁ e₁)` as functions, `n = 1`. -/
theorem cliffordExpBoundary_one_eq (t : EuclideanPoint 1) :
    cliffordExpBoundary t = cliffordExpFactor t 0 :=
  funext (cliffordExpBoundary_one t)

/-- `D K = −t₁ K` for `n = 1`. -/
theorem smoothDirac_cliffordExpBoundary_one (t x : EuclideanPoint 1) :
    smoothDirac (cliffordExpBoundary t) x = (-(t 0)) • cliffordExpBoundary t x := by
  rw [cliffordExpBoundary_one_eq, smoothDirac, Fin.sum_univ_one, smoothPartial_cliffordExpFactor,
    ite_eq_left rfl, cliffordExpFactorDeriv, cliffordExpFactor, smul_eq_mul, mul_add, mul_smul_comm,
    mul_smul_comm, mul_one, cl1_gen_mul_self]
  module

/-- **`L(t, x) = t₁ sin(t₁ x₁) e₁ + t₁ cos(t₁ x₁)`** [BDS82, 15.6.1, p. 125], `n = 1`,
`L = −D K`. -/
theorem neg_smoothDirac_cliffordExpBoundary_one (t x : EuclideanPoint 1) :
    -smoothDirac (cliffordExpBoundary t) x =
      (t 0 * Real.sin (t 0 * x 0)) • 𝕖 + (t 0 * Real.cos (t 0 * x 0)) • (1 : _) := by
  rw [smoothDirac_cliffordExpBoundary_one, cliffordExpBoundary_one, cliffordExpFactor]
  module

/-- `|t| = |t₁|` for `n = 1`. -/
theorem sqrt_sum_sq_fin_one (t : EuclideanPoint 1) : √(∑ i, t i ^ 2) = |t 0| := by
  rw [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]

/-- **`E(t, x) = e^{t₁ x₀} (cos(t₁ x₁) + sin(t₁ x₁) e₁)`** [BDS82, 15.6.1, p. 125], `n = 1`: the
source's `e₀ cos(t₁ z₁) + e₁ sin(t₁ z₁) = K ch(|t₁| x₀) + L sh(|t₁| x₀)/|t₁|`, with `L = t₁ K`. -/
theorem cliffordExp_one (t : EuclideanPoint 1) (p : ℝ × EuclideanPoint 1) :
    cliffordExp t p = Real.exp (t 0 * p.1) • cliffordExpFactor t 0 p.2 := by
  have h : Real.cosh (|t 0| * p.1) - Real.sinh (|t 0| * p.1) / |t 0| * (-(t 0)) =
      Real.exp (t 0 * p.1) := by
    rcases lt_trichotomy (t 0) 0 with h | h | h
    · rw [abs_of_neg h, neg_mul, Real.cosh_neg, Real.sinh_neg, div_mul_eq_mul_div,
        neg_mul_neg, mul_div_assoc, div_neg, div_self h.ne, mul_neg_one, sub_neg_eq_add,
        Real.cosh_add_sinh]
    · simp [h]
    · rw [abs_of_pos h, div_mul_eq_mul_div, mul_neg, neg_div, mul_div_assoc, div_self h.ne',
        mul_one, sub_neg_eq_add, Real.cosh_add_sinh]
  rw [cliffordExp, sqrt_sum_sq_fin_one, smoothDirac_cliffordExpBoundary_one, smul_smul,
    cliffordExpBoundary_one, ← sub_smul, h]

/-- **`−E₁(t, x) = ½ (1 + t₁/|t₁|) K(t, x) e^{|t₁| x₀}`** [BDS82, 15.6.1, p. 125], `n = 1`. -/
theorem neg_cliffordExpLower_one (t : EuclideanPoint 1) (p : ℝ × EuclideanPoint 1) :
    -cliffordExpLower t p =
      ((1 / 2) * (1 + t 0 / |t 0|) * Real.exp (|t 0| * p.1)) • cliffordExpFactor t 0 p.2 := by
  rw [cliffordExpLower, sqrt_sum_sq_fin_one, smoothDirac_cliffordExpBoundary_one,
    cliffordExpBoundary_one]
  rw [div_eq_mul_inv]
  module

/-- **`E₂(t, x) = ½ (1 − t₁/|t₁|) K(t, x) e^{−|t₁| x₀}`** [BDS82, 15.6.1, p. 125], `n = 1`. -/
theorem cliffordExpUpper_one (t : EuclideanPoint 1) (p : ℝ × EuclideanPoint 1) :
    cliffordExpUpper t p =
      ((1 / 2) * (1 - t 0 / |t 0|) * Real.exp (-(|t 0| * p.1))) • cliffordExpFactor t 0 p.2 := by
  rw [cliffordExpUpper, sqrt_sum_sq_fin_one, smoothDirac_cliffordExpBoundary_one,
    cliffordExpBoundary_one]
  rw [div_eq_mul_inv]
  module

end One

/-! ### `n = 2` -/

section Two

/-- The generator `e₁` of `Cl_{0,2}`. -/
local notation "𝕖₁" => CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0)

/-- The generator `e₂` of `Cl_{0,2}`. -/
local notation "𝕖₂" => CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1)

/-- `e₁² = −1` in `Cl_{0,2}`. -/
theorem cl2_gen₁_mul_self : 𝕖₁ * 𝕖₁ = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector, map_neg, map_one]

/-- `e₂² = −1` in `Cl_{0,2}`. -/
theorem cl2_gen₂_mul_self : 𝕖₂ * 𝕖₂ = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector, map_neg, map_one]

/-- `e₂ e₁ = −e₁ e₂`. -/
theorem cl2_gen₂_mul_gen₁ : 𝕖₂ * 𝕖₁ = -(𝕖₁ * 𝕖₂) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm 2)
    (standardBasisVector 1) (standardBasisVector 0)
  rw [euclideanQuadraticForm_polar_standardBasisVector (by decide), map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `e₁ (e₁ e₂) = −e₂`. -/
theorem cl2_gen₁_mul_gen₁_mul_gen₂ : 𝕖₁ * (𝕖₁ * 𝕖₂) = -𝕖₂ := by
  rw [← mul_assoc, cl2_gen₁_mul_self, neg_one_mul]

/-- `e₂ (e₁ e₂) = e₁`. -/
theorem cl2_gen₂_mul_gen₁_mul_gen₂ : 𝕖₂ * (𝕖₁ * 𝕖₂) = 𝕖₁ := by
  rw [← mul_assoc, cl2_gen₂_mul_gen₁, neg_mul, mul_assoc, cl2_gen₂_mul_self, mul_neg_one, neg_neg]

/-- `K = exp(t₁ x₁ e₁) exp(t₂ x₂ e₂)`, `n = 2`. -/
theorem cliffordExpBoundary_two_eq_mul (t : EuclideanPoint 2) :
    cliffordExpBoundary t = fun x => cliffordExpFactor t 0 x * cliffordExpProduct t [1] x := by
  funext x
  simp [cliffordExpBoundary, cliffordExpProduct, List.finRange_succ]

/-- The one-factor product `exp(t₂ x₂ e₂)`. -/
theorem cliffordExpProduct_singleton (t : EuclideanPoint 2) :
    cliffordExpProduct t [1] = cliffordExpFactor t 1 := by
  funext x
  simp [cliffordExpProduct]

/-- **`K = c₁c₂ + s₁c₂ e₁ + c₁s₂ e₂ + s₁s₂ e₁e₂`** [BDS82, 15.6.2, p. 126], `n = 2`. -/
theorem cliffordExpBoundary_two (t x : EuclideanPoint 2) :
    cliffordExpBoundary t x =
      (Real.cos (t 0 * x 0) * Real.cos (t 1 * x 1)) • (1 : _) +
        (Real.sin (t 0 * x 0) * Real.cos (t 1 * x 1)) • 𝕖₁ +
        (Real.cos (t 0 * x 0) * Real.sin (t 1 * x 1)) • 𝕖₂ +
        (Real.sin (t 0 * x 0) * Real.sin (t 1 * x 1)) • (𝕖₁ * 𝕖₂) := by
  rw [cliffordExpBoundary_two_eq_mul, cliffordExpProduct_singleton]
  simp only [cliffordExpFactor, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- **`D K` for `n = 2`** [BDS82, 15.6.2, p. 126]:
`D K = −(t₁ + t₂) c₁c₂ − (t₁ − t₂) s₁c₂ e₁ − (t₁ + t₂) c₁s₂ e₂ − (t₁ − t₂) s₁s₂ e₁e₂`. -/
theorem smoothDirac_cliffordExpBoundary_two (t x : EuclideanPoint 2) :
    smoothDirac (cliffordExpBoundary t) x =
      (-(t 0 + t 1) * (Real.cos (t 0 * x 0) * Real.cos (t 1 * x 1))) • (1 : _) +
        (-(t 0 - t 1) * (Real.sin (t 0 * x 0) * Real.cos (t 1 * x 1))) • 𝕖₁ +
        (-(t 0 + t 1) * (Real.cos (t 0 * x 0) * Real.sin (t 1 * x 1))) • 𝕖₂ +
        (-(t 0 - t 1) * (Real.sin (t 0 * x 0) * Real.sin (t 1 * x 1))) • (𝕖₁ * 𝕖₂) := by
  have d0 := fun x => (cliffordSmooth_cliffordExpFactor t 0).differentiable_cliffordCoordinates x
  have d1 := fun x => (cliffordSmooth_cliffordExpFactor t 1).differentiable_cliffordCoordinates x
  rw [cliffordExpBoundary_two_eq_mul, cliffordExpProduct_singleton, smoothDirac,
    Fin.sum_univ_two, smoothPartial_mul_apply 0 (d0 x) (d1 x),
    smoothPartial_mul_apply 1 (d0 x) (d1 x), smoothPartial_cliffordExpFactor,
    smoothPartial_cliffordExpFactor, smoothPartial_cliffordExpFactor,
    smoothPartial_cliffordExpFactor, ite_eq_left rfl, ite_eq_right (by decide),
    ite_eq_right (by decide),
    ite_eq_left rfl]
  simp only [cliffordExpFactor, cliffordExpFactorDeriv, smul_eq_mul, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, zero_mul, mul_zero, add_zero,
    cl2_gen₁_mul_self, cl2_gen₂_mul_self, cl2_gen₂_mul_gen₁, cl2_gen₁_mul_gen₁_mul_gen₂,
    cl2_gen₂_mul_gen₁_mul_gen₂]
  module

/-- `|t| = (t₁² + t₂²)^{1/2}` for `n = 2`. -/
theorem sqrt_sum_sq_fin_two (t : EuclideanPoint 2) : √(∑ i, t i ^ 2) = √(t 0 ^ 2 + t 1 ^ 2) := by
  rw [Fin.sum_univ_two]

/-- **The lower part for `n = 2`** [BDS82, 15.6.2, p. 126]: with `|t| = (t₁² + t₂²)^{1/2}`,
`−E₁(t, x) = ½ e^{|t| x₀} [(1 + (t₁ + t₂)/|t|) c₁c₂ + (1 + (t₁ − t₂)/|t|) s₁c₂ e₁`
`+ (1 + (t₁ + t₂)/|t|) c₁s₂ e₂ + (1 + (t₁ − t₂)/|t|) s₁s₂ e₁e₂]`. -/
theorem neg_cliffordExpLower_two (t : EuclideanPoint 2) (p : ℝ × EuclideanPoint 2) :
    -cliffordExpLower t p =
      ((1 / 2) * Real.exp (√(t 0 ^ 2 + t 1 ^ 2) * p.1)) •
        (((1 + (t 0 + t 1) / √(t 0 ^ 2 + t 1 ^ 2)) *
            (Real.cos (t 0 * p.2 0) * Real.cos (t 1 * p.2 1))) • (1 : _) +
        ((1 + (t 0 - t 1) / √(t 0 ^ 2 + t 1 ^ 2)) *
            (Real.sin (t 0 * p.2 0) * Real.cos (t 1 * p.2 1))) • 𝕖₁ +
        ((1 + (t 0 + t 1) / √(t 0 ^ 2 + t 1 ^ 2)) *
            (Real.cos (t 0 * p.2 0) * Real.sin (t 1 * p.2 1))) • 𝕖₂ +
        ((1 + (t 0 - t 1) / √(t 0 ^ 2 + t 1 ^ 2)) *
            (Real.sin (t 0 * p.2 0) * Real.sin (t 1 * p.2 1))) • (𝕖₁ * 𝕖₂)) := by
  rw [cliffordExpLower, sqrt_sum_sq_fin_two, smoothDirac_cliffordExpBoundary_two,
    cliffordExpBoundary_two]
  simp only [div_eq_mul_inv]
  module

/-- **The upper part for `n = 2`** [BDS82, 15.6.2, p. 126]: with `|t| = (t₁² + t₂²)^{1/2}`,
`E₂(t, x) = ½ e^{−|t| x₀} [(1 − (t₁ + t₂)/|t|) c₁c₂ + (1 − (t₁ − t₂)/|t|) s₁c₂ e₁`
`+ (1 − (t₁ + t₂)/|t|) c₁s₂ e₂ + (1 − (t₁ − t₂)/|t|) s₁s₂ e₁e₂]`. -/
theorem cliffordExpUpper_two (t : EuclideanPoint 2) (p : ℝ × EuclideanPoint 2) :
    cliffordExpUpper t p =
      ((1 / 2) * Real.exp (-(√(t 0 ^ 2 + t 1 ^ 2) * p.1))) •
        (((1 - (t 0 + t 1) / √(t 0 ^ 2 + t 1 ^ 2)) *
            (Real.cos (t 0 * p.2 0) * Real.cos (t 1 * p.2 1))) • (1 : _) +
        ((1 - (t 0 - t 1) / √(t 0 ^ 2 + t 1 ^ 2)) *
            (Real.sin (t 0 * p.2 0) * Real.cos (t 1 * p.2 1))) • 𝕖₁ +
        ((1 - (t 0 + t 1) / √(t 0 ^ 2 + t 1 ^ 2)) *
            (Real.cos (t 0 * p.2 0) * Real.sin (t 1 * p.2 1))) • 𝕖₂ +
        ((1 - (t 0 - t 1) / √(t 0 ^ 2 + t 1 ^ 2)) *
            (Real.sin (t 0 * p.2 0) * Real.sin (t 1 * p.2 1))) • (𝕖₁ * 𝕖₂)) := by
  rw [cliffordExpUpper, sqrt_sum_sq_fin_two, smoothDirac_cliffordExpBoundary_two,
    cliffordExpBoundary_two]
  simp only [div_eq_mul_inv]
  module

end Two

/-! ### The norm of `p(x, t)` -/

section PlaneWavePoly

variable {n : ℕ}

/-- **The norm of `p(x, t)`** [BDS82, 15.7.2, p. 127]: `|p(x, t)|₀² = (p, p)₀ =
2ⁿ (⟨x, t⟩² + x₀² |t|²)`, `p(x, t) = ⟨x, t⟩ − x₀ t`: `p p̄ = (⟨x, t⟩ − x₀ t)(⟨x, t⟩ + x₀ t)
= ⟨x, t⟩² − x₀² t²` and `t² = −|t|²`. -/
theorem cliffordInnerZero_planeWavePoly (t : EuclideanSpace ℝ (Fin n))
    (p : ℝ × EuclideanPoint n) :
    cliffordInnerZero n (planeWavePoly t p) (planeWavePoly t p) =
      2 ^ n * ((∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2) := by
  set c := ∑ j, p.2 j * euclideanSpaceEquiv n t j
  set v := CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t)
  have hv : v * v = (-‖t‖ ^ 2) • (1 : EuclideanCliffordAlgebra n) := by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum,
      Algebra.algebraMap_eq_smul_one,
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [euclideanSpaceEquiv]
  have hp : planeWavePoly t p = c • (1 : EuclideanCliffordAlgebra n) - p.1 • v := rfl
  have hconj :
      cliffordConj (planeWavePoly t p) = c • (1 : EuclideanCliffordAlgebra n) + p.1 • v := by
    rw [hp, map_sub, map_smul, map_smul, cliffordConj_one, cliffordConj_ι, smul_neg,
      sub_neg_eq_add]
  have hprod : planeWavePoly t p * cliffordConj (planeWavePoly t p) =
      (c ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2) • (1 : EuclideanCliffordAlgebra n) := by
    rw [hconj, hp]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hv]
    module
  rw [cliffordInnerZero, hprod, map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one]

end PlaneWavePoly

end CliffordAnalysis

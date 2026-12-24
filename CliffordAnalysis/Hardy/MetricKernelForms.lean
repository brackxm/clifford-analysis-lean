/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MetricPlemelj

/-!
# The anisotropic Cauchy kernel when `e₀` is orthogonal to `ℝᵐ`

[BDKD07b, conference version, §§2–3]: on `ℝ^{m+1} = ℝ × ℝᵐ` with the metric `G̃` and
`x = (x⁰, x̲)`, the source writes the kernels `C_g`, `P_g`, `Q_g` a second time through
`x⁰ + e⁰x̲`, and the Cauchy–Riemann operator as `D_g = ∂ₓ₀ + ē₀∂̲_g`. These forms hold when
`u = (g₀₁, …, g₀ₘ) = 0`, the case of [Felsberg] in which `e₀` is orthogonal to `ℝᵐ`, and fail
otherwise. Here:

* `mul_cliffordConj_add_metricDualBasis_mul` — `(x⁰ + e⁰x̲)(x⁰ + e⁰x̲)‾ = (x⁰)² + g⁰⁰|x̲|²_G`, the
  square of the norm `|x⁰ + e⁰x̲|` of the source;
* `metricSq_cons_of_mixedRow_eq_zero` — for `u = 0`, `|x|²_g = (g⁰⁰)⁻¹((x⁰)² + g⁰⁰|x̲|²_G)`, and
  `metricPoissonKernel_cons_of_mixedRow_eq_zero`, `metricConjPoissonKernel_cons_of_mixedRow_eq_zero`,
  `metricCauchyKernel_cons_of_mixedRow_eq_zero` — **the forms of the source for `u = 0`**:
  `C_g(x) = (g⁰⁰)^{(m+1)/2}(1/a_{m+1})(x⁰ + e⁰x̲)/|x⁰ + e⁰x̲|^{m+1}`, and the same for `P_g`, `Q_g`;
* `not_forall_metricPoissonKernel_cons_eq_printed`, `not_forall_metricConjPoissonKernel_cons_eq_printed`,
  `not_forall_metricCauchyKernel_cons_eq_printed` — the three forms fail for the witness metric
  `G̃ = (2, e₁ᵀ; e₁, 𝟏)`;
* `not_forall_metricCauchyKernel_eq_split_printed`, `not_forall_metricCauchyIntegral_eq_split_printed`
  — the printed splits `C_g = ½(P_g + ē⁰Q_g)`, `𝒞_g[f] = ½𝒫_g[f] + ½ē⁰𝒬_g[f]` (the factor `ē₀e⁰`
  missing) fail for the witness metric;
* `not_forall_metricCauchyRiemann_eq_printed`,
  `not_forall_metricDirac_eq_printed` — the printed `D_g = ∂ₓ₀ + ē₀∂̲_g` and `∂_g = e⁰D_g` fail for
  the witness metric and `f = x⁰`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis Filter Topology MeasureTheory Set
open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (m + 1)

/-! ## The norm of `x⁰ + e⁰x̲` -/

private theorem metricSpatialVector_cons (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ)
    (y : EuclideanPoint m) :
    metricSpatialVector Gt (Fin.cons t y) = metricVector Gt (Fin.cons 0 y) := by
  rw [metricSpatialVector, Fin.tail_cons]

/-- `e⁰e⁰ = −g⁰⁰`. -/
private theorem metricDualBasis_mul_self {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (k : Fin n) : metricDualBasis Gt k * metricDualBasis Gt k = algebraMap ℝ _ (-Gt⁻¹ k k) := by
  rw [metricDualBasis, metricVector_mul_self hG, metricSq, ← metricInner, metricInner_dual_dual hG]

private theorem algebraMap_add_mul_aux {A : Type*} [Ring A] [Algebra ℝ A] (t s g : ℝ) (e v : A)
    (hve : v * e = -(e * v)) (hvv : v * v = algebraMap ℝ A (-s))
    (hee : e * e = algebraMap ℝ A (-g)) :
    (algebraMap ℝ A t + e * v) * (algebraMap ℝ A t + v * e) = algebraMap ℝ A (t ^ 2 + g * s) := by
  have hX : e * v * (v * e) = algebraMap ℝ A (g * s) := by
    rw [mul_assoc, ← mul_assoc v v e, hvv, Algebra.commutes, ← mul_assoc, hee, ← map_mul]
    congr 1
    ring
  rw [add_mul, mul_add, mul_add, hX, hve, mul_neg, Algebra.commutes t (e * v), ← map_mul,
    map_add (algebraMap ℝ A) (t ^ 2), sq]
  abel

/-- **`(x⁰ + e⁰x̲)(x⁰ + e⁰x̲)‾ = (x⁰)² + g⁰⁰|x̲|²_G`**: the square of the norm `|x⁰ + e⁰x̲|` of
[BDKD07b, conference version, §2]. -/
theorem mul_cliffordConj_add_metricDualBasis_mul {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (t : ℝ) (y : EuclideanPoint m) :
    (algebraMap ℝ _ t + metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y)) *
        cliffordConj (algebraMap ℝ _ t + metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y)) =
      algebraMap ℝ _ (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) := by
  have hanti := metricDualBasis_zero_mul_spatial_add hG (Fin.cons t y)
  rw [metricSpatialVector_cons] at hanti
  have hc : cliffordConj (algebraMap ℝ (EuclideanCliffordAlgebra (m + 1)) t +
      metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y)) =
        algebraMap ℝ _ t + metricVector Gt (Fin.cons 0 y) * metricDualBasis Gt 0 := by
    rw [map_add, Algebra.algebraMap_eq_smul_one, map_smul, cliffordConj_one, cliffordConj_mul,
      metricDualBasis, cliffordConj_metricVector, cliffordConj_metricVector, neg_mul_neg]
  rw [hc]
  refine algebraMap_add_mul_aux _ _ _ _ _ (eq_neg_of_add_eq_zero_right hanti) ?_
    (metricDualBasis_mul_self hG 0)
  rw [metricVector_mul_self hG, metricSq_cons_zero hG]

/-! ## The case `u = 0` -/

/-- **For `u = 0`, `|x|²_g = (g⁰⁰)⁻¹((x⁰)² + g⁰⁰|x̲|²_G)`**. -/
theorem metricSq_cons_of_mixedRow_eq_zero {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (hu : mixedRow Gt = 0) (t : ℝ) (y : EuclideanPoint m) :
    metricSq Gt (Fin.cons t y) =
      (Gt⁻¹ 0 0)⁻¹ * (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) := by
  have h00 : 0 < Gt⁻¹ 0 0 := hG.inv.diag_pos
  have hw : metricShift Gt = 0 := by rw [metricShift, hu, mulVec_zero]
  have hc : schurComplement Gt = (Gt⁻¹ 0 0)⁻¹ :=
    eq_inv_of_mul_eq_one_left (schurComplement_mul_inv_zero_zero hG)
  rw [metricSq_cons hG.isHermitian (posDef_spatialBlock hG), hw, smul_zero, add_zero, hc]
  field_simp
  ring

private theorem rpow_inv_mul {g S : ℝ} (hg : 0 < g) (hS : 0 ≤ S) (p : ℝ) :
    (g⁻¹ * S) ^ (-p) = g ^ p * S ^ (-p) := by
  rw [Real.mul_rpow (inv_nonneg.2 hg.le) hS, Real.inv_rpow hg.le, Real.rpow_neg hg.le, inv_inv]

private theorem sq_add_inv_mul_metricSq_nonneg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (t : ℝ) (y : EuclideanPoint m) :
    0 ≤ t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y :=
  add_nonneg (sq_nonneg t) (mul_nonneg hG.inv.diag_pos.le
    (metricSq_nonneg (posDef_spatialBlock hG) y))

/-- **`P_g(x) = (2/a_{m+1})(g⁰⁰)^{(m+1)/2} x⁰/|x⁰ + e⁰x̲|^{m+1}`** for `u = 0`
[BDKD07b, conference version, §3]. -/
theorem metricPoissonKernel_cons_of_mixedRow_eq_zero {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (hu : mixedRow Gt = 0) (t : ℝ) (y : EuclideanPoint m) :
    metricPoissonKernel Gt (Fin.cons t y) = 2 / sphereArea (m + 1) *
      Gt⁻¹ 0 0 ^ (((m : ℝ) + 1) / 2) *
        (t * (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^ (-((m : ℝ) + 1) / 2)) := by
  rw [metricPoissonKernel, metricSq_cons_of_mixedRow_eq_zero hG hu, neg_div,
    rpow_inv_mul hG.inv.diag_pos (sq_add_inv_mul_metricSq_nonneg hG t y)]
  simp only [Fin.cons_zero]
  ring

/-- **`Q_g(x) = (2/a_{m+1})(g⁰⁰)^{(m+1)/2} x̲̄/|x⁰ + e⁰x̲|^{m+1}`** for `u = 0`
[BDKD07b, conference version, §3]. -/
theorem metricConjPoissonKernel_cons_of_mixedRow_eq_zero
    {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) (hu : mixedRow Gt = 0) (t : ℝ)
    (y : EuclideanPoint m) :
    metricConjPoissonKernel Gt (Fin.cons t y) = (2 / sphereArea (m + 1) *
      Gt⁻¹ 0 0 ^ (((m : ℝ) + 1) / 2) *
        (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^ (-((m : ℝ) + 1) / 2)) •
      cliffordConj (metricVector Gt (Fin.cons 0 y)) := by
  rw [metricConjPoissonKernel, metricSq_cons_of_mixedRow_eq_zero hG hu, neg_div,
    rpow_inv_mul hG.inv.diag_pos (sq_add_inv_mul_metricSq_nonneg hG t y), metricSpatialVector_cons,
    mul_assoc]

/-- **`C_g(x) = (g⁰⁰)^{(m+1)/2}(1/a_{m+1})(x⁰ + e⁰x̲)/|x⁰ + e⁰x̲|^{m+1}`** for `u = 0`
[BDKD07b, conference version, §2]: `x̄e⁰ = x⁰ + e⁰x̲` when `ē₀e⁰ = 1`. -/
theorem metricCauchyKernel_cons_of_mixedRow_eq_zero {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (hu : mixedRow Gt = 0) (t : ℝ) (y : EuclideanPoint m) :
    metricCauchyKernel Gt (Fin.cons t y) = ((sphereArea (m + 1))⁻¹ *
      Gt⁻¹ 0 0 ^ (((m : ℝ) + 1) / 2) *
        (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^ (-((m : ℝ) + 1) / 2)) •
      (algebraMap ℝ _ t + metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y)) := by
  have h1 := cliffordConj_metricBasis_mul_metricDualBasis_of_mixedRow_eq_zero hG hu
  have hanti := metricDualBasis_zero_mul_spatial_add hG (Fin.cons t y)
  rw [metricSpatialVector_cons] at hanti
  have hx : cliffordConj (metricVector Gt (Fin.cons t y)) * metricDualBasis Gt 0 =
      algebraMap ℝ _ t + metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y) := by
    rw [metricVector_eq_add_spatial, metricSpatialVector_cons, map_add, map_smul, add_mul,
      smul_mul_assoc, h1, Fin.cons_zero, cliffordConj_metricVector, neg_mul,
      eq_neg_of_add_eq_zero_right hanti, neg_neg, Algebra.algebraMap_eq_smul_one]
  rw [metricCauchyKernel, metricFundamentalSolution, smul_mul_assoc, smul_mul_assoc, hx,
    smul_smul, metricSq_cons_of_mixedRow_eq_zero hG hu, Nat.cast_add, Nat.cast_one, neg_div,
    rpow_inv_mul hG.inv.diag_pos (sq_add_inv_mul_metricSq_nonneg hG t y), mul_assoc]

/-! ## The witness metric -/

private theorem inv_zero_zero_witnessMetric : (witnessMetric m)⁻¹ 0 0 = 1 := by
  have h := det_eq_det_mul_schurComplement (posDef_witnessMetric (m := m))
  rw [inv_zero_zero_eq, h]
  simp [witnessMetric, mulVec, dotProduct, Pi.single_apply]
  norm_num

private theorem metricSq_witnessMetric_cons_one_zero :
    metricSq (witnessMetric m) (Fin.cons 1 0) = 2 := by
  rw [metricSq_cons (posDef_witnessMetric (m := m)).isHermitian
    (posDef_spatialBlock posDef_witnessMetric), metricShift_witnessMetric]
  simp [witnessMetric, metricSq, mulVec, dotProduct, Pi.single_apply]

private theorem metricSq_witnessMetric_cons_one_neg :
    metricSq (witnessMetric m) (Fin.cons 1 (-Pi.single 0 1)) = 1 := by
  rw [metricSq_cons (posDef_witnessMetric (m := m)).isHermitian
    (posDef_spatialBlock posDef_witnessMetric), metricShift_witnessMetric]
  simp [witnessMetric, metricSq, mulVec, dotProduct, Pi.single_apply]
  norm_num

private theorem cliffordConj_metricBasis_mul_metricDualBasis_witnessMetric_ne_one :
    cliffordConj (metricBasis (witnessMetric m) 0) * metricDualBasis (witnessMetric m) 0 ≠ 1 := by
  intro h
  have hid := metricCauchyRiemann_identity (posDef_witnessMetric (m := m))
  rw [h, add_eq_left] at hid
  exact cliffordConj_metricDualBasis_mul_metricShiftVector_ne_zero hid

private theorem two_rpow_neg_lt_one : (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    push_cast
    have h : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)

private theorem metricPoissonKernel_witnessMetric_cons_one_zero :
    metricPoissonKernel (witnessMetric m) (Fin.cons 1 0) =
      2 / sphereArea (m + 1 + 1) * (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) := by
  rw [metricPoissonKernel, metricSq_witnessMetric_cons_one_zero]
  simp

private theorem metricPoissonKernel_witnessMetric_cons_one_zero_ne :
    metricPoissonKernel (witnessMetric m) (Fin.cons 1 0) ≠ 2 / sphereArea (m + 1 + 1) := by
  rw [metricPoissonKernel_witnessMetric_cons_one_zero]
  have ha : 0 < 2 / sphereArea (m + 1 + 1) := div_pos two_pos (sphereArea_pos (by omega))
  intro h
  have := two_rpow_neg_lt_one (m := m)
  nlinarith

/-! ## The printed forms fail -/

/-- **The printed `P_g(x) = (2/a_{m+1})(g⁰⁰)^{(m+1)/2} x⁰/|x⁰ + e⁰x̲|^{m+1}` fails**
[BDKD07b, conference version, §3]: at `x = (1, 0)` for the witness metric, `g⁰⁰ = 1` and
`|x|²_g = 2`. -/
theorem not_forall_metricPoissonKernel_cons_eq_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ (t : ℝ) (y : EuclideanPoint (m + 1)), t ≠ 0 →
        metricPoissonKernel Gt (Fin.cons t y) = 2 / sphereArea (m + 1 + 1) *
          Gt⁻¹ 0 0 ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) *
            (t * (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^
              (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) := by
  intro h
  have h1 := h _ posDef_witnessMetric 1 0 one_ne_zero
  rw [inv_zero_zero_witnessMetric] at h1
  simp only [Real.one_rpow, mul_one, one_pow, one_mul] at h1
  have h0 : metricSq (spatialBlock (witnessMetric m)) 0 = 0 := by simp [metricSq]
  rw [h0, add_zero, Real.one_rpow, mul_one] at h1
  exact metricPoissonKernel_witnessMetric_cons_one_zero_ne h1

/-- **The printed `Q_g(x) = (2/a_{m+1})(g⁰⁰)^{(m+1)/2} x̲̄/|x⁰ + e⁰x̲|^{m+1}` fails**
[BDKD07b, conference version, §3]: at `x = (1, −e₁)` for the witness metric, `|x|²_g = 1` and
`|x⁰ + e⁰x̲|² = 2`. -/
theorem not_forall_metricConjPoissonKernel_cons_eq_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ (t : ℝ) (y : EuclideanPoint (m + 1)), t ≠ 0 →
        metricConjPoissonKernel Gt (Fin.cons t y) = (2 / sphereArea (m + 1 + 1) *
          Gt⁻¹ 0 0 ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) *
            (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^
              (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) •
          cliffordConj (metricVector Gt (Fin.cons 0 y)) := by
  intro h
  have h1 := h _ posDef_witnessMetric 1 (-Pi.single 0 1) one_ne_zero
  have hy : metricSq (spatialBlock (witnessMetric m)) (-Pi.single 0 1) = 1 := by
    simp [witnessMetric, metricSq, mulVec, dotProduct, Pi.single_apply]
  rw [inv_zero_zero_witnessMetric, hy, metricConjPoissonKernel, metricSpatialVector_cons,
    metricSq_witnessMetric_cons_one_neg] at h1
  simp only [Real.one_rpow, mul_one, one_pow] at h1
  have hv : cliffordConj (metricVector (witnessMetric m) (Fin.cons 0 (-Pi.single 0 1))) ≠ 0 := by
    rw [cliffordConj_metricVector, neg_ne_zero]
    refine metricVector_ne_zero posDef_witnessMetric fun h0 => ?_
    have := congrFun h0 (Fin.succ 0)
    simp at this
  have ha : 0 < 2 / sphereArea (m + 1 + 1) := div_pos two_pos (sphereArea_pos (by omega))
  have h2 := sub_eq_zero.2 h1
  rw [← sub_smul, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11] at h2
    have := two_rpow_neg_lt_one (m := m)
    nlinarith
  · exact hv h2

/-- **The printed `C_g(x) = (g⁰⁰)^{(m+1)/2}(1/a_{m+1})(x⁰ + e⁰x̲)/|x⁰ + e⁰x̲|^{m+1}` fails**
[BDKD07b, conference version, §2]: at `x = (1, 0)` for the witness metric it would give
`P_g = C_g + C̄_g = 2/a_{m+1}`. -/
theorem not_forall_metricCauchyKernel_cons_eq_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ (t : ℝ) (y : EuclideanPoint (m + 1)), t ≠ 0 →
        metricCauchyKernel Gt (Fin.cons t y) = ((sphereArea (m + 1 + 1))⁻¹ *
          Gt⁻¹ 0 0 ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) *
            (t ^ 2 + Gt⁻¹ 0 0 * metricSq (spatialBlock Gt) y) ^
              (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) •
          (algebraMap ℝ _ t + metricDualBasis Gt 0 * metricVector Gt (Fin.cons 0 y)) := by
  intro h
  have h1 := h _ posDef_witnessMetric 1 0 one_ne_zero
  have h0 : metricSq (spatialBlock (witnessMetric m)) 0 = 0 := by simp [metricSq]
  have hv0 : metricVector (witnessMetric m) (Fin.cons 0 (0 : EuclideanPoint (m + 1))) = 0 := by
    rw [show (Fin.cons 0 (0 : EuclideanPoint (m + 1)) : Fin (m + 1 + 1) → ℝ) = 0 by
      ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp, metricVector_zero]
  rw [inv_zero_zero_witnessMetric, h0, hv0] at h1
  simp only [Real.one_rpow, mul_one, one_pow, mul_zero, add_zero, map_one] at h1
  have hP := algebraMap_metricPoissonKernel (posDef_witnessMetric (m := m)) (Fin.cons 1 0)
  rw [h1, map_smul, cliffordConj_one, ← two_smul ℝ, smul_smul, Algebra.algebraMap_eq_smul_one]
    at hP
  have hP' := smul_left_injective ℝ euclideanClifford_one_ne_zero hP
  apply metricPoissonKernel_witnessMetric_cons_one_zero_ne
  rw [hP']
  ring

/-- **The printed split `C_g = ½(P_g + ē⁰Q_g)` fails** [BDKD07b, conference version, §3]: it is
`½(ē₀e⁰P_g + ē⁰Q_g)` (`metricCauchyKernel_eq_split`), and `ē₀e⁰ ≠ 1` for the witness metric. -/
theorem not_forall_metricCauchyKernel_eq_split_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ x : EuclideanPoint (m + 1 + 1), x 0 ≠ 0 →
        metricCauchyKernel Gt x = (1 / 2 : ℝ) • (algebraMap ℝ _ (metricPoissonKernel Gt x) +
          cliffordConj (metricDualBasis Gt 0) * metricConjPoissonKernel Gt x) := by
  intro h
  have hG := posDef_witnessMetric (m := m)
  have h1 := h _ hG (Fin.cons 1 0) (by simp)
  rw [metricCauchyKernel_eq_split hG] at h1
  have h2 := smul_right_injective (EuclideanCliffordAlgebra (m + 1 + 1))
    (by norm_num : (1 / 2 : ℝ) ≠ 0) h1
  have h3 := add_right_cancel h2
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at h3
  have hP : metricPoissonKernel (witnessMetric m) (Fin.cons 1 0) ≠ 0 := by
    rw [metricPoissonKernel_witnessMetric_cons_one_zero]
    exact mul_ne_zero (div_ne_zero two_ne_zero (sphereArea_pos (by omega)).ne')
      (Real.rpow_pos_of_pos two_pos _).ne'
  exact cliffordConj_metricBasis_mul_metricDualBasis_witnessMetric_ne_one
    (smul_right_injective _ hP h3)

/-- `𝒫_g[φ·1] = (∫ P_g(x − (0, y)) φ(y) dy)·1`. -/
private theorem metricPoissonTransform_smul_one (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint (m + 1)) :
    metricPoissonTransform Gt (fun y => φ y • 1) x =
      (∫ y, metricPoissonKernel Gt (x - Fin.cons 0 y) * φ y) • 1 := by
  rw [metricPoissonTransform, metricConv]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_smul, mul_one, map_smul]
  rw [integral_smul_const, map_smul, LinearEquiv.symm_apply_apply]

/-- **The printed split `𝒞_g[f] = ½𝒫_g[f] + ½ē⁰𝒬_g[f]` fails** [BDKD07b, conference version,
§3]: it is `½ē₀e⁰𝒫_g[f] + ½ē⁰𝒬_g[f]` (`metricCauchyIntegral_eq_split`); for the witness metric
and `f = φ·1`, `φ` a bump, `𝒫_g[f] ≠ 0` near `x⁰ = 0`. -/
theorem not_forall_metricCauchyIntegral_eq_split_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
        Continuous (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
        HasCompactSupport (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
        ∀ x ∈ offHyperplane (m + 1), metricCauchyIntegral Gt f x =
          (1 / 2 : ℝ) • (metricPoissonTransform Gt f x +
            cliffordConj (metricDualBasis Gt 0) * metricConjPoissonTransform Gt f x) := by
  intro h
  have hG := posDef_witnessMetric (m := m)
  set φ := spatialBump m
  set f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1 + 1) := fun y => φ y • 1
  have hf1 : ContDiff ℝ 1 fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y) := by
    simp only [f, map_smul]
    exact φ.contDiff.smul contDiff_const
  have hfc : HasCompactSupport fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y) := by
    simp only [f, map_smul]
    exact φ.hasCompactSupport.smul_right
  have hlim := tendsto_metricPoissonTransform hG hf1 hfc 0
  have hne : euclideanCliffordCoordinateEquiv (m + 1 + 1) ((√(witnessMetric m).det)⁻¹ • f 0) ≠ 0 := by
    simp only [f, map_smul]
    rw [show φ 0 = 1 from spatialBump_zero, one_smul]
    exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 hG.det_pos).ne')
      euclideanCliffordCoordinateEquiv_one_ne_zero
  obtain ⟨t, ht0, ht⟩ := ((hlim.eventually (isOpen_ne.mem_nhds hne)).and
    self_mem_nhdsWithin).exists
  have hx : (Fin.cons t 0 : EuclideanPoint (m + 1 + 1)) ∈ offHyperplane (m + 1) := by
    change (Fin.cons t 0 : EuclideanPoint (m + 1 + 1)) 0 ≠ 0
    simpa using (mem_Ioi.1 ht).ne'
  have h1 := h _ hG f hf1.continuous hfc _ hx
  rw [metricCauchyIntegral_eq_split hG hf1.continuous hfc hx] at h1
  have h2 := smul_right_injective (EuclideanCliffordAlgebra (m + 1 + 1))
    (by norm_num : (1 / 2 : ℝ) ≠ 0) h1
  have h3 := add_right_cancel h2
  rw [metricPoissonTransform_smul_one, mul_smul_comm, mul_one] at h3
  have hs : (∫ y, metricPoissonKernel (witnessMetric m) (Fin.cons t 0 - Fin.cons 0 y) * φ y) ≠
      0 := by
    intro hs
    apply ht0
    rw [metricPoissonTransform_smul_one, hs, zero_smul, map_zero]
  exact cliffordConj_metricBasis_mul_metricDualBasis_witnessMetric_ne_one
    (smul_right_injective _ hs h3)

/-! ## The printed Cauchy–Riemann operator -/

/-- `∂ₖ x⁰ = δₖ₀`. -/
private theorem smoothPartial_algebraMap_apply_zero (k : Fin (m + 1)) (x : EuclideanPoint (m + 1)) :
    smoothPartial k (fun y => algebraMap ℝ (EuclideanCliffordAlgebra (m + 1)) (y 0)) x =
      algebraMap ℝ _ (if k = 0 then 1 else 0) := by
  apply (𝔈).injective
  funext s
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = 0
  · subst hk
    simp only [Function.update_self, ↓reduceIte, one_mul]
    rw [deriv_mul_const_field']
    simp
  · have h : ∀ t, Function.update x k t 0 = x 0 := fun t =>
      Function.update_of_ne (Ne.symm hk) t x
    simp only [h, hk, ↓reduceIte, zero_mul, deriv_const']

private theorem contDiff_algebraMap_apply_zero :
    ContDiff ℝ ∞ fun y : EuclideanPoint (m + 1) =>
      𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra (m + 1)) (y 0)) := by
  simp only [Algebra.algebraMap_eq_smul_one, map_smul]
  fun_prop

/-- `∂_g x⁰ = e⁰`. -/
private theorem metricDirac_algebraMap_apply_zero (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : EuclideanPoint (m + 1)) :
    metricDirac Gt (fun y => algebraMap ℝ _ (y 0)) x = metricDualBasis Gt 0 := by
  simp [metricDirac, smoothPartial_algebraMap_apply_zero]

/-- `∂̲_g x⁰ = 0`. -/
private theorem metricSpatialDirac_algebraMap_apply_zero (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : EuclideanPoint (m + 1)) :
    metricSpatialDirac Gt (fun y => algebraMap ℝ _ (y 0)) x = 0 := by
  simp [metricSpatialDirac, smoothPartial_algebraMap_apply_zero, Fin.succ_ne_zero]

/-- **The printed `D_g = ∂ₓ₀ + ē₀∂̲_g` fails** [BDKD07b, conference version, §2]: it is
`ē₀e⁰∂ₓ₀ + ē₀∂̲_g` (`metricCauchyRiemann_eq`); for the witness metric and `f = x⁰` the two sides
are `ē₀e⁰ ≠ 1`. -/
theorem not_forall_metricCauchyRiemann_eq_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1 + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
        ContDiff ℝ ∞ (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
        ∀ x, metricCauchyRiemann Gt f x =
          smoothPartial 0 f x + cliffordConj (metricBasis Gt 0) * metricSpatialDirac Gt f x := by
  intro h
  have h1 := h _ posDef_witnessMetric _ contDiff_algebraMap_apply_zero 0
  rw [metricCauchyRiemann_eq, metricSpatialDirac_algebraMap_apply_zero,
    smoothPartial_algebraMap_apply_zero] at h1
  simp only [↓reduceIte, map_one, mul_one, mul_zero, add_zero] at h1
  exact cliffordConj_metricBasis_mul_metricDualBasis_witnessMetric_ne_one h1

/-- **The printed `∂_g = e⁰D_g` fails** [BDKD07b, conference version, §2]: for the witness metric
and `f = x⁰`, `∂_g f = e⁰` and `e⁰D_g f = e⁰ē₀e⁰ = e⁰ − g⁰⁰w`, `w ≠ 0`. -/
theorem not_forall_metricDirac_eq_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1 + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
        ContDiff ℝ ∞ (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
        ∀ x, metricDirac Gt f x = metricDualBasis Gt 0 * metricCauchyRiemann Gt f x := by
  intro h
  have hG := posDef_witnessMetric (m := m)
  have h1 := h _ hG _ contDiff_algebraMap_apply_zero 0
  rw [metricCauchyRiemann, metricDirac_algebraMap_apply_zero] at h1
  have hid := metricCauchyRiemann_identity hG
  rw [← eq_sub_iff_add_eq] at hid
  rw [hid, mul_sub, mul_one] at h1
  have h2 : metricDualBasis (witnessMetric m) 0 * (cliffordConj (metricDualBasis (witnessMetric m) 0) *
      metricShiftVector (witnessMetric m)) = 0 := sub_eq_self.1 h1.symm
  rw [← mul_assoc, metricDualBasis_mul_cliffordConj hG, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, inv_zero_zero_witnessMetric, one_smul] at h2
  exact metricShiftVector_witnessMetric_ne_zero h2

end CliffordAnalysis

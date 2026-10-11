/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.CliffordFourierSchwartzContinuity

/-!
# The one-variable transforms `Fⱼ` on the rapidly decreasing functions

[BDS82, 5.1–5.2, p. 32; 30.2–30.3, p. 246]. Theorem 30.3 for the one-variable transforms
`Fⱼ w(x) = ∫ exp(r xⱼ eⱼ) w(x₁, …, r, …, xₙ) dr` (`slotFourier`) and
`Fⱼ⁻¹ w(t) = (2π)⁻¹ ∫ exp(−tⱼ y eⱼ) w(t₁, …, y, …, tₙ) dy` (`slotInverse`) of
`Hardy/CliffordFourierIterated.lean`: `Fⱼ` is a topological automorphism of `S_(r)(ℝⁿ; A)`
(`IsRapidlyDecreasing`) with inverse `Fⱼ⁻¹`. Precisely:

* `Fⱼ` and `Fⱼ⁻¹` map the class into itself (`IsRapidlyDecreasing.slotFourier`,
  `IsRapidlyDecreasing.slotInverse`);
* `Fⱼ⁻¹ Fⱼ w = w` and `Fⱼ Fⱼ⁻¹ w = w` there (`IsRapidlyDecreasing.slotInverse_slotFourier`,
  `IsRapidlyDecreasing.slotFourier_slotInverse`), so `Fⱼ` is a bijection of the class
  (`bijOn_slotFourier_isRapidlyDecreasing`, `rapidlyDecreasingSlotFourierEquiv`);
* for every seminorm `p_k` of 5.2 there are `k'` and `C` with `p_k(Fⱼ w) ≤ C p_{k'}(w)` and
  `p_k(Fⱼ⁻¹ w) ≤ C p_{k'}(w)` (`exists_rapidlyDecreasingSeminorm_slotFourier_le`,
  `exists_rapidlyDecreasingSeminorm_slotInverse_le`), and, `Fⱼ` and `Fⱼ⁻¹` being linear,
  `p_k(w_m − w) → 0` for all `k` gives `p_k(Fⱼ w_m − Fⱼ w) → 0` and
  `p_k(Fⱼ⁻¹ w_m − Fⱼ⁻¹ w) → 0` for all `k`
  (`tendsto_rapidlyDecreasingSeminorm_slotFourier_sub`,
  `tendsto_rapidlyDecreasingSeminorm_slotInverse_sub`).

Conventions are those of `Hardy/CliffordFourierSchwartzContinuity.lean`: the class and the
seminorms in coordinates, multi-indices as lists, continuity stated through the seminorms without
a topological vector space structure.

## The argument

The source's proof applies the classical inversion componentwise and states the continuity
without argument. Here the inversion `Fⱼ⁻¹ Fⱼ w = w` is the one-variable inversion
`slotInverse_slotFourier` along each line, whose cosine and sine transforms are integrable as
half-sums of the transform of the line and its reflection
(`integrable_cos_sin_of_integrable_lineFourier`). The other order is not proved separately:
`Fⱼ⁻¹ w = (2π)⁻¹ (Fⱼ w) ∘ Sⱼ`, `Sⱼ` the reflection in `xⱼ` (`slotInverse_eq`), and `Fⱼ` commutes
with `Sⱼ` (`slotFourier_comp_coordReflect`), so `Fⱼ Fⱼ⁻¹ w = Fⱼ⁻¹ Fⱼ w` for every `w`
(`slotFourier_slotInverse_eq`). The class and the seminorm bounds come from the one-variable
analogues of the calculation rules 30.7 (i), (iv), pp. 247–248:
`∂ⱼ Fⱼ w = eⱼ Fⱼ(tⱼ w)`, `∂ᵢ Fⱼ w = Fⱼ(∂ᵢ w)` for `i ≠ j` (`hasFDerivAt_slotFourier`,
`hasLineDerivAt_slotFourier`), `xⱼ Fⱼ w = eⱼ Fⱼ(∂ⱼ w)` by parts
(`coord_smul_slotFourier_self`) and `xᵢ Fⱼ w = Fⱼ(tᵢ w)` for `i ≠ j`
(`coord_smul_slotFourier`). Hence `x^β ∂^α Fⱼ w = c Fⱼ(T w)` with `T` a composite of
multiplications by coordinates and derivatives (`exists_bound_slotFourier`), and
`‖Fⱼ v(x)‖ ≤ C π sup_t (1 + tⱼ²) ‖v(t)‖` (`norm_slotFourier_le`), which is bounded by two
seminorms of `v`. Smoothness of `Fⱼ w` is differentiation under the integral sign, the
Fréchet derivative written through the partial ones.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordCoordMulCLM n
local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)
local notation "𝔽" => EuclideanPoint n → EuclideanCliffordCoordinates n

/-! ## The kernel `exp(a eⱼ)` -/

/-- `d/da exp(a eⱼ) = eⱼ exp(a eⱼ)`. -/
theorem hasDerivAt_expFactor_self (j : Fin n) (a : ℝ) :
    HasDerivAt (fun a : ℝ => 𝔈 (expFactor a j)) (𝕄 (𝔈 (𝔢 j)) (𝔈 (expFactor a j))) a := by
  have h : (fun a : ℝ => 𝔈 (expFactor a j)) =
      fun a => Real.cos a • 𝔈 1 + Real.sin a • 𝔈 (𝔢 j) := by
    funext a; simp [expFactor, map_add, map_smul]
  have he : 𝕄 (𝔈 (𝔢 j)) (𝔈 (expFactor a j)) =
      -Real.sin a • 𝔈 1 + Real.cos a • 𝔈 (𝔢 j) := by
    rw [← euclideanCliffordCoordinateEquiv_mul, expFactor, mul_add, mul_smul_comm, mul_smul_comm,
      mul_one, gen_mul_gen_self, map_add, map_smul, map_smul, map_neg]
    module
  rw [h, he]
  exact ((Real.hasDerivAt_cos a).smul_const (𝔈 1)).add ((Real.hasDerivAt_sin a).smul_const _)

/-- A bounded continuous kernel times an integrable function is integrable. -/
theorem integrable_cliffordCoordMul_of_norm_le {f g : ℝ → EuclideanCliffordCoordinates n}
    {C : ℝ} (hf : Continuous f) (hC : ∀ r, ‖f r‖ ≤ C) (hg : Integrable g) :
    Integrable fun r => 𝕄 (f r) (g r) := by
  refine (hg.norm.const_mul (‖𝕄‖ * C)).mono'
    ((𝕄).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hg.1)
    (Eventually.of_forall fun r => ?_)
  exact ((𝕄).le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hC r) (𝕄).opNorm_nonneg) (norm_nonneg _))

theorem continuous_expFactor_mul (j : Fin n) (a : ℝ) :
    Continuous fun r : ℝ => 𝔈 (expFactor (r * a) j) :=
  (continuous_expFactor j).comp (continuous_id.mul continuous_const)

/-! ## The lines through a point in the slot `j` -/

/-- The pairs `(∅, ∅)` and `(∅, (j, j))`, whose seminorms bound `(1 + tⱼ²) ‖w(t)‖`. -/
def slotWeightPairs (j : Fin n) : List (List (Fin n) × List (Fin n)) :=
  [([], []), ([], [j, j])]

/-- `(1 + tⱼ²) ‖w(t)‖ ≤ sup ‖w‖ + sup tⱼ² ‖w‖`. -/
theorem IsRapidlyDecreasing.one_add_sq_mul_norm_le {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (j : Fin n) (t : EuclideanPoint n) :
    (1 + t j ^ 2) * ‖w t‖ ≤ monomialSeminormSum (slotWeightPairs j) w := by
  have h1 := hw.le_monomialSeminorm [] [] t
  have h2 := hw.le_monomialSeminorm [] [j, j] t
  have h0 : CliffordAnalysis.iterLineDeriv [] w = w := rfl
  rw [h0] at h1 h2
  simp only [List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons,
    mul_one] at h1 h2
  simp only [monomialSeminormSum, slotWeightPairs, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have hsq : t j ^ 2 = |t j| * |t j| := by rw [← sq, sq_abs]
  rw [hsq]
  linarith

theorem continuous_update_line {v : 𝔽} (hv : Continuous v) (j : Fin n) (x : EuclideanPoint n) :
    Continuous fun r : ℝ => v (Function.update x j r) :=
  hv.comp (continuous_const.update j continuous_id)

theorem integrable_update_of_le {v : 𝔽} (hv : Continuous v) {j : Fin n} {B : ℝ}
    (hB : ∀ t, (1 + t j ^ 2) * ‖v t‖ ≤ B) (x : EuclideanPoint n) :
    Integrable fun r : ℝ => v (Function.update x j r) := by
  refine (integrable_inv_one_add_sq.const_mul B).mono'
    (continuous_update_line hv j x).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  have h := hB (Function.update x j r)
  rw [Function.update_self] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem integral_norm_update_le {v : 𝔽} (hv : Continuous v) {j : Fin n} {B : ℝ}
    (hB : ∀ t, (1 + t j ^ 2) * ‖v t‖ ≤ B) (x : EuclideanPoint n) :
    ∫ r, ‖v (Function.update x j r)‖ ≤ Real.pi * B := by
  rw [← integral_univ_inv_one_add_sq, ← integral_mul_const]
  refine integral_mono (integrable_update_of_le hv hB x).norm
    (integrable_inv_one_add_sq.mul_const B) fun r => ?_
  have h := hB (Function.update x j r)
  rw [Function.update_self] at h
  simp only
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem integrable_slotFourier_integrand {v : 𝔽} (hv : Continuous v) {j : Fin n} {B : ℝ}
    (hB : ∀ t, (1 + t j ^ 2) * ‖v t‖ ≤ B) (x : EuclideanPoint n) (a : ℝ) :
    Integrable fun r : ℝ => 𝕄 (𝔈 (expFactor (r * a) j)) (v (Function.update x j r)) :=
  integrable_cliffordCoordMul_of_norm_le (continuous_expFactor_mul j a)
    (fun _ => norm_expFactor_le _ j) (integrable_update_of_le hv hB x)

/-- **`‖Fⱼ v(x)‖ ≤ C π B`** when `(1 + tⱼ²) ‖v(t)‖ ≤ B`. -/
theorem norm_slotFourier_le {v : 𝔽} (hv : Continuous v) {j : Fin n} {B : ℝ}
    (hB : ∀ t, (1 + t j ^ 2) * ‖v t‖ ≤ B) (x : EuclideanPoint n) :
    ‖slotFourier j v x‖ ≤ ‖𝕄‖ * cliffordExpFactorBound n * (Real.pi * B) := by
  unfold slotFourier
  refine (norm_integral_le_of_norm_le ((integrable_update_of_le hv hB x).norm.const_mul
    (‖𝕄‖ * cliffordExpFactorBound n)) (Eventually.of_forall fun r =>
      norm_slotFourier_integrand_le j v x r)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_update_le hv hB x)
    (mul_nonneg (𝕄).opNorm_nonneg cliffordExpFactorBound_nonneg)

/-- `r ↦ v(x₁, …, r, …, xₙ)` has the derivative `∂ⱼ v`. -/
theorem hasDerivAt_update_line {v : 𝔽} (hv : ContDiff ℝ ∞ v) (j : Fin n) (x : EuclideanPoint n)
    (r : ℝ) : HasDerivAt (fun r => v (Function.update x j r))
      (iterLineDeriv [j] v (Function.update x j r)) r := by
  have hd := (hv.differentiable (by simp)) (Function.update x j r)
  have h := hd.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_update x j r)
  have he : iterLineDeriv [j] v (Function.update x j r) =
      fderiv ℝ v (Function.update x j r) (Pi.single j 1) := by
    rw [iterLineDeriv_cons]
    exact hd.lineDeriv_eq_fderiv
  rw [he]
  exact h

/-! ## Multiplication by the coordinates -/

/-- **`xᵢ Fⱼ v = Fⱼ(tᵢ v)`** for `i ≠ j`. -/
theorem coord_smul_slotFourier {i j : Fin n} (hij : i ≠ j) (v : 𝔽) (x : EuclideanPoint n) :
    x i • slotFourier j v x = slotFourier j (fun t => t i • v t) x := by
  simp only [slotFourier, Function.update_of_ne hij, map_smul, integral_smul]

/-- **`Fⱼ(∂ⱼ v) = −xⱼ eⱼ Fⱼ v`** [BDS82, 30.7 (i), p. 247, in one variable], by parts. -/
theorem slotFourier_iterLineDeriv_self (j : Fin n) {v : 𝔽} (hv : IsRapidlyDecreasing v)
    (x : EuclideanPoint n) :
    slotFourier j (iterLineDeriv [j] v) x = -(x j • 𝕄 (𝔈 (𝔢 j)) (slotFourier j v x)) := by
  set a := x j
  have hv' := hv.iterLineDeriv [j]
  have hB := hv.one_add_sq_mul_norm_le j
  have hB' := hv'.one_add_sq_mul_norm_le j
  have hu : ∀ r : ℝ, HasDerivAt (fun r : ℝ => 𝔈 (expFactor (r * a) j))
      (a • 𝕄 (𝔈 (𝔢 j)) (𝔈 (expFactor (r * a) j))) r := fun r => by
    have h := hasDerivAt_expFactor a j r
    rwa [euclideanCliffordCoordinateEquiv_mul] at h
  have hbd : ∀ r : ℝ, ‖a • 𝕄 (𝔈 (𝔢 j)) (𝔈 (expFactor (r * a) j))‖ ≤
      |a| * (‖𝕄 (𝔈 (𝔢 j))‖ * cliffordExpFactorBound n) := fun r => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (((𝕄 (𝔈 (𝔢 j))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_expFactor_le _ j) (norm_nonneg _))) (abs_nonneg _)
  have h := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable (L := 𝕄)
    (fun r _ => hu r) (fun r _ => hasDerivAt_update_line hv.1 j x r)
    (integrable_slotFourier_integrand hv'.1.continuous hB' x a)
    (integrable_cliffordCoordMul_of_norm_le
      (((𝕄 (𝔈 (𝔢 j))).continuous.comp (continuous_expFactor_mul j a)).const_smul a)
      hbd (integrable_update_of_le hv.1.continuous hB x))
    (integrable_slotFourier_integrand hv.1.continuous hB x a)
  have h2 : ∀ r : ℝ, 𝕄 (a • 𝕄 (𝔈 (𝔢 j)) (𝔈 (expFactor (r * a) j))) (v (Function.update x j r))
      = a • 𝕄 (𝔈 (𝔢 j)) (𝕄 (𝔈 (expFactor (r * a) j)) (v (Function.update x j r))) := fun r => by
    rw [map_smul, smul_apply, cliffordCoordMulCLM_assoc]
  simp only [h2] at h
  rw [integral_smul, (𝕄 (𝔈 (𝔢 j))).integral_comp_comm
    (integrable_slotFourier_integrand hv.1.continuous hB x a)] at h
  unfold slotFourier
  rw [h]

/-- **`xⱼ Fⱼ v = eⱼ Fⱼ(∂ⱼ v)`**. -/
theorem coord_smul_slotFourier_self (j : Fin n) {v : 𝔽} (hv : IsRapidlyDecreasing v)
    (x : EuclideanPoint n) :
    x j • slotFourier j v x = 𝕄 (𝔈 (𝔢 j)) (slotFourier j (iterLineDeriv [j] v) x) := by
  rw [slotFourier_iterLineDeriv_self j hv x, map_neg, map_smul, cliffordCoordMul_ι_ι, smul_neg,
    neg_neg]

/-! ## The derivatives of `Fⱼ w` -/

/-- `Tᵢ w = tⱼ w` for `i = j` and `Tᵢ w = ∂ᵢ w` for `i ≠ j`, so that `∂ᵢ Fⱼ w = cᵢ Fⱼ(Tᵢ w)`. -/
def slotDerivOp (j i : Fin n) (w : 𝔽) : 𝔽 :=
  if i = j then fun t => t j • w t else iterLineDeriv [i] w

/-- `Mᵢ w = ∂ⱼ w` for `i = j` and `Mᵢ w = tᵢ w` for `i ≠ j`, so that `xᵢ Fⱼ w = cᵢ Fⱼ(Mᵢ w)`. -/
def slotMulOp (j i : Fin n) (w : 𝔽) : 𝔽 :=
  if i = j then iterLineDeriv [j] w else fun t => t i • w t

/-- `cᵢ = eⱼ` for `i = j` and `cᵢ = 1` for `i ≠ j`. -/
def slotCoeff (j i : Fin n) : EuclideanCliffordCoordinates n :=
  if i = j then 𝔈 (𝔢 j) else 𝔈 1

theorem isSeminormBounded_slotDerivOp (j i : Fin n) : IsSeminormBounded (slotDerivOp j i) := by
  by_cases h : i = j
  · rw [show slotDerivOp j i = fun (w : 𝔽) t => t j • w t from
      funext fun w => by simp [slotDerivOp, h]]
    exact isSeminormBounded_coord_smul j
  · rw [show slotDerivOp j i = iterLineDeriv [i] from
      funext fun w => by simp [slotDerivOp, h]]
    exact isSeminormBounded_iterLineDeriv [i]

theorem isSeminormBounded_slotMulOp (j i : Fin n) : IsSeminormBounded (slotMulOp j i) := by
  by_cases h : i = j
  · rw [show slotMulOp j i = iterLineDeriv [j] from
      funext fun w => by simp [slotMulOp, h]]
    exact isSeminormBounded_iterLineDeriv [j]
  · rw [show slotMulOp j i = fun (w : 𝔽) t => t i • w t from
      funext fun w => by simp [slotMulOp, h]]
    exact isSeminormBounded_coord_smul i

/-- **`xᵢ Fⱼ w = cᵢ Fⱼ(Mᵢ w)`**: `xⱼ Fⱼ w = eⱼ Fⱼ(∂ⱼ w)` and `xᵢ Fⱼ w = Fⱼ(tᵢ w)` for `i ≠ j`. -/
theorem coord_smul_slotFourier_eq (j i : Fin n) {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (x : EuclideanPoint n) :
    x i • slotFourier j w x = 𝕄 (slotCoeff j i) (slotFourier j (slotMulOp j i w) x) := by
  by_cases h : i = j
  · subst h
    simp only [slotCoeff, slotMulOp, ite_true]
    exact coord_smul_slotFourier_self i hw x
  · simp only [slotCoeff, slotMulOp, h, ite_false, cliffordCoordMul_one_left]
    exact coord_smul_slotFourier h w x

/-- The derivative of `y ↦ (y₁, …, r, …, yₙ)`, `r` in the slot `j`. -/
def slotUpdateCLM (j : Fin n) : EuclideanPoint n →L[ℝ] EuclideanPoint n :=
  ContinuousLinearMap.pi fun i => if i = j then 0 else ContinuousLinearMap.proj i

theorem hasFDerivAt_update_left (j : Fin n) (r : ℝ) (x : EuclideanPoint n) :
    HasFDerivAt (fun y : EuclideanPoint n => Function.update y j r) (slotUpdateCLM j) x := by
  refine hasFDerivAt_pi'.2 fun i => ?_
  rw [slotUpdateCLM, ContinuousLinearMap.proj_pi]
  by_cases h : i = j
  · subst h
    simp only [Function.update_self, ite_true]
    exact hasFDerivAt_const r x
  · simp only [Function.update_of_ne h, h, ite_false]
    exact hasFDerivAt_apply i x

theorem slotUpdateCLM_standardBasisVector (j i : Fin n) :
    slotUpdateCLM j (standardBasisVector i) = if i = j then 0 else standardBasisVector i := by
  funext k
  simp only [slotUpdateCLM, ContinuousLinearMap.pi_apply]
  by_cases hk : k = j
  · subst hk
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi, standardBasisVector, Ne.symm hi]
  · by_cases hi : i = j
    · subst hi; simp [hk, standardBasisVector]
    · simp [hk, hi]

theorem integrable_proj_smulRight_real (i : Fin n) {g : ℝ → EuclideanCliffordCoordinates n}
    (hg : Integrable g) : Integrable fun r =>
      (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight (g r) := by
  have h := (ContinuousLinearMap.smulRightL ℝ (EuclideanPoint n) (EuclideanCliffordCoordinates n)
    (ContinuousLinearMap.proj i)).integrable_comp hg
  simp only [smulRightL_proj_apply] at h
  exact h

theorem integral_proj_smulRight_real (i : Fin n) {g : ℝ → EuclideanCliffordCoordinates n}
    (hg : Integrable g) :
    ∫ r, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight (g r) =
      (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight (∫ r, g r) := by
  have h := (ContinuousLinearMap.smulRightL ℝ (EuclideanPoint n) (EuclideanCliffordCoordinates n)
    (ContinuousLinearMap.proj i)).integral_comp_comm hg
  simp only [smulRightL_proj_apply] at h
  exact h

/-- The derivative in `x` of the integrand `exp(r xⱼ eⱼ) w(x₁, …, r, …, xₙ)` of `Fⱼ w`. -/
def slotFourierDerivIntegrand (j : Fin n) (w : 𝔽) (x : EuclideanPoint n) (r : ℝ) :
    EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
  ∑ i, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
    (𝕄 (slotCoeff j i) (𝕄 (𝔈 (expFactor (r * x j) j))
      (slotDerivOp j i w (Function.update x j r))))

theorem hasFDerivAt_slotFourier_integrand (j : Fin n) {w : 𝔽} (hw : ContDiff ℝ ∞ w)
    (x : EuclideanPoint n) (r : ℝ) :
    HasFDerivAt (fun y : EuclideanPoint n =>
      𝕄 (𝔈 (expFactor (r * y j) j)) (w (Function.update y j r)))
      (slotFourierDerivIntegrand j w x r) x := by
  set z := Function.update x j r
  have hlin : HasFDerivAt (fun y : EuclideanPoint n => r * y j)
      (r • (ContinuousLinearMap.proj j : EuclideanPoint n →L[ℝ] ℝ)) x :=
    (hasFDerivAt_apply j x).const_mul r
  have hk := (hasDerivAt_expFactor_self j (r * x j)).hasFDerivAt.comp x hlin
  have hd := (hw.differentiable (by simp)) z
  have hv := hd.hasFDerivAt.comp x (hasFDerivAt_update_left j r x)
  refine ((𝕄).hasFDerivAt_of_bilinear hk hv).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h => ?_
  rw [eq_sum_smul_standardBasisVector h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]
  congr 1
  have hdi : fderiv ℝ w z (standardBasisVector i) = iterLineDeriv [i] w z := by
    rw [iterLineDeriv_cons]
    exact hd.lineDeriv_eq_fderiv.symm
  have hP := slotUpdateCLM_standardBasisVector j i
  by_cases hij : i = j
  · subst hij
    simp only [ite_true] at hP
    simp [slotFourierDerivIntegrand, slotCoeff, slotDerivOp, hP, z, map_smul,
      cliffordCoordMulCLM_assoc]
    simp [standardBasisVector, Pi.single_apply, map_smul]
  · simp only [hij, ite_false] at hP
    simp [slotFourierDerivIntegrand, slotCoeff, slotDerivOp, hP, hdi, z]
    simp [standardBasisVector, Pi.single_apply, hij, Ne.symm hij, cliffordCoordMul_one_left]

theorem norm_update_le_of {v : 𝔽} {j : Fin n} {B : ℝ} (hB : ∀ t, (1 + t j ^ 2) * ‖v t‖ ≤ B)
    (x : EuclideanPoint n) (r : ℝ) : ‖v (Function.update x j r)‖ ≤ B * (1 + r ^ 2)⁻¹ := by
  have h := hB (Function.update x j r)
  rw [Function.update_self] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem integral_slotFourierDerivIntegrand (j : Fin n) {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (x : EuclideanPoint n) :
    ∫ r, slotFourierDerivIntegrand j w x r =
      ∑ i, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
        (𝕄 (slotCoeff j i) (slotFourier j (slotDerivOp j i w) x)) := by
  have hint : ∀ i, Integrable fun r : ℝ => 𝕄 (slotCoeff j i) (𝕄 (𝔈 (expFactor (r * x j) j))
      (slotDerivOp j i w (Function.update x j r))) := fun i => by
    have hu := (isSeminormBounded_slotDerivOp j i).1 w hw
    exact (𝕄 (slotCoeff j i)).integrable_comp
      (integrable_slotFourier_integrand hu.1.continuous (hu.one_add_sq_mul_norm_le j) x (x j))
  unfold slotFourierDerivIntegrand
  rw [integral_finsetSum _ fun i _ => integrable_proj_smulRight_real i (hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := (isSeminormBounded_slotDerivOp j i).1 w hw
  rw [integral_proj_smulRight_real i (hint i), (𝕄 (slotCoeff j i)).integral_comp_comm
    (integrable_slotFourier_integrand hu.1.continuous (hu.one_add_sq_mul_norm_le j) x (x j)),
    slotFourier]

/-- **The derivative of `Fⱼ w`** [BDS82, 30.7 (iv), p. 248, in one variable]: for `w` rapidly
decreasing, `DFⱼw(x) h = hⱼ eⱼ Fⱼ(tⱼ w)(x) + ∑_{i ≠ j} hᵢ Fⱼ(∂ᵢ w)(x)`. -/
theorem hasFDerivAt_slotFourier (j : Fin n) {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (x : EuclideanPoint n) :
    HasFDerivAt (slotFourier j w)
      (∑ i, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
        (𝕄 (slotCoeff j i) (slotFourier j (slotDerivOp j i w) x))) x := by
  rw [← integral_slotFourierDerivIntegrand j hw x]
  have hu : ∀ i, IsRapidlyDecreasing (slotDerivOp j i w) := fun i =>
    (isSeminormBounded_slotDerivOp j i).1 w hw
  set K := ‖𝕄‖ * cliffordExpFactorBound n
  set B : Fin n → ℝ := fun i => monomialSeminormSum (slotWeightPairs j) (slotDerivOp j i w)
  set bd : ℝ → ℝ := fun r => ∑ i, ‖𝕄 (slotCoeff j i)‖ * K * (B i * (1 + r ^ 2)⁻¹)
  have hb : Integrable bd := integrable_finsetSum _ fun i _ =>
    (integrable_inv_one_add_sq.const_mul (B i)).const_mul _
  have hle : ∀ r y, ‖slotFourierDerivIntegrand j w y r‖ ≤ bd r := fun r y => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le_one i)).trans ?_
    refine ((𝕄 (slotCoeff j i)).le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_expFactor_le _ j) (𝕄).opNorm_nonneg)
      (norm_update_le_of ((hu i).one_add_sq_mul_norm_le j) y r) (norm_nonneg _)
      (mul_nonneg (𝕄).opNorm_nonneg cliffordExpFactorBound_nonneg)
  have hcont : Continuous (slotFourierDerivIntegrand j w x) := by
    unfold slotFourierDerivIntegrand
    refine continuous_finsetSum _ fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanPoint n) (EuclideanCliffordCoordinates n)
      (ContinuousLinearMap.proj i)).continuous.comp ((𝕄 (slotCoeff j i)).continuous.comp
        (((𝕄).continuous.comp (continuous_expFactor_mul j (x j))).clm_apply
          (continuous_update_line (hu i).1.continuous j x)))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (x₀ := x)
    (s := univ) (bound := bd) Filter.univ_mem
    (Eventually.of_forall fun y => (integrable_slotFourier_integrand hw.1.continuous
      (hw.one_add_sq_mul_norm_le j) y (y j)).1)
    (integrable_slotFourier_integrand hw.1.continuous (hw.one_add_sq_mul_norm_le j) x (x j))
    hcont.aestronglyMeasurable (Eventually.of_forall fun r y _ => hle r y) hb
    (Eventually.of_forall fun r y _ => hasFDerivAt_slotFourier_integrand j hw.1 y r)

/-- **`∂ᵢ Fⱼ w = cᵢ Fⱼ(Tᵢ w)`**: `∂ⱼ Fⱼ w = eⱼ Fⱼ(tⱼ w)` and `∂ᵢ Fⱼ w = Fⱼ(∂ᵢ w)` for `i ≠ j`
[BDS82, 30.7 (iv), p. 248, in one variable]. -/
theorem hasLineDerivAt_slotFourier (j i : Fin n) {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (x : EuclideanPoint n) :
    HasLineDerivAt ℝ (slotFourier j w)
      (𝕄 (slotCoeff j i) (slotFourier j (slotDerivOp j i w) x)) x (standardBasisVector i) := by
  have h := (hasFDerivAt_slotFourier j hw x).hasLineDerivAt (standardBasisVector i)
  convert h using 1
  simp [standardBasisVector, Pi.single_apply]

theorem contDiff_slotFourier (j : Fin n) :
    ∀ (m : ℕ) {w : 𝔽}, IsRapidlyDecreasing w → ContDiff ℝ m (slotFourier j w)
  | 0, w, hw => contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_slotFourier j hw x).continuousAt)
  | m + 1, w, hw => by
    have hfd : fderiv ℝ (slotFourier j w) = fun x =>
        ∑ i, (ContinuousLinearMap.proj i : EuclideanPoint n →L[ℝ] ℝ).smulRight
          (𝕄 (slotCoeff j i) (slotFourier j (slotDerivOp j i w) x)) :=
      funext fun x => (hasFDerivAt_slotFourier j hw x).fderiv
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast]
    refine contDiff_succ_iff_fderiv.2 ⟨fun x => (hasFDerivAt_slotFourier j hw x)
      |>.differentiableAt, fun h => by simp at h, ?_⟩
    rw [hfd]
    refine ContDiff.sum fun i _ => contDiff_const.smulRight ?_
    exact (𝕄 (slotCoeff j i)).contDiff.comp
      (contDiff_slotFourier j m ((isSeminormBounded_slotDerivOp j i).1 w hw))

theorem contDiff_slotFourier_infty (j : Fin n) {w : 𝔽} (hw : IsRapidlyDecreasing w) :
    ContDiff ℝ ∞ (slotFourier j w) :=
  contDiff_infty.2 fun m => contDiff_slotFourier j m hw

/-! ## `Fⱼ` keeps the class, with the seminorm bounds -/

/-- **The iterated derivatives of `Fⱼ w`**: `∂^α Fⱼ w = c Fⱼ(T w)` for a Clifford number `c` and
an operator `T` bounded for the seminorms, both depending only on `α`. -/
theorem exists_iterLineDeriv_slotFourier_eq (j : Fin n) : ∀ A : List (Fin n),
    ∃ (c : EuclideanCliffordCoordinates n) (T : 𝔽 → 𝔽), IsSeminormBounded T ∧
      ∀ w, IsRapidlyDecreasing w →
        iterLineDeriv A (slotFourier j w) = fun x => 𝕄 c (slotFourier j (T w) x)
  | [] => ⟨𝔈 1, fun w => w, isSeminormBounded_id, fun w _ => by
      funext x
      rw [cliffordCoordMul_one_left]
      rfl⟩
  | i :: A => by
    obtain ⟨c, T, hT, hA⟩ := exists_iterLineDeriv_slotFourier_eq j A
    refine ⟨𝕄 c (slotCoeff j i), fun w => slotDerivOp j i (T w),
      (isSeminormBounded_slotDerivOp j i).comp hT, fun w hw => funext fun x => ?_⟩
    have h := HasLineDerivAt.clm_apply_left (𝕄 c)
      (hasLineDerivAt_slotFourier j i (hT.1 w hw) x)
    show lineDeriv ℝ (iterLineDeriv A (slotFourier j w)) x (standardBasisVector i) = _
    rw [hA w hw, h.lineDeriv, cliffordCoordMulCLM_assoc]

/-- **The monomial multiples of `Fⱼ w`**: `x^β Fⱼ w = c Fⱼ(T w)` for a Clifford number `c` and an
operator `T` bounded for the seminorms, both depending only on `β`. -/
theorem exists_monomial_smul_slotFourier_eq (j : Fin n) : ∀ L : List (Fin n),
    ∃ (c : EuclideanCliffordCoordinates n) (T : 𝔽 → 𝔽), IsSeminormBounded T ∧
      ∀ w, IsRapidlyDecreasing w → ∀ x,
        (L.map fun i => x i).prod • slotFourier j w x = 𝕄 c (slotFourier j (T w) x)
  | [] => ⟨𝔈 1, fun w => w, isSeminormBounded_id, fun w _ x => by
      rw [cliffordCoordMul_one_left]; simp⟩
  | i :: L => by
    obtain ⟨c, T, hT, hL⟩ := exists_monomial_smul_slotFourier_eq j L
    refine ⟨𝕄 c (slotCoeff j i), fun w => slotMulOp j i (T w),
      (isSeminormBounded_slotMulOp j i).comp hT, fun w hw x => ?_⟩
    rw [List.map_cons, List.prod_cons, mul_smul, hL w hw x, ← map_smul,
      coord_smul_slotFourier_eq j i (hT.1 w hw) x, cliffordCoordMulCLM_assoc]

theorem exists_bound_slotFourier (j : Fin n) (A L : List (Fin n)) :
    ∃ (C : ℝ) (T : 𝔽 → 𝔽), 0 ≤ C ∧ IsSeminormBounded T ∧ ∀ w, IsRapidlyDecreasing w → ∀ x,
      (L.map fun i => |x i|).prod * ‖iterLineDeriv A (slotFourier j w) x‖ ≤
        C * monomialSeminormSum (slotWeightPairs j) (T w) := by
  obtain ⟨c, T, hT, hA⟩ := exists_iterLineDeriv_slotFourier_eq j A
  obtain ⟨c', T', hT', hL⟩ := exists_monomial_smul_slotFourier_eq j L
  refine ⟨‖𝕄 c‖ * ‖𝕄 c'‖ * (‖𝕄‖ * cliffordExpFactorBound n * Real.pi),
    fun w => T' (T w), ?_, hT'.comp hT, fun w hw x => ?_⟩
  · have := cliffordExpFactorBound_nonneg (n := n)
    have := Real.pi_pos
    positivity
  have hv := hT'.1 _ (hT.1 w hw)
  have hdec := norm_slotFourier_le hv.1.continuous (hv.one_add_sq_mul_norm_le j) x
  rw [hA w hw, ← list_prod_map_abs, ← Real.norm_eq_abs, ← norm_smul, ← map_smul,
    hL _ (hT.1 w hw)]
  calc ‖𝕄 c (𝕄 c' (slotFourier j (T' (T w)) x))‖
      ≤ ‖𝕄 c‖ * (‖𝕄 c'‖ * ‖slotFourier j (T' (T w)) x‖) :=
        ((𝕄 c).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((𝕄 c').le_opNorm _)
          (ContinuousLinearMap.opNorm_nonneg _))
    _ ≤ ‖𝕄 c‖ * (‖𝕄 c'‖ * (‖𝕄‖ * cliffordExpFactorBound n *
          (Real.pi * monomialSeminormSum (slotWeightPairs j) (T' (T w))))) := by
        gcongr
    _ = _ := by ring

/-- **`Fⱼ` maps `S_(r)(ℝⁿ; A)` into itself** [BDS82, 30.3, p. 246]. -/
theorem IsRapidlyDecreasing.slotFourier {w : 𝔽} (hw : IsRapidlyDecreasing w) (j : Fin n) :
    IsRapidlyDecreasing (CliffordAnalysis.slotFourier j w) :=
  ⟨contDiff_slotFourier_infty j hw, fun A L => by
    obtain ⟨C, T, -, -, h⟩ := exists_bound_slotFourier j A L
    exact ⟨_, h w hw⟩⟩

/-- **`Fⱼ` is continuous on `S_(r)(ℝⁿ; A)`** [BDS82, 30.3, p. 246], in the monomial form: every
`sup |x^β ∂^α Fⱼ w|` is bounded by finitely many `sup |x^{β'} ∂^{α'} w|`, uniformly in `w`. -/
theorem isSeminormBounded_slotFourier (j : Fin n) :
    IsSeminormBounded (slotFourier (n := n) j) := by
  refine ⟨fun w hw => hw.slotFourier j, fun A L => ?_⟩
  obtain ⟨C, T, hC, hT, h⟩ := exists_bound_slotFourier j A L
  exact hT.exists_le_of_le hC fun w hw =>
    monomialSeminorm_le (mul_nonneg hC (monomialSeminormSum_nonneg _ _)) (h w hw)

/-! ## The inverse transform `Fⱼ⁻¹` -/

theorem update_coordReflect_singleton (j : Fin n) (t : EuclideanPoint n) (y : ℝ) :
    Function.update (coordReflect {j} t) j y = Function.update t j y := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [coordReflect, h]

theorem coordReflect_singleton_update (j : Fin n) (t : EuclideanPoint n) (y : ℝ) :
    coordReflect {j} (Function.update t j y) = Function.update t j (-y) := by
  funext k
  by_cases h : k = j
  · subst h; simp [coordReflect]
  · simp [coordReflect, h]

/-- **`Fⱼ⁻¹ w = (2π)⁻¹ Sⱼ Fⱼ w`**: the inverse kernel `exp(−tⱼ y eⱼ)` is the kernel at `−tⱼ`. -/
theorem slotInverse_eq (j : Fin n) (w : 𝔽) (t : EuclideanPoint n) :
    slotInverse j w t = (2 * Real.pi)⁻¹ • slotFourier j w (coordReflect {j} t) := by
  unfold slotInverse slotFourier
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun y => ?_))
  beta_reduce
  rw [update_coordReflect_singleton]
  simp only [coordReflect, Finset.mem_singleton, ite_true, mul_neg]

/-- **`Fⱼ` commutes with the reflection `Sⱼ`**: `Fⱼ(w ∘ Sⱼ) = (Fⱼ w) ∘ Sⱼ`. -/
theorem slotFourier_comp_coordReflect (j : Fin n) (w : 𝔽) (x : EuclideanPoint n) :
    slotFourier j (fun t => w (coordReflect {j} t)) x = slotFourier j w (coordReflect {j} x) := by
  simp only [slotFourier, coordReflect_singleton_update, update_coordReflect_singleton]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp [coordReflect, neg_neg]

theorem slotFourier_smul (j : Fin n) (c : ℝ) (w : 𝔽) (x : EuclideanPoint n) :
    slotFourier j (fun t => c • w t) x = c • slotFourier j w x := by
  simp only [slotFourier, map_smul, integral_smul]

/-- **`Fⱼ⁻¹` maps `S_(r)(ℝⁿ; A)` into itself** [BDS82, 30.3, p. 246]. -/
theorem IsRapidlyDecreasing.slotInverse {w : 𝔽} (hw : IsRapidlyDecreasing w) (j : Fin n) :
    IsRapidlyDecreasing (CliffordAnalysis.slotInverse j w) := by
  have h := (hw.slotFourier j).clm_comp_coordReflect
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanCliffordCoordinates n)) {j}
  convert h using 1
  funext t
  rw [slotInverse_eq]
  rfl

/-- **`Fⱼ⁻¹` is continuous on `S_(r)(ℝⁿ; A)`** [BDS82, 30.3, p. 246], in the monomial form. -/
theorem isSeminormBounded_slotInverse (j : Fin n) :
    IsSeminormBounded (slotInverse (n := n) j) := by
  have h := (isSeminormBounded_clm_comp_coordReflect
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanCliffordCoordinates n)) {j}).comp
    (isSeminormBounded_slotFourier j)
  convert h using 1
  funext w t
  rw [slotInverse_eq]
  rfl

theorem cosTransform_neg {u : ℝ → EuclideanCliffordCoordinates n} (y : ℝ) :
    cosTransform u (-y) = cosTransform u y := by
  simp [cosTransform, mul_neg, Real.cos_neg]

theorem sinTransform_neg {u : ℝ → EuclideanCliffordCoordinates n} (y : ℝ) :
    sinTransform u (-y) = -sinTransform u y := by
  simp [sinTransform, mul_neg, Real.sin_neg, neg_smul, integral_neg]

/-- **`Fⱼ⁻¹ Fⱼ w = w` on `S_(r)(ℝⁿ; A)`** [BDS82, 30.3, p. 246]. -/
theorem IsRapidlyDecreasing.slotInverse_slotFourier {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (j : Fin n) : CliffordAnalysis.slotInverse j (CliffordAnalysis.slotFourier j w) = w := by
  funext t
  have hu := integrable_update_of_le hw.1.continuous (hw.one_add_sq_mul_norm_le j) t
  have hF := hw.slotFourier j
  have hf : Integrable (lineFourier (𝔢 j) fun r => w (Function.update t j r)) := by
    have h := integrable_update_of_le hF.1.continuous (hF.one_add_sq_mul_norm_le j) t
    refine h.congr (Eventually.of_forall fun y => ?_)
    exact slotFourier_update j w t y
  obtain ⟨hC, hS⟩ := integrable_cos_sin_of_integrable_lineFourier j hu hf
  exact CliffordAnalysis.slotInverse_slotFourier j (continuous_update_line hw.1.continuous j t)
    hu hC hS

/-- **`Fⱼ Fⱼ⁻¹ = Fⱼ⁻¹ Fⱼ`**, for every `w`: both are `(2π)⁻¹ Sⱼ Fⱼ Fⱼ w`. -/
theorem slotFourier_slotInverse_eq (j : Fin n) (w : 𝔽) :
    slotFourier j (slotInverse j w) = slotInverse j (slotFourier j w) := by
  funext x
  have h1 : slotInverse j w = fun t => (2 * Real.pi)⁻¹ • slotFourier j w (coordReflect {j} t) :=
    funext (slotInverse_eq j w)
  rw [h1, slotFourier_smul j _ (fun t => slotFourier j w (coordReflect {j} t)),
    slotFourier_comp_coordReflect, slotInverse_eq]

/-- **`Fⱼ Fⱼ⁻¹ w = w` on `S_(r)(ℝⁿ; A)`** [BDS82, 30.3, p. 246]. -/
theorem IsRapidlyDecreasing.slotFourier_slotInverse {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (j : Fin n) : CliffordAnalysis.slotFourier j (CliffordAnalysis.slotInverse j w) = w := by
  rw [slotFourier_slotInverse_eq]
  exact hw.slotInverse_slotFourier j

/-- **`Fⱼ` is a bijection of `S_(r)(ℝⁿ; A)` onto itself with inverse `Fⱼ⁻¹`** [BDS82, 30.3,
p. 246], the algebraic half of "`Fⱼ` is a topological automorphism of `S_(r)(ℝⁿ; A)`". -/
theorem bijOn_slotFourier_isRapidlyDecreasing (j : Fin n) :
    BijOn (slotFourier (n := n) j) {w | IsRapidlyDecreasing w} {w | IsRapidlyDecreasing w} :=
  InvOn.bijOn (f' := slotInverse j)
    ⟨fun _ hw => IsRapidlyDecreasing.slotInverse_slotFourier hw j,
      fun _ hw => IsRapidlyDecreasing.slotFourier_slotInverse hw j⟩
    (fun _ hw => IsRapidlyDecreasing.slotFourier hw j)
    (fun _ hw => IsRapidlyDecreasing.slotInverse hw j)

/-- **`Fⱼ` as a bijection of `S_(r)(ℝⁿ; A)`** [BDS82, 30.3, p. 246], `w ↦ Fⱼ w` with inverse
`w ↦ Fⱼ⁻¹ w`. -/
def rapidlyDecreasingSlotFourierEquiv (j : Fin n) :
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n // IsRapidlyDecreasing w} ≃
      {w : EuclideanPoint n → EuclideanCliffordCoordinates n // IsRapidlyDecreasing w} where
  toFun w := ⟨slotFourier j w.1, w.2.slotFourier j⟩
  invFun w := ⟨slotInverse j w.1, w.2.slotInverse j⟩
  left_inv w := Subtype.ext (w.2.slotInverse_slotFourier j)
  right_inv w := Subtype.ext (w.2.slotFourier_slotInverse j)

/-! ## Continuity for the seminorms `p_k` of 5.2 -/

/-- **`Fⱼ` is continuous on `S_(r)(ℝⁿ; A)`** [BDS82, 5.2, p. 32; 30.3, p. 246]: for every `k`
there are `k'` and `C` with `p_k(Fⱼ w) ≤ C p_{k'}(w)` for all `w`. -/
theorem exists_rapidlyDecreasingSeminorm_slotFourier_le (j : Fin n) (k : ℕ) :
    ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : 𝔽, IsRapidlyDecreasing w →
      rapidlyDecreasingSeminorm k (slotFourier j w) ≤ C * rapidlyDecreasingSeminorm k' w :=
  (isSeminormBounded_slotFourier j).exists_rapidlyDecreasingSeminorm_le k

/-- **`Fⱼ⁻¹` is continuous on `S_(r)(ℝⁿ; A)`** [BDS82, 5.2, p. 32; 30.3, p. 246]: for every `k`
there are `k'` and `C` with `p_k(Fⱼ⁻¹ w) ≤ C p_{k'}(w)` for all `w`. -/
theorem exists_rapidlyDecreasingSeminorm_slotInverse_le (j : Fin n) (k : ℕ) :
    ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : 𝔽, IsRapidlyDecreasing w →
      rapidlyDecreasingSeminorm k (slotInverse j w) ≤ C * rapidlyDecreasingSeminorm k' w :=
  (isSeminormBounded_slotInverse j).exists_rapidlyDecreasingSeminorm_le k

theorem slotFourier_sub (j : Fin n) {u v : 𝔽} (hu : IsRapidlyDecreasing u)
    (hv : IsRapidlyDecreasing v) :
    slotFourier j (u - v) = slotFourier j u - slotFourier j v := by
  funext x
  simp only [slotFourier, Pi.sub_apply, map_sub]
  exact integral_sub
    (integrable_slotFourier_integrand hu.1.continuous (hu.one_add_sq_mul_norm_le j) x (x j))
    (integrable_slotFourier_integrand hv.1.continuous (hv.one_add_sq_mul_norm_le j) x (x j))

theorem slotInverse_sub (j : Fin n) {u v : 𝔽} (hu : IsRapidlyDecreasing u)
    (hv : IsRapidlyDecreasing v) :
    slotInverse j (u - v) = slotInverse j u - slotInverse j v := by
  funext t
  simp only [slotInverse_eq, slotFourier_sub j hu hv, Pi.sub_apply, smul_sub]

/-- **The continuity of `Fⱼ`** [BDS82, 30.3, p. 246]: if `p_k(w_m − w) → 0` for every seminorm
`p_k` of 5.2, then `p_k(Fⱼ w_m − Fⱼ w) → 0` for every `k`. -/
theorem tendsto_rapidlyDecreasingSeminorm_slotFourier_sub (j : Fin n) {ι : Type*}
    {l : Filter ι} {w : ι → 𝔽} {w₀ : 𝔽} (hw : ∀ m, IsRapidlyDecreasing (w m))
    (hw₀ : IsRapidlyDecreasing w₀)
    (h : ∀ k, Tendsto (fun m => rapidlyDecreasingSeminorm k (w m - w₀)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k (slotFourier j (w m) - slotFourier j w₀))
      l (𝓝 0) :=
  (isSeminormBounded_slotFourier j).tendsto_rapidlyDecreasingSeminorm_sub
    (fun _ _ hu hv => slotFourier_sub j hu hv) hw hw₀ h k

/-- **The continuity of `Fⱼ⁻¹`** [BDS82, 30.3, p. 246]: if `p_k(w_m − w) → 0` for every `k`, then
`p_k(Fⱼ⁻¹ w_m − Fⱼ⁻¹ w) → 0` for every `k`. -/
theorem tendsto_rapidlyDecreasingSeminorm_slotInverse_sub (j : Fin n) {ι : Type*}
    {l : Filter ι} {w : ι → 𝔽} {w₀ : 𝔽} (hw : ∀ m, IsRapidlyDecreasing (w m))
    (hw₀ : IsRapidlyDecreasing w₀)
    (h : ∀ k, Tendsto (fun m => rapidlyDecreasingSeminorm k (w m - w₀)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k (slotInverse j (w m) - slotInverse j w₀))
      l (𝓝 0) :=
  (isSeminormBounded_slotInverse j).tendsto_rapidlyDecreasingSeminorm_sub
    (fun _ _ hu hv => slotInverse_sub j hu hv) hw hw₀ h k

end CliffordAnalysis

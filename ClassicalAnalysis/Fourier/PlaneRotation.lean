/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.UnitaryFourier
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# Rotations of the plane, the angular derivative `L₁₂` and its exponential

[BDeSS06, §4].  On `ℝ²`:

* `quarterTurn`, `rotationPlane θ`, `wedge12` — mathlib's `Orientation.rightAngleRotation`,
  `Orientation.rotation` and `Orientation.areaForm` for the standard orientation `planeOrientation`
  (by definition, so `planeOrientation_rightAngleRotation`, `planeOrientation_rotation`,
  `planeOrientation_areaForm` are `rfl`), in coordinates `J y = (−y₂, y₁)`,
  `R_θ y = cos θ y + sin θ J y` and `y₁x₂ − y₂x₁ = ⟨x, J y⟩` (`wedge12_apply`, `wedge12_eq_inner`),
  with `R_{a+b} = R_a R_b`, `R_{π/2} = J`, `R_{−π/2} = −J`;
* `angularDerivPlane` — **the angular momentum operator** `L₁₂ = y₁∂_{y₂} − y₂∂_{y₁}`, the derivative
  in the direction `J y`; `hasDerivAt_comp_rotationPlane` — `d/dθ f(R_θ y) = (L₁₂ f)(R_θ y)`, and
  `iteratedDeriv_comp_rotationPlane` — `d^k/dθ^k f(R_θ y) = (L₁₂^k f)(R_θ y)`;
* `hasSum_angularDerivPlane_iterate` — **the operator exponential `exp(t L₁₂)` rotates**:
  `∑ₖ tᵏ/k! L₁₂ᵏ f(y) = f(R_t y)` for `f` the restriction of an entire function on `ℂ²`;
  `not_forall_hasSum_angularDerivPlane_iterate_of_analytic` — for a real-analytic `f` on `ℝ²`
  the series may diverge: `f(y) = 1/(1 − 2(y₁ + iy₂)e^{−|y|²})` at `y = (2^{−1/2}, 0)`,
  `t = π/2`;
* `unitaryFourierIntegral` — `(2π)^{−d/2} ∫ e^{−i⟨x, y⟩} f(x) dx` for any `f`, continuous and
  vanishing at infinity for integrable `f` (`continuous_unitaryFourierIntegral`,
  `tendsto_unitaryFourierIntegral_cocompact`), invariant under the isometries for radial `f`;
* `rotationPlaneL2` — `u ↦ u ∘ R_θ` on `L²(ℝ²; H)`;
* `unitaryFourierIntegral_eq_iterated` — the plane Fourier transform as iterated one-dimensional
  transforms; `unitaryFourierIntegral_planeBox`, `unitaryFourierIntegral_gaussianDensity` for the
  Gauss function `gaussDensityPlane`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Module
open scoped RealInnerProductSpace ContDiff FourierTransform SchwartzMap

namespace ClassicalAnalysis

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ## Mathlib's oriented plane

`quarterTurn`, `rotationPlane` and `wedge12` are mathlib's `Orientation.rightAngleRotation`,
`Orientation.rotation` and `Orientation.areaForm` for the standard orientation `planeOrientation`
of `ℝ²` (by definition), with their coordinate formulas. -/

instance fact_finrank_euclideanSpace_fin_two : Fact (finrank ℝ E2 = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The standard orientation of `ℝ²`, `(e₁, e₂)` positive. -/
abbrev planeOrientation : Orientation ℝ E2 (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-! ## The area form `y₁x₂ − y₂x₁` -/

/-- `y₁x₂ − y₂x₁`, the coefficient of `y ∧ x = (y₁x₂ − y₂x₁) e₁₂`: mathlib's area form of the
standard orientation. -/
def wedge12 (y x : E2) : ℝ := planeOrientation.areaForm y x

theorem planeOrientation_areaForm (y x : E2) : planeOrientation.areaForm y x = wedge12 y x := rfl

theorem wedge12_apply (y x : E2) : wedge12 y x = y 0 * x 1 - y 1 * x 0 := by
  rw [wedge12, Orientation.areaForm_to_volumeForm,
    planeOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl, Basis.det_apply,
    Matrix.det_fin_two]
  simp [Basis.toMatrix_apply]
  ring

theorem wedge12_swap (y x : E2) : wedge12 x y = -wedge12 y x :=
  planeOrientation.areaForm_swap x y

theorem wedge12_add_right (y x x' : E2) :
    wedge12 y (x + x') = wedge12 y x + wedge12 y x' := by
  simp only [wedge12, map_add]

theorem wedge12_add_left (y y' x : E2) :
    wedge12 (y + y') x = wedge12 y x + wedge12 y' x := by
  simp only [wedge12, map_add, LinearMap.add_apply]

theorem wedge12_neg_left (y x : E2) : wedge12 (-y) x = -wedge12 y x := by
  simp only [wedge12, map_neg, LinearMap.neg_apply]

theorem wedge12_sub_left (y y' x : E2) :
    wedge12 (y - y') x = wedge12 y x - wedge12 y' x := by
  simp only [wedge12, map_sub, LinearMap.sub_apply]

theorem wedge12_smul_left (c : ℝ) (y x : E2) : wedge12 (c • y) x = c * wedge12 y x := by
  simp only [wedge12, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem wedge12_smul_right (c : ℝ) (y x : E2) : wedge12 y (c • x) = c * wedge12 y x := by
  simp only [wedge12, map_smul, smul_eq_mul]

theorem continuous_wedge12_right (y : E2) : Continuous fun x : E2 => wedge12 y x := by
  simp only [wedge12_apply]; fun_prop

theorem continuous_wedge12_left (x : E2) : Continuous fun y : E2 => wedge12 y x := by
  simp only [wedge12_apply]; fun_prop

/-! ## The rotations -/

/-- **The rotation over a right angle**, `J y = (−y₂, y₁)`: mathlib's right-angle rotation of the
standard orientation. -/
def quarterTurn : E2 →L[ℝ] E2 :=
  planeOrientation.rightAngleRotation.toContinuousLinearEquiv.toContinuousLinearMap

theorem planeOrientation_rightAngleRotation (y : E2) :
    planeOrientation.rightAngleRotation y = quarterTurn y := rfl

theorem wedge12_eq_inner (y x : E2) : wedge12 y x = ⟪x, quarterTurn y⟫ := by
  rw [← planeOrientation_rightAngleRotation, Orientation.inner_rightAngleRotation_right,
    planeOrientation_areaForm, wedge12_swap]

@[simp]
theorem quarterTurn_apply_zero (y : E2) : quarterTurn y 0 = -y 1 := by
  have h := wedge12_eq_inner y (EuclideanSpace.single 0 1)
  rw [wedge12_apply, EuclideanSpace.inner_single_left] at h
  simpa using h.symm

@[simp]
theorem quarterTurn_apply_one (y : E2) : quarterTurn y 1 = y 0 := by
  have h := wedge12_eq_inner y (EuclideanSpace.single 1 1)
  rw [wedge12_apply, EuclideanSpace.inner_single_left] at h
  simpa using h.symm

@[simp]
theorem quarterTurn_quarterTurn (y : E2) : quarterTurn (quarterTurn y) = -y :=
  planeOrientation.rightAngleRotation_rightAngleRotation y

theorem inner_quarterTurn_self (y : E2) : ⟪y, quarterTurn y⟫ = 0 := by
  rw [real_inner_comm]; exact planeOrientation.inner_rightAngleRotation_self y

theorem quarterTurn_single_zero :
    quarterTurn (EuclideanSpace.single 0 1 : E2) = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

theorem quarterTurn_single_one :
    quarterTurn (EuclideanSpace.single 1 1 : E2) = -EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp

/-- **The rotation `R_θ y = cos θ y + sin θ J y`** of `ℝ²`, anticlockwise over `θ`: mathlib's
rotation of the standard orientation. -/
def rotationPlane (θ : ℝ) : E2 ≃ₗᵢ[ℝ] E2 := planeOrientation.rotation θ

theorem planeOrientation_rotation (θ : ℝ) (y : E2) :
    planeOrientation.rotation θ y = rotationPlane θ y := rfl

theorem rotationPlane_apply (θ : ℝ) (y : E2) :
    rotationPlane θ y = Real.cos θ • y + Real.sin θ • quarterTurn y := by
  rw [rotationPlane, Orientation.rotation_apply, planeOrientation_rightAngleRotation,
    Real.Angle.cos_coe, Real.Angle.sin_coe]

@[simp]
theorem rotationPlane_apply_zero (θ : ℝ) (y : E2) :
    rotationPlane θ y 0 = Real.cos θ * y 0 - Real.sin θ * y 1 := by
  simp [rotationPlane_apply]; ring

@[simp]
theorem rotationPlane_apply_one (θ : ℝ) (y : E2) :
    rotationPlane θ y 1 = Real.sin θ * y 0 + Real.cos θ * y 1 := by
  simp [rotationPlane_apply]; ring

theorem rotationPlane_add (a b : ℝ) (y : E2) :
    rotationPlane (a + b) y = rotationPlane a (rotationPlane b y) := by
  simp only [rotationPlane, Real.Angle.coe_add, Orientation.rotation_rotation]

@[simp]
theorem rotationPlane_zero (y : E2) : rotationPlane 0 y = y := by
  simp [rotationPlane]

theorem rotationPlane_pi_div_two (y : E2) : rotationPlane (π / 2) y = quarterTurn y := by
  simp [rotationPlane_apply]

theorem rotationPlane_neg_pi_div_two (y : E2) : rotationPlane (-(π / 2)) y = -quarterTurn y := by
  simp [rotationPlane_apply]

theorem rotationPlane_sign_mul_pi_div_two {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    rotationPlane (σ * (π / 2)) y = σ • quarterTurn y ∧
      rotationPlane (-(σ * (π / 2))) y = -(σ • quarterTurn y) := by
  rcases hσ with rfl | rfl
  · simp [rotationPlane_pi_div_two, rotationPlane_neg_pi_div_two]
  · simp [rotationPlane_pi_div_two, rotationPlane_neg_pi_div_two]

theorem rotationPlane_neg (θ : ℝ) (y : E2) : rotationPlane (-θ) (rotationPlane θ y) = y := by
  rw [← rotationPlane_add, neg_add_cancel, rotationPlane_zero]

theorem rotationPlane_quarterTurn (θ : ℝ) (y : E2) :
    rotationPlane θ (quarterTurn y) = quarterTurn (rotationPlane θ y) := by
  ext i; fin_cases i <;> simp <;> ring

/-- `R_θ` preserves the Lebesgue measure. -/
theorem measurePreserving_rotationPlane (θ : ℝ) :
    MeasurePreserving (rotationPlane θ) (volume : Measure E2) volume :=
  (rotationPlane θ).measurePreserving

/-- `d/dθ R_θ y = J R_θ y`. -/
theorem hasDerivAt_rotationPlane (y : E2) (θ : ℝ) :
    HasDerivAt (fun t => rotationPlane t y) (quarterTurn (rotationPlane θ y)) θ := by
  have h := ((Real.hasDerivAt_cos θ).smul_const y).add ((Real.hasDerivAt_sin θ).smul_const
    (quarterTurn y))
  have e : (fun t => rotationPlane t y) =
      (fun t => Real.cos t • y) + fun t => Real.sin t • quarterTurn y := by
    ext1 t; exact rotationPlane_apply t y
  rw [e]
  convert h using 1
  rw [rotationPlane_apply, map_add, map_smul, map_smul, quarterTurn_quarterTurn, smul_neg]
  rw [neg_smul]; abel

section Integrable

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem integrable_cos_wedge12_smul {f : E2 → H}
    (hf : Integrable f) (y : E2) : Integrable fun x => Real.cos (wedge12 y x) • f x := by
  refine hf.norm.mono' ((Real.continuous_cos.comp
    (continuous_wedge12_right y)).aestronglyMeasurable.smul hf.1)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

theorem integrable_sin_wedge12_smul {f : E2 → H}
    (hf : Integrable f) (y : E2) : Integrable fun x => Real.sin (wedge12 y x) • f x := by
  refine hf.norm.mono' ((Real.continuous_sin.comp
    (continuous_wedge12_right y)).aestronglyMeasurable.smul hf.1)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

end Integrable

/-! ## The angular derivative `L₁₂` -/

/-- **The angular momentum operator `L₁₂ = y₁∂_{y₂} − y₂∂_{y₁}`**, the derivative of `f` at `y` in
the direction `J y = (−y₂, y₁)`. -/
def angularDerivPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E2 → E) (y : E2) :
    E :=
  fderiv ℝ f y (quarterTurn y)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `L₁₂ f(y) = y₁ ∂₂f(y) − y₂ ∂₁f(y)`. -/
theorem angularDerivPlane_eq (f : E2 → E) (y : E2) :
    angularDerivPlane f y = y 0 • fderiv ℝ f y (EuclideanSpace.single 1 1) -
      y 1 • fderiv ℝ f y (EuclideanSpace.single 0 1) := by
  have : quarterTurn y = y 0 • EuclideanSpace.single 1 1 - y 1 • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp
  rw [angularDerivPlane, this, map_sub, map_smul, map_smul]

/-- `d/dθ f(R_θ y) = (L₁₂ f)(R_θ y)`. -/
theorem hasDerivAt_comp_rotationPlane {f : E2 → E} (hf : Differentiable ℝ f) (y : E2) (θ : ℝ) :
    HasDerivAt (fun t => f (rotationPlane t y)) (angularDerivPlane f (rotationPlane θ y)) θ :=
  (hf _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_rotationPlane y θ)

theorem contDiff_angularDerivPlane {f : E2 → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (angularDerivPlane f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply quarterTurn.contDiff

theorem contDiff_angularDerivPlane_iterate {f : E2 → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (angularDerivPlane^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_angularDerivPlane ih

/-- **`d^k/dθ^k f(R_θ y) = (L₁₂^k f)(R_θ y)`**: in polar coordinates `L₁₂ = ∂_θ`. -/
theorem iteratedDeriv_comp_rotationPlane {f : E2 → E} (hf : ContDiff ℝ ∞ f) (y : E2) (k : ℕ) :
    iteratedDeriv k (fun t => f (rotationPlane t y)) =
      fun θ => (angularDerivPlane^[k] f) (rotationPlane θ y) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t => f (rotationPlane t y)) =
        fun θ => angularDerivPlane f (rotationPlane θ y) :=
      funext fun θ => (hasDerivAt_comp_rotationPlane (hf.differentiable (by simp)) y θ).deriv
    rw [hd, ih (contDiff_angularDerivPlane hf), Function.iterate_succ_apply]

/-! ## The operator exponential `exp(t L₁₂)` -/

section Entire

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The real derivatives of an entire function restricted to `ℝ` are its complex derivatives. -/
theorem iteratedDeriv_comp_ofReal {G : ℂ → F} (hG : Differentiable ℂ G) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => G t) = fun t : ℝ => iteratedDeriv n G (t : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hGn : Differentiable ℂ (iteratedDeriv n G) :=
      (hG.contDiff (n := ∞)).differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)
    have h1 : HasDerivAt (fun t : ℝ => iteratedDeriv n G (t : ℂ)) (deriv (iteratedDeriv n G) t) t := by
      have h := ((hGn t).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
        (Complex.ofRealCLM.hasDerivAt (x := t))
      simpa [Function.comp_def] using h
    rw [h1.deriv, iteratedDeriv_succ]

/-- **[BDeSS06, Lemma 4.2], corrected**: for `f` the restriction to `ℝ²` of an entire function on
`ℂ²`, `exp(t L₁₂) f(y) = ∑ₖ tᵏ/k! L₁₂ᵏ f(y) = f(R_t y)`; at `t = ±π/2` the rotations over a right
angle, `R^+ f(y₁, y₂) = f(−y₂, y₁)`, `R^− f(y₁, y₂) = f(y₂, −y₁)`. -/
theorem hasSum_angularDerivPlane_iterate {f : E2 → F} (hf : ContDiff ℝ ∞ f) {G : ℂ × ℂ → F}
    (hG : Differentiable ℂ G) (hfG : ∀ y : E2, f y = G ((y 0 : ℂ), (y 1 : ℂ))) (t : ℝ) (y : E2) :
    HasSum (fun k : ℕ => (t ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
      (f (rotationPlane t y)) := by
  set H : ℂ → F := fun z => G (Complex.cos z * y 0 - Complex.sin z * y 1,
    Complex.sin z * y 0 + Complex.cos z * y 1)
  have hH : Differentiable ℂ H := hG.comp (by fun_prop)
  have hHr : (fun θ : ℝ => H θ) = fun θ => f (rotationPlane θ y) := by
    funext θ
    simp only [H, hfG, rotationPlane_apply_zero, rotationPlane_apply_one]
    push_cast; rfl
  have hT := Complex.hasSum_taylorSeries_of_entire hH 0 t
  have hD : ∀ n, iteratedDeriv n H 0 = (angularDerivPlane^[n] f) y := by
    intro n
    have h1 := congrFun (iteratedDeriv_comp_ofReal hH n) 0
    rw [hHr, iteratedDeriv_comp_rotationPlane hf y n] at h1
    simpa using h1.symm
  have hHt : H t = f (rotationPlane t y) := congrFun hHr t
  rw [← hHt]
  convert hT using 1
  funext k
  rw [hD, sub_zero, smul_smul, ← Complex.coe_smul]
  congr 1
  push_cast
  ring

end Entire

/-! ## A real-analytic function for which `exp(π/2 L₁₂)` diverges -/

section Counterexample

/-- `u(y) = (y₁ + i y₂) e^{−|y|²}`. -/
def rotationWitnessU (y : E2) : ℂ := ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) * (Real.exp (-‖y‖ ^ 2) : ℂ)

/-- **The witness** `f(y) = 1/(1 − 2u(y))`, real-analytic on `ℝ²` since `2|u| < 1`. -/
def rotationWitness (y : E2) : ℂ := (1 - 2 * rotationWitnessU y)⁻¹

theorem norm_rotationWitnessU (y : E2) : ‖rotationWitnessU y‖ = ‖y‖ * Real.exp (-‖y‖ ^ 2) := by
  have h : ‖(y 0 : ℂ) + (y 1 : ℂ) * Complex.I‖ = ‖y‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
    simp [Real.norm_eq_abs, sq]
  rw [rotationWitnessU, norm_mul, h, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem two_mul_norm_rotationWitnessU_lt (y : E2) : 2 * ‖rotationWitnessU y‖ < 1 := by
  rw [norm_rotationWitnessU]
  set r := ‖y‖
  have hr : 0 ≤ r := norm_nonneg y
  have he : 2 * r ≤ Real.exp (r ^ 2) := by
    nlinarith [Real.add_one_le_exp (r ^ 2), sq_nonneg (r - 1)]
  have he' : 2 * r < Real.exp (r ^ 2) := by
    rcases eq_or_lt_of_le hr with h | h
    · rw [← h]; simp
    · have := Real.add_one_lt_exp (x := r ^ 2) (by positivity)
      nlinarith [sq_nonneg (r - 1)]
  rw [Real.exp_neg]
  have hpos := Real.exp_pos (r ^ 2)
  rw [← mul_assoc, mul_inv_lt_iff₀ hpos, one_mul]
  exact he'

theorem rotationWitness_denom_ne_zero (y : E2) : 1 - 2 * rotationWitnessU y ≠ 0 := by
  intro h
  have h1 : 2 * rotationWitnessU y = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_ofNat, norm_one] at h2
  linarith [two_mul_norm_rotationWitnessU_lt y]

theorem analyticOnNhd_rotationWitness : AnalyticOnNhd ℝ rotationWitness Set.univ := by
  intro y _
  have hc : ∀ j : Fin 2, AnalyticAt ℝ (fun y : E2 => ((y j : ℝ) : ℂ)) y := fun j =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j : E2 →L[ℝ] ℝ)).analyticAt y
  have hp : ∀ j : Fin 2, AnalyticAt ℝ (fun y : E2 => y j) y := fun j =>
    (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).analyticAt y
  have hn : AnalyticAt ℝ (fun y : E2 => ‖y‖ ^ 2) y := by
    have : (fun y : E2 => ‖y‖ ^ 2) = fun y => y 0 ^ 2 + y 1 ^ 2 := by
      funext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    rw [this]
    exact ((hp 0).pow 2).add ((hp 1).pow 2)
  have he : AnalyticAt ℝ (fun y : E2 => ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) y :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_rexp.comp hn.neg)
  have hu : AnalyticAt ℝ rotationWitnessU y :=
    ((hc 0).add ((hc 1).mul analyticAt_const)).mul he
  exact (analyticAt_const.sub (analyticAt_const.mul hu)).inv (rotationWitness_denom_ne_zero y)

/-- `u(R_θ y) = e^{iθ} u(y)`. -/
theorem rotationWitnessU_rotationPlane (θ : ℝ) (y : E2) :
    rotationWitnessU (rotationPlane θ y) = Complex.exp (θ * Complex.I) * rotationWitnessU y := by
  rw [rotationWitnessU, rotationWitnessU, LinearIsometryEquiv.norm_map, rotationPlane_apply_zero,
    rotationPlane_apply_one, Complex.exp_mul_I]
  push_cast
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The base point `y₀ = (2^{−1/2}, 0)`. -/
def rotationWitnessPoint : E2 := !₂[(√2)⁻¹, 0]

/-- `w = 2u(y₀) = √2 e^{−1/2}`. -/
def rotationWitnessW : ℝ := √2 * Real.exp (-(1 / 2))

theorem two_mul_rotationWitnessU_point :
    2 * rotationWitnessU rotationWitnessPoint = (rotationWitnessW : ℂ) := by
  have hn : ‖rotationWitnessPoint‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [rotationWitnessPoint, inv_pow, Real.sq_sqrt]
  have h2 : (2 : ℝ) * (√2)⁻¹ = √2 := by
    have : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h0 : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination -this
  have h2c : (2 : ℂ) * ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ) := by exact_mod_cast h2
  rw [rotationWitnessU, hn, rotationWitnessW]
  simp only [rotationWitnessPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.ofReal_zero, zero_mul, add_zero]
  push_cast
  linear_combination (Complex.exp (-(1 / 2))) * h2c

theorem rotationWitnessW_lt_one : rotationWitnessW < 1 := by
  rw [rotationWitnessW, Real.exp_neg]
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp := Real.exp_pos (1 / 2 : ℝ)
  rw [← div_eq_mul_inv, div_lt_one hp]
  linarith

theorem two_div_pi_le_rotationWitnessW : 2 / π ≤ rotationWitnessW := by
  rw [rotationWitnessW]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2) : ℝ)]
  have h2 : (7 / 5 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3 : 2 / π ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    pi_gt_three.le
  nlinarith

theorem rotationWitnessW_pos : 0 < rotationWitnessW := by
  rw [rotationWitnessW]; positivity

/-- On the circle through `y₀`, `f(R_θ y₀) = 1/(1 − w e^{iθ}) = ∑ₙ wⁿ e^{inθ}`. -/
theorem hasSum_rotationWitness_rotationPlane (θ : ℝ) :
    HasSum (fun n : ℕ => (rotationWitnessW : ℂ) ^ n * Complex.exp (n * (θ * Complex.I)))
      (rotationWitness (rotationPlane θ rotationWitnessPoint)) := by
  have hq : ‖(rotationWitnessW : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos rotationWitnessW_pos]
    exact rotationWitnessW_lt_one
  have h := hasSum_geometric_of_norm_lt_one hq
  rw [rotationWitness, rotationWitnessU_rotationPlane, mul_left_comm,
    two_mul_rotationWitnessU_point, mul_comm (Complex.exp _)]
  convert h using 1
  funext n
  rw [mul_pow, ← Complex.exp_nat_mul]

/-- The `k`-th derivative of `θ ↦ wⁿ e^{inθ}`. -/
theorem iteratedDeriv_witnessTerm (n k : ℕ) :
    iteratedDeriv k (fun θ : ℝ => (rotationWitnessW : ℂ) ^ n * Complex.exp (n * (θ * Complex.I))) =
      fun θ : ℝ => (rotationWitnessW : ℂ) ^ n * ((n : ℂ) * Complex.I) ^ k *
        Complex.exp (n * (θ * Complex.I)) := by
  induction k with
  | zero => funext θ; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext θ
    have h : HasDerivAt (fun θ : ℝ => Complex.exp (n * (θ * Complex.I)))
        (Complex.exp (n * (θ * Complex.I)) * (n * Complex.I)) θ := by
      have h0 : HasDerivAt (fun θ : ℝ => (n : ℂ) * ((θ : ℂ) * Complex.I)) (n * Complex.I) θ := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_mul (n : ℂ)
        simpa using this
      exact h0.cexp
    rw [(h.const_mul _).deriv]
    ring

/-- The series of the `k`-th derivatives, `∑ₙ wⁿ (in)ᵏ e^{inθ}`. -/
def witnessDerivSeries (k : ℕ) (θ : ℝ) : ℂ :=
  ∑' n : ℕ, (rotationWitnessW : ℂ) ^ n * ((n : ℂ) * Complex.I) ^ k *
    Complex.exp (n * (θ * Complex.I))

theorem summable_witness_bound (k : ℕ) :
    Summable fun n : ℕ => (n : ℝ) ^ k * rotationWitnessW ^ n :=
  summable_pow_mul_geometric_of_norm_lt_one k (by
    rw [Real.norm_eq_abs, abs_of_pos rotationWitnessW_pos]; exact rotationWitnessW_lt_one)

theorem norm_witnessDerivTerm (n k : ℕ) (θ : ℝ) :
    ‖(rotationWitnessW : ℂ) ^ n * ((n : ℂ) * Complex.I) ^ k * Complex.exp (n * (θ * Complex.I))‖ =
      (n : ℝ) ^ k * rotationWitnessW ^ n := by
  have he : Complex.exp (n * (θ * Complex.I)) = Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring_nf
  rw [he, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_pow, norm_pow, norm_mul,
    Complex.norm_I, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos rotationWitnessW_pos]
  ring

theorem deriv_witnessDerivSeries (k : ℕ) :
    deriv (witnessDerivSeries k) = witnessDerivSeries (k + 1) := by
  have hdiff : ∀ n : ℕ, Differentiable ℝ fun θ : ℝ =>
      (rotationWitnessW : ℂ) ^ n * ((n : ℂ) * Complex.I) ^ k * Complex.exp (n * (θ * Complex.I)) :=
    fun n => by fun_prop
  have hderiv : ∀ (n : ℕ) (θ : ℝ), deriv (fun θ : ℝ =>
      (rotationWitnessW : ℂ) ^ n * ((n : ℂ) * Complex.I) ^ k * Complex.exp (n * (θ * Complex.I))) θ =
      (rotationWitnessW : ℂ) ^ n * ((n : ℂ) * Complex.I) ^ (k + 1) *
        Complex.exp (n * (θ * Complex.I)) := by
    intro n θ
    have h := congrFun (iteratedDeriv_witnessTerm n (k + 1)) θ
    rw [iteratedDeriv_succ, iteratedDeriv_witnessTerm n k] at h
    convert h using 2
  unfold witnessDerivSeries
  rw [deriv_tsum (summable_witness_bound (k + 1)) hdiff (fun n θ => by
      rw [hderiv, norm_witnessDerivTerm]) (y₀ := 0)
    ((summable_witness_bound k).of_norm_bounded (fun n => (norm_witnessDerivTerm n k 0).le))]
  funext θ
  exact tsum_congr fun n => hderiv n θ

theorem iteratedDeriv_rotationWitness (k : ℕ) :
    iteratedDeriv k (fun θ => rotationWitness (rotationPlane θ rotationWitnessPoint)) =
      witnessDerivSeries k := by
  induction k with
  | zero =>
    funext θ
    rw [iteratedDeriv_zero, witnessDerivSeries, ← (hasSum_rotationWitness_rotationPlane θ).tsum_eq]
    simp
  | succ k ih => rw [iteratedDeriv_succ, ih, deriv_witnessDerivSeries]

theorem norm_witnessDerivSeries_zero_ge (k : ℕ) :
    (k.factorial : ℝ) * rotationWitnessW ^ k ≤ ‖witnessDerivSeries k 0‖ := by
  have hs : HasSum (fun n : ℕ => (rotationWitnessW : ℂ) ^ n * ((n : ℂ) * Complex.I) ^ k)
      (Complex.I ^ k * ((∑' n : ℕ, (n : ℝ) ^ k * rotationWitnessW ^ n : ℝ) : ℂ)) := by
    have h := ((summable_witness_bound k).hasSum.mapL Complex.ofRealCLM).mul_left (Complex.I ^ k)
    convert h using 1
    · funext n
      simp only [Complex.ofRealCLM_apply]
      push_cast; ring
    · simp only [Complex.ofRealCLM_apply]
  have he : witnessDerivSeries k 0 =
      Complex.I ^ k * ((∑' n : ℕ, (n : ℝ) ^ k * rotationWitnessW ^ n : ℝ) : ℂ) := by
    rw [witnessDerivSeries, ← hs.tsum_eq]
    simp
  rw [he, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hle : (k : ℝ) ^ k * rotationWitnessW ^ k ≤ ∑' n : ℕ, (n : ℝ) ^ k * rotationWitnessW ^ n :=
    (summable_witness_bound k).le_tsum k fun n _ => by
      have := rotationWitnessW_pos; positivity
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hw := rotationWitnessW_pos
  calc (k.factorial : ℝ) * rotationWitnessW ^ k ≤ (k : ℝ) ^ k * rotationWitnessW ^ k := by gcongr
    _ ≤ _ := hle
    _ ≤ _ := le_abs_self _

/-- **[BDeSS06, Lemma 4.2] fails for real-analytic functions**: for
`f(y) = 1/(1 − 2(y₁ + iy₂)e^{−|y|²})`, real-analytic on `ℝ²`, the series
`∑ₖ (π/2)ᵏ/k! L₁₂ᵏ f(y₀)` diverges at `y₀ = (2^{−1/2}, 0)`: its terms have modulus at least
`(π w/2)ᵏ ≥ 1`, `w = √2 e^{−1/2}`, the Taylor series of `θ ↦ f(R_θ y₀)` at `0` having radius
`ln(1/w) < π/2`. -/
theorem not_summable_angularDerivPlane_iterate_rotationWitness :
    ¬ Summable fun k : ℕ => ((π / 2) ^ k / k.factorial : ℝ) •
      (angularDerivPlane^[k] rotationWitness) rotationWitnessPoint := by
  intro hs
  have hcd : ContDiff ℝ ∞ rotationWitness := analyticOnNhd_rotationWitness.contDiff
  have hterm : ∀ k : ℕ, 1 ≤ ‖((π / 2) ^ k / k.factorial : ℝ) •
      (angularDerivPlane^[k] rotationWitness) rotationWitnessPoint‖ := by
    intro k
    have h := congrFun (iteratedDeriv_comp_rotationPlane hcd rotationWitnessPoint k) 0
    rw [iteratedDeriv_rotationWitness, rotationPlane_zero] at h
    rw [← h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hk := norm_witnessDerivSeries_zero_ge k
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hw : 1 ≤ π / 2 * rotationWitnessW := by
      have := two_div_pi_le_rotationWitnessW
      rw [div_le_iff₀ Real.pi_pos] at this
      linarith
    calc (1 : ℝ) ≤ (π / 2 * rotationWitnessW) ^ k := one_le_pow₀ hw
      _ = (π / 2) ^ k / k.factorial * (k.factorial * rotationWitnessW ^ k) := by
        field_simp; ring
      _ ≤ _ := by gcongr
  have ht := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  have := ge_of_tendsto ht (Eventually.of_forall hterm)
  linarith

end Counterexample

/-! ## The unitary Fourier integral of an arbitrary function -/

section FourierIntegral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **The Fourier integral `F[f](y) = (2π)^{−d/2} ∫ e^{−i⟨x, y⟩} f(x) dx`** of any `f : V → H`. -/
def unitaryFourierIntegral (f : V → H) (y : V) : H :=
  ((2 * π) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) • ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x

theorem unitaryFourier_eq_integral [CompleteSpace H] (f : 𝓢(V, H)) :
    (unitaryFourier V H f : V → H) = unitaryFourierIntegral f :=
  funext fun y => unitaryFourier_apply f y

/-- `F[f](y) = (2π)^{−d/2} 𝓕 f(y/2π)`, `𝓕` mathlib's Fourier integral. -/
theorem unitaryFourierIntegral_eq_fourier (f : V → H) (y : V) :
    unitaryFourierIntegral f y =
      ((2 * π) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) • 𝓕 f ((2 * π)⁻¹ • y) := by
  rw [unitaryFourierIntegral, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  rw [real_inner_smul_right]
  have : (2 * π) * (2 * π)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  push_cast
  congr 1
  field_simp

/-- `F[f]` is continuous for integrable `f`. -/
theorem continuous_unitaryFourierIntegral {f : V → H} (hf : Integrable f) :
    Continuous (unitaryFourierIntegral f) := by
  have : unitaryFourierIntegral f = fun y =>
      ((2 * π) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) • 𝓕 f ((2 * π)⁻¹ • y) :=
    funext (unitaryFourierIntegral_eq_fourier f)
  rw [this]
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner : Continuous fun p : V × V => inner ℝ p.1 p.2) hf
  exact (hc.comp (continuous_const_smul _)).const_smul _

/-- **Riemann–Lebesgue**: `F[f](y) → 0` as `|y| → ∞`. -/
theorem tendsto_unitaryFourierIntegral_cocompact (f : V → H) :
    Tendsto (unitaryFourierIntegral f) (cocompact V) (𝓝 0) := by
  have h0 : Tendsto (fun y : V => (2 * π)⁻¹ • y) (cocompact V) (cocompact V) :=
    (Homeomorph.smulOfNeZero ((2 * π)⁻¹) (by positivity)).isClosedEmbedding.tendsto_cocompact
  have h := (tendsto_integral_exp_inner_smul_cocompact f).comp h0
  have h' := h.const_smul (((2 * π) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ))
  rw [smul_zero] at h'
  refine h'.congr fun y => ?_
  rw [unitaryFourierIntegral_eq_fourier, Real.fourier_eq]
  rfl

/-- `F[f ∘ A] = F[f] ∘ A` for a linear isometry `A`. -/
theorem unitaryFourierIntegral_comp_linearIsometryEquiv (A : V ≃ₗᵢ[ℝ] V) (f : V → H) (y : V) :
    unitaryFourierIntegral (fun x => f (A x)) y = unitaryFourierIntegral f (A y) := by
  rw [unitaryFourierIntegral, unitaryFourierIntegral]
  congr 1
  conv_rhs => rw [← (A.measurePreserving).integral_comp A.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [LinearIsometryEquiv.inner_map_map]

theorem integrable_cexp_inner_smul {f : V → H} (hf : Integrable f) (v : V) :
    Integrable fun x => Complex.exp (-(Complex.I * ⟪x, v⟫)) • f x := by
  have hc : Continuous fun x : V => Complex.exp (-(Complex.I * ⟪x, v⟫)) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).neg
  refine hf.norm.mono' (hc.aestronglyMeasurable.smul hf.1) (Eventually.of_forall fun x => ?_)
  rw [norm_smul, norm_cexp_neg_I_mul, one_mul]

theorem unitaryFourierIntegral_smul_const [CompleteSpace H] (g : V → ℂ) (A : H) (v : V) :
    unitaryFourierIntegral (fun x => g x • A) v = unitaryFourierIntegral g v • A := by
  simp only [unitaryFourierIntegral, smul_smul]
  rw [integral_smul_const, smul_assoc]
  rfl

/-- **The Fourier transform of a radial function is invariant under the isometries.** -/
theorem unitaryFourierIntegral_linearIsometryEquiv_of_isRadial {f : V → H} (hf : IsRadial f)
    (A : V ≃ₗᵢ[ℝ] V) (y : V) : unitaryFourierIntegral f (A y) = unitaryFourierIntegral f y := by
  have hfA : (fun x => f (A x)) = f := funext fun x => hf _ _ (A.norm_map x)
  rw [← unitaryFourierIntegral_comp_linearIsometryEquiv, hfA]

section Plane

theorem two_pi_rpow_neg_finrank_two :
    ((2 * π) ^ (-(finrank ℝ E2 : ℝ) / 2) : ℝ) = (2 * π)⁻¹ := by
  rw [finrank_euclideanSpace_fin]
  norm_num [Real.rpow_neg_one]

/-- `𝓕[f](±e₁₂ y) = (1/2π) ∫ e^{∓i(y₁x₂ − y₂x₁)} f(x) dx`. -/
theorem unitaryFourierIntegral_quarterTurn (f : E2 → H) (y : E2) :
    unitaryFourierIntegral f (quarterTurn y) =
        (2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 0 * x 1 - y 1 * x 0))) • f x ∧
      unitaryFourierIntegral f (-quarterTurn y) =
        (2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 1 * x 0 - y 0 * x 1))) • f x := by
  simp only [unitaryFourierIntegral, two_pi_rpow_neg_finrank_two, inner_neg_right,
    ← wedge12_eq_inner, wedge12_apply]
  constructor <;> congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun x => ?_) <;>
    push_cast <;> ring_nf

end Plane

end FourierIntegral

/-! ## Rotations on `L²` -/

section L2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- **`u ↦ u ∘ R_θ`** on `L²(ℝ²; H)`. -/
def rotationPlaneL2 (θ : ℝ) : Lp H 2 (volume : Measure E2) →ₗᵢ[ℂ] Lp H 2 (volume : Measure E2) :=
  Lp.compMeasurePreservingₗᵢ ℂ (rotationPlane θ) (measurePreserving_rotationPlane θ)

theorem rotationPlaneL2_toLp (θ : ℝ) (f : 𝓢(E2, H)) :
    rotationPlaneL2 H θ (f.toLp 2) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotationPlane θ).toContinuousLinearEquiv
        f).toLp 2 := by
  change Lp.compMeasurePreserving _ _ ((f.memLp 2 volume).toLp f) = _
  rw [Lp.toLp_compMeasurePreserving]
  rfl

end L2

/-! ## Two examples in the plane: the box function and the Gaussian -/

section Examples

open Complex in
/-- An integral over `ℝ²` as an integral over `ℝ × ℝ`. -/
theorem integral_euclideanSpace_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℝ → E) : ∫ x : E2, F (x 0, x 1) = ∫ p : ℝ × ℝ, F p := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integral_comp'
    (fun v : Fin 2 → ℝ => F (v 0, v 1))
  have h2 := (volume_preserving_finTwoArrow ℝ).integral_comp' F
  simp only [MeasurableEquiv.finTwoArrow_apply] at h2
  rw [← h2, ← h1]
  rfl

/-- **The box function** `1_{[a,b]×[c,d]}`. -/
def planeBox (a b c d : ℝ) (x : E2) : ℂ :=
  Set.indicator (Set.Icc a b) 1 (x 0) * Set.indicator (Set.Icc c d) 1 (x 1)

theorem integral_indicator_Icc_cexp {a b : ℝ} (hab : a ≤ b) {y : ℝ} (hy : y ≠ 0) :
    ∫ t : ℝ, Set.indicator (Set.Icc a b) 1 t * Complex.exp (-(Complex.I * (t * y))) =
      (Complex.exp (-(Complex.I * (b * y))) - Complex.exp (-(Complex.I * (a * y)))) /
        (-(Complex.I * y)) := by
  have hc : (-(Complex.I * y) : ℂ) ≠ 0 := by simp [hy]
  have h := integral_exp_mul_complex (a := a) (b := b) hc
  have he : ∀ t : ℝ, Set.indicator (Set.Icc a b) 1 t * Complex.exp (-(Complex.I * (t * y))) =
      Set.indicator (Set.Icc a b) (fun t : ℝ => Complex.exp (-(Complex.I * y) * t)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc a b
    · simp [Set.indicator_of_mem ht]; ring_nf
    · simp [Set.indicator_of_notMem ht]
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, h]
  ring_nf

/-- **The Fourier transform of the box function**: for `y₁y₂ ≠ 0`,
`𝓕[1_{[a,b]×[c,d]}](y) = −(1/2π)(1/y₁y₂)(e^{−iby₁} − e^{−iay₁})(e^{−idy₂} − e^{−icy₂})`. -/
theorem unitaryFourierIntegral_planeBox {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {y : E2}
    (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    unitaryFourierIntegral (planeBox a b c d) y =
      -(((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (b * y 0))) - Complex.exp (-(Complex.I * (a * y 0)))) *
        (Complex.exp (-(Complex.I * (d * y 1))) - Complex.exp (-(Complex.I * (c * y 1)))) := by
  rw [unitaryFourierIntegral, two_pi_rpow_neg_finrank_two]
  have hint : ∀ x : E2, Complex.exp (-(Complex.I * ⟪x, y⟫)) • planeBox a b c d x =
      (fun p : ℝ × ℝ => (Set.indicator (Set.Icc a b) 1 p.1 *
        Complex.exp (-(Complex.I * (p.1 * y 0)))) * (Set.indicator (Set.Icc c d) 1 p.2 *
          Complex.exp (-(Complex.I * (p.2 * y 1))))) (x 0, x 1) := by
    intro x
    simp only [planeBox, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial]
    rw [show -(Complex.I * ((y 0 * x 0 + y 1 * x 1 : ℝ) : ℂ)) =
      -(Complex.I * (x 0 * y 0)) + -(Complex.I * (x 1 * y 1)) by push_cast; ring, Complex.exp_add]
    ring
  simp_rw [hint]
  have h2 := integral_euclideanSpace_two (fun p : ℝ × ℝ => (Set.indicator (Set.Icc a b) 1 p.1 *
        Complex.exp (-(Complex.I * (p.1 * y 0)))) * (Set.indicator (Set.Icc c d) 1 p.2 *
          Complex.exp (-(Complex.I * (p.2 * y 1)))))
  simp only at h2
  rw [h2, Measure.volume_eq_prod, integral_prod_mul
    (fun t : ℝ => Set.indicator (Set.Icc a b) 1 t * Complex.exp (-(Complex.I * (t * y 0))))
    (fun t : ℝ => Set.indicator (Set.Icc c d) 1 t * Complex.exp (-(Complex.I * (t * y 1)))), integral_indicator_Icc_cexp hab hy0,
    integral_indicator_Icc_cexp hcd hy1]
  have h0 : (y 0 : ℂ) ≠ 0 := by exact_mod_cast hy0
  have h1 : (y 1 : ℂ) ≠ 0 := by exact_mod_cast hy1
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The Gauss function `g(x; τ) = (1/2πτ²) exp(−|x|²/2τ²)`. -/
def gaussDensityPlane (τ : ℝ) (x : E2) : ℝ :=
  (2 * π * τ ^ 2)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * τ ^ 2))

theorem integrable_gaussDensityPlane {τ : ℝ} (hτ : τ ≠ 0) :
    Integrable fun x => ((gaussDensityPlane τ x : ℝ) : ℂ) := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  set b : ℂ := (((2 * τ ^ 2)⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by
    simp only [b, Complex.ofReal_re]; exact inv_pos.2 (mul_pos two_pos hτ2)
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : E2)).const_mul
    ((((2 * π * τ ^ 2)⁻¹ : ℝ)) : ℂ)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [b, gaussDensityPlane, zero_mul, add_zero]
  push_cast
  congr 2
  ring

theorem isRadial_gaussDensityPlane {H : Type*} [SMul ℂ H] (τ : ℝ) (v : H) :
    IsRadial fun x => ((gaussDensityPlane τ x : ℝ) : ℂ) • v := fun x y h => by
  simp only [gaussDensityPlane, h]

/-- **The Fourier transform of the Gaussian** `g(x; τ) = (1/2πτ²) e^{−|x|²/2τ²}`:
`𝓕[g](y) = (1/2π) e^{−τ²|y|²/2}`. -/
theorem unitaryFourierIntegral_gaussianDensity {τ : ℝ} (hτ : τ ≠ 0) (y : E2) :
    unitaryFourierIntegral (fun x : E2 => ((gaussDensityPlane τ x : ℝ) : ℂ)) y =
      (((2 * π)⁻¹ * Real.exp (-(τ ^ 2 / 2 * ‖y‖ ^ 2)) : ℝ) : ℂ) := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  set b : ℂ := (((2 * τ ^ 2)⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by
    simp only [b, Complex.ofReal_re]; exact inv_pos.2 (mul_pos two_pos hτ2)
  have hG := fourier_gaussian_innerProductSpace (V := E2) hb ((2 * π)⁻¹ • y)
  have hfun : (fun x : E2 => ((gaussDensityPlane τ x : ℝ) : ℂ)) =
      fun x => (((2 * π * τ ^ 2)⁻¹ : ℝ) : ℂ) • Complex.exp (-b * ‖x‖ ^ 2) := by
    funext x
    simp only [gaussDensityPlane, b, smul_eq_mul]
    push_cast
    congr 2
    ring
  rw [unitaryFourierIntegral_eq_fourier, hfun]
  have hlin : 𝓕 (fun x : E2 => (((2 * π * τ ^ 2)⁻¹ : ℝ) : ℂ) • Complex.exp (-b * ‖x‖ ^ 2)) =
      (((2 * π * τ ^ 2)⁻¹ : ℝ) : ℂ) • 𝓕 (fun x : E2 => Complex.exp (-b * ‖x‖ ^ 2)) := by
    funext w
    simp only [Real.fourier_eq, Pi.smul_apply, smul_comm _ (((2 * π * τ ^ 2)⁻¹ : ℝ) : ℂ)]
    rw [integral_smul]
  rw [hlin, Pi.smul_apply, hG, finrank_euclideanSpace_fin]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  simp only [b, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos]
  norm_num
  have he : -((π : ℂ) ^ 2 * ((π : ℂ)⁻¹ * (1 / 2) * (‖y‖ : ℂ)) ^ 2) / (((τ : ℂ) ^ 2)⁻¹ * (1 / 2)) =
      -((τ : ℂ) ^ 2 / 2 * (‖y‖ : ℂ) ^ 2) := by
    field_simp
  rw [he, Real.rpow_neg_one]
  push_cast
  field_simp

end Examples

section BoxIntegrable

/-- `ℝ² ≃ ℝ × ℝ`, `x ↦ (x₁, x₂)`, measure-preserving. -/
def euclideanTwoProdEquiv : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem measurePreserving_euclideanTwoProdEquiv :
    MeasurePreserving euclideanTwoProdEquiv (volume : Measure E2) volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

theorem euclideanTwoProdEquiv_apply (x : E2) : euclideanTwoProdEquiv x = (x 0, x 1) := rfl

theorem integrable_planeBox (a b c d : ℝ) : Integrable (planeBox a b c d) := by
  have hI : ∀ a b : ℝ, Integrable (Set.indicator (Set.Icc a b) (1 : ℝ → ℂ)) := fun a b =>
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have h := (hI a b).mul_prod (hI c d)
  rw [← Measure.volume_eq_prod] at h
  have := (measurePreserving_euclideanTwoProdEquiv.integrable_comp_emb
    euclideanTwoProdEquiv.measurableEmbedding).2 h
  exact this

end BoxIntegrable

/-- **[BDeSS06, Lemma 4.2] as printed fails**: it is not true that `exp(π/2 L₁₂) f(y₁, y₂) =
f(−y₂, y₁)` for every real-analytic `f` on `ℝ²`; `rotationWitness` at `rotationWitnessPoint` is a
counterexample. -/
theorem not_forall_hasSum_angularDerivPlane_iterate_of_analytic :
    ¬ ∀ f : E2 → ℂ, AnalyticOnNhd ℝ f Set.univ → ∀ y : E2,
      HasSum (fun k : ℕ => ((π / 2) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
        (f !₂[-y 1, y 0]) := fun h =>
  not_summable_angularDerivPlane_iterate_rotationWitness
    (h rotationWitness analyticOnNhd_rotationWitness rotationWitnessPoint).summable

section Iterated

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem euclideanTwoProdEquiv_symm_apply (p : ℝ × ℝ) :
    euclideanTwoProdEquiv.symm p = !₂[p.1, p.2] := by
  apply euclideanTwoProdEquiv.injective
  rw [MeasurableEquiv.apply_symm_apply, euclideanTwoProdEquiv_apply]
  simp

/-- **The Fourier transform in the plane as an iterated one-dimensional transform**:
`𝓕[f](y) = (1/√(2π)) ∫ e^{−ix₁y₁} (1/√(2π)) ∫ e^{−ix₂y₂} f(x) dx₂ dx₁` for integrable `f`. -/
theorem unitaryFourierIntegral_eq_iterated {f : E2 → H} (hf : Integrable f) (y : E2) :
    unitaryFourierIntegral f y = (√(2 * π))⁻¹ • ∫ x₁ : ℝ, Complex.exp (-(Complex.I * (x₁ * y 0))) •
      ((√(2 * π))⁻¹ • ∫ x₂ : ℝ, Complex.exp (-(Complex.I * (x₂ * y 1))) • f !₂[x₁, x₂]) := by
  set G : E2 → H := fun x => Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x
  have hG : Integrable G := integrable_cexp_inner_smul hf y
  have hm := measurePreserving_euclideanTwoProdEquiv.symm
  have hG' : Integrable (fun p : ℝ × ℝ => G (euclideanTwoProdEquiv.symm p))
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hm.integrable_comp_emb euclideanTwoProdEquiv.symm.measurableEmbedding).2 hG
  have hfr : ((2 * π) ^ (-(finrank ℝ E2 : ℝ) / 2) : ℝ) = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ := by
    rw [finrank_euclideanSpace_fin, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    norm_num [Real.rpow_neg_one]
  rw [unitaryFourierIntegral]
  change ((2 * π) ^ (-(finrank ℝ E2 : ℝ) / 2) : ℝ) • ∫ x, G x = _
  rw [← hm.integral_comp' G, Measure.volume_eq_prod, integral_prod _ hG', hfr, mul_smul,
    ← integral_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [G, euclideanTwoProdEquiv_symm_apply]
  rw [show Complex.exp (-(Complex.I * ((a : ℂ) * (y 0 : ℂ)))) • ((√(2 * π))⁻¹ •
      ∫ b : ℝ, Complex.exp (-(Complex.I * ((b : ℂ) * (y 1 : ℂ)))) • f !₂[a, b]) =
      (√(2 * π))⁻¹ • ∫ b : ℝ, Complex.exp (-(Complex.I * ((a : ℂ) * (y 0 : ℂ)))) •
        (Complex.exp (-(Complex.I * ((b : ℂ) * (y 1 : ℂ)))) • f !₂[a, b]) by
    rw [smul_comm, integral_smul]]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only [smul_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    star_trivial]
  congr 1
  rw [← Complex.exp_add, mul_comm]
  congr 1
  simp
  ring

end Iterated

end ClassicalAnalysis

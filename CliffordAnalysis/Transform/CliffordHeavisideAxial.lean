/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordBesselParseval
public import CliffordAnalysis.Transform.CliffordMorletWavelet

/-!
# `ℂ_m`-valued functions of axial type in the Clifford–Heaviside basis

For `x = rω ∈ ℝᵐ ∖ {0}` the Clifford–Heaviside functions `P^±(x) = ½(1 ± iω)` (`heavisidePos`,
`heavisideNeg`, the symbols `heavisideC` of `Transform/CliffordBesselCWT.lean` at `ω`) satisfy
`P⁺ + P⁻ = 1`, `P⁺P⁻ = P⁻P⁺ = 0`, `(P^±)² = P^±` and `x P⁺ = −ir P⁺`, `x P⁻ = ir P⁻`.  So the values
`u P⁺ + v P⁻`, `u, v ∈ ℂ` (`axialC u v x`), form a commutative algebra on which the product is
componentwise (`axialC_mul`), the vector `x` is `axialC (−ir) (ir)` (`cliffordVecCL_eq_axialC`), a complex
polynomial `p` in the vector variable is `axialC (p(−ir)) (p(ir))` (`clPolyEval_eq_axialC`), and the
conjugation `λ ↦ λ̄` is `axialC ū v̄` (`cliffordDagger_axialC`).

The Dirac operator `∂ = ∑ⱼ eⱼ ∂ⱼ` of a `ℂ_m`-valued function (`diracC`) acts on a function of axial
type `u(|x|) P⁺ + v(|x|) P⁻` as

`∂(u P⁺ + v P⁻) = −i(u′ + c(u − v)/r) P⁺ + i(v′ − c(u − v)/r) P⁻`,  `c = (m − 1)/2`

(`diracC_axialC`), the operator whose iterates `ClassicalAnalysis/SpecialFunctions/AxialLaguerre.lean`
computes.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Polynomial Complex Filter Topology
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

variable (m) in
/-- **The Clifford–Heaviside function** `P⁺(x) = ½(1 + iω)`, `ω = x/|x|`. -/
def heavisidePos (x : E) : V := heavisideC m 1 (‖x‖⁻¹ • x)

variable (m) in
/-- **The Clifford–Heaviside function** `P⁻(x) = ½(1 − iω)`, `ω = x/|x|`. -/
def heavisideNeg (x : E) : V := heavisideC m (-1) (‖x‖⁻¹ • x)

variable (m) in
/-- **The axial value** `u P⁺(x) + v P⁻(x)`. -/
def axialC (u v : ℂ) (x : E) : V := u • heavisidePos m x + v • heavisideNeg m x

theorem cliffordVecCL_real_smul (c : ℝ) (x : E) : cliffordVecCL m (c • x) = (c : ℂ) • cliffordVecCL m x := by
  rw [map_smul, Complex.coe_smul]

/-- `P^±` in the basis `1, x`: `P^±(x) = ½ · 1 ± (i/(2r)) x`. -/
theorem heavisidePos_eq (x : E) :
    heavisidePos m x = (1 / 2 : ℂ) • cliffordC m 1 + (I / (2 * ‖x‖) : ℂ) • cliffordVecCL m x := by
  rw [heavisidePos, heavisideC, ← cliffordVecCL_apply, cliffordVecCL_real_smul]
  push_cast
  module

theorem heavisideNeg_eq (x : E) :
    heavisideNeg m x = (1 / 2 : ℂ) • cliffordC m 1 + (-I / (2 * ‖x‖) : ℂ) • cliffordVecCL m x := by
  rw [heavisideNeg, heavisideC, ← cliffordVecCL_apply, cliffordVecCL_real_smul]
  push_cast
  module

/-- `u P⁺ + v P⁻ = ½(u + v) · 1 + (i(u − v)/(2r)) x`. -/
theorem axialC_eq (u v : ℂ) (x : E) :
    axialC m u v x = ((u + v) / 2) • cliffordC m 1 + (I * (u - v) / (2 * ‖x‖)) • cliffordVecCL m x := by
  rw [axialC, heavisidePos_eq, heavisideNeg_eq]
  module

theorem cliffordVecCL_mul_self (x : E) :
    cliffordCoordMul (cliffordVecCL m x) (cliffordVecCL m x) = (-(‖x‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
  rw [cliffordVecCL_apply, cliffordCoordMul_cliffordC, euclideanVec_mul_self, Algebra.algebraMap_eq_smul_one, map_smul,
    ← Complex.coe_smul, Complex.ofReal_neg]

/-- The product in the basis `1, x`. -/
theorem cliffordCoordMul_smul_one_add_smul_cliffordVecCL (a b c d : ℂ) (x : E) :
    cliffordCoordMul (a • cliffordC m 1 + b • cliffordVecCL m x) (c • cliffordC m 1 + d • cliffordVecCL m x) =
      (a * c - (‖x‖ ^ 2 : ℝ) * (b * d)) • cliffordC m 1 + (a * d + b * c) • cliffordVecCL m x := by
  simp only [cliffordCoordMul_add_left, cliffordCoordMul_add_right, cliffordCoordMul_smul_left,
    cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_one_left, cliffordCoordMul_cliffordC_one_right,
    cliffordVecCL_mul_self, smul_smul]
  module

/-- **The product of axial values is componentwise**: `(uP⁺ + vP⁻)(u′P⁺ + v′P⁻) = uu′P⁺ + vv′P⁻`,
`x ≠ 0`. -/
theorem axialC_mul {x : E} (hx : x ≠ 0) (u v u' v' : ℂ) :
    cliffordCoordMul (axialC m u v x) (axialC m u' v' x) = axialC m (u * u') (v * v') x := by
  have hr : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  rw [axialC_eq, axialC_eq, axialC_eq, cliffordCoordMul_smul_one_add_smul_cliffordVecCL]
  have hI := Complex.I_sq
  congr 2
  · push_cast
    field_simp
    linear_combination (-(u - v) * (u' - v')) * hI
  · field_simp
    ring

theorem axialC_add (u v u' v' : ℂ) (x : E) :
    axialC m u v x + axialC m u' v' x = axialC m (u + u') (v + v') x := by
  simp only [axialC, add_smul]; abel

theorem axialC_smul (c u v : ℂ) (x : E) : c • axialC m u v x = axialC m (c * u) (c * v) x := by
  simp only [axialC, smul_add, smul_smul]

theorem axialC_sub (u v u' v' : ℂ) (x : E) :
    axialC m u v x - axialC m u' v' x = axialC m (u - u') (v - v') x := by
  simp only [axialC, sub_smul]; abel

theorem axialC_zero (x : E) : axialC m 0 0 x = 0 := by simp [axialC]

/-- `1 = P⁺ + P⁻`. -/
theorem axialC_one (x : E) : axialC m 1 1 x = cliffordC m 1 := by
  rw [axialC, one_smul, one_smul, heavisidePos, heavisideNeg, heavisideC_add]

theorem heavisidePos_eq_axialC (x : E) : heavisidePos m x = axialC m 1 0 x := by simp [axialC]

theorem heavisideNeg_eq_axialC (x : E) : heavisideNeg m x = axialC m 0 1 x := by simp [axialC]

/-- **`x = −ir P⁺ + ir P⁻`**, `x ≠ 0`. -/
theorem cliffordVecCL_eq_axialC {x : E} (hx : x ≠ 0) :
    cliffordVecCL m x = axialC m (-I * ‖x‖) (I * ‖x‖) x := by
  have hr : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  rw [axialC_eq]
  have e1 : (-I * ‖x‖ + I * ‖x‖) / 2 = 0 := by ring
  have e2 : I * (-I * ‖x‖ - I * ‖x‖) / (2 * ‖x‖) = 1 := by
    field_simp; linear_combination (-2 : ℂ) * Complex.I_sq
  rw [e1, e2, zero_smul, zero_add, one_smul]

/-- **The Clifford–Heaviside relations** [BDeSS04, §2]: `P⁺ + P⁻ = 1`, `P⁺P⁻ = P⁻P⁺ = 0`,
`(P⁺)² = P⁺`, `(P⁻)² = P⁻`, `x ≠ 0`. -/
theorem heaviside_relations {x : E} (hx : x ≠ 0) :
    heavisidePos m x + heavisideNeg m x = cliffordC m 1 ∧
      cliffordCoordMul (heavisidePos m x) (heavisideNeg m x) = 0 ∧
      cliffordCoordMul (heavisideNeg m x) (heavisidePos m x) = 0 ∧
      cliffordCoordMul (heavisidePos m x) (heavisidePos m x) = heavisidePos m x ∧
      cliffordCoordMul (heavisideNeg m x) (heavisideNeg m x) = heavisideNeg m x := by
  simp only [heavisidePos_eq_axialC, heavisideNeg_eq_axialC, axialC_mul hx, axialC_add, mul_one,
    mul_zero, axialC_zero, add_zero, zero_add, axialC_one, and_self]

/-! ## The conjugation -/

/-- **The conjugate of an axial value**: `(uP⁺ + vP⁻)‾ = ūP⁺ + v̄P⁻`; the `P^±` are self-conjugate. -/
theorem cliffordDagger_axialC (u v : ℂ) (x : E) :
    cliffordDagger m (axialC m u v x) = axialC m (starRingEnd ℂ u) (starRingEnd ℂ v) x := by
  rw [axialC_eq, axialC_eq, map_add, cliffordDagger_smul, cliffordDagger_smul, cliffordDagger_cliffordVecCL,
    cliffordDagger_cliffordC_one, smul_neg, ← neg_smul]
  congr 2
  · simp only [map_div₀, map_add, map_ofNat]
  · simp only [map_div₀, map_mul, Complex.conj_I, map_sub, map_ofNat, Complex.conj_ofReal]
    ring

/-! ## Polynomials in the vector variable -/

variable (m) in
/-- The powers `xʲ` of the vector variable in `ℂ_m`. -/
def vecPowC (x : E) : ℕ → V
  | 0 => cliffordC m 1
  | j + 1 => cliffordCoordMul (cliffordVecCL m x) (vecPowC x j)

variable (m) in
/-- **A complex polynomial in the vector variable**, `p(x) = ∑ⱼ pⱼ xʲ ∈ ℂ_m`. -/
def clPolyEval (p : ℂ[X]) (x : E) : V := p.sum fun j a => a • vecPowC m x j

theorem axialC_sum {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (x : E) :
    ∑ i ∈ s, axialC m (f i) (g i) x = axialC m (∑ i ∈ s, f i) (∑ i ∈ s, g i) x := by
  simp only [axialC, Finset.sum_add_distrib, Finset.sum_smul]

/-- `xʲ = (−ir)ʲ P⁺ + (ir)ʲ P⁻`, `x ≠ 0`. -/
theorem vecPowC_eq_axialC {x : E} (hx : x ≠ 0) (j : ℕ) :
    vecPowC m x j = axialC m ((-I * ‖x‖) ^ j) ((I * ‖x‖) ^ j) x := by
  induction j with
  | zero => simp [vecPowC, axialC_one]
  | succ j ih => rw [vecPowC, ih, cliffordVecCL_eq_axialC hx, axialC_mul hx, pow_succ', pow_succ']

/-- **A polynomial in the vector variable is axial**: `p(x) = p(−ir) P⁺ + p(ir) P⁻`, `x ≠ 0`. -/
theorem clPolyEval_eq_axialC (p : ℂ[X]) {x : E} (hx : x ≠ 0) :
    clPolyEval m p x = axialC m (p.eval (-I * ‖x‖)) (p.eval (I * ‖x‖)) x := by
  rw [clPolyEval, Polynomial.sum_def, eval_eq_sum, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    ← axialC_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecPowC_eq_axialC hx, axialC_smul]

/-! ## The Dirac operator -/

variable (m) in
/-- **The Dirac operator** `∂f = ∑ⱼ eⱼ ∂ⱼf` of a `ℂ_m`-valued function, from its Fréchet derivative. -/
def diracC (f : E → V) (x : E) : V :=
  ∑ j : Fin m, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ f x (EuclideanSpace.single j 1))

theorem diracC_neg (f : E → V) (x : E) : diracC m (-f) x = -diracC m f x := by
  simp [diracC, fderiv_neg]

theorem diracC_congr {f g : E → V} {x : E} (h : f =ᶠ[𝓝 x] g) : diracC m f x = diracC m g x := by
  rw [diracC, diracC, h.fderiv_eq]

variable (m) in
/-- The axial function `u(|y|) P⁺(y) + v(|y|) P⁻(y)`. -/
def axialFunC (u v : ℝ → ℂ) (y : E) : V := axialC m (u ‖y‖) (v ‖y‖) y

/-- The derivative of `|y|` off the origin. -/
theorem hasFDerivAt_norm_euclidean {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h := (Real.hasDerivAt_sqrt hx2).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have e : (fun y : E => √(‖y‖ ^ 2)) = fun y => ‖y‖ := funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [Function.comp_def, e] at h
  convert h using 1
  rw [Real.sqrt_sq (norm_nonneg x)]
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp
  rw [two_smul]; ring

theorem cliffordVecCL_eq_sum (x : E) : cliffordVecCL m x = ∑ j : Fin m, (x j : ℂ) • cliffordC m (euclideanCliffordGenerator j) := by
  rw [cliffordVecCL_apply, ← sum_smul_euclideanVec_single x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, euclideanVec_single, Complex.coe_smul]

/-- **The derivative of an axial function**: for `x ≠ 0`, `r = |x|`, and `u`, `v` differentiable at
`r`, `∂_w(u P⁺ + v P⁻)(x) = (⟨x, w⟩/r) a′ + b w + (⟨x, w⟩/r) b′ x` with `a = (u + v)/2`,
`b = i(u − v)/(2r)`. -/
theorem fderiv_axialFunC_apply {u v : ℝ → ℂ} {x : E} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u ‖x‖)
    (hv : DifferentiableAt ℝ v ‖x‖) (w : E) :
    fderiv ℝ (axialFunC m u v) x w =
      ((⟪x, w⟫ / ‖x‖ : ℝ) * ((deriv u ‖x‖ + deriv v ‖x‖) / 2)) • cliffordC m 1 +
        (I * (u ‖x‖ - v ‖x‖) / (2 * ‖x‖)) • cliffordVecCL m w +
        ((⟪x, w⟫ / ‖x‖ : ℝ) * (I * (deriv u ‖x‖ - deriv v ‖x‖) / (2 * ‖x‖) -
          I * (u ‖x‖ - v ‖x‖) / (2 * ‖x‖ ^ 2))) • cliffordVecCL m x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hrC : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set a : ℝ → ℂ := fun t => (u t + v t) / 2 with ha
  set b : ℝ → ℂ := fun t => I * (u t - v t) / (2 * t) with hb
  have hfun : axialFunC m u v = fun y => a ‖y‖ • cliffordC m 1 + b ‖y‖ • cliffordVecCL m y := by
    funext y; rw [axialFunC, axialC_eq]
  have hN := hasFDerivAt_norm_euclidean hx
  have hda : HasDerivAt a ((deriv u ‖x‖ + deriv v ‖x‖) / 2) ‖x‖ :=
    (hu.hasDerivAt.add hv.hasDerivAt).div_const 2
  have hdb : HasDerivAt b (I * (deriv u ‖x‖ - deriv v ‖x‖) / (2 * ‖x‖) -
      I * (u ‖x‖ - v ‖x‖) / (2 * ‖x‖ ^ 2)) ‖x‖ := by
    have h1 := ((hu.hasDerivAt.sub hv.hasDerivAt).const_mul I)
    have h2 : HasDerivAt (fun t : ℝ => ((2 * t : ℝ) : ℂ)) 2 ‖x‖ := by
      simpa using ((hasDerivAt_id ‖x‖).const_mul (2 : ℝ)).ofReal_comp
    have h3 := h1.div h2 (by push_cast; exact mul_ne_zero two_ne_zero hrC)
    convert h3 using 1
    · funext t; simp [hb]
    · rw [Pi.sub_apply]; push_cast; field_simp
  have hF := ((hda.hasFDerivAt.comp x hN).smul_const (cliffordC m 1)).add
    ((hdb.hasFDerivAt.comp x hN).smul (cliffordVecCL m).hasFDerivAt)
  have key : fderiv ℝ (fun y => a ‖y‖ • cliffordC m 1 + b ‖y‖ • cliffordVecCL m y) x = _ := hF.fderiv
  rw [hfun, key]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply]
  simp only [← Complex.coe_smul]
  rw [add_assoc]
  congr 2
  · push_cast; ring
  · congr 1; push_cast; ring

/-- **The Dirac operator on axial functions**: for `x ≠ 0` and `u`, `v` differentiable at `r = |x|`,
`∂(u P⁺ + v P⁻)(x) = −i(u′ + c(u − v)/r) P⁺ + i(v′ − c(u − v)/r) P⁻`, `c = (m − 1)/2`. -/
theorem diracC_axialFunC {u v : ℝ → ℂ} {x : E} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u ‖x‖)
    (hv : DifferentiableAt ℝ v ‖x‖) :
    diracC m (axialFunC m u v) x =
      axialC m (-I * (deriv u ‖x‖ + ((m : ℂ) - 1) / 2 * (u ‖x‖ - v ‖x‖) / ‖x‖))
        (I * (deriv v ‖x‖ - ((m : ℂ) - 1) / 2 * (u ‖x‖ - v ‖x‖) / ‖x‖)) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hrC : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set a : ℝ → ℂ := fun t => (u t + v t) / 2 with ha
  set b : ℝ → ℂ := fun t => I * (u t - v t) / (2 * t) with hb
  have hfun : axialFunC m u v = fun y => a ‖y‖ • cliffordC m 1 + b ‖y‖ • cliffordVecCL m y := by
    funext y; rw [axialFunC, axialC_eq]
  have hN := hasFDerivAt_norm_euclidean hx
  have hda : HasDerivAt a ((deriv u ‖x‖ + deriv v ‖x‖) / 2) ‖x‖ :=
    (hu.hasDerivAt.add hv.hasDerivAt).div_const 2
  have hdb : HasDerivAt b (I * (deriv u ‖x‖ - deriv v ‖x‖) / (2 * ‖x‖) -
      I * (u ‖x‖ - v ‖x‖) / (2 * ‖x‖ ^ 2)) ‖x‖ := by
    have h1 := ((hu.hasDerivAt.sub hv.hasDerivAt).const_mul I)
    have h2 : HasDerivAt (fun t : ℝ => ((2 * t : ℝ) : ℂ)) 2 ‖x‖ := by
      simpa using ((hasDerivAt_id ‖x‖).const_mul (2 : ℝ)).ofReal_comp
    have h3 := h1.div h2 (by push_cast; exact mul_ne_zero two_ne_zero hrC)
    convert h3 using 1
    · funext t; simp [hb]
    · rw [Pi.sub_apply]; push_cast; field_simp
  have hF := ((hda.hasFDerivAt.comp x hN).smul_const (cliffordC m 1)).add
    ((hdb.hasFDerivAt.comp x hN).smul (cliffordVecCL m).hasFDerivAt)
  have key : fderiv ℝ (fun y => a ‖y‖ • cliffordC m 1 + b ‖y‖ • cliffordVecCL m y) x = _ := hF.fderiv
  rw [diracC, hfun, key]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    map_add, map_smul, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, Function.comp_apply, cliffordVecCL_single,
    cliffordMulC_cliffordC, mul_one, euclideanCliffordGenerator_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  set A' : ℂ := (deriv u ‖x‖ + deriv v ‖x‖) / 2
  set B' : ℂ := I * (deriv u ‖x‖ - deriv v ‖x‖) / (2 * ‖x‖) - I * (u ‖x‖ - v ‖x‖) / (2 * ‖x‖ ^ 2)
  have h1 : ∑ j : Fin m, (‖x‖⁻¹ * x j) • A' • cliffordC m (euclideanCliffordGenerator j) =
      (A' / ‖x‖) • cliffordVecCL m x := by
    rw [cliffordVecCL_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← Complex.coe_smul, smul_smul]
    congr 1; push_cast; ring
  have h2 : ∑ j : Fin m, b ‖x‖ • cliffordC m (-1 : EuclideanCliffordAlgebra m) =
      (-(m : ℂ) * b ‖x‖) • cliffordC m 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_neg, smul_neg, ← neg_smul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; ring
  have h3 : ∑ j : Fin m, (‖x‖⁻¹ * x j) • B' • cliffordMulC (euclideanCliffordGenerator j) (cliffordVecCL m x) =
      (-(‖x‖ : ℂ) * B') • cliffordC m 1 := by
    have e : ∀ j : Fin m, (‖x‖⁻¹ * x j) • B' • cliffordMulC (euclideanCliffordGenerator j) (cliffordVecCL m x) =
        (B' / ‖x‖) • cliffordCoordMul ((x j : ℂ) • cliffordC m (euclideanCliffordGenerator j)) (cliffordVecCL m x) := by
      intro j
      rw [cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left, smul_smul, ← Complex.coe_smul,
        smul_smul]
      congr 1; push_cast; ring
    simp_rw [e]
    rw [← Finset.smul_sum, ← cliffordCoordMul_sum_left, ← cliffordVecCL_eq_sum, cliffordVecCL_mul_self, smul_smul]
    congr 1
    push_cast
    field_simp
  simp only [smul_assoc]
  rw [h1, h2, h3, axialC_eq]
  have e : (A' / ‖x‖) • cliffordVecCL m x + ((-(m : ℂ) * b ‖x‖) • cliffordC m 1 + (-(‖x‖ : ℂ) * B') • cliffordC m 1) =
      (-(m : ℂ) * b ‖x‖ + -(‖x‖ : ℂ) * B') • cliffordC m 1 + (A' / ‖x‖) • cliffordVecCL m x := by
    rw [add_smul]; abel
  rw [e]
  congr 2
  · simp only [hb, B']
    field_simp
    ring
  · simp only [A']
    field_simp
    linear_combination (2 * (deriv u ‖x‖ + deriv v ‖x‖)) * ‖x‖ * Complex.I_sq

/-! ## Norms and integrals -/

/-- The axial function in the basis `1, x`. -/
theorem axialFunC_eq (f g : ℝ → ℂ) (x : E) :
    axialFunC m f g x = ((f ‖x‖ + g ‖x‖) / 2) • cliffordC m 1 +
      (I * (f ‖x‖ - g ‖x‖) / 2) • (((‖x‖⁻¹ : ℝ) : ℂ) • cliffordVecCL m x) := by
  rw [axialFunC, axialC_eq, smul_smul]
  congr 2
  push_cast
  ring

/-- The two parts of an axial function, `½(f + g)(|x|)` and `(i/2)(f − g)(|x|) ω`, are integrable when
`r^{m−1} f`, `r^{m−1} g` are integrable on `(0, ∞)`. -/
theorem integrable_axialFunC_parts (hm : 0 < m) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r : ℝ => r ^ (m - 1) • f r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ => r ^ (m - 1) • g r) (Ioi 0)) :
    Integrable (fun x : E => ((f ‖x‖ + g ‖x‖) / 2) • cliffordC m 1) ∧
      Integrable (fun x : E => (I * (f ‖x‖ - g ‖x‖) / 2) • (((‖x‖⁻¹ : ℝ) : ℂ) • cliffordVecCL m x)) := by
  have hdim : Module.finrank ℝ E = m := finrank_euclideanSpace_fin
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hφ : Integrable (fun x : E => (fun r => (f r + g r) / 2) ‖x‖) := by
    refine (integrable_fun_norm_addHaar (μ := (volume : Measure E)) (f := fun r => (f r + g r) / 2)).2 ?_
    rw [hdim]
    refine IntegrableOn.congr_fun ((hf.add hg).const_mul (1 / 2 : ℂ)) (fun r _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, real_smul]
    ring
  have hψ : Integrable (fun x : E => (fun r => I * (f r - g r) / 2) ‖x‖) := by
    refine (integrable_fun_norm_addHaar (μ := (volume : Measure E)) (f := fun r => I * (f r - g r) / 2)).2 ?_
    rw [hdim]
    refine IntegrableOn.congr_fun ((hf.sub hg).const_mul (I / 2)) (fun r _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, Complex.real_smul]; ring
  have hω : AEStronglyMeasurable (fun x : E => ((‖x‖⁻¹ : ℝ) : ℂ) • cliffordVecCL m x) := by
    exact ((Complex.measurable_ofReal.comp measurable_norm.inv).smul (cliffordVecCL m).continuous.measurable).aestronglyMeasurable
  have hωle : ∀ x : E, ‖((‖x‖⁻¹ : ℝ) : ℂ) • cliffordVecCL m x‖ ≤ 1 := fun x => by
    rw [norm_smul, norm_cliffordVecCL, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hvec : Integrable (fun x : E => (I * (f ‖x‖ - g ‖x‖) / 2) • (((‖x‖⁻¹ : ℝ) : ℂ) • cliffordVecCL m x)) := by
    exact hψ.smul_of_top_left (memLp_top_of_bound hω 1 (Filter.Eventually.of_forall hωle))
  exact ⟨hφ.smul_const _, hvec⟩

/-- **An axial function is integrable** when `r^{m−1} f`, `r^{m−1} g` are integrable on `(0, ∞)`. -/
theorem integrable_axialFunC (hm : 0 < m) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r : ℝ => r ^ (m - 1) • f r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ => r ^ (m - 1) • g r) (Ioi 0)) :
    Integrable (axialFunC m f g) := by
  obtain ⟨h1, h2⟩ := integrable_axialFunC_parts hm hf hg
  exact (h1.add h2).congr (Filter.Eventually.of_forall fun x => (axialFunC_eq f g x).symm)

/-- **The integral of an axial function** over `ℝᵐ`: for `r^{m−1} f`, `r^{m−1} g` integrable on `(0, ∞)`,
`∫ (f(|x|) P⁺ + g(|x|) P⁻) dx = (A_m/2) ∫₀^∞ r^{m−1}(f + g) dr`, `A_m = σ(S^{m−1})`; the vector part
`(i/2)(f − g) ω` is odd and integrates to `0`. -/
theorem integral_axialFunC (hm : 0 < m) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r : ℝ => r ^ (m - 1) • f r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ => r ^ (m - 1) • g r) (Ioi 0)) :
    ∫ x : E, axialFunC m f g x =
      (((sphereMeasure m).real univ / 2 : ℝ) * ∫ r in Ioi (0 : ℝ), (r ^ (m - 1) : ℝ) * (f r + g r)) •
        cliffordC m 1 := by
  have hdim : Module.finrank ℝ E = m := finrank_euclideanSpace_fin
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨hφ, hvec⟩ := integrable_axialFunC_parts hm hf hg
  have hodd : ∫ x : E, (I * (f ‖x‖ - g ‖x‖) / 2) • (((‖x‖⁻¹ : ℝ) : ℂ) • cliffordVecCL m x) = 0 := by
    have h := integral_neg_eq_self (fun x : E => (I * (f ‖x‖ - g ‖x‖) / 2) • (((‖x‖⁻¹ : ℝ) : ℂ) • cliffordVecCL m x))
      (volume : Measure E)
    simp only [norm_neg, map_neg, smul_neg, integral_neg] at h
    have h2 : (2 : ℂ) • ∫ x : E, (I * (f ‖x‖ - g ‖x‖) / 2) • (((‖x‖⁻¹ : ℝ) : ℂ) • cliffordVecCL m x) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h]; rw [neg_add_cancel]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  simp_rw [axialFunC_eq]
  rw [integral_add hφ hvec, hodd, add_zero, integral_smul_const,
    integral_fun_norm_addHaar (μ := (volume : Measure E)) (fun r => (f r + g r) / 2), hdim]
  -- `integral_fun_norm_addHaar` reads the integrand as `(fun r => (f r + g r) / 2) ‖x‖`
  have hS : (sphereMeasure m).real univ = m * volume.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def, sphereMeasure_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def]
  congr 1
  rw [hS, nsmul_eq_mul, Complex.real_smul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [Complex.real_smul]
  push_cast
  ring

theorem norm_heavisidePos_le (x : E) : ‖heavisidePos m x‖ ≤ 1 := by
  rw [heavisidePos_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_cliffordC_one, norm_cliffordVecCL]
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [norm_div, norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, norm_one]
    field_simp
    norm_num

theorem norm_heavisideNeg_le (x : E) : ‖heavisideNeg m x‖ ≤ 1 := by
  rw [heavisideNeg_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_cliffordC_one, norm_cliffordVecCL]
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [norm_div, norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, norm_one]
    field_simp
    norm_num

theorem norm_axialC_le (u v : ℂ) (x : E) : ‖axialC m u v x‖ ≤ ‖u‖ + ‖v‖ := by
  rw [axialC]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
  · exact mul_le_of_le_one_right (norm_nonneg _) (norm_heavisidePos_le x)
  · exact mul_le_of_le_one_right (norm_nonneg _) (norm_heavisideNeg_le x)

/-- The derivative of an axial function is bounded by `|w|(|u′| + |v′| + (|u| + |v|)/r)`. -/
theorem norm_fderiv_axialFunC_le {u v : ℝ → ℂ} {x : E} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u ‖x‖)
    (hv : DifferentiableAt ℝ v ‖x‖) (w : E) :
    ‖fderiv ℝ (axialFunC m u v) x w‖ ≤
      ‖w‖ * (‖deriv u ‖x‖‖ + ‖deriv v ‖x‖‖ + (‖u ‖x‖‖ + ‖v ‖x‖‖) / ‖x‖) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [fderiv_axialFunC_apply hx hu hv]
  have hin : |⟪x, w⟫ / ‖x‖| ≤ ‖w‖ := by
    rw [abs_div, abs_norm, div_le_iff₀ hr, mul_comm]; exact abs_real_inner_le_norm x w
  set U := ‖u ‖x‖‖; set V' := ‖v ‖x‖‖; set U' := ‖deriv u ‖x‖‖; set W' := ‖deriv v ‖x‖‖
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, norm_cliffordC_one, norm_cliffordVecCL, norm_cliffordVecCL, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have e1 : ‖(deriv u ‖x‖ + deriv v ‖x‖) / 2‖ ≤ (U' + W') / 2 := by
    rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
  have e2 : ‖I * (u ‖x‖ - v ‖x‖) / (2 * ‖x‖)‖ ≤ (U + V') / (2 * ‖x‖) := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    gcongr; exact norm_sub_le _ _
  have e3 : ‖I * (deriv u ‖x‖ - deriv v ‖x‖) / (2 * ‖x‖) - I * (u ‖x‖ - v ‖x‖) / (2 * ‖x‖ ^ 2)‖ ≤
      (U' + W') / (2 * ‖x‖) + (U + V') / (2 * ‖x‖ ^ 2) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
      gcongr; exact norm_sub_le _ _
    · rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_ofNat, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      gcongr; exact norm_sub_le _ _
  have hw := norm_nonneg w
  calc |⟪x, w⟫ / ‖x‖| * ‖(deriv u ‖x‖ + deriv v ‖x‖) / 2‖ * 1 +
        ‖I * (u ‖x‖ - v ‖x‖) / (2 * ‖x‖)‖ * ‖w‖ +
        |⟪x, w⟫ / ‖x‖| * ‖I * (deriv u ‖x‖ - deriv v ‖x‖) / (2 * ‖x‖) -
          I * (u ‖x‖ - v ‖x‖) / (2 * ‖x‖ ^ 2)‖ * ‖x‖
      ≤ ‖w‖ * ((U' + W') / 2) * 1 + (U + V') / (2 * ‖x‖) * ‖w‖ +
        ‖w‖ * ((U' + W') / (2 * ‖x‖) + (U + V') / (2 * ‖x‖ ^ 2)) * ‖x‖ := by gcongr
    _ = ‖w‖ * (U' + W' + (U + V') / ‖x‖) := by field_simp; ring

end CliffordAnalysis

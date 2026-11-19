/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordFourierTransform
public import CliffordAnalysis.Smooth.ComplexCliffordProduct
public import CliffordAnalysis.Euclidean.VectorAlgebraThree
public import ClassicalAnalysis.Fourier.PlaneRotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The two-dimensional Clifford–Fourier transform: the kernel

[BDeSS06, §§3–4].  In the plane, with `e₁₂ = e₁e₂` (`bivector12`, `e₁₂² = −1`) and
`P^± = ½(1 ± i e₁₂)` (`idemPlus`, `idemMinus`):

* `cliffordCoordMul_idemPlus_planeE` and siblings — **[BDeSS06, Lemma 4.1]**: `P^±` are
  self-adjoint orthogonal idempotents with `P^+ + P^− = 1` and `P^± e₁₂ = ∓i P^±`;
* `planeExp t = cos t + e₁₂ sin t`, the exponential `exp(t e₁₂)` (`hasSum_planeExp`), and
  `wedge12 y x = y₁x₂ − y₂x₁`, so that `y ∧ x = wedge12 y x · e₁₂`;
  `idemPlus_planeExp` — **[BDeSS06, Lemma 4.3]**: `P^+ e^{−it} = P^+ exp(t e₁₂)`,
  `P^− e^{it} = P^− exp(t e₁₂)`;
* `schwartzDiracWeyl_two_gamma_apply` — in the plane **`Γ = −e₁₂ L₁₂`**;
  `apply_rotationPlane_of_gamma_eq` — an eigenfunction `Γφ = cφ` rotates as
  `φ(R_θ y) = exp(cθ e₁₂) φ(y)`;
* `cliffordSpectralExp_gamma_two` — **`exp(−itΓ) = P^+ R_t + P^− R_{−t}` on `L²(ℝ²; ℂ₂)`**, the
  rotations `R_{±t}` of `ClassicalAnalysis/Fourier/PlaneRotation.lean`, checked on the Clifford–Hermite
  functions, eigenfunctions of `Γ`;
* `planeCliffordFourierL2` — **the two-dimensional Clifford–Fourier transform**
  `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ)) = exp(∓iπ/2 Γ) 𝓕` of [BDeSS06], `σ = ±1`
  (`planeCliffordFourierL2_eq_comp`); `planeCliffordFourierL2_one`, `planeCliffordFourierL2_neg_one`
  — it is `∓i` times [BDeSS05b]'s `exp(∓iπ/2 (Γ − m/2)) 𝓕`;
* `planeCliffordFourier` — **the integral transform with the kernel `exp(σ (y ∧ x))`**,
  `(1/2π) ∫ exp(σ y ∧ x) f(x) dx`; `planeCliffordFourier_eq_fourier` — **[BDeSS06, (4)–(5)]**:
  `𝓕_σ[f](y) = P^+ 𝓕[f](σ e₁₂ y) + P^− 𝓕[f](−σ e₁₂ y)` for integrable `f`;
* `planeCliffordFourierSchwartz` — the transform on `𝓢(ℝ²; ℂ₂)`, equal to the integral
  (`planeCliffordFourierSchwartz_apply`) and to the `L²` operator (`planeCliffordFourierL2_toLp`):
  **the kernel of the `L²` operator of [BDeSS05b] is `exp(±(y ∧ x))`**;
* `not_forall_cliffordDagger_planeCliffordFourier` — `(𝓕_{𝓗^±}[f])† ≠ 𝓕_{𝓗^∓}[f†]` for
  `f = e₁ 1_{[0,1]²}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Real Filter Topology LineDeriv Module
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₂" => CliffordCoordVec 2

/-! ## `e₁₂` and `P^±` -/

/-- **The bivector `e₁₂ = e₁e₂`** of `ℝ_{0,2}`. -/
def bivector12 : EuclideanCliffordAlgebra 2 :=
  euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1

theorem gen_one_mul_gen_zero_eq_neg_bivector12 :
    euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0 = -bivector12 := by
  have h := euclideanCliffordGenerator_anticommute (n := 2) (i := 0) (j := 1) (by decide)
  rw [bivector12]
  exact (neg_eq_of_add_eq_zero_right h).symm

/-- `e₁₂² = −1`. -/
theorem bivector12_mul_self : bivector12 * bivector12 = -1 :=
  planeBivector_mul_self

/-- `ē₁₂ = −e₁₂`. -/
theorem cliffordConj_bivector12 : cliffordConj bivector12 = -bivector12 := by
  rw [bivector12, cliffordConj_mul, cliffordConj_generator, cliffordConj_generator, neg_mul_neg,
    gen_one_mul_gen_zero_eq_neg_bivector12, bivector12]

/-- **`E = e₁₂ ·`**, the left multiplication by `e₁₂` on `ℂ₂`. -/
abbrev planeE : ℂ₂ →L[ℂ] ℂ₂ := cliffordMulC bivector12

theorem planeE_planeE (v : ℂ₂) : planeE (planeE v) = -v := by
  rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, bivector12_mul_self, cliffordMulC_neg,
    cliffordMulC_one]
  rfl

/-- **`P^+ = ½(1 + i e₁₂)`**. -/
def idemPlus : ℂ₂ := (2⁻¹ : ℂ) • (cliffordC 2 1 + Complex.I • cliffordC 2 bivector12)

/-- **`P^− = ½(1 − i e₁₂)`**. -/
def idemMinus : ℂ₂ := (2⁻¹ : ℂ) • (cliffordC 2 1 - Complex.I • cliffordC 2 bivector12)

theorem cliffordCoordMul_idemPlus (v : ℂ₂) :
    cliffordCoordMul idemPlus v = (2⁻¹ : ℂ) • (v + Complex.I • planeE v) := by
  rw [idemPlus, cliffordCoordMul_smul_left, cliffordCoordMul_add_left, cliffordCoordMul_smul_left,
    cliffordCoordMul_cliffordC_left, cliffordCoordMul_cliffordC_left, cliffordMulC_one]
  rfl

theorem cliffordCoordMul_idemMinus (v : ℂ₂) :
    cliffordCoordMul idemMinus v = (2⁻¹ : ℂ) • (v - Complex.I • planeE v) := by
  rw [idemMinus, sub_eq_add_neg, ← neg_smul, cliffordCoordMul_smul_left, cliffordCoordMul_add_left,
    cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left, cliffordCoordMul_cliffordC_left,
    cliffordMulC_one, neg_smul, ← sub_eq_add_neg]
  rfl

/-- `P^+ v + P^− v = v`. -/
theorem idemPlus_add_idemMinus (v : ℂ₂) :
    cliffordCoordMul idemPlus v + cliffordCoordMul idemMinus v = v := by
  rw [cliffordCoordMul_idemPlus, cliffordCoordMul_idemMinus]
  module

/-- `P^+ (e₁₂ v) = −i P^+ v`. -/
theorem cliffordCoordMul_idemPlus_planeE (v : ℂ₂) :
    cliffordCoordMul idemPlus (planeE v) = (-Complex.I) • cliffordCoordMul idemPlus v := by
  rw [cliffordCoordMul_idemPlus, cliffordCoordMul_idemPlus, planeE_planeE]
  have : Complex.I • Complex.I • planeE v = -planeE v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  linear_combination (norm := module) (2⁻¹ : ℂ) • this

/-- `P^− (e₁₂ v) = i P^− v`. -/
theorem cliffordCoordMul_idemMinus_planeE (v : ℂ₂) :
    cliffordCoordMul idemMinus (planeE v) = Complex.I • cliffordCoordMul idemMinus v := by
  rw [cliffordCoordMul_idemMinus, cliffordCoordMul_idemMinus, planeE_planeE]
  have : Complex.I • Complex.I • planeE v = -planeE v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  linear_combination (norm := module) (2⁻¹ : ℂ) • this

/-- `e₁₂ P^+ v = P^+ e₁₂ v`. -/
theorem planeE_cliffordCoordMul_idemPlus (v : ℂ₂) :
    planeE (cliffordCoordMul idemPlus v) = cliffordCoordMul idemPlus (planeE v) := by
  rw [cliffordCoordMul_idemPlus, cliffordCoordMul_idemPlus, map_smul, map_add, map_smul]

theorem planeE_cliffordCoordMul_idemMinus (v : ℂ₂) :
    planeE (cliffordCoordMul idemMinus v) = cliffordCoordMul idemMinus (planeE v) := by
  rw [cliffordCoordMul_idemMinus, cliffordCoordMul_idemMinus, map_smul, map_sub, map_smul]

/-! ## The kernel `exp(t e₁₂)` -/

/-- **`exp(t e₁₂) = cos t + e₁₂ sin t`**. -/
def planeExp (t : ℝ) : EuclideanCliffordAlgebra 2 := Real.cos t • 1 + Real.sin t • bivector12

theorem planeExp_add (a b : ℝ) : planeExp (a + b) = planeExp a * planeExp b := by
  simp only [planeExp, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one,
    bivector12_mul_self, Real.cos_add, Real.sin_add, smul_neg]
  module

theorem planeExp_zero : planeExp 0 = 1 := by simp [planeExp]

theorem cliffordConj_planeExp (t : ℝ) : cliffordConj (planeExp t) = planeExp (-t) := by
  simp [planeExp, map_add, map_smul, cliffordConj_one, cliffordConj_bivector12]

theorem planeExp_mul_planeExp_neg (t : ℝ) : planeExp t * planeExp (-t) = 1 := by
  rw [← planeExp_add, add_neg_cancel, planeExp_zero]

theorem planeExp_neg_mul_planeExp (t : ℝ) : planeExp (-t) * planeExp t = 1 := by
  rw [← planeExp_add, neg_add_cancel, planeExp_zero]

/-- `exp(t e₁₂) v = cos t v + sin t e₁₂ v`. -/
theorem cliffordMulC_planeExp (t : ℝ) (v : ℂ₂) :
    cliffordMulC (planeExp t) v = (Real.cos t : ℂ) • v + (Real.sin t : ℂ) • planeE v := by
  rw [planeExp, cliffordMulC_add, cliffordMulC_smul, cliffordMulC_smul, cliffordMulC_one]
  rfl

/-- The kernel `exp(t e₁₂)` acts isometrically. -/
theorem norm_cliffordMulC_planeExp (t : ℝ) (v : ℂ₂) : ‖cliffordMulC (planeExp t) v‖ = ‖v‖ :=
  norm_cliffordMulC_of_conj_mul (by rw [cliffordConj_planeExp, planeExp_neg_mul_planeExp]) v

theorem norm_cliffordMulRightC_planeExp (t : ℝ) (v : ℂ₂) :
    ‖cliffordMulRightC (planeExp t) v‖ = ‖v‖ :=
  norm_cliffordMulRightC_of_mul_conj (by rw [cliffordConj_planeExp, planeExp_mul_planeExp_neg]) v

/-- The kernel `exp(t e₁₂)` as a continuous linear equivalence of `ℂ₂`. -/
def planeExpCLE (t : ℝ) : ℂ₂ ≃L[ℂ] ℂ₂ where
  toLinearMap := (cliffordMulC (planeExp t)).toLinearMap
  invFun := cliffordMulC (planeExp (-t))
  left_inv v := by
    change cliffordMulC _ (cliffordMulC _ v) = v
    rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, planeExp_neg_mul_planeExp,
      cliffordMulC_one]; rfl
  right_inv v := by
    change cliffordMulC _ (cliffordMulC _ v) = v
    rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, planeExp_mul_planeExp_neg,
      cliffordMulC_one]; rfl
  continuous_toFun := (cliffordMulC (planeExp t)).continuous
  continuous_invFun := (cliffordMulC (planeExp (-t))).continuous

@[simp]
theorem planeExpCLE_apply (t : ℝ) (v : ℂ₂) : planeExpCLE t v = cliffordMulC (planeExp t) v := rfl

/-- **[BDeSS06, Lemma 4.3]**: `P^+ exp(t e₁₂) = e^{−it} P^+`. -/
theorem idemPlus_planeExp (t : ℝ) (v : ℂ₂) :
    cliffordCoordMul idemPlus (cliffordMulC (planeExp t) v) =
      Complex.exp (-(Complex.I * t)) • cliffordCoordMul idemPlus v := by
  rw [cliffordMulC_planeExp, cliffordCoordMul_add_right, cliffordCoordMul_smul_right,
    cliffordCoordMul_smul_right, cliffordCoordMul_idemPlus_planeE, smul_smul, ← add_smul]
  congr 1
  rw [show -(Complex.I * t) = (-t : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- **[BDeSS06, Lemma 4.3]**: `P^− exp(t e₁₂) = e^{it} P^−`. -/
theorem idemMinus_planeExp (t : ℝ) (v : ℂ₂) :
    cliffordCoordMul idemMinus (cliffordMulC (planeExp t) v) =
      Complex.exp (Complex.I * t) • cliffordCoordMul idemMinus v := by
  rw [cliffordMulC_planeExp, cliffordCoordMul_add_right, cliffordCoordMul_smul_right,
    cliffordCoordMul_smul_right, cliffordCoordMul_idemMinus_planeE, smul_smul, ← add_smul]
  congr 1
  rw [show Complex.I * t = (t : ℝ) * Complex.I by ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- `exp(t e₁₂) v = e^{−it} P^+ v + e^{it} P^− v`. -/
theorem cliffordMulC_planeExp_eq_idem (t : ℝ) (v : ℂ₂) :
    cliffordMulC (planeExp t) v = Complex.exp (-(Complex.I * t)) • cliffordCoordMul idemPlus v +
      Complex.exp (Complex.I * t) • cliffordCoordMul idemMinus v := by
  rw [← idemPlus_planeExp, ← idemMinus_planeExp, idemPlus_add_idemMinus]

/-! ## `Γ = −e₁₂ L₁₂` and the rotations -/

/-- **In the plane `Γ = −e₁₂ L₁₂`**, `L₁₂ = y₁∂₂ − y₂∂₁` (`angularDerivPlane`). -/
theorem schwartzDiracWeyl_two_gamma_apply (φ : CliffordSchwartz 2) (y : E2) :
    (schwartzDiracWeyl 2).gamma φ y = -planeE (angularDerivPlane (φ : E2 → ℂ₂) y) := by
  have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [DiracWeylSystem.gamma, Fin.sum_univ_two, hI0, hI1, Finset.sum_singleton,
    Finset.sum_empty, add_zero]
  change -((schwartzDiracWeyl 2).G 0 * (schwartzDiracWeyl 2).G 1 *
    ((schwartzDiracWeyl 2).X 0 * (schwartzDiracWeyl 2).D 1 -
      (schwartzDiracWeyl 2).X 1 * (schwartzDiracWeyl 2).D 0)) φ y = _
  simp only [mul_apply_eq_comp, LinearMap.sub_apply]
  change -(schwartzCliffordOp _ (schwartzCliffordOp _ (schwartzCoordOp 0 (schwartzDerivOp 1 φ) -
    schwartzCoordOp 1 (schwartzDerivOp 0 φ)))) y = _
  rw [schwartzCliffordOp_apply, schwartzCliffordOp_apply,
    sub_apply, schwartzCoordOp_apply, schwartzCoordOp_apply, schwartzDerivOp_apply,
    schwartzDerivOp_apply, lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv,
    angularDerivPlane_eq, ← ContinuousLinearMap.comp_apply, cliffordMulC_mul]
  rfl

/-- `L₁₂ φ = c e₁₂ φ` when `Γφ = cφ`. -/
theorem angularDerivPlane_of_gamma_eq {φ : CliffordSchwartz 2} {c : ℝ}
    (h : (schwartzDiracWeyl 2).gamma φ = (c : ℂ) • φ) (y : E2) :
    angularDerivPlane (φ : E2 → ℂ₂) y = (c : ℂ) • planeE (φ y) := by
  have h1 := congrArg (fun ψ : CliffordSchwartz 2 => planeE (ψ y)) h
  simp only [schwartzDiracWeyl_two_gamma_apply, map_neg, planeE_planeE, neg_neg,
    smul_apply, map_smul] at h1
  exact h1

/-- **An eigenfunction of `Γ` rotates**: `Γφ = cφ` gives `φ(R_θ y) = exp(cθ e₁₂) φ(y)`. -/
theorem apply_rotationPlane_of_gamma_eq {φ : CliffordSchwartz 2} {c : ℝ}
    (h : (schwartzDiracWeyl 2).gamma φ = (c : ℂ) • φ) (θ : ℝ) (y : E2) :
    φ (rotationPlane θ y) = cliffordMulC (planeExp (c * θ)) (φ y) := by
  set g : ℝ → ℂ₂ := fun t => φ (rotationPlane t y)
  set E' : ℂ₂ →L[ℝ] ℂ₂ := planeE.restrictScalars ℝ
  have hEE : ∀ w, E' (E' w) = -w := fun w => planeE_planeE w
  have hd : ∀ t, HasDerivAt g (c • E' (g t)) t := fun t => by
    have := hasDerivAt_comp_rotationPlane (φ.differentiable) y t
    rwa [angularDerivPlane_of_gamma_eq h, Complex.coe_smul] at this
  set k : ℝ → ℂ₂ := fun t => Real.cos (c * t) • g t - Real.sin (c * t) • E' (g t)
  have hk : ∀ t, HasDerivAt k 0 t := fun t => by
    have hc : HasDerivAt (fun t => Real.cos (c * t)) (-Real.sin (c * t) * c) t := by
      have := ((hasDerivAt_id t).const_mul c).cos; simpa using this
    have hs : HasDerivAt (fun t => Real.sin (c * t)) (Real.cos (c * t) * c) t := by
      have := ((hasDerivAt_id t).const_mul c).sin; simpa using this
    have hE : HasDerivAt (fun t => E' (g t)) (E' (c • E' (g t))) t :=
      E'.hasFDerivAt.comp_hasDerivAt t (hd t)
    convert (hc.smul (hd t)).sub (hs.smul hE) using 1
    rw [map_smul, hEE]
    module
  have hconst := is_const_of_deriv_eq_zero (fun t => (hk t).differentiableAt)
    (fun t => (hk t).deriv) θ 0
  have hk0 : k 0 = φ y := by simp [k, g]
  have hkθ : k θ = cliffordMulC (planeExp (-(c * θ))) (g θ) := by
    rw [cliffordMulC_planeExp, Real.cos_neg, Real.sin_neg, Complex.coe_smul]
    simp only [k, Complex.ofReal_neg, neg_smul, Complex.coe_smul, sub_eq_add_neg]
    rfl
  rw [hconst, hk0] at hkθ
  rw [hkθ, ← ContinuousLinearMap.comp_apply, cliffordMulC_mul, planeExp_mul_planeExp_neg,
    cliffordMulC_one]
  rfl

/-! ## `exp(−itΓ)` on `L²(ℝ²; ℂ₂)` -/

/-- The left multiplication by `P^±` as a continuous linear map of `ℂ₂`. -/
abbrev idemPlusL : ℂ₂ →L[ℂ] ℂ₂ := cliffordCoordMulL 2 idemPlus

/-- The left multiplication by `P^−`. -/
abbrev idemMinusL : ℂ₂ →L[ℂ] ℂ₂ := cliffordCoordMulL 2 idemMinus

/-- `φ ↦ P^+ φ ∘ R_t + P^− φ ∘ R_{−t}` on `𝓢(ℝ²; ℂ₂)`. -/
def planeRotationSum (t : ℝ) : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2 :=
  (postcompCLM idemPlusL).comp
      (compCLMOfContinuousLinearEquiv ℂ (rotationPlane t).toContinuousLinearEquiv) +
    (postcompCLM idemMinusL).comp
      (compCLMOfContinuousLinearEquiv ℂ (rotationPlane (-t)).toContinuousLinearEquiv)

theorem planeRotationSum_apply (t : ℝ) (φ : CliffordSchwartz 2) (y : E2) :
    planeRotationSum t φ y = cliffordCoordMul idemPlus (φ (rotationPlane t y)) +
      cliffordCoordMul idemMinus (φ (rotationPlane (-t) y)) := rfl

/-- `u ↦ P^+ u ∘ R_t + P^− u ∘ R_{−t}` on `L²(ℝ²; ℂ₂)`. -/
def planeRotationSumL2 (t : ℝ) : ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2 :=
  (idemPlusL.compLpL 2 volume).comp (rotationPlaneL2 ℂ₂ t).toContinuousLinearMap +
    (idemMinusL.compLpL 2 volume).comp (rotationPlaneL2 ℂ₂ (-t)).toContinuousLinearMap

theorem compLpL_toLp (L : ℂ₂ →L[ℂ] ℂ₂) (f : CliffordSchwartz 2) :
    L.compLpL 2 volume (f.toLp 2) = (postcompCLM L f).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) L (f.toLp 2),
    f.coeFn_toLp 2 volume, (postcompCLM L f).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem planeRotationSumL2_toLp (t : ℝ) (φ : CliffordSchwartz 2) :
    planeRotationSumL2 t (φ.toLp 2) = (planeRotationSum t φ).toLp 2 := by
  simp only [planeRotationSumL2, add_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, rotationPlaneL2_toLp, compLpL_toLp,
    planeRotationSum, toLp_two_add]

/-- **`exp(−itΓ) = P^+ R_t + P^− R_{−t}` on `L²(ℝ²; ℂ₂)`**: in the plane the angular Dirac
operator generates the rotations, anticlockwise on `P^+`, clockwise on `P^−`. -/
theorem cliffordSpectralExp_gamma_two (t : ℝ) :
    cliffordSpectralExp two_pos (fun i => cliffordHermiteGammaEigenvalue 2 i.2 i.1) t =
      planeRotationSumL2 t :=
  ext_cliffordHermiteFunctionL2 two_pos fun s k P hP => by
    rw [cliffordSpectralExp_cliffordHermiteFunctionL2 two_pos _ _ hP, cliffordHermiteFunctionL2_apply,
      planeRotationSumL2_toLp, ← toLp_two_smul]
    congr 1
    refine SchwartzMap.ext fun y => ?_
    have hγ := gamma_cliffordHermiteFunction_of_mem hP (s := s)
    rw [planeRotationSum_apply, apply_rotationPlane_of_gamma_eq hγ,
      apply_rotationPlane_of_gamma_eq hγ, idemPlus_planeExp, idemMinus_planeExp, smul_apply]
    have h1 : Complex.exp (Complex.I * ((cliffordHermiteGammaEigenvalue 2 k s * -t : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((cliffordHermiteGammaEigenvalue 2 k s * t : ℝ) : ℂ))) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-(Complex.I * ((t * cliffordHermiteGammaEigenvalue 2 (s, k).2 (s, k).1 :
        ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ((cliffordHermiteGammaEigenvalue 2 k s * t : ℝ) : ℂ))) := by
      congr 2; push_cast; ring
    rw [h1, h2, ← smul_add, idemPlus_add_idemMinus]

/-! ## Lemma 4.1: `P^±` are orthogonal idempotents -/

theorem idemPlus_idemPlus (v : ℂ₂) :
    cliffordCoordMul idemPlus (cliffordCoordMul idemPlus v) = cliffordCoordMul idemPlus v := by
  rw [cliffordCoordMul_idemPlus (cliffordCoordMul idemPlus v), planeE_cliffordCoordMul_idemPlus,
    cliffordCoordMul_idemPlus_planeE, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul, ← two_smul ℂ, smul_smul]
  norm_num

theorem idemMinus_idemMinus (v : ℂ₂) :
    cliffordCoordMul idemMinus (cliffordCoordMul idemMinus v) = cliffordCoordMul idemMinus v := by
  rw [cliffordCoordMul_idemMinus (cliffordCoordMul idemMinus v), planeE_cliffordCoordMul_idemMinus,
    cliffordCoordMul_idemMinus_planeE, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℂ, smul_smul]
  norm_num

theorem idemPlus_idemMinus (v : ℂ₂) :
    cliffordCoordMul idemPlus (cliffordCoordMul idemMinus v) = 0 := by
  rw [cliffordCoordMul_idemPlus (cliffordCoordMul idemMinus v), planeE_cliffordCoordMul_idemMinus,
    cliffordCoordMul_idemMinus_planeE, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel,
    smul_zero]

theorem idemMinus_idemPlus (v : ℂ₂) :
    cliffordCoordMul idemMinus (cliffordCoordMul idemPlus v) = 0 := by
  rw [cliffordCoordMul_idemMinus (cliffordCoordMul idemPlus v), planeE_cliffordCoordMul_idemPlus,
    cliffordCoordMul_idemPlus_planeE, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul, sub_self, smul_zero]

/-! ## The integral transform and the classical Fourier transform -/

/-- **The two-dimensional Clifford–Fourier integral** with the kernel `exp(σ (y ∧ x))`:
`𝓕_σ[f](y) = (1/2π) ∫ exp(σ (y₁x₂ − y₂x₁) e₁₂) f(x) dx`; `σ = 1` is [BDeSS06]'s `𝓕_{𝓗^+}`,
`σ = −1` its `𝓕_{𝓗^−}`, with the kernel `exp(x ∧ y)`. -/
def planeCliffordFourier (σ : ℝ) (f : E2 → ℂ₂) (y : E2) : ℂ₂ :=
  (2 * π)⁻¹ • ∫ x, cliffordMulC (planeExp (σ * wedge12 y x)) (f x)

theorem aestronglyMeasurable_planeKernel {f : E2 → ℂ₂} (hf : AEStronglyMeasurable f volume)
    (c : E2 → ℝ) (hc : Continuous c) :
    AEStronglyMeasurable (fun x => cliffordMulC (planeExp (c x)) (f x)) volume := by
  simp only [cliffordMulC_planeExp]
  refine AEStronglyMeasurable.add ?_ ?_
  · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hc)).aestronglyMeasurable.smul hf
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hc)).aestronglyMeasurable.smul
      (planeE.continuous.comp_aestronglyMeasurable hf)

theorem integrable_planeKernel {f : E2 → ℂ₂} (hf : Integrable f) (c : E2 → ℝ) (hc : Continuous c) :
    Integrable (fun x => cliffordMulC (planeExp (c x)) (f x)) := by
  refine hf.norm.mono' (aestronglyMeasurable_planeKernel hf.1 c hc) (Eventually.of_forall fun x => ?_)
  rw [norm_cliffordMulC_planeExp]

/-- **[BDeSS06, (4)–(5)]**: `𝓕_σ[f](y) = P^+ 𝓕[f](σ e₁₂ y) + P^− 𝓕[f](−σ e₁₂ y)` for integrable `f`,
`e₁₂ y = J y = (−y₂, y₁)`. -/
theorem planeCliffordFourier_eq_fourier {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) (y : E2) :
    planeCliffordFourier σ f y =
      cliffordCoordMul idemPlus (unitaryFourierIntegral f (σ • quarterTurn y)) +
        cliffordCoordMul idemMinus (unitaryFourierIntegral f (-(σ • quarterTurn y))) := by
  set v := σ • quarterTurn y
  have hw : ∀ x, σ * wedge12 y x = ⟪x, v⟫ := fun x => by
    rw [real_inner_smul_right, wedge12_eq_inner]
  have hneg : ∀ x : E2, Complex.exp (-(Complex.I * ⟪x, -v⟫)) = Complex.exp (Complex.I * ⟪x, v⟫) :=
    fun x => by simp only [inner_neg_right, Complex.ofReal_neg, mul_neg, neg_neg]
  have hP0 := (cliffordCoordMulL 2 idemPlus).integral_comp_comm (integrable_cexp_inner_smul hf v)
  have hM0 := (cliffordCoordMulL 2 idemMinus).integral_comp_comm (integrable_cexp_inner_smul hf (-v))
  have hP1 := (cliffordCoordMulL 2 idemPlus).integrable_comp (integrable_cexp_inner_smul hf v)
  have hM1 := (cliffordCoordMulL 2 idemMinus).integrable_comp (integrable_cexp_inner_smul hf (-v))
  simp only [map_smul, cliffordCoordMulL_apply, hneg] at hP0 hM0 hP1 hM1
  simp only [planeCliffordFourier, unitaryFourierIntegral, two_pi_rpow_neg_finrank_two]
  simp_rw [hw, cliffordMulC_planeExp_eq_idem]
  rw [integral_add hP1 hM1, hP0, hM0, smul_add, ← Complex.coe_smul, ← Complex.coe_smul,
    ← cliffordCoordMul_smul_right, ← cliffordCoordMul_smul_right]
  simp only [hneg, Complex.coe_smul]

/-! ## The two-dimensional Clifford–Fourier transform on `𝓢` and `L²` -/

/-- **[BDeSS06]'s `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ))`** on `L²(ℝ²; ℂ₂)`, `σ = ±1`. -/
def planeCliffordFourierL2 (σ : ℝ) : ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2 :=
  cliffordSpectralExp two_pos
    (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue 2 i.2 i.1) (π / 2)

/-- **`𝓕_{𝓗^±} = exp(∓iπ/2 Γ) 𝓕 = 𝓕 exp(∓iπ/2 Γ)`**, with `exp(−itΓ) = P^+ R_t + P^− R_{−t}`. -/
theorem planeCliffordFourierL2_eq_comp (σ : ℝ) :
    planeCliffordFourierL2 σ = (planeRotationSumL2 (σ * (π / 2))).comp (fourierL2 2) ∧
      planeCliffordFourierL2 σ = (fourierL2 2).comp (planeRotationSumL2 (σ * (π / 2))) := by
  obtain ⟨h1, h2⟩ := cliffordSpectralExp_oscillator_add_gamma two_pos σ
  rw [cliffordSpectralExp_gamma_two, ← fourierL2_eq_oscillatorExp] at h1 h2
  exact ⟨h2, h1⟩

/-- `𝓕_{𝓗^+} = −i exp(−iπ/2 (Γ − 1)) 𝓕`: [BDeSS06]'s transform is `−i` times [BDeSS05b]'s. -/
theorem planeCliffordFourierL2_one :
    planeCliffordFourierL2 1 = (-Complex.I) • cliffordFourierPlus two_pos :=
  ext_cliffordHermiteFunctionL2 two_pos fun s k P hP => by
    rw [planeCliffordFourierL2, cliffordSpectralExp_cliffordHermiteFunctionL2 two_pos _ _ hP,
      smul_apply, cliffordFourierPlus_cliffordHermiteFunctionL2 two_pos hP,
      smul_smul, hPlusEigen_eq, gammaShiftEigen]
    congr 1
    have h : -(Complex.I * ((π / 2 * (oscillatorEigen (s, k) + (cliffordHermiteGammaEigenvalue 2
        (s, k).2 (s, k).1 - ((2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) =
        -(Complex.I * ((π / 2 * (oscillatorEigen (s, k) +
          1 * cliffordHermiteGammaEigenvalue 2 (s, k).2 (s, k).1) : ℝ) : ℂ)) +
          ((π / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- `𝓕_{𝓗^−} = i exp(iπ/2 (Γ − 1)) 𝓕`: [BDeSS06]'s transform is `i` times [BDeSS05b]'s. -/
theorem planeCliffordFourierL2_neg_one :
    planeCliffordFourierL2 (-1) = Complex.I • cliffordFourierMinus two_pos :=
  ext_cliffordHermiteFunctionL2 two_pos fun s k P hP => by
    rw [planeCliffordFourierL2, cliffordSpectralExp_cliffordHermiteFunctionL2 two_pos _ _ hP,
      smul_apply, cliffordFourierMinus_cliffordHermiteFunctionL2 two_pos hP,
      smul_smul, hMinusEigen_eq, gammaShiftEigen]
    congr 1
    have h : -(Complex.I * ((π / 2 * (oscillatorEigen (s, k) - (cliffordHermiteGammaEigenvalue 2
        (s, k).2 (s, k).1 - ((2 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) =
        -(Complex.I * ((π / 2 * (oscillatorEigen (s, k) +
          -1 * cliffordHermiteGammaEigenvalue 2 (s, k).2 (s, k).1) : ℝ) : ℂ)) +
          ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- **[BDeSS06]'s `𝓕_{𝓗^±}` on `𝓢(ℝ²; ℂ₂)`**: `φ ↦ P^+ 𝓕[φ] ∘ R_{σπ/2} + P^− 𝓕[φ] ∘ R_{−σπ/2}`. -/
def planeCliffordFourierSchwartz (σ : ℝ) : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2 :=
  (planeRotationSum (σ * (π / 2))).comp (unitaryFourierCLM E2 ℂ₂)

/-- **The restriction of `𝓕_{𝓗^±}` on `L²` to `𝓢` is `𝓕_{𝓗^±}`**. -/
theorem planeCliffordFourierL2_toLp (σ : ℝ) (φ : CliffordSchwartz 2) :
    planeCliffordFourierL2 σ (φ.toLp 2) = (planeCliffordFourierSchwartz σ φ).toLp 2 := by
  rw [(planeCliffordFourierL2_eq_comp σ).1, ContinuousLinearMap.comp_apply, fourierL2_apply,
    unitaryFourierL2_toLp, planeRotationSumL2_toLp]
  rfl

/-- **The integral representation** `𝓕_{𝓗^±}[φ](y) = (1/2π) ∫ exp(±(y ∧ x)) φ(x) dx` on `𝓢`. -/
theorem planeCliffordFourierSchwartz_apply {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2)
    (y : E2) : planeCliffordFourierSchwartz σ φ y = planeCliffordFourier σ φ y := by
  rw [planeCliffordFourier_eq_fourier φ.integrable, planeCliffordFourierSchwartz,
    ContinuousLinearMap.comp_apply, planeRotationSum_apply, unitaryFourierCLM_apply,
    (rotationPlane_sign_mul_pi_div_two hσ y).1, (rotationPlane_sign_mul_pi_div_two hσ y).2,
    unitaryFourier_eq_integral]

/-- **The kernel of the `L²` Clifford–Fourier transform** in the plane: on `𝓢`,
`𝓕_{𝓗^±}[φ] = (1/2π) ∫ exp(±(y ∧ x)) φ(x) dx`. -/
theorem planeCliffordFourierL2_toLp_eq_integral {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (φ : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = planeCliffordFourier σ φ ∧
      planeCliffordFourierL2 σ (φ.toLp 2) = ψ.toLp 2 :=
  ⟨planeCliffordFourierSchwartz σ φ, funext (planeCliffordFourierSchwartz_apply hσ φ),
    planeCliffordFourierL2_toLp σ φ⟩

/-- **[BDeSS05b]'s `𝓕_{𝓗^+}` in the plane is the integral transform with the kernel
`(i/2π) exp(y ∧ x)`**. -/
theorem cliffordFourierPlus_two_toLp (φ : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = (fun y => Complex.I • planeCliffordFourier 1 φ y) ∧
      cliffordFourierPlus two_pos (φ.toLp 2) = ψ.toLp 2 := by
  refine ⟨Complex.I • planeCliffordFourierSchwartz 1 φ,
    funext fun y => by rw [smul_apply, planeCliffordFourierSchwartz_apply (Or.inl rfl)], ?_⟩
  have h := planeCliffordFourierL2_toLp 1 φ
  rw [planeCliffordFourierL2_one, smul_apply] at h
  rw [toLp_two_smul, ← h, smul_smul]
  simp

/-- **[BDeSS05b]'s `𝓕_{𝓗^−}` in the plane is the integral transform with the kernel
`(−i/2π) exp(x ∧ y)`**. -/
theorem cliffordFourierMinus_two_toLp (φ : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2,
      (ψ : E2 → ℂ₂) = (fun y => (-Complex.I) • planeCliffordFourier (-1) φ y) ∧
      cliffordFourierMinus two_pos (φ.toLp 2) = ψ.toLp 2 := by
  refine ⟨(-Complex.I) • planeCliffordFourierSchwartz (-1) φ,
    funext fun y => by rw [smul_apply, planeCliffordFourierSchwartz_apply (Or.inr rfl)], ?_⟩
  have h := planeCliffordFourierL2_toLp (-1) φ
  rw [planeCliffordFourierL2_neg_one, smul_apply] at h
  rw [toLp_two_smul, ← h, smul_smul]
  simp

/-! ## The transform on `L¹(ℝ²; ℂ₂)` -/

/-- **[BDeSS06, Theorem 5.1]**, the bound: `|𝓕_σ[f](y)| ≤ (1/2π) ∫ |f|`, the kernel being an
isometry. -/
theorem norm_planeCliffordFourier_le (σ : ℝ) (f : E2 → ℂ₂) (y : E2) :
    ‖planeCliffordFourier σ f y‖ ≤ (2 * π)⁻¹ * ∫ x, ‖f x‖ := by
  rw [planeCliffordFourier, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_cliffordMulC_planeExp]

/-- **[BDeSS06, Theorem 5.1]**: `𝓕_σ[f]` is continuous for integrable `f`. -/
theorem continuous_planeCliffordFourier {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) :
    Continuous (planeCliffordFourier σ f) := by
  have h : planeCliffordFourier σ f = fun y =>
      cliffordCoordMulL 2 idemPlus (unitaryFourierIntegral f (σ • quarterTurn y)) +
        cliffordCoordMulL 2 idemMinus (unitaryFourierIntegral f (-(σ • quarterTurn y))) :=
    funext fun y => planeCliffordFourier_eq_fourier hf σ y
  rw [h]
  have hF := continuous_unitaryFourierIntegral hf
  exact ((cliffordCoordMulL 2 idemPlus).continuous.comp (hF.comp (by fun_prop))).add
    ((cliffordCoordMulL 2 idemMinus).continuous.comp (hF.comp (by fun_prop)))

/-- **[BDeSS06, Theorem 5.1]**: `𝓕_σ[f]` vanishes at infinity (Riemann–Lebesgue), `σ ≠ 0`. -/
theorem tendsto_planeCliffordFourier_cocompact {f : E2 → ℂ₂} (hf : Integrable f) {σ : ℝ}
    (hσ : σ ≠ 0) : Tendsto (planeCliffordFourier σ f) (cocompact E2) (𝓝 0) := by
  have hJ : Tendsto (fun y : E2 => σ • quarterTurn y) (cocompact E2) (cocompact E2) := by
    have h1 := (rotationPlane (π / 2)).toHomeomorph.isClosedEmbedding.tendsto_cocompact
    have h2 := (Homeomorph.smulOfNeZero (α := E2) σ hσ).isClosedEmbedding.tendsto_cocompact
    refine (h2.comp h1).congr fun y => ?_
    simp [rotationPlane_pi_div_two]
  have hJ' : Tendsto (fun y : E2 => -(σ • quarterTurn y)) (cocompact E2) (cocompact E2) :=
    (Homeomorph.neg E2).isClosedEmbedding.tendsto_cocompact.comp hJ
  have hR := tendsto_unitaryFourierIntegral_cocompact f
  have hP := ((cliffordCoordMulL 2 idemPlus).continuous.tendsto 0).comp (hR.comp hJ)
  have hM := ((cliffordCoordMulL 2 idemMinus).continuous.tendsto 0).comp (hR.comp hJ')
  rw [map_zero] at hP hM
  have := hP.add hM
  rw [add_zero] at this
  refine this.congr fun y => ?_
  rw [planeCliffordFourier_eq_fourier hf σ y]
  rfl

/-- `𝓕_σ[f]` is bounded, hence in `L^∞`. -/
theorem memLp_top_planeCliffordFourier {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) :
    MemLp (planeCliffordFourier σ f) ⊤ volume :=
  memLp_top_of_bound (continuous_planeCliffordFourier hf σ).aestronglyMeasurable _
    (Eventually.of_forall fun y => norm_planeCliffordFourier_le σ f y)

/-- **[BDeSS06, Proposition 5.1 (i)]**, the shift theorem:
`𝓕_σ[f(· − h)](y) = exp(σ (y ∧ h)) 𝓕_σ[f](y)`. -/
theorem planeCliffordFourier_comp_sub (σ : ℝ) (f : E2 → ℂ₂) (h y : E2) :
    planeCliffordFourier σ (fun x => f (x - h)) y =
      cliffordMulC (planeExp (σ * wedge12 y h)) (planeCliffordFourier σ f y) := by
  simp only [planeCliffordFourier]
  rw [(cliffordMulC _).map_smul_of_tower, ← planeExpCLE_apply,
    ← (planeExpCLE _).integral_comp_comm]
  congr 1
  rw [← integral_add_right_eq_self (fun x => cliffordMulC (planeExp (σ * wedge12 y x))
    (f (x - h))) h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [planeExpCLE_apply, wedge12_add_right, mul_add, add_comm, planeExp_add,
    add_sub_cancel_left]
  rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul]

/-- **[BDeSS06, Proposition 5.1 (ii)]**, the frequency reversal: `𝓕_σ[f](−y) = 𝓕_{−σ}[f](y)`. -/
theorem planeCliffordFourier_neg (σ : ℝ) (f : E2 → ℂ₂) (y : E2) :
    planeCliffordFourier σ f (-y) = planeCliffordFourier (-σ) f y := by
  simp only [planeCliffordFourier, wedge12_neg_left, mul_neg, neg_mul]

theorem cliffordMulRightC_planeExp (t : ℝ) (v : ℂ₂) :
    cliffordMulRightC (planeExp t) v =
      (Real.cos t : ℂ) • v + (Real.sin t : ℂ) • cliffordMulRightC bivector12 v := by
  rw [planeExp, cliffordMulRightC_add, cliffordMulRightC_smul, cliffordMulRightC_smul]
  have h1 : cliffordMulRightC (1 : EuclideanCliffordAlgebra 2) = ContinuousLinearMap.id ℂ _ := by
    refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
    simp [cliffordMulRightC_cliffordC]
  rw [h1]
  rfl

/-- `(exp(t e₁₂) v)† = v† exp(−t e₁₂)`. -/
theorem cliffordDagger_cliffordMulC_planeExp (t : ℝ) (v : ℂ₂) :
    cliffordDagger 2 (cliffordMulC (planeExp t) v) =
      cliffordMulRightC (planeExp (-t)) (cliffordDagger 2 v) := by
  rw [cliffordDagger_cliffordMulC, cliffordConj_planeExp]

/-- **[BDeSS06, Proposition 5.1 (iii)]**, the Hermitian conjugation:
`(𝓕_σ[f])†(y) = (1/2π) ∫ f†(x) exp(σ (x ∧ y)) dx`. -/
theorem cliffordDagger_planeCliffordFourier {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) (y : E2) :
    cliffordDagger 2 (planeCliffordFourier σ f y) =
      (2 * π)⁻¹ • ∫ x, cliffordMulRightC (planeExp (σ * wedge12 x y)) (cliffordDagger 2 (f x)) := by
  rw [planeCliffordFourier, map_smul, ← (cliffordDagger 2).integral_comp_comm
    (integrable_planeKernel hf _ ((continuous_wedge12_right y).const_mul σ))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cliffordDagger_cliffordMulC_planeExp, wedge12_swap y x, mul_neg]

theorem integrable_planeKernelRight {f : E2 → ℂ₂} (hf : Integrable f) (c : E2 → ℝ)
    (hc : Continuous c) :
    Integrable (fun x => cliffordMulRightC (planeExp (c x)) (cliffordDagger 2 (f x))) := by
  have hm : AEStronglyMeasurable (fun x => cliffordDagger 2 (f x)) volume :=
    (cliffordDagger 2).continuous.comp_aestronglyMeasurable hf.1
  refine hf.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
  · simp only [cliffordMulRightC_planeExp]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hc)).aestronglyMeasurable.smul
      hm).add ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp hc)).aestronglyMeasurable.smul
        ((cliffordMulRightC bivector12).continuous.comp_aestronglyMeasurable hm))
  · rw [norm_cliffordMulRightC_planeExp, norm_cliffordDagger]

/-- **[BDeSS06, Proposition 5.1 (iv)]**, the modulation theorem, `σ = ±1`:
`𝓕_σ[exp(x ∧ h) f(x)](y) = 𝓕_σ[f](y − σh)`. -/
theorem planeCliffordFourier_modulation {σ : ℝ} (hσ : σ * σ = 1) (f : E2 → ℂ₂) (h y : E2) :
    planeCliffordFourier σ (fun x => cliffordMulC (planeExp (wedge12 x h)) (f x)) y =
      planeCliffordFourier σ f (y - σ • h) := by
  simp only [planeCliffordFourier]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have hw : σ * wedge12 y x + wedge12 x h = σ * wedge12 (y - σ • h) x := by
    rw [wedge12_sub_left, wedge12_smul_left]
    linear_combination wedge12_swap h x + (wedge12 h x) * hσ
  rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, ← planeExp_add, hw]

theorem integrable_norm_mul_norm_prod {f g : E2 → ℂ₂} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : E2 × E2 => 4 * (‖f p.1‖ * ‖g p.2‖)) (volume.prod volume) :=
  (hf.norm.mul_prod hg.norm).const_mul 4

/-- **[BDeSS06, Proposition 5.1 (v)]**, the transfer formula:
`∫ (𝓕_σ[f])†(y) g(y) dy = ∫ f†(y) 𝓕_σ[g](y) dy`. -/
theorem integral_dagger_planeCliffordFourier_mul {f g : E2 → ℂ₂} (hf : Integrable f)
    (hg : Integrable g) (σ : ℝ) :
    ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ f y)) (g y) =
      ∫ y, cliffordCoordMul (cliffordDagger 2 (f y)) (planeCliffordFourier σ g y) := by
  set G : E2 × E2 → ℂ₂ := fun p => cliffordCoordMul
    (cliffordMulRightC (planeExp (σ * wedge12 p.1 p.2)) (cliffordDagger 2 (f p.1))) (g p.2)
  have hc : Continuous fun p : E2 × E2 => σ * wedge12 p.1 p.2 := by
    simp only [wedge12_apply]; fun_prop
  have hGm : AEStronglyMeasurable G (volume.prod volume) := by
    have hd : AEStronglyMeasurable (fun p : E2 × E2 => cliffordDagger 2 (f p.1)) (volume.prod volume) :=
      (cliffordDagger 2).continuous.comp_aestronglyMeasurable hf.1.comp_fst
    have h1 : AEStronglyMeasurable (fun p : E2 × E2 =>
        cliffordMulRightC (planeExp (σ * wedge12 p.1 p.2)) (cliffordDagger 2 (f p.1)))
        (volume.prod volume) := by
      simp only [cliffordMulRightC_planeExp]
      exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hc)).aestronglyMeasurable.smul
        hd).add ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp hc)).aestronglyMeasurable.smul
          ((cliffordMulRightC bivector12).continuous.comp_aestronglyMeasurable hd))
    exact (cliffordCoordMulL 2).aestronglyMeasurable_comp₂ h1 hg.1.comp_snd
  have hG : Integrable G (volume.prod volume) := by
    refine (integrable_norm_mul_norm_prod hf hg).mono' hGm (Eventually.of_forall fun p => ?_)
    refine (norm_cliffordCoordMul_le _ _).trans (le_of_eq ?_)
    rw [norm_cliffordMulRightC_planeExp, norm_cliffordDagger]
    norm_num
    ring
  -- the left side
  have hL : ∀ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ f y)) (g y) =
      (2 * π)⁻¹ • ∫ x, G (x, y) := by
    intro y
    rw [cliffordDagger_planeCliffordFourier hf, ← Complex.coe_smul, cliffordCoordMul_smul_left,
      Complex.coe_smul]
    congr 1
    have := ((cliffordCoordMulL 2).flip (g y)).integral_comp_comm
      (integrable_planeKernelRight hf _ ((continuous_wedge12_left y).const_mul σ))
    simp only [ContinuousLinearMap.flip_apply, cliffordCoordMulL_apply] at this
    exact this.symm
  -- the right side
  have hR : ∀ x, cliffordCoordMul (cliffordDagger 2 (f x)) (planeCliffordFourier σ g x) =
      (2 * π)⁻¹ • ∫ y, G (x, y) := by
    intro x
    rw [planeCliffordFourier, ← Complex.coe_smul, cliffordCoordMul_smul_right, Complex.coe_smul]
    congr 1
    have := ((cliffordCoordMulL 2) (cliffordDagger 2 (f x))).integral_comp_comm
      (integrable_planeKernel hg _ ((continuous_wedge12_right x).const_mul σ))
    simp only [cliffordCoordMulL_apply] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [G, cliffordCoordMul_cliffordMulC]
  simp_rw [hL, hR]
  rw [integral_smul, integral_smul]
  congr 1
  exact (integral_integral_swap (f := fun x y => G (x, y)) hG).symm

/-! ## The convolution theorem -/

/-- The convolution `(f ∗ g)(x) = ∫ f(t) g(x − t) dt = ∫ f(x − x') g(x') dx'` of `ℂ₂`-valued
functions. -/
def planeConvolution (f g : E2 → ℂ₂) (x : E2) : ℂ₂ :=
  convolution f g (cliffordCoordMulL 2) volume x

theorem planeConvolution_eq (f g : E2 → ℂ₂) (x : E2) :
    planeConvolution f g x = ∫ x', cliffordCoordMul (f (x - x')) (g x') := by
  rw [planeConvolution, convolution_def]
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel, cliffordCoordMulL_apply]

theorem gen_zero_mul_bivector12 :
    euclideanCliffordGenerator (0 : Fin 2) * bivector12 = -euclideanCliffordGenerator 1 := by
  rw [bivector12, ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]

theorem bivector12_mul_gen_one :
    bivector12 * euclideanCliffordGenerator (1 : Fin 2) = -euclideanCliffordGenerator 0 := by
  rw [bivector12, mul_assoc, euclideanCliffordGenerator_sq, mul_neg_one]

theorem bivector12_mul_gen_zero :
    bivector12 * euclideanCliffordGenerator (0 : Fin 2) = euclideanCliffordGenerator 1 := by
  rw [bivector12, mul_assoc, gen_one_mul_gen_zero_eq_neg_bivector12, bivector12, mul_neg, ← mul_assoc,
    euclideanCliffordGenerator_sq, neg_one_mul, neg_neg]

theorem gen_one_mul_bivector12 :
    euclideanCliffordGenerator (1 : Fin 2) * bivector12 = euclideanCliffordGenerator 0 := by
  rw [bivector12, ← mul_assoc, gen_one_mul_gen_zero_eq_neg_bivector12, bivector12, neg_mul, mul_assoc,
    euclideanCliffordGenerator_sq, mul_neg_one, neg_neg]

/-- A parabivector `f₀ + f₁₂ e₁₂` commutes with `exp(t e₁₂)`. -/
theorem cliffordMulC_planeExp_parabivector (t : ℝ) (a b : ℂ) :
    cliffordMulC (planeExp t) (a • cliffordC 2 1 + b • cliffordC 2 bivector12) =
      cliffordMulRightC (planeExp t) (a • cliffordC 2 1 + b • cliffordC 2 bivector12) := by
  simp only [map_add, map_smul, cliffordMulC_cliffordC, cliffordMulRightC_cliffordC, mul_one, one_mul]
  congr 2
  simp only [planeExp, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- A vector `f₁e₁ + f₂e₂` anticommutes with `e₁₂`: `exp(t e₁₂) f⃗ = f⃗ exp(−t e₁₂)`. -/
theorem cliffordMulC_planeExp_vector (t : ℝ) (a b : ℂ) :
    cliffordMulC (planeExp t) (a • cliffordC 2 (euclideanCliffordGenerator 0) +
        b • cliffordC 2 (euclideanCliffordGenerator 1)) =
      cliffordMulRightC (planeExp (-t)) (a • cliffordC 2 (euclideanCliffordGenerator 0) +
        b • cliffordC 2 (euclideanCliffordGenerator 1)) := by
  simp only [map_add, map_smul, cliffordMulC_cliffordC, cliffordMulRightC_cliffordC]
  have h0 : planeExp t * euclideanCliffordGenerator 0 =
      euclideanCliffordGenerator 0 * planeExp (-t) := by
    simp only [planeExp, Real.cos_neg, Real.sin_neg, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, bivector12_mul_gen_zero, neg_smul]
    rw [mul_neg, mul_smul_comm, gen_zero_mul_bivector12, smul_neg, neg_neg]
  have h1 : planeExp t * euclideanCliffordGenerator 1 =
      euclideanCliffordGenerator 1 * planeExp (-t) := by
    simp only [planeExp, Real.cos_neg, Real.sin_neg, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, bivector12_mul_gen_one, neg_smul, smul_neg]
    rw [mul_neg, mul_smul_comm, gen_one_mul_bivector12]
  rw [h0, h1]

/-- **[BDeSS06, Proposition 5.1 (vi)]**, the convolution theorem for a parabivector-valued `f`:
`𝓕_σ[f^p ∗ g](y) = 2π 𝓕_σ[f^p](y) 𝓕_σ[g](y)`. -/
theorem planeCliffordFourier_convolution_parabivector {f₀ f₁₂ : E2 → ℂ} {g : E2 → ℂ₂}
    (hf : Integrable fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)
    (hg : Integrable g) (σ : ℝ) (y : E2) :
    planeCliffordFourier σ
        (planeConvolution (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) g) y =
      (2 * π) • cliffordCoordMul
        (planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y)
        (planeCliffordFourier σ g y) := by
  set f := fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12
  set Kf := fun t => cliffordMulC (planeExp (σ * wedge12 y t)) (f t)
  set Kg := fun t => cliffordMulC (planeExp (σ * wedge12 y t)) (g t)
  have hKf : Integrable Kf := integrable_planeKernel hf _ ((continuous_wedge12_right y).const_mul σ)
  have hKg : Integrable Kg := integrable_planeKernel hg _ ((continuous_wedge12_right y).const_mul σ)
  have hpt : ∀ x, cliffordMulC (planeExp (σ * wedge12 y x)) (planeConvolution f g x) =
      convolution Kf Kg (cliffordCoordMulL 2) volume x := by
    intro x
    rw [planeConvolution, convolution_def, convolution_def, ← planeExpCLE_apply,
      ← (planeExpCLE _).integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [planeExpCLE_apply, cliffordCoordMulL_apply, Kf, Kg, f]
    have hw : σ * wedge12 y x = σ * wedge12 y t + σ * wedge12 y (x - t) := by
      rw [← mul_add, ← wedge12_add_right, add_sub_cancel]
    rw [hw, planeExp_add, ← cliffordMulC_mul, ContinuousLinearMap.comp_apply,
      ← cliffordCoordMul_cliffordC_left (planeExp (σ * wedge12 y (x - t))),
      ← cliffordCoordMul_assoc, cliffordCoordMul_cliffordC_left,
      cliffordMulC_planeExp_parabivector, ← cliffordCoordMul_cliffordC_right,
      cliffordCoordMul_assoc, cliffordCoordMul_cliffordC_left, cliffordMulC_cliffordCoordMul]
  have hF : ∀ φ : E2 → ℂ₂, ∫ x, cliffordMulC (planeExp (σ * wedge12 y x)) (φ x) =
      (2 * π) • planeCliffordFourier σ φ y := fun φ => by
    rw [planeCliffordFourier, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [planeCliffordFourier]
  simp_rw [hpt]
  rw [integral_convolution (cliffordCoordMulL 2) hKf hKg, cliffordCoordMulL_apply, hF f, hF g]
  simp only [← Complex.coe_smul, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **[BDeSS06, Proposition 5.1 (vi)]**, the convolution theorem for a vector-valued `f`:
`𝓕_σ[f⃗ ∗ g](y) = 2π 𝓕_σ[f⃗](y) 𝓕_{−σ}[g](y)`. -/
theorem planeCliffordFourier_convolution_vector {f₁ f₂ : E2 → ℂ} {g : E2 → ℂ₂}
    (hf : Integrable fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))
    (hg : Integrable g) (σ : ℝ) (y : E2) :
    planeCliffordFourier σ (planeConvolution (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
        f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) g) y =
      (2 * π) • cliffordCoordMul
        (planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) y)
        (planeCliffordFourier (-σ) g y) := by
  set f := fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
    f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)
  set Kf := fun t => cliffordMulC (planeExp (σ * wedge12 y t)) (f t)
  set Kg := fun t => cliffordMulC (planeExp (-σ * wedge12 y t)) (g t)
  have hKf : Integrable Kf := integrable_planeKernel hf _ ((continuous_wedge12_right y).const_mul σ)
  have hKg : Integrable Kg :=
    integrable_planeKernel hg _ ((continuous_wedge12_right y).const_mul (-σ))
  have hpt : ∀ x, cliffordMulC (planeExp (σ * wedge12 y x)) (planeConvolution f g x) =
      convolution Kf Kg (cliffordCoordMulL 2) volume x := by
    intro x
    rw [planeConvolution, convolution_def, convolution_def, ← planeExpCLE_apply,
      ← (planeExpCLE _).integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [planeExpCLE_apply, cliffordCoordMulL_apply, Kf, Kg, f]
    have hw : σ * wedge12 y x = σ * wedge12 y t + σ * wedge12 y (x - t) := by
      rw [← mul_add, ← wedge12_add_right, add_sub_cancel]
    rw [hw, planeExp_add, ← cliffordMulC_mul, ContinuousLinearMap.comp_apply,
      cliffordMulC_cliffordCoordMul (planeExp (σ * wedge12 y (x - t))),
      cliffordMulC_planeExp_vector, ← cliffordCoordMul_cliffordMulC, cliffordMulC_cliffordCoordMul,
      neg_mul]
  have hF : ∀ (τ : ℝ) (φ : E2 → ℂ₂), ∫ x, cliffordMulC (planeExp (τ * wedge12 y x)) (φ x) =
      (2 * π) • planeCliffordFourier τ φ y := fun τ φ => by
    rw [planeCliffordFourier, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [planeCliffordFourier]
  simp_rw [hpt]
  rw [integral_convolution (cliffordCoordMulL 2) hKf hKg, cliffordCoordMulL_apply, hF σ f,
    hF (-σ) g]
  simp only [← Complex.coe_smul, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, smul_smul]
  congr 1
  push_cast
  field_simp

/-! ## The transform on `𝓢(ℝ²; ℂ₂)` -/

/-- **[BDeSS06, Theorem 5.2]**: `𝓕_{𝓗^±}[φ] ∈ 𝓢(ℝ²; ℂ₂)` for `φ ∈ 𝓢(ℝ²; ℂ₂)`. -/
theorem exists_schwartz_planeCliffordFourier {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = planeCliffordFourier σ φ :=
  ⟨planeCliffordFourierSchwartz σ φ, funext (planeCliffordFourierSchwartz_apply hσ φ)⟩

/-- **[BDeSS06, Corollary 5.1]**: `φⱼ → φ` in `𝓢` implies `𝓕_{𝓗^±}[φⱼ] → 𝓕_{𝓗^±}[φ]` in `𝓢`. -/
theorem tendsto_planeCliffordFourierSchwartz (σ : ℝ) {φ : ℕ → CliffordSchwartz 2}
    {φ₀ : CliffordSchwartz 2} (h : Tendsto φ atTop (𝓝 φ₀)) :
    Tendsto (fun j => planeCliffordFourierSchwartz σ (φ j)) atTop
      (𝓝 (planeCliffordFourierSchwartz σ φ₀)) :=
  ((planeCliffordFourierSchwartz σ).continuous.tendsto φ₀).comp h

/-- `𝓕` commutes with `φ ↦ P^+ φ ∘ R_t + P^− φ ∘ R_{−t}`. -/
theorem unitaryFourier_planeRotationSum (t : ℝ) (φ : CliffordSchwartz 2) :
    unitaryFourier E2 ℂ₂ (planeRotationSum t φ) = planeRotationSum t (unitaryFourier E2 ℂ₂ φ) := by
  simp only [planeRotationSum, add_apply, ContinuousLinearMap.comp_apply,
    map_add, unitaryFourier_postcompCLM]
  rw [← unitaryFourier_comp_linearIsometryEquiv, ← unitaryFourier_comp_linearIsometryEquiv]

theorem planeRotationSum_planeRotationSum (t : ℝ) (φ : CliffordSchwartz 2) :
    planeRotationSum t (planeRotationSum t φ) =
      (postcompCLM idemPlusL).comp
          (compCLMOfContinuousLinearEquiv ℂ (rotationPlane (2 * t)).toContinuousLinearEquiv) φ +
        (postcompCLM idemMinusL).comp
          (compCLMOfContinuousLinearEquiv ℂ (rotationPlane (-(2 * t))).toContinuousLinearEquiv) φ := by
  ext1 y
  simp only [planeRotationSum_apply, cliffordCoordMul_add_right, idemPlus_idemPlus,
    idemPlus_idemMinus, idemMinus_idemPlus, idemMinus_idemMinus, add_zero, zero_add,
    ← rotationPlane_add]
  simp only [add_apply, ContinuousLinearMap.comp_apply, postcompCLM_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, cliffordCoordMulL_apply]
  congr 3 <;> ring_nf

/-- **[BDeSS06, Propositions 5.2–5.3]**: `𝓕_{𝓗^±}[𝓕_{𝓗^±}[φ]] = φ` on `𝓢(ℝ²; ℂ₂)`, so
`(𝓕_{𝓗^±})^{−1} = 𝓕_{𝓗^±}`. -/
theorem planeCliffordFourierSchwartz_involutive {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (φ : CliffordSchwartz 2) :
    planeCliffordFourierSchwartz σ (planeCliffordFourierSchwartz σ φ) = φ := by
  simp only [planeCliffordFourierSchwartz, ContinuousLinearMap.comp_apply, unitaryFourierCLM_apply,
    unitaryFourier_planeRotationSum, planeRotationSum_planeRotationSum]
  ext1 y
  have hR : ∀ y : E2, rotationPlane (2 * (σ * (π / 2))) y = -y ∧
      rotationPlane (-(2 * (σ * (π / 2)))) y = -y := by
    intro y
    rcases hσ with rfl | rfl <;> constructor <;> ext i <;> fin_cases i <;> simp <;> ring_nf <;>
      simp
  simp only [add_apply, postcompCLM_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, cliffordCoordMulL_apply, (hR y).1, (hR y).2,
    unitaryFourier_unitaryFourier_apply, neg_neg, idemPlus_add_idemMinus]

/-- **[BDeSS06, Theorem 5.3]**: `𝓕_{𝓗^±}` is a homeomorphism of `𝓢(ℝ²; ℂ₂)`, its own inverse. -/
def planeCliffordFourierSchwartzEquiv {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    CliffordSchwartz 2 ≃L[ℂ] CliffordSchwartz 2 where
  toLinearMap := (planeCliffordFourierSchwartz σ).toLinearMap
  invFun := planeCliffordFourierSchwartz σ
  left_inv := planeCliffordFourierSchwartz_involutive hσ
  right_inv := planeCliffordFourierSchwartz_involutive hσ
  continuous_toFun := (planeCliffordFourierSchwartz σ).continuous
  continuous_invFun := (planeCliffordFourierSchwartz σ).continuous

theorem planeCliffordFourierSchwartzEquiv_apply {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (φ : CliffordSchwartz 2) :
    planeCliffordFourierSchwartzEquiv hσ φ = planeCliffordFourierSchwartz σ φ := rfl

/-- The right `ℂ₂`-linearity of `𝓕_{𝓗^±}` on `𝓢`: `𝓕[φλ] = 𝓕[φ]λ`. -/
theorem planeCliffordFourierSchwartz_rightMul (σ : ℝ) (lam : ℂ₂) (φ : CliffordSchwartz 2) :
    planeCliffordFourierSchwartz σ (schwartzRightMulOp lam φ) =
      schwartzRightMulOp lam (planeCliffordFourierSchwartz σ φ) := by
  have hF : unitaryFourier E2 ℂ₂ (schwartzRightMulOp lam φ) =
      schwartzRightMulOp lam (unitaryFourier E2 ℂ₂ φ) := unitaryFourier_postcompCLM _ φ
  simp only [planeCliffordFourierSchwartz, ContinuousLinearMap.comp_apply, unitaryFourierCLM_apply, hF]
  ext1 y
  change planeRotationSum _ _ y = cliffordMulRightCC lam (planeRotationSum _ _ y)
  rw [planeRotationSum_apply, planeRotationSum_apply, map_add]
  change cliffordCoordMul idemPlus (cliffordCoordMul _ lam) +
    cliffordCoordMul idemMinus (cliffordCoordMul _ lam) =
      cliffordCoordMul (cliffordCoordMul idemPlus _) lam +
        cliffordCoordMul (cliffordCoordMul idemMinus _) lam
  rw [cliffordCoordMul_assoc, cliffordCoordMul_assoc]

/-! ## The transform on `L²(ℝ²; ℂ₂)` -/

theorem denseRange_toLp_two :
    DenseRange (fun φ : CliffordSchwartz 2 => φ.toLp 2 (volume : Measure E2)) :=
  denseRange_toLpCLM (F := ℂ₂) (μ := (volume : Measure E2)) (p := (2 : ENNReal))
    ENNReal.ofNat_ne_top

/-- Two continuous linear maps of `L²(ℝ²; ℂ₂)` agreeing on `𝓢` agree. -/
theorem ext_toLp_two {S T : ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2}
    (h : ∀ φ : CliffordSchwartz 2, S (φ.toLp 2) = T (φ.toLp 2)) : S = T :=
  ContinuousLinearMap.ext fun u =>
    DenseRange.induction_on (p := fun u => S u = T u) denseRange_toLp_two u
      (isClosed_eq S.continuous T.continuous) h

/-- **[BDeSS06, Proposition 5.4 (iv)]**: `(𝔽_{𝓗^±})² = I` on `L²(ℝ²; ℂ₂)`. -/
theorem planeCliffordFourierL2_comp_self {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (planeCliffordFourierL2 σ).comp (planeCliffordFourierL2 σ) = ContinuousLinearMap.id ℂ _ :=
  ext_toLp_two fun φ => by
    rw [ContinuousLinearMap.comp_apply, planeCliffordFourierL2_toLp, planeCliffordFourierL2_toLp,
      planeCliffordFourierSchwartz_involutive hσ, ContinuousLinearMap.id_apply]

theorem planeCliffordFourierL2_planeCliffordFourierL2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (u : ComplexCliffordL2 2) : planeCliffordFourierL2 σ (planeCliffordFourierL2 σ u) = u := by
  rw [← ContinuousLinearMap.comp_apply, planeCliffordFourierL2_comp_self hσ,
    ContinuousLinearMap.id_apply]

/-- `𝓕_{𝓗^±}[𝓕_{𝓗^±}[φ]] = φ` for the integral transform on `𝓢`. -/
theorem planeCliffordFourier_planeCliffordFourier {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (φ : CliffordSchwartz 2) (y : E2) :
    planeCliffordFourier σ (planeCliffordFourier σ φ) y = φ y := by
  rw [← funext (planeCliffordFourierSchwartz_apply hσ φ), ← planeCliffordFourierSchwartz_apply hσ,
    planeCliffordFourierSchwartz_involutive hσ]

/-- **[BDeSS06, Lemma 5.1]**: `(φ, ψ)₂ = (𝓕_{𝓗^±}[φ], 𝓕_{𝓗^±}[ψ])₂` on `𝓢(ℝ²; ℂ₂)`, the
`ℂ₂`-valued inner product `(f, g)₂ = ∫ f† g`. -/
theorem integral_dagger_mul_planeCliffordFourier {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (φ ψ : CliffordSchwartz 2) :
    ∫ y, cliffordCoordMul (cliffordDagger 2 (φ y)) (ψ y) =
      ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ φ y))
        (planeCliffordFourier σ ψ y) := by
  have hφ : Integrable (planeCliffordFourier σ φ) := by
    rw [← funext (planeCliffordFourierSchwartz_apply hσ φ)]
    exact (planeCliffordFourierSchwartz σ φ).integrable
  have h := integral_dagger_planeCliffordFourier_mul hφ ψ.integrable σ
  simp only [planeCliffordFourier_planeCliffordFourier hσ] at h
  exact h

theorem integrable_cliffordDagger_mul_schwartz (φ ψ : CliffordSchwartz 2) :
    Integrable fun y => cliffordCoordMul (cliffordDagger 2 (φ y)) (ψ y) := by
  set C := ‖ψ.toBoundedContinuousFunction‖
  refine (φ.integrable.norm.const_mul (4 * C)).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact ((cliffordCoordMulL 2).continuous₂.comp
      (((cliffordDagger 2).continuous.comp φ.continuous).prodMk ψ.continuous)).aestronglyMeasurable
  · refine (norm_cliffordCoordMul_le _ _).trans ?_
    rw [norm_cliffordDagger]
    have hψ : ‖ψ y‖ ≤ C := ψ.toBoundedContinuousFunction.norm_coe_le_norm y
    have := norm_nonneg (φ y)
    norm_num
    nlinarith

theorem integral_norm_sq_eq_integral_dagger_mul (φ : CliffordSchwartz 2) :
    ((∫ y, ‖φ y‖ ^ 2 : ℝ) : ℂ) = (∫ y, cliffordCoordMul (cliffordDagger 2 (φ y)) (φ y)) ∅ := by
  have h := (EuclideanSpace.proj (𝕜 := ℂ) (∅ : Finset (Fin 2))).integral_comp_comm
    (integrable_cliffordDagger_mul_schwartz φ φ)
  change ∫ y, (cliffordCoordMul (cliffordDagger 2 (φ y)) (φ y)) ∅ =
    (∫ y, cliffordCoordMul (cliffordDagger 2 (φ y)) (φ y)) ∅ at h
  rw [← h, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact norm_sq_eq_cliffordDagger_mul_self (φ y)

/-- **[BDeSS06, Lemma 5.2]**: `‖φ‖₂ = ‖𝓕_{𝓗^±}[φ]‖₂` on `𝓢(ℝ²; ℂ₂)`. -/
theorem integral_norm_sq_planeCliffordFourier {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (φ : CliffordSchwartz 2) :
    ∫ y, ‖φ y‖ ^ 2 = ∫ y, ‖planeCliffordFourier σ φ y‖ ^ 2 := by
  have h := congrArg (fun v : ℂ₂ => v ∅) (integral_dagger_mul_planeCliffordFourier hσ φ φ)
  simp only at h
  rw [← funext (planeCliffordFourierSchwartz_apply hσ φ)] at h ⊢
  rw [← integral_norm_sq_eq_integral_dagger_mul, ← integral_norm_sq_eq_integral_dagger_mul] at h
  exact_mod_cast h

/-- **[BDeSS06, Proposition 5.4 (iii)]**: `𝔽_{𝓗^±}` is an isometry of `L²(ℝ²; ℂ₂)`. -/
theorem norm_planeCliffordFourierL2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ComplexCliffordL2 2) :
    ‖planeCliffordFourierL2 σ u‖ = ‖u‖ := by
  refine DenseRange.induction_on (p := fun u => ‖planeCliffordFourierL2 σ u‖ = ‖u‖)
    denseRange_toLp_two u (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => ?_
  have h := integral_norm_sq_planeCliffordFourier hσ φ
  rw [← funext (planeCliffordFourierSchwartz_apply hσ φ)] at h
  rw [planeCliffordFourierL2_toLp]
  rw [← norm_toLp_two_sq, ← norm_toLp_two_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h.symm

/-- `𝔽_{𝓗^±}` as a linear isometry. -/
def planeCliffordFourierL2Isometry {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ComplexCliffordL2 2 →ₗᵢ[ℂ] ComplexCliffordL2 2 where
  toLinearMap := (planeCliffordFourierL2 σ).toLinearMap
  norm_map' := norm_planeCliffordFourierL2 hσ

theorem inner_planeCliffordFourierL2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u v : ComplexCliffordL2 2) :
    inner ℂ (planeCliffordFourierL2 σ u) (planeCliffordFourierL2 σ v) = inner ℂ u v :=
  (planeCliffordFourierL2Isometry hσ).inner_map_map u v

/-- **[BDeSS06, Proposition 5.4 (v)]**: `(𝔽_{𝓗^±})^* = 𝔽_{𝓗^±}`. -/
theorem adjoint_planeCliffordFourierL2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContinuousLinearMap.adjoint (planeCliffordFourierL2 σ) = planeCliffordFourierL2 σ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_).symm
  rw [← inner_planeCliffordFourierL2 hσ u (planeCliffordFourierL2 σ v),
    planeCliffordFourierL2_planeCliffordFourierL2 hσ]

/-- **[BDeSS06, Theorem 5.4]**: `𝔽_{𝓗^±}` is a unitary operator of `L²(ℝ²; ℂ₂)`. -/
theorem planeCliffordFourierL2_mem_unitary {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    planeCliffordFourierL2 σ ∈ unitary (ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_planeCliffordFourierL2 hσ,
    ContinuousLinearMap.mul_def, planeCliffordFourierL2_comp_self hσ]
  exact ⟨rfl, rfl⟩

/-- **[BDeSS06, §5.3]**: the extension of `𝓕_{𝓗^±}` from `𝓢` to `L²` is unique. -/
theorem eq_planeCliffordFourierL2 (σ : ℝ) {T : ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2}
    (hT : ∀ φ : CliffordSchwartz 2, T (φ.toLp 2) = (planeCliffordFourierSchwartz σ φ).toLp 2) :
    T = planeCliffordFourierL2 σ :=
  ext_toLp_two fun φ => by rw [hT, planeCliffordFourierL2_toLp]

/-- **[BDeSS06, §5.3]**: `φⱼ → f` in `L²` gives `𝓕_{𝓗^±}[φⱼ] → 𝔽_{𝓗^±}[f]` in `L²`. -/
theorem tendsto_planeCliffordFourierL2 (σ : ℝ) {φ : ℕ → CliffordSchwartz 2}
    {f : ComplexCliffordL2 2} (h : Tendsto (fun j => (φ j).toLp 2) atTop (𝓝 f)) :
    Tendsto (fun j => (planeCliffordFourierSchwartz σ (φ j)).toLp 2) atTop
      (𝓝 (planeCliffordFourierL2 σ f)) := by
  simp_rw [← planeCliffordFourierL2_toLp]
  exact ((planeCliffordFourierL2 σ).continuous.tendsto f).comp h

/-- `𝔽_{𝓗^±}` commutes with the right multiplications. -/
theorem planeCliffordFourierL2_comp_rightMulL2 (σ : ℝ) (lam : ℂ₂) :
    (planeCliffordFourierL2 σ).comp (rightMulL2 lam) = (rightMulL2 lam).comp (planeCliffordFourierL2 σ) :=
  ext_toLp_two fun φ => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rightMulL2_toLp,
      planeCliffordFourierL2_toLp, planeCliffordFourierL2_toLp, rightMulL2_toLp,
      planeCliffordFourierSchwartz_rightMul]

/-- **[BDeSS06, Proposition 5.4 (i)]**: `𝔽_{𝓗^±}[fλ + gμ] = 𝔽_{𝓗^±}[f]λ + 𝔽_{𝓗^±}[g]μ`. -/
theorem planeCliffordFourierL2_rightMul (σ : ℝ) (lam mu : ℂ₂) (f g : ComplexCliffordL2 2) :
    planeCliffordFourierL2 σ (rightMulL2 lam f + rightMulL2 mu g) =
      rightMulL2 lam (planeCliffordFourierL2 σ f) + rightMulL2 mu (planeCliffordFourierL2 σ g) := by
  rw [map_add, ← ContinuousLinearMap.comp_apply, planeCliffordFourierL2_comp_rightMulL2,
    ← ContinuousLinearMap.comp_apply (planeCliffordFourierL2 σ), planeCliffordFourierL2_comp_rightMulL2]
  rfl

/-! ## The classical Fourier transform -/

/-- **[BDeSS06, Remark 5.3]**: `y ↦ e₁₂ y` is the anticlockwise rotation over a right angle,
`e₁₂ y = J y`. -/
theorem bivector12_mul_ι (y : E2) :
    bivector12 * CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp y) =
      CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp (quarterTurn y)) := by
  rw [ι_eq_sum_smul_generator, ι_eq_sum_smul_generator, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [mul_add, mul_smul_comm]
  change y 0 • (bivector12 * euclideanCliffordGenerator 0) +
    y 1 • (bivector12 * euclideanCliffordGenerator 1) =
      (quarterTurn y 0) • euclideanCliffordGenerator 0 + (quarterTurn y 1) • euclideanCliffordGenerator 1
  rw [bivector12_mul_gen_zero, bivector12_mul_gen_one, quarterTurn_apply_zero,
    quarterTurn_apply_one, smul_neg, neg_smul]
  abel

/-- **[BDeSS06, Remark 5.3]**: for a radial integrable `f`, `𝓕_{𝓗^±}[f] = 𝓕[f]`. -/
theorem planeCliffordFourier_of_isRadial {f : E2 → ℂ₂} (hf : Integrable f) (hr : IsRadial f)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ f y = unitaryFourierIntegral f y := by
  rw [planeCliffordFourier_eq_fourier hf, ← (rotationPlane_sign_mul_pi_div_two hσ y).2,
    ← (rotationPlane_sign_mul_pi_div_two hσ y).1,
    unitaryFourierIntegral_linearIsometryEquiv_of_isRadial hr,
    unitaryFourierIntegral_linearIsometryEquiv_of_isRadial hr, idemPlus_add_idemMinus]

/-- **The Clifford–Fourier transform of Ebling and Scheuermann**,
`𝓕^e[f](y) = ∫ exp(−e₁₂(x₁y₁ + x₂y₂)) f(x) dx`. -/
def eblingScheuermannFourier (f : E2 → ℂ₂) (y : E2) : ℂ₂ :=
  ∫ x, cliffordMulC (planeExp (-⟪x, y⟫)) (f x)

/-- **[BDeSS06, §5.4]**: `𝓕^e[f](y) = 2π 𝓕_{𝓗^±}[f](±e₁₂ y)`. -/
theorem eblingScheuermannFourier_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : E2 → ℂ₂) (y : E2) :
    eblingScheuermannFourier f y = (2 * π) • planeCliffordFourier σ f (σ • quarterTurn y) := by
  rw [planeCliffordFourier, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    eblingScheuermannFourier]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [wedge12_smul_left, wedge12_eq_inner, quarterTurn_quarterTurn, inner_neg_right]
  rcases hσ with rfl | rfl <;> simp

/-! ## The Fourier cosine and sine transforms -/

/-- **The Fourier cosine transform** `𝓕_cos[f](y) = (1/2π) ∫ cos(y₁x₂ − y₂x₁) f(x) dx`. -/
def planeFourierCos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (f : E2 → H) (y : E2) :
    H :=
  (2 * π)⁻¹ • ∫ x, Real.cos (wedge12 y x) • f x

/-- **The Fourier sine transform** `𝓕_sin[f](y) = (1/2π) ∫ sin(y₁x₂ − y₂x₁) f(x) dx`. -/
def planeFourierSin {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (f : E2 → H) (y : E2) :
    H :=
  (2 * π)⁻¹ • ∫ x, Real.sin (wedge12 y x) • f x

/-- **[BDeSS06, Remark 4.2]**: `exp(±(y ∧ x)) = cos(y₁x₂ − y₂x₁) ± e₁₂ sin(y₁x₂ − y₂x₁)` and
`𝓕_{𝓗^±}[f] = 𝓕_cos[f] ± e₁₂ 𝓕_sin[f]`, `σ = ±1`. -/
theorem planeCliffordFourier_eq_cos_add_sin {f : E2 → ℂ₂} (hf : Integrable f) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ f y = planeFourierCos f y + σ • planeE (planeFourierSin f y) := by
  have hk : ∀ x, cliffordMulC (planeExp (σ * wedge12 y x)) (f x) =
      Real.cos (wedge12 y x) • f x + σ • planeE (Real.sin (wedge12 y x) • f x) := by
    intro x
    rw [cliffordMulC_planeExp, planeE.map_smul_of_tower]
    rcases hσ with rfl | rfl <;>
      simp only [one_mul, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul,
        one_smul, Complex.coe_smul]
  have hs := integrable_sin_wedge12_smul hf y
  have h2 : Integrable fun x => σ • planeE (Real.sin (wedge12 y x) • f x) :=
    ((planeE.restrictScalars ℝ).integrable_comp hs).smul σ
  have hE : ∫ x, σ • planeE (Real.sin (wedge12 y x) • f x) =
      σ • planeE (∫ x, Real.sin (wedge12 y x) • f x) := by
    rw [integral_smul]
    congr 1
    exact (planeE.restrictScalars ℝ).integral_comp_comm hs
  simp only [planeCliffordFourier, planeFourierCos, planeFourierSin, hk]
  rw [integral_add (integrable_cos_wedge12_smul hf y) h2, hE, smul_add, planeE.map_smul_of_tower,
    smul_comm σ]

/-! ## Vector field signals -/

theorem planeE_cliffordC_one : planeE (cliffordC 2 1) = cliffordC 2 bivector12 := by
  rw [cliffordMulC_cliffordC, mul_one]

theorem planeE_cliffordC_gen_zero :
    planeE (cliffordC 2 (euclideanCliffordGenerator 0)) = cliffordC 2 (euclideanCliffordGenerator 1) := by
  rw [cliffordMulC_cliffordC, bivector12_mul_gen_zero]

theorem planeE_cliffordC_gen_one :
    planeE (cliffordC 2 (euclideanCliffordGenerator 1)) = -cliffordC 2 (euclideanCliffordGenerator 0) := by
  rw [cliffordMulC_cliffordC, bivector12_mul_gen_one, map_neg]

theorem planeFourierCos_add {f g : E2 → ℂ₂} (hf : Integrable f) (hg : Integrable g) (y : E2) :
    planeFourierCos (fun x => f x + g x) y = planeFourierCos f y + planeFourierCos g y := by
  simp only [planeFourierCos, smul_add]
  rw [integral_add (integrable_cos_wedge12_smul hf y) (integrable_cos_wedge12_smul hg y), smul_add]

theorem planeFourierSin_add {f g : E2 → ℂ₂} (hf : Integrable f) (hg : Integrable g) (y : E2) :
    planeFourierSin (fun x => f x + g x) y = planeFourierSin f y + planeFourierSin g y := by
  simp only [planeFourierSin, smul_add]
  rw [integral_add (integrable_sin_wedge12_smul hf y) (integrable_sin_wedge12_smul hg y), smul_add]

theorem planeFourierCos_smul_const (g : E2 → ℂ) (v : ℂ₂) (y : E2) :
    planeFourierCos (fun x => g x • v) y = planeFourierCos g y • v := by
  simp only [planeFourierCos]
  simp_rw [← smul_assoc]
  rw [integral_smul_const, smul_assoc]

theorem planeFourierSin_smul_const (g : E2 → ℂ) (v : ℂ₂) (y : E2) :
    planeFourierSin (fun x => g x • v) y = planeFourierSin g y • v := by
  simp only [planeFourierSin]
  simp_rw [← smul_assoc]
  rw [integral_smul_const, smul_assoc]

/-- **[BDeSS06, §6]**: the spectrum of a real vector field signal `f = f₀ + e₁f₁ + e₂f₂`:
`𝓕_{𝓗^±}[f] = F₀ + e₁F₁ + e₂F₂ + e₁₂F₁₂` with `F₀ = 𝓕_cos[f₀]`, `F₁ = 𝓕_cos[f₁] ∓ 𝓕_sin[f₂]`,
`F₂ = 𝓕_cos[f₂] ± 𝓕_sin[f₁]`, `F₁₂ = ±𝓕_sin[f₀]`. -/
theorem planeCliffordFourier_vectorField {f₀ f₁ f₂ : E2 → ℝ} (h₀ : Integrable f₀)
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ (fun x => (f₀ x : ℂ) • cliffordC 2 1 +
        (f₁ x : ℂ) • cliffordC 2 (euclideanCliffordGenerator 0) +
        (f₂ x : ℂ) • cliffordC 2 (euclideanCliffordGenerator 1)) y =
      (planeFourierCos (fun x => (f₀ x : ℂ)) y : ℂ) • cliffordC 2 1 +
        (planeFourierCos (fun x => (f₁ x : ℂ)) y - σ • planeFourierSin (fun x => (f₂ x : ℂ)) y) •
          cliffordC 2 (euclideanCliffordGenerator 0) +
        (planeFourierCos (fun x => (f₂ x : ℂ)) y + σ • planeFourierSin (fun x => (f₁ x : ℂ)) y) •
          cliffordC 2 (euclideanCliffordGenerator 1) +
        (σ • planeFourierSin (fun x => (f₀ x : ℂ)) y) • cliffordC 2 bivector12 := by
  have hc : ∀ {g : E2 → ℝ}, Integrable g → Integrable fun x => (g x : ℂ) := fun hg =>
    hg.ofReal
  have hv : ∀ {g : E2 → ℝ} (a : EuclideanCliffordAlgebra 2), Integrable g →
      Integrable fun x => (g x : ℂ) • cliffordC 2 a := fun a hg => (hc hg).smul_const _
  have hf : Integrable (fun x => (f₀ x : ℂ) • cliffordC 2 1 +
      (f₁ x : ℂ) • cliffordC 2 (euclideanCliffordGenerator 0) +
      (f₂ x : ℂ) • cliffordC 2 (euclideanCliffordGenerator 1)) :=
    ((hv 1 h₀).add (hv (euclideanCliffordGenerator 0) h₁)).add (hv (euclideanCliffordGenerator 1) h₂)
  rw [planeCliffordFourier_eq_cos_add_sin hf hσ]
  have h01 : Integrable (fun x => (f₀ x : ℂ) • cliffordC 2 1 +
      (f₁ x : ℂ) • cliffordC 2 (euclideanCliffordGenerator 0)) :=
    (hv 1 h₀).add (hv (euclideanCliffordGenerator 0) h₁)
  have hcos := planeFourierCos_add h01 (hv (euclideanCliffordGenerator 1) h₂) y
  rw [planeFourierCos_add (hv 1 h₀) (hv (euclideanCliffordGenerator 0) h₁),
    planeFourierCos_smul_const, planeFourierCos_smul_const, planeFourierCos_smul_const] at hcos
  have hsin := planeFourierSin_add h01 (hv (euclideanCliffordGenerator 1) h₂) y
  rw [planeFourierSin_add (hv 1 h₀) (hv (euclideanCliffordGenerator 0) h₁),
    planeFourierSin_smul_const, planeFourierSin_smul_const, planeFourierSin_smul_const] at hsin
  rw [hcos, hsin]
  simp only [map_add, map_smul, planeE_cliffordC_one, planeE_cliffordC_gen_zero,
    planeE_cliffordC_gen_one, smul_neg]
  rw [← Complex.coe_smul σ (planeFourierSin (fun x => (f₂ x : ℂ)) y),
    ← Complex.coe_smul σ (planeFourierSin (fun x => (f₁ x : ℂ)) y),
    ← Complex.coe_smul σ (planeFourierSin (fun x => (f₀ x : ℂ)) y)]
  simp only [← Complex.coe_smul, smul_add, smul_neg, smul_smul, sub_smul, add_smul, smul_eq_mul]
  module

/-! ## The box function -/

/-- **[BDeSS06, §5.5, (6)]**: the Clifford–Fourier transform of the box function
`f = A 1_{[a,b]×[c,d]}`, `y₁y₂ ≠ 0`, for `𝓕_{𝓗^+}`:
`P^+ (A/2π)(1/y₁y₂)(e^{iby₂} − e^{iay₂})(e^{−idy₁} − e^{−icy₁}) +
P^− (A/2π)(1/y₁y₂)(e^{−iby₂} − e^{−iay₂})(e^{idy₁} − e^{icy₁})`. -/
theorem planeCliffordFourier_planeBox_plus {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (A : ℂ₂)
    {y : E2} (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    planeCliffordFourier 1 (fun x => planeBox a b c d x • A) y =
      ((((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (b * y 1)) - Complex.exp (Complex.I * (a * y 1))) *
          (Complex.exp (-(Complex.I * (d * y 0))) - Complex.exp (-(Complex.I * (c * y 0))))) •
        cliffordCoordMul idemPlus A +
      ((((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-(Complex.I * (b * y 1))) - Complex.exp (-(Complex.I * (a * y 1)))) *
          (Complex.exp (Complex.I * (d * y 0)) - Complex.exp (Complex.I * (c * y 0)))) •
        cliffordCoordMul idemMinus A := by
  have hi : Integrable (fun x => planeBox a b c d x • A) := (integrable_planeBox a b c d).smul_const A
  rw [planeCliffordFourier_eq_fourier hi, unitaryFourierIntegral_smul_const,
    unitaryFourierIntegral_smul_const, cliffordCoordMul_smul_right, cliffordCoordMul_smul_right]
  have hJ0 : (1 • quarterTurn y) 0 = -y 1 := by simp
  have hJ1 : (1 • quarterTurn y) 1 = y 0 := by simp
  rw [unitaryFourierIntegral_planeBox hab hcd (by simpa using hy1) (by simpa using hy0),
    unitaryFourierIntegral_planeBox hab hcd (by simpa using hy1) (by simpa using hy0)]
  simp only [one_smul, quarterTurn_apply_zero, quarterTurn_apply_one, PiLp.neg_apply, neg_neg]
  congr 1
  · congr 1
    push_cast
    field_simp
  · congr 1
    push_cast
    field_simp

theorem planeExp_sub_mul_planeExp_sub (α β γ δ : ℝ) :
    (planeExp (-β) - planeExp (-α)) * (planeExp δ - planeExp γ) =
      planeExp (δ - β) - planeExp (γ - β) - planeExp (δ - α) + planeExp (γ - α) := by
  simp only [sub_mul, mul_sub, ← planeExp_add]
  rw [show -β + δ = δ - β by ring, show -β + γ = γ - β by ring, show -α + δ = δ - α by ring,
    show -α + γ = γ - α by ring]
  abel

theorem cliffordMulC_sub (b c : EuclideanCliffordAlgebra 2) :
    cliffordMulC (b - c) = cliffordMulC b - cliffordMulC c := by
  rw [sub_eq_add_neg, cliffordMulC_add, cliffordMulC_neg, ← sub_eq_add_neg]

theorem cliffordCoordMul_sub_right (x y z : ℂ₂) :
    cliffordCoordMul x (y - z) = cliffordCoordMul x y - cliffordCoordMul x z := by
  simp [cliffordCoordMul]

/-- **[BDeSS06, §5.5]**: `P^+ e^{iβ} = P^+ exp(−β e₁₂)`, so
`P^+ (e^{iβ} − e^{iα})(e^{−iδ} − e^{−iγ}) = P^+ (exp(−βe₁₂) − exp(−αe₁₂))(exp(δe₁₂) − exp(γe₁₂))`. -/
theorem idemPlus_cexp_prod (α β γ δ : ℝ) (A : ℂ₂) :
    ((Complex.exp (Complex.I * β) - Complex.exp (Complex.I * α)) *
        (Complex.exp (-(Complex.I * δ)) - Complex.exp (-(Complex.I * γ)))) •
        cliffordCoordMul idemPlus A =
      cliffordCoordMul idemPlus
        (cliffordMulC ((planeExp (-β) - planeExp (-α)) * (planeExp δ - planeExp γ)) A) := by
  have e : ∀ p q : ℝ, Complex.exp (Complex.I * p) * Complex.exp (-(Complex.I * q)) =
      Complex.exp (-(Complex.I * ((q - p : ℝ) : ℂ))) := fun p q => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [planeExp_sub_mul_planeExp_sub]
  simp only [cliffordMulC_add, cliffordMulC_sub, add_apply, sub_apply, cliffordCoordMul_add_right,
    cliffordCoordMul_sub_right, idemPlus_planeExp]
  rw [show (Complex.exp (Complex.I * β) - Complex.exp (Complex.I * α)) *
      (Complex.exp (-(Complex.I * δ)) - Complex.exp (-(Complex.I * γ))) =
      Complex.exp (Complex.I * β) * Complex.exp (-(Complex.I * δ)) -
        Complex.exp (Complex.I * β) * Complex.exp (-(Complex.I * γ)) -
        Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * δ)) +
        Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * γ)) by ring, e, e, e, e]
  simp only [add_smul, sub_smul]

/-- **[BDeSS06, §5.5]**: `P^− e^{−iβ} = P^− exp(−β e₁₂)`, and the product form for `P^−`. -/
theorem idemMinus_cexp_prod (α β γ δ : ℝ) (A : ℂ₂) :
    ((Complex.exp (-(Complex.I * β)) - Complex.exp (-(Complex.I * α))) *
        (Complex.exp (Complex.I * δ) - Complex.exp (Complex.I * γ))) •
        cliffordCoordMul idemMinus A =
      cliffordCoordMul idemMinus
        (cliffordMulC ((planeExp (-β) - planeExp (-α)) * (planeExp δ - planeExp γ)) A) := by
  have e : ∀ p q : ℝ, Complex.exp (-(Complex.I * p)) * Complex.exp (Complex.I * q) =
      Complex.exp (Complex.I * ((q - p : ℝ) : ℂ)) := fun p q => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [planeExp_sub_mul_planeExp_sub]
  simp only [cliffordMulC_add, cliffordMulC_sub, add_apply, sub_apply, cliffordCoordMul_add_right,
    cliffordCoordMul_sub_right, idemMinus_planeExp]
  rw [show (Complex.exp (-(Complex.I * β)) - Complex.exp (-(Complex.I * α))) *
      (Complex.exp (Complex.I * δ) - Complex.exp (Complex.I * γ)) =
      Complex.exp (-(Complex.I * β)) * Complex.exp (Complex.I * δ) -
        Complex.exp (-(Complex.I * β)) * Complex.exp (Complex.I * γ) -
        Complex.exp (-(Complex.I * α)) * Complex.exp (Complex.I * δ) +
        Complex.exp (-(Complex.I * α)) * Complex.exp (Complex.I * γ) by ring, e, e, e, e]
  simp only [add_smul, sub_smul]

/-- **[BDeSS06, §5.5]**: the Clifford–Fourier transform pair of the box function,
`𝓕_{𝓗^±}[A 1_{[a,b]×[c,d]}](y) = (A/2π)(1/y₁y₂)(exp(∓e₁₂by₂) − exp(∓e₁₂ay₂))(exp(±e₁₂dy₁) −
exp(±e₁₂cy₁))`, `y₁y₂ ≠ 0`, with `A ∈ ℂ₂` on the right. -/
theorem planeCliffordFourier_planeBox {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (A : ℂ₂)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {y : E2} (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    planeCliffordFourier σ (fun x => planeBox a b c d x • A) y =
      (((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) •
        cliffordMulC ((planeExp (-(σ * b * y 1)) - planeExp (-(σ * a * y 1))) *
          (planeExp (σ * d * y 0) - planeExp (σ * c * y 0))) A := by
  have hi : Integrable (fun x => planeBox a b c d x • A) := (integrable_planeBox a b c d).smul_const A
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [planeCliffordFourier_eq_fourier hi, unitaryFourierIntegral_smul_const,
    unitaryFourierIntegral_smul_const, cliffordCoordMul_smul_right, cliffordCoordMul_smul_right]
  rw [unitaryFourierIntegral_planeBox hab hcd (by simpa [hσ0] using hy1) (by simpa [hσ0] using hy0),
    unitaryFourierIntegral_planeBox hab hcd (by simpa [hσ0] using hy1) (by simpa [hσ0] using hy0)]
  simp only [PiLp.smul_apply, PiLp.neg_apply, quarterTurn_apply_zero, quarterTurn_apply_one,
    smul_eq_mul]
  have h1 := idemPlus_cexp_prod (σ * a * y 1) (σ * b * y 1) (σ * c * y 0) (σ * d * y 0) A
  have h2 := idemMinus_cexp_prod (σ * a * y 1) (σ * b * y 1) (σ * c * y 0) (σ * d * y 0) A
  have hk : (((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) •
      cliffordMulC ((planeExp (-(σ * b * y 1)) - planeExp (-(σ * a * y 1))) *
        (planeExp (σ * d * y 0) - planeExp (σ * c * y 0))) A =
      cliffordCoordMul idemPlus ((((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) •
        cliffordMulC ((planeExp (-(σ * b * y 1)) - planeExp (-(σ * a * y 1))) *
          (planeExp (σ * d * y 0) - planeExp (σ * c * y 0))) A) +
      cliffordCoordMul idemMinus ((((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) •
        cliffordMulC ((planeExp (-(σ * b * y 1)) - planeExp (-(σ * a * y 1))) *
          (planeExp (σ * d * y 0) - planeExp (σ * c * y 0))) A) :=
    (idemPlus_add_idemMinus _).symm
  rw [hk, cliffordCoordMul_smul_right, cliffordCoordMul_smul_right, ← h1, ← h2, smul_smul,
    smul_smul]
  have h0 : (y 0 : ℂ) ≠ 0 := by exact_mod_cast hy0
  have h1' : (y 1 : ℂ) ≠ 0 := by exact_mod_cast hy1
  have hσc : (σ : ℂ) * σ = 1 := by exact_mod_cast hσσ
  have hσc0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rw [sq]; exact hσc
  congr 1
  · congr 1
    push_cast
    field_simp
    rw [hσ2]
    ring
  · congr 1
    push_cast
    field_simp
    rw [hσ2]
    ring

/-! ## Two-dimensional Clifford–Gabor filters -/

/-- **The impulse response of the Clifford–Gabor filter** `𝒢^±`:
`h^±(x; y₀, τ) = g(x; τ) exp(±(x ∧ y₀))`, `s = ±1`. -/
def cliffordGaborFilter (s : ℝ) (y₀ : E2) (τ : ℝ) (x : E2) : ℂ₂ :=
  (gaussDensityPlane τ x : ℂ) • cliffordC 2 (planeExp (s * wedge12 x y₀))

theorem cliffordGaborFilter_eq (s : ℝ) (y₀ : E2) (τ : ℝ) (x : E2) :
    cliffordGaborFilter s y₀ τ x =
      cliffordMulC (planeExp (wedge12 x (s • y₀))) (((gaussDensityPlane τ x : ℝ) : ℂ) •
        cliffordC 2 1) := by
  rw [cliffordGaborFilter, map_smul, cliffordMulC_cliffordC, mul_one, wedge12_smul_right]

theorem planeCliffordFourier_gauss {τ : ℝ} (hτ : τ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (z : E2) :
    planeCliffordFourier s (fun x => ((gaussDensityPlane τ x : ℝ) : ℂ) • cliffordC 2 1) z =
      (((2 * π)⁻¹ * Real.exp (-(τ ^ 2 / 2 * ‖z‖ ^ 2)) : ℝ) : ℂ) • cliffordC 2 1 := by
  rw [planeCliffordFourier_of_isRadial ((integrable_gaussDensityPlane hτ).smul_const _)
    (isRadial_gaussDensityPlane τ _) hs, unitaryFourierIntegral_smul_const]
  congr 1
  exact unitaryFourierIntegral_gaussianDensity hτ z

/-- **[BDeSS06, Proposition 7.1]**: the transfer function of the Clifford–Gabor filter `𝒢^±`,
`H^±(y; y₀, τ) = 𝓕_{𝓗^±}[h^±](y) = (1/2π) exp(−τ²/2 |y − y₀|²)`. -/
theorem planeCliffordFourier_cliffordGaborFilter {τ : ℝ} (hτ : τ ≠ 0) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (y₀ y : E2) :
    planeCliffordFourier s (cliffordGaborFilter s y₀ τ) y =
      (((2 * π)⁻¹ * Real.exp (-(τ ^ 2 / 2 * ‖y - y₀‖ ^ 2)) : ℝ) : ℂ) • cliffordC 2 1 := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [funext (cliffordGaborFilter_eq s y₀ τ), planeCliffordFourier_modulation hss,
    smul_smul, hss, one_smul, planeCliffordFourier_gauss hτ hs]

/-- **[BDeSS06, Remark 7.1]**: `𝓕_{𝓗^±}[h^∓](y) = (1/2π) exp(−τ²/2 |y + y₀|²)`. -/
theorem planeCliffordFourier_cliffordGaborFilter_neg {τ : ℝ} (hτ : τ ≠ 0) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (y₀ y : E2) :
    planeCliffordFourier s (cliffordGaborFilter (-s) y₀ τ) y =
      (((2 * π)⁻¹ * Real.exp (-(τ ^ 2 / 2 * ‖y + y₀‖ ^ 2)) : ℝ) : ℂ) • cliffordC 2 1 := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [funext (cliffordGaborFilter_eq (-s) y₀ τ), planeCliffordFourier_modulation hss,
    smul_smul, mul_neg, hss, neg_one_smul, sub_neg_eq_add, planeCliffordFourier_gauss hτ hs]

/-! ## The operator exponential `exp(−itΓ)` on smooth functions of the plane -/

/-- **`Γ = −e₁₂ L₁₂`** on smooth `ℂ₂`-valued functions of the plane. -/
def planeGamma (g : E2 → ℂ₂) (y : E2) : ℂ₂ := -planeE (angularDerivPlane g y)

theorem angularDerivPlane_comp_clm (T : ℂ₂ →L[ℝ] ℂ₂) {h : E2 → ℂ₂} (hh : Differentiable ℝ h)
    (y : E2) : angularDerivPlane (fun y => T (h y)) y = T (angularDerivPlane h y) := by
  rw [angularDerivPlane, angularDerivPlane, fderiv_fun_comp y T.differentiableAt (hh y),
    ContinuousLinearMap.fderiv]
  rfl

theorem angularDerivPlane_iterate_comp_clm (T : ℂ₂ →L[ℝ] ℂ₂) {h : E2 → ℂ₂} (hh : ContDiff ℝ ∞ h)
    (k : ℕ) : angularDerivPlane^[k] (fun y => T (h y)) = fun y => T ((angularDerivPlane^[k] h) y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext y
    exact angularDerivPlane_comp_clm T
      ((contDiff_angularDerivPlane_iterate hh k).differentiable (by simp)) y

/-- `Γᵏ g = (−e₁₂)ᵏ L₁₂ᵏ g`. -/
theorem planeGamma_iterate_apply {g : E2 → ℂ₂} (hg : ContDiff ℝ ∞ g) (k : ℕ) (y : E2) :
    (planeGamma^[k] g) y = ((-planeE) ^ k) ((angularDerivPlane^[k] g) y) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hΓ : planeGamma g = fun y => ((-planeE).restrictScalars ℝ) (angularDerivPlane g y) := rfl
    have hs : ContDiff ℝ ∞ (planeGamma g) := by
      rw [hΓ]; exact ((-planeE).restrictScalars ℝ).contDiff.comp (contDiff_angularDerivPlane hg)
    rw [ih hs, hΓ, angularDerivPlane_iterate_comp_clm _ (contDiff_angularDerivPlane hg),
      ← Function.iterate_succ_apply, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rfl

theorem idemPlus_negPlaneE_pow (k : ℕ) (v : ℂ₂) :
    cliffordCoordMul idemPlus (((-planeE) ^ k) v) = Complex.I ^ k • cliffordCoordMul idemPlus v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have hneg : ∀ w, cliffordCoordMul idemPlus (-w) = -cliffordCoordMul idemPlus w := fun w => by
      simp [cliffordCoordMul]
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, neg_apply, hneg,
      cliffordCoordMul_idemPlus_planeE, smul_neg, smul_smul, ← neg_smul, pow_succ]
    congr 1; ring

theorem idemMinus_negPlaneE_pow (k : ℕ) (v : ℂ₂) :
    cliffordCoordMul idemMinus (((-planeE) ^ k) v) = (-Complex.I) ^ k • cliffordCoordMul idemMinus v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have hneg : ∀ w, cliffordCoordMul idemMinus (-w) = -cliffordCoordMul idemMinus w := fun w => by
      simp [cliffordCoordMul]
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, neg_apply, hneg,
      cliffordCoordMul_idemMinus_planeE, smul_neg, smul_smul, ← neg_smul, pow_succ]
    congr 1; ring

/-- **The operator exponential `exp(−itΓ)` on an entire function of the plane**:
`∑ₖ (1/k!)(−it)ᵏ Γᵏ g(y) = P^+ g(R_t y) + P^− g(R_{−t} y)`. -/
theorem hasSum_planeGamma_iterate {g : E2 → ℂ₂} (hg : ContDiff ℝ ∞ g) {G : ℂ × ℂ → ℂ₂}
    (hG : Differentiable ℂ G) (hgG : ∀ y : E2, g y = G ((y 0 : ℂ), (y 1 : ℂ))) (t : ℝ) (y : E2) :
    HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ * (-(Complex.I * t)) ^ k) • (planeGamma^[k] g) y)
      (cliffordCoordMul idemPlus (g (rotationPlane t y)) +
        cliffordCoordMul idemMinus (g (rotationPlane (-t) y))) := by
  have hP := ((hasSum_angularDerivPlane_iterate hg hG hgG t y).mapL (cliffordCoordMulL 2 idemPlus))
  have hM := ((hasSum_angularDerivPlane_iterate hg hG hgG (-t) y).mapL
    (cliffordCoordMulL 2 idemMinus))
  refine (hP.add hM).congr_fun fun k => ?_
  simp only [ContinuousLinearMap.map_smul_of_tower, cliffordCoordMulL_apply]
  rw [planeGamma_iterate_apply hg]
  rw [← idemPlus_add_idemMinus (((((k.factorial : ℂ))⁻¹ * (-(Complex.I * t)) ^ k) •
    ((-planeE) ^ k) ((angularDerivPlane^[k] g) y))), cliffordCoordMul_smul_right,
    cliffordCoordMul_smul_right, idemPlus_negPlaneE_pow, idemMinus_negPlaneE_pow, smul_smul,
    smul_smul, ← Complex.coe_smul, ← Complex.coe_smul]
  congr 2
  · push_cast
    rw [mul_assoc, ← mul_pow, show -(Complex.I * t) * Complex.I = t by ring_nf; rw [Complex.I_sq]; ring]
    ring
  · push_cast
    rw [mul_assoc, ← mul_pow, show -(Complex.I * t) * -Complex.I = -t by ring_nf; rw [Complex.I_sq]; ring]
    ring

/-- **The kernel of the two-dimensional Clifford–Fourier transform**: for the plane waves
`e^{∓i⟨x, y⟩}` (`ε = ±1`), `exp(−i sπ/2 Γ_y)[e^{−iε⟨x,y⟩}] = exp(sε (y ∧ x))`, `s = ±1`. -/
theorem hasSum_planeGamma_planeWave {s ε : ℝ} (hs : s = 1 ∨ s = -1) (x y : E2) :
    HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ * (-(Complex.I * ((s * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * (ε * ⟪x, y⟫))) • cliffordC 2 1)) y)
      (cliffordC 2 (planeExp (s * ε * wedge12 y x))) := by
  have hc : ContDiff ℝ ∞ (fun y : E2 => Complex.exp (-(Complex.I * (ε * ⟪x, y⟫)))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (innerSL ℝ x).contDiff))).neg
  have hg : ContDiff ℝ ∞ (fun y : E2 => Complex.exp (-(Complex.I * (ε * ⟪x, y⟫))) • cliffordC 2 1) :=
    hc.smul (contDiff_const (c := cliffordC 2 1))
  have hG : Differentiable ℂ (fun z : ℂ × ℂ =>
      Complex.exp (-(Complex.I * (ε * (x 0 * z.1 + x 1 * z.2)))) • cliffordC 2 1) := by fun_prop
  have hgG : ∀ y : E2, Complex.exp (-(Complex.I * (ε * ⟪x, y⟫))) • cliffordC 2 1 =
      (fun z : ℂ × ℂ => Complex.exp (-(Complex.I * (ε * (x 0 * z.1 + x 1 * z.2)))) •
        cliffordC 2 1) ((y 0 : ℂ), (y 1 : ℂ)) := fun y => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    push_cast; ring_nf
  have h := hasSum_planeGamma_iterate hg hG hgG (s * (π / 2)) y
  rw [(rotationPlane_sign_mul_pi_div_two hs y).1, (rotationPlane_sign_mul_pi_div_two hs y).2] at h
  convert h using 1
  have hC : cliffordC 2 (planeExp (s * ε * wedge12 y x)) =
      cliffordMulC (planeExp (s * ε * wedge12 y x)) (cliffordC 2 1) := by
    rw [cliffordMulC_cliffordC, mul_one]
  have hw : ⟪x, s • quarterTurn y⟫ = s * wedge12 y x := by
    rw [real_inner_smul_right, wedge12_eq_inner]
  rw [hC, cliffordMulC_planeExp_eq_idem, ← cliffordCoordMul_smul_right,
    ← cliffordCoordMul_smul_right, inner_neg_right, hw]
  congr 3 <;> push_cast <;> ring_nf

/-! ## `P^±` as elements of `ℂ₂`: Lemma 4.1 -/

theorem cliffordCoordMul_cliffordC_one_right (x : ℂ₂) : cliffordCoordMul x (cliffordC 2 1) = x := by
  rw [cliffordCoordMul_cliffordC_right]
  have h1 : cliffordMulRightC (1 : EuclideanCliffordAlgebra 2) = ContinuousLinearMap.id ℂ _ := by
    refine ContinuousLinearMap.coe_injective (cliffordCoordVec_linearMap_ext fun a => ?_)
    simp [cliffordMulRightC_cliffordC]
  rw [h1]; rfl

/-- **[BDeSS06, Lemma 4.1 (i)]**: `P^+ + P^− = 1`, `(P^±)² = P^±`, `P^+P^− = P^−P^+ = 0`; and
`P^±` are self-adjoint, `(P^±)† = P^±`. -/
theorem idem_relations :
    idemPlus + idemMinus = cliffordC 2 1 ∧
      cliffordCoordMul idemPlus idemPlus = idemPlus ∧
      cliffordCoordMul idemMinus idemMinus = idemMinus ∧
      cliffordCoordMul idemPlus idemMinus = 0 ∧ cliffordCoordMul idemMinus idemPlus = 0 ∧
      cliffordDagger 2 idemPlus = idemPlus ∧ cliffordDagger 2 idemMinus = idemMinus := by
  have hP : idemPlus = cliffordCoordMul idemPlus (cliffordC 2 1) :=
    (cliffordCoordMul_cliffordC_one_right _).symm
  have hM : idemMinus = cliffordCoordMul idemMinus (cliffordC 2 1) :=
    (cliffordCoordMul_cliffordC_one_right _).symm
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [idemPlus, idemMinus, ← smul_add]; module
  · nth_rewrite 2 [hP]
    rw [idemPlus_idemPlus, ← hP]
  · nth_rewrite 2 [hM]
    rw [idemMinus_idemMinus, ← hM]
  · rw [hM, idemPlus_idemMinus]
  · rw [hP, idemMinus_idemPlus]
  · rw [idemPlus, cliffordDagger_smul, map_add, cliffordDagger_smul, cliffordDagger_cliffordC,
      cliffordDagger_cliffordC, cliffordConj_one, cliffordConj_bivector12, map_neg]
    simp [smul_add, Complex.conj_I, smul_neg, neg_smul]
    rw [h2]
  · rw [idemMinus, cliffordDagger_smul, map_sub, cliffordDagger_smul, cliffordDagger_cliffordC,
      cliffordDagger_cliffordC, cliffordConj_one, cliffordConj_bivector12, map_neg]
    simp [smul_sub, Complex.conj_I, smul_neg, neg_smul]
    rw [h2]

/-- **[BDeSS06, Lemma 4.1 (ii)–(iii)]**: `P^+ (ie₁₂)ᵏ = P^+`, `P^+ e₁₂ᵏ = (−i)ᵏ P^+`,
`P^− (ie₁₂)ᵏ = (−1)ᵏ P^−`, `P^− e₁₂ᵏ = iᵏ P^−`. -/
theorem idem_bivector12_pow (k : ℕ) :
    cliffordCoordMul idemPlus (Complex.I ^ k • cliffordC 2 (bivector12 ^ k)) = idemPlus ∧
      cliffordCoordMul idemPlus (cliffordC 2 (bivector12 ^ k)) = (-Complex.I) ^ k • idemPlus ∧
      cliffordCoordMul idemMinus (Complex.I ^ k • cliffordC 2 (bivector12 ^ k)) =
        (-1 : ℂ) ^ k • idemMinus ∧
      cliffordCoordMul idemMinus (cliffordC 2 (bivector12 ^ k)) = Complex.I ^ k • idemMinus := by
  have hE : ∀ k : ℕ, cliffordC 2 (bivector12 ^ (k + 1)) = planeE (cliffordC 2 (bivector12 ^ k)) :=
    fun k => by rw [pow_succ', cliffordMulC_cliffordC]
  have hP : ∀ k : ℕ, cliffordCoordMul idemPlus (cliffordC 2 (bivector12 ^ k)) =
      (-Complex.I) ^ k • idemPlus := by
    intro k
    induction k with
    | zero => simp [cliffordCoordMul_cliffordC_one_right]
    | succ k ih => rw [hE, cliffordCoordMul_idemPlus_planeE, ih, smul_smul, pow_succ']
  have hM : ∀ k : ℕ, cliffordCoordMul idemMinus (cliffordC 2 (bivector12 ^ k)) =
      Complex.I ^ k • idemMinus := by
    intro k
    induction k with
    | zero => simp [cliffordCoordMul_cliffordC_one_right]
    | succ k ih => rw [hE, cliffordCoordMul_idemMinus_planeE, ih, smul_smul, pow_succ']
  refine ⟨?_, hP k, ?_, hM k⟩
  · rw [cliffordCoordMul_smul_right, hP, smul_smul, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg,
      one_pow, one_smul]
  · rw [cliffordCoordMul_smul_right, hM, smul_smul, ← mul_pow, Complex.I_mul_I]

/-! ## `√𝓕_{𝓗^±}`, `exp(∓iπ/2 Γ)` and the integral representation -/

variable {m : ℕ} in
/-- **[BDeSS06, §3]**: with `√𝓕_{𝓗^±} = exp(−iπ/4 (𝓗 ± Γ))`, `√𝓕_{𝓗^+} √𝓕_{𝓗^−} = 𝓕` and
`(√𝓕_{𝓗^±})² = 𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ))`, in any dimension `m`. -/
theorem cliffordSpectralExp_sqrt (hm : 0 < m) (σ : ℝ) :
    (cliffordSpectralExp hm (fun i => oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 4)).comp
      (cliffordSpectralExp hm (fun i => oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 4)) = fourierL2 m ∧
    (cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 4)).comp
      (cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 4)) =
      cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 2) := by
  refine ⟨?_, ?_⟩
  · rw [cliffordSpectralExp_comp hm (κ := oscillatorEigen) (t'' := π / 2) fun i => by ring,
      fourierL2_eq_oscillatorExp hm, oscillatorExp]
  · exact cliffordSpectralExp_comp hm fun i => by ring

/-- **[BDeSS06, §3]**: `𝓕_{𝓗^±} = exp(∓iπ/2 Γ) 𝓕 = 𝓕 exp(∓iπ/2 Γ)` on `L²(ℝ²; ℂ₂)`. -/
theorem planeCliffordFourierL2_eq_gamma_comp (σ : ℝ) :
    planeCliffordFourierL2 σ = (cliffordSpectralExp two_pos
        (fun i => cliffordHermiteGammaEigenvalue 2 i.2 i.1) (σ * (π / 2))).comp (fourierL2 2) ∧
      planeCliffordFourierL2 σ = (fourierL2 2).comp (cliffordSpectralExp two_pos
        (fun i => cliffordHermiteGammaEigenvalue 2 i.2 i.1) (σ * (π / 2))) := by
  rw [cliffordSpectralExp_gamma_two]
  exact planeCliffordFourierL2_eq_comp σ

/-- **[BDeSS06, §3–4]**: the integral representation
`𝓕_{𝓗^±}[f](y) = (1/2π) ∫ exp(∓iπ/2 Γ_y)[e^{−i⟨x,y⟩}] f(x) dx`, the kernel being
`exp(∓iπ/2 Γ_y)[e^{−i⟨x,y⟩}] = exp(±(y ∧ x))`. -/
theorem planeCliffordFourierL2_integral_representation {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (φ : CliffordSchwartz 2) :
    (∀ x y : E2, HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ *
        (-(Complex.I * ((σ * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y) (cliffordC 2 (planeExp (σ * wedge12 y x)))) ∧
      ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = (fun y => (2 * π)⁻¹ • ∫ x,
          cliffordMulC (planeExp (σ * wedge12 y x)) (φ x)) ∧
        planeCliffordFourierL2 σ (φ.toLp 2) = ψ.toLp 2 := by
  refine ⟨fun x y => ?_, planeCliffordFourierL2_toLp_eq_integral hσ φ⟩
  have h := hasSum_planeGamma_planeWave (ε := 1) hσ x y
  rwa [mul_one] at h

/-! ## The exponential series of a bivector -/

variable {m : ℕ} in
/-- **`exp(t I) = cos t + I sin t` for `I² = −1`**, as the exponential series in `ℂ_m`. -/
theorem hasSum_cliffordC_exp_of_mul_self (u : EuclideanCliffordAlgebra m) (hu : u * u = -1)
    (t : ℝ) :
    HasSum (fun k : ℕ => cliffordC m ((k.factorial : ℝ)⁻¹ • (t • u) ^ k))
      (cliffordC m (Real.cos t • 1 + Real.sin t • u)) := by
  have hu2 : ∀ j : ℕ, u ^ (2 * j) = ((-1 : ℝ) ^ j) • (1 : EuclideanCliffordAlgebra m) := by
    intro j
    rw [pow_mul, sq, hu]
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, pow_succ]; simp
  have he : HasSum (fun j : ℕ => cliffordC m (((2 * j).factorial : ℝ)⁻¹ • (t • u) ^ (2 * j)))
      (Real.cos t • cliffordC m 1) := by
    refine ((Real.hasSum_cos t).smul_const (cliffordC m 1)).congr_fun fun j => ?_
    rw [smul_pow, hu2, smul_smul, smul_smul, map_smul]
    congr 1
    ring
  have ho : HasSum (fun j : ℕ => cliffordC m (((2 * j + 1).factorial : ℝ)⁻¹ •
      (t • u) ^ (2 * j + 1))) (Real.sin t • cliffordC m u) := by
    refine ((Real.hasSum_sin t).smul_const (cliffordC m u)).congr_fun fun j => ?_
    rw [smul_pow, pow_succ u, hu2, smul_mul_assoc, one_mul, smul_smul, smul_smul, map_smul]
    congr 1
    ring
  rw [map_add, map_smul, map_smul]
  exact HasSum.even_add_odd (f := fun k : ℕ => cliffordC m ((k.factorial : ℝ)⁻¹ • (t • u) ^ k)) he ho

/-- **`exp(t e₁₂) = cos t + e₁₂ sin t`**, the exponential series. -/
theorem hasSum_planeExp (t : ℝ) :
    HasSum (fun k : ℕ => cliffordC 2 ((k.factorial : ℝ)⁻¹ • (t • bivector12) ^ k))
      (cliffordC 2 (planeExp t)) :=
  hasSum_cliffordC_exp_of_mul_self bivector12 bivector12_mul_self t

/-- **The bivector `y ∧ x = ½(yx − xy)` in the plane**: `y ∧ x = (y₁x₂ − y₂x₁) e₁₂`. -/
theorem wedge_eq_wedge12_smul (y x : E2) :
    wedgeBivector (WithLp.ofLp y) (WithLp.ofLp x) = wedge12 y x • bivector12 := by
  rw [wedgeBivector]
  have hg : ∀ i : Fin 2, CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector i) =
      euclideanCliffordGenerator i := fun i => rfl
  rw [ι_eq_sum_smul_generator (WithLp.ofLp y), ι_eq_sum_smul_generator (WithLp.ofLp x)]
  have h01 : euclideanCliffordGenerator (0 : Fin 2) * euclideanCliffordGenerator 1 = bivector12 :=
    rfl
  simp only [hg, Fin.sum_univ_two, add_mul, mul_add, smul_mul_smul_comm,
    euclideanCliffordGenerator_sq, gen_one_mul_gen_zero_eq_neg_bivector12, h01]
  rw [wedge12_apply]
  module

variable {m : ℕ} in
/-- `|x ∧ y| = √(|x|²|y|² − ⟨x, y⟩²)`. -/
def wedgeBivectorNorm (x y : Fin m → ℝ) : ℝ :=
  √(dotProduct x x * dotProduct y y - dotProduct x y ^ 2)

variable {m : ℕ} in
/-- **[BDeSS06, Remark 4.2]**, the co-axial kernel: writing `x ∧ y = |x ∧ y| I`,
`|x ∧ y|² = |x|²|y|² − ⟨x, y⟩²`, one has `I² = −1` and
`exp(x ∧ y) = cos|x ∧ y| + I sin|x ∧ y|`. -/
theorem hasSum_exp_wedge (x y : Fin m → ℝ) (hr : 0 < wedgeBivectorNorm x y) :
    ((wedgeBivectorNorm x y)⁻¹ • wedgeBivector x y) * ((wedgeBivectorNorm x y)⁻¹ • wedgeBivector x y) =
        -1 ∧
      HasSum (fun k : ℕ => cliffordC m ((k.factorial : ℝ)⁻¹ • wedgeBivector x y ^ k))
        (cliffordC m (Real.cos (wedgeBivectorNorm x y) • 1 +
          Real.sin (wedgeBivectorNorm x y) • ((wedgeBivectorNorm x y)⁻¹ • wedgeBivector x y))) := by
  set r := wedgeBivectorNorm x y
  have hD : 0 < dotProduct x x * dotProduct y y - dotProduct x y ^ 2 := by
    by_contra h
    have : r = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 h)
    linarith
  have hI : (r⁻¹ • wedgeBivector x y) * (r⁻¹ • wedgeBivector x y) = -1 := by
    rw [smul_mul_smul_comm, wedgeBivector_mul_self, Algebra.algebraMap_eq_smul_one, smul_smul]
    have hr2 : r ^ 2 = dotProduct x x * dotProduct y y - dotProduct x y ^ 2 := Real.sq_sqrt hD.le
    rw [show r⁻¹ * r⁻¹ * -(dotProduct x x * dotProduct y y - dotProduct x y ^ 2) = -1 by
      rw [← hr2]; field_simp, neg_one_smul]
  refine ⟨hI, ?_⟩
  have h := hasSum_cliffordC_exp_of_mul_self (r⁻¹ • wedgeBivector x y) hI r
  rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h

/-! ## Statements in the paper's form -/

theorem planeE_idemPlus : planeE idemPlus = (-Complex.I) • idemPlus := by
  rw [idemPlus, map_smul, map_add, map_smul, cliffordMulC_cliffordC, cliffordMulC_cliffordC, mul_one,
    bivector12_mul_self, map_neg]
  have hI : Complex.I • Complex.I • cliffordC 2 bivector12 = -cliffordC 2 bivector12 := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  linear_combination (norm := module) (2⁻¹ : ℂ) • hI

theorem planeE_idemMinus : planeE idemMinus = Complex.I • idemMinus := by
  rw [idemMinus, map_smul, map_sub, map_smul, cliffordMulC_cliffordC, cliffordMulC_cliffordC, mul_one,
    bivector12_mul_self, map_neg]
  have hI : Complex.I • Complex.I • cliffordC 2 bivector12 = -cliffordC 2 bivector12 := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  linear_combination (norm := module) (2⁻¹ : ℂ) • hI

/-- **[BDeSS06, Lemma 4.1 (ii)]**: `P^+(ie₁₂) = P^+`, `P^+ i = P^+(−e₁₂) = (−e₁₂)P^+`,
`P^−(ie₁₂) = −P^−`, `P^− i = P^− e₁₂ = e₁₂ P^−`. -/
theorem idem_bivector12 :
    cliffordCoordMul idemPlus (Complex.I • cliffordC 2 bivector12) = idemPlus ∧
      cliffordCoordMul idemPlus (Complex.I • cliffordC 2 1) =
        cliffordCoordMul idemPlus (-cliffordC 2 bivector12) ∧
      cliffordCoordMul idemPlus (-cliffordC 2 bivector12) =
        cliffordCoordMul (-cliffordC 2 bivector12) idemPlus ∧
      cliffordCoordMul idemMinus (Complex.I • cliffordC 2 bivector12) = -idemMinus ∧
      cliffordCoordMul idemMinus (Complex.I • cliffordC 2 1) =
        cliffordCoordMul idemMinus (cliffordC 2 bivector12) ∧
      cliffordCoordMul idemMinus (cliffordC 2 bivector12) =
        cliffordCoordMul (cliffordC 2 bivector12) idemMinus := by
  have hp := idem_bivector12_pow 1
  simp only [pow_one] at hp
  have hneg : ∀ x : ℂ₂, cliffordCoordMul x (-cliffordC 2 bivector12) =
      -cliffordCoordMul x (cliffordC 2 bivector12) := fun x => by simp [cliffordCoordMul]
  have hnegl : ∀ x : ℂ₂, cliffordCoordMul (-cliffordC 2 bivector12) x =
      -cliffordCoordMul (cliffordC 2 bivector12) x := fun x => by
    rw [← map_neg, cliffordCoordMul_cliffordC_left, cliffordCoordMul_cliffordC_left, cliffordMulC_neg]
    rfl
  have h1P : cliffordCoordMul idemPlus (Complex.I • cliffordC 2 1) = Complex.I • idemPlus := by
    rw [cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_one_right]
  have h1M : cliffordCoordMul idemMinus (Complex.I • cliffordC 2 1) = Complex.I • idemMinus := by
    rw [cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_one_right]
  refine ⟨hp.1, ?_, ?_, by simpa using hp.2.2.1, ?_, ?_⟩
  · rw [h1P, hneg, hp.2.1]; simp
  · rw [hneg, hnegl, hp.2.1, cliffordCoordMul_cliffordC_left, planeE_idemPlus]
  · rw [h1M, hp.2.2.2]
  · rw [hp.2.2.2, cliffordCoordMul_cliffordC_left, planeE_idemMinus]

/-- **[BDeSS06, Lemma 4.3]**: `P^+ e^{−i(x₂y₁ − x₁y₂)} = P^+ exp(y ∧ x)` and
`P^− e^{−i(x₁y₂ − x₂y₁)} = P^− exp(y ∧ x)`. -/
theorem idem_cexp_eq_planeExp (x y : E2) :
    cliffordCoordMul idemPlus (Complex.exp (-(Complex.I * (x 1 * y 0 - x 0 * y 1))) • cliffordC 2 1) =
        cliffordCoordMul idemPlus (cliffordC 2 (planeExp (wedge12 y x))) ∧
      cliffordCoordMul idemMinus (Complex.exp (-(Complex.I * (x 0 * y 1 - x 1 * y 0))) •
        cliffordC 2 1) = cliffordCoordMul idemMinus (cliffordC 2 (planeExp (wedge12 y x))) := by
  have hC : cliffordC 2 (planeExp (wedge12 y x)) =
      cliffordMulC (planeExp (wedge12 y x)) (cliffordC 2 1) := by
    rw [cliffordMulC_cliffordC, mul_one]
  rw [hC, idemPlus_planeExp, idemMinus_planeExp, cliffordCoordMul_smul_right,
    cliffordCoordMul_smul_right]
  constructor <;> congr 2 <;> simp only [wedge12_apply] <;> push_cast <;> ring

/-- **[BDeSS06, Lemma 4.2]** at the right angles: `R^+ f(y₁, y₂) = f(−y₂, y₁)`,
`R^− f(y₁, y₂) = f(y₂, −y₁)`, for `f` the restriction of an entire function on `ℂ²`. -/
theorem hasSum_angularDerivPlane_iterate_pi_div_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : E2 → F} (hf : ContDiff ℝ ∞ f) {G : ℂ × ℂ → F}
    (hG : Differentiable ℂ G) (hfG : ∀ y : E2, f y = G ((y 0 : ℂ), (y 1 : ℂ))) (y : E2) :
    HasSum (fun k : ℕ => ((π / 2) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
        (f !₂[-y 1, y 0]) ∧
      HasSum (fun k : ℕ => ((-(π / 2)) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
        (f !₂[y 1, -y 0]) := by
  have h1 : rotationPlane (π / 2) y = !₂[-y 1, y 0] := by
    rw [rotationPlane_pi_div_two]; ext i; fin_cases i <;> simp
  have h2 : rotationPlane (-(π / 2)) y = !₂[y 1, -y 0] := by
    rw [rotationPlane_neg_pi_div_two]; ext i; fin_cases i <;> simp
  rw [← h1, ← h2]
  exact ⟨hasSum_angularDerivPlane_iterate hf hG hfG _ y, hasSum_angularDerivPlane_iterate hf hG hfG _ y⟩

/-- **[BDeSS06, (1)]**: termwise, since `−iπ/2 Γ = iπ/2 e₁₂ L₁₂`,
`(1/k!)(−iπ/2)ᵏ Γᵏ g = P^+ (1/k!)(iπ/2 e₁₂)ᵏ L₁₂ᵏ g + P^− (1/k!)(iπ/2 e₁₂)ᵏ L₁₂ᵏ g`; and
(the step to (2)) `P^+ (iπ/2 e₁₂)ᵏ = P^+ (π/2)ᵏ`, `P^− (iπ/2 e₁₂)ᵏ = P^− (−π/2)ᵏ`. -/
theorem planeGamma_series_term {g : E2 → ℂ₂} (hg : ContDiff ℝ ∞ g) (k : ℕ) (y : E2) :
    (((k.factorial : ℂ))⁻¹ * (-(Complex.I * (π / 2 : ℝ))) ^ k) • (planeGamma^[k] g) y =
        cliffordCoordMul idemPlus ((((k.factorial : ℂ))⁻¹ * (Complex.I * (π / 2 : ℝ)) ^ k) •
          (planeE ^ k) ((angularDerivPlane^[k] g) y)) +
        cliffordCoordMul idemMinus ((((k.factorial : ℂ))⁻¹ * (Complex.I * (π / 2 : ℝ)) ^ k) •
          (planeE ^ k) ((angularDerivPlane^[k] g) y)) ∧
      cliffordCoordMul idemPlus ((((k.factorial : ℂ))⁻¹ * (Complex.I * (π / 2 : ℝ)) ^ k) •
          (planeE ^ k) ((angularDerivPlane^[k] g) y)) =
        cliffordCoordMul idemPlus (((π / 2) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] g) y) ∧
      cliffordCoordMul idemMinus ((((k.factorial : ℂ))⁻¹ * (Complex.I * (π / 2 : ℝ)) ^ k) •
          (planeE ^ k) ((angularDerivPlane^[k] g) y)) =
        cliffordCoordMul idemMinus (((-(π / 2)) ^ k / k.factorial : ℝ) •
          (angularDerivPlane^[k] g) y) := by
  have hPE : ∀ (j : ℕ) (v : ℂ₂), cliffordCoordMul idemPlus ((planeE ^ j) v) =
      (-Complex.I) ^ j • cliffordCoordMul idemPlus v := by
    intro j v
    induction j generalizing v with
    | zero => simp
    | succ j ih => rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        cliffordCoordMul_idemPlus_planeE, smul_smul, pow_succ]
  have hME : ∀ (j : ℕ) (v : ℂ₂), cliffordCoordMul idemMinus ((planeE ^ j) v) =
      Complex.I ^ j • cliffordCoordMul idemMinus v := by
    intro j v
    induction j generalizing v with
    | zero => simp
    | succ j ih => rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        cliffordCoordMul_idemMinus_planeE, smul_smul, pow_succ]
  refine ⟨?_, ?_, ?_⟩
  · have hneg : ∀ (j : ℕ) (v : ℂ₂), ((-planeE) ^ j) v = (-1 : ℂ) ^ j • (planeE ^ j) v := by
      intro j v
      induction j generalizing v with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, neg_apply, map_smul,
          pow_succ' planeE, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ, mul_neg_one, neg_smul]
    rw [idemPlus_add_idemMinus, planeGamma_iterate_apply hg, hneg, smul_smul]
    congr 1
    rw [mul_assoc, ← mul_pow]
    ring_nf
  · rw [cliffordCoordMul_smul_right, hPE, smul_smul, ← Complex.coe_smul,
      cliffordCoordMul_smul_right]
    congr 1
    push_cast
    rw [mul_assoc, ← mul_pow, show Complex.I * (π / 2 : ℂ) * -Complex.I = π / 2 by
      ring_nf; rw [Complex.I_sq]; ring]
    ring
  · rw [cliffordCoordMul_smul_right, hME, smul_smul, ← Complex.coe_smul,
      cliffordCoordMul_smul_right]
    congr 1
    push_cast
    rw [mul_assoc, ← mul_pow, show Complex.I * (π / 2 : ℂ) * Complex.I = -(π / 2) by
      ring_nf; rw [Complex.I_sq]; ring]
    ring

/-- **[BDeSS06, §2]**: `xy = x · y + x ∧ y`, `x · y = −⟨x, y⟩`, `x ∧ y = ½(xy − yx)`. -/
theorem ι_mul_ι_eq_dot_add_wedge {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      (-dotProduct x y) • (1 : EuclideanCliffordAlgebra m) +
        (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
          CliffordAlgebra.ι (euclideanQuadraticForm m) y *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) := by
  have h := ι_mul_ι_add_ι_mul_ι x y
  rw [Algebra.algebraMap_eq_smul_one] at h
  have hYX : CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-2 * dotProduct x y) • 1 - CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y := by rw [← h]; abel
  rw [hYX]
  module

/-- **[BDeSS06]'s normalization**: `𝓕_{𝓗^+} = −i 𝓕_{𝓗^+}^{[BDeSS05b]}`,
`𝓕_{𝓗^−} = i 𝓕_{𝓗^−}^{[BDeSS05b]}`, i.e. `exp(∓iπ/2 Γ)𝓕 = e^{∓iπ/2} exp(∓iπ/2 (Γ − 1))𝓕`. -/
theorem planeCliffordFourierL2_eq_smul :
    planeCliffordFourierL2 1 = (-Complex.I) • cliffordFourierPlus two_pos ∧
      planeCliffordFourierL2 (-1) = Complex.I • cliffordFourierMinus two_pos :=
  ⟨planeCliffordFourierL2_one, planeCliffordFourierL2_neg_one⟩

/-- **[BDeSS06, Theorem 5.1]**: for `f ∈ L₁(ℝ²; ℂ₂)`, `𝓕_{𝓗^±}[f] ∈ L_∞ ∩ C₀` and
`‖𝓕_{𝓗^±}[f]‖_∞ ≤ (4/π) ‖f‖₁`. -/
theorem planeCliffordFourier_integrable {f : E2 → ℂ₂} (hf : Integrable f) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    MemLp (planeCliffordFourier σ f) ⊤ volume ∧ Continuous (planeCliffordFourier σ f) ∧
      Tendsto (planeCliffordFourier σ f) (cocompact E2) (𝓝 0) ∧
      ∀ y, ‖planeCliffordFourier σ f y‖ ≤ 4 / π * ∫ x, ‖f x‖ := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨memLp_top_planeCliffordFourier hf σ, continuous_planeCliffordFourier hf σ,
    tendsto_planeCliffordFourier_cocompact hf hσ0, fun y => ?_⟩
  refine (norm_planeCliffordFourier_le σ f y).trans ?_
  have hI : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun x => norm_nonneg _
  have : (2 * π)⁻¹ ≤ 4 / π := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    rw [div_eq_mul_inv, mul_inv, inv_inv]
    nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_right this hI

/-- **The Clifford–Fourier transform acting from the right**,
`[g]𝓕_σ(y) = (1/2π) ∫ g(x) exp(σ (y ∧ x)) dx`. -/
def planeCliffordFourierRight (σ : ℝ) (g : E2 → ℂ₂) (y : E2) : ℂ₂ :=
  (2 * π)⁻¹ • ∫ x, cliffordMulRightC (planeExp (σ * wedge12 y x)) (g x)

/-- **[BDeSS06, Remark 5.1 (2)]**: `(𝓕_{𝓗^±}[f])†(y) = [f†]𝓕_{𝓗^∓}(y)`. -/
theorem cliffordDagger_planeCliffordFourier_eq_right {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ)
    (y : E2) :
    cliffordDagger 2 (planeCliffordFourier σ f y) =
      planeCliffordFourierRight (-σ) (fun x => cliffordDagger 2 (f x)) y := by
  rw [cliffordDagger_planeCliffordFourier hf, planeCliffordFourierRight]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [wedge12_swap y x]
  ring_nf

/-- `𝓕_{𝓗^−}` has the kernel `exp(x ∧ y)`: `𝓕_{−1}[f](y) = (1/2π) ∫ exp(x ∧ y) f(x) dx`. -/
theorem planeCliffordFourier_neg_one (f : E2 → ℂ₂) (y : E2) :
    planeCliffordFourier (-1) f y =
      (2 * π)⁻¹ • ∫ x, cliffordMulC (planeExp (wedge12 x y)) (f x) := by
  simp only [planeCliffordFourier]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [wedge12_swap y x, neg_one_mul]

/-- **[BDeSS06, §4.2]**: the integral representation of `𝓕_{𝓗^−}` on `𝓢`, with the kernel
`exp(iπ/2 Γ_y)[e^{−i⟨x,y⟩}] = exp(−(y ∧ x)) = exp(x ∧ y)`. -/
theorem planeCliffordFourierL2_neg_one_integral (φ : CliffordSchwartz 2) :
    (∀ x y : E2, HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ *
        (-(Complex.I * ((-1 * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y) (cliffordC 2 (planeExp (wedge12 x y)))) ∧
      ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = (fun y => (2 * π)⁻¹ • ∫ x,
          cliffordMulC (planeExp (wedge12 x y)) (φ x)) ∧
        planeCliffordFourierL2 (-1) (φ.toLp 2) = ψ.toLp 2 := by
  obtain ⟨h1, ψ, h2, h3⟩ := planeCliffordFourierL2_integral_representation (Or.inr rfl) φ
  refine ⟨fun x y => ?_, ψ, ?_, h3⟩
  · have := h1 x y
    rwa [show -1 * wedge12 y x = wedge12 x y by rw [wedge12_swap y x]; ring] at this
  · rw [h2]
    funext y
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [wedge12_swap y x]
    ring_nf

/-- **[BDeSS06, Proposition 5.2]**: the inverse `exp(iπ/2 (𝓗 ± Γ)) = exp(±iπ/2 Γ) 𝓕^{−1}` of
`𝓕_{𝓗^±}` is `𝓕_{𝓗^±}`, with the kernel `exp(±iπ/2 Γ_y)[e^{i⟨x,y⟩}] = exp(±(y ∧ x))`. -/
theorem planeCliffordFourierL2_inverse {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    cliffordSpectralExp two_pos
        (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue 2 i.2 i.1) (-(π / 2)) =
      planeCliffordFourierL2 σ ∧
    (∀ x y : E2, HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ *
        (-(Complex.I * ((-σ * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((-1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y) (cliffordC 2 (planeExp (σ * wedge12 y x)))) := by
  refine ⟨?_, fun x y => ?_⟩
  · set E := cliffordSpectralExp two_pos
      (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue 2 i.2 i.1) (-(π / 2))
    have hEF : E.comp (planeCliffordFourierL2 σ) = ContinuousLinearMap.id ℂ _ := by
      rw [planeCliffordFourierL2, cliffordSpectralExp_comp two_pos (κ := fun _ => 0) (t'' := 0)
        fun i => by ring, cliffordSpectralExp_zero]
    calc E = E.comp ((planeCliffordFourierL2 σ).comp (planeCliffordFourierL2 σ)) := by
          rw [planeCliffordFourierL2_comp_self hσ]; rfl
      _ = (E.comp (planeCliffordFourierL2 σ)).comp (planeCliffordFourierL2 σ) := rfl
      _ = planeCliffordFourierL2 σ := by rw [hEF]; rfl
  · have hs : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
    have h := hasSum_planeGamma_planeWave (ε := -1) hs x y
    rwa [mul_neg_one, neg_neg] at h

/-- **[BDeSS06, Theorem 5.3]**: `𝓕_{𝓗^±}` is a homeomorphism of the right `ℂ₂`-module
`𝓢(ℝ²; ℂ₂)`. -/
theorem exists_planeCliffordFourierSchwartzEquiv {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ e : CliffordSchwartz 2 ≃L[ℂ] CliffordSchwartz 2,
      (∀ φ, (e φ : E2 → ℂ₂) = planeCliffordFourier σ φ) ∧ e.symm = e ∧
      ∀ (lam : ℂ₂) (φ : CliffordSchwartz 2),
        e (schwartzRightMulOp lam φ) = schwartzRightMulOp lam (e φ) :=
  ⟨planeCliffordFourierSchwartzEquiv hσ, fun φ => funext (planeCliffordFourierSchwartz_apply hσ φ),
    ContinuousLinearEquiv.ext (funext fun _ => rfl), planeCliffordFourierSchwartz_rightMul σ⟩

/-- **[BDeSS06, §5.3]**: `‖φ‖₂² = [(φ, φ)₂]₀ = ∫ |φ|²` on `𝓢(ℝ²; ℂ₂)`. -/
theorem norm_toLp_sq_eq (φ : CliffordSchwartz 2) :
    ((‖φ.toLp 2 (volume : Measure E2)‖ ^ 2 : ℝ) : ℂ) =
        (∫ y, cliffordCoordMul (cliffordDagger 2 (φ y)) (φ y)) ∅ ∧
      ‖φ.toLp 2 (volume : Measure E2)‖ ^ 2 = ∫ y, ‖φ y‖ ^ 2 := by
  rw [norm_toLp_two_sq]
  exact ⟨integral_norm_sq_eq_integral_dagger_mul φ, rfl⟩

/-- **[BDeSS06, (4)–(5)]**: `𝓕_{𝓗^+}[f](y) = P^+ 𝓕[f](e₁₂y) + P^− 𝓕[f](−e₁₂y)` and
`𝓕_{𝓗^−}[f](y) = P^+ 𝓕[f](−e₁₂y) + P^− 𝓕[f](e₁₂y)`. -/
theorem planeCliffordFourier_eq_fourier_pm {f : E2 → ℂ₂} (hf : Integrable f) (y : E2) :
    planeCliffordFourier 1 f y =
        cliffordCoordMul idemPlus (unitaryFourierIntegral f (quarterTurn y)) +
          cliffordCoordMul idemMinus (unitaryFourierIntegral f (-quarterTurn y)) ∧
      planeCliffordFourier (-1) f y =
        cliffordCoordMul idemPlus (unitaryFourierIntegral f (-quarterTurn y)) +
          cliffordCoordMul idemMinus (unitaryFourierIntegral f (quarterTurn y)) := by
  rw [planeCliffordFourier_eq_fourier hf, planeCliffordFourier_eq_fourier hf]
  simp [neg_smul]

/-- **[BDeSS06, §5.5]**: `P^+ e^{iβ} = P^+ exp(−β e₁₂)`. -/
theorem idemPlus_cexp_I (β : ℝ) (v : ℂ₂) :
    cliffordCoordMul idemPlus (Complex.exp (Complex.I * β) • v) =
      cliffordCoordMul idemPlus (cliffordMulC (planeExp (-β)) v) := by
  rw [idemPlus_planeExp, cliffordCoordMul_smul_right]
  congr 2; push_cast; ring

/-! ## Remark 5.1 (2): the conjugation is not the transform of the conjugate -/

theorem conj_planeBox (a b c d : ℝ) (x : E2) :
    starRingEnd ℂ (planeBox a b c d x) = planeBox a b c d x := by
  simp only [planeBox, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

/-- **[BDeSS06, Remark 5.1 (2)]**: since `ℂ₂` is not commutative, `(𝓕_{𝓗^±}[f])† = 𝓕_{𝓗^∓}[f†]`
fails: for `f = e₁ 1_{[0,1]²}` the two sides differ at `y = (π, π/2)`. -/
theorem not_forall_cliffordDagger_planeCliffordFourier {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ¬ ∀ f : E2 → ℂ₂, Integrable f → ∀ y : E2,
      cliffordDagger 2 (planeCliffordFourier σ f y) =
        planeCliffordFourier (-σ) (fun x => cliffordDagger 2 (f x)) y := by
  intro h
  set e0 := euclideanCliffordGenerator (0 : Fin 2)
  set y : E2 := !₂[π, π / 2]
  have hy0 : y 0 ≠ 0 := by simp [y, Real.pi_ne_zero]
  have hy1 : y 1 ≠ 0 := by simp [y, Real.pi_ne_zero]
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hf := (integrable_planeBox 0 1 0 1).smul_const (cliffordC 2 e0)
  have hdag : (fun x => cliffordDagger 2 (planeBox 0 1 0 1 x • cliffordC 2 e0)) =
      fun x => planeBox 0 1 0 1 x • (-cliffordC 2 e0) := by
    funext x
    rw [cliffordDagger_smul, conj_planeBox, cliffordDagger_cliffordC_generator]
  have e := h _ hf y
  rw [hdag, planeCliffordFourier_planeBox zero_le_one zero_le_one _ hσ hy0 hy1,
    planeCliffordFourier_planeBox zero_le_one zero_le_one _ hσ' hy0 hy1, cliffordDagger_smul,
    Complex.conj_ofReal, cliffordMulC_cliffordC, cliffordDagger_cliffordC, ← map_neg,
    cliffordMulC_cliffordC] at e
  have hc : ((((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    have := Real.pi_pos
    simp [y, Real.pi_ne_zero]
  have e' := cliffordC_injective (smul_right_injective _ hc e)
  have hv0 : y 0 = π := by simp [y]
  have hv1 : y 1 = π / 2 := by simp [y]
  rw [hv0, hv1] at e'
  have hne : euclideanCliffordGenerator (1 : Fin 2) ≠ 0 := generator_ne_zero 1
  have p0 : planeExp 0 = 1 := planeExp_zero
  have p1 : planeExp (π / 2) = bivector12 := by simp [planeExp]
  have p2 : planeExp (-(π / 2)) = -bivector12 := by simp [planeExp]
  have p3 : planeExp π = -1 := by simp [planeExp]
  have p4 : planeExp (-π) = -1 := by simp [planeExp]
  rcases hσ with rfl | rfl
  · simp only [mul_one, one_mul, mul_zero, zero_mul, neg_zero, neg_mul, neg_neg, p0, p1, p2, p3,
      p4] at e'
    simp only [e0, map_sub, map_neg, cliffordConj_generator, sub_mul, mul_sub, neg_mul, mul_neg,
      one_mul, mul_one, neg_neg, bivector12_mul_gen_zero] at e'
    apply hne
    have h4 : (4 : ℝ) • euclideanCliffordGenerator (1 : Fin 2) = 0 := by
      linear_combination (norm := module) (-1 : ℝ) • e'
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  · simp only [mul_one, one_mul, mul_zero, zero_mul, neg_zero, neg_mul, neg_neg, p0, p1, p2, p3,
      p4] at e'
    simp only [e0, map_sub, map_neg, cliffordConj_generator, sub_mul, mul_sub, neg_mul, mul_neg,
      one_mul, mul_one, bivector12_mul_gen_zero] at e'
    apply hne
    have h4 : (4 : ℝ) • euclideanCliffordGenerator (1 : Fin 2) = 0 := by
      linear_combination (norm := module) e'
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

end CliffordAnalysis

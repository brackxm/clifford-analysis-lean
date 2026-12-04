/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletTransform
public import CliffordAnalysis.Euclidean.MetricCliffordToolbox
public import CliffordAnalysis.FunctionTheory.MetricCliffordForms
public import ClassicalAnalysis.Gaussian.GaussianHarmonicMoments

/-!
# The `g`-Fourier transform

[BDeSS06f, §2.7]: for a metric tensor `G = (g_{jk})` (symmetric, positive definite) the
`g`-Fourier transform of a `ℂ_m`-valued function on `ℝᵐ` (`EuclideanSpace ℝ (Fin m)`, values in
`CliffordCoordVec m`)

`𝓕_g[f](y) = (2π)^{−m/2} ∫ exp(−i⟨x, y⟩_g) f(x) dx`,   `⟨x, y⟩_g = g_{jk}xʲyᵏ`

(`metricCliffordFourier G`); for `G = 1` it is the classical transform `𝓕`.

* `matrixCLE`, `integral_comp_matrixCLE` — **the linear change of variables**
  `∫ g(Ax) dx = |det A|⁻¹ ∫ g`; `cliffordHat_comp_matrixCLE` — `(f ∘ A)^(u) = |det A|⁻¹ f̂(A⁻ᵀu)`;
* `metricCliffordFourier_eq_one` — **`𝓕_g[f](y) = 𝓕[f](Gy)`** (Remark 2.50);
* `metricCliffordFourier_eq_eigen` — **Proposition 2.48**,
  `𝓕_g[f](y) = (λ₁ ⋯ λₘ)^{−1/2} 𝓕[f(AP⁻¹x')](PAᵀy)`;
* `integral_cliffordPairingC_metricCliffordFourier` — **the Parseval formula (2.9)**
  `⟨f, h⟩ = λ₁ ⋯ λₘ ⟨𝓕_g f, 𝓕_g h⟩`, `⟨f, h⟩ = ∫ f†h`, for Schwartz functions;
* `metricCliffordFourier_metricVecC_mul`, `metricCliffordFourier_metricDiracC` — **Proposition
  2.47**, the multiplication rule `𝓕_g[xf] = i∂_y𝓕_g[f]` and the differentiation rule
  `𝓕_g[∂f] = iy𝓕_g[f]`, `x = ∑ eⱼxʲ`, `∂ = ∑ eʲ∂ₓⱼ` in `ℂ_m` (`metricVecC`, `metricDiracC`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap Matrix Module
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-! ## The linear change of variables -/

variable (m) in
/-- The invertible matrix `A` acting on `EuclideanSpace ℝ (Fin m)`, `x ↦ Ax`. -/
def matrixCLE (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0) : E ≃L[ℝ] E :=
  ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).trans ((LinearMap.equivOfDetNeZero (Matrix.toLin' A)
    (by rwa [LinearMap.det_toLin'])).trans
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm)).toContinuousLinearEquiv

theorem matrixCLE_apply (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0) (x : E) :
    matrixCLE m A hA x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := rfl

theorem integral_ofLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Fin m → ℝ) → F) : ∫ x : E, g (WithLp.ofLp x) = ∫ y, g y :=
  (PiLp.volume_preserving_ofLp (Fin m)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurableEmbedding g

/-- **The linear change of variables** `∫ g(Ax) dx = |det A|⁻¹ ∫ g(y) dy`. -/
theorem integral_comp_matrixCLE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.det ≠ 0) (g : E → F) :
    ∫ x, g (matrixCLE m A hA x) = |A.det|⁻¹ • ∫ y, g y := by
  simp only [matrixCLE_apply]
  rw [integral_ofLp (fun y => g (WithLp.toLp 2 (A *ᵥ y))),
    integral_comp_mulVec hA (fun y => g (WithLp.toLp 2 y)),
    ← integral_ofLp (fun y => g (WithLp.toLp 2 y))]

theorem inner_toLp_mulVec (A : Matrix (Fin m) (Fin m) ℝ) (x u : E) :
    ⟪WithLp.toLp 2 (A *ᵥ WithLp.ofLp x), u⟫ = ⟪x, WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp u)⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_mulVec, ← mulVec_transpose]

/-- **`(f ∘ A)^(u) = |det A|⁻¹ f̂(A⁻ᵀu)`**. -/
theorem cliffordHat_comp_matrixCLE {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.det ≠ 0) (f : E → V)
    (u : E) :
    cliffordHat (fun x => f (matrixCLE m A hA x)) u =
      |A.det|⁻¹ • cliffordHat f (WithLp.toLp 2 ((A⁻¹)ᵀ *ᵥ WithLp.ofLp u)) := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  set g : E → V := fun y => Complex.exp (-(Complex.I *
    ⟪y, WithLp.toLp 2 ((A⁻¹)ᵀ *ᵥ WithLp.ofLp u)⟫)) • f y
  have h := integral_comp_matrixCLE hA g
  rw [cliffordHat, cliffordHat, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [g, matrixCLE_apply, inner_toLp_mulVec, mulVec_mulVec,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hU, transpose_one, one_mulVec]

/-- `|det L| = √det G` for `LᵀL = G`. -/
theorem abs_det_eq_sqrt_det {G L : Matrix (Fin m) (Fin m) ℝ} (hL : Lᵀ * L = G) :
    |L.det| = √G.det := by
  rw [← hL, det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-! ## The `g`-Fourier transform -/

variable (G : Matrix (Fin m) (Fin m) ℝ)

/-- **The `g`-Fourier transform** `𝓕_g[f](y) = (2π)^{−m/2} ∫ exp(−i⟨x, y⟩_g) f(x) dx`; for
`G = 1` the classical Fourier transform `𝓕`. -/
def metricCliffordFourier (f : E → V) (y : E) : V :=
  ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x : E, Complex.exp (-(Complex.I *
    metricInner G (WithLp.ofLp x) (WithLp.ofLp y))) • f x

variable {G}

/-- `𝓕_g[f](y) = (2π)^{−m/2} f̂(Gy)`. -/
theorem metricCliffordFourier_eq_cliffordHat (f : E → V) (y : E) :
    metricCliffordFourier G f y =
      ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • cliffordHat f (WithLp.toLp 2 (G *ᵥ WithLp.ofLp y)) := by
  rw [metricCliffordFourier, cliffordHat]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [metricInner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm (G *ᵥ WithLp.ofLp y)]

/-- **Remark 2.50**: `𝓕_g[f](y) = 𝓕[f](Gy)`. -/
theorem metricCliffordFourier_eq_one (f : E → V) (y : E) :
    metricCliffordFourier G f y =
      metricCliffordFourier 1 f (WithLp.toLp 2 (G *ᵥ WithLp.ofLp y)) := by
  rw [metricCliffordFourier_eq_cliffordHat, metricCliffordFourier_eq_cliffordHat, one_mulVec]

/-- **The classical Fourier transform** `𝓕[f](y) = (2π)^{−m/2} ∫ exp(−i∑ⱼxʲyʲ) f(x) dx`. -/
theorem metricCliffordFourier_one (f : E → V) (y : E) :
    metricCliffordFourier 1 f y = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
      ∫ x : E, Complex.exp (-(Complex.I * ∑ j, x j * y j)) • f x := by
  rw [metricCliffordFourier]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [metricInner, dotProduct]

/-- **Proposition 2.48**: for any `L` with `LᵀL = G` (the paper's `L = PAᵀ`, `x' = Lx`),
`𝓕_g[f](y) = (det G)^{−1/2} 𝓕[f(L⁻¹x')](Ly)`. -/
theorem metricCliffordFourier_eq_factor {L : Matrix (Fin m) (Fin m) ℝ} (hL : Lᵀ * L = G)
    (hdet : L.det ≠ 0) (f : E → V) (y : E) :
    metricCliffordFourier G f y = (√G.det)⁻¹ • metricCliffordFourier 1
      (fun x' => f (WithLp.toLp 2 (L⁻¹ *ᵥ WithLp.ofLp x')))
      (WithLp.toLp 2 (L *ᵥ WithLp.ofLp y)) := by
  have hdet' : (L⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  have hU : IsUnit L.det := isUnit_iff_ne_zero.2 hdet
  have hc := cliffordHat_comp_matrixCLE hdet' f (WithLp.toLp 2 (L *ᵥ WithLp.ofLp y))
  simp only [matrixCLE_apply] at hc
  have hinv : ((L⁻¹)⁻¹)ᵀ *ᵥ (L *ᵥ WithLp.ofLp y) = G *ᵥ WithLp.ofLp y := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hU, mulVec_mulVec, hL]
  have hG : 0 < G.det := by
    rw [← hL, det_mul, det_transpose]; exact mul_self_pos.2 hdet
  rw [metricCliffordFourier_eq_cliffordHat, metricCliffordFourier_eq_cliffordHat, one_mulVec,
    WithLp.ofLp_toLp, hc, hinv, det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, inv_inv,
    abs_det_eq_sqrt_det hL, smul_smul, smul_smul]
  congr 1
  have := (Real.sqrt_pos.2 hG).ne'
  field_simp

/-- **Proposition 2.48** in the eigenframe, `L = PAᵀ`, `√det G = √(λ₁ ⋯ λₘ)`:
`𝓕_g[f(xʲ)](yʲ) = (λ₁ ⋯ λₘ)^{−1/2} 𝓕[f(AP⁻¹(x'ʲ))](PAᵀ(yʲ))`. -/
theorem metricCliffordFourier_eq_eigen (hG : G.PosDef) (f : E → V) (y : E) :
    metricCliffordFourier G f y = (√(∏ j, metricEigenvalue hG j))⁻¹ • metricCliffordFourier 1
      (fun x' => f (WithLp.toLp 2 ((metricEigenFactor hG)⁻¹ *ᵥ WithLp.ofLp x')))
      (WithLp.toLp 2 (metricEigenFactor hG *ᵥ WithLp.ofLp y)) := by
  have hL := metricEigenFactor_transpose_mul_self hG
  have hdet : (metricEigenFactor hG).det ≠ 0 := by
    intro h
    have := congrArg det hL
    rw [det_mul, det_transpose, h, mul_zero] at this
    exact (det_pos_of_posDef hG).ne' this.symm
  rw [metricCliffordFourier_eq_factor hL hdet, det_eq_prod_metricEigenvalue hG]

/-! ## The Parseval formula -/

theorem two_pi_rpow_mul_self :
    ((2 * π) ^ (-(m : ℝ) / 2)) * ((2 * π) ^ (-(m : ℝ) / 2)) = ((2 * π) ^ m)⁻¹ := by
  rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  ring_nf

/-- **The Parseval formula (2.9)**, Theorem 2.49: `⟨f, h⟩ = λ₁ ⋯ λₘ ⟨𝓕_g f, 𝓕_g h⟩`,
`⟨f, h⟩ = ∫ f†h`, `λ₁ ⋯ λₘ = det G`, for Schwartz `f`, `h`. -/
theorem integral_cliffordPairingC_metricCliffordFourier (hG : G.PosDef) (f h : 𝓢(E, V)) :
    ∫ x, cliffordPairingC m (f x) (h x) = G.det • ∫ y, cliffordPairingC m
      (metricCliffordFourier G f y) (metricCliffordFourier G h y) := by
  have hdet : G.det ≠ 0 := (det_pos_of_posDef hG).ne'
  simp only [metricCliffordFourier_eq_cliffordHat, cliffordPairingC_real_smul, two_pi_rpow_mul_self]
  have hc := integral_comp_matrixCLE hdet (fun u => cliffordPairingC m
    (cliffordHat f u) (cliffordHat h u))
  simp only [matrixCLE_apply] at hc
  rw [integral_smul, smul_smul, hc, smul_smul, abs_of_pos (det_pos_of_posDef hG),
    ← integral_cliffordPairingC_cliffordHat f h]
  congr 1
  field_simp

/-- **Theorem 2.49** in the eigenvalues: `⟨f, h⟩ = λ₁ ⋯ λₘ ⟨𝓕_g f, 𝓕_g h⟩`. -/
theorem integral_cliffordPairingC_metricCliffordFourier_eigen (hG : G.PosDef) (f h : 𝓢(E, V)) :
    ∫ x, cliffordPairingC m (f x) (h x) = (∏ j, metricEigenvalue hG j) • ∫ y, cliffordPairingC m
      (metricCliffordFourier G f y) (metricCliffordFourier G h y) := by
  rw [← det_eq_prod_metricEigenvalue hG, integral_cliffordPairingC_metricCliffordFourier hG]

/-- **Remark 2.50**, the shorter proof: `∫ (𝓕[f](Gy))† 𝓕[h](Gy) dy =
(λ₁ ⋯ λₘ)^{−1} ∫ (𝓕[f](u))† 𝓕[h](u) du = (λ₁ ⋯ λₘ)^{−1} ⟨f, h⟩`. -/
theorem integral_cliffordPairingC_metricCliffordFourier_one_comp (hG : G.PosDef) (f h : 𝓢(E, V)) :
    ∫ y : E, cliffordPairingC m (metricCliffordFourier 1 f (WithLp.toLp 2 (G *ᵥ WithLp.ofLp y)))
        (metricCliffordFourier 1 h (WithLp.toLp 2 (G *ᵥ WithLp.ofLp y))) =
      (G.det)⁻¹ • ∫ u : E, cliffordPairingC m (metricCliffordFourier 1 f u)
        (metricCliffordFourier 1 h u) ∧
    (G.det)⁻¹ • ∫ u : E, cliffordPairingC m (metricCliffordFourier 1 f u)
        (metricCliffordFourier 1 h u) = (G.det)⁻¹ • ∫ x, cliffordPairingC m (f x) (h x) := by
  have hdet : G.det ≠ 0 := (det_pos_of_posDef hG).ne'
  constructor
  · have hc := integral_comp_matrixCLE hdet (fun u => cliffordPairingC m
      (metricCliffordFourier 1 f u) (metricCliffordFourier 1 h u))
    simp only [matrixCLE_apply] at hc
    rw [hc, abs_of_pos (det_pos_of_posDef hG)]
  · congr 1
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := Matrix.PosDef.one
    have := integral_cliffordPairingC_metricCliffordFourier h1 f h
    rw [det_one, one_smul] at this
    exact this.symm

/-! ## The multiplication and differentiation rules -/

variable (G) in
/-- **The vector variable** `x = ∑ⱼ eⱼxʲ` in `ℂ_m`. -/
def metricVecC (x : E) : V := cliffordC m (metricVector G (WithLp.ofLp x))

variable (G) in
/-- **The Dirac operator** `∂ = ∑ₖ eᵏ∂ₓₖ` on `ℂ_m`-valued functions. -/
def metricDiracC (f : E → V) (y : E) : V :=
  ∑ k, cliffordCoordMul (cliffordC m (metricDualBasis G k))
    (fderiv ℝ f y (EuclideanSpace.single k 1))

theorem cliffordCoordMul_smul_right' (a v : V) (c : ℂ) :
    cliffordCoordMul a (c • v) = c • cliffordCoordMul a v :=
  (cliffordCoordMulL m a).map_smul c v

theorem cliffordCoordMul_smul_left' (a v : V) (c : ℂ) :
    cliffordCoordMul (c • a) v = c • cliffordCoordMul a v := by
  simp only [cliffordCoordMul, map_smul, smul_apply]

/-- `𝓕_g[h](y) = F[h](Gy)` for the unitary Fourier transform `F` of Schwartz functions. -/
theorem metricCliffordFourier_eq_unitaryFourier (h : 𝓢(E, V)) (y : E) :
    metricCliffordFourier G h y = unitaryFourier E V h (WithLp.toLp 2 (G *ᵥ WithLp.ofLp y)) := by
  rw [metricCliffordFourier_eq_cliffordHat, unitaryFourier_apply, finrank_euclideanSpace_fin,
    cliffordHat]

theorem integrable_cexp_metricInner_smul (h : 𝓢(E, V)) (y : E) :
    Integrable (fun x : E => Complex.exp (-(Complex.I *
      metricInner G (WithLp.ofLp x) (WithLp.ofLp y))) • h x) := by
  refine h.integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have hc : Continuous fun x : E => Complex.exp (-(Complex.I *
        metricInner G (WithLp.ofLp x) (WithLp.ofLp y))) := by
      unfold metricInner
      fun_prop
    exact hc.smul h.continuous
  · rw [norm_smul, norm_cexp_neg_I_mul, one_mul]

/-- `𝓕_g[∑ₖ aₖhₖ] = ∑ₖ aₖ𝓕_g[hₖ]` for constants `aₖ ∈ ℂ_m` and Schwartz `hₖ`. -/
theorem metricCliffordFourier_sum_mul (a : Fin m → V) (h : Fin m → 𝓢(E, V)) (y : E) :
    metricCliffordFourier G (fun x => ∑ k, cliffordCoordMul (a k) (h k x)) y =
      ∑ k, cliffordCoordMul (a k) (metricCliffordFourier G (h k) y) := by
  set c : ℝ := (2 * π) ^ (-(m : ℝ) / 2)
  set e : E → ℂ := fun x => Complex.exp (-(Complex.I *
    metricInner G (WithLp.ofLp x) (WithLp.ofLp y)))
  have hint : ∀ k, Integrable (fun x : E => cliffordCoordMulL m (a k) (e x • h k x)) := fun k =>
    (cliffordCoordMulL m (a k)).integrable_comp (integrable_cexp_metricInner_smul (h k) y)
  calc metricCliffordFourier G (fun x => ∑ k, cliffordCoordMul (a k) (h k x)) y
      = c • ∫ x, ∑ k, cliffordCoordMulL m (a k) (e x • h k x) := by
        rw [metricCliffordFourier]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Finset.smul_sum, map_smul]
        rfl
    _ = c • ∑ k, ∫ x, cliffordCoordMulL m (a k) (e x • h k x) := by
        rw [integral_finsetSum _ fun k _ => hint k]
    _ = ∑ k, cliffordCoordMul (a k) (metricCliffordFourier G (h k) y) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ContinuousLinearMap.integral_comp_comm _ (integrable_cexp_metricInner_smul (h k) y),
          metricCliffordFourier, ← (cliffordCoordMulL m (a k)).map_smul_of_tower]
        rfl

theorem hasTemperateGrowth_inner_single (k : Fin m) :
    (fun u : E => ((⟪u, EuclideanSpace.single k (1 : ℝ)⟫ : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

open LineDeriv in
/-- **Proposition 2.47 (ii), the differentiation rule** `𝓕_g[∂ₓf](y) = i y 𝓕_g[f](y)`. -/
theorem metricCliffordFourier_metricDiracC (hG : G.PosDef) (f : 𝓢(E, V)) (y : E) :
    metricCliffordFourier G (metricDiracC G f) y =
      Complex.I • cliffordCoordMul (metricVecC G y) (metricCliffordFourier G f y) := by
  have hfun : metricDiracC G f = fun x => ∑ k, cliffordCoordMul (cliffordC m (metricDualBasis G k))
      ((∂_{EuclideanSpace.single k (1 : ℝ)} f : 𝓢(E, V)) x) := funext fun x => by
    simp only [metricDiracC, lineDerivOp_apply_eq_fderiv]
  have hk : ∀ k, metricCliffordFourier G (∂_{EuclideanSpace.single k (1 : ℝ)} f : 𝓢(E, V)) y =
      Complex.I • (((G *ᵥ WithLp.ofLp y) k : ℝ) : ℂ) • metricCliffordFourier G f y := fun k => by
    rw [metricCliffordFourier_eq_unitaryFourier, unitaryFourier_lineDerivOp, smul_apply,
      smulLeftCLM_apply_apply (hasTemperateGrowth_inner_single k), ClassicalAnalysis.inner_single_one_right,
      metricCliffordFourier_eq_unitaryFourier]
  rw [hfun, metricCliffordFourier_sum_mul, metricVecC, CliffordAnalysis.metricVector_eq_sum_metricDualBasis hG, map_sum,
    cliffordCoordMul_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hk, map_smul, ← Complex.coe_smul, cliffordCoordMul_smul_left', cliffordCoordMul_smul_right',
    cliffordCoordMul_smul_right']

theorem toLp_mulVec_single (k : Fin m) :
    (WithLp.toLp 2 (G *ᵥ WithLp.ofLp (EuclideanSpace.single k (1 : ℝ))) : E) =
      ∑ j, G j k • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [mulVec, dotProduct, Pi.single_apply, PiLp.single_apply]

open LineDeriv in
/-- **Proposition 2.47 (i), the multiplication rule** `𝓕_g[x f(x)](y) = i ∂_y 𝓕_g[f](y)`. -/
theorem metricCliffordFourier_metricVecC_mul (hG : G.PosDef) (f : 𝓢(E, V)) (y : E) :
    metricCliffordFourier G (fun x => cliffordCoordMul (metricVecC G x) (f x)) y =
      Complex.I • metricDiracC G (metricCliffordFourier G f) y := by
  have hdet : G.det ≠ 0 := (det_pos_of_posDef hG).ne'
  set D : Fin m → V := fun j => fderiv ℝ (unitaryFourier E V f)
    (WithLp.toLp 2 (G *ᵥ WithLp.ofLp y)) (EuclideanSpace.single j 1)
  have hfun : (fun x => cliffordCoordMul (metricVecC G x) (f x)) = fun x => ∑ j,
      cliffordCoordMul (cliffordC m (metricBasis G j))
        (smulLeftCLM V (fun u : E => ((⟪u, EuclideanSpace.single j (1 : ℝ)⟫ : ℝ) : ℂ)) f x) :=
    funext fun x => by
      rw [metricVecC, metricVector_eq_sum, map_sum, cliffordCoordMul_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smulLeftCLM_apply_apply (hasTemperateGrowth_inner_single j), ClassicalAnalysis.inner_single_one_right,
        map_smul, ← Complex.coe_smul, cliffordCoordMul_smul_left', cliffordCoordMul_smul_right']
  have hj : ∀ j, metricCliffordFourier G (smulLeftCLM V (fun u : E =>
      ((⟪u, EuclideanSpace.single j (1 : ℝ)⟫ : ℝ) : ℂ)) f) y = Complex.I • D j := fun j => by
    rw [metricCliffordFourier_eq_unitaryFourier, unitaryFourier_smulLeftCLM_inner, smul_apply,
      lineDerivOp_apply_eq_fderiv]
  have hF : metricCliffordFourier G f = (unitaryFourier E V f) ∘ matrixCLE m G hdet := funext
    fun y => by rw [metricCliffordFourier_eq_unitaryFourier, Function.comp_apply, matrixCLE_apply]
  have hk : ∀ k, fderiv ℝ (metricCliffordFourier G f) y (EuclideanSpace.single k 1) =
      ∑ j, G j k • D j := fun k => by
    rw [hF, ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, matrixCLE_apply, matrixCLE_apply, toLp_mulVec_single,
      map_sum]
    simp only [map_smul, D]
  rw [hfun, metricCliffordFourier_sum_mul, metricDiracC]
  simp only [hj, hk, metricBasis_eq_sum hG, map_sum, map_smul, cliffordCoordMul_sum_left,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show cliffordCoordMul (cliffordC m (metricDualBasis G k)) (∑ j, G j k • D j) =
    ∑ j, cliffordCoordMul (cliffordC m (metricDualBasis G k)) (G j k • D j) from
      map_sum (cliffordCoordMulL m _) _ _, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.coe_smul, ← Complex.coe_smul, cliffordCoordMul_smul_left',
    cliffordCoordMul_smul_right', cliffordCoordMul_smul_right', smul_comm]

/-! ## The norm -/

/-- **`‖f‖₂² = [⟨f, f⟩]₀ = ∫ |f|₀²`**: the scalar part of `∫ f†f` is `∫ |f|²`. -/
theorem integral_cliffordPairingC_self_empty {f : E → V}
    (hf : Integrable fun x => cliffordPairingC m (f x) (f x)) :
    (∫ x, cliffordPairingC m (f x) (f x)) ∅ = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← cliffordEmptyCoordL_apply, ← (cliffordEmptyCoordL m).integral_comp_comm hf]
  simp only [cliffordEmptyCoordL_apply, cliffordPairingC_self_empty]
  exact integral_ofReal

/-- **The definition**: `𝓕_g[f](y) = (2π)^{−m/2} ∫ exp(−i g_{jk}xʲyᵏ) f(x) dx`. -/
theorem metricCliffordFourier_eq_sum (f : E → V) (y : E) :
    metricCliffordFourier G f y = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x : E,
      Complex.exp (-(Complex.I * ∑ j, ∑ k, G j k * x j * y k)) • f x := by
  rw [metricCliffordFourier]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [metricInner_eq_sum]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.TwoIndexCliffordHermite
public import CliffordAnalysis.Transform.CliffordGegenbauerCWT

/-!
# The Clifford–Morlet wavelets of the two-index Clifford–Hermite polynomials

[BDeSDeSS08, §5]: for `k > 0` the **Clifford–Morlet wavelets**

`ψ_{k,ℓ}(x, t) = (−1)^{k+ℓ} ∂_x^k ∂_t^ℓ [e^{i⟨x,t⟩ − |x|²/2}] = e^{i⟨x,t⟩ − |x|²/2} H_{k,ℓ}(x, t)`

(`cliffordMorletSchwartz`, `t` the wave vector), Schwartz functions of `x`:

* `schwartzModulate t` — multiplication by `e^{i⟨t, x⟩}` on `𝓢(ℝᵐ; ℂ_m)`, with `F[e^{i⟨t,·⟩} f](ξ) = F[f](ξ − t)`
  (`unitaryFourier_schwartzModulate`);
* `cliffordMorletSchwartz_apply`, `cliffordMorletSchwartz_eq_iterate` — the two forms of `ψ_{k,ℓ}`, the second through
  `∂_t^ℓ e^{i⟨x,t⟩} = (ix)^ℓ e^{i⟨x,t⟩}` (`iterate_rightDiracC_gaborWeight`);
* `integral_vecPow_mul_cliffordMorletSchwartz` — **the vanishing moments** `∫ xʲ ψ_{k,ℓ} = 0`, `j < k`;
* `integral_twoIndexHermite_orthogonal` — **the orthogonality relation** of [BDeSDeSS08, Theorem 1].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "𝔖" => smoothDiracWeylC m
local notation "𝔚" => schwartzDiracWeyl m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Modulation -/

/-- `x ↦ e^{i⟨t, x⟩}` has temperate growth. -/
theorem hasTemperateGrowth_cexpInnerI (t : E) :
    (fun x : E => Complex.exp (⟪t, x⟫ * Complex.I)).HasTemperateGrowth := by
  have h := Complex.hasTemperateGrowth_exp_mul_I.comp (Function.hasTemperateGrowth_inner_right t)
  exact h

variable (m) in
/-- **Modulation** `f ↦ e^{i⟨t, x⟩} f` on `𝓢(ℝᵐ; ℂ_m)`. -/
def schwartzModulate (t : E) : CliffordSchwartz m →L[ℂ] CliffordSchwartz m :=
  smulLeftCLM V fun x : E => Complex.exp (⟪t, x⟫ * Complex.I)

theorem schwartzModulate_apply (t : E) (f : CliffordSchwartz m) (x : E) :
    schwartzModulate m t f x = Complex.exp (⟪t, x⟫ * Complex.I) • f x :=
  smulLeftCLM_apply_apply (hasTemperateGrowth_cexpInnerI t) f x

theorem toSmoothC_schwartzModulate (t : E) (f : CliffordSchwartz m) :
    toSmoothC (schwartzModulate m t f) = planeWaveMulC m t (toSmoothC f) :=
  cliffordSmoothFun.ext fun x => by rw [toSmoothC_apply, schwartzModulate_apply, planeWaveMulC_apply, toSmoothC_apply]

theorem toSmoothC_gaussianC : toSmoothC (gaussianC m) = gaussianMulC m (smoothOneC m) :=
  cliffordSmoothFun.ext fun x => by
    rw [toSmoothC_apply, gaussianC_apply, gaussianMulC_apply, smoothOneC_apply, Complex.coe_smul]

/-- **Modulation shifts the Fourier transform**: `F[e^{i⟨t,·⟩} f](ξ) = F[f](ξ − t)`. -/
theorem unitaryFourier_schwartzModulate (t : E) (f : CliffordSchwartz m) (ξ : E) :
    unitaryFourier _ _ (schwartzModulate m t f) ξ = unitaryFourier _ _ f (ξ - t) := by
  rw [unitaryFourier_apply, unitaryFourier_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [schwartzModulate_apply, smul_smul, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, real_inner_comm t x]
  push_cast
  ring

/-! ## The wavelets -/

variable (m) in
/-- **The Clifford–Morlet wavelet** [BDeSDeSS08, §5] `ψ_{k,ℓ}(·, t) = (−1)^{k+ℓ} ∂^k [e^{i⟨x,t⟩} e^{−|x|²/2} (ix)^ℓ]`
in `𝓢(ℝᵐ; ℂ_m)`. -/
def cliffordMorletSchwartz (k ℓ : ℕ) (t : E) : CliffordSchwartz m :=
  ((-1 : ℂ) ^ (k + ℓ)) • (((𝔚).dirac ^ k) (schwartzModulate m t (Complex.I ^ ℓ • ((𝔚).pos ^ ℓ) (gaussianC m))))

/-- The inclusion into the smooth functions intertwines `x^ℓ`. -/
theorem toSmoothC_pos_pow (ℓ : ℕ) (f : CliffordSchwartz m) :
    toSmoothC (((𝔚).pos ^ ℓ) f) = ((𝔖).pos ^ ℓ) (toSmoothC f) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [pow_succ', mul_apply_eq_comp, toSmoothC_pos, ih, pow_succ', mul_apply_eq_comp]

theorem toSmoothC_dirac_pow (k : ℕ) (f : CliffordSchwartz m) :
    toSmoothC (((𝔚).dirac ^ k) f) = ((𝔖).dirac ^ k) (toSmoothC f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, toSmoothC_dirac, ih, pow_succ', mul_apply_eq_comp]

/-- **`ψ_{k,ℓ}(x, t) = e^{i⟨x,t⟩ − |x|²/2} H_{k,ℓ}(x, t)`** [BDeSDeSS08, §5]. -/
theorem cliffordMorletSchwartz_apply (k ℓ : ℕ) (t x : E) :
    cliffordMorletSchwartz m k ℓ t x = gaborWeight x t • twoIndexHermite m k ℓ x t := by
  have hpos : ∀ g : cliffordSmoothFun m, ((𝔖).pos ^ ℓ) (gaussianMulC m g) = gaussianMulC m (((𝔖).pos ^ ℓ) g) := by
    intro g
    have h : ∀ n : ℕ, (𝔖).pos ^ n * gaussianMulC m = gaussianMulC m * (𝔖).pos ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, smoothDiracWeylC_pos_mul_gaussianMulC, ← mul_assoc, ih, mul_assoc]
    exact congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T g) (h ℓ)
  have hD := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T (Complex.I ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)))
    (dirac_pow_planeWave_gaussian t k)
  simp only [mul_apply_eq_comp, LinearMap.smul_apply] at hD
  have e : toSmoothC (cliffordMorletSchwartz m k ℓ t) =
      ((-1 : ℂ) ^ (k + ℓ) * (-1) ^ k) • planeWaveMulC m t (gaussianMulC m
        ((twoIndexCreation m t ^ k) (Complex.I ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)))) := by
    rw [cliffordMorletSchwartz, map_smul, toSmoothC_dirac_pow, toSmoothC_schwartzModulate, map_smul,
      toSmoothC_pos_pow, toSmoothC_gaussianC, hpos, ← map_smul (gaussianMulC m), hD, smul_smul]
  have hI : (Complex.I ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)) =
      (-1 : ℂ) ^ ℓ • ((-Complex.I) ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)) := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg]
  have := congrArg (fun g : cliffordSmoothFun m => g x) e
  simp only [toSmoothC_apply] at this
  rw [this, cliffordSmoothFun.smul_apply, planeWaveMulC_gaussianMulC_apply, hI, map_smul, cliffordSmoothFun.smul_apply,
    smul_smul, smul_comm, smul_smul]
  have h1 : (-1 : ℂ) ^ (k + ℓ) * (-1) ^ k * (-1) ^ ℓ = 1 := by
    rw [← pow_add, ← pow_add, show k + ℓ + k + ℓ = 2 * (k + ℓ) by ring, pow_mul]; simp
  rw [show (-1 : ℂ) ^ ℓ * ((-1) ^ (k + ℓ) * (-1) ^ k * gaborWeight x t) =
    ((-1) ^ (k + ℓ) * (-1) ^ k * (-1) ^ ℓ) * gaborWeight x t by ring, h1, one_mul]
  rfl

/-! ## `∂_t^ℓ e^{i⟨x,t⟩} = (ix)^ℓ e^{i⟨x,t⟩}` -/

/-- `[e^{φ(y,·)} w] ∂_t = e^{φ(y,·)} w (iy)`. -/
theorem rightDiracC_gaborWeight_smul (y : E) (w : V) (s : E) :
    rightDiracC m (fun s' => gaborWeight y s' • w) s =
      gaborWeight y s • cliffordCoordMul w (Complex.I • cliffordVecCL m y) := by
  have hg : ∀ s', gaborWeight y s' = Complex.exp (⟪y, s'⟫ * Complex.I) * Complex.exp (-(‖y‖ ^ 2 / 2 : ℂ)) :=
    fun s' => by rw [gaborWeight, real_inner_comm, ← Complex.exp_add, sub_eq_add_neg]
  have hd : HasFDerivAt (fun s' => gaborWeight y s' • w)
      (((Complex.exp (⟪y, s⟫ * Complex.I) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ y))).smulRight
        (Complex.exp (-(‖y‖ ^ 2 / 2 : ℂ)) • w)) s := by
    have h := (hasFDerivAt_cexpInnerI y s).smul_const (Complex.exp (-(‖y‖ ^ 2 / 2 : ℂ)) • w)
    convert h using 2 with s'
    rw [hg, mul_smul]
  rw [rightDiracC, cliffordVecCL_eq_sum, Finset.smul_sum, cliffordCoordMul_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, inner_unitVec, map_smul, smul_smul, cliffordCoordMul_smul_right,
    cliffordCoordMul_cliffordC_right, hg]
  congr 1
  ring

/-- **`∂_t^ℓ [e^{i⟨y,t⟩ − |y|²/2}] = e^{i⟨y,t⟩ − |y|²/2} (iy)^ℓ`** [BDeSDeSS08, §3], the operator acting from the
right. -/
theorem iterate_rightDiracC_gaborWeight (y : E) (ℓ : ℕ) :
    (rightDiracC m)^[ℓ] (fun s => gaborWeight y s • cliffordC m 1) =
      fun s => gaborWeight y s • (Complex.I ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp y) ^ ℓ)) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', ih]
    funext s
    rw [rightDiracC_gaborWeight_smul, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordVecCL_apply,
      euclideanVec, cliffordCoordMul_cliffordC, ← pow_succ]
    simp only [smul_smul, pow_succ]

/-- **The first form of the wavelets** [BDeSDeSS08, §5]: `ψ_{k,ℓ}(x, t) = (−1)^{k+ℓ} ∂_x^k ∂_t^ℓ [e^{i⟨x,t⟩ − |x|²/2}]`. -/
theorem cliffordMorletSchwartz_eq_iterate (k ℓ : ℕ) (t x : E) :
    cliffordMorletSchwartz m k ℓ t x = ((-1 : ℂ) ^ (k + ℓ)) •
      (diracC m)^[k] (fun y => (rightDiracC m)^[ℓ] (fun s => gaborWeight y s • cliffordC m 1) t) x := by
  have e : (fun y => (rightDiracC m)^[ℓ] (fun s => gaborWeight y s • cliffordC m 1) t) =
      (toSmoothC (schwartzModulate m t (Complex.I ^ ℓ • ((𝔚).pos ^ ℓ) (gaussianC m))) : E → V) := by
    funext y
    have hgw : gaborWeight y t = Complex.exp (⟪t, y⟫ * Complex.I) * (Real.exp (-(‖y‖ ^ 2) / 2) : ℂ) := by
      rw [gaborWeight, sub_eq_add_neg, Complex.exp_add, real_inner_comm, Complex.ofReal_exp]
      congr 2
      push_cast; ring
    rw [iterate_rightDiracC_gaborWeight]
    dsimp only
    rw [toSmoothC_apply, schwartzModulate_apply, smul_apply, pos_pow_apply,
      gaussianC_apply, (cliffordMulC _).map_smul_of_tower, cliffordMulC_cliffordC, mul_one, hgw,
      ← Complex.coe_smul]
    simp only [smul_smul]
    congr 1
    ring
  rw [e, iterate_diracC_coe, ← toSmoothC_dirac_pow, toSmoothC_apply, cliffordMorletSchwartz, smul_apply]

/-! ## Moments and orthogonality -/

/-- **The vanishing moments** [BDeSDeSS08, §5]: `∫ xʲ ψ_{k,ℓ}(x, t) dV(x) = 0` for `j < k`. -/
theorem integral_vecPow_mul_cliffordMorletSchwartz {j k : ℕ} (hjk : j < k) (ℓ : ℕ) (t : E) :
    ∫ x, cliffordCoordMul (cliffordC m (ιₘ (WithLp.ofLp x) ^ j)) (cliffordMorletSchwartz m k ℓ t x) = 0 := by
  simp only [cliffordMorletSchwartz, smul_apply, cliffordCoordMul_smul_right]
  rw [integral_smul, integral_vecPow_mul_dirac_pow hjk, smul_zero]

/-- **Zero momentum** [BDeSDeSS08, §5]: `∫ ψ_{k,ℓ}(x, t) dV(x) = 0` for `k > 0`. -/
theorem integral_cliffordMorletSchwartz {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (t : E) :
    ∫ x, cliffordMorletSchwartz m k ℓ t x = 0 := by
  have h := integral_vecPow_mul_cliffordMorletSchwartz (m := m) hk ℓ t
  simpa [cliffordCoordMul_cliffordC_left, cliffordMulC_one] using h

/-- **The orthogonality relation** [BDeSDeSS08, Theorem 1]: for `k' > k + ℓ`,
`∫ H_{k,ℓ}(x, t)† H_{k',ℓ}(x, t) e^{i⟨x,t⟩ − |x|²/2} dV(x) = 0`. -/
theorem integral_twoIndexHermite_orthogonal {k k' ℓ : ℕ} (h : k + ℓ < k') (t : E) :
    ∫ x, gaborWeight x t • cliffordCoordMul (cliffordDagger m (twoIndexHermite m k ℓ x t))
      (twoIndexHermite m k' ℓ x t) = 0 := by
  have e : ∀ x, gaborWeight x t • cliffordCoordMul (cliffordDagger m (twoIndexHermite m k ℓ x t))
      (twoIndexHermite m k' ℓ x t) = ((-1 : ℂ) ^ (k' + ℓ)) • cliffordCoordMul
        (cliffordDagger m (twoIndexHermite m k ℓ x t))
        (((𝔚).dirac ^ k') (schwartzModulate m t (Complex.I ^ ℓ • ((𝔚).pos ^ ℓ) (gaussianC m))) x) := fun x => by
    rw [← cliffordCoordMul_smul_right, ← cliffordCoordMul_smul_right, ← smul_apply, ← cliffordMorletSchwartz,
      cliffordMorletSchwartz_apply]
  simp_rw [e]
  rw [integral_smul, integral_clifPolyFun_mul_dirac_pow_eq_zero h
    (dagger_mem_clifPolyFun (twoIndexHermite_mem_clifPolyFun k ℓ t)), smul_zero]

/-! ## The Fourier transform -/

/-- **`F xⁿ = iⁿ ∂ⁿ F`** on `𝓢(ℝᵐ; ℂ_m)`. -/
theorem unitaryFourier_pos_pow (n : ℕ) (f : CliffordSchwartz m) :
    unitaryFourier _ _ (((𝔚).pos ^ n) f) = (Complex.I ^ n) • ((𝔚).dirac ^ n) (unitaryFourier _ _ f) := by
  have h : ∀ n : ℕ, (schwartzDiracWeylFourier m).F * (𝔚).pos ^ n =
      Complex.I ^ n • ((𝔚).dirac ^ n * (schwartzDiracWeylFourier m).F) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, (schwartzDiracWeylFourier m).F_pos,
        mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]
  have := congrArg (fun T : Module.End ℂ (CliffordSchwartz m) => T f) (h n)
  simpa only [mul_apply_eq_comp, LinearMap.smul_apply, schwartzDiracWeylFourier_F_apply] using this

theorem gaussPoly_one_eq_gaussianC : gaussPoly m (CliffordPolynomial.ofClifford 1) = gaussianC m :=
  SchwartzMap.ext fun x => by
    rw [gaussPoly_apply, cliffordPolynomialRealize_ofClifford_one, gaussianC_apply]

/-- `F e^{−|x|²/2} = e^{−|ξ|²/2}`. -/
theorem unitaryFourier_gaussianC (hm : 0 < m) : unitaryFourier _ _ (gaussianC m) = gaussianC m := by
  have h := unitaryFourier_cliffordHermiteFunction_zero ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one hm (m := m)
  simpa [cliffordHermiteFunction, gaussPoly_one_eq_gaussianC] using h

/-- `∂^ℓ e^{−|x|²/2} = (−1)^ℓ e^{−|x|²/2} H_ℓ(x)`. -/
theorem dirac_pow_gaussianC_apply (ℓ : ℕ) (y : E) :
    ((𝔚).dirac ^ ℓ) (gaussianC m) y =
      ((-1 : ℂ) ^ ℓ * (Real.exp (-‖y‖ ^ 2 / 2) : ℂ)) • cliffordC m (cliffordHermiteRadial m 0 ℓ (WithLp.ofLp y)) := by
  have h := genCliffordHermiteWaveletSchwartz_apply ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one (m := m) ℓ y
  rw [genCliffordHermiteWaveletSchwartz, gaussPoly_one_eq_gaussianC, smul_apply, genCliffordHermiteWavelet,
    cliffordPolynomialRealize_ofClifford_one, mul_one, ← norm_sq_eq_euclideanNormSq_ofLp, map_smul] at h
  simp only [pow_zero, Complex.ofReal_one, inv_one, mul_one] at h
  have h2 := congrArg (fun v => (-1 : ℂ) ^ ℓ • v) h
  simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h2
  rw [h2, mul_smul, Complex.coe_smul, neg_div]

/-- **[BDeSDeSS08, Lemma 3]**: `F[ψ_{k,ℓ}](ξ) = (−i)^k (−1)^ℓ ξ^k H_ℓ(ξ − t) e^{−|ξ−t|²/2}`, `m ≥ 1`. -/
theorem unitaryFourier_cliffordMorletSchwartz (hm : 0 < m) (k ℓ : ℕ) (t ξ : E) :
    unitaryFourier _ _ (cliffordMorletSchwartz m k ℓ t) ξ =
      ((-Complex.I) ^ k * (-1) ^ ℓ * (Real.exp (-‖ξ - t‖ ^ 2 / 2) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp ξ) ^ k * cliffordHermiteRadial m 0 ℓ (WithLp.ofLp (ξ - t))) := by
  rw [cliffordMorletSchwartz, map_smul, unitaryFourier_dirac_pow, smul_apply, smul_apply, pos_pow_apply,
    unitaryFourier_schwartzModulate, map_smul, unitaryFourier_pos_pow, unitaryFourier_gaussianC hm, smul_apply,
    smul_apply, dirac_pow_gaussianC_apply]
  simp only [map_smul, cliffordMulC_cliffordC, smul_smul]
  congr 1
  have hI : Complex.I ^ ℓ * Complex.I ^ ℓ = (-1) ^ ℓ := by rw [← mul_pow, Complex.I_mul_I]
  have h2 : (-1 : ℂ) ^ ℓ * (-1) ^ ℓ = 1 := by rw [← mul_pow]; simp
  set e : ℂ := (Real.exp (-‖ξ - t‖ ^ 2 / 2) : ℂ)
  calc (-1 : ℂ) ^ (k + ℓ) * (Complex.I ^ k * (Complex.I ^ ℓ * (Complex.I ^ ℓ * ((-1) ^ ℓ * e))))
      = (-1) ^ (k + ℓ) * Complex.I ^ k * (Complex.I ^ ℓ * Complex.I ^ ℓ) * (-1) ^ ℓ * e := by ring
    _ = (-1) ^ k * Complex.I ^ k * ((-1) ^ ℓ * (-1) ^ ℓ) * (-1) ^ ℓ * e := by rw [hI, pow_add]; ring
    _ = (-Complex.I) ^ k * (-1) ^ ℓ * e := by rw [h2, neg_pow]; ring

/-- The unnormalized transform: `ψ̂(ξ) = (2π)^{m/2} F[ψ](ξ)`. -/
theorem cliffordHat_eq_unitaryFourier (f : CliffordSchwartz m) (ξ : E) :
    cliffordHat f ξ = ((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) • unitaryFourier _ _ f ξ := by
  rw [cliffordHat, integral_cexp_smul_eq_unitaryFourier]

/-! ## Nonvanishing -/

/-- The profile of `H_n` is a nonzero polynomial: it does not vanish at some `r > 0`. -/
theorem exists_hermiteRadialProfile_ne_zero (N n : ℕ) : ∃ r : ℝ, 0 < r ∧ hermiteRadialProfile N n r ≠ 0 := by
  set q : Polynomial ℝ := ∑ i ∈ Finset.range (n / 2 + 1),
    Polynomial.C (hermiteCoeff N (n % 2) (n / 2) i * (-1) ^ i) * Polynomial.X ^ i
  have hq : ∀ r, q.eval r = hermiteRadialProfile N n r := fun r => by
    rw [hermiteRadialProfile]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow]; ring
  have hq0 : q ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff (n / 2)) h0
    simp only [q] at hc
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (n / 2)] at hc
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, hermiteCoeff_self, one_mul] at hc
      exact pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0) hc
    · intro i _ hi
      simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm hi, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h
  obtain ⟨r, hr, hr'⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset q.roots.toFinset
  refine ⟨r, hr, fun h => hr' ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot, hq, h]

/-- **`H_{n,k}` does not vanish on a ray**: for `u ≠ 0` some `H_{n,k}(λu)`, `λ > 0`, is nonzero. -/
theorem exists_cliffordHermiteRadial_smul_ne_zero {u : EuclideanPoint m} (hu : u ≠ 0) (k n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ cliffordHermiteRadial m k n (c • u) ≠ 0 := by
  obtain ⟨r, hr, hr'⟩ := exists_hermiteRadialProfile_ne_zero (m + 2 * k) n
  have hu2 : 0 < euclideanNormSq u := by
    rcases (euclideanNormSq_nonneg u).lt_or_eq with h | h
    · exact h
    · exfalso; apply hu; funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).1 h.symm i (Finset.mem_univ i)
      simpa using this
  set c := Real.sqrt (r / euclideanNormSq u)
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hr hu2)
  refine ⟨c, hc, ?_⟩
  have hn : euclideanNormSq (c • u) = r := by
    have : euclideanNormSq (c • u) = c ^ 2 * euclideanNormSq u := by
      simp [euclideanNormSq, mul_pow, Finset.mul_sum]
    rw [this, Real.sq_sqrt (div_pos hr hu2).le, div_mul_cancel₀ _ hu2.ne']
  rw [cliffordHermiteRadial_eq_profile_smul, hn]
  intro h
  have hv : ιₘ (c • u) ^ (n % 2) ≠ 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · rw [h2, pow_zero]; exact CliffordAnalysis.euclideanClifford_one_ne_zero
    · rw [h2, pow_one]; exact ι_ne_zero_of_ne_zero (smul_ne_zero hc.ne' hu)
  exact hv ((smul_eq_zero.1 h).resolve_left hr')

/-- In dimension `m ≥ 2` every vector has a nonzero orthogonal vector. -/
theorem exists_ne_zero_inner_eq_zero (hm : 2 ≤ m) (t : E) : ∃ u : E, u ≠ 0 ∧ ⟪u, t⟫ = 0 := by
  set i : Fin m := ⟨0, by omega⟩
  set j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  by_cases h : t i = 0 ∧ t j = 0
  · refine ⟨EuclideanSpace.single i 1, by simp, ?_⟩
    rw [EuclideanSpace.inner_single_left]; simp [h.1]
  · refine ⟨t j • EuclideanSpace.single i 1 - t i • EuclideanSpace.single j 1, ?_, ?_⟩
    · intro h0
      have hi := congrArg (fun v : E => v i) h0
      have hj := congrArg (fun v : E => v j) h0
      simp [hij, Ne.symm hij] at hi hj
      exact h ⟨hj, hi⟩
    · rw [inner_sub_left, inner_smul_left, inner_smul_left, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_left]
      simp; ring

/-! ## The wavelets are not `Spin(m)`-invariant -/

local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- `ab + ba = −2⟨a, b⟩` for vectors. -/
theorem euclidean_ι_mul_ι_add_swap_eq (a b : EuclideanPoint m) :
    ιₘ a * ιₘ b + ιₘ b * ιₘ a = (-2 * ∑ i, a i * b i) • (1 : EuclideanCliffordAlgebra m) := by
  have e : ιₘ a * ιₘ b + ιₘ b * ιₘ a = ιₘ (a + b) * ιₘ (a + b) - ιₘ a * ιₘ a - ιₘ b * ιₘ b := by
    rw [map_add]; noncomm_ring
  have hn : euclideanNormSq (a + b) = euclideanNormSq a + 2 * ∑ i, a i * b i + euclideanNormSq b := by
    simp only [euclideanNormSq, Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
  rw [e, ι_mul_ι_self, ι_mul_ι_self, ι_mul_ι_self, hn]
  module

/-- **The half-turn** in a plane through `t`: some `s ∈ Spin(m)` has `s t s̄ = −t`, `m ≥ 2`. -/
theorem exists_spinSandwich_eq_neg (hm : 2 ≤ m) {t : E} (ht : t ≠ 0) : ∃ s : Spin, spinSandwich s t = -t := by
  obtain ⟨u, hu, hut⟩ := exists_ne_zero_inner_eq_zero hm t
  set a : EuclideanPoint m := ‖t‖⁻¹ • WithLp.ofLp t
  set b : EuclideanPoint m := ‖u‖⁻¹ • WithLp.ofLp u
  have hnorm : ∀ v : E, v ≠ 0 → ∑ k, (‖v‖⁻¹ • WithLp.ofLp v) k ^ 2 = 1 := fun v hv => by
    have h := norm_sq_eq_euclideanNormSq_ofLp v
    simp only [euclideanNormSq] at h
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← h]
    field_simp [norm_ne_zero_iff.2 hv]
  have ha := hnorm t ht
  have hb := hnorm u hu
  have hA : ιₘ a * ιₘ a = -1 := by
    rw [ι_mul_ι_self, euclideanNormSq, ha, neg_smul, one_smul]
  have hB : ιₘ b * ιₘ b = -1 := by
    rw [ι_mul_ι_self, euclideanNormSq, hb, neg_smul, one_smul]
  have hab : ∑ i, b i * a i = 0 := by
    have e : ∑ i, b i * a i = ‖u‖⁻¹ * ‖t‖⁻¹ * ⟪u, t⟫ := by
      simp only [a, b, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hut, mul_zero]
  have hBA : ιₘ b * ιₘ a = -(ιₘ a * ιₘ b) := by
    have h := euclidean_ι_mul_ι_add_swap_eq b a
    rw [hab, mul_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨⟨ιₘ a * ιₘ b, ι_mul_ι_mem_spinGroup ha hb⟩, ?_⟩
  have hst : star (ιₘ a * ιₘ b) = ιₘ b * ιₘ a := by
    rw [star_mul, ← cliffordConj_eq_star, ← cliffordConj_eq_star, cliffordConj_ι, cliffordConj_ι, neg_mul_neg]
  have ht' : ιₘ (WithLp.ofLp t) = ‖t‖ • ιₘ a := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 ht), one_smul]
  have core : ιₘ a * ιₘ b * ιₘ a * (ιₘ b * ιₘ a) = -ιₘ a := by
    calc ιₘ a * ιₘ b * ιₘ a * (ιₘ b * ιₘ a) = ιₘ a * (ιₘ b * ιₘ a) * (ιₘ b * ιₘ a) := by noncomm_ring
      _ = ιₘ a * (ιₘ a * ιₘ b) * (ιₘ a * ιₘ b) := by rw [hBA]; noncomm_ring
      _ = (ιₘ a * ιₘ a) * ((ιₘ b * ιₘ a) * ιₘ b) := by noncomm_ring
      _ = (ιₘ a * ιₘ a) * (-(ιₘ a * ιₘ b) * ιₘ b) := by rw [hBA]
      _ = (ιₘ a * ιₘ a) * (-(ιₘ a * (ιₘ b * ιₘ b))) := by noncomm_ring
      _ = -ιₘ a := by rw [hA, hB]; noncomm_ring
  have key : ιₘ a * ιₘ b * ιₘ (WithLp.ofLp t) * star (ιₘ a * ιₘ b) = ιₘ (WithLp.ofLp (-t)) := by
    rw [hst, ht', WithLp.ofLp_neg, map_neg, ht', mul_smul_comm, smul_mul_assoc, core, smul_neg]
  have h1 := euclideanVec_spinSandwich ⟨ιₘ a * ιₘ b, ι_mul_ι_mem_spinGroup ha hb⟩ t
  simp only [euclideanVec] at h1
  rw [key] at h1
  have h2 : ιₘ (WithLp.ofLp (spinSandwich ⟨ιₘ a * ιₘ b, ι_mul_ι_mem_spinGroup ha hb⟩ t - -t)) = 0 := by
    rw [WithLp.ofLp_sub, map_sub, h1, sub_self]
  have h4 : WithLp.ofLp (spinSandwich ⟨ιₘ a * ιₘ b, ι_mul_ι_mem_spinGroup ha hb⟩ t - -t) = 0 := by
    by_contra hne; exact ι_ne_zero_of_ne_zero hne h2
  exact eq_neg_of_add_eq_zero_left (by simpa using congrArg (WithLp.toLp 2) h4)

/-- `xᵏ xᵏ = (−|x|²)ᵏ`. -/
theorem ι_pow_mul_ι_pow (x : EuclideanPoint m) (k : ℕ) :
    ιₘ x ^ k * ιₘ x ^ k = (-euclideanNormSq x) ^ k • (1 : EuclideanCliffordAlgebra m) := by
  rw [← (Commute.refl (ιₘ x)).mul_pow, ι_mul_ι_self, smul_pow, one_pow]

/-- The profile `g(y) = e^{−|y|²/2} H_ℓ(y)`. -/
private def hermiteProfileFn (ℓ : ℕ) (y : E) : EuclideanCliffordAlgebra m :=
  Real.exp (-‖y‖ ^ 2 / 2) • cliffordHermiteRadial m 0 ℓ (WithLp.ofLp y)

/-- **The Clifford–Morlet wavelets are not `Spin(m)`-invariant** [BDeSDeSS08, §5]: for a wave vector `t ≠ 0` some
`s ∈ Spin(m)` has `s ψ_{k,ℓ}(s̄ x s, t) s̄ ≠ ψ_{k,ℓ}(x, t)`, `m ≥ 2`. -/
theorem exists_cliffordSpinRotate_cliffordMorletSchwartz_ne (hm : 2 ≤ m) (k ℓ : ℕ) {t : E} (ht : t ≠ 0) :
    ∃ s : Spin, cliffordSpinRotate s (cliffordMorletSchwartz m k ℓ t) ≠ cliffordMorletSchwartz m k ℓ t := by
  obtain ⟨s, hs⟩ := exists_spinSandwich_eq_neg hm ht
  refine ⟨s, fun h => ?_⟩
  have hm0 : 0 < m := by omega
  set K : ℂ := (((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((-Complex.I) ^ k * (-1) ^ ℓ) with hK
  have hK0 : K ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < (2 * Real.pi) ^ ((m : ℝ) / 2)).ne') ?_
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)) (pow_ne_zero _ (by norm_num))
  have hhat : ∀ ξ : E, cliffordHat (cliffordMorletSchwartz m k ℓ t) ξ =
      K • cliffordC m (ιₘ (WithLp.ofLp ξ) ^ k * hermiteProfileFn ℓ (ξ - t)) := fun ξ => by
    rw [cliffordHat_eq_unitaryFourier, unitaryFourier_cliffordMorletSchwartz hm0, hermiteProfileFn, mul_smul_comm,
      map_smul, ← Complex.coe_smul ((2 * Real.pi) ^ ((m : ℝ) / 2)), ← Complex.coe_smul (Real.exp _), smul_smul,
      smul_smul, hK]
    congr 1
    push_cast; ring
  -- the functional equation `g(ξ − t) = g(ξ + t)`, `ξ ≠ 0`
  have hfe : ∀ ξ : E, ξ ≠ 0 → hermiteProfileFn (m := m) ℓ (ξ - t) = hermiteProfileFn ℓ (ξ + t) := by
    intro ξ hξ
    have hc := congrArg (fun ψ => cliffordHat ψ ξ) h
    rw [cliffordHat_cliffordSpinRotate, hhat, hhat, map_smul, cliffordSpinConj_cliffordC] at hc
    set η := (spinSandwich s).symm ξ
    have hη : spinSandwich s η = ξ := by simp [η]
    have hsη : (s : EuclideanCliffordAlgebra m) * (ιₘ (WithLp.ofLp η) ^ k * hermiteProfileFn ℓ (η - t)) *
        star (s : EuclideanCliffordAlgebra m) = ιₘ (WithLp.ofLp ξ) ^ k * hermiteProfileFn ℓ (ξ + t) := by
      have h1 : (s : EuclideanCliffordAlgebra m) * ιₘ (WithLp.ofLp η) ^ k * star (s : EuclideanCliffordAlgebra m) =
          ιₘ (WithLp.ofLp ξ) ^ k := by
        have := aeval_ι_spinSandwich (Polynomial.X ^ k) s η
        simpa [hη] using this.symm
      have h2 : (s : EuclideanCliffordAlgebra m) * hermiteProfileFn ℓ (η - t) * star (s : EuclideanCliffordAlgebra m) =
          hermiteProfileFn ℓ (ξ + t) := by
        have hst : spinSandwich s (η - t) = ξ + t := by rw [map_sub, hη, hs, sub_neg_eq_add]
        have := aeval_ι_spinSandwich (hermiteRadial (m + 2 * 0) ℓ) s (η - t)
        rw [hst] at this
        rw [hermiteProfileFn, hermiteProfileFn, mul_smul_comm, smul_mul_assoc, ← hst,
          LinearIsometryEquiv.norm_map, hst]
        congr 1
        exact this.symm
      have hss : star (s : EuclideanCliffordAlgebra m) * (s : EuclideanCliffordAlgebra m) = 1 := by
        simp
      calc (s : EuclideanCliffordAlgebra m) * (ιₘ (WithLp.ofLp η) ^ k * hermiteProfileFn ℓ (η - t)) *
            star (s : EuclideanCliffordAlgebra m)
          = ((s : EuclideanCliffordAlgebra m) * ιₘ (WithLp.ofLp η) ^ k * star (s : EuclideanCliffordAlgebra m)) *
            ((s : EuclideanCliffordAlgebra m) * hermiteProfileFn ℓ (η - t) * star (s : EuclideanCliffordAlgebra m)) := by
            simp only [mul_assoc]; rw [← mul_assoc (star _) (s : EuclideanCliffordAlgebra m), hss, one_mul]
        _ = _ := by rw [h1, h2]
    rw [hsη] at hc
    have hc' := cliffordC_injective (smul_right_injective _ hK0 hc)
    have hk := congrArg (fun a => ιₘ (WithLp.ofLp ξ) ^ k * a) hc'
    simp only [← mul_assoc, ι_pow_mul_ι_pow, smul_mul_assoc, one_mul] at hk
    have hne : (-euclideanNormSq (WithLp.ofLp ξ)) ^ k ≠ 0 := by
      refine pow_ne_zero _ (neg_ne_zero.2 ?_)
      rw [← norm_sq_eq_euclideanNormSq_ofLp]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hξ)
    exact (smul_right_injective _ hne hk).symm
  -- a point `y₀ ⊥ t` with `g(y₀) ≠ 0`
  obtain ⟨u, hu, hut⟩ := exists_ne_zero_inner_eq_zero hm t
  have hu' : WithLp.ofLp u ≠ 0 := fun h0 => hu (by simpa using congrArg (WithLp.toLp 2) h0)
  obtain ⟨c, hc, hH⟩ := exists_cliffordHermiteRadial_smul_ne_zero hu' 0 ℓ
  set y₀ : E := c • u
  have hy₀t : ⟪y₀, t⟫ = 0 := by rw [real_inner_smul_left, hut, mul_zero]
  have hg0 : hermiteProfileFn (m := m) ℓ y₀ ≠ 0 := by
    rw [hermiteProfileFn]
    exact smul_ne_zero (Real.exp_pos _).ne' (by simpa [y₀] using hH)
  -- periodicity
  have hper : ∀ n : ℕ, hermiteProfileFn (m := m) ℓ (y₀ + (2 * n : ℝ) • t) = hermiteProfileFn ℓ y₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hξ : y₀ + (2 * n + 1 : ℝ) • t ≠ 0 := by
        intro h0
        have := congrArg (fun v => ⟪v, t⟫) h0
        simp only [inner_add_left, hy₀t, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left,
          zero_add] at this
        have ht2 : 0 < ‖t‖ ^ 2 := by positivity
        nlinarith
      have := hfe _ hξ
      rw [← ih]
      convert this.symm using 2 <;> push_cast <;> module
  -- decay
  set f : CliffordSchwartz m := ((𝔚).dirac ^ ℓ) (gaussianC m)
  have hf : ∀ y, f y = ((-1 : ℂ) ^ ℓ) • cliffordC m (hermiteProfileFn ℓ y) := fun y => by
    rw [dirac_pow_gaussianC_apply, hermiteProfileFn, map_smul, mul_smul, Complex.coe_smul]
  obtain ⟨C, hC0, hC⟩ := f.decay 1 0
  have hv : ‖f y₀‖ ≠ 0 := by
    rw [norm_ne_zero_iff, hf]
    exact smul_ne_zero (pow_ne_zero _ (by norm_num)) (fun h0 => hg0 (cliffordC_injective (by rw [h0, map_zero])))
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (2 * ‖t‖ * ‖f y₀‖))
  have hb := hC (y₀ + (2 * n : ℝ) • t)
  rw [pow_one, norm_iteratedFDeriv_zero, hf, hper, ← hf] at hb
  have hz : (2 * n : ℝ) * ‖t‖ ≤ ‖y₀ + (2 * n : ℝ) • t‖ := by
    have h1 := real_inner_le_norm (y₀ + (2 * n : ℝ) • t) t
    rw [inner_add_left, hy₀t, real_inner_smul_left, real_inner_self_eq_norm_sq, zero_add] at h1
    nlinarith
  have hpos : 0 < 2 * ‖t‖ * ‖f y₀‖ := by positivity
  rw [div_lt_iff₀ hpos] at hn
  nlinarith [norm_nonneg (f y₀)]

/-! ## The admissibility condition and the Clifford–Morlet CWT -/

/-- **`ψ_{k,ℓ} ∈ L¹ ∩ L²`** [BDeSDeSS08, §5]. -/
theorem integrable_memLp_cliffordMorletSchwartz (k ℓ : ℕ) (t : E) :
    Integrable (cliffordMorletSchwartz m k ℓ t) ∧ MemLp (cliffordMorletSchwartz m k ℓ t) 2 :=
  ⟨(cliffordMorletSchwartz m k ℓ t).integrable, (cliffordMorletSchwartz m k ℓ t).memLp 2⟩

/-- `ψ̂_{k,ℓ}(ξ) = (2π)^{m/2} (−i)^k (−1)^ℓ e^{−|ξ−t|²/2} ξ^k H_ℓ(ξ − t)`, the unnormalized transform. -/
theorem cliffordHat_cliffordMorletSchwartz (hm : 0 < m) (k ℓ : ℕ) (t ξ : E) :
    cliffordHat (cliffordMorletSchwartz m k ℓ t) ξ =
      ((((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((-Complex.I) ^ k * (-1) ^ ℓ *
        (Real.exp (-‖ξ - t‖ ^ 2 / 2) : ℂ))) •
        cliffordC m (ιₘ (WithLp.ofLp ξ) ^ k * cliffordHermiteRadial m 0 ℓ (WithLp.ofLp (ξ - t))) := by
  rw [cliffordHat_eq_unitaryFourier, unitaryFourier_cliffordMorletSchwartz hm, ← Complex.coe_smul, smul_smul]

/-- `xᵏ x̄ᵏ = |x|^{2k}`. -/
theorem ι_pow_mul_cliffordConj_ι_pow (x : EuclideanPoint m) (k : ℕ) :
    ιₘ x ^ k * cliffordConj (ιₘ x ^ k) = euclideanNormSq x ^ k • (1 : EuclideanCliffordAlgebra m) := by
  rw [cliffordConj_pow, cliffordConj_ι, ← (Commute.neg_right (Commute.refl (ιₘ x))).mul_pow, mul_neg,
    ι_mul_ι_self, neg_smul, neg_neg, smul_pow, one_pow]

/-- `H_{ℓ,k}(y) H̄_{ℓ,k}(y)` is real. -/
theorem exists_cliffordHermiteRadial_mul_conj (k ℓ : ℕ) (y : EuclideanPoint m) :
    ∃ r : ℝ, cliffordHermiteRadial m k ℓ y * cliffordConj (cliffordHermiteRadial m k ℓ y) =
      r • (1 : EuclideanCliffordAlgebra m) := by
  refine ⟨hermiteRadialProfile (m + 2 * k) ℓ (euclideanNormSq y) ^ 2 * euclideanNormSq y ^ (ℓ % 2), ?_⟩
  rw [cliffordHermiteRadial_eq_profile_smul, map_smul, smul_mul_smul_comm, ι_pow_mul_cliffordConj_ι_pow, smul_smul]
  congr 1; ring

/-- **`F[ψ_{k,ℓ}](ξ) F[ψ_{k,ℓ}](ξ)†` is scalar valued** [BDeSDeSS08, §5]. -/
theorem exists_cliffordHat_mul_dagger_cliffordMorletSchwartz (hm : 0 < m) (k ℓ : ℕ) (t ξ : E) :
    ∃ r : ℝ, cliffordCoordMul (cliffordHat (cliffordMorletSchwartz m k ℓ t) ξ)
      (cliffordDagger m (cliffordHat (cliffordMorletSchwartz m k ℓ t) ξ)) = (r : ℂ) • cliffordC m 1 := by
  obtain ⟨r, hr⟩ := exists_cliffordHermiteRadial_mul_conj (m := m) 0 ℓ (WithLp.ofLp (ξ - t))
  set c : ℂ := (((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((-Complex.I) ^ k * (-1) ^ ℓ *
    (Real.exp (-‖ξ - t‖ ^ 2 / 2) : ℂ)) with hcdef
  refine ⟨Complex.normSq c * (r * euclideanNormSq (WithLp.ofLp ξ) ^ k), ?_⟩
  rw [cliffordHat_cliffordMorletSchwartz hm, cliffordDagger_smul, cliffordDagger_cliffordC,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC, smul_smul,
    Complex.mul_conj, cliffordConj_mul, show ∀ a b c d : EuclideanCliffordAlgebra m, a * b * (c * d) = a * (b * c) * d
      from fun a b c d => by noncomm_ring, hr, mul_smul_comm, smul_mul_assoc, mul_one,
    ι_pow_mul_cliffordConj_ι_pow, smul_smul, map_smul, ← Complex.coe_smul, smul_smul]
  rw [← hcdef]
  congr 1
  push_cast; ring

/-- A Schwartz mother with `ψ̂(ξ₀) ≠ 0` at some `ξ₀ ≠ 0` has a positive admissibility constant. -/
theorem cliffordSpinAdmissibility_pos_of_cliffordHat_ne_zero {ψ : CliffordSchwartz m}
    (hψ : CliffordSpinAdmissible ψ) {ξ₀ : E} (hξ₀ : ξ₀ ≠ 0) (h : cliffordHat ψ ξ₀ ≠ 0) :
    0 < cliffordSpinAdmissibility m ψ := by
  rw [cliffordSpinAdmissibility, integral_pos_iff_support_of_nonneg (fun u => by positivity) hψ.integrable]
  set u₀ : E := (2 * Real.pi)⁻¹ • ξ₀
  have hu₀ : u₀ ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) hξ₀
  have hF : FourierTransform.fourier ψ u₀ ≠ 0 := by
    rw [fourier_eq_cliffordHat, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; exact h
  set U : Set E := {u | u ≠ 0} ∩ {u | FourierTransform.fourier ψ u ≠ 0}
  have hU : IsOpen U := isOpen_ne.inter (isOpen_ne_fun (FourierTransform.fourier ψ).continuous continuous_const)
  have hUne : U.Nonempty := ⟨u₀, hu₀, hF⟩
  refine lt_of_lt_of_le (hU.measure_pos volume hUne) (measure_mono fun u hu => ?_)
  rw [Function.mem_support]
  have h1 : 0 < ‖FourierTransform.fourier ψ u‖ := norm_pos_iff.2 hu.2
  have h2 : 0 < ‖u‖ := norm_pos_iff.2 hu.1
  positivity

/-- `ψ̂_{k,ℓ}` does not vanish identically off the origin, `m ≥ 2`. -/
theorem exists_cliffordHat_cliffordMorletSchwartz_ne_zero (hm : 2 ≤ m) (k ℓ : ℕ) (t : E) :
    ∃ ξ₀ : E, ξ₀ ≠ 0 ∧ cliffordHat (cliffordMorletSchwartz m k ℓ t) ξ₀ ≠ 0 := by
  obtain ⟨u, hu, hut⟩ := exists_ne_zero_inner_eq_zero hm t
  have hu' : WithLp.ofLp u ≠ 0 := fun h0 => hu (by simpa using congrArg (WithLp.toLp 2) h0)
  obtain ⟨c, hc, hH⟩ := exists_cliffordHermiteRadial_smul_ne_zero hu' 0 ℓ
  have hξ₀ : t + c • u ≠ 0 := by
    intro h0
    by_cases ht : t = 0
    · rw [ht, zero_add] at h0; exact hu ((smul_eq_zero.1 h0).resolve_left hc.ne')
    · have hut' : ⟪t, u⟫ = 0 := by rw [real_inner_comm]; exact hut
      have := congrArg (fun v => ⟪v, t⟫) h0
      simp only [inner_add_left, real_inner_smul_left, real_inner_comm t u, hut', mul_zero, add_zero,
        inner_zero_left, real_inner_self_eq_norm_sq] at this
      exact ht (norm_eq_zero.1 ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).1 this))
  refine ⟨t + c • u, hξ₀, ?_⟩
  rw [cliffordHat_cliffordMorletSchwartz (by omega), add_sub_cancel_left]
  refine smul_ne_zero ?_ fun h0 => ?_
  · refine mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < (2 * Real.pi) ^ ((m : ℝ) / 2)).ne')
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)) (pow_ne_zero _ (by norm_num)))
        (by exact_mod_cast (Real.exp_pos _).ne'))
  · have h1 : ιₘ (WithLp.ofLp (t + c • u)) ^ k * cliffordHermiteRadial m 0 ℓ (WithLp.ofLp (c • u)) = 0 :=
      cliffordC_injective (by rw [h0, map_zero])
    have h2 := congrArg (fun a => ιₘ (WithLp.ofLp (t + c • u)) ^ k * a) h1
    simp only [← mul_assoc, ι_pow_mul_ι_pow, smul_mul_assoc, one_mul, mul_zero] at h2
    have hne : (-euclideanNormSq (WithLp.ofLp (t + c • u))) ^ k ≠ 0 := by
      refine pow_ne_zero _ (neg_ne_zero.2 ?_)
      rw [← norm_sq_eq_euclideanNormSq_ofLp]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hξ₀)
    exact hH (by simpa using (smul_eq_zero.1 h2).resolve_left hne)

/-- **The admissibility condition** [BDeSDeSS08, §5]: for `k > 0` the Clifford–Morlet wavelet satisfies both
mother wavelet conditions, `ψ̂ ψ̂†` scalar and `∫ |ψ̂(ξ)|²/|ξ|ᵐ dξ < ∞`. -/
theorem cliffordSpinAdmissible_cliffordMorletSchwartz (hm : 0 < m) {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (t : E) :
    CliffordSpinAdmissible (cliffordMorletSchwartz m k ℓ t) :=
  cliffordSpinAdmissible_of_cliffordHat _ (exists_cliffordHat_mul_dagger_cliffordMorletSchwartz hm k ℓ t)
    (integrable_norm_sq_cliffordHat_div_of_integral_eq_zero hm _ (integral_cliffordMorletSchwartz hk ℓ t))

/-- **The constant** `C_{k,ℓ,t} = (2π)^m ∫ F[ψ](ξ) F[ψ](ξ)†/|ξ|ᵐ dV(ξ)`, in the unnormalized transform
`ψ̂ = (2π)^{m/2} F[ψ]`: `∫ ψ̂ ψ̂†/|ξ|ᵐ = C_{k,ℓ,t}`, a real scalar. -/
theorem integral_cliffordHat_mul_dagger_cliffordMorletSchwartz (hm : 0 < m) (k ℓ : ℕ) (t : E) :
    ∫ u : E, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat (cliffordMorletSchwartz m k ℓ t) u)
        (cliffordDagger m (cliffordHat (cliffordMorletSchwartz m k ℓ t) u)) =
      (cliffordSpinAdmissibility m (cliffordMorletSchwartz m k ℓ t) : ℂ) • cliffordC m 1 := by
  rw [integral_cliffordHat_mul_dagger_eq (exists_cliffordHat_mul_dagger_cliffordMorletSchwartz hm k ℓ t),
    cliffordHatAdmissibility_eq_cliffordSpinAdmissibility]

/-- **The admissibility constant is finite and positive**, `k > 0`, `m ≥ 2`. -/
theorem cliffordSpinAdmissibility_cliffordMorletSchwartz_pos (hm : 2 ≤ m) {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (t : E) :
    0 < cliffordSpinAdmissibility m (cliffordMorletSchwartz m k ℓ t) := by
  obtain ⟨ξ₀, hξ₀, h⟩ := exists_cliffordHat_cliffordMorletSchwartz_ne_zero hm k ℓ t
  exact cliffordSpinAdmissibility_pos_of_cliffordHat_ne_zero
    (cliffordSpinAdmissible_cliffordMorletSchwartz (by omega) hk ℓ t) hξ₀ h

/-- **The Parseval formula of the Clifford–Morlet CWT** [BDeSDeSS08, §5]: `[T f, T g] = ⟨f, g⟩` with
`T_{k,ℓ,t}[f](a, b, s) = ⟨ψ^{a,b,s}_{k,ℓ}, f⟩`, `ψ^{a,b,s}_{k,ℓ}(x) = a^{−m/2} s ψ_{k,ℓ}(s̄(x − b)s/a, t) s̄`, for
Schwartz signals, `k > 0`, `m ≥ 2`. -/
theorem cliffordSpinWaveletBracket_cliffordMorletSchwartz (hm : 2 ≤ m) {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (t : E)
    (f g : CliffordSchwartz m) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m (cliffordMorletSchwartz m k ℓ t))
        (cliffordSpinWaveletTransform (cliffordMorletSchwartz m k ℓ t) f)
        (cliffordSpinWaveletTransform (cliffordMorletSchwartz m k ℓ t) g) =
      ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_eq hm (cliffordSpinAdmissible_cliffordMorletSchwartz (by omega) hk ℓ t)
    (cliffordSpinAdmissibility_cliffordMorletSchwartz_pos hm hk ℓ t).ne' f g

/-- **The Clifford–Morlet CWT is an isometry** [BDeSDeSS08, §5] from `L²(ℝᵐ)` into
`L²(ℝ₊ × ℝᵐ × Spin(m), C_{k,ℓ,t}^{−1} a^{−(m+1)} da dV(b) ds)`, on Schwartz signals. -/
theorem lintegral_norm_sq_cliffordSpinWaveletTransform_cliffordMorletSchwartz (hm : 2 ≤ m) {k : ℕ} (hk : 0 < k)
    (ℓ : ℕ) (t : E) (f : CliffordSchwartz m) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (cliffordMorletSchwartz m k ℓ t) f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m (cliffordMorletSchwartz m k ℓ t) * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform hm (cliffordSpinAdmissible_cliffordMorletSchwartz (by omega) hk ℓ t) f

/-! ## The complex vector variable `z^c = x − it` -/

/-- **`(x − it)² = −|x|² + |t|² + 2i⟨x, t⟩`** [BDeSDeSS08, §3], a scalar in `ℂ_m`. -/
theorem cliffordCoordMul_sub_I_smul_self (x t : E) :
    cliffordCoordMul (cliffordVecCL m x - Complex.I • cliffordVecCL m t)
        (cliffordVecCL m x - Complex.I • cliffordVecCL m t) =
      ((-‖x‖ ^ 2 + ‖t‖ ^ 2 : ℝ) + 2 * ⟪x, t⟫ * Complex.I) • cliffordC m 1 := by
  have h1 := euclidean_ι_mul_ι_add_swap_eq (WithLp.ofLp x) (WithLp.ofLp t)
  have hxt : ∑ i, (WithLp.ofLp x) i * (WithLp.ofLp t) i = ⟪x, t⟫ := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hxt] at h1
  have h2 : ιₘ (WithLp.ofLp t) * ιₘ (WithLp.ofLp x) =
      (-2 * ⟪x, t⟫) • (1 : EuclideanCliffordAlgebra m) - ιₘ (WithLp.ofLp x) * ιₘ (WithLp.ofLp t) := by
    rw [← h1, add_sub_cancel_left]
  simp only [cliffordVecCL_apply, euclideanVec, cliffordCoordMul_sub_left, cliffordCoordMul_sub_right',
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC]
  rw [ι_mul_ι_self, ι_mul_ι_self, h2, ← norm_sq_eq_euclideanNormSq_ofLp, ← norm_sq_eq_euclideanNormSq_ofLp]
  simp only [map_sub, map_smul, ← Complex.coe_smul, smul_sub, smul_smul, add_smul]
  push_cast
  match_scalars
  · ring_nf; simp only [Complex.I_sq]; ring
  · ring

/-- **The Gabor weight** [BDeSDeSS08, §3]: `e^{i⟨x,t⟩ − |x|²/2} = exp((x − it)²/2) e^{−|t|²/2}`, with
`(x − it)² = −|x|² + |t|² + 2i⟨x, t⟩` (`cliffordCoordMul_sub_I_smul_self`). -/
theorem gaborWeight_eq_exp_sq (x t : E) :
    gaborWeight x t = Complex.exp ((((-‖x‖ ^ 2 + ‖t‖ ^ 2 : ℝ) : ℂ) + 2 * ⟪x, t⟫ * Complex.I) / 2) *
      (Real.exp (-‖t‖ ^ 2 / 2) : ℂ) := by
  rw [gaborWeight, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end CliffordAnalysis

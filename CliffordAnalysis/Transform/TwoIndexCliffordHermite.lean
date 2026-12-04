/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordPolynomialFunction

/-!
# The two-index Clifford–Hermite polynomials

[BDeSDeSS08, §§3–4]: the CK extension of the Gabor function (the classical Morlet wavelet)
`e^{φ(x,t)} = exp(i⟨x, t⟩ − |x|²/2)` in both variables `x` and `t` generates the **two-index Clifford–Hermite
polynomials** `H_{k,ℓ}(x, t)`, `ℂ_m`-valued, with the Rodrigues formula

`H_{k,ℓ}(x, t) = (−1)^{k+ℓ} e^{−φ(x,t)} ∂_x^k [e^{φ(x,t)} (ix)^ℓ]` [BDeSDeSS08, (4)].

They are built here on the smooth `ℂ_m`-valued functions of `x` (`smoothDiracWeylC`), `t` a parameter:

* `planeWaveMulC t` — multiplication by `e^{i⟨x, t⟩}`, with `∂ e^{i⟨x,t⟩} = e^{i⟨x,t⟩}(∂ + it)`
  (`smoothDiracWeylC_dirac_mul_planeWaveMulC`); `smoothVecMulC t` — left multiplication by the vector `t`;
  `gaussianMulC` — multiplication by `e^{−|x|²/2}`;
* `twoIndexCreation t = x − it − ∂_x` — the creation operator of [BDeSDeSS08, Remark 1];
* `twoIndexHermiteSmooth k ℓ t = (x − it − ∂)^k [(−ix)^ℓ]` and `twoIndexHermite k ℓ x t = H_{k,ℓ}(x, t)`;
* `twoIndexHermite_succ` — **the first recurrence** `H_{k+1,ℓ} = (x − it − ∂_x)[H_{k,ℓ}]` (Proposition 1);
* `dirac_pow_planeWave_gaussian` — `∂^k[e^{i⟨x,t⟩} e^{−|x|²/2} g] = (−1)^k e^{i⟨x,t⟩} e^{−|x|²/2} (x − it − ∂)^k g`,
  whence **the Rodrigues formula** (`twoIndexHermite_rodrigues`);
* `twoIndexHermite_mem_clifPolyFun`, `twoIndexHermite_sub_lead_mem_clifPolyFun` — **degree `k + ℓ` in `x`** with
  leading term `(−i)^ℓ x^{k+ℓ}` (Remark 2).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "𝔖" => smoothDiracWeylC m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Pointwise forms of `x` and `∂` -/

/-- `(x g)(ξ) = ξ g(ξ)` in `ℂ_m`. -/
theorem smoothDiracWeylC_pos_apply' (g : cliffordSmoothFun m) (ξ : E) :
    (𝔖).pos g ξ = cliffordCoordMul (cliffordVecCL m ξ) (g ξ) := by
  rw [smoothDiracWeylC_pos_apply, cliffordVecCL_eq_sum, cliffordCoordMul_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left]

/-- `(∂g)(ξ)` is the Dirac operator `diracC` of `ℂ_m`-valued functions. -/
theorem smoothDiracWeylC_dirac_apply' (g : cliffordSmoothFun m) (ξ : E) :
    (𝔖).dirac g ξ = diracC m g ξ := by
  rw [smoothDiracWeylC_dirac_apply, diracC]

/-- The iterated Dirac operator on smooth functions is the iterated `diracC`. -/
theorem iterate_diracC_coe (g : cliffordSmoothFun m) (k : ℕ) :
    (diracC m)^[k] g = ((𝔖).dirac ^ k) g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_apply_eq_comp]
    have : diracC m g = ((𝔖).dirac g : E → V) := funext fun ξ => (smoothDiracWeylC_dirac_apply' g ξ).symm
    rw [this, ih]

/-! ## The constant `1` and the powers of `x` -/

variable (m) in
/-- The constant function `1`. -/
def smoothOneC : cliffordSmoothFun m := ⟨fun _ => cliffordC m 1, mem_cliffordSmoothFun.2 contDiff_const⟩

@[simp]
theorem smoothOneC_apply (ξ : E) : smoothOneC m ξ = cliffordC m 1 := rfl

/-- `(xˡ 1)(ξ) = ξˡ`. -/
theorem pos_pow_smoothOneC_apply (ℓ : ℕ) (ξ : E) :
    (((𝔖).pos ^ ℓ) (smoothOneC m)) ξ = cliffordC m (ιₘ (WithLp.ofLp ξ) ^ ℓ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', mul_apply_eq_comp, smoothDiracWeylC_pos_apply', ih, pow_succ', cliffordVecCL_apply,
      euclideanVec, cliffordCoordMul_cliffordC]

/-! ## Multipliers -/

/-- `ξ ↦ e^{i⟨t, ξ⟩}` is smooth. -/
theorem contDiff_cexpInnerI (t : E) : ContDiff ℝ ∞ fun ξ : E => Complex.exp (⟪t, ξ⟫ * Complex.I) :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ((innerSL ℝ t).contDiff)).mul contDiff_const)

/-- The derivative of the plane wave. -/
theorem hasFDerivAt_cexpInnerI (t ξ : E) :
    HasFDerivAt (fun ξ : E => Complex.exp (⟪t, ξ⟫ * Complex.I))
      ((Complex.exp (⟪t, ξ⟫ * Complex.I) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ t))) ξ := by
  have h1 : HasFDerivAt (fun ξ : E => (⟪t, ξ⟫ : ℂ) * Complex.I) (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ t)))
      ξ := by
    have := (Complex.ofRealCLM.hasFDerivAt.comp ξ (innerSL ℝ t).hasFDerivAt).mul_const Complex.I
    convert this using 1
    ext v; simp [mul_comm]
  have := h1.cexp
  convert this using 1
  ext v; simp [smul_smul, mul_comm]

variable (m) in
/-- **Multiplication by the plane wave `e^{i⟨t, ξ⟩}`** on smooth functions. -/
def planeWaveMulC (t : E) : Module.End ℂ (cliffordSmoothFun m) where
  toFun g := ⟨fun ξ => Complex.exp (⟪t, ξ⟫ * Complex.I) • g ξ,
    mem_cliffordSmoothFun.2 ((contDiff_cexpInnerI t).smul (cliffordSmoothFun.contDiff g))⟩
  map_add' _ _ := cliffordSmoothFun.ext fun _ => smul_add _ _ _
  map_smul' c _ := cliffordSmoothFun.ext fun _ => smul_comm _ c _

@[simp]
theorem planeWaveMulC_apply (t : E) (g : cliffordSmoothFun m) (ξ : E) :
    planeWaveMulC m t g ξ = Complex.exp (⟪t, ξ⟫ * Complex.I) • g ξ := rfl

/-- **`∂ⱼ e^{i⟨t,ξ⟩} = e^{i⟨t,ξ⟩} (∂ⱼ + i tⱼ)`**. -/
theorem smoothDiracWeylC_D_mul_planeWaveMulC (t : E) (j : Fin m) :
    (𝔖).D j * planeWaveMulC m t = planeWaveMulC m t * (𝔖).D j +
      (Complex.I * (t j : ℂ)) • planeWaveMulC m t :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, cliffordSmoothFun.add_apply,
      cliffordSmoothFun.smul_apply, planeWaveMulC_apply, smoothDiracWeylC_D_apply]
    rw [show ((planeWaveMulC m t g : cliffordSmoothFun m) : E → V) =
      fun x => Complex.exp (⟪t, x⟫ * Complex.I) • g x from rfl,
      fderiv_fun_smul ((hasFDerivAt_cexpInnerI t ξ).differentiableAt) (cliffordSmoothFun.differentiable g ξ),
      (hasFDerivAt_cexpInnerI t ξ).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [inner_unitVec, smul_smul]
    congr 1
    ring_nf

/-- `xⱼ` commutes with the plane wave. -/
theorem smoothDiracWeylC_X_mul_planeWaveMulC (t : E) (j : Fin m) :
    (𝔖).X j * planeWaveMulC m t = planeWaveMulC m t * (𝔖).X j :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp [smul_comm ((ξ j : ℝ) : ℂ)]

/-- `eⱼ` commutes with the plane wave. -/
theorem smoothDiracWeylC_G_mul_planeWaveMulC (t : E) (j : Fin m) :
    (𝔖).G j * planeWaveMulC m t = planeWaveMulC m t * (𝔖).G j :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp

variable (m) in
/-- **Left multiplication by the vector `t`**: `t = ∑ⱼ tⱼ eⱼ`. -/
def smoothVecMulC (t : E) : Module.End ℂ (cliffordSmoothFun m) := ∑ j, ((t j : ℝ) : ℂ) • (𝔖).G j

theorem smoothVecMulC_apply (t : E) (g : cliffordSmoothFun m) (ξ : E) :
    smoothVecMulC m t g ξ = cliffordCoordMul (cliffordVecCL m t) (g ξ) := by
  simp only [smoothVecMulC, LinearMap.sum_apply, LinearMap.smul_apply, cliffordSmoothFun.sum_apply,
    cliffordSmoothFun.smul_apply, smoothDiracWeylC_G_apply]
  rw [cliffordVecCL_eq_sum, cliffordCoordMul_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left]

theorem smoothVecMulC_add (t s : E) : smoothVecMulC m (t + s) = smoothVecMulC m t + smoothVecMulC m s := by
  simp [smoothVecMulC, add_smul, Finset.sum_add_distrib]

theorem smoothVecMulC_smul (c : ℝ) (t : E) : smoothVecMulC m (c • t) = (c : ℂ) • smoothVecMulC m t := by
  simp [smoothVecMulC, Finset.smul_sum, smul_smul]

theorem smoothVecMulC_single (j : Fin m) : smoothVecMulC m (EuclideanSpace.single j 1) = (𝔖).G j := by
  rw [smoothVecMulC, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **`∂ e^{i⟨t,ξ⟩} = e^{i⟨t,ξ⟩} (∂ + it)`**. -/
theorem smoothDiracWeylC_dirac_mul_planeWaveMulC (t : E) :
    (𝔖).dirac * planeWaveMulC m t = planeWaveMulC m t * ((𝔖).dirac + Complex.I • smoothVecMulC m t) := by
  simp only [DiracWeylSystem.dirac, smoothVecMulC, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, smoothDiracWeylC_D_mul_planeWaveMulC, mul_add, ← mul_assoc, smoothDiracWeylC_G_mul_planeWaveMulC,
    mul_assoc, mul_smul_comm, ← mul_assoc, smoothDiracWeylC_G_mul_planeWaveMulC, smul_smul]
  simp only [mul_smul_comm, mul_comm Complex.I]

/-- The plane wave commutes with left multiplication by a vector. -/
theorem smoothVecMulC_mul_planeWaveMulC (s t : E) :
    smoothVecMulC m s * planeWaveMulC m t = planeWaveMulC m t * smoothVecMulC m s := by
  simp only [smoothVecMulC, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    smoothDiracWeylC_G_mul_planeWaveMulC]

/-- The plane wave commutes with `x`. -/
theorem smoothDiracWeylC_pos_mul_planeWaveMulC (t : E) :
    (𝔖).pos * planeWaveMulC m t = planeWaveMulC m t * (𝔖).pos := by
  simp only [DiracWeylSystem.pos, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, smoothDiracWeylC_X_mul_planeWaveMulC, ← mul_assoc, smoothDiracWeylC_G_mul_planeWaveMulC, mul_assoc]

variable (m) in
/-- **Multiplication by the Gaussian `e^{−|ξ|²/2}`**. -/
def gaussianMulC : Module.End ℂ (cliffordSmoothFun m) := smoothRadialMulC _ contDiff_exp_neg_half

theorem gaussianMulC_apply (g : cliffordSmoothFun m) (ξ : E) :
    gaussianMulC m g ξ = ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • g ξ := rfl

/-- **`∂ e^{−|ξ|²/2} = e^{−|ξ|²/2} (∂ − x)`**. -/
theorem smoothDiracWeylC_dirac_mul_gaussianMulC :
    (𝔖).dirac * gaussianMulC m = gaussianMulC m * ((𝔖).dirac - (𝔖).pos) :=
  LinearMap.ext fun g => smoothDiracWeylC_dirac_expNegHalf g

theorem smoothDiracWeylC_pos_mul_gaussianMulC : (𝔖).pos * gaussianMulC m = gaussianMulC m * (𝔖).pos := by
  simp only [DiracWeylSystem.pos, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, gaussianMulC, smoothDiracWeylC_X_mul_radialMul, ← mul_assoc, smoothDiracWeylC_G_mul_radialMul,
    mul_assoc]

theorem smoothVecMulC_mul_gaussianMulC (t : E) :
    smoothVecMulC m t * gaussianMulC m = gaussianMulC m * smoothVecMulC m t :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, smoothVecMulC_apply, gaussianMulC_apply, gaussianMulC_apply,
      smoothVecMulC_apply, cliffordCoordMul_smul_right]

theorem planeWaveMulC_mul_gaussianMulC (t : E) :
    planeWaveMulC m t * gaussianMulC m = gaussianMulC m * planeWaveMulC m t :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, planeWaveMulC_apply, gaussianMulC_apply, gaussianMulC_apply,
      planeWaveMulC_apply, smul_comm]

/-! ## The creation operator and the polynomials -/

variable (m) in
/-- **The creation operator** `x − it − ∂_x` of [BDeSDeSS08, Remark 1]. -/
def twoIndexCreation (t : E) : Module.End ℂ (cliffordSmoothFun m) :=
  (𝔖).pos - Complex.I • smoothVecMulC m t - (𝔖).dirac

/-! ### The algebra in a general ring

`Module.End ℂ (cliffordSmoothFun m)` carries the subtraction of `LinearMap` beside that of its ring structure; the
identities below are proved in a general `ℂ`-algebra and applied by definitional unfolding. -/

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `∂ (M N) = −M N (x − it − ∂)` from `∂ M = M (∂ + it)`, `∂ N = N (∂ − x)`, `t N = N t`. -/
theorem ring_dirac_mul_MN {D P T M N : R} (hM : D * M = M * (D + Complex.I • T)) (hN : D * N = N * (D - P))
    (hTN : T * N = N * T) : D * (M * N) = -(M * N * (P - Complex.I • T - D)) := by
  have hT : (Complex.I • T) * N = N * (Complex.I • T) := by rw [smul_mul_assoc, hTN, mul_smul_comm]
  rw [← mul_assoc, hM, mul_assoc, add_mul, hN, hT]
  generalize Complex.I • T = U
  noncomm_ring

/-- `∂^k (M N) = (−1)^k M N (x − it − ∂)^k`. -/
theorem ring_dirac_pow_mul_MN {D P T M N : R} (hM : D * M = M * (D + Complex.I • T)) (hN : D * N = N * (D - P))
    (hTN : T * N = N * T) (k : ℕ) :
    D ^ k * (M * N) = (-1 : ℂ) ^ k • (M * N * (P - Complex.I • T - D) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc D (M * N), ring_dirac_mul_MN hM hN hTN,
      pow_succ, pow_succ', mul_neg_one, neg_smul, ← smul_neg, neg_mul, mul_assoc (M * N)]

end Ring

/-- **`∂[e^{i⟨x,t⟩} e^{−|x|²/2} g] = −e^{i⟨x,t⟩} e^{−|x|²/2} (x − it − ∂) g`**. -/
theorem smoothDiracWeylC_dirac_mul_planeWave_gaussian (t : E) :
    (𝔖).dirac * (planeWaveMulC m t * gaussianMulC m) =
      -(planeWaveMulC m t * gaussianMulC m * twoIndexCreation m t) :=
  ring_dirac_mul_MN (R := Module.End ℂ (cliffordSmoothFun m)) (smoothDiracWeylC_dirac_mul_planeWaveMulC t) smoothDiracWeylC_dirac_mul_gaussianMulC
    (smoothVecMulC_mul_gaussianMulC t)

/-- **`∂^k[e^{i⟨x,t⟩} e^{−|x|²/2} g] = (−1)^k e^{i⟨x,t⟩} e^{−|x|²/2} (x − it − ∂)^k g`**. -/
theorem dirac_pow_planeWave_gaussian (t : E) (k : ℕ) :
    (𝔖).dirac ^ k * (planeWaveMulC m t * gaussianMulC m) =
      (-1 : ℂ) ^ k • (planeWaveMulC m t * gaussianMulC m * twoIndexCreation m t ^ k) :=
  ring_dirac_pow_mul_MN (R := Module.End ℂ (cliffordSmoothFun m)) (smoothDiracWeylC_dirac_mul_planeWaveMulC t) smoothDiracWeylC_dirac_mul_gaussianMulC
    (smoothVecMulC_mul_gaussianMulC t) k

variable (m) in
/-- **The two-index Clifford–Hermite polynomials** as smooth functions of `x`:
`H_{k,ℓ}(·, t) = (x − it − ∂)^k [(−ix)^ℓ]`. -/
def twoIndexHermiteSmooth (k ℓ : ℕ) (t : E) : cliffordSmoothFun m :=
  (twoIndexCreation m t ^ k) ((-Complex.I) ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m))

variable (m) in
/-- **The two-index Clifford–Hermite polynomial** `H_{k,ℓ}(x, t)` [BDeSDeSS08, §3]. -/
def twoIndexHermite (k ℓ : ℕ) (x t : E) : V := twoIndexHermiteSmooth m k ℓ t x

/-- `H_{0,ℓ}(x, t) = (−ix)^ℓ`. -/
theorem twoIndexHermite_zero (ℓ : ℕ) (x t : E) :
    twoIndexHermite m 0 ℓ x t = (-Complex.I) ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp x) ^ ℓ) := by
  rw [twoIndexHermite, twoIndexHermiteSmooth, pow_zero, one_apply_eq_self, cliffordSmoothFun.smul_apply,
    pos_pow_smoothOneC_apply]

/-- **The first recurrence** [BDeSDeSS08, Proposition 1]: `H_{k+1,ℓ}(x, t) = (x − it − ∂_x)[H_{k,ℓ}(x, t)]`. -/
theorem twoIndexHermite_succ (k ℓ : ℕ) (x t : E) :
    twoIndexHermite m (k + 1) ℓ x t =
      cliffordCoordMul (cliffordVecCL m x - Complex.I • cliffordVecCL m t) (twoIndexHermite m k ℓ x t) -
        diracC m (fun y => twoIndexHermite m k ℓ y t) x := by
  rw [twoIndexHermite, twoIndexHermiteSmooth, pow_succ', mul_apply_eq_comp, ← twoIndexHermiteSmooth,
    twoIndexCreation]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply,
    smoothDiracWeylC_pos_apply', smoothVecMulC_apply, smoothDiracWeylC_dirac_apply']
  rw [cliffordCoordMul_sub_left, cliffordCoordMul_smul_left]
  rfl

/-! ## The Rodrigues formula -/

/-- **The Gabor function** `e^{φ(x,t)} = exp(i⟨x, t⟩ − |x|²/2)`, the classical Morlet wavelet. -/
def gaborWeight (x t : E) : ℂ := Complex.exp (⟪x, t⟫ * Complex.I - ‖x‖ ^ 2 / 2)

theorem gaborWeight_ne_zero (x t : E) : gaborWeight x t ≠ 0 := Complex.exp_ne_zero _

/-- `e^{i⟨t,ξ⟩} e^{−|ξ|²/2} g(ξ) = e^{φ(ξ,t)} g(ξ)`. -/
theorem planeWaveMulC_gaussianMulC_apply (t : E) (g : cliffordSmoothFun m) (ξ : E) :
    planeWaveMulC m t (gaussianMulC m g) ξ = gaborWeight ξ t • g ξ := by
  rw [planeWaveMulC_apply, gaussianMulC_apply, smul_smul, gaborWeight, sub_eq_add_neg, Complex.exp_add,
    real_inner_comm]
  congr 2
  push_cast
  ring_nf

/-- **The Rodrigues formula** [BDeSDeSS08, (4)]:
`H_{k,ℓ}(x, t) = (−1)^{k+ℓ} e^{−φ(x,t)} ∂_x^k [e^{φ(x,t)} (ix)^ℓ]`. -/
theorem twoIndexHermite_rodrigues (k ℓ : ℕ) (x t : E) :
    twoIndexHermite m k ℓ x t = ((-1 : ℂ) ^ (k + ℓ) * (gaborWeight x t)⁻¹) •
      (diracC m)^[k] (fun y => gaborWeight y t • (Complex.I ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp y) ^ ℓ))) x := by
  set g : cliffordSmoothFun m := Complex.I ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)
  have hg : (fun y => gaborWeight y t • (Complex.I ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp y) ^ ℓ))) =
      (planeWaveMulC m t (gaussianMulC m g) : E → V) := funext fun y => by
    rw [planeWaveMulC_gaussianMulC_apply, cliffordSmoothFun.smul_apply, pos_pow_smoothOneC_apply]
  have hD := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T g) (dirac_pow_planeWave_gaussian t k)
  simp only [mul_apply_eq_comp, LinearMap.smul_apply] at hD
  have hgℓ : g = (-1 : ℂ) ^ ℓ • ((-Complex.I) ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)) := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg]
  have key : (diracC m)^[k] (fun y => gaborWeight y t • (Complex.I ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp y) ^ ℓ))) x =
      ((-1 : ℂ) ^ k * gaborWeight x t * (-1) ^ ℓ) • twoIndexHermite m k ℓ x t := by
    rw [hg, iterate_diracC_coe, hD, cliffordSmoothFun.smul_apply, planeWaveMulC_gaussianMulC_apply, hgℓ, map_smul,
      cliffordSmoothFun.smul_apply, smul_smul, smul_smul]
    rfl
  have hw := gaborWeight_ne_zero x t
  rw [key, smul_smul, show (-1 : ℂ) ^ (k + ℓ) * (gaborWeight x t)⁻¹ * ((-1) ^ k * gaborWeight x t * (-1) ^ ℓ) =
    ((-1) ^ (k + ℓ) * ((-1) ^ k * (-1) ^ ℓ)) * ((gaborWeight x t)⁻¹ * gaborWeight x t) by ring,
    inv_mul_cancel₀ hw, mul_one, ← pow_add, ← pow_add, ← two_mul, pow_mul]
  simp

/-! ## The degree in `x` -/

/-- `x` raises the degree by one. -/
theorem pos_mem_clifPolyFun {d : ℕ} {g : cliffordSmoothFun m} (hg : (g : E → V) ∈ clifPolyFun m d) :
    ((𝔖).pos g : E → V) ∈ clifPolyFun m (d + 1) := by
  have : ((𝔖).pos g : E → V) = fun x => cliffordCoordMul (cliffordVecCL m x) (g x) :=
    funext fun x => smoothDiracWeylC_pos_apply' g x
  rw [this]; exact vec_mul_mem_clifPolyFun hg

/-- `∂` lowers the degree by one. -/
theorem dirac_mem_clifPolyFun {d : ℕ} {g : cliffordSmoothFun m} (hg : (g : E → V) ∈ clifPolyFun m d) :
    ((𝔖).dirac g : E → V) ∈ clifPolyFun m (d - 1) := by
  have : ((𝔖).dirac g : E → V) = fun x => ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ g x (unitVec j)) :=
    funext fun x => smoothDiracWeylC_dirac_apply g x
  rw [this]
  exact sum_mem_clifPolyFun' _ fun j _ => clm_comp_mem_clifPolyFun _ (fderiv_apply_mem_clifPolyFun _ hg)

/-- The creation operator raises the degree by one. -/
theorem twoIndexCreation_mem_clifPolyFun (t : E) {d : ℕ} {g : cliffordSmoothFun m}
    (hg : (g : E → V) ∈ clifPolyFun m d) : (twoIndexCreation m t g : E → V) ∈ clifPolyFun m (d + 1) := by
  have e : (twoIndexCreation m t g : E → V) = fun x => (𝔖).pos g x +
      (-Complex.I) • cliffordCoordMul (cliffordVecCL m t) (g x) + (-1 : ℂ) • (𝔖).dirac g x := funext fun x => by
    rw [twoIndexCreation]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply,
      smoothVecMulC_apply]
    rw [neg_smul, neg_smul, one_smul, sub_eq_add_neg, sub_eq_add_neg]
  rw [e]
  refine add_mem_clifPolyFun' (add_mem_clifPolyFun' (pos_mem_clifPolyFun hg)
    (smul_mem_clifPolyFun' _ (clifPolyFun_mono (by omega) (const_mul_mem_clifPolyFun _ hg))))
    (smul_mem_clifPolyFun' _ (clifPolyFun_mono (by omega) (dirac_mem_clifPolyFun hg)))

theorem pos_pow_smoothOneC_mem_clifPolyFun (ℓ : ℕ) :
    ((((𝔖).pos ^ ℓ) (smoothOneC m)) : E → V) ∈ clifPolyFun m ℓ := by
  have : ((((𝔖).pos ^ ℓ) (smoothOneC m)) : E → V) = fun x => cliffordC m (ιₘ (WithLp.ofLp x) ^ ℓ) :=
    funext fun x => pos_pow_smoothOneC_apply ℓ x
  rw [this]; exact vecPow_mem_clifPolyFun ℓ

/-- **`H_{k,ℓ}(x, t)` is a polynomial of degree `≤ k + ℓ` in `x`** [BDeSDeSS08, Remark 2]. -/
theorem twoIndexHermite_mem_clifPolyFun (k ℓ : ℕ) (t : E) :
    (fun x => twoIndexHermite m k ℓ x t) ∈ clifPolyFun m (k + ℓ) := by
  induction k with
  | zero =>
    have : (fun x => twoIndexHermite m 0 ℓ x t) = fun x => (-Complex.I) ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp x) ^ ℓ) :=
      funext fun x => twoIndexHermite_zero ℓ x t
    rw [this, zero_add]; exact smul_mem_clifPolyFun' _ (vecPow_mem_clifPolyFun ℓ)
  | succ k ih =>
    have := twoIndexCreation_mem_clifPolyFun (m := m) t (g := twoIndexHermiteSmooth m k ℓ t) ih
    rw [show k + 1 + ℓ = k + ℓ + 1 by ring]
    convert this using 1
    funext x
    rw [twoIndexHermite, twoIndexHermiteSmooth, pow_succ', mul_apply_eq_comp]
    rfl

/-- **The leading term in `x`** [BDeSDeSS08, Remark 2]: `H_{k,ℓ}(x, t) − (−i)^ℓ x^{k+ℓ}` has degree `< k + ℓ`, so
`H_{k,ℓ}` has degree exactly `k + ℓ` in `x`. -/
theorem cliffordCoordMul_sub_right' (x y z : V) :
    cliffordCoordMul x (y - z) = cliffordCoordMul x y - cliffordCoordMul x z :=
  (cliffordCoordMulL m x).map_sub y z

theorem twoIndexHermite_sub_lead_mem_clifPolyFun (k ℓ : ℕ) (t : E) :
    (fun x => twoIndexHermite m k ℓ x t - (-Complex.I) ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp x) ^ (k + ℓ))) ∈
      clifPolyFun m (k + ℓ - 1) := by
  induction k with
  | zero =>
    have : (fun x => twoIndexHermite m 0 ℓ x t - (-Complex.I) ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp x) ^ (0 + ℓ))) =
        fun _ => 0 := funext fun x => by rw [twoIndexHermite_zero, zero_add, sub_self]
    rw [this]; exact zero_mem_clifPolyFun' _
  | succ k ih =>
    have e : (fun x => twoIndexHermite m (k + 1) ℓ x t -
        (-Complex.I) ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp x) ^ (k + 1 + ℓ))) = fun x =>
        cliffordCoordMul (cliffordVecCL m x) (twoIndexHermite m k ℓ x t -
          (-Complex.I) ^ ℓ • cliffordC m (ιₘ (WithLp.ofLp x) ^ (k + ℓ))) +
        (-Complex.I) • cliffordCoordMul (cliffordVecCL m t) (twoIndexHermite m k ℓ x t) +
        (-1 : ℂ) • diracC m (fun y => twoIndexHermite m k ℓ y t) x := funext fun x => by
      rw [twoIndexHermite_succ, cliffordCoordMul_sub_left, cliffordCoordMul_sub_right', cliffordCoordMul_smul_left,
        cliffordCoordMul_smul_right, cliffordVecCL_apply, euclideanVec, cliffordCoordMul_cliffordC,
        show k + 1 + ℓ = (k + ℓ) + 1 by ring, pow_succ']
      simp only [neg_smul, one_smul]
      abel
    rw [e, show k + 1 + ℓ - 1 = k + ℓ by omega]
    have hd : (fun x => diracC m (fun y => twoIndexHermite m k ℓ y t) x) ∈ clifPolyFun m (k + ℓ) := by
      have := dirac_mem_clifPolyFun (twoIndexHermite_mem_clifPolyFun (m := m) k ℓ t)
      refine clifPolyFun_mono (Nat.sub_le (k + ℓ) 1) ?_
      convert this using 1
      funext x
      rw [smoothDiracWeylC_dirac_apply']
      rfl
    refine add_mem_clifPolyFun' (add_mem_clifPolyFun' ?_ (smul_mem_clifPolyFun' _
      (const_mul_mem_clifPolyFun _ (twoIndexHermite_mem_clifPolyFun k ℓ t)))) (smul_mem_clifPolyFun' _ hd)
    rcases Nat.eq_zero_or_pos (k + ℓ) with h | h
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ ℓ = 0 := by omega
      have h0 : ∀ x : E, twoIndexHermite m 0 0 x t -
          (-Complex.I) ^ 0 • cliffordC m (ιₘ (WithLp.ofLp x) ^ (0 + 0)) = 0 :=
        fun x => by rw [twoIndexHermite_zero]; simp
      simp only [h0]
      simpa [cliffordCoordMul] using zero_mem_clifPolyFun' (m := m) (0 + 0)
    · have := vec_mul_mem_clifPolyFun ih
      rwa [show k + ℓ - 1 + 1 = k + ℓ by omega] at this

/-! ## The dependence on `t` -/

theorem smoothVecMulC_zero : smoothVecMulC m (0 : E) = 0 := by simp [smoothVecMulC]

/-- `x − it − ∂ = (x − ∂) − it`. -/
theorem twoIndexCreation_apply' (t : E) (g : cliffordSmoothFun m) :
    twoIndexCreation m t g = twoIndexCreation m 0 g - Complex.I • smoothVecMulC m t g := by
  simp only [twoIndexCreation, smoothVecMulC_zero, smul_zero, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, sub_zero]
  abel

/-- `T(t F)(x) = ∑ⱼ tⱼ (T eⱼ F)(x)` for an operator `T`. -/
theorem apply_smoothVecMulC_apply (T : Module.End ℂ (cliffordSmoothFun m)) (t : E) (F : cliffordSmoothFun m)
    (x : E) : T (smoothVecMulC m t F) x = ∑ j, ((t j : ℝ) : ℂ) • ((T * (𝔖).G j) F) x := by
  rw [smoothVecMulC, LinearMap.sum_apply, map_sum, cliffordSmoothFun.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, map_smul, cliffordSmoothFun.smul_apply, mul_apply_eq_comp]

/-- **`t ↦ T((x − it − ∂)^k g)(x)` is a polynomial of degree `≤ k` in `t`**. -/
theorem apply_twoIndexCreation_pow_mem_clifPolyFun (g : cliffordSmoothFun m) (x : E) (k : ℕ) :
    ∀ T : Module.End ℂ (cliffordSmoothFun m),
      (fun t => T ((twoIndexCreation m t ^ k) g) x) ∈ clifPolyFun m k := by
  induction k with
  | zero => intro T; simpa using const_mem_clifPolyFun (m := m) 0 (T g x)
  | succ k ih =>
    intro T
    have e : (fun t => T ((twoIndexCreation m t ^ (k + 1)) g) x) = fun t =>
        ((T * twoIndexCreation m 0) ((twoIndexCreation m t ^ k) g)) x +
          (-Complex.I) • ∑ j, ((t j : ℝ) : ℂ) • ((T * (𝔖).G j) ((twoIndexCreation m t ^ k) g)) x :=
      funext fun t => by
        rw [pow_succ', mul_apply_eq_comp, twoIndexCreation_apply', map_sub, map_smul, cliffordSmoothFun.sub_apply,
          cliffordSmoothFun.smul_apply, apply_smoothVecMulC_apply, mul_apply_eq_comp, neg_smul, sub_eq_add_neg]
    rw [e]
    exact add_mem_clifPolyFun' (clifPolyFun_mono (by omega) (ih _))
      (smul_mem_clifPolyFun' _ (sum_mem_clifPolyFun' _ fun j _ => coord_smul_mem_clifPolyFun j (ih _)))

/-- `(tᵏ g)(x) = tᵏ g(x)`. -/
theorem smoothVecMulC_pow_apply (t : E) (k : ℕ) (g : cliffordSmoothFun m) (x : E) :
    (smoothVecMulC m t ^ k) g x = cliffordCoordMul (cliffordC m (ιₘ (WithLp.ofLp t) ^ k)) (g x) := by
  induction k with
  | zero => simp [cliffordCoordMul_cliffordC_left, cliffordMulC_one]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, smoothVecMulC_apply, ih, ← cliffordCoordMul_assoc, cliffordVecCL_apply,
      euclideanVec, cliffordCoordMul_cliffordC, ← pow_succ']

/-- **The leading term in `t`**: `T((x − it − ∂)^k g)(x) − (−i)^k T(tᵏ g)(x)` has degree `< k` in `t`. -/
theorem apply_twoIndexCreation_pow_sub_lead_mem_clifPolyFun (g : cliffordSmoothFun m) (x : E) (k : ℕ) :
    ∀ T : Module.End ℂ (cliffordSmoothFun m),
      (fun t => T ((twoIndexCreation m t ^ k) g) x - (-Complex.I) ^ k • T ((smoothVecMulC m t ^ k) g) x) ∈
        clifPolyFun m (k - 1) := by
  induction k with
  | zero => intro T; simpa using zero_mem_clifPolyFun' (m := m) 0
  | succ k ih =>
    intro T
    have e : (fun t => T ((twoIndexCreation m t ^ (k + 1)) g) x -
        (-Complex.I) ^ (k + 1) • T ((smoothVecMulC m t ^ (k + 1)) g) x) = fun t =>
        ((T * twoIndexCreation m 0) ((twoIndexCreation m t ^ k) g)) x +
          (-Complex.I) • ∑ j, ((t j : ℝ) : ℂ) • (((T * (𝔖).G j) ((twoIndexCreation m t ^ k) g)) x -
            (-Complex.I) ^ k • ((T * (𝔖).G j) ((smoothVecMulC m t ^ k) g)) x) :=
      funext fun t => by
        rw [pow_succ' (twoIndexCreation m t), mul_apply_eq_comp, twoIndexCreation_apply', map_sub, map_smul,
          cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply, apply_smoothVecMulC_apply,
          pow_succ' (smoothVecMulC m t), mul_apply_eq_comp, apply_smoothVecMulC_apply, pow_succ' (-Complex.I)]
        have hs : ∑ j, ((t j : ℝ) : ℂ) • (((T * (𝔖).G j) ((twoIndexCreation m t ^ k) g)) x -
            (-Complex.I) ^ k • ((T * (𝔖).G j) ((smoothVecMulC m t ^ k) g)) x) =
            ∑ j, ((t j : ℝ) : ℂ) • ((T * (𝔖).G j) ((twoIndexCreation m t ^ k) g)) x -
              (-Complex.I) ^ k • ∑ j, ((t j : ℝ) : ℂ) • ((T * (𝔖).G j) ((smoothVecMulC m t ^ k) g)) x := by
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_comm ((-Complex.I) ^ k)]
        rw [hs, mul_apply_eq_comp]
        module
    rw [e, show k + 1 - 1 = k by omega]
    refine add_mem_clifPolyFun' (apply_twoIndexCreation_pow_mem_clifPolyFun g x k _)
      (smul_mem_clifPolyFun' _ (sum_mem_clifPolyFun' _ fun j _ => ?_))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using zero_mem_clifPolyFun' (m := m) 0
    · have := coord_smul_mem_clifPolyFun j (ih (T * (𝔖).G j))
      rwa [show k - 1 + 1 = k by omega] at this

/-- **`H_{k,ℓ}(x, t)` is a polynomial of degree `≤ k` in `t`** [BDeSDeSS08, Remark 2]. -/
theorem twoIndexHermite_mem_clifPolyFun_snd (k ℓ : ℕ) (x : E) :
    (fun t => twoIndexHermite m k ℓ x t) ∈ clifPolyFun m k :=
  apply_twoIndexCreation_pow_mem_clifPolyFun _ x k 1

/-- **The leading term in `t`** [BDeSDeSS08, Remark 2]: `H_{k,ℓ}(x, t) − (−i)^{k+ℓ} tᵏ xˡ` has degree `< k` in `t`, so
`H_{k,ℓ}` has degree exactly `k` in `t`. -/
theorem twoIndexHermite_sub_lead_mem_clifPolyFun_snd (k ℓ : ℕ) (x : E) :
    (fun t => twoIndexHermite m k ℓ x t -
      (-Complex.I) ^ (k + ℓ) • cliffordC m (ιₘ (WithLp.ofLp t) ^ k * ιₘ (WithLp.ofLp x) ^ ℓ)) ∈
      clifPolyFun m (k - 1) := by
  have h := apply_twoIndexCreation_pow_sub_lead_mem_clifPolyFun
    ((-Complex.I) ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)) x k 1
  convert h using 2 with t
  simp only [one_apply_eq_self]
  rw [smoothVecMulC_pow_apply, cliffordSmoothFun.smul_apply, pos_pow_smoothOneC_apply, cliffordCoordMul_smul_right,
    cliffordCoordMul_cliffordC, smul_smul, ← pow_add]
  rfl

/-! ### The derivative in `t` -/

variable (m) in
/-- The derivative of `(x − it − ∂)^k` in the direction `eⱼ` of `t`:
`𝔇₀ = 0`, `𝔇_{k+1} = (−i eⱼ)(x − it − ∂)^k + (x − it − ∂) 𝔇_k`. -/
def twoIndexDeriv (t : E) (j : Fin m) : ℕ → Module.End ℂ (cliffordSmoothFun m)
  | 0 => 0
  | k + 1 => (-Complex.I) • ((𝔖).G j * twoIndexCreation m t ^ k) + twoIndexCreation m t * twoIndexDeriv t j k

/-- `x − i(t + s eⱼ) − ∂ = (x − it − ∂) − i s eⱼ`. -/
theorem twoIndexCreation_add_smul_apply (t : E) (j : Fin m) (s : ℝ) (g : cliffordSmoothFun m) :
    twoIndexCreation m (t + s • unitVec j) g = twoIndexCreation m t g - (Complex.I * s) • (𝔖).G j g := by
  rw [twoIndexCreation_apply', twoIndexCreation_apply' t, smoothVecMulC_add, smoothVecMulC_smul, unitVec,
    smoothVecMulC_single, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
  abel

/-- **The derivative in `t`** of `s ↦ T((x − i(t + s eⱼ) − ∂)^k g)(x)` at `s = 0` is `T(𝔇_k g)(x)`. -/
theorem hasDerivAt_apply_twoIndexCreation_pow (g : cliffordSmoothFun m) (x t : E) (j : Fin m) (k : ℕ) :
    ∀ T : Module.End ℂ (cliffordSmoothFun m),
      HasDerivAt (fun s : ℝ => T ((twoIndexCreation m (t + s • unitVec j) ^ k) g) x)
        (T (twoIndexDeriv m t j k g) x) 0 := by
  induction k with
  | zero => intro T; simpa [twoIndexDeriv] using hasDerivAt_const (0 : ℝ) (T g x)
  | succ k ih =>
    intro T
    have e : (fun s : ℝ => T ((twoIndexCreation m (t + s • unitVec j) ^ (k + 1)) g) x) = fun s =>
        ((T * twoIndexCreation m t) ((twoIndexCreation m (t + s • unitVec j) ^ k) g)) x +
          (-Complex.I) • (s • ((T * (𝔖).G j) ((twoIndexCreation m (t + s • unitVec j) ^ k) g)) x) :=
      funext fun s => by
        rw [pow_succ', mul_apply_eq_comp, twoIndexCreation_add_smul_apply, map_sub, map_smul,
          cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          sub_eq_add_neg, ← neg_smul, ← Complex.coe_smul, smul_smul, neg_mul]
    rw [e]
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul (ih (T * (𝔖).G j))).const_smul (-Complex.I)
    have h1 := ih (T * twoIndexCreation m t)
    refine (h1.add h2).congr_deriv ?_
    simp only [twoIndexDeriv, id, zero_smul, add_zero, one_smul, zero_add, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_smul, cliffordSmoothFun.add_apply, cliffordSmoothFun.smul_apply, mul_apply_eq_comp]
    abel

/-- **The partial derivatives of `H_{k,ℓ}` in `t`**: `∂_{tⱼ} H_{k,ℓ}(x, t) = (𝔇_k (−ix)^ℓ)(x)`. -/
theorem fderiv_twoIndexHermite_snd (k ℓ : ℕ) (x t : E) (j : Fin m) :
    fderiv ℝ (fun t' => twoIndexHermite m k ℓ x t') t (unitVec j) =
      twoIndexDeriv m t j k ((-Complex.I) ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)) x := by
  have hd : DifferentiableAt ℝ (fun t' => twoIndexHermite m k ℓ x t') t :=
    (contDiff_of_mem_clifPolyFun (twoIndexHermite_mem_clifPolyFun_snd k ℓ x)).differentiable (by simp) t
  have hline : HasDerivAt (fun s : ℝ => t + s • unitVec j) (unitVec j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVec j)).const_add t
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h2 := hasDerivAt_apply_twoIndexCreation_pow ((-Complex.I) ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)) x t j k 1
  simp only [one_apply_eq_self] at h2
  exact h1.unique h2

/-! ### The second recurrence -/

variable (m) in
/-- **The right Dirac operator** `[f]∂_t = ∑ⱼ (∂_{tⱼ} f) eⱼ` of a `ℂ_m`-valued function. -/
def rightDiracC (f : E → V) (t : E) : V :=
  ∑ j : Fin m, cliffordMulRightC (euclideanCliffordGenerator j) (fderiv ℝ f t (unitVec j))

variable (m) in
/-- **Right multiplication by `b ∈ ℝ_{0,m}`** on smooth functions. -/
def smoothRightMulC (b : EuclideanCliffordAlgebra m) : Module.End ℂ (cliffordSmoothFun m) where
  toFun g := ⟨fun ξ => cliffordMulRightC b (g ξ), mem_cliffordSmoothFun.2 <|
    ((cliffordMulRightC b).restrictScalars ℝ).contDiff.comp (cliffordSmoothFun.contDiff g)⟩
  map_add' _ _ := cliffordSmoothFun.ext fun _ => (cliffordMulRightC b).map_add _ _
  map_smul' c _ := cliffordSmoothFun.ext fun _ => (cliffordMulRightC b).map_smul c _

@[simp]
theorem smoothRightMulC_apply (b : EuclideanCliffordAlgebra m) (g : cliffordSmoothFun m) (ξ : E) :
    smoothRightMulC m b g ξ = cliffordMulRightC b (g ξ) := rfl

theorem cliffordMulC_cliffordMulRightC (a b : EuclideanCliffordAlgebra m) (w : V) :
    cliffordMulC a (cliffordMulRightC b w) = cliffordMulRightC b (cliffordMulC a w) := by
  rw [← cliffordCoordMul_cliffordC_left, ← cliffordCoordMul_cliffordC_right, ← cliffordCoordMul_cliffordC_right,
    ← cliffordCoordMul_cliffordC_left, cliffordCoordMul_assoc]

theorem smoothRightMulC_mul_D (b : EuclideanCliffordAlgebra m) (i : Fin m) :
    smoothRightMulC m b * (𝔖).D i = (𝔖).D i * smoothRightMulC m b :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [mul_apply_eq_comp, smoothRightMulC_apply, smoothDiracWeylC_D_apply]
    rw [show ((smoothRightMulC m b g : cliffordSmoothFun m) : E → V) =
      ⇑((cliffordMulRightC b).restrictScalars ℝ) ∘ g from rfl,
      (((cliffordMulRightC b).restrictScalars ℝ).hasFDerivAt.comp ξ (cliffordSmoothFun.hasFDerivAt g ξ)).fderiv]
    rfl

theorem smoothRightMulC_mul_X (b : EuclideanCliffordAlgebra m) (i : Fin m) :
    smoothRightMulC m b * (𝔖).X i = (𝔖).X i * smoothRightMulC m b :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by simp

theorem smoothRightMulC_mul_G (b : EuclideanCliffordAlgebra m) (i : Fin m) :
    smoothRightMulC m b * (𝔖).G i = (𝔖).G i * smoothRightMulC m b :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp [cliffordMulC_cliffordMulRightC]

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R m) (Rj : Fin m → R)

omit [Algebra ℂ R] in
/-- `[∂, x_R] = ∑ᵢ eᵢ · eᵢ` for `x_R = ∑ⱼ xⱼ Rⱼ` (right multiplication by `x`), `Rⱼ` commuting with `∂ᵢ`, `xᵢ`,
`eᵢ`. -/
theorem ring_dirac_mul_rightPos (hD : ∀ i j, Rj j * S.D i = S.D i * Rj j)
    (hG : ∀ i j, Rj j * S.G i = S.G i * Rj j) :
    S.dirac * (∑ j, S.X j * Rj j) = (∑ j, S.X j * Rj j) * S.dirac + ∑ i, S.G i * Rj i := by
  have h : ∀ i j, S.G i * S.D i * (S.X j * Rj j) =
      S.X j * Rj j * (S.G i * S.D i) + if i = j then S.G i * Rj j else 0 := fun i j => by
    calc S.G i * S.D i * (S.X j * Rj j) = S.G i * (S.D i * S.X j) * Rj j := by simp only [mul_assoc]
      _ = S.G i * S.X j * (S.D i * Rj j) + S.G i * (if i = j then 1 else 0) * Rj j := by
          rw [S.D_X]; noncomm_ring
      _ = S.X j * Rj j * (S.G i * S.D i) + if i = j then S.G i * Rj j else 0 := by
          have e : S.G i * S.X j * (S.D i * Rj j) = S.X j * Rj j * (S.G i * S.D i) := by
            rw [← hD i j, S.G_X i j, mul_assoc, ← mul_assoc (S.G i), ← hG i j, mul_assoc, mul_assoc]
          rw [e]; split_ifs <;> simp
  simp only [DiracWeylSystem.dirac, Finset.sum_mul, Finset.mul_sum, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

/-- The algebra of the second recurrence: with `A` commuting with each `Rⱼ`, `A x_R = x_R A − ∑ eᵢ · eᵢ` and
`𝔇` as in `twoIndexDeriv`, `A^k (−i x_R) = −i x_R A^k − ∑ⱼ Rⱼ 𝔇ⱼ,k`. -/
theorem ring_creation_pow_mul_rightPos {A Rpos : R} (G : Fin m → R) (𝔇 : Fin m → ℕ → R)
    (hAR : ∀ j, A * Rj j = Rj j * A) (hApos : A * Rpos = Rpos * A - ∑ i, G i * Rj i)
    (hRG : ∀ j, Rj j * G j = G j * Rj j) (h𝔇0 : ∀ j, 𝔇 j 0 = 0)
    (h𝔇 : ∀ j k, 𝔇 j (k + 1) = (-Complex.I) • (G j * A ^ k) + A * 𝔇 j k) (k : ℕ) :
    A ^ k * ((-Complex.I) • Rpos) = (-Complex.I) • (Rpos * A ^ k) - ∑ j, Rj j * 𝔇 j k := by
  induction k with
  | zero => simp [h𝔇0]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, mul_sub, mul_smul_comm, ← mul_assoc, hApos, Finset.mul_sum]
    simp only [h𝔇, mul_add, mul_smul_comm, sub_mul, Finset.sum_mul, Finset.sum_add_distrib,
      smul_sub, mul_assoc, Finset.smul_sum]
    simp only [← mul_assoc, hRG, hAR]
    abel

end Ring

variable (m) in
/-- Right multiplication by the vector variable: `(x_R g)(ξ) = g(ξ) ξ`. -/
def smoothRightPosC : Module.End ℂ (cliffordSmoothFun m) := ∑ j, (𝔖).X j * smoothRightMulC m (euclideanCliffordGenerator j)

theorem smoothRightPosC_apply (g : cliffordSmoothFun m) (ξ : E) :
    smoothRightPosC m g ξ = cliffordCoordMul (g ξ) (cliffordVecCL m ξ) := by
  simp only [smoothRightPosC, LinearMap.sum_apply, cliffordSmoothFun.sum_apply, mul_apply_eq_comp,
    smoothDiracWeylC_X_apply, smoothRightMulC_apply]
  rw [cliffordVecCL_eq_sum, cliffordCoordMul_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_right]

theorem pos_mul_smoothRightPosC : (𝔖).pos * smoothRightPosC m = smoothRightPosC m * (𝔖).pos :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [mul_apply_eq_comp, smoothRightPosC_apply, smoothDiracWeylC_pos_apply', cliffordCoordMul_assoc]

theorem smoothVecMulC_mul_smoothRightPosC (t : E) :
    smoothVecMulC m t * smoothRightPosC m = smoothRightPosC m * smoothVecMulC m t :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [mul_apply_eq_comp, smoothRightPosC_apply, smoothVecMulC_apply, cliffordCoordMul_assoc]

theorem twoIndexCreation_mul_smoothRightMulC (t : E) (b : EuclideanCliffordAlgebra m) :
    twoIndexCreation m t * smoothRightMulC m b = smoothRightMulC m b * twoIndexCreation m t := by
  have hpos : (𝔖).pos * smoothRightMulC m b = smoothRightMulC m b * (𝔖).pos := by
    simp only [DiracWeylSystem.pos, Finset.sum_mul, Finset.mul_sum, mul_assoc, ← smoothRightMulC_mul_X]
    simp only [← mul_assoc, ← smoothRightMulC_mul_G]
  have hdirac : (𝔖).dirac * smoothRightMulC m b = smoothRightMulC m b * (𝔖).dirac := by
    simp only [DiracWeylSystem.dirac, Finset.sum_mul, Finset.mul_sum, mul_assoc, ← smoothRightMulC_mul_D]
    simp only [← mul_assoc, ← smoothRightMulC_mul_G]
  have hT : smoothVecMulC m t * smoothRightMulC m b = smoothRightMulC m b * smoothVecMulC m t := by
    simp only [smoothVecMulC, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← smoothRightMulC_mul_G]
  refine LinearMap.ext fun g => ?_
  have h1 := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T g) hpos
  have h2 := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T g) hdirac
  have h3 := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T g) hT
  simp only [mul_apply_eq_comp] at h1 h2 h3 ⊢
  simp only [twoIndexCreation, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, h1, h2, h3]

theorem twoIndexCreation_mul_smoothRightPosC (t : E) :
    twoIndexCreation m t * smoothRightPosC m =
      smoothRightPosC m * twoIndexCreation m t -
        ∑ i, (𝔖).G i * smoothRightMulC m (euclideanCliffordGenerator i) := by
  have hd := ring_dirac_mul_rightPos (𝔖) (fun j => smoothRightMulC m (euclideanCliffordGenerator j))
    (fun i j => smoothRightMulC_mul_D _ i) (fun i j => smoothRightMulC_mul_G _ i)
  rw [← smoothRightPosC] at hd
  refine LinearMap.ext fun g => ?_
  have h1 := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T g) pos_mul_smoothRightPosC
  have h2 := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T g) hd
  have h3 := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T g) (smoothVecMulC_mul_smoothRightPosC (m := m) t)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h1 h2 h3 ⊢
  simp only [twoIndexCreation, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_smul, h1, h2, h3]
  abel

/-- **The second recurrence** [BDeSDeSS08, Proposition 1]: `H_{k,ℓ+1}(x, t) = [H_{k,ℓ}(x, t)](−ix − ∂_t)`, the
operator acting from the right. -/
theorem twoIndexHermite_succ_right (k ℓ : ℕ) (x t : E) :
    twoIndexHermite m k (ℓ + 1) x t =
      cliffordCoordMul (twoIndexHermite m k ℓ x t) ((-Complex.I) • cliffordVecCL m x) -
        rightDiracC m (fun t' => twoIndexHermite m k ℓ x t') t := by
  set h : cliffordSmoothFun m := (-Complex.I) ^ ℓ • ((𝔖).pos ^ ℓ) (smoothOneC m)
  have key : twoIndexCreation m t ^ k * ((-Complex.I) • smoothRightPosC m) =
      (-Complex.I) • (smoothRightPosC m * twoIndexCreation m t ^ k) -
        ∑ j, smoothRightMulC m (euclideanCliffordGenerator j) * twoIndexDeriv m t j k :=
    ring_creation_pow_mul_rightPos (R := Module.End ℂ (cliffordSmoothFun m))
      (fun j => smoothRightMulC m (euclideanCliffordGenerator j)) (fun j => (𝔖).G j) (twoIndexDeriv m t)
      (fun j => twoIndexCreation_mul_smoothRightMulC t _) (twoIndexCreation_mul_smoothRightPosC t)
      (fun j => smoothRightMulC_mul_G _ j) (fun j => rfl) (fun j k => rfl) k
  have hh : (-Complex.I) • smoothRightPosC m h = (-Complex.I) ^ (ℓ + 1) • ((𝔖).pos ^ (ℓ + 1)) (smoothOneC m) :=
    cliffordSmoothFun.ext fun ξ => by
      rw [cliffordSmoothFun.smul_apply, smoothRightPosC_apply, cliffordSmoothFun.smul_apply,
        cliffordSmoothFun.smul_apply, pos_pow_smoothOneC_apply, pos_pow_smoothOneC_apply, cliffordCoordMul_smul_left,
        cliffordVecCL_apply, euclideanVec, cliffordCoordMul_cliffordC, smul_smul, pow_succ, pow_succ,
        mul_comm (-Complex.I)]
  have hk := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T h x) key
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply, cliffordSmoothFun.sum_apply, smoothRightPosC_apply,
    smoothRightMulC_apply, map_smul] at hk
  have e1 : twoIndexHermite m k (ℓ + 1) x t = (twoIndexCreation m t ^ k) ((-Complex.I) • smoothRightPosC m h) x := by
    rw [hh]; rfl
  rw [e1, map_smul, cliffordSmoothFun.smul_apply, hk, rightDiracC]
  simp only [fderiv_twoIndexHermite_snd]
  rw [cliffordCoordMul_smul_right]
  rfl

end CliffordAnalysis

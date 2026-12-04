/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.MetricCliffordForms

/-!
# Integration of Clifford forms over metric spheres; the Cauchy–Pompeiu formula

[BDeSS06f, §§3.1–3.2]. The metric ball `‖x − c‖ ≤ R`, `‖x‖² = gⱼₖxʲxᵏ`, is the image of the
Euclidean ball of radius `R` under `y ↦ c + B⁻¹y`, `BᵀB = G` (`metricFactor`). An `(m − 1)`-form
`ω = ∑ⱼ Vⱼ ∂ₓⱼ⌋dx^M` (`formFluxField ω j = Vⱼ`) pulls back along it to
`det(B⁻¹) ∑ᵢ (BV)ᵢ ∂_{yᵢ}⌋dy^M`, whose integral over the outward oriented sphere `|y| = R` is the
flux
of `BV`; with the outward orientation (`|det B⁻¹|`):

* `metricSphereFormIntegral G c R ω` — **`∫_{∂B(c,R)} ω`**
  `= |det B|⁻¹ R^{m−1} ∫_{S^{m−1}} ∑ᵢ uᵢ (BV)ᵢ(c + RB⁻¹u) dσ(u)`;
* `metricSphereFormIntegral_eq_integral` — **Stokes's theorem** `∫_{∂B} ω = ∫_B dω` for an
  `(m − 1)`-form of class `C¹` near the closed ball, by the divergence theorem on Euclidean balls
  (`integral_ball_ballDiv_center`) and the change of variables `x = c + B⁻¹y`; on annuli
  `metricSphereFormIntegral_sub_eq_integral`;
* `metricSphereFormIntegral_lerayForm` —
  **`∫_{S^{m−1}} φ L(ω, dω) = |det B|⁻¹ ∫ φ(B⁻¹u) dσ(u)`**, the
  Leray form as the measure of the metric unit sphere; `integral_eq_integral_metricSphere` —
  **`dx^M = r^{m−1} dr L(ω, dω)`** under the integral sign;
* `metricSphereFormIntegral_sigmaForm_mul` — **the Cauchy–Pompeiu formula**
  `∫_{∂B} f σ g = ∫_B ((f∂)g + f(∂g)) dx^M`, on balls and annuli, and **Cauchy's theorem**;
* `formExtDeriv_formFun_metricNorm` — `dr = r⁻¹ gⱼₖxᵏdxʲ`; `metricHypersurfaceNormal` — the normal
  `N = ∑ₖ eₖ ∂ⱼφ gʲᵏ` of `φ = 0` with `⟨N, dx⟩ = dφ`, `‖N‖² = ∂ₜφ ∂ₛφ gˢᵗ`, and
  `n ∧ σ = ‖N‖⁻¹ dφ τ` (`formOuter_sigmaForm_metricUnitNormal`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Matrix ClassicalAnalysis MeasureTheory Set Filter Topology Metric

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝔢" => euclideanSpaceEquiv m

/-! ## Differentials of scalar functions -/

/-- `∂ₓⱼ (φ e_∅) = (∂ₓⱼ φ) e_∅` for a real function `φ`, the derivative taken along the
co-ordinate line (no differentiability hypothesis). -/
theorem smoothPartial_algebraMap_scalar (j : Fin m) (φ : EuclideanPoint m → ℝ)
    (x : EuclideanPoint m) :
    smoothPartial j (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (φ y)) x =
      algebraMap ℝ _ (smoothScalarPartial j φ x) := by
  have h : (fun s => deriv (fun t => 𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra m)
      (φ (Function.update x j t))) s) (x j)) = 𝔈 (algebraMap ℝ _ (smoothScalarPartial j φ x)) := by
    funext s
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, smul_eq_mul]
    exact deriv_mul_const_field _
  simp only [smoothPartial]
  rw [h, LinearEquiv.symm_apply_apply]

/-- **`dφ = ∑ⱼ ∂ₓⱼ φ dxʲ`** for a real function `φ`. -/
theorem formExtDeriv_formFun_scalar (φ : EuclideanPoint m → ℝ) (A : Finset (Fin m))
    (x : EuclideanPoint m) :
    formExtDeriv (formFun fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (φ y)) A x =
      ∑ j, if A = {j} then algebraMap ℝ _ (smoothScalarPartial j φ x) else 0 := by
  rw [formExtDeriv_formFun]
  simp only [Finset.sum_apply, formMulRight, formDx, formBasis_apply,
    smoothPartial_algebraMap_scalar]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem hasDerivAt_metricSq_update (G : Matrix (Fin m) (Fin m) ℝ) (hS : G.IsSymm)
    (x : EuclideanPoint m) (j : Fin m) :
    HasDerivAt (fun t => metricSq G (Function.update x j t)) (2 * (G *ᵥ x) j) (x j) := by
  have hu := hasDerivAt_update x j (x j)
  have hc : ∀ i, HasDerivAt (fun t => Function.update x j t i) (if i = j then 1 else 0) (x j) :=
    fun i => by convert hasDerivAt_pi.1 hu i using 1; simp [Pi.single_apply]
  have hx : Function.update x j (x j) = x := Function.update_eq_self j x
  have h : HasDerivAt (fun t => ∑ i, Function.update x j t i *
      ∑ k, G i k * Function.update x j t k)
      (∑ i, ((if i = j then 1 else 0) * ∑ k, G i k * Function.update x j (x j) k +
        Function.update x j (x j) i * ∑ k, G i k * (if k = j then 1 else 0))) (x j) :=
    HasDerivAt.fun_sum fun i _ => (hc i).mul (HasDerivAt.fun_sum fun k _ => (hc k).const_mul _)
  rw [hx] at h
  have hv : (∑ i, ((if i = j then 1 else 0) * ∑ k, G i k * x k +
      x i * ∑ k, G i k * (if k = j then 1 else 0))) = 2 * (G *ᵥ x) j := by
    have hs : ∀ i, x i * G i j = G j i * x i := fun i => by
      rw [show G i j = G j i from (hS.apply i j).symm, mul_comm]
    simp [Finset.sum_add_distrib, mulVec, dotProduct, two_mul, hs]
  rw [hv] at h
  convert h using 1
  funext t
  simp [metricSq, dotProduct, mulVec]

theorem smoothScalarPartial_metricSq (G : Matrix (Fin m) (Fin m) ℝ) (hS : G.IsSymm)
    (x : EuclideanPoint m) (j : Fin m) :
    smoothScalarPartial j (metricSq G) x = 2 * (G *ᵥ x) j :=
  (hasDerivAt_metricSq_update G hS x j).deriv

/-- **`r dr = gⱼₖxᵏ dxʲ = ½ d(r²)`**. -/
theorem formExtDeriv_formFun_metricSq {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    formExtDeriv (formFun fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (metricSq G y)) =
      (2 : ℝ) • radiusOneForm G := by
  funext A x
  rw [formExtDeriv_formFun_scalar]
  simp only [smoothScalarPartial_metricSq G hG.isHermitian.isSymm, radiusOneForm, metricOneForm,
    Pi.smul_apply, Finset.sum_apply, formSmulFun_apply, formDx, formBasis_apply, id,
    Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one, smul_smul]

/-- **`dr = r⁻¹ gⱼₖxᵏ dxʲ`** away from the origin, `r = (gⱼₖxʲxᵏ)^{1/2}`. -/
theorem formExtDeriv_formFun_sqrt_metricSq {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) (A : Finset (Fin m)) :
    formExtDeriv (formFun fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) √(metricSq G y)) A x =
      (√(metricSq G x))⁻¹ • radiusOneForm G A x := by
  have hpos : 0 < metricSq G x := metricSq_pos hG hx
  rw [formExtDeriv_formFun_scalar]
  simp only [radiusOneForm, metricOneForm, Finset.sum_apply, formSmulFun_apply, formDx,
    formBasis_apply, id, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hd : smoothScalarPartial j (fun y => √(metricSq G y)) x =
      (√(metricSq G x))⁻¹ * (G *ᵥ x) j := by
    have h := (hasDerivAt_metricSq_update G hG.isHermitian.isSymm x j).sqrt
      (by rw [Function.update_eq_self]; exact hpos.ne')
    rw [Function.update_eq_self] at h
    rw [smoothScalarPartial, h.deriv]
    field_simp
  split_ifs
  · rw [hd]; simp [Algebra.algebraMap_eq_smul_one, smul_smul]
  · simp

/-- **Proposition 3.2 (ii)**: `dx^M = (1/r) dr L(x, dx)` away from the origin. -/
theorem formVolume_eq_inv_mul_dr_lerayForm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) (A : Finset (Fin m)) :
    formVolume m A x = (√(metricSq G x))⁻¹ • formMul (formExtDeriv (formFun fun y =>
      algebraMap ℝ (EuclideanCliffordAlgebra m) √(metricSq G y))) (lerayForm m) A x := by
  have hpos : 0 < metricSq G x := metricSq_pos hG hx
  rw [formMul_congr_left (lerayForm m) (fun B => formExtDeriv_formFun_sqrt_metricSq hG hx B)
      (F' := formSmulFun (fun _ => (√(metricSq G x))⁻¹) (radiusOneForm G)) A]
  · rw [formMul_formSmulFun_left, formMul_radiusOneForm_lerayForm]
    simp only [formSmulFun_apply, smul_smul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne',
      one_smul]

/-- **The Leray form of degree `0`**, `L(ω, dω) = L(x, dx)/rᵐ`. -/
def lerayFormUnit (G : Matrix (Fin m) (Fin m) ℝ) : CliffordForm m :=
  formSmulFun (fun y => (√(metricSq G y))⁻¹ ^ m) (lerayForm m)

/-- **`dx^M = r^{m−1} dr L(ω, dω)`** away from the origin. -/
theorem formVolume_eq_pow_mul_dr_lerayFormUnit {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) (A : Finset (Fin m)) :
    formVolume m A x = (√(metricSq G x)) ^ (m - 1) • formMul (formExtDeriv (formFun fun y =>
      algebraMap ℝ (EuclideanCliffordAlgebra m) √(metricSq G y))) (lerayFormUnit G) A x := by
  have hpos : 0 < √(metricSq G x) := Real.sqrt_pos.2 (metricSq_pos hG hx)
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; exact absurd (Subsingleton.elim x 0) hx
    · exact h0
  have h := formVolume_eq_inv_mul_dr_lerayForm hG hx A
  set M := formMul (formExtDeriv (formFun fun y =>
    algebraMap ℝ (EuclideanCliffordAlgebra m) √(metricSq G y))) (lerayForm m) A x with hMdef
  have hM : M = √(metricSq G x) • formVolume m A x := by
    rw [h, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [lerayFormUnit, formMul_formSmulFun_right, formSmulFun_apply, ← hMdef, hM, smul_smul,
    smul_smul]
  have : √(metricSq G x) ^ (m - 1) * (√(metricSq G x))⁻¹ ^ m * √(metricSq G x) = 1 := by
    rw [inv_pow, mul_assoc, mul_comm _ (√(metricSq G x)), ← mul_assoc, ← pow_succ,
      Nat.sub_add_cancel hm, mul_inv_cancel₀ (pow_ne_zero _ hpos.ne')]
  rw [this, one_smul]

/-! ## The normal to a hypersurface `φ = 0` -/

/-- **The Clifford normal vector** `N(x) = ∑ₖ eₖ ∑ⱼ ∂ₓⱼφ gʲᵏ` of the hypersurface `φ = 0`, by its
co-ordinates `Nᵏ`. -/
def metricHypersurfaceNormal (G : Matrix (Fin m) (Fin m) ℝ) (φ : EuclideanPoint m → ℝ)
    (x : EuclideanPoint m) : Fin m → ℝ :=
  fun k => ∑ j, smoothScalarPartial j φ x * G⁻¹ j k

/-- **The unit normal** `n = N/‖N‖`. -/
def metricUnitNormal (G : Matrix (Fin m) (Fin m) ℝ) (φ : EuclideanPoint m → ℝ)
    (x : EuclideanPoint m) : Fin m → ℝ :=
  (√(metricSq G (metricHypersurfaceNormal G φ x)))⁻¹ • metricHypersurfaceNormal G φ x

theorem mulVec_metricHypersurfaceNormal {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint m) (l : Fin m) :
    (G *ᵥ metricHypersurfaceNormal G φ x) l = smoothScalarPartial l φ x := by
  have hU : IsUnit G.det := hG.isUnit.map Matrix.detMonoidHom
  have h : metricHypersurfaceNormal G φ x =
      G⁻¹ *ᵥ fun j => smoothScalarPartial j φ x := by
    funext k
    simp only [metricHypersurfaceNormal, mulVec, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    rw [hG.inv.isHermitian.isSymm.apply j k, mul_comm]
  rw [h, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]

/-- **`⟨N, dx⟩ = dφ`**: the `1`-form `∑ₖₗ gₖₗ Nᵏ dxˡ` is the differential of `φ`, so `N` is
orthogonal to the tangent space of `φ = 0`. -/
theorem metricOneForm_metricHypersurfaceNormal {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint m) (A : Finset (Fin m)) :
    metricOneForm G (fun _ => metricHypersurfaceNormal G φ x) A x =
      formExtDeriv (formFun fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (φ y)) A x := by
  rw [formExtDeriv_formFun_scalar]
  simp only [metricOneForm, Finset.sum_apply, formSmulFun_apply, formDx, formBasis_apply,
    mulVec_metricHypersurfaceNormal hG]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

/-- **`‖N‖² = ∑ₜₛ ∂ₓₜφ ∂ₓₛφ gˢᵗ`**. -/
theorem metricSq_metricHypersurfaceNormal {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint m) :
    metricSq G (metricHypersurfaceNormal G φ x) =
      ∑ t, ∑ s, smoothScalarPartial t φ x * smoothScalarPartial s φ x * G⁻¹ s t := by
  rw [metricSq, dotProduct]
  simp only [mulVec_metricHypersurfaceNormal hG, metricHypersurfaceNormal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [hG.inv.isHermitian.isSymm.apply s t]
  ring

/-- **The unit normal is a unit vector**, `‖n‖ = 1`, where `N ≠ 0`. -/
theorem metricSq_metricUnitNormal {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {φ : EuclideanPoint m → ℝ} {x : EuclideanPoint m} (hN : metricHypersurfaceNormal G φ x ≠ 0) :
    metricSq G (metricUnitNormal G φ x) = 1 := by
  have hpos := metricSq_pos hG hN
  rw [metricUnitNormal, metricSq_smul, inv_pow, Real.sq_sqrt hpos.le,
    inv_mul_cancel₀ hpos.ne']

/-- **Proposition 3.6**: at a point `x` of the hypersurface `φ = 0`, with `n` its unit normal,
`n ∧ σ(x, dx) = (‖N‖⁻¹ dφ) τ`: a multiple of `dφ`, which vanishes on the hypersurface. -/
theorem formOuter_sigmaForm_metricUnitNormal {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint m) (A : Finset (Fin m)) :
    formOuter (fun _ => metricVector G (metricUnitNormal G φ x)) (sigmaForm G) A x =
      formMul (formSmulFun (fun _ => (√(metricSq G (metricHypersurfaceNormal G φ x)))⁻¹)
        (formExtDeriv (formFun fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (φ y))))
        (tauForm G) A x := by
  rw [formOuter_sigmaForm hG (fun _ => metricUnitNormal G φ x)]
  refine formMul_congr_left (tauForm G) (fun B => ?_) A
  rw [formSmulFun_apply, ← metricOneForm_metricHypersurfaceNormal hG φ x B]
  simp only [metricOneForm, Finset.sum_apply, formSmulFun_apply, metricUnitNormal, mulVec_smul,
    Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

/-- **Corollary 3.7**: on the unit sphere `‖x‖² = 1`, the unit normal of `φ = ‖x‖² − 1` at `x` is
`x` itself. -/
theorem metricUnitNormal_sphere {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : metricSq G x = 1) :
    metricUnitNormal G (fun y => metricSq G y - 1) x = x := by
  have hU : IsUnit G.det := hG.isUnit.map Matrix.detMonoidHom
  have hd : ∀ j, smoothScalarPartial j (fun y => metricSq G y - 1) x = 2 * (G *ᵥ x) j := by
    intro j
    have h := (hasDerivAt_metricSq_update G hG.isHermitian.isSymm x j).sub_const 1
    exact h.deriv
  have hN : metricHypersurfaceNormal G (fun y => metricSq G y - 1) x = (2 : ℝ) • x := by
    funext k
    simp only [metricHypersurfaceNormal, hd, Pi.smul_apply, smul_eq_mul]
    have : (fun j => (G *ᵥ x) j) = G *ᵥ x := rfl
    rw [show ∑ j, 2 * (G *ᵥ x) j * G⁻¹ j k = 2 * (G⁻¹ *ᵥ (G *ᵥ x)) k by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hG.inv.isHermitian.isSymm.apply j k, Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring]
    rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [metricUnitNormal, hN, metricSq_smul, hx, smul_smul]
  norm_num [h4]

/-! ## Integration over metric spheres -/

/-- **The flux field** `Vⱼ = ε(j, M∖{j}) ω_{M∖{j}}` of a form: on `(m − 1)`-forms
`ω = ∑ⱼ Vⱼ ∂ₓⱼ⌋dx^M`. -/
def formFluxField (ω : CliffordForm m) (j : Fin m) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  fun y => wedgeSign j (univ.erase j) • ω (univ.erase j) y

/-- **The open metric ball** `‖x − c‖ < R`, `‖x‖² = gⱼₖxʲxᵏ`. -/
def metricBall (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m) (R : ℝ) :
    Set (EuclideanPoint m) := {x | √(metricSq G (x - c)) < R}

/-- **The closed metric ball** `‖x − c‖ ≤ R`. -/
def metricClosedBall (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m) (R : ℝ) :
    Set (EuclideanPoint m) := {x | √(metricSq G (x - c)) ≤ R}

/-- **The metric annulus** `R₁ < ‖x − c‖ < R₂`. -/
def metricAnnulus (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m) (R₁ R₂ : ℝ) :
    Set (EuclideanPoint m) := {x | R₁ < √(metricSq G (x - c)) ∧ √(metricSq G (x - c)) < R₂}

/-- **The integral `∫_{∂B(c,R)} ω` of a form over the metric sphere** `‖x − c‖ = R`, oriented by
the outward normal: the pull-back of `ω = ∑ⱼ Vⱼ ∂ₓⱼ⌋dx^M` along `y ↦ c + B⁻¹y` integrated over
the Euclidean sphere `|y| = R`,
`|det B|⁻¹ R^{m−1} ∫_{S^{m−1}} ∑ᵢ uᵢ ∑ⱼ Bᵢⱼ Vⱼ(c + RB⁻¹u) dσ(u)`, in Clifford co-ordinates. -/
def metricSphereFormIntegral (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m) (R : ℝ)
    (ω : CliffordForm m) : EuclideanCliffordCoordinates m :=
  |(metricFactor G).det|⁻¹ • ∫ u, R ^ (m - 1) • 𝔈 (∑ i, (𝔢 u) i • ∑ j, metricFactor G i j •
    formFluxField ω j (c + R • ((metricFactor G)⁻¹ *ᵥ 𝔢 u))) ∂sphereMeasure m

theorem isOpen_metricBall (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m) (R : ℝ) :
    IsOpen (metricBall G c R) :=
  isOpen_lt (Real.continuous_sqrt.comp ((continuous_metricSq G).comp
    (continuous_id.sub continuous_const))) continuous_const

theorem isOpen_metricAnnulus (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m) (R₁ R₂ : ℝ) :
    IsOpen (metricAnnulus G c R₁ R₂) := by
  have hc : Continuous fun x : EuclideanPoint m => √(metricSq G (x - c)) :=
    Real.continuous_sqrt.comp ((continuous_metricSq G).comp (continuous_id.sub continuous_const))
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem metricSq_inv_metricFactor_mulVec {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (v : EuclideanPoint m) :
    √(metricSq G ((metricFactor G)⁻¹ *ᵥ v)) = euclideanNorm v := by
  have hU : IsUnit (metricFactor G).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  rw [metricSq_eq_dotProduct hG, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec, euclideanNorm,
    euclideanNormSq]
  simp [dotProduct, sq]

/-- The affine map `y ↦ c + B⁻¹y` from `EuclideanSpace`. -/
def metricAffine (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanPoint m :=
  c + (metricFactor G)⁻¹ *ᵥ 𝔢 y

theorem metricSq_metricAffine_sub {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (c : EuclideanPoint m) (y : EuclideanSpace ℝ (Fin m)) :
    √(metricSq G (metricAffine G c y - c)) = ‖y‖ := by
  rw [metricAffine, add_sub_cancel_left, metricSq_inv_metricFactor_mulVec hG,
    ← norm_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]

/-- **The change of variables `x = c + B⁻¹y`**: `∫_{Φ⁻¹S} h(Φ y) dy = |det B| ∫_S h(x) dx`. -/
theorem setIntegral_metricAffine {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (c : EuclideanPoint m) {S : Set (EuclideanPoint m)} (hS : MeasurableSet S)
    (h : EuclideanPoint m → EuclideanCliffordCoordinates m) :
    ∫ y in metricAffine G c ⁻¹' S, h (metricAffine G c y) =
      |(metricFactor G).det| • ∫ x in S, h x := by
  have hdet : (metricFactor G).det ≠ 0 := det_metricFactor_ne_zero hG
  have hdi : ((metricFactor G)⁻¹).det = ((metricFactor G).det)⁻¹ := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
  have hdet' : ((metricFactor G)⁻¹).det ≠ 0 := by rw [hdi]; exact inv_ne_zero hdet
  have hΦ : Continuous (metricAffine G c) := by
    unfold metricAffine
    exact continuous_const.add
      ((Matrix.mulVecLin (metricFactor G)⁻¹).continuous_of_finiteDimensional.comp
      (euclideanSpaceEquiv m).continuous)
  rw [← integral_indicator (hS.preimage hΦ.measurable), ← integral_indicator hS]
  have h1 : ((metricAffine G c ⁻¹' S).indicator fun y => h (metricAffine G c y)) =
      fun y => S.indicator h (metricAffine G c y) := by
    funext y; simp only [Set.indicator, Set.mem_preimage]; rfl
  rw [h1]
  simp only [metricAffine]
  rw [integral_euclideanSpaceEquiv (fun v => S.indicator h (c + (metricFactor G)⁻¹ *ᵥ v)),
    integral_comp_mulVec hdet' (fun w => S.indicator h (c + w)),
    integral_add_left_eq_self (fun w => S.indicator h w) c, hdi, abs_inv, inv_inv]

/-- The pulled-back flux field `y ↦ (v ↦ ∑ᵢ vᵢ ∑ⱼ Bᵢⱼ Vⱼ(c + B⁻¹y))`, in Clifford co-ordinates. -/
def metricPulledFlux (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m) (ω : CliffordForm m)
    (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanCliffordCoordinates m :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanCliffordCoordinates m)
    (EuclideanSpace.proj i) (∑ j, metricFactor G i j •
      cliffordCoordinates (formFluxField ω j) (metricAffine G c y))

/-- The linear part `y ↦ B⁻¹y` of `metricAffine`. -/
def metricAffineLinear (G : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanPoint m :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (metricFactor G)⁻¹)).comp
    (euclideanSpaceEquiv m : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanPoint m)

theorem hasFDerivAt_metricAffine (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m)
    (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (metricAffine G c) (metricAffineLinear G) y := by
  have : metricAffine G c = fun y => c + metricAffineLinear G y := rfl
  rw [this]
  exact (metricAffineLinear G).hasFDerivAt.const_add c

theorem continuous_metricAffine (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m) :
    Continuous (metricAffine G c) := by
  have : metricAffine G c = fun y => c + metricAffineLinear G y := rfl
  rw [this]
  exact continuous_const.add (metricAffineLinear G).continuous

theorem cliffordCoordinates_formFluxField (ω : CliffordForm m) (j : Fin m) :
    cliffordCoordinates (formFluxField ω j) =
      fun x => wedgeSign j (univ.erase j) • cliffordCoordinates (ω (univ.erase j)) x := by
  funext x; simp [formFluxField, cliffordCoordinates_apply, map_smul]

theorem sum_smulRightL_proj_apply_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ] F) (k : Fin m) :
    (∑ i, (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m)) F
      (EuclideanSpace.proj i)).comp (W i)) (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
      = W k (EuclideanSpace.single k 1) := by
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.single_apply, ite_smul, one_smul,
    zero_smul, sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The divergence of the pulled-back flux field is `dω` at `c + B⁻¹y`. -/
theorem ballDiv_metricPulledFlux {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (c : EuclideanPoint m) (ω : CliffordForm m) {y : EuclideanSpace ℝ (Fin m)}
    (hω : ∀ j, DifferentiableAt ℝ (cliffordCoordinates (ω (univ.erase j))) (metricAffine G c y)) :
    ballDiv (metricPulledFlux G c ω) y = 𝔈 (formExtDeriv ω univ (metricAffine G c y)) := by
  have hdet : (metricFactor G).det ≠ 0 := det_metricFactor_ne_zero hG
  have hBiB : (metricFactor G)⁻¹ * metricFactor G = 1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
  set p := metricAffine G c y
  have hV : ∀ j, DifferentiableAt ℝ (cliffordCoordinates (formFluxField ω j)) p := fun j => by
    rw [cliffordCoordinates_formFluxField]; exact (hω j).const_smul (wedgeSign j (univ.erase j))
  set D : Fin m → EuclideanPoint m →L[ℝ] EuclideanCliffordCoordinates m :=
    fun j => fderiv ℝ (cliffordCoordinates (formFluxField ω j)) p
  have hW : ∀ i, HasFDerivAt (fun y => ∑ j, metricFactor G i j •
      cliffordCoordinates (formFluxField ω j) (metricAffine G c y))
      (∑ j, metricFactor G i j • (D j).comp (metricAffineLinear G)) y := fun i =>
    HasFDerivAt.fun_sum fun j _ => by
      have := ((hV j).hasFDerivAt.comp y (hasFDerivAt_metricAffine G c y)).const_smul
        (metricFactor G i j)
      exact this
  have hF : HasFDerivAt (metricPulledFlux G c ω) (∑ i, (ContinuousLinearMap.smulRightL ℝ
      (EuclideanSpace ℝ (Fin m)) (EuclideanCliffordCoordinates m) (EuclideanSpace.proj i)).comp
        (∑ j, metricFactor G i j • (D j).comp (metricAffineLinear G))) y := by
    have : metricPulledFlux G c ω = fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ
        (EuclideanSpace ℝ (Fin m)) (EuclideanCliffordCoordinates m) (EuclideanSpace.proj i)
        (∑ j, metricFactor G i j • cliffordCoordinates (formFluxField ω j)
          (metricAffine G c y)) := rfl
    rw [this]
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have := (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanCliffordCoordinates m) (EuclideanSpace.proj i)).hasFDerivAt.comp y (hW i)
    exact this
  rw [ballDiv, hF.fderiv]
  have hT : ∀ k, metricAffineLinear G (EuclideanSpace.single k 1) =
      ∑ l, ((metricFactor G)⁻¹) l k • (Pi.single l 1 : EuclideanPoint m) := fun k => by
    funext a
    simp [metricAffineLinear, euclideanSpaceEquiv_single, mulVec, dotProduct, Pi.single_apply,
      Finset.sum_apply]
  have hD : ∀ j l, D j (Pi.single l 1) = 𝔈 (smoothPartial l (formFluxField ω j) p) := fun j l => by
    rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply l _ p (hV j)]
    rfl
  simp only [sum_smulRightL_proj_apply_single]
  simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, hT,
    map_sum, map_smul, hD]
  rw [formExtDeriv_apply, map_sum]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hX : ∀ j, smoothPartial j (formFluxField ω j) p =
      wedgeSign j (univ.erase j) • smoothPartial j (ω (univ.erase j)) p := fun j => by
    rw [show formFluxField ω j = fun y => wedgeSign j (univ.erase j) • ω (univ.erase j) y from rfl,
      smoothPartial_real_smul_fun]
  simp only [← hX]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  rw [sum_eq_single j]
  · rw [← Finset.sum_smul]
    have : ∑ k, metricFactor G k j * ((metricFactor G)⁻¹) j k = 1 := by
      have := congrFun (congrFun hBiB j) j
      simp only [one_apply_eq] at this
      rw [← this]; exact sum_congr rfl fun k _ => mul_comm _ _
    rw [this, one_smul]
  · intro l _ hl
    rw [← Finset.sum_smul]
    have : ∑ k, metricFactor G k j * ((metricFactor G)⁻¹) l k = 0 := by
      have := congrFun (congrFun hBiB l) j
      simp only [one_apply_ne hl] at this
      rw [← this]; exact sum_congr rfl fun k _ => mul_comm _ _
    rw [this, zero_smul]
  · simp

/-- **Stokes's theorem** (Theorem 3.1, for an `(m − 1)`-form and a metric ball):
`∫_{∂B(c,R)} ω = ∫_{B(c,R)} dω`, `ω` of class `C¹` near the closed ball. -/
theorem metricSphereFormIntegral_eq_integral (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (c : EuclideanPoint m) {R : ℝ} (hR : 0 < R) {ω : CliffordForm m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hsub : metricClosedBall G c R ⊆ U)
    (hω : ∀ j, ContDiffOn ℝ 1 (cliffordCoordinates (ω (univ.erase j))) U) :
    metricSphereFormIntegral G c R ω =
      ∫ x in metricBall G c R, 𝔈 (formExtDeriv ω univ x) := by
  have hdet : (metricFactor G).det ≠ 0 := det_metricFactor_ne_zero hG
  set U' := metricAffine G c ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_metricAffine G c)
  have hV : ∀ j, ContDiffOn ℝ 1 (cliffordCoordinates (formFluxField ω j)) U := fun j => by
    rw [cliffordCoordinates_formFluxField]; exact (hω j).const_smul (wedgeSign j (univ.erase j))
  have hF : ContDiffOn ℝ 1 (metricPulledFlux G c ω) U' := by
    have hA : ContDiff ℝ 1 (metricAffine G c) := by
      have : metricAffine G c = fun y => c + metricAffineLinear G y := rfl
      rw [this]; exact contDiff_const.add (metricAffineLinear G).contDiff
    unfold metricPulledFlux
    refine ContDiffOn.sum fun i _ => ?_
    refine (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanCliffordCoordinates m) (EuclideanSpace.proj i)).contDiff.comp_contDiffOn
      (ContDiffOn.sum fun j _ => ?_)
    exact ((hV j).comp hA.contDiffOn fun y hy => hy).const_smul _
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin m)) R ⊆ U' := fun y hy => by
    apply hsub
    show √(metricSq G (metricAffine G c y - c)) ≤ R
    rw [metricSq_metricAffine_sub hG]
    simpa using hy
  have h := integral_ball_ballDiv_center hm hU' hF 0 hR hball
  have hdiv : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R, ballDiv (metricPulledFlux G c ω) y =
      𝔈 (formExtDeriv ω univ (metricAffine G c y)) := fun y hy =>
    ballDiv_metricPulledFlux hG c ω fun j =>
      ((hω j).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hball (ball_subset_closedBall hy)))
  rw [setIntegral_congr_fun measurableSet_ball hdiv] at h
  have hpre : metricAffine G c ⁻¹' metricBall G c R = ball 0 R := by
    ext y
    simp only [Set.mem_preimage, metricBall, Set.mem_ofPred_eq, mem_ball, dist_zero_right,
      metricSq_metricAffine_sub hG]
  have hvol := setIntegral_metricAffine hG c (isOpen_metricBall G c R).measurableSet
    (fun x => 𝔈 (formExtDeriv ω univ x))
  rw [hpre, h] at hvol
  rw [metricSphereFormIntegral]
  have hflux : sphereFlux (fun y => metricPulledFlux G c ω (0 + y)) R =
      ∫ u, R ^ (m - 1) • 𝔈 (∑ i, (𝔢 u) i • ∑ j, metricFactor G i j •
        formFluxField ω j (c + R • ((metricFactor G)⁻¹ *ᵥ 𝔢 u))) ∂sphereMeasure m := by
    rw [sphereFlux]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [zero_add, metricPulledFlux, metricAffine, map_smul, mulVec_smul]
    congr 1
    simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, map_sum, cliffordCoordinates_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl
  rw [← hflux, hvol, smul_smul, inv_mul_cancel₀ (abs_ne_zero.2 hdet), one_smul]

theorem sphereFlux_metricPulledFlux (G : Matrix (Fin m) (Fin m) ℝ) (c : EuclideanPoint m)
    (ω : CliffordForm m) (R : ℝ) :
    |(metricFactor G).det|⁻¹ • sphereFlux (fun y => metricPulledFlux G c ω (0 + y)) R =
      metricSphereFormIntegral G c R ω := by
  rw [metricSphereFormIntegral, sphereFlux]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [zero_add, metricPulledFlux, metricAffine, map_smul, mulVec_smul]
  congr 1
  simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, map_sum, cliffordCoordinates_apply,
    map_smul, FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  rfl

/-- **Stokes's theorem on a metric annulus**:
`∫_{∂B(c,R₂)} ω − ∫_{∂B(c,R₁)} ω = ∫_{R₁ < ‖x − c‖ < R₂} dω`. -/
theorem metricSphereFormIntegral_sub_eq_integral (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (c : EuclideanPoint m) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {ω : CliffordForm m} {U : Set (EuclideanPoint m)} (hU : IsOpen U)
    (hsub : ∀ x, √(metricSq G (x - c)) ∈ Icc R₁ R₂ → x ∈ U)
    (hω : ∀ j, ContDiffOn ℝ 1 (cliffordCoordinates (ω (univ.erase j))) U) :
    metricSphereFormIntegral G c R₂ ω - metricSphereFormIntegral G c R₁ ω =
      ∫ x in metricAnnulus G c R₁ R₂, 𝔈 (formExtDeriv ω univ x) := by
  have hdet : (metricFactor G).det ≠ 0 := det_metricFactor_ne_zero hG
  set U' := metricAffine G c ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_metricAffine G c)
  have hV : ∀ j, ContDiffOn ℝ 1 (cliffordCoordinates (formFluxField ω j)) U := fun j => by
    rw [cliffordCoordinates_formFluxField]; exact (hω j).const_smul (wedgeSign j (univ.erase j))
  have hF : ContDiffOn ℝ 1 (metricPulledFlux G c ω) U' := by
    have hA : ContDiff ℝ 1 (metricAffine G c) := by
      have : metricAffine G c = fun y => c + metricAffineLinear G y := rfl
      rw [this]; exact contDiff_const.add (metricAffineLinear G).contDiff
    unfold metricPulledFlux
    refine ContDiffOn.sum fun i _ => ?_
    refine (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanCliffordCoordinates m) (EuclideanSpace.proj i)).contDiff.comp_contDiffOn
      (ContDiffOn.sum fun j _ => ?_)
    exact ((hV j).comp hA.contDiffOn fun y hy => hy).const_smul _
  have hann : ∀ y : EuclideanSpace ℝ (Fin m), ‖y - 0‖ ∈ Icc R₁ R₂ → y ∈ U' := fun y hy => by
    apply hsub
    rw [metricSq_metricAffine_sub hG]
    simpa using hy
  have h := integral_annulus_ballDiv_center hm hU' hF 0 h1 h12 hann
  have hdiv : ∀ y ∈ {y : EuclideanSpace ℝ (Fin m) | R₁ < ‖y - 0‖ ∧ ‖y - 0‖ < R₂},
      ballDiv (metricPulledFlux G c ω) y = 𝔈 (formExtDeriv ω univ (metricAffine G c y)) :=
    fun y hy => ballDiv_metricPulledFlux hG c ω fun j =>
      ((hω j).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hann y ⟨hy.1.le, hy.2.le⟩))
  have hAm : MeasurableSet {y : EuclideanSpace ℝ (Fin m) | R₁ < ‖y - 0‖ ∧ ‖y - 0‖ < R₂} :=
    (measurableSet_lt measurable_const (measurable_norm.comp (measurable_id.sub
      measurable_const))).inter
      (measurableSet_lt (measurable_norm.comp (measurable_id.sub measurable_const))
        measurable_const)
  rw [setIntegral_congr_fun hAm hdiv] at h
  have hpre : metricAffine G c ⁻¹' metricAnnulus G c R₁ R₂ =
      {y : EuclideanSpace ℝ (Fin m) | R₁ < ‖y - 0‖ ∧ ‖y - 0‖ < R₂} := by
    ext y
    simp only [Set.mem_preimage, metricAnnulus, Set.mem_ofPred_eq, sub_zero,
      metricSq_metricAffine_sub hG]
  have hvol := setIntegral_metricAffine hG c (isOpen_metricAnnulus G c R₁ R₂).measurableSet
    (fun x => 𝔈 (formExtDeriv ω univ x))
  rw [hpre, h] at hvol
  rw [← sphereFlux_metricPulledFlux, ← sphereFlux_metricPulledFlux, ← smul_sub, hvol, smul_smul,
    inv_mul_cancel₀ (abs_ne_zero.2 hdet), one_smul]

/-! ## The Leray form on the unit sphere, polar co-ordinates -/

theorem formFluxField_formMulLeft_lerayForm (φ : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (j : Fin m) (y : EuclideanPoint m) :
    formFluxField (formMulLeft φ (lerayForm m)) j y = y j • φ y := by
  simp only [formFluxField, formMulLeft, lerayForm_apply]
  rw [sum_eq_single j]
  · simp only [↓reduceIte, wedgeSign_univ_erase, mul_smul_comm, mul_one, smul_smul, ← mul_assoc,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro k _ hk
    have : ¬univ.erase j = univ.erase k :=
      fun h => hk ((erase_eq_univ_erase_iff (Finset.mem_univ j)).1 h).2
    simp [this]
  · simp

/-- **The Leray form as the measure of the metric unit sphere**:
`∫_{S^{m−1}} φ L(ω, dω) = |det B|⁻¹ ∫_{S^{m−1}} φ(B⁻¹u) dσ(u)`, the Euclidean sphere pushed
forward by `u ↦ B⁻¹u`. -/
theorem metricSphereFormIntegral_lerayForm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (φ : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    metricSphereFormIntegral G 0 1 (formMulLeft φ (lerayForm m)) =
      |(metricFactor G).det|⁻¹ • ∫ u, 𝔈 (φ ((metricFactor G)⁻¹ *ᵥ 𝔢 u)) ∂sphereMeasure m := by
  have hU : IsUnit (metricFactor G).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  rw [metricSphereFormIntegral]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [one_pow, one_smul, zero_add, formFluxField_formMulLeft_lerayForm]
  congr 1
  have h1 : ∀ i, ∑ j, metricFactor G i j • (((metricFactor G)⁻¹ *ᵥ 𝔢 u) j •
      φ ((metricFactor G)⁻¹ *ᵥ 𝔢 u)) = (𝔢 u) i • φ ((metricFactor G)⁻¹ *ᵥ 𝔢 u) := fun i => by
    simp only [smul_smul, ← sum_smul]
    congr 1
    have := congrFun (mulVec_mulVec (𝔢 u) (metricFactor G) (metricFactor G)⁻¹) i
    rw [mul_nonsing_inv _ hU, one_mulVec] at this
    rw [← this]
    simp [mulVec, dotProduct]
  simp only [h1]
  have h2 : ∑ i, (𝔢 u) i * (𝔢 u) i = 1 := by
    have hu := u.2
    simp only [unitSphere, Metric.mem_sphere, dist_zero_right] at hu
    have := EuclideanSpace.norm_eq (u : EuclideanSpace ℝ (Fin m))
    rw [hu] at this
    have h3 : ∑ i, ‖(u : EuclideanSpace ℝ (Fin m)) i‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) this
      simp only [one_pow] at this
      rw [this, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    rw [← h3]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    rfl
  simp only [smul_smul, ← sum_smul, h2, one_smul]

/-- **The metric measure of the unit sphere** `∫_{S^{m−1}} L(ω, dω) = A_m/√det G`, `A_m` the
area of the Euclidean unit sphere. -/
theorem metricSphereFormIntegral_lerayForm_one {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    metricSphereFormIntegral G 0 1 (formMulLeft (fun _ => 1) (lerayForm m)) =
      ((sphereMeasure m).real univ / √G.det) • 𝔈 1 := by
  rw [metricSphereFormIntegral_lerayForm hG, integral_const, abs_det_metricFactor hG, smul_smul,
    div_eq_inv_mul]

/-- **Polar co-ordinates for the metric**: `dx^M = r^{m−1} dr L(ω, dω)`,
`∫_{ℝᵐ} f dx = ∫₀^∞ r^{m−1} ∫_{S^{m−1}} f(rω) L(ω, dω) dr`. -/
theorem integral_eq_integral_metricSphere (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : Integrable fun x => 𝔈 (f x)) :
    ∫ x, 𝔈 (f x) = ∫ r in Ioi (0 : ℝ), r ^ (m - 1) •
      metricSphereFormIntegral G 0 1 (formMulLeft (fun x => f (r • x)) (lerayForm m)) := by
  have hdet : (metricFactor G).det ≠ 0 := det_metricFactor_ne_zero hG
  have hdi : ((metricFactor G)⁻¹).det = ((metricFactor G).det)⁻¹ := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
  have hdet' : ((metricFactor G)⁻¹).det ≠ 0 := by rw [hdi]; exact inv_ne_zero hdet
  have h1 : ∫ x, 𝔈 (f x) = |(metricFactor G).det|⁻¹ •
      ∫ y : EuclideanSpace ℝ (Fin m), 𝔈 (f ((metricFactor G)⁻¹ *ᵥ 𝔢 y)) := by
    rw [integral_euclideanSpaceEquiv (fun v => 𝔈 (f ((metricFactor G)⁻¹ *ᵥ v))),
      integral_comp_mulVec hdet' (fun w => 𝔈 (f w)), hdi, abs_inv, inv_inv, smul_smul,
      inv_mul_cancel₀ (abs_ne_zero.2 hdet), one_smul]
  have hint : Integrable fun y : EuclideanSpace ℝ (Fin m) => 𝔈 (f ((metricFactor G)⁻¹ *ᵥ 𝔢 y)) := by
    have h2 : Integrable fun v : EuclideanPoint m => 𝔈 (f ((metricFactor G)⁻¹ *ᵥ v)) :=
      (integrable_comp_mulVec_iff hdet' (f := fun w => 𝔈 (f w))).2 hf
    exact (measurePreserving_euclideanSpaceEquiv.integrable_comp_emb
      (euclideanSpaceEquiv m).toHomeomorph.measurableEmbedding).2 h2
  rw [h1, integral_eq_integral_Ioi_sphere hm hint, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [metricSphereFormIntegral_lerayForm hG, smul_comm, ← integral_smul, integral_smul]
  congr 2
  funext u
  simp only [map_smul, mulVec_smul]

/-! ## The Cauchy–Pompeiu formula and Cauchy's theorem -/

theorem sigmaForm_mul_univ_erase (G : Matrix (Fin m) (Fin m) ℝ)
    (f g : EuclideanPoint m → EuclideanCliffordAlgebra m) (j : Fin m) :
    formMulRight (formMulLeft f (sigmaForm G)) g (univ.erase j) =
      fun y => ((-1) ^ (j : ℕ) : ℝ) • (f y * metricDualBasis G j * g y) := by
  funext y
  rw [sigmaForm_mul_apply, sum_eq_single j]
  · simp
  · intro k _ hk
    have : ¬univ.erase j = univ.erase k :=
      fun h => hk ((erase_eq_univ_erase_iff (Finset.mem_univ j)).1 h).2
    simp [this]
  · simp

theorem contDiffOn_cliffordCoordinates_mul_const_mul
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hf : CliffordContDiffOn 1 f U) (hg : CliffordContDiffOn 1 g U)
    (a : EuclideanCliffordAlgebra m) (c : ℝ) :
    ContDiffOn ℝ 1 (cliffordCoordinates fun y => c • (f y * a * g y)) U := by
  have h : cliffordCoordinates (fun y => c • (f y * a * g y)) = fun y => c • cliffordMulCoord m
      (cliffordMulCoord m (cliffordCoordinates f y) (𝔈 a)) (cliffordCoordinates g y) := by
    funext y; simp only [cliffordCoordinates_apply, cliffordMulCoord_apply, map_smul]
  rw [h]
  have hf' : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  have hg' : ContDiffOn ℝ 1 (cliffordCoordinates g) U := hg
  have h1 : ContDiffOn ℝ 1 (fun y => cliffordMulCoord m (cliffordCoordinates f y) (𝔈 a)) U :=
    ((cliffordMulCoord m).contDiff.comp_contDiffOn hf').clm_apply contDiffOn_const
  exact (((cliffordMulCoord m).contDiff.comp_contDiffOn h1).clm_apply hg').const_smul c

theorem formExtDeriv_sigmaForm_mul_univ (G : Matrix (Fin m) (Fin m) ℝ)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    formExtDeriv (formMulRight (formMulLeft f (sigmaForm G)) g) univ x =
      (∑ k, smoothPartial k f x * metricDualBasis G k) * g x + f x * metricDirac G g x := by
  rw [formExtDeriv_sigmaForm_mul_apply G hf hg, formVolume, formBasis_apply, ite_eq_left rfl,
    one_mul]

/-- **Theorem 3.9 (Cauchy–Pompeiu)** on a metric ball:
`∫_{∂B(c,R)} f σ(x, dx) g = ∫_{B(c,R)} ((f∂)g + f(∂g)) dx^M`, `f`, `g` of class `C¹` near the
closed ball. -/
theorem metricSphereFormIntegral_sigmaForm_mul (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (c : EuclideanPoint m) {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : metricClosedBall G c R ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hg : CliffordContDiffOn 1 g U) :
    metricSphereFormIntegral G c R (formMulRight (formMulLeft f (sigmaForm G)) g) =
      ∫ x in metricBall G c R, 𝔈 ((∑ k, smoothPartial k f x * metricDualBasis G k) * g x +
        f x * metricDirac G g x) := by
  rw [metricSphereFormIntegral_eq_integral hm hG c hR hU hsub fun j => by
    rw [sigmaForm_mul_univ_erase]; exact contDiffOn_cliffordCoordinates_mul_const_mul hf hg _ _]
  refine setIntegral_congr_fun (isOpen_metricBall G c R).measurableSet fun x hx => ?_
  have hxU : U ∈ 𝓝 x := hU.mem_nhds (hsub (le_of_lt (show √(metricSq G (x - c)) < R from hx)))
  rw [formExtDeriv_sigmaForm_mul_univ G ((hf.differentiableOn one_ne_zero).differentiableAt hxU)
    ((hg.differentiableOn one_ne_zero).differentiableAt hxU)]

/-- **Theorem 3.9**, `f ≡ 1`: `∫_{∂B(c,R)} σ(x, dx) g = ∫_{B(c,R)} ∂g dx^M`. -/
theorem metricSphereFormIntegral_sigmaForm_mul_one (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (c : EuclideanPoint m) {R : ℝ} (hR : 0 < R)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : metricClosedBall G c R ⊆ U) (hg : CliffordContDiffOn 1 g U) :
    metricSphereFormIntegral G c R (formMulRight (formMulLeft (fun _ => 1) (sigmaForm G)) g) =
      ∫ x in metricBall G c R, 𝔈 (metricDirac G g x) := by
  rw [metricSphereFormIntegral_sigmaForm_mul hm hG c hR hU hsub contDiffOn_const hg]
  refine setIntegral_congr_fun (isOpen_metricBall G c R).measurableSet fun x _ => ?_
  simp

/-- **Theorem 3.9 (Cauchy–Pompeiu)** on a metric annulus `R₁ < ‖x − c‖ < R₂`. -/
theorem metricSphereFormIntegral_sigmaForm_mul_sub (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (c : EuclideanPoint m) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : ∀ x, √(metricSq G (x - c)) ∈ Icc R₁ R₂ → x ∈ U)
    (hf : CliffordContDiffOn 1 f U) (hg : CliffordContDiffOn 1 g U) :
    metricSphereFormIntegral G c R₂ (formMulRight (formMulLeft f (sigmaForm G)) g) -
        metricSphereFormIntegral G c R₁ (formMulRight (formMulLeft f (sigmaForm G)) g) =
      ∫ x in metricAnnulus G c R₁ R₂, 𝔈 ((∑ k, smoothPartial k f x * metricDualBasis G k) * g x +
        f x * metricDirac G g x) := by
  rw [metricSphereFormIntegral_sub_eq_integral hm hG c h1 h12 hU hsub fun j => by
    rw [sigmaForm_mul_univ_erase]; exact contDiffOn_cliffordCoordinates_mul_const_mul hf hg _ _]
  refine setIntegral_congr_fun (isOpen_metricAnnulus G c R₁ R₂).measurableSet fun x hx => ?_
  have hxU : U ∈ 𝓝 x := hU.mem_nhds (hsub x ⟨hx.1.le, hx.2.le⟩)
  rw [formExtDeriv_sigmaForm_mul_univ G ((hf.differentiableOn one_ne_zero).differentiableAt hxU)
    ((hg.differentiableOn one_ne_zero).differentiableAt hxU)]

/-- **Corollary 3.10 (Cauchy's theorem)** on a metric ball: `∫_{∂B(c,R)} f σ g = 0` for `f`
right monogenic and `g` left monogenic near the closed ball. -/
theorem metricSphereFormIntegral_sigmaForm_mul_eq_zero (hm : 0 < m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (c : EuclideanPoint m) {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : metricClosedBall G c R ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hg : CliffordContDiffOn 1 g U)
    (hfr : ∀ x ∈ U, ∑ k, smoothPartial k f x * metricDualBasis G k = 0)
    (hgl : ∀ x ∈ U, metricDirac G g x = 0) :
    metricSphereFormIntegral G c R (formMulRight (formMulLeft f (sigmaForm G)) g) = 0 := by
  rw [metricSphereFormIntegral_sigmaForm_mul hm hG c hR hU hsub hf hg]
  refine (setIntegral_congr_fun (isOpen_metricBall G c R).measurableSet fun x hx => ?_).trans
    (integral_zero _ _)
  have hxU := hsub (le_of_lt (show √(metricSq G (x - c)) < R from hx))
  simp [hfr x hxU, hgl x hxU]

/-- **Corollary 3.10 (Cauchy's theorem)** on a metric annulus: the integrals over the two
boundary spheres agree. -/
theorem metricSphereFormIntegral_sigmaForm_mul_eq_of_annulus (hm : 0 < m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (c : EuclideanPoint m) {R₁ R₂ : ℝ}
    (h1 : 0 < R₁) (h12 : R₁ < R₂) {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U)
    (hsub : ∀ x, √(metricSq G (x - c)) ∈ Icc R₁ R₂ → x ∈ U) (hf : CliffordContDiffOn 1 f U)
    (hg : CliffordContDiffOn 1 g U)
    (hfr : ∀ x ∈ U, ∑ k, smoothPartial k f x * metricDualBasis G k = 0)
    (hgl : ∀ x ∈ U, metricDirac G g x = 0) :
    metricSphereFormIntegral G c R₂ (formMulRight (formMulLeft f (sigmaForm G)) g) =
      metricSphereFormIntegral G c R₁ (formMulRight (formMulLeft f (sigmaForm G)) g) := by
  rw [← sub_eq_zero, metricSphereFormIntegral_sigmaForm_mul_sub hm hG c h1 h12 hU hsub hf hg]
  refine (setIntegral_congr_fun (isOpen_metricAnnulus G c R₁ R₂).measurableSet
    fun x hx => ?_).trans (integral_zero _ _)
  have hxU := hsub x ⟨hx.1.le, hx.2.le⟩
  simp [hfr x hxU, hgl x hxU]

/-- **The integrand of `∫ f σ g`**: on the metric sphere of radius `R` centred at `c`, the
integrand is `R^{m−1} f(x) x g(x)`, `x = B⁻¹u`, `u` on the Euclidean unit sphere. -/
theorem metricSphereFormIntegral_sigmaForm_mul_eq {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (c : EuclideanPoint m) (R : ℝ)
    (f g : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    metricSphereFormIntegral G c R (formMulRight (formMulLeft f (sigmaForm G)) g) =
      |(metricFactor G).det|⁻¹ • ∫ u, R ^ (m - 1) • 𝔈
        (f (c + R • ((metricFactor G)⁻¹ *ᵥ 𝔢 u)) * metricVector G ((metricFactor G)⁻¹ *ᵥ 𝔢 u) *
          g (c + R • ((metricFactor G)⁻¹ *ᵥ 𝔢 u))) ∂sphereMeasure m := by
  have hU : IsUnit (metricFactor G).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  rw [metricSphereFormIntegral]
  refine congrArg (|(metricFactor G).det|⁻¹ • ·) (integral_congr_ae
    (Eventually.of_forall fun u => ?_))
  refine congrArg (R ^ (m - 1) • ·) (congrArg 𝔈 ?_)
  set x := c + R • ((metricFactor G)⁻¹ *ᵥ 𝔢 u)
  have hff : ∀ j, formFluxField (formMulRight (formMulLeft f (sigmaForm G)) g) j x =
      f x * metricDualBasis G j * g x := fun j => by
    rw [formFluxField, sigmaForm_mul_univ_erase, wedgeSign_univ_erase, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  have hv : metricVector G ((metricFactor G)⁻¹ *ᵥ 𝔢 u) =
      CliffordAlgebra.ι (euclideanQuadraticForm m) (𝔢 u) := by
    rw [metricVector, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  have h1 : ∀ i, ∑ j, metricFactor G i j • (f x * metricDualBasis G j * g x) =
      f x * euclideanCliffordGenerator i * g x := fun i => by
    rw [euclideanCliffordGenerator, ← CliffordAnalysis.sum_metricFactor_smul_metricDualBasis_eq hG i,
      Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
  simp only [hff, h1, hv]
  rw [ι_eq_sum_smul_generator, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  rfl

end CliffordAnalysis

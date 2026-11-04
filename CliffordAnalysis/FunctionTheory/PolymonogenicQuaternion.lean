/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.PolymonogenicMeanValue
public import CliffordAnalysis.FunctionTheory.PolymonogenicCKRegularity
public import CliffordAnalysis.Euclidean.QuaternionCorner
public import Mathlib.Analysis.Quaternion

/-!
# (k)-monogenic functions of a quaternion variable

[Bra76a]'s own setting: `f : ℝ⁴ → ℍ`, `D = ∂₀ + i∂₁ + j∂₂ + k∂₃` acting on the left
(`quaternionDirac`) and on the right (`quaternionRightDirac`), the flux
`∫_{|y−c|=R} f dσ g = R³ ∫_{S³} f(c + Rω) ω g(c + Rω) dσ(ω)` with `ω = ω₀ + ω₁i + ω₂j + ω₃k`
(`quaternionBallFlux`), and the kernels

`g_k(x) = (1/ω₄) (x̄/|x|⁴) x₀^{k−1}/(k−1)!`,  `ω₄ = 2π²` (`quaternionKernel`).

## Main results

* `quaternionBallFlux_eq_integral` — Stokes' theorem [Bra76a, Theorem 2.1] on balls.
* `sum_quaternionBallFlux_eq_integral`, `sum_quaternionBallFlux_eq_zero` — Green's identity
  [Bra76a, Theorem 2.2] and Corollary 2.2.
* `eq_sum_quaternionBallFlux`, `eq_integral_sum_quaternionBallFlux` — Cauchy's formula
  [Bra76a, Theorem 4.1], the second with the sum inside the integral as the paper writes it.
* `eq_smul_sum_integral`, `eq_smul_integral_sum` — the mean value theorem [Bra76a, Theorem 5.1],
  likewise.
* `analyticOnNhd_quaternionKernel`, `quaternionDirac_quaternionKernel_of_one_lt`,
  `quaternionRightDirac_quaternionKernel_of_one_lt`, `quaternionDirac_iterate_quaternionKernel_eq_zero`
  — [Bra76a, §3 (i), (ii)]: `g_k` is analytic off the origin, and there `D g_k = g_k D = g_{k−1}`,
  `k > 1`, and `Dᵏ g_k = 0`.
* `contDiffOn_of_quaternionDirac_iterate_eqOn_zero`, `quaternionLaplacian_iterate_eqOn_zero`,
  `analyticOnNhd_of_quaternionDirac_iterate_eqOn_zero` — a left-`(k)`-monogenic function is smooth
  [Bra76a, Corollary 4.1], polyharmonic, `Δᵏf = 0` [Bra76a, Theorem 1.1], and real-analytic
  [Bra76a, Theorem 9.1 (i)].
* `quaternionDirac_iterate_smul_eq_zero` — [Bra76a, Lemma 7.1]: `x₀ᵐP/m!` is
  left-`(m + 1)`-monogenic for `P` smooth and left monogenic.

## The proofs

All are the `Cl_{0,3}`-valued theorems of `FunctionTheory/PolymonogenicCauchy.lean` and
`FunctionTheory/PolymonogenicMeanValue.lean`, at `n = 3`, read through the corner
`σ : ℍ → Cl_{0,3}` of `Euclidean/QuaternionCorner.lean`.  Since `eᵢ σ(q) = σ(ρ(eᵢ) q)` and
`ρ(e₁, e₂, e₃) = (i, j, k)`, `D(σ ∘ f) = σ ∘ Df` (`ckPointDirac_quaternionCorner`) and likewise on
the right; the flux of a `Cl_{0,3}`-valued `G` against `σ ∘ h` is `σ` of the flux of `ρ ∘ G`
against `h` (`ckBallFlux_quaternionCorner`); the library's kernel `g_{k+1}` goes under `ρ` to
this one (`quaternionCornerHom_ckPolyFundamentalSolution`); and `σ` is one-to-one, so each
identity in `Cl_{0,3}` returns one in `ℍ`.  The kernels, Lemma 7.1, regularity, polyharmonicity
and analyticity come likewise from `FunctionTheory/PolymonogenicCKRegularity.lean`, with
`D(ρ ∘ G) = ρ ∘ DG` for the kernels (`quaternionDirac_quaternionCornerHom`) and, for `Δ`, the
Laplacian of `ℝ⁴` read through `Φ ∘ σ` (`smoothLaplacian_ckToVector_quaternionCorner`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Distributions

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv 4

/-! ## The quaternion setting -/

/-- `x ↦ x₀ + x₁i + x₂j + x₃k`. -/
def quaternionPoint (x : EuclideanPoint 4) : ℍ :=
  ⟨x 0, x 1, x 2, x 3⟩

/-- The partial derivative `∂ⱼ f` of `f : ℝ⁴ → ℍ`. -/
def quaternionPartial (j : Fin 4) (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) : ℍ :=
  fderiv ℝ f x (standardBasisVector j)

/-- **`Df = ∂₀f + i∂₁f + j∂₂f + k∂₃f`** [Bra76a, §1]. -/
def quaternionDirac (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) : ℍ :=
  quaternionPartial 0 f x + ⟨0, 1, 0, 0⟩ * quaternionPartial 1 f x +
    ⟨0, 0, 1, 0⟩ * quaternionPartial 2 f x + ⟨0, 0, 0, 1⟩ * quaternionPartial 3 f x

/-- **`fD = ∂₀f + (∂₁f)i + (∂₂f)j + (∂₃f)k`** [Bra76a, §1]. -/
def quaternionRightDirac (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) : ℍ :=
  quaternionPartial 0 f x + quaternionPartial 1 f x * ⟨0, 1, 0, 0⟩ +
    quaternionPartial 2 f x * ⟨0, 0, 1, 0⟩ + quaternionPartial 3 f x * ⟨0, 0, 0, 1⟩

/-- **The flux** `∫_{|y−c|=R} f dσ g = R³ ∫_{S³} f(c + Rω) ω g(c + Rω) dσ(ω)` [Bra76a, §2]: `dσ`
is the quaternion `∑ (−1)ᵅ eₐ dx̂ₐ`, on the sphere the outer normal times the surface measure. -/
def quaternionBallFlux (c : EuclideanPoint 4) (R : ℝ) (f g : EuclideanPoint 4 → ℍ) : ℍ :=
  ∫ u, R ^ 3 • (f (c + R • 𝔢 u) * quaternionPoint (𝔢 u) * g (c + R • 𝔢 u)) ∂sphereMeasure 4

/-- **`g_k(x) = (1/ω₄) (x̄/|x|⁴) x₀^{k−1}/(k−1)!`**, `ω₄ = 2π²` [Bra76a, §3]; `k ≥ 1`. -/
def quaternionKernel (k : ℕ) (x : EuclideanPoint 4) : ℍ :=
  (x 0 ^ (k - 1) / (k - 1).factorial / (2 * Real.pi ^ 2 * euclideanNormSq x ^ 2)) •
    star (quaternionPoint x)

/-! ## The corner as a continuous linear map -/

/-- `σ` in coordinates, `ℍ → ℝ^{2³}`. -/
def quaternionCornerCoord : ℍ →L[ℝ] EuclideanCliffordCoordinates 3 :=
  LinearMap.toContinuousLinearMap ((𝔈 3).toLinearMap ∘ₗ quaternionCorner)

theorem quaternionCornerCoord_apply (q : ℍ) : quaternionCornerCoord q = 𝔈 3 (quaternionCorner q) :=
  rfl

/-- `ρ` in coordinates, a left inverse of `quaternionCornerCoord`. -/
def quaternionCornerCoordInv : EuclideanCliffordCoordinates 3 →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap (quaternionCornerHom.toLinearMap ∘ₗ (𝔈 3).symm.toLinearMap)

theorem quaternionCornerCoordInv_apply (q : ℍ) :
    quaternionCornerCoordInv (quaternionCornerCoord q) = q := by
  change quaternionCornerHom ((𝔈 3).symm (𝔈 3 (quaternionCorner q))) = q
  rw [LinearEquiv.symm_apply_apply, quaternionCornerHom_quaternionCorner]

theorem quaternionCornerCoord_injective : Function.Injective quaternionCornerCoord :=
  Function.LeftInverse.injective quaternionCornerCoordInv_apply

theorem contDiffOn_quaternionCornerCoord {m : WithTop ℕ∞} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hf : ContDiffOn ℝ m f U) :
    ContDiffOn ℝ m (fun y => 𝔈 3 (quaternionCorner (f y))) U :=
  quaternionCornerCoord.contDiff.comp_contDiffOn hf

/-! ## Transport -/

/-- `∂ⱼ(σ ∘ f) = σ ∘ ∂ⱼf`, with or without differentiability. -/
theorem ckPartial_quaternionCorner (j : Fin 4) (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) :
    ckPartial j (fun y => quaternionCorner (f y)) x = quaternionCorner (quaternionPartial j f x) := by
  rw [ckPartial, quaternionPartial]
  change (𝔈 3).symm (fderiv ℝ (fun y => quaternionCornerCoord (f y)) x _) = _
  by_cases hf : DifferentiableAt ℝ f x
  · rw [fderiv_fun_comp x quaternionCornerCoord.differentiableAt hf, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, quaternionCornerCoord_apply, LinearEquiv.symm_apply_apply]
  · have hLf : ¬DifferentiableAt ℝ (fun y => quaternionCornerCoord (f y)) x := fun h =>
      hf ((quaternionCornerCoordInv.differentiableAt.comp x h).congr_of_eventuallyEq
        (.of_forall fun y => (quaternionCornerCoordInv_apply (f y)).symm))
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hLf]
    simp

/-- **`D(σ ∘ f) = σ ∘ Df`**. -/
theorem ckPointDirac_quaternionCorner (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) :
    ckPointDirac (fun y => quaternionCorner (f y)) x = quaternionCorner (quaternionDirac f x) := by
  simp only [ckPointDirac, ckPartial_quaternionCorner, Fin.sum_univ_three, mul_quaternionCorner,
    quaternionCornerHom_ι, quaternionDirac, map_add, standardBasisVector, Pi.single_apply]
  norm_num
  abel

/-- **`(σ ∘ f)D = σ ∘ fD`**. -/
theorem ckPointRightDirac_quaternionCorner (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) :
    ckPointRightDirac (fun y => quaternionCorner (f y)) x =
      quaternionCorner (quaternionRightDirac f x) := by
  simp only [ckPointRightDirac, ckPartial_quaternionCorner, Fin.sum_univ_three, quaternionCorner_mul,
    quaternionCornerHom_ι, quaternionRightDirac, map_add, standardBasisVector, Pi.single_apply]
  norm_num
  abel

theorem ckPointDirac_iterate_quaternionCorner (j : ℕ) (f : EuclideanPoint 4 → ℍ) :
    ckPointDirac^[j] (fun y => quaternionCorner (f y)) =
      fun y => quaternionCorner (quaternionDirac^[j] f y) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    funext y
    rw [show ckPointDirac (fun y => quaternionCorner (f y)) =
        fun y => quaternionCorner (quaternionDirac f y) from
      funext (ckPointDirac_quaternionCorner f), ih]

theorem ckPointRightDirac_iterate_quaternionCorner (j : ℕ) (f : EuclideanPoint 4 → ℍ) :
    ckPointRightDirac^[j] (fun y => quaternionCorner (f y)) =
      fun y => quaternionCorner (quaternionRightDirac^[j] f y) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    funext y
    rw [show ckPointRightDirac (fun y => quaternionCorner (f y)) =
        fun y => quaternionCorner (quaternionRightDirac f y) from
      funext (ckPointRightDirac_quaternionCorner f), ih]

theorem quaternionCornerHom_ckParavectorPoint (v : EuclideanPoint 4) :
    quaternionCornerHom (ckParavectorPoint v) = quaternionPoint v := by
  rw [ckParavectorPoint, map_add, AlgHom.commutes, quaternionCornerHom_ι]
  ext <;> simp [quaternionPoint, Fin.tail]

/-- **The flux through the corner**: `∫ G dσ (σ ∘ h) = σ(∫ (ρ ∘ G) dσ h)`. -/
theorem ckBallFlux_quaternionCorner (c : EuclideanPoint 4) (R : ℝ)
    (G : EuclideanPoint 4 → EuclideanCliffordAlgebra 3) (h : EuclideanPoint 4 → ℍ) :
    ckBallFlux c R G (fun y => quaternionCorner (h y)) =
      quaternionCornerCoord (quaternionBallFlux c R (fun y => quaternionCornerHom (G y)) h) := by
  rw [ckBallFlux, quaternionBallFlux,
    ← integral_comp_comm_of_injective _ quaternionCornerCoord_injective]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [mul_quaternionCorner, map_mul, quaternionCornerHom_ckParavectorPoint, map_smul,
    quaternionCornerCoord_apply]

/-- Stated on `EuclideanPoint (3 + 1)`, the form in which the library's theorems at `n = 3` come. -/
theorem integral_quaternionCorner (s : Set (EuclideanPoint (3 + 1)))
    (F : EuclideanPoint (3 + 1) → ℍ) :
    ∫ y in s, 𝔈 3 (quaternionCorner (F y)) = quaternionCornerCoord (∫ y in s, F y) :=
  integral_comp_comm_of_injective _ quaternionCornerCoord_injective F

/-! ## The kernels -/

/-- `ω₄ = σ(S³) = 2π²`. -/
theorem sphereMeasure_real_univ_four : (sphereMeasure 4).real univ = 2 * Real.pi ^ 2 := by
  rw [sphereMeasure_real_univ_eq_two_mul]
  norm_num [show (4 : ℝ) / 2 = 1 + 1 by norm_num, Real.Gamma_one, Real.Gamma_add_one,
    show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
    Real.sq_sqrt Real.pi_pos.le]

theorem quaternionCornerHom_ckParavectorConj (x : EuclideanPoint 4) :
    quaternionCornerHom (ckParavectorConj ((ckVectorPoint 3).symm x)) = star (quaternionPoint x) := by
  rw [ckVectorPoint_symm_apply, ckParavectorConj, map_sub, AlgHom.commutes, quaternionCornerHom_ι]
  ext <;> simp [quaternionPoint, Fin.tail]

/-- **The library's `g_{k+1}` goes to `g_{k+1}`** under `ρ`. -/
theorem quaternionCornerHom_ckPolyFundamentalSolution (k : ℕ) (x : EuclideanPoint 4) :
    quaternionCornerHom (ckPolyFundamentalSolution 3 k x) = quaternionKernel (k + 1) x := by
  have hs : 0 ≤ euclideanNormSq x := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [ckPolyFundamentalSolution, ckFundamentalSolution, ckCauchyKernelPoint,
    ckCauchyKernel_eq_smul_conj, ckSqNorm_eq_euclideanNormSq, ContinuousLinearEquiv.apply_symm_apply,
    map_smul, map_smul, map_smul, quaternionCornerHom_ckParavectorConj, smul_smul, smul_smul,
    quaternionKernel, sphereMeasure_real_univ_four, ckAxisMonomial, Nat.add_sub_cancel,
    show -((3 : ℕ) + 1 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hs, Real.rpow_natCast]
  congr 1
  field_simp

/-! ## Stokes, Green, Cauchy and the mean value in `ℍ` -/

theorem quaternionBallFlux_quaternionCorner (c : EuclideanPoint 4) (R : ℝ)
    (f g : EuclideanPoint 4 → ℍ) :
    ckBallFlux c R (fun y => quaternionCorner (f y)) (fun y => quaternionCorner (g y)) =
      quaternionCornerCoord (quaternionBallFlux c R f g) := by
  rw [ckBallFlux_quaternionCorner]
  simp only [quaternionCornerHom_quaternionCorner]

/-- **Stokes' theorem** [Bra76a, Theorem 2.1], on a ball:
`∫_{|y−c|=R} f dσ g = ∫_{|y−c|<R} (fD·g + f·Dg)` for `f`, `g` of class `C¹`. -/
theorem quaternionBallFlux_eq_integral {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) :
    quaternionBallFlux c R f g =
      ∫ y in euclideanBall c R, (quaternionRightDirac f y * g y + f y * quaternionDirac g y) := by
  apply quaternionCornerCoord_injective
  rw [← quaternionBallFlux_quaternionCorner, ckBallFlux_eq_integral hR hU hsub
    (contDiffOn_quaternionCornerCoord hf) (contDiffOn_quaternionCornerCoord hg),
    ← integral_quaternionCorner]
  refine setIntegral_congr_fun (measurableSet_euclideanBall c R) fun y _ => ?_
  simp only [ckPointRightDirac_quaternionCorner, ckPointDirac_quaternionCorner,
    quaternionCorner_mul_quaternionCorner, map_add]

/-- **Green's identity** [Bra76a, Theorem 2.2], on a ball: for `f`, `g` of class `Cᵏ`, `k ≥ 1`,
`∑_{j<k} (−1)ʲ ∫_{|y−c|=R} fD^{k−1−j} dσ Dʲg = ∫_{|y−c|<R} (fDᵏ·g + (−1)^{k−1} f·Dᵏg)`. -/
theorem sum_quaternionBallFlux_eq_integral {k : ℕ} (hk : 0 < k) {c : EuclideanPoint 4} {R : ℝ}
    (hR : 0 < R) {f g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (quaternionRightDirac^[k - 1 - j] f) (quaternionDirac^[j] g) =
      (∫ y in euclideanBall c R, quaternionRightDirac^[k] f y * g y) +
        (-1 : ℝ) ^ (k - 1) • ∫ y in euclideanBall c R, f y * quaternionDirac^[k] g y := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  apply quaternionCornerCoord_injective
  have h := sum_ckBallFlux_eq_integral m hR hU hsub (contDiffOn_quaternionCornerCoord hf)
    (contDiffOn_quaternionCornerCoord hg)
  simp only [ckPointRightDirac_iterate_quaternionCorner, ckPointDirac_iterate_quaternionCorner,
    quaternionBallFlux_quaternionCorner, quaternionCorner_mul_quaternionCorner,
    integral_quaternionCorner] at h
  simp only [Nat.add_sub_cancel, map_add, map_sum, map_smul]
  exact h

/-- **[Bra76a, Corollary 2.2]**: for `f` right- and `g` left-`(k)`-monogenic, `k ≥ 1`,
`∑_{j<k} (−1)ʲ ∫_{|y−c|=R} fD^{k−1−j} dσ Dʲg = 0`. -/
theorem sum_quaternionBallFlux_eq_zero {k : ℕ} (hk : 0 < k) {c : EuclideanPoint 4} {R : ℝ}
    (hR : 0 < R) {f g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    (hfD : EqOn (quaternionRightDirac^[k] f) 0 U) (hgD : EqOn (quaternionDirac^[k] g) 0 U) :
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
        quaternionBallFlux c R (quaternionRightDirac^[k - 1 - j] f) (quaternionDirac^[j] g) = 0 := by
  rw [sum_quaternionBallFlux_eq_integral hk hR hU hsub hf hg,
    setIntegral_congr_fun (measurableSet_euclideanBall c R) (g := fun _ => 0) fun y hy => by
      rw [hfD (hsub (euclideanBall_subset_euclideanClosedBall c R hy))]; simp,
    setIntegral_congr_fun (measurableSet_euclideanBall c R)
      (f := fun y => f y * quaternionDirac^[k] g y) (g := fun _ => 0) fun y hy => by
      dsimp only
      rw [hgD (hsub (euclideanBall_subset_euclideanClosedBall c R hy))]; simp]
  simp

theorem eqOn_ckPointDirac_iterate_quaternionCorner {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    EqOn (ckPointDirac^[k] fun y => quaternionCorner (f y)) 0 U := fun y hy => by
  simp only [ckPointDirac_iterate_quaternionCorner, Pi.zero_apply, hD hy, map_zero]

/-- **Cauchy's formula** [Bra76a, Theorem 4.1], on a ball: for `f` left-`(k)`-monogenic, `k ≥ 1`,
and `|x − c| < R`, `f(x) = ∑_{j<k} (−1)ʲ ∫_{|y−c|=R} g_{j+1}(y − x) dσ_y Dʲf(y)`. -/
theorem eq_sum_quaternionBallFlux {k : ℕ} (hk : 0 < k) {c x : EuclideanPoint 4} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    f x = ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      quaternionBallFlux c R (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] f) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  apply quaternionCornerCoord_injective
  have h := ckCoords_eq_sum_ckBallFlux m hx hU hsub (contDiffOn_quaternionCornerCoord hf)
    (eqOn_ckPointDirac_iterate_quaternionCorner hD)
  simp only [ckPointDirac_iterate_quaternionCorner, ckBallFlux_quaternionCorner,
    quaternionCornerHom_ckPolyFundamentalSolution] at h
  rw [quaternionCornerCoord_apply, h, map_sum]
  simp only [map_smul]

/-- **The mean value theorem** [Bra76a, Theorem 5.1]: for `f` left-`(k)`-monogenic, `k ≥ 1`, near
the closed ball `|u − a| ≤ t`, `f(a) = (4/(t⁴ω₄)) ∑_{j<k} (−1)ʲ ∫_{B(a,t)} ((u₀ − a₀)ʲ/j!) Dʲf(u) du`,
`ω₄ = 2π²`. -/
theorem eq_smul_sum_integral {k : ℕ} (hk : 0 < k) {a : EuclideanPoint 4} {t : ℝ} (ht : 0 < t)
    {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall a t ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    f a = (4 / (t ^ 4 * (2 * Real.pi ^ 2))) • ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      ∫ u in euclideanBall a t, ((u 0 - a 0) ^ j / j.factorial) • quaternionDirac^[j] f u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  apply quaternionCornerCoord_injective
  have h := ckCoords_eq_volume_inv_smul_sum m ht hU hsub (contDiffOn_quaternionCornerCoord hf)
    (eqOn_ckPointDirac_iterate_quaternionCorner hD)
  simp only [ckPointDirac_iterate_quaternionCorner, ← map_smul, integral_quaternionCorner,
    volume_real_euclideanBall (by norm_num : 0 < 4) a ht.le, sphereMeasure_real_univ_four,
    ckAxisMonomial, Pi.sub_apply] at h
  rw [quaternionCornerCoord_apply, h, map_smul, map_sum]
  simp only [map_smul]
  congr 1
  field_simp
  norm_num

/-! ## The sums inside the integrals, as [Bra76a] writes them -/

theorem continuous_quaternionPoint : Continuous quaternionPoint := by
  have : quaternionPoint = fun x =>
      Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 ![x 0, x 1, x 2, x 3]) := by
    funext x; ext <;> rfl
  rw [this]; fun_prop

theorem continuousAt_quaternionKernel (k : ℕ) {z : EuclideanPoint 4} (hz : z ≠ 0) :
    ContinuousAt (quaternionKernel k) z := by
  have hN : Continuous fun z : EuclideanPoint 4 => euclideanNormSq z := by
    simp only [euclideanNormSq]; fun_prop
  have hnum : Continuous fun z : EuclideanPoint 4 => z 0 ^ (k - 1) / ((k - 1).factorial : ℝ) := by
    fun_prop
  refine ContinuousAt.smul (hnum.continuousAt.div (continuous_const.mul (hN.pow 2)).continuousAt ?_)
    (continuous_star.comp continuous_quaternionPoint).continuousAt
  exact mul_ne_zero (by positivity) (pow_ne_zero 2 (euclideanNormSq_ne_zero hz))

/-- `Dʲ` lowers the regularity by `j`. -/
theorem contDiffOn_quaternionDirac_iterate {m : ℕ} (j : ℕ) {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ (m + j : ℕ) f U) :
    ContDiffOn ℝ m (quaternionDirac^[j] f) U := by
  have h := contDiffOn_ckPointDirac_iterate j hU (contDiffOn_quaternionCornerCoord hf)
  simp only [ckPointDirac_iterate_quaternionCorner] at h
  refine (quaternionCornerCoordInv.contDiff.comp_contDiffOn h).congr fun y _ => ?_
  simp only [Function.comp_apply, ← quaternionCornerCoord_apply, quaternionCornerCoordInv_apply]

theorem sphere_point_mem_closedBall (c : EuclideanPoint 4) {R : ℝ} (hR : 0 ≤ R)
    (u : unitSphere 4) : c + R • 𝔢 u ∈ euclideanClosedBall c R :=
  show euclideanNorm _ ≤ R by rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR]

/-- **Cauchy's formula** [Bra76a, Theorem 4.1] with the sum inside the integral, as the paper
writes it: `f(x) = ∫_{|u−c|=R} ∑_{j<k} (−1)ʲ g_{j+1}(u − x) dσ_u Dʲf(u)`. -/
theorem eq_integral_sum_quaternionBallFlux {k : ℕ} (hk : 0 < k) {c x : EuclideanPoint 4} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    f x = ∫ u, R ^ 3 • ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      (quaternionKernel (j + 1) (c + R • 𝔢 u - x) * quaternionPoint (𝔢 u) *
        quaternionDirac^[j] f (c + R • 𝔢 u)) ∂sphereMeasure 4 := by
  have hR : 0 ≤ R := le_trans (euclideanNorm_nonneg _) (le_of_lt hx)
  have hint : ∀ j < k, Integrable (fun u : unitSphere 4 => R ^ 3 •
      (quaternionKernel (j + 1) (c + R • 𝔢 u - x) * quaternionPoint (𝔢 u) *
        quaternionDirac^[j] f (c + R • 𝔢 u))) (sphereMeasure 4) := fun j hj => by
    suffices hG : Continuous fun u : unitSphere 4 => quaternionKernel (j + 1) (c + R • 𝔢 u - x) *
        quaternionPoint (𝔢 u) * quaternionDirac^[j] f (c + R • 𝔢 u) from
      integrable_sphereMeasure_of_continuous (hG.const_smul (R ^ 3))
    have hy : Continuous fun u : unitSphere 4 => c + R • 𝔢 u := by fun_prop
    have hF : ContinuousOn (quaternionDirac^[j] f) U :=
      (contDiffOn_quaternionDirac_iterate (m := k - j) j hU
        (by rwa [Nat.sub_add_cancel hj.le])).continuousOn
    refine Continuous.mul (Continuous.mul ?_ (continuous_quaternionPoint.comp (by fun_prop))) ?_
    · refine continuous_iff_continuousAt.2 fun u => ?_
      refine (continuousAt_quaternionKernel _ ?_).comp (hy.sub continuous_const).continuousAt
      intro h0
      have hu : euclideanNorm (c + R • 𝔢 u - c) = R := by
        rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR]
      rw [sub_eq_zero.1 h0] at hu
      exact absurd hx (by change ¬euclideanNorm (x - c) < R; rw [hu]; exact lt_irrefl R)
    · exact continuous_iff_continuousAt.2 fun u =>
        ContinuousAt.comp (f := fun u : unitSphere 4 => c + R • 𝔢 u)
          (hF.continuousAt (hU.mem_nhds (hsub (sphere_point_mem_closedBall c hR u))))
          hy.continuousAt
  have hsum : (fun u : unitSphere 4 => R ^ 3 • ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      (quaternionKernel (j + 1) (c + R • 𝔢 u - x) * quaternionPoint (𝔢 u) *
        quaternionDirac^[j] f (c + R • 𝔢 u))) = fun u : unitSphere 4 => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      (R ^ 3 • (quaternionKernel (j + 1) (c + R • 𝔢 u - x) * quaternionPoint (𝔢 u) *
        quaternionDirac^[j] f (c + R • 𝔢 u))) := by
    funext u
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  rw [eq_sum_quaternionBallFlux hk hx hU hsub hf hD, hsum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul]
    rfl
  · exact fun j hj => (hint j (Finset.mem_range.1 hj)).smul ((-1 : ℝ) ^ j)

/-- **The mean value theorem** [Bra76a, Theorem 5.1] with the sum inside the integral, as the
paper writes it: `f(a) = (4/(t⁴ω₄)) ∫_{B(a,t)} ∑_{j<k} (−1)ʲ ((u₀ − a₀)ʲ/j!) Dʲf(u) du`. -/
theorem eq_smul_integral_sum {k : ℕ} (hk : 0 < k) {a : EuclideanPoint 4} {t : ℝ} (ht : 0 < t)
    {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall a t ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    f a = (4 / (t ^ 4 * (2 * Real.pi ^ 2))) • ∫ u in euclideanBall a t,
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • (((u 0 - a 0) ^ j / j.factorial) • quaternionDirac^[j] f u) := by
  rw [eq_smul_sum_integral hk ht hU hsub hf hD, integral_finsetSum]
  · simp only [integral_smul]
  · intro j hj
    have hF : ContinuousOn (quaternionDirac^[j] f) U :=
      (contDiffOn_quaternionDirac_iterate (m := k - j) j hU
        (by rwa [Nat.sub_add_cancel (Finset.mem_range.1 hj).le])).continuousOn
    have hc : ContinuousOn (fun u : EuclideanPoint 4 => (-1 : ℝ) ^ j •
        (((u 0 - a 0) ^ j / j.factorial) • quaternionDirac^[j] f u)) (euclideanClosedBall a t) := by
      have hF' := hF.mono hsub
      fun_prop
    exact (hc.integrableOn_compact (isCompact_euclideanClosedBall a t)).mono_set
      (euclideanBall_subset_euclideanClosedBall a t)

/-! ## Quaternion distributions [Bra76a, §3] -/

/-- `ℍ`-valued distributions on `ℝ⁴`. -/
abbrev QuaternionDistribution :=
  𝓓'(euclideanOpens 4, ℍ)

/-- `∂₀ + ∑ mᵢ ∂ᵢ₊₁`, `mᵢ` continuous linear maps of `ℍ`: left and right `D` at once. -/
def quaternionDistributionalDiracWith (m : Fin 3 → ℍ →L[ℝ] ℍ) :
    QuaternionDistribution →L[ℝ] QuaternionDistribution :=
  Distribution.lineDerivCLM (standardBasisVector 0) +
    ∑ i : Fin 3, (Distribution.mapCLM (m i)).comp
      (Distribution.lineDerivCLM (standardBasisVector i.succ))

/-- Left multiplication by `i`, `j`, `k`. -/
def quaternionUnitMulLeft (i : Fin 3) : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ (quaternionVector (standardBasisVector i)))

/-- Right multiplication by `i`, `j`, `k`. -/
def quaternionUnitMulRight (i : Fin 3) : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ (quaternionVector (standardBasisVector i)))

/-- **`DT = ∂₀T + i∂₁T + j∂₂T + k∂₃T`** on quaternion distributions [Bra76a, §3]. -/
def quaternionDistributionalDirac : QuaternionDistribution →L[ℝ] QuaternionDistribution :=
  quaternionDistributionalDiracWith quaternionUnitMulLeft

/-- **`TD = ∂₀T + (∂₁T)i + (∂₂T)j + (∂₃T)k`**. -/
def quaternionDistributionalRightDirac : QuaternionDistribution →L[ℝ] QuaternionDistribution :=
  quaternionDistributionalDiracWith quaternionUnitMulRight

/-- The quaternion Dirac delta, `φ ↦ φ(0)`. -/
def quaternionDelta : QuaternionDistribution :=
  Distribution.mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℍ)) (Distribution.delta 0)

/-- The distribution of an `ℍ`-valued function, `φ ↦ ∫ φ f`. -/
def quaternionOfFun (f : EuclideanPoint 4 → ℍ) : QuaternionDistribution :=
  Distribution.ofFun (euclideanOpens 4) f volume ⊤

theorem quaternionDistributionalDiracWith_apply (m : Fin 3 → ℍ →L[ℝ] ℍ)
    (T : QuaternionDistribution) (φ : 𝓓(euclideanOpens 4, ℝ)) :
    quaternionDistributionalDiracWith m T φ =
      -T (TestFunction.lineDerivCLM ℝ (standardBasisVector 0) φ) +
        ∑ i : Fin 3, m i (-T (TestFunction.lineDerivCLM ℝ (standardBasisVector i.succ) φ)) := by
  simp [quaternionDistributionalDiracWith, Distribution.lineDerivCLM_apply]

/-- `mapCLM` of a continuous linear map of the values, on a function. -/
theorem mapCLM_ofFun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (A : E →L[ℝ] F)
    {f : EuclideanPoint 4 → E} (hf : LocallyIntegrable f) :
    Distribution.mapCLM A (Distribution.ofFun (euclideanOpens 4) f volume ⊤) =
      Distribution.ofFun (euclideanOpens 4) (fun x => A (f x)) volume ⊤ := by
  have hAf : LocallyIntegrable (fun x => A (f x)) := by
    rw [← locallyIntegrableOn_univ]
    exact A.locallyIntegrableOn_comp (hf.locallyIntegrableOn _)
  ext φ : 1
  rw [Distribution.mapCLM_apply, Distribution.ofFun_apply (hf.locallyIntegrableOn _),
    Distribution.ofFun_apply (hAf.locallyIntegrableOn _),
    ← ContinuousLinearMap.integral_comp_comm _ (φ.integrable_smul (hf.locallyIntegrableOn _))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp

/-- `σ` passes through `∂₀ + ∑ mᵢ∂ᵢ₊₁` when it intertwines each `mᵢ` with `Mᵢ`. -/
theorem mapCLM_quaternionDistributionalDiracWith (m : Fin 3 → ℍ →L[ℝ] ℍ)
    (M : Fin 3 → EuclideanCliffordCoordinates 3 →L[ℝ] EuclideanCliffordCoordinates 3)
    (hm : ∀ i q, quaternionCornerCoord (m i q) = M i (quaternionCornerCoord q))
    (T : QuaternionDistribution) :
    Distribution.mapCLM quaternionCornerCoord (quaternionDistributionalDiracWith m T) =
      ckDistributionalDiracWith M (Distribution.mapCLM quaternionCornerCoord T) := by
  ext φ : 1
  rw [Distribution.mapCLM_apply, quaternionDistributionalDiracWith_apply,
    ckDistributionalDiracWith_apply]
  simp only [Distribution.mapCLM_apply, map_add, map_sum, map_neg, hm]

/-- A map of the coordinates commuting with each `Mᵢ` passes through `∂₀ + ∑ Mᵢ∂ᵢ₊₁`. -/
theorem mapCLM_ckDistributionalDiracWith_of_commute
    (M : Fin 3 → EuclideanCliffordCoordinates 3 →L[ℝ] EuclideanCliffordCoordinates 3)
    (W : EuclideanCliffordCoordinates 3 →L[ℝ] EuclideanCliffordCoordinates 3)
    (hW : ∀ i v, W (M i v) = M i (W v)) (T : CKDistribution 3) :
    Distribution.mapCLM W (ckDistributionalDiracWith M T) =
      ckDistributionalDiracWith M (Distribution.mapCLM W T) := by
  ext φ : 1
  rw [Distribution.mapCLM_apply, ckDistributionalDiracWith_apply, ckDistributionalDiracWith_apply]
  simp only [Distribution.mapCLM_apply, map_add, map_sum, map_neg, hW]

theorem mapCLM_quaternionCornerCoord_injective :
    Function.Injective (Distribution.mapCLM (Ω := euclideanOpens 4) (n := ⊤)
      quaternionCornerCoord) := by
  intro S T h
  ext φ : 1
  have h' := congrArg (fun U => U φ) h
  simp only [Distribution.mapCLM_apply] at h'
  exact quaternionCornerCoord_injective h'

/-- Left multiplication by `w = (1 − e_N)/2`, in coordinates. -/
def quaternionCornerIdemCoord : EuclideanCliffordCoordinates 3 →L[ℝ] EuclideanCliffordCoordinates 3 :=
  cliffordCoordinateMap (LinearMap.mulLeft ℝ quaternionCornerIdem)

theorem quaternionCornerIdemCoord_cliffordCoordinateMap
    (L : EuclideanCliffordAlgebra 3 →ₗ[ℝ] EuclideanCliffordAlgebra 3)
    (hL : ∀ a, L (quaternionCornerIdem * a) = quaternionCornerIdem * L a)
    (v : EuclideanCliffordCoordinates 3) :
    quaternionCornerIdemCoord (cliffordCoordinateMap L v) =
      cliffordCoordinateMap L (quaternionCornerIdemCoord v) := by
  obtain ⟨a, rfl⟩ := (𝔈 3).surjective v
  simp only [quaternionCornerIdemCoord, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply, hL]

/-- `σ ∘ g_{k+1}` is `w` times the library's `g_{k+1}`. -/
theorem quaternionCornerCoord_quaternionKernel (k : ℕ) (x : EuclideanPoint 4) :
    quaternionCornerCoord (quaternionKernel (k + 1) x) =
      quaternionCornerIdemCoord (𝔈 3 (ckPolyFundamentalSolution 3 k x)) := by
  rw [← quaternionCornerHom_ckPolyFundamentalSolution, quaternionCornerCoord_apply,
    quaternionCorner_quaternionCornerHom, quaternionCornerIdemCoord, cliffordCoordinateMap_apply,
    LinearMap.mulLeft_apply]

/-- **`g_k ∈ L¹_loc`** [Bra76a, §3 (iii)]. -/
theorem locallyIntegrable_quaternionKernel (k : ℕ) : LocallyIntegrable (quaternionKernel (k + 1)) := by
  have h : LocallyIntegrable (fun x => quaternionCornerCoord (quaternionKernel (k + 1) x)) := by
    simp only [quaternionCornerCoord_quaternionKernel]
    rw [← locallyIntegrableOn_univ]
    exact quaternionCornerIdemCoord.locallyIntegrableOn_comp
      ((locallyIntegrable_ckPolyFundamentalSolution k).locallyIntegrableOn _)
  have h' := quaternionCornerCoordInv.locallyIntegrableOn_comp (h.locallyIntegrableOn univ)
  rw [locallyIntegrableOn_univ] at h'
  simpa [Function.comp_def, quaternionCornerCoordInv_apply] using h'

theorem mapCLM_quaternionOfFun_quaternionKernel (k : ℕ) :
    Distribution.mapCLM quaternionCornerCoord (quaternionOfFun (quaternionKernel (k + 1))) =
      Distribution.mapCLM quaternionCornerIdemCoord (ckOfFun (ckPolyFundamentalSolution 3 k)) := by
  rw [quaternionOfFun, mapCLM_ofFun _ (locallyIntegrable_quaternionKernel k), ckOfFun,
    mapCLM_ofFun _ (locallyIntegrable_ckPolyFundamentalSolution k)]
  simp only [quaternionCornerCoord_quaternionKernel]

theorem mapCLM_quaternionCornerIdemCoord_ckDelta :
    Distribution.mapCLM quaternionCornerIdemCoord (ckDelta 3) =
      Distribution.mapCLM quaternionCornerCoord quaternionDelta := by
  ext φ : 1
  rw [Distribution.mapCLM_apply, ckDelta_apply, Distribution.mapCLM_apply, quaternionDelta,
    Distribution.mapCLM_apply, map_smul, quaternionCornerIdemCoord, cliffordCoordinateMap_apply,
    LinearMap.mulLeft_apply, mul_one]
  simp [quaternionCornerCoord_apply, quaternionCorner_one]

/-- The two hypotheses that make `∂₀ + ∑ mᵢ∂ᵢ₊₁` on `ℍ` the library's `∂₀ + ∑ Mᵢ∂ᵢ₊₁`. -/
structure QuaternionDiracPair (m : Fin 3 → ℍ →L[ℝ] ℍ)
    (M : Fin 3 → EuclideanCliffordCoordinates 3 →L[ℝ] EuclideanCliffordCoordinates 3) : Prop where
  corner : ∀ i q, quaternionCornerCoord (m i q) = M i (quaternionCornerCoord q)
  idem : ∀ i v, quaternionCornerIdemCoord (M i v) = M i (quaternionCornerIdemCoord v)

theorem quaternionDiracPair_left :
    QuaternionDiracPair quaternionUnitMulLeft (cliffordGeneratorCoordinateMap 3) where
  corner i q := by
    rw [quaternionCornerCoord_apply, quaternionCornerCoord_apply, cliffordGeneratorCoordinateMap,
      cliffordCoordinateMap_apply, LinearMap.mulLeft_apply, mul_quaternionCorner, quaternionCornerHom_ι]
    rfl
  idem i v := quaternionCornerIdemCoord_cliffordCoordinateMap _
    (fun a => by simp only [LinearMap.mulLeft_apply, ← mul_assoc,
      (commute_quaternionCornerIdem _).eq]) v

theorem quaternionDiracPair_right :
    QuaternionDiracPair quaternionUnitMulRight (cliffordGeneratorRightCoordinateMap 3) where
  corner i q := by
    rw [quaternionCornerCoord_apply, quaternionCornerCoord_apply, cliffordGeneratorRightCoordinateMap,
      cliffordCoordinateMap_apply, LinearMap.mulRight_apply, quaternionCorner_mul, quaternionCornerHom_ι]
    rfl
  idem i v := quaternionCornerIdemCoord_cliffordCoordinateMap _
    (fun a => by simp only [LinearMap.mulRight_apply, mul_assoc]) v

theorem mapCLM_quaternionDistributionalDiracWith_iterate {m : Fin 3 → ℍ →L[ℝ] ℍ}
    {M : Fin 3 → EuclideanCliffordCoordinates 3 →L[ℝ] EuclideanCliffordCoordinates 3}
    (hp : QuaternionDiracPair m M) (j : ℕ) (T : QuaternionDistribution) :
    Distribution.mapCLM quaternionCornerCoord ((quaternionDistributionalDiracWith m)^[j] T) =
      (ckDistributionalDiracWith M)^[j] (Distribution.mapCLM quaternionCornerCoord T) := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      mapCLM_quaternionDistributionalDiracWith m M hp.corner]

theorem mapCLM_ckDistributionalDiracWith_iterate_idem {m : Fin 3 → ℍ →L[ℝ] ℍ}
    {M : Fin 3 → EuclideanCliffordCoordinates 3 →L[ℝ] EuclideanCliffordCoordinates 3}
    (hp : QuaternionDiracPair m M) (j : ℕ) (T : CKDistribution 3) :
    Distribution.mapCLM quaternionCornerIdemCoord ((ckDistributionalDiracWith M)^[j] T) =
      (ckDistributionalDiracWith M)^[j] (Distribution.mapCLM quaternionCornerIdemCoord T) := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      mapCLM_ckDistributionalDiracWith_of_commute M _ hp.idem]

/-- `D_m g_{k+2} = g_{k+1}` once the library's `D_M g_{k+2} = g_{k+1}`. -/
theorem quaternionDistributionalDiracWith_quaternionKernel_succ {m : Fin 3 → ℍ →L[ℝ] ℍ}
    {M : Fin 3 → EuclideanCliffordCoordinates 3 →L[ℝ] EuclideanCliffordCoordinates 3}
    (hp : QuaternionDiracPair m M) (k : ℕ)
    (hM : ckDistributionalDiracWith M (ckOfFun (ckPolyFundamentalSolution 3 (k + 1))) =
      ckOfFun (ckPolyFundamentalSolution 3 k)) :
    quaternionDistributionalDiracWith m (quaternionOfFun (quaternionKernel (k + 2))) =
      quaternionOfFun (quaternionKernel (k + 1)) := by
  apply mapCLM_quaternionCornerCoord_injective
  rw [mapCLM_quaternionDistributionalDiracWith m M hp.corner, mapCLM_quaternionOfFun_quaternionKernel,
    mapCLM_quaternionOfFun_quaternionKernel, ← mapCLM_ckDistributionalDiracWith_of_commute M _ hp.idem,
    hM]

/-- `D_m^{k+1} g_{k+1} = δ` once the library's `D_M^{k+1} g_{k+1} = δ`. -/
theorem quaternionDistributionalDiracWith_iterate_quaternionKernel {m : Fin 3 → ℍ →L[ℝ] ℍ}
    {M : Fin 3 → EuclideanCliffordCoordinates 3 →L[ℝ] EuclideanCliffordCoordinates 3}
    (hp : QuaternionDiracPair m M) (k : ℕ)
    (hM : (ckDistributionalDiracWith M)^[k + 1] (ckOfFun (ckPolyFundamentalSolution 3 k)) =
      ckDelta 3) :
    (quaternionDistributionalDiracWith m)^[k + 1] (quaternionOfFun (quaternionKernel (k + 1))) =
      quaternionDelta := by
  apply mapCLM_quaternionCornerCoord_injective
  rw [mapCLM_quaternionDistributionalDiracWith_iterate hp, mapCLM_quaternionOfFun_quaternionKernel,
    ← mapCLM_ckDistributionalDiracWith_iterate_idem hp, hM, mapCLM_quaternionCornerIdemCoord_ckDelta]

/-- **`D g_{k+1} = g_k`** for `k ≥ 1`, as distributions on all of `ℝ⁴` [Bra76a, §3 (ii)]. -/
theorem quaternionDistributionalDirac_quaternionKernel_succ {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalDirac (quaternionOfFun (quaternionKernel (k + 1))) =
      quaternionOfFun (quaternionKernel k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact quaternionDistributionalDiracWith_quaternionKernel_succ quaternionDiracPair_left m
    (ckDistributionalDirac_ckPolyFundamentalSolution_succ m)

/-- **`g_{k+1} D = g_k`** for `k ≥ 1` [Bra76a, §3 (ii)]. -/
theorem quaternionDistributionalRightDirac_quaternionKernel_succ {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalRightDirac (quaternionOfFun (quaternionKernel (k + 1))) =
      quaternionOfFun (quaternionKernel k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact quaternionDistributionalDiracWith_quaternionKernel_succ quaternionDiracPair_right m
    (ckDistributionalRightDirac_ckPolyFundamentalSolution_succ m)

/-- **`Dᵏ g_k = δ`** for `k ≥ 1` [Bra76a, §3]: `g_k` is a fundamental solution of `Dᵏ`. -/
theorem quaternionDistributionalDirac_iterate_quaternionKernel {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalDirac^[k] (quaternionOfFun (quaternionKernel k)) = quaternionDelta := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact quaternionDistributionalDiracWith_iterate_quaternionKernel quaternionDiracPair_left m
    (ckDistributionalDirac_iterate_ckPolyFundamentalSolution m)

/-- **`g_k Dᵏ = δ`** for `k ≥ 1` [Bra76a, §3]. -/
theorem quaternionDistributionalRightDirac_iterate_quaternionKernel {k : ℕ} (hk : 0 < k) :
    quaternionDistributionalRightDirac^[k] (quaternionOfFun (quaternionKernel k)) =
      quaternionDelta := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact quaternionDistributionalDiracWith_iterate_quaternionKernel quaternionDiracPair_right m
    (ckDistributionalRightDirac_iterate_ckPolyFundamentalSolution m)

/-! ## The quaternion kernels off the origin -/

open Filter Topology
open scoped ContDiff

/-- **`∂ⱼ(ρ ∘ G) = ρ ∘ ∂ⱼG`** where `G` is differentiable. -/
theorem quaternionPartial_quaternionCornerHom (j : Fin 4)
    {G : EuclideanPoint 4 → EuclideanCliffordAlgebra 3} {x : EuclideanPoint 4}
    (hG : DifferentiableAt ℝ (fun y => 𝔈 3 (G y)) x) :
    quaternionPartial j (fun y => quaternionCornerHom (G y)) x =
      quaternionCornerHom (ckPartial j G x) := by
  have h : (fun y => quaternionCornerHom (G y)) = fun y => quaternionCornerCoordInv (𝔈 3 (G y)) := by
    funext y
    change _ = quaternionCornerHom ((𝔈 3).symm (𝔈 3 (G y)))
    rw [LinearEquiv.symm_apply_apply]
  rw [quaternionPartial, h, show (fun y => quaternionCornerCoordInv (𝔈 3 (G y))) =
      quaternionCornerCoordInv ∘ (fun y => 𝔈 3 (G y)) from rfl,
    (quaternionCornerCoordInv.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  rfl

/-- **`D(ρ ∘ G) = ρ ∘ DG`** where `G` is differentiable. -/
theorem quaternionDirac_quaternionCornerHom {G : EuclideanPoint 4 → EuclideanCliffordAlgebra 3}
    {x : EuclideanPoint 4} (hG : DifferentiableAt ℝ (fun y => 𝔈 3 (G y)) x) :
    quaternionDirac (fun y => quaternionCornerHom (G y)) x = quaternionCornerHom (ckPointDirac G x) := by
  simp only [quaternionDirac, ckPointDirac, quaternionPartial_quaternionCornerHom _ hG,
    Fin.sum_univ_three, map_add, map_mul, quaternionCornerHom_ι, standardBasisVector,
    Pi.single_apply]
  norm_num
  abel

/-- **`(ρ ∘ G)D = ρ ∘ GD`** where `G` is differentiable. -/
theorem quaternionRightDirac_quaternionCornerHom
    {G : EuclideanPoint 4 → EuclideanCliffordAlgebra 3} {x : EuclideanPoint 4}
    (hG : DifferentiableAt ℝ (fun y => 𝔈 3 (G y)) x) :
    quaternionRightDirac (fun y => quaternionCornerHom (G y)) x =
      quaternionCornerHom (ckPointRightDirac G x) := by
  simp only [quaternionRightDirac, ckPointRightDirac, quaternionPartial_quaternionCornerHom _ hG,
    Fin.sum_univ_three, map_add, map_mul, quaternionCornerHom_ι, standardBasisVector,
    Pi.single_apply]
  norm_num
  abel

/-- `g_{k+1} = ρ ∘ g_{k+1}`, the library's kernel read in `ℍ`. -/
theorem quaternionKernel_succ_eq (k : ℕ) :
    quaternionKernel (k + 1) = fun x => quaternionCornerHom (ckPolyFundamentalSolution 3 k x) :=
  funext fun x => (quaternionCornerHom_ckPolyFundamentalSolution k x).symm

/-- **`D g_{k+2} = g_{k+1}` off the origin** [Bra76a, §3 (ii)]. -/
theorem quaternionDirac_quaternionKernel_succ_succ (k : ℕ) {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionDirac (quaternionKernel (k + 2)) x = quaternionKernel (k + 1) x := by
  rw [quaternionKernel_succ_eq (k + 1), quaternionDirac_quaternionCornerHom
    (differentiableAt_ckPolyFundamentalSolution (k + 1) hx),
    ckPointDirac_ckPolyFundamentalSolution_succ k hx, quaternionCornerHom_ckPolyFundamentalSolution]

/-- **`g_{k+2} D = g_{k+1}` off the origin** [Bra76a, §3 (ii)]. -/
theorem quaternionRightDirac_quaternionKernel_succ_succ (k : ℕ) {x : EuclideanPoint 4}
    (hx : x ≠ 0) :
    quaternionRightDirac (quaternionKernel (k + 2)) x = quaternionKernel (k + 1) x := by
  rw [quaternionKernel_succ_eq (k + 1), quaternionRightDirac_quaternionCornerHom
    (differentiableAt_ckPolyFundamentalSolution (k + 1) hx),
    ckPointRightDirac_ckPolyFundamentalSolution_succ k hx,
    quaternionCornerHom_ckPolyFundamentalSolution]

/-- **`D g₁ = 0` off the origin**. -/
theorem quaternionDirac_quaternionKernel_one {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionDirac (quaternionKernel 1) x = 0 := by
  rw [quaternionKernel_succ_eq 0, quaternionDirac_quaternionCornerHom
    (differentiableAt_ckPolyFundamentalSolution 0 hx),
    ckPointDirac_ckPolyFundamentalSolution_zero hx, map_zero]

/-- **`Dᵏ g_k = 0` in `ℝ⁴ ∖ {0}`** [Bra76a, §3 (ii)], `k ≥ 1`. -/
theorem quaternionDirac_iterate_quaternionKernel (k : ℕ) {x : EuclideanPoint 4} (hx : x ≠ 0) :
    (quaternionDirac^[k + 1] (quaternionKernel (k + 1))) x = 0 := by
  induction k generalizing x with
  | zero => exact quaternionDirac_quaternionKernel_one hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hO : IsOpen ({0}ᶜ : Set (EuclideanPoint 4)) := isOpen_compl_singleton
    have heq : ∀ j : ℕ, ∀ y ∈ ({0}ᶜ : Set (EuclideanPoint 4)),
        (quaternionDirac^[j] (quaternionDirac (quaternionKernel (k + 2)))) y =
          (quaternionDirac^[j] (quaternionKernel (k + 1))) y := by
      intro j
      induction j with
      | zero => exact fun y hy => quaternionDirac_quaternionKernel_succ_succ k hy
      | succ j ihj =>
        intro y hy
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp only [quaternionDirac, quaternionPartial]
        rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hO.mem_nhds hy) ihj)]
    rw [heq (k + 1) x hx, ih hx]


/-- `x ↦ x̄ = x₀ − x₁i − x₂j − x₃k`, as a continuous linear map. -/
def quaternionConjPointCLM : EuclideanPoint 4 →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => star (quaternionPoint x)
      map_add' := fun x y => by ext <;> simp [quaternionPoint] <;> ring
      map_smul' := fun c x => by ext <;> simp [quaternionPoint] }

/-- **`g_k` is real-analytic in `ℝ⁴ ∖ {0}`** [Bra76a, §3 (i)]. -/
theorem analyticOnNhd_quaternionKernel (k : ℕ) :
    AnalyticOnNhd ℝ (quaternionKernel k) {x | x ≠ 0} := by
  intro x hx
  have hN : AnalyticAt ℝ (fun y : EuclideanPoint 4 => euclideanNormSq y) x := by
    simp only [euclideanNormSq]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt x).pow 2
  have h0 : AnalyticAt ℝ (fun y : EuclideanPoint 4 => y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).analyticAt x
  have hs : AnalyticAt ℝ (fun y : EuclideanPoint 4 =>
      y 0 ^ (k - 1) / ((k - 1).factorial : ℝ) / (2 * Real.pi ^ 2 * euclideanNormSq y ^ 2)) x :=
    ((h0.pow _).div_const).div (analyticAt_const.mul (hN.pow 2))
      (mul_ne_zero (by positivity) (pow_ne_zero 2 (euclideanNormSq_ne_zero hx)))
  exact hs.smul (quaternionConjPointCLM.analyticAt x)


/-- **`D g_k = g_{k−1}` in `ℝ⁴ ∖ {0}`** for `k > 1` [Bra76a, §3 (ii)]. -/
theorem quaternionDirac_quaternionKernel_of_one_lt {k : ℕ} (hk : 1 < k) {x : EuclideanPoint 4}
    (hx : x ≠ 0) : quaternionDirac (quaternionKernel k) x = quaternionKernel (k - 1) x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact quaternionDirac_quaternionKernel_succ_succ m hx

/-- **`g_k D = g_{k−1}` in `ℝ⁴ ∖ {0}`** for `k > 1` [Bra76a, §3 (ii)]. -/
theorem quaternionRightDirac_quaternionKernel_of_one_lt {k : ℕ} (hk : 1 < k)
    {x : EuclideanPoint 4} (hx : x ≠ 0) :
    quaternionRightDirac (quaternionKernel k) x = quaternionKernel (k - 1) x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact quaternionRightDirac_quaternionKernel_succ_succ m hx

/-- **`Dᵏ g_k = 0` in `ℝ⁴ ∖ {0}`** for `k ≥ 1` [Bra76a, §3 (ii)]. -/
theorem quaternionDirac_iterate_quaternionKernel_eq_zero {k : ℕ} (hk : 0 < k)
    {x : EuclideanPoint 4} (hx : x ≠ 0) : (quaternionDirac^[k] (quaternionKernel k)) x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact quaternionDirac_iterate_quaternionKernel m hx

/-! ## Lemma 7.1 -/

/-- **[Bra76a, Lemma 7.1]**: for `P` smooth and left monogenic, `x₀ᵐP/m!` is
left-`(m + 1)`-monogenic, from its `Cl_{0,3}` form `ckPointDirac_iterate_ckAxisMonomial_smul_eq_zero`
through the corner. -/
theorem quaternionDirac_iterate_smul_eq_zero (m : ℕ) {P : EuclideanPoint 4 → ℍ}
    (hP : ContDiff ℝ ∞ P) (hD : ∀ x, quaternionDirac P x = 0) :
    quaternionDirac^[m + 1] (fun x => (x 0 ^ m / m.factorial) • P x) = 0 := by
  funext x
  apply quaternionCorner_injective
  have h := congrFun (ckPointDirac_iterate_quaternionCorner (m + 1)
    (fun x => (x 0 ^ m / m.factorial) • P x)) x
  simp only [map_smul] at h
  rw [← h, show (fun y : EuclideanPoint 4 => (y 0 ^ m / (m.factorial : ℝ)) • quaternionCorner (P y)) =
      fun y => ckAxisMonomial m y • quaternionCorner (P y) from rfl,
    ckPointDirac_iterate_ckAxisMonomial_smul_eq_zero m
      (quaternionCornerCoord.contDiff.comp hP) fun y => by
        rw [ckPointDirac_quaternionCorner, hD y, map_zero]]
  simp

/-! ## Regularity, polyharmonicity, analyticity -/

/-- **[Bra76a, Corollary 4.1]**: a left-`(k)`-monogenic function is smooth, from its `Cl_{0,3}`
form `contDiffOn_of_ckPointDirac_iterate_eqOn_zero` through the corner. -/
theorem contDiffOn_of_quaternionDirac_iterate_eqOn_zero {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) : ContDiffOn ℝ ∞ f U := by
  have hσ := contDiffOn_of_ckPointDirac_iterate_eqOn_zero (n := 3) (by norm_num) hU
    (contDiffOn_quaternionCornerCoord hf) (eqOn_ckPointDirac_iterate_quaternionCorner hD)
  refine (quaternionCornerCoordInv.contDiff.comp_contDiffOn hσ).congr fun y _ => ?_
  simp only [Function.comp_apply, ← quaternionCornerCoord_apply, quaternionCornerCoordInv_apply]

/-- **[Bra76a, Theorem 9.1 (i)]**: a left-`(k)`-monogenic function is real-analytic, from its
`Cl_{0,3}` form `analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero` through the corner. -/
theorem analyticOnNhd_of_quaternionDirac_iterate_eqOn_zero {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) : AnalyticOnNhd ℝ f U := by
  have hD' : EqOn (ckPointDirac^[k] fun y => quaternionCorner (f y)) 0 U :=
    eqOn_ckPointDirac_iterate_quaternionCorner hD
  have ha := analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero (n := 3) (by norm_num) hU
    (contDiffOn_quaternionCornerCoord (contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD))
    hD'
  intro y hy
  refine (quaternionCornerCoordInv.analyticAt _).comp (ha y hy) |>.congr ?_
  exact Filter.Eventually.of_forall fun z => by
    simp only [Function.comp_apply, ← quaternionCornerCoord_apply, quaternionCornerCoordInv_apply]

/-- **The Laplacian** `Δf = ∑ⱼ ∂ⱼ²f` of `f : ℝ⁴ → ℍ`. -/
def quaternionLaplacian (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) : ℍ :=
  ∑ j : Fin 4, quaternionPartial j (quaternionPartial j f) x

/-- `∂ⱼ` preserves smoothness on an open set. -/
theorem contDiffOn_quaternionPartial {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : Fin 4) :
    ContDiffOn ℝ ∞ (quaternionPartial j f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- `∂ⱼ f(y)` depends only on the germ of `f` at `y`. -/
theorem quaternionPartial_congr_of_eventuallyEq {f g : EuclideanPoint 4 → ℍ} {y : EuclideanPoint 4}
    (h : f =ᶠ[𝓝 y] g) (j : Fin 4) : quaternionPartial j f y = quaternionPartial j g y := by
  rw [quaternionPartial, quaternionPartial, h.fderiv_eq]

/-- `D_q f(y)` depends only on the germ of `f` at `y`. -/
theorem quaternionDirac_congr_of_eventuallyEq {f g : EuclideanPoint 4 → ℍ} {y : EuclideanPoint 4}
    (h : f =ᶠ[𝓝 y] g) : quaternionDirac f y = quaternionDirac g y := by
  simp only [quaternionDirac, quaternionPartial_congr_of_eventuallyEq h]

/-- `Δ` preserves smoothness on an open set. -/
theorem contDiffOn_quaternionLaplacian {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (quaternionLaplacian f) U :=
  ContDiffOn.sum fun j _ =>
    contDiffOn_quaternionPartial hU (contDiffOn_quaternionPartial hU hf j) j

/-- `∂ⱼ(Φ σ f) = Φ σ ∂ⱼ f` where `f` is differentiable. -/
theorem smoothPartial_ckToVector_quaternionCorner (j : Fin 4) {f : EuclideanPoint 4 → ℍ}
    {x : EuclideanPoint 4} (hf : DifferentiableAt ℝ f x) :
    smoothPartial j (fun y => ckToVector 3 (quaternionCorner (f y))) x =
      ckToVector 3 (quaternionCorner (quaternionPartial j f x)) := by
  rw [smoothPartial_ckLinearMap (ckToVector 3) j (quaternionCornerCoord.differentiableAt.comp x hf),
    ckPartial_quaternionCorner]

/-- **`Δ(Φ σ f) = Φ σ Δf`** on `U` open, `f` smooth there: the Laplacian of `ℝ⁴` read through
`Φ ∘ σ`. -/
theorem smoothLaplacian_ckToVector_quaternionCorner {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : EuclideanPoint 4}
    (hx : x ∈ U) :
    smoothLaplacian (fun y => ckToVector 3 (quaternionCorner (f y))) x =
      ckToVector 3 (quaternionCorner (quaternionLaplacian f x)) := by
  have hc : ContDiffAt ℝ 2 (cliffordCoordinates fun y => ckToVector 3 (quaternionCorner (f y))) x := by
    have h : cliffordCoordinates (fun y => ckToVector 3 (quaternionCorner (f y))) =
        fun y => ckCoordinateMap (ckToVector 3) (quaternionCornerCoord (f y)) := by
      funext y; simp [cliffordCoordinates_apply, quaternionCornerCoord_apply]
    rw [h]
    exact ((ckCoordinateMap _).contDiff.comp_contDiffOn
      (quaternionCornerCoord.contDiff.comp_contDiffOn hf)).contDiffAt (hU.mem_nhds hx) |>.of_le
        (by simp)
  have hd : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  rw [smoothLaplacian_apply_eq_sum hc, quaternionLaplacian, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hev : smoothPartial j (fun y => ckToVector 3 (quaternionCorner (f y))) =ᶠ[𝓝 x]
      fun y => ckToVector 3 (quaternionCorner (quaternionPartial j f y)) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      smoothPartial_ckToVector_quaternionCorner j (hd y hy)
  rw [smoothPartial_congr_of_eventuallyEq j hev, smoothPartial_ckToVector_quaternionCorner j
    ((contDiffOn_quaternionPartial hU hf j).contDiffAt (hU.mem_nhds hx) |>.differentiableAt
      (by simp))]

/-- **`Δᵏ(Φ σ f) = Φ σ Δᵏf`** on `U` open, `f` smooth there. -/
theorem smoothLaplacian_iterate_ckToVector_quaternionCorner {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ)
    {x : EuclideanPoint 4} (hx : x ∈ U) :
    (smoothLaplacian^[k] fun y => ckToVector 3 (quaternionCorner (f y))) x =
      ckToVector 3 (quaternionCorner ((quaternionLaplacian^[k] f) x)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      smoothLaplacian_iterate_eqOn_of_eqOn hU
        (fun y hy => smoothLaplacian_ckToVector_quaternionCorner hU hf hy) k hx]
    exact ih (contDiffOn_quaternionLaplacian hU hf)

/-- **[Bra76a, Theorem 1.1]**: a left-`(k)`-monogenic function of class `C^{2k}` is polyharmonic,
`Δᵏf = 0`.  It is smooth (`contDiffOn_of_quaternionDirac_iterate_eqOn_zero`), and through
`Φ ∘ σ` this is `smoothLaplacian_iterate_ckToVector_eqOn_zero`. -/
theorem quaternionLaplacian_iterate_eqOn_zero {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ (2 * k : ℕ) f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) : EqOn (quaternionLaplacian^[k] f) 0 U := by
  have hs := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU
    (hf.of_le (by exact_mod_cast (show k ≤ 2 * k by omega))) hD
  have hD' : EqOn (ckPointDirac^[k] fun y => quaternionCorner (f y)) 0 U :=
    eqOn_ckPointDirac_iterate_quaternionCorner hD
  have hΔ := smoothLaplacian_iterate_ckToVector_eqOn_zero (n := 3) hU
    (contDiffOn_quaternionCornerCoord hs) hD'
  intro x hx
  have h := hΔ hx
  rw [smoothLaplacian_iterate_ckToVector_quaternionCorner hU hs k hx, Pi.zero_apply] at h
  have h1 : quaternionCorner ((quaternionLaplacian^[k] f) x) = quaternionCorner 0 :=
    ckToVector_injective (by rw [h, map_zero, map_zero])
  exact quaternionCorner_injective h1

end CliffordAnalysis

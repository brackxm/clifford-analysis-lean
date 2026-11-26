/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.EvenCliffordFourierClosedForms
public import CliffordAnalysis.Transform.CylindricalFourierKernel
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal

/-!
# The calculus of the Fourier–Bessel kernel

[BDeSS09, §§3–4.1].  The Fourier–Bessel kernel `J(x ∧ ξ)` of `Transform/FourierBesselKernel.lean` and,
more generally, the kernel `K_ν(x ∧ ξ) = Φ_ν(|x ∧ ξ|²) + Φ_{ν+1}(|x ∧ ξ|²)/(2(ν + 1)) (x ∧ ξ)` of any
order, as smooth functions of `x` and of `ξ` (`besselWedgeKernelSmooth`,
`besselWedgeKernelSmoothRight`), with their four Dirac operators, and the Bessel-exponential
function `E(⟨x, ξ⟩, x ∧ ξ) = e^{⟨x, ξ⟩} J(x ∧ ξ)` (`fourierBesselExponential`).

## Main results

* `sum_euclideanVec_mul_besselWedgeKernelDerivR_left`, `sum_besselWedgeKernelDerivR_mul_euclideanVec_right`
  — the left Dirac operator in `x` and the right one in `ξ` of `K_ν`; for `J`,
  `∂ₓ J = −ξ J` and `J ∂_ξ = −J x` (`sum_euclideanVec_mul_fourierBesselKernelDerivR_left`,
  `sum_fourierBesselKernelDerivR_mul_euclideanVec_right`).
* `sum_cliffordMulC_fderiv_fourierBesselExponential_left`,
  `sum_cliffordCoordMul_fderiv_fourierBesselExponential_right` — **(4)**, the Bessel-exponential
  function is left monogenic in `x` and right monogenic in `ξ`;
  `sum_cliffordMulC_fderiv_fourierBesselExponential_right` — **(7)** `∂_ξ E = 2xE`;
  `sum_cliffordCoordMul_fderiv_fourierBesselExponential_left` — `E ∂ₓ = 2Eξ`.
* `sum_cliffordMulC_fderiv_euclideanWedge` — **(5)**; `sum_fderiv_wedgeNormSq_smul`,
  `sum_fderiv_wedgeNorm_smul` — `∂ₓ|x ∧ ξ|² = 2ξ(x ∧ ξ)` and **(6)**;
  `sum_cliffordMulC_fderiv_besselExponentialForm` — the computation of p. 6 in Bessel functions.
* `laplacian_fourierBesselKernelSmooth`, `laplacian_fourierBesselKernelSmoothRight` — **Property 3**,
  the Helmholtz equations; `refined_fourierBesselKernelSmooth` — the refined equation of Remark 1.2;
  `laplacian_planeWaveSmooth` — the plane wave `e^{−i⟨x, ξ⟩}` satisfies it;
  `laplacian_besselWedgeKernelSmooth_zero`, `laplacian_cylKernelSmooth_zero_ne` — `(Δₓ + |ξ|²)K_ν` at
  `x = 0` is `−((m − 1)/(2(ν + 1)) − 1)|ξ|²`, so the cylindrical kernel `e^{x ∧ ξ} = K_{−1/2}` does not
  satisfy it for `m ≥ 3`.
* `hasSum_fourierBesselKernel` — **(8)**; `cliffordDagger_fourierBesselKernel` — **Property 4**;
  `fourierBesselKernel_of_parallel` — **Property 5**; `fourierBesselKernel_two_besselJ`,
  `fourierBesselKernel_two_cos_sin` — the kernel for `m = 2`.
* `axialExponential_zero_eq_besselJ` — the axial exponential function of [Som88] in Bessel functions.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The kernel of order `ν`: the other two Dirac operators -/

/-- `K_ν(ξ ∧ x) = K_ν(x ∧ (−ξ))`. -/
theorem besselWedgeKernelR_swap (ν : ℝ) (x ξ : E) :
    besselWedgeKernelR ν ξ x = besselWedgeKernelR ν x (-ξ) := by
  rw [besselWedgeKernelR, besselWedgeKernelR, wedgeNormSq_neg_right, wedgeNormSq_comm,
    euclideanWedge_swap, euclideanWedge_neg_right]

/-- `∑ⱼ eⱼ (eⱼ ∧ ξ) = (1 − m) ξ`. -/
theorem sum_euclideanVec_single_mul_euclideanWedge_single_left (ξ : E) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        euclideanWedge (EuclideanSpace.single j (1 : ℝ)) ξ =
      (1 - (m : ℝ)) • euclideanVec ξ := by
  have h : ∀ j, euclideanWedge (EuclideanSpace.single j (1 : ℝ)) ξ =
      -euclideanWedge ξ (EuclideanSpace.single j (1 : ℝ)) := fun j => euclideanWedge_swap ξ _
  simp_rw [h, mul_neg, Finset.sum_neg_distrib]
  rw [sum_euclideanVec_single_mul_euclideanWedge_single, ← neg_smul]
  congr 1; ring

/-- `∑ⱼ (x ∧ eⱼ) eⱼ = (1 − m) x`. -/
theorem sum_euclideanWedge_single_mul_euclideanVec_single_right (x : E) :
    ∑ j, euclideanWedge x (EuclideanSpace.single j (1 : ℝ)) *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (1 - (m : ℝ)) • euclideanVec x := by
  have h : ∀ j, euclideanWedge x (EuclideanSpace.single j (1 : ℝ)) =
      -euclideanWedge (EuclideanSpace.single j (1 : ℝ)) x := fun j => euclideanWedge_swap _ x
  simp_rw [h, neg_mul, Finset.sum_neg_distrib]
  rw [sum_euclideanWedge_single_mul_euclideanVec_single, ← neg_smul]
  congr 1; ring

/-- **The left Dirac operator of the kernel of order `ν` in `x`**:
`∑ⱼ eⱼ ∂_{xⱼ}K_ν(x ∧ ξ) = −ξ K_ν(x ∧ ξ) − ((m − 1)/(2(ν + 1)) − 1) Φ_{ν+1}(|x ∧ ξ|²) ξ`. -/
theorem sum_euclideanVec_mul_besselWedgeKernelDerivR_left {ν : ℝ} (hν : -1 < ν) (x ξ : E) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        besselWedgeKernelDerivR ν x ξ (EuclideanSpace.single j (1 : ℝ)) 0 =
      -(euclideanVec ξ * besselWedgeKernelR ν x ξ) -
        ((((m : ℝ) - 1) / (2 * (ν + 1)) - 1) * besselProfile (ν + 1) (wedgeNormSq x ξ)) •
          euclideanVec ξ := by
  have hD : ∀ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        besselWedgeKernelDerivR ν x ξ (EuclideanSpace.single j (1 : ℝ)) 0 =
      (-(besselProfile (ν + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1))) •
          (wedgeNormSqDeriv x ξ (EuclideanSpace.single j (1 : ℝ)) 0 •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
        (-(besselProfile (ν + 1 + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1 + 1)) /
            (2 * (ν + 1))) • ((wedgeNormSqDeriv x ξ (EuclideanSpace.single j (1 : ℝ)) 0 •
              euclideanVec (EuclideanSpace.single j (1 : ℝ))) * euclideanWedge x ξ) +
          (besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) •
            (euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
              euclideanWedge (EuclideanSpace.single j (1 : ℝ)) ξ) := fun j => by
    simp only [besselWedgeKernelDerivR, euclideanWedge_zero_right, add_zero, mul_add,
      smul_mul_assoc, mul_one, mul_smul_comm, smul_smul]
    congr 2; ring_nf
  simp_rw [hD, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_mul]
  rw [sum_wedgeNormSqDeriv_left_smul, sum_euclideanVec_single_mul_euclideanWedge_single_left,
    besselWedgeKernelR]
  have hv : (2 * ‖ξ‖ ^ 2) • euclideanVec x - (2 * ⟪x, ξ⟫) • euclideanVec ξ =
      (2 : ℝ) • (euclideanVec ξ * euclideanWedge x ξ) := by
    rw [euclideanVec_mul_euclideanWedge_right]; module
  rw [hv, smul_mul_assoc, mul_assoc, euclideanWedge_mul_self, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one]
  have hrec := besselProfile_wedge_recurrence hν (wedgeNormSq x ξ)
  have hν1 : ν + 1 ≠ 0 := by linarith
  have h2 : -(besselProfile (ν + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1)) * 2 =
      -(besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) := by field_simp; ring
  simp only [mul_add, mul_smul_comm, mul_one]
  rw [← hrec]
  linear_combination (norm := module) h2 • (euclideanVec ξ * euclideanWedge x ξ)

/-- **The right Dirac operator of the kernel of order `ν` in `ξ`**:
`∑ⱼ ∂_{ξⱼ}K_ν(x ∧ ξ) eⱼ = −K_ν(x ∧ ξ) x − ((m − 1)/(2(ν + 1)) − 1) Φ_{ν+1}(|x ∧ ξ|²) x`. -/
theorem sum_besselWedgeKernelDerivR_mul_euclideanVec_right {ν : ℝ} (hν : -1 < ν) (x ξ : E) :
    ∑ j, besselWedgeKernelDerivR ν x ξ 0 (EuclideanSpace.single j (1 : ℝ)) *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      -(besselWedgeKernelR ν x ξ * euclideanVec x) -
        ((((m : ℝ) - 1) / (2 * (ν + 1)) - 1) * besselProfile (ν + 1) (wedgeNormSq x ξ)) •
          euclideanVec x := by
  have hD : ∀ j, besselWedgeKernelDerivR ν x ξ 0 (EuclideanSpace.single j (1 : ℝ)) *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (-(besselProfile (ν + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1))) •
          (wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j (1 : ℝ)) •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
        (-(besselProfile (ν + 1 + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1 + 1)) /
            (2 * (ν + 1))) • (euclideanWedge x ξ *
              (wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j (1 : ℝ)) •
                euclideanVec (EuclideanSpace.single j (1 : ℝ)))) +
          (besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) •
            (euclideanWedge x (EuclideanSpace.single j (1 : ℝ)) *
              euclideanVec (EuclideanSpace.single j (1 : ℝ))) := fun j => by
    simp only [besselWedgeKernelDerivR, euclideanWedge_zero_left, zero_add, add_mul,
      smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
    congr 2; ring_nf
  simp_rw [hD, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum]
  rw [sum_wedgeNormSqDeriv_right_smul, sum_euclideanWedge_single_mul_euclideanVec_single_right,
    besselWedgeKernelR]
  have hv : (2 * ‖x‖ ^ 2) • euclideanVec ξ - (2 * ⟪x, ξ⟫) • euclideanVec x =
      (2 : ℝ) • (euclideanWedge x ξ * euclideanVec x) := by
    rw [euclideanWedge_mul_euclideanVec_left]; module
  rw [hv, mul_smul_comm, ← mul_assoc, euclideanWedge_mul_self, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  have hrec := besselProfile_wedge_recurrence hν (wedgeNormSq x ξ)
  have hν1 : ν + 1 ≠ 0 := by linarith
  have h2 : -(besselProfile (ν + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1)) * 2 =
      -(besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) := by field_simp; ring
  simp only [add_mul, smul_mul_assoc, one_mul]
  rw [← hrec]
  linear_combination (norm := module) h2 • (euclideanWedge x ξ * euclideanVec x)

/-! ## The Fourier–Bessel kernel -/

/-- `J(x ∧ ξ) ξ = ξ J(x ∧ (−ξ))`. -/
theorem fourierBesselKernelR_mul_euclideanVec (x ξ : E) :
    fourierBesselKernelR x ξ * euclideanVec ξ = euclideanVec ξ * fourierBesselKernelR x (-ξ) := by
  rw [fourierBesselKernelR, fourierBesselKernelR_neg_right, add_mul, mul_sub, smul_mul_assoc,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, mul_one,
    euclideanVec_right_mul_euclideanWedge, smul_neg, sub_neg_eq_add]

/-- `J(x ∧ ξ) x = x J(x ∧ (−ξ))`. -/
theorem fourierBesselKernelR_mul_euclideanVec_left (x ξ : E) :
    fourierBesselKernelR x ξ * euclideanVec x = euclideanVec x * fourierBesselKernelR x (-ξ) := by
  rw [fourierBesselKernelR, fourierBesselKernelR_neg_right, add_mul, mul_sub, smul_mul_assoc,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, mul_one,
    euclideanVec_left_mul_euclideanWedge, smul_neg, sub_neg_eq_add]

/-- **The left Dirac operator of the kernel in `x`**: `∑ⱼ eⱼ ∂_{xⱼ}J(x ∧ ξ) = −ξ J(x ∧ ξ)`. -/
theorem sum_euclideanVec_mul_fourierBesselKernelDerivR_left (hm : 2 ≤ m) (x ξ : E) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        fourierBesselKernelDerivR x ξ (EuclideanSpace.single j (1 : ℝ)) 0 =
      -(euclideanVec ξ * fourierBesselKernelR x ξ) := by
  simp only [fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR,
    fourierBesselKernelR_eq_besselWedgeKernelR]
  rw [sum_euclideanVec_mul_besselWedgeKernelDerivR_left (by linarith [fourierBesselIndex_ge hm]),
    cast_sub_one_div_fourierBesselIndex_sub_one hm, zero_mul, zero_smul, sub_zero]

/-- **The right Dirac operator of the kernel in `ξ`**: `∑ⱼ ∂_{ξⱼ}J(x ∧ ξ) eⱼ = −J(x ∧ ξ) x`. -/
theorem sum_fourierBesselKernelDerivR_mul_euclideanVec_right (hm : 2 ≤ m) (x ξ : E) :
    ∑ j, fourierBesselKernelDerivR x ξ 0 (EuclideanSpace.single j (1 : ℝ)) *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      -(fourierBesselKernelR x ξ * euclideanVec x) := by
  simp only [fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR,
    fourierBesselKernelR_eq_besselWedgeKernelR]
  rw [sum_besselWedgeKernelDerivR_mul_euclideanVec_right (by linarith [fourierBesselIndex_ge hm]),
    cast_sub_one_div_fourierBesselIndex_sub_one hm, zero_mul, zero_smul, sub_zero]

/-! ## The kernels as smooth functions of `x` and of `ξ` -/

/-- `x ↦ K_ν(x ∧ ξ)` in `ℂ_m`. -/
def besselWedgeKernelLeft (ν : ℝ) (ξ x : E) : CliffordCoordVec m :=
  cliffordC m (besselWedgeKernelR ν x ξ)

/-- `ξ ↦ K_ν(x ∧ ξ)` in `ℂ_m`. -/
def besselWedgeKernelRight (ν : ℝ) (x ξ : E) : CliffordCoordVec m :=
  cliffordC m (besselWedgeKernelR ν x ξ)

theorem contDiff_besselWedgeKernelLeft {ν : ℝ} (hν : -1 / 2 ≤ ν) (ξ : E) :
    ContDiff ℝ ∞ (besselWedgeKernelLeft (m := m) ν ξ) := by
  rw [show besselWedgeKernelLeft (m := m) ν ξ =
    (fun p : E × E => cliffordC m (besselWedgeKernelR ν p.1 p.2)) ∘ fun y => (y, ξ) from rfl]
  exact (hasTemperateGrowth_besselWedgeKernel (m := m) hν).1.comp
    (contDiff_id.prodMk contDiff_const)

theorem contDiff_besselWedgeKernelRight {ν : ℝ} (hν : -1 / 2 ≤ ν) (x : E) :
    ContDiff ℝ ∞ (besselWedgeKernelRight (m := m) ν x) := by
  rw [show besselWedgeKernelRight (m := m) ν x =
    (fun p : E × E => cliffordC m (besselWedgeKernelR ν p.1 p.2)) ∘ fun η => (x, η) from rfl]
  exact (hasTemperateGrowth_besselWedgeKernel (m := m) hν).1.comp
    (contDiff_const.prodMk contDiff_id)

theorem fderiv_besselWedgeKernelLeft {ν : ℝ} (hν : -1 / 2 ≤ ν) (ξ x v : E) :
    fderiv ℝ (besselWedgeKernelLeft (m := m) ν ξ) x v =
      cliffordC m (besselWedgeKernelDerivR ν x ξ v 0) := by
  have hK := (hasTemperateGrowth_besselWedgeKernel (m := m) hν).1.differentiable (by simp)
  have h := ((hK (x, ξ)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x ξ)).fderiv
  rw [show besselWedgeKernelLeft (m := m) ν ξ =
    (fun p : E × E => cliffordC m (besselWedgeKernelR ν p.1 p.2)) ∘ fun y => (y, ξ) from rfl, h,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, fderiv_besselWedgeKernel hν]

theorem fderiv_besselWedgeKernelRight {ν : ℝ} (hν : -1 / 2 ≤ ν) (x ξ v : E) :
    fderiv ℝ (besselWedgeKernelRight (m := m) ν x) ξ v =
      cliffordC m (besselWedgeKernelDerivR ν x ξ 0 v) := by
  have hK := (hasTemperateGrowth_besselWedgeKernel (m := m) hν).1.differentiable (by simp)
  have h := ((hK (x, ξ)).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right (𝕜 := ℝ) x ξ)).fderiv
  rw [show besselWedgeKernelRight (m := m) ν x =
    (fun p : E × E => cliffordC m (besselWedgeKernelR ν p.1 p.2)) ∘ fun η => (x, η) from rfl, h,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, fderiv_besselWedgeKernel hν]

/-- `x ↦ K_ν(x ∧ ξ)` as a smooth function. -/
def besselWedgeKernelSmooth {ν : ℝ} (hν : -1 / 2 ≤ ν) (ξ : E) : cliffordSmoothFun m :=
  ⟨besselWedgeKernelLeft ν ξ, contDiff_besselWedgeKernelLeft hν ξ⟩

/-- `ξ ↦ K_ν(x ∧ ξ)` as a smooth function. -/
def besselWedgeKernelSmoothRight {ν : ℝ} (hν : -1 / 2 ≤ ν) (x : E) : cliffordSmoothFun m :=
  ⟨besselWedgeKernelRight ν x, contDiff_besselWedgeKernelRight hν x⟩

@[simp]
theorem besselWedgeKernelSmooth_apply {ν : ℝ} (hν : -1 / 2 ≤ ν) (ξ x : E) :
    besselWedgeKernelSmooth (m := m) hν ξ x = cliffordC m (besselWedgeKernelR ν x ξ) := rfl

@[simp]
theorem besselWedgeKernelSmoothRight_apply {ν : ℝ} (hν : -1 / 2 ≤ ν) (x ξ : E) :
    besselWedgeKernelSmoothRight (m := m) hν x ξ = cliffordC m (besselWedgeKernelR ν x ξ) := rfl

/-- `ξ ↦ K_ν(x ∧ ξ)` is `η ↦ K_ν(η ∧ (−x))`. -/
theorem besselWedgeKernelSmoothRight_eq {ν : ℝ} (hν : -1 / 2 ≤ ν) (x : E) :
    besselWedgeKernelSmoothRight (m := m) hν x = besselWedgeKernelSmooth hν (-x) :=
  cliffordSmoothFun.ext fun ξ => by
    simp only [besselWedgeKernelSmoothRight_apply, besselWedgeKernelSmooth_apply]
    rw [besselWedgeKernelR_swap ν ξ x]

/-- **The left Dirac operator in `x` of the kernel of order `ν`**:
`∂ₓ K_ν(x ∧ ξ) = −ξ K_ν(x ∧ ξ) − ((m − 1)/(2(ν + 1)) − 1) Φ_{ν+1}(|x ∧ ξ|²) ξ`. -/
theorem smoothDiracWeylC_dirac_besselWedgeKernelSmooth {ν : ℝ} (hν : -1 / 2 ≤ ν) (ξ x : E) :
    (smoothDiracWeylC m).dirac (besselWedgeKernelSmooth hν ξ) x =
      -cliffordC m (euclideanVec ξ * besselWedgeKernelR ν x ξ) -
        ((((m : ℝ) - 1) / (2 * (ν + 1)) - 1) * besselProfile (ν + 1) (wedgeNormSq x ξ)) •
          cliffordC m (euclideanVec ξ) := by
  rw [smoothDiracWeylC_dirac_apply]
  have h : ∀ j, cliffordMulC (euclideanCliffordGenerator j)
      (fderiv ℝ (besselWedgeKernelSmooth hν ξ) x (unitVec j)) =
      cliffordC m (euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        besselWedgeKernelDerivR ν x ξ (EuclideanSpace.single j (1 : ℝ)) 0) := fun j => by
    rw [show (besselWedgeKernelSmooth hν ξ : E → CliffordCoordVec m) =
      besselWedgeKernelLeft ν ξ from rfl, fderiv_besselWedgeKernelLeft hν, cliffordMulC_cliffordC,
      euclideanVec_single]
  simp_rw [h, ← map_sum]
  rw [sum_euclideanVec_mul_besselWedgeKernelDerivR_left (by linarith), map_sub, map_neg, map_smul]

/-- `∂ₓ J(x ∧ ξ) = −ξ J(x ∧ ξ)`, the Fourier–Bessel kernel as a smooth function of `x`. -/
theorem smoothDiracWeylC_dirac_fourierBesselKernelSmooth (hm : 2 ≤ m) (ξ x : E) :
    (smoothDiracWeylC m).dirac (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) x =
      -cliffordC m (euclideanVec ξ * fourierBesselKernelR x ξ) := by
  rw [smoothDiracWeylC_dirac_besselWedgeKernelSmooth, cast_sub_one_div_fourierBesselIndex_sub_one hm,
    zero_mul, zero_smul, sub_zero, fourierBesselKernelR_eq_besselWedgeKernelR]

/-! ## The Helmholtz equations -/

/-- `∑ⱼ aⱼ g′(x) eⱼ = g′(x) a`. -/
theorem sum_coord_smul_fderiv (g : cliffordSmoothFun m) (x a : E) :
    ∑ j, (a j : ℂ) • fderiv ℝ g x (unitVec j) = fderiv ℝ g x a := by
  conv_rhs => rw [← sum_coord_smul_unitVec a]
  rw [map_sum]
  simp only [map_smul, Complex.coe_smul]

/-- **`∂(a g) = −a ∂g − 2 ⟨a, ∂⟩g`** for a constant vector `a`. -/
theorem smoothDiracWeylC_dirac_cliffordOpC_vec (a : E) (g : cliffordSmoothFun m) (x : E) :
    (smoothDiracWeylC m).dirac (smoothCliffordOpC (euclideanVec a) g) x =
      -cliffordMulC (euclideanVec a) ((smoothDiracWeylC m).dirac g x) -
        (2 : ℂ) • fderiv ℝ g x a := by
  rw [smoothDiracWeylC_dirac_apply, smoothDiracWeylC_dirac_apply, ← sum_coord_smul_fderiv,
    Finset.smul_sum, map_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : fderiv ℝ (smoothCliffordOpC (euclideanVec a) g) x (unitVec j) =
      cliffordMulC (euclideanVec a) (fderiv ℝ g x (unitVec j)) :=
    smoothFun_fderiv_cliffordMulC_apply _ g x _
  have hanti : euclideanCliffordGenerator j * euclideanVec a =
      -(euclideanVec a * euclideanCliffordGenerator j) + algebraMap ℝ _ (-2 * a j) := by
    have h := euclideanVec_mul_add_mul (EuclideanSpace.single j (1 : ℝ)) a
    rw [euclideanVec_single, EuclideanSpace.inner_single_left] at h
    simp only [map_one, one_mul] at h
    rw [← h]; abel
  rw [hd, ← ContinuousLinearMap.comp_apply, cliffordMulC_mul, hanti, cliffordMulC_add,
    cliffordMulC_neg, ← cliffordMulC_mul, Algebra.algebraMap_eq_smul_one, cliffordMulC_smul,
    cliffordMulC_one]
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_smul]
  push_cast
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2; ring

/-- `x ∧ ξ` and `|x ∧ ξ|²` do not change along `ξ`: the derivative of `K_ν(x ∧ ξ)` in `x` in the
direction `ξ` vanishes, `⟨ξ, ∂ₓ⟩ K_ν(x ∧ ξ) = 0`. -/
theorem besselWedgeKernelDerivR_self (ν : ℝ) (x ξ : E) :
    besselWedgeKernelDerivR ν x ξ ξ 0 = 0 := by
  have hD : wedgeNormSqDeriv x ξ ξ 0 = 0 := by
    simp only [wedgeNormSqDeriv, inner_zero_right, real_inner_comm ξ x,
      real_inner_self_eq_norm_sq]
    ring
  have hw : euclideanWedge ξ ξ = 0 := by
    have h := euclideanWedge_swap ξ ξ
    have : (2 : ℝ) • euclideanWedge ξ ξ = 0 := by rw [two_smul]; nth_rw 1 [h]; abel
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  simp [besselWedgeKernelDerivR, hD, hw, euclideanWedge_zero_right]

theorem fderiv_besselWedgeKernelSmooth_self {ν : ℝ} (hν : -1 / 2 ≤ ν) (ξ x : E) :
    fderiv ℝ (besselWedgeKernelSmooth (m := m) hν ξ) x ξ = 0 := by
  rw [show (besselWedgeKernelSmooth (m := m) hν ξ : E → CliffordCoordVec m) =
    besselWedgeKernelLeft ν ξ from rfl, fderiv_besselWedgeKernelLeft hν,
    besselWedgeKernelDerivR_self, map_zero]

/-- `∂ₓ J = −ξ J` as smooth functions. -/
theorem smoothDiracWeylC_dirac_fourierBesselKernelSmooth_eq (hm : 2 ≤ m) (ξ : E) :
    (smoothDiracWeylC m).dirac (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) =
      smoothCliffordOpC (euclideanVec (-ξ)) (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) :=
  cliffordSmoothFun.ext fun x => by
    rw [smoothDiracWeylC_dirac_fourierBesselKernelSmooth hm, smoothCliffordOpC_apply,
      besselWedgeKernelSmooth_apply, cliffordMulC_cliffordC, euclideanVec_neg, neg_mul, map_neg,
      fourierBesselKernelR_eq_besselWedgeKernelR]

/-- `(ξ ξ) = −|ξ|²` in `ℂ_m`. -/
theorem cliffordMulC_euclideanVec_mul_self (ξ : E) (w : CliffordCoordVec m) :
    cliffordMulC (euclideanVec ξ) (cliffordMulC (euclideanVec ξ) w) = -((‖ξ‖ ^ 2 : ℝ) : ℂ) • w := by
  rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, euclideanVec_mul_self,
    Algebra.algebraMap_eq_smul_one, cliffordMulC_smul, cliffordMulC_one]
  simp

/-- **Property 3**: `(Δₓ + |ξ|²)[J(x ∧ ξ)] = 0`. -/
theorem laplacian_fourierBesselKernelSmooth (hm : 2 ≤ m) (ξ x : E) :
    (smoothDiracWeylC m).laplacian (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) x +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ x = 0 := by
  set K := besselWedgeKernelSmooth (m := m) (fourierBesselIndex_ge hm) ξ with hK
  have hlap : (smoothDiracWeylC m).laplacian K = -((smoothDiracWeylC m).dirac
      ((smoothDiracWeylC m).dirac K)) := by
    rw [← neg_neg (smoothDiracWeylC m).laplacian, ← (smoothDiracWeylC m).dirac_mul_dirac]; rfl
  rw [hlap, cliffordSmoothFun.neg_apply, smoothDiracWeylC_dirac_fourierBesselKernelSmooth_eq hm,
    smoothDiracWeylC_dirac_cliffordOpC_vec, smoothDiracWeylC_dirac_fourierBesselKernelSmooth_eq hm,
    smoothCliffordOpC_apply, euclideanVec_neg, cliffordMulC_neg, map_neg,
    fderiv_besselWedgeKernelSmooth_self]
  simp only [neg_apply, map_neg, neg_neg, cliffordMulC_euclideanVec_mul_self, neg_zero, smul_zero,
    sub_zero, hK]
  simp

/-- **Property 3**: `(Δ_ξ + |x|²)[J(x ∧ ξ)] = 0`. -/
theorem laplacian_fourierBesselKernelSmoothRight (hm : 2 ≤ m) (x ξ : E) :
    (smoothDiracWeylC m).laplacian (besselWedgeKernelSmoothRight (fourierBesselIndex_ge hm) x) ξ +
      ((‖x‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmoothRight (fourierBesselIndex_ge hm) x ξ = 0 := by
  rw [besselWedgeKernelSmoothRight_eq]
  simpa only [norm_neg] using laplacian_fourierBesselKernelSmooth hm (-x) ξ

/-! ## The derivatives of `x ∧ ξ`, `|x ∧ ξ|²` and `|x ∧ ξ|` -/

theorem differentiable_wedgeNormSq_left (ξ : E) :
    Differentiable ℝ fun y : E => wedgeNormSq y ξ := by
  unfold wedgeNormSq
  exact ((differentiable_id.norm_sq ℝ).mul_const _).sub
    ((differentiable_id.inner ℝ (differentiable_const ξ)).pow 2)

/-- The derivative of `x ↦ |x ∧ ξ|²`. -/
theorem fderiv_wedgeNormSq_left (ξ x v : E) :
    fderiv ℝ (fun y : E => wedgeNormSq y ξ) x v = wedgeNormSqDeriv x ξ v 0 := by
  have hℓ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 := ((differentiable_wedgeNormSq_left ξ) (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hℓ
  simp only [zero_smul, add_zero] at h1
  have h2 := hasDerivAt_wedgeNormSq_line x ξ v 0
  simp only [smul_zero, add_zero] at h2
  exact h1.unique h2

/-- The derivative of `x ↦ x ∧ ξ`. -/
theorem fderiv_cliffordC_euclideanWedge_left (ξ x v : E) :
    fderiv ℝ (fun y : E => cliffordC m (euclideanWedge y ξ)) x v =
      cliffordC m (euclideanWedge v ξ) := by
  have h : (fun y : E => cliffordC m (euclideanWedge y ξ)) = (euclideanWedgeCL m).flip ξ :=
    funext fun y => rfl
  rw [h, ContinuousLinearMap.fderiv]; rfl

/-- **(5)**: `∂ₓ[x ∧ ξ] = ∂ₓ[x ξ + ⟨x, ξ⟩] = −m ξ + ξ = (1 − m) ξ`. -/
theorem sum_cliffordMulC_fderiv_euclideanWedge (ξ x : E) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y : E => cliffordC m (euclideanWedge y ξ)) x (unitVec j)) =
      cliffordC m ((1 - (m : ℝ)) • euclideanVec ξ) := by
  simp_rw [fderiv_cliffordC_euclideanWedge_left, cliffordMulC_cliffordC, ← map_sum,
    ← euclideanVec_single]
  rw [sum_euclideanVec_single_mul_euclideanWedge_single_left]

/-- `∑ⱼ eⱼ eⱼ ξ = −m ξ`. -/
theorem sum_euclideanVec_single_mul_single_mul (ξ : E) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        (euclideanVec (EuclideanSpace.single j (1 : ℝ)) * euclideanVec ξ) =
      (-(m : ℝ)) • euclideanVec ξ := by
  simp_rw [← mul_assoc, euclideanVec_single, euclideanCliffordGenerator_sq, neg_one_mul,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, neg_smul]

/-- `∑ⱼ ξⱼ eⱼ = ξ`: `∂ₓ⟨x, ξ⟩ = ξ`. -/
theorem sum_inner_single_smul_euclideanVec (ξ : E) :
    ∑ j, ⟪EuclideanSpace.single j (1 : ℝ), ξ⟫ • euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      euclideanVec ξ := by
  simp_rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  exact sum_smul_euclideanVec_single ξ

/-- **The derivative of `|x ∧ ξ|²`, p. 6**: `∂ₓ[|x ∧ ξ|²] = 2x|ξ|² − 2⟨x, ξ⟩ξ
= −2ξ(ξx + ⟨x, ξ⟩) = −2ξ(ξ ∧ x) = 2ξ(x ∧ ξ)`. -/
theorem sum_fderiv_wedgeNormSq_smul (ξ x : E) :
    ∑ j, fderiv ℝ (fun y : E => wedgeNormSq y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (2 * ‖ξ‖ ^ 2) • euclideanVec x - (2 * ⟪x, ξ⟫) • euclideanVec ξ ∧
    (2 * ‖ξ‖ ^ 2) • euclideanVec x - (2 * ⟪x, ξ⟫) • euclideanVec ξ =
      (-2 : ℝ) • (euclideanVec ξ * (euclideanVec ξ * euclideanVec x + algebraMap ℝ _ ⟪x, ξ⟫)) ∧
    (-2 : ℝ) • (euclideanVec ξ * (euclideanVec ξ * euclideanVec x + algebraMap ℝ _ ⟪x, ξ⟫)) =
      (-2 : ℝ) • (euclideanVec ξ * euclideanWedge ξ x) ∧
    (-2 : ℝ) • (euclideanVec ξ * euclideanWedge ξ x) =
      (2 : ℝ) • (euclideanVec ξ * euclideanWedge x ξ) := by
  have h2 : euclideanWedge ξ x = euclideanVec ξ * euclideanVec x + algebraMap ℝ _ ⟪x, ξ⟫ := by
    rw [euclideanWedge_eq, real_inner_comm]
  refine ⟨?_, ?_, by rw [h2], ?_⟩
  · simp_rw [fderiv_wedgeNormSq_left]
    exact sum_wedgeNormSqDeriv_left_smul x ξ
  · rw [← h2, euclideanWedge_swap, mul_neg, euclideanVec_mul_euclideanWedge_right]; module
  · rw [euclideanWedge_swap, mul_neg, smul_neg, ← neg_smul]; norm_num

/-- **`∂ₓ[|x ∧ ξ|²] = 2|x ∧ ξ| ∂ₓ[|x ∧ ξ|]` and (6)** `∂ₓ[|x ∧ ξ|] = ξ(x ∧ ξ)/|x ∧ ξ|`, where
`|x ∧ ξ| > 0`. -/
theorem sum_fderiv_wedgeNorm_smul {ξ x : E} (hw : 0 < wedgeNormSq x ξ) :
    ∑ j, fderiv ℝ (fun y : E => wedgeNormSq y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (2 * wedgeNorm x ξ) • ∑ j, fderiv ℝ (fun y : E => wedgeNorm y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) ∧
    ∑ j, fderiv ℝ (fun y : E => wedgeNorm y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (wedgeNorm x ξ)⁻¹ • (euclideanVec ξ * euclideanWedge x ξ) := by
  have hd := ((differentiable_wedgeNormSq_left (m := m) ξ) x).hasFDerivAt.sqrt hw.ne'
  have hn : 0 < wedgeNorm x ξ := Real.sqrt_pos.2 hw
  have hsq : ∀ v, fderiv ℝ (fun y : E => wedgeNorm y ξ) x v =
      (1 / (2 * wedgeNorm x ξ)) * fderiv ℝ (fun y : E => wedgeNormSq y ξ) x v := fun v => by
    rw [show (fun y : E => wedgeNorm y ξ) = fun y => √(wedgeNormSq y ξ) from rfl, hd.fderiv]
    rfl
  have h1 : ∑ j, fderiv ℝ (fun y : E => wedgeNormSq y ξ) x (unitVec j) •
      euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (2 * wedgeNorm x ξ) • ∑ j, fderiv ℝ (fun y : E => wedgeNorm y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsq, smul_smul]
    congr 1
    field_simp
  refine ⟨h1, ?_⟩
  have h2 := (sum_fderiv_wedgeNormSq_smul ξ x)
  rw [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2] at h1
  rw [eq_inv_smul_iff₀ hn.ne']
  have h3 : (2 : ℝ) • (wedgeNorm x ξ • ∑ j, fderiv ℝ (fun y : E => wedgeNorm y ξ) x (unitVec j) •
      euclideanVec (EuclideanSpace.single j (1 : ℝ))) =
      (2 : ℝ) • (euclideanVec ξ * euclideanWedge x ξ) := by
    rw [smul_smul]; exact h1.symm
  exact smul_right_injective _ two_ne_zero h3

/-! ## The refined equation (Remark 1.2) -/

/-- `ξ ∧ eⱼ = ξ eⱼ + ξⱼ`. -/
theorem euclideanWedge_single_right_eq (ξ : E) (j : Fin m) :
    euclideanWedge ξ (EuclideanSpace.single j (1 : ℝ)) =
      euclideanVec ξ * euclideanCliffordGenerator j + algebraMap ℝ _ (ξ j) := by
  rw [euclideanWedge_eq, euclideanVec_single, EuclideanSpace.inner_single_right]
  simp

/-- **Remark 1.2, the refined equation**: `(−(ξ ∧ ∂ₓ) + |ξ|²)[J(x ∧ ξ)] = 0`, with
`ξ ∧ ∂ₓ = ∑ⱼ (ξ ∧ eⱼ) ∂ⱼ`. -/
theorem refined_fourierBesselKernelSmooth (hm : 2 ≤ m) (ξ x : E) :
    -∑ j, cliffordMulC (euclideanWedge ξ (EuclideanSpace.single j (1 : ℝ)))
        (fderiv ℝ (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) x (unitVec j)) +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ x = 0 := by
  set K := besselWedgeKernelSmooth (m := m) (fourierBesselIndex_ge hm) ξ with hK
  have h : ∑ j, cliffordMulC (euclideanWedge ξ (EuclideanSpace.single j (1 : ℝ)))
      (fderiv ℝ K x (unitVec j)) =
      cliffordMulC (euclideanVec ξ) ((smoothDiracWeylC m).dirac K x) + fderiv ℝ K x ξ := by
    rw [smoothDiracWeylC_dirac_apply, map_sum, ← sum_coord_smul_fderiv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [euclideanWedge_single_right_eq, cliffordMulC_add, Algebra.algebraMap_eq_smul_one,
      cliffordMulC_smul, cliffordMulC_one, ← cliffordMulC_mul]
    simp [Complex.coe_smul]
  rw [h, fderiv_besselWedgeKernelSmooth_self, add_zero, hK,
    smoothDiracWeylC_dirac_fourierBesselKernelSmooth hm, map_neg, ← cliffordMulC_cliffordC,
    cliffordMulC_euclideanVec_mul_self]
  simp [fourierBesselKernelR_eq_besselWedgeKernelR]

/-! ## The Laplacian of the kernel of order `ν` at the origin -/

theorem contDiff_wedgeNormSq_left (ξ : E) : ContDiff ℝ ∞ fun y : E => wedgeNormSq y ξ := by
  unfold wedgeNormSq
  exact ((contDiff_id.norm_sq ℝ).mul contDiff_const).sub ((contDiff_id.inner ℝ contDiff_const).pow 2)

/-- `x ↦ Φ_{ν+1}(|x ∧ ξ|²) ξ`. -/
def besselWedgeProfile (ν : ℝ) (ξ x : E) : CliffordCoordVec m :=
  besselProfile (ν + 1) (wedgeNormSq x ξ) • cliffordC m (euclideanVec ξ)

theorem contDiff_besselWedgeProfile {ν : ℝ} (hν : -1 < ν) (ξ : E) :
    ContDiff ℝ ∞ (besselWedgeProfile (m := m) ν ξ) := by
  rw [show besselWedgeProfile (m := m) ν ξ = fun x =>
    (besselProfile (ν + 1) ∘ fun y => wedgeNormSq y ξ) x • cliffordC m (euclideanVec ξ) from rfl]
  exact ((contDiff_besselProfile (by linarith)).comp (contDiff_wedgeNormSq_left ξ)).smul
    contDiff_const

/-- `x ↦ Φ_{ν+1}(|x ∧ ξ|²) ξ` as a smooth function. -/
def besselWedgeProfileSmooth {ν : ℝ} (hν : -1 < ν) (ξ : E) : cliffordSmoothFun m :=
  ⟨besselWedgeProfile ν ξ, contDiff_besselWedgeProfile hν ξ⟩

theorem besselWedgeProfileSmooth_apply {ν : ℝ} (hν : -1 < ν) (ξ x : E) :
    besselWedgeProfileSmooth (m := m) hν ξ x =
      besselProfile (ν + 1) (wedgeNormSq x ξ) • cliffordC m (euclideanVec ξ) := rfl

/-- The derivative of `Φ_{ν+1}(|x ∧ ξ|²) ξ` vanishes at the origin. -/
theorem fderiv_besselWedgeProfileSmooth_zero {ν : ℝ} (hν : -1 < ν) (ξ v : E) :
    fderiv ℝ (besselWedgeProfileSmooth (m := m) hν ξ) 0 v = 0 := by
  have hq := ((differentiable_wedgeNormSq_left (m := m) ξ) 0).hasFDerivAt
  have hφ := HasDerivAt.comp_hasFDerivAt (f := fun y : E => wedgeNormSq y ξ) (0 : E)
    (hasDerivAt_besselProfile (μ := ν + 1) (by linarith) ((fun y : E => wedgeNormSq y ξ) 0)) hq
  rw [show (besselWedgeProfileSmooth (m := m) hν ξ : E → CliffordCoordVec m) =
    fun x => (besselProfile (ν + 1) ∘ fun y : E => wedgeNormSq y ξ) x •
      cliffordC m (euclideanVec ξ) from rfl, (hφ.smul_const (cliffordC m (euclideanVec ξ))).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    fderiv_wedgeNormSq_left]
  simp [wedgeNormSqDeriv]

/-- `K_ν(0 ∧ ξ) = 1`. -/
theorem besselWedgeKernelR_zero_left {ν : ℝ} (hν : -1 < ν) (ξ : E) :
    besselWedgeKernelR ν (0 : E) ξ = 1 := by
  simp [besselWedgeKernelR, wedgeNormSq, euclideanWedge_zero_left, besselProfile_zero hν]

/-- **The Laplacian of `K_ν(x ∧ ξ)` at `x = 0`**: `(Δₓ + |ξ|²)[K_ν(x ∧ ξ)]_{x=0}
= −((m − 1)/(2(ν + 1)) − 1)|ξ|²`. -/
theorem laplacian_besselWedgeKernelSmooth_zero {ν : ℝ} (hν : -1 / 2 ≤ ν) (ξ : E) :
    (smoothDiracWeylC m).laplacian (besselWedgeKernelSmooth hν ξ) 0 +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmooth hν ξ 0 =
      (-((((m : ℝ) - 1) / (2 * (ν + 1)) - 1) * ‖ξ‖ ^ 2) : ℂ) • cliffordC m 1 := by
  have hν' : -1 < ν := by linarith
  set K := besselWedgeKernelSmooth (m := m) hν ξ with hK
  set c : ℝ := ((m : ℝ) - 1) / (2 * (ν + 1)) - 1 with hc
  have hdir : (smoothDiracWeylC m).dirac K = smoothCliffordOpC (euclideanVec (-ξ)) K -
      (c : ℂ) • besselWedgeProfileSmooth hν' ξ := cliffordSmoothFun.ext fun x => by
    rw [hK, smoothDiracWeylC_dirac_besselWedgeKernelSmooth, cliffordSmoothFun.sub_apply,
      cliffordSmoothFun.smul_apply, smoothCliffordOpC_apply, besselWedgeKernelSmooth_apply,
      cliffordMulC_cliffordC, besselWedgeProfileSmooth_apply, euclideanVec_neg, neg_mul, map_neg,
      Complex.coe_smul, smul_smul, hc]
  have hlap : (smoothDiracWeylC m).laplacian K = -((smoothDiracWeylC m).dirac
      ((smoothDiracWeylC m).dirac K)) := by
    rw [← neg_neg (smoothDiracWeylC m).laplacian, ← (smoothDiracWeylC m).dirac_mul_dirac]; rfl
  have hP : (smoothDiracWeylC m).dirac (besselWedgeProfileSmooth (m := m) hν' ξ) 0 = 0 := by
    rw [smoothDiracWeylC_dirac_apply]
    simp [fderiv_besselWedgeProfileSmooth_zero]
  rw [hlap, cliffordSmoothFun.neg_apply, hdir, map_sub, map_smul, cliffordSmoothFun.sub_apply,
    cliffordSmoothFun.smul_apply, hP, smul_zero, sub_zero, smoothDiracWeylC_dirac_cliffordOpC_vec,
    hdir, cliffordSmoothFun.sub_apply, cliffordSmoothFun.smul_apply, smoothCliffordOpC_apply,
    besselWedgeProfileSmooth_apply, map_neg, fderiv_besselWedgeKernelSmooth_self]
  simp only [neg_zero, smul_zero, sub_zero, hK, besselWedgeKernelSmooth_apply,
    besselWedgeKernelR_zero_left hν', euclideanVec_neg, cliffordMulC_neg, neg_apply, map_sub,
    map_smul, cliffordMulC_cliffordC, mul_one, map_neg, euclideanVec_mul_self,
    Algebra.algebraMap_eq_smul_one, wedgeNormSq, norm_zero, inner_zero_left, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_self]
  rw [besselProfile_zero (by linarith), hc]
  simp only [← Complex.coe_smul]
  push_cast
  simp only [one_smul, cliffordMulC_cliffordC, euclideanVec_mul_self,
    Algebra.algebraMap_eq_smul_one, map_smul, ← Complex.coe_smul]
  push_cast
  module

/-- **Remark 1.1**: the cylindrical Fourier kernel `e^{x ∧ ξ} = K_{−1/2}(x ∧ ξ)` satisfies
`(Δₓ + |ξ|²)[e^{x ∧ ξ}]_{x=0} = −(m − 2)|ξ|²`. -/
theorem laplacian_cylKernelSmooth_zero (ξ : E) :
    (smoothDiracWeylC m).laplacian (besselWedgeKernelSmooth (ν := -1 / 2) le_rfl ξ) 0 +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmooth (ν := -1 / 2) le_rfl ξ 0 =
      (-(((m : ℝ) - 2) * ‖ξ‖ ^ 2) : ℂ) • cliffordC m 1 := by
  rw [laplacian_besselWedgeKernelSmooth_zero]
  congr 2; push_cast; ring

/-- The values of `K_{−1/2}` as a smooth function of `x` are `e^{x ∧ ξ}`. -/
theorem besselWedgeKernelSmooth_neg_half_apply (ξ x : E) :
    besselWedgeKernelSmooth (m := m) (ν := -1 / 2) le_rfl ξ x = cliffordC m (cylKernelR x ξ) := by
  rw [besselWedgeKernelSmooth_apply, cylKernelR_eq_besselWedgeKernelR]

/-- **Remark 1.1**: for `m ≥ 3` and `ξ ≠ 0`, `e^{x ∧ ξ}` does not satisfy the Helmholtz equation. -/
theorem laplacian_cylKernelSmooth_zero_ne (hm : 3 ≤ m) {ξ : E} (hξ : ξ ≠ 0) :
    (smoothDiracWeylC m).laplacian (besselWedgeKernelSmooth (ν := -1 / 2) le_rfl ξ) 0 +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmooth (ν := -1 / 2) le_rfl ξ 0 ≠ 0 := by
  rw [laplacian_cylKernelSmooth_zero]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  refine smul_ne_zero ?_ ?_
  · have : ((m : ℝ) - 2) * ‖ξ‖ ^ 2 ≠ 0 := mul_ne_zero (by linarith) (by positivity)
    exact_mod_cast neg_ne_zero.2 this
  · intro h
    have := norm_cliffordC_one (m := m)
    rw [h, norm_zero] at this
    exact zero_ne_one this

/-! ## The plane wave -/

/-- The plane wave `exp(−i⟨x, ξ⟩)` in `ℂ_m`. -/
def planeWave (ξ x : E) : CliffordCoordVec m :=
  Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) • cliffordC m 1

theorem hasFDerivAt_planeWave (ξ x : E) :
    HasFDerivAt (planeWave (m := m) ξ)
      (((Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))) •
        (-(Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ξ))))).smulRight (cliffordC m 1)) x := by
  have hL : HasFDerivAt (fun y : E => -(Complex.I * (⟪y, ξ⟫ : ℂ)))
      (-(Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ξ)))) x := by
    have h := (Complex.ofRealCLM.comp (innerSL ℝ ξ)).hasFDerivAt (x := x)
    have h2 := (h.const_smul Complex.I).neg
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  exact (hL.cexp).smul_const _

theorem fderiv_planeWave (ξ x v : E) :
    fderiv ℝ (planeWave (m := m) ξ) x v = (-(Complex.I * (⟪v, ξ⟫ : ℂ))) • planeWave ξ x := by
  rw [(hasFDerivAt_planeWave ξ x).fderiv, planeWave]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    smul_smul, real_inner_comm ξ v]
  congr 1; ring

theorem contDiff_planeWave (ξ : E) : ContDiff ℝ ∞ (planeWave (m := m) ξ) := by
  rw [show planeWave (m := m) ξ = fun x : E =>
    Complex.exp ((fun y : E => -(Complex.I * ((Complex.ofRealCLM.comp (innerSL ℝ ξ)) y))) x) •
      cliffordC m 1 from funext fun x => by simp [planeWave, real_inner_comm]]
  exact (Complex.contDiff_exp.comp ((contDiff_const.mul
    (Complex.ofRealCLM.comp (innerSL ℝ ξ)).contDiff).neg)).smul contDiff_const

/-- `x ↦ exp(−i⟨x, ξ⟩)` as a smooth function. -/
def planeWaveSmooth (ξ : E) : cliffordSmoothFun m := ⟨planeWave ξ, contDiff_planeWave ξ⟩

/-- **Remark 1.1**: the tensorial Fourier kernel satisfies the Helmholtz equation,
`(Δₓ + |ξ|²)[exp(−i⟨x, ξ⟩)] = 0`. -/
theorem laplacian_planeWaveSmooth (ξ x : E) :
    (smoothDiracWeylC m).laplacian (planeWaveSmooth ξ) x +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • planeWaveSmooth ξ x = 0 := by
  rw [smoothDiracWeylC_laplacian_apply]
  have h1 : ∀ j, (fun y => fderiv ℝ (planeWaveSmooth (m := m) ξ) y (unitVec j)) =
      fun y => (-(Complex.I * (ξ j : ℂ))) • planeWave (m := m) ξ y := fun j => funext fun y => by
    rw [show (planeWaveSmooth (m := m) ξ : E → CliffordCoordVec m) = planeWave ξ from rfl,
      fderiv_planeWave, EuclideanSpace.inner_single_left]
    simp
  simp_rw [h1]
  have h2 : ∀ j, fderiv ℝ (fun y => (-(Complex.I * (ξ j : ℂ))) • planeWave (m := m) ξ y) x
      (unitVec j) = (-(ξ j ^ 2 : ℝ) : ℂ) • planeWave (m := m) ξ x := fun j => by
    rw [fderiv_fun_const_smul ((hasFDerivAt_planeWave ξ x).differentiableAt), smul_apply,
      fderiv_planeWave, EuclideanSpace.inner_single_left, smul_smul]
    congr 1
    simp only [map_one]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  simp_rw [h2, ← Finset.sum_smul]
  rw [show (planeWaveSmooth (m := m) ξ : E → CliffordCoordVec m) x = planeWave ξ x from rfl,
    ← add_smul, EuclideanSpace.norm_sq_eq]
  simp

/-! ## The Bessel-exponential function -/

variable (m) in
/-- **The Bessel-exponential function** `E(⟨x, ξ⟩, x ∧ ξ) = e^{⟨x, ξ⟩} J(x ∧ ξ)`, in `ℂ_m`. -/
def fourierBesselExponential (x ξ : E) : CliffordCoordVec m :=
  Real.exp ⟪x, ξ⟫ • fourierBesselKernel m (x, ξ)

theorem hasFDerivAt_exp_inner_left (ξ x : E) :
    HasFDerivAt (fun y : E => Real.exp ⟪y, ξ⟫) (Real.exp ⟪x, ξ⟫ • innerSL ℝ ξ) x := by
  have h := ((innerSL ℝ ξ).hasFDerivAt (x := x)).exp
  simp only [innerSL_apply_apply, real_inner_comm _ ξ] at h
  exact h

theorem hasFDerivAt_exp_inner_right (x ξ : E) :
    HasFDerivAt (fun η : E => Real.exp ⟪x, η⟫) (Real.exp ⟪x, ξ⟫ • innerSL ℝ x) ξ := by
  have h := ((innerSL ℝ x).hasFDerivAt (x := ξ)).exp
  simp only [innerSL_apply_apply] at h
  exact h

theorem fderiv_fourierBesselExponential_left (hm : 2 ≤ m) (ξ x v : E) :
    fderiv ℝ (fun y => fourierBesselExponential m y ξ) x v =
      Real.exp ⟪x, ξ⟫ • cliffordC m (fourierBesselKernelDerivR x ξ v 0) +
        (Real.exp ⟪x, ξ⟫ * ⟪ξ, v⟫) • fourierBesselKernel m (x, ξ) := by
  have hν := fourierBesselIndex_ge hm
  have hK : HasFDerivAt (besselWedgeKernelLeft (m := m) (fourierBesselIndex m) ξ)
      (fderiv ℝ (besselWedgeKernelLeft (m := m) (fourierBesselIndex m) ξ) x) x :=
    ((contDiff_besselWedgeKernelLeft hν ξ).differentiable (by simp) x).hasFDerivAt
  have h := (hasFDerivAt_exp_inner_left ξ x).smul hK
  have e : (fun y => fourierBesselExponential m y ξ) =
      fun y => Real.exp ⟪y, ξ⟫ • besselWedgeKernelLeft (fourierBesselIndex m) ξ y := funext fun y => by
    rw [fourierBesselExponential, fourierBesselKernel, besselWedgeKernelLeft,
      fourierBesselKernelR_eq_besselWedgeKernelR]
  rw [e, show (fun y => Real.exp ⟪y, ξ⟫ • besselWedgeKernelLeft (m := m) (fourierBesselIndex m) ξ y) =
    (fun y => Real.exp ⟪y, ξ⟫) • besselWedgeKernelLeft (fourierBesselIndex m) ξ from rfl, h.fderiv,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_besselWedgeKernelLeft hν, smul_apply,
    innerSL_apply_apply, besselWedgeKernelLeft, fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR,
    fourierBesselKernel, fourierBesselKernelR_eq_besselWedgeKernelR, smul_eq_mul]

theorem fderiv_fourierBesselExponential_right (hm : 2 ≤ m) (x ξ v : E) :
    fderiv ℝ (fun η => fourierBesselExponential m x η) ξ v =
      Real.exp ⟪x, ξ⟫ • cliffordC m (fourierBesselKernelDerivR x ξ 0 v) +
        (Real.exp ⟪x, ξ⟫ * ⟪x, v⟫) • fourierBesselKernel m (x, ξ) := by
  have hν := fourierBesselIndex_ge hm
  have hK : HasFDerivAt (besselWedgeKernelRight (m := m) (fourierBesselIndex m) x)
      (fderiv ℝ (besselWedgeKernelRight (m := m) (fourierBesselIndex m) x) ξ) ξ :=
    ((contDiff_besselWedgeKernelRight hν x).differentiable (by simp) ξ).hasFDerivAt
  have h := (hasFDerivAt_exp_inner_right x ξ).smul hK
  have e : (fun η => fourierBesselExponential m x η) =
      fun η => Real.exp ⟪x, η⟫ • besselWedgeKernelRight (fourierBesselIndex m) x η :=
    funext fun η => by
      rw [fourierBesselExponential, fourierBesselKernel, besselWedgeKernelRight,
        fourierBesselKernelR_eq_besselWedgeKernelR]
  rw [e, show (fun η => Real.exp ⟪x, η⟫ • besselWedgeKernelRight (m := m) (fourierBesselIndex m) x η) =
    (fun η => Real.exp ⟪x, η⟫) • besselWedgeKernelRight (fourierBesselIndex m) x from rfl, h.fderiv,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_besselWedgeKernelRight hν, smul_apply,
    innerSL_apply_apply, besselWedgeKernelRight, fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR,
    fourierBesselKernel, fourierBesselKernelR_eq_besselWedgeKernelR, smul_eq_mul]

/-- `∑ⱼ ξⱼ eⱼ a = ξ a`. -/
theorem sum_inner_smul_cliffordC_generator_mul (ξ : E) (a : EuclideanCliffordAlgebra m) :
    ∑ j, ⟪ξ, unitVec j⟫ • cliffordC m (euclideanCliffordGenerator j * a) =
      cliffordC m (euclideanVec ξ * a) := by
  rw [← sum_smul_euclideanVec_single ξ, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_single_right, euclideanVec_single, smul_mul_assoc, map_smul]
  simp

/-- `∑ⱼ ξⱼ a eⱼ = a ξ`. -/
theorem sum_inner_smul_cliffordC_mul_generator (ξ : E) (a : EuclideanCliffordAlgebra m) :
    ∑ j, ⟪ξ, unitVec j⟫ • cliffordC m (a * euclideanCliffordGenerator j) =
      cliffordC m (a * euclideanVec ξ) := by
  rw [← sum_smul_euclideanVec_single ξ, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_single_right, euclideanVec_single, mul_smul_comm, map_smul]
  simp

/-- **(4)**, left monogenicity in `x`: `∂ₓ[E(⟨x, ξ⟩, x ∧ ξ)] = 0`. -/
theorem sum_cliffordMulC_fderiv_fourierBesselExponential_left (hm : 2 ≤ m) (ξ x : E) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y => fourierBesselExponential m y ξ) x (unitVec j)) = 0 := by
  have hterm : ∀ j, cliffordMulC (euclideanCliffordGenerator j)
      (fderiv ℝ (fun y => fourierBesselExponential m y ξ) x (unitVec j)) =
      Real.exp ⟪x, ξ⟫ • (cliffordC m (euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        fourierBesselKernelDerivR x ξ (EuclideanSpace.single j (1 : ℝ)) 0) +
          ⟪ξ, unitVec j⟫ • cliffordC m (euclideanCliffordGenerator j * fourierBesselKernelR x ξ)) :=
    fun j => by
      rw [fderiv_fourierBesselExponential_left hm, map_add, ContinuousLinearMap.map_smul_of_tower,
        ContinuousLinearMap.map_smul_of_tower, fourierBesselKernel, cliffordMulC_cliffordC,
        cliffordMulC_cliffordC, euclideanVec_single, smul_add, smul_smul]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← map_sum, sum_inner_smul_cliffordC_generator_mul,
    sum_euclideanVec_mul_fourierBesselKernelDerivR_left hm, map_neg, neg_add_cancel, smul_zero]

/-- **(4)**, right monogenicity in `ξ`: `[E(⟨x, ξ⟩, x ∧ ξ)]∂_ξ = 0`. -/
theorem sum_cliffordCoordMul_fderiv_fourierBesselExponential_right (hm : 2 ≤ m) (x ξ : E) :
    ∑ j, cliffordCoordMul (fderiv ℝ (fun η => fourierBesselExponential m x η) ξ (unitVec j))
        (cliffordC m (euclideanCliffordGenerator j)) = 0 := by
  have hterm : ∀ j, cliffordCoordMul
      (fderiv ℝ (fun η => fourierBesselExponential m x η) ξ (unitVec j))
        (cliffordC m (euclideanCliffordGenerator j)) =
      Real.exp ⟪x, ξ⟫ • (cliffordC m (fourierBesselKernelDerivR x ξ 0 (EuclideanSpace.single j (1 : ℝ)) *
        euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
          ⟪x, unitVec j⟫ • cliffordC m (fourierBesselKernelR x ξ * euclideanCliffordGenerator j)) :=
    fun j => by
      rw [fderiv_fourierBesselExponential_right hm, cliffordCoordMul_add_left,
        ← Complex.coe_smul, ← Complex.coe_smul, cliffordCoordMul_smul_left, cliffordCoordMul_smul_left,
        fourierBesselKernel, cliffordCoordMul_cliffordC, cliffordCoordMul_cliffordC,
        euclideanVec_single, Complex.coe_smul, Complex.coe_smul, smul_add, smul_smul]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← map_sum, sum_inner_smul_cliffordC_mul_generator,
    sum_fourierBesselKernelDerivR_mul_euclideanVec_right hm, map_neg, neg_add_cancel, smul_zero]

/-- **(7)**: `∂_ξ[E(⟨x, ξ⟩, x ∧ ξ)] = 2x E(⟨x, ξ⟩, x ∧ ξ)`. -/
theorem sum_cliffordMulC_fderiv_fourierBesselExponential_right (hm : 2 ≤ m) (x ξ : E) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun η => fourierBesselExponential m x η) ξ (unitVec j)) =
      (2 : ℝ) • cliffordMulC (euclideanVec x) (fourierBesselExponential m x ξ) := by
  have hterm : ∀ j, cliffordMulC (euclideanCliffordGenerator j)
      (fderiv ℝ (fun η => fourierBesselExponential m x η) ξ (unitVec j)) =
      Real.exp ⟪x, ξ⟫ • (cliffordC m (euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        fourierBesselKernelDerivR x ξ 0 (EuclideanSpace.single j (1 : ℝ))) +
          ⟪x, unitVec j⟫ • cliffordC m (euclideanCliffordGenerator j * fourierBesselKernelR x ξ)) :=
    fun j => by
      rw [fderiv_fourierBesselExponential_right hm, map_add, ContinuousLinearMap.map_smul_of_tower,
        ContinuousLinearMap.map_smul_of_tower, fourierBesselKernel, cliffordMulC_cliffordC,
        cliffordMulC_cliffordC, euclideanVec_single, smul_add, smul_smul]
  have h1 := sum_euclideanVec_mul_fourierBesselKernelDerivR hm x ξ
  have h2 := fourierBesselKernelR_mul_euclideanVec_left x (-ξ)
  rw [neg_neg] at h2
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← map_sum, sum_inner_smul_cliffordC_generator_mul, h1, h2, fourierBesselExponential,
    fourierBesselKernel, ContinuousLinearMap.map_smul_of_tower, cliffordMulC_cliffordC, smul_comm,
    ← two_smul ℝ]

/-- **p. 7**: `[E(⟨x, ξ⟩, x ∧ ξ)]∂ₓ = 2 E(⟨x, ξ⟩, x ∧ ξ) ξ`. -/
theorem sum_cliffordCoordMul_fderiv_fourierBesselExponential_left (hm : 2 ≤ m) (ξ x : E) :
    ∑ j, cliffordCoordMul (fderiv ℝ (fun y => fourierBesselExponential m y ξ) x (unitVec j))
        (cliffordC m (euclideanCliffordGenerator j)) =
      (2 : ℝ) • cliffordCoordMul (fourierBesselExponential m x ξ) (cliffordC m (euclideanVec ξ)) := by
  have hterm : ∀ j, cliffordCoordMul
      (fderiv ℝ (fun y => fourierBesselExponential m y ξ) x (unitVec j))
        (cliffordC m (euclideanCliffordGenerator j)) =
      Real.exp ⟪x, ξ⟫ • (cliffordC m (fourierBesselKernelDerivR x ξ (EuclideanSpace.single j (1 : ℝ)) 0 *
        euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
          ⟪ξ, unitVec j⟫ • cliffordC m (fourierBesselKernelR x ξ * euclideanCliffordGenerator j)) :=
    fun j => by
      rw [fderiv_fourierBesselExponential_left hm, cliffordCoordMul_add_left,
        ← Complex.coe_smul, ← Complex.coe_smul, cliffordCoordMul_smul_left,
        cliffordCoordMul_smul_left, fourierBesselKernel, cliffordCoordMul_cliffordC,
        cliffordCoordMul_cliffordC, euclideanVec_single, Complex.coe_smul, Complex.coe_smul,
        smul_add, smul_smul]
  have h1 := sum_fourierBesselKernelDerivR_mul_euclideanVec hm x ξ
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← map_sum, sum_inner_smul_cliffordC_mul_generator, h1, ← fourierBesselKernelR_mul_euclideanVec]
  simp only [fourierBesselExponential, fourierBesselKernel, ← Complex.coe_smul,
    cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC]
  module

/-! ## The Fourier–Bessel kernel: Properties 1, 2, 4 and 5 -/

/-- **(8)**: `J(x ∧ ξ) = Γ((m−1)/2) ∑_ℓ (−1)^ℓ/(ℓ! Γ((m−1)/2 + ℓ)) (|x ∧ ξ|/2)^{2ℓ}
(1 + (x ∧ ξ)/(m − 1 + 2ℓ))`. -/
theorem hasSum_fourierBesselKernel (hm : 2 ≤ m) (x ξ : E) :
    HasSum (fun l : ℕ => cliffordC m ((Gamma (((m : ℝ) - 1) / 2) * (-1) ^ l /
        ((l.factorial : ℝ) * Gamma (((m : ℝ) - 1) / 2 + l)) * (√(wedgeNormSq x ξ) / 2) ^ (2 * l)) •
          (1 + ((m : ℝ) - 1 + 2 * l)⁻¹ • euclideanWedge x ξ)))
      (fourierBesselKernel m (x, ξ)) := by
  have hν := fourierBesselIndex_ge hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set q := wedgeNormSq x ξ with hq
  have hq0 : 0 ≤ q := wedgeNormSq_nonneg x ξ
  have h0 := hasSum_besselProfile (μ := fourierBesselIndex m) (by linarith) q
  have h1 := hasSum_besselProfile (μ := fourierBesselIndex m + 1) (by linarith) q
  have hs := ((h0.smul_const (cliffordC m 1)).add
    ((h1.div_const ((m : ℝ) - 1)).smul_const (cliffordC m (euclideanWedge x ξ))))
  rw [fourierBesselKernel, fourierBesselKernelR, map_add, map_smul, map_smul]
  refine hs.congr_fun fun l => ?_
  have hsq : (√q / 2) ^ (2 * l) = (q / 4) ^ l := by
    rw [pow_mul, div_pow, Real.sq_sqrt hq0]; norm_num
  set ν := fourierBesselIndex m with hνdef
  have hν1 : ν + 1 = ((m : ℝ) - 1) / 2 := by rw [hνdef]; unfold fourierBesselIndex; ring
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have hG0 : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  have hGl : 0 < Gamma (l + ν + 1) := Gamma_pos_of_pos (by linarith)
  have hG2 : Gamma (ν + 1 + 1) = (ν + 1) * Gamma (ν + 1) := Gamma_add_one (by linarith)
  have hG3 : Gamma (l + (ν + 1) + 1) = (l + ν + 1) * Gamma (l + ν + 1) := by
    rw [show (l : ℝ) + (ν + 1) + 1 = (l + ν + 1) + 1 by ring, Gamma_add_one (by linarith)]
  have hGm : Gamma (((m : ℝ) - 1) / 2) = Gamma (ν + 1) := by rw [hν1]
  have hGml : Gamma (((m : ℝ) - 1) / 2 + l) = Gamma (l + ν + 1) := by rw [← hν1]; congr 1; ring
  have hd : ((m : ℝ) - 1 + 2 * l) = 2 * (l + ν + 1) := by linarith
  have hm1 : ((m : ℝ) - 1) = 2 * (ν + 1) := by linarith
  have hp4 : (-(1 / 4 : ℝ)) ^ l = (-1) ^ l / 4 ^ l := by rw [← div_pow]; norm_num
  have hne1 : ν + 1 ≠ 0 := by linarith
  have hne2 : (l : ℝ) + ν + 1 ≠ 0 := by linarith
  rw [map_smul, map_add, map_smul, hsq, smul_add, smul_smul]
  congr 1
  · congr 1
    rw [besselProfileCoeff, normalizedBesselCoeff, hGm, hGml, div_pow, hp4]
    field_simp
  · congr 1
    rw [besselProfileCoeff, normalizedBesselCoeff, hG2, hG3, hGm, hGml, hd, hm1, div_pow, hp4]
    field_simp

/-! ## The axial exponential function -/

/-- The coefficients of the axial exponential function of degree `0` are those of `Φ_{ν/2−1}`. -/
theorem axialExpCoeff_eq_besselProfileCoeff {ν : ℝ} (hν : 0 < ν) (i : ℕ) :
    axialExpCoeff ν i = besselProfileCoeff (ν / 2 - 1) i := by
  induction i with
  | zero =>
    rw [axialExpCoeff, besselProfileCoeff, normalizedBesselCoeff]
    have := (Gamma_pos_of_pos (show 0 < ν / 2 - 1 + 1 by linarith)).ne'
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add,
      mul_one_div]
    exact (div_self this).symm
  | succ i ih =>
    have hi : (0 : ℝ) ≤ i := i.cast_nonneg
    have hG : Gamma (((i + 1 : ℕ) : ℝ) + (ν / 2 - 1) + 1) =
        ((i : ℝ) + ν / 2) * Gamma ((i : ℝ) + (ν / 2 - 1) + 1) := by
      rw [show ((i + 1 : ℕ) : ℝ) + (ν / 2 - 1) + 1 = ((i : ℝ) + (ν / 2 - 1) + 1) + 1 by push_cast; ring,
        Gamma_add_one (by linarith)]
      congr 1; ring
    have hG0 := (Gamma_pos_of_pos (show 0 < (i : ℝ) + (ν / 2 - 1) + 1 by linarith)).ne'
    have hG1 := (Gamma_pos_of_pos (show 0 < ν / 2 - 1 + 1 by linarith)).ne'
    have h2 : ν + 2 * (i : ℝ) ≠ 0 := by linarith
    have h3 : (i : ℝ) + ν / 2 ≠ 0 := by linarith
    rw [axialExpCoeff, ih, besselProfileCoeff, besselProfileCoeff, normalizedBesselCoeff,
      normalizedBesselCoeff, hG, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring

/-- `α = Φ_{ν/2−1}` for the axial exponential function of degree `0`. -/
theorem entirePowerSeries_axialExpCoeff {ν : ℝ} (hν : 0 < ν) :
    entirePowerSeries (axialExpCoeff ν) = besselProfile (ν / 2 - 1) := funext fun s => by
  rw [entirePowerSeries, ← (hasSum_besselProfile (by linarith) s).tsum_eq]
  exact tsum_congr fun i => by rw [axialExpCoeff_eq_besselProfileCoeff hν]

/-- `−2α′ = Φ_{ν/2}/ν`. -/
theorem neg_two_mul_entirePowerSeries_derivCoeffs {ν : ℝ} (hν : 1 ≤ ν) (s : ℝ) :
    -2 * entirePowerSeries (derivCoeffs (axialExpCoeff ν)) s = besselProfile (ν / 2) s / ν := by
  have h1 := hasDerivAt_entirePowerSeries (entireCoeffs_axialExpCoeff hν) s
  rw [entirePowerSeries_axialExpCoeff (by linarith)] at h1
  have h2 := hasDerivAt_besselProfile (μ := ν / 2 - 1) (by linarith) s
  rw [h1.unique h2, show ν / 2 - 1 + 1 = ν / 2 by ring]
  field_simp
  ring

/-- **p. 5**: the axial exponential function `𝓔(x₀, x) = exp(x₀) 𝓔(x)`,
`𝓔(x) = 2^{m/2−1} Γ(m/2) |x|^{1−m/2} (J_{m/2−1}(|x|) + x/|x| J_{m/2}(|x|))` for `x ≠ 0`. -/
theorem axialExponential_zero_eq_besselJ {n : ℕ} (hn : 1 ≤ n) (x₀ : ℝ) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    axialExponential n 0 (cliffordPolynomialRealize n 1) (x₀, x) =
      Real.exp x₀ • ((2 ^ ((n : ℝ) / 2 - 1) * Gamma ((n : ℝ) / 2) *
        euclideanNorm x ^ (1 - (n : ℝ) / 2)) •
          (besselJ ((n : ℝ) / 2 - 1) (euclideanNorm x) • (1 : EuclideanCliffordAlgebra n) +
            (besselJ ((n : ℝ) / 2) (euclideanNorm x) / euclideanNorm x) •
              CliffordAlgebra.ι (euclideanQuadraticForm n) x)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  have hν : (n : ℝ) + 2 * ((0 : ℕ) : ℝ) = n := by simp
  rw [axialExponential, smoothAxialMul_apply, hν, entirePowerSeries_axialExpCoeff (by linarith)]
  simp only
  rw [neg_two_mul_entirePowerSeries_derivCoeffs hn', cliffordPolynomialRealize_one, mul_one,
    ← sq_euclideanNorm, besselProfile_sq_eq_besselJ _ hr, besselProfile_sq_eq_besselJ _ hr,
    show (n : ℝ) / 2 - 1 + 1 = (n : ℝ) / 2 by ring, show -((n : ℝ) / 2 - 1) = 1 - (n : ℝ) / 2 by ring,
    Gamma_add_one (by positivity)]
  have h2 : (2 : ℝ) ^ ((n : ℝ) / 2) = 2 * 2 ^ ((n : ℝ) / 2 - 1) := by
    rw [← rpow_one_add' (by norm_num) (by intro h; linarith)]; congr 1; ring
  have hrr : euclideanNorm x ^ (-((n : ℝ) / 2)) = euclideanNorm x ^ (1 - (n : ℝ) / 2) / euclideanNorm x := by
    rw [rpow_sub hr, rpow_one, rpow_neg hr.le]; field_simp
  rw [h2, hrr, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
  have hnz : (n : ℝ) ≠ 0 := by positivity
  congr 1 <;> congr 1 <;> field_simp

/-- **Property 4**: `(J(x ∧ ξ))† = J(ξ ∧ x) = J(x ∧ (−ξ))`, from `(x ∧ ξ)† = ξ ∧ x`. -/
theorem cliffordDagger_fourierBesselKernel (x ξ : E) :
    cliffordDagger m (fourierBesselKernel m (x, ξ)) = fourierBesselKernel m (ξ, x) ∧
      fourierBesselKernel m (ξ, x) = fourierBesselKernel m (x, -ξ) := by
  refine ⟨?_, by rw [fourierBesselKernel, fourierBesselKernel, fourierBesselKernelR_swap]⟩
  rw [fourierBesselKernel, fourierBesselKernel, cliffordDagger_cliffordC]
  dsimp only
  rw [fourierBesselKernelR, fourierBesselKernelR, map_add, map_smul, map_smul, cliffordConj_one,
    cliffordConj_euclideanWedge, wedgeNormSq_comm, euclideanWedge_swap x ξ, smul_neg]

/-- `(x ∧ ξ)† = ξ ∧ x`. -/
theorem cliffordDagger_cliffordC_euclideanWedge (x ξ : E) :
    cliffordDagger m (cliffordC m (euclideanWedge x ξ)) = cliffordC m (euclideanWedge ξ x) := by
  rw [cliffordDagger_cliffordC, cliffordConj_euclideanWedge, euclideanWedge_swap, neg_neg]

/-- **Property 5**: for `x` parallel to `ξ`, `J(x ∧ ξ) = 1`. -/
theorem fourierBesselKernel_of_parallel (hm : 2 ≤ m) {x ξ : E}
    (h : (∃ t : ℝ, x = t • ξ) ∨ ∃ t : ℝ, ξ = t • x) : fourierBesselKernel m (x, ξ) = cliffordC m 1 := by
  have hw : euclideanWedge x ξ = 0 ∧ wedgeNormSq x ξ = 0 := by
    have hself : ∀ y : E, euclideanWedge y y = 0 := fun y => by
      have h := euclideanWedge_swap y y
      have : (2 : ℝ) • euclideanWedge y y = 0 := by rw [two_smul]; nth_rw 1 [h]; abel
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have hsq : ∀ y : E, wedgeNormSq y y = 0 := fun y => by
      rw [wedgeNormSq, real_inner_self_eq_norm_sq]; ring
    rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [euclideanWedge_smul_left, hself, smul_zero, wedgeNormSq, norm_smul, real_inner_smul_left,
        real_inner_self_eq_norm_sq, mul_pow, Real.norm_eq_abs, sq_abs]
      exact ⟨rfl, by ring⟩
    · rw [euclideanWedge_smul_right, hself, smul_zero, wedgeNormSq, norm_smul, real_inner_smul_right,
        real_inner_self_eq_norm_sq, mul_pow, Real.norm_eq_abs, sq_abs]
      exact ⟨rfl, by ring⟩
  rw [fourierBesselKernel, fourierBesselKernelR, hw.1, hw.2, smul_zero, add_zero,
    besselProfile_zero (by linarith [fourierBesselIndex_ge hm]), one_smul]

/-- **Proposition 1, the proof, p. 9**: for `m = 2`,
`J(x ∧ ξ) = √(π/2)|x ∧ ξ|^{1/2} (J_{−1/2}(|x ∧ ξ|) + (x ∧ ξ)/|x ∧ ξ| J_{1/2}(|x ∧ ξ|))`. -/
theorem fourierBesselKernel_two_besselJ {x ξ : EuclideanSpace ℝ (Fin 2)} (hw : 0 < wedgeNormSq x ξ) :
    fourierBesselKernel 2 (x, ξ) = cliffordC 2 ((√(π / 2) * √(wedgeNormSq x ξ) ^ (1 / 2 : ℝ)) •
      (besselJ (-1 / 2) √(wedgeNormSq x ξ) • 1 +
        (besselJ (1 / 2) √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) • euclideanWedge x ξ)) := by
  rw [fourierBesselKernel_besselJ le_rfl hw]
  have e1 : (((2 : ℕ) : ℝ) - 3) / 2 = -1 / 2 := by norm_num
  have e2 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  have e3 : (3 - ((2 : ℕ) : ℝ)) / 2 = 1 / 2 := by norm_num
  have hc : (2 : ℝ) ^ (-1 / 2 : ℝ) * Gamma (1 / 2) = √(π / 2) := by
    rw [Real.Gamma_one_half_eq, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_div' π (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  rw [e1, e2, e3, hc]

/-- **Proposition 1, the proof, p. 9**: for `m = 2`, `J(x ∧ ξ) = cos|x ∧ ξ| + (x ∧ ξ)/|x ∧ ξ|
sin|x ∧ ξ| = exp(x ∧ ξ)`. -/
theorem fourierBesselKernel_two_cos_sin {x ξ : EuclideanSpace ℝ (Fin 2)} (hw : 0 < wedgeNormSq x ξ) :
    fourierBesselKernel 2 (x, ξ) = cliffordC 2 (Real.cos √(wedgeNormSq x ξ) • 1 +
      (Real.sin √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) • euclideanWedge x ξ) ∧
    cliffordC 2 (Real.cos √(wedgeNormSq x ξ) • 1 +
      (Real.sin √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) • euclideanWedge x ξ) =
        cliffordC 2 (cylKernelR x ξ) := by
  have hr : 0 < √(wedgeNormSq x ξ) := Real.sqrt_pos.2 hw
  refine ⟨?_, ?_⟩
  · rw [fourierBesselKernel_two_besselJ hw, besselJ_neg_half hr, besselJ_half hr, smul_add, smul_smul,
      smul_smul]
    have h1 : √(π / 2) * √(wedgeNormSq x ξ) ^ (1 / 2 : ℝ) * (π * √(wedgeNormSq x ξ) / 2) ^ (-1 / 2 : ℝ)
        = 1 := by
      rw [show π * √(wedgeNormSq x ξ) / 2 = (π / 2) * √(wedgeNormSq x ξ) by ring,
        mul_rpow (by positivity) hr.le, Real.sqrt_eq_rpow (π / 2)]
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg (by positivity), rpow_neg hr.le]
      have := rpow_pos_of_pos (show (0 : ℝ) < π / 2 by positivity) (1 / 2)
      have := rpow_pos_of_pos hr (1 / 2)
      field_simp
    congr 3
    · rw [← mul_assoc, h1, one_mul]
    · rw [show ∀ a b c d : ℝ, a * (b * c / d) = (a * b) * c / d from fun a b c d => by ring, h1,
        one_mul]
  · rw [cylKernelR_eq_cos_sinc, wedgeNorm, Real.sinc_of_ne_zero hr.ne']

/-- **p. 6**: `E(⟨x, ξ⟩, x ∧ ξ) = exp(⟨x, ξ⟩) 2^{(m−3)/2} Γ((m−1)/2) |x ∧ ξ|^{(3−m)/2}
(J_{(m−3)/2}(|x ∧ ξ|) + (x ∧ ξ)/|x ∧ ξ| J_{(m−1)/2}(|x ∧ ξ|))`, where `|x ∧ ξ| > 0`. -/
theorem fourierBesselExponential_besselJ (hm : 2 ≤ m) {x ξ : E} (hw : 0 < wedgeNormSq x ξ) :
    fourierBesselExponential m x ξ = Real.exp ⟪x, ξ⟫ •
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2)) •
          (besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ) • 1 +
            (besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) •
                euclideanWedge x ξ)) := by
  rw [fourierBesselExponential, fourierBesselKernel_besselJ hm hw]

/-- `x ↦ J(x ∧ ξ)` is `K_ν(x ∧ ξ)` at `ν = (m − 3)/2`. -/
theorem fourierBesselKernel_left_eq (ξ : E) :
    (fun y => fourierBesselKernel m (y, ξ)) = besselWedgeKernelLeft (fourierBesselIndex m) ξ :=
  funext fun y => by
    rw [fourierBesselKernel, besselWedgeKernelLeft, fourierBesselKernelR_eq_besselWedgeKernelR]

/-- **Proposition 2 (v), the proof, p. 10**: `[J(x ∧ ξ)]∂ₓ = J(x ∧ ξ) ξ = ξ J(ξ ∧ x)
= ξ J(x ∧ (−ξ))`. -/
theorem sum_cliffordCoordMul_fderiv_fourierBesselKernel_left (hm : 2 ≤ m) (ξ x : E) :
    ∑ j, cliffordCoordMul (fderiv ℝ (fun y => fourierBesselKernel m (y, ξ)) x (unitVec j))
        (cliffordC m (euclideanCliffordGenerator j)) =
      cliffordC m (fourierBesselKernelR x ξ * euclideanVec ξ) ∧
    cliffordC m (fourierBesselKernelR x ξ * euclideanVec ξ) =
      cliffordC m (euclideanVec ξ * fourierBesselKernelR ξ x) ∧
    cliffordC m (euclideanVec ξ * fourierBesselKernelR ξ x) =
      cliffordC m (euclideanVec ξ * fourierBesselKernelR x (-ξ)) := by
  refine ⟨?_, by rw [fourierBesselKernelR_mul_euclideanVec, fourierBesselKernelR_swap x ξ],
    by rw [fourierBesselKernelR_swap x ξ]⟩
  simp_rw [fourierBesselKernel_left_eq, fderiv_besselWedgeKernelLeft (fourierBesselIndex_ge hm),
    cliffordCoordMul_cliffordC, ← map_sum, ← fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR,
    ← euclideanVec_single]
  rw [sum_fourierBesselKernelDerivR_mul_euclideanVec hm, fourierBesselKernelR_mul_euclideanVec]

/-- **Proposition 2 (vi), the proof, p. 11**: `J(x ∧ ξ) x = −∂_ξ[J(x ∧ (−ξ))]`. -/
theorem sum_cliffordMulC_fderiv_fourierBesselKernel_neg (hm : 2 ≤ m) (x ξ : E) :
    cliffordC m (fourierBesselKernelR x ξ * euclideanVec x) =
      -∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun η => fourierBesselKernel m (x, -η)) ξ (unitVec j)) := by
  have hν := fourierBesselIndex_ge hm
  have e : (fun η => fourierBesselKernel m (x, -η)) =
      fun η => besselWedgeKernelSmoothRight hν x (-η) := funext fun η => by
    rw [besselWedgeKernelSmoothRight_apply, fourierBesselKernel,
      fourierBesselKernelR_eq_besselWedgeKernelR]
  rw [e]
  simp_rw [smoothFun_fderiv_comp_neg_apply, map_neg,
    show (besselWedgeKernelSmoothRight (m := m) hν x : E → CliffordCoordVec m) =
      besselWedgeKernelRight (fourierBesselIndex m) x from rfl,
    fderiv_besselWedgeKernelRight hν, cliffordMulC_cliffordC,
    Finset.sum_neg_distrib, neg_neg, ← map_sum,
    ← fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR, ← euclideanVec_single]
  rw [sum_euclideanVec_mul_fourierBesselKernelDerivR hm, neg_neg]

/-! ## The computation of p. 6 -/

/-- The Bessel form of the Bessel-exponential function, with the constant left out:
`exp(⟨x, ξ⟩)(|x ∧ ξ|^{(3−m)/2} J_{(m−3)/2}(|x ∧ ξ|) + (x ∧ ξ)|x ∧ ξ|^{(1−m)/2} J_{(m−1)/2}(|x ∧ ξ|))`. -/
def besselExponentialForm (m : ℕ) (ξ y : EuclideanSpace ℝ (Fin m)) : CliffordCoordVec m :=
  Real.exp ⟪y, ξ⟫ • cliffordC m (
    (√(wedgeNormSq y ξ) ^ ((3 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq y ξ)) • 1 +
      (√(wedgeNormSq y ξ) ^ ((1 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq y ξ)) •
        euclideanWedge y ξ)

theorem besselExponentialForm_eq (hm : 2 ≤ m) {ξ y : E} (hw : 0 < wedgeNormSq y ξ) :
    besselExponentialForm m ξ y = (2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2))⁻¹ •
      fourierBesselExponential m y ξ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hz := Real.sqrt_pos.2 hw
  have hc : 0 < 2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) :=
    mul_pos (by positivity) (Gamma_pos_of_pos (by linarith))
  have e1 : √(wedgeNormSq y ξ) ^ ((1 - (m : ℝ)) / 2) =
      √(wedgeNormSq y ξ) ^ ((3 - (m : ℝ)) / 2) / √(wedgeNormSq y ξ) := by
    rw [show (1 - (m : ℝ)) / 2 = (3 - (m : ℝ)) / 2 - 1 by ring, rpow_sub_one hz.ne']
  have hs : (Real.exp ⟪y, ξ⟫ * (2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2))⁻¹) *
      (2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq y ξ) ^ ((3 - (m : ℝ)) / 2)) =
      Real.exp ⟪y, ξ⟫ * √(wedgeNormSq y ξ) ^ ((3 - (m : ℝ)) / 2) := by
    have := (Gamma_pos_of_pos (show (0 : ℝ) < ((m : ℝ) - 1) / 2 by linarith)).ne'
    field_simp
  rw [fourierBesselExponential_besselJ hm hw, besselExponentialForm, smul_comm _ (Real.exp _),
    map_smul, smul_smul, smul_smul, hs, ← map_smul, ← map_smul, e1]
  congr 1
  module

/-- **p. 6**, the computation of `∂ₓ` of the Bessel-exponential function where `|x ∧ ξ| > 0`:
`∂ₓ[exp(⟨x, ξ⟩)(|x ∧ ξ|^{(3−m)/2} J_{(m−3)/2} + (x ∧ ξ)|x ∧ ξ|^{(1−m)/2} J_{(m−1)/2})]
= exp(⟨x, ξ⟩) ξ (|x ∧ ξ|^{(3−m)/2} J_{(m−3)/2} + (x ∧ ξ)|x ∧ ξ|^{(1−m)/2} J_{(m−1)/2}
+ (3−m)/2 |x ∧ ξ|^{(−1−m)/2}(x ∧ ξ) J_{(m−3)/2} + |x ∧ ξ|^{(1−m)/2} J′_{(m−3)/2}(x ∧ ξ)
− |x ∧ ξ|^{(3−m)/2} J′_{(m−1)/2} + (1−m)/2 |x ∧ ξ|^{(1−m)/2} J_{(m−1)/2})`, and both sides are `0`. -/
theorem sum_cliffordMulC_fderiv_besselExponentialForm (hm : 2 ≤ m) {ξ x : E}
    (hw : 0 < wedgeNormSq x ξ) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (besselExponentialForm m ξ) x (unitVec j)) =
      Real.exp ⟪x, ξ⟫ • cliffordC m (euclideanVec ξ * (
        (√(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ)) • 1 +
        (√(wedgeNormSq x ξ) ^ ((1 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ)) •
          euclideanWedge x ξ +
        ((3 - (m : ℝ)) / 2 * √(wedgeNormSq x ξ) ^ ((-1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ)) • euclideanWedge x ξ +
        (√(wedgeNormSq x ξ) ^ ((1 - (m : ℝ)) / 2) *
          deriv (besselJ (((m : ℝ) - 3) / 2)) √(wedgeNormSq x ξ)) • euclideanWedge x ξ -
        (√(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2) *
          deriv (besselJ (((m : ℝ) - 1) / 2)) √(wedgeNormSq x ξ)) • 1 +
        ((1 - (m : ℝ)) / 2 * √(wedgeNormSq x ξ) ^ ((1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ)) • 1)) ∧
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (besselExponentialForm m ξ) x (unitVec j)) = 0 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2))⁻¹ with hc
  have hopen : IsOpen {y : E | 0 < wedgeNormSq y ξ} :=
    isOpen_lt continuous_const (differentiable_wedgeNormSq_left ξ).continuous
  have hev : besselExponentialForm m ξ =ᶠ[nhds x] fun y => c • fourierBesselExponential m y ξ :=
    Filter.eventually_of_mem (hopen.mem_nhds hw) fun y hy => besselExponentialForm_eq hm hy
  have hdiff : DifferentiableAt ℝ (fun y => fourierBesselExponential m y ξ) x := by
    have hν := fourierBesselIndex_ge hm
    have h := ((hasFDerivAt_exp_inner_left ξ x).smul
      (((contDiff_besselWedgeKernelLeft hν ξ).differentiable (by simp) x).hasFDerivAt))
    refine h.differentiableAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    show fourierBesselExponential m y ξ = _
    rw [fourierBesselExponential, fourierBesselKernel, fourierBesselKernelR_eq_besselWedgeKernelR]
    rfl
  have hzero : ∑ j, cliffordMulC (euclideanCliffordGenerator j)
      (fderiv ℝ (besselExponentialForm m ξ) x (unitVec j)) = 0 := by
    rw [hev.fderiv_eq]
    simp_rw [fderiv_fun_const_smul hdiff, smul_apply, ContinuousLinearMap.map_smul_of_tower]
    rw [← Finset.smul_sum, sum_cliffordMulC_fderiv_fourierBesselExponential_left hm, smul_zero]
  refine ⟨?_, hzero⟩
  rw [hzero]
  set z := √(wedgeNormSq x ξ) with hzdef
  have hz : 0 < z := Real.sqrt_pos.2 hw
  set ν := ((m : ℝ) - 3) / 2 with hνdef
  have hν1 : ((m : ℝ) - 1) / 2 = ν + 1 := by rw [hνdef]; ring
  have d1 := (hasDerivAt_besselJ_succ (ν := ν) (by rw [hνdef]; linarith) hz).deriv
  have d2 := (hasDerivAt_besselJ (ν := ν + 1) (by rw [hνdef]; linarith) hz).deriv
  rw [show ν + 1 - 1 = ν by ring] at d2
  rw [hν1, d1, d2]
  have e1 : z ^ ((1 - (m : ℝ)) / 2) = z ^ ((3 - (m : ℝ)) / 2) / z := by
    rw [show (1 - (m : ℝ)) / 2 = (3 - (m : ℝ)) / 2 - 1 by ring, rpow_sub_one hz.ne']
  have e2 : z ^ ((-1 - (m : ℝ)) / 2) = z ^ ((3 - (m : ℝ)) / 2) / z ^ 2 := by
    rw [show (-1 - (m : ℝ)) / 2 = (3 - (m : ℝ)) / 2 - 2 by ring, rpow_sub hz,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [e1, e2]
  have hS : z ^ ((3 - (m : ℝ)) / 2) * besselJ ν z -
      z ^ ((3 - (m : ℝ)) / 2) * (besselJ ν z - (ν + 1) / z * besselJ (ν + 1) z) +
      (1 - (m : ℝ)) / 2 * (z ^ ((3 - (m : ℝ)) / 2) / z) * besselJ (ν + 1) z = 0 := by
    rw [hνdef]; field_simp; ring
  have hV : z ^ ((3 - (m : ℝ)) / 2) / z * besselJ (ν + 1) z +
      (3 - (m : ℝ)) / 2 * (z ^ ((3 - (m : ℝ)) / 2) / z ^ 2) * besselJ ν z +
      z ^ ((3 - (m : ℝ)) / 2) / z * (-besselJ (ν + 1) z + ν / z * besselJ ν z) = 0 := by
    rw [hνdef]; field_simp; ring
  have hsum : ∀ (a b c d e f : ℝ) (w : EuclideanCliffordAlgebra m),
      a • (1 : EuclideanCliffordAlgebra m) + b • w + c • w + d • w - e • 1 + f • 1 =
        (a - e + f) • 1 + (b + c + d) • w := fun a b c d e f w => by module
  rw [hsum, hS, show z ^ ((3 - (m : ℝ)) / 2) / z * besselJ (ν + 1) z +
      (3 - (m : ℝ)) / 2 * (z ^ ((3 - (m : ℝ)) / 2) / z ^ 2) * besselJ ν z +
      z ^ ((3 - (m : ℝ)) / 2) / z * (-besselJ (ν + 1) z + ν / z * besselJ ν z) = 0 from hV]
  simp

/-! ## The derivatives along `ξ` and the decompositions of Remark 1.2 -/

/-- **Property 3, the proof, p. 8**: `⟨ξ, ∂ₓ⟩[x ∧ ξ] = 0`. -/
theorem fderiv_cliffordC_euclideanWedge_left_self (ξ x : E) :
    fderiv ℝ (fun y : E => cliffordC m (euclideanWedge y ξ)) x ξ = 0 := by
  rw [fderiv_cliffordC_euclideanWedge_left, euclideanWedge_self, map_zero]

/-- **Property 3, the proof, p. 8**: `⟨ξ, ∂ₓ⟩[|x ∧ ξ|²] = 0`. -/
theorem fderiv_wedgeNormSq_left_self (ξ x : E) :
    fderiv ℝ (fun y : E => wedgeNormSq y ξ) x ξ = 0 := by
  rw [fderiv_wedgeNormSq_left, wedgeNormSqDeriv]
  simp only [inner_zero_right, real_inner_comm ξ x, real_inner_self_eq_norm_sq]
  ring

/-- **Remark 1.2**: `x = x_∥ + x_⊥ = ⟨x, ξ⟩/|ξ|² ξ − (x ∧ ξ)/|ξ|² ξ`, `ξ ≠ 0`. -/
theorem euclideanVec_eq_parallel_sub_perp {ξ : E} (hξ : ξ ≠ 0) (x : E) :
    euclideanVec x = (⟪x, ξ⟫ / ‖ξ‖ ^ 2) • euclideanVec ξ -
      (‖ξ‖ ^ 2)⁻¹ • (euclideanWedge x ξ * euclideanVec ξ) := by
  have hn : ‖ξ‖ ^ 2 ≠ 0 := by positivity
  rw [euclideanWedge_mul_euclideanVec_right, smul_add, smul_smul, smul_smul, div_eq_inv_mul]
  field_simp
  module

/-- **Remark 1.2**: `∂ₓ = ∂ₓ_∥ + ∂ₓ_⊥ = ⟨∂ₓ, ξ⟩/|ξ|² ξ − (∂ₓ ∧ ξ)/|ξ|² ξ`, on smooth functions,
`ξ ≠ 0`. -/
theorem smoothDiracWeylC_dirac_eq_parallel_sub_perp {ξ : E} (hξ : ξ ≠ 0) (g : cliffordSmoothFun m)
    (x : E) :
    (smoothDiracWeylC m).dirac g x =
      ((‖ξ‖ ^ 2)⁻¹ : ℝ) • cliffordMulC (euclideanVec ξ) (fderiv ℝ g x ξ) -
        ((‖ξ‖ ^ 2)⁻¹ : ℝ) • ∑ j, cliffordMulC
          (euclideanWedge (EuclideanSpace.single j (1 : ℝ)) ξ * euclideanVec ξ)
            (fderiv ℝ g x (unitVec j)) := by
  rw [smoothDiracWeylC_dirac_apply, ← sum_coord_smul_fderiv, map_sum, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := euclideanVec_eq_parallel_sub_perp hξ (EuclideanSpace.single j (1 : ℝ))
  rw [euclideanVec_single, EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [h, sub_eq_add_neg, cliffordMulC_add, cliffordMulC_neg, cliffordMulC_smul, cliffordMulC_smul]
  simp only [add_apply, neg_apply, smul_apply, Complex.coe_smul,
    ContinuousLinearMap.map_smul_of_tower]
  module

/-- **Remark 1.2**: `(ξ − ξ/|ξ|² (ξ ∧ ∂ₓ))[J(x ∧ ξ)] = 0`, `ξ ≠ 0`. -/
theorem refined_fourierBesselKernelSmooth' (hm : 2 ≤ m) {ξ : E} (hξ : ξ ≠ 0) (x : E) :
    cliffordMulC (euclideanVec ξ) (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ x) -
      ((‖ξ‖ ^ 2)⁻¹ : ℝ) • cliffordMulC (euclideanVec ξ) (∑ j, cliffordMulC
        (euclideanWedge ξ (EuclideanSpace.single j (1 : ℝ)))
          (fderiv ℝ (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) x (unitVec j))) = 0 := by
  have h := refined_fourierBesselKernelSmooth hm ξ x
  rw [neg_add_eq_zero] at h
  rw [h, map_smul, Complex.coe_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, sub_self]

/-- **Property 2**: `J(x ∧ ξ) = K₁ + (x ∧ ξ) K₂` with `K₁`, `K₂` scalar functions of `|x ∧ ξ|²`:
a parabivector. -/
theorem fourierBesselKernel_parabivector :
    ∃ K₁ K₂ : ℝ → ℝ, ∀ x ξ : E, fourierBesselKernel m (x, ξ) =
      cliffordC m (K₁ (wedgeNormSq x ξ) • 1 + K₂ (wedgeNormSq x ξ) • euclideanWedge x ξ) :=
  ⟨besselProfile (fourierBesselIndex m), fun u => besselProfile (fourierBesselIndex m + 1) u / ((m : ℝ) - 1),
    fun _ _ => rfl⟩

end CliffordAnalysis

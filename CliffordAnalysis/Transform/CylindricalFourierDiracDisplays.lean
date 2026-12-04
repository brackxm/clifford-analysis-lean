/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourierKummer
public import CliffordAnalysis.Transform.CylindricalFourierOperational

/-!
# Two Dirac-operator displays of the cylindrical Fourier transform

The left Dirac operator `∂ₓ = ∑ⱼ eⱼ ∂_{xⱼ}` in two displays of [BDeSS09b, Chapter 6]:

* `cliffordC_cylKernelR_swap_eq`, `sum_cliffordMulC_fderiv_cylKernelR_swap_chain` — **(6.1)**,
  p. 80: where `x ∧ ξ ≠ 0`, `exp(ξ ∧ x) = cos|x ∧ ξ| − (x ∧ ξ)/|x ∧ ξ| sin|x ∧ ξ|` and
  `∂ₓ[exp(ξ ∧ x)] = −sin|x ∧ ξ| ∂ₓ[|x ∧ ξ|] − cos|x ∧ ξ|/|x ∧ ξ| ∂ₓ[|x ∧ ξ|](x ∧ ξ)
  + sin|x ∧ ξ|/|x ∧ ξ|² ∂ₓ[|x ∧ ξ|](x ∧ ξ) − sin|x ∧ ξ|/|x ∧ ξ| ∂ₓ[x ∧ ξ]`, the chain and product
  rules; (6.2), (6.3) and the outcome are `sum_cliffordMulC_fderiv_euclideanWedge`,
  `sum_fderiv_wedgeNorm_smul` (`Transform/FourierBesselKernelCalculus.lean`) and
  `sum_cliffordMulC_fderiv_cylKernelR_swap` (`Transform/CylindricalFourierOperational.lean`);
* `sum_cliffordMulC_fderiv_kummerM_neg_norm_sq`, `sum_cliffordMulC_fderiv_kummerM_gauss`,
  `cylFourier_gauss_multiplication_check` — **Remark 6.4**, p. 85, in Dirac-operator form:
  `∂_ξ[₁F₁(a; c; −|ξ|²/2)] = −(a/c) ₁F₁(a + 1; c + 1; −|ξ|²/2) ξ`, at `a = (m − 1)/2`, `c = 1/2`
  `∂_ξ[₁F₁((m − 1)/2; 1/2; −|ξ|²/2)] = −(m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ`, and the check of
  the multiplication rule on the Gaussian:
  `(2 − m)(2π)^{−m/2} ∫ sinc|x ∧ ξ| x e^{−|x|²/2} dV(x) = 𝓕_cyl[x e^{−|x|²/2}](ξ)
  + ∂_ξ 𝓕_cyl[e^{−|x|²/2}](−ξ) = (m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ
  + ∂_ξ[₁F₁((m − 1)/2; 1/2; −|ξ|²/2)] = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Finset
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## (6.1) -/

/-- **[BDeSS09b, (6.1)]**, p. 80, the first line: where `x ∧ ξ ≠ 0`,
`exp(ξ ∧ x) = cos|x ∧ ξ| − (x ∧ ξ)/|x ∧ ξ| sin|x ∧ ξ|`. -/
theorem cliffordC_cylKernelR_swap_eq {ξ y : E} (hy : wedgeNorm y ξ ≠ 0) :
    cliffordC m (cylKernelR ξ y) = Real.cos (wedgeNorm y ξ) • cliffordC m 1 +
      (-(Real.sin (wedgeNorm y ξ) / wedgeNorm y ξ)) • cliffordC m (euclideanWedge y ξ) := by
  have hw : wedgeNorm ξ y = wedgeNorm y ξ := by rw [wedgeNorm, wedgeNormSq_comm, ← wedgeNorm]
  rw [cylKernelR_eq_cos_sinc, hw, euclideanWedge_swap, Real.sinc_of_ne_zero hy, map_add, map_smul,
    map_smul, map_neg, smul_neg, neg_smul]

/-- **[BDeSS09b, (6.1)]**, p. 80: where `x ∧ ξ ≠ 0`,
`∂ₓ[exp(ξ ∧ x)] = −sin|x ∧ ξ| ∂ₓ[|x ∧ ξ|] − cos|x ∧ ξ|/|x ∧ ξ| ∂ₓ[|x ∧ ξ|](x ∧ ξ)
+ sin|x ∧ ξ|/|x ∧ ξ|² ∂ₓ[|x ∧ ξ|](x ∧ ξ) − sin|x ∧ ξ|/|x ∧ ξ| ∂ₓ[x ∧ ξ]`, with the vector
`∂ₓ[|x ∧ ξ|] = ∑ⱼ ∂_{xⱼ}|x ∧ ξ| eⱼ` and `∂ₓ[x ∧ ξ] = ∑ⱼ eⱼ ∂_{xⱼ}(x ∧ ξ)`. -/
theorem sum_cliffordMulC_fderiv_cylKernelR_swap_chain {ξ x : E} (hw : 0 < wedgeNormSq x ξ) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y : E => cliffordC m (cylKernelR ξ y)) x (unitVec j)) =
      cliffordC m (-(Real.sin (wedgeNorm x ξ)) •
          (∑ j, fderiv ℝ (fun y : E => wedgeNorm y ξ) x (unitVec j) •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) -
        (Real.cos (wedgeNorm x ξ) / wedgeNorm x ξ) •
          ((∑ j, fderiv ℝ (fun y : E => wedgeNorm y ξ) x (unitVec j) •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) * euclideanWedge x ξ) +
        (Real.sin (wedgeNorm x ξ) / wedgeNorm x ξ ^ 2) •
          ((∑ j, fderiv ℝ (fun y : E => wedgeNorm y ξ) x (unitVec j) •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) * euclideanWedge x ξ)) -
      (Real.sin (wedgeNorm x ξ) / wedgeNorm x ξ) • ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y : E => cliffordC m (euclideanWedge y ξ)) x (unitVec j)) := by
  have hn : 0 < wedgeNorm x ξ := Real.sqrt_pos.2 hw
  have hd : HasFDerivAt (fun y : E => wedgeNorm y ξ)
      (fderiv ℝ (fun y : E => wedgeNorm y ξ) x) x :=
    (((differentiable_wedgeNormSq_left (m := m) ξ) x).hasFDerivAt.sqrt
      hw.ne').differentiableAt.hasFDerivAt
  set w := wedgeNorm x ξ with hwdef
  set w' := fderiv ℝ (fun y : E => wedgeNorm y ξ) x with hw'def
  have hev : (fun y : E => cliffordC m (cylKernelR ξ y)) =ᶠ[𝓝 x] fun y =>
      Real.cos (wedgeNorm y ξ) • cliffordC m 1 +
        (-(Real.sin (wedgeNorm y ξ) / wedgeNorm y ξ)) • cliffordC m (euclideanWedge y ξ) := by
    filter_upwards [(continuous_wedgeNorm_left ξ).continuousAt.eventually_ne hn.ne'] with y hy
    exact cliffordC_cylKernelR_swap_eq hy
  have h0 : HasDerivAt Real.cos (-Real.sin w) w := Real.hasDerivAt_cos w
  have hcos : HasFDerivAt (fun y : E => Real.cos (wedgeNorm y ξ)) ((-Real.sin w) • w') x := by
    have h := h0.comp_hasFDerivAt x hd
    exact h
  have h1 : HasDerivAt (fun t : ℝ => -(Real.sin t / t))
      (-((Real.cos w * w - Real.sin w * 1) / w ^ 2)) w :=
    ((Real.hasDerivAt_sin w).div (hasDerivAt_id' w) hn.ne').neg
  have hg : HasFDerivAt (fun y : E => -(Real.sin (wedgeNorm y ξ) / wedgeNorm y ξ))
      ((-((Real.cos w * w - Real.sin w * 1) / w ^ 2)) • w') x := by
    have h := h1.comp_hasFDerivAt x hd
    exact h
  have hE : HasFDerivAt (fun y : E => cliffordC m (euclideanWedge y ξ))
      ((euclideanWedgeCL m).flip ξ) x := ((euclideanWedgeCL m).flip ξ).hasFDerivAt
  have hE' : ∀ v, ((euclideanWedgeCL m).flip ξ) v = cliffordC m (euclideanWedge v ξ) :=
    fun v => rfl
  have hG : HasFDerivAt (fun y : E => Real.cos (wedgeNorm y ξ) • cliffordC m 1 +
      (-(Real.sin (wedgeNorm y ξ) / wedgeNorm y ξ)) • cliffordC m (euclideanWedge y ξ))
      ((((-Real.sin w) • w').smulRight (cliffordC m 1)) +
        ((-(Real.sin w / w)) • ((euclideanWedgeCL m).flip ξ) +
          ((-((Real.cos w * w - Real.sin w * 1) / w ^ 2)) • w').smulRight
            (cliffordC m (euclideanWedge x ξ)))) x := by
    have h := (hcos.smul_const (cliffordC m 1)).add (hg.smul hE)
    exact h
  rw [hev.fderiv_eq, hG.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, hE', smul_eq_mul, fderiv_cliffordC_euclideanWedge_left,
    ← LinearMap.map_smul (cliffordC m), ← map_add, cliffordMulC_cliffordC, ← map_sum,
    ← map_sub]
  congr 1
  simp only [Finset.smul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [euclideanVec_single]
  have hs : -((Real.cos w * w - Real.sin w * 1) / w ^ 2) =
      -(Real.cos w / w) + Real.sin w / w ^ 2 := by
    field_simp; ring
  rw [hs]
  simp only [mul_add, mul_smul_comm, mul_one, smul_mul_assoc]
  module

/-! ## Remark 6.4 -/

/-- **[BDeSS09b, Remark 6.4]**, p. 85, in Dirac-operator form: for `c > 0`,
`∂_ξ[₁F₁(a; c; −|ξ|²/2)] = −(a/c) ₁F₁(a + 1; c + 1; −|ξ|²/2) ξ`. -/
theorem sum_cliffordMulC_fderiv_kummerM_neg_norm_sq (a : ℝ) {c : ℝ} (hc : 0 < c) (ξ : E) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun η : E => kummerM a c (-‖η‖ ^ 2 / 2) • cliffordC m 1) ξ (unitVec j)) =
      (-(a / c) * kummerM (a + 1) (c + 1) (-‖ξ‖ ^ 2 / 2)) • cliffordC m (euclideanVec ξ) := by
  have hq : HasFDerivAt (fun η : E => -‖η‖ ^ 2 / 2) ((-(1 / 2 : ℝ)) • (2 • innerSL ℝ ξ)) ξ := by
    have h := (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_smul (-(1 / 2 : ℝ))
    convert h using 1
    funext η
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hK := ((hasDerivAt_kummerM a hc (-‖ξ‖ ^ 2 / 2)).comp_hasFDerivAt ξ hq).smul_const
    (cliffordC m 1)
  have e : (fun η : E => kummerM a c (-‖η‖ ^ 2 / 2) • cliffordC m 1) =
      fun η => (kummerM a c ∘ fun η : E => -‖η‖ ^ 2 / 2) η • cliffordC m 1 := rfl
  rw [e, hK.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    smul_eq_mul, ← LinearMap.map_smul (cliffordC m), cliffordMulC_cliffordC, ← map_sum]
  congr 1
  rw [← sum_inner_single_smul_euclideanVec ξ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [euclideanVec_single, mul_smul_comm, mul_one, smul_smul]
  congr 1
  simp only [innerSL_apply_apply, nsmul_eq_mul, real_inner_comm]
  ring

/-- **[BDeSS09b, Remark 6.4]**, p. 85: `∂_ξ[₁F₁((m − 1)/2; 1/2; −|ξ|²/2)]
= −(m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ`. -/
theorem sum_cliffordMulC_fderiv_kummerM_gauss (ξ : E) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun η : E => kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖η‖ ^ 2 / 2) •
          cliffordC m 1) ξ (unitVec j)) =
      (-((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ) := by
  rw [sum_cliffordMulC_fderiv_kummerM_neg_norm_sq _ (by norm_num : (0 : ℝ) < 1 / 2),
    show ((m : ℝ) - 1) / 2 / (1 / 2) = (m : ℝ) - 1 by ring,
    show ((m : ℝ) - 1) / 2 + 1 = ((m : ℝ) + 1) / 2 by ring,
    show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num]

/-- **[BDeSS09b, Remark 6.4]**, p. 85, the check of the multiplication rule on the Gaussian,
`m ≥ 2`: `(2 − m)(2π)^{−m/2} ∫ sinc|x ∧ ξ| x e^{−|x|²/2} dV(x)
= 𝓕_cyl[x e^{−|x|²/2}](ξ) + ∂_ξ 𝓕_cyl[e^{−|x|²/2}](−ξ)
= (m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ + ∂_ξ[₁F₁((m − 1)/2; 1/2; −|ξ|²/2)] = 0`. -/
theorem cylFourier_gauss_multiplication_check (hm : 2 ≤ m) (ξ : E) :
    (((2 : ℝ) - m) * fourierBesselConst m) • ∫ x : E, Real.sinc (wedgeNorm x ξ) •
        (Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) =
      cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) ξ +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ (fun η : E =>
          cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (-η)) ξ
            (unitVec j)) ∧
    cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) ξ +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ (fun η : E =>
          cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (-η)) ξ
            (unitVec j)) =
      (((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m (euclideanVec ξ) +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j)
          (fderiv ℝ (fun η : E => kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖η‖ ^ 2 / 2) •
            cliffordC m 1) ξ (unitVec j)) ∧
    (((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m (euclideanVec ξ) +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j)
          (fderiv ℝ (fun η : E => kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖η‖ ^ 2 / 2) •
            cliffordC m 1) ξ (unitVec j)) = 0 := by
  have hfun : (fun η : E => cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1)
      (-η)) = fun η => kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖η‖ ^ 2 / 2) • cliffordC m 1 :=
    funext fun η => by rw [(cylFourier_gauss hm (-η)).1, norm_neg]
  have h2 : cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) ξ +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ (fun η : E =>
          cylFourier m (fun x : E => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (-η)) ξ
            (unitVec j)) =
      (((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m (euclideanVec ξ) +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j)
          (fderiv ℝ (fun η : E => kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖η‖ ^ 2 / 2) •
            cliffordC m 1) ξ (unitVec j)) := by
    rw [hfun, (cylFourier_gauss_vec hm ξ).1]
  have h3 : (((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m (euclideanVec ξ) +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j)
          (fderiv ℝ (fun η : E => kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖η‖ ^ 2 / 2) •
            cliffordC m 1) ξ (unitVec j)) = 0 := by
    rw [sum_cliffordMulC_fderiv_kummerM_gauss, ← add_smul, neg_mul, add_neg_cancel, zero_smul]
  refine ⟨?_, h2, h3⟩
  rw [h2, h3, integral_sinc_smul_gauss_vec, smul_zero]

end CliffordAnalysis

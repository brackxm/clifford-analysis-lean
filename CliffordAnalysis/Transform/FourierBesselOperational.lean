/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselKernelCalculus
public import CliffordAnalysis.Transform.CylindricalFourierSpectrum

/-!
# The operational rules of the Fourier–Bessel transform

[BDeSS09, §4.2, Proposition 2].  For the Fourier–Bessel transform `𝓕_bes` of
`Transform/FourierBesselTransform.lean`:

* `fourierBessel_add_mul_right` — **(i)** `𝓕_bes[fλ + gμ] = 𝓕_bes[f]λ + 𝓕_bes[g]μ`, `λ, μ ∈ ℂ_m`;
* `cliffordDagger_fourierBessel` — **(iii)** `(𝓕_bes[f](ξ))† = (2π)^{−m/2} ∫ f†(x) J(ξ ∧ x) dV(x)`;
* `fourierBessel_comp_smul` — **(iv)** `𝓕_bes[f(ax)](ξ) = a^{−m} 𝓕_bes[f](ξ/a)`;
* `fourierBessel_dirac_eq_neg_integral` — the Clifford–Stokes step of the proof of (v);
* `integral_dagger_fourierBessel_mul` — **(vii)**, the transfer formula, by Fubini;
* `fourierBessel_comp_spinSandwich` — **(viii)**, the rotation rule, through `x ↦ s x s̄`
  (`spinSandwich`, a linear isometry), `J(s̄ u s ∧ ξ) = s̄ J(u ∧ s ξ s̄) s`
  (`fourierBesselKernelR_spinSandwich_symm`) and `(s̄ a s)^ℓ = s̄ a^ℓ s` (`star_mul_pow_mul`).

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



/-- **Proposition 2 (i)**, the linearity with right Clifford scalars:
`𝓕_bes[f λ + g μ] = 𝓕_bes[f] λ + 𝓕_bes[g] μ`. -/
theorem fourierBessel_add_mul_right (hm : 2 ≤ m) (f g : CliffordSchwartz m)
    (lam mu : CliffordCoordVec m) (ξ : E) :
    fourierBessel m (fun x => cliffordCoordMul (f x) lam + cliffordCoordMul (g x) mu) ξ =
      cliffordCoordMul (fourierBessel m f ξ) lam + cliffordCoordMul (fourierBessel m g ξ) mu := by
  have hf := integrable_fourierBessel hm f ξ
  have hg := integrable_fourierBessel hm g ξ
  have hf' := ((cliffordCoordMulL m).flip lam).integrable_comp hf
  have hg' := ((cliffordCoordMulL m).flip mu).integrable_comp hg
  have e : ∀ x, cliffordCoordMul (fourierBesselKernel m (x, ξ))
      (cliffordCoordMul (f x) lam + cliffordCoordMul (g x) mu) =
      (cliffordCoordMulL m).flip lam (cliffordCoordMul (fourierBesselKernel m (x, ξ)) (f x)) +
        (cliffordCoordMulL m).flip mu (cliffordCoordMul (fourierBesselKernel m (x, ξ)) (g x)) :=
    fun x => by
      simp only [ContinuousLinearMap.flip_apply, cliffordCoordMulL_apply]
      rw [cliffordCoordMul_add_right, cliffordCoordMul_assoc, cliffordCoordMul_assoc]
  rw [fourierBessel, fourierBessel, fourierBessel]
  simp_rw [e]
  rw [integral_add hf' hg', ((cliffordCoordMulL m).flip lam).integral_comp_comm hf,
    ((cliffordCoordMulL m).flip mu).integral_comp_comm hg]
  simp only [ContinuousLinearMap.flip_apply, cliffordCoordMulL_apply, ← Complex.coe_smul,
    cliffordCoordMul_smul_left, smul_add]

/-- **Proposition 2 (iii)**, the Hermitean conjugation:
`(𝓕_bes[f](ξ))† = (2π)^{−m/2} ∫ f†(x) J(ξ ∧ x) dV(x)`. -/
theorem cliffordDagger_fourierBessel (hm : 2 ≤ m) (f : CliffordSchwartz m) (ξ : E) :
    cliffordDagger m (fourierBessel m f ξ) = fourierBesselConst m •
      ∫ x, cliffordCoordMul (cliffordDagger m (f x)) (fourierBesselKernel m (ξ, x)) := by
  rw [fourierBessel, map_smul, ← (cliffordDagger m).integral_comp_comm (integrable_fourierBessel hm f ξ)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [cliffordDagger_mul, (cliffordDagger_fourierBesselKernel x ξ).1]

theorem fourierBesselKernelR_smul_inv (x ξ : E) {c : ℝ} (hc : c ≠ 0) :
    fourierBesselKernelR (c • x) (c⁻¹ • ξ) = fourierBesselKernelR x ξ := by
  have hq : wedgeNormSq (c • x) (c⁻¹ • ξ) = wedgeNormSq x ξ := by
    rw [wedgeNormSq_smul_right, ← wedgeNormSq_comm, wedgeNormSq_smul_right, wedgeNormSq_comm,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]
  rw [fourierBesselKernelR, fourierBesselKernelR, hq, euclideanWedge_smul_left,
    euclideanWedge_smul_right, smul_smul c c⁻¹, mul_inv_cancel₀ hc, one_smul]

/-- **Proposition 2 (iv)**, the change of scale: `𝓕_bes[f(ax)](ξ) = a^{−m} 𝓕_bes[f](ξ/a)`,
`a > 0`. -/
theorem fourierBessel_comp_smul {a : ℝ} (ha : 0 < a) (f : E → CliffordCoordVec m) (ξ : E) :
    fourierBessel m (fun x => f (a • x)) ξ = (a ^ m)⁻¹ • fourierBessel m f (a⁻¹ • ξ) := by
  have h := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure E))
    (fun u => cliffordCoordMul (fourierBesselKernel m (u, a⁻¹ • ξ)) (f u)) a
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h
  rw [fourierBessel, fourierBessel, smul_comm, ← h]
  congr 2
  funext x
  rw [fourierBesselKernel, fourierBesselKernel, fourierBesselKernelR_smul_inv x ξ ha.ne']

/-- **Proposition 2 (v), the proof, p. 10**, by the Clifford–Stokes theorem:
`𝓕_bes[∂ₓ f](ξ) = −(2π)^{−m/2} ∫ [J(x ∧ ξ)]∂ₓ f(x) dV(x)`. -/
theorem fourierBessel_dirac_eq_neg_integral (hm : 2 ≤ m) (f : CliffordSchwartz m) (ξ : E) :
    fourierBessel m ((schwartzDiracWeyl m).dirac f) ξ = -(fourierBesselConst m •
      ∫ x, cliffordCoordMul (cliffordC m (∑ j, fourierBesselKernelDerivR x ξ
        (EuclideanSpace.single j (1 : ℝ)) 0 * euclideanCliffordGenerator j)) (f x)) := by
  have hK := hasTemperateGrowth_fourierBesselKernel (m := m) hm
  set e : Fin m → E := fun j => EuclideanSpace.single j (1 : ℝ) with he
  have hdirac : ∀ x, (schwartzDiracWeyl m).dirac f x =
      ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ f x (e j)) := fun x => by
    rw [← toSmoothC_apply, toSmoothC_dirac, smoothDiracWeylC_dirac_apply]
    rfl
  have hj : ∀ j x, cliffordCoordMul (fourierBesselKernel m (x, ξ))
      (cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ f x (e j))) =
      cliffordCoordMulR m (kernelMulRight (fourierBesselKernel m) (euclideanCliffordGenerator j)
        (x, ξ)) (fderiv ℝ f x (e j)) := fun j x => by
    rw [cliffordCoordMulR_apply, kernelMulRight, cliffordCoordMul_assoc,
      cliffordCoordMul_cliffordC_left]
  have hint : ∀ j, Integrable (fun x => cliffordCoordMulR m (kernelMulRight (fourierBesselKernel m)
      (euclideanCliffordGenerator j) (x, ξ)) (fderiv ℝ f x (e j))) := fun j => by
    have := integrable_kernel (cliffordCoordMulR m)
      (hasTemperateGrowth_kernelMulRight hK (euclideanCliffordGenerator j))
      (LineDeriv.lineDerivOp (e j) f) ξ
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using this
  have hibp : ∀ j, ∫ x, cliffordCoordMulR m (kernelMulRight (fourierBesselKernel m)
      (euclideanCliffordGenerator j) (x, ξ)) (fderiv ℝ f x (e j)) =
      -∫ x, cliffordCoordMul (cliffordC m (fourierBesselKernelDerivR x ξ (e j) 0 *
        euclideanCliffordGenerator j)) (f x) := fun j => by
    rw [kernelIntegral_lineDeriv (cliffordCoordMulR m)
      (hasTemperateGrowth_kernelMulRight hK (euclideanCliffordGenerator j)) f ξ (e j)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [fderiv_kernelMulRight hK, fderiv_fourierBesselKernel hm, cliffordCoordMulR_apply,
      cliffordCoordMul_cliffordC]
  have hint2 : ∀ j, Integrable (fun x => cliffordCoordMul (cliffordC m
      (fourierBesselKernelDerivR x ξ (e j) 0 * euclideanCliffordGenerator j)) (f x)) := fun j => by
    have := integrable_kernel (cliffordCoordMulR m) (hasTemperateGrowth_kernelMulRight
      (hasTemperateGrowth_fderiv_apply hK (e j, 0)) (euclideanCliffordGenerator j)) f ξ
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [cliffordCoordMulR_apply, kernelMulRight]
    rw [fderiv_fourierBesselKernel hm, cliffordCoordMul_cliffordC]
  rw [fourierBessel]
  simp_rw [hdirac, cliffordCoordMul_sum_right, hj]
  rw [integral_finsetSum _ fun j _ => hint j]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ => hint2 j, smul_neg]
  simp_rw [← cliffordCoordMul_sum_left, ← map_sum]
  rfl

/-- **Proposition 2 (vii)**, the transfer formula:
`∫ (𝓕_bes[f](ξ))† g(ξ) dV(ξ) = ∫ f†(ξ) 𝓕_bes[g](ξ) dV(ξ)`, `f`, `g` Schwartz. -/
theorem integral_dagger_fourierBessel_mul (hm : 2 ≤ m) (f g : CliffordSchwartz m) :
    ∫ ξ, cliffordCoordMul (cliffordDagger m (fourierBessel m f ξ)) (g ξ) =
      ∫ ξ, cliffordCoordMul (cliffordDagger m (f ξ)) (fourierBessel m g ξ) := by
  have hK := hasTemperateGrowth_fourierBesselKernel (m := m) hm
  obtain ⟨N, C, hC, hb⟩ := exists_norm_kernel_le hK
  obtain ⟨G, hG⟩ : ∃ G : E × E → CliffordCoordVec m, G = fun p => cliffordCoordMul
    (cliffordCoordMul (cliffordDagger m (f p.1)) (fourierBesselKernel m (p.2, p.1))) (g p.2) :=
    ⟨_, rfl⟩
  have hGc : Continuous G := by
    rw [hG]
    have hk : Continuous fun p : E × E => fourierBesselKernel m (p.2, p.1) :=
      hK.1.continuous.comp (continuous_snd.prodMk continuous_fst)
    exact (cliffordCoordMulL m).continuous₂.comp₂ ((cliffordCoordMulL m).continuous₂.comp₂
      ((cliffordDagger m).continuous.comp (f.continuous.comp continuous_fst)) hk)
      (g.continuous.comp continuous_snd)
  have hGi : Integrable G (volume.prod volume) := by
    have hI := ((f.integrable_one_add_norm_pow_mul N).mul_prod
      (g.integrable_one_add_norm_pow_mul N)).const_mul (2 ^ m * 2 ^ m * C)
    refine hI.mono' hGc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    calc ‖G p‖ ≤ 2 ^ m * (2 ^ m * (‖f p.1‖ * ‖fourierBesselKernel m (p.2, p.1)‖)) * ‖g p.2‖ := by
          rw [hG]
          refine (norm_cliffordCoordMul_le _ _).trans ?_
          gcongr
          refine (norm_cliffordCoordMul_le _ _).trans (le_of_eq ?_)
          rw [norm_cliffordDagger]; ring
      _ ≤ 2 ^ m * (2 ^ m * (‖f p.1‖ * (C * (1 + ‖p.2‖) ^ N * (1 + ‖p.1‖) ^ N))) * ‖g p.2‖ := by
          gcongr; exact hb _ _
      _ = 2 ^ m * 2 ^ m * C * ((1 + ‖p.1‖) ^ N * ‖f p.1‖ * ((1 + ‖p.2‖) ^ N * ‖g p.2‖)) := by ring
  have hL : ∀ ξ, cliffordCoordMul (cliffordDagger m (fourierBessel m f ξ)) (g ξ) =
      fourierBesselConst m • ∫ x, G (x, ξ) := fun ξ => by
    rw [hG, cliffordDagger_fourierBessel hm, ← Complex.coe_smul, cliffordCoordMul_smul_left,
      Complex.coe_smul]
    congr 1
    have hi : Integrable fun x => cliffordCoordMul (cliffordDagger m (f x))
        (fourierBesselKernel m (ξ, x)) := by
      have h1 := (cliffordDagger m).integrable_comp (integrable_fourierBessel hm f ξ)
      refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [cliffordDagger_mul, (cliffordDagger_fourierBesselKernel x ξ).1]
    have := ((cliffordCoordMulL m).flip (g ξ)).integral_comp_comm hi
    simp only [ContinuousLinearMap.flip_apply, cliffordCoordMulL_apply] at this
    exact this.symm
  have hR : ∀ x, cliffordCoordMul (cliffordDagger m (f x)) (fourierBessel m g x) =
      fourierBesselConst m • ∫ ξ, G (x, ξ) := fun x => by
    rw [hG, fourierBessel, ← Complex.coe_smul, cliffordCoordMul_smul_right, Complex.coe_smul]
    congr 1
    have := ((cliffordCoordMulL m) (cliffordDagger m (f x))).integral_comp_comm
      (integrable_fourierBessel hm g x)
    simp only [cliffordCoordMulL_apply] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [cliffordCoordMul_assoc]
  simp_rw [hL, hR]
  rw [integral_smul, integral_smul]
  congr 1
  exact (integral_integral_swap (f := fun x ξ => G (x, ξ)) hGi).symm

/-! ## The rotation rule -/

/-- The rotation `x ↦ s x s̄` of `ℝᵐ`, `s ∈ Spin(m)`, as a linear isometry. -/
def spinSandwich (s : spinGroup (euclideanQuadraticForm m)) : E ≃ₗᵢ[ℝ] E :=
  orthogonalIsometry (spinOrthogonal (star s))

/-- `(st) x (st)‾ = s (t x t̄) s̄` on vectors. -/
theorem spinSandwich_mul (s t : spinGroup (euclideanQuadraticForm m)) (y : E) :
    spinSandwich (s * t) y = spinSandwich s (spinSandwich t y) := by
  rw [spinSandwich, spinSandwich, spinSandwich, star_mul, spinOrthogonal_mul, orthogonalIsometry_mul]

/-- `x ↦ 1 x 1̄` is the identity. -/
theorem spinSandwich_one (x : E) : spinSandwich (1 : spinGroup (euclideanQuadraticForm m)) x = x := by
  rw [spinSandwich, star_one, spinOrthogonal_one, orthogonalIsometry_one]

/-- `s x s̄` is the vector `spinSandwich s x`. -/
theorem euclideanVec_spinSandwich (s : spinGroup (euclideanQuadraticForm m)) (x : E) :
    euclideanVec (spinSandwich s x) =
      (s : EuclideanCliffordAlgebra m) * euclideanVec x * star (s : EuclideanCliffordAlgebra m) := by
  have h := ι_linearSubstMap_spinMatrix (star s) (euclideanSpaceEquiv m x)
  rw [← orthogonalMatrix_spinOrthogonal, ← euclideanSpaceEquiv_orthogonalIsometry] at h
  rw [euclideanVec, spinSandwich]
  convert h using 1
  · rfl
  · rw [spinGroup.coe_star, star_star]; rfl

/-- **Proposition 2 (viii), the proof, p. 11**: `(s̄ (x ∧ t) s)^ℓ = s̄ (x ∧ t)^ℓ s`. -/
theorem star_mul_pow_mul (s : spinGroup (euclideanQuadraticForm m)) (a : EuclideanCliffordAlgebra m)
    (l : ℕ) : (star (s : EuclideanCliffordAlgebra m) * a * s) ^ l =
      star (s : EuclideanCliffordAlgebra m) * a ^ l * s :=
  Units.conj_pow ⟨_, _, spinGroup.star_mul_self_of_mem s.2, spinGroup.mul_star_self_of_mem s.2⟩ a l

/-- **Proposition 2 (viii), the proof, p. 11**: with `x = s̄ u s`,
`x ∧ ξ = s̄ (u ∧ s ξ s̄) s`. -/
theorem euclideanWedge_spinSandwich_symm (s : spinGroup (euclideanQuadraticForm m)) (u ξ : E) :
    euclideanWedge ((spinSandwich s).symm u) ξ =
      star (s : EuclideanCliffordAlgebra m) * euclideanWedge u (spinSandwich s ξ) * s := by
  have hu : euclideanVec u = (s : EuclideanCliffordAlgebra m) * euclideanVec ((spinSandwich s).symm u) *
      star (s : EuclideanCliffordAlgebra m) := by
    rw [← euclideanVec_spinSandwich, LinearIsometryEquiv.apply_symm_apply]
  have hin : ⟪(spinSandwich s).symm u, ξ⟫ = ⟪u, spinSandwich s ξ⟫ := by
    rw [← (spinSandwich s).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have h1 := spinGroup.star_mul_self_of_mem s.2
  have h2 := spinGroup.mul_star_self_of_mem s.2
  rw [euclideanWedge_eq, euclideanWedge_eq, euclideanVec_spinSandwich, hu, hin]
  simp only [Algebra.algebraMap_eq_smul_one]
  set x := euclideanVec ((spinSandwich s).symm u)
  set S := (s : EuclideanCliffordAlgebra m)
  calc x * euclideanVec ξ + ⟪u, spinSandwich s ξ⟫ • 1 =
      (star S * S) * x * euclideanVec ξ * (star S * S) + ⟪u, spinSandwich s ξ⟫ • (star S * S) := by
        rw [h1, mul_one, one_mul]
    _ = star S * (S * x * star S * (S * euclideanVec ξ * star S) + ⟪u, spinSandwich s ξ⟫ • 1) * S := by
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
        congr 1
        rw [show star S * (S * x * star S * (S * euclideanVec ξ * star S)) * S =
          (star S * S) * x * (star S * S) * euclideanVec ξ * (star S * S) by noncomm_ring, h1]
        simp

/-- `|s̄ u s ∧ ξ|² = |u ∧ s ξ s̄|²`. -/
theorem wedgeNormSq_spinSandwich_symm (s : spinGroup (euclideanQuadraticForm m)) (u ξ : E) :
    wedgeNormSq ((spinSandwich s).symm u) ξ = wedgeNormSq u (spinSandwich s ξ) := by
  rw [wedgeNormSq, wedgeNormSq, LinearIsometryEquiv.norm_map, ← (spinSandwich s).norm_map ξ,
    ← (spinSandwich s).inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-- **Proposition 2 (viii), the proof, p. 11**: `J(s̄ u s ∧ ξ) = J(s̄(u ∧ sξs̄)s) = s̄ J(u ∧ sξs̄) s`. -/
theorem fourierBesselKernelR_spinSandwich_symm (s : spinGroup (euclideanQuadraticForm m)) (u ξ : E) :
    fourierBesselKernelR ((spinSandwich s).symm u) ξ =
      star (s : EuclideanCliffordAlgebra m) * fourierBesselKernelR u (spinSandwich s ξ) * s := by
  rw [fourierBesselKernelR, fourierBesselKernelR, wedgeNormSq_spinSandwich_symm,
    euclideanWedge_spinSandwich_symm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    spinGroup.star_mul_self_of_mem s.2, mul_smul_comm, smul_mul_assoc]

/-- **Proposition 2 (viii)**, the rotation rule: for `s ∈ Spin(m)`,
`𝓕_bes[f(s x s̄)](ξ) = s̄ 𝓕_bes[s f(x)](s ξ s̄) = s̄ 𝓕_bes[s f(x) s̄](s ξ s̄) s`. -/
theorem fourierBessel_comp_spinSandwich (s : spinGroup (euclideanQuadraticForm m))
    (f : E → CliffordCoordVec m) (ξ : E) :
    fourierBessel m (fun x => f (spinSandwich s x)) ξ =
      cliffordMulC (star (s : EuclideanCliffordAlgebra m))
        (fourierBessel m (fun x => cliffordMulC (s : EuclideanCliffordAlgebra m) (f x))
          (spinSandwich s ξ)) ∧
    cliffordMulC (star (s : EuclideanCliffordAlgebra m))
        (fourierBessel m (fun x => cliffordMulC (s : EuclideanCliffordAlgebra m) (f x))
          (spinSandwich s ξ)) =
      cliffordMulRightC (s : EuclideanCliffordAlgebra m) (cliffordMulC (star (s : EuclideanCliffordAlgebra m))
        (fourierBessel m (fun x => cliffordMulRightC (star (s : EuclideanCliffordAlgebra m))
          (cliffordMulC (s : EuclideanCliffordAlgebra m) (f x))) (spinSandwich s ξ))) := by
  have h1 := spinGroup.star_mul_self_of_mem s.2
  have h2 := spinGroup.mul_star_self_of_mem s.2
  refine ⟨?_, ?_⟩
  · have hmp := (spinSandwich s).measurePreserving
    have h := MeasurePreserving.integral_comp' (f := (spinSandwich s).toHomeomorph.toMeasurableEquiv)
      hmp (fun u => cliffordCoordMul (fourierBesselKernel m ((spinSandwich s).symm u, ξ)) (f u))
    simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.symm_apply_apply] at h
    have e : ∀ u, cliffordCoordMul (fourierBesselKernel m ((spinSandwich s).symm u, ξ)) (f u) =
        cliffordMulCEquiv (m := m) h1 h2 (cliffordCoordMul (fourierBesselKernel m (u, spinSandwich s ξ))
          (cliffordMulC (s : EuclideanCliffordAlgebra m) (f u))) := fun u => by
      rw [cliffordMulCEquiv, ContinuousLinearEquiv.equivOfInverse_apply, fourierBesselKernel,
        fourierBesselKernel, fourierBesselKernelR_spinSandwich_symm, cliffordCoordMul_cliffordC_left,
        cliffordCoordMul_cliffordC_left, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply, cliffordMulC_mul, cliffordMulC_mul, mul_assoc]
    have hint : ∫ u, cliffordCoordMul (fourierBesselKernel m ((spinSandwich s).symm u, ξ)) (f u) =
        cliffordMulC (star (s : EuclideanCliffordAlgebra m)) (∫ u, cliffordCoordMul
          (fourierBesselKernel m (u, spinSandwich s ξ))
            (cliffordMulC (s : EuclideanCliffordAlgebra m) (f u))) := by
      simp_rw [e]
      exact (cliffordMulCEquiv (m := m) h1 h2).integral_comp_comm _
    rw [fourierBessel, h, hint, fourierBessel, ContinuousLinearMap.map_smul_of_tower]
  · rw [fourierBessel, fourierBessel]
    have e : ∀ u, cliffordCoordMul (fourierBesselKernel m (u, spinSandwich s ξ))
        (cliffordMulRightC (star (s : EuclideanCliffordAlgebra m))
          (cliffordMulC (s : EuclideanCliffordAlgebra m) (f u))) =
        cliffordMulRightCEquiv (m := m) h1 h2 (cliffordCoordMul (fourierBesselKernel m (u, spinSandwich s ξ))
          (cliffordMulC (s : EuclideanCliffordAlgebra m) (f u))) := fun u => by
      rw [cliffordMulRightCEquiv, ContinuousLinearEquiv.equivOfInverse_apply,
        ← cliffordCoordMul_cliffordC_right, ← cliffordCoordMul_cliffordC_right, cliffordCoordMul_assoc]
    simp_rw [e]
    rw [(cliffordMulRightCEquiv (m := m) h1 h2).integral_comp_comm, cliffordMulRightCEquiv,
      ContinuousLinearEquiv.equivOfInverse_apply,
      ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.map_smul_of_tower]
    congr 1
    rw [← cliffordCoordMul_cliffordC_left, ← cliffordCoordMul_cliffordC_left,
      ← cliffordCoordMul_cliffordC_right, ← cliffordCoordMul_cliffordC_right, cliffordCoordMul_assoc,
      cliffordCoordMul_assoc, cliffordCoordMul_cliffordC, h1, cliffordCoordMul_cliffordC_right,
      cliffordMulRightC_one_apply]

/-- **§2, p. 4**: `T(x) = s x s̄ = (−s) x (−s̄)`, the double covering. -/
theorem neg_mul_mul_star_neg (s x : EuclideanCliffordAlgebra m) :
    -s * x * star (-s) = s * x * star s := by
  rw [star_neg]; noncomm_ring

/-- **Proposition 1**: for `m = 2`, `𝓕_bes[f](ξ) = 𝓕_cyl[f](ξ) = 𝓕_{𝓗^−}[f](ξ) = 𝓕_{𝓗^+}[f](−ξ)`. -/
theorem fourierBessel_two_eq (f : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierBessel 2 f ξ = cylFourier 2 f ξ ∧ cylFourier 2 f ξ = planeCliffordFourier (-1) f ξ ∧
      planeCliffordFourier (-1) f ξ = planeCliffordFourier 1 f (-ξ) := by
  obtain ⟨h1, h2⟩ := fourierBessel_two f ξ
  rw [cylFourier_two_eq_fourierBessel]
  exact ⟨rfl, h1, h1.symm.trans h2⟩

end CliffordAnalysis

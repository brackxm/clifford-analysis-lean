/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselOperational
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# The operational rules of the cylindrical Fourier transform

[BDeSS09b, §§6.1–6.2, pp. 76–81] (the survey's chapter on [BDeSS10b]).  For the cylindrical Fourier
transform `𝓕_cyl` of `Transform/CylindricalFourier.lean`, with kernel `e^{x ∧ ξ}` (`cylKernelR`):

* `planeCliffordFourier_eq_cylFourier` — **Remark 6.1**: in dimension two
  `𝓕_{𝓗^±}[f](ξ) = 𝓕_cyl[f](∓ξ)`;
* `euclideanWedge_mul_self_eq_neg_wedgeNorm_sq`, `norm_cliffordC_euclideanWedge`,
  `cliffordDagger_mul_self_euclideanWedge` — **Lemma 6.1**
  `(x ∧ t)² = −|x ∧ t|² = ⟨x, t⟩² − |x|²|t|²`, with the Clifford norm `|x ∧ t|² = [(x ∧ t)†(x ∧ t)]₀`;
  `euclideanWedge_sub_smul_self`,
  `euclideanWedge_eq_mul_of_inner_eq_zero` — the steps `x ∧ t = x ∧ t⊥ = x t⊥` of its proof;
* `cylKernelR_eq_cos_add_sin_smul`, `wedgeUnit_mul_self` — **Proposition 6.1** in the form
  `e^{x ∧ ξ} = cos|x ∧ ξ| + I sin|x ∧ ξ|`, `I = (x ∧ ξ)/|x ∧ ξ|`, and **Remark 6.2** `I² = −1`;
  `cylKernelR_eq_cos_add_sum_monomial` — the kernel is a parabivector, a scalar plus a combination
  of the `eᵢeⱼ`, `i < j`;
* `cylFourier_add_mul_right` — **Proposition 6.2 (i)**, linearity with right Clifford constants;
* `cliffordDagger_cliffordC_cylKernelR`, `cliffordDagger_cylFourier` — **(iii)**,
  `(e^{x ∧ ξ})† = e^{ξ ∧ x}` and `(𝓕_cyl[f](ξ))† = (2π)^{−m/2} ∫ f†(x) e^{ξ ∧ x} dV(x)`;
* `cylFourier_comp_smul` — **(iv)**, `𝓕_cyl[f(ax)](ξ) = a^{−m} 𝓕_cyl[f](ξ/a)`;
* `integral_dagger_cylFourier_mul` — **(vii)**, the transfer formula, for integrable `f`, `g`;
* `cylFourier_comp_spinSandwich`, `cylFourier_comp_spinSandwich_star` — **(viii)**, the rotation
  rule, `𝓕_cyl[f(s̄ x s)](ξ) = s 𝓕_cyl[s̄ f(x)](s̄ ξ s)`;
* `cylKernelR_mul_euclideanVec`, `sum_cliffordMulC_fderiv_cylKernelR_swap` — the proof of (v): the
  left Dirac operator in `x` of `e^{ξ ∧ x}`, `∂ₓ[e^{ξ ∧ x}] = ξ e^{ξ ∧ x} − (2 − m) ξ sinc|x ∧ ξ|`
  (the derivatives (6.2), (6.3) of `x ∧ ξ`, `|x ∧ ξ|²`, `|x ∧ ξ|` are
  `sum_cliffordMulC_fderiv_euclideanWedge`, `sum_fderiv_wedgeNormSq_smul`,
  `sum_fderiv_wedgeNorm_smul` of `Transform/FourierBesselKernelCalculus.lean`);
* `exists_euclideanWedge_mul_ne` — **Remark 6.3**: for `m ≥ 3` there are `u`, `x`, `ξ` with
  `(u ∧ ξ)(x ∧ ξ) ≠ ±(x ∧ ξ)(u ∧ ξ)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## Remark 6.1: dimension two -/

/-- **Remark 6.1**: in dimension two, `𝓕_{𝓗^+}[f](ξ) = 𝓕_cyl[f](−ξ)` and
`𝓕_{𝓗^−}[f](ξ) = 𝓕_cyl[f](ξ)`. -/
theorem planeCliffordFourier_eq_cylFourier (f : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    planeCliffordFourier 1 f ξ = cylFourier 2 f (-ξ) ∧
      planeCliffordFourier (-1) f ξ = cylFourier 2 f ξ := by
  refine ⟨?_, (cylFourier_two f ξ).symm⟩
  rw [cylFourier_two, planeCliffordFourier_neg, neg_neg]

/-! ## Lemma 6.1 -/

/-- **Lemma 6.1**: `(x ∧ t)² = −|x ∧ t|² = ⟨x, t⟩² − |x|²|t|²`. -/
theorem euclideanWedge_mul_self_eq_neg_wedgeNorm_sq (x t : E) :
    euclideanWedge x t * euclideanWedge x t = algebraMap ℝ _ (-(wedgeNorm x t ^ 2)) ∧
      -(wedgeNorm x t ^ 2) = ⟪x, t⟫ ^ 2 - ‖x‖ ^ 2 * ‖t‖ ^ 2 := by
  rw [wedgeNorm_sq]
  exact euclideanWedge_mul_self_eq x t

/-- The scalar part of a real scalar: `[r]₀ = r`. -/
theorem cliffordC_algebraMap_empty (r : ℝ) :
    cliffordC m (algebraMap ℝ (EuclideanCliffordAlgebra m) r) ∅ = r := by
  have h1 : euclideanCliffordCoordinateEquiv m 1 ∅ = 1 := by
    rw [← euclideanCliffordBasis_empty, euclideanCliffordCoordinateEquiv_basis_apply]; simp
  simp [cliffordC_apply, Algebra.algebraMap_eq_smul_one, h1]

/-- **Lemma 6.1, the proof**: the Clifford norm `[(x ∧ t)†(x ∧ t)]₀ = −[(x ∧ t)²]₀ = |x ∧ t|²`. -/
theorem cliffordDagger_mul_self_euclideanWedge (x t : E) :
    cliffordCoordMul (cliffordDagger m (cliffordC m (euclideanWedge x t)))
        (cliffordC m (euclideanWedge x t)) ∅ = ((wedgeNorm x t ^ 2 : ℝ) : ℂ) := by
  rw [cliffordDagger_cliffordC, cliffordConj_euclideanWedge, cliffordCoordMul_cliffordC, neg_mul,
    (euclideanWedge_mul_self_eq_neg_wedgeNorm_sq x t).1, ← map_neg, neg_neg,
    cliffordC_algebraMap_empty]

/-- **Lemma 6.1**: the norm of the bivector `x ∧ t` in `ℂ_m` is `|x ∧ t|`. -/
theorem norm_cliffordC_euclideanWedge (x t : E) :
    ‖cliffordC m (euclideanWedge x t)‖ = wedgeNorm x t := by
  have h := norm_sq_eq_cliffordDagger_mul_self (cliffordC m (euclideanWedge x t))
  rw [cliffordDagger_mul_self_euclideanWedge] at h
  have h' : ‖cliffordC m (euclideanWedge x t)‖ ^ 2 = wedgeNorm x t ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (wedgeNorm_nonneg x t) two_ne_zero).1 h'

/-- **Lemma 6.1, the proof**: `x ∧ t = x ∧ t⊥` for `t⊥ = t − c x`. -/
theorem euclideanWedge_sub_smul_self (x t : E) (c : ℝ) :
    euclideanWedge x (t - c • x) = euclideanWedge x t := by
  rw [sub_eq_add_neg, euclideanWedge_add_right, ← neg_smul, euclideanWedge_smul_right,
    euclideanWedge_self, smul_zero, add_zero]

/-- **Lemma 6.1, the proof**: `x ∧ t⊥ = x t⊥` for `t⊥ ⊥ x`. -/
theorem euclideanWedge_eq_mul_of_inner_eq_zero {x t : E} (h : ⟪x, t⟫ = 0) :
    euclideanWedge x t = euclideanVec x * euclideanVec t := by
  rw [euclideanWedge_eq, h, map_zero, add_zero]

/-! ## Proposition 6.1 and Remark 6.2 -/

/-- **Proposition 6.1**: for `x ∧ ξ ≠ 0`, `e^{x ∧ ξ} = cos|x ∧ ξ| + I sin|x ∧ ξ|` with
`I = (x ∧ ξ)/|x ∧ ξ|`. -/
theorem cylKernelR_eq_cos_add_sin_smul {x ξ : E} (h : wedgeNorm x ξ ≠ 0) :
    cylKernelR x ξ = Real.cos (wedgeNorm x ξ) • (1 : EuclideanCliffordAlgebra m) +
      Real.sin (wedgeNorm x ξ) • ((wedgeNorm x ξ)⁻¹ • euclideanWedge x ξ) := by
  rw [cylKernelR_eq_cos_sinc, Real.sinc_of_ne_zero h, smul_smul, div_eq_mul_inv]

/-- **Remark 6.2 (2)**: `I = (x ∧ ξ)/|x ∧ ξ|` satisfies `I² = −1`. -/
theorem wedgeUnit_mul_self {x ξ : E} (h : wedgeNorm x ξ ≠ 0) :
    ((wedgeNorm x ξ)⁻¹ • euclideanWedge x ξ) * ((wedgeNorm x ξ)⁻¹ • euclideanWedge x ξ) =
      -1 := by
  rw [smul_mul_smul_comm, (euclideanWedge_mul_self_eq_neg_wedgeNorm_sq x ξ).1,
    Algebra.algebraMap_eq_smul_one, smul_smul,
    show (wedgeNorm x ξ)⁻¹ * (wedgeNorm x ξ)⁻¹ * -(wedgeNorm x ξ ^ 2) = -1 by field_simp,
    neg_one_smul]

/-- **Remark 6.2 (1)**: the kernel is parabivector-valued,
`e^{x ∧ ξ} = cos|x ∧ ξ| + sinc|x ∧ ξ| ∑_{i<j} (xᵢξⱼ − xⱼξᵢ) eᵢeⱼ`. -/
theorem cylKernelR_eq_cos_add_sum_monomial (x ξ : E) :
    cylKernelR x ξ = Real.cos (wedgeNorm x ξ) • (1 : EuclideanCliffordAlgebra m) +
      Real.sinc (wedgeNorm x ξ) • ∑ i, ∑ j, (if i < j then (x i * ξ j - x j * ξ i) else 0) •
        euclideanCliffordMonomial m {i, j} := by
  rw [cylKernelR_eq_cos_sinc, sum_sum_ite_smul_monomial_eq_wedgeBivector]
  rfl

/-! ## Proposition 6.2 -/

/-- `x ↦ e^{x ∧ ξ} f(x)` is integrable for integrable `f`. -/
theorem integrable_cliffordCoordMul_cylKernel {f : E → CliffordCoordVec m} (hf : Integrable f)
    (ξ : E) : Integrable (fun x => cliffordCoordMul (cylKernel m (x, ξ)) (f x)) := by
  simp only [cliffordCoordMul_cylKernel]
  exact integrable_cylKernel_mul hf ξ

/-- **Proposition 6.2 (i)**, the linearity with right Clifford constants:
`𝓕_cyl[f λ + g μ] = 𝓕_cyl[f] λ + 𝓕_cyl[g] μ`, `λ, μ ∈ ℂ_m`. -/
theorem cylFourier_add_mul_right {f g : E → CliffordCoordVec m} (hf : Integrable f)
    (hg : Integrable g) (lam mu : CliffordCoordVec m) (ξ : E) :
    cylFourier m (fun x => cliffordCoordMul (f x) lam + cliffordCoordMul (g x) mu) ξ =
      cliffordCoordMul (cylFourier m f ξ) lam + cliffordCoordMul (cylFourier m g ξ) mu := by
  have hf1 := integrable_cliffordCoordMul_cylKernel hf ξ
  have hg1 := integrable_cliffordCoordMul_cylKernel hg ξ
  have hf' := ((cliffordCoordMulL m).flip lam).integrable_comp hf1
  have hg' := ((cliffordCoordMulL m).flip mu).integrable_comp hg1
  have e : ∀ x, cliffordCoordMul (cylKernel m (x, ξ))
      (cliffordCoordMul (f x) lam + cliffordCoordMul (g x) mu) =
      (cliffordCoordMulL m).flip lam (cliffordCoordMul (cylKernel m (x, ξ)) (f x)) +
        (cliffordCoordMulL m).flip mu (cliffordCoordMul (cylKernel m (x, ξ)) (g x)) :=
    fun x => by
      simp only [ContinuousLinearMap.flip_apply, cliffordCoordMulL_apply]
      rw [cliffordCoordMul_add_right, cliffordCoordMul_assoc, cliffordCoordMul_assoc]
  rw [cylFourier, cylFourier, cylFourier]
  simp_rw [e]
  rw [integral_add hf' hg', ((cliffordCoordMulL m).flip lam).integral_comp_comm hf1,
    ((cliffordCoordMulL m).flip mu).integral_comp_comm hg1]
  simp only [ContinuousLinearMap.flip_apply, cliffordCoordMulL_apply, ← Complex.coe_smul,
    cliffordCoordMul_smul_left, smul_add]

/-- **Proposition 6.2 (iii), the proof**: `(e^{x ∧ ξ})† = cos|x ∧ ξ| + (ξ ∧ x) sinc|x ∧ ξ|
= e^{ξ ∧ x}`. -/
theorem cliffordDagger_cliffordC_cylKernelR (x ξ : E) :
    cliffordDagger m (cliffordC m (cylKernelR x ξ)) = cliffordC m (cylKernelR ξ x) := by
  rw [cliffordDagger_cliffordC, cylKernelR, cylKernelR, map_add, map_smul, map_smul,
    cliffordConj_one, cliffordConj_euclideanWedge, ← euclideanWedge_swap, wedgeNormSq_comm]

/-- **Proposition 6.2 (iii)**, the Hermitean conjugation:
`(𝓕_cyl[f](ξ))† = (2π)^{−m/2} ∫ f†(x) e^{ξ ∧ x} dV(x)`. -/
theorem cliffordDagger_cylFourier {f : E → CliffordCoordVec m} (hf : Integrable f) (ξ : E) :
    cliffordDagger m (cylFourier m f ξ) = fourierBesselConst m •
      ∫ x, cliffordCoordMul (cliffordDagger m (f x)) (cliffordC m (cylKernelR ξ x)) := by
  rw [cylFourier, map_smul, ← (cliffordDagger m).integral_comp_comm
    (integrable_cliffordCoordMul_cylKernel hf ξ)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [cliffordDagger_mul, cylKernel, cliffordDagger_cliffordC_cylKernelR]

/-- `e^{(cx) ∧ (ξ/c)} = e^{x ∧ ξ}`. -/
theorem cylKernelR_smul_inv (x ξ : E) {c : ℝ} (hc : c ≠ 0) :
    cylKernelR (c • x) (c⁻¹ • ξ) = cylKernelR x ξ := by
  have hq : wedgeNormSq (c • x) (c⁻¹ • ξ) = wedgeNormSq x ξ := by
    rw [wedgeNormSq_smul_right, ← wedgeNormSq_comm, wedgeNormSq_smul_right, wedgeNormSq_comm,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]
  rw [cylKernelR, cylKernelR, hq, euclideanWedge_smul_left, euclideanWedge_smul_right,
    smul_smul c c⁻¹, mul_inv_cancel₀ hc, one_smul]

/-- **Proposition 6.2 (iv)**, the change of scale: `𝓕_cyl[f(ax)](ξ) = a^{−m} 𝓕_cyl[f](ξ/a)`,
`a > 0`. -/
theorem cylFourier_comp_smul {a : ℝ} (ha : 0 < a) (f : E → CliffordCoordVec m) (ξ : E) :
    cylFourier m (fun x => f (a • x)) ξ = (a ^ m)⁻¹ • cylFourier m f (a⁻¹ • ξ) := by
  have h := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure E))
    (fun u => cliffordCoordMul (cylKernel m (u, a⁻¹ • ξ)) (f u)) a
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h
  rw [cylFourier, cylFourier, smul_comm, ← h]
  congr 2
  funext x
  rw [cylKernel, cylKernel, cylKernelR_smul_inv x ξ ha.ne']

/-- **Proposition 6.2 (vii)**, the transfer formula:
`∫ (𝓕_cyl[f](ξ))† g(ξ) dV(ξ) = ∫ f†(ξ) 𝓕_cyl[g](ξ) dV(ξ)`, `f`, `g` integrable. -/
theorem integral_dagger_cylFourier_mul {f g : E → CliffordCoordVec m} (hf : Integrable f)
    (hg : Integrable g) :
    ∫ ξ, cliffordCoordMul (cliffordDagger m (cylFourier m f ξ)) (g ξ) =
      ∫ ξ, cliffordCoordMul (cliffordDagger m (f ξ)) (cylFourier m g ξ) := by
  obtain ⟨G, hG⟩ : ∃ G : E × E → CliffordCoordVec m, G = fun p => cliffordCoordMul
      (cliffordCoordMul (cliffordDagger m (f p.1)) (cylKernel m (p.2, p.1))) (g p.2) :=
    ⟨_, rfl⟩
  have hk : Continuous fun p : E × E => cylKernel m (p.2, p.1) :=
    (hasTemperateGrowth_cylKernel (m := m)).1.continuous.comp
      (continuous_snd.prodMk continuous_fst)
  have hGm : AEStronglyMeasurable G (volume.prod volume) := by
    have hd : AEStronglyMeasurable (fun p : E × E => cliffordDagger m (f p.1))
        (volume.prod volume) :=
      (cliffordDagger m).continuous.comp_aestronglyMeasurable hf.1.comp_fst
    rw [hG]
    exact (cliffordCoordMulL m).aestronglyMeasurable_comp₂
      ((cliffordCoordMulL m).aestronglyMeasurable_comp₂ hd hk.aestronglyMeasurable)
      hg.1.comp_snd
  have hGi : Integrable G (volume.prod volume) := by
    refine ((hf.norm.mul_prod hg.norm).const_mul (2 ^ m * 2 ^ m)).mono' hGm
      (Eventually.of_forall fun p => ?_)
    rw [hG]
    calc ‖_‖ ≤ 2 ^ m * (2 ^ m * (‖f p.1‖ * ‖cylKernel m (p.2, p.1)‖)) * ‖g p.2‖ := by
          refine (norm_cliffordCoordMul_le _ _).trans ?_
          gcongr
          refine (norm_cliffordCoordMul_le _ _).trans (le_of_eq ?_)
          rw [norm_cliffordDagger]; ring
      _ = 2 ^ m * 2 ^ m * (‖f p.1‖ * ‖g p.2‖) := by
          rw [cylKernel, norm_cliffordC_cylKernelR]; ring
  have hL : ∀ ξ, cliffordCoordMul (cliffordDagger m (cylFourier m f ξ)) (g ξ) =
      fourierBesselConst m • ∫ x, G (x, ξ) := fun ξ => by
    rw [hG, cliffordDagger_cylFourier hf, ← Complex.coe_smul, cliffordCoordMul_smul_left,
      Complex.coe_smul]
    congr 1
    have hi : Integrable fun x => cliffordCoordMul (cliffordDagger m (f x))
        (cylKernel m (ξ, x)) := by
      have h1 := (cliffordDagger m).integrable_comp (integrable_cliffordCoordMul_cylKernel hf ξ)
      refine h1.congr (Eventually.of_forall fun x => ?_)
      simp only
      rw [cliffordDagger_mul, cylKernel, cylKernel, cliffordDagger_cliffordC_cylKernelR]
    have := ((cliffordCoordMulL m).flip (g ξ)).integral_comp_comm hi
    simp only [ContinuousLinearMap.flip_apply, cliffordCoordMulL_apply] at this
    exact this.symm
  have hR : ∀ x, cliffordCoordMul (cliffordDagger m (f x)) (cylFourier m g x) =
      fourierBesselConst m • ∫ ξ, G (x, ξ) := fun x => by
    rw [hG, cylFourier, ← Complex.coe_smul, cliffordCoordMul_smul_right, Complex.coe_smul]
    congr 1
    have := ((cliffordCoordMulL m) (cliffordDagger m (f x))).integral_comp_comm
      (integrable_cliffordCoordMul_cylKernel hg x)
    simp only [cliffordCoordMulL_apply] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [cliffordCoordMul_assoc]
  simp_rw [hL, hR]
  rw [integral_smul, integral_smul]
  congr 1
  exact (integral_integral_swap (f := fun x ξ => G (x, ξ)) hGi).symm

/-! ## The rotation rule -/

/-- **Proposition 6.2 (viii), the proof**: `e^{s̄ u s ∧ ξ} = s̄ e^{u ∧ s ξ s̄} s`. -/
theorem cylKernelR_spinSandwich_symm (s : spinGroup (euclideanQuadraticForm m)) (u ξ : E) :
    cylKernelR ((spinSandwich s).symm u) ξ =
      star (s : EuclideanCliffordAlgebra m) * cylKernelR u (spinSandwich s ξ) * s := by
  rw [cylKernelR, cylKernelR, wedgeNormSq_spinSandwich_symm,
    euclideanWedge_spinSandwich_symm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    spinGroup.star_mul_self_of_mem s.2, mul_smul_comm, smul_mul_assoc]

/-- **Proposition 6.2 (viii)**, the rotation rule through `x ↦ s x s̄` (`spinSandwich`):
`𝓕_cyl[f(s x s̄)](ξ) = s̄ 𝓕_cyl[s f(x)](s ξ s̄)`. -/
theorem cylFourier_comp_spinSandwich (s : spinGroup (euclideanQuadraticForm m))
    (f : E → CliffordCoordVec m) (ξ : E) :
    cylFourier m (fun x => f (spinSandwich s x)) ξ =
      cliffordMulC (star (s : EuclideanCliffordAlgebra m))
        (cylFourier m (fun x => cliffordMulC (s : EuclideanCliffordAlgebra m) (f x))
          (spinSandwich s ξ)) := by
  have h1 := spinGroup.star_mul_self_of_mem s.2
  have h2 := spinGroup.mul_star_self_of_mem s.2
  have hmp := (spinSandwich s).measurePreserving
  have h := MeasurePreserving.integral_comp' (f := (spinSandwich s).toHomeomorph.toMeasurableEquiv)
    hmp (fun u => cliffordCoordMul (cylKernel m ((spinSandwich s).symm u, ξ)) (f u))
  simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
    LinearIsometryEquiv.symm_apply_apply] at h
  have e : ∀ u, cliffordCoordMul (cylKernel m ((spinSandwich s).symm u, ξ)) (f u) =
      cliffordMulCEquiv (m := m) h1 h2 (cliffordCoordMul (cylKernel m (u, spinSandwich s ξ))
        (cliffordMulC (s : EuclideanCliffordAlgebra m) (f u))) := fun u => by
    rw [cliffordMulCEquiv, ContinuousLinearEquiv.equivOfInverse_apply, cylKernel, cylKernel,
      cylKernelR_spinSandwich_symm, cliffordCoordMul_cliffordC_left,
      cliffordCoordMul_cliffordC_left, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, cliffordMulC_mul, cliffordMulC_mul, mul_assoc]
  have hint : ∫ u, cliffordCoordMul (cylKernel m ((spinSandwich s).symm u, ξ)) (f u) =
      cliffordMulC (star (s : EuclideanCliffordAlgebra m)) (∫ u, cliffordCoordMul
        (cylKernel m (u, spinSandwich s ξ))
          (cliffordMulC (s : EuclideanCliffordAlgebra m) (f u))) := by
    simp_rw [e]
    exact (cliffordMulCEquiv (m := m) h1 h2).integral_comp_comm _
  rw [cylFourier, h, hint, cylFourier, ContinuousLinearMap.map_smul_of_tower]

/-- **Proposition 6.2 (viii)** as printed: for `s ∈ Spin(m)`,
`𝓕_cyl[f(s̄ x s)](ξ) = s 𝓕_cyl[s̄ f(x)](s̄ ξ s)`; `spinSandwich (star s) x = s̄ x s`. -/
theorem cylFourier_comp_spinSandwich_star (s : spinGroup (euclideanQuadraticForm m))
    (f : E → CliffordCoordVec m) (ξ : E) :
    cylFourier m (fun x => f (spinSandwich (star s) x)) ξ =
      cliffordMulC (s : EuclideanCliffordAlgebra m)
        (cylFourier m (fun x => cliffordMulC (star (s : EuclideanCliffordAlgebra m)) (f x))
          (spinSandwich (star s) ξ)) ∧
    ∀ x : E, euclideanVec (spinSandwich (star s) x) =
      star (s : EuclideanCliffordAlgebra m) * euclideanVec x * s := by
  refine ⟨?_, fun x => ?_⟩
  · have h := cylFourier_comp_spinSandwich (star s) f ξ
    simpa only [spinGroup.coe_star, star_star] using h
  · rw [euclideanVec_spinSandwich, spinGroup.coe_star, star_star]

/-! ## The proof of the differentiation rule -/

/-- `e^{x ∧ ξ} ξ = ξ e^{ξ ∧ x}`. -/
theorem cylKernelR_mul_euclideanVec (x ξ : E) :
    cylKernelR x ξ * euclideanVec ξ = euclideanVec ξ * cylKernelR ξ x := by
  rw [← cylKernelR_neg_right x ξ, cylKernelR_neg_right_eq, cylKernelR, add_mul, mul_sub,
    smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, mul_one,
    euclideanVec_right_mul_euclideanWedge, smul_neg, sub_neg_eq_add]

/-- **Proposition 6.2 (v), the proof**: the left Dirac operator in `x` of `e^{ξ ∧ x}`,
`∂ₓ[e^{ξ ∧ x}] = ∑ⱼ eⱼ ∂_{xⱼ}e^{ξ ∧ x} = ξ e^{ξ ∧ x} − (2 − m) ξ sinc|x ∧ ξ|`. -/
theorem sum_cliffordMulC_fderiv_cylKernelR_swap (ξ x : E) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y : E => cliffordC m (cylKernelR ξ y)) x (unitVec j)) =
      cliffordC m (euclideanVec ξ * cylKernelR ξ x -
        (((2 : ℝ) - m) * Real.sinc (wedgeNorm x ξ)) • euclideanVec ξ) := by
  have e : (fun y : E => cliffordC m (cylKernelR ξ y)) =
      besselWedgeKernelLeft (-1 / 2) (-ξ) := funext fun y => by
    rw [besselWedgeKernelLeft, ← cylKernelR_eq_besselWedgeKernelR, cylKernelR_neg_right]
  rw [e]
  simp_rw [fderiv_besselWedgeKernelLeft (by norm_num : (-1 / 2 : ℝ) ≤ -1 / 2),
    cliffordMulC_cliffordC, ← map_sum, ← euclideanVec_single]
  rw [sum_euclideanVec_mul_besselWedgeKernelDerivR_left (by norm_num),
    cast_sub_one_div_neg_half_sub_one, wedgeNormSq_neg_right, besselProfile_half_wedgeNormSq,
    ← cylKernelR_eq_besselWedgeKernelR, cylKernelR_neg_right, euclideanVec_neg]
  congr 1
  rw [neg_mul, neg_neg, smul_neg]
  module

/-! ## Remark 6.3 -/

/-- **Remark 6.3 (2)**: for `m ≥ 3` the bivectors `u ∧ ξ`, `x ∧ ξ` need neither commute nor
anticommute: `(u ∧ ξ)(x ∧ ξ) ≠ ±(x ∧ ξ)(u ∧ ξ)` (`u = e₁`, `x = e₁ + e₂`, `ξ = e₃`). -/
theorem exists_euclideanWedge_mul_ne (hm : 3 ≤ m) :
    ∃ u x ξ : E, euclideanWedge u ξ * euclideanWedge x ξ ≠
        euclideanWedge x ξ * euclideanWedge u ξ ∧
      euclideanWedge u ξ * euclideanWedge x ξ ≠ -(euclideanWedge x ξ * euclideanWedge u ξ) := by
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  set i2 : Fin m := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  set a := euclideanCliffordGenerator (n := m) i0
  set b := euclideanCliffordGenerator (n := m) i1
  set c := euclideanCliffordGenerator (n := m) i2
  have ha : a * a = -1 := euclideanCliffordGenerator_sq i0
  have hc : c * c = -1 := euclideanCliffordGenerator_sq i2
  have hab : b * a = -(a * b) := eq_neg_of_add_eq_zero_right
    (euclideanCliffordGenerator_anticommute h01)
  have hac : c * a = -(a * c) := eq_neg_of_add_eq_zero_right
    (euclideanCliffordGenerator_anticommute h02)
  have hbc : c * b = -(b * c) := eq_neg_of_add_eq_zero_right
    (euclideanCliffordGenerator_anticommute h12)
  have hu : euclideanWedge (EuclideanSpace.single i0 (1 : ℝ)) (EuclideanSpace.single i2 1) =
      a * c := by
    rw [euclideanWedge_eq_mul_of_inner_eq_zero (by
      rw [EuclideanSpace.inner_single_left]; simp [h02]), euclideanVec_single,
      euclideanVec_single]
  have hx : euclideanWedge (EuclideanSpace.single i0 (1 : ℝ) + EuclideanSpace.single i1 1)
      (EuclideanSpace.single i2 1) = a * c + b * c := by
    rw [euclideanWedge_add_left, hu, euclideanWedge_eq_mul_of_inner_eq_zero (by
      rw [EuclideanSpace.inner_single_left]; simp [h12]),
      euclideanVec_single, euclideanVec_single]
  -- `(ac)(ac + bc) = −1 + ab`, `(ac + bc)(ac) = −1 − ab`
  have hacac : a * c * (a * c) = -1 := by
    rw [show a * c * (a * c) = a * (c * a) * c by noncomm_ring, hac]
    rw [show a * -(a * c) * c = -((a * a) * (c * c)) by noncomm_ring, ha, hc]; simp
  have hacbc : a * c * (b * c) = a * b := by
    rw [show a * c * (b * c) = a * (c * b) * c by noncomm_ring, hbc,
      show a * -(b * c) * c = -(a * b * (c * c)) by noncomm_ring, hc]; simp
  have hbcac : b * c * (a * c) = -(a * b) := by
    rw [show b * c * (a * c) = b * (c * a) * c by noncomm_ring, hac,
      show b * -(a * c) * c = -(b * a * (c * c)) by noncomm_ring, hc, hab]; simp
  have hab2 : a * b * (a * b) = -1 := by
    rw [show a * b * (a * b) = a * (b * a) * b by noncomm_ring, hab,
      show a * -(a * b) * b = -(a * a * (b * b)) by noncomm_ring, ha,
      euclideanCliffordGenerator_sq i1]; simp
  have hne : (1 : EuclideanCliffordAlgebra m) ≠ 0 := one_ne_zero
  refine ⟨EuclideanSpace.single i0 1, EuclideanSpace.single i0 1 + EuclideanSpace.single i1 1,
    EuclideanSpace.single i2 1, ?_, ?_⟩
  · rw [hu, hx, mul_add, add_mul, hacac, hacbc, hbcac]
    intro h
    have h' : (2 : ℝ) • (a * b) = 0 := by
      rw [two_smul]
      calc a * b + a * b = (-1 + a * b) - (-1 + -(a * b)) := by abel
        _ = 0 := by rw [h, sub_self]
    have h0 : a * b = 0 := (smul_eq_zero.1 h').resolve_left two_ne_zero
    apply hne
    rw [← neg_neg (1 : EuclideanCliffordAlgebra m), ← hab2, h0, mul_zero, neg_zero]
  · rw [hu, hx, mul_add, add_mul, hacac, hacbc, hbcac]
    intro h
    have h' : (2 : ℝ) • (1 : EuclideanCliffordAlgebra m) = 0 := by
      rw [two_smul]
      calc (1 : EuclideanCliffordAlgebra m) + 1 = -(-1 + -(a * b)) - (-1 + a * b) := by abel
        _ = 0 := by rw [h, sub_self]
    exact hne ((smul_eq_zero.1 h').resolve_left two_ne_zero)

end CliffordAnalysis

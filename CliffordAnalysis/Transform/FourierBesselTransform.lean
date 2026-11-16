/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselKernel
public import CliffordAnalysis.Smooth.ComplexCliffordProduct

/-!
# The Fourier–Bessel transform

[BDeSS10, §4, pp. 721–722].  The Fourier–Bessel transform

`𝓕_bes[f](ξ) = (2π)^{−m/2} ∫_{ℝᵐ} J(x ∧ ξ) f(x) dV(x)`

of a `ℂ_m`-valued function (`fourierBessel`), the kernel `J(x ∧ ξ)` of
`Transform/FourierBesselKernel.lean` acting by left Clifford multiplication.  On Schwartz functions
it is smooth (`fourierBesselC`, into the smooth functions of
`Transform/SmoothCliffordDiracWeyl.lean`), and:

* `fourierBessel_comp_neg` — **Proposition 2, the reflection property**
  `𝓕_bes[f(−x)](ξ) = 𝓕_bes[f](−ξ)`;
* `fourierBessel_dirac` — **Proposition 1 (i), the differentiation rule**
  `𝓕_bes[∂ₓ f](ξ) = −ξ 𝓕_bes[f](−ξ)`;
* `fourierBessel_pos` — **Proposition 1 (ii), the multiplication rule**
  `𝓕_bes[x f](ξ) = −∂_ξ[𝓕_bes[f](−ξ)]`;
* `fourierBesselC_comp_*` — the three rules as identities of operators, and hence
  `fourierBesselC_comp_gamma` — **`𝓕_bes Γ = Γ 𝓕_bes`**, from `Γ = −½(x∂ − ∂x − m)`.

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

variable (m) in
/-- The product of `ℂ_m` as a real bilinear map. -/
def cliffordCoordMulR : CliffordCoordVec m →L[ℝ] CliffordCoordVec m →L[ℝ] CliffordCoordVec m :=
  (ContinuousLinearMap.restrictScalarsL ℂ (CliffordCoordVec m) (CliffordCoordVec m) ℝ ℝ).comp
    ((cliffordCoordMulL m).restrictScalars ℝ)

@[simp]
theorem cliffordCoordMulR_apply (a b : CliffordCoordVec m) :
    cliffordCoordMulR m a b = cliffordCoordMul a b := rfl

variable (m) in
/-- The normalization `(2π)^{−m/2}`. -/
def fourierBesselConst : ℝ := (2 * π) ^ (-((m : ℝ) / 2))

variable (m) in
/-- **The Fourier–Bessel transform** `𝓕_bes[f](ξ) = (2π)^{−m/2} ∫ J(x ∧ ξ) f(x) dx`. -/
def fourierBessel (f : E → CliffordCoordVec m) (ξ : E) : CliffordCoordVec m :=
  fourierBesselConst m • ∫ x, cliffordCoordMul (fourierBesselKernel m (x, ξ)) (f x)

theorem fourierBessel_eq_kernelIntegral (f : E → CliffordCoordVec m) (ξ : E) :
    fourierBessel m f ξ =
      fourierBesselConst m • kernelIntegral (cliffordCoordMulR m) (fourierBesselKernel m) f ξ :=
  rfl

theorem cliffordCoordMul_fourierBesselKernel (p : E × E) (v : CliffordCoordVec m) :
    cliffordCoordMul (fourierBesselKernel m p) v = cliffordMulC (fourierBesselKernelR p.1 p.2) v :=
  cliffordCoordMul_cliffordC_left _ _

/-- **Proposition 2, the reflection property** `𝓕_bes[f(−x)](ξ) = 𝓕_bes[f](−ξ)`. -/
theorem fourierBessel_comp_neg (f : E → CliffordCoordVec m) (ξ : E) :
    fourierBessel m (fun x => f (-x)) ξ = fourierBessel m f (-ξ) := by
  rw [fourierBessel, fourierBessel]
  congr 1
  rw [← integral_neg_eq_self (fun y => cliffordCoordMul (fourierBesselKernel m (y, ξ)) (f (-y)))]
  simp only [neg_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [fourierBesselKernel, fourierBesselKernelR_neg_left]

/-! ## Kernels multiplied on the right -/

/-- The kernel `p ↦ k(p) b`. -/
def kernelMulRight (k : E × E → CliffordCoordVec m) (b : EuclideanCliffordAlgebra m) (p : E × E) :
    CliffordCoordVec m :=
  cliffordCoordMul (k p) (cliffordC m b)

theorem hasTemperateGrowth_kernelMulRight {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) (b : EuclideanCliffordAlgebra m) :
    (kernelMulRight k b).HasTemperateGrowth :=
  (cliffordCoordMulR m).bilinear_hasTemperateGrowth hk
    (Function.HasTemperateGrowth.const (cliffordC m b))

theorem fderiv_kernelMulRight {k : E × E → CliffordCoordVec m} (hk : k.HasTemperateGrowth)
    (b : EuclideanCliffordAlgebra m) (p v : E × E) :
    fderiv ℝ (kernelMulRight k b) p v = cliffordCoordMul (fderiv ℝ k p v) (cliffordC m b) := by
  have h : kernelMulRight k b = ((cliffordCoordMulR m).flip (cliffordC m b)) ∘ k := by
    funext p; rfl
  rw [h, ((((cliffordCoordMulR m).flip (cliffordC m b)).hasFDerivAt).comp p
    ((hk.1.differentiable (by simp)) p).hasFDerivAt).fderiv]
  rfl

/-! ## The differentiation rule -/

theorem integrable_fourierBessel (hm : 2 ≤ m) (f : CliffordSchwartz m) (ξ : E) :
    Integrable (fun x => cliffordCoordMul (fourierBesselKernel m (x, ξ)) (f x)) :=
  integrable_kernel (cliffordCoordMulR m) (hasTemperateGrowth_fourierBesselKernel hm) f ξ

/-- **Proposition 1 (i), the differentiation rule** `𝓕_bes[∂ₓ f](ξ) = −ξ 𝓕_bes[f](−ξ)`. -/
theorem fourierBessel_dirac (hm : 2 ≤ m) (f : CliffordSchwartz m) (ξ : E) :
    fourierBessel m ((schwartzDiracWeyl m).dirac f) ξ =
      -cliffordMulC (euclideanVec ξ) (fourierBessel m f (-ξ)) := by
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
  rw [fourierBessel, fourierBessel]
  simp_rw [hdirac, cliffordCoordMul_sum_right, hj]
  rw [integral_finsetSum _ fun j _ => hint j]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ => hint2 j]
  simp_rw [← cliffordCoordMul_sum_left, ← map_sum]
  have hsum : ∀ x, ∑ j, fourierBesselKernelDerivR x ξ (e j) 0 * euclideanCliffordGenerator j =
      euclideanVec ξ * fourierBesselKernelR x (-ξ) := fun x => by
    rw [← sum_fourierBesselKernelDerivR_mul_euclideanVec hm x ξ]
    simp only [he, euclideanVec_single]
  simp_rw [hsum, ← cliffordCoordMul_cliffordC, cliffordCoordMul_assoc,
    cliffordCoordMul_cliffordC_left (euclideanVec ξ)]
  have hc := (cliffordMulC (euclideanVec ξ)).integral_comp_comm (integrable_fourierBessel hm f (-ξ))
  simp only [fourierBesselKernel] at hc
  rw [hc, smul_neg, ContinuousLinearMap.map_smul_of_tower]
  rfl

/-! ## The transform on Schwartz functions -/

theorem contDiff_fourierBessel (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    ContDiff ℝ ∞ (fourierBessel m f) :=
  (contDiff_kernelIntegral (cliffordCoordMulR m) (hasTemperateGrowth_fourierBesselKernel hm)
    f).const_smul _

/-- **The Fourier–Bessel transform on `𝓢(ℝᵐ; ℂ_m)`**, into the smooth functions. -/
def fourierBesselC (hm : 2 ≤ m) : CliffordSchwartz m →ₗ[ℂ] cliffordSmoothFun m where
  toFun f := ⟨fourierBessel m f, mem_cliffordSmoothFun.2 (contDiff_fourierBessel hm f)⟩
  map_add' f g := cliffordSmoothFun.ext fun ξ => by
    change fourierBessel m (f + g) ξ = fourierBessel m f ξ + fourierBessel m g ξ
    rw [fourierBessel, fourierBessel, fourierBessel, ← smul_add, ← integral_add
      (integrable_fourierBessel hm f ξ) (integrable_fourierBessel hm g ξ)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Pi.add_apply, cliffordCoordMul_add_right]
  map_smul' c f := cliffordSmoothFun.ext fun ξ => by
    change fourierBessel m (c • f) ξ = c • fourierBessel m f ξ
    rw [fourierBessel, fourierBessel, smul_comm c (fourierBesselConst m), ← integral_smul c]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Pi.smul_apply, cliffordCoordMul_smul_right]

@[simp]
theorem fourierBesselC_apply (hm : 2 ≤ m) (f : CliffordSchwartz m) (ξ : E) :
    fourierBesselC hm f ξ = fourierBessel m f ξ := rfl

theorem fderiv_fourierBessel_apply (hm : 2 ≤ m) (f : CliffordSchwartz m) (ξ v : E) :
    fderiv ℝ (fourierBessel m f) ξ v = fourierBesselConst m •
      ∫ x, cliffordCoordMul (cliffordC m (fourierBesselKernelDerivR x ξ 0 v)) (f x) := by
  have hK := hasTemperateGrowth_fourierBesselKernel (m := m) hm
  have h : fourierBessel m f = fourierBesselConst m • kernelIntegral (cliffordCoordMulR m)
      (fourierBesselKernel m) f := funext fun ξ => rfl
  rw [h, fderiv_const_smul ((differentiable_kernelIntegral _ hK f) ξ), smul_apply,
    fderiv_kernelIntegral_apply _ hK f]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cliffordCoordMulR_apply]
  rw [fderiv_fourierBesselKernel hm]

theorem sum_smul_cliffordMulC (x : E) (v : CliffordCoordVec m) :
    ∑ j, ((x j : ℝ) : ℂ) • cliffordMulC (euclideanCliffordGenerator j) v =
      cliffordMulC (euclideanVec x) v := by
  rw [← cliffordCoordMul_cliffordC_left, ← sum_smul_euclideanVec_single x, map_sum,
    cliffordCoordMul_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, euclideanVec_single, ← Complex.coe_smul, cliffordCoordMul_smul_left,
    cliffordCoordMul_cliffordC_left]

/-- **Proposition 1 (ii), the multiplication rule** `𝓕_bes[x f](ξ) = −∂_ξ[𝓕_bes[f](−ξ)]`. -/
theorem fourierBessel_pos (hm : 2 ≤ m) (f : CliffordSchwartz m) (ξ : E) :
    fourierBessel m ((schwartzDiracWeyl m).pos f) ξ =
      -(smoothDiracWeylC m).dirac (smoothReflectC (fourierBesselC hm f)) ξ := by
  have hK := hasTemperateGrowth_fourierBesselKernel (m := m) hm
  set e : Fin m → E := fun j => EuclideanSpace.single j (1 : ℝ) with he
  have hpos : ∀ x, (schwartzDiracWeyl m).pos f x =
      cliffordMulC (euclideanVec x) (f x) := fun x => by
    rw [← toSmoothC_apply, toSmoothC_pos, smoothDiracWeylC_pos_apply, sum_smul_cliffordMulC]
    rfl
  have hint : ∀ j, Integrable (fun x => cliffordCoordMul
      (cliffordC m (fourierBesselKernelDerivR x (-ξ) 0 (e j))) (f x)) := fun j => by
    refine (integrable_kernel (cliffordCoordMulR m) (hasTemperateGrowth_fderiv_apply hK (0, e j))
      f (-ξ)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [cliffordCoordMulR_apply]
    rw [fderiv_fourierBesselKernel hm]
  rw [smoothDiracWeylC_dirac_apply]
  have hd : ∀ j, fderiv ℝ (fun η => fourierBessel m f (-η)) ξ (unitVec j) =
      -fderiv ℝ (fourierBessel m f) (-ξ) (e j) := fun j =>
    smoothFun_fderiv_comp_neg_apply (fourierBesselC hm f) ξ (unitVec j)
  have hd' : fderiv ℝ (⇑(smoothReflectC (fourierBesselC hm f))) ξ =
      fderiv ℝ (fun η => fourierBessel m f (-η)) ξ := rfl
  rw [hd']
  simp_rw [hd, fderiv_fourierBessel_apply hm, map_neg, Finset.sum_neg_distrib, neg_neg,
    ContinuousLinearMap.map_smul_of_tower, ← Finset.smul_sum]
  rw [fourierBessel]
  congr 1
  simp_rw [← (cliffordMulC _).integral_comp_comm (hint _), ← integral_finsetSum _ fun j _ =>
    ((cliffordMulC (euclideanCliffordGenerator j)).integrable_comp (hint j))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [hpos, ← cliffordCoordMul_cliffordC_left (euclideanVec x), ← cliffordCoordMul_assoc,
    cliffordCoordMul_fourierBesselKernel]
  simp_rw [← cliffordCoordMul_cliffordC_left, ← cliffordCoordMul_assoc, cliffordCoordMul_cliffordC,
    ← cliffordCoordMul_sum_left, ← map_sum]
  have hsum := sum_euclideanVec_mul_fourierBesselKernelDerivR hm x (-ξ)
  simp only [euclideanVec_single, neg_neg] at hsum
  rw [hsum, ← cliffordCoordMul_cliffordC, cliffordCoordMul_assoc, cliffordCoordMul_cliffordC_left,
    cliffordCoordMul_cliffordC_left]
/-! ## The rules as operator identities, and `Γ` -/

/-- `x` on smooth functions is the left multiplication by the vector variable. -/
theorem smoothDiracWeylC_pos_apply_eq (g : cliffordSmoothFun m) (ξ : E) :
    (smoothDiracWeylC m).pos g ξ = cliffordMulC (euclideanVec ξ) (g ξ) := by
  rw [smoothDiracWeylC_pos_apply, sum_smul_cliffordMulC]

/-- **Proposition 1 (i)** as operators: `𝓕_bes ∂ = −x S 𝓕_bes`. -/
theorem fourierBesselC_dirac (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    fourierBesselC hm ((schwartzDiracWeyl m).dirac f) =
      -(smoothDiracWeylC m).pos (smoothReflectC (fourierBesselC hm f)) :=
  cliffordSmoothFun.ext fun ξ => by
    rw [fourierBesselC_apply, fourierBessel_dirac hm, cliffordSmoothFun.neg_apply,
      smoothDiracWeylC_pos_apply_eq]
    rfl

/-- **Proposition 1 (ii)** as operators: `𝓕_bes x = −∂ S 𝓕_bes`. -/
theorem fourierBesselC_pos (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    fourierBesselC hm ((schwartzDiracWeyl m).pos f) =
      -(smoothDiracWeylC m).dirac (smoothReflectC (fourierBesselC hm f)) :=
  cliffordSmoothFun.ext fun ξ => by
    rw [fourierBesselC_apply, fourierBessel_pos hm, cliffordSmoothFun.neg_apply]

/-- **Proposition 2** as operators: `𝓕_bes S = S 𝓕_bes`. -/
theorem fourierBesselC_reflect (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    fourierBesselC hm (schwartzReflect m f) = smoothReflectC (fourierBesselC hm f) :=
  cliffordSmoothFun.ext fun ξ => by
    rw [fourierBesselC_apply, smoothReflectC_apply, fourierBesselC_apply]
    have : (schwartzReflect m f : E → CliffordCoordVec m) = fun x => f (-x) :=
      funext fun x => schwartzReflect_apply f x
    rw [this, fourierBessel_comp_neg]

theorem smoothReflectC_smoothReflectC (g : cliffordSmoothFun m) :
    smoothReflectC (smoothReflectC g) = g := by
  rw [← Module.End.mul_apply, smoothReflectC_mul_self, Module.End.one_apply]

theorem smoothReflectC_pos (g : cliffordSmoothFun m) :
    smoothReflectC ((smoothDiracWeylC m).pos g) = -(smoothDiracWeylC m).pos (smoothReflectC g) := by
  rw [← Module.End.mul_apply, smoothReflectC_mul_pos]; rfl

theorem smoothReflectC_dirac (g : cliffordSmoothFun m) :
    smoothReflectC ((smoothDiracWeylC m).dirac g) =
      -(smoothDiracWeylC m).dirac (smoothReflectC g) := by
  rw [← Module.End.mul_apply, smoothReflectC_mul_dirac]; rfl

/-- `𝓕_bes(x∂) = −∂x 𝓕_bes`. -/
theorem fourierBesselC_pos_dirac (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    fourierBesselC hm ((schwartzDiracWeyl m).pos ((schwartzDiracWeyl m).dirac f)) =
      -(smoothDiracWeylC m).dirac ((smoothDiracWeylC m).pos (fourierBesselC hm f)) := by
  rw [fourierBesselC_pos, fourierBesselC_dirac, map_neg, smoothReflectC_pos,
    smoothReflectC_smoothReflectC, neg_neg]

/-- `𝓕_bes(∂x) = −x∂ 𝓕_bes`. -/
theorem fourierBesselC_dirac_pos (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    fourierBesselC hm ((schwartzDiracWeyl m).dirac ((schwartzDiracWeyl m).pos f)) =
      -(smoothDiracWeylC m).pos ((smoothDiracWeylC m).dirac (fourierBesselC hm f)) := by
  rw [fourierBesselC_dirac, fourierBesselC_pos, map_neg, smoothReflectC_dirac,
    smoothReflectC_smoothReflectC, neg_neg]

/-- **`𝓕_bes Γ = Γ 𝓕_bes`**, from Propositions 1 and 2 and `Γ = −½(x∂ − ∂x − m)`. -/
theorem fourierBesselC_gamma (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    fourierBesselC hm ((schwartzDiracWeyl m).gamma f) =
      (smoothDiracWeylC m).gamma (fourierBesselC hm f) := by
  rw [(schwartzDiracWeyl m).gamma_eq, (smoothDiracWeylC m).gamma_eq]
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    map_neg, map_smul, map_sub, Module.End.natCast_apply, map_nsmul, fourierBesselC_pos_dirac,
    fourierBesselC_dirac_pos]
  abel_nf
end CliffordAnalysis

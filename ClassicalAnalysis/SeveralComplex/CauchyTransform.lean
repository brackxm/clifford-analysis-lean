/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.TeodorescuComplexKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Cauchy transform: the one-variable `∂̄`-problem, with parameters

Stage S1 of the `∂̄`-problem (plan item 82): the classical solution of `∂u/∂z̄ = g` (Hörmander,
*An Introduction to Complex Analysis in Several Variables*, Theorem 1.2.2; the Pompeiu lemma that
[BDeSLS13, Lemma 3, p. 7] quotes). For `g` compactly supported on `ℂ`, the Cauchy transform

`T g(z) = (1/π) ∫ g(z − w)/w dA(w) = (1/π) ∫ g(ζ)/(z − ζ) dA(ζ)`

is the convolution of `g` with the locally integrable kernel `1/(πw)`, so that mathlib's
convolution calculus applies.

* `wirtingerDbar` — `∂̄f(z) = ½(Df(z)1 + i·Df(z)i)`; `partialDbar f j` — `∂̄ⱼ` on `ℂⁿ = Fin n → ℂ`.
* `locallyIntegrable_cauchyKernel` — `1/(πw)` is locally integrable.
* `contDiff_cauchyTransform`, `fderiv_cauchyTransform` — for `g` of class `C^k` with compact
  support, `T g` is `C^k` and `D(T g)(z)v = T(Dg(·)v)(z)`.
* `cauchyTransform_eq_planarTeodorescu` — `T g` is the planar Teodorescu transform over `ℝ²`.
* `wirtingerDbar_cauchyTransform` — **`∂̄T g = g`**, and `cauchyTransform_wirtingerDbar` —
  **`T ∂̄g = g`**, for `g` of class `C¹` with compact support.
* `coordCauchyTransform j g` — the transform in the `j`-th variable of `ℂⁿ`, the others as
  parameters: `contDiff_coordCauchyTransform` (`C^k` jointly), `fderiv_coordCauchyTransform`
  (derivatives under the integral), `partialDbar_coordCauchyTransform_self` (**`∂̄ⱼTⱼg = g`**),
  `partialDbar_coordCauchyTransform` (`∂̄ₖTⱼg = Tⱼ∂̄ₖg`, every `k`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Complex
open scoped ContDiff Convolution

namespace ClassicalAnalysis.SeveralComplex

/-! ## The Wirtinger derivatives -/

/-- **The Wirtinger derivative** `∂̄f(z) = ½(∂ₓf + i∂_yf)(z)` of `f : ℂ → ℂ`, from the real
Fréchet derivative. -/
def wirtingerDbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

/-- **The partial Wirtinger derivative** `∂̄ⱼf(z) = ½(∂_{xⱼ}f + i∂_{yⱼ}f)(z)` on `ℂⁿ = Fin n → ℂ`. -/
def partialDbar {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z (Pi.single j 1) + I * fderiv ℝ f z (Pi.single j I))

/-! ## The kernel -/

/-- The Cauchy kernel `1/(πw)` (`0` at `w = 0`). -/
def cauchyKernel (w : ℂ) : ℂ := ((Real.pi : ℂ) * w)⁻¹

theorem norm_cauchyKernel (w : ℂ) : ‖cauchyKernel w‖ = Real.pi⁻¹ * ‖w‖ ^ (-1 : ℝ) := by
  rw [cauchyKernel, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Real.rpow_neg_one, mul_inv]

theorem measurable_cauchyKernel : Measurable cauchyKernel := by
  unfold cauchyKernel; fun_prop

/-- **`1/(πw)` is locally integrable on `ℂ`**: it is `O(|w|⁻¹)`, `1 < 2 = dim_ℝ ℂ`. -/
theorem locallyIntegrable_cauchyKernel : LocallyIntegrable cauchyKernel volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := Real.pi⁻¹) (α := 1) (by simp) (by simp)
    (Eventually.of_forall fun w => ?_) measurable_cauchyKernel.aestronglyMeasurable
  rw [norm_cauchyKernel]

/-! ## The Cauchy transform on `ℂ` -/

/-- **The Cauchy transform** `T g = (1/(πw)) ⋆ g`, `T g(z) = (1/π) ∫ g(z − w)/w dA(w)`. -/
def cauchyTransform (g : ℂ → ℂ) : ℂ → ℂ :=
  cauchyKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g

theorem cauchyTransform_apply (g : ℂ → ℂ) (z : ℂ) :
    cauchyTransform g z = ∫ w, cauchyKernel w * g (z - w) := by
  rw [cauchyTransform, convolution_def]; rfl

/-- For `a` continuous with compact support, `w ↦ (1/(πw)) a(z − w)` is integrable. -/
theorem integrable_cauchyKernel_mul {a : ℂ → ℂ} (ha : Continuous a) (hc : HasCompactSupport a)
    (z : ℂ) : Integrable (fun w => cauchyKernel w * a (z - w)) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_cauchyKernel ha z

/-- `T` is additive and `ℂ`-homogeneous on continuous compactly supported functions. -/
theorem cauchyTransform_add_smul {a b : ℂ → ℂ} (ha : Continuous a) (hca : HasCompactSupport a)
    (hb : Continuous b) (hcb : HasCompactSupport b) (c : ℂ) (z : ℂ) :
    cauchyTransform (fun w => a w + c * b w) z = cauchyTransform a z + c * cauchyTransform b z := by
  simp only [cauchyTransform_apply]
  rw [← integral_const_mul, ← integral_add (integrable_cauchyKernel_mul ha hca z)
    ((integrable_cauchyKernel_mul hb hcb z).const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  ring

/-- **`T g` is as smooth as `g`**, for `g` with compact support. -/
theorem contDiff_cauchyTransform {k : ℕ∞} {g : ℂ → ℂ} (hg : ContDiff ℝ k g)
    (hc : HasCompactSupport g) : ContDiff ℝ k (cauchyTransform g) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_cauchyKernel hg

/-- **Derivatives under the integral**: `D(T g)(z)v = T(Dg(·)v)(z)` for `g` of class `C¹` with
compact support. -/
theorem fderiv_cauchyTransform {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z v : ℂ) : fderiv ℝ (cauchyTransform g) z v = cauchyTransform (fun w => fderiv ℝ g w v) z := by
  have hD := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_cauchyKernel hg z
  rw [cauchyTransform, hD.fderiv, convolution_def, cauchyTransform_apply]
  have hcD : HasCompactSupport (fderiv ℝ g) := hc.fderiv ℝ
  have hint := hcD.convolutionExists_right ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ)
    locallyIntegrable_cauchyKernel (hg.continuous_fderiv one_ne_zero) z
  rw [ContinuousLinearMap.integral_apply hint]
  rfl

/-! ## `∂̄T g = g`, through the planar Teodorescu transform -/

/-- The real-linear identification `ℝ² → ℂ`, `p ↦ p₀ + p₁i`. -/
def planeToComplex : EuclideanPoint 2 →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight I

theorem planeToComplex_apply (p : EuclideanPoint 2) : planeToComplex p = p 0 + p 1 * I := by
  simp [planeToComplex, Complex.real_smul]

theorem coe_planeToComplex : ⇑planeToComplex = Complex.measurableEquivPi.symm := by
  funext p; rw [planeToComplex_apply, Complex.measurableEquivPi_symm_apply]

/-- **`T g` is the planar Teodorescu transform** `−(1/π)∫_{ℝ²} u(ζ)/(ζ − z) dV` of `u = g(p₀ + p₁i)`
(`planarTeodorescu`), read through `ℝ² ≅ ℂ`. -/
theorem cauchyTransform_eq_planarTeodorescu (g : ℂ → ℂ) (p : EuclideanPoint 2) :
    cauchyTransform g (planeToComplex p) = planarTeodorescu univ (g ∘ planeToComplex) p := by
  set z := planeToComplex p
  have hmp := Complex.volume_preserving_equiv_pi.symm
  have hR : planarTeodorescu univ (g ∘ planeToComplex) p =
      ∫ ζ, -((1 / Real.pi : ℝ) : ℂ) * (g ζ / (ζ - z)) := by
    rw [planarTeodorescu, Measure.restrict_univ, ← hmp.integral_comp' (fun ζ =>
      -((1 / Real.pi : ℝ) : ℂ) * (g ζ / (ζ - z)))]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, coe_planeToComplex, z, Complex.measurableEquivPi_symm_apply]
  rw [hR, cauchyTransform_apply, ← integral_sub_left_eq_self
    (fun ζ => -((1 / Real.pi : ℝ) : ℂ) * (g ζ / (ζ - z))) volume z]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [cauchyKernel, sub_sub_cancel_left]
  rw [div_neg]
  push_cast
  rw [mul_inv]
  ring

/-- **`∂̄T g = g`** for `g` of class `C¹` with compact support: the case `Ω = ℝ²` of
`dbar_planarTeodorescu`. -/
theorem wirtingerDbar_cauchyTransform {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : ℂ) : wirtingerDbar (cauchyTransform g) z = g z := by
  set p := Complex.measurableEquivPi z
  have hz : planeToComplex p = z := by
    rw [coe_planeToComplex]; exact Complex.measurableEquivPi.symm_apply_apply z
  have hu : ContDiffOn ℝ 1 (g ∘ planeToComplex) univ := (hg.comp planeToComplex.contDiff).contDiffOn
  have hui : IntegrableOn (g ∘ planeToComplex) univ := by
    rw [integrableOn_univ, coe_planeToComplex]
    exact (Complex.volume_preserving_equiv_pi.symm.integrable_comp_emb
      Complex.measurableEquivPi.symm.measurableEmbedding).2
      (hg.continuous.integrable_of_hasCompactSupport hc)
  have h := dbar_planarTeodorescu isOpen_univ hu hui (mem_univ p)
  have hP : planarTeodorescu univ (g ∘ planeToComplex) = cauchyTransform g ∘ planeToComplex := by
    funext q; exact (cauchyTransform_eq_planarTeodorescu g q).symm
  have hd : DifferentiableAt ℝ (cauchyTransform g) (planeToComplex p) :=
    (contDiff_cauchyTransform hg hc).differentiable one_ne_zero _
  rw [hP, fderiv_comp p hd planeToComplex.differentiableAt, planeToComplex.fderiv] at h
  rw [planeToComplex_apply] at hz
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, planeToComplex_apply,
    Pi.single_apply, hz] at h
  rw [wirtingerDbar, ← h]
  norm_num

/-- **`T ∂̄g = g`** for `g` of class `C¹` with compact support: `T` commutes with derivatives
(`fderiv_cauchyTransform`). -/
theorem cauchyTransform_wirtingerDbar {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z : ℂ) : cauchyTransform (wirtingerDbar g) z = g z := by
  have hcD : HasCompactSupport (fderiv ℝ g) := hc.fderiv ℝ
  have hcont : ∀ v : ℂ, Continuous fun w => fderiv ℝ g w v := fun v =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ v : ℂ, HasCompactSupport fun w => fderiv ℝ g w v := fun v =>
    hcD.mono fun w hw h => hw (by simp [h])
  have h := cauchyTransform_add_smul (hcont 1) (hcs 1) (hcont I) (hcs I) I z
  rw [← wirtingerDbar_cauchyTransform hg hc z, wirtingerDbar, fderiv_cauchyTransform hg hc,
    fderiv_cauchyTransform hg hc, ← h]
  have : wirtingerDbar g = fun w => (2 : ℂ)⁻¹ * (fderiv ℝ g w 1 + I * fderiv ℝ g w I) := rfl
  rw [this, cauchyTransform_apply, cauchyTransform_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  ring

/-! ## The transform in one variable of `ℂⁿ` -/

variable {n : ℕ}

/-- The map `(p, x) ↦ p + x eⱼ` of `ℂⁿ × ℂ` to `ℂⁿ`. -/
def coordLine (j : Fin n) : (Fin n → ℂ) × ℂ →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℂ +
    (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ).smulRight (Pi.single j (1 : ℂ))

theorem coordLine_apply (j : Fin n) (q : (Fin n → ℂ) × ℂ) :
    coordLine j q = q.1 + q.2 • Pi.single j (1 : ℂ) := by
  simp [coordLine]

theorem smul_single_one (j : Fin n) (c : ℂ) : c • Pi.single j (1 : ℂ) = Pi.single j c := by
  ext k; by_cases h : k = j <;> simp [h]

theorem norm_smul_single_one (j : Fin n) (c : ℂ) : ‖c • Pi.single j (1 : ℂ)‖ = ‖c‖ := by
  rw [norm_smul, Pi.norm_single, norm_one, mul_one]

/-- The complex line `x ↦ z + x eⱼ` is a closed embedding of `ℂ` in `ℂⁿ`. -/
theorem isClosedEmbedding_line (j : Fin n) (z : Fin n → ℂ) :
    Topology.IsClosedEmbedding fun x : ℂ => z + x • Pi.single j (1 : ℂ) := by
  refine (Isometry.of_dist_eq fun x y => ?_).isClosedEmbedding
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul_single_one]

/-- **The Cauchy transform in the `j`-th variable** `Tⱼg(z) = (1/π) ∫ g(z − w eⱼ)/w dA(w)`, the
other variables as parameters. -/
def coordCauchyTransform (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∫ w, cauchyKernel w * g (z - w • Pi.single j (1 : ℂ))

/-- On the complex line through `z` in the direction `eⱼ`, `Tⱼg` is the one-variable transform of
the restriction of `g`. -/
theorem coordCauchyTransform_add_smul (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (c : ℂ) :
    coordCauchyTransform j g (z + c • Pi.single j (1 : ℂ)) =
      cauchyTransform (fun x => g (z + x • Pi.single j (1 : ℂ))) c := by
  rw [coordCauchyTransform, cauchyTransform_apply]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [sub_smul, add_sub_assoc]

theorem coordCauchyTransform_eq (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    coordCauchyTransform j g z = cauchyTransform (fun x => g (z + x • Pi.single j (1 : ℂ))) 0 := by
  rw [← coordCauchyTransform_add_smul, zero_smul, add_zero]

theorem coordCauchyTransform_eq_convolution (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    coordCauchyTransform j g z = (cauchyKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
      fun x => g (coordLine j (z, x))) 0 := by
  rw [coordCauchyTransform_eq, cauchyTransform]
  simp only [coordLine_apply]

theorem hasCompactSupport_line {E : Type*} [Zero E] {g : (Fin n → ℂ) → E}
    (hc : HasCompactSupport g) (j : Fin n) (z : Fin n → ℂ) :
    HasCompactSupport fun x : ℂ => g (z + x • Pi.single j (1 : ℂ)) :=
  hc.comp_isClosedEmbedding (isClosedEmbedding_line j z)

/-- The support of `x ↦ g(p + x eⱼ)` stays in a fixed ball for `p` near `z₀`. -/
theorem exists_line_support_subset {E : Type*} [Zero E] {g : (Fin n → ℂ) → E}
    (hc : HasCompactSupport g) (j : Fin n) (z₀ : Fin n → ℂ) :
    ∃ R, ∀ p x, p ∈ ball z₀ 1 → x ∉ closedBall (0 : ℂ) R → g (coordLine j (p, x)) = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨R + ‖z₀‖ + 1, fun p x hp hx => ?_⟩
  by_contra h
  have h1 : ‖coordLine j (p, x)‖ ≤ R := by
    simpa using hR (subset_tsupport _ h)
  have h2 : ‖p‖ ≤ ‖z₀‖ + 1 := by
    have := norm_le_norm_add_norm_sub' p z₀
    rw [mem_ball, dist_eq_norm] at hp
    linarith
  apply hx
  rw [mem_closedBall, dist_zero_right, ← norm_smul_single_one j x]
  rw [coordLine_apply] at h1
  have := norm_le_norm_add_norm_sub' (x • Pi.single j (1 : ℂ)) (p + x • Pi.single j (1 : ℂ))
  rw [show x • Pi.single j (1 : ℂ) - (p + x • Pi.single j 1) = -p by abel, norm_neg] at this
  simp only at h1
  linarith

/-- **`Tⱼg` is as smooth as `g`**, jointly in all variables, for `g` with compact support. -/
theorem contDiff_coordCauchyTransform {k : ℕ∞} (j : Fin n) {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiff ℝ k g) (hc : HasCompactSupport g) :
    ContDiff ℝ k (coordCauchyTransform j g) := by
  refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
  obtain ⟨R, hR⟩ := exists_line_support_subset hc j z₀
  have h := contDiffOn_convolution_right_with_param_comp (μ := volume)
    (ContinuousLinearMap.mul ℝ ℂ) (v := fun _ : Fin n → ℂ => (0 : ℂ)) contDiffOn_const
    (g := fun p x => g (coordLine j (p, x))) isOpen_ball (isCompact_closedBall 0 R) hR
    locallyIntegrable_cauchyKernel (hg.comp (coordLine j).contDiff).contDiffOn
  have h' : ContDiffOn ℝ k (coordCauchyTransform j g) (ball z₀ 1) :=
    h.congr fun p _ => coordCauchyTransform_eq_convolution j g p
  exact h'.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

theorem fderiv_comp_coordLine {g : (Fin n → ℂ) → ℂ} (hg : ContDiff ℝ 1 g) (j : Fin n)
    (q : (Fin n → ℂ) × ℂ) :
    fderiv ℝ (fun q => g (coordLine j q)) q = (fderiv ℝ g (coordLine j q)).comp (coordLine j) := by
  have := fderiv_comp (g := g) (f := coordLine j) q (hg.differentiable one_ne_zero _)
    (coordLine j).differentiableAt
  rw [(coordLine j).fderiv] at this
  exact this

/-- **Derivatives under the integral**: `D(Tⱼg)(z)v = Tⱼ(Dg(·)v)(z)` for `g` of class `C¹` with
compact support. -/
theorem fderiv_coordCauchyTransform (j : Fin n) {g : (Fin n → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (z v : Fin n → ℂ) :
    fderiv ℝ (coordCauchyTransform j g) z v =
      coordCauchyTransform j (fun y => fderiv ℝ g y v) z := by
  obtain ⟨R, hR⟩ := exists_line_support_subset hc j z
  have hD := hasFDerivAt_convolution_right_with_param (μ := volume) (ContinuousLinearMap.mul ℝ ℂ)
    (g := fun p x => g (coordLine j (p, x))) isOpen_ball (isCompact_closedBall 0 R) hR
    locallyIntegrable_cauchyKernel (hg.comp (coordLine j).contDiff).contDiffOn (z, 0)
    (mem_ball_self one_pos)
  have hι : HasFDerivAt (fun p : Fin n → ℂ => (p, (0 : ℂ)))
      ((ContinuousLinearMap.id ℝ (Fin n → ℂ)).prod 0) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const 0 z)
  have hcomp := hD.comp z hι
  have hfun : ((fun q : (Fin n → ℂ) × ℂ => (cauchyKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
      fun x => g (coordLine j (q.1, x))) q.2) ∘ fun p => (p, (0 : ℂ))) =
      coordCauchyTransform j g := by
    funext p; exact (coordCauchyTransform_eq_convolution j g p).symm
  rw [hfun] at hcomp
  rw [hcomp.fderiv]
  have hF : ∀ x, fderiv ℝ (↿fun p x => g (coordLine j (p, x))) (z, x) =
      (fderiv ℝ g (z + x • Pi.single j (1 : ℂ))).comp (coordLine j) := fun x => by
    have := fderiv_comp_coordLine hg j (z, x)
    rw [coordLine_apply] at this
    exact this
  simp only [hF]
  rw [convolution_def]
  have hcD : HasCompactSupport fun x : ℂ =>
      (fderiv ℝ g (z + x • Pi.single j (1 : ℂ))).comp (coordLine j) :=
    (hasCompactSupport_line (hc.fderiv ℝ) j z).mono fun x hx h => hx (by simp [h])
  have hcont : Continuous fun x : ℂ =>
      (fderiv ℝ g (z + x • Pi.single j (1 : ℂ))).comp (coordLine j) :=
    (((hg.continuous_fderiv one_ne_zero).comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_comp continuous_const)
  have hint := hcD.convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℂ).precompR ((Fin n → ℂ) × ℂ)) locallyIntegrable_cauchyKernel
    hcont 0
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.integral_apply hint, coordCauchyTransform]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp [coordLine_apply, sub_eq_add_neg]

/-- **`∂̄ⱼTⱼg = g`** for `g` of class `C¹` with compact support. -/
theorem partialDbar_coordCauchyTransform_self (j : Fin n) {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (z : Fin n → ℂ) :
    partialDbar (coordCauchyTransform j g) j z = g z := by
  set gz : ℂ → ℂ := fun x => g (z + x • Pi.single j (1 : ℂ))
  have hgz : ContDiff ℝ 1 gz :=
    hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hℓ : HasFDerivAt (fun x : ℂ => z + x • Pi.single j (1 : ℂ))
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (Pi.single j (1 : ℂ))) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : Fin n → ℂ)).const_add z
  have hd : DifferentiableAt ℝ (coordCauchyTransform j g) z :=
    (contDiff_coordCauchyTransform j hg hc).differentiable one_ne_zero _
  have hd' : DifferentiableAt ℝ (coordCauchyTransform j g)
      (z + (0 : ℂ) • Pi.single j (1 : ℂ)) := by
    simpa using hd
  have hfun : (coordCauchyTransform j g ∘ fun x : ℂ => z + x • Pi.single j (1 : ℂ)) =
      cauchyTransform gz := by
    funext x; exact coordCauchyTransform_add_smul j g z x
  have h2 := (hd'.hasFDerivAt.comp (0 : ℂ) hℓ).fderiv
  rw [hfun] at h2
  have h := wirtingerDbar_cauchyTransform hgz (hasCompactSupport_line hc j z) 0
  rw [wirtingerDbar, h2] at h
  simp only [zero_smul, add_zero, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, gz] at h
  rw [partialDbar, ← smul_single_one j I, ← h]

/-- **`∂̄ₖTⱼg = Tⱼ∂̄ₖg`** for every `k`, `g` of class `C¹` with compact support. -/
theorem partialDbar_coordCauchyTransform (j k : Fin n) {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (z : Fin n → ℂ) :
    partialDbar (coordCauchyTransform j g) k z = coordCauchyTransform j (partialDbar g k) z := by
  have hcont : ∀ v, Continuous fun x : ℂ => fderiv ℝ g (z + x • Pi.single j (1 : ℂ)) v :=
    fun v => ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hcs : ∀ v, HasCompactSupport fun x : ℂ => fderiv ℝ g (z + x • Pi.single j (1 : ℂ)) v :=
    fun v => (hasCompactSupport_line (hc.fderiv ℝ) j z).mono fun x hx h => hx (by simp [h])
  rw [partialDbar, fderiv_coordCauchyTransform j hg hc, fderiv_coordCauchyTransform j hg hc,
    coordCauchyTransform_eq, coordCauchyTransform_eq, coordCauchyTransform_eq,
    ← cauchyTransform_add_smul (hcont _) (hcs _) (hcont _) (hcs _), cauchyTransform_apply,
    cauchyTransform_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [partialDbar]
  ring

/-- **`Tⱼ∂̄ⱼg = g`** for `g` of class `C¹` with compact support. -/
theorem coordCauchyTransform_partialDbar_self (j : Fin n) {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (z : Fin n → ℂ) :
    coordCauchyTransform j (partialDbar g j) z = g z := by
  rw [← partialDbar_coordCauchyTransform j j hg hc, partialDbar_coordCauchyTransform_self j hg hc]

end ClassicalAnalysis.SeveralComplex

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.HermiteOrthogonality
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomials are dense in `L²(ℝⁿ; e^{−|x|²/2} dx)`

The density that [DSS92, III.1.2.3, Theorem 5] needs for the completeness of the Clifford–Hermite
polynomials (`Smooth/HermiteOrthogonality.lean`): the real polynomials are dense in
`L²(ℝⁿ; e^{−|x|²/2} dx)`, the Gaussian measure `gaussianMeasure` being unnormalized.

## Main results

* `memLp_eval_gaussianMeasure`, `memLp_exp_abs_gaussianMeasure` — polynomials and `e^{|⟨x, t⟩|}`
  are square integrable for the Gaussian measure; `gaussianPolynomialLp` the polynomials in `L²`.
* `integral_cexp_mul_eq_zero` — if `g ∈ L²` is orthogonal to every polynomial, then
  `∫ e^{i⟨x, t⟩} g dμ = 0` for every `t`: the partial sums of the exponential series are
  polynomials in `x`, dominated by `e^{|⟨x, t⟩|} |g|`, which is integrable by Cauchy–Schwarz.
* `ae_eq_zero_of_integral_eval_mul_eq_zero` — then `g = 0` almost everywhere: the finite measures
  `g⁺ μ` and `g⁻ μ` have the same characteristic function, hence are equal
  (mathlib's `Measure.ext_of_charFun`).
* `orthogonal_range_gaussianPolynomialLp`, `topologicalClosure_range_gaussianPolynomialLp` —
  **the polynomials are dense in `L²(ℝⁿ; e^{−|x|²/2} dx)`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex

open scoped ENNReal NNReal

namespace CliffordAnalysis

variable {n : ℕ}

/-- The Gaussian measure `e^{−|x|²/2} dx` on `ℝⁿ` (not normalized). -/
def gaussianMeasure (n : ℕ) : Measure (EuclideanPoint n) :=
  volume.withDensity fun x => ((gaussian x).toNNReal : ℝ≥0∞)

theorem measurable_gaussian : Measurable (gaussian : EuclideanPoint n → ℝ) := by
  unfold gaussian euclideanNormSq
  fun_prop

theorem integrable_gaussian : Integrable (gaussian : EuclideanPoint n → ℝ) := by
  simpa using integrable_eval_mul_gaussian (n := n) 1

instance : IsFiniteMeasure (gaussianMeasure n) :=
  isFiniteMeasure_withDensity_ofReal integrable_gaussian.2

/-- Integrability for the Gaussian measure is integrability of `f` times the Gaussian. -/
theorem integrable_gaussianMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanPoint n → E} :
    Integrable f (gaussianMeasure n) ↔ Integrable (fun x => gaussian x • f x) := by
  rw [gaussianMeasure, integrable_withDensity_iff_integrable_smul
    (measurable_gaussian.real_toNNReal)]
  refine integrable_congr (Eventually.of_forall fun x => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (gaussian_pos x).le]

/-- Integrals for the Gaussian measure are integrals of `f` times the Gaussian. -/
theorem integral_gaussianMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanPoint n → E) :
    ∫ x, f x ∂gaussianMeasure n = ∫ x, gaussian x • f x := by
  rw [gaussianMeasure, integral_withDensity_eq_integral_smul (measurable_gaussian.real_toNNReal)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (gaussian_pos x).le]

/-- Polynomials are square integrable for the Gaussian measure. -/
theorem memLp_eval_gaussianMeasure (p : MvPolynomial (Fin n) ℝ) :
    MemLp (fun x => MvPolynomial.eval x p) 2 (gaussianMeasure n) := by
  have hm : AEStronglyMeasurable (fun x : EuclideanPoint n => MvPolynomial.eval x p)
      (gaussianMeasure n) :=
    (MvPolynomial.continuous_eval p).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm, integrable_gaussianMeasure_iff]
  refine (integrable_eval_mul_gaussian (p ^ 2)).congr (Eventually.of_forall fun x => ?_)
  simp [smul_eq_mul, mul_comm]

/-- `e^{c|x|}`-type growth against the Gaussian: `e^{2|∑ xᵢ tᵢ|} e^{−|x|²/2}` is integrable. -/
theorem integrable_exp_abs_mul_gaussian (t : EuclideanPoint n) :
    Integrable fun x : EuclideanPoint n =>
      gaussian x * Real.exp (|∑ i, x i * t i|) ^ 2 := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
    (f := fun _ (s : ℝ) => Real.exp (-(1 / 4) * s ^ 2))
    (fun _ => integrable_exp_neg_mul_sq (by norm_num))
  rw [← volume_pi] at h
  refine (h.const_mul (Real.exp (4 * ∑ i, t i ^ 2))).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (measurable_gaussian.mul ((by fun_prop : Measurable fun x : EuclideanPoint n =>
      Real.exp (|∑ i, x i * t i|)).pow_const 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (gaussian_pos x).le (by positivity)), gaussian_eq_prod, ← Real.exp_nat_mul, ← Real.exp_sum,
      ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have habs : 2 * |∑ i, x i * t i| ≤ ∑ i, (x i ^ 2 / 4 + 4 * t i ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|x i| / 2 - 2 * |t i|), sq_abs (x i), sq_abs (t i), abs_nonneg (x i),
        abs_nonneg (t i)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at habs ⊢
    have e1 : ∑ i, -x i ^ 2 / 2 = -2 * ∑ i, x i ^ 2 / 4 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : -(1 / 4 : ℝ) * ∑ i, x i ^ 2 = -∑ i, x i ^ 2 / 4 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    linarith

/-- `e^{|∑ xᵢ tᵢ|}` is square integrable for the Gaussian measure. -/
theorem memLp_exp_abs_gaussianMeasure (t : EuclideanPoint n) :
    MemLp (fun x : EuclideanPoint n => Real.exp (|∑ i, x i * t i|)) 2 (gaussianMeasure n) := by
  have hm : AEStronglyMeasurable (fun x : EuclideanPoint n => Real.exp (|∑ i, x i * t i|))
      (gaussianMeasure n) :=
    (Real.continuous_exp.comp (continuous_abs.comp (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm, integrable_gaussianMeasure_iff]
  exact (integrable_exp_abs_mul_gaussian t).congr (Eventually.of_forall fun x => by simp)

/-- Polynomials as classes in `L²(ℝⁿ; e^{−|x|²/2} dx)`. -/
def gaussianPolynomialLp (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] Lp ℝ 2 (gaussianMeasure n) where
  toFun p := (memLp_eval_gaussianMeasure p).toLp (fun x => MvPolynomial.eval x p)
  map_add' p q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp)
  map_smul' c p := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp)

theorem gaussianPolynomialLp_ae_eq (p : MvPolynomial (Fin n) ℝ) :
    gaussianPolynomialLp n p =ᵐ[gaussianMeasure n] fun x => MvPolynomial.eval x p :=
  MemLp.coeFn_toLp (memLp_eval_gaussianMeasure p)

/-- A function orthogonal to all polynomials in `L²(e^{−|x|²/2} dx)` has vanishing Fourier
transform against the Gaussian: `∫ e^{i⟨x, t⟩} g dμ = 0`. -/
theorem integral_cexp_mul_eq_zero {g : EuclideanPoint n → ℝ} (hg : MemLp g 2 (gaussianMeasure n))
    (hpoly : ∀ p : MvPolynomial (Fin n) ℝ, ∫ x, MvPolynomial.eval x p * g x ∂gaussianMeasure n = 0)
    (t : EuclideanPoint n) :
    ∫ x, cexp (↑(∑ i, x i * t i) * I) * (g x : ℂ) ∂gaussianMeasure n = 0 := by
  set μ := gaussianMeasure n
  set s : EuclideanPoint n → ℝ := fun x => ∑ i, x i * t i
  have hs : ∀ k (x : EuclideanPoint n),
      MvPolynomial.eval x ((∑ i, MvPolynomial.C (t i) * MvPolynomial.X i) ^ k) = s x ^ k := by
    intro k x
    simp only [map_pow, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, s]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmemS : ∀ k, MemLp (fun x => s x ^ k) 2 μ := fun k =>
    (memLp_eval_gaussianMeasure ((∑ i, MvPolynomial.C (t i) * MvPolynomial.X i) ^ k)).congr_norm
      (by fun_prop) (Eventually.of_forall fun x => by rw [hs])
  have hintS : ∀ k, Integrable (fun x => s x ^ k * g x) μ := fun k => (hmemS k).integrable_mul hg
  have hpolys : ∀ k, ∫ x, s x ^ k * g x ∂μ = 0 := fun k => by
    rw [← hpoly ((∑ i, MvPolynomial.C (t i) * MvPolynomial.X i) ^ k)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hs])
  set F : ℕ → EuclideanPoint n → ℂ := fun N x =>
    (∑ k ∈ Finset.range N, ((s x : ℂ) * I) ^ k / k.factorial) * (g x : ℂ)
  have hterm : ∀ k (x : EuclideanPoint n), ((s x : ℂ) * I) ^ k / k.factorial * (g x : ℂ) =
      (I ^ k / k.factorial) * ((s x ^ k * g x : ℝ) : ℂ) := fun k x => by
    push_cast; ring
  have hF0 : ∀ N, ∫ x, F N x ∂μ = 0 := by
    intro N
    simp only [F, Finset.sum_mul, hterm]
    rw [integral_finsetSum _ fun k _ => (hintS k).ofReal.const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, integral_complex_ofReal, hpolys k, Complex.ofReal_zero, mul_zero]
  have hbound : Integrable (fun x => Real.exp |s x| * |g x|) μ :=
    (memLp_exp_abs_gaussianMeasure t).integrable_mul hg.abs
  have hmeasg : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
  have hFm : ∀ N, AEStronglyMeasurable (F N) μ := fun N =>
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeasg))
  have hdom : ∀ N, ∀ᵐ x ∂μ, ‖F N x‖ ≤ Real.exp |s x| * |g x| := fun N =>
    Eventually.of_forall fun x => by
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (norm_sum_le _ _).trans ((le_of_eq (Finset.sum_congr rfl fun k _ => ?_)).trans
        (Real.sum_le_exp_of_nonneg (abs_nonneg (s x)) N))
      rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_natCast]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun N => F N x) atTop
      (𝓝 (cexp (↑(s x) * I) * (g x : ℂ))) := Eventually.of_forall fun x => by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ((s x : ℂ) * I)).tendsto_sum_nat.mul_const _
  have h := tendsto_integral_of_dominated_convergence _ hFm hbound hdom hlim
  simp only [hF0] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)

/-- `g⁺ − g⁻ = g`. -/
theorem toNNReal_sub_toNNReal_neg (r : ℝ) : ((r.toNNReal : ℝ) - ((-r).toNNReal : ℝ)) = r := by
  rcases le_total 0 r with h | h
  · rw [Real.coe_toNNReal _ h, Real.toNNReal_of_nonpos (by linarith), NNReal.coe_zero, sub_zero]
  · rw [Real.toNNReal_of_nonpos h, Real.coe_toNNReal _ (by linarith), NNReal.coe_zero]; ring

/-- **A function orthogonal to all polynomials in `L²(e^{−|x|²/2} dx)` vanishes.** Route: its
products with the Gaussian have vanishing Fourier transform (`integral_cexp_mul_eq_zero`), so the
finite measures `g⁺ μ` and `g⁻ μ` have the same characteristic function and are equal
(`Measure.ext_of_charFun`). -/
theorem ae_eq_zero_of_integral_eval_mul_eq_zero {g : EuclideanPoint n → ℝ} (hgm : StronglyMeasurable g)
    (hg : MemLp g 2 (gaussianMeasure n))
    (hpoly : ∀ p : MvPolynomial (Fin n) ℝ, ∫ x, MvPolynomial.eval x p * g x ∂gaussianMeasure n = 0) :
    g =ᵐ[gaussianMeasure n] 0 := by
  set μ := gaussianMeasure n
  have hint : Integrable g μ := hg.integrable one_le_two
  have hchar := integral_cexp_mul_eq_zero hg hpoly
  have hmeas := hgm.measurable
  set Pp := μ.withDensity fun x => ((g x).toNNReal : ℝ≥0∞)
  set Pm := μ.withDensity fun x => ((-g x).toNNReal : ℝ≥0∞)
  have : IsFiniteMeasure Pp := isFiniteMeasure_withDensity_ofReal hint.2
  have : IsFiniteMeasure Pm := isFiniteMeasure_withDensity_ofReal hint.neg.2
  set φ : EuclideanPoint n → EuclideanSpace ℝ (Fin n) := ⇑(euclideanSpaceEquiv n).symm
  have hφ : Measurable φ := (euclideanSpaceEquiv n).symm.continuous.measurable
  have hinner : ∀ (x : EuclideanPoint n) (t : EuclideanSpace ℝ (Fin n)),
      inner ℝ (φ x) t = ∑ i, x i * euclideanSpaceEquiv n t i := fun x t => by
    simp [φ, euclideanSpaceEquiv, PiLp.inner_apply, mul_comm]
  have hcf : ∀ (h : EuclideanPoint n → ℝ≥0), Measurable h →
      ∀ t, charFun ((μ.withDensity fun x => (h x : ℝ≥0∞)).map φ) t =
        ∫ x, ((h x : ℝ) : ℂ) * cexp (↑(∑ i, x i * euclideanSpaceEquiv n t i) * I) ∂μ := by
    intro h hh t
    rw [charFun_apply, integral_map hφ.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_smul hh]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hinner, NNReal.smul_def, Complex.real_smul]
  have hint' : ∀ (h : EuclideanPoint n → ℝ≥0), Measurable h → (∀ x, (h x : ℝ) ≤ |g x|) → ∀ t,
      Integrable (fun x => ((h x : ℝ) : ℂ) *
        cexp (↑(∑ i, x i * euclideanSpaceEquiv n t i) * I)) μ := by
    intro h hh hle t
    refine hint.norm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg _), Real.norm_eq_abs]
    exact hle x
  have hle₁ : ∀ x, ((g x).toNNReal : ℝ) ≤ |g x| := fun x => by
    rw [Real.coe_toNNReal']; exact max_le (le_abs_self _) (abs_nonneg _)
  have hle₂ : ∀ x, ((-g x).toNNReal : ℝ) ≤ |g x| := fun x => by
    rw [Real.coe_toNNReal']; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hm₁ : Measurable fun x => (g x).toNNReal := hmeas.real_toNNReal
  have hm₂ : Measurable fun x => (-g x).toNNReal := hmeas.neg.real_toNNReal
  have hEq : Pp.map φ = Pm.map φ := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [hcf (fun x => (g x).toNNReal) hm₁ t, hcf (fun x => (-g x).toNNReal) hm₂ t, ← sub_eq_zero,
      ← integral_sub (hint' _ hm₁ hle₁ t) (hint' _ hm₂ hle₂ t),
      ← hchar (euclideanSpaceEquiv n t)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← sub_mul, ← Complex.ofReal_sub, toNNReal_sub_toNNReal_neg, mul_comm]
  have hPP : Pp = Pm := by
    have h := congrArg (Measure.map (euclideanSpaceEquiv n)) hEq
    have hid : ⇑(euclideanSpaceEquiv n) ∘ φ = id := funext fun x => by simp [φ]
    rwa [Measure.map_map (euclideanSpaceEquiv n).continuous.measurable hφ,
      Measure.map_map (euclideanSpaceEquiv n).continuous.measurable hφ, hid, Measure.map_id,
      Measure.map_id] at h
  have hfin : ∫⁻ x, ((g x).toNNReal : ℝ≥0∞) ∂μ ≠ ∞ := by
    have h := measure_ne_top Pp Set.univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hae := (withDensity_eq_iff hm₁.coe_nnreal_ennreal.aemeasurable
    hm₂.coe_nnreal_ennreal.aemeasurable hfin).1 hPP
  filter_upwards [hae] with x hx
  have h := toNNReal_sub_toNNReal_neg (g x)
  rw [ENNReal.coe_inj.1 hx, sub_self] at h
  exact h.symm

/-- **The polynomials are orthogonal to nothing in `L²(ℝⁿ; e^{−|x|²/2} dx)`.** -/
theorem orthogonal_range_gaussianPolynomialLp :
    (LinearMap.range (gaussianPolynomialLp n))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hpoly : ∀ p : MvPolynomial (Fin n) ℝ,
      ∫ x, MvPolynomial.eval x p * g x ∂gaussianMeasure n = 0 := fun p => by
    have h := (Submodule.mem_orthogonal _ _).1 hg _ ⟨p, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [gaussianPolynomialLp_ae_eq p] with x hx
    simp [hx, mul_comm]
  have h := ae_eq_zero_of_integral_eval_mul_eq_zero (Lp.stronglyMeasurable g) (Lp.memLp g) hpoly
  exact Lp.ext (h.trans (Lp.coeFn_zero _ _ _).symm)

/-- **Polynomials are dense in `L²(ℝⁿ; e^{−|x|²/2} dx)`.** -/
theorem topologicalClosure_range_gaussianPolynomialLp :
    (LinearMap.range (gaussianPolynomialLp n)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_range_gaussianPolynomialLp,
    Submodule.bot_orthogonal_eq_top]

end CliffordAnalysis

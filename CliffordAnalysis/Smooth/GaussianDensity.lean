/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.HermiteOrthogonality
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import ClassicalAnalysis.Gaussian.GaussianSchwartz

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
* `ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian`, `…_complex`, `…_weighted` — a real or
  complex function in `L²(ℝⁿ)`, or with `∫ |H|² e^{−|x|²/2} < ∞` only, orthogonal to every
  `p(√2 x) e^{−|x|²/2}` vanishes (`eval_aeval_inv_sqrt_two`: `p(x/√2)` at `√2 x` is `p(x)`).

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

/-! ## Polynomials times `e^{−|x|²/2}` in `L²(ℝⁿ, dx)` -/

open scoped SchwartzMap

/-- The change of variables `u = √2 x` from `ℝⁿ = EuclideanSpace` to the coordinate model:
`∫ F(u/√2) du = 2^{n/2} ∫ F`. -/
theorem integral_comp_toLp_inv_sqrt_two_smul (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ u : EuclideanPoint n, F (WithLp.toLp 2 ((√2)⁻¹ • u)) = √2 ^ n * ∫ x, F x := by
  have h1 := Measure.integral_comp_smul (volume : Measure (EuclideanPoint n))
    (fun u => F (WithLp.toLp 2 u)) (√2)⁻¹
  have h2 := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding F
  rw [h1, Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul]
  congr 1

theorem integrable_comp_toLp_inv_sqrt_two_smul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Integrable F) : Integrable fun u : EuclideanPoint n => F (WithLp.toLp 2 ((√2)⁻¹ • u)) := by
  have h2 : Integrable fun u : EuclideanPoint n => F (WithLp.toLp 2 u) :=
    ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding).2 hF
  exact h2.comp_smul (inv_ne_zero (Real.sqrt_pos.2 two_pos).ne')

/-- **A real `L²(ℝⁿ)` function orthogonal to every `p(√2 x) e^{−|x|²/2}` vanishes**: through
`g(u) = e^{|u|²/4} H(u/√2)`, an element of `L²(e^{−|u|²/2} du)` orthogonal to the polynomials. -/
theorem ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHm : StronglyMeasurable H) (hH : MemLp H 2 volume)
    (h : ∀ p : MvPolynomial (Fin n) ℝ,
      ∫ x, MvPolynomial.eval (fun j => √2 * x j) p * Real.exp (-(‖x‖ ^ 2) / 2) * H x = 0) :
    H =ᵐ[volume] 0 := by
  set c := √2
  have hc : 0 < c := Real.sqrt_pos.2 two_pos
  have hc2 : c ^ 2 = 2 := Real.sq_sqrt zero_le_two
  set T : EuclideanPoint n → EuclideanSpace ℝ (Fin n) := fun u => WithLp.toLp 2 (c⁻¹ • u)
  have hT : Continuous T := (PiLp.continuous_toLp 2 _).comp (continuous_const_smul _)
  have hnorm : ∀ u : EuclideanPoint n, ‖T u‖ ^ 2 = euclideanNormSq u / 2 := fun u => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [T, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow,
      inv_pow, hc2, euclideanNormSq, ← Finset.mul_sum]
    ring
  set g : EuclideanPoint n → ℝ := fun u => Real.exp (euclideanNormSq u / 4) * H (T u)
  have hgm : StronglyMeasurable g :=
    ((Real.continuous_exp.comp (by unfold euclideanNormSq; fun_prop)).stronglyMeasurable).mul
      (hHm.comp_measurable hT.measurable)
  have hgsq : ∀ u, (gaussian u).toNNReal • g u ^ 2 = H (T u) ^ 2 := fun u => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussian_pos u).le, smul_eq_mul, gaussian, mul_pow,
      ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    norm_num
    ring_nf; simp
  have hHsq : Integrable fun x => H x ^ 2 := (memLp_two_iff_integrable_sq hH.aestronglyMeasurable).1 hH
  have hgL2 : MemLp g 2 (gaussianMeasure n) := by
    rw [memLp_two_iff_integrable_sq hgm.aestronglyMeasurable, gaussianMeasure,
      integrable_withDensity_iff_integrable_smul measurable_gaussian.real_toNNReal]
    simp_rw [hgsq]
    exact integrable_comp_toLp_inv_sqrt_two_smul hHsq
  have hpoly : ∀ p : MvPolynomial (Fin n) ℝ,
      ∫ x, MvPolynomial.eval x p * g x ∂gaussianMeasure n = 0 := fun p => by
    rw [gaussianMeasure, integral_withDensity_eq_integral_smul measurable_gaussian.real_toNNReal]
    set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
      MvPolynomial.eval (fun j => √2 * x j) p * Real.exp (-(‖x‖ ^ 2) / 2) * H x
    have hpt : ∀ u : EuclideanPoint n, (gaussian u).toNNReal • (MvPolynomial.eval u p * g u) =
        F (T u) := by
      intro u
      have hu : (fun j => √2 * (T u) j) = u := funext fun j => by
        simp [T, c]
      have he : Real.exp (-euclideanNormSq u / 2) * Real.exp (euclideanNormSq u / 4) =
          Real.exp (-(euclideanNormSq u / 2) / 2) := by rw [← Real.exp_add]; ring_nf
      simp only [F, hu, hnorm, NNReal.smul_def, smul_eq_mul, gaussian, g,
        Real.coe_toNNReal _ (Real.exp_pos _).le]
      linear_combination (MvPolynomial.eval u p * H (T u)) * he
    calc ∫ u, (gaussian u).toNNReal • (MvPolynomial.eval u p * g u)
        = ∫ u, F (T u) := integral_congr_ae (Eventually.of_forall hpt)
      _ = √2 ^ n * ∫ x, F x := integral_comp_toLp_inv_sqrt_two_smul F
      _ = 0 := by rw [h p, mul_zero]
  have hae := ae_eq_zero_of_integral_eval_mul_eq_zero hgm hgL2 hpoly
  have hint0 : ∫ u, H (T u) ^ 2 = 0 := by
    have h0 : ∫ u, g u ^ 2 ∂gaussianMeasure n = 0 := by
      have h00 : (fun u => g u ^ 2) =ᵐ[gaussianMeasure n] fun _ => 0 :=
        hae.mono fun u hu => by simp only [hu, Pi.zero_apply]; ring
      rw [integral_congr_ae h00, integral_zero]
    rw [gaussianMeasure, integral_withDensity_eq_integral_smul measurable_gaussian.real_toNNReal] at h0
    simpa only [hgsq] using h0
  rw [integral_comp_toLp_inv_sqrt_two_smul (fun x => H x ^ 2)] at hint0
  have hint : ∫ x, H x ^ 2 = 0 := by
    rcases mul_eq_zero.1 hint0 with h0 | h0
    · exact absurd h0 (pow_ne_zero _ hc.ne')
    · exact h0
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (H x)) hHsq).1 hint
  filter_upwards [h2] with x hx
  simpa using hx

/-- **A complex `L²(ℝⁿ)` function orthogonal to every `p(√2 x) e^{−|x|²/2}` vanishes.** -/
theorem ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian_complex
    {G : EuclideanSpace ℝ (Fin n) → ℂ} (hG : MemLp G 2 volume)
    (h : ∀ p : MvPolynomial (Fin n) ℝ,
      ∫ x, ((MvPolynomial.eval (fun j => √2 * x j) p * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) * G x = 0) :
    G =ᵐ[volume] 0 := by
  set G' := hG.aestronglyMeasurable.mk G
  have hGG' : G =ᵐ[volume] G' := hG.aestronglyMeasurable.ae_eq_mk
  have hG'm : StronglyMeasurable G' := hG.aestronglyMeasurable.stronglyMeasurable_mk
  have hG'L : MemLp G' 2 volume := hG.ae_eq hGG'
  have hq : ∀ p : MvPolynomial (Fin n) ℝ, MemLp (fun x : EuclideanSpace ℝ (Fin n) =>
      ((MvPolynomial.eval (fun j => √2 * x j) p * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) 2 volume := by
    intro p
    set ℓ : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun j => √2 • EuclideanSpace.proj j
    have hp := ClassicalAnalysis.hasTemperateGrowth_eval_comp _ ℓ p
    set φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.smulLeftCLM ℂ
      (fun x => ((MvPolynomial.eval (fun j => ℓ j x) p : ℝ) : ℂ))
      (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (ClassicalAnalysis.gaussianSchwartz _))
    refine (φ.memLp 2 volume).ae_eq (Eventually.of_forall fun x => ?_)
    change SchwartzMap.smulLeftCLM ℂ _ _ x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hp, SchwartzMap.postcompCLM_apply,
      ClassicalAnalysis.gaussianSchwartz_apply, smul_eq_mul]
    simp only [ℓ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofRealCLM_apply]
    push_cast
    rfl
  have hpart : ∀ ψ : ℂ →L[ℝ] ℝ, (fun x => ψ (G' x)) =ᵐ[volume] 0 := by
    intro ψ
    refine ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian
      (ψ.continuous.comp_stronglyMeasurable hG'm) (ψ.comp_memLp' hG'L) fun p => ?_
    have hi : Integrable fun x => ((MvPolynomial.eval (fun j => √2 * x j) p *
        Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) * G' x :=
      (hq p).integrable_mul hG'L
    have h0 : ∫ x, ((MvPolynomial.eval (fun j => √2 * x j) p *
        Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) * G' x = 0 := by
      rw [← h p]
      exact integral_congr_ae (hGG'.mono fun x hx => by simp [hx])
    have h1 := ψ.integral_comp_comm hi
    rw [h0, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← Complex.real_smul, map_smul, smul_eq_mul]
  have hre := hpart Complex.reCLM
  have him := hpart Complex.imCLM
  refine hGG'.trans ?_
  filter_upwards [hre, him] with x h1 h2
  exact Complex.ext h1 h2

/-- `p(x/√2)`, evaluated at `√2 x`, is `p(x)`. -/
theorem eval_aeval_inv_sqrt_two {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (fun j => √2 * x j)
        (MvPolynomial.aeval (fun i => MvPolynomial.C (√2)⁻¹ * MvPolynomial.X i) p) =
      MvPolynomial.eval (WithLp.ofLp x) p := by
  have hs : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_mul, MvPolynomial.eval_X, inv_mul_cancel_left₀ hs]

/-- **A function in `L²(ℝⁿ; e^{−|x|²/2} dx)` orthogonal to every `p(√2 x) e^{−|x|²/2}` vanishes**:
the weighted counterpart of `ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian_complex`, for `H`
with `∫ |H|² e^{−|x|²/2} < ∞` only, through `ae_eq_zero_of_integral_eval_mul_eq_zero` applied to the
real and imaginary parts of `H`. -/
theorem ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian_weighted {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℂ} (hHm : AEStronglyMeasurable H volume)
    (hH : Integrable fun x => Real.exp (-(‖x‖ ^ 2) / 2) * ‖H x‖ ^ 2)
    (hi : ∀ p : MvPolynomial (Fin n) ℝ, Integrable fun x =>
      ((MvPolynomial.eval (fun j => √2 * x j) p * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) * H x)
    (h : ∀ p : MvPolynomial (Fin n) ℝ,
      ∫ x, ((MvPolynomial.eval (fun j => √2 * x j) p * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) *
        H x = 0) :
    H =ᵐ[volume] 0 := by
  set H' := hHm.mk H
  have hHH' : H =ᵐ[volume] H' := hHm.ae_eq_mk
  have hH'm : StronglyMeasurable H' := hHm.stronglyMeasurable_mk
  have hnorm : ∀ u : EuclideanPoint n, ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      euclideanNormSq u := fun u => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [euclideanNormSq, Real.norm_eq_abs, sq_abs]
  have hpart : ∀ ψ : ℂ →L[ℝ] ℝ, (fun x => ψ (H' x)) =ᵐ[volume] 0 := by
    intro ψ
    set g : EuclideanPoint n → ℝ := fun u => ψ (H' (WithLp.toLp 2 u))
    have hgm : StronglyMeasurable g :=
      ψ.continuous.comp_stronglyMeasurable
        (hH'm.comp_measurable (PiLp.continuous_toLp 2 _).measurable)
    have hT : Integrable fun u : EuclideanPoint n =>
        Real.exp (-(‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2) / 2) *
          ‖H' (WithLp.toLp 2 u)‖ ^ 2 := by
      have h2 : Integrable fun x => Real.exp (-(‖x‖ ^ 2) / 2) * ‖H' x‖ ^ 2 :=
        hH.congr (hHH'.mono fun x hx => by simp only [hx])
      exact ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding).2 h2
    have hgL2 : MemLp g 2 (gaussianMeasure n) := by
      rw [memLp_two_iff_integrable_sq hgm.aestronglyMeasurable, integrable_gaussianMeasure_iff]
      refine (hT.const_mul (‖ψ‖ ^ 2)).mono' (measurable_gaussian.stronglyMeasurable.smul
        (hgm.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
      rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gaussian_pos u),
        abs_of_nonneg (sq_nonneg _), gaussian, ← hnorm]
      have hψ : g u ^ 2 ≤ (‖ψ‖ * ‖H' (WithLp.toLp 2 u)‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ψ.le_opNorm _) 2
      calc Real.exp (-‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2) * g u ^ 2
          ≤ Real.exp (-‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2) *
              (‖ψ‖ * ‖H' (WithLp.toLp 2 u)‖) ^ 2 := by gcongr
        _ = _ := by ring
    have hpoly : ∀ p : MvPolynomial (Fin n) ℝ,
        ∫ u, MvPolynomial.eval u p * g u ∂gaussianMeasure n = 0 := by
      intro p
      set p' := MvPolynomial.aeval (fun i => MvPolynomial.C (√2)⁻¹ * MvPolynomial.X i) p
      set F : EuclideanSpace ℝ (Fin n) → ℂ := fun x =>
        ((MvPolynomial.eval (fun j => √2 * x j) p' * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) * H' x
      have hF : Integrable F := (hi p').congr (hHH'.mono fun x hx => by simp only [F, hx])
      have hF0 : ∫ x, F x = 0 := by
        rw [← h p']
        exact integral_congr_ae (hHH'.mono fun x hx => by simp only [F, hx])
      have hpt : ∀ u : EuclideanPoint n, gaussian u • (MvPolynomial.eval u p * g u) =
          ψ (F (WithLp.toLp 2 u)) := fun u => by
        simp only [F, p', eval_aeval_inv_sqrt_two, hnorm, gaussian, g, ← Complex.real_smul,
          map_smul, smul_eq_mul]
        ring
      rw [integral_gaussianMeasure]
      simp_rw [hpt]
      rw [(PiLp.volume_preserving_toLp (Fin n)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding (fun x => ψ (F x)),
        ψ.integral_comp_comm hF, hF0, map_zero]
    have hae := ae_eq_zero_of_integral_eval_mul_eq_zero hgm hgL2 hpoly
    have hae' : ∀ᵐ u : EuclideanPoint n, g u = 0 := by
      have h0 : ∀ᵐ u ∂gaussianMeasure n, g u = 0 := hae
      rw [gaussianMeasure,
        ae_withDensity_iff measurable_gaussian.real_toNNReal.coe_nnreal_ennreal] at h0
      exact h0.mono fun u hu => hu (by simpa using gaussian_pos u)
    filter_upwards [(PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae hae'] with x hx
    simpa [g] using hx
  refine hHH'.trans ?_
  filter_upwards [hpart Complex.reCLM, hpart Complex.imCLM] with x h1 h2
  exact Complex.ext h1 h2

end CliffordAnalysis

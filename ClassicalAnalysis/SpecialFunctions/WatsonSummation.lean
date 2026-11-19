/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.GeneratingFunction
public import ClassicalAnalysis.Gegenbauer.WeightedIntegral

/-!
# Gauss's two summation theorems and Watson's theorem

Clifford-free.  For real parameters, with `(x)_n` the rising factorial:

* `hasSum_gauss` — **Gauss's theorem** `₂F₁(α, β; γ; 1) = Γ(γ)Γ(γ − α − β)/(Γ(γ − α)Γ(γ − β))`
  for `α, β > 0`, `γ > α + β`: Euler's integral
  `(β)_n/(γ)_n = ∫₀¹ t^{β+n−1}(1 − t)^{γ−β−1} dt/B(β, γ − β)`
  (`integral_rpow_add_nat_mul_one_sub_rpow`), the binomial series `∑ (α)_n tⁿ/n! = (1 − t)^{−α}`
  and termwise integration of a nonnegative series (`hasSum_intervalIntegral_of_nonneg`, dominated
  by its own sum);
* `hasSum_gauss_second` — **Gauss's second theorem**
  `₂F₁(a, b; (a + b + 1)/2; 1/2) = √π Γ((a + b + 1)/2)/(Γ((a + 1)/2) Γ((b + 1)/2))`, `a, b > 0`:
  for `b ≤ a` Euler's integral in `b` and the binomial series at `t/2` leave
  `∫₀¹ t^{b−1}(1 − t)^{d−b−1}(1 − t/2)^{−a} dt`, `d = (a + b + 1)/2`, which the substitution
  `v = (t/(2 − t))²` turns into a Beta integral
  (`integral_rpow_mul_one_sub_rpow_mul_two_sub_rpow`), and duplication;
* `hasSum_even_part_gauss_second` — the even part of `s ↦ ₂F₁(a, b; (a + b + 1)/2; (1 − s)/2)`
  on `(−1, 1)` is `₂F₁(a, b; (a + b + 1)/2; 1/2) ₂F₁(a/2, b/2; 1/2; s²)`: rearranging the double
  series (`hasSum_gaussCoeff_mul_choose`) and Gauss's second theorem with the parameters
  `a + 2k`, `b + 2k`;
* `hasSum_watson` — **Watson's theorem**
  `₃F₂(a, b, c; (a + b + 1)/2, 2c; 1) = √π Γ(c + 1/2) Γ((a + b + 1)/2) Γ((1 − a − b + 2c)/2) /
  (Γ((a + 1)/2) Γ((b + 1)/2) Γ((1 − a + 2c)/2) Γ((1 − b + 2c)/2))` for `a, b, c > 0` and
  `2c − a − b > −1`: Euler's integral in `c`, symmetrized under `t ↦ 1 − t`, turns the sum into
  `∫₀¹ (t(1 − t))^{c−1} (F(t) + F(1 − t))/2 dt/B(c, c)`, `F = ₂F₁(a, b; (a + b + 1)/2; ·)`, which
  sees only the even part of `F` about `1/2`; with `s = 1 − 2t` the even moments
  (`integral_rpow_mul_one_sub_rpow_mul_one_sub_two_mul_pow`) leave Gauss's theorem for
  `₂F₁(a/2, b/2; c + 1/2; 1)`.  Integrability of the symmetrized integrand comes from monotone
  convergence (`intervalIntegrable_and_integral_eq_of_hasSum`), so nothing is assumed a priori.

The convergence of `₂F₁(a, b; c; x)` for `|x| < 1` (`summable_gaussCoeff_mul_pow`) is mathlib's
radius of convergence of `ordinaryHypergeometricSeries`.

[BDeSS10b, §4.3, p. 8] recalls Watson's theorem [Erdélyi et al., 4.4 (6)].  See the reference key
in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

open MeasureTheory Set

/-! ### Termwise integration of nonnegative series -/

section Tonelli

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {F : α → ℝ}

/-- **Tonelli for series**: for nonnegative integrable `fₙ` with `∑ fₙ = F` almost everywhere,
`∫⁻ ofReal F = ∑ ofReal (∫ fₙ)`. -/
theorem lintegral_ofReal_eq_tsum_ofReal_integral (hf : ∀ n, Integrable (f n) μ)
    (h0 : ∀ n, 0 ≤ᵐ[μ] f n) (hF : ∀ᵐ x ∂μ, HasSum (fun n => f n x) (F x)) :
    ∫⁻ x, ENNReal.ofReal (F x) ∂μ = ∑' n, ENNReal.ofReal (∫ x, f n x ∂μ) := by
  have h0' : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f n x := ae_all_iff.mpr h0
  calc ∫⁻ x, ENNReal.ofReal (F x) ∂μ = ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF, h0'] with x hx hx0
        rw [← hx.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hx0 hx.summable]
    _ = ∑' n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ :=
        lintegral_tsum fun n => (hf n).aemeasurable.ennreal_ofReal
    _ = ∑' n, ENNReal.ofReal (∫ x, f n x ∂μ) :=
        tsum_congr fun n => (ofReal_integral_eq_lintegral_ofReal (hf n) (h0 n)).symm

/-- **Monotone convergence for series**: if the `fₙ ≥ 0` are integrable, `∑ fₙ = F` almost
everywhere and `∑ ∫ fₙ = I`, then `F` is integrable with `∫ F = I`. -/
theorem integrable_and_integral_eq_of_hasSum_integral (hf : ∀ n, Integrable (f n) μ)
    (h0 : ∀ n, 0 ≤ᵐ[μ] f n) (hF : ∀ᵐ x ∂μ, HasSum (fun n => f n x) (F x)) {I : ℝ}
    (hI : HasSum (fun n => ∫ x, f n x ∂μ) I) : Integrable F μ ∧ ∫ x, F x ∂μ = I := by
  have hF0 : 0 ≤ᵐ[μ] F := by
    filter_upwards [hF, ae_all_iff.mpr h0] with x hx hx0 using hx.nonneg hx0
  have hint0 : ∀ n, 0 ≤ ∫ x, f n x ∂μ := fun n => integral_nonneg_of_ae (h0 n)
  have hL : ∫⁻ x, ENNReal.ofReal (F x) ∂μ = ENNReal.ofReal I := by
    rw [lintegral_ofReal_eq_tsum_ofReal_integral hf h0 hF,
      ← ENNReal.ofReal_tsum_of_nonneg hint0 hI.summable, hI.tsum_eq]
  have hmeas : AEStronglyMeasurable F μ := by
    refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
      (f := fun N x => ∑ n ∈ range N, f n x) (fun N => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun n _ => (hf n).aestronglyMeasurable
    · filter_upwards [hF] with x hx using hx.tendsto_sum_nat
  have hInt : Integrable F μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hF0, hL]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hF0 hmeas, hL, ENNReal.toReal_ofReal (hI.nonneg hint0)]

/-- **Dominated convergence for nonnegative series**: if the `fₙ ≥ 0` sum to an integrable `F`
almost everywhere, then `∑ ∫ fₙ = ∫ F`. -/
theorem hasSum_integral_of_nonneg (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h0 : ∀ n, 0 ≤ᵐ[μ] f n) (hF : ∀ᵐ x ∂μ, HasSum (fun n => f n x) (F x))
    (hFi : Integrable F μ) : HasSum (fun n => ∫ x, f n x ∂μ) (∫ x, F x ∂μ) := by
  refine hasSum_integral_of_dominated_convergence f hf (fun n => ?_) ?_ ?_ hF
  · filter_upwards [h0 n] with x hx
    rw [Real.norm_of_nonneg hx]
  · filter_upwards [hF] with x hx using hx.summable
  · refine hFi.congr ?_
    filter_upwards [hF] with x hx using hx.tsum_eq.symm

end Tonelli

/-- `hasSum_integral_of_nonneg` on an interval, with the hypotheses on the open interval. -/
theorem hasSum_intervalIntegral_of_nonneg {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ n, ContinuousOn (f n) (Ioo a b)) (h0 : ∀ n, ∀ t ∈ Ioo a b, 0 ≤ f n t)
    (hF : ∀ t ∈ Ioo a b, HasSum (fun n => f n t) (F t))
    (hFi : IntervalIntegrable F volume a b) :
    HasSum (fun n => ∫ t in a..b, f n t) (∫ t in a..b, F t) := by
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact hasSum_integral_of_nonneg (fun n => (hf n).aestronglyMeasurable measurableSet_Ioo)
    (fun n => ae_restrict_of_forall_mem measurableSet_Ioo (h0 n))
    (ae_restrict_of_forall_mem measurableSet_Ioo hF)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hFi)

/-- `integrable_and_integral_eq_of_hasSum_integral` on an interval, with the hypotheses on
the open interval. -/
theorem intervalIntegrable_and_integral_eq_of_hasSum {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ n, IntervalIntegrable (f n) volume a b)
    (h0 : ∀ n, ∀ t ∈ Ioo a b, 0 ≤ f n t) (hF : ∀ t ∈ Ioo a b, HasSum (fun n => f n t) (F t))
    {I : ℝ} (hI : HasSum (fun n => ∫ t in a..b, f n t) I) :
    IntervalIntegrable F volume a b ∧ ∫ t in a..b, F t = I := by
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hI ⊢
  have h := integrable_and_integral_eq_of_hasSum_integral
    (fun n => (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (hf n))
    (fun n => ae_restrict_of_forall_mem measurableSet_Ioo (h0 n))
    (ae_restrict_of_forall_mem measurableSet_Ioo hF) hI
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr h.1, h.2⟩

/-! ### Euler's integral -/

/-- `t ↦ t^p (1 − t)^q` is continuous on `(0, 1)`. -/
theorem continuousOn_rpow_mul_one_sub_rpow (p q : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ p * (1 - t) ^ q) (Ioo 0 1) :=
  (continuousOn_id.rpow_const fun _ (ht : _ ∈ Set.Ioo (0 : ℝ) 1) => Or.inl ht.1.ne').mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ (ht : _ ∈ Set.Ioo (0 : ℝ) 1) =>
      Or.inl (sub_pos.2 ht.2).ne')

/-- **Euler's integral** for a quotient of rising factorials: for `β, δ > 0`,
`∫₀¹ t^{β+n−1} (1 − t)^{δ−1} dt = (β)_n/(β + δ)_n · B(β, δ)`, `B(β, δ) = Γ(β)Γ(δ)/Γ(β + δ)`. -/
theorem integral_rpow_add_nat_mul_one_sub_rpow {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ (β + n - 1) * (1 - t) ^ (δ - 1) =
      (ascPochhammer ℝ n).eval β / (ascPochhammer ℝ n).eval (β + δ) *
        (Gamma β * Gamma δ / Gamma (β + δ)) := by
  have hn := n.cast_nonneg (α := ℝ)
  rw [integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
    show β + n - 1 + 1 = β + n by ring, show δ - 1 + 1 = δ by ring,
    show β + n - 1 + (δ - 1) + 2 = β + δ + n by ring,
    Gamma_add_nat_eq_ascPochhammer_mul hβ,
    Gamma_add_nat_eq_ascPochhammer_mul (add_pos hβ hδ)]
  have h1 := (ascPochhammer_pos n (β + δ) (add_pos hβ hδ)).ne'
  have h2 : Gamma (β + δ) ≠ 0 := (Gamma_pos_of_pos (add_pos hβ hδ)).ne'
  field_simp

/-- **Gauss's theorem** `₂F₁(α, β; γ; 1) = Γ(γ) Γ(γ − α − β)/(Γ(γ − α) Γ(γ − β))`, for `α, β > 0`
and `γ > α + β`. -/
theorem hasSum_gauss {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : α + β < γ) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval α * (ascPochhammer ℝ n).eval β /
        ((ascPochhammer ℝ n).eval γ * (n ! : ℝ)))
      (Gamma γ * Gamma (γ - α - β) / (Gamma (γ - α) * Gamma (γ - β))) := by
  have hγβ : 0 < γ - β := by linarith
  have hγαβ : 0 < γ - α - β := by linarith
  have hγ0 : 0 < γ := by linarith
  have hγα : 0 < γ - α := by linarith
  set f : ℕ → ℝ → ℝ := fun n t => (ascPochhammer ℝ n).eval α / (n ! : ℝ) *
    (t ^ (β + n - 1) * (1 - t) ^ (γ - β - 1)) with hfdef
  set F : ℝ → ℝ := fun t => t ^ (β - 1) * (1 - t) ^ (γ - α - β - 1) with hFdef
  have hF : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun n => f n t) (F t) := by
    intro t ht
    have h := (hasSum_ascPochhammer_div_factorial_mul_pow α (u := t)
      (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)).mul_left (t ^ (β - 1) * (1 - t) ^ (γ - β - 1))
    convert h using 1
    · ext n
      simp only [hfdef]
      rw [show β + n - 1 = β - 1 + n by ring, rpow_add_natCast ht.1.ne']
      ring
    · simp only [hFdef]
      rw [show γ - α - β - 1 = γ - β - 1 - α by ring, rpow_sub (sub_pos.2 ht.2)]
      ring
  have hint : ∀ n, ∫ t in (0 : ℝ)..1, f n t =
      (ascPochhammer ℝ n).eval α * (ascPochhammer ℝ n).eval β /
        ((ascPochhammer ℝ n).eval γ * (n ! : ℝ)) * (Gamma β * Gamma (γ - β) / Gamma γ) := by
    intro n
    simp only [hfdef]
    rw [intervalIntegral.integral_const_mul, integral_rpow_add_nat_mul_one_sub_rpow hβ hγβ n,
      show β + (γ - β) = γ by ring]
    ring
  have hFval : ∫ t in (0 : ℝ)..1, F t = Gamma β * Gamma (γ - α - β) / Gamma (γ - α) := by
    simp only [hFdef]
    rw [integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
      show β - 1 + 1 = β by ring, show γ - α - β - 1 + 1 = γ - α - β by ring,
      show β - 1 + (γ - α - β - 1) + 2 = γ - α by ring]
  have hFi : IntervalIntegrable F volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hFval]; positivity)
  have h := hasSum_intervalIntegral_of_nonneg (f := f) zero_le_one
    (fun n => continuousOn_const.mul (continuousOn_rpow_mul_one_sub_rpow _ _))
    (fun n t ht => by
      simp only [hfdef]
      have := ascPochhammer_pos n α hα
      have := ht.1
      have := sub_pos.2 ht.2
      positivity) hF hFi
  simp only [hint, hFval] at h
  have hB : 0 < Gamma β * Gamma (γ - β) / Gamma γ := by positivity
  convert h.div_const (Gamma β * Gamma (γ - β) / Gamma γ) using 1
  · ext n
    field_simp
  · have := (Gamma_pos_of_pos hβ).ne'
    have := (Gamma_pos_of_pos hγβ).ne'
    have := (Gamma_pos_of_pos hγα).ne'
    have := (Gamma_pos_of_pos hγ0).ne'
    field_simp

/-! ### Gauss's second theorem -/

/-- `ψ(t) = (t/(2 − t))²` maps `(0, 1)` onto `(0, 1)`. -/
theorem image_div_two_sub_sq_Ioo :
    (fun t : ℝ => (t / (2 - t)) ^ 2) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hu : 0 < 2 - t := by linarith [ht.2]
    have h1 : t / (2 - t) < 1 := by rw [div_lt_one hu]; linarith [ht.2]
    exact ⟨by have := ht.1; positivity, pow_lt_one₀ (div_nonneg ht.1.le hu.le) h1 two_ne_zero⟩
  · intro hv
    have hs0 : 0 < √v := sqrt_pos.2 hv.1
    have hs1 : √v < 1 := (sqrt_lt' one_pos).2 (by simpa using hv.2)
    refine ⟨2 * √v / (1 + √v), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · have h2 : 2 - 2 * √v / (1 + √v) = 2 / (1 + √v) := by
        field_simp
        ring
      simp only
      rw [h2, div_div_div_cancel_right₀ (by positivity : (1 + √v) ≠ 0),
        mul_div_cancel_left₀ _ two_ne_zero, sq_sqrt hv.1.le]

/-- The substitution `v = (t/(2 − t))²` in the Beta integral: for `b, δ > 0`,
`∫₀¹ t^{b−1} (1 − t)^{δ−1} (2 − t)^{−(b+2δ−1)} dt = 4^{−δ} Γ(b/2)Γ(δ)/Γ(b/2 + δ)`. -/
theorem integral_rpow_mul_one_sub_rpow_mul_two_sub_rpow {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (δ - 1) * (2 - t) ^ (-(b + 2 * δ - 1)) =
      (4 : ℝ) ^ (-δ) * (Gamma (b / 2) * Gamma δ / Gamma (b / 2 + δ)) := by
  set ψ : ℝ → ℝ := fun t => (t / (2 - t)) ^ 2 with hψ
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (4 * t / (2 - t) ^ 3) (Ioo 0 1) t := by
    intro t ht
    have hu : (2 - t) ≠ 0 := by linarith [ht.2]
    have h := (((hasDerivAt_id' t).div ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t))
      hu).pow 2)
    convert h.hasDerivWithinAt using 1
    simp only [Pi.div_apply, Pi.sub_apply, Nat.cast_ofNat, pow_one,
      show (2 : ℕ) - 1 = 1 by norm_num]
    field_simp
    ring
  have hinj : InjOn ψ (Ioo 0 1) := by
    intro x hx y hy hxy
    have hux : 0 < 2 - x := by linarith [hx.2]
    have huy : 0 < 2 - y := by linarith [hy.2]
    have h := (pow_left_inj₀ (div_nonneg hx.1.le hux.le) (div_nonneg hy.1.le huy.le)
      two_ne_zero).mp hxy
    field_simp at h
    linarith
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun v => v ^ (b / 2 - 1) * (1 - v) ^ (δ - 1))
  rw [image_div_two_sub_sq_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)] at key
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, |4 * t / (2 - t) ^ 3| • ((ψ t) ^ (b / 2 - 1) *
      (1 - ψ t) ^ (δ - 1)) = (4 : ℝ) ^ δ *
        (t ^ (b - 1) * (1 - t) ^ (δ - 1) * (2 - t) ^ (-(b + 2 * δ - 1))) := by
    intro t ht
    have ht0 := ht.1
    have hu : 0 < 2 - t := by linarith [ht.2]
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : (ψ t) ^ (b / 2 - 1) = t ^ (b - 2) / (2 - t) ^ (b - 2) := by
      simp only [hψ]
      rw [← rpow_natCast, ← rpow_mul (div_nonneg ht0.le hu.le),
        show ((2 : ℕ) : ℝ) * (b / 2 - 1) = b - 2 by push_cast; ring, div_rpow ht0.le hu.le]
    have h2 : (1 - ψ t) ^ (δ - 1) = 4 ^ (δ - 1) * (1 - t) ^ (δ - 1) /
        (2 - t) ^ (2 * (δ - 1)) := by
      simp only [hψ]
      rw [show 1 - (t / (2 - t)) ^ 2 = 4 * (1 - t) / (2 - t) ^ ((2 : ℕ) : ℝ) by
          rw [rpow_natCast]; field_simp; ring,
        div_rpow (by positivity) (by positivity), mul_rpow (by norm_num) h1t.le,
        ← rpow_mul hu.le, Nat.cast_ofNat]
    have h3 : t ^ (b - 1) = t ^ (b - 2) * t := by
      rw [show b - 1 = b - 2 + 1 by ring, rpow_add_one ht0.ne']
    have h4 : (2 - t) ^ (-(b + 2 * δ - 1)) =
        ((2 - t) ^ (b - 2) * (2 - t) ^ (2 * (δ - 1)) * (2 - t) ^ 3)⁻¹ := by
      rw [rpow_neg hu.le, show b + 2 * δ - 1 = b - 2 + 2 * (δ - 1) + ((3 : ℕ) : ℝ) by
          push_cast; ring, rpow_add_natCast hu.ne', rpow_add hu]
    have h5 : (4 : ℝ) ^ δ = 4 ^ (δ - 1) * 4 := by
      rw [← rpow_add_one (by norm_num : (4 : ℝ) ≠ 0), sub_add_cancel]
    rw [smul_eq_mul, abs_of_pos (by positivity), h1, h2, h3, h4, h5]
    have := rpow_pos_of_pos hu (b - 2)
    have := rpow_pos_of_pos hu (2 * (δ - 1))
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at key
  rw [show b / 2 - 1 + 1 = b / 2 by ring, show δ - 1 + 1 = δ by ring,
    show b / 2 - 1 + (δ - 1) + 2 = b / 2 + δ by ring] at key
  rw [rpow_neg (by norm_num), key]
  have : (0 : ℝ) < 4 ^ δ := by positivity
  field_simp

/-- Gauss's second theorem for `b ≤ a`, where `(b)_n/((a + b + 1)/2)_n` is an Euler integral. -/
theorem hasSum_gauss_second_of_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
        ((ascPochhammer ℝ n).eval ((a + b + 1) / 2) * (n ! : ℝ)) * (1 / 2) ^ n)
      (√π * Gamma ((a + b + 1) / 2) / (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2))) := by
  set d := (a + b + 1) / 2 with hd
  have hδ : 0 < d - b := by rw [hd]; linarith
  have hd0 : 0 < d := by rw [hd]; linarith
  set f : ℕ → ℝ → ℝ := fun n t => (ascPochhammer ℝ n).eval a / (n ! : ℝ) * (1 / 2) ^ n *
    (t ^ (b + n - 1) * (1 - t) ^ (d - b - 1)) with hfdef
  set F : ℝ → ℝ := fun t => 2 ^ a * (t ^ (b - 1) * (1 - t) ^ (d - b - 1) *
    (2 - t) ^ (-(b + 2 * (d - b) - 1))) with hFdef
  have hF : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun n => f n t) (F t) := by
    intro t ht
    have hu : 0 < 2 - t := by linarith [ht.2]
    have h := (hasSum_ascPochhammer_div_factorial_mul_pow a (u := t / 2)
      (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mul_left
        (t ^ (b - 1) * (1 - t) ^ (d - b - 1))
    convert h using 1
    · ext n
      simp only [hfdef]
      rw [show b + n - 1 = b - 1 + n by ring, rpow_add_natCast ht.1.ne',
        show t / 2 = t * (1 / 2) by ring, mul_pow]
      ring
    · simp only [hFdef]
      rw [show -(b + 2 * (d - b) - 1) = -a by rw [hd]; ring, rpow_neg hu.le,
        show 1 - t / 2 = (2 - t) / 2 by ring, div_rpow hu.le (by norm_num)]
      have : 0 < (2 - t) ^ a := by positivity
      field_simp
  have hint : ∀ n, ∫ t in (0 : ℝ)..1, f n t =
      (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
        ((ascPochhammer ℝ n).eval d * (n ! : ℝ)) * (1 / 2) ^ n *
          (Gamma b * Gamma (d - b) / Gamma d) := by
    intro n
    simp only [hfdef]
    rw [intervalIntegral.integral_const_mul, integral_rpow_add_nat_mul_one_sub_rpow hb hδ n,
      show b + (d - b) = d by ring]
    ring
  have hFval : ∫ t in (0 : ℝ)..1, F t =
      2 ^ a * ((4 : ℝ) ^ (-(d - b)) * (Gamma (b / 2) * Gamma (d - b) / Gamma ((a + 1) / 2))) := by
    simp only [hFdef]
    rw [intervalIntegral.integral_const_mul,
      integral_rpow_mul_one_sub_rpow_mul_two_sub_rpow hb hδ,
      show b / 2 + (d - b) = (a + 1) / 2 by rw [hd]; ring]
  have hFi : IntervalIntegrable F volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by
      rw [hFval]
      have : 0 < (a + 1) / 2 := by linarith
      positivity)
  have h := hasSum_intervalIntegral_of_nonneg (f := f) zero_le_one
    (fun n => continuousOn_const.mul (continuousOn_rpow_mul_one_sub_rpow _ _))
    (fun n t ht => by
      simp only [hfdef]
      have := ascPochhammer_pos n a ha
      have := ht.1
      have := sub_pos.2 ht.2
      positivity) hF hFi
  simp only [hint, hFval] at h
  have hB : 0 < Gamma b * Gamma (d - b) / Gamma d := by positivity
  convert h.div_const (Gamma b * Gamma (d - b) / Gamma d) using 1
  · ext n
    field_simp
  · have hdup := Real.Gamma_mul_Gamma_add_half (b / 2)
    rw [show 2 * (b / 2) = b by ring, show b / 2 + 1 / 2 = (b + 1) / 2 by ring] at hdup
    have hpow : (2 : ℝ) ^ a * (4 : ℝ) ^ (-(d - b)) * 2 ^ (1 - b) = 1 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num),
        ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
      rw [show a + 2 * -(d - b) + (1 - b) = 0 by rw [hd]; ring, rpow_zero]
    have h1 : 0 < Gamma ((a + 1) / 2) := Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Gamma ((b + 1) / 2) := Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Gamma (d - b) := Gamma_pos_of_pos hδ
    have h4 : 0 < Gamma b := Gamma_pos_of_pos hb
    have h5 : 0 < Gamma (b / 2) := Gamma_pos_of_pos (by linarith)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    linear_combination (-(2 ^ a * (4 : ℝ) ^ (-(d - b)))) * hdup - (√π * Gamma b) * hpow

/-- **Gauss's second theorem** `₂F₁(a, b; (a + b + 1)/2; 1/2)
= √π Γ((a + b + 1)/2)/(Γ((a + 1)/2) Γ((b + 1)/2))`, for `a, b > 0`. -/
theorem hasSum_gauss_second {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
        ((ascPochhammer ℝ n).eval ((a + b + 1) / 2) * (n ! : ℝ)) * (1 / 2) ^ n)
      (√π * Gamma ((a + b + 1) / 2) / (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2))) := by
  rcases le_total b a with h | h
  · exact hasSum_gauss_second_of_le ha hb h
  · convert hasSum_gauss_second_of_le hb ha h using 1
    · ext n
      rw [show (b + a + 1) / 2 = (a + b + 1) / 2 by ring]
      ring
    · rw [show (b + a + 1) / 2 = (a + b + 1) / 2 by ring]
      ring

/-! ### The even part of `₂F₁(a, b; (a + b + 1)/2; (1 − s)/2)` -/

/-- The `n`-th coefficient `(a)_n (b)_n/((c)_n n!)` of `₂F₁(a, b; c; ·)`. -/
def gaussCoeff (a b c : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
    ((ascPochhammer ℝ n).eval c * (n ! : ℝ))

/-- `(a)_n (b)_n/((c)_n n!) ≥ 0` for `a, b, c > 0`. -/
theorem gaussCoeff_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 ≤ gaussCoeff a b c n := by
  have := ascPochhammer_pos n a ha
  have := ascPochhammer_pos n b hb
  have := ascPochhammer_pos n c hc
  unfold gaussCoeff
  positivity

/-- The series of `₂F₁(a, b; c; x)` converges for `|x| < 1`, `a, b, c > 0` (mathlib's radius of
convergence `1`). -/
theorem summable_gaussCoeff_mul_pow {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {x : ℝ}
    (hx : |x| < 1) : Summable (fun n => gaussCoeff a b c n * x ^ n) := by
  have hr := ordinaryHypergeometricSeries_radius_eq_one (𝔸 := ℝ) a b c (fun k => by
    have := k.cast_nonneg (α := ℝ)
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith)
  have hs := (ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply (x := x) (by
    rw [hr, Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast (show ‖x‖₊ < 1 by rw [← NNReal.coe_lt_coe]; simpa using hx))
  refine Summable.of_norm (hs.congr fun n => ?_)
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, gaussCoeff]
  congr 1
  field_simp

/-- `∑_j C(n, j) yʲ = (1 + y)ⁿ`, as a series. -/
theorem hasSum_natChoose_mul_pow (n : ℕ) (y : ℝ) :
    HasSum (fun j : ℕ => (n.choose j : ℝ) * y ^ j) ((1 + y) ^ n) := by
  have h : HasSum (fun j : ℕ => (n.choose j : ℝ) * y ^ j)
      (∑ j ∈ range (n + 1), (n.choose j : ℝ) * y ^ j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp)
  convert h using 1
  rw [add_comm, add_pow]
  exact sum_congr rfl fun m _ => by ring

/-- The coefficient of `s^{2k}` in the even part: `∑_n (a)_n (b)_n/((d)_n n!) 2^{−n} C(n, 2k)
= ₂F₁(a, b; d; 1/2) (a/2)_k (b/2)_k/((1/2)_k k!)`, `d = (a + b + 1)/2`, by Gauss's second
theorem with the parameters `a + 2k`, `b + 2k`. -/
theorem hasSum_gaussCoeff_mul_choose {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    HasSum (fun n => gaussCoeff a b ((a + b + 1) / 2) n * (1 / 2) ^ n * (n.choose (2 * k) : ℝ))
      (√π * Gamma ((a + b + 1) / 2) / (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) *
        gaussCoeff (a / 2) (b / 2) (1 / 2) k) := by
  set d := (a + b + 1) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hk := k.cast_nonneg (α := ℝ)
  rw [← (add_left_injective (2 * k)).hasSum_iff (fun n hn => ?_)]
  swap
  · have : n < 2 * k := by
      by_contra h
      exact hn ⟨n - 2 * k, by simp only; omega⟩
    simp [Nat.choose_eq_zero_of_lt this]
  have hG := hasSum_gauss_second (a := a + 2 * k) (b := b + 2 * k) (by positivity)
    (by positivity)
  have e2k : ((2 * k : ℕ) : ℝ) = 2 * k := by push_cast; ring
  have hdk : (a + 2 * k + (b + 2 * k) + 1) / 2 = d + ((2 * k : ℕ) : ℝ) := by
    rw [e2k, hd]; ring
  rw [hdk] at hG
  set P := (ascPochhammer ℝ (2 * k)).eval a * (ascPochhammer ℝ (2 * k)).eval b /
    ((ascPochhammer ℝ (2 * k)).eval d * ((2 * k) ! : ℝ)) * (1 / 2) ^ (2 * k) with hP
  have hPd := ascPochhammer_pos (2 * k) d hd0
  convert hG.mul_left P using 1
  · ext m
    simp only [Function.comp, gaussCoeff, hP]
    have hf : (((m + 2 * k) ! : ℕ) : ℝ) =
        ((m + 2 * k).choose (2 * k) : ℝ) * (m ! : ℝ) * ((2 * k) ! : ℝ) := by
      exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial m (2 * k)).symm
    have hC : ((2 * k + m).choose (2 * k) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    have hQ := ascPochhammer_pos m (d + ((2 * k : ℕ) : ℝ)) (by positivity)
    rw [hf, add_comm m (2 * k), ascPochhammer_eval_add a, ascPochhammer_eval_add b,
      ascPochhammer_eval_add d, pow_add, ← e2k]
    field_simp
  · simp only [gaussCoeff, hP]
    have ha2 := ascPochhammer_eval_two_mul (a / 2) k
    have hb2 := ascPochhammer_eval_two_mul (b / 2) k
    rw [show 2 * (a / 2) = a by ring, show a / 2 + 1 / 2 = (a + 1) / 2 by ring] at ha2
    rw [show 2 * (b / 2) = b by ring, show b / 2 + 1 / 2 = (b + 1) / 2 by ring] at hb2
    have hGd := Gamma_add_nat_eq_ascPochhammer_mul hd0 (2 * k)
    have hGa := Gamma_add_nat_eq_ascPochhammer_mul (x := (a + 1) / 2) (by linarith) k
    have hGb := Gamma_add_nat_eq_ascPochhammer_mul (x := (b + 1) / 2) (by linarith) k
    rw [show (a + 2 * k + 1) / 2 = (a + 1) / 2 + k by ring,
      show (b + 2 * k + 1) / 2 = (b + 1) / 2 + k by ring, hGd, hGa, hGb, ha2, hb2,
      factorial_two_mul_eq, show ((1 : ℝ) / 2) ^ (2 * k) = 1 / 4 ^ k by
        rw [pow_mul, one_div_pow, one_div_pow]; norm_num]
    have := ascPochhammer_pos k ((a + 1) / 2) (by linarith)
    have := ascPochhammer_pos k ((b + 1) / 2) (by linarith)
    have := ascPochhammer_pos k (1 / 2 : ℝ) (by norm_num)
    have := Gamma_pos_of_pos hd0
    have := Gamma_pos_of_pos (show 0 < (a + 1) / 2 by linarith)
    have := Gamma_pos_of_pos (show 0 < (b + 1) / 2 by linarith)
    field_simp

/-- **The even part** of `F(x) = ₂F₁(a, b; (a + b + 1)/2; x)` about `x = 1/2`: for `a, b > 0`
and `|s| < 1`, `(F((1 − s)/2) + F((1 + s)/2))/2 = F(1/2) ∑_k (a/2)_k (b/2)_k/((1/2)_k k!) s^{2k}`,
with `F(1/2)` from Gauss's second theorem. -/
theorem hasSum_even_part_gauss_second {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : ℝ}
    (hs : |s| < 1) :
    HasSum (fun k : ℕ => √π * Gamma ((a + b + 1) / 2) /
        (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) * gaussCoeff (a / 2) (b / 2) (1 / 2) k *
          s ^ (2 * k))
      ((∑' n, gaussCoeff a b ((a + b + 1) / 2) n * ((1 - s) / 2) ^ n +
        ∑' n, gaussCoeff a b ((a + b + 1) / 2) n * ((1 + s) / 2) ^ n) / 2) := by
  set d := (a + b + 1) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set A := √π * Gamma d / (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) with hA
  set c : ℕ → ℝ := gaussCoeff a b d with hcdef
  have hc0 : ∀ n, 0 ≤ c n := gaussCoeff_nonneg ha hb hd0
  set T : ℕ × ℕ → ℝ := fun p => c p.1 * (1 / 2) ^ p.1 *
    (((p.1.choose p.2 : ℝ) * s ^ p.2 + (p.1.choose p.2 : ℝ) * (-s) ^ p.2) / 2) with hTdef
  have hs1 : |(1 + |s|) / 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hrowM : ∀ n, HasSum (fun j => c n * (1 / 2) ^ n * ((n.choose j : ℝ) * |s| ^ j))
      (c n * ((1 + |s|) / 2) ^ n) := fun n => by
    convert (hasSum_natChoose_mul_pow n |s|).mul_left (c n * (1 / 2) ^ n) using 1
    rw [div_eq_mul_one_div (1 + |s|), mul_pow]
    ring
  have hM : Summable (fun p : ℕ × ℕ =>
      c p.1 * (1 / 2) ^ p.1 * ((p.1.choose p.2 : ℝ) * |s| ^ p.2)) := by
    rw [summable_prod_of_nonneg (fun p => by have := hc0 p.1; positivity)]
    exact ⟨fun n => (hrowM n).summable,
      (summable_gaussCoeff_mul_pow ha hb hd0 hs1).congr fun n => (hrowM n).tsum_eq.symm⟩
  have hT : Summable T := by
    refine Summable.of_norm_bounded hM (fun p => ?_)
    · have h1 : |((p.1.choose p.2 : ℝ) * s ^ p.2 + (p.1.choose p.2 : ℝ) * (-s) ^ p.2) / 2| ≤
          (p.1.choose p.2 : ℝ) * |s| ^ p.2 := by
        rw [abs_div, abs_two, div_le_iff₀ two_pos]
        calc _ ≤ |(p.1.choose p.2 : ℝ) * s ^ p.2| + |(p.1.choose p.2 : ℝ) * (-s) ^ p.2| :=
              abs_add_le _ _
          _ = _ := by
            rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg,
              abs_of_nonneg (Nat.cast_nonneg _)]
            ring
      rw [Real.norm_eq_abs, hTdef, abs_mul, abs_of_nonneg (by have := hc0 p.1; positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by have := hc0 p.1; positivity)
  have hrow : ∀ n, HasSum (fun j => T (n, j))
      (c n * (1 / 2) ^ n * (((1 + s) ^ n + (1 + -s) ^ n) / 2)) := fun n =>
    (((hasSum_natChoose_mul_pow n s).add (hasSum_natChoose_mul_pow n (-s))).div_const 2).mul_left _
  set S : ℕ → ℝ := fun j => if Even j then A * gaussCoeff (a / 2) (b / 2) (1 / 2) (j / 2) * s ^ j
    else 0 with hSdef
  have hcol : ∀ j, HasSum (fun n => T (n, j)) (S j) := by
    intro j
    rcases Nat.even_or_odd j with hj | hj
    · obtain ⟨k, rfl⟩ := hj
      have h := (hasSum_gaussCoeff_mul_choose ha hb k).mul_right (s ^ (2 * k))
      simp only [hSdef, ← two_mul, even_two_mul, ite_true,
        Nat.mul_div_cancel_left k two_pos]
      convert h using 1
      ext n
      simp only [hTdef, (even_two_mul k).neg_pow, hcdef]
      ring
    · have h0 : ∀ n, T (n, j) = 0 := fun n => by
        simp only [hTdef, hj.neg_pow]
        ring
      simp only [h0, hSdef, Nat.not_even_iff_odd.mpr hj, ite_false]
      exact hasSum_zero
  have htot := hT.hasSum
  have h1 := htot.prod_fiberwise hrow
  have hE : HasSum (fun n => c n * (1 / 2) ^ n * (((1 + s) ^ n + (1 + -s) ^ n) / 2))
      ((∑' n, c n * ((1 - s) / 2) ^ n + ∑' n, c n * ((1 + s) / 2) ^ n) / 2) := by
    have hm : |(1 - s) / 2| < 1 := by
      rw [abs_lt] at hs ⊢
      constructor <;> linarith
    have hp : |(1 + s) / 2| < 1 := by
      rw [abs_lt] at hs ⊢
      constructor <;> linarith
    convert ((summable_gaussCoeff_mul_pow ha hb hd0 hm).hasSum.add
      (summable_gaussCoeff_mul_pow ha hb hd0 hp).hasSum).div_const 2 using 1
    ext n
    rw [div_eq_mul_one_div (1 - s), div_eq_mul_one_div (1 + s), mul_pow, mul_pow,
      ← sub_eq_add_neg]
    ring
  have hval := h1.unique hE
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr htot).prod_fiberwise (fun j => hcol j)
  rw [hval] at h2
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun k l h => by
    simp only at h
    omega
  rw [← hinj.hasSum_iff (fun j hj => ?_)] at h2
  · convert h2 using 1
    ext k
    simp only [Function.comp, hSdef, even_two_mul, ite_true, Nat.mul_div_cancel_left k two_pos]
  · have : ¬ Even j := fun ⟨k, hk⟩ => hj ⟨k, by simp only; omega⟩
    simp only [hSdef, this, ite_false]

/-! ### Watson's theorem -/

/-- `(a)_n (b)_n/((c)_n n!) > 0` for `a, b, c > 0`. -/
theorem gaussCoeff_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 < gaussCoeff a b c n := by
  have := ascPochhammer_pos n a ha
  have := ascPochhammer_pos n b hb
  have := ascPochhammer_pos n c hc
  unfold gaussCoeff
  positivity

/-- The even moments of the symmetric weight: for `c > 0`,
`∫₀¹ t^{c−1} (1 − t)^{c−1} (1 − 2t)^{2k} dt = ½ (1/4)^{c−1} √π Γ(c) (1/2)_k/Γ(c + k + 1/2)`,
by `s = 1 − 2t` and `integral_one_sub_sq_rpow_mul_pow_two_mul`. -/
theorem integral_rpow_mul_one_sub_rpow_mul_one_sub_two_mul_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ (c - 1) * (1 - 2 * t) ^ (2 * k) =
      2⁻¹ * ((1 / 4) ^ (c - 1) *
        (√π * Gamma c * (ascPochhammer ℝ k).eval (1 / 2) / Gamma (c + k + 1 / 2))) := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      t ^ (c - 1) * (1 - t) ^ (c - 1) * (1 - 2 * t) ^ (2 * k) =
        (fun s : ℝ => (1 / 4 : ℝ) ^ (c - 1) * ((1 - s ^ 2) ^ (c - 1) * s ^ (2 * k)))
          (1 - 2 * t) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only
    rw [← mul_rpow ht.1 (by linarith [ht.2]),
      show t * (1 - t) = 1 / 4 * (1 - (1 - 2 * t) ^ 2) by ring,
      mul_rpow (by norm_num) (by nlinarith [ht.1, ht.2])]
    ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_sub_mul
      (fun s : ℝ => (1 / 4 : ℝ) ^ (c - 1) * ((1 - s ^ 2) ^ (c - 1) * s ^ (2 * k)))
      two_ne_zero 1]
  simp only [mul_one, mul_zero, sub_zero, smul_eq_mul]
  rw [show (1 : ℝ) - 2 = -1 by norm_num, intervalIntegral.integral_const_mul,
    integral_one_sub_sq_rpow_mul_pow_two_mul (by linarith) k,
    show c - 1 + 1 = c by ring, show c - 1 + k + 3 / 2 = c + k + 1 / 2 by ring]


/-- **Watson's theorem** `₃F₂(a, b, c; (a + b + 1)/2, 2c; 1)
= √π Γ(c + 1/2) Γ((a + b + 1)/2) Γ((1 − a − b + 2c)/2) /
  (Γ((a + 1)/2) Γ((b + 1)/2) Γ((1 − a + 2c)/2) Γ((1 − b + 2c)/2))`, for `a, b, c > 0` and
`2c − a − b > −1` (the convergence condition). -/
theorem hasSum_watson {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : -1 < 2 * c - a - b) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        (ascPochhammer ℝ n).eval c /
          ((ascPochhammer ℝ n).eval ((a + b + 1) / 2) * (ascPochhammer ℝ n).eval (2 * c) *
            (n ! : ℝ)))
      (√π * Gamma (c + 1 / 2) * Gamma ((a + b + 1) / 2) * Gamma ((1 - a - b + 2 * c) / 2) /
        (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2) * Gamma ((1 - a + 2 * c) / 2) *
          Gamma ((1 - b + 2 * c) / 2))) := by
  set d := (a + b + 1) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set A := √π * Gamma d / (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) with hA
  have hA0 : 0 < A := by
    have := Gamma_pos_of_pos hd0
    have := Gamma_pos_of_pos (show 0 < (a + 1) / 2 by linarith)
    have := Gamma_pos_of_pos (show 0 < (b + 1) / 2 by linarith)
    positivity
  set w : ℝ → ℝ := fun t => t ^ (c - 1) * (1 - t) ^ (c - 1) with hw
  set F : ℝ → ℝ := fun x => ∑' n, gaussCoeff a b d n * x ^ n with hF
  set W : ℝ → ℝ := fun t => w t * ((F t + F (1 - t)) / 2) with hW
  -- `∫₀¹ W` through the even part and Gauss's theorem for `₂F₁(a/2, b/2; c + 1/2; 1)`
  set K := A * (2⁻¹ * ((1 / 4 : ℝ) ^ (c - 1) * (√π * Gamma c / Gamma (c + 1 / 2)))) with hK
  have hK0 : 0 < K := by
    have := Gamma_pos_of_pos hc
    have := Gamma_pos_of_pos (show 0 < c + 1 / 2 by linarith)
    positivity
  have hgauss := hasSum_gauss (α := a / 2) (β := b / 2) (γ := c + 1 / 2) (by positivity)
    (by positivity) (by linarith)
  set g : ℕ → ℝ → ℝ := fun k t =>
    A * gaussCoeff (a / 2) (b / 2) (1 / 2) k * (w t * (1 - 2 * t) ^ (2 * k)) with hgdef
  have hgint : ∀ k, ∫ t in (0 : ℝ)..1, g k t = K * gaussCoeff (a / 2) (b / 2) (c + 1 / 2) k := by
    intro k
    simp only [hgdef, hw]
    rw [intervalIntegral.integral_const_mul,
      integral_rpow_mul_one_sub_rpow_mul_one_sub_two_mul_pow hc k,
      show c + k + 1 / 2 = c + 1 / 2 + k by ring,
      Gamma_add_nat_eq_ascPochhammer_mul (by linarith : 0 < c + 1 / 2)]
    have := ascPochhammer_pos k (1 / 2 : ℝ) (by norm_num)
    have := ascPochhammer_pos k (c + 1 / 2) (by linarith)
    have := Gamma_pos_of_pos (show 0 < c + 1 / 2 by linarith)
    simp only [gaussCoeff, hK]
    field_simp
  have hgsum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun k => g k t) (W t) := by
    intro t ht
    have hs : |1 - 2 * t| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have h := (hasSum_even_part_gauss_second ha hb hs).mul_left (w t)
    rw [show (1 - (1 - 2 * t)) / 2 = t by ring, show (1 + (1 - 2 * t)) / 2 = 1 - t by ring] at h
    convert h using 1
    ext k
    simp only [hgdef]
    ring
  have hg0 : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ g k t := by
    intro k t ht
    have := ht.1
    have := sub_pos.2 ht.2
    exact mul_nonneg (mul_nonneg hA0.le (gaussCoeff_nonneg (by positivity) (by positivity)
      (by norm_num) k)) (mul_nonneg (by positivity) ((even_two_mul k).pow_nonneg _))
  have hWI := intervalIntegrable_and_integral_eq_of_hasSum (f := g) zero_le_one
    (fun k => intervalIntegral.intervalIntegrable_of_integral_ne_zero (by
      rw [hgint]
      exact (mul_pos hK0 (gaussCoeff_pos (by positivity) (by positivity) (by linarith) k)).ne'))
    hg0 hgsum (I := K * (Gamma (c + 1 / 2) * Gamma (c + 1 / 2 - a / 2 - b / 2) /
      (Gamma (c + 1 / 2 - a / 2) * Gamma (c + 1 / 2 - b / 2)))) (by
      simp only [hgint]
      exact hgauss.mul_left K)
  -- the original series, termwise against the symmetrized Euler integral
  set B := Gamma c * Gamma c / Gamma (2 * c) with hB
  have hB0 : 0 < B := by
    have := Gamma_pos_of_pos hc
    have := Gamma_pos_of_pos (show 0 < 2 * c by linarith)
    positivity
  set f : ℕ → ℝ → ℝ := fun n t =>
    gaussCoeff a b d n * (w t * ((t ^ n + (1 - t) ^ n) / 2)) with hfdef
  have hfsum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun n => f n t) (W t) := by
    intro t ht
    have h1 : |t| < 1 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h2 : |1 - t| < 1 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h := (((summable_gaussCoeff_mul_pow ha hb hd0 h1).hasSum.add
      (summable_gaussCoeff_mul_pow ha hb hd0 h2).hasSum).div_const 2).mul_left (w t)
    convert h using 1
    ext n
    simp only [hfdef]
    ring
  have hE : ∀ n, ∫ t in (0 : ℝ)..1, w t * t ^ n =
      (ascPochhammer ℝ n).eval c / (ascPochhammer ℝ n).eval (2 * c) * B := by
    intro n
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      (g := fun t => t ^ (c + n - 1) * (1 - t) ^ (c - 1))
      (fun t ht => by
        simp only [hw]
        rw [show c + n - 1 = c - 1 + n by ring, rpow_add_natCast ht.1.ne']
        ring),
      integral_rpow_add_nat_mul_one_sub_rpow hc hc n, show c + c = 2 * c by ring]
  have hsymm : ∀ n, ∫ t in (0 : ℝ)..1, w t * (1 - t) ^ n = ∫ t in (0 : ℝ)..1, w t * t ^ n := by
    intro n
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => w t * t ^ n) (1 : ℝ)
    simp only [sub_zero, sub_self] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hw, sub_sub_cancel]
    ring
  have hEpos : ∀ n, 0 < (ascPochhammer ℝ n).eval c / (ascPochhammer ℝ n).eval (2 * c) * B :=
    fun n => by
      have := ascPochhammer_pos n c hc
      have := ascPochhammer_pos n (2 * c) (by linarith)
      positivity
  have hfint : ∀ n, ∫ t in (0 : ℝ)..1, f n t = gaussCoeff a b d n *
      ((ascPochhammer ℝ n).eval c / (ascPochhammer ℝ n).eval (2 * c) * B) := by
    intro n
    have hi1 : IntervalIntegrable (fun t => w t * t ^ n) volume 0 1 :=
      intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hE]; exact (hEpos n).ne')
    have hi2 : IntervalIntegrable (fun t => w t * (1 - t) ^ n) volume 0 1 :=
      intervalIntegral.intervalIntegrable_of_integral_ne_zero
        (by rw [hsymm, hE]; exact (hEpos n).ne')
    have hsplit : (fun t => f n t) =
        fun t => gaussCoeff a b d n * ((w t * t ^ n + w t * (1 - t) ^ n) / 2) := by
      ext t
      simp only [hfdef]
      ring
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_add hi1 hi2, hsymm, hE]
    ring
  have h := hasSum_intervalIntegral_of_nonneg (f := f) zero_le_one
    (fun n => continuousOn_const.mul ((continuousOn_rpow_mul_one_sub_rpow _ _).mul
      (Continuous.continuousOn (by fun_prop))))
    (fun n t ht => by
      simp only [hfdef]
      have := ht.1
      have := sub_pos.2 ht.2
      have := gaussCoeff_nonneg ha hb hd0 n
      positivity) hfsum hWI.1
  rw [hWI.2] at h
  simp only [hfint] at h
  convert h.div_const B using 1
  · ext n
    simp only [gaussCoeff]
    have := ascPochhammer_pos n d hd0
    have := ascPochhammer_pos n (2 * c) (by linarith)
    field_simp
  · -- the Gamma algebra
    have hdup := Real.Gamma_mul_Gamma_add_half c
    have hpow : (2 : ℝ)⁻¹ * (1 / 4 : ℝ) ^ (c - 1) = 2 ^ (1 - 2 * c) := by
      rw [one_div, inv_rpow (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← rpow_mul (by norm_num), ← rpow_neg (by norm_num),
        show (2 : ℝ)⁻¹ = 2 ^ (-1 : ℝ) by rw [rpow_neg_one], ← rpow_add (by norm_num)]
      congr 1
      ring
    rw [show c + 1 / 2 - a / 2 - b / 2 = (1 - a - b + 2 * c) / 2 by ring,
      show c + 1 / 2 - a / 2 = (1 - a + 2 * c) / 2 by ring,
      show c + 1 / 2 - b / 2 = (1 - b + 2 * c) / 2 by ring]
    have := Gamma_pos_of_pos hc
    have := Gamma_pos_of_pos (show 0 < c + 1 / 2 by linarith)
    have := Gamma_pos_of_pos (show 0 < 2 * c by linarith)
    have := Gamma_pos_of_pos hd0
    have := Gamma_pos_of_pos (show 0 < (a + 1) / 2 by linarith)
    have := Gamma_pos_of_pos (show 0 < (b + 1) / 2 by linarith)
    have := Gamma_pos_of_pos (show 0 < (1 - a + 2 * c) / 2 by linarith)
    have := Gamma_pos_of_pos (show 0 < (1 - b + 2 * c) / 2 by linarith)
    simp only [hK, hA, hB]
    have hG2c : Gamma (2 * c) = Gamma c * Gamma (c + 1 / 2) / (2 ^ (1 - 2 * c) * √π) := by
      rw [hdup]
      have : (0 : ℝ) < 2 ^ (1 - 2 * c) := by positivity
      field_simp
    rw [← mul_assoc (2 : ℝ)⁻¹, hpow, hG2c]
    have : (0 : ℝ) < 2 ^ (1 - 2 * c) := by positivity
    field_simp

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselSecondKind

/-!
# The derivative in the order and the Bessel function of the second kind

Clifford-free. The coefficients `1/(j! Γ(j + μ + 1))` of `Λ_μ` are entire in the order `μ`
(`Complex.differentiable_one_div_Gamma`), bounded by `M/j!` on a disc of radius `2`
(`exists_bound_inv_Gamma`: past `J₀` the functional equation only shrinks them), so by Cauchy's
estimate their `μ`-derivatives obey the same bound. Hence:

* `hasDerivAt_normalizedBessel_order` — `μ ↦ Λ_μ(s)` is differentiable with derivative
  `besselOrderSeries μ s = ∑ⱼ ∂_μcⱼ(μ) sʲ`, itself a power series in `s` with
  `∂ₛ besselOrderSeries μ = −besselOrderSeries (μ + 1)/4` (`hasDerivAt_besselOrderSeries`);
* `hasDerivAt_besselJ_order` — `∂_μ J_μ(t) = log(t/2) J_μ(t) + (t/2)^μ ∂_μΛ_μ(t²)`
  (`besselJOrderDeriv`), with its `t`-derivative (`hasDerivAt_besselJOrderDeriv`, the `μ`-derivative
  of `J_μ′ = −J_{μ+1} + (μ/t)J_μ`) and the `μ`-derivative of the recurrence
  (`besselJOrderDeriv_recurrence`);
* `besselJ_neg_int` — `J_{−n} = (−1)ⁿ J_n`;
* `besselY` — **the Bessel function of the second kind**, by its definition
  `Y_ν(t) = lim_{μ→ν} (J_μ(t) cos μπ − J_{−μ}(t))/sin μπ`; at integer `n` the limit exists and is
  `(∂_μJ_μ + (−1)ⁿ ∂_μJ_μ|_{−n})/π` (`tendsto_besselY_int`, `besselY_int`), elsewhere it is
  `besselYNonInt` (`besselY_of_not_int`);
* `isCylinderAt_besselY` — `Y_α` satisfies the recurrence relations at every order;
  `besselJ_succ_mul_besselY_sub` — `J_{ν+1}Y_ν − J_νY_{ν+1} = 2/(πt)` at every order, at integers
  as the limit of the non-integer orders;
* `exists_eq_cylinderA₂_besselJ_besselY` — [PS12, p. 6]: every solution of
  `r a″ + (2k + m + 1)a′ + r a = 0` on `r > 0` is `r^{−k−m/2}(C₁J_{k+m/2} + C₂Y_{k+m/2})`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real Metric

namespace ClassicalAnalysis

/-! ## The coefficients in a complex order -/

/-- `cⱼ(w) = (−1/4)ʲ (j!)⁻¹ Γ(j + w + 1)⁻¹` for complex `w`. -/
private def coeffC (j : ℕ) (w : ℂ) : ℂ :=
  ((-(1 / 4 : ℂ)) ^ j * ((j.factorial : ℂ))⁻¹) * (Complex.Gamma (j + w + 1))⁻¹

private theorem differentiable_inv_Gamma_shift (j : ℕ) :
    Differentiable ℂ fun w : ℂ => (Complex.Gamma (j + w + 1))⁻¹ :=
  Complex.differentiable_one_div_Gamma.comp (by fun_prop)

private theorem differentiable_coeffC (j : ℕ) : Differentiable ℂ (coeffC j) :=
  (differentiable_inv_Gamma_shift j).const_mul _

private theorem coeffC_ofReal (j : ℕ) (μ : ℝ) :
    coeffC j μ = (normalizedBesselCoeff μ j : ℂ) := by
  have e : (j : ℂ) + (μ : ℂ) + 1 = ((j + μ + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [coeffC, e, Complex.Gamma_ofReal, normalizedBesselCoeff_eq]
  push_cast
  ring

/-- `|1/Γ(j + w + 1)| ≤ M` for every `j` and every `w` with `|w − ν₀| ≤ 2`. -/
theorem exists_bound_inv_Gamma (ν₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℕ), ∀ w ∈ closedBall (ν₀ : ℂ) 2,
      ‖(Complex.Gamma (j + w + 1))⁻¹‖ ≤ M := by
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (|ν₀| + 3)
  have hc : ∀ j : ℕ, ∃ M, ∀ w ∈ closedBall (ν₀ : ℂ) 2, ‖(Complex.Gamma (j + w + 1))⁻¹‖ ≤ M :=
    fun j => (isCompact_closedBall (ν₀ : ℂ) 2).exists_bound_of_continuousOn
      (differentiable_inv_Gamma_shift j).continuous.continuousOn
  choose Mj hMj using hc
  have hle : ∀ i ∈ Finset.range (J₀ + 1), |Mj i| ≤ ∑ i ∈ Finset.range (J₀ + 1), |Mj i| :=
    fun i hi => Finset.single_le_sum (fun i _ => abs_nonneg (Mj i)) hi
  refine ⟨∑ i ∈ Finset.range (J₀ + 1), |Mj i|, by positivity, fun j w hw => ?_⟩
  have hre : ν₀ - 2 ≤ w.re := by
    have h1 := Complex.abs_re_le_norm (w - ν₀)
    rw [mem_closedBall, dist_eq_norm] at hw
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [neg_abs_le (w.re - ν₀)]
  have tail : ∀ i : ℕ, ‖(Complex.Gamma ((J₀ + i : ℕ) + w + 1))⁻¹‖ ≤ |Mj J₀| := by
    intro i
    induction i with
    | zero => simpa using (hMj J₀ w hw).trans (le_abs_self _)
    | succ i ih =>
      set z : ℂ := ((J₀ + i : ℕ) : ℂ) + w + 1
      have hzre : 1 ≤ z.re := by
        simp only [z, Complex.add_re, Complex.natCast_re, Complex.one_re]
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        push_cast
        linarith [neg_abs_le ν₀]
      have hz : z ≠ 0 := fun h => by simp [h] at hzre; linarith
      have hzn : 1 ≤ ‖z‖ := hzre.trans (Complex.re_le_norm z)
      have e : ((J₀ + (i + 1) : ℕ) : ℂ) + w + 1 = z + 1 := by simp only [z]; push_cast; ring
      rw [e, Complex.Gamma_add_one z hz, mul_inv, norm_mul, norm_inv]
      calc ‖z‖⁻¹ * ‖(Complex.Gamma z)⁻¹‖ ≤ 1 * ‖(Complex.Gamma z)⁻¹‖ := by
            gcongr; exact inv_le_one_of_one_le₀ hzn
        _ ≤ |Mj J₀| := by rw [one_mul]; exact ih
  rcases le_or_gt j J₀ with hj | hj
  · exact (hMj j w hw).trans ((le_abs_self _).trans (hle j (Finset.mem_range.2 (by omega))))
  · obtain ⟨i, rfl⟩ : ∃ i, j = J₀ + i := ⟨j - J₀, by omega⟩
    exact (tail i).trans (hle J₀ (Finset.mem_range.2 (by omega)))

/-! ## The derivative of the coefficients in the order -/

/-- `∂_μ cⱼ(μ)`, the derivative of the coefficient of `Λ_μ` in the order. -/
def besselOrderCoeff (ν : ℝ) (j : ℕ) : ℝ :=
  deriv (fun μ => normalizedBesselCoeff μ j) ν

theorem hasDerivAt_normalizedBesselCoeff_order (ν : ℝ) (j : ℕ) :
    HasDerivAt (fun μ => normalizedBesselCoeff μ j) (besselOrderCoeff ν j) ν := by
  have h := ((differentiable_coeffC j) (ν : ℂ)).hasDerivAt.real_of_complex
  have e : (fun x : ℝ => (coeffC j x).re) = fun μ => normalizedBesselCoeff μ j := by
    funext x; rw [coeffC_ofReal, Complex.ofReal_re]
  rw [e] at h
  exact h.differentiableAt.hasDerivAt

/-- `|cⱼ(μ)|, |∂_μcⱼ(μ)| ≤ M (1/4)ʲ/j!` for `|μ − ν₀| ≤ 1`. -/
theorem exists_bound_besselOrderCoeff (ν₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ ∈ Icc (ν₀ - 1) (ν₀ + 1), ∀ j : ℕ,
      |normalizedBesselCoeff μ j| ≤ M * ((1 / 4) ^ j / j.factorial) ∧
        |besselOrderCoeff μ j| ≤ M * ((1 / 4) ^ j / j.factorial) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_inv_Gamma ν₀
  have hC : ∀ j : ℕ, ∀ w ∈ closedBall (ν₀ : ℂ) 2, ‖coeffC j w‖ ≤ M * ((1 / 4) ^ j / j.factorial) :=
    fun j w hw => by
      rw [coeffC, norm_mul, norm_mul, norm_pow, norm_neg, norm_inv, Complex.norm_natCast]
      have : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [this]
      have hf : (0 : ℝ) < j.factorial := by positivity
      calc (1 / 4 : ℝ) ^ j * (j.factorial : ℝ)⁻¹ * ‖(Complex.Gamma (j + w + 1))⁻¹‖
          ≤ (1 / 4 : ℝ) ^ j * (j.factorial : ℝ)⁻¹ * M := by gcongr; exact hM j w hw
        _ = M * ((1 / 4) ^ j / j.factorial) := by ring
  refine ⟨M, hM0, fun μ hμ j => ⟨?_, ?_⟩⟩
  · have hw : (μ : ℂ) ∈ closedBall (ν₀ : ℂ) 2 := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> linarith [hμ.1, hμ.2]
    have := hC j μ hw
    rwa [coeffC_ofReal, Complex.norm_real, Real.norm_eq_abs] at this
  · have hd := ((differentiable_coeffC j) (μ : ℂ)).hasDerivAt.real_of_complex
    have e : (fun x : ℝ => (coeffC j x).re) = fun μ => normalizedBesselCoeff μ j := by
      funext x; rw [coeffC_ofReal, Complex.ofReal_re]
    rw [e] at hd
    rw [besselOrderCoeff, hd.deriv]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hcl := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (μ : ℂ)) (R := 1) one_pos
      (differentiable_coeffC j).diffContOnCl fun z hz => hC j z (by
        rw [mem_sphere, dist_eq_norm] at hz
        rw [mem_closedBall, dist_eq_norm]
        have h2 : ‖(μ : ℂ) - ν₀‖ ≤ 1 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hμ.1, hμ.2]
        calc ‖z - ν₀‖ = ‖(z - μ) + ((μ : ℂ) - ν₀)‖ := by ring_nf
          _ ≤ ‖z - μ‖ + ‖(μ : ℂ) - ν₀‖ := norm_add_le _ _
          _ ≤ 2 := by linarith)
    simpa using hcl

theorem summable_abs_besselOrderCoeff (ν R : ℝ) :
    Summable fun j : ℕ => |besselOrderCoeff ν j| * |R| ^ j := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_besselOrderCoeff ν
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((Real.summable_pow_div_factorial (|R| / 4)).mul_left M)
  calc |besselOrderCoeff ν j| * |R| ^ j ≤ M * ((1 / 4) ^ j / j.factorial) * |R| ^ j :=
        mul_le_mul_of_nonneg_right (hM ν ⟨by linarith, by linarith⟩ j).2 (by positivity)
    _ = M * ((|R| / 4) ^ j / j.factorial) := by simp only [div_pow, one_pow]; ring

/-- `(j + 1) ∂_μc_{j+1}(ν) = −∂_μcⱼ(ν + 1)/4`. -/
theorem succ_mul_besselOrderCoeff_succ (ν : ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * besselOrderCoeff ν (j + 1) = -(besselOrderCoeff (ν + 1) j / 4) := by
  have h1 := (hasDerivAt_normalizedBesselCoeff_order ν (j + 1)).const_mul ((j + 1 : ℕ) : ℝ)
  have h2 := (((hasDerivAt_normalizedBesselCoeff_order (ν + 1) j).comp_add_const ν 1).div_const
    4).neg
  have e : (fun μ => ((j + 1 : ℕ) : ℝ) * normalizedBesselCoeff μ (j + 1)) =
      fun μ => -(normalizedBesselCoeff (μ + 1) j / 4) :=
    funext fun μ => succ_mul_normalizedBesselCoeff_succ' μ j
  rw [e] at h1
  exact h1.unique h2

/-! ## The derivative of `Λ_μ` in the order -/

/-- `∂_μΛ_μ(s) = ∑ⱼ ∂_μcⱼ(μ) sʲ`. -/
def besselOrderSeries (ν s : ℝ) : ℝ := ∑' j : ℕ, besselOrderCoeff ν j * s ^ j

/-- **`μ ↦ Λ_μ(s)` is differentiable**, with derivative `besselOrderSeries`. -/
theorem hasDerivAt_normalizedBessel_order (ν s : ℝ) :
    HasDerivAt (fun μ => normalizedBessel μ s) (besselOrderSeries ν s) ν := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_besselOrderCoeff ν
  have hu : Summable fun j : ℕ => M * ((|s| / 4) ^ j / j.factorial) :=
    (Real.summable_pow_div_factorial (|s| / 4)).mul_left M
  have hd : ∀ (j : ℕ) (μ : ℝ), μ ∈ Ioo (ν - 1) (ν + 1) →
      HasDerivAt (fun μ => normalizedBesselCoeff μ j * s ^ j) (besselOrderCoeff μ j * s ^ j) μ :=
    fun j μ _ => (hasDerivAt_normalizedBesselCoeff_order μ j).mul_const _
  have hb : ∀ (j : ℕ) (μ : ℝ), μ ∈ Ioo (ν - 1) (ν + 1) →
      ‖besselOrderCoeff μ j * s ^ j‖ ≤ M * ((|s| / 4) ^ j / j.factorial) := fun j μ hμ => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, div_pow]
    calc |besselOrderCoeff μ j| * |s| ^ j ≤ M * ((1 / 4) ^ j / j.factorial) * |s| ^ j :=
          mul_le_mul_of_nonneg_right (hM μ ⟨hμ.1.le, hμ.2.le⟩ j).2 (by positivity)
      _ = M * (|s| ^ j / 4 ^ j / j.factorial) := by rw [div_pow, one_pow]; ring
  have hν : ν ∈ Ioo (ν - 1) (ν + 1) := ⟨by linarith, by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hd hb hν
    (summable_normalizedBessel_of_real ν s) hν

/-- **`∂ₛ ∂_μΛ_μ(s) = −∂_μΛ_{μ+1}(s)/4`**. -/
theorem hasDerivAt_besselOrderSeries (ν s : ℝ) :
    HasDerivAt (besselOrderSeries ν) (-(besselOrderSeries (ν + 1) s / 4)) s :=
  hasDerivAt_tsum_of_succ_mul summable_abs_besselOrderCoeff succ_mul_besselOrderCoeff_succ ν s

/-! ## The derivative of `J_μ` in the order -/

/-- `∂_μJ_μ(t) = log(t/2) J_μ(t) + (t/2)^μ ∂_μΛ_μ(t²)`. -/
def besselJOrderDeriv (ν t : ℝ) : ℝ :=
  Real.log (t / 2) * besselJ ν t + (t / 2) ^ ν * besselOrderSeries ν (t ^ 2)

/-- **`μ ↦ J_μ(t)` is differentiable** for `t > 0`, with derivative `besselJOrderDeriv`. -/
theorem hasDerivAt_besselJ_order (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun μ => besselJ μ t) (besselJOrderDeriv ν t) ν := by
  have ht2 : (0 : ℝ) < t / 2 := by positivity
  have h := (Real.hasStrictDerivAt_const_rpow ht2 ν).hasDerivAt.mul
    (hasDerivAt_normalizedBessel_order ν (t ^ 2))
  have e : (fun μ => besselJ μ t) = fun μ => (t / 2) ^ μ * normalizedBessel μ (t ^ 2) :=
    funext fun μ => besselJ_eq_rpow_mul_normalizedBessel μ ht
  rw [e]
  refine h.congr_deriv ?_
  rw [besselJOrderDeriv, besselJ_eq_rpow_mul_normalizedBessel ν ht]
  ring

/-- **The `t`-derivative of `∂_μJ_μ`**: `∂ₜ∂_μJ_μ = −∂_μJ_{μ+1} + J_μ/t + (μ/t)∂_μJ_μ`. -/
theorem hasDerivAt_besselJOrderDeriv (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselJOrderDeriv ν)
      (-besselJOrderDeriv (ν + 1) t + besselJ ν t / t + ν / t * besselJOrderDeriv ν t) t := by
  have ht0 := ht.ne'
  have ht2 : (t / 2) ≠ 0 := by positivity
  have hlog := ((hasDerivAt_id t).div_const 2).log ht2
  have hJ := hasDerivAt_besselJ_succ_of_real ν ht
  have hP := ((hasDerivAt_id t).div_const 2).rpow_const (p := ν) (Or.inl ht2)
  have hD := (hasDerivAt_besselOrderSeries ν (t ^ 2)).comp t (hasDerivAt_pow 2 t)
  have h := (hlog.mul hJ).add (hP.mul hD)
  refine h.congr_deriv ?_
  simp only [besselJOrderDeriv, id, Function.comp_apply, Nat.cast_ofNat,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  rw [Real.rpow_sub_one ht2, Real.rpow_add_one ht2]
  field_simp
  ring

/-- `J_μ` is continuous in the order. -/
theorem continuousAt_besselJ_order (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun μ => besselJ μ t) ν :=
  (hasDerivAt_besselJ_order ν ht).continuousAt

/-- **The recurrence differentiated in the order**:
`2J_μ/t + (2μ/t)∂_μJ_μ = ∂_μJ_{μ−1} + ∂_μJ_{μ+1}`. -/
theorem besselJOrderDeriv_recurrence (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    2 / t * besselJ ν t + 2 * ν / t * besselJOrderDeriv ν t =
      besselJOrderDeriv (ν - 1) t + besselJOrderDeriv (ν + 1) t := by
  have h1 := (((hasDerivAt_id ν).const_mul 2).div_const t).mul (hasDerivAt_besselJ_order ν ht)
  have h2 := ((hasDerivAt_besselJ_order (ν - 1) ht).comp_sub_const ν 1).add
    ((hasDerivAt_besselJ_order (ν + 1) ht).comp_add_const ν 1)
  have h1' : HasDerivAt (fun μ => besselJ (μ - 1) t + besselJ (μ + 1) t)
      (2 * 1 / t * besselJ ν t + 2 * ν / t * besselJOrderDeriv ν t) ν := by
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun μ => ?_)
    simp only [id]; exact besselJ_add_recurrence_of_real μ ht
  have h1 := h1'
  have := h1.unique h2
  linear_combination this

/-! ## Integer orders -/

/-- `Λ_{−n}(s) = (−s/4)ⁿ Λ_n(s)`. -/
private theorem normalizedBessel_neg_nat (n : ℕ) (s : ℝ) :
    normalizedBessel (-n) s = (-s / 4) ^ n * normalizedBessel n s := by
  have hA := (hasSum_nat_add_iff' n).2 (hasSum_normalizedBessel_of_real (-n) s)
  have hz : ∑ i ∈ Finset.range n, normalizedBesselCoeff (-n) i * s ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have e : ((i : ℝ) + -n + 1) = -((n - i - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [normalizedBesselCoeff, e, Gamma_neg_nat_eq_zero]; simp
  rw [hz, sub_zero] at hA
  have hB := (hasSum_normalizedBessel_of_real n s).mul_left ((-s / 4) ^ n)
  refine hA.unique (hB.congr_fun fun i => ?_)
  have e1 : ((i + n : ℕ) : ℝ) + -n + 1 = (i : ℝ) + 1 := by push_cast; ring
  have e2 : (i : ℝ) + n + 1 = ((i + n : ℕ) : ℝ) + 1 := by push_cast; ring
  simp only [normalizedBesselCoeff]
  rw [e1, e2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hf1 : (0 : ℝ) < i.factorial := by positivity
  have hf2 : (0 : ℝ) < (i + n).factorial := by positivity
  rw [pow_add, pow_add]
  field_simp
  ring

/-- **`J_{−n} = (−1)ⁿ J_n`** for `t > 0`. -/
theorem besselJ_neg_nat (n : ℕ) {t : ℝ} (ht : 0 < t) :
    besselJ (-n) t = (-1) ^ n * besselJ n t := by
  have ht2 : (0 : ℝ) < t / 2 := by positivity
  rw [besselJ_eq_rpow_mul_normalizedBessel _ ht, besselJ_eq_rpow_mul_normalizedBessel _ ht,
    normalizedBessel_neg_nat]
  have e : (t / 2) ^ (-(n : ℝ)) * (-t ^ 2 / 4) ^ n = (-1) ^ n * (t / 2) ^ (n : ℝ) := by
    rw [Real.rpow_neg ht2.le, Real.rpow_natCast,
      show -t ^ 2 / 4 = (-1) * ((t / 2) ^ 2) by ring, mul_pow, ← pow_mul]
    have : (t / 2) ^ n ≠ 0 := by positivity
    field_simp
    ring
  linear_combination normalizedBessel n (t ^ 2) * e

/-- `cos(nπ)² = 1`. -/
private theorem cos_int_mul_pi_sq (n : ℤ) : Real.cos (n * π) ^ 2 = 1 := by
  rw [Real.cos_int_mul_pi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp

/-- **`J_{−n} = cos(nπ) J_n`** for integer `n`, `t > 0`. -/
theorem besselJ_neg_int (n : ℤ) {t : ℝ} (ht : 0 < t) :
    besselJ (-n) t = Real.cos (n * π) * besselJ n t := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simp only [Int.cast_natCast]
    rw [besselJ_neg_nat k ht, Real.cos_nat_mul_pi]
  · simp only [Int.cast_neg, Int.cast_natCast, neg_neg, neg_mul, Real.cos_neg]
    rw [besselJ_neg_nat k ht, Real.cos_nat_mul_pi, ← mul_assoc, ← mul_pow]
    simp

/-! ## The Bessel function of the second kind -/

/-- `Y_n = (∂_μJ_μ|_n + cos(nπ) ∂_μJ_μ|_{−n})/π`, the value of `Y` at an integer order `n`. -/
def besselYInt (ν t : ℝ) : ℝ :=
  (besselJOrderDeriv ν t + Real.cos (ν * π) * besselJOrderDeriv (-ν) t) / π

/-- **The Bessel function of the second kind** by its definition
`Y_ν(t) = lim_{μ→ν} (J_μ(t) cos μπ − J_{−μ}(t))/sin μπ` (Hochstadt). -/
def besselY (ν t : ℝ) : ℝ :=
  limUnder (𝓝[≠] ν) fun μ => (besselJ μ t * Real.cos (μ * π) - besselJ (-μ) t) / Real.sin (μ * π)

/-- **The limit exists at an integer order** `n` and equals `besselYInt n t`. -/
theorem tendsto_besselY_int (n : ℤ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun μ => (besselJ μ t * Real.cos (μ * π) - besselJ (-μ) t) / Real.sin (μ * π))
      (𝓝[≠] (n : ℝ)) (𝓝 (besselYInt n t)) := by
  set F : ℝ → ℝ := fun μ => besselJ μ t * Real.cos (μ * π) - besselJ (-μ) t
  set G : ℝ → ℝ := fun μ => Real.sin (μ * π)
  have hc : Real.cos (n * π) ^ 2 = 1 := cos_int_mul_pi_sq n
  have hs : Real.sin (n * π) = 0 := Real.sin_int_mul_pi n
  have hcn : Real.cos (n * π) ≠ 0 := fun h => by rw [h] at hc; norm_num at hc
  have hF : HasDerivAt F (besselJOrderDeriv n t * Real.cos (n * π) +
      besselJ n t * (-Real.sin (n * π) * (1 * π)) - besselJOrderDeriv (-n) t * (-1)) n :=
    ((hasDerivAt_besselJ_order n ht).mul ((hasDerivAt_id (n : ℝ)).mul_const π).cos).sub
      ((hasDerivAt_besselJ_order (-n) ht).comp (n : ℝ) (hasDerivAt_neg (n : ℝ)))
  have hG : HasDerivAt G (Real.cos (n * π) * (1 * π)) n :=
    ((hasDerivAt_id (n : ℝ)).mul_const π).sin
  have hF0 : F n = 0 := by
    simp only [F]; rw [besselJ_neg_int n ht]; ring
  have hG0 : G n = 0 := hs
  have hG' : Real.cos (n * π) * (1 * π) ≠ 0 := by positivity
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hF).div (hasDerivAt_iff_tendsto_slope.1 hG) hG'
  have hval : (besselJOrderDeriv n t * Real.cos (n * π) +
      besselJ n t * (-Real.sin (n * π) * (1 * π)) - besselJOrderDeriv (-n) t * (-1)) /
      (Real.cos (n * π) * (1 * π)) = besselYInt n t := by
    rw [besselYInt, hs]
    field_simp
    linear_combination (-besselJOrderDeriv (-↑n) t) * hc
  rw [hval] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun μ hμ => ?_)
  have hμ' : μ - n ≠ 0 := sub_ne_zero.2 hμ
  simp only [Pi.div_apply, slope_def_field, hF0, hG0, sub_zero]
  rw [div_div_div_cancel_right₀ hμ']

theorem besselY_int (n : ℤ) {t : ℝ} (ht : 0 < t) : besselY n t = besselYInt n t :=
  (tendsto_besselY_int n ht).limUnder_eq

private theorem sin_ne_zero_of_not_int {ν : ℝ} (hν : ∀ n : ℤ, ν ≠ n) : Real.sin (ν * π) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  exact hν n (by field_simp at hn; linarith [hn])

/-- At a non-integer order the limit is the value `(J_ν cos νπ − J_{−ν})/sin νπ`. -/
theorem besselY_of_not_int {ν : ℝ} (hν : ∀ n : ℤ, ν ≠ n) {t : ℝ} (ht : 0 < t) :
    besselY ν t = besselYNonInt ν t := by
  have hcont : ContinuousAt
      (fun μ => (besselJ μ t * Real.cos (μ * π) - besselJ (-μ) t) / Real.sin (μ * π)) ν := by
    refine ContinuousAt.div ?_ (by fun_prop) (sin_ne_zero_of_not_int hν)
    exact ((continuousAt_besselJ_order ν ht).mul (by fun_prop)).sub
      ((continuousAt_besselJ_order (-ν) ht).comp (continuous_neg.continuousAt))
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- `Y` at integer orders satisfies the recurrence relations. -/
private theorem isCylinderAt_besselYInt (n : ℤ) : IsCylinderAt besselYInt n := fun t ht => by
  set c := Real.cos (n * π)
  have hC : c ^ 2 = 1 := cos_int_mul_pi_sq n
  have E := besselJ_neg_int n ht
  have R1 := besselJOrderDeriv_recurrence n ht
  have R2 := besselJOrderDeriv_recurrence (-n) ht
  have cm : Real.cos (((n : ℝ) - 1) * π) = -c := by rw [sub_mul, one_mul, Real.cos_sub_pi]
  have cp : Real.cos (((n : ℝ) + 1) * π) = -c := by rw [add_mul, one_mul, Real.cos_add_pi]
  have nm : -((n : ℝ) - 1) = -n + 1 := by ring
  have np : -((n : ℝ) + 1) = -n - 1 := by ring
  constructor
  · simp only [besselYInt, cm, cp, nm, np]
    rw [mul_div_assoc', ← add_div, div_left_inj₀ Real.pi_ne_zero]
    linear_combination R1 - c * R2 + (2 * c / t) * E + (2 / t * besselJ n t) * hC
  · have h := ((hasDerivAt_besselJOrderDeriv n ht).add
      ((hasDerivAt_besselJOrderDeriv (-n) ht).const_mul c)).div_const π
    refine h.congr_deriv ?_
    simp only [besselYInt, cm, cp, nm, np]
    linear_combination (1 / (2 * π)) * R1 + (c / (2 * π)) * R2

/-- The integer orders `n + j`, `j` an integer, stay integers. -/
private theorem int_add_one (n : ℤ) : ((n : ℝ) + 1) = ((n + 1 : ℤ) : ℝ) := by push_cast; ring

private theorem int_sub_one (n : ℤ) : ((n : ℝ) - 1) = ((n - 1 : ℤ) : ℝ) := by push_cast; ring

/-- **`Y_α` satisfies the recurrence relations at every order.** -/
theorem isCylinderAt_besselY (α : ℝ) : IsCylinderAt besselY α := fun t ht => by
  by_cases hint : ∃ n : ℤ, α = n
  · obtain ⟨n, rfl⟩ := hint
    obtain ⟨h1, h2⟩ := isCylinderAt_besselYInt n t ht
    have e : ∀ m : ℤ, besselY m t = besselYInt m t := fun m => besselY_int m ht
    have hev : besselY (n : ℝ) =ᶠ[𝓝 t] besselYInt n := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using besselY_int n hs
    rw [int_add_one, int_sub_one] at h1 h2 ⊢
    rw [e, e, e]
    refine ⟨h1, h2.congr_of_eventuallyEq hev⟩
  · push Not at hint
    have hp : ∀ m : ℤ, α + 1 ≠ m := fun m h => hint (m - 1) (by push_cast; linarith)
    have hm : ∀ m : ℤ, α - 1 ≠ m := fun m h => hint (m + 1) (by push_cast; linarith)
    obtain ⟨h1, h2⟩ := isCylinderAt_besselYNonInt hint t ht
    have hev : besselY α =ᶠ[𝓝 t] besselYNonInt α := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using besselY_of_not_int hint hs
    rw [besselY_of_not_int hint ht, besselY_of_not_int hp ht, besselY_of_not_int hm ht]
    exact ⟨h1, h2.congr_of_eventuallyEq hev⟩

/-- **The Wronskian** `J_{ν+1}(t)Y_ν(t) − J_ν(t)Y_{ν+1}(t) = 2/(πt)` at every order, `t > 0`. -/
theorem besselJ_succ_mul_besselY_sub (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    besselJ (ν + 1) t * besselY ν t - besselJ ν t * besselY (ν + 1) t = 2 / (π * t) := by
  by_cases hint : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hint
    set R : ℝ → ℝ := fun μ => (besselJ μ t * Real.cos (μ * π) - besselJ (-μ) t) / Real.sin (μ * π)
    have hR0 : Tendsto R (𝓝[≠] (n : ℝ)) (𝓝 (besselY n t)) := by
      rw [besselY_int n ht]; exact tendsto_besselY_int n ht
    have hshift : Tendsto (fun μ : ℝ => μ + 1) (𝓝[≠] (n : ℝ)) (𝓝[≠] ((n : ℝ) + 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.add continuous_const).tendsto (n : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun μ hμ h => hμ (by
          simp only [mem_singleton_iff] at h ⊢; linarith))
    have hR1 : Tendsto (fun μ => R (μ + 1)) (𝓝[≠] (n : ℝ)) (𝓝 (besselY ((n : ℝ) + 1) t)) := by
      have h1 := tendsto_besselY_int (n + 1) ht
      have e : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [e] at h1
      rw [show besselY ((n : ℝ) + 1) t = besselYInt ((n : ℝ) + 1) t by
        rw [← e]; exact besselY_int (n + 1) ht]
      exact h1.comp hshift
    have hJ : ∀ a : ℝ, Tendsto (fun μ => besselJ (μ + a) t) (𝓝[≠] (n : ℝ))
        (𝓝 (besselJ ((n : ℝ) + a) t)) := fun a =>
      ((continuousAt_besselJ_order ((n : ℝ) + a) ht).tendsto.comp
        ((continuous_id.add continuous_const).tendsto (n : ℝ))).mono_left nhdsWithin_le_nhds
    have hW := (((hJ 1).mul hR0).sub ((by simpa using hJ 0 : Tendsto (fun μ => besselJ μ t)
      (𝓝[≠] (n : ℝ)) (𝓝 (besselJ n t))).mul hR1))
    have hev : ∀ᶠ μ in 𝓝[≠] (n : ℝ), besselJ (μ + 1) t * R μ - besselJ μ t * R (μ + 1) =
        2 / (π * t) := by
      have hb1 : ∀ᶠ μ in 𝓝[≠] (n : ℝ), μ ∈ ball (n : ℝ) (1 / 2) :=
        nhdsWithin_le_nhds (ball_mem_nhds _ (by norm_num))
      have hball : ∀ᶠ μ in 𝓝[≠] (n : ℝ), μ ∈ ball (n : ℝ) (1 / 2) ∧ μ ≠ n :=
        hb1.and self_mem_nhdsWithin
      refine hball.mono fun μ ⟨hb, hne⟩ => ?_
      have hni : ∀ m : ℤ, μ ≠ m := fun m h => by
        subst h
        rw [mem_ball, Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hb
        have : |m - n| < 1 := by exact_mod_cast (hb.trans (by norm_num : (1 / 2 : ℝ) < 1))
        exact hne (by have := abs_lt.1 this; congr 1; omega)
      exact besselJ_succ_mul_besselYNonInt_sub hni ht
    have hconst : Tendsto (fun μ => besselJ (μ + 1) t * R μ - besselJ μ t * R (μ + 1))
        (𝓝[≠] (n : ℝ)) (𝓝 (2 / (π * t))) :=
      tendsto_const_nhds.congr' (hev.mono fun μ h => h.symm)
    exact tendsto_nhds_unique hW hconst
  · push Not at hint
    have hp : ∀ m : ℤ, ν + 1 ≠ m := fun m h => hint (m - 1) (by push_cast; linarith)
    rw [besselY_of_not_int hint ht, besselY_of_not_int hp ht]
    exact besselJ_succ_mul_besselYNonInt_sub hint ht

/-! ## The general solution -/

/-- **[PS12, p. 6]: the general solution** of `r a″ + (2k + m + 1) a′ + r a = 0` on `r > 0` is
`a(r) = r^{−k−m/2}(C₁J_{k+m/2}(r) + C₂Y_{k+m/2}(r))`. -/
theorem exists_eq_cylinderA₂_besselJ_besselY {k m : ℕ}
    {a : ℝ → ℝ} (ha : DifferentiableOn ℝ a (Ioi 0)) (ha' : DifferentiableOn ℝ (deriv a) (Ioi 0))
    (hode : ∀ r ∈ Ioi (0 : ℝ),
      r * deriv (deriv a) r + (2 * k + m + 1 : ℝ) * deriv a r + r * a r = 0) :
    ∃ C₁ C₂ : ℝ, ∀ r ∈ Ioi (0 : ℝ), a r = r ^ (-(k + m / 2 : ℝ)) *
      (C₁ * besselJ (k + m / 2) r + C₂ * besselY (k + m / 2) r) := by
  have hJ0 := isCylinderAt_besselJ_of_real (k + m / 2)
  have hJ1 := isCylinderAt_besselJ_of_real (k + m / 2 + 1)
  have hY0 := isCylinderAt_besselY (k + m / 2)
  have hY1 := isCylinderAt_besselY (k + m / 2 + 1)
  have sol : ∀ {Z : ℝ → ℝ → ℝ}, IsCylinderAt Z (k + m / 2) → IsCylinderAt Z (k + m / 2 + 1) →
      DifferentiableOn ℝ (cylinderA₂ k m Z) (Ioi 0) ∧
        DifferentiableOn ℝ (deriv (cylinderA₂ k m Z)) (Ioi 0) ∧
        (∀ r ∈ Ioi (0 : ℝ), deriv (cylinderA₂ k m Z) r = -(r * cylinderA₃ k m Z r)) := by
    intro Z hZ hZ'
    have hd : ∀ r ∈ Ioi (0 : ℝ), deriv (cylinderA₂ k m Z) r = -(r * cylinderA₃ k m Z r) :=
      fun r hr => (hasDerivAt_cylinderA₂ hZ hr).deriv
    refine ⟨fun r hr => (hasDerivAt_cylinderA₂ hZ hr).differentiableAt.differentiableWithinAt,
      fun r hr => ?_, hd⟩
    have h := (((hasDerivAt_id r).mul (hasDerivAt_cylinderA₃ hZ' hr)).neg).differentiableAt
    exact (h.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hr)
      fun s hs => hd s hs)).differentiableWithinAt
  obtain ⟨d₁, d₁', D₁⟩ := sol hJ0 hJ1
  obtain ⟨d₂, d₂', D₂⟩ := sol hY0 hY1
  obtain ⟨C₁, C₂, h⟩ := exists_eq_of_radialBessel (N := 2 * k + m + 1) d₁ d₁' d₂ d₂' ha ha'
    (fun r hr => besselEquation_cylinderA₂ hJ0 hJ1 hr)
    (fun r hr => besselEquation_cylinderA₂ hY0 hY1 hr) hode (fun r hr => by
      rw [D₁ r hr, D₂ r hr]
      have hr0 : (0 : ℝ) < r := hr
      have hW := besselJ_succ_mul_besselY_sub (k + m / 2) hr0
      simp only [cylinderA₂, cylinderA₃]
      have hp : r ^ (-(k + m / 2 : ℝ)) * r ^ (-(k + m / 2 : ℝ) - 1) * r ≠ 0 := by positivity
      intro h0
      have : r ^ (-(k + m / 2 : ℝ)) * r ^ (-(k + m / 2 : ℝ) - 1) * r *
          (besselJ ((k + m / 2 : ℝ) + 1) r * besselY (k + m / 2) r -
            besselJ (k + m / 2) r * besselY ((k + m / 2 : ℝ) + 1) r) = 0 := by
        linear_combination h0
      rw [hW] at this
      have : (2 : ℝ) / (π * r) ≠ 0 := by positivity
      exact this ((mul_eq_zero.1 ‹_›).resolve_left hp))
  exact ⟨C₁, C₂, fun r hr => by rw [h r hr]; simp only [cylinderA₂]; ring⟩

/-- `C₁J + C₂Y` satisfies the recurrence relations at every order. -/
theorem isCylinderAt_besselJ_besselY (α C₁ C₂ : ℝ) :
    IsCylinderAt (fun β s => C₁ * besselJ β s + C₂ * besselY β s) α :=
  (isCylinderAt_besselJ_of_real α).linearCombination (isCylinderAt_besselY α) C₁ C₂

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PolydiscCauchy
public import Mathlib.Data.Finsupp.Encodable

/-!
# Taylor coefficients on a polydisc

[BDS84, §8]: the analytic functionals of the survey act on germs of holomorphic functions of
several complex variables through their Taylor coefficients at the origin. For `f` complex
differentiable on the closed polydisc `D̄(0, r) = ∏ⱼ B̄(0, rⱼ)`, `rⱼ > 0`, with values in a
complex Banach space,

`c_α(f) = (2πi)^{−n} ∯_{T(0, r)} f(ξ)/ξ^{α + 1} dξ`   (`polydiscCoeff`),

and

* `torusIntegral_prod_zpow` — `∯_{T(0, r)} ∏ⱼ ξⱼ^{mⱼ} = (2πi)ⁿ` if every `mⱼ = −1`, else `0`;
* `norm_polydiscCoeff_le` — Cauchy's estimate `|c_α(f)| ≤ M/r^α`, `M` a bound of `f` on the torus;
* `hasSum_polydiscCoeff` — `f(z) = ∑_α z^α c_α(f)` on the open polydisc, from the Cauchy formula of
  `Calculus/PolydiscCauchy.lean` and the geometric series of its kernel;
* `polydiscCoeff_eq` — the coefficients do not depend on the polydisc;
* `germCoeff` — so they are coefficients of the germ of `f` at `0`, `germCoeff_eq`, additive and
  homogeneous, `δ_{αβ} v` on the monomial `ζ^β v` (`germCoeff_monomial_smul`).

`hasSum_finsupp_prod` is the product of finitely many absolutely convergent series, indexed by the
multi-indices `Fin n →₀ ℕ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Metric Real Filter Topology

namespace ClassicalAnalysis

/-! ### Products of series over multi-indices -/

/-- **A finite product of absolutely convergent series**, indexed by the multi-indices
`Fin n →₀ ℕ`: `∑_α ∏ⱼ fⱼ(αⱼ) = ∏ⱼ aⱼ`, absolutely. -/
theorem hasSum_finsupp_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {n : ℕ}
    {f : Fin n → ℕ → 𝕜} {a : Fin n → 𝕜} (hf : ∀ j, HasSum (f j) (a j))
    (hn : ∀ j, Summable fun k => ‖f j k‖) :
    Summable (fun α : Fin n →₀ ℕ => ‖∏ j, f j (α j)‖) ∧
      HasSum (fun α : Fin n →₀ ℕ => ∏ j, f j (α j)) (∏ j, a j) := by
  classical
  have hs : Summable fun k : Fin n → ℕ => ‖∏ i, f i (k i)‖ := by
    refine summable_of_sum_le (c := ∏ i, ∑' c, ‖f i c‖) (fun _ => norm_nonneg _) fun F => ?_
    have hF : F ⊆ Fintype.piFinset fun i => F.image fun k => k i := fun k hk =>
      Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hk
    calc ∑ k ∈ F, ‖∏ i, f i (k i)‖
        ≤ ∑ k ∈ Fintype.piFinset (fun i => F.image fun k => k i), ∏ i, ‖f i (k i)‖ := by
          simp_rw [norm_prod]
          exact Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => norm_nonneg _
      _ = ∏ i, ∑ c ∈ F.image (fun k => k i), ‖f i c‖ := by rw [Finset.prod_univ_sum]
      _ ≤ ∏ i, ∑' c, ‖f i c‖ := Finset.prod_le_prod₀
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          fun i _ => (hn i).sum_le_tsum _ fun _ _ => norm_nonneg _
  have h1 := (hs.of_norm.hasSum).comp (f := fun s : Fin n → Finset ℕ => Fintype.piFinset s)
    (tendsto_atTop_atTop.2 fun F => ⟨fun i => F.image fun k => k i, fun s hs k hk =>
      Fintype.mem_piFinset.2 fun i => hs i (Finset.mem_image_of_mem _ hk)⟩)
  have h2 : Tendsto (fun s : Fin n → Finset ℕ => ∏ i, ∑ c ∈ s i, f i c) atTop
      (𝓝 (∏ i, a i)) :=
    tendsto_finsetProd _ fun i _ => (hf i).comp
      (tendsto_atTop_atTop.2 fun F => ⟨fun _ => F, fun s hs => hs i⟩)
  simp_rw [Finset.prod_univ_sum] at h2
  have hpi : HasSum (fun k : Fin n → ℕ => ∏ i, f i (k i)) (∏ i, a i) := by
    rw [← tendsto_nhds_unique h1 h2]
    exact hs.of_norm.hasSum
  set e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
  refine ⟨(e.summable_iff.2 hs : _), ?_⟩
  exact (e.hasSum_iff (f := fun k : Fin n → ℕ => ∏ i, f i (k i))).2 hpi

/-- **A finite product of absolutely convergent series**, indexed by the multi-indices
`Fin n → ℕ`: `∑_κ ∏ⱼ fⱼ(κⱼ) = ∏ⱼ aⱼ`, absolutely. -/
theorem hasSum_fun_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {n : ℕ}
    {f : Fin n → ℕ → 𝕜} {a : Fin n → 𝕜} (hf : ∀ j, HasSum (f j) (a j))
    (hn : ∀ j, Summable fun k => ‖f j k‖) :
    Summable (fun κ : Fin n → ℕ => ‖∏ j, f j (κ j)‖) ∧
      HasSum (fun κ : Fin n → ℕ => ∏ j, f j (κ j)) (∏ j, a j) := by
  obtain ⟨h1, h2⟩ := hasSum_finsupp_prod hf hn
  exact ⟨(Finsupp.equivFunOnFinite.summable_iff
      (f := fun κ : Fin n → ℕ => ‖∏ j, f j (κ j)‖)).1 h1,
    (Finsupp.equivFunOnFinite.hasSum_iff (f := fun κ : Fin n → ℕ => ∏ j, f j (κ j))).1 h2⟩

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Torus integrals -/

/-- The monomial `ζ^α = ∏ⱼ ζⱼ^{αⱼ}`. -/
def cMonomial (α : Fin n →₀ ℕ) (ζ : Fin n → ℂ) : ℂ := ∏ j, ζ j ^ α j

theorem norm_cMonomial (α : Fin n →₀ ℕ) (ζ : Fin n → ℂ) :
    ‖cMonomial α ζ‖ = ∏ j, ‖ζ j‖ ^ α j := by
  simp [cMonomial, norm_prod, norm_pow]

theorem continuous_cMonomial (α : Fin n →₀ ℕ) : Continuous (cMonomial α) := by
  unfold cMonomial; fun_prop

theorem differentiable_cMonomial (α : Fin n →₀ ℕ) : Differentiable ℂ (cMonomial α) := by
  unfold cMonomial; fun_prop

theorem continuous_torusMap (c : Fin n → ℂ) (r : Fin n → ℝ) : Continuous (torusMap c r) := by
  unfold torusMap; fun_prop

theorem norm_torusMap_zero {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) (θ : Fin n → ℝ) (j : Fin n) :
    ‖torusMap 0 r θ j‖ = r j := by
  simp [torusMap, abs_of_nonneg (hr j)]

theorem torusMap_zero_ne_zero {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) (θ : Fin n → ℝ) (j : Fin n) :
    torusMap 0 r θ j ≠ 0 := fun h => by
  have := norm_torusMap_zero (fun j => (hr j).le) θ j
  rw [h, norm_zero] at this
  exact (hr j).ne this

omit [NormedSpace ℂ E] in
theorem torusIntegrable_of_continuous {f : (Fin n → ℂ) → E} {c : Fin n → ℂ} {r : Fin n → ℝ}
    (hf : Continuous fun θ => f (torusMap c r θ)) : TorusIntegrable f c r :=
  hf.integrableOn_Icc

omit [NormedSpace ℂ E] in
theorem torusIntegrable_of_continuousOn {f : (Fin n → ℂ) → E} {r : Fin n → ℝ}
    (hr : ∀ j, 0 ≤ r j) (hf : ContinuousOn f (closedPolydisc 0 r)) : TorusIntegrable f 0 r :=
  torusIntegrable_of_continuous (hf.comp_continuous (continuous_torusMap 0 r)
    (torusMap_mem_closedPolydisc 0 hr))

/-- A torus integral depends only on the values on the torus. -/
theorem torusIntegral_congr {f g : (Fin n → ℂ) → E} {c : Fin n → ℂ} {r : Fin n → ℝ}
    (h : ∀ θ, f (torusMap c r θ) = g (torusMap c r θ)) :
    (∯ ξ in T(c, r), f ξ) = ∯ ξ in T(c, r), g ξ := by
  simp only [torusIntegral, h]

theorem torusIntegral_smul_const [CompleteSpace E] (f : (Fin n → ℂ) → ℂ) (v : E)
    (c : Fin n → ℂ) (r : Fin n → ℝ) :
    (∯ ξ in T(c, r), f ξ • v) = (∯ ξ in T(c, r), f ξ) • v := by
  simp only [torusIntegral, smul_smul]
  rw [integral_smul_const]
  simp [smul_eq_mul]

/-- **Torus integrals of a series** with a summable uniform bound on the torus. -/
theorem hasSum_torusIntegral {ι : Type*} [Countable ι]
    {g : ι → (Fin n → ℂ) → E} {f : (Fin n → ℂ) → E} {c : Fin n → ℂ} {r : Fin n → ℝ} {b : ι → ℝ}
    (hg : ∀ i, Continuous fun θ => g i (torusMap c r θ)) (hb : ∀ i θ, ‖g i (torusMap c r θ)‖ ≤ b i)
    (hbs : Summable b) (hsum : ∀ θ, HasSum (fun i => g i (torusMap c r θ)) (f (torusMap c r θ))) :
    HasSum (fun i => ∯ ξ in T(c, r), g i ξ) (∯ ξ in T(c, r), f ξ) := by
  unfold torusIntegral
  have hjac : Continuous fun θ : Fin n → ℝ => (∏ i, (r i : ℂ) * exp (θ i * I) * I : ℂ) := by
    fun_prop
  refine hasSum_integral_of_dominated_convergence (fun i _ => (∏ j, |r j|) * b i)
    (fun i => ((hjac.smul (hg i)).aestronglyMeasurable)) (fun i => ?_) ?_ ?_ ?_
  · refine Eventually.of_forall fun θ => ?_
    rw [norm_smul]
    have : ‖(∏ j, (r j : ℂ) * exp (θ j * I) * I : ℂ)‖ = ∏ j, |r j| := by
      simp [norm_prod]
    rw [this]
    exact mul_le_mul_of_nonneg_left (hb i θ) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  · exact Eventually.of_forall fun _ => hbs.mul_left _
  · exact integrableOn_const (measure_Icc_lt_top).ne
  · exact Eventually.of_forall fun θ => (hsum θ).const_smul _

/-- **Orthogonality of the monomials on a torus**: `∯_{T(0, r)} ∏ⱼ ξⱼ^{mⱼ} = (2πi)ⁿ` if every
`mⱼ = −1`, and `0` otherwise. -/
theorem torusIntegral_prod_zpow {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) (m : Fin n → ℤ) :
    (∯ ξ in T(0, r), ∏ j, ξ j ^ m j) = if ∀ j, m j = -1 then (2 * π * I) ^ n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hint : TorusIntegrable (fun ξ : Fin (n + 1) → ℂ => ∏ j, ξ j ^ m j) 0 r := by
      refine torusIntegrable_of_continuous ?_
      refine continuous_finsetProd _ fun j _ => ?_
      exact ((continuous_apply j).comp (continuous_torusMap 0 r)).zpow₀ _
        fun θ => Or.inl (torusMap_zero_ne_zero hr θ j)
    rw [torusIntegral_succ hint]
    have hin : ∀ x : ℂ, (∯ y in T((0 : Fin (n + 1) → ℂ) ∘ Fin.succ, r ∘ Fin.succ),
        ∏ j, (Fin.cons x y : Fin (n + 1) → ℂ) j ^ m j) =
        (if ∀ j : Fin n, m j.succ = -1 then (2 * π * I) ^ n else 0) * x ^ m 0 := fun x => by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [torusIntegral_const_mul, mul_comm]
      have h0 : ((0 : Fin (n + 1) → ℂ) ∘ Fin.succ) = 0 := rfl
      rw [h0, ih (r := r ∘ Fin.succ) (fun j => hr _) (fun j => m j.succ)]
    simp only [Pi.zero_apply]
    rw [circleIntegral.integral_congr (hr 0).le fun x _ => hin x,
      circleIntegral.integral_const_mul]
    by_cases h0 : m 0 = -1
    · have hz : (∮ z in C(0, r 0), z ^ m 0) = 2 * π * I := by
        simp only [h0, zpow_neg_one]
        simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0)
          (mem_ball_self (hr 0))
      rw [hz]
      by_cases hs : ∀ j : Fin n, m j.succ = -1
      · have hall : ∀ j, m j = -1 := Fin.forall_fin_succ.2 ⟨h0, hs⟩
        rw [ite_eq_left hs, ite_eq_left hall, pow_succ]
      · have hall : ¬ ∀ j, m j = -1 := fun h => hs fun j => h j.succ
        rw [ite_eq_right hs, ite_eq_right hall, zero_mul]
    · have hz : (∮ z in C(0, r 0), z ^ m 0) = 0 := by
        simpa using circleIntegral.integral_sub_zpow_of_ne h0 0 0 (r 0)
      have hall : ¬ ∀ j, m j = -1 := fun h => h0 (h 0)
      rw [hz, mul_zero, ite_eq_right hall]

/-! ### The coefficients -/

/-- **The Taylor coefficients on a polydisc**:
`c_α(f) = (2πi)^{−n} ∯_{T(0, r)} (∏ⱼ ξⱼ^{αⱼ + 1})⁻¹ f(ξ) dξ`. -/
def polydiscCoeff (f : (Fin n → ℂ) → E) (r : Fin n → ℝ) (α : Fin n →₀ ℕ) : E :=
  ((2 * π * I) ^ n)⁻¹ • ∯ ξ in T(0, r), (∏ j, ξ j ^ (α j + 1))⁻¹ • f ξ

theorem two_pi_I_pow_ne_zero : (2 * π * I : ℂ) ^ n ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero)

/-- **Cauchy's estimate**: if `|f| ≤ M` on the torus `T(0, r)`, then `|c_α(f)| ≤ M/r^α`. -/
theorem norm_polydiscCoeff_le {f : (Fin n → ℂ) → E} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) {M : ℝ}
    (hM : ∀ θ, ‖f (torusMap 0 r θ)‖ ≤ M) (α : Fin n →₀ ℕ) :
    ‖polydiscCoeff f r α‖ ≤ M / ∏ j, r j ^ α j := by
  have hr0 : ∀ j, 0 ≤ r j := fun j => (hr j).le
  have hP : 0 < ∏ j, r j := Finset.prod_pos fun j _ => hr j
  have hPα : 0 < ∏ j, r j ^ α j := Finset.prod_pos fun j _ => pow_pos (hr j) _
  have hb : ∀ θ, ‖(∏ j, torusMap 0 r θ j ^ (α j + 1))⁻¹ • f (torusMap 0 r θ)‖ ≤
      (∏ j, r j ^ (α j + 1))⁻¹ * M := by
    intro θ
    rw [norm_smul, norm_inv, norm_prod]
    simp_rw [norm_pow, norm_torusMap_zero hr0]
    exact mul_le_mul_of_nonneg_left (hM θ) (inv_nonneg.2 (Finset.prod_nonneg fun j _ =>
      pow_nonneg (hr0 j) _))
  have hI := norm_torusIntegral_le_of_norm_le_const
    (f := fun ξ => (∏ j, ξ j ^ (α j + 1))⁻¹ • f ξ) hb
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  have hsplit : ∏ j, r j ^ (α j + 1) = (∏ j, r j ^ α j) * ∏ j, r j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => pow_succ _ _
  have habs : ∏ j, |r j| = ∏ j, r j := Finset.prod_congr rfl fun j _ => abs_of_pos (hr j)
  rw [polydiscCoeff, norm_smul, norm_inv, norm_pow, h2π]
  calc ((2 * π) ^ n)⁻¹ * ‖∯ ξ in T(0, r), (∏ j, ξ j ^ (α j + 1))⁻¹ • f ξ‖
      ≤ ((2 * π) ^ n)⁻¹ * (((2 * π) ^ n * ∏ j, |r j|) * ((∏ j, r j ^ (α j + 1))⁻¹ * M)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = M / ∏ j, r j ^ α j := by
        rw [habs, hsplit]
        have h2 : (2 * π) ^ n ≠ 0 := pow_ne_zero _ (by positivity)
        field_simp

/-- **The geometric series of the Cauchy kernel**: for `|zⱼ| < |ξⱼ|`,
`∏ⱼ (ξⱼ − zⱼ)⁻¹ = ∑_α z^α ∏ⱼ ξⱼ^{−αⱼ − 1}`. -/
theorem hasSum_cauchyKernel {z ξ : Fin n → ℂ} (h : ∀ j, ‖z j‖ < ‖ξ j‖) :
    HasSum (fun α : Fin n →₀ ℕ => cMonomial α z * (∏ j, ξ j ^ (α j + 1))⁻¹)
      (∏ j, (ξ j - z j))⁻¹ := by
  have hξ : ∀ j, ξ j ≠ 0 := fun j hj => by
    have := h j; rw [hj, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have hq : ∀ j, ‖z j / ξ j‖ < 1 := fun j => by
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hξ j))]; exact h j
  have hf : ∀ j, HasSum (fun k : ℕ => z j ^ k * (ξ j ^ (k + 1))⁻¹) (ξ j - z j)⁻¹ := fun j => by
    have hg := (hasSum_geometric_of_norm_lt_one (hq j)).mul_left (ξ j)⁻¹
    have hne : ξ j - z j ≠ 0 := fun h0 => by
      have := h j; rw [sub_eq_zero.1 h0] at this; exact lt_irrefl _ this
    convert hg using 1
    · funext k; rw [div_pow, pow_succ]; field_simp
    · rw [← mul_inv, mul_one_sub, mul_div_cancel₀ _ (hξ j)]
  have hn : ∀ j, Summable fun k : ℕ => ‖z j ^ k * (ξ j ^ (k + 1))⁻¹‖ := fun j => by
    have := (summable_geometric_of_lt_one (norm_nonneg _) (hq j)).mul_left ‖ξ j‖⁻¹
    refine this.congr fun k => ?_
    rw [norm_mul, norm_inv, norm_pow, norm_pow, norm_div, div_pow, pow_succ]
    field_simp
  have := (hasSum_finsupp_prod hf hn).2
  rw [← Finset.prod_inv_distrib]
  convert this using 2 with α
  rw [cMonomial, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

variable [CompleteSpace E]

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem continuousOn_closedPolydisc_bound {f : (Fin n → ℂ) → E} {r : Fin n → ℝ}
    (hf : ContinuousOn f (closedPolydisc 0 r)) : ∃ M, ∀ ξ ∈ closedPolydisc 0 r, ‖f ξ‖ ≤ M :=
  (isCompact_univ_pi fun _ => isCompact_closedBall _ _).exists_bound_of_continuousOn hf

/-- **The Taylor expansion on a polydisc**: for `f` complex differentiable on `D̄(0, r)` and `z` in
the open polydisc, `f(z) = ∑_α z^α c_α(f)`. -/
theorem hasSum_polydiscCoeff {f : (Fin n → ℂ) → E} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hf : DifferentiableOn ℂ f (closedPolydisc 0 r)) {z : Fin n → ℂ}
    (hz : z ∈ openPolydisc 0 r) :
    HasSum (fun α => cMonomial α z • polydiscCoeff f r α) (f z) := by
  have hr0 : ∀ j, 0 ≤ r j := fun j => (hr j).le
  obtain ⟨M, hM⟩ := continuousOn_closedPolydisc_bound hf.continuousOn
  have hzj : ∀ j, ‖z j‖ < r j := fun j => by simpa using hz j (mem_univ j)
  have hzξ : ∀ θ j, ‖z j‖ < ‖torusMap 0 r θ j‖ := fun θ j => by
    rw [norm_torusMap_zero hr0]; exact hzj j
  set g : (Fin n →₀ ℕ) → (Fin n → ℂ) → E :=
    fun α ξ => (cMonomial α z * (∏ j, ξ j ^ (α j + 1))⁻¹) • f ξ
  have hcont : ∀ α, Continuous fun θ => g α (torusMap 0 r θ) := fun α => by
    refine Continuous.smul ?_ (hf.continuousOn.comp_continuous (continuous_torusMap 0 r)
      (torusMap_mem_closedPolydisc 0 hr0))
    refine continuous_const.mul (Continuous.inv₀ ?_ fun θ => ?_)
    · exact continuous_finsetProd _ fun j _ =>
        ((continuous_apply j).comp (continuous_torusMap 0 r)).pow _
    · exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (torusMap_zero_ne_zero hr θ j)
  set b : (Fin n →₀ ℕ) → ℝ := fun α => ‖cMonomial α z‖ * (∏ j, r j ^ (α j + 1))⁻¹ * M
  have hb : ∀ α θ, ‖g α (torusMap 0 r θ)‖ ≤ b α := fun α θ => by
    simp only [g, b, norm_smul, norm_mul, norm_inv, norm_prod, norm_pow, norm_torusMap_zero hr0]
    exact mul_le_mul_of_nonneg_left (hM _ (torusMap_mem_closedPolydisc 0 hr0 θ))
      (mul_nonneg (norm_nonneg _)
        (inv_nonneg.2 (Finset.prod_nonneg fun j _ => pow_nonneg (hr0 j) _)))
  have hbs : Summable b := by
    have hgeo : ∀ j, HasSum (fun k : ℕ => (‖z j‖ / r j) ^ k) (1 - ‖z j‖ / r j)⁻¹ := fun j =>
      hasSum_geometric_of_lt_one (div_nonneg (norm_nonneg _) (hr0 j))
        ((div_lt_one (hr j)).2 (hzj j))
    have hn : ∀ j, Summable fun k : ℕ => ‖(‖z j‖ / r j) ^ k‖ := fun j =>
      (hgeo j).summable.congr fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (hr0 j)) _)]
    have hs := ((hasSum_finsupp_prod hgeo hn).2.summable).mul_right ((∏ j, r j)⁻¹ * M)
    refine hs.congr fun α => ?_
    simp only [b, norm_cMonomial, div_pow, Finset.prod_div_distrib, pow_succ,
      Finset.prod_mul_distrib, mul_inv]
    ring
  have hsum : ∀ θ, HasSum (fun α => g α (torusMap 0 r θ))
      ((∏ j, (torusMap 0 r θ j - z j))⁻¹ • f (torusMap 0 r θ)) := fun θ =>
    (hasSum_cauchyKernel (hzξ θ)).smul_const _
  have hI := (hasSum_torusIntegral (f := fun ξ => (∏ j, (ξ j - z j))⁻¹ • f ξ)
    hcont hb hbs hsum).const_smul ((2 * π * I : ℂ) ^ n)⁻¹
  rw [← eq_inv_smul_torusIntegral hr hf hz] at hI
  · convert hI using 2 with α
    rw [polydiscCoeff, smul_comm, ← torusIntegral_smul]
    congr 1
    refine torusIntegral_congr fun θ => ?_
    simp only [g, smul_smul]

/-- **The coefficients of a smaller polydisc** are those of the larger one. -/
theorem polydiscCoeff_eq_of_lt {f : (Fin n → ℂ) → E} {r r₀ : Fin n → ℝ} (hr₀ : ∀ j, 0 < r₀ j)
    (hlt : ∀ j, r₀ j < r j) (hf : DifferentiableOn ℂ f (closedPolydisc 0 r))
    (α : Fin n →₀ ℕ) : polydiscCoeff f r₀ α = polydiscCoeff f r α := by
  have hr : ∀ j, 0 < r j := fun j => (hr₀ j).trans (hlt j)
  have hr0 : ∀ j, 0 ≤ r j := fun j => (hr j).le
  have hr₀0 : ∀ j, 0 ≤ r₀ j := fun j => (hr₀ j).le
  obtain ⟨M, hM⟩ := continuousOn_closedPolydisc_bound hf.continuousOn
  have hmem : ∀ θ, torusMap 0 r₀ θ ∈ openPolydisc 0 r := fun θ j _ => by
    show torusMap 0 r₀ θ j ∈ ball (0 : ℂ) (r j)
    rw [mem_ball_zero_iff, norm_torusMap_zero hr₀0]; exact hlt j
  have hcoef : ∀ β, ‖polydiscCoeff f r β‖ ≤ M / ∏ j, r j ^ β j := fun β =>
    norm_polydiscCoeff_le hr (fun θ => hM _ (torusMap_mem_closedPolydisc 0 hr0 θ)) β
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0 : Fin n → ℂ) (fun j _ => by simp [(hr j).le]))
  set g : (Fin n →₀ ℕ) → (Fin n → ℂ) → E :=
    fun β ξ => ((∏ j, ξ j ^ (α j + 1))⁻¹ * cMonomial β ξ) • polydiscCoeff f r β
  have hcont : ∀ β, Continuous fun θ => g β (torusMap 0 r₀ θ) := fun β => by
    refine Continuous.smul (Continuous.mul (Continuous.inv₀ ?_ fun θ => ?_)
      ((continuous_cMonomial β).comp (continuous_torusMap 0 r₀))) continuous_const
    · exact continuous_finsetProd _ fun j _ =>
        ((continuous_apply j).comp (continuous_torusMap 0 r₀)).pow _
    · exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (torusMap_zero_ne_zero hr₀ θ j)
  set b : (Fin n →₀ ℕ) → ℝ := fun β =>
    (∏ j, r₀ j ^ (α j + 1))⁻¹ * (M * ∏ j, (r₀ j / r j) ^ β j)
  have hb : ∀ β θ, ‖g β (torusMap 0 r₀ θ)‖ ≤ b β := fun β θ => by
    simp only [g, b, norm_smul, norm_mul, norm_inv, norm_prod, norm_pow, norm_cMonomial,
      norm_torusMap_zero hr₀0]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.2 (Finset.prod_nonneg fun j _ => pow_nonneg (hr₀0 j) _))
    calc (∏ j, r₀ j ^ β j) * ‖polydiscCoeff f r β‖
        ≤ (∏ j, r₀ j ^ β j) * (M / ∏ j, r j ^ β j) :=
          mul_le_mul_of_nonneg_left (hcoef β) (Finset.prod_nonneg fun j _ => pow_nonneg (hr₀0 j) _)
      _ = M * ∏ j, (r₀ j / r j) ^ β j := by
          rw [Finset.prod_congr rfl fun j _ => div_pow (r₀ j) (r j) (β j),
            Finset.prod_div_distrib]
          ring
  have hbs : Summable b := by
    have hgeo : ∀ j, HasSum (fun k : ℕ => (r₀ j / r j) ^ k) (1 - r₀ j / r j)⁻¹ := fun j =>
      hasSum_geometric_of_lt_one (div_nonneg (hr₀0 j) (hr0 j)) ((div_lt_one (hr j)).2 (hlt j))
    have hn : ∀ j, Summable fun k : ℕ => ‖(r₀ j / r j) ^ k‖ := fun j =>
      (hgeo j).summable.congr fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (div_nonneg (hr₀0 j) (hr0 j)) _)]
    exact ((hasSum_finsupp_prod hgeo hn).2.summable.mul_left M).mul_left _
  have hsum : ∀ θ, HasSum (fun β => g β (torusMap 0 r₀ θ))
      ((∏ j, torusMap 0 r₀ θ j ^ (α j + 1))⁻¹ • f (torusMap 0 r₀ θ)) := fun θ => by
    have := (hasSum_polydiscCoeff hr hf (hmem θ)).const_smul
      (∏ j, torusMap 0 r₀ θ j ^ (α j + 1))⁻¹
    simpa only [g, smul_smul] using this
  have hI := hasSum_torusIntegral
    (f := fun ξ => (∏ j, ξ j ^ (α j + 1))⁻¹ • f ξ) hcont hb hbs hsum
  -- each term is `δ_{αβ} (2πi)ⁿ c_β`
  have hterm : ∀ β, (∯ ξ in T(0, r₀), g β ξ) =
      if β = α then (2 * π * I) ^ n • polydiscCoeff f r α else 0 := fun β => by
    simp only [g]
    rw [torusIntegral_smul_const]
    have hcongr : (∯ ξ in T(0, r₀), (∏ j, ξ j ^ (α j + 1))⁻¹ * cMonomial β ξ) =
        ∯ ξ in T(0, r₀), ∏ j, ξ j ^ ((β j : ℤ) - α j - 1) := by
      refine torusIntegral_congr fun θ => ?_
      rw [cMonomial, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne := torusMap_zero_ne_zero hr₀ θ j
      rw [show ((β j : ℤ) - α j - 1) = (β j : ℤ) - ((α j + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_sub₀ hne, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]
    rw [hcongr, torusIntegral_prod_zpow hr₀]
    by_cases hβ : β = α
    · subst hβ; simp
    · have : ¬ ∀ j, ((β j : ℤ) - α j - 1) = -1 := fun h => hβ (Finsupp.ext fun j => by
        have := h j; omega)
      rw [ite_eq_right this, ite_eq_right hβ, zero_smul]
  simp_rw [hterm] at hI
  have hval := hI.unique (hasSum_ite_eq α _)
  rw [polydiscCoeff, hval, smul_smul, inv_mul_cancel₀ two_pi_I_pow_ne_zero, one_smul]

/-- **The coefficients do not depend on the polydisc.** -/
theorem polydiscCoeff_eq {f : (Fin n → ℂ) → E} {r r' : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hr' : ∀ j, 0 < r' j) (hf : DifferentiableOn ℂ f (closedPolydisc 0 r))
    (hf' : DifferentiableOn ℂ f (closedPolydisc 0 r')) (α : Fin n →₀ ℕ) :
    polydiscCoeff f r α = polydiscCoeff f r' α := by
  set r₀ : Fin n → ℝ := fun j => min (r j) (r' j) / 2
  have h0 : ∀ j, 0 < r₀ j := fun j => by have := lt_min (hr j) (hr' j); positivity
  rw [← polydiscCoeff_eq_of_lt h0 (fun j => by
      have := lt_min (hr j) (hr' j); have := min_le_left (r j) (r' j); simp only [r₀]; linarith)
      hf,
    ← polydiscCoeff_eq_of_lt h0 (fun j => by
      have := lt_min (hr j) (hr' j); have := min_le_right (r j) (r' j); simp only [r₀]; linarith)
      hf']

open scoped Classical in
/-- **The Taylor coefficients of the germ of `f` at `0`**: `c_α(f)` on any polydisc where `f` is
complex differentiable (`germCoeff_eq`), `0` if there is none. -/
def germCoeff (f : (Fin n → ℂ) → E) (α : Fin n →₀ ℕ) : E :=
  if h : ∃ ρ : ℝ, 0 < ρ ∧ DifferentiableOn ℂ f (closedPolydisc 0 fun _ => ρ) then
    polydiscCoeff f (fun _ => h.choose) α
  else 0

theorem closedPolydisc_mono {r r' : Fin n → ℝ} (h : ∀ j, r j ≤ r' j) :
    closedPolydisc (0 : Fin n → ℂ) r ⊆ closedPolydisc 0 r' :=
  fun _ hz j _ => closedBall_subset_closedBall (h j) (hz j (mem_univ j))

theorem germCoeff_eq {f : (Fin n → ℂ) → E} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hf : DifferentiableOn ℂ f (closedPolydisc 0 r)) (α : Fin n →₀ ℕ) :
    germCoeff f α = polydiscCoeff f r α := by
  set ρ : ℝ := (∑ j, (r j)⁻¹ + 1)⁻¹
  have hS : 0 ≤ ∑ j, (r j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.2 (hr j)).le
  have hρ : 0 < ρ := inv_pos.2 (by linarith)
  have hρr : ∀ j, ρ ≤ r j := fun j => by
    have h1 : (r j)⁻¹ ≤ ∑ j, (r j)⁻¹ + 1 := by
      have := Finset.single_le_sum (fun i _ => (inv_pos.2 (hr i)).le) (Finset.mem_univ j)
      linarith
    calc ρ ≤ ((r j)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 (hr j)) h1
      _ = r j := inv_inv _
  have hex : ∃ ρ : ℝ, 0 < ρ ∧ DifferentiableOn ℂ f (closedPolydisc 0 fun _ => ρ) :=
    ⟨ρ, hρ, hf.mono (closedPolydisc_mono hρr)⟩
  rw [germCoeff, dite_eq_left hex]
  exact polydiscCoeff_eq (fun _ => hex.choose_spec.1) hr hex.choose_spec.2 hf α

/-- **The Taylor expansion of a germ**: `f(z) = ∑_α z^α c_α(f)` on the open polydisc. -/
theorem hasSum_germCoeff {f : (Fin n → ℂ) → E} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hf : DifferentiableOn ℂ f (closedPolydisc 0 r)) {z : Fin n → ℂ}
    (hz : z ∈ openPolydisc 0 r) : HasSum (fun α => cMonomial α z • germCoeff f α) (f z) := by
  simpa only [germCoeff_eq hr hf] using hasSum_polydiscCoeff hr hf hz

/-- **Cauchy's estimate for a germ**: `|c_α(f)| ≤ M/r^α` if `|f| ≤ M` on `D̄(0, r)`. -/
theorem norm_germCoeff_le {f : (Fin n → ℂ) → E} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hf : DifferentiableOn ℂ f (closedPolydisc 0 r)) {M : ℝ}
    (hM : ∀ ξ ∈ closedPolydisc 0 r, ‖f ξ‖ ≤ M) (α : Fin n →₀ ℕ) :
    ‖germCoeff f α‖ ≤ M / ∏ j, r j ^ α j := by
  rw [germCoeff_eq hr hf]
  exact norm_polydiscCoeff_le hr (fun θ => hM _ (torusMap_mem_closedPolydisc 0
    (fun j => (hr j).le) θ)) α

theorem germCoeff_add {f g : (Fin n → ℂ) → E} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hf : DifferentiableOn ℂ f (closedPolydisc 0 r))
    (hg : DifferentiableOn ℂ g (closedPolydisc 0 r)) (α : Fin n →₀ ℕ) :
    germCoeff (f + g) α = germCoeff f α + germCoeff g α := by
  have hr0 : ∀ j, 0 ≤ r j := fun j => (hr j).le
  have hint : ∀ h : (Fin n → ℂ) → E, DifferentiableOn ℂ h (closedPolydisc 0 r) →
      TorusIntegrable (fun ξ => (∏ j, ξ j ^ (α j + 1))⁻¹ • h ξ) 0 r := fun h hh =>
    torusIntegrable_of_continuous (Continuous.smul (Continuous.inv₀
      (continuous_finsetProd _ fun j _ =>
        ((continuous_apply j).comp (continuous_torusMap 0 r)).pow _)
      fun θ => Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _
        (torusMap_zero_ne_zero hr θ j))
      (hh.continuousOn.comp_continuous (continuous_torusMap 0 r)
        (torusMap_mem_closedPolydisc 0 hr0)))
  rw [germCoeff_eq hr (hf.add hg), germCoeff_eq hr hf, germCoeff_eq hr hg, polydiscCoeff,
    polydiscCoeff, polydiscCoeff, ← smul_add, ← torusIntegral_add (hint f hf) (hint g hg)]
  simp only [Pi.add_apply, smul_add]

theorem germCoeff_smul {f : (Fin n → ℂ) → E} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hf : DifferentiableOn ℂ f (closedPolydisc 0 r)) (c : ℂ) (α : Fin n →₀ ℕ) :
    germCoeff (c • f) α = c • germCoeff f α := by
  rw [germCoeff_eq hr (hf.const_smul c), germCoeff_eq hr hf, polydiscCoeff, polydiscCoeff]
  have h : ∀ ξ, (∏ j, ξ j ^ (α j + 1))⁻¹ • (c • f) ξ = c • ((∏ j, ξ j ^ (α j + 1))⁻¹ • f ξ) :=
    fun ξ => by rw [Pi.smul_apply, smul_comm]
  simp_rw [h]
  rw [torusIntegral_smul, smul_comm]

/-- **The coefficients of a monomial**: `c_α(ζ^β v) = δ_{αβ} v`. -/
theorem germCoeff_monomial_smul (β : Fin n →₀ ℕ) (v : E) (α : Fin n →₀ ℕ) :
    germCoeff (fun ζ => cMonomial β ζ • v) α = if α = β then v else 0 := by
  have h1 : ∀ j : Fin n, (0 : ℝ) < 1 := fun _ => one_pos
  rw [germCoeff_eq h1 (((differentiable_cMonomial β).smul_const v).differentiableOn),
    polydiscCoeff]
  have hcongr : (∯ ξ in T(0, fun _ => (1 : ℝ)), (∏ j, ξ j ^ (α j + 1))⁻¹ • (cMonomial β ξ • v)) =
      (∯ ξ in T(0, fun _ => (1 : ℝ)), ∏ j, ξ j ^ ((β j : ℤ) - α j - 1)) • v := by
    rw [← torusIntegral_smul_const]
    refine torusIntegral_congr fun θ => ?_
    rw [smul_smul, cMonomial, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hne := torusMap_zero_ne_zero h1 θ j
    rw [show ((β j : ℤ) - α j - 1) = (β j : ℤ) - ((α j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ hne, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]
  rw [hcongr, torusIntegral_prod_zpow h1]
  by_cases hβ : α = β
  · subst hβ; simp [smul_smul]
  · have : ¬ ∀ j, ((β j : ℤ) - α j - 1) = -1 := fun h => hβ (Finsupp.ext fun j => by
      have := h j; omega)
    rw [ite_eq_right this, ite_eq_right hβ, zero_smul, smul_zero]

end ClassicalAnalysis

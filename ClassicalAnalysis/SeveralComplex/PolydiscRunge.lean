/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.Hartogs
public import ClassicalAnalysis.Calculus.PolydiscTaylor
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Holomorphic functions of several variables: smoothness, limits, Runge on polydiscs

Stage S2b of the `∂̄`-problem (plan item 82), the analytic facts that the exhaustion in degree
`q = 1` needs (Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2
and the polynomial approximation of the proof of Theorem 2.3.3). Holomorphic
means `DifferentiableOn ℂ`; mathlib proves the first two facts for functions of one variable only.

* `norm_fderiv_le_of_closedBall` — **Cauchy's estimate** `‖Df(z)‖ ≤ M/r`, `|f| ≤ M` on `B̄(z, r)`,
  on complex lines through `z`;
* `differentiableOn_of_tendstoLocallyUniformlyOn` — **a locally uniform limit of holomorphic
  functions is holomorphic**: Cauchy's estimate makes the derivatives uniformly Cauchy near each
  point, and mathlib's theorem on limits of derivatives applies; `differentiableOn_tsum` is the
  series form (the Weierstrass test);
* `differentiableOn_fderiv_apply` — `z ↦ Df(z)v` is holomorphic, the locally uniform limit of the
  difference quotients (by the mean value inequality and the uniform continuity of `Df`);
  `differentiableOn_fderiv` — so is `Df` on `ℂⁿ`;
* `contDiffOn_of_differentiableOn_infty` — **a holomorphic function on an open set of `ℂⁿ` is
  `C^∞`** (complex, hence real: `contDiffOn_real_of_differentiableOn`), all its iterated
  derivatives being holomorphic;
* `exists_sum_cMonomial_approx` — **Runge approximation on polydiscs**: a function holomorphic on
  the polydisc `∏ⱼ B(cⱼ, Rⱼ)` is uniformly within `ε` of a polynomial on `∏ⱼ B̄(cⱼ, ρⱼ)`,
  `ρⱼ < Rⱼ`, a partial sum of its Taylor series (`hasSum_polydiscCoeff`, `norm_polydiscCoeff_le`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set
open scoped ContDiff

namespace ClassicalAnalysis.SeveralComplex

section Limits

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

omit [NormedSpace ℂ E] in
theorem exists_closedBall_two_mul_subset {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ r > 0, closedBall x (2 * r) ⊆ U := by
  obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  exact ⟨ε / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩

/-- **Cauchy's estimate for the derivative**: if `f` is holomorphic near `B̄(z, r)` and `|f| ≤ M`
there, then `‖Df(z)‖ ≤ M/r`. -/
theorem norm_fderiv_le_of_closedBall {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z : E} {r M : ℝ} (hr : 0 < r) (hzU : closedBall z r ⊆ U)
    (hM : ∀ y ∈ closedBall z r, ‖f y‖ ≤ M) : ‖fderiv ℂ f z‖ ≤ M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM0 hr.le) fun v hv => ?_
  have hmem : ∀ t : ℂ, ‖t‖ ≤ r → z + t • v ∈ closedBall z r := fun t ht => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one]; exact ht
  have hline : ∀ t : ℂ, ‖t‖ ≤ r →
      HasDerivAt (fun t : ℂ => f (z + t • v)) (fderiv ℂ f (z + t • v) v) t := by
    intro t ht
    have hd := (hf.differentiableAt (hU.mem_nhds (hzU (hmem t ht)))).hasFDerivAt
    have hℓ : HasDerivAt (fun t : ℂ => z + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    exact hd.comp_hasDerivAt t hℓ
  have hdiff : DiffContOnCl ℂ (fun t : ℂ => f (z + t • v)) (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl fun t ht => ?_
    rw [closure_ball 0 hr.ne', mem_closedBall, dist_zero_right] at ht
    exact (hline t ht).differentiableAt.differentiableWithinAt
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff fun t ht => by
    rw [mem_sphere, dist_zero_right] at ht
    exact hM _ (hmem t ht.le)
  rwa [(hline 0 (by simp [hr.le])).deriv, zero_smul, add_zero] at hb

variable [CompleteSpace F]

/-- **A locally uniform limit of holomorphic functions is holomorphic**, on an open set of a
proper complex normed space. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn [ProperSpace E] {f : ℕ → E → F}
    {g : E → F} {U : Set E} (hU : IsOpen U) (hf : ∀ k, DifferentiableOn ℂ (f k) U)
    (hfg : TendstoLocallyUniformlyOn f g atTop U) : DifferentiableOn ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := exists_closedBall_two_mul_subset hU hx
  have hK := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hfg _ hrU
    (isCompact_closedBall x (2 * r))
  have hbU : ball x r ⊆ U := fun z hz =>
    hrU (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
  have hcauchy : UniformCauchySeqOn (fun k => fderiv ℂ (f k)) atTop (ball x r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hK.uniformCauchySeqOn (ε * r / 2)
      (by positivity)
    refine ⟨N, fun k hk l hl z hz => ?_⟩
    have hzr : closedBall z r ⊆ closedBall x (2 * r) :=
      closedBall_subset_closedBall' (by rw [mem_ball] at hz; linarith)
    have hd := norm_fderiv_le_of_closedBall hU ((hf k).sub (hf l)) hr (hzr.trans hrU)
      (M := ε * r / 2) fun y hy => by
        have := hN k hk l hl y (hzr hy); rw [dist_eq_norm] at this; exact this.le
    rw [dist_eq_norm, ← fderiv_sub ((hf k).differentiableAt (hU.mem_nhds (hbU hz)))
      ((hf l).differentiableAt (hU.mem_nhds (hbU hz)))]
    have he : ε * r / 2 / r = ε / 2 := by field_simp
    linarith
  have hlim : ∀ z ∈ ball x r, ∃ L, Tendsto (fun k => fderiv ℂ (f k) z) atTop (𝓝 L) :=
    fun z hz => cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hz)
  choose! g' hg' using hlim
  have hd := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
    (hcauchy.tendstoUniformlyOn_of_tendsto hg')
    (fun k z hz => ((hf k).differentiableAt (hU.mem_nhds (hbU hz))).hasFDerivAt)
    (fun z hz => hfg.tendsto_at (hbU hz)) (mem_ball_self hr)
  exact hd.differentiableAt.differentiableWithinAt

/-- **The Weierstrass test**: a series of holomorphic functions dominated by a summable series is
holomorphic. -/
theorem differentiableOn_tsum [ProperSpace E] {f : ℕ → E → F} {u : ℕ → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ k, DifferentiableOn ℂ (f k) U) (hu : Summable u)
    (hfu : ∀ k, ∀ z ∈ U, ‖f k z‖ ≤ u k) : DifferentiableOn ℂ (fun z => ∑' k, f k z) U :=
  differentiableOn_of_tendstoLocallyUniformlyOn (f := fun N z => ∑ k ∈ Finset.range N, f k z) hU
    (fun _ => DifferentiableOn.fun_sum fun k _ => hf k)
    (tendstoUniformlyOn_tsum_nat hu hfu).tendstoLocallyUniformlyOn

/-- **The directional derivative `z ↦ Df(z)v` of a holomorphic function is holomorphic**: it is the
locally uniform limit of the difference quotients `h⁻¹(f(z + hv) − f(z))`, `h → 0`. -/
theorem differentiableOn_fderiv_apply [ProperSpace E] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (v : E) : DifferentiableOn ℂ (fun z => fderiv ℂ f z v) U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := exists_closedBall_two_mul_subset hU hx
  set ρ : ℝ := r / (‖v‖ + 1)
  have hρ : 0 < ρ := by positivity
  have hρv : ρ * ‖v‖ ≤ r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  set h : ℕ → ℂ := fun k => ((ρ / (k + 1) : ℝ) : ℂ)
  have hhn : ∀ k : ℕ, ‖h k‖ = ρ / (k + 1) := fun k => by
    simp only [h, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hh0 : ∀ k, h k ≠ 0 := fun k hk => by
    have := hhn k; rw [hk, norm_zero] at this
    exact (ne_of_lt (by positivity : 0 < ρ / ((k : ℝ) + 1))) this
  have hhle : ∀ k : ℕ, ‖h k‖ * ‖v‖ ≤ r := fun k => by
    rw [hhn]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) hρv
    exact div_le_self hρ.le (by linarith [k.cast_nonneg (α := ℝ)])
  have hbr : ∀ z ∈ ball x r, closedBall z r ⊆ closedBall x (2 * r) := fun z hz =>
    closedBall_subset_closedBall' (by rw [mem_ball] at hz; linarith)
  have hstep : ∀ k, ∀ z ∈ ball x r, z + h k • v ∈ closedBall z r := fun k z _ => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]; exact hhle k
  have hbU : ball x r ⊆ U := fun z hz =>
    hrU (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
  set q : ℕ → E → F := fun k z => (h k)⁻¹ • (f (z + h k • v) - f z)
  have hq : ∀ k, DifferentiableOn ℂ (q k) (ball x r) := fun k z hz => by
    have h1 : DifferentiableAt ℂ (fun z => f (z + h k • v)) z :=
      (hf.differentiableAt (hU.mem_nhds (hrU (hbr z hz (hstep k z hz))))).comp z
        (differentiableAt_id.add_const _)
    exact ((h1.sub (hf.differentiableAt (hU.mem_nhds (hbU hz)))).const_smul _).differentiableWithinAt
  have huc := (isCompact_closedBall x (2 * r)).uniformContinuousOn_of_continuous
    ((continuousOn_fderiv_of_differentiableOn hU hf).mono hrU)
  have hconv : TendstoUniformlyOn q (fun z => fderiv ℂ f z v) atTop (ball x r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set C := ε / (2 * (‖v‖ + 1))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc C (by positivity)
    have ht : Tendsto (fun k : ℕ => ‖h k‖ * ‖v‖) atTop (𝓝 0) := by
      simp_rw [hhn]
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ).mul_const ‖v‖
      simpa [div_eq_mul_inv] using this
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with k hk z hz
    have hzc : z ∈ closedBall x (2 * r) := hbr z hz (mem_closedBall_self hr.le)
    set s := closedBall z (‖h k‖ * ‖v‖)
    have hsU : s ⊆ closedBall x (2 * r) :=
      (closedBall_subset_closedBall (hhle k)).trans (hbr z hz)
    have hbound : ∀ y ∈ s, ‖fderiv ℂ f y - fderiv ℂ f z‖ ≤ C := fun y hy => by
      have := hδ' y (hsU hy) z hzc (lt_of_le_of_lt (mem_closedBall.1 hy) hk)
      rw [dist_eq_norm] at this; exact this.le
    have hmv := (convex_closedBall z _).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy => hf.differentiableAt (hU.mem_nhds (hrU (hsU hy)))) hbound
      (mem_closedBall_self (by positivity)) (y := z + h k • v)
      (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul])
    rw [add_sub_cancel_left] at hmv
    have heq : fderiv ℂ f z v - q k z =
        -((h k)⁻¹ • (f (z + h k • v) - f z - fderiv ℂ f z (h k • v))) := by
      simp only [q, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ (hh0 k), one_smul]; abel
    have hpos : 0 < ‖h k‖ := norm_pos_iff.2 (hh0 k)
    rw [dist_eq_norm, heq, norm_neg, norm_smul, norm_inv]
    calc ‖h k‖⁻¹ * ‖f (z + h k • v) - f z - fderiv ℂ f z (h k • v)‖
        ≤ ‖h k‖⁻¹ * (C * ‖h k • v‖) := by gcongr
      _ = C * ‖v‖ := by rw [norm_smul]; field_simp
      _ < ε := by
        simp only [C]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
  exact ((differentiableOn_of_tendstoLocallyUniformlyOn isOpen_ball hq
    hconv.tendstoLocallyUniformlyOn).differentiableAt (ball_mem_nhds x hr)).differentiableWithinAt

end Limits

section Smooth

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **The derivative of a holomorphic function on `ℂᵐ` is holomorphic**, from its partial
derivatives `z ↦ Df(z)eᵢ`. -/
theorem differentiableOn_fderiv {f : (Fin m → ℂ) → F} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (fderiv ℂ f) U := by
  have h : ∀ z, fderiv ℂ f z = ∑ i, (ContinuousLinearMap.proj i :
      (Fin m → ℂ) →L[ℂ] ℂ).smulRight (fderiv ℂ f z (Pi.single i 1)) := fun z => by
    ext1 v
    conv_lhs => rw [← Finset.univ_sum_single v]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_single_one, map_smul]
  rw [show fderiv ℂ f = fun z => ∑ i, (ContinuousLinearMap.proj i :
      (Fin m → ℂ) →L[ℂ] ℂ).smulRight (fderiv ℂ f z (Pi.single i 1)) from funext h]
  exact DifferentiableOn.fun_sum fun i _ =>
    ((ContinuousLinearMap.smulRightL ℂ (Fin m → ℂ) F (ContinuousLinearMap.proj i)).differentiable
      ).comp_differentiableOn (differentiableOn_fderiv_apply hU hf _)

/-- **A holomorphic function on an open set of `ℂᵐ` is `C^∞`** (Hörmander, §2.2). -/
theorem contDiffOn_of_differentiableOn_infty {f : (Fin m → ℂ) → F} {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U := by
  have key : ∀ k : ℕ, DifferentiableOn ℂ (iteratedFDerivWithin ℂ k f U) U := by
    intro k
    induction k with
    | zero =>
      rw [iteratedFDerivWithin_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℂ (Fin m → ℂ) F).symm.differentiable.comp_differentiableOn
        hf
    | succ k ih =>
      rw [iteratedFDerivWithin_succ_eq_comp_left]
      refine ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) => Fin m → ℂ)
        F).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable).comp_differentiableOn ?_
      exact (differentiableOn_fderiv hU ih).congr fun z hz => fderivWithin_of_isOpen hU hz
  exact contDiffOn_of_differentiableOn fun k _ => key k

/-- **A holomorphic function on an open set of `ℂᵐ` is real `C^∞`.** -/
theorem contDiffOn_real_of_differentiableOn {f : (Fin m → ℂ) → F} {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : ContDiffOn ℝ ∞ f U :=
  (contDiffOn_of_differentiableOn_infty hU hf).restrict_scalars ℝ

end Smooth

section Runge

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem hasSum_ite_mem {ι G : Type*} [AddCommMonoid G] [TopologicalSpace G] (S : Finset ι)
    (u : ι → G) [DecidablePred (· ∈ S)] :
    HasSum (fun i => if i ∈ S then u i else 0) (∑ i ∈ S, u i) := by
  have : HasSum (fun i => if i ∈ S then u i else 0) (∑ i ∈ S, if i ∈ S then u i else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by simp [hi]
  convert this using 1
  exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- **Runge approximation on polydiscs**: a function holomorphic on the polydisc `∏ⱼ B(cⱼ, Rⱼ)` is
uniformly within `ε` on `∏ⱼ B̄(cⱼ, ρⱼ)`, `0 ≤ ρⱼ < Rⱼ`, of a polynomial
`∑_{α ∈ S} (z − c)^α a_α`, a partial sum of its Taylor series at `c`. -/
theorem exists_sum_cMonomial_approx {c : Fin m → ℂ} {ρ R : Fin m → ℝ} (hρ : ∀ j, 0 ≤ ρ j)
    (hρR : ∀ j, ρ j < R j) {f : (Fin m → ℂ) → E} (hf : DifferentiableOn ℂ f (openPolydisc c R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin m →₀ ℕ)) (a : (Fin m →₀ ℕ) → E), ∀ z ∈ closedPolydisc c ρ,
      ‖f z - ∑ α ∈ S, cMonomial α (z - c) • a α‖ < ε := by
  classical
  set r : Fin m → ℝ := fun j => (ρ j + R j) / 2
  have hρr : ∀ j, ρ j < r j := fun j => by simp only [r]; linarith [hρR j]
  have hrR : ∀ j, r j < R j := fun j => by simp only [r]; linarith [hρR j]
  have hr : ∀ j, 0 < r j := fun j => (hρ j).trans_lt (hρr j)
  set g : (Fin m → ℂ) → E := fun ζ => f (c + ζ)
  have hg : DifferentiableOn ℂ g (closedPolydisc 0 r) := by
    refine hf.comp (differentiableOn_const _ |>.add differentiableOn_id) fun ζ hζ => ?_
    refine mem_univ_pi.2 fun j => ?_
    have := hζ j (mem_univ j)
    rw [mem_closedBall, Pi.zero_apply, dist_zero_right] at this
    rw [mem_ball, Pi.add_apply, dist_eq_norm, add_sub_cancel_left]
    exact this.trans_lt (hrR j)
  obtain ⟨M, hM⟩ := continuousOn_closedPolydisc_bound hg.continuousOn
  set a := polydiscCoeff g r
  have ha : ∀ α, ‖a α‖ ≤ M / ∏ j, r j ^ α j := norm_polydiscCoeff_le hr
    (fun θ => hM _ (torusMap_mem_closedPolydisc 0 (fun j => (hr j).le) θ))
  set b : (Fin m →₀ ℕ) → ℝ := fun α => M * ∏ j, (ρ j / r j) ^ α j
  have hb : Summable b := by
    have hgeo : ∀ j, HasSum (fun k : ℕ => (ρ j / r j) ^ k) (1 - ρ j / r j)⁻¹ := fun j =>
      hasSum_geometric_of_lt_one (div_nonneg (hρ j) (hr j).le) ((div_lt_one (hr j)).2 (hρr j))
    have hn : ∀ j, Summable fun k : ℕ => ‖(ρ j / r j) ^ k‖ := fun j =>
      (hgeo j).summable.congr fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (div_nonneg (hρ j) (hr j).le) _)]
    exact ((hasSum_finsupp_prod hgeo hn).2.summable).mul_left M
  have hterm : ∀ ζ ∈ closedPolydisc (0 : Fin m → ℂ) ρ, ∀ α,
      ‖cMonomial α ζ • a α‖ ≤ b α := fun ζ hζ α => by
    have hζj : ∀ j, ‖ζ j‖ ≤ ρ j := fun j => by
      have := hζ j (mem_univ j); rwa [mem_closedBall, Pi.zero_apply, dist_zero_right] at this
    have hP : 0 < ∏ j, r j ^ α j := Finset.prod_pos fun j _ => pow_pos (hr j) _
    rw [norm_smul, norm_cMonomial]
    calc (∏ j, ‖ζ j‖ ^ α j) * ‖a α‖ ≤ (∏ j, ρ j ^ α j) * (M / ∏ j, r j ^ α j) := by
          gcongr with j
          · exact Finset.prod_nonneg fun j _ => pow_nonneg (hρ j) _
          · exact hζj j
          · exact ha α
      _ = b α := by
          simp only [b, div_pow, Finset.prod_div_distrib]
          ring
  obtain ⟨S, hS⟩ := (Metric.tendsto_nhds.1 hb.hasSum ε hε).exists
  refine ⟨S, a, fun z hz => ?_⟩
  have hζ : z - c ∈ closedPolydisc (0 : Fin m → ℂ) ρ := fun j _ => by
    have := hz j (mem_univ j)
    rw [mem_closedBall, dist_eq_norm] at this
    simpa [mem_closedBall] using this
  have hζo : z - c ∈ openPolydisc (0 : Fin m → ℂ) r := fun j _ => by
    have := hζ j (mem_univ j)
    rw [mem_closedBall] at this
    exact mem_ball.2 (this.trans_lt (hρr j))
  have ht := hasSum_polydiscCoeff hr hg hζo
  have hgz : g (z - c) = f z := by simp [g]
  rw [hgz] at ht
  set t := fun α => cMonomial α (z - c) • a α
  have h1 := ht.sub (hasSum_ite_mem S t)
  have h2 := hb.hasSum.sub (hasSum_ite_mem S b)
  have hle := h1.norm_le_of_bounded h2 fun α => by
    by_cases hα : α ∈ S
    · simp [hα]
    · simp only [hα, ite_false, sub_zero]; exact hterm _ hζ α
  refine hle.trans_lt ?_
  have := hS
  rw [Real.dist_eq, abs_sub_comm] at this
  exact (le_abs_self _).trans_lt this

end Runge

end ClassicalAnalysis.SeveralComplex

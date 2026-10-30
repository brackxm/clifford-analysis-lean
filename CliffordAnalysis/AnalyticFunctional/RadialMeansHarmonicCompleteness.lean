/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.RadialMeansHarmonic
public import CliffordAnalysis.Harmonic.HarmonicConvergence
public import CliffordAnalysis.Harmonic.Harnack

/-!
# `H^h(∂B)` is complete

[BDS82, 24.16, pp. 190–191] observes that the space `H^h(∂B_R)` of the real valued harmonic
functions `f` in `B_R` with `lim_{r → R⁻} ∫_{∂B_r} f² dS < +∞` is a real Hilbert space with the
inner product `(f, g)_R = lim_{r → R⁻} ∫_{∂B_r} f g dS`, citing its [22]. The inner product space
structure is `AnalyticFunctional/RadialMeansHarmonic.lean`; this module proves the completeness,
along the lines of the source's own completeness proof for `ML₂(∂B_R; A)` [BDS82, 24.17, p. 192]: a
pointwise bound by the norm on compact subsets (the analogue of [BDS82, 24.14–24.15, p. 190]), a
locally uniform limit, and the monotonicity of the sphere integrals.

Here `R = 1`, in the notation of `AnalyticFunctional/RadialMeansHarmonic.lean`: `MemHardyHarmonic u`
is `u ∈ H^h(∂B)`, `hardyHarmonicPairing u v` is `(u, v)_R`, so `‖u‖²_R = (u, u)_R`, and
`scalarSphereIntegralSq u r = ∫_{∂B_r} u² dS = r^{n−1} ∫_{S^{n−1}} u(rω)² dσ(ω)`.

## Main results

* `sq_integral_abs_le_sphere` — `(∫ |f| dσ)² ≤ σ(S^{n−1}) ∫ f² dσ` for continuous `f`.
* `abs_le_mul_integral_abs_of_harmonicOnNhd` — for `u` harmonic in the ball, `|x| < r < 1`:
  `|u(x)| ≤ σ(S^{n−1})⁻¹ (1 + ρ)/(1 − ρ)^{n−1} ∫ |u(rω)| dσ(ω)`, `ρ = |x|/r`, by the Poisson
  representation on `B̄(0, r)`.
* `MemHardyHarmonic.scalarSphereIntegralSq_le` — `∫_{∂B_r} u² dS ≤ ‖u‖²_R` for `u ∈ H^h(∂B)`.
* `exists_sq_le_mul_hardyHarmonicPairing` — **the bound on compact sets** (the analogue for
  `H^h(∂B)` of [BDS82, 24.15, p. 190]): for `s < 1` there is `C > 0` with `u(x)² ≤ C ‖u‖²_R` for
  all `u ∈ H^h(∂B)` and `|x| ≤ s`.
* `MemHardyHarmonic.exists_tendsto_of_cauchy` — **`H^h(∂B)` is complete** [BDS82, 24.16,
  pp. 190–191]: a sequence in `H^h(∂B)`, Cauchy for `‖·‖_R`, converges locally uniformly in the
  ball to some `v ∈ H^h(∂B)`, with `‖u_j − v‖_R → 0`.

## Deviations

`R = 1`, `ℝⁿ`, `n ≥ 2`, as in `AnalyticFunctional/RadialMeansHarmonic.lean`. The source states the
Hilbert space property without proof, citing its [22]; the proof here follows the source's proof of
[BDS82, 24.17, p. 192] for `ML₂(∂B_R; A)`, with the pointwise bound obtained from the Poisson
representation on a smaller ball (`eq_poissonIntegral_ball_of_harmonicOnNhd`) and the bounds of the
Poisson kernel (`poissonKernelFun_mem_Icc`) rather than from the Cauchy kernel as in [BDS82, 24.14],
and the limit harmonic by Weierstrass' theorem for harmonic functions
(`harmonicOnNhd_of_tendstoLocallyUniformlyOn`). The functions of `H^h(∂B)` are functions on all of
`ℝⁿ`, not identified when they agree in the ball, so `(u, u)_R` is only a seminorm on the submodule
`hardyHarmonic n`, and the completeness is stated for sequences, as in the source's proof of [BDS82,
24.17], and not as a `CompleteSpace` instance; the Cauchy condition and the convergence are stated
for `‖·‖²_R = (·, ·)_R`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## The pointwise bound -/

/-- **Cauchy–Schwarz on the sphere**: `(∫ |f| dσ)² ≤ σ(S^{n−1}) ∫ f² dσ` for continuous `f`,
`n ≥ 1`; integrate `2c|f| ≤ f² + c²` with `c = σ(S^{n−1})⁻¹ ∫ |f| dσ`. -/
theorem sq_integral_abs_le_sphere (hn : 1 ≤ n) {f : unitSphere n → ℝ} (hf : Continuous f) :
    (∫ ω, |f ω| ∂sphereMeasure n) ^ 2 ≤
      (sphereMeasure n).real Set.univ * ∫ ω, f ω ^ 2 ∂sphereMeasure n := by
  set S := (sphereMeasure n).real Set.univ
  have hS : 0 < S := sphereMeasure_real_univ_pos (by omega)
  set a := ∫ ω, |f ω| ∂sphereMeasure n
  set c := a / S
  have hi1 : Integrable (fun ω => 2 * c * |f ω|) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (continuous_const.mul hf.abs)
  have hi2 : Integrable (fun ω => f ω ^ 2 + c ^ 2) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous ((hf.pow 2).add continuous_const)
  have hle := integral_mono hi1 hi2 fun ω => by
    nlinarith [sq_nonneg (|f ω| - c), sq_abs (f ω)]
  have hi3 : Integrable (fun ω => f ω ^ 2) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (hf.pow 2)
  rw [integral_const_mul, integral_add hi3 (integrable_const _), integral_const,
    smul_eq_mul] at hle
  have h1 : 2 * c * a = 2 * (a ^ 2 / S) := by simp only [c]; ring
  have h2 : S * c ^ 2 = a ^ 2 / S := by simp only [c]; field_simp
  rw [← div_le_iff₀' hS]
  linarith

/-- The constant `(1 + ρ)/(1 − ρ)^m` of the Poisson kernel bound increases in `ρ ∈ [0, 1)`. -/
theorem poissonBound_mono {ρ ρ₀ : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ₀) (h1 : ρ₀ < 1) (m : ℕ) :
    (1 + ρ) / (1 - ρ) ^ m ≤ (1 + ρ₀) / (1 - ρ₀) ^ m :=
  div_le_div₀ (by linarith [h.trans h1.le]) (by linarith) (pow_pos (by linarith) _)
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

/-- **The Poisson bound** (in place of the Cauchy kernel bound of [BDS82, 24.14, p. 190]),
`n ≥ 2`: for `u` harmonic in `B(0, 1)`, `0 < r < 1` and `|x| < r`, with `ρ = |x|/r`,
`|u(x)| ≤ σ(S^{n−1})⁻¹ (1 + ρ)/(1 − ρ)^{n−1} ∫ |u(rω)| dσ(ω)`: `u` is the Poisson integral of its
values on `∂B_r`, and the Poisson kernel is at most `(1 + ρ)/(1 − ρ)^{n−1}`. -/
theorem abs_le_mul_integral_abs_of_harmonicOnNhd (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd u (ball 0 1)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < r) :
    |u x| ≤ ((sphereMeasure n).real Set.univ)⁻¹ *
      ((1 + ‖x‖ / r) / (1 - ‖x‖ / r) ^ (n - 1)) *
        ∫ ω, |u (r • (ω : EuclideanSpace ℝ (Fin n)))| ∂sphereMeasure n := by
  have hcl : closedBall (0 : 𝔼) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hxb : x ∈ ball (0 : 𝔼) r := mem_ball_zero_iff.2 hx
  have h := eq_poissonIntegral_ball_of_harmonicOnNhd hn hr0 (hu.continuousOn.mono hcl)
    (hu.mono (ball_subset_closedBall.trans hcl)) hxb
  simp only [zero_add, sub_zero] at h
  have hz : ‖r⁻¹ • x‖ = ‖x‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_eq_div]
  have hz1 : ‖r⁻¹ • x‖ < 1 := by rwa [hz, div_lt_one hr0]
  have h1ρ : 0 ≤ 1 - ‖x‖ / r := by rw [← hz]; linarith
  set K := (1 + ‖x‖ / r) / (1 - ‖x‖ / r) ^ (n - 1)
  set S := (sphereMeasure n).real Set.univ
  have hS : 0 < S := sphereMeasure_real_univ_pos (by omega)
  have hcf : Continuous fun ω : unitSphere n => u (r • (ω : 𝔼)) :=
    continuous_comp_smul_unitSphere hu.continuousOn hr0.le hr1
  have hbound : ∀ ω : unitSphere n,
      ‖S⁻¹ * u (r • (ω : 𝔼)) * poissonKernelFun n (ω : 𝔼) (r⁻¹ • x)‖ ≤
        S⁻¹ * K * |u (r • (ω : 𝔼))| := fun ω => by
    have hP := poissonKernelFun_mem_Icc hz1 (by omega : 1 ≤ n) ω
    rw [hz] at hP
    have hP0 : 0 ≤ poissonKernelFun n (ω : 𝔼) (r⁻¹ • x) :=
      le_trans (div_nonneg h1ρ (by positivity)) hP.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hS), abs_of_nonneg hP0,
      mul_right_comm S⁻¹ K]
    exact mul_le_mul_of_nonneg_left hP.2 (by positivity)
  rw [h, poissonIntegral, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le
    (integrable_sphereMeasure_of_continuous (continuous_const.mul hcf.abs))
    (Eventually.of_forall hbound)

/-- **The sphere integrals are bounded by the norm**, `n ≥ 2`: for `u ∈ H^h(∂B)` and
`0 ≤ r < 1`, `∫_{∂B_r} u² dS ≤ (u, u)_R`, the sphere integrals increasing to `(u, u)_R`
[BDS82, 24.17, p. 192]. -/
theorem MemHardyHarmonic.scalarSphereIntegralSq_le (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHardyHarmonic u) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    scalarSphereIntegralSq u r ≤ hardyHarmonicPairing u u := by
  have hmono := monotoneOn_scalarSphereIntegralSq hn hu.1
  refine ge_of_tendsto (tendsto_scalarSphereIntegralSq_hardyHarmonicPairing_self hn hu) ?_
  filter_upwards [Ioo_mem_nhdsLT hr1] with s hs
  exact hmono ⟨hr0, hr1⟩ ⟨hr0.trans hs.1.le, hs.2⟩ hs.1.le

/-- **The bound on compact sets** (the analogue for `H^h(∂B)` of [BDS82, 24.15, p. 190]),
`n ≥ 2`: for `s < 1` there is `C > 0` with `u(x)² ≤ C ‖u‖²_R = C (u, u)_R` for every
`u ∈ H^h(∂B)` and `|x| ≤ s`. With `r = (1 + s)/2`,
`C = σ(S^{n−1})⁻¹ ((1 + s/r)/(1 − s/r)^{n−1})² / r^{n−1}`. -/
theorem exists_sq_le_mul_hardyHarmonicPairing (hn : 2 ≤ n) {s : ℝ} (hs : s < 1) :
    ∃ C, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, MemHardyHarmonic u →
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ s → u x ^ 2 ≤ C * hardyHarmonicPairing u u := by
  obtain ⟨s', hs'⟩ : ∃ s', s' = max s 0 := ⟨_, rfl⟩
  have hs'1 : s' < 1 := hs' ▸ max_lt hs one_pos
  have hs'0 : 0 ≤ s' := hs' ▸ le_max_right _ _
  have hss' : s ≤ s' := hs' ▸ le_max_left _ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + s') / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hsr : s' < r := by rw [hr]; linarith
  have hρ₀ : s' / r < 1 := (div_lt_one hr0).2 hsr
  set K := (1 + s' / r) / (1 - s' / r) ^ (n - 1)
  have hK : 0 < K := div_pos (by linarith [div_nonneg hs'0 hr0.le])
    (pow_pos (by linarith) _)
  set S := (sphereMeasure n).real Set.univ
  have hS : 0 < S := sphereMeasure_real_univ_pos (by omega)
  have hrn : 0 < r ^ (n - 1) := pow_pos hr0 _
  refine ⟨S⁻¹ * K ^ 2 / r ^ (n - 1), by positivity, fun u hu x hx => ?_⟩
  have hxs : ‖x‖ ≤ s' := hx.trans hss'
  have hA := abs_le_mul_integral_abs_of_harmonicOnNhd hn hu.1 hr0 hr1 (hxs.trans_lt hsr)
  have hKx : (1 + ‖x‖ / r) / (1 - ‖x‖ / r) ^ (n - 1) ≤ K :=
    poissonBound_mono (div_nonneg (norm_nonneg _) hr0.le)
      (div_le_div_of_nonneg_right hxs hr0.le) hρ₀ _
  have hcf := continuous_comp_smul_unitSphere hu.continuousOn hr0.le hr1
  have hB := sq_integral_abs_le_sphere (by omega) hcf
  set a := ∫ ω, |u (r • (ω : 𝔼))| ∂sphereMeasure n
  set I := ∫ ω, u (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n
  have ha : 0 ≤ a := integral_nonneg fun _ => abs_nonneg _
  have hI : r ^ (n - 1) * I ≤ hardyHarmonicPairing u u :=
    hu.scalarSphereIntegralSq_le hn hr0.le hr1
  have h1 : |u x| ≤ S⁻¹ * K * a :=
    hA.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKx (by positivity)) ha)
  calc u x ^ 2 ≤ (S⁻¹ * K * a) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = S⁻¹ ^ 2 * K ^ 2 * a ^ 2 := by ring
    _ ≤ S⁻¹ ^ 2 * K ^ 2 * (S * I) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = S⁻¹ * K ^ 2 / r ^ (n - 1) * (r ^ (n - 1) * I) := by field_simp
    _ ≤ S⁻¹ * K ^ 2 / r ^ (n - 1) * hardyHarmonicPairing u u :=
        mul_le_mul_of_nonneg_left hI (by positivity)

/-! ## Completeness -/

/-- **`H^h(∂B)` is complete** [BDS82, 24.16, pp. 190–191], `n ≥ 2`: if `u_j ∈ H^h(∂B)` and for
every `ε > 0` there is `N` with `‖u_j − u_k‖²_R = (u_j − u_k, u_j − u_k)_R ≤ ε` for `j, k ≥ N`,
then there is `v ∈ H^h(∂B)` with `u_j → v` locally uniformly in `B(0, 1)` and
`‖u_j − v‖²_R → 0`. As in the source's proof of [BDS82, 24.17, p. 192]: by the bound on compact
sets (`exists_sq_le_mul_hardyHarmonicPairing`) the `u_j` are uniformly Cauchy on each `B̄(0, s)`,
`s < 1`, their limit `v` is harmonic (`harmonicOnNhd_of_tendstoLocallyUniformlyOn`), and for
`j, k ≥ N` and `r < 1`, `∫_{∂B_r} (u_k − u_j)² dS ≤ ‖u_k − u_j‖²_R ≤ ε`, so in the limit
`∫_{∂B_r} (u_k − v)² dS ≤ ε`; hence `u_k − v ∈ H^h(∂B)`, `v ∈ H^h(∂B)` and `‖u_k − v‖²_R ≤ ε`. -/
theorem MemHardyHarmonic.exists_tendsto_of_cauchy (hn : 2 ≤ n)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ j, MemHardyHarmonic (u j))
    (hcau : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N,
      hardyHarmonicPairing (u j - u k) (u j - u k) ≤ ε) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, MemHardyHarmonic v ∧
      TendstoLocallyUniformlyOn u v atTop (ball 0 1) ∧
      Tendsto (fun j => hardyHarmonicPairing (u j - v) (u j - v)) atTop (𝓝 0) := by
  have hunif : ∀ s < 1, UniformCauchySeqOn u atTop (closedBall (0 : 𝔼) s) := by
    intro s hs
    obtain ⟨C, hC, hCb⟩ := exists_sq_le_mul_hardyHarmonicPairing hn hs
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcau (ε ^ 2 / (2 * C)) (by positivity)
    refine ⟨N, fun j hj k hk x hx => ?_⟩
    have h := hCb _ ((hu j).sub (hu k)) x (mem_closedBall_zero_iff.1 hx)
    have h2 := mul_le_mul_of_nonneg_left (hN j hj k hk) hC.le
    have h3 : C * (ε ^ 2 / (2 * C)) = ε ^ 2 / 2 := by field_simp
    simp only [Pi.sub_apply] at h
    rw [Real.dist_eq]
    refine abs_lt_of_sq_lt_sq ?_ hε.le
    nlinarith [sq_pos_of_pos hε]
  have hvlim : ∀ x ∈ ball (0 : 𝔼) 1,
      Tendsto (fun j => u j x) atTop (𝓝 (limUnder atTop fun j => u j x)) := fun x hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      ((hunif ‖x‖ (mem_ball_zero_iff.1 hx)).cauchySeq (mem_closedBall_zero_iff.2 le_rfl)))
  set v : 𝔼 → ℝ := fun x => limUnder atTop fun j => u j x
  have hunifv : ∀ s < 1, TendstoUniformlyOn u v atTop (closedBall 0 s) := fun s hs =>
    (hunif s hs).tendstoUniformlyOn_of_tendsto fun x hx => hvlim x (closedBall_subset_ball hs hx)
  have hloc : TendstoLocallyUniformlyOn u v atTop (ball 0 1) := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    refine ⟨closedBall 0 ((‖x‖ + 1) / 2), mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (by linarith))), hunifv _ (by linarith)⟩
  have hvH : HarmonicOnNhd v (ball 0 1) := harmonicOnNhd_of_tendstoLocallyUniformlyOn hn
    isOpen_ball (Eventually.of_forall fun j => (hu j).1) hloc
  have hkey : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ r : ℝ, 0 ≤ r → r < 1 →
      scalarSphereIntegralSq (u k - v) r ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcau ε hε
    refine ⟨N, fun k hk r hr0 hr1 => ?_⟩
    have hmem : ∀ ω : unitSphere n, r • (ω : 𝔼) ∈ closedBall (0 : 𝔼) r := fun ω => by
      rw [mem_closedBall_zero_iff, norm_smul, mem_unitSphere_iff.1 ω.2, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr0]
    have hf : Continuous fun ω : unitSphere n => (u k - v) (r • (ω : 𝔼)) :=
      continuous_comp_smul_unitSphere ((hu k).1.sub hvH).continuousOn hr0 hr1
    have : CompactSpace (unitSphere n) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    have hU := Metric.tendstoUniformlyOn_iff.1 (hunifv r hr1) 1 one_pos
    have hint : Tendsto (fun j => ∫ ω, (u k - u j) (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n) atTop
        (𝓝 (∫ ω, (u k - v) (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (M + 1) ^ 2)
        (Eventually.of_forall fun j => (continuous_comp_smul_unitSphere
          ((hu k).1.sub (hu j).1).continuousOn hr0 hr1).pow 2 |>.aestronglyMeasurable) ?_
        (integrable_const _) (ae_of_all _ fun ω => ?_)
      · filter_upwards [hU] with j hj
        refine ae_of_all _ fun ω => ?_
        have h1 := hj _ (hmem ω)
        have h2 := hM ω (Set.mem_univ _)
        simp only [Real.dist_eq, Real.norm_eq_abs, Pi.sub_apply] at h1 h2 ⊢
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have := abs_sub_abs_le_abs_sub (u k (r • (ω : 𝔼)) - u j (r • (ω : 𝔼)))
          (u k (r • (ω : 𝔼)) - v (r • (ω : 𝔼)))
        rw [show u k (r • (ω : 𝔼)) - u j (r • (ω : 𝔼)) - (u k (r • (ω : 𝔼)) - v (r • (ω : 𝔼)))
          = v (r • (ω : 𝔼)) - u j (r • (ω : 𝔼)) by ring] at this
        linarith
      · exact (tendsto_const_nhds.sub (hvlim _ (closedBall_subset_ball hr1 (hmem ω)))).pow 2
    have hlim : Tendsto (fun j => scalarSphereIntegralSq (u k - u j) r) atTop
        (𝓝 (scalarSphereIntegralSq (u k - v) r)) := hint.const_mul _
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    exact (((hu k).sub (hu j)).scalarSphereIntegralSq_le hn hr0 hr1).trans (hN k hk j hj)
  obtain ⟨N₁, hN₁⟩ := hkey 1 one_pos
  have hmem₁ : MemHardyHarmonic (u N₁ - v) :=
    ⟨(hu N₁).1.sub hvH, 1, fun r hr0 hr1 => hN₁ N₁ le_rfl r hr0 hr1⟩
  have hvmem : MemHardyHarmonic v := by simpa only [sub_sub_cancel] using (hu N₁).sub hmem₁
  refine ⟨v, hvmem, hloc, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hkey (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk => ?_⟩
  have hmem := (hu k).sub hvmem
  have hle : hardyHarmonicPairing (u k - v) (u k - v) ≤ ε / 2 := by
    refine le_of_tendsto (tendsto_scalarSphereIntegralSq_hardyHarmonicPairing_self hn hmem) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact hN k hk r hr.1.le hr.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hardyHarmonicPairing_self_nonneg hn hmem)]
  linarith

end CliffordAnalysis

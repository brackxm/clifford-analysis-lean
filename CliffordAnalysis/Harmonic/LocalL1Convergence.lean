/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.MonogenicMeanValue
public import CliffordAnalysis.Harmonic.HarmonicConvergence

/-!
# Locally integrable convergence of harmonic functions is locally uniform

For `n ≥ 2`, the mean value over balls (`setIntegral_ball_eq_of_harmonicOnNhd`) bounds a harmonic
function by its integral: `|u(x)| ≤ vol B(x, r)⁻¹ ∫_{B(x, r)} |u|`
(`abs_le_inv_mul_setIntegral_abs`).  So if harmonic `uₖ` approach a function `f` in the mean on
each compact subset of an open `Ω`, `∫_K |uₖ − f| → 0`, they are locally uniformly Cauchy and
converge locally uniformly to a harmonic function, equal to `f` almost everywhere on each compact
set (`exists_harmonicOnNhd_tendstoLocallyUniformlyOn`)
— the harmonic form of [DSS92, II.0.2.2, Theorem 4], whose hypothesis is convergence in `L²(K)`
(`exists_harmonicOnNhd_tendstoLocallyUniformlyOn_of_sq`); for monogenic functions, coordinatewise,
the limit has `D g = 0` (`exists_smoothDirac_tendstoLocallyUniformlyOn_of_sq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The mean-value bound**: a harmonic `u` on an open `Ω ⊇ B̄(x, r)` satisfies
`|u(x)| ≤ vol B(x, r)⁻¹ ∫_{B(x, r)} |u|`, `n ≥ 2`. -/
theorem abs_le_inv_mul_setIntegral_abs (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hu : HarmonicOnNhd u Ω) {x : 𝔼} {r : ℝ} (hr : 0 < r) (hB : closedBall x r ⊆ Ω) :
    |u x| ≤ (volume.real (ball x r))⁻¹ * ∫ y in ball x r, |u y| := by
  have hV : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have h := setIntegral_ball_eq_of_harmonicOnNhd hn hr (hu.continuousOn.mono hB)
    (hu.mono (ball_subset_closedBall.trans hB))
  rw [smul_eq_mul] at h
  have hux : u x = (volume.real (ball x r))⁻¹ * ∫ y in ball x r, u y := by
    rw [h, ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  rw [hux, abs_mul, abs_of_pos (inv_pos.2 hV)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_pos.2 hV).le

/-- **Locally integrable convergence of harmonic functions is locally uniform**, `n ≥ 2`: if
harmonic `uₖ` on an open `Ω` satisfy `∫_K |uₖ − f| → 0` for every compact `K ⊆ Ω`, with
`uₖ − f` integrable on `K`, then they converge locally uniformly on `Ω` to a harmonic function, which
agrees with `f` almost everywhere on each compact `K ⊆ Ω`. -/
theorem exists_harmonicOnNhd_tendstoLocallyUniformlyOn (hn : 2 ≤ n) {u : ℕ → 𝔼 → ℝ}
    {f : 𝔼 → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hu : ∀ k, HarmonicOnNhd (u k) Ω)
    (hint : ∀ k K, IsCompact K → K ⊆ Ω → IntegrableOn (fun x => u k x - f x) K)
    (hlim : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun k => ∫ x in K, |u k x - f x|) atTop (𝓝 0)) :
    ∃ g : 𝔼 → ℝ, HarmonicOnNhd g Ω ∧ TendstoLocallyUniformlyOn u g atTop Ω ∧
      ∀ K, IsCompact K → K ⊆ Ω → g =ᵐ[volume.restrict K] f := by
  -- uniformly Cauchy on a ball about each point
  have hcauchy : ∀ x₀ ∈ Ω, ∃ r > 0, ball x₀ r ⊆ Ω ∧ UniformCauchySeqOn u atTop (ball x₀ r) := by
    intro x₀ hx₀
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
    set r := ε / 3
    have hr : 0 < r := by positivity
    set K := closedBall x₀ (2 * r)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hKΩ : K ⊆ Ω := (closedBall_subset_ball (by simp only [r]; linarith)).trans hεΩ
    set V := volume.real (ball (0 : 𝔼) r)
    have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
    set a : ℕ → ℝ := fun k => ∫ x in K, |u k x - f x|
    have ha := hlim K hK hKΩ
    have hbound : ∀ k l, ∀ x ∈ ball x₀ r, |u k x - u l x| ≤ V⁻¹ * (a k + a l) := by
      intro k l x hx
      have hBx : closedBall x r ⊆ K := fun y hy => by
        rw [mem_closedBall] at hy ⊢
        have := mem_ball.1 hx
        linarith [dist_triangle y x x₀]
      have hw : HarmonicOnNhd (fun y => u k y - u l y) Ω := fun y hy =>
        HarmonicAt.sub (hu k y hy) (hu l y hy)
      have h1 := abs_le_inv_mul_setIntegral_abs hn hw hr (hBx.trans hKΩ)
      rw [show volume.real (ball x r) = V by
        simp only [V, measureReal_def, Measure.addHaar_ball_center]] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hV).le)
      have hwK : IntegrableOn (fun y => |u k y - u l y|) K :=
        ((hw.continuousOn.mono hKΩ).abs).integrableOn_compact hK
      calc ∫ y in ball x r, |u k y - u l y|
          ≤ ∫ y in K, |u k y - u l y| :=
            setIntegral_mono_set hwK (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall (ball_subset_closedBall.trans hBx))
        _ ≤ ∫ y in K, (|u k y - f y| + |u l y - f y|) := by
            refine setIntegral_mono_on hwK
              (((hint k K hK hKΩ).abs).add (hint l K hK hKΩ).abs) hK.measurableSet fun y _ => ?_
            calc |u k y - u l y| = |(u k y - f y) - (u l y - f y)| := by ring_nf
              _ ≤ |u k y - f y| + |u l y - f y| := abs_sub _ _
        _ = a k + a l := integral_add (hint k K hK hKΩ).abs (hint l K hK hKΩ).abs
    refine ⟨r, hr, (ball_subset_ball (by simp only [r]; linarith)).trans hεΩ, ?_⟩
    rw [Metric.uniformCauchySeqOn_iff]
    intro δ hδ
    have hev := (ha.eventually (gt_mem_nhds (show (0 : ℝ) < δ * V / 2 by positivity)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun k hk l hl x hx => ?_⟩
    rw [Real.dist_eq]
    refine (hbound k l x hx).trans_lt ?_
    rw [inv_mul_lt_iff₀ hV]
    linarith [hN k hk, hN l hl]
  -- the pointwise limit
  set g : 𝔼 → ℝ := fun x => limUnder atTop fun k => u k x
  have hpt : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (g x)) := by
    intro x hx
    obtain ⟨r, hr, -, hc⟩ := hcauchy x hx
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_ball_self hr)))
  have hloc : TendstoLocallyUniformlyOn u g atTop Ω := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
    obtain ⟨r, hr, hrΩ, hc⟩ := hcauchy x hx
    exact ⟨ball x r, nhdsWithin_le_nhds (ball_mem_nhds x hr),
      hc.tendstoUniformlyOn_of_tendsto fun y hy => hpt y (hrΩ hy)⟩
  have hg := harmonicOnNhd_of_tendstoLocallyUniformlyOn hn hΩ (Eventually.of_forall hu) hloc
  refine ⟨g, hg, hloc, fun K hK hKΩ => ?_⟩
  -- `∫_K |g − f| = 0`
  have hunif : TendstoUniformlyOn u g atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hloc K hKΩ hK
  have hcK : ∀ k, IntegrableOn (fun x => |g x - u k x|) K := fun k =>
    ((hg.continuousOn.mono hKΩ).sub ((hu k).continuousOn.mono hKΩ)).abs.integrableOn_compact hK
  have hgf : IntegrableOn (fun x => |g x - f x|) K := by
    have h := ((hg.continuousOn.mono hKΩ).sub ((hu 0).continuousOn.mono hKΩ)).integrableOn_compact
      hK |>.add (hint 0 K hK hKΩ)
    refine IntegrableOn.congr_fun h.abs (fun x _ => ?_) hK.measurableSet
    simp
  set V := volume.real K
  have hV : 0 ≤ V := measureReal_nonneg
  have hle : ∀ ε > 0, ∫ x in K, |g x - f x| ≤ ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hunif)
      (ε / (2 * (V + 1))) (by positivity))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((hlim K hK hKΩ).eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
    set k := max N₁ N₂
    have h1 : ∫ x in K, |g x - u k x| ≤ ε / (2 * (V + 1)) * V := by
      have := setIntegral_mono_on (hcK k) (integrableOn_const (C := ε / (2 * (V + 1)))
        hK.measure_lt_top.ne) hK.measurableSet fun x hx => by
          have := hN₁ k (le_max_left _ _) x hx
          rw [Real.dist_eq] at this
          exact this.le
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    have h2 : ∫ x in K, |u k x - f x| < ε / 2 := by
      exact hN₂ k (le_max_right _ _)
    have h3 : ε / (2 * (V + 1)) * V ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc ∫ x in K, |g x - f x| ≤ ∫ x in K, (|g x - u k x| + |u k x - f x|) :=
          setIntegral_mono_on hgf ((hcK k).add (hint k K hK hKΩ).abs) hK.measurableSet
            fun x _ => by
              calc |g x - f x| = |(g x - u k x) + (u k x - f x)| := by ring_nf
                _ ≤ _ := abs_add_le _ _
      _ ≤ ε := by
          have hsum := integral_add (hcK k) (hint k K hK hKΩ).abs
          rw [hsum]
          linarith
  have h0 : ∫ x in K, |g x - f x| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hle ε hε)
      (setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ => abs_nonneg _))
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    hgf).1 h0
  filter_upwards [hz] with x hx
  simpa [sub_eq_zero] using hx

/-- On a set of finite measure, convergence to `0` in the square mean gives it in the mean:
`|w| ≤ t w²/2 + 1/(2t)` for every `t > 0`. -/
theorem tendsto_setIntegral_abs_of_sq {w : ℕ → 𝔼 → ℝ} {K : Set 𝔼} (hK : volume K < ⊤)
    (hm : ∀ k, AEStronglyMeasurable (w k) (volume.restrict K))
    (hsq : ∀ k, IntegrableOn (fun x => w k x ^ 2) K)
    (hlim : Tendsto (fun k => ∫ x in K, w k x ^ 2) atTop (𝓝 0)) :
    (∀ k, IntegrableOn (w k) K) ∧ Tendsto (fun k => ∫ x in K, |w k x|) atTop (𝓝 0) := by
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK⟩
  have hbd : ∀ t > (0 : ℝ), ∀ k, ∀ x, |w k x| ≤ t / 2 * w k x ^ 2 + 1 / (2 * t) := by
    intro t ht k x
    rw [show w k x ^ 2 = |w k x| ^ 2 from (sq_abs _).symm]
    set a := |w k x|
    have h : 0 ≤ (t * a - 1) ^ 2 / (2 * t) := by positivity
    have he : a = (t / 2 * a ^ 2 + 1 / (2 * t)) - (t * a - 1) ^ 2 / (2 * t) := by
      field_simp; ring
    linarith
  have hint : ∀ k, IntegrableOn (w k) K := fun k => by
    refine Integrable.mono' (((hsq k).const_mul (1 / 2)).add (integrable_const (1 / 2 : ℝ)))
      (hm k) (Eventually.of_forall fun x => ?_)
    have := hbd 1 one_pos k x
    norm_num at this
    simp only [Real.norm_eq_abs, Pi.add_apply]
    linarith
  refine ⟨hint, ?_⟩
  set V := volume.real K
  have hV : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  set t := V / ε + 1
  have ht : 0 < t := by positivity
  have hVt : V / (2 * t) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : V < ε * t := by
      simp only [t]; rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]; linarith
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds
    (show (0 : ℝ) < ε / t by positivity))))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg_of_ae_restrict
    (Eventually.of_forall fun _ => abs_nonneg _))]
  have hle : ∫ x in K, |w k x| ≤ ∫ x in K, (t / 2 * w k x ^ 2 + 1 / (2 * t)) :=
    setIntegral_mono (hint k).abs (((hsq k).const_mul _).add (integrable_const _))
      fun x => hbd t ht k x
  rw [integral_add ((hsq k).const_mul _) (integrable_const _), integral_const_mul,
    setIntegral_const, smul_eq_mul] at hle
  have h1 : t / 2 * ∫ x in K, w k x ^ 2 < ε / 2 := by
    have := hN k hk
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num) (by norm_num)]
    have := (lt_div_iff₀ ht).1 this
    nlinarith
  have h2 : V * (1 / (2 * t)) < ε / 2 := by rw [mul_one_div]; exact hVt
  linarith

/-- **Locally `L²`-convergent harmonic functions converge locally uniformly** [DSS92, II.0.2.2,
Theorem 4, p. 150], `n ≥ 2`: if harmonic `uₖ` on an open `Ω` satisfy `∫_K (uₖ − f)² → 0` on every
compact `K ⊆ Ω`, with `uₖ − f` measurable and square-integrable there, they converge locally
uniformly on `Ω` to a harmonic function, equal to `f` almost everywhere on each compact `K ⊆ Ω`. -/
theorem exists_harmonicOnNhd_tendstoLocallyUniformlyOn_of_sq (hn : 2 ≤ n) {u : ℕ → 𝔼 → ℝ}
    {f : 𝔼 → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hu : ∀ k, HarmonicOnNhd (u k) Ω)
    (hm : ∀ k K, IsCompact K → K ⊆ Ω →
      AEStronglyMeasurable (fun x => u k x - f x) (volume.restrict K))
    (hsq : ∀ k K, IsCompact K → K ⊆ Ω → IntegrableOn (fun x => (u k x - f x) ^ 2) K)
    (hlim : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k => ∫ x in K, (u k x - f x) ^ 2) atTop (𝓝 0)) :
    ∃ g : 𝔼 → ℝ, HarmonicOnNhd g Ω ∧ TendstoLocallyUniformlyOn u g atTop Ω ∧
      ∀ K, IsCompact K → K ⊆ Ω → g =ᵐ[volume.restrict K] f :=
  exists_harmonicOnNhd_tendstoLocallyUniformlyOn hn hΩ hu
    (fun k K hK hKΩ => (tendsto_setIntegral_abs_of_sq hK.measure_lt_top
      (fun k => hm k K hK hKΩ) (fun k => hsq k K hK hKΩ) (hlim K hK hKΩ)).1 k)
    (fun K hK hKΩ => (tendsto_setIntegral_abs_of_sq hK.measure_lt_top
      (fun k => hm k K hK hKΩ) (fun k => hsq k K hK hKΩ) (hlim K hK hKΩ)).2)

/-- Locally uniform convergence into a finite product is coordinatewise. -/
theorem tendstoLocallyUniformlyOn_pi_of_forall {ι κ : Type*} [Fintype κ] {α : Type*}
    [TopologicalSpace α] {l : Filter ι} {F : ι → α → κ → ℝ} {f : α → κ → ℝ} {s : Set α}
    (h : ∀ c, TendstoLocallyUniformlyOn (fun k x => F k x c) (fun x => f x c) l s) :
    TendstoLocallyUniformlyOn F f l s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hc : ∀ c, ∃ t ∈ 𝓝[s] x, ∀ᶠ k in l, ∀ y ∈ t, dist (f y c) (F k y c) < ε := fun c =>
    Metric.tendstoLocallyUniformlyOn_iff.1 (h c) ε hε x hx
  choose t ht hk using hc
  refine ⟨⋂ c, t c, Filter.iInter_mem.2 ht, ?_⟩
  filter_upwards [Filter.eventually_all.2 hk] with k hk' y hy
  rw [dist_pi_lt_iff hε]
  exact fun c => hk' c y (Set.mem_iInter.1 hy c)

/-- **Locally `L²`-convergent monogenic functions converge locally uniformly** [DSS92, II.0.2.2,
Theorem 4, p. 150], `n ≥ 2`: if `C²` functions `Fₖ` with `D Fₖ = 0` on an open `Ω` have
coordinates converging in the square mean on each compact subset (of the copy of `Ω` in mathlib's
`ℝⁿ`) to those of `φ`, they converge locally uniformly to a `C²` function `g` with `D g = 0` whose
coordinates agree with `φ` almost everywhere on each compact set: `φ` "may be monogenically
extended". -/
theorem exists_smoothDirac_tendstoLocallyUniformlyOn_of_sq (hn : 2 ≤ n)
    {F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n} {φ : 𝔼 → EuclideanCliffordCoordinates n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hF : ∀ k, CliffordContDiffOn 2 (F k) Ω ∧ Set.EqOn (smoothDirac (F k)) 0 Ω)
    (hm : ∀ k s K, IsCompact K → K ⊆ euclideanSpaceEquiv n ⁻¹' Ω →
      AEStronglyMeasurable (fun x => cliffordCoordinatesL2 (F k) x s - φ x s) (volume.restrict K))
    (hsq : ∀ k s K, IsCompact K → K ⊆ euclideanSpaceEquiv n ⁻¹' Ω →
      IntegrableOn (fun x => (cliffordCoordinatesL2 (F k) x s - φ x s) ^ 2) K)
    (hlim : ∀ s K, IsCompact K → K ⊆ euclideanSpaceEquiv n ⁻¹' Ω →
      Tendsto (fun k => ∫ x in K, (cliffordCoordinatesL2 (F k) x s - φ x s) ^ 2) atTop (𝓝 0)) :
    ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      (CliffordContDiffOn 2 g Ω ∧ Set.EqOn (smoothDirac g) 0 Ω) ∧
      TendstoLocallyUniformlyOn (fun k => cliffordCoordinatesL2 (F k)) (cliffordCoordinatesL2 g)
        atTop (euclideanSpaceEquiv n ⁻¹' Ω) ∧
      ∀ s K, IsCompact K → K ⊆ euclideanSpaceEquiv n ⁻¹' Ω →
        (fun x => cliffordCoordinatesL2 g x s) =ᵐ[volume.restrict K] fun x => φ x s := by
  set e := euclideanSpaceEquiv n
  have hΩ' : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  have hH : ∀ k, HarmonicOnNhd (cliffordCoordinatesL2 (F k)) (e ⁻¹' Ω) := fun k =>
    (hF k).1.harmonicOnNhd hΩ (hF k).2
  choose G _ hG hGae using fun s : Finset (Fin n) =>
    exists_harmonicOnNhd_tendstoLocallyUniformlyOn_of_sq hn hΩ'
      (fun k => (hH k).comp_CLM (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ))
      (fun k K hK hKΩ => hm k s K hK hKΩ) (fun k K hK hKΩ => hsq k s K hK hKΩ)
      (fun K hK hKΩ => hlim s K hK hKΩ)
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x =>
    (euclideanCliffordCoordinateEquiv n).symm fun s => G s (e.symm x)
  have hgL2 : cliffordCoordinatesL2 g = fun y s => G s y := by
    funext y s
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, g, e]
  have hloc : TendstoLocallyUniformlyOn (fun k => cliffordCoordinatesL2 (F k))
      (cliffordCoordinatesL2 g) atTop (e ⁻¹' Ω) := by
    rw [hgL2]
    exact tendstoLocallyUniformlyOn_pi_of_forall fun s => hG s
  refine ⟨g, smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn hn hΩ
    (Eventually.of_forall hF) hloc, hloc, fun s K hK hKΩ => ?_⟩
  rw [hgL2]
  exact hGae s K hK hKΩ

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Box dimension, `d`-summable sets and lower Ahlfors–David regularity

The geometric notions of R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper, F. Sommen,
*Hölder norm estimate for a Hilbert transform in Hermitean Clifford analysis* [ABBDeSS12], §2.3,
after Harrison–Norton, in a pseudo-metric space:

* `N_E(τ)`, the minimal number of closed `τ`-balls covering `E` (`coverNumber`, mathlib's
  external covering number), antitone in `τ` (`coverNumber_anti`);
* the upper box dimension `α(E) = limsup_{τ → 0+} log N_E(τ) / (−log τ)` in `EReal`
  (`upperBoxDim`) and **`d`-summability**, `∫₀¹ N_E(τ) τ^{d−1} dτ < ∞` (`IsDSummable`);
* **Lemma 1**: a `d`-summable set has `α(E) ≤ d` (`upperBoxDim_le_of_isDSummable`, `d ≥ 0`); a
  compact set with `α(E) < d` is `d`-summable (`isDSummable_of_upperBoxDim_lt`); `d`-summable
  implies `(d + ε)`-summable (`IsDSummable.add`);
* **lower Ahlfors–David regularity** of dimension `s` for a measure `μ`,
  `c r^s ≤ μ(Γ ∩ B(u, r))` for `u ∈ Γ`, `0 < r ≤ |Γ|` (`IsLowerADRegular`), and the packing
  bound of the proof of Lemma 3: `N_Γ(τ) c (τ/2)^s ≤ μ(Γ)` (`coverNumber_mul_le_measure`), so
  `N_Γ(τ) ≤ 2^s μ(Γ) τ^{−s}/c` (`coverNumber_le_of_isLowerADRegular`) and `Γ` is
  `(s + ε)`-summable for every `ε > 0` (`isDSummable_of_isLowerADRegular`).

The argument for Lemma 1 (i): `N` is antitone, so `∫_{t/2}^t N(τ) τ^{d−1} dτ ≥ c_d N(t) t^d`, and
the left side tends to `0` with `t`; hence `N(t) t^d < 1` near `0`. For (ii): `N(t) < t^{−d'}`
near `0` for some `d' < d`, and `τ^{d − d' − 1}` is integrable at `0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace ClassicalAnalysis

variable {X : Type*} [PseudoMetricSpace X]

/-- **`N_E(τ)`** ([ABBDeSS12, §2.3]): the minimal number of closed `τ`-balls (centres anywhere)
covering `E`, in `ℝ≥0∞`. -/
def coverNumber (E : Set X) (τ : ℝ) : ℝ≥0∞ :=
  ((externalCoveringNumber τ.toNNReal E : ℕ∞) : ℝ≥0∞)

theorem coverNumber_anti (E : Set X) {τ τ' : ℝ} (h : τ ≤ τ') :
    coverNumber E τ' ≤ coverNumber E τ :=
  ENat.toENNReal_mono (externalCoveringNumber_anti (Real.toNNReal_le_toNNReal h))

theorem coverNumber_lt_top {E : Set X} (hE : IsCompact E) {τ : ℝ} (hτ : 0 < τ) :
    coverNumber E τ < ∞ := by
  obtain ⟨C, -, hCf, hC⟩ := exists_finite_isCover_of_isCompact
    (ε := τ.toNNReal) (by simpa using hτ) hE
  refine ENat.toENNReal_lt_top.2 (lt_of_le_of_lt hC.externalCoveringNumber_le_encard ?_)
  exact hCf.encard_lt_top

/-- `N_E(τ)` is a natural number or `∞`. -/
private theorem coverNumber_toReal_eq_zero_or_one_le (E : Set X) (τ : ℝ) :
    (coverNumber E τ).toReal = 0 ∨ 1 ≤ (coverNumber E τ).toReal := by
  unfold coverNumber
  induction externalCoveringNumber τ.toNNReal E using ENat.recTopCoe with
  | top => left; simp
  | coe k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · left; simp
    · right; simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast]; exact_mod_cast hk

/-- **`d`-summability** ([ABBDeSS12, Definition 3]): `∫₀¹ N_E(τ) τ^{d−1} dτ < ∞`. -/
def IsDSummable (E : Set X) (d : ℝ) : Prop :=
  ∫⁻ τ in Ioc (0 : ℝ) 1, coverNumber E τ * ENNReal.ofReal (τ ^ (d - 1)) < ∞

/-- **The (upper) box dimension** `α(E) = limsup_{τ → 0+} log N_E(τ)/(−log τ)` ([ABBDeSS12,
§2.3]), in `EReal`. -/
def upperBoxDim (E : Set X) : EReal :=
  limsup (fun τ : ℝ => ((Real.log (coverNumber E τ).toReal / -Real.log τ : ℝ) : EReal)) (𝓝[>] 0)

/-! ## Lemma 1 -/

/-- On `[t/2, t]`, `τ^{d−1} ≥ m_d t^{d−1}` with `m_d = min 1 (1/2)^{d−1}`. -/
private theorem rpow_ge_on_half {d t τ : ℝ} (ht : 0 < t) (h₁ : t / 2 ≤ τ) (h₂ : τ ≤ t) :
    min 1 ((1 / 2 : ℝ) ^ (d - 1)) * t ^ (d - 1) ≤ τ ^ (d - 1) := by
  have hτ : 0 < τ := by linarith
  have hx : τ ^ (d - 1) = (τ / t) ^ (d - 1) * t ^ (d - 1) := by
    rw [Real.div_rpow hτ.le ht.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
  rw [hx]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos ht _).le
  have hq₁ : 1 / 2 ≤ τ / t := by rw [le_div_iff₀ ht]; linarith
  have hq₂ : τ / t ≤ 1 := by rw [div_le_one ht]; exact h₂
  rcases le_or_gt 0 (d - 1) with he | he
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) hq₁ he)
  · exact (min_le_left _ _).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) hq₂ he.le)

/-- `c_d N_E(t) t^d ≤ ∫_{t/2}^t N_E(τ) τ^{d−1} dτ`, `c_d = ½ min 1 (1/2)^{d−1}`. -/
theorem coverNumber_mul_le_lintegral (E : Set X) (d : ℝ) {t : ℝ} (ht : 0 < t) :
    coverNumber E t * ENNReal.ofReal (min 1 ((1 / 2 : ℝ) ^ (d - 1)) / 2 * t ^ d) ≤
      ∫⁻ τ in Ioc (t / 2) t, coverNumber E τ * ENNReal.ofReal (τ ^ (d - 1)) := by
  have hm : 0 ≤ min 1 ((1 / 2 : ℝ) ^ (d - 1)) :=
    le_min zero_le_one (Real.rpow_nonneg (by norm_num) _)
  calc coverNumber E t * ENNReal.ofReal (min 1 ((1 / 2 : ℝ) ^ (d - 1)) / 2 * t ^ d)
      = ∫⁻ _ in Ioc (t / 2) t,
          coverNumber E t * ENNReal.ofReal (min 1 ((1 / 2 : ℝ) ^ (d - 1)) * t ^ (d - 1)) := by
        rw [setLIntegral_const, Real.volume_Ioc, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show t - t / 2 = t / 2 by ring, Real.rpow_sub_one ht.ne']
        field_simp
    _ ≤ ∫⁻ τ in Ioc (t / 2) t, coverNumber E τ * ENNReal.ofReal (τ ^ (d - 1)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
        exact mul_le_mul' (coverNumber_anti E hτ.2)
          (ENNReal.ofReal_le_ofReal (rpow_ge_on_half ht hτ.1.le hτ.2))

/-- **[ABBDeSS12, Lemma 1 (i)]**: a `d`-summable set, `d ≥ 0`, has box dimension `α(E) ≤ d`. -/
theorem upperBoxDim_le_of_isDSummable {E : Set X} {d : ℝ} (hd : 0 ≤ d) (hE : IsDSummable E d) :
    upperBoxDim E ≤ d := by
  set f : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator
    fun τ => coverNumber E τ * ENNReal.ofReal (τ ^ (d - 1)) with hf
  have hfi : ∫⁻ τ, f τ ≠ ∞ := by
    rw [hf, lintegral_indicator measurableSet_Ioc]; exact hE.ne
  set c : ℝ := min 1 ((1 / 2 : ℝ) ^ (d - 1)) / 2 with hc
  have hc0 : 0 < c := by
    rw [hc]; exact div_pos (lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)) two_pos
  have hvol : Tendsto (fun t : ℝ => volume (Ioc (0 : ℝ) t)) (𝓝[>] 0) (𝓝 0) := by
    simp only [Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hlim := tendsto_setLIntegral_zero hfi hvol
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∫⁻ τ in Ioc 0 t, f τ < ENNReal.ofReal c :=
    (tendsto_order.1 hlim).2 _ (ENNReal.ofReal_pos.2 hc0)
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t ht => ht.2
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev, hlt, hpos] with t hI ht1 ht0
  -- `c N(t) t^d ≤ ∫_{t/2}^t ≤ ∫₀ᵗ f < c`
  have hle : coverNumber E t * ENNReal.ofReal (c * t ^ d) < ENNReal.ofReal c := by
    refine lt_of_le_of_lt ?_ hI
    refine (coverNumber_mul_le_lintegral E d ht0).trans ?_
    refine (setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_).trans
      (lintegral_mono_set (Ioc_subset_Ioc_left (by linarith)))
    rw [hf, indicator_of_mem (show τ ∈ Ioc (0 : ℝ) 1 from ⟨by linarith [hτ.1], hτ.2.trans ht1.le⟩)]
  have hNtop : coverNumber E t ≠ ∞ := by
    intro h
    rw [h, ENNReal.top_mul (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hle
    exact not_top_lt hle
  set N := (coverNumber E t).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hreal : N * (c * t ^ d) < c := by
    have := hle
    rw [← ENNReal.ofReal_toReal hNtop, ← ENNReal.ofReal_mul hN0] at this
    exact (ENNReal.ofReal_lt_ofReal_iff hc0).1 this
  have hNt : N * t ^ d < 1 := by nlinarith [Real.rpow_pos_of_pos ht0 d]
  have hlog : 0 < -Real.log t := by
    have := Real.log_neg ht0 ht1; linarith
  refine EReal.coe_le_coe_iff.2 ((div_le_iff₀ hlog).2 ?_)
  rcases coverNumber_toReal_eq_zero_or_one_le E t with h0 | h1
  · rw [← hN] at h0; rw [h0, Real.log_zero]; positivity
  · rw [← hN] at h1
    have : Real.log (N * t ^ d) < 0 := Real.log_neg (by positivity) hNt
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos ht0 d).ne',
      Real.log_rpow ht0] at this
    linarith

/-- `∫_{(0, t]} τ^e dτ < ∞` for `e > −1`. -/
private theorem lintegral_Ioc_rpow_lt_top {e t : ℝ} (he : -1 < e) :
    ∫⁻ τ in Ioc (0 : ℝ) t, ENNReal.ofReal (τ ^ e) < ∞ :=
  ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) he).1).lintegral_lt_top

/-- **[ABBDeSS12, Lemma 1 (ii)]**: a compact set with box dimension `α(E) < d` is
`d`-summable. -/
theorem isDSummable_of_upperBoxDim_lt {E : Set X} (hE : IsCompact E) {d : ℝ}
    (hd : upperBoxDim E < d) : IsDSummable E d := by
  obtain ⟨d', hd', hd'd⟩ := EReal.lt_iff_exists_real_btwn.1 hd
  have hev := eventually_lt_of_limsup_lt hd' (by isBoundedDefault)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set t₀ : ℝ := min (u / 2) (1 / 2) with ht₀
  have ht₀0 : 0 < t₀ := lt_min (by linarith [hu.out]) (by norm_num)
  have ht₀1 : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht₀u : t₀ < u := (min_le_left _ _).trans_lt (by linarith [hu.out])
  have hd'' : d' < d := EReal.coe_lt_coe_iff.1 hd'd
  -- near `0`: `N(τ) τ^{d−1} ≤ τ^{d − d' − 1}`
  have hnear : ∫⁻ τ in Ioc (0 : ℝ) t₀, coverNumber E τ * ENNReal.ofReal (τ ^ (d - 1)) < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_)
      (lintegral_Ioc_rpow_lt_top (e := d - d' - 1) (t := t₀) (by linarith))
    have hτ0 := hτ.1
    have hτ1 : τ < 1 := hτ.2.trans_lt ht₀1
    have hratio : Real.log (coverNumber E τ).toReal / -Real.log τ < d' :=
      EReal.coe_lt_coe_iff.1 (hsub ⟨hτ0, hτ.2.trans_lt ht₀u⟩)
    have hlog : 0 < -Real.log τ := by have := Real.log_neg hτ0 hτ1; linarith
    have hNtop := (coverNumber_lt_top hE hτ0).ne
    set N := (coverNumber E τ).toReal with hN
    have hNle : N ≤ τ ^ (-d') := by
      rcases coverNumber_toReal_eq_zero_or_one_le E τ with h0 | h1
      · rw [← hN] at h0; rw [h0]; positivity
      · rw [← hN] at h1
        have := (div_lt_iff₀ hlog).1 hratio
        have hl : Real.log N ≤ Real.log (τ ^ (-d')) := by
          rw [Real.log_rpow hτ0]; linarith
        exact (Real.log_le_log_iff (by linarith) (by positivity)).1 hl
    rw [← ENNReal.ofReal_toReal hNtop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hN, show d - d' - 1 = -d' + (d - 1) by ring, Real.rpow_add hτ0]
    exact mul_le_mul_of_nonneg_right hNle (Real.rpow_nonneg hτ0.le _)
  -- away from `0`: `N(τ) ≤ N(t₀)` and `τ^{d−1}` is bounded
  have hfar : ∫⁻ τ in Ioc t₀ 1, coverNumber E τ * ENNReal.ofReal (τ ^ (d - 1)) < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun τ hτ =>
      mul_le_mul' (coverNumber_anti E hτ.1.le)
        (ENNReal.ofReal_le_ofReal (show τ ^ (d - 1) ≤ t₀ ^ (d - 1) + 1 ^ (d - 1) from ?_))) ?_
    · have hτ0 : 0 < τ := ht₀0.trans hτ.1
      rcases le_or_gt 0 (d - 1) with he | he
      · have := Real.rpow_le_rpow hτ0.le hτ.2 he
        linarith [Real.rpow_nonneg ht₀0.le (d - 1)]
      · have := Real.rpow_le_rpow_of_nonpos ht₀0 hτ.1.le he.le
        linarith [Real.rpow_nonneg zero_le_one (d - 1)]
    · rw [setLIntegral_const, Real.volume_Ioc]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (coverNumber_lt_top hE ht₀0)
        ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  unfold IsDSummable
  rw [← Ioc_union_Ioc_eq_Ioc ht₀0.le ht₀1.le]
  exact lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.2 ⟨hnear, hfar⟩)

/-- **[ABBDeSS12, Lemma 1 (iii)]**: a `d`-summable set is `(d + ε)`-summable, `ε ≥ 0`. -/
theorem IsDSummable.add {E : Set X} {d ε : ℝ} (hE : IsDSummable E d) (hε : 0 ≤ ε) :
    IsDSummable E (d + ε) := by
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_) hE
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  exact Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ.2 (by linarith)

theorem IsDSummable.mono {E : Set X} {d d' : ℝ} (hE : IsDSummable E d) (h : d ≤ d') :
    IsDSummable E d' := by
  simpa using hE.add (sub_nonneg.2 h)

/-! ## Lower Ahlfors–David regularity -/

section ADRegular

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Lower Ahlfors–David regularity** ([ABBDeSS12, (1)], after Abreu Blaya–Bory Reyes–Moreno
García): `c r^s ≤ μ(Γ ∩ B(u, r))` for all `u ∈ Γ` and `0 < r ≤ |Γ|`, `B(u, r)` the closed ball. -/
def IsLowerADRegular (μ : Measure X) (s c : ℝ) (Γ : Set X) : Prop :=
  ∀ u ∈ Γ, ∀ r : ℝ, 0 < r → r ≤ diam Γ → ENNReal.ofReal (c * r ^ s) ≤ μ (Γ ∩ closedBall u r)

/-- A finite `τ`-separated subset of `Γ` has at most `μ(Γ)/(c (τ/2)^s)` points: the closed balls
of radius `τ/2` about its points are disjoint. -/
private theorem card_mul_le_measure {μ : Measure X} {s c : ℝ} {Γ : Set X} (hΓ : MeasurableSet Γ)
    (hAD : IsLowerADRegular μ s c Γ) {τ : ℝ} (hτ : 0 < τ) (hτd : τ / 2 ≤ diam Γ)
    {F : Finset X} (hF : (F : Set X) ⊆ Γ) (hsep : IsSeparated (ENNReal.ofReal τ) (F : Set X)) :
    (F.card : ℝ≥0∞) * ENNReal.ofReal (c * (τ / 2) ^ s) ≤ μ Γ := by
  have hdisj : (F : Set X).PairwiseDisjoint fun u => Γ ∩ closedBall u (τ / 2) := by
    intro u hu v hv huv
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h : ENNReal.ofReal τ < edist u v := hsep hu hv huv
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτ.le] at h
    have a : dist x u ≤ τ / 2 := hx.2
    have b : dist x v ≤ τ / 2 := hx'.2
    have := dist_triangle_right u v x
    rw [dist_comm u x, dist_comm v x] at this
    linarith
  calc (F.card : ℝ≥0∞) * ENNReal.ofReal (c * (τ / 2) ^ s)
      = ∑ _u ∈ F, ENNReal.ofReal (c * (τ / 2) ^ s) := by simp
    _ ≤ ∑ u ∈ F, μ (Γ ∩ closedBall u (τ / 2)) :=
        Finset.sum_le_sum fun u hu => hAD u (hF hu) _ (by positivity) hτd
    _ = μ (⋃ u ∈ F, Γ ∩ closedBall u (τ / 2)) :=
        (measure_biUnion_finset hdisj fun u _ => hΓ.inter isClosed_closedBall.measurableSet).symm
    _ ≤ μ Γ := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)

/-- `a K ≤ x` for `a ∈ ℕ∞` as soon as `k K ≤ x` for every natural `k ≤ a`. -/
private theorem enat_mul_le_of_forall {a : ℕ∞} {K x : ℝ≥0∞}
    (h : ∀ k : ℕ, (k : ℕ∞) ≤ a → (k : ℝ≥0∞) * K ≤ x) : (a : ℝ≥0∞) * K ≤ x := by
  induction a using ENat.recTopCoe with
  | coe k => simpa using h k le_rfl
  | top =>
    rcases eq_or_ne K 0 with rfl | hK
    · simp
    rcases eq_or_ne x ∞ with rfl | hx
    · exact le_top
    exfalso
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hx hK).ne
    have := h k le_top
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hK) (Or.inr hx)] at this
    exact absurd hk (not_lt.2 this)

/-- **The packing bound of the proof of [ABBDeSS12, Lemma 3]**: for `Γ` lower Ahlfors–David
regular, `N_Γ(τ) c (τ/2)^s ≤ μ(Γ)` for `0 < τ ≤ 2|Γ|` (through the packing number, the largest
number of disjoint `τ/2`-balls centred in `Γ`). -/
theorem coverNumber_mul_le_measure {μ : Measure X} {s c : ℝ} {Γ : Set X} (hΓ : MeasurableSet Γ)
    (hAD : IsLowerADRegular μ s c Γ) {τ : ℝ} (hτ : 0 < τ) (hτd : τ / 2 ≤ diam Γ) :
    coverNumber Γ τ * ENNReal.ofReal (c * (τ / 2) ^ s) ≤ μ Γ := by
  refine (mul_le_mul_left (ENat.toENNReal_mono ((externalCoveringNumber_le_coveringNumber _ _).trans
    (coveringNumber_le_packingNumber _ _))) _).trans (enat_mul_le_of_forall fun k hk => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  -- a separated subset with at least `k` points, then `k` of them
  have hlt : ((k - 1 : ℕ) : ℕ∞) < packingNumber τ.toNNReal Γ :=
    lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hk0 one_pos) hk
  simp only [packingNumber, lt_iSup_iff] at hlt
  obtain ⟨C, hCΓ, hsep, hC⟩ := hlt
  have hkC : (k : ℕ∞) ≤ C.encard := by
    have := Order.add_one_le_of_lt hC
    rwa [show ((k - 1 : ℕ) : ℕ∞) + 1 = k by norm_cast; omega] at this
  obtain ⟨t, htC, htk⟩ := Set.exists_subset_encard_eq hkC
  have htf : t.Finite := Set.finite_of_encard_eq_coe htk
  have hcard : htf.toFinset.card = k := by
    have := htf.encard_eq_coe_toFinset_card
    rw [htk] at this; exact_mod_cast this.symm
  have hsep' : IsSeparated (ENNReal.ofReal τ) (htf.toFinset : Set X) := by
    rw [Set.Finite.coe_toFinset]; exact hsep.mono htC
  have := card_mul_le_measure hΓ hAD hτ hτd (F := htf.toFinset) (by simpa using htC.trans hCΓ)
    hsep'
  rwa [hcard] at this

/-- **[ABBDeSS12, proof of Lemma 3]**: `N_Γ(τ) ≤ 2^s μ(Γ) τ^{−s}/c` for `0 < τ ≤ 2|Γ|`, `Γ` lower
Ahlfors–David regular with `c > 0`, `μ(Γ) < ∞`. -/
theorem coverNumber_le_of_isLowerADRegular {μ : Measure X} {s c : ℝ} {Γ : Set X}
    (hΓ : MeasurableSet Γ) (hAD : IsLowerADRegular μ s c Γ) (hc : 0 < c) (hμ : μ Γ ≠ ∞)
    {τ : ℝ} (hτ : 0 < τ) (hτd : τ / 2 ≤ diam Γ) :
    coverNumber Γ τ ≤ ENNReal.ofReal (2 ^ s * (μ Γ).toReal / c * τ ^ (-s)) := by
  have h := coverNumber_mul_le_measure hΓ hAD hτ hτd
  have hK : 0 < c * (τ / 2) ^ s := by positivity
  have hNtop : coverNumber Γ τ ≠ ∞ := by
    intro h'
    rw [h', ENNReal.top_mul (ENNReal.ofReal_pos.2 hK).ne'] at h
    exact hμ (top_le_iff.1 h)
  rw [← ENNReal.ofReal_toReal hNtop, ← ENNReal.ofReal_toReal hμ,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
  rw [← ENNReal.ofReal_toReal hNtop]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.div_rpow hτ.le zero_le_two] at h
  rw [Real.rpow_neg hτ.le]
  have h2 : 0 < (2 : ℝ) ^ s := by positivity
  have hτs : 0 < τ ^ s := by positivity
  calc (coverNumber Γ τ).toReal = (coverNumber Γ τ).toReal * (c * (τ ^ s / 2 ^ s)) *
        (2 ^ s / c * (τ ^ s)⁻¹) := by field_simp
    _ ≤ (μ Γ).toReal * (2 ^ s / c * (τ ^ s)⁻¹) := by gcongr
    _ = 2 ^ s * (μ Γ).toReal / c * (τ ^ s)⁻¹ := by ring

omit [OpensMeasurableSpace X] in
/-- **[ABBDeSS12, proof of Theorem 3, (i)]**: for `Γ` lower Ahlfors–David regular of dimension
`s > 0` with `c > 0`, `μ(Γ) < ∞`: `c |Γ|^s ≤ μ(Γ)`, so `|Γ| ≤ (μ(Γ)/c)^{1/s}`. -/
theorem diam_le_of_isLowerADRegular {μ : Measure X} {s c : ℝ} {Γ : Set X}
    (hAD : IsLowerADRegular μ s c Γ) (hc : 0 < c) (hμ : μ Γ ≠ ∞) (hs : 0 < s) :
    diam Γ ≤ (1 / c * (μ Γ).toReal) ^ (1 / s) := by
  have hD0 : 0 ≤ diam Γ := diam_nonneg
  rcases hD0.eq_or_lt with h0 | hDpos
  · rw [← h0]; positivity
  obtain ⟨u, hu⟩ : Γ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hDpos
  have h := (hAD u hu (diam Γ) hDpos le_rfl).trans (measure_mono inter_subset_left)
  rw [ENNReal.ofReal_le_iff_le_toReal hμ] at h
  have hDm : diam Γ ^ s ≤ 1 / c * (μ Γ).toReal := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]; linarith
  calc diam Γ = (diam Γ ^ s) ^ (1 / s) := by
        rw [← Real.rpow_mul hD0, mul_one_div_cancel hs.ne', Real.rpow_one]
    _ ≤ (1 / c * (μ Γ).toReal) ^ (1 / s) :=
        Real.rpow_le_rpow (by positivity) hDm (by positivity)

/-- **[ABBDeSS12, Lemma 3], first part**: a compact `Γ`, lower Ahlfors–David regular of dimension
`s ≥ 0` with `c > 0` and `μ(Γ) < ∞`, is `(s + ε)`-summable for every `ε > 0`. -/
theorem isDSummable_of_isLowerADRegular {μ : Measure X} {s c : ℝ} {Γ : Set X} (hΓc : IsCompact Γ)
    (hΓ : MeasurableSet Γ) (hAD : IsLowerADRegular μ s c Γ) (hc : 0 < c) (hμ : μ Γ ≠ ∞) (hs : 0 ≤ s) {ε : ℝ}
    (hε : 0 < ε) : IsDSummable Γ (s + ε) := by
  set A : ℝ := 2 ^ s * (μ Γ).toReal / c with hA
  have hA0 : 0 ≤ A := by positivity
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_)
    (lt_of_le_of_lt (lintegral_const_mul' (ENNReal.ofReal (A + 1)) _ ENNReal.ofReal_ne_top).le
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_rpow_lt_top (e := ε - 1)
        (t := 1) (by linarith))))
  have hτ0 := hτ.1
  have hpow : τ ^ (s + ε - 1) = τ ^ s * τ ^ (ε - 1) := by
    rw [← Real.rpow_add hτ0]; ring_nf
  have hτs : τ ^ s ≤ 1 := Real.rpow_le_one hτ0.le hτ.2 hs
  rw [← ENNReal.ofReal_mul (by positivity)]
  rcases le_or_gt (τ / 2) (diam Γ) with hτd | hτd
  · refine (mul_le_mul_left (coverNumber_le_of_isLowerADRegular hΓ hAD
      hc hμ hτ0 hτd) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hpow, ← mul_assoc, ← hA, mul_assoc A, ← Real.rpow_add hτ0, neg_add_cancel,
      Real.rpow_zero, mul_one]
    nlinarith [Real.rpow_nonneg hτ0.le (ε - 1)]
  · have hN : coverNumber Γ τ ≤ 1 := by
      have h1 : externalCoveringNumber τ.toNNReal Γ ≤ 1 := by
        refine externalCoveringNumber_le_one_of_ediam_le (ediam_le fun x hx y hy => ?_)
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal
          ((dist_le_diam_of_mem hΓc.isBounded hx hy).trans (by linarith))
      simpa [coverNumber] using ENat.toENNReal_le.2 h1
    refine (mul_le_mul_left hN _).trans ?_
    rw [one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hpow]
    nlinarith [Real.rpow_nonneg hτ0.le (ε - 1), Real.rpow_nonneg hτ0.le s]

end ADRegular

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import CliffordAnalysis.Hardy.MultipleTaylor

/-!
# Uniqueness of the multiple Laurent series

[BDS82, 12.2.3, p. 93] closes the multiple Laurent series with "It can be shown that this
multiple Laurent series is unique", without proof. The multiple Laurent series of
`Hardy/MultipleTaylor.lean` is `∑_α x^α a_α + ∑_p W_p(x) μ_p`: the first a multiple power series
in the real variables, the second indexed by the terms `p` of the kernel expansion, `W_p(x)` the
kernel coefficients at `x`, homogeneous of degree `−(n + k)` for `p` of degree `k`.

* `laurent_coeff_eq_zero_of_Ioo` — **Laurent coefficients from an interval**: if
  `∑ₖ pₖ tᵏ + t^{−n} ∑ₖ qₖ t^{−k} = 0` for `t` in an interval `(a, b)`, `0 < a`, `n ≥ 1`, both
  series absolutely convergent there, then all `pₖ` and `qₖ` vanish.
* `kerCoef_mul_smul` — `W_p(tx) = t^{−(n + k)} W_p(x)`, `t > 0`, `k` the degree of `p`;
  `finite_kerDeg_fiber` — there are finitely many `p` of degree `k`.
* `laurentOuterDegreePart` — the degree-`k` part `∑_{|p| = k} W_p(x) μ_p` of the outer series, a
  finite sum, homogeneous of degree `−(n + k)` (`laurentOuterDegreePart_smul`).
* `eq_zero_of_multipleLaurent_eq_zero`, `eq_of_multipleLaurent_eq` — **the multiple Laurent
  series is unique** [BDS82, 12.2.3, p. 93], `n ≥ 1`: if two multiple Laurent series, absolutely
  convergent in an open shell `ρ₁ < |x| < ρ₂`, agree there, then their coefficients `a_α` agree,
  and so do the degree-`k` parts of their outer series, everywhere off the origin.
* `eq_cauchyMultiCoeff_of_multipleLaurent` — so any multiple Laurent series of a monogenic `f` in
  the shell `(√2 + 1) R₁ < |x| < (√2 − 1) R₂` is the one constructed in
  `eq_tsum_monomialPow_smul_add_tsum_kerCoef_smul`, coefficients and outer degree parts.

## The argument

Along the ray `t ↦ tx`, `x` in the shell, the series regroup by degree
(`hasSum_smul_tsum_fiber`) into the Laurent series `∑ₖ tᵏ Pₖ(x) + ∑ₖ t^{−(n+k)} Qₖ(x)` in `t`,
`Pₖ` the degree-`k` part of the inner series and `Qₖ` that of the outer one, for `t` in an
interval around `1`. After a functional, the complex extension `F(z) + z^{−n} G(1/z)` is analytic
on an annulus and vanishes on a real segment, so on the annulus (identity theorem; the annulus is
the image of `(a', b') × ℝ` in polar coordinates). Then `F` inside and `−z^{−n} G(1/z)` outside
glue to a bounded entire function, constant by Liouville and tending to `0` at infinity, so
`F = G = 0`, and the coefficients vanish by `eq_of_hasSum_pow_smul`. Homogeneity carries
`Pₖ = 0`, `Qₖ = 0` from the shell to every `x ≠ 0`, and the coefficients of a homogeneous
polynomial function are unique (`eq_of_multiDegreePart_eq`).

The individual `μ_p` are not unique: words differing by a permutation of their letters give the
same `W_p`, so only the degree-`k` sums are determined. Likewise the source sums over ordered
tuples `(l₁, …, lₖ)`, and coefficients of permuted tuples cannot be told apart; uniqueness is read
as uniqueness of the series term by degree.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Set

namespace CliffordAnalysis

/-! ## Laurent series in one real variable -/

/-- A real power series bounded on a closed disc: `‖∑ₖ cₖ zᵏ‖ ≤ ∑ₖ |cₖ| Rᵏ` for `‖z‖ ≤ R`. -/
theorem norm_tsum_ofReal_mul_pow_le {c : ℕ → ℝ} {R : ℝ} (hs : Summable fun k => |c k| * R ^ k)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖∑' k, (c k : ℂ) * z ^ k‖ ≤ ∑' k, |c k| * R ^ k := by
  have hb : ∀ k, ‖(c k : ℂ) * z ^ k‖ ≤ |c k| * R ^ k := fun k => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) (abs_nonneg _)
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs)).trans
    (Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs) hs)

/-- A real power series with `∑ₖ |cₖ| Rᵏ < ∞` is complex analytic on the disc of radius `R`. -/
theorem analyticOnNhd_tsum_ofReal_mul_pow {c : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hs : Summable fun k => |c k| * R ^ k) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' k, (c k : ℂ) * z ^ k) (Metric.ball 0 R) := by
  set P := FormalMultilinearSeries.ofScalars ℂ (fun k => (c k : ℂ))
  have hrad : (R.toNNReal : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_summable ?_
    simpa [P, FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hR.le] using hs
  have hpos : 0 < P.radius := lt_of_lt_of_le (by simpa using hR) hrad
  have h := (P.hasFPowerSeriesOnBall hpos).analyticOnNhd
  have heq : P.sum = fun z : ℂ => ∑' k, (c k : ℂ) * z ^ k := by
    funext z
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
    simp [smul_eq_mul]
  rw [heq] at h
  intro z hz
  refine h z ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ hrad
  rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm,
    Real.coe_toNNReal _ hR.le]
  exact hz

open Complex in
/-- **Laurent coefficients from a real interval**: if `∑ₖ pₖ tᵏ + t^{−n} ∑ₖ qₖ t^{−k} = 0` for every
`t ∈ (a, b)`, `0 < a`, `n ≥ 1`, both series absolutely convergent there, then `pₖ = qₖ = 0`. The
complex extension `F(z) + z^{−n} G(1/z)` vanishes on the annulus `a' < |z| < b'` (identity theorem),
so `F` and `−z^{−n} G(1/z)` glue to a bounded entire function, constant by Liouville, and `0` since
`z^{−n} G(1/z) → 0` at infinity. -/
theorem laurent_coeff_eq_zero_of_Ioo {p q : ℕ → ℝ} {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hp : ∀ t ∈ Ioo a b, Summable fun k => |p k| * t ^ k)
    (hq : ∀ t ∈ Ioo a b, Summable fun k => |q k| * (t⁻¹) ^ k)
    (h : ∀ t ∈ Ioo a b, ∑' k, p k * t ^ k + (t ^ n)⁻¹ * ∑' k, q k * t⁻¹ ^ k = 0) :
    ∀ k, p k = 0 ∧ q k = 0 := by
  obtain ⟨a', ha'⟩ : ∃ a', a' = (2 * a + b) / 3 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = (a + 2 * b) / 3 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (a + b) / 2 := ⟨_, rfl⟩
  have ha'0 : 0 < a' := by rw [ha']; linarith
  have hc0 : 0 < c := by rw [hc]; linarith
  have hca : a' < c := by rw [ha', hc]; linarith
  have hcb : c < b' := by rw [hb', hc]; linarith
  have ha'I : a' ∈ Ioo a b := ⟨by rw [ha']; linarith, by rw [ha']; linarith⟩
  have hb'I : b' ∈ Ioo a b := ⟨by rw [hb']; linarith, by rw [hb']; linarith⟩
  have hcI : c ∈ Ioo a b := ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩
  set F : ℂ → ℂ := fun z => ∑' k, (p k : ℂ) * z ^ k
  set G : ℂ → ℂ := fun z => ∑' k, (q k : ℂ) * z ^ k
  have hFa := analyticOnNhd_tsum_ofReal_mul_pow (by linarith) (hp b' hb'I)
  have hGa := analyticOnNhd_tsum_ofReal_mul_pow (inv_pos.2 ha'0) (hq a' ha'I)
  set A : Set ℂ := {z | a' < ‖z‖ ∧ ‖z‖ < b'}
  set H : ℂ → ℂ := fun z => F z + (z ^ n)⁻¹ * G z⁻¹
  have hHa : AnalyticOnNhd ℂ H A := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (ha'0.trans hz.1)
    refine (hFa z (by simpa using hz.2)).add
      (((analyticAt_id.pow n).inv (pow_ne_zero n hz0)).mul ?_)
    refine AnalyticAt.comp (g := G) (f := fun z : ℂ => z⁻¹) (hGa _ ?_) (analyticAt_inv hz0)
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_strictAnti₀ ha'0 hz.1
  -- the annulus is preconnected
  have hAS : A = (fun x : ℝ × ℝ => (x.1 : ℂ) * exp (x.2 * I)) '' (Ioo a' b' ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      have : ‖(x.1 : ℂ) * exp (x.2 * I)‖ = x.1 := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (ha'0.trans hx.1)]
      simp only [A, mem_ofPred_eq, this]
      exact hx
  have hApc : IsPreconnected A := by
    rw [hAS]
    refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
    fun_prop
  have hHreal : ∀ t : ℝ, t ∈ Ioo a b → H t = 0 := fun t ht => by
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) (h t ht)
    simp only [ofReal_add, ofReal_mul, ofReal_inv, ofReal_pow, ofReal_tsum, ofReal_zero] at h1
    simpa [H, F, G] using h1
  have hcA : (c : ℂ) ∈ A := by
    simp only [A, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    exact ⟨hca, hcb⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (c : ℂ), H z = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
      continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        fun t ht => fun h' => ht (ofReal_injective h')
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hcI.1 hcI.2)] with t ht
    exact hHreal t ht
  have hH0 := hHa.eqOn_zero_of_preconnected_of_frequently_eq_zero hApc hcA hfreq
  have hFG : ∀ z, a' < ‖z‖ → ‖z‖ < b' → F z = -((z ^ n)⁻¹ * G z⁻¹) := fun z h1 h2 =>
    eq_neg_of_add_eq_zero_left (hH0 ⟨h1, h2⟩)
  -- the glued function
  set Φ : ℂ → ℂ := fun z => if ‖z‖ < c then F z else -((z ^ n)⁻¹ * G z⁻¹) with hΦ
  have hΦF : ∀ z, ‖z‖ < b' → Φ z = F z := fun z hz => by
    by_cases h' : ‖z‖ < c
    · simp only [hΦ, h', ↓reduceIte]
    · simp only [hΦ, h', ↓reduceIte]
      exact (hFG z (by linarith [not_lt.1 h']) hz).symm
  have hΦG : ∀ z, a' < ‖z‖ → Φ z = -((z ^ n)⁻¹ * G z⁻¹) := fun z hz => by
    by_cases h' : ‖z‖ < c
    · simp only [hΦ, h', ↓reduceIte]
      exact hFG z hz (h'.trans hcb)
    · simp only [hΦ, h', ↓reduceIte]
  have hdiff : Differentiable ℂ Φ := by
    intro z
    by_cases hz : ‖z‖ < b'
    · have hev : Φ =ᶠ[𝓝 z] F := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
        exact hΦF w hw
      exact ((hFa z (by simpa using hz)).differentiableAt).congr_of_eventuallyEq hev
    · have hz' : a' < ‖z‖ := by linarith [not_lt.1 hz]
      have hz0 : z ≠ 0 := norm_pos_iff.1 (ha'0.trans hz')
      have hev : Φ =ᶠ[𝓝 z] fun w => -((w ^ n)⁻¹ * G w⁻¹) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with w hw
        exact hΦG w hw
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      refine ((((differentiableAt_id.pow n).inv (pow_ne_zero n hz0))).mul ?_).neg
      refine DifferentiableAt.comp (g := G) (f := fun z : ℂ => z⁻¹) z ?_
        (differentiableAt_inv hz0)
      refine (hGa _ ?_).differentiableAt
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact inv_strictAnti₀ ha'0 hz'
  -- the bounds
  have hpc := hp c hcI
  have hqc := hq c hcI
  have hGb : ∀ w : ℂ, ‖w‖ ≤ c⁻¹ → ‖G w‖ ≤ ∑' k, |q k| * c⁻¹ ^ k := fun w hw =>
    norm_tsum_ofReal_mul_pow_le hqc hw
  have hbdd : Bornology.IsBounded (range Φ) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max (∑' k, |p k| * c ^ k) ((c ^ n)⁻¹ * ∑' k, |q k| * c⁻¹ ^ k), ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases h' : ‖z‖ < c
    · simp only [hΦ, h', ↓reduceIte]
      exact (norm_tsum_ofReal_mul_pow_le hpc h'.le).trans (le_max_left _ _)
    · simp only [hΦ, h', ↓reduceIte, norm_neg, norm_mul, norm_inv, norm_pow]
      have hcz : c ≤ ‖z‖ := not_lt.1 h'
      refine le_trans (mul_le_mul ?_ (hGb _ ?_) (norm_nonneg _) (by positivity)) (le_max_right _ _)
      · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc0.le hcz n)
      · rw [norm_inv]; exact inv_anti₀ hc0 hcz
  have hconst : ∀ z, Φ z = Φ 0 := fun z => hdiff.apply_eq_apply_of_bounded hbdd z 0
  -- the inner coefficients
  have hFr : ∀ t : ℝ, F t = ((∑' k, p k * t ^ k : ℝ) : ℂ) := fun t => by
    simp only [F, ofReal_tsum, ofReal_mul, ofReal_pow]
  have hGr : ∀ t : ℝ, G t = ((∑' k, q k * t ^ k : ℝ) : ℂ) := fun t => by
    simp only [G, ofReal_tsum, ofReal_mul, ofReal_pow]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, Φ 0 = κ := ⟨_, (hconst ((c / 2 : ℝ) : ℂ)).symm.trans
    ((hΦF _ (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)).trans
      (hFr _))⟩
  have hpκ : ∀ t ∈ Ioo 0 c, ∑' k, p k * t ^ k = κ := fun t ht => by
    have h1 := (hΦF t (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; linarith [ht.2])).symm.trans
      ((hconst t).trans hκ)
    rw [hFr] at h1
    exact_mod_cast h1
  have hbound : ∀ {u : ℕ → ℝ} {s : ℝ}, 0 < s → Summable (fun k => |u k| * s ^ k) →
      ∀ j, ‖u j‖ ≤ (∑' k, |u k| * s ^ k) * s⁻¹ ^ j := fun {u s} hs hsum j => by
    rw [Real.norm_eq_abs, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hsum.le_tsum j fun k _ => by positivity
  have hsumR : ∀ {u : ℕ → ℝ} {s : ℝ}, Summable (fun k => |u k| * s ^ k) → ∀ R, 0 < R → R < s →
      Summable fun j => R ^ j • u j := fun {u s} hsum R hR hRs => by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsum)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hR, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRs.le j) (abs_nonneg _)
  have hp' := eq_of_hasSum_pow_smul (a := p) (b := κ) (k := 0) (ρ := c) hc0
    (inv_nonneg.2 (by linarith)) (hbound (by linarith) (hp b' hb'I)) fun R hR hRc => by
      have hs := hsumR (hp b' hb'I) R hR (hRc.trans hcb)
      convert hs.hasSum using 1
      rw [pow_zero, one_smul, ← hpκ R ⟨hR, hRc⟩]
      exact tsum_congr fun j => by rw [smul_eq_mul, mul_comm]
  -- the outer coefficients
  have hqκ : ∀ s ∈ Ioo 0 c⁻¹, -(s ^ n * ∑' k, q k * s ^ k) = κ := fun s hs => by
    have hs0 := hs.1
    have hz : a' < ‖((s : ℂ))⁻¹‖ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      exact hca.trans ((lt_inv_comm₀ hs0 hc0).1 hs.2)
    have h1 := (hΦG _ hz).symm.trans ((hconst _).trans hκ)
    rw [inv_inv, inv_pow, inv_inv, hGr] at h1
    exact_mod_cast h1
  have hκ0 : κ = 0 := by
    have hle : ∀ s ∈ Ioo 0 c⁻¹, |κ| ≤ s ^ n * ∑' k, |q k| * c⁻¹ ^ k := fun s hs => by
      rw [← hqκ s hs, abs_neg, abs_mul, abs_pow, abs_of_pos hs.1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity [hs.1])
      have := hGb s (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2.le)
      rwa [hGr, Complex.norm_real, Real.norm_eq_abs] at this
    have hlim : Tendsto (fun s : ℝ => s ^ n * ∑' k, |q k| * c⁻¹ ^ k) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_pow n).mul (continuous_const (y := ∑' k, |q k| * c⁻¹ ^ k))).tendsto'
        (0 : ℝ) 0 (by simp [zero_pow hn.ne'])
      exact this.mono_left nhdsWithin_le_nhds
    have h0 : |κ| ≤ 0 := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hc0)] with s hs
      exact hle s hs)
    exact abs_nonpos_iff.1 h0
  have hq' := eq_of_hasSum_pow_smul (a := q) (b := 0) (k := 0) (ρ := c⁻¹) (inv_pos.2 hc0)
    ha'0.le (by simpa using hbound (inv_pos.2 ha'0) (hq a' ha'I)) fun R hR hRc => by
      have hs := hsumR (hq c hcI) R hR hRc
      convert hs.hasSum using 1
      have h1 := hqκ R ⟨hR, hRc⟩
      rw [hκ0, neg_eq_zero, mul_eq_zero] at h1
      rw [smul_zero, ← h1.resolve_left (pow_ne_zero n hR.ne')]
      exact tsum_congr fun j => by rw [smul_eq_mul, mul_comm]
  intro k
  refine ⟨?_, by simpa using hq' k⟩
  rw [hp' k]
  split_ifs <;> simp [hκ0]

/-! ## Homogeneity of the kernel coefficients -/

section Kernel

variable {N : ℕ}

/-- The letters scale: `c_a(tr, ty) = t^{−e(a)} c_a(r, y)`, `e(a)` the exponent of the letter. -/
theorem letterCoef_mul_smul {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (y : EuclideanPoint N)
    (a : Fin N × Bool) : letterCoef (t * r) (t • y) a = (t ^ letterExp a)⁻¹ * letterCoef r y a := by
  unfold letterCoef letterExp
  split_ifs
  · field_simp
  · simp only [Pi.smul_apply, smul_eq_mul, pow_one]
    field_simp

/-- The degree of a word is the sum of the exponents of its letters. -/
theorem sum_wordDeg {j : ℕ} (s : Fin j → Fin N × Bool) :
    ∑ i, wordDeg s i = ∑ m, letterExp (s m) := by
  unfold wordDeg
  rw [Finset.sum_comm]
  simp

/-- The degree of a term of the kernel expansion. -/
theorem sum_kerDeg (l : Fin N) (ι : KerIndex N) :
    ∑ i, kerDeg l ι i = ∑ m, letterExp (ι.2.2 m) + if ι.1 then 1 else 0 := by
  simp only [kerDeg, Pi.add_apply, Finset.sum_add_distrib, sum_wordDeg]
  split_ifs <;> simp

/-- A word of length `j` has degree at least `j`. -/
theorem le_sum_kerDeg (l : Fin N) (ι : KerIndex N) : ι.2.1 ≤ ∑ i, kerDeg l ι i := by
  rw [sum_kerDeg]
  have h : ι.2.1 ≤ ∑ m, letterExp (ι.2.2 m) := by
    calc ι.2.1 = ∑ _m : Fin ι.2.1, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun m _ => by unfold letterExp; split_ifs <;> norm_num
  omega

/-- **There are finitely many terms of each degree** in the kernel expansion. -/
theorem finite_kerDeg_fiber (k : ℕ) :
    {p : Fin N × KerIndex N | ∑ i, kerDeg p.1 p.2 i = k}.Finite := by
  refine (Set.Finite.biUnion (Finset.range (k + 1)).finite_toSet fun j _ =>
    Set.finite_range (fun q : Fin N × Bool × (Fin j → Fin N × Bool) =>
      ((q.1, q.2.1, ⟨j, q.2.2⟩) : Fin N × KerIndex N))).subset ?_
  rintro ⟨l, b, j, s⟩ hp
  simp only [Set.mem_iUnion, Set.mem_range, Finset.coe_range, Set.mem_Iio]
  refine ⟨j, ?_, ⟨(l, b, s), rfl⟩⟩
  have h := le_sum_kerDeg l (b, ⟨j, s⟩)
  have hp' : ∑ i, kerDeg l (b, ⟨j, s⟩) i = k := hp
  simp only at h
  omega

end Kernel

variable {n : ℕ}

/-- **The kernel coefficients are homogeneous**: `W_p(tx) = t^{−(n + k)} W_p(x)` for `t > 0`,
`k` the degree of `p`, in `ℝ^{n+1}`, the radius scaling with the point. -/
theorem kerCoef_mul_smul (l : Fin (n + 1)) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (y : EuclideanPoint (n + 1)) (ι : KerIndex (n + 1)) :
    kerCoef l (t * r) (t • y) ι = (t ^ (n + ∑ i, kerDeg l ι i))⁻¹ * kerCoef l r y ι := by
  obtain ⟨b, j, s⟩ := ι
  have hrp : ((t * r) ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) =
      (t ^ (n + 1))⁻¹ * (r ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
      show ((2 : ℕ) : ℝ) * (-((n + 1 : ℕ) : ℝ) / 2) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg ht.le, Real.rpow_natCast]
  have hprod : ∏ m, letterCoef (t * r) (t • y) (s m) =
      (t ^ ∑ m, letterExp (s m))⁻¹ * ∏ m, letterCoef r y (s m) := by
    simp only [letterCoef_mul_smul hr ht, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Finset.prod_pow_eq_pow_sum]
  simp only [kerCoef, hrp, hprod, sum_kerDeg]
  have ht0 : t ≠ 0 := ht.ne'
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul, add_zero]
    field_simp
    ring
  · simp only [↓reduceIte]
    field_simp
    ring

/-! ## The degree parts of the outer series -/

/-- The degree-`k` part `∑_{|p| = k} W_p(x) μ_p` of the outer series of a multiple Laurent series, a
finite sum (`finite_kerDeg_fiber`), homogeneous of degree `−(n + k)`. -/
def laurentOuterDegreePart
    (μ : Fin (n + 1) × KerIndex (n + 1) → EuclideanCliffordCoordinates (n + 1)) (k : ℕ)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  ∑' p : {p : Fin (n + 1) × KerIndex (n + 1) // ∑ i, kerDeg p.1 p.2 i = k},
    kerCoef p.1.1 (euclideanNorm x) x p.1.2 • μ p.1

/-- The degree-`k` part of the outer series is homogeneous of degree `−(n + k)`. -/
theorem laurentOuterDegreePart_smul
    (μ : Fin (n + 1) × KerIndex (n + 1) → EuclideanCliffordCoordinates (n + 1)) (k : ℕ) {t : ℝ}
    (ht : 0 < t) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    laurentOuterDegreePart μ k (t • x) = (t ^ (n + k))⁻¹ • laurentOuterDegreePart μ k x := by
  rw [laurentOuterDegreePart, laurentOuterDegreePart, ← tsum_const_smul'']
  refine tsum_congr fun p => ?_
  rw [euclideanNorm_smul, abs_of_pos ht,
    kerCoef_mul_smul _ (euclideanNorm_pos_of_ne_zero hx) ht, p.2, mul_smul]

/-- The degree parts of the outer series are additive. -/
theorem laurentOuterDegreePart_sub
    (μ ν : Fin (n + 1) × KerIndex (n + 1) → EuclideanCliffordCoordinates (n + 1)) (k : ℕ)
    (x : EuclideanPoint (n + 1)) :
    laurentOuterDegreePart (μ - ν) k x =
      laurentOuterDegreePart μ k x - laurentOuterDegreePart ν k x := by
  have : Finite {p : Fin (n + 1) × KerIndex (n + 1) // ∑ i, kerDeg p.1 p.2 i = k} :=
    (finite_kerDeg_fiber k).to_subtype
  rw [laurentOuterDegreePart, laurentOuterDegreePart, laurentOuterDegreePart,
    ← (Summable.of_finite).tsum_sub Summable.of_finite]
  exact tsum_congr fun p => by rw [Pi.sub_apply, smul_sub]

/-! ## Uniqueness -/

/-- The series along a ray, regrouped by degree: for `x` and `tx` in the shell of absolute
convergence, the inner series at `tx` is `∑ₖ tᵏ Pₖ(x)` and the outer one `∑ₖ t^{−(n+k)} Qₖ(x)`,
both absolutely. -/
theorem hasSum_multipleLaurent_ray
    {a : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1)}
    {μ : Fin (n + 1) × KerIndex (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t)
    (ha : Summable fun α => ‖monomialPow α x • a α‖)
    (hat : Summable fun α => ‖monomialPow α (t • x) • a α‖)
    (hμ : Summable fun p => ‖kerCoef p.1 (euclideanNorm x) x p.2 • μ p‖)
    (hμt : Summable fun p => ‖kerCoef p.1 (euclideanNorm (t • x)) (t • x) p.2 • μ p‖) :
    (HasSum (fun k => t ^ k • multiDegreePart a k x) (∑' α, monomialPow α (t • x) • a α) ∧
      Summable fun k => ‖t ^ k • multiDegreePart a k x‖) ∧
    (HasSum (fun k => (t ^ (n + k))⁻¹ • laurentOuterDegreePart μ k x)
        (∑' p, kerCoef p.1 (euclideanNorm (t • x)) (t • x) p.2 • μ p) ∧
      Summable fun k => ‖(t ^ (n + k))⁻¹ • laurentOuterDegreePart μ k x‖) := by
  have hterm : ∀ α : Fin (n + 1) → ℕ, t ^ (∑ i, α i) • (monomialPow α x • a α) =
      monomialPow α (t • x) • a α := fun α => by rw [monomialPow_smul, mul_smul]
  have hx0 := euclideanNorm_pos_of_ne_zero hx
  have hW : ∀ p : Fin (n + 1) × KerIndex (n + 1),
      (t ^ (n + ∑ i, kerDeg p.1 p.2 i))⁻¹ • (kerCoef p.1 (euclideanNorm x) x p.2 • μ p) =
        kerCoef p.1 (euclideanNorm (t • x)) (t • x) p.2 • μ p := fun p => by
    rw [euclideanNorm_smul, abs_of_pos ht, kerCoef_mul_smul _ hx0 ht, mul_smul]
  have hin := hasSum_smul_tsum_fiber (fun α : Fin (n + 1) → ℕ => ∑ i, α i)
    (fun α => monomialPow α x • a α) (fun k => t ^ k) (fun k => ha.subtype _)
    (by simpa only [hterm] using hat)
  have hout := hasSum_smul_tsum_fiber (fun p : Fin (n + 1) × KerIndex (n + 1) =>
      ∑ i, kerDeg p.1 p.2 i) (fun p => kerCoef p.1 (euclideanNorm x) x p.2 • μ p)
    (fun k => (t ^ (n + k))⁻¹) (fun k => hμ.subtype _) (by simpa only [hW] using hμt)
  simp only [hterm, tsum_fiber_eq_multiDegreePart a] at hin
  simp only [hW] at hout
  exact ⟨hin, hout⟩

/-- **The multiple Laurent series of `0` vanishes** [BDS82, 12.2.3, p. 93], `n ≥ 1`: if
`∑_α x^α a_α + ∑_p W_p(x) μ_p = 0` in the open shell `ρ₁ < |x| < ρ₂`, both series converging
absolutely there, then every `a_α = 0`, and the degree-`k` part `∑_{|p| = k} W_p(x) μ_p` of the
outer series vanishes for every `x ≠ 0`. -/
theorem eq_zero_of_multipleLaurent_eq_zero (hn : 0 < n) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ : ρ₁ < ρ₂) {a : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1)}
    {μ : Fin (n + 1) × KerIndex (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (ha : ∀ x, ρ₁ < euclideanNorm x → euclideanNorm x < ρ₂ →
      Summable fun α => ‖monomialPow α x • a α‖)
    (hμ : ∀ x, ρ₁ < euclideanNorm x → euclideanNorm x < ρ₂ →
      Summable fun p => ‖kerCoef p.1 (euclideanNorm x) x p.2 • μ p‖)
    (h : ∀ x, ρ₁ < euclideanNorm x → euclideanNorm x < ρ₂ →
      ∑' α, monomialPow α x • a α + ∑' p, kerCoef p.1 (euclideanNorm x) x p.2 • μ p = 0) :
    (∀ α, a α = 0) ∧ ∀ k x, x ≠ 0 → laurentOuterDegreePart μ k x = 0 := by
  -- on the shell
  have hshell : ∀ x, ρ₁ < euclideanNorm x → euclideanNorm x < ρ₂ → ∀ k,
      multiDegreePart a k x = 0 ∧ laurentOuterDegreePart μ k x = 0 := by
    intro x hx₁ hx₂ k
    have hs : 0 < euclideanNorm x := hρ₁.trans hx₁
    have hx : x ≠ 0 := fun h0 => by
      rw [h0, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
        simpa using euclideanNorm_smul 0 (0 : EuclideanPoint (n + 1))] at hs
      exact lt_irrefl _ hs
    have hI : ∀ t ∈ Ioo (ρ₁ / euclideanNorm x) (ρ₂ / euclideanNorm x),
        0 < t ∧ ρ₁ < euclideanNorm (t • x) ∧ euclideanNorm (t • x) < ρ₂ := fun t ht => by
      have ht0 : 0 < t := (div_pos hρ₁ hs).trans ht.1
      rw [euclideanNorm_smul, abs_of_pos ht0]
      exact ⟨ht0, (div_lt_iff₀ hs).1 ht.1, (lt_div_iff₀ hs).1 ht.2⟩
    have hray := fun t (ht : t ∈ Ioo (ρ₁ / euclideanNorm x) (ρ₂ / euclideanNorm x)) =>
      hasSum_multipleLaurent_ray hx (hI t ht).1 (ha x hx₁ hx₂) (ha _ (hI t ht).2.1 (hI t ht).2.2)
        (hμ x hx₁ hx₂) (hμ _ (hI t ht).2.1 (hI t ht).2.2)
    have hdual : ∀ ℓ : StrongDual ℝ (EuclideanCliffordCoordinates (n + 1)),
        ℓ (multiDegreePart a k x) = 0 ∧ ℓ (laurentOuterDegreePart μ k x) = 0 := by
      intro ℓ
      refine laurent_coeff_eq_zero_of_Ioo (p := fun k => ℓ (multiDegreePart a k x))
        (q := fun k => ℓ (laurentOuterDegreePart μ k x)) hn (div_pos hρ₁ hs)
        (div_lt_div_of_pos_right hρ hs) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) k
      · have ht0 := (hI t ht).1
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
          ((hray t ht).1.2.mul_left ‖ℓ‖)
        rw [norm_smul, Real.norm_eq_abs (t ^ j), abs_pow, abs_of_pos ht0, ← Real.norm_eq_abs]
        calc ‖ℓ (multiDegreePart a j x)‖ * t ^ j
            ≤ ‖ℓ‖ * ‖multiDegreePart a j x‖ * t ^ j :=
              mul_le_mul_of_nonneg_right (ℓ.le_opNorm _) (by positivity)
          _ = ‖ℓ‖ * (t ^ j * ‖multiDegreePart a j x‖) := by ring
      · have ht0 := (hI t ht).1
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
          ((hray t ht).2.2.mul_left (‖ℓ‖ * t ^ n))
        rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg ht0.le, ← Real.norm_eq_abs]
        calc ‖ℓ (laurentOuterDegreePart μ j x)‖ * t⁻¹ ^ j
            ≤ ‖ℓ‖ * ‖laurentOuterDegreePart μ j x‖ * t⁻¹ ^ j :=
              mul_le_mul_of_nonneg_right (ℓ.le_opNorm _) (by positivity)
          _ = ‖ℓ‖ * t ^ n * ((t ^ (n + j))⁻¹ * ‖laurentOuterDegreePart μ j x‖) := by
              rw [pow_add, inv_pow]
              field_simp
      · have h1 := ((hray t ht).1.1.mapL ℓ).tsum_eq
        have h2 := ((hray t ht).2.1.mapL ℓ).tsum_eq
        simp only [map_smul, smul_eq_mul] at h1 h2
        have hsum := congrArg ℓ (h _ (hI t ht).2.1 (hI t ht).2.2)
        rw [map_add, map_zero, ← h1, ← h2] at hsum
        rw [← hsum, ← tsum_mul_left]
        congr 1
        · exact tsum_congr fun j => mul_comm _ _
        · exact tsum_congr fun j => by rw [pow_add, mul_inv, inv_pow]; ring
    exact ⟨SeparatingDual.eq_zero_of_forall_dual_eq_zero fun ℓ => (hdual ℓ).1,
      SeparatingDual.eq_zero_of_forall_dual_eq_zero fun ℓ => (hdual ℓ).2⟩
  -- a point of the shell on every ray
  obtain ⟨c, hc⟩ : ∃ c, c = (ρ₁ + ρ₂) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  have hray : ∀ x : EuclideanPoint (n + 1), x ≠ 0 →
      ∃ t : ℝ, 0 < t ∧ ρ₁ < euclideanNorm (t • x) ∧ euclideanNorm (t • x) < ρ₂ := by
    intro x hx
    have hs := euclideanNorm_pos_of_ne_zero hx
    refine ⟨c / euclideanNorm x, div_pos hc0 hs, ?_⟩
    rw [euclideanNorm_smul, abs_of_pos (div_pos hc0 hs), div_mul_cancel₀ _ hs.ne', hc]
    constructor <;> linarith
  have hP : ∀ k x, x ≠ 0 → multiDegreePart a k x = 0 := fun k x hx => by
    obtain ⟨t, ht, h₁, h₂⟩ := hray x hx
    have h0 := (hshell _ h₁ h₂ k).1
    rw [multiDegreePart_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero k ht.ne')
  refine ⟨fun α => ?_, fun k x hx => ?_⟩
  · have hone : (fun _ : Fin (n + 1) => (1 : ℝ)) ≠ 0 := fun h1 => by
      simpa using congrFun h1 0
    refine eq_of_multiDegreePart_eq (b := 0) (k := ∑ i, α i) (fun x => ?_) rfl
    have hz : multiDegreePart 0 (∑ i, α i) x = 0 := by simp [multiDegreePart]
    rw [hz]
    by_cases hx : x = 0
    · rw [hx, ← zero_smul ℝ (fun _ : Fin (n + 1) => (1 : ℝ)), multiDegreePart_smul,
        hP _ _ hone, smul_zero]
    · exact hP _ x hx
  · obtain ⟨t, ht, h₁, h₂⟩ := hray x hx
    have h0 := (hshell _ h₁ h₂ k).2
    rw [laurentOuterDegreePart_smul μ k ht hx] at h0
    exact (smul_eq_zero.1 h0).resolve_left (inv_ne_zero (pow_ne_zero _ ht.ne'))

/-- **The multiple Laurent series is unique** [BDS82, 12.2.3, p. 93], `n ≥ 1`: if
`∑_α x^α a_α + ∑_p W_p(x) μ_p = ∑_α x^α b_α + ∑_p W_p(x) ν_p` in the open shell
`ρ₁ < |x| < ρ₂`, all four series converging absolutely there, then `a_α = b_α` for every `α`,
and the degree-`k` parts `∑_{|p| = k} W_p(x) μ_p = ∑_{|p| = k} W_p(x) ν_p` of the outer series
agree for every `x ≠ 0`. -/
theorem eq_of_multipleLaurent_eq (hn : 0 < n) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂)
    {a b : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1)}
    {μ ν : Fin (n + 1) × KerIndex (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (ha : ∀ x, ρ₁ < euclideanNorm x → euclideanNorm x < ρ₂ →
      Summable fun α => ‖monomialPow α x • a α‖)
    (hb : ∀ x, ρ₁ < euclideanNorm x → euclideanNorm x < ρ₂ →
      Summable fun α => ‖monomialPow α x • b α‖)
    (hμ : ∀ x, ρ₁ < euclideanNorm x → euclideanNorm x < ρ₂ →
      Summable fun p => ‖kerCoef p.1 (euclideanNorm x) x p.2 • μ p‖)
    (hν : ∀ x, ρ₁ < euclideanNorm x → euclideanNorm x < ρ₂ →
      Summable fun p => ‖kerCoef p.1 (euclideanNorm x) x p.2 • ν p‖)
    (h : ∀ x, ρ₁ < euclideanNorm x → euclideanNorm x < ρ₂ →
      ∑' α, monomialPow α x • a α + ∑' p, kerCoef p.1 (euclideanNorm x) x p.2 • μ p =
        ∑' α, monomialPow α x • b α + ∑' p, kerCoef p.1 (euclideanNorm x) x p.2 • ν p) :
    a = b ∧ ∀ k x, x ≠ 0 → laurentOuterDegreePart μ k x = laurentOuterDegreePart ν k x := by
  have hsub : ∀ {ι : Type} (u v : ι → EuclideanCliffordCoordinates (n + 1)) (w : ι → ℝ),
      Summable (fun i => ‖w i • u i‖) → Summable (fun i => ‖w i • v i‖) →
        Summable (fun i => ‖w i • (u - v) i‖) := fun u v w hu hv =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => by rw [Pi.sub_apply, smul_sub]; exact norm_sub_le _ _) (hu.add hv)
  have h0 := eq_zero_of_multipleLaurent_eq_zero hn hρ₁ hρ (a := a - b) (μ := μ - ν)
    (fun x h₁ h₂ => hsub _ _ _ (ha x h₁ h₂) (hb x h₁ h₂))
    (fun x h₁ h₂ => hsub _ _ _ (hμ x h₁ h₂) (hν x h₁ h₂))
    (fun x h₁ h₂ => by
      simp only [Pi.sub_apply, smul_sub]
      rw [(ha x h₁ h₂).of_norm.tsum_sub (hb x h₁ h₂).of_norm,
        (hμ x h₁ h₂).of_norm.tsum_sub (hν x h₁ h₂).of_norm, sub_add_sub_comm, h x h₁ h₂,
        sub_self])
  refine ⟨funext fun α => sub_eq_zero.1 (h0.1 α), fun k x hx => ?_⟩
  rw [← sub_eq_zero, ← laurentOuterDegreePart_sub]
  exact h0.2 k x hx

/-- **Any multiple Laurent series of a monogenic function is the one of
`eq_tsum_monomialPow_smul_add_tsum_kerCoef_smul`** [BDS82, 12.2.3, pp. 92–93], `n ≥ 1`: for `f`
monogenic and `C¹` on an open set containing the closed annulus `R₁ ≤ |y| ≤ R₂`, with the source's
supplementary condition `(√2 + 1) R₁ < (√2 − 1) R₂`, any `∑_α x^α a_α + ∑_p W_p(x) μ_p`
converging absolutely to `f(x)` in the shell `(√2 + 1) R₁ < |x| < (√2 − 1) R₂` has the
coefficients `a_α` of the Cauchy integral over the outer sphere, and the degree-`k` parts of its
outer series are those with the moments `μ_p` of the inner sphere, for every `x ≠ 0`. -/
theorem eq_cauchyMultiCoeff_of_multipleLaurent (hn : 0 < n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hsub : euclideanClosedAnnulus 0 R₁ R₂ ⊆ U)
    (hR : (Real.sqrt 2 + 1) * R₁ < (Real.sqrt 2 - 1) * R₂)
    {a : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1)}
    {μ : Fin (n + 1) × KerIndex (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (ha : ∀ x, (Real.sqrt 2 + 1) * R₁ < euclideanNorm x →
      euclideanNorm x < (Real.sqrt 2 - 1) * R₂ → Summable fun α => ‖monomialPow α x • a α‖)
    (hμ : ∀ x, (Real.sqrt 2 + 1) * R₁ < euclideanNorm x →
      euclideanNorm x < (Real.sqrt 2 - 1) * R₂ →
        Summable fun p => ‖kerCoef p.1 (euclideanNorm x) x p.2 • μ p‖)
    (h : ∀ x, (Real.sqrt 2 + 1) * R₁ < euclideanNorm x →
      euclideanNorm x < (Real.sqrt 2 - 1) * R₂ →
        euclideanCliffordCoordinateEquiv (n + 1) (f x) =
          ∑' α, monomialPow α x • a α + ∑' p, kerCoef p.1 (euclideanNorm x) x p.2 • μ p) :
    a = cauchyMultiCoeff R₂ f ∧ ∀ k x, x ≠ 0 →
      laurentOuterDegreePart μ k x = laurentOuterDegreePart (laurentMoment R₁ f) k x := by
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hss : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  have hin : ∀ x : EuclideanPoint (n + 1), (Real.sqrt 2 + 1) * R₁ < euclideanNorm x →
      R₁ < (Real.sqrt 2 - 1) * euclideanNorm x := fun x hx => by
    have h' := mul_lt_mul_of_pos_left hx (show 0 < Real.sqrt 2 - 1 by linarith)
    rwa [← mul_assoc, hss, one_mul] at h'
  have hE := fun (x : EuclideanPoint (n + 1)) (h₁: (Real.sqrt 2 + 1) * R₁ < euclideanNorm x)
    (h₂ : euclideanNorm x < (Real.sqrt 2 - 1) * R₂) =>
    eq_tsum_monomialPow_smul_add_tsum_kerCoef_smul hU hf hD hR₁ hsub (hin x h₁) h₂
  exact eq_of_multipleLaurent_eq hn (by positivity) hR ha (fun x h₁ h₂ => (hE x h₁ h₂).1) hμ
    (fun x h₁ h₂ => (hE x h₁ h₂).2.1) fun x h₁ h₂ => (h x h₁ h₂).symm.trans (hE x h₁ h₂).2.2

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.SolidHarmonicFourier
public import ClassicalAnalysis.Fourier.HilbertDiracPowerFourier

/-!
# Convolution kernels: Riesz's symbols and the products `S(x)∂^{2l+1}δ`

[BDeS04c], [BDeS04cb] (F. Brackx and H. De Schepper, *Convolution kernels in Clifford analysis*).
On an `m`-dimensional Euclidean space `V`, with mathlib's Fourier transform
`𝓕φ(ξ) = ∫ e^{−2πi⟨x, ξ⟩} φ(x) dx` and the tempered `T*_s`, `U*_s` of
`ClassicalAnalysis/NormalizedRadial/Fourier.lean`:

* `temperedConvolve_riesz`, `temperedConvolve_hilbert_line` — **the Riesz transforms**
  `R_v f = Γ((m + 1)/2)/π^{(m+1)/2} Pv ⟨x, v⟩/r^{m+1} ∗ f` have the symbol `−i⟨ξ, v⟩/|ξ|`, and on the
  line the Hilbert transform `(1/π) Pv(1/x) ∗ f` the symbol `−i sgn ξ`;
* `lineDerivOp_polyDerivOp` — `∂_v` commutes with `Q(∂)`;
  `IsSolidHarmonic.solidMul_negLapPowDelta_of_lt` — `Q∂^{2l}δ = 0` for `l < p` as a tempered
  distribution; `IsSolidHarmonic.solidMul_lineDerivOp` — `Q∂_vT = ∂_v(QT) − (∂_vQ)T`;
* `IsSolidHarmonic.solidMul_lineDerivOp_negLapPowDelta` — **[BDeS04cb, Lemma 4.2 (ii)]** in a
  direction `v`: for a solid harmonic `S` of degree `p + 1`, `S(x)∂_v∂^{2l}δ` is `0` for `l < p`,
  `−2ᵖp!(∂_vS)(∂)δ` for `l = p`, and
  `2^{p+1} l!/(l − 1 − p)! [S(∂)∂_v∂^{2l−2p−2}δ − (1/(2(l − p)))(∂_vS)(∂)∂^{2l−2p}δ]` for `l > p`;
* `sum_solidMul_lineDerivOp_negLapPowDelta` — **[BDeS04cb, Lemma 4.1 (ii)–(iii)]** in coordinates:
  `∑ₖᵢ cₖᵢ Qₖ(x)∂_{bᵢ}∂^{2l}δ = 2ᵖ l!/(l − p)! ∑ₖᵢ cₖᵢ Qₖ(∂)∂_{bᵢ}∂^{2l−2p}δ` (`0` for `l < p`) when
  `∑ₖᵢ cₖᵢ ∂_{bᵢ}Qₖ = 0`, which is monogenicity for `cₖᵢ = ℓ(eₖeᵢ)` or `ℓ(eᵢeₖ)`;
* the witnesses of the errata of the two papers: `not_forall_temperedConvolve_hilbert_line_printed`
  (the printed `F[Pv(1/x) ∗ f] = −i sgn y F[f]` misses `π`),
  `not_forall_hilbertDirac_odd_symbol_printed`, `not_forall_hilbertKernel_even_symbol_printed`
  (the printed symbols `2π^{2k+1}T_{2k+1}` and `i2π^{2k}U_{2k}` of `𝓗∂^p`),
  `not_exists_hilbertDirac_symbol_deriv_bound_printed` (the estimate
  `|∂_y^sα(y)| ≤ A_s(1 + |y|)ᵖ` for every `s`, with its true case `s = 0`,
  `norm_hilbertDirac_symbol_le`), `not_forall_temperedConvolve_dirac_printed` (the printed
  `∂ = −2Γ(m/2 + 1)/π^{m/2−1} U*_{−m−1}∗`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped FourierTransform InnerProductSpace SchwartzMap LineDeriv Laplacian ContDiff

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## Riesz's transforms and the Hilbert transform of the line -/

variable [Nontrivial V]

/-- **The Riesz transforms**: `R_v f = Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m} ∗ f` (the kernel
`Γ((m + 1)/2)/π^{(m+1)/2} Pv ⟨x, v⟩/r^{m+1}`) has the symbol `−i⟨ξ, v⟩/|ξ|`. -/
theorem temperedConvolve_riesz (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (((Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y =
      𝓕⁻ (fun ξ => -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y := by
  have h := temperedConvolve_uStar_neg_finrank v f y
  rw [temperedConvolve_smul] at h ⊢
  rw [Complex.ofReal_neg, neg_mul] at h
  rw [show (𝓕⁻ (fun ξ => -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) : V → ℂ) y =
      -(𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) : V → ℂ) y by
    rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_neg]
    congr 1; funext ξ; simp only [smul_eq_mul]; ring, ← h, neg_neg]

/-- **The Hilbert transform of the line**: for `dim V = 1` and `|v| = 1`,
`H f = (1/π) Pv(1/x) ∗ f = (1/π) U*_{−1} ∗ f` has the symbol `−i sgn ξ = −i⟨ξ, v⟩/|ξ|`. -/
theorem temperedConvolve_hilbert_line (hV : finrank ℝ V = 1) (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (((1 / π : ℝ) : ℂ) • uStar V v (-1)) f y =
      𝓕⁻ (fun ξ => -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y := by
  have h := temperedConvolve_riesz v f y
  have hc : Real.Gamma ((finrank ℝ V + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2) = 1 / π := by
    rw [hV]; norm_num
  rw [hc, hV, Nat.cast_one] at h
  exact h

/-! ## A bump away from the origin, for the witnesses -/

/-- A smooth bump of radii `1/4` and `1/2` about `c`. -/
def quarterBump (c : V) : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

variable (V) in
/-- The bump `quarterBump c` as a complex Schwartz function. -/
def quarterBumpSchwartz (c : V) : 𝓢(V, ℂ) := contDiffBumpSchwartz (quarterBump c)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem quarterBumpSchwartz_apply (c x : V) :
    quarterBumpSchwartz V c x = ((quarterBump c x : ℝ) : ℂ) := rfl

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem quarterBump_eq_zero {c x : V} (hx : 1 / 2 ≤ dist x c) : quarterBump c x = 0 := by
  rw [← Function.notMem_support, (quarterBump c).support_eq]
  simpa [quarterBump] using hx

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- On the support of the bump about a unit vector `c`, `⟨ξ, c⟩ > 1/2` and `|ξ| > 1/2`. -/
theorem inner_gt_of_dist_lt {c ξ : V} (hc : ‖c‖ = 1) (h : dist ξ c < 1 / 2) :
    1 / 2 < ⟪ξ, c⟫_ℝ ∧ 1 / 2 < ‖ξ‖ := by
  rw [dist_eq_norm] at h
  have h1 : ⟪ξ, c⟫_ℝ = ⟪ξ - c, c⟫_ℝ + ⟪c, c⟫_ℝ := by rw [inner_sub_left]; ring
  have h2 : |⟪ξ - c, c⟫_ℝ| ≤ ‖ξ - c‖ * ‖c‖ := abs_real_inner_le_norm _ _
  rw [real_inner_self_eq_norm_sq, hc] at h1
  rw [hc, mul_one] at h2
  have h3 := norm_sub_norm_le c ξ
  rw [norm_sub_rev] at h3
  constructor
  · nlinarith [abs_le.1 h2]
  · linarith

omit [Nontrivial V] in
/-- **`∫ h β > 0`** for `h` continuous off the origin and positive on the support of the bump `β`
about a unit vector. -/
theorem integral_mul_quarterBump_pos {c : V} (hc : ‖c‖ = 1) {h : V → ℝ}
    (hcont : ∀ ξ : V, ξ ≠ 0 → ContinuousAt h ξ) (hpos : ∀ ξ, dist ξ c < 1 / 2 → 0 < h ξ) :
    0 < ∫ ξ, h ξ * quarterBump c ξ := by
  set β := quarterBump c
  have hβ0 : ∀ ξ : V, ‖ξ‖ < 1 / 2 → β ξ = 0 := fun ξ hξ => quarterBump_eq_zero (by
    by_contra hlt
    push Not at hlt
    have := (inner_gt_of_dist_lt hc hlt).2
    linarith)
  have hcontf : Continuous fun ξ => h ξ * β ξ := by
    refine continuous_iff_continuousAt.2 fun ξ => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have hev : (fun ξ => h ξ * β ξ) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : V) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
        rw [hβ0 x (by simpa using hx), mul_zero]
      exact continuousAt_const.congr hev.symm
    · exact (hcont ξ hξ).mul β.continuous.continuousAt
  refine hcontf.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := c)
    β.hasCompactSupport.mul_left (fun ξ => ?_) ?_
  · by_cases hξ : dist ξ c < 1 / 2
    · exact mul_nonneg (hpos ξ hξ).le β.nonneg
    · push Not at hξ; exact (mul_eq_zero_of_right _ (quarterBump_eq_zero hξ)).ge
  · rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [β, quarterBump])),
      mul_one]
    exact (hpos c (by simp)).ne'

omit [Nontrivial V] in
/-- `𝓕⁻[g 𝓕f](0) = ∫ g β` for `f = 𝓕⁻β`. -/
theorem fourierInv_mul_quarterBump_zero (c : V) (g : V → ℂ) :
    𝓕⁻ (fun ξ => g ξ * 𝓕 (𝓕⁻ (quarterBumpSchwartz V c)) ξ) (0 : V) =
      ∫ ξ, g ξ * ((quarterBump c ξ : ℝ) : ℂ) := by
  rw [FourierTransform.fourier_fourierInv_eq, Real.fourierInv_eq']
  simp only [inner_zero_right, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    one_smul, quarterBumpSchwartz_apply]

/-! ## The errata: the symbols of the Hilbert transform and of `𝓗∂ᵖ` -/

/-- **Erratum to [BDeS04c, §1], p. 486**: the printed `F[H[f]] = −i sgn y F[f]` for
`H[f] = Pv(1/x) ∗ f = U*_{−1} ∗ f` fails; the transform with that symbol is
`(1/π) Pv(1/x) ∗ f` (`temperedConvolve_hilbert_line`). -/
theorem not_forall_temperedConvolve_hilbert_line_printed (hV : finrank ℝ V = 1) {v : V}
    (hv : ‖v‖ = 1) :
    ¬ ∀ (f : 𝓢(V, ℂ)) (y : V), temperedConvolve (uStar V v (-1)) f y =
      𝓕⁻ (fun ξ => -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y := by
  intro h
  set f := 𝓕⁻ (quarterBumpSchwartz V v)
  have h1 := temperedConvolve_hilbert_line hV v f 0
  rw [temperedConvolve_smul, h f 0] at h1
  set A := 𝓕⁻ (fun ξ => -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) (0 : V)
  have hA : A = -Complex.I * ((∫ ξ, ⟪ξ, v⟫_ℝ / ‖ξ‖ * quarterBump v ξ : ℝ) : ℂ) := by
    rw [show A = _ from fourierInv_mul_quarterBump_zero v
      (fun ξ => -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)), ← integral_complex_ofReal,
      ← integral_const_mul]
    congr 1; funext ξ; push_cast; ring
  have hpos : 0 < ∫ ξ, ⟪ξ, v⟫_ℝ / ‖ξ‖ * quarterBump v ξ :=
    integral_mul_quarterBump_pos hv (fun ξ hξ =>
      (continuousAt_id.inner continuousAt_const).div continuousAt_id.norm (norm_ne_zero_iff.2 hξ))
      fun ξ hξ => div_pos (by linarith [(inner_gt_of_dist_lt hv hξ).1])
        (by linarith [(inner_gt_of_dist_lt hv hξ).2])
  have hA0 : A ≠ 0 := by
    rw [hA]
    exact mul_ne_zero (by simp) (by exact_mod_cast hpos.ne')
  have hπ : ((1 / π : ℝ) : ℂ) ≠ 1 := by
    intro h2
    have : (1 / π : ℝ) = 1 := by exact_mod_cast h2
    rw [div_eq_one_iff_eq pi_ne_zero] at this
    linarith [Real.two_le_pi]
  exact hπ (mul_right_cancel₀ hA0 (by rw [one_mul]; exact h1))

/-- **Erratum to [BDeS04c, §3], p. 488**: the printed symbol `2π^{2k+1}T_{2k+1}` of `𝓗∂^{2k+1}` fails
at `k = 1`; it is `(2πρ)^{2k+1}` (`temperedConvolve_hilbertDirac_neg_laplacian_iterate`). -/
theorem not_forall_hilbertDirac_odd_symbol_printed :
    ¬ ∀ (k : ℕ) (f : 𝓢(V, ℂ)) (y : V),
      temperedConvolve ((((2 * π * Real.Gamma ((finrank ℝ V + 1) / 2) /
        π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 1))
          ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
        𝓕⁻ (fun ξ => ((2 * π ^ (2 * k + 1) * ‖ξ‖ ^ (2 * k + 1) : ℝ) : ℂ) * 𝓕 f ξ) y := by
  intro h
  obtain ⟨c, hc⟩ := exists_norm_eq V zero_le_one
  set f := 𝓕⁻ (quarterBumpSchwartz V c)
  have h1 := h 1 f 0
  rw [temperedConvolve_hilbertDirac_neg_laplacian_iterate,
    fourierInv_mul_quarterBump_zero c (fun ξ => (((2 * π * ‖ξ‖) ^ (2 * 1 + 1) : ℝ) : ℂ)),
    fourierInv_mul_quarterBump_zero c
      (fun ξ => ((2 * π ^ (2 * 1 + 1) * ‖ξ‖ ^ (2 * 1 + 1) : ℝ) : ℂ))] at h1
  simp_rw [← Complex.ofReal_mul] at h1
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at h1
  have hI : 0 < ∫ ξ, ‖ξ‖ ^ 3 * quarterBump c ξ :=
    integral_mul_quarterBump_pos hc (fun ξ _ => (continuous_norm.pow 3).continuousAt)
      fun ξ hξ => pow_pos (by linarith [(inner_gt_of_dist_lt hc hξ).2]) 3
  have e1 : ∫ ξ, (2 * π * ‖ξ‖) ^ (2 * 1 + 1) * quarterBump c ξ =
      8 * π ^ 3 * ∫ ξ, ‖ξ‖ ^ 3 * quarterBump c ξ := by
    rw [← integral_const_mul]; congr 1; funext ξ; ring
  have e2 : ∫ ξ, 2 * π ^ (2 * 1 + 1) * ‖ξ‖ ^ (2 * 1 + 1) * quarterBump c ξ =
      2 * π ^ 3 * ∫ ξ, ‖ξ‖ ^ 3 * quarterBump c ξ := by
    rw [← integral_const_mul]; congr 1; funext ξ; ring
  rw [e1, e2] at h1
  have hπ : 0 < π ^ 3 := pow_pos pi_pos 3
  nlinarith

/-- **Erratum to [BDeS04c, §3], p. 488**: the printed symbol `i2π^{2k}U_{2k}` of `𝓗∂^{2k}` fails at
`k = 0`; it is `iω(2πρ)^{2k}` (`temperedConvolve_hilbertKernel_neg_laplacian_iterate`), in a unit
direction `v`. -/
theorem not_forall_hilbertKernel_even_symbol_printed {v : V} (hv : ‖v‖ = 1) :
    ¬ ∀ (k : ℕ) (f : 𝓢(V, ℂ)) (y : V),
      temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
        π ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ)))
          ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
        𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π ^ (2 * k) * ‖ξ‖ ^ (2 * k)) : ℝ) : ℂ) *
          𝓕 f ξ) y := by
  intro h
  set f := 𝓕⁻ (quarterBumpSchwartz V v)
  have h1 := h 0 f 0
  rw [temperedConvolve_hilbertKernel_neg_laplacian_iterate,
    fourierInv_mul_quarterBump_zero v
      (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π * ‖ξ‖) ^ (2 * 0) : ℝ) : ℂ)),
    fourierInv_mul_quarterBump_zero v
      (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π ^ (2 * 0) * ‖ξ‖ ^ (2 * 0)) : ℝ) : ℂ))] at h1
  have hI : 0 < ∫ ξ, ⟪ξ, v⟫_ℝ / ‖ξ‖ * quarterBump v ξ :=
    integral_mul_quarterBump_pos hv (fun ξ hξ =>
      (continuousAt_id.inner continuousAt_const).div continuousAt_id.norm (norm_ne_zero_iff.2 hξ))
      fun ξ hξ => div_pos (by linarith [(inner_gt_of_dist_lt hv hξ).1])
        (by linarith [(inner_gt_of_dist_lt hv hξ).2])
  set I0 := ∫ ξ, ⟪ξ, v⟫_ℝ / ‖ξ‖ * quarterBump v ξ
  have hL : ∫ ξ, Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π * ‖ξ‖) ^ (2 * 0) : ℝ) : ℂ) *
      ((quarterBump v ξ : ℝ) : ℂ) = Complex.I * (I0 : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext ξ; push_cast; ring
  have hR : ∫ ξ, Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π ^ (2 * 0) * ‖ξ‖ ^ (2 * 0)) : ℝ) : ℂ) *
      ((quarterBump v ξ : ℝ) : ℂ) = Complex.I * ((2 * I0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_const_mul]
    congr 1; funext ξ; push_cast; ring
  rw [hL, hR] at h1
  have h2 := mul_left_cancel₀ Complex.I_ne_zero h1
  rw [Complex.ofReal_inj] at h2
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **[BDeS04c, §3], p. 488, the estimate at `s = 0`**: the symbols `(2πρ)ᵖ` and `iω(2πρ)ᵖ` of
`𝓗∂ᵖ` (in a unit direction `v`) are bounded by `(2π)ᵖ(1 + |y|)ᵖ`. -/
theorem abs_hilbertDirac_symbol_le {v : V} (hv : ‖v‖ = 1) (p : ℕ) (y : V) :
    |(2 * π * ‖y‖) ^ p| ≤ (2 * π) ^ p * (1 + ‖y‖) ^ p ∧
      |⟪y, v⟫_ℝ / ‖y‖ * (2 * π * ‖y‖) ^ p| ≤ (2 * π) ^ p * (1 + ‖y‖) ^ p := by
  have h0 : |(2 * π * ‖y‖) ^ p| ≤ (2 * π) ^ p * (1 + ‖y‖) ^ p := by
    rw [abs_of_nonneg (by positivity), mul_pow]
    gcongr
    linarith
  refine ⟨h0, ?_⟩
  have h1 : |⟪y, v⟫_ℝ / ‖y‖| ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    rw [abs_div, abs_of_pos (norm_pos_iff.2 hy), div_le_one (norm_pos_iff.2 hy)]
    simpa [hv] using abs_real_inner_le_norm y v
  rw [abs_mul]
  calc |⟪y, v⟫_ℝ / ‖y‖| * |(2 * π * ‖y‖) ^ p| ≤ 1 * ((2 * π) ^ p * (1 + ‖y‖) ^ p) :=
        mul_le_mul h1 h0 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `|tu + sv| = √(t² + s²)` for orthonormal `u`, `v`. -/
theorem norm_smul_add_smul_orthonormal {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (t s : ℝ) : ‖t • u + s • v‖ = Real.sqrt (t ^ 2 + s ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul, inner_smul_left,
    inner_smul_right, huv, hu, hv]
  simp [sq_abs]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- The second derivative of `s ↦ 2π|tu + sv|` at `0` is `2π/t`, `t > 0`. -/
theorem deriv_deriv_two_pi_norm {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ => deriv (fun s' : ℝ => 2 * π * ‖t • u + s' • v‖) s) 0 = 2 * π / t := by
  simp_rw [norm_smul_add_smul_orthonormal hu hv huv]
  have hpos : ∀ s : ℝ, 0 < t ^ 2 + s ^ 2 := fun s => by positivity
  have hd1 : ∀ s : ℝ, HasDerivAt (fun s' => 2 * π * Real.sqrt (t ^ 2 + s' ^ 2))
      (2 * π * (s / Real.sqrt (t ^ 2 + s ^ 2))) s := fun s => by
    have h := ((hasDerivAt_pow 2 s).const_add (t ^ 2)).sqrt (hpos s).ne'
    convert h.const_mul (2 * π) using 1
    have hs : Real.sqrt (t ^ 2 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hpos s)).ne'
    field_simp
    ring
  have hfun2 : deriv (fun s' => 2 * π * Real.sqrt (t ^ 2 + s' ^ 2)) =
      fun s => 2 * π * (s / Real.sqrt (t ^ 2 + s ^ 2)) := funext fun s => (hd1 s).deriv
  rw [hfun2]
  have hsq : Real.sqrt (t ^ 2 + 0 ^ 2) = t := by
    rw [show t ^ 2 + (0 : ℝ) ^ 2 = t ^ 2 by ring, Real.sqrt_sq ht.le]
  have hsqrt : HasDerivAt (fun s => Real.sqrt (t ^ 2 + s ^ 2)) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_add (t ^ 2)).sqrt (hpos 0).ne'
    convert h using 1
    norm_num
  have hd2 : HasDerivAt (fun s => s / Real.sqrt (t ^ 2 + s ^ 2)) (1 / t) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).div hsqrt (by rw [hsq]; exact ht.ne')
    have hv : (1 * Real.sqrt (t ^ 2 + 0 ^ 2) - id 0 * 0) / Real.sqrt (t ^ 2 + 0 ^ 2) ^ 2 = 1 / t := by
      rw [hsq]; field_simp; simp
    rw [hv] at h
    exact h
  rw [(hd2.const_mul (2 * π)).deriv]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **Erratum to [BDeS04c, §3], p. 488**: the printed estimate `|∂_y^sα(y)| ≤ A_s(1 + |y|)ᵖ` for every
`s ∈ ℕ` fails for the symbol `α(y) = 2π|y|` of `𝓗∂` (`p = 1`) at `s = 2`: in a direction `v`
orthogonal to a unit `u`, the second derivative at `y = tu` is `2π/t`, unbounded as `t → 0⁺`
(the case `s = 0` holds, `abs_hilbertDirac_symbol_le`). -/
theorem not_exists_hilbertDirac_symbol_deriv_bound_printed {u v : V} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ¬ ∃ A : ℝ, ∀ y : V,
      |deriv (fun s : ℝ => deriv (fun s' : ℝ => 2 * π * ‖y + s' • v‖) s) 0| ≤
        A * (1 + ‖y‖) ^ 1 := by
  rintro ⟨A, hA⟩
  set t : ℝ := 1 / (2 * (|A| + 1)) with ht
  have htpos : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [abs_nonneg A]
  have h := hA (t • u)
  rw [deriv_deriv_two_pi_norm hu hv huv htpos, abs_of_pos (by positivity), norm_smul, hu,
    mul_one, Real.norm_of_nonneg htpos.le, pow_one] at h
  have h2 : 2 * π / t = 4 * π * (|A| + 1) := by rw [ht]; field_simp; norm_num
  rw [h2] at h
  have h3 : A * (1 + t) ≤ |A| * (3 / 2) := by
    calc A * (1 + t) ≤ |A| * (1 + t) := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
      _ ≤ |A| * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg A)
  nlinarith [Real.two_le_pi, abs_nonneg A]

/-- **Erratum to [BDeS04cb, §3], p. 2177**: the printed `∂[f] = −2Γ(m/2 + 1)/π^{m/2−1} U*_{−m−1} ∗ f`
fails; the constant is `−2πΓ(m/2 + 1)/π^{m/2+1} = −2Γ(m/2 + 1)/π^{m/2}`
(`temperedConvolve_uStar_neg_finrank_sub_one`). -/
theorem not_forall_temperedConvolve_dirac_printed :
    ¬ ∀ (v : V) (f : 𝓢(V, ℂ)) (y : V),
      temperedConvolve (((-(2 * Real.Gamma (finrank ℝ V / 2 + 1) /
        π ^ ((finrank ℝ V : ℝ) / 2 - 1)) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ) - 1)) f y =
        ∂_{v} f y := by
  intro h
  obtain ⟨c, hc⟩ := exists_norm_eq V zero_le_one
  set f := 𝓕⁻ (quarterBumpSchwartz V c)
  have h1 := h c f 0
  have h2 := temperedConvolve_uStar_neg_finrank_sub_one c f 0
  rw [temperedConvolve_smul] at h1 h2
  have hπ : (0 : ℝ) < π := pi_pos
  have hconst : (-(2 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1)) : ℝ) =
      π * (-(2 * π * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 + 1))) := by
    rw [Real.rpow_sub hπ, Real.rpow_add hπ, Real.rpow_one]
    field_simp
  rw [hconst, Complex.ofReal_mul, mul_assoc, h2] at h1
  -- `∂_c f(0) = 2πi ∫ ⟨ξ, c⟩ β ≠ 0`
  have hd : (∂_{c} f) 0 = 𝓕⁻ (fun ξ => (2 * π * Complex.I * ⟪ξ, c⟫_ℝ) *
      𝓕 (𝓕⁻ (quarterBumpSchwartz V c)) ξ) (0 : V) := by
    have e0 : (𝓕⁻ (𝓕 (∂_{c} f)) : 𝓢(V, ℂ)) = ∂_{c} f := FourierTransform.fourierInv_fourier_eq _
    have e := congrArg (fun g : 𝓢(V, ℂ) => g 0) e0
    rw [← e, SchwartzMap.fourierInv_coe]
    exact congrArg (fun g : V → ℂ => 𝓕⁻ g (0 : V))
      (funext fun ξ => fourier_lineDerivOp_apply f c ξ)
  rw [hd, fourierInv_mul_quarterBump_zero] at h1
  have hI : 0 < ∫ ξ, ⟪ξ, c⟫_ℝ * quarterBump c ξ :=
    integral_mul_quarterBump_pos hc (fun ξ _ => (continuous_id.inner continuous_const).continuousAt)
      fun ξ hξ => by linarith [(inner_gt_of_dist_lt hc hξ).1]
  have e : ∫ ξ, (2 * π * Complex.I * ⟪ξ, c⟫_ℝ) * ((quarterBump c ξ : ℝ) : ℂ) =
      (2 * π * Complex.I) * ((∫ ξ, ⟪ξ, c⟫_ℝ * quarterBump c ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext ξ; push_cast; ring
  rw [e] at h1
  have hne : (2 * π * Complex.I) * ((∫ ξ, ⟪ξ, c⟫_ℝ * quarterBump c ξ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hπ.ne'))
      Complex.I_ne_zero) (by exact_mod_cast hI.ne')
  have h3 : (π : ℂ) = 1 := mul_right_cancel₀ hne (by rw [one_mul]; exact h1)
  have : (π : ℝ) = 1 := by exact_mod_cast h3
  linarith [Real.two_le_pi]

/-! ## `Q(x)∂_v∂^{2l}δ`: [BDeS04cb, Lemmas 4.1–4.2] -/

omit [Nontrivial V] in
/-- `1(∂) = id`: the operator of the constant `1`, of degree `0`. -/
theorem polyDerivOp_one (T : 𝓢'(V, ℂ)) : polyDerivOp V (fun _ => 1) 0 T = T := by
  rw [polyDerivOp, pow_zero, one_smul, solidMul, TemperedDistribution.smulLeftCLM_const,
    Complex.ofReal_one, one_smul, FourierTransform.fourierInv_fourier_eq]

omit [Nontrivial V] in
/-- `∂_v∂²δ = ∂_v(−Δ)δ ≠ 0` for a unit vector `v`: `⟨∂_v(−Δ)δ, 𝓕⁻β⟩ = 8π³i ∫ |ξ|²⟨ξ, v⟩β(ξ) dξ`. -/
theorem lineDerivOp_negLapPowDelta_one_ne_zero {v : V} (hv : ‖v‖ = 1) :
    ∂_{v} (negLapPowDelta V 1) ≠ 0 := by
  intro h
  set f := 𝓕⁻ (quarterBumpSchwartz V v)
  have h1 := congrArg (fun T : 𝓢'(V, ℂ) => T f) h
  simp only [TemperedDistribution.lineDerivOp_apply_apply, negLapPowDelta_apply, pow_one,
    Function.iterate_one, zero_apply] at h1
  -- `(−Δ∂_vf)(0) = 𝓕⁻[4π²|ξ|² · 2πi⟨ξ, v⟩ β](0)`
  have hval : (-(Δ (∂_{v} f))) 0 = 𝓕⁻ (fun ξ => ((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      (2 * π * Complex.I * ⟪ξ, v⟫_ℝ) * 𝓕 (𝓕⁻ (quarterBumpSchwartz V v)) ξ) (0 : V) := by
    have e0 : (𝓕⁻ (𝓕 (-(Δ (∂_{v} f)))) : 𝓢(V, ℂ)) = -(Δ (∂_{v} f)) :=
      FourierTransform.fourierInv_fourier_eq _
    rw [← e0, SchwartzMap.fourierInv_coe]
    refine congrArg (fun g : V → ℂ => 𝓕⁻ g (0 : V)) (funext fun ξ => ?_)
    rw [fourier_neg_laplacian, fourier_lineDerivOp_apply, ← mul_assoc]
  rw [fourierInv_mul_quarterBump_zero] at hval
  have hI : 0 < ∫ ξ, ‖ξ‖ ^ 2 * ⟪ξ, v⟫_ℝ * quarterBump v ξ :=
    integral_mul_quarterBump_pos hv (fun ξ _ => ((continuous_norm.pow 2).mul
      (continuous_id.inner continuous_const)).continuousAt)
      fun ξ hξ => mul_pos (pow_pos (by linarith [(inner_gt_of_dist_lt hv hξ).2]) 2)
        (by linarith [(inner_gt_of_dist_lt hv hξ).1])
  have e : ∫ ξ, ((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (2 * π * Complex.I * ⟪ξ, v⟫_ℝ) *
      ((quarterBump v ξ : ℝ) : ℂ) =
      (8 * π ^ 3 * Complex.I) * ((∫ ξ, ‖ξ‖ ^ 2 * ⟪ξ, v⟫_ℝ * quarterBump v ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext ξ; push_cast; ring
  rw [e] at hval
  have hne : (8 * π ^ 3 * Complex.I) * ((∫ ξ, ‖ξ‖ ^ 2 * ⟪ξ, v⟫_ℝ * quarterBump v ξ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast
      pi_ne_zero))) Complex.I_ne_zero) (by exact_mod_cast hI.ne')
  have hneg : Δ (-(∂_{v} f)) = -(Δ (∂_{v} f)) := by
    rw [← SchwartzMap.laplacianCLM_eq', map_neg, SchwartzMap.laplacianCLM_eq']
  apply hne
  rw [← hval, neg_apply]
  rw [hneg, neg_apply] at h1
  linear_combination -h1

omit [Nontrivial V] in
/-- `∂_v` commutes with `Q(∂)`. -/
theorem lineDerivOp_polyDerivOp {Q : V → ℝ} (hQ : (fun x : V => (Q x : ℂ)).HasTemperateGrowth)
    (p : ℕ) (v : V) (T : 𝓢'(V, ℂ)) :
    ∂_{v} (polyDerivOp V Q p T) = polyDerivOp V Q p (∂_{v} T) := by
  have hv := hasTemperateGrowth_ofReal_inner v
  rw [← polyDerivOp_inner v (polyDerivOp V Q p T), ← polyDerivOp_inner v T, polyDerivOp_mul hv hQ,
    polyDerivOp_mul hQ hv, add_comm 1 p]
  congr 1
  funext x
  ring

namespace IsSolidHarmonic

variable {p : ℕ} {Q : V → ℝ} (hQ : IsSolidHarmonic p Q)
include hQ

/-- **[BDKD06, (3.6)] for `l < p`** as tempered distributions: `Q∂^{2l}δ = 0`. -/
theorem solidMul_negLapPowDelta_of_lt {l : ℕ} (hl : l < p) :
    solidMul V Q (negLapPowDelta V l) = 0 := by
  ext φ
  rw [solidMul_apply, negLapPowDelta_apply, hQ.iterate_laplacian_schwartzMul_apply_zero hl,
    mul_zero]
  rfl

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- The Leibniz rule solved for `Q∂_vT`: `Q∂_vT = ∂_v(QT) − (∂_vQ)T`. -/
theorem solidMul_lineDerivOp (v : V) (T : 𝓢'(V, ℂ)) :
    solidMul V Q (∂_{v} T) = ∂_{v} (solidMul V Q T) - solidMul V (dirDeriv v Q) T := by
  rw [lineDerivOp_solidMul hQ.contDiff hQ.hasTemperateGrowth_ofReal v
    (hQ.hasTemperateGrowth_dirDeriv v)]
  abel

/-- **[BDKD06, (3.6)]**, both cases: `Q∂^{2l}δ = 2ᵖ l!/(l − p)! Q(∂)∂^{2l−2p}δ` for `l ≥ p`, `0` for
`l < p`. -/
theorem solidMul_negLapPowDelta_ite (l : ℕ) :
    solidMul V Q (negLapPowDelta V l) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        polyDerivOp V Q p (negLapPowDelta V (l - p)) else 0 := by
  split_ifs with hl
  · exact hQ.solidMul_negLapPowDelta hl
  · exact hQ.solidMul_negLapPowDelta_of_lt (not_le.1 hl)

/-- `∂_v(Q∂^{2l}δ) = 2ᵖ l!/(l − p)! Q(∂)∂_v∂^{2l−2p}δ` for `l ≥ p`, `0` for `l < p`. -/
theorem lineDerivOp_solidMul_negLapPowDelta (v : V) (l : ℕ) :
    ∂_{v} (solidMul V Q (negLapPowDelta V l)) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        polyDerivOp V Q p (∂_{v} (negLapPowDelta V (l - p))) else 0 := by
  split_ifs with hl
  · rw [hQ.solidMul_negLapPowDelta hl, LineDeriv.lineDerivOp_smul,
      lineDerivOp_polyDerivOp hQ.hasTemperateGrowth_ofReal]
  · rw [hQ.solidMul_negLapPowDelta_of_lt (not_le.1 hl), LineDeriv.lineDerivOp_zero]

end IsSolidHarmonic

/-- **[BDeS04cb, Lemma 4.2 (ii)]** in a direction `v`: for a solid harmonic `S` of degree `p + 1`,
`S(x)∂_v∂^{2l}δ` is `0` for `l < p`, `−2ᵖp!(∂_vS)(∂)δ` for `l = p`, and
`2^{p+1} l!/(l − 1 − p)! [S(∂)∂_v∂^{2(l−p−1)}δ − (1/(2(l − p)))(∂_vS)(∂)∂^{2(l−p)}δ]` for `l > p`. -/
theorem IsSolidHarmonic.solidMul_lineDerivOp_negLapPowDelta {p : ℕ} {S : V → ℝ}
    (hS : IsSolidHarmonic (p + 1) S) (v : V) :
    (∀ l, l < p → solidMul V S (∂_{v} (negLapPowDelta V l)) = 0) ∧
    solidMul V S (∂_{v} (negLapPowDelta V p)) =
      -(((2 : ℂ) ^ p * p.factorial) • polyDerivOp V (dirDeriv v S) p (negLapPowDelta V 0)) ∧
    ∀ l, p < l → solidMul V S (∂_{v} (negLapPowDelta V l)) =
      ((2 : ℂ) ^ (p + 1) * (l.factorial / (l - 1 - p).factorial : ℂ)) •
        (polyDerivOp V S (p + 1) (∂_{v} (negLapPowDelta V (l - p - 1))) -
          (1 / (2 * ((l : ℂ) - p))) • polyDerivOp V (dirDeriv v S) p (negLapPowDelta V (l - p))) := by
  have hP : IsSolidHarmonic p (dirDeriv v S) := by simpa using hS.dirDeriv_solid v
  refine ⟨fun l hl => ?_, ?_, fun l hl => ?_⟩
  · rw [hS.solidMul_lineDerivOp, hS.lineDerivOp_solidMul_negLapPowDelta,
      hP.solidMul_negLapPowDelta_of_lt hl, sub_zero]
    simp only [show ¬ p + 1 ≤ l by omega, ↓reduceIte]
  · rw [hS.solidMul_lineDerivOp, hS.lineDerivOp_solidMul_negLapPowDelta,
      hP.solidMul_negLapPowDelta le_rfl, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one]
    simp only [show ¬ p + 1 ≤ p by omega, ↓reduceIte, zero_sub]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
    rw [hS.solidMul_lineDerivOp, hS.lineDerivOp_solidMul_negLapPowDelta,
      hP.solidMul_negLapPowDelta (by omega), smul_sub, smul_smul,
      show p + k + 1 - 1 - p = k by omega, show p + k + 1 - (p + 1) = k by omega,
      show p + k + 1 - p - 1 = k by omega, show p + k + 1 - p = k + 1 by omega]
    simp only [show p + 1 ≤ p + k + 1 by omega, ↓reduceIte]
    congr 2
    rw [Nat.factorial_succ k]
    push_cast
    rw [show (p : ℂ) + k + 1 - p = k + 1 by ring]
    have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
    ring

/-- **[BDeS04cb, Lemma 4.1 (ii)–(iii)]** in coordinates: for solid harmonics `Qₖ` of degree `p`,
directions `bᵢ` and coefficients with `∑ₖᵢ cₖᵢ ∂_{bᵢ}Qₖ = 0`,
`∑ₖᵢ cₖᵢ Qₖ(x)∂_{bᵢ}∂^{2l}δ = 2ᵖ l!/(l − p)! ∑ₖᵢ cₖᵢ Qₖ(∂)∂_{bᵢ}∂^{2l−2p}δ` for `l ≥ p`, `0` for
`l < p`. -/
theorem sum_solidMul_lineDerivOp_negLapPowDelta {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℕ}
    {Q : ι → V → ℝ} (hQ : ∀ k, IsSolidHarmonic p (Q k)) (b : κ → V) (c : ι → κ → ℝ)
    (hc : ∀ x, ∑ k, ∑ i, c k i * dirDeriv (b i) (Q k) x = 0) (l : ℕ) :
    ∑ k, ∑ i, (c k i : ℂ) • solidMul V (Q k) (∂_{b i} (negLapPowDelta V l)) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        ∑ k, ∑ i, (c k i : ℂ) • polyDerivOp V (Q k) p (∂_{b i} (negLapPowDelta V (l - p)))
      else 0 := by
  have h0 : ∑ k, ∑ i, (c k i : ℂ) • solidMul V (dirDeriv (b i) (Q k)) (negLapPowDelta V l) =
      0 := by
    ext φ
    have hsum : ∑ k, ∑ i, (c k i : ℂ) • schwartzMul (dirDeriv (b i) (Q k)) φ = 0 := by
      ext x
      simp only [sum_apply, smul_apply, smul_eq_mul,
        schwartzMul_apply ((hQ _).hasTemperateGrowth_dirDeriv _), zero_apply]
      have := congrArg (fun r : ℝ => (r : ℂ) * φ x) (hc x)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, zero_mul,
        Complex.ofReal_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have := congrArg (negLapPowDelta V l) hsum
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [sum_apply, smul_apply, solidMul_apply, smul_eq_mul]
    rw [this]
    rfl
  simp_rw [(hQ _).solidMul_lineDerivOp, smul_sub, Finset.sum_sub_distrib, h0, sub_zero,
    (hQ _).lineDerivOp_solidMul_negLapPowDelta]
  split_ifs
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  · simp

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.HarmonicGeneralizedCK
public import CliffordAnalysis.Smooth.NormalConjugatedDirac

/-!
# The plane wave decomposition of the harmonic generalized CK extension

[DG26, Theorem 4.3, p. 13; Propositions 6.9 and 6.14, pp. 23, 25]. Write `σ = σ(S^{m−1})`, so
that the constant `Γ(m/2)/(2π^{m/2})` of the source is `1/σ` (`inv_sphereMeasure_real_univ`), and
`λ = ⟨x, ω⟩`. For `A₀`, `A₁` analytic at `t₀`, near `(t₀, 0)`,

`σ HGCK[A₀, A₁](x₀, x) = ∫_{S^{m−1}} [∑ⱼ (λω)^{2j} A₀^{(2j)}(x₀)/(2j)! +
  m ∑ⱼ (λω)^{2j+1} A₁^{(2j)}(x₀)/(2j+1)!] dσ(ω)`

(`smul_harmonicGeneralizedCK_eq_integral_cosh_sinh`), that is
`∫ [cosh(λω∂₀)[A₀] + m sinh(λω∂₀)[𝒜₁]]` for any primitive `𝒜₁` of `A₁`
(`smul_harmonicGeneralizedCK_eq_integral_cosh_sinh_primitive`). The proof is the source's in
another order: `HGCK[A₀, A₁] = ½(GCK[A₀](x) + GCK[A₀](−x)) + (m/2)(GCK[𝒜₁](x) − GCK[𝒜₁](−x))`
(`exists_harmonicGeneralizedCK_eq_generalizedCKSeries`), each generalized CK extension is the
mean of `exp(λω∂₀)` over the sphere [DDG23, Theorem 5.2]
(`smul_generalizedCKAnalytic_eq_integral_tsum_iteratedDeriv`), and `x ↦ −x` changes `λ` into
`−λ`, so the half sum keeps the even and the half difference the odd terms of the exponential.

**Departure.** The source prints `m sinh(λω∂₀)[A₁]`, whose terms (4.4) carry `∂^{2j+1}A₁`; the
computation of its proof gives `∂^{2j}A₁ = ∂^{2j+1}𝒜₁`, one derivative fewer. The printed formula
fails already for `(A₀, A₁) = (0, 1)`: `HGCK[0, 1] = x` (`harmonicGeneralizedCK_zero_const`), while
every odd derivative of a constant vanishes, so the printed right side is `0`
(`smul_harmonicGeneralizedCK_ne_integral_printed`). Proposition 6.9 (`A₁ = 0`) is unaffected
(`smul_harmonicGeneralizedCK_pow_zero_eq_integral_cosh`); Proposition 6.14,
`H¹_k = HGCK[0, x₀ᵏ] = (Γ(m + 1)/π^{m/2}) ∫ sinh(λω∂₀) x₀ᵏ`, inherits the extra derivative and
also has the constant `Γ(m + 1)` where `m/σ = Γ(m/2 + 1)/π^{m/2}` is due: corrected,
`H¹_k = (Γ(m/2 + 1)/π^{m/2}) ∫ sinh(λω∂₀)[x₀^{k+1}/(k + 1)]`
(`harmonicGeneralizedCK_zero_pow_eq_integral_sinh`), and the printed form fails at `k = 0`
(`harmonicGeneralizedCK_zero_pow_zero_ne_integral_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The constants -/

/-- **The constant of [DG26, Theorem 4.3, p. 13]**: `Γ(m/2)/(2π^{m/2}) = 1/σ(S^{m−1})`, with
`π^{m/2} = √π^m`. -/
theorem inv_sphereMeasure_real_univ (hn : n ≠ 0) :
    ((sphereMeasure n).real univ)⁻¹ = Real.Gamma (n / 2) / (2 * Real.sqrt Real.pi ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hG : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hπ : Real.sqrt Real.pi ^ n ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [sphereMeasure_real_univ_eq_two_mul]
  field_simp

/-- **The constant of the corrected [DG26, Proposition 6.14, p. 25]**:
`m/σ(S^{m−1}) = Γ(m/2 + 1)/π^{m/2}`, with `π^{m/2} = √π^m`. -/
theorem natCast_div_sphereMeasure_real_univ (hn : n ≠ 0) :
    (n : ℝ) / (sphereMeasure n).real univ = Real.Gamma (n / 2 + 1) / Real.sqrt Real.pi ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hG : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hπ : Real.sqrt Real.pi ^ n ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [sphereMeasure_real_univ]
  field_simp

/-! ## The exponential plane wave, termwise -/

/-- The `j`-th term `(⟨x, ω⟩ ω)ʲ f₀⁽ʲ⁾(x₀)/j!` of `exp(⟨x, ω⟩ ω ∂₀) f₀(x₀)`, in coordinates. -/
private def pwTerm (f₀ : ℝ → EuclideanCliffordCoordinates n) (p : ℝ × EuclideanPoint n)
    (ω : unitSphere n) (j : ℕ) : EuclideanCliffordCoordinates n :=
  ((j ! : ℝ)⁻¹) • 𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ j *
    (𝔈).symm (iteratedDeriv j f₀ p.1))

private theorem pwTerm_neg (f₀ : ℝ → EuclideanCliffordCoordinates n) (p : ℝ × EuclideanPoint n)
    (ω : unitSphere n) (j : ℕ) :
    pwTerm f₀ (p.1, -p.2) ω j = ((-1 : ℝ) ^ j) • pwTerm f₀ p ω j := by
  simp only [pwTerm, neg_dotProduct, smul_pow, smul_mul_assoc, map_smul]
  rw [neg_pow, smul_smul]
  module

private theorem continuous_pwTerm (f₀ : ℝ → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) (j : ℕ) : Continuous fun ω => pwTerm f₀ p ω j := by
  simp only [pwTerm, smul_pow, smul_mul_assoc, map_smul]
  exact (continuous_const (y := ((j ! : ℝ)⁻¹))).smul
    (((continuous_dotProduct_spherePoint p.2).pow j).smul (continuous_ι_spherePoint_pow_mul _ j))

/-- Near an analytic point the exponential plane wave series is dominated uniformly in `ω`. -/
private theorem exists_bound_pwTerm {f₀ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f₀ t₀) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      ∃ C : ℕ → ℝ, Summable C ∧ ∀ ω j, ‖pwTerm f₀ p ω j‖ ≤ C j := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  obtain ⟨P, r, hP⟩ := hf
  obtain ⟨R, -, hR1, hRr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hP.r_pos
  have hR : 0 < R := ENNReal.ofReal_pos.1 hR1
  refine ⟨R, hR, fun p hp => ?_⟩
  set y := p.1 - t₀
  have hy0 : |y| < R := lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hp
  have hy : (‖y‖₊ : ENNReal) < r := by
    refine lt_of_le_of_lt ?_ hRr
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hy0.le
  have hP' := hP.changeOrigin hy
  rw [show t₀ + y = p.1 by ring] at hP'
  set R' := R - |y|
  have hR' : 0 < R' := by simp only [R']; linarith
  have hR'r : ENNReal.ofReal R' ≤ r - ‖y‖₊ := by
    rw [ENNReal.le_sub_iff_add_le_right ENNReal.coe_ne_top hy.le, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, Real.norm_eq_abs, ← ENNReal.ofReal_add hR'.le (abs_nonneg _),
      show R' + |y| = R by simp only [R']; ring]
    exact hRr.le
  obtain ⟨hc, hfc⟩ := powSeries_of_hasFPowerSeriesOnBall hP' hR' hR'r
  set c : ℕ → EuclideanCliffordAlgebra n := fun k => (𝔈).symm ((P.changeOrigin y).coeff k)
  have hx : euclideanNorm p.2 < R' := by simp only [R', y]; linarith
  have hI : IsOpen {s : ℝ | |s - p.1| < R'} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : f₀ =ᶠ[𝓝 p.1] fun s => ∑' k, (s - p.1) ^ k • 𝔈 (c k) := by
    filter_upwards [hI.mem_nhds (by simpa using hR')] with s hs
    exact hfc s hs
  have hd : ∀ j, iteratedDeriv j f₀ p.1 = (j ! : ℝ) • 𝔈 (c j) := by
    intro j
    rw [iteratedDeriv_eq_iteratedFDeriv, (hev.iteratedFDeriv ℝ j).eq_of_nhds,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_powSeries hc j (by simpa using hR'),
      powDerivSeries, tsum_eq_single 0]
    · simp [Nat.descFactorial_self, c]
    · intro a ha
      simp [zero_pow ha]
  refine ⟨fun j => K * euclideanNorm p.2 ^ j * ‖𝔈 (c j)‖, ?_, fun ω j => ?_⟩
  · exact ((hc _ (euclideanNorm_nonneg _) hx).mul_left K).congr fun j => by ring
  · rw [pwTerm, hd j, map_smul, LinearEquiv.symm_apply_apply, mul_smul_comm, map_smul, smul_smul,
      inv_mul_cancel₀ (by positivity : (j ! : ℝ) ≠ 0), one_smul]
    have h := norm_planeWave_pow_mul_le hK hKx 0 (p.2 ⬝ᵥ spherePoint ω) ω (c j) j
    simp only [map_zero, zero_add, abs_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_spherePoint_le p.2 ω) j) (by linarith))
      (norm_nonneg _))

/-- Near an analytic point: the exponential plane wave series converges for every `ω`, its sum is
integrable over the sphere, and its mean is the generalized CK extension [DDG23, Theorem 5.2]. -/
private theorem exists_pwTerm (hn : n ≠ 0) {f₀ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f₀ t₀) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      (∀ ω, Summable (pwTerm f₀ p ω)) ∧
        Integrable (fun ω => ∑' j, pwTerm f₀ p ω j) (sphereMeasure n) ∧
        (sphereMeasure n).real univ • 𝔈 (generalizedCKAnalytic f₀ p) =
          ∫ ω, ∑' j, pwTerm f₀ p ω j ∂sphereMeasure n := by
  obtain ⟨ε₁, hε₁, hB⟩ := exists_bound_pwTerm hf
  obtain ⟨ε₂, hε₂, hE⟩ := smul_generalizedCKAnalytic_eq_integral_tsum_iteratedDeriv hn hf
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hB p (hp.trans_le (min_le_left _ _))
  refine ⟨fun ω => hC.of_norm_bounded fun j => hCb ω j,
    integrable_sphereMeasure_of_continuous
      (continuous_tsum (continuous_pwTerm f₀ p) hC fun j ω => hCb ω j),
    hE p (hp.trans_le (min_le_right _ _))⟩

/-- `½(∑ aⱼ + ∑ (−1)ʲ aⱼ) = ∑ a_{2j}`. -/
private theorem half_tsum_add_neg_one_pow {a : ℕ → EuclideanCliffordCoordinates n}
    (ha : Summable a) :
    (1 / 2 : ℝ) • (∑' j, a j + ∑' j, ((-1 : ℝ) ^ j) • a j) = ∑' j, a (2 * j) ∧
      (1 / 2 : ℝ) • (∑' j, a j - ∑' j, ((-1 : ℝ) ^ j) • a j) = ∑' j, a (2 * j + 1) := by
  have he : Summable fun j => a (2 * j) := ha.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun j => a (2 * j + 1) :=
    ha.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hE : (fun k => ((-1 : ℝ) ^ (2 * k)) • a (2 * k)) = fun k => a (2 * k) :=
    funext fun k => by simp [pow_mul]
  have hO : (fun k => ((-1 : ℝ) ^ (2 * k + 1)) • a (2 * k + 1)) = fun k => -a (2 * k + 1) :=
    funext fun k => by simp [pow_succ, pow_mul]
  have e := tsum_even_add_odd (f := fun j => ((-1 : ℝ) ^ j) • a j)
    (by rw [hE]; exact he) (by rw [hO]; exact ho.neg)
  beta_reduce at e
  rw [hE, hO, tsum_neg] at e
  rw [← e, ← tsum_even_add_odd he ho]
  constructor <;> module

/-! ## Theorem 4.3, corrected -/

/-- **The plane wave decomposition of the harmonic generalized CK extension** [DG26, Theorem 4.3,
p. 13], corrected, `n ≥ 1`: for `A₀`, `A₁` analytic at `t₀`, near `(t₀, 0)`,
`σ HGCK[A₀, A₁](x₀, x) = ∫_{S^{m−1}} [cosh(⟨x, ω⟩ω∂₀)[A₀](x₀) + m ∑ⱼ (⟨x, ω⟩ω)^{2j+1}
A₁^{(2j)}(x₀)/(2j + 1)!] dσ(ω)`, `σ = σ(S^{m−1})`, so that `1/σ = Γ(m/2)/(2π^{m/2})` is the
source's constant (`inv_sphereMeasure_real_univ`). The second sum is `sinh(⟨x, ω⟩ω∂₀)` applied to
a primitive of `A₁` (`smul_harmonicGeneralizedCK_eq_integral_cosh_sinh_primitive`), not to `A₁`
as printed (`smul_harmonicGeneralizedCK_ne_integral_printed`). -/
theorem smul_harmonicGeneralizedCK_eq_integral_cosh_sinh (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀)
    (h₁ : AnalyticAt ℝ A₁ t₀) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      (sphereMeasure n).real univ • 𝔈 (harmonicGeneralizedCK n A₀ A₁ p) =
        ∫ ω, (∑' j : ℕ, (((2 * j) ! : ℝ)⁻¹) •
            𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j) *
              (𝔈).symm (iteratedDeriv (2 * j) A₀ p.1)) +
          (n : ℝ) • ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
            𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j + 1) *
              (𝔈).symm (iteratedDeriv (2 * j) A₁ p.1))) ∂sphereMeasure n := by
  obtain ⟨R, hR, c, d, hc, hd, hfc, hgd, hEq⟩ :=
    exists_harmonicGeneralizedCK_eq_generalizedCKSeries hn h₀ h₁
  set g : ℝ → EuclideanCliffordCoordinates n := fun s => ∑' k, (s - t₀) ^ k • 𝔈 (d k)
  have hg : AnalyticAt ℝ g t₀ := analyticAt_powSeries hR hd
  obtain ⟨ε₁, hε₁, H₀⟩ := exists_pwTerm hn h₀
  obtain ⟨ε₂, hε₂, Hg⟩ := exists_pwTerm hn hg
  refine ⟨min R (min ε₁ ε₂), lt_min hR (lt_min hε₁ hε₂), fun p hp => ?_⟩
  set q : ℝ × EuclideanPoint n := (p.1, -p.2)
  have hq : |q.1 - t₀| + euclideanNorm q.2 < min R (min ε₁ ε₂) := by
    simpa [q, euclideanNorm_neg] using hp
  have hpR := hp.trans_le (min_le_left _ _)
  have hqR := hq.trans_le (min_le_left _ _)
  have hp1 := hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hq1 := hq.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hp2 := hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq2 := hq.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hs₀, hi₀, he₀⟩ := H₀ p hp1
  obtain ⟨-, hi₀', he₀'⟩ := H₀ q hq1
  obtain ⟨hsg, hig, heg⟩ := Hg p hp2
  obtain ⟨-, hig', heg'⟩ := Hg q hq2
  -- the primitive's odd derivatives are the even derivatives of `A₁`
  have hp1' : |p.1 - t₀| < R :=
    lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hpR
  have hI : IsOpen {s : ℝ | |s - t₀| < R} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hdg : deriv g =ᶠ[𝓝 p.1] A₁ := by
    filter_upwards [hI.mem_nhds hp1'] with s hs
    exact (hgd s hs).deriv
  have hodd : ∀ j, iteratedDeriv (2 * j + 1) g p.1 = iteratedDeriv (2 * j) A₁ p.1 := fun j => by
    rw [iteratedDeriv_succ', iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      (hdg.iteratedFDeriv ℝ (2 * j)).eq_of_nhds]
  -- the half sums of the four extensions
  have hHG : (sphereMeasure n).real univ • 𝔈 (harmonicGeneralizedCK n A₀ A₁ p) =
      (1 / 2 : ℝ) • ((sphereMeasure n).real univ • 𝔈 (generalizedCKAnalytic A₀ p) +
          (sphereMeasure n).real univ • 𝔈 (generalizedCKAnalytic A₀ q)) +
        ((n : ℝ) / 2) • ((sphereMeasure n).real univ • 𝔈 (generalizedCKAnalytic g p) -
          (sphereMeasure n).real univ • 𝔈 (generalizedCKAnalytic g q)) := by
    rw [hEq p hpR, generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc hpR,
      generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc hqR,
      generalizedCKSeries_eq_generalizedCKAnalytic hn hd (fun s _ => rfl) hpR,
      generalizedCKSeries_eq_generalizedCKAnalytic hn hd (fun s _ => rfl) hqR]
    simp only [map_add, map_smul, map_sub]
    module
  have hint : ∫ ω, ((1 / 2 : ℝ) • (∑' j, pwTerm A₀ p ω j + ∑' j, pwTerm A₀ q ω j) +
      ((n : ℝ) / 2) • (∑' j, pwTerm g p ω j - ∑' j, pwTerm g q ω j)) ∂sphereMeasure n =
      (1 / 2 : ℝ) • ((∫ ω, ∑' j, pwTerm A₀ p ω j ∂sphereMeasure n) +
          ∫ ω, ∑' j, pwTerm A₀ q ω j ∂sphereMeasure n) +
        ((n : ℝ) / 2) • ((∫ ω, ∑' j, pwTerm g p ω j ∂sphereMeasure n) -
          ∫ ω, ∑' j, pwTerm g q ω j ∂sphereMeasure n) := by
    rw [integral_add, integral_smul, integral_smul, integral_add hi₀ hi₀', integral_sub hig hig']
    · exact (hi₀.add hi₀').smul (1 / 2 : ℝ)
    · exact (hig.sub hig').smul ((n : ℝ) / 2)
  rw [hHG, he₀, he₀', heg, heg', ← hint]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [q, pwTerm_neg]
  rw [(half_tsum_add_neg_one_pow (hs₀ ω)).1, show ((n : ℝ) / 2) = (n : ℝ) * (1 / 2) by ring,
    mul_smul, (half_tsum_add_neg_one_pow (hsg ω)).2]
  simp only [pwTerm, hodd]

/-- **[DG26, Theorem 4.3, p. 13], corrected, with a primitive**: for `A₀`, `A₁` analytic at `t₀`
and `𝒜₁` with `𝒜₁′ = A₁` near `t₀`, near `(t₀, 0)`,
`σ HGCK[A₀, A₁](x₀, x) = ∫_{S^{m−1}} [cosh(⟨x, ω⟩ω∂₀)[A₀](x₀) + m sinh(⟨x, ω⟩ω∂₀)[𝒜₁](x₀)] dσ(ω)`,
the two operators through their series (4.3), (4.4). -/
theorem smul_harmonicGeneralizedCK_eq_integral_cosh_sinh_primitive (hn : n ≠ 0)
    {A₀ A₁ 𝒜₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀)
    (h₁ : AnalyticAt ℝ A₁ t₀) (h𝒜 : deriv 𝒜₁ =ᶠ[𝓝 t₀] A₁) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      (sphereMeasure n).real univ • 𝔈 (harmonicGeneralizedCK n A₀ A₁ p) =
        ∫ ω, (∑' j : ℕ, (((2 * j) ! : ℝ)⁻¹) •
            𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j) *
              (𝔈).symm (iteratedDeriv (2 * j) A₀ p.1)) +
          (n : ℝ) • ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
            𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j + 1) *
              (𝔈).symm (iteratedDeriv (2 * j + 1) 𝒜₁ p.1))) ∂sphereMeasure n := by
  obtain ⟨ε, hε, H⟩ := smul_harmonicGeneralizedCK_eq_integral_cosh_sinh hn h₀ h₁
  obtain ⟨δ, hδ, hδA⟩ := Metric.eventually_nhds_iff.1 h𝒜
  refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
  have hp1 : |p.1 - t₀| < δ :=
    lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _))
      (hp.trans_le (min_le_right _ _))
  have hI : IsOpen {s : ℝ | dist s t₀ < δ} := isOpen_lt (continuous_id.dist continuous_const)
    continuous_const
  have hdg : deriv 𝒜₁ =ᶠ[𝓝 p.1] A₁ := by
    filter_upwards [hI.mem_nhds (show dist p.1 t₀ < δ by rwa [Real.dist_eq])] with s hs
    exact hδA hs
  have hodd : ∀ j, iteratedDeriv (2 * j + 1) 𝒜₁ p.1 = iteratedDeriv (2 * j) A₁ p.1 := fun j => by
    rw [iteratedDeriv_succ', iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      (hdg.iteratedFDeriv ℝ (2 * j)).eq_of_nhds]
  simp only [hodd]
  exact H p (hp.trans_le (min_le_left _ _))

/-! ## Theorem 4.3 as printed fails -/

/-- **`HGCK[0, 1] = x`**, everywhere: the odd Bessel operator of a constant is its value over
`P(1) = m`. -/
theorem harmonicGeneralizedCK_zero_const (p : ℝ × EuclideanPoint n) :
    harmonicGeneralizedCK n 0 (fun _ => 𝔈 1) p = ιₙ p.2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hx : p.2 = 0 := Subsingleton.elim _ _
    rw [hx, map_zero]
    simp [harmonicGeneralizedCK, generalizedCKBesselEvenOp]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hE : generalizedCKBesselEvenOp n (euclideanNorm p.2) 0 p.1 = 0 := by
    simp [generalizedCKBesselEvenOp]
  have hO : generalizedCKBesselOddOp n (euclideanNorm p.2) (fun _ => 𝔈 1) p.1 =
      (1 / (n : ℝ)) • 𝔈 1 := by
    rw [generalizedCKBesselOddOp, tsum_eq_single 0]
    · simp [generalizedCKOddCoeff, appellDenominator, positionPowerDiracConstant]
    · intro k hk
      simp [iteratedDeriv_const, hk]
  rw [harmonicGeneralizedCK, hE, hO, zero_add, map_smul, LinearEquiv.symm_apply_apply, map_smul,
    LinearEquiv.symm_apply_apply, mul_smul_comm, mul_one, smul_smul, mul_one_div_cancel hn',
    one_smul]

/-- The odd derivatives of a constant vanish, so `sinh(⟨x, ω⟩ω∂₀)[1] = 0`. -/
private theorem tsum_sinh_const_eq_zero (v : EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) (ω : unitSphere n) :
    ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
      𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j + 1) *
        (𝔈).symm (iteratedDeriv (2 * j + 1) (fun _ => v) p.1)) = 0 := by
  simp [iteratedDeriv_const]

/-- **[DG26, Theorem 4.3, p. 13], as printed, fails**, `n ≥ 1`: for `(A₀, A₁) = (0, 1)` the
printed right side `∫ [cosh(⟨x, ω⟩ω∂₀)[A₀] + m sinh(⟨x, ω⟩ω∂₀)[A₁]] dσ(ω)`, with the series
(4.3), (4.4), vanishes, while `σ HGCK[0, 1](x₀, x) = σ x ≠ 0` for `x ≠ 0`. -/
theorem smul_harmonicGeneralizedCK_ne_integral_printed (hn : n ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) :
    (sphereMeasure n).real univ • 𝔈 (harmonicGeneralizedCK n 0 (fun _ => 𝔈 1) p) ≠
      ∫ ω, (∑' j : ℕ, (((2 * j) ! : ℝ)⁻¹) •
          𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j) *
            (𝔈).symm (iteratedDeriv (2 * j) (0 : ℝ → EuclideanCliffordCoordinates n) p.1)) +
        (n : ℝ) • ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
          𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j + 1) *
            (𝔈).symm (iteratedDeriv (2 * j + 1) (fun _ => 𝔈 1) p.1))) ∂sphereMeasure n := by
  have h0 : ∀ j, iteratedDeriv j (0 : ℝ → EuclideanCliffordCoordinates n) p.1 = 0 := fun j => by
    rw [show (0 : ℝ → EuclideanCliffordCoordinates n) = fun _ => 0 from rfl, iteratedDeriv_const]
    simp
  simp only [h0, tsum_sinh_const_eq_zero, map_zero, mul_zero, smul_zero, tsum_zero, add_zero,
    integral_zero, harmonicGeneralizedCK_zero_const]
  exact smul_ne_zero (sphereMeasure_real_univ_pos (Nat.pos_of_ne_zero hn)).ne'
    ((LinearEquiv.map_ne_zero_iff _).2 (ι_ne_zero_of_ne_zero hp))

/-! ## Propositions 6.9 and 6.14 -/

/-- `s ↦ sᵏ v` is analytic everywhere. -/
theorem analyticAt_pow_smul (k : ℕ) (v : EuclideanCliffordCoordinates n) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => s ^ k • v) t :=
  (analyticAt_id.pow k).smul analyticAt_const

/-- **[DG26, Proposition 6.9, p. 23]**, `n ≥ 1`: near every axis point,
`σ HGCK[x₀ᵏ, 0](x₀, x) = ∫_{S^{m−1}} cosh(⟨x, ω⟩ω∂₀) x₀ᵏ dσ(ω)`, with `1/σ = Γ(m/2)/(2π^{m/2})`
(`inv_sphereMeasure_real_univ`); the source states it for odd `m`, where
`HGCK[x₀ᵏ, 0] = 𝒫ᵏ_m` by its Theorem 6.8. -/
theorem smul_harmonicGeneralizedCK_pow_zero_eq_integral_cosh (hn : n ≠ 0) (k : ℕ) (t₀ : ℝ) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      (sphereMeasure n).real univ •
          𝔈 (harmonicGeneralizedCK n (fun t : ℝ => t ^ k • 𝔈 1) 0 p) =
        ∫ ω, ∑' j : ℕ, (((2 * j) ! : ℝ)⁻¹) •
          𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j) *
            (𝔈).symm (iteratedDeriv (2 * j) (fun t : ℝ => t ^ k • 𝔈 1) p.1)) ∂sphereMeasure n := by
  obtain ⟨ε, hε, H⟩ := smul_harmonicGeneralizedCK_eq_integral_cosh_sinh hn
    (A₁ := 0) (analyticAt_pow_smul k (𝔈 1) t₀) analyticAt_const
  refine ⟨ε, hε, fun p hp => ?_⟩
  have h0 : ∀ j, iteratedDeriv j (0 : ℝ → EuclideanCliffordCoordinates n) p.1 = 0 :=
    fun j => by
      show iteratedDeriv j (fun _ : ℝ => (0 : EuclideanCliffordCoordinates n)) p.1 = 0
      rw [iteratedDeriv_const]; simp
  rw [H p hp]
  simp only [h0, map_zero, mul_zero, smul_zero, tsum_zero, add_zero]

/-- **[DG26, Proposition 6.14, p. 25], corrected**, `n ≥ 1`: near every axis point,
`H¹_k = HGCK[0, x₀ᵏ] = (Γ(m/2 + 1)/π^{m/2}) ∫_{S^{m−1}} sinh(⟨x, ω⟩ω∂₀)[x₀^{k+1}/(k + 1)] dσ(ω)`,
`π^{m/2} = √π^m`: the constant is `m/σ` (`natCast_div_sphereMeasure_real_univ`) and `sinh` acts on
a primitive of `x₀ᵏ`. The printed form fails
(`harmonicGeneralizedCK_zero_pow_zero_ne_integral_printed`). -/
theorem harmonicGeneralizedCK_zero_pow_eq_integral_sinh (hn : n ≠ 0) (k : ℕ) (t₀ : ℝ) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      𝔈 (harmonicGeneralizedCK n 0 (fun t : ℝ => t ^ k • 𝔈 1) p) =
        (Real.Gamma (n / 2 + 1) / Real.sqrt Real.pi ^ n) •
          ∫ ω, ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
            𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j + 1) *
              (𝔈).symm (iteratedDeriv (2 * j + 1)
                (fun t : ℝ => (t ^ (k + 1) / ((k : ℝ) + 1)) • 𝔈 1) p.1)) ∂sphereMeasure n := by
  have hder : deriv (fun t : ℝ => (t ^ (k + 1) / ((k : ℝ) + 1)) • 𝔈 1) = fun t => t ^ k • 𝔈 1 := by
    funext t
    have h := ((hasDerivAt_pow (k + 1) t).div_const ((k : ℝ) + 1)).smul_const (𝔈 1)
    rw [h.deriv]
    congr 1
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  obtain ⟨ε, hε, H⟩ := smul_harmonicGeneralizedCK_eq_integral_cosh_sinh_primitive hn
    (A₀ := 0) analyticAt_const (analyticAt_pow_smul k (𝔈 1) t₀)
    (EventuallyEq.of_eq hder)
  refine ⟨ε, hε, fun p hp => ?_⟩
  have h0 : ∀ j, iteratedDeriv j (0 : ℝ → EuclideanCliffordCoordinates n) p.1 = 0 :=
    fun j => by
      show iteratedDeriv j (fun _ : ℝ => (0 : EuclideanCliffordCoordinates n)) p.1 = 0
      rw [iteratedDeriv_const]; simp
  have hσ := (sphereMeasure_real_univ_pos (Nat.pos_of_ne_zero hn)).ne'
  have e := H p hp
  simp only [h0, map_zero, mul_zero, smul_zero, tsum_zero, zero_add, integral_smul] at e
  rw [← natCast_div_sphereMeasure_real_univ hn, div_eq_mul_inv, mul_comm, mul_smul, ← e, smul_smul,
    inv_mul_cancel₀ hσ, one_smul]

/-- **[DG26, Proposition 6.14, p. 25], as printed, fails** at `k = 0`:
`H¹_0 = HGCK[0, 1] = x`, while `(Γ(m + 1)/π^{m/2}) ∫ sinh(⟨x, ω⟩ω∂₀) x₀⁰ dσ(ω) = 0`, every odd
derivative of the constant vanishing; so they differ wherever `x ≠ 0`. -/
theorem harmonicGeneralizedCK_zero_pow_zero_ne_integral_printed {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) :
    𝔈 (harmonicGeneralizedCK n 0 (fun t => t ^ 0 • 𝔈 1) p) ≠
      (Real.Gamma (n + 1) / Real.sqrt Real.pi ^ n) •
        ∫ ω, ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
          𝔈 (((p.2 ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω)) ^ (2 * j + 1) *
            (𝔈).symm (iteratedDeriv (2 * j + 1) (fun t => t ^ 0 • 𝔈 1) p.1)) ∂sphereMeasure n := by
  have e : (fun t : ℝ => t ^ 0 • 𝔈 1) = fun _ => 𝔈 1 := funext fun t => by simp
  rw [e]
  simp only [tsum_sinh_const_eq_zero, integral_zero, smul_zero, harmonicGeneralizedCK_zero_const]
  exact (LinearEquiv.map_ne_zero_iff _).2 (ι_ne_zero_of_ne_zero hp)

end CliffordAnalysis

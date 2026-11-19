/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.CauchyTypeIntegral
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal
public import CliffordAnalysis.GeneralizedPower.Derivative
public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic

/-!
# Integral representation of the generalized powers

[DSS92, III.3.2, (3.4)–(3.7), pp. 334–335]. For `Pₖ` homogeneous monogenic of degree `k` in
`x ∈ ℝⁿ` and `−1 < α < n + 2k − 1`, the Cauchy type integral of `tᵅ` along the half line,

`Λ(x) = ∫₀^∞ tᵅ Eₖ(x₀ + t, x) dt`,   `Eₖ(x) = x̄ Pₖ(x)/|x|^{n+1+2k}`   (`generalizedPowerIntegral`),

converges and is monogenic off `{(x₀, 0) : x₀ ≤ 0}`
(`smoothCKMonogenicOnNhd_generalizedPowerIntegral`), and for `n ≥ 2` it is a combination of the
generalized powers of `CKSmooth/GeneralizedPower.lean`: on `{|x₀| < |x|}`,

`Λ = σ(α + 1) CK(|x|^{α+1−n−2k} Pₖ) − σ(α) CK(x |x|^{α−n−2k} Pₖ)`
  (`eqOn_generalizedPowerIntegral`),

`σ(β) = Γ((β+1)/2) Γ(a − (β+1)/2)/(2 Γ(a))`, `a = (n + 1)/2 + k`, the source's `σ_{m,k}` without
its factor `1/A_{m+1}`. For `0 < α < n + 2k − 1`, `∂₀Λ_α = −α Λ_{α−1}` on `{|x₀| < |x|}`
(`eqOn_smoothCKTimeDerivative_generalizedPowerIntegral`), the source's recursion formula before
(3.5) [DSS92, III.3.2, p. 334].

## The argument

On `x₀ = 0` the kernel is `(t² + |x|²)^{−a} (t − x) Pₖ(x)`, and the Beta integral `∫₀^∞ t^β (t² +
ρ)^{−a} dt = ρ^{(β+1)/2 − a} σ(β)` (`integral_rpow_mul_sq_add_rpow_neg`; through `(1 + s²)^{−a}` as
a Gamma integral and the half-line Gaussian, `integral_rpow_mul_one_add_sq_rpow_neg`) gives `Λ(0,
x)` (`generalizedPowerIntegral_zero_fst`). Off the half line `|(x₀ + t, x)|² ≥ c (1 +
t)²` uniformly on compact sets (`exists_ckNormSq_shift_ge`), so the integrand is dominated by `C tᵅ
(1 + t)^{−(n+2k)}` (`exists_norm_generalizedPowerIntegrand_le`); the truncations `∫_{1/N}^N` are
Cauchy type integrals (`GeneralizedPower/CauchyTypeIntegral.lean`), monogenic, and converge locally
uniformly, so Weierstrass' theorem applies. Both sides of the representation are monogenic on the
connected set `{|x₀| < |x|}` and agree on `x₀ = 0`, so they agree there. The continuation in `α` and
the residues at the poles are `GeneralizedPower/IntegralContinuation.lean`. The derivative follows
from the representation, the derivative relations of the generalized powers
(`GeneralizedPower/Derivative.lean`) and `σ(α + 1)(n + 2k − 1 − α) = α σ(α − 1)`
(`betaHalf_add_one_mul`, `betaHalf_add_one_mul_of_ne`), through the derivative of the closed form
(`eqOn_smoothCKTimeDerivative_betaHalf_generalizedPower`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

namespace CliffordAnalysis

/-! ## A Beta integral -/

/-- `∫₀^∞ s^β e^{−u s²} ds = ½ Γ((β+1)/2) u^{−(β+1)/2}`. -/
theorem integral_rpow_mul_exp_neg_mul_sq_Ioi {β u : ℝ} (hβ : -1 < β) (hu : 0 < u) :
    ∫ s in Ioi (0 : ℝ), s ^ β * exp (-(u * s ^ 2)) =
      u ^ (-((β + 1) / 2)) * (1 / 2) * Gamma ((β + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow two_pos hβ hu
  simp_rw [neg_mul, ← rpow_two, neg_div] at h ⊢
  exact h

/-- **The Beta integral** `∫₀^∞ s^β (1 + s²)^{−a} ds = Γ(b) Γ(a − b)/(2 Γ(a))`, `b = (β+1)/2`,
for `−1 < β` and `b < a`; the integrand is integrable. -/
theorem integral_rpow_mul_one_add_sq_rpow_neg {β a : ℝ} (hβ : -1 < β) (hba : (β + 1) / 2 < a) :
    IntegrableOn (fun s : ℝ => s ^ β * (1 + s ^ 2) ^ (-a)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s ^ β * (1 + s ^ 2) ^ (-a) =
        Gamma ((β + 1) / 2) * Gamma (a - (β + 1) / 2) / (2 * Gamma a) := by
  set b := (β + 1) / 2 with hb_def
  have hb : 0 < b := by rw [hb_def]; linarith
  have ha : 0 < a := hb.trans hba
  have hΓa : 0 < Gamma a := Gamma_pos_of_pos ha
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  set F : ℝ → ℝ → ℝ := fun u s => u ^ (a - 1) * exp (-u) * (s ^ β * exp (-(u * s ^ 2)))
  have hF0 : ∀ u ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ), 0 ≤ F u s := fun u hu s hs => by
    have := rpow_nonneg (le_of_lt hu) (a - 1)
    have := rpow_nonneg (le_of_lt hs) β
    positivity
  -- the integral in `s` first
  have hs_int : ∀ u ∈ Ioi (0 : ℝ),
      ∫ s in Ioi (0 : ℝ), F u s = (1 / 2 * Gamma b) * (exp (-u) * u ^ ((a - b) - 1)) := by
    intro u hu
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_sq_Ioi hβ hu]
    have : u ^ (a - 1) * u ^ (-b) = u ^ ((a - b) - 1) := by
      rw [← rpow_add hu]; ring_nf
    rw [← hb_def]
    calc u ^ (a - 1) * exp (-u) * (u ^ (-b) * (1 / 2) * Gamma b)
        = (1 / 2 * Gamma b) * (exp (-u) * (u ^ (a - 1) * u ^ (-b))) := by ring
      _ = _ := by rw [this]
  -- the integral in `u` first
  have hu_int : ∀ s ∈ Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), F u s =
      Gamma a * (s ^ β * (1 + s ^ 2) ^ (-a)) := by
    intro s hs
    have h := integral_rpow_mul_exp_neg_mul_Ioi ha (show 0 < 1 + s ^ 2 by positivity)
    have hfun : ∀ u, F u s = s ^ β * (u ^ (a - 1) * exp (-((1 + s ^ 2) * u))) := fun u => by
      simp only [F]
      rw [show -((1 + s ^ 2) * u) = -u + -(u * s ^ 2) by ring, exp_add]
      ring
    simp_rw [hfun]
    rw [integral_const_mul, h, one_div, inv_rpow (by positivity), ← rpow_neg (by positivity)]
    ring
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [Function.uncurry_def, F]
    fun_prop
  have hint : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact ((integrableOn_rpow_mul_exp_neg_mul_sq hu hβ).const_mul (u ^ (a - 1) * exp (-u))).congr
        (Eventually.of_forall fun s => by simp [F, neg_mul])
    · have hg : IntegrableOn (fun u : ℝ => (1 / 2 * Gamma b) * (exp (-u) * u ^ ((a - b) - 1)))
          (Ioi 0) := (GammaIntegral_convergent (by linarith)).const_mul _
      refine IntegrableOn.congr_fun hg (fun u hu => ?_) measurableSet_Ioi
      simp only [Function.uncurry_apply_pair]
      rw [← hs_int u hu]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 u hu s hs)]
  have hint' := hint
  rw [integrable_prod_iff' hmeas] at hint'
  have hmarg : IntegrableOn (fun s : ℝ => s ^ β * (1 + s ^ 2) ^ (-a)) (Ioi 0) := by
    have h2 := hint'.2.const_mul (Gamma a)⁻¹
    refine IntegrableOn.congr_fun h2 (fun s hs => ?_) measurableSet_Ioi
    simp only [Function.uncurry_apply_pair]
    rw [show ∫ u, ‖F u s‖ ∂μ = ∫ u in Ioi 0, F u s from
      setIntegral_congr_fun measurableSet_Ioi fun u hu => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 u hu s hs)], hu_int s hs,
      inv_mul_cancel_left₀ hΓa.ne']
  refine ⟨hmarg, ?_⟩
  have hswap := integral_integral_swap hint
  rw [setIntegral_congr_fun measurableSet_Ioi hs_int, integral_const_mul,
    ← Gamma_eq_integral (by linarith), setIntegral_congr_fun measurableSet_Ioi hu_int,
    integral_const_mul] at hswap
  field_simp
  linarith [hswap]

/-- The constant `Γ(b) Γ(a − b)/(2 Γ(a))`, `b = (β + 1)/2`, of the Beta integral. -/
def betaHalf (β a : ℝ) : ℝ := Gamma ((β + 1) / 2) * Gamma (a - (β + 1) / 2) / (2 * Gamma a)

/-- **The scaled Beta integral**: for `ρ > 0`,
`∫₀^∞ t^β (t² + ρ)^{−a} dt = ρ^{(β+1)/2 − a} Γ(b) Γ(a − b)/(2 Γ(a))`, the integrand integrable. -/
theorem integral_rpow_mul_sq_add_rpow_neg {β a ρ : ℝ} (hβ : -1 < β) (hba : (β + 1) / 2 < a)
    (hρ : 0 < ρ) :
    IntegrableOn (fun t : ℝ => t ^ β * (t ^ 2 + ρ) ^ (-a)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ β * (t ^ 2 + ρ) ^ (-a) = ρ ^ ((β + 1) / 2 - a) * betaHalf β a := by
  obtain ⟨hI, hV⟩ := integral_rpow_mul_one_add_sq_rpow_neg hβ hba
  set c := √ρ with hc_def
  have hc : 0 < c := sqrt_pos.2 hρ
  have hc2 : c ^ 2 = ρ := sq_sqrt hρ.le
  have hfun : ∀ s ∈ Ioi (0 : ℝ), (c * s) ^ β * ((c * s) ^ 2 + ρ) ^ (-a) =
      (c ^ β * ρ ^ (-a)) * (s ^ β * (1 + s ^ 2) ^ (-a)) := fun s hs => by
    rw [mul_rpow hc.le (le_of_lt hs),
      show (c * s) ^ 2 + ρ = ρ * (1 + s ^ 2) by rw [mul_pow, hc2]; ring,
      mul_rpow hρ.le (by positivity)]
    ring
  have hcρ : c * (c ^ β * ρ ^ (-a)) = ρ ^ ((β + 1) / 2 - a) := by
    have hcβ : c ^ β = ρ ^ (β / 2) := by
      rw [hc_def, sqrt_eq_rpow, ← rpow_mul hρ.le]; ring_nf
    have hc' : c = ρ ^ (1 / 2 : ℝ) := by rw [hc_def, sqrt_eq_rpow]
    rw [hcβ, hc', ← mul_assoc, ← rpow_add hρ, ← rpow_add hρ]
    ring_nf
  constructor
  · rw [show (0 : ℝ) = c * 0 by rw [mul_zero], ← integrableOn_Ioi_comp_mul_left_iff _ _ hc]
    refine IntegrableOn.congr_fun (hI.const_mul (c ^ β * ρ ^ (-a))) (fun s hs => ?_)
      measurableSet_Ioi
    rw [hfun s hs]
  · have h := integral_comp_mul_left_Ioi' (fun t : ℝ => t ^ β * (t ^ 2 + ρ) ^ (-a)) 0 hc
    rw [mul_zero] at h
    rw [← h, setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul, hV, smul_eq_mul,
      ← mul_assoc, hcρ, betaHalf]

/-! ## The integral -/

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **The integral of the generalized Cauchy kernel against `tᵅ` along the half line**
[DSS92, III.3.2, (3.4), p. 334]: `Λ(x) = ∫₀^∞ tᵅ Eₖ(x₀ + t, x) dt`,
`Eₖ(x) = x̄ Pₖ(x)/|x|^{n+1+2k}`. -/
def generalizedPowerIntegral (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∫ t in Ioi (0 : ℝ), t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2))

/-- The kernel on `x₀ = t`: `Eₖ(t, x) = (t² + |x|²)^{−a} (t Pₖ(x) − x Pₖ(x))`,
`a = (n + 1)/2 + k`. -/
theorem generalizedCauchyKernel_apply (k : ℕ) (P : CliffordPolynomial n) (t : ℝ)
    (x : EuclideanPoint n) :
    generalizedCauchyKernel k P (t, x) = (t ^ 2 + euclideanNormSq x) ^ (-(((n : ℝ) + 1) / 2 + k)) •
      (t • cliffordPolynomialRealize n P x - ιₙ x * cliffordPolynomialRealize n P x) := by
  simp only [generalizedCauchyKernel, ckNormSq, ckParavectorConj, sub_mul,
      Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  congr 2
  ring

/-- **The integral on `x₀ = 0`** [DSS92, III.3.2, p. 334]: for `−1 < α < n + 2k − 1` and `x ≠ 0`,
`Λ(0, x) = σ(α + 1) |x|^{α+1−n−2k} Pₖ(x) − σ(α) x |x|^{α−n−2k} Pₖ(x)`, `σ` the Beta constants. -/
theorem generalizedPowerIntegral_zero_fst {α : ℝ} {k : ℕ} (hα : -1 < α) (hαn : α < n + 2 * k - 1)
    (P : CliffordPolynomial n) {x : EuclideanPoint n} (hx : 0 < euclideanNormSq x) :
    generalizedPowerIntegral α k P (0, x) =
      betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k) •
          (euclideanNormSq x ^ ((α + 1 - n - 2 * k) / 2) • cliffordPolynomialRealize n P x) -
        betaHalf α (((n : ℝ) + 1) / 2 + k) •
          (euclideanNormSq x ^ ((α - n - 2 * k) / 2) •
            (ιₙ x * cliffordPolynomialRealize n P x)) := by
  set a : ℝ := ((n : ℝ) + 1) / 2 + k with ha_def
  set ρ := euclideanNormSq x
  set Px := cliffordPolynomialRealize n P x
  set Q := ιₙ x * Px
  obtain ⟨hI1, hV1⟩ := integral_rpow_mul_sq_add_rpow_neg (β := α + 1) (a := a) (by linarith)
    (by rw [ha_def]; linarith) hx
  obtain ⟨hI0, hV0⟩ := integral_rpow_mul_sq_add_rpow_neg (β := α) (a := a) hα
    (by rw [ha_def]; linarith) hx
  have hfun : ∀ t ∈ Ioi (0 : ℝ),
      t ^ α • ckCoordinates (generalizedCauchyKernel k P) ((0, x).1 + t, (0, x).2) =
      (t ^ (α + 1) * (t ^ 2 + ρ) ^ (-a)) • 𝔈 Px - (t ^ α * (t ^ 2 + ρ) ^ (-a)) • 𝔈 Q := by
    intro t ht
    simp only [ckCoordinates, zero_add]
    rw [generalizedCauchyKernel_apply, ← ha_def, map_smul, map_sub, map_smul,
        rpow_add_one (ne_of_gt ht)]
    simp only [smul_sub, smul_smul]
    congr 2
    ring
  rw [generalizedPowerIntegral, setIntegral_congr_fun measurableSet_Ioi hfun,
    integral_sub (hI1.smul_const _) (hI0.smul_const _), integral_smul_const, integral_smul_const,
    hV1, hV0, map_sub, map_smul, map_smul, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, smul_smul, smul_smul]
  rw [show (α + 1 + 1) / 2 - a = (α + 1 - n - 2 * k) / 2 by rw [ha_def]; ring,
    show (α + 1) / 2 - a = (α - n - 2 * k) / 2 by rw [ha_def]; ring, mul_comm (ρ ^ _),
    mul_comm (ρ ^ _)]

/-! ## Monogenicity off the half line -/

/-- The closed half line `{(x₀, 0) : x₀ ≤ 0}`. -/
def negHalfAxis (n : ℕ) : Set (ℝ × EuclideanPoint n) := {p | p.2 = 0 ∧ p.1 ≤ 0}

theorem isOpen_negHalfAxis_compl : IsOpen (negHalfAxis n)ᶜ :=
  ((isClosed_eq continuous_snd continuous_const).inter
    (isClosed_le continuous_fst continuous_const)).isOpen_compl

/-- Off the half line, `(x₀ + t, x) ≠ 0` for `t ≥ 0`. -/
theorem shift_ne_zero_of_notMem_negHalfAxis {p : ℝ × EuclideanPoint n}
    (hp : p ∈ (negHalfAxis n)ᶜ) {t : ℝ} (ht : 0 ≤ t) : (p.1 + t, p.2) ≠ 0 := by
  intro h0
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  exact hp ⟨h2, by linarith⟩

/-- **Off the half line, `|(x₀ + t, x)|² ≥ c (1 + t)²` uniformly on a compact set.** -/
theorem exists_ckNormSq_shift_ge {K : Set (ℝ × EuclideanPoint n)} (hK : IsCompact K)
    (hKH : K ⊆ (negHalfAxis n)ᶜ) :
    ∃ c > 0, ∀ p ∈ K, ∀ t : ℝ, 0 ≤ t → c * (1 + t) ^ 2 ≤ ckNormSq (p.1 + t, p.2) := by
  obtain ⟨M, hM⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
  have hM' : ∀ p ∈ K, |p.1| ≤ M := fun p hp => by
    simpa [Real.norm_eq_abs] using hM _ ⟨p, hp, rfl⟩
  set T := max (2 * M + 1) 0
  set L := K ×ˢ Icc (0 : ℝ) T
  have hL : IsCompact L := hK.prod isCompact_Icc
  set φ : (ℝ × EuclideanPoint n) × ℝ → ℝ := fun q => ckNormSq (q.1.1 + q.2, q.1.2) / (1 + q.2) ^ 2
  have hφc : ContinuousOn φ L := by
    refine ContinuousOn.div ?_ (by fun_prop) fun q hq => by
      have := hq.2.1; positivity
    exact (continuous_ckNormSq.comp (by fun_prop)).continuousOn
  have hφpos : ∀ q ∈ L, 0 < φ q := fun q hq => by
    have := ckNormSq_pos (shift_ne_zero_of_notMem_negHalfAxis (hKH hq.1) hq.2.1)
    have := hq.2.1
    positivity
  rcases L.eq_empty_or_nonempty with hLe | hLne
  · refine ⟨1 / 4, by norm_num, fun p hp t ht => ?_⟩
    have hT : T < t := by
      by_contra h
      have : (p, t) ∈ L := ⟨hp, ht, not_lt.1 h⟩
      rw [hLe] at this; exact this
    have h1 : (1 + t) / 2 ≤ p.1 + t := by
      have := hM' p hp; have := le_max_left (2 * M + 1) 0; linarith [abs_le.1 (hM' p hp)]
    have h2 := euclideanNormSq_nonneg p.2
    simp only [ckNormSq]
    nlinarith
  obtain ⟨q₀, hq₀, hmin⟩ := hL.exists_isMinOn hLne hφc
  refine ⟨min (1 / 4) (φ q₀), lt_min (by norm_num) (hφpos q₀ hq₀), fun p hp t ht => ?_⟩
  by_cases htT : t ≤ T
  · have hle : φ q₀ ≤ φ (p, t) := hmin (show (p, t) ∈ L from ⟨hp, ht, htT⟩)
    simp only [φ] at hle
    rw [le_div_iff₀ (by positivity)] at hle
    calc min (1 / 4) (φ q₀) * (1 + t) ^ 2 ≤ φ q₀ * (1 + t) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := hle
  · have h1 : (1 + t) / 2 ≤ p.1 + t := by
      have := le_max_left (2 * M + 1) 0; linarith [abs_le.1 (hM' p hp)]
    have h2 := euclideanNormSq_nonneg p.2
    calc min (1 / 4) (φ q₀) * (1 + t) ^ 2 ≤ 1 / 4 * (1 + t) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ _ := by simp only [ckNormSq]; nlinarith

@[deprecated (since := "2026-11-18")] alias exists_ckSqNorm_shift_ge := exists_ckNormSq_shift_ge

/-- **The kernel along the half line decays like `(1 + t)^{−(n+2k)}`**, uniformly on a compact set
off the half line. -/
theorem exists_norm_generalizedCauchyKernel_shift_le (k : ℕ) (P : CliffordPolynomial n)
    {K : Set (ℝ × EuclideanPoint n)} (hK : IsCompact K) (hKH : K ⊆ (negHalfAxis n)ᶜ) :
    ∃ C, ∀ p ∈ K, ∀ t : ℝ, 0 ≤ t →
      ‖ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2)‖ ≤
        C * (1 + t) ^ (-((n : ℝ) + 2 * k)) := by
  obtain ⟨c, hc, hcK⟩ := exists_ckNormSq_shift_ge hK hKH
  have hPc : Continuous fun x => 𝔈 (cliffordPolynomialRealize n P x) :=
    (cliffordPolynomialRealize_smooth P).continuous
  have hι : Continuous fun x : EuclideanPoint n => 𝔈 (ιₙ x) :=
    ((𝔈).toLinearMap ∘ₗ ιₙ).continuous_of_finiteDimensional
  have hQc : Continuous fun x => 𝔈 (ιₙ x * cliffordPolynomialRealize n P x) := by
    have h : (fun x => 𝔈 (ιₙ x * cliffordPolynomialRealize n P x)) =
        fun x => cliffordMulCoord n (𝔈 (ιₙ x)) (𝔈 (cliffordPolynomialRealize n P x)) := by
      funext x; simp [cliffordMulCoord_apply_coords]
    rw [h]
    exact (cliffordMulCoord n).continuous₂.comp₂ hι hPc
  obtain ⟨M, hM⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
  obtain ⟨C₁, hC₁⟩ := (hK.image (hPc.comp continuous_snd)).isBounded.exists_norm_le
  obtain ⟨C₂, hC₂⟩ := (hK.image (hQc.comp continuous_snd)).isBounded.exists_norm_le
  set a : ℝ := ((n : ℝ) + 1) / 2 + k
  have ha : 0 < a := by positivity
  refine ⟨c ^ (-a) * ((M + 1) * C₁ + C₂), fun p hp t ht => ?_⟩
  have hM' : |p.1| ≤ M := by simpa [Real.norm_eq_abs] using hM _ ⟨p, hp, rfl⟩
  have hC₁' : ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ ≤ C₁ := hC₁ _ ⟨p, hp, rfl⟩
  have hC₂' : ‖𝔈 (ιₙ p.2 * cliffordPolynomialRealize n P p.2)‖ ≤ C₂ := hC₂ _ ⟨p, hp, rfl⟩
  have hD := hcK p hp t ht
  have hD0 : 0 < c * (1 + t) ^ 2 := by positivity
  have h1t : 1 ≤ 1 + t := by linarith
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hC₁'
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans hC₂'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM'
  have hcoord : ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2) =
      ckNormSq (p.1 + t, p.2) ^ (-a) • ((p.1 + t) • 𝔈 (cliffordPolynomialRealize n P p.2) -
        𝔈 (ιₙ p.2 * cliffordPolynomialRealize n P p.2)) := by
    simp only [ckCoordinates]
    rw [generalizedCauchyKernel_apply, map_smul, map_sub, map_smul]
    rfl
  have hpow : ckNormSq (p.1 + t, p.2) ^ (-a) ≤ c ^ (-a) * ((1 + t) ^ 2) ^ (-a) := by
    rw [← mul_rpow hc.le (by positivity)]
    exact rpow_le_rpow_of_nonpos hD0 hD (by linarith)
  have hpow2 : ((1 + t) ^ 2) ^ (-a) = (1 + t) ^ (-((n : ℝ) + 2 * k)) * (1 + t)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), ← rpow_neg_one, ← rpow_add (by linarith)]
    congr 1
    simp only [a]; push_cast; ring
  have hvec : ‖(p.1 + t) • 𝔈 (cliffordPolynomialRealize n P p.2) -
      𝔈 (ιₙ p.2 * cliffordPolynomialRealize n P p.2)‖ ≤ ((M + 1) * C₁ + C₂) * (1 + t) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |p.1 + t| ≤ (M + 1) * (1 + t) := by
      rw [abs_le]; constructor <;> nlinarith [abs_le.1 hM']
    calc |p.1 + t| * ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ +
          ‖𝔈 (ιₙ p.2 * cliffordPolynomialRealize n P p.2)‖
        ≤ (M + 1) * (1 + t) * C₁ + C₂ * (1 + t) :=
          add_le_add (mul_le_mul habs hC₁' (norm_nonneg _) (by positivity)) (by nlinarith)
      _ = _ := by ring
  rw [hcoord, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (ckNormSq_nonneg _) _)]
  have hpos : 0 < (1 + t) ^ (-((n : ℝ) + 2 * k)) := rpow_pos_of_pos (by linarith) _
  calc ckNormSq (p.1 + t, p.2) ^ (-a) * ‖(p.1 + t) • 𝔈 (cliffordPolynomialRealize n P p.2) -
        𝔈 (ιₙ p.2 * cliffordPolynomialRealize n P p.2)‖
      ≤ (c ^ (-a) * ((1 + t) ^ 2) ^ (-a)) * (((M + 1) * C₁ + C₂) * (1 + t)) :=
        mul_le_mul hpow hvec (norm_nonneg _) (by positivity)
    _ = c ^ (-a) * ((M + 1) * C₁ + C₂) * (1 + t) ^ (-((n : ℝ) + 2 * k)) := by
        rw [hpow2]
        field_simp

/-- The majorant `tᵅ (1 + t)^{−γ}` is integrable on `(0, ∞)` for `−1 < α < γ − 1`. -/
theorem integrableOn_rpow_mul_one_add_rpow_neg {α γ : ℝ} (hα : -1 < α) (hαγ : α < γ - 1) :
    IntegrableOn (fun t : ℝ => t ^ α * (1 + t) ^ (-γ)) (Ioi 0) := by
  have hγ : 0 < γ := by linarith
  have hcont : ContinuousOn (fun t : ℝ => t ^ α * (1 + t) ^ (-γ)) (Ioi 0) :=
    (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)).mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun t (ht : 0 < t) =>
        Or.inl (by simp only [Pi.add_apply, id]; linarith))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have h0 : IntegrableOn (fun t : ℝ => t ^ α) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hα)
    refine h0.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (1 + t) ^ (-γ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ t ^ α := rpow_nonneg ht0.le _
    nlinarith
  · have h0 : IntegrableOn (fun t : ℝ => t ^ (α - γ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine h0.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), rpow_sub ht0, div_eq_mul_inv,
      ← rpow_neg ht0.le]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)) (rpow_nonneg ht0.le _)

/-- The integrand `tᵅ Eₖ(x₀ + t, x)` is continuous on `(0, ∞)` off the half line. -/
theorem continuousOn_generalizedPowerIntegrand {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (α : ℝ) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ (negHalfAxis n)ᶜ) :
    ContinuousOn (fun t : ℝ => t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2))
      (Ioi 0) := by
  refine (continuousOn_id.rpow_const fun t (ht : 0 < t) => Or.inl (ne_of_gt ht)).smul ?_
  intro t (ht : 0 < t)
  have hE := (smoothCKMonogenicOnNhd_generalizedCauchyKernel hP _
    (shift_ne_zero_of_notMem_negHalfAxis hp ht.le)).1.continuousAt
  exact (hE.comp (f := fun t : ℝ => (p.1 + t, p.2)) (by fun_prop)).continuousWithinAt

/-- **The integrand is dominated uniformly on compact sets off the half line**, and integrable. -/
theorem exists_norm_generalizedPowerIntegrand_le {k : ℕ} (P : CliffordPolynomial n) (α : ℝ)
    {K : Set (ℝ × EuclideanPoint n)} (hK : IsCompact K) (hKH : K ⊆ (negHalfAxis n)ᶜ) :
    ∃ C, ∀ p ∈ K, ∀ t ∈ Ioi (0 : ℝ),
      ‖t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2)‖ ≤
        C * (t ^ α * (1 + t) ^ (-((n : ℝ) + 2 * k))) := by
  obtain ⟨C, hC⟩ := exists_norm_generalizedCauchyKernel_shift_le k P hK hKH
  refine ⟨C, fun p hp t (ht : 0 < t) => ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg ht.le _)]
  calc t ^ α * ‖ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2)‖
      ≤ t ^ α * (C * (1 + t) ^ (-((n : ℝ) + 2 * k))) :=
        mul_le_mul_of_nonneg_left (hC p hp t ht.le) (rpow_nonneg ht.le _)
    _ = _ := by ring

theorem integrableOn_generalizedPowerIntegrand {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : -1 < α) (hαn : α < n + 2 * k - 1)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ (negHalfAxis n)ᶜ) :
    IntegrableOn (fun t : ℝ => t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2))
      (Ioi 0) := by
  obtain ⟨C, hC⟩ := exists_norm_generalizedPowerIntegrand_le (k := k) P α isCompact_singleton
    (singleton_subset_iff.2 hp)
  refine ((integrableOn_rpow_mul_one_add_rpow_neg (γ := (n : ℝ) + 2 * k) hα
    (by linarith)).const_mul C).mono'
    ((continuousOn_generalizedPowerIntegrand hP α hp).aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun t ht => hC p rfl t ht)

/-- **The truncated integrals** `∫ₐᵇ tᵅ Eₖ(x₀ + t, x) dt`, `0 < a ≤ b`, are monogenic off the half
line, by the Cauchy type integrals of `GeneralizedPower/CauchyTypeIntegral.lean` and a shift. -/
theorem smoothCKMonogenicOnNhd_generalizedPowerIntegral_trunc {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (α : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    SmoothCKMonogenicOnNhd (fun p => (𝔈).symm (∫ t in a..b,
      t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2))) (negHalfAxis n)ᶜ := by
  have hf : ContinuousOn (fun s : ℝ => (a + s) ^ α) (Icc 0 (b - a)) :=
    ((continuousOn_const.add continuousOn_id).rpow_const fun s (hs : s ∈ Icc 0 (b - a)) =>
      Or.inl (by simp only [Pi.add_apply, id]; linarith [hs.1]))
  have h := smoothCKMonogenicOnNhd_cauchyTypeIntegral hP (by linarith : 0 ≤ b - a) hf 1
  intro p hp
  have hp' : p - (-(a, (0 : EuclideanPoint n))) ∈ (axisSegment n 1 (b - a))ᶜ := by
    rintro ⟨s, hs, hseq⟩
    have h1 := congrArg Prod.fst hseq
    have h2 := congrArg Prod.snd hseq
    simp only [sub_neg_eq_add, Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    exact hp ⟨h2.symm, by linarith [hs.1]⟩
  have hm := (h _ hp').comp_sub
  convert hm using 2 with q
  congr 1
  have hshift := intervalIntegral.integral_comp_add_left
    (fun t : ℝ => t ^ α • ckCoordinates (generalizedCauchyKernel k P) (q.1 + t, q.2)) a (a := 0)
    (b := b - a)
  rw [add_zero, add_sub_cancel] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [sub_neg_eq_add, Prod.fst_add, Prod.snd_add, add_zero, one_mul]
  congr 3
  ring

/-- **The integral is monogenic off the half line** [DSS92, III.3.2, p. 334]: for
`−1 < α < n + 2k − 1`, `Λ(x) = ∫₀^∞ tᵅ Eₖ(x₀ + t, x) dt` is monogenic on
`ℝ^{n+1} ∖ {(x₀, 0) : x₀ ≤ 0}`, the locally uniform limit of its truncations. -/
theorem smoothCKMonogenicOnNhd_generalizedPowerIntegral (hn : 1 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : -1 < α)
    (hαn : α < n + 2 * k - 1) :
    SmoothCKMonogenicOnNhd (generalizedPowerIntegral α k P) (negHalfAxis n)ᶜ := by
  set S : ℕ → Set ℝ := fun N => Ioc ((N : ℝ) + 1)⁻¹ ((N : ℝ) + 1)
  have hS0 : ∀ N, S N ⊆ Ioi 0 := fun N t ht => lt_trans (by positivity) ht.1
  have hSmono : Monotone S := by
    intro N M hNM t ht
    have h : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hNM
    exact ⟨lt_of_le_of_lt (inv_anti₀ (by positivity) h) ht.1, ht.2.trans h⟩
  have hSU : (⋃ N, S N) = Ioi 0 := by
    refine Subset.antisymm (iUnion_subset hS0) fun t (ht : 0 < t) => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max t t⁻¹)
    refine mem_iUnion.2 ⟨N, ?_, ?_⟩
    · rw [inv_lt_comm₀ (by positivity) ht]
      linarith [le_max_right t t⁻¹]
    · linarith [le_max_left t t⁻¹]
  have hab : ∀ N : ℕ, ((N : ℝ) + 1)⁻¹ ≤ (N : ℝ) + 1 := fun N => by
    have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [N.cast_nonneg (α := ℝ)]
    exact (inv_le_one_of_one_le₀ this).trans this
  refine smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn hn isOpen_negHalfAxis_compl
    (l := atTop) (F := fun N : ℕ => fun p => (𝔈).symm (∫ t in ((N : ℝ) + 1)⁻¹..((N : ℝ) + 1),
      t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2)))
    (Eventually.of_forall fun N =>
      smoothCKMonogenicOnNhd_generalizedPowerIntegral_trunc hP α (by positivity) (hab N)) ?_
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_negHalfAxis_compl]
  intro K hKH hK
  obtain ⟨C, hC⟩ := exists_norm_generalizedPowerIntegrand_le P α (k := k) hK hKH
  set g : ℝ → ℝ := fun t => C * (t ^ α * (1 + t) ^ (-((n : ℝ) + 2 * k)))
  have hg : IntegrableOn g (Ioi 0) :=
    (integrableOn_rpow_mul_one_add_rpow_neg (γ := (n : ℝ) + 2 * k) hα (by linarith)).const_mul C
  have hτ : Tendsto (fun N => (∫ t in Ioi 0, g t) - ∫ t in S N, g t) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_monotone (μ := volume) (fun N => measurableSet_Ioc) hSmono
      (by rw [hSU]; exact hg)
    rw [hSU] at h
    simpa using (tendsto_const_nhds (x := ∫ t in Ioi 0, g t)).sub h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hτ.eventually (gt_mem_nhds hε)] with N hN p hp
  have hpH := hKH hp
  have hI := integrableOn_generalizedPowerIntegrand hP hα hαn hpH
  have e1 : ckCoordinates (generalizedPowerIntegral α k P) p =
      ∫ t in Ioi 0, t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2) := by
    simp only [ckCoordinates, generalizedPowerIntegral, LinearEquiv.apply_symm_apply]
  have e2 : ckCoordinates (fun p => (𝔈).symm (∫ t in ((N : ℝ) + 1)⁻¹..((N : ℝ) + 1),
      t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2))) p =
      ∫ t in ((N : ℝ) + 1)⁻¹..((N : ℝ) + 1),
        t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2) := by
    simp only [ckCoordinates, LinearEquiv.apply_symm_apply]
  rw [dist_eq_norm, e1, e2, intervalIntegral.integral_of_le (hab N),
    ← setIntegral_sdiff measurableSet_Ioc hI (hS0 N)]
  calc ‖∫ t in Ioi 0 \ S N, t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 + t, p.2)‖
      ≤ ∫ t in Ioi 0 \ S N, g t := by
        refine norm_integral_le_of_norm_le (hg.mono_set sdiff_subset) ?_
        refine (ae_restrict_iff' (measurableSet_Ioi.diff measurableSet_Ioc)).2
          (Eventually.of_forall fun t ht => hC p hp t ht.1)
    _ = (∫ t in Ioi 0, g t) - ∫ t in S N, g t := setIntegral_sdiff measurableSet_Ioc hg (hS0 N)
    _ < ε := by simpa using hN

/-! ## The generalized powers -/

/-- `{|x₀| < |x|}` lies off the half line. -/
theorem axialDomain_generalizedPowerDomain_subset_negHalfAxis_compl :
    axialDomain n generalizedPowerDomain ⊆ (negHalfAxis n)ᶜ := by
  intro p hp hH
  have h := (mem_axialDomain_generalizedPowerDomain.1 hp).1
  rw [hH.1] at h
  simp [euclideanNormSq] at h

/-- **The integral representation of the generalized powers** [DSS92, III.3.2, (3.4)–(3.7),
pp. 334–335], `n ≥ 2`, `−1 < α < n + 2k − 1`: on `{|x₀| < |x|}`,
`∫₀^∞ tᵅ Eₖ(x₀ + t, x) dt = σ(α + 1) CK(|x|^{α+1−n−2k} Pₖ) − σ(α) CK(x |x|^{α−n−2k} Pₖ)`,
`σ(β) = Γ((β+1)/2) Γ(a − (β+1)/2)/(2 Γ(a))`, `a = (n + 1)/2 + k`: both sides are monogenic there and
agree on `x₀ = 0`. -/
theorem eqOn_generalizedPowerIntegral (hn : 2 ≤ n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : -1 < α)
    (hαn : α < n + 2 * k - 1) :
    EqOn (generalizedPowerIntegral α k P)
      (fun p => betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k) •
          innerGeneralizedPower (α + 1 - n - 2 * k) k P p -
        betaHalf α (((n : ℝ) + 1) / 2 + k) • outerGeneralizedPower (α - n - 2 * k) k P p)
      (axialDomain n generalizedPowerDomain) := by
  have hΩ : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  have hΛ := (smoothCKMonogenicOnNhd_generalizedPowerIntegral (by omega) hP hα hαn).mono
    axialDomain_generalizedPowerDomain_subset_negHalfAxis_compl
  have hR := ((smoothCKMonogenicOnNhd_innerGeneralizedPower (α + 1 - n - 2 * k) hP).const_smul hΩ
    (betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k))).sub hΩ
    ((smoothCKMonogenicOnNhd_outerGeneralizedPower (α - n - 2 * k) hP).const_smul hΩ
    (betaHalf α (((n : ℝ) + 1) / 2 + k)))
  refine eqOn_axialDomain_generalizedPowerDomain hn hΛ hR fun p hp hp0 => ?_
  obtain ⟨t, x⟩ := p
  simp only at hp0
  subst hp0
  have hx := (mem_axialDomain_generalizedPowerDomain.1 hp).1
  rw [generalizedPowerIntegral_zero_fst hα hαn P hx, innerGeneralizedPower_zero_fst,
      outerGeneralizedPower_zero_fst]

/-! ## The derivative in `x₀` -/

/-- The Beta constants: `σ(α + 1)(n + 2k − 1 − α) = α σ(α − 1)` for `α ≠ 0`,
`α ≠ n + 2k − 1`: `Γ(s + 1) = s Γ(s)` for `s ≠ 0`. -/
theorem betaHalf_add_one_mul_of_ne {α a : ℝ} (hα : α ≠ 0) (ha : a - (α + 2) / 2 ≠ 0)
    (hΓ : Gamma a ≠ 0) :
    betaHalf (α + 1) a * (2 * (a - (α + 2) / 2)) = α * betaHalf (α - 1) a := by
  have h1 : Gamma ((α + 1 + 1) / 2) = α / 2 * Gamma (α / 2) := by
    rw [show (α + 1 + 1) / 2 = α / 2 + 1 by ring, Gamma_add_one (div_ne_zero hα two_ne_zero)]
  have h2 : Gamma (a - α / 2) = (a - (α + 2) / 2) * Gamma (a - (α + 2) / 2) := by
    rw [show a - α / 2 = (a - (α + 2) / 2) + 1 by ring, Gamma_add_one ha]
  simp only [betaHalf]
  rw [h1, show a - (α + 1 + 1) / 2 = a - (α + 2) / 2 by ring, show (α - 1 + 1) / 2 = α / 2 by ring,
    h2]
  field_simp

/-- The Beta constants: `σ(α + 1)(n + 2k − 1 − α) = α σ(α − 1)`, from `Γ(s + 1) = s Γ(s)` twice. -/
theorem betaHalf_add_one_mul {α a : ℝ} (hα : 0 < α) (ha : α / 2 + 1 < a) :
    betaHalf (α + 1) a * (2 * (a - (α + 2) / 2)) = α * betaHalf (α - 1) a :=
  betaHalf_add_one_mul_of_ne hα.ne' (by linarith : (0 : ℝ) < a - (α + 2) / 2).ne'
    (Gamma_pos_of_pos (by linarith)).ne'

/-- `∂₀ (c F) = c ∂₀ F`. -/
theorem smoothCKTimeDerivative_const_smul (c : ℝ)
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (fun q => c • F q) p = c • smoothCKTimeDerivative F p := by
  simp only [smoothCKTimeDerivative, map_smul]
  rw [← map_smul]
  congr 1
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  exact deriv_const_mul_field c

/-- **`∂₀` of the closed form** on `{|x₀| < |x|}`, `n ≥ 2`, given the Beta recursion
`σ(α + 1)(n + 2k − 1 − α) = α σ(α − 1)`: `∂₀ (σ(α + 1) CK(|x|^{α+1−n−2k} Pₖ) −
σ(α) CK(x |x|^{α−n−2k} Pₖ)) = −α (σ(α) CK(|x|^{α−n−2k} Pₖ) − σ(α − 1) CK(x |x|^{α−1−n−2k} Pₖ))`,
from the derivative relations of the generalized powers. -/
theorem eqOn_smoothCKTimeDerivative_betaHalf_generalizedPower (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hrec : betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k) *
        (2 * (((n : ℝ) + 1) / 2 + k - (α + 2) / 2)) =
      α * betaHalf (α - 1) (((n : ℝ) + 1) / 2 + k)) :
    EqOn (smoothCKTimeDerivative fun q =>
        betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k) • innerGeneralizedPower (α + 1 - n - 2 * k) k P q -
          betaHalf α (((n : ℝ) + 1) / 2 + k) • outerGeneralizedPower (α - n - 2 * k) k P q)
      (fun p => (-α) • (betaHalf α (((n : ℝ) + 1) / 2 + k) •
          innerGeneralizedPower (α - n - 2 * k) k P p -
        betaHalf (α - 1) (((n : ℝ) + 1) / 2 + k) • outerGeneralizedPower (α - 1 - n - 2 * k) k P p))
      (axialDomain n generalizedPowerDomain) := by
  intro p hp
  set a : ℝ := ((n : ℝ) + 1) / 2 + k
  have hI := (smoothCKMonogenicOnNhd_innerGeneralizedPower (α + 1 - n - 2 * k) hP) p hp
  have hO := (smoothCKMonogenicOnNhd_outerGeneralizedPower (α - n - 2 * k) hP) p hp
  have hdI : DifferentiableAt ℝ (ckCoordinates fun q =>
      betaHalf (α + 1) a • innerGeneralizedPower (α + 1 - n - 2 * k) k P q) p := by
    have h := hI.1.differentiableAt (by simp)
    have he : ckCoordinates
        (fun q => betaHalf (α + 1) a • innerGeneralizedPower (α + 1 - n - 2 * k) k P q) =
        betaHalf (α + 1) a • ckCoordinates (innerGeneralizedPower (α + 1 - n - 2 * k) k P) := by
      funext q; simp [ckCoordinates]
    rw [he]; exact h.const_smul _
  have hdO : DifferentiableAt ℝ (ckCoordinates fun q =>
      betaHalf α a • outerGeneralizedPower (α - n - 2 * k) k P q) p := by
    have h := hO.1.differentiableAt (by simp)
    have he : ckCoordinates (fun q => betaHalf α a • outerGeneralizedPower (α - n - 2 * k) k P q) =
        betaHalf α a • ckCoordinates (outerGeneralizedPower (α - n - 2 * k) k P) :=
      ckCoordinates_smul _ _
    rw [he]; exact h.const_smul _
  rw [smoothCKTimeDerivative_sub_apply hdI hdO, smoothCKTimeDerivative_const_smul,
    smoothCKTimeDerivative_const_smul,
    eqOn_smoothCKTimeDerivative_innerGeneralizedPower hn _ hP hp,
    eqOn_smoothCKTimeDerivative_outerGeneralizedPower hn _ hP hp]
  dsimp only
  have e3 : α + 1 - n - 2 * k - 2 = α - 1 - n - 2 * k := by ring
  have e4 : (n : ℝ) + 2 * k + (α - n - 2 * k) = α := by ring
  simp only [e3, e4]
  have hc : -(α + 1 - n - 2 * k) = 2 * (a - (α + 2) / 2) := by simp only [a]; ring
  rw [smul_smul, smul_smul, hc, hrec]
  simp only [smul_sub, smul_smul]
  module

/-- **`∂₀ Λ_α = −α Λ_{α−1}`** on `{|x₀| < |x|}`, `n ≥ 2`, `0 < α < n + 2k − 1`
[DSS92, III.3.2, p. 334, the recursion formula before (3.5), from III.3.1, (3.2), p. 333]:
the derivative relations of the generalized powers and `σ(α + 1)(n + 2k − 1 − α) = α σ(α − 1)`. -/
theorem eqOn_smoothCKTimeDerivative_generalizedPowerIntegral (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : 0 < α) (hαn : α < n + 2 * k - 1) :
    EqOn (smoothCKTimeDerivative (generalizedPowerIntegral α k P))
      (fun p => (-α) • generalizedPowerIntegral (α - 1) k P p)
          (axialDomain n generalizedPowerDomain) := by
  intro p hp
  have hrep := eqOn_generalizedPowerIntegral hn hP (by linarith) hαn
  have hev : generalizedPowerIntegral α k P =ᶠ[𝓝 p] fun q =>
      betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k) • innerGeneralizedPower (α + 1 - n - 2 * k) k P q -
        betaHalf α (((n : ℝ) + 1) / 2 + k) • outerGeneralizedPower (α - n - 2 * k) k P q := by
    filter_upwards [(isOpen_axialDomain isOpen_generalizedPowerDomain).mem_nhds hp] with q hq
    exact hrep hq
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq hev,
    eqOn_smoothCKTimeDerivative_betaHalf_generalizedPower hn hP
      (betaHalf_add_one_mul hα (by linarith)) hp]
  dsimp only
  rw [eqOn_generalizedPowerIntegral hn hP (α := α - 1) (by linarith) (by linarith) hp]
  simp only [sub_add_cancel]

end CliffordAnalysis

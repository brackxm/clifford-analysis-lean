/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A radial system in integral form, and the growth of its energy

Clifford-free.  For `a`, `b` continuous on `[0, 1)` with

`R^{K+1} a(R) = ∫₀^R ((K + k + 1) ρ^K a + μ ρ^{K+1} b)`,
`R^{K+2} b(R) = ∫₀^R (2 ρ^{K+1} b − μ ρ^{K+2} a)`

for `0 < R < 1` (the Stokes identities of one spherical mode of an eigenfunction of the Dirac
operator, `Hardy/DiracEigenHardyModes.lean`), the pair solves `a' = (k/R) a + μ b`,
`b' = −(K/R) b − μ a` on `(0, 1)` (`hasDerivAt_of_pow_mul_eq_integral`), vanishes at `0`
(`mul_eq_of_pow_mul_eq_integral`), and its energy `a² + b²`, whose derivative is
`(2/R)(k a² − K b²)`, is nondecreasing when `(2 + |μ|)² ≤ k ≤ K` (`monotoneOn_sq_add_sq`): at an
interior maximum on `[0, t]` the second identity bounds `|b|` by `(2 + |μ|)/(K + 2)` times the
square root of the maximum, so `k a² > K b²` there, against the vanishing derivative.

## Main results

* `hasDerivAt_of_pow_mul_eq_integral` — `R^{m+1} a(R) = ∫₀^R φ` gives
  `a' = φ/R^{m+1} − (m + 1) a/R`.
* `mul_eq_of_pow_mul_eq_integral` — `R^{m+1} a(R) = ∫₀^R ρ^m g` gives `(m + 1) a(0) = g(0)`.
* `exists_tendsto_of_pow_mul_eq_integral` — with `φ` bounded, `a` has a limit at `1⁻`.
* `hasDerivAt_of_radial_integral` — the system `a′ = (k/R) a + μ b`, `b′ = −(K/R) b − μ a`;
  `hasDerivAt_sq_add_sq` — `(a² + b²)' = (2/R)(k a² − K b²)`.
* `monotoneOn_sq_add_sq` — the energy is nondecreasing on `[0, 1)`.
* `monotoneOn_exp_mul_sq_add_sq` — for every `k ≤ K`, `e^{4KR}(a² + b²)` is nondecreasing on
  `[1/2, 1)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

namespace ClassicalAnalysis

/-- **The derivative from an integral identity**: if `R^{m+1} a(R) = ∫₀^R φ` on `(0, 1)` with `φ`
continuous on `[0, 1)`, then `a' = φ/R^{m+1} − (m + 1) a/R` on `(0, 1)`. -/
theorem hasDerivAt_of_pow_mul_eq_integral {a φ : ℝ → ℝ} {m : ℕ} (hφ : ContinuousOn φ (Ico 0 1))
    (h : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (m + 1) * a R = ∫ ρ in (0 : ℝ)..R, φ ρ) {R : ℝ}
    (hR : R ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt a (φ R / R ^ (m + 1) - (m + 1) * a R / R) R := by
  have hF : HasDerivAt (fun x => ∫ ρ in (0 : ℝ)..x, φ ρ) (φ R) R :=
    integral_hasDerivAt_right
      ((hφ.mono (Icc_subset_Ico_right hR.2)).intervalIntegrable_of_Icc hR.1.le)
      ((hφ.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo R hR)
      (hφ.continuousAt (Ico_mem_nhds hR.1 hR.2))
  have hd : HasDerivAt (fun x : ℝ => x ^ (m + 1)) ((m + 1 : ℕ) * R ^ m) R := by
    simpa using hasDerivAt_pow (m + 1) R
  have hR0 : R ≠ 0 := hR.1.ne'
  have hq := hF.div hd (pow_ne_zero (m + 1) hR0)
  have heq : a =ᶠ[𝓝 R] fun x => (∫ ρ in (0 : ℝ)..x, φ ρ) / x ^ (m + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hR] with x hx
    rw [← h x hx, mul_div_cancel_left₀ _ (pow_ne_zero _ hx.1.ne')]
  refine (hq.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← h R hR]
  push_cast
  field_simp
  ring

/-- **The value at `0` from an integral identity**: if `R^{m+1} a(R) = ∫₀^R ρ^m g` on `(0, 1)`
with `a`, `g` continuous on `[0, 1)`, then `(m + 1) a(0) = g(0)`: the right side over `R^{m+1}`
tends to `g(0)/(m + 1)`. -/
theorem mul_eq_of_pow_mul_eq_integral {a g : ℝ → ℝ} {m : ℕ} (ha : ContinuousOn a (Ico 0 1))
    (hg : ContinuousOn g (Ico 0 1))
    (h : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (m + 1) * a R = ∫ ρ in (0 : ℝ)..R, ρ ^ m * g ρ) :
    (m + 1) * a 0 = g 0 := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  suffices hs : ∀ ε > 0, dist ((m + 1) * a 0) (g 0) ≤ ε from eq_of_forall_dist_le hs
  intro ε hε
  have h0 : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, one_pos⟩
  obtain ⟨δ₁, hδ₁, hδa⟩ := Metric.continuousWithinAt_iff.1 (ha 0 h0) (ε / 2 / (m + 1))
    (by positivity)
  obtain ⟨δ₂, hδ₂, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg 0 h0) (ε / 2) (by positivity)
  set R := min (min δ₁ δ₂) 1 / 2 with hRdef
  have hRpos : 0 < R := by positivity
  have hR1 : R < 1 := by
    have : min (min δ₁ δ₂) 1 ≤ 1 := min_le_right _ _
    linarith
  have hRδ₁ : R < δ₁ := by
    have : min (min δ₁ δ₂) 1 ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hRδ₂ : R < δ₂ := by
    have : min (min δ₁ δ₂) 1 ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  -- `|a(R) − a(0)| < ε/(2(m+1))`
  have haR : |a R - a 0| < ε / 2 / (m + 1) := by
    have := hδa (x := R) ⟨hRpos.le, hR1⟩ (by rw [Real.dist_eq, sub_zero, abs_of_pos hRpos]; exact hRδ₁)
    rwa [Real.dist_eq] at this
  -- `|∫₀^R ρ^m (g − g(0))| ≤ (ε/2) R^{m+1}/(m+1)`
  have hgi : IntervalIntegrable (fun ρ => ρ ^ m * g ρ) volume 0 R :=
    ((continuousOn_pow m).mul hg |>.mono (Icc_subset_Ico_right hR1)).intervalIntegrable_of_Icc
      hRpos.le
  have hpi : IntervalIntegrable (fun ρ : ℝ => ρ ^ m * g 0) volume 0 R :=
    (continuous_pow m |>.mul continuous_const).intervalIntegrable 0 R
  have hint : (∫ ρ in (0 : ℝ)..R, ρ ^ m * g ρ) =
      (∫ ρ in (0 : ℝ)..R, ρ ^ m * (g ρ - g 0)) + g 0 * (R ^ (m + 1) / (m + 1)) := by
    have e : (∫ ρ in (0 : ℝ)..R, ρ ^ m * (g ρ - g 0)) =
        (∫ ρ in (0 : ℝ)..R, ρ ^ m * g ρ) - ∫ ρ in (0 : ℝ)..R, ρ ^ m * g 0 := by
      rw [← intervalIntegral.integral_sub hgi hpi]
      congr 1
      funext ρ
      ring
    rw [e, intervalIntegral.integral_mul_const, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero m), sub_zero]
    ring
  have hbound : |∫ ρ in (0 : ℝ)..R, ρ ^ m * (g ρ - g 0)| ≤ ε / 2 * (R ^ (m + 1) / (m + 1)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hRpos.le).trans ?_
    have hle : ∀ ρ ∈ Icc (0 : ℝ) R, |ρ ^ m * (g ρ - g 0)| ≤ ε / 2 * ρ ^ m := fun ρ hρ => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hρ.1 m), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ.1 m)
      have := hδg (x := ρ) ⟨hρ.1, hρ.2.trans_lt hR1⟩
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]; exact hρ.2.trans_lt hRδ₂)
      rw [Real.dist_eq] at this
      exact this.le
    refine (intervalIntegral.integral_mono_on hRpos.le ?_ ?_ hle).trans_eq ?_
    · exact ((hgi.sub hpi).congr fun ρ _ => by ring).abs
    · exact (continuous_const.mul (continuous_pow m)).intervalIntegrable 0 R
    · rw [intervalIntegral.integral_const_mul, integral_pow]
      simp
  -- combine
  have hRm : 0 < R ^ (m + 1) := pow_pos hRpos _
  have hkey : |(m + 1) * a R - g 0| ≤ ε / 2 := by
    have e : (m + 1) * a R - g 0 =
        (m + 1) / R ^ (m + 1) * ∫ ρ in (0 : ℝ)..R, ρ ^ m * (g ρ - g 0) := by
      have := h R ⟨hRpos, hR1⟩
      rw [hint] at this
      rw [show (∫ ρ in (0 : ℝ)..R, ρ ^ m * (g ρ - g 0)) =
        R ^ (m + 1) * a R - g 0 * (R ^ (m + 1) / (m + 1)) by linarith]
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m + 1) / R ^ (m + 1))]
    calc (m + 1) / R ^ (m + 1) * |∫ ρ in (0 : ℝ)..R, ρ ^ m * (g ρ - g 0)|
        ≤ (m + 1) / R ^ (m + 1) * (ε / 2 * (R ^ (m + 1) / (m + 1))) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq]
  calc |(m + 1) * a 0 - g 0|
      ≤ |(m + 1) * a 0 - (m + 1) * a R| + |(m + 1) * a R - g 0| := abs_sub_le _ _ _
    _ = (m + 1) * |a R - a 0| + |(m + 1) * a R - g 0| := by
        rw [← mul_sub, abs_mul, abs_of_pos hm, abs_sub_comm]
    _ ≤ (m + 1) * (ε / 2 / (m + 1)) + ε / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left haR.le hm.le) hkey
    _ = ε := by field_simp; ring

/-- **The limit at `1` from an integral identity**: if `R^{m+1} a(R) = ∫₀^R φ` on `(0, 1)` with
`φ` continuous and bounded on `[0, 1)`, then `a` has a limit as `R → 1⁻`. -/
theorem exists_tendsto_of_pow_mul_eq_integral {a φ : ℝ → ℝ} {m : ℕ} (hφ : ContinuousOn φ (Ico 0 1))
    {M : ℝ} (hM : ∀ ρ ∈ Ico (0 : ℝ) 1, |φ ρ| ≤ M)
    (h : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (m + 1) * a R = ∫ ρ in (0 : ℝ)..R, φ ρ) :
    ∃ A, Tendsto a (𝓝[<] 1) (𝓝 A) := by
  have hi : IntegrableOn φ (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ico]
    refine ⟨hφ.aestronglyMeasurable measurableSet_Ico,
      .restrict_of_bounded (C := M) measure_Ico_lt_top ?_⟩
    exact (ae_restrict_iff' measurableSet_Ico).2 (.of_forall fun ρ hρ => by
      rw [Real.norm_eq_abs]; exact hM ρ hρ)
  have hprim : ContinuousOn (fun R => ∫ ρ in (0 : ℝ)..R, φ ρ) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1)
      (μ := volume) (by rwa [uIcc_of_le zero_le_one])
    rwa [uIcc_of_le zero_le_one] at this
  refine ⟨(∫ ρ in (0 : ℝ)..1, φ ρ) / 1 ^ (m + 1), ?_⟩
  have hc : ContinuousWithinAt (fun R => (∫ ρ in (0 : ℝ)..R, φ ρ) / R ^ (m + 1)) (Icc 0 1) 1 :=
    (hprim 1 ⟨zero_le_one, le_rfl⟩).div (continuousWithinAt_id.pow _) (by simp)
  have hc' := hc.mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
  refine hc'.tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
  rw [← h R hR, mul_div_cancel_left₀ _ (pow_ne_zero _ hR.1.ne')]

/-- **The system from the two integral identities**: `a′ = (k/R) a + μ b`,
`b′ = −(K/R) b − μ a` on `(0, 1)`. -/
theorem hasDerivAt_of_radial_integral {a b : ℝ → ℝ} {μ : ℝ} {k K : ℕ}
    (ha : ContinuousOn a (Ico 0 1)) (hb : ContinuousOn b (Ico 0 1))
    (h1 : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (K + 1) * a R =
      ∫ ρ in (0 : ℝ)..R, ((K + k + 1 : ℝ) * (ρ ^ K * a ρ) + μ * (ρ ^ (K + 1) * b ρ)))
    (h2 : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (K + 2) * b R =
      ∫ ρ in (0 : ℝ)..R, (2 * (ρ ^ (K + 1) * b ρ) - μ * (ρ ^ (K + 2) * a ρ)))
    {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt a (k / R * a R + μ * b R) R ∧ HasDerivAt b (-(K / R * b R) - μ * a R) R := by
  have hφ1 : ContinuousOn (fun ρ => (K + k + 1 : ℝ) * (ρ ^ K * a ρ) + μ * (ρ ^ (K + 1) * b ρ))
      (Ico 0 1) :=
    (continuousOn_const.mul ((continuousOn_pow K).mul ha)).add
      (continuousOn_const.mul ((continuousOn_pow (K + 1)).mul hb))
  have hφ2 : ContinuousOn (fun ρ => 2 * (ρ ^ (K + 1) * b ρ) - μ * (ρ ^ (K + 2) * a ρ))
      (Ico 0 1) :=
    (continuousOn_const.mul ((continuousOn_pow (K + 1)).mul hb)).sub
      (continuousOn_const.mul ((continuousOn_pow (K + 2)).mul ha))
  have hR0 : R ≠ 0 := hR.1.ne'
  refine ⟨(hasDerivAt_of_pow_mul_eq_integral hφ1 h1 hR).congr_deriv ?_,
    (hasDerivAt_of_pow_mul_eq_integral (m := K + 1) hφ2 h2 hR).congr_deriv ?_⟩
  · field_simp
    ring
  · push_cast
    field_simp
    ring

/-- **The derivative of the energy**: under the two integral identities,
`(a² + b²)' = (2/R)(k a² − K b²)` on `(0, 1)`, from `a' = (k/R) a + μ b` and
`b' = −(K/R) b − μ a`. -/
theorem hasDerivAt_sq_add_sq {a b : ℝ → ℝ} {μ : ℝ} {k K : ℕ} (ha : ContinuousOn a (Ico 0 1))
    (hb : ContinuousOn b (Ico 0 1))
    (h1 : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (K + 1) * a R =
      ∫ ρ in (0 : ℝ)..R, ((K + k + 1 : ℝ) * (ρ ^ K * a ρ) + μ * (ρ ^ (K + 1) * b ρ)))
    (h2 : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (K + 2) * b R =
      ∫ ρ in (0 : ℝ)..R, (2 * (ρ ^ (K + 1) * b ρ) - μ * (ρ ^ (K + 2) * a ρ))) :
    ∀ R ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r => a r ^ 2 + b r ^ 2)
      (2 * (k * a R ^ 2 - K * b R ^ 2) / R) R := by
  have hda : ∀ R ∈ Ioo (0 : ℝ) 1, HasDerivAt a (k / R * a R + μ * b R) R := fun R hR =>
    (hasDerivAt_of_radial_integral ha hb h1 h2 hR).1
  have hdb : ∀ R ∈ Ioo (0 : ℝ) 1, HasDerivAt b (-(K / R * b R) - μ * a R) R := fun R hR =>
    (hasDerivAt_of_radial_integral ha hb h1 h2 hR).2
  intro R hR
  refine (((hda R hR).pow 2).add ((hdb R hR).pow 2)).congr_deriv ?_
  have hR0 : R ≠ 0 := hR.1.ne'
  field_simp
  push_cast
  ring

/-- **The energy of a mode grows**: for `a`, `b` continuous on `[0, 1)` with the two integral
identities of the module docstring and `(2 + |μ|)² ≤ k ≤ K`, `a² + b²` is nondecreasing on
`[0, 1)`. -/
theorem monotoneOn_sq_add_sq {a b : ℝ → ℝ} {μ : ℝ} {k K : ℕ} (hk : (2 + |μ|) ^ 2 ≤ k)
    (hkK : k ≤ K) (ha : ContinuousOn a (Ico 0 1)) (hb : ContinuousOn b (Ico 0 1))
    (h1 : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (K + 1) * a R =
      ∫ ρ in (0 : ℝ)..R, ((K + k + 1 : ℝ) * (ρ ^ K * a ρ) + μ * (ρ ^ (K + 1) * b ρ)))
    (h2 : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (K + 2) * b R =
      ∫ ρ in (0 : ℝ)..R, (2 * (ρ ^ (K + 1) * b ρ) - μ * (ρ ^ (K + 2) * a ρ))) :
    MonotoneOn (fun r => a r ^ 2 + b r ^ 2) (Ico 0 1) := by
  have hk4 : (4 : ℝ) ≤ k := by nlinarith [abs_nonneg μ]
  have hK : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hK4 : (4 : ℝ) ≤ K := hk4.trans hK
  -- the values at `0`
  have ha0 : a 0 = 0 := by
    have h := mul_eq_of_pow_mul_eq_integral (m := K)
      (g := fun ρ => (K + k + 1 : ℝ) * a ρ + μ * (ρ * b ρ)) ha
      ((continuousOn_const.mul ha).add (continuousOn_const.mul (continuousOn_id.mul hb)))
      fun R hR => by
        rw [h1 R hR]
        congr 1
        funext ρ
        ring
    simp only [zero_mul, mul_zero, add_zero] at h
    have : (k : ℝ) * a 0 = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'
  have hb0 : b 0 = 0 := by
    have h := mul_eq_of_pow_mul_eq_integral (m := K + 1)
      (g := fun ρ => 2 * b ρ - μ * (ρ * a ρ)) hb
      ((continuousOn_const.mul hb).sub (continuousOn_const.mul (continuousOn_id.mul ha)))
      fun R hR => by
        rw [h2 R hR]
        congr 1
        funext ρ
        ring
    simp only [zero_mul, mul_zero, sub_zero] at h
    push_cast at h
    have : (K : ℝ) * b 0 = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'
  have hφ2 : ContinuousOn (fun ρ => 2 * (ρ ^ (K + 1) * b ρ) - μ * (ρ ^ (K + 2) * a ρ))
      (Ico 0 1) :=
    (continuousOn_const.mul ((continuousOn_pow (K + 1)).mul hb)).sub
      (continuousOn_const.mul ((continuousOn_pow (K + 2)).mul ha))
  set q := fun r => a r ^ 2 + b r ^ 2 with hqdef
  have hdq := hasDerivAt_sq_add_sq ha hb h1 h2
  have hqc : ContinuousOn q (Ico 0 1) := (ha.pow 2).add (hb.pow 2)
  -- the maximum argument
  intro s hs t ht hst
  by_contra hlt
  push Not at hlt
  have hst' : s < t := lt_of_le_of_ne hst fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hsub : Icc 0 t ⊆ Ico 0 1 := Icc_subset_Ico_right ht.2
  obtain ⟨s0, hs0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht.1) (hqc.mono hsub)
  set Q := q s0 with hQ
  have hqs : q s ≤ Q := hmax ⟨hs.1, hst⟩
  have hqt0 : 0 ≤ q t := by positivity
  have hQpos : 0 < Q := by linarith
  have hs00 : s0 ≠ 0 := fun h => by
    have : Q = 0 := by rw [hQ, h]; simp [q, ha0, hb0]
    linarith
  have hs0t : s0 ≠ t := fun h => by
    rw [h] at hQ
    linarith
  have hs0I : s0 ∈ Ioo 0 t := ⟨lt_of_le_of_ne hs0.1 (Ne.symm hs00), lt_of_le_of_ne hs0.2 hs0t⟩
  have hs01 : s0 ∈ Ioo (0 : ℝ) 1 := ⟨hs0I.1, hs0I.2.trans ht.2⟩
  have hloc : IsLocalMax q s0 := hmax.isLocalMax (Icc_mem_nhds hs0I.1 hs0I.2)
  have hzero := hloc.hasDerivAt_eq_zero (hdq s0 hs01)
  have hkb : (k : ℝ) * a s0 ^ 2 = K * b s0 ^ 2 := by
    have hs0pos : s0 ≠ 0 := hs00
    field_simp at hzero
    linarith
  -- the bound on `b(s₀)` from the second identity
  have hsqQ : ∀ ρ ∈ Icc 0 s0, |a ρ| ≤ √Q ∧ |b ρ| ≤ √Q := fun ρ hρ => by
    have hq' : q ρ ≤ Q := hmax ⟨hρ.1, hρ.2.trans hs0.2⟩
    refine ⟨Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_⟩
    · nlinarith [sq_nonneg (b ρ)]
    · nlinarith [sq_nonneg (a ρ)]
  have hb_bound : s0 ^ (K + 2) * |b s0| ≤ (2 + |μ|) * √Q * (s0 ^ (K + 2) / (K + 2)) := by
    rw [← abs_of_pos (pow_pos hs01.1 (K + 2)), ← abs_mul, abs_of_pos (pow_pos hs01.1 (K + 2)),
      h2 s0 hs01]
    refine (intervalIntegral.abs_integral_le_integral_abs hs01.1.le).trans ?_
    have hle : ∀ ρ ∈ Icc (0 : ℝ) s0, |2 * (ρ ^ (K + 1) * b ρ) - μ * (ρ ^ (K + 2) * a ρ)| ≤
        (2 + |μ|) * √Q * ρ ^ (K + 1) := fun ρ hρ => by
      obtain ⟨haρ, hbρ⟩ := hsqQ ρ hρ
      have hρ1 : ρ ≤ 1 := hρ.2.trans hs01.2.le
      have hp1 : 0 ≤ ρ ^ (K + 1) := pow_nonneg hρ.1 _
      have hp2 : ρ ^ (K + 2) ≤ ρ ^ (K + 1) := pow_le_pow_of_le_one hρ.1 hρ1 (by omega)
      have hp2' : 0 ≤ ρ ^ (K + 2) := pow_nonneg hρ.1 _
      calc |2 * (ρ ^ (K + 1) * b ρ) - μ * (ρ ^ (K + 2) * a ρ)|
          ≤ |2 * (ρ ^ (K + 1) * b ρ)| + |μ * (ρ ^ (K + 2) * a ρ)| := abs_sub _ _
        _ = 2 * (ρ ^ (K + 1) * |b ρ|) + |μ| * (ρ ^ (K + 2) * |a ρ|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2',
              abs_two]
        _ ≤ 2 * (ρ ^ (K + 1) * √Q) + |μ| * (ρ ^ (K + 1) * √Q) := by
            gcongr
        _ = (2 + |μ|) * √Q * ρ ^ (K + 1) := by ring
    refine (intervalIntegral.integral_mono_on hs01.1.le ?_ ?_ hle).trans_eq ?_
    · exact ((hφ2.mono (Icc_subset_Ico_right hs01.2)).intervalIntegrable_of_Icc hs01.1.le).abs
    · exact (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 s0
    · rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      ring
  have hbs : |b s0| ≤ (2 + |μ|) * √Q / (K + 2) := by
    have hp : 0 < s0 ^ (K + 2) := pow_pos hs01.1 _
    rw [le_div_iff₀ (by positivity)]
    have : s0 ^ (K + 2) * (|b s0| * (K + 2)) ≤ s0 ^ (K + 2) * ((2 + |μ|) * √Q) := by
      calc s0 ^ (K + 2) * (|b s0| * (K + 2)) = (s0 ^ (K + 2) * |b s0|) * (K + 2) := by ring
        _ ≤ ((2 + |μ|) * √Q * (s0 ^ (K + 2) / (K + 2))) * (K + 2) :=
            mul_le_mul_of_nonneg_right hb_bound (by positivity)
        _ = s0 ^ (K + 2) * ((2 + |μ|) * √Q) := by field_simp
    exact le_of_mul_le_mul_left this hp
  have hb2 : b s0 ^ 2 ≤ k * Q / (K + 2) ^ 2 := by
    have h0 : 0 ≤ (2 + |μ|) * √Q / (K + 2) := by positivity
    have := pow_le_pow_left₀ (abs_nonneg _) hbs 2
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hQpos.le] at this
    refine this.trans ?_
    gcongr
  have hsum : a s0 ^ 2 + b s0 ^ 2 = Q := rfl
  have hkQ : (k : ℝ) * Q = ((k : ℝ) + K) * b s0 ^ 2 := by nlinarith
  have hkpos : (0 : ℝ) < k * Q := by positivity
  have : (k : ℝ) * Q ≤ ((k : ℝ) + K) * (k * Q / (K + 2) ^ 2) := by
    calc (k : ℝ) * Q = ((k : ℝ) + K) * b s0 ^ 2 := hkQ
      _ ≤ ((k : ℝ) + K) * (k * Q / (K + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
  have hK2 : ((k : ℝ) + K) < ((K : ℝ) + 2) ^ 2 := by nlinarith
  have : (k : ℝ) * Q * ((K : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + K) * (k * Q) := by
    have hpos : (0 : ℝ) < ((K : ℝ) + 2) ^ 2 := by positivity
    calc (k : ℝ) * Q * ((K : ℝ) + 2) ^ 2
        ≤ ((k : ℝ) + K) * (k * Q / ((K : ℝ) + 2) ^ 2) * ((K : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right this hpos.le
      _ = ((k : ℝ) + K) * (k * Q) := by field_simp
  nlinarith

/-- **The energy of any mode decreases at most exponentially near `1`**: under the two integral
identities, `e^{4KR} (a² + b²)` is nondecreasing on `[1/2, 1)`, since
`(a² + b²)' = (2/R)(k a² − K b²) ≥ −4K (a² + b²)` there. -/
theorem monotoneOn_exp_mul_sq_add_sq {a b : ℝ → ℝ} {μ : ℝ} {k K : ℕ}
    (ha : ContinuousOn a (Ico 0 1)) (hb : ContinuousOn b (Ico 0 1))
    (h1 : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (K + 1) * a R =
      ∫ ρ in (0 : ℝ)..R, ((K + k + 1 : ℝ) * (ρ ^ K * a ρ) + μ * (ρ ^ (K + 1) * b ρ)))
    (h2 : ∀ R ∈ Ioo (0 : ℝ) 1, R ^ (K + 2) * b R =
      ∫ ρ in (0 : ℝ)..R, (2 * (ρ ^ (K + 1) * b ρ) - μ * (ρ ^ (K + 2) * a ρ))) :
    MonotoneOn (fun r => Real.exp (4 * K * r) * (a r ^ 2 + b r ^ 2)) (Ico (1 / 2) 1) := by
  have hdq := hasDerivAt_sq_add_sq ha hb h1 h2
  have hd : ∀ R ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt
      (fun r => Real.exp (4 * K * r) * (a r ^ 2 + b r ^ 2))
      (Real.exp (4 * K * R) * (4 * K * (a R ^ 2 + b R ^ 2) +
        2 * (k * a R ^ 2 - K * b R ^ 2) / R)) R := fun R hR => by
    have he : HasDerivAt (fun r => Real.exp (4 * K * r)) (Real.exp (4 * K * R) * (4 * K)) R := by
      have := ((hasDerivAt_id R).const_mul (4 * (K : ℝ))).exp
      simpa using this
    exact (he.mul (hdq R ⟨by linarith [hR.1], hR.2⟩)).congr_deriv (by ring)
  have hsub : Ico (1 / 2 : ℝ) 1 ⊆ Ico 0 1 := Ico_subset_Ico_left (by norm_num)
  refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) ?_ ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((ha.pow 2).add (hb.pow 2)).mono hsub)
  · rw [interior_Ico]
    exact fun R hR => (hd R hR).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro R hR
    rw [(hd R hR).deriv]
    have hR0 : 0 < R := by linarith [hR.1]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hD : -(4 * K * (a R ^ 2 + b R ^ 2)) ≤ 2 * (k * a R ^ 2 - K * b R ^ 2) / R := by
      rw [le_div_iff₀ hR0]
      nlinarith [sq_nonneg (a R), sq_nonneg (b R), mul_nonneg hK0 (sq_nonneg (a R)),
        mul_nonneg hK0 (sq_nonneg (b R)), mul_nonneg hk0 (sq_nonneg (a R)), hR.1,
        mul_nonneg (mul_nonneg hK0 (add_nonneg (sq_nonneg (a R)) (sq_nonneg (b R))))
          (show (0 : ℝ) ≤ R - 1 / 2 by linarith [hR.1])]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)

end ClassicalAnalysis

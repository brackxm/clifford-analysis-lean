/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselRatioCalculus

/-!
# The regular solutions of the Bessel system `(m − 1)u + t u′ = α v`, `v′ = −α t u`

Clifford-free.  [DBDS11, §4.1, p. 11].  The leading coefficients `(g₀, f₀)` of a solution of the
Clifford–Fourier system (4.2) that is polynomial in `s` solve, on `t > 0`,

`(m − 1) u + t u′ = α v`,  `v′ = −α t u`,  `α = ±1`,

the first order form of `t u″ + m u′ + t u = 0`.  Its solutions regular at `t = 0` are the multiples
of `(J̃_{(m−1)/2}(t), α J̃_{(m−3)/2}(t))` (`besselRatio`), "excluding solutions singular in `t =
0`".

## Main results

* `abs_le_of_hasDerivAt_le` — `|f(t)| ≤ C tᵏ` from `f(0) = 0` and `|f′(τ)| ≤ C k τ^{k−1}`.
* `eq_zero_of_besselSystem` — **uniqueness**: a solution continuous on `[0, ∞)` with `v(0) = 0`
  vanishes on `t > 0` (the bounds `|u(t)|, |v(t)| ≤ M t^{2n}/n!` for every `n`).
* `besselSystem_besselRatio` — `(J̃_{ν+1}(t), α J̃_ν(t))`, `ν = (m − 3)/2`, is a solution.
* `eq_besselRatio_of_besselSystem` — **every solution continuous on `[0, ∞)` is
  `c (J̃_{ν+1}, α J̃_ν)`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology
open scoped Nat

namespace ClassicalAnalysis

/-- `|f(t)| ≤ C tᵏ` from `f(0) = 0`, continuity on `[0, t]` and `|f′(τ)| ≤ C k τ^{k−1}` on
`(0, t)`. -/
theorem abs_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {t C : ℝ} {k : ℕ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hf0 : f 0 = 0)
    (hd : ∀ τ ∈ Ioo 0 t, HasDerivAt f (f' τ) τ)
    (hb : ∀ τ ∈ Ioo 0 t, |f' τ| ≤ C * k * τ ^ (k - 1)) (hk : 1 ≤ k) :
    |f t| ≤ C * t ^ k := by
  have hφ : ∀ τ, HasDerivAt (fun τ => C * τ ^ k) (C * k * τ ^ (k - 1)) τ := fun τ => by
    simpa [mul_assoc] using (hasDerivAt_pow k τ).const_mul C
  have hmono : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → MonotoneOn (fun τ => C * τ ^ k - σ * f τ) (Icc 0 t) := by
    intro σ hσ
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      ((continuousOn_const.mul (continuousOn_pow k)).sub (continuousOn_const.mul hf)) ?_ ?_
    · rw [interior_Icc]
      exact fun τ hτ => ((hφ τ).sub ((hd τ hτ).const_mul σ)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro τ hτ
      have h' : HasDerivAt (fun τ => C * τ ^ k - σ * f τ) (C * k * τ ^ (k - 1) - σ * f' τ) τ :=
        (hφ τ).sub ((hd τ hτ).const_mul σ)
      rw [h'.deriv]
      have := hb τ hτ
      rcases hσ with rfl | rfl
      · have := le_abs_self (f' τ); linarith
      · have := neg_abs_le (f' τ); linarith
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have h1 : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hz : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
  have a := hmono 1 (Or.inl rfl) h0 h1 ht
  have b := hmono (-1) (Or.inr rfl) h0 h1 ht
  simp only [hz, hf0, mul_zero, sub_zero, one_mul, neg_one_mul, sub_neg_eq_add] at a b
  rw [abs_le]; constructor <;> linarith

/-- **Uniqueness of the regular solution**: a solution `(u, v)` of `(m − 1) u + t u′ = α v`,
`v′ = −α t u` on `t > 0`, `|α| = 1`, `m ≥ 2`, continuous on `[0, ∞)` with `v(0) = 0`, vanishes
on `t > 0`. -/
theorem eq_zero_of_besselSystem {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : |α| = 1)
    {u v du dv : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hdu : ∀ t > 0, HasDerivAt u (du t) t) (hdv : ∀ t > 0, HasDerivAt v (dv t) t)
    (h1 : ∀ t > 0, ((m : ℝ) - 1) * u t + t * du t = α * v t)
    (h2 : ∀ t > 0, dv t = -(α * t * u t)) (hv0 : v 0 = 0) :
    ∀ t > 0, u t = 0 ∧ v t = 0 := by
  intro R hR
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    ((hu.mono Icc_subset_Ici_self).prodMk (hv.mono Icc_subset_Ici_self))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hR.le⟩)
  have hMu : ∀ t ∈ Icc 0 R, |u t| ≤ M := fun t ht =>
    (le_max_left _ _).trans (hM t ht)
  have hMv : ∀ t ∈ Icc 0 R, |v t| ≤ M := fun t ht =>
    (le_max_right _ _).trans (hM t ht)
  -- the derivative of `t^{m−1} u`
  have hw : ∀ t > 0, HasDerivAt (fun t => t ^ (m - 1) * u t) (α * t ^ (m - 2) * v t) t := by
    intro t ht
    have h := ((hasDerivAt_pow (m - 1) t).mul (hdu t ht))
    convert h using 1
    have e : t ^ (m - 1) = t ^ (m - 2) * t := by
      rw [← pow_succ]; congr 1; omega
    have := h1 t ht
    rw [e, show m - 1 - 1 = m - 2 by omega]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    linear_combination (-t ^ (m - 2)) * this
  have hα2 : |α| ≤ 1 := hα.le
  -- the bounds `|u|, |v| ≤ M t^{2n}/n!`
  have key : ∀ n : ℕ, ∀ t ∈ Ioc 0 R, |u t| ≤ M * t ^ (2 * n) / n ! ∧
      |v t| ≤ M * t ^ (2 * n) / n ! := by
    intro n
    induction n with
    | zero => intro t ht; simpa using ⟨hMu t (Ioc_subset_Icc_self ht), hMv t (Ioc_subset_Icc_self
        ht)⟩
    | succ n ih =>
      have hn : (0 : ℝ) < n ! := by positivity
      set C := M / ((2 * n + 2) * n !) with hC
      have hC0 : 0 ≤ C := by positivity
      have hvb : ∀ t ∈ Ioc 0 R, |v t| ≤ C * t ^ (2 * n + 2) := by
        intro t ht
        refine abs_le_of_hasDerivAt_le ht.1.le (hv.mono (Icc_subset_Ici_self)) hv0
          (fun τ hτ => hdv τ hτ.1) (fun τ hτ => ?_) (by omega)
        have hτR : τ ∈ Ioc 0 R := ⟨hτ.1, hτ.2.le.trans ht.2⟩
        rw [h2 τ hτ.1, abs_neg, abs_mul, abs_mul, abs_of_pos hτ.1]
        have hb := (ih τ hτR).1
        calc |α| * τ * |u τ| = τ * |u τ| := by rw [hα, one_mul]
          _ ≤ τ * (M * τ ^ (2 * n) / n !) := mul_le_mul_of_nonneg_left hb hτ.1.le
          _ = C * ((2 * n + 2 : ℕ) : ℝ) * τ ^ (2 * n + 2 - 1) := by
              rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, pow_succ, hC]
              push_cast
              field_simp
      set C' := C / (2 * n + m + 1) with hC'
      have hub : ∀ t ∈ Ioc 0 R, |u t| ≤ C' * t ^ (2 * n + 2) := by
        intro t ht
        have hwb := abs_le_of_hasDerivAt_le (f := fun t => t ^ (m - 1) * u t)
          (f' := fun t => α * t ^ (m - 2) * v t) (C := C') (k := 2 * n + m + 1) ht.1.le
          ((continuousOn_pow _).mul (hu.mono Icc_subset_Ici_self))
          (by show (0 : ℝ) ^ (m - 1) * u 0 = 0; rw [zero_pow (by omega), zero_mul])
          (fun σ hσ => hw σ hσ.1) (fun σ hσ => ?_) (by omega)
        · rw [abs_mul, abs_pow, abs_of_pos ht.1] at hwb
          have e : t ^ (2 * n + m + 1) = t ^ (m - 1) * t ^ (2 * n + 2) := by
            rw [← pow_add]; congr 1; omega
          rw [e] at hwb
          have hpos : 0 < t ^ (m - 1) := pow_pos ht.1 _
          nlinarith
        · have hσR : σ ∈ Ioc 0 R := ⟨hσ.1, hσ.2.le.trans ht.2⟩
          have hvσ := hvb σ hσR
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos hσ.1]
          calc |α| * σ ^ (m - 2) * |v σ| = σ ^ (m - 2) * |v σ| := by rw [hα, one_mul]
            _ ≤ σ ^ (m - 2) * (C * σ ^ (2 * n + 2)) :=
                mul_le_mul_of_nonneg_left hvσ (pow_nonneg hσ.1.le _)
            _ = C' * ((2 * n + m + 1 : ℕ) : ℝ) * σ ^ (2 * n + m + 1 - 1) := by
                rw [show 2 * n + m + 1 - 1 = (m - 2) + (2 * n + 2) by omega,
                  pow_add σ (m - 2) (2 * n + 2), hC']
                push_cast
                field_simp
      have hCle : C ≤ M / (n + 1) ! := by
        rw [hC, Nat.factorial_succ]; push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hM0 hn.le]
      have hC'le : C' ≤ C := by
        rw [hC']
        have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
        exact div_le_self hC0 (by linarith)
      intro t ht
      have htp := ht.1.le
      have e : M * t ^ (2 * (n + 1)) / (n + 1) ! = M / (n + 1) ! * t ^ (2 * n + 2) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring]; ring
      rw [e]
      exact ⟨(hub t ht).trans (by gcongr; exact hC'le.trans hCle),
        (hvb t ht).trans (by gcongr)⟩
  have hR' : R ∈ Ioc 0 R := ⟨hR, le_rfl⟩
  have hlim : Tendsto (fun n : ℕ => M * (R ^ 2) ^ n / n !) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (FloorSemiring.tendsto_pow_div_factorial_atTop (R ^ 2)).const_mul M
  have hsq : ∀ n : ℕ, M * R ^ (2 * n) / n ! = M * (R ^ 2) ^ n / n ! := fun n => by rw [pow_mul]
  constructor
  · refine abs_nonpos_iff.1 (ge_of_tendsto' hlim fun n => ?_)
    rw [← hsq]; exact (key n R hR').1
  · refine abs_nonpos_iff.1 (ge_of_tendsto' hlim fun n => ?_)
    rw [← hsq]; exact (key n R hR').2

/-- `t ↦ J̃_μ(t)` has the derivative `−t J̃_{μ+1}(t)`. -/
theorem hasDerivAt_besselRatio_sq {μ : ℝ} (hμ : -1 < μ) (t : ℝ) :
    HasDerivAt (fun t => besselRatio μ (t ^ 2)) (-(t * besselRatio (μ + 1) (t ^ 2))) t := by
  have h := (hasDerivAt_besselRatio_div_two hμ (t ^ 2)).comp t (hasDerivAt_pow 2 t)
  exact h.congr_deriv (by push_cast; ring)

/-- **The regular solution** `(u, v) = (J̃_{ν+1}(t), α J̃_ν(t))`, `ν = (m − 3)/2`, `α² = 1`, of
`(m − 1) u + t u′ = α v`, `v′ = −α t u`. -/
theorem besselSystem_besselRatio {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : α ^ 2 = 1) (t : ℝ) :
    HasDerivAt (fun t => besselRatio (((m : ℝ) - 3) / 2 + 1) (t ^ 2))
        (-(t * besselRatio (((m : ℝ) - 3) / 2 + 2) (t ^ 2))) t ∧
      HasDerivAt (fun t => α * besselRatio (((m : ℝ) - 3) / 2) (t ^ 2))
        (-(α * t * besselRatio (((m : ℝ) - 3) / 2 + 1) (t ^ 2))) t ∧
      ((m : ℝ) - 1) * besselRatio (((m : ℝ) - 3) / 2 + 1) (t ^ 2) +
          t * -(t * besselRatio (((m : ℝ) - 3) / 2 + 2) (t ^ 2)) =
        α * (α * besselRatio (((m : ℝ) - 3) / 2) (t ^ 2)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩
  · have := hasDerivAt_besselRatio_sq (μ := ((m : ℝ) - 3) / 2 + 1) (by linarith) t
    rwa [show ((m : ℝ) - 3) / 2 + 1 + 1 = ((m : ℝ) - 3) / 2 + 2 by ring] at this
  · have := (hasDerivAt_besselRatio_sq (μ := ((m : ℝ) - 3) / 2) (by linarith) t).const_mul α
    convert this using 1; ring
  · have hr := besselRatio_recurrence (μ := ((m : ℝ) - 3) / 2) (by linarith) (t ^ 2)
    rw [show ((m : ℝ) - 3) / 2 + 1 = ((m : ℝ) - 3) / 2 + 1 by rfl] at hr
    have e : α * (α * besselRatio (((m : ℝ) - 3) / 2) (t ^ 2)) =
        besselRatio (((m : ℝ) - 3) / 2) (t ^ 2) := by rw [← mul_assoc, ← sq, hα, one_mul]
    rw [e, hr]; ring

/-- **The regular solutions**: a solution `(u, v)` of `(m − 1) u + t u′ = α v`, `v′ = −α t u`
on `t > 0`, `α = ±1`, `m ≥ 2`, continuous on `[0, ∞)`, is `c (J̃_{ν+1}(t), α J̃_ν(t))`,
`ν = (m − 3)/2`, `c = α v(0)/J̃_ν(0)`. -/
theorem eq_besselRatio_of_besselSystem {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : |α| = 1)
    {u v du dv : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hdu : ∀ t > 0, HasDerivAt u (du t) t) (hdv : ∀ t > 0, HasDerivAt v (dv t) t)
    (h1 : ∀ t > 0, ((m : ℝ) - 1) * u t + t * du t = α * v t)
    (h2 : ∀ t > 0, dv t = -(α * t * u t)) :
    ∀ t > 0, u t = α * v 0 / besselRatio (((m : ℝ) - 3) / 2) 0 *
        besselRatio (((m : ℝ) - 3) / 2 + 1) (t ^ 2) ∧
      v t = α * v 0 / besselRatio (((m : ℝ) - 3) / 2) 0 * α *
        besselRatio (((m : ℝ) - 3) / 2) (t ^ 2) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα2 : α ^ 2 = 1 := by rw [← sq_abs, hα, one_pow]
  set ν := ((m : ℝ) - 3) / 2 with hν
  set c := α * v 0 / besselRatio ν 0 with hc
  have hR0 : besselRatio ν 0 ≠ 0 := (besselRatio_zero_pos (by rw [hν]; linarith)).ne'
  have hcont : ∀ μ : ℝ, -1 < μ → Continuous fun t : ℝ => besselRatio μ (t ^ 2) := fun μ hμ =>
    (differentiable_besselRatio hμ).continuous.comp (continuous_pow 2)
  have hz := eq_zero_of_besselSystem hm hα (u := fun t => u t - c * besselRatio (ν + 1) (t ^ 2))
    (v := fun t => v t - c * (α * besselRatio ν (t ^ 2)))
    (du := fun t => du t - c * -(t * besselRatio (ν + 2) (t ^ 2)))
    (dv := fun t => dv t - c * -(α * t * besselRatio (ν + 1) (t ^ 2)))
    (hu.sub ((hcont _ (by rw [hν]; linarith)).const_smul c).continuousOn)
    (hv.sub (((hcont _ (by rw [hν]; linarith)).const_smul α).const_smul c).continuousOn)
    (fun t ht => (hdu t ht).sub ((besselSystem_besselRatio hm hα2 t).1.const_mul c))
    (fun t ht => (hdv t ht).sub ((besselSystem_besselRatio hm hα2 t).2.1.const_mul c))
    (fun t ht => by
      have := (besselSystem_besselRatio hm hα2 t).2.2
      rw [← hν] at this
      linear_combination h1 t ht - c * this)
    (fun t ht => by rw [h2 t ht]; ring)
    (by
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, hc]
      field_simp
      rw [hα2]; ring)
  intro t ht
  obtain ⟨h1', h2'⟩ := hz t ht
  exact ⟨by linarith, by linarith⟩

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The normalized Bessel function

Clifford-free.  For real `ν > −1` the normalized Bessel function

  `Λ_ν(u) = ∑_j (−1)^j u^j / (4^j j! Γ(j + ν + 1))`

(`normalizedBessel`) is entire in `u`, and `J_ν(z) = (z/2)^ν Λ_ν(z²)` for `z > 0`: the paper's
Bessel functions `J_{k+m/2−1}(λr)` of the eigenfunctions of `∂ₓ − λ` [BDSVA, §4, p. 4] and of the
kernels `K_λ`, `P_{λ²}` [BDSVA, §5, pp. 7–9] are, up to the factor `(λr/2)^ν`, the functions
`Λ_ν(λ²r²)`, which are defined for every real `λ` and every `r`.

## Main results

* `hasSum_normalizedBessel`, `normalizedBessel_zero` — the series converges absolutely for every
  `u`, by `Γ(ν + 1)(ν + 1)^j ≤ Γ(j + ν + 1)` (`gamma_mul_pow_le_gamma`), and `Λ_ν(0) = 1/Γ(ν + 1)`.
* `hasDerivAt_normalizedBessel` — `Λ_ν′ = −Λ_{ν+1}/4`, by termwise differentiation;
  `contDiff_normalizedBessel` — `Λ_ν` is analytic on `ℝ` (`analyticOnNhd_normalizedBessel`), its
  power series having infinite radius.
* `normalizedBessel_recurrence` — `(ν + 1) Λ_{ν+1}(u) − (u/4) Λ_{ν+2}(u) = Λ_ν(u)`, coefficientwise;
  with the derivative, `normalizedBessel_add_deriv`, `(ν + 1) Λ_{ν+1} + u Λ′_{ν+1} = Λ_ν`, and
  `normalizedBessel_ode`, the Bessel equation `u Λ″ + (ν + 1) Λ′ + Λ/4 = 0`.
* `abs_gamma_mul_normalizedBessel_sub_one_le` — **uniform asymptotics**:
  `|Γ(ν + 1) Λ_ν(u) − 1| ≤ e^{|u|/(4(ν+1))} − 1`, so `Γ(ν + 1) Λ_ν → 1` as `ν → ∞` uniformly on
  bounded sets (`tendstoUniformlyOn_gamma_mul_normalizedBessel`), and
  `|Λ_ν(u)| ≤ e^{|u|/(4(ν+1))}/Γ(ν + 1)` (`abs_normalizedBessel_le`).
* `sq_add_sq_normalizedBessel_pos` — **`Λ_ν` and `Λ_{ν+1}` have no common zero**, i.e. `J_ν` and
  `J_{ν+1}` have no common positive zero.  For `u ≤ 0` every term of `Λ_ν(u)` is `≥ 0` and the first
  is `1/Γ(ν + 1) > 0` (`normalizedBessel_pos_of_nonpos`).  For `u > 0`,
  `Λ_ν(u) = Λ_{ν+1}(u) = 0` would give, by the three-term recurrence, `Λ_{ν+j}(u) = 0` for all `j`,
  against `Γ(ν + j + 1) Λ_{ν+j}(u) → 1`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real

namespace ClassicalAnalysis

/-- The coefficients `(−1/4)^j / (j! Γ(j + ν + 1))` of `Λ_ν`. -/
def normalizedBesselCoeff (ν : ℝ) (j : ℕ) : ℝ :=
  (-(1 / 4 : ℝ)) ^ j / (j.factorial * Gamma (j + ν + 1))

/-- **The normalized Bessel function** `Λ_ν(u) = ∑_j (−1)^j u^j / (4^j j! Γ(j + ν + 1))`, entire in
`u`, so that `J_ν(z) = (z/2)^ν Λ_ν(z²)`. -/
def normalizedBessel (ν u : ℝ) : ℝ :=
  ∑' j : ℕ, normalizedBesselCoeff ν j * u ^ j

variable {ν : ℝ}

/-- `Γ(ν + 1)(ν + 1)^j ≤ Γ(j + ν + 1)` for `ν > −1`. -/
theorem gamma_mul_pow_le_gamma (hν : -1 < ν) (j : ℕ) :
    Gamma (ν + 1) * (ν + 1) ^ j ≤ Gamma (j + ν + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpos : (0 : ℝ) < j + ν + 1 := by linarith
    rw [show ((j + 1 : ℕ) : ℝ) + ν + 1 = (j + ν + 1) + 1 by push_cast; ring,
      Gamma_add_one hpos.ne', pow_succ]
    have hG : 0 ≤ Gamma (ν + 1) * (ν + 1) ^ j :=
      mul_nonneg (Gamma_pos_of_pos (by linarith)).le (pow_nonneg (by linarith) j)
    calc Gamma (ν + 1) * ((ν + 1) ^ j * (ν + 1)) = (ν + 1) * (Gamma (ν + 1) * (ν + 1) ^ j) := by
          ring
      _ ≤ (j + ν + 1) * Gamma (j + ν + 1) := mul_le_mul (by linarith) ih hG hpos.le

/-- `Γ(j + ν + 1) > 0` for `ν > −1`. -/
theorem gamma_add_pos (hν : -1 < ν) (j : ℕ) : 0 < Gamma (j + ν + 1) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact Gamma_pos_of_pos (by linarith)

/-- `|c_j| ≤ (1/(4(ν + 1)))^j / j! / Γ(ν + 1)`. -/
theorem abs_normalizedBesselCoeff_le (hν : -1 < ν) (j : ℕ) :
    |normalizedBesselCoeff ν j| ≤ (1 / (4 * (ν + 1))) ^ j / j.factorial / Gamma (ν + 1) := by
  have hν1 : 0 < ν + 1 := by linarith
  have hG := Gamma_pos_of_pos hν1
  have hGj := gamma_add_pos hν j
  have hf : (0 : ℝ) < j.factorial := by positivity
  have e1 : |normalizedBesselCoeff ν j| = (1 / 4) ^ j / (j.factorial * Gamma (j + ν + 1)) := by
    rw [normalizedBesselCoeff, abs_div, abs_pow, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (by positivity)]
  have e2 : (1 / (4 * (ν + 1))) ^ j / j.factorial / Gamma (ν + 1) =
      (1 / 4) ^ j / (j.factorial * (Gamma (ν + 1) * (ν + 1) ^ j)) := by
    rw [div_pow, div_pow, mul_pow]
    field_simp
  rw [e1, e2]
  have hle := gamma_mul_pow_le_gamma hν j
  gcongr

/-- `∑_j |c_j| |x|^j < ∞`. -/
theorem summable_abs_normalizedBesselCoeff (hν : -1 < ν) (x : ℝ) :
    Summable fun j : ℕ => |normalizedBesselCoeff ν j| * |x| ^ j := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((Real.summable_pow_div_factorial (|x| / (4 * (ν + 1)))).div_const (Gamma (ν + 1)))
  calc |normalizedBesselCoeff ν j| * |x| ^ j
      ≤ (1 / (4 * (ν + 1))) ^ j / j.factorial / Gamma (ν + 1) * |x| ^ j :=
        mul_le_mul_of_nonneg_right (abs_normalizedBesselCoeff_le hν j) (by positivity)
    _ = (|x| / (4 * (ν + 1))) ^ j / j.factorial / Gamma (ν + 1) := by
        rw [div_pow, div_pow, one_pow]; ring

/-- The series of `Λ_ν(u)` converges. -/
theorem summable_normalizedBessel (hν : -1 < ν) (u : ℝ) :
    Summable fun j : ℕ => normalizedBesselCoeff ν j * u ^ j :=
  (summable_abs_normalizedBesselCoeff hν u).of_norm_bounded fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

theorem hasSum_normalizedBessel (hν : -1 < ν) (u : ℝ) :
    HasSum (fun j : ℕ => normalizedBesselCoeff ν j * u ^ j) (normalizedBessel ν u) :=
  (summable_normalizedBessel hν u).hasSum

/-- `c_0 = 1/Γ(ν + 1)`. -/
theorem normalizedBesselCoeff_zero (ν : ℝ) : normalizedBesselCoeff ν 0 = (Gamma (ν + 1))⁻¹ := by
  simp [normalizedBesselCoeff]

theorem normalizedBessel_zero (hν : -1 < ν) : normalizedBessel ν 0 = (Gamma (ν + 1))⁻¹ := by
  have h := hasSum_normalizedBessel hν 0
  have h' : HasSum (fun j : ℕ => normalizedBesselCoeff ν j * (0 : ℝ) ^ j)
      (normalizedBesselCoeff ν 0) := by
    convert hasSum_ite_eq 0 (normalizedBesselCoeff ν 0) using 1
    funext j
    rcases j with _ | j <;> simp
  rw [h.unique h', normalizedBesselCoeff_zero]

/-- The shifted coefficient: `(j + 1) c^ν_{j+1} = −c^{ν+1}_j / 4`. -/
theorem succ_mul_normalizedBesselCoeff_succ (hν : -1 < ν) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * normalizedBesselCoeff ν (j + 1) =
      -(normalizedBesselCoeff (ν + 1) j / 4) := by
  have hG := gamma_add_pos (ν := ν + 1) (by linarith) j
  have hf : (0 : ℝ) < j.factorial := by positivity
  simp only [normalizedBesselCoeff]
  rw [show ((j + 1 : ℕ) : ℝ) + ν + 1 = (j : ℝ) + (ν + 1) + 1 by push_cast; ring,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **`Λ_ν′ = −Λ_{ν+1}/4`**. -/
theorem hasDerivAt_normalizedBessel (hν : -1 < ν) (u : ℝ) :
    HasDerivAt (normalizedBessel ν) (-(normalizedBessel (ν + 1) u / 4)) u := by
  set R := |u| + 1 with hR
  have hR0 : 0 < R := by positivity
  set g : ℕ → ℝ → ℝ := fun j y => normalizedBesselCoeff ν j * y ^ j with hg
  set g' : ℕ → ℝ → ℝ := fun j y => normalizedBesselCoeff ν j * (j * y ^ (j - 1)) with hg'
  have hd : ∀ j y, y ∈ Ioo (-R) R → HasDerivAt (g j) (g' j y) y := fun j y _ => by
    simpa [g, g'] using (hasDerivAt_pow j y).const_mul (normalizedBesselCoeff ν j)
  have hb : ∀ j y, y ∈ Ioo (-R) R →
      ‖g' j y‖ ≤ |normalizedBesselCoeff ν j| * |2 * R| ^ j / R := fun j y hy => by
    have hy' : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, le_div_iff₀ hR0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases j with _ | j
    · simp
    · rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * R), mul_pow, Nat.add_sub_cancel, pow_succ R j]
      have h2 : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self).le
      calc ((j + 1 : ℕ) : ℝ) * |y| ^ j * R ≤ 2 ^ (j + 1) * R ^ j * R := by gcongr
        _ = 2 ^ (j + 1) * (R ^ j * R) := by ring
  have hsum : Summable fun j : ℕ => |normalizedBesselCoeff ν j| * |2 * R| ^ j / R :=
    (summable_abs_normalizedBesselCoeff hν (2 * R)).div_const R
  have hu : u ∈ Ioo (-R) R := ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
  have h := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo hd hb hu
    (summable_normalizedBessel hν u) hu
  have hval : HasSum (fun j => g' j u) (-(normalizedBessel (ν + 1) u / 4)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, g', CharP.cast_eq_zero, zero_mul, mul_zero,
      sub_zero]
    have h1 := ((hasSum_normalizedBessel (ν := ν + 1) (by linarith) u).div_const 4).neg
    refine h1.congr_fun fun j => ?_
    simp only [Nat.add_sub_cancel]
    rw [← mul_assoc, mul_comm (normalizedBesselCoeff ν (j + 1)),
      succ_mul_normalizedBesselCoeff_succ hν j]
    ring
  rw [hval.tsum_eq] at h
  exact h

theorem deriv_normalizedBessel (hν : -1 < ν) :
    deriv (normalizedBessel ν) = fun u => -(normalizedBessel (ν + 1) u / 4) :=
  funext fun u => (hasDerivAt_normalizedBessel hν u).deriv

/-- `Λ_ν` is analytic on all of `ℝ`: its power series has infinite radius. -/
theorem analyticOnNhd_normalizedBessel (hν : -1 < ν) :
    AnalyticOnNhd ℝ (normalizedBessel ν) univ := by
  set p := FormalMultilinearSeries.ofScalars ℝ (normalizedBesselCoeff ν) with hpdef
  have hr : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    simpa [abs_of_nonneg r.2] using summable_abs_normalizedBesselCoeff hν (r : ℝ)
  have hp := p.hasFPowerSeriesOnBall (by rw [hr]; exact ENNReal.zero_lt_top)
  have hsum : p.sum = normalizedBessel ν := by
    funext x
    change FormalMultilinearSeries.ofScalarsSum (normalizedBesselCoeff ν) x = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    rfl
  rw [hsum] at hp
  intro x _
  exact hp.analyticAt_of_mem (by rw [hr]; simp)

theorem contDiff_normalizedBessel (hν : -1 < ν) : ContDiff ℝ ⊤ (normalizedBessel ν) :=
  (analyticOnNhd_normalizedBessel hν).contDiff

/-- The three-term recurrence `(ν + 1) Λ_{ν+1}(u) − (u/4) Λ_{ν+2}(u) = Λ_ν(u)`. -/
theorem normalizedBessel_recurrence (hν : -1 < ν) (u : ℝ) :
    (ν + 1) * normalizedBessel (ν + 1) u - u / 4 * normalizedBessel (ν + 2) u =
      normalizedBessel ν u := by
  have hA := (hasSum_nat_add_iff' 1).2 (hasSum_normalizedBessel hν u)
  have hB := (hasSum_nat_add_iff' 1).2 (hasSum_normalizedBessel (ν := ν + 1) (by linarith) u)
  have hC := (hasSum_normalizedBessel (ν := ν + 2) (by linarith) u).mul_left (u / 4)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hA hB
  have hD := (hB.mul_left (ν + 1)).sub hC
  have hterm : ∀ j : ℕ, (ν + 1) * (normalizedBesselCoeff (ν + 1) (j + 1) * u ^ (j + 1)) -
      u / 4 * (normalizedBesselCoeff (ν + 2) j * u ^ j) =
        normalizedBesselCoeff ν (j + 1) * u ^ (j + 1) := fun j => by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpos : (0 : ℝ) < j + ν + 2 := by linarith
    have hG : 0 < Gamma (j + ν + 2) := Gamma_pos_of_pos hpos
    have e1 : Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) = Gamma (j + ν + 2) := by
      congr 1; push_cast; ring
    have e2 : Gamma (((j + 1 : ℕ) : ℝ) + (ν + 1) + 1) = (j + ν + 2) * Gamma (j + ν + 2) := by
      rw [← Gamma_add_one hpos.ne']; congr 1; push_cast; ring
    have e3 : Gamma ((j : ℝ) + (ν + 2) + 1) = (j + ν + 2) * Gamma (j + ν + 2) := by
      rw [← Gamma_add_one hpos.ne']; congr 1; ring
    have hf : (0 : ℝ) < j.factorial := by positivity
    simp only [normalizedBesselCoeff]
    rw [e1, e2, e3, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  simp only [hterm] at hD
  have hcoef : (ν + 1) * normalizedBesselCoeff (ν + 1) 0 = normalizedBesselCoeff ν 0 := by
    have hν1 : (ν + 1) ≠ 0 := by linarith
    rw [normalizedBesselCoeff_zero, normalizedBesselCoeff_zero, Gamma_add_one hν1]
    field_simp [(Gamma_pos_of_pos (by linarith : (0 : ℝ) < ν + 1)).ne']
  have := hD.unique hA
  linarith

/-- `(ν + 1) Λ_{ν+1} + u Λ′_{ν+1} = Λ_ν`. -/
theorem normalizedBessel_add_deriv (hν : -1 < ν) (u : ℝ) :
    (ν + 1) * normalizedBessel (ν + 1) u + u * deriv (normalizedBessel (ν + 1)) u =
      normalizedBessel ν u := by
  rw [deriv_normalizedBessel (by linarith), show ν + 1 + 1 = ν + 2 by ring,
    ← normalizedBessel_recurrence hν u]
  ring

/-- The Bessel equation in normalized form, `u Λ″ + (ν + 1) Λ′ + Λ/4 = 0`. -/
theorem normalizedBessel_ode (hν : -1 < ν) (u : ℝ) :
    u * deriv (deriv (normalizedBessel ν)) u + (ν + 1) * deriv (normalizedBessel ν) u +
      normalizedBessel ν u / 4 = 0 := by
  have h2 : deriv (fun u => -(normalizedBessel (ν + 1) u / 4)) u =
      -(-(normalizedBessel (ν + 2) u / 4) / 4) := by
    have := ((hasDerivAt_normalizedBessel (ν := ν + 1) (by linarith) u).div_const 4).neg
    rw [show (fun u => -(normalizedBessel (ν + 1) u / 4)) =
      -(fun x => normalizedBessel (ν + 1) x / 4) from rfl, this.deriv,
      show ν + 1 + 1 = ν + 2 by ring]
  rw [deriv_normalizedBessel hν, h2, ← normalizedBessel_recurrence hν u]
  ring

/-- **Uniform asymptotics**: `|Γ(ν + 1) Λ_ν(u) − 1| ≤ e^{|u|/(4(ν+1))} − 1`. -/
theorem abs_gamma_mul_normalizedBessel_sub_one_le (hν : -1 < ν) (u : ℝ) :
    |Gamma (ν + 1) * normalizedBessel ν u - 1| ≤ exp (|u| / (4 * (ν + 1))) - 1 := by
  set t := |u| / (4 * (ν + 1)) with ht
  have hG := Gamma_pos_of_pos (by linarith : (0 : ℝ) < ν + 1)
  have hd := ((hasSum_normalizedBessel hν u).mul_left (Gamma (ν + 1))).sub
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  have he : HasSum (fun j : ℕ => t ^ j / j.factorial - if j = 0 then (1 : ℝ) else 0)
      (exp t - 1) := by
    refine HasSum.sub ?_ (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  refine hd.norm_le_of_bounded he fun j => ?_
  rcases j with _ | j
  · simp [normalizedBesselCoeff_zero, hG.ne']
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_zero, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_pos hG, abs_pow]
    calc Gamma (ν + 1) * (|normalizedBesselCoeff ν (j + 1)| * |u| ^ (j + 1))
        ≤ Gamma (ν + 1) * ((1 / (4 * (ν + 1))) ^ (j + 1) / (j + 1).factorial / Gamma (ν + 1) *
            |u| ^ (j + 1)) := by
          gcongr; exact abs_normalizedBesselCoeff_le hν _
      _ = t ^ (j + 1) / (j + 1).factorial := by
          rw [ht, div_pow, div_pow, one_pow]; field_simp

/-- `|Λ_ν(u)| ≤ e^{|u|/(4(ν+1))}/Γ(ν + 1)`. -/
theorem abs_normalizedBessel_le (hν : -1 < ν) (u : ℝ) :
    |normalizedBessel ν u| ≤ exp (|u| / (4 * (ν + 1))) / Gamma (ν + 1) := by
  have hG := Gamma_pos_of_pos (by linarith : (0 : ℝ) < ν + 1)
  have h := abs_gamma_mul_normalizedBessel_sub_one_le hν u
  rw [le_div_iff₀ hG]
  have h1 : |Gamma (ν + 1) * normalizedBessel ν u| ≤ exp (|u| / (4 * (ν + 1))) := by
    have := abs_sub_abs_le_abs_sub (Gamma (ν + 1) * normalizedBessel ν u) 1
    rw [abs_one] at this
    linarith
  rwa [abs_mul, abs_of_pos hG, mul_comm] at h1

/-- `e^{R/(4(ν + 1))} − 1 → 0` as `ν → ∞`. -/
theorem tendsto_exp_div_sub_one (R : ℝ) :
    Tendsto (fun ν : ℝ => exp (R / (4 * (ν + 1))) - 1) atTop (𝓝 0) := by
  have h1 : Tendsto (fun ν : ℝ => 4 * (ν + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_id).const_mul_atTop (by norm_num)
  have h2 : Tendsto (fun ν : ℝ => R / (4 * (ν + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 := ((continuous_exp.tendsto 0).comp h2).sub_const 1
  simpa using h3

/-- `Γ(ν + 1) Λ_ν → 1` as `ν → ∞`, uniformly on bounded sets. -/
theorem tendstoUniformlyOn_gamma_mul_normalizedBessel (R : ℝ) :
    TendstoUniformlyOn (fun ν u => Gamma (ν + 1) * normalizedBessel ν u) (fun _ => 1) atTop
      (Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_exp_div_sub_one R).eventually (gt_mem_nhds hε),
    eventually_gt_atTop (-1 : ℝ)] with ν hν hν1 u hu
  rw [dist_comm, Real.dist_eq]
  refine (abs_gamma_mul_normalizedBessel_sub_one_le hν1 u).trans_lt (lt_of_le_of_lt ?_ hν)
  have hu' : |u| ≤ R := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
  have : 0 < ν + 1 := by linarith
  gcongr

/-- `Λ_ν(u) ≥ 1/Γ(ν + 1) > 0` for `u ≤ 0`. -/
theorem normalizedBessel_pos_of_nonpos (hν : -1 < ν) {u : ℝ} (hu : u ≤ 0) :
    0 < normalizedBessel ν u := by
  have h := le_hasSum (hasSum_normalizedBessel hν u) 0 fun j _ => by
    have e : normalizedBesselCoeff ν j * u ^ j =
        (-u / 4) ^ j / (j.factorial * Gamma (j + ν + 1)) := by
      rw [normalizedBesselCoeff, div_mul_eq_mul_div, ← mul_pow]; ring_nf
    rw [e]
    have := gamma_add_pos hν j
    have : 0 ≤ -u / 4 := by linarith
    positivity
  simp only [pow_zero, mul_one, normalizedBesselCoeff_zero] at h
  exact (inv_pos.2 (Gamma_pos_of_pos (by linarith))).trans_le h

/-- **`Λ_ν` and `Λ_{ν+1}` have no common zero** (`J_ν` and `J_{ν+1}` no common positive zero). -/
theorem sq_add_sq_normalizedBessel_pos (hν : -1 < ν) (u : ℝ) :
    0 < normalizedBessel ν u ^ 2 + normalizedBessel (ν + 1) u ^ 2 := by
  rcases le_or_gt u 0 with hu | hu
  · have := normalizedBessel_pos_of_nonpos hν hu
    positivity
  by_contra hcon
  have h0 : normalizedBessel ν u = 0 ∧ normalizedBessel (ν + 1) u = 0 := by
    constructor <;> nlinarith [sq_nonneg (normalizedBessel ν u),
      sq_nonneg (normalizedBessel (ν + 1) u)]
  have hall : ∀ j : ℕ, normalizedBessel (ν + j) u = 0 ∧ normalizedBessel (ν + j + 1) u = 0 := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hνj : -1 < ν + j := by linarith
      have hr := normalizedBessel_recurrence hνj u
      rw [ih.1, ih.2, mul_zero, zero_sub, neg_eq_zero] at hr
      have h2 : normalizedBessel (ν + j + 2) u = 0 := by
        rcases mul_eq_zero.1 hr with h | h
        · linarith
        · exact h
      push_cast
      refine ⟨by rw [← add_assoc]; exact ih.2, ?_⟩
      rw [show ν + (j + 1) + 1 = ν + j + 2 by ring]
      exact h2
  have ht : Tendsto (fun j : ℕ => exp (u / (4 * (ν + j + 1))) - 1) atTop (𝓝 0) := by
    have := (tendsto_exp_div_sub_one u).comp
      ((tendsto_atTop_add_const_left _ ν tendsto_id).comp tendsto_natCast_atTop_atTop)
    refine this.congr fun j => ?_
    simp [add_assoc]
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hνj : -1 < ν + j := by linarith
  have hb := abs_gamma_mul_normalizedBessel_sub_one_le hνj u
  rw [(hall j).1, mul_zero, zero_sub, abs_neg, abs_one, abs_of_pos hu] at hb
  linarith

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The heat kernel of `ℝᵐ` and the heat equation

The heat kernel `h_t(x) = (4πt)^{−m/2} e^{−|x|²/(4t)}`, `t > 0`, on `ℝᵐ = Fin m → ℝ` with
`|x|² = ∑ᵢ xᵢ²`, as used in [BS00, §3.1] for the window of the windowed Fourier transform:

* `integral_euclideanHeatKernel` — `∫ h_t = 1`;
* `hasDerivAt_euclideanHeatKernel_time`, `hasDerivAt_euclideanHeatKernel_line`,
  `hasDerivAt_euclideanHeatKernel_line_deriv`, `euclideanHeatKernel_heat` — the derivatives of `h_t`, and the heat
  equation `∂_t h_t = ∑ᵢ ∂ᵢ² h_t`;
* `hasDerivAt_euclideanHeatSolution` — **the heat equation for `y(u, t) = ∫ f(x) h_t(x − u) dx`**,
  `∂_t y = ∑ᵢ ∂ᵢ² y` (the derivatives along the coordinate lines), for every integrable `f` with
  values in a Banach space;
* `tendsto_euclideanHeatSolution` — **the initial value** `y(u, t) → f(u)` as `t → 0⁺`, for `f` continuous
  and bounded;
* `hasDerivAt_euclideanHeatKernel_eq_sum` — `h_t` is a null solution of the heat operator,
  `∂_t h_t = ∑ᵢ ∂ᵢ² h_t`;
* `gaborTransform`, `gaborTransform_zero` — the windowed Fourier transform
  `G_t f(ω, u) = ∫ f(x) e^{−i⟨ω, x⟩} h_t(x − u) dx`, with `G_t f(0, u) = y(u, t)`;
* `fourierPi_euclideanHeatKernel`, `gaborTransform_eq_fourierPi` — `ĥ_t(η) = e^{−t|η|²}` and the Fourier form
  `G_t f(ω, u) = (2π)^{−m} e^{−i⟨ω, u⟩} ∫ f̂(ξ) e^{i⟨u, ξ⟩} ĥ_t(ω − ξ) dξ`, for integrable `f`.

The partial derivatives are `∂ᵢ g(u) = d/dτ g(u₁, …, τ, …, u_m)` at `τ = uᵢ`
(`coordLineDeriv`), and the Laplacian is `∑ᵢ ∂ᵢ ∂ᵢ`; derivatives are taken under the integral sign, the
derivatives of the kernel being bounded.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology

namespace ClassicalAnalysis

variable {m : ℕ}

/-- `|x|² = ∑ᵢ xᵢ²` on `ℝᵐ = Fin m → ℝ`. -/
def sqSum (x : Fin m → ℝ) : ℝ := ∑ i, x i ^ 2

theorem sqSum_nonneg (x : Fin m → ℝ) : 0 ≤ sqSum x := Finset.sum_nonneg fun _ _ => sq_nonneg _

variable (m) in
/-- **The heat kernel** `h_t(x) = (4πt)^{−m/2} e^{−|x|²/(4t)}`. -/
def euclideanHeatKernel (t : ℝ) (x : Fin m → ℝ) : ℝ := ((4 * π * t) ^ (-(m : ℝ) / 2)) * Real.exp (-sqSum x / (4 * t))

/-- The partial derivative `∂ᵢ g(u) = d/dτ g(u₁, …, τ, …, u_m)` at `τ = uᵢ`. -/
def coordLineDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin m) (g : (Fin m → ℝ) → F)
    (u : Fin m → ℝ) : F :=
  deriv (fun τ => g (Function.update u i τ)) (u i)

/-- `|x + (τ − xᵢ) eᵢ|² = |x|² − xᵢ² + τ²`: the square sum along a coordinate line. -/
theorem sqSum_update (x : Fin m → ℝ) (i : Fin m) (τ : ℝ) :
    sqSum (Function.update x i τ) = sqSum x - x i ^ 2 + τ ^ 2 := by
  have h : (fun j => Function.update x i τ j ^ 2) = Function.update (fun j => x j ^ 2) i (τ ^ 2) := by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [sqSum, h, Finset.sum_update_of_mem (Finset.mem_univ i), sqSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  ring

theorem sub_update (x u : Fin m → ℝ) (i : Fin m) (τ : ℝ) :
    x - Function.update u i τ = Function.update (x - u) i (x i - τ) := by
  funext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- `n e^{−n/c} ≤ c` for `n ≥ 0`, `c > 0`. -/
theorem mul_exp_neg_div_le {n c : ℝ} (hc : 0 < c) : n * Real.exp (-n / c) ≤ c := by
  have h := Real.add_one_le_exp (n / c)
  have he : Real.exp (-n / c) * Real.exp (n / c) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos := Real.exp_pos (-n / c)
  calc n * Real.exp (-n / c) = c * (n / c) * Real.exp (-n / c) := by field_simp
    _ ≤ c * Real.exp (n / c) * Real.exp (-n / c) := by gcongr; linarith
    _ = c := by rw [mul_assoc, mul_comm (Real.exp _), he, mul_one]

theorem continuous_sqSum : Continuous (sqSum (m := m)) := by
  unfold sqSum; fun_prop

theorem euclideanHeatKernel_pos {t : ℝ} (ht : 0 < t) (x : Fin m → ℝ) : 0 < euclideanHeatKernel m t x := by
  unfold euclideanHeatKernel; positivity

theorem continuous_euclideanHeatKernel (t : ℝ) : Continuous (euclideanHeatKernel m t) := by
  unfold euclideanHeatKernel; exact continuous_const.mul (continuous_sqSum.neg.div_const _).rexp

/-- `h_t(x) ≤ (4πt)^{−m/2}`. -/
theorem euclideanHeatKernel_le {t : ℝ} (ht : 0 < t) (x : Fin m → ℝ) :
    euclideanHeatKernel m t x ≤ (4 * π * t) ^ (-(m : ℝ) / 2) := by
  unfold euclideanHeatKernel
  have h1 : Real.exp (-sqSum x / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sqSum_nonneg x)) (by positivity)
  calc _ ≤ (4 * π * t) ^ (-(m : ℝ) / 2) * 1 := by gcongr
    _ = _ := mul_one _

/-! ## The derivatives of the heat kernel -/

/-- `∂_t h_t(z) = (|z|²/(4t²) − m/(2t)) h_t(z)`. -/
theorem hasDerivAt_euclideanHeatKernel_time {t : ℝ} (ht : 0 < t) (z : Fin m → ℝ) :
    HasDerivAt (fun s => euclideanHeatKernel m s z) ((sqSum z / (4 * t ^ 2) - m / (2 * t)) * euclideanHeatKernel m t z) t := by
  have h4 : 0 < 4 * π * t := by positivity
  have hc := ((hasDerivAt_id t).const_mul (4 * π)).rpow_const (p := -(m : ℝ) / 2) (Or.inl h4.ne')
  have he : HasDerivAt (fun s : ℝ => -sqSum z / (4 * s)) (sqSum z / (4 * t ^ 2)) t := by
    have := ((hasDerivAt_id t).const_mul 4).inv (mul_ne_zero four_ne_zero ht.ne')
    have h2 := this.const_mul (-sqSum z)
    convert h2 using 1
    · funext s; simp [div_eq_mul_inv]
    · simp; field_simp
  have hp := hc.mul he.exp
  unfold euclideanHeatKernel
  convert hp using 1
  · rfl
  simp only [id]
  rw [Real.rpow_sub_one h4.ne']
  field_simp
  ring

/-- `∂_τ h_t(x − (u with τ at i)) = (xᵢ − τ)/(2t) h_t(…)`. -/
theorem hasDerivAt_euclideanHeatKernel_line {t : ℝ} (ht : 0 < t) (x u : Fin m → ℝ) (i : Fin m) (τ : ℝ) :
    HasDerivAt (fun σ => euclideanHeatKernel m t (x - Function.update u i σ))
      ((x i - τ) / (2 * t) * euclideanHeatKernel m t (x - Function.update u i τ)) τ := by
  have hS : ∀ σ, sqSum (x - Function.update u i σ) = sqSum (x - u) - (x i - u i) ^ 2 + (x i - σ) ^ 2 := fun σ => by
    rw [sub_update, sqSum_update]; rfl
  simp only [euclideanHeatKernel, hS]
  have h1 : HasDerivAt (fun σ : ℝ => x i - σ) (-1) τ := by simpa using (hasDerivAt_id τ).const_sub (x i)
  have h2 : HasDerivAt (fun σ : ℝ => (x i - σ) * (x i - σ)) ((-1) * (x i - τ) + (x i - τ) * (-1)) τ := h1.mul h1
  have hq : HasDerivAt (fun σ : ℝ => -(sqSum (x - u) - (x i - u i) ^ 2 + (x i - σ) ^ 2) / (4 * t))
      ((x i - τ) / (2 * t)) τ := by
    have h3 := ((h2.const_add (sqSum (x - u) - (x i - u i) ^ 2)).neg).div_const (4 * t)
    simp only [← sq] at h3
    refine h3.congr_deriv ?_
    field_simp
    ring
  have := (hq.exp).const_mul ((4 * π * t) ^ (-(m : ℝ) / 2))
  convert this using 1
  ring

/-- `∂_τ [(xᵢ − τ)/(2t) h_t(…)] = ((xᵢ − τ)²/(4t²) − 1/(2t)) h_t(…)`. -/
theorem hasDerivAt_euclideanHeatKernel_line_deriv {t : ℝ} (ht : 0 < t) (x u : Fin m → ℝ) (i : Fin m) (τ : ℝ) :
    HasDerivAt (fun σ => (x i - σ) / (2 * t) * euclideanHeatKernel m t (x - Function.update u i σ))
      (((x i - τ) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * euclideanHeatKernel m t (x - Function.update u i τ)) τ := by
  have h1 : HasDerivAt (fun σ : ℝ => (x i - σ) / (2 * t)) (-1 / (2 * t)) τ := by
    have := ((hasDerivAt_id τ).const_sub (x i)).div_const (2 * t)
    simpa using this
  have := h1.mul (hasDerivAt_euclideanHeatKernel_line ht x u i τ)
  convert this using 1
  field_simp
  ring

/-- **The heat equation for the kernel**:
`∂_t h_t(z) = ∑ᵢ (zᵢ²/(4t²) − 1/(2t)) h_t(z)`, the sum of the second derivatives along the axes. -/
theorem euclideanHeatKernel_heat (t : ℝ) (z : Fin m → ℝ) :
    (sqSum z / (4 * t ^ 2) - m / (2 * t)) * euclideanHeatKernel m t z =
      ∑ i, (z i ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * euclideanHeatKernel m t z := by
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sqSum]
  ring

theorem euclideanHeatKernel_neg (t : ℝ) (z : Fin m → ℝ) : euclideanHeatKernel m t (-z) = euclideanHeatKernel m t z := by
  simp [euclideanHeatKernel, sqSum]

/-- `∂ᵢ h_t(v) = −vᵢ/(2t) h_t(v)`. -/
theorem coordLineDeriv_euclideanHeatKernel {t : ℝ} (ht : 0 < t) (i : Fin m) (v : Fin m → ℝ) :
    coordLineDeriv i (euclideanHeatKernel m t) v = -(v i) / (2 * t) * euclideanHeatKernel m t v := by
  have h := hasDerivAt_euclideanHeatKernel_line ht 0 v i (v i)
  simp only [zero_sub, euclideanHeatKernel_neg, Function.update_eq_self, Pi.zero_apply] at h
  exact h.deriv

/-- **`h_t` is a null solution of the heat operator**: `∂_t h_t(z) = ∑ᵢ ∂ᵢ² h_t(z)`. -/
theorem hasDerivAt_euclideanHeatKernel_eq_sum {t : ℝ} (ht : 0 < t) (z : Fin m → ℝ) :
    HasDerivAt (fun s => euclideanHeatKernel m s z) (∑ i, coordLineDeriv i (coordLineDeriv i (euclideanHeatKernel m t)) z) t := by
  rw [show (∑ i, coordLineDeriv i (coordLineDeriv i (euclideanHeatKernel m t)) z) =
      ∑ i, (z i ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * euclideanHeatKernel m t z from
    Finset.sum_congr rfl fun i _ => ?_, ← euclideanHeatKernel_heat]
  · exact hasDerivAt_euclideanHeatKernel_time ht z
  have h := hasDerivAt_euclideanHeatKernel_line_deriv ht 0 z i (z i)
  simp only [zero_sub, euclideanHeatKernel_neg, Function.update_eq_self, Pi.zero_apply, neg_sq] at h
  rw [coordLineDeriv, funext fun v => coordLineDeriv_euclideanHeatKernel ht i v]
  simp only [Function.update_self]
  convert h.deriv using 2

/-! ## The total mass -/

/-- **`∫ h_t = 1`**. -/
theorem integral_euclideanHeatKernel {t : ℝ} (ht : 0 < t) : ∫ x : Fin m → ℝ, euclideanHeatKernel m t x = 1 := by
  have hprod : ∀ x : Fin m → ℝ, Real.exp (-sqSum x / (4 * t)) = ∏ i, Real.exp (-(1 / (4 * t)) * x i ^ 2) := by
    intro x
    rw [← Real.exp_sum, sqSum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [euclideanHeatKernel, hprod]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (fun y : ℝ => Real.exp (-(1 / (4 * t)) * y ^ 2)),
    integral_gaussian, Fintype.card_fin]
  have h4 : 0 < 4 * π * t := by positivity
  rw [show π / (1 / (4 * t)) = 4 * π * t by field_simp, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul h4.le, ← Real.rpow_add h4]
  ring_nf
  exact Real.rpow_zero _

/-! ## Bounds -/

theorem sq_le_sqSum (z : Fin m → ℝ) (i : Fin m) : z i ^ 2 ≤ sqSum z :=
  Finset.single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- `|zᵢ/(2t) h_t(z)| ≤ (4πt)^{−m/2} (1 + 4t)/(2t)`. -/
theorem abs_line_euclideanHeatKernel_le {t : ℝ} (ht : 0 < t) (z : Fin m → ℝ) (i : Fin m) :
    |z i / (2 * t) * euclideanHeatKernel m t z| ≤ (4 * π * t) ^ (-(m : ℝ) / 2) * ((1 + 4 * t) / (2 * t)) := by
  have hc : 0 < (4 * π * t) ^ (-(m : ℝ) / 2) := by positivity
  have he := mul_exp_neg_div_le (n := sqSum z) (show 0 < 4 * t by positivity)
  have hexp : Real.exp (-sqSum z / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sqSum_nonneg z)) (by positivity)
  have hepos := Real.exp_pos (-sqSum z / (4 * t))
  have hz : |z i| ≤ 1 + sqSum z := (show |z i| ≤ 1 + z i ^ 2 by
    nlinarith [abs_nonneg (z i), sq_abs (z i), sq_nonneg (|z i| - 1)]).trans (by linarith [sq_le_sqSum z i])
  rw [euclideanHeatKernel, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t), abs_of_pos (by positivity : 0 <
    (4 * π * t) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum z / (4 * t)))]
  have h1 : |z i| * Real.exp (-sqSum z / (4 * t)) ≤ 1 + 4 * t := by
    calc |z i| * Real.exp (-sqSum z / (4 * t)) ≤ (1 + sqSum z) * Real.exp (-sqSum z / (4 * t)) := by gcongr
      _ = Real.exp (-sqSum z / (4 * t)) + sqSum z * Real.exp (-sqSum z / (4 * t)) := by ring
      _ ≤ 1 + 4 * t := by linarith
  calc |z i| / (2 * t) * ((4 * π * t) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum z / (4 * t)))
      = (4 * π * t) ^ (-(m : ℝ) / 2) * ((|z i| * Real.exp (-sqSum z / (4 * t))) / (2 * t)) := by ring
    _ ≤ _ := by gcongr

/-- `|(zᵢ²/(4t²) − 1/(2t)) h_t(z)| ≤ (4πt)^{−m/2} (1/t + 1/(2t))`. -/
theorem abs_line_deriv_euclideanHeatKernel_le {t : ℝ} (ht : 0 < t) (z : Fin m → ℝ) (i : Fin m) :
    |(z i ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * euclideanHeatKernel m t z| ≤
      (4 * π * t) ^ (-(m : ℝ) / 2) * (1 / t + 1 / (2 * t)) := by
  have he := mul_exp_neg_div_le (n := sqSum z) (show 0 < 4 * t by positivity)
  have hexp : Real.exp (-sqSum z / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sqSum_nonneg z)) (by positivity)
  have hepos := Real.exp_pos (-sqSum z / (4 * t))
  have hzi := sq_le_sqSum z i
  rw [euclideanHeatKernel, abs_mul, abs_of_pos (by positivity : 0 < (4 * π * t) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum z / (4 * t)))]
  have h1 : |z i ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| ≤ z i ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h2 : z i ^ 2 * Real.exp (-sqSum z / (4 * t)) ≤ 4 * t :=
    (mul_le_mul_of_nonneg_right hzi hepos.le).trans he
  calc |z i ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| * ((4 * π * t) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum z / (4 * t)))
      ≤ (z i ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * ((4 * π * t) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum z / (4 * t))) := by
        gcongr
    _ = (4 * π * t) ^ (-(m : ℝ) / 2) * ((z i ^ 2 * Real.exp (-sqSum z / (4 * t))) / (4 * t ^ 2) +
          Real.exp (-sqSum z / (4 * t)) / (2 * t)) := by ring
    _ ≤ (4 * π * t) ^ (-(m : ℝ) / 2) * ((4 * t) / (4 * t ^ 2) + 1 / (2 * t)) := by gcongr
    _ = _ := by congr 1; field_simp

/-- For `t/2 < s < 2t`: `|(|z|²/(4s²) − m/(2s)) h_s(z)| ≤ (2πt)^{−m/2} (8/t + m/t)`. -/
theorem abs_time_euclideanHeatKernel_le {t s : ℝ} (ht : 0 < t) (hs1 : t / 2 < s) (hs2 : s < 2 * t) (z : Fin m → ℝ) :
    |(sqSum z / (4 * s ^ 2) - m / (2 * s)) * euclideanHeatKernel m s z| ≤
      (4 * π * (t / 2)) ^ (-(m : ℝ) / 2) * (8 / t + m / t) := by
  have hs : 0 < s := by linarith
  have he := mul_exp_neg_div_le (n := sqSum z) (show 0 < 8 * t by positivity)
  have hS := sqSum_nonneg z
  have hmono : Real.exp (-sqSum z / (4 * s)) ≤ Real.exp (-sqSum z / (8 * t)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hS (by positivity) (by linarith)
  have hexp : Real.exp (-sqSum z / (4 * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hS) (by positivity)
  have hepos := Real.exp_pos (-sqSum z / (4 * s))
  have hc : (4 * π * s) ^ (-(m : ℝ) / 2) ≤ (4 * π * (t / 2)) ^ (-(m : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have hcpos : 0 < (4 * π * s) ^ (-(m : ℝ) / 2) := by positivity
  rw [euclideanHeatKernel, abs_mul, abs_of_pos (by positivity : 0 < (4 * π * s) ^ (-(m : ℝ) / 2) *
    Real.exp (-sqSum z / (4 * s)))]
  have h1 : |sqSum z / (4 * s ^ 2) - m / (2 * s)| ≤ sqSum z / (4 * s ^ 2) + m / (2 * s) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h2 : sqSum z * Real.exp (-sqSum z / (4 * s)) ≤ 8 * t :=
    (mul_le_mul_of_nonneg_left hmono hS).trans he
  have hs2' : 1 / (4 * s ^ 2) ≤ 1 / t ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hs3 : 1 / (2 * s) ≤ 1 / t := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  calc |sqSum z / (4 * s ^ 2) - m / (2 * s)| * ((4 * π * s) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum z / (4 * s)))
      ≤ (sqSum z / (4 * s ^ 2) + m / (2 * s)) * ((4 * π * s) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum z / (4 * s))) := by
        gcongr
    _ = (4 * π * s) ^ (-(m : ℝ) / 2) * ((sqSum z * Real.exp (-sqSum z / (4 * s))) * (1 / (4 * s ^ 2)) +
          m * (1 / (2 * s)) * Real.exp (-sqSum z / (4 * s))) := by ring
    _ ≤ (4 * π * (t / 2)) ^ (-(m : ℝ) / 2) * ((8 * t) * (1 / t ^ 2) + m * (1 / t) * 1) := by
        gcongr
    _ = _ := by congr 1; field_simp

/-! ## The solution of the initial value problem -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (m) in
/-- **The solution** `y(u, t) = ∫ f(x) h_t(x − u) dx` of the heat equation with initial value `f`. -/
def euclideanHeatSolution (f : (Fin m → ℝ) → F) (u : Fin m → ℝ) (t : ℝ) : F :=
  ∫ x, euclideanHeatKernel m t (x - u) • f x

/-- Differentiation under the integral against an integrable `f`, for a kernel with a bounded
derivative. -/
theorem hasDerivAt_integral_smul_of_bound {f : (Fin m → ℝ) → F} (hf : Integrable f)
    {K K' : ℝ → (Fin m → ℝ) → ℝ} {τ ε M : ℝ} (hε : 0 < ε)
    (hK : ∀ σ, Continuous (K σ)) (hK' : Continuous (K' τ))
    (hKb : ∀ x, |K τ x| ≤ M) (hK'b : ∀ σ ∈ Metric.ball τ ε, ∀ x, |K' σ x| ≤ M)
    (hd : ∀ σ ∈ Metric.ball τ ε, ∀ x, HasDerivAt (fun σ => K σ x) (K' σ x) σ) :
    HasDerivAt (fun σ => ∫ x, K σ x • f x) (∫ x, K' τ x • f x) τ := by
  have hint : ∀ L : (Fin m → ℝ) → ℝ, Continuous L → (∀ x, |L x| ≤ M) → Integrable fun x => L x • f x :=
    fun L hL hb => (hf.norm.const_mul M).mono' (hL.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hb x)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => M * ‖f x‖)
    (Metric.ball_mem_nhds τ hε)
    (Eventually.of_forall fun σ => ((hK σ).aestronglyMeasurable.smul hf.aestronglyMeasurable))
    (hint _ (hK τ) hKb) (hK'.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x σ hσ => ?_) (hf.norm.const_mul M)
    (Eventually.of_forall fun x σ hσ => (hd σ hσ x).smul_const (f x))).2
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  exact hK'b σ hσ x

/-- `∂ᵢ y(u, t) = ∫ f(x) (xᵢ − uᵢ)/(2t) h_t(x − u) dx`. -/
theorem coordLineDeriv_euclideanHeatSolution {f : (Fin m → ℝ) → F} (hf : Integrable f) {t : ℝ} (ht : 0 < t) (i : Fin m) :
    coordLineDeriv i (fun v => euclideanHeatSolution m f v t) =
      fun u => ∫ x, ((x i - u i) / (2 * t) * euclideanHeatKernel m t (x - u)) • f x := by
  funext u
  have h := hasDerivAt_integral_smul_of_bound hf (τ := u i) (ε := 1) one_pos
    (K := fun σ x => euclideanHeatKernel m t (x - Function.update u i σ))
    (K' := fun σ x => (x i - σ) / (2 * t) * euclideanHeatKernel m t (x - Function.update u i σ))
    (M := (4 * π * t) ^ (-(m : ℝ) / 2) * ((1 + 4 * t) / (2 * t)))
    (fun σ => (continuous_euclideanHeatKernel t).comp (continuous_id.sub continuous_const))
    ((continuous_apply i |>.sub continuous_const |>.div_const _).mul
      ((continuous_euclideanHeatKernel t).comp (continuous_id.sub continuous_const)))
    (fun x => by
      rw [abs_of_pos (euclideanHeatKernel_pos ht _)]
      refine (euclideanHeatKernel_le ht _).trans (le_mul_of_one_le_right (by positivity) ?_)
      rw [le_div_iff₀ (by positivity)]; linarith)
    (fun σ _ x => by
      have := abs_line_euclideanHeatKernel_le ht (x - Function.update u i σ) i
      rw [sub_update, Function.update_self] at this
      rw [sub_update]
      exact this)
    (fun σ _ x => hasDerivAt_euclideanHeatKernel_line ht x u i σ)
  rw [coordLineDeriv]
  simp only [euclideanHeatSolution]
  rw [h.deriv, Function.update_eq_self]

/-- `∂ᵢ ∂ᵢ y(u, t) = ∫ f(x) ((xᵢ − uᵢ)²/(4t²) − 1/(2t)) h_t(x − u) dx`. -/
theorem coordLineDeriv_coordLineDeriv_euclideanHeatSolution {f : (Fin m → ℝ) → F} (hf : Integrable f) {t : ℝ} (ht : 0 < t)
    (i : Fin m) (u : Fin m → ℝ) :
    coordLineDeriv i (coordLineDeriv i (fun v => euclideanHeatSolution m f v t)) u =
      ∫ x, (((x i - u i) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * euclideanHeatKernel m t (x - u)) • f x := by
  rw [coordLineDeriv_euclideanHeatSolution hf ht]
  have h := hasDerivAt_integral_smul_of_bound hf (τ := u i) (ε := 1) one_pos
    (K := fun σ x => (x i - Function.update u i σ i) / (2 * t) * euclideanHeatKernel m t (x - Function.update u i σ))
    (K' := fun σ x => ((x i - σ) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * euclideanHeatKernel m t (x - Function.update u i σ))
    (M := (4 * π * t) ^ (-(m : ℝ) / 2) * ((1 + 4 * t) / (2 * t) + (1 / t + 1 / (2 * t))))
    (fun σ => ((continuous_apply i |>.sub continuous_const |>.div_const _).mul
      ((continuous_euclideanHeatKernel t).comp (continuous_id.sub continuous_const))))
    (((continuous_apply i |>.sub continuous_const).pow 2 |>.div_const _ |>.sub continuous_const).mul
      ((continuous_euclideanHeatKernel t).comp (continuous_id.sub continuous_const)))
    (fun x => by
      have := abs_line_euclideanHeatKernel_le ht (x - Function.update u i (u i)) i
      rw [sub_update, Function.update_self] at this
      rw [Function.update_self, sub_update]
      refine this.trans ?_
      have hc : 0 ≤ (4 * π * t) ^ (-(m : ℝ) / 2) := by positivity
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc)
    (fun σ _ x => by
      have := abs_line_deriv_euclideanHeatKernel_le ht (x - Function.update u i σ) i
      rw [sub_update, Function.update_self] at this
      rw [sub_update]
      refine this.trans ?_
      have hc : 0 ≤ (4 * π * t) ^ (-(m : ℝ) / 2) := by positivity
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hc)
    (fun σ _ x => by
      simp only [Function.update_self]
      exact hasDerivAt_euclideanHeatKernel_line_deriv ht x u i σ)
  rw [coordLineDeriv, h.deriv, Function.update_eq_self]

/-- **The heat equation** `∂_t y = Δ_u y = ∑ᵢ ∂ᵢ ∂ᵢ y` for `y(u, t) = ∫ f(x) h_t(x − u) dx`, `t > 0`,
`f` integrable. -/
theorem hasDerivAt_euclideanHeatSolution {f : (Fin m → ℝ) → F} (hf : Integrable f) {t : ℝ} (ht : 0 < t)
    (u : Fin m → ℝ) :
    HasDerivAt (fun s => euclideanHeatSolution m f u s)
      (∑ i, coordLineDeriv i (coordLineDeriv i (fun v => euclideanHeatSolution m f v t)) u) t := by
  have h := hasDerivAt_integral_smul_of_bound hf (τ := t) (ε := t / 2) (by positivity)
    (K := fun s x => euclideanHeatKernel m s (x - u))
    (K' := fun s x => (sqSum (x - u) / (4 * s ^ 2) - m / (2 * s)) * euclideanHeatKernel m s (x - u))
    (M := (4 * π * (t / 2)) ^ (-(m : ℝ) / 2) * (8 / t + m / t) + (4 * π * t) ^ (-(m : ℝ) / 2))
    (fun s => (continuous_euclideanHeatKernel s).comp (continuous_id.sub continuous_const))
    (((continuous_sqSum.comp (continuous_id.sub continuous_const)).div_const _ |>.sub continuous_const).mul
      ((continuous_euclideanHeatKernel t).comp (continuous_id.sub continuous_const)))
    (fun x => by
      rw [abs_of_pos (euclideanHeatKernel_pos ht _)]
      exact (euclideanHeatKernel_le ht _).trans (le_add_of_nonneg_left (by positivity)))
    (fun s hs x => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      refine (abs_time_euclideanHeatKernel_le ht (by linarith) (by linarith) _).trans (le_add_of_nonneg_right (by positivity)))
    (fun s hs x => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact hasDerivAt_euclideanHeatKernel_time (by linarith) _)
  refine h.congr_deriv ?_
  have hint : ∀ i, Integrable fun x => (((x i - u i) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * euclideanHeatKernel m t (x - u)) • f x :=
    fun i => (hf.norm.const_mul ((4 * π * t) ^ (-(m : ℝ) / 2) * (1 / t + 1 / (2 * t)))).mono'
      (((((continuous_apply i).sub continuous_const).pow 2 |>.div_const _ |>.sub continuous_const).mul
        ((continuous_euclideanHeatKernel t).comp (continuous_id.sub continuous_const))).aestronglyMeasurable.smul
          hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact abs_line_deriv_euclideanHeatKernel_le ht (x - u) i)
  rw [Finset.sum_congr rfl (fun i _ => coordLineDeriv_coordLineDeriv_euclideanHeatSolution hf ht i u),
    ← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_smul, euclideanHeatKernel_heat]
  rfl

theorem sqSum_smul (c : ℝ) (w : Fin m → ℝ) : sqSum (c • w) = c ^ 2 * sqSum w := by
  simp only [sqSum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- `∫ e^{−|w|²/2} dw = (2π)^{m/2}` on `ℝᵐ`. -/
theorem integral_exp_neg_sqSum_div_two :
    ∫ w : Fin m → ℝ, Real.exp (-sqSum w / 2) = √(2 * π) ^ m := by
  have hprod : ∀ w : Fin m → ℝ, Real.exp (-sqSum w / 2) = ∏ i, Real.exp (-(1 / 2) * w i ^ 2) := by
    intro w
    rw [← Real.exp_sum, sqSum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [hprod]
  rw [integral_fintype_prod_volume_eq_pow (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)), integral_gaussian,
    Fintype.card_fin]
  congr 2
  field_simp

theorem integrable_exp_neg_sqSum_div_two : Integrable fun w : Fin m → ℝ => Real.exp (-sqSum w / 2) := by
  have hprod : (fun w : Fin m → ℝ => Real.exp (-sqSum w / 2)) = fun w => ∏ i, Real.exp (-(1 / 2) * w i ^ 2) := by
    funext w
    rw [← Real.exp_sum, sqSum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hprod]
  exact Integrable.fintype_prod (f := fun _ y => Real.exp (-(1 / 2) * y ^ 2))
    fun _ => integrable_exp_neg_mul_sq (by norm_num)

/-- `y(u, t) = ∫ (2π)^{−m/2} e^{−|w|²/2} f(u + √(2t) w) dw`. -/
theorem euclideanHeatSolution_eq_integral_gaussian (f : (Fin m → ℝ) → F) (u : Fin m → ℝ) {t : ℝ} (ht : 0 < t) :
    euclideanHeatSolution m f u t =
      ∫ w, ((2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum w / 2)) • f (√(2 * t) • w + u) := by
  have hc : 0 < √(2 * t) := Real.sqrt_pos.2 (by positivity)
  rw [euclideanHeatSolution, ← integral_add_right_eq_self (μ := volume) (fun x => euclideanHeatKernel m t (x - u) • f x) u]
  have h := Measure.integral_comp_smul volume (fun z : Fin m → ℝ => euclideanHeatKernel m t z • f (z + u)) √(2 * t)
  rw [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos hc] at h
  have h' : ∫ z : Fin m → ℝ, euclideanHeatKernel m t z • f (z + u) =
      (√(2 * t) ^ m) • ∫ w : Fin m → ℝ, euclideanHeatKernel m t (√(2 * t) • w) • f (√(2 * t) • w + u) := by
    rw [h, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  simp only [add_sub_cancel_right]
  rw [h', ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [smul_smul, euclideanHeatKernel, sqSum_smul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * t)]
  congr 1
  have h2t : 0 < 2 * t := by positivity
  have h1 : √(2 * t) ^ m = (2 * t) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2t.le]; ring_nf
  have h3 : (2 * t) ^ ((m : ℝ) / 2) * (4 * π * t) ^ (-(m : ℝ) / 2) = (2 * π) ^ (-(m : ℝ) / 2) := by
    rw [show 4 * π * t = (2 * t) * (2 * π) by ring, Real.mul_rpow h2t.le (by positivity), ← mul_assoc,
      ← Real.rpow_add h2t, show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rw [h1, show -(2 * t * sqSum w) / (4 * t) = -sqSum w / 2 by field_simp; ring, ← mul_assoc, h3]

/-- **The initial value** [BS00, §3.1]: `y(u, t) → f(u)` as `t → 0⁺`, for `f` continuous and
bounded. -/
theorem tendsto_euclideanHeatSolution {f : (Fin m → ℝ) → F} [CompleteSpace F] (hfc : Continuous f) {M : ℝ}
    (hfb : ∀ x, ‖f x‖ ≤ M) (u : Fin m → ℝ) :
    Tendsto (fun t => euclideanHeatSolution m f u t) (𝓝[>] 0) (𝓝 (f u)) := by
  have hev : (fun t => euclideanHeatSolution m f u t) =ᶠ[𝓝[>] 0]
      fun t => ∫ w, ((2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum w / 2)) • f (√(2 * t) • w + u) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact euclideanHeatSolution_eq_integral_gaussian f u ht
  refine Tendsto.congr' hev.symm ?_
  have hlim : ∫ w : Fin m → ℝ, ((2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum w / 2)) • f u = f u := by
    rw [integral_smul_const, integral_const_mul, integral_exp_neg_sqSum_div_two]
    have h1 : √(2 * π) ^ m = (2 * π) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    rw [h1, ← Real.rpow_add (by positivity), show -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 by ring, Real.rpow_zero,
      one_smul]
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun w => (2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum w / 2) * M) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun t => Continuous.aestronglyMeasurable ?_
    have h1 : Continuous fun w : Fin m → ℝ => (2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum w / 2) :=
      continuous_const.mul ((continuous_sqSum.neg.div_const _).rexp)
    have h2 : Continuous fun w : Fin m → ℝ => f (√(2 * t) • w + u) := hfc.comp (by fun_prop)
    exact h1.smul h2
  · exact Eventually.of_forall fun t => Eventually.of_forall fun w => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      exact hfb _
  · exact (integrable_exp_neg_sqSum_div_two.const_mul _).mul_const _
  · refine Eventually.of_forall fun w => ?_
    refine Tendsto.const_smul ?_ _
    have h0 : Tendsto (fun t : ℝ => √(2 * t) • w + u) (𝓝[>] 0) (𝓝 (√(2 * 0) • w + u)) :=
      (((continuous_const.mul continuous_id).sqrt.smul continuous_const).add continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simp only [mul_zero, Real.sqrt_zero, zero_smul, zero_add] at h0
    exact (hfc.tendsto u).comp h0

/-- **The window** [BS00, §3.1]: with `h(x) = (2π)^{−m/2} e^{−|x|²/2}`,
`h_t(x) = (2t)^{−m/2} h(x/√(2t)) = 2^{−m} (πt)^{−m/2} e^{−|x|²/(4t)}`, `t > 0`. -/
theorem euclideanHeatKernel_eq {t : ℝ} (ht : 0 < t) (x : Fin m → ℝ) :
    euclideanHeatKernel m t x = (2 * t) ^ (-(m : ℝ) / 2) *
        ((2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum ((√(2 * t))⁻¹ • x) / 2)) ∧
      euclideanHeatKernel m t x = (2 ^ m * (π * t) ^ ((m : ℝ) / 2))⁻¹ * Real.exp (-sqSum x / (4 * t)) := by
  have h2t : 0 < 2 * t := by positivity
  constructor
  · rw [euclideanHeatKernel, ← mul_assoc, ← Real.mul_rpow h2t.le (by positivity)]
    congr 1
    · ring_nf
    · rw [sqSum_smul, inv_pow, Real.sq_sqrt h2t.le, sqSum]
      congr 1
      field_simp
      ring
  · rw [euclideanHeatKernel, show 4 * π * t = 2 ^ (2 : ℝ) * (π * t) by norm_num; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), neg_div]
    congr 2
    ring

/-! ## The windowed Fourier transform -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

variable (m) in
/-- **The windowed Fourier (Gabor) transform** of [BS00, §3.1] with the window `h_t`:
`G_t f(ω, u) = ∫ f(x) e^{−i⟨ω, x⟩} h_t(x − u) dx`. -/
def gaborTransform (t : ℝ) (f : (Fin m → ℝ) → G) (ω u : Fin m → ℝ) : G :=
  ∫ x, Complex.exp (-(Complex.I * ∑ i, ω i * x i)) • (euclideanHeatKernel m t (x - u) : ℂ) • f x

/-- **`G_t f(0, u) = ∫ f(x) h_t(x − u) dx`**, the solution of the heat equation with initial value
`f` (`hasDerivAt_euclideanHeatSolution`, `tendsto_euclideanHeatSolution`). -/
theorem gaborTransform_zero (t : ℝ) (f : (Fin m → ℝ) → G) (u : Fin m → ℝ) :
    gaborTransform m t f 0 u = euclideanHeatSolution m f u t := by
  rw [gaborTransform, euclideanHeatSolution]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.coe_smul]

variable (m) in
/-- The Fourier transform `f̂(ξ) = ∫ e^{−i⟨ξ, x⟩} f(x) dx` on `ℝᵐ = Fin m → ℝ`. -/
def fourierPi (f : (Fin m → ℝ) → G) (ξ : Fin m → ℝ) : G :=
  ∫ x, Complex.exp (-(Complex.I * ∑ i, ξ i * x i)) • f x

theorem integrable_cexp_neg_mul_sqSum {t : ℝ} (ht : 0 < t) :
    Integrable fun η : Fin m → ℝ => Complex.exp (-(t * sqSum η)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin m) (b := (t : ℂ)) (by simpa using ht) 0
  refine h.congr (Eventually.of_forall fun η => ?_)
  simp [sqSum]

/-- `∫ e^{i⟨y, η⟩} e^{−t|η|²} dη = (2π)ᵐ h_t(y)`. -/
theorem integral_cexp_mul_cexp_neg_mul_sqSum {t : ℝ} (ht : 0 < t) (y : Fin m → ℝ) :
    ∫ η : Fin m → ℝ, Complex.exp (Complex.I * ∑ i, y i * η i) * Complex.exp (-(t * sqSum η)) =
      (((2 * π) ^ m * euclideanHeatKernel m t y : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := Fin m) (b := (t : ℂ)) (by simpa using ht)
    (fun i => Complex.I * y i)
  have e : ∀ η : Fin m → ℝ, Complex.exp (Complex.I * ∑ i, y i * η i) * Complex.exp (-(t * sqSum η)) =
      Complex.exp (-(t : ℂ) * ∑ i, (η i : ℂ) ^ 2 + ∑ i, Complex.I * y i * η i) := fun η => by
    rw [← Complex.exp_add, sqSum]
    congr 1
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e, h]
  have hs : (∑ i, (Complex.I * y i) ^ 2) / (4 * t) = ((-sqSum y / (4 * t) : ℝ) : ℂ) := by
    simp_rw [mul_pow, Complex.I_sq, ← Finset.mul_sum, sqSum]
    push_cast
    ring
  rw [hs, ← Complex.ofReal_exp, Fintype.card_fin, show ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (π : ℂ) / t = ((π / t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (by positivity),
    ← Complex.ofReal_mul, euclideanHeatKernel, ← mul_assoc]
  congr 2
  rw [show π / t = (2 * π) ^ (2 : ℝ) * (4 * π * t)⁻¹ by
      rw [Real.rpow_two]; field_simp; ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div,
    show (2 : ℝ) * (m / 2) = (m : ℕ) by ring, Real.rpow_natCast]

/-- `ĥ_t(η) = e^{−t|η|²}`. -/
theorem fourierPi_euclideanHeatKernel {t : ℝ} (ht : 0 < t) (η : Fin m → ℝ) :
    fourierPi m (fun x => (euclideanHeatKernel m t x : ℂ)) η = Complex.exp (-(t * sqSum η)) := by
  have hb : (0 : ℝ) < ((1 / (4 * t) : ℝ) : ℂ).re := by simp; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := Fin m) hb (fun i => -(Complex.I * η i))
  have e : ∀ x : Fin m → ℝ, Complex.exp (-(Complex.I * ∑ i, η i * x i)) • ((euclideanHeatKernel m t x : ℝ) : ℂ) =
      ((4 * π * t) ^ (-(m : ℝ) / 2) : ℝ) *
        Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * ∑ i, (x i : ℂ) ^ 2 + ∑ i, -(Complex.I * η i) * x i) :=
    fun x => by
    rw [euclideanHeatKernel, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [sqSum]
    push_cast
    simp only [neg_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [fourierPi]
  simp_rw [e]
  rw [integral_const_mul, h]
  have hs : (∑ i, (-(Complex.I * η i)) ^ 2) / (4 * ((1 / (4 * t) : ℝ) : ℂ)) = -(t * sqSum η) := by
    simp_rw [neg_sq, mul_pow, Complex.I_sq, ← Finset.mul_sum, sqSum]
    push_cast
    field_simp
  rw [hs, ← mul_assoc]
  convert one_mul _
  rw [Fintype.card_fin, show ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (π : ℂ) / ((1 / (4 * t) : ℝ) : ℂ) = ((4 * π * t : ℝ) : ℂ) by push_cast; field_simp,
    ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
    show -(m : ℝ) / 2 + m / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]

/-- **The Fourier form of the windowed Fourier transform** [BS00, §3.1]:
`G_t f(ω, u) = (2π)^{−m} e^{−i⟨ω, u⟩} ∫ f̂(ξ) e^{i⟨u, ξ⟩} ĥ_t(ω − ξ) dξ`, for every integrable `f`. -/
theorem gaborTransform_eq_fourierPi [CompleteSpace G] {f : (Fin m → ℝ) → G} (hf : Integrable f) {t : ℝ}
    (ht : 0 < t) (ω u : Fin m → ℝ) :
    gaborTransform m t f ω u =
      (((2 * π) ^ m : ℝ) : ℂ)⁻¹ • Complex.exp (-(Complex.I * ∑ i, ω i * u i)) •
        ∫ ξ, Complex.exp (Complex.I * ∑ i, u i * ξ i) •
          fourierPi m (fun x => (euclideanHeatKernel m t x : ℂ)) (ω - ξ) • fourierPi m f ξ := by
  set K : (Fin m → ℝ) → (Fin m → ℝ) → ℂ := fun ξ x => Complex.exp (Complex.I * ∑ i, u i * ξ i) *
    Complex.exp (-(t * sqSum (ω - ξ))) * Complex.exp (-(Complex.I * ∑ i, ξ i * x i)) with hK
  have hnorm : ∀ ξ x, ‖K ξ x‖ = Real.exp (-(t * sqSum (ω - ξ))) := fun ξ x => by
    simp only [hK, norm_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  have hint : Integrable (Function.uncurry fun ξ x => K ξ x • f x) (volume.prod volume) := by
    have hg : Integrable fun ξ : Fin m → ℝ => Real.exp (-(t * sqSum (ω - ξ))) := by
      have := ((integrable_cexp_neg_mul_sqSum (m := m) ht).norm).comp_sub_left ω
      refine this.congr (Eventually.of_forall fun ξ => ?_)
      simp only [Complex.norm_exp]
      simp
    refine (hg.mul_prod hf.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.smul ?_ hf.aestronglyMeasurable.comp_snd
      refine Continuous.aestronglyMeasurable ?_
      simp only [hK, sqSum]
      fun_prop
    · simp [Function.uncurry, norm_smul, hnorm]
  have hinner : ∀ x, ∫ ξ, K ξ x = Complex.exp (Complex.I * ∑ i, (u i - x i) * ω i) *
      (((2 * π) ^ m * euclideanHeatKernel m t (x - u) : ℝ) : ℂ) := fun x => by
    rw [← integral_sub_left_eq_self _ (μ := volume) ω, ← integral_cexp_mul_cexp_neg_mul_sqSum ht (x - u),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [hK, sub_sub_cancel]
    simp only [← Complex.exp_add]
    congr 1
    have hs : (∑ i, u i * (ω - η) i) - ∑ i, (ω - η) i * x i = ∑ i, (u i - x i) * ω i + ∑ i, (x - u) i * η i := by
      simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hs' := congrArg (fun r : ℝ => (r : ℂ)) hs
    push_cast at hs' ⊢
    linear_combination Complex.I * hs'
  have step : ∫ ξ, Complex.exp (Complex.I * ∑ i, u i * ξ i) •
      fourierPi m (fun x => (euclideanHeatKernel m t x : ℂ)) (ω - ξ) • fourierPi m f ξ =
      ∫ x, (∫ ξ, K ξ x) • f x := by
    have hx : ∀ x, (∫ ξ, K ξ x) • f x = ∫ ξ, K ξ x • f x := fun x => (integral_smul_const _ _).symm
    simp_rw [hx]
    rw [← integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [fourierPi_euclideanHeatKernel ht, fourierPi, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hK, smul_smul, mul_assoc]
  rw [step, gaborTransform, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hinner, smul_smul, smul_smul, smul_smul]
  congr 1
  have he : Complex.exp (-(Complex.I * ∑ i, ω i * u i)) * Complex.exp (Complex.I * ∑ i, (u i - x i) * ω i) =
      Complex.exp (-(Complex.I * ∑ i, ω i * x i)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : (((2 * π) ^ m : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  rw [Complex.ofReal_mul, ← he]
  calc _ = Complex.exp (-(Complex.I * ∑ i, ω i * u i)) * Complex.exp (Complex.I * ∑ i, (u i - x i) * ω i) *
        (euclideanHeatKernel m t (x - u) : ℂ) * ((((2 * π) ^ m : ℝ) : ℂ)⁻¹ * (((2 * π) ^ m : ℝ) : ℂ)) := by
        rw [inv_mul_cancel₀ hc, mul_one]
    _ = _ := by ring

end ClassicalAnalysis

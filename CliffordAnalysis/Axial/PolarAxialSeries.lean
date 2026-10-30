/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.PolarAxialMonogenic
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Axially monogenic functions of degree `k` as power series in `x₀`

To solve the system `(II)'` of `Axial/PolarAxialMonogenic.lean` with initial values `A(0, ρ)`,
`B(0, ρ)`, [DSS92, III.2.1, pp. 311–312] looks for `A = ∑ x₀ˡ Aₗ(ρ)`, `B = ∑ x₀ˡ Bₗ(ρ)`; the
system then becomes the recurrence

`(III)  Aₗ₊₁ = (Bₗ' + (k + m − 1)/ρ Bₗ)/(l + 1),   Bₗ₊₁ = (−Aₗ' + k/ρ Aₗ)/(l + 1)`,

to be solved with `(IV)  A₀ = A(·, 0)`, `B₀ = B(·, 0)`.  Here, with constants `μ`, `κ` for
`k + m − 1`, `k`:

* `axialPowerSeries` — the series `∑ₗ x₀ˡ aₗ(ρ)` on the half plane `(x₀, ρ)`;
  `axialPowerSeries_zero_fst` — **(IV)**, its value at `x₀ = 0` is `a₀(ρ)`.
* `hasDerivAt_axialPowerSeries_snd`, `hasDerivAt_axialPowerSeries_fst_termwise` — termwise
  differentiation in `ρ` and in `x₀` under a bound `|aₗ|, |aₗ'| ≤ Mₗ`, `∑ Mₗ rˡ < ∞`, for
  `|x₀| ≤ r`, resp. `|x₀| < r`; `hasDerivAt_axialPowerSeries_fst` — in `x₀` when `(l + 1) aₗ₊₁` is
  dominated by `Mₗ` itself, as under `(III)`.
* `axialPowerSeries_cauchyRiemann` — **`(III)` solves `(II)'`**: under the recurrence,
  `∂ₓ₀A = ∂_ρB + μ/ρ B` and `∂ₓ₀B = −∂_ρA + κ/ρ A` on `|x₀| < r`, `ρ ∈ W`.
* `eq_zero_of_tsum_pow_mul_eq_zero` — uniqueness of the coefficients of a convergent power series
  vanishing near `0`; `summable_succ_mul_pow_of_lt` — the derived series converges on a smaller
  radius.
* `recurrence_of_hasDerivAt_axialPowerSeries`, `axialPowerSeries_hasDerivAt_fst_iff_recurrence` —
  **`(II)'` forces `(III)`**: the system for the series holds on `|x₀| < r` if and only if the
  coefficients satisfy the recurrence.
* `smoothCKMonogenicOnNhd_axialPolarMul_axialPowerSeries` — with `μ = k + n − 1`, `κ = k`: if the
  sums are smooth on `(−r, r) × W`, `(A + ωB) Pₖ(ω)` is monogenic on
  `{(x₀, x) : |x₀| < r, |x| ∈ W}`, with initial values `(a₀ + ω b₀) Pₖ(ω)`.

## Deviations from the source

The source passes between `(II)'` and `(III)`–`(IV)` formally, without discussing convergence.
Here convergence is a hypothesis: the coefficients and their `ρ`-derivatives are dominated by
`Mₗ` on an open `W ⊆ (0, ∞)` with `∑ Mₗ rˡ < ∞`, and the system is stated with the partial
derivatives as one-variable derivatives along the coordinate lines.  For the monogenicity of
`(A + ωB) Pₖ(ω)` the joint smoothness of the sums, which `SmoothCKMonogenicOnNhd` requires and
the bounds on the first derivatives do not give, is a further hypothesis.  The recurrence is
stated multiplied out, `(l + 1) aₗ₊₁ = bₗ' + μ/ρ bₗ`.

See the reference key in `references.md`.
-/

@[expose] public section

open scoped ContDiff Topology
open Filter

noncomputable section

namespace CliffordAnalysis

/-- **The `x₀`-power series** `∑ₗ x₀ˡ aₗ(ρ)` with coefficients `aₗ` functions of `ρ`, read on the
half plane `(x₀, ρ)` [DSS92, III.2.1, p. 311]. -/
def axialPowerSeries (a : ℕ → ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => ∑' l, q.1 ^ l * a l q.2

variable {a b a' b' : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {r : ℝ} {W : Set ℝ}

/-- **(IV)**: on `x₀ = 0` the series is its constant term. -/
theorem axialPowerSeries_zero_fst (a : ℕ → ℝ → ℝ) (ρ : ℝ) :
    axialPowerSeries a (0, ρ) = a 0 ρ := by
  rw [axialPowerSeries, tsum_eq_single 0 fun l hl => by simp [zero_pow hl]]
  simp

/-- A dominated `x₀`-power series converges for `|x₀| ≤ r`. -/
theorem summable_pow_mul_of_abs_le (hM : Summable fun l => M l * r ^ l) {x₀ : ℝ}
    (hx : |x₀| ≤ r) {f : ℕ → ℝ} (hf : ∀ l : ℕ, |f l| ≤ M l) : Summable fun l => x₀ ^ l * f l :=
  Summable.of_norm_bounded hM fun l => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul (hf l) (pow_le_pow_left₀ (abs_nonneg _) hx l) (by positivity)
      ((abs_nonneg _).trans (hf l))

/-- **Termwise differentiation in `ρ`**: for coefficients differentiable on an open `W` with
`|aₗ|, |aₗ'| ≤ Mₗ` there and `∑ Mₗ rˡ < ∞`, `∂_ρ ∑ x₀ˡ aₗ(ρ) = ∑ x₀ˡ aₗ'(ρ)` for `|x₀| ≤ r`. -/
theorem hasDerivAt_axialPowerSeries_snd (hW : IsOpen W) (hM : Summable fun l => M l * r ^ l)
    (ha : ∀ l : ℕ, ∀ ρ ∈ W, HasDerivAt (a l) (a' l ρ) ρ) (haM : ∀ l : ℕ, ∀ ρ ∈ W, |a l ρ| ≤ M l)
    (ha'M : ∀ l : ℕ, ∀ ρ ∈ W, |a' l ρ| ≤ M l) {x₀ ρ : ℝ} (hx : |x₀| ≤ r) (hρ : ρ ∈ W) :
    HasDerivAt (fun s => axialPowerSeries a (x₀, s)) (axialPowerSeries a' (x₀, ρ)) ρ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW ρ hρ
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  refine hasDerivAt_tsum_of_isPreconnected (u := fun l => M l * r ^ l)
    (g := fun l s => x₀ ^ l * a l s) (g' := fun l s => x₀ ^ l * a' l s) hM Metric.isOpen_ball
    (convex_ball ρ ε).isPreconnected (fun l y hy => (ha l y (hball hy)).const_mul _)
    (fun l y hy => ?_) (Metric.mem_ball_self hε)
    (summable_pow_mul_of_abs_le hM hx fun l => haM l ρ hρ) (Metric.mem_ball_self hε)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul (ha'M l y (hball hy)) (pow_le_pow_left₀ (abs_nonneg _) hx l) (by positivity)
    ((abs_nonneg _).trans (ha'M l y (hball hy)))

/-- **Termwise differentiation in `x₀` under the recurrence**: if
`(l + 1) aₗ₊₁ = gₗ` with `|gₗ(ρ)| ≤ C Mₗ` and `∑ Mₗ rˡ < ∞`, then for `|x₀| < r`,
`∂ₓ₀ ∑ x₀ˡ aₗ(ρ) = ∑ x₀ˡ gₗ(ρ)`. -/
theorem hasDerivAt_axialPowerSeries_fst (hM : Summable fun l => M l * r ^ l)
    (hM0 : ∀ l : ℕ, 0 ≤ M l) {ρ C : ℝ} (hC : 0 ≤ C) {g : ℕ → ℝ}
    (hrec : ∀ l : ℕ, ((l : ℝ) + 1) * a (l + 1) ρ = g l) (hgM : ∀ l : ℕ, |g l| ≤ C * M l) {x₀ : ℝ}
    (hx : |x₀| < r) :
    HasDerivAt (fun t => axialPowerSeries a (t, ρ)) (∑' l, x₀ ^ l * g l) x₀ := by
  have hr : 0 < r := (abs_nonneg _).trans_lt hx
  set u : ℕ → ℝ := fun l => C * (M (l - 1) * r ^ (l - 1))
  have hu : Summable u := by
    refine Summable.mul_left C ((summable_nat_add_iff 1).1 ?_)
    simpa using hM
  have hterm : ∀ l : ℕ, ∀ t ∈ Set.Ioo (-r) r,
      HasDerivAt (fun t => t ^ l * a l ρ) ((l : ℝ) * t ^ (l - 1) * a l ρ) t :=
    fun l t _ => (hasDerivAt_pow l t).mul_const _
  have hbound : ∀ l : ℕ, ∀ t ∈ Set.Ioo (-r) r, ‖(l : ℝ) * t ^ (l - 1) * a l ρ‖ ≤ u l := by
    intro l t ht
    have htr : |t| ≤ r := abs_le.2 ⟨ht.1.le, ht.2.le⟩
    cases l with
    | zero => simpa [u] using mul_nonneg hC (mul_nonneg (hM0 0) (pow_nonneg hr.le 0))
    | succ j =>
      simp only [u, Nat.add_sub_cancel]
      rw [show ((j + 1 : ℕ) : ℝ) * t ^ j * a (j + 1) ρ = t ^ j * g j by
        rw [← hrec j]; push_cast; ring]
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |t| ^ j * |g j| ≤ r ^ j * (C * M j) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) htr j) (hgM j) (abs_nonneg _)
              (pow_nonneg hr.le _)
        _ = C * (M j * r ^ j) := by ring
  have hd := hasDerivAt_tsum_of_isPreconnected (u := u) (g := fun l t => t ^ l * a l ρ)
    (g' := fun l t => (l : ℝ) * t ^ (l - 1) * a l ρ) hu isOpen_Ioo isPreconnected_Ioo hterm
    hbound (y₀ := 0) (by simp [hr]) ?_ (y := x₀) (abs_lt.1 hx)
  · have hsum : Summable fun l => x₀ ^ l * g l :=
      summable_pow_mul_of_abs_le ((hM.mul_left C).congr fun l => by ring) hx.le hgM
    have hg : ∀ l : ℕ, ((l + 1 : ℕ) : ℝ) * x₀ ^ (l + 1 - 1) * a (l + 1) ρ = x₀ ^ l * g l :=
      fun l => by rw [Nat.add_sub_cancel, ← hrec l]; push_cast; ring
    have heq : ∑' l : ℕ, (l : ℝ) * x₀ ^ (l - 1) * a l ρ = ∑' l, x₀ ^ l * g l := by
      rw [tsum_eq_zero_add' (f := fun l : ℕ => (l : ℝ) * x₀ ^ (l - 1) * a l ρ)
        (hsum.congr fun l => (hg l).symm)]
      simp only [CharP.cast_eq_zero, zero_mul, zero_add, hg]
    exact heq ▸ hd
  · exact summable_of_ne_finset_zero (s := {0}) fun l hl => by
      simp only [Finset.mem_singleton] at hl
      simp [zero_pow hl]

/-! ### The recurrence `(III)` solves the system `(II)'` -/

section Recurrence

variable {μ κ : ℝ}

/-- `|(l + 1) x| ≤ (l + 1) m` from `|x| ≤ m`. -/
private theorem abs_succ_mul_le {x m : ℝ} (l : ℕ) (h : |x| ≤ m) :
    |((l : ℝ) + 1) * x| ≤ ((l : ℝ) + 1) * m := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `|g + c h| ≤ (1 + |c|) M` from `|g|, |h| ≤ M`. -/
theorem abs_add_mul_le_of_abs_le {g h c m : ℝ} (hg : |g| ≤ m) (hh : |h| ≤ m) :
    |g + c * h| ≤ (1 + |c|) * m := by
  calc |g + c * h| ≤ |g| + |c| * |h| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ m + |c| * m := by gcongr
    _ = (1 + |c|) * m := by ring

/-- **`∂ₓ₀ A = ∂_ρB + μ/ρ B`** for `A = ∑ x₀ˡ aₗ(ρ)`, `B = ∑ x₀ˡ bₗ(ρ)` whose coefficients satisfy
the first recurrence of `(III)`, `(l + 1) aₗ₊₁ = bₗ' + μ/ρ bₗ`, for `|x₀| < r`. -/
theorem hasDerivAt_axialPowerSeries_fst_of_recurrence (hM : Summable fun l => M l * r ^ l)
    (hM0 : ∀ l : ℕ, 0 ≤ M l) {ρ : ℝ} (hbM : ∀ l : ℕ, |b l ρ| ≤ M l)
    (hb'M : ∀ l : ℕ, |b' l ρ| ≤ M l)
    (hrec : ∀ l : ℕ, ((l : ℝ) + 1) * a (l + 1) ρ = b' l ρ + μ / ρ * b l ρ) {x₀ : ℝ}
    (hx : |x₀| < r) :
    HasDerivAt (fun t => axialPowerSeries a (t, ρ))
      (axialPowerSeries b' (x₀, ρ) + μ / ρ * axialPowerSeries b (x₀, ρ)) x₀ := by
  have hd := hasDerivAt_axialPowerSeries_fst hM hM0 (by positivity : (0 : ℝ) ≤ 1 + |μ / ρ|)
    hrec (fun l => abs_add_mul_le_of_abs_le (hb'M l) (hbM l)) hx
  have hb := summable_pow_mul_of_abs_le hM hx.le hbM
  have hb' := summable_pow_mul_of_abs_le hM hx.le hb'M
  convert hd using 1
  simp only [axialPowerSeries]
  rw [← tsum_mul_left, ← Summable.tsum_add hb' (hb.mul_left (μ / ρ))]
  exact tsum_congr fun l => by ring

/-- **`∂ₓ₀ B = −∂_ρA + κ/ρ A`** for coefficients satisfying the second recurrence of `(III)`,
`(l + 1) bₗ₊₁ = −aₗ' + κ/ρ aₗ`, for `|x₀| < r`. -/
theorem hasDerivAt_axialPowerSeries_fst_of_recurrence_neg (hM : Summable fun l => M l * r ^ l)
    (hM0 : ∀ l : ℕ, 0 ≤ M l) {ρ : ℝ} (haM : ∀ l : ℕ, |a l ρ| ≤ M l)
    (ha'M : ∀ l : ℕ, |a' l ρ| ≤ M l)
    (hrec : ∀ l : ℕ, ((l : ℝ) + 1) * b (l + 1) ρ = -a' l ρ + κ / ρ * a l ρ) {x₀ : ℝ}
    (hx : |x₀| < r) :
    HasDerivAt (fun t => axialPowerSeries b (t, ρ))
      (-axialPowerSeries a' (x₀, ρ) + κ / ρ * axialPowerSeries a (x₀, ρ)) x₀ := by
  have hd := hasDerivAt_axialPowerSeries_fst_of_recurrence (a := b) (b := a)
    (b' := fun l s => -a' l s) hM hM0 haM (fun l => by rw [abs_neg]; exact ha'M l) hrec hx
  convert hd using 2
  simp only [axialPowerSeries, mul_neg, tsum_neg]

/-- **The recurrence `(III)` solves `(II)'`** [DSS92, III.2.1, (III), p. 312]: if the coefficients
`aₗ`, `bₗ` are differentiable on an open `W`, bounded with their derivatives by `Mₗ`,
`∑ Mₗ rˡ < ∞`, and satisfy
`(l + 1) aₗ₊₁ = bₗ' + μ/ρ bₗ`, `(l + 1) bₗ₊₁ = −aₗ' + κ/ρ aₗ` on `W`,
then `A = ∑ x₀ˡ aₗ(ρ)`, `B = ∑ x₀ˡ bₗ(ρ)` have, for `|x₀| < r` and `ρ ∈ W`, the partial
derivatives `∂ₓ₀A = ∂_ρB + μ/ρ B` and `∂ₓ₀B = −∂_ρA + κ/ρ A`, with `∂_ρA`, `∂_ρB` the termwise
series: the system `(II)'`. -/
theorem axialPowerSeries_cauchyRiemann (hW : IsOpen W) (hM : Summable fun l => M l * r ^ l)
    (hM0 : ∀ l : ℕ, 0 ≤ M l) (ha : ∀ l : ℕ, ∀ ρ ∈ W, HasDerivAt (a l) (a' l ρ) ρ)
    (hb : ∀ l : ℕ, ∀ ρ ∈ W, HasDerivAt (b l) (b' l ρ) ρ) (haM : ∀ l : ℕ, ∀ ρ ∈ W, |a l ρ| ≤ M l)
    (ha'M : ∀ l : ℕ, ∀ ρ ∈ W, |a' l ρ| ≤ M l) (hbM : ∀ l : ℕ, ∀ ρ ∈ W, |b l ρ| ≤ M l)
    (hb'M : ∀ l : ℕ, ∀ ρ ∈ W, |b' l ρ| ≤ M l)
    (hrecA : ∀ l : ℕ, ∀ ρ ∈ W, ((l : ℝ) + 1) * a (l + 1) ρ = b' l ρ + μ / ρ * b l ρ)
    (hrecB : ∀ l : ℕ, ∀ ρ ∈ W, ((l : ℝ) + 1) * b (l + 1) ρ = -a' l ρ + κ / ρ * a l ρ)
    {x₀ ρ : ℝ} (hx : |x₀| < r) (hρ : ρ ∈ W) :
    HasDerivAt (fun t => axialPowerSeries a (t, ρ))
        (axialPowerSeries b' (x₀, ρ) + μ / ρ * axialPowerSeries b (x₀, ρ)) x₀ ∧
      HasDerivAt (fun t => axialPowerSeries b (t, ρ))
        (-axialPowerSeries a' (x₀, ρ) + κ / ρ * axialPowerSeries a (x₀, ρ)) x₀ ∧
      HasDerivAt (fun s => axialPowerSeries a (x₀, s)) (axialPowerSeries a' (x₀, ρ)) ρ ∧
      HasDerivAt (fun s => axialPowerSeries b (x₀, s)) (axialPowerSeries b' (x₀, ρ)) ρ :=
  ⟨hasDerivAt_axialPowerSeries_fst_of_recurrence hM hM0 (fun l => hbM l ρ hρ)
      (fun l => hb'M l ρ hρ) (fun l => hrecA l ρ hρ) hx,
    hasDerivAt_axialPowerSeries_fst_of_recurrence_neg hM hM0 (fun l => haM l ρ hρ)
      (fun l => ha'M l ρ hρ) (fun l => hrecB l ρ hρ) hx,
    hasDerivAt_axialPowerSeries_snd hW hM ha haM ha'M hx.le hρ,
    hasDerivAt_axialPowerSeries_snd hW hM hb hbM hb'M hx.le hρ⟩

end Recurrence

/-! ### `(II)'` forces the recurrence `(III)` -/

section Necessity

/-- **Uniqueness of power-series coefficients**: if `∑ |cₗ| sˡ < ∞` for some `s > 0` and
`∑ xˡ cₗ = 0` for `|x| < ε`, then every `cₗ = 0`. -/
theorem eq_zero_of_tsum_pow_mul_eq_zero {c : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
    (hc : Summable fun l => |c l| * s ^ l) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : ℝ, |x| < ε → ∑' l, x ^ l * c l = 0) : c = 0 := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  let s' : NNReal := ⟨s, hs.le⟩
  have hrad : (s' : ENNReal) ≤ p.radius :=
    p.le_radius_of_summable_norm (hc.congr fun l => by
      simp only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
      rfl)
  have hpos : 0 < p.radius := (ENNReal.coe_pos.2 ((NNReal.coe_pos (r := s')).1 hs)).trans_le hrad
  have hp := (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt
  have h0 : p.sum =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
    rw [Pi.zero_apply, ← h x (by simpa using hx)]
    simp only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, mul_comm]
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).1
    (hp.eq_zero_of_eventually h0)

/-- `∑ (l + 1) Mₗ₊₁ sˡ < ∞` for `0 < s < r` when `∑ Mₗ rˡ < ∞`, `Mₗ ≥ 0`. -/
theorem summable_succ_mul_pow_of_lt {M : ℕ → ℝ} {r s : ℝ} (hM : Summable fun l => M l * r ^ l)
    (hM0 : ∀ l : ℕ, 0 ≤ M l) (hs : 0 < s) (hsr : s < r) :
    Summable fun l : ℕ => ((l : ℝ) + 1) * M (l + 1) * s ^ l := by
  have hr : 0 < r := hs.trans hsr
  set q := s / r
  have hq0 : 0 ≤ q := (div_pos hs hr).le
  have hq1 : q < 1 := (div_lt_one hr).2 hsr
  obtain ⟨K, hK⟩ := (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).bddAbove_range
  have hK' : ∀ l : ℕ, ((l : ℝ) + 1) * q ^ (l + 1) ≤ K := fun l => by
    simpa using hK ⟨l + 1, rfl⟩
  have hshift : Summable fun l : ℕ => M (l + 1) * r ^ (l + 1) :=
    (summable_nat_add_iff 1).2 hM
  refine Summable.of_nonneg_of_le
    (fun l => mul_nonneg (mul_nonneg (by positivity) (hM0 _)) (pow_nonneg hs.le _)) (fun l => ?_)
    (hshift.mul_right (K / s))
  have hid : ((l : ℝ) + 1) * M (l + 1) * s ^ l =
      M (l + 1) * r ^ (l + 1) * (((l : ℝ) + 1) * q ^ (l + 1)) / s := by
    simp only [q, div_pow]
    field_simp
    ring
  rw [hid, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK' l) hs.le)
    (mul_nonneg (hM0 _) (pow_nonneg hr.le _))

/-- **Termwise differentiation in `x₀`**: for `|aₗ(ρ)| ≤ Mₗ`, `∑ Mₗ rˡ < ∞` and `|x₀| < r`,
`∂ₓ₀ ∑ x₀ˡ aₗ(ρ) = ∑ x₀ˡ (l + 1) aₗ₊₁(ρ)`. -/
theorem hasDerivAt_axialPowerSeries_fst_termwise (hM : Summable fun l => M l * r ^ l)
    (hM0 : ∀ l : ℕ, 0 ≤ M l) {ρ : ℝ} (haM : ∀ l : ℕ, |a l ρ| ≤ M l) {x₀ : ℝ} (hx : |x₀| < r) :
    HasDerivAt (fun t => axialPowerSeries a (t, ρ))
      (∑' l : ℕ, x₀ ^ l * (((l : ℝ) + 1) * a (l + 1) ρ)) x₀ := by
  obtain ⟨s, hs, hsr⟩ := exists_between hx
  have hs0 : 0 < s := (abs_nonneg _).trans_lt hs
  exact hasDerivAt_axialPowerSeries_fst (M := fun l => ((l : ℝ) + 1) * M (l + 1))
    (summable_succ_mul_pow_of_lt hM hM0 hs0 hsr) (fun l => by have := hM0 (l + 1); positivity)
    zero_le_one (fun l => rfl) (fun l => by rw [one_mul]; exact abs_succ_mul_le l (haM (l + 1))) hs

/-- **`(II)'` forces `(III)`** [DSS92, III.2.1, p. 312, "The equations (II)' then lead to the
recurrence relations (III)"]: if `A = ∑ x₀ˡ aₗ(ρ)`, `B = ∑ x₀ˡ bₗ(ρ)` and `∑ x₀ˡ bₗ'(ρ)`, all
dominated by `Mₗ` with `∑ Mₗ rˡ < ∞`, satisfy `∂ₓ₀A = ∑ x₀ˡ bₗ'(ρ) + μ/ρ B` for `|x₀| < r`, then
`(l + 1) aₗ₊₁(ρ) = bₗ'(ρ) + μ/ρ bₗ(ρ)` for every `l`. -/
theorem recurrence_of_hasDerivAt_axialPowerSeries (hr : 0 < r)
    (hM : Summable fun l => M l * r ^ l) (hM0 : ∀ l : ℕ, 0 ≤ M l) {μ ρ : ℝ}
    (haM : ∀ l : ℕ, |a l ρ| ≤ M l) (hbM : ∀ l : ℕ, |b l ρ| ≤ M l)
    (hb'M : ∀ l : ℕ, |b' l ρ| ≤ M l)
    (h : ∀ x₀ : ℝ, |x₀| < r → HasDerivAt (fun t => axialPowerSeries a (t, ρ))
      (axialPowerSeries b' (x₀, ρ) + μ / ρ * axialPowerSeries b (x₀, ρ)) x₀) (l : ℕ) :
    ((l : ℝ) + 1) * a (l + 1) ρ = b' l ρ + μ / ρ * b l ρ := by
  set c : ℕ → ℝ := fun l => ((l : ℝ) + 1) * a (l + 1) ρ - (b' l ρ + μ / ρ * b l ρ)
  suffices hc : c = 0 by simpa [c, sub_eq_zero] using congrFun hc l
  have hr2 : 0 < r / 2 := by positivity
  have hcM : ∀ l : ℕ, |c l| ≤ ((l : ℝ) + 1) * M (l + 1) + (1 + |μ / ρ|) * M l := fun l => by
    calc |c l| ≤ |((l : ℝ) + 1) * a (l + 1) ρ| + |b' l ρ + μ / ρ * b l ρ| := abs_sub _ _
      _ ≤ ((l : ℝ) + 1) * M (l + 1) + (1 + |μ / ρ|) * M l := by
        gcongr
        exacts [abs_succ_mul_le l (haM (l + 1)), abs_add_mul_le_of_abs_le (hb'M l) (hbM l)]
  have hsum1 := summable_succ_mul_pow_of_lt hM hM0 hr2 (by linarith)
  have hsum2 : Summable fun l : ℕ => M l * (r / 2) ^ l :=
    Summable.of_nonneg_of_le (fun l => mul_nonneg (hM0 l) (by positivity))
      (fun l => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr2.le (by linarith) l) (hM0 l)) hM
  refine eq_zero_of_tsum_pow_mul_eq_zero hr2 ?_ hr fun x₀ hx => ?_
  · refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
      (hsum1.add (hsum2.mul_left (1 + |μ / ρ|)))
    calc |c l| * (r / 2) ^ l ≤ (((l : ℝ) + 1) * M (l + 1) + (1 + |μ / ρ|) * M l) * (r / 2) ^ l :=
          mul_le_mul_of_nonneg_right (hcM l) (by positivity)
      _ = ((l : ℝ) + 1) * M (l + 1) * (r / 2) ^ l + (1 + |μ / ρ|) * (M l * (r / 2) ^ l) := by
          ring
  · have hd := (h x₀ hx).unique (hasDerivAt_axialPowerSeries_fst_termwise hM hM0 haM hx)
    obtain ⟨s, hs, hsr⟩ := exists_between hx
    have hs0 : 0 < s := (abs_nonneg _).trans_lt hs
    have hS1 : Summable fun l : ℕ => x₀ ^ l * (((l : ℝ) + 1) * a (l + 1) ρ) :=
      summable_pow_mul_of_abs_le (M := fun l => ((l : ℝ) + 1) * M (l + 1))
        (summable_succ_mul_pow_of_lt hM hM0 hs0 hsr) hs.le fun l => abs_succ_mul_le l (haM (l + 1))
    have hS2 := summable_pow_mul_of_abs_le hM hx.le hb'M
    have hS3 := summable_pow_mul_of_abs_le hM hx.le hbM
    simp only [axialPowerSeries] at hd
    simp only [c, mul_sub, mul_add]
    rw [Summable.tsum_sub hS1 (hS2.add (hS3.mul_left (μ / ρ) |>.congr fun l => by ring)),
      Summable.tsum_add hS2 (hS3.mul_left (μ / ρ) |>.congr fun l => by ring), ← hd,
      sub_eq_zero, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun l => by ring

/-- **`(II)'` for the `x₀`-power series is equivalent to `(III)`** [DSS92, III.2.1, (II)' and
(III), pp. 311–312]: for coefficients `aₗ`, `bₗ` and functions `aₗ'`, `bₗ'` (their derivatives,
when the series are to be differentiated in `ρ`) dominated at `ρ` by `Mₗ` with `∑ Mₗ rˡ < ∞`,
`r > 0`, the `x₀`-derivatives of `A = ∑ x₀ˡ aₗ(ρ)`, `B = ∑ x₀ˡ bₗ(ρ)` are
`∂ₓ₀A = ∑ x₀ˡ bₗ'(ρ) + μ/ρ B` and `∂ₓ₀B = −∑ x₀ˡ aₗ'(ρ) + κ/ρ A` on `|x₀| < r` if and only if
`(l + 1) aₗ₊₁ = bₗ' + μ/ρ bₗ` and `(l + 1) bₗ₊₁ = −aₗ' + κ/ρ aₗ` at `ρ` for every `l`. -/
theorem axialPowerSeries_hasDerivAt_fst_iff_recurrence {a' : ℕ → ℝ → ℝ} (hr : 0 < r)
    (hM : Summable fun l => M l * r ^ l) (hM0 : ∀ l : ℕ, 0 ≤ M l) {μ κ ρ : ℝ}
    (haM : ∀ l : ℕ, |a l ρ| ≤ M l) (ha'M : ∀ l : ℕ, |a' l ρ| ≤ M l)
    (hbM : ∀ l : ℕ, |b l ρ| ≤ M l) (hb'M : ∀ l : ℕ, |b' l ρ| ≤ M l) :
    (∀ x₀ : ℝ, |x₀| < r →
      HasDerivAt (fun t => axialPowerSeries a (t, ρ))
          (axialPowerSeries b' (x₀, ρ) + μ / ρ * axialPowerSeries b (x₀, ρ)) x₀ ∧
        HasDerivAt (fun t => axialPowerSeries b (t, ρ))
          (-axialPowerSeries a' (x₀, ρ) + κ / ρ * axialPowerSeries a (x₀, ρ)) x₀) ↔
      ∀ l : ℕ, ((l : ℝ) + 1) * a (l + 1) ρ = b' l ρ + μ / ρ * b l ρ ∧
        ((l : ℝ) + 1) * b (l + 1) ρ = -a' l ρ + κ / ρ * a l ρ := by
  constructor
  · intro h l
    refine ⟨recurrence_of_hasDerivAt_axialPowerSeries hr hM hM0 haM hbM hb'M
      (fun x₀ hx => (h x₀ hx).1) l, ?_⟩
    have hneg : ∀ x₀ : ℝ, -axialPowerSeries a' (x₀, ρ) =
        axialPowerSeries (fun l s => -a' l s) (x₀, ρ) := fun x₀ => by
      simp only [axialPowerSeries, mul_neg, tsum_neg]
    exact recurrence_of_hasDerivAt_axialPowerSeries (b' := fun l s => -a' l s) hr hM hM0 hbM haM
      (fun l => by rw [abs_neg]; exact ha'M l)
      (fun x₀ hx => by rw [← hneg]; exact (h x₀ hx).2) l
  · intro h x₀ hx
    exact ⟨hasDerivAt_axialPowerSeries_fst_of_recurrence hM hM0 hbM hb'M (fun l => (h l).1) hx,
      hasDerivAt_axialPowerSeries_fst_of_recurrence_neg hM hM0 haM ha'M (fun l => (h l).2) hx⟩

end Necessity

/-! ### Monogenic functions from the recurrence -/

variable {n k : ℕ} {P : CliffordPolynomial n}

/-- **The CK extension by the recurrence** [DSS92, III.2.1, (I)'–(IV), pp. 311–312]: for `Pₖ`
homogeneous monogenic of degree `k` and coefficients as in `axialPowerSeries_cauchyRiemann` with
`μ = k + n − 1`, `κ = k`, on an open `W ⊆ (0, ∞)`, if the sums `A = ∑ x₀ˡ aₗ(ρ)`,
`B = ∑ x₀ˡ bₗ(ρ)` are smooth on `(−r, r) × W`, then `(A + ωB) Pₖ(ω)` is monogenic on
`{(x₀, x) : |x₀| < r, |x| ∈ W}`; its initial values at `x₀ = 0` are `(a₀(ρ) + ω b₀(ρ)) Pₖ(ω)`
(`axialPowerSeries_zero_fst`). -/
theorem smoothCKMonogenicOnNhd_axialPolarMul_axialPowerSeries
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P) (hW : IsOpen W)
    (hWpos : ∀ ρ ∈ W, 0 < ρ) (hM : Summable fun l => M l * r ^ l) (hM0 : ∀ l : ℕ, 0 ≤ M l)
    (ha : ∀ l : ℕ, ∀ ρ ∈ W, HasDerivAt (a l) (a' l ρ) ρ)
    (hb : ∀ l : ℕ, ∀ ρ ∈ W, HasDerivAt (b l) (b' l ρ) ρ) (haM : ∀ l : ℕ, ∀ ρ ∈ W, |a l ρ| ≤ M l)
    (ha'M : ∀ l : ℕ, ∀ ρ ∈ W, |a' l ρ| ≤ M l) (hbM : ∀ l : ℕ, ∀ ρ ∈ W, |b l ρ| ≤ M l)
    (hb'M : ∀ l : ℕ, ∀ ρ ∈ W, |b' l ρ| ≤ M l)
    (hrecA : ∀ l : ℕ, ∀ ρ ∈ W,
      ((l : ℝ) + 1) * a (l + 1) ρ = b' l ρ + ((n : ℝ) + k - 1) / ρ * b l ρ)
    (hrecB : ∀ l : ℕ, ∀ ρ ∈ W, ((l : ℝ) + 1) * b (l + 1) ρ = -a' l ρ + k / ρ * a l ρ)
    (hA : ContDiffOn ℝ ∞ (axialPowerSeries a) (Set.Ioo (-r) r ×ˢ W))
    (hB : ContDiffOn ℝ ∞ (axialPowerSeries b) (Set.Ioo (-r) r ×ˢ W)) :
    SmoothCKMonogenicOnNhd
      (axialPolarMul n (axialPowerSeries a) (axialPowerSeries b) (cliffordPolynomialRealize n P))
      (axialPolarDomain n (Set.Ioo (-r) r ×ˢ W)) := by
  have hV : IsOpen (Set.Ioo (-r) r ×ˢ W) := isOpen_Ioo.prod hW
  refine smoothCKMonogenicOnNhd_axialPolarMul hV (fun q hq => hWpos _ hq.2) hP hmono hA hB ?_
  rintro ⟨x₀, ρ⟩ hq
  have hx : |x₀| < r := abs_lt.2 hq.1
  have hρ : ρ ∈ W := hq.2
  obtain ⟨h1, h2, h3, h4⟩ := axialPowerSeries_cauchyRiemann hW hM hM0 ha hb haM ha'M hbM hb'M
    hrecA hrecB hx hρ
  have hdA : DifferentiableAt ℝ (axialPowerSeries a) (x₀, ρ) :=
    (hA.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hdB : DifferentiableAt ℝ (axialPowerSeries b) (x₀, ρ) :=
    (hB.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  rw [axialTimeDeriv_eq_of_hasDerivAt hdA h1, axialTimeDeriv_eq_of_hasDerivAt hdB h2,
    axialRadialDeriv_eq_of_hasDerivAt hdA h3, axialRadialDeriv_eq_of_hasDerivAt hdB h4]
  constructor <;> ring

end CliffordAnalysis

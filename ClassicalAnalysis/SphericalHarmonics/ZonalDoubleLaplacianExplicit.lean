/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.ZonalLaplacianExplicit

/-!
# The double Laplacian of `C_k^λ(w)|x|^ℓ|y|^ℓ`, explicitly

The second half of [ADW21, Appendix A, pp. 22–23], on a finite-dimensional real inner product
space `E` of dimension `N`, `w = ⟨x, y⟩/(|x||y|)`, `x ≠ 0`, `y ≠ 0`, `C_m = 0` for `m < 0`:

* `laplacian_gegenbauer_mul_norm_pow_self`: the case `ℓ = k` of the key formula,
  `Δₓ[C_k^λ(w)|x|^k] = (2λ + 2 − N)|x|^{k−2} 2λ C_{k−2}^{λ+1}(w)` [ADW21, p. 22];
* `harmonicOnNhd_gegenbauer_mul_norm_pow_self_iff`: for `k ≥ 2`, `λ > −1/2`, `λ ≠ 0`,
  `C_k^λ(w)|x|^k` is harmonic off the origin iff `λ = (N − 2)/2`; the printed statement (without
  `k ≥ 2`, `λ ≠ 0`) fails for `k = 0`
  (`not_forall_harmonicOnNhd_gegenbauer_mul_norm_pow_self_iff_printed`);
* `laplacian_gegenbauer_mul_norm_pow_right`, `laplacian_gegenbauer_lowered_mul_norm_pow_right`:
  the key formula in the variable `y`;
* `laplacianXY_gegenbauer_mul_norm_pow`, `laplacianXY_gegenbauer_mul_norm_pow_eq`:
  [ADW21, Proposition A.1, p. 23], the first line corrected (the source repeats the factor
  `|x|^{ℓ−2}` in its second term: `not_forall_laplacianXY_gegenbauer_mul_norm_pow_printed`);
* `laplacianXY_gegenbauer_mul_norm_pow_self`: the display for `ℓ = k` [ADW21, p. 22];
* `laplacianXY_gegenbauer_one_mul_norm_pow_self_of_finrank_eq_six`: `N = 6`, `λ = 1`,
  `Δ_yΔₓ[C_k^1(w)(|x||y|)^k] = −16(1 + k)C_{k−2}^2(w)(|x||y|)^{k−2}` [ADW21, p. 23].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace Polynomial

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The case `ℓ = k` -/

/-- **[ADW21, Appendix A, p. 22, the case `ℓ = k`]**: for `x ≠ 0`, `y ≠ 0`, with `C_m = 0` for
`m < 0`, `Δₓ[C_k^λ(w)|x|^k] = 2λ(2λ + 2 − N)wC_{k−1}^{λ+1}(w)|x|^{k−2}
+ k(N − 2 − 2λ)C_k^λ(w)|x|^{k−2} = (2λ + 2 − N)|x|^{k−2}[2λwC_{k−1}^{λ+1}(w) − kC_k^λ(w)]
= (2λ + 2 − N)|x|^{k−2}(2λ)C_{k−2}^{λ+1}(w)`. -/
theorem laplacian_gegenbauer_mul_norm_pow_self (μ : ℝ) (k : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    (Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k) x =
      2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((k : ℤ) - 2) +
        k * (Module.finrank ℝ E - 2 - 2 * μ) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ((k : ℤ) - 2)) ∧
    (Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k) x =
      (2 * μ + 2 - Module.finrank ℝ E) * ‖x‖ ^ ((k : ℤ) - 2) *
        (2 * μ * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) -
          k * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)))) ∧
    (Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k) x =
      (2 * μ + 2 - Module.finrank ℝ E) * ‖x‖ ^ ((k : ℤ) - 2) *
        (2 * μ * (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [laplacian_gegenbauer_mul_norm_pow_eq_ode μ k k hx hy]
    ring
  · rw [laplacian_gegenbauer_mul_norm_pow_eq_ode μ k k hx hy]
    ring
  · rw [laplacian_gegenbauer_mul_norm_pow μ k k hx hy]
    ring

/-- **[ADW21, Appendix A, p. 22]**, corrected: for `y ≠ 0`, `k ≥ 2`, `λ > −1/2`, `λ ≠ 0`,
`C_k^λ(w)|x|^k` is harmonic in `x` off the origin iff `λ = (N − 2)/2`.  The hypotheses `k ≥ 2` and
`λ ≠ 0` are needed: `C_0^λ(w)|x|⁰ = 1` and `C_1^λ(w)|x| = 2λ⟨x, y⟩/|y|` are harmonic for every
`λ`, and `C_k^0 = 0` for `k ≥ 1`
(`not_forall_harmonicOnNhd_gegenbauer_mul_norm_pow_self_iff_printed` refutes the printed
statement). -/
theorem harmonicOnNhd_gegenbauer_mul_norm_pow_self_iff {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) {y : E} (hy : y ≠ 0) :
    HarmonicOnNhd
        (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k)
        {0}ᶜ ↔
      μ = (Module.finrank ℝ E - 2) / 2 := by
  have hΔ : ∀ x : E, x ≠ 0 →
      Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k) x =
        (2 * μ + 2 - Module.finrank ℝ E) * ‖x‖ ^ ((k : ℤ) - 2) *
          (2 * μ * (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖))) := fun x hx => by
    rw [(laplacian_gegenbauer_mul_norm_pow_self μ k hx hy).2.2, ite_eq_left hk]
  constructor
  · intro h
    have h1 : Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) *
        ‖z‖ ^ k) y = 0 := (h y hy).2.self_of_nhds
    have hw : inner ℝ y y / (‖y‖ * ‖y‖) = 1 := by
      rw [real_inner_self_eq_norm_sq, sq]
      exact div_self (mul_ne_zero (norm_ne_zero_iff.2 hy) (norm_ne_zero_iff.2 hy))
    rw [hΔ y hy, hw, gegenbauerPolynomial_eval_one] at h1
    have hP : 0 < (ascPochhammer ℝ (k - 2)).eval (2 * (μ + 1)) :=
      ascPochhammer_pos _ _ (by linarith)
    have hpos : 0 < ‖y‖ ^ ((k : ℤ) - 2) := zpow_pos (norm_pos_iff.2 hy) _
    have hf : (0 : ℝ) < ((k - 2).factorial : ℝ) := by positivity
    have h2 : 2 * μ + 2 - Module.finrank ℝ E = 0 := by
      rcases mul_eq_zero.1 h1 with h3 | h3
      · rcases mul_eq_zero.1 h3 with h4 | h4
        · exact h4
        · exact absurd h4 hpos.ne'
      · rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd h4 (mul_ne_zero two_ne_zero hμ0)
        · exact absurd h4 (div_pos hP hf).ne'
    linarith
  · intro hμN x hx
    have hx' : x ≠ 0 := hx
    refine ⟨contDiffAt_eval_inner_div_mul_norm_pow _ k y hx', ?_⟩
    filter_upwards [isOpen_ne.mem_nhds hx'] with z hz
    rw [hΔ z hz, hμN, Pi.zero_apply]
    ring

/-- **The printed harmonicity criterion of [ADW21, Appendix A, p. 22] fails**: "`C_k^λ(w)|x|^k`
is harmonic iff `2λ + 2 − N = 0`" is false for `k = 0`, `λ = N/2`, where the function is the
constant `1`. -/
theorem not_forall_harmonicOnNhd_gegenbauer_mul_norm_pow_self_iff_printed {y : E} (hy : y ≠ 0) :
    ¬ ∀ (k : ℕ) (μ : ℝ), -1 / 2 < μ →
      (HarmonicOnNhd
          (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k)
          {0}ᶜ ↔
        2 * μ + 2 - Module.finrank ℝ E = 0) := by
  intro h
  have hN : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have h0 := h 0 (Module.finrank ℝ E / 2) (by linarith)
  have hH : HarmonicOnNhd (fun z : E =>
      (gegenbauerPolynomial (Module.finrank ℝ E / 2 : ℝ) 0).eval
        (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ 0) {0}ᶜ := by
    intro x hx
    have hx' : x ≠ 0 := hx
    refine ⟨contDiffAt_eval_inner_div_mul_norm_pow _ 0 y hx', ?_⟩
    filter_upwards [isOpen_ne.mem_nhds hx'] with z hz
    rw [laplacian_gegenbauer_mul_norm_pow _ 0 0 hz hy]
    simp
  have := h0.1 hH
  linarith

/-! ## The key formula in the variable `y` -/

omit [FiniteDimensional ℝ E] in
private theorem fun_swap (f : ℝ[X]) (ℓ : ℕ) (x : E) :
    (fun y' : E => f.eval (inner ℝ x y' / (‖x‖ * ‖y'‖)) * ‖y'‖ ^ ℓ) =
      fun y' => f.eval (inner ℝ y' x / (‖y'‖ * ‖x‖)) * ‖y'‖ ^ ℓ := by
  funext y'
  rw [real_inner_comm y' x, mul_comm ‖x‖]

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_right (f : ℝ[X]) (ℓ : ℕ) (x : E) {y : E} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (fun y' : E => f.eval (inner ℝ x y' / (‖x‖ * ‖y'‖)) * ‖y'‖ ^ ℓ) y := by
  rw [fun_swap]
  exact contDiffAt_eval_inner_div_mul_norm_pow f ℓ x hy

/-- **The key formula of [ADW21, Appendix A, p. 22] in `y`**: for `x ≠ 0`, `y ≠ 0`,
`Δ_y[C_k^λ(w)|y|^ℓ] = |y|^{ℓ−2}{2λ(2λ + 2 − N)C_{k−2}^{λ+1}(w)
+ (ℓ − k)(N + k + ℓ − 2)C_k^λ(w)}`. -/
theorem laplacian_gegenbauer_mul_norm_pow_right (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun y' : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y' / (‖x‖ * ‖y'‖)) *
        ‖y'‖ ^ ℓ) y =
      ‖y‖ ^ ((ℓ : ℤ) - 2) * (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
          (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
        ((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) := by
  rw [fun_swap, laplacian_gegenbauer_mul_norm_pow μ k ℓ hy hx, real_inner_comm x y,
    mul_comm ‖y‖ ‖x‖]

/-- **The key formula of [ADW21, Appendix A, p. 22] in `y`, for `C_{k−2}^{λ+1}`**: for `x ≠ 0`,
`y ≠ 0`, with `C_m = 0` for `m < 0`,
`Δ_y[C_{k−2}^{λ+1}(w)|y|^ℓ] = |y|^{ℓ−2}{(2λ + 2)(2λ + 4 − N)C_{k−4}^{λ+2}(w)
+ (ℓ − k + 2)(N + k + ℓ − 4)C_{k−2}^{λ+1}(w)}`. -/
theorem laplacian_gegenbauer_lowered_mul_norm_pow_right (μ : ℝ) (k ℓ : ℕ) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    Δ (fun y' : E => (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
        (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ ℓ) y =
      ‖y‖ ^ ((ℓ : ℤ) - 2) * ((2 * μ + 2) * (2 * μ + 4 - Module.finrank ℝ E) *
          (if 4 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 4)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
        ((ℓ : ℝ) - k + 2) * (Module.finrank ℝ E + k + ℓ - 4) *
          (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0)) := by
  by_cases hk : 2 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [ite_eq_left hk, Nat.add_sub_cancel]
    rw [laplacian_gegenbauer_mul_norm_pow_right (μ + 1) m ℓ hx hy,
      show μ + 1 + 1 = μ + 2 by ring]
    by_cases hm : 2 ≤ m
    · rw [ite_eq_left hm, ite_eq_left (by omega), show m + 2 - 4 = m - 2 by omega]
      push_cast
      ring
    · rw [ite_eq_right hm, ite_eq_right (by omega)]
      push_cast
      ring
  · simp only [ite_eq_right hk, zero_mul, ite_eq_right (show ¬ 4 ≤ k by omega)]
    simp

/-! ## The double Laplacian: [ADW21, Proposition A.1] -/

private theorem laplacian_const_mul_add {g₁ g₂ : E → ℝ} {y : E} (c a b : ℝ)
    (h₁ : ContDiffAt ℝ 2 g₁ y) (h₂ : ContDiffAt ℝ 2 g₂ y) :
    Δ (fun z => c * (a * g₁ z + b * g₂ z)) y = c * (a * Δ g₁ y + b * Δ g₂ y) := by
  have e : (fun z => c * (a * g₁ z + b * g₂ z)) = c • (a • g₁ + b • g₂) := by
    funext z
    simp [smul_eq_mul]
  have ha : ContDiffAt ℝ 2 (a • g₁) y := h₁.const_smul a
  have hb : ContDiffAt ℝ 2 (b • g₂) y := h₂.const_smul b
  have hab : ContDiffAt ℝ 2 (a • g₁ + b • g₂) y := ha.add hb
  rw [e, laplacian_smul c hab, smul_eq_mul, ha.laplacian_add hb, laplacian_smul a h₁,
    laplacian_smul b h₂, smul_eq_mul, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private theorem fun_lowered (μ : ℝ) (k ℓ : ℕ) (x : E) :
    (fun y' : E => (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
        (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ ℓ) =
      fun y' => (if 2 ≤ k then gegenbauerPolynomial (μ + 1) (k - 2) else 0).eval
        (inner ℝ x y' / (‖x‖ * ‖y'‖)) * ‖y'‖ ^ ℓ := by
  funext y'
  split_ifs <;> simp

/-- `Δₓ` of `C_k^λ(w)|x|^ℓ|y'|^ℓ`, for all `y'` near `y`. -/
private theorem laplacian_x_eventually (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun y' => Δ (fun x' : E => (gegenbauerPolynomial μ k).eval
        (inner ℝ x' y' / (‖x'‖ * ‖y'‖)) * ‖x'‖ ^ ℓ * ‖y'‖ ^ ℓ) x) =ᶠ[𝓝 y]
      fun y' => ‖x‖ ^ ((ℓ : ℤ) - 2) * (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
          ((if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ ℓ) +
        ((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
          ((gegenbauerPolynomial μ k).eval (inner ℝ x y' / (‖x‖ * ‖y'‖)) * ‖y'‖ ^ ℓ)) := by
  filter_upwards [isOpen_ne.mem_nhds hy] with y' hy'
  have e : (fun x' : E => (gegenbauerPolynomial μ k).eval
      (inner ℝ x' y' / (‖x'‖ * ‖y'‖)) * ‖x'‖ ^ ℓ * ‖y'‖ ^ ℓ) =
      ‖y'‖ ^ ℓ • fun x' : E => (gegenbauerPolynomial μ k).eval
        (inner ℝ x' y' / (‖x'‖ * ‖y'‖)) * ‖x'‖ ^ ℓ := by
    funext x'
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, laplacian_smul _ (contDiffAt_eval_inner_div_mul_norm_pow _ ℓ y' hx), smul_eq_mul,
    laplacian_gegenbauer_mul_norm_pow μ k ℓ hx hy']
  ring

/-- **[ADW21, Proposition A.1, p. 23, first line]**, corrected: for `x ≠ 0`, `y ≠ 0`, `ℓ ∈ ℕ`,
with `C_m = 0` for `m < 0`,
`Δ_yΔₓ[C_k^λ(w)|x|^ℓ|y|^ℓ] = |x|^{ℓ−2}{2λ(2λ + 2 − N)Δ_y[C_{k−2}^{λ+1}(w)|y|^ℓ]
+ (ℓ − k)(N + k + ℓ − 2)Δ_y[C_k^λ(w)|y|^ℓ]}`; the source repeats the factor `|x|^{ℓ−2}` in the
second term (`not_forall_laplacianXY_gegenbauer_mul_norm_pow_printed`). -/
theorem laplacianXY_gegenbauer_mul_norm_pow (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ ℓ * ‖y‖ ^ ℓ) x y =
      ‖x‖ ^ ((ℓ : ℤ) - 2) * (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
          Δ (fun y' : E => (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ ℓ) y +
        ((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
          Δ (fun y' : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y' / (‖x‖ * ‖y'‖)) *
            ‖y'‖ ^ ℓ) y) := by
  rw [laplacianXY, (laplacian_congr_nhds (laplacian_x_eventually μ k ℓ hx hy)).self_of_nhds]
  have h₁ := contDiffAt_right (if 2 ≤ k then gegenbauerPolynomial (μ + 1) (k - 2) else 0) ℓ x hy
  rw [← fun_lowered] at h₁
  exact laplacian_const_mul_add _ _ _ h₁ (contDiffAt_right _ ℓ x hy)

/-- **[ADW21, Proposition A.1, p. 23, second line]**: for `x ≠ 0`, `y ≠ 0`, `ℓ ∈ ℕ`, with
`C_m = 0` for `m < 0`, `Δ_yΔₓ[C_k^λ(w)|x|^ℓ|y|^ℓ] = (|x||y|)^{ℓ−2}{(ℓ − k)(N + k + ℓ − 2)
[2λ(2λ + 2 − N)C_{k−2}^{λ+1}(w) + (ℓ − k)(N + k + ℓ − 2)C_k^λ(w)]
+ 2λ(2λ + 2 − N)[(2λ + 2)(2λ + 4 − N)C_{k−4}^{λ+2}(w)
+ (ℓ − k + 2)(N + k + ℓ − 4)C_{k−2}^{λ+1}(w)]}`. -/
theorem laplacianXY_gegenbauer_mul_norm_pow_eq (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ ℓ * ‖y‖ ^ ℓ) x y =
      (‖x‖ * ‖y‖) ^ ((ℓ : ℤ) - 2) * (((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
          (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
            (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
            ((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
              (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) +
        2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
          ((2 * μ + 2) * (2 * μ + 4 - Module.finrank ℝ E) *
            (if 4 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 4)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
            ((ℓ : ℝ) - k + 2) * (Module.finrank ℝ E + k + ℓ - 4) *
              (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
                (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) := by
  rw [laplacianXY_gegenbauer_mul_norm_pow μ k ℓ hx hy,
    laplacian_gegenbauer_lowered_mul_norm_pow_right μ k ℓ hx hy,
    laplacian_gegenbauer_mul_norm_pow_right μ k ℓ hx hy, mul_zpow]
  ring

/-- **The misprint in [ADW21, Proposition A.1, p. 23, first line]**: with the factor `|x|^{ℓ−2}`
repeated in the second term the line fails on `ℝ²` at `x = 2e₀`, `y = e₀`, `λ = 1`, `k = 0`,
`ℓ = 1` (the two sides are `1/2` and `1/4`). -/
theorem not_forall_laplacianXY_gegenbauer_mul_norm_pow_printed :
    ¬ ∀ (μ : ℝ) (k ℓ : ℕ) (x y : EuclideanSpace ℝ (Fin 2)), x ≠ 0 → y ≠ 0 →
      laplacianXY (fun x y : EuclideanSpace ℝ (Fin 2) =>
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ℓ * ‖y‖ ^ ℓ) x y =
        ‖x‖ ^ ((ℓ : ℤ) - 2) *
          (2 * μ * (2 * μ + 2 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) *
            Δ (fun y' : EuclideanSpace ℝ (Fin 2) =>
              (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
                (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ ℓ) y +
          ((ℓ : ℝ) - k) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + k + ℓ - 2) *
            ‖x‖ ^ ((ℓ : ℤ) - 2) *
            Δ (fun y' : EuclideanSpace ℝ (Fin 2) =>
              (gegenbauerPolynomial μ k).eval (inner ℝ x y' / (‖x‖ * ‖y'‖)) * ‖y'‖ ^ ℓ) y) := by
  intro h
  have hne : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 0
  have he : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hne]; exact one_ne_zero)
  have h2e : (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 :=
    smul_ne_zero two_ne_zero he
  have h1 := h 1 0 1 _ _ h2e he
  rw [laplacianXY_gegenbauer_mul_norm_pow 1 0 1 h2e he,
    laplacian_gegenbauer_lowered_mul_norm_pow_right 1 0 1 h2e he,
    laplacian_gegenbauer_mul_norm_pow_right 1 0 1 h2e he, norm_smul, hne] at h1
  norm_num at h1

/-- **[ADW21, Appendix A, p. 22, the double Laplacian for `ℓ = k`]**: for `x ≠ 0`, `y ≠ 0`, with
`C_m = 0` for `m < 0`,
`Δ_yΔₓ[C_k^λ(w)|x|^k|y|^k] = Δ_y[2λ(2λ + 2 − N)C_{k−2}^{λ+1}(w)|x|^{k−2}|y|^k]
= 2λ(2λ + 2 − N)|x|^{k−2}Δ_y[C_{k−2}^{λ+1}(w)|y|^k]
= 2λ(2λ + 2 − N)(|x||y|)^{k−2}[2(N + 2k − 4)C_{k−2}^{λ+1}(w)
+ (2λ + 2)(2λ + 4 − N)C_{k−4}^{λ+2}(w)]
= (|x||y|)^{k−2}{2λ(2λ + 2 − N)2(N + 2k − 4)C_{k−2}^{λ+1}(w)
+ 2λ(2λ + 2)(2λ + 2 − N)(2λ + 4 − N)C_{k−4}^{λ+2}(w)}`. -/
theorem laplacianXY_gegenbauer_mul_norm_pow_self (μ : ℝ) (k : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    (laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      Δ (fun y' : E => 2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
        (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
          (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖x‖ ^ ((k : ℤ) - 2) * ‖y'‖ ^ k) y) ∧
    (laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * ‖x‖ ^ ((k : ℤ) - 2) *
        Δ (fun y' : E => (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
          (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ k) y) ∧
    (laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * (‖x‖ * ‖y‖) ^ ((k : ℤ) - 2) *
        (2 * (Module.finrank ℝ E + 2 * k - 4) *
            (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
          (2 * μ + 2) * (2 * μ + 4 - Module.finrank ℝ E) *
            (if 4 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 4)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) ∧
    (laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      (‖x‖ * ‖y‖) ^ ((k : ℤ) - 2) *
        (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * 2 * (Module.finrank ℝ E + 2 * k - 4) *
            (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
          2 * μ * (2 * μ + 2) * (2 * μ + 2 - Module.finrank ℝ E) *
            (2 * μ + 4 - Module.finrank ℝ E) *
            (if 4 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 4)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) := by
  have h2 : laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval
      (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ k * ‖y‖ ^ k) x y =
      2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * ‖x‖ ^ ((k : ℤ) - 2) *
        Δ (fun y' : E => (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
          (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ k) y := by
    rw [laplacianXY_gegenbauer_mul_norm_pow μ k k hx hy]
    ring
  have h4 := laplacianXY_gegenbauer_mul_norm_pow_eq μ k k hx hy
  refine ⟨?_, h2, ?_, ?_⟩
  · have h₁ := contDiffAt_right (if 2 ≤ k then gegenbauerPolynomial (μ + 1) (k - 2) else 0) k x hy
    rw [← fun_lowered] at h₁
    have e : (fun y' : E => 2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
        (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
          (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖x‖ ^ ((k : ℤ) - 2) * ‖y'‖ ^ k) =
        (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * ‖x‖ ^ ((k : ℤ) - 2)) •
          fun y' : E => (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ k := by
      funext y'
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h2, e, laplacian_smul _ h₁, smul_eq_mul]
  · rw [h4]
    ring
  · rw [h4]
    ring

/-- **[ADW21, Appendix A, p. 23, the case `N = 6`, `λ = 1`, `ℓ = k`]**: for `x ≠ 0`, `y ≠ 0`,
with `C_m = 0` for `m < 0`, `Δ_{6,y}Δ_{6,x}[C_k^1(w)|x|^k|y|^k]
= (|x||y|)^{k−2}{2(2 + 2 − 6)2(6 + 2k − 4)C_{k−2}^{1+1}(w)
+ 2(2 + 2)(2 + 2 − 6)(2 + 4 − 6)C_{k−4}^{1+2}(w)} = −16(1 + k)C_{k−2}^2(w)(|x||y|)^{k−2}`. -/
theorem laplacianXY_gegenbauer_one_mul_norm_pow_self_of_finrank_eq_six
    (hN : Module.finrank ℝ E = 6) (k : ℕ) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (laplacianXY (fun x y : E => (gegenbauerPolynomial 1 k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      (‖x‖ * ‖y‖) ^ ((k : ℤ) - 2) *
        (2 * (2 + 2 - 6) * 2 * (6 + 2 * k - 4) *
            (if 2 ≤ k then (gegenbauerPolynomial (1 + 1) (k - 2)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
          2 * (2 + 2) * (2 + 2 - 6) * (2 + 4 - 6) *
            (if 4 ≤ k then (gegenbauerPolynomial (1 + 2) (k - 4)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) ∧
    (laplacianXY (fun x y : E => (gegenbauerPolynomial 1 k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      -16 * (1 + k) *
        (if 2 ≤ k then (gegenbauerPolynomial 2 (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * (‖x‖ * ‖y‖) ^ ((k : ℤ) - 2)) := by
  have h := (laplacianXY_gegenbauer_mul_norm_pow_self 1 k hx hy).2.2.2
  rw [hN] at h
  refine ⟨?_, ?_⟩
  · rw [h]
    push_cast
    ring
  · rw [h, show (1 : ℝ) + 1 = 2 by norm_num]
    push_cast
    ring

end ClassicalAnalysis

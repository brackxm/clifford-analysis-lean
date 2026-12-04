/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Mehler's kernel at a complex parameter

For `w ∈ ℂ` with `|w| ≤ 1`, `w² ≠ 1`, and a finite-dimensional real inner product space `V` of
dimension `d`, **Mehler's kernel**

`K_w(y, x) = (π(1 − w²))^{−d/2} exp((2⟨x, y⟩w − (|x|² + |y|²)w²)/(1 − w²) − (|x|² + |y|²)/2)`

(`complexMehlerKernel`) is the kernel of `w^𝓗`, `𝓗 = ½(−Δ + |x|² − d)`: at `w = e^{−iα}` the
fractional Fourier transform, at `w = −i` the Fourier transform `(2π)^{−d/2} e^{−i⟨x, y⟩}`, for
`0 < w < 1` the oscillator semigroup. Here, the analysis behind it:

* `mehlerA`, `mehlerB`, `complexMehlerKernel_eq` — the exponent is `−A(|x|² + |y|²) + B⟨x, y⟩`,
  `A = (1 + w²)/(2(1 − w²))`, `B = 2w/(1 − w²)`; `one_sub_two_mul_mehlerA`, `mehlerB_eq` —
  `1 − 2A = −w²(1 + 2A)`, `B = w(1 + 2A)`, the identities behind every intertwining relation;
* `re_neg_mehlerA_mul_add_mehlerB_mul_le`, `norm_complexMehlerKernel_le` — **the bound**
  `|K_w(y, x)| ≤ |c_w| e^{−δ(|x|² + |y|²)}`, `δ = (1 − |w|²)(1 + |w|² − 2|Re w|)/(2|1 − w²|²) ≥ 0`,
  positive for `|w| < 1` (`mehlerDelta_pos`), so `K_w` is bounded on the closed disc minus `±1`;
* `conj_complexMehlerKernel`, `complexMehlerKernel_comm` — `K̄_w = K_{w̄}`, `K_w(y, x) = K_w(x, y)`;
* `integral_complexMehlerKernel_mul_gaussian` — **the Gaussian is invariant**,
  `∫ K_w(y, x) e^{−|x|²/2} dx = e^{−|y|²/2}`, from the complex Gaussian integral;
* `hasLineDerivAt_complexMehlerKernel`, `integral_complexMehlerKernel_smul_lineDeriv` —
  `∂_v K = (−2A⟨x, v⟩ + B⟨y, v⟩) K` and **integration by parts against `K_w`**,
  `∫ K f′ = 2A ∫ K ⟨x, v⟩ f − B⟨y, v⟩ ∫ K f`;
* `two_rpow_mul_mehlerConst` — `2^{−d/2} (π(1 − w²))^{−d/2} = ((2π)^{−1/2} (1 − w²)^{−1/2})^d`;
* `complexMehlerKernel_neg_I` — at `w = −i` the Fourier kernel `(2π)^{−d/2} e^{−i⟨x, y⟩}`;
* `prod_complexMehlerKernel` — **the tensor product** `K_w(y₁, x₁) ⋯ K_w(yₘ, xₘ) = K_w(y, x)` of the
  one-dimensional kernels on `ℝᵐ`.

Classical (Mehler 1866; for `|w| = 1` the kernel of the fractional Fourier transform, Namias 1980,
McBride–Kerr 1987). Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Filter Topology
open scoped RealInnerProductSpace ComplexConjugate

namespace ClassicalAnalysis

/-- `A = (1 + w²)/(2(1 − w²))`. -/
def mehlerA (w : ℂ) : ℂ := (1 + w ^ 2) / (2 * (1 - w ^ 2))

/-- `B = 2w/(1 − w²)`. -/
def mehlerB (w : ℂ) : ℂ := 2 * w / (1 - w ^ 2)

/-- `δ = (1 − |w|²)(1 + |w|² − 2|Re w|)/(2|1 − w²|²)`. -/
def mehlerDelta (w : ℂ) : ℝ :=
  (1 - Complex.normSq w) * (1 + Complex.normSq w - 2 * |w.re|) / (2 * Complex.normSq (1 - w ^ 2))

theorem one_add_two_mul_mehlerA {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) :
    1 + 2 * mehlerA w = 2 / (1 - w ^ 2) := by
  unfold mehlerA; field_simp; ring

theorem one_add_two_mul_mehlerA_ne_zero {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) : 1 + 2 * mehlerA w ≠ 0 := by
  rw [one_add_two_mul_mehlerA hw]; exact div_ne_zero two_ne_zero hw

/-- `1 − 2A = −w²(1 + 2A)`. -/
theorem one_sub_two_mul_mehlerA {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) :
    1 - 2 * mehlerA w = -(w ^ 2 * (1 + 2 * mehlerA w)) := by
  unfold mehlerA; field_simp; ring

/-- `B = w(1 + 2A)`. -/
theorem mehlerB_eq {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) : mehlerB w = w * (1 + 2 * mehlerA w) := by
  unfold mehlerA mehlerB; field_simp; ring

theorem mehlerA_re (w : ℂ) :
    (mehlerA w).re = (1 - Complex.normSq w ^ 2) / (2 * Complex.normSq (1 - w ^ 2)) := by
  rcases eq_or_ne (Complex.normSq (1 - w ^ 2)) 0 with h | h
  · rw [mehlerA, h, mul_zero, div_zero, Complex.normSq_eq_zero.1 h, mul_zero, div_zero,
      Complex.zero_re]
  rw [mehlerA, show (1 + w ^ 2) / (2 * (1 - w ^ 2)) = ((1 + w ^ 2) / (1 - w ^ 2)) / 2 by rw [mul_comm, ← div_div],
    Complex.div_ofNat_re, Complex.div_re]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sq] at h ⊢
  field_simp
  ring

theorem mehlerB_re (w : ℂ) :
    (mehlerB w).re = 2 * w.re * (1 - Complex.normSq w) / Complex.normSq (1 - w ^ 2) := by
  rcases eq_or_ne (Complex.normSq (1 - w ^ 2)) 0 with h | h
  · rw [mehlerB, h, div_zero, Complex.normSq_eq_zero.1 h, div_zero, Complex.zero_re]
  rw [mehlerB, Complex.div_re]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sq, Complex.re_ofNat,
    Complex.im_ofNat] at h ⊢
  field_simp
  ring

theorem mehlerDelta_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ mehlerDelta w := by
  have hn : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have ha : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h2 : 2 * |w.re| ≤ 1 + Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  unfold mehlerDelta
  apply div_nonneg (mul_nonneg (by linarith) (by linarith))
  have := Complex.normSq_nonneg (1 - w ^ 2); positivity

theorem mehlerDelta_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < mehlerDelta w := by
  have hn : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have ha : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h2 : 2 * |w.re| < 1 + Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hne : 1 - w ^ 2 ≠ 0 := by
    intro h
    have : ‖w ^ 2‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_pow] at this; nlinarith [norm_nonneg w]
  unfold mehlerDelta
  apply div_pos (mul_pos (by linarith) (by linarith))
  have := Complex.normSq_pos.2 hne; positivity

/-- The real part of `−A S + B P` for `|P| ≤ S/2`, `|w| ≤ 1`. -/
theorem re_neg_mehlerA_mul_add_mehlerB_mul_le {w : ℂ} (hw : ‖w‖ ≤ 1) {S P : ℝ}
    (hSP : 2 * |P| ≤ S) :
    (-(mehlerA w * S) + mehlerB w * P).re ≤ -(mehlerDelta w * S) := by
  have hn : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  simp only [Complex.add_re, Complex.neg_re, Complex.re_mul_ofReal, mehlerA_re, mehlerB_re]
  unfold mehlerDelta
  have hD := Complex.normSq_nonneg (1 - w ^ 2)
  rcases hD.eq_or_lt with hD0 | hD0
  · rw [← hD0]; simp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← neg_div, ← neg_div,
    div_add_div _ _ (by positivity) hD0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ 1 - Complex.normSq w := by linarith
  have hP : w.re * P ≤ |w.re| * (S / 2) := by
    calc w.re * P ≤ |w.re * P| := le_abs_self _
      _ = |w.re| * |P| := abs_mul _ _
      _ ≤ |w.re| * (S / 2) := by gcongr; linarith
  have hS : 0 ≤ S := by have := abs_nonneg P; linarith
  have key : -((1 - Complex.normSq w ^ 2) * S) * Complex.normSq (1 - w ^ 2) +
      2 * Complex.normSq (1 - w ^ 2) * (2 * w.re * (1 - Complex.normSq w) * P) ≤
      -((1 - Complex.normSq w) * (1 + Complex.normSq w - 2 * |w.re|) * S) * Complex.normSq (1 - w ^ 2) := by
    have := mul_le_mul_of_nonneg_left hP (mul_nonneg h1 hD)
    nlinarith
  nlinarith [key, hD0]


theorem one_sub_sq_ne_zero_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ^ 2 ≠ 0 := by
  intro h
  have : ‖w ^ 2‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_pow] at this; nlinarith [norm_nonneg w]

/-- For `|w| ≤ 1`, `w² ≠ 1`: `Re(1 − w²) > 0`. -/
theorem re_one_sub_sq_pos {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) : 0 < (1 - w ^ 2).re := by
  have h1 : (w ^ 2).re ≤ 1 := (Complex.re_le_norm _).trans (by rw [norm_pow]; nlinarith [norm_nonneg w])
  rcases h1.lt_or_eq with h | h
  · simp only [Complex.sub_re, Complex.one_re]; linarith
  · exfalso; apply hw2
    have hn : ‖w ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
    have him : (w ^ 2).im = 0 := by
      nlinarith [Complex.normSq_eq_norm_sq (w ^ 2), Complex.normSq_apply (w ^ 2), sq_nonneg (w ^ 2).im,
        norm_nonneg (w ^ 2)]
    exact Complex.ext (by simp [h]) (by simp [him])

theorem one_sub_sq_ne_zero {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) : 1 - w ^ 2 ≠ 0 :=
  fun h => (re_one_sub_sq_pos hw hw2).ne' (by rw [h, Complex.zero_re])

theorem one_sub_sq_mem_slitPlane {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) :
    1 - w ^ 2 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (re_one_sub_sq_pos hw hw2))


section Kernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- `(π(1 − w²))^{−d/2}`, `d = dim V`. -/
def mehlerConst (w : ℂ) : ℂ :=
  ((Real.pi : ℂ) * (1 - w ^ 2)) ^ (-(finrank ℝ V : ℂ) / 2)

variable (V) in
/-- **Mehler's kernel** at a complex parameter `w`:
`K_w(y, x) = (π(1 − w²))^{−d/2} exp((2⟨x, y⟩w − (|x|² + |y|²)w²)/(1 − w²) − (|x|² + |y|²)/2)`. -/
def complexMehlerKernel (w : ℂ) (y x : V) : ℂ :=
  mehlerConst V w * Complex.exp ((2 * (⟪x, y⟫ : ℂ) * w - ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) * w ^ 2) /
    (1 - w ^ 2) - ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) / 2)

theorem mehler_exponent_eq {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) (S P : ℂ) :
    (2 * P * w - S * w ^ 2) / (1 - w ^ 2) - S / 2 = -(mehlerA w * S) + mehlerB w * P := by
  unfold mehlerA mehlerB
  field_simp
  ring

theorem complexMehlerKernel_eq {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) (y x : V) :
    complexMehlerKernel V w y x = mehlerConst V w *
      Complex.exp (-(mehlerA w * ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ)) + mehlerB w * (⟪x, y⟫ : ℂ)) := by
  rw [complexMehlerKernel, mehler_exponent_eq hw]

theorem complexMehlerKernel_comm (w : ℂ) (y x : V) :
    complexMehlerKernel V w y x = complexMehlerKernel V w x y := by
  simp only [complexMehlerKernel, real_inner_comm x y, add_comm (‖x‖ ^ 2)]

/-- **The bound** `|K_w(y, x)| ≤ |c_w| e^{−δ(|x|² + |y|²)}` for `|w| ≤ 1`, `w² ≠ 1`. -/
theorem norm_complexMehlerKernel_le {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) (y x : V) :
    ‖complexMehlerKernel V w y x‖ ≤
      ‖mehlerConst V w‖ * Real.exp (-(mehlerDelta w * (‖x‖ ^ 2 + ‖y‖ ^ 2))) := by
  rw [complexMehlerKernel_eq (one_sub_sq_ne_zero hw hw2), norm_mul, Complex.norm_exp]
  gcongr
  apply re_neg_mehlerA_mul_add_mehlerB_mul_le hw
  have h1 := abs_real_inner_le_norm x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem norm_complexMehlerKernel_le_const {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) (y x : V) :
    ‖complexMehlerKernel V w y x‖ ≤ ‖mehlerConst V w‖ := by
  refine (norm_complexMehlerKernel_le hw hw2 y x).trans ?_
  have := mehlerDelta_nonneg hw
  have : 0 ≤ mehlerDelta w * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by positivity
  calc ‖mehlerConst V w‖ * Real.exp (-(mehlerDelta w * (‖x‖ ^ 2 + ‖y‖ ^ 2)))
      ≤ ‖mehlerConst V w‖ * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
    _ = _ := mul_one _

@[fun_prop]
theorem continuous_complexMehlerKernel (w : ℂ) :
    Continuous fun p : V × V => complexMehlerKernel V w p.1 p.2 := by
  have h1 : Continuous fun p : V × V => ((⟪p.2, p.1⟫ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst)
  have h2 : Continuous fun p : V × V => ((‖p.2‖ ^ 2 + ‖p.1‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_snd.norm.pow 2).add (continuous_fst.norm.pow 2))
  exact continuous_const.mul (Complex.continuous_exp.comp
    ((((continuous_const.mul h1).mul continuous_const).sub (h2.mul continuous_const)).div_const _
      |>.sub (h2.div_const _)))


theorem mehlerConst_ne_zero {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) : mehlerConst V w ≠ 0 := by
  rw [mehlerConst, Ne, Complex.cpow_eq_zero_iff]
  exact fun h => mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hw h.1

theorem conj_complexMehlerKernel {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) (y x : V) :
    conj (complexMehlerKernel V w y x) = complexMehlerKernel V (conj w) y x := by
  have hs : (Real.pi : ℂ) * (1 - w ^ 2) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    rw [Complex.re_ofReal_mul]; exact mul_pos Real.pi_pos (re_one_sub_sq_pos hw hw2)
  have hc : conj (mehlerConst V w) = mehlerConst V (conj w) := by
    have hn : conj (-(finrank ℝ V : ℂ) / 2) = -(finrank ℝ V : ℂ) / 2 := by
      rw [map_div₀, map_neg, map_natCast, map_ofNat]
    have h := Complex.conj_cpow ((Real.pi : ℂ) * (1 - w ^ 2)) (-(finrank ℝ V : ℂ) / 2)
      (Complex.slitPlane_arg_ne_pi hs)
    rw [hn] at h
    rw [mehlerConst, mehlerConst]
    refine h.symm.trans ?_
    congr 1
    rw [map_mul, Complex.conj_ofReal, map_sub, map_one, map_pow]
  unfold complexMehlerKernel
  rw [map_mul, hc, ← Complex.exp_conj]
  congr 2
  rw [map_sub, map_div₀, map_sub, map_mul, map_mul, map_mul, map_pow, map_sub, map_one, map_pow,
    map_div₀, Complex.conj_ofReal, Complex.conj_ofReal, map_ofNat]

theorem continuous_complexMehlerKernel_right (w : ℂ) (y : V) :
    Continuous fun x : V => complexMehlerKernel V w y x := by
  have h1 : Continuous fun x : V => ((⟪x, y⟫ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
  have h2 : Continuous fun x : V => ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_id.norm.pow 2).add continuous_const)
  exact continuous_const.mul (Complex.continuous_exp.comp
    ((((continuous_const.mul h1).mul continuous_const).sub (h2.mul continuous_const)).div_const _
      |>.sub (h2.div_const _)))

theorem integrable_complexMehlerKernel_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1)
    (y : V) {f : V → E} (hf : Integrable f μ) :
    Integrable (fun x => complexMehlerKernel V w y x • f x) μ := by
  have hK := continuous_complexMehlerKernel_right (V := V) w y
  exact hf.bdd_smul (φ := fun x => complexMehlerKernel V w y x) (‖mehlerConst V w‖)
    hK.aestronglyMeasurable (Eventually.of_forall fun x => norm_complexMehlerKernel_le_const hw hw2 y x)

/-- `|x + t v|² = |x|² + 2t⟨x, v⟩ + t²|v|²`. -/
theorem norm_add_smul_sq (x v : V) (t : ℝ) :
    ‖x + t • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The line derivative of `x ↦ K_w(y, x)`: `∂_v K = (−2A⟨x, v⟩ + B⟨y, v⟩) K`. -/
theorem hasLineDerivAt_complexMehlerKernel {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) (y x v : V) :
    HasLineDerivAt ℝ (fun x => complexMehlerKernel V w y x)
      ((-(2 * mehlerA w * (⟪x, v⟫ : ℂ)) + mehlerB w * (⟪y, v⟫ : ℂ)) * complexMehlerKernel V w y x) x v := by
  unfold HasLineDerivAt
  set α : ℂ := -(2 * mehlerA w * (⟪x, v⟫ : ℂ)) + mehlerB w * (⟪y, v⟫ : ℂ)
  set Φ : ℂ := -(mehlerA w * ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ)) + mehlerB w * (⟪x, y⟫ : ℂ)
  have hfun : (fun t : ℝ => complexMehlerKernel V w y (x + t • v)) =
      fun t : ℝ => mehlerConst V w * Complex.exp (Φ + (t : ℂ) * α + (t : ℂ) ^ 2 * (-(mehlerA w * ‖v‖ ^ 2))) := by
    funext t
    rw [complexMehlerKernel_eq hw, norm_add_smul_sq, inner_add_left, inner_smul_left]
    congr 2
    simp only [Φ, α, RCLike.conj_to_real, real_inner_comm y v]
    push_cast
    ring
  rw [hfun]
  have h0 : complexMehlerKernel V w y x = mehlerConst V w * Complex.exp Φ := complexMehlerKernel_eq hw y x
  rw [h0]
  have hd : HasDerivAt (fun t : ℝ => Φ + (t : ℂ) * α + (t : ℂ) ^ 2 * (-(mehlerA w * ‖v‖ ^ 2))) α 0 := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have := ((ht.mul_const α).const_add Φ).add ((ht.pow 2).mul_const (-(mehlerA w * ‖v‖ ^ 2)))
    convert this using 1
    simp
  have := (hd.cexp).const_mul (mehlerConst V w)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at this
  convert this using 1
  ring

section Integral

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **The Gaussian is invariant**: `∫ K_w(y, x) e^{−|x|²/2} dx = e^{−|y|²/2}` for `|w| ≤ 1`,
`w² ≠ 1`. -/
theorem integral_complexMehlerKernel_mul_gaussian {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) (y : V) :
    ∫ x, complexMehlerKernel V w y x * (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) = (Real.exp (-(‖y‖ ^ 2) / 2) : ℂ) := by
  have hne := one_sub_sq_ne_zero hw hw2
  obtain ⟨b, hbdef⟩ : ∃ b : ℂ, b = 1 / (1 - w ^ 2) := ⟨_, rfl⟩
  have hb : 0 < b.re := by
    rw [hbdef, one_div, Complex.inv_re]
    exact div_pos (re_one_sub_sq_pos hw hw2) (Complex.normSq_pos.2 hne)
  have hint : ∀ x : V, complexMehlerKernel V w y x * (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) =
      (mehlerConst V w * Complex.exp (-(mehlerA w * ‖y‖ ^ 2))) *
        Complex.exp (-b * ‖x‖ ^ 2 + mehlerB w * ⟪y, x⟫) := by
    intro x
    rw [complexMehlerKernel_eq hne, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, mul_assoc,
      ← Complex.exp_add, real_inner_comm]
    congr 2
    simp only [hbdef, mehlerA]
    push_cast
    field_simp
    ring
  simp_rw [hint]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb]
  have hπ : (Real.pi : ℂ) / b = (Real.pi : ℂ) * (1 - w ^ 2) := by rw [hbdef]; field_simp
  rw [hπ, mehlerConst, mul_comm (((Real.pi : ℂ) * (1 - w ^ 2)) ^ _), mul_assoc, ← mul_assoc _ (_ ^ _),
    neg_div, Complex.cpow_neg]
  have hz : ((Real.pi : ℂ) * (1 - w ^ 2)) ^ ((finrank ℝ V : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hne h.1
  rw [mul_assoc, ← mul_assoc (_ ^ _)⁻¹, inv_mul_cancel₀ hz, one_mul, ← Complex.exp_add,
    Complex.ofReal_exp]
  congr 1
  rw [hbdef]
  simp only [mehlerA, mehlerB]
  push_cast
  field_simp
  ring


/-- **Integration by parts against Mehler's kernel**: for `f` with line derivative `f'` along `v`,
`∫ K_w(y, x) f'(x) dx = 2A ∫ K_w(y, x) ⟨x, v⟩ f(x) dx − B⟨y, v⟩ ∫ K_w(y, x) f(x) dx`. -/
theorem integral_complexMehlerKernel_smul_lineDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) {f f' : V → E} {v : V}
    (hf : ∀ x, HasLineDerivAt ℝ f (f' x) x v) (hfi : Integrable f) (hf'i : Integrable f')
    (hxf : Integrable fun x => (⟪x, v⟫ : ℂ) • f x) (y : V) :
    ∫ x, complexMehlerKernel V w y x • f' x =
      (2 * mehlerA w) • (∫ x, complexMehlerKernel V w y x • ((⟪x, v⟫ : ℂ) • f x)) -
        (mehlerB w * (⟪y, v⟫ : ℂ)) • ∫ x, complexMehlerKernel V w y x • f x := by
  have hne := one_sub_sq_ne_zero hw hw2
  have i1 := integrable_complexMehlerKernel_smul hw hw2 y hfi
  have i2 := integrable_complexMehlerKernel_smul hw hw2 y hf'i
  have i3 := integrable_complexMehlerKernel_smul hw hw2 y hxf
  have hK' : ∀ x, ((-(2 * mehlerA w * (⟪x, v⟫ : ℂ)) + mehlerB w * (⟪y, v⟫ : ℂ)) *
      complexMehlerKernel V w y x) • f x = -(2 * mehlerA w) • (complexMehlerKernel V w y x •
        ((⟪x, v⟫ : ℂ) • f x)) + (mehlerB w * (⟪y, v⟫ : ℂ)) • (complexMehlerKernel V w y x • f x) := by
    intro x
    simp only [smul_smul, ← add_smul]
    congr 1; ring
  have i4 : Integrable fun x => ((-(2 * mehlerA w * (⟪x, v⟫ : ℂ)) + mehlerB w * (⟪y, v⟫ : ℂ)) *
      complexMehlerKernel V w y x) • f x := by
    simp_rw [hK']; exact (i3.smul _).add (i1.smul _)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ (E := E)) (μ := volume) i4 i2 i1
    (fun x _ => hasLineDerivAt_complexMehlerKernel hne y x v) (fun x _ => hf x)
  simp only [ContinuousLinearMap.lsmul_apply] at h
  rw [h]
  simp_rw [hK']
  have j3 : Integrable fun x => -(2 * mehlerA w) • (complexMehlerKernel V w y x • ((⟪x, v⟫ : ℂ) • f x)) :=
    i3.smul _
  have j1 : Integrable fun x => (mehlerB w * (⟪y, v⟫ : ℂ)) • (complexMehlerKernel V w y x • f x) :=
    i1.smul _
  rw [integral_add j3 j1, integral_smul, integral_smul, neg_add, neg_smul, neg_neg, ← sub_eq_add_neg]

end Integral

end Kernel

/-- `(π z)^s = π^s z^s` for `z ≠ 0`. -/
theorem cpow_pi_mul {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((Real.pi : ℂ) * z) ^ s = (Real.pi : ℂ) ^ s * z ^ s := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hz),
    Complex.log_ofReal_mul Real.pi_pos hz, Complex.cpow_def_of_ne_zero hz,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero), ← Complex.exp_add,
    Complex.ofReal_log Real.pi_pos.le]
  ring_nf

/-- **The constant in the source's form**: `2^{−d/2} (π(1 − w²))^{−d/2} = ((2π)^{−1/2} (1 − w²)^{−1/2})^d`. -/
theorem two_rpow_mul_mehlerConst {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : ℂ}
    (hw : 1 - w ^ 2 ≠ 0) :
    (((2 : ℝ) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * mehlerConst V w =
      ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 - w ^ 2) ^ (-(1 / 2 : ℂ))) ^ finrank ℝ V := by
  rw [mehlerConst, cpow_pi_mul hw, mul_pow, ← Complex.cpow_nat_mul,
    show ((finrank ℝ V : ℕ) : ℂ) * (-(1 / 2 : ℂ)) = -(finrank ℝ V : ℂ) / 2 by ring, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.mul_rpow (by norm_num) Real.pi_pos.le, Complex.ofReal_mul,
    Complex.ofReal_cpow Real.pi_pos.le]
  push_cast
  ring_nf


/-- **The tensor product of the one-dimensional kernels**:
`K_w(y₁, x₁) ⋯ K_w(yₘ, xₘ) = K_w(y, x)` on `ℝᵐ`. -/
theorem prod_complexMehlerKernel (m : ℕ) (w : ℂ) (x y : EuclideanSpace ℝ (Fin m)) :
    ∏ j, complexMehlerKernel ℝ w (y j) (x j) = complexMehlerKernel (EuclideanSpace ℝ (Fin m)) w y x := by
  simp only [complexMehlerKernel, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.exp_sum, mehlerConst, Module.finrank_self, finrank_euclideanSpace_fin]
  congr 1
  · rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
  · congr 1
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
    simp only [← Finset.sum_sub_distrib, Finset.sum_div]

/-- **At `w = −i` Mehler's kernel is the Fourier kernel** `(2π)^{−d/2} e^{−i⟨x, y⟩}`. -/
theorem complexMehlerKernel_neg_I {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (y x : V) :
    complexMehlerKernel V (-Complex.I) y x =
      (((2 * Real.pi) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ⟪x, y⟫)) := by
  have h2 : (1 : ℂ) - (-Complex.I) ^ 2 = 2 := by rw [neg_sq, Complex.I_sq]; ring
  rw [complexMehlerKernel, mehlerConst, h2, Complex.ofReal_cpow (by positivity)]
  congr 1
  · push_cast; ring_nf
  · congr 1
    rw [neg_sq, Complex.I_sq]
    ring

/-- **The constant in the source's form** `(π(1 − w²))^{−d/2} = (1/(√π √(1 − w²)))^d`. -/
theorem mehlerConst_eq_inv_pow {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : ℂ}
    (hw : 1 - w ^ 2 ≠ 0) :
    mehlerConst V w = (((Real.sqrt Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ ^ finrank ℝ V := by
  rw [mehlerConst, cpow_pi_mul hw, inv_pow, mul_pow, ← Complex.cpow_nat_mul, ← Complex.ofReal_pow,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Complex.ofReal_cpow Real.pi_pos.le,
    mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg]
  congr 2 <;> push_cast <;> ring

end ClassicalAnalysis

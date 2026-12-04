/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Polynomials of bounded degree against Schwartz functions

The real polynomial functions of degree `< r` on `ℝᵐ = EuclideanSpace ℝ (Fin m)`, as the span
`polyBelow m r` of the coordinate monomials `x_{j₁} ⋯ x_{j_k}`, `k < r`, used for the vanishing
moments of wavelets ([BS00, §3.3]: a transform whose wavelet has vanishing moments up to order
`n − 1` filters out the polynomial behaviour of the signal up to order `n − 1`):

* `polyBelow_mono`, `coord_mul_mem_polyBelow`, `comp_affine_mem_polyBelow` — monotone in `r`,
  multiplication by a coordinate raises the degree by one, invariant under `y ↦ b + a y`;
* `exists_hasLineDerivAt_of_mem_polyBelow` — a line derivative lowers the degree by one;
* `integrable_smul_of_mem_polyBelow` — `q f` is integrable for a Schwartz function `f`;
* `integral_smul_lineDerivOp_eq_neg` — integration by parts, `∫ q ∂_v f = −∫ (∂_v q) f`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv

namespace ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The coordinate monomial `x_{j₁} ⋯ x_{j_k}` of a word `j₁ ⋯ j_k`. -/
def coordMonomial (w : List (Fin m)) (x : E) : ℝ := (w.map fun j => x j).prod

theorem coordMonomial_nil : coordMonomial ([] : List (Fin m)) = fun _ => 1 := rfl

theorem coordMonomial_cons (j : Fin m) (w : List (Fin m)) (x : E) :
    coordMonomial (j :: w) x = x j * coordMonomial w x := rfl

variable (m) in
/-- The polynomial functions of degree `< r`: the span of the coordinate monomials of length `< r`. -/
def polyBelow (r : ℕ) : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ {q | ∃ w : List (Fin m), w.length < r ∧ q = coordMonomial w}

theorem coordMonomial_mem_polyBelow {w : List (Fin m)} {r : ℕ} (hw : w.length < r) :
    coordMonomial w ∈ polyBelow m r :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem polyBelow_mono {r s : ℕ} (h : r ≤ s) : polyBelow m r ≤ polyBelow m s :=
  Submodule.span_mono fun _ ⟨w, hw, hq⟩ => ⟨w, hw.trans_le h, hq⟩

theorem polyBelow_zero : polyBelow m 0 = ⊥ := by
  rw [polyBelow, Submodule.span_eq_bot]
  rintro _ ⟨w, hw, -⟩
  exact absurd hw (Nat.not_lt_zero _)

/-- Multiplication by a coordinate raises the degree by one. -/
theorem coord_mul_mem_polyBelow (j : Fin m) {r : ℕ} {q : E → ℝ} (hq : q ∈ polyBelow m r) :
    (fun x => x j * q x) ∈ polyBelow m (r + 1) := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨w, hw, rfl⟩ := hq
    exact coordMonomial_mem_polyBelow (w := j :: w) (by simp; omega)
  | zero =>
    convert (polyBelow m (r + 1)).zero_mem using 1
    funext x; simp
  | add q₁ q₂ _ _ h₁ h₂ =>
    convert (polyBelow m (r + 1)).add_mem h₁ h₂ using 1
    funext x; simp [mul_add]
  | smul c q _ h =>
    convert (polyBelow m (r + 1)).smul_mem c h using 1
    funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **Invariance under `y ↦ b + a y`**. -/
theorem comp_affine_mem_polyBelow (a : ℝ) (b : E) {r : ℕ} {q : E → ℝ} (hq : q ∈ polyBelow m r) :
    (fun y => q (b + a • y)) ∈ polyBelow m r := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨w, hw, rfl⟩ := hq
    induction w generalizing r with
    | nil => exact coordMonomial_mem_polyBelow hw
    | cons j w ih =>
      have h := ih (r := r - 1) (by simp at hw; omega)
      have h1 := (polyBelow_mono (show r - 1 ≤ r by omega)) ((polyBelow m (r - 1)).smul_mem (b j) h)
      have h2 := (polyBelow m r).smul_mem a
        ((show r - 1 + 1 = r by simp at hw; omega) ▸ coord_mul_mem_polyBelow j h)
      convert (polyBelow m r).add_mem h1 h2 using 1
      funext y
      simp [coordMonomial_cons]
      ring
  | zero => exact (polyBelow m r).zero_mem
  | add q₁ q₂ _ _ h₁ h₂ => exact (polyBelow m r).add_mem h₁ h₂
  | smul c q _ h => exact (polyBelow m r).smul_mem c h

/-- **A line derivative lowers the degree by one.** -/
theorem exists_hasLineDerivAt_of_mem_polyBelow (v : E) {r : ℕ} {q : E → ℝ}
    (hq : q ∈ polyBelow m (r + 1)) :
    ∃ q' ∈ polyBelow m r, ∀ x, HasLineDerivAt ℝ q (q' x) x v := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨w, hw, rfl⟩ := hq
    induction w generalizing r with
    | nil => exact ⟨0, (polyBelow m r).zero_mem, fun x => by
        change HasDerivAt (fun t : ℝ => coordMonomial [] (x + t • v)) 0 0
        simpa [coordMonomial_nil] using hasDerivAt_const (0 : ℝ) (1 : ℝ)⟩
    | cons j w ih =>
      cases r with
      | zero => simp at hw
      | succ r =>
        obtain ⟨q', hq', hd⟩ := ih (r := r) (by simp at hw; omega)
        refine ⟨fun x => v j * coordMonomial w x + x j * q' x,
          (polyBelow m (r + 1)).add_mem ((polyBelow m (r + 1)).smul_mem (v j)
            (coordMonomial_mem_polyBelow (by simp at hw; omega)))
            (coord_mul_mem_polyBelow j hq'), fun x => ?_⟩
        have hc : HasDerivAt (fun t : ℝ => (x + t • v) j) (v j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)
        have h := hc.mul (hd x)
        simp only [zero_smul, add_zero] at h
        change HasDerivAt (fun t : ℝ => coordMonomial (j :: w) (x + t • v)) _ 0
        simp only [coordMonomial_cons]
        convert h using 1
  | zero => exact ⟨0, (polyBelow m r).zero_mem, fun x => by
      change HasDerivAt (fun t : ℝ => (0 : E → ℝ) (x + t • v)) 0 0
      simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
  | add q₁ q₂ _ _ h₁ h₂ =>
    obtain ⟨q₁', hq₁', hd₁⟩ := h₁
    obtain ⟨q₂', hq₂', hd₂⟩ := h₂
    exact ⟨q₁' + q₂', (polyBelow m r).add_mem hq₁' hq₂', fun x => (hd₁ x).add (hd₂ x)⟩
  | smul c q _ h =>
    obtain ⟨q', hq', hd⟩ := h
    exact ⟨c • q', (polyBelow m r).smul_mem c hq', fun x => (hd x).const_smul c⟩

theorem continuous_of_mem_polyBelow {r : ℕ} {q : E → ℝ} (hq : q ∈ polyBelow m r) : Continuous q := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨w, -, rfl⟩ := hq
    induction w with
    | nil => exact continuous_const
    | cons j w ih =>
      change Continuous fun x : E => x j * coordMonomial w x
      exact ((PiLp.continuous_apply 2 _ j)).mul ih
  | zero => exact continuous_const
  | add q₁ q₂ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c q _ h => exact h.const_smul c

theorem pow_le_one_add_pow {t : ℝ} (ht : 0 ≤ t) {k l : ℕ} (hkl : k ≤ l) : t ^ k ≤ 1 + t ^ l := by
  rcases le_total t 1 with h | h
  · have := pow_le_one₀ ht h (n := k); have := pow_nonneg ht l; linarith
  · have := pow_le_pow_right₀ h hkl; linarith

/-- **Polynomial growth**: `|q(x)| ≤ C (1 + |x|ᵏ)`. -/
theorem exists_abs_le_of_mem_polyBelow {r : ℕ} {q : E → ℝ} (hq : q ∈ polyBelow m r) :
    ∃ C k, ∀ x, |q x| ≤ C * (1 + ‖x‖ ^ k) := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨w, -, rfl⟩ := hq
    refine ⟨1, w.length, fun x => ?_⟩
    have : |coordMonomial w x| ≤ ‖x‖ ^ w.length := by
      induction w with
      | nil => simp [coordMonomial_nil]
      | cons j w ih =>
        rw [coordMonomial_cons, abs_mul, List.length_cons, pow_succ']
        exact mul_le_mul (by simpa using PiLp.norm_apply_le x j) ih (abs_nonneg _) (norm_nonneg _)
    have := pow_nonneg (norm_nonneg x) w.length
    linarith
  | zero => exact ⟨0, 0, fun x => by simp⟩
  | add q₁ q₂ _ _ h₁ h₂ =>
    obtain ⟨C₁, k₁, h₁⟩ := h₁
    obtain ⟨C₂, k₂, h₂⟩ := h₂
    refine ⟨2 * (|C₁| + |C₂|), max k₁ k₂, fun x => ?_⟩
    have e₁ := pow_le_one_add_pow (norm_nonneg x) (le_max_left k₁ k₂)
    have e₂ := pow_le_one_add_pow (norm_nonneg x) (le_max_right k₁ k₂)
    have p := pow_nonneg (norm_nonneg x) (max k₁ k₂)
    have a₁ : |q₁ x| ≤ |C₁| * (1 + ‖x‖ ^ k₁) :=
      (h₁ x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have a₂ : |q₂ x| ≤ |C₂| * (1 + ‖x‖ ^ k₂) :=
      (h₂ x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc |(q₁ + q₂) x| ≤ |q₁ x| + |q₂ x| := abs_add_le _ _
      _ ≤ |C₁| * (1 + ‖x‖ ^ k₁) + |C₂| * (1 + ‖x‖ ^ k₂) := add_le_add a₁ a₂
      _ ≤ |C₁| * (2 * (1 + ‖x‖ ^ max k₁ k₂)) + |C₂| * (2 * (1 + ‖x‖ ^ max k₁ k₂)) := by
          gcongr <;> linarith
      _ = _ := by ring
  | smul c q _ h =>
    obtain ⟨C, k, h⟩ := h
    exact ⟨|c| * C, k, fun x => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `q f` is integrable for a polynomial `q` and a Schwartz function `f`. -/
theorem integrable_smul_of_mem_polyBelow {r : ℕ} {q : E → ℝ} (hq : q ∈ polyBelow m r) (f : 𝓢(E, F)) :
    Integrable fun x => q x • f x := by
  obtain ⟨C, k, hC⟩ := exists_abs_le_of_mem_polyBelow hq
  have hi : Integrable fun x => C * (‖f x‖ + ‖x‖ ^ k * ‖f x‖) :=
    ((f.integrable.norm).add (f.integrable_pow_mul volume k)).const_mul C
  refine hi.mono' ((continuous_of_mem_polyBelow hq).aestronglyMeasurable.smul f.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |q x| * ‖f x‖ ≤ C * (1 + ‖x‖ ^ k) * ‖f x‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    _ = _ := by ring

/-- **Integration by parts**: `∫ q ∂_v f = −∫ q' f` for `q` of degree `< r + 1`, `q'` its line
derivative along `v`, and `f` Schwartz. -/
theorem integral_smul_lineDerivOp_eq_neg {r : ℕ} {q q' : E → ℝ} (hq : q ∈ polyBelow m (r + 1))
    (hq' : q' ∈ polyBelow m r) (hd : ∀ x, HasLineDerivAt ℝ q (q' x) x v) (f : 𝓢(E, F)) :
    ∫ x, q x • (∂_{v} f) x = -∫ x, q' x • f x := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := q) (f' := q') (g := f) (g' := fun x => (∂_{v} f) x) (v := v)
    (integrable_smul_of_mem_polyBelow hq' f) (integrable_smul_of_mem_polyBelow hq (∂_{v} f))
    (integrable_smul_of_mem_polyBelow hq f) (fun x _ => hd x)
    (fun x _ => by
      simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact (f.differentiableAt.hasFDerivAt).hasLineDerivAt v)
  simpa using h

end ClassicalAnalysis

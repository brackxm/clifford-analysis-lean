/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HermiteTransform.HermiteTransformGenerating

/-!
# Directional derivatives of the scaled Gaussian

[BDeSS03, §5] (p. 13) rescales `x ↦ x/σ` in the directional derivatives
`(1/k!)⟨u, ∂ₓ⟩ᵏ` of the Gaussian and identifies the result with the generating functions
`F̃_i^{√2σ}` of the filter functions of §3 (`hermiteFilterGeneratingTerm`). The directional
derivative `⟨u, ∂ₓ⟩ f` is mathlib's `lineDeriv ℝ f x u`.

## Main results

* `lineDeriv_const_mul`, `iterate_lineDeriv_const_mul` — `∂_uᵏ(c f) = c ∂_uᵏ f`, for every `f`;
* `lineDeriv_comp_smul`, `iterate_lineDeriv_comp_smul` — `∂_uᵏ[f(c ·)](x) = cᵏ (∂_uᵏ f)(c x)`,
  for every `f`;
* `iterate_lineDeriv_exp_eq_hermiteFilterGeneratingTerm` — **[BDeSS03, §5], p. 13**:
  `(1/i!)⟨u, ∂ₓ⟩^i V^σ(x) = π^{m/2} σ^{m−i}/2^{(i−m)/2} F̃_i^{√2σ}(u; x)` with
  `V^σ(x) = e^{−|x|²/(2σ²)}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real

namespace ClassicalAnalysis

section LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∂_u(c f) = c ∂_u f`, for every `f`. -/
theorem lineDeriv_const_mul (c : ℝ) (f : E → ℝ) (x u : E) :
    lineDeriv ℝ (fun y => c * f y) x u = c * lineDeriv ℝ f x u := by
  unfold lineDeriv
  exact deriv_const_mul_field c

/-- `∂_uᵏ(c f) = c ∂_uᵏ f`, for every `f`. -/
theorem iterate_lineDeriv_const_mul (u : E) (k : ℕ) (c : ℝ) (f : E → ℝ) :
    (fun g y => lineDeriv ℝ g y u)^[k] (fun y => c * f y) =
      fun y => c * (fun g y => lineDeriv ℝ g y u)^[k] f y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext y
    exact lineDeriv_const_mul c _ y u

/-- `∂_u[f(c ·)](x) = c (∂_u f)(c x)`, for every `f`. -/
theorem lineDeriv_comp_smul (c : ℝ) (f : E → ℝ) (x u : E) :
    lineDeriv ℝ (fun y => f (c • y)) x u = c * lineDeriv ℝ f (c • x) u := by
  rw [← smul_eq_mul, ← lineDeriv_smul]
  unfold lineDeriv
  congr 1
  funext t
  simp only [smul_add, smul_comm c t u]

/-- **Scaling**: `∂_uᵏ[f(c ·)](x) = cᵏ (∂_uᵏ f)(c x)`, for every `f`. -/
theorem iterate_lineDeriv_comp_smul (u : E) (k : ℕ) (c : ℝ) (f : E → ℝ) :
    (fun g y => lineDeriv ℝ g y u)^[k] (fun y => f (c • y)) =
      fun x => c ^ k * (fun g y => lineDeriv ℝ g y u)^[k] f (c • x) := by
  induction k with
  | zero => funext x; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    rw [lineDeriv_const_mul, lineDeriv_comp_smul (f := (fun g y => lineDeriv ℝ g y u)^[k] f),
      Function.iterate_succ_apply', pow_succ]
    ring

end LineDeriv

/-- `π^{m/2} σ^{m−i}/2^{(i−m)/2} · (√2σ)ⁱ/i! · (1/(√π √2σ))ᵐ = 1/i!`. -/
theorem pi_rpow_mul_rpow_div_two_rpow_mul {σ : ℝ} (hσ : 0 < σ) (m i : ℕ) :
    π ^ ((m : ℝ) / 2) * σ ^ ((m : ℝ) - i) / 2 ^ (((i : ℝ) - m) / 2) *
        ((√2 * σ) ^ i / i.factorial * (1 / (√π * (√2 * σ))) ^ m) = 1 / i.factorial := by
  have hπ : π ^ ((m : ℝ) / 2) = √π ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    ring_nf
  have h2 : (2 : ℝ) ^ (((i : ℝ) - m) / 2) = √2 ^ i / √2 ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num)]
    ring_nf
  have hs : σ ^ ((m : ℝ) - i) = σ ^ m / σ ^ i := by
    rw [Real.rpow_sub hσ, Real.rpow_natCast, Real.rpow_natCast]
  rw [hπ, h2, hs]
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  have : 0 < √2 := by positivity
  have : (0 : ℝ) < i.factorial := by positivity
  field_simp
  rw [one_div_pow, mul_pow, mul_pow, mul_pow]
  field_simp

/-- **[BDeSS03, §5], p. 13**: `(1/i!)⟨u, ∂ₓ⟩^i V^σ(x) = π^{m/2} σ^{m−i}/2^{(i−m)/2}
F̃_i^{√2σ}(u; x)`, `V^σ(x) = e^{−|x|²/(2σ²)}`, `F̃_i^τ = hermiteFilterGeneratingTerm τ i`. -/
theorem iterate_lineDeriv_exp_eq_hermiteFilterGeneratingTerm {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (i : ℕ) (u x : EuclideanSpace ℝ (Fin m)) :
    1 / i.factorial * (fun g y => lineDeriv ℝ g y u)^[i]
        (fun y : EuclideanSpace ℝ (Fin m) => rexp (-‖y‖ ^ 2 / (2 * σ ^ 2))) x =
      π ^ ((m : ℝ) / 2) * σ ^ ((m : ℝ) - i) / 2 ^ (((i : ℝ) - m) / 2) *
        hermiteFilterGeneratingTerm (√2 * σ) i u x := by
  have hw : (fun y : EuclideanSpace ℝ (Fin m) => hermiteWindowMulti (√2 * σ) y ^ 2) =
      fun y => (1 / (√π * (√2 * σ))) ^ m * rexp (-‖y‖ ^ 2 / (2 * σ ^ 2)) := by
    funext y
    rw [hermiteWindowMulti_eq_norm, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, div_pow, one_pow,
      Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    field_simp
  rw [hermiteFilterGeneratingTerm, hw, iterate_lineDeriv_const_mul, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← pi_rpow_mul_rpow_div_two_rpow_mul hσ m i]
  ring

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveConstantsNegative
public import ClassicalAnalysis.SpecialFunctions.PlaneWaveConstantsNegativeZeros

/-!
# The plane-wave constants as entire functions: the Funk–Hecke constants

[DSS92, III.4.3, (4.17), pp. 344–345]. The source observes that the constants `C_k(α)`, `S_k(α)`
of (4.10) are entire functions of `α`, "which of course also follows directly from the expression
(4.17)". The entire functions `C_j`, `S_j` and their real restrictions (`planeWaveConstRe`,
`planeWaveConstIm`, `planeWaveConstReEntire`, `planeWaveConstImEntire`, with Lemma 4.3.7) are
`ClassicalAnalysis/SpecialFunctions/PlaneWaveConstantsEntire.lean`; here they are identified with
the Funk–Hecke constants. With `σ = σ(S^{n−2})`, the source's `A_{m−1}`,

* `funkHeckeCoefficient_re_cpow_eq_planeWaveConstRe`,
  `funkHeckeCoefficient_im_cpow_eq_planeWaveConstIm` — for real `α > −1` and every `j`,
  `λ_j(Re t^α) = σ C_j(α)` and `λ_j(Im t^α) = σ S_j(α)`: the source's `C_k(α)` is `C_k(α)` here and
  its `S_k(α)` is `S_{k+1}(α)` here (the degree of `ω Pₖ`), so its `S_{k−1}(α)` is `S_k(α)`. At
  `j = 0` the two closed forms on p. 344 are the reflection formula `Γ(s) Γ(1 − s) = π/sin πs`
  (`pi_mul_inv_Gamma_half_one_sub`); the recurrences then carry the agreement to every `j`;
* `eq_planeWaveConstReEntire`, `eq_planeWaveConstImEntire` — `C_j`, `S_j` over `ℂ` are the only
  entire functions equal to `λ_j(g(t^α))/σ` on `α > −1`: they are the source's entire functions,
  and `C_j(−ℓ)`, `S_j(−ℓ)` their values (`exists_differentiable_funkHeckeCoefficient_cpow`,
  [Som88, §2, p. 109]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## Agreement with the Funk–Hecke constants for `α > −1` -/

/-- `λ_0(Re t^β) = σ C_0(β)`, `n ≥ 2`, `β > −1`. -/
theorem funkHeckeCoefficient_zero_re_cpow_eq_planeWaveConstRe (hn : 2 ≤ n) {β : ℝ}
    (hβ : -1 < β) :
    funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (β : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ * planeWaveConstRe n 0 β := by
  rw [funkHeckeCoefficient_zero_re_cpow_of_neg_one_lt hn hβ]
  have hR := pi_mul_inv_Gamma_half_one_sub hβ
  have hcos : Real.cos (π * β) = 2 * Real.cos (π * β / 2) ^ 2 - 1 := by
    conv_lhs => rw [show π * β = 2 * (π * β / 2) by ring]
    rw [Real.cos_two_mul]
  have e : planeWaveConstRe n 0 β = Real.cos (π * β / 2) * (π * Gamma (((n : ℝ) - 1) / 2) *
      ((Gamma ((1 - β) / 2))⁻¹ * (Gamma ((β + n) / 2))⁻¹)) := by
    simp only [planeWaveConstRe, planeWaveConstK, planeWavePoch_zero, Nat.cast_zero]
    ring_nf
  rw [e, hcos]
  linear_combination (-((sphereMeasure (n - 1)).real univ * Real.cos (π * β / 2) *
    Gamma (((n : ℝ) - 1) / 2) * (Gamma ((β + n) / 2))⁻¹)) * hR

/-- `λ_0(Im t^β) = σ S_0(β)` (the source's `S_{−1}(β)`), `n ≥ 2`, `β > −1`. -/
theorem funkHeckeCoefficient_zero_im_cpow_eq_planeWaveConstIm (hn : 2 ≤ n) {β : ℝ}
    (hβ : -1 < β) :
    funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (β : ℂ)).im) =
      (sphereMeasure (n - 1)).real univ * planeWaveConstIm n 0 β := by
  rw [funkHeckeCoefficient_zero_im_cpow_of_neg_one_lt hn hβ]
  have hR := pi_mul_inv_Gamma_half_one_sub hβ
  have hsin : Real.sin (π * β) = 2 * Real.sin (π * β / 2) * Real.cos (π * β / 2) := by
    conv_lhs => rw [show π * β = 2 * (π * β / 2) by ring]
    rw [Real.sin_two_mul]
  have e : planeWaveConstIm n 0 β = Real.sin (π * β / 2) * (π * Gamma (((n : ℝ) - 1) / 2) *
      ((Gamma ((1 - β) / 2))⁻¹ * (Gamma ((β + n) / 2))⁻¹)) := by
    simp only [planeWaveConstIm, planeWaveConstK, planeWavePoch_zero, Nat.cast_zero]
    ring_nf
  rw [e, hsin]
  linear_combination (-((sphereMeasure (n - 1)).real univ * Real.sin (π * β / 2) *
    Gamma (((n : ℝ) - 1) / 2) * (Gamma ((β + n) / 2))⁻¹)) * hR

/-- **`λ_k(Re t^α) = σ C_k(α)`** [DSS92, III.4.3, (4.10), (4.17), pp. 341, 344], `n ≥ 2`, every
`k`, real `α > −1`: the Funk–Hecke constants are the values of the entire function `C_k`. -/
theorem funkHeckeCoefficient_re_cpow_eq_planeWaveConstRe (hn : 2 ≤ n) (k : ℕ) :
    ∀ {α : ℝ}, -1 < α → funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ * planeWaveConstRe n k α := by
  induction k with
  | zero => exact fun hα => funkHeckeCoefficient_zero_re_cpow_eq_planeWaveConstRe hn hα
  | succ k ih =>
    intro α hα
    have hrec := (funkHecke_cpow_recurrence_re_succ_of_neg_one_lt hn hα k).1
    rw [ih (by linarith)] at hrec
    have hc := planeWaveConstRe_succ n k α
    have hα1 : α + 1 ≠ 0 := by linarith
    refine mul_left_cancel₀ hα1 ?_
    linear_combination hrec - (sphereMeasure (n - 1)).real univ * hc

/-- **`λ_k(Im t^α) = σ S_k(α)`** [DSS92, III.4.3, (4.10), (4.17), pp. 341, 344], `n ≥ 2`, every
`k`, real `α > −1`; `λ_{k+1}(Im t^α) = σ` times the source's `S_k(α)`. -/
theorem funkHeckeCoefficient_im_cpow_eq_planeWaveConstIm (hn : 2 ≤ n) (k : ℕ) :
    ∀ {α : ℝ}, -1 < α → funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      (sphereMeasure (n - 1)).real univ * planeWaveConstIm n k α := by
  induction k with
  | zero => exact fun hα => funkHeckeCoefficient_zero_im_cpow_eq_planeWaveConstIm hn hα
  | succ k ih =>
    intro α hα
    have hrec := (funkHecke_cpow_recurrence_re_of_neg_one_lt hn hα k).2
    rw [ih (by linarith)] at hrec
    have hc := planeWaveConstIm_succ n k α
    have hα1 : α + 1 ≠ 0 := by linarith
    refine mul_left_cancel₀ hα1 ?_
    linear_combination hrec - (sphereMeasure (n - 1)).real univ * hc

/-- **`C_k` is the entire continuation of `λ_k(Re t^α)/σ`** [DSS92, III.4.3, p. 345], `n ≥ 2`:
an entire `F` with `F(α) = λ_k(Re t^α)/σ` for real `α > −1` is `C_k`. -/
theorem eq_planeWaveConstReEntire (hn : 2 ≤ n) (k : ℕ) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ α : ℝ, -1 < α → F α =
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
        (sphereMeasure (n - 1)).real univ) :
    F = planeWaveConstReEntire n k := by
  have hσ := (sphereMeasure_real_univ_pos (n := n - 1) (by omega)).ne'
  refine eq_of_differentiable_of_eq_ofReal hF (differentiable_planeWaveConstReEntire n k)
    fun α hα => ?_
  rw [h α hα, funkHeckeCoefficient_re_cpow_eq_planeWaveConstRe hn k hα,
    planeWaveConstReEntire_ofReal, Complex.ofReal_mul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hσ)]

/-- **`S_j` is the entire continuation of `λ_j(Im t^α)/σ`** [DSS92, III.4.3, p. 345], `n ≥ 2`. -/
theorem eq_planeWaveConstImEntire (hn : 2 ≤ n) (k : ℕ) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ α : ℝ, -1 < α → F α =
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) /
        (sphereMeasure (n - 1)).real univ) :
    F = planeWaveConstImEntire n k := by
  have hσ := (sphereMeasure_real_univ_pos (n := n - 1) (by omega)).ne'
  refine eq_of_differentiable_of_eq_ofReal hF (differentiable_planeWaveConstImEntire n k)
    fun α hα => ?_
  rw [h α hα, funkHeckeCoefficient_im_cpow_eq_planeWaveConstIm hn k hα,
    planeWaveConstImEntire_ofReal, Complex.ofReal_mul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hσ)]

/-- **The constants are entire** [Som88, §2, p. 109; DSS92, III.4.3, p. 345], `n ≥ 2`: there are
entire `C`, `S` with `σ C(α) = λ_k(Re t^α)` and `σ S(α) = λ_{k+1}(Im t^α)` for real `α > −1`, the
source's `C_k(α)`, `S_k(α)`; here `C_k` and `S_{k+1}` over `ℂ`. -/
theorem exists_differentiable_funkHeckeCoefficient_cpow (hn : 2 ≤ n) (k : ℕ) :
    ∃ C S : ℂ → ℂ, Differentiable ℂ C ∧ Differentiable ℂ S ∧
      ∀ α : ℝ, -1 < α →
        ((sphereMeasure (n - 1)).real univ : ℂ) * C α =
            (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) : ℂ) ∧
          ((sphereMeasure (n - 1)).real univ : ℂ) * S α =
            (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) : ℂ) :=
  ⟨planeWaveConstReEntire n k, planeWaveConstImEntire n (k + 1),
    differentiable_planeWaveConstReEntire n k, differentiable_planeWaveConstImEntire n (k + 1),
    fun α hα => ⟨by rw [planeWaveConstReEntire_ofReal, ← Complex.ofReal_mul,
        funkHeckeCoefficient_re_cpow_eq_planeWaveConstRe hn k hα],
      by rw [planeWaveConstImEntire_ofReal, ← Complex.ofReal_mul,
        funkHeckeCoefficient_im_cpow_eq_planeWaveConstIm hn (k + 1) hα]⟩⟩

end CliffordAnalysis

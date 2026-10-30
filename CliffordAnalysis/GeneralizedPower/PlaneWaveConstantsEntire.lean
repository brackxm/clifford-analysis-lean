/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveConstantsNegative

/-!
# The plane-wave constants as entire functions

[DSS92, III.4.3, (4.17), pp. 344–345; Lemma 4.3.7, p. 346]. The source observes that the constants
`C_k(α)`, `S_k(α)` of (4.10) are entire functions of `α`, "which of course also follows directly
from the expression (4.17)", and evaluates them at `α = −ℓ` (Lemma 4.3.7), where (4.17) is a
quotient of Gamma functions with poles. Here the poles are cancelled by the reflection formula:
with `R = 1/Γ` (entire) and `P_j(α) = (α − j + 1) ⋯ α = Γ(α + 1)/Γ(α − j + 1)`
(`planeWavePoch`), put

`K_j(α) = π 2^{−j} P_j(α) Γ((n−1)/2) R((j + 1 − α)/2) R((α + j + n)/2)`   (`planeWaveConstK`),
`C_j(α) = cos(π(α − j)/2) K_j(α)`,  `S_j(α) = sin(π(α − j)/2) K_j(α)`
  (`planeWaveConstRe`, `planeWaveConstIm`),

indexed by the Funk–Hecke degree `j`: with `σ = σ(S^{n−2})`, the source's `A_{m−1}`,

* `funkHeckeCoefficient_re_cpow_eq_planeWaveConstRe`,
  `funkHeckeCoefficient_im_cpow_eq_planeWaveConstIm` — for real `α > −1` and every `j`,
  `λ_j(Re t^α) = σ C_j(α)` and `λ_j(Im t^α) = σ S_j(α)`: the source's `C_k(α)` is `C_k(α)` here and
  its `S_k(α)` is `S_{k+1}(α)` here (the degree of `ω Pₖ`), so its `S_{k−1}(α)` is `S_k(α)`. The
  two recurrences of Corollary 4.3.4 and the two that the second relation of (4.16) gives hold
  for every real `α` (`planeWaveConstRe_succ`, `planeWaveConstIm_succ_add_one`,
  `planeWaveConstRe_succ_add_one`, `planeWaveConstIm_succ`), through `R(u) = u R(u + 1)` alone;
  at `j = 0` the two closed forms on p. 344 are the reflection formula `Γ(s) Γ(1 − s) = π/sin πs`
  (`pi_mul_inv_Gamma_half_one_sub`); the recurrences then carry the agreement to every `j`;
* `differentiable_planeWaveConstReEntire`, `planeWaveConstReEntire_ofReal`,
  `eq_planeWaveConstReEntire` (and the `Im` companions) — the same formulas over `ℂ` are entire,
  restrict to `C_j`, `S_j` on `ℝ`, and are the only entire functions equal to `λ_j(g(t^α))/σ` on
  `α > −1`: they are the source's entire functions, and `C_j(−ℓ)`, `S_j(−ℓ)` their values
  (`exists_differentiable_funkHeckeCoefficient_cpow`, [Som88, §2, p. 109]);
* `planeWaveConst_neg_natCast_of_odd`, `planeWaveConstIm_neg_natCast_of_odd_dim`,
  `planeWaveConstRe_neg_natCast_of_even_dim` — **Lemma 4.3.7**: for `ℓ ∈ ℕ`,
  (i) `S_k(−ℓ) = C_k(−ℓ) = 0` for `k + ℓ` odd; (ii) `S_k(−ℓ) = 0` for `k + ℓ` even, `m` odd and
  `ℓ > m + k`; (iii) `C_k(−ℓ) = 0` for `k + ℓ` even, `m` even and `ℓ ≥ m + k`;
* `planeWaveConstK_neg_eq_zero` — `K_j(−(j + n + 2s)) = 0`, the factor `R(−s)`: the vanishing that
  Theorem 4.3.8 uses (`GeneralizedPower/PlaneWaveNegativeInteger.lean`).

In (i) the factor `cos` or `sin` vanishes; in (ii), (iii) the factor `R((α + j + n)/2)`. The
source's proof reads the same zeros off its form of (4.17) at `α = −λ`, `λ → ℓ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The real constants -/

/-- `P_j(α) = ∏_{i<j} (α − j + 1 + i) = (α − j + 1) ⋯ α`, the quotient `Γ(α + 1)/Γ(α − j + 1)`. -/
def planeWavePoch (j : ℕ) (α : ℝ) : ℝ := ∏ i ∈ Finset.range j, (α - j + 1 + i)

theorem planeWavePoch_zero (α : ℝ) : planeWavePoch 0 α = 1 := by
  simp [planeWavePoch]

/-- `P_{k+1}(α) = (α − k) P_k(α)`. -/
theorem planeWavePoch_succ (k : ℕ) (α : ℝ) :
    planeWavePoch (k + 1) α = (α - k) * planeWavePoch k α := by
  simp only [planeWavePoch]
  rw [Finset.prod_range_succ']
  have h : ∏ i ∈ Finset.range k, (α - ((k + 1 : ℕ) : ℝ) + 1 + ((i + 1 : ℕ) : ℝ)) =
      ∏ i ∈ Finset.range k, (α - k + 1 + i) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  rw [h]
  push_cast
  ring

/-- `P_{k+1}(α + 1) = P_k(α) (α + 1)`. -/
theorem planeWavePoch_succ_add_one (k : ℕ) (α : ℝ) :
    planeWavePoch (k + 1) (α + 1) = planeWavePoch k α * (α + 1) := by
  simp only [planeWavePoch]
  rw [Finset.prod_range_succ]
  have h : ∏ i ∈ Finset.range k, (α + 1 - ((k + 1 : ℕ) : ℝ) + 1 + i) =
      ∏ i ∈ Finset.range k, (α - k + 1 + i) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  rw [h]
  push_cast
  ring

/-- `1/Γ(u) = u/Γ(u + 1)` for every real `u`, the poles included (`Γ = 0` there in mathlib). -/
theorem inv_Gamma_eq_mul_inv_Gamma_add_one (u : ℝ) : (Gamma u)⁻¹ = u * (Gamma (u + 1))⁻¹ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hu, mul_inv, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

/-- The common factor `K_j(α) = π 2^{−j} P_j(α) Γ((n−1)/2) R((j + 1 − α)/2) R((α + j + n)/2)`,
`R = 1/Γ`. -/
def planeWaveConstK (n j : ℕ) (α : ℝ) : ℝ :=
  π / 2 ^ j * planeWavePoch j α * Gamma (((n : ℝ) - 1) / 2) *
    ((Gamma ((j + 1 - α) / 2))⁻¹ * (Gamma ((α + j + n) / 2))⁻¹)

/-- **The constant `C_j(α)`** [DSS92, III.4.3, (4.10), (4.17), pp. 341, 344], the entire function
`cos(π(α − j)/2) K_j(α)`: `σ C_j(α) = λ_j(Re t^α)` for `α > −1`. -/
def planeWaveConstRe (n j : ℕ) (α : ℝ) : ℝ := Real.cos (π * (α - j) / 2) * planeWaveConstK n j α

/-- **The constant `S_{j−1}(α)`** [DSS92, III.4.3, (4.10), (4.17), pp. 341, 344], the entire
function `sin(π(α − j)/2) K_j(α)`: `σ S_{j−1}(α) = λ_j(Im t^α)` for `α > −1`; the source's
`S_k(α)` is `planeWaveConstIm n (k + 1) α`. -/
def planeWaveConstIm (n j : ℕ) (α : ℝ) : ℝ := Real.sin (π * (α - j) / 2) * planeWaveConstK n j α

/-- `(α + 1) K_{k+1}(α) = −(α + 1 − k) K_k(α + 1)`. -/
theorem planeWaveConstK_succ (n k : ℕ) (α : ℝ) :
    (α + 1) * planeWaveConstK n (k + 1) α = -((α + 1 - k) * planeWaveConstK n k (α + 1)) := by
  have hP : (α + 1 - k) * planeWavePoch k (α + 1) = planeWavePoch k α * (α + 1) := by
    rw [← planeWavePoch_succ_add_one, planeWavePoch_succ]
  have e1 : (Gamma (((k : ℝ) + 1 - (α + 1)) / 2))⁻¹ =
      (k - α) / 2 * (Gamma ((((k + 1 : ℕ) : ℝ) + 1 - α) / 2))⁻¹ := by
    rw [inv_Gamma_eq_mul_inv_Gamma_add_one,
      show ((k : ℝ) + 1 - (α + 1)) / 2 + 1 = (((k + 1 : ℕ) : ℝ) + 1 - α) / 2 by push_cast; ring,
      show ((k : ℝ) + 1 - (α + 1)) / 2 = (k - α) / 2 by ring]
  have e2 : (α + 1 + k + n) / 2 = (α + ((k + 1 : ℕ) : ℝ) + n) / 2 := by push_cast; ring
  simp only [planeWaveConstK]
  rw [e1, e2, planeWavePoch_succ]
  linear_combination (π / 2 ^ k * Gamma (((n : ℝ) - 1) / 2) * ((k - α) / 2) *
    (Gamma ((((k + 1 : ℕ) : ℝ) + 1 - α) / 2))⁻¹ *
    (Gamma ((α + ((k + 1 : ℕ) : ℝ) + n) / 2))⁻¹) * hP

/-- `(α + 1) K_k(α) = (n + k + α) K_{k+1}(α + 1)`. -/
theorem planeWaveConstK_succ_add_one (n k : ℕ) (α : ℝ) :
    (α + 1) * planeWaveConstK n k α = (n + k + α) * planeWaveConstK n (k + 1) (α + 1) := by
  have e1 : (Gamma ((α + k + n) / 2))⁻¹ =
      (α + k + n) / 2 * (Gamma ((α + 1 + ((k + 1 : ℕ) : ℝ) + n) / 2))⁻¹ := by
    rw [inv_Gamma_eq_mul_inv_Gamma_add_one]
    congr 3; push_cast; ring
  have e2 : (((k + 1 : ℕ) : ℝ) + 1 - (α + 1)) / 2 = (k + 1 - α) / 2 := by push_cast; ring
  simp only [planeWaveConstK]
  rw [e1, e2, planeWavePoch_succ_add_one]
  ring

theorem cos_planeWave_succ (k : ℕ) (α : ℝ) :
    Real.cos (π * (α - ((k + 1 : ℕ) : ℝ)) / 2) = -Real.cos (π * (α + 1 - k) / 2) := by
  rw [← Real.cos_sub_pi]
  congr 1
  push_cast
  ring

theorem sin_planeWave_succ (k : ℕ) (α : ℝ) :
    Real.sin (π * (α - ((k + 1 : ℕ) : ℝ)) / 2) = -Real.sin (π * (α + 1 - k) / 2) := by
  rw [← Real.sin_sub_pi]
  congr 1
  push_cast
  ring

theorem planeWave_arg_succ_add_one (k : ℕ) (α : ℝ) :
    π * (α + 1 - ((k + 1 : ℕ) : ℝ)) / 2 = π * (α - k) / 2 := by
  push_cast
  ring

/-- **Corollary 4.3.4, first recurrence** [DSS92, III.4.3, p. 344], every real `α`:
`(α + 1) C_{k+1}(α) = (α + 1 − k) C_k(α + 1)`. -/
theorem planeWaveConstRe_succ (n k : ℕ) (α : ℝ) :
    (α + 1) * planeWaveConstRe n (k + 1) α = (α + 1 - k) * planeWaveConstRe n k (α + 1) := by
  simp only [planeWaveConstRe]
  rw [cos_planeWave_succ]
  linear_combination (-Real.cos (π * (α + 1 - k) / 2)) * planeWaveConstK_succ n k α

/-- The recurrence of the `S`-constants from `D S_{α+1} = −(α + 1) C_α` [DSS92, III.4.3,
Theorem 4.3.3, (4.16), p. 343], every real `α`: `(α + 1) S_{k+1}(α) = (α + 1 − k) S_k(α + 1)`,
the source's `(α + 1) S_k(α) = (α + 1 − k) S_{k−1}(α + 1)`. -/
theorem planeWaveConstIm_succ (n k : ℕ) (α : ℝ) :
    (α + 1) * planeWaveConstIm n (k + 1) α = (α + 1 - k) * planeWaveConstIm n k (α + 1) := by
  simp only [planeWaveConstIm]
  rw [sin_planeWave_succ]
  linear_combination (-Real.sin (π * (α + 1 - k) / 2)) * planeWaveConstK_succ n k α

/-- The recurrence of the `C`-constants from `D S_{α+1} = −(α + 1) C_α` [DSS92, III.4.3,
Theorem 4.3.3, (4.16), p. 343], every real `α`: `(α + 1) C_k(α) = (n + k + α) C_{k+1}(α + 1)`. -/
theorem planeWaveConstRe_succ_add_one (n k : ℕ) (α : ℝ) :
    (α + 1) * planeWaveConstRe n k α = (n + k + α) * planeWaveConstRe n (k + 1) (α + 1) := by
  simp only [planeWaveConstRe]
  rw [planeWave_arg_succ_add_one]
  linear_combination Real.cos (π * (α - k) / 2) * planeWaveConstK_succ_add_one n k α

/-- **Corollary 4.3.4, second recurrence** [DSS92, III.4.3, p. 344], every real `α`:
`(α + 1) S_k(α) = (n + k + α) S_{k+1}(α + 1)`, the source's
`S_{k−1}(α) = (α + k + m)/(α + 1) S_k(α + 1)`. -/
theorem planeWaveConstIm_succ_add_one (n k : ℕ) (α : ℝ) :
    (α + 1) * planeWaveConstIm n k α = (n + k + α) * planeWaveConstIm n (k + 1) (α + 1) := by
  simp only [planeWaveConstIm]
  rw [planeWave_arg_succ_add_one]
  linear_combination Real.sin (π * (α - k) / 2) * planeWaveConstK_succ_add_one n k α

/-! ## Agreement with the Funk–Hecke constants for `α > −1` -/

/-- The reflection formula as `π/Γ(1 − s) = sin(πs) Γ(s)`, `Γ(s) ≠ 0`. -/
theorem pi_mul_inv_Gamma_one_sub {s : ℝ} (hs : Gamma s ≠ 0) :
    π * (Gamma (1 - s))⁻¹ = Real.sin (π * s) * Gamma s := by
  have h := Real.Gamma_mul_Gamma_one_sub s
  rcases eq_or_ne (Real.sin (π * s)) 0 with h0 | h0
  · rw [h0, div_zero] at h
    rw [(mul_eq_zero.1 h).resolve_left hs, h0]
    simp
  · have h1 : Gamma (1 - s) = π / Real.sin (π * s) / Gamma s := by
      rw [← h]
      field_simp
    rw [h1]
    field_simp

/-- `π/Γ((1 − β)/2) = cos(πβ/2) Γ((β + 1)/2)` for `β > −1`. -/
theorem pi_mul_inv_Gamma_half_one_sub {β : ℝ} (hβ : -1 < β) :
    π * (Gamma ((1 - β) / 2))⁻¹ = Real.cos (π * β / 2) * Gamma ((β + 1) / 2) := by
  have hs : Gamma ((β + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h := pi_mul_inv_Gamma_one_sub hs
  rwa [show 1 - (β + 1) / 2 = (1 - β) / 2 by ring,
    show π * ((β + 1) / 2) = π * β / 2 + π / 2 by ring, Real.sin_add_pi_div_two] at h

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

/-! ## The entire functions -/

/-- `K_j` over `ℂ`. -/
def planeWaveConstKEntire (n j : ℕ) (α : ℂ) : ℂ :=
  (π : ℂ) / 2 ^ j * (∏ i ∈ Finset.range j, (α - j + 1 + i)) * (Gamma (((n : ℝ) - 1) / 2) : ℂ) *
    ((Complex.Gamma ((j + 1 - α) / 2))⁻¹ * (Complex.Gamma ((α + j + n) / 2))⁻¹)

/-- `C_j` over `ℂ`. -/
def planeWaveConstReEntire (n j : ℕ) (α : ℂ) : ℂ :=
  Complex.cos (π * (α - j) / 2) * planeWaveConstKEntire n j α

/-- `S_{j−1}` over `ℂ`. -/
def planeWaveConstImEntire (n j : ℕ) (α : ℂ) : ℂ :=
  Complex.sin (π * (α - j) / 2) * planeWaveConstKEntire n j α

theorem differentiable_planeWaveConstKEntire (n j : ℕ) :
    Differentiable ℂ (planeWaveConstKEntire n j) := by
  have hR : ∀ f : ℂ → ℂ, Differentiable ℂ f → Differentiable ℂ fun α => (Complex.Gamma (f α))⁻¹ :=
    fun f hf => Complex.differentiable_one_div_Gamma.comp hf
  unfold planeWaveConstKEntire
  refine ((Differentiable.mul ?_ ?_).mul (differentiable_const _)).mul
    ((hR _ (by fun_prop)).mul (hR _ (by fun_prop)))
  · exact differentiable_const _
  · exact Differentiable.fun_finsetProd fun i _ => by fun_prop

/-- **`C_j` is entire** [DSS92, III.4.3, p. 345]. -/
theorem differentiable_planeWaveConstReEntire (n j : ℕ) :
    Differentiable ℂ (planeWaveConstReEntire n j) :=
  (Complex.differentiable_cos.comp (by fun_prop)).mul (differentiable_planeWaveConstKEntire n j)

/-- **`S_j` is entire** [DSS92, III.4.3, p. 345]. -/
theorem differentiable_planeWaveConstImEntire (n j : ℕ) :
    Differentiable ℂ (planeWaveConstImEntire n j) :=
  (Complex.differentiable_sin.comp (by fun_prop)).mul (differentiable_planeWaveConstKEntire n j)

theorem planeWaveConstKEntire_ofReal (n j : ℕ) (α : ℝ) :
    planeWaveConstKEntire n j α = planeWaveConstK n j α := by
  simp only [planeWaveConstKEntire, planeWaveConstK, planeWavePoch]
  push_cast
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.Gamma_ofReal]

theorem planeWaveConstReEntire_ofReal (n j : ℕ) (α : ℝ) :
    planeWaveConstReEntire n j α = planeWaveConstRe n j α := by
  rw [planeWaveConstReEntire, planeWaveConstKEntire_ofReal, planeWaveConstRe]
  push_cast
  rfl

theorem planeWaveConstImEntire_ofReal (n j : ℕ) (α : ℝ) :
    planeWaveConstImEntire n j α = planeWaveConstIm n j α := by
  rw [planeWaveConstImEntire, planeWaveConstKEntire_ofReal, planeWaveConstIm]
  push_cast
  rfl

/-- Two entire functions equal at the real points `α > −1` are equal. -/
theorem eq_of_differentiable_of_eq_ofReal {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (h : ∀ α : ℝ, -1 < α → F α = G α) : F = G := by
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := (0 : ℂ)) (fun z _ => hF.analyticAt z)
    (fun z _ => hG.analyticAt z) ?_
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), F (x : ℂ) = G (x : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with x hx
    exact h x hx
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by
      simpa using hx
  exact ht.frequently hev.frequently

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

/-! ## Lemma 4.3.7 -/

/-- `K_j(α) = 0` when `(α + j + n)/2 = −s`, `s ∈ ℕ`. -/
theorem planeWaveConstK_eq_zero_of_eq_neg (n j : ℕ) {α : ℝ} {s : ℕ}
    (h : (α + j + n) / 2 = -(s : ℝ)) : planeWaveConstK n j α = 0 := by
  simp [planeWaveConstK, h, Real.Gamma_neg_nat_eq_zero]

/-- **`K_j(−(j + n + 2s)) = 0`**: the zero of `R((α + j + n)/2)` at `α = −(j + n + 2s)`. -/
theorem planeWaveConstK_neg_eq_zero (n j s : ℕ) :
    planeWaveConstK n j (-((j : ℝ) + n + 2 * s)) = 0 :=
  planeWaveConstK_eq_zero_of_eq_neg n j (s := s) (by ring)

/-- **Lemma 4.3.7 (i)** [DSS92, III.4.3, p. 346]: `S_k(−ℓ) = C_k(−ℓ) = 0` for `k + ℓ` odd. -/
theorem planeWaveConst_neg_natCast_of_odd (n k l : ℕ) (h : Odd (k + l)) :
    planeWaveConstIm n (k + 1) (-(l : ℝ)) = 0 ∧ planeWaveConstRe n k (-(l : ℝ)) = 0 := by
  obtain ⟨q, hq⟩ := h
  constructor
  · have hs : Real.sin (π * (-(l : ℝ) - ((k + 1 : ℕ) : ℝ)) / 2) = 0 := by
      have e : π * (-(l : ℝ) - ((k + 1 : ℕ) : ℝ)) / 2 = ((-(q + 1 : ℕ) : ℤ) : ℝ) * π := by
        have hq' : ((k : ℝ) + l) = 2 * q + 1 := by exact_mod_cast hq
        push_cast
        linear_combination (-π / 2) * hq'
      rw [e, Real.sin_int_mul_pi]
    simp only [planeWaveConstIm, hs, zero_mul]
  · have hc : Real.cos (π * (-(l : ℝ) - k) / 2) = 0 := by
      rw [Real.cos_eq_zero_iff]
      refine ⟨-(q : ℤ) - 1, ?_⟩
      have hq' : ((k : ℝ) + l) = 2 * q + 1 := by exact_mod_cast hq
      push_cast
      linear_combination (-π / 2) * hq'
    simp only [planeWaveConstRe, hc, zero_mul]

/-- **Lemma 4.3.7 (ii)** [DSS92, III.4.3, p. 346]: `S_k(−ℓ) = 0` for `k + ℓ` even, `m` odd and
`ℓ > m + k` (`m = n`). -/
theorem planeWaveConstIm_neg_natCast_of_odd_dim (k l : ℕ) (h : Even (k + l)) (hn : Odd n)
    (hl : n + k < l) : planeWaveConstIm n (k + 1) (-(l : ℝ)) = 0 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hn
  have hq : l = (k + 1) + n + 2 * ((l - (k + 1) - n) / 2) := by omega
  have hK := planeWaveConstK_neg_eq_zero n (k + 1) ((l - (k + 1) - n) / 2)
  have e : -((((k + 1 : ℕ) : ℝ) + n + 2 * (((l - (k + 1) - n) / 2 : ℕ) : ℝ))) = -(l : ℝ) := by
    rw [neg_inj]
    exact_mod_cast hq.symm
  rw [e] at hK
  simp only [planeWaveConstIm, hK, mul_zero]

/-- **Lemma 4.3.7 (iii)** [DSS92, III.4.3, p. 346]: `C_k(−ℓ) = 0` for `k + ℓ` even, `m` even and
`ℓ ≥ m + k` (`m = n`). -/
theorem planeWaveConstRe_neg_natCast_of_even_dim (k l : ℕ) (h : Even (k + l)) (hn : Even n)
    (hl : n + k ≤ l) : planeWaveConstRe n k (-(l : ℝ)) = 0 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hn
  have hq : l = k + n + 2 * ((l - k - n) / 2) := by omega
  have hK := planeWaveConstK_neg_eq_zero n k ((l - k - n) / 2)
  have e : -(((k : ℝ) + n + 2 * (((l - k - n) / 2 : ℕ) : ℝ))) = -(l : ℝ) := by
    rw [neg_inj]
    exact_mod_cast hq.symm
  rw [e] at hK
  simp only [planeWaveConstRe, hK, mul_zero]

end CliffordAnalysis

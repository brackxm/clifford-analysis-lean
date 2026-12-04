/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveConstants

/-!
# The plane-wave constants as Gamma quotients

[Som88, p. 109]; [DSS92, III.4.3, (4.17), p. 344]. The products of
`GeneralizedPower/PlaneWaveConstants.lean` are Gamma quotients,
`∏_{i<k} (a + i) = Γ(a + k)/Γ(a)` (`prod_add_eq_Gamma_div`), and Legendre's duplication formula
`Γ(s) Γ(s + 1/2) = 2^{1−2s} √π Γ(2s)` removes the half-integer shifts. For `n ≥ 2`, `α > 0` and
`α > k − 1`, with `σ = σ(S^{n−2})`, this gives the source's final formulae

`λ_k(Re t^α) = σ (1 + cos π(α − k))/2^{k+1} ·
  Γ(α+1) Γ((α−k+1)/2) Γ((n−1)/2) / (Γ(α−k+1) Γ((α+k+n)/2))`
  (`funkHeckeCoefficient_re_cpow_eq_Gamma`),
`λ_{k+1}(Im t^α) = σ sin π(k − α)/2^{k+1} ·
  Γ(α+1) Γ((α−k)/2+1) Γ((n−1)/2) / (Γ(α−k+1) Γ((α+k+n+1)/2))`
  (`funkHeckeCoefficient_im_cpow_eq_Gamma`),

Sommen's `C_k(α)` and `S_k(α)` times `σ = ω_{m−1}`. The condition `α > k − 1` keeps `Γ(α − k + 1)`
off its poles. With the reflection formula, for `k − 1 < α < k`, Sommen's ratio
`σ(η + 1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α)`, `η = α + k + n − 1`, `σ` the Beta constants of the
generalized power integrals (`betaHalf_mul_funkHeckeCoefficient_im_cpow`, [DSS92, (4.15)]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- `∏_{i<k} (a + i) = Γ(a + k)/Γ(a)` for `a > 0`. -/
theorem prod_add_eq_Gamma_div {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∏ i ∈ Finset.range k, (a + i) = Real.Gamma (a + k) / Real.Gamma a := by
  induction k with
  | zero => simp [(Real.Gamma_pos_of_pos ha).ne']
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, show a + ((k + 1 : ℕ) : ℝ) = (a + k) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
    ring

/-- The Gamma functions at `(α ± k + 1)/2`, `(α + 1)` and `(α − k + 1)` are positive,
`α > −1`, `α > k − 1`. -/
theorem Gamma_closedForm_pos (k : ℕ) {α : ℝ} (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) :
    0 < Real.Gamma ((α + k + 1) / 2) ∧ 0 < Real.Gamma ((α - k + 1) / 2) ∧
      0 < Real.Gamma (α + k + 1) ∧ 0 < Real.Gamma (α - k + 1) ∧ 0 < Real.Gamma (α + 1) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  exact ⟨Real.Gamma_pos_of_pos (by linarith), Real.Gamma_pos_of_pos (by linarith),
    Real.Gamma_pos_of_pos (by linarith), Real.Gamma_pos_of_pos (by linarith),
    Real.Gamma_pos_of_pos (by linarith)⟩

/-- Legendre's duplication formula at `(α + k + 1)/2` and `(α − k + 1)/2`, solved for
`Γ((α ± k)/2 + 1)`, `α > −1`, `α > k − 1`: the step shared by the two Gamma quotients. -/
theorem Gamma_div_two_add_one_eq_duplication (k : ℕ) {α : ℝ} (hα : -1 < α)
    (hαk : (k : ℝ) - 1 < α) :
    Real.Gamma ((α + k) / 2 + 1) =
        Real.Gamma (α + k + 1) * (2 ^ (-α) * (2 ^ k)⁻¹) * √π / Real.Gamma ((α + k + 1) / 2) ∧
      Real.Gamma ((α - k) / 2 + 1) =
        Real.Gamma (α - k + 1) * (2 ^ (-α) * 2 ^ k) * √π / Real.Gamma ((α - k + 1) / 2) := by
  obtain ⟨g1, g4, -⟩ := Gamma_closedForm_pos k hα hαk
  have d1 := Real.Gamma_mul_Gamma_add_half ((α + k + 1) / 2)
  have d2 := Real.Gamma_mul_Gamma_add_half ((α - k + 1) / 2)
  rw [show (α + k + 1) / 2 + 1 / 2 = (α + k) / 2 + 1 by ring,
    show 2 * ((α + k + 1) / 2) = α + k + 1 by ring,
    show (1 : ℝ) - (α + k + 1) = -α + -(k : ℝ) by ring] at d1
  rw [show (α - k + 1) / 2 + 1 / 2 = (α - k) / 2 + 1 by ring,
    show 2 * ((α - k + 1) / 2) = α - k + 1 by ring,
    show (1 : ℝ) - (α - k + 1) = -α + (k : ℝ) by ring] at d2
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.rpow_add h2, Real.rpow_neg h2.le (k : ℝ), Real.rpow_natCast] at d1
  rw [Real.rpow_add h2, Real.rpow_natCast] at d2
  exact ⟨by rw [eq_div_iff g1.ne', mul_comm, d1], by rw [eq_div_iff g4.ne', mul_comm, d2]⟩

/-- The closed form of `funkHeckeCoefficient_re_cpow_closedForm` is the Gamma quotient of
`funkHeckeCoefficient_re_cpow_eq_Gamma`, `α > −1`, `α > k − 1`. -/
theorem re_cpow_closedForm_eq_Gamma (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α)
    (hαk : (k : ℝ) - 1 < α) :
    (∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) / (α + 1 + i)) *
      ((sphereMeasure (n - 1)).real univ * ((1 + Real.cos (π * (α + k))) *
        (Real.Gamma ((α + k + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((α + k + n) / 2))))) =
      (sphereMeasure (n - 1)).real univ *
        ((1 + Real.cos (π * (α - k))) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n) / 2)))) := by
  have hnum : ∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) =
      2 ^ k * (Real.Gamma ((α + k) / 2 + 1) / Real.Gamma ((α - k) / 2 + 1)) := by
    rw [Finset.prod_congr rfl (g := fun i : ℕ => 2 * ((α - k) / 2 + 1 + i)) fun i _ => by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      prod_add_eq_Gamma_div (by linarith) k]
    congr 3; ring
  have hden : ∏ i ∈ Finset.range k, (α + 1 + i) = Real.Gamma (α + k + 1) / Real.Gamma (α + 1) := by
    rw [prod_add_eq_Gamma_div (by linarith) k]; congr 2; ring
  rw [Finset.prod_div_distrib, hnum, hden]
  have hcos : Real.cos (π * (α + k)) = Real.cos (π * (α - k)) := by
    rw [show π * (α + k) = π * (α - k) + k * (2 * π) by ring, Real.cos_add_nat_mul_two_pi]
  obtain ⟨g1, g4, gk, gαk, ga⟩ := Gamma_closedForm_pos k hα hαk
  obtain ⟨e2, e4⟩ := Gamma_div_two_add_one_eq_duplication k hα hαk
  have gd := Real.Gamma_pos_of_pos (show 0 < (α + k + n) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hP : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos two_pos _
  have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [hcos, e2, e4]
  field_simp
  ring

/-- The closed form of `funkHeckeCoefficient_im_cpow_closedForm` is the Gamma quotient of
`funkHeckeCoefficient_im_cpow_eq_Gamma`, `α > −1`, `α > k − 1`. -/
theorem im_cpow_closedForm_eq_Gamma (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α)
    (hαk : (k : ℝ) - 1 < α) :
    -((∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) / (α + 1 + i)) *
      ((sphereMeasure (n - 1)).real univ * (Real.sin (π * (α + k)) *
        (Real.Gamma ((α + k + 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((α + k + n + 1) / 2)))))) =
      (sphereMeasure (n - 1)).real univ *
        (Real.sin (π * (k - α)) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k) / 2 + 1) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n + 1) / 2)))) := by
  have hnum : ∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) =
      2 ^ k * (Real.Gamma ((α + k + 1) / 2) / Real.Gamma ((α - k + 1) / 2)) := by
    rw [Finset.prod_congr rfl (g := fun i : ℕ => 2 * ((α - k + 1) / 2 + i)) fun i _ => by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      prod_add_eq_Gamma_div (by linarith) k]
    congr 3; ring
  have hden : ∏ i ∈ Finset.range k, (α + 1 + i) = Real.Gamma (α + k + 1) / Real.Gamma (α + 1) := by
    rw [prod_add_eq_Gamma_div (by linarith) k]; congr 2; ring
  rw [Finset.prod_div_distrib, hnum, hden]
  have hsin : Real.sin (π * (k - α)) = -Real.sin (π * (α + k)) := by
    rw [show π * (k - α) = -(π * (α + k)) + k * (2 * π) by ring, Real.sin_add_nat_mul_two_pi,
      Real.sin_neg]
  obtain ⟨g1, g4, gk, gαk, ga⟩ := Gamma_closedForm_pos k hα hαk
  obtain ⟨e2, e4⟩ := Gamma_div_two_add_one_eq_duplication k hα hαk
  have gd := Real.Gamma_pos_of_pos (show 0 < (α + k + n + 1) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hP : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos two_pos _
  have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [hsin, show (α + k + 2) / 2 = (α + k) / 2 + 1 by ring, e2, e4]
  field_simp
  ring

/-- **`λ_k(Re t^α)` as a Gamma quotient** [Som88, p. 109, `C_k(α)`; DSS92, III.4.3, (4.17), p. 344],
`n ≥ 2`, `α > 0`, `α > k − 1`. -/
theorem funkHeckeCoefficient_re_cpow_eq_Gamma (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : 0 < α)
    (hαk : (k : ℝ) - 1 < α) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ *
        ((1 + Real.cos (π * (α - k))) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n) / 2)))) := by
  rw [funkHeckeCoefficient_re_cpow_closedForm hn k hα,
    re_cpow_closedForm_eq_Gamma hn k (by linarith) hαk]

/-- **`λ_{k+1}(Im t^α)` as a Gamma quotient** [Som88, p. 109, `S_k(α)`; DSS92, III.4.3, (4.17),
p. 344], `n ≥ 2`, `α > 0`, `α > k − 1`. -/
theorem funkHeckeCoefficient_im_cpow_eq_Gamma (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : 0 < α)
    (hαk : (k : ℝ) - 1 < α) :
    funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      (sphereMeasure (n - 1)).real univ *
        (Real.sin (π * (k - α)) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k) / 2 + 1) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n + 1) / 2)))) := by
  rw [funkHeckeCoefficient_im_cpow_closedForm hn k hα,
    im_cpow_closedForm_eq_Gamma hn k (by linarith) hαk]

/-- Sommen's ratio `σ(η + 1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α)`, `k − 1 < α < k`, from the Gamma
quotients of `λ_k(Re t^α)` and `λ_{k+1}(Im t^α)`. -/
theorem betaHalf_mul_funkHeckeCoefficient_im_cpow_of_eq_Gamma (hn : 2 ≤ n) (k : ℕ) {α : ℝ}
    (hαk : (k : ℝ) - 1 < α) (hαk' : α < k)
    (hre : funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (sphereMeasure (n - 1)).real univ *
          ((1 + Real.cos (π * (α - k))) / 2 ^ (k + 1) *
            (Real.Gamma (α + 1) * Real.Gamma ((α - k + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
              (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n) / 2)))))
    (him : funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (sphereMeasure (n - 1)).real univ *
          (Real.sin (π * (k - α)) / 2 ^ (k + 1) *
            (Real.Gamma (α + 1) * Real.Gamma ((α - k) / 2 + 1) * Real.Gamma (((n : ℝ) - 1) / 2) /
              (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n + 1) / 2))))) :
    betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) := by
  rw [him, hre]
  simp only [betaHalf]
  rw [show ((n : ℝ) + 1) / 2 + k - (α + k + n + 1) / 2 = (k - α) / 2 by ring,
    show (α + k + n - 1 + 1) / 2 = (α + k + n) / 2 by ring,
    show ((n : ℝ) + 1) / 2 + k - (α + k + n) / 2 = (k - α + 1) / 2 by ring]
  set z : ℝ := (k - α) / 2 with hz
  have hz0 : 0 < z := by simp only [z]; linarith
  have hz1 : z < 1 / 2 := by simp only [z]; linarith
  have r1 := Real.Gamma_mul_Gamma_one_sub z
  have r2 := Real.Gamma_mul_Gamma_one_sub (z + 1 / 2)
  rw [show 1 - z = (α - k) / 2 + 1 by simp only [z]; ring] at r1
  rw [show 1 - (z + 1 / 2) = (α - k + 1) / 2 by simp only [z]; ring,
    show π * (z + 1 / 2) = π * z + π / 2 by ring, Real.sin_add_pi_div_two] at r2
  rw [show (k - α + 1) / 2 = z + 1 / 2 by simp only [z]; ring]
  have hs : 0 < Real.sin (π * z) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc : 0 < Real.cos (π * z) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsin : Real.sin (π * (k - α)) = 2 * Real.sin (π * z) * Real.cos (π * z) := by
    rw [show π * (k - α) = 2 * (π * z) by simp only [z]; ring, Real.sin_two_mul]
  have hcos : 1 + Real.cos (π * (α - k)) = 2 * Real.cos (π * z) ^ 2 := by
    rw [show π * (α - k) = -(2 * (π * z)) by simp only [z]; ring, Real.cos_neg, Real.cos_two_mul]
    ring
  rw [hsin, hcos]
  have g1 := Real.Gamma_pos_of_pos hz0
  have g2 := Real.Gamma_pos_of_pos (show 0 < z + 1 / 2 by linarith)
  have g3 := Real.Gamma_pos_of_pos (show 0 < (α - k) / 2 + 1 by linarith)
  have g4 := Real.Gamma_pos_of_pos (show 0 < (α - k + 1) / 2 by linarith)
  have e3 : Real.Gamma ((α - k) / 2 + 1) = π / Real.sin (π * z) / Real.Gamma z := by
    rw [eq_div_iff g1.ne', mul_comm, r1]
  have e4 : Real.Gamma ((α - k + 1) / 2) = π / Real.cos (π * z) / Real.Gamma (z + 1 / 2) := by
    rw [eq_div_iff g2.ne', mul_comm, r2]
  rw [e3, e4]
  have ga := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) + 1) / 2 + k by positivity)
  have gαk := Real.Gamma_pos_of_pos (show 0 < α - k + 1 by linarith)
  have gd := Real.Gamma_pos_of_pos (show 0 < (α + k + n) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have gd' := Real.Gamma_pos_of_pos (show 0 < (α + k + n + 1) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  field_simp

/-- **Sommen's ratio of the plane-wave constants** [Som88, p. 109; DSS92, III.4.3, Remarks 4.3.2
(1), (4.15), pp. 343, 345], `n ≥ 2`, `0 < α`, `k − 1 < α < k`: with `η = α + k + n − 1` and the
Beta constants `σ(β) = Γ((β+1)/2) Γ(a − (β+1)/2)/(2Γ(a))`, `a = (n + 1)/2 + k`, of
`GeneralizedPower/Integral.lean`, `σ(η + 1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α)`, the source's
`C_k(α)/S_k(α) = σ_{m,k}(η + 1)/σ_{m,k}(η)`: the Gamma quotients and the reflection formula
`Γ(z) Γ(1 − z) = π/sin πz`. -/
theorem betaHalf_mul_funkHeckeCoefficient_im_cpow (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : 0 < α)
    (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) :=
  betaHalf_mul_funkHeckeCoefficient_im_cpow_of_eq_Gamma hn k hαk hαk'
    (funkHeckeCoefficient_re_cpow_eq_Gamma hn k hα hαk)
    (funkHeckeCoefficient_im_cpow_eq_Gamma hn k hα hαk)

end CliffordAnalysis

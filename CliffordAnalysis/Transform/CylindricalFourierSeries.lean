/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourierKummer
public import ClassicalAnalysis.SpecialFunctions.CylindricalSpectrumGamma

/-!
# The Gamma series of the cylindrical Fourier spectrum

The series displays of [BDeSS09b, §6.3] (pp. 87–94) between the Funk–Hecke step and the closed
forms that [BDeSS10b] and [BDeSS08] did not state:

* §6.3.3 A), p. 87, "(6.7) becomes": the series of `e^{−|x|²/2} P_k`, `k` even, with the radial and
  angular integrals evaluated by `∫₀^∞ e^{−r²/2} r^N dr` and (6.8)
  (`cylFourier_gaussMonogenic_even_gamma_series`);
* §6.3.3 B), p. 88, `k` odd: the series with the integrals
  (`cylFourier_gaussMonogenic_odd_series_integrals`), with the integrals evaluated
  (`cylFourier_gaussMonogenic_odd_gamma_series`) and simplified by the duplication formula
  (`cylFourier_gaussMonogenic_odd_series`, through `cylSpectrum_odd_series_coeff`);
* §6.3.5 B), pp. 93–94, `k` odd: the series of `H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}` with
  `₂F₁(−p, (k + 2ℓ + m + 1)/2; m/2 + k; 2)` (`cylFourier_hermiteLaguerre_odd_series`), after
  `ℓ' = ℓ − (k − 1)/2` (`cylFourier_hermiteLaguerre_odd_series_shift`) and with the `₂F₁` written out
  and the sum and series exchanged (`cylFourier_hermiteLaguerre_odd_double_sum`).

The sums over `ℓ ≥ k/2` (resp. `ℓ ≥ (k − 1)/2`) are written over `ℓ = n + j`, `k = 2j` (resp.
`k = 2j + 1`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Finset Polynomial
open scoped RealInnerProductSpace Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## §6.3.3 A): `k` even -/

/-- **[BDeSS09b, §6.3.3 A)], p. 87**, "(6.7) becomes", `k = 2j` even, `m ≥ 3`:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = k!(m − 3)!/(k + m − 3)! (2π)^{−m/2} 2π^{(m−1)/2}/Γ((m − 1)/2)
∑_{ℓ ≥ k/2} (−1)^ℓ/(2ℓ)! ρ^{2ℓ} 2^{(k+m+2ℓ−2)/2} Γ((k + m + 2ℓ)/2) √π 2^{2ℓ+m−2}
Γ((2ℓ + m − 1)/2)² Γ(k + m − 2) Γ((2ℓ + m)/2) Γ((m − 1)/2) Γ(ℓ + 1) / (k! Γ(m − 2) Γ(2ℓ + m − 1)
Γ((−k + 1)/2) Γ((k + m − 1)/2) Γ((2ℓ + m + k)/2) Γ((2ℓ + 2 − k)/2)) P_k(η)`, the series converging
(`ℓ = n + j`). -/
theorem cylFourier_gaussMonogenic_even_gamma_series (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Summable (fun n : ℕ => (-1) ^ (n + j) / ((2 * (n + j)).factorial : ℝ) * ρ ^ (2 * (n + j)) *
        (2 ^ (((k : ℝ) + m + 2 * ((n + j : ℕ) : ℝ) - 2) / 2) *
          Gamma (((k : ℝ) + m + 2 * ((n + j : ℕ) : ℝ)) / 2)) *
        (√π * 2 ^ (2 * ((n + j : ℕ) : ℝ) + m - 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + m - 1) / 2) ^ 2 * Gamma ((k : ℝ) + m - 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + m) / 2) * Gamma (((m : ℝ) - 1) / 2) *
            Gamma (((n + j : ℕ) : ℝ) + 1) /
          ((k.factorial : ℝ) * Gamma ((m : ℝ) - 2) * Gamma (2 * ((n + j : ℕ) : ℝ) + m - 1) *
            Gamma ((-(k : ℝ) + 1) / 2) * Gamma (((k : ℝ) + m - 1) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + m + k) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + 2 - k) / 2)))) ∧
    cylFourier m (gaussMonogenic P) (ρ • η) =
      ((k.factorial * (m - 3).factorial : ℕ) / ((k + m - 3).factorial : ℝ) *
        fourierBesselConst m * cylSphereArea m *
        ∑' n : ℕ, (-1) ^ (n + j) / ((2 * (n + j)).factorial : ℝ) * ρ ^ (2 * (n + j)) *
          (2 ^ (((k : ℝ) + m + 2 * ((n + j : ℕ) : ℝ) - 2) / 2) *
            Gamma (((k : ℝ) + m + 2 * ((n + j : ℕ) : ℝ)) / 2)) *
          (√π * 2 ^ (2 * ((n + j : ℕ) : ℝ) + m - 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m - 1) / 2) ^ 2 * Gamma ((k : ℝ) + m - 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m) / 2) * Gamma (((m : ℝ) - 1) / 2) *
              Gamma (((n + j : ℕ) : ℝ) + 1) /
            ((k.factorial : ℝ) * Gamma ((m : ℝ) - 2) * Gamma (2 * ((n + j : ℕ) : ℝ) + m - 1) *
              Gamma ((-(k : ℝ) + 1) / 2) * Gamma (((k : ℝ) + m - 1) / 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m + k) / 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + 2 - k) / 2)))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  subst hk
  obtain ⟨hS, hF⟩ := cylFourier_gaussMonogenic_even_gegenbauer hm (even_two_mul j) hP hη hρ
  have hzero : ∀ l ∈ range j, (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + 2 * j + m - 1)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
        (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t = 0 := fun l hl => by
    rw [integral_even_angular_eq_zero hm (Finset.mem_range.1 hl), mul_zero]
  have hsum := hS.summable.sum_add_tsum_nat_add j
  rw [Finset.sum_eq_zero hzero, zero_add] at hsum
  refine ⟨?_, ?_⟩
  · refine ((summable_nat_add_iff j).2 hS.summable).congr fun n => ?_
    rw [even_gamma_term hm j (n + j) ρ]
  · rw [hF, ← hsum]
    congr 1
    simp only [even_gamma_term hm j]
    ring

/-! ## §6.3.3 B): `k` odd -/

/-- **[BDeSS09b, §6.3.3 B)], p. 88**, `k = 2j + 1` odd, `m ≥ 3`, the series of the sinc expansion
(6.6): `𝓕_cyl[e^{−|x|²/2} P_k](ρη) = −k!(m − 2)!/(k + m − 2)! A_{m−1}/(2π)^{m/2} ρ P_k(η)
∑_ℓ (−1)^ℓ ρ^{2ℓ}/(2ℓ + 1)! (∫₀^∞ e^{−r²/2} r^{2ℓ+k+m} dr)
(∫_{−1}^{1} (1 − t²)^{(2ℓ+m−1)/2} C_{k−1}^{m/2}(t) dt)` (`P_k(ξ)/|ξ|^{k−1} = ρ P_k(η)`), the series
converging. -/
theorem cylFourier_gaussMonogenic_odd_series_integrals (hm : 3 ≤ m) {k j : ℕ}
    (hk : k = 2 * j + 1) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {η : E} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t)
      (∑' l : ℕ, (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t) ∧
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (-(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        cylSphereArea m * fourierBesselConst m * ρ *
        ∑' l : ℕ, (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
          (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m)) *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
            (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  subst hk
  rw [show 2 * j + 1 - 1 = 2 * j by omega]
  set C : ℝ → ℝ := fun t => (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t with hC
  have hFi : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t) volume
      (-1) 1 :=
    (intervalIntegrable_gegenbauerWeight (by linarith)).mul_continuousOn
      (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).continuous.continuousOn
  have hS := hasSum_integral_sinc_series hFi (2 * j + 1 + m) ρ
  have hterm : ∀ l : ℕ, (-1) ^ l / ((2 * l + 1).factorial : ℝ) * ρ ^ (2 * l) *
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + (2 * j + 1 + m))) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t) =
      (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + (2 * j + 1) + m)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t := fun l => by
    have hI : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t) =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      simp only [hC]
      rw [← mul_assoc, one_sub_sq_pow_mul_rpow ht (by linarith),
        show ((m : ℝ) - 1) / 2 + l = (2 * (l : ℝ) + m - 1) / 2 by ring]
    rw [hI, show 2 * l + (2 * j + 1 + m) = 2 * l + (2 * j + 1) + m by ring]
    ring
  simp only [hterm] at hS
  refine ⟨hS.summable.hasSum, ?_⟩
  have hint : (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * j + 1 + m) *
      ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
        ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * C t)) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * j + 1 + m) *
        ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) *
            (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t := by
    congr 1; funext r; congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hC]; ring
  rw [cylFourier_gaussMonogenic_odd_gegenbauer hm (odd_two_mul_add_one j) hP hη hρ,
    show 2 * j + 1 - 1 = 2 * j by omega, ← hint, ← hS.tsum_eq]

/-- **[BDeSS09b, §6.3.3 B)], p. 88**, `k = 2j + 1` odd, `m ≥ 3`, the integrals evaluated:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = −k!(m − 2)!/(k + m − 2)! (2π)^{−m/2} 2π^{(m−1)/2}/Γ((m − 1)/2)
ρ P_k(η) ∑_{ℓ ≥ (k−1)/2} (−1)^ℓ ρ^{2ℓ}/(2ℓ + 1)! 2^{(2ℓ+k+m−1)/2} Γ((2ℓ + k + m + 1)/2)
√π 2^{2ℓ+m} Γ((2ℓ + m + 1)/2)² Γ(k + m − 1) Γ((2ℓ + m + 2)/2) Γ((m + 1)/2) ℓ! / ((k − 1)! Γ(m)
Γ(2ℓ + m + 1) Γ((−k + 2)/2) Γ((k + m)/2) Γ((2ℓ + m + 1 + k)/2) Γ((2ℓ − k + 3)/2))`, the series
converging (`ℓ = n + j`, `P_k(ξ)/|ξ|^{k−1} = ρ P_k(η)`). -/
theorem cylFourier_gaussMonogenic_odd_gamma_series (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : E}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Summable (fun n : ℕ => (-1) ^ (n + j) * ρ ^ (2 * (n + j)) /
        ((2 * (n + j) + 1).factorial : ℝ) *
        (2 ^ ((2 * ((n + j : ℕ) : ℝ) + k + m - 1) / 2) *
          Gamma ((2 * ((n + j : ℕ) : ℝ) + k + m + 1) / 2)) *
        (√π * 2 ^ (2 * ((n + j : ℕ) : ℝ) + m) * Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 1) / 2) ^ 2 *
            Gamma ((k : ℝ) + m - 1) * Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 2) / 2) *
            Gamma (((m : ℝ) + 1) / 2) * ((n + j).factorial : ℝ) /
          (((k - 1).factorial : ℝ) * Gamma (m : ℝ) * Gamma (2 * ((n + j : ℕ) : ℝ) + m + 1) *
            Gamma ((-(k : ℝ) + 2) / 2) * Gamma (((k : ℝ) + m) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 1 + k) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) - k + 3) / 2)))) ∧
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (-(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        fourierBesselConst m * cylSphereArea m * ρ *
        ∑' n : ℕ, (-1) ^ (n + j) * ρ ^ (2 * (n + j)) / ((2 * (n + j) + 1).factorial : ℝ) *
          (2 ^ ((2 * ((n + j : ℕ) : ℝ) + k + m - 1) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + k + m + 1) / 2)) *
          (√π * 2 ^ (2 * ((n + j : ℕ) : ℝ) + m) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 1) / 2) ^ 2 *
              Gamma ((k : ℝ) + m - 1) * Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 2) / 2) *
              Gamma (((m : ℝ) + 1) / 2) * ((n + j).factorial : ℝ) /
            (((k - 1).factorial : ℝ) * Gamma (m : ℝ) * Gamma (2 * ((n + j : ℕ) : ℝ) + m + 1) *
              Gamma ((-(k : ℝ) + 2) / 2) * Gamma (((k : ℝ) + m) / 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 1 + k) / 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) - k + 3) / 2)))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  obtain ⟨hS, hF⟩ := cylFourier_gaussMonogenic_odd_series_integrals hm hk hP hη hρ
  subst hk
  rw [show 2 * j + 1 - 1 = 2 * j by omega] at hS hF ⊢
  have hzero : ∀ l ∈ range j, (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + (2 * j + 1) + m)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
        (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t = 0 := fun l hl => by
    have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have h := integral_odd_angular_eq_zero hm (Finset.mem_range.1 hl)
    have hI : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
        (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [← mul_assoc, one_sub_sq_pow_mul_rpow ht (by linarith),
        show ((m : ℝ) - 1) / 2 + l = (2 * (l : ℝ) + m - 1) / 2 by ring]
    rw [hI, h, mul_zero]
  have hsum := hS.summable.sum_add_tsum_nat_add j
  rw [Finset.sum_eq_zero hzero, zero_add] at hsum
  refine ⟨?_, ?_⟩
  · refine ((summable_nat_add_iff j).2 hS.summable).congr fun n => ?_
    rw [odd_gamma_term hm j (n + j) ρ]
  · rw [hF, ← hsum]
    congr 1
    simp only [odd_gamma_term hm j]
    ring

/-- **[BDeSS09b, §6.3.3 B)], p. 88**, `k = 2j + 1` odd, `m ≥ 3`, the simplified series:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = √(2π) 2^{k/2}/(Γ(−k/2) Γ((k + m)/2)) P_k(ξ)
∑_{ℓ ≥ (k−1)/2} (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ + m + 1)/2)/((2ℓ + 1)! Γ((2ℓ − k + 3)/2)) |ξ|^{2ℓ−k+1}`
(`ℓ = j + n`, `|ξ|^{2ℓ−k+1} = |ξ|^{2n}`). -/
theorem cylFourier_gaussMonogenic_odd_series (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : E) :
    cylFourier m (gaussMonogenic P) ξ =
      (√(2 * π) * 2 ^ ((k : ℝ) / 2) / (Gamma (-(k : ℝ) / 2) * Gamma (((k : ℝ) + m) / 2)) *
        ∑' n : ℕ, (-1) ^ (j + n) * 2 ^ (j + n) * ((j + n) ! : ℝ) *
          Gamma ((2 * ((j + n : ℕ) : ℝ) + m + 1) / 2) /
          (((2 * (j + n) + 1) ! : ℝ) * Gamma ((2 * ((j + n : ℕ) : ℝ) - k + 3) / 2)) *
          ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  subst hk
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  rw [cylFourier_gaussMonogenic_odd_kummer hm hP hη hρ, cliffordC_realize_smul hPh, smul_smul,
    norm_smul, Real.norm_of_nonneg hρ, hη, mul_one]
  congr 1
  rw [kummerM, ← tsum_mul_left, ← tsum_neg, ← tsum_mul_left, ← tsum_mul_right]
  congr 1
  funext n
  have hc := cylSpectrum_odd_series_coeff hm j n
  rw [show (-ρ ^ 2 / 2) ^ n = (-1 / 2) ^ n * ρ ^ (2 * n) by rw [pow_mul, ← mul_pow]; ring]
  linear_combination (-(ρ ^ (2 * j + 1) * ρ ^ (2 * n))) * hc

/-! ## §6.3.5 B): `H_{2p,k}`, `k` odd -/

/-- **[BDeSS09b, §6.3.5 B)], p. 93**, `k = 2j + 1` odd, `m ≥ 3`:
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = √(2π) 2^{p+k/2} Γ(m/2 + k + p)/(Γ(−k/2)
Γ((k + m)/2) Γ(m/2 + k)) P_k(ξ) ∑_{ℓ ≥ (k−1)/2} (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ + m + 1)/2)/((2ℓ + 1)!
Γ((2ℓ + 3 − k)/2)) ₂F₁(−p, (k + 2ℓ + m + 1)/2; m/2 + k; 2) |ξ|^{2ℓ+1−k}` (`ℓ = j + n`). -/
theorem cylFourier_hermiteLaguerre_odd_series (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (√(2 * π) * 2 ^ ((p : ℝ) + (k : ℝ) / 2) * Gamma ((m : ℝ) / 2 + k + p) /
          (Gamma (-(k : ℝ) / 2) * Gamma (((k : ℝ) + m) / 2) * Gamma ((m : ℝ) / 2 + k)) *
        ∑' n : ℕ, (-1) ^ (j + n) * 2 ^ (j + n) * ((j + n) ! : ℝ) *
          Gamma ((2 * ((j + n : ℕ) : ℝ) + m + 1) / 2) /
          (((2 * (j + n) + 1) ! : ℝ) * Gamma ((2 * ((j + n : ℕ) : ℝ) - k + 3) / 2)) *
          terminating2F1 p (((k : ℝ) + 2 * ((j + n : ℕ) : ℝ) + m + 1) / 2) ((m : ℝ) / 2 + k) 2 *
          ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  subst hk
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  obtain ⟨ρ, η, hρ, hη, rfl⟩ := exists_eq_smul_unit (by omega) ξ
  have hc : (0 : ℝ) < 2 * j + 1 + (m : ℝ) / 2 := by positivity
  have e1 : (m : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ) - 1 = 2 * j + 1 + (m : ℝ) / 2 - 1 := by
    push_cast; ring
  have hS := hasSum_cylOddProfile hm j (hermiteLaguerre (2 * j + 1 + (m : ℝ) / 2 - 1) p) ρ
  rw [e1, cylFourier_gaussRadialMonogenic_odd_funkHecke (by omega) (odd_two_mul_add_one j) hP _
    hη hρ, cliffordC_realize_smul hPh, smul_smul, norm_smul, Real.norm_of_nonneg hρ, hη, mul_one,
    ← hS.tsum_eq]
  have e2 : (m : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ) = 2 * j + 1 + (m : ℝ) / 2 := by push_cast; ring
  have e3 : (m : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ) + p = 2 * j + 1 + (m : ℝ) / 2 + p := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ ((p : ℝ) + ((2 * j + 1 : ℕ) : ℝ) / 2) =
      2 ^ p * 2 ^ (((2 * j + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.rpow_add two_pos, Real.rpow_natCast]
  rw [e3, e2, Gamma_add_nat_eq_ascPochhammer_mul hc, h2]
  have hGc := (Real.Gamma_pos_of_pos hc).ne'
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr (fun n : ℕ => ?_)
  have hcoef := cylSpectrum_odd_series_coeff hm j n
  rw [radialFactor_hermiteLaguerre hc,
    show (((2 * j + 1 : ℕ) : ℝ) + 2 * ((j + n : ℕ) : ℝ) + m + 1) / 2 =
      (n : ℝ) + (2 * j + 1 + (m : ℝ) / 2) by push_cast; ring,
    show (-ρ ^ 2 / 2) ^ n = (-1 / 2) ^ n * ρ ^ (2 * n) by rw [pow_mul, ← mul_pow]; ring]
  set Γc := Gamma (2 * j + 1 + (m : ℝ) / 2)
  set A := (ascPochhammer ℝ p).eval (2 * j + 1 + (m : ℝ) / 2)
  set T := terminating2F1 p ((n : ℝ) + (2 * j + 1 + (m : ℝ) / 2)) (2 * j + 1 + (m : ℝ) / 2) 2
  rw [show √(2 * π) * (2 ^ p * 2 ^ (((2 * j + 1 : ℕ) : ℝ) / 2)) * (A * Γc) /
      (Gamma (-((2 * j + 1 : ℕ) : ℝ) / 2) * Gamma ((((2 * j + 1 : ℕ) : ℝ) + m) / 2) * Γc) =
      2 ^ p * A * (√(2 * π) * 2 ^ (((2 * j + 1 : ℕ) : ℝ) / 2) /
        (Gamma (-((2 * j + 1 : ℕ) : ℝ) / 2) * Gamma ((((2 * j + 1 : ℕ) : ℝ) + m) / 2))) by
      field_simp]
  linear_combination (-(ρ ^ (2 * j + 1) * 2 ^ p * A * T * ρ ^ (2 * n))) * hcoef

/-- The series of p. 93 after `ℓ' = ℓ − (k − 1)/2`, `k = 2j + 1`:
`… = √(2π) (−1)^{(k−1)/2} 2^{p+k−1/2} Γ(m/2 + k + p)/(Γ(−k/2) Γ((k + m)/2) Γ(m/2 + k)) P_k(ξ)
∑_{ℓ'} (−2)^{ℓ'} (ℓ' + k/2 − 1/2)! Γ((2ℓ' + k + m)/2)/((2ℓ' + k)! ℓ'!)
₂F₁(−p, (2ℓ' + 2k + m)/2; m/2 + k; 2) |ξ|^{2ℓ'}`. -/
theorem cylFourier_hermiteLaguerre_odd_series_shift (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (√(2 * π) * (-1) ^ j * 2 ^ ((p : ℝ) + k - 1 / 2) * Gamma ((m : ℝ) / 2 + k + p) /
          (Gamma (-(k : ℝ) / 2) * Gamma (((k : ℝ) + m) / 2) * Gamma ((m : ℝ) / 2 + k)) *
        ∑' n : ℕ, (-2) ^ n * ((n + j)! : ℝ) * Gamma ((2 * (n : ℝ) + k + m) / 2) /
          (((2 * n + k)! : ℝ) * (n ! : ℝ)) *
          terminating2F1 p ((2 * (n : ℝ) + 2 * k + m) / 2) ((m : ℝ) / 2 + k) 2 * ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  rw [cylFourier_hermiteLaguerre_odd_series hm hk hP p ξ]
  subst hk
  congr 1
  have h : ∀ n : ℕ, (-1 : ℝ) ^ (j + n) * 2 ^ (j + n) * ((j + n)! : ℝ) *
      Gamma ((2 * ((j + n : ℕ) : ℝ) + m + 1) / 2) /
      (((2 * (j + n) + 1)! : ℝ) * Gamma ((2 * ((j + n : ℕ) : ℝ) - ((2 * j + 1 : ℕ) : ℝ) + 3) / 2)) *
      terminating2F1 p ((((2 * j + 1 : ℕ) : ℝ) + 2 * ((j + n : ℕ) : ℝ) + m + 1) / 2)
        ((m : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ)) 2 * ‖ξ‖ ^ (2 * n) =
      (-2) ^ j * ((-2) ^ n * ((n + j)! : ℝ) *
        Gamma ((2 * (n : ℝ) + ((2 * j + 1 : ℕ) : ℝ) + m) / 2) /
        (((2 * n + (2 * j + 1))! : ℝ) * (n ! : ℝ)) *
        terminating2F1 p ((2 * (n : ℝ) + 2 * ((2 * j + 1 : ℕ) : ℝ) + m) / 2)
          ((m : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ)) 2 * ‖ξ‖ ^ (2 * n)) := fun n => by
    rw [show (2 * ((j + n : ℕ) : ℝ) - ((2 * j + 1 : ℕ) : ℝ) + 3) / 2 = (n : ℝ) + 1 by
        push_cast; ring,
      Real.Gamma_nat_eq_factorial, show 2 * (j + n) + 1 = 2 * n + (2 * j + 1) by ring,
      show (2 * ((j + n : ℕ) : ℝ) + m + 1) / 2 = (2 * (n : ℝ) + ((2 * j + 1 : ℕ) : ℝ) + m) / 2 by
        push_cast; ring,
      show ((((2 * j + 1 : ℕ) : ℝ) + 2 * ((j + n : ℕ) : ℝ) + m + 1) / 2) =
        (2 * (n : ℝ) + 2 * ((2 * j + 1 : ℕ) : ℝ) + m) / 2 by push_cast; ring,
      show j + n = n + j by ring, pow_add, pow_add,
      show (-2 : ℝ) ^ j = (-1) ^ j * 2 ^ j by rw [← mul_pow]; norm_num,
      show (-2 : ℝ) ^ n = (-1) ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring
  have h2 : (2 : ℝ) ^ ((p : ℝ) + ((2 * j + 1 : ℕ) : ℝ) - 1 / 2) =
      2 ^ ((p : ℝ) + ((2 * j + 1 : ℕ) : ℝ) / 2) * 2 ^ j := by
    rw [← Real.rpow_natCast 2 j, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  rw [tsum_congr h, tsum_mul_left, h2,
    show (-2 : ℝ) ^ j = (-1) ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
  ring

/-- **[BDeSS09b, §6.3.5 B)], p. 94**, `k = 2j + 1` odd, `m ≥ 3`, after `ℓ' = ℓ − (k − 1)/2`, writing
the `₂F₁` as a sum and exchanging the sum and series:
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = √(2π) (−1)^{(k−1)/2} 2^{p+k−1/2} Γ(m/2 + k + p)/
(Γ(−k/2) Γ((k + m)/2)) P_k(ξ) ∑_{u ≤ p} C(p, u) (−2)ᵘ/Γ(m/2 + k + u) ∑_ℓ (−2)^ℓ (ℓ + k/2 − 1/2)!
Γ((2ℓ + k + m)/2) Γ((2ℓ + 2k + m + 2u)/2)/((2ℓ + k)! ℓ! Γ((2ℓ + 2k + m)/2)) |ξ|^{2ℓ}`. -/
theorem cylFourier_hermiteLaguerre_odd_double_sum (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : E) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (√(2 * π) * (-1) ^ j * 2 ^ ((p : ℝ) + k - 1 / 2) * Gamma ((m : ℝ) / 2 + k + p) /
          (Gamma (-(k : ℝ) / 2) * Gamma (((k : ℝ) + m) / 2)) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u / Gamma ((m : ℝ) / 2 + k + u) *
          ∑' n : ℕ, (-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * n + k + m) / 2) *
            Gamma ((2 * n + 2 * k + m + 2 * u) / 2) /
            (((2 * n + k)! : ℝ) * (n ! : ℝ) * Gamma ((2 * n + 2 * k + m) / 2)) *
            ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : (0 : ℝ) < (m : ℝ) / 2 + k := by positivity
  have hGc := (Gamma_pos_of_pos hc).ne'
  rw [cylFourier_hermiteLaguerre_odd_series_shift hm hk hP p ξ]
  congr 1
  have hT : ∀ n : ℕ, (-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * (n : ℝ) + k + m) / 2) /
      (((2 * n + k)! : ℝ) * (n ! : ℝ)) *
      terminating2F1 p ((2 * (n : ℝ) + 2 * k + m) / 2) ((m : ℝ) / 2 + k) 2 * ‖ξ‖ ^ (2 * n) =
      ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u * Gamma ((m : ℝ) / 2 + k) /
        Gamma ((m : ℝ) / 2 + k + u) *
        ((-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * n + k + m) / 2) *
          Gamma ((2 * n + 2 * k + m + 2 * u) / 2) /
          (((2 * n + k)! : ℝ) * (n ! : ℝ) * Gamma ((2 * n + 2 * k + m) / 2)) *
          ‖ξ‖ ^ (2 * n)) := fun n => by
    have hb : (0 : ℝ) < (2 * (n : ℝ) + 2 * k + m) / 2 := by positivity
    have hGb := (Gamma_pos_of_pos hb).ne'
    rw [terminating2F1_eq_sum_Gamma p hb hc, mul_sum, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [show (2 * (n : ℝ) + 2 * k + m) / 2 + u = (2 * n + 2 * k + m + 2 * u) / 2 by ring,
      show (-2 : ℝ) ^ u = (-1) ^ u * 2 ^ u by rw [← mul_pow]; norm_num]
    field_simp
  have hS : ∀ u ∈ range (p + 1), Summable fun n : ℕ => (p.choose u : ℝ) * (-2) ^ u *
      Gamma ((m : ℝ) / 2 + k) / Gamma ((m : ℝ) / 2 + k + u) *
      ((-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * n + k + m) / 2) *
        Gamma ((2 * n + 2 * k + m + 2 * u) / 2) /
        (((2 * n + k)! : ℝ) * (n ! : ℝ) * Gamma ((2 * n + 2 * k + m) / 2)) * ‖ξ‖ ^ (2 * n)) :=
    fun u _ => ((hasSum_cylSpectrum_odd_closed (by omega) hk u ‖ξ‖).summable.mul_left _)
  rw [tsum_congr hT, Summable.tsum_finsetSum hS]
  simp_rw [tsum_mul_left]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  field_simp

end CliffordAnalysis

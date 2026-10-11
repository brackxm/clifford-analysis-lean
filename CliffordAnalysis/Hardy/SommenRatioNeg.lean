/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.PlaneWaveCauchyTypeNeg

/-!
# Theorem 4.3.1 of DSS92 in its own range

[DSS92, III.4.3, Theorem 4.3.1, pp. 341–343] identifies, for `−1 < Re α < 0`, the plane-wave
integrals `C^±_α(Pₖ)` with the Cauchy type integrals `Λ^±_η`, `η = α + k + n − 1`, for every `k`.
`Hardy/PlaneWaveCauchyTypeNeg.lean` has every window `k − 1 < α < k`, so for `−1 < α < 0` only
`k = 0`: Sommen's ratio was proved through Gamma quotients whose arguments turn negative for
`k ≥ 2`. Here, for real `−1 < α < 0` and every `k`:

* `sommen_core` — `−N_k sin π(α + k) Γ((k−α)/2) Γ((α+k+2)/2) =
  N'_k (1 + cos π(α + k)) Γ((k−α+1)/2) Γ((α+k+1)/2)`, `N_k = ∏_{i<k} (α + 1 + 2i − k)`,
  `N'_k = ∏_{i<k} (α + 2 + 2i − k)` (`sommenProd`): all Gamma arguments are positive, the step
  `k → k + 2` is `Γ(x + 1) = x Γ(x)` with `N_{k+2} = (α − 1 − k)(α + 1 + k) N_k`
  (`sommenProd_add_two`), and `k = 0, 1` are the reflection formula `Γ(z) Γ(1 − z) = π/sin πz`;
* `betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg` — **Sommen's ratio**
  `σ(η + 1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α)`, from the closed forms (4.17) for `α > −1`
  (`Hardy/GenPowerPlaneWaveConstantsNeg.lean`);
* `planeWaveIntegral_cpow_eq_genPowerIntegral_of_neg`,
  `planeWaveIntegral_cpow_eq_genPowerIntegralNeg_of_neg` — **Theorem 4.3.1**:
  `C_α(Pₖ) = ±λ_k(Re t^α)/σ(η + 1) · Λ^±_η` on `±x₀ > 0`, the proof of the windows verbatim.

See the reference key in `references.md`.
-/

noncomputable section

open Real Set Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

/-- `∏_{i<k} (c + 2i − k)`. -/
def sommenProd (c : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (c + 2 * i - k)

/-- `∏_{i<k+2} (c + 2i − (k + 2)) = (c − k − 2)(c + k) ∏_{i<k} (c + 2i − k)`. -/
theorem sommenProd_add_two (c : ℝ) (k : ℕ) :
    sommenProd c (k + 2) = (c - k - 2) * (c + k) * sommenProd c k := by
  simp only [sommenProd]
  rw [Finset.prod_range_succ, Finset.prod_range_succ']
  have h : ∏ i ∈ Finset.range k, (c + 2 * ((i + 1 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ)) =
      ∏ i ∈ Finset.range k, (c + 2 * i - k) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  rw [h]
  push_cast
  ring

/-- **The core of Sommen's ratio**, `−1 < α < 0`, every `k`:
`−N_k sin π(α + k) Γ((k−α)/2) Γ((α+k+2)/2) = N'_k (1 + cos π(α + k)) Γ((k−α+1)/2) Γ((α+k+1)/2)`,
`N_k = ∏_{i<k} (α + 1 + 2i − k)`, `N'_k = ∏_{i<k} (α + 2 + 2i − k)`. -/
theorem sommen_core {α : ℝ} (hα : -1 < α) (hα0 : α < 0) (k : ℕ) :
    -sommenProd (α + 1) k * Real.sin (π * (α + k)) * (Gamma ((k - α) / 2) *
        Gamma ((α + k + 2) / 2)) =
      sommenProd (α + 2) k * (1 + Real.cos (π * (α + k))) * (Gamma ((k - α + 1) / 2) *
        Gamma ((α + k + 1) / 2)) := by
  set θ : ℝ := π * α / 2 with hθ
  have hsθ : Real.sin θ < 0 := by
    refine Real.sin_neg_of_neg_of_neg_pi_lt (by
      simp only [θ]; nlinarith [Real.pi_pos]) (by simp only [θ]; nlinarith [Real.pi_pos])
  have hcθ : 0 < Real.cos θ := by
    refine Real.cos_pos_of_mem_Ioo ⟨by simp only [θ]; nlinarith [Real.pi_pos], by
      simp only [θ]; nlinarith [Real.pi_pos]⟩
  have hsin2 : Real.sin (π * α) = 2 * Real.sin θ * Real.cos θ := by
    rw [show π * α = 2 * θ by simp only [θ]; ring, Real.sin_two_mul]
  have hcos2 : Real.cos (π * α) = 2 * Real.cos θ ^ 2 - 1 := by
    rw [show π * α = 2 * θ by simp only [θ]; ring, Real.cos_two_mul]
  -- `Γ((1−α)/2) Γ((1+α)/2) = π / cos θ`
  have r2 : Gamma ((1 - α) / 2) * Gamma ((α + 1) / 2) = π / Real.cos θ := by
    rw [show (α + 1) / 2 = 1 - (1 - α) / 2 by ring, Gamma_mul_Gamma_one_sub,
      show π * ((1 - α) / 2) = π / 2 - θ by simp only [θ]; ring, Real.sin_pi_div_two_sub]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · -- `k = 0`
      have r1 : Gamma (-α / 2) * Gamma ((α + 2) / 2) = π / -Real.sin θ := by
        rw [show (α + 2) / 2 = 1 - (-α / 2) by ring, Gamma_mul_Gamma_one_sub,
          show π * (-α / 2) = -θ by simp only [θ]; ring, Real.sin_neg]
      simp only [sommenProd, Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero,
        zero_sub]
      rw [show (-α + 1) / 2 = (1 - α) / 2 by ring, r1, r2, hsin2, hcos2]
      have hs0 := hsθ.ne
      have hc0 := hcθ.ne'
      field_simp
      ring
    · -- `k = 1`
      have r1 : Gamma ((2 - α) / 2) * Gamma ((α + 2) / 2) = α / 2 * (π / Real.sin θ) := by
        rw [show (α + 2) / 2 = α / 2 + 1 by ring, Gamma_add_one (by linarith),
          show (2 - α) / 2 = 1 - α / 2 by ring, ← mul_assoc, mul_comm (Gamma (1 - α / 2)),
          mul_assoc, mul_comm (Gamma (1 - α / 2)), Gamma_mul_Gamma_one_sub,
          show π * (α / 2) = θ by simp only [θ]; ring]
      have r3 : Gamma ((α + 3) / 2) = (α + 1) / 2 * Gamma ((α + 1) / 2) := by
        rw [show (α + 3) / 2 = (α + 1) / 2 + 1 by ring, Gamma_add_one (by linarith)]
      simp only [sommenProd, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, mul_zero,
        add_zero, Nat.cast_one, zero_add]
      rw [show (1 - α + 1) / 2 = (2 - α) / 2 by ring, show (α + 1 + 2) / 2 = (α + 3) / 2 by ring,
        show (α + 1 + 1) / 2 = (α + 2) / 2 by ring, show π * (α + 1) = π * α + π by ring,
        Real.sin_add_pi, Real.cos_add_pi, r3, r1]
      have r2' : Gamma ((1 - α) / 2) * ((α + 1) / 2 * Gamma ((α + 1) / 2)) =
          (α + 1) / 2 * (π / Real.cos θ) := by rw [← r2]; ring
      rw [r2', hsin2, hcos2]
      have hs0 := hsθ.ne
      have hc0 := hcθ.ne'
      field_simp
      linear_combination (2 * α + 2 * α ^ 2) * Real.sin_sq_add_cos_sq θ
    · -- `k + 2`
      have h := ih k (by omega)
      rw [sommenProd_add_two, sommenProd_add_two]
      set K : ℝ := (k : ℝ) with hK
      have hk : (0 : ℝ) ≤ K := k.cast_nonneg
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = K + 2 := by push_cast; ring
      rw [hcast]
      have g1 : Gamma ((K + 2 - α) / 2) = (K - α) / 2 * Gamma ((K - α) / 2) := by
        rw [show (K + 2 - α) / 2 = (K - α) / 2 + 1 by ring, Gamma_add_one (by linarith)]
      have g2 : Gamma ((α + (K + 2) + 2) / 2) = (α + K + 2) / 2 * Gamma ((α + K + 2) / 2) := by
        rw [show (α + (K + 2) + 2) / 2 = (α + K + 2) / 2 + 1 by ring, Gamma_add_one (by linarith)]
      have g3 : Gamma ((K + 2 - α + 1) / 2) = (K - α + 1) / 2 * Gamma ((K - α + 1) / 2) := by
        rw [show (K + 2 - α + 1) / 2 = (K - α + 1) / 2 + 1 by ring, Gamma_add_one (by linarith)]
      have g4 : Gamma ((α + (K + 2) + 1) / 2) = (α + K + 1) / 2 * Gamma ((α + K + 1) / 2) := by
        rw [show (α + (K + 2) + 1) / 2 = (α + K + 1) / 2 + 1 by ring, Gamma_add_one (by linarith)]
      have ts : Real.sin (π * (α + (K + 2))) = Real.sin (π * (α + K)) := by
        rw [show π * (α + (K + 2)) = π * (α + K) + 2 * π by ring, Real.sin_add_two_pi]
      have tc : Real.cos (π * (α + (K + 2))) = Real.cos (π * (α + K)) := by
        rw [show π * (α + (K + 2)) = π * (α + K) + 2 * π by ring, Real.cos_add_two_pi]
      rw [g1, g2, g3, g4, ts, tc]
      linear_combination ((α - 1 - K) * (α + 1 + K) * (K - α) * (α + K + 2) / 4) * h

/-- **Sommen's ratio for `−1 < α < 0`, every `k`** [Som88, p. 109; DSS92, III.4.3, Remarks 4.3.2
(1), (4.15), pp. 343, 345], `n ≥ 2`: `σ(η + 1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α)`,
`η = α + k + n − 1`, from the closed forms (4.17) and `sommen_core`, all Gamma arguments
positive. -/
theorem betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg (hn : 2 ≤ n) (k : ℕ) {α : ℝ}
    (hα : -1 < α) (hα0 : α < 0) :
    betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) := by
  rw [funkHeckeCoefficient_im_cpow_closedForm_of_neg_one_lt hn k hα,
    funkHeckeCoefficient_re_cpow_closedForm_of_neg_one_lt hn k hα]
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set D : ℝ := ∏ i ∈ Finset.range k, (α + 1 + i)
  have hD : 0 < D := Finset.prod_pos fun i _ => by
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    linarith
  have hP1 : ∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) / (α + 1 + i) =
      sommenProd (α + 1) k / D := by
    rw [Finset.prod_div_distrib]; rfl
  have hP2 : ∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) / (α + 1 + i) =
      sommenProd (α + 2) k / D := by
    rw [Finset.prod_div_distrib]; rfl
  rw [hP1, hP2]
  have hcore := sommen_core hα hα0 k
  simp only [betaHalf]
  rw [show ((n : ℝ) + 1) / 2 + k - (α + k + n + 1) / 2 = (k - α) / 2 by ring,
    show (α + k + n - 1 + 1) / 2 = (α + k + n) / 2 by ring,
    show ((n : ℝ) + 1) / 2 + k - (α + k + n) / 2 = (k - α + 1) / 2 by ring]
  have g1 := Gamma_pos_of_pos (show 0 < (α + k + n + 1) / 2 by linarith)
  have g2 := Gamma_pos_of_pos (show 0 < (α + k + n) / 2 by linarith)
  have g3 := Gamma_pos_of_pos (show 0 < ((n : ℝ) + 1) / 2 + k by linarith)
  field_simp
  rw [show (α + (k : ℝ)) * π = π * (α + k) by ring]
  linear_combination ((sphereMeasure (n - 1)).real univ * Gamma (((n : ℝ) - 1) / 2)) * hcore

/-! ## Theorem 4.3.1 in the source's range -/

/-- **The plane-wave integrals are Cauchy type integrals above the hyperplane** [Som88, Theorem 1,
p. 107; DSS92, III.4.3, Theorem 4.3.1, p. 341], `n ≥ 2`, `−1 < α < 0`, every `k`: on `x₀ > 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = λ_k(Re t^α)/σ(η + 1) · ∫₀^∞ t^η Eₖ(x₀ + t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_genPowerIntegral_of_neg (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hα0 : α < 0) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
        genPowerIntegral (α + k + n - 1) k M p)
      {p | 0 < p.1} := by
  set c := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  have hαk' : α < k := by have := k.cast_nonneg (α := ℝ); linarith
  have hσ := betaHalf_pos_of_lt_of_neg_one_lt (n := n) k hα hαk'
  have hratio := betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg hn k hα hα0
  have hη : -1 < α + k + n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hηn : α + k + n - 1 < n + 2 * k - 1 := by linarith
  have hPos : IsOpen {p : ℝ × EuclideanPoint n | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hC := (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) (sphereRestrictCoord n M)).mono
    (fun p (hp : 0 < p.1) => ne_of_gt hp)
  have hΛ : SmoothCKMonogenicOnNhd (fun p => (c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
      genPowerIntegral (α + k + n - 1) k M p) {p | 0 < p.1} :=
    ((smoothCKMonogenicOnNhd_genPowerIntegral (by omega) hM hη hηn).mono
      fun p (hp : 0 < p.1) hH => by have := hH.2; linarith).const_smul hPos _
  have hU := isOpen_genPowDomain_inter_pos (n := n)
  obtain ⟨p₀, hp₀⟩ := nonempty_genPowDomain_inter_pos (n := n) (by omega)
  have hloc : EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
          genPowerIntegral (α + k + n - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
    intro p hp
    rw [eqOn_planeWaveIntegral_cpow_genPower_of_gt_neg_one (by omega) hα hM hp]
    dsimp only
    rw [eqOn_genPowerIntegral (by omega) hM hη hηn hp.1]
    have e1 : α + k + n - n - 2 * k = α - k := by ring
    have e2 : α + k + n - 1 - n - 2 * k = α - k - 1 := by ring
    have e3 : α + k + n - 1 + 1 = α + k + n := by ring
    simp only [e1, e2, e3]
    have hs : funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) * c /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) := by
      rw [eq_div_iff hσ.ne', mul_comm]; exact hratio
    rw [hs, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ hσ.ne']
    congr 2
    ring
  have hev : planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M) =ᶠ[𝓝 _]
      fun p => (c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
          genPowerIntegral (α + k + n - 1) k M p :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) hloc
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hPos isPreconnected_fst_pos hC hΛ
    hp₀.2 hev

/-- **The plane-wave integrals are Cauchy type integrals below the hyperplane** [Som88, Theorem 1,
p. 107; DSS92, III.4.3, Theorem 4.3.1, p. 341], `n ≥ 2`, `−1 < α < 0`, every `k`: on `x₀ < 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = −λ_k(Re t^α)/σ(η + 1) · ∫₀^∞ t^η Eₖ(x₀ − t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_genPowerIntegralNeg_of_neg (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hα0 : α < 0) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
        genPowerIntegralNeg (α + k + n - 1) k M p)
      {p | p.1 < 0} := by
  set c := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  have hαk' : α < k := by have := k.cast_nonneg (α := ℝ); linarith
  have hσ := betaHalf_pos_of_lt_of_neg_one_lt (n := n) k hα hαk'
  have hratio := betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg hn k hα hα0
  have hη : -1 < α + k + n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hηn : α + k + n - 1 < n + 2 * k - 1 := by linarith
  have hNeg : IsOpen {p : ℝ × EuclideanPoint n | p.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hC := (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) (sphereRestrictCoord n M)).mono
    (fun p (hp : p.1 < 0) => ne_of_lt hp)
  have hΛ : SmoothCKMonogenicOnNhd (fun p => (-(c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
      genPowerIntegralNeg (α + k + n - 1) k M p) {p | p.1 < 0} :=
    ((smoothCKMonogenicOnNhd_genPowerIntegralNeg (by omega) hM hη hηn).mono
      fun p (hp : p.1 < 0) hH => by
        have := hH.2
        simp only [Prod.fst_neg] at this
        linarith).const_smul hNeg _
  have hU : IsOpen (axialDomain n genPowDomain ∩ {p : ℝ × EuclideanPoint n | p.1 < 0}) :=
    (isOpen_axialDomain isOpen_genPowDomain).inter hNeg
  obtain ⟨q₀, hq₀⟩ := nonempty_genPowDomain_inter_pos (n := n) (by omega)
  have hp₀ : ((-q₀.1, q₀.2) : ℝ × EuclideanPoint n) ∈
      axialDomain n genPowDomain ∩ {p | p.1 < 0} := by
    refine ⟨?_, show -q₀.1 < 0 by linarith [show 0 < q₀.1 from hq₀.2]⟩
    have h1 := hq₀.1
    rw [mem_axialDomain_genPowDomain] at h1 ⊢
    exact ⟨h1.1, by simpa [neg_sq] using h1.2⟩
  have hloc : EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
          genPowerIntegralNeg (α + k + n - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | p.1 < 0}) := by
    intro p hp
    rw [eqOn_planeWaveIntegral_cpow_genPower_neg_of_gt_neg_one (by omega) hα hM hp]
    dsimp only
    rw [eqOn_genPowerIntegralNeg (by omega) hM hη hηn hp.1]
    have e1 : α + k + n - n - 2 * k = α - k := by ring
    have e2 : α + k + n - 1 - n - 2 * k = α - k - 1 := by ring
    have e3 : α + k + n - 1 + 1 = α + k + n := by ring
    simp only [e1, e2, e3]
    have hs : funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) * c /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) := by
      rw [eq_div_iff hσ.ne', mul_comm]; exact hratio
    rw [hs, smul_sub, smul_neg, smul_smul, smul_smul, neg_mul, neg_mul, neg_smul, neg_neg,
      neg_smul, sub_neg_eq_add, div_mul_cancel₀ _ hσ.ne']
    congr 2
    ring
  have hev : planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M) =ᶠ[𝓝 _]
      fun p => (-(c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
          genPowerIntegralNeg (α + k + n - 1) k M p :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) hloc
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hNeg isPreconnected_fst_neg hC
    hΛ hp₀.2 hev

end CliffordAnalysis

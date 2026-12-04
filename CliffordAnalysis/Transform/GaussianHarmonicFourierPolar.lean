/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordSphereBesselIntegral

/-!
# The Fourier transform of `S_k(x) e^{−|x|²/2}` in polar coordinates

The two intermediate displays of the proof of [BDeSS09b, Proposition 2.4] (p. 14), with
`𝓕 = (2π)^{−m/2} ∫` written out and `ξ = ρη`, `ρ = |ξ|`, `η ∈ S^{m−1}`:

* `integral_cexp_mul_polyEval_gaussian_polar` — in spherical co-ordinates,
  `∫ e^{−i⟨x, ξ⟩} S_k(x) e^{−|x|²/2} dx = ∫₀^∞ r^{k+m−1} e^{−r²/2} ∫_{S^{m−1}} e^{−irρ⟨ω, η⟩} S_k(ω) dS(ω) dr`
  for `S_k` homogeneous of degree `k`, by the polar integration formula
  (`integral_eq_integral_Ioi_integral_unitSphere`);
* `integral_cexp_mul_polyEval_gaussian_bessel` — after Proposition 2.3
  (`integral_sphere_cexp_neg_inner_mul_solidHarmonic`), for `S_k` harmonic and `m ≥ 2`, `ρ > 0`:
  `= (−i)ᵏ (2π)^{m/2} ρ^{1−m/2} S_k(η) ∫₀^∞ r^{k+m/2} J_{k+m/2−1}(ρr) e^{−r²/2} dr`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set ClassicalAnalysis
open scoped RealInnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The first display of the proof of [BDeSS09b, Proposition 2.4]**, in spherical co-ordinates:
`∫ e^{−i⟨x, ρη⟩} S_k(x) e^{−|x|²/2} dx = ∫₀^∞ r^{k+m−1} e^{−r²/2} ∫_{S^{m−1}} e^{−irρ⟨ω, η⟩} S_k(ω) dS(ω) dr`. -/
theorem integral_cexp_mul_polyEval_gaussian_polar (hm : 0 < m) {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous k) (ρ : ℝ) (η : unitSphere m) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, ρ • (η : E)⟫)) *
        ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      ∫ r in Ioi (0 : ℝ), ((r ^ (k + m - 1) * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) *
        ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (η : E)⟫))) *
          (MvPolynomial.eval (WithLp.ofLp (ω : E)) S : ℂ) ∂sphereMeasure m := by
  set g : E → ℂ := fun x => Complex.exp (-(Complex.I * ⟪x, ρ • (η : E)⟫)) *
    ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) with hgdef
  -- integrability, through a Schwartz function
  set f0 : SchwartzMap E ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun x => ((polyEval S x : ℝ) : ℂ))
      (SchwartzMap.postcompCLM Complex.ofRealCLM (gaussianSchwartz E))
  have hgr : (fun x : E => ((polyEval S x : ℝ) : ℂ)).HasTemperateGrowth :=
    hasTemperateGrowth_eval_comp E (fun i => EuclideanSpace.proj i) S
  have hf0 : ∀ x, f0 x = ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) := by
    intro x
    simp only [f0]
    rw [SchwartzMap.smulLeftCLM_apply_apply hgr, SchwartzMap.postcompCLM_apply, gaussianSchwartz_apply,
      smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  have hg : Integrable g := (integrable_cexp_smul f0 (ρ • (η : E))).congr
    (Filter.Eventually.of_forall fun x => by simp only [hgdef, hf0 x, smul_eq_mul])
  -- move to `EuclideanPoint m`
  have h1 := integral_euclideanSpaceEquiv (n := m) (fun y => g ((euclideanSpaceEquiv m).symm y))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
  have hint : Integrable (fun y => g ((euclideanSpaceEquiv m).symm y)) := by
    refine (measurePreserving_euclideanSpaceEquiv.integrable_comp_emb
      (euclideanSpaceEquiv m).toHomeomorph.measurableEmbedding).1 ?_
    simpa [Function.comp_def] using hg
  rw [h1, integral_eq_integral_Ioi_integral_unitSphere hm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  have hpt : ∀ ω : unitSphere m, g ((euclideanSpaceEquiv m).symm (r • euclideanSpaceEquiv m ω)) =
      ((r ^ k * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : E), (η : E)⟫))) *
          (MvPolynomial.eval (WithLp.ofLp (ω : E)) S : ℂ)) := fun ω => by
    rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply, hgdef]
    simp only
    rw [polyEval_smul hS, norm_smul, mem_unitSphere_iff.1 ω.2, Real.norm_eq_abs, abs_of_pos hr, mul_one,
      real_inner_smul_left, real_inner_smul_right]
    have : polyEval S (ω : E) = MvPolynomial.eval (WithLp.ofLp (ω : E)) S := rfl
    rw [this]
    push_cast
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, Complex.real_smul]
  have hk : k + m - 1 = (m - 1) + k := by omega
  rw [hk, pow_add]
  push_cast
  ring

/-- **The second display of the proof of [BDeSS09b, Proposition 2.4]**, after Proposition 2.3:
for `S_k` harmonic, `m ≥ 2`, `ρ > 0`, `∫ e^{−i⟨x, ρη⟩} S_k(x) e^{−|x|²/2} dx =
(−i)ᵏ (2π)^{m/2} ρ^{1−m/2} S_k(η) ∫₀^∞ r^{k+m/2} J_{k+m/2−1}(ρr) e^{−r²/2} dr`. -/
theorem integral_cexp_mul_polyEval_gaussian_bessel (hm : 2 ≤ m) {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S ∈ scalarHarmonicSubmodule m k) {ρ : ℝ} (hρ : 0 < ρ) (η : unitSphere m) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, ρ • (η : E)⟫)) *
        ((polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * ρ ^ (1 - (m : ℝ) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : E)) S : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ), ((r ^ ((k : ℝ) + m / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) *
          Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) := by
  have hhom : S.IsHomogeneous k := ((mem_scalarHarmonicSubmodule S).1 hS).1
  rw [integral_cexp_mul_polyEval_gaussian_polar (by omega) hhom, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  rw [integral_sphere_cexp_neg_inner_mul_solidHarmonic hm hS η hr hρ]
  have hpow : (r ^ (k + m - 1) : ℝ) * (ρ * r) ^ (1 - (m : ℝ) / 2) =
      ρ ^ (1 - (m : ℝ) / 2) * r ^ ((k : ℝ) + m / 2) := by
    rw [Real.mul_rpow hρ.le hr.le, ← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hr,
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring_nf
  have hc : ((r ^ (k + m - 1) * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) *
      ((-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * MvPolynomial.eval (WithLp.ofLp (η : E)) S *
        (ρ * r) ^ (1 - (m : ℝ) / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) : ℝ) : ℂ)) =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : E)) S * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) *
          Real.exp (-r ^ 2 / 2) * ((r ^ (k + m - 1) : ℝ) * (ρ * r) ^ (1 - (m : ℝ) / 2)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, hpow]
  push_cast; ring

end CliffordAnalysis

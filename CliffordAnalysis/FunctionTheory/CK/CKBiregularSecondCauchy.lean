/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBochnerMartinelliFormula
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularBounded
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularHartogs

/-!
# The second Cauchy formula and the mean value theorem for biregular functions

[BPbm, Theorem 3.1, Proposition 3.2] and [BPst, §4, Corollary], for biregular functions of class
`C¹` (`C²` for the mean value), and so for all biregular functions, which are real-analytic
([BP84, Theorem 2.4], `analyticOnNhd_of_isCKBiregular`):

* **the second Cauchy integral formula** (`ckBMFlux_eq_of_isCKBiregular_of_contDiffOn`,
  `ckBMFlux_eq_of_isCKBiregular`): on a ball `M ⊆ Ω` of `ℝ^{2n+2}`, the
  Bochner–Martinelli boundary integral of `f` is `f` inside `M` and `0` outside: in the
  Bochner–Martinelli formula (`ckBMFlux_sub_integral`) the volume integral of
  `(f D_v) K₁ + K₂ (D_u f)` vanishes, `f D_v = 0 = D_u f`, so `f = T_{∂M} f` in `M` (`ckCoords_eq_ckBMFlux_of_isCKBiregular`);
* **the mean value theorem** (`eq_setIntegral_ckBMBall_of_isCKBiregular_of_contDiffOn`,
  `eq_setIntegral_ckBMBall_of_isCKBiregular`), `n ≥ 1`:
  `f(c) = ((2n+2)/(ω_{2n+2} R^{2n+2})) ∫_{B(c, R)} f`: read on `ℝ^{2n+2}` the function is harmonic
  (`harmonicOnNhd_comp_biEuclideanEquiv`), so it has the mean value property over balls
  (`setIntegral_ball_eq_of_harmonicOnNhd`), and `|B(c, R)| = ω_{2n+2} R^{2n+2}/(2n+2)`.

The paper's biregular functions are `C¹` in each variable separately (`IsCKBiregular`); their joint
regularity is [BP84, Theorem 2.4], the Hartogs theorem, which the paper's proofs use.

The paper's own statements: `Literature/BrackxPincket1984BochnerMartinelli.lean`,
`Literature/BrackxPincket1986BiregularSpecialTopics.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ} {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
  {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}

/-- **The second Cauchy integral formula** [BPbm, Theorem 3.1] for a biregular `f` of class `C¹`:
the Bochner–Martinelli boundary integral over `|(u, v) − c| = R` is `f` inside and `0` outside. -/
theorem ckBMFlux_eq_of_isCKBiregular_of_contDiffOn (hΩ : IsOpen Ω)
    {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω) (hf : IsCKBiregular Ω f)
    (hs : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) (hzS : ckBMRadiusSq (z - c) ≠ R ^ 2) :
    ckBMFlux c R f z = if ckBMRadiusSq (z - c) < R ^ 2 then 𝔈 n (f z) else 0 := by
  have h := ckBMFlux_sub_integral hΩ hR hsub hs z hzS
  have h0 : ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n
      (ckPointRightDirac (fun v => f (q.1, v)) q.2 * ckBMKernelOne (q - z) +
        ckBMKernelTwo (q - z) * ckPointDirac (fun u => f (u, q.2)) q.1) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
    have hq' : q ∈ Ω := hsub (show ckBMRadiusSq (q - c) ≤ R ^ 2 from le_of_lt hq)
    rw [hf.2.2.2 q hq', hf.2.2.1 q hq', zero_mul, mul_zero, add_zero, map_zero]
  rwa [h0, sub_zero] at h

/-- **The second Cauchy integral formula** [BPbm, Theorem 3.1] for a biregular `f`, of class
`C^∞` by [BP84, Theorem 2.4]. -/
theorem ckBMFlux_eq_of_isCKBiregular (hΩ : IsOpen Ω)
    {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω) (hf : IsCKBiregular Ω f)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) (hzS : ckBMRadiusSq (z - c) ≠ R ^ 2) :
    ckBMFlux c R f z = if ckBMRadiusSq (z - c) < R ^ 2 then 𝔈 n (f z) else 0 :=
  ckBMFlux_eq_of_isCKBiregular_of_contDiffOn hΩ hR hsub hf
    ((analyticOnNhd_of_isCKBiregular hΩ hf).contDiffOn hΩ.uniqueDiffOn) z hzS

/-- **`f = T_{∂M} f` in `M`** [BPst, §4, Corollary] for a biregular `f`. -/
theorem ckCoords_eq_ckBMFlux_of_isCKBiregular (hΩ : IsOpen Ω)
    {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω) (hf : IsCKBiregular Ω f)
    {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hz : ckBMRadiusSq (z - c) < R ^ 2) :
    𝔈 n (f z) = ckBMFlux c R f z := by
  rw [ckBMFlux_eq_of_isCKBiregular hΩ hR hsub hf z hz.ne,
    ite_eq_left_of_eq_true _ _ (eq_true hz)]

/-- `ckBMSplitEquiv` and `biEuclideanEquiv` are the same splitting. -/
theorem coe_ckBMSplitEquiv_eq_biEuclideanEquiv :
    ⇑(ckBMSplitEquiv n) = ⇑(biEuclideanEquiv (n + 1)) := by
  funext w
  rw [ckBMSplitEquiv_apply, biEuclideanEquiv_apply]
  rfl

/-- `|B(c, R)| = ω_{2n+2} R^{2n+2}/(2n+2)` in `ℝ^{2n+2}`. -/
theorem volume_real_ball_ckBM (c : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))) {R : ℝ}
    (hR : 0 < R) :
    volume.real (ball c R) = ckBMArea n * R ^ (n + 1 + (n + 1)) / (n + 1 + (n + 1) : ℕ) := by
  have h1 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin
    (n + 1 + (n + 1))))) c hR
  have h2 := sphereMeasure_univ (n := n + 1 + (n + 1))
  rw [finrank_euclideanSpace_fin] at h1
  have hN : (0 : ℝ) < (n + 1 + (n + 1) : ℕ) := by positivity
  have hB : volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  rw [measureReal_def, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ckBMArea,
    measureReal_def, h2, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  field_simp

/-- **The mean value theorem** [BPbm, Proposition 3.2] for a biregular `f` of class `C²`, `n ≥ 1`:
`f(c) = ((2n+2)/(ω_{2n+2} R^{2n+2})) ∫_{B(c, R)} f`, `f` being harmonic in all `2n + 2`
variables. -/
theorem eq_setIntegral_ckBMBall_of_isCKBiregular_of_contDiffOn (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (hf : IsCKBiregular Ω f) (hs : ContDiffOn ℝ 2 (fun q => 𝔈 n (f q)) Ω)
    {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω) :
    𝔈 n (f c) = ((n + 1 + (n + 1) : ℕ) / (ckBMArea n * R ^ (n + 1 + (n + 1)))) •
      ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n (f q) := by
  set Θ := ckBMSplitEquiv n
  set G : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun q => 𝔈 n (f q)
  have hH := harmonicOnNhd_comp_biEuclideanEquiv hn hΩ hf hs
  rw [← coe_ckBMSplitEquiv_eq_biEuclideanEquiv] at hH
  have hcl : closedBall (Θ.symm c) R ⊆ Θ ⁻¹' Ω := by
    rw [← preimage_ckBMSplitEquiv_closedBall c hR.le]
    exact preimage_mono hsub
  have hmean := setIntegral_ball_eq_of_harmonicOnNhd (n := n + 1 + (n + 1)) (by omega)
    (u := G ∘ Θ) hR ((hs.continuousOn.comp Θ.continuous.continuousOn fun w hw => hw).mono hcl)
    (hH.mono (ball_subset_closedBall.trans hcl))
  rw [setIntegral_ckBMBall G c hR.le]
  change _ = _ • ∫ w in ball (Θ.symm c) R, (G ∘ Θ) w
  rw [hmean, volume_real_ball_ckBM _ hR, smul_smul, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  have hA : 0 < ckBMArea n := sphereMeasure_real_univ_pos (by omega)
  have hN : (0 : ℝ) < (n + 1 + (n + 1) : ℕ) := by positivity
  rw [show ((n + 1 + (n + 1) : ℕ) : ℝ) / (ckBMArea n * R ^ (n + 1 + (n + 1))) *
      (ckBMArea n * R ^ (n + 1 + (n + 1)) / (n + 1 + (n + 1) : ℕ)) = 1 by
    field_simp, one_smul]

/-- **The mean value theorem** [BPbm, Proposition 3.2] for a biregular `f`, `n ≥ 1`. -/
theorem eq_setIntegral_ckBMBall_of_isCKBiregular (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (hf : IsCKBiregular Ω f) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω) :
    𝔈 n (f c) = ((n + 1 + (n + 1) : ℕ) / (ckBMArea n * R ^ (n + 1 + (n + 1)))) •
      ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n (f q) :=
  eq_setIntegral_ckBMBall_of_isCKBiregular_of_contDiffOn hn hΩ hf
    ((analyticOnNhd_of_isCKBiregular hΩ hf).contDiffOn hΩ.uniqueDiffOn) hR hsub

end CliffordAnalysis

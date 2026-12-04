/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyBall

/-!
# Locally uniform limits of `C¹` monogenic functions

[DSS92, II.0.2.2, Theorem 2 (i), p. 148] states that a locally uniform limit of monogenic
functions is monogenic. `smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn` asks the functions to
be `C²`; this file needs only `C¹`, through Morera's theorem with spheres
(`smoothMonogenicOnNhd_of_ballFluxMul_eq_zero`): the fluxes `∫_{|y−c|=ρ} dσ_y F_M(y)` vanish by
Cauchy's theorem (`ballFluxMul_eq_zero`) and converge to the flux of the limit.

* `tendsto_ballFluxMul_of_tendstoUniformlyOn` — fluxes converge under uniform convergence on the
  sphere.
* `smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1` — **Weierstrass for `C¹` monogenic
  functions**, `n ≥ 2`, for `ℝⁿ` written `ℝ^{n'}` with any `n' ≥ 2`.

## Deviations from the source

The source proves the theorem through the Cauchy integral formula; here Morera's theorem with
spheres is used, so that `C¹` suffices.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

section Flux

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **Fluxes converge under uniform convergence on the sphere**. -/
theorem tendsto_ballFluxMul_of_tendstoUniformlyOn {c : EuclideanPoint (n + 1)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hFc : ∀ M, ContinuousOn (cliffordCoordinates (F M)) {y | euclideanNorm (y - c) = ρ})
    (hfc : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = ρ})
    (hU : TendstoUniformlyOn (fun M => cliffordCoordinates (F M)) (cliffordCoordinates f) atTop
      {y | euclideanNorm (y - c) = ρ}) :
    Tendsto (fun M => ballFluxMul c ρ (fun _ => 1) (F M)) atTop
      (𝓝 (ballFluxMul c ρ (fun _ => 1) f)) := by
  have hg : ContinuousOn (cliffordCoordinates fun _ : EuclideanPoint (n + 1) =>
      (1 : EuclideanCliffordAlgebra (n + 1))) {y | euclideanNorm (y - c) = ρ} :=
    continuousOn_const
  have hpS : ∀ u : unitSphere (n + 1), c + ρ • 𝔢 u ∈ {y | euclideanNorm (y - c) = ρ} := fun u =>
    show euclideanNorm _ = ρ by rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hρ]
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = ‖cliffordCoordinates (fun _ : EuclideanPoint (n + 1) =>
      (1 : EuclideanCliffordAlgebra (n + 1))) 0‖ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ‖cliffordVectorCoord (n + 1)‖ *
      ‖((euclideanSpaceEquiv (n + 1)).toContinuousLinearMap)‖ := ⟨_, rfl⟩
  have hvec : ∀ u : unitSphere (n + 1), ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ ≤ K := fun u => by
    rw [hK]
    refine ((cliffordVectorCoord (n + 1)).le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := ((euclideanSpaceEquiv (n + 1)).toContinuousLinearMap).le_opNorm
      (u : EuclideanSpace ℝ (Fin (n + 1)))
    rw [norm_eq_of_mem_sphere u, mul_one] at h1
    exact h1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ‖ρ ^ n‖ * (‖𝕄‖ * (‖𝕄‖ * c1 * K)) *
      (sphereMeasure (n + 1)).real univ + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA, hc1, hK]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (Metric.tendstoUniformlyOn_iff.1 hU) (ε / A) (by positivity) |>.exists_forall_of_atTop
  refine ⟨N, fun M hM => ?_⟩
  rw [dist_eq_norm, ← ballFluxMul_sub_right hρ hg (hFc M) hfc]
  have hbound : ∀ u : unitSphere (n + 1),
      ‖𝕄 (𝕄 (cliffordCoordinates (fun _ : EuclideanPoint (n + 1) =>
          (1 : EuclideanCliffordAlgebra (n + 1))) (c + ρ • 𝔢 u))
        (cliffordVectorCoord (n + 1) (𝔢 u))) (cliffordCoordinates
          (fun y => F M y - f y) (c + ρ • 𝔢 u))‖ ≤ ‖𝕄‖ * (‖𝕄‖ * c1 * K) * (ε / A) := by
    intro u
    have hd : ‖cliffordCoordinates (fun y => F M y - f y) (c + ρ • 𝔢 u)‖ ≤ ε / A := by
      have h := hN M hM _ (hpS u)
      rw [dist_comm, dist_eq_norm] at h
      simpa [cliffordCoordinates_apply, map_sub] using h.le
    have hone : cliffordCoordinates (fun _ : EuclideanPoint (n + 1) =>
        (1 : EuclideanCliffordAlgebra (n + 1))) (c + ρ • 𝔢 u) =
        cliffordCoordinates (fun _ : EuclideanPoint (n + 1) =>
          (1 : EuclideanCliffordAlgebra (n + 1))) 0 := rfl
    calc _ ≤ ‖𝕄 (𝕄 (cliffordCoordinates (fun _ : EuclideanPoint (n + 1) =>
          (1 : EuclideanCliffordAlgebra (n + 1))) (c + ρ • 𝔢 u))
            (cliffordVectorCoord (n + 1) (𝔢 u)))‖ * ‖cliffordCoordinates
              (fun y => F M y - f y) (c + ρ • 𝔢 u)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖𝕄‖ * (‖𝕄‖ * c1 * K)) * (ε / A) := by
        refine mul_le_mul ?_ hd (norm_nonneg _) (by rw [hc1, hK]; positivity)
        refine ((𝕄).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine ((𝕄 _).le_opNorm _).trans ?_
        refine mul_le_mul ?_ (hvec u) (norm_nonneg _) (by rw [hc1]; positivity)
        refine ((𝕄).le_opNorm _).trans ?_
        rw [hone, hc1]
      _ = _ := by ring
  refine (norm_ballFluxMul_le hbound).trans_lt ?_
  have hσ : 0 ≤ (sphereMeasure (n + 1)).real univ := measureReal_nonneg
  have key : ‖ρ ^ n‖ * (‖𝕄‖ * (‖𝕄‖ * c1 * K) * (ε / A)) * (sphereMeasure (n + 1)).real univ =
      (A - 1) * (ε / A) := by rw [hA]; ring
  rw [key]
  have : (A - 1) * (ε / A) < A * (ε / A) := by
    apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
  calc _ < A * (ε / A) := this
    _ = ε := by field_simp

/-- **Weierstrass for `C¹` monogenic functions**, in dimension `n + 1 ≥ 2`. -/
theorem smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1_succ (hn : 2 ≤ n + 1)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hF : ∀ M, CliffordContDiffOn 1 (F M) Ω ∧ Set.EqOn (smoothDirac (F M)) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn (fun M => cliffordCoordinates (F M))
      (cliffordCoordinates f) atTop Ω) :
    SmoothMonogenicOnNhd f Ω := by
  have hcont : ContinuousOn (cliffordCoordinates f) Ω :=
    hlim.continuousOn (Eventually.of_forall fun M => (hF M).1.continuousOn).frequently
  refine smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hΩ hcont fun c ρ hρ hsub => ?_
  have h1 : CliffordContDiffOn 1 (fun _ : EuclideanPoint (n + 1) =>
      (1 : EuclideanCliffordAlgebra (n + 1))) Ω := by
    unfold CliffordContDiffOn; exact contDiffOn_const
  have hD1 : EqOn (smoothRightDirac fun _ : EuclideanPoint (n + 1) =>
      (1 : EuclideanCliffordAlgebra (n + 1))) 0 Ω :=
    fun y _ => by simp [smoothRightDirac, smoothPartial_const]
  have hzero : ∀ M, ballFluxMul c ρ (fun _ => 1) (F M) = 0 := fun M =>
    ballFluxMul_eq_zero hρ hΩ hsub h1 (hF M).1 hD1 (hF M).2
  have hS : {y | euclideanNorm (y - c) = ρ} ⊆ Ω := fun y hy =>
    hsub (show euclideanNorm (y - c) ≤ ρ from le_of_eq hy)
  have hcomp : IsCompact (euclideanClosedBall c ρ) := isCompact_euclideanClosedBall c ρ
  have hU := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hlim _ hsub hcomp).mono
    fun y (hy : y ∈ {y | euclideanNorm (y - c) = ρ}) =>
      (show euclideanNorm (y - c) ≤ ρ from le_of_eq hy)
  have ht := tendsto_ballFluxMul_of_tendstoUniformlyOn hρ.le
    (fun M => (hF M).1.continuousOn.mono hS) (hcont.mono hS) hU
  simp only [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Flux

/-- **Weierstrass for `C¹` monogenic functions** ([DSS92, II.0.2.2, Theorem 2 (i), p. 148]),
`n ≥ 2`: a locally uniform limit, on an open `Ω ⊆ ℝⁿ`, of `C¹` functions with `D F_M = 0` on `Ω`
is monogenic on `Ω` (smooth, with `D f = 0`). -/
theorem smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1 {n : ℕ} (hn : 2 ≤ n)
    {F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ M, CliffordContDiffOn 1 (F M) Ω ∧ Set.EqOn (smoothDirac (F M)) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn (fun M => cliffordCoordinates (F M))
      (cliffordCoordinates f) atTop Ω) :
    SmoothMonogenicOnNhd f Ω := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1_succ hn hΩ hF hlim

end CliffordAnalysis

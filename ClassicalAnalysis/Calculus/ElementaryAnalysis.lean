/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Elementary facts of real and complex analysis

* `lineDeriv_lineDeriv_comm` — Schwarz's theorem for line derivatives of a smooth function.
* `real_inner_euclideanSpace_eq_sum`, `exists_continuous_eqOn_Icc` — the inner product of `ℝⁿ` in
  coordinates, and the continuous extension of a function continuous on `[−1, 1]`.
* `hasSum_pow_div_factorial_exp` — `∑ⱼ xʲ/j! = eˣ`; `starConvex_ball_zero` — a ball about `0` is
  star-shaped about `0`.
* `tendsto_mul_left_nhdsGT_zero`, `finrank_pos_real`, `tendsto_add_const_nhdsNE`,
  `two_cpow_ne_zero`, `pi_cpow_ne_zero` — small facts used across the Fourier modules.

Clifford-free; stated so that they can be offered to mathlib as they stand.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open Filter Topology in
/-- `ε ↦ aε` maps `𝓝[>] 0` to itself for `a > 0`. -/
theorem tendsto_mul_left_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa only [comap_mulLeft_nhdsGT_zero ha] using
    (tendsto_comap : Tendsto (fun ε : ℝ => a * ε) (comap (a * ·) (𝓝[>] 0)) (𝓝[>] 0))

/-! ## Coordinates and extensions -/

/-- The real inner product of `ℝⁿ` in coordinates. -/
theorem real_inner_euclideanSpace_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

open Set in
/-- A function continuous on `[−1, 1]` agrees there with a continuous function on `ℝ`. -/
theorem exists_continuous_eqOn_Icc {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1)) :
    ∃ F' : ℝ → ℝ, Continuous F' ∧ EqOn F F' (Icc (-1) 1) :=
  ⟨IccExtend (by norm_num : (-1 : ℝ) ≤ 1) ((Icc (-1 : ℝ) 1).domRestrict F),
    hF.domRestrict.comp continuous_projIcc, fun t ht => by rw [IccExtend_of_mem _ _ ht]; rfl⟩

/-- `∑ⱼ xʲ/j! = eˣ`. -/
theorem hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun j => x ^ j / j.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- A ball about `0` is star-shaped about `0`. -/
theorem starConvex_ball_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) : StarConvex ℝ 0 (Metric.ball (0 : E) R) :=
  (convex_ball 0 R).starConvex (Metric.mem_ball_self hR)

/-! ## Line derivatives -/

open scoped ContDiff in
/-- **Schwarz for line derivatives**: `∂_w ∂_v h = ∂_v ∂_w h` for `h` smooth. -/
theorem lineDeriv_lineDeriv_comm {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : D → E} (hh : ContDiff ℝ ∞ h) (v w x : D) :
    lineDeriv ℝ (fun y => lineDeriv ℝ h y v) x w =
      lineDeriv ℝ (fun y => lineDeriv ℝ h y w) x v := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e1 : ∀ u, (fun y => lineDeriv ℝ h y u) = fun y => fderiv ℝ h y u := fun u =>
    funext fun y => (hd y).lineDeriv_eq_fderiv
  rw [e1, e1]
  have hfd : ∀ u u' : D,
      lineDeriv ℝ (fun y => fderiv ℝ h y u) x u' = fderiv ℝ (fderiv ℝ h) x u' u := fun u u' => by
    have hdu : DifferentiableAt ℝ (fun y => fderiv ℝ h y u) x :=
      (hdd x).clm_apply (differentiableAt_const u)
    rw [hdu.lineDeriv_eq_fderiv, fderiv_clm_apply (hdd x) (differentiableAt_const u)]
    simp
  rw [hfd, hfd]
  exact (hh.contDiffAt.isSymmSndFDerivAt (by simp)) w v

/-! ## Small facts on real dimensions, punctured neighbourhoods and complex powers -/

theorem finrank_pos_real {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [Nontrivial V] : (0 : ℝ) < Module.finrank ℝ V := by
  exact_mod_cast Module.finrank_pos

open Filter Topology in
/-- The shift `z ↦ z + c` maps punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_add_const_nhdsNE (c z₀ : ℂ) :
    Tendsto (fun z => z + c) (𝓝[≠] z₀) (𝓝[≠] (z₀ + c)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz h
  exact hz (by simpa using h)

theorem two_cpow_ne_zero (a : ℂ) : (2 : ℂ) ^ a ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl two_ne_zero)

theorem pi_cpow_ne_zero (a : ℂ) : (Real.pi : ℂ) ^ a ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast Real.pi_ne_zero))

end ClassicalAnalysis

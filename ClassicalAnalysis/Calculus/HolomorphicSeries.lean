/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.OrthogonalSeries
public import ClassicalAnalysis.LieBall.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Liouville

/-!
# Normally convergent series of holomorphic functions of several variables

* `norm_fderiv_le_of_forall_mem_closedBall` — **the Cauchy estimate along complex lines**: for
  `g` holomorphic on `B̄(y, δ)` in a complex normed space and bounded there by `C`,
  `‖Dg(y)‖ ≤ C/δ`.
* `differentiableOn_tsum_of_normallyConvergent` — **Weierstrass' theorem in several variables**:
  a series of holomorphic functions on an open subset of a finite-dimensional complex space whose
  sups on compact subsets have summable majorants is holomorphic.
* `differentiableOn_powerSeriesFun` — a real power series of radius at least `1` is holomorphic
  on the unit disc; `differentiableOn_powerSeriesFun_lieSq` — **[BDSVA, Lemma 4.1, p. 5]**:
  `z ↦ α(z²)`, `z² = ∑ⱼ zⱼ²`, is holomorphic on the Lie ball, the Lie ball lying in
  `{|z²| < 1}`; `powerSeriesFun_lieSq_euclideanRealPoint` — on `ℝ^m` it is `α(|x|²)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Metric Set Filter Topology

namespace ClassicalAnalysis

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V]

/-- **The Cauchy estimate along complex lines**: if `g` is holomorphic on the closed ball
`B̄(y, δ)` and bounded there by `C`, then `‖Dg(y)‖ ≤ C/δ`; for each direction `v`, the
one-variable estimate for `ζ ↦ g(y + ζv)` on the disc of radius `δ/‖v‖`. -/
theorem norm_fderiv_le_of_forall_mem_closedBall {g : E → V} {y : E} {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ g (closedBall y δ)) (hC : ∀ w ∈ closedBall y δ, ‖g w‖ ≤ C) :
    ‖fderiv ℂ g y‖ ≤ C / δ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y (mem_closedBall_self hδ.le))
  have hgy : HasFDerivAt g (fderiv ℂ g y) y :=
    (hg.differentiableAt (closedBall_mem_nhds y hδ)).hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC0 hδ.le) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set R := δ / ‖v‖
  have hR : 0 < R := div_pos hδ hv'
  have hmaps : ∀ ζ ∈ closedBall (0 : ℂ) R, y + ζ • v ∈ closedBall y δ := fun ζ hζ => by
    rw [mem_closedBall, dist_zero_right] at hζ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖ζ‖ * ‖v‖ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right hζ (norm_nonneg v)
      _ = δ := by simp only [R]; field_simp
  have hd : DiffContOnCl ℂ (fun ζ : ℂ => g (y + ζ • v)) (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball 0 hR.ne']
    exact hg.comp (by fun_prop : Differentiable ℂ fun ζ : ℂ => y + ζ • v).differentiableOn hmaps
  have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd fun ζ hζ =>
    hC _ (hmaps ζ (sphere_subset_closedBall hζ))
  have hderiv : HasDerivAt (fun ζ : ℂ => g (y + ζ • v)) (fderiv ℂ g y v) 0 := by
    have hl : HasDerivAt (fun ζ : ℂ => y + ζ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
    have := (show HasFDerivAt g (fderiv ℂ g y) (y + (0 : ℂ) • v) by
      rwa [zero_smul, add_zero]).comp_hasDerivAt (0 : ℂ) hl
    exact this
  rw [hderiv.deriv] at hest
  calc ‖fderiv ℂ g y v‖ ≤ C / R := hest
    _ = C / δ * ‖v‖ := by simp only [R]; field_simp

/-- **A normally convergent series of holomorphic functions is holomorphic** (Weierstrass, in
several variables): if the `fᵢ` are holomorphic on an open `U` of a finite-dimensional space and
on every compact `K ⊆ U` the sups `sup_K ‖fᵢ‖` have a summable majorant, `∑ᵢ fᵢ` is holomorphic
on `U`.  The Cauchy estimate (`norm_fderiv_le_of_forall_mem_closedBall`) bounds the derivatives
on a small ball, and `hasFDerivAt_tsum_of_isPreconnected` differentiates termwise. -/
theorem differentiableOn_tsum_of_normallyConvergent [ProperSpace E] [CompleteSpace V] {ι : Type*}
    {U : Set E} (hU : IsOpen U) {f : ι → E → V} (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ x ∈ K, ‖f i x‖ ≤ u i) :
    DifferentiableOn ℂ (fun x => ∑' i, f i x) U := by
  intro x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  set δ := ε / 3
  have hδ : 0 < δ := by positivity
  have hK : closedBall x (2 * δ) ⊆ U :=
    (closedBall_subset_ball (by simp only [δ]; linarith)).trans hεU
  obtain ⟨u, hu, hfu⟩ := hb _ hK (isCompact_closedBall x _)
  have hball : ∀ y ∈ ball x δ, closedBall y δ ⊆ closedBall x (2 * δ) := fun y hy w hw => by
    rw [mem_closedBall] at hw ⊢
    rw [mem_ball] at hy
    linarith [dist_triangle w y x]
  have hderiv : ∀ i, ∀ y ∈ ball x δ, HasFDerivAt (f i) (fderiv ℂ (f i) y) y := fun i y hy =>
    ((hf i).differentiableAt
      (hU.mem_nhds (hK (hball y hy (mem_closedBall_self hδ.le))))).hasFDerivAt
  have hbound : ∀ i, ∀ y ∈ ball x δ, ‖fderiv ℂ (f i) y‖ ≤ u i / δ := fun i y hy =>
    norm_fderiv_le_of_forall_mem_closedBall hδ ((hf i).mono ((hball y hy).trans hK))
      fun w hw => hfu i w (hball y hy hw)
  have hsum : Summable fun i => f i x :=
    Summable.of_norm_bounded hu fun i => hfu i x (mem_closedBall_self (by positivity))
  have h := hasFDerivAt_tsum_of_isPreconnected (hu.div_const δ) isOpen_ball
    (convex_ball x δ).isPreconnected (fun i y hy => hderiv i y hy) (fun i y hy => hbound i y hy)
    (mem_ball_self hδ) hsum (mem_ball_self hδ)
  exact h.differentiableAt.differentiableWithinAt

/-! ### Power series on the disc and on the Lie ball -/

/-- **A real power series of radius at least `1` is holomorphic on the unit disc.** -/
theorem differentiableOn_powerSeriesFun {a : ℕ → ℝ} (ha : RadiusGeOne a) :
    DifferentiableOn ℂ (powerSeriesFun a) (ball 0 1) := by
  refine differentiableOn_tsum_of_normallyConvergent isOpen_ball
    (fun s => (by fun_prop : Differentiable ℂ fun u : ℂ => (a s : ℂ) * u ^ s).differentiableOn)
    fun K hK hKc => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, summable_zero, fun _ _ h => absurd h (Set.notMem_empty _)⟩
  obtain ⟨u₀, hu₀, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
  have hρ : ‖u₀‖ < 1 := by simpa using hK hu₀
  refine ⟨fun s => |a s| * ‖u₀‖ ^ s, ha _ (norm_nonneg _) hρ, fun s u hu => ?_⟩
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax hu) s) (abs_nonneg _)

/-- **[BDSVA, Lemma 4.1]**: for a real power series `α(u) = ∑ₛ aₛ uˢ` of radius at least `1`,
`z ↦ α(z²)`, `z² = ∑ⱼ zⱼ²`, is holomorphic on the Lie ball, since `|z²| < 1` there
(`norm_lieSq_lt_one_of_mem_lieBall`). -/
theorem differentiableOn_powerSeriesFun_lieSq {m : ℕ} {a : ℕ → ℝ} (ha : RadiusGeOne a) :
    DifferentiableOn ℂ (fun z : Fin m → ℂ => powerSeriesFun a (lieSq z)) (lieBall m) := by
  refine (differentiableOn_powerSeriesFun ha).comp
    (by unfold lieSq; fun_prop : Differentiable ℂ (lieSq (m := m))).differentiableOn
    fun z hz => ?_
  rw [mem_ball, dist_zero_right]
  exact norm_lieSq_lt_one_of_mem_lieBall hz

/-- On real points the extension of [BDSVA, Lemma 4.1] is `α(|x|²)`. -/
theorem powerSeriesFun_lieSq_euclideanRealPoint {m : ℕ} (a : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    powerSeriesFun a (lieSq (euclideanRealPoint x)) =
      ((∑' s, a s * (‖x‖ ^ 2) ^ s : ℝ) : ℂ) := by
  have hsq : lieSq (euclideanRealPoint x) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← complexPoint_zero_right, lieSq_complexPoint_of_inner_eq_zero (inner_zero_right x)]
    simp
  rw [hsq, powerSeriesFun, Complex.ofReal_tsum]
  push_cast
  rfl

end ClassicalAnalysis

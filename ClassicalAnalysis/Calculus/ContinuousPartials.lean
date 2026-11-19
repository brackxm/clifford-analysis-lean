/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous partial derivatives give a Fréchet derivative

For `f : (Fin n → ℝ) → E` whose partial derivatives `p_i` (derivatives along the coordinate lines)
exist near `x` and are continuous at `x`, `f` is Fréchet differentiable at `x` with derivative
`h ↦ ∑_i h_i p_i(x)`: the increment `f(x + h) − f(x)` is telescoped along the coordinates, and the
mean value inequality on each coordinate segment bounds each step by `sup |p_i − p_i(x)| · |h_i|`.

* `partialPoint` — the points `x + (h_1, …, h_k, 0, …, 0)` of the telescoping.
* `hasFDerivAt_of_continuousAt_partials` — **continuous partials, Fréchet derivative**.
* `contDiffOn_one_of_continuousOn_partials` — on an open set, continuous partial derivatives make
  `f` of class `C¹`.

The bivariate form is mathlib's `hasStrictFDerivAt_uncurry_coprod`; this is the form for `n`
coordinates, as used in calculus on `ℝⁿ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace ClassicalAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The telescoping points `x + (h_1, …, h_k, 0, …, 0)`. -/
def partialPoint (x h : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i => if (i : ℕ) < k then x i + h i else x i

theorem partialPoint_zero (x h : Fin n → ℝ) : partialPoint x h 0 = x := by
  funext i; simp [partialPoint]

theorem partialPoint_n (x h : Fin n → ℝ) : partialPoint x h n = x + h := by
  funext i; simp [partialPoint, i.2]

theorem partialPoint_succ (x h : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    partialPoint x h (k + 1) =
      Function.update (partialPoint x h k) ⟨k, hk⟩ (x ⟨k, hk⟩ + h ⟨k, hk⟩) := by
  funext i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi; simp [partialPoint]
  · rw [Function.update_of_ne hi]
    have hik : (i : ℕ) ≠ k := fun h' => hi (Fin.ext h')
    simp only [partialPoint]
    split_ifs <;> first | rfl | omega

theorem partialPoint_self (x h : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    partialPoint x h k ⟨k, hk⟩ = x ⟨k, hk⟩ := by
  simp [partialPoint]

/-- The points on the `k`-th coordinate segment of the telescoping stay within `‖h‖` of `x`. -/
theorem norm_update_partialPoint_sub_le (x h : Fin n → ℝ) {k : ℕ} (hk : k < n) {t : ℝ}
    (ht : |t - x ⟨k, hk⟩| ≤ |h ⟨k, hk⟩|) :
    ‖Function.update (partialPoint x h k) ⟨k, hk⟩ t - x‖ ≤ ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg h)).2 fun i => ?_
  have hhi : ‖h i‖ ≤ ‖h‖ := norm_le_pi_norm h i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    rw [Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
    exact ht.trans (by simpa [Real.norm_eq_abs] using hhi)
  · rw [Pi.sub_apply, Function.update_of_ne hi]
    simp only [partialPoint]
    split_ifs
    · simpa using hhi
    · simp

/-- **Continuous partial derivatives give a Fréchet derivative**: if near `x` the function
`f : (Fin n → ℝ) → E` has the partial derivatives `p_i(y)` along the coordinate lines, and the
`p_i` are continuous at `x`, then `f` has at `x` the derivative `h ↦ ∑_i h_i p_i(x)`. -/
theorem hasFDerivAt_of_continuousAt_partials {f : (Fin n → ℝ) → E} {x : Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 x) (p : Fin n → (Fin n → ℝ) → E)
    (hd : ∀ i, ∀ y ∈ U, HasDerivAt (fun t => f (Function.update y i t)) (p i y) (y i))
    (hc : ∀ i, ContinuousAt (p i) x) :
    HasFDerivAt f (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
      (p i x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ε / (n + 1) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ i, ‖p i y - p i x‖ ≤ ε' := by
    refine Filter.eventually_and.2 ⟨hU, Filter.eventually_all.2 fun i => ?_⟩
    filter_upwards [(hc i).eventually (Metric.closedBall_mem_nhds (p i x) hε'0)] with y hy
    rwa [dist_eq_norm] at hy
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  -- the telescoping
  obtain ⟨g, hg⟩ : ∃ g : ℕ → E, g = fun k =>
      if hk : k < n then h ⟨k, hk⟩ • p ⟨k, hk⟩ x else 0 := ⟨_, rfl⟩
  have hL : (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
      (p i x)) h = ∑ k ∈ Finset.range n, g k := by
    simp only [FunLike.coe_sum, Finset.sum_apply]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg]
    simp [i.2]
  have htel : f (x + h) - f x = ∑ k ∈ Finset.range n,
      (f (partialPoint x h (k + 1)) - f (partialPoint x h k)) := by
    rw [Finset.sum_range_sub (fun k => f (partialPoint x h k)), partialPoint_n, partialPoint_zero]
  rw [htel, hL, ← Finset.sum_sub_distrib]
  have hstep : ∀ k ∈ Finset.range n, ‖f (partialPoint x h (k + 1)) - f (partialPoint x h k) - g k‖
      ≤ ε' * ‖h‖ := by
    intro k hk'
    have hk : k < n := Finset.mem_range.1 hk'
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i = ⟨k, hk⟩ := ⟨_, rfl⟩
    obtain ⟨y0, hy0⟩ : ∃ y0, y0 = partialPoint x h k := ⟨_, rfl⟩
    have hy0i : y0 i = x i := by rw [hy0, hi]; exact partialPoint_self x h hk
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → E, φ = fun t => f (Function.update y0 i t) - t • p i x :=
      ⟨_, rfl⟩
    have hseg : ∀ t ∈ uIcc (x i) (x i + h i), Function.update y0 i t ∈ U ∧
        ∀ i', ‖p i' (Function.update y0 i t) - p i' x‖ ≤ ε' := by
      intro t ht
      refine hδP ?_
      rw [dist_eq_norm, hy0, hi]
      refine lt_of_le_of_lt (norm_update_partialPoint_sub_le x h hk ?_) hh
      rw [← hi]
      simpa using Set.abs_sub_left_of_mem_uIcc ht
    have hderiv : ∀ t ∈ uIcc (x i) (x i + h i),
        HasDerivWithinAt φ (p i (Function.update y0 i t) - p i x) (uIcc (x i) (x i + h i)) t := by
      intro t ht
      have h1 := hd i _ (hseg t ht).1
      simp only [Function.update_idem, Function.update_self] at h1
      rw [hφ]
      exact (h1.sub ((hasDerivAt_id t).smul_const (p i x) |>.congr_deriv
        (by simp))).hasDerivWithinAt
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun t ht => (hseg t ht).2 i) (convex_uIcc _ _) (left_mem_uIcc) (right_mem_uIcc)
    have hval : φ (x i + h i) - φ (x i) =
        f (partialPoint x h (k + 1)) - f (partialPoint x h k) - g k := by
      rw [hφ, partialPoint_succ x h hk, ← hy0, ← hi, hg]
      simp only [hk, ↓reduceDIte, ← hi]
      have hy0u : Function.update y0 i (x i) = y0 := by rw [← hy0i, Function.update_eq_self]
      rw [hy0u, add_smul]
      abel
    rw [← hval]
    calc ‖φ (x i + h i) - φ (x i)‖ ≤ ε' * ‖x i + h i - x i‖ := hmv
      _ = ε' * ‖h i‖ := by rw [add_sub_cancel_left]
      _ ≤ ε' * ‖h‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) hε'0.le
  calc ‖∑ k ∈ Finset.range n, (f (partialPoint x h (k + 1)) - f (partialPoint x h k) - g k)‖
      ≤ ∑ k ∈ Finset.range n, ε' * ‖h‖ := norm_sum_le_of_le _ hstep
    _ = n * ε' * ‖h‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ε * ‖h‖ := by
      rw [hε']
      gcongr
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

/-- **Continuous partials, `C¹`**: on an open `U`, if `f` has partial derivatives `p_i` along the
coordinate lines at every point of `U`, continuous on `U`, then `f` is `C¹` on `U`. -/
theorem contDiffOn_one_of_continuousOn_partials {f : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (p : Fin n → (Fin n → ℝ) → E)
    (hd : ∀ i, ∀ y ∈ U, HasDerivAt (fun t => f (Function.update y i t)) (p i y) (y i))
    (hc : ∀ i, ContinuousOn (p i) U) : ContDiffOn ℝ 1 f U := by
  have hF : ∀ x ∈ U, HasFDerivAt f (∑ i, (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n => ℝ) i).smulRight (p i x)) x := fun x hx =>
    hasFDerivAt_of_continuousAt_partials (hU.mem_nhds hx) p hd
      fun i => (hc i).continuousAt (hU.mem_nhds hx)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx => (hF x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hfd : Set.EqOn (fderiv ℝ f) (fun x => ∑ i, (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n => ℝ) i).smulRight (p i x)) U := fun x hx => (hF x hx).fderiv
  refine (ContDiffOn.congr ?_ hfd)
  rw [contDiffOn_zero]
  exact continuousOn_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)).continuous.comp_continuousOn
      (hc i)

end ClassicalAnalysis

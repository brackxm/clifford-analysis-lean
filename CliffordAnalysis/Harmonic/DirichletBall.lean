/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PoissonRepresentation

/-!
# The Dirichlet problem on the ball, with continuous boundary values

For `f` continuous on `S^{n−1}`, `n ≥ 2`, the Poisson integral tends to `f(η)` as `x → η` from
inside the ball, from every direction (`tendsto_poissonIntegral_nhdsWithin`): with `P[1] = 1`
(`poissonIntegral_one`), `|P[f](x) − f(η)| ≤ ε/2 + 2M(1 − |x|²)/(δ/2)ⁿ`, the kernel being at most
`(1 − |x|²)/(δ/2)ⁿ` at the points `ω` with `|ω − η| ≥ δ` once `|x − η| < δ/2`.  So the Poisson
extension of `f` — `f` on the sphere, `P[f]` inside (`poissonExtension`) — is continuous on the
closed ball, harmonic in the open ball and equal to `f` on the sphere
(`poissonExtension_dirichlet`), and it is the only such function (`eqOn_poissonExtension`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The Poisson integral of `1` is `1` in the open ball, `n ≥ 2`. -/
theorem poissonIntegral_one (hn : 2 ≤ n) {x : 𝔼} (hx : x ∈ ball (0 : 𝔼) 1) :
    poissonIntegral n (fun _ => 1) x = 1 :=
  (eq_poissonIntegral_of_harmonicOnNhd hn (u := fun _ => (1 : ℝ)) continuousOn_const
    (harmonicOnNhd_const 1) hx).symm

/-- **The Poisson integral takes the boundary values in the full sense**: for `f` continuous on
`S^{n−1}` and `η` on the sphere, `P[f](x) → f(η)` as `x → η` inside the ball, `n ≥ 2`. -/
theorem tendsto_poissonIntegral_nhdsWithin (hn : 2 ≤ n) {f : unitSphere n → ℝ} (hf : Continuous f)
    (η : unitSphere n) :
    Tendsto (poissonIntegral n f) (𝓝[ball 0 1] (η : 𝔼)) (𝓝 (f η)) := by
  set σ := (sphereMeasure n).real Set.univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  have hη : ‖(η : 𝔼)‖ = 1 := mem_unitSphere_iff.1 η.2
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- continuity of `f` at `η`
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := η)) (ε / 2) (half_pos hε)
  -- `1 − ‖x‖² → 0` as `x → η`
  have hlim : Tendsto (fun x : 𝔼 => 1 - ‖x‖ ^ 2) (𝓝 (η : 𝔼)) (𝓝 0) := by
    have : Tendsto (fun x : 𝔼 => 1 - ‖x‖ ^ 2) (𝓝 (η : 𝔼)) (𝓝 (1 - ‖(η : 𝔼)‖ ^ 2)) :=
      ((continuous_const.sub (continuous_norm.pow 2)).tendsto _)
    simpa [hη] using this
  set C : ℝ := 2 * (|M| + 1) / (δ / 2) ^ n + 1
  have hC : 0 < C := by positivity
  have hsmall := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 / C by positivity)))
  have hnear : ∀ᶠ x in 𝓝 (η : 𝔼), dist x (η : 𝔼) < δ / 2 := ball_mem_nhds _ (half_pos hδ)
  filter_upwards [nhdsWithin_le_nhds hsmall, nhdsWithin_le_nhds hnear, self_mem_nhdsWithin]
    with x hxs hxη hxB
  have hx1 : ‖x‖ < 1 := by simpa using hxB
  have hA : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  -- the kernel at `x`, and its bound away from `η`
  set K : unitSphere n → ℝ := fun ω => poissonKernelFun n (ω : 𝔼) x
  have hne : ∀ ω : unitSphere n, 0 < ‖x - (ω : 𝔼)‖ := fun ω => by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have hω : ‖(ω : 𝔼)‖ = 1 := mem_unitSphere_iff.1 ω.2
    rw [h, hω] at hx1; exact lt_irrefl _ hx1
  have hKeq : ∀ ω, K ω = (1 - ‖x‖ ^ 2) * (‖x - (ω : 𝔼)‖ ^ n)⁻¹ := fun ω => by
    simp only [K, poissonKernelFun]
    rw [← Real.rpow_natCast ‖x - (ω : 𝔼)‖ 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast ‖x - (ω : 𝔼)‖ n, ← Real.rpow_neg (norm_nonneg _)]
    congr 2; push_cast; ring
  have hK0 : ∀ ω, 0 ≤ K ω := fun ω => by rw [hKeq]; have := hne ω; positivity
  have hKc : Continuous K := by
    have hq : ∀ ω : unitSphere n, ‖x - (ω : 𝔼)‖ ^ 2 ≠ 0 := fun ω => by have := hne ω; positivity
    exact continuous_const.mul ((by fun_prop : Continuous fun ω : unitSphere n =>
      ‖x - (ω : 𝔼)‖ ^ 2).rpow_const fun ω => Or.inl (hq ω))
  have hKfar : ∀ ω : unitSphere n, δ ≤ dist (ω : 𝔼) η →
      K ω ≤ (1 - ‖x‖ ^ 2) / (δ / 2) ^ n := fun ω hω => by
    rw [hKeq, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have h1 : δ / 2 ≤ ‖x - (ω : 𝔼)‖ := by
      have t := dist_triangle (ω : 𝔼) x η
      have e1 : dist (ω : 𝔼) x = ‖x - (ω : 𝔼)‖ := by rw [dist_comm, dist_eq_norm]
      linarith
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 n)
  -- the difference as an integral
  have hi1 : Integrable (fun ω => σ⁻¹ * f ω * K ω) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (by fun_prop)
  have hi2 : Integrable (fun ω => σ⁻¹ * f η * K ω) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (by fun_prop)
  have hone : ∫ ω, σ⁻¹ * K ω ∂sphereMeasure n = 1 := by
    have h := poissonIntegral_one hn hxB
    rw [poissonIntegral] at h
    simpa [K] using h
  have h2 : ∫ ω, σ⁻¹ * f η * K ω ∂sphereMeasure n = f η := by
    rw [show (fun ω => σ⁻¹ * f η * K ω) = fun ω => f η * (σ⁻¹ * K ω) from
      funext fun ω => by ring, integral_const_mul, hone, mul_one]
  have hdiff : poissonIntegral n f x - f η =
      ∫ ω, σ⁻¹ * (f ω - f η) * K ω ∂sphereMeasure n := by
    calc poissonIntegral n f x - f η
        = ∫ ω, σ⁻¹ * f ω * K ω ∂sphereMeasure n - ∫ ω, σ⁻¹ * f η * K ω ∂sphereMeasure n := by
          rw [h2]; rfl
      _ = ∫ ω, (σ⁻¹ * f ω * K ω - σ⁻¹ * f η * K ω) ∂sphereMeasure n :=
          (integral_sub hi1 hi2).symm
      _ = ∫ ω, σ⁻¹ * (f ω - f η) * K ω ∂sphereMeasure n :=
          integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [Real.dist_eq, hdiff]
  -- pointwise bound
  have hbound : ∀ ω, ‖σ⁻¹ * (f ω - f η) * K ω‖ ≤
      ε / 2 * (σ⁻¹ * K ω) + σ⁻¹ * (2 * (|M| + 1) * ((1 - ‖x‖ ^ 2) / (δ / 2) ^ n)) := fun ω => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hσ), abs_of_nonneg (hK0 ω)]
    have hfM : |f ω - f η| ≤ 2 * (|M| + 1) := by
      have h1 := hM ω (Set.mem_univ _); have h2 := hM η (Set.mem_univ _)
      rw [Real.norm_eq_abs] at h1 h2
      calc |f ω - f η| ≤ |f ω| + |f η| := abs_sub _ _
        _ ≤ 2 * (|M| + 1) := by linarith [le_abs_self M]
    by_cases hω : dist (ω : 𝔼) η < δ
    · have h := (hfδ (by simpa [Subtype.dist_eq] using hω)).le
      rw [Real.dist_eq] at h
      have : 0 ≤ σ⁻¹ * (2 * (|M| + 1) * ((1 - ‖x‖ ^ 2) / (δ / 2) ^ n)) := by positivity
      nlinarith [hK0 ω, inv_pos.2 hσ, mul_le_mul_of_nonneg_right h (hK0 ω)]
    · have hfar := hKfar ω (not_lt.1 hω)
      have : 0 ≤ ε / 2 * (σ⁻¹ * K ω) := by have := hK0 ω; positivity
      have h3 : |f ω - f η| * K ω ≤ 2 * (|M| + 1) * ((1 - ‖x‖ ^ 2) / (δ / 2) ^ n) :=
        mul_le_mul hfM hfar (hK0 ω) (by positivity)
      nlinarith [inv_pos.2 hσ]
  have hint : Integrable (fun ω : unitSphere n => ε / 2 * (σ⁻¹ * K ω) +
      σ⁻¹ * (2 * (|M| + 1) * ((1 - ‖x‖ ^ 2) / (δ / 2) ^ n))) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (by fun_prop)
  calc |∫ ω, σ⁻¹ * (f ω - f η) * K ω ∂sphereMeasure n|
      ≤ ∫ ω, (ε / 2 * (σ⁻¹ * K ω) + σ⁻¹ * (2 * (|M| + 1) * ((1 - ‖x‖ ^ 2) / (δ / 2) ^ n)))
          ∂sphereMeasure n := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
    _ = ε / 2 + 2 * (|M| + 1) * ((1 - ‖x‖ ^ 2) / (δ / 2) ^ n) := by
        rw [integral_add (integrable_sphereMeasure_of_continuous (by fun_prop))
          (integrable_const _), integral_const_mul, hone, integral_const, smul_eq_mul]
        change _ + σ * _ = _
        field_simp
    _ < ε := by
        have hq : 2 * (|M| + 1) / (δ / 2) ^ n ≤ C := by simp only [C]; linarith
        have h1 : 2 * (|M| + 1) * ((1 - ‖x‖ ^ 2) / (δ / 2) ^ n) ≤ C * (1 - ‖x‖ ^ 2) := by
          calc 2 * (|M| + 1) * ((1 - ‖x‖ ^ 2) / (δ / 2) ^ n)
              = 2 * (|M| + 1) / (δ / 2) ^ n * (1 - ‖x‖ ^ 2) := by ring
            _ ≤ C * (1 - ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right hq hA
        have h2 : C * (1 - ‖x‖ ^ 2) < ε / 2 := by
          have := (lt_div_iff₀ hC).1 (by simpa using hxs)
          linarith
        linarith

open Classical in
/-- **The Poisson extension** of `f` on `S^{n−1}`: `f` on the sphere, its Poisson integral elsewhere. -/
def poissonExtension (n : ℕ) (f : unitSphere n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : x ∈ unitSphere n then f ⟨x, h⟩ else poissonIntegral n f x

/-- Inside the ball the Poisson extension is the Poisson integral. -/
theorem poissonExtension_eqOn_ball (f : unitSphere n → ℝ) :
    Set.EqOn (poissonExtension n f) (poissonIntegral n f) (ball 0 1) := fun x hx => by
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have : x ∉ unitSphere n := fun h => by rw [mem_unitSphere_iff.1 h] at hx1; exact lt_irrefl _ hx1
  simp only [poissonExtension, this, ↓reduceDIte]

/-- **The Dirichlet problem on the ball for continuous data**, `n ≥ 2`: the Poisson
extension of `f` continuous on `S^{n−1}` is continuous on the closed ball, harmonic in the open
ball, and equal to `f` on the sphere. -/
theorem poissonExtension_dirichlet (hn : 2 ≤ n) {f : unitSphere n → ℝ} (hf : Continuous f) :
    ContinuousOn (poissonExtension n f) (closedBall 0 1) ∧
      HarmonicOnNhd (poissonExtension n f) (ball 0 1) ∧
      ∀ ω : unitSphere n, poissonExtension n f ω = f ω := by
  have hP := harmonicOnNhd_poissonIntegral hf (n := n)
  have heq := poissonExtension_eqOn_ball (n := n) f
  have hbd : ∀ ω : unitSphere n, poissonExtension n f ω = f ω := fun ω => by
    simp only [poissonExtension, ω.2, ↓reduceDIte]
  have hharm : HarmonicOnNhd (poissonExtension n f) (ball 0 1) := fun x hx =>
    (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) heq)).2 (hP x hx)
  refine ⟨fun x hx => ?_, hharm, hbd⟩
  rcases (mem_closedBall.1 hx).lt_or_eq with h | h
  · exact (hharm x (mem_ball.2 h)).1.continuousAt.continuousWithinAt
  · have hxs : x ∈ unitSphere n := by simpa [dist_zero_right] using h
    rw [← ball_union_sphere]
    refine ContinuousWithinAt.union ?_ ?_
    · have h1 := tendsto_poissonIntegral_nhdsWithin hn hf ⟨x, hxs⟩
      rw [ContinuousWithinAt, hbd ⟨x, hxs⟩]
      exact h1.congr' (eventuallyEq_nhdsWithin_of_eqOn heq).symm
    · rw [ContinuousWithinAt, nhdsWithin_eq_map_subtype_coe hxs, tendsto_map'_iff]
      have : (poissonExtension n f ∘ Subtype.val : unitSphere n → ℝ) = f :=
        funext fun ω => hbd ω
      rw [this, hbd ⟨x, hxs⟩]
      exact hf.continuousAt

/-- **Uniqueness**: a function continuous on the closed ball, harmonic in the open ball and equal
to `f` on the sphere is the Poisson extension of `f` there, `n ≥ 2`. -/
theorem eqOn_poissonExtension (hn : 2 ≤ n) {f : unitSphere n → ℝ} {u : 𝔼 → ℝ}
    (hc : ContinuousOn u (closedBall 0 1)) (hu : HarmonicOnNhd u (ball 0 1))
    (hb : ∀ ω : unitSphere n, u ω = f ω) :
    Set.EqOn u (poissonExtension n f) (closedBall 0 1) := fun x hx => by
  rcases (mem_closedBall.1 hx).lt_or_eq with h | h
  · rw [poissonExtension_eqOn_ball f (mem_ball.2 h),
      eq_poissonIntegral_of_harmonicOnNhd hn hc hu (mem_ball.2 h)]
    congr 1
    funext ω
    exact hb ω
  · have hxs : x ∈ unitSphere n := by simpa [dist_zero_right] using h
    rw [show poissonExtension n f x = f ⟨x, hxs⟩ by simp only [poissonExtension, hxs, ↓reduceDIte]]
    exact hb ⟨x, hxs⟩

end CliffordAnalysis

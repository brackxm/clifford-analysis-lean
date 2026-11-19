/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PoissonHarmonic
public import ClassicalAnalysis.PotentialTheory.MaximumPrinciple
public import ClassicalAnalysis.PotentialTheory.HarmonicConstructions

/-!
# Harmonic functions are Poisson integrals; the mean-value property

For `n ≥ 2`, a real function `u` harmonic in the open unit ball of `ℝⁿ`, in mathlib's sense, and
continuous on the closed ball is the Poisson integral of its boundary values
(`eq_poissonIntegral_of_harmonicOnNhd`): the Dirichlet problem for continuous data has at most one
solution, and `Harmonic/PoissonHarmonic.lean` gives one.  At the centre the kernel is `1`, so `u(0)`
is the mean of `u` over the unit sphere (`eq_inv_mul_integral_of_harmonicOnNhd`).  Rescaling
(`ClassicalAnalysis/PotentialTheory/HarmonicConstructions.lean`) and testing against continuous linear functionals give the
mean-value property on every ball, for values in any real Banach space
(`eq_inv_smul_integral_of_harmonicOnNhd`).

## The argument

`w = u − P[u]` is harmonic in the ball.  Given `δ > 0`, choose `ρ < 1` so close to `1` that
`|u(ρη) − u(η)| < δ/2` (uniform continuity of `u` on the compact closed ball) and
`|P[u](ρη) − u(η)| < δ/2` (the uniform boundary values) for all `η ∈ S^{n−1}`.  Then `|w| < δ` on
the sphere of radius `ρ`, so `|w| ≤ δ` in the ball of radius `ρ` by the weak maximum principle
(`ClassicalAnalysis/PotentialTheory/MaximumPrinciple.lean`).  No divergence theorem is used.  The boundary estimate —
`|u − P[u]| ≤ δ` on the spheres about the centre of radius close to `R`, for `u` continuous up to the
sphere (`eventually_abs_sub_poissonIntegral_le`) — is shared with the removable singularity and the
converse of the mean-value property.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

section PoissonRepresentation

variable {n : ℕ}

/-- `c + r ω ∈ B̄(c, r)` for `ω` on the unit sphere and `r ≥ 0`. -/
theorem add_smul_mem_closedBall (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (ω : unitSphere n) : c + r • (ω : EuclideanSpace ℝ (Fin n)) ∈ closedBall c r := by
  have hω : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unitSphere_iff.1 ω.2
  simp [norm_smul, hω, abs_of_nonneg hr]

/-- `ρ/r → 1⁻` as `ρ → r⁻`. -/
theorem tendsto_div_nhdsLT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ρ : ℝ => ρ / r) (𝓝[<] r) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun ρ : ℝ => ρ / r) (𝓝 r) (𝓝 (r / r)) :=
      (continuous_id.div_const r).tendsto r
    rw [div_self hr.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < r)
    show ρ / r < 1
    rwa [div_lt_one hr]

/-- **A function continuous up to the sphere is close to its Poisson integral near the sphere**:
for `u` continuous on the shell `R/2 ≤ |y − c| ≤ R` and `P[u]` its Poisson integral on `B(c, R)`,
`|u − P[u]| ≤ δ` on every sphere about `c` of radius close enough to `R`, `n ≥ 2` — uniform
continuity of `u` on the compact shell and the uniform boundary values of the Poisson integral. -/
theorem eventually_abs_sub_poissonIntegral_le (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u {y | R / 2 ≤ dist y c ∧ dist y c ≤ R}) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ρ in 𝓝[<] R, ∀ y : EuclideanSpace ℝ (Fin n), dist y c = ρ →
      |u y - poissonIntegral n (fun ω => u (c + R • (ω : EuclideanSpace ℝ (Fin n))))
        (R⁻¹ • (y - c))| ≤ δ := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := {y | R / 2 ≤ dist y c ∧ dist y c ≤ R}
  have hKc : IsCompact K :=
    isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const))
      (isBounded_closedBall (x := c) (r := R) |>.subset fun y hy => mem_closedBall.2 hy.2)
  have hsph : ∀ ω : unitSphere n, c + R • (ω : EuclideanSpace ℝ (Fin n)) ∈ K := fun ω => by
    have hω : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unitSphere_iff.1 ω.2
    simp only [K, Set.mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, hω,
      Real.norm_eq_abs, abs_of_pos hR, mul_one]
    constructor <;> linarith
  set f : unitSphere n → ℝ := fun ω => u (c + R • (ω : EuclideanSpace ℝ (Fin n)))
  have hf : Continuous f := hu.comp_continuous (by fun_prop) hsph
  obtain ⟨η₀, hη₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hu) (δ / 2) (by positivity)
  have hTU := (Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_poissonIntegral hn hf) (δ / 2) (by positivity))
  have hmax : max (R / 2) (R - η₀) < R := max_lt (by linarith) (by linarith)
  filter_upwards [(tendsto_div_nhdsLT hR).eventually hTU, Ioo_mem_nhdsLT hmax] with ρ hρTU hρ
  intro y hy
  obtain ⟨hρl, hρr⟩ := hρ
  have hρ0 : 0 < ρ := by linarith [le_max_left (R / 2) (R - η₀)]
  have hy' : ‖y - c‖ = ρ := by rw [← dist_eq_norm, hy]
  set η : unitSphere n := ⟨ρ⁻¹ • (y - c), by
    rw [mem_unitSphere_iff, norm_smul, hy', Real.norm_eq_abs, abs_inv, abs_of_pos hρ0,
      inv_mul_cancel₀ hρ0.ne']⟩
  have hyη : y = c + ρ • (η : EuclideanSpace ℝ (Fin n)) := by
    simp [η, smul_smul, mul_inv_cancel₀ hρ0.ne']
  have hηn : ‖(η : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unitSphere_iff.1 η.2
  have h1 : dist (u y) (u (c + R • (η : EuclideanSpace ℝ (Fin n)))) < δ / 2 := by
    refine huc y ⟨?_, ?_⟩ _ (hsph η) ?_
    · rw [hy]; linarith [le_max_left (R / 2) (R - η₀)]
    · rw [hy]; exact hρr.le
    · rw [hyη, dist_eq_norm, show c + ρ • (η : EuclideanSpace ℝ (Fin n)) -
          (c + R • (η : EuclideanSpace ℝ (Fin n))) = (ρ - R) • (η : EuclideanSpace ℝ (Fin n)) by
          module, norm_smul, hηn, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith [le_max_right (R / 2) (R - η₀)]
  have h2 := hρTU η
  have hPy : R⁻¹ • (y - c) = (ρ / R) • (η : EuclideanSpace ℝ (Fin n)) := by
    rw [hyη, add_sub_cancel_left, smul_smul]; congr 1; field_simp
  rw [Real.dist_eq] at h1 h2
  rw [hPy]
  calc |u y - poissonIntegral n f ((ρ / R) • (η : EuclideanSpace ℝ (Fin n)))|
      = |(u y - u (c + R • (η : EuclideanSpace ℝ (Fin n)))) +
          (f η - poissonIntegral n f ((ρ / R) • (η : EuclideanSpace ℝ (Fin n))))| := by
        simp only [f]; ring_nf
    _ ≤ |u y - u (c + R • (η : EuclideanSpace ℝ (Fin n)))| +
          |f η - poissonIntegral n f ((ρ / R) • (η : EuclideanSpace ℝ (Fin n)))| := abs_add_le _ _
    _ ≤ δ := by linarith

/-- **Uniqueness for the Dirichlet problem on the ball**: a function harmonic in the open unit ball
and continuous on the closed ball is the Poisson integral of its boundary values, `n ≥ 2`. -/
theorem eq_poissonIntegral_of_harmonicOnNhd (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn u (closedBall 0 1)) (hu : HarmonicOnNhd u (ball 0 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    u x = poissonIntegral n (fun ω => u ω) x := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set f : unitSphere n → ℝ := fun ω => u ω
  have hf : Continuous f :=
    hc.comp_continuous continuous_subtype_val fun ω => sphere_subset_closedBall ω.2
  set w := u - poissonIntegral n f
  have hw : HarmonicOnNhd w (ball 0 1) := hu.sub (harmonicOnNhd_poissonIntegral hf)
  suffices h : ∀ δ > 0, |w x| ≤ δ by
    have : w x = 0 := abs_nonpos_iff.mp (le_of_forall_pos_le_add fun δ hδ => by simpa using h δ hδ)
    simpa [w, sub_eq_zero] using this
  intro δ hδ
  have hS : {y : EuclideanSpace ℝ (Fin n) | 1 / 2 ≤ dist y 0 ∧ dist y 0 ≤ 1} ⊆ closedBall 0 1 :=
    fun y hy => mem_closedBall.2 hy.2
  have hx1 : ‖x‖ < 1 := by simpa using hx
  obtain ⟨ρ, hρTU, hρ⟩ := ((eventually_abs_sub_poissonIntegral_le hn one_pos (hc.mono hS) hδ).and
    (Ioo_mem_nhdsLT hx1)).exists
  obtain ⟨hρx, hρ1⟩ := hρ
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg x) hρx
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  refine abs_le_of_forall_frontier_abs_le isOpen_ball isBounded_ball ?_
    (hw.mono (ball_subset_ball hρ1.le)) ?_ (subset_closure (by simpa using hρx))
  · rw [closure_ball _ hρ0.ne']
    exact hw.continuousOn.mono hsub
  · intro y hy
    rw [frontier_ball _ hρ0.ne'] at hy
    have := hρTU y hy
    simpa [w, f] using this

/-- The mean-value property on the unit ball, for real functions. -/
theorem eq_inv_mul_integral_of_harmonicOnNhd (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn u (closedBall 0 1)) (hu : HarmonicOnNhd u (ball 0 1)) :
    u 0 = ((sphereMeasure n).real Set.univ)⁻¹ * ∫ ω, u ω ∂sphereMeasure n := by
  rw [eq_poissonIntegral_of_harmonicOnNhd hn hc hu (mem_ball_self one_pos), poissonIntegral,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hω : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unitSphere_iff.mp ω.2
  simp [poissonKernelFun, hω]

/-- `z ↦ c + rz` maps the unit ball onto `B(c, r)`: harmonicity on `B(c, r)` pulls back. -/
theorem harmonicOnNhd_comp_add_smul_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin n) → F} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (ball c r)) :
    HarmonicOnNhd (fun z => u (c + r • z)) (ball 0 1) := fun z hz => by
  refine harmonicAt_comp_add_smul (hu _ ?_)
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have : ‖z‖ < 1 := by simpa using hz
  nlinarith

/-- `z ↦ c + rz` maps the closed unit ball onto `B̄(c, r)`: continuity there pulls back. -/
theorem continuousOn_comp_add_smul_closedBall {F : Type*} [TopologicalSpace F]
    {u : EuclideanSpace ℝ (Fin n) → F} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn u (closedBall c r)) :
    ContinuousOn (fun z => u (c + r • z)) (closedBall 0 1) :=
  hc.comp (by fun_prop) fun z hz => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    have : ‖z‖ ≤ 1 := by simpa using hz
    nlinarith

/-- The Poisson integral on the ball `B(c, r)`, `y ↦ P[f]((y − c)/r)`, is harmonic there. -/
theorem harmonicOnNhd_poissonIntegral_ball {f : unitSphere n → ℝ} (hf : Continuous f)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    HarmonicOnNhd (fun y => poissonIntegral n f (r⁻¹ • (y - c))) (ball c r) := fun y hy => by
  have hy' : -(r⁻¹ • c) + r⁻¹ • y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [neg_add_eq_sub, ← smul_sub, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hr, inv_mul_lt_one₀ hr, ← dist_eq_norm]
    exact hy
  have h := harmonicAt_comp_add_smul (harmonicOnNhd_poissonIntegral hf _ hy')
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h
  simp only [smul_sub]
  congr 1
  abel

/-- **The Poisson representation on every ball**: a function harmonic in `B(c, r)` and continuous
on its closure is `u(x) = P[ω ↦ u(c + rω)]((x − c)/r)` there, `n ≥ 2`. -/
theorem eq_poissonIntegral_ball_of_harmonicOnNhd (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn u (closedBall c r)) (hu : HarmonicOnNhd u (ball c r))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball c r) :
    u x = poissonIntegral n (fun ω => u (c + r • (ω : EuclideanSpace ℝ (Fin n))))
      (r⁻¹ • (x - c)) := by
  have hz : r⁻¹ • (x - c) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      inv_mul_lt_one₀ hr, ← dist_eq_norm]
    exact hx
  have h := eq_poissonIntegral_of_harmonicOnNhd hn
    (continuousOn_comp_add_smul_closedBall hr hc) (harmonicOnNhd_comp_add_smul_ball hr hu) hz
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel] at h
  exact h

/-- **The mean-value property**: a function harmonic in the open ball `B(c, r)`, with values in
any real Banach space, and continuous on the closed ball takes at the centre its mean over the
sphere, `u(c) = σ(S^{n−1})⁻¹ ∫ u(c + rω) dσ(ω)`, `n ≥ 2`.  Rescale to the unit ball and test
against continuous linear functionals. -/
theorem eq_inv_smul_integral_of_harmonicOnNhd (hn : 2 ≤ n) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {u : EuclideanSpace ℝ (Fin n) → F}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn u (closedBall c r))
    (hu : HarmonicOnNhd u (ball c r)) :
    u c = ((sphereMeasure n).real Set.univ)⁻¹ •
      ∫ ω, u (c + r • (ω : EuclideanSpace ℝ (Fin n))) ∂sphereMeasure n := by
  set v : EuclideanSpace ℝ (Fin n) → F := fun z => u (c + r • z)
  have hv : HarmonicOnNhd v (ball 0 1) := harmonicOnNhd_comp_add_smul_ball hr hu
  have hvc : ContinuousOn v (closedBall 0 1) := continuousOn_comp_add_smul_closedBall hr hc
  have hint : Integrable (fun ω : unitSphere n => v ω) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous
      (hvc.comp_continuous continuous_subtype_val fun ω => sphere_subset_closedBall ω.2)
  change u c = _ • ∫ ω, v ω ∂sphereMeasure n
  have hv0 : u c = v 0 := by simp [v]
  rw [hv0, SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro g
  rw [map_smul, ← g.integral_comp_comm hint, smul_eq_mul]
  exact eq_inv_mul_integral_of_harmonicOnNhd hn (g.continuous.comp_continuousOn hvc)
    (hv.comp_CLM g)

end PoissonRepresentation

end CliffordAnalysis

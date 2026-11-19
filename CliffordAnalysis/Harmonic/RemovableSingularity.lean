/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PoissonRepresentation
public import ClassicalAnalysis.PotentialTheory.NewtonianPotential
public import CliffordAnalysis.Spherical.OuterHarmonic
public import CliffordAnalysis.Spherical.RadialIntegrability

/-!
# Removable singularities, and the converse of Kelvin's characterization

A function harmonic on the punctured ball `B(0, R) ∖ {0}` of `ℝⁿ` that is small at the centre
against the fundamental solution — `|x|^{n−2} u(x) → 0` for `n ≥ 3`, `u(x)/log|x| → 0` for `n = 2` —
is, off the centre, the Poisson integral of its values on a smaller sphere
(`eq_poissonIntegral_of_punctured`, `eq_poissonIntegral_of_punctured_two`, both from
`eq_poissonIntegral_of_punctured_of_barrier`), so it becomes harmonic on `B(0, R)` once its value at
`0` is corrected (`exists_harmonicOnNhd_update_of_punctured`,
`exists_harmonicOnNhd_update_of_punctured_two`, coordinatewise
`exists_harmonicOnNhd_update_of_punctured_pi`).  With the Kelvin transform this is the converse
half of [DSS92, II.0.2.5, p. 155] (`exists_update_harmonicOnNhd_of_kelvinTransform`): if `K[u]` is
harmonic outside `B̄(0, 1/R)` and vanishes at infinity, then `u` is harmonic in `B(0, R)`; the
forward half is `kelvinTransform_harmonic_and_tendsto_cocompact` (`Spherical/OuterHarmonic.lean`).

## The argument

The comparison on annuli with the Newtonian potential `|x|^{2−n}`, or `log(1/|x|)` in the plane, as
barrier (`ClassicalAnalysis/PotentialTheory/NewtonianPotential.lean`) shows that `u − P[u]`, with `P[u]` the Poisson integral on a
sphere of radius `r`, vanishes on the punctured ball of radius `r`; the Poisson integral is
harmonic at the centre.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `r ω` lies on the punctured closed ball of radius `r > 0`, for `ω` on the unit sphere. -/
theorem smul_mem_closedBall_diff_zero {r : ℝ} (hr : 0 < r) (ω : unitSphere n) :
    r • (ω : 𝔼) ∈ closedBall (0 : 𝔼) r \ {0} := by
  have hω : ‖(ω : 𝔼)‖ = 1 := mem_unitSphere_iff.1 ω.2
  refine ⟨by simp [norm_smul, hω, abs_of_pos hr], fun h0 => ?_⟩
  have := congrArg norm (Set.mem_singleton_iff.1 h0)
  simp [norm_smul, hω, abs_of_pos hr] at this; linarith

/-- `|y|^{n−2} (|y|²)^{(2−n)/2} = 1` for `y ≠ 0`, `n ≥ 2`. -/
theorem norm_pow_mul_norm_sq_rpow_eq_one (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) :
    ‖y‖ ^ (n - 2) * (‖y‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y),
    ← Real.rpow_add (norm_pos_iff.2 hy), Nat.cast_sub hn]
  push_cast
  ring_nf
  simp

/-- **A harmonic function on the punctured closed ball, small against a radial barrier at the
centre, is the Poisson integral of its values on the sphere of radius `r`**, off the centre, `n ≥ 2`.
The barrier `φ(|y|)` is harmonic and nonnegative on the punctured ball and tends to `∞` at `0`.
`u − P[u]` is harmonic on the punctured ball, `o(φ)` at the centre (`P[u]` is bounded there) and
small on the spheres of radius close to `r` (`eventually_abs_sub_poissonIntegral_le`); the comparison
`le_zero_of_harmonicOnNhd_punctured_of_barrier`, applied to `±(u − P[u])`, makes it `0`. -/
theorem eq_poissonIntegral_of_punctured_of_barrier (hn : 2 ≤ n) {u : 𝔼 → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (closedBall 0 r \ {0})) {φ : ℝ → ℝ}
    (hφh : HarmonicOnNhd (fun y : 𝔼 => φ ‖y‖) (ball 0 r \ {0}))
    (hφ0 : ∀ s, 0 < s → s < r → 0 ≤ φ s)
    (hφlim : Tendsto (fun y : 𝔼 => φ ‖y‖) (𝓝[≠] 0) atTop)
    (hsmall : ∀ ε > 0, ∀ᶠ y in 𝓝[≠] (0 : 𝔼), |u y| ≤ ε * φ ‖y‖)
    {x : 𝔼} (hx0 : x ≠ 0) (hxr : ‖x‖ < r) :
    u x = poissonIntegral n (fun ω => u (r • (ω : 𝔼))) (r⁻¹ • x) := by
  set f : unitSphere n → ℝ := fun ω => u (r • (ω : 𝔼))
  have hf : Continuous f :=
    hu.continuousOn.comp_continuous (by fun_prop) (smul_mem_closedBall_diff_zero hr)
  set P : 𝔼 → ℝ := fun y => poissonIntegral n f (r⁻¹ • y)
  have hP : HarmonicOnNhd P (ball 0 r) := by simpa using harmonicOnNhd_poissonIntegral_ball hf 0 hr
  set h : 𝔼 → ℝ := u - P
  have hh : HarmonicOnNhd h (ball 0 r \ {0}) :=
    (hu.mono (Set.sdiff_subset_sdiff_left ball_subset_closedBall)).sub
      (hP.mono Set.sdiff_subset)
  -- `|h| = o(φ)` at the origin
  have hsm : ∀ ε > 0, ∀ᶠ y in 𝓝[≠] (0 : 𝔼), |h y| ≤ ε * φ ‖y‖ := by
    intro ε hε
    have hP0 : ContinuousAt P 0 := (hP 0 (mem_ball_self hr)).1.continuousAt
    have hPb : ∀ᶠ y in 𝓝[≠] (0 : 𝔼), |P y| ≤ |P 0| + 1 := by
      have := hP0.abs.eventually (gt_mem_nhds (lt_add_one |P 0|))
      exact (this.mono fun y hy => hy.le).filter_mono nhdsWithin_le_nhds
    filter_upwards [hPb, hφlim.eventually_ge_atTop (2 * (|P 0| + 1) / ε),
      hsmall (ε / 2) (half_pos hε)] with y hPy hΦy huy
    have hPy' : |P y| ≤ ε / 2 * φ ‖y‖ := by
      have := (div_le_iff₀' hε).1 (by linarith [hΦy] : 2 * (|P 0| + 1) / ε ≤ φ ‖y‖)
      linarith
    calc |h y| = |u y - P y| := rfl
      _ ≤ |u y| + |P y| := abs_sub _ _
      _ ≤ ε * φ ‖y‖ := by linarith
  -- `|h| → 0` on spheres of radius `ρ → r⁻`
  have hbd : ∀ δ > 0, ∀ᶠ ρ in 𝓝[<] r, ∀ y : 𝔼, ‖y‖ = ρ → |h y| ≤ δ := by
    intro δ hδ
    have hS : {y : 𝔼 | r / 2 ≤ dist y 0 ∧ dist y 0 ≤ r} ⊆ closedBall 0 r \ {0} := fun y hy =>
      ⟨mem_closedBall.2 hy.2, fun h0 => by
        rw [Set.mem_singleton_iff] at h0; subst h0
        have := hy.1; simp at this; linarith⟩
    filter_upwards [eventually_abs_sub_poissonIntegral_le (by omega) hr
      (hu.continuousOn.mono hS) hδ] with ρ hρ y hy
    have := hρ y (by rwa [dist_zero_right])
    simpa [h, P, f] using this
  have hle := le_zero_of_harmonicOnNhd_punctured_of_barrier hh hφh hφ0 hφlim
    (fun ε hε => (hsm ε hε).mono fun y hy => le_of_abs_le hy)
    (fun δ hδ => (hbd δ hδ).mono fun ρ hρ y hy => le_of_abs_le (hρ y hy)) hx0 hxr
  have hge := le_zero_of_harmonicOnNhd_punctured_of_barrier hh.neg hφh hφ0 hφlim
    (fun ε hε => (hsm ε hε).mono fun y hy => (neg_le_abs (h y)).trans hy)
    (fun δ hδ => (hbd δ hδ).mono fun ρ hρ y hy => (neg_le_abs (h y)).trans (hρ y hy))
    hx0 hxr
  simp only [h, Pi.sub_apply, Pi.neg_apply] at hle hge
  linarith

/-- **A harmonic function on the punctured closed ball that is `o(|x|^{2−n})` at the centre is the
Poisson integral of its values on the sphere of radius `r`**, off the centre, `n ≥ 3`: the barrier is
the Newtonian potential `|x|^{2−n}`. -/
theorem eq_poissonIntegral_of_punctured (hn : 3 ≤ n) {u : 𝔼 → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (closedBall 0 r \ {0}))
    (hsmall : Tendsto (fun x : 𝔼 => ‖x‖ ^ (n - 2) * u x) (𝓝[≠] 0) (𝓝 0))
    {x : 𝔼} (hx0 : x ≠ 0) (hxr : ‖x‖ < r) :
    u x = poissonIntegral n (fun ω => u (r • (ω : 𝔼))) (r⁻¹ • x) := by
  have hfin : Module.finrank ℝ 𝔼 = n := finrank_euclideanSpace_fin
  set a : ℝ := (2 - (n : ℝ)) / 2
  have ha : a < 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [a]; linarith
  have hφh : HarmonicOnNhd (fun y : 𝔼 => (‖y‖ ^ 2) ^ a) (ball 0 r \ {0}) := by
    have := harmonicOnNhd_norm_sq_rpow (E := 𝔼)
    rw [hfin] at this
    exact this.mono fun y hy => hy.2
  refine eq_poissonIntegral_of_punctured_of_barrier (by omega) hr hu (φ := fun s => (s ^ 2) ^ a)
    hφh (fun s _ _ => Real.rpow_nonneg (by positivity) _) (tendsto_norm_sq_rpow_nhdsNE ha)
    (fun ε hε => ?_) hx0 hxr
  have hu' := (hsmall.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < ε by simpa using hε))
  filter_upwards [hu', self_mem_nhdsWithin] with y huy (hy : y ≠ 0)
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hΦeq : ‖y‖ ^ (n - 2) * (‖y‖ ^ 2) ^ a = 1 :=
    norm_pow_mul_norm_sq_rpow_eq_one (by omega) hy
  have hΦpos : 0 < (‖y‖ ^ 2) ^ a := Real.rpow_pos_of_pos (by positivity) _
  have hupos : 0 < ‖y‖ ^ (n - 2) := by positivity
  rw [abs_mul, abs_of_pos hupos] at huy
  have : |u y| = ‖y‖ ^ (n - 2) * |u y| * (‖y‖ ^ 2) ^ a := by
    rw [mul_comm (‖y‖ ^ (n - 2)), mul_assoc, hΦeq, mul_one]
  rw [this]
  exact mul_le_mul_of_nonneg_right huy.le hΦpos.le

/-- **Removing the singularity once the Poisson identity holds**: if `u` is harmonic on
`B(0, R) ∖ {0}` and equals, off the centre, the Poisson integral of its values on a sphere of radius
`r < R`, then `u` with its value at `0` corrected is harmonic on `B(0, R)`. -/
theorem exists_harmonicOnNhd_update_of_eq_poissonIntegral {u : 𝔼 → ℝ} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (heq : ∀ x : 𝔼, x ≠ 0 → ‖x‖ < r →
      u x = poissonIntegral n (fun ω => u (r • (ω : 𝔼))) (r⁻¹ • x)) :
    ∃ c, HarmonicOnNhd (Function.update u 0 c) (ball 0 R) := by
  have hu' : HarmonicOnNhd u (closedBall 0 r \ {0}) :=
    hu.mono (Set.sdiff_subset_sdiff_left (closedBall_subset_ball hrR))
  set f : unitSphere n → ℝ := fun ω => u (r • (ω : 𝔼))
  have hf : Continuous f :=
    hu'.continuousOn.comp_continuous (by fun_prop) (smul_mem_closedBall_diff_zero hr)
  set P : 𝔼 → ℝ := fun y => poissonIntegral n f (r⁻¹ • y)
  have hP := by simpa using harmonicOnNhd_poissonIntegral_ball hf 0 hr
  refine ⟨P 0, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    refine (harmonicAt_congr_nhds ?_).2 (hP 0 (mem_ball_self hr))
    filter_upwards [ball_mem_nhds (0 : 𝔼) hr] with y hy
    by_cases hy0 : y = 0
    · subst hy0; simp [P]
    · rw [Function.update_of_ne hy0]
      exact heq y hy0 (mem_ball_zero_iff.1 hy)
  · refine (harmonicAt_congr_nhds ?_).2 (hu x ⟨hx, hx0⟩)
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    exact Function.update_of_ne hy _ _

/-- **The removable singularity theorem**, `n ≥ 3`: a function harmonic on the punctured ball
`B(0, R) ∖ {0}` with `|x|^{n−2} u(x) → 0` at the centre becomes harmonic on `B(0, R)` once its value
at `0` is corrected; the corrected value is that of the Poisson integral on `B(0, R/2)`. -/
theorem exists_harmonicOnNhd_update_of_punctured (hn : 3 ≤ n) {u : 𝔼 → ℝ} {R : ℝ}
    (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hsmall : Tendsto (fun x : 𝔼 => ‖x‖ ^ (n - 2) * u x) (𝓝[≠] 0) (𝓝 0)) :
    ∃ c, HarmonicOnNhd (Function.update u 0 c) (ball 0 R) := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, fun x hx => absurd (mem_ball_zero_iff.1 hx) (not_lt.2 (hR.trans (norm_nonneg x)))⟩
  have hu' : HarmonicOnNhd u (closedBall 0 (R / 2) \ {0}) :=
    hu.mono (Set.sdiff_subset_sdiff_left (closedBall_subset_ball (half_lt_self hR)))
  exact exists_harmonicOnNhd_update_of_eq_poissonIntegral (half_pos hR) (half_lt_self hR) hu
    fun x hx0 hxr => eq_poissonIntegral_of_punctured hn (half_pos hR) hu' hsmall hx0 hxr

/-- **The removable singularity in the plane**: a function harmonic on the punctured closed disc
of radius `r ≤ 1` with `u(x)/log|x| → 0` at the centre is, off the centre, the Poisson integral of
its values on the circle of radius `r`; the barrier is `log(1/|x|)`. -/
theorem eq_poissonIntegral_of_punctured_two {u : EuclideanSpace ℝ (Fin 2) → ℝ} {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hu : HarmonicOnNhd u (closedBall 0 r \ {0}))
    (hsmall : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) => u x / Real.log ‖x‖) (𝓝[≠] 0) (𝓝 0))
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0) (hxr : ‖x‖ < r) :
    u x = poissonIntegral 2 (fun ω => u (r • (ω : EuclideanSpace ℝ (Fin 2)))) (r⁻¹ • x) := by
  have hφh : HarmonicOnNhd (fun y : EuclideanSpace ℝ (Fin 2) => -Real.log ‖y‖)
      (ball 0 r \ {0}) :=
    (harmonicOnNhd_neg_log_norm (by simp)).mono fun y hy => hy.2
  refine eq_poissonIntegral_of_punctured_of_barrier le_rfl hr hu (φ := fun s => -Real.log s) hφh
    (fun s hs hsr => neg_nonneg.2 (Real.log_nonpos hs.le (by linarith)))
    tendsto_neg_log_norm_nhdsNE (fun ε hε => ?_) hx0 hxr
  have hu' := (hsmall.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < ε by simpa using hε))
  have hsm : ∀ᶠ y in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), ‖y‖ < 1 :=
    nhdsWithin_le_nhds (Filter.mem_of_superset (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
      one_pos) fun y hy => mem_ball_zero_iff.1 hy)
  filter_upwards [hu', hsm, self_mem_nhdsWithin] with y huy hy1 (hy : y ≠ 0)
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hlog : Real.log ‖y‖ < 0 := Real.log_neg hny hy1
  rw [abs_div, abs_of_neg hlog, div_lt_iff₀ (by linarith)] at huy
  linarith

/-- **The removable singularity theorem in the plane**: a function harmonic on the punctured disc
`B(0, R) ∖ {0}` with `u(x)/log|x| → 0` at the centre becomes harmonic on `B(0, R)` once its value at
`0` is corrected. -/
theorem exists_harmonicOnNhd_update_of_punctured_two {u : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hsmall : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) => u x / Real.log ‖x‖) (𝓝[≠] 0) (𝓝 0)) :
    ∃ c, HarmonicOnNhd (Function.update u 0 c) (ball 0 R) := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, fun x hx => absurd (mem_ball_zero_iff.1 hx) (not_lt.2 (hR.trans (norm_nonneg x)))⟩
  set r := min (R / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hR) (by norm_num)
  have hrR : r < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hu' : HarmonicOnNhd u (closedBall 0 r \ {0}) :=
    hu.mono (Set.sdiff_subset_sdiff_left (closedBall_subset_ball hrR))
  exact exists_harmonicOnNhd_update_of_eq_poissonIntegral hr hrR hu
    fun x hx0 hxr => eq_poissonIntegral_of_punctured_two hr hr1 hu' hsmall hx0 hxr

/-- Correcting the value at `0` coordinatewise: if each coordinate of `u` becomes harmonic on `s`
once its value at `0` is corrected, so does `u`. -/
theorem exists_harmonicOnNhd_update_pi {ι : Type*} [Fintype ι] {u : 𝔼 → ι → ℝ} {s : Set 𝔼}
    (hi : ∀ i, ∃ c, HarmonicOnNhd (Function.update (fun x => u x i) 0 c) s) :
    ∃ c, HarmonicOnNhd (Function.update u 0 c) s := by
  choose c hc using hi
  refine ⟨c, fun x hx => harmonicAt_pi fun i => ?_⟩
  have : (fun y => Function.update u 0 c y i) = Function.update (fun y => u y i) 0 (c i) := by
    funext y
    by_cases hy : y = 0
    · subst hy; simp
    · simp [Function.update_of_ne hy]
  rw [this]
  exact hc i x hx

/-- **The removable singularity theorem**, for values in `ι → ℝ`, coordinatewise. -/
theorem exists_harmonicOnNhd_update_of_punctured_pi (hn : 3 ≤ n) {ι : Type*} [Fintype ι]
    {u : 𝔼 → ι → ℝ} {R : ℝ} (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hsmall : Tendsto (fun x : 𝔼 => ‖x‖ ^ (n - 2) • u x) (𝓝[≠] 0) (𝓝 0)) :
    ∃ c, HarmonicOnNhd (Function.update u 0 c) (ball 0 R) := by
  refine exists_harmonicOnNhd_update_pi fun i => exists_harmonicOnNhd_update_of_punctured hn
      (hu.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i))
      (by simpa [Function.comp_def] using ((continuous_apply i).tendsto 0).comp hsmall)

/-- **The removable singularity theorem in the plane**, for values in `ι → ℝ`, coordinatewise. -/
theorem exists_harmonicOnNhd_update_of_punctured_two_pi {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ (Fin 2) → ι → ℝ} {R : ℝ} (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hsmall : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) => (Real.log ‖x‖)⁻¹ • u x) (𝓝[≠] 0)
      (𝓝 0)) :
    ∃ c, HarmonicOnNhd (Function.update u 0 c) (ball 0 R) := by
  refine exists_harmonicOnNhd_update_pi fun i => exists_harmonicOnNhd_update_of_punctured_two
      (hu.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i))
      (by simpa [Function.comp_def, div_eq_inv_mul] using
        ((continuous_apply i).tendsto 0).comp hsmall)

/-- `|x / |x|²| = 1/|x|` for the Euclidean norm. -/
theorem euclideanNorm_inversionMap (x : EuclideanPoint n) :
    euclideanNorm (inversionMap x) = (euclideanNorm x)⁻¹ := by
  rw [euclideanNorm, euclideanNorm, euclideanNormSq_inversionMap, Real.sqrt_inv]

/-- `|x|² = ‖x‖²` across the two models. -/
theorem euclideanNormSq_euclideanSpaceEquiv_apply (y : 𝔼) :
    euclideanNormSq (euclideanSpaceEquiv n y) = ‖y‖ ^ 2 := by
  rw [← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv]

/-- `x / |x|² → ∞` as `x → 0`, read in the inner-product model. -/
theorem tendsto_inversionMap_nhdsNE :
    Tendsto (fun x : 𝔼 => inversionMap (euclideanSpaceEquiv n x)) (𝓝[≠] 0) (cocompact _) := by
  have heq : (fun x : 𝔼 => inversionMap (euclideanSpaceEquiv n x)) =
      fun x => euclideanSpaceEquiv n ((‖x‖ ^ 2)⁻¹ • x) := by
    funext x
    rw [inversionMap_eq_smul, euclideanNormSq_euclideanSpaceEquiv_apply, map_smul]
  have h1 : Tendsto (fun x : 𝔼 => (‖x‖ ^ 2)⁻¹ • x) (𝓝[≠] 0) (cocompact 𝔼) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : 𝔼) ?_
    have h := tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := 𝔼))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    have : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [Function.comp_apply, dist_zero_right, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp
  rw [heq]
  have he : Tendsto (euclideanSpaceEquiv n) (cocompact 𝔼) (cocompact _) :=
    (euclideanSpaceEquiv n).toHomeomorph.map_cocompact.le
  exact he.comp h1

/-- `u = K[K[u]]` is harmonic on the punctured ball `B(0, R) ∖ {0}` when `K[u]` is `C²` and harmonic
outside the closed ball `B̄(0, 1/R)`. -/
theorem harmonicOnNhd_punctured_of_kelvinTransform
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {R : ℝ}
    (hK : CliffordContDiffOn 2 (kelvinTransform u) {y | R⁻¹ < euclideanNorm y})
    (hΔ : Set.EqOn (smoothLaplacian (kelvinTransform u)) 0 {y | R⁻¹ < euclideanNorm y}) :
    HarmonicOnNhd (cliffordCoordinatesL2 u) (ball 0 R \ {0}) := by
  set Ω : Set (EuclideanPoint n) := {y | R⁻¹ < euclideanNorm y}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_euclideanNorm
  have hKK := kelvinTransform_harmonicOnNhd hΩ hK hΔ
  have hsub : ball (0 : 𝔼) R \ {0} ⊆ euclideanSpaceEquiv n ⁻¹' ({0}ᶜ ∩ inversionMap ⁻¹' Ω) := by
    intro y ⟨hyR, hy0⟩
    have hy0' : y ≠ 0 := hy0
    have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0'
    refine ⟨by simpa using hy0', ?_⟩
    show R⁻¹ < euclideanNorm (inversionMap (euclideanSpaceEquiv n y))
    rw [euclideanNorm_inversionMap, euclideanNorm_euclideanSpaceEquiv]
    exact inv_strictAnti₀ hny (mem_ball_zero_iff.1 hyR)
  intro y hy
  refine (harmonicAt_congr_nhds ?_).1 (hKK y (hsub hy))
  filter_upwards [isOpen_ne.mem_nhds hy.2] with z hz
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
  rw [kelvinTransform_kelvinTransform (by simpa using hz)]

/-- Correcting the value at `0` in coordinates corrects it in the algebra. -/
theorem exists_update_cliffordCoordinatesL2 {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {s : Set 𝔼} (h : ∃ c, HarmonicOnNhd (Function.update (cliffordCoordinatesL2 u) 0 c) s) :
    ∃ a, HarmonicOnNhd (cliffordCoordinatesL2 (Function.update u 0 a)) s := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(euclideanCliffordCoordinateEquiv n).symm c, ?_⟩
  have heq : cliffordCoordinatesL2 (Function.update u 0 ((euclideanCliffordCoordinateEquiv n).symm c))
      = Function.update (cliffordCoordinatesL2 u) 0 c := by
    funext y
    by_cases hy : y = 0
    · subst hy; simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
    · have hy' : euclideanSpaceEquiv n y ≠ 0 := by simpa using hy
      simp [cliffordCoordinatesL2, cliffordCoordinates_apply, Function.update_of_ne hy,
        Function.update_of_ne hy']
  rw [heq]
  exact hc

/-- **The converse half of [DSS92, II.0.2.5, p. 155]**, `n ≥ 3`: if `K[u]` is `C²` and harmonic outside
the closed ball `B̄(0, 1/R)` and tends to `0` at infinity, then `u`, its value at `0` corrected, is
harmonic in `B(0, R)`.  `u = K[K[u]]` is harmonic on the punctured ball, and
`|x|^{n−2} u(x) = K[u](x/|x|²) → 0` at the centre, so the singularity is removable. -/
theorem exists_update_harmonicOnNhd_of_kelvinTransform (hn : 3 ≤ n)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {R : ℝ}
    (hK : CliffordContDiffOn 2 (kelvinTransform u) {y | R⁻¹ < euclideanNorm y})
    (hΔ : Set.EqOn (smoothLaplacian (kelvinTransform u)) 0 {y | R⁻¹ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates (kelvinTransform u)) (cocompact _) (𝓝 0)) :
    ∃ a, HarmonicOnNhd (cliffordCoordinatesL2 (Function.update u 0 a)) (ball 0 R) := by
  set e := euclideanSpaceEquiv n
  have hsmall : Tendsto (fun x : 𝔼 => ‖x‖ ^ (n - 2) • cliffordCoordinatesL2 u x)
      (𝓝[≠] 0) (𝓝 0) := by
    refine (hlim.comp tendsto_inversionMap_nhdsNE).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    have hux : u (e x) = kelvinTransform (kelvinTransform u) (e x) :=
      (kelvinTransform_kelvinTransform (by simpa using hx)).symm
    simp only [Function.comp_apply, cliffordCoordinatesL2, cliffordCoordinates_apply]
    rw [hux]
    conv_rhs => rw [kelvinTransform]
    rw [map_smul, smul_smul, euclideanNormSq_euclideanSpaceEquiv_apply]
    rw [norm_pow_mul_norm_sq_rpow_eq_one (by omega) hx, one_smul]
  exact exists_update_cliffordCoordinatesL2 (exists_harmonicOnNhd_update_of_punctured_pi hn
    (harmonicOnNhd_punctured_of_kelvinTransform hK hΔ) hsmall)

/-- **The converse half of [DSS92, II.0.2.5, p. 155] in the plane**: if `K[u](y) = u(y/|y|²)` is
`C²` and harmonic outside the closed disc `B̄(0, 1/R)` and `K[u](y)/log|y| → 0` at infinity, then
`u`, its value at `0` corrected, is harmonic in `B(0, R)`. -/
theorem exists_update_harmonicOnNhd_of_kelvinTransform_two
    {u : EuclideanPoint 2 → EuclideanCliffordAlgebra 2} {R : ℝ}
    (hK : CliffordContDiffOn 2 (kelvinTransform u) {y | R⁻¹ < euclideanNorm y})
    (hΔ : Set.EqOn (smoothLaplacian (kelvinTransform u)) 0 {y | R⁻¹ < euclideanNorm y})
    (hlim : Tendsto (fun y => (Real.log (euclideanNorm y))⁻¹ •
      cliffordCoordinates (kelvinTransform u) y) (cocompact _) (𝓝 0)) :
    ∃ a, HarmonicOnNhd (cliffordCoordinatesL2 (Function.update u 0 a)) (ball 0 R) := by
  set e := euclideanSpaceEquiv 2
  have hsmall : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) =>
      (Real.log ‖x‖)⁻¹ • cliffordCoordinatesL2 u x) (𝓝[≠] 0) (𝓝 0) := by
    have h := (hlim.comp (tendsto_inversionMap_nhdsNE (n := 2))).neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    have hux : u (e x) = kelvinTransform (kelvinTransform u) (e x) :=
      (kelvinTransform_kelvinTransform (by simpa using hx)).symm
    simp only [Function.comp_apply, cliffordCoordinatesL2, cliffordCoordinates_apply]
    rw [hux]
    conv_rhs => rw [kelvinTransform]
    rw [euclideanNorm_inversionMap, euclideanNorm_euclideanSpaceEquiv, Real.log_inv, inv_neg,
      neg_smul]
    norm_num
    rfl
  exact exists_update_cliffordCoordinatesL2 (exists_harmonicOnNhd_update_of_punctured_two_pi
    (harmonicOnNhd_punctured_of_kelvinTransform hK hΔ) hsmall)

end CliffordAnalysis

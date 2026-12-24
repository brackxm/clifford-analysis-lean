/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.BallDirichletSobolev

/-!
# The trace-zero part of `W₂¹(B)` and the Dirichlet problem for `Δ` in `W̊₂¹(B)`

For the unit ball `B` of `ℝᴺ`, `N ≥ 2`, and the scale `W₂ᵏ(B) = ballSobolev k` of
`Spherical/BallSobolevCompletion.lean`, the elements of `W₂¹(B)` with vanishing trace:

* `exists_test_tendsto` — **the test functions are dense in the trace-zero part of `W₂¹(B)`**:
  an `f ∈ W₂¹(B)` with `tr f = 0` is the limit in `W₂¹(B)` of test functions of the ball. Its
  approximating polynomials minus the harmonic extensions of their traces vanish on the sphere and
  still approximate `f` (the harmonic extension is bounded `W₂^{½}(S) → W₂¹(B)` and
  `L²(S) → L²(B)`); a polynomial `w` vanishing on the sphere is `O(1 − |x|²)` (mean value
  theorem), so the cut-offs `χ((1 − |x|²)/ε − 1) w` of the smooth transition `χ` are test
  functions tending to `w` in `W₂¹(B)` (dominated convergence: `w ∇χ(…)` stays bounded);
* `sum_inner_ballPartial_eq_zero` — **Stokes' formula against a function with vanishing trace**:
  `∑ᵢ ⟨Gᵢ, ∂ᵢf⟩ = 0` for a field `G ∈ L²(B)ᴺ` with weak divergence `0` and `f ∈ W̊₂¹(B)`;
* `norm_sq_le_sum_ballPartial` — **the Poincaré inequality** `‖f‖² ≤ ∑ᵢ ‖∂ᵢf‖²` on `W̊₂¹(B)`;
* `eq_zero_of_isBallWeakLaplacian` — **uniqueness for the Dirichlet problem**: `Δf = 0` weakly and
  `tr f = 0` force `f = 0` in `W₂¹(B)`;
* `exists_ballDirichlet_div` — **the Dirichlet problem `Δz = div G`, `tr z = 0` is solvable in
  `W₂¹(B)` for `G ∈ L²(B)ᴺ`**: the polynomial Dirichlet solutions of an approximating polynomial
  field satisfy the energy estimate `‖∇z‖² = ∫_B ∇z · G ≤ ‖∇z‖ ‖G‖` (Green's formula and the
  divergence theorem, no boundary terms), so with Poincaré they are `S₁`-Cauchy.

These are the fields `green`, `ip_self` (through `ballDist_injective`), `laplace_unique` and
`laplace_exists` at `k = 0` of [ABBDeSMS14] on the ball, coordinatewise;
see the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial TopologicalSpace

open scoped Distributions ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)
local notation "𝒫" => MvPolynomial (Fin N) ℝ

/-! ## `L²(B)` convergence of continuous functions -/

private theorem norm_toLp_sq {g : 𝔼 → ℝ} (hg : Continuous g) :
    ‖(memLp_unitBall_of_continuous hg).toLp g‖ ^ 2 = ∫ x in ball (0 : 𝔼) 1, g x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_unitBall_of_continuous hg)] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Dominated convergence in `L²(B)`: uniformly bounded continuous functions tending to `0` at every
point of the ball tend to `0` in `L²(B)`. -/
private theorem tendsto_toLp_zero {F : ℕ → 𝔼 → ℝ} (hF : ∀ j, Continuous (F j)) {C : ℝ}
    (hb : ∀ j, ∀ x ∈ ball (0 : 𝔼) 1, |F j x| ≤ C)
    (hlim : ∀ x ∈ ball (0 : 𝔼) 1, Tendsto (fun j => F j x) atTop (𝓝 0)) :
    Tendsto (fun j => (memLp_unitBall_of_continuous (hF j)).toLp (F j)) atTop (𝓝 0) := by
  have hI : Tendsto (fun j => ∫ x in ball (0 : 𝔼) 1, F j x ^ 2) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure 𝔼).restrict (ball (0 : 𝔼) 1)) (F := fun j x => F j x ^ 2)
      (f := fun _ => 0) (fun _ => C ^ 2)
      (Eventually.of_forall fun j => ((hF j).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun j => (ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb j x hx) 2))
      (integrable_const _)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => by
        simpa using (hlim x hx).pow 2))
    simpa using h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have e : ∀ j, ‖(memLp_unitBall_of_continuous (hF j)).toLp (F j)‖ =
      Real.sqrt (∫ x in ball (0 : 𝔼) 1, F j x ^ 2) := fun j => by
    rw [← norm_toLp_sq (hF j), Real.sqrt_sq (norm_nonneg _)]
  simp_rw [e]
  simpa using hI.sqrt

/-! ## The smooth transition -/

private theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      (eventually_lt_nhds ht).mono fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
    rw [h.deriv_eq, deriv_const]
  · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_gt_nhds ht).mono fun s hs => Real.smoothTransition.one_of_one_le hs.le
    rw [h.deriv_eq, deriv_const]

private theorem exists_abs_deriv_smoothTransition_le :
    ∃ G, 0 ≤ G ∧ ∀ t, |deriv Real.smoothTransition t| ≤ G := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max G 0, le_max_right _ _, fun t => ?_⟩
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · rw [← Real.norm_eq_abs]; exact (hG t h).trans (le_max_left _ _)
  · have : t < 0 ∨ 1 < t := by
      simp only [mem_Icc, not_and_or, not_le] at h; exact h
    rw [deriv_smoothTransition_eq_zero this, abs_zero]; exact le_max_right _ _

/-! ## Polynomials vanishing on the sphere -/

/-- A polynomial vanishing on the sphere is `O(1 − |x|²)` in the ball (the mean value theorem
between `x` and the point `x/|x|` of the sphere). -/
private theorem exists_abs_ballPoly_le (hN : 0 < N) {w : 𝒫} (hw : scalarSphereRestrict N w = 0) :
    ∃ L, 0 ≤ L ∧ ∀ x ∈ ball (0 : 𝔼) 1, |ballPoly w x| ≤ L * (1 - ‖x‖ ^ 2) := by
  have hc : Continuous (fun y => fderiv ℝ (ballPoly w) y) :=
    (contDiff_ballPoly w (k := 1)).continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔼) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  set y : 𝔼 := if x = 0 then EuclideanSpace.single ⟨0, hN⟩ 1 else ‖x‖⁻¹ • x with hy
  have hy1 : ‖y‖ = 1 := by
    by_cases h : x = 0
    · simp [hy, h]
    · rw [hy]; simp only [h, ↓reduceIte]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have hxy : ‖x - y‖ = 1 - ‖x‖ := by
    by_cases h : x = 0
    · simp [hy, h]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 h
      have e : x - y = (1 - ‖x‖⁻¹) • x := by rw [hy]; simp only [h, ↓reduceIte]; rw [sub_smul, one_smul]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonpos, neg_sub, sub_mul, inv_mul_cancel₀ hn.ne',
        one_mul]
      rw [sub_nonpos, one_le_inv₀ hn]
      exact hx1.le
  have hwy : ballPoly w y = 0 := by
    have h := congrFun hw ⟨y, by simpa using hy1⟩
    rwa [scalarSphereRestrict_eq_ballPoly] at h
  have hmv := (convex_closedBall (0 : 𝔼) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (contDiff_ballPoly w (k := 1)).differentiable (by simp) z)
    (fun z hz => (hC z hz).trans (le_max_left C 0)) (mem_closedBall_zero_iff.2 hy1.le)
    (mem_closedBall_zero_iff.2 hx1.le)
  rw [hwy, sub_zero, Real.norm_eq_abs, hxy] at hmv
  refine hmv.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  nlinarith [norm_nonneg x]

/-! ## Cut-offs near the sphere -/

/-- The argument `(1 − |x|²)/ε − 1` of the cut-off. -/
private def cutArg (ε : ℝ) (x : 𝔼) : ℝ := (1 - ‖x‖ ^ 2) * ε⁻¹ - 1

/-- **The cut-off** `χ((1 − |x|²)/ε − 1)`: `0` where `1 − |x|² ≤ ε`, `1` where `1 − |x|² ≥ 2ε`. -/
private def cutoff (ε : ℝ) (x : 𝔼) : ℝ := Real.smoothTransition (cutArg ε x)

private theorem contDiff_cutoff (ε : ℝ) : ContDiff ℝ ∞ (cutoff (N := N) ε) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const).sub contDiff_const)

private theorem hasFDerivAt_cutArg (ε : ℝ) (x : 𝔼) :
    HasFDerivAt (cutArg ε) (ε⁻¹ • -((2 : ℕ) • innerSL ℝ x)) x :=
  (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).mul_const ε⁻¹).sub_const 1

/-- The cut-off of a polynomial vanishing on the sphere. -/
private def cutPoly (ε : ℝ) (w : 𝒫) (x : 𝔼) : ℝ := cutoff ε x * ballPoly w x

private theorem fderiv_cutPoly (ε : ℝ) (w : 𝒫) (x : 𝔼) (i : Fin N) :
    fderiv ℝ (cutPoly ε w) x (EuclideanSpace.single i 1) =
      cutoff ε x * ballPoly (pderiv i w) x +
        ballPoly w x * (deriv Real.smoothTransition (cutArg ε x) * (-(2 / ε) * x i)) := by
  have h1 : HasFDerivAt (cutoff (N := N) ε)
      (deriv Real.smoothTransition (cutArg ε x) • (ε⁻¹ • -((2 : ℕ) • innerSL ℝ x))) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
      x (hasFDerivAt_cutArg ε x)
  have h2 := (contDiff_ballPoly w (k := 1)).differentiable (by simp) x
  have h := h1.mul h2.hasFDerivAt
  have hi : inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [show cutPoly ε w = cutoff ε * ballPoly w from rfl, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_ballPoly_single, _root_.neg_apply, innerSL_apply_apply, hi]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, div_eq_mul_inv]
  ring

private theorem cutoff_eq_zero {ε : ℝ} (hε : 0 < ε) {x : 𝔼} (h : 1 - ‖x‖ ^ 2 ≤ ε) :
    cutoff ε x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [cutArg, sub_nonpos, ← div_eq_mul_inv, div_le_one hε]
  exact h

private theorem cutoff_eq_one {ε : ℝ} (hε : 0 < ε) {x : 𝔼} (h : 2 * ε ≤ 1 - ‖x‖ ^ 2) :
    cutoff ε x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [cutArg, le_sub_iff_add_le, ← div_eq_mul_inv, le_div_iff₀ hε]
  linarith

/-- The cut-off of a polynomial as a test function of the ball. -/
private def cutTest {ε : ℝ} (hε : 0 < ε) (w : 𝒫) : 𝓓(ballOpens N, ℝ) := by
  refine ⟨cutPoly ε w, (contDiff_cutoff ε).mul (contDiff_ballPoly w), ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : 𝔼) 1) fun x hx => ?_
    have h : 1 - ‖x‖ ^ 2 ≤ ε := by
      have : 1 < ‖x‖ := by simpa using hx
      nlinarith
    rw [cutPoly, cutoff_eq_zero hε h, zero_mul]
  · have hsub : Function.support (cutPoly (N := N) ε w) ⊆ {x | ε ≤ 1 - ‖x‖ ^ 2} := fun x hx => by
      by_contra h
      exact hx (by rw [cutPoly, cutoff_eq_zero hε (le_of_lt (not_le.1 h)), zero_mul])
    have hcl : IsClosed {x : 𝔼 | ε ≤ 1 - ‖x‖ ^ 2} :=
      isClosed_le continuous_const (continuous_const.sub (continuous_norm.pow 2))
    refine (closure_minimal hsub hcl).trans fun x hx => ?_
    change x ∈ ball (0 : 𝔼) 1
    rw [mem_ball_zero_iff]
    have : ‖x‖ ^ 2 < 1 := by have := hx.out; linarith
    nlinarith [norm_nonneg x]

private theorem coe_cutTest {ε : ℝ} (hε : 0 < ε) (w : 𝒫) :
    (cutTest (N := N) hε w : 𝔼 → ℝ) = cutPoly ε w := rfl


private theorem testLp_sub_ballPolyLp {ε : ℝ} (hε : 0 < ε) (w : 𝒫) :
    testLp (cutTest (N := N) hε w) - ballPolyLp w =
      (memLp_unitBall_of_continuous ((((contDiff_cutoff ε).continuous.sub continuous_const).mul
        (continuous_ballPoly w)))).toLp (fun x => (cutoff ε x - 1) * ballPoly w x) := by
  change (memLp_unitBall_of_continuous (cutTest hε w).continuous).toLp _ -
    (memLp_unitBall_of_continuous (continuous_ballPoly w)).toLp _ = _
  rw [← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
    simp only [Pi.sub_apply, coe_cutTest, cutPoly]; ring)

private theorem continuous_fderiv_cutPoly (ε : ℝ) (w : 𝒫) (i : Fin N) :
    Continuous fun x => fderiv ℝ (cutPoly ε w) x (EuclideanSpace.single i 1) :=
  (((contDiff_cutoff ε).mul (contDiff_ballPoly w)).continuous_fderiv (by simp)).clm_apply
    continuous_const

private theorem testLp_deriv_sub_ballPolyLp {ε : ℝ} (hε : 0 < ε) (w : 𝒫) (i : Fin N) :
    testLp (testDeriv N i (cutTest hε w)) - ballPolyLp (pderiv i w) =
      (memLp_unitBall_of_continuous ((continuous_fderiv_cutPoly ε w i).sub
        (continuous_ballPoly (pderiv i w)))).toLp
        (fun x => fderiv ℝ (cutPoly ε w) x (EuclideanSpace.single i 1) - ballPoly (pderiv i w) x) := by
  change (memLp_unitBall_of_continuous (testDeriv N i (cutTest hε w)).continuous).toLp _ -
    (memLp_unitBall_of_continuous (continuous_ballPoly (pderiv i w))).toLp _ = _
  rw [← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
    simp only [Pi.sub_apply, coe_testDeriv, coe_cutTest])

private theorem exists_abs_le_on_ball (p : 𝒫) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ ball (0 : 𝔼) 1, |ballPoly p x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : 𝔼) 1).exists_bound_of_continuousOn
    (continuous_ballPoly p).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x hx =>
    (hM x (ball_subset_closedBall hx)).trans (le_max_left _ _)⟩

private theorem eventually_two_mul_lt {x : 𝔼} (hx : x ∈ ball (0 : 𝔼) 1) :
    ∀ᶠ j : ℕ in atTop, 2 * (1 / ((j : ℝ) + 1)) < 1 - ‖x‖ ^ 2 := by
  have ha : 0 < 1 - ‖x‖ ^ 2 := by
    have := mem_ball_zero_iff.1 hx
    nlinarith [norm_nonneg x]
  have ht : Tendsto (fun j : ℕ => 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  exact ht.eventually (gt_mem_nhds ha)

/-- **The cut-offs of a polynomial vanishing on the sphere tend to it in `W₂¹(B)`.** -/
private theorem tendsto_cutTest (hN : 0 < N) {w : 𝒫} (hw : scalarSphereRestrict N w = 0) :
    Tendsto (fun j : ℕ => testLp (cutTest (N := N) (Nat.one_div_pos_of_nat (n := j)) w)) atTop
        (𝓝 (ballPolyLp w)) ∧
      ∀ i, Tendsto (fun j : ℕ => testLp (testDeriv N i (cutTest (Nat.one_div_pos_of_nat (n := j)) w)))
        atTop (𝓝 (ballPolyLp (pderiv i w))) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_on_ball w
  have hc01 : ∀ ε x, |cutoff (N := N) ε x - 1| ≤ 1 := fun ε x => by
    rw [abs_le, cutoff]
    exact ⟨by linarith [Real.smoothTransition.nonneg (cutArg ε x)],
      by linarith [Real.smoothTransition.le_one (cutArg ε x)]⟩
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    simp only [testLp_sub_ballPolyLp]
    refine tendsto_toLp_zero (F := fun (j : ℕ) x => (cutoff (1 / ((j : ℝ) + 1)) x - 1) * ballPoly w x)
      (fun j => ((contDiff_cutoff _).continuous.sub continuous_const).mul (continuous_ballPoly w)) (C := M)
      (fun j x hx => ?_) fun x hx => ?_
    · rw [abs_mul]
      nlinarith [hc01 (1 / ((j : ℝ) + 1)) x, hM x hx, abs_nonneg (ballPoly w x),
        abs_nonneg (cutoff (N := N) (1 / ((j : ℝ) + 1)) x - 1)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_two_mul_lt hx] with j hj
      rw [cutoff_eq_one Nat.one_div_pos_of_nat hj.le, sub_self, zero_mul]
  · intro i
    obtain ⟨L, hL0, hL⟩ := exists_abs_ballPoly_le hN hw
    obtain ⟨G, hG0, hG⟩ := exists_abs_deriv_smoothTransition_le
    obtain ⟨M', hM'0, hM'⟩ := exists_abs_le_on_ball (pderiv i w)
    rw [← tendsto_sub_nhds_zero_iff]
    simp only [testLp_deriv_sub_ballPolyLp]
    refine tendsto_toLp_zero (F := fun (j : ℕ) x => fderiv ℝ (cutPoly (1 / ((j : ℝ) + 1)) w) x
        (EuclideanSpace.single i 1) - ballPoly (pderiv i w) x)
      (fun j => (continuous_fderiv_cutPoly _ w i).sub (continuous_ballPoly _)) (C := M' + 4 * L * G)
      (fun j x hx => ?_) fun x hx => ?_
    · set ε : ℝ := 1 / ((j : ℝ) + 1)
      have hε : 0 < ε := Nat.one_div_pos_of_nat
      rw [fderiv_cutPoly]
      have e : cutoff ε x * ballPoly (pderiv i w) x + ballPoly w x *
          (deriv Real.smoothTransition (cutArg ε x) * (-(2 / ε) * x i)) - ballPoly (pderiv i w) x =
          (cutoff ε x - 1) * ballPoly (pderiv i w) x +
            ballPoly w x * (deriv Real.smoothTransition (cutArg ε x) * (-(2 / ε) * x i)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        nlinarith [hc01 ε x, hM' x hx, abs_nonneg (ballPoly (pderiv i w) x),
          abs_nonneg (cutoff (N := N) ε x - 1)]
      · by_cases hd : deriv Real.smoothTransition (cutArg ε x) = 0
        · rw [hd, zero_mul, mul_zero, abs_zero]; positivity
        · have hs : cutArg ε x ≤ 1 := by
            by_contra h
            exact hd (deriv_smoothTransition_eq_zero (Or.inr (not_le.1 h)))
          have hx2 : 1 - ‖x‖ ^ 2 ≤ 2 * ε := by
            rw [cutArg, sub_le_iff_le_add, ← div_eq_mul_inv, div_le_iff₀ hε] at hs
            linarith
          have hxi : |x i| ≤ 1 := by
            have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (mem_ball_zero_iff.1 hx).le
          have hw' : |ballPoly w x| ≤ 2 * L * ε := by
            have := hL x hx
            nlinarith
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hε, abs_two]
          have hGd := hG (cutArg ε x)
          have h1 : |ballPoly w x| * (|deriv Real.smoothTransition (cutArg ε x)| *
              (2 / ε * |x i|)) ≤ (2 * L * ε) * (G * (2 / ε * 1)) := by
            gcongr
          calc _ ≤ (2 * L * ε) * (G * (2 / ε * 1)) := h1
            _ = 4 * L * G := by field_simp; ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_two_mul_lt hx] with j hj
      set ε : ℝ := 1 / ((j : ℝ) + 1)
      have hε : 0 < ε := Nat.one_div_pos_of_nat
      have hs : 1 < cutArg ε x := by
        rw [cutArg, lt_sub_iff_add_lt, ← div_eq_mul_inv, lt_div_iff₀ hε]
        linarith
      rw [fderiv_cutPoly, cutoff_eq_one hε hj.le, deriv_smoothTransition_eq_zero (Or.inr hs)]
      ring

/-! ## Approximation by polynomials vanishing on the sphere -/

private theorem traceWeight_zero_le_one (j : ℕ) : traceWeight 0 j ≤ 1 := by
  unfold traceWeight
  rw [pow_zero, div_le_one (by positivity)]
  linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]

/-- `‖g‖²_{W₂^{−½}(S)} ≤ ‖g‖²_{L²(S)}` (Parseval). -/
private theorem sphereSobolevNormSq_zero_le (g : Lp ℝ 2 (sphereMeasure N)) :
    sphereSobolevNormSq 0 g ≤ ‖g‖ ^ 2 := by
  have hP := hasSum_norm_sq_starProjection_of_isHilbertSum sphericalHarmonicLp_isHilbertSum g
  have hle : ∀ j, traceWeight 0 j * ‖sphericalHarmonicProjection N j g‖ ^ 2 ≤
      ‖(sphericalHarmonicLp N j).starProjection g‖ ^ 2 := fun j =>
    mul_le_of_le_one_left (sq_nonneg _) (traceWeight_zero_le_one j)
  have hs : Summable fun j => traceWeight 0 j * ‖sphericalHarmonicProjection N j g‖ ^ 2 :=
    hP.summable.of_nonneg_of_le (fun j => mul_nonneg (traceWeight_pos _ _).le (sq_nonneg _)) hle
  rw [← hP.tsum_eq, sphereSobolevNormSq]
  exact hs.tsum_le_tsum hle hP.summable

private theorem isBallSobolevCauchy_of_le {k : ℕ} {u v : ℕ → 𝒫} {K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ n m, ballSobolevSq k (v n - v m) ≤ K * ballSobolevSq k (u n - u m))
    (hu : IsBallSobolevCauchy k u) : IsBallSobolevCauchy k v := fun ε hε => by
  obtain ⟨M, hM⟩ := hu (ε / (K + 1)) (by positivity)
  refine ⟨M, fun n hn m hm => ?_⟩
  have h0 := ballSobolevSq_nonneg k (u n - u m)
  calc ballSobolevSq k (v n - v m) ≤ K * ballSobolevSq k (u n - u m) := hle n m
    _ ≤ (K + 1) * ballSobolevSq k (u n - u m) := by nlinarith
    _ < (K + 1) * (ε / (K + 1)) := by gcongr; exact hM n hn m hm
    _ = ε := by field_simp

/-- **The polynomials vanishing on the sphere approximate the trace-zero part of `W₂¹(B)`**:
`uₙ − P[uₙ|_S]` for an approximating sequence `uₙ`, `P` the harmonic extension. -/
private theorem exists_restrict_eq_zero_approx (hN : 2 ≤ N) {f : BallL2 N} (hf : f ∈ ballSobolev 1)
    (htr : ballTrace (by omega) 0 ⟨f, hf⟩ = 0) :
    ∃ w : ℕ → 𝒫, (∀ j, scalarSphereRestrict N (w j) = 0) ∧
      Tendsto (fun j => ballPolyLp (w j)) atTop (𝓝 f) ∧ IsBallSobolevCauchy 1 w := by
  have hN0 : 0 < N := by omega
  obtain ⟨u, hu, hcu⟩ := id hf
  set h : ℕ → 𝒫 := fun j => scalarDirichletSolution hN0 (u j)
  refine ⟨fun j => u j - h j, fun j => ?_, ?_, ?_⟩
  · rw [map_sub, scalarSphereRestrict_scalarDirichletSolution, sub_self]
  · have ht := tendsto_ballTrace hN0 ⟨f, hf⟩ hu hcu
    have ht0 : Tendsto (fun j => sphereRestrictLp N (u j)) atTop (𝓝 0) := by
      have e : ballTraceFun 0 ⟨f, hf⟩ = 0 := htr
      rwa [e] at ht
    have hh : Tendsto (fun j => ballPolyLp (h j)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hE := extConst_nonneg (N := N) 0
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
        (by simpa using ((tendsto_zero_iff_norm_tendsto_zero.1 ht0).const_mul
          (Real.sqrt (extConst N 0))))
      have h1 := ballSobolevSq_scalarDirichletSolution_le hN0 0 (u j)
      have h2 := sphereSobolevNormSq_zero_le (sphereRestrictLp N (u j))
      have h3 : ‖ballPolyLp (h j)‖ ^ 2 ≤
          (Real.sqrt (extConst N 0) * ‖sphereRestrictLp N (u j)‖) ^ 2 := by
        rw [norm_ballPolyLp_sq, mul_pow, Real.sq_sqrt hE]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hE)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
    simpa [map_sub] using hu.sub hh
  · refine isBallSobolevCauchy_of_le (K := 2 + 2 * (extConst N 1 * trConst N 0))
      (by have := extConst_nonneg (N := N) 1; have := trConst_nonneg (N := N) 0; positivity)
      (fun n m => ?_) hcu
    have e : u n - h n - (u m - h m) = (u n - u m) - scalarDirichletSolution hN0 (u n - u m) := by
      simp only [h, map_sub]; ring
    rw [e]
    have h1 := ballSobolevSq_sub_le 1 (u n - u m) (scalarDirichletSolution hN0 (u n - u m))
    have h2 := ballSobolevSq_scalarDirichletSolution_le hN0 1 (u n - u m)
    have h3 := sphereSobolevNormSq_le_ballSobolevSq hN 0 (u n - u m)
    have hE := extConst_nonneg (N := N) 1
    have h4 := mul_le_mul_of_nonneg_left h3 hE
    have h0 := ballSobolevSq_nonneg 1 (u n - u m)
    nlinarith

/-- The derivatives of an approximating sequence tend to the weak derivatives. -/
private theorem tendsto_pderiv_ballPartial {f : BallL2 N} (hf : f ∈ ballSobolev 1) {u : ℕ → 𝒫}
    (hu : Tendsto (fun n => ballPolyLp (u n)) atTop (𝓝 f)) (hcu : IsBallSobolevCauchy 1 u)
    (i : Fin N) :
    Tendsto (fun n => ballPolyLp (pderiv i (u n))) atTop
      (𝓝 (ballPartial i 0 ⟨f, hf⟩ : BallL2 N)) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_pderiv (k := 0) hcu i)
  have hw : IsBallWeakDeriv i f g := by
    ext φ
    have h1 : Tendsto (fun n => ballDist (ballPolyLp (pderiv i (u n))) φ) atTop
        (𝓝 (ballDist g φ)) := by
      simp only [ballDist_apply_inner]
      exact hg.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ballDist (ballPolyLp (pderiv i (u n))) φ) atTop
        (𝓝 (-(ballDist f (testDeriv N i φ)))) := by
      simp only [fun n => LinearMap.congr_fun (isBallWeakDeriv_ballPolyLp i (u n)) φ,
        LinearMap.neg_apply, LinearMap.comp_apply, ballDist_apply_inner]
      exact (hu.inner tendsto_const_nhds).neg
    rw [LinearMap.neg_apply, LinearMap.comp_apply]
    exact tendsto_nhds_unique h1 h2
  rwa [(isBallWeakDeriv_ballPartial i 0 ⟨f, hf⟩).unique hw]

private theorem tendsto_of_dist_lt {X : Type*} [PseudoMetricSpace X] {a b : ℕ → X} {l : X}
    (h : ∀ j, dist (a j) (b j) < 1 / ((j : ℝ) + 1)) (hb : Tendsto b atTop (𝓝 l)) :
    Tendsto a atTop (𝓝 l) := by
  rw [tendsto_iff_dist_tendsto_zero] at hb ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => (dist_triangle _ (b j) _).trans
    (add_le_add (h j).le le_rfl)) ?_
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add hb

/-! ## The trace-zero part of `W₂¹(B)` -/

/-- **The test functions are dense in the trace-zero part of `W₂¹(B)`**, `N ≥ 2`: an `f ∈ W₂¹(B)`
with `tr f = 0` is the `W₂¹(B)`-limit of test functions of the ball. -/
theorem exists_test_tendsto (hN : 2 ≤ N) {f : BallL2 N} (hf : f ∈ ballSobolev 1)
    (htr : ballTrace (by omega) 0 ⟨f, hf⟩ = 0) :
    ∃ φ : ℕ → 𝓓(ballOpens N, ℝ), Tendsto (fun j => testLp (φ j)) atTop (𝓝 f) ∧
      ∀ i, Tendsto (fun j => testLp (testDeriv N i (φ j))) atTop
        (𝓝 (ballPartial i 0 ⟨f, hf⟩ : BallL2 N)) := by
  obtain ⟨w, hw0, hw, hcw⟩ := exists_restrict_eq_zero_approx hN hf htr
  have hev : ∀ j, ∀ᶠ m : ℕ in atTop,
      dist (testLp (cutTest (N := N) (Nat.one_div_pos_of_nat (n := m)) (w j))) (ballPolyLp (w j)) <
        1 / ((j : ℝ) + 1) ∧
      ∀ i, dist (testLp (testDeriv N i (cutTest (Nat.one_div_pos_of_nat (n := m)) (w j))))
        (ballPolyLp (pderiv i (w j))) < 1 / ((j : ℝ) + 1) := fun j => by
    obtain ⟨h1, h2⟩ := tendsto_cutTest (by omega) (hw0 j)
    exact ((tendsto_iff_dist_tendsto_zero.1 h1).eventually (gt_mem_nhds Nat.one_div_pos_of_nat)).and
      (eventually_all.2 fun i => (tendsto_iff_dist_tendsto_zero.1 (h2 i)).eventually
        (gt_mem_nhds Nat.one_div_pos_of_nat))
  choose m hm using fun j => (hev j).exists
  refine ⟨fun j => cutTest (Nat.one_div_pos_of_nat (n := m j)) (w j),
    tendsto_of_dist_lt (fun j => (hm j).1) hw, fun i => ?_⟩
  exact tendsto_of_dist_lt (fun j => (hm j).2 i) (tendsto_pderiv_ballPartial hf hw hcw i)

/-- **Stokes' formula against a function with vanishing trace**: `∑ᵢ ⟨Gᵢ, ∂ᵢf⟩ = 0` for a field
`G ∈ L²(B)ᴺ` with weak divergence `0` (`∑ᵢ ⟨Gᵢ, ∂ᵢφ⟩ = 0` for every test function) and `f ∈ W₂¹(B)`
with `tr f = 0`. -/
theorem sum_inner_ballPartial_eq_zero (hN : 2 ≤ N) {G : Fin N → BallL2 N}
    (hG : ∀ φ : 𝓓(ballOpens N, ℝ), ∑ i, ballDist (G i) (testDeriv N i φ) = 0)
    {f : BallL2 N} (hf : f ∈ ballSobolev 1) (htr : ballTrace (by omega) 0 ⟨f, hf⟩ = 0) :
    ∑ i, inner ℝ (G i) (ballPartial i 0 ⟨f, hf⟩ : BallL2 N) = 0 := by
  obtain ⟨φ, -, hφ⟩ := exists_test_tendsto hN hf htr
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := G i)) (hφ i)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun j => ?_)
  rw [← hG (φ j)]
  exact Finset.sum_congr rfl fun i _ => (ballDist_apply_inner _ _).symm

/-- **The Poincaré inequality on the trace-zero part of `W₂¹(B)`**: `‖f‖² ≤ ∑ᵢ ‖∂ᵢf‖²`. -/
theorem norm_sq_le_sum_ballPartial (hN : 2 ≤ N) {f : BallL2 N} (hf : f ∈ ballSobolev 1)
    (htr : ballTrace (by omega) 0 ⟨f, hf⟩ = 0) :
    ‖f‖ ^ 2 ≤ ∑ i, ‖(ballPartial i 0 ⟨f, hf⟩ : BallL2 N)‖ ^ 2 := by
  obtain ⟨w, hw0, hw, hcw⟩ := exists_restrict_eq_zero_approx hN hf htr
  have h1 : Tendsto (fun j => ‖ballPolyLp (w j)‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) :=
    (hw.norm).pow 2
  have h2 : Tendsto (fun j => ∑ i, ‖ballPolyLp (pderiv i (w j))‖ ^ 2) atTop
      (𝓝 (∑ i, ‖(ballPartial i 0 ⟨f, hf⟩ : BallL2 N)‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => ((tendsto_pderiv_ballPartial hf hw hcw i).norm).pow 2
  refine le_of_tendsto_of_tendsto' h1 h2 fun j => ?_
  simp only [norm_ballPolyLp_sq]
  exact ballSq_le_energy hN (hw0 j)

/-- **Uniqueness for the Dirichlet problem for `Δ` in `W₂¹(B)`**: `Δf = 0` weakly and `tr f = 0`
force `f = 0`. -/
theorem eq_zero_of_isBallWeakLaplacian (hN : 2 ≤ N) {f : BallL2 N} (hf : f ∈ ballSobolev 1)
    (htr : ballTrace (by omega) 0 ⟨f, hf⟩ = 0) (hΔ : IsBallWeakLaplacian f 0) : f = 0 := by
  have hd : ∀ i, ballDist (ballPartial i 0 ⟨f, hf⟩ : BallL2 N) = -(ballDist f ∘ₗ testDeriv N i) :=
    fun i => isBallWeakDeriv_ballPartial i 0 ⟨f, hf⟩
  have hG : ∀ φ : 𝓓(ballOpens N, ℝ),
      ∑ i, ballDist (ballPartial i 0 ⟨f, hf⟩ : BallL2 N) (testDeriv N i φ) = 0 := fun φ => by
    have h := LinearMap.congr_fun hΔ φ
    simp only [map_zero, LinearMap.zero_apply, LinearMap.comp_apply, testLap,
      LinearMap.sum_apply, map_sum] at h
    simp only [hd, LinearMap.neg_apply, LinearMap.comp_apply, Finset.sum_neg_distrib, ← h, neg_zero]
  have h0 := sum_inner_ballPartial_eq_zero hN hG hf htr
  simp only [real_inner_self_eq_norm_sq] at h0
  have hP := norm_sq_le_sum_ballPartial hN hf htr
  rw [h0] at hP
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (le_antisymm hP (sq_nonneg _)))


/-! ## The Dirichlet problem `Δz = div G` in `W̊₂¹(B)` -/

/-- **The energy estimate of `Δz = div q`, `z|_S = 0`**: `S₁ z ≤ 2 ∑ᵢ ∫_B qᵢ²`, from
`∫_B |∇z|² = ∫_B ∇z · q` (Green's formula and the divergence theorem, no boundary terms) and the
Poincaré inequality. -/
private theorem ballSobolevSq_one_ballDirichletPoly_div_le (hN : 2 ≤ N) (q : Fin N → 𝒫) :
    ballSobolevSq 1 (ballDirichletPoly (by omega) (∑ i, pderiv i (q i))) ≤ 2 * ∑ i, ballSq (q i) := by
  have hN0 : 0 < N := by omega
  set z := ballDirichletPoly hN0 (∑ i, pderiv i (q i))
  have hz0 : scalarSphereRestrict N z = 0 := scalarSphereRestrict_ballDirichletPoly hN0 _
  have hΔ : scalarLaplacian z = ∑ i, pderiv i (q i) := scalarLaplacian_ballDirichletPoly hN0 _
  set A := ∑ i, pderiv i z * pderiv i z
  set Bq := ∑ i, pderiv i z * q i
  set Q := ∑ i, q i * q i
  have hg := integral_ball_green hN0 z z
  rw [scalarSphereRestrict_mul_eq_zero hz0] at hg
  simp only [Pi.zero_apply, integral_zero] at hg
  have hd := integral_ball_polyDiv hN0 fun i => z * q i
  have e0 : ∑ i, X i * (z * q i) = z * ∑ i, X i * q i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e0, scalarSphereRestrict_mul_eq_zero hz0] at hd
  simp only [Pi.zero_apply, integral_zero] at hd
  have e1 : ∑ i, pderiv i (z * q i) = Bq + z * scalarLaplacian z := by
    simp only [Derivation.leibniz, smul_eq_mul, hΔ, Finset.mul_sum, Bq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, integral_ball_ballPoly_add] at hd
  rw [integral_ball_ballPoly_add] at hg
  have hle : ∫ x in ball (0 : 𝔼) 1, ballPoly (Bq + Bq) x ≤
      ∫ x in ball (0 : 𝔼) 1, ballPoly (A + Q) x :=
    setIntegral_mono_on (integrableOn_ball_ballPoly _) (integrableOn_ball_ballPoly _) measurableSet_ball
      fun x _ => by
        simp only [A, Bq, Q, ballPoly_add, ballPoly_sum, ballPoly_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by
          nlinarith [sq_nonneg (ballPoly (pderiv i z) x - ballPoly (q i) x)]
  rw [integral_ball_ballPoly_add, integral_ball_ballPoly_add] at hle
  have hA : ∫ x in ball (0 : 𝔼) 1, ballPoly A x = ∑ i, ballSq (pderiv i z) :=
    integral_ball_grad_sq_eq_sum z
  have hQ : ∫ x in ball (0 : 𝔼) 1, ballPoly Q x = ∑ i, ballSq (q i) := by
    rw [integral_ball_ballPoly_sum]
    exact Finset.sum_congr rfl fun i _ => (ballSq_eq_integral_mul _).symm
  have hP := ballSq_le_energy hN hz0
  have hS : ballSobolevSq 1 z = ballSq z + ∑ i, ballSq (pderiv i z) := rfl
  rw [hS]
  linarith

/-- **The Dirichlet problem `Δz = div G`, `tr z = 0` in `W₂¹(B)`**, `N ≥ 2`, for a field
`G ∈ L²(B)ᴺ`: `⟨z, Δφ⟩ = −∑ᵢ ⟨Gᵢ, ∂ᵢφ⟩` for every test function. -/
theorem exists_ballDirichlet_div (hN : 2 ≤ N) (G : Fin N → BallL2 N) :
    ∃ (z : BallL2 N) (hz : z ∈ ballSobolev 1), ballTrace (by omega) 0 ⟨z, hz⟩ = 0 ∧
      ballDist z ∘ₗ testLap N = -∑ i, ballDist (G i) ∘ₗ testDeriv N i := by
  have hN0 : 0 < N := by omega
  have hG0 : ∀ i, G i ∈ ballSobolev (N := N) 0 := fun i => by
    rw [ballSobolev_zero_eq_top]; exact Submodule.mem_top
  choose p hp hcp using hG0
  set v : ℕ → 𝒫 := fun j => ballDirichletPoly hN0 (∑ i, pderiv i (p i j))
  have hcv : IsBallSobolevCauchy 1 v := by
    intro ε hε
    have hε' : 0 < ε / (2 * (N : ℝ) + 1) := by positivity
    choose M hM using fun i => hcp i _ hε'
    refine ⟨Finset.univ.sup M, fun n hn m hm => ?_⟩
    have e : v n - v m = ballDirichletPoly hN0 (∑ i, pderiv i (p i n - p i m)) := by
      simp only [v, map_sub, Finset.sum_sub_distrib]
    rw [e]
    refine (ballSobolevSq_one_ballDirichletPoly_div_le hN _).trans_lt ?_
    have hi : ∀ i, ballSq (p i n - p i m) < ε / (2 * (N : ℝ) + 1) := fun i =>
      hM i n ((Finset.le_sup (Finset.mem_univ i)).trans hn) m
        ((Finset.le_sup (Finset.mem_univ i)).trans hm)
    have hs : ∑ i, ballSq (p i n - p i m) ≤ ∑ _i : Fin N, ε / (2 * (N : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => (hi i).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hlt : 2 * ((N : ℝ) * (ε / (2 * (N : ℝ) + 1))) < ε := by
      rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_ballPolyLp hcv)
  have hz1 : z ∈ ballSobolev 1 := ⟨v, hz, hcv⟩
  refine ⟨z, hz1, ?_, ?_⟩
  · have ht := tendsto_ballTrace hN0 ⟨z, hz1⟩ (u := v) hz hcv
    have h0 : ∀ n, sphereRestrictLp N (v n) = 0 := fun n => by
      rw [← map_zero (sphereRestrictLp N)]
      exact sphereRestrictLp_eq_of_scalarSphereRestrict_eq
        (by rw [scalarSphereRestrict_ballDirichletPoly, map_zero])
    simp only [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · ext φ
    have h1 : Tendsto (fun n => ballDist (ballPolyLp (v n)) (testLap N φ)) atTop
        (𝓝 (ballDist z (testLap N φ))) := by
      simp only [ballDist_apply_inner]
      exact hz.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ballDist (ballPolyLp (v n)) (testLap N φ)) atTop
        (𝓝 (-∑ i, ballDist (G i) (testDeriv N i φ))) := by
      have e : ∀ n, ballDist (ballPolyLp (v n)) (testLap N φ) =
          -∑ i, ballDist (ballPolyLp (p i n)) (testDeriv N i φ) := fun n => by
        have h := LinearMap.congr_fun (isBallWeakLaplacian_ballPolyLp (v n)) φ
        rw [LinearMap.comp_apply] at h
        rw [← h, scalarLaplacian_ballDirichletPoly, map_sum, map_sum, LinearMap.sum_apply,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [isBallWeakDeriv_ballPolyLp i (p i n)]; rfl
      simp only [e, ballDist_apply_inner]
      exact (tendsto_finsetSum _ fun i _ => (hp i).inner tendsto_const_nhds).neg
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sum_apply]
    simp only [LinearMap.comp_apply]
    exact tendsto_nhds_unique h1 h2

end CliffordAnalysis

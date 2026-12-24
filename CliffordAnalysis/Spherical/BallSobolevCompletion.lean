/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.BallSobolevTrace

/-!
# The Sobolev scale `W₂ᵏ(B)` of the unit ball as a subspace of `L²(B)`

The completion of the polynomial core of `Spherical/BallSobolevTrace.lean` in the `W₂ᵏ(B)` norm,
realized in `L²(B)` (`BallL2`): `ballSobolev N k` is the set of the `L²(B)` limits of sequences of
polynomials that are Cauchy for `S_k` (`ballSobolevSq`), a subspace of `L²(B)` containing the
polynomials (`ballPolyLp_mem_ballSobolev`), decreasing in `k` (`ballSobolev_succ_le`), in which the
polynomials are dense by construction.

* `tendsto_ballSobolevSq_of_tendsto_zero` — **the core is closable**: a sequence of polynomials
  tending to `0` in `L²(B)` and Cauchy for `S_k` tends to `0` for `S_k`. By induction on `k`: the
  derivatives `∂ᵢuₙ` converge in `L²(B)`, and their limit `g` satisfies `∫_B g φ = 0` for every
  smooth `φ` with compact support in `B`, since `∫_B ∂ᵢuₙ φ = −∫_B uₙ ∂ᵢφ` (integration by parts,
  mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`), so `g = 0` (mathlib's
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`). Hence two approximating sequences of the
  same `f` have the same limit norm, and the `W₂ᵏ(B)` norm is well defined on `ballSobolev k`
  (`tendsto_ballSobolevSq_sub`).
* `ballTrace` — **the trace `W₂^{k+1}(B) → L²(S)`**, linear, the `L²(S)` limit of the traces of any
  approximating sequence (`tendsto_ballTrace`, through `‖p|_S‖² ≤ (N + 1) S_{k+1} p` and
  closability), extending the restriction of polynomials (`ballTrace_ballPolyLp`);
* `ballTrace_mem_sphereSobolev` — **the trace lands in `W₂^{k+½}(S)`**, `N ≥ 2`: the partial sums of
  the `W₂^{k+½}(S)` norm are continuous on `L²(S)` and bounded along the approximating traces by the
  trace bound of the core (`sphereSobolevNormSq_le_ballSobolevSq`);
* `exists_ballTrace_eq` — **the trace is onto `W₂^{k+½}(S)`**, `N ≥ 2`, with a harmonic right
  inverse: harmonic polynomials whose traces approximate `g` (`exists_sphereSobolevNormSq_sub_lt`) are
  `S_{k+1}`-Cauchy by the bound of the harmonic extension (`ballSobolevSq_le_traceSum`), and their
  `L²(B)` limit has trace `g`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial

open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)
local notation "𝒫" => MvPolynomial (Fin N) ℝ
local notation "μB" => Measure.restrict (volume : Measure (EuclideanSpace ℝ (Fin N))) (ball 0 1)

instance isFiniteMeasure_restrict_unitBall :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (ball 0 1)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

/-- `L²(B)` of the unit ball of `ℝᴺ`. -/
abbrev BallL2 (N : ℕ) := Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (ball 0 1))

theorem memLp_unitBall_of_continuous {f : 𝔼 → ℝ} (hf : Continuous f) : MemLp f 2 μB := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔼) 1).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' measurableSet_ball).2
    (Eventually.of_forall fun x hx => hC x (ball_subset_closedBall hx))

/-- The class in `L²(B)` of a polynomial. -/
def ballPolyLp : 𝒫 →ₗ[ℝ] BallL2 N where
  toFun p := (memLp_unitBall_of_continuous (continuous_ballPoly p)).toLp _
  map_add' p q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ballPoly_add p q x)
  map_smul' c p := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ballPoly_smul c p x)

theorem ballPolyLp_ae_eq (p : 𝒫) : ballPolyLp p =ᵐ[μB] ballPoly p :=
  MemLp.coeFn_toLp (memLp_unitBall_of_continuous (continuous_ballPoly p))

/-- `‖p‖²_{L²(B)} = ∫_B p²`. -/
theorem norm_ballPolyLp_sq (p : 𝒫) : ‖ballPolyLp p‖ ^ 2 = ballSq p := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ballSq]
  refine integral_congr_ae ?_
  filter_upwards [ballPolyLp_ae_eq p] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem ballSobolevSq_smul (k : ℕ) (c : ℝ) (q : 𝒫) :
    ballSobolevSq k (c • q) = c ^ 2 * ballSobolevSq k q := by
  induction k generalizing q with
  | zero =>
    simp only [ballSobolevSq, ballSq, ballPoly_smul, mul_pow]
    exact integral_const_mul _ _
  | succ k ih =>
    simp only [ballSobolevSq]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · simp only [ballSq, ballPoly_smul, mul_pow]
      exact integral_const_mul _ _
    · exact Finset.sum_congr rfl fun i _ => by
        rw [show pderiv i (c • q) = c • pderiv i q from (pderiv i).map_smul c q, ih]

/-! ## The scale -/

/-- `S_k`-Cauchy sequences of polynomials. -/
def IsBallSobolevCauchy (k : ℕ) (u : ℕ → 𝒫) : Prop :=
  ∀ ε > 0, ∃ M, ∀ n ≥ M, ∀ m ≥ M, ballSobolevSq k (u n - u m) < ε

/-- **`W₂ᵏ(B)` as a subspace of `L²(B)`**: the `L²(B)` limits of `S_k`-Cauchy sequences of
polynomials, the completion of the polynomial core in the `W₂ᵏ(B)` norm. -/
def ballSobolev (k : ℕ) : Submodule ℝ (BallL2 N) where
  carrier := {f | ∃ u : ℕ → 𝒫, Tendsto (fun n => ballPolyLp (u n)) atTop (𝓝 f) ∧
    IsBallSobolevCauchy k u}
  zero_mem' := ⟨fun _ => 0, by simp, fun ε hε => ⟨0, fun n _ m _ => by
    simpa [ballSobolevSq_zero] using hε⟩⟩
  add_mem' := by
    rintro f g ⟨u, hu, hcu⟩ ⟨v, hv, hcv⟩
    refine ⟨fun n => u n + v n, by simpa using hu.add hv, fun ε hε => ?_⟩
    obtain ⟨M₁, h₁⟩ := hcu (ε / 4) (by positivity)
    obtain ⟨M₂, h₂⟩ := hcv (ε / 4) (by positivity)
    refine ⟨max M₁ M₂, fun n hn m hm => ?_⟩
    have e : u n + v n - (u m + v m) = (u n - u m) + (v n - v m) := by ring
    rw [e]
    have := ballSobolevSq_add_le k (u n - u m) (v n - v m)
    have := h₁ n (le_of_max_le_left hn) m (le_of_max_le_left hm)
    have := h₂ n (le_of_max_le_right hn) m (le_of_max_le_right hm)
    linarith
  smul_mem' := by
    rintro c f ⟨u, hu, hcu⟩
    refine ⟨fun n => c • u n, by simpa using hu.const_smul c, fun ε hε => ?_⟩
    obtain ⟨M, hM⟩ := hcu (ε / (c ^ 2 + 1)) (by positivity)
    refine ⟨M, fun n hn m hm => ?_⟩
    rw [← smul_sub, ballSobolevSq_smul]
    have h := hM n hn m hm
    have h0 := ballSobolevSq_nonneg k (u n - u m)
    have hc : c ^ 2 * ballSobolevSq k (u n - u m) ≤ (c ^ 2 + 1) * ballSobolevSq k (u n - u m) := by
      nlinarith
    calc c ^ 2 * ballSobolevSq k (u n - u m) ≤ (c ^ 2 + 1) * ballSobolevSq k (u n - u m) := hc
      _ < (c ^ 2 + 1) * (ε / (c ^ 2 + 1)) := by gcongr
      _ = ε := by field_simp

/-- **The polynomials lie in every `W₂ᵏ(B)`.** -/
theorem ballPolyLp_mem_ballSobolev (k : ℕ) (p : 𝒫) : ballPolyLp p ∈ ballSobolev (N := N) k :=
  ⟨fun _ => p, tendsto_const_nhds, fun ε hε => ⟨0, fun n _ m _ => by simpa [ballSobolevSq_zero] using hε⟩⟩

/-- **The scale decreases**: `W₂^{k+1}(B) ⊆ W₂ᵏ(B)`. -/
theorem ballSobolev_succ_le (k : ℕ) : ballSobolev (N := N) (k + 1) ≤ ballSobolev k := by
  rintro f ⟨u, hu, hcu⟩
  refine ⟨u, hu, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := hcu ε hε
  exact ⟨M, fun n hn m hm => (ballSobolevSq_le_succ k _).trans_lt (hM n hn m hm)⟩

/-! ## Closability -/

private theorem integrable_of_hasCompactSupport_mul {f g : 𝔼 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hgs : HasCompactSupport g) : Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (f := f) hgs)

/-- **Integration by parts against a test function**: `∫ ∂ᵢp φ = −∫ p ∂ᵢφ`. -/
theorem integral_pderiv_mul {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (p : 𝒫) (i : Fin N) :
    ∫ x, ballPoly (pderiv i p) x * φ x =
      -∫ x, ballPoly p x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have hφ1 : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ballPoly p) (g := φ)
    (v := EuclideanSpace.single i 1)
    (by simpa only [fderiv_ballPoly_single] using
      integrable_of_hasCompactSupport_mul (continuous_ballPoly _) hφ.continuous hφs)
    (integrable_of_hasCompactSupport_mul (continuous_ballPoly _) hφ1
      (hφs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)))
    (integrable_of_hasCompactSupport_mul (continuous_ballPoly _) hφ.continuous hφs)
    (fun x _ => (contDiff_ballPoly p (k := 1)).differentiable one_ne_zero x)
    (fun x _ => hφ.differentiable (by simp) x)
  simp only [fderiv_ballPoly_single] at h
  rw [h, neg_neg]

/-- The integral of `φ f` over the ball is the whole-space one when `φ` has support in the ball. -/
private theorem setIntegral_ball_eq_integral {φ f : 𝔼 → ℝ} (hφB : tsupport φ ⊆ ball (0 : 𝔼) 1) :
    ∫ x in ball (0 : 𝔼) 1, φ x * f x = ∫ x, φ x * f x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφB h), zero_mul]

/-- The `L²(B)` pairing with a test function. -/
theorem inner_testLp {φ : 𝔼 → ℝ} (hφ : Continuous φ) (f : BallL2 N) :
    inner ℝ (MemLp.toLp φ (memLp_unitBall_of_continuous hφ)) f = ∫ x in ball (0 : 𝔼) 1, φ x * f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_unitBall_of_continuous hφ)] with x hx
  rw [hx]
  simp [mul_comm]

theorem inner_testLp_ballPolyLp {φ : 𝔼 → ℝ} (hφ : Continuous φ) (hφB : tsupport φ ⊆ ball (0 : 𝔼) 1)
    (q : 𝒫) :
    inner ℝ (MemLp.toLp φ (memLp_unitBall_of_continuous hφ)) (ballPolyLp q) = ∫ x, φ x * ballPoly q x := by
  rw [inner_testLp hφ, ← setIntegral_ball_eq_integral hφB]
  refine integral_congr_ae ?_
  filter_upwards [ballPolyLp_ae_eq q] with x hx
  rw [hx]

/-- **An `L²(B)` class orthogonal to every test function vanishes.** -/
theorem eq_zero_of_forall_test {g : BallL2 N}
    (h : ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (0 : 𝔼) 1 →
      ∫ x in ball (0 : 𝔼) 1, φ x * g x = 0) : g = 0 := by
  have hint : IntegrableOn (g : 𝔼 → ℝ) (ball (0 : 𝔼) 1) :=
    (Lp.memLp g).integrable (by norm_num)
  have hae := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrableOn
    fun φ hφ hφs hφB => by
      simp only [smul_eq_mul]
      rw [← setIntegral_ball_eq_integral hφB]
      exact h φ hφ hφs hφB
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (hae.mono fun x hx hxB => hx hxB)

/-- If `uₙ → 0` in `L²(B)` and `∂ᵢuₙ` is Cauchy in `L²(B)`, then `∂ᵢuₙ → 0` in `L²(B)`. -/
private theorem tendsto_pderiv_of_tendsto_zero {u : ℕ → 𝒫}
    (hu : Tendsto (fun n => ballPolyLp (u n)) atTop (𝓝 0)) (i : Fin N)
    (hc : CauchySeq fun n => ballPolyLp (pderiv i (u n))) :
    Tendsto (fun n => ballPolyLp (pderiv i (u n))) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  suffices g = 0 by rwa [this] at hg
  refine eq_zero_of_forall_test fun φ hφ hφs hφB => ?_
  set φL := (memLp_unitBall_of_continuous hφ.continuous).toLp _
  have hφ1c : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  set ψL := (memLp_unitBall_of_continuous hφ1c).toLp _
  have hψB : tsupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ⊆ ball (0 : 𝔼) 1 :=
    (tsupport_fderiv_apply_subset ℝ _).trans hφB
  have e : ∀ n, inner ℝ φL (ballPolyLp (pderiv i (u n))) = -inner ℝ ψL (ballPolyLp (u n)) := by
    intro n
    rw [inner_testLp_ballPolyLp hφ.continuous hφB, inner_testLp_ballPolyLp hφ1c hψB]
    simp only [mul_comm (φ _)]
    rw [integral_pderiv_mul hφ hφs]
    simp only [mul_comm (ballPoly (u n) _)]
  have h1 : Tendsto (fun n => inner ℝ φL (ballPolyLp (pderiv i (u n)))) atTop (𝓝 (inner ℝ φL g)) :=
    tendsto_const_nhds.inner (𝕜 := ℝ) hg
  have h2 : Tendsto (fun n => inner ℝ φL (ballPolyLp (pderiv i (u n)))) atTop (𝓝 0) := by
    simp only [e]
    simpa using ((tendsto_const_nhds (x := ψL)).inner (𝕜 := ℝ) hu).neg
  rw [← inner_testLp hφ.continuous g]
  exact tendsto_nhds_unique h1 h2

private theorem tendsto_ballSq_of_tendsto_zero {u : ℕ → 𝒫}
    (hu : Tendsto (fun n => ballPolyLp (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ballSq (u n)) atTop (𝓝 0) := by
  simpa [norm_ballPolyLp_sq] using hu.norm.pow 2

/-- An `S_k`-Cauchy sequence of polynomials is Cauchy in `L²(B)`. -/
theorem cauchySeq_ballPolyLp {k : ℕ} {u : ℕ → 𝒫} (hc : IsBallSobolevCauchy k u) :
    CauchySeq fun n => ballPolyLp (u n) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := hc (ε ^ 2) (by positivity)
  refine ⟨M, fun m hm n hn => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have hsq : ‖ballPolyLp (u m - u n)‖ ^ 2 < ε ^ 2 := by
    rw [norm_ballPolyLp_sq]
    exact (ballSq_le_ballSobolevSq k _).trans_lt (hM m hm n hn)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

theorem cauchySeq_pderiv {k : ℕ} {u : ℕ → 𝒫} (hc : IsBallSobolevCauchy (k + 1) u) (i : Fin N) :
    CauchySeq fun n => ballPolyLp (pderiv i (u n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := hc (ε ^ 2) (by positivity)
  refine ⟨M, fun m hm n hn => ?_⟩
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  have hsq : ‖ballPolyLp (pderiv i (u m - u n))‖ ^ 2 < ε ^ 2 := by
    rw [norm_ballPolyLp_sq]
    exact (ballSq_le_ballSobolevSq k _).trans_lt ((ballSobolevSq_pderiv_le k _ i).trans_lt (hM m hm n hn))
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- **The polynomial core of `W₂ᵏ(B)` is closable**: polynomials `uₙ → 0` in `L²(B)`, Cauchy for
`S_k`, tend to `0` for `S_k`. -/
theorem tendsto_ballSobolevSq_of_tendsto_zero (k : ℕ) : ∀ {u : ℕ → 𝒫},
    Tendsto (fun n => ballPolyLp (u n)) atTop (𝓝 0) → IsBallSobolevCauchy k u →
      Tendsto (fun n => ballSobolevSq k (u n)) atTop (𝓝 0) := by
  induction k with
  | zero => exact fun hu _ => tendsto_ballSq_of_tendsto_zero hu
  | succ k ih =>
    intro u hu hc
    have hi : ∀ i, Tendsto (fun n => ballSobolevSq k (pderiv i (u n))) atTop (𝓝 0) := fun i =>
      ih (tendsto_pderiv_of_tendsto_zero hu i (cauchySeq_pderiv hc i)) fun ε hε => by
        obtain ⟨M, hM⟩ := hc ε hε
        exact ⟨M, fun n hn m hm => by
          rw [← map_sub]; exact (ballSobolevSq_pderiv_le k _ i).trans_lt (hM n hn m hm)⟩
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ => hi i
    simp only [Finset.sum_const_zero] at hs
    simpa [ballSobolevSq] using (tendsto_ballSq_of_tendsto_zero hu).add hs

/-- **The `W₂ᵏ(B)` norm is well defined on `ballSobolev k`**: two `S_k`-Cauchy sequences of
polynomials with the same `L²(B)` limit are `S_k`-equivalent. -/
theorem tendsto_ballSobolevSq_sub {k : ℕ} {f : BallL2 N} {u v : ℕ → 𝒫}
    (hu : Tendsto (fun n => ballPolyLp (u n)) atTop (𝓝 f)) (hcu : IsBallSobolevCauchy k u)
    (hv : Tendsto (fun n => ballPolyLp (v n)) atTop (𝓝 f)) (hcv : IsBallSobolevCauchy k v) :
    Tendsto (fun n => ballSobolevSq k (u n - v n)) atTop (𝓝 0) := by
  refine tendsto_ballSobolevSq_of_tendsto_zero k (by simpa using hu.sub hv) fun ε hε => ?_
  obtain ⟨M₁, h₁⟩ := hcu (ε / 4) (by positivity)
  obtain ⟨M₂, h₂⟩ := hcv (ε / 4) (by positivity)
  refine ⟨max M₁ M₂, fun n hn m hm => ?_⟩
  have e : u n - v n - (u m - v m) = (u n - u m) - (v n - v m) := by ring
  rw [e]
  have := ballSobolevSq_sub_le k (u n - u m) (v n - v m)
  have := h₁ n (le_of_max_le_left hn) m (le_of_max_le_left hm)
  have := h₂ n (le_of_max_le_right hn) m (le_of_max_le_right hm)
  linarith

/-! ## The trace on `W₂^{k+1}(B)` -/

/-- `‖p|_S‖²_{L²(S)} ≤ (N + 1) S_{k+1} p`. -/
private theorem norm_sphereRestrictLp_sq_le (hN : 0 < N) (k : ℕ) (p : 𝒫) :
    ‖sphereRestrictLp N p‖ ^ 2 ≤ ((N : ℝ) + 1) * ballSobolevSq (k + 1) p := by
  have h := integral_sphere_sq_le hN p
  rw [← sphereSq_eq_integral_mul, ← ballSq_eq_integral_mul, integral_ball_grad_sq_eq_sum] at h
  rw [norm_sphereRestrictLp_sq_eq_sphereSq]
  have h1 : ballSobolevSq 1 p ≤ ballSobolevSq (k + 1) p := ballSobolevSq_mono (by omega) p
  have hs : 0 ≤ ∑ i, ballSq (pderiv i p) := Finset.sum_nonneg fun i _ => ballSq_nonneg _
  have hN' : (0 : ℝ) ≤ N := N.cast_nonneg
  have e : ballSobolevSq 1 p = ballSq p + ∑ i, ballSq (pderiv i p) := rfl
  nlinarith

private theorem cauchySeq_trace (hN : 0 < N) {k : ℕ} {u : ℕ → 𝒫} (hc : IsBallSobolevCauchy (k + 1) u) :
    CauchySeq fun n => sphereRestrictLp N (u n) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := hc (ε ^ 2 / ((N : ℝ) + 1)) (by positivity)
  refine ⟨M, fun m hm n hn => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have hsq : ‖sphereRestrictLp N (u m - u n)‖ ^ 2 < ε ^ 2 := by
    calc ‖sphereRestrictLp N (u m - u n)‖ ^ 2 ≤ ((N : ℝ) + 1) * ballSobolevSq (k + 1) (u m - u n) :=
          norm_sphereRestrictLp_sq_le hN k _
      _ < ((N : ℝ) + 1) * (ε ^ 2 / ((N : ℝ) + 1)) := by gcongr; exact hM m hm n hn
      _ = ε ^ 2 := by field_simp
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- The trace of an element of `W₂^{k+1}(B)`: the `L²(S)` limit of the traces of an approximating
sequence of polynomials (`tendsto_ballTrace`). -/
def ballTraceFun (k : ℕ) (f : ballSobolev (N := N) (k + 1)) : Lp ℝ 2 (sphereMeasure N) :=
  limUnder atTop fun n => sphereRestrictLp N (f.2.choose n)

/-- **The trace does not depend on the approximating sequence.** -/
theorem tendsto_ballTrace (hN : 0 < N) {k : ℕ} (f : ballSobolev (N := N) (k + 1)) {u : ℕ → 𝒫}
    (hu : Tendsto (fun n => ballPolyLp (u n)) atTop (𝓝 (f : BallL2 N))) (hcu : IsBallSobolevCauchy (k + 1) u) :
    Tendsto (fun n => sphereRestrictLp N (u n)) atTop (𝓝 (ballTraceFun k f)) := by
  have hv := f.2.choose_spec.1
  have hcv := f.2.choose_spec.2
  have hlim : Tendsto (fun n => sphereRestrictLp N (f.2.choose n)) atTop (𝓝 (ballTraceFun k f)) :=
    (cauchySeq_trace hN hcv).tendsto_limUnder
  have hd := tendsto_ballSobolevSq_sub hu hcu hv hcv
  have hb : Tendsto (fun n => Real.sqrt (((N : ℝ) + 1) *
      ballSobolevSq (k + 1) (u n - f.2.choose n))) atTop (𝓝 0) := by
    have := (hd.const_mul ((N : ℝ) + 1)).sqrt
    rwa [mul_zero, Real.sqrt_zero] at this
  have hdist : Tendsto (fun n => ‖sphereRestrictLp N (u n - f.2.choose n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _)
      (fun n => Real.le_sqrt_of_sq_le (norm_sphereRestrictLp_sq_le hN k _)) hb
  have h0 : Tendsto (fun n => sphereRestrictLp N (u n - f.2.choose n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hdist
  have key := h0.add hlim
  rw [zero_add] at key
  exact key.congr fun n => by rw [map_sub, sub_add_cancel]

/-- **The trace `W₂^{k+1}(B) → L²(S)`**, the continuous extension of the restriction of polynomials. -/
def ballTrace (hN : 0 < N) (k : ℕ) : ballSobolev (N := N) (k + 1) →ₗ[ℝ] Lp ℝ 2 (sphereMeasure N) where
  toFun := ballTraceFun k
  map_add' f g := by
    obtain ⟨hu, hcu⟩ := f.2.choose_spec
    obtain ⟨hv, hcv⟩ := g.2.choose_spec
    refine tendsto_nhds_unique (tendsto_ballTrace hN (f + g) (u := fun n => f.2.choose n + g.2.choose n)
      (by simpa using hu.add hv) ?_) ?_
    · intro ε hε
      obtain ⟨M₁, h₁⟩ := hcu (ε / 4) (by positivity)
      obtain ⟨M₂, h₂⟩ := hcv (ε / 4) (by positivity)
      refine ⟨max M₁ M₂, fun n hn m hm => ?_⟩
      have e : f.2.choose n + g.2.choose n - (f.2.choose m + g.2.choose m) =
          (f.2.choose n - f.2.choose m) + (g.2.choose n - g.2.choose m) := by ring
      rw [e]
      have := ballSobolevSq_add_le (k + 1) (f.2.choose n - f.2.choose m) (g.2.choose n - g.2.choose m)
      have := h₁ n (le_of_max_le_left hn) m (le_of_max_le_left hm)
      have := h₂ n (le_of_max_le_right hn) m (le_of_max_le_right hm)
      linarith
    · simpa using (tendsto_ballTrace hN f hu hcu).add (tendsto_ballTrace hN g hv hcv)
  map_smul' c f := by
    obtain ⟨hu, hcu⟩ := f.2.choose_spec
    refine tendsto_nhds_unique (tendsto_ballTrace hN (c • f) (u := fun n => c • f.2.choose n)
      (by simpa using hu.const_smul c) ?_) ?_
    · intro ε hε
      obtain ⟨M, hM⟩ := hcu (ε / (c ^ 2 + 1)) (by positivity)
      refine ⟨M, fun n hn m hm => ?_⟩
      rw [← smul_sub, ballSobolevSq_smul]
      have h := hM n hn m hm
      have h0 := ballSobolevSq_nonneg (k + 1) (f.2.choose n - f.2.choose m)
      calc c ^ 2 * ballSobolevSq (k + 1) (f.2.choose n - f.2.choose m)
          ≤ (c ^ 2 + 1) * ballSobolevSq (k + 1) (f.2.choose n - f.2.choose m) := by nlinarith
        _ < (c ^ 2 + 1) * (ε / (c ^ 2 + 1)) := by gcongr
        _ = ε := by field_simp
    · simpa using (tendsto_ballTrace hN f hu hcu).const_smul c

/-- **The trace extends the restriction of polynomials.** -/
theorem ballTrace_ballPolyLp (hN : 0 < N) (k : ℕ) (p : 𝒫) :
    ballTrace hN k ⟨ballPolyLp p, ballPolyLp_mem_ballSobolev (k + 1) p⟩ = sphereRestrictLp N p := by
  show ballTraceFun k _ = _
  exact tendsto_nhds_unique (tendsto_ballTrace hN ⟨_, ballPolyLp_mem_ballSobolev (k + 1) p⟩ (u := fun _ => p)
    tendsto_const_nhds fun ε hε => ⟨0, fun n _ m _ => by simpa [ballSobolevSq_zero] using hε⟩)
    tendsto_const_nhds

/-! ## The trace maps `W₂^{k+1}(B)` onto `W₂^{k+½}(S)` -/

private theorem one_le_traceWeight_succ (k j : ℕ) : 1 ≤ traceWeight (k + 1) j := by
  unfold traceWeight
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  rw [le_div_iff₀ (by positivity), one_mul]
  calc (j : ℝ) + 1 = ((j : ℝ) + 1) ^ 1 := (pow_one _).symm
    _ ≤ ((j : ℝ) + 1) ^ (2 * (k + 1)) := pow_le_pow_right₀ hj (by omega)

/-- `‖g‖²_{L²(S)} ≤ ‖g‖²_{W₂^{k+½}(S)}` (Parseval). -/
theorem norm_sq_le_sphereSobolevNormSq {k : ℕ} {g : Lp ℝ 2 (sphereMeasure N)}
    (hg : g ∈ sphereSobolev N (k + 1)) : ‖g‖ ^ 2 ≤ sphereSobolevNormSq (k + 1) g := by
  have hP := hasSum_norm_sq_starProjection_of_isHilbertSum sphericalHarmonicLp_isHilbertSum g
  rw [← hP.tsum_eq, sphereSobolevNormSq]
  refine hP.summable.tsum_le_tsum (fun j => ?_) (mem_sphereSobolev.1 hg)
  have := one_le_traceWeight_succ k j
  have h0 : 0 ≤ ‖(sphericalHarmonicLp N j).starProjection g‖ ^ 2 := sq_nonneg _
  exact le_mul_of_one_le_left h0 this

private theorem sphereSobolevNormSq_sub_le {k : ℕ} {a b : Lp ℝ 2 (sphereMeasure N)}
    (ha : a ∈ sphereSobolev N k) (hb : b ∈ sphereSobolev N k) :
    sphereSobolevNormSq k (a - b) ≤ 2 * sphereSobolevNormSq k a + 2 * sphereSobolevNormSq k b := by
  have hsa := mem_sphereSobolev.1 ha
  have hsb := mem_sphereSobolev.1 hb
  have hsab := mem_sphereSobolev.1 (Submodule.sub_mem _ ha hb)
  rw [sphereSobolevNormSq, sphereSobolevNormSq, sphereSobolevNormSq, ← hsa.tsum_mul_left,
    ← hsb.tsum_mul_left, ← (hsa.mul_left 2).tsum_add (hsb.mul_left 2)]
  refine hsab.tsum_le_tsum (fun j => ?_) ((hsa.mul_left 2).add (hsb.mul_left 2))
  rw [map_sub]
  have hw := (traceWeight_pos k j).le
  have h : ‖sphericalHarmonicProjection N j a - sphericalHarmonicProjection N j b‖ ^ 2 ≤
      2 * ‖sphericalHarmonicProjection N j a‖ ^ 2 + 2 * ‖sphericalHarmonicProjection N j b‖ ^ 2 := by
    have := norm_sub_le (sphericalHarmonicProjection N j a) (sphericalHarmonicProjection N j b)
    nlinarith [norm_nonneg (sphericalHarmonicProjection N j a - sphericalHarmonicProjection N j b),
      norm_nonneg (sphericalHarmonicProjection N j a), norm_nonneg (sphericalHarmonicProjection N j b),
      sq_nonneg (‖sphericalHarmonicProjection N j a‖ - ‖sphericalHarmonicProjection N j b‖)]
  nlinarith [mul_le_mul_of_nonneg_left h hw]

/-- **The trace lands in `W₂^{k+½}(S)`**, `N ≥ 2`. -/
theorem ballTrace_mem_sphereSobolev (hN : 2 ≤ N) (k : ℕ) (f : ballSobolev (N := N) (k + 1)) :
    ballTrace (Nat.zero_lt_two.trans_le hN) k f ∈ sphereSobolev N (k + 1) := by
  have hN0 : 0 < N := by omega
  have hu := f.2.choose_spec.1
  have hcu := f.2.choose_spec.2
  set u := f.2.choose
  have ht : Tendsto (fun n => sphereRestrictLp N (u n)) atTop (𝓝 (ballTrace hN0 k f)) :=
    tendsto_ballTrace hN0 f hu hcu
  obtain ⟨M, hM⟩ := hcu 1 one_pos
  set B := trConst N k * (2 + 2 * ballSobolevSq (k + 1) (u M))
  have hbound : ∀ n ≥ M, sphereSobolevNormSq (k + 1) (sphereRestrictLp N (u n)) ≤ B := fun n hn => by
    refine (sphereSobolevNormSq_le_ballSobolevSq hN k (u n)).trans ?_
    have e : u n = (u n - u M) + u M := by ring
    have h1 := ballSobolevSq_add_le (k + 1) (u n - u M) (u M)
    rw [← e] at h1
    have h2 := hM n hn M le_rfl
    have hT : 0 ≤ trConst N k := trConst_nonneg k
    exact mul_le_mul_of_nonneg_left (by linarith) hT
  rw [mem_sphereSobolev]
  refine summable_of_sum_range_le (c := B) (fun j => mul_nonneg (traceWeight_pos _ _).le (sq_nonneg _))
    fun J => ?_
  have hc : Continuous fun g : Lp ℝ 2 (sphereMeasure N) =>
      ∑ j ∈ Finset.range J, traceWeight (k + 1) j * ‖sphericalHarmonicProjection N j g‖ ^ 2 :=
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((sphericalHarmonicProjection N j).continuous.norm.pow 2)
  refine le_of_tendsto ((hc.tendsto _).comp ht) ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  refine le_trans ?_ (hbound n hn)
  exact (mem_sphereSobolev.1 (sphereRestrictLp_mem_sphereSobolev hN0 (k + 1) (u n))).sum_le_tsum _
    fun j _ => mul_nonneg (traceWeight_pos _ _).le (sq_nonneg _)

/-- **The trace is onto `W₂^{k+½}(S)`**, `N ≥ 2`, with a harmonic right inverse: every `g` of the
scale is the trace of the `L²(B)` limit of harmonic polynomials whose traces approximate `g`. -/
theorem exists_ballTrace_eq (hN : 2 ≤ N) (k : ℕ) {g : Lp ℝ 2 (sphereMeasure N)}
    (hg : g ∈ sphereSobolev N (k + 1)) :
    ∃ F : ballSobolev (N := N) (k + 1), ballTrace (Nat.zero_lt_two.trans_le hN) k F = g := by
  have hN0 : 0 < N := by omega
  choose p hpΔ hp using fun n : ℕ => exists_sphereSobolevNormSq_sub_lt hg (ε := 1 / ((n : ℝ) + 1))
    (by positivity)
  have hmem : ∀ n, g - sphereRestrictLp N (p n) ∈ sphereSobolev N (k + 1) := fun n =>
    Submodule.sub_mem _ hg (sphereRestrictLp_mem_sphereSobolev hN0 _ _)
  have hS : ∀ n m, ballSobolevSq (k + 1) (p n - p m) ≤
      extConst N (k + 1) * (2 / ((m : ℝ) + 1) + 2 / ((n : ℝ) + 1)) := fun n m => by
    have hΔ : scalarLaplacian (p n - p m) = 0 := by rw [map_sub, hpΔ, hpΔ, sub_zero]
    have h1 := ballSobolevSq_le_traceSum hN0 (k + 1) _ (p n - p m) hΔ
      fun j hj => homogeneousComponent_eq_zero j _ hj
    rw [← sphereSobolevNormSq_sphereRestrictLp (k + 1) hΔ (fun j hj => homogeneousComponent_eq_zero j _ hj)
      rfl] at h1
    have e : sphereRestrictLp N (p n - p m) =
        (g - sphereRestrictLp N (p m)) - (g - sphereRestrictLp N (p n)) := by rw [map_sub]; abel
    have h2 := sphereSobolevNormSq_sub_le (hmem m) (hmem n)
    rw [← e] at h2
    have h3 := hp m
    have h4 := hp n
    have hC : 0 ≤ extConst N (k + 1) := extConst_nonneg (k + 1)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
    have : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    linarith
  have hcp : IsBallSobolevCauchy (k + 1) p := fun ε hε => by
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * (extConst N (k + 1) + 1) / ε)
    refine ⟨M, fun n hn m hm => (hS n m).trans_lt ?_⟩
    have hC : 0 ≤ extConst N (k + 1) := extConst_nonneg (k + 1)
    have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    have hn' : (M : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 2 / ((m : ℝ) + 1) ≤ 2 / M := div_le_div_of_nonneg_left (by norm_num) hM0 (by linarith)
    have h2 : 2 / ((n : ℝ) + 1) ≤ 2 / M := div_le_div_of_nonneg_left (by norm_num) hM0 (by linarith)
    have h3 : extConst N (k + 1) * (4 / M) < ε := by
      rw [div_lt_iff₀ hε] at hM
      rw [mul_div_assoc', div_lt_iff₀ hM0]
      nlinarith
    calc extConst N (k + 1) * (2 / ((m : ℝ) + 1) + 2 / ((n : ℝ) + 1))
        ≤ extConst N (k + 1) * (4 / M) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          have : (4 : ℝ) / M = 2 / M + 2 / M := by ring
          linarith
      _ < ε := h3
  have hcL : CauchySeq fun n => ballPolyLp (p n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hcp (ε ^ 2) (by positivity)
    refine ⟨M, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hsq : ‖ballPolyLp (p m - p n)‖ ^ 2 < ε ^ 2 := by
      rw [norm_ballPolyLp_sq]
      exact (ballSq_le_ballSobolevSq (k + 1) _).trans_lt (hM m hm n hn)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcL
  refine ⟨⟨F, p, hF, hcp⟩, ?_⟩
  have ht := tendsto_ballTrace hN0 ⟨F, p, hF, hcp⟩ hF hcp
  refine tendsto_nhds_unique ht ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
    rwa [Real.sqrt_zero] at this
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  rw [norm_sub_rev]
  exact Real.le_sqrt_of_sq_le ((norm_sq_le_sphereSobolevNormSq (hmem n)).trans (hp n).le)

end CliffordAnalysis

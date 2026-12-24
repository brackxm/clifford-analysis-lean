/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.BallSobolevCompletion
public import Mathlib.Analysis.Distribution.TestFunction

/-!
# `W₂⁰(B) = L²(B)`, weak derivatives, and the Sobolev scale of the ball as distributions

Three facts about the scale `ballSobolev N k` of `Spherical/BallSobolevCompletion.lean` (the
completion of the polynomials of the unit ball `B` of `ℝᴺ` in `W₂ᵏ(B)`, inside `L²(B)`):

* `denseRange_ballPolyLp`, `ballSobolev_zero_eq_top` — **the polynomials are dense in `L²(B)`**, so
  `W₂⁰(B) = L²(B)`: bounded continuous functions are dense in `L²(B)` (mathlib's
  `BoundedContinuousFunction.toLp_denseRange`, `B` of finite measure), and on the compact closed
  ball a continuous function is a uniform limit of polynomials (Stone–Weierstrass, mathlib's
  `ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints`, the coordinates
  separating points); a uniform bound `δ` on `B` bounds the `L²(B)` norm by `|B|^{1/2} δ`;
* `ballDist` — **an `L²(B)` function as a distribution on the ball**, `⟨f, φ⟩ = ∫_B f φ` for the
  test functions `φ ∈ 𝓓(B)` (mathlib's `TestFunction` on the open ball `ballOpens N`), injective
  (`ballDist_injective`, from `eq_zero_of_forall_test`);
* `IsBallWeakDeriv`, `exists_isBallWeakDeriv`, `ballPartial` — **the elements of `W₂^{k+1}(B)` have
  weak derivatives in `W₂ᵏ(B)`**: `∂ᵢf` is the `L²(B)` limit of the derivatives `∂ᵢuₙ` of an
  approximating sequence (Cauchy in `S_k` by `S_k(∂ᵢp) ≤ S_{k+1}(p)`), it satisfies
  `⟨∂ᵢf, φ⟩ = −⟨f, ∂ᵢφ⟩` for every test function (integration by parts for the polynomials, then
  the limit), and it is determined by that identity; `ballPartial i k` is the linear map
  `W₂^{k+1}(B) → W₂ᵏ(B)`, extending `pderiv i` on the polynomials (`ballPartial_ballPolyLp`).

The distributional form is the one the matrix scales of [ABBDeSMS14] on the ball are built on
(`Hermitian/BallMatrixSobolev.lean`): there the paper's operators act on all distributions, and
the scale is cut out by the coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial TopologicalSpace

open scoped ContDiff Distributions

namespace CliffordAnalysis

open ClassicalAnalysis

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)
local notation "𝒫" => MvPolynomial (Fin N) ℝ
local notation "μB" => Measure.restrict (volume : Measure (EuclideanSpace ℝ (Fin N))) (ball 0 1)

/-! ## The polynomials are dense in `L²(B)` -/

/-- The coordinate `xᵢ` on the closed unit ball. -/
private def coordOn (i : Fin N) : C(closedBall (0 : 𝔼) 1, ℝ) :=
  ⟨fun x => (x : 𝔼) i, (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩

/-- The polynomial functions on the closed unit ball. -/
private def polyOn : 𝒫 →ₐ[ℝ] C(closedBall (0 : 𝔼) 1, ℝ) := aeval coordOn

private theorem aeval_coordOn (p : 𝒫) (x : closedBall (0 : 𝔼) 1) :
    polyOn p x = ballPoly p x := by
  simp only [polyOn]
  induction p using MvPolynomial.induction_on with
  | C a => simp [ballPoly]
  | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq, ballPoly_add]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, ContinuousMap.mul_apply, hp]
    simp only [ballPoly, eval_mul, eval_X]
    rfl

private theorem separatesPoints_coordOn : (polyOn (N := N)).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, (x : 𝔼) i ≠ (y : 𝔼) i := by
    by_contra h
    push Not at h
    exact hxy (Subtype.ext (PiLp.ext h))
  exact ⟨_, ⟨coordOn i, ⟨X i, aeval_X _ _⟩, rfl⟩, hi⟩

/-- **The polynomials are dense in `L²(B)`.** -/
theorem denseRange_ballPolyLp : DenseRange (ballPolyLp : 𝒫 → BallL2 N) := by
  have : CompactSpace (closedBall (0 : 𝔼) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μB ℝ (p := 2) (by norm_num)
  refine dense_closure.1 (hd.mono ?_)
  rintro _ ⟨g, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set c : ℝ := (measureUnivNNReal μB : ℝ) ^ (2 : ENNReal).toReal⁻¹
  have hc : 0 ≤ c := by positivity
  obtain ⟨⟨q, hq⟩, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints _
      separatesPoints_coordOn ((g : C(𝔼, ℝ)).restrict (closedBall (0 : 𝔼) 1)) (ε / (c + 1))
      (by positivity)
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hq
  refine ⟨ballPolyLp p, ⟨p, rfl⟩, ?_⟩
  have hbound : ∀ᵐ x ∂μB, ‖(BoundedContinuousFunction.toLp 2 μB ℝ g - ballPolyLp p) x‖ ≤
      ε / (c + 1) := by
    filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 μB ℝ g) (ballPolyLp p),
      BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μB) (𝕜 := ℝ) g, ballPolyLp_ae_eq p,
      ae_restrict_mem measurableSet_ball] with x h1 h2 h3 hx
    rw [h1, Pi.sub_apply, h2, h3]
    have hxc : x ∈ closedBall (0 : 𝔼) 1 := ball_subset_closedBall hx
    have h := (ContinuousMap.norm_coe_le_norm _ ⟨x, hxc⟩).trans hnear.le
    rw [ContinuousMap.sub_apply, aeval_coordOn, norm_sub_rev] at h
    exact h
  rw [dist_eq_norm]
  calc ‖BoundedContinuousFunction.toLp 2 μB ℝ g - ballPolyLp p‖ ≤ c * (ε / (c + 1)) :=
        Lp.norm_le_of_ae_bound (by positivity) hbound
    _ < ε := by
        rw [mul_div_assoc']
        exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)

/-- A polynomial sequence convergent in `L²(B)` is Cauchy for `S₀`. -/
private theorem isBallSobolevCauchy_zero {u : ℕ → 𝒫} {f : BallL2 N}
    (hu : Tendsto (fun n => ballPolyLp (u n)) atTop (𝓝 f)) : IsBallSobolevCauchy 0 u := by
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  refine ⟨M, fun n hn m hm => ?_⟩
  have h := hM n hn m hm
  rw [dist_eq_norm, ← map_sub] at h
  show ballSq (u n - u m) < ε
  rw [← norm_ballPolyLp_sq]
  calc ‖ballPolyLp (u n - u m)‖ ^ 2 < Real.sqrt ε ^ 2 := by gcongr
    _ = ε := Real.sq_sqrt hε.le

/-- **`W₂⁰(B) = L²(B)`.** -/
theorem ballSobolev_zero_eq_top : ballSobolev (N := N) 0 = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have hd := denseRange_ballPolyLp (N := N)
  have : ∀ n : ℕ, ∃ p : 𝒫, dist (ballPolyLp p) f < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.1 (hd f) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨p, by rw [dist_comm]; exact hp⟩
  choose u hu using this
  have ht : Tendsto (fun n => ballPolyLp (u n)) atTop (𝓝 f) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hu n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨u, ht, isBallSobolevCauchy_zero ht⟩

/-! ## `L²(B)` functions as distributions on the ball -/

variable (N) in
/-- The open unit ball of `ℝᴺ`. -/
def ballOpens : Opens 𝔼 := ⟨ball 0 1, isOpen_ball⟩

/-- A test function on the ball as an element of `L²(B)`. -/
def testLp : 𝓓(ballOpens N, ℝ) →ₗ[ℝ] BallL2 N where
  toFun φ := (memLp_unitBall_of_continuous φ.continuous).toLp _
  map_add' φ ψ := by rw [← MemLp.toLp_add]; rfl
  map_smul' c φ := by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl

/-- **An `L²(B)` function as a distribution on the ball**: `⟨f, φ⟩ = ∫_B f φ`. -/
def ballDist : BallL2 N →ₗ[ℝ] 𝓓(ballOpens N, ℝ) →ₗ[ℝ] ℝ := (innerₗ (BallL2 N)).compl₂ testLp

theorem ballDist_apply_inner (f : BallL2 N) (φ : 𝓓(ballOpens N, ℝ)) :
    ballDist f φ = inner ℝ f (testLp φ) := rfl

private theorem ballDist_apply (f : BallL2 N) (φ : 𝓓(ballOpens N, ℝ)) :
    ballDist f φ = ∫ x in ball (0 : 𝔼) 1, φ x * f x := by
  rw [← inner_testLp φ.continuous f, real_inner_comm]
  rfl

private theorem tsupport_subset_ball (φ : 𝓓(ballOpens N, ℝ)) : tsupport φ ⊆ ball (0 : 𝔼) 1 :=
  φ.tsupport_subset

/-- **The distribution of an `L²(B)` function determines it.** -/
theorem ballDist_injective : Function.Injective (ballDist (N := N)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => eq_zero_of_forall_test fun φ hφ hφs hφB => ?_
  have h := LinearMap.congr_fun hf ⟨φ, hφ, hφs, hφB⟩
  rwa [ballDist_apply] at h

variable (N) in
/-- The partial derivative `∂ᵢ` of test functions on the ball. -/
def testDeriv (i : Fin N) : 𝓓(ballOpens N, ℝ) →ₗ[ℝ] 𝓓(ballOpens N, ℝ) :=
  (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ))).toLinearMap

theorem coe_testDeriv (i : Fin N) (φ : 𝓓(ballOpens N, ℝ)) :
    (testDeriv N i φ : 𝔼 → ℝ) = fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  funext x
  simp only [testDeriv, ContinuousLinearMap.coe_coe]
  rw [TestFunction.lineDerivCLM_apply_of_le le_top]
  exact ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv

/-- **`g` is the weak derivative `∂ᵢf` in the ball**: `⟨g, φ⟩ = −⟨f, ∂ᵢφ⟩` for every test
function. -/
def IsBallWeakDeriv (i : Fin N) (f g : BallL2 N) : Prop :=
  ballDist g = -(ballDist f ∘ₗ testDeriv N i)

/-- **The weak derivative is unique.** -/
theorem IsBallWeakDeriv.unique {i : Fin N} {f g g' : BallL2 N} (h : IsBallWeakDeriv i f g)
    (h' : IsBallWeakDeriv i f g') : g = g' :=
  ballDist_injective (h.trans h'.symm)

theorem IsBallWeakDeriv.add {i : Fin N} {f f' g g' : BallL2 N} (h : IsBallWeakDeriv i f g)
    (h' : IsBallWeakDeriv i f' g') : IsBallWeakDeriv i (f + f') (g + g') := by
  rw [IsBallWeakDeriv, map_add, map_add, h, h', LinearMap.add_comp, neg_add]

theorem IsBallWeakDeriv.smul {i : Fin N} {f g : BallL2 N} (c : ℝ) (h : IsBallWeakDeriv i f g) :
    IsBallWeakDeriv i (c • f) (c • g) := by
  rw [IsBallWeakDeriv, map_smul, map_smul, h, LinearMap.smul_comp, smul_neg]

/-- On polynomials the weak derivative is the derivative: integration by parts. -/
theorem isBallWeakDeriv_ballPolyLp (i : Fin N) (p : 𝒫) :
    IsBallWeakDeriv i (ballPolyLp p) (ballPolyLp (pderiv i p)) := by
  ext φ
  have hψ : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψB : tsupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ⊆ ball (0 : 𝔼) 1 :=
    (tsupport_fderiv_apply_subset ℝ _).trans (tsupport_subset_ball φ)
  rw [LinearMap.neg_apply, LinearMap.comp_apply, ballDist_apply, ballDist_apply, coe_testDeriv,
    ← inner_testLp φ.continuous, inner_testLp_ballPolyLp φ.continuous (tsupport_subset_ball φ),
    ← inner_testLp hψ, inner_testLp_ballPolyLp hψ hψB]
  simp only [mul_comm (φ _), mul_comm (fderiv ℝ φ _ _)]
  exact integral_pderiv_mul φ.contDiff φ.hasCompactSupport p i

/-- **Weak derivatives on the scale**: an element of `W₂^{k+1}(B)` has weak derivatives in
`W₂ᵏ(B)`, the `L²(B)` limits of the derivatives of any approximating sequence. -/
theorem exists_isBallWeakDeriv {k : ℕ} {f : BallL2 N} (hf : f ∈ ballSobolev (k + 1)) (i : Fin N) :
    ∃ g ∈ ballSobolev k, IsBallWeakDeriv i f g := by
  obtain ⟨u, hu, hcu⟩ := hf
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_pderiv hcu i)
  refine ⟨g, ⟨fun n => pderiv i (u n), hg, fun ε hε => ?_⟩, ?_⟩
  · obtain ⟨M, hM⟩ := hcu ε hε
    exact ⟨M, fun n hn m hm => by
      rw [← map_sub]; exact (ballSobolevSq_pderiv_le k _ i).trans_lt (hM n hn m hm)⟩
  · ext φ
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

/-- **The partial derivative `∂ᵢ : W₂^{k+1}(B) → W₂ᵏ(B)`**, the weak derivative. -/
def ballPartial (i : Fin N) (k : ℕ) :
    ballSobolev (N := N) (k + 1) →ₗ[ℝ] ballSobolev (N := N) k where
  toFun f := ⟨(exists_isBallWeakDeriv f.2 i).choose, (exists_isBallWeakDeriv f.2 i).choose_spec.1⟩
  map_add' f g := Subtype.ext <| IsBallWeakDeriv.unique
    (exists_isBallWeakDeriv (f + g).2 i).choose_spec.2
    ((exists_isBallWeakDeriv f.2 i).choose_spec.2.add (exists_isBallWeakDeriv g.2 i).choose_spec.2)
  map_smul' c f := Subtype.ext <| IsBallWeakDeriv.unique
    (exists_isBallWeakDeriv (c • f).2 i).choose_spec.2
    ((exists_isBallWeakDeriv f.2 i).choose_spec.2.smul c)

theorem isBallWeakDeriv_ballPartial (i : Fin N) (k : ℕ) (f : ballSobolev (N := N) (k + 1)) :
    IsBallWeakDeriv i f (ballPartial i k f) :=
  (exists_isBallWeakDeriv f.2 i).choose_spec.2

/-- **`∂ᵢ` extends the derivative of polynomials.** -/
theorem ballPartial_ballPolyLp (i : Fin N) (k : ℕ) (p : 𝒫) :
    (ballPartial i k ⟨ballPolyLp p, ballPolyLp_mem_ballSobolev (k + 1) p⟩ : BallL2 N) =
      ballPolyLp (pderiv i p) :=
  (isBallWeakDeriv_ballPartial i k _).unique (isBallWeakDeriv_ballPolyLp i p)

end CliffordAnalysis

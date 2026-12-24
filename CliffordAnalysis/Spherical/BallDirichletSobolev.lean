/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.BallDirichletRegularity
public import CliffordAnalysis.Spherical.BallSobolevWeak

/-!
# The Dirichlet problem for the Laplacian in the Sobolev scale of the unit ball

For the unit ball `B` of `ℝᴺ`, `N ≥ 2`, and the scale `W₂ᵏ(B) = ballSobolev k` of
`Spherical/BallSobolevCompletion.lean`:

* `IsBallWeakLaplacian f g` — `g = Δf` weakly in the ball, `⟨g, φ⟩ = ⟨f, Δφ⟩` for every test
  function (`testLap`), which on polynomials is the Laplacian (`isBallWeakLaplacian_ballPolyLp`);
* `exists_ballDirichlet` — **the Dirichlet problem `Δz = f`, `tr z = 0` is solvable in
  `W₂^{k+2}(B)` for `f ∈ W₂ᵏ(B)`**, every `k ≥ 0`: `z` is the `L²(B)` limit of the polynomial
  Dirichlet solutions `G uₙ` of an approximating sequence, which is Cauchy for `S_{k+2}` by the
  regularity estimate `S_{k+2}(G u) ≤ R_k S_k u` (`ballSobolevSq_ballDirichletPoly_le`).

This is the regularity up to the boundary of the Dirichlet problem on the ball in [ABBDeSMS14]
(the field `laplace_exists` for `k ≥ 1`, and the Teodorescu
transform through `4𝒟² = σΔ`); see the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial TopologicalSpace

open scoped Distributions

namespace CliffordAnalysis

open ClassicalAnalysis

variable {N : ℕ}

local notation "𝒫" => MvPolynomial (Fin N) ℝ

variable (N) in
/-- The Laplacian `Δ = ∑ᵢ ∂ᵢ²` of test functions on the ball. -/
def testLap : 𝓓(ballOpens N, ℝ) →ₗ[ℝ] 𝓓(ballOpens N, ℝ) := ∑ i, testDeriv N i ∘ₗ testDeriv N i

/-- **`g` is the weak Laplacian `Δf` in the ball**: `⟨g, φ⟩ = ⟨f, Δφ⟩` for every test function. -/
def IsBallWeakLaplacian (f g : BallL2 N) : Prop :=
  ballDist g = ballDist f ∘ₗ testLap N

/-- On polynomials the weak Laplacian is the Laplacian: integration by parts twice. -/
theorem isBallWeakLaplacian_ballPolyLp (p : 𝒫) :
    IsBallWeakLaplacian (ballPolyLp p) (ballPolyLp (scalarLaplacian p)) := by
  have h : ∀ i, ballDist (ballPolyLp (pderiv i (pderiv i p))) =
      ballDist (ballPolyLp p) ∘ₗ (testDeriv N i ∘ₗ testDeriv N i) := fun i => by
    rw [isBallWeakDeriv_ballPolyLp i (pderiv i p), isBallWeakDeriv_ballPolyLp i p,
      LinearMap.neg_comp, neg_neg, LinearMap.comp_assoc]
  rw [IsBallWeakLaplacian, scalarLaplacian_apply, map_sum, map_sum]
  simp_rw [h]
  ext φ
  simp [testLap, LinearMap.sum_apply, map_sum]

/-- **The Dirichlet problem for `Δ` in `W₂^{k+2}(B)`**: for `f ∈ W₂ᵏ(B)`, `N ≥ 2`, there is
`z ∈ W₂^{k+2}(B)` with trace `0` (the trace of `W₂¹(B)`) and `Δz = f` weakly in the ball. -/
theorem exists_ballDirichlet (hN : 2 ≤ N) {k : ℕ} {f : BallL2 N} (hf : f ∈ ballSobolev k) :
    ∃ z ∈ ballSobolev (N := N) (k + 2),
      (∀ hz1 : z ∈ ballSobolev 1, ballTrace (by omega) 0 ⟨z, hz1⟩ = 0) ∧
        IsBallWeakLaplacian z f := by
  have hN0 : 0 < N := by omega
  obtain ⟨u, hu, hcu⟩ := hf
  set v : ℕ → 𝒫 := fun n => ballDirichletPoly hN0 (u n)
  have hcv : IsBallSobolevCauchy (k + 2) v := by
    intro ε hε
    obtain ⟨M, hM⟩ := hcu (ε / (dirConst N k + 1)) (by have := dirConst_nonneg (N := N) k; positivity)
    refine ⟨M, fun n hn m hm => ?_⟩
    have hR := dirConst_nonneg (N := N) k
    have h1 := ballSobolevSq_ballDirichletPoly_le hN k (u n - u m)
    rw [map_sub] at h1
    have h2 := hM n hn m hm
    have h0 := ballSobolevSq_nonneg k (u n - u m)
    calc ballSobolevSq (k + 2) (v n - v m) ≤ dirConst N k * ballSobolevSq k (u n - u m) := h1
      _ ≤ (dirConst N k + 1) * ballSobolevSq k (u n - u m) := by nlinarith
      _ < (dirConst N k + 1) * (ε / (dirConst N k + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_ballPolyLp hcv)
  have hzk : z ∈ ballSobolev (k + 2) := ⟨v, hz, hcv⟩
  refine ⟨z, hzk, ?_, ?_⟩
  · intro hz1
    have hcv1 : IsBallSobolevCauchy 1 v := fun ε hε => by
      obtain ⟨M, hM⟩ := hcv ε hε
      exact ⟨M, fun n hn m hm => (ballSobolevSq_mono (by omega) _).trans_lt (hM n hn m hm)⟩
    have ht := tendsto_ballTrace hN0 ⟨z, hz1⟩ (u := v) hz hcv1
    have h0 : ∀ n, sphereRestrictLp N (v n) = 0 := fun n => by
      rw [← map_zero (sphereRestrictLp N)]
      exact sphereRestrictLp_eq_of_scalarSphereRestrict_eq
        (by rw [scalarSphereRestrict_ballDirichletPoly, map_zero])
    simp only [h0] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds)
  · ext φ
    have h1 : Tendsto (fun n => ballDist (ballPolyLp (u n)) φ) atTop (𝓝 (ballDist f φ)) := by
      simp only [ballDist_apply_inner]
      exact hu.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ballDist (ballPolyLp (u n)) φ) atTop
        (𝓝 (ballDist z (testLap N φ))) := by
      have e : ∀ n, ballDist (ballPolyLp (u n)) φ = ballDist (ballPolyLp (v n)) (testLap N φ) :=
        fun n => by
          rw [← scalarLaplacian_ballDirichletPoly hN0 (u n)]
          exact LinearMap.congr_fun (isBallWeakLaplacian_ballPolyLp (v n)) φ
      simp only [e, ballDist_apply_inner]
      exact hz.inner tendsto_const_nhds
    rw [LinearMap.comp_apply]
    exact tendsto_nhds_unique h1 h2

end CliffordAnalysis

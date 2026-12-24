/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HarmonicBergman
public import CliffordAnalysis.Harmonic.MonogenicMeanValue
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The powers `z^k` in the Bergman space of the unit disc

The introduction of [BDeSL12, p. 304]: a function `f` holomorphic in the unit disc is
`f(z) = ∑_k f^{(k)}(0)/k! z^k`, `(z^k)' = k z^{k−1}`, and the powers `z^k` form an orthogonal basis
of the holomorphic functions in `L²(B₂)`.

* `hasSum_taylorSeries_disc`, `deriv_pow_disc` — the Taylor series and `(z^k)' = k z^{k−1}`;
* `discPt` — `ℝ² ≅ ℂ`, `x ↦ x₁ + i x₂`, a linear isometry;
* the orthogonality `z^a ⊥ z^b`, `a ≠ b`, is `cpolyBallInner_planeForm_false_pow`
  (`Spherical/SphericalHarmonicBranchingL2.lean`);
* `setIntegral_ball_discPt_eq_zero` — `∫_{B₂} H = 0` for `H` holomorphic in the disc, integrable,
  with `H(0) = 0`: the mean-value property on the discs of radius `r < 1` and `r → 1`;
* `ae_eq_zero_of_setIntegral_conj_pow_mul_eq_zero` — **completeness**: a holomorphic `G` in
  `L²(B₂)` with `⟨z^k, G⟩ = ∫_{B₂} z̄^k G = 0` for every `k` vanishes a.e. on `B₂`. `G` is harmonic,
  so it is the sum of its series in the Gel'fand–Tsetlin basis `z^a`, `z̄^b` of the harmonic Bergman
  space (`hasSum_gtBallL2` with `n = 1`); the coefficients of `z^a` vanish by hypothesis and those
  of `z̄^b`, `b ≥ 1`, because `⟨z̄^b, G⟩ = ∫_{B₂} z^b G = 0` by the mean value.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The Taylor series -/

/-- **[BDeSL12, p. 304]**: `f(z) = ∑_k f^{(k)}(0)/k! z^k` for `f` holomorphic in the unit disc. -/
theorem hasSum_taylorSeries_disc {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ => iteratedDeriv k f 0 / (k.factorial : ℂ) * z ^ k) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  simp only [sub_zero, smul_eq_mul] at h
  convert h using 2 with k
  ring

/-- **[BDeSL12, p. 304]**: `(z^k)' = k z^{k−1}`. -/
theorem deriv_pow_disc (k : ℕ) (z : ℂ) : deriv (fun w : ℂ => w ^ k) z = k * z ^ (k - 1) := by
  simp

/-! ## The disc in `ℝ²` -/

local notation "𝔼₂" => EuclideanSpace ℝ (Fin (1 + 1))

/-- `ℝ² ≅ ℂ`, `x ↦ x₁ + i x₂`. -/
def discPt : 𝔼₂ ≃ₗᵢ[ℝ] ℂ := (Complex.orthonormalBasisOneI.repr.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ)

private theorem discPt_apply (x : 𝔼₂) : discPt x = x 0 + x 1 * Complex.I := rfl

private theorem norm_discPt (x : 𝔼₂) : ‖discPt x‖ = ‖x‖ := discPt.norm_map x

/-- The Gel'fand–Tsetlin polynomials of `ℂ¹` on the ball: `z^a z̄^b`. -/
private theorem hzBallFn_gtB_zero {a b : ℕ} (p : GTP 0 a b) (x : 𝔼₂) :
    hzBallFn (gtB p) x = discPt x ^ a * starRingEnd ℂ (discPt x) ^ b := by
  have hz : hzX (euclideanSpaceEquiv (1 + 1) x) 0 = discPt x := by
    apply Complex.ext <;> simp [hzX, discPt_apply]
  simp only [hzBallFn, hzFn, gtB, map_mul, map_pow, MvPolynomial.eval_X, hzPt_castAdd, hzPt_natAdd,
    hz]

open Laplacian InnerProductSpace in
/-- Precomposition with a linear isometry between two spaces keeps harmonicity. -/
private theorem harmonicAt_comp_linearIsometryEquiv' {E E' F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E' ≃ₗᵢ[ℝ] E) {u : E → F}
    {y : E'} (hu : InnerProductSpace.HarmonicAt u (e y)) :
    InnerProductSpace.HarmonicAt (u ∘ e) y := by
  have hlap : ∀ z : E', Δ (u ∘ e) z = Δ u (e z) := by
    intro z
    set b := stdOrthonormalBasis ℝ E'
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ e) b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis u (b.map e)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (e.toContinuousLinearEquiv).iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
      (Set.mem_univ (e z)) 2
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
    change iteratedFDeriv ℝ 2 (u ∘ e.toContinuousLinearEquiv) z _ = _
    rw [h]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
    congr 1
    ext j
    fin_cases j <;> rfl
  refine ⟨hu.1.comp y e.contDiff.contDiffAt, ?_⟩
  have hev := e.continuous.continuousAt.eventually hu.2
  filter_upwards [hev] with z hz
  rw [hlap, hz]
  rfl

/-- A function holomorphic in the unit disc, read on `B₂ ⊂ ℝ²`, is harmonic there. -/
private theorem harmonicOnNhd_comp_discPt {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) :
    InnerProductSpace.HarmonicOnNhd (fun x : 𝔼₂ => G (discPt x)) (ball 0 1) := by
  intro x hx
  have hx' : discPt x ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_discPt]; exact mem_ball_zero_iff.1 hx
  exact harmonicAt_comp_linearIsometryEquiv' discPt
    (AnalyticAt.harmonicAt (hG.analyticAt (isOpen_ball.mem_nhds hx')))

/-! ## The mean value -/

/-- **`∫_{B₂} H = 0`** for `H` holomorphic in the unit disc with `H(0) = 0` and `H ∈ L¹(B₂)`. -/
theorem setIntegral_ball_discPt_eq_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (h0 : H 0 = 0) (hint : IntegrableOn (fun x : 𝔼₂ => H (discPt x)) (ball 0 1)) :
    ∫ x in ball (0 : 𝔼₂) 1, H (discPt x) = 0 := by
  set s : ℕ → Set 𝔼₂ := fun k => ball 0 (1 - 1 / ((k : ℝ) + 2)) with hs
  have hr : ∀ k : ℕ, 0 < 1 - 1 / ((k : ℝ) + 2) ∧ 1 - 1 / ((k : ℝ) + 2) < 1 := by
    intro k
    have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    constructor
    · rw [sub_pos, div_lt_one this]; linarith [k.cast_nonneg (α := ℝ)]
    · have := one_div_pos.2 this; linarith
  have hunion : (⋃ k, s k) = ball (0 : 𝔼₂) 1 := by
    ext x
    simp only [hs, mem_iUnion, mem_ball_zero_iff]
    constructor
    · rintro ⟨k, hk⟩; exact hk.trans (hr k).2
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      refine ⟨k, ?_⟩
      have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
  have hmono : Monotone s := by
    intro k l hkl
    refine ball_subset_ball ?_
    have : ((k : ℝ) + 2) ≤ (l : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hkl 2
    have := one_div_le_one_div_of_le (by positivity) this
    linarith
  have hzero : ∀ k, ∫ x in s k, H (discPt x) = 0 := by
    intro k
    have hsub : closedBall (0 : 𝔼₂) (1 - 1 / ((k : ℝ) + 2)) ⊆ ball 0 1 :=
      closedBall_subset_ball (hr k).2
    have hcont : ContinuousOn (fun x : 𝔼₂ => H (discPt x)) (closedBall 0 (1 - 1 / ((k : ℝ) + 2))) := by
      refine (hH.continuousOn.comp discPt.continuous.continuousOn fun x hx => ?_).mono hsub
      rw [mem_ball_zero_iff, norm_discPt]; exact mem_ball_zero_iff.1 hx
    rw [setIntegral_ball_eq_of_harmonicOnNhd (n := 1 + 1) le_rfl (hr k).1 hcont
      ((harmonicOnNhd_comp_discPt hH).mono (ball_subset_ball (hr k).2.le)), map_zero, h0, smul_zero]
  have ht := tendsto_setIntegral_of_monotone (fun k => measurableSet_ball) hmono
    (by rw [hunion]; exact hint)
  rw [hunion, show (fun i => ∫ x in s i, H (discPt x)) = fun _ => 0 from funext hzero] at ht
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

/-! ## Completeness -/

/-- **[BDeSL12, p. 304], completeness of the `z^k` in the holomorphic functions of `L²(B₂)`**: if
`G` is holomorphic in the unit disc, square integrable on `B₂`, and `⟨z^k, G⟩ = ∫_{B₂} z̄^k G = 0`
for every `k`, then `G = 0` a.e. on `B₂`. -/
theorem ae_eq_zero_of_setIntegral_conj_pow_mul_eq_zero {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1))
    (hL2 : MemLp (fun x : 𝔼₂ => G (discPt x)) 2 (volume.restrict (ball 0 1)))
    (horth : ∀ k : ℕ, ∫ x in ball (0 : 𝔼₂) 1, starRingEnd ℂ (discPt x ^ k) * G (discPt x) = 0) :
    (fun x : 𝔼₂ => G (discPt x)) =ᵐ[volume.restrict (ball 0 1)] 0 := by
  set F : HzBallL2 1 := hL2.toLp _ with hF
  have hFmem : F ∈ harmonicBergman 1 := ⟨_, harmonicOnNhd_comp_discPt hG, hL2.coeFn_toLp⟩
  have hsum := hasSum_gtBallL2 0 hFmem
  have hint : Integrable (fun x : 𝔼₂ => G (discPt x)) (volume.restrict (ball 0 1)) :=
    hL2.integrable one_le_two
  have hinner : ∀ μ : GTPAll 0, inner ℂ (gtBallL2 0 μ) F = 0 := by
    rintro ⟨⟨a, b⟩, p⟩
    rw [gtBallL2, L2.inner_def]
    have hae : (fun x => inner ℂ ((hzBallL2 (0 + 1) (gtB p) : 𝔼₂ → ℂ) x) ((F : 𝔼₂ → ℂ) x)) =ᵐ[
        volume.restrict (ball 0 1)] fun x => starRingEnd ℂ (discPt x ^ a *
          starRingEnd ℂ (discPt x) ^ b) * G (discPt x) := by
      filter_upwards [hzBallL2_ae_eq (gtB p), hL2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, hzBallFn_gtB_zero, mul_comm]
    rw [integral_congr_ae hae]
    rcases p.2 with ha | hb
    · -- `z̄^b`: `⟨z̄^b, G⟩ = ∫ z^b G`
      obtain rfl : a = 0 := ha
      simp only [pow_zero, one_mul, map_pow, Complex.conj_conj]
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · simpa using horth 0
      · refine setIntegral_ball_discPt_eq_zero (H := fun w => w ^ b * G w)
          ((differentiableOn_pow b).mul hG) (by simp [zero_pow hb0.ne']) ?_
        refine hint.bdd_mul (c := 1) (by fun_prop) ?_
        refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
        rw [norm_pow, norm_discPt]
        exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hx).le
    · obtain rfl : b = 0 := hb
      simpa using horth a
  have hF0 : F = 0 := by
    have : HasSum (fun μ : GTPAll 0 =>
        (inner ℂ (gtBallL2 0 μ) F / (‖gtBallL2 0 μ‖ ^ 2 : ℂ)) • gtBallL2 0 μ) 0 := by
      simp only [hinner, zero_div, zero_smul]
      exact hasSum_zero
    exact hsum.unique this
  filter_upwards [hL2.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict (ball (0 : 𝔼₂) 1))]
    with x h1 h2
  rw [← h1, ← hF, hF0, h2]

end CliffordAnalysis

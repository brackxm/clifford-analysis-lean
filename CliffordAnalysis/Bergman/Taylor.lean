/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.TraceBound

/-!
# The Taylor series converges in the Bergman norm

[BDS82, 29.7.2, p. 232]: for `g` monogenic in the open unit ball and square integrable there, the
Taylor series of `g` at the origin converges to `g` in `L²(B(0,1))`. With `Sₙ` the partial sums,
`g − Sₙ` has the trace components `ρᵏ (Qₖ/k!)|_S` for `k ≥ N` only, so
`∫_{B(0,1)} |g − Sₙ|² = ∑_{k ≥ N} ‖(Qₖ/k!)|_S‖²/(2k + n)`
(`integrableOn_euclideanBall_iff_summable_of_tendsto_trace`), the tail of a convergent series.

## Main results

* `sum_range_ite_lt` — a sum over `range M` of terms vanishing from `N` on, `N ≤ M`.
* `tendsto_setIntegral_euclideanBall_sub_taylor` — **the Taylor series converges in `L²(B(0,1))`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- A sum over `range M` of the terms below `N` is the sum over `range N`, when `N ≤ M`. -/
theorem sum_range_ite_lt {M' : Type*} [AddCommMonoid M'] (f : ℕ → M') {N M : ℕ} (hNM : N ≤ M) :
    ∑ k ∈ Finset.range M, (if k < N then f k else 0) = ∑ k ∈ Finset.range N, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **The Taylor series converges in the Bergman norm** [BDS82, 29.7.2, p. 232], `n ≥ 2`: for `g` `C²`
and monogenic on an open `Ω ⊇ B(0, 1)` with `[ḡ g]₀` integrable on the ball and `Qₖ ∈ M_k` realizing
its Taylor terms at `0`, the partial sums `Sₙ = ∑_{k<N} Qₖ/k!` satisfy
`∫_{B(0,1)} [(g − Sₙ)‾ (g − Sₙ)]₀ dx → 0`. -/
theorem tendsto_setIntegral_euclideanBall_sub_taylor (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k)
    (hint : IntegrableOn (fun x => cliffordScalarCoord n (cliffordConj (g x) * g x))
      (euclideanBall 0 1)) :
    Tendsto (fun N : ℕ => ∫ x in euclideanBall 0 1, cliffordScalarCoord n
        (cliffordConj (g x - cliffordPolynomialRealize n
          (∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k) x) *
          (g x - cliffordPolynomialRealize n
            (∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k) x)))
      atTop (𝓝 0) := by
  set a : ℕ → CliffordSphereL2 n := fun k => sphereRestrictL2 n (((k.factorial : ℝ))⁻¹ • Q k)
  have haM : ∀ k, a k ∈ sphericalDiracPiece n (.inl k) := fun k =>
    ⟨_, Submodule.smul_mem _ _ (hQ k), rfl⟩
  set c : ℕ → ℝ := fun k => ‖a k‖ ^ 2 / (2 * k + n)
  have hc0 : ∀ k, 0 ≤ c k := fun k => by positivity
  have hsum : Summable c := by
    have h := (integrableOn_euclideanBall_iff_summable hn hΩ hg hD hB hQ hQT).1.1 hint
    refine h.congr fun k => ?_
    simp only [c, a, map_smul]
  -- the partial sums, at every radius
  set P : ℕ → ℝ → CliffordPolynomial n := fun N ρ =>
    ∑ k ∈ Finset.range N, (((k.factorial : ℝ))⁻¹ * ρ ^ k) • Q k
  have hPρ : ∀ N (ρ : ℝ) (y : 𝔼),
      cliffordPolynomialRealize n (P N 1) (euclideanSpaceEquiv n (ρ • y)) =
        cliffordPolynomialRealize n (P N ρ) (euclideanSpaceEquiv n y) := fun N ρ y => by
    simp only [P, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, one_pow, mul_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).1, smul_smul, mul_comm]
  have hP1 : ∀ N, P N 1 = ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k := fun N => by
    simp only [P, one_pow, mul_one]
  have hPL2 : ∀ N ρ, sphereRestrictL2 n (P N ρ) = ∑ k ∈ Finset.range N, ρ ^ k • a k :=
    fun N ρ => by
      simp only [P, a, map_sum, map_smul, smul_smul, mul_comm]
  -- for each `N`, the integral is the tail of the series
  have hN : ∀ N : ℕ, HasSum (fun k => if k < N then 0 else c k)
      (∫ x in euclideanBall 0 1, cliffordScalarCoord n
        (cliffordConj (g x - cliffordPolynomialRealize n (P N 1) x) *
          (g x - cliffordPolynomialRealize n (P N 1) x))) := fun N => by
    set G : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x =>
      g x - cliffordPolynomialRealize n (P N 1) x with hGdef
    have hGc : ContinuousOn (cliffordCoordinates G) Ω := by
      have hS : Continuous (cliffordCoordinates (cliffordPolynomialRealize n (P N 1))) :=
        (cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth _)).continuous
      refine (hg.continuousOn.sub hS.continuousOn).congr fun x _ => ?_
      simp [G, cliffordCoordinates_apply]
    set A : ℕ → CliffordSphereL2 n := fun k => if k < N then 0 else a k
    have hA : ∀ k, A k ∈ sphericalDiracPiece n (.inl k) := fun k => by
      simp only [A]
      split_ifs
      · exact Submodule.zero_mem _
      · exact haM k
    have hser : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ F : C(unitSphere n, EuclideanCliffordCoordinates n),
        (∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 G (ρ • (ω : 𝔼))) →
          Tendsto (fun M => ∑ k ∈ Finset.range M, ρ ^ k • A k) atTop
            (𝓝 (sphereContinuousL2 n F)) := fun ρ hρ0 hρ1 F hF => by
      set Fg : C(unitSphere n, EuclideanCliffordCoordinates n) :=
        F + sphereRestrictCoord n (P N ρ)
      have hFg : ∀ ω : unitSphere n, Fg ω = cliffordCoordinatesL2 g (ρ • (ω : 𝔼)) := fun ω => by
        simp only [Fg, ContinuousMap.add_apply, hF, sphereRestrictCoord_apply,
          sphereCoordinates_apply, sphereRestrict_apply, cliffordCoordinatesL2,
          cliffordCoordinates_apply, G, map_sub, hPρ]
        abel
      have hT := (tendsto_sphereRestrictL2_sum_cliffordTaylorTerm hn hΩ hg hD hB hρ0.le hρ1 Fg hFg
        hQ hQT).sub_const (sphereRestrictL2 n (P N ρ))
      have hFgL2 : sphereContinuousL2 n Fg - sphereRestrictL2 n (P N ρ) =
          sphereContinuousL2 n F := by
        simp only [Fg, map_add, sphereRestrictL2, LinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.coe_coe, add_sub_cancel_right]
      rw [hFgL2] at hT
      refine hT.congr' ?_
      filter_upwards [eventually_ge_atTop N] with M hM
      rw [hPL2, hPL2, ← sum_range_ite_lt (fun k => ρ ^ k • a k) hM, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [A]
      split_ifs <;> simp
    have hkey := integrableOn_euclideanBall_iff_summable_of_tendsto_trace hn hGc hB hA hser
    have hsA : Summable fun k : ℕ => ‖A k‖ ^ 2 / (2 * k + n) := by
      refine hsum.of_nonneg_of_le (fun k => by positivity) fun k => ?_
      simp only [A, c]
      split_ifs
      · rw [norm_zero, zero_pow two_ne_zero, zero_div]
        positivity
      · exact le_rfl
    refine (hkey.2 (hkey.1.2 hsA)).congr_fun fun k => ?_
    simp only [A, c]
    split_ifs <;> simp
  -- the tails tend to `0`
  simp only [← hP1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_sum_nat_add c)
    (fun N => (hN N).nonneg fun k => by split_ifs <;> simp [hc0]) fun N => ?_
  refine le_of_eq ?_
  rw [← (hN N).tsum_eq, ← ((hN N).summable.sum_add_tsum_nat_add N)]
  have h0 : ∑ k ∈ Finset.range N, (if k < N then (0 : ℝ) else c k) = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [Finset.mem_range.1 hk]
  rw [h0, zero_add]
  refine tsum_congr fun k => ?_
  simp

end CliffordAnalysis

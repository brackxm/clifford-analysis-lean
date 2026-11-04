/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.Cauchy

/-!
# Bounded traces of monogenic functions in the ball converge

[BDS82, 29.6.2, p. 229]: for `g` monogenic in the open unit ball with
`lim_{r→1⁻} ∫_{S^{n−1}} |g(rω)|² dσ(ω) < ∞` (the space `ML²`, 29.6.1, p. 228), the traces
`g_r = g(r ·)` converge in `L²(S^{n−1}; Cl_{0,n})` as `r → 1⁻`. Here: they converge iff
`sup_{0<r<1} ‖g_r‖ < ∞`; the limit lies in `M²` (`mem_hardyL2_of_tendsto`).

## The argument

With the Taylor series `g = ∑ₖ Qₖ/k!`, `Qₖ ∈ M_k`, the trace `g_r` has components `rᵏ aₖ` in the
decomposition `L² = ⨁ₖ (M_k ⊕ ω M_k)`, `aₖ = (Qₖ/k!)|_S`, and none in the `ω M_k`
(`tendsto_sphereRestrictL2_sum_cliffordTaylorTerm`). So `‖g_r‖² = ∑ₖ r^{2k} ‖aₖ‖²`, increasing in
`r`. A bound `C` gives `∑ₖ ‖aₖ‖² ≤ C²`, so `f = ∑ₖ aₖ` converges and
`‖g_r − f‖² = ∑ₖ (1 − rᵏ)² ‖aₖ‖² → 0` by dominated convergence; conversely, convergent traces are
bounded near `1`, hence everywhere by monotonicity.

## Main results

* `starProjection_sphericalDiracPiece_of_tendsto` — the components of a limit of sums of spherical
  monogenics.
* `hasSum_norm_sq_of_starProjection_sphericalDiracPiece` — Parseval for such a limit.
* `exists_tendsto_sphereContinuousL2_iff_bounded` — **the traces converge iff they are bounded**.
* `exists_tendsto_cauchyKernel_of_bounded` — the Cauchy formula through the limit [BDS82, (29.7)],
  `n ≥ 3`.
* `exists_tendsto_sphereContinuousL2_iff_bounded_outer`, `exists_tendsto_cauchyKernel_of_bounded_outer`
  — the same outside the ball for `g` vanishing at infinity, `r → 1⁺`, `n ≥ 3`.
* `hasSum_setIntegral_euclideanBall_of_tendsto_trace`, `integrableOn_euclideanBall_iff_summable_of_tendsto_trace`
  — the ball integrals through the components of the traces, for any continuous `g`.
* `hasSum_setIntegral_euclideanBall_cliffordScalarCoord` — `∫_{B(0,1)} |g|² = ∑ₖ ‖P(k) g|_S‖²/(2k + n)`
  [BDS82, (29.8)], through `hasSum_setIntegral_euclideanBall_cliffordTaylorTerm` on every ball, and
  its polarization `hasSum_setIntegral_euclideanBall_cliffordScalarCoord_mul`.
* `integrableOn_euclideanBall_iff_summable` — for `g` monogenic in the open unit ball, `|g|²` is
  integrable iff that series converges [BDS82, (29.9)].
* `integrableOn_euclideanBall_of_tendsto` — a monogenic function with `L²` boundary values `f` is
  square integrable on the ball, `∫ |g|² = ∑ₖ ‖P(k) f‖²/(2k + n) ≤ ‖f‖²/n` [BDS82, (29.9)].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The components of a limit of sums of spherical monogenics**: if `bₖ ∈ M_k` and the partial
sums `∑_{k<N} bₖ` converge to `v`, the projection of `v` onto `M_k` is `bₖ` and onto `ω M_k` is `0`. -/
theorem starProjection_sphericalDiracPiece_of_tendsto {b : ℕ → CliffordSphereL2 n}
    (hb : ∀ k, b k ∈ sphericalDiracPiece n (.inl k)) {v : CliffordSphereL2 n}
    (hv : Tendsto (fun N => ∑ k ∈ Finset.range N, b k) atTop (𝓝 v)) (i : ℕ ⊕ ℕ) :
    (sphericalDiracPiece n i).starProjection v = Sum.elim b 0 i := by
  have hO := (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily
  have hP : ∀ k, (sphericalDiracPiece n i).starProjection (b k) =
      if i = .inl k then b k else 0 := fun k => by
    split_ifs with hik
    · subst hik
      exact Submodule.starProjection_eq_self_iff.2 (hb k)
    · exact (Submodule.starProjection_apply_eq_zero_iff _).2
        (hO.isOrtho (Ne.symm hik) (hb k))
  have hL := (((sphericalDiracPiece n i).starProjection).continuous.tendsto v).comp hv
  refine tendsto_nhds_unique hL (tendsto_const_nhds.congr' ?_)
  cases i with
  | inl j =>
    filter_upwards [eventually_gt_atTop j] with N hN
    simp only [Function.comp_apply, map_sum, hP, Sum.inl.injEq, Finset.sum_ite_eq,
      Finset.mem_range, hN, ite_true, Sum.elim_inl]
  | inr j =>
    refine Eventually.of_forall fun N => ?_
    simp only [Function.comp_apply, map_sum, hP, reduceCtorEq, ite_false, Finset.sum_const_zero,
      Sum.elim_inr, Pi.zero_apply]

/-- **Parseval for a vector with components only in the `M_k`**: if the projection of `v` onto `M_k`
is `bₖ` and onto `ω M_k` is `0`, then `‖v‖² = ∑ₖ ‖bₖ‖²`. -/
theorem hasSum_norm_sq_of_starProjection_sphericalDiracPiece {b : ℕ → CliffordSphereL2 n}
    {v : CliffordSphereL2 n} (hv : ∀ i, (sphericalDiracPiece n i).starProjection v = Sum.elim b 0 i) :
    HasSum (fun k => ‖b k‖ ^ 2) (‖v‖ ^ 2) := by
  have h := hasSum_norm_sq_starProjection_of_isHilbertSum (sphericalDiracPiece_isHilbertSum (n := n)) v
  simp only [hv] at h
  have hz : ∀ i, i ∉ Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) → ‖Sum.elim b 0 i‖ ^ 2 = 0 := fun i hi => by
    cases i with
    | inl j => exact absurd ⟨j, rfl⟩ hi
    | inr j => simp
  simpa [Function.comp_def] using (Sum.inl_injective.hasSum_iff hz).2 h

/-- **Bounded traces of a monogenic function in the ball converge** [BDS82, 29.6.2, p. 229],
`n ≥ 2`: for `g` `C²` and monogenic on an open `Ω ⊇ B(0, 1)`, the traces `ω ↦ g(rω)` converge in
`L²(S^{n−1}; Cl_{0,n})` as `r → 1⁻` iff their norms are bounded for `0 < r < 1`; the norms increase
with `r`, so the bound is BDS82's `lim_{r→1⁻} ‖g_r‖ < ∞`. The limit lies in `M²`
(`mem_hardyL2_of_tendsto`). -/
theorem exists_tendsto_sphereContinuousL2_iff_bounded (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) :
    (∃ f, Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f)) ↔
      ∃ C, ∀ r, 0 < r → r < 1 → ‖sphereContinuousL2 n (F r)‖ ≤ C := by
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ Ω := hB (mem_ball_self one_pos)
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn hΩ hg hD h0 k
  -- the components
  obtain ⟨a, ha⟩ : ∃ a : ℕ → CliffordSphereL2 n,
      a = fun k => ((k.factorial : ℝ))⁻¹ • sphereRestrictL2 n (Q k) := ⟨_, rfl⟩
  have haM : ∀ k, a k ∈ sphericalDiracPiece n (.inl k) := fun k => by
    rw [ha]
    exact Submodule.smul_mem _ _ ⟨Q k, hQ k, rfl⟩
  have hFr : ∀ r, 0 < r → r < 1 → ∀ i, (sphericalDiracPiece n i).starProjection
      (sphereContinuousL2 n (F r)) = Sum.elim (fun k => r ^ k • a k) 0 i := fun r hr0 hr1 => by
    refine starProjection_sphericalDiracPiece_of_tendsto
      (fun k => Submodule.smul_mem _ _ (haM k)) ?_
    refine (tendsto_sphereRestrictL2_sum_cliffordTaylorTerm hn hΩ hg hD hB hr0.le hr1 (F r)
      (hF r hr0 hr1) hQ hQT).congr fun N => ?_
    simp only [ha, map_sum, map_smul, smul_smul, mul_comm]
  have hnorm : ∀ r, 0 < r → r < 1 → HasSum (fun k => (r ^ k) ^ 2 * ‖a k‖ ^ 2)
      (‖sphereContinuousL2 n (F r)‖ ^ 2) := fun r hr0 hr1 => by
    have h := hasSum_norm_sq_of_starProjection_sphericalDiracPiece (hFr r hr0 hr1)
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using h
  -- the norms increase with `r`
  have hmono : ∀ r s, 0 < r → r ≤ s → s < 1 →
      ‖sphereContinuousL2 n (F r)‖ ≤ ‖sphereContinuousL2 n (F s)‖ := fun r s hr hrs hs => by
    refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
    refine hasSum_le (fun k => ?_) (hnorm r hr (hrs.trans_lt hs)) (hnorm s (hr.trans_le hrs) hs)
    gcongr
  constructor
  · rintro ⟨f, hlim⟩
    refine ⟨‖f‖ + 1, fun r hr0 hr1 => ?_⟩
    obtain ⟨t, ht, ht1⟩ := ((hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖f‖))).and
      (Ioo_mem_nhdsLT hr1 : Set.Ioo r 1 ∈ 𝓝[<] (1 : ℝ))).exists
    exact (hmono r t hr0 ht1.1.le ht1.2).trans ht.le
  · rintro ⟨C, hC⟩
    -- `∑ₖ ‖aₖ‖² ≤ C²`
    have hC0 : ∀ r, 0 < r → r < 1 → ‖sphereContinuousL2 n (F r)‖ ^ 2 ≤ C ^ 2 := fun r hr0 hr1 =>
      pow_le_pow_left₀ (norm_nonneg _) (hC r hr0 hr1) 2
    have hsum : Summable fun k => ‖a k‖ ^ 2 := by
      refine summable_of_sum_range_le (c := C ^ 2) (fun k => by positivity) fun N => ?_
      have hT : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range N, (r ^ k) ^ 2 * ‖a k‖ ^ 2) (𝓝[<] 1)
          (𝓝 (∑ k ∈ Finset.range N, (1 ^ k) ^ 2 * ‖a k‖ ^ 2)) :=
        (tendsto_finsetSum _ fun k _ => (((continuous_pow k).tendsto 1).pow 2).mul_const _)
          |>.mono_left nhdsWithin_le_nhds
      simp only [one_pow, one_mul] at hT
      refine le_of_tendsto hT ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      exact (sum_le_hasSum _ (fun k _ => by positivity) (hnorm r hr.1 hr.2)).trans
        (hC0 r hr.1 hr.2)
    -- the limit
    have hO := (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily.comp
      Sum.inl_injective
    have hsa : Summable a := by
      have h := (hO.summable_iff_norm_sq_summable fun k => (⟨a k, haM k⟩ :
        sphericalDiracPiece n (.inl k))).2 hsum
      simpa using h
    refine ⟨∑' k, a k, ?_⟩
    have hf := starProjection_sphericalDiracPiece_of_tendsto haM hsa.hasSum.tendsto_sum_nat
    have hdiff : ∀ r, 0 < r → r < 1 → HasSum (fun k => (r ^ k - 1) ^ 2 * ‖a k‖ ^ 2)
        (‖sphereContinuousL2 n (F r) - ∑' k, a k‖ ^ 2) := fun r hr0 hr1 => by
      have h := hasSum_norm_sq_of_starProjection_sphericalDiracPiece
        (b := fun k => (r ^ k - 1) • a k) (v := sphereContinuousL2 n (F r) - ∑' k, a k)
        fun i => by
          rw [map_sub, hFr r hr0 hr1, hf]
          cases i with
          | inl j => simp [sub_smul]
          | inr j => simp
      simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun r => ‖sphereContinuousL2 n (F r) - ∑' k, a k‖ ^ 2) (𝓝[<] 1)
        (𝓝 0) := by
      have hfin := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
        (f := fun r k => ((r ^ k - 1) ^ 2 * ‖a k‖ ^ 2 : ℝ)) (g := fun _ => (0 : ℝ))
        (bound := fun k => ‖a k‖ ^ 2) hsum ?_ ?_
      · rw [tsum_zero] at hfin
        refine hfin.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
        exact (hdiff r hr.1 hr.2).tsum_eq
      · intro k
        have h : Tendsto (fun r : ℝ => (r ^ k - 1) ^ 2 * ‖a k‖ ^ 2) (𝓝[<] 1)
            (𝓝 ((1 ^ k - 1) ^ 2 * ‖a k‖ ^ 2)) :=
          ((((continuous_pow k).tendsto 1).sub tendsto_const_nhds).pow 2).mul_const _
            |>.mono_left nhdsWithin_le_nhds
        simpa using h
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr k
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_of_le_one_left (by positivity) ?_
        have h1 : r ^ k ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
        have h2 : 0 ≤ r ^ k := pow_nonneg hr.1.le k
        nlinarith
    have h := (hsq.sqrt).congr' (Eventually.of_forall fun r => Real.sqrt_sq (norm_nonneg _))
    simpa using h

/-- **The Cauchy formula through the boundary values of bounded traces** [BDS82, 29.6.3 (2), (29.7),
p. 230], `n ≥ 3`: for `g` `C²` and monogenic on an open `Ω ⊇ B(0, 1)` with traces bounded in `L²`, the
traces converge to some `f` (`exists_tendsto_sphereContinuousL2_iff_bounded`) and
`g(rω) = ∫ (1 + r ω η) f(η) / (σ(S^{n−1}) |rω − η|ⁿ) dσ(η)` for `ω ∈ S^{n−1}` and `|r| < 1`, in
coordinates (`cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel`). -/
theorem exists_tendsto_cauchyKernel_of_bounded (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {C : ℝ} (hC : ∀ r, 0 < r → r < 1 → ‖sphereContinuousL2 n (F r)‖ ≤ C) :
    ∃ f : CliffordSphereL2 n, f ∈ hardyL2 n ∧
      Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f) ∧
      ∀ (ω : unitSphere n) {r : ℝ}, |r| < 1 →
        cliffordCoordinatesL2 g (r • (ω : 𝔼)) = euclideanCliffordCoordinateEquiv n
          (sphereIntegral fun η : unitSphere n =>
            (((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
              (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
                CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
              sphereL2Clifford f η) := by
  obtain ⟨f, hlim⟩ := (exists_tendsto_sphereContinuousL2_iff_bounded (by omega) hΩ hg hD hB F hF).2
    ⟨C, hC⟩
  exact ⟨f, mem_hardyL2_of_tendsto (by omega) hΩ hg hD hB F hF hlim, hlim,
    fun ω _ hr => cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel hn hΩ hg hD hB F hF hlim ω hr⟩

/-! ## Outside the ball -/

/-- **The components of a limit of sums of position images `ω M_k`**: if `bₖ ∈ ω M_k` and the partial
sums `∑_{k<N} bₖ` converge to `v`, the projection of `v` onto `ω M_k` is `bₖ` and onto `M_k` is `0`. -/
theorem starProjection_sphericalDiracPiece_of_tendsto_inr {b : ℕ → CliffordSphereL2 n}
    (hb : ∀ k, b k ∈ sphericalDiracPiece n (.inr k)) {v : CliffordSphereL2 n}
    (hv : Tendsto (fun N => ∑ k ∈ Finset.range N, b k) atTop (𝓝 v)) (i : ℕ ⊕ ℕ) :
    (sphericalDiracPiece n i).starProjection v = Sum.elim (0 : ℕ → CliffordSphereL2 n) b i := by
  have hO := (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily
  have hP : ∀ k, (sphericalDiracPiece n i).starProjection (b k) =
      if i = .inr k then b k else 0 := fun k => by
    split_ifs with hik
    · subst hik
      exact Submodule.starProjection_eq_self_iff.2 (hb k)
    · exact (Submodule.starProjection_apply_eq_zero_iff _).2
        (hO.isOrtho (Ne.symm hik) (hb k))
  have hL := (((sphericalDiracPiece n i).starProjection).continuous.tendsto v).comp hv
  refine tendsto_nhds_unique hL (tendsto_const_nhds.congr' ?_)
  cases i with
  | inl j =>
    refine Eventually.of_forall fun N => ?_
    simp only [Function.comp_apply, map_sum, hP, reduceCtorEq, ite_false, Finset.sum_const_zero,
      Sum.elim_inl, Pi.zero_apply]
  | inr j =>
    filter_upwards [eventually_gt_atTop j] with N hN
    simp only [Function.comp_apply, map_sum, hP, Sum.inr.injEq, Finset.sum_ite_eq,
      Finset.mem_range, hN, ite_true, Sum.elim_inr]

/-- **Parseval for a vector with components only in the `ω M_k`**: if the projection of `v` onto
`ω M_k` is `bₖ` and onto `M_k` is `0`, then `‖v‖² = ∑ₖ ‖bₖ‖²`. -/
theorem hasSum_norm_sq_of_starProjection_sphericalDiracPiece_inr {b : ℕ → CliffordSphereL2 n}
    {v : CliffordSphereL2 n} (hv : ∀ i, (sphericalDiracPiece n i).starProjection v = Sum.elim (0 : ℕ → CliffordSphereL2 n) b i) :
    HasSum (fun k => ‖b k‖ ^ 2) (‖v‖ ^ 2) := by
  have h := hasSum_norm_sq_starProjection_of_isHilbertSum (sphericalDiracPiece_isHilbertSum (n := n)) v
  simp only [hv] at h
  have hz : ∀ i, i ∉ Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) → ‖Sum.elim (0 : ℕ → CliffordSphereL2 n) b i‖ ^ 2 = 0 := fun i hi => by
    cases i with
    | inl j => simp
    | inr j => exact absurd ⟨j, rfl⟩ hi
  simpa [Function.comp_def] using (Sum.inr_injective.hasSum_iff hz).2 h

/-- **Bounded traces of a monogenic function outside the ball converge**, `n ≥ 3`: the outer
counterpart of `exists_tendsto_sphereContinuousL2_iff_bounded`, not stated in [BDS82]. For `g` `C²`
and monogenic on `|y| > ρ`, `ρ ≤ 1`, vanishing at infinity, the traces `ω ↦ g(rω)` converge in
`L²(S^{n−1}; Cl_{0,n})` as `r → 1⁺` iff their norms are bounded for `r > 1`. With the Laurent series
`g = ∑ⱼ x |x|^{−n−2j} Bⱼ`, `‖g(r ·)‖² = ∑ⱼ r^{−2(n−1+j)} ‖(x Bⱼ)|_S‖²`, decreasing in `r`. The limit
lies in `M_{0,2}` (`mem_hardyOuterL2_of_tendsto`). -/
theorem exists_tendsto_sphereContinuousL2_iff_bounded_outer (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlimg : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0))
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) :
    (∃ f, Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f)) ↔
      ∃ C, ∀ r, 1 < r → ‖sphereContinuousL2 n (F r)‖ ≤ C := by
  obtain ⟨B, hB, hsum, hbd⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlimg
  -- the components
  obtain ⟨b, hb⟩ : ∃ b : ℕ → CliffordSphereL2 n,
      b = fun k => sphereRestrictL2 n (polynomialPosition (B k)) := ⟨_, rfl⟩
  have hbM : ∀ k, b k ∈ sphericalDiracPiece n (.inr k) := fun k => by
    rw [hb]
    exact ⟨polynomialPosition (B k), ⟨B k, hB k, rfl⟩, rfl⟩
  have hFr : ∀ r, 1 < r → ∀ i, (sphericalDiracPiece n i).starProjection
      (sphereContinuousL2 n (F r)) = Sum.elim (0 : ℕ → CliffordSphereL2 n) (fun k => (r ^ (n - 1 + k))⁻¹ • b k) i :=
    fun r hr => by
      refine starProjection_sphericalDiracPiece_of_tendsto_inr
        (fun k => Submodule.smul_mem _ _ (hbM k)) ?_
      refine (tendsto_sphereRestrictL2_sum_outerMonogenic hρ hB hsum hbd (by omega)
        (hρ1.trans_lt hr) (F r) (hF r hr)).congr fun N => ?_
      simp only [hb, map_sum, map_smul]
  have hnorm : ∀ r, 1 < r → HasSum (fun k => ((r ^ (n - 1 + k))⁻¹) ^ 2 * ‖b k‖ ^ 2)
      (‖sphereContinuousL2 n (F r)‖ ^ 2) := fun r hr => by
    have h := hasSum_norm_sq_of_starProjection_sphericalDiracPiece_inr (hFr r hr)
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using h
  -- the norms decrease with `r`
  have hmono : ∀ r s, 1 < r → r ≤ s →
      ‖sphereContinuousL2 n (F s)‖ ≤ ‖sphereContinuousL2 n (F r)‖ := fun r s hr hrs => by
    have hr0 : 0 < r := one_pos.trans hr
    have hs0 : 0 < s := hr0.trans_le hrs
    refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
    refine hasSum_le (fun k => ?_) (hnorm s (hr.trans_le hrs)) (hnorm r hr)
    gcongr
  have hc : ∀ r : ℝ, 1 < r → ∀ k, 0 < (r ^ (n - 1 + k))⁻¹ ∧ (r ^ (n - 1 + k))⁻¹ ≤ 1 :=
    fun r hr k => ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hr.le)⟩
  have hcl : ∀ k, Tendsto (fun r : ℝ => (r ^ (n - 1 + k))⁻¹) (𝓝[>] 1) (𝓝 1) := fun k => by
    have h := (((continuous_pow (n - 1 + k)).tendsto (1 : ℝ)).inv₀ (by simp)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using h
  constructor
  · rintro ⟨f, hlim⟩
    refine ⟨‖f‖ + 1, fun r hr => ?_⟩
    obtain ⟨t, ht, ht1⟩ := ((hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖f‖))).and
      (Ioo_mem_nhdsGT hr : Set.Ioo 1 r ∈ 𝓝[>] (1 : ℝ))).exists
    exact (hmono t r ht1.1 ht1.2.le).trans ht.le
  · rintro ⟨C, hC⟩
    -- `∑ₖ ‖bₖ‖² ≤ C²`
    have hsumb : Summable fun k => ‖b k‖ ^ 2 := by
      refine summable_of_sum_range_le (c := C ^ 2) (fun k => by positivity) fun N => ?_
      have hT : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range N, ((r ^ (n - 1 + k))⁻¹) ^ 2 * ‖b k‖ ^ 2)
          (𝓝[>] 1) (𝓝 (∑ k ∈ Finset.range N, 1 ^ 2 * ‖b k‖ ^ 2)) :=
        tendsto_finsetSum _ fun k _ => ((hcl k).pow 2).mul_const _
      simp only [one_pow, one_mul] at hT
      refine le_of_tendsto hT ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      exact (sum_le_hasSum _ (fun k _ => by positivity) (hnorm r hr)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hC r hr) 2)
    -- the limit
    have hO := (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily.comp
      Sum.inr_injective
    have hsb : Summable b := by
      have h := (hO.summable_iff_norm_sq_summable fun k => (⟨b k, hbM k⟩ :
        sphericalDiracPiece n (.inr k))).2 hsumb
      simpa using h
    refine ⟨∑' k, b k, ?_⟩
    have hf := starProjection_sphericalDiracPiece_of_tendsto_inr hbM hsb.hasSum.tendsto_sum_nat
    have hdiff : ∀ r, 1 < r → HasSum (fun k => ((r ^ (n - 1 + k))⁻¹ - 1) ^ 2 * ‖b k‖ ^ 2)
        (‖sphereContinuousL2 n (F r) - ∑' k, b k‖ ^ 2) := fun r hr => by
      have h := hasSum_norm_sq_of_starProjection_sphericalDiracPiece_inr
        (b := fun k => ((r ^ (n - 1 + k))⁻¹ - 1) • b k) (v := sphereContinuousL2 n (F r) - ∑' k, b k)
        fun i => by
          rw [map_sub, hFr r hr, hf]
          cases i with
          | inl j => simp
          | inr j => simp [sub_smul]
      simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun r => ‖sphereContinuousL2 n (F r) - ∑' k, b k‖ ^ 2) (𝓝[>] 1)
        (𝓝 0) := by
      have hfin := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (1 : ℝ))
        (f := fun r k => (((r ^ (n - 1 + k))⁻¹ - 1) ^ 2 * ‖b k‖ ^ 2 : ℝ)) (g := fun _ => (0 : ℝ))
        (bound := fun k => ‖b k‖ ^ 2) hsumb ?_ ?_
      · rw [tsum_zero] at hfin
        refine hfin.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
        exact (hdiff r hr).tsum_eq
      · intro k
        have h := (((hcl k).sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2).mul_const (‖b k‖ ^ 2)
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r) k
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_of_le_one_left (by positivity) ?_
        obtain ⟨h1, h2⟩ := hc r hr k
        nlinarith
    have h := (hsq.sqrt).congr' (Eventually.of_forall fun r => Real.sqrt_sq (norm_nonneg _))
    simpa using h

/-- **The Cauchy formula outside the ball through the boundary values of bounded traces**, `n ≥ 3`:
the outer counterpart of `exists_tendsto_cauchyKernel_of_bounded`. For `g` `C²` and monogenic on
`|y| > ρ`, `ρ ≤ 1`, vanishing at infinity, with traces bounded in `L²` for `r > 1`, the traces
converge to some `f ∈ M_{0,2}` and `g(ω/s) = −∫ (1 + ω η/s) f(η) / (σ(S^{n−1}) |ω/s − η|ⁿ) dσ(η)` for
`0 < s < 1` (`cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer`). -/
theorem exists_tendsto_cauchyKernel_of_bounded_outer (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlimg : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0))
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {C : ℝ} (hC : ∀ r, 1 < r → ‖sphereContinuousL2 n (F r)‖ ≤ C) :
    ∃ f : CliffordSphereL2 n, f ∈ hardyOuterL2 n ∧
      Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f) ∧
      ∀ (ω : unitSphere n) {s : ℝ}, 0 < s → s < 1 →
        cliffordCoordinatesL2 g (s⁻¹ • (ω : 𝔼)) = -euclideanCliffordCoordinateEquiv n
          (sphereIntegral fun η : unitSphere n =>
            (((sphereMeasure n).real Set.univ * ‖s⁻¹ • (ω : 𝔼) - η‖ ^ n)⁻¹ •
              (1 + s⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
                CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
              sphereL2Clifford f η) := by
  obtain ⟨f, hlim⟩ := (exists_tendsto_sphereContinuousL2_iff_bounded_outer hn hρ hρ1 hg hD hlimg F
    hF).2 ⟨C, hC⟩
  exact ⟨f, mem_hardyOuterL2_of_tendsto hn hρ hρ1 hg hD hlimg F hF hlim, hlim,
    fun ω _ hs0 hs1 => cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer hn hρ hρ1 hg hD
      hlimg F hF hlim ω hs0 hs1⟩

/-! ## The norm on the ball -/

/-- The scalar part `[ḡ g]₀` of a `C⁰` Clifford-valued function is continuous. -/
theorem continuousOn_cliffordScalarCoord_cliffordConj_mul_self
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hg : ContinuousOn (cliffordCoordinates g) Ω) :
    ContinuousOn (fun x => cliffordScalarCoord n (cliffordConj (g x) * g x)) Ω := by
  have he : ∀ c : EuclideanCliffordCoordinates n,
      cliffordScalarCoord n (cliffordConj ((euclideanCliffordCoordinateEquiv n).symm c) *
        (euclideanCliffordCoordinateEquiv n).symm c) =
      ((cliffordScalarCoord n).comp (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)
        (cliffordMulCoord n (cliffordConjCoord n c) c) := fun c => by
    conv_rhs => rw [← (euclideanCliffordCoordinateEquiv n).apply_symm_apply c]
    rw [cliffordConjCoord_apply, cliffordMulCoord_apply]
    simp
  have h1 : Continuous fun c : EuclideanCliffordCoordinates n =>
      cliffordMulCoord n (cliffordConjCoord n c) c :=
    ((cliffordMulCoord n).continuous.comp (cliffordConjCoord n).continuous).clm_apply continuous_id
  have hΦ := ((LinearMap.continuous_of_finiteDimensional ((cliffordScalarCoord n).comp
    (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)).comp h1).congr fun c => (he c).symm
  refine (hΦ.comp_continuousOn hg).congr fun x _ => ?_
  simp [cliffordCoordinates_apply]


/-- The scalar part `[ḡ g]₀` is integrable on a ball whose closure lies where `g` is continuous. -/
theorem integrableOn_euclideanBall_cliffordScalarCoord
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hg : ContinuousOn (cliffordCoordinates g) Ω) {r : ℝ}
    (hK : ∀ y : 𝔼, ‖y‖ ≤ r → euclideanSpaceEquiv n y ∈ Ω) :
    IntegrableOn (fun x => cliffordScalarCoord n (cliffordConj (g x) * g x)) (euclideanBall 0 r) := by
  set e := euclideanSpaceEquiv n
  have hK' : e '' closedBall (0 : 𝔼) r ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact hK y (mem_closedBall_zero_iff.1 hy)
  refine (((continuousOn_cliffordScalarCoord_cliffordConj_mul_self hg).mono hK').integrableOn_compact
    ((isCompact_closedBall (0 : 𝔼) r).image e.continuous)).mono_set fun x hx => ?_
  refine ⟨e.symm x, ?_, by simp⟩
  rw [mem_closedBall, dist_zero_right, ← euclideanNorm_euclideanSpaceEquiv]
  simp only [e, ContinuousLinearEquiv.apply_symm_apply]
  exact le_of_lt (by simpa [euclideanBall] using hx)

/-- **The `L²` norm on a ball through the components of the traces**, `n ≥ 2`: for `g` continuous
on `Ω ⊇ B(0, R)` whose trace at every radius `0 < ρ < R` is `∑ₖ ρᵏ Aₖ` in `L²(S^{n−1})`, `Aₖ` in the
restricted `M_k`, and `0 < r < R`, `∫_{B(0,r)} [ḡ g]₀ dx = ∑ₖ r^{2k+n} ‖Aₖ‖² / (2k + n)`. In polar
coordinates the sphere of radius `ρ` contributes `ρ^{n−1} ‖g(ρ ·)‖² = ∑ₖ ρ^{2k+n−1} ‖Aₖ‖²`, integrated
termwise. -/
theorem hasSum_setIntegral_euclideanBall_of_tendsto_trace (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hg : ContinuousOn (cliffordCoordinates g) Ω) {R : ℝ}
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {r : ℝ} (hr0 : 0 < r) (hr : r < R)
    {A : ℕ → CliffordSphereL2 n} (hA : ∀ k, A k ∈ sphericalDiracPiece n (.inl k))
    (hser : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∀ G : C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ ω : unitSphere n, G ω = cliffordCoordinatesL2 g (ρ • (ω : 𝔼))) →
        Tendsto (fun N => ∑ k ∈ Finset.range N, ρ ^ k • A k) atTop (𝓝 (sphereContinuousL2 n G))) :
    HasSum (fun k : ℕ => r ^ (2 * k + n) * ‖A k‖ ^ 2 / (2 * k + n))
      (∫ x in euclideanBall 0 r, cliffordScalarCoord n (cliffordConj (g x) * g x)) := by
  have hn0 : 0 < n := by omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ → CliffordSphereL2 n, a = A := ⟨_, rfl⟩
  have haM : ∀ k, a k ∈ sphericalDiracPiece n (.inl k) := fun k => by
    rw [ha]
    exact hA k
  -- the components of every trace
  have hFr : ∀ ρ, 0 < ρ → ρ < R → ∀ G : C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ ω : unitSphere n, G ω = cliffordCoordinatesL2 g (ρ • (ω : 𝔼))) → ∀ i,
      (sphericalDiracPiece n i).starProjection (sphereContinuousL2 n G) =
        Sum.elim (fun k => ρ ^ k • a k) 0 i := fun ρ hρ0 hρR G hG => by
    refine starProjection_sphericalDiracPiece_of_tendsto
      (fun k => Submodule.smul_mem _ _ (haM k)) ?_
    rw [ha]
    exact hser ρ hρ0 hρR G hG
  -- the integrand
  obtain ⟨f, hfdef⟩ : ∃ f : EuclideanPoint n → ℝ,
      f = fun x => cliffordScalarCoord n (cliffordConj (g x) * g x) := ⟨_, rfl⟩
  rw [← hfdef]
  set e := euclideanSpaceEquiv n
  have hint : IntegrableOn f (euclideanBall 0 r) := by
    rw [hfdef]
    exact integrableOn_euclideanBall_cliffordScalarCoord hg fun y hy =>
      hB (closedBall_subset_ball hr (mem_closedBall_zero_iff.2 hy))
  -- the spheres
  have hnormρ : ∀ ρ, 0 < ρ → ρ < R → ∀ hc : Continuous (sphereCoordinates fun ω : unitSphere n =>
      g (e (ρ • (ω : 𝔼)))), HasSum (fun k => ‖ρ ^ k • a k‖ ^ 2)
        (sphereScalarInner (fun ω : unitSphere n => g (e (ρ • (ω : 𝔼))))
          (fun ω : unitSphere n => g (e (ρ • (ω : 𝔼))))) := fun ρ hρ hρR hc => by
    have hG := hFr ρ hρ hρR ⟨_, hc⟩ fun ω => by
      simp [cliffordCoordinatesL2, sphereCoordinates_apply, e]
    have hn2 := hasSum_norm_sq_of_starProjection_sphericalDiracPiece hG
    rwa [norm_sq_sphereContinuousL2 hc] at hn2
  have hcont : ∀ ρ, 0 < ρ → ρ < R →
      Continuous (sphereCoordinates fun ω : unitSphere n => g (e (ρ • (ω : 𝔼)))) := fun ρ hρ hρR =>
    hg.comp_continuous (e.continuous.comp (continuous_subtype_val.const_smul ρ))
      fun ω => hB (by
        rw [mem_ball_zero_iff, norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs,
          abs_of_pos hρ]
        exact hρR)
  have hsphere : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      ρ ^ (n - 1) • ∫ ω, f (0 + ρ • e ω) ∂sphereMeasure n =
        ∑' k, ρ ^ (2 * k + (n - 1)) * ‖a k‖ ^ 2 := fun ρ hρ => by
    have hn2 := hnormρ ρ hρ.1 (hρ.2.trans hr) (hcont ρ hρ.1 (hρ.2.trans hr))
    have hI : ∫ ω, f (0 + ρ • e ω) ∂sphereMeasure n =
        sphereScalarInner (fun ω : unitSphere n => g (e (ρ • (ω : 𝔼))))
          (fun ω : unitSphere n => g (e (ρ • (ω : 𝔼)))) := by
      rw [sphereScalarInner]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp [hfdef, map_smul]
    rw [hI, ← hn2.tsum_eq, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, ← pow_mul, ← pow_add]
    ring_nf
  rw [setIntegral_euclideanBall_of_integrableOn hn0 hint, setIntegral_congr_fun measurableSet_Ioo
    hsphere]
  -- termwise integration
  have hterm : ∀ k : ℕ, ∫ ρ in Set.Ioo (0 : ℝ) r, ρ ^ (2 * k + (n - 1)) * ‖a k‖ ^ 2 =
      r ^ (2 * k + n) * ‖a k‖ ^ 2 / (2 * k + n) := fun k => by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0.le,
      intervalIntegral.integral_mul_const, integral_pow,
      show 2 * k + (n - 1) + 1 = 2 * k + n by omega]
    have hc : ((2 * k + (n - 1) : ℕ) : ℝ) + 1 = 2 * k + n := by
      rw [show 2 * k + (n - 1) = 2 * k + n - 1 by omega, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hc, zero_pow (by omega), sub_zero]
    ring
  have hsumr := (hnormρ r hr0 hr (hcont r hr0 hr)).summable.mul_left (r ^ n)
  have hsumk : Summable fun k : ℕ => r ^ (2 * k + n) * ‖a k‖ ^ 2 / (2 * k + n) :=
    hsumr.of_nonneg_of_le (fun k => by positivity) fun k => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul, ← mul_assoc, ← pow_add,
        mul_comm 2 k, add_comm n]
      refine div_le_self (by positivity) ?_
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioo (0 : ℝ) r))
    (F := fun (k : ℕ) (ρ : ℝ) => ρ ^ (2 * k + (n - 1)) * ‖a k‖ ^ 2) (fun k => by
      have hc : Continuous fun ρ : ℝ => ρ ^ (2 * k + (n - 1)) * ‖a k‖ ^ 2 :=
        (continuous_pow _).mul continuous_const
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    (by
      refine hsumk.congr fun k => ?_
      rw [← hterm k]
      refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hρ.1.le _) (sq_nonneg _))])
  have h2 : HasSum (fun k : ℕ => r ^ (2 * k + n) * ‖a k‖ ^ 2 / (2 * k + n)) (∫ ρ in Set.Ioo (0 : ℝ) r,
      ∑' k, ρ ^ (2 * k + (n - 1)) * ‖a k‖ ^ 2) := by
    simpa only [hterm] using h
  rw [ha] at h2 ⊢
  exact h2


/-- **The `L²` norm on a ball through the Taylor series**, `n ≥ 2`: for `g` `C²` and monogenic on an
open `Ω ⊇ B(0, R)`, `Qₖ ∈ M_k` realizing its Taylor terms at `0`, and `0 < r < R`,
`∫_{B(0,r)} [ḡ g]₀ dx = ∑ₖ r^{2k+n} ‖(Qₖ/k!)|_S‖² / (2k + n)`: the traces are the restricted Taylor
series (`tendsto_sphereRestrictL2_sum_cliffordTaylorTerm`), and
`hasSum_setIntegral_euclideanBall_of_tendsto_trace`. -/
theorem hasSum_setIntegral_euclideanBall_cliffordTaylorTerm (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ}
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {r : ℝ} (hr0 : 0 < r) (hr : r < R)
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k) :
    HasSum (fun k : ℕ => r ^ (2 * k + n) *
        ‖((k.factorial : ℝ))⁻¹ • sphereRestrictL2 n (Q k)‖ ^ 2 / (2 * k + n))
      (∫ x in euclideanBall 0 r, cliffordScalarCoord n (cliffordConj (g x) * g x)) :=
  hasSum_setIntegral_euclideanBall_of_tendsto_trace hn hg.continuousOn hB hr0 hr
    (fun k => Submodule.smul_mem _ _ ⟨Q k, hQ k, rfl⟩) fun ρ hρ0 hρR G hG =>
      (tendsto_sphereRestrictL2_sum_cliffordTaylorTerm hn hΩ hg hD hB hρ0.le hρR G hG hQ hQT).congr
        fun N => by simp only [map_sum, map_smul, smul_smul, mul_comm]

/-- **The `L²` norm on the unit ball through the spherical monogenic components** [BDS82, (29.8),
p. 233], `n ≥ 2`: for `g` `C²` and monogenic on an open `Ω ⊇ B(0, R)`, `R > 1`,
`∫_{B(0,1)} [ḡ g]₀ dx = ∑ₖ ‖P(k) g|_S‖² / (2k + n)`
(`hasSum_setIntegral_euclideanBall_cliffordTaylorTerm` at `r = 1`). -/
theorem hasSum_setIntegral_euclideanBall_cliffordScalarCoord (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ} (hR : 1 < R)
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g ((1 : ℝ) • (ω : 𝔼))) :
    HasSum (fun k : ℕ => ‖sphericalMonogenicProjection n k (sphereContinuousL2 n F)‖ ^ 2 /
        (2 * k + n))
      (∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (g x) * g x)) := by
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ Ω := hB (mem_ball_self (zero_lt_one.trans hR))
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn hΩ hg hD h0 k
  have hP1 : ∀ k, sphericalMonogenicProjection n k (sphereContinuousL2 n F) =
      ((k.factorial : ℝ))⁻¹ • sphereRestrictL2 n (Q k) := fun k => by
    have h := starProjection_sphericalDiracPiece_of_tendsto
      (b := fun k => ((k.factorial : ℝ))⁻¹ • sphereRestrictL2 n (Q k))
      (fun k => Submodule.smul_mem _ _ ⟨Q k, hQ k, rfl⟩)
      ((tendsto_sphereRestrictL2_sum_cliffordTaylorTerm hn hΩ hg hD hB zero_le_one hR F hF hQ
        hQT).congr fun N => by simp only [one_pow, mul_one, map_sum, map_smul]) (.inl k)
    exact h
  have h := hasSum_setIntegral_euclideanBall_cliffordTaylorTerm hn hΩ hg hD hB one_pos hR hQ hQT
  simpa only [one_pow, one_mul, hP1] using h

/-- **Square integrability on the unit ball through the components of the traces**, `n ≥ 2`: for
`g` continuous on `Ω ⊇ B(0, 1)` whose trace at every radius `0 < ρ < 1` is `∑ₖ ρᵏ Aₖ`, `Aₖ` in the
restricted `M_k`, `[ḡ g]₀` is integrable on `B(0, 1)` iff `∑ₖ ‖Aₖ‖² / (2k + n) < ∞`, and then the
integral is that sum. The balls `B(0, r)`, `r → 1⁻`, exhaust `B(0, 1)`
(`hasSum_setIntegral_euclideanBall_of_tendsto_trace`, `MeasureTheory.AECover`). -/
theorem integrableOn_euclideanBall_iff_summable_of_tendsto_trace (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hg : ContinuousOn (cliffordCoordinates g) Ω) (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {A : ℕ → CliffordSphereL2 n} (hA : ∀ k, A k ∈ sphericalDiracPiece n (.inl k))
    (hser : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ G : C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ ω : unitSphere n, G ω = cliffordCoordinatesL2 g (ρ • (ω : 𝔼))) →
        Tendsto (fun N => ∑ k ∈ Finset.range N, ρ ^ k • A k) atTop (𝓝 (sphereContinuousL2 n G))) :
    (IntegrableOn (fun x => cliffordScalarCoord n (cliffordConj (g x) * g x)) (euclideanBall 0 1) ↔
      Summable fun k : ℕ => ‖A k‖ ^ 2 / (2 * k + n)) ∧
    (IntegrableOn (fun x => cliffordScalarCoord n (cliffordConj (g x) * g x)) (euclideanBall 0 1) →
      HasSum (fun k : ℕ => ‖A k‖ ^ 2 / (2 * k + n))
        (∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (g x) * g x))) := by
  obtain ⟨f, hfdef⟩ : ∃ f : EuclideanPoint n → ℝ,
      f = fun x => cliffordScalarCoord n (cliffordConj (g x) * g x) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ,
      c = fun k : ℕ => ‖A k‖ ^ 2 / (2 * k + n) :=
    ⟨_, rfl⟩
  rw [← hfdef, ← hcdef]
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    rw [hfdef]
    exact cliffordScalarCoord_cliffordConj_mul_self_nonneg _
  have hc0 : ∀ k, 0 ≤ c k := fun k => by rw [hcdef]; positivity
  -- the radii
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → ℝ, ρ = fun m : ℕ => 1 - 1 / ((m : ℝ) + 1 + 1) := ⟨_, rfl⟩
  have hρ : ∀ m, 0 < ρ m ∧ ρ m < 1 := fun m => by
    rw [hρdef]
    have h1 : (1 : ℝ) < (m : ℝ) + 1 + 1 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    constructor
    · rw [sub_pos, div_lt_one (by linarith)]; exact h1
    · have : 0 < 1 / ((m : ℝ) + 1 + 1) := by positivity
      linarith
  have hρlim : Tendsto ρ atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h2
    refine h2.congr fun m => ?_
    simp [hρdef]
  -- on each smaller ball
  have hball : ∀ m, HasSum (fun k => ρ m ^ (2 * k + n) * c k) (∫ x in euclideanBall 0 (ρ m), f x) :=
    fun m => by
      have h := hasSum_setIntegral_euclideanBall_of_tendsto_trace hn hg hB (hρ m).1 (hρ m).2 hA hser
      rw [← hfdef] at h
      refine h.congr_fun fun k => ?_
      rw [hcdef, mul_div_assoc]
  have hsub : ∀ m, euclideanBall (0 : EuclideanPoint n) (ρ m) ⊆ euclideanBall 0 1 :=
    fun m x hx => lt_trans hx (hρ m).2
  have hint : ∀ m, IntegrableOn f (euclideanBall 0 (ρ m)) := fun m => by
    rw [hfdef]
    exact integrableOn_euclideanBall_cliffordScalarCoord hg fun y hy =>
      hB (mem_ball_zero_iff.2 (hy.trans_lt (hρ m).2))
  -- the cover
  set μ := volume.restrict (euclideanBall (0 : EuclideanPoint n) 1)
  have hμ : ∀ m, μ.restrict (euclideanBall 0 (ρ m)) = volume.restrict (euclideanBall 0 (ρ m)) :=
    fun m => by
      rw [Measure.restrict_restrict (measurableSet_euclideanBall _ _), Set.inter_eq_left.2 (hsub m)]
  have hcover : AECover μ atTop fun m => euclideanBall (0 : EuclideanPoint n) (ρ m) := by
    refine ⟨(ae_restrict_iff' (measurableSet_euclideanBall _ _)).2
      (Eventually.of_forall fun x hx => ?_), fun m => measurableSet_euclideanBall _ _⟩
    exact hρlim.eventually (lt_mem_nhds hx)
  have hT : ∀ m, ∫ x in euclideanBall 0 (ρ m), f x ∂μ = ∫ x in euclideanBall 0 (ρ m), f x :=
    fun m => by rw [hμ]
  have hTle : ∀ N m, ∑ k ∈ Finset.range N, ρ m ^ (2 * k + n) * c k ≤
      ∫ x in euclideanBall 0 (ρ m), f x := fun N m =>
    sum_le_hasSum _ (fun k _ => mul_nonneg (pow_nonneg (hρ m).1.le _) (hc0 k)) (hball m)
  have hsumlim : ∀ N, Tendsto (fun m => ∑ k ∈ Finset.range N, ρ m ^ (2 * k + n) * c k) atTop
      (𝓝 (∑ k ∈ Finset.range N, c k)) := fun N => by
    have h := tendsto_finsetSum (Finset.range N) fun k _ =>
      ((hρlim.pow (2 * k + n)).mul_const (c k))
    simpa only [one_pow, one_mul] using h
  have hforward : IntegrableOn f (euclideanBall 0 1) → Summable c := fun hi => by
    have hlim := hcover.integral_tendsto_of_countably_generated hi
    simp only [hT] at hlim
    exact summable_of_sum_range_le (c := ∫ x in euclideanBall 0 1, f x) hc0 fun N =>
      le_of_tendsto_of_tendsto' (hsumlim N) hlim (hTle N)
  have hhas : Summable c → IntegrableOn f (euclideanBall 0 1) ∧
      HasSum c (∫ x in euclideanBall 0 1, f x) := fun hs => by
    have hlimT : Tendsto (fun m => ∫ x in euclideanBall 0 (ρ m), f x) atTop (𝓝 (∑' k, c k)) := by
      have hfin := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
        (f := fun m k => ρ m ^ (2 * k + n) * c k) (g := c) (bound := c) hs
        (fun k => by simpa using (hρlim.pow (2 * k + n)).mul_const (c k))
        (Eventually.of_forall fun m k => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hρ m).1.le _) (hc0 k))]
          exact mul_le_of_le_one_left (hc0 k) (pow_le_one₀ (hρ m).1.le (hρ m).2.le))
      exact hfin.congr fun m => (hball m).tsum_eq
    have hi : IntegrableOn f (euclideanBall 0 1) :=
      hcover.integrable_of_integral_tendsto_of_nonneg_ae (∑' k, c k)
        (fun m => by rw [IntegrableOn, hμ]; exact hint m)
        (Eventually.of_forall hf0) (by simpa only [hT] using hlimT)
    refine ⟨hi, ?_⟩
    have hlim := hcover.integral_tendsto_of_countably_generated hi
    simp only [hT] at hlim
    rw [tendsto_nhds_unique hlim hlimT]
    exact hs.hasSum
  exact ⟨⟨hforward, fun hs => (hhas hs).1⟩, fun hi => (hhas (hforward hi)).2⟩


/-- **Square integrability on the unit ball through the Taylor series** [BDS82, (29.9), p. 233],
`n ≥ 2`: for `g` `C²` and monogenic on an open `Ω ⊇ B(0, 1)` and `Qₖ ∈ M_k` realizing its Taylor
terms at `0`, `[ḡ g]₀` is integrable on `B(0, 1)` iff `∑ₖ ‖(Qₖ/k!)|_S‖² / (2k + n) < ∞`, and then the
integral is that sum (`integrableOn_euclideanBall_iff_summable_of_tendsto_trace`). -/
theorem integrableOn_euclideanBall_iff_summable (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k) :
    (IntegrableOn (fun x => cliffordScalarCoord n (cliffordConj (g x) * g x)) (euclideanBall 0 1) ↔
      Summable fun k : ℕ => ‖((k.factorial : ℝ))⁻¹ • sphereRestrictL2 n (Q k)‖ ^ 2 / (2 * k + n)) ∧
    (IntegrableOn (fun x => cliffordScalarCoord n (cliffordConj (g x) * g x)) (euclideanBall 0 1) →
      HasSum (fun k : ℕ => ‖((k.factorial : ℝ))⁻¹ • sphereRestrictL2 n (Q k)‖ ^ 2 / (2 * k + n))
        (∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (g x) * g x))) :=
  integrableOn_euclideanBall_iff_summable_of_tendsto_trace hn hg.continuousOn hB
    (fun k => Submodule.smul_mem _ _ ⟨Q k, hQ k, rfl⟩) fun ρ hρ0 hρR G hG =>
      (tendsto_sphereRestrictL2_sum_cliffordTaylorTerm hn hΩ hg hD hB hρ0.le hρR G hG hQ hQT).congr
        fun N => by simp only [map_sum, map_smul, smul_smul, mul_comm]

/-- **Monogenic functions with `L²` boundary values are square integrable on the ball** [BDS82,
(29.9), p. 233; the argument of 29.7.2], `n ≥ 2`: for `g` `C²` and monogenic on an open `Ω ⊇ B(0, 1)` whose traces converge
in `L²` to `f` as `r → 1⁻`, `[ḡ g]₀` is integrable on `B(0, 1)` with
`∫_{B(0,1)} [ḡ g]₀ dx = ∑ₖ ‖P(k) f‖² / (2k + n) ≤ ‖f‖² / n`: `P(k) f = (Qₖ/k!)|_S`
(`sphericalMonogenicProjection_eq_of_tendsto`), and Parseval bounds the series. -/
theorem integrableOn_euclideanBall_of_tendsto (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {f : CliffordSphereL2 n} (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f)) :
    IntegrableOn (fun x => cliffordScalarCoord n (cliffordConj (g x) * g x)) (euclideanBall 0 1) ∧
      HasSum (fun k : ℕ => ‖sphericalMonogenicProjection n k f‖ ^ 2 / (2 * k + n))
        (∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (g x) * g x)) ∧
      ∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (g x) * g x) ≤ ‖f‖ ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ Ω := hB (mem_ball_self one_pos)
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn hΩ hg hD h0 k
  have hP := sphericalMonogenicProjection_eq_of_tendsto hn hΩ hg hD hB F hF hlim hQ hQT
  have hc : (fun k : ℕ => ‖sphericalMonogenicProjection n k f‖ ^ 2 / (2 * k + n)) =
      fun k : ℕ => ‖((k.factorial : ℝ))⁻¹ • sphereRestrictL2 n (Q k)‖ ^ 2 / (2 * k + n) := by
    funext k
    rw [hP k, map_smul]
  have hPQ := hasSum_norm_sq_sphericalMonogenicProjection_add f
  have hle : ∀ k : ℕ, ‖sphericalMonogenicProjection n k f‖ ^ 2 / (2 * k + n) ≤
      (‖sphericalMonogenicProjection n k f‖ ^ 2 + ‖sphericalMonogenicPositionProjection n k f‖ ^ 2) /
        n := fun k =>
    div_le_div₀ (by positivity) (le_add_of_nonneg_right (by positivity)) hn0
      (le_add_of_nonneg_left (by positivity))
  have hs : Summable fun k : ℕ => ‖sphericalMonogenicProjection n k f‖ ^ 2 / (2 * k + n) :=
    (hPQ.div_const (n : ℝ)).summable.of_nonneg_of_le (fun k => by positivity) hle
  have key := integrableOn_euclideanBall_iff_summable hn hΩ hg hD hB hQ hQT
  rw [← hc] at key
  have hint := key.1.2 hs
  have hsum := key.2 hint
  exact ⟨hint, hsum, hasSum_le hle hsum (hPQ.div_const (n : ℝ))⟩

/-- **The `L²` inner product on the unit ball through the spherical monogenic components**
[BDS82, (29.8), p. 233], `n ≥ 2`: for `f`, `g` `C²` and monogenic on an open `Ω ⊇ B(0, R)`, `R > 1`,
`∫_{B(0,1)} [f̄ g]₀ dx = ∑ₖ ⟨P(k) f|_S, P(k) g|_S⟩ / (2k + n)`; polarization of
`hasSum_setIntegral_euclideanBall_cliffordScalarCoord`, applied to `f`, `g` and `f + g`. -/
theorem hasSum_setIntegral_euclideanBall_cliffordScalarCoord_mul (hn : 2 ≤ n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hDf : Set.EqOn (smoothDirac f) 0 Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hDg : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ} (hR : 1 < R)
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F G : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 f ((1 : ℝ) • (ω : 𝔼)))
    (hG : ∀ ω : unitSphere n, G ω = cliffordCoordinatesL2 g ((1 : ℝ) • (ω : 𝔼))) :
    HasSum (fun k : ℕ => inner ℝ (sphericalMonogenicProjection n k (sphereContinuousL2 n F))
        (sphericalMonogenicProjection n k (sphereContinuousL2 n G)) / (2 * k + n))
      (∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (f x) * g x)) := by
  -- the sum
  have hfg : CliffordContDiffOn 2 (fun x => f x + g x) Ω := by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_add]
    exact hf.add hg
  have hDfg : Set.EqOn (smoothDirac fun x => f x + g x) 0 Ω := fun x hx => by
    have hd : ∀ {u : EuclideanPoint n → EuclideanCliffordAlgebra n}, CliffordContDiffOn 2 u Ω →
        DifferentiableAt ℝ (cliffordCoordinates u) x := fun hu =>
      (hu.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)
    rw [smoothDirac_add_apply (hd hf) (hd hg), hDf hx, hDg hx, Pi.zero_apply, add_zero]
  have hFG : ∀ ω : unitSphere n, (F + G) ω =
      cliffordCoordinatesL2 (fun x => f x + g x) ((1 : ℝ) • (ω : 𝔼)) := fun ω => by
    rw [ContinuousMap.add_apply, hF, hG]
    simp only [cliffordCoordinatesL2, cliffordCoordinates_add, Pi.add_apply]
  have hS := hasSum_setIntegral_euclideanBall_cliffordScalarCoord hn hΩ hfg hDfg hR hB (F + G) hFG
  have h₁ := hasSum_setIntegral_euclideanBall_cliffordScalarCoord hn hΩ hf hDf hR hB F hF
  have h₂ := hasSum_setIntegral_euclideanBall_cliffordScalarCoord hn hΩ hg hDg hR hB G hG
  -- integrability
  have hK : ∀ y : 𝔼, ‖y‖ ≤ 1 → euclideanSpaceEquiv n y ∈ Ω := fun y hy =>
    hB (mem_ball_zero_iff.2 (hy.trans_lt hR))
  have iS := integrableOn_euclideanBall_cliffordScalarCoord hfg.continuousOn hK
  have i₁ := integrableOn_euclideanBall_cliffordScalarCoord hf.continuousOn hK
  have i₂ := integrableOn_euclideanBall_cliffordScalarCoord hg.continuousOn hK
  have hpt : ∀ x, cliffordScalarCoord n (cliffordConj (f x) * g x) =
      (cliffordScalarCoord n (cliffordConj (f x + g x) * (f x + g x)) -
        cliffordScalarCoord n (cliffordConj (f x) * f x) -
        cliffordScalarCoord n (cliffordConj (g x) * g x)) / 2 := fun x => by
    rw [map_add, add_mul, mul_add, mul_add, map_add, map_add, map_add,
      cliffordScalarCoord_cliffordConj_mul_comm (g x) (f x)]
    ring
  have hI : ∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (f x) * g x) =
      ((∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (f x + g x) * (f x + g x))) -
        (∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (f x) * f x)) -
        ∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (g x) * g x)) / 2 := by
    simp only [hpt]
    rw [integral_div, integral_sub, integral_sub]
    all_goals first | exact iS | exact i₁ | exact i₂ | exact iS.sub i₁
  rw [hI]
  refine ((hS.sub h₁).sub h₂).div_const 2 |>.congr_fun fun k => ?_
  simp only [map_add, norm_add_sq_real]
  ring

end CliffordAnalysis

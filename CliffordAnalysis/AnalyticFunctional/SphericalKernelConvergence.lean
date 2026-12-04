/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.SphericalKernelPotential
public import CliffordAnalysis.FunctionTheory.LaurentKernelEstimate

/-!
# Normal convergence of the expansions (13.2) and (13.4) in both variables

[BDS82, 13.2, p. 103] asserts that the expansions (13.2), for `|u| |y| > 1`, and (13.4), for
`|u| |y| < 1`, of the kernel `s(y, u)` of the spherical transform converge normally.
`Harmonic/SphericalKernelPotential.lean` proves it in one variable at a time; here jointly, on
compact sets of pairs `(y, u)`, from the bound `|qₖ(v, w)| ≤ C (|v|/(θ|w|))ᵏ |w|^{1−n}` uniform in
`w` (`exists_norm_laurentKernel_le_of_two_le`).

* `exists_norm_laurentKernel_le_geometric` — on a compact set where `|v| < |w|`, `|qₖ(v, w)| ≤ C qᵏ`
  with `q < 1`: `θ` between the maximum of `|v|/|w|` and `1`, and `|w|^{1−n}` bounded.
* `exists_summable_norm_sphericalKernelTerm_le_prod`,
  `exists_summable_norm_sphericalKernelOuterTerm_le_prod` — **normal convergence of (13.2) and
  (13.4) in `(y, u)`**, `n ≥ 3`: on a compact set of pairs with `u ≠ 0` and `|u| |y| > 1`
  (resp. `< 1`), the terms are bounded by a summable sequence.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The factor `σ⁻¹ |u|^{−n} |u|`-type bound: `|σ⁻¹ |u|^{−n}| ‖u‖` is continuous off the origin. -/
theorem continuousOn_sphericalKernelFactor {K : Set (EuclideanPoint n)} (hK0 : ∀ u ∈ K, u ≠ 0) :
    ContinuousOn (fun u => |((sphereMeasure n).real univ)⁻¹ * euclideanNormSq u ^ (-(n : ℝ) / 2)| *
      ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u)‖) K := by
  have hι : Continuous fun u : EuclideanPoint n =>
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u) :=
    LinearMap.continuous_of_finiteDimensional
      ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
        CliffordAlgebra.ι (euclideanQuadraticForm n))
  refine ContinuousOn.mul (ContinuousOn.abs (continuousOn_const.mul fun u hu => ?_))
    hι.norm.continuousOn
  exact ((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).continuous.continuousAt.rpow_const
    (Or.inl (euclideanNormSq_ne_zero (hK0 u hu)))).continuousWithinAt

/-- **A geometric bound for the kernels on a compact set of pairs**: if `K` is compact and
`|v| < |w|` on `K`, there are `C` and `q < 1` with `|qₖ(v, w)| ≤ C qᵏ` on `K`
(`exists_norm_laurentKernel_le_of_two_le`, with `θ` between the maximum of `|v|/|w|` and `1`). -/
theorem exists_norm_laurentKernel_le_geometric (hn : 2 ≤ n) {ι : Type*} [TopologicalSpace ι]
    {K : Set ι} (hK : IsCompact K) {v w : ι → EuclideanPoint n} (hv : ContinuousOn v K)
    (hw : ContinuousOn w K) (hvw : ∀ p ∈ K, euclideanNorm (v p) < euclideanNorm (w p)) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ k, ∀ p ∈ K,
      ‖laurentKernel n k ((euclideanSpaceEquiv n).symm (v p)) ((euclideanSpaceEquiv n).symm (w p))‖ ≤
        C * q ^ k := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨0, 0, le_rfl, le_rfl, zero_lt_one, fun k p hp => by simp [hKe] at hp⟩
  set e := euclideanSpaceEquiv n
  have hw0 : ∀ p ∈ K, 0 < euclideanNorm (w p) := fun p hp =>
    (euclideanNorm_nonneg _).trans_lt (hvw p hp)
  have hφ : ContinuousOn (fun p => euclideanNorm (v p) / euclideanNorm (w p)) K :=
    (continuous_euclideanNorm.comp_continuousOn hv).div
      (continuous_euclideanNorm.comp_continuousOn hw) fun p hp => (hw0 p hp).ne'
  obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hKne hφ
  set m := euclideanNorm (v p₀) / euclideanNorm (w p₀)
  have hm0 : 0 ≤ m := div_nonneg (euclideanNorm_nonneg _) (hw0 p₀ hp₀).le
  have hm1 : m < 1 := (div_lt_one (hw0 p₀ hp₀)).2 (hvw p₀ hp₀)
  set θ := (1 + m) / 2
  have hθ0 : 0 < θ := by simp only [θ]; linarith
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  obtain ⟨C, hC0, hC⟩ := exists_norm_laurentKernel_le_of_two_le hn hθ0 hθ1
  have hψ : ContinuousOn (fun p => euclideanNorm (w p) ^ (1 - (n : ℝ))) K :=
    (continuous_euclideanNorm.comp_continuousOn hw).rpow_const fun p hp => Or.inl (hw0 p hp).ne'
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψ
  refine ⟨C * max B 0, m / θ, mul_nonneg hC0 (le_max_right _ _), div_nonneg hm0 hθ0.le,
    (div_lt_one hθ0).2 (by simp only [θ]; linarith), fun k p hp => ?_⟩
  have hwp : e.symm (w p) ≠ 0 := by
    intro h
    have := hw0 p hp
    rw [← norm_euclideanSpaceEquiv_symm, h, norm_zero] at this
    exact lt_irrefl _ this
  refine (hC k _ _ hwp).trans ?_
  rw [norm_euclideanSpaceEquiv_symm, norm_euclideanSpaceEquiv_symm]
  have hr : euclideanNorm (v p) / (θ * euclideanNorm (w p)) ≤ m / θ := by
    rw [div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right hθ0]
    exact hmax hp
  have hBp : euclideanNorm (w p) ^ (1 - (n : ℝ)) ≤ max B 0 := by
    have := hB p hp
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg _) _)] at this
    exact this.trans (le_max_left _ _)
  calc C * (euclideanNorm (v p) / (θ * euclideanNorm (w p))) ^ k * euclideanNorm (w p) ^ (1 - (n : ℝ))
      ≤ C * (m / θ) ^ k * max B 0 := by
        have h0 : 0 ≤ euclideanNorm (v p) / (θ * euclideanNorm (w p)) :=
          div_nonneg (euclideanNorm_nonneg _) (mul_pos hθ0 (hw0 p hp)).le
        have h1 : 0 ≤ euclideanNorm (w p) ^ (1 - (n : ℝ)) := Real.rpow_nonneg (euclideanNorm_nonneg _) _
        gcongr
    _ = C * max B 0 * (m / θ) ^ k := by ring

theorem continuousOn_inversionMap_snd {ι : Type*} [TopologicalSpace ι] {K : Set (ι × EuclideanPoint n)}
    (hK0 : ∀ p ∈ K, p.2 ≠ 0) : ContinuousOn (fun p => inversionMap p.2) K := fun p hp =>
  ((contDiffAt_inversionMap (hK0 p hp)).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt

theorem exists_bound_sphericalKernelFactor {ι : Type*} [TopologicalSpace ι]
    {K : Set (ι × EuclideanPoint n)} (hK : IsCompact K) (hK0 : ∀ p ∈ K, p.2 ≠ 0) :
    ∃ B, 0 ≤ B ∧ ∀ p ∈ K, |((sphereMeasure n).real univ)⁻¹ * euclideanNormSq p.2 ^ (-(n : ℝ) / 2)| *
      ‖euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2)‖ ≤ B := by
  have hc := (continuousOn_sphericalKernelFactor (K := Prod.snd '' K)
    (by rintro _ ⟨p, hp, rfl⟩; exact hK0 p hp)).comp continuous_snd.continuousOn (mapsTo_image _ _)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, fun p hp => ?_⟩
  have := hB p hp
  rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)] at this
  exact this.trans (le_max_left _ _)

/-- **Normal convergence of (13.2) in both variables** [BDS82, 13.2, p. 103], `n ≥ 3`: on a compact
set `K` of pairs `(y, u)`, `u ≠ 0`, `|u| |y| > 1` (that is, `|u/|u|²| < |y|`), the terms of
`hasSum_sphericalKernel` are bounded by a summable sequence. -/
theorem exists_summable_norm_sphericalKernelTerm_le_prod (hn : 3 ≤ n)
    {K : Set (EuclideanPoint n × EuclideanPoint n)} (hK : IsCompact K) (hK0 : ∀ p ∈ K, p.2 ≠ 0)
    (hKy : ∀ p ∈ K, euclideanNorm (inversionMap p.2) < euclideanNorm p.1) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ p ∈ K, ‖sphericalKernelTerm n p.1 p.2 k‖ ≤ C k := by
  obtain ⟨M, q, hM0, hq0, hq1, hM⟩ := exists_norm_laurentKernel_le_geometric (n := n) (by omega) hK
    (continuousOn_inversionMap_snd hK0) continuous_fst.continuousOn hKy
  obtain ⟨B, hB0, hB⟩ := exists_bound_sphericalKernelFactor hK hK0
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun k => ((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) *
      (‖cliffordMulCoord n‖ * (M * q ^ k) * B), ?_, fun k p hp => ?_⟩
  · have hs := summable_affine_mul_geometric hq0 hq1 (((n : ℝ) - 2) / ((n : ℝ) - 2))
      (2 / ((n : ℝ) - 2))
    refine (hs.mul_left (‖cliffordMulCoord n‖ * M * B)).congr fun k => ?_
    ring
  · refine (norm_smul_cliffordMulCoord_le _ _ _ _ _).trans ?_
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hc0 : 0 ≤ ((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) :=
      div_nonneg (by linarith) (by linarith)
    rw [abs_add_two_mul_div_sub_two (α := (n : ℝ) - 2) (by linarith) hn k]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have hA := hM k p hp
    have hBp := hB p hp
    calc _ = ‖cliffordMulCoord n‖ * ‖laurentKernel n k ((euclideanSpaceEquiv n).symm
            (inversionMap p.2)) ((euclideanSpaceEquiv n).symm p.1)‖ *
            (|((sphereMeasure n).real univ)⁻¹ * euclideanNormSq p.2 ^ (-(n : ℝ) / 2)| *
              ‖euclideanCliffordCoordinateEquiv n
                (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2)‖) := by ring
      _ ≤ ‖cliffordMulCoord n‖ * (M * q ^ k) * B := by gcongr

/-- **Normal convergence of (13.4) in both variables** [BDS82, 13.2, p. 103], `n ≥ 3`: on a compact
set `K` of pairs `(y, u)`, `u ≠ 0`, `|u| |y| < 1` (that is, `|y| < |u/|u|²|`), the terms of
`hasSum_sphericalKernel_outer` are bounded by a summable sequence. -/
theorem exists_summable_norm_sphericalKernelOuterTerm_le_prod (hn : 3 ≤ n)
    {K : Set (EuclideanPoint n × EuclideanPoint n)} (hK : IsCompact K) (hK0 : ∀ p ∈ K, p.2 ≠ 0)
    (hKu : ∀ p ∈ K, euclideanNorm p.1 < euclideanNorm (inversionMap p.2)) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ p ∈ K, ‖sphericalKernelOuterTerm n p.1 p.2 k‖ ≤ C k := by
  obtain ⟨M, q, hM0, hq0, hq1, hM⟩ := exists_norm_laurentKernel_le_geometric (n := n) (by omega) hK
    continuous_fst.continuousOn (continuousOn_inversionMap_snd hK0) hKu
  obtain ⟨B, hB0, hB⟩ := exists_bound_sphericalKernelFactor hK hK0
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun k => ((n : ℝ) + 2 * k) / ((n : ℝ) - 2) *
      (‖cliffordMulCoord n‖ * (M * q ^ k) * B), ?_, fun k p hp => ?_⟩
  · have hs := summable_affine_mul_geometric hq0 hq1 ((n : ℝ) / ((n : ℝ) - 2)) (2 / ((n : ℝ) - 2))
    refine (hs.mul_left (‖cliffordMulCoord n‖ * M * B)).congr fun k => ?_
    ring
  · refine (norm_smul_cliffordMulCoord_le _ _ _ _ _).trans ?_
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hc0 : 0 ≤ ((n : ℝ) + 2 * k) / ((n : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
    rw [abs_add_two_mul_div_sub_two (α := (n : ℝ)) (by linarith) hn k]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have hA := hM k p hp
    have hBp := hB p hp
    calc _ = ‖cliffordMulCoord n‖ * ‖laurentKernel n k ((euclideanSpaceEquiv n).symm p.1)
            ((euclideanSpaceEquiv n).symm (inversionMap p.2))‖ *
            (|((sphereMeasure n).real univ)⁻¹ * euclideanNormSq p.2 ^ (-(n : ℝ) / 2)| *
              ‖euclideanCliffordCoordinateEquiv n
                (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2)‖) := by ring
      _ ≤ ‖cliffordMulCoord n‖ * (M * q ^ k) * B := by gcongr

end CliffordAnalysis

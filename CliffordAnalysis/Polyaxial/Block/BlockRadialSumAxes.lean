/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentBallCharacterization

/-!
# A monogenic function is the sum of its radial sums on the whole ball

For `f` monogenic near `B(0, R)` in `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, the piece
`Π_{(k)} f` of the polyaxial expansion ([DSS92, II.2.3.3, Theorem, pp. 237–238]) is, off the
block axes, the radial sum `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` of its radial coefficients
([DSS92, II.2.3.4, p. 239]). With the continuous extension `G̃_{σ,i}` of the coefficients to the
axes (`Polyaxial/Block/BlockRadialCoefficientBound.lean`), both sides are continuous on the ball, so they
agree everywhere, and `f = ∑_{(k)} ∑_σ x^σ ∑_i G̃_{σ,i}(r²) P_i` on all of `B(0, R)`.

* `eventually_polyBlockRadiusSq_pos` — every point is a limit of points off the block axes:
  `x + t(1, …, 1)`, `t → 0⁺`.
* `continuousOn_cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries`,
  `continuousOn_cliffordCoordinatesL2_polyBlockComponent` — both sides are continuous on the ball.
* `cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries_of_pos`,
  `cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries` — **`Π_{(k)} f` is the radial sum of
  `G̃` on the whole ball**, block axes included.
* `hasSum_polyRadialSum_polySignRadialSeries` — **`f = ∑_{(k)} ∑_σ x^σ ∑_i G̃_{σ,i}(r²) P_i` on
  `B(0, R)`**, in coordinates.

## Deviations from the source

The source does not discuss the block axes; the radial coefficients are read through a basis
`P_i` of `M⁺_{(k)}`, and the identity is in coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- **Every point is a limit of points off the block axes**: for `m_j ≥ 1`, all the squared radii
of `x + t(1, …, 1)` are positive for `t > 0` small. -/
theorem eventually_polyBlockRadiusSq_pos (hm : ∀ j, 0 < m j) (x : EuclideanPoint (polyDim m)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j,
      0 < polyBlockRadiusSq m (x + t • fun _ => (1 : ℝ)) j := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases hx : 0 < polyBlockRadiusSq m x j
  · have hc : Continuous fun t : ℝ => polyBlockRadiusSq m (x + t • fun _ => (1 : ℝ)) j := by
      simp only [polyBlockRadiusSq]; fun_prop
    have h0 : polyBlockRadiusSq m (x + (0 : ℝ) • fun _ => (1 : ℝ)) j = polyBlockRadiusSq m x j :=
      by simp
    exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (lt_mem_nhds (h0 ▸ hx)))
  · have hz : polyBlockRadiusSq m x j = 0 :=
      le_antisymm (not_lt.1 hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hxi : ∀ i ∈ polyBlock m j, x i = 0 := fun i hi => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 hz i hi
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨i, hi⟩ := polyBlock_nonempty hm j
    simp only [polyBlockRadiusSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    refine Finset.sum_pos' (fun l _ => sq_nonneg _) ⟨i, hi, ?_⟩
    rw [hxi i hi, zero_add]
    positivity

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- The radial sum of `G̃` is continuous on the ball, in coordinates. -/
theorem continuousOn_cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries (k : Fin N → ℕ) :
    ContinuousOn (cliffordCoordinatesL2
      (polyRadialSum m k fun σ i => polySignRadialSeries m f σ k i)) (ball 0 R) := by
  have hr : ∀ σ i, ContinuousOn (fun v : EuclideanSpace ℝ (Fin (polyDim m)) =>
      polySignRadialSeries m f σ k i (polyBlockRadiusSq m (euclideanSpaceEquiv _ v)))
      (ball 0 R) := fun σ i => by
    refine (continuousOn_polySignRadialSeries hm hn hΩ hf hD hB σ k i).comp
      (continuous_polyBlockRadiusSq.comp (euclideanSpaceEquiv _).continuous).continuousOn
      fun v hv => ⟨fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    rw [← norm_symm_eq_sqrt_sum_polyBlockRadiusSq,
      ContinuousLinearEquiv.symm_apply_apply]
    exact mem_ball_zero_iff.1 hv
  have hc : cliffordCoordinatesL2
      (polyRadialSum m k fun σ i => polySignRadialSeries m f σ k i) = fun v => ∑ σ, ∑ i,
        polySignRadialSeries m f σ k i (polyBlockRadiusSq m (euclideanSpaceEquiv _ v)) •
          cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i)) v
      := by
    funext v
    simp [cliffordCoordinatesL2, cliffordCoordinates, polyRadialSum, map_sum, map_smul]
  rw [hc]
  refine continuousOn_finsetSum _ fun σ _ => continuousOn_finsetSum _ fun i _ =>
    (hr σ i).smul ?_
  exact (((cliffordPolynomialRealize_smooth _).continuous).comp
    (euclideanSpaceEquiv _).continuous).continuousOn

/-- `Π_{(k)} f` is continuous on the ball, in coordinates. -/
theorem continuousOn_cliffordCoordinatesL2_polyBlockComponent (k : Fin N → ℕ) :
    ContinuousOn (cliffordCoordinatesL2 (polyBlockComponent m f k)) (ball 0 R) :=
  (tendstoLocallyUniformlyOn_polyBlockComponent hm hn hΩ hf hD hB k).continuousOn
    (Eventually.of_forall fun _ => (continuous_finsetSum _ fun _ _ =>
      ((cliffordPolynomialRealize_smooth _).continuous).comp
        (euclideanSpaceEquiv _).continuous).continuousOn).frequently

/-- Off the block axes, `Π_{(k)} f` is the radial sum of `G̃`. -/
theorem cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries_of_pos (k : Fin N → ℕ)
    {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : v ∈ ball 0 R)
    (hpos : ∀ j, 0 < polyBlockRadiusSq m (euclideanSpaceEquiv _ v) j) :
    cliffordCoordinatesL2 (polyRadialSum m k fun σ i => polySignRadialSeries m f σ k i) v =
      cliffordCoordinatesL2 (polyBlockComponent m f k) v := by
  have hxR : Real.sqrt (∑ j, polyBlockRadiusSq m (euclideanSpaceEquiv _ v) j) < R := by
    rw [← norm_symm_eq_sqrt_sum_polyBlockRadiusSq, ContinuousLinearEquiv.symm_apply_apply]
    exact mem_ball_zero_iff.1 hv
  have hx : polyBlockRadiusSq m (euclideanSpaceEquiv _ v) ∈ polyRadialDomain N R := ⟨hpos, hxR⟩
  rw [← sum_cliffordCoordinatesL2_polySignComponent hm hn hΩ hf hD hB k hv]
  simp only [cliffordCoordinatesL2, cliffordCoordinates, polyRadialSum, map_sum,
    polySignRadialSeries_eq_polySignRadialCoeff hm hn hΩ hf hD hB _ k _ hpos hxR]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [polySignComponent_eq_sum_radialCoeff hm hn hΩ hf hD hB σ k hx, map_sum]

/-- **`Π_{(k)} f` is the radial sum of `G̃` on the whole ball** ([DSS92, II.2.3.4, p. 239]),
block axes included, in coordinates: both sides are continuous and agree off the axes. -/
theorem cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries (k : Fin N → ℕ)
    {v : EuclideanSpace ℝ (Fin (polyDim m))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (polyRadialSum m k fun σ i => polySignRadialSeries m f σ k i) v =
      cliffordCoordinatesL2 (polyBlockComponent m f k) v := by
  obtain ⟨o, ho⟩ : ∃ o : EuclideanSpace ℝ (Fin (polyDim m)),
      o = (euclideanSpaceEquiv (polyDim m)).symm fun _ => 1 := ⟨_, rfl⟩
  have hpath : Tendsto (fun t : ℝ => v + t • o) (𝓝[>] 0) (𝓝 v) := by
    have h : Tendsto (fun t : ℝ => v + t • o) (𝓝 0) (𝓝 (v + (0 : ℝ) • o)) :=
      (by fun_prop : Continuous fun t : ℝ => v + t • o).tendsto 0
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • o ∈ ball 0 R := hpath (isOpen_ball.mem_nhds hv)
  have hposev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j,
      0 < polyBlockRadiusSq m (euclideanSpaceEquiv _ (v + t • o)) j := by
    filter_upwards [eventually_polyBlockRadiusSq_pos hm (euclideanSpaceEquiv _ v)] with t ht
    rw [map_add, map_smul, ho, ContinuousLinearEquiv.apply_symm_apply]
    exact ht
  have h1 := ((continuousOn_cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries hm hn hΩ
    hf hD hB k).continuousAt (isOpen_ball.mem_nhds hv)).tendsto.comp hpath
  have h2 := ((continuousOn_cliffordCoordinatesL2_polyBlockComponent hm hn hΩ hf hD hB
    k).continuousAt (isOpen_ball.mem_nhds hv)).tendsto.comp hpath
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hball, hposev] with t ht htp
  exact (cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries_of_pos hm hn hΩ hf hD hB k
    ht htp).symm

/-- **A monogenic function is the sum of its radial sums on the whole ball**
([DSS92, II.2.3.3–2.3.4, pp. 237–239]): `f = ∑_{(k)} ∑_σ x^σ ∑_i G̃_{σ,i}(r²) P_i` at every point
of `B(0, R)`, block axes included, in coordinates. -/
theorem hasSum_polyRadialSum_polySignRadialSeries {v : EuclideanSpace ℝ (Fin (polyDim m))}
    (hv : v ∈ ball 0 R) :
    HasSum (fun k => cliffordCoordinatesL2
        (polyRadialSum m k fun σ i => polySignRadialSeries m f σ k i) v)
      (cliffordCoordinatesL2 f v) :=
  (hasSum_polyBlockComponent hm hn hΩ hf hD hB hv).congr_fun fun k =>
    cliffordCoordinatesL2_polyRadialSum_polySignRadialSeries hm hn hΩ hf hD hB k hv

end Expansion

end CliffordAnalysis

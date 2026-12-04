/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.DomainMonogenic
public import CliffordAnalysis.Harmonic.CauchyMeanValue

/-!
# `f = ∑_{(k)} Π_{(k)} f` locally uniformly

[DSS92, II.2.3.3, Theorem, pp. 237–238]: for `f` monogenic in `Ω`, `f = ∑_{(k)} Π_{(k)} f`
uniformly on compact subsets of `Ω`; the source passes from the `L₂` convergence of
Lemma 2.3.1 to uniform convergence through its Theorem 0.2.10. Here the passage is the
mean-value theorem for `C¹` monogenic functions
(`cliffordCoordinates_eq_smul_setIntegral_euclideanBall`):

* `norm_cliffordCoordinates_le_of_smoothDirac_eq_zero` — **an `L²` bound at a point**: for `g`
  of class `C¹` and monogenic near `B̄(c, R)` and every `ε > 0`,
  `|g(c)| ≤ (d/(R^d σ)) (ε vol B(c, R)/2 + (2ε)⁻¹ ∫_{B(c, R)} |g|²)`.
* `norm_sq_sum_starProjection_sub_le`, `tendsto_norm_sq_sum_starProjection_sub`,
  `tendsto_lintegral_polyDomain_partialSum` — the partial sums converge to `f` in `L²` on each
  product of spheres (Bessel) and, by dominated convergence over the radii, on `Ω_V` for `V ⊆ W`
  compact.
* `tendstoUniformlyOn_polyComponent` — **`f = ∑_{(k)} Π_{(k)} f` uniformly on compact subsets**
  `K` of the interior of `Ω_V`, for `f` of class `C¹` and monogenic on an open set containing the
  products of spheres with radii in an open `W ⊆ (0, ∞)ᴺ`.
* `continuous_polyRadius`, `isOpen_polyDomain`, `tendstoLocallyUniformlyOn_polyComponent` —
  **the Theorem's convergence**: uniformly on every compact subset of the open region
  `Ω_W = {x : |x_j| > 0, (|x_1|, …, |x_N|) ∈ W}`, a compact `K ⊆ Ω_W` lying in the interior of
  `Ω_V` for `V` the closed `δ`-thickening of its radii.
* `polyComponent_of_smoothMonogenicOnNhd` — both conclusions of the Theorem for `f` monogenic in
  the library's sense (`SmoothMonogenicOnNhd`), the source's hypothesis.

## Deviations from the source

`f` is `C¹` and the domain is described by an open set `W` of radii, as in
`Polyaxial/DomainMonogenic.lean`, with `m ≥ 1` (for `N = 0` there is nothing to prove but
the mean-value theorem is not available); the convergence is on compact subsets of `Ω_W`. The
passage from `L₂` to uniform convergence is the mean-value theorem, not Theorem 0.2.10.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

/-- **An `L²` bound at a point for monogenic functions**: for `g` of class `C¹` with `D g = 0` on
an open set containing `B̄(c, R)`, `R > 0`, and every `ε > 0`,
`|g(c)| ≤ (d/(R^d σ(S^{d−1}))) (ε vol B(c, R)/2 + (2ε)⁻¹ ∫_{B(c, R)} |g|²)`; by the mean-value
theorem and `|g| ≤ ε/2 + |g|²/(2ε)`. -/
theorem norm_cliffordCoordinates_le_of_smoothDirac_eq_zero {d : ℕ} (hd : 0 < d)
    {g : EuclideanPoint d → EuclideanCliffordAlgebra d} {U : Set (EuclideanPoint d)}
    (hU : IsOpen U) (hg : CliffordContDiffOn 1 g U) (hD : EqOn (smoothDirac g) 0 U)
    {c : EuclideanPoint d} {R : ℝ} (hR : 0 < R) (hsub : euclideanClosedBall c R ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ‖cliffordCoordinates g c‖ ≤ ((d : ℝ) / (R ^ d * (sphereMeasure d).real univ)) *
      (ε / 2 * volume.real (euclideanBall c R) +
        (2 * ε)⁻¹ * ∫ y in euclideanBall c R, ‖cliffordCoordinates g y‖ ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hmv := cliffordCoordinates_eq_smul_setIntegral_euclideanBall hR hU hsub hg hD
  have hσ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hA : 0 ≤ ((n : ℝ) + 1) / (R ^ (n + 1) * (sphereMeasure (n + 1)).real univ) := by positivity
  have hcont : ContinuousOn (cliffordCoordinates g) (euclideanClosedBall c R) :=
    hg.continuousOn.mono hsub
  have hfin : volume (euclideanBall c R) < ⊤ :=
    ((isCompact_euclideanClosedBall c R).measure_lt_top).trans_le' (measure_mono
      (euclideanBall_subset_euclideanClosedBall c R))
  have hint1 : IntegrableOn (fun y => ‖cliffordCoordinates g y‖) (euclideanBall c R) :=
    ((hcont.norm.integrableOn_compact (isCompact_euclideanClosedBall c R))).mono_set
      (euclideanBall_subset_euclideanClosedBall c R)
  have hint2 : IntegrableOn (fun y => ‖cliffordCoordinates g y‖ ^ 2) (euclideanBall c R) :=
    (((hcont.norm.pow 2).integrableOn_compact (isCompact_euclideanClosedBall c R))).mono_set
      (euclideanBall_subset_euclideanClosedBall c R)
  have hint3 : IntegrableOn (fun y => ε / 2 + (2 * ε)⁻¹ * ‖cliffordCoordinates g y‖ ^ 2)
      (euclideanBall c R) :=
    (integrableOn_const hfin.ne).add (hint2.const_mul _)
  rw [hmv, norm_smul, Real.norm_of_nonneg hA, Nat.cast_succ]
  refine mul_le_mul_of_nonneg_left ?_ hA
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y in euclideanBall c R, ‖cliffordCoordinates g y‖
      ≤ ∫ y in euclideanBall c R, (ε / 2 + (2 * ε)⁻¹ * ‖cliffordCoordinates g y‖ ^ 2) := by
        refine setIntegral_mono hint1 hint3 fun y => ?_
        have h1 : ε / 2 + (2 * ε)⁻¹ * ‖cliffordCoordinates g y‖ ^ 2 -
            ‖cliffordCoordinates g y‖ = (‖cliffordCoordinates g y‖ - ε) ^ 2 / (2 * ε) := by
          field_simp
          ring
        have h2 : 0 ≤ (‖cliffordCoordinates g y‖ - ε) ^ 2 / (2 * ε) := by positivity
        linarith
    _ = ε / 2 * volume.real (euclideanBall c R) +
        (2 * ε)⁻¹ * ∫ y in euclideanBall c R, ‖cliffordCoordinates g y‖ ^ 2 := by
        have hc' : Integrable (fun _ : EuclideanPoint (n + 1) => ε / 2)
            (volume.restrict (euclideanBall c R)) := integrableOn_const hfin.ne
        rw [integral_add hc' (hint2.const_mul _), setIntegral_const,
          integral_const_mul, smul_eq_mul, mul_comm]

/-! ## Every point off the block axes lies on a product of spheres -/

section Polar

variable {N : ℕ} {m : Fin N → ℕ}

/-- `r_j² = |x_j|²` for the block `x_j` of `x`. -/
theorem polyBlockRadiusSq_eq_norm_sq (x : EuclideanPoint (polyDim m)) (j : Fin N) :
    polyBlockRadiusSq m x j =
      ‖(euclideanSpaceEquiv (m j)).symm (polyBlockPoint m x j)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [polyBlockRadiusSq, polyBlock, Finset.sum_map, Function.Embedding.coeFn_mk,
    Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  have := polyFlattenEquiv_polyIndex m ((polyFlattenEquiv m).symm x) j r
  rw [MeasurableEquiv.apply_symm_apply] at this
  rw [this]
  rfl

/-- **Polar coordinates of a point off the block axes**: if all `r_j(x)² > 0`, then
`x = (ρ_1ω_1, …, ρ_Nω_N)` with `ρ_j = √(r_j²)`. -/
theorem exists_polySphereRadialPoint_eq {x : EuclideanPoint (polyDim m)}
    (hx : ∀ j, 0 < polyBlockRadiusSq m x j) :
    ∃ q, polySphereRadialPoint m (fun j => √(polyBlockRadiusSq m x j)) q = x := by
  have hnorm : ∀ j, ‖(euclideanSpaceEquiv (m j)).symm (polyBlockPoint m x j)‖ =
      √(polyBlockRadiusSq m x j) := fun j => by
    rw [polyBlockRadiusSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hpos : ∀ j, 0 < ‖(euclideanSpaceEquiv (m j)).symm (polyBlockPoint m x j)‖ := fun j => by
    rw [hnorm]
    exact Real.sqrt_pos.2 (hx j)
  refine ⟨fun j => ⟨‖(euclideanSpaceEquiv (m j)).symm (polyBlockPoint m x j)‖⁻¹ •
    (euclideanSpaceEquiv (m j)).symm (polyBlockPoint m x j), by
      simp [norm_smul, (hpos j).ne']⟩, ?_⟩
  rw [polySphereRadialPoint]
  conv_rhs => rw [← (polyFlattenEquiv m).apply_symm_apply x]
  congr 1
  funext j
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, ← hnorm,
    mul_inv_cancel₀ (hpos j).ne', one_smul]
  rfl

end Polar

/-! ## `L₂` convergence on a product of spheres -/

section Partial

variable {N : ℕ} {m : Fin N → ℕ}

/-- **Bessel**: `‖∑_{(k) ∈ F} Π_{(k)} v‖² ≤ ‖v‖²`. -/
theorem norm_sq_sum_starProjection_le (hm : ∀ j, 0 < m j) (v : PolySphereL2 m)
    (F : Finset (Fin N → ℕ)) :
    ‖∑ k ∈ F, (polySphereMonogenicL2 m k).starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hO := (polySphereMonogenicL2_isHilbertSum (m := m) hm).OrthogonalFamily
  have h := hO.norm_sum (fun k => ⟨(polySphereMonogenicL2 m k).starProjection v,
    Submodule.starProjection_apply_mem _ v⟩) F
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] at h
  rw [h]
  exact sum_le_hasSum F (fun _ _ => sq_nonneg _) (hasSum_norm_sq_polySphereMonogenicProjection hm v)

/-- `‖∑_{(k) ∈ F} Π_{(k)} v − v‖² ≤ 4‖v‖²`. -/
theorem norm_sq_sum_starProjection_sub_le (hm : ∀ j, 0 < m j) (v : PolySphereL2 m)
    (F : Finset (Fin N → ℕ)) :
    ‖∑ k ∈ F, (polySphereMonogenicL2 m k).starProjection v - v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  have h1 := norm_sq_sum_starProjection_le hm v F
  have h2 : ‖∑ k ∈ F, (polySphereMonogenicL2 m k).starProjection v‖ ≤ ‖v‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  have h3 := norm_sub_le (∑ k ∈ F, (polySphereMonogenicL2 m k).starProjection v) v
  nlinarith [norm_nonneg (∑ k ∈ F, (polySphereMonogenicL2 m k).starProjection v - v),
    norm_nonneg v]

/-- The partial sums converge: `‖∑_{(k) ∈ F} Π_{(k)} v − v‖² → 0`. -/
theorem tendsto_norm_sq_sum_starProjection_sub (hm : ∀ j, 0 < m j) (v : PolySphereL2 m) :
    Tendsto (fun F : Finset (Fin N → ℕ) =>
      ‖∑ k ∈ F, (polySphereMonogenicL2 m k).starProjection v - v‖ ^ 2) atTop (𝓝 0) := by
  have h := (hasSum_polySphereMonogenicProjection hm v).sub_const v
  rw [sub_self] at h
  have hc : Continuous fun w : PolySphereL2 m => ‖w‖ ^ 2 := continuous_norm.pow 2
  have := (hc.tendsto 0).comp h
  simpa [Function.comp_def] using this

/-- Restriction to a product of spheres turns `∑_{k ∈ F} g_k − f` into the same combination. -/
theorem polySphereRadialClass_sum_sub (ρ : Fin N → ℝ) {ι : Type*} (F : Finset ι)
    {g : ι → EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hg : ∀ k, Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (g k (polySphereRadialPoint m ρ q)))
    (hf : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (f (polySphereRadialPoint m ρ q)))
    (hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (∑ k ∈ F, g k (polySphereRadialPoint m ρ q) - f (polySphereRadialPoint m ρ q))) :
    polySphereRadialClass m ρ (fun x => ∑ k ∈ F, g k x - f x) hc =
      ∑ k ∈ F, polySphereRadialClass m ρ (g k) (hg k) - polySphereRadialClass m ρ f hf := by
  simp only [polySphereRadialClass, ← map_sum, ← map_sub]
  congr 1
  ext q s
  simp [map_sum, map_sub]

/-- `∫⁻_S |G|² = ‖[G]‖²` for continuous `G`. -/
theorem lintegral_norm_sq_eq_polySphereContinuousL2
    (G : C(PolySphere m, EuclideanCliffordCoordinates (polyDim m))) :
    ∫⁻ q, ENNReal.ofReal (‖cliffordCoordinatesEuclideanEquiv (polyDim m) (G q)‖ ^ 2)
        ∂polySphereMeasure m = ENNReal.ofReal (‖polySphereContinuousL2 m G‖ ^ 2) := by
  have hc : Continuous fun q => ‖cliffordCoordinatesEuclideanEquiv (polyDim m) (G q)‖ ^ 2 :=
    ((cliffordCoordinatesEuclideanEquiv (polyDim m)).continuous.comp G.continuous).norm.pow 2
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [polySphereContinuousL2_ae_eq G] with q h
  rw [h, real_inner_self_eq_norm_sq]

end Partial

/-! ## `L₂` convergence on a region of products of spheres -/

section Region

variable {N : ℕ} {m : Fin N → ℕ}

theorem polyBlockRadiusSq_eq_polyRadius_sq (x : EuclideanPoint (polyDim m)) (j : Fin N) :
    polyBlockRadiusSq m x j = polyRadius m x j ^ 2 := by
  rw [polyBlockRadiusSq_eq_norm_sq, norm_euclideanSpaceEquiv_symm]
  rfl

/-- Every point of `Ω_V` is `(ρ_1ω_1, …, ρ_Nω_N)` with `ρ ∈ V`. -/
theorem exists_polySphereRadialPoint_eq_of_mem_polyDomain {V : Set (Fin N → ℝ)}
    {x : EuclideanPoint (polyDim m)} (hx : x ∈ polyDomain m V) :
    ∃ ρ ∈ V, ∃ q, polySphereRadialPoint m ρ q = x := by
  have hr : ∀ j, 0 < polyBlockRadiusSq m x j := fun j => by
    rw [polyBlockRadiusSq_eq_polyRadius_sq]
    exact pow_pos (hx.1 j) 2
  obtain ⟨q, hq⟩ := exists_polySphereRadialPoint_eq hr
  have hρ : (fun j => √(polyBlockRadiusSq m x j)) = polyRadius m x := funext fun j => by
    rw [polyBlockRadiusSq_eq_polyRadius_sq, Real.sqrt_sq (hx.1 j).le]
  rw [hρ] at hq
  exact ⟨_, hx.2, q, hq⟩

/-- The radial measure of the radii of a bounded set is finite. -/
theorem polyRadiusMeasure_polyRadiusSet_lt_top {V : Set (Fin N → ℝ)} (hV : Bornology.IsBounded V) :
    polyRadiusMeasure m (polyRadiusSet V) < ⊤ := by
  obtain ⟨b, hb⟩ := hV.exists_norm_le
  obtain ⟨c, hc⟩ : ∃ c : Ioi (0 : ℝ), (c : ℝ) = max b 0 + 1 :=
    ⟨⟨max b 0 + 1, by simp only [mem_Ioi]; positivity⟩, rfl⟩
  have hsub : polyRadiusSet V ⊆ univ.pi fun _ => Iio c := fun r hr j _ => by
    have h1 := (norm_le_pi_norm (fun j => (r j : ℝ)) j).trans (hb _ hr)
    rw [Real.norm_eq_abs] at h1
    show (r j : ℝ) < c
    rw [hc]
    have := le_abs_self (r j : ℝ)
    have := le_max_left b 0
    linarith
  refine (measure_mono hsub).trans_lt ?_
  rw [polyRadiusMeasure, Measure.pi_pi]
  exact ENNReal.prod_lt_top fun j _ => by
    rw [Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_lt_top

end Region

/-! ## The partial sums in `L₂(Ω_V)` -/

section Convergence

variable {N : ℕ} {m : Fin N → ℕ} (hm : ∀ j, 0 < m j)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
  (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
  {W : Set (Fin N → ℝ)} (hW : IsOpen W) (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j)
  (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U)

include hpos in
theorem mem_polyComponentDomain {ρ : Fin N → ℝ} (hρ : ρ ∈ W) (q : PolySphere m) :
    polySphereRadialPoint m ρ q ∈ polyBlockRadiusSq m ⁻¹' polySqRadiusSet W := by
  rw [mem_preimage, funext (polyBlockRadiusSq_polySphereRadialPoint ρ q)]
  refine ⟨fun j => pow_pos (hpos ρ hρ j) 2, ?_⟩
  have : (fun j => √(ρ j ^ 2)) = ρ := funext fun j => Real.sqrt_sq (hpos ρ hρ j).le
  rw [this]
  exact hρ

include hU hf hW hS in
/-- The partial sums `∑_{(k) ∈ F} Π_{(k)} f − f` are continuous on `U ∩ {r² ∈ s(W)}`. -/
theorem continuousOn_partialSum (F : Finset (Fin N → ℕ)) :
    ContinuousOn (fun x => euclideanCliffordCoordinateEquiv (polyDim m)
      (∑ k ∈ F, polyComponent hm f k x - f x))
      (U ∩ polyBlockRadiusSq m ⁻¹' polySqRadiusSet W) := by
  simp only [map_sub, map_sum]
  exact (continuousOn_finsetSum _ fun k _ =>
    (contDiffOn_polyComponent (k := k) (hm := hm) hU hf hW hS).continuousOn.mono
      inter_subset_right).sub (hf.continuousOn.mono inter_subset_left)

include hU hf hW hpos hS in
/-- **The partial sums converge in `L₂(Ω_V)`** ([DSS92, II.2.3.1, Lemma, p. 235]) for `V ⊆ W`
compact: `∫_{Ω_V} |∑_{(k) ∈ F} Π_{(k)} f − f|² → 0`. On each product of spheres the integrand
is `‖∑_{(k) ∈ F} Π_{(k)} f|_ρ − f|_ρ‖²`, which tends to `0` and is bounded by `4 ‖f|_ρ‖²`. -/
theorem tendsto_lintegral_polyDomain_partialSum {V : Set (Fin N → ℝ)} (hV : IsCompact V)
    (hVW : V ⊆ W) :
    Tendsto (fun F : Finset (Fin N → ℕ) => ∫⁻ x in polyDomain m V, ENNReal.ofReal
      (‖cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv
        (polyDim m) (∑ k ∈ F, polyComponent hm f k x - f x))‖ ^ 2)) atTop (𝓝 0) := by
  have hVm : MeasurableSet V := hV.isClosed.measurableSet
  have hmp := measurePreserving_polyPolar_restrict hm hVm
  have hsub : polyDomain m V ⊆ U ∩ polyBlockRadiusSq m ⁻¹' polySqRadiusSet W := fun x hx => by
    obtain ⟨ρ, hρ, q, rfl⟩ := exists_polySphereRadialPoint_eq_of_mem_polyDomain hx
    exact ⟨hS ρ (hVW hρ) q, mem_polyComponentDomain hpos (hVW hρ) q⟩
  -- the restrictions `f|_ρ`
  obtain ⟨v, hv⟩ : ∃ v : (Fin N → ℝ) → PolySphereL2 m,
      v = fun ρ => polySphereRadialClassFn m ρ f := ⟨_, rfl⟩
  have hvc : ContinuousOn v W := hv ▸ (contDiffOn_polySphereRadialClassFn hU hf hW hS).continuousOn
  obtain ⟨M, hM⟩ := hV.exists_bound_of_continuousOn (hvc.mono hVW)
  have hcoe : Continuous fun r : Fin N → Ioi (0 : ℝ) => fun j => (r j : ℝ) :=
    continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  have hDr : MapsTo (fun r : Fin N → Ioi (0 : ℝ) => fun j => (r j : ℝ)) (polyRadiusSet V) V :=
    fun r hr => hr
  -- rewrite each integral on the products of spheres
  have hrw : ∀ F : Finset (Fin N → ℕ), ∫⁻ x in polyDomain m V, ENNReal.ofReal
      (‖cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv
        (polyDim m) (∑ k ∈ F, polyComponent hm f k x - f x))‖ ^ 2) =
      ∫⁻ r in polyRadiusSet V, ENNReal.ofReal (‖∑ k ∈ F,
        (polySphereMonogenicL2 m k).starProjection (v fun j => (r j : ℝ)) -
          v fun j => (r j : ℝ)‖ ^ 2) ∂polyRadiusMeasure m := by
    intro F
    have hcont := (continuousOn_partialSum hm hU hf hW hS F).mono hsub
    have hae : AEMeasurable (fun x => ENNReal.ofReal (‖cliffordCoordinatesEuclideanEquiv
        (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m)
          (∑ k ∈ F, polyComponent hm f k x - f x))‖ ^ 2)) (volume.restrict (polyDomain m V)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (((cliffordCoordinatesEuclideanEquiv (polyDim m)).continuous.comp_continuousOn
          hcont).norm.pow 2)).aemeasurable (measurableSet_polyDomain hVm)
    rw [← hmp.map_eq, lintegral_map' (hmp.map_eq ▸ hae) hmp.measurable.aemeasurable,
      lintegral_prod _ ((hmp.map_eq ▸ hae).comp_aemeasurable hmp.measurable.aemeasurable)]
    refine setLIntegral_congr_fun (measurableSet_polyRadiusSet hVm) fun r hr => ?_
    have hρW : (fun j => (r j : ℝ)) ∈ W := hVW hr
    have hρpos : ∀ j, 0 < (r j : ℝ) := fun j => (r j).2
    have hcf : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
        (f (polySphereRadialPoint m (fun j => (r j : ℝ)) q)) :=
      hf.continuousOn.comp_continuous (continuous_polySphereRadialPoint _) (hS _ hρW)
    have hcg : ∀ k, Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
        (polyComponent hm f k (polySphereRadialPoint m (fun j => (r j : ℝ)) q)) := fun k =>
      continuous_coord_polyComponent hm f k hρpos
    have hce : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
        (∑ k ∈ F, polyComponent hm f k (polySphereRadialPoint m (fun j => (r j : ℝ)) q) -
          f (polySphereRadialPoint m (fun j => (r j : ℝ)) q)) := by
      simp only [map_sub, map_sum]
      exact (continuous_finsetSum _ fun k _ => hcg k).sub hcf
    have h1 := lintegral_norm_sq_eq_polySphereContinuousL2 (m := m) ⟨_, hce⟩
    have h2 := polySphereRadialClass_sum_sub (fun j => (r j : ℝ)) F hcg hcf hce
    have h3 : polySphereContinuousL2 m ⟨_, hce⟩ = ∑ k ∈ F,
        (polySphereMonogenicL2 m k).starProjection (v fun j => (r j : ℝ)) -
          v fun j => (r j : ℝ) := by
      refine h2.trans ?_
      rw [hv]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← polySphereRadialClassFn_eq, polySphereRadialClassFn_polyComponent hm f k hρpos]
      · rw [← polySphereRadialClassFn_eq]
    rw [h3] at h1
    exact h1
  simp only [hrw]
  have h0 : (0 : ENNReal) = ∫⁻ _ in polyRadiusSet V, (0 : ENNReal) ∂polyRadiusMeasure m := by
    simp
  rw [h0]
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => ENNReal.ofReal (4 * M ^ 2))
    (Eventually.of_forall fun F => ?_) (Eventually.of_forall fun F => ?_) ?_ ?_
  · refine (ENNReal.continuous_ofReal.comp_continuousOn ?_).aemeasurable
      (measurableSet_polyRadiusSet hVm)
    have hvr : ContinuousOn (fun r : Fin N → Ioi (0 : ℝ) => v fun j => (r j : ℝ))
        (polyRadiusSet V) := (hvc.mono hVW).comp hcoe.continuousOn hDr
    exact ((continuousOn_finsetSum _ fun k _ =>
      (polySphereMonogenicL2 m k).starProjection.continuous.comp_continuousOn hvr).sub
        hvr).norm.pow 2
  · filter_upwards [ae_restrict_mem (measurableSet_polyRadiusSet hVm)] with r hr
    refine ENNReal.ofReal_le_ofReal ((norm_sq_sum_starProjection_sub_le hm _ F).trans ?_)
    have := hM _ (hDr hr)
    have h0 := norm_nonneg (v fun j => (r j : ℝ))
    nlinarith
  · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (polyRadiusMeasure_polyRadiusSet_lt_top hV.isBounded).ne
  · refine Eventually.of_forall fun r => ?_
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_norm_sq_sum_starProjection_sub hm _)

end Convergence

/-- `D` is linear at points where the functions are differentiable. -/
theorem smoothDirac_sum_sub {n : ℕ} {ι : Type*} (F : Finset ι)
    {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hg : ∀ k, DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv n (g k y)) x)
    (hf : DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv n (f y)) x) :
    smoothDirac (fun y => ∑ k ∈ F, g k y - f y) x = ∑ k ∈ F, smoothDirac (g k) x -
      smoothDirac f x := by
  have hcoord : (fun y => euclideanCliffordCoordinateEquiv n (∑ k ∈ F, g k y - f y)) =
      fun y => ∑ k ∈ F, euclideanCliffordCoordinateEquiv n (g k y) -
        euclideanCliffordCoordinateEquiv n (f y) := funext fun y => by simp [map_sum, map_sub]
  have hsum : DifferentiableAt ℝ (fun y => ∑ k ∈ F, euclideanCliffordCoordinateEquiv n (g k y)) x :=
    DifferentiableAt.fun_sum fun k _ => hg k
  have hd : DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv n
      (∑ k ∈ F, g k y - f y)) x := by
    rw [hcoord]
    exact hsum.sub hf
  have hp : ∀ i, smoothPartial i (fun y => ∑ k ∈ F, g k y - f y) x =
      ∑ k ∈ F, smoothPartial i (g k) x - smoothPartial i f x := fun i => by
    rw [smoothPartial_eq_fderiv i hd, hcoord, fderiv_fun_sub hsum hf,
      fderiv_fun_sum fun k _ => hg k]
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      map_sub, map_sum, smoothPartial_eq_fderiv i (hg _), smoothPartial_eq_fderiv i hf]
  simp only [smoothDirac, hp, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

section Uniform

variable {N : ℕ} {m : Fin N → ℕ} (hm : ∀ j, 0 < m j)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
  (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
  (hD : ∀ x ∈ U, smoothDirac f x = 0)
  {W : Set (Fin N → ℝ)} (hW : IsOpen W) (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j)
  (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U)

include hU hf hD hW hpos hS in
/-- **`f = ∑_{(k)} Π_{(k)} f` uniformly on compact sets** ([DSS92, II.2.3.3, Theorem,
pp. 237–238]), `m_j ≥ 1`, `m ≥ 1`: for `f` of class `C¹` and monogenic on an open `U`
containing the products of spheres of radii in an open `W ⊆ (0, ∞)ᴺ`, `V ⊆ W` compact and `K`
compact in the interior of `Ω_V = {(ρ_1ω_1, …, ρ_Nω_N) : ρ ∈ V}`, the partial sums
`∑_{(k) ∈ F} Π_{(k)} f` (`polyComponent`) converge to `f` uniformly on `K`. By the mean-value
theorem on balls `B(x, δ) ⊆ Ω_V` the error at `x ∈ K` is at most `ε/2` plus a multiple of
`∫_{Ω_V} |∑_{(k) ∈ F} Π_{(k)} f − f|²`, which tends to `0`
(`tendsto_lintegral_polyDomain_partialSum`). -/
theorem tendstoUniformlyOn_polyComponent (hd : 0 < polyDim m) {V : Set (Fin N → ℝ)}
    (hV : IsCompact V) (hVW : V ⊆ W) {K : Set (EuclideanPoint (polyDim m))} (hK : IsCompact K)
    (hKV : K ⊆ interior (polyDomain m V)) :
    TendstoUniformlyOn (fun (F : Finset (Fin N → ℕ)) x => euclideanCliffordCoordinateEquiv
      (polyDim m) (∑ k ∈ F, polyComponent hm f k x))
      (fun x => euclideanCliffordCoordinateEquiv (polyDim m) (f x)) atTop K := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open isOpen_interior hKV
  obtain ⟨O, hOdef⟩ : ∃ O, O = U ∩ polyBlockRadiusSq m ⁻¹' polySqRadiusSet W := ⟨_, rfl⟩
  have hO : IsOpen O := hOdef ▸ hU.inter
    ((isOpen_polySqRadiusSet hW).preimage continuous_polyBlockRadiusSq)
  have hsub : polyDomain m V ⊆ O := fun x hx => by
    obtain ⟨ρ, hρ, q, rfl⟩ := exists_polySphereRadialPoint_eq_of_mem_polyDomain hx
    rw [hOdef]
    exact ⟨hS ρ (hVW hρ) q, mem_polyComponentDomain hpos (hVW hρ) q⟩
  have hcl : ∀ x ∈ K, euclideanClosedBall x δ ⊆ polyDomain m V := fun x hx y hy =>
    interior_subset (hδK (Metric.closedBall_subset_cthickening hx δ
      (by rw [Metric.mem_closedBall, dist_eq_norm]
          exact (norm_le_euclideanNorm _).trans hy)))
  -- the errors are `C¹` and monogenic on `O`
  have hRc : ∀ k, ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m)
      (polyComponent hm f k y)) O := fun k => hOdef ▸
    (contDiffOn_polyComponent hU hf hW hS).mono inter_subset_right
  have hfO : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) O :=
    hOdef ▸ hf.mono inter_subset_left
  have hgc : ∀ F : Finset (Fin N → ℕ), CliffordContDiffOn 1
      (fun y => ∑ k ∈ F, polyComponent hm f k y - f y) O := fun F => by
    unfold CliffordContDiffOn cliffordCoordinates
    simp only [map_sub, map_sum]
    exact (ContDiffOn.sum fun k _ => hRc k).sub hfO
  have hgD : ∀ F : Finset (Fin N → ℕ), EqOn
      (smoothDirac fun y => ∑ k ∈ F, polyComponent hm f k y - f y) 0 O := fun F x hx => by
    have hdiff : ∀ k, DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv (polyDim m)
        (polyComponent hm f k y)) x := fun k =>
      ((hRc k).contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
    rw [smoothDirac_sum_sub F hdiff ((hfO.contDiffAt (hO.mem_nhds hx)).differentiableAt
      one_ne_zero)]
    have hxU : x ∈ U := by rw [hOdef] at hx; exact hx.1
    have hxR : x ∈ polyBlockRadiusSq m ⁻¹' polySqRadiusSet W := by rw [hOdef] at hx; exact hx.2
    obtain ⟨q, hq⟩ := exists_polySphereRadialPoint_eq hxR.1
    have hk : ∀ k, smoothDirac (polyComponent hm f k) x = 0 := fun k => by
      rw [← hq]
      exact smoothDirac_polyComponent_eq_zero hm hU hf hD hW hpos hS k hxR.2 q
    simp [hk, hD x hxU]
  -- the constants of the mean-value bound
  set σ := (sphereMeasure (polyDim m)).real univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos hd
  set A := ((polyDim m : ℕ) : ℝ) / (δ ^ polyDim m * σ)
  have hA : 0 < A := by positivity
  have hvol : ∀ x, volume.real (euclideanBall x δ) = σ * δ ^ polyDim m / polyDim m :=
    fun x => volume_real_euclideanBall hd x hδ.le
  have hAvol : ∀ x, A * volume.real (euclideanBall x δ) = 1 := fun x => by
    rw [hvol]
    have : (0 : ℝ) < polyDim m := by exact_mod_cast hd
    simp only [A]
    field_simp
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  set ε := η / 2
  have hε : 0 < ε := by positivity
  have hlim := tendsto_lintegral_polyDomain_partialSum hm hU hf hW hpos hS hV hVW
  have hc : 0 < ε * (2 * ε) / A := by positivity
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (ENNReal.ofReal (ε * (2 * ε) / A))
    (by simp [hc])] with F hF x hx
  set g := fun y => ∑ k ∈ F, polyComponent hm f k y - f y
  have hbound := norm_cliffordCoordinates_le_of_smoothDirac_eq_zero hd hO (hgc F) (hgD F) hδ
    ((hcl x hx).trans hsub) hε
  -- the ball integral is at most the integral over `Ω_V`
  obtain ⟨L, hL⟩ : ∃ L, L = ∫⁻ y in polyDomain m V, ENNReal.ofReal
      (‖cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv
        (polyDim m) (∑ k ∈ F, polyComponent hm f k y - f y))‖ ^ 2) := ⟨_, rfl⟩
  rw [← hL] at hF
  have hLtop : L ≠ ⊤ := (hF.trans_lt ENNReal.ofReal_lt_top).ne
  have hball : ∫ y in euclideanBall x δ, ‖cliffordCoordinates g y‖ ^ 2 ≤ L.toReal := by
    have hcont : ContinuousOn (cliffordCoordinates g) (euclideanClosedBall x δ) :=
      (hgc F).continuousOn.mono ((hcl x hx).trans hsub)
    have hint : IntegrableOn (fun y => ‖cliffordCoordinates g y‖ ^ 2) (euclideanBall x δ) :=
      ((hcont.norm.pow 2).integrableOn_compact (isCompact_euclideanClosedBall x δ)).mono_set
        (euclideanBall_subset_euclideanClosedBall x δ)
    rw [← ENNReal.ofReal_le_iff_le_toReal hLtop, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => sq_nonneg _), hL]
    refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_norm_cliffordCoordinatesEuclideanEquiv _) 2)).trans
      (lintegral_mono_set ((euclideanBall_subset_euclideanClosedBall x δ).trans (hcl x hx)))
  have hLsmall : L.toReal ≤ ε * (2 * ε) / A :=
    ENNReal.toReal_le_of_le_ofReal hc.le hF
  have hgx : euclideanCliffordCoordinateEquiv (polyDim m) (f x) -
      euclideanCliffordCoordinateEquiv (polyDim m) (∑ k ∈ F, polyComponent hm f k x) =
      -cliffordCoordinates g x := by
    simp only [g, cliffordCoordinates, map_sub, neg_sub]
  rw [dist_eq_norm, hgx, norm_neg]
  calc ‖cliffordCoordinates g x‖
      ≤ A * (ε / 2 * volume.real (euclideanBall x δ) +
        (2 * ε)⁻¹ * ∫ y in euclideanBall x δ, ‖cliffordCoordinates g y‖ ^ 2) := hbound
    _ = ε / 2 * (A * volume.real (euclideanBall x δ)) +
        A * (2 * ε)⁻¹ * ∫ y in euclideanBall x δ, ‖cliffordCoordinates g y‖ ^ 2 := by ring
    _ ≤ ε / 2 * 1 + A * (2 * ε)⁻¹ * (ε * (2 * ε) / A) := by
        rw [hAvol]
        gcongr
        exact hball.trans hLsmall
    _ = ε / 2 + ε := by field_simp
    _ < η := by simp only [ε]; linarith

theorem continuous_polyRadius : Continuous (polyRadius m) := by
  refine continuous_pi fun j => continuous_euclideanNorm.comp ?_
  have h : (fun x : EuclideanPoint (polyDim m) => polyBlockPoint m x j) =
      fun x r => x (polyIndex m j r) := by
    funext x r
    have := polyFlattenEquiv_polyIndex m ((polyFlattenEquiv m).symm x) j r
    rw [MeasurableEquiv.apply_symm_apply] at this
    exact this.symm
  rw [h]
  exact continuous_pi fun r => continuous_apply _

theorem isOpen_polyDomain {O : Set (Fin N → ℝ)} (hO : IsOpen O) : IsOpen (polyDomain m O) := by
  have h : polyDomain m O = polyRadius m ⁻¹' ({ρ | ∀ j, 0 < ρ j} ∩ O) := by
    ext x
    simp [polyDomain]
  rw [h]
  refine IsOpen.preimage continuous_polyRadius (IsOpen.inter ?_ hO)
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

include hU hf hD hW hpos hS in
/-- **`f = ∑_{(k)} Π_{(k)} f` locally uniformly on `Ω_W`** ([DSS92, II.2.3.3, Theorem,
pp. 237–238]), `m_j ≥ 1`, `m ≥ 1`: for `f` of class `C¹` and monogenic on an open `U` containing
the products of spheres of radii in an open `W ⊆ (0, ∞)ᴺ`, the partial sums of the monogenic
components converge to `f` uniformly on every compact subset of
`Ω_W = {x : |x_j| > 0, (|x_1|, …, |x_N|) ∈ W}`. -/
theorem tendstoLocallyUniformlyOn_polyComponent (hd : 0 < polyDim m) :
    TendstoLocallyUniformlyOn (fun (F : Finset (Fin N → ℕ)) x => euclideanCliffordCoordinateEquiv
      (polyDim m) (∑ k ∈ F, polyComponent hm f k x))
      (fun x => euclideanCliffordCoordinateEquiv (polyDim m) (f x)) atTop (polyDomain m W) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_polyDomain hW)]
  intro K hKW hK
  have hR : IsCompact (polyRadius m '' K) := hK.image continuous_polyRadius
  have hRW : polyRadius m '' K ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hKW hx).2
  obtain ⟨δ, hδ, hδW⟩ := hR.exists_cthickening_subset_open hW hRW
  refine tendstoUniformlyOn_polyComponent hm hU hf hD hW hpos hS hd hR.cthickening hδW hK ?_
  have hsubV : polyDomain m (Metric.thickening δ (polyRadius m '' K)) ⊆
      polyDomain m (Metric.cthickening δ (polyRadius m '' K)) := fun y hy =>
    ⟨hy.1, Metric.thickening_subset_cthickening _ _ hy.2⟩
  have hint := interior_maximal hsubV (isOpen_polyDomain Metric.isOpen_thickening)
  exact fun x hx => hint ⟨(hKW hx).1, Metric.self_subset_thickening hδ _ ⟨x, hx, rfl⟩⟩

end Uniform

/-! ## For monogenic functions in the library's sense -/

section Monogenic

variable {N : ℕ} {m : Fin N → ℕ}

/-- **The Theorem of II.2.3.3 for monogenic `f`** ([DSS92, II.2.3.3, Theorem, pp. 237–238]),
`m_j ≥ 1`, `m ≥ 1`: for `f` monogenic (`SmoothMonogenicOnNhd`) on an open `U` containing the
products of spheres with radii in an open `W ⊆ (0, ∞)ᴺ`, every component `Π_{(k)} f`
(`polyComponent`) is monogenic on those products, and `f = ∑_{(k)} Π_{(k)} f` uniformly on every
compact subset of `Ω_W`. -/
theorem polyComponent_of_smoothMonogenicOnNhd (hm : ∀ j, 0 < m j) (hd : 0 < polyDim m)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U) (hfm : SmoothMonogenicOnNhd f U)
    {W : Set (Fin N → ℝ)} (hW : IsOpen W) (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j)
    (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U) :
    (∀ k, ∀ ρ ∈ W, ∀ q, smoothDirac (polyComponent hm f k) (polySphereRadialPoint m ρ q) = 0) ∧
      TendstoLocallyUniformlyOn (fun (F : Finset (Fin N → ℕ)) x =>
        euclideanCliffordCoordinateEquiv (polyDim m) (∑ k ∈ F, polyComponent hm f k x))
        (fun x => euclideanCliffordCoordinateEquiv (polyDim m) (f x)) atTop
        (polyDomain m W) := by
  obtain ⟨hsm, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hfm
  have hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U :=
    hsm.of_le (by exact_mod_cast le_top)
  exact ⟨fun k ρ hρ q => smoothDirac_polyComponent_eq_zero hm hU hf (fun x hx => hD hx) hW hpos
    hS k hρ q, tendstoLocallyUniformlyOn_polyComponent hm hU hf (fun x hx => hD hx) hW hpos hS hd⟩

end Monogenic

end CliffordAnalysis

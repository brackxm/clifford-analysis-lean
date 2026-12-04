/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SliceOrthogonality
public import CliffordAnalysis.GeneralizedTaylor.AxisGlue

/-!
# `f_k` is the projection `D(k)` on each sphere `{(ρω, y)}`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on `Ω`: [DSS92, II.5.2,
Definition 5.2.1, p. 269] defines `f_k = D(k) f` by applying, for `(ρ, y)` fixed, the projection
of `L₂(S^{a−1})` onto spherical degree `k` to `ω ↦ f(ρω, y)`. On every sphere `{(ρω, y)}` that lies
in an axis ball of `Ω`, the `f_k` of `GeneralizedTaylor/AxisGlue.lean` is that projection:
`f_k(ρ ·, y)` is a uniform limit of restrictions of polynomials of `T_k`, and `f − f_k` is
orthogonal to all of them. This is the agreement of the two definitions on the axis region.

* `tendsto_integral_of_tendstoUniformly`, `tendstoUniformly_clm_apply` — integrals on a compact
  space pass to uniform limits, which continuous families of operators keep.
* `xSpherePoint`, `xSpherePairing` — the point `(ρω, y)` and the pairing
  `v ↦ [P̄(ρω, y) v]` with a polynomial.
* `axisTaylorPartialSum` — the partial sums `P_N` of the Taylor series of `f` at `c`.
* `tendstoUniformly_blockProjection_axisTaylorPartialSum` — on such a sphere,
  `f_j^{(c)} = lim_N Π(j) P_N` uniformly.
* `integral_conj_mul_generalizedTaylorFunctionAt_eq_zero` — `f_j^{(c)} ⊥ T_k` on the sphere,
  `j ≠ k` (`integral_conj_mul_blockProjection_eq_zero` in the limit).
* `integral_conj_mul_sub_generalizedTaylorFunctionAt_eq_zero` — **`f − f_k^{(c)} ⊥ T_k`** on the
  sphere, from `f = ∑_j f_j^{(c)}` uniformly there.
* `generalizedTaylorFunctionOn_isSphereProjection` — **the glued `f_k` is `D(k) f`** on every
  sphere `{(ρω, y)}` inside an axis ball of `Ω`.
* `eq_of_isSphereProjection`, `eq_generalizedTaylorFunctionOn_of_isSphereProjection` — **the
  characterization determines `D(k) f`**: a continuous `g` on the sphere, a uniform limit of
  restrictions of `T_k` with `f − g ⊥ T_k`, is `f_k` there (`∫ [ḡ' g']₀ = 0` for the difference).
* helper: `tendstoUniformly_sub_of_tendstoUniformly`.

## Deviations from the source

The projection `D(k)` itself is not constructed as an operator on `L₂(S^{a−1}; Cl_{0,a+b})`; it is
characterized: an element of the closure of the restrictions of `T_k` with `f − f_k` orthogonal to
them, which determines it among continuous functions (`eq_of_isSphereProjection`). On spheres of `Ω`
outside its axis region, `f_k` is not constructed here, and its monogenicity there is not proved.
Values in coordinates; the pairing is Clifford-valued.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Limits of integrals on a compact space -/

/-- Integrals of continuous functions on a compact space converge under uniform convergence. -/
theorem tendsto_integral_of_tendstoUniformly {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopologyEither X E]
    {F : ℕ → X → E} {f : X → E} (hF : ∀ n, Continuous (F n)) (h : TendstoUniformly F f atTop) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hf : Continuous f := h.continuous (Eventually.of_forall hF).frequently
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C + 1)
    (Eventually.of_forall fun n => (hF n).aestronglyMeasurable) ?_ (integrable_const _)
    (Eventually.of_forall fun x => h.tendsto_at x)
  filter_upwards [Metric.tendstoUniformly_iff.1 h 1 one_pos] with n hn
  refine Eventually.of_forall fun x => ?_
  have h1 := hn x
  rw [dist_eq_norm] at h1
  have h2 := hC x (Set.mem_univ x)
  calc ‖F n x‖ = ‖f x - (f x - F n x)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖f x‖ + ‖f x - F n x‖ := norm_sub_le _ _
    _ ≤ C + 1 := by linarith

/-- Uniform convergence is kept by a continuous family of bounded operators on a compact space. -/
theorem tendstoUniformly_clm_apply {X E E' : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {L : X → E →L[ℝ] E'} (hL : Continuous L) {F : ℕ → X → E} {f : X → E}
    (h : TendstoUniformly F f atTop) :
    TendstoUniformly (fun n x => L x (F n x)) (fun x => L x (f x)) atTop := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
  set M' := max M 0
  have hM' : ∀ x, ‖L x‖ ≤ M' := fun x => (hM x (Set.mem_univ x)).trans (le_max_left _ _)
  have hM0 : 0 ≤ M' := le_max_right _ _
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  have hδ : 0 < ε / (M' + 1) := div_pos hε (by linarith)
  filter_upwards [h _ hδ] with n hn x
  have h1 := hn x
  rw [dist_eq_norm] at h1 ⊢
  rw [← map_sub]
  calc ‖L x (f x - F n x)‖ ≤ ‖L x‖ * ‖f x - F n x‖ := (L x).le_opNorm _
    _ ≤ M' * (ε / (M' + 1)) :=
        mul_le_mul (hM' x) h1.le (norm_nonneg _) hM0
    _ < (M' + 1) * (ε / (M' + 1)) := by
        exact mul_lt_mul_of_pos_right (by linarith) hδ
    _ = ε := by field_simp

/-- Uniform limits of differences. -/
theorem tendstoUniformly_sub_of_tendstoUniformly {X E : Type*} [NormedAddCommGroup E]
    {F G : ℕ → X → E} {f g : X → E} (hF : TendstoUniformly F f atTop)
    (hG : TendstoUniformly G g atTop) :
    TendstoUniformly (fun n x => F n x - G n x) (fun x => f x - g x) atTop := by
  rw [Metric.tendstoUniformly_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF _ (half_pos hε), hG _ (half_pos hε)] with n h1 h2 x
  calc dist (f x - g x) (F n x - G n x) ≤ dist (f x) (F n x) + dist (g x) (G n x) :=
        dist_sub_sub_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h1 x) (h2 x)
    _ = ε := add_halves ε

/-! ## The spheres `{(ρω, y)}` -/

variable {a b : ℕ}

/-- The point `(ρω, y)`. -/
def xSpherePoint (ρ : ℝ) (y : EuclideanPoint b) (ω : unitSphere a) : EuclideanPoint (a + b) :=
  Fin.append (ρ • euclideanSpaceEquiv a ω) y

theorem continuous_xSpherePoint (ρ : ℝ) (y : EuclideanPoint b) :
    Continuous (xSpherePoint (a := a) ρ y) := by
  refine continuous_pi fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [xSpherePoint, Fin.append_left]
    exact continuous_const.mul ((continuous_apply i).comp ((euclideanSpaceEquiv a).continuous.comp
      continuous_subtype_val))
  · simp only [xSpherePoint, Fin.append_right]
    exact continuous_const

/-- The pairing `v ↦ [P̄(ρω, y) v]` with a polynomial, as a continuous family of operators. -/
def xSpherePairing (P : CliffordPolynomial (a + b)) (ρ : ℝ) (y : EuclideanPoint b)
    (ω : unitSphere a) : EuclideanCliffordCoordinates (a + b) →L[ℝ]
      EuclideanCliffordCoordinates (a + b) :=
  cliffordCoordinateMul (euclideanCliffordCoordinateEquiv (a + b)
    (cliffordConj (cliffordPolynomialRealize (a + b) P (xSpherePoint ρ y ω))))

theorem continuous_xSpherePairing (P : CliffordPolynomial (a + b)) (ρ : ℝ)
    (y : EuclideanPoint b) : Continuous (xSpherePairing (a := a) P ρ y) := by
  have hmul : Continuous (cliffordCoordinateMul (n := a + b)) :=
    LinearMap.continuous_of_finiteDimensional _
  have hP := (cliffordPolynomialRealize_smooth P).continuous
  have hconj : Continuous fun ω : unitSphere a => euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) P (xSpherePoint ρ y ω))) := by
    refine ((cliffordConjCoordinates (a + b)).continuous.comp
      (hP.comp (continuous_xSpherePoint ρ y))).congr fun ω => ?_
    simp [cliffordConjCoordinates_apply]
  exact hmul.comp hconj

theorem xSpherePairing_apply (P : CliffordPolynomial (a + b)) (ρ : ℝ) (y : EuclideanPoint b)
    (ω : unitSphere a) (v : EuclideanCliffordAlgebra (a + b)) :
    xSpherePairing P ρ y ω (euclideanCliffordCoordinateEquiv (a + b) v) =
      euclideanCliffordCoordinateEquiv (a + b)
        (cliffordConj (cliffordPolynomialRealize (a + b) P (xSpherePoint ρ y ω)) * v) := by
  rw [xSpherePairing, cliffordCoordinateMul_apply]

/-! ## `f_k` on the spheres `{(ρω, y)}` inside an axis ball -/

/-- The partial sums of the Taylor series of `f` at `c`, as polynomials: `P_N(x) = ∑_{d<N}
f_d^{(c)}(x − c)`. -/
def axisTaylorPartialSum (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b))
    (c : EuclideanPoint (a + b)) (N : ℕ) : CliffordPolynomial (a + b) :=
  polynomialTranslate (-c) (∑ d ∈ Finset.range N, taylorPolynomial (fun z => f (z + c)) 0 d)

section Sphere

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {c : EuclideanPoint (a + b)}
  (hc : ∀ i ∈ firstBlock a b, c i = 0) {R : ℝ}
  (hB : ball ((euclideanSpaceEquiv (a + b)).symm c) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
  {ρ : ℝ} {y : EuclideanPoint b}
  (hS : ∀ ω : unitSphere a, (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) ∈
    ball ((euclideanSpaceEquiv (a + b)).symm c) R)
include ha hb hΩ hf hD hc hB hS

/-- **On a sphere `{(ρω, y)}` inside an axis ball `B(c, R)`, `f_j^{(c)}` is the uniform limit of
`Π(j) P_N`**, `P_N` the partial sums of the Taylor series of `f` at `c`, in coordinates. -/
theorem tendstoUniformly_blockProjection_axisTaylorPartialSum (j : ℕ) :
    TendstoUniformly (fun N ω => euclideanCliffordCoordinateEquiv (a + b)
        (cliffordPolynomialRealize (a + b)
          (blockProjection (twoBlocks a b) 0 j (axisTaylorPartialSum f c N)) (xSpherePoint ρ y ω)))
      (fun ω => euclideanCliffordCoordinateEquiv (a + b)
        (generalizedTaylorFunctionAt f c j (xSpherePoint ρ y ω))) atTop := by
  obtain ⟨hF, hFD⟩ := monogenic_comp_add hf hD c
  have hconv := tendstoLocallyUniformlyOn_generalizedTaylorFunction ha hb (isOpen_preimage_add hΩ c)
    hF hFD (ball_zero_subset_preimage_add hB) j
  have hφ : Continuous fun ω : unitSphere a =>
      (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) -
        (euclideanSpaceEquiv (a + b)).symm c :=
    ((euclideanSpaceEquiv (a + b)).symm.continuous.comp (continuous_xSpherePoint ρ y)).sub
      continuous_const
  have hmaps : Set.MapsTo (fun ω : unitSphere a =>
      (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) -
        (euclideanSpaceEquiv (a + b)).symm c) Set.univ (ball 0 R) := fun ω _ => by
    have := hS ω
    rwa [mem_ball, dist_eq_norm, ← mem_ball_zero_iff] at this
  have h2 := hconv.comp _ hmaps hφ.continuousOn
  have h3 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 h2 Set.univ
    subset_rfl isCompact_univ
  rw [tendstoUniformlyOn_univ] at h3
  have hneg : ∀ i ∈ firstBlock a b, (-c) i = 0 := fun i hi => by simp [hc i hi]
  convert h3 using 1
  · funext N ω
    simp only [Function.comp_apply, axisTaylorPartialSum]
    rw [blockProjection_polynomialTranslate ha hb hneg,
      cliffordPolynomialRealize_polynomialTranslate, map_sum, map_sum, Finset.sum_apply, map_sum]
    simp [cliffordCoordinatesL2, cliffordCoordinates, ← sub_eq_add_neg]
  · funext ω
    simp [generalizedTaylorFunctionAt, cliffordCoordinatesL2, cliffordCoordinates]

omit hc hS in
theorem continuous_generalizedTaylorFunctionAt_xSpherePoint (hS : ∀ ω : unitSphere a,
    (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) ∈
      ball ((euclideanSpaceEquiv (a + b)).symm c) R) (j : ℕ) :
    Continuous fun ω : unitSphere a => euclideanCliffordCoordinateEquiv (a + b)
      (generalizedTaylorFunctionAt f c j (xSpherePoint ρ y ω)) := by
  have h := (generalizedTaylorFunctionAt_monogenic ha hb hΩ hf hD hB j).1.continuousOn
  exact h.comp_continuous (continuous_xSpherePoint ρ y) fun ω => hS ω

/-- **`f_j^{(c)} ⊥ T_k` on the sphere**, `j ≠ k`: `∫ (Π(k)Q)(ρω, y)‾ f_j^{(c)}(ρω, y) dσ(ω) = 0`. -/
theorem integral_conj_mul_generalizedTaylorFunctionAt_eq_zero {j k : ℕ} (hjk : j ≠ k)
    (Q : CliffordPolynomial (a + b)) :
    ∫ ω, euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
        (xSpherePoint ρ y ω)) * generalizedTaylorFunctionAt f c j (xSpherePoint ρ y ω))
      ∂sphereMeasure a = 0 := by
  set L := xSpherePairing (a := a) (blockProjection (twoBlocks a b) 0 k Q) ρ y
  have hL := continuous_xSpherePairing (a := a) (blockProjection (twoBlocks a b) 0 k Q) ρ y
  have hU := tendstoUniformly_clm_apply hL
    (tendstoUniformly_blockProjection_axisTaylorPartialSum ha hb hΩ hf hD hc hB hS j)
  have hcont : ∀ N, Continuous fun ω : unitSphere a => L ω (euclideanCliffordCoordinateEquiv (a + b)
      (cliffordPolynomialRealize (a + b)
        (blockProjection (twoBlocks a b) 0 j (axisTaylorPartialSum f c N)) (xSpherePoint ρ y ω))) :=
    fun N => hL.clm_apply (((cliffordPolynomialRealize_smooth _).continuous).comp
      (continuous_xSpherePoint ρ y))
  have hT := tendsto_integral_of_tendstoUniformly (μ := sphereMeasure a) hcont hU
  have hzero : ∀ N, ∫ ω, L ω (euclideanCliffordCoordinateEquiv (a + b)
      (cliffordPolynomialRealize (a + b)
        (blockProjection (twoBlocks a b) 0 j (axisTaylorPartialSum f c N)) (xSpherePoint ρ y ω)))
      ∂sphereMeasure a = 0 := fun N => by
    simp only [L, xSpherePairing_apply]
    exact integral_conj_mul_blockProjection_eq_zero ha hb (Ne.symm hjk) Q _ ρ y
  simp only [hzero] at hT
  simp only [xSpherePairing_apply] at hT
  exact (tendsto_nhds_unique hT tendsto_const_nhds)

/-- **`f − f_k^{(c)} ⊥ T_k` on every sphere `{(ρω, y)}` inside an axis ball** ([DSS92, II.5.2,
Definition 5.2.1, p. 269]): `∫_{S^{a−1}} G(ρω, y)‾ (f − f_k^{(c)})(ρω, y) dσ(ω) = 0` for every
polynomial `G = Π(k) Q` of `T_k`; with `tendstoUniformly_blockProjection_axisTaylorPartialSum`,
`f_k^{(c)}(ρ ·, y)` is the orthogonal projection of `f(ρ ·, y)` onto the closure of the
restrictions of `T_k`, the source's `D(k) f` for `(ρ, y)` fixed. -/
theorem integral_conj_mul_sub_generalizedTaylorFunctionAt_eq_zero (k : ℕ)
    (Q : CliffordPolynomial (a + b)) :
    ∫ ω, euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
        (xSpherePoint ρ y ω)) *
        (f (xSpherePoint ρ y ω) - generalizedTaylorFunctionAt f c k (xSpherePoint ρ y ω)))
      ∂sphereMeasure a = 0 := by
  set L := xSpherePairing (a := a) (blockProjection (twoBlocks a b) 0 k Q) ρ y
  have hL := continuous_xSpherePairing (a := a) (blockProjection (twoBlocks a b) 0 k Q) ρ y
  have hψ : Continuous fun ω : unitSphere a =>
      (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) :=
    (euclideanSpaceEquiv (a + b)).symm.continuous.comp (continuous_xSpherePoint ρ y)
  have h2 := (tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionAt ha hb hΩ hf hD hB).comp _
    (show Set.MapsTo _ Set.univ _ from fun ω _ => hS ω) hψ.continuousOn
  have h3 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 h2 Set.univ
    subset_rfl isCompact_univ
  rw [tendstoUniformlyOn_univ] at h3
  have hcj := fun j => continuous_generalizedTaylorFunctionAt_xSpherePoint ha hb hΩ hf hD hB hS j
  have h4 := tendstoUniformly_clm_apply hL h3
  have hcont : ∀ N, Continuous fun ω : unitSphere a => L ω
      (∑ j ∈ Finset.range N, cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c j)
        ((euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω))) := fun N => by
    refine hL.clm_apply (continuous_finsetSum _ fun j _ => ?_)
    refine (hcj j).congr fun ω => ?_
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  have hT := tendsto_integral_of_tendstoUniformly (μ := sphereMeasure a) hcont h4
  have hint : ∀ j, Integrable (fun ω : unitSphere a => L ω (euclideanCliffordCoordinateEquiv
      (a + b) (generalizedTaylorFunctionAt f c j (xSpherePoint ρ y ω)))) (sphereMeasure a) :=
    fun j => (hL.clm_apply (hcj j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hval : ∀ N, k < N → ∫ ω, L ω
      (∑ j ∈ Finset.range N, cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c j)
        ((euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω))) ∂sphereMeasure a =
      ∫ ω, L ω (euclideanCliffordCoordinateEquiv (a + b)
        (generalizedTaylorFunctionAt f c k (xSpherePoint ρ y ω))) ∂sphereMeasure a := fun N hN => by
    have hk : k ∈ Finset.range N := Finset.mem_range.2 hN
    have hpt : ∀ ω : unitSphere a, L ω
        (∑ j ∈ Finset.range N, cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c j)
          ((euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω))) =
        ∑ j ∈ (Finset.range N).erase k, L ω (euclideanCliffordCoordinateEquiv (a + b)
          (generalizedTaylorFunctionAt f c j (xSpherePoint ρ y ω))) +
        L ω (euclideanCliffordCoordinateEquiv (a + b)
          (generalizedTaylorFunctionAt f c k (xSpherePoint ρ y ω))) := fun ω => by
      rw [← Finset.sum_erase_add _ _ hk, map_add, map_sum]
      simp [cliffordCoordinatesL2, cliffordCoordinates]
    simp only [hpt]
    rw [integral_add (integrable_finsetSum _ fun j _ => hint j) (hint k),
      integral_finsetSum _ fun j _ => hint j, Finset.sum_eq_zero fun j hj => ?_, zero_add]
    simp only [L, xSpherePairing_apply]
    exact integral_conj_mul_generalizedTaylorFunctionAt_eq_zero ha hb hΩ hf hD hc hB hS
      (Finset.ne_of_mem_erase hj) Q
  have hlim := tendsto_nhds_unique hT (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop k] with N hN
    exact (hval N hN).symm))
  have hf' : Integrable (fun ω : unitSphere a => L ω (cliffordCoordinatesL2 f
      ((euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω)))) (sphereMeasure a) := by
    refine (hL.clm_apply ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := hf.continuousOn.comp_continuous (continuous_xSpherePoint ρ y) fun ω => by
      simpa using hB (hS ω)
    refine h.congr fun ω => ?_
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  have hsub : ∀ ω : unitSphere a, euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
        (xSpherePoint ρ y ω)) *
        (f (xSpherePoint ρ y ω) - generalizedTaylorFunctionAt f c k (xSpherePoint ρ y ω))) =
      L ω (cliffordCoordinatesL2 f ((euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω))) -
        L ω (euclideanCliffordCoordinateEquiv (a + b)
          (generalizedTaylorFunctionAt f c k (xSpherePoint ρ y ω))) := fun ω => by
    simp only [L, cliffordCoordinatesL2, cliffordCoordinates,
      ContinuousLinearEquiv.apply_symm_apply, xSpherePairing_apply, mul_sub, map_sub]
  simp only [hsub]
  rw [integral_sub hf' (hint k)]
  exact sub_eq_zero.2 hlim

end Sphere

section Glued

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {c : EuclideanPoint (a + b)} {R : ℝ}
  (hcR : IsAxisBallIn Ω c R) {ρ : ℝ} {y : EuclideanPoint b}
  (hS : ∀ ω : unitSphere a, (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) ∈
    ball ((euclideanSpaceEquiv (a + b)).symm c) R)
include ha hb hΩ hf hD hcR hS

/-- **The glued `f_k` is `D(k) f` on every sphere `{(ρω, y)}` inside an axis ball of `Ω`**
([DSS92, II.5.2, Definition 5.2.1, p. 269]): (i) `f_k(ρ ·, y)` is the uniform limit on the sphere
of the polynomials `Π(k) P_N` of `T_k`, and (ii) `f − f_k ⊥ T_k` there:
`∫_{S^{a−1}} G(ρω, y)‾ (f − f_k)(ρω, y) dσ(ω) = 0` for every `G = Π(k) Q`. So `f_k(ρ ·, y)` is the
orthogonal projection of `f(ρ ·, y)` onto the closure of the restrictions of `T_k`. -/
theorem generalizedTaylorFunctionOn_isSphereProjection (k : ℕ) :
    TendstoUniformly (fun N ω => euclideanCliffordCoordinateEquiv (a + b)
        (cliffordPolynomialRealize (a + b)
          (blockProjection (twoBlocks a b) 0 k (axisTaylorPartialSum f c N)) (xSpherePoint ρ y ω)))
      (fun ω => euclideanCliffordCoordinateEquiv (a + b)
        (generalizedTaylorFunctionOn Ω f k (xSpherePoint ρ y ω))) atTop ∧
    ∀ Q : CliffordPolynomial (a + b), ∫ ω, euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
        (xSpherePoint ρ y ω)) *
        (f (xSpherePoint ρ y ω) - generalizedTaylorFunctionOn Ω f k (xSpherePoint ρ y ω)))
      ∂sphereMeasure a = 0 := by
  have heq : ∀ ω : unitSphere a, generalizedTaylorFunctionOn Ω f k (xSpherePoint ρ y ω) =
      generalizedTaylorFunctionAt f c k (xSpherePoint ρ y ω) := fun ω =>
    generalizedTaylorFunctionOn_eqOn ha hb hΩ hf hD hcR k (hS ω)
  simp only [heq]
  exact ⟨tendstoUniformly_blockProjection_axisTaylorPartialSum ha hb hΩ hf hD hcR.1 hcR.2 hS k,
    integral_conj_mul_sub_generalizedTaylorFunctionAt_eq_zero ha hb hΩ hf hD hcR.1 hcR.2 hS k⟩

end Glued

/-! ## The characterization determines `D(k) f` -/

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- **The projection is unique**: on a sphere `{(ρω, y)}`, two continuous `g₁`, `g₂`, each a
uniform limit of restrictions of polynomials of `T_k` and each with `h − gᵢ ⊥ T_k` for a continuous
`h`, coincide — the characterization of `generalizedTaylorFunctionOn_isSphereProjection` determines
`D(k) h` ([DSS92, II.5.2, Definition 5.2.1, p. 269]). -/
theorem eq_of_isSphereProjection {k : ℕ} {ρ : ℝ} {y : EuclideanPoint b}
    {h g₁ g₂ : unitSphere a → EuclideanCliffordAlgebra (a + b)}
    (hh : Continuous fun ω => euclideanCliffordCoordinateEquiv (a + b) (h ω))
    {Q₁ Q₂ : ℕ → CliffordPolynomial (a + b)}
    (h₁ : TendstoUniformly (fun N ω => euclideanCliffordCoordinateEquiv (a + b)
        (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (Q₁ N))
          (xSpherePoint ρ y ω))) (fun ω => euclideanCliffordCoordinateEquiv (a + b) (g₁ ω)) atTop)
    (h₂ : TendstoUniformly (fun N ω => euclideanCliffordCoordinateEquiv (a + b)
        (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (Q₂ N))
          (xSpherePoint ρ y ω))) (fun ω => euclideanCliffordCoordinateEquiv (a + b) (g₂ ω)) atTop)
    (o₁ : ∀ Q : CliffordPolynomial (a + b), ∫ ω, euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
        (xSpherePoint ρ y ω)) * (h ω - g₁ ω)) ∂sphereMeasure a = 0)
    (o₂ : ∀ Q : CliffordPolynomial (a + b), ∫ ω, euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
        (xSpherePoint ρ y ω)) * (h ω - g₂ ω)) ∂sphereMeasure a = 0) :
    g₁ = g₂ := by
  have hP : ∀ (Q : ℕ → CliffordPolynomial (a + b)) N, Continuous fun ω : unitSphere a =>
      𝔈 (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (Q N))
        (xSpherePoint ρ y ω)) := fun Q N =>
    (cliffordPolynomialRealize_smooth _).continuous.comp (continuous_xSpherePoint ρ y)
  have hg₁ : Continuous fun ω => 𝔈 (g₁ ω) := h₁.continuous (Eventually.of_forall (hP Q₁)).frequently
  have hg₂ : Continuous fun ω => 𝔈 (g₂ ω) := h₂.continuous (Eventually.of_forall (hP Q₂)).frequently
  -- the difference `d = g₁ − g₂`
  set d : unitSphere a → EuclideanCliffordCoordinates (a + b) := fun ω => 𝔈 (g₁ ω) - 𝔈 (g₂ ω)
  have hd : Continuous d := hg₁.sub hg₂
  -- `d ⊥ T_k`
  have hint : ∀ (G : CliffordPolynomial (a + b))
      (u : unitSphere a → EuclideanCliffordAlgebra (a + b)),
      Continuous (fun ω => 𝔈 (u ω)) → Integrable (fun ω => 𝔈 (cliffordConj
        (cliffordPolynomialRealize (a + b) G (xSpherePoint ρ y ω)) * u ω)) (sphereMeasure a) := by
    intro G u hu
    refine (((continuous_xSpherePairing G ρ y).clm_apply hu).congr fun ω => ?_
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [xSpherePairing_apply]
  have hperp : ∀ Q : CliffordPolynomial (a + b), ∫ ω, xSpherePairing
      (blockProjection (twoBlocks a b) 0 k Q) ρ y ω (d ω) ∂sphereMeasure a = 0 := fun Q => by
    have hsub : ∀ ω, xSpherePairing (blockProjection (twoBlocks a b) 0 k Q) ρ y ω (d ω) =
        𝔈 (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
          (xSpherePoint ρ y ω)) * (h ω - g₂ ω)) -
        𝔈 (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q)
          (xSpherePoint ρ y ω)) * (h ω - g₁ ω)) := fun ω => by
      simp only [d, map_sub, xSpherePairing_apply, mul_sub]
      abel
    simp only [hsub]
    rw [integral_sub (hint _ _ (hh.sub hg₂ |>.congr fun ω => by simp))
      (hint _ _ (hh.sub hg₁ |>.congr fun ω => by simp)), o₁, o₂, sub_zero]
  -- `∫ d̄ d = 0`
  obtain ⟨M, hMdef⟩ : ∃ M : EuclideanCliffordCoordinates (a + b) →L[ℝ]
      (EuclideanCliffordCoordinates (a + b) →L[ℝ] EuclideanCliffordCoordinates (a + b)),
      M = LinearMap.toContinuousLinearMap cliffordCoordinateMul := ⟨_, rfl⟩
  obtain ⟨Rd, hRddef⟩ : ∃ Rd : unitSphere a → EuclideanCliffordCoordinates (a + b) →L[ℝ]
      EuclideanCliffordCoordinates (a + b),
      Rd = fun ω => (M.flip (d ω)).comp (cliffordConjCoordinates (a + b)).toContinuousLinearMap :=
    ⟨_, rfl⟩
  have hRd : Continuous Rd := hRddef ▸ (M.flip.continuous.comp hd).clm_comp continuous_const
  have hRd_apply : ∀ ω (u : EuclideanCliffordAlgebra (a + b)), Rd ω (𝔈 u) =
      𝔈 (cliffordConj u * (g₁ ω - g₂ ω)) := fun ω u => by
    have hdω : d ω = 𝔈 (g₁ ω - g₂ ω) := by simp [d, map_sub]
    rw [hRddef, hMdef]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearEquiv.coe_coe, LinearMap.coe_toContinuousLinearMap', hdω]
    rw [cliffordConjCoordinates_apply, cliffordCoordinateMul_apply]
  have hU := tendstoUniformly_clm_apply hRd (tendstoUniformly_sub_of_tendstoUniformly h₁ h₂)
  have hcont : ∀ N, Continuous fun ω => Rd ω
      (𝔈 (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (Q₁ N))
        (xSpherePoint ρ y ω)) - 𝔈 (cliffordPolynomialRealize (a + b)
          (blockProjection (twoBlocks a b) 0 k (Q₂ N)) (xSpherePoint ρ y ω))) :=
    fun N => hRd.clm_apply ((hP Q₁ N).sub (hP Q₂ N))
  have hT := tendsto_integral_of_tendstoUniformly (μ := sphereMeasure a) (f := fun ω => Rd ω (d ω))
    hcont hU
  have hzero : ∀ N, ∫ ω, Rd ω
      (𝔈 (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (Q₁ N))
        (xSpherePoint ρ y ω)) - 𝔈 (cliffordPolynomialRealize (a + b)
          (blockProjection (twoBlocks a b) 0 k (Q₂ N)) (xSpherePoint ρ y ω))) ∂sphereMeasure a =
        0 := fun N => by
    rw [← hperp (Q₁ N - Q₂ N)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hdω : d ω = 𝔈 (g₁ ω - g₂ ω) := by simp [d, map_sub]
    beta_reduce
    rw [← map_sub, hRd_apply, hdω, xSpherePairing_apply, map_sub, map_sub, map_sub, Pi.sub_apply,
      map_sub]
  have hlim := tendsto_nhds_unique hT (tendsto_const_nhds.congr fun N => (hzero N).symm)
  -- the scalar part
  have hs : ∫ ω, cliffordScalarCoord (a + b) (cliffordConj (g₁ ω - g₂ ω) * (g₁ ω - g₂ ω))
      ∂sphereMeasure a = 0 := by
    have hi : Integrable (fun ω => Rd ω (d ω)) (sphereMeasure a) :=
      (hRd.clm_apply hd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := (scalarCoordL (a + b)).integral_comp_comm hi
    have h2 : ∫ ω, Rd ω (d ω) ∂sphereMeasure a = 0 := by
      rw [← hlim]
    rw [h2, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hdω : d ω = 𝔈 (g₁ ω - g₂ ω) := by simp [d, map_sub]
    simp only [hdω, hRd_apply, scalarCoordL, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hcs : Continuous fun ω => cliffordScalarCoord (a + b)
      (cliffordConj (g₁ ω - g₂ ω) * (g₁ ω - g₂ ω)) := by
    refine ((scalarCoordL (a + b)).continuous.comp (hRd.clm_apply hd)).congr fun ω => ?_
    have hdω : d ω = 𝔈 (g₁ ω - g₂ ω) := by simp [d, map_sub]
    simp only [Function.comp_apply, hdω, hRd_apply, scalarCoordL,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω =>
    cliffordScalarCoord_cliffordConj_mul_self_nonneg _)
    (hcs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hs
  have heq := (hcs.ae_eq_iff_eq (sphereMeasure a) continuous_const).1 hae
  funext ω
  exact sub_eq_zero.1 ((cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff _).1
    (congrFun heq ω))

/-- **`D(k) f = f_k` on every sphere `{(ρω, y)}` inside an axis ball of `Ω`** ([DSS92, II.5.2,
Definition 5.2.1, p. 269]): a function `g` on the sphere that is a uniform limit of restrictions of
polynomials of `T_k` and has `f − g ⊥ T_k` — the projection of `f(ρ ·, y)` onto spherical degree
`k`, characterized — is the glued generalized Taylor function `f_k`. -/
theorem eq_generalizedTaylorFunctionOn_of_isSphereProjection (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {c : EuclideanPoint (a + b)} {R : ℝ}
    (hcR : IsAxisBallIn Ω c R) {ρ : ℝ} {y : EuclideanPoint b}
    (hS : ∀ ω : unitSphere a, (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) ∈
      ball ((euclideanSpaceEquiv (a + b)).symm c) R) {k : ℕ}
    {g : unitSphere a → EuclideanCliffordAlgebra (a + b)} {Q : ℕ → CliffordPolynomial (a + b)}
    (hg : TendstoUniformly (fun N ω => 𝔈
        (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k (Q N))
          (xSpherePoint ρ y ω))) (fun ω => 𝔈 (g ω)) atTop)
    (hperp : ∀ Q' : CliffordPolynomial (a + b), ∫ ω, 𝔈
      (cliffordConj (cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 k Q')
        (xSpherePoint ρ y ω)) * (f (xSpherePoint ρ y ω) - g ω)) ∂sphereMeasure a = 0)
    (ω : unitSphere a) :
    g ω = generalizedTaylorFunctionOn Ω f k (xSpherePoint ρ y ω) := by
  obtain ⟨h1, h2⟩ := generalizedTaylorFunctionOn_isSphereProjection ha hb hΩ hf hD hcR hS k
  have hh : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ρ y ω)) :=
    hf.continuousOn.comp_continuous (continuous_xSpherePoint ρ y) fun ω => by
      simpa using hcR.2 (hS ω)
  exact congrFun (eq_of_isSphereProjection hh hg h1 hperp h2) ω

end CliffordAnalysis

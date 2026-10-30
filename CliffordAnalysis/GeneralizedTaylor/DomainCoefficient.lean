/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.DomainUniform
public import CliffordAnalysis.GeneralizedTaylor.Uniqueness

/-!
# The generalized Taylor coefficients on the invariant domain

For `ℝ^{a+b} = ℝ^a × ℝ^b` and `f` monogenic on an open `Ω` whose spheres `{(|x|ω, y)}` stay in
it, with the one generalized Taylor function `f_k` on `Ω`
(`GeneralizedTaylor/InvariantDomain.lean`): the generalized Taylor coefficients
`T_k(f)(x, y) = (1/k!) ∂_t^k f_k(t x, y)|_{t=0}` at every `(x, y)` with `(0, y) ∈ Ω`, and the
uniqueness statements of [DSS92, II.5.2, Theorem 5.2.2 (i)–(ii), p. 269] on `Ω`.

* `mem_axisBallRegion_of_axis` — an axis point of `Ω` lies in its axis region.
* `generalizedTaylorCoefficientDomain`, `generalizedTaylorCoefficientDomain_eq` — **`T_k(f)` on
  `Ω`**; it is the glued coefficient of the axis region, since it depends only on `f_k` near
  `(0, y)`.
* `tendsto_generalizedTaylorCoefficientDomain` — **`t^{−k} f_k(t x, y) → T_k(f)(x, y)`**,
  `t → 0+`.
* `generalizedTaylorCoefficientDomain_blockScale` — `T_k(f)(r x, y) = r^k T_k(f)(x, y)`, `r > 0`.
* `exists_generalizedTaylorCoefficientDomain_eq` — `T_k(f)(·, y)` is an inner spherical monogenic
  of degree `k` in `x`.
* `eqOn_generalizedTaylorFunctionDomain_of_tendstoLocallyUniformlyOn` — **the series is unique on
  a connected `Ω` meeting the axis**: `f = ∑_j h_j` locally uniformly with `h_j` monogenic on `Ω`
  and in `T_j` at the centres of the axis balls of positive radius forces `h_k = f_k` on `Ω`.
* `eqOn_of_generalizedTaylorCoefficientDomain_eq` — **`f` is determined by its coefficients** on
  a connected `Ω` meeting the axis.
* `taylorPolynomial_generalizedTaylorFunctionDomain` — `f_k ∈ T_k` at the centres of the axis
  balls of `Ω`.
* `generalizedTaylorFunctionDomain_generalizedTaylorFunctionDomain` — **`f ↦ f_k` is a
  projection on `Ω`**: `(f_k)_j = δ_{jk} f_k`.
* `generalizedTaylorCoefficientDomain_generalizedTaylorFunctionDomain` —
  **`T_k(f_j) = δ_{jk} T_k(f)`** ([DSS92, II.5.2, Definition 5.2.3, p. 270]).

## Deviations from the source

The coefficients are formed by the derivatives in `t` at `t = 0`, as on the axis region
(`GeneralizedTaylor/AxisGlue.lean`), not by the source's formula through `P(k)`; the
uniqueness statements assume `Ω` connected and meeting the axis, and use the identity theorem for
monogenic functions to pass from the axis region to `Ω`; the class `T_j` is tested at the centres
of the axis balls of `Ω`, as on the axis region.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

theorem axialXPart_blockScale_zero (z : EuclideanPoint (a + b)) :
    axialXPart (blockScale (firstBlock a b) 0 z) = 0 := by
  ext i
  simp [axialXPart, blockScale, castAdd_mem_firstBlock]

theorem blockScale_zero_append (x : EuclideanPoint a) (y : EuclideanPoint b) :
    blockScale (firstBlock a b) 0 (Fin.append x y) = Fin.append 0 y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [blockScale, castAdd_mem_firstBlock]
  · simp [blockScale, natAdd_not_mem_firstBlock]

theorem continuous_blockScale_apply (z : EuclideanPoint (a + b)) :
    Continuous fun t : ℝ => blockScale (firstBlock a b) t z := by
  have : (fun t : ℝ => blockScale (firstBlock a b) t z) =
      fun t => blockScale (firstBlock a b) 0 z + t • (z - blockScale (firstBlock a b) 0 z) := by
    funext t; rw [blockScale_eq_add_smul]
  rw [this]; fun_prop

/-- An axis point of an open `Ω` lies in its axis region. -/
theorem mem_axisBallRegion_of_axis {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    {z : EuclideanPoint (a + b)} (hz : blockScale (firstBlock a b) 0 z ∈ Ω) :
    (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ axisBallRegion Ω := by
  rcases mem_axisBallRegion_or_offAxis hΩ hz with h | h
  · exact h
  · exact absurd (by rw [axialXPart_blockScale_zero, norm_zero]) h

theorem mem_of_mem_axisBallRegion {Ω : Set (EuclideanPoint (a + b))}
    {z : EuclideanPoint (a + b)} (hz : (euclideanSpaceEquiv (a + b)).symm z ∈ axisBallRegion Ω) :
    z ∈ Ω := by
  obtain ⟨c, R, hcR, hv⟩ := hz
  have h := hcR.2 hv
  simpa using h

open Classical in
/-- **The generalized Taylor coefficient of order `k` on `Ω`** ([DSS92, II.5.1, Definition 5.1.4,
p. 268; II.5.2, Theorem 5.2.2 (ii), p. 269]): `T_k(f)(x, y) = (1/k!) ∂_t^k f_k(t x, y)|_{t=0}`,
`f_k` the generalized Taylor function on `Ω`. -/
def generalizedTaylorCoefficientDomain (ha : 0 < a) (hb : 0 < b)
    (Ω : Set (EuclideanPoint (a + b)))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ)
    (z : EuclideanPoint (a + b)) : EuclideanCliffordCoordinates (a + b) :=
  fun s => iteratedDeriv k (fun t : ℝ => cliffordCoordinates
    (generalizedTaylorFunctionDomain ha hb Ω f k) (blockScale (firstBlock a b) t z) s) 0 /
      k.factorial

section Coefficient

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
include ha hb hΩ hf hD

omit hf hD in
theorem eventually_generalizedTaylorFunctionDomain_eq (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : blockScale (firstBlock a b) 0 z ∈ Ω) :
    ∀ᶠ t in 𝓝 (0 : ℝ), generalizedTaylorFunctionDomain ha hb Ω f k
        (blockScale (firstBlock a b) t z) =
      generalizedTaylorFunctionOn Ω f k (blockScale (firstBlock a b) t z) := by
  have hR : IsOpen ((euclideanSpaceEquiv (a + b)).symm ⁻¹' axisBallRegion Ω) :=
    (isOpen_axisBallRegion Ω).preimage (euclideanSpaceEquiv (a + b)).symm.continuous
  filter_upwards [(continuous_blockScale_apply z).continuousAt.preimage_mem_nhds
    (hR.mem_nhds (mem_axisBallRegion_of_axis hΩ hz))] with t ht
  exact generalizedTaylorFunctionDomain_eq_on ha hb Ω f k ht

omit hf hD in
/-- **On `Ω`, `T_k(f)` is the glued coefficient of the axis region** at every `(x, y)` with
`(0, y) ∈ Ω`: it depends only on `f_k` near `(0, y)`. -/
theorem generalizedTaylorCoefficientDomain_eq (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : blockScale (firstBlock a b) 0 z ∈ Ω) :
    generalizedTaylorCoefficientDomain ha hb Ω f k z = generalizedTaylorCoefficientOn Ω f k z := by
  funext s
  simp only [generalizedTaylorCoefficientDomain, generalizedTaylorCoefficientOn]
  congr 1
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  filter_upwards [eventually_generalizedTaylorFunctionDomain_eq ha hb hΩ (f := f) k hz] with t ht
  simp only [cliffordCoordinates_apply, ht]

/-- **`t^{−k} f_k(t x, y) → T_k(f)(x, y)`** as `t → 0+` ([DSS92, II.5.2, Theorem 5.2.2 (ii),
p. 269]), at every `(x, y)` with `(0, y) ∈ Ω`, in coordinates. -/
theorem tendsto_generalizedTaylorCoefficientDomain (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : blockScale (firstBlock a b) 0 z ∈ Ω) :
    Tendsto (fun t : ℝ => (t ^ k)⁻¹ • cliffordCoordinates
        (generalizedTaylorFunctionDomain ha hb Ω f k) (blockScale (firstBlock a b) t z))
      (𝓝[>] 0) (𝓝 (generalizedTaylorCoefficientDomain ha hb Ω f k z)) := by
  rw [generalizedTaylorCoefficientDomain_eq ha hb hΩ k hz]
  refine (tendsto_generalizedTaylorCoefficientOn ha hb hΩ hf hD k
    (mem_axisBallRegion_of_axis hΩ hz)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds
    (eventually_generalizedTaylorFunctionDomain_eq ha hb hΩ (f := f) k hz)] with t ht
  simp only [cliffordCoordinates_apply, ht]

/-- **`T_k(f)` is homogeneous of degree `k` in `x`** ([DSS92, II.5.1, Definition 5.1.4, p. 268]):
`T_k(f)(r x, y) = r^k T_k(f)(x, y)`, `r > 0`, `(0, y) ∈ Ω`. -/
theorem generalizedTaylorCoefficientDomain_blockScale (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : blockScale (firstBlock a b) 0 z ∈ Ω) {r : ℝ} (hr : 0 < r) :
    generalizedTaylorCoefficientDomain ha hb Ω f k (blockScale (firstBlock a b) r z) =
      r ^ k • generalizedTaylorCoefficientDomain ha hb Ω f k z := by
  have hz' : blockScale (firstBlock a b) 0 (blockScale (firstBlock a b) r z) ∈ Ω := by
    rwa [blockScale_blockScale, zero_mul]
  rw [generalizedTaylorCoefficientDomain_eq ha hb hΩ k hz',
    generalizedTaylorCoefficientDomain_eq ha hb hΩ k hz,
    generalizedTaylorCoefficientOn_blockScale ha hb hΩ hf hD k
      (mem_axisBallRegion_of_axis hΩ hz) hr]

/-- **`T_k(f)(·, y)` is an inner spherical monogenic of degree `k` in `x`** ([DSS92, II.5.1,
Theorem 5.1.3 (i), p. 268; II.5.2, Theorem 5.2.2 (ii), p. 269]): for `(0, y) ∈ Ω` there is `P`
with `∂_x P = 0`, `E_x P = k P` and `T_k(f)(x, y) = P(x, y)` for every `x`. -/
theorem exists_generalizedTaylorCoefficientDomain_eq (k : ℕ) {y : EuclideanPoint b}
    (hy : (Fin.append 0 y : EuclideanPoint (a + b)) ∈ Ω) :
    ∃ P ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) (fun _ => k),
      ∀ x : EuclideanPoint a, generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x y) =
        cliffordCoordinates (cliffordPolynomialRealize (a + b) P) (Fin.append x y) := by
  have hy' : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ axisBallRegion Ω := by
    have h := mem_axisBallRegion_of_axis hΩ (z := Fin.append 0 y)
      (by rwa [blockScale_zero_append])
    rwa [blockScale_zero_append] at h
  obtain ⟨P, hP, hPeq⟩ := exists_generalizedTaylorCoefficientOn_eq ha hb hΩ hf hD k hy'
  refine ⟨P, hP, fun x => ?_⟩
  rw [generalizedTaylorCoefficientDomain_eq ha hb hΩ k (by rwa [blockScale_zero_append]), hPeq]

end Coefficient

/-! ## Uniqueness on `Ω` -/

section Unique

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
  (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
  (hΩc : IsPreconnected Ω)
include ha hb hΩ hf hD hsym hΩc

/-- **The generalized Taylor series is unique on `Ω`** ([DSS92, II.5.2, Theorem 5.2.2 (i),
p. 269, and its proof]): on a connected `Ω` meeting the axis, if `f = ∑_j h_j` locally uniformly
on `Ω` with every `h_j` monogenic on `Ω` and in `T_j` at the centres of the axis balls of `Ω` of
positive radius,
then `h_k = f_k` on `Ω`: they agree on the axis region
(`eq_generalizedTaylorFunctionOn_of_tendstoLocallyUniformlyOn`) and both are monogenic on `Ω`. -/
theorem eqOn_generalizedTaylorFunctionDomain_of_tendstoLocallyUniformlyOn
    (hne : (axisBallRegion Ω).Nonempty)
    {h : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hh : ∀ j, CliffordContDiffOn 2 (h j) Ω) (hDh : ∀ j, Set.EqOn (smoothDirac (h j)) 0 Ω)
    (hclass : ∀ c R, IsAxisBallIn Ω c R → 0 < R → ∀ j d, blockProjection (twoBlocks a b) 0 j
      (taylorPolynomial (h j) ((euclideanSpaceEquiv (a + b)).symm c) d) =
        taylorPolynomial (h j) ((euclideanSpaceEquiv (a + b)).symm c) d)
    (hconv : TendstoLocallyUniformlyOn
      (fun N z => ∑ j ∈ Finset.range N, cliffordCoordinates (h j) z)
      (cliffordCoordinates f) atTop Ω) (k : ℕ) :
    Set.EqOn (h k) (generalizedTaylorFunctionDomain ha hb Ω f k) Ω := by
  set e := euclideanSpaceEquiv (a + b) with he
  have hsub : e.symm ⁻¹' axisBallRegion Ω ⊆ Ω := fun z hz => mem_of_mem_axisBallRegion hz
  have hR : IsOpen (e.symm ⁻¹' axisBallRegion Ω) :=
    (isOpen_axisBallRegion Ω).preimage e.symm.continuous
  have hconv' : TendstoLocallyUniformlyOn
      (fun N v => ∑ j ∈ Finset.range N, cliffordCoordinatesL2 (h j) v)
      (cliffordCoordinatesL2 f) atTop (axisBallRegion Ω) := by
    have h1 := hconv.comp e (fun v hv => mem_of_mem_axisBallRegion (Ω := Ω) (z := e v)
      (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hv)) e.continuous.continuousOn
    exact h1
  have heq : ∀ v ∈ axisBallRegion Ω, cliffordCoordinatesL2 (h k) v =
      cliffordCoordinatesL2 (generalizedTaylorFunctionOn Ω f k) v := fun v hv =>
    eq_generalizedTaylorFunctionOn_of_tendstoLocallyUniformlyOn ha hb hΩ hf hD
      (fun j => (hh j).mono hsub) (fun j => (hDh j).mono hsub) hclass hconv' k hv
  obtain ⟨v₀, hv₀⟩ := hne
  have hz₀ : e v₀ ∈ Ω := mem_of_mem_axisBallRegion
    (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hv₀)
  have hev : h k =ᶠ[𝓝 (e v₀)] generalizedTaylorFunctionDomain ha hb Ω f k := by
    filter_upwards [hR.mem_nhds (show e v₀ ∈ e.symm ⁻¹' axisBallRegion Ω by
      rw [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]; exact hv₀)]
      with z hz
    have h1 := heq _ hz
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, he,
      ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [generalizedTaylorFunctionDomain_eq_on ha hb Ω f k hz]
    exact (euclideanCliffordCoordinateEquiv (a + b)).injective h1
  have hF := generalizedTaylorFunctionDomain_monogenic ha hb hΩ hf hD hsym k
  exact eqOn_of_smoothDirac_of_eventuallyEq (by omega) hΩ hΩc (hh k) (hDh k) hF.1 hF.2 hz₀ hev

omit hsym in
/-- **A monogenic function on `Ω` is determined by its generalized Taylor coefficients**
([DSS92, II.5.2, Theorem 5.2.2 (ii), p. 269]): on a connected `Ω` meeting the axis, if
`T_k(f)(x, y) = T_k(g)(x, y)` for every `k` and every `(x, y)` with `(0, y) ∈ Ω`, then `f = g` on
`Ω`: on an axis ball `B(c, R)` of `Ω` the coefficients are those of the translates by `c`
(`eq_of_generalizedTaylorCoefficient_eq`), and the identity theorem extends `f = g`. -/
theorem eqOn_of_generalizedTaylorCoefficientDomain_eq (hne : (axisBallRegion Ω).Nonempty)
    {g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hg : CliffordContDiffOn 2 g Ω) (hDg : Set.EqOn (smoothDirac g) 0 Ω)
    (hT : ∀ (k : ℕ) (z : EuclideanPoint (a + b)), blockScale (firstBlock a b) 0 z ∈ Ω →
      generalizedTaylorCoefficientDomain ha hb Ω f k z =
        generalizedTaylorCoefficientDomain ha hb Ω g k z) :
    Set.EqOn f g Ω := by
  set e := euclideanSpaceEquiv (a + b) with he
  obtain ⟨v₀, c, R, hcR, hv₀⟩ := hne
  have hR : 0 < R := pos_of_mem_ball hv₀
  obtain ⟨hf', hDf'⟩ := monogenic_comp_add hf hD c
  obtain ⟨hg', hDg'⟩ := monogenic_comp_add hg hDg c
  have hB := ball_zero_subset_preimage_add (Ω := Ω) (c := c) hcR.2
  have hcoef : ∀ (k : ℕ) (z : EuclideanPoint (a + b)),
      e.symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R →
      generalizedTaylorCoefficient (fun x => f (x + c)) k z =
        generalizedTaylorCoefficient (fun x => g (x + c)) k z := fun k z hz => by
    have hz' : e.symm (blockScale (firstBlock a b) 0 (z + c)) ∈ ball (e.symm c) R := by
      have h1 := blockScale_sub_of_axis hcR.1 0 (z + c)
      rw [add_sub_cancel_right] at h1
      rw [show blockScale (firstBlock a b) 0 (z + c) = blockScale (firstBlock a b) 0 z + c by
        rw [h1]; abel, map_add, mem_ball, dist_eq_norm, add_sub_cancel_right,
        ← mem_ball_zero_iff]
      exact hz
    have hzΩ : blockScale (firstBlock a b) 0 (z + c) ∈ Ω := by
      have := hcR.2 hz'
      rwa [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at this
    have h1 := hT k (z + c) hzΩ
    rw [generalizedTaylorCoefficientDomain_eq ha hb hΩ k hzΩ,
      generalizedTaylorCoefficientDomain_eq ha hb hΩ k hzΩ,
      generalizedTaylorCoefficientOn_eq ha hb hΩ hf hD hcR k hz',
      generalizedTaylorCoefficientOn_eq ha hb hΩ hg hDg hcR k hz'] at h1
    simpa [generalizedTaylorCoefficientAt] using h1
  have hball := fun v (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R) =>
    eq_of_generalizedTaylorCoefficient_eq ha hb (isOpen_preimage_add hΩ c) hf' hDf' hg' hDg' hB
      hcoef hv
  have hcΩ : c ∈ Ω := by
    have := hcR.2 (mem_ball_self hR)
    rwa [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at this
  have hev : f =ᶠ[𝓝 c] g := by
    have hU : e.symm ⁻¹' ball (e.symm c) R ∈ 𝓝 c :=
      e.symm.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hR))
    filter_upwards [hU] with w hw
    have hw' : e.symm (w - c) ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R := by
      rw [map_sub, mem_ball_zero_iff, ← dist_eq_norm]; exact hw
    have h1 := hball _ hw'
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, he,
      ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel] at h1
    exact (euclideanCliffordCoordinateEquiv (a + b)).injective h1
  exact eqOn_of_smoothDirac_of_eventuallyEq (by omega) hΩ hΩc hf hD hg hDg hcΩ hev

end Unique

/-! ## The projection `f ↦ f_k` on `Ω` -/

section Projection

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
  (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
  (hΩc : IsPreconnected Ω)
include ha hb hΩ hf hD hsym hΩc

omit hsym hΩc in
/-- **`f_k` lies in `T_k` at the centre of every axis ball of `Ω`**: its Taylor polynomials there
are `Π(k)` of those of `f`. -/
theorem taylorPolynomial_generalizedTaylorFunctionDomain {c : EuclideanPoint (a + b)} {R : ℝ}
    (hcR : IsAxisBallIn Ω c R) (hR : 0 < R) (k d : ℕ) :
    taylorPolynomial (generalizedTaylorFunctionDomain ha hb Ω f k)
        ((euclideanSpaceEquiv (a + b)).symm c) d =
      blockProjection (twoBlocks a b) 0 k
        (taylorPolynomial f ((euclideanSpaceEquiv (a + b)).symm c) d) := by
  rw [← taylorPolynomial_generalizedTaylorFunctionOn ha hb hΩ hf hD hcR hR k d]
  refine taylorPolynomial_congr_of_eventuallyEq (Filter.eventually_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self hR)) fun v hv => ?_) d
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
  rw [generalizedTaylorFunctionDomain_eq_on ha hb Ω f k
    (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact ⟨c, R, hcR, hv⟩)]

/-- **`f ↦ f_k` is a projection on `Ω`** ([DSS92, II.5.2, Theorem 5.2.2, p. 269, and
Definition 5.2.3, p. 270]): on a connected `Ω` meeting the axis, `(f_k)_j = f_k` for `j = k` and
`0` otherwise, by the uniqueness of the series of `f_k = ∑_j δ_{jk} f_k`. -/
theorem generalizedTaylorFunctionDomain_generalizedTaylorFunctionDomain
    (hne : (axisBallRegion Ω).Nonempty) (j k : ℕ) :
    Set.EqOn
      (generalizedTaylorFunctionDomain ha hb Ω (generalizedTaylorFunctionDomain ha hb Ω f k) j)
      (if j = k then generalizedTaylorFunctionDomain ha hb Ω f k else fun _ => 0) Ω := by
  set F := generalizedTaylorFunctionDomain ha hb Ω f k with hFdef
  have hF := generalizedTaylorFunctionDomain_monogenic ha hb hΩ hf hD hsym k
  set h : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
    fun i => if i = k then F else fun _ => 0 with hhdef
  have hh : ∀ i, CliffordContDiffOn 2 (h i) Ω ∧ Set.EqOn (smoothDirac (h i)) 0 Ω := fun i => by
    simp only [hhdef]
    split_ifs
    · exact hF
    · exact monogenic_zero Ω
  have hclass : ∀ c R, IsAxisBallIn Ω c R → 0 < R → ∀ i d, blockProjection (twoBlocks a b) 0 i
      (taylorPolynomial (h i) ((euclideanSpaceEquiv (a + b)).symm c) d) =
        taylorPolynomial (h i) ((euclideanSpaceEquiv (a + b)).symm c) d := by
    intro c R hcR hR i d
    simp only [hhdef]
    split_ifs with hi
    · subst hi
      rw [taylorPolynomial_generalizedTaylorFunctionDomain ha hb hΩ hf hD hcR hR,
        blockProjection, polyaxialProjection_idem (singleBlock_disjoint (twoBlocks a b 0))
          (fun _ => twoBlocks_nonempty ha hb 0)]
    · have h0 : taylorPolynomial (fun _ : EuclideanPoint (a + b) =>
          (0 : EuclideanCliffordAlgebra (a + b))) ((euclideanSpaceEquiv (a + b)).symm c) d = 0 := by
        rw [← taylorPolynomial_comp_add]
        exact taylorPolynomial_zero (by omega) d
      rw [h0, map_zero]
  have hconv : TendstoLocallyUniformlyOn
      (fun N z => ∑ i ∈ Finset.range N, cliffordCoordinates (h i) z)
      (cliffordCoordinates F) atTop Ω := by
    intro u hu z _
    refine ⟨Ω, self_mem_nhdsWithin, ?_⟩
    filter_upwards [eventually_gt_atTop k] with N hN w _
    have hs : ∑ i ∈ Finset.range N, cliffordCoordinates (h i) w = cliffordCoordinates F w := by
      rw [Finset.sum_eq_single k]
      · simp [hhdef]
      · intro i _ hi
        simp [hhdef, hi, cliffordCoordinates]
      · intro hk
        exact absurd (Finset.mem_range.2 hN) hk
    rw [hs]
    exact refl_mem_uniformity hu
  have hu := eqOn_generalizedTaylorFunctionDomain_of_tendstoLocallyUniformlyOn ha hb hΩ
    hF.1 hF.2 hsym hΩc hne (fun i => (hh i).1) (fun i => (hh i).2) hclass hconv j
  intro z hz
  exact (hu hz).symm

end Projection

section ProjectionCoefficient

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
  (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
  (hΩc : IsPreconnected Ω)
include ha hb hΩ hf hD hsym hΩc

/-- **`T_k(f_j) = δ_{jk} T_k(f)`** ([DSS92, II.5.2, Definition 5.2.3, p. 270]): on a connected
`Ω` meeting the axis, at every `(x, y)` with `(0, y) ∈ Ω`. -/
theorem generalizedTaylorCoefficientDomain_generalizedTaylorFunctionDomain
    (hne : (axisBallRegion Ω).Nonempty) (j k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : blockScale (firstBlock a b) 0 z ∈ Ω) :
    generalizedTaylorCoefficientDomain ha hb Ω (generalizedTaylorFunctionDomain ha hb Ω f j) k z =
      if j = k then generalizedTaylorCoefficientDomain ha hb Ω f k z else 0 := by
  have hP := generalizedTaylorFunctionDomain_generalizedTaylorFunctionDomain ha hb hΩ hf hD hsym
    hΩc hne k j
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), blockScale (firstBlock a b) t z ∈ Ω :=
    (continuous_blockScale_apply z).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hz)
  funext s
  simp only [generalizedTaylorCoefficientDomain]
  split_ifs with hjk
  · subst hjk
    refine congrArg (fun r : ℝ => r / (j.factorial : ℝ)) ?_
    refine Filter.EventuallyEq.iteratedDeriv_eq _ ?_
    filter_upwards [hev] with t ht
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hP ht]
    simp
  · have h0 : (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunctionDomain ha hb Ω
        (generalizedTaylorFunctionDomain ha hb Ω f j) k) (blockScale (firstBlock a b) t z) s)
        =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hev] with t ht
      rw [cliffordCoordinates_apply, hP ht]
      simp [Ne.symm hjk]
    rw [h0.iteratedDeriv_eq, iteratedDeriv_const]
    simp

end ProjectionCoefficient

end CliffordAnalysis

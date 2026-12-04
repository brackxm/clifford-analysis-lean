/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereXCommute

/-!
# The generalized Taylor functions on an invariant domain

For `ℝ^{a+b} = ℝ^a × ℝ^b` and `f` monogenic on an open `Ω` whose spheres `{(|x|ω, y)}` stay in it
(the source's invariance under the rotations of `x`): one generalized Taylor function `f_k` on all
of `Ω`, the glued `f_k^{(c)}` on the axis region and `D(k) f` off the axis, monogenic on `Ω`, with
`f = ∑_k f_k` ([DSS92, II.5.2, Definition 5.2.1 and Theorem 5.2.2 (i), p. 269]).

* `generalizedTaylorFunctionDomain` — **`f_k` on `Ω`**.
* `generalizedTaylorFunctionDomain_eq_on`, `generalizedTaylorFunctionDomain_eq_offAxis` — it is
  the glued `f_k` on the axis region and the off-axis `f_k` off the axis; the two agree on the
  overlap (`offAxisGeneralizedTaylorFunction_eq`).
* `mem_axisBallRegion_or_offAxis` — every point of `Ω` is in the axis region or off the axis.
* `generalizedTaylorFunctionDomain_monogenic` — **`f_k` is monogenic on `Ω`**.
* `hasSum_generalizedTaylorFunctionDomain`,
  `tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionDomain` — **`f = ∑_k f_k`**, pointwise
  and uniformly on compact subsets of the axis region of `Ω`.
* `xSphereFunctionL2_generalizedTaylorFunctionDomain`,
  `hasSum_xSphereFunctionL2_generalizedTaylorFunctionDomain` — on every sphere `{(ρω, y)}` of
  `Ω`, `ρ > 0`, `f_k(ρ ·, y) = D(k) f(ρ ·, y)` and `f(ρ ·, y) = ∑_k f_k(ρ ·, y)` in
  `L₂(S^{a−1}; Cl_{0,a+b})`.

## Deviations from the source

The source states `f = ∑_k f_k` in `Ω`. Here the series converges pointwise and uniformly on
compact subsets of the axis region (the union of the axis balls of `Ω`), and in `L₂` on every
sphere `{(ρω, y)}` of `Ω`; pointwise convergence at every point of `Ω`, through the decay of
`D(k) f(ρ ·, y)` in `k`, is `hasSum_generalizedTaylorFunctionDomain_of_mem`
(`GeneralizedTaylor/DomainSeries.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

open Classical in
/-- **The generalized Taylor function of order `k` on `Ω`** ([DSS92, II.5.2, Definition 5.2.1,
p. 269]): the glued `f_k^{(c)}` on the axis region of `Ω`, `D(k) f` read off the axis elsewhere. -/
def generalizedTaylorFunctionDomain (ha : 0 < a) (hb : 0 < b) (Ω : Set (EuclideanPoint (a + b)))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ)
    (z : EuclideanPoint (a + b)) : EuclideanCliffordAlgebra (a + b) :=
  if (euclideanSpaceEquiv (a + b)).symm z ∈ axisBallRegion Ω then
    generalizedTaylorFunctionOn Ω f k z
  else offAxisGeneralizedTaylorFunction ha hb f k z

theorem generalizedTaylorFunctionDomain_eq_on (ha : 0 < a) (hb : 0 < b)
    (Ω : Set (EuclideanPoint (a + b)))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b))
    (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm z ∈ axisBallRegion Ω) :
    generalizedTaylorFunctionDomain ha hb Ω f k z = generalizedTaylorFunctionOn Ω f k z := by
  simp only [generalizedTaylorFunctionDomain, hz, ↓reduceIte]

/-- Every point of an open `Ω` lies in the axis region of `Ω` or off the axis: a point `(0, y)`
is the centre of an axis ball of `Ω`. -/
theorem mem_axisBallRegion_or_offAxis {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    {z : EuclideanPoint (a + b)} (hz : z ∈ Ω) :
    (euclideanSpaceEquiv (a + b)).symm z ∈ axisBallRegion Ω ∨ ‖axialXPart z‖ ≠ 0 := by
  by_cases hx : ‖axialXPart z‖ = 0
  · left
    have hU : IsOpen (euclideanSpaceEquiv (a + b) ⁻¹' Ω) :=
      hΩ.preimage (euclideanSpaceEquiv (a + b)).continuous
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU ((euclideanSpaceEquiv (a + b)).symm z)
      (by simpa using hz)
    refine ⟨z, R, ⟨fun i hi => ?_, hball⟩, mem_ball_self hR⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin a) => v l) (norm_eq_zero.1 hx)
    simpa [axialXPart] using h0
  · exact Or.inr hx

section Domain

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
  (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
include ha hb hΩ hf hD

/-- **Off the axis, `f_k` on `Ω` is `D(k) f`**: on the overlap with the axis region the glued
`f_k` agrees with it (`offAxisGeneralizedTaylorFunction_eq`). -/
theorem generalizedTaylorFunctionDomain_eq_offAxis (k : ℕ) {z : EuclideanPoint (a + b)}
    (hx : ‖axialXPart z‖ ≠ 0) :
    generalizedTaylorFunctionDomain ha hb Ω f k z =
      offAxisGeneralizedTaylorFunction ha hb f k z := by
  by_cases hz : (euclideanSpaceEquiv (a + b)).symm z ∈ axisBallRegion Ω
  · rw [generalizedTaylorFunctionDomain_eq_on ha hb Ω f k hz]
    obtain ⟨c, R, hcR, hv⟩ := hz
    exact (offAxisGeneralizedTaylorFunction_eq ha hb hΩ hf hD hcR k hv hx).symm
  · simp only [generalizedTaylorFunctionDomain, hz, ↓reduceIte]

include hsym in
/-- **`f_k` is monogenic on `Ω`** ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]): on the axis region
it is the glued `f_k` (`generalizedTaylorFunctionOn_monogenic`), off the axis it is `D(k) f`
(`smoothDirac_offAxisGeneralizedTaylorFunction_eq_zero`). -/
theorem generalizedTaylorFunctionDomain_monogenic (k : ℕ) :
    CliffordContDiffOn 2 (generalizedTaylorFunctionDomain ha hb Ω f k) Ω ∧
      Set.EqOn (smoothDirac (generalizedTaylorFunctionDomain ha hb Ω f k)) 0 Ω := by
  set e := euclideanSpaceEquiv (a + b) with he
  have hA : IsOpen (e.symm ⁻¹' axisBallRegion Ω) :=
    (isOpen_axisBallRegion Ω).preimage e.symm.continuous
  have hO : IsOpen {z : EuclideanPoint (a + b) | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} :=
    hΩ.inter (isOpen_ne_fun continuous_axialXPart.norm continuous_const)
  have hglued := generalizedTaylorFunctionOn_monogenic ha hb hΩ hf hD k
  have hf' := contDiffOn_cliffordCoordinates_of_monogenic (by omega) hΩ hf hD
  have hoff := contDiffOn_offAxisGeneralizedTaylorFunction ha hb hΩ hf' hsym k
  have evA : ∀ z ∈ e.symm ⁻¹' axisBallRegion Ω,
      generalizedTaylorFunctionDomain ha hb Ω f k =ᶠ[𝓝 z] generalizedTaylorFunctionOn Ω f k :=
    fun z hz => Filter.eventually_of_mem (hA.mem_nhds hz) fun w hw =>
      generalizedTaylorFunctionDomain_eq_on ha hb Ω f k hw
  have evO : ∀ z ∈ {z : EuclideanPoint (a + b) | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0},
      generalizedTaylorFunctionDomain ha hb Ω f k =ᶠ[𝓝 z]
        offAxisGeneralizedTaylorFunction ha hb f k :=
    fun z hz => Filter.eventually_of_mem (hO.mem_nhds hz) fun w hw =>
      generalizedTaylorFunctionDomain_eq_offAxis ha hb hΩ hf hD k hw.2
  refine ⟨contDiffOn_of_locally_contDiffOn fun z hz => ?_, fun z hz => ?_⟩
  · rcases mem_axisBallRegion_or_offAxis hΩ hz with h | h
    · refine ⟨_, hA, h, (hglued.1.mono Set.inter_subset_right).congr fun w hw => ?_⟩
      simp only [cliffordCoordinates_apply]
      rw [generalizedTaylorFunctionDomain_eq_on ha hb Ω f k hw.2]
    · refine ⟨_, hO, ⟨hz, h⟩, ((hoff.of_le (by simp)).mono Set.inter_subset_right).congr
        fun w hw => ?_⟩
      simp only [cliffordCoordinates_apply]
      rw [generalizedTaylorFunctionDomain_eq_offAxis ha hb hΩ hf hD k hw.2.2]
  · rcases mem_axisBallRegion_or_offAxis hΩ hz with h | h
    · rw [smoothDirac_congr_of_eventuallyEq (evA z h)]
      exact hglued.2 h
    · rw [smoothDirac_congr_of_eventuallyEq (evO z ⟨hz, h⟩)]
      exact smoothDirac_offAxisGeneralizedTaylorFunction_eq_zero ha hb hΩ hf hD hsym k hz h

/-- **`f = ∑_k f_k` on the axis region of `Ω`** ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]),
pointwise, in coordinates. -/
theorem hasSum_generalizedTaylorFunctionDomain {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ axisBallRegion Ω) :
    HasSum (fun k => cliffordCoordinatesL2 (generalizedTaylorFunctionDomain ha hb Ω f k) v)
      (cliffordCoordinatesL2 f v) := by
  refine (hasSum_generalizedTaylorFunctionOn ha hb hΩ hf hD hv).congr_fun fun k => ?_
  have hv' : (euclideanSpaceEquiv (a + b)).symm (euclideanSpaceEquiv (a + b) v) ∈
      axisBallRegion Ω := by simpa using hv
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
    generalizedTaylorFunctionDomain_eq_on ha hb Ω f k hv']

/-- **`f = ∑_k f_k` uniformly on compact subsets of the axis region of `Ω`** ([DSS92, II.5.2,
Theorem 5.2.2 (i), p. 269]). -/
theorem tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionDomain :
    TendstoLocallyUniformlyOn
      (fun N v => ∑ k ∈ Finset.range N,
        cliffordCoordinatesL2 (generalizedTaylorFunctionDomain ha hb Ω f k) v)
      (cliffordCoordinatesL2 f) atTop (axisBallRegion Ω) := by
  refine (tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionOn ha hb hΩ hf hD).congr
    fun N v hv => Finset.sum_congr rfl fun k _ => ?_
  have hv' : (euclideanSpaceEquiv (a + b)).symm (euclideanSpaceEquiv (a + b) v) ∈
      axisBallRegion Ω := by simpa using hv
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
    generalizedTaylorFunctionDomain_eq_on ha hb Ω f k hv']

/-- **On every sphere `{(ρω, y)}` of `Ω`, `ρ > 0`, `f_k(ρ ·, y) = D(k) f(ρ ·, y)`** in
`L₂(S^{a−1}; Cl_{0,a+b})` ([DSS92, II.5.2, Definition 5.2.1, p. 269]). -/
theorem xSphereFunctionL2_generalizedTaylorFunctionDomain (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanPoint b) :
    xSphereFunctionL2 (generalizedTaylorFunctionDomain ha hb Ω f k) ρ y =
      sphereGeneralizedTaylorFunction f k ρ y := by
  have hpt : ∀ ω : unitSphere a,
      𝔈 (generalizedTaylorFunctionDomain ha hb Ω f k (xSpherePoint ρ y ω)) =
        xSphereDegreeRep ha hb k (xSphereFunctionL2 f ρ y) ω := fun ω => by
    have hx : ‖axialXPart (xSpherePoint ρ y ω)‖ ≠ 0 := by
      rw [norm_axialXPart_xSpherePoint hρ]; exact hρ.ne'
    rw [generalizedTaylorFunctionDomain_eq_offAxis ha hb hΩ hf hD k hx,
      offAxisGeneralizedTaylorFunction_xSpherePoint ha hb f k hρ]
  have hc : Continuous fun ω : unitSphere a =>
      𝔈 (generalizedTaylorFunctionDomain ha hb Ω f k (xSpherePoint ρ y ω)) :=
    (xSphereDegreeRep ha hb k (xSphereFunctionL2 f ρ y)).continuous.congr fun ω => (hpt ω).symm
  have he : (⟨_, hc⟩ : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) =
      xSphereDegreeRep ha hb k (xSphereFunctionL2 f ρ y) := by
    ext1 ω; exact hpt ω
  rw [xSphereFunctionL2_of_continuous hc, he, xSphereContinuousL2_xSphereDegreeRep,
    sphereGeneralizedTaylorFunction_eq_xSphereDegreeProjection ha hb f k hρ.ne' y]

/-- **`f = ∑_k f_k` on every sphere `{(ρω, y)}` of `Ω`**, `ρ > 0`, in `L₂(S^{a−1}; Cl_{0,a+b})`
([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]). -/
theorem hasSum_xSphereFunctionL2_generalizedTaylorFunctionDomain {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanPoint b) :
    HasSum (fun k => xSphereFunctionL2 (generalizedTaylorFunctionDomain ha hb Ω f k) ρ y)
      (xSphereFunctionL2 f ρ y) := by
  simp only [xSphereFunctionL2_generalizedTaylorFunctionDomain ha hb hΩ hf hD _ hρ y]
  exact hasSum_sphereGeneralizedTaylorFunction ha hb f hρ.ne' y

end Domain

end CliffordAnalysis

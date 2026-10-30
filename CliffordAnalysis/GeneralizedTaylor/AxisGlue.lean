/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.AxisBall
public import CliffordAnalysis.Harmonic.Analyticity

/-!
# Gluing the generalized Taylor series over the axis balls of a domain

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on an open set `Ω`: the generalized
Taylor functions `f_k^{(c)}` about the centres `c` of the axis balls of `Ω` (balls `B(c, R) ⊆ Ω`
with `c` on the axis `{x = 0}`, `GeneralizedTaylor/AxisBall.lean`) agree on the overlaps,
and glue to functions `f_k` on the union of these balls with `f = ∑_k f_k` there; the generalized
Taylor coefficients `T_k(f)` glue likewise — [DSS92, II.5.2, Definition 5.2.1 and Theorem 5.2.2,
p. 269; II.5.1, Definition 5.1.4, p. 268] on the axis region of a domain.

* `axisProjection`, `norm_axisProjection_sub_le` — the axis point `(0, y)` below `(x, y)` is at
  most as far from an axis point as `(x, y)`.
* `generalizedTaylorFunctionAt_eq_of_mem_inter` — **compatibility on overlaps**: for axis balls
  `B(c, R)`, `B(c', R')` of `Ω`, `f_k^{(c)} = f_k^{(c')}` on `B(c, R) ∩ B(c', R')`: the overlap is
  convex and contains the axis point below each of its points, near which both are `f_k^{(p)}`;
  the identity theorem for monogenic functions does the rest.
* `IsAxisBallIn`, `axisBallRegion`, `isOpen_axisBallRegion` — the axis balls of `Ω` and their
  union, the axis region.
* `generalizedTaylorFunctionOn`, `cliffordCoordinatesL2_generalizedTaylorFunctionOn`,
  `generalizedTaylorFunctionOn_eqOn` — **the glued `f_k`**, equal to `f_k^{(c)}` on every axis ball.
* `generalizedTaylorFunctionOn_monogenic` — the glued `f_k` is monogenic on the axis region.
* `hasSum_generalizedTaylorFunctionOn`, `tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionOn`
  — **`f = ∑_k f_k` on the axis region of `Ω`**, pointwise and uniformly on compact subsets.
* `generalizedTaylorCoefficientOn`, `generalizedTaylorCoefficientOn_eq` — **the glued `T_k(f)`**,
  `(1/k!) ∂_t^k f_k(t x, y)|_{t=0}`, equal to `T_k(f(· + c))(x, y − c)` whenever `(0, y)` lies in
  an axis ball `B(c, R)` of `Ω`.
* `tendsto_generalizedTaylorCoefficientOn`, `generalizedTaylorCoefficientOn_blockScale`,
  `exists_generalizedTaylorCoefficientOn_eq` — on the axis region,
  `t^{−k} f_k(t x, y) → T_k(f)(x, y)`, `T_k(f)` is homogeneous of degree `k` in `x`, and
  `T_k(f)(·, y)` is an inner spherical monogenic of degree `k` in `x`.
* `taylorPolynomial_generalizedTaylorFunctionOn` — the glued `f_k` lies in `T_k` about the centre
  of every axis ball: its Taylor polynomials there are `Π(k)` of those of `f`.
* `eq_generalizedTaylorFunctionOn_of_tendstoLocallyUniformlyOn` — **uniqueness**: if
  `f = ∑_k h_k` locally uniformly on the axis region, `h_k` monogenic there and in `T_k` about the
  centre of every axis ball, then `h_k` is the glued `f_k`.
* `blockScale_sub_of_axis`, `mem_ball_zero_blockScale_sub`, `taylorPolynomial_congr_of_eventuallyEq`
  — scaling `x` commutes with translations along the axis; Taylor polynomials are local.

## Deviations from the source

The source's domain is `SO(p)`-invariant with convex sections, and its `f_k` is defined on all of
`Ω` through the projections onto `M⁺(p; k)` on the spheres `{(ρω, y)}` for fixed `(ρ, y)`. Here
`f_k` is built from Taylor polynomials at axis points, so it is defined and proved to expand `f` on
the axis region, the union of the balls of `Ω` centred on the axis, which contains the axis points
of `Ω` but in general not all of `Ω`; no symmetry or convexity of `Ω` is assumed. Values in
coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

namespace CliffordAnalysis

variable {a b : ℕ}

/-! ## The projection onto the axis -/

@[simp]
theorem euclideanSpaceEquiv_symm_apply_coord {n : ℕ} (w : EuclideanPoint n) (i : Fin n) :
    (euclideanSpaceEquiv n).symm w i = w i :=
  rfl

/-- The point `(0, y)` of the axis below `(x, y)`, in `EuclideanSpace`. -/
def axisProjection (v : EuclideanSpace ℝ (Fin (a + b))) : EuclideanSpace ℝ (Fin (a + b)) :=
  (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 (euclideanSpaceEquiv (a + b) v))

theorem axisProjection_apply_of_mem (v : EuclideanSpace ℝ (Fin (a + b))) {i : Fin (a + b)}
    (hi : i ∈ firstBlock a b) : euclideanSpaceEquiv (a + b) (axisProjection v) i = 0 := by
  simp [axisProjection, blockScale, hi, euclideanSpaceEquiv_apply_coord]

/-- The axis point below `v` is at most as far from an axis point `c` as `v`. -/
theorem norm_axisProjection_sub_le {c : EuclideanPoint (a + b)}
    (hc : ∀ i ∈ firstBlock a b, c i = 0) (v : EuclideanSpace ℝ (Fin (a + b))) :
    ‖axisProjection v - (euclideanSpaceEquiv (a + b)).symm c‖ ≤
      ‖v - (euclideanSpaceEquiv (a + b)).symm c‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : i ∈ firstBlock a b
  · have h1 : (axisProjection v - (euclideanSpaceEquiv (a + b)).symm c) i = 0 := by
      simp [axisProjection, blockScale, hi, hc i hi]
    rw [h1]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have h1 : (axisProjection v - (euclideanSpaceEquiv (a + b)).symm c) i =
        (v - (euclideanSpaceEquiv (a + b)).symm c) i := by
      simp [axisProjection, blockScale, hi]
    rw [h1]

/-! ## Compatibility on overlapping axis balls -/

section Overlap

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
include ha hb hΩ hf hD

/-- **The generalized Taylor functions about two centres on the axis agree on the overlap of their
balls** ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269, read about two centres]): for `c`, `c'` on the
axis, `B(c, R)` and `B(c', R')` in the domain, `f_k^{(c)} = f_k^{(c')}` on `B(c, R) ∩ B(c', R')`.
The overlap is convex, so connected, and contains the axis point `p = (0, y)` below each of its
points `(x, y)`; near `p` both functions are `f_k^{(p)}`
(`generalizedTaylorFunctionAt_eq_of_ball_subset`), and the identity theorem for monogenic
functions (`eqOn_of_smoothDirac_of_eventuallyEq`) carries the equality over the overlap. -/
theorem generalizedTaylorFunctionAt_eq_of_mem_inter {c c' : EuclideanPoint (a + b)}
    (hc : ∀ i ∈ firstBlock a b, c i = 0) (hc' : ∀ i ∈ firstBlock a b, c' i = 0) {R R' : ℝ}
    (hB : ball ((euclideanSpaceEquiv (a + b)).symm c) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (hB' : ball ((euclideanSpaceEquiv (a + b)).symm c') R' ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (k : ℕ) {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ ball ((euclideanSpaceEquiv (a + b)).symm c) R)
    (hv' : v ∈ ball ((euclideanSpaceEquiv (a + b)).symm c') R') :
    cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c k) v =
      cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c' k) v := by
  have hn : 2 ≤ a + b := by omega
  set e := euclideanSpaceEquiv (a + b) with he
  -- the overlap, open and connected
  obtain ⟨V, hVdef⟩ : ∃ V : Set (EuclideanSpace ℝ (Fin (a + b))),
      V = ball (e.symm c) R ∩ ball (e.symm c') R' := ⟨_, rfl⟩
  have hVo : IsOpen V := hVdef ▸ isOpen_ball.inter isOpen_ball
  have hVc : IsPreconnected V := hVdef ▸ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hVB : V ⊆ ball (e.symm c) R := hVdef ▸ Set.inter_subset_left
  have hVB' : V ⊆ ball (e.symm c') R' := hVdef ▸ Set.inter_subset_right
  have hUo : IsOpen (e.symm ⁻¹' V) := hVo.preimage e.symm.continuous
  have hUc : IsPreconnected (e.symm ⁻¹' V) := e.symm.toHomeomorph.isPreconnected_preimage.2 hVc
  obtain ⟨hm1, hm2⟩ := generalizedTaylorFunctionAt_monogenic ha hb hΩ hf hD hB k
  obtain ⟨hm1', hm2'⟩ := generalizedTaylorFunctionAt_monogenic ha hb hΩ hf hD hB' k
  have hUB : e.symm ⁻¹' V ⊆ e.symm ⁻¹' ball (e.symm c) R := Set.preimage_mono hVB
  have hUB' : e.symm ⁻¹' V ⊆ e.symm ⁻¹' ball (e.symm c') R' := Set.preimage_mono hVB'
  -- the axis point below `v`, and a ball about it in the overlap
  obtain ⟨p, hp⟩ : ∃ p : EuclideanPoint (a + b), p = e (axisProjection v) := ⟨_, rfl⟩
  have hpax : ∀ i ∈ firstBlock a b, p i = 0 := fun i hi => by
    rw [hp]; exact axisProjection_apply_of_mem v hi
  have hpe : e.symm p = axisProjection v := by rw [hp, ContinuousLinearEquiv.symm_apply_apply]
  have hpV : e.symm p ∈ V := by
    rw [hVdef, hpe]
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      exact (norm_axisProjection_sub_le hc v).trans_lt (by rwa [← dist_eq_norm, ← mem_ball])
    · rw [mem_ball, dist_eq_norm]
      exact (norm_axisProjection_sub_le hc' v).trans_lt (by rwa [← dist_eq_norm, ← mem_ball])
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hVo _ hpV
  -- near `p` both functions are `f_k^{(p)}`
  have hev : generalizedTaylorFunctionAt f c k =ᶠ[𝓝 p] generalizedTaylorFunctionAt f c' k := by
    have hnhds : e.symm ⁻¹' ball (e.symm p) ρ ∈ 𝓝 p :=
      (isOpen_ball.preimage e.symm.continuous).mem_nhds (mem_ball_self hρ)
    filter_upwards [hnhds] with x hx
    have h1 := generalizedTaylorFunctionAt_eq_of_ball_subset ha hb hΩ hf hD hc hpax hB
      (hρV.trans hVB) k hx
    have h2 := generalizedTaylorFunctionAt_eq_of_ball_subset ha hb hΩ hf hD hc' hpax hB'
      (hρV.trans hVB') k hx
    have h3 := h1.trans h2.symm
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, he,
      ContinuousLinearEquiv.apply_symm_apply] at h3
    exact (euclideanCliffordCoordinateEquiv (a + b)).injective h3
  have hpU : p ∈ e.symm ⁻¹' V := hpV
  have heq := eqOn_of_smoothDirac_of_eventuallyEq hn hUo hUc (hm1.mono hUB)
    (fun x hx => hm2 (hUB hx)) (hm1'.mono hUB') (fun x hx => hm2' (hUB' hx)) hpU hev
    (show e v ∈ e.symm ⁻¹' V by
      rw [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply, hVdef]; exact ⟨hv, hv'⟩)
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
  rw [heq]

end Overlap

/-! ## The generalized Taylor series over the axis balls of a domain -/

/-- `B(c, R)` is an **axis ball of `Ω`**: its centre `c` lies on the axis `{x = 0}` and it lies in
`Ω`. -/
def IsAxisBallIn (Ω : Set (EuclideanPoint (a + b))) (c : EuclideanPoint (a + b)) (R : ℝ) : Prop :=
  (∀ i ∈ firstBlock a b, c i = 0) ∧
    ball ((euclideanSpaceEquiv (a + b)).symm c) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω

/-- **The axis region of `Ω`**: the union of the axis balls of `Ω`. -/
def axisBallRegion (Ω : Set (EuclideanPoint (a + b))) : Set (EuclideanSpace ℝ (Fin (a + b))) :=
  {v | ∃ c R, IsAxisBallIn Ω c R ∧ v ∈ ball ((euclideanSpaceEquiv (a + b)).symm c) R}

theorem isOpen_axisBallRegion (Ω : Set (EuclideanPoint (a + b))) :
    IsOpen (axisBallRegion Ω) := by
  refine isOpen_iff_mem_nhds.2 fun v ⟨c, R, hcR, hv⟩ => ?_
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds hv) fun w hw => ⟨c, R, hcR, hw⟩

open Classical in
/-- **The generalized Taylor function of order `k` on the axis region of `Ω`**
([DSS92, II.5.2, Definition 5.2.1, p. 269]): `f_k^{(c)}` on each axis ball `B(c, R)` of `Ω`,
`0` off the axis region; well defined by `generalizedTaylorFunctionAt_eq_of_mem_inter`. -/
def generalizedTaylorFunctionOn (Ω : Set (EuclideanPoint (a + b)))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ) :
    EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
  fun x => if h : (euclideanSpaceEquiv (a + b)).symm x ∈ axisBallRegion Ω then
    generalizedTaylorFunctionAt f h.choose k x else 0

/-- **The generalized Taylor coefficient of order `k` on `Ω`** ([DSS92, II.5.1, Definition 5.1.4,
p. 268]): `T_k(f)(x, y) = (1/k!) ∂_t^k f_k(t x, y)|_{t=0}`, `f_k` glued over the axis balls. -/
def generalizedTaylorCoefficientOn (Ω : Set (EuclideanPoint (a + b)))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ)
    (z : EuclideanPoint (a + b)) : EuclideanCliffordCoordinates (a + b) :=
  fun s => iteratedDeriv k (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunctionOn Ω f k)
    (blockScale (firstBlock a b) t z) s) 0 / k.factorial

/-- Scaling `x` commutes with translating along the axis. -/
theorem blockScale_sub_of_axis {c : EuclideanPoint (a + b)} (hc : ∀ i ∈ firstBlock a b, c i = 0)
    (t : ℝ) (z : EuclideanPoint (a + b)) :
    blockScale (firstBlock a b) t (z - c) = blockScale (firstBlock a b) t z - c := by
  funext i
  simp only [blockScale, Pi.sub_apply]
  split_ifs with hi
  · rw [hc i hi]; ring
  · rfl

/-- `(0, y)` in `B(c, R)` reads as `(0, y) − c ∈ B(0, R)`. -/
theorem mem_ball_zero_blockScale_sub {c : EuclideanPoint (a + b)}
    (hc : ∀ i ∈ firstBlock a b, c i = 0) {R : ℝ} {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈
      ball ((euclideanSpaceEquiv (a + b)).symm c) R) :
    (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 (z - c)) ∈ ball 0 R := by
  rwa [blockScale_sub_of_axis hc, map_sub, mem_ball_zero_iff, ← dist_eq_norm]

section Glue

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
include ha hb hΩ hf hD

/-- **On every axis ball `B(c, R)` of `Ω`, the glued `f_k` is `f_k^{(c)}`.** -/
theorem cliffordCoordinatesL2_generalizedTaylorFunctionOn {c : EuclideanPoint (a + b)} {R : ℝ}
    (hcR : IsAxisBallIn Ω c R) (k : ℕ) {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ ball ((euclideanSpaceEquiv (a + b)).symm c) R) :
    cliffordCoordinatesL2 (generalizedTaylorFunctionOn Ω f k) v =
      cliffordCoordinatesL2 (generalizedTaylorFunctionAt f c k) v := by
  have hreg : (euclideanSpaceEquiv (a + b)).symm (euclideanSpaceEquiv (a + b) v) ∈
      axisBallRegion Ω := by
    rw [ContinuousLinearEquiv.symm_apply_apply]; exact ⟨c, R, hcR, hv⟩
  have hval : generalizedTaylorFunctionOn Ω f k (euclideanSpaceEquiv (a + b) v) =
      generalizedTaylorFunctionAt f hreg.choose k (euclideanSpaceEquiv (a + b) v) := by
    simp only [generalizedTaylorFunctionOn, hreg, ↓reduceDIte]
  obtain ⟨R₀, h₀, hv₀⟩ := hreg.choose_spec
  have hv₀' : v ∈ ball ((euclideanSpaceEquiv (a + b)).symm hreg.choose) R₀ := by
    simpa using hv₀
  have key := generalizedTaylorFunctionAt_eq_of_mem_inter ha hb hΩ hf hD h₀.1 hcR.1 h₀.2 hcR.2 k
    hv₀' hv
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply] at key ⊢
  rw [hval]
  exact key

/-- On every axis ball of `Ω`, the glued `f_k` is `f_k^{(c)}`, as functions. -/
theorem generalizedTaylorFunctionOn_eqOn {c : EuclideanPoint (a + b)} {R : ℝ}
    (hcR : IsAxisBallIn Ω c R) (k : ℕ) :
    Set.EqOn (generalizedTaylorFunctionOn Ω f k) (generalizedTaylorFunctionAt f c k)
      ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball ((euclideanSpaceEquiv (a + b)).symm c) R) :=
  fun x hx => by
    have h := cliffordCoordinatesL2_generalizedTaylorFunctionOn ha hb hΩ hf hD hcR k hx
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
      ContinuousLinearEquiv.apply_symm_apply] at h
    exact (euclideanCliffordCoordinateEquiv (a + b)).injective h

/-- **The glued `f_k` is monogenic on the axis region of `Ω`.** -/
theorem generalizedTaylorFunctionOn_monogenic (k : ℕ) :
    CliffordContDiffOn 2 (generalizedTaylorFunctionOn Ω f k)
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹' axisBallRegion Ω) ∧
      Set.EqOn (smoothDirac (generalizedTaylorFunctionOn Ω f k)) 0
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹' axisBallRegion Ω) := by
  set e := euclideanSpaceEquiv (a + b) with he
  refine ⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨c, R, hcR, hxc⟩ := hx
    refine ⟨e.symm ⁻¹' ball (e.symm c) R, isOpen_ball.preimage e.symm.continuous, hxc, ?_⟩
    refine ((generalizedTaylorFunctionAt_monogenic ha hb hΩ hf hD hcR.2 k).1.mono
      Set.inter_subset_right).congr fun y hy => ?_
    simp only [cliffordCoordinates_apply]
    rw [generalizedTaylorFunctionOn_eqOn ha hb hΩ hf hD hcR k hy.2]
  · obtain ⟨c, R, hcR, hxc⟩ := hx
    have hev : generalizedTaylorFunctionOn Ω f k =ᶠ[𝓝 x] generalizedTaylorFunctionAt f c k :=
      Filter.eventually_of_mem ((isOpen_ball.preimage e.symm.continuous).mem_nhds hxc)
        fun y hy => generalizedTaylorFunctionOn_eqOn ha hb hΩ hf hD hcR k hy
    rw [smoothDirac_congr_of_eventuallyEq hev]
    exact (generalizedTaylorFunctionAt_monogenic ha hb hΩ hf hD hcR.2 k).2 hxc

/-- **The generalized Taylor series on the axis region of `Ω`** ([DSS92, II.5.2, Theorem 5.2.2 (i),
p. 269]): `f = ∑_k f_k` pointwise on the union of the axis balls of `Ω`, in coordinates. -/
theorem hasSum_generalizedTaylorFunctionOn {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ axisBallRegion Ω) :
    HasSum (fun k => cliffordCoordinatesL2 (generalizedTaylorFunctionOn Ω f k) v)
      (cliffordCoordinatesL2 f v) := by
  obtain ⟨c, R, hcR, hvc⟩ := hv
  refine (hasSum_generalizedTaylorFunctionAt ha hb hΩ hf hD hcR.2 hvc).congr_fun fun k => ?_
  exact cliffordCoordinatesL2_generalizedTaylorFunctionOn ha hb hΩ hf hD hcR k hvc

/-- **The generalized Taylor series converges uniformly on compact subsets of the axis region of
`Ω`** ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]). -/
theorem tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionOn :
    TendstoLocallyUniformlyOn
      (fun N v => ∑ k ∈ Finset.range N,
        cliffordCoordinatesL2 (generalizedTaylorFunctionOn Ω f k) v)
      (cliffordCoordinatesL2 f) atTop (axisBallRegion Ω) := by
  intro u hu v hv
  obtain ⟨c, R, hcR, hvc⟩ := hv
  have hloc := (tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionAt ha hb hΩ hf hD
    hcR.2).congr fun N w hw => (Finset.sum_congr rfl fun k _ =>
      (cliffordCoordinatesL2_generalizedTaylorFunctionOn ha hb hΩ hf hD hcR k hw).symm :)
  obtain ⟨t, ht, hev⟩ := hloc u hu v hvc
  refine ⟨t, ?_, hev⟩
  rw [(isOpen_ball.nhdsWithin_eq hvc)] at ht
  exact mem_nhdsWithin_of_mem_nhds ht

/-- **The glued coefficient is `T_k^{(c)}(f)` near every axis ball** ([DSS92, II.5.1, Definition
5.1.4, p. 268; II.5.2, Theorem 5.2.2 (ii), p. 269]): for `(x, y)` with `(0, y)` in an axis ball
`B(c, R)` of `Ω`, the glued `T_k(f)(x, y)` is `T_k(f(· + c))(x, y − c)`; so the coefficients about
the axis points glue. -/
theorem generalizedTaylorCoefficientOn_eq {c : EuclideanPoint (a + b)} {R : ℝ}
    (hcR : IsAxisBallIn Ω c R) (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈
      ball ((euclideanSpaceEquiv (a + b)).symm c) R) :
    generalizedTaylorCoefficientOn Ω f k z = generalizedTaylorCoefficientAt f c k z := by
  set e := euclideanSpaceEquiv (a + b) with he
  funext s
  simp only [generalizedTaylorCoefficientOn, generalizedTaylorCoefficientAt,
    generalizedTaylorCoefficient]
  congr 1
  have hfun : (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunction (fun x => f (x + c)) k)
      (blockScale (firstBlock a b) t (z - c)) s) =
      fun t => cliffordCoordinates (generalizedTaylorFunctionAt f c k)
        (blockScale (firstBlock a b) t z) s := by
    funext t
    simp only [blockScale_sub_of_axis hcR.1, cliffordCoordinates_apply, generalizedTaylorFunctionAt]
  rw [hfun]
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  have hcont : Continuous fun t : ℝ => blockScale (firstBlock a b) t z := by
    refine continuous_pi fun i => ?_
    simp only [blockScale]
    split_ifs <;> fun_prop
  have hmem : e.symm ⁻¹' ball (e.symm c) R ∈ 𝓝 (blockScale (firstBlock a b) 0 z) :=
    (isOpen_ball.preimage e.symm.continuous).mem_nhds hz
  filter_upwards [hcont.continuousAt.preimage_mem_nhds hmem] with t ht
  simp only [cliffordCoordinates_apply]
  rw [generalizedTaylorFunctionOn_eqOn ha hb hΩ hf hD hcR k ht]

end Glue

/-! ## The glued coefficients -/

section GlueCoefficient

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
include ha hb hΩ hf hD

/-- **`t^{−k} f_k(t x, y) → T_k(f)(x, y)`** as `t → 0+` on the axis region of `Ω`
([DSS92, II.5.2, Theorem 5.2.2 (ii), p. 269; II.5.1, Definition 5.1.4, p. 268]), for `(0, y)` in
an axis ball of `Ω`, `f_k` and `T_k(f)` glued, in coordinates. -/
theorem tendsto_generalizedTaylorCoefficientOn (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈
      axisBallRegion Ω) :
    Tendsto (fun t : ℝ => (t ^ k)⁻¹ • cliffordCoordinates (generalizedTaylorFunctionOn Ω f k)
        (blockScale (firstBlock a b) t z)) (𝓝[>] 0)
      (𝓝 (generalizedTaylorCoefficientOn Ω f k z)) := by
  obtain ⟨c, R, hcR, hzc⟩ := hz
  obtain ⟨hF, hFD⟩ := monogenic_comp_add hf hD c
  have h := tendsto_generalizedTaylorCoefficient ha hb (isOpen_preimage_add hΩ c) hF hFD
    (ball_zero_subset_preimage_add hcR.2) k (mem_ball_zero_blockScale_sub hcR.1 hzc)
  rw [generalizedTaylorCoefficientOn_eq ha hb hΩ hf hD hcR k hzc]
  refine h.congr' ?_
  have hcont : Continuous fun t : ℝ => blockScale (firstBlock a b) t z := by
    refine continuous_pi fun i => ?_
    simp only [blockScale]
    split_ifs <;> fun_prop
  have hmem : (euclideanSpaceEquiv (a + b)).symm ⁻¹'
      ball ((euclideanSpaceEquiv (a + b)).symm c) R ∈ 𝓝 (blockScale (firstBlock a b) 0 z) :=
    (isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous).mem_nhds hzc
  filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds hmem)] with t ht
  congr 1
  funext s
  simp only [cliffordCoordinates_apply]
  rw [generalizedTaylorFunctionOn_eqOn ha hb hΩ hf hD hcR k ht, generalizedTaylorFunctionAt,
    blockScale_sub_of_axis hcR.1]

/-- **The glued `T_k(f)` is homogeneous of degree `k` in `x`** ([DSS92, II.5.1, Definition 5.1.4,
p. 268]): `T_k(f)(r x, y) = r^k T_k(f)(x, y)`, `r > 0`, for `(0, y)` in the axis region of `Ω`. -/
theorem generalizedTaylorCoefficientOn_blockScale (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈
      axisBallRegion Ω) {r : ℝ} (hr : 0 < r) :
    generalizedTaylorCoefficientOn Ω f k (blockScale (firstBlock a b) r z) =
      r ^ k • generalizedTaylorCoefficientOn Ω f k z := by
  obtain ⟨c, R, hcR, hzc⟩ := hz
  obtain ⟨hF, hFD⟩ := monogenic_comp_add hf hD c
  have hzc' : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0
      (blockScale (firstBlock a b) r z)) ∈ ball ((euclideanSpaceEquiv (a + b)).symm c) R := by
    rwa [blockScale_blockScale, zero_mul]
  rw [generalizedTaylorCoefficientOn_eq ha hb hΩ hf hD hcR k hzc,
    generalizedTaylorCoefficientOn_eq ha hb hΩ hf hD hcR k hzc', generalizedTaylorCoefficientAt,
    generalizedTaylorCoefficientAt, ← blockScale_sub_of_axis hcR.1]
  exact generalizedTaylorCoefficient_blockScale ha hb (isOpen_preimage_add hΩ c) hF hFD
    (ball_zero_subset_preimage_add hcR.2) k (mem_ball_zero_blockScale_sub hcR.1 hzc) hr

/-- **The glued `T_k(f)(·, y)` is an inner spherical monogenic of degree `k` in `x`**
([DSS92, II.5.1, Theorem 5.1.3 (i), p. 268; II.5.2, Theorem 5.2.2 (ii), p. 269]): for `(0, y)` in
the axis region of `Ω` there is a polynomial `P` with `∂_x P = 0` and `E_x P = k P` such that
`T_k(f)(x, y) = P(x, y)` for every `x`; translated from the axis ball about `c` by `τ_{−c}`, which
keeps `M⁺(k)` of the block `x`. -/
theorem exists_generalizedTaylorCoefficientOn_eq (k : ℕ) {y : EuclideanPoint b}
    (hy : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ axisBallRegion Ω) :
    ∃ P ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) (fun _ => k),
      ∀ x : EuclideanPoint a, generalizedTaylorCoefficientOn Ω f k (Fin.append x y) =
        cliffordCoordinates (cliffordPolynomialRealize (a + b) P) (Fin.append x y) := by
  obtain ⟨c, R, hcR, hyc⟩ := hy
  obtain ⟨hF, hFD⟩ := monogenic_comp_add hf hD c
  obtain ⟨y', hy'⟩ : ∃ y' : EuclideanPoint b, y' = fun j => y j - c (Fin.natAdd a j) :=
    ⟨_, rfl⟩
  have happend : ∀ x : EuclideanPoint a, Fin.append x y - c = Fin.append x y' := fun x => by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [hcR.1 _ (castAdd_mem_firstBlock i)]
    · simp [hy']
  have hz0 : ∀ x : EuclideanPoint a, (euclideanSpaceEquiv (a + b)).symm
      (blockScale (firstBlock a b) 0 (Fin.append x y)) ∈
        ball ((euclideanSpaceEquiv (a + b)).symm c) R := fun x => by
    rwa [blockScale_firstBlock_append, zero_smul]
  have hy0 : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y') ∈ ball 0 R := by
    have h := mem_ball_zero_blockScale_sub hcR.1 (hz0 0)
    rwa [happend, blockScale_firstBlock_append, zero_smul] at h
  obtain ⟨P, hP, hPeq⟩ := exists_generalizedTaylorCoefficient_eq ha hb (isOpen_preimage_add hΩ c)
    hF hFD (ball_zero_subset_preimage_add hcR.2) k hy0
  have hneg : ∀ i ∈ twoBlocks a b 0, (-c) i = 0 := fun i hi => by
    simp [hcR.1 i hi]
  refine ⟨polynomialTranslate (-c) P, polynomialTranslate_mem_blockMonogenicSubmodule hneg hP,
    fun x => ?_⟩
  rw [generalizedTaylorCoefficientOn_eq ha hb hΩ hf hD hcR k (hz0 x),
    generalizedTaylorCoefficientAt,
    happend, hPeq x, cliffordCoordinates_apply, cliffordCoordinates_apply,
    cliffordPolynomialRealize_polynomialTranslate, ← sub_eq_add_neg, happend]

end GlueCoefficient

/-! ## The glued `f_k` lie in `T_k`, and the decomposition is unique -/

/-- Functions equal near `y₀` have the same Taylor polynomials at `y₀`. -/
theorem taylorPolynomial_congr_of_eventuallyEq {n : ℕ}
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {y₀ : EuclideanSpace ℝ (Fin n)}
    (h : cliffordCoordinatesL2 f =ᶠ[𝓝 y₀] cliffordCoordinatesL2 g) (d : ℕ) :
    taylorPolynomial f y₀ d = taylorPolynomial g y₀ d := by
  refine cliffordPolynomialRealize_injective n ?_
  rw [cliffordPolynomialRealize_taylorPolynomial, cliffordPolynomialRealize_taylorPolynomial]
  congr 1
  funext x
  simp only [cliffordTaylorTerm]
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h d).eq_of_nhds]

section GlueUniqueness

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
include ha hb hΩ hf hD

/-- **The glued `f_k` lies in `T_k` about every axis point of the axis region** ([DSS92, II.5.2,
p. 269, the image of `Π(k)`]): its Taylor polynomials at the centre `c` of an axis ball of `Ω` are
`Π(k)` of those of `f`. -/
theorem taylorPolynomial_generalizedTaylorFunctionOn {c : EuclideanPoint (a + b)} {R : ℝ}
    (hcR : IsAxisBallIn Ω c R) (hR : 0 < R) (k d : ℕ) :
    taylorPolynomial (generalizedTaylorFunctionOn Ω f k) ((euclideanSpaceEquiv (a + b)).symm c) d =
      blockProjection (twoBlocks a b) 0 k
        (taylorPolynomial f ((euclideanSpaceEquiv (a + b)).symm c) d) := by
  rw [← taylorPolynomial_generalizedTaylorFunctionAt ha hb hΩ hf hD hcR.2 hR k d]
  refine taylorPolynomial_congr_of_eventuallyEq (Filter.eventually_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self hR)) fun v hv => ?_) d
  exact cliffordCoordinatesL2_generalizedTaylorFunctionOn ha hb hΩ hf hD hcR k hv

/-- **The generalized Taylor series on the axis region of `Ω` is unique** ([DSS92, II.5.2,
Theorem 5.2.2 (i), p. 269, "in a unique way"]): if `f = ∑_k h_k` locally uniformly on the axis
region of `Ω`, each `h_k` monogenic there with Taylor polynomials kept by `Π(k)` at the centre of
every axis ball of `Ω` of positive radius, then `h_k` is the glued `f_k` on the axis region. On
each axis ball `B(c, R)` this is the uniqueness about the origin
(`eq_generalizedTaylorFunction_of_tendstoLocallyUniformlyOn`) for the translates by `c`. -/
theorem eq_generalizedTaylorFunctionOn_of_tendstoLocallyUniformlyOn
    {h : ℕ → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hh : ∀ j, CliffordContDiffOn 2 (h j)
      ((euclideanSpaceEquiv (a + b)).symm ⁻¹' axisBallRegion Ω))
    (hDh : ∀ j, Set.EqOn (smoothDirac (h j)) 0
      ((euclideanSpaceEquiv (a + b)).symm ⁻¹' axisBallRegion Ω))
    (hclass : ∀ c R, IsAxisBallIn Ω c R → 0 < R → ∀ j d, blockProjection (twoBlocks a b) 0 j
      (taylorPolynomial (h j) ((euclideanSpaceEquiv (a + b)).symm c) d) =
        taylorPolynomial (h j) ((euclideanSpaceEquiv (a + b)).symm c) d)
    (hconv : TendstoLocallyUniformlyOn
      (fun N v => ∑ j ∈ Finset.range N, cliffordCoordinatesL2 (h j) v)
      (cliffordCoordinatesL2 f) atTop (axisBallRegion Ω))
    (k : ℕ) {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ axisBallRegion Ω) :
    cliffordCoordinatesL2 (h k) v =
      cliffordCoordinatesL2 (generalizedTaylorFunctionOn Ω f k) v := by
  obtain ⟨c, R, hcR, hvc⟩ := hv
  set e := euclideanSpaceEquiv (a + b) with he
  have hR : 0 < R := pos_of_mem_ball hvc
  have hreg : IsOpen (e.symm ⁻¹' axisBallRegion Ω) :=
    (isOpen_axisBallRegion Ω).preimage e.symm.continuous
  -- the translates by `c`, on a common open set
  obtain ⟨Ω₂, hΩ₂def⟩ : ∃ Ω₂ : Set (EuclideanPoint (a + b)),
      Ω₂ = (· + c) ⁻¹' (Ω ∩ e.symm ⁻¹' axisBallRegion Ω) := ⟨_, rfl⟩
  have hΩ₂ : IsOpen Ω₂ := hΩ₂def ▸ isOpen_preimage_add (hΩ.inter hreg) c
  have hΩ₂l : Ω₂ ⊆ (· + c) ⁻¹' Ω := hΩ₂def ▸ Set.preimage_mono Set.inter_subset_left
  have hΩ₂r : Ω₂ ⊆ (· + c) ⁻¹' (e.symm ⁻¹' axisBallRegion Ω) :=
    hΩ₂def ▸ Set.preimage_mono Set.inter_subset_right
  have hB2 : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ e ⁻¹' Ω₂ := fun w hw => by
    rw [hΩ₂def]
    have h1 : w + e.symm c ∈ ball (e.symm c) R := by
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff]
    refine ⟨?_, ?_⟩
    · have := hcR.2 h1
      simpa [he] using this
    · show e.symm (e w + c) ∈ axisBallRegion Ω
      have h2 : e.symm (e w + c) = w + e.symm c := by simp
      rw [h2]
      exact ⟨c, R, hcR, h1⟩
  obtain ⟨hF, hFD⟩ := monogenic_comp_add hf hD c
  have hH : ∀ j, CliffordContDiffOn 2 (fun x => h j (x + c)) Ω₂ ∧
      Set.EqOn (smoothDirac fun x => h j (x + c)) 0 Ω₂ := fun j => by
    obtain ⟨h1, h2⟩ := monogenic_comp_add (hh j) (hDh j) c
    exact ⟨h1.mono hΩ₂r, fun x hx => h2 (hΩ₂r hx)⟩
  have hHclass : ∀ j d, blockProjection (twoBlocks a b) 0 j
      (taylorPolynomial (fun x => h j (x + c)) 0 d) = taylorPolynomial (fun x => h j (x + c)) 0 d :=
    fun j d => by rw [taylorPolynomial_comp_add]; exact hclass c R hcR hR j d
  have hmaps : Set.MapsTo (fun w => w + e.symm c) (ball (0 : EuclideanSpace ℝ (Fin (a + b))) R)
      (axisBallRegion Ω) := fun w hw => ⟨c, R, hcR, by
        rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff]⟩
  have hconv' : TendstoLocallyUniformlyOn
      (fun N w => ∑ j ∈ Finset.range N, cliffordCoordinatesL2 (fun x => h j (x + c)) w)
      (cliffordCoordinatesL2 fun x => f (x + c)) atTop (ball 0 R) := by
    refine ((hconv.comp (fun w => w + e.symm c) hmaps
      (continuous_id.add continuous_const).continuousOn).congr fun N w _ => ?_).congr_right
        fun w _ => ?_
    · simp only [Function.comp_apply, cliffordCoordinatesL2_comp_add]
      rfl
    · simp only [Function.comp_apply, cliffordCoordinatesL2_comp_add]
      rfl
  have hw : v - e.symm c ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R := by
    rwa [mem_ball_zero_iff, ← dist_eq_norm]
  have key := eq_generalizedTaylorFunction_of_tendstoLocallyUniformlyOn ha hb hΩ₂
    (hF.mono hΩ₂l) (fun x hx => hFD (hΩ₂l hx)) hB2 (fun j => (hH j).1) (fun j => (hH j).2)
    hHclass hconv' k hw
  rw [cliffordCoordinatesL2_generalizedTaylorFunctionOn ha hb hΩ hf hD hcR k hvc,
    cliffordCoordinatesL2_generalizedTaylorFunctionAt, ← key, cliffordCoordinatesL2_comp_add,
    sub_add_cancel]

end GlueUniqueness

end CliffordAnalysis

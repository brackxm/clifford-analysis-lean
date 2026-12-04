/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregular
public import CliffordAnalysis.FunctionTheory.CK.CKSubconstant

/-!
# The maximum modulus theorem for biregular functions

[BP84, Theorem 2.8, p. 13]: a biregular `f` in an open connected `Ω ⊆ ℝ^{n+1} × ℝ^{n+1}`, `n ≥ 1`,
whose modulus `|f|₀` attains its maximum over `Ω` is constant
(`eq_of_isCKBiregular_of_forall_norm_le`).

## The argument

* On every slice the coordinates of `f` are harmonic and real-analytic: in `x`, `f(·, y)` is
  monogenic; in `y`, `f(x, ·)` is right monogenic, and its reverse monogenic
  (`harmonicOnNhd_ckCoords_of_ckPointRightDirac`, `analyticOnNhd_ckCoords_of_ckPointRightDirac`).
* At the maximum `q`, the strong maximum principle on the slices through `q` makes `f` equal to
  `f(q)` on a bi-ball about `q`.
* The set of points near which `f = f(q)` is open, and closed in `Ω`: a bi-ball `B₁ × B₂ ⊆ Ω` meeting
  it contains a small bi-ball where `f = f(q)`, and the identity theorem, slice by slice, spreads
  the equality to `B₁ × B₂`.  `Ω` is connected.

No joint continuity of `f` is used.

[BP84, Corollaries 2.9–2.10, p. 14]: for `Ω` bounded and `f` continuous on `Ω̄`, the maximum of
`|f|₀` over `Ω̄` is on `∂Ω` (`exists_frontier_norm_le_of_isCKBiregular`), and for `Ω = Ω_x × Ω_y` on
`∂Ω_x × ∂Ω_y` (`exists_frontier_prod_norm_le_of_isCKBiregular`): the maximum principle in `y` on the
slices through `x ∈ Ω_x` passes to `x ∈ Ω̄_x` by the uniform continuity of `|f|₀` on the compact
`Ω̄` (`le_of_forall_frontier_le_of_uniformContinuousOn`), then in `x`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-- **The coordinates of a right monogenic function are harmonic**, `n ≥ 1`. -/
theorem harmonicOnNhd_ckCoords_of_ckPointRightDirac (hn : 1 ≤ n)
    {w : Set (EuclideanPoint (n + 1))} (hw : IsOpen w)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiffOn ℝ 1 (fun x => 𝔈 n (h x)) w) (hD : EqOn (ckPointRightDirac h) 0 w) :
    HarmonicOnNhd (fun z => 𝔈 n (h (𝔢 z))) (𝔢 ⁻¹' w) := by
  have hD' : EqOn (ckPointDirac fun y => rev (h y)) 0 w := fun y hy => by
    have h1 := hD hy
    rw [ckPointRightDirac_eq_reverse] at h1
    have h2 := congrArg rev h1
    rwa [CliffordAlgebra.reverse_reverse, Pi.zero_apply, map_zero] at h2
  have hH := (harmonicOnNhd_ckCoords_of_ckPointDirac hn hw (contDiffOn_reverse hh) hD').comp_CLM
    (reverseCoordEquiv n : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
  convert hH using 1
  funext z
  simp [coords_reverse, reverseCoordEquiv_reverseCoordEquiv]

/-- **A monogenic function has analytic coordinates**, `n ≥ 1`. -/
theorem analyticOnNhd_ckCoords_of_ckPointDirac (hn : 1 ≤ n) {w : Set (EuclideanPoint (n + 1))}
    (hw : IsOpen w) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiffOn ℝ 1 (fun x => 𝔈 n (g x)) w) (hD : EqOn (ckPointDirac g) 0 w) :
    AnalyticOnNhd ℝ (fun x => 𝔈 n (g x)) w :=
  analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero hn hw (k := 1)
    (contDiffOn_of_ckPointDirac_eqOn hn hw hg (g := fun _ => 0) (by simp [contDiffOn_const]) hD) hD

/-- **A right monogenic function has analytic coordinates**, `n ≥ 1`. -/
theorem analyticOnNhd_ckCoords_of_ckPointRightDirac (hn : 1 ≤ n)
    {w : Set (EuclideanPoint (n + 1))} (hw : IsOpen w)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiffOn ℝ 1 (fun x => 𝔈 n (h x)) w) (hD : EqOn (ckPointRightDirac h) 0 w) :
    AnalyticOnNhd ℝ (fun x => 𝔈 n (h x)) w := by
  have hD' : EqOn (ckPointDirac fun y => rev (h y)) 0 w := fun y hy => by
    have h1 := hD hy
    rw [ckPointRightDirac_eq_reverse] at h1
    have h2 := congrArg rev h1
    rwa [CliffordAlgebra.reverse_reverse, Pi.zero_apply, map_zero] at h2
  have hA := (((reverseCoordEquiv n : EuclideanCliffordCoordinates n →L[ℝ]
    EuclideanCliffordCoordinates n)).analyticOnNhd univ).comp
    (analyticOnNhd_ckCoords_of_ckPointDirac hn hw (contDiffOn_reverse hh) hD') fun _ _ => mem_univ _
  convert hA using 1
  funext x
  simp [coords_reverse, reverseCoordEquiv_reverseCoordEquiv]

/-- **The strong maximum principle on a ball**, for a function with harmonic coordinates: if
`∑_A g_A²` attains its maximum over a ball `B ⊆ w` at `a ∈ B`, then `g = g(a)` on `B`. -/
theorem eqOn_ball_of_sum_sq_le (hn : 1 ≤ n) {w : Set (EuclideanPoint (n + 1))}
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : HarmonicOnNhd (fun z => 𝔈 n (g (𝔢 z))) (𝔢 ⁻¹' w)) {c : EuclideanPoint (n + 1)} {r : ℝ}
    (hB : ball c r ⊆ w) {a : EuclideanPoint (n + 1)} (ha : a ∈ ball c r)
    (hmax : ∀ x ∈ ball c r, ∑ s, (𝔈 n (g x) s) ^ 2 ≤ ∑ s, (𝔈 n (g a) s) ^ 2) :
    ∀ x ∈ ball c r, g x = g a := by
  have hpre : 𝔢 ⁻¹' ball c r = (𝔢).symm '' ball c r := ((𝔢).image_symm_eq_preimage _).symm
  have hconn : IsPreconnected (𝔢 ⁻¹' ball c r) := by
    rw [hpre]
    exact (convex_ball c r).isPreconnected.image _ (𝔢).symm.continuous.continuousOn
  have h := eqOn_of_isMaxOn_sum_sq_of_harmonicOnNhd (n := n + 1) (by omega)
    (u := fun z => 𝔈 n (g (𝔢 z))) (isOpen_ball.preimage (𝔢).continuous) hconn
    (hg.mono (preimage_mono hB)) (x₀ := (𝔢).symm a) (by simpa using ha)
    (fun z hz => by simpa using hmax (𝔢 z) hz)
  intro x hx
  have := h ((𝔢).symm x) (by simpa using hx)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at this
  exact (𝔈 n).injective this

/-- **The identity theorem on a ball**, for a function with analytic coordinates: equal to `c` on
a nonempty open `W ⊆ B`, it is `c` on the ball `B ⊆ w`. -/
theorem eqOn_ball_of_eqOn_open {w : Set (EuclideanPoint (n + 1))}
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : AnalyticOnNhd ℝ (fun x => 𝔈 n (g x)) w) {c : EuclideanPoint (n + 1)} {r : ℝ}
    (hB : ball c r ⊆ w) {z₀ : EuclideanPoint (n + 1)} (hz₀ : z₀ ∈ ball c r) {v : EuclideanCliffordAlgebra n}
    (hev : ∀ᶠ x in 𝓝 z₀, g x = v) : ∀ x ∈ ball c r, g x = v := by
  have h := (hg.mono hB).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 𝔈 n v)
    analyticOnNhd_const (convex_ball c r).isPreconnected hz₀ (hev.mono fun x hx => by
      show 𝔈 n (g x) = 𝔈 n v
      rw [hx])
  exact fun x hx => (𝔈 n).injective (h hx)

/-- **The maximum modulus theorem for biregular functions** [BP84, Theorem 2.8, p. 13], `n ≥ 1`:
for `f` biregular in an open connected `Ω`, if `|f(p)|₀ ≤ |f(q)|₀` on `Ω` for some `q ∈ Ω`, then
`f = f(q)` on `Ω`. -/
theorem eq_of_isCKBiregular_of_forall_norm_le (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hc : IsPreconnected Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hq : q ∈ Ω)
    (hmax : ∀ p ∈ Ω, ‖CliffordSelf.ofCl (f p)‖ ≤ ‖CliffordSelf.ofCl (f q)‖) :
    ∀ p ∈ Ω, f p = f q := by
  have hxs : ∀ y, IsOpen {x | (x, y) ∈ Ω} := fun y =>
    hΩ.preimage (continuous_id.prodMk continuous_const)
  have hys : ∀ x, IsOpen {y | (x, y) ∈ Ω} := fun x =>
    hΩ.preimage (continuous_const.prodMk continuous_id)
  have hL : ∀ y, EqOn (ckPointDirac fun x => f (x, y)) 0 {x | (x, y) ∈ Ω} := fun y x hx =>
    hf.2.2.1 (x, y) hx
  have hR : ∀ x, EqOn (ckPointRightDirac fun y => f (x, y)) 0 {y | (x, y) ∈ Ω} := fun x y hy =>
    hf.2.2.2 (x, y) hy
  have anL := fun y => analyticOnNhd_ckCoords_of_ckPointDirac hn (hxs y) (hf.1 y) (hL y)
  have anR := fun x => analyticOnNhd_ckCoords_of_ckPointRightDirac hn (hys x) (hf.2.1 x) (hR x)
  have hsum : ∀ p ∈ Ω, ∑ s, (𝔈 n (f p) s) ^ 2 ≤ ∑ s, (𝔈 n (f q) s) ^ 2 := fun p hp => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hmax p hp) 2
    rw [sq_norm_ofCl, sq_norm_ofCl] at h
    exact le_of_mul_le_mul_left h (by positivity)
  have hbiball : ∀ p ∈ Ω, ∃ r > 0, ball p.1 r ×ˢ ball p.2 r ⊆ Ω := fun p hp => by
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ p hp
    exact ⟨r, hr, by rw [ball_prod_same, Prod.mk.eta]; exact hrΩ⟩
  -- equality near a point of a bi-ball spreads to the bi-ball, slice by slice
  have hspread : ∀ p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1), ∀ r : ℝ,
      ball p.1 r ×ˢ ball p.2 r ⊆ Ω → ∀ u ∈ ball p.1 r, ∀ v ∈ ball p.2 r,
      (∀ᶠ p' in 𝓝 (u, v), f p' = f q) → ∀ x ∈ ball p.1 r, ∀ y ∈ ball p.2 r, f (x, y) = f q := by
    intro p r hsub u hu v hv hev x hx y hy
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
    have h1 : ∀ x' ∈ U ∩ ball p.1 r, ∀ y' ∈ ball p.2 r, f (x', y') = f q := fun x' hx' =>
      eqOn_ball_of_eqOn_open (anR x') (fun y' hy' => hsub ⟨hx'.2, hy'⟩) hv
        (Filter.mem_of_superset hV fun y' hy' => hUV ⟨hx'.1, hy'⟩)
    exact eqOn_ball_of_eqOn_open (anL y) (fun x' hx' => hsub ⟨hx', hy⟩) hu
      (Filter.mem_of_superset (Filter.inter_mem hU (isOpen_ball.mem_nhds hu))
        fun x' hx' => h1 x' hx' y hy) x hx
  -- at the maximum
  obtain ⟨r, hr, hsub⟩ := hbiball q hq
  have hq1 : ∀ x ∈ ball q.1 r, f (x, q.2) = f q := by
    have h := eqOn_ball_of_sum_sq_le hn (harmonicOnNhd_ckCoords_of_ckPointDirac hn (hxs q.2)
      (hf.1 q.2) (hL q.2)) (fun x hx => hsub ⟨hx, mem_ball_self hr⟩) (mem_ball_self hr)
      (fun x hx => hsum _ (hsub ⟨hx, mem_ball_self hr⟩))
    simpa using h
  have hq2 : ∀ x ∈ ball q.1 r, ∀ y ∈ ball q.2 r, f (x, y) = f q := fun x hx y hy => by
    have h := eqOn_ball_of_sum_sq_le hn (harmonicOnNhd_ckCoords_of_ckPointRightDirac hn (hys x)
      (hf.2.1 x) (hR x)) (fun y hy => hsub ⟨hx, hy⟩) (mem_ball_self hr)
      (fun y hy => by rw [hq1 x hx]; exact hsum _ (hsub ⟨hx, hy⟩))
    rw [h y hy, hq1 x hx]
  have hbn : ∀ p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1), ∀ r : ℝ, 0 < r →
      ball p.1 r ×ˢ ball p.2 r ∈ 𝓝 p := fun p r hr => by
    rw [ball_prod_same, Prod.mk.eta]; exact ball_mem_nhds p hr
  -- the clopen argument
  have hsubU : Ω ⊆ {p | ∀ᶠ p' in 𝓝 p, f p' = f q} := by
    refine hc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨q, hq, Filter.mem_of_superset (hbn q r hr) fun p hp => by
        simpa using hq2 p.1 hp.1 p.2 hp.2⟩ ?_
    rintro p ⟨hpc, hpΩ⟩
    obtain ⟨r', hr', hsub'⟩ := hbiball p hpΩ
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hev⟩ := mem_closure_iff_nhds.1 hpc _ (hbn p r' hr')
    exact Filter.mem_of_superset (hbn p r' hr') fun p' hp' => by
      simpa using hspread p r' hsub' u hu v hv hev p'.1 hp'.1 p'.2 hp'.2
  exact fun p hp => (hsubU hp).self_of_nhds

/-- Biregularity restricts to an open subset. -/
theorem IsCKBiregular.mono {Ω Ω' : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (h : Ω' ⊆ Ω) : IsCKBiregular Ω' f :=
  ⟨fun y => (hf.1 y).mono fun _ hx => h hx, fun x => (hf.2.1 x).mono fun _ hy => h hy,
    fun p hp => hf.2.2.1 p (h hp), fun p hp => hf.2.2.2 p (h hp)⟩

/-- **[BP84, Corollary 2.9], p. 14**, `n ≥ 1`: for `f` biregular in the open bounded `Ω` and
continuous on `Ω̄`, every value of `|f|₀` on `Ω̄` is bounded by one on `∂Ω`. -/
theorem exists_frontier_norm_le_of_isCKBiregular (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (hcont : ContinuousOn (fun p => 𝔈 n (f p)) (closure Ω)) :
    ∀ p ∈ closure Ω, ∃ q ∈ frontier Ω, ‖CliffordSelf.ofCl (f p)‖ ≤ ‖CliffordSelf.ofCl (f q)‖ := by
  intro p hp
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  have hN : ContinuousOn (fun p => ‖CliffordSelf.ofCl (f p)‖) (closure Ω) := by
    have hL : Continuous fun a : EuclideanCliffordCoordinates n =>
        ‖CliffordSelf.ofCl ((𝔈 n).symm a)‖ :=
      continuous_norm.comp (LinearMap.continuous_of_finiteDimensional
        (show EuclideanCliffordCoordinates n →ₗ[ℝ] CliffordSelf n from (𝔈 n).symm.toLinearMap))
    exact (hL.comp_continuousOn hcont).congr fun p _ => by simp
  obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn ⟨p, hp⟩ hN
  by_cases hq₀f : q₀ ∈ frontier Ω
  · exact ⟨q₀, hq₀f, hmax hp⟩
  have hq₀Ω : q₀ ∈ Ω := by
    by_contra h
    exact hq₀f ⟨hq₀, by rwa [hΩ.interior_eq]⟩
  set C := connectedComponentIn Ω q₀
  have hCo : IsOpen C := hΩ.connectedComponentIn
  have hCΩ : C ⊆ Ω := connectedComponentIn_subset Ω q₀
  have hq₀C : q₀ ∈ C := mem_connectedComponentIn hq₀Ω
  have hconst := eq_of_isCKBiregular_of_forall_norm_le hn hCo isPreconnected_connectedComponentIn
    (hf.mono hCΩ) hq₀C fun p' hp' => hmax (subset_closure (hCΩ hp'))
  -- a frontier point of the component is a frontier point of `Ω`
  have hCne : C ≠ univ := fun h => by
    have := hb.subset (h ▸ hCΩ)
    exact (noncompact_univ (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
      (this.isCompact_closure.of_isClosed_subset isClosed_univ (by rw [closure_univ]))
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.2 ⟨⟨q₀, hq₀C⟩, hCne⟩
  have hzcl : z ∈ closure C := frontier_subset_closure hz
  have hzΩ : z ∉ Ω := fun hzΩ => by
    have hzC : z ∈ C := by
      obtain ⟨w, hw, hwC⟩ := mem_closure_iff_nhds.1 hzcl _
        ((hΩ.connectedComponentIn (x := z)).mem_nhds (mem_connectedComponentIn hzΩ))
      have e1 := connectedComponentIn_eq hw
      have e2 := connectedComponentIn_eq hwC
      show z ∈ connectedComponentIn Ω q₀
      rw [e2, ← e1]
      exact mem_connectedComponentIn hzΩ
    exact hz.2 (by rwa [hCo.interior_eq])
  have hzfr : z ∈ frontier Ω := ⟨closure_mono hCΩ hzcl, by rwa [hΩ.interior_eq]⟩
  -- `f(z) = f(q₀)` by continuity
  have hfz : f z = f q₀ := by
    have heq := EqOn.of_subset_closure (f := fun p => 𝔈 n (f p)) (g := fun _ => 𝔈 n (f q₀))
      (fun p' hp' => by simp only [hconst p' hp']) (hcont.mono (closure_mono hCΩ))
      continuousOn_const subset_closure le_rfl hzcl
    exact (𝔈 n).injective heq
  exact ⟨z, hzfr, by rw [hfz]; exact hmax hp⟩

/-- **The maximum principle for `|g|₀`**, `g` with harmonic coordinates in a bounded open `w` and
continuous on `w̄`, `n ≥ 1`: `|g|₀ ≤ M` on `∂w` gives `|g|₀ ≤ M` on `w̄`. -/
theorem norm_ofCl_le_of_forall_frontier_norm_le (hn : 1 ≤ n) {w : Set (EuclideanPoint (n + 1))}
    (hw : IsOpen w) (hb : Bornology.IsBounded w)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hc : ContinuousOn (fun x => 𝔈 n (g x)) (closure w))
    (hg : HarmonicOnNhd (fun z => 𝔈 n (g (𝔢 z))) (𝔢 ⁻¹' w)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ frontier w, ‖CliffordSelf.ofCl (g x)‖ ≤ M) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ closure w) : ‖CliffordSelf.ofCl (g x)‖ ≤ M := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hb' : Bornology.IsBounded (𝔢 ⁻¹' w) := by
    rw [← (𝔢).image_symm_eq_preimage]
    exact (ContinuousLinearMap.lipschitzWith
      ((𝔢).symm : EuclideanPoint (n + 1) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))).isBounded_image hb
  have hcl : closure (𝔢 ⁻¹' w) = 𝔢 ⁻¹' closure w := ((𝔢).preimage_closure _).symm
  have hfr : frontier (𝔢 ⁻¹' w) = 𝔢 ⁻¹' frontier w := ((𝔢).toHomeomorph.preimage_frontier _).symm
  have hfrM : ∀ z ∈ frontier (𝔢 ⁻¹' w), ∑ s, (𝔈 n (g (𝔢 z)) s) ^ 2 ≤ (M / √(2 ^ n)) ^ 2 := by
    intro z hz
    rw [hfr] at hz
    have h' := pow_le_pow_left₀ (norm_nonneg _) (hM _ hz) 2
    rw [sq_norm_ofCl] at h'
    rw [div_pow, Real.sq_sqrt h2.le, le_div_iff₀ h2]
    linarith
  have hmp := sum_sq_le_of_forall_frontier_sum_sq_le (n := n + 1) (by omega)
    (u := fun z => 𝔈 n (g (𝔢 z))) (Ω := 𝔢 ⁻¹' w) (hw.preimage (𝔢).continuous) hb'
    (by rw [hcl]; exact hc.comp (𝔢).continuous.continuousOn fun z hz => hz) hg hfrM
    (x₀ := (𝔢).symm x) (by rw [hcl, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact hx)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hmp
  rw [div_pow, Real.sq_sqrt h2.le, le_div_iff₀ h2] at hmp
  have hsq : ‖CliffordSelf.ofCl (g x)‖ ^ 2 ≤ M ^ 2 := by
    rw [sq_norm_ofCl]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM0 two_ne_zero).1 hsq

/-- **The maximum principle passes to the closure of the parameter set**: if `φ(a, ·)` satisfies
it on `S₂` for every `a ∈ S₁`, and `φ` is uniformly continuous on `S̄₁ × S̄₂`, then so does
`φ(a, ·)` for every `a ∈ S̄₁`. -/
theorem le_of_forall_frontier_le_of_uniformContinuousOn {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {S₁ : Set A} {S₂ : Set B} {φ : A × B → ℝ}
    (hφ : UniformContinuousOn φ (closure S₁ ×ˢ closure S₂))
    (hint : ∀ a ∈ S₁, ∀ b ∈ closure S₂, ∀ M, 0 ≤ M → (∀ b' ∈ frontier S₂, φ (a, b') ≤ M) →
      φ (a, b) ≤ M)
    {a : A} (ha : a ∈ closure S₁) {b : B} (hb : b ∈ closure S₂) {M : ℝ} (hM : 0 ≤ M)
    (hfr : ∀ b' ∈ frontier S₂, φ (a, b') ≤ M) : φ (a, b) ≤ M := by
  by_contra h
  push Not at h
  set ε := (φ (a, b) - M) / 3
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1 hφ ε hε
  obtain ⟨a₁, ha₁, hd⟩ := Metric.mem_closure_iff.1 ha δ hδ
  have hdist : ∀ c : B, dist (a₁, c) (a, c) < δ := fun c => by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact hd
  have hb₁ : φ (a₁, b) ≤ M + ε := by
    refine hint a₁ ha₁ b hb (M + ε) (by linarith) fun b' hb' => ?_
    have hb'c := frontier_subset_closure hb'
    have := hU (a₁, b') ⟨subset_closure ha₁, hb'c⟩ (a, b') ⟨ha, hb'c⟩ (hdist b')
    rw [Real.dist_eq] at this
    linarith [abs_lt.1 this, hfr b' hb']
  have := hU (a₁, b) ⟨subset_closure ha₁, hb⟩ (a, b) ⟨ha, hb⟩ (hdist b)
  rw [Real.dist_eq] at this
  have hεd : φ (a, b) = M + 3 * ε := by simp only [ε]; ring
  linarith [abs_lt.1 this]

/-- **[BP84, Corollary 2.10], p. 14**: for `Ω_x`, `Ω_y` open and bounded and `f` biregular in
`Ω_x × Ω_y` and continuous on its closure, `n ≥ 1`, `sup_Ω̄ |f|₀ = sup_{∂Ω_x × ∂Ω_y} |f|₀`: the
maximum principle in `y` on each slice `x ∈ Ω_x`, passed to `x ∈ Ω̄_x` by uniform continuity, then
in `x` on each slice `y ∈ Ω_y`, passed to `y ∈ Ω̄_y`. -/
theorem exists_frontier_prod_norm_le_of_isCKBiregular (hn : 1 ≤ n)
    {Ωx Ωy : Set (EuclideanPoint (n + 1))} (hx : IsOpen Ωx) (hy : IsOpen Ωy)
    (hbx : Bornology.IsBounded Ωx) (hby : Bornology.IsBounded Ωy)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular (Ωx ×ˢ Ωy) f)
    (hcont : ContinuousOn (fun p => 𝔈 n (f p)) (closure (Ωx ×ˢ Ωy))) :
    ∀ p ∈ closure (Ωx ×ˢ Ωy), ∃ q ∈ frontier Ωx ×ˢ frontier Ωy,
      ‖CliffordSelf.ofCl (f p)‖ ≤ ‖CliffordSelf.ofCl (f q)‖ := by
  rintro ⟨x, y⟩ hp
  rw [closure_prod_eq] at hcont hp
  obtain ⟨hxc, hyc⟩ := hp
  set N : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ :=
    fun p => ‖CliffordSelf.ofCl (f p)‖
  have hL : Continuous fun a : EuclideanCliffordCoordinates n =>
      ‖CliffordSelf.ofCl ((𝔈 n).symm a)‖ :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional
      (show EuclideanCliffordCoordinates n →ₗ[ℝ] CliffordSelf n from (𝔈 n).symm.toLinearMap))
  have hNc : ContinuousOn N (closure Ωx ×ˢ closure Ωy) :=
    (hL.comp_continuousOn hcont).congr fun p _ => by simp [N]
  have hK : IsCompact (closure Ωx ×ˢ closure Ωy) := hbx.isCompact_closure.prod hby.isCompact_closure
  have hK' : IsCompact (closure Ωy ×ˢ closure Ωx) := hby.isCompact_closure.prod hbx.isCompact_closure
  have hU : UniformContinuousOn N (closure Ωx ×ˢ closure Ωy) := hK.uniformContinuousOn_of_continuous hNc
  have hU' : UniformContinuousOn (fun p => N (p.2, p.1)) (closure Ωy ×ˢ closure Ωx) :=
    hK'.uniformContinuousOn_of_continuous (hNc.comp continuous_swap.continuousOn
      fun p hp => ⟨hp.2, hp.1⟩)
  -- the slices through interior points
  have hR : ∀ a ∈ Ωx, ∀ b ∈ closure Ωy, ∀ M, 0 ≤ M → (∀ b' ∈ frontier Ωy, N (a, b') ≤ M) →
      N (a, b) ≤ M := by
    intro a ha b hb M hM hfr
    have hc1 : ContDiffOn ℝ 1 (fun y => 𝔈 n (f (a, y))) Ωy :=
      (hf.2.1 a).mono fun y hy' => ⟨ha, hy'⟩
    have hD : EqOn (ckPointRightDirac fun y => f (a, y)) 0 Ωy := fun y hy' =>
      hf.2.2.2 (a, y) ⟨ha, hy'⟩
    have hH := harmonicOnNhd_ckCoords_of_ckPointRightDirac hn hy hc1 hD
    have hcc : ContinuousOn (fun y => 𝔈 n (f (a, y))) (closure Ωy) :=
      hcont.comp (Continuous.prodMk_right a).continuousOn fun y hy' => ⟨subset_closure ha, hy'⟩
    exact norm_ofCl_le_of_forall_frontier_norm_le (g := fun y => f (a, y)) hn hy hby hcc hH hM
      hfr hb
  have hLi : ∀ b ∈ Ωy, ∀ a ∈ closure Ωx, ∀ M, 0 ≤ M → (∀ a' ∈ frontier Ωx, N (a', b) ≤ M) →
      N (a, b) ≤ M := by
    intro b hb a ha M hM hfr
    have hc1 : ContDiffOn ℝ 1 (fun x => 𝔈 n (f (x, b))) Ωx :=
      (hf.1 b).mono fun x hx' => ⟨hx', hb⟩
    have hD : EqOn (ckPointDirac fun x => f (x, b)) 0 Ωx := fun x hx' =>
      hf.2.2.1 (x, b) ⟨hx', hb⟩
    have hH := harmonicOnNhd_ckCoords_of_ckPointDirac hn hx hc1 hD
    have hcc : ContinuousOn (fun x => 𝔈 n (f (x, b))) (closure Ωx) :=
      hcont.comp (Continuous.prodMk_left b).continuousOn fun x hx' => ⟨hx', subset_closure hb⟩
    exact norm_ofCl_le_of_forall_frontier_norm_le (g := fun x => f (x, b)) hn hx hbx hcc hH hM
      hfr ha
  -- the maximum over `∂Ω_x × ∂Ω_y`
  have hne : ∀ {S : Set (EuclideanPoint (n + 1))}, Bornology.IsBounded S → (closure S).Nonempty →
      (frontier S).Nonempty := fun {S} hS hcl => nonempty_frontier_iff.2
    ⟨closure_nonempty_iff.1 hcl, fun h => noncompact_univ (EuclideanPoint (n + 1))
      (by simpa [h] using hS.isCompact_closure)⟩
  have hKf : IsCompact (frontier Ωx ×ˢ frontier Ωy) :=
    (hbx.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod
      (hby.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  obtain ⟨q, hq, hqmax⟩ := hKf.exists_isMaxOn ((hne hbx ⟨x, hxc⟩).prod (hne hby ⟨y, hyc⟩))
    (hNc.mono (prod_mono frontier_subset_closure frontier_subset_closure))
  refine ⟨q, hq, ?_⟩
  have hT : 0 ≤ N q := norm_nonneg _
  have hstep : ∀ a ∈ frontier Ωx, N (a, y) ≤ N q := fun a ha =>
    le_of_forall_frontier_le_of_uniformContinuousOn hU hR (frontier_subset_closure ha) hyc hT
      fun b hb => hqmax ⟨ha, hb⟩
  exact le_of_forall_frontier_le_of_uniformContinuousOn (φ := fun p => N (p.2, p.1)) hU'
    (fun b hb a ha M hM hfr => hLi b hb a ha M hM hfr) hyc hxc hT hstep

end CliffordAnalysis

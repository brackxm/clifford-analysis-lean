/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyTransform

/-!
# The Taylor and Laurent parts of a function monogenic on `Ω ∖ K`

[DSS92, II.5.3.1, Theorem 5.3.1, pp. 271–272]: for `K` compact in an open `Ω`, every `f` monogenic on
`Ω ∖ K` is uniquely `f = T f + L f` with `T f` monogenic on `ℝ^{n+1} ∖ K` vanishing at infinity and
`L f` monogenic on `Ω`, `M(Ω ∖ K) = M₀(ℝ^{n+1} ∖ K) ⊕ M(Ω)`:

* `exists_add_of_isCompact_subset` — **existence**: with a cutoff `φ`, `1` near `K` and supported in a
  compact `H ⊆ Ω`, `g = D((1 − φ) f)` on `Ω` and `0` elsewhere is smooth with compact support in
  `Ω ∖ K`; with its Teodorescu transform `T(g)`, `L f = (1 − φ) f − T(g)` and `T f = φ f + T(g)`.
* `eq_of_add_eq_of_isCompact_subset` — **uniqueness**: if `T + L = T' + L'` on `Ω ∖ K`, the function
  `L' − L` on `Ω`, `T − T'` off `K` is entire monogenic and vanishes at infinity, so is `0`
  (Liouville's theorem).

For `Ω = ℝ^{n+1}` this is the decomposition of `Harmonic/ExteriorDecomposition.lean`.

## Deviations from the source

The source takes `ℝ^m = ℝ^p × ℝ^q`, `Ω` invariant under `SO(p)` with convex sections and `K` in the
axis `ℝ^q`, and proves the theorem through the Cauchy integral formula over exhaustions of `Ω` by
domains with piecewise smooth boundary; here `Ω` is any open set and `K` any compact subset, through
the Teodorescu transform, which needs no such exhaustion.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

/-- **The Taylor and Laurent parts, existence** [DSS92, II.5.3.1, Theorem 5.3.1, pp. 271–272],
`n + 1 ≥ 2`: for `K` compact in an open `Ω` and `f` monogenic on `Ω ∖ K`, `f = T f + L f` on `Ω ∖ K`
with `T f` monogenic off `K`, vanishing at infinity, and `L f` monogenic on `Ω`. -/
theorem exists_add_of_isCompact_subset (hn : 2 ≤ n + 1) {Ω K : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : SmoothMonogenicOnNhd f (Ω \ K)) :
    ∃ Tf Lf : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd Tf Kᶜ ∧ Tendsto (cliffordCoordinates Tf) (cocompact _) (𝓝 0) ∧
      SmoothMonogenicOnNhd Lf Ω ∧ ∀ x ∈ Ω \ K, f x = Tf x + Lf x := by
  classical
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hΩK : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
  obtain ⟨hfs, hfD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩK).1 hf
  have hfs' : ContDiffOn ℝ ∞ (cliffordCoordinates f) (Ω \ K) := hfs
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  -- the cutoff `φ`, `1` on `cthickening (δ/4) K`, supported in `thickening (δ/2) K`
  obtain ⟨φ, hφc, -, hφs, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := δ / 2) (E := K)) (isClosed_cthickening (δ := δ / 4) (E := K))
    (cthickening_subset_thickening' (by positivity) (by linarith) K)
  obtain ⟨H, hHdef⟩ : ∃ H : Set (EuclideanPoint (n + 1)), H = cthickening (δ / 2) K := ⟨_, rfl⟩
  have hH : IsCompact H := hHdef ▸
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hHΩ : H ⊆ Ω := hHdef ▸ (cthickening_mono (by linarith) K).trans hδΩ
  have hHo : IsOpen Hᶜ := hH.isClosed.isOpen_compl
  have hφ0 : ∀ y ∉ H, φ y = 0 := fun y hy => Function.notMem_support.1 fun h => by
    rw [hφs] at h; exact hy (hHdef ▸ thickening_subset_cthickening _ _ h)
  set W := thickening (δ / 4) K
  have hWo : IsOpen W := isOpen_thickening
  have hφW : ∀ y ∈ W, φ y = 1 := fun y hy => (hφ1 y).1 (thickening_subset_cthickening _ _ hy)
  have hKW : K ⊆ W := self_subset_thickening (by positivity) K
  have hcover : ∀ x ∈ Ω, x ∈ W ∨ x ∈ Ω \ K := fun x hx => by
    by_cases hxK : x ∈ K
    · exact Or.inl (hKW hxK)
    · exact Or.inr ⟨hx, hxK⟩
  -- `h = (1 − φ) f`, smooth on `Ω`
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h = fun x => (1 - φ x) • f x := ⟨_, rfl⟩
  have hhc : cliffordCoordinates h = fun x => (1 - φ x) • cliffordCoordinates f x := by
    funext x; rw [hhdef, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  have hhs : CliffordSmoothOn h Ω := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    rcases hcover x hx with hxW | hxΩK
    · refine ⟨W, hWo, hxW,
        (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun y hy => ?_⟩
      rw [hhc]; simp [hφW y hy.2]
    · refine ⟨Ω \ K, hΩK, hxΩK, ?_⟩
      rw [hhc]
      exact ((contDiffOn_const.sub hφc.contDiffOn).smul hfs').mono inter_subset_right
  -- `g = D h` on `Ω`, `0` elsewhere: smooth with compact support in `H`
  have hg0Ω : ∀ y ∈ Ω, y ∉ H → smoothDirac h y = 0 := fun y hyΩ hy => by
    have hyK : y ∉ K := fun h' => hy (hHdef ▸ self_subset_cthickening K h')
    have hev : h =ᶠ[𝓝 y] f := Filter.eventually_of_mem (hHo.mem_nhds hy) fun z hz => by
      rw [hhdef]; simp only; rw [hφ0 z hz, sub_zero, one_smul]
    rw [smoothDirac_congr_of_eventuallyEq hev]
    exact hfD ⟨hyΩ, hyK⟩
  obtain ⟨g, hgdef⟩ : ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      g = Ω.indicator (smoothDirac h) := ⟨_, rfl⟩
  have hg0 : ∀ y ∉ H, g y = 0 := fun y hy => by
    rw [hgdef]
    by_cases hyΩ : y ∈ Ω
    · rw [indicator_of_mem hyΩ]; exact hg0Ω y hyΩ hy
    · rw [indicator_of_notMem hyΩ]
  have hgΩ : ∀ y ∈ Ω, g y = smoothDirac h y := fun y hy => by rw [hgdef, indicator_of_mem hy]
  have hhDs : CliffordSmoothOn (smoothDirac h) Ω := hhs.smoothDirac hΩ
  have hgs : CliffordSmoothOn g univ := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
    by_cases hx : x ∈ Ω
    · refine ⟨Ω, hΩ, hx, ((show ContDiffOn ℝ ∞ (cliffordCoordinates (smoothDirac h)) Ω from
        hhDs).congr fun y hy => ?_).mono inter_subset_right⟩
      rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hgΩ y hy]
    · refine ⟨Hᶜ, hHo, fun h' => hx (hHΩ h'),
        (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun y hy => ?_⟩
      simp only [mem_inter_iff] at hy
      rw [cliffordCoordinates_apply, hg0 y hy.2, map_zero]
  have hgc : HasCompactSupport g := HasCompactSupport.intro hH hg0
  -- its Teodorescu transform
  obtain ⟨hTc, hTD⟩ := smoothDirac_teodorescu (hgs.cliffordContDiffOn 1) hgc
  obtain ⟨T, hTdef⟩ : ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), T = fun x => (𝔈).symm
      (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t) := ⟨_, rfl⟩
  rw [← hTdef] at hTc hTD
  have hTs : CliffordSmoothOn T univ := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_infty.2 fun m => ?_
    rw [hTdef]; exact cliffordContDiffOn_teodorescu (hgs.cliffordContDiffOn m) hgc
  have hdT : ∀ x, DifferentiableAt ℝ (cliffordCoordinates T) x := fun x =>
    hTs.differentiableAt isOpen_univ (mem_univ x)
  have hTl : Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0) := by
    have hTy : cliffordCoordinates T = fun x =>
        ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * g y) y := by
      funext x
      rw [hTdef, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply,
        ← MeasureTheory.integral_sub_left_eq_self
          (fun y => cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * g y) y) _ x]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [cliffordCoordinates_apply, sub_sub_cancel]
    rw [hTy]
    exact tendsto_integral_fundamentalSolution_mul_cocompact hn
      ((show ContDiffOn ℝ 0 _ _ from hgs.cliffordContDiffOn 0).continuousOn |> continuousOn_univ.1 |>
        fun hc => hc.integrable_of_hasCompactSupport (hgc.mono fun y hy => by
          simp only [Function.mem_support, cliffordCoordinates_apply] at hy ⊢
          exact fun h' => hy (by rw [h', map_zero])))
      (hH.isBounded.subset fun y hy => by_contra fun h' => hy (hg0 y h'))
  -- `L f = h − T`, monogenic on `Ω`
  obtain ⟨Lf, hLdef⟩ : ∃ Lf : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      Lf = fun x => h x + -T x := ⟨_, rfl⟩
  have hLs : CliffordSmoothOn Lf Ω := hLdef ▸ hhs.add (hTs.neg.mono (subset_univ _))
  have hLD : ∀ x ∈ Ω, smoothDirac Lf x = 0 := fun x hx => by
    rw [hLdef, smoothDirac_add_apply (hhs.differentiableAt hΩ hx)
      (hTs.neg.differentiableAt isOpen_univ (mem_univ x)), smoothDirac_neg_apply (hdT x), hTD x,
      hgΩ x hx, add_neg_cancel]
  -- `T f = φ f + T`, monogenic off `K`
  obtain ⟨k, hkdef⟩ : ∃ k : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      k = fun x => φ x • f x := ⟨_, rfl⟩
  have hkc : cliffordCoordinates k = fun x => φ x • cliffordCoordinates f x := by
    funext x; rw [hkdef, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  have hk0 : ∀ y ∉ H, k y = 0 := fun y hy => by rw [hkdef]; simp only; rw [hφ0 y hy, zero_smul]
  have hks : CliffordSmoothOn k Kᶜ := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hxΩ : x ∈ Ω
    · refine ⟨Ω \ K, hΩK, ⟨hxΩ, hx⟩, ?_⟩
      rw [hkc]
      exact (hφc.contDiffOn.smul hfs').mono inter_subset_right
    · refine ⟨Hᶜ, hHo, fun h' => hxΩ (hHΩ h'),
        (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun y hy => ?_⟩
      simp only [mem_inter_iff] at hy
      rw [cliffordCoordinates_apply, hk0 y hy.2, map_zero]
  obtain ⟨Tf, hTfdef⟩ : ∃ Tf : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      Tf = fun x => k x + T x := ⟨_, rfl⟩
  have hTfs : CliffordSmoothOn Tf Kᶜ := hTfdef ▸ hks.add (hTs.mono (subset_univ _))
  have hfTL : ∀ x ∈ Ω, Tf x + Lf x = f x := fun x _ => by
    rw [hTfdef, hLdef, hkdef, hhdef]; simp only
    rw [sub_smul, one_smul]; abel
  have hTfD : ∀ x ∈ Kᶜ, smoothDirac Tf x = 0 := fun x hx => by
    by_cases hxΩ : x ∈ Ω
    · have hev : Tf =ᶠ[𝓝 x] fun y => f y + -Lf y := Filter.eventually_of_mem (hΩK.mem_nhds ⟨hxΩ, hx⟩)
        fun y hy => by show Tf y = f y + -Lf y; rw [← hfTL y hy.1]; abel
      rw [smoothDirac_congr_of_eventuallyEq hev, smoothDirac_add_apply (hfs.differentiableAt hΩK ⟨hxΩ, hx⟩)
        (hLs.neg.differentiableAt hΩ hxΩ), smoothDirac_neg_apply (hLs.differentiableAt hΩ hxΩ),
        hfD ⟨hxΩ, hx⟩, hLD x hxΩ, neg_zero, add_zero]; rfl
    · have hxH : x ∉ H := fun h' => hxΩ (hHΩ h')
      have hev : Tf =ᶠ[𝓝 x] T := Filter.eventually_of_mem (hHo.mem_nhds hxH) fun y hy => by
        rw [hTfdef]; simp only; rw [hk0 y hy, zero_add]
      rw [smoothDirac_congr_of_eventuallyEq hev, hTD x, hg0 x hxH]
  refine ⟨Tf, Lf, (smoothMonogenicOnNhd_iff_of_isOpen hKo).2 ⟨hTfs, hTfD⟩, ?_,
    (smoothMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨hLs, hLD⟩, fun x hx => (hfTL x hx.1).symm⟩
  refine hTl.congr' (Filter.eventually_of_mem hH.compl_mem_cocompact fun x hx => ?_)
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hTfdef]; simp only; rw [hk0 x hx, zero_add]

/-- **The Taylor and Laurent parts, uniqueness** [DSS92, II.5.3.1, Theorem 5.3.1, p. 271], `n + 1 ≥ 2`: if
`T + L = T' + L'` on `Ω ∖ K`, with `T`, `T'` monogenic off `K` and vanishing at infinity and `L`, `L'`
monogenic on `Ω`, then `T = T'` off `K` and `L = L'` on `Ω`: `L' − L` on `Ω` and `T − T'` off `K` glue to an
entire monogenic function vanishing at infinity, which is `0` (`eq_const_of_smoothDirac_eq_zero_of_tendsto`). -/
theorem eq_of_add_eq_of_isCompact_subset (hn : 2 ≤ n + 1) {Ω K : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {T T' L L' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : SmoothMonogenicOnNhd T Kᶜ) (hT' : SmoothMonogenicOnNhd T' Kᶜ)
    (hTl : Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0))
    (hT'l : Tendsto (cliffordCoordinates T') (cocompact _) (𝓝 0))
    (hL : SmoothMonogenicOnNhd L Ω) (hL' : SmoothMonogenicOnNhd L' Ω)
    (h : ∀ x ∈ Ω \ K, T x + L x = T' x + L' x) :
    (∀ x ∉ K, T x = T' x) ∧ ∀ x ∈ Ω, L x = L' x := by
  classical
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨hTs, hTD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hKo).1 hT
  obtain ⟨hT's, hT'D⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hKo).1 hT'
  obtain ⟨hLs, hLD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hL
  obtain ⟨hL's, hL'D⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hL'
  set A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun x => L' x + -L x with hAdef
  set B : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun x => T x + -T' x with hBdef
  have hAs : CliffordSmoothOn A Ω := hL's.add hLs.neg
  have hBs : CliffordSmoothOn B Kᶜ := hTs.add hT's.neg
  have hAD : ∀ x ∈ Ω, smoothDirac A x = 0 := fun x hx => by
    rw [hAdef, smoothDirac_add_apply (hL's.differentiableAt hΩ hx) (hLs.neg.differentiableAt hΩ hx),
      smoothDirac_neg_apply (hLs.differentiableAt hΩ hx), hL'D hx, hLD hx]
    simp
  have hBD : ∀ x ∈ Kᶜ, smoothDirac B x = 0 := fun x hx => by
    rw [hBdef, smoothDirac_add_apply (hTs.differentiableAt hKo hx) (hT's.neg.differentiableAt hKo hx),
      smoothDirac_neg_apply (hT's.differentiableAt hKo hx), hTD hx, hT'D hx]
    simp
  have hAB : ∀ x ∈ Ω \ K, A x = B x := fun x hx => by
    have := h x hx
    simp only [hAdef, hBdef]
    calc L' x + -L x = (T' x + L' x) - T' x - L x := by abel
      _ = (T x + L x) - T' x - L x := by rw [this]
      _ = T x + -T' x := by abel
  set w := Ω.piecewise A B with hwdef
  have hwΩ : ∀ x ∈ Ω, w x = A x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hwK : ∀ x ∈ Kᶜ, w x = B x := fun x hx => by
    by_cases hxΩ : x ∈ Ω
    · rw [hwΩ x hxΩ, hAB x ⟨hxΩ, hx⟩]
    · exact piecewise_eq_of_notMem _ _ _ hxΩ
  have hcov : ∀ x, x ∈ Ω ∨ x ∈ Kᶜ := fun x => by
    by_cases hx : x ∈ Ω
    · exact Or.inl hx
    · exact Or.inr fun h' => hx (hKΩ h')
  have hws : CliffordSmoothOn w univ := by
    rw [cliffordSmoothOn_iff]
    refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
    rcases hcov x with hx | hx
    · refine ⟨Ω, hΩ, hx, ((show ContDiffOn ℝ ∞ (cliffordCoordinates A) Ω from hAs).congr fun y hy => ?_).mono
        inter_subset_right⟩
      rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hwΩ y hy]
    · refine ⟨Kᶜ, hKo, hx, ((show ContDiffOn ℝ ∞ (cliffordCoordinates B) Kᶜ from hBs).congr fun y hy => ?_).mono
        inter_subset_right⟩
      rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hwK y hy]
  have hwD : smoothDirac w = 0 := funext fun x => by
    rcases hcov x with hx | hx
    · rw [smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hΩ.mem_nhds hx) hwΩ), hAD x hx]; rfl
    · rw [smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hKo.mem_nhds hx) hwK), hBD x hx]; rfl
  have hwl : Tendsto (cliffordCoordinates w) (cocompact _) (𝓝 0) := by
    have hlim := hTl.sub hT'l
    rw [sub_zero] at hlim
    refine hlim.congr' (Filter.eventually_of_mem hK.compl_mem_cocompact fun x hx => ?_)
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinates_apply, hwK x hx, hBdef]
    simp only [map_add, map_neg, sub_eq_add_neg]
  have hw0 : ∀ x, w x = 0 := congrFun (eq_zero_of_smoothDirac_eq_zero_of_tendsto hn
    (cliffordSmoothOn_univ.1 hws |>.cliffordContDiff 2) hwD hwl)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := hw0 x
    rw [hwK x hx, hBdef] at this
    exact add_neg_eq_zero.1 this
  · have := hw0 x
    rw [hwΩ x hx, hAdef] at this
    exact (add_neg_eq_zero.1 this).symm

end CliffordAnalysis

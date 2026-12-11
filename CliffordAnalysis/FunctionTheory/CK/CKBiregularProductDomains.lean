/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKMonogenicDomains

/-!
# Products of monogenic existence domains

[BPdom, Examples 4.5 (i), p. 14]: "the cartesian product of a left-monogenic and a
right-monogenic existence domain in `ℝ^{m+1}` and `ℝ^{k+1}` respectively becomes a biregular
existence domain in `ℝ^{m+k+2}`", here with `m = k = n`.

* `IsCKRightMonogenicOn`, `IsCKRightMonogenicExistenceDomain` — right monogenic functions
  (`f D = 0`) and the right monogenic existence domains, [DBP, Definition 4.1 (ii)] for `f D`;
* `isCKBiregular_add_prod` — for `g` left monogenic in `Ω₁` and `h` right monogenic in `Ω₂`,
  `F(x, y) = g(x) + h(y)` is biregular in `Ω₁ × Ω₂`;
* `isCKBiregularExistenceDomain_add_prod` — **and `Ω₁ × Ω₂` is a biregular existence domain for
  `F`** when `Ω₁` is a monogenic existence domain for `g` and `Ω₂` a right one for `h`. If `G`,
  biregular in `U₁`, agreed with `F` on `U₂`, it would agree on the component `W` of
  `(Ω₁ × Ω₂) ∩ U₁` through `U₂`, which has a point `q = (q₁, q₂) ∈ U₁ ∖ (Ω₁ × Ω₂)` in its closure;
  say `q₁ ∉ Ω₁`. Near `q`, with `(x₀, y₀) ∈ W`, the slice `x ↦ G(x, y₀) − h(y₀)` is left monogenic
  in a ball `U₁'` about `q₁` and equals `g` near `x₀`, against Definition 4.1 (ii) for `g`; for
  `q₂ ∉ Ω₂` the slice in `y`.

The paper names no function for the product; the one used here is the sum `g(x) + h(y)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **`h` is right monogenic in `Ω`**: `C¹` there with `h D = ∂₀h + ∑ (∂ᵢh) eᵢ = 0`. -/
def IsCKRightMonogenicOn (Ω : Set (EuclideanPoint (n + 1)))
    (h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ContDiffOn ℝ 1 (fun x => 𝔈 n (h x)) Ω ∧ EqOn (ckPointRightDirac h) 0 Ω

/-- **A right monogenic existence domain for `h`** [DBP, Definition 4.1 (ii), p. 56, for `h D`]:
for each pair of domains `U₁`, `U₂` with `∅ ≠ U₂ ⊆ Ω ∩ U₁ ⊊ U₁` and each right monogenic `F` in
`U₁`, `F|_{U₂} ≠ h|_{U₂}`. -/
def IsCKRightMonogenicExistenceDomain (Ω : Set (EuclideanPoint (n + 1)))
    (h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ∀ U₁ U₂ : Set (EuclideanPoint (n + 1)), IsOpen U₁ → IsConnected U₁ → IsOpen U₂ →
    IsConnected U₂ → U₂ ⊆ Ω ∩ U₁ → Ω ∩ U₁ ≠ U₁ → ∀ F, IsCKRightMonogenicOn U₁ F → ¬ EqOn F h U₂

theorem ckPartial_add_const (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (c : EuclideanCliffordAlgebra n) (j : Fin (n + 1)) (x : EuclideanPoint (n + 1)) :
    ckPartial j (fun y => f y + c) x = ckPartial j f x := by
  simp only [ckPartial, map_add]
  rw [fderiv_add_const]

theorem ckPartial_const_add (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (c : EuclideanCliffordAlgebra n) (j : Fin (n + 1)) (x : EuclideanPoint (n + 1)) :
    ckPartial j (fun y => c + f y) x = ckPartial j f x := by
  simp only [ckPartial, map_add]
  rw [fderiv_const_add]

/-- **`g(x) + h(y)` is biregular in `Ω₁ × Ω₂`** for `g` left monogenic in `Ω₁` and `h` right
monogenic in `Ω₂`. -/
theorem isCKBiregular_add_prod {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))}
    {g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hg : IsCKMonogenicOn Ω₁ g)
    (hh : IsCKRightMonogenicOn Ω₂ h) : IsCKBiregular (Ω₁ ×ˢ Ω₂) fun p => g p.1 + h p.2 := by
  refine ⟨fun y => ?_, fun x => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [map_add]
    exact (hg.1.add contDiffOn_const).mono fun x hx => hx.1
  · simp only [map_add]
    exact (contDiffOn_const.add hh.1).mono fun y hy => hy.2
  · simp only [ckPointDirac, ckPartial_add_const]
    exact hg.2 hp.1
  · simp only [ckPointRightDirac, ckPartial_const_add]
    exact hh.2 hp.2

/-- **[BPdom, Examples 4.5 (i)]**: for `Ω₁` a monogenic existence domain for the left monogenic
`g` and `Ω₂` a right monogenic existence domain for the right monogenic `h`, `Ω₁ × Ω₂` is a
biregular existence domain for `g(x) + h(y)`. -/
theorem isCKBiregularExistenceDomain_add_prod {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hg : IsCKMonogenicOn Ω₁ g)
    (hgE : IsCKMonogenicExistenceDomain Ω₁ g) (hh : IsCKRightMonogenicOn Ω₂ h)
    (hhE : IsCKRightMonogenicExistenceDomain Ω₂ h) :
    IsCKBiregularExistenceDomain (Ω₁ ×ˢ Ω₂) fun p => g p.1 + h p.2 := by
  set Ω := Ω₁ ×ˢ Ω₂
  have hΩ : IsOpen Ω := hΩ₁.prod hΩ₂
  have hF := isCKBiregular_add_prod hg hh
  intro U₁ U₂ hU₁o hU₁c hU₂o hU₂c hsub hne G hG hEq
  obtain ⟨u₀, hu₀⟩ := hU₂c.nonempty
  set W := connectedComponentIn (Ω ∩ U₁) u₀
  have hWo : IsOpen W := (hΩ.inter hU₁o).connectedComponentIn
  have hWsub : W ⊆ Ω ∩ U₁ := connectedComponentIn_subset _ _
  have hGW : EqOn G (fun p => g p.1 + h p.2) W :=
    eqOn_connectedComponentIn_of_isCKBiregular hΩ hU₁o hU₂o hsub hF hG hEq hu₀
  have hU₁Ω : ¬ U₁ ⊆ Ω := fun h' =>
    hne (Subset.antisymm inter_subset_right fun p hp => ⟨h' hp, hp⟩)
  obtain ⟨q, hqU₁, hqfr, hqcl⟩ :=
    exists_mem_frontier_closure_connectedComponentIn hΩ hU₁o hU₁c.isPreconnected (hsub hu₀) hU₁Ω
  have hqΩ : q ∉ Ω := by rw [hΩ.frontier_eq] at hqfr; exact hqfr.2
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU₁o q hqU₁
  obtain ⟨w, hwB, hwW⟩ := mem_closure_iff.1 hqcl _ isOpen_ball (mem_ball_self hr)
  obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.1 hWo w hwW
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hwB
  have hball : ∀ x y, dist x q.1 < r → dist y q.2 < r → (x, y) ∈ U₁ := fun x y hx hy =>
    hrU (by rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hx, hy⟩)
  have hWΩ : ∀ p ∈ W, p.1 ∈ Ω₁ ∧ p.2 ∈ Ω₂ := fun p hp => (hWsub hp).1
  rcases not_and_or.1 (show ¬ (q.1 ∈ Ω₁ ∧ q.2 ∈ Ω₂) from hqΩ) with hq1 | hq2
  · -- the slice in `x`
    set y₀ := w.2
    have hU₁' : ∀ x ∈ ball q.1 r, (x, y₀) ∈ U₁ := fun x hx => hball x y₀ hx hwB.2
    have hm : IsCKMonogenicOn (ball q.1 r) fun x => G (x, y₀) - h y₀ := by
      refine IsCKMonogenicOn.sub isOpen_ball ⟨(hG.1 y₀).mono hU₁', fun x hx => ?_⟩
        (isCKMonogenicOn_const _ _)
      exact hG.2.2.1 (x, y₀) (hU₁' x hx)
    have hU₂W : ∀ x ∈ ball w.1 s, (x, y₀) ∈ W := fun x hx => hsW (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self]; exact ⟨hx, hs⟩)
    refine hgE (ball q.1 r) (ball w.1 s ∩ ball q.1 r) isOpen_ball
      ⟨⟨q.1, mem_ball_self hr⟩, (convex_ball _ _).isPreconnected⟩ (isOpen_ball.inter isOpen_ball)
      ⟨⟨w.1, mem_ball_self hs, hwB.1⟩, ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected⟩
      (fun x hx => ⟨(hWΩ _ (hU₂W x hx.1)).1, hx.2⟩)
      (fun h' => hq1 (h'.symm ▸ mem_ball_self hr : q.1 ∈ Ω₁ ∩ ball q.1 r).1) _ hm fun x hx => ?_
    rw [hGW (hU₂W x hx.1)]
    simp
  · -- the slice in `y`
    set x₀ := w.1
    have hU₁' : ∀ y ∈ ball q.2 r, (x₀, y) ∈ U₁ := fun y hy => hball x₀ y hwB.1 hy
    have hm : IsCKRightMonogenicOn (ball q.2 r) fun y => G (x₀, y) - g x₀ := by
      refine ⟨by simpa only [map_sub] using ((hG.2.1 x₀).mono hU₁').sub contDiffOn_const,
        fun y hy => ?_⟩
      have hd : DifferentiableAt ℝ (fun y => 𝔈 n (G (x₀, y))) y :=
        (((hG.2.1 x₀).mono hU₁').differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds hy)
      rw [ckPointRightDirac_sub hd (differentiableAt_const _), hG.2.2.2 (x₀, y) (hU₁' y hy)]
      simp [ckPointRightDirac, ckPartial_const]
    have hU₂W : ∀ y ∈ ball w.2 s, (x₀, y) ∈ W := fun y hy => hsW (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self]; exact ⟨hs, hy⟩)
    refine hhE (ball q.2 r) (ball w.2 s ∩ ball q.2 r) isOpen_ball
      ⟨⟨q.2, mem_ball_self hr⟩, (convex_ball _ _).isPreconnected⟩ (isOpen_ball.inter isOpen_ball)
      ⟨⟨w.2, mem_ball_self hs, hwB.2⟩, ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected⟩
      (fun y hy => ⟨(hWΩ _ (hU₂W y hy.1)).2, hy.2⟩)
      (fun h' => hq2 (h'.symm ▸ mem_ball_self hr : q.2 ∈ Ω₂ ∩ ball q.2 r).1) _ hm fun y hy => ?_
    rw [hGW (hU₂W y hy.1)]
    simp

/-- **[BPdom, Examples 4.5 (i), p. 14]**: the cartesian product of a left monogenic and a right
monogenic existence domain is a biregular existence domain. -/
theorem exists_isCKBiregularExistenceDomain_prod {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (h₁ : ∃ g, IsCKMonogenicOn Ω₁ g ∧ IsCKMonogenicExistenceDomain Ω₁ g)
    (h₂ : ∃ h, IsCKRightMonogenicOn Ω₂ h ∧ IsCKRightMonogenicExistenceDomain Ω₂ h) :
    ∃ F, IsCKBiregular (Ω₁ ×ˢ Ω₂) F ∧ IsCKBiregularExistenceDomain (Ω₁ ×ˢ Ω₂) F := by
  obtain ⟨g, hg, hgE⟩ := h₁
  obtain ⟨h, hh, hhE⟩ := h₂
  exact ⟨_, isCKBiregular_add_prod hg hh,
    isCKBiregularExistenceDomain_add_prod hΩ₁ hΩ₂ hg hgE hh hhE⟩

end CliffordAnalysis

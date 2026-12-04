/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Normal neighbourhoods of a hypersurface

For a set `S` in a real normed space `E` with a vector field `N` (the unit normal of a hypersurface
`S`), the normal map is `(p, t) ↦ p + t N(p)`. An open `Ω ⊇ S` is a **normal neighbourhood** of
`S` ([BDS84, Definition 5]) when every `x ∈ Ω` is `x = p_x + n_x N(p_x)` with `p_x ∈ S`, the
segment `{p_x + λ N(p_x) : 0 ≤ λ sgn n_x ≤ |n_x|}` lies in `Ω`, `p_x` and `n_x` are `C^∞` on `Ω`,
and `(p_x, n_x)` is the only pair `(p, t)` with `x = p + t N(p)` whose segment lies in `Ω`
(`IsNormalNhdWith`, `IsNormalNhd`). The source asks the pair to be unique among all `(p, t)`
(`IsNormalNhdPrinted`): read so, the unit sphere has no normal neighbourhood, every `x ≠ 0` lying
on the normals at `x/|x|` and at `−x/|x|`.

* The foot of a point of `S` is the point itself (`IsNormalNhdWith.foot_of_mem`); the points of
  the normal segment of `x` have the foot of `x` (`IsNormalNhdWith.foot_segment`); the normal
  segment is the straight segment `[p_x, x]` (`IsNormalNhdWith.segment_eq`).
* **Unique continuation** (`IsNormalNhdWith.eqOn_of_analyticOnNhd`): two functions analytic on a
  normal neighbourhood which agree near every point of `S` agree on it, through the convex
  thickenings of the normal segments (`eq_of_analyticOnNhd_of_segment_subset`).
* **Shrinking** (`IsNormalNhdWith.restrict`): the points of `Ω` whose normal segment lies in one
  of a family of open sets covering `S` form a normal neighbourhood.
* **Unions of chains** (`isNormalNhd_sUnion_of_isChain`) are normal neighbourhoods.
* **The tubular neighbourhood** (`exists_isNormalNhd_of_local`): if near every `p ∈ S` the normal
  map is inverted on `{‖q − p‖ < δ, |t| < δ}` by `C^∞` maps, and `‖N‖ ≤ 1` on `S`, then `S` has a
  normal neighbourhood. The normal map is injective on `⋃_p {‖q − p‖ < δ_p/3, |t| < δ_p/3}`, its
  image is the neighbourhood, and the uniqueness among the pairs whose segment lies in it follows
  by connectedness of `[0, 1]`.

Clifford-free.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff unitInterval

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A normal neighbourhood with feet `π` and heights `ν`** [BDS84, Definition 5, p. 64]: `Ω` is
open and contains `S`; `π`, `ν` are `C^∞` on `Ω`; every `x ∈ Ω` is `π x + ν x • N (π x)` with
`π x ∈ S` and its normal segment in `Ω` (ii)–(iii); and `(π x, ν x)` is the only pair `(p, t)`,
`p ∈ S`, with `x = p + t N(p)` whose segment lies in `Ω` (i). -/
def IsNormalNhdWith (S : Set E) (N : E → E) (Ω : Set E) (π : E → E) (ν : E → ℝ) : Prop :=
  IsOpen Ω ∧ S ⊆ Ω ∧ ContDiffOn ℝ ∞ π Ω ∧ ContDiffOn ℝ ∞ ν Ω ∧
    ∀ x ∈ Ω, π x ∈ S ∧ x = π x + ν x • N (π x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, π x + (s * ν x) • N (π x) ∈ Ω) ∧
      ∀ p ∈ S, ∀ t : ℝ, x = p + t • N p → (∀ s ∈ Icc (0 : ℝ) 1, p + (s * t) • N p ∈ Ω) →
        p = π x ∧ t = ν x

/-- **A normal neighbourhood** [BDS84, Definition 5, p. 64], the uniqueness in (i) among the
pairs whose normal segment (iii) lies in `Ω`. -/
def IsNormalNhd (S : Set E) (N : E → E) (Ω : Set E) : Prop :=
  ∃ π : E → E, ∃ ν : E → ℝ, IsNormalNhdWith S N Ω π ν

/-- **A normal neighbourhood as printed** [BDS84, Definition 5, p. 64]: the pair `(p_x, n_x)` of
(i) unique among all `p ∈ S`, `t ∈ ℝ` with `x = p + t N(p)`. -/
def IsNormalNhdPrinted (S : Set E) (N : E → E) (Ω : Set E) : Prop :=
  IsOpen Ω ∧ S ⊆ Ω ∧ ∃ π : E → E, ∃ ν : E → ℝ, ContDiffOn ℝ ∞ π Ω ∧ ContDiffOn ℝ ∞ ν Ω ∧
    ∀ x ∈ Ω, π x ∈ S ∧ x = π x + ν x • N (π x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, π x + (s * ν x) • N (π x) ∈ Ω) ∧
      ∀ p ∈ S, ∀ t : ℝ, x = p + t • N p → p = π x ∧ t = ν x

/-- A normal neighbourhood as printed is a normal neighbourhood. -/
theorem IsNormalNhdPrinted.isNormalNhd {S : Set E} {N : E → E} {Ω : Set E}
    (h : IsNormalNhdPrinted S N Ω) : IsNormalNhd S N Ω := by
  obtain ⟨hΩ, hS, π, ν, hπ, hν, h⟩ := h
  exact ⟨π, ν, hΩ, hS, hπ, hν, fun x hx =>
    ⟨(h x hx).1, (h x hx).2.1, (h x hx).2.2.1, fun p hp t ht _ => (h x hx).2.2.2 p hp t ht⟩⟩

/-- **No point has two normal feet** in a normal neighbourhood as printed: if `x = p + t N(p)` and
`x = q + s N(q)` with `p ≠ q` in `S`, `x` lies in no normal neighbourhood as printed. -/
theorem not_mem_of_isNormalNhdPrinted {S : Set E} {N : E → E} {Ω : Set E}
    (h : IsNormalNhdPrinted S N Ω) {x p q : E} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) {t s : ℝ}
    (hx₁ : x = p + t • N p) (hx₂ : x = q + s • N q) : x ∉ Ω := by
  obtain ⟨-, -, π, ν, -, -, h⟩ := h
  intro hx
  exact hpq (((h x hx).2.2.2 p hp t hx₁).1.trans ((h x hx).2.2.2 q hq s hx₂).1.symm)

namespace IsNormalNhdWith

variable {S : Set E} {N : E → E} {Ω : Set E} {π : E → E} {ν : E → ℝ}

theorem isOpen (h : IsNormalNhdWith S N Ω π ν) : IsOpen Ω := h.1

theorem subset (h : IsNormalNhdWith S N Ω π ν) : S ⊆ Ω := h.2.1

theorem foot_mem (h : IsNormalNhdWith S N Ω π ν) {x : E} (hx : x ∈ Ω) : π x ∈ S :=
  (h.2.2.2.2 x hx).1

theorem eq_foot_add (h : IsNormalNhdWith S N Ω π ν) {x : E} (hx : x ∈ Ω) :
    x = π x + ν x • N (π x) := (h.2.2.2.2 x hx).2.1

theorem segment_mem (h : IsNormalNhdWith S N Ω π ν) {x : E} (hx : x ∈ Ω) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : π x + (s * ν x) • N (π x) ∈ Ω := (h.2.2.2.2 x hx).2.2.1 s hs

theorem unique (h : IsNormalNhdWith S N Ω π ν) {x : E} (hx : x ∈ Ω) {p : E} (hp : p ∈ S) {t : ℝ}
    (hxp : x = p + t • N p) (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + (s * t) • N p ∈ Ω) :
    p = π x ∧ t = ν x := (h.2.2.2.2 x hx).2.2.2 p hp t hxp hseg

/-- The normal segment of `x` is the straight segment from its foot: `p_x + (s n_x) N(p_x) =
p_x + s (x − p_x)`. -/
theorem segment_eq (h : IsNormalNhdWith S N Ω π ν) {x : E} (hx : x ∈ Ω) (s : ℝ) :
    π x + (s * ν x) • N (π x) = π x + s • (x - π x) := by
  rw [show x - π x = ν x • N (π x) from sub_eq_iff_eq_add'.2 (h.eq_foot_add hx), smul_smul]

/-- **The foot of a point of `S` is the point itself**, at height `0`. -/
theorem foot_of_mem (h : IsNormalNhdWith S N Ω π ν) {p : E} (hp : p ∈ S) :
    π p = p ∧ ν p = 0 := by
  have h' := h.unique (h.subset hp) hp (t := 0) (by rw [zero_smul, add_zero]) fun s _ => by
    rw [mul_zero, zero_smul, add_zero]
    exact h.subset hp
  exact ⟨h'.1.symm, h'.2.symm⟩

/-- **The points of the normal segment of `x` have the foot of `x`**. -/
theorem foot_segment (h : IsNormalNhdWith S N Ω π ν) {x : E} (hx : x ∈ Ω) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    π (π x + (s * ν x) • N (π x)) = π x ∧ ν (π x + (s * ν x) • N (π x)) = s * ν x := by
  have h' := h.unique (h.segment_mem hx hs) (h.foot_mem hx) (t := s * ν x) rfl fun r hr => by
    rw [← mul_assoc]
    exact h.segment_mem hx ⟨mul_nonneg hr.1 hs.1, by nlinarith [hr.1, hr.2, hs.1, hs.2]⟩
  exact ⟨h'.1.symm, h'.2.symm⟩

theorem continuousOn_foot (h : IsNormalNhdWith S N Ω π ν) : ContinuousOn π Ω :=
  h.2.2.1.continuousOn

theorem continuousOn_height (h : IsNormalNhdWith S N Ω π ν) : ContinuousOn ν Ω :=
  h.2.2.2.1.continuousOn

/-- The straight segment `[p_x, x]` lies in `Ω`. -/
theorem segment_subset (h : IsNormalNhdWith S N Ω π ν) {x : E} (hx : x ∈ Ω) :
    segment ℝ (π x) x ⊆ Ω := by
  intro y hy
  rw [segment_eq_image'] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  show π x + s • (x - π x) ∈ Ω
  rw [← h.segment_eq hx s]
  exact h.segment_mem hx hs

end IsNormalNhdWith

/-! ## Unique continuation along segments -/

/-- A segment is compact. -/
theorem isCompact_segment' (a b : E) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- **Analytic continuation along a segment**: functions analytic on an open `W` containing the
segment `[a, b]` and equal near `a` are equal at `b`. -/
theorem eq_of_analyticOnNhd_of_segment_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Set E} (hW : IsOpen W) {F₁ F₂ : E → V} (hF₁ : AnalyticOnNhd ℝ F₁ W)
    (hF₂ : AnalyticOnNhd ℝ F₂ W) {a b : E} (hab : segment ℝ a b ⊆ W) (ha : F₁ =ᶠ[𝓝 a] F₂) :
    F₁ b = F₂ b := by
  obtain ⟨ε, hε, hεW⟩ := (isCompact_segment' a b).exists_thickening_subset_open hW hab
  have hconv : Convex ℝ (thickening ε (segment ℝ a b)) := (convex_segment a b).thickening ε
  have hmem : ∀ c ∈ segment ℝ a b, c ∈ thickening ε (segment ℝ a b) := fun c hc =>
    self_subset_thickening hε _ hc
  have h0 : (F₁ - F₂) =ᶠ[𝓝 a] 0 := by
    filter_upwards [ha] with y hy
    simp [hy]
  have h := ((hF₁.sub hF₂).mono hεW).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected (hmem a (left_mem_segment ℝ a b)) h0 (hmem b (right_mem_segment ℝ a b))
  simpa [sub_eq_zero] using h

namespace IsNormalNhdWith

variable {S : Set E} {N : E → E} {Ω : Set E} {π : E → E} {ν : E → ℝ}

/-- **Unique continuation from `S`**: two functions analytic on a normal neighbourhood which agree
near every point of `S` agree on it. -/
theorem eqOn_of_analyticOnNhd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : IsNormalNhdWith S N Ω π ν) {F₁ F₂ : E → V} (hF₁ : AnalyticOnNhd ℝ F₁ Ω)
    (hF₂ : AnalyticOnNhd ℝ F₂ Ω) (hS : ∀ p ∈ S, F₁ =ᶠ[𝓝 p] F₂) : EqOn F₁ F₂ Ω := fun _ hx =>
  eq_of_analyticOnNhd_of_segment_subset h.isOpen hF₁ hF₂ (h.segment_subset hx)
    (hS _ (h.foot_mem hx))

/-- The normal segments of the points near `x` lie in any open set containing that of `x`. -/
theorem eventually_segment_subset (h : IsNormalNhdWith S N Ω π ν) {x : E} (hx : x ∈ Ω)
    {W : Set E} (hW : IsOpen W) (hxW : segment ℝ (π x) x ⊆ W) :
    ∀ᶠ y in 𝓝 x, segment ℝ (π y) y ⊆ W := by
  obtain ⟨ε, hε, hεW⟩ := (isCompact_segment' (π x) x).exists_thickening_subset_open hW hxW
  have hπc : ContinuousAt π x := (h.continuousOn_foot x hx).continuousAt (h.isOpen.mem_nhds hx)
  filter_upwards [hπc.eventually (ball_mem_nhds (π x) hε), ball_mem_nhds x hε] with y hy hy'
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  refine hεW (mem_thickening_iff.2 ⟨π x + s • (x - π x),
    by rw [segment_eq_image']; exact ⟨s, hs, rfl⟩, ?_⟩)
  rw [mem_ball] at hy'
  show dist (π y + s • (y - π y)) (π x + s • (x - π x)) < ε
  have : π y + s • (y - π y) - (π x + s • (x - π x)) = (1 - s) • (π y - π x) + s • (y - x) := by
    module
  rw [dist_eq_norm, this]
  calc ‖(1 - s) • (π y - π x) + s • (y - x)‖
      ≤ ‖(1 - s) • (π y - π x)‖ + ‖s • (y - x)‖ := norm_add_le _ _
    _ = (1 - s) * ‖π y - π x‖ + s * ‖y - x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
          Real.norm_of_nonneg hs.1]
    _ < (1 - s) * ε + s * ε := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        rcases eq_or_lt_of_le hs.1 with h0 | h0
        · subst h0; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hy
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hy.le (by linarith [hs.2]))
            (mul_lt_mul_of_pos_left hy' h0)
    _ = ε := by ring

/-- **Shrinking a normal neighbourhood**: for open sets `W i` covering `S`, the points of `Ω`
whose normal segment lies in one `W i` form a normal neighbourhood, with the same feet. -/
theorem restrict (h : IsNormalNhdWith S N Ω π ν) {ι : Type*} {W : ι → Set E}
    (hW : ∀ i, IsOpen (W i)) (hSW : ∀ p ∈ S, ∃ i, p ∈ W i) :
    IsNormalNhdWith S N {x | x ∈ Ω ∧ ∃ i, segment ℝ (π x) x ⊆ W i} π ν := by
  set Ω' := {x | x ∈ Ω ∧ ∃ i, segment ℝ (π x) x ⊆ W i}
  have hΩ'Ω : Ω' ⊆ Ω := fun x hx => hx.1
  have hΩ' : IsOpen Ω' := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨hx, i, hi⟩ => ?_
    filter_upwards [h.isOpen.mem_nhds hx, h.eventually_segment_subset hx (hW i) hi] with y hy hy'
    exact ⟨hy, i, hy'⟩
  -- the normal segment of a point of the segment of `x` is part of that of `x`
  have hsub : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, segment ℝ (π (π x + (s * ν x) • N (π x)))
      (π x + (s * ν x) • N (π x)) ⊆ segment ℝ (π x) x := fun x hx s hs => by
    rw [(h.foot_segment hx hs).1, h.segment_eq hx]
    refine (convex_segment (π x) x).segment_subset (left_mem_segment ℝ _ _) ?_
    rw [segment_eq_image']
    exact ⟨s, hs, rfl⟩
  refine ⟨hΩ', fun p hp => ⟨h.subset hp, ?_⟩, h.2.2.1.mono hΩ'Ω, h.2.2.2.1.mono hΩ'Ω,
    fun x hx => ⟨h.foot_mem hx.1, h.eq_foot_add hx.1, fun s hs => ?_, fun p hp t hxp hseg => ?_⟩⟩
  · obtain ⟨i, hi⟩ := hSW p hp
    refine ⟨i, ?_⟩
    rw [(h.foot_of_mem hp).1, segment_same]
    exact singleton_subset_iff.2 hi
  · obtain ⟨i, hi⟩ := hx.2
    exact ⟨h.segment_mem hx.1 hs, i, (hsub x hx.1 s hs).trans hi⟩
  · exact h.unique hx.1 hp hxp fun s hs => hΩ'Ω (hseg s hs)

end IsNormalNhdWith

/-! ## Unions of chains -/

/-- **The union of a chain of normal neighbourhoods is a normal neighbourhood**: a compact normal
segment in the union lies in one member of the chain. -/
theorem isNormalNhd_sUnion_of_isChain {S : Set E} {N : E → E} {c : Set (Set E)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (hcN : ∀ Ω ∈ c, IsNormalNhd S N Ω) :
    IsNormalNhd S N (⋃₀ c) := by
  classical
  choose! π ν hπν using hcN
  -- a compact set in the union lies in one member
  have hdir : DirectedOn (· ⊆ ·) c := hc.directedOn
  have hcpt : ∀ K : Set E, IsCompact K → K ⊆ ⋃₀ c → ∃ Ω ∈ c, K ⊆ Ω := by
    intro K hK hKc
    rw [sUnion_eq_iUnion] at hKc
    have : Nonempty c := hne.to_subtype
    obtain ⟨Ω, hΩ⟩ := hK.elim_directed_cover (fun Ω : c => (Ω : Set E))
      (fun Ω => (hπν Ω Ω.2).isOpen) hKc (by
        intro a b
        obtain ⟨z, hz, haz, hbz⟩ := hdir a a.2 b b.2
        exact ⟨⟨z, hz⟩, haz, hbz⟩)
    exact ⟨Ω, Ω.2, hΩ⟩
  -- the feet agree on the members of the chain
  have hcompat : ∀ Ω ∈ c, ∀ Ω' ∈ c, Ω ⊆ Ω' → ∀ x ∈ Ω, π Ω x = π Ω' x ∧ ν Ω x = ν Ω' x := by
    intro Ω hΩ Ω' hΩ' hΩΩ' x hx
    have h := (hπν Ω' hΩ').unique (hΩΩ' hx) ((hπν Ω hΩ).foot_mem hx) ((hπν Ω hΩ).eq_foot_add hx)
      fun s hs => hΩΩ' ((hπν Ω hΩ).segment_mem hx hs)
    exact h
  have hcompat' : ∀ Ω ∈ c, ∀ Ω' ∈ c, ∀ x ∈ Ω, x ∈ Ω' → π Ω x = π Ω' x ∧ ν Ω x = ν Ω' x := by
    intro Ω hΩ Ω' hΩ' x hx hx'
    rcases hc.total hΩ hΩ' with h | h
    · exact hcompat Ω hΩ Ω' hΩ' h x hx
    · obtain ⟨h1, h2⟩ := hcompat Ω' hΩ' Ω hΩ h x hx'
      exact ⟨h1.symm, h2.symm⟩
  set πU : E → E := fun x => if h : ∃ Ω ∈ c, x ∈ Ω then π h.choose x else x
  set νU : E → ℝ := fun x => if h : ∃ Ω ∈ c, x ∈ Ω then ν h.choose x else 0
  have hU : ∀ Ω ∈ c, ∀ x ∈ Ω, πU x = π Ω x ∧ νU x = ν Ω x := by
    intro Ω hΩ x hx
    have hex : ∃ Ω ∈ c, x ∈ Ω := ⟨Ω, hΩ, hx⟩
    simp only [πU, νU, hex, ↓reduceDIte]
    exact hcompat' _ hex.choose_spec.1 Ω hΩ x hex.choose_spec.2 hx
  have hopen : IsOpen (⋃₀ c) := isOpen_sUnion fun Ω hΩ => (hπν Ω hΩ).isOpen
  have hloc : ∀ Ω ∈ c, πU =ᶠ[𝓝ˢ Ω] π Ω ∧ νU =ᶠ[𝓝ˢ Ω] ν Ω := by
    intro Ω hΩ
    have hmem : Ω ∈ 𝓝ˢ Ω := (hπν Ω hΩ).isOpen.mem_nhdsSet.2 subset_rfl
    exact ⟨Filter.eventually_of_mem hmem fun x hx => (hU Ω hΩ x hx).1,
      Filter.eventually_of_mem hmem fun x hx => (hU Ω hΩ x hx).2⟩
  refine ⟨πU, νU, hopen, fun p hp => ?_, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨Ω, hΩ⟩ := hne
    exact ⟨Ω, hΩ, (hπν Ω hΩ).subset hp⟩
  · intro x hx
    obtain ⟨Ω, hΩ, hxΩ⟩ := hx
    have h1 : ContDiffAt ℝ ∞ (π Ω) x :=
      ((hπν Ω hΩ).2.2.1 x hxΩ).contDiffAt ((hπν Ω hΩ).isOpen.mem_nhds hxΩ)
    exact (h1.congr_of_eventuallyEq ((hloc Ω hΩ).1.filter_mono
      (nhds_le_nhdsSet hxΩ))).contDiffWithinAt
  · intro x hx
    obtain ⟨Ω, hΩ, hxΩ⟩ := hx
    have h1 : ContDiffAt ℝ ∞ (ν Ω) x :=
      ((hπν Ω hΩ).2.2.2.1 x hxΩ).contDiffAt ((hπν Ω hΩ).isOpen.mem_nhds hxΩ)
    exact (h1.congr_of_eventuallyEq ((hloc Ω hΩ).2.filter_mono
      (nhds_le_nhdsSet hxΩ))).contDiffWithinAt
  · obtain ⟨Ω, hΩ, hxΩ⟩ := hx
    have hh := hπν Ω hΩ
    rw [(hU Ω hΩ x hxΩ).1, (hU Ω hΩ x hxΩ).2]
    refine ⟨hh.foot_mem hxΩ, hh.eq_foot_add hxΩ, fun s hs => ⟨Ω, hΩ, hh.segment_mem hxΩ hs⟩,
      fun p hp t hxp hseg => ?_⟩
    -- the segment of `(p, t)` is compact, hence in one member
    have hK : IsCompact ((fun s : ℝ => p + (s * t) • N p) '' Icc 0 1) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨Ω', hΩ', hKΩ'⟩ := hcpt _ hK (by
      rintro _ ⟨s, hs, rfl⟩
      exact hseg s hs)
    have hxΩ' : x ∈ Ω' := by
      have := hKΩ' ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      simpa [one_mul, ← hxp] using this
    have h' := (hπν Ω' hΩ').unique hxΩ' hp hxp fun s hs => hKΩ' ⟨s, hs, rfl⟩
    rw [h'.1, h'.2]
    exact hcompat' Ω' hΩ' Ω hΩ x hxΩ' hxΩ

/-! ## The tubular neighbourhood -/

section Tube

variable {S : Set E} {N : E → E}

/-- **The tubular neighbourhood.** Let `‖N‖ ≤ 1` on `S`, and let every `p ∈ S` have `δ > 0`, an
open `O` and maps `π`, `ν`, `C^∞` on `O`, such that `q + t N(q) ∈ O` with `π = q`, `ν = t` there
for `q ∈ S`, `‖q − p‖ < δ`, `|t| < δ`, and conversely every `x ∈ O` is `π x + ν x N(π x)` with
`π x ∈ S`, `‖π x − p‖ < δ`, `|ν x| < δ`. Then `S` has a normal neighbourhood. -/
theorem exists_isNormalNhd_of_local (hN : ∀ q ∈ S, ‖N q‖ ≤ 1)
    (hloc : ∀ p ∈ S, ∃ δ > 0, ∃ O : Set E, IsOpen O ∧ ∃ π : E → E, ∃ ν : E → ℝ,
      ContDiffOn ℝ ∞ π O ∧ ContDiffOn ℝ ∞ ν O ∧
      (∀ q ∈ S, ‖q - p‖ < δ → ∀ t : ℝ, |t| < δ →
        q + t • N q ∈ O ∧ π (q + t • N q) = q ∧ ν (q + t • N q) = t) ∧
      (∀ x ∈ O, π x ∈ S ∧ ‖π x - p‖ < δ ∧ |ν x| < δ ∧ π x + ν x • N (π x) = x)) :
    ∃ Ω, IsNormalNhd S N Ω := by
  classical
  choose! δ hδ O hO π ν hπ hν hL1 hL2 using hloc
  -- the shrunken pieces
  set O' : E → Set E := fun p => {x | x ∈ O p ∧ ‖π p x - p‖ < δ p / 3 ∧ |ν p x| < δ p / 3}
  have hO' : ∀ p ∈ S, IsOpen (O' p) := by
    intro p hp
    have h1 := (hπ p hp).continuousOn.isOpen_inter_preimage (hO p hp) (isOpen_ball (x := p)
      (ε := δ p / 3))
    have h2 := ((hν p hp).continuousOn.mono inter_subset_left).isOpen_inter_preimage h1
      (isOpen_ball (x := (0 : ℝ)) (ε := δ p / 3))
    convert h2 using 1
    ext x
    simp only [O', mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_ball, dist_eq_norm, sub_zero,
      Real.norm_eq_abs, and_assoc]
  -- injectivity of the normal map on the pieces
  have hinj₀ : ∀ p ∈ S, ∀ p' ∈ S, δ p' ≤ δ p → ∀ q ∈ S, ∀ q' ∈ S, ∀ t t' : ℝ,
      ‖q - p‖ < δ p / 3 → |t| < δ p / 3 → ‖q' - p'‖ < δ p' / 3 → |t'| < δ p' / 3 →
      q + t • N q = q' + t' • N q' → q = q' ∧ t = t' := by
    intro p hp p' hp' hδpp' q hq q' hq' t t' hqp ht hqp' ht' heq
    have hqq' : ‖q' - q‖ ≤ |t| + |t'| := by
      have : q' - q = t • N q - t' • N q' := by
        rw [sub_eq_sub_iff_add_eq_add, ← heq]; abel
      rw [this]
      calc ‖t • N q - t' • N q'‖ ≤ ‖t • N q‖ + ‖t' • N q'‖ := norm_sub_le _ _
        _ ≤ |t| * 1 + |t'| * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left (hN q hq) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hN q' hq') (abs_nonneg _))
        _ = |t| + |t'| := by ring
    have hq'p : ‖q' - p‖ < δ p := by
      calc ‖q' - p‖ = ‖(q' - q) + (q - p)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖q' - q‖ + ‖q - p‖ := norm_add_le _ _
        _ < δ p := by linarith [hδ p hp]
    have ht'p : |t'| < δ p := by linarith [hδ p' hp']
    have h1 := hL1 p hp q hq (by linarith [hδ p hp]) t (by linarith [hδ p hp])
    have h2 := hL1 p hp q' hq' hq'p t' ht'p
    rw [heq] at h1
    exact ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
  have hinj : ∀ p ∈ S, ∀ p' ∈ S, ∀ q ∈ S, ∀ q' ∈ S, ∀ t t' : ℝ,
      ‖q - p‖ < δ p / 3 → |t| < δ p / 3 → ‖q' - p'‖ < δ p' / 3 → |t'| < δ p' / 3 →
      q + t • N q = q' + t' • N q' → q = q' ∧ t = t' := by
    intro p hp p' hp' q hq q' hq' t t' h1 h2 h3 h4 heq
    rcases le_total (δ p') (δ p) with h | h
    · exact hinj₀ p hp p' hp' h q hq q' hq' t t' h1 h2 h3 h4 heq
    · have := hinj₀ p' hp' p hp h q' hq' q hq t' t h3 h4 h1 h2 heq.symm
      exact ⟨this.1.symm, this.2.symm⟩
  -- the neighbourhood and its feet
  set T : Set E := ⋃ p ∈ S, O' p
  have hT : IsOpen T := isOpen_biUnion hO'
  set πT : E → E := fun x => if h : ∃ p ∈ S, x ∈ O' p then π h.choose x else x
  set νT : E → ℝ := fun x => if h : ∃ p ∈ S, x ∈ O' p then ν h.choose x else 0
  have hrep : ∀ p ∈ S, ∀ x ∈ O' p, π p x ∈ S ∧ ‖π p x - p‖ < δ p / 3 ∧ |ν p x| < δ p / 3 ∧
      π p x + ν p x • N (π p x) = x := fun p hp x hx =>
    ⟨(hL2 p hp x hx.1).1, hx.2.1, hx.2.2, (hL2 p hp x hx.1).2.2.2⟩
  have hcanon : ∀ p ∈ S, ∀ x ∈ O' p, πT x = π p x ∧ νT x = ν p x := by
    intro p hp x hx
    have hex : ∃ p ∈ S, x ∈ O' p := ⟨p, hp, hx⟩
    simp only [πT, νT, hex, ↓reduceDIte]
    obtain ⟨hp₀, hx₀⟩ := hex.choose_spec
    have r₀ := hrep _ hp₀ x hx₀
    have r := hrep p hp x hx
    exact hinj _ hp₀ p hp _ r₀.1 _ r.1 _ _ r₀.2.1 r₀.2.2.1 r.2.1 r.2.2.1
      (r₀.2.2.2.trans r.2.2.2.symm)
  -- a pair inside a piece is canonical
  have hpiece : ∀ p ∈ S, ∀ q ∈ S, ∀ t : ℝ, ‖q - p‖ < δ p / 3 → |t| < δ p / 3 →
      q + t • N q ∈ O' p ∧ πT (q + t • N q) = q ∧ νT (q + t • N q) = t := by
    intro p hp q hq t hqp ht
    have h := hL1 p hp q hq (by linarith [hδ p hp]) t (by linarith [hδ p hp])
    have hmem : q + t • N q ∈ O' p := ⟨h.1, by rw [h.2.1]; exact hqp, by rw [h.2.2]; exact ht⟩
    rw [(hcanon p hp _ hmem).1, (hcanon p hp _ hmem).2]
    exact ⟨hmem, h.2.1, h.2.2⟩
  have hTcd : ∀ x ∈ T, ContDiffAt ℝ ∞ πT x ∧ ContDiffAt ℝ ∞ νT x := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    have hev : ∀ᶠ y in 𝓝 x, πT y = π p y ∧ νT y = ν p y :=
      Filter.eventually_of_mem ((hO' p hp).mem_nhds hxp) fun y hy => hcanon p hp y hy
    exact ⟨((hπ p hp x hxp.1).contDiffAt ((hO p hp).mem_nhds hxp.1)).congr_of_eventuallyEq
        (hev.mono fun _ h => h.1),
      ((hν p hp x hxp.1).contDiffAt ((hO p hp).mem_nhds hxp.1)).congr_of_eventuallyEq
        (hev.mono fun _ h => h.2)⟩
  have hπc : ContinuousOn πT T := fun x hx => (hTcd x hx).1.continuousAt.continuousWithinAt
  have hνc : ContinuousOn νT T := fun x hx => (hTcd x hx).2.continuousAt.continuousWithinAt
  refine ⟨T, πT, νT, hT, fun p hp => mem_iUnion₂.2 ⟨p, hp, ?_⟩,
    fun x hx => (hTcd x hx).1.contDiffWithinAt, fun x hx => (hTcd x hx).2.contDiffWithinAt,
    fun x hx => ?_⟩
  · have h := hpiece p hp p hp 0 (by rw [sub_self, norm_zero]; linarith [hδ p hp])
      (by rw [abs_zero]; linarith [hδ p hp])
    simpa using h.1
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
  obtain ⟨hπx, hνx⟩ := hcanon p hp x hxp
  obtain ⟨hqS, hqp, htp, hxeq⟩ := hrep p hp x hxp
  refine ⟨by rw [hπx]; exact hqS, by rw [hπx, hνx, hxeq], fun s hs => ?_,
    fun q' hq' t' hxq' hseg => ?_⟩
  · rw [hπx, hνx]
    have hst : |s * ν p x| < δ p / 3 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      calc s * |ν p x| ≤ 1 * |ν p x| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
        _ < δ p / 3 := by rw [one_mul]; exact htp
    exact mem_iUnion₂.2 ⟨p, hp, (hpiece p hp _ hqS _ hqp hst).1⟩
  · -- connectedness of `[0, 1]`
    set γ : I → E := fun s => q' + ((s : ℝ) * t') • N q'
    have hγc : Continuous γ := by fun_prop
    have hγT : ∀ s : I, γ s ∈ T := fun s => hseg s s.2
    set A : Set I := {s | πT (γ s) = q' ∧ νT (γ s) = (s : ℝ) * t'}
    have hA0 : (0 : I) ∈ A := by
      have h := hpiece q' hq' q' hq' 0 (by rw [sub_self, norm_zero]; linarith [hδ q' hq'])
        (by rw [abs_zero]; linarith [hδ q' hq'])
      simp only [zero_smul, add_zero] at h
      simp only [A, γ, mem_ofPred_eq, Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
      exact ⟨h.2.1, h.2.2⟩
    have hAclosed : IsClosed A := by
      have h1 : ContinuousOn πT T := hπc
      have hc1 : Continuous fun s : I => πT (γ s) :=
        h1.comp_continuous hγc hγT
      have hc2 : Continuous fun s : I => νT (γ s) := hνc.comp_continuous hγc hγT
      exact (isClosed_eq hc1 continuous_const).inter
        (isClosed_eq hc2 (continuous_subtype_val.mul continuous_const))
    have hAopen : IsOpen A := by
      refine isOpen_iff_mem_nhds.2 fun s hs => ?_
      obtain ⟨p₁, hp₁, hs₁⟩ := mem_iUnion₂.1 (hγT s)
      have hc := hcanon p₁ hp₁ _ hs₁
      have hq'p₁ : ‖q' - p₁‖ < δ p₁ / 3 := by
        have := hs₁.2.1
        rwa [← hc.1, hs.1] at this
      have hst : |(s : ℝ) * t'| < δ p₁ / 3 := by
        have := hs₁.2.2
        rwa [← hc.2, hs.2] at this
      have hev : ∀ᶠ r : I in 𝓝 s, |(r : ℝ) * t'| < δ p₁ / 3 :=
        ((continuous_subtype_val.mul continuous_const).abs.continuousAt).eventually
          (gt_mem_nhds hst)
      filter_upwards [hev] with r hr
      have h := hpiece p₁ hp₁ q' hq' _ hq'p₁ hr
      exact ⟨h.2.1, h.2.2⟩
    have hAuniv : A = univ := IsClopen.eq_univ ⟨hAclosed, hAopen⟩ ⟨0, hA0⟩
    have h1 : (1 : I) ∈ A := hAuniv ▸ mem_univ _
    simp only [A, γ, mem_ofPred_eq, Set.Icc.coe_one, one_mul] at h1
    rw [← hxq'] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩

end Tube

end ClassicalAnalysis

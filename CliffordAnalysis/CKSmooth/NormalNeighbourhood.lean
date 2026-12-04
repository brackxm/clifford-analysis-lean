/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.AnalyticCKExtension

/-!
# The pyramid and `x₀`-normal neighbourhoods

[BDS82, 14.1, p. 108; 14.3, p. 110]. In the CK model `ℝ^{m+1} = ℝ × ℝᵐ`, `ℝᵐ` the hyperplane
`x₀ = 0`, the open parallelepiped with centre `c` and edges `2ρ` is
`C_m(c, ρ) = {x : |xᵢ − cᵢ| < ρᵢ}` (`ckBox`), and the curved pyramid over it is

`C_{m+1}(c, ρ) = {(x₀, x) : x₀² + (xᵢ − cᵢ)² < ρᵢ², i = 1, …, m}`   (`ckPyramid`);

14.1 takes `c = 0`, and the proof of 14.4 uses the pyramids `C_{m+1}(y, ρ)`. The pyramid is open
(`isOpen_ckPyramid`), lies over its basis (`mem_ckBox_of_mem_ckPyramid`), and
`C_{m+1}(c, ρ) ∩ ℝᵐ = C_m(c, ρ)` (`preimage_mk_zero_ckPyramid`, 14.1).

An open neighbourhood `U` of `Ω ⊆ ℝᵐ` in `ℝ^{m+1}` is **`x₀`-normal** (`IsX0NormalNhd`, 14.3) if
for each `x ∈ U` the line `{x + t e₀}` meets `U` in a connected set containing just one point of
`Ω`. Equivalently, every `(x₀, x) ∈ U` has `x ∈ Ω`, and the vertical slice
`{s : (s, x) ∈ U}` is preconnected (`isX0NormalNhd_iff`). The pyramid is an `x₀`-normal
neighbourhood of its basis (`isX0NormalNhd_ckPyramid`); unions of `x₀`-normal neighbourhoods are
`x₀`-normal (`IsX0NormalNhd.iUnion`, `IsX0NormalNhd.union`, as in the proof of 14.4); and every
open neighbourhood of `{0} × Ω`, `Ω` open, contains one (`exists_isX0NormalNhd_subset`).

Hence the CK extension of 14.4 (`exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt`)
lives on an `x₀`-normal neighbourhood (`exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq`), where
it is unique (`IsX0NormalNhd.eqOn_of_smoothCKMonogenicOnNhd`): every point is joined to `x₀ = 0`
inside its connected component of `U`, by the vertical segment.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The pyramid (14.1) -/

/-- **The open parallelepiped** `C_m(c, ρ) = {x : |xᵢ − cᵢ| < ρᵢ}` with centre `c` and edges `2ρ`
[BDS82, 14.1, p. 108]. -/
def ckBox (c : EuclideanPoint n) (ρ : Fin n → ℝ) : Set (EuclideanPoint n) :=
  {x | ∀ i, |x i - c i| < ρ i}

/-- **The pyramid** `C_{m+1}(c, ρ) = {(x₀, x) : x₀² + (xᵢ − cᵢ)² < ρᵢ², i = 1, …, m}`
[BDS82, 14.1, p. 108], the source's `c = 0`. -/
def ckPyramid (c : EuclideanPoint n) (ρ : Fin n → ℝ) : Set (ℝ × EuclideanPoint n) :=
  {p | ∀ i, p.1 ^ 2 + (p.2 i - c i) ^ 2 < ρ i ^ 2}

theorem isOpen_ckBox (c : EuclideanPoint n) (ρ : Fin n → ℝ) : IsOpen (ckBox c ρ) := by
  have h : ckBox c ρ = ⋂ i, {x : EuclideanPoint n | |x i - c i| < ρ i} := by
    ext x
    simp [ckBox]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- **The pyramid is open** [BDS82, 14.1, p. 108]. -/
theorem isOpen_ckPyramid (c : EuclideanPoint n) (ρ : Fin n → ℝ) : IsOpen (ckPyramid c ρ) := by
  have h : ckPyramid c ρ =
      ⋂ i, {p : ℝ × EuclideanPoint n | p.1 ^ 2 + (p.2 i - c i) ^ 2 < ρ i ^ 2} := by
    ext p
    simp [ckPyramid]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- **`(0, x) ∈ C_{m+1}(c, ρ)` iff `x ∈ C_m(c, ρ)`**, for edges `ρᵢ ≥ 0`. -/
theorem mk_zero_mem_ckPyramid_iff {c : EuclideanPoint n} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (x : EuclideanPoint n) : ((0 : ℝ), x) ∈ ckPyramid c ρ ↔ x ∈ ckBox c ρ := by
  simp only [ckPyramid, ckBox, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [sq, zero_mul, zero_add, sq_lt_sq, abs_of_nonneg (hρ i)]

/-- **`C_{m+1}(c, ρ) ∩ ℝᵐ = C_m(c, ρ)`** [BDS82, 14.1, p. 108], `ℝᵐ` the hyperplane `x₀ = 0`,
for edges `ρᵢ ≥ 0`. -/
theorem preimage_mk_zero_ckPyramid {c : EuclideanPoint n} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    Prod.mk (0 : ℝ) ⁻¹' ckPyramid c ρ = ckBox c ρ :=
  ext fun x => mk_zero_mem_ckPyramid_iff hρ x

/-- **The pyramid lies over its basis** [BDS82, 14.1, p. 108]: `(x₀, x) ∈ C_{m+1}(c, ρ)` gives
`x ∈ C_m(c, ρ)`, for edges `ρᵢ ≥ 0`. -/
theorem mem_ckBox_of_mem_ckPyramid {c : EuclideanPoint n} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ ckPyramid c ρ) : p.2 ∈ ckBox c ρ :=
  fun i => by
    have h := hp i
    rw [← abs_of_nonneg (hρ i), ← sq_lt_sq]
    nlinarith [sq_nonneg p.1]

/-- Shrinking `|x₀|` stays in the pyramid. -/
theorem mem_ckPyramid_of_abs_le {c : EuclideanPoint n} {ρ : Fin n → ℝ} {s t : ℝ}
    {x : EuclideanPoint n} (h : (s, x) ∈ ckPyramid c ρ) (hts : |t| ≤ |s|) :
    (t, x) ∈ ckPyramid c ρ := fun i => by
  have h1 := h i
  have h2 : t ^ 2 ≤ s ^ 2 := sq_le_sq.2 hts
  simp only at h1 ⊢
  linarith

/-! ## `x₀`-normal neighbourhoods (14.3) -/

/-- **`x₀`-normal open neighbourhood** [BDS82, 14.3, p. 110]: `U ⊆ ℝ^{m+1}` is an open
neighbourhood of `Ω ⊆ ℝᵐ` (`(0, x) ∈ U` for `x ∈ Ω`), and for each `p ∈ U` the line
`{p + t e₀ : t ∈ ℝ}` meets `U` in a connected set which contains just one point of `Ω`. -/
def IsX0NormalNhd (Ω : Set (EuclideanPoint n)) (U : Set (ℝ × EuclideanPoint n)) : Prop :=
  IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
    ∀ p ∈ U, IsConnected (range (fun t : ℝ => p + (t, (0 : EuclideanPoint n))) ∩ U) ∧
      ∃! q, q ∈ range (fun t : ℝ => p + (t, (0 : EuclideanPoint n))) ∩ U ∧
        q ∈ Prod.mk (0 : ℝ) '' Ω

/-- The line `{p + t e₀}` meets `U` in the vertical slice `{s : (s, p₂) ∈ U}`. -/
theorem range_add_inter_eq_image (p : ℝ × EuclideanPoint n) (U : Set (ℝ × EuclideanPoint n)) :
    range (fun t : ℝ => p + (t, (0 : EuclideanPoint n))) ∩ U =
      (fun s : ℝ => (s, p.2)) '' {s | (s, p.2) ∈ U} := by
  ext q
  have hadd : ∀ t : ℝ, p + (t, (0 : EuclideanPoint n)) = (p.1 + t, p.2) := fun t =>
    Prod.ext rfl (add_zero _)
  simp only [mem_inter_iff, mem_range, mem_image, hadd]
  constructor
  · rintro ⟨⟨t, rfl⟩, hq⟩
    exact ⟨p.1 + t, hq, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s - p.1, by rw [add_sub_cancel]⟩, hs⟩

/-- **The slice form of `x₀`-normality** [BDS82, 14.3, p. 110]: `U` is an `x₀`-normal
neighbourhood of `Ω` iff it is open, contains `{0} × Ω`, and every `(x₀, x) ∈ U` has `x ∈ Ω` and a
preconnected vertical slice `{s : (s, x) ∈ U}`. -/
theorem isX0NormalNhd_iff {Ω : Set (EuclideanPoint n)} {U : Set (ℝ × EuclideanPoint n)} :
    IsX0NormalNhd Ω U ↔ IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
      ∀ p ∈ U, p.2 ∈ Ω ∧ IsPreconnected {s : ℝ | (s, p.2) ∈ U} := by
  have hpre : ∀ p : ℝ × EuclideanPoint n, IsPreconnected
      (range (fun t : ℝ => p + (t, (0 : EuclideanPoint n))) ∩ U) ↔
        IsPreconnected {s : ℝ | (s, p.2) ∈ U} := fun p => by
    rw [range_add_inter_eq_image]
    exact (isEmbedding_prodMkLeft (X := ℝ) p.2).isInducing.isPreconnected_image
  have hmem : ∀ p ∈ U, p ∈ range (fun t : ℝ => p + (t, (0 : EuclideanPoint n))) ∩ U :=
    fun p hp => ⟨⟨0, by simp⟩, hp⟩
  -- the points of the line in `U` and in `{0} × Ω`
  have hpt : ∀ p : ℝ × EuclideanPoint n, ∀ q, (q ∈ range (fun t : ℝ =>
      p + (t, (0 : EuclideanPoint n))) ∩ U ∧ q ∈ Prod.mk (0 : ℝ) '' Ω) ↔
        q = (0, p.2) ∧ p.2 ∈ Ω ∧ ((0 : ℝ), p.2) ∈ U := fun p q => by
    rw [range_add_inter_eq_image]
    constructor
    · rintro ⟨⟨s, hs, hsq⟩, x, hx, hxq⟩
      rw [← hsq] at hxq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxq
      simp only at h1 h2
      subst h1 h2 hsq
      exact ⟨rfl, hx, hs⟩
    · rintro ⟨rfl, hx, hU⟩
      exact ⟨⟨0, hU, rfl⟩, p.2, hx, rfl⟩
  refine and_congr_right fun _ => and_congr_right fun h0 => forall₂_congr fun p hp => ?_
  have hne : (range (fun t : ℝ => p + (t, (0 : EuclideanPoint n))) ∩ U).Nonempty :=
    ⟨p, hmem p hp⟩
  rw [IsConnected, hpre p]
  constructor
  · rintro ⟨⟨-, hc⟩, q, hq, -⟩
    exact ⟨((hpt p q).1 hq).2.1, hc⟩
  · rintro ⟨hx, hc⟩
    exact ⟨⟨hne, hc⟩, (0, p.2), (hpt p _).2 ⟨rfl, hx, h0 _ hx⟩,
      fun q hq => ((hpt p q).1 hq).1⟩

/-- A set of reals closed under shrinking `|s|` is preconnected. -/
theorem isPreconnected_of_abs_le {S : Set ℝ} (h : ∀ s ∈ S, ∀ t : ℝ, |t| ≤ |s| → t ∈ S) :
    IsPreconnected S := by
  refine Set.OrdConnected.isPreconnected ⟨fun a ha b hb t ht => ?_⟩
  have hle := abs_le_max_abs_abs ht.1 ht.2
  rcases max_choice |a| |b| with hm | hm <;> rw [hm] at hle
  · exact h a ha t hle
  · exact h b hb t hle

/-- **The pyramid is an `x₀`-normal neighbourhood of its basis** [BDS82, 14.1, p. 108; 14.3,
p. 110], for edges `ρᵢ ≥ 0`. -/
theorem isX0NormalNhd_ckPyramid {c : EuclideanPoint n} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    IsX0NormalNhd (ckBox c ρ) (ckPyramid c ρ) :=
  isX0NormalNhd_iff.2 ⟨isOpen_ckPyramid c ρ, fun x hx => (mk_zero_mem_ckPyramid_iff hρ x).2 hx,
    fun _ hp => ⟨mem_ckBox_of_mem_ckPyramid hρ hp,
      isPreconnected_of_abs_le fun _ hs _ hts => mem_ckPyramid_of_abs_le hs hts⟩⟩

/-- **A union of `x₀`-normal neighbourhoods is `x₀`-normal** [BDS82, 14.4, p. 110, proof]: the
slices of a point over `Ω` all contain `0`. -/
theorem IsX0NormalNhd.iUnion {ι : Type*} [Nonempty ι] {Ω : Set (EuclideanPoint n)}
    {U : ι → Set (ℝ × EuclideanPoint n)} (h : ∀ i, IsX0NormalNhd Ω (U i)) :
    IsX0NormalNhd Ω (⋃ i, U i) := by
  simp only [isX0NormalNhd_iff] at h ⊢
  refine ⟨isOpen_iUnion fun i => (h i).1, fun x hx => mem_iUnion.2
    ⟨Classical.arbitrary ι, (h _).2.1 x hx⟩, fun p hp => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hp
  have hx := ((h j).2.2 p hj).1
  refine ⟨hx, ?_⟩
  have he : {s : ℝ | (s, p.2) ∈ ⋃ i, U i} = ⋃ i, {s : ℝ | (s, p.2) ∈ U i} := by
    ext s
    simp
  rw [he]
  refine isPreconnected_iUnion ⟨0, mem_iInter.2 fun i => (h i).2.1 _ hx⟩ fun i => ?_
  rcases eq_empty_or_nonempty {s : ℝ | (s, p.2) ∈ U i} with he | ⟨s, hs⟩
  · rw [he]
    exact isPreconnected_empty
  · exact ((h i).2.2 (s, p.2) hs).2

/-- **The union of two `x₀`-normal neighbourhoods is `x₀`-normal** [BDS82, 14.4, p. 110, proof]. -/
theorem IsX0NormalNhd.union {Ω : Set (EuclideanPoint n)} {U₁ U₂ : Set (ℝ × EuclideanPoint n)}
    (h₁ : IsX0NormalNhd Ω U₁) (h₂ : IsX0NormalNhd Ω U₂) : IsX0NormalNhd Ω (U₁ ∪ U₂) := by
  rw [union_eq_iUnion]
  exact IsX0NormalNhd.iUnion fun b => by cases b <;> assumption

/-- **Every open neighbourhood of `{0} × Ω` contains an `x₀`-normal one**, `Ω` open: the union
of the cubes `‖(x₀, x − y)‖ < r_y`, `y ∈ Ω`, inside it whose bases lie in `Ω`. -/
theorem exists_isX0NormalNhd_subset {Ω : Set (EuclideanPoint n)} {U : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (h0 : ∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) :
    ∃ V ⊆ U, IsX0NormalNhd Ω V := by
  have hr : ∀ x ∈ Ω, ∃ r > 0, Metric.ball ((0 : ℝ), x) r ⊆ U ∧ Metric.ball x r ⊆ Ω := by
    intro x hx
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.isOpen_iff.1 hU _ (h0 x hx)
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.isOpen_iff.1 hΩ x hx
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, (Metric.ball_subset_ball (min_le_left _ _)).trans h₁,
      (Metric.ball_subset_ball (min_le_right _ _)).trans h₂⟩
  choose! r hr hrU hrΩ using hr
  have hdist : ∀ (s t : ℝ) (z y : EuclideanPoint n), |t| ≤ |s| →
      dist ((t, z) : ℝ × EuclideanPoint n) (0, y) ≤
        dist ((s, z) : ℝ × EuclideanPoint n) (0, y) := fun s t z y hts => by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le_max hts le_rfl
  refine ⟨⋃ x ∈ Ω, Metric.ball ((0 : ℝ), x) (r x), iUnion₂_subset fun x hx => hrU x hx, ?_⟩
  refine isX0NormalNhd_iff.2 ⟨isOpen_biUnion fun _ _ => Metric.isOpen_ball,
    fun x hx => mem_biUnion hx (Metric.mem_ball_self (hr x hx)), fun p hp => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    refine hrΩ x hx (lt_of_le_of_lt ?_ (Metric.mem_ball.1 hpx))
    rw [Prod.dist_eq]
    exact le_max_right _ _
  · refine isPreconnected_of_abs_le fun s hs t hts => ?_
    obtain ⟨y, hy, hsy⟩ := mem_iUnion₂.1 hs
    exact mem_biUnion hy (lt_of_le_of_lt (hdist s t p.2 y hts) (Metric.mem_ball.1 hsy))

/-- **The CK extension of 14.4 on an `x₀`-normal neighbourhood** [BDS82, 14.4, p. 110], `n ≥ 1`:
if `f` is given near every point of an open `Ω ⊆ ℝⁿ` by a convergent multiple power series, then
some `F`, monogenic on an `x₀`-normal open neighbourhood `U` of `Ω`, is `f` on `{0} × Ω`. -/
theorem exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq (hn : n ≠ 0)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x := by
  obtain ⟨U, hU, h0, F, hF, hFf⟩ :=
    exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hn hf
  obtain ⟨V, hVU, hV⟩ := exists_isX0NormalNhd_subset hΩ hU h0
  exact ⟨V, hV, F, fun p hp => hF p (hVU hp), hFf⟩

/-- **The CK extension is unique on an `x₀`-normal neighbourhood** [BDS82, 14.4, p. 110],
`n ≥ 1`: two functions monogenic on an `x₀`-normal neighbourhood `U` of `Ω` that agree on
`{0} × Ω` agree on `U`. Each `(x₀, x) ∈ U` is joined to `(0, x)` by its vertical slice, so its
connected component in `U` meets `x₀ = 0`, and unique continuation applies there. -/
theorem IsX0NormalNhd.eqOn_of_smoothCKMonogenicOnNhd (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsX0NormalNhd Ω U)
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (h₁ : SmoothCKMonogenicOnNhd F₁ U) (h₂ : SmoothCKMonogenicOnNhd F₂ U)
    (h : ∀ x ∈ Ω, F₁ (0, x) = F₂ (0, x)) : Set.EqOn F₁ F₂ U := by
  obtain ⟨hUo, h0, hsl⟩ := isX0NormalNhd_iff.1 hU
  intro p hp
  have hWo : IsOpen (connectedComponentIn U p) := hUo.connectedComponentIn
  have hWU : connectedComponentIn U p ⊆ U := connectedComponentIn_subset U p
  have hseg : (fun s : ℝ => (s, p.2)) '' {s | (s, p.2) ∈ U} ⊆ connectedComponentIn U p := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨p.1, hp, rfl⟩ ?_
    · exact (hsl p hp).2.image _ (by fun_prop : Continuous fun s : ℝ => (s, p.2)).continuousOn
    · rintro _ ⟨s, hs, rfl⟩
      exact hs
  have hp0 : ((0 : ℝ), p.2) ∈ connectedComponentIn U p := hseg ⟨0, h0 _ (hsl p hp).1, rfl⟩
  refine CliffordAnalysis.eqOn_of_smoothCKMonogenicOnNhd hn hWo isPreconnected_connectedComponentIn
    (fun q hq => h₁ q (hWU hq)) (fun q hq => h₂ q (hWU hq)) hWo subset_rfl hp0 rfl
    (fun q hq hq0 => ?_) (mem_connectedComponentIn hp)
  obtain ⟨t, x⟩ := q
  simp only at hq0
  subst hq0
  exact h x (hsl _ (hWU hq)).1

end CliffordAnalysis

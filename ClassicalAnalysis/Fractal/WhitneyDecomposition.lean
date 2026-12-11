/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fractal.BoxDimension
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Whitney decomposition of a bounded domain and its `d`-sums

The Whitney decomposition of R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper, F. Sommen,
*Hölder norm estimate for a Hilbert transform in Hermitean Clifford analysis* [ABBDeSS12], §2.3
(after Stein and Harrison–Norton), for a bounded set `Ω ⊂ ℝᵐ`:

* the closed dyadic cubes `Q(j, l) = ∏ᵢ [lᵢ 2^{−j}, (lᵢ + 1) 2^{−j}]` (`dyadicCube`), the paper's
  mesh `𝓜_{j+1}` of side `2^{−j}` (`dyadicSide`), with diameter `|Q| = √m 2^{−j}`;
* a cube is **interior** when it and all its neighbours (the cubes `Q(j, l')`, `‖l' − l‖_∞ ≤ 1`)
  lie in `Ω` (`IsInteriorCube`), and a **Whitney cube** when it is interior and contained in no
  interior cube of a coarser level (`IsWhitneyCube`): the paper's `𝒲^{j+1}`;
* the **`d`-sum** `s(d) = ∑_{Q ∈ 𝒲} |Q|^d`, level by level (`whitneySum`);
* **Lemma 2** (`whitneySum_lt_top`): if the frontier `Γ` of `Ω` is `d`-summable, `s(d) < ∞`;
* **Lemma 3, second part** (`exists_whitneySum_le_of_isLowerADRegular`): if `Γ` is lower
  Ahlfors–David regular of dimension `m − 1` with constant `c` for a measure `μ` and `|Γ| ≤ R`,
  then `s(m − 1 + ε) ≤ C μ(Γ)/ε` for `0 < ε ≤ 1`, `C` depending only on `m`, `c` and `R`;
* `diam Ω ≤ diam Γ` (`diam_le_diam_frontier`).

## The argument

A Whitney cube of level `j + 1` lies in `Ω`, but its parent is not interior: a neighbour of the
parent leaves `Ω`, at most `4 · 2^{−j−1}` from the cube's corner in each coordinate, so the segment
meets `Γ` within `4√m 2^{−j−1}` of the corner (`exists_frontier_near_of_isWhitneyCube`; at level
`0` the bound is `diam Ω + 1`). Covering `Γ` by `N_Γ(2^{−j})` balls of radius `2^{−j}`, the corners
of the level-`j` Whitney cubes lie in `N_Γ(2^{−j})` boxes of at most `K^m` lattice points
(`encard_le_coverNumber_mul`). Since `N_Γ` is antitone, `N_Γ(2^{−j}) 2^{−jd}` is at most a constant
times `∫_{2^{−j−1}}^{2^{−j}} N_Γ(τ) τ^{d−1} dτ`, and these intervals are disjoint in `(0, 1]`. Under
lower Ahlfors–David regularity `N_Γ(2^{−j}) ≤ 2^{m−1} μ(Γ) 2^{j(m−1)}/c` instead, the levels
with Whitney cubes have `2^{−j} ≤ diam Ω ≤ diam Γ`, and `∑ⱼ 2^{−jε} ≤ 4/ε`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace ClassicalAnalysis

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## Dyadic cubes -/

/-- The side `2^{−j}` of the dyadic cubes of level `j` (the paper's `𝓜_{j+1}`). -/
def dyadicSide (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

private theorem dyadicSide_pos (j : ℕ) : 0 < dyadicSide j := by unfold dyadicSide; positivity

private theorem dyadicSide_le_one (j : ℕ) : dyadicSide j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem dyadicSide_succ (j : ℕ) : dyadicSide (j + 1) = dyadicSide j / 2 := by
  simp [dyadicSide, pow_succ, div_eq_mul_inv]

private theorem dyadicSide_anti {i j : ℕ} (h : i ≤ j) : dyadicSide j ≤ dyadicSide i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- The closed dyadic cube `Q(j, l) = ∏ᵢ [lᵢ 2^{−j}, (lᵢ + 1) 2^{−j}]`. -/
def dyadicCube (j : ℕ) (l : Fin m → ℤ) : Set 𝔼 :=
  {x | ∀ i, (l i : ℝ) * dyadicSide j ≤ x i ∧ x i ≤ ((l i : ℝ) + 1) * dyadicSide j}

/-- The corner `l 2^{−j}` of `Q(j, l)`. -/
def dyadicCorner (j : ℕ) (l : Fin m → ℤ) : 𝔼 := WithLp.toLp 2 fun i => (l i : ℝ) * dyadicSide j

@[simp] theorem dyadicCorner_apply (j : ℕ) (l : Fin m → ℤ) (i : Fin m) :
    dyadicCorner j l i = (l i : ℝ) * dyadicSide j := rfl

private theorem dyadicCorner_mem (j : ℕ) (l : Fin m → ℤ) : dyadicCorner j l ∈ dyadicCube j l :=
  fun i => ⟨by simp, by simp; nlinarith [dyadicSide_pos j]⟩

/-- A cube lies in its parent `Q(j, ⌊l/2⌋)`. -/
private theorem dyadicCube_subset_parent (j : ℕ) (l : Fin m → ℤ) :
    dyadicCube (j + 1) l ⊆ dyadicCube j fun i => l i / 2 := by
  intro x hx i
  obtain ⟨h₁, h₂⟩ := hx i
  rw [dyadicSide_succ] at h₁ h₂
  have hs := dyadicSide_pos j
  have a : 2 * (l i / 2) ≤ l i := by omega
  have b : l i + 1 ≤ 2 * (l i / 2 + 1) := by omega
  have a' : (2 : ℝ) * ((l i / 2 : ℤ) : ℝ) ≤ l i := by exact_mod_cast a
  have b' : (l i : ℝ) + 1 ≤ 2 * (((l i / 2 : ℤ) : ℝ) + 1) := by exact_mod_cast b
  constructor <;> nlinarith

/-- **Interior cubes**: `Q(j, l)` and all its neighbours `Q(j, l')`, `|l'ᵢ − lᵢ| ≤ 1`, lie in `Ω`
(the condition "all neighbour cubes of `Q` belong to `Ω`" of [ABBDeSS12, §2.3], `Q` counted among
its neighbours). -/
def IsInteriorCube (Ω : Set 𝔼) (j : ℕ) (l : Fin m → ℤ) : Prop :=
  ∀ l' : Fin m → ℤ, (∀ i, |l' i - l i| ≤ 1) → dyadicCube j l' ⊆ Ω

/-- **Whitney cubes** ([ABBDeSS12, §2.3], `𝒲^{j+1}`): interior cubes of level `j` contained in no
interior cube of a coarser level. -/
def IsWhitneyCube (Ω : Set 𝔼) (j : ℕ) (l : Fin m → ℤ) : Prop :=
  IsInteriorCube Ω j l ∧
    ∀ j' < j, ∀ l' : Fin m → ℤ, dyadicCube j l ⊆ dyadicCube j' l' → ¬ IsInteriorCube Ω j' l'

/-- The indices of the Whitney cubes of level `j`. -/
def whitneyLevel (Ω : Set 𝔼) (j : ℕ) : Set (Fin m → ℤ) := {l | IsWhitneyCube Ω j l}

/-- **The `d`-sum of the Whitney decomposition** `s(d) = ∑_{Q ∈ 𝒲} |Q|^d` ([ABBDeSS12, Lemma 2]),
level by level: `∑ⱼ #𝒲ⱼ (√m 2^{−j})^d`. -/
def whitneySum (Ω : Set 𝔼) (d : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ((whitneyLevel Ω j).encard : ℝ≥0∞) * ENNReal.ofReal ((√(m : ℝ) * dyadicSide j) ^ d)

theorem IsWhitneyCube.subset {Ω : Set 𝔼} {j : ℕ} {l : Fin m → ℤ} (h : IsWhitneyCube Ω j l) :
    dyadicCube j l ⊆ Ω :=
  h.1 l fun i => by simp

/-! ## Euclidean coordinates -/

private theorem norm_le_of_forall_abs_le {x : 𝔼} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x i| ≤ a) :
    ‖x‖ ≤ √(m : ℝ) * a := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq ha, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin m, a ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = (m : ℝ) * a ^ 2 := by simp

/-! ## Whitney cubes lie near the frontier -/

/-- A point of `Ω` with a point of `Ωᶜ` within `r` has a frontier point within `r`. -/
private theorem exists_frontier_of_not_mem {Ω : Set 𝔼} {x y : 𝔼} (hx : x ∈ Ω) (hy : y ∉ Ω) :
    ∃ z ∈ frontier Ω, dist x z ≤ dist x y := by
  obtain ⟨z, hz, hd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx (fun h => hy (h ▸ mem_univ y))
  exact ⟨z, hz, hd ▸ infDist_le_dist_of_mem hy⟩

/-- **Whitney cubes lie near `Γ`**: for `Ω` bounded, a Whitney cube `Q(j, l)` has a point `z` of
`frontier Ω` with `|lᵢ 2^{−j} − zᵢ| ≤ (diam Ω + 1 + 4√m) 2^{−j}` for all `i`. -/
theorem exists_frontier_near_of_isWhitneyCube (hm : 0 < m) {Ω : Set 𝔼}
    (hΩ : Bornology.IsBounded Ω) {j : ℕ} {l : Fin m → ℤ} (hW : IsWhitneyCube Ω j l) :
    ∃ z ∈ frontier Ω, ∀ i,
      |dyadicCorner j l i - z i| ≤ (diam Ω + 1 + 4 * √(m : ℝ)) * dyadicSide j := by
  have hx : dyadicCorner j l ∈ Ω := hW.subset (dyadicCorner_mem j l)
  have hD := diam_nonneg (s := Ω)
  have hsq := Real.sqrt_nonneg (m : ℝ)
  suffices h : ∃ y ∉ Ω, dist (dyadicCorner j l) y ≤ (diam Ω + 1 + 4 * √(m : ℝ)) * dyadicSide j by
    obtain ⟨y, hy, hxy⟩ := h
    obtain ⟨z, hz, hxz⟩ := exists_frontier_of_not_mem hx hy
    refine ⟨z, hz, fun i => ?_⟩
    have : |(dyadicCorner j l - z) i| ≤ ‖dyadicCorner j l - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (dyadicCorner j l - z) i
    rw [← dist_eq_norm] at this
    simpa using this.trans (hxz.trans hxy)
  rcases j with _ | j
  · -- level `0`: a point at distance `diam Ω + 1`
    set e : 𝔼 := EuclideanSpace.single ⟨0, hm⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    refine ⟨dyadicCorner 0 l + (diam Ω + 1) • e, fun hy => ?_, ?_⟩
    · have := dist_le_diam_of_mem hΩ hx hy
      rw [dist_self_add_right, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
      linarith
    · rw [dist_self_add_right, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by linarith)]
      simp only [dyadicSide, pow_zero, mul_one]
      linarith
  · -- level `j + 1`: a neighbour of the parent leaves `Ω`
    have hp : ¬ IsInteriorCube Ω j fun i => l i / 2 :=
      hW.2 j (Nat.lt_succ_self j) _ (dyadicCube_subset_parent j l)
    simp only [IsInteriorCube, not_forall, Set.not_subset] at hp
    obtain ⟨l'', hl'', y, hy, hyΩ⟩ := hp
    refine ⟨y, hyΩ, ?_⟩
    have hs := dyadicSide_pos (j + 1)
    have hcoord : ∀ i, |dyadicCorner (j + 1) l i - y i| ≤ 4 * dyadicSide (j + 1) := by
      intro i
      obtain ⟨h₁, h₂⟩ := hy i
      have hb := abs_le.1 (hl'' i)
      have a : l i - 3 ≤ 2 * l'' i := by omega
      have b : 2 * l'' i + 2 ≤ l i + 4 := by omega
      have a' : (l i : ℝ) - 3 ≤ 2 * (l'' i : ℝ) := by exact_mod_cast a
      have b' : 2 * (l'' i : ℝ) + 2 ≤ l i + 4 := by exact_mod_cast b
      rw [dyadicCorner_apply, abs_le]
      rw [show dyadicSide j = 2 * dyadicSide (j + 1) by rw [dyadicSide_succ]; ring] at h₁ h₂
      constructor <;> nlinarith
    rw [dist_eq_norm]
    refine (norm_le_of_forall_abs_le (a := 4 * dyadicSide (j + 1)) (by positivity)
      fun i => ?_).trans ?_
    · simpa using hcoord i
    · nlinarith

/-! ## Counting Whitney cubes -/

/-- The external covering number is attained by a cover. -/
private theorem exists_isCover_encard_eq {X : Type*} [PseudoMetricSpace X] (ε : ℝ≥0) (A : Set X) :
    ∃ C : Set X, IsCover ε A C ∧ C.encard = externalCoveringNumber ε A := by
  have : Nonempty {C : Set X // IsCover ε A C} :=
    ⟨⟨A, fun x hx => ⟨x, hx, by simp⟩⟩⟩
  obtain ⟨C, hC⟩ := ENat.exists_eq_iInf fun C : {C : Set X // IsCover ε A C} => (C : Set X).encard
  refine ⟨C, C.2, ?_⟩
  rw [hC, externalCoveringNumber, iInf_subtype]

/-- **Counting lattice points near a set**: if every `l ∈ S` has a point `z ∈ Γ` with
`|lᵢ s − zᵢ| ≤ ρ s`, then `#S ≤ N_Γ(s) (⌊2ρ⌋ + 3)^m`. -/
theorem encard_le_coverNumber_mul {Γ : Set 𝔼} {s ρ : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ)
    {S : Set (Fin m → ℤ)} (hS : ∀ l ∈ S, ∃ z ∈ Γ, ∀ i, |(l i : ℝ) * s - z i| ≤ ρ * s) :
    (S.encard : ℝ≥0∞) ≤ coverNumber Γ s * ((⌊2 * ρ⌋₊ + 3 : ℕ) : ℝ≥0∞) ^ m := by
  obtain ⟨C, hC, hCe⟩ := exists_isCover_encard_eq s.toNNReal Γ
  rw [coverNumber, ← hCe]
  rcases C.finite_or_infinite with hCf | hCi
  swap
  · rw [hCi.encard_eq, ENat.toENNReal_top, ENNReal.top_mul (by positivity)]; exact le_top
  -- the box of lattice points near a centre
  let box : 𝔼 → Finset (Fin m → ℤ) := fun c =>
    Fintype.piFinset fun i => Finset.Icc ⌈c i / s - ρ - 1⌉ ⌊c i / s + ρ + 1⌋
  have hsub : S ⊆ ↑(hCf.toFinset.biUnion box) := by
    intro l hl
    obtain ⟨z, hz, hzl⟩ := hS l hl
    obtain ⟨c, hc, hzc⟩ := hC hz
    have hzc' : dist z c ≤ s := by
      have hzc : edist z c ≤ s.toNNReal := hzc
      rw [edist_dist] at hzc
      exact (ENNReal.ofReal_le_ofReal_iff hs.le).1 (by simpa [ENNReal.ofReal] using hzc)
    simp only [Finset.coe_biUnion, Set.Finite.coe_toFinset, mem_iUnion, Finset.mem_coe, box,
      Fintype.mem_piFinset, Finset.mem_Icc, exists_prop]
    refine ⟨c, hc, fun i => ?_⟩
    have h1 := abs_le.1 (hzl i)
    have h2 : |z i - c i| ≤ s := by
      have : |(z - c) i| ≤ ‖z - c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - c) i
      rw [← dist_eq_norm] at this
      simpa using this.trans hzc'
    have h2' := abs_le.1 h2
    constructor
    · rw [Int.ceil_le, sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ hs]; nlinarith
    · rw [Int.le_floor, ← sub_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hs]; nlinarith
  have hbox : ∀ c, (box c).card ≤ (⌊2 * ρ⌋₊ + 3) ^ m := by
    intro c
    simp only [box, Fintype.card_piFinset, Int.card_Icc]
    calc ∏ i, (⌊c i / s + ρ + 1⌋ + 1 - ⌈c i / s - ρ - 1⌉).toNat
        ≤ ∏ _i : Fin m, (⌊2 * ρ⌋₊ + 3) := Finset.prod_le_prod fun i _ => by
          have h1 : (⌊c i / s + ρ + 1⌋ : ℝ) - ⌈c i / s - ρ - 1⌉ ≤ 2 * ρ + 2 := by
            linarith [Int.floor_le (c i / s + ρ + 1), Int.le_ceil (c i / s - ρ - 1)]
          have h2 : ⌊c i / s + ρ + 1⌋ - ⌈c i / s - ρ - 1⌉ ≤ (⌊2 * ρ⌋₊ : ℤ) + 2 := by
            have h3 : ((⌊c i / s + ρ + 1⌋ - ⌈c i / s - ρ - 1⌉ - 2 : ℤ) : ℝ) ≤ 2 * ρ := by
              push_cast; linarith
            have h5 : ⌊c i / s + ρ + 1⌋ - ⌈c i / s - ρ - 1⌉ - 2 ≤ ⌊2 * ρ⌋ := Int.le_floor.2 h3
            have h6 : ((⌊2 * ρ⌋₊ : ℕ) : ℤ) = ⌊2 * ρ⌋ := Int.natCast_floor_eq_floor (by linarith)
            omega
          omega
      _ = (⌊2 * ρ⌋₊ + 3) ^ m := by simp
  calc (S.encard : ℝ≥0∞) ≤ ((hCf.toFinset.biUnion box).card : ℝ≥0∞) := by
        have := Set.encard_le_encard hsub
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
    _ ≤ ((hCf.toFinset.card * (⌊2 * ρ⌋₊ + 3) ^ m : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _
          fun c _ => hbox c) |>.trans_eq (by rw [smul_eq_mul])
    _ = ((C.encard : ℕ∞) : ℝ≥0∞) * ((⌊2 * ρ⌋₊ + 3 : ℕ) : ℝ≥0∞) ^ m := by
        rw [hCf.encard_eq_coe_toFinset_card]; push_cast; rfl

/-- **The count of Whitney cubes of one level**: `#𝒲ⱼ ≤ N_Γ(2^{−j}) K^m`,
`K = ⌊2(diam Ω + 1 + 4√m)⌋ + 3`. -/
theorem encard_whitneyLevel_le (hm : 0 < m) {Ω : Set 𝔼} (hΩ : Bornology.IsBounded Ω) (j : ℕ) :
    ((whitneyLevel Ω j).encard : ℝ≥0∞) ≤ coverNumber (frontier Ω) (dyadicSide j) *
      ((⌊2 * (diam Ω + 1 + 4 * √(m : ℝ))⌋₊ + 3 : ℕ) : ℝ≥0∞) ^ m :=
  encard_le_coverNumber_mul (dyadicSide_pos j) (by positivity) fun l hl => by
    obtain ⟨z, hz, h⟩ := exists_frontier_near_of_isWhitneyCube hm hΩ hl
    exact ⟨z, hz, fun i => by simpa using h i⟩

/-- A level with a Whitney cube has `2^{−j} ≤ diam Ω`. -/
private theorem dyadicSide_le_diam (hm : 0 < m) {Ω : Set 𝔼} (hΩ : Bornology.IsBounded Ω) {j : ℕ}
    {l : Fin m → ℤ} (hW : IsWhitneyCube Ω j l) : dyadicSide j ≤ diam Ω := by
  set e : 𝔼 := EuclideanSpace.single ⟨0, hm⟩ 1
  have hx := dyadicCorner_mem j l
  have hy : dyadicCorner j l + dyadicSide j • e ∈ dyadicCube j l := by
    intro i
    by_cases hi : i = ⟨0, hm⟩
    · subst hi; simp [e]; constructor <;> nlinarith [dyadicSide_pos j]
    · simp [e, hi]; nlinarith [dyadicSide_pos j]
  have := dist_le_diam_of_mem hΩ (hW.subset hx) (hW.subset hy)
  rwa [dist_self_add_right, norm_smul, show ‖e‖ = 1 by simp [e], mul_one, Real.norm_eq_abs,
    abs_of_pos (dyadicSide_pos j)] at this

/-! ## The diameter of a bounded set and of its frontier -/

/-- On a ray from a point of a bounded `Ω` there is a point of `frontier Ω`. -/
private theorem exists_frontier_on_ray {Ω : Set 𝔼} (hΩ : Bornology.IsBounded Ω) {x u : 𝔼} (hx : x ∈ Ω)
    (hu : u ≠ 0) : ∃ t : ℝ, 0 ≤ t ∧ x + t • u ∈ frontier Ω := by
  obtain ⟨R, hR⟩ := hΩ.closure.subset_closedBall (0 : 𝔼)
  set S := {t : ℝ | 0 ≤ t ∧ x + t • u ∈ closure Ω}
  have hcont : Continuous fun t : ℝ => x + t • u := by fun_prop
  have hS0 : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using subset_closure hx⟩
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hbdd : BddAbove S := by
    refine ⟨(R + ‖x‖) / ‖u‖, fun t ht => ?_⟩
    have h1 := mem_closedBall_zero_iff.1 (hR ht.2)
    have h2 : t * ‖u‖ ≤ R + ‖x‖ := by
      have := norm_sub_le (x + t • u) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
      linarith
    rwa [le_div_iff₀ hnu]
  have hclosed : IsClosed S := (isClosed_Ici).inter (isClosed_closure.preimage hcont)
  have hmem := hclosed.csSup_mem ⟨0, hS0⟩ hbdd
  refine ⟨sSup S, hmem.1, hmem.2, fun hint => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
  have ht : sSup S + δ / (2 * ‖u‖) ∈ S := by
    refine ⟨by have := hmem.1; positivity, subset_closure (interior_subset (hball ?_))⟩
    rw [mem_ball, dist_eq_norm, add_smul, ← add_assoc, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
    linarith
  have := le_csSup hbdd ht
  have : 0 < δ / (2 * ‖u‖) := by positivity
  linarith

/-- **`diam Ω ≤ diam Γ`** for a bounded `Ω` with frontier `Γ`. -/
theorem diam_le_diam_frontier {Ω : Set 𝔼} (hΩ : Bornology.IsBounded Ω) :
    diam Ω ≤ diam (frontier Ω) := by
  have hΓ : Bornology.IsBounded (frontier Ω) := hΩ.closure.subset frontier_subset_closure
  refine diam_le_of_forall_dist_le diam_nonneg fun x hx y hy => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simpa using diam_nonneg
  set u : 𝔼 := x - y
  have hu : u ≠ 0 := sub_ne_zero.2 hxy
  obtain ⟨t₁, ht₁, hz₁⟩ := exists_frontier_on_ray hΩ hx hu
  obtain ⟨t₂, ht₂, hz₂⟩ := exists_frontier_on_ray hΩ hy (neg_ne_zero.2 hu)
  have := dist_le_diam_of_mem hΓ hz₁ hz₂
  refine le_trans ?_ this
  rw [dist_eq_norm, dist_eq_norm, show x + t₁ • u - (y + t₂ • -u) = (1 + t₁ + t₂) • u by
    simp only [u, smul_neg]; module, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg u]

/-! ## The Whitney cubes cover `Ω` -/

private theorem dyadicCube_floor_mem (j : ℕ) (y : 𝔼) :
    y ∈ dyadicCube j (fun i => ⌊y i / dyadicSide j⌋) := by
  intro i
  have hs := dyadicSide_pos j
  constructor
  · rw [← le_div_iff₀ hs]; exact Int.floor_le _
  · rw [← div_le_iff₀ hs]; exact (Int.lt_floor_add_one _).le

/-- The points of a neighbour of a cube containing `y` are within `2√m 2^{−j}` of `y`. -/
private theorem dist_le_of_mem_neighbour {j : ℕ} {l l' : Fin m → ℤ} {y w : 𝔼} (hy : y ∈ dyadicCube j l)
    (hl : ∀ i, |l' i - l i| ≤ 1) (hw : w ∈ dyadicCube j l') :
    dist w y ≤ √(m : ℝ) * (2 * dyadicSide j) := by
  have hs := dyadicSide_pos j
  rw [dist_eq_norm]
  refine norm_le_of_forall_abs_le (by positivity) fun i => ?_
  obtain ⟨a₁, a₂⟩ := hy i
  obtain ⟨b₁, b₂⟩ := hw i
  have h := abs_le.1 (hl i)
  have c₁ : (l i : ℝ) - 1 ≤ l' i := by exact_mod_cast (by linarith : l i - 1 ≤ l' i)
  have c₂ : (l' i : ℝ) ≤ l i + 1 := by exact_mod_cast (by linarith : l' i ≤ l i + 1)
  simp only [PiLp.sub_apply, abs_le]
  constructor <;> nlinarith

/-- **The Whitney cubes cover `Ω`** ([ABBDeSS12, §2.3]: `Ω = ⋃_{Q ∈ 𝒲} Q`), for `Ω` open. -/
theorem exists_isWhitneyCube_mem {Ω : Set 𝔼} (hΩ : IsOpen Ω) {y : 𝔼} (hy : y ∈ Ω) :
    ∃ j l, IsWhitneyCube Ω j l ∧ y ∈ dyadicCube j l := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ y hy
  have hex : ∃ j, ∃ l, IsInteriorCube Ω j l ∧ y ∈ dyadicCube j l := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * √(m : ℝ) + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨j, _, fun l' hl' w hw => hball ?_, dyadicCube_floor_mem j y⟩
    rw [mem_ball]
    refine (dist_le_of_mem_neighbour (dyadicCube_floor_mem j y) hl' hw).trans_lt ?_
    have hj' : dyadicSide j * (2 * √(m : ℝ) + 1) < δ := by
      rw [dyadicSide]; rwa [lt_div_iff₀ (by positivity)] at hj
    nlinarith [dyadicSide_pos j, Real.sqrt_nonneg (m : ℝ)]
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).choose, ⟨(Nat.find_spec hex).choose_spec.1,
    fun j' hj' l' hsub hint => ?_⟩, (Nat.find_spec hex).choose_spec.2⟩
  exact Nat.find_min hex hj' ⟨l', hint, hsub (Nat.find_spec hex).choose_spec.2⟩

/-- **A Whitney cube keeps its side away from `Γ`**: for `Ω` open and `y` in a Whitney cube of
level `j`, every point of `frontier Ω` is at distance at least `2^{−j}` from `y`. -/
theorem dyadicSide_le_dist_frontier {Ω : Set 𝔼} {j : ℕ} {l : Fin m → ℤ}
    (hW : IsWhitneyCube Ω j l) {y : 𝔼} (hy : y ∈ dyadicCube j l) {z : 𝔼}
    (hz : z ∈ frontier Ω) : dyadicSide j ≤ dist y z := by
  by_contra! hlt
  have hs := dyadicSide_pos j
  -- the open box of half-side `2^{−j}` about `y` lies in `Ω`
  set U : Set 𝔼 := {w | ∀ i, |w i - y i| < dyadicSide j}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (by fun_prop) continuous_const
  have hUΩ : U ⊆ Ω := by
    intro w hw
    refine hW.1 (fun i => ⌊w i / dyadicSide j⌋) (fun i => ?_) (dyadicCube_floor_mem j w)
    obtain ⟨a₁, a₂⟩ := hy i
    have h := abs_lt.1 (hw i)
    have f₁ := Int.floor_le (w i / dyadicSide j)
    have f₂ := Int.lt_floor_add_one (w i / dyadicSide j)
    rw [le_div_iff₀ hs] at f₁
    rw [div_lt_iff₀ hs] at f₂
    have g₁ : (l i : ℝ) - 1 < ⌊w i / dyadicSide j⌋ + 1 := by nlinarith
    have g₂ : (⌊w i / dyadicSide j⌋ : ℝ) < l i + 2 := by nlinarith
    have g₁' : l i - 1 < ⌊w i / dyadicSide j⌋ + 1 := by exact_mod_cast g₁
    have g₂' : ⌊w i / dyadicSide j⌋ < l i + 2 := by exact_mod_cast g₂
    rw [abs_le]; constructor <;> omega
  have hzU : z ∈ U := fun i => by
    have : |(z - y) i| ≤ ‖z - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - y) i
    rw [← dist_eq_norm, dist_comm] at this
    simpa using this.trans_lt hlt
  exact (disjoint_left.1 disjoint_interior_frontier) (interior_maximal hUΩ hU hzU) hz

private theorem isClosed_dyadicCube (j : ℕ) (l : Fin m → ℤ) : IsClosed (dyadicCube j l) := by
  have hc : ∀ i, Continuous fun x : 𝔼 => x i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  simp only [dyadicCube, ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (hc i)).inter
    (isClosed_le (hc i) continuous_const)

/-- `vol Q(j, l) = 2^{−jm}`. -/
theorem volume_dyadicCube (j : ℕ) (l : Fin m → ℤ) :
    volume (dyadicCube j l) = ENNReal.ofReal (dyadicSide j ^ m) := by
  have hs := dyadicSide_pos j
  have he : dyadicCube j l = (WithLp.ofLp (p := 2) (V := Fin m → ℝ)) ⁻¹'
      Icc (fun i => (l i : ℝ) * dyadicSide j) (fun i => ((l i : ℝ) + 1) * dyadicSide j) := by
    ext x; simp [dyadicCube, Pi.le_def, forall_and]
  rw [he, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp only [show ∀ i : Fin m, ((l i : ℝ) + 1) * dyadicSide j - (l i : ℝ) * dyadicSide j =
    dyadicSide j from fun i => by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hs.le]

/-- **The integral estimate behind [ABBDeSS12, proof of Theorem 2]**: for `Ω` open, bounded and
nonempty and `f ≤ B dist(·, Γ)^e` on `Ω`, `e ≤ 0`,
`∫_Ω f ≤ B (√m)^{−(m+e)} ∑_{Q ∈ 𝒲} |Q|^{m+e} = B (√m)^{−(m+e)} s(m + e)`. -/
theorem lintegral_le_whitneySum (hm : 0 < m) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {f : 𝔼 → ℝ≥0∞} {B e : ℝ} (hB : 0 ≤ B)
    (he : e ≤ 0) (hf : ∀ y ∈ Ω, f y ≤ ENNReal.ofReal (B * infDist y (frontier Ω) ^ e)) :
    ∫⁻ y in Ω, f y ≤ ENNReal.ofReal (B * √(m : ℝ) ^ (-((m : ℝ) + e))) * whitneySum Ω ((m : ℝ) + e) := by
  have : Nontrivial 𝔼 := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    infer_instance
  have hΓne : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, fun h => NormedSpace.unbounded_univ ℝ 𝔼 (h ▸ hΩb)⟩
  set W : Set (ℕ × (Fin m → ℤ)) := {p | IsWhitneyCube Ω p.1 p.2}
  set g : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (B * dyadicSide j ^ ((m : ℝ) + e))
  have hcube : ∀ p : W, ∫⁻ y in dyadicCube p.1.1 p.1.2, f y ≤ g p.1.1 := by
    rintro ⟨⟨j, l⟩, hW⟩
    have hs := dyadicSide_pos j
    calc ∫⁻ y in dyadicCube j l, f y
        ≤ ∫⁻ _ in dyadicCube j l, ENNReal.ofReal (B * dyadicSide j ^ e) := by
          refine setLIntegral_mono' (isClosed_dyadicCube j l).measurableSet fun y hy => ?_
          refine (hf y (hW.subset hy)).trans (ENNReal.ofReal_le_ofReal ?_)
          have hd : dyadicSide j ≤ infDist y (frontier Ω) :=
            (le_infDist hΓne).2 fun z hz => dyadicSide_le_dist_frontier hW hy hz
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hd he) hB
      _ = g j := by
          rw [setLIntegral_const, volume_dyadicCube, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hs, add_comm]
  calc ∫⁻ y in Ω, f y ≤ ∫⁻ y in ⋃ p : W, dyadicCube p.1.1 p.1.2, f y := by
        refine lintegral_mono_set fun y hy => ?_
        obtain ⟨j, l, hW, hyQ⟩ := exists_isWhitneyCube_mem hΩ hy
        exact mem_iUnion.2 ⟨⟨(j, l), hW⟩, hyQ⟩
    _ ≤ ∑' p : W, ∫⁻ y in dyadicCube p.1.1 p.1.2, f y := lintegral_iUnion_le _ _
    _ ≤ ∑' p : W, g p.1.1 := tsum_le_tsum hcube
    _ = ∑' j : ℕ, ((whitneyLevel Ω j).encard : ℝ≥0∞) * g j := by
        rw [tsum_subtype W (fun p => g p.1), tsum_prod']
        congr 1; funext j
        rw [← ENNReal.tsum_set_const, tsum_subtype (whitneyLevel Ω j) (fun _ => g j)]
        rfl
    _ = ENNReal.ofReal (B * √(m : ℝ) ^ (-((m : ℝ) + e))) * whitneySum Ω ((m : ℝ) + e) := by
        rw [whitneySum, ← ENNReal.tsum_mul_left]
        congr 1; funext j
        have hs := dyadicSide_pos j
        simp only [g]
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.mul_rpow (Real.sqrt_nonneg _) hs.le, ← mul_assoc, mul_assoc B,
          ← Real.rpow_add (by positivity)]
        simp

/-! ## Lemma 2 -/

/-- The dyadic intervals `(2^{−j−1}, 2^{−j}]` are pairwise disjoint. -/
private theorem pairwise_disjoint_dyadicIoc :
    Pairwise (Function.onFun Disjoint fun j : ℕ => Ioc (dyadicSide j / 2) (dyadicSide j)) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (Ioc (dyadicSide i / 2) (dyadicSide i))
      (Ioc (dyadicSide j / 2) (dyadicSide j)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun t h₁ h₂ => ?_
    have := dyadicSide_anti (Nat.succ_le_of_lt hij)
    rw [dyadicSide_succ] at this
    linarith [h₁.1, h₂.2]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- `∑ⱼ ∫_{2^{−j−1}}^{2^{−j}} f ≤ ∫₀¹ f`. -/
private theorem tsum_lintegral_dyadicIoc_le (f : ℝ → ℝ≥0∞) :
    ∑' j : ℕ, ∫⁻ τ in Ioc (dyadicSide j / 2) (dyadicSide j), f τ ≤ ∫⁻ τ in Ioc (0 : ℝ) 1, f τ := by
  rw [← lintegral_iUnion (fun j => measurableSet_Ioc) pairwise_disjoint_dyadicIoc]
  refine lintegral_mono_set (iUnion_subset fun j t ht => ⟨?_, ht.2.trans (dyadicSide_le_one j)⟩)
  linarith [ht.1, dyadicSide_pos j]

/-- **[ABBDeSS12, Lemma 2]** (after Harrison–Norton): for a bounded `Ω ⊂ ℝᵐ` whose frontier is
`d`-summable, the `d`-sum `s(d)` of the Whitney decomposition is finite. -/
theorem whitneySum_lt_top (hm : 0 < m) {Ω : Set 𝔼} (hΩ : Bornology.IsBounded Ω) {d : ℝ}
    (hd : IsDSummable (frontier Ω) d) : whitneySum Ω d < ∞ := by
  set K : ℝ≥0∞ := ((⌊2 * (diam Ω + 1 + 4 * √(m : ℝ))⌋₊ + 3 : ℕ) : ℝ≥0∞) ^ m
  set cd : ℝ := min 1 ((1 / 2 : ℝ) ^ (d - 1)) / 2
  have hcd : 0 < cd := div_pos (lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)) two_pos
  set F : ℝ → ℝ≥0∞ := fun τ => coverNumber (frontier Ω) τ * ENNReal.ofReal (τ ^ (d - 1))
  have hterm : ∀ j, ((whitneyLevel Ω j).encard : ℝ≥0∞) *
      ENNReal.ofReal ((√(m : ℝ) * dyadicSide j) ^ d) ≤
      K * ENNReal.ofReal ((√(m : ℝ)) ^ d / cd) * ∫⁻ τ in Ioc (dyadicSide j / 2) (dyadicSide j), F τ := by
    intro j
    have hs := dyadicSide_pos j
    have hlow := coverNumber_mul_le_lintegral (frontier Ω) d hs
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hs.le, ENNReal.ofReal_mul (by positivity)]
    calc ((whitneyLevel Ω j).encard : ℝ≥0∞) *
          (ENNReal.ofReal (√(m : ℝ) ^ d) * ENNReal.ofReal (dyadicSide j ^ d))
        ≤ coverNumber (frontier Ω) (dyadicSide j) * K *
          (ENNReal.ofReal (√(m : ℝ) ^ d) * ENNReal.ofReal (dyadicSide j ^ d)) :=
          mul_le_mul_left (encard_whitneyLevel_le hm hΩ j) _
      _ = K * ENNReal.ofReal ((√(m : ℝ)) ^ d / cd) *
          (coverNumber (frontier Ω) (dyadicSide j) * ENNReal.ofReal (cd * dyadicSide j ^ d)) := by
          rw [ENNReal.ofReal_mul hcd.le, ENNReal.ofReal_div_of_pos hcd]
          have : ENNReal.ofReal cd ≠ 0 := (ENNReal.ofReal_pos.2 hcd).ne'
          have : ENNReal.ofReal cd ≠ ∞ := ENNReal.ofReal_ne_top
          rw [ENNReal.div_eq_inv_mul]
          calc coverNumber (frontier Ω) (dyadicSide j) * K *
                (ENNReal.ofReal (√(m : ℝ) ^ d) * ENNReal.ofReal (dyadicSide j ^ d))
              = K * ((ENNReal.ofReal cd)⁻¹ * ENNReal.ofReal cd) * ENNReal.ofReal (√(m : ℝ) ^ d) *
                (coverNumber (frontier Ω) (dyadicSide j) * ENNReal.ofReal (dyadicSide j ^ d)) := by
                rw [ENNReal.inv_mul_cancel ‹_› ‹_›]; ring
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_right hlow _
  calc whitneySum Ω d ≤ ∑' j, K * ENNReal.ofReal ((√(m : ℝ)) ^ d / cd) *
        ∫⁻ τ in Ioc (dyadicSide j / 2) (dyadicSide j), F τ := tsum_le_tsum hterm
    _ = K * ENNReal.ofReal ((√(m : ℝ)) ^ d / cd) *
        ∑' j, ∫⁻ τ in Ioc (dyadicSide j / 2) (dyadicSide j), F τ := ENNReal.tsum_mul_left
    _ ≤ K * ENNReal.ofReal ((√(m : ℝ)) ^ d / cd) * ∫⁻ τ in Ioc (0 : ℝ) 1, F τ :=
        mul_le_mul_right (tsum_lintegral_dyadicIoc_le F) _
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp [K]) ENNReal.ofReal_lt_top) hd

/-! ## Lemma 3, second part -/

/-- `1/(1 − 2^{−ε}) ≤ 4/ε` for `0 < ε ≤ 1`. -/
theorem one_div_one_sub_two_rpow_neg_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 / (1 - (2 : ℝ) ^ (-ε)) ≤ 4 / ε := by
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  set x := ε * Real.log 2
  have hx : 0 < x := by positivity
  have h2 : (2 : ℝ) ^ (-ε) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; simp only [x]; ring
  have hexp : Real.exp (-x) * (1 + x) ≤ 1 := by
    have := Real.add_one_le_exp x
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x := by
          gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have hlt : Real.exp (-x) < 1 := by nlinarith [Real.exp_pos (-x)]
  rw [h2, div_le_div_iff₀ (by linarith) hε]
  have hxe : x ≤ ε * 0.6931471808 := by
    have : Real.log 2 < 0.6931471808 := hl'
    nlinarith
  nlinarith [Real.exp_pos (-x)]

/-- **[ABBDeSS12, Lemma 3], second part, for `0 < ε ≤ 1` and `|Γ| ≤ R`**: there is `C`, depending
only on `m`, `c` and `R`, such that for every bounded `Ω ⊂ ℝᵐ` whose frontier `Γ` is lower
Ahlfors–David regular of dimension `m − 1` with constant `c` for a measure `μ`, `μ(Γ) < ∞`,
`|Γ| ≤ R`: `s(m − 1 + ε) ≤ C μ(Γ)/ε`. -/
theorem exists_whitneySum_le_of_isLowerADRegular (hm : 0 < m) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure 𝔼) (Ω : Set 𝔼), Bornology.IsBounded Ω →
      IsLowerADRegular μ ((m : ℝ) - 1) c (frontier Ω) → μ (frontier Ω) ≠ ∞ →
      diam (frontier Ω) ≤ R → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        whitneySum Ω ((m : ℝ) - 1 + ε) ≤ ENNReal.ofReal (C * (μ (frontier Ω)).toReal / ε) := by
  set K : ℝ := ((⌊2 * (R + 1 + 4 * √(m : ℝ))⌋₊ + 3 : ℕ) : ℝ) ^ m
  set C : ℝ := K * (2 ^ ((m : ℝ) - 1) / c) * √(m : ℝ) ^ (m : ℝ) * 4
  have hK : 0 ≤ K := by positivity
  refine ⟨C, by positivity, fun μ Ω hΩ hAD hμ hΓR ε hε hε1 => ?_⟩
  set H := (μ (frontier Ω)).toReal
  set d : ℝ := (m : ℝ) - 1 + ε
  have hDΓ := diam_le_diam_frontier hΩ
  have hm1 : (1 : ℝ) ≤ √(m : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hm
  set B : ℝ := K * (2 ^ ((m : ℝ) - 1) * H / c) * √(m : ℝ) ^ (m : ℝ)
  have hB : 0 ≤ B := by positivity
  have hterm : ∀ j, ((whitneyLevel Ω j).encard : ℝ≥0∞) *
      ENNReal.ofReal ((√(m : ℝ) * dyadicSide j) ^ d) ≤
      ENNReal.ofReal B * ENNReal.ofReal ((2 : ℝ) ^ (-ε)) ^ j := by
    intro j
    rcases (whitneyLevel Ω j).eq_empty_or_nonempty with h0 | ⟨l, hl⟩
    · simp [h0]
    have hs := dyadicSide_pos j
    have hsD : dyadicSide j ≤ diam (frontier Ω) := (dyadicSide_le_diam hm hΩ hl).trans hDΓ
    have hN := coverNumber_le_of_isLowerADRegular isClosed_frontier.measurableSet hAD hc hμ hs
      (by linarith)
    have hcount := encard_whitneyLevel_le hm hΩ j
    have hKle : ((⌊2 * (diam Ω + 1 + 4 * √(m : ℝ))⌋₊ + 3 : ℕ) : ℝ≥0∞) ^ m ≤ ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ m)
      exact_mod_cast Nat.add_le_add_right (Nat.floor_le_floor (by linarith)) 3
    have hpow : ENNReal.ofReal ((2 : ℝ) ^ (-ε)) ^ j = ENNReal.ofReal (dyadicSide j ^ ε) := by
      have e1 : dyadicSide j = (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [dyadicSide, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
      rw [← ENNReal.ofReal_pow (by positivity), e1, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    rw [hpow]
    calc ((whitneyLevel Ω j).encard : ℝ≥0∞) * ENNReal.ofReal ((√(m : ℝ) * dyadicSide j) ^ d)
        ≤ ENNReal.ofReal (2 ^ ((m : ℝ) - 1) * H / c * dyadicSide j ^ (-((m : ℝ) - 1))) *
          ENNReal.ofReal K * ENNReal.ofReal ((√(m : ℝ) * dyadicSide j) ^ d) :=
          mul_le_mul_left (hcount.trans (mul_le_mul' hN hKle)) _
      _ = ENNReal.ofReal (2 ^ ((m : ℝ) - 1) * H / c * dyadicSide j ^ (-((m : ℝ) - 1)) * K *
          (√(m : ℝ) * dyadicSide j) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (B * dyadicSide j ^ ε) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow (by positivity) hs.le]
          have hsd : dyadicSide j ^ (-((m : ℝ) - 1)) * dyadicSide j ^ d = dyadicSide j ^ ε := by
            rw [← Real.rpow_add hs]; congr 1; ring
          have hsm : √(m : ℝ) ^ d ≤ √(m : ℝ) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
          calc 2 ^ ((m : ℝ) - 1) * H / c * dyadicSide j ^ (-((m : ℝ) - 1)) * K *
                (√(m : ℝ) ^ d * dyadicSide j ^ d)
              = K * (2 ^ ((m : ℝ) - 1) * H / c) * √(m : ℝ) ^ d *
                (dyadicSide j ^ (-((m : ℝ) - 1)) * dyadicSide j ^ d) := by ring
            _ ≤ K * (2 ^ ((m : ℝ) - 1) * H / c) * √(m : ℝ) ^ (m : ℝ) *
                (dyadicSide j ^ (-((m : ℝ) - 1)) * dyadicSide j ^ d) := by
                gcongr
            _ = B * dyadicSide j ^ ε := by rw [hsd]
      _ = ENNReal.ofReal B * ENNReal.ofReal (dyadicSide j ^ ε) :=
          ENNReal.ofReal_mul hB
  have hq : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  calc whitneySum Ω d ≤ ∑' j, ENNReal.ofReal B * ENNReal.ofReal ((2 : ℝ) ^ (-ε)) ^ j :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal B * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-ε)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (B * (1 / (1 - (2 : ℝ) ^ (-ε)))) := by
        rw [ENNReal.ofReal_mul hB, one_div, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (by positivity),
          ENNReal.ofReal_inv_of_pos (by linarith)]
    _ ≤ ENNReal.ofReal (B * (4 / ε)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (one_div_one_sub_two_rpow_neg_le hε hε1) hB)
    _ = ENNReal.ofReal (C * H / ε) := by
        congr 1; simp only [B, C]; field_simp

end ClassicalAnalysis

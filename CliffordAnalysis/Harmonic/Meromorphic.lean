/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.MittagLeffler
import CliffordAnalysis.Harmonic.MonogenicSpace

/-!
# Meromorphic functions: the set of poles and the general solution of Mittag-Leffler's problem

[BDS82, 12.3.3, Definition, p. 94]: the set `S` of poles of a meromorphic function on `Ω` has no
accumulation point in `Ω`, and the source notes that no compact subset of `Ω` then contains
infinitely many points of `S` and that `S` is at most countable. Both hold for any subset `S` of
an open `Ω` without accumulation point in `Ω`, in any topological space, resp. any second countable
one (`finite_inter_of_isCompact_of_not_accPt`, `countable_of_not_accPt`). Points `aᵢ` with
`|aᵢ| → ∞`, the poles of Mittag-Leffler's theorem [BDS82, 12.3.6] (`exists_mittagLeffler`), have no
accumulation point in `ℝⁿ` (`not_accPt_range_of_tendsto`), and their set is closed
(`isOpen_compl_range_of_tendsto`).

[BDS82, 12.3.7, Remark, p. 97]: "the most general left meromorphic function `f` in `ℝ^{m+1}` with
prescribed poles and singular parts is `f = f₁ + f₂ + h` where `h` is left entire", `f₁ + f₂` the
function constructed in 12.3.6. Here, for distinct `aᵢ` with `|aᵢ| → ∞` and functions `Gᵢ`
monogenic off `aᵢ`, with `HasSingularParts a G f` the conclusion of `exists_mittagLeffler` (`f`
monogenic off the `aᵢ`, `f − Gᵢ` monogenic near `aᵢ`):

* two functions with the same singular parts differ off the poles by an entire monogenic function
  (`HasSingularParts.exists_entire_eq_add`), the difference near `aᵢ` being extended across `aᵢ` by
  the difference of the two regular parts;
* adding an entire monogenic function keeps the singular parts (`HasSingularParts.add_entire`), and
  the property only depends on the values off the poles (`HasSingularParts.congr`);
* so for the Mittag-Leffler function `f₀`, `f` has the singular parts `Gᵢ` if and only if
  `f = f₀ + h` off the poles with `h` entire (`exists_hasSingularParts_iff`).

All functions are `C²` with `D f = 0`, the library's form of monogenicity in
`Harmonic/MittagLeffler.lean`; the singular parts `Gᵢ` are any functions monogenic off `aᵢ`, where
the source's are the finite sums `∑_{k < pᵢ} ∑ W^{(aᵢ)}_{l₁…l_k} μ^{(i)}_{l₁…l_k}`.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Metric Set Function

namespace CliffordAnalysis

/-! ## Sets without accumulation point -/

/-- **A compact set meets a set without accumulation point in finitely many points**
[BDS82, 12.3.3, p. 94]: for `S ⊆ Ω` without accumulation point in `Ω` and `K ⊆ Ω` compact,
`K ∩ S` is finite. -/
theorem finite_inter_of_isCompact_of_not_accPt {X : Type*} [TopologicalSpace X] {S Ω K : Set X}
    (hS : ∀ x ∈ Ω, ¬ AccPt x (𝓟 S)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) : (K ∩ S).Finite := by
  have hU : ∀ x ∈ K, ∃ V ∈ 𝓝 x, V ∩ {x}ᶜ ⊆ Sᶜ := fun x hx => by
    have := hS x (hKΩ hx)
    rw [AccPt, not_neBot, inf_principal_eq_bot] at this
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.1 this
  choose! V hV hVS using hU
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover V hV
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hKt hy.1)
  by_contra hyt
  have hne : y ≠ x := fun h => hyt (h ▸ hxt)
  exact hVS x (htK x hxt) ⟨hyx, hne⟩ hy.2

/-- **A set without accumulation point in an open set is at most countable** [BDS82, 12.3.3,
p. 94], in a second countable space: for `S ⊆ Ω` without accumulation point in `Ω`, `S` is
countable, its points being isolated in `S`. -/
theorem countable_of_not_accPt {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {S Ω : Set X} (hSΩ : S ⊆ Ω) (hS : ∀ x ∈ Ω, ¬ AccPt x (𝓟 S)) : S.Countable := by
  have : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    have := hS x (hSΩ hx)
    rwa [AccPt, not_neBot] at this
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

variable {n : ℕ}

theorem isOpen_euclideanNorm_sub_lt (c : EuclideanPoint n) (r : ℝ) :
    IsOpen {x : EuclideanPoint n | euclideanNorm (x - c) < r} :=
  isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

theorem mem_euclideanNorm_sub_lt_self (y : EuclideanPoint n) {r : ℝ} (hr : 0 < r) :
    y ∈ {x : EuclideanPoint n | euclideanNorm (x - y) < r} := by
  show euclideanNorm (y - y) < r
  rw [sub_self, show euclideanNorm (0 : EuclideanPoint n) = 0 by
    simp [euclideanNorm, euclideanNormSq]]
  exact hr

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔢" => euclideanSpaceEquiv n

/-- Points `aₖ` with `|aₖ| → ∞` are separated from any `y`: for a set `E` of indices containing
those with `aₖ = y`, a closed ball around `y` misses every `aₖ`, `k ∉ E`. -/
theorem exists_pos_forall_ne_of_tendsto {a : ℕ → EuclideanPoint n}
    (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop) (y : EuclideanPoint n)
    (E : Set ℕ) (hE : ∀ k ∉ E, a k ≠ y) :
    ∃ r, 0 < r ∧ ∀ k ∉ E, ∀ x, euclideanNorm (x - y) ≤ r → x ≠ a k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (eventually_ge_atTop (2 * (euclideanNorm y + 1))))
  obtain ⟨S, hSdef⟩ : ∃ S : Set 𝔼,
      S = (fun k => (𝔢).symm (a k)) '' ((Finset.range N : Set ℕ) \ E) := ⟨_, rfl⟩
  have hS : IsClosed S := by
    rw [hSdef]; exact ((Finset.range N).finite_toSet.sdiff.image _).isClosed
  have hyS : (𝔢).symm y ∉ S := by
    rw [hSdef]
    rintro ⟨k, hk, hky⟩
    exact hE k hk.2 (by simpa using congrArg 𝔢 hky)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl _ hyS
  refine ⟨min (ε / 2) 1, by positivity, fun k hk x hx hxa => ?_⟩
  by_cases hkN : k < N
  · refine hball (show dist ((𝔢).symm x) ((𝔢).symm y) < ε from ?_) ?_
    · rw [dist_eq_norm, ← map_sub, norm_euclideanSpaceEquiv_symm]
      exact hx.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    · rw [hSdef, hxa]
      exact ⟨k, ⟨Finset.mem_coe.2 (Finset.mem_range.2 hkN), hk⟩, rfl⟩
  · have h1 := hN k (not_lt.1 hkN)
    have h2 := euclideanNorm_le_sub_add x y
    have h3 : euclideanNorm (x - y) ≤ 1 := hx.trans (min_le_right _ _)
    have h4 := euclideanNorm_nonneg y
    rw [← hxa] at h1
    linarith

/-- Points `aᵢ` with `|aᵢ| → ∞` form a closed set. -/
theorem isOpen_compl_range_of_tendsto {a : ℕ → EuclideanPoint n}
    (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop) : IsOpen (range a)ᶜ := by
  refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
  obtain ⟨r, hr, hrs⟩ := exists_pos_forall_ne_of_tendsto hlim y ∅ fun k _ h => hy ⟨k, h⟩
  refine ⟨_, ?_, isOpen_euclideanNorm_sub_lt y r, mem_euclideanNorm_sub_lt_self y hr⟩
  rintro x hx ⟨k, rfl⟩
  exact hrs k (notMem_empty k) _ (le_of_lt hx) rfl

/-- **The poles of Mittag-Leffler's theorem have no accumulation point** [BDS82, 12.3.3 (i),
p. 94; 12.3.6, p. 95]: points `aᵢ` with `|aᵢ| → ∞` have no accumulation point in `ℝⁿ`. -/
theorem not_accPt_range_of_tendsto {a : ℕ → EuclideanPoint n}
    (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop) (y : EuclideanPoint n) :
    ¬ AccPt y (𝓟 (range a)) := by
  obtain ⟨r, hr, hrs⟩ := exists_pos_forall_ne_of_tendsto hlim y {k | a k = y} fun k hk => hk
  rw [AccPt, not_neBot, inf_principal_eq_bot, mem_nhdsWithin]
  refine ⟨_, isOpen_euclideanNorm_sub_lt y r, mem_euclideanNorm_sub_lt_self y hr, ?_⟩
  rintro x ⟨hx, hxy⟩ ⟨k, rfl⟩
  exact hrs k (fun hk => hxy hk) _ (le_of_lt hx) rfl

/-! ## Sums and differences of monogenic functions -/

/-- The difference of two functions `C²` with `D = 0` on an open set is `C²` with `D = 0` there. -/
theorem monogenicOn_sub {u v : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint n)} (hU : IsOpen U)
    (hu : CliffordContDiffOn 2 u U ∧ Set.EqOn (smoothDirac u) 0 U)
    (hv : CliffordContDiffOn 2 v U ∧ Set.EqOn (smoothDirac v) 0 U) :
    CliffordContDiffOn 2 (fun x => u x - v x) U ∧
      Set.EqOn (smoothDirac fun x => u x - v x) 0 U := by
  have hc : cliffordCoordinates (fun x => u x - v x) =
      cliffordCoordinates u - cliffordCoordinates v := by
    funext x; simp [cliffordCoordinates_apply]
  refine ⟨by unfold CliffordContDiffOn; rw [hc]; exact hu.1.sub hv.1, fun x hx => ?_⟩
  have hd1 : DifferentiableAt ℝ (cliffordCoordinates u) x :=
    ((show ContDiffOn ℝ 2 _ _ from hu.1).differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds hx)
  have hd2 : DifferentiableAt ℝ (cliffordCoordinates v) x :=
    ((show ContDiffOn ℝ 2 _ _ from hv.1).differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds hx)
  have hd3 : DifferentiableAt ℝ (cliffordCoordinates fun y => (-1 : ℝ) • v y) x := by
    rw [show cliffordCoordinates (fun y => (-1 : ℝ) • v y) = (-1 : ℝ) • cliffordCoordinates v by
      funext y; simp [cliffordCoordinates_apply]]
    exact hd2.const_smul _
  rw [show (fun x => u x - v x) = fun x => u x + (-1 : ℝ) • v x by
    funext y; rw [neg_one_smul, sub_eq_add_neg], smoothDirac_add_apply hd1 hd3,
    smoothDirac_const_smul_apply hd2, hu.2 hx, hv.2 hx]
  simp

/-- The sum of two functions `C²` with `D = 0` on an open set is `C²` with `D = 0` there. -/
theorem monogenicOn_add {u v : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint n)} (hU : IsOpen U)
    (hu : CliffordContDiffOn 2 u U ∧ Set.EqOn (smoothDirac u) 0 U)
    (hv : CliffordContDiffOn 2 v U ∧ Set.EqOn (smoothDirac v) 0 U) :
    CliffordContDiffOn 2 (fun x => u x + v x) U ∧
      Set.EqOn (smoothDirac fun x => u x + v x) 0 U := by
  refine ⟨by unfold CliffordContDiffOn; rw [cliffordCoordinates_add]; exact hu.1.add hv.1,
    fun x hx => ?_⟩
  have hd1 : DifferentiableAt ℝ (cliffordCoordinates u) x :=
    ((show ContDiffOn ℝ 2 _ _ from hu.1).differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds hx)
  have hd2 : DifferentiableAt ℝ (cliffordCoordinates v) x :=
    ((show ContDiffOn ℝ 2 _ _ from hv.1).differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds hx)
  rw [smoothDirac_add_apply hd1 hd2, hu.2 hx, hv.2 hx]
  simp

/-! ## Prescribed singular parts -/

/-- `f` **has the singular parts `Gᵢ` at the points `aᵢ`** [BDS82, 12.3.6, p. 95; 12.3.7, p. 97]:
`f` is `C²` with `D f = 0` off the `aᵢ`, and near each `aᵢ`, `f − Gᵢ` agrees off `aᵢ` with a
function `C²` with `D = 0` on a ball around `aᵢ` — the conclusion of `exists_mittagLeffler`. -/
def HasSingularParts (a : ℕ → EuclideanPoint n)
    (G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  CliffordContDiffOn 2 f (range a)ᶜ ∧ Set.EqOn (smoothDirac f) 0 (range a)ᶜ ∧
    ∀ i, ∃ r, 0 < r ∧ ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordContDiffOn 2 g {x | euclideanNorm (x - a i) < r} ∧
      Set.EqOn (smoothDirac g) 0 {x | euclideanNorm (x - a i) < r} ∧
      ∀ x, x ≠ a i → euclideanNorm (x - a i) < r → f x = g x + G i x

/-- **Mittag-Leffler's theorem** [BDS82, 12.3.6, pp. 95–97] in the form `HasSingularParts`. -/
theorem exists_hasSingularParts (hn : 2 ≤ n) (a : ℕ → EuclideanPoint n) (ha : Injective a)
    (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop)
    (G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n)
    (hG : ∀ i, CliffordContDiffOn 2 (G i) {a i}ᶜ ∧ Set.EqOn (smoothDirac (G i)) 0 {a i}ᶜ) :
    ∃ f, HasSingularParts a G f :=
  exists_mittagLeffler hn a ha hlim G hG

/-- **Having prescribed singular parts only depends on the values off the poles**
[BDS82, 12.3.7, p. 97]: for distinct `aᵢ` with `|aᵢ| → ∞`, if `f` has the singular parts `Gᵢ` and
`f' = f` off the `aᵢ`, then `f'` has the singular parts `Gᵢ`. -/
theorem HasSingularParts.congr {a : ℕ → EuclideanPoint n} {G : ℕ → EuclideanPoint n →
    EuclideanCliffordAlgebra n} {f f' : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (ha : Injective a) (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop)
    (hf : HasSingularParts a G f) (heq : ∀ x ∉ range a, f' x = f x) :
    HasSingularParts a G f' := by
  have hO := isOpen_compl_range_of_tendsto hlim
  refine ⟨hf.1.congr fun x hx => by simp only [cliffordCoordinates_apply, heq x hx],
    fun x hx => ?_, fun i => ?_⟩
  · rw [smoothDirac_congr_of_eventuallyEq (f := f') (g := f)
      (Set.EqOn.eventuallyEq_of_mem (fun y hy => heq y hy) (hO.mem_nhds hx))]
    exact hf.2.1 hx
  · obtain ⟨r, hr, g, hgc, hgD, hg⟩ := hf.2.2 i
    obtain ⟨s, hs, hsep⟩ := exists_pos_forall_ne_of_tendsto hlim (a i) {i}
      fun k hk h => hk (ha h)
    have hsub : {x | euclideanNorm (x - a i) < min r s} ⊆ {x | euclideanNorm (x - a i) < r} :=
      fun x (hx : euclideanNorm (x - a i) < min r s) => lt_of_lt_of_le hx (min_le_left _ _)
    refine ⟨min r s, lt_min hr hs, g, hgc.mono hsub, hgD.mono hsub, fun x hxi hx => ?_⟩
    have hxa : x ∉ range a := by
      rintro ⟨k, rfl⟩
      by_cases hk : k = i
      · exact hxi (hk ▸ rfl)
      · exact hsep k hk _ ((le_of_lt hx).trans (min_le_right _ _)) rfl
    rw [heq x hxa]
    exact hg x hxi (lt_of_lt_of_le hx (min_le_left _ _))

/-- **Adding an entire monogenic function keeps the singular parts** [BDS82, 12.3.7, Remark,
p. 97]: for `aᵢ` with `|aᵢ| → ∞`, `f` with the singular parts `Gᵢ` and `h` `C²` with `D h = 0` on
`ℝⁿ`, `f + h` has the singular parts `Gᵢ`. -/
theorem HasSingularParts.add_entire {a : ℕ → EuclideanPoint n} {G : ℕ → EuclideanPoint n →
    EuclideanCliffordAlgebra n} {f h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop) (hf : HasSingularParts a G f)
    (hh : CliffordContDiffOn 2 h univ ∧ Set.EqOn (smoothDirac h) 0 univ) :
    HasSingularParts a G fun x => f x + h x := by
  have hO := isOpen_compl_range_of_tendsto hlim
  obtain ⟨h1, h2⟩ := monogenicOn_add hO ⟨hf.1, hf.2.1⟩
    ⟨hh.1.mono (subset_univ _), hh.2.mono (subset_univ _)⟩
  refine ⟨h1, h2, fun i => ?_⟩
  obtain ⟨r, hr, g, hgc, hgD, hg⟩ := hf.2.2 i
  obtain ⟨hc, hD⟩ := monogenicOn_add (isOpen_euclideanNorm_sub_lt (a i) r) ⟨hgc, hgD⟩
    ⟨hh.1.mono (subset_univ _), hh.2.mono (subset_univ _)⟩
  refine ⟨r, hr, _, hc, hD, fun x hxi hx => ?_⟩
  show f x + h x = _
  rw [hg x hxi hx]
  abel

/-- **Two functions with the same singular parts differ by an entire function** [BDS82, 12.3.7,
Remark, p. 97]: for distinct `aᵢ` with `|aᵢ| → ∞` and `f`, `f₀` with the same singular parts `Gᵢ`
at the `aᵢ`, there is `h`, `C²` with `D h = 0` on `ℝⁿ`, with `f = f₀ + h` off the `aᵢ`. Near `aᵢ`,
`h` is the difference of the two regular parts. -/
theorem HasSingularParts.exists_entire_eq_add {a : ℕ → EuclideanPoint n}
    {G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f f₀ : EuclideanPoint n → EuclideanCliffordAlgebra n} (ha : Injective a)
    (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop) (hf : HasSingularParts a G f)
    (hf₀ : HasSingularParts a G f₀) :
    ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordContDiffOn 2 h univ ∧ Set.EqOn (smoothDirac h) 0 univ ∧
      ∀ x ∉ range a, f x = f₀ x + h x := by
  classical
  have hO := isOpen_compl_range_of_tendsto hlim
  choose r hr g hgc hgD hg using hf.2.2
  choose r' hr' g' hg'c hg'D hg' using hf₀.2.2
  choose s hs hsep using fun i => exists_pos_forall_ne_of_tendsto hlim (a i) {i}
    fun k hk h => hk (ha h)
  obtain ⟨h, hdef⟩ : ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
      h = fun x => if x ∈ range a then g (invFun a x) x - g' (invFun a x) x
        else f x - f₀ x := ⟨_, rfl⟩
  have hoff : ∀ x ∉ range a, h x = f x - f₀ x := fun x hx => by
    rw [hdef]; simp only [hx, ↓reduceIte]
  -- near a pole, `h` is the difference of the regular parts
  have hpole : ∀ i x, euclideanNorm (x - a i) < min (min (r i) (r' i)) (s i) →
      h x = g i x - g' i x := by
    intro i x hx
    by_cases hxi : x = a i
    · subst hxi
      simp [hdef, leftInverse_invFun ha i]
    · have hxa : x ∉ range a := by
        rintro ⟨k, rfl⟩
        by_cases hk : k = i
        · exact hxi (hk ▸ rfl)
        · exact hsep i k hk _ ((le_of_lt hx).trans (min_le_right _ _)) rfl
      have h1 : euclideanNorm (x - a i) < r i :=
        lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : euclideanNorm (x - a i) < r' i :=
        lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
      rw [hoff x hxa, hg i x hxi h1, hg' i x hxi h2]
      abel
  -- `h` is locally a monogenic function
  have hloc : ∀ y, ∃ U : Set (EuclideanPoint n), ∃ u : EuclideanPoint n →
      EuclideanCliffordAlgebra n, IsOpen U ∧ y ∈ U ∧ CliffordContDiffOn 2 u U ∧
      Set.EqOn (smoothDirac u) 0 U ∧ Set.EqOn h u U := by
    intro y
    by_cases hy : y ∈ range a
    · obtain ⟨i, rfl⟩ := hy
      set ρ := min (min (r i) (r' i)) (s i)
      have hρ : 0 < ρ := lt_min (lt_min (hr i) (hr' i)) (hs i)
      have hU := isOpen_euclideanNorm_sub_lt (a i) ρ
      have hsub1 : {x | euclideanNorm (x - a i) < ρ} ⊆ {x | euclideanNorm (x - a i) < r i} :=
        fun x (hx : euclideanNorm (x - a i) < ρ) =>
          lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
      have hsub2 : {x | euclideanNorm (x - a i) < ρ} ⊆ {x | euclideanNorm (x - a i) < r' i} :=
        fun x (hx : euclideanNorm (x - a i) < ρ) =>
          lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
      obtain ⟨hc, hD⟩ := monogenicOn_sub hU ⟨(hgc i).mono hsub1, (hgD i).mono hsub1⟩
        ⟨(hg'c i).mono hsub2, (hg'D i).mono hsub2⟩
      exact ⟨_, _, hU, mem_euclideanNorm_sub_lt_self (a i) hρ, hc, hD,
        fun x hx => hpole i x hx⟩
    · obtain ⟨hc, hD⟩ := monogenicOn_sub hO ⟨hf.1, hf.2.1⟩ ⟨hf₀.1, hf₀.2.1⟩
      exact ⟨_, _, hO, hy, hc, hD, fun x hx => hoff x hx⟩
  refine ⟨h, ?_, fun y _ => ?_, fun x hx => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun y _ => ?_
    obtain ⟨U, u, hU, hyU, hc, -, hEq⟩ := hloc y
    refine ⟨U, hU, hyU, ((show ContDiffOn ℝ 2 _ _ from hc).congr fun x hx => ?_).mono
      inter_subset_right⟩
    simp only [cliffordCoordinates_apply, hEq hx]
  · obtain ⟨U, u, hU, hyU, -, hD, hEq⟩ := hloc y
    rw [smoothDirac_congr_of_eventuallyEq (Set.EqOn.eventuallyEq_of_mem hEq (hU.mem_nhds hyU))]
    exact hD hyU
  · rw [hoff x hx]
    abel

/-- **The general function with prescribed poles and singular parts** [BDS82, 12.3.7, Remark,
p. 97], `n ≥ 2`: for distinct `aᵢ` with `|aᵢ| → ∞` and `Gᵢ` `C²` with `D Gᵢ = 0` off `aᵢ`, the
Mittag-Leffler function `f₀` [BDS82, 12.3.6] has the singular parts `Gᵢ`, and a function `f` has
them if and only if `f = f₀ + h` off the `aᵢ` for some `h`, `C²` with `D h = 0` on `ℝⁿ`. -/
theorem exists_hasSingularParts_iff (hn : 2 ≤ n) (a : ℕ → EuclideanPoint n) (ha : Injective a)
    (hlim : Tendsto (fun i => euclideanNorm (a i)) atTop atTop)
    (G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n)
    (hG : ∀ i, CliffordContDiffOn 2 (G i) {a i}ᶜ ∧ Set.EqOn (smoothDirac (G i)) 0 {a i}ᶜ) :
    ∃ f₀, HasSingularParts a G f₀ ∧ ∀ f : EuclideanPoint n → EuclideanCliffordAlgebra n,
      HasSingularParts a G f ↔ ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
        CliffordContDiffOn 2 h univ ∧ Set.EqOn (smoothDirac h) 0 univ ∧
        ∀ x ∉ range a, f x = f₀ x + h x := by
  obtain ⟨f₀, hf₀⟩ := exists_hasSingularParts hn a ha hlim G hG
  refine ⟨f₀, hf₀, fun f => ⟨fun hf => hf.exists_entire_eq_add ha hlim hf₀, ?_⟩⟩
  rintro ⟨h, hhc, hhD, heq⟩
  exact (hf₀.add_entire hlim ⟨hhc, hhD⟩).congr ha hlim heq

end CliffordAnalysis

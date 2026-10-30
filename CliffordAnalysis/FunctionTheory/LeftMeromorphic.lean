/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentSingularPoints
public import CliffordAnalysis.Harmonic.Meromorphic
public import CliffordAnalysis.Harmonic.SphericalExpansion

/-!
# Left meromorphic and left entire functions, removable singularities

[BDS82, 12.3.3–12.3.5, pp. 94–95; 12.3.8–12.3.9, pp. 97–98] in `ℝ^{n+1}`, with the left poles
of `FunctionTheory/LaurentSingularPoints.lean` [BDS82, 12.3.2, Definitions, p. 94].

* `IsLeftMeromorphicOn` — 12.3.3, Definition, p. 94: there is `S ⊆ Ω` without accumulation point
  in `Ω` with `f` left monogenic in `Ω ∖ S` and a left pole at each point of `S`. The set `S` is
  then the set of left poles of `f` in `Ω` (`eq_inter_leftPoles_of_not_accPt`,
  `isLeftMeromorphicOn_iff`); it meets every compact subset of `Ω` in finitely many points and is
  at most countable (`IsLeftMeromorphicOn.finite_inter_leftPoles`,
  `IsLeftMeromorphicOn.countable_leftPoles`), and none of its points is an essential singular point
  (`not_isLeftEssentialSingularPoint_of_mem_leftPoles`, `n + 1 ≥ 3`).
* `IsLeftEntire` — 12.3.4, p. 95: left meromorphic in `ℝ^{n+1}` with no left poles; this is left
  monogenic in `ℝ^{n+1}` (`isLeftEntire_iff`), and the Taylor series about the origin converges
  to `f` locally uniformly in `ℝ^{n+1}` (`IsLeftEntire.tendstoLocallyUniformly_taylor`, the
  Theorem of 12.3.4).
* 12.3.5, p. 95: a left meromorphic function in `ℝ^{n+1}` with finitely many left poles is a left
  entire function plus finitely many singular parts `∑_{k ≤ p} I* B_k(x − a)`
  (`IsLeftMeromorphicOn.exists_isLeftEntire_add`).
* `IsRemovableLeftSingularity` — 12.3.8, Definition, p. 97: a left singular point `a` of `f` at
  which some `h` left monogenic in `Ω` agrees with `f` on `Ω ∖ {a}`; by 12.3.9, p. 98, for `f`
  left monogenic in `Ω ∖ {a}`, this holds iff `f` is bounded on a punctured ball about `a`
  (`isRemovableLeftSingularity_iff_bounded`, `n + 1 ≥ 2`), i.e. iff `a` is a left pole of order
  `0` (`isRemovableLeftSingularity_iff_isLeftPoleOfOrder_zero`, `n + 1 ≥ 3`).

## Deviations

"Left monogenic" is `C¹` with `D f = 0`, as in `FunctionTheory/LaurentSingularPoints.lean`. In
12.3.3 the source's "`f` has a (left) pole at each point of `S`" is a left pole of some order in the
sense of 12.3.2 (`IsLeftPoleOfOrder`). The singular parts of 12.3.5 are the sums `∑_{k ≤ pᵢ} I*
B_{i,k}(x − aᵢ)` of `exists_entire_add_singular_parts`, with `B_{i,k}` homogeneous monogenic, for
the source's `∑_{k < pᵢ} ∑ W^{(aᵢ)}_{l₁…l_k} μ^{(i)}_{l₁…l_k}`; the expansion of the entire part in
12.3.5 is the Theorem of 12.3.4 applied to it. The Taylor series of 12.3.4 is `∑ₖ (k!)⁻¹ dᵏf(0)(x,
…, x)` (`cliffordTaylorTerm`), the source's `∑ₖ ∑ V_{l₁…l_k}(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} f(0)`
grouped by degree, and converges locally uniformly where the source says normally. In 12.3.9 the
bound is on the coordinates of `f`, for the source's `|f(x)|₀`, and on some punctured ball `0 < |x −
a| < R`, which need not lie in `Ω`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- A point `x ≠ a` lies at positive distance from `a`. -/
theorem euclideanNorm_sub_pos {x a : EuclideanPoint (n + 1)} (hx : x ≠ a) :
    0 < euclideanNorm (x - a) := by
  rw [← norm_euclideanSpaceEquiv_symm]
  exact norm_pos_iff.2 fun h => hx (sub_eq_zero.1 (by simpa using congrArg 𝔢 h))

/-- The punctured ball `0 < |x − a| < R` omits `a`. -/
theorem ne_of_mem_euclideanAnnulus_zero {x a : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanAnnulus a 0 R) : x ≠ a := by
  rintro rfl
  simpa [euclideanNorm, euclideanNormSq] using hx.1

/-- A punctured ball about `a` inside a ball about `a` inside `Ω` lies in `Ω ∖ {a}`. -/
theorem euclideanAnnulus_subset_diff {Ω : Set (EuclideanPoint (n + 1))} {a : EuclideanPoint (n + 1)}
    {R : ℝ} (hR : euclideanBall a R ⊆ Ω) : euclideanAnnulus a 0 R ⊆ Ω \ {a} :=
  fun _ hx => ⟨hR hx.2, ne_of_mem_euclideanAnnulus_zero hx⟩

/-! ## Removable singularities -/

/-- **A removable left singularity** [BDS82, 12.3.8, Definition, p. 97]: `a` is a left singular
point of `f` and some `h`, left monogenic (`C¹` with `D h = 0`) in `Ω`, agrees with `f` on
`Ω ∖ {a}`. The source assumes `f` left monogenic in the open set `Ω` except at `a ∈ Ω`. -/
def IsRemovableLeftSingularity (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (Ω : Set (EuclideanPoint (n + 1))) (a : EuclideanPoint (n + 1)) : Prop :=
  IsLeftSingularPoint f a ∧ ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
    CliffordContDiffOn 1 h Ω ∧ EqOn (smoothDirac h) 0 Ω ∧ EqOn h f (Ω \ {a})

/-- **The removable singularity criterion** [BDS82, 12.3.9, Theorem, p. 98], `n + 1 ≥ 2`: for `f`
left monogenic in `Ω ∖ {a}`, `Ω` open, a left singular point `a ∈ Ω` of `f` is removable iff `f`
is bounded on some punctured ball `0 < |x − a| < R`. -/
theorem isRemovableLeftSingularity_iff_bounded (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} {a : EuclideanPoint (n + 1)} (hΩ : IsOpen Ω) (ha : a ∈ Ω)
    (hf : CliffordContDiffOn 1 f (Ω \ {a})) (hD : EqOn (smoothDirac f) 0 (Ω \ {a}))
    (hs : IsLeftSingularPoint f a) :
    IsRemovableLeftSingularity f Ω a ↔
      ∃ R M : ℝ, 0 < R ∧ ∀ x ∈ euclideanAnnulus a 0 R, ‖cliffordCoordinates f x‖ ≤ M := by
  constructor
  · rintro ⟨-, h, hh, -, hhf⟩
    have hc : ContinuousOn (cliffordCoordinates h) Ω :=
      (show ContDiffOn ℝ 1 (cliffordCoordinates h) Ω from hh).continuousOn
    obtain ⟨R, hR, hsub⟩ := exists_euclideanBall_subset
      (hc.isOpen_inter_preimage hΩ (Metric.isOpen_ball (x := cliffordCoordinates h a) (ε := 1)))
      ⟨ha, Metric.mem_ball_self one_pos⟩
    refine ⟨R, ‖cliffordCoordinates h a‖ + 1, hR, fun x hx => ?_⟩
    have hxU := hsub hx.2
    rw [cliffordCoordinates_apply, ← hhf ⟨hxU.1, ne_of_mem_euclideanAnnulus_zero hx⟩,
      ← cliffordCoordinates_apply]
    exact norm_le_norm_add_const_of_dist_le hxU.2.le
  · rintro ⟨R, M, hR, hbd⟩
    have hsn : 2 ≤ n + 1 := by omega
    have hU : IsOpen (Ω \ {a}) := hΩ.sdiff isClosed_singleton
    obtain ⟨hsm, hD'⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1
      (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hsn hU hf hD)
    obtain ⟨b, hb2, hbD⟩ := exists_update_smoothDirac_eqOn_zero_of_bounded_at hsn hΩ ha
      (hsm.cliffordContDiffOn 2) hD' hR (M := M)
      fun x hxa hxR => hbd x ⟨euclideanNorm_sub_pos hxa, hxR⟩
    exact ⟨hs, Function.update f a b,
      (show ContDiffOn ℝ 2 (cliffordCoordinates (Function.update f a b)) Ω from hb2).of_le
        (by norm_num), hbD, fun x hx => Function.update_of_ne hx.2 b f⟩

/-- **Removable singularities are the left poles of order `0`** [BDS82, 12.3.8–12.3.9,
pp. 97–98; 12.3.2, Definitions (i), p. 94], `n + 1 ≥ 3`: for `f` left monogenic in `Ω ∖ {a}`, a left
singular point `a ∈ Ω` of `f` is removable iff the second Laurent series about `a` vanishes. -/
theorem isRemovableLeftSingularity_iff_isLeftPoleOfOrder_zero (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} {a : EuclideanPoint (n + 1)} (hΩ : IsOpen Ω) (ha : a ∈ Ω)
    (hf : CliffordContDiffOn 1 f (Ω \ {a})) (hD : EqOn (smoothDirac f) 0 (Ω \ {a}))
    (hs : IsLeftSingularPoint f a) :
    IsRemovableLeftSingularity f Ω a ↔ IsLeftPoleOfOrder f a 0 := by
  obtain ⟨R, hR, hsub⟩ := exists_euclideanBall_subset hΩ ha
  have hsub' := euclideanAnnulus_subset_diff hsub
  have hi : IsIsolatedLeftSingularPoint f a :=
    ⟨hs, R, hR, ContDiffOn.mono hf hsub', hD.mono hsub'⟩
  rw [isRemovableLeftSingularity_iff_bounded (by omega) hΩ ha hf hD hs,
    isLeftPoleOfOrder_zero_iff hn hi]

/-! ## Left meromorphic functions -/

/-- **The left poles of `f`**: the points at which `f` has a left pole of some order
[BDS82, 12.3.2, Definitions (i), p. 94]. -/
def leftPoles (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    Set (EuclideanPoint (n + 1)) :=
  {a | ∃ p, IsLeftPoleOfOrder f a p}

/-- **A left meromorphic function** [BDS82, 12.3.3, Definition, p. 94]: there is `S ⊆ Ω` with
(i) no accumulation point in `Ω`, (ii) `f` left monogenic (`C¹` with `D f = 0`) in `Ω ∖ S`, and
(iii) a left pole of `f` at each point of `S`. -/
def IsLeftMeromorphicOn (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (Ω : Set (EuclideanPoint (n + 1))) : Prop :=
  ∃ S ⊆ Ω, (∀ x ∈ Ω, ¬AccPt x (𝓟 S)) ∧ CliffordContDiffOn 1 f (Ω \ S) ∧
    EqOn (smoothDirac f) 0 (Ω \ S) ∧ S ⊆ leftPoles f

/-- Removing a set without accumulation point in an open set `Ω` from `Ω` leaves an open set. -/
theorem isOpen_diff_of_not_accPt {X : Type*} [TopologicalSpace X] {Ω S : Set X} (hΩ : IsOpen Ω)
    (hS : ∀ x ∈ Ω, ¬AccPt x (𝓟 S)) : IsOpen (Ω \ S) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h := hS x hx.1
  rw [AccPt, not_neBot, inf_principal_eq_bot] at h
  obtain ⟨V, hV, hVS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  filter_upwards [hV, hΩ.mem_nhds hx.1] with y hyV hyΩ
  refine ⟨hyΩ, fun hyS => ?_⟩
  by_cases hyx : y = x
  · exact hx.2 (hyx ▸ hyS)
  · exact hVS ⟨hyV, hyx⟩ hyS

/-- A left pole is a left singular point, hence not a left monogenic point. -/
theorem not_isLeftMonogenicPoint_of_mem_leftPoles
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    (ha : a ∈ leftPoles f) : ¬IsLeftMonogenicPoint f a :=
  isLeftSingularPoint_iff_not_isLeftMonogenicPoint.1 ha.choose_spec.1.1

/-- **The set `S` of 12.3.3 is the set of left poles in `Ω`** [BDS82, 12.3.3, p. 94]: for `f`
left meromorphic in an open `Ω` with the set `S`, `S = Ω ∩ {left poles of f}`; a point of `Ω ∖ S`
is a left monogenic point, so no pole. -/
theorem eq_inter_leftPoles_of_not_accPt
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω S : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hSΩ : S ⊆ Ω)
    (hS : ∀ x ∈ Ω, ¬AccPt x (𝓟 S)) (hf : CliffordContDiffOn 1 f (Ω \ S))
    (hD : EqOn (smoothDirac f) 0 (Ω \ S)) (hP : S ⊆ leftPoles f) : S = Ω ∩ leftPoles f := by
  refine Subset.antisymm (fun a ha => ⟨hSΩ ha, hP ha⟩) fun a ⟨haΩ, haP⟩ => ?_
  by_contra haS
  exact not_isLeftMonogenicPoint_of_mem_leftPoles haP
    ⟨Ω \ S, isOpen_diff_of_not_accPt hΩ hS, ⟨haΩ, haS⟩, hf, hD⟩

/-- **Left meromorphic, with the set of left poles** [BDS82, 12.3.3, Definition, p. 94]: on an
open `Ω`, `f` is left meromorphic iff its left poles in `Ω` have no accumulation point in `Ω` and
`f` is left monogenic in `Ω` off its left poles. -/
theorem isLeftMeromorphicOn_iff {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) :
    IsLeftMeromorphicOn f Ω ↔ (∀ x ∈ Ω, ¬AccPt x (𝓟 (Ω ∩ leftPoles f))) ∧
      CliffordContDiffOn 1 f (Ω \ leftPoles f) ∧ EqOn (smoothDirac f) 0 (Ω \ leftPoles f) := by
  constructor
  · rintro ⟨S, hSΩ, hS, hf, hD, hP⟩
    have hSeq := eq_inter_leftPoles_of_not_accPt hΩ hSΩ hS hf hD hP
    have hdiff : Ω \ S = Ω \ leftPoles f := by rw [hSeq, sdiff_self_inter]
    rw [← hSeq, ← hdiff]
    exact ⟨hS, hf, hD⟩
  · rintro ⟨hS, hf, hD⟩
    refine ⟨Ω ∩ leftPoles f, inter_subset_left, hS, ?_, ?_, inter_subset_right⟩ <;>
      rwa [sdiff_self_inter]

/-- **No compact subset of `Ω` contains infinitely many left poles** [BDS82, 12.3.3, p. 94]: for
`f` left meromorphic in an open `Ω` and `K ⊆ Ω` compact. -/
theorem IsLeftMeromorphicOn.finite_inter_leftPoles
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω K : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hf : IsLeftMeromorphicOn f Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : (K ∩ leftPoles f).Finite :=
  (finite_inter_of_isCompact_of_not_accPt ((isLeftMeromorphicOn_iff hΩ).1 hf).1 hK
    hKΩ).subset fun _ ha => ⟨ha.1, hKΩ ha.1, ha.2⟩

/-- **The left poles are at most countable** [BDS82, 12.3.3, p. 94]: for `f` left meromorphic in
an open `Ω`, the set of left poles of `f` in `Ω` is countable. -/
theorem IsLeftMeromorphicOn.countable_leftPoles
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hf : IsLeftMeromorphicOn f Ω) :
    (Ω ∩ leftPoles f).Countable :=
  countable_of_not_accPt inter_subset_left ((isLeftMeromorphicOn_iff hΩ).1 hf).1

/-- **The poles of a meromorphic function are not essential** [BDS82, 12.3.2–12.3.3, p. 94],
`n + 1 ≥ 3`: a left pole is not a left essential singular point. -/
theorem not_isLeftEssentialSingularPoint_of_mem_leftPoles (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a : EuclideanPoint (n + 1)}
    (ha : a ∈ leftPoles f) : ¬IsLeftEssentialSingularPoint f a := by
  obtain ⟨p, hp⟩ := ha
  rw [isLeftEssentialSingularPoint_iff_forall_not_isLeftPoleOfOrder hn hp.1]
  exact fun h => h p hp

/-! ## Left entire functions -/

/-- **A left entire function** [BDS82, 12.3.4, p. 95]: left meromorphic in `ℝ^{n+1}` with an
empty set of left poles. -/
def IsLeftEntire (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) : Prop :=
  IsLeftMeromorphicOn f univ ∧ leftPoles f = ∅

/-- **Left entire means left monogenic in the whole space** [BDS82, 12.3.4, p. 95]: `f` is left
entire iff it is `C¹` with `D f = 0` on `ℝ^{n+1}`. -/
theorem isLeftEntire_iff {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} :
    IsLeftEntire f ↔ CliffordContDiffOn 1 f univ ∧ EqOn (smoothDirac f) 0 univ := by
  constructor
  · rintro ⟨hm, hP⟩
    obtain ⟨-, hf, hD⟩ := (isLeftMeromorphicOn_iff isOpen_univ).1 hm
    rw [hP, sdiff_empty] at hf hD
    exact ⟨hf, hD⟩
  · rintro ⟨hf, hD⟩
    have hP : leftPoles f = ∅ := eq_empty_of_forall_notMem fun a ha =>
      not_isLeftMonogenicPoint_of_mem_leftPoles ha ⟨univ, isOpen_univ, mem_univ a, hf, hD⟩
    refine ⟨(isLeftMeromorphicOn_iff isOpen_univ).2 ⟨fun x _ => ?_, ?_, ?_⟩, hP⟩ <;>
      rw [hP]
    · rw [inter_empty, AccPt, principal_empty, inf_bot_eq]
      exact fun h => h.ne rfl
    all_goals rwa [sdiff_empty]

/-- **The Taylor series of a left entire function** [BDS82, 12.3.4, Theorem, p. 95],
`n + 1 ≥ 2`: `∑ₖ (k!)⁻¹ dᵏf(0)(x, …, x)` converges to `f` locally uniformly in `ℝ^{n+1}`; the
Taylor series about the origin is valid in the whole space. -/
theorem IsLeftEntire.tendstoLocallyUniformly_taylor (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsLeftEntire f) :
    TendstoLocallyUniformly (fun N (x : EuclideanSpace ℝ (Fin (n + 1))) =>
        ∑ k ∈ Finset.range N,
          ((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) (x - 0))
      (cliffordCoordinatesL2 f) atTop := by
  obtain ⟨h1, hD⟩ := isLeftEntire_iff.1 hf
  have hsn : 2 ≤ n + 1 := by omega
  obtain ⟨hsm, hD'⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_univ).1
    (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hsn isOpen_univ h1 hD)
  exact tendstoLocallyUniformly_cliffordTaylorTerm_of_entire hsn (hsm.cliffordContDiffOn 2) hD'

/-! ## Finitely many poles -/

/-- **A left meromorphic function with finitely many left poles** [BDS82, 12.3.5, p. 95],
`n + 1 ≥ 3`: if `f` is left meromorphic in `ℝ^{n+1}` and its set `P` of left poles is finite, then
`f = g + ∑_{a ∈ P} ∑_{k ≤ p_a} I* B_{a,k}(x − a)` off `P`, `B_{a,k}` homogeneous monogenic of
degree `k` and `g` left entire: `f` minus its singular parts is left entire. -/
theorem IsLeftMeromorphicOn.exists_isLeftEntire_add (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsLeftMeromorphicOn f univ) (hfin : (leftPoles f).Finite) :
    ∃ p : EuclideanPoint (n + 1) → ℕ, ∃ B : EuclideanPoint (n + 1) → ℕ → CliffordPolynomial (n + 1),
      (∀ a ∈ leftPoles f, ∀ k, B a k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsLeftEntire g ∧
        ∀ x ∉ leftPoles f, f x = g x + ∑ a ∈ hfin.toFinset, ∑ k ∈ Finset.range (p a + 1),
          smoothInversion (cliffordPolynomialRealize (n + 1) (B a k)) (x - a) := by
  obtain ⟨-, hf1, hD⟩ := (isLeftMeromorphicOn_iff isOpen_univ).1 hf
  have himg : (id '' (hfin.toFinset : Set (EuclideanPoint (n + 1))))ᶜ = univ \ leftPoles f := by
    rw [image_id, Finite.coe_toFinset, compl_eq_univ_sdiff]
  have hpole : ∀ a ∈ hfin.toFinset, ∃ R, 0 < R ∧ ∃ C, 0 ≤ C ∧ ∃ p : ℕ,
      ∀ x ∈ euclideanAnnulus (id a) 0 R,
        ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm (x - id a) ^ (n + p))⁻¹ := by
    intro a ha
    obtain ⟨p, hp⟩ := (Finite.mem_toFinset hfin).1 ha
    obtain ⟨R, C, hR, hC⟩ := (isLeftPoleOfOrder_succ_iff hn hp.1 p).1 (hp.mono (Nat.le_succ p))
    refine ⟨R, hR, max C 0, le_max_right _ _, p, fun x hx => (hC x hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (inv_nonneg.2 (pow_nonneg (euclideanNorm_nonneg _) _))
  obtain ⟨p, B, hB, g, hg, hsplit⟩ := exists_entire_add_singular_parts hn hfin.toFinset id
    (injOn_id _) (by rw [himg]; exact hf1) (by rw [himg]; exact hD) hpole
  refine ⟨p, B, fun a ha k => hB a ((Finite.mem_toFinset hfin).2 ha) k, g, ?_, fun x hx => ?_⟩
  · obtain ⟨hgs, hgD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_univ).1 hg
    exact isLeftEntire_iff.2 ⟨hgs.cliffordContDiffOn 1, hgD⟩
  · exact hsplit x (by rwa [image_id, Finite.coe_toFinset])

end CliffordAnalysis

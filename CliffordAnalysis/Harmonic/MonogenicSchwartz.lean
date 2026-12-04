/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Harmonic.MonogenicModule

/-!
# The Schwartz property of `Harm(Ω; Cl_{0,n})` and `M(Ω)`, and the left module of right monogenic
functions

The two parts of [BDS82, 16.1, pp. 142–143] left out of `Harmonic/MonogenicModule.lean`.

**The Schwartz property.** The source states that `Harm(Ω; ℝ)` is a real Schwartz space, hence so
are `Harm(Ω; A)` and `M_(r)(Ω; A)`, and, with 16.2, that `M_(r)(Ω; A)` is a real Fréchet–Schwartz
space [BDS82, 16.1, p. 143; 16.2, p. 143]. A locally convex space is *Schwartz* when for every
continuous seminorm `p` there is a continuous seminorm `q` whose unit ball is precompact for `p`.
For the topology of uniform convergence on compact subsets the seminorms `sup_K ‖·‖`, `K ⊆ Ω`
compact, are a fundamental system, so the property reads: for every compact `K ⊆ Ω` there is a
compact `K' ⊆ Ω` such that the functions bounded by `M` on `K'` form a totally bounded set for
uniform convergence on `K`. This is stated here in that concrete form, for the harmonic functions
and then for the monogenic functions, with `K'` a closed thickening of `K`; the proof is
Arzelà–Ascoli on `K`, with equicontinuity from the gradient estimate
(`abs_sub_le_of_harmonicOnNhd`), the same route as Montel's theorem
(`isCompact_closure_of_bounded`).

**The left module `M_(l)(Ω; A)`.** The source also introduces `M_(l)(Ω; A)`, the unitary left
`A`-module of right monogenic functions on `Ω` [BDS82, 16.1, p. 142]. Here it is
`rightMonogenicFunctions Ω` — the right Dirac operator `D_r f = ∑ᵢ (∂ᵢ f) eᵢ`
(`smoothRightDirac`) in place of `D` — with left multiplication by constants, `D_r (a f) =
a (D_r f)`, and the axioms of a unitary left module.

## Main results

* `toUniformOnCompact` — a function on `Ω` read with the topology of uniform convergence on a
  single compact `K ⊆ Ω`, the topology of the seminorm `sup_K ‖·‖`.
* `totallyBounded_harmonicFunctions` — **`Harm(Ω; Cl_{0,n})` is a Schwartz space**
  [BDS82, 16.1, p. 143], `n ≥ 2`: for every compact `K ⊆ Ω` there is a compact `K' ⊆ Ω`,
  `K ⊆ K'`, such that for every `M` the harmonic functions with `‖G‖ ≤ M` on `K'` form a totally
  bounded set for uniform convergence on `K`.
* `totallyBounded_monogenicFunctions`, `exists_finite_cover_monogenicFunctions` — **`M(Ω)` is a
  Schwartz space** [BDS82, 16.1, p. 143; 16.2, p. 143], `n ≥ 2`; the second form spells out the
  finite `ε`-nets, with centres among the functions bounded by `M` on `K'`. With
  `isFrechet_monogenicSubmodule`, `M(Ω)` is a Fréchet–Schwartz space.
* `rightMonogenicFunctions`, `cliffordMulLeft`, `cliffordMulLeft_mem_rightMonogenicFunctions` —
  **the right monogenic functions are a left `Cl_{0,n}`-module** [BDS82, 16.1, p. 142]:
  `D_r (a f) = a (D_r f)` (`smoothRightDirac_const_mul_apply`); `cliffordMulLeft_one`,
  `cliffordMulLeft_mul`, `cliffordMulLeft_add`, `cliffordMulLeft_add_left`,
  `cliffordMulLeft_algebraMap` — the unitary left module axioms;
  `continuous_cliffordMulLeft_rightMonogenic` — the action is continuous.
* `cliffordMulLeft_cliffordMulRight` — the left and right actions on functions commute, the
  bimodule law of `Harm(Ω; A)` [BDS82, 16.1, p. 142].
* `cliffordReverseFun`, `rightMonogenicFunctions_eq_preimage` — grade reversion `G ↦ G~` maps
  `M_(l)(Ω)` onto `M(Ω)` and back, the passage to the right monogenic case the source calls
  straightforward [BDS82, Chapter 3, p. 142]; `isClosed_rightMonogenicFunctions`,
  `completeSpace_rightMonogenicFunctions` — so `M_(l)(Ω)` is closed and complete, `n ≥ 2`.

## What is not here

The real scalar space `Harm(Ω; ℝ)` is not treated separately; its Schwartz property is the
coordinatewise content of `totallyBounded_harmonicFunctions`. "Schwartz space" is not defined as
an abstract notion for locally convex spaces; the property is stated through the fundamental
system of seminorms `sup_K ‖·‖`. For `M_(l)(Ω; A)` the module structure, closedness and
completeness are given; its Montel and Schwartz properties are not restated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### The Schwartz property -/

/-- A function on `Ω` read with the **topology of uniform convergence on the single compact set
`K`**, the topology of the seminorm `sup_K ‖·‖` [BDS82, 16.1, p. 143]. -/
def toUniformOnCompact {Ω : Set 𝔼} (K : Set Ω) (G : CliffordFunctionsOn Ω) :
    UniformOnFun Ω (EuclideanCliffordCoordinates n) {K} :=
  UniformOnFun.ofFun {K} (UniformOnFun.toFun _ G)

/-- **`Harm(Ω; Cl_{0,n})` is a Schwartz space** [BDS82, 16.1, p. 143], `n ≥ 2`: for every compact
`K ⊆ Ω` there is a compact `K' ⊆ Ω` containing `K` such that, for every `M`, the harmonic
functions bounded by `M` on `K'` form a totally bounded set for uniform convergence on `K`. Here
`K'` is a closed thickening of `K` inside `Ω`; the gradient estimate on balls about the points of
`K` makes the set equicontinuous on `K` (`abs_sub_le_of_harmonicOnNhd`), and Arzelà–Ascoli
applies. -/
theorem totallyBounded_harmonicFunctions (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {K : Set Ω}
    (hK : IsCompact K) :
    ∃ K' : Set Ω, IsCompact K' ∧ K ⊆ K' ∧ ∀ M : ℝ,
      TotallyBounded (toUniformOnCompact K ''
        {G | G ∈ harmonicFunctions Ω ∧ ∀ x ∈ K', ‖UniformOnFun.toFun _ G x‖ ≤ M}) := by
  have hKc : IsCompact ((Subtype.val : Ω → 𝔼) '' K) := hK.image continuous_subtype_val
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open hΩ (by
    rintro _ ⟨x, -, rfl⟩; exact x.2)
  set T := cthickening δ ((Subtype.val : Ω → 𝔼) '' K)
  refine ⟨(Subtype.val : Ω → 𝔼) ⁻¹' T, ?_, fun x hx => self_subset_cthickening _ ⟨x, hx, rfl⟩,
    fun M => ?_⟩
  · rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset (by simpa using hδΩ)]
    exact hKc.cthickening
  set B := {G | G ∈ harmonicFunctions Ω ∧
    ∀ x ∈ (Subtype.val : Ω → 𝔼) ⁻¹' T, ‖UniformOnFun.toFun _ G x‖ ≤ M}
  set M' := max M 0
  have hc : IsCompact (closure (toUniformOnCompact K '' B)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := {K})
      (F := UniformOnFun.toFun {K}) (fun K₁ hK₁ => by rw [Set.mem_singleton_iff.1 hK₁]; exact hK)
      ?_ ?_ ?_
    · have h : (UniformOnFun.ofFun {K} ∘ UniformOnFun.toFun {K} :
          UniformOnFun Ω (EuclideanCliffordCoordinates n) {K} → _) = id := funext fun _ => rfl
      rw [h]
      exact IsClosedEmbedding.id
    · intro K₁ hK₁ x₀ hx₀ U hU
      rw [Set.mem_singleton_iff.1 hK₁] at hx₀
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
      set r := δ / 2
      have hr : 0 < r := by positivity
      have hBT : closedBall x₀.1 (2 * r) ⊆ T := by
        rw [show 2 * r = δ by simp only [r]; ring]
        exact closedBall_subset_cthickening (Set.mem_image_of_mem _ hx₀) δ
      have hB : closedBall x₀.1 (2 * r) ⊆ Ω := hBT.trans hδΩ
      set L : ℝ := n * M' / r
      have hL : 0 ≤ L := by positivity
      set η := min r (ε / (L + 1))
      have hη : 0 < η := lt_min hr (by positivity)
      have hev : ∀ᶠ y in 𝓝[K₁] x₀, dist y x₀ < η := nhdsWithin_le_nhds (ball_mem_nhds x₀ hη)
      filter_upwards [hev] with y hy
      rintro ⟨_, G, ⟨hG, hGM⟩, rfl⟩
      apply hεU
      have hyr : y.1 ∈ ball x₀.1 r := by
        rw [mem_ball]; exact lt_of_lt_of_le hy (min_le_left _ _)
      have hcoord : ∀ s', |UniformOnFun.toFun _ G x₀ s' - UniformOnFun.toFun _ G y s'| ≤
          L * dist y x₀ := fun s' => by
        have hu := hG s'
        have hbd : ∀ z ∈ closedBall x₀.1 (2 * r),
            |cliffordCoordinatesL2 (cliffordExtension (UniformOnFun.toFun _ G)) z s'| ≤ M' :=
          fun z hz => by
            rw [cliffordCoordinatesL2_cliffordExtension _ (hB hz)]
            exact ((norm_le_pi_norm _ s').trans (hGM ⟨z, hB hz⟩ (hBT hz))).trans
              (le_max_left _ _)
        have h := abs_sub_le_of_harmonicOnNhd hn hu hr hB hbd hyr
        rw [cliffordCoordinatesL2_cliffordExtension _ y.2,
          cliffordCoordinatesL2_cliffordExtension _ x₀.2, abs_sub_comm] at h
        calc _ ≤ n * M' / r * ‖y.1 - x₀.1‖ := h
          _ = L * dist y x₀ := by rw [← dist_eq_norm]; rfl
      have hdist : dist (UniformOnFun.toFun _ G x₀) (UniformOnFun.toFun _ G y) ≤
          L * dist y x₀ :=
        (dist_pi_le_iff (by positivity)).2 fun s' => by rw [Real.dist_eq]; exact hcoord s'
      have hlt : dist y x₀ < ε / (L + 1) := lt_of_lt_of_le hy (min_le_right _ _)
      calc _ ≤ L * dist y x₀ := hdist
        _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hlt.le hL
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
    · intro K₁ hK₁ x hx
      rw [Set.mem_singleton_iff.1 hK₁] at hx
      refine ⟨closedBall 0 M', isCompact_closedBall _ _, ?_⟩
      rintro _ ⟨G, ⟨-, hGM⟩, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact (hGM x (self_subset_cthickening _ ⟨x, hx, rfl⟩)).trans (le_max_left _ _)
  exact hc.totallyBounded.subset subset_closure

/-- **`M(Ω)` is a Schwartz space** [BDS82, 16.1, p. 143; 16.2, p. 143], `n ≥ 2`: for every compact
`K ⊆ Ω` there is a compact `K' ⊆ Ω` containing `K` such that, for every `M`, the monogenic
functions bounded by `M` on `K'` form a totally bounded set for uniform convergence on `K`. They
are harmonic (`monogenicFunctions_subset_harmonicFunctions`). -/
theorem totallyBounded_monogenicFunctions (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {K : Set Ω}
    (hK : IsCompact K) :
    ∃ K' : Set Ω, IsCompact K' ∧ K ⊆ K' ∧ ∀ M : ℝ,
      TotallyBounded (toUniformOnCompact K ''
        {G | G ∈ monogenicFunctions Ω ∧ ∀ x ∈ K', ‖UniformOnFun.toFun _ G x‖ ≤ M}) := by
  obtain ⟨K', hK', hKK', h⟩ := totallyBounded_harmonicFunctions hn hΩ hK
  refine ⟨K', hK', hKK', fun M => (h M).subset (Set.image_mono fun G hG => ?_)⟩
  exact ⟨monogenicFunctions_subset_harmonicFunctions hΩ hG.1, hG.2⟩

/-- **The Schwartz property of `M(Ω)`, with the nets spelled out** [BDS82, 16.1, p. 143],
`n ≥ 2`: for every compact `K ⊆ Ω` there is a compact `K' ⊆ Ω` containing `K` such that for every
`M` and `ε > 0` finitely many monogenic functions `H`, each bounded by `M` on `K'`, have the
property that every monogenic `G` bounded by `M` on `K'` lies within `ε` of one of them uniformly
on `K`. -/
theorem exists_finite_cover_monogenicFunctions (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {K : Set Ω} (hK : IsCompact K) :
    ∃ K' : Set Ω, IsCompact K' ∧ K ⊆ K' ∧ ∀ M ε : ℝ, 0 < ε →
      ∃ t : Set (CliffordFunctionsOn Ω), t.Finite ∧
        (∀ H ∈ t, H ∈ monogenicFunctions Ω ∧ ∀ x ∈ K', ‖UniformOnFun.toFun _ H x‖ ≤ M) ∧
        ∀ G ∈ monogenicFunctions Ω, (∀ x ∈ K', ‖UniformOnFun.toFun _ G x‖ ≤ M) →
          ∃ H ∈ t, ∀ x ∈ K, dist (UniformOnFun.toFun _ G x) (UniformOnFun.toFun _ H x) < ε := by
  obtain ⟨K', hK', hKK', h⟩ := totallyBounded_monogenicFunctions hn hΩ hK
  refine ⟨K', hK', hKK', fun M ε hε => ?_⟩
  have hd := UniformOnFun.gen_mem_uniformity (𝔖 := {K}) (β := EuclideanCliffordCoordinates n)
    (Set.mem_singleton K) (Metric.dist_mem_uniformity hε)
  obtain ⟨t, htB, htf, hcov⟩ :=
    Set.exists_subset_image_finite_and.1 (totallyBounded_iff_subset.1 (h M) _ hd)
  refine ⟨t, htf, fun H hH => htB hH, fun G hG hGM => ?_⟩
  obtain ⟨_, ⟨H, hHt, rfl⟩, hGH⟩ := Set.mem_iUnion₂.1 (hcov ⟨G, ⟨hG, hGM⟩, rfl⟩)
  exact ⟨H, hHt, hGH⟩

/-! ### The left module of right monogenic functions -/

/-- `D_r (c f) = c (D_r f)` for a constant `c`, at a point where the coordinates are
differentiable: the right Dirac operator acts on the right, so it commutes with constants on the
left. -/
theorem smoothRightDirac_const_mul_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (c : EuclideanCliffordAlgebra n) :
    smoothRightDirac (fun z => c * f z) x = c * smoothRightDirac f x := by
  simp only [smoothRightDirac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun z => c * f z) = fun z => LinearMap.mulLeft ℝ c (f z) from rfl,
    smoothPartial_comp_linearMap_apply i _ hf, LinearMap.mulLeft_apply, mul_assoc]

/-- **The right monogenic functions on `Ω`**, `M_(l)(Ω; Cl_{0,n})` [BDS82, 16.1, p. 142]: the `G`
whose extension is `C²` with `D_r = 0` on `Ω`, as `monogenicFunctions` with `smoothRightDirac` in
place of `smoothDirac`. -/
def rightMonogenicFunctions (Ω : Set 𝔼) : Set (CliffordFunctionsOn Ω) :=
  {G | CliffordContDiffOn 2 (cliffordExtension (UniformOnFun.toFun _ G))
      ((euclideanSpaceEquiv n).symm ⁻¹' Ω) ∧
    Set.EqOn (smoothRightDirac (cliffordExtension (UniformOnFun.toFun _ G))) 0
      ((euclideanSpaceEquiv n).symm ⁻¹' Ω)}

/-- Left multiplication by `a`, read in the coordinates. -/
theorem cliffordCoordinateMap_mulLeft_apply (a : EuclideanCliffordAlgebra n)
    (v : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMap (LinearMap.mulLeft ℝ a) v =
      euclideanCliffordCoordinateEquiv n (a * (euclideanCliffordCoordinateEquiv n).symm v) := by
  conv_lhs => rw [← LinearEquiv.apply_symm_apply (euclideanCliffordCoordinateEquiv n) v]
  rw [cliffordCoordinateMap_apply]
  rfl

/-- **Left multiplication by a constant** `a ∈ Cl_{0,n}` of a function on `Ω`, in the
coordinates: `(a G)(y) = a G(y)` [BDS82, 16.1, p. 142]. -/
def cliffordMulLeft {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n) (G : CliffordFunctionsOn Ω) :
    CliffordFunctionsOn Ω :=
  UniformOnFun.ofFun _ fun y =>
    cliffordCoordinateMap (LinearMap.mulLeft ℝ a) (UniformOnFun.toFun _ G y)

/-- The values of `a G`. -/
theorem toFun_cliffordMulLeft {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n)
    (G : CliffordFunctionsOn Ω) (y : Ω) :
    UniformOnFun.toFun _ (cliffordMulLeft a G) y =
      euclideanCliffordCoordinateEquiv n
        (a * (euclideanCliffordCoordinateEquiv n).symm (UniformOnFun.toFun _ G y)) :=
  cliffordCoordinateMap_mulLeft_apply a _

/-- The extension of `a G` by `0` is `a` times the extension of `G`. -/
theorem cliffordExtension_mulLeft {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n)
    (G : Ω → EuclideanCliffordCoordinates n) :
    cliffordExtension (fun y => cliffordCoordinateMap (LinearMap.mulLeft ℝ a) (G y)) =
      fun x => a * cliffordExtension G x := by
  funext x
  unfold cliffordExtension
  split_ifs
  · dsimp only
    rw [cliffordCoordinateMap_mulLeft_apply, LinearEquiv.symm_apply_apply]
  · simp

/-- **The right monogenic functions are a left `Cl_{0,n}`-module** [BDS82, 16.1, p. 142]: for
`G` right monogenic on an open `Ω` and a constant `a`, `a G` is right monogenic,
`D_r (a f) = a (D_r f)` (`smoothRightDirac_const_mul_apply`). -/
theorem cliffordMulLeft_mem_rightMonogenicFunctions {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (a : EuclideanCliffordAlgebra n) {G : CliffordFunctionsOn Ω}
    (hG : G ∈ rightMonogenicFunctions Ω) : cliffordMulLeft a G ∈ rightMonogenicFunctions Ω := by
  have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
  have he : cliffordExtension (UniformOnFun.toFun (compactSubsets Ω) (cliffordMulLeft a G)) =
      fun x => a * cliffordExtension (UniformOnFun.toFun _ G) x :=
    cliffordExtension_mulLeft a _
  refine ⟨?_, fun x hx => ?_⟩
  · rw [he, CliffordContDiffOn,
      show (fun x => a * cliffordExtension (UniformOnFun.toFun _ G) x) =
        fun x => LinearMap.mulLeft ℝ a (cliffordExtension (UniformOnFun.toFun _ G) x) from rfl,
      cliffordCoordinates_comp_linearMap]
    exact (cliffordCoordinateMap _).contDiff.comp_contDiffOn hG.1
  · have dG := (hG.1.contDiffAt (hΩ'.mem_nhds hx)).differentiableAt (by norm_num)
    rw [he, smoothRightDirac_const_mul_apply dG, hG.2 hx]
    simp

/-- The module is unitary: `1 G = G` [BDS82, 16.1, p. 142]. -/
theorem cliffordMulLeft_one {Ω : Set 𝔼} (G : CliffordFunctionsOn Ω) :
    cliffordMulLeft 1 G = G := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  rw [toFun_cliffordMulLeft, one_mul, LinearEquiv.apply_symm_apply]

/-- `a (b G) = (a b) G`: a left action [BDS82, 16.1, p. 142]. -/
theorem cliffordMulLeft_mul {Ω : Set 𝔼} (a b : EuclideanCliffordAlgebra n)
    (G : CliffordFunctionsOn Ω) :
    cliffordMulLeft a (cliffordMulLeft b G) = cliffordMulLeft (a * b) G := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  rw [toFun_cliffordMulLeft, toFun_cliffordMulLeft, toFun_cliffordMulLeft,
    LinearEquiv.symm_apply_apply, mul_assoc]

/-- `a (G + H) = a G + a H`. -/
theorem cliffordMulLeft_add {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n)
    (G H : CliffordFunctionsOn Ω) :
    cliffordMulLeft a (G + H) = cliffordMulLeft a G + cliffordMulLeft a H := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  show cliffordCoordinateMap _ (UniformOnFun.toFun _ G y + UniformOnFun.toFun _ H y) =
    cliffordCoordinateMap _ (UniformOnFun.toFun _ G y) +
      cliffordCoordinateMap _ (UniformOnFun.toFun _ H y)
  exact map_add _ _ _

/-- `(a + b) G = a G + b G`. -/
theorem cliffordMulLeft_add_left {Ω : Set 𝔼} (a b : EuclideanCliffordAlgebra n)
    (G : CliffordFunctionsOn Ω) :
    cliffordMulLeft (a + b) G = cliffordMulLeft a G + cliffordMulLeft b G := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  rw [toFun_cliffordMulLeft, add_mul, map_add]
  rfl

/-- On the real scalars the left action is the real structure: `c G = c • G` for `c ∈ ℝ`. -/
theorem cliffordMulLeft_algebraMap {Ω : Set 𝔼} (c : ℝ) (G : CliffordFunctionsOn Ω) :
    cliffordMulLeft (algebraMap ℝ (EuclideanCliffordAlgebra n) c) G = c • G := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  rw [toFun_cliffordMulLeft, ← Algebra.smul_def, map_smul, LinearEquiv.apply_symm_apply]
  rfl

/-- **The left and right actions commute**: `(a G) b = a (G b)`, the bimodule law of
`Harm(Ω; A)` [BDS82, 16.1, p. 142]. -/
theorem cliffordMulLeft_cliffordMulRight {Ω : Set 𝔼} (a b : EuclideanCliffordAlgebra n)
    (G : CliffordFunctionsOn Ω) :
    cliffordMulRight b (cliffordMulLeft a G) = cliffordMulLeft a (cliffordMulRight b G) := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  rw [toFun_cliffordMulRight, toFun_cliffordMulLeft, toFun_cliffordMulLeft,
    toFun_cliffordMulRight, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, mul_assoc]

/-- **Left multiplication is uniformly continuous** for uniform convergence on compact subsets:
it acts on the values by a fixed linear map of the coordinates. -/
theorem uniformContinuous_cliffordMulLeft {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n) :
    UniformContinuous (cliffordMulLeft (Ω := Ω) a) :=
  UniformOnFun.postcomp_uniformContinuous
    (cliffordCoordinateMap (LinearMap.mulLeft ℝ a)).uniformContinuous

/-- **`M_(l)(Ω)` is a topological left `Cl_{0,n}`-module** [BDS82, 16.1, p. 142]: left
multiplication by a constant is a continuous map of the right monogenic functions to
themselves. -/
theorem continuous_cliffordMulLeft_rightMonogenic {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (a : EuclideanCliffordAlgebra n) :
    Continuous fun G : rightMonogenicFunctions Ω =>
      (⟨cliffordMulLeft a G, cliffordMulLeft_mem_rightMonogenicFunctions hΩ a G.2⟩ :
        rightMonogenicFunctions Ω) :=
  ((uniformContinuous_cliffordMulLeft a).continuous.comp continuous_subtype_val).subtype_mk _

/-! ### Reversion exchanges left and right monogenic functions -/

/-- **Grade reversion of a function on `Ω`**, in the coordinates: `(G~)(y) = (G(y))~`. -/
def cliffordReverseFun {Ω : Set 𝔼} (G : CliffordFunctionsOn Ω) : CliffordFunctionsOn Ω :=
  UniformOnFun.ofFun _ fun y =>
    cliffordCoordinateMap (CliffordAlgebra.reverse (Q := euclideanQuadraticForm n))
      (UniformOnFun.toFun _ G y)

/-- Reversion, read in the coordinates. -/
theorem cliffordCoordinateMap_reverse_apply (v : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMap (CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)) v =
      euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.reverse ((euclideanCliffordCoordinateEquiv n).symm v)) := by
  conv_lhs => rw [← LinearEquiv.apply_symm_apply (euclideanCliffordCoordinateEquiv n) v]
  rw [cliffordCoordinateMap_apply]

/-- The extension of `G~` by `0` is the reversion of the extension of `G`. -/
theorem cliffordExtension_cliffordReverseFun {Ω : Set 𝔼} (G : CliffordFunctionsOn Ω) :
    cliffordExtension (UniformOnFun.toFun _ (cliffordReverseFun G)) =
      smoothReverse (cliffordExtension (UniformOnFun.toFun _ G)) := by
  funext x
  simp only [smoothReverse]
  unfold cliffordExtension
  split_ifs
  · show (euclideanCliffordCoordinateEquiv n).symm (cliffordCoordinateMap _ _) = _
    rw [cliffordCoordinateMap_reverse_apply, LinearEquiv.symm_apply_apply]
  · simp

/-- Reversion is an involution. -/
theorem cliffordReverseFun_cliffordReverseFun {Ω : Set 𝔼} (G : CliffordFunctionsOn Ω) :
    cliffordReverseFun (cliffordReverseFun G) = G := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  show cliffordCoordinateMap _ (cliffordCoordinateMap _ (UniformOnFun.toFun _ G y)) = _
  rw [cliffordCoordinateMap_reverse_apply, cliffordCoordinateMap_reverse_apply,
    LinearEquiv.symm_apply_apply, CliffordAlgebra.reverse_reverse, LinearEquiv.apply_symm_apply]

/-- Reversion is uniformly continuous for uniform convergence on compact subsets. -/
theorem uniformContinuous_cliffordReverseFun {Ω : Set 𝔼} :
    UniformContinuous (cliffordReverseFun (Ω := Ω)) :=
  UniformOnFun.postcomp_uniformContinuous
    (cliffordCoordinateMap
      (CliffordAlgebra.reverse (Q := euclideanQuadraticForm n))).uniformContinuous

/-- Reversion of the extension keeps it `C²` on `Ω`. -/
theorem cliffordContDiffOn_cliffordReverseFun {Ω : Set 𝔼} {G : CliffordFunctionsOn Ω}
    (hG : CliffordContDiffOn 2 (cliffordExtension (UniformOnFun.toFun _ G))
      ((euclideanSpaceEquiv n).symm ⁻¹' Ω)) :
    CliffordContDiffOn 2 (cliffordExtension (UniformOnFun.toFun _ (cliffordReverseFun G)))
      ((euclideanSpaceEquiv n).symm ⁻¹' Ω) := by
  rw [cliffordExtension_cliffordReverseFun, CliffordContDiffOn,
    show smoothReverse (cliffordExtension (UniformOnFun.toFun _ G)) =
      fun x => CliffordAlgebra.reverse (cliffordExtension (UniformOnFun.toFun _ G) x) from rfl,
    cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap _).contDiff.comp_contDiffOn hG

/-- **Reversion takes monogenic functions to right monogenic ones**: `D_r (f~) = (D f)~`
(`reverse_smoothDirac_apply`). -/
theorem cliffordReverseFun_mem_rightMonogenicFunctions {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {G : CliffordFunctionsOn Ω} (hG : G ∈ monogenicFunctions Ω) :
    cliffordReverseFun G ∈ rightMonogenicFunctions Ω := by
  have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
  refine ⟨cliffordContDiffOn_cliffordReverseFun hG.1, fun x hx => ?_⟩
  have dG := (hG.1.contDiffAt (hΩ'.mem_nhds hx)).differentiableAt (by norm_num)
  rw [cliffordExtension_cliffordReverseFun, ← reverse_smoothDirac_apply dG, hG.2 hx]
  simp

/-- **Reversion takes right monogenic functions to monogenic ones**: `D (f~) = (D_r f)~`
(`smoothRightDirac_apply_eq_reverse`). -/
theorem cliffordReverseFun_mem_monogenicFunctions {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {G : CliffordFunctionsOn Ω} (hG : G ∈ rightMonogenicFunctions Ω) :
    cliffordReverseFun G ∈ monogenicFunctions Ω := by
  have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
  refine ⟨cliffordContDiffOn_cliffordReverseFun hG.1, fun x hx => ?_⟩
  have dG := (hG.1.contDiffAt (hΩ'.mem_nhds hx)).differentiableAt (by norm_num)
  have h := smoothRightDirac_apply_eq_reverse dG
  rw [hG.2 hx] at h
  rw [cliffordExtension_cliffordReverseFun]
  simpa using (congrArg CliffordAlgebra.reverse h).symm

/-- **`M_(l)(Ω)` is the reversion of `M(Ω)`** [BDS82, 16.1, p. 142; Chapter 3, p. 142, where
the passage to the right monogenic case is called straightforward]: `G` is right monogenic if and
only if `G~` is monogenic. -/
theorem rightMonogenicFunctions_eq_preimage {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    rightMonogenicFunctions Ω = cliffordReverseFun ⁻¹' monogenicFunctions Ω := by
  ext G
  refine ⟨cliffordReverseFun_mem_monogenicFunctions hΩ, fun hG => ?_⟩
  rw [← cliffordReverseFun_cliffordReverseFun G]
  exact cliffordReverseFun_mem_rightMonogenicFunctions hΩ hG

/-- **`M_(l)(Ω)` is closed**, `n ≥ 2`, for uniform convergence on compact subsets: the preimage
of the closed `M(Ω)` (`isClosed_monogenicFunctions`) under the continuous reversion. -/
theorem isClosed_rightMonogenicFunctions (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    IsClosed (rightMonogenicFunctions Ω) := by
  rw [rightMonogenicFunctions_eq_preimage hΩ]
  exact (isClosed_monogenicFunctions hn hΩ).preimage uniformContinuous_cliffordReverseFun.continuous

/-- **`M_(l)(Ω)` is complete**, `n ≥ 2`. -/
theorem completeSpace_rightMonogenicFunctions (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    CompleteSpace (rightMonogenicFunctions Ω) := by
  have := isClosed_rightMonogenicFunctions hn hΩ
  exact IsClosed.completeSpace_coe

end CliffordAnalysis

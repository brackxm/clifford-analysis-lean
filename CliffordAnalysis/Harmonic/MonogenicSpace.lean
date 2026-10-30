/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Harmonic.DerivativeConvergence

/-!
# The space of monogenic functions on an open set

The classical function-theoretic setting: the monogenic functions on an open `Ω ⊆ ℝⁿ` with the
topology of uniform convergence on compact subsets of `Ω`. Functions are taken on `Ω` itself,
with values in the Clifford coordinates (`CliffordFunctionsOn Ω`, mathlib's `UniformOnFun` for the
compact subsets of `Ω`), so the space is Hausdorff; monogenicity is that of the extension by `0`
(`cliffordExtension`), which only matters on `Ω`.

## Main results

* `monogenicSubmodule`, `coe_monogenicSubmodule` — the monogenic functions on an open `Ω` form a
  real subspace.
* `isClosed_monogenicFunctions` — **it is closed**, `n ≥ 2`: Weierstrass' theorem
  (`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn`) for nets, along `𝓝[M(Ω)] G`.
* `completeSpace_monogenicFunctions` — **it is complete**, as a closed subset of a complete space.
* `t2Space_cliffordFunctionsOn` — the topology is Hausdorff.
* `continuous_monogenicDerivative` — **differentiation is continuous**: every iterated directional
  derivative of every coordinate depends continuously on the function
  (`tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac` for nets).
* `tendstoLocallyUniformlyOn_cliffordExtension`, `tendsto_uniformOnFun_of_tendstoLocallyUniformlyOn`
  — the topology is that of locally uniform convergence.

## What is not here

Metrizability and Montel's theorem are `Harmonic/MonogenicMontel.lean`; local convexity and the
continuity of scalar multiplication on `M(Ω)`, which make it a Fréchet space, are
`Harmonic/MonogenicFrechet.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The compact subsets of `Ω`, the sets on which convergence is uniform. -/
def compactSubsets (Ω : Set 𝔼) : Set (Set Ω) := {K | IsCompact K}

/-- Functions on `Ω` with values in the Clifford coordinates, with the topology of uniform
convergence on compact subsets of `Ω`. -/
abbrev CliffordFunctionsOn (Ω : Set 𝔼) :=
  UniformOnFun Ω (EuclideanCliffordCoordinates n) (compactSubsets Ω)

open Classical in
/-- The Clifford-valued function on `EuclideanPoint n` with coordinates `G` on `Ω`, extended by `0`. -/
def cliffordExtension {Ω : Set 𝔼} (G : Ω → EuclideanCliffordCoordinates n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => if h : (euclideanSpaceEquiv n).symm x ∈ Ω then
    (euclideanCliffordCoordinateEquiv n).symm (G ⟨_, h⟩) else 0

/-- On `Ω` the extension has the coordinates `G`. -/
theorem cliffordCoordinatesL2_cliffordExtension {Ω : Set 𝔼} (G : Ω → EuclideanCliffordCoordinates n)
    {y : 𝔼} (hy : y ∈ Ω) :
    cliffordCoordinatesL2 (cliffordExtension G) y = G ⟨y, hy⟩ := by
  have h : (euclideanSpaceEquiv n).symm (euclideanSpaceEquiv n y) ∈ Ω := by simpa using hy
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, cliffordExtension, h, dite_true,
    LinearEquiv.apply_symm_apply]
  congr 1

/-- **The monogenic functions on `Ω`**: the `G` whose extension is `C²` with `D = 0` on `Ω`. -/
def monogenicFunctions (Ω : Set 𝔼) : Set (CliffordFunctionsOn Ω) :=
  {G | CliffordContDiffOn 2 (cliffordExtension (UniformOnFun.toFun _ G))
      ((euclideanSpaceEquiv n).symm ⁻¹' Ω) ∧
    Set.EqOn (smoothDirac (cliffordExtension (UniformOnFun.toFun _ G))) 0
      ((euclideanSpaceEquiv n).symm ⁻¹' Ω)}

/-- Convergence on compact subsets of `Ω` is locally uniform convergence of the extensions. -/
theorem tendstoLocallyUniformlyOn_cliffordExtension {Ω : Set 𝔼} (hΩ : IsOpen Ω) {ι : Type*}
    {l : Filter ι} {F : ι → CliffordFunctionsOn Ω} {G : CliffordFunctionsOn Ω}
    (h : Tendsto F l (𝓝 G)) :
    TendstoLocallyUniformlyOn (fun i => cliffordCoordinatesL2 (cliffordExtension (UniformOnFun.toFun _ (F i))))
      (cliffordCoordinatesL2 (cliffordExtension (UniformOnFun.toFun _ G))) l
      (euclideanSpaceEquiv n ⁻¹' ((euclideanSpaceEquiv n).symm ⁻¹' Ω)) := by
  have hpre : euclideanSpaceEquiv n ⁻¹' ((euclideanSpaceEquiv n).symm ⁻¹' Ω) = Ω := by
    ext y; simp
  rw [hpre, tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
  intro K hKΩ hK
  have hK' : IsCompact ((Subtype.val : Ω → 𝔼) ⁻¹' K) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset (by simpa using hKΩ)]
    exact hK
  have hu := (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 h) _ hK'
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with i hi y hy
  rw [cliffordCoordinatesL2_cliffordExtension _ (hKΩ hy), cliffordCoordinatesL2_cliffordExtension _ (hKΩ hy)]
  exact hi ⟨y, hKΩ hy⟩ hy

/-- **The monogenic functions form a closed set** for the topology of uniform convergence on
compact subsets of `Ω`, `n ≥ 2`: Weierstrass' theorem, for nets. -/
theorem isClosed_monogenicFunctions (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    IsClosed (monogenicFunctions Ω) := by
  refine isClosed_of_closure_subset fun G hG => ?_
  have hne : (𝓝[monogenicFunctions Ω] G).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hG
  have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) := hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
  exact smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn hn hΩ' (l := 𝓝[monogenicFunctions Ω] G)
    (F := fun H : CliffordFunctionsOn Ω => cliffordExtension (UniformOnFun.toFun _ H))
    (eventually_nhdsWithin_of_forall fun H hH => hH)
    (tendstoLocallyUniformlyOn_cliffordExtension hΩ (F := id) nhdsWithin_le_nhds)

/-- **The monogenic functions form a complete space**, `n ≥ 2`. -/
theorem completeSpace_monogenicFunctions (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    CompleteSpace (monogenicFunctions Ω) := by
  have := isClosed_monogenicFunctions hn hΩ
  exact IsClosed.completeSpace_coe

/-- Points are compact, so the topology is Hausdorff. -/
instance t2Space_cliffordFunctionsOn (Ω : Set 𝔼) : T2Space (CliffordFunctionsOn Ω) :=
  UniformOnFun.t2Space_of_covering (Set.eq_univ_of_forall fun x =>
    Set.mem_sUnion.2 ⟨{x}, isCompact_singleton, rfl⟩)

/-- Locally uniform convergence on `Ω`, read as convergence in the topology of uniform convergence
on compact subsets of `Ω`. -/
theorem tendsto_uniformOnFun_of_tendstoLocallyUniformlyOn {Ω : Set 𝔼} {E : Type*}
    [PseudoMetricSpace E] {ι : Type*} {l : Filter ι} {F : ι → 𝔼 → E} {f : 𝔼 → E}
    (h : TendstoLocallyUniformlyOn F f l Ω) (hΩ : IsOpen Ω) :
    Tendsto (fun i => UniformOnFun.ofFun (compactSubsets Ω) (fun y : Ω => F i y)) l
      (𝓝 (UniformOnFun.ofFun (compactSubsets Ω) (fun y : Ω => f y))) := by
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro K hK
  have hK' : IsCompact ((Subtype.val : Ω → 𝔼) '' K) := Subtype.isCompact_iff.1 hK
  have hu := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 h) _
    (by rintro _ ⟨y, -, rfl⟩; exact y.2) hK'
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with i hi y hy
  exact hi y ⟨y, hy, rfl⟩

/-- The coordinate `s` of `∂_{v₁} ⋯ ∂_{vₘ} G` on `Ω`, for `G` monogenic. -/
def monogenicDerivative (Ω : Set 𝔼) (s : Finset (Fin n)) (vs : List 𝔼) :
    monogenicFunctions Ω → UniformOnFun Ω ℝ (compactSubsets Ω) :=
  fun G => UniformOnFun.ofFun _ fun y : Ω =>
    iteratedDirDeriv vs (fun x => cliffordCoordinatesL2 (cliffordExtension (UniformOnFun.toFun _ G.1)) x s) y

/-- **Differentiation is continuous on the monogenic functions**, `n ≥ 2`: every iterated
directional derivative of every coordinate depends continuously on `G` for the topology of
uniform convergence on compact subsets — the derivatives converge with the functions. -/
theorem continuous_monogenicDerivative (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (s : Finset (Fin n)) (vs : List 𝔼) : Continuous (monogenicDerivative Ω s vs) := by
  rw [continuous_iff_continuousAt]
  intro G₀
  have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
  have hpre : euclideanSpaceEquiv n ⁻¹' ((euclideanSpaceEquiv n).symm ⁻¹' Ω) = Ω := by
    ext y; simp
  have hlim := tendstoLocallyUniformlyOn_cliffordExtension hΩ
    (F := fun G : monogenicFunctions Ω => G.1) (l := 𝓝 G₀) continuous_subtype_val.continuousAt
  have hd := tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac hn hΩ' (l := 𝓝 G₀)
    (F := fun G : monogenicFunctions Ω => cliffordExtension (UniformOnFun.toFun _ G.1))
    (Eventually.of_forall fun G => G.2) hlim s vs
  rw [hpre] at hd
  exact tendsto_uniformOnFun_of_tendstoLocallyUniformlyOn hd hΩ

/-! ### The subspace -/

/-- The extension is additive. -/
theorem cliffordExtension_add {Ω : Set 𝔼} (G H : Ω → EuclideanCliffordCoordinates n) :
    cliffordExtension (G + H) = fun x => cliffordExtension G x + cliffordExtension H x := by
  funext x
  unfold cliffordExtension
  split_ifs <;> simp [map_add]

/-- The extension is real-homogeneous. -/
theorem cliffordExtension_smul {Ω : Set 𝔼} (c : ℝ) (G : Ω → EuclideanCliffordCoordinates n) :
    cliffordExtension (c • G) = fun x => c • cliffordExtension G x := by
  funext x
  unfold cliffordExtension
  split_ifs <;> simp [map_smul]

/-- The extension of `0` is `0`. -/
theorem cliffordExtension_zero {Ω : Set 𝔼} :
    cliffordExtension (0 : Ω → EuclideanCliffordCoordinates n) = 0 := by
  funext x
  unfold cliffordExtension
  split_ifs <;> simp

/-- `D (c f) = c D f` at a point where the coordinates are differentiable. -/
theorem smoothDirac_const_smul_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) (c : ℝ) :
    smoothDirac (fun y => c • f y) x = c • smoothDirac f x := by
  simp only [smoothDirac, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => c • f y) = fun y => (c • LinearMap.id : EuclideanCliffordAlgebra n →ₗ[ℝ] _) (f y)
    from rfl, smoothPartial_comp_linearMap_apply i _ hf]
  simp

/-- **The monogenic functions on an open `Ω` form a closed subspace** of the functions on `Ω`
(`isClosed_monogenicFunctions`), complete (`completeSpace_monogenicFunctions`) and Hausdorff. -/
def monogenicSubmodule {Ω : Set 𝔼} (hΩ : IsOpen Ω) : Submodule ℝ (CliffordFunctionsOn Ω) where
  carrier := monogenicFunctions Ω
  zero_mem' := by
    have h0 : cliffordExtension (UniformOnFun.toFun (compactSubsets Ω)
        (0 : CliffordFunctionsOn Ω)) = 0 := cliffordExtension_zero
    refine ⟨?_, ?_⟩
    · rw [h0]
      have : cliffordCoordinates (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = fun _ => 0 := by
        funext x; simp [cliffordCoordinates]
      rw [CliffordContDiffOn, this]
      exact contDiffOn_const
    · rw [h0, smoothDirac_zero]
      exact fun _ _ => rfl
  add_mem' := by
    intro G H hG hH
    have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
      hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
    have he : cliffordExtension (UniformOnFun.toFun (compactSubsets Ω) (G + H)) =
        fun x => cliffordExtension (UniformOnFun.toFun _ G) x +
          cliffordExtension (UniformOnFun.toFun _ H) x := cliffordExtension_add _ _
    refine ⟨?_, fun x hx => ?_⟩
    · rw [he, CliffordContDiffOn, cliffordCoordinates_add]
      exact hG.1.add hH.1
    · have dG := (hG.1.contDiffAt (hΩ'.mem_nhds hx)).differentiableAt (by norm_num)
      have dH := (hH.1.contDiffAt (hΩ'.mem_nhds hx)).differentiableAt (by norm_num)
      rw [he, smoothDirac_add_apply dG dH, hG.2 hx, hH.2 hx]
      simp
  smul_mem' := by
    intro c G hG
    have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
      hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
    have he : cliffordExtension (UniformOnFun.toFun (compactSubsets Ω) (c • G)) =
        fun x => c • cliffordExtension (UniformOnFun.toFun _ G) x := cliffordExtension_smul _ _
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : cliffordCoordinates (fun x => c • cliffordExtension (UniformOnFun.toFun _ G) x) =
          c • cliffordCoordinates (cliffordExtension (UniformOnFun.toFun _ G)) := by
        funext x; simp [cliffordCoordinates]
      rw [he, CliffordContDiffOn, hc]
      exact hG.1.const_smul c
    · have dG := (hG.1.contDiffAt (hΩ'.mem_nhds hx)).differentiableAt (by norm_num)
      rw [he, smoothDirac_const_smul_apply dG, hG.2 hx]
      simp

/-- The subspace is the set `monogenicFunctions Ω`; true by `rfl`. -/
theorem coe_monogenicSubmodule {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    (monogenicSubmodule hΩ : Set (CliffordFunctionsOn Ω)) = monogenicFunctions Ω :=
  rfl

end CliffordAnalysis

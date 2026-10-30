/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Harmonic.MonogenicMontel
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The space of monogenic functions is a Fréchet space

The last steps for `M(Ω)` (`Harmonic/MonogenicSpace.lean`, `Harmonic/MonogenicMontel.lean`): the
topology of uniform convergence on compact subsets is locally convex, and scalar multiplication is
continuous on `M(Ω)` because monogenic functions are bounded on compacts.

## Main results

* `locallyConvexSpace_cliffordFunctionsOn` — the functions on `Ω` with uniform convergence on
  compacts are locally convex (`{f | f(K) ⊆ V}` with `V` convex form a basis at `0`).
* `continuous_toFun_of_mem_monogenicFunctions` — monogenic functions are continuous on `Ω`.
* `continuousSMul_monogenicSubmodule`, `locallyConvexSpace_monogenicSubmodule` — `M(Ω)` is a
  locally convex topological vector space.
* `isFrechet_monogenicSubmodule` — **`M(Ω)` is a Fréchet space**, `n ≥ 2`: a complete, metrizable,
  locally convex topological vector space. mathlib has no Fréchet-space class; the theorem states
  the conjunction.
* `isSeparable_monogenicFunctions`, `secondCountableTopology_monogenicSubmodule` — **`M(Ω)` is separable**, for every
  open `Ω` [BDS82, 18.16]: it lies in the image of `C(Ω, Cl_{0,n})`, second countable (mathlib's
  `ContinuousMap.instSecondCountableTopology`); with metrizability, second countable.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The compact subsets of `Ω` are directed by inclusion. -/
theorem directedOn_compactSubsets (Ω : Set 𝔼) : DirectedOn (· ⊆ ·) (compactSubsets Ω) :=
  fun K hK L hL => ⟨K ∪ L, hK.union hL, Set.subset_union_left, Set.subset_union_right⟩

/-- **The functions on `Ω` with uniform convergence on compacts are locally convex**: a basis of
neighbourhoods of `0` is `{f | f(K) ⊆ V}`, `K` compact, `V` a convex neighbourhood of `0`. -/
theorem locallyConvexSpace_cliffordFunctionsOn (Ω : Set 𝔼) :
    LocallyConvexSpace ℝ (CliffordFunctionsOn Ω) := by
  apply LocallyConvexSpace.ofBasisZero _ _ _ _
    (UniformOnFun.hasBasis_nhds_zero_of_basis (compactSubsets Ω) ⟨∅, isCompact_empty⟩
      (directedOn_compactSubsets Ω) (LocallyConvexSpace.convex_basis_zero ℝ _))
  rintro ⟨K, V⟩ ⟨-, -, hV⟩ f hf g hg a b ha hb hab x hx
  exact hV (hf x hx) (hg x hx) ha hb hab

/-- A monogenic function is continuous on `Ω`. -/
theorem continuous_toFun_of_mem_monogenicFunctions {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {G : CliffordFunctionsOn Ω} (hG : G ∈ monogenicFunctions Ω) :
    Continuous (UniformOnFun.toFun _ G) := by
  refine continuous_pi fun s => ?_
  have h := (harmonicOnNhd_cliffordExtension hΩ hG s).continuousOn.comp_continuous
    continuous_subtype_val (fun y => y.2)
  refine h.congr fun y => ?_
  simp only [Function.comp_apply, cliffordCoordinatesL2_cliffordExtension _ y.2]

/-- **Scalar multiplication is continuous on `M(Ω)`**: every monogenic function is bounded on
compacts. -/
instance continuousSMul_monogenicSubmodule {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    ContinuousSMul ℝ (monogenicSubmodule hΩ) :=
  UniformOnFun.continuousSMul_submodule_of_image_bounded ℝ Ω (EuclideanCliffordCoordinates n)
    (monogenicSubmodule hΩ) fun _ hu _ hK => (NormedSpace.isVonNBounded_iff ℝ).2
      ((hK.image (continuous_toFun_of_mem_monogenicFunctions hΩ hu)).isBounded)

/-- `M(Ω)` is locally convex. -/
instance locallyConvexSpace_monogenicSubmodule {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    LocallyConvexSpace ℝ (monogenicSubmodule hΩ) := by
  have := locallyConvexSpace_cliffordFunctionsOn Ω
  exact LocallyConvexSpace.induced (monogenicSubmodule hΩ).subtype

/-- **The monogenic functions on an open `Ω` form a Fréchet space**, `n ≥ 2`: a complete,
metrizable, locally convex topological vector space for uniform convergence on compact subsets. -/
theorem isFrechet_monogenicSubmodule (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    IsTopologicalAddGroup (monogenicSubmodule hΩ) ∧ ContinuousSMul ℝ (monogenicSubmodule hΩ) ∧
      LocallyConvexSpace ℝ (monogenicSubmodule hΩ) ∧
      TopologicalSpace.MetrizableSpace (monogenicSubmodule hΩ) ∧
      CompleteSpace (monogenicSubmodule hΩ) := by
  have := metrizableSpace_cliffordFunctionsOn hΩ
  refine ⟨inferInstance, inferInstance, inferInstance,
    Topology.IsEmbedding.subtypeVal.metrizableSpace, ?_⟩
  exact completeSpace_monogenicFunctions hn hΩ

/-- **`M(Ω)` is separable** [BDS82, 18.16, p. 157], for every open `Ω`: monogenic functions are continuous on `Ω`
(`continuous_toFun_of_mem_monogenicFunctions`), and `C(Ω, Cl_{0,n})` with the compact-open topology, which is that of
uniform convergence on compacts, is second countable, `Ω` being locally compact and second countable. The source asks
`ℝⁿ ∖ Ω` to be connected, or `Ω` simply connected, and derives separability from the density of the polynomials. -/
theorem isSeparable_monogenicFunctions {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    TopologicalSpace.IsSeparable (monogenicFunctions Ω) := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  have hT : Continuous fun g : C(Ω, EuclideanCliffordCoordinates n) =>
      (UniformOnFun.ofFun (compactSubsets Ω) g : CliffordFunctionsOn Ω) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous.continuous
  refine ((TopologicalSpace.isSeparable_univ_iff.2 inferInstance).image hT).mono fun G hG => ?_
  exact ⟨⟨_, continuous_toFun_of_mem_monogenicFunctions hΩ hG⟩, Set.mem_univ _, rfl⟩

/-- **`M(Ω)` is second countable**: separable and metrizable. -/
theorem secondCountableTopology_monogenicSubmodule {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    SecondCountableTopology (monogenicSubmodule hΩ) := by
  have := metrizableSpace_cliffordFunctionsOn hΩ
  have : TopologicalSpace.SeparableSpace (monogenicFunctions Ω) :=
    (isSeparable_monogenicFunctions hΩ).separableSpace
  have : TopologicalSpace.SeparableSpace (monogenicSubmodule hΩ) := this
  have := isCountablyGenerated_uniformity_cliffordFunctionsOn hΩ
  have : (uniformity (monogenicSubmodule hΩ)).IsCountablyGenerated := by
    rw [uniformity_subtype]
    infer_instance
  exact UniformSpace.secondCountable_of_separable _

end CliffordAnalysis

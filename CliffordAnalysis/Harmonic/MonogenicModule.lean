/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Harmonic.MonogenicFrechet
public import CliffordAnalysis.Smooth.RightDirac

/-!
# The right Clifford module of monogenic functions, and Montel's theorem as an equivalence

The structure the source puts on the space `M(Ω)` of monogenic functions on an open `Ω ⊆ ℝⁿ`
(`Harmonic/MonogenicSpace.lean`) beyond its real Fréchet structure [BDS82, 16.1–16.3,
pp. 142–143]: `M(Ω)` is a *unitary right `Cl_{0,n}`-module* — right multiplication by a constant
keeps a function monogenic, `D (f a) = (D f) a` — the action is continuous, `M(Ω)` lies in the
harmonic functions and is closed there, and Montel's theorem is the equivalence "compact if and
only if closed and bounded".

## Main results

* `cliffordMulRight`, `toFun_cliffordMulRight` — right multiplication `G ↦ G a` of functions on `Ω`
  by a constant `a ∈ Cl_{0,n}`, in the coordinates.
* `cliffordMulRight_mem_monogenicFunctions` — **`M(Ω)` is closed under right multiplication by
  constants** [BDS82, 16.1, p. 142], so it is a right `Cl_{0,n}`-module;
  `cliffordMulRight_one`, `cliffordMulRight_mul`, `cliffordMulRight_add`,
  `cliffordMulRight_add_left`, `cliffordMulRight_algebraMap` — the unitary right module axioms
  and the compatibility with the real structure.
* `uniformContinuous_cliffordMulRight`, `continuous_cliffordMulRight_monogenic` — the action of
  each `a` is uniformly continuous, so `M(Ω)` is a right Fréchet `Cl_{0,n}`-module, `n ≥ 2`, with
  `isFrechet_monogenicSubmodule` [BDS82, 16.2, p. 143].
* `harmonicFunctions`, `monogenicFunctions_subset_harmonicFunctions`,
  `isClosed_monogenicFunctions_in_harmonicFunctions` — **`M(Ω)` is a closed subset of
  `Harm(Ω; Cl_{0,n})`** [BDS82, 16.1, p. 142; 16.2, p. 143], `n ≥ 2`, the harmonic functions
  taken coordinatewise, as the source's decomposition `Harm(Ω; A) = ⊕_A Harm(Ω; ℝ)`.
* `bounded_of_isCompact`, `isCompact_iff_isClosed_and_bounded` — **Montel's theorem**
  [BDS82, 16.3, p. 143], `n ≥ 2`: a subset of `M(Ω)` is compact if and only if it is closed and
  bounded on every compact subset of `Ω`. The direction "closed and bounded ⇒ compact" is
  `isCompact_closure_of_bounded` (`Harmonic/MonogenicMontel.lean`); the converse is here.

## What is not here

The mirror image `M_(l)(Ω; A)` of right monogenic functions, a left module, and the Schwartz
property of 16.1 are in `Harmonic/MonogenicSchwartz.lean`. "Bounded" is read as bounded on every
compact subset of `Ω` — the boundedness of every seminorm `sup_K ‖·‖` — not through
`Bornology.IsVonNBounded`. The spaces `P_(r)` of 16.4 as a module are not formalized; the density of
16.5 is `exists_polynomialMonogenic_norm_sub_lt_of_entire` (`Harmonic/SphericalExpansion.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Right multiplication by a constant -/

/-- Right multiplication by `a`, read in the coordinates. -/
theorem cliffordCoordinateMap_mulRight_apply (a : EuclideanCliffordAlgebra n)
    (v : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMap (LinearMap.mulRight ℝ a) v =
      euclideanCliffordCoordinateEquiv n ((euclideanCliffordCoordinateEquiv n).symm v * a) := by
  conv_lhs => rw [← LinearEquiv.apply_symm_apply (euclideanCliffordCoordinateEquiv n) v]
  rw [cliffordCoordinateMap_apply]
  rfl

/-- **Right multiplication by a constant** `a ∈ Cl_{0,n}` of a function on `Ω`, in the
coordinates: `(G a)(y) = G(y) a` [BDS82, 16.1, p. 142]. -/
def cliffordMulRight {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n) (G : CliffordFunctionsOn Ω) :
    CliffordFunctionsOn Ω :=
  UniformOnFun.ofFun _ fun y =>
    cliffordCoordinateMap (LinearMap.mulRight ℝ a) (UniformOnFun.toFun _ G y)

/-- The values of `G a`. -/
theorem toFun_cliffordMulRight {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n)
    (G : CliffordFunctionsOn Ω) (y : Ω) :
    UniformOnFun.toFun _ (cliffordMulRight a G) y =
      euclideanCliffordCoordinateEquiv n
        ((euclideanCliffordCoordinateEquiv n).symm (UniformOnFun.toFun _ G y) * a) :=
  cliffordCoordinateMap_mulRight_apply a _

/-- The extension of `G a` by `0` is the extension of `G` multiplied by `a`. -/
theorem cliffordExtension_mulRight {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n)
    (G : Ω → EuclideanCliffordCoordinates n) :
    cliffordExtension (fun y => cliffordCoordinateMap (LinearMap.mulRight ℝ a) (G y)) =
      fun x => cliffordExtension G x * a := by
  funext x
  unfold cliffordExtension
  split_ifs
  · dsimp only
    rw [cliffordCoordinateMap_mulRight_apply, LinearEquiv.symm_apply_apply]
  · simp

/-- **The monogenic functions are a right `Cl_{0,n}`-module** [BDS82, 16.1, p. 142]: for `G`
monogenic on an open `Ω` and a constant `a`, `G a` is monogenic, `D (f a) = (D f) a`
(`smoothDirac_mul_const_apply`). -/
theorem cliffordMulRight_mem_monogenicFunctions {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (a : EuclideanCliffordAlgebra n) {G : CliffordFunctionsOn Ω}
    (hG : G ∈ monogenicFunctions Ω) : cliffordMulRight a G ∈ monogenicFunctions Ω := by
  have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
  have he : cliffordExtension (UniformOnFun.toFun (compactSubsets Ω) (cliffordMulRight a G)) =
      fun x => cliffordExtension (UniformOnFun.toFun _ G) x * a :=
    cliffordExtension_mulRight a _
  refine ⟨?_, fun x hx => ?_⟩
  · rw [he, CliffordContDiffOn,
      show (fun x => cliffordExtension (UniformOnFun.toFun _ G) x * a) =
        fun x => LinearMap.mulRight ℝ a (cliffordExtension (UniformOnFun.toFun _ G) x) from rfl,
      cliffordCoordinates_comp_linearMap]
    exact (cliffordCoordinateMap _).contDiff.comp_contDiffOn hG.1
  · have dG := (hG.1.contDiffAt (hΩ'.mem_nhds hx)).differentiableAt (by norm_num)
    rw [he, smoothDirac_mul_const_apply dG, hG.2 hx]
    simp

/-- The module is unitary: `G 1 = G` [BDS82, 16.1, p. 142]. -/
theorem cliffordMulRight_one {Ω : Set 𝔼} (G : CliffordFunctionsOn Ω) :
    cliffordMulRight 1 G = G := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  rw [toFun_cliffordMulRight, mul_one, LinearEquiv.apply_symm_apply]

/-- `(G a) b = G (a b)`: a right action [BDS82, 16.1, p. 142]. -/
theorem cliffordMulRight_mul {Ω : Set 𝔼} (a b : EuclideanCliffordAlgebra n)
    (G : CliffordFunctionsOn Ω) :
    cliffordMulRight b (cliffordMulRight a G) = cliffordMulRight (a * b) G := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  rw [toFun_cliffordMulRight, toFun_cliffordMulRight, toFun_cliffordMulRight,
    LinearEquiv.symm_apply_apply, mul_assoc]

/-- `(G + H) a = G a + H a`. -/
theorem cliffordMulRight_add {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n)
    (G H : CliffordFunctionsOn Ω) :
    cliffordMulRight a (G + H) = cliffordMulRight a G + cliffordMulRight a H := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  show cliffordCoordinateMap _ (UniformOnFun.toFun _ G y + UniformOnFun.toFun _ H y) =
    cliffordCoordinateMap _ (UniformOnFun.toFun _ G y) +
      cliffordCoordinateMap _ (UniformOnFun.toFun _ H y)
  exact map_add _ _ _

/-- `G (a + b) = G a + G b`. -/
theorem cliffordMulRight_add_left {Ω : Set 𝔼} (a b : EuclideanCliffordAlgebra n)
    (G : CliffordFunctionsOn Ω) :
    cliffordMulRight (a + b) G = cliffordMulRight a G + cliffordMulRight b G := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  rw [toFun_cliffordMulRight, mul_add, map_add]
  rfl

/-- On the real scalars the right action is the real structure: `G c = c G` for `c ∈ ℝ`. -/
theorem cliffordMulRight_algebraMap {Ω : Set 𝔼} (c : ℝ) (G : CliffordFunctionsOn Ω) :
    cliffordMulRight (algebraMap ℝ (EuclideanCliffordAlgebra n) c) G = c • G := by
  refine (UniformOnFun.toFun (compactSubsets Ω)).injective (funext fun y => ?_)
  rw [toFun_cliffordMulRight, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
    LinearEquiv.apply_symm_apply]
  rfl

/-- **Right multiplication is uniformly continuous** for uniform convergence on compact subsets:
it acts on the values by a fixed linear map of the coordinates. -/
theorem uniformContinuous_cliffordMulRight {Ω : Set 𝔼} (a : EuclideanCliffordAlgebra n) :
    UniformContinuous (cliffordMulRight (Ω := Ω) a) :=
  UniformOnFun.postcomp_uniformContinuous
    (cliffordCoordinateMap (LinearMap.mulRight ℝ a)).uniformContinuous

/-- **`M(Ω)` is a topological right `Cl_{0,n}`-module** [BDS82, 16.2, p. 143]: right multiplication
by a constant is a continuous map of `M(Ω)` to itself; with `isFrechet_monogenicSubmodule`, a right
Fréchet `Cl_{0,n}`-module for `n ≥ 2`. -/
theorem continuous_cliffordMulRight_monogenic {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (a : EuclideanCliffordAlgebra n) :
    Continuous fun G : monogenicFunctions Ω =>
      (⟨cliffordMulRight a G, cliffordMulRight_mem_monogenicFunctions hΩ a G.2⟩ :
        monogenicFunctions Ω) :=
  ((uniformContinuous_cliffordMulRight a).continuous.comp continuous_subtype_val).subtype_mk _

/-! ### `M(Ω)` in the harmonic functions -/

/-- **The harmonic functions on `Ω`**, `Harm(Ω; Cl_{0,n})` [BDS82, 16.1, p. 142]: the `G` whose
coordinates are harmonic on `Ω` — the source's decomposition `Harm(Ω; A) = ⊕_A Harm(Ω; ℝ)` of the
real vector space, taken as the definition. -/
def harmonicFunctions (Ω : Set 𝔼) : Set (CliffordFunctionsOn Ω) :=
  {G | ∀ s : Finset (Fin n), InnerProductSpace.HarmonicOnNhd
    (fun z => cliffordCoordinatesL2 (cliffordExtension (UniformOnFun.toFun _ G)) z s) Ω}

/-- **`M(Ω) ⊆ Harm(Ω; Cl_{0,n})`** [BDS82, 16.1, p. 142]: the coordinates of a monogenic function
are harmonic (`harmonicOnNhd_cliffordExtension`). -/
theorem monogenicFunctions_subset_harmonicFunctions {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  fun _ hG s => harmonicOnNhd_cliffordExtension hΩ hG s

/-- **`M(Ω)` is closed in `Harm(Ω; Cl_{0,n})`** [BDS82, 16.2, p. 143], `n ≥ 2`, for the topology
of uniform convergence on compact subsets: it is closed in all functions on `Ω`
(`isClosed_monogenicFunctions`). -/
theorem isClosed_monogenicFunctions_in_harmonicFunctions (hn : 2 ≤ n) {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) :
    IsClosed ((↑) ⁻¹' monogenicFunctions Ω : Set (harmonicFunctions Ω)) :=
  (isClosed_monogenicFunctions hn hΩ).preimage continuous_subtype_val

/-! ### Montel's theorem as an equivalence -/

/-- **A compact set of monogenic functions is bounded** on every compact subset of `Ω`
[BDS82, 16.3, p. 143], for every `n`: finitely many neighbourhoods `sup_K dist(G, ·) < 1` cover
it, and each of their centres, continuous on `Ω`, is bounded on `K`. -/
theorem bounded_of_isCompact {Ω : Set 𝔼} (hΩ : IsOpen Ω) {S : Set (monogenicFunctions Ω)}
    (hS : IsCompact S) :
    ∀ K ∈ compactSubsets Ω, ∃ M, ∀ G ∈ S, ∀ x ∈ K,
      ‖UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) x‖ ≤ M := by
  intro K hK
  have hU : ∀ G : monogenicFunctions Ω,
      {H : monogenicFunctions Ω | ∀ x ∈ K,
        (UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) x,
          UniformOnFun.toFun _ (H : CliffordFunctionsOn Ω) x) ∈ {p | dist p.1 p.2 < 1}} ∈ 𝓝 G :=
    fun G => continuous_subtype_val.continuousAt.preimage_mem_nhds
      (UniformOnFun.gen_mem_nhds (𝔖 := compactSubsets Ω) (f := (G : CliffordFunctionsOn Ω))
        (hs := hK) (hV := Metric.dist_mem_uniformity one_pos))
  obtain ⟨t, -, hcover⟩ := hS.elim_nhds_subcover _ fun G _ => hU G
  have hb : ∀ G : monogenicFunctions Ω, ∃ C, ∀ x ∈ K,
      ‖UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) x‖ ≤ C := fun G =>
    (show IsCompact K from hK).exists_bound_of_continuousOn
      (continuous_toFun_of_mem_monogenicFunctions hΩ G.2).continuousOn
  choose C hC using hb
  refine ⟨∑ G ∈ t, |C G| + 1, fun H hH x hx => ?_⟩
  obtain ⟨G, hGt, hHG⟩ := Set.mem_iUnion₂.1 (hcover hH)
  have h1 : ‖UniformOnFun.toFun _ (H : CliffordFunctionsOn Ω) x -
      UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) x‖ < 1 := by
    rw [← dist_eq_norm']
    exact hHG x hx
  have h2 : C G ≤ ∑ G ∈ t, |C G| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun G => |C G|) (fun _ _ => abs_nonneg _) hGt)
  linarith [norm_sub_norm_le (UniformOnFun.toFun _ (H : CliffordFunctionsOn Ω) x)
    (UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) x), hC G x hx]

/-- **Montel's theorem** [BDS82, 16.3, p. 143], `n ≥ 2`: a set of monogenic functions on an open
`Ω` is compact in `M(Ω)` if and only if it is closed and bounded on every compact subset of `Ω`.
The forward direction is `bounded_of_isCompact` and Hausdorffness; the converse is
`isCompact_closure_of_bounded`. -/
theorem isCompact_iff_isClosed_and_bounded (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {S : Set (monogenicFunctions Ω)} :
    IsCompact S ↔ IsClosed S ∧ ∀ K ∈ compactSubsets Ω, ∃ M, ∀ G ∈ S, ∀ x ∈ K,
      ‖UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) x‖ ≤ M := by
  refine ⟨fun hS => ⟨hS.isClosed, bounded_of_isCompact hΩ hS⟩, fun ⟨hc, hb⟩ => ?_⟩
  have h := isCompact_closure_of_bounded hn hΩ hb
  rwa [hc.closure_eq] at h

end CliffordAnalysis

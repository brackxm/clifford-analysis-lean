/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorHardyHalfSpace

/-!
# Conjugate harmonics of `ℂ^{(r)}_m`-valued harmonic functions in `Harm²(ℝ₊^{m+1})`

[BDDeS12, Proposition 3], "if", for a given harmonic function: if
`U ∈ Harm²(ℝ₊^{m+1}; ℂ^{(r)}_m)` (`IsHarmonicHardyHS`) has `L²` boundary value `u` with
`H⁺[u] = 0`, then `U` has a conjugate harmonic `ē₀V`, `V ∈ Harm²(ℝ₊^{m+1}; ℂ^{(r−1)}_m)`, with
`U + ē₀V ∈ H²(ℝ₊^{m+1})` (`exists_conjugate_of_hilbertPlusL2_eq_zero`).

By the `L²` Poisson representation of harmonic functions on the half space
(`ClassicalAnalysis/HalfSpace/HarmonicRepresentation.lean`), `U = P[u]`; the conjugate is
`V = P[H[u]]`, harmonic as a Poisson extension (`isHarmonicHardyHS_poissonL2`), and
`P[u] + ē₀P[H[u]] ∈ H²(ℝ₊^{m+1})` with `P[H[u]]` `ℂ^{(r−1)}_m`-valued by `conjugate_of_mem_plusL2`.
The converse, "only if", is `hilbertPlusL2_eq_zero_of_conjugate`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter Topology FourierTransform

namespace CliffordAnalysis

variable {m : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (m + 1)

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

local notation "L2" => Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

/-- **The Poisson transform of `g ∈ L²` is harmonic**, in `Harm²(ℝ₊^{m+1})`, and `L`-valued when
it is so on the half space. -/
theorem isHarmonicHardyHS_poissonL2 {L : Module.End ℝ Cl} (g : L2)
    (hL : ∀ q : 𝔼 × ℝ, 0 < q.2 → cliffordLift m L (poissonL2 m g q) = poissonL2 m g q) :
    IsHarmonicHardyHS L (poissonL2 m g) := by
  have hG := Lp.memLp (𝓕 g : L2)
  have he : ∀ q : 𝔼 × ℝ, 0 < q.2 →
      halfSpaceExt ((𝓕 g : L2) : 𝔼 → CliffordC m) q = poissonL2 m g q :=
    fun q hq => (poissonL2_eq_halfSpaceExt g hq).symm
  refine ⟨(contDiffOn_two_halfSpaceExt hG.halfSpaceSymbol).congr fun q hq => (he q hq).symm, fun q hq => ?_, hL,
    fun z hz => (memLp_halfSpaceExt hG hz).ae_eq (ae_of_all _ fun x => he (x, z) hz),
    ⟨∫ ξ, ‖(𝓕 g : L2) ξ‖ ^ 2, ?_⟩⟩
  · rw [← halfSpaceLaplacian_congr he hq]
    exact halfSpaceLaplacian_halfSpaceExt hG.halfSpaceSymbol hq
  · rintro r ⟨z, hz, rfl⟩
    calc ∫ x, ‖poissonL2 m g (x, z)‖ ^ 2
        = ∫ x, ‖halfSpaceExt ((𝓕 g : L2) : 𝔼 → CliffordC m) (x, z)‖ ^ 2 :=
          integral_congr_ae (ae_of_all _ fun x => by simp only [he (x, z) hz])
      _ ≤ _ := integral_norm_sq_halfSpaceExt_le hG hz

/-- **[BDDeS12, Proposition 3]**, "if": if `U ∈ Harm²(ℝ₊^{m+1}; ℂ^{(r)}_m)` has `L²` boundary
value `u ∈ L²(ℝᵐ; ℂ^{(r)}_m)` with `H⁺[u] = 0`, then `U` has a conjugate harmonic `ē₀V`,
`V ∈ Harm²(ℝ₊^{m+1}; ℂ^{(r−1)}_m)`, with `U + ē₀V` monogenic in `H²(ℝ₊^{m+1})`; `0 < r`, `m ≥ 1`.
By the `L²` Poisson representation `U = P[u]` (`eq_halfSpaceExt_of_harmonic_of_tendsto`), and
`V = P[H[u]]`. -/
theorem exists_conjugate_of_hilbertPlusL2_eq_zero {m : ℕ} (hm : 0 < m) {r : ℕ} (hr : 0 < r)
    {U : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m}
    (hU : IsHarmonicHardyHS (reOp m * gradeOp m r) U)
    {u : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hu : u ∈ spatialGradeL2 m r)
    (hlim : Tendsto (fun z => ∫ x, ‖U (x, z) - (u : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hP : hilbertPlusL2 m u = 0) :
    ∃ V : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m,
      IsHarmonicHardyHS (reOp m * gradeOp m (r - 1)) V ∧
        IsHardyUpperHS (fun q => U q + cliffordLift m (conjGenZeroOp m) (V q)) := by
  obtain ⟨hC, hΔ, -, hL2, M, hM⟩ := hU
  have hM' : ∀ z, 0 < z → ∫ x, ‖U (x, z)‖ ^ 2 ≤ M := fun z hz => hM ⟨z, hz, rfl⟩
  have hUP : ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → U q = poissonL2 m u q := by
    intro q hq
    have h := eq_halfSpaceExt_of_harmonic_of_tendsto hm hC hΔ hL2 hM' (Lp.memLp u) hlim q hq
    rw [Lp.toLp_coeFn] at h
    rw [h, poissonL2_eq_halfSpaceExt u hq]
  have hu' : u ∈ plusL2 m r :=
    mem_plusL2.2 ⟨(Submodule.mem_inf.1 hu).1, (Submodule.mem_inf.1 hu).2, hP⟩
  obtain ⟨hF, hV⟩ := conjugate_of_mem_plusL2 hm hr hu'
  refine ⟨poissonL2 m (hilbertL2 m u), isHarmonicHardyHS_poissonL2 _ hV, hF.congr fun q hq => ?_⟩
  rw [hUP q hq]

end CliffordAnalysis

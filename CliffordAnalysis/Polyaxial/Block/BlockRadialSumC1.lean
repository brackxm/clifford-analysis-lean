/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialCharacterization
public import ClassicalAnalysis.Calculus.ContinuousPartials

/-!
# Radial sums with radially regular coefficients are `C¹`

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}` and coefficients `G` radially regular on `{s ≥ 0} ∩ U`
(`RadialRegular`, `Polyaxial/Block/BlockRadialCharacterization.lean`), `x ↦ G(r²(x))` has along the
coordinate line of `x_l`, `l ∈ M_j`, the derivative `2x_l D_j G(r²(x))`, continuous in `x`; by
`contDiffOn_one_of_continuousOn_partials` it is `C¹` on `{x : r²(x) ∈ U}`, block axes included,
and so is the radial sum `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` ([DSS92, II.2.3.4, p. 239]).

* `polyBlockOf`, `mem_polyBlock_polyBlockOf` — the block of a coordinate.
* `contDiffOn_one_comp_polyBlockRadiusSq` — `x ↦ G(r²(x))` is `C¹` on `{x : r²(x) ∈ U}`.
* `cliffordContDiffOn_one_polyRadialSum_of_radialRegular` — **the radial sum is `C¹`** on
  `{x : r²(x) ∈ U}`.

## Deviations from the source

The source does not discuss the block axes.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- The block `j` of a coordinate `l ∈ M_j`. -/
def polyBlockOf (m : Fin N → ℕ) (l : Fin (polyDim m)) : Fin N :=
  (exists_polyIndex_eq m l).choose

theorem mem_polyBlock_polyBlockOf (l : Fin (polyDim m)) : l ∈ polyBlock m (polyBlockOf m l) :=
  mem_polyBlock.2 (exists_polyIndex_eq m l).choose_spec

/-- **`x ↦ G(r²(x))` is `C¹`** on `{x : r²(x) ∈ U}`, `U` open, for `G` radially regular on
`{s ≥ 0} ∩ U`: its partial derivatives are `2x_l D_j G(r²(x))`, `l ∈ M_j`, continuous. -/
theorem contDiffOn_one_comp_polyBlockRadiusSq {G : (Fin N → ℝ) → ℝ}
    {D : Fin N → (Fin N → ℝ) → ℝ} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    (hreg : RadialRegular G D U) :
    ContDiffOn ℝ 1 (fun y => G (polyBlockRadiusSq m y)) (polyBlockRadiusSq m ⁻¹' U) := by
  have hV : IsOpen (polyBlockRadiusSq m ⁻¹' U) := hU.preimage continuous_polyBlockRadiusSq
  refine contDiffOn_one_of_continuousOn_partials hV
    (fun l y => 2 * y l * D (polyBlockOf m l) (polyBlockRadiusSq m y)) (fun l y hy => ?_)
    (fun l => ?_)
  · have hl := mem_polyBlock_polyBlockOf (m := m) l
    have hyS : polyBlockRadiusSq m y ∈ polyOrthant N ∩ U :=
      ⟨polyBlockRadiusSq_mem_polyOrthant y, hy⟩
    have h := hreg.2.2 (polyBlockOf m l) _ hyS (y l) (sq_le_polyBlockRadiusSq y hl)
    have hfun : (fun t => G (polyBlockRadiusSq m (Function.update y l t))) =
        fun t => G (Function.update (polyBlockRadiusSq m y) (polyBlockOf m l)
          (polyBlockRadiusSq m y (polyBlockOf m l) - y l ^ 2 + t ^ 2)) := by
      funext t; rw [polyBlockRadiusSq_update y hl]
    rw [hfun]
    exact h
  · refine (continuousOn_const.mul (continuous_apply l).continuousOn).mul ?_
    exact (hreg.2.1 (polyBlockOf m l)).comp continuous_polyBlockRadiusSq.continuousOn
      fun y hy => ⟨polyBlockRadiusSq_mem_polyOrthant y, hy⟩

/-- **A radial sum with radially regular coefficients is `C¹`** on `{x : r²(x) ∈ U}`, block axes
included ([DSS92, II.2.3.4, p. 239]). -/
theorem cliffordContDiffOn_one_polyRadialSum_of_radialRegular (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    (D : (Fin N → Bool) → Fin (polySignDim m k) → Fin N → (Fin N → ℝ) → ℝ)
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) (hreg : ∀ σ i, RadialRegular (G σ i) (D σ i) U) :
    CliffordContDiffOn 1 (polyRadialSum m k G) (polyBlockRadiusSq m ⁻¹' U) := by
  have hc : cliffordCoordinates (polyRadialSum m k G) = fun y => ∑ σ, ∑ i,
      G σ i (polyBlockRadiusSq m y) • cliffordCoordinates
        (cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i)) y := by
    funext y
    simp [cliffordCoordinates, polyRadialSum, map_sum, map_smul]
  unfold CliffordContDiffOn
  rw [hc]
  exact ContDiffOn.sum fun σ _ => ContDiffOn.sum fun i _ =>
    (contDiffOn_one_comp_polyBlockRadiusSq hU (hreg σ i)).smul
      ((cliffordPolynomialRealize_smooth _).of_le (by exact_mod_cast le_top)).contDiffOn

end CliffordAnalysis

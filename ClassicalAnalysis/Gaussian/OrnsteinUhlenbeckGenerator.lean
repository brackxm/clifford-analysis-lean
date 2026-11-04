/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.OrnsteinUhlenbeck
public import ClassicalAnalysis.DiagonalHeatSemigroup


/-!
# The Ornstein–Uhlenbeck semigroup is a `C₀`-semigroup with generator `−L`

For the Ornstein–Uhlenbeck operator `L` on `L²(γ)` and its semigroup `Pₜ = e^{−tL}` of
`ClassicalAnalysis/Gaussian/OrnsteinUhlenbeck.lean`, the case `c = 0` of `ClassicalAnalysis/DiagonalHeatSemigroup.lean`:

* `ornsteinUhlenbeckSemigroup_zero`, `tendsto_ornsteinUhlenbeckSemigroup` — `P₀ = 1` and
  **`Pₜ` is strongly continuous**, `Pₜ f → f` in `L²(γ)` as `t → 0⁺`;
* `tendsto_ornsteinUhlenbeckSemigroup_sub_div`, `mem_graph_ornsteinUhlenbeckL2_of_tendsto` —
  **the generator of `Pₜ` is exactly `−L`**;
* `exists_mem_graph_ornsteinUhlenbeckL2` — **`Pₜ` is smoothing**: for `t > 0`, `Pₜ f` lies in the
  domain of `L`, with `‖L Pₜ f‖ ≤ (e t)⁻¹ ‖f‖`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace ClassicalAnalysis

local notation "γ" => gaussianReal 0 1

/-- `Pₜ` is the diagonal heat semigroup at `c = 0`. -/
theorem ornsteinUhlenbeckSemigroup_eq (t : ℝ) (f : Lp ℝ 2 γ) :
    ornsteinUhlenbeckSemigroup t f =
      diagonalCalc hermiteGaussLine (fun k : ℕ => (k : ℝ)) (diagonalHeatMultiplier 0 t) f := rfl

/-- `P₀ = 1`. -/
theorem ornsteinUhlenbeckSemigroup_zero (f : Lp ℝ 2 γ) : ornsteinUhlenbeckSemigroup 0 f = f := by
  rw [ornsteinUhlenbeckSemigroup, show ornsteinUhlenbeckMultiplier 0 = fun _ => 1 from
    funext fun lam => by simp [ornsteinUhlenbeckMultiplier]]
  exact diagonalCalc_one hermiteGaussLine_isHilbertSum _ f

/-- **The Ornstein–Uhlenbeck semigroup is strongly continuous**: `Pₜ f → f` as `t → 0⁺`. -/
theorem tendsto_ornsteinUhlenbeckSemigroup (f : Lp ℝ 2 γ) :
    Tendsto (fun t => ornsteinUhlenbeckSemigroup t f) (𝓝[≥] 0) (𝓝 f) := by
  simp_rw [ornsteinUhlenbeckSemigroup_eq]
  exact tendsto_diagonalCalc_diagonalHeatMultiplier hermiteGaussLine_isHilbertSum le_rfl f

/-- **The generator of `Pₜ` is `−L`**: for `f` in the domain of `L`, `(Pₜ f − f)/t → −L f` as
`t → 0⁺`. -/
theorem tendsto_ornsteinUhlenbeckSemigroup_sub_div (f : ornsteinUhlenbeckL2.domain) :
    Tendsto (fun t => t⁻¹ • (ornsteinUhlenbeckSemigroup t (f : Lp ℝ 2 γ) - f)) (𝓝[>] 0)
      (𝓝 (-ornsteinUhlenbeckL2 f)) := by
  simp_rw [ornsteinUhlenbeckSemigroup_eq]
  exact tendsto_diagonalCalc_diagonalHeatMultiplier_sub_div hermiteGaussLine_isHilbertSum le_rfl
    (fun k => Nat.cast_nonneg k) f

/-- **Exactly `−L`**: if `(Pₜ f − f)/t → g` as `t → 0⁺`, then `f` lies in the domain of `L` and
`L f = −g`. -/
theorem mem_graph_ornsteinUhlenbeckL2_of_tendsto {f g : Lp ℝ 2 γ}
    (h : Tendsto (fun t => t⁻¹ • (ornsteinUhlenbeckSemigroup t f - f)) (𝓝[>] 0) (𝓝 g)) :
    (f, -g) ∈ ornsteinUhlenbeckL2.graph := by
  simp_rw [ornsteinUhlenbeckSemigroup_eq] at h
  exact mem_graph_diagonalOperator_of_tendsto hermiteGaussLine_isHilbertSum le_rfl
    (fun k => Nat.cast_nonneg k) h

/-- **`Pₜ` is smoothing**: for `t > 0`, `Pₜ f` lies in the domain of `L` and
`‖L Pₜ f‖ ≤ (e t)⁻¹ ‖f‖`. -/
theorem exists_mem_graph_ornsteinUhlenbeckL2 {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 γ) :
    ∃ g, (ornsteinUhlenbeckSemigroup t f, g) ∈ ornsteinUhlenbeckL2.graph ∧
      ‖g‖ ≤ (Real.exp 1 * t)⁻¹ * ‖f‖ :=
  ⟨_, mem_graph_diagonalCalc_diagonalHeatMultiplier hermiteGaussLine_isHilbertSum le_rfl
    (fun k => Nat.cast_nonneg k) ht f,
    norm_diagonalCalc_diagonalSmoothingMultiplier_le hermiteGaussLine_isHilbertSum le_rfl ht f⟩

end ClassicalAnalysis

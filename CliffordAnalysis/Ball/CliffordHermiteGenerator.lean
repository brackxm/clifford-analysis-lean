/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.CliffordHermiteSemigroup
public import ClassicalAnalysis.Operator.DiagonalHeatSemigroup


/-!
# The Clifford–Hermite semigroup is a `C₀`-semigroup with generator `−N`

For the Clifford–Hermite oscillator `N = ∂ D₊ + D₊ ∂` and its semigroup `e^{−tN}` of
`Ball/CliffordHermiteSemigroup.lean`, `n ≥ 1`, the case `c = n` of
`ClassicalAnalysis/Operator/DiagonalHeatSemigroup.lean`:

* `hermiteOscillatorSemigroup_zero`, `tendsto_hermiteOscillatorSemigroup` — `e^{−0N} = 1` and
  **`e^{−tN}` is strongly continuous**, `e^{−tN} f → f` as `t → 0⁺`;
* `tendsto_hermiteOscillatorSemigroup_sub_div`, `mem_graph_hermiteOscillatorL2_of_tendsto` —
  **the generator of `e^{−tN}` is exactly `−N`**;
* `exists_mem_graph_hermiteOscillatorL2` — **`e^{−tN}` is smoothing**: for `t > 0`, `e^{−tN} f`
  lies in the domain of `N`, with `‖N e^{−tN} f‖ ≤ (e t)⁻¹ ‖f‖`.

Not in the source.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- `n ≤ 2(s + k) + n`. -/
theorem le_hermiteOscillatorEigenvalue (i : ℕ × ℕ) : (n : ℝ) ≤ hermiteOscillatorEigenvalue n i := by
  simp only [hermiteOscillatorEigenvalue]
  have := Nat.cast_nonneg (α := ℝ) i.1
  have := Nat.cast_nonneg (α := ℝ) i.2
  linarith

/-- `e^{−tN}` is the diagonal heat semigroup at `c = n`. -/
theorem hermiteOscillatorSemigroup_eq (t : ℝ) (f : CliffordGaussianL2 n) :
    hermiteOscillatorSemigroup n t f = diagonalCalc (cliffordHermiteL2 n)
      (hermiteOscillatorEigenvalue n) (diagonalHeatMultiplier n t) f := rfl

/-- `e^{−0N} = 1`, `n ≥ 1`. -/
theorem hermiteOscillatorSemigroup_zero (hn : 0 < n) (f : CliffordGaussianL2 n) :
    hermiteOscillatorSemigroup n 0 f = f := by
  rw [hermiteOscillatorSemigroup, show hermiteOscillatorHeatMultiplier n 0 = fun _ => 1 from
    funext fun lam => by simp [hermiteOscillatorHeatMultiplier]]
  exact diagonalCalc_one (cliffordHermiteL2_isHilbertSum hn) _ f

/-- **The Clifford–Hermite semigroup is strongly continuous**: `e^{−tN} f → f` as `t → 0⁺`,
`n ≥ 1`. -/
theorem tendsto_hermiteOscillatorSemigroup (hn : 0 < n) (f : CliffordGaussianL2 n) :
    Tendsto (fun t => hermiteOscillatorSemigroup n t f) (𝓝[≥] 0) (𝓝 f) := by
  simp_rw [hermiteOscillatorSemigroup_eq]
  exact tendsto_diagonalCalc_diagonalHeatMultiplier (cliffordHermiteL2_isHilbertSum hn)
    (Nat.cast_nonneg n) f

/-- **The generator of `e^{−tN}` is `−N`**: for `f` in the domain of `N`, `(e^{−tN} f − f)/t → −N f`
as `t → 0⁺`, `n ≥ 1`. -/
theorem tendsto_hermiteOscillatorSemigroup_sub_div (hn : 0 < n) (f : (hermiteOscillatorL2 n).domain) :
    Tendsto (fun t => t⁻¹ • (hermiteOscillatorSemigroup n t (f : CliffordGaussianL2 n) - f))
      (𝓝[>] 0) (𝓝 (-hermiteOscillatorL2 n f)) := by
  simp_rw [hermiteOscillatorSemigroup_eq]
  exact tendsto_diagonalCalc_diagonalHeatMultiplier_sub_div (cliffordHermiteL2_isHilbertSum hn)
    (Nat.cast_nonneg n) le_hermiteOscillatorEigenvalue f

/-- **Exactly `−N`**: if `(e^{−tN} f − f)/t → g` as `t → 0⁺`, then `f` lies in the domain of `N`
and `N f = −g`, `n ≥ 1`. -/
theorem mem_graph_hermiteOscillatorL2_of_tendsto (hn : 0 < n) {f g : CliffordGaussianL2 n}
    (h : Tendsto (fun t => t⁻¹ • (hermiteOscillatorSemigroup n t f - f)) (𝓝[>] 0) (𝓝 g)) :
    (f, -g) ∈ (hermiteOscillatorL2 n).graph := by
  simp_rw [hermiteOscillatorSemigroup_eq] at h
  exact mem_graph_diagonalOperator_of_tendsto (cliffordHermiteL2_isHilbertSum hn)
    (Nat.cast_nonneg n) le_hermiteOscillatorEigenvalue h

/-- **`e^{−tN}` is smoothing**: for `t > 0`, `e^{−tN} f` lies in the domain of `N` and
`‖N e^{−tN} f‖ ≤ (e t)⁻¹ ‖f‖`, `n ≥ 1`. -/
theorem exists_mem_graph_hermiteOscillatorL2 (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (f : CliffordGaussianL2 n) :
    ∃ g, (hermiteOscillatorSemigroup n t f, g) ∈ (hermiteOscillatorL2 n).graph ∧
      ‖g‖ ≤ (Real.exp 1 * t)⁻¹ * ‖f‖ :=
  ⟨_, mem_graph_diagonalCalc_diagonalHeatMultiplier (cliffordHermiteL2_isHilbertSum hn)
    (Nat.cast_nonneg n) le_hermiteOscillatorEigenvalue ht f,
    norm_diagonalCalc_diagonalSmoothingMultiplier_le (cliffordHermiteL2_isHilbertSum hn)
      (Nat.cast_nonneg n) ht f⟩

end CliffordAnalysis

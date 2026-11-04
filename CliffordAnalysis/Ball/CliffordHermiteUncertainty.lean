/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.CliffordHermiteOscillator


/-!
# A Heisenberg inequality for the Dirac operator on the Gaussian `L²`

The Clifford–Hermite oscillator `N = ∂ D₊ + D₊ ∂` of `Ball/CliffordHermiteOscillator.lean` has the
eigenvalue `n` on the ground states `H₀(M₀)`, the constants, and at least `n + 2` on every other
`H_s(M_k)`. On the polynomials `⟪N P, P⟫ = ‖D₊ P‖² + ‖∂ P‖²`, `D₊ = ∂ − x`, so:

* `cliffordGaussianL2Realize_mem_graph_hermiteOscillatorL2` — `N` on `L²` extends `∂ D₊ + D₊ ∂` on
  the polynomials;
* `norm_sq_add_two_mul_norm_sub_sq_le_inner_hermiteOscillatorL2` —
  `n ‖f‖² + 2 ‖f − P₀ f‖² ≤ ⟪N f, f⟫` on the domain, `P₀` the projection onto `H₀(M₀)`;
* `norm_sq_add_two_mul_norm_sub_sq_le_polynomialDirac` — **a Heisenberg inequality for `∂`**:
  `n ‖P‖² + 2 ‖P − P₀ P‖² ≤ ‖∂ P‖² + ‖(∂ − x) P‖²` for every Clifford polynomial `P`, so
  `n ‖P‖² ≤ ‖∂ P‖² + ‖D₊ P‖²`.

* `norm_sq_add_norm_sq_eq_iff` — **the equality case**: `‖∂P‖² + ‖(∂ − x)P‖² = n ‖P‖²` iff
  `P = P₀ P`, the constants.

Not in the source. The Gaussian weight carries the position operator into `D₊ = ∂ − x`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped LinearPMap

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- `(P, N P)` lies in the graph of the Clifford–Hermite oscillator for every polynomial `P`. -/
theorem cliffordGaussianL2Realize_mem_graph_hermiteOscillatorL2 (hn : 0 < n)
    (P : CliffordPolynomial n) :
    (cliffordGaussianL2Realize n P,
      cliffordGaussianL2Realize n (hermiteOscillatorPolynomialOperator n P)) ∈
        (hermiteOscillatorL2 n).graph := by
  have h := polynomialGraph_le_graph_hermiteDiagonalL2 hn (hermiteOscillatorPolynomialOperator n)
    (hermiteOscillatorEigenvalue n)
    (fun s _ _ hM => hermiteOscillatorPolynomialOperator_cliffordHermite s hM)
  rw [hermiteOscillatorL2]
  exact h (LinearMap.mem_range.2 ⟨P, rfl⟩)

/-- **The ground-state gap of `N`**: `n ‖f‖² + 2 ‖f − P₀ f‖² ≤ ⟪N f, f⟫` on the domain of
`N = ∂ D₊ + D₊ ∂`, `n ≥ 1`, `P₀` the projection onto `H₀(M₀)`. -/
theorem norm_sq_add_two_mul_norm_sub_sq_le_inner_hermiteOscillatorL2 (hn : 0 < n)
    (f : (hermiteOscillatorL2 n).domain) :
    (n : ℝ) * ‖(f : CliffordGaussianL2 n)‖ ^ 2 +
        2 * ‖(f : CliffordGaussianL2 n) - (cliffordHermiteL2 n (0, 0)).starProjection f‖ ^ 2 ≤
      inner ℝ (hermiteOscillatorL2 n f) (f : CliffordGaussianL2 n) := by
  have hH := cliffordHermiteL2_isHilbertSum (n := n) hn
  have h := hasSum_inner_starProjection_of_isHilbertSum hH (hermiteOscillatorL2 n f) f
  have hT : ∀ i, (cliffordHermiteL2 n i).starProjection (hermiteOscillatorL2 n f) =
      hermiteOscillatorEigenvalue n i •
        (cliffordHermiteL2 n i).starProjection (f : CliffordGaussianL2 n) := fun i =>
    starProjection_diagonalOperator cliffordHermiteL2_orthogonalFamily _ f i
  simp_rw [hT, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hP : ∀ i, (cliffordHermiteL2 n i).starProjection
      ((f : CliffordGaussianL2 n) - (cliffordHermiteL2 n (0, 0)).starProjection f) =
      if i = (0, 0) then 0 else (cliffordHermiteL2 n i).starProjection (f : CliffordGaussianL2 n) :=
    fun i => by
      rw [map_sub]
      split_ifs with hi
      · subst hi
        rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _), sub_self]
      · rw [starProjection_eq_zero_of_mem cliffordHermiteL2_orthogonalFamily (Ne.symm hi)
          (Submodule.starProjection_apply_mem _ _), sub_zero]
  have h1 := (hasSum_norm_sq_starProjection_of_isHilbertSum hH (f : CliffordGaussianL2 n)).mul_left
    (n : ℝ)
  have h2 := (hasSum_norm_sq_starProjection_of_isHilbertSum hH
    ((f : CliffordGaussianL2 n) - (cliffordHermiteL2 n (0, 0)).starProjection f)).mul_left 2
  refine hasSum_le (fun i => ?_) (h1.add h2) h
  rw [hP]
  have hs := Nat.cast_nonneg (α := ℝ) i.1
  have hk := Nat.cast_nonneg (α := ℝ) i.2
  split_ifs with hi
  · subst hi
    simp [hermiteOscillatorEigenvalue]
  · have h2le : (2 : ℝ) ≤ 2 * (i.1 + i.2 : ℝ) := by
      have : 1 ≤ i.1 + i.2 := by
        rcases i with ⟨_ | a, _ | b⟩
        · exact absurd rfl hi
        all_goals omega
      have : (1 : ℝ) ≤ i.1 + i.2 := by exact_mod_cast this
      linarith
    rw [← add_mul, hermiteOscillatorEigenvalue]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **A Heisenberg inequality for the Dirac operator on the Gaussian `L²`**: for every Clifford
polynomial `P`, `n ≥ 1`, `n ‖P‖² + 2 ‖P − P₀ P‖² ≤ ‖∂ P‖² + ‖(∂ − x) P‖²`, `P₀` the projection onto
the constants `H₀(M₀)`; in particular `n ‖P‖² ≤ ‖∂ P‖² + ‖D₊ P‖²`. -/
theorem norm_sq_add_two_mul_norm_sub_sq_le_polynomialDirac (hn : 0 < n) (P : CliffordPolynomial n) :
    (n : ℝ) * ‖cliffordGaussianL2Realize n P‖ ^ 2 +
        2 * ‖cliffordGaussianL2Realize n P -
          (cliffordHermiteL2 n (0, 0)).starProjection (cliffordGaussianL2Realize n P)‖ ^ 2 ≤
      ‖cliffordGaussianL2Realize n (polynomialDirac P)‖ ^ 2 +
        ‖cliffordGaussianL2Realize n (hermiteCreationLinearMap n P)‖ ^ 2 := by
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1
    (cliffordGaussianL2Realize_mem_graph_hermiteOscillatorL2 hn P)
  have h := norm_sq_add_two_mul_norm_sub_sq_le_inner_hermiteOscillatorL2 hn y
  rw [hy1, hy2, hermiteOscillatorPolynomialOperator, LinearMap.add_apply, map_add, inner_add_left,
    inner_cliffordGaussianL2Realize_hermiteDualPolynomialOperator,
    inner_cliffordGaussianL2Realize_hermitePolynomialOperator] at h
  linarith

/-- **The equality case of the Heisenberg inequality for `∂`**: `‖∂P‖² + ‖(∂ − x)P‖² = n ‖P‖²` iff
`P = P₀ P`, i.e. `P` is a constant in the Gaussian `L²`, `n ≥ 1`. -/
theorem norm_sq_add_norm_sq_eq_iff (hn : 0 < n) (P : CliffordPolynomial n) :
    ‖cliffordGaussianL2Realize n (polynomialDirac P)‖ ^ 2 +
        ‖cliffordGaussianL2Realize n (hermiteCreationLinearMap n P)‖ ^ 2 =
        (n : ℝ) * ‖cliffordGaussianL2Realize n P‖ ^ 2 ↔
      cliffordGaussianL2Realize n P =
        (cliffordHermiteL2 n (0, 0)).starProjection (cliffordGaussianL2Realize n P) := by
  set v := cliffordGaussianL2Realize n P
  have hle := norm_sq_add_two_mul_norm_sub_sq_le_polynomialDirac hn P
  have hinner : inner ℝ (cliffordGaussianL2Realize n (hermiteOscillatorPolynomialOperator n P)) v =
      ‖cliffordGaussianL2Realize n (hermiteCreationLinearMap n P)‖ ^ 2 +
        ‖cliffordGaussianL2Realize n (polynomialDirac P)‖ ^ 2 := by
    rw [hermiteOscillatorPolynomialOperator, LinearMap.add_apply, map_add, inner_add_left,
      inner_cliffordGaussianL2Realize_hermiteDualPolynomialOperator,
      inner_cliffordGaussianL2Realize_hermitePolynomialOperator]
  constructor
  · intro h
    have h0 : ‖v - (cliffordHermiteL2 n (0, 0)).starProjection v‖ ^ 2 ≤ 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h0 (by positivity))
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · intro h
    have hv : v ∈ cliffordHermiteL2 n (0, 0) := by
      rw [h]; exact Submodule.starProjection_apply_mem _ _
    have h1 := cliffordGaussianL2Realize_mem_graph_hermiteOscillatorL2 hn P
    have h2 : (v, hermiteOscillatorEigenvalue n (0, 0) • v) ∈ (hermiteOscillatorL2 n).graph := by
      rw [LinearPMap.mem_graph_iff]
      refine ⟨⟨v, mem_diagonalDomain_of_mem cliffordHermiteL2_orthogonalFamily _ hv⟩, rfl, ?_⟩
      exact diagonalOperator_of_mem cliffordHermiteL2_orthogonalFamily _ hv
    have h3 := (hermiteOscillatorL2 n).mem_graph_snd_inj h1 h2 rfl
    rw [h3, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
    simp only [hermiteOscillatorEigenvalue, Nat.cast_zero, add_zero, mul_zero, zero_add] at hinner
    linarith

end CliffordAnalysis

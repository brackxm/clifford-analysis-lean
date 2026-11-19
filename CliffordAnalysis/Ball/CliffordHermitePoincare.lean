/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.CliffordHermiteOperator
public import ClassicalAnalysis.Operator.DiagonalFunctionalCalculus


/-!
# A Gaussian Poincaré inequality for the Dirac operator

On `L² = L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n}) = ⨁̂_{(s,k)} H_s(M_k)`, `n ≥ 1`, the operator `D₊ ∂` of
`Ball/CliffordHermiteOperator.lean` acts on `H_s(M_k)` by `C(s)`: `0` for `s = 0` and at least
`min(2, n)` otherwise. With `⟪D₊ ∂ P, P⟫ = ‖∂ P‖²` on polynomials:

* `positionPowerDiracConstant_eq_zero_iff`, `min_le_positionPowerDiracConstant` — `C(s) = 0` iff
  `s = 0`, and a nonzero `C(s)` is at least `min(2, n)`;
* `hermiteKernelProjection` — `Π = 1_{\{0\}}(D₊ ∂)`, the orthogonal projection onto the kernel
  `⨁̂ₖ H₀(M_k)` of `D₊ ∂`, the closed span of the monogenic polynomials;
* `min_mul_norm_sub_hermiteKernelProjection_sq_le` — `min(2, n) ‖f − Π f‖² ≤ ⟪D₊ ∂ f, f⟫` on the
  domain of `D₊ ∂`;
* `min_mul_norm_sub_hermiteKernelProjection_sq_le_polynomialDirac` — **the Gaussian Poincaré
  inequality for `∂`**: `min(2, n) ‖P − Π P‖² ≤ ‖∂ P‖²` for every Clifford polynomial `P`.

Not in the source. The scalar counterpart in one variable is `ClassicalAnalysis/Gaussian/GaussianPoincare.lean`,
where the kernel of `d/dx` is the constants; here it is the infinite-dimensional space of the
monogenic polynomials, and the constant is `1` for `n = 1` and `2` for `n ≥ 2`, from `C(1) = n + 2k`
and `C(2) = 2`; that it is optimal is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped LinearPMap

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- The indicator `λ ↦ 1_{λ = 0}`. -/
def zeroIndicator (t : ℝ) : ℝ := if t = 0 then 1 else 0

theorem abs_zeroIndicator_le (t : ℝ) : |zeroIndicator t| ≤ 1 := by
  unfold zeroIndicator; split_ifs <;> simp

variable (n) in
/-- **The monogenic projection** `Π = 1_{\{0\}}(D₊ ∂)`: the projection onto `⨁̂ₖ H₀(M_k)`, the
kernel of `D₊ ∂`. -/
def hermiteKernelProjection (f : CliffordGaussianL2 n) : CliffordGaussianL2 n :=
  diagonalCalc (cliffordHermiteL2 n) (fun i => positionPowerDiracConstant n i.2 i.1) zeroIndicator f

/-- `C(s) = 0` iff `s = 0`, for `n ≥ 1`. -/
theorem positionPowerDiracConstant_eq_zero_iff (hn : 0 < n) (k s : ℕ) :
    positionPowerDiracConstant n k s = 0 ↔ s = 0 := by
  unfold positionPowerDiracConstant
  split_ifs with h
  · exact_mod_cast Iff.rfl
  · have : 1 ≤ s := by rcases Nat.not_even_iff_odd.1 h with ⟨j, rfl⟩; omega
    have h1 : (1 : ℝ) ≤ s := by exact_mod_cast this
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    constructor
    · intro h0; linarith
    · intro h0; omega

/-- **The gap of `D₊ ∂` above its kernel**: a nonzero `C(s)` is at least `min(2, n)`. -/
theorem min_le_positionPowerDiracConstant (hn : 0 < n) {k s : ℕ}
    (hs : positionPowerDiracConstant n k s ≠ 0) :
    min 2 (n : ℝ) ≤ positionPowerDiracConstant n k s := by
  have hs0 : s ≠ 0 := fun h => hs ((positionPowerDiracConstant_eq_zero_iff hn k s).2 h)
  unfold positionPowerDiracConstant
  split_ifs with h
  · have : 2 ≤ s := by rcases h with ⟨j, rfl⟩; omega
    have : (2 : ℝ) ≤ s := by exact_mod_cast this
    exact (min_le_left _ _).trans this
  · have : 1 ≤ s := by omega
    have h1 : (1 : ℝ) ≤ s := by exact_mod_cast this
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact (min_le_right _ _).trans (by linarith)

/-- **The Gaussian–Clifford Poincaré inequality, spectral form**: for `f` in the domain of `D₊ ∂`,
`n ≥ 1`, `min(2, n) ‖f − Π f‖² ≤ ⟪D₊ ∂ f, f⟫`. -/
theorem min_mul_norm_sub_hermiteKernelProjection_sq_le (hn : 0 < n)
    (f : (hermiteOperatorL2 n).domain) :
    min 2 (n : ℝ) * ‖(f : CliffordGaussianL2 n) - hermiteKernelProjection n f‖ ^ 2 ≤
      inner ℝ (hermiteOperatorL2 n f) (f : CliffordGaussianL2 n) := by
  have hH := cliffordHermiteL2_isHilbertSum (n := n) hn
  have h := hasSum_inner_starProjection_of_isHilbertSum hH (hermiteOperatorL2 n f) f
  have hT : ∀ i, (cliffordHermiteL2 n i).starProjection (hermiteOperatorL2 n f) =
      positionPowerDiracConstant n i.2 i.1 •
        (cliffordHermiteL2 n i).starProjection (f : CliffordGaussianL2 n) := fun i =>
    starProjection_diagonalOperator cliffordHermiteL2_orthogonalFamily _ f i
  simp_rw [hT, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hP : ∀ i, (cliffordHermiteL2 n i).starProjection
      ((f : CliffordGaussianL2 n) - hermiteKernelProjection n f) =
      (1 - zeroIndicator (positionPowerDiracConstant n i.2 i.1)) •
        (cliffordHermiteL2 n i).starProjection (f : CliffordGaussianL2 n) := fun i => by
    rw [map_sub, hermiteKernelProjection, starProjection_diagonalCalc hH _ abs_zeroIndicator_le,
      sub_smul, one_smul]
  have h0 := (hasSum_norm_sq_starProjection_of_isHilbertSum hH
    ((f : CliffordGaussianL2 n) - hermiteKernelProjection n f)).mul_left (min 2 (n : ℝ))
  refine hasSum_le (fun i => ?_) h0 h
  rw [hP, norm_smul, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hc : positionPowerDiracConstant n i.2 i.1 = 0
  · simp [zeroIndicator, hc]
  · have := min_le_positionPowerDiracConstant hn hc
    simp [zeroIndicator, hc, this]

/-- **The Gaussian–Clifford Poincaré inequality**: for every Clifford polynomial `P`, `n ≥ 1`,
`min(2, n) ‖P − Π P‖² ≤ ‖∂ P‖²` in `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`, `Π` the projection onto the
closed span of the monogenic polynomials `⨁̂ₖ H₀(M_k)`. -/
theorem min_mul_norm_sub_hermiteKernelProjection_sq_le_polynomialDirac (hn : 0 < n)
    (P : CliffordPolynomial n) :
    min 2 (n : ℝ) * ‖cliffordGaussianL2Realize n P -
        hermiteKernelProjection n (cliffordGaussianL2Realize n P)‖ ^ 2 ≤
      ‖cliffordGaussianL2Realize n (polynomialDirac P)‖ ^ 2 := by
  have hg := cliffordGaussianL2Realize_mem_graph_hermiteOperatorL2 hn P
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 hg
  have h := min_mul_norm_sub_hermiteKernelProjection_sq_le hn y
  rw [hy1, hy2, inner_cliffordGaussianL2Realize_hermitePolynomialOperator] at h
  exact h

end CliffordAnalysis

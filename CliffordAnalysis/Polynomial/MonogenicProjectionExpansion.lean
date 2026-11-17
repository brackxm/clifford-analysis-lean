/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Lagrange
public import CliffordAnalysis.Polynomial.Almansi
public import CliffordAnalysis.Polynomial.AngularSpectrum
public import CliffordAnalysis.Polynomial.OperatorRelations
public import CliffordAnalysis.Polynomial.ProjectionFischer

/-!
# The Fischer projections as polynomials in `x` and `∂`, and in `Γ`

For `f` homogeneous of degree `k`, the Fischer decomposition `f = ∑ₛ xˢ Mₛ`, `Mₛ ∈ M_{k−s}`
(`fischerAssemblyEquiv`), has components `fischerComponent hn f s = Mₛ`; the monogenic projection
is the component `M₀` (`homogeneousMonogenicProjection_eq_fischerComponent`).  This file writes
every projection `f ↦ xˢ Mₛ` as a differential operator.

* **The monogenic projection** ([BDeSES08, Introduction, p. 1], from [7]):
  `π_M f = ∑_{i ≤ k} c_{i,k} xⁱ ∂ⁱ f` (`homogeneousMonogenicProjection_eq_sum`), with
  `c_{0,k} = 1`, `c_{i+1,k} = (−1)ⁱ c_{i,k} / γ_{i+1}` (`monogenicProjectionCoeff`), `γᵢ = i` for
  even `i` and `n + 2k − i − 1` for odd `i` (`monogenicProjectionGap`), in closed form
  (`monogenicProjectionCoeff_even`, `monogenicProjectionCoeff_odd`): with `N = n + 2k − 2`,
  `c_{2s,k} = (−1)ˢ / (2ˢ s! N(N − 2)⋯(N − 2s + 2))` and
  `c_{2s+1,k} = (−1)ˢ / (2ˢ s! N(N − 2)⋯(N − 2s))`.  The proof: `∂(x^{i+1} g) = −κ x^i g +
  (−1)^{i+1} x^{i+1} ∂g` for homogeneous `g` (`polynomialDirac_polynomialPositionPower_succ_of_mem`)
  makes `∂` of the sum telescope to `±c_k xᵏ ∂^{k+1} f = 0`, and the sum differs from `f` by `x`
  times a polynomial.
* **The other projections** ([BDeSES08, Introduction, p. 1], from [7]):
  `xˢ Mₛ = γ'⁻¹ ∑_{i ≤ k − s} c_{i,k−s} x^{s+i} ∂^{s+i} f`
  (`polynomialPositionPower_fischerComponent`),
  `γ' = (−1)ˢ ∏_{u < s} κ_{k−s}(u + 1)`: an operator of order `k` with no terms of order below `s`,
  from `∂ˢ(xᵗ M) = (−1)ˢ ∏ κ · x^{t−s} M` (`polynomialDiracIterate_positionPower_monogenic`).
* **The projections through `Γ`** ([BDeSES08, Theorems 1, 1A, pp. 2–3]): for `P ∈ ℝ[X]`,
  `P(Γ) f = ∑ₛ P(dₛ) xˢ Mₛ` with `dₛ = angularEigenvalue n k s` (`aeval_polynomialAngular_apply`),
  so the Lagrange products `∏_{ℓ ≠ j} (Γ − d_ℓ)/(d_j − d_ℓ)` (`angularProjectionPolynomial`) and
  `∏_{ℓ ≠ j} (−Γ(n − 1 − Γ) − c_ℓ)/(c_j − c_ℓ)`, `c_ℓ = ℓ(ℓ + n − 1)`
  (`casimirProjectionPolynomial`), are the projections onto `xʲ M_{k−j}` and `x^{k−j} Mⱼ`
  (`aeval_angularProjectionPolynomial`, `aeval_casimirProjectionPolynomial`), polynomials of degree
  `k` and `2k` in `Γ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The Fischer components -/

/-- The `s`-th **Fischer component** `Mₛ ∈ M_{d−s}` of a degree-`d` homogeneous polynomial
`f = ∑ₛ xˢ Mₛ`; `0` for `s > d`. -/
def fischerComponent (hn : 0 < n) {d : ℕ} (f : HomogeneousCliffordPolynomial n d) (s : ℕ) :
    CliffordPolynomial n :=
  if h : s < d + 1 then ((fischerAssemblyEquiv hn).symm f ⟨s, h⟩).1 else 0

/-- The Fischer component `Mₛ` of a degree-`d` polynomial is monogenic of degree `d − s`. -/
theorem fischerComponent_mem (hn : 0 < n) {d : ℕ} (f : HomogeneousCliffordPolynomial n d)
    {s : ℕ} (hs : s ≤ d) : fischerComponent hn f s ∈ homogeneousMonogenicSubmodule n (d - s) := by
  simp only [fischerComponent, Nat.lt_succ_of_le hs, ↓reduceDIte]
  exact ((fischerAssemblyEquiv hn).symm f ⟨s, Nat.lt_succ_of_le hs⟩).2

/-- The Fischer components beyond the degree vanish. -/
theorem fischerComponent_of_lt (hn : 0 < n) {d : ℕ} (f : HomogeneousCliffordPolynomial n d)
    {s : ℕ} (hs : d < s) : fischerComponent hn f s = 0 := by
  have : ¬ s < d + 1 := by omega
  simp only [fischerComponent, this, ↓reduceDIte]

/-- `f = ∑_{s ≤ d} xˢ Mₛ`. -/
theorem sum_fischerComponent (hn : 0 < n) {d : ℕ} (f : HomogeneousCliffordPolynomial n d) :
    ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (fischerComponent hn f s) = f.1 := by
  have h := congrArg Subtype.val ((fischerAssemblyEquiv hn).apply_symm_apply f)
  conv_rhs => rw [← h]
  change _ = (fischerAssembly n d ((fischerAssemblyEquiv hn).symm f)).1
  rw [fischerAssembly_apply, ← Fin.sum_univ_eq_sum_range
    (fun s => polynomialPositionPower s (fischerComponent hn f s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [fischerComponent, s.2]

/-- **Uniqueness**: the components of any Fischer expansion are the Fischer components. -/
theorem fischerComponent_eq (hn : 0 < n) {d : ℕ} (f : HomogeneousCliffordPolynomial n d)
    {M : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s))
    (h : f.1 = ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (M s)) :
    ∀ s ∈ Finset.range (d + 1), fischerComponent hn f s = M s :=
  homogeneousCliffordFischer_classical_unique hn
    (fun s hs => fischerComponent_mem hn f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))) hM
    (by rw [sum_fischerComponent, h])

/-- **The monogenic projection is the component `M₀`.** -/
theorem homogeneousMonogenicProjection_eq_fischerComponent (hn : 0 < n) {d : ℕ}
    (f : HomogeneousCliffordPolynomial n d) :
    (homogeneousMonogenicProjectionLinearMap hn d f).1 = fischerComponent hn f 0 := by
  rw [homogeneousMonogenicProjection_eq_fischerCoefficient_zero]
  exact (fischerComponent_eq hn f
    (fun s hs => homogeneousCliffordFischerPositionCoefficient_mem_monogenic hn f hs)
    (homogeneousCliffordFischer_reconstruction_classical hn f) 0 (by simp)).symm

/-- `x` maps `x^s M` to `x^{s+1} M`: if `f = M + x g`, `M ∈ M_{d+1}`, then `M` is the component
`0` of `f` and the components of `g` are those of `f` shifted by one. -/
theorem fischerComponent_of_eq_add_position (hn : 0 < n) {d : ℕ}
    (f : HomogeneousCliffordPolynomial n (d + 1)) (g : HomogeneousCliffordPolynomial n d)
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n (d + 1))
    (hf : f.1 = M + polynomialPosition g.1) :
    fischerComponent hn f 0 = M ∧
      ∀ s, fischerComponent hn f (s + 1) = fischerComponent hn g s := by
  let M' : ℕ → CliffordPolynomial n := fun s =>
    if s = 0 then M else fischerComponent hn g (s - 1)
  have hM' : ∀ s ∈ Finset.range (d + 1 + 1), M' s ∈
      homogeneousMonogenicSubmodule n (d + 1 - s) := by
    intro s hs
    rcases s with _ | s
    · simpa [M'] using hM
    · simp only [M', Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have := fischerComponent_mem hn g (s := s) (by simp at hs; omega)
      simpa [Nat.add_sub_add_right] using this
  have hsum : f.1 = ∑ s ∈ Finset.range (d + 1 + 1), polynomialPositionPower s (M' s) := by
    rw [Finset.sum_range_succ', hf]
    simp only [M', Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      polynomialPositionPower_succ, polynomialPositionPower_zero]
    rw [add_comm]
    congr 1
    rw [← sum_fischerComponent hn g]
    change polynomialPositionLinearMap _ = ∑ s ∈ _, polynomialPositionLinearMap _
    rw [map_sum]
  have hc := fischerComponent_eq hn f hM' hsum
  refine ⟨by simpa [M'] using hc 0 (by simp), fun s => ?_⟩
  by_cases hs : s ≤ d
  · simpa [M'] using hc (s + 1) (by simp; omega)
  · rw [fischerComponent_of_lt hn f (by omega), fischerComponent_of_lt hn g (by omega)]

/-! ## `∂` against powers of `x` -/

/-- `x` as the application of its bundled linear map; true by `rfl`. -/
theorem polynomialPosition_eq_linearMap (f : CliffordPolynomial n) :
    polynomialPosition f = polynomialPositionLinearMap f := rfl

/-- **`π_M` kills `x P_d`**: the monogenic projection of `x g` is `0`. -/
theorem homogeneousMonogenicProjection_polynomialPosition (hn : 0 < n) {d : ℕ}
    (f : HomogeneousCliffordPolynomial n (d + 1)) (g : HomogeneousCliffordPolynomial n d)
    (hf : f.1 = polynomialPosition g.1) :
    (homogeneousMonogenicProjectionLinearMap hn (d + 1) f).1 = 0 := by
  rw [homogeneousMonogenicProjection_eq_fischerComponent]
  exact (fischerComponent_of_eq_add_position hn f g (zero_mem _) (by rw [hf, zero_add])).1

/-- `f = π_M f + x h` with `h` homogeneous of degree `d`, for `f` of degree `d + 1`. -/
theorem exists_eq_monogenicProjection_add_polynomialPosition (hn : 0 < n) {d : ℕ}
    (f : HomogeneousCliffordPolynomial n (d + 1)) :
    ∃ h ∈ homogeneousCliffordSubmodule n d,
      f.1 = (homogeneousMonogenicProjectionLinearMap hn (d + 1) f).1 + polynomialPosition h := by
  refine ⟨∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (fischerComponent hn f (s + 1)),
    Submodule.sum_mem _ fun s hs => ?_, ?_⟩
  · have hs' : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h := polynomialPositionPower_mem_homogeneous s
      ((mem_homogeneousMonogenicSubmodule _).mp (fischerComponent_mem hn f (s := s + 1)
        (by omega))).1
    rwa [show d + 1 - (s + 1) + s = d by omega] at h
  · conv_lhs => rw [← sum_fischerComponent hn f]
    rw [Finset.sum_range_succ', homogeneousMonogenicProjection_eq_fischerComponent,
      polynomialPosition_eq_linearMap, map_sum]
    simp only [polynomialPositionPower_succ, polynomialPositionPower_zero,
      polynomialPosition_eq_linearMap]
    abel

/-- Coordinate multiplication commutes with `x`. -/
theorem polynomialCoordinateMultiplication_polynomialPosition (i : Fin n)
    (f : CliffordPolynomial n) :
    polynomialCoordinateMultiplication i (polynomialPosition f) =
      polynomialPosition (polynomialCoordinateMultiplication i f) := by
  rw [polynomialPosition_eq_sum, polynomialPosition_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, polynomialCoordinateMultiplication_comm_apply]

/-- **`π_M(xᵢ π_M g) = π_M(xᵢ g)`** ([BDeSES08, proof of Theorem 2], p. 4). -/
theorem monogenicProjection_coordinate_monogenicProjection (hn : 0 < n) {d : ℕ}
    (g : HomogeneousCliffordPolynomial n d) (i : Fin n) :
    (homogeneousMonogenicProjectionLinearMap hn (d + 1)
        ⟨polynomialCoordinateMultiplication i (homogeneousMonogenicProjectionLinearMap hn d g).1,
          polynomialCoordinateMultiplication_mem_homogeneous i
            ((mem_homogeneousMonogenicSubmodule _).mp
              (homogeneousMonogenicProjectionLinearMap hn d g).2).1⟩).1 =
      (homogeneousMonogenicProjectionLinearMap hn (d + 1)
        ⟨polynomialCoordinateMultiplication i g.1,
          polynomialCoordinateMultiplication_mem_homogeneous i g.2⟩).1 := by
  rcases d with _ | e
  · congr 3
  · obtain ⟨h, hh, hg⟩ := exists_eq_monogenicProjection_add_polynomialPosition hn g
    have hsplit : (⟨polynomialCoordinateMultiplication i g.1,
        polynomialCoordinateMultiplication_mem_homogeneous i g.2⟩ :
          HomogeneousCliffordPolynomial n (e + 1 + 1)) =
        ⟨polynomialCoordinateMultiplication i (homogeneousMonogenicProjectionLinearMap hn _ g).1,
          polynomialCoordinateMultiplication_mem_homogeneous i
            ((mem_homogeneousMonogenicSubmodule _).mp
              (homogeneousMonogenicProjectionLinearMap hn _ g).2).1⟩ +
        ⟨polynomialPosition (polynomialCoordinateMultiplication i h),
          polynomialPosition_mem_homogeneous (polynomialCoordinateMultiplication_mem_homogeneous i
            hh)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add]
      rw [hg, map_add, polynomialCoordinateMultiplication_polynomialPosition]
    have hz := homogeneousMonogenicProjection_polynomialPosition hn
      ⟨polynomialPosition (polynomialCoordinateMultiplication i h),
        polynomialPosition_mem_homogeneous (polynomialCoordinateMultiplication_mem_homogeneous i
          hh)⟩
      ⟨polynomialCoordinateMultiplication i h,
        polynomialCoordinateMultiplication_mem_homogeneous i hh⟩ rfl
    rw [hsplit, map_add, Submodule.coe_add, hz, add_zero]


/-- **`∂(x^{i+1} g) = −κ_{i+1} xⁱ g + (−1)^{i+1} x^{i+1} ∂g`** for `g` homogeneous of degree `d`,
`κ = positionPowerDiracConstant n d`. -/
theorem polynomialDirac_polynomialPositionPower_succ_of_mem {d : ℕ} {g : CliffordPolynomial n}
    (hg : g ∈ homogeneousCliffordSubmodule n d) (i : ℕ) :
    polynomialDirac (polynomialPositionPower (i + 1) g) =
      -(positionPowerDiracConstant n d (i + 1) • polynomialPositionPower i g) +
        ((-1 : ℝ) ^ (i + 1)) • polynomialPositionPower (i + 1) (polynomialDirac g) := by
  induction i with
  | zero =>
      rw [polynomialDirac_polynomialPositionPower_succ_eq hg 0]
      simp only [polynomialPositionPower_zero, polynomialPositionPower_succ,
        positionPowerDiracConstant]
      simp only [zero_add, Nat.not_even_one, ↓reduceIte, Nat.cast_one, pow_one]
      push_cast
      have : (1 : ℝ) + 2 * d + n - 1 = 2 * (d + 0 : ℕ) + n := by push_cast; ring
      rw [this]
      module
  | succ i ih =>
      rw [polynomialDirac_polynomialPositionPower_succ_eq hg (i + 1), ih]
      have hκ := positionPowerDiracConstant_succ_add (n := n) d (i + 1)
      simp only [polynomialPositionPower_succ, polynomialPosition_eq_linearMap, map_add, map_neg,
        map_smul]
      rw [show positionPowerDiracConstant n d (i + 1 + 1) =
        2 * ((i + 1 : ℕ) + d : ℝ) + n - positionPowerDiracConstant n d (i + 1) by
          rw [← hκ]; ring]
      push_cast
      rw [pow_succ (-1 : ℝ) (i + 1)]
      module

/-! ## The constants -/

/-- `γᵢ = i` for even `i`, `n + 2k − i − 1` for odd `i`: `∂(xⁱ g) = −γᵢ x^{i−1} g + ⋯` for `g` of
degree `k − i`. -/
def monogenicProjectionGap (n k i : ℕ) : ℝ :=
  if Even i then i else (n : ℝ) + 2 * k - i - 1

/-- `γᵢ` is the constant `κ_{k−i}(i)` of `∂(xⁱ M) = −κ x^{i−1} M`. -/
theorem monogenicProjectionGap_eq {k i : ℕ} (hi : i ≤ k) :
    monogenicProjectionGap n k i = positionPowerDiracConstant n (k - i) i := by
  unfold monogenicProjectionGap positionPowerDiracConstant
  split_ifs
  · rfl
  · rw [Nat.cast_sub hi]; ring

/-- `γᵢ ≠ 0` for `0 < i ≤ k`, `n ≥ 1`. -/
theorem monogenicProjectionGap_ne_zero (hn : 0 < n) {k i : ℕ} (hi0 : 0 < i) (hi : i ≤ k) :
    monogenicProjectionGap n k i ≠ 0 := by
  unfold monogenicProjectionGap
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hik : (i : ℝ) ≤ k := by exact_mod_cast hi
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
  split_ifs
  · positivity
  · linarith

/-- **The constants `c_{i,k}` of the monogenic projection**: `c_{0,k} = 1`,
`c_{i+1,k} = (−1)ⁱ c_{i,k} / γ_{i+1}`. -/
def monogenicProjectionCoeff (n k : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => (-1) ^ i * monogenicProjectionCoeff n k i / monogenicProjectionGap n k (i + 1)

/-- **`c_{2s,k} = (−1)ˢ / (2ˢ s! ∏_{i<s} (N − 2i))`** and
**`c_{2s+1,k} = (−1)ˢ / (2ˢ s! ∏_{i≤s} (N − 2i))`**, `N = n + 2k − 2`, by a joint induction. -/
theorem monogenicProjectionCoeff_even_and_odd (k s : ℕ) :
    monogenicProjectionCoeff n k (2 * s) =
      (-1) ^ s / (2 ^ s * s.factorial *
        ∏ i ∈ Finset.range s, ((n : ℝ) + 2 * k - 2 - 2 * i)) ∧
    monogenicProjectionCoeff n k (2 * s + 1) =
      (-1) ^ s / (2 ^ s * s.factorial *
        ∏ i ∈ Finset.range (s + 1), ((n : ℝ) + 2 * k - 2 - 2 * i)) := by
  induction s with
  | zero =>
      simp [monogenicProjectionCoeff, monogenicProjectionGap]
      ring
  | succ s ih =>
      obtain ⟨_, ho⟩ := ih
      have he : monogenicProjectionCoeff n k (2 * (s + 1)) =
          (-1) ^ (s + 1) / (2 ^ (s + 1) * (s + 1).factorial *
            ∏ i ∈ Finset.range (s + 1), ((n : ℝ) + 2 * k - 2 - 2 * i)) := by
        have hev : Even (2 * s + 1 + 1) := ⟨s + 1, by ring⟩
        rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, monogenicProjectionCoeff, ho,
          monogenicProjectionGap]
        simp only [hev, ↓reduceIte]
        rw [Nat.factorial_succ, pow_succ, pow_succ, Even.neg_one_pow (even_two_mul s),
          show ((2 * s + 1 + 1 : ℕ) : ℝ) = 2 * ((s : ℝ) + 1) by push_cast; ring]
        rw [mul_div_assoc', div_div]
        push_cast
        ring
      refine ⟨he, ?_⟩
      have hod : ¬ Even (2 * (s + 1) + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one _)
      rw [monogenicProjectionCoeff, he, monogenicProjectionGap]
      simp only [hod, ↓reduceIte]
      rw [Even.neg_one_pow (even_two_mul _), Finset.prod_range_succ _ (s + 1)]
      push_cast
      rw [one_mul, div_div, mul_assoc, show (n : ℝ) + 2 * k - (2 * ((s : ℝ) + 1) + 1) - 1 =
        (n : ℝ) + 2 * k - 2 - 2 * ((s : ℝ) + 1) by ring]

/-- The closed form of `c_{2s,k}`. -/
theorem monogenicProjectionCoeff_even (k s : ℕ) :
    monogenicProjectionCoeff n k (2 * s) =
      (-1) ^ s / (2 ^ s * s.factorial *
        ∏ i ∈ Finset.range s, ((n : ℝ) + 2 * k - 2 - 2 * i)) :=
  (monogenicProjectionCoeff_even_and_odd k s).1

/-- The closed form of `c_{2s+1,k}`. -/
theorem monogenicProjectionCoeff_odd (k s : ℕ) :
    monogenicProjectionCoeff n k (2 * s + 1) =
      (-1) ^ s / (2 ^ s * s.factorial *
        ∏ i ∈ Finset.range (s + 1), ((n : ℝ) + 2 * k - 2 - 2 * i)) :=
  (monogenicProjectionCoeff_even_and_odd k s).2

/-- `c_{i+1,k} γ_{i+1} = (−1)ⁱ c_{i,k}` for `i + 1 ≤ k`. -/
theorem monogenicProjectionCoeff_succ_mul (hn : 0 < n) {k i : ℕ} (hi : i + 1 ≤ k) :
    monogenicProjectionCoeff n k (i + 1) * monogenicProjectionGap n k (i + 1) =
      (-1) ^ i * monogenicProjectionCoeff n k i := by
  rw [monogenicProjectionCoeff, div_mul_cancel₀ _
    (monogenicProjectionGap_ne_zero hn (Nat.succ_pos i) hi)]

/-! ## The monogenic projection -/

/-- The operator `∑_{i ≤ k} c_{i,k} xⁱ ∂ⁱ`. -/
def monogenicProjectionSum (n k : ℕ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ i ∈ Finset.range (k + 1),
    monogenicProjectionCoeff n k i • polynomialPositionPower i (polynomialDiracIterate i f)

/-- `xⁱ ∂ⁱ f` has the degree `k` of `f`, for `i ≤ k`. -/
theorem polynomialPositionPower_diracIterate_mem {k i : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) (hi : i ≤ k) :
    polynomialPositionPower i (polynomialDiracIterate i f) ∈ homogeneousCliffordSubmodule n k := by
  have h := polynomialPositionPower_mem_homogeneous i (polynomialDiracIterate_mem_homogeneous i hf)
  rwa [Nat.sub_add_cancel hi] at h

/-- `∂` kills `∑ c_{i,k} xⁱ ∂ⁱ f` for `f` homogeneous of degree `k`. -/
theorem polynomialDirac_monogenicProjectionSum (hn : 0 < n) {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialDirac (monogenicProjectionSum n k f) = 0 := by
  set u : ℕ → CliffordPolynomial n := fun i =>
    ((-1 : ℝ) ^ i * monogenicProjectionCoeff n k i) •
      polynomialPositionPower i (polynomialDiracIterate (i + 1) f) with hu
  have hstep : ∀ i ∈ Finset.range k,
      polynomialDirac (monogenicProjectionCoeff n k (i + 1) •
        polynomialPositionPower (i + 1) (polynomialDiracIterate (i + 1) f)) = u (i + 1) - u i := by
    intro i hi
    have hik : i + 1 ≤ k := Finset.mem_range.mp hi
    have hg := polynomialDiracIterate_mem_homogeneous (i + 1) hf
    rw [← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply,
      polynomialDirac_polynomialPositionPower_succ_of_mem hg i,
      ← monogenicProjectionGap_eq hik, ← polynomialDiracIterate_succ]
    have hc := monogenicProjectionCoeff_succ_mul hn hik
    simp only [hu, smul_add, smul_neg, smul_smul]
    rw [mul_comm (monogenicProjectionCoeff n k (i + 1)) (monogenicProjectionGap n k (i + 1)),
      mul_comm (monogenicProjectionGap n k (i + 1)), hc, pow_succ]
    module
  rw [monogenicProjectionSum, ← polynomialDiracLinearMap_apply, map_sum, Finset.sum_range_succ']
  simp only [polynomialDiracLinearMap_apply]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub]
  simp only [hu, polynomialDiracIterate_zero,
    polynomialPositionPower_zero, monogenicProjectionCoeff, pow_zero, one_mul, one_smul,
    polynomialDiracIterate_succ]
  have hz : polynomialPositionPower k (0 : CliffordPolynomial n) = 0 := by
    rw [← polynomialPositionPowerLinearMap_apply, map_zero]
  have h0 := polynomialDiracIterate_succ_degree_eq_zero hf
  rw [polynomialDiracIterate_succ] at h0
  rw [h0, hz, smul_zero]
  abel

/-- **[BDeSES08, Introduction, p. 1] (from [7])**: the monogenic projection of `f ∈ P_k` is
`π_M f = f + c_{1,k} x∂f + c_{2,k} x²∂²f + ⋯ + c_{k,k} xᵏ∂ᵏ f`. -/
theorem homogeneousMonogenicProjection_eq_sum (hn : 0 < n) {k : ℕ}
    (f : HomogeneousCliffordPolynomial n k) :
    (homogeneousMonogenicProjectionLinearMap hn k f).1 =
      ∑ i ∈ Finset.range (k + 1),
        monogenicProjectionCoeff n k i •
          polynomialPositionPower i (polynomialDiracIterate i f.1) := by
  rcases k with _ | d
  · rw [Finset.sum_range_one]
    simp only [monogenicProjectionCoeff, one_smul, polynomialPositionPower_zero,
      polynomialDiracIterate_zero]
    rw [homogeneousMonogenicProjection_eq_fischerComponent]
    simpa using sum_fischerComponent hn f
  · have hQ : monogenicProjectionSum n (d + 1) f.1 ∈ homogeneousMonogenicSubmodule n (d + 1) := by
      rw [mem_homogeneousMonogenicSubmodule]
      refine ⟨Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _
        (polynomialPositionPower_diracIterate_mem f.2 (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hi))), polynomialDirac_monogenicProjectionSum hn f.2⟩
    let g : CliffordPolynomial n := ∑ i ∈ Finset.range (d + 1),
      monogenicProjectionCoeff n (d + 1) (i + 1) •
        polynomialPositionPower i (polynomialDiracIterate (i + 1) f.1)
    have hg : g ∈ homogeneousCliffordSubmodule n d := by
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ ?_
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h := polynomialPositionPower_mem_homogeneous i
        (polynomialDiracIterate_mem_homogeneous (i + 1) f.2)
      rwa [show d + 1 - (i + 1) + i = d by omega] at h
    have hf : f.1 = monogenicProjectionSum n (d + 1) f.1 + polynomialPosition (-g) := by
      rw [monogenicProjectionSum, Finset.sum_range_succ', polynomialPosition_eq_linearMap,
        map_neg, map_sum]
      simp only [map_smul, ← polynomialPosition_eq_linearMap, ← polynomialPositionPower_succ,
        polynomialPositionPower_zero, polynomialDiracIterate_zero, monogenicProjectionCoeff,
        one_smul]
      abel
    have h := (fischerComponent_of_eq_add_position hn f ⟨-g, Submodule.neg_mem _ hg⟩ hQ hf).1
    rw [homogeneousMonogenicProjection_eq_fischerComponent, h, monogenicProjectionSum]

/-! ## The other Fischer projections -/

/-- `∂ʲ` is the `j`-th power of the bundled Dirac operator. -/
theorem polynomialDiracIterate_eq_pow (j : ℕ) (f : CliffordPolynomial n) :
    polynomialDiracIterate j f = (polynomialDiracLinearMap ^ j) f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [polynomialDiracIterate_succ, ih, pow_succ', Module.End.mul_apply,
      polynomialDiracLinearMap_apply]

/-- `∂ⁱ ∂ʲ = ∂^{i+j}`. -/
theorem polynomialDiracIterate_iterate (i j : ℕ) (f : CliffordPolynomial n) :
    polynomialDiracIterate i (polynomialDiracIterate j f) = polynomialDiracIterate (i + j) f := by
  rw [polynomialDiracIterate_eq_pow, polynomialDiracIterate_eq_pow, polynomialDiracIterate_eq_pow,
    pow_add, Module.End.mul_apply]

/-- The constant of `∂ʲ(x^{j+r} M) = a_j(r) x^r M`: `(−1)ʲ ∏_{u<j} κ(r + u + 1)`. -/
def fischerDiracConstant (n l j r : ℕ) : ℝ :=
  (-1) ^ j * ∏ u ∈ Finset.range j, positionPowerDiracConstant n l (r + u + 1)

/-- **`∂ʲ(x^{j+r} M) = (−1)ʲ ∏_{u<j} κ(r + u + 1) · xʳ M`** for `M` homogeneous monogenic of
degree `l`. -/
theorem polynomialDiracIterate_positionPower_monogenic {l : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n l) (j r : ℕ) :
    polynomialDiracIterate j (polynomialPositionPower (j + r) M) =
      fischerDiracConstant n l j r • polynomialPositionPower r M := by
  rw [mem_homogeneousMonogenicSubmodule] at hM
  induction j generalizing r with
  | zero => simp [fischerDiracConstant]
  | succ j ih =>
      rw [show j + 1 + r = j + (r + 1) by ring, polynomialDiracIterate_succ, ih,
        ← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply,
        polynomialDirac_polynomialPositionPower_succ hM.1 hM.2, smul_neg, smul_smul,
        fischerDiracConstant, fischerDiracConstant, Finset.prod_range_succ' _ j, pow_succ]
      rw [← neg_smul]
      congr 1
      simp only [add_zero, show ∀ u, r + (u + 1) + 1 = r + 1 + u + 1 from fun u => by ring]
      ring

/-- `∂ʲ` kills `xᵗ M` for `t < j`. -/
theorem polynomialDiracIterate_polynomialPositionPower_of_lt {l : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n l) {j t : ℕ} (h : t < j) :
    polynomialDiracIterate j (polynomialPositionPower t M) = 0 := by
  have h0 : polynomialDiracIterate (t + 1) (polynomialPositionPower t M) = 0 := by
    have h1 := polynomialDiracIterate_positionPower_monogenic hM t 0
    rw [add_zero] at h1
    rw [polynomialDiracIterate_succ, h1, polynomialPositionPower_zero,
      ← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply,
      ((mem_homogeneousMonogenicSubmodule M).mp hM).2, smul_zero]
  have := polynomialDiracIterate_eq_zero_add h0 (j - (t + 1))
  rwa [show t + 1 + (j - (t + 1)) = j by omega] at this

/-- `(−1)ʲ ∏_{u<j} κ(r + u + 1) ≠ 0` for `n ≥ 1`. -/
theorem fischerDiracConstant_ne_zero (hn : 0 < n) (l j r : ℕ) : fischerDiracConstant n l j r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun _ _ =>
    (positionPowerDiracConstant_succ_pos hn l _).ne')

/-- **`∂ˢ f` has the components `a_s(r) M_{s+r}`**: the Fischer component `0` of `∂ˢ f` is
`(−1)ˢ ∏_{u<s} κ(u + 1) · Mₛ`. -/
theorem fischerComponent_polynomialDiracIterate (hn : 0 < n) {k s : ℕ} (hs : s ≤ k)
    (f : HomogeneousCliffordPolynomial n k) :
    fischerComponent hn (⟨polynomialDiracIterate s f.1,
        polynomialDiracIterate_mem_homogeneous s f.2⟩ :
          HomogeneousCliffordPolynomial n (k - s)) 0 =
      fischerDiracConstant n (k - s) s 0 • fischerComponent hn f s := by
  set M : ℕ → CliffordPolynomial n := fun r =>
    fischerDiracConstant n (k - s - r) s r • fischerComponent hn f (s + r) with hMdef
  have hM : ∀ r ∈ Finset.range (k - s + 1), M r ∈ homogeneousMonogenicSubmodule n (k - s - r) := by
    intro r hr
    have hr' : r ≤ k - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have := fischerComponent_mem hn f (s := s + r) (by omega)
    rw [show k - (s + r) = k - s - r by omega] at this
    exact Submodule.smul_mem _ _ this
  have hsum : polynomialDiracIterate s f.1 =
      ∑ r ∈ Finset.range (k - s + 1), polynomialPositionPower r (M r) := by
    conv_lhs => rw [← sum_fischerComponent hn f]
    rw [polynomialDiracIterate_sum, show k + 1 = s + (k - s + 1) by omega, Finset.sum_range_add]
    rw [Finset.sum_eq_zero fun t ht => polynomialDiracIterate_polynomialPositionPower_of_lt
      (fischerComponent_mem hn f (s := t) (by simp at ht; omega)) (Finset.mem_range.mp ht),
      zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ k - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hmem := fischerComponent_mem hn f (s := s + r) (by omega)
    rw [polynomialDiracIterate_positionPower_monogenic hmem, show k - (s + r) = k - s - r by omega,
      ← polynomialPositionPowerLinearMap_apply r (M r)]
    simp only [hMdef, map_smul, polynomialPositionPowerLinearMap_apply]
  have := fischerComponent_eq hn (⟨polynomialDiracIterate s f.1,
    polynomialDiracIterate_mem_homogeneous s f.2⟩ : HomogeneousCliffordPolynomial n (k - s)) hM
    hsum 0 (by simp)
  rw [this, hMdef]
  simp

/-- **[BDeSES08, Introduction, p. 1] (from [7])**: the projection onto the Fischer piece
`xˢ M_{k−s}` is a differential operator of order `k` with terms of order `s, …, k` only:
`xˢ Mₛ = γ'⁻¹ ∑_{i ≤ k−s} c_{i,k−s} x^{s+i} ∂^{s+i} f`, `γ' = (−1)ˢ ∏_{u<s} κ(u + 1)`. -/
theorem polynomialPositionPower_fischerComponent (hn : 0 < n) {k s : ℕ} (hs : s ≤ k)
    (f : HomogeneousCliffordPolynomial n k) :
    polynomialPositionPower s (fischerComponent hn f s) =
      (fischerDiracConstant n (k - s) s 0)⁻¹ •
        ∑ i ∈ Finset.range (k - s + 1), monogenicProjectionCoeff n (k - s) i •
          polynomialPositionPower (s + i) (polynomialDiracIterate (s + i) f.1) := by
  have h := homogeneousMonogenicProjection_eq_sum hn
    (⟨polynomialDiracIterate s f.1, polynomialDiracIterate_mem_homogeneous s f.2⟩ :
      HomogeneousCliffordPolynomial n (k - s))
  rw [homogeneousMonogenicProjection_eq_fischerComponent,
    fischerComponent_polynomialDiracIterate hn hs] at h
  have hne := fischerDiracConstant_ne_zero hn (k - s) s 0
  have h' : fischerComponent hn f s = (fischerDiracConstant n (k - s) s 0)⁻¹ •
      ∑ i ∈ Finset.range (k - s + 1), monogenicProjectionCoeff n (k - s) i •
        polynomialPositionPower i (polynomialDiracIterate i (polynomialDiracIterate s f.1)) := by
    rw [← h, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [h', ← polynomialPositionPowerLinearMap_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, polynomialPositionPowerLinearMap_apply, ← polynomialPositionPower_add,
    polynomialDiracIterate_iterate, add_comm i s]

/-! ## The projections as polynomials in `Γ` -/

/-- **`P(Γ) f = ∑ₛ P(dₛ) xˢ Mₛ`**, `dₛ = angularEigenvalue n k s`, for `f ∈ P_k`. -/
theorem aeval_polynomialAngular_apply (hn : 0 < n) {k : ℕ}
    (f : HomogeneousCliffordPolynomial n k) (P : ℝ[X]) :
    aeval polynomialAngularLinearMap P f.1 =
      ∑ s ∈ Finset.range (k + 1),
        P.eval (angularEigenvalue n k s) • polynomialPositionPower s (fischerComponent hn f s) := by
  conv_lhs => rw [← sum_fischerComponent hn f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs => Module.End.aeval_apply_of_mem_apply_eq_smul ?_
  have hmem := fischerComponent_mem hn f (s := s) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  rw [mem_homogeneousMonogenicSubmodule] at hmem
  rw [polynomialAngularLinearMap_apply, polynomialAngular_polynomialPositionPower hmem.1 hmem.2,
    angularEigenvalue]

/-- **The projection polynomial of [BDeSES08, Theorem 1A]**:
`∏_{ℓ ≤ k, ℓ ≠ j} (X − d_ℓ)/(d_j − d_ℓ)`, `d_ℓ = angularEigenvalue n k ℓ`. -/
def angularProjectionPolynomial (n k j : ℕ) : ℝ[X] :=
  ∏ l ∈ (Finset.range (k + 1)).erase j,
    C (angularEigenvalue n k j - angularEigenvalue n k l)⁻¹ * (X - C (angularEigenvalue n k l))

/-- The projection polynomial is the Lagrange basis polynomial of the nodes `d_ℓ`, `ℓ ≤ k`. -/
theorem angularProjectionPolynomial_eq_basis (n k j : ℕ) :
    angularProjectionPolynomial n k j =
      Lagrange.basis (Finset.range (k + 1)) (angularEigenvalue n k) j := rfl

/-- The eigenvalues `d_ℓ`, `ℓ ≤ k`, are pairwise distinct for `n ≥ 1`. -/
theorem angularEigenvalue_injOn_range (hn : 0 < n) (k : ℕ) :
    Set.InjOn (angularEigenvalue n k) (Finset.range (k + 1) : Set ℕ) :=
  fun _ hs _ ht h => angularEigenvalue_injOn hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) h

/-- **[BDeSES08, Theorem 1A], p. 3**: `∏_{ℓ ≠ j} (Γ − d_ℓ)/(d_j − d_ℓ)` is the projection of
`P_k` onto `xʲ M_{k−j}`. -/
theorem aeval_angularProjectionPolynomial (hn : 0 < n) {k j : ℕ} (hj : j ≤ k)
    (f : HomogeneousCliffordPolynomial n k) :
    aeval polynomialAngularLinearMap (angularProjectionPolynomial n k j) f.1 =
      polynomialPositionPower j (fischerComponent hn f j) := by
  have hjs : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  rw [aeval_polynomialAngular_apply hn, Finset.sum_eq_single j]
  · rw [angularProjectionPolynomial_eq_basis,
      Lagrange.eval_basis_self (angularEigenvalue_injOn_range hn k) hjs, one_smul]
  · intro t ht htj
    rw [angularProjectionPolynomial_eq_basis, Lagrange.eval_basis_of_ne (Ne.symm htj) ht,
      zero_smul]
  · intro h; exact absurd hjs h

/-- `∏_{ℓ ≠ j} (Γ − d_ℓ)/(d_j − d_ℓ)` is a polynomial of degree `k` in `Γ`
([BDeSES08, p. 3]: "differential operators … of order `k`"). -/
theorem natDegree_angularProjectionPolynomial (hn : 0 < n) {k j : ℕ} (hj : j ≤ k) :
    (angularProjectionPolynomial n k j).natDegree = k := by
  rw [angularProjectionPolynomial_eq_basis, Lagrange.natDegree_basis
    (angularEigenvalue_injOn_range hn k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    Finset.card_range, Nat.add_sub_cancel]

/-- The values `c_ℓ = ℓ(ℓ + n − 1)` of the shifted Casimir operator `−Γ(n − 1 − Γ)` on
`x^{k−ℓ} M_ℓ`. -/
def casimirProjectionValue (n l : ℕ) : ℝ := l * (l + n - 1)

/-- The values `c_ℓ = ℓ(ℓ + n − 1)` are pairwise distinct for `n ≥ 1`. -/
theorem casimirProjectionValue_injective (hn : 0 < n) :
    Function.Injective (casimirProjectionValue n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmono : StrictMono (casimirProjectionValue n) := by
    refine strictMono_nat_of_lt_succ fun l => ?_
    unfold casimirProjectionValue
    push_cast
    nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  exact hmono.injective

/-- `−d(n − 1 − d) = c_{k−s}` at the eigenvalue `d = d_s` of `Γ` on `xˢ M_{k−s}`. -/
theorem neg_angularEigenvalue_mul (k s : ℕ) :
    -(angularEigenvalue n k s * ((n : ℝ) - 1 - angularEigenvalue n k s)) =
      casimirProjectionValue n (k - s) := by
  unfold angularEigenvalue casimirProjectionValue
  split_ifs <;> ring

/-- **The projection polynomial of [BDeSES08, Theorem 1]**:
`∏_{ℓ ≤ k, ℓ ≠ j} (−X(n − 1 − X) − c_ℓ)/(c_j − c_ℓ)`. -/
def casimirProjectionPolynomial (n k j : ℕ) : ℝ[X] :=
  ∏ l ∈ (Finset.range (k + 1)).erase j,
    C (casimirProjectionValue n j - casimirProjectionValue n l)⁻¹ *
      (-(X * (C ((n : ℝ) - 1) - X)) - C (casimirProjectionValue n l))

/-- The projection polynomial of Theorem 1 is the Lagrange basis polynomial of the nodes `c_ℓ`,
`ℓ ≤ k`, composed with `−X(n − 1 − X)`. -/
theorem casimirProjectionPolynomial_eq_comp (n k j : ℕ) :
    casimirProjectionPolynomial n k j =
      (Lagrange.basis (Finset.range (k + 1)) (casimirProjectionValue n) j).comp
        (-(X * (C ((n : ℝ) - 1) - X))) := by
  rw [casimirProjectionPolynomial, Lagrange.basis, prod_comp]
  simp [Lagrange.basisDivisor, mul_comp]

/-- **[BDeSES08, Theorem 1], pp. 2–3**: `∏_{ℓ ≠ j} (−Γ(n − 1 − Γ) − c_ℓ)/(c_j − c_ℓ)` is the
projection of `P_k` onto `x^{k−j} Mⱼ`. -/
theorem aeval_casimirProjectionPolynomial (hn : 0 < n) {k j : ℕ} (hj : j ≤ k)
    (f : HomogeneousCliffordPolynomial n k) :
    aeval polynomialAngularLinearMap (casimirProjectionPolynomial n k j) f.1 =
      polynomialPositionPower (k - j) (fischerComponent hn f (k - j)) := by
  have hinj : Set.InjOn (casimirProjectionValue n) (Finset.range (k + 1) : Set ℕ) :=
    (casimirProjectionValue_injective hn).injOn
  have hjs : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  rw [aeval_polynomialAngular_apply hn, Finset.sum_eq_single (k - j)]
  · rw [casimirProjectionPolynomial_eq_comp, eval_comp]
    simp only [eval_neg, eval_mul, eval_X, eval_sub, eval_C]
    rw [neg_angularEigenvalue_mul, Nat.sub_sub_self hj, Lagrange.eval_basis_self hinj hjs,
      one_smul]
  · intro t ht htj
    rw [casimirProjectionPolynomial_eq_comp, eval_comp]
    simp only [eval_neg, eval_mul, eval_X, eval_sub, eval_C]
    have ht' : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [neg_angularEigenvalue_mul, Lagrange.eval_basis_of_ne (by omega)
      (Finset.mem_range.mpr (by omega)), zero_smul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- `∏_{ℓ ≠ j} (−Γ(n − 1 − Γ) − c_ℓ)/(c_j − c_ℓ)` is a polynomial of degree `2k` in `Γ`
([BDeSES08, p. 3]: "differential operators … of order `2k`"). -/
theorem natDegree_casimirProjectionPolynomial (hn : 0 < n) {k j : ℕ} (hj : j ≤ k) :
    (casimirProjectionPolynomial n k j).natDegree = 2 * k := by
  have hq : (-(X * (C ((n : ℝ) - 1) - X))).natDegree = 2 := by
    rw [show -(X * (C ((n : ℝ) - 1) - X)) = X ^ 2 - C ((n : ℝ) - 1) * X by ring]
    compute_degree!
  rw [casimirProjectionPolynomial_eq_comp, natDegree_comp, Lagrange.natDegree_basis
    (casimirProjectionValue_injective hn).injOn (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    Finset.card_range, hq]
  omega

/-! ## The values printed in [BDeSES08, Theorem 1A] -/

/-- The eigenvalues of `Γ` as printed in [BDeSES08, Theorem 1A]: `−ℓ` for `ℓ` even, `n + ℓ` for
`ℓ` odd. -/
def printedAngularValue (n l : ℕ) : ℝ := if Even l then -(l : ℝ) else n + l

/-- **The printed value `d₁ = n + 1` is not an eigenvalue of `Γ` on `P_1`**: there the eigenvalues
are `−1` (on `M_1`) and `n − 1` (on `x M_0`). -/
theorem not_forall_exists_polynomialAngular_eq_printed (hn : 0 < n) :
    ¬ ∀ k l, l ≤ k → ∃ f ∈ homogeneousCliffordSubmodule n k, f ≠ 0 ∧
      polynomialAngular f = printedAngularValue n l • f := by
  intro h
  obtain ⟨f, hf, hf0, hΓ⟩ := h 1 1 le_rfl
  obtain ⟨s, hs, -, -, -, -, hμ⟩ :=
    exists_eq_polynomialPositionPower_of_polynomialAngular_eq_smul hn hf hf0 hΓ
  unfold printedAngularValue angularEigenvalue at hμ
  interval_cases s <;> simp at hμ <;> linarith

end CliffordAnalysis

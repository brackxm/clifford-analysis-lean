/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.VectorPowerEigen
public import CliffordAnalysis.Polynomial.FischerFull
public import CliffordAnalysis.Polynomial.PositionPowerDirac
public import CliffordAnalysis.Smooth.Rodrigues

/-!
# Eigenfunctions of `∂ₓ` as series `∑ₖ Eₖ(−λx) Pₖ(x)`, degree by degree

[DSS92, III.2.4, p. 327] closes with the claim that every real analytic eigenfunction
`∂ₓ f = λ f` has the form `f(x) = ∑ₖ Eₖ(−λx) Pₖ(x)`, `Pₖ` spherical monogenics, "it suffices to
decompose `f` into a series of spherical monogenics". Here that claim is proved on the level of
homogeneous components, on `ℝⁿ` with values in `Cl_{0,n}`, `λ` real.

**The Taylor terms of `Eₖ(−λx) Pₖ(x)`.** With `κₖ(t)` the constant of
`∂ₓ(xᵗ Pₖ) = −κₖ(t) xᵗ⁻¹ Pₖ` (`positionPowerDiracConstant`: `t` for even `t`, `t + 2k + n − 1`
for odd `t`), put `aₖ,₀ = 1`, `aₖ,ₛ₊₁ = −aₖ,ₛ / κₖ(s + 1)` (`eigenCoeff`):

* `eigenCoeff_two_mul`, `eigenCoeff_two_mul_add_one` — `aₖ,₂ᵢ = (−1)ⁱ cᵢ`,
  `aₖ,₂ᵢ₊₁ = 2(i + 1)(−1)ⁱ cᵢ₊₁`, `cᵢ` the coefficients of `α` in
  `Eₖ(x) = α(|x|²) − 2x α'(|x|²)` (`axialExpCoeff`, `Axial/AxialExponential.lean`);
* `hasSum_axialEigenfunction` — **`Eₖ(−λx) Pₖ(x) = ∑ₛ aₖ,ₛ λˢ xˢ Pₖ(x)`** at every `x`, `λ ≠ 0`
  (in coordinates), by `x² = −|x|²`: the degree `k + s` term is `eigenSeriesTerm`;
* `polynomialDirac_eigenSeriesTerm_succ` — `∂ₓ(aₖ,ₛ₊₁ λˢ⁺¹ xˢ⁺¹ Pₖ) = λ aₖ,ₛ λˢ xˢ Pₖ` for `Pₖ`
  homogeneous monogenic, the termwise form of `(∂ₓ − λ) Eₖ(−λx) Pₖ(x) = 0`.

**The expansion.** The homogeneous components `fⱼ` of an eigenfunction satisfy
`fⱼ ∈ P(j)` and `∂ₓ fⱼ₊₁ = λ fⱼ` (`IsDiracEigenSequence`). Then:

* `eigenMonogenicPart` — `Pⱼ = fⱼ − ∑_{k<j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ`, recursively;
  `eigenMonogenicPart_mem` — **each `Pⱼ` is a spherical monogenic of degree `j`**, since
  `∂ₓ` maps the subtracted sum to `λ fⱼ₋₁`;
* `eq_sum_eigenSeriesTerm` — **`fⱼ = ∑_{k≤j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ`**, the degree-`j` part of
  `∑ₖ Eₖ(−λx) Pₖ(x)`; `eq_eigenMonogenicPart_of_eq_sum` — the `Pₖ` are unique;
* `isDiracEigenSequence_sum_eigenSeriesTerm` — conversely every choice of spherical monogenics
  `Pₖ ∈ M⁺(k)` gives an eigen-sequence; `isDiracEigenSequence_iff` — both directions, and
  `existsUnique_eq_sum_eigenSeriesTerm`;
* `hasSum_eigenSequence_and_hasSum_axialEigenfunction` — **`∑ⱼ fⱼ(x) = ∑ₖ Eₖ(−λx) Pₖ(x)`** at a
  point `x` where the double series `∑ₖ,ₛ aₖ,ₛ λˢ xˢ Pₖ(x)` is summable.

The passage from a real analytic `f` to its homogeneous components, and the summability of the
double series near `0`, are `GeneralizedTaylor/EigenTaylor.lean`, where the expansion holds
pointwise near `0`; here it holds degree by degree and, under the summability hypothesis, pointwise.
The source's `λ ∈ ℂ \ {0}` and complex `Pₖ` are a real `λ ≠ 0` and `Cl_{0,n}`-valued `Pₖ` here (as
in `Axial/VectorPowerEigen.lean`); the degree-by-degree statements hold for every real `λ`, `λ = 0`
giving `fⱼ = Pⱼ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The Taylor coefficients of `Eₖ(−λx) Pₖ(x)` -/

/-- **The coefficients `aₖ,ₛ`** [DSS92, III.2.4, p. 327]: `aₖ,₀ = 1`,
`aₖ,ₛ₊₁ = −aₖ,ₛ / κₖ(s + 1)`, `κₖ` the constant of `∂ₓ(xᵗ Pₖ) = −κₖ(t) xᵗ⁻¹ Pₖ`; so that
`Eₖ(−λx) Pₖ(x) = ∑ₛ aₖ,ₛ λˢ xˢ Pₖ(x)` (`hasSum_axialEigenfunction`). -/
def eigenCoeff (n k : ℕ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => -eigenCoeff n k s / positionPowerDiracConstant n k (s + 1)

/-- `κₖ(t) > 0` for `t ≥ 1` and `n + 2k ≥ 1`; `positionPowerDiracConstant_succ_pos` takes
`n ≥ 1`. -/
theorem positionPowerDiracConstant_succ_pos_of_one_le {k : ℕ} (hnk : 1 ≤ n + 2 * k) (s : ℕ) :
    0 < positionPowerDiracConstant n k (s + 1) := by
  unfold positionPowerDiracConstant
  split_ifs
  · positivity
  · have h : (1 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
    push_cast
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith

/-- `aₖ,ₛ₊₁ κₖ(s + 1) = −aₖ,ₛ`. -/
theorem eigenCoeff_succ_mul {k : ℕ} (hnk : 1 ≤ n + 2 * k) (s : ℕ) :
    eigenCoeff n k (s + 1) * positionPowerDiracConstant n k (s + 1) = -eigenCoeff n k s := by
  rw [eigenCoeff, div_mul_cancel₀ _ (positionPowerDiracConstant_succ_pos_of_one_le hnk s).ne']

/-- **Even coefficients** `aₖ,₂ᵢ = (−1)ⁱ cᵢ` and **odd coefficients**
`aₖ,₂ᵢ₊₁ = 2(i + 1)(−1)ⁱ cᵢ₊₁`, `cᵢ = axialExpCoeff (n + 2k) i`
[DSS92, III.2.4, p. 326]. -/
theorem eigenCoeff_two_mul_and {k : ℕ} (hnk : 1 ≤ n + 2 * k) (i : ℕ) :
    eigenCoeff n k (2 * i) = (-1) ^ i * axialExpCoeff ((n : ℝ) + 2 * k) i ∧
      eigenCoeff n k (2 * i + 1) =
        2 * ((i : ℝ) + 1) * (-1) ^ i * axialExpCoeff ((n : ℝ) + 2 * k) (i + 1) := by
  have hν : (1 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
  have hodd : ∀ i : ℕ, positionPowerDiracConstant n k (2 * i + 1) =
      (n : ℝ) + 2 * k + 2 * i := by
    intro i
    have : ¬ Even (2 * i + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i)
    simp only [positionPowerDiracConstant, this, ↓reduceIte]
    push_cast
    ring
  have heven : ∀ i : ℕ, positionPowerDiracConstant n k (2 * i + 2) = 2 * (i : ℝ) + 2 := by
    intro i
    have : Even (2 * i + 2) := ⟨i + 1, by ring⟩
    simp only [positionPowerDiracConstant, this, ↓reduceIte]
    push_cast
    ring
  have hstep : ∀ i : ℕ,
      eigenCoeff n k (2 * i) = (-1) ^ i * axialExpCoeff ((n : ℝ) + 2 * k) i →
        eigenCoeff n k (2 * i + 1) =
          2 * ((i : ℝ) + 1) * (-1) ^ i * axialExpCoeff ((n : ℝ) + 2 * k) (i + 1) := by
    intro i h
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hpos : (n : ℝ) + 2 * k + 2 * i ≠ 0 := by linarith
    rw [eigenCoeff, hodd, h, axialExpCoeff]
    field_simp
  induction i with
  | zero =>
    have h0 : eigenCoeff n k (2 * 0) = (-1) ^ 0 * axialExpCoeff ((n : ℝ) + 2 * k) 0 := by
      simp [eigenCoeff, axialExpCoeff]
    exact ⟨h0, hstep 0 h0⟩
  | succ i ih =>
    have h1 : eigenCoeff n k (2 * (i + 1)) =
        (-1) ^ (i + 1) * axialExpCoeff ((n : ℝ) + 2 * k) (i + 1) := by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, eigenCoeff, ih.2,
        show 2 * i + 1 + 1 = 2 * i + 2 by ring, heven]
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      field_simp
      ring
    exact ⟨h1, hstep (i + 1) h1⟩

/-- `aₖ,₂ᵢ = (−1)ⁱ cᵢ` [DSS92, III.2.4, p. 326]. -/
theorem eigenCoeff_two_mul {k : ℕ} (hnk : 1 ≤ n + 2 * k) (i : ℕ) :
    eigenCoeff n k (2 * i) = (-1) ^ i * axialExpCoeff ((n : ℝ) + 2 * k) i :=
  (eigenCoeff_two_mul_and hnk i).1

/-- `aₖ,₂ᵢ₊₁ = 2(i + 1)(−1)ⁱ cᵢ₊₁` [DSS92, III.2.4, p. 326]. -/
theorem eigenCoeff_two_mul_add_one {k : ℕ} (hnk : 1 ≤ n + 2 * k) (i : ℕ) :
    eigenCoeff n k (2 * i + 1) =
      2 * ((i : ℝ) + 1) * (-1) ^ i * axialExpCoeff ((n : ℝ) + 2 * k) (i + 1) :=
  (eigenCoeff_two_mul_and hnk i).2

/-- **The degree-`k + s` Taylor term `aₖ,ₛ λˢ xˢ Pₖ` of `Eₖ(−λx) Pₖ(x)`** [DSS92, III.2.4,
p. 327], as a Clifford polynomial. -/
def eigenSeriesTerm (n k : ℕ) (lam : ℝ) (P : CliffordPolynomial n) (s : ℕ) :
    CliffordPolynomial n :=
  (eigenCoeff n k s * lam ^ s) • polynomialPositionPower s P

/-- The term `aₖ,ₛ λˢ xˢ Pₖ` is homogeneous of degree `k + s`. -/
theorem eigenSeriesTerm_mem_homogeneous {k : ℕ} (lam : ℝ) {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (s : ℕ) :
    eigenSeriesTerm n k lam P s ∈ homogeneousCliffordSubmodule n (k + s) :=
  Submodule.smul_of_tower_mem _ _ (polynomialPositionPower_mem_homogeneous s hP)

/-- `aₖ,₀ λ⁰ x⁰ Pₖ = Pₖ`. -/
@[simp]
theorem eigenSeriesTerm_zero (k : ℕ) (lam : ℝ) (P : CliffordPolynomial n) :
    eigenSeriesTerm n k lam P 0 = P := by
  simp [eigenSeriesTerm, eigenCoeff]

/-- `∂ₓ` of a real multiple. -/
theorem polynomialDirac_real_smul (c : ℝ) (P : CliffordPolynomial n) :
    polynomialDirac (c • P) = c • polynomialDirac P := by
  rw [← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply]

/-- **The termwise eigen-relation** [DSS92, III.2.4, p. 327]: for `Pₖ` homogeneous monogenic of
degree `k`, `n + 2k ≥ 1`, `∂ₓ(aₖ,ₛ₊₁ λˢ⁺¹ xˢ⁺¹ Pₖ) = λ aₖ,ₛ λˢ xˢ Pₖ`. -/
theorem polynomialDirac_eigenSeriesTerm_succ {k : ℕ} (hnk : 1 ≤ n + 2 * k) (lam : ℝ)
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic P) (s : ℕ) :
    polynomialDirac (eigenSeriesTerm n k lam P (s + 1)) = lam • eigenSeriesTerm n k lam P s := by
  rw [eigenSeriesTerm, polynomialDirac_real_smul,
    polynomialDirac_polynomialPositionPower_succ hP hmono s, eigenSeriesTerm, smul_neg, smul_smul,
    smul_smul, ← neg_smul]
  congr 1
  have h := eigenCoeff_succ_mul hnk (k := k) s
  linear_combination (-lam ^ (s + 1)) * h

/-! ## `Eₖ(−λx) Pₖ(x)` as the sum of its Taylor terms -/

/-- **`Eₖ(−λx) Pₖ(x) = ∑ₛ aₖ,ₛ λˢ xˢ Pₖ(x)`** [DSS92, III.2.4, pp. 326–327]: at every `x ∈ ℝⁿ`,
`λ ≠ 0`, `n + 2k ≥ 1`, in coordinates. The even terms are `cᵢ (λ²|x|²)ⁱ Pₖ(x)` and the odd
ones `2λ(i + 1) cᵢ₊₁ (λ²|x|²)ⁱ x Pₖ(x)`, by `x² = −|x|²`; `P` need not be homogeneous here. -/
theorem hasSum_axialEigenfunction {k : ℕ} (hnk : 1 ≤ n + 2 * k) {lam : ℝ} (hlam : lam ≠ 0)
    (P : CliffordPolynomial n) (y : EuclideanPoint n) :
    HasSum (fun s => euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (eigenSeriesTerm n k lam P s) y))
      (euclideanCliffordCoordinateEquiv n
        (axialEigenfunction n k lam (cliffordPolynomialRealize n P) y)) := by
  have hν : (1 : ℝ) ≤ (n : ℝ) + 2 * k := by exact_mod_cast hnk
  have hc := entireCoeffs_axialExpCoeff hν
  set c := axialExpCoeff ((n : ℝ) + 2 * k)
  set r := euclideanSqNorm y
  set e := euclideanCliffordCoordinateEquiv n
  set p := cliffordPolynomialRealize n P y
  set v := CliffordAlgebra.ι (euclideanQuadraticForm n) y * p
  have hr : euclideanSqNorm ((-lam) • y) = lam ^ 2 * r := by
    simp only [r, euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum, neg_sq]
  have hneg : ∀ i : ℕ, (-1 : ℝ) ^ i * (-r) ^ i = r ^ i := fun i => by
    rw [← mul_pow, neg_one_mul, neg_neg]
  have hterm : ∀ s, e (cliffordPolynomialRealize n (eigenSeriesTerm n k lam P s) y) =
      (eigenCoeff n k s * lam ^ s) •
        e (CliffordAlgebra.ι (euclideanQuadraticForm n) y ^ s * p) := by
    intro s
    rw [eigenSeriesTerm, map_smul, Pi.smul_apply, cliffordPolynomialRealize_polynomialPositionPower,
      map_smul]
  have he : HasSum (fun i => e (cliffordPolynomialRealize n (eigenSeriesTerm n k lam P (2 * i)) y))
      ((entirePowerSeries c (lam ^ 2 * r)) • e p) := by
    convert (hc.summable (lam ^ 2 * r)).hasSum.smul_const (e p) using 1
    swap
    · rfl
    funext i
    rw [hterm, ι_pow_even, smul_mul_assoc, one_mul, map_smul, smul_smul,
      eigenCoeff_two_mul hnk]
    congr 1
    rw [pow_mul, mul_pow]
    linear_combination (c i * (lam ^ 2) ^ i) * hneg i
  have ho : HasSum
      (fun i => e (cliffordPolynomialRealize n (eigenSeriesTerm n k lam P (2 * i + 1)) y))
      ((2 * lam * entirePowerSeries (derivCoeffs c) (lam ^ 2 * r)) • e v) := by
    convert ((hc.derivCoeffs.summable (lam ^ 2 * r)).hasSum.mul_left (2 * lam)).smul_const (e v)
      using 1
    swap
    · rfl
    funext i
    rw [hterm, pow_succ (CliffordAlgebra.ι (euclideanQuadraticForm n) y), ι_pow_even,
      smul_mul_assoc, one_mul, smul_mul_assoc, map_smul, smul_smul, eigenCoeff_two_mul_add_one hnk]
    congr 1
    simp only [derivCoeffs]
    rw [pow_succ, pow_mul, mul_pow]
    linear_combination (2 * ((i : ℝ) + 1) * c (i + 1) * (lam ^ 2) ^ i * lam) * hneg i
  have key := HasSum.even_add_odd
    (f := fun s => e (cliffordPolynomialRealize n (eigenSeriesTerm n k lam P s) y)) he ho
  convert key using 1
  rw [axialEigenfunction_apply hlam, axialExponential, smoothAxialMul_apply]
  simp only [hr, Real.exp_zero, one_mul, map_add, map_smul, v]
  congr 1
  rw [smul_mul_assoc, map_smul, smul_smul]
  congr 1
  ring

/-! ## The homogeneous components of an eigenfunction -/

/-- **The homogeneous components of an eigenfunction of `∂ₓ`** [DSS92, III.2.4, p. 327]:
`fⱼ` homogeneous of degree `j`, `∂ₓ fⱼ₊₁ = λ fⱼ` — the degree-`j` part of `∂ₓ f = λ f`. -/
def IsDiracEigenSequence (lam : ℝ) (f : ℕ → CliffordPolynomial n) : Prop :=
  (∀ j, f j ∈ homogeneousCliffordSubmodule n j) ∧
    ∀ j, polynomialDirac (f (j + 1)) = lam • f j

/-- **The spherical monogenics `Pⱼ` of an eigen-sequence** [DSS92, III.2.4, p. 327]:
`Pⱼ = fⱼ − ∑_{k<j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ`, the part of `fⱼ` not produced by the
`Eₖ(−λx) Pₖ(x)`, `k < j`. -/
def eigenMonogenicPart (lam : ℝ) (f : ℕ → CliffordPolynomial n) (j : ℕ) :
    CliffordPolynomial n :=
  f j - ∑ k : Fin j, eigenSeriesTerm n k lam (eigenMonogenicPart lam f k) (j - k)
termination_by j
decreasing_by exact k.isLt

/-- The defining equation of `eigenMonogenicPart`, over `range j`. -/
theorem eigenMonogenicPart_eq (lam : ℝ) (f : ℕ → CliffordPolynomial n) (j : ℕ) :
    eigenMonogenicPart lam f j = f j -
      ∑ k ∈ Finset.range j, eigenSeriesTerm n k lam (eigenMonogenicPart lam f k) (j - k) := by
  rw [eigenMonogenicPart, Fin.sum_univ_eq_sum_range
    (fun k => eigenSeriesTerm n k lam (eigenMonogenicPart lam f k) (j - k))]

/-- **`fⱼ = ∑_{k≤j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ`** [DSS92, III.2.4, p. 327]: the degree-`j` part
of `∑ₖ Eₖ(−λx) Pₖ(x)`, `Pₖ = eigenMonogenicPart`; by definition of the `Pₖ`. -/
theorem eq_sum_eigenSeriesTerm (lam : ℝ) (f : ℕ → CliffordPolynomial n) (j : ℕ) :
    f j = ∑ k ∈ Finset.range (j + 1),
      eigenSeriesTerm n k lam (eigenMonogenicPart lam f k) (j - k) := by
  rw [Finset.sum_range_succ, Nat.sub_self, eigenSeriesTerm_zero, eigenMonogenicPart_eq]
  abel

/-- **The `Pₖ` are unique** [DSS92, III.2.4, p. 327]: any `Qₖ` with
`fⱼ = ∑_{k≤j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Qₖ` for all `j` are the `eigenMonogenicPart`. -/
theorem eq_eigenMonogenicPart_of_eq_sum {lam : ℝ} {f Q : ℕ → CliffordPolynomial n}
    (hQ : ∀ j, f j = ∑ k ∈ Finset.range (j + 1), eigenSeriesTerm n k lam (Q k) (j - k)) (j : ℕ) :
    Q j = eigenMonogenicPart lam f j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [eigenMonogenicPart_eq, hQ j, Finset.sum_range_succ, Nat.sub_self, eigenSeriesTerm_zero,
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.1 hk)]]
    abel

/-- **Each `Pⱼ` is a spherical monogenic of degree `j`** [DSS92, III.2.4, p. 327], `n ≥ 1`:
`∂ₓ` maps `∑_{k<j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ` to `λ ∑_{k≤j−1} aₖ,ⱼ₋₁₋ₖ λ^{j−1−k} x^{j−1−k} Pₖ
= λ fⱼ₋₁ = ∂ₓ fⱼ` (`polynomialDirac_eigenSeriesTerm_succ`). -/
theorem eigenMonogenicPart_mem (hn : 0 < n) {lam : ℝ} {f : ℕ → CliffordPolynomial n}
    (hf : IsDiracEigenSequence lam f) (j : ℕ) :
    eigenMonogenicPart lam f j ∈ homogeneousMonogenicSubmodule n j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hnk : ∀ k : ℕ, 1 ≤ n + 2 * k := fun k => by omega
    have hhom : eigenMonogenicPart lam f j ∈ homogeneousCliffordSubmodule n j := by
      rw [eigenMonogenicPart_eq]
      refine Submodule.sub_mem _ (hf.1 j) (Submodule.sum_mem _ fun k hk => ?_)
      have hk := Finset.mem_range.1 hk
      have h := eigenSeriesTerm_mem_homogeneous lam
        ((mem_homogeneousMonogenicSubmodule _).1 (ih k hk)).1 (j - k)
      rwa [Nat.add_sub_cancel' hk.le] at h
    rcases j with _ | j
    · exact mem_homogeneousMonogenicSubmodule_zero hhom
    refine (mem_homogeneousMonogenicSubmodule _).2 ⟨hhom, ?_⟩
    have hP : ∀ k < j + 1, eigenMonogenicPart lam f k ∈ homogeneousCliffordSubmodule n k ∧
        PolynomialMonogenic (eigenMonogenicPart lam f k) := fun k hk =>
      (mem_homogeneousMonogenicSubmodule _).1 (ih k hk)
    have hsum : polynomialDirac (∑ k ∈ Finset.range (j + 1),
        eigenSeriesTerm n k lam (eigenMonogenicPart lam f k) (j + 1 - k)) = lam • f j := by
      rw [← polynomialDiracLinearMap_apply, map_sum, eq_sum_eigenSeriesTerm lam f j,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      rw [polynomialDiracLinearMap_apply, show j + 1 - k = j - k + 1 by omega,
        polynomialDirac_eigenSeriesTerm_succ (hnk k) lam (hP k hk).1 (hP k hk).2]
    change polynomialDirac _ = 0
    rw [eigenMonogenicPart_eq, ← polynomialDiracLinearMap_apply, map_sub,
      polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply, hsum, hf.2 j, sub_self]

/-- **Conversely, spherical monogenics give an eigen-sequence** [DSS92, III.2.4, p. 327]:
for `Pₖ ∈ M⁺(k)`, `n ≥ 1`, the degree-`j` parts `fⱼ = ∑_{k≤j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ` of
`∑ₖ Eₖ(−λx) Pₖ(x)` satisfy `∂ₓ fⱼ₊₁ = λ fⱼ`. -/
theorem isDiracEigenSequence_sum_eigenSeriesTerm (hn : 0 < n) (lam : ℝ)
    {P : ℕ → CliffordPolynomial n} (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule n k) :
    IsDiracEigenSequence lam fun j =>
      ∑ k ∈ Finset.range (j + 1), eigenSeriesTerm n k lam (P k) (j - k) := by
  have hnk : ∀ k : ℕ, 1 ≤ n + 2 * k := fun k => by omega
  have hP' := fun k => (mem_homogeneousMonogenicSubmodule _).1 (hP k)
  refine ⟨fun j => Submodule.sum_mem _ fun k hk => ?_, fun j => ?_⟩
  · have hk := Finset.mem_range.1 hk
    have h := eigenSeriesTerm_mem_homogeneous lam (hP' k).1 (j - k)
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 hk)] at h
  · rw [← polynomialDiracLinearMap_apply, map_sum, Finset.sum_range_succ, Nat.sub_self,
      polynomialDiracLinearMap_apply, eigenSeriesTerm_zero, (hP' (j + 1)).2, add_zero,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [polynomialDiracLinearMap_apply, show j + 1 - k = j - k + 1 by omega,
      polynomialDirac_eigenSeriesTerm_succ (hnk k) lam (hP' k).1 (hP' k).2]

/-- **The eigen-sequences are exactly the homogeneous parts of `∑ₖ Eₖ(−λx) Pₖ(x)`**
[DSS92, III.2.4, p. 327], `n ≥ 1`: `fⱼ ∈ P(j)`, `∂ₓ fⱼ₊₁ = λ fⱼ` for all `j` iff
`fⱼ = ∑_{k≤j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ` for spherical monogenics `Pₖ ∈ M⁺(k)`. -/
theorem isDiracEigenSequence_iff (hn : 0 < n) (lam : ℝ) (f : ℕ → CliffordPolynomial n) :
    IsDiracEigenSequence lam f ↔
      ∃ P : ℕ → CliffordPolynomial n, (∀ k, P k ∈ homogeneousMonogenicSubmodule n k) ∧
        ∀ j, f j = ∑ k ∈ Finset.range (j + 1), eigenSeriesTerm n k lam (P k) (j - k) := by
  refine ⟨fun hf => ⟨eigenMonogenicPart lam f, eigenMonogenicPart_mem hn hf,
    eq_sum_eigenSeriesTerm lam f⟩, ?_⟩
  rintro ⟨P, hP, hf⟩
  have h := isDiracEigenSequence_sum_eigenSeriesTerm hn lam hP
  rwa [← funext hf] at h

/-- **Existence and uniqueness of the spherical monogenics** [DSS92, III.2.4, p. 327]: an
eigen-sequence determines unique `Pₖ ∈ M⁺(k)` with `fⱼ = ∑_{k≤j} aₖ,ⱼ₋ₖ λ^{j−k} x^{j−k} Pₖ`. -/
theorem existsUnique_eq_sum_eigenSeriesTerm (hn : 0 < n) {lam : ℝ}
    {f : ℕ → CliffordPolynomial n} (hf : IsDiracEigenSequence lam f) :
    ∃! P : ℕ → CliffordPolynomial n, (∀ k, P k ∈ homogeneousMonogenicSubmodule n k) ∧
      ∀ j, f j = ∑ k ∈ Finset.range (j + 1), eigenSeriesTerm n k lam (P k) (j - k) :=
  ⟨eigenMonogenicPart lam f, ⟨eigenMonogenicPart_mem hn hf, eq_sum_eigenSeriesTerm lam f⟩,
    fun _ hQ => funext (eq_eigenMonogenicPart_of_eq_sum hQ.2)⟩

/-! ## Summing the series -/

/-- **`∑ⱼ fⱼ(x) = ∑ₖ Eₖ(−λx) Pₖ(x)`** [DSS92, III.2.4, p. 327]: for an eigen-sequence `fⱼ`,
`λ ≠ 0`, `n ≥ 1`, and a point `x` at which the double series `∑ₖ,ₛ aₖ,ₛ λˢ xˢ Pₖ(x)` is
summable (`Pₖ = eigenMonogenicPart`), both `∑ⱼ fⱼ(x)` and `∑ₖ Eₖ(−λx) Pₖ(x)` converge, to the
same sum (in coordinates): regrouping by total degree `j = k + s` gives the `fⱼ`
(`eq_sum_eigenSeriesTerm`), by `k` the `Eₖ(−λx) Pₖ(x)` (`hasSum_axialEigenfunction`). -/
theorem hasSum_eigenSequence_and_hasSum_axialEigenfunction (hn : 0 < n) {lam : ℝ}
    (hlam : lam ≠ 0) (f : ℕ → CliffordPolynomial n) (y : EuclideanPoint n)
    (hsum : Summable fun q : ℕ × ℕ => euclideanCliffordCoordinateEquiv n
      (cliffordPolynomialRealize n (eigenSeriesTerm n q.1 lam (eigenMonogenicPart lam f q.1) q.2)
        y)) :
    ∃ a, HasSum (fun j => euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (f j) y))
        a ∧
      HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (axialEigenfunction n k lam (cliffordPolynomialRealize n (eigenMonogenicPart lam f k)) y))
        a := by
  set g : ℕ × ℕ → EuclideanCliffordCoordinates n := fun q => euclideanCliffordCoordinateEquiv n
    (cliffordPolynomialRealize n (eigenSeriesTerm n q.1 lam (eigenMonogenicPart lam f q.1) q.2)
      y)
  refine ⟨∑' q, g q, ?_, ?_⟩
  · have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2
      hsum.hasSum).sigma fun j => hasSum_fintype _
    convert h using 1
    funext j
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (Finset.antidiagonal j) g,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, eq_sum_eigenSeriesTerm lam f j, map_sum,
      Finset.sum_apply, map_sum]
  · exact hsum.hasSum.prod_fiberwise fun k =>
      hasSum_axialEigenfunction (by omega) hlam (eigenMonogenicPart lam f k) y

end CliffordAnalysis

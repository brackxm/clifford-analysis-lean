/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.BasisConstruction
public import CliffordAnalysis.Polynomial.HomogeneousComponent
public import CliffordAnalysis.Polynomial.Polyaxial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The spaces `M⁺_{(k,ℓ)}`, the first members of Theorem 4.5, and the polar form of `z₁^ℓ`

For a splitting `ℝ^m = ℝ^{m₁} × ℝ^{m₂}` with vector variables `x₁`, `x₂`, [DSS92, II.4,
pp. 254–264] builds an orthogonal basis of `M⁺(m; s; C)` out of the products
`M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ}(x₁, x₂) P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)`, `k + ℓ ≤ s`
(Theorem 4.5, p. 262), where `P_k^{(i)} P_ℓ^{(j)}` lies in the space `M⁺_{(k,ℓ)}(m₁; m₂; C)` of
polynomials monogenic and homogeneous of degree `k` in `x₁` and of degree `ℓ` in `x₂`
([DSS92, II.4, pp. 254, 256, 263]), and the correcting factor `S_{s,k,ℓ}` is written with Jacobi
polynomials in `t = (r₁² − r₂²)/(r₁² + r₂²)` (Lemma 4.4, p. 260). This file proves the members
of lowest codegree `s − k − ℓ ≤ 3`, for which the Jacobi polynomials are `P₀ = 1` and
`P₁^{(α,β)}(t) = (α + 1) + (α + β + 2)(t − 1)/2`, so that
`(r₁² + r₂²) P₁^{(α,β)}(t) = (α + 1) r₁² − (β + 1) r₂²` is a polynomial.

* **`M⁺_{(k,ℓ)}`** (`separatelyMonogenicSubmodule`): `∂_{x₁} f = ∂_{x₂} f = 0`, `E₁ f = k f`,
  `E₂ f = ℓ f`, the blocks given as complementary coordinate sets `S`, `T` as in
  `Polynomial/Polyaxial.lean`.
* **`s = k + ℓ`** (`separatelyMonogenicSubmodule_le`): `M⁺_{(k,ℓ)} ⊆ M⁺(m; k + ℓ)`, the members
  with `S_{s,k,ℓ} = 1` ([DSS92, II.4, (4.1), p. 256, the sum with `i + j = 0`; Theorem 4.5,
  p. 262]).
* **`s = k + ℓ + 1`**, Lemma 4.4 (ii) with `n = 0` ([DSS92, II.4, Lemma 4.4 (ii), p. 260;
  Theorem 4.5, p. 262]): `((ℓ − k − m₁ + 1 − s) x₂ − (k − ℓ − m₂ + 1 − s) x₁) f ∈ M⁺(m; s)`
  (`codegreeOne_mem`); and `(a x₁ + b x₂) f` with `f ≠ 0` is monogenic exactly when
  `a (2k + m₁) + b (2ℓ + m₂) = 0` (`polynomialMonogenic_codegreeOne_iff`), the factor being
  unique up to a real multiple, as the recurrence of Lemma 4.3 says ([DSS92, II.4, Lemma 4.3 (ii),
  Remark (1), pp. 256–258]).
* **`s = k + ℓ + 2`**, Lemma 4.4 (i) with `n = 1` ([DSS92, II.4, Lemma 4.4 (i), p. 260]):
  `((ℓ + m₂/2) r₁² − (k + m₁/2) r₂² − x₁x₂) f ∈ M⁺(m; s)` (`codegreeTwo_mem`).
* **`s = k + ℓ + 3`**, Lemma 4.4 (ii) with `n = 1` ([DSS92, II.4, Lemma 4.4 (ii), p. 260]),
  corrected: `(r₁² + r₂²)[(ℓ − k − m₁ + 1 − s) x₂ P₁^{(ℓ+m₂/2, k+m₁/2−1)}(t)
  − (k − ℓ − m₂ + 1 − s) x₁ P₁^{(ℓ+m₂/2−1, k+m₁/2)}(t)] f ∈ M⁺(m; s)` (`codegreeThree_mem`).
  The source prints the two Jacobi parameter pairs interchanged, in the lemma and in its proof
  (`c(t)` on p. 261, `b(t)` on p. 262); with the printed pairs the Dirac operator leaves a
  combination of `x₁x₂ f`, `r₁² f`, `r₂² f` whose `r₁² f` coefficient never vanishes
  (`polynomialDirac_codegreeThree_printed`), and already the first equation of the source's
  system (II″) (p. 261) fails at `t = 1`, where the corrected pairs satisfy it.
* **The polar form of `z₁^ℓ`** ([DSS92, II.4 (II), p. 264]): at `(x₁, x₂) = (r cos θ, r sin θ)`,
  `z₁ = r e^{−e₁e₂θ} e₁e₂` and `z₁^ℓ = (r e^{−e₁e₂θ})^ℓ (e₁e₂)^ℓ`
  (`planeEvalAt_planeVariable_polar`, `planeEvalAt_planeVariable_pow_polar`), with
  `(r e^{−e₁e₂θ})^ℓ = r^ℓ e^{−e₁e₂ℓθ}` (`planeEvalAt_planeVariable_pow_polar_deMoivre`).

## Conventions and deviations

The source writes `x₁²` for `|x₁|² = r₁²` in Lemma 4.4 (its `t = cos 2θ = (r₁² − r₂²)/(r₁² + r₂²)`,
p. 260); here `r₁² f = ∑_{i ∈ S} xᵢ² f` (`blockRadiusSqMul`), and `x₁² = −r₁²` (`blockRadiusSq_eq`).
The factor `S_{s,k,ℓ}` multiplies on the left, as in Theorem 4.5, and is stated for every
`f ∈ M⁺_{(k,ℓ)}` rather than for the products `P_k^{(i)} P_ℓ^{(j)}` of the theorem (which lie in
`M⁺_{(k,ℓ)}`, p. 263); the source's `Γ(0, m)`-valuedness hypothesis is not needed for these
memberships. Lemma 4.4 for every codegree is `Polynomial/SeparatelyMonogenicJacobi`, the
orthogonality and completeness of Theorem 4.5 and Lemma 4.3
`Spherical/Polyaxial/SeparatelyMonogenicBasis.lean`. The exponential `e^{−e₁e₂θ}` is written as
`cos θ − e₁e₂ sin θ`, its value since `(e₁e₂)² = −1`; the source leaves `θ` unnamed, and the formula
holds with `x₁ = r cos θ`, `x₂ = r sin θ`. As in `Polynomial/BasisConstruction.lean`, the source's
`x₁, x₂, e₁, e₂` of the plane are `X 0`, `X 1`, `e₀`, `e₁`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace CliffordAnalysis

/-! ### The spaces `M⁺_{(k,ℓ)}` -/

/-- `r_S² f = ∑_{i ∈ S} xᵢ² f`, the squared radius of a block of coordinates times `f`. -/
def blockRadiusSqMul {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    CliffordPolynomial n :=
  ∑ i ∈ S, polynomialCoordinateMultiplication i (polynomialCoordinateMultiplication i f)

/-- **`r_S² = −x_S²`** ([DSS92, II.2.1, p. 229]). -/
theorem blockRadiusSq_eq {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockRadiusSqMul S f = -blockPosition S (blockPosition S f) := by
  rw [blockPosition_blockPosition_self, neg_neg, blockRadiusSqMul]

/-- **The space `M⁺_{(k,ℓ)}(m₁; m₂; C)`** ([DSS92, II.4, pp. 254, 256]) for blocks of coordinates
`S`, `T`: the polynomials `f` with `∂_{x_S} f = ∂_{x_T} f = 0`, `E_S f = k f` and `E_T f = ℓ f`. -/
def separatelyMonogenicSubmodule {n : ℕ} (S T : Finset (Fin n)) (k l : ℕ) :
    Submodule ℝ (CliffordPolynomial n) :=
  LinearMap.ker (blockDirac S) ⊓ LinearMap.ker (blockDirac T) ⊓
    LinearMap.ker (blockEuler S - (k : ℝ) • LinearMap.id) ⊓
    LinearMap.ker (blockEuler T - (l : ℝ) • LinearMap.id)

/-- Membership in `M⁺_{(k,ℓ)}`, unfolding the definition. -/
theorem mem_separatelyMonogenicSubmodule {n : ℕ} {S T : Finset (Fin n)} {k l : ℕ}
    {f : CliffordPolynomial n} :
    f ∈ separatelyMonogenicSubmodule S T k l ↔
      blockDirac S f = 0 ∧ blockDirac T f = 0 ∧ blockEuler S f = (k : ℝ) • f ∧
        blockEuler T f = (l : ℝ) • f := by
  simp [separatelyMonogenicSubmodule, sub_eq_zero, and_assoc]

/-- `∂ₓ = ∂_{x_S} + ∂_{x_T}` for complementary blocks. -/
theorem polynomialDirac_eq_blockDirac_add {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hcov : S ∪ T = univ) (f : CliffordPolynomial n) :
    polynomialDirac f = blockDirac S f + blockDirac T f := by
  rw [← blockDirac_univ, ← hcov, blockDirac_apply, sum_union hST, blockDirac_apply,
    blockDirac_apply]

/-- `E = E_S + E_T` for complementary blocks. -/
theorem polynomialEuler_eq_blockEuler_add {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hcov : S ∪ T = univ) (f : CliffordPolynomial n) :
    polynomialEuler f = blockEuler S f + blockEuler T f := by
  rw [← blockEuler_univ, ← hcov, blockEuler_apply, sum_union hST, blockEuler_apply,
    blockEuler_apply]

/-- An eigenvector of the Euler operator for the eigenvalue `d ∈ ℕ` is homogeneous of degree `d`
(`0` included). -/
theorem mem_homogeneous_of_polynomialEuler_eq {n d : ℕ} {f : CliffordPolynomial n}
    (hE : polynomialEuler f = (d : ℝ) • f) : f ∈ homogeneousCliffordSubmodule n d := by
  by_cases hf : f = 0
  · rw [hf]
    exact zero_mem _
  · obtain ⟨l, hl, hm⟩ := exists_mem_homogeneous_of_polynomialEuler_eq_smul hf hE
    rwa [Nat.cast_injective hl] at hm

/-- Membership in `M⁺(m; d)` read off the two blocks. -/
theorem mem_homogeneousMonogenic_of_blocks {n d : ℕ} {S T : Finset (Fin n)}
    (hST : Disjoint S T) (hcov : S ∪ T = univ) {f : CliffordPolynomial n}
    (hD : blockDirac S f + blockDirac T f = 0)
    (hE : blockEuler S f + blockEuler T f = (d : ℝ) • f) :
    f ∈ homogeneousMonogenicSubmodule n d := by
  rw [mem_homogeneousMonogenicSubmodule]
  refine ⟨mem_homogeneous_of_polynomialEuler_eq ?_, ?_⟩
  · rw [polynomialEuler_eq_blockEuler_add hST hcov, hE]
  · rw [PolynomialMonogenic, polynomialDirac_eq_blockDirac_add hST hcov, hD]

/-- **`M⁺_{(k,ℓ)} ⊆ M⁺(m; k + ℓ)`**, the members `M_{k,ℓ} = P_{k,ℓ}` of codegree `s − k − ℓ = 0`
([DSS92, II.4, (4.1), p. 256; Theorem 4.5, p. 262]). -/
theorem separatelyMonogenicSubmodule_le {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hcov : S ∪ T = univ) (k l : ℕ) :
    separatelyMonogenicSubmodule S T k l ≤ homogeneousMonogenicSubmodule n (k + l) := by
  intro f hf
  obtain ⟨hDS, hDT, hES, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  refine mem_homogeneousMonogenic_of_blocks hST hcov ?_ ?_
  · rw [hDS, hDT, add_zero]
  · rw [hES, hET, Nat.cast_add, add_smul]

/-! ### The commutation rules used below -/

/-- `∂_{x_S} x_S = −x_S ∂_{x_S} − 2E_S − #S`. -/
theorem blockDirac_blockPosition_self {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockDirac S (blockPosition S f) =
      -blockPosition S (blockDirac S f) - (2 : ℝ) • blockEuler S f - (S.card : ℝ) • f := by
  have h := blockDirac_blockPosition_anticomm S f
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  module

/-- `∂_{x_S} x_T = −x_T ∂_{x_S}` for disjoint blocks. -/
theorem blockDirac_blockPosition_of_disjoint {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockDirac S (blockPosition T f) = -blockPosition T (blockDirac S f) :=
  eq_neg_of_add_eq_zero_left (blockDirac_blockPosition_anticomm_of_disjoint h f)

/-- `x_T x_S = −x_S x_T` for disjoint blocks. -/
theorem blockPosition_blockPosition_of_disjoint {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) (f : CliffordPolynomial n) :
    blockPosition T (blockPosition S f) = -blockPosition S (blockPosition T f) :=
  eq_neg_of_add_eq_zero_right (blockPosition_anticomm h f)

/-! ### The members of codegree one, two and three -/

section Members

variable {n : ℕ} {S T : Finset (Fin n)} {k l : ℕ} {f : CliffordPolynomial n}

/-- **Codegree one** ([DSS92, II.4, Lemma 4.3, pp. 256–258]): for `f ∈ M⁺_{(k,ℓ)}`,
`∂ₓ((a x_S + b x_T) f) = −(a (2k + m₁) + b (2ℓ + m₂)) f`, `m₁ = #S`, `m₂ = #T`. -/
theorem polynomialDirac_codegreeOne (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (a b : ℝ) :
    polynomialDirac (a • blockPosition S f + b • blockPosition T f) =
      -((a * (2 * k + S.card) + b * (2 * l + T.card)) • f) := by
  obtain ⟨hDS, hDT, hES, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  rw [polynomialDirac_eq_blockDirac_add hST hcov]
  simp only [map_add, map_smul, blockDirac_blockPosition_self,
    blockDirac_blockPosition_of_disjoint hST, blockDirac_blockPosition_of_disjoint hST.symm,
    hDS, hDT, hES, hET, map_zero, neg_zero]
  module

/-- **Lemma 4.4 (ii) with `n = 0`** ([DSS92, II.4, Lemma 4.4 (ii), p. 260; Theorem 4.5, p. 262]):
for `s = k + ℓ + 1` and `f ∈ M⁺_{(k,ℓ)}`,
`S_{s,k,ℓ} f = ((ℓ − k − m₁ + 1 − s) x₂ − (k − ℓ − m₂ + 1 − s) x₁) f ∈ M⁺(m; s)`. -/
theorem codegreeOne_mem (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) {s : ℕ} (hs : s = k + l + 1) :
    ((l : ℝ) - k - S.card + 1 - s) • blockPosition T f -
        ((k : ℝ) - l - T.card + 1 - s) • blockPosition S f ∈
      homogeneousMonogenicSubmodule n s := by
  obtain ⟨hDS, hDT, hES, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  subst hs
  refine mem_homogeneousMonogenic_of_blocks hST hcov ?_ ?_
  · simp only [map_sub, map_smul, blockDirac_blockPosition_self,
      blockDirac_blockPosition_of_disjoint hST, blockDirac_blockPosition_of_disjoint hST.symm,
      hDS, hDT, hES, hET, map_zero, neg_zero]
    push_cast
    module
  · simp only [map_sub, map_smul, blockEuler_blockPosition_self,
      blockEuler_blockPosition_comm hST, blockEuler_blockPosition_comm hST.symm, hES, hET]
    push_cast
    module

/-- **Uniqueness in codegree one** ([DSS92, II.4, Lemma 4.3 (ii) and Remark (1),
pp. 256–258]): for `0 ≠ f ∈ M⁺_{(k,ℓ)}`, `(a x_S + b x_T) f` is monogenic exactly when
`a (2k + m₁) + b (2ℓ + m₂) = 0`, so the factor of Lemma 4.4 (ii) with `n = 0` is unique up to a
real multiple. -/
theorem polynomialMonogenic_codegreeOne_iff (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (hf0 : f ≠ 0) (a b : ℝ) :
    PolynomialMonogenic (a • blockPosition S f + b • blockPosition T f) ↔
      a * (2 * k + S.card) + b * (2 * l + T.card) = 0 := by
  rw [PolynomialMonogenic, polynomialDirac_codegreeOne hST hcov hf, neg_eq_zero, smul_eq_zero]
  simp [hf0]

/-- **Lemma 4.4 (i) with `n = 1`** ([DSS92, II.4, Lemma 4.4 (i), p. 260; Theorem 4.5, p. 262]):
for `s = k + ℓ + 2` and `f ∈ M⁺_{(k,ℓ)}`, `S_{s,k,ℓ} = (r₁² + r₂²) P₁^{(ℓ+m₂/2−1, k+m₁/2−1)}(t)
− x₁x₂ = (ℓ + m₂/2) r₁² − (k + m₁/2) r₂² − x₁x₂` gives `S_{s,k,ℓ} f ∈ M⁺(m; s)`. -/
theorem codegreeTwo_mem (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) {s : ℕ} (hs : s = k + l + 2) :
    ((l : ℝ) + T.card / 2) • blockRadiusSqMul S f - ((k : ℝ) + S.card / 2) • blockRadiusSqMul T f -
        blockPosition S (blockPosition T f) ∈
      homogeneousMonogenicSubmodule n s := by
  obtain ⟨hDS, hDT, hES, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  subst hs
  simp only [blockRadiusSq_eq]
  refine mem_homogeneousMonogenic_of_blocks hST hcov ?_ ?_
  · simp only [map_sub, map_neg, map_smul, blockDirac_blockPosition_self,
      blockDirac_blockPosition_of_disjoint hST, blockDirac_blockPosition_of_disjoint hST.symm,
      blockEuler_blockPosition_self, blockEuler_blockPosition_comm hST, hDS, hDT, hES, hET,
      map_zero, neg_zero]
    module
  · simp only [map_add, map_sub, map_neg, map_smul, blockEuler_blockPosition_self,
      blockEuler_blockPosition_comm hST, blockEuler_blockPosition_comm hST.symm, hES, hET]
    push_cast
    module

/-- **Lemma 4.4 (ii) with `n = 1`, corrected** ([DSS92, II.4, Lemma 4.4 (ii), p. 260;
Theorem 4.5, p. 262]): for `s = k + ℓ + 3` and `f ∈ M⁺_{(k,ℓ)}`, `S_{s,k,ℓ} f ∈ M⁺(m; s)` for
`S_{s,k,ℓ} = (ℓ − k − m₁ + 1 − s) x₂ (r₁² + r₂²) P₁^{(ℓ+m₂/2, k+m₁/2−1)}(t)
− (k − ℓ − m₂ + 1 − s) x₁ (r₁² + r₂²) P₁^{(ℓ+m₂/2−1, k+m₁/2)}(t)`, where
`(r₁² + r₂²) P₁^{(ℓ+m₂/2, k+m₁/2−1)}(t) = (ℓ + m₂/2 + 1) r₁² − (k + m₁/2) r₂²` and
`(r₁² + r₂²) P₁^{(ℓ+m₂/2−1, k+m₁/2)}(t) = (ℓ + m₂/2) r₁² − (k + m₁/2 + 1) r₂²`. The source prints
the two Jacobi parameter pairs the other way round (`polynomialDirac_codegreeThree_printed`). -/
theorem codegreeThree_mem (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) {s : ℕ} (hs : s = k + l + 3) :
    ((l : ℝ) - k - S.card + 1 - s) • blockPosition T
          (((l : ℝ) + T.card / 2 + 1) • blockRadiusSqMul S f -
            ((k : ℝ) + S.card / 2) • blockRadiusSqMul T f) -
        ((k : ℝ) - l - T.card + 1 - s) • blockPosition S
          (((l : ℝ) + T.card / 2) • blockRadiusSqMul S f -
            ((k : ℝ) + S.card / 2 + 1) • blockRadiusSqMul T f) ∈
      homogeneousMonogenicSubmodule n s := by
  obtain ⟨hDS, hDT, hES, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  subst hs
  simp only [blockRadiusSq_eq]
  refine mem_homogeneousMonogenic_of_blocks hST hcov ?_ ?_
  · simp only [map_add, map_sub, map_neg, map_smul, blockDirac_blockPosition_self,
      blockDirac_blockPosition_of_disjoint hST, blockDirac_blockPosition_of_disjoint hST.symm,
      blockEuler_blockPosition_self, blockEuler_blockPosition_comm hST,
      blockPosition_blockPosition_of_disjoint hST,
      hDS, hDT, hES, hET, map_zero, neg_zero]
    push_cast
    module
  · simp only [map_add, map_sub, map_neg, map_smul, blockEuler_blockPosition_self,
      blockEuler_blockPosition_comm hST, blockEuler_blockPosition_comm hST.symm,
      blockPosition_blockPosition_of_disjoint hST, hES, hET]
    push_cast
    module

/-- **The printed form of Lemma 4.4 (ii) with `n = 1`** ([DSS92, II.4, Lemma 4.4 (ii), p. 260],
erratum): with the Jacobi parameters as printed, `P₁^{(ℓ+m₂/2−1, k+m₁/2)}` beside `x₂` and
`P₁^{(ℓ+m₂/2, k+m₁/2−1)}` beside `x₁`, the Dirac operator leaves
`2((2k + m₁) − (2ℓ + m₂)) x₁x₂ f − 2(2k + m₁ + 2)(2ℓ + m₂ + 1) r₁² f
− 2(2ℓ + m₂ + 2)(2k + m₁ + 1) r₂² f`, whose `r₁² f` coefficient never vanishes. -/
theorem polynomialDirac_codegreeThree_printed (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) {s : ℕ} (hs : s = k + l + 3) :
    polynomialDirac (((l : ℝ) - k - S.card + 1 - s) • blockPosition T
          (((l : ℝ) + T.card / 2) • blockRadiusSqMul S f -
            ((k : ℝ) + S.card / 2 + 1) • blockRadiusSqMul T f) -
        ((k : ℝ) - l - T.card + 1 - s) • blockPosition S
          (((l : ℝ) + T.card / 2 + 1) • blockRadiusSqMul S f -
            ((k : ℝ) + S.card / 2) • blockRadiusSqMul T f)) =
      (2 * ((2 * k + S.card) - (2 * l + T.card)) : ℝ) • blockPosition S (blockPosition T f) -
        (2 * (2 * k + S.card + 2) * (2 * l + T.card + 1) : ℝ) • blockRadiusSqMul S f -
        (2 * (2 * l + T.card + 2) * (2 * k + S.card + 1) : ℝ) • blockRadiusSqMul T f := by
  obtain ⟨hDS, hDT, hES, hET⟩ := mem_separatelyMonogenicSubmodule.mp hf
  subst hs
  simp only [blockRadiusSq_eq]
  rw [polynomialDirac_eq_blockDirac_add hST hcov]
  simp only [map_add, map_sub, map_neg, map_smul, blockDirac_blockPosition_self,
    blockDirac_blockPosition_of_disjoint hST, blockDirac_blockPosition_of_disjoint hST.symm,
    blockEuler_blockPosition_self, blockEuler_blockPosition_comm hST,
    blockPosition_blockPosition_of_disjoint hST,
    hDS, hDT, hES, hET, map_zero, neg_zero]
  push_cast
  module

/-- **The printed Lemma 4.4 (ii) with `n = 1` fails** ([DSS92, II.4, Lemma 4.4 (ii), p. 260;
Theorem 4.5, p. 262]): for `m₁ ≥ 1` and `f ∈ M⁺_{(k,ℓ)}`, `f ≠ 0`, the printed `S_{s,k,ℓ} f`,
`s = k + ℓ + 3`, is not in `M⁺(m; s)`: `∂_{x_S}²` of what `∂ₓ` leaves
(`polynomialDirac_codegreeThree_printed`) is `4(2k + m₁ + 2)(2ℓ + m₂ + 1)(2k + m₁) f ≠ 0`. -/
theorem codegreeThree_printed_not_mem (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hS : S.Nonempty) (hf : f ∈ separatelyMonogenicSubmodule S T k l) (hf0 : f ≠ 0) {s : ℕ}
    (hs : s = k + l + 3) :
    ((l : ℝ) - k - S.card + 1 - s) • blockPosition T
          (((l : ℝ) + T.card / 2) • blockRadiusSqMul S f -
            ((k : ℝ) + S.card / 2 + 1) • blockRadiusSqMul T f) -
        ((k : ℝ) - l - T.card + 1 - s) • blockPosition S
          (((l : ℝ) + T.card / 2 + 1) • blockRadiusSqMul S f -
            ((k : ℝ) + S.card / 2) • blockRadiusSqMul T f) ∉
      homogeneousMonogenicSubmodule n s := by
  intro hmem
  have hD := ((mem_homogeneousMonogenicSubmodule _).mp hmem).2
  rw [PolynomialMonogenic, polynomialDirac_codegreeThree_printed hST hcov hf hs] at hD
  have h2 := congrArg (fun g => blockDirac S (blockDirac S g)) hD
  obtain ⟨hDS, -, hES, -⟩ := mem_separatelyMonogenicSubmodule.mp hf
  simp only [blockRadiusSq_eq] at h2
  simp only [map_add, map_sub, map_neg, map_smul, map_zero, blockDirac_blockPosition_self,
    blockDirac_blockPosition_of_disjoint hST, blockEuler_blockPosition_self,
    blockEuler_blockPosition_comm hST, hDS, hES, neg_zero] at h2
  have h3 : (4 * (2 * k + S.card + 2) * (2 * l + T.card + 1) * (2 * k + S.card) : ℝ) • f = 0 := by
    rw [← h2]
    module
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  refine hf0 ((smul_eq_zero.mp h3).resolve_left (ne_of_gt ?_))
  positivity

end Members

/-! ### The polar form of `z₁^ℓ` -/

/-- The generators `e₀, e₁` of `Cl_{0,2}` (the source's `e₁, e₂`). -/
local notation "𝐞" => (euclideanCliffordGenerator : Fin 2 → EuclideanCliffordAlgebra 2)

/-- Evaluation of a Clifford polynomial in the plane at the point `v`. -/
def planeEvalAt (v : Fin 2 → ℝ) : CliffordPolynomial 2 →ₐ[ℝ] EuclideanCliffordAlgebra 2 :=
  (Algebra.TensorProduct.rid ℝ ℝ (EuclideanCliffordAlgebra 2)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℝ _) (MvPolynomial.aeval v))

/-- `z₁(v) = v₂ + v₁ e₁e₂`. -/
theorem planeEvalAt_planeVariable (v : Fin 2 → ℝ) :
    planeEvalAt v planeVariable = algebraMap ℝ _ (v 1) + v 0 • (𝐞 0 * 𝐞 1) := by
  simp [planeEvalAt, planeVariable, CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul,
    Algebra.algebraMap_eq_smul_one]

/-- `(e₁e₂)² = −1`. -/
theorem planeBivector_mul_self : 𝐞 0 * 𝐞 1 * (𝐞 0 * 𝐞 1) = -1 := by
  have h10 : 𝐞 1 * 𝐞 0 = -(𝐞 0 * 𝐞 1) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (by decide))
  rw [mul_assoc, ← mul_assoc (𝐞 1), h10, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc,
    euclideanCliffordGenerator_sq, neg_one_mul, neg_mul, euclideanCliffordGenerator_sq, neg_neg]

/-- Multiplication of `a + b e₁e₂` and `c + d e₁e₂`, the complex numbers inside `Cl_{0,2}`. -/
theorem planeComplex_mul (a b c d : ℝ) :
    (algebraMap ℝ (EuclideanCliffordAlgebra 2) a + b • (𝐞 0 * 𝐞 1)) *
        (algebraMap ℝ _ c + d • (𝐞 0 * 𝐞 1)) =
      algebraMap ℝ _ (a * c - b * d) + (a * d + b * c) • (𝐞 0 * 𝐞 1) := by
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_smul_comm, one_mul,
    mul_one, planeBivector_mul_self]
  module

/-- **De Moivre**: `(cos θ − e₁e₂ sin θ)^ℓ = cos ℓθ − e₁e₂ sin ℓθ`, i.e.
`(e^{−e₁e₂θ})^ℓ = e^{−e₁e₂ℓθ}`. -/
theorem planeExp_pow (θ : ℝ) (l : ℕ) :
    (algebraMap ℝ (EuclideanCliffordAlgebra 2) (cos θ) + (-sin θ) • (𝐞 0 * 𝐞 1)) ^ l =
      algebraMap ℝ _ (cos (l * θ)) + (-sin (l * θ)) • (𝐞 0 * 𝐞 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [pow_succ, ih, planeComplex_mul]
      congr 2
      · rw [Nat.cast_succ, add_mul, one_mul, cos_add]
        ring
      · rw [Nat.cast_succ, add_mul, one_mul, sin_add]
        ring

/-- **The polar form of `z₁`** ([DSS92, II.4 (II), p. 264]): at `(x₁, x₂) = (r cos θ, r sin θ)`,
`z₁ = r e^{−e₁e₂θ} e₁e₂`, with `e^{−e₁e₂θ} = cos θ − e₁e₂ sin θ`. -/
theorem planeEvalAt_planeVariable_polar (r θ : ℝ) :
    planeEvalAt ![r * cos θ, r * sin θ] planeVariable =
      (r • (algebraMap ℝ _ (cos θ) + (-sin θ) • (𝐞 0 * 𝐞 1))) * (𝐞 0 * 𝐞 1) := by
  rw [planeEvalAt_planeVariable]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Algebra.algebraMap_eq_smul_one,
    smul_add, add_mul, smul_mul_assoc, one_mul, planeBivector_mul_self]
  module

/-- **The polar form of `z₁^ℓ`** ([DSS92, II.4 (II), p. 264]):
`z₁^ℓ = (r e^{−e₁e₂θ})^ℓ (e₁e₂)^ℓ` at `(x₁, x₂) = (r cos θ, r sin θ)`. -/
theorem planeEvalAt_planeVariable_pow_polar (r θ : ℝ) (l : ℕ) :
    planeEvalAt ![r * cos θ, r * sin θ] (planeVariable ^ l) =
      (r • (algebraMap ℝ _ (cos θ) + (-sin θ) • (𝐞 0 * 𝐞 1))) ^ l * (𝐞 0 * 𝐞 1) ^ l := by
  rw [map_pow, planeEvalAt_planeVariable_polar]
  refine Commute.mul_pow ?_ l
  refine Commute.smul_left (Commute.add_left (Algebra.commutes (cos θ) _) ?_) r
  exact (Commute.refl _).smul_left _

/-- `z₁^ℓ = r^ℓ e^{−e₁e₂ℓθ} (e₁e₂)^ℓ` at `(x₁, x₂) = (r cos θ, r sin θ)`
([DSS92, II.4 (II), p. 264], with de Moivre). -/
theorem planeEvalAt_planeVariable_pow_polar_deMoivre (r θ : ℝ) (l : ℕ) :
    planeEvalAt ![r * cos θ, r * sin θ] (planeVariable ^ l) =
      (r ^ l • (algebraMap ℝ _ (cos (l * θ)) + (-sin (l * θ)) • (𝐞 0 * 𝐞 1))) *
        (𝐞 0 * 𝐞 1) ^ l := by
  rw [planeEvalAt_planeVariable_pow_polar, smul_pow, planeExp_pow]

end CliffordAnalysis

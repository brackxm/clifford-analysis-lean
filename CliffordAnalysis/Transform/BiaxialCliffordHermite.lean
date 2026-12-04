/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.DiagonalGaussian
public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicProducts
public import CliffordAnalysis.GeneralizedTaylor.SphereDecay
public import ClassicalAnalysis.SpecialFunctions.ScaledHermiteVector

/-!
# The bi-axial Clifford–Hermite polynomials

[BDeSS03c, §§3.1, 4.1]: for two disjoint blocks `S`, `T` covering the coordinates of `ℝⁿ` (for the paper
`ℝ^{p+q}`, `x = ∑_{j≤p} xⱼeⱼ`, `y = ∑_{j≤q} yⱼe_{p+j}`), weights `a, b > 0` and a separately monogenic `M` of
degree `(k, ℓ)` (the paper's `P_k(x) P_l(y)`), the **creation operator** `A = a x + b y − ∂ₓ − ∂_y`
(`biaxialCreation`) gives the generalized bi-axial Clifford–Hermite polynomials through `A^j M = H_{j,k,l} M`.
On Clifford polynomials:

* `blockCreation_pow_eq` — one block: `(c x_S − ∂_S)ˢ G = H_{s,c,k}(x_S) G` for `∂_S G = 0`, `E_S G = k G`, with the
  real polynomial `H_{s,c,k} = scaledHermiteVector (|S| + 2k) c s` in the block's vector variable;
* `blockCreation_mul_blockCreation` — the two block creation operators anticommute, so `A² = A_S² + A_T²` and
  `A^{2t} = ∑ C(t,i) A_S^{2i} A_T^{2(t−i)}` (`biaxialCreation_pow_two_mul`, `biaxialCreation_pow_two_mul_add_one`):
  **the decomposition formulae** of [BDeSS03c, pp. 7, 12];
* `dirac_pow_eq_zero_of_mem_biaxialSpan` and the weighted pairing of `Transform/DiagonalGaussian.lean` give
  **the orthogonality relation (1)**: `⟨A^j M, A^i M'⟩ = 0` for `j ≠ i`, `k ≠ k'` or `l ≠ l'`
  (`diagInner_biaxialCreation_pow_eq_zero`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Polynomial ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## One block -/

/-- `h(x_S) F` for a real polynomial `h` in the block's vector variable `x_S`. -/
def blockVecPolyAct (S : Finset (Fin n)) (h : ℝ[X]) : Module.End ℝ (CliffordPolynomial n) :=
  Polynomial.aeval (blockPosition S) h

/-- The block creation operator `c x_S − ∂_S`. -/
def blockCreation (c : ℝ) (S : Finset (Fin n)) : Module.End ℝ (CliffordPolynomial n) :=
  c • blockPosition S - blockDirac S

theorem blockCreation_apply (c : ℝ) (S : Finset (Fin n)) (F : CliffordPolynomial n) :
    blockCreation c S F = c • blockPosition S F - blockDirac S F := rfl

theorem blockVecPolyAct_X_pow (S : Finset (Fin n)) (j : ℕ) :
    blockVecPolyAct S (X ^ j) = blockPosition S ^ j := by
  simp [blockVecPolyAct]

theorem blockVecPolyAct_monomial (S : Finset (Fin n)) (j : ℕ) (c : ℝ) (F : CliffordPolynomial n) :
    blockVecPolyAct S (monomial j c) F = c • (blockPosition S ^ j) F := by
  rw [blockVecPolyAct, ← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X, mul_apply_eq_comp,
    Module.algebraMap_end_apply]

theorem blockVecPolyAct_add (S : Finset (Fin n)) (h g : ℝ[X]) :
    blockVecPolyAct S (h + g) = blockVecPolyAct S h + blockVecPolyAct S g := by
  simp [blockVecPolyAct]

theorem blockVecPolyAct_sub (S : Finset (Fin n)) (h g : ℝ[X]) :
    blockVecPolyAct S (h - g) = blockVecPolyAct S h - blockVecPolyAct S g := by
  simp [blockVecPolyAct]

theorem blockVecPolyAct_C_mul_X_mul (S : Finset (Fin n)) (c : ℝ) (h : ℝ[X]) :
    blockVecPolyAct S (C c * X * h) = c • blockPosition S * blockVecPolyAct S h := by
  simp [blockVecPolyAct, Algebra.smul_def]

theorem blockVecPolyAct_one (S : Finset (Fin n)) : blockVecPolyAct S 1 = 1 := by
  simp [blockVecPolyAct]

/-- `h(x_S) F` is a finite sum of monomials. -/
theorem blockVecPolyAct_eq_sum (S : Finset (Fin n)) (h : ℝ[X]) (F : CliffordPolynomial n) :
    blockVecPolyAct S h F = ∑ j ∈ Finset.range (h.natDegree + 1), h.coeff j • (blockPosition S ^ j) F := by
  conv_lhs => rw [h.as_sum_range]
  rw [blockVecPolyAct, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← blockVecPolyAct, blockVecPolyAct_monomial]

section OneBlock

variable {S : Finset (Fin n)} {k : ℕ} {G : CliffordPolynomial n}

/-- **The block fundamental formulae**: for `∂_S G = 0` and `E_S G = k G`,
`E_S (x_Sˢ G) = (k + s) x_Sˢ G` and `∂_S (x_S^{s+1} G) = −B_{s+1} x_Sˢ G`, `B_j = j` (`j` even),
`j + |S| + 2k − 1` (`j` odd). -/
theorem blockEuler_blockDirac_blockPosition_pow (hD : blockDirac S G = 0) (hE : blockEuler S G = (k : ℝ) • G)
    (s : ℕ) :
    blockEuler S ((blockPosition S ^ s) G) = ((k : ℝ) + s) • (blockPosition S ^ s) G ∧
      blockDirac S ((blockPosition S ^ (s + 1)) G) =
        -(vectorDiracConstant ((S.card : ℝ) + 2 * k) (s + 1) • (blockPosition S ^ s) G) := by
  induction s with
  | zero =>
    refine ⟨by simpa using hE, ?_⟩
    have h := blockDirac_blockPosition_anticomm S G
    rw [hD, map_zero, add_zero, hE, smul_smul] at h
    rw [pow_one, pow_zero, one_apply_eq_self, h, zero_add, vectorDiracConstant_one]
    module
  | succ s ih =>
    obtain ⟨ihE, ihD⟩ := ih
    have hE' : blockEuler S ((blockPosition S ^ (s + 1)) G) = ((k : ℝ) + (s + 1 : ℕ)) •
        (blockPosition S ^ (s + 1)) G := by
      rw [pow_succ', mul_apply_eq_comp, blockEuler_blockPosition_self, ihE, map_smul]
      push_cast
      module
    refine ⟨hE', ?_⟩
    have h := blockDirac_blockPosition_anticomm S ((blockPosition S ^ (s + 1)) G)
    have hX : blockPosition S ((blockPosition S ^ s) G) = (blockPosition S ^ (s + 1)) G := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [ihD, hE', map_neg, map_smul, hX] at h
    rw [pow_succ' _ (s + 1), mul_apply_eq_comp, eq_sub_of_add_eq h]
    have hB : vectorDiracConstant ((S.card : ℝ) + 2 * k) (s + 1 + 1) =
        (S.card : ℝ) + 2 * k + 2 * s + 2 - vectorDiracConstant ((S.card : ℝ) + 2 * k) (s + 1) := by
      unfold vectorDiracConstant
      rcases Nat.even_or_odd s with hs | hs
      · have h1 : ¬ Even (s + 1) := Nat.not_even_iff_odd.2 (Even.add_one hs)
        have h2 : Even (s + 1 + 1) := (Even.add_one hs).add_one
        simp only [h1, h2, ite_true, ite_false]
        push_cast; ring
      · have h1 : Even (s + 1) := Odd.add_one hs
        have h2 : ¬ Even (s + 1 + 1) := Nat.not_even_iff_odd.2 h1.add_one
        simp only [h1, h2, ite_true, ite_false]
        push_cast; ring
    rw [hB]
    push_cast
    module

theorem blockDirac_blockPosition_pow (hD : blockDirac S G = 0) (hE : blockEuler S G = (k : ℝ) • G) (s : ℕ) :
    blockDirac S ((blockPosition S ^ s) G) =
      -(vectorDiracConstant ((S.card : ℝ) + 2 * k) s • (blockPosition S ^ (s - 1)) G) := by
  rcases s with _ | s
  · simp [hD, vectorDiracConstant_zero]
  · exact (blockEuler_blockDirac_blockPosition_pow hD hE s).2

/-- `∂_S (h(x_S) G) = (D_{|S|+2k} h)(x_S) G`. -/
theorem blockDirac_blockVecPolyAct (hD : blockDirac S G = 0) (hE : blockEuler S G = (k : ℝ) • G) (h : ℝ[X]) :
    blockDirac S (blockVecPolyAct S h G) = blockVecPolyAct S (vectorDirac ((S.card : ℝ) + 2 * k) h) G := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [blockVecPolyAct_add, LinearMap.add_apply, map_add, hp, hq, vectorDirac_add, blockVecPolyAct_add,
      LinearMap.add_apply]
  | monomial j c =>
    rcases j with _ | i
    · rw [vectorDirac_monomial_zero, blockVecPolyAct_monomial, map_smul, pow_zero, one_apply_eq_self, hD,
        smul_zero]
      simp [blockVecPolyAct]
    · rw [blockVecPolyAct_monomial, map_smul, (blockEuler_blockDirac_blockPosition_pow hD hE i).2,
        vectorDirac_monomial, blockVecPolyAct_monomial, smul_neg, smul_smul, ← neg_smul]
      congr 1; ring

/-- **The one-block Clifford–Hermite polynomials**: `(c x_S − ∂_S)ˢ G = H_{s,c,k}(x_S) G` for `∂_S G = 0`,
`E_S G = k G`. -/
theorem blockCreation_pow_eq (hD : blockDirac S G = 0) (hE : blockEuler S G = (k : ℝ) • G) (c : ℝ) (s : ℕ) :
    (blockCreation c S ^ s) G = blockVecPolyAct S (scaledHermiteVector ((S.card : ℝ) + 2 * k) c s) G := by
  induction s with
  | zero => rw [pow_zero, scaledHermiteVector_zero, blockVecPolyAct_one]
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, scaledHermiteVector_succ, blockVecPolyAct_sub, LinearMap.sub_apply,
      blockVecPolyAct_C_mul_X_mul, ← blockDirac_blockVecPolyAct hD hE, mul_apply_eq_comp, blockCreation_apply,
      LinearMap.smul_apply]

end OneBlock

/-! ## Two disjoint blocks -/

section TwoBlocks

variable {S T : Finset (Fin n)}

theorem blockDirac_blockPosition_pow_of_disjoint (h : Disjoint S T) (j : ℕ) (F : CliffordPolynomial n) :
    blockDirac S ((blockPosition T ^ j) F) = (-1 : ℝ) ^ j • (blockPosition T ^ j) (blockDirac S F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, blockDirac_blockPosition_of_disjoint h, ih, map_smul, ← mul_apply_eq_comp,
      ← pow_succ', pow_succ (-1 : ℝ) j, mul_neg_one]
    module

theorem blockPosition_blockPosition_pow_of_disjoint (h : Disjoint S T) (j : ℕ) (F : CliffordPolynomial n) :
    blockPosition S ((blockPosition T ^ j) F) = (-1 : ℝ) ^ j • (blockPosition T ^ j) (blockPosition S F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, blockPosition_blockPosition_of_disjoint h.symm, ih, map_smul,
      ← mul_apply_eq_comp, ← pow_succ', pow_succ (-1 : ℝ) j, mul_neg_one]
    module

theorem blockEuler_blockPosition_pow_of_disjoint (h : Disjoint S T) (j : ℕ) (F : CliffordPolynomial n) :
    blockEuler S ((blockPosition T ^ j) F) = (blockPosition T ^ j) (blockEuler S F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, blockEuler_blockPosition_comm h, ih, ← mul_apply_eq_comp, ← pow_succ']

/-- A polynomial in the second block's vector variable keeps the first block's hypotheses:
`∂_S (g(x_T) M) = 0`, `E_S (g(x_T) M) = k g(x_T) M`. -/
theorem blockDirac_blockEuler_blockVecPolyAct (h : Disjoint S T) {k : ℕ} {M : CliffordPolynomial n}
    (hD : blockDirac S M = 0) (hE : blockEuler S M = (k : ℝ) • M) (g : ℝ[X]) :
    blockDirac S (blockVecPolyAct T g M) = 0 ∧
      blockEuler S (blockVecPolyAct T g M) = (k : ℝ) • blockVecPolyAct T g M := by
  rw [blockVecPolyAct_eq_sum, map_sum, map_sum, Finset.smul_sum]
  refine ⟨Finset.sum_eq_zero fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_⟩
  · rw [map_smul, blockDirac_blockPosition_pow_of_disjoint h, hD, map_zero, smul_zero, smul_zero]
  · rw [map_smul, blockEuler_blockPosition_pow_of_disjoint h, hE, map_smul, smul_comm]

theorem blockPosition_mul_blockPosition (h : Disjoint S T) :
    blockPosition S * blockPosition T = -(blockPosition T * blockPosition S : Module.End ℝ (CliffordPolynomial n)) :=
  LinearMap.ext fun f => by
    rw [mul_apply_eq_comp, blockPosition_blockPosition_of_disjoint h.symm, LinearMap.neg_apply, mul_apply_eq_comp]

theorem blockDirac_mul_blockPosition (h : Disjoint S T) :
    blockDirac S * blockPosition T = -(blockPosition T * blockDirac S : Module.End ℝ (CliffordPolynomial n)) :=
  LinearMap.ext fun f => by
    rw [mul_apply_eq_comp, blockDirac_blockPosition_of_disjoint h, LinearMap.neg_apply, mul_apply_eq_comp]

theorem blockDirac_mul_blockDirac (h : Disjoint S T) :
    blockDirac S * blockDirac T = -(blockDirac T * blockDirac S : Module.End ℝ (CliffordPolynomial n)) :=
  LinearMap.ext fun f => by
    rw [mul_apply_eq_comp, LinearMap.neg_apply, mul_apply_eq_comp, eq_neg_iff_add_eq_zero, blockDirac_anticomm h]

/-- **The block creation operators anticommute**: `A_S A_T = −A_T A_S` for disjoint blocks. -/
theorem blockCreation_mul_blockCreation (h : Disjoint S T) (a b : ℝ) :
    blockCreation a S * blockCreation b T = -(blockCreation b T * blockCreation a S) := by
  refine LinearMap.ext fun F => ?_
  have h1 := blockPosition_blockPosition_of_disjoint h.symm F
  have h2 := blockDirac_blockPosition_of_disjoint h F
  have h3 := blockDirac_blockPosition_of_disjoint h.symm F
  have h4 := eq_neg_of_add_eq_zero_left (blockDirac_anticomm h F)
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, blockCreation_apply, map_sub, map_smul]
  rw [h1, h2, h3, h4]
  module

theorem blockCreation_apply_blockCreation (h : Disjoint S T) (a b : ℝ) (F : CliffordPolynomial n) :
    blockCreation a S (blockCreation b T F) = -blockCreation b T (blockCreation a S F) := by
  have := congrArg (fun L : Module.End ℝ (CliffordPolynomial n) => L F) (blockCreation_mul_blockCreation h a b)
  simpa only [mul_apply_eq_comp, LinearMap.neg_apply] using this

/-- `A_S (x_T^j F) = (−1)^j x_T^j A_S F`. -/
theorem blockCreation_blockPosition_pow (h : Disjoint S T) (c : ℝ) (j : ℕ) (F : CliffordPolynomial n) :
    blockCreation c S ((blockPosition T ^ j) F) = (-1 : ℝ) ^ j • (blockPosition T ^ j) (blockCreation c S F) := by
  rw [blockCreation_apply, blockPosition_blockPosition_pow_of_disjoint h, blockDirac_blockPosition_pow_of_disjoint h,
    blockCreation_apply, map_sub, map_smul]
  module

variable (S T) in
/-- **The bi-axial creation operator** `A = a x_S + b x_T − ∂`. -/
def biaxialCreation (a b : ℝ) : Module.End ℝ (CliffordPolynomial n) :=
  a • blockPosition S + b • blockPosition T - polynomialDiracLinearMap

theorem biaxialCreation_apply (a b : ℝ) (F : CliffordPolynomial n) :
    biaxialCreation S T a b F = a • blockPosition S F + b • blockPosition T F - polynomialDirac F := by
  simp [biaxialCreation, polynomialDiracLinearMap_apply]

/-- `A = A_S + A_T`. -/
theorem biaxialCreation_eq_add (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ) (a b : ℝ) :
    biaxialCreation S T a b = blockCreation a S + blockCreation b T := by
  refine LinearMap.ext fun F => ?_
  rw [biaxialCreation_apply, polynomialDirac_eq_blockDirac_add hST hcov, LinearMap.add_apply, blockCreation_apply,
    blockCreation_apply]
  abel

/-- `A² = A_S² + A_T²`. -/
theorem biaxialCreation_sq (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ) (a b : ℝ) :
    biaxialCreation S T a b ^ 2 = blockCreation a S ^ 2 + blockCreation b T ^ 2 := by
  rw [biaxialCreation_eq_add hST hcov, sq, sq, sq, add_mul, mul_add, mul_add,
    blockCreation_mul_blockCreation hST a b]
  abel

theorem commute_blockCreation_sq (hST : Disjoint S T) (a b : ℝ) :
    Commute (blockCreation a S ^ 2) (blockCreation b T) := by
  refine LinearMap.ext fun F => ?_
  rw [sq, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    blockCreation_apply_blockCreation hST, map_neg, blockCreation_apply_blockCreation hST, neg_neg]

theorem commute_blockCreation_sq_sq (hST : Disjoint S T) (a b : ℝ) :
    Commute (blockCreation a S ^ 2) (blockCreation b T ^ 2) :=
  ((commute_blockCreation_sq hST a b).pow_right 2)

section Decomposition

variable {k l : ℕ} {M : CliffordPolynomial n}

/-- The one-block factors `H_{s,a,k}(x_S)`, `H_{r,b,l}(x_T)` of the decomposition. -/
abbrev firstFactor (S : Finset (Fin n)) (a : ℝ) (k s : ℕ) : Module.End ℝ (CliffordPolynomial n) :=
  blockVecPolyAct S (scaledHermiteVector ((S.card : ℝ) + 2 * k) a s)

theorem blockCreation_pow_secondFactor (hST : Disjoint S T) (hM : M ∈ separatelyMonogenicSubmodule S T k l)
    (a b : ℝ) (s r : ℕ) :
    (blockCreation a S ^ s) ((blockCreation b T ^ r) M) = firstFactor S a k s (firstFactor T b l r M) := by
  obtain ⟨hDS, hDT, hES, hET⟩ := mem_separatelyMonogenicSubmodule.1 hM
  rw [blockCreation_pow_eq hDT hET]
  obtain ⟨h1, h2⟩ := blockDirac_blockEuler_blockVecPolyAct hST hDS hES
    (scaledHermiteVector ((T.card : ℝ) + 2 * l) b r)
  rw [blockCreation_pow_eq h1 h2]

/-- `A^{2t} = ∑ᵢ C(t, i) A_S^{2i} A_T^{2(t−i)}`. -/
theorem biaxialCreation_pow_two_mul_apply (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ) (a b : ℝ) (t : ℕ)
    (F : CliffordPolynomial n) :
    (biaxialCreation S T a b ^ (2 * t)) F = ∑ i ∈ Finset.range (t + 1),
      (t.choose i : ℝ) • (blockCreation a S ^ (2 * i)) ((blockCreation b T ^ (2 * (t - i))) F) := by
  rw [pow_mul, biaxialCreation_sq hST hcov, (commute_blockCreation_sq_sq hST a b).add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm, ← Nat.cast_comm, ← nsmul_eq_mul, LinearMap.smul_apply, mul_apply_eq_comp,
    Nat.cast_smul_eq_nsmul]

/-- **The decomposition of `H_{2t}`** [BDeSS03c, pp. 7, 12]:
`A^{2t} M = ∑ᵢ C(t, i) H_{2i,a,k}(x_S) H_{2(t−i),b,l}(x_T) M`. -/
theorem biaxialCreation_pow_two_mul (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hM : M ∈ separatelyMonogenicSubmodule S T k l) (a b : ℝ) (t : ℕ) :
    (biaxialCreation S T a b ^ (2 * t)) M = ∑ i ∈ Finset.range (t + 1),
      (t.choose i : ℝ) • firstFactor S a k (2 * i) (firstFactor T b l (2 * (t - i)) M) := by
  rw [biaxialCreation_pow_two_mul_apply hST hcov]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blockCreation_pow_secondFactor hST hM]

/-- **The decomposition of `H_{2t+1}`** [BDeSS03c, pp. 7, 12]:
`A^{2t+1} M = ∑ᵢ C(t, i) (H_{2i+1,a,k}(x_S) H_{2(t−i),b,l}(x_T) + H_{2i,a,k}(x_S) H_{2(t−i)+1,b,l}(x_T)) M`. -/
theorem biaxialCreation_pow_two_mul_add_one (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hM : M ∈ separatelyMonogenicSubmodule S T k l) (a b : ℝ) (t : ℕ) :
    (biaxialCreation S T a b ^ (2 * t + 1)) M = ∑ i ∈ Finset.range (t + 1),
      (t.choose i : ℝ) • (firstFactor S a k (2 * i + 1) (firstFactor T b l (2 * (t - i)) M) +
        firstFactor S a k (2 * i) (firstFactor T b l (2 * (t - i) + 1) M)) := by
  rw [pow_succ', mul_apply_eq_comp, biaxialCreation_pow_two_mul_apply hST hcov, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, biaxialCreation_eq_add hST hcov, LinearMap.add_apply]
  congr 1
  have hc : blockCreation b T ((blockCreation a S ^ (2 * i)) ((blockCreation b T ^ (2 * (t - i))) M)) =
      (blockCreation a S ^ (2 * i)) ((blockCreation b T ^ (2 * (t - i) + 1)) M) := by
    rw [← mul_apply_eq_comp (blockCreation b T), pow_mul (blockCreation a S),
      ((commute_blockCreation_sq hST a b).pow_left i).eq.symm, mul_apply_eq_comp,
      ← mul_apply_eq_comp (blockCreation b T) (blockCreation b T ^ (2 * (t - i))), ← pow_succ']
  rw [hc, ← mul_apply_eq_comp (blockCreation a S), ← pow_succ', blockCreation_pow_secondFactor hST hM,
    blockCreation_pow_secondFactor hST hM]

end Decomposition

end TwoBlocks

/-! ## The orthogonality relations -/

section Orthogonality

variable {S T : Finset (Fin n)}

/-- The span of the `x_S^α x_T^β M`, `α + β ≤ d`. -/
def biaxialSpan (S T : Finset (Fin n)) (M : CliffordPolynomial n) (d : ℕ) : Submodule ℝ (CliffordPolynomial n) :=
  Submodule.span ℝ {F | ∃ α β : ℕ, α + β ≤ d ∧ F = (blockPosition S ^ α) ((blockPosition T ^ β) M)}

theorem mem_biaxialSpan {M : CliffordPolynomial n} {d α β : ℕ} (h : α + β ≤ d) :
    (blockPosition S ^ α) ((blockPosition T ^ β) M) ∈ biaxialSpan S T M d :=
  Submodule.subset_span ⟨α, β, h, rfl⟩

theorem biaxialSpan_mono {M : CliffordPolynomial n} {d e : ℕ} (h : d ≤ e) :
    biaxialSpan S T M d ≤ biaxialSpan S T M e :=
  Submodule.span_mono fun _ ⟨α, β, hαβ, hF⟩ => ⟨α, β, hαβ.trans h, hF⟩

variable {k l : ℕ} {M : CliffordPolynomial n}

/-- `∂(x_S^α x_T^β M) = −B_α x_S^{α−1} x_T^β M − (−1)^α B'_β x_S^α x_T^{β−1} M`. -/
theorem polynomialDirac_blockPosition_pow_pow (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hM : M ∈ separatelyMonogenicSubmodule S T k l) (α β : ℕ) :
    polynomialDirac ((blockPosition S ^ α) ((blockPosition T ^ β) M)) =
      -(vectorDiracConstant ((S.card : ℝ) + 2 * k) α • (blockPosition S ^ (α - 1)) ((blockPosition T ^ β) M)) -
        ((-1 : ℝ) ^ α * vectorDiracConstant ((T.card : ℝ) + 2 * l) β) •
          (blockPosition S ^ α) ((blockPosition T ^ (β - 1)) M) := by
  obtain ⟨hDS, hDT, hES, hET⟩ := mem_separatelyMonogenicSubmodule.1 hM
  obtain ⟨h1, h2⟩ := blockDirac_blockEuler_blockVecPolyAct hST hDS hES (X ^ β)
  rw [blockVecPolyAct_X_pow] at h1 h2
  rw [polynomialDirac_eq_blockDirac_add hST hcov, blockDirac_blockPosition_pow h1 h2,
    blockDirac_blockPosition_pow_of_disjoint hST.symm, blockDirac_blockPosition_pow hDT hET, map_neg, map_smul,
    smul_neg, smul_smul, sub_eq_add_neg]

theorem polynomialDirac_mem_biaxialSpan (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hM : M ∈ separatelyMonogenicSubmodule S T k l) {d α β : ℕ} (h : α + β ≤ d + 1) :
    polynomialDirac ((blockPosition S ^ α) ((blockPosition T ^ β) M)) ∈ biaxialSpan S T M d := by
  rw [polynomialDirac_blockPosition_pow_pow hST hcov hM]
  refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_
  · rcases α with _ | α
    · simp [vectorDiracConstant_zero]
    · exact Submodule.smul_mem _ _ (mem_biaxialSpan (by omega))
  · rcases β with _ | β
    · simp [vectorDiracConstant_zero]
    · exact Submodule.smul_mem _ _ (mem_biaxialSpan (by omega))

/-- The creation operator raises the span degree by one. -/
theorem biaxialCreation_mem_biaxialSpan (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hM : M ∈ separatelyMonogenicSubmodule S T k l) (a b : ℝ) {d : ℕ} {F : CliffordPolynomial n}
    (hF : F ∈ biaxialSpan S T M d) : biaxialCreation S T a b F ∈ biaxialSpan S T M (d + 1) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨α, β, hαβ, rfl⟩ := hF
    rw [biaxialCreation_apply]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
      (biaxialSpan_mono (Nat.le_succ d) (polynomialDirac_mem_biaxialSpan hST hcov hM (by omega)))
    · rw [← mul_apply_eq_comp, ← pow_succ']
      exact mem_biaxialSpan (by omega)
    · rw [blockPosition_blockPosition_pow_of_disjoint hST.symm, ← mul_apply_eq_comp (blockPosition T), ← pow_succ']
      exact Submodule.smul_mem _ _ (mem_biaxialSpan (by omega))
  | zero => simp
  | add F G _ _ hF hG => rw [map_add]; exact Submodule.add_mem _ hF hG
  | smul c F _ hF => rw [map_smul]; exact Submodule.smul_mem _ _ hF

theorem biaxialCreation_pow_mem_biaxialSpan (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hM : M ∈ separatelyMonogenicSubmodule S T k l) (a b : ℝ) (i : ℕ) :
    (biaxialCreation S T a b ^ i) M ∈ biaxialSpan S T M i := by
  induction i with
  | zero => simpa using mem_biaxialSpan (S := S) (T := T) (M := M) (α := 0) (β := 0) (d := 0) le_rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact biaxialCreation_mem_biaxialSpan hST hcov hM a b ih

/-- **`∂ᵗ` kills the span of degree `< t`**. -/
theorem dirac_pow_eq_zero_of_mem_biaxialSpan (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hM : M ∈ separatelyMonogenicSubmodule S T k l) :
    ∀ {t d : ℕ}, d < t → ∀ {F : CliffordPolynomial n}, F ∈ biaxialSpan S T M d →
      (polynomialDiracLinearMap ^ t) F = 0 := by
  intro t
  induction t with
  | zero => intro d hd; omega
  | succ t ih =>
    intro d hd F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨α, β, hαβ, rfl⟩ := hF
      rw [pow_succ, mul_apply_eq_comp, polynomialDiracLinearMap_apply]
      rcases d with _ | d
      · have hα : α = 0 := by omega
        have hβ : β = 0 := by omega
        subst hα hβ
        rw [polynomialDirac_blockPosition_pow_pow hST hcov hM]
        simp [vectorDiracConstant_zero]
      · exact ih (d := d) (by omega) (polynomialDirac_mem_biaxialSpan hST hcov hM (by omega))
    | zero => simp
    | add F G _ _ hF hG => rw [map_add, hF, hG, add_zero]
    | smul c F _ hF => rw [map_smul, hF, smul_zero]

/-- **`∂ᵗ` maps the span of degree `≤ t` onto multiples of `M`**. -/
theorem exists_dirac_pow_eq_smul_of_mem_biaxialSpan (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hM : M ∈ separatelyMonogenicSubmodule S T k l) :
    ∀ {t : ℕ} {F : CliffordPolynomial n}, F ∈ biaxialSpan S T M t →
      ∃ c : ℝ, (polynomialDiracLinearMap ^ t) F = c • M := by
  intro t
  induction t with
  | zero =>
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨α, β, hαβ, rfl⟩ := hF
      obtain rfl : α = 0 := by omega
      obtain rfl : β = 0 := by omega
      exact ⟨1, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add F G _ _ hF hG =>
      obtain ⟨c, hc⟩ := hF
      obtain ⟨c', hc'⟩ := hG
      exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
    | smul r F _ hF =>
      obtain ⟨c, hc⟩ := hF
      exact ⟨r * c, by rw [map_smul, hc, smul_smul]⟩
  | succ t ih =>
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨α, β, hαβ, rfl⟩ := hF
      rw [pow_succ, mul_apply_eq_comp, polynomialDiracLinearMap_apply]
      exact ih (polynomialDirac_mem_biaxialSpan hST hcov hM (by omega))
    | zero => exact ⟨0, by simp⟩
    | add F G _ _ hF hG =>
      obtain ⟨c, hc⟩ := hF
      obtain ⟨c', hc'⟩ := hG
      exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
    | smul r F _ hF =>
      obtain ⟨c, hc⟩ := hF
      exact ⟨r * c, by rw [map_smul, hc, smul_smul]⟩

variable {w : Fin n → ℝ}

theorem diagPosition_eq_of_blocks (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ) {a b : ℝ}
    (hwS : ∀ i ∈ S, w i = a) (hwT : ∀ i ∈ T, w i = b) :
    diagPosition w = a • blockPosition S + b • blockPosition T := by
  rw [diagPosition, diagBlockPosition, ← hcov, Finset.sum_union hST, ← diagBlockPosition, ← diagBlockPosition,
    diagBlockPosition_const_eq w S hwS, diagBlockPosition_const_eq w T hwT]

theorem diagHermiteStep_eq_biaxialCreation (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ) {a b : ℝ}
    (hwS : ∀ i ∈ S, w i = a) (hwT : ∀ i ∈ T, w i = b) :
    diagHermiteStep w = biaxialCreation S T a b := by
  rw [diagHermiteStep, diagPosition_eq_of_blocks hST hcov hwS hwT, biaxialCreation]

/-- `⟨A_S P, Q⟩_w = −⟨P, ∂_S Q⟩_w`. -/
theorem diagInner_blockCreation (hw : ∀ i, 0 < w i) {a : ℝ} (hwS : ∀ i ∈ S, w i = a) (P Q : CliffordPolynomial n) :
    diagInner w (blockCreation a S P) Q = -diagInner w P (blockDirac S Q) := by
  rw [← diagInner_blockDirac_sub hw S P Q, diagBlockPosition_const_eq w S hwS, ← diagInner_neg_left]
  congr 1
  rw [blockCreation_apply, LinearMap.smul_apply]
  abel

/-- **Different block degrees are orthogonal**: `⟨M, M'⟩_w = 0` for `M ∈ M⁺_{(k,l)}`, `M' ∈ M⁺_{(k',l')}`,
`k ≠ k'`; by `⟨A_S M, A_S M'⟩_w` computed from either side. -/
theorem diagInner_eq_zero_of_firstDegree_ne (hw : ∀ i, 0 < w i) {a : ℝ} (ha : 0 < a) (hwS : ∀ i ∈ S, w i = a)
    {k' l' : ℕ} {M' : CliffordPolynomial n} (hM : M ∈ separatelyMonogenicSubmodule S T k l)
    (hM' : M' ∈ separatelyMonogenicSubmodule S T k' l') (hk : k ≠ k') : diagInner w M M' = 0 := by
  have hone : ∀ {j j₁ : ℕ} {A B : CliffordPolynomial n}, A ∈ separatelyMonogenicSubmodule S T j j₁ →
      diagInner w (blockCreation a S B) (blockCreation a S A) = (a * ((S.card : ℝ) + 2 * j)) • diagInner w B A := by
    intro j j₁ A B hA
    obtain ⟨hDS, -, hES, -⟩ := mem_separatelyMonogenicSubmodule.1 hA
    have h1 := blockDirac_blockPosition_pow hDS hES 1
    rw [pow_one, Nat.sub_self, pow_zero, one_apply_eq_self, vectorDiracConstant_one] at h1
    rw [diagInner_blockCreation hw hwS, blockCreation_apply, map_sub, map_smul, h1, hDS, map_zero, sub_zero, smul_neg,
      diagInner_neg_right, neg_neg, smul_smul, diagInner_smul_right]
  have h1 := hone (B := M) hM'
  have h2 := congrArg cliffordConj (hone (B := M') hM)
  rw [cliffordConj_diagInner, map_smul, cliffordConj_diagInner] at h2
  have h3 : ((a * ((S.card : ℝ) + 2 * k')) - (a * ((S.card : ℝ) + 2 * k))) • diagInner w M M' = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  have hne : (a * ((S.card : ℝ) + 2 * k')) - (a * ((S.card : ℝ) + 2 * k)) ≠ 0 := by
    have hkk : (k' : ℝ) ≠ k := by exact_mod_cast (Ne.symm hk)
    intro h0
    apply hkk
    have h4 : a * (2 * ((k' : ℝ) - k)) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h ha.ne'
    · linarith
  exact (smul_eq_zero.mp h3).resolve_left hne

/-- **The orthogonality relation (1)** of [BDeSS03c, p. 13] on Clifford polynomials:
`⟨A^j M, A^i M'⟩_w = 0` for `M ∈ M⁺_{(k,l)}`, `M' ∈ M⁺_{(k',l')}` and `j ≠ i`, `k ≠ k'` or `l ≠ l'`, where `w = a`
on `S`, `b` on `T`. -/
theorem diagInner_biaxialCreation_pow_eq_zero (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hw : ∀ i, 0 < w i) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hwS : ∀ i ∈ S, w i = a) (hwT : ∀ i ∈ T, w i = b)
    {k' l' : ℕ} {M' : CliffordPolynomial n} (hM : M ∈ separatelyMonogenicSubmodule S T k l)
    (hM' : M' ∈ separatelyMonogenicSubmodule S T k' l') {j i : ℕ} (h : j ≠ i ∨ k ≠ k' ∨ l ≠ l') :
    diagInner w ((biaxialCreation S T a b ^ j) M) ((biaxialCreation S T a b ^ i) M') = 0 := by
  have hstep := diagHermiteStep_eq_biaxialCreation hST hcov hwS hwT
  have key : ∀ {j i : ℕ} {k' l' : ℕ} {M M' : CliffordPolynomial n},
      M' ∈ separatelyMonogenicSubmodule S T k' l' → i < j →
        diagInner w ((biaxialCreation S T a b ^ j) M) ((biaxialCreation S T a b ^ i) M') = 0 := by
    intro j i k' l' M M' hM' hij
    rw [← hstep, diagInner_diagHermiteStep_pow hw, hstep,
      dirac_pow_eq_zero_of_mem_biaxialSpan hST hcov hM' hij
        (biaxialCreation_pow_mem_biaxialSpan hST hcov hM' a b i), diagInner_zero_right, smul_zero]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key hM' hij
  · obtain ⟨c, hc⟩ := exists_dirac_pow_eq_smul_of_mem_biaxialSpan hST hcov hM'
      (biaxialCreation_pow_mem_biaxialSpan hST hcov hM' a b i)
    have h0 : diagInner w M M' = 0 := by
      rcases h with h | h | h
      · exact absurd rfl h
      · exact diagInner_eq_zero_of_firstDegree_ne hw ha hwS hM hM' h
      · have hT : M ∈ separatelyMonogenicSubmodule T S l k := by
          obtain ⟨h1, h2, h3, h4⟩ := mem_separatelyMonogenicSubmodule.1 hM
          exact mem_separatelyMonogenicSubmodule.2 ⟨h2, h1, h4, h3⟩
        have hT' : M' ∈ separatelyMonogenicSubmodule T S l' k' := by
          obtain ⟨h1, h2, h3, h4⟩ := mem_separatelyMonogenicSubmodule.1 hM'
          exact mem_separatelyMonogenicSubmodule.2 ⟨h2, h1, h4, h3⟩
        exact diagInner_eq_zero_of_firstDegree_ne hw hb hwT hT hT' h
    rw [← hstep, diagInner_diagHermiteStep_pow hw, hstep, hc, diagInner_smul_right, h0, smul_zero, smul_zero]
  · rw [← cliffordConj_diagInner, key hM hij, map_zero]

end Orthogonality

/-! ## Realization -/

section Realization

/-- The projection of `z` on a block, `zᵢ` for `i ∈ S` and `0` off `S`. -/
def blockProj (S : Finset (Fin n)) (z : EuclideanPoint n) : EuclideanPoint n := fun i => if i ∈ S then z i else 0

/-- **The block vector variable** `x_S = ∑_{i∈S} zᵢ eᵢ`. -/
def blockVar (S : Finset (Fin n)) (z : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.ι (euclideanQuadraticForm n) (blockProj S z)

/-- `|x_S|² = ∑_{i∈S} zᵢ²`. -/
def blockNormSq (S : Finset (Fin n)) (z : EuclideanPoint n) : ℝ := ∑ i ∈ S, z i ^ 2

theorem blockVar_eq_sum (S : Finset (Fin n)) (z : EuclideanPoint n) :
    blockVar S z = ∑ i ∈ S, z i • euclideanCliffordGenerator i := by
  rw [blockVar, ι_eq_sum_smul_generator]
  simp only [blockProj, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, euclideanCliffordGenerator]

theorem euclideanNormSq_blockProj (S : Finset (Fin n)) (z : EuclideanPoint n) :
    euclideanNormSq (blockProj S z) = blockNormSq S z := by
  simp only [euclideanNormSq, blockProj, blockNormSq, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- `x_S² = −|x_S|²`. -/
theorem blockVar_mul_self (S : Finset (Fin n)) (z : EuclideanPoint n) :
    blockVar S z * blockVar S z = (-blockNormSq S z) • (1 : EuclideanCliffordAlgebra n) := by
  rw [blockVar, ι_mul_ι_self, euclideanNormSq_blockProj]

theorem blockVar_univ (z : EuclideanPoint n) : blockVar Finset.univ z = CliffordAlgebra.ι (euclideanQuadraticForm n) z := by
  rw [blockVar]
  congr 1
  funext i
  simp [blockProj]

/-- `x_S + x_T = x` for two disjoint blocks covering the coordinates. -/
theorem blockVar_add_blockVar {S T : Finset (Fin n)} (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (z : EuclideanPoint n) : blockVar S z + blockVar T z = CliffordAlgebra.ι (euclideanQuadraticForm n) z := by
  rw [blockVar_eq_sum, blockVar_eq_sum, ← Finset.sum_union hST, hcov, ← blockVar_eq_sum, blockVar_univ]

theorem cliffordPolynomialRealize_blockPosition (S : Finset (Fin n)) (F : CliffordPolynomial n) (z : EuclideanPoint n) :
    cliffordPolynomialRealize n (blockPosition S F) z = blockVar S z * cliffordPolynomialRealize n F z := by
  rw [blockPosition_apply, map_sum, Finset.sum_apply, blockVar_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication, mul_smul_comm, smul_mul_assoc]

theorem cliffordPolynomialRealize_blockPosition_pow (S : Finset (Fin n)) (j : ℕ) (F : CliffordPolynomial n)
    (z : EuclideanPoint n) :
    cliffordPolynomialRealize n ((blockPosition S ^ j) F) z = blockVar S z ^ j * cliffordPolynomialRealize n F z := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, cliffordPolynomialRealize_blockPosition, ih, pow_succ', mul_assoc]

/-- `(h(x_S) F)(z) = h(x_S) F(z)`. -/
theorem cliffordPolynomialRealize_blockVecPolyAct (S : Finset (Fin n)) (h : ℝ[X]) (F : CliffordPolynomial n)
    (z : EuclideanPoint n) :
    cliffordPolynomialRealize n (blockVecPolyAct S h F) z = aeval (blockVar S z) h * cliffordPolynomialRealize n F z := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [blockVecPolyAct_add, LinearMap.add_apply, map_add, Pi.add_apply, hp, hq, map_add, add_mul]
  | monomial j c =>
    rw [blockVecPolyAct_monomial, map_smul, Pi.smul_apply, cliffordPolynomialRealize_blockPosition_pow, aeval_monomial,
      Algebra.smul_def, ← mul_assoc]

/-- `x_S^{2i} = (−|x_S|²)ⁱ`, `x_S^{2i+1} = (−|x_S|²)ⁱ x_S`. -/
theorem blockVar_pow_two_mul (S : Finset (Fin n)) (z : EuclideanPoint n) (i : ℕ) :
    blockVar S z ^ (2 * i) = ((-blockNormSq S z) ^ i) • (1 : EuclideanCliffordAlgebra n) := by
  rw [pow_mul, sq, blockVar_mul_self, _root_.smul_pow, one_pow]

/-- A real polynomial with only even powers, at `x_S`, is a scalar. -/
theorem exists_aeval_blockVar_eq_smul_one (S : Finset (Fin n)) (z : EuclideanPoint n) {h : ℝ[X]}
    (hh : ∀ j, Odd j → h.coeff j = 0) : ∃ r : ℝ, aeval (blockVar S z) h = r • 1 := by
  refine ⟨∑ j ∈ Finset.range (h.natDegree + 1), h.coeff j * if Even j then (-blockNormSq S z) ^ (j / 2) else 0, ?_⟩
  rw [aeval_eq_sum_range, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [blockVar_pow_two_mul, ite_eq_left_of_eq_true _ _ (eq_true (even_two_mul i)), Nat.mul_div_cancel_left i two_pos, smul_smul]
  · rw [hh _ (odd_two_mul_add_one i), zero_smul, zero_mul, zero_smul]

/-- A real polynomial with only odd powers, at `x_S`, is a multiple of `x_S`. -/
theorem exists_aeval_blockVar_eq_smul (S : Finset (Fin n)) (z : EuclideanPoint n) {h : ℝ[X]}
    (hh : ∀ j, Even j → h.coeff j = 0) : ∃ r : ℝ, aeval (blockVar S z) h = r • blockVar S z := by
  refine ⟨∑ j ∈ Finset.range (h.natDegree + 1), h.coeff j * if Even j then 0 else (-blockNormSq S z) ^ (j / 2), ?_⟩
  rw [aeval_eq_sum_range, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [hh _ (even_two_mul i), zero_smul, zero_mul, zero_smul]
  · rw [pow_succ, blockVar_pow_two_mul, ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_even_iff_odd.2 (odd_two_mul_add_one i))),
      show (2 * i + 1) / 2 = i by omega, smul_mul_assoc, one_mul, smul_smul]

end Realization

/-! ## The bi-axial setting `ℝ^{p+q}` -/

section Biaxial

variable {p q : ℕ}

theorem card_secondBlock : (secondBlock p q).card = q := by
  simp [secondBlock]

/-- The weights `a` on the first block, `b` on the second. -/
def biaxialWeights (p q : ℕ) (a b : ℝ) : Fin (p + q) → ℝ := fun i => if i ∈ firstBlock p q then a else b

theorem biaxialWeights_of_mem_first {a b : ℝ} {i : Fin (p + q)} (hi : i ∈ firstBlock p q) :
    biaxialWeights p q a b i = a := ite_eq_left_of_eq_true _ _ (eq_true hi)

theorem biaxialWeights_of_mem_second {a b : ℝ} {i : Fin (p + q)} (hi : i ∈ secondBlock p q) :
    biaxialWeights p q a b i = b :=
  ite_eq_right_of_eq_false _ _ <| eq_false fun h => Finset.disjoint_left.1 firstBlock_disjoint_secondBlock h hi

theorem biaxialWeights_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin (p + q)) : 0 < biaxialWeights p q a b i := by
  unfold biaxialWeights; split_ifs <;> assumption

/-- **The bi-axial weight** `γ_{a,b}(z) = exp(−½a|x|²) exp(−½b|y|²)` is the diagonal Gaussian of the weights. -/
theorem diagGaussian_biaxialWeights (a b : ℝ) (z : EuclideanPoint (p + q)) :
    diagGaussian (biaxialWeights p q a b) z =
      Real.exp (-(a * blockNormSq (firstBlock p q) z) / 2) * Real.exp (-(b * blockNormSq (secondBlock p q) z) / 2) := by
  have h1 : ∑ i ∈ firstBlock p q, biaxialWeights p q a b i * z i ^ 2 = a * blockNormSq (firstBlock p q) z := by
    rw [blockNormSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [biaxialWeights_of_mem_first hi]
  have h2 : ∑ i ∈ secondBlock p q, biaxialWeights p q a b i * z i ^ 2 = b * blockNormSq (secondBlock p q) z := by
    rw [blockNormSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [biaxialWeights_of_mem_second hi]
  rw [diagGaussian, ← Real.exp_add, diagQuad, ← firstBlock_union_secondBlock,
    Finset.sum_union firstBlock_disjoint_secondBlock, h1, h2]
  ring_nf

variable (p q) in
/-- **The generalized bi-axial Clifford–Hermite polynomial** `H_{j,p+q,a,b,k,l}(x, y)` [BDeSS03c, §§3.1, 4.1], by its
decomposition into the one-block polynomials `H_{s,p,a,k}(x)`, `H_{r,q,b,l}(y)` (`scaledHermiteVector`):
`H_{2t} = ∑ C(t, i) H_{2i}(x) H_{2(t−i)}(y)`, `H_{2t+1} = ∑ C(t, i)(H_{2i+1}(x) H_{2(t−i)}(y) + H_{2i}(x) H_{2(t−i)+1}(y))`;
`k = l = 0` gives `H_{j,p+q,a,b}`. -/
def biaxialHermite (a b : ℝ) (k l j : ℕ) (z : EuclideanPoint (p + q)) : EuclideanCliffordAlgebra (p + q) :=
  if Even j then
    ∑ i ∈ Finset.range (j / 2 + 1), ((j / 2).choose i : ℝ) •
      (aeval (blockVar (firstBlock p q) z) (scaledHermiteVector ((p : ℝ) + 2 * k) a (2 * i)) *
        aeval (blockVar (secondBlock p q) z) (scaledHermiteVector ((q : ℝ) + 2 * l) b (2 * (j / 2 - i))))
  else
    ∑ i ∈ Finset.range (j / 2 + 1), ((j / 2).choose i : ℝ) •
      (aeval (blockVar (firstBlock p q) z) (scaledHermiteVector ((p : ℝ) + 2 * k) a (2 * i + 1)) *
          aeval (blockVar (secondBlock p q) z) (scaledHermiteVector ((q : ℝ) + 2 * l) b (2 * (j / 2 - i))) +
        aeval (blockVar (firstBlock p q) z) (scaledHermiteVector ((p : ℝ) + 2 * k) a (2 * i)) *
          aeval (blockVar (secondBlock p q) z) (scaledHermiteVector ((q : ℝ) + 2 * l) b (2 * (j / 2 - i) + 1)))

/-- **The decomposition of `H_{2t}`** [BDeSS03c, p. 7]. -/
theorem biaxialHermite_two_mul (a b : ℝ) (k l t : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l (2 * t) z = ∑ i ∈ Finset.range (t + 1), (t.choose i : ℝ) •
      (aeval (blockVar (firstBlock p q) z) (scaledHermiteVector ((p : ℝ) + 2 * k) a (2 * i)) *
        aeval (blockVar (secondBlock p q) z) (scaledHermiteVector ((q : ℝ) + 2 * l) b (2 * (t - i)))) := by
  rw [biaxialHermite, ite_eq_left_of_eq_true _ _ (eq_true (even_two_mul t)), Nat.mul_div_cancel_left t two_pos]

/-- **The decomposition of `H_{2t+1}`** [BDeSS03c, p. 7]. -/
theorem biaxialHermite_two_mul_add_one (a b : ℝ) (k l t : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l (2 * t + 1) z = ∑ i ∈ Finset.range (t + 1), (t.choose i : ℝ) •
      (aeval (blockVar (firstBlock p q) z) (scaledHermiteVector ((p : ℝ) + 2 * k) a (2 * i + 1)) *
          aeval (blockVar (secondBlock p q) z) (scaledHermiteVector ((q : ℝ) + 2 * l) b (2 * (t - i))) +
        aeval (blockVar (firstBlock p q) z) (scaledHermiteVector ((p : ℝ) + 2 * k) a (2 * i)) *
          aeval (blockVar (secondBlock p q) z) (scaledHermiteVector ((q : ℝ) + 2 * l) b (2 * (t - i) + 1))) := by
  rw [biaxialHermite, ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_even_iff_odd.2 (odd_two_mul_add_one t))), show (2 * t + 1) / 2 = t by omega]

variable {k l : ℕ} {M : CliffordPolynomial (p + q)}

/-- **`H_{j,k,l}(x, y) M(z)` is the realization of `A^j M`** for `M ∈ M⁺_{(k,l)}`. -/
theorem biaxialHermite_mul_realize (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (a b : ℝ) (j : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z =
      cliffordPolynomialRealize (p + q) ((biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ j) M) z := by
  have hc1 : ((firstBlock p q).card : ℝ) = p := by rw [card_firstBlock]
  have hc2 : ((secondBlock p q).card : ℝ) = q := by rw [card_secondBlock]
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · rw [biaxialCreation_pow_two_mul firstBlock_disjoint_secondBlock firstBlock_union_secondBlock hM,
      biaxialHermite_two_mul, map_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, cliffordPolynomialRealize_blockVecPolyAct, cliffordPolynomialRealize_blockVecPolyAct,
      hc1, hc2, smul_mul_assoc, mul_assoc]
  · rw [biaxialCreation_pow_two_mul_add_one firstBlock_disjoint_secondBlock firstBlock_union_secondBlock hM,
      biaxialHermite_two_mul_add_one, map_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, map_add, Pi.add_apply, cliffordPolynomialRealize_blockVecPolyAct,
      cliffordPolynomialRealize_blockVecPolyAct, cliffordPolynomialRealize_blockVecPolyAct,
      cliffordPolynomialRealize_blockVecPolyAct, hc1, hc2, smul_mul_assoc, add_mul, mul_assoc, mul_assoc]

end Biaxial

end CliffordAnalysis

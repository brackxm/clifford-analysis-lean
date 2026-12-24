/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.BiaxialFueterExamplesRadial
public import CliffordAnalysis.CKSmooth.SurfaceCKExtension

/-!
# The worked examples of [PSS17]

[PSS17, p. 9] closes with six examples of the biaxial Fueter construction of Theorem 5,
`Ft^±_{3,3}[w, ⟨x, t⟩ᵏ, ⟨y, s⟩] = Δ^{k+1+2}[(u + ωνv) ⟨x, t⟩ᵏ ⟨y, s⟩]`, resp.
`Δ^{k+1+2}[(ωu + νv) ⟨x, t⟩ᵏ ⟨y, s⟩]`, for `p = q = 3`, `t, s ∈ ℝ³` arbitrary, `k = 1, 2` and
`w = z̄⁵, z̄⁸, z̄¹⁰` (`+`), `i z̄⁶, z̄⁹, z̄¹¹` (`−`). This file computes all six on
`Ω = {(x, y) : x, y ≠ 0}`:

* `innerProductMv`, `fischerLinear`, `fischerQuadratic` — the Fischer decompositions
  `⟨x, t⟩ = P₁ + x P₀` and `⟨x, t⟩² = P₂ + x P₁ + x² P₀` in `ℝ³` (`sum_fischerLinear`,
  `sum_fischerQuadratic`, with `Pⱼ` homogeneous monogenic, `fischerLinear_mem`,
  `fischerQuadratic_mem`), which put each example in the closed form of the proof of Theorem 5
  (`smoothLaplacian_iterate_biaxialMul_fischer_eqOn`,
  `smoothLaplacian_iterate_biaxialOddMul_fischer_eqOn`);
* the planar functions of that closed form, evaluated in
  `Polyaxial/BiaxialFueterExamplesRadial.lean`;
* `biaxialFueter_three_three_conjPow5`, …, `biaxialFueter_three_three_conjPow11` — **the six
  examples, corrected**: each is the printed right-hand side times a constant, `−1536`, `172032`,
  `110592`, `−9216`, `1548288`, `12165120`, after the Clifford words in `x, t, y, s` are put in
  normal form (`ω² = −1`, `x t + t x = −2⟨x, t⟩`, and the blocks anticommute);
* `biaxialFueter_three_three_conjPow5_printed`, … — **the printed formulas fail**, already at
  `x = t = e₁`, `y = s = e₁`, where both sides are nonzero multiples of `1 + e₁e₄` or of
  `e₁ + e₄`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Complex MvPolynomial
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The Fischer decompositions of `⟨x, t⟩` and `⟨x, t⟩²` -/

section Fischer

variable {n : ℕ}

/-- The scalar polynomial `⟨x, t⟩ = ∑ tᵢ xᵢ`. -/
def innerProductMv (t : EuclideanPoint n) : MvPolynomial (Fin n) ℝ := ∑ i, C (t i) * X i

private theorem innerProductMv_isHomogeneous (t : EuclideanPoint n) :
    (innerProductMv t).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

private theorem eval_innerProductMv (t x : EuclideanPoint n) :
    eval x (innerProductMv t) = ∑ i, t i * x i := by
  simp [innerProductMv]

private theorem pderiv_innerProductMv (t : EuclideanPoint n) (j : Fin n) :
    pderiv j (innerProductMv t) = C (t j) := by
  classical
  simp [innerProductMv, Pi.single_apply, Finset.sum_ite_eq']

private theorem sum_smul_generator (t : EuclideanPoint n) :
    ∑ j, t j • euclideanCliffordGenerator j = CliffordAlgebra.ι (euclideanQuadraticForm n) t := by
  rw [ι_eq_sum_single]
  rfl

private theorem polynomialDirac_tmul_innerProductMv (a : EuclideanCliffordAlgebra n)
    (t : EuclideanPoint n) (q : MvPolynomial (Fin n) ℝ) (hq : ∀ j, pderiv j q = 0) :
    polynomialDirac (CliffordPolynomial.tmul a (innerProductMv t * q)) =
      CliffordPolynomial.tmul (CliffordAlgebra.ι (euclideanQuadraticForm n) t * a) q := by
  rw [polynomialDirac_tmul_eq]
  simp only [Derivation.leibniz, hq, pderiv_innerProductMv, smul_eq_mul, mul_zero, zero_add]
  have e : ∀ x, CliffordPolynomial.tmul (euclideanCliffordGenerator x * a) (q * C (t x)) =
      CliffordPolynomial.tmul (t x • (euclideanCliffordGenerator x * a)) q := fun x => by
    rw [mul_comm, ← MvPolynomial.smul_eq_C_mul, CliffordPolynomial.tmul, CliffordPolynomial.tmul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  simp_rw [e]
  rw [CliffordPolynomial.tmul, ← TensorProduct.sum_tmul, ← sum_smul_generator, Finset.sum_mul]
  simp_rw [smul_mul_assoc]

private theorem ofClifford_mem (c : EuclideanCliffordAlgebra n) :
    CliffordPolynomial.ofClifford c ∈ homogeneousMonogenicSubmodule n 0 :=
  (mem_homogeneousMonogenicSubmodule _).2 ⟨CliffordPolynomial.tmul_mem_homogeneous c
    (isHomogeneous_one (Fin n) ℝ), polynomialDirac_ofClifford c⟩

private theorem position_ofClifford_mem_homogeneous (c : EuclideanCliffordAlgebra n) :
    polynomialPosition (CliffordPolynomial.ofClifford c) ∈ homogeneousCliffordSubmodule n 1 :=
  polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 (ofClifford_mem c)).1

private theorem polynomialDirac_position_ofClifford (c : EuclideanCliffordAlgebra n) :
    polynomialDirac (polynomialPosition (CliffordPolynomial.ofClifford c)) =
      -((n : ℝ) • CliffordPolynomial.ofClifford c) := by
  obtain ⟨h1, h2⟩ := (mem_homogeneousMonogenicSubmodule _).1 (ofClifford_mem c)
  rw [polynomialDirac_polynomialPosition_of_homogeneous_monogenic h1 h2, Nat.cast_smul_eq_nsmul]
  simp

/-- **The Fischer decomposition of `⟨x, t⟩` in `ℝ³`**: `⟨x, t⟩ = P₁(x) + x P₀`,
`P₁ = ⟨x, t⟩ + x t/3 ∈ M(1)`, `P₀ = −t/3 ∈ M(0)`. -/
def fischerLinear (t : EuclideanPoint 3) (j : ℕ) : CliffordPolynomial 3 :=
  if j = 0 then CliffordPolynomial.tmul 1 (innerProductMv t) +
      (1 / 3 : ℝ) • polynomialPosition (CliffordPolynomial.ofClifford
        (CliffordAlgebra.ι (euclideanQuadraticForm 3) t))
  else (-1 / 3 : ℝ) • CliffordPolynomial.ofClifford (CliffordAlgebra.ι (euclideanQuadraticForm 3) t)

private theorem fischerLinear_mem (t : EuclideanPoint 3) (j : ℕ) :
    fischerLinear t j ∈ homogeneousMonogenicSubmodule 3 (1 - j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine (mem_homogeneousMonogenicSubmodule _).2 ⟨?_, ?_⟩
    · simp only [fischerLinear, ↓reduceIte]
      exact add_mem (CliffordPolynomial.tmul_mem_homogeneous _ (innerProductMv_isHomogeneous t))
        (Submodule.smul_of_tower_mem _ _ (position_ofClifford_mem_homogeneous _))
    · simp only [fischerLinear, ↓reduceIte, PolynomialMonogenic]
      rw [polynomialDirac_add, polynomialDirac_real_smul, polynomialDirac_position_ofClifford,
        ← mul_one (innerProductMv t), polynomialDirac_tmul_innerProductMv _ _ _ (by simp),
        mul_one]
      rw [CliffordPolynomial.ofClifford]
      module
  · simp only [show 1 - j = 0 by omega, fischerLinear, hj.ne', ↓reduceIte]
    exact Submodule.smul_mem _ _ (ofClifford_mem _)

theorem sum_fischerLinear (t : EuclideanPoint 3) :
    CliffordPolynomial.tmul 1 (innerProductMv t) =
      ∑ j ∈ Finset.range (1 + 1), polynomialPositionPower j (fischerLinear t j) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, polynomialPositionPower_zero,
    polynomialPositionPower_succ, fischerLinear, one_ne_zero, ↓reduceIte]
  rw [show polynomialPosition ((-1 / 3 : ℝ) • CliffordPolynomial.ofClifford
      (CliffordAlgebra.ι (euclideanQuadraticForm 3) t)) = (-1 / 3 : ℝ) • polynomialPosition
        (CliffordPolynomial.ofClifford (CliffordAlgebra.ι (euclideanQuadraticForm 3) t)) from
    map_smul polynomialPositionLinearMap _ _]
  module

private theorem polynomialDirac_tmul_innerProductMv_sq (a : EuclideanCliffordAlgebra n)
    (t : EuclideanPoint n) :
    polynomialDirac (CliffordPolynomial.tmul a (innerProductMv t ^ 2)) =
      (2 : ℝ) • CliffordPolynomial.tmul (CliffordAlgebra.ι (euclideanQuadraticForm n) t * a)
        (innerProductMv t) := by
  rw [polynomialDirac_tmul_eq]
  simp only [Derivation.leibniz_pow, pderiv_innerProductMv, smul_eq_mul, Nat.reduceSub, pow_one]
  have e : ∀ x, CliffordPolynomial.tmul (euclideanCliffordGenerator x * a)
      (2 • (innerProductMv t * C (t x))) =
      (2 : ℝ) • CliffordPolynomial.tmul (t x • (euclideanCliffordGenerator x * a))
        (innerProductMv t) := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, mul_comm, ← MvPolynomial.smul_eq_C_mul, smul_smul,
      CliffordPolynomial.tmul, CliffordPolynomial.tmul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul]
    norm_num
  simp_rw [e]
  rw [← Finset.smul_sum, CliffordPolynomial.tmul, ← TensorProduct.sum_tmul, ← sum_smul_generator,
    Finset.sum_mul]
  simp_rw [smul_mul_assoc]

/-- **The Fischer decomposition of `⟨x, t⟩²` in `ℝ³`**: `⟨x, t⟩² = P₂(x) + x P₁(x) + x² P₀`,
`P₀ = −|t|²/3`, `P₁ = −(2/5) ⟨x, t⟩ t + (2/15) |t|² x`, `P₂ = ⟨x, t⟩² − x P₁ − x² P₀`. -/
def fischerQuadratic (t : EuclideanPoint 3) (j : ℕ) : CliffordPolynomial 3 :=
  let P₀ : CliffordPolynomial 3 := (-euclideanNormSq t / 3) • CliffordPolynomial.ofClifford 1
  let P₁ : CliffordPolynomial 3 := (-2 / 5 : ℝ) • CliffordPolynomial.tmul
      (CliffordAlgebra.ι (euclideanQuadraticForm 3) t) (innerProductMv t) +
    (2 / 15 * euclideanNormSq t) • polynomialPosition (CliffordPolynomial.ofClifford 1)
  if j = 0 then CliffordPolynomial.tmul 1 (innerProductMv t ^ 2) - polynomialPosition P₁ -
      polynomialPosition (polynomialPosition P₀)
  else if j = 1 then P₁ else P₀

private theorem fischerQuadratic_one_mem (t : EuclideanPoint 3) :
    fischerQuadratic t 1 ∈ homogeneousMonogenicSubmodule 3 1 := by
  refine (mem_homogeneousMonogenicSubmodule _).2 ⟨?_, ?_⟩
  · simp only [fischerQuadratic, one_ne_zero, ↓reduceIte]
    exact add_mem (Submodule.smul_of_tower_mem _ _
      (CliffordPolynomial.tmul_mem_homogeneous _ (innerProductMv_isHomogeneous t)))
      (Submodule.smul_of_tower_mem _ _ (position_ofClifford_mem_homogeneous _))
  · simp only [fischerQuadratic, one_ne_zero, ↓reduceIte, PolynomialMonogenic]
    rw [polynomialDirac_add, polynomialDirac_real_smul, polynomialDirac_real_smul,
      polynomialDirac_position_ofClifford, ← mul_one (innerProductMv t),
      polynomialDirac_tmul_innerProductMv _ _ _ (by simp), ι_mul_ι_self]
    simp only [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, ← TensorProduct.smul_tmul']
    module

private theorem fischerQuadratic_two_mem (t : EuclideanPoint 3) :
    fischerQuadratic t 2 ∈ homogeneousMonogenicSubmodule 3 0 := by
  simp only [fischerQuadratic, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
  exact Submodule.smul_mem _ _ (ofClifford_mem _)

private theorem fischerQuadratic_zero_mem (t : EuclideanPoint 3) :
    fischerQuadratic t 0 ∈ homogeneousMonogenicSubmodule 3 2 := by
  have h1 := (mem_homogeneousMonogenicSubmodule _).1 (fischerQuadratic_one_mem t)
  have h0 := (mem_homogeneousMonogenicSubmodule _).1 (fischerQuadratic_two_mem t)
  simp only [fischerQuadratic, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    ↓reduceIte] at h1 h0
  refine (mem_homogeneousMonogenicSubmodule _).2 ⟨?_, ?_⟩
  · simp only [fischerQuadratic, ↓reduceIte]
    exact sub_mem (sub_mem (CliffordPolynomial.tmul_mem_homogeneous _
      ((innerProductMv_isHomogeneous t).pow 2)) (polynomialPosition_mem_homogeneous h1.1))
      (polynomialPosition_mem_homogeneous (polynomialPosition_mem_homogeneous h0.1))
  · simp only [fischerQuadratic, ↓reduceIte, PolynomialMonogenic]
    rw [← polynomialDiracLinearMap_apply, map_sub, map_sub, polynomialDiracLinearMap_apply,
      polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply,
      polynomialDirac_tmul_innerProductMv_sq,
      polynomialDirac_polynomialPosition_of_homogeneous_monogenic h1.1 h1.2,
      show polynomialPosition (polynomialPosition ((-euclideanNormSq t / 3) •
        CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra 3))) =
        polynomialPositionPower 2 ((-euclideanNormSq t / 3) •
          CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra 3)) from rfl,
      polynomialDirac_polynomialPositionPower_of_even h0.1 h0.2 even_two]
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, polynomialPositionPower_succ,
      polynomialPositionPower_zero]
    rw [show polynomialPosition ((-euclideanNormSq t / 3) •
        CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra 3)) =
        (-euclideanNormSq t / 3) • polynomialPosition
          (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra 3)) from
      map_smul polynomialPositionLinearMap _ _]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, mul_one]
    module

private theorem fischerQuadratic_mem (t : EuclideanPoint 3) (j : ℕ) :
    fischerQuadratic t j ∈ homogeneousMonogenicSubmodule 3 (2 - j) := by
  rcases j with _ | _ | j
  · exact fischerQuadratic_zero_mem t
  · exact fischerQuadratic_one_mem t
  · have e : fischerQuadratic t (j + 2) = fischerQuadratic t 2 := by
      simp [fischerQuadratic]
    rw [e, show 2 - (j + 1 + 1) = 0 by omega]
    exact fischerQuadratic_two_mem t

theorem sum_fischerQuadratic (t : EuclideanPoint 3) :
    CliffordPolynomial.tmul 1 (innerProductMv t ^ 2) =
      ∑ j ∈ Finset.range (2 + 1), polynomialPositionPower j (fischerQuadratic t j) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, polynomialPositionPower_zero,
    polynomialPositionPower_succ, fischerQuadratic, one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, ↓reduceIte]
  abel

/-! ### The realized components -/

private theorem realize_tmul_innerProductMv (a : EuclideanCliffordAlgebra n)
    (t x : EuclideanPoint n) :
    cliffordPolynomialRealize n (CliffordPolynomial.tmul a (innerProductMv t)) x =
      (∑ i, t i * x i) • a := by
  rw [cliffordPolynomialRealize_tmul, eval_innerProductMv]

private theorem realize_position_ofClifford (a : EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialPosition (CliffordPolynomial.ofClifford a)) x =
      CliffordAlgebra.ι (euclideanQuadraticForm n) x * a := by
  rw [cliffordPolynomialRealize_polynomialPosition, smoothPosition, CliffordPolynomial.ofClifford,
    cliffordPolynomialRealize_tmul]
  simp

private theorem realize_fischerLinear_zero (t x : EuclideanPoint 3) :
    cliffordPolynomialRealize 3 (fischerLinear t 0) x =
      (∑ i, t i * x i) • 1 + (1 / 3 : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm 3) x *
        CliffordAlgebra.ι (euclideanQuadraticForm 3) t) := by
  simp only [fischerLinear, ↓reduceIte, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    realize_tmul_innerProductMv, realize_position_ofClifford]

private theorem realize_fischerLinear_succ (t x : EuclideanPoint 3) (j : ℕ) :
    cliffordPolynomialRealize 3 (fischerLinear t (j + 1)) x =
      (-1 / 3 : ℝ) • CliffordAlgebra.ι (euclideanQuadraticForm 3) t := by
  simp [fischerLinear, CliffordPolynomial.ofClifford]

private theorem realize_fischerQuadratic_two (t x : EuclideanPoint 3) :
    cliffordPolynomialRealize 3 (fischerQuadratic t 2) x =
      (-euclideanNormSq t / 3) • (1 : EuclideanCliffordAlgebra 3) := by
  simp [fischerQuadratic, CliffordPolynomial.ofClifford]

private theorem realize_fischerQuadratic_one (t x : EuclideanPoint 3) :
    cliffordPolynomialRealize 3 (fischerQuadratic t 1) x =
      (-2 / 5 * ∑ i, t i * x i) • CliffordAlgebra.ι (euclideanQuadraticForm 3) t +
        (2 / 15 * euclideanNormSq t) • CliffordAlgebra.ι (euclideanQuadraticForm 3) x := by
  simp only [fischerQuadratic, one_ne_zero, ↓reduceIte, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, realize_tmul_innerProductMv, realize_position_ofClifford, mul_one, smul_smul]

private theorem realize_fischerQuadratic_zero (t x : EuclideanPoint 3) :
    cliffordPolynomialRealize 3 (fischerQuadratic t 0) x =
      (∑ i, t i * x i) ^ 2 • 1 - CliffordAlgebra.ι (euclideanQuadraticForm 3) x *
        cliffordPolynomialRealize 3 (fischerQuadratic t 1) x -
      CliffordAlgebra.ι (euclideanQuadraticForm 3) x *
        (CliffordAlgebra.ι (euclideanQuadraticForm 3) x *
          cliffordPolynomialRealize 3 (fischerQuadratic t 2) x) := by
  simp only [fischerQuadratic, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    map_sub, Pi.sub_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  rw [cliffordPolynomialRealize_tmul]
  simp [eval_innerProductMv]

end Fischer

/-! ## The algebra of `x`, `t` and `y`, `s` -/

section Words

variable {p q : ℕ}

/-- The relations of two vectors of each block: `x² = −|x|²`, `t x = −x t − 2⟨x, t⟩`, and the
vectors of different blocks anticommute. -/
private theorem blockVectors_relations (x t : EuclideanPoint p) (y s : EuclideanPoint q) :
    let xv := firstBlockHom p q (CliffordAlgebra.ι (euclideanQuadraticForm p) x)
    let tv := firstBlockHom p q (CliffordAlgebra.ι (euclideanQuadraticForm p) t)
    let yv := secondBlockHom p q (CliffordAlgebra.ι (euclideanQuadraticForm q) y)
    let sv := secondBlockHom p q (CliffordAlgebra.ι (euclideanQuadraticForm q) s)
    xv * xv = (-euclideanNormSq x) • 1 ∧ tv * tv = (-euclideanNormSq t) • 1 ∧
      tv * xv = -(xv * tv) + (-2 * ∑ i, t i * x i) • 1 ∧
      yv * yv = (-euclideanNormSq y) • 1 ∧ sv * sv = (-euclideanNormSq s) • 1 ∧
      sv * yv = -(yv * sv) + (-2 * ∑ i, s i * y i) • 1 ∧
      yv * xv = -(xv * yv) ∧ yv * tv = -(tv * yv) ∧ sv * xv = -(xv * sv) ∧
      sv * tv = -(tv * sv) := by
  intro xv tv yv sv
  have sq : ∀ {m : ℕ} (v : EuclideanPoint m),
      CliffordAlgebra.ι (euclideanQuadraticForm m) v * CliffordAlgebra.ι _ v =
        (-euclideanNormSq v) • 1 := fun v => ι_mul_ι_self v
  have an : ∀ {m : ℕ} (a b : EuclideanPoint m),
      CliffordAlgebra.ι (euclideanQuadraticForm m) b * CliffordAlgebra.ι _ a =
        -(CliffordAlgebra.ι _ a * CliffordAlgebra.ι _ b) + (-2 * ∑ i, b i * a i) • 1 := by
    intro m a b
    have h := ι_mul_ι_add_ι_mul_ι a b
    rw [Algebra.algebraMap_eq_smul_one, dotProduct] at h
    rw [show (∑ i, b i * a i) = ∑ i, a i * b i from Finset.sum_congr rfl fun i _ => mul_comm _ _]
    rw [← h]; abel
  have cr : ∀ (v : EuclideanPoint p) (u : EuclideanPoint q),
      secondBlockHom p q (CliffordAlgebra.ι _ u) * firstBlockHom p q (CliffordAlgebra.ι _ v) =
        -(firstBlockHom p q (CliffordAlgebra.ι _ v) * secondBlockHom p q (CliffordAlgebra.ι _ u)) :=
    fun v u => by
      rw [firstBlockHom_ι, secondBlockHom_ι, ι_firstBlock_mul_ι_secondBlock, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cr _ _, cr _ _, cr _ _, cr _ _⟩
  · simp only [xv, ← map_mul, sq, map_smul, map_one]
  · simp only [tv, ← map_mul, sq, map_smul, map_one]
  · simp only [xv, tv]
    rw [← map_mul, an x t, map_add, map_neg, map_mul, map_smul, map_one]
  · simp only [yv, ← map_mul, sq, map_smul, map_one]
  · simp only [sv, ← map_mul, sq, map_smul, map_one]
  · simp only [yv, sv]
    rw [← map_mul, an y s, map_add, map_neg, map_mul, map_smul, map_one]

end Words


/-! ## The six examples -/

section Examples

/-- The open quadrant `Re z, Im z > 0`. -/
private abbrev quadrantC : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

private theorem isOpen_quadrantC : IsOpen quadrantC :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)

set_option hygiene false in
/-- Read the closed form of `Ft^±_{3,3}` off in the words `1, x, t, xt` times `1, y, s, ys`:
realize the Fischer components, write `ω = x/r`, `ν = y/ρ`, order the products with
`x² = −r²`, `tx = −xt − 2⟨x, t⟩`, `y² = −ρ²`, `sy = −ys − 2⟨y, s⟩` and the anticommutation of
the two blocks, and compare the coefficients. -/
local macro "biaxial_example_normalize" : tactic => `(tactic| (
  simp only [Function.iterate_zero, id, Function.iterate_one, realize_fischerLinear_zero,
    realize_fischerLinear_succ, realize_fischerQuadratic_zero, realize_fischerQuadratic_one,
    realize_fischerQuadratic_two, cliffordPolynomialRealize_involuteCoeff,
    CliffordAlgebra.involute_ι, Matrix.cons_val_zero, Matrix.cons_val_one, firstBlockUnit,
    secondBlockUnit, map_add, map_sub, map_neg, map_smul, map_mul, map_one]
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8, R9, R10⟩ :=
    blockVectors_relations (p := 3) (q := 3) (firstBlockPart 3 X) t (secondBlockPart 3 X) s
  have hx0 : 0 < Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) := hr
  have hy0 : 0 < Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) := hρ
  have hx2 := (Real.sq_sqrt (euclideanNormSq_nonneg (firstBlockPart 3 X))).symm
  have hy2 := (Real.sq_sqrt (euclideanNormSq_nonneg (secondBlockPart 3 X))).symm
  rw [show (∑ i, firstBlockPart 3 X i * t i) = ∑ i, t i * firstBlockPart 3 X i from
      Finset.sum_congr rfl fun i _ => mul_comm _ _,
    show (∑ i, secondBlockPart 3 X i * s i) = ∑ i, s i * secondBlockPart 3 X i from
      Finset.sum_congr rfl fun i _ => mul_comm _ _]
  rw [hx2] at R1
  rw [hy2] at R4
  have Z : ∀ {u v w : EuclideanCliffordAlgebra (3 + 3)}, u * v = w → ∀ Z, u * (v * Z) = w * Z :=
    fun h Z => by rw [← mul_assoc, h]
  have d6 : ((6 : ℕ)‼ : ℝ) = 48 := by norm_num [Nat.doubleFactorial]
  have d4 : ((4 : ℕ)‼ : ℝ) = 8 := by norm_num [Nat.doubleFactorial]
  have d2 : ((2 : ℕ)‼ : ℝ) = 2 := by norm_num [Nat.doubleFactorial]
  simp only [d6, d4, d2, mul_assoc, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, neg_mul,
    mul_neg, one_mul, mul_one, smul_add, smul_neg, smul_sub, sub_mul, mul_sub, smul_smul, neg_smul,
    R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, Z R1, Z R2, Z R3, Z R4, Z R5, Z R6, Z R7, Z R8, Z R9,
    Z R10]
  match_scalars <;> field_simp <;> ring))

/-- **[PSS17, p. 9]**, corrected: `Ft^+_{3,3}[z̄⁵, ⟨x, t⟩, ⟨y, s⟩]` on
`Ω = {(x, y) : x, y ≠ 0}`; the printed right-hand side is off by the factor `-1536`. -/
theorem biaxialFueter_three_three_conjPow5 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 5) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 5) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (-1536 : ℝ) •
        ((10 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (6 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 5 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (-2 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3 *
            (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        ((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 3 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 5 *
                    (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (-((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  have hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ ((fun z => starRingEnd ℂ z ^ 5) z))
      quadrantC := by
    simp only [map_pow, Complex.conj_conj]; fun_prop
  show EqOn (smoothLaplacian^[1 + 1 + (3 + 3 - 2) / 2] _) _ _
  intro X hX
  rw [sum_fischerLinear t, sum_fischerLinear s,
    smoothLaplacian_iterate_biaxialMul_fischer_eqOn (by decide) (by decide) isOpen_quadrantC
      (fun z hz => hz) hw _ _ (fischerLinear_mem t) (fischerLinear_mem s) hX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, biaxialFueterTerm]
  have m0 : Nat.multinomial Finset.univ ![1, 1, 2] = 12 := by decide
  have m1 : Nat.multinomial Finset.univ ![1, 2, 1] = 12 := by decide
  have m2 : Nat.multinomial Finset.univ ![2, 1, 1] = 12 := by decide
  have m3 : Nat.multinomial Finset.univ ![2, 2, 0] = 6 := by decide
  simp (config := { decide := true }) only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv, ↓reduceIte, m0, m1, m2, m3]
  obtain ⟨hr, hρ⟩ := pos_of_mem_planeToC_preimage_quadrant (Ξc := quadrantC) (fun z hz => hz) _ hX
  have e00f := conjPow5_plus_00_fst hr hρ
  have e00s := conjPow5_plus_00_snd hr hρ
  have e01f := conjPow5_plus_01_fst hr hρ
  have e01s := conjPow5_plus_01_snd hr hρ
  have e10f := conjPow5_plus_10_fst hr hρ
  have e10s := conjPow5_plus_10_snd hr hρ
  have e11f := conjPow5_plus_11_fst hr hρ
  have e11s := conjPow5_plus_11_snd hr hρ
  simp only [biaxialMul, biaxialOddMul, e00f, e00s, e01f, e01s, e10f, e10s, e11f, e11s]
  biaxial_example_normalize

/-- **[PSS17, p. 9]**, corrected: `Ft^+_{3,3}[z̄⁸, ⟨x, t⟩, ⟨y, s⟩]` on
`Ω = {(x, y) : x, y ≠ 0}`; the printed right-hand side is off by the factor `172032`. -/
theorem biaxialFueter_three_three_conjPow8 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 8) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 8) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (172032 : ℝ) •
        ((10 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (-2 * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (2 * (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  have hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ ((fun z => starRingEnd ℂ z ^ 8) z))
      quadrantC := by
    simp only [map_pow, Complex.conj_conj]; fun_prop
  show EqOn (smoothLaplacian^[1 + 1 + (3 + 3 - 2) / 2] _) _ _
  intro X hX
  rw [sum_fischerLinear t, sum_fischerLinear s,
    smoothLaplacian_iterate_biaxialMul_fischer_eqOn (by decide) (by decide) isOpen_quadrantC
      (fun z hz => hz) hw _ _ (fischerLinear_mem t) (fischerLinear_mem s) hX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, biaxialFueterTerm]
  have m0 : Nat.multinomial Finset.univ ![1, 1, 2] = 12 := by decide
  have m1 : Nat.multinomial Finset.univ ![1, 2, 1] = 12 := by decide
  have m2 : Nat.multinomial Finset.univ ![2, 1, 1] = 12 := by decide
  have m3 : Nat.multinomial Finset.univ ![2, 2, 0] = 6 := by decide
  simp (config := { decide := true }) only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv, ↓reduceIte, m0, m1, m2, m3]
  obtain ⟨hr, hρ⟩ := pos_of_mem_planeToC_preimage_quadrant (Ξc := quadrantC) (fun z hz => hz) _ hX
  have e00f := conjPow8_plus_00_fst hr hρ
  have e00s := conjPow8_plus_00_snd hr hρ
  have e01f := conjPow8_plus_01_fst hr hρ
  have e01s := conjPow8_plus_01_snd hr hρ
  have e10f := conjPow8_plus_10_fst hr hρ
  have e10s := conjPow8_plus_10_snd hr hρ
  have e11f := conjPow8_plus_11_fst hr hρ
  have e11s := conjPow8_plus_11_snd hr hρ
  simp only [biaxialMul, biaxialOddMul, e00f, e00s, e01f, e01s, e10f, e10s, e11f, e11s]
  biaxial_example_normalize

/-- **[PSS17, p. 9]**, corrected: `Ft^+_{3,3}[z̄¹⁰, ⟨x, t⟩, ⟨y, s⟩]` on
`Ω = {(x, y) : x, y ≠ 0}`; the printed right-hand side is off by the factor `110592`. -/
theorem biaxialFueter_three_three_conjPow10 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 10) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 10) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (110592 : ℝ) •
        ((140 * (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (-56 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (-4 * (7 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 4 - 14 *
            Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 5 *
                    Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 4) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  have hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ ((fun z => starRingEnd ℂ z ^ 10) z))
      quadrantC := by
    simp only [map_pow, Complex.conj_conj]; fun_prop
  show EqOn (smoothLaplacian^[1 + 1 + (3 + 3 - 2) / 2] _) _ _
  intro X hX
  rw [sum_fischerLinear t, sum_fischerLinear s,
    smoothLaplacian_iterate_biaxialMul_fischer_eqOn (by decide) (by decide) isOpen_quadrantC
      (fun z hz => hz) hw _ _ (fischerLinear_mem t) (fischerLinear_mem s) hX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, biaxialFueterTerm]
  have m0 : Nat.multinomial Finset.univ ![1, 1, 2] = 12 := by decide
  have m1 : Nat.multinomial Finset.univ ![1, 2, 1] = 12 := by decide
  have m2 : Nat.multinomial Finset.univ ![2, 1, 1] = 12 := by decide
  have m3 : Nat.multinomial Finset.univ ![2, 2, 0] = 6 := by decide
  simp (config := { decide := true }) only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv, ↓reduceIte, m0, m1, m2, m3]
  obtain ⟨hr, hρ⟩ := pos_of_mem_planeToC_preimage_quadrant (Ξc := quadrantC) (fun z hz => hz) _ hX
  have e00f := conjPow10_plus_00_fst hr hρ
  have e00s := conjPow10_plus_00_snd hr hρ
  have e01f := conjPow10_plus_01_fst hr hρ
  have e01s := conjPow10_plus_01_snd hr hρ
  have e10f := conjPow10_plus_10_fst hr hρ
  have e10s := conjPow10_plus_10_snd hr hρ
  have e11f := conjPow10_plus_11_fst hr hρ
  have e11s := conjPow10_plus_11_snd hr hρ
  simp only [biaxialMul, biaxialOddMul, e00f, e00s, e01f, e01s, e10f, e10s, e11f, e11s]
  biaxial_example_normalize

/-- **[PSS17, p. 9]**, corrected: `Ft^-_{3,3}[i z̄⁶, ⟨x, t⟩, ⟨y, s⟩]` on
`Ω = {(x, y) : x, y ≠ 0}`; the printed right-hand side is off by the factor `-9216`. -/
theorem biaxialFueter_three_three_iConjPow6 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => I * starRingEnd ℂ z ^ 6) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => I * starRingEnd ℂ z ^ 6) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (-9216 : ℝ) •
        ((2 / Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-((3 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 5 *
                    (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i))) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
                    (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
                    (∑ i, firstBlockPart 3 X i * t i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  have hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ ((fun z => I * starRingEnd ℂ z ^ 6) z))
      quadrantC := by
    simp only [map_mul, map_pow, Complex.conj_conj, Complex.conj_I]; fun_prop
  show EqOn (smoothLaplacian^[1 + 1 + (3 + 3 - 2) / 2] _) _ _
  intro X hX
  rw [sum_fischerLinear t, sum_fischerLinear s,
    smoothLaplacian_iterate_biaxialOddMul_fischer_eqOn (by decide) (by decide) isOpen_quadrantC
      (fun z hz => hz) hw _ _ (fischerLinear_mem t) (fischerLinear_mem s) hX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, biaxialFueterTerm]
  have m0 : Nat.multinomial Finset.univ ![1, 1, 2] = 12 := by decide
  have m1 : Nat.multinomial Finset.univ ![1, 2, 1] = 12 := by decide
  have m2 : Nat.multinomial Finset.univ ![2, 1, 1] = 12 := by decide
  have m3 : Nat.multinomial Finset.univ ![2, 2, 0] = 6 := by decide
  simp (config := { decide := true }) only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv, ↓reduceIte, m0, m1, m2, m3]
  obtain ⟨hr, hρ⟩ := pos_of_mem_planeToC_preimage_quadrant (Ξc := quadrantC) (fun z hz => hz) _ hX
  have e00f := iConjPow6_minus_00_fst hr hρ
  have e00s := iConjPow6_minus_00_snd hr hρ
  have e01f := iConjPow6_minus_01_fst hr hρ
  have e01s := iConjPow6_minus_01_snd hr hρ
  have e10f := iConjPow6_minus_10_fst hr hρ
  have e10s := iConjPow6_minus_10_snd hr hρ
  have e11f := iConjPow6_minus_11_fst hr hρ
  have e11s := iConjPow6_minus_11_snd hr hρ
  simp only [biaxialMul, biaxialOddMul, e00f, e00s, e01f, e01s, e10f, e10s, e11f, e11s]
  biaxial_example_normalize

/-- **[PSS17, p. 9]**, corrected: `Ft^-_{3,3}[z̄⁹, ⟨x, t⟩, ⟨y, s⟩]` on
`Ω = {(x, y) : x, y ≠ 0}`; the printed right-hand side is off by the factor `1548288`. -/
theorem biaxialFueter_three_three_conjPow9 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[4] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 9) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 9) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (1548288 : ℝ) •
        ((2 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-2 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  have hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ ((fun z => starRingEnd ℂ z ^ 9) z))
      quadrantC := by
    simp only [map_pow, Complex.conj_conj]; fun_prop
  show EqOn (smoothLaplacian^[1 + 1 + (3 + 3 - 2) / 2] _) _ _
  intro X hX
  rw [sum_fischerLinear t, sum_fischerLinear s,
    smoothLaplacian_iterate_biaxialOddMul_fischer_eqOn (by decide) (by decide) isOpen_quadrantC
      (fun z hz => hz) hw _ _ (fischerLinear_mem t) (fischerLinear_mem s) hX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, biaxialFueterTerm]
  have m0 : Nat.multinomial Finset.univ ![1, 1, 2] = 12 := by decide
  have m1 : Nat.multinomial Finset.univ ![1, 2, 1] = 12 := by decide
  have m2 : Nat.multinomial Finset.univ ![2, 1, 1] = 12 := by decide
  have m3 : Nat.multinomial Finset.univ ![2, 2, 0] = 6 := by decide
  simp (config := { decide := true }) only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv, ↓reduceIte, m0, m1, m2, m3]
  obtain ⟨hr, hρ⟩ := pos_of_mem_planeToC_preimage_quadrant (Ξc := quadrantC) (fun z hz => hz) _ hX
  have e00f := conjPow9_minus_00_fst hr hρ
  have e00s := conjPow9_minus_00_snd hr hρ
  have e01f := conjPow9_minus_01_fst hr hρ
  have e01s := conjPow9_minus_01_snd hr hρ
  have e10f := conjPow9_minus_10_fst hr hρ
  have e10s := conjPow9_minus_10_snd hr hρ
  have e11f := conjPow9_minus_11_fst hr hρ
  have e11s := conjPow9_minus_11_snd hr hρ
  simp only [biaxialMul, biaxialOddMul, e00f, e00s, e01f, e01s, e10f, e10s, e11f, e11s]
  biaxial_example_normalize

/-- **[PSS17, p. 9]**, corrected: `Ft^-_{3,3}[z̄¹¹, ⟨x, t⟩², ⟨y, s⟩]` on
`Ω = {(x, y) : x, y ≠ 0}`; the printed right-hand side is off by the factor `12165120`. -/
theorem biaxialFueter_three_three_conjPow11 (t s : EuclideanPoint 3) :
    EqOn (smoothLaplacian^[5] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 11) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 11) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t ^ 2)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X => (12165120 : ℝ) •
        ((40 * (∑ i, firstBlockPart 3 X i * t i) ^ 2 * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-56 * (∑ i, firstBlockPart 3 X i * t i) ^ 2 * (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        (-4 * (7 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) * euclideanNormSq t *
                (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        (8 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) * euclideanNormSq t *
                (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) ^ 2) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s) +
        ((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 4 - 14 *
            Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 5 *
                    Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 4) * euclideanNormSq t) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  have hw : DifferentiableOn ℂ (fun z => starRingEnd ℂ ((fun z => starRingEnd ℂ z ^ 11) z))
      quadrantC := by
    simp only [map_pow, Complex.conj_conj]; fun_prop
  show EqOn (smoothLaplacian^[2 + 1 + (3 + 3 - 2) / 2] _) _ _
  intro X hX
  rw [sum_fischerQuadratic t, sum_fischerLinear s,
    smoothLaplacian_iterate_biaxialOddMul_fischer_eqOn (by decide) (by decide) isOpen_quadrantC
      (fun z hz => hz) hw _ _ (fischerQuadratic_mem t) (fischerLinear_mem s) hX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, biaxialFueterTerm]
  have m0 : Nat.multinomial Finset.univ ![1, 1, 3] = 20 := by decide
  have m1 : Nat.multinomial Finset.univ ![1, 2, 2] = 30 := by decide
  have m2 : Nat.multinomial Finset.univ ![2, 1, 2] = 30 := by decide
  have m3 : Nat.multinomial Finset.univ ![2, 2, 1] = 30 := by decide
  have m4 : Nat.multinomial Finset.univ ![3, 1, 1] = 20 := by decide
  have m5 : Nat.multinomial Finset.univ ![3, 2, 0] = 10 := by decide
  simp (config := { decide := true }) only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv, ↓reduceIte, m0, m1, m2, m3, m4, m5]
  obtain ⟨hr, hρ⟩ := pos_of_mem_planeToC_preimage_quadrant (Ξc := quadrantC) (fun z hz => hz) _ hX
  have e00f := conjPow11_minus_00_fst hr hρ
  have e00s := conjPow11_minus_00_snd hr hρ
  have e01f := conjPow11_minus_01_fst hr hρ
  have e01s := conjPow11_minus_01_snd hr hρ
  have e10f := conjPow11_minus_10_fst hr hρ
  have e10s := conjPow11_minus_10_snd hr hρ
  have e11f := conjPow11_minus_11_fst hr hρ
  have e11s := conjPow11_minus_11_snd hr hρ
  have e20f := conjPow11_minus_20_fst hr hρ
  have e20s := conjPow11_minus_20_snd hr hρ
  have e21f := conjPow11_minus_21_fst hr hρ
  have e21s := conjPow11_minus_21_snd hr hρ
  simp only
      [biaxialMul, biaxialOddMul, e00f, e00s, e01f, e01s, e10f, e10s, e11f, e11s, e20f,
          e20s, e21f, e21s]
  biaxial_example_normalize


/-! ### The printed formulas fail -/

/-- `e₁ ∈ ℝ³`. -/
private abbrev e₁ : EuclideanPoint 3 := Pi.single 0 1

/-- The test point `x = e₁`, `y = e₁` of `ℝ³ ⊕ ℝ³`. -/
private def testPoint : EuclideanPoint (3 + 3) := Fin.append e₁ e₁

private theorem firstBlockPart_testPoint : firstBlockPart 3 testPoint = e₁ := by
  funext i; simp only [firstBlockPart, testPoint, Fin.append_left]

private theorem secondBlockPart_testPoint : secondBlockPart 3 testPoint = e₁ := by
  funext i; simp only [secondBlockPart, testPoint, Fin.append_right]

private theorem euclideanNormSq_e₁ : euclideanNormSq e₁ = 1 := by
  simp [euclideanNormSq, Pi.single_apply]

private theorem sum_e₁_mul_e₁ : ∑ i, e₁ i * e₁ i = 1 := by
  simp [Pi.single_apply]

private theorem testPoint_mem :
    testPoint ∈ biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im}) := by
  simp [biaxialDomain, firstBlockPart_testPoint, secondBlockPart_testPoint, euclideanNormSq_e₁,
    planeToC]

private theorem not_eqOn_of_eqOn_smul {n : ℕ}
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} {κ : ℝ} (hκ : κ ≠ 1) (h : EqOn f (fun X => κ • g X) Ω)
    {X₀ : EuclideanPoint n} (hX₀ : X₀ ∈ Ω) (hg : g X₀ ≠ 0) : ¬ EqOn f g Ω := fun h' => by
  have e : κ • g X₀ = g X₀ := (h hX₀).symm.trans (h' hX₀)
  have : (κ - 1) • g X₀ = 0 := by rw [sub_smul, one_smul, e, sub_self]
  exact hg ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hκ))

private theorem testVec_relations :
    firstBlockHom 3 3 (CliffordAlgebra.ι _ e₁) * firstBlockHom 3 3 (CliffordAlgebra.ι _ e₁) = -1 ∧
      secondBlockHom 3 3 (CliffordAlgebra.ι _ e₁) * secondBlockHom 3 3 (CliffordAlgebra.ι _ e₁) =
        -1 ∧
      secondBlockHom 3 3 (CliffordAlgebra.ι _ e₁) * firstBlockHom 3 3 (CliffordAlgebra.ι _ e₁) =
        -(firstBlockHom 3 3 (CliffordAlgebra.ι _ e₁) *
          secondBlockHom 3 3 (CliffordAlgebra.ι _ e₁)) := by
  obtain ⟨-, R2, -, -, R5, -, -, R8, -, -⟩ := blockVectors_relations (p := 3) (q := 3)
    e₁ e₁ e₁ e₁
  simp only [euclideanNormSq_e₁] at R2 R5
  exact ⟨by rw [R2]; simp, by rw [R5]; simp, R8⟩

private theorem smul_one_add_smul_testWord_ne_zero (α β : ℝ) (h : α ≠ 0 ∨ β ≠ 0) :
    α • (1 : EuclideanCliffordAlgebra (3 + 3)) +
      β • (firstBlockHom 3 3 (CliffordAlgebra.ι _ e₁) *
        secondBlockHom 3 3 (CliffordAlgebra.ι _ e₁)) ≠ 0 := by
  obtain ⟨hu, hv, huv⟩ := testVec_relations
  set u := firstBlockHom 3 3 (CliffordAlgebra.ι _ e₁)
  set v := secondBlockHom 3 3 (CliffordAlgebra.ι _ e₁)
  intro h0
  have hw : u * v * (u * v) = -1 := by
    calc u * v * (u * v) = u * (v * u) * v := by simp only [mul_assoc]
      _ = -(u * u * (v * v)) := by rw [huv]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [hu, hv]; simp
  have key : (α • (1 : EuclideanCliffordAlgebra (3 + 3)) - β • (u * v)) *
      (α • 1 + β • (u * v)) = (α ^ 2 + β ^ 2) • (1 : EuclideanCliffordAlgebra (3 + 3)) := by
    simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hw]
    module
  rw [h0, mul_zero] at key
  rcases smul_eq_zero.1 key.symm with h2 | h2
  · rcases h with h | h
    · exact h (by nlinarith [sq_nonneg α, sq_nonneg β])
    · exact h (by nlinarith [sq_nonneg α, sq_nonneg β])
  · exact one_ne_zero h2

private theorem smul_add_smul_testVec_ne_zero (α β : ℝ) (h : α ≠ 0 ∨ β ≠ 0) :
    α • firstBlockHom 3 3 (CliffordAlgebra.ι _ e₁) +
      β • secondBlockHom 3 3 (CliffordAlgebra.ι _ e₁) ≠ 0 := by
  obtain ⟨hu, hv, huv⟩ := testVec_relations
  set u := firstBlockHom 3 3 (CliffordAlgebra.ι _ e₁)
  set v := secondBlockHom 3 3 (CliffordAlgebra.ι _ e₁)
  intro h0
  have key : (α • u + β • v) * (α • u + β • v) =
      (-(α ^ 2 + β ^ 2)) • (1 : EuclideanCliffordAlgebra (3 + 3)) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, hu, hv, huv]
    module
  rw [h0, mul_zero] at key
  rcases smul_eq_zero.1 key.symm with h2 | h2
  · rcases h with h | h
    · exact h (by nlinarith [sq_nonneg α, sq_nonneg β])
    · exact h (by nlinarith [sq_nonneg α, sq_nonneg β])
  · exact one_ne_zero h2

/-- **[PSS17, p. 9]**, as printed: the formula for
`Ft^+_{3,3}[z̄⁵, ⟨x, t⟩, ⟨y, s⟩]`, without the factor `-1536`, fails
already at `x = t = e₁`, `y = s = e₁`. -/
theorem biaxialFueter_three_three_conjPow5_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 5) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 5) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (10 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (6 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 5 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (-2 / Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3 *
            (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        ((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 3 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 5 *
                    (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (-((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 3)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  intro h
  refine not_eqOn_of_eqOn_smul (by norm_num) (biaxialFueter_three_three_conjPow5 _ _) testPoint_mem
      ?_ (h e₁ e₁)
  simp only [firstBlockPart_testPoint, secondBlockPart_testPoint, sum_e₁_mul_e₁,
    euclideanNormSq_e₁, Real.sqrt_one]
  intro h0
  refine smul_one_add_smul_testWord_ne_zero 10 6 (by norm_num) (Eq.trans ?_ h0)
  module

/-- **[PSS17, p. 9]**, as printed: the formula for
`Ft^+_{3,3}[z̄⁸, ⟨x, t⟩, ⟨y, s⟩]`, without the factor `172032`, fails
already at `x = t = e₁`, `y = s = e₁`. -/
theorem biaxialFueter_three_three_conjPow8_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 8) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 8) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (10 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (-2 * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (2 * (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  intro h
  refine not_eqOn_of_eqOn_smul (by norm_num) (biaxialFueter_three_three_conjPow8 _ _) testPoint_mem
      ?_ (h e₁ e₁)
  simp only [firstBlockPart_testPoint, secondBlockPart_testPoint, sum_e₁_mul_e₁,
    euclideanNormSq_e₁, Real.sqrt_one]
  intro h0
  refine smul_one_add_smul_testWord_ne_zero 10 0 (by norm_num) (Eq.trans ?_ h0)
  module

/-- **[PSS17, p. 9]**, as printed: the formula for
`Ft^+_{3,3}[z̄¹⁰, ⟨x, t⟩, ⟨y, s⟩]`, without the factor `110592`, fails
already at `x = t = e₁`, `y = s = e₁`. -/
theorem biaxialFueter_three_three_conjPow10_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 10) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 10) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (140 * (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (1 : EuclideanCliffordAlgebra (3 + 3)) +
        (-56 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (-4 * (7 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, secondBlockPart 3 X i * s i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i)) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ s)) +
        (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 4 - 14 *
            Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 5 *
                    Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 4) •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ t) * secondBlockHom 3 3 (CliffordAlgebra.ι _ s)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  intro h
  refine not_eqOn_of_eqOn_smul (by norm_num) (biaxialFueter_three_three_conjPow10 _ _)
      testPoint_mem ?_ (h e₁ e₁)
  simp only [firstBlockPart_testPoint, secondBlockPart_testPoint, sum_e₁_mul_e₁,
    euclideanNormSq_e₁, Real.sqrt_one]
  intro h0
  refine smul_one_add_smul_testWord_ne_zero 0 (-76) (by norm_num) (Eq.trans ?_ h0)
  module

/-- **[PSS17, p. 9]**, as printed: the formula for
`Ft^-_{3,3}[i z̄⁶, ⟨x, t⟩, ⟨y, s⟩]`, without the factor `-9216`, fails
already at `x = t = e₁`, `y = s = e₁`. -/
theorem biaxialFueter_three_three_iConjPow6_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => I * starRingEnd ℂ z ^ 6) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => I * starRingEnd ℂ z ^ 6) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (2 / Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
            (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-((3 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 5 *
                    (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i))) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
                    (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 + 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3 *
                    (∑ i, firstBlockPart 3 X i * t i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  intro h
  refine not_eqOn_of_eqOn_smul (by norm_num) (biaxialFueter_three_three_iConjPow6 _ _)
      testPoint_mem ?_ (h e₁ e₁)
  simp only [firstBlockPart_testPoint, secondBlockPart_testPoint, sum_e₁_mul_e₁,
    euclideanNormSq_e₁, Real.sqrt_one]
  intro h0
  refine smul_add_smul_testVec_ne_zero 8 (-2) (by norm_num) (Eq.trans ?_ h0)
  module

/-- **[PSS17, p. 9]**, as printed: the formula for
`Ft^-_{3,3}[z̄⁹, ⟨x, t⟩, ⟨y, s⟩]`, without the factor `1548288`, fails
already at `x = t = e₁`, `y = s = e₁`. -/
theorem biaxialFueter_three_three_conjPow9_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[4] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 9) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 9) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (2 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-2 * (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  intro h
  refine not_eqOn_of_eqOn_smul (by norm_num) (biaxialFueter_three_three_conjPow9 _ _) testPoint_mem
      ?_ (h e₁ e₁)
  simp only [firstBlockPart_testPoint, secondBlockPart_testPoint, sum_e₁_mul_e₁,
    euclideanNormSq_e₁, Real.sqrt_one]
  intro h0
  refine smul_add_smul_testVec_ne_zero 2 (-2) (by norm_num) (Eq.trans ?_ h0)
  module

/-- **[PSS17, p. 9]**, as printed: the formula for
`Ft^-_{3,3}[z̄¹¹, ⟨x, t⟩², ⟨y, s⟩]`, without the factor `12165120`, fails
already at `x = t = e₁`, `y = s = e₁`. -/
theorem biaxialFueter_three_three_conjPow11_printed :
    ¬ ∀ t s : EuclideanPoint 3, EqOn (smoothLaplacian^[5] (biaxialOddMul 3
        (fun r ρ => holPlaneRe (fun z => starRingEnd ℂ z ^ 11) (radialPlanePoint r ρ))
        (fun r ρ => holPlaneIm (fun z => starRingEnd ℂ z ^ 11) (radialPlanePoint r ρ))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv t ^ 2)))
        (cliffordPolynomialRealize 3 (CliffordPolynomial.tmul 1 (innerProductMv s)))))
      (fun X =>
        (40 * (∑ i, firstBlockPart 3 X i * t i) ^ 2 * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (-56 * (∑ i, firstBlockPart 3 X i * t i) ^ 2 * (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        (-4 * (7 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 5 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) * euclideanNormSq t *
                (∑ i, secondBlockPart 3 X i * s i)) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) +
        (8 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) * (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ t) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) * euclideanNormSq t *
                (∑ i, secondBlockPart 3 X i * s i)) •
          firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) +
        (4 * (5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 - 7 *
            Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2) *
                (∑ i, firstBlockPart 3 X i * t i) ^ 2) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s) +
        ((5 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 4 - 14 *
            Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
                Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 5 *
                    Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 4) * euclideanNormSq t) •
          secondBlockHom 3 3 (CliffordAlgebra.ι _ s))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.re ∧ 0 < z.im})) := by
  intro h
  refine not_eqOn_of_eqOn_smul (by norm_num) (biaxialFueter_three_three_conjPow11 _ _)
      testPoint_mem ?_ (h e₁ e₁)
  simp only [firstBlockPart_testPoint, secondBlockPart_testPoint, sum_e₁_mul_e₁,
    euclideanNormSq_e₁, Real.sqrt_one]
  intro h0
  refine smul_add_smul_testVec_ne_zero 16 (-76) (by norm_num) (Eq.trans ?_ h0)
  module


end Examples

end CliffordAnalysis

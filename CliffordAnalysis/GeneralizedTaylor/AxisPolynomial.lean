/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.PolynomialFunction

/-!
# Translating polynomials along the axis

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, the projection `Π(k)` onto spherical degree `k` in
`x ∈ ℝ^a` (`y ∈ ℝ^b` a parameter) acts in `x` only, so it commutes with the translations
`P ↦ P(· + c)` along the axis `{x = 0}`. In [DSS92, II.5.1, p. 265] the domain is
`SO(p)`-invariant with convex sections, and in [DSS92, II.5.2, Definition 5.2.1, p. 269] the
projection is taken for fixed `(ρ, y)`, so it does not see a centre on the axis; here the
commutation is a statement about polynomials. This is the polynomial step towards moving
the generalized Taylor series of [DSS92, II.5.2, p. 269] from balls about the origin to balls
centred on the axis (`GeneralizedTaylor/AxisBall.lean`).

* `mvTranslate`, `polynomialTranslate` — the substitution `xᵢ ↦ xᵢ + cᵢ` on real and on
  Clifford-valued polynomials; `cliffordPolynomialRealize_polynomialTranslate`:
  `(τ_c P)(x) = P(x + c)`.
* `polynomialTranslate_polynomialPartialDerivative` — `∂ᵢ τ_c = τ_c ∂ᵢ` for every `i`, so
  `τ_c` keeps monogenic polynomials monogenic (`polynomialMonogenic_polynomialTranslate`).
* `polynomialTranslate_blockPosition`, `polynomialTranslate_blockEuler`,
  `polynomialTranslate_polynomialScalarMul_blockRadiusSq` — when `c` vanishes on the block `S`,
  `τ_c` commutes with `x_S`, `E_S` and multiplication by `r_S²`; it commutes with `∂_{x_S}` for any
  `c`, so it keeps `M⁺(k)` of the block (`polynomialTranslate_mem_blockMonogenicSubmodule`).
* `blockProjection_polynomialTranslate` — **`Π(k) τ_c = τ_c Π(k)`** for `c` on the axis
  `{x = 0}`, by induction over the block Fischer decomposition `P = ∑ r_x^{2m} x^σ P_{m,σ,k}`.
* `cliffordHomogeneousComponent_polynomialTranslate_mem` — for `G` of `T_k` (monogenic, kept by
  `Π(k)`), every homogeneous part of `τ_c G` is again a polynomial of `T_k`.

## Deviations from the source

The source does not state the commutation; it is implicit in its definition of `T_k(Ω)` for an
`SO(p)`-invariant `Ω` through the projections on `S^{p−1}` for fixed `(ρ, y)`. Here `Π(k)` is the
polynomial projection of the block Fischer decomposition, and the commutation is proved.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The substitution `xᵢ ↦ xᵢ + cᵢ` -/

/-- The substitution `xᵢ ↦ xᵢ + cᵢ` on real polynomials, `p ↦ p(· + c)`. -/
def mvTranslate (c : EuclideanPoint n) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  bind₁ fun i => X i + C (c i)

theorem eval_mvTranslate (c x : EuclideanPoint n) (p : MvPolynomial (Fin n) ℝ) :
    eval x (mvTranslate c p) = eval (x + c) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvTranslate]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [mvTranslate] at hp ⊢
    rw [map_mul, eval_mul, hp]
    simp

/-- `∂ᵢ (p(· + c)) = (∂ᵢ p)(· + c)`. -/
theorem pderiv_mvTranslate (c : EuclideanPoint n) (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    pderiv i (mvTranslate c p) = mvTranslate c (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvTranslate]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [mvTranslate] at hp ⊢
    simp only [map_mul, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, bind₁_X_right,
      pderiv_C]
    by_cases h : i = j
    · subst h; simp
    · simp [Ne.symm h]

theorem mvTranslate_X_of_eq_zero {c : EuclideanPoint n} {i : Fin n} (hc : c i = 0) :
    mvTranslate c (X i) = X i := by
  simp [mvTranslate, hc]

theorem mvTranslate_blockRadiusSq {c : EuclideanPoint n} {S : Finset (Fin n)}
    (hc : ∀ i ∈ S, c i = 0) : mvTranslate c (blockRadiusSq S) = blockRadiusSq S := by
  simp only [blockRadiusSq, map_sum, map_pow]
  exact Finset.sum_congr rfl fun i hi => by rw [mvTranslate_X_of_eq_zero (hc i hi)]

/-- **The translate `P ↦ P(· + c)` of a Clifford-valued polynomial**, coefficientwise. -/
def polynomialTranslate (c : EuclideanPoint n) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n) (mvTranslate c).toLinearMap

@[simp]
theorem polynomialTranslate_tmul (c : EuclideanPoint n) (A : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialTranslate c (CliffordPolynomial.tmul A p) =
      CliffordPolynomial.tmul A (mvTranslate c p) :=
  rfl

/-- **`(τ_c P)(x) = P(x + c)`.** -/
theorem cliffordPolynomialRealize_polynomialTranslate (c : EuclideanPoint n)
    (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialTranslate c P) x =
      cliffordPolynomialRealize n P (x + c) := by
  induction P using TensorProduct.inductionOn with
  | tmul A p =>
    change cliffordPolynomialRealize n (polynomialTranslate c (CliffordPolynomial.tmul A p)) x = _
    rw [polynomialTranslate_tmul, cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul,
      eval_mvTranslate]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ]

/-- **`∂ᵢ τ_c = τ_c ∂ᵢ`.** -/
theorem polynomialTranslate_polynomialPartialDerivative (c : EuclideanPoint n) (i : Fin n)
    (P : CliffordPolynomial n) :
    polynomialTranslate c (polynomialPartialDerivative i P) =
      polynomialPartialDerivative i (polynomialTranslate c P) := by
  induction P using TensorProduct.inductionOn with
  | tmul A p =>
    change polynomialTranslate c (polynomialPartialDerivative i (CliffordPolynomial.tmul A p)) =
      polynomialPartialDerivative i (polynomialTranslate c (CliffordPolynomial.tmul A p))
    rw [polynomialPartialDerivative_tmul, polynomialTranslate_tmul, polynomialTranslate_tmul,
      polynomialPartialDerivative_tmul, pderiv_mvTranslate]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- `τ_c (g F) = (τ_c g)(τ_c F)` for a scalar polynomial `g`. -/
theorem polynomialTranslate_polynomialScalarMul (c : EuclideanPoint n)
    (g : MvPolynomial (Fin n) ℝ) (P : CliffordPolynomial n) :
    polynomialTranslate c (polynomialScalarMul g P) =
      polynomialScalarMul (mvTranslate c g) (polynomialTranslate c P) := by
  induction P using TensorProduct.inductionOn with
  | tmul A p =>
    change polynomialTranslate c (polynomialScalarMul g (CliffordPolynomial.tmul A p)) =
      polynomialScalarMul (mvTranslate c g) (polynomialTranslate c (CliffordPolynomial.tmul A p))
    rw [polynomialScalarMul_tmul, polynomialTranslate_tmul, polynomialTranslate_tmul,
      polynomialScalarMul_tmul, map_mul]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem polynomialTranslate_polynomialCoordinateMultiplication {c : EuclideanPoint n} {i : Fin n}
    (hc : c i = 0) (P : CliffordPolynomial n) :
    polynomialTranslate c (polynomialCoordinateMultiplication i P) =
      polynomialCoordinateMultiplication i (polynomialTranslate c P) := by
  induction P using TensorProduct.inductionOn with
  | tmul A p =>
    change polynomialTranslate c
        (polynomialCoordinateMultiplication i (CliffordPolynomial.tmul A p)) =
      polynomialCoordinateMultiplication i (polynomialTranslate c (CliffordPolynomial.tmul A p))
    rw [polynomialCoordinateMultiplication_tmul, polynomialTranslate_tmul, polynomialTranslate_tmul,
      polynomialCoordinateMultiplication_tmul, map_mul, mvTranslate_X_of_eq_zero hc]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem polynomialTranslate_polynomialDirac (c : EuclideanPoint n) (P : CliffordPolynomial n) :
    polynomialTranslate c (polynomialDirac P) = polynomialDirac (polynomialTranslate c P) := by
  simp only [polynomialDirac_eq_sum, map_sum, map_smul,
    polynomialTranslate_polynomialPartialDerivative]

/-- `τ_c` keeps monogenic polynomials monogenic. -/
theorem polynomialMonogenic_polynomialTranslate (c : EuclideanPoint n) {P : CliffordPolynomial n}
    (hP : PolynomialMonogenic P) : PolynomialMonogenic (polynomialTranslate c P) := by
  rw [PolynomialMonogenic, ← polynomialTranslate_polynomialDirac, hP, map_zero]

theorem polynomialTranslate_blockDirac (c : EuclideanPoint n) (S : Finset (Fin n))
    (P : CliffordPolynomial n) :
    polynomialTranslate c (blockDirac S P) = blockDirac S (polynomialTranslate c P) := by
  simp only [blockDirac_apply, map_sum, map_smul, polynomialTranslate_polynomialPartialDerivative]

theorem polynomialTranslate_blockPosition {c : EuclideanPoint n} {S : Finset (Fin n)}
    (hc : ∀ i ∈ S, c i = 0) (P : CliffordPolynomial n) :
    polynomialTranslate c (blockPosition S P) = blockPosition S (polynomialTranslate c P) := by
  simp only [blockPosition_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i hi => by
    rw [polynomialTranslate_polynomialCoordinateMultiplication (hc i hi)]

theorem polynomialTranslate_blockEuler {c : EuclideanPoint n} {S : Finset (Fin n)}
    (hc : ∀ i ∈ S, c i = 0) (P : CliffordPolynomial n) :
    polynomialTranslate c (blockEuler S P) = blockEuler S (polynomialTranslate c P) := by
  simp only [blockEuler_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [polynomialTranslate_polynomialCoordinateMultiplication (hc i hi),
      polynomialTranslate_polynomialPartialDerivative]

theorem polynomialTranslate_polynomialScalarMul_blockRadiusSq {c : EuclideanPoint n}
    {S : Finset (Fin n)} (hc : ∀ i ∈ S, c i = 0) (m : ℕ) (P : CliffordPolynomial n) :
    polynomialTranslate c (polynomialScalarMul (blockRadiusSq S ^ m) P) =
      polynomialScalarMul (blockRadiusSq S ^ m) (polynomialTranslate c P) := by
  rw [polynomialTranslate_polynomialScalarMul, map_pow, mvTranslate_blockRadiusSq hc]

/-- `τ_c` keeps `M⁺(k)` of a block on which `c` vanishes. -/
theorem polynomialTranslate_mem_blockMonogenicSubmodule {c : EuclideanPoint n}
    {S : Finset (Fin n)} (hc : ∀ i ∈ S, c i = 0) {k : Fin 1 → ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ blockMonogenicSubmodule (fun _ : Fin 1 => S) k) :
    polynomialTranslate c P ∈ blockMonogenicSubmodule (fun _ : Fin 1 => S) k := fun j => by
  obtain ⟨hD, hE⟩ := hP j
  refine ⟨?_, ?_⟩
  · rw [← polynomialTranslate_blockDirac, hD, map_zero]
  · rw [← polynomialTranslate_blockEuler hc, hE, LinearMap.map_smul_of_tower]

/-! ## `Π(k)` commutes with translations along the axis -/

variable {a b : ℕ}

/-- **`Π(k) τ_c = τ_c Π(k)`** for `c` on the axis `{x = 0}` ([DSS92, II.5.2, Definition 5.2.1,
p. 269]): the pieces `r_x^{2m} x^σ P`, `P ∈ M⁺(l)` of the block `x`, are carried to the pieces
`r_x^{2m} x^σ (τ_c P)` with `τ_c P ∈ M⁺(l)`. -/
theorem blockProjection_polynomialTranslate (ha : 0 < a) (hb : 0 < b) {c : EuclideanPoint (a + b)}
    (hc : ∀ i ∈ firstBlock a b, c i = 0) (k : ℕ) (P : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k (polynomialTranslate c P) =
      polynomialTranslate c (blockProjection (twoBlocks a b) 0 k P) := by
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hne : ∀ _ : Fin 1, (twoBlocks a b 0).Nonempty := fun _ => twoBlocks_nonempty ha hb 0
  have hc' : ∀ i ∈ twoBlocks a b 0, c i = 0 := hc
  refine polyaxialFischer_induction hdisj hne (motive := fun P =>
    blockProjection (twoBlocks a b) 0 k (polynomialTranslate c P) =
      polynomialTranslate c (blockProjection (twoBlocks a b) 0 k P))
    (fun i s l F hF => ?_) (by simp) (fun P Q hP hQ => by simp only [map_add, hP, hQ]) P
  have hi : i = Finsupp.single 0 (i 0) := by
    refine Finsupp.ext fun j => ?_
    rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  have hs : s = fun _ => s 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have hpiece : ∀ G, polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s G =
      polynomialScalarMul (blockRadiusSq (twoBlocks a b 0) ^ i 0)
        ((blockPosition (twoBlocks a b 0))^[(s 0).toNat] G) := fun G => by
    rw [hi, hs, polyaxialFischerPiece_singleBlock, Finsupp.single_eq_same]
  have htr : polynomialTranslate c
      (polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s F) =
      polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s (polynomialTranslate c F) := by
    rw [hpiece, hpiece, polynomialTranslate_polynomialScalarMul_blockRadiusSq hc']
    congr 1
    generalize (s 0).toNat = e
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        polynomialTranslate_blockPosition hc', ih]
  have hF' := polynomialTranslate_mem_blockMonogenicSubmodule hc' hF
  rw [htr]
  simp only [blockProjection]
  rw [polyaxialProjection_piece hdisj hne _ l i s hF',
    polyaxialProjection_piece hdisj hne _ l i s hF]
  split_ifs
  · exact htr.symm
  · simp

/-- **The homogeneous parts of a translate of a polynomial of `T_k` lie in `T_k`**: for `G`
monogenic with `Π(k) G = G` and `c` on the axis, every homogeneous part of `τ_c G` is monogenic,
homogeneous and kept by `Π(k)`. -/
theorem cliffordHomogeneousComponent_polynomialTranslate_mem (ha : 0 < a) (hb : 0 < b)
    {c : EuclideanPoint (a + b)} (hc : ∀ i ∈ firstBlock a b, c i = 0) {k : ℕ}
    {G : CliffordPolynomial (a + b)} (hm : PolynomialMonogenic G)
    (hG : blockProjection (twoBlocks a b) 0 k G = G) (m : ℕ) :
    cliffordHomogeneousComponent m (polynomialTranslate c G) ∈
      generalizedTaylorPolynomialSpace a b k m := by
  refine mem_generalizedTaylorPolynomialSpace.2 ⟨cliffordHomogeneousComponent_mem m _,
    PolynomialMonogenic.cliffordHomogeneousComponent
      (polynomialMonogenic_polynomialTranslate c hm) m, ?_⟩
  rw [blockProjection_cliffordHomogeneousComponent ha hb,
    blockProjection_polynomialTranslate ha hb hc, hG]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.RepeatedProduct

/-!
# Symmetrized (classical) Fueter polynomials

Classically ([DSS92, II.1.5, Def. 1.5.1 and Remark 1.5.4 (2), pp. 173–174] and
[BDS82, 11.2.2, p. 68], both of which carry an extra `1/α!`; see the reference key in
`references.md`), the *Fueter polynomial* of a spatial exponent vector `α` is the
**symmetrized ambient product** of degree-one Fueter variables

`V_α = (1/|α|!) ∑_σ z_{i_{σ 1}} ⋯ z_{i_{σ |α|}}`,

where the word `(i₁, …, i_{|α|})` lists each coordinate `i` exactly `α i` times,
the product is the ordinary product of `CKPolynomial n`, and the sum runs over
all `|α|!` orderings.  Elsewhere in this library `ckFueterMonomial 1 α` is
*defined* as `CK(x^α)`, and the "repeated product" of `CK.RepeatedProduct` uses
the transported product `ckProduct`, which is commutative monomial
multiplication on the boundary.  Neither is the classical object.  This file
supplies the symmetrized product and proves the identification `V_α = CK(x^α)`
in the cases listed below; `CK/SymmetrizedGeneral.lean` proves it for every `α`.
This is finding `R2` of `docs/audit-polynomial-ck.md`.

The subtlety is real: the ambient product does **not** preserve CK-monogenicity
(`Examples/AmbientProduct.lean` exhibits `z₀ z₁` in two spatial variables), and
symmetrization is exactly what restores it.

## What is defined

* `ckFueterWordProduct l` — the ordered *ambient* product `z_{l₀} ⋯ z_{l_{k}}`.
* `ckFueterSymmetrized l` — the mean of `ckFueterWordProduct` over
  `l.permutations`, i.e. over all `l.length !` orderings counted with
  multiplicity.
* `ckFueterExponentWord α`, `ckFueterPolynomial α` — the word of an exponent
  vector and the classical Fueter polynomial `V_α`.
* `ckGenerator i`, `ckGeneratorCommutator i F` — the constant Clifford
  generator `eᵢ` and the commutator `eᵢ F - F eᵢ`.
* `ckDirectionalFueterVariable t` — the Fueter variable `⟨t, x⟩ - x₀ e_t` in a
  real direction `t`, the generating function of the `V_α`.

## What is proved unconditionally

* Leibniz rules for the ambient product: `ckPartialDerivative_mul`,
  `ckTimeDerivative_mul`, `ckSpatialDirac_mul`, `ckDirac_mul`.
* `ckDirac_mul_ckFueterVariable`: `D (F zᵢ) = (D F) zᵢ + [eᵢ, F]`.  The
  commutator is the *entire* obstruction to monogenicity of the ambient
  product.
* `ckGeneratorCommutator_ckFueterVariable`: `[eᵢ, z_j] = (e_j eᵢ - eᵢ e_j) x₀`,
  hence `ckGeneratorCommutator_ckFueterVariable_swap`, its antisymmetry in
  `i, j`.  Antisymmetry is the mechanism by which symmetrization works.
* `ckBoundaryEval_mul`: boundary evaluation is multiplicative for the ambient
  products.
* `ckBoundaryEval_ckFueterSymmetrized`: `V` always restricts to `x^α` on the
  boundary, for *every* word.
* Consequently `ckFueterSymmetrized_eq_ckFueterMonomial_of_ckDirac_eq_zero` and
  `ckFueterPolynomial_eq_ckFueterMonomial_of_ckDirac_eq_zero`: by CK uniqueness,
  `V_α = CK(x^α)` **as soon as `V_α` is CK-monogenic**.  All remaining content
  of the classical identification is that monogenicity.

## What is proved about monogenicity

* `ckDirac_ckFueterVariable_pow`, `ckFueterPolynomial_single_eq_ckFueterMonomial`
  — a single repeated coordinate, every degree: `V_{d εᵢ} = zᵢ^d = CK(xᵢ^d)`.
* `ckDirac_ckFueterSymmetrized_pair`,
  `ckFueterPolynomial_pair_eq_ckFueterMonomial` — degree two, all coordinates:
  `½(zᵢ z_j + z_j zᵢ) = CK(xᵢ x_j)`.
* `ckDirac_ckFueterSymmetrized_triple`,
  `ckFueterPolynomial_triple_eq_ckFueterMonomial` — degree three, all
  coordinates.
* `ckDirac_ckDirectionalFueterVariable_pow` and
  `ckDirectionalFueterVariable_pow_eq_ckExtension` — for **every** real
  direction `t` and **every** degree `d`, the ambient power
  `(⟨t, x⟩ - x₀ e_t)^d` is CK-monogenic and equals `CK(⟨t, x⟩^d)`.  This is the
  classical generating identity, and it is proved in full generality.

## The general case

`ckDirac (ckFueterSymmetrized l) = 0` for **every** word `l`, hence `V_α = CK(x^α)` for every
`α`, is proved in `CK/SymmetrizedGeneral.lean` (`ckDirac_ckFueterSymmetrized`,
`ckFueterPolynomial_eq_ckFueterMonomial`).  The mechanism is the one described above — the
transposition of two positions negates the generator commutator and fixes every other factor —
organised not as a positional expansion over `Equiv.Perm (Fin d)` but as a recursion: choosing
the first letter enumerates the permutations of a word (as a multiset), which makes the
unnormalised symmetrized sums "divided powers" for the coordinate derivatives,
`∂ᵢ S l = |l| ∑_{b ∈ l, b = i} S (l.erase b)`, and then `D S l` is a sum over ordered pairs of
distinct positions that is its own negative.  The special cases in this file remain as they
are: they are the explicit computations the general argument abstracts.  The alternative route
through the directional generating identity `ckDirac_ckDirectionalFueterVariable_pow` and a
multinomial expansion is *not* the one taken; that expansion is proved afterwards, in
`CK/GeneratingFunction.lean`, *from* the identification and the commutative multinomial theorem
on the boundary.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

/-- Local restatement of `mul_neg`.  On `CKPolynomial n` the `Neg` coming from
the tensor-product additive group and the one reachable from the
`Algebra.TensorProduct` ring structure are definitionally but not syntactically
equal, so the mathlib lemma does not rewrite.  Restating it here pins the
instances that actually occur in goals. -/
private theorem ckMulNeg
    {n : ℕ} (F G : CKPolynomial n) : F * (-G) = -(F * G) :=
  mul_neg F G

/-- Local restatement of `neg_mul`; see `ckMulNeg`. -/
private theorem ckNegMul
    {n : ℕ} (F G : CKPolynomial n) : (-F) * G = -(F * G) :=
  neg_mul F G

/-- The `i`th Euclidean Clifford generator, viewed as a constant CK polynomial. -/
def ckGenerator {n : ℕ} (i : Fin n) : CKPolynomial n :=
  CKPolynomial.tmul
    (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) 1

/-- Clifford scalar multiplication on CK polynomials is left multiplication by
the corresponding constant CK polynomial. -/
theorem cliffordSmul_eq_mul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (F : CKPolynomial n) :
    a • F = CKPolynomial.tmul a 1 * F := by
  induction F using TensorProduct.inductionOn with
  | tmul b q =>
      change a • (b ⊗ₜ[ℝ] q) = (a ⊗ₜ[ℝ] (1 : MvPolynomial (Option (Fin n)) ℝ)) *
        (b ⊗ₜ[ℝ] q)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
        smul_eq_mul]
  | add x y hx hy => rw [smul_add, hx, hy, mul_add]

/-- Leibniz rule for CK partial differentiation along the ambient product. -/
theorem ckPartialDerivative_mul
    {n : ℕ} (v : Option (Fin n)) (F G : CKPolynomial n) :
    ckPartialDerivative v (F * G) =
      ckPartialDerivative v F * G + F * ckPartialDerivative v G := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      induction G using TensorProduct.inductionOn with
      | tmul b q =>
          change ckPartialDerivative v
              (CKPolynomial.tmul a p * CKPolynomial.tmul b q) =
            ckPartialDerivative v (CKPolynomial.tmul a p) * CKPolynomial.tmul b q +
              CKPolynomial.tmul a p *
                ckPartialDerivative v (CKPolynomial.tmul b q)
          rw [Algebra.TensorProduct.tmul_mul_tmul, ckPartialDerivative_tmul,
            ckPartialDerivative_tmul, ckPartialDerivative_tmul,
            MvPolynomial.pderiv_mul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul]
          exact TensorProduct.tmul_add _ _ _
      | add x y hx hy =>
          simp only [mul_add, map_add, hx, hy]
          abel
  | add x y hx hy =>
      simp only [add_mul, map_add, hx, hy]
      abel

/-- Leibniz rule for the distinguished CK derivative along the ambient
product. -/
theorem ckTimeDerivative_mul
    {n : ℕ} (F G : CKPolynomial n) :
    ckTimeDerivative (F * G) =
      ckTimeDerivative F * G + F * ckTimeDerivative G :=
  ckPartialDerivative_mul none F G

/-- The spatial CK Dirac operator written with left multiplication by the
constant generator polynomials instead of Clifford scalar multiplication. -/
theorem ckSpatialDirac_eq_sum_mul
    {n : ℕ} (F : CKPolynomial n) :
    ckSpatialDirac F =
      ∑ i, ckGenerator i * ckPartialDerivative (some i) F := by
  rw [ckSpatialDirac_eq_sum]
  exact Finset.sum_congr rfl fun i _ => cliffordSmul_eq_mul _ _

/-- Leibniz rule for the spatial CK Dirac operator.  The Clifford generators
are inserted on the far left, so the second summand is *not* `F * D̲ G`; this
is precisely why the ambient product does not preserve monogenicity. -/
theorem ckSpatialDirac_mul
    {n : ℕ} (F G : CKPolynomial n) :
    ckSpatialDirac (F * G) =
      ckSpatialDirac F * G +
        ∑ i, ckGenerator i * F * ckPartialDerivative (some i) G := by
  rw [ckSpatialDirac_eq_sum_mul, ckSpatialDirac_eq_sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ckPartialDerivative_mul, mul_add, ← mul_assoc, ← mul_assoc]

/-- Leibniz rule for the full CK Dirac operator on an ambient product. -/
theorem ckDirac_mul
    {n : ℕ} (F G : CKPolynomial n) :
    ckDirac (F * G) =
      ckDirac F * G +
        (F * ckTimeDerivative G +
          ∑ i, ckGenerator i * F * ckPartialDerivative (some i) G) := by
  rw [ckDirac, ckDirac, ckTimeDerivative_mul, ckSpatialDirac_mul, add_mul]
  abel

/-! ### Derivatives of the degree-one Fueter variables -/

@[simp]
theorem ckTimeDerivative_ckFueterVariable
    {n : ℕ} (i : Fin n) :
    ckTimeDerivative (ckFueterVariable i) = -ckGenerator i := by
  rw [ckFueterVariable_eq_spatial_sub_time_generator, map_sub]
  have h₁ : ckTimeDerivative
      (CKPolynomial.spatialCoordinate (n := n) i) = 0 :=
    ckTimeDerivative_spatialCoordinate i
  have h₂ : ckTimeDerivative
      (CKPolynomial.tmul
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
        (MvPolynomial.X none)) = ckGenerator i := by
    rw [ckTimeDerivative_tmul, MvPolynomial.pderiv_X_self]
    rfl
  rw [h₁, h₂, zero_sub]

@[simp]
theorem ckPartialDerivative_ckFueterVariable
    {n : ℕ} (i j : Fin n) :
    ckPartialDerivative (some j) (ckFueterVariable i) =
      if j = i then 1 else 0 := by
  rw [ckFueterVariable_eq_spatial_sub_time_generator, map_sub]
  have h₂ : ckPartialDerivative (some j)
      (CKPolynomial.tmul
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
        (MvPolynomial.X none)) = 0 := by
    rw [ckPartialDerivative_tmul,
      MvPolynomial.pderiv_X_of_ne (by simp : (none : Option (Fin n)) ≠ some j)]
    simp [CKPolynomial.tmul]
  rw [h₂, sub_zero]
  rcases eq_or_ne j i with h | h
  · subst h
    change ckPartialDerivative (some j)
      (CKPolynomial.tmul 1 (MvPolynomial.X (some j))) = _
    rw [ckPartialDerivative_tmul, MvPolynomial.pderiv_X_self]
    simp [CKPolynomial.tmul, Algebra.TensorProduct.one_def]
  · change ckPartialDerivative (some j)
      (CKPolynomial.tmul 1 (MvPolynomial.X (some i))) = _
    rw [ckPartialDerivative_tmul,
      MvPolynomial.pderiv_X_of_ne (by simpa using fun hh => h hh.symm :
        (some i : Option (Fin n)) ≠ some j)]
    simp [CKPolynomial.tmul, h]

/-! ### The commutator obstruction -/

/-- The commutator of the `i`th constant Clifford generator with a CK
polynomial. -/
def ckGeneratorCommutator
    {n : ℕ} (i : Fin n) (F : CKPolynomial n) : CKPolynomial n :=
  ckGenerator i * F - F * ckGenerator i

/-- The commutator with a fixed generator is a derivation for the ambient
product. -/
theorem ckGeneratorCommutator_mul
    {n : ℕ} (i : Fin n) (F G : CKPolynomial n) :
    ckGeneratorCommutator i (F * G) =
      ckGeneratorCommutator i F * G + F * ckGeneratorCommutator i G := by
  simp only [ckGeneratorCommutator, sub_mul, mul_sub, mul_assoc]
  abel

@[simp]
theorem ckGeneratorCommutator_one
    {n : ℕ} (i : Fin n) :
    ckGeneratorCommutator i (1 : CKPolynomial n) = 0 := by
  simp [ckGeneratorCommutator]

/-- **The obstruction to monogenicity of the ambient product.**  Multiplying a
CK polynomial on the right by a degree-one Fueter variable adds exactly one
generator commutator to its CK Dirac image.  So for a monogenic `F`, the product
`F zᵢ` is monogenic if and only if `ckGeneratorCommutator i F` vanishes.

The `if and only if` is stated for a degree-one Fueter variable on the right,
and does not generalize to two arbitrary monogenics: for a general `G`,
`ckDirac (F * G)` is `F ∂₀G + ∑ᵢ eᵢ F ∂ᵢG` (`ckDirac_mul`), which is not a
generator commutator of anything. -/
theorem ckDirac_mul_ckFueterVariable
    {n : ℕ} (F : CKPolynomial n) (i : Fin n) :
    ckDirac (F * ckFueterVariable i) =
      ckDirac F * ckFueterVariable i + ckGeneratorCommutator i F := by
  rw [ckDirac_mul, ckTimeDerivative_ckFueterVariable, ckGeneratorCommutator]
  have hsum :
      (∑ j, ckGenerator j * F *
          ckPartialDerivative (some j) (ckFueterVariable i)) =
        ckGenerator i * F := by
    simp
  rw [hsum]
  simp only [ckMulNeg, sub_eq_add_neg]
  abel

/-- Explicit value of the generator commutator on a degree-one Fueter variable:
`[eᵢ, z_j] = (e_j eᵢ - eᵢ e_j) x₀`.  Only the `x₀` part of `z_j` survives, which
is why the commutator is antisymmetric in `i` and `j`. -/
theorem ckGeneratorCommutator_ckFueterVariable
    {n : ℕ} (i j : Fin n) :
    ckGeneratorCommutator i (ckFueterVariable j) =
      (ckGenerator j * ckGenerator i - ckGenerator i * ckGenerator j) *
        CKPolynomial.timeCoordinate := by
  rw [ckGeneratorCommutator, ckFueterVariable_eq_spatial_sub_time_generator]
  simp only [ckGenerator, CKPolynomial.spatialCoordinate,
    CKPolynomial.timeCoordinate, CKPolynomial.ofMvPolynomial, CKPolynomial.tmul,
    mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- The generator commutator on Fueter variables is antisymmetric.  This single
identity is the whole reason symmetrization restores monogenicity. -/
theorem ckGeneratorCommutator_ckFueterVariable_swap
    {n : ℕ} (i j : Fin n) :
    ckGeneratorCommutator i (ckFueterVariable j) =
      -ckGeneratorCommutator j (ckFueterVariable i) := by
  rw [ckGeneratorCommutator_ckFueterVariable,
    ckGeneratorCommutator_ckFueterVariable, ← ckNegMul]
  congr 1
  abel

/-- A Fueter variable commutes with its own Clifford generator. -/
@[simp]
theorem ckGeneratorCommutator_ckFueterVariable_self
    {n : ℕ} (i : Fin n) :
    ckGeneratorCommutator i (ckFueterVariable i) = 0 := by
  rw [ckGeneratorCommutator_ckFueterVariable, sub_self, zero_mul]

/-! ### Boundary evaluation is multiplicative -/

/-- Boundary evaluation is a ring homomorphism for the *ambient* products on
both sides.  (It is also multiplicative for the transported CK product, by
`ckBoundaryEval_ckProduct`; the two statements are different.) -/
theorem ckBoundaryEval_mul
    {n : ℕ} (F G : CKPolynomial n) :
    ckBoundaryEval (F * G) = ckBoundaryEval F * ckBoundaryEval G := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      induction G using TensorProduct.inductionOn with
      | tmul b q =>
          change ckBoundaryEval
              (CKPolynomial.tmul a p * CKPolynomial.tmul b q) =
            ckBoundaryEval (CKPolynomial.tmul a p) *
              ckBoundaryEval (CKPolynomial.tmul b q)
          rw [Algebra.TensorProduct.tmul_mul_tmul, ckBoundaryEval_tmul,
            ckBoundaryEval_tmul, ckBoundaryEval_tmul, ckBoundaryScalarEval_mul,
            CliffordPolynomial.tmul, CliffordPolynomial.tmul,
            Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-! ### The symmetrized product -/

/-- The ordered **ambient** product of degree-one Fueter variables along a word.
This is the classical product of Fueter variables, and it is *not* the
transported CK product `ckProduct`. -/
def ckFueterWordProduct {n : ℕ} (l : List (Fin n)) : CKPolynomial n :=
  (l.map ckFueterVariable).prod

@[simp]
theorem ckFueterWordProduct_nil {n : ℕ} :
    ckFueterWordProduct ([] : List (Fin n)) = 1 := by
  simp [ckFueterWordProduct]

@[simp]
theorem ckFueterWordProduct_cons
    {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    ckFueterWordProduct (i :: l) =
      ckFueterVariable i * ckFueterWordProduct l := by
  simp [ckFueterWordProduct]

theorem ckFueterWordProduct_append
    {n : ℕ} (l m : List (Fin n)) :
    ckFueterWordProduct (l ++ m) =
      ckFueterWordProduct l * ckFueterWordProduct m := by
  simp [ckFueterWordProduct]

theorem ckFueterWordProduct_concat
    {n : ℕ} (l : List (Fin n)) (i : Fin n) :
    ckFueterWordProduct (l ++ [i]) =
      ckFueterWordProduct l * ckFueterVariable i := by
  rw [ckFueterWordProduct_append]
  simp

/-- The **classical (symmetrized) Fueter product** of the degree-one Fueter
variables listed by a word: the arithmetic mean of the `l.length !` ordered
ambient products taken over all orderings of the word.  For a word with
repeated letters the repeated orderings are counted with their multiplicity,
because `List.permutations` has length `l.length !` regardless of
duplicates. -/
def ckFueterSymmetrized {n : ℕ} (l : List (Fin n)) : CKPolynomial n :=
  ((l.length).factorial : ℝ)⁻¹ • (l.permutations.map ckFueterWordProduct).sum

/-- The word attached to a spatial exponent vector: each coordinate `i` listed
`α i` times, in the order chosen by `Multiset.toList`. -/
def ckFueterExponentWord {n : ℕ} (α : Fin n →₀ ℕ) : List (Fin n) :=
  α.toMultiset.toList

/-- The **classical Fueter polynomial** `V_α` of a spatial exponent vector: the
symmetrized ambient product of `|α|` degree-one Fueter variables, each
coordinate `i` occurring `α i` times. -/
def ckFueterPolynomial {n : ℕ} (α : Fin n →₀ ℕ) : CKPolynomial n :=
  ckFueterSymmetrized (ckFueterExponentWord α)

/-! ### The boundary value of the symmetrized product -/

/-- The exponent vector of a word: each coordinate counted with its
multiplicity. -/
def ckWordExponent {n : ℕ} (l : List (Fin n)) : Fin n →₀ ℕ :=
  (l.map fun i => Finsupp.single i 1).sum

/-- Defining equation of `ckWordExponent` on the empty word; true by `rfl`. -/
@[simp]
theorem ckWordExponent_nil {n : ℕ} :
    ckWordExponent ([] : List (Fin n)) = 0 := rfl

/-- Defining equation of `ckWordExponent` on a cons; true by `rfl`.  The substantive fact
about exponents is `ckWordExponent_of_perm`. -/
@[simp]
theorem ckWordExponent_cons
    {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    ckWordExponent (i :: l) = Finsupp.single i 1 + ckWordExponent l := rfl

/-- The exponent vector only depends on the multiset of letters. -/
theorem ckWordExponent_of_perm
    {n : ℕ} {l m : List (Fin n)} (h : l.Perm m) :
    ckWordExponent l = ckWordExponent m :=
  (h.map _).sum_eq

theorem ckBoundaryEval_ckFueterWordProduct
    {n : ℕ} (l : List (Fin n)) :
    ckBoundaryEval (ckFueterWordProduct l) =
      CliffordPolynomial.tmul 1
        (MvPolynomial.monomial (ckWordExponent l) 1) := by
  induction l with
  | nil =>
      rw [ckFueterWordProduct_nil, ckBoundaryEval_one, ckWordExponent_nil]
      simp [CliffordPolynomial.tmul, Algebra.TensorProduct.one_def]
  | cons i l ih =>
      have hX : MvPolynomial.monomial (Finsupp.single i 1) (1 : ℝ) =
          MvPolynomial.X i := by
        rw [← MvPolynomial.X_pow_eq_monomial]
        simp
      rw [ckFueterWordProduct_cons, ckBoundaryEval_mul,
        ckBoundaryEval_ckFueterVariable, ih, ckWordExponent_cons,
        CliffordPolynomial.coordinate, CliffordPolynomial.ofMvPolynomial,
        CliffordPolynomial.tmul, CliffordPolynomial.tmul,
        CliffordPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        ← hX, MvPolynomial.monomial_mul_monomial, one_mul]

theorem ckBoundaryEval_ckFueterSymmetrized
    {n : ℕ} (l : List (Fin n)) :
    ckBoundaryEval (ckFueterSymmetrized l) =
      CliffordPolynomial.tmul 1
        (MvPolynomial.monomial (ckWordExponent l) 1) := by
  have hmap :
      (l.permutations.map ckFueterWordProduct).map ckBoundaryEval =
        List.replicate (l.length).factorial
          (CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n)
            (MvPolynomial.monomial (ckWordExponent l) 1)) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [List.length_permutations], ?_⟩
    intro b hb
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hb
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hF
    rw [ckBoundaryEval_ckFueterWordProduct,
      ckWordExponent_of_perm (List.mem_permutations.1 hm)]
  have hfac : (((l.length).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [ckFueterSymmetrized, ckBoundaryEval_real_smul, map_list_sum, hmap,
    List.sum_replicate, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hfac]

/-- **Reduction of the classical identification to monogenicity.**  The
symmetrized ambient product always has the right boundary value, so by CK
uniqueness it equals the library's Fueter monomial `CK(x^α)` as soon as it is
CK-monogenic.  All the mathematical content of the classical identification is
therefore the monogenicity hypothesis. -/
theorem ckFueterSymmetrized_eq_ckFueterMonomial_of_ckDirac_eq_zero
    {n : ℕ} (l : List (Fin n)) (h : ckDirac (ckFueterSymmetrized l) = 0) :
    ckFueterSymmetrized l = ckFueterMonomial 1 (ckWordExponent l) :=
  ckExtension_unique _ _ h (ckBoundaryEval_ckFueterSymmetrized l)

/-- The symmetrized product only depends on the multiset of letters. -/
theorem ckFueterSymmetrized_of_perm
    {n : ℕ} {l m : List (Fin n)} (h : l.Perm m) :
    ckFueterSymmetrized l = ckFueterSymmetrized m := by
  rw [ckFueterSymmetrized, ckFueterSymmetrized, h.length_eq]
  congr 1
  exact (h.permutations.map _).sum_eq

/-! ### A single repeated coordinate -/

/-- Powers of a single Fueter variable commute with the corresponding Clifford
generator, so all their generator commutators vanish. -/
@[simp]
theorem ckGeneratorCommutator_ckFueterVariable_pow
    {n : ℕ} (i : Fin n) (d : ℕ) :
    ckGeneratorCommutator i (ckFueterVariable i ^ d) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ, ckGeneratorCommutator_mul, ih,
        ckGeneratorCommutator_ckFueterVariable_self, zero_mul, mul_zero,
        add_zero]

/-- **Powers of a single Fueter variable are CK-monogenic for the ambient
product**, because the relevant generator commutator vanishes.

It is *not* the only case in which the ambient product stays inside the
monogenic subspace: `ckDirac_ckDirectionalFueterVariable_pow` below gives the
same for `(∑ᵢ tᵢ zᵢ)^d` in every real direction `t`, and multiplying any
monogenic by a constant is monogenic outright.  What fails in general — and what
symmetrization exists to repair — is the product of two *distinct* Fueter
variables; see `ckDirac_mul_ckFueterVariable`. -/
@[simp]
theorem ckDirac_ckFueterVariable_pow
    {n : ℕ} (i : Fin n) (d : ℕ) :
    ckDirac (ckFueterVariable i ^ d) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ, ckDirac_mul_ckFueterVariable, ih, zero_mul,
        ckGeneratorCommutator_ckFueterVariable_pow, add_zero]

@[simp]
theorem ckFueterWordProduct_replicate
    {n : ℕ} (i : Fin n) (d : ℕ) :
    ckFueterWordProduct (List.replicate d i) = ckFueterVariable i ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.replicate_succ, ckFueterWordProduct_cons, ih, ← pow_succ']

@[simp]
theorem ckWordExponent_replicate
    {n : ℕ} (i : Fin n) (d : ℕ) :
    ckWordExponent (List.replicate d i) = Finsupp.single i d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [List.replicate_succ, ckWordExponent_cons, ih, ← Finsupp.single_add,
        Nat.add_comm]

/-- Symmetrizing a word with a single repeated letter changes nothing: every
ordering is the same ordering. -/
theorem ckFueterSymmetrized_replicate
    {n : ℕ} (i : Fin n) (d : ℕ) :
    ckFueterSymmetrized (List.replicate d i) = ckFueterVariable i ^ d := by
  have hmap :
      (List.replicate d i).permutations.map ckFueterWordProduct =
        List.replicate ((List.replicate d i).length).factorial
          (ckFueterVariable i ^ d) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [List.length_permutations], ?_⟩
    intro b hb
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
    have hp := List.mem_permutations.1 hm
    have hm' : m = List.replicate d i := by
      rw [List.eq_replicate_iff]
      exact ⟨by rw [hp.length_eq, List.length_replicate],
        fun b hb => List.eq_of_mem_replicate (hp.mem_iff.1 hb)⟩
    rw [hm', ckFueterWordProduct_replicate]
  have hfac : ((((List.replicate d i).length).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [ckFueterSymmetrized, hmap, List.sum_replicate,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hfac]

/-- **Ladder rung 3: the classical Fueter polynomial of a single repeated
coordinate.**  `V_{d εᵢ} = zᵢ^d = CK(xᵢ^d)`, with `zᵢ^d` the honest ambient
power. -/
theorem ckFueterSymmetrized_replicate_eq_ckFueterMonomial
    {n : ℕ} (i : Fin n) (d : ℕ) :
    ckFueterSymmetrized (List.replicate d i) =
      ckFueterMonomial 1 (Finsupp.single i d) := by
  have h := ckFueterSymmetrized_eq_ckFueterMonomial_of_ckDirac_eq_zero
    (List.replicate d i)
    (by rw [ckFueterSymmetrized_replicate]; exact ckDirac_ckFueterVariable_pow i d)
  rwa [ckWordExponent_replicate] at h

/-- The same statement for the honest ambient power: `zᵢ^d = CK(xᵢ^d)`. -/
theorem ckFueterVariable_pow_eq_ckFueterMonomial
    {n : ℕ} (i : Fin n) (d : ℕ) :
    ckFueterVariable i ^ d = ckFueterMonomial 1 (Finsupp.single i d) := by
  rw [← ckFueterSymmetrized_replicate,
    ckFueterSymmetrized_replicate_eq_ckFueterMonomial]

/-! ### General symmetrization: recursive cancellation

The direct positional proof expands one commutator term for every pair of
positions and cancels it with the ordering obtained by transposing those two
positions. There is a cleaner recursive form of the same cancellation.

For a word with a distinguished head, partition all permutations by their
first letter. After applying the Dirac operator, the terms in which it hits the
tail vanish inductively. The remaining terms are generator commutators with a
fully symmetrized tail. The lemmas below package the repeated algebraic steps.
-/

/-- Commuting a constant Clifford generator through an ordered Fueter word
produces a head term plus the commutator of the tail. Iteration gives one term
for each letter. -/
theorem ckGeneratorCommutator_ckFueterWordProduct_cons
    {n : ℕ} (i j : Fin n) (l : List (Fin n)) :
    ckGeneratorCommutator i (ckFueterWordProduct (j :: l)) =
      ckGeneratorCommutator i (ckFueterVariable j) * ckFueterWordProduct l +
        ckFueterVariable j * ckGeneratorCommutator i (ckFueterWordProduct l) := by
  rw [ckFueterWordProduct_cons, ckGeneratorCommutator_mul]

/-- Appending a final Fueter variable gives the recursive Dirac expansion of an
ordered word. Iterating this identity yields the pair-of-positions formula
recorded in the module docstring. -/
theorem ckDirac_ckFueterWordProduct_concat
    {n : ℕ} (l : List (Fin n)) (i : Fin n) :
    ckDirac (ckFueterWordProduct (l ++ [i])) =
      ckDirac (ckFueterWordProduct l) * ckFueterVariable i +
        ckGeneratorCommutator i (ckFueterWordProduct l) := by
  rw [ckFueterWordProduct_concat, ckDirac_mul_ckFueterVariable]

/-- The unnormalised symmetrized sum. Keeping the factorial scalar out of the
combinatorial core makes the cancellation theorem independent of division. -/
def ckFueterSymmetrizedSum {n : ℕ} (l : List (Fin n)) : CKPolynomial n :=
  (l.permutations.map ckFueterWordProduct).sum

/-- The public symmetrized product is the factorial-normalized symmetrized
sum. -/
theorem ckFueterSymmetrized_eq_inv_smul_sum
    {n : ℕ} (l : List (Fin n)) :
    ckFueterSymmetrized l =
      ((l.length).factorial : ℝ)⁻¹ • ckFueterSymmetrizedSum l :=
  rfl

/-! ### Degree two -/

/-- The symmetrized product computed over `List.permutations'`, which unfolds
definitionally on explicit short words. -/
theorem ckFueterSymmetrized_eq_permutations'
    {n : ℕ} (l : List (Fin n)) :
    ckFueterSymmetrized l =
      ((l.length).factorial : ℝ)⁻¹ •
        (l.permutations'.map ckFueterWordProduct).sum := by
  rw [ckFueterSymmetrized]
  congr 1
  exact ((List.permutations_perm_permutations' l).map _).sum_eq

@[simp]
theorem ckDirac_zero {n : ℕ} : ckDirac (0 : CKPolynomial n) = 0 :=
  map_zero (ckDiracRealLinearMap (n := n))

/-- The CK Dirac image of an ordered ambient product of two Fueter variables is
exactly one generator commutator. -/
theorem ckDirac_ckFueterWordProduct_pair
    {n : ℕ} (a b : Fin n) :
    ckDirac (ckFueterWordProduct [a, b]) =
      ckGeneratorCommutator b (ckFueterVariable a) := by
  rw [ckFueterWordProduct_cons, ckFueterWordProduct_cons,
    ckFueterWordProduct_nil, mul_one, ckDirac_mul_ckFueterVariable,
    ckDirac_ckFueterVariable, zero_mul, zero_add]

/-- The degree-two symmetrized product, written out. -/
theorem ckFueterSymmetrized_pair
    {n : ℕ} (a b : Fin n) :
    ckFueterSymmetrized [a, b] =
      (2 : ℝ)⁻¹ • (ckFueterVariable a * ckFueterVariable b +
        ckFueterVariable b * ckFueterVariable a) := by
  rw [ckFueterSymmetrized_eq_permutations',
    show ([a, b] : List (Fin n)).permutations' = [[a, b], [b, a]] from rfl]
  norm_num [ckFueterWordProduct]

/-- **Symmetrization restores monogenicity in degree two.**  Each ordered
product contributes one generator commutator, and the two commutators are
negatives of each other. -/
theorem ckDirac_ckFueterSymmetrized_pair
    {n : ℕ} (a b : Fin n) :
    ckDirac (ckFueterSymmetrized [a, b]) = 0 := by
  rw [ckFueterSymmetrized_eq_permutations',
    show ([a, b] : List (Fin n)).permutations' = [[a, b], [b, a]] from rfl,
    ckDirac_real_smul]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ckDirac_add, ckDirac_ckFueterWordProduct_pair]
  rw [ckGeneratorCommutator_ckFueterVariable_swap a b]
  simp

/-- **Ladder rung 2: the classical Fueter polynomial of degree two.**
`½ (zᵢ z_j + z_j zᵢ) = CK(xᵢ x_j)`, with the ambient product throughout. -/
theorem ckFueterSymmetrized_pair_eq_ckFueterMonomial
    {n : ℕ} (a b : Fin n) :
    ckFueterSymmetrized [a, b] =
      ckFueterMonomial 1 (Finsupp.single a 1 + Finsupp.single b 1) := by
  have h := ckFueterSymmetrized_eq_ckFueterMonomial_of_ckDirac_eq_zero [a, b]
    (ckDirac_ckFueterSymmetrized_pair a b)
  rwa [show ckWordExponent [a, b] =
    Finsupp.single a 1 + Finsupp.single b 1 by simp] at h

/-! ### Degree three -/

theorem ckDirac_ckFueterVariable_mul
    {n : ℕ} (a b : Fin n) :
    ckDirac (ckFueterVariable a * ckFueterVariable b) =
      ckGeneratorCommutator b (ckFueterVariable a) := by
  rw [ckDirac_mul_ckFueterVariable, ckDirac_ckFueterVariable, zero_mul, zero_add]

theorem ckFueterWordProduct_triple
    {n : ℕ} (a b c : Fin n) :
    ckFueterWordProduct [a, b, c] =
      ckFueterVariable a * ckFueterVariable b * ckFueterVariable c := by
  simp [ckFueterWordProduct, mul_assoc]

/-- The CK Dirac image of an ordered ambient product of three Fueter variables:
one commutator term for each pair of positions with the later letter commuted
past the earlier one. -/
theorem ckDirac_ckFueterWordProduct_triple
    {n : ℕ} (a b c : Fin n) :
    ckDirac (ckFueterWordProduct [a, b, c]) =
      ckGeneratorCommutator b (ckFueterVariable a) * ckFueterVariable c +
        (ckGeneratorCommutator c (ckFueterVariable a) * ckFueterVariable b +
          ckFueterVariable a * ckGeneratorCommutator c (ckFueterVariable b)) := by
  rw [ckFueterWordProduct_triple, ckDirac_mul_ckFueterVariable,
    ckDirac_ckFueterVariable_mul, ckGeneratorCommutator_mul]

/-- **Symmetrization restores monogenicity in degree three.**  The eighteen
commutator terms produced by the six orderings cancel in nine antisymmetric
pairs. -/
theorem ckDirac_ckFueterSymmetrized_triple
    {n : ℕ} (a b c : Fin n) :
    ckDirac (ckFueterSymmetrized [a, b, c]) = 0 := by
  have hsum :
      ckDirac ((([a, b, c] : List (Fin n)).permutations'.map
        ckFueterWordProduct).sum) = 0 := by
    rw [show ([a, b, c] : List (Fin n)).permutations' =
      [[a, b, c], [b, a, c], [b, c, a], [a, c, b], [c, a, b], [c, b, a]] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, ckDirac_add, ckDirac_ckFueterWordProduct_triple]
    rw [ckGeneratorCommutator_ckFueterVariable_swap b a,
      ckGeneratorCommutator_ckFueterVariable_swap c a,
      ckGeneratorCommutator_ckFueterVariable_swap c b]
    simp only [ckNegMul, ckMulNeg]
    abel
  rw [ckFueterSymmetrized_eq_permutations', ckDirac_real_smul, hsum, smul_zero]

/-- **Ladder rung 3 (degree three): the classical Fueter polynomial of degree
three.** -/
theorem ckFueterSymmetrized_triple_eq_ckFueterMonomial
    {n : ℕ} (a b c : Fin n) :
    ckFueterSymmetrized [a, b, c] =
      ckFueterMonomial 1
        (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) := by
  have h := ckFueterSymmetrized_eq_ckFueterMonomial_of_ckDirac_eq_zero [a, b, c]
    (ckDirac_ckFueterSymmetrized_triple a b c)
  rwa [show ckWordExponent [a, b, c] =
    Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 by
      simp [add_assoc]] at h

/-! ### Directional Fueter variables

The generating function of the classical Fueter polynomials is
`z_t = ⟨t, x⟩ - x₀ e_t`, whose powers expand into the `V_α` with multinomial
coefficients.  Monogenicity of `z_t ^ d` holds for *every* direction `t` and
every `d`, by exactly the antisymmetry that makes the degree-two and
degree-three symmetrizations work.  This is proved here in full generality. -/

/-- The degree-one Fueter variable in a real direction `t`:
`z_t = ∑ tᵢ zᵢ = ⟨t, x⟩ - x₀ e_t`. -/
def ckDirectionalFueterVariable {n : ℕ} (t : Fin n → ℝ) : CKPolynomial n :=
  ∑ i, t i • ckFueterVariable i

/-- The Clifford generator in a real direction `t`, as a constant CK
polynomial. -/
def ckDirectionalGenerator {n : ℕ} (t : Fin n → ℝ) : CKPolynomial n :=
  ∑ i, t i • ckGenerator i

/-- The commutator with the directional Clifford generator. -/
def ckDirectionalCommutator
    {n : ℕ} (t : Fin n → ℝ) (F : CKPolynomial n) : CKPolynomial n :=
  ckDirectionalGenerator t * F - F * ckDirectionalGenerator t

theorem ckDirac_sum
    {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → CKPolynomial n) :
    ckDirac (∑ i ∈ s, f i) = ∑ i ∈ s, ckDirac (f i) :=
  map_sum (ckDiracRealLinearMap (n := n)) f s

theorem ckBoundaryEval_sum
    {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → CKPolynomial n) :
    ckBoundaryEval (∑ i ∈ s, f i) = ∑ i ∈ s, ckBoundaryEval (f i) :=
  map_sum (ckBoundaryEvalRealLinearMap (n := n)) f s

theorem ckGeneratorCommutator_real_smul
    {n : ℕ} (i : Fin n) (c : ℝ) (F : CKPolynomial n) :
    ckGeneratorCommutator i (c • F) = c • ckGeneratorCommutator i F := by
  rw [ckGeneratorCommutator, ckGeneratorCommutator, mul_smul_comm,
    smul_mul_assoc, smul_sub]

theorem ckGeneratorCommutator_sum
    {n : ℕ} {ι : Type*} (i : Fin n) (s : Finset ι) (f : ι → CKPolynomial n) :
    ckGeneratorCommutator i (∑ j ∈ s, f j) =
      ∑ j ∈ s, ckGeneratorCommutator i (f j) := by
  rw [ckGeneratorCommutator, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  rfl

theorem ckDirectionalCommutator_eq_sum
    {n : ℕ} (t : Fin n → ℝ) (F : CKPolynomial n) :
    ckDirectionalCommutator t F = ∑ i, t i • ckGeneratorCommutator i F := by
  rw [ckDirectionalCommutator, ckDirectionalGenerator, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ckGeneratorCommutator, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The directional commutator is a derivation for the ambient product. -/
theorem ckDirectionalCommutator_mul
    {n : ℕ} (t : Fin n → ℝ) (F G : CKPolynomial n) :
    ckDirectionalCommutator t (F * G) =
      ckDirectionalCommutator t F * G + F * ckDirectionalCommutator t G := by
  simp only [ckDirectionalCommutator, sub_mul, mul_sub, mul_assoc]
  abel

/-- **A directional Fueter variable commutes with its own directional Clifford
generator.**  This is the antisymmetry of `[eᵢ, z_j]` contracted twice against
the same vector `t`, and it is the general form of the cancellation that makes
symmetrization work. -/
theorem ckDirectionalCommutator_self
    {n : ℕ} (t : Fin n → ℝ) :
    ckDirectionalCommutator t (ckDirectionalFueterVariable t) = 0 := by
  set g : Fin n → Fin n → CKPolynomial n := fun i j =>
    (t i * t j) • ckGeneratorCommutator i (ckFueterVariable j) with hg
  have hexpand : ckDirectionalCommutator t (ckDirectionalFueterVariable t) =
      ∑ i, ∑ j, g i j := by
    rw [ckDirectionalCommutator_eq_sum, ckDirectionalFueterVariable]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ckGeneratorCommutator_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ckGeneratorCommutator_real_smul, smul_smul, hg]
  have hanti : ∀ i j : Fin n, g i j + g j i = 0 := by
    intro i j
    rw [hg]
    simp only
    rw [ckGeneratorCommutator_ckFueterVariable_swap j i, mul_comm (t j) (t i),
      smul_neg, add_neg_cancel]
  have hdouble : (∑ i, ∑ j, g i j) + (∑ i, ∑ j, g i j) = 0 := by
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => hanti i j
  have htwo : (2 : ℝ) • (∑ i, ∑ j, g i j) = 0 := by
    rw [two_smul]; exact hdouble
  rw [hexpand]
  rcases smul_eq_zero.1 htwo with h | h
  · exact absurd h (by norm_num)
  · exact h

theorem ckDirac_ckDirectionalFueterVariable
    {n : ℕ} (t : Fin n → ℝ) :
    ckDirac (ckDirectionalFueterVariable t) = 0 := by
  rw [ckDirectionalFueterVariable, ckDirac_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ckDirac_real_smul, ckDirac_ckFueterVariable, smul_zero]

/-- Right multiplication by a directional Fueter variable, in directional
form. -/
theorem ckDirac_mul_ckDirectionalFueterVariable
    {n : ℕ} (F : CKPolynomial n) (t : Fin n → ℝ) :
    ckDirac (F * ckDirectionalFueterVariable t) =
      ckDirac F * ckDirectionalFueterVariable t +
        ckDirectionalCommutator t F := by
  have hmul : F * ckDirectionalFueterVariable t =
      ∑ i, t i • (F * ckFueterVariable i) := by
    rw [ckDirectionalFueterVariable, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _)
  have hright : ckDirac F * ckDirectionalFueterVariable t =
      ∑ i, t i • (ckDirac F * ckFueterVariable i) := by
    rw [ckDirectionalFueterVariable, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _)
  rw [hmul, ckDirac_sum, hright, ckDirectionalCommutator_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ckDirac_real_smul, ckDirac_mul_ckFueterVariable, smul_add]

@[simp]
theorem ckDirectionalCommutator_one
    {n : ℕ} (t : Fin n → ℝ) :
    ckDirectionalCommutator t (1 : CKPolynomial n) = 0 := by
  simp [ckDirectionalCommutator]

@[simp]
theorem ckDirectionalCommutator_pow
    {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    ckDirectionalCommutator t (ckDirectionalFueterVariable t ^ d) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ, ckDirectionalCommutator_mul, ih,
        ckDirectionalCommutator_self, zero_mul, mul_zero, add_zero]

/-- **Every power of a directional Fueter variable is CK-monogenic.**  This is
the general statement behind `ckDirac_ckFueterVariable_pow`.

Classically this is *called* the generating identity for the Fueter
polynomials, because expanding `(∑ tᵢ zᵢ)^d` by the ambient product is expected
to produce the multinomial combination `∑_{|α| = d} (d!/α!) t^α V_α`.  **That
expansion is not formalized here, and no statement in this file links this
theorem to `ckFueterPolynomial`**; it is `ckDirectionalFueterVariable_pow_expansion`
in `CK/GeneratingFunction.lean`, derived from `V_α = CK(x^α)`.  Read on its own, this result says only that
each directional power is monogenic and equals `CK(⟨t,x⟩^d)`; it does not by
itself give `V_α = CK(x^α)` for any `α` of degree `≥ 4` on two or more
coordinates. -/
@[simp]
theorem ckDirac_ckDirectionalFueterVariable_pow
    {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    ckDirac (ckDirectionalFueterVariable t ^ d) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ, ckDirac_mul_ckDirectionalFueterVariable, ih, zero_mul,
        ckDirectionalCommutator_pow, add_zero]

theorem ckBoundaryEval_pow
    {n : ℕ} (F : CKPolynomial n) (d : ℕ) :
    ckBoundaryEval (F ^ d) = ckBoundaryEval F ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, ckBoundaryEval_mul, ih, pow_succ]

theorem ckBoundaryEval_ckDirectionalFueterVariable
    {n : ℕ} (t : Fin n → ℝ) :
    ckBoundaryEval (ckDirectionalFueterVariable t) =
      ∑ i, t i • CliffordPolynomial.coordinate i := by
  rw [ckDirectionalFueterVariable, ckBoundaryEval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ckBoundaryEval_real_smul, ckBoundaryEval_ckFueterVariable]

/-- **The classical generating identity, proved in full generality:**
`(⟨t, x⟩ - x₀ e_t)^d = CK(⟨t, x⟩^d)` for every real direction `t` and every
`d`, with the *ambient* power on the left. -/
theorem ckDirectionalFueterVariable_pow_eq_ckExtension
    {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    ckDirectionalFueterVariable t ^ d =
      ckExtension ((∑ i, t i • CliffordPolynomial.coordinate i) ^ d) := by
  refine ckExtension_unique _ _ (ckDirac_ckDirectionalFueterVariable_pow t d) ?_
  rw [ckBoundaryEval_pow, ckBoundaryEval_ckDirectionalFueterVariable]

/-! ### The Fueter polynomial of an exponent vector -/

private theorem multiset_sum_map_single_toMultiset
    {n : ℕ} (α : Fin n →₀ ℕ) :
    (α.toMultiset.map fun i => Finsupp.single i (1 : ℕ)).sum = α := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, hf, hg]
  | single i d =>
      rw [Finsupp.toMultiset_single, Multiset.nsmul_singleton,
        Multiset.map_replicate, Multiset.sum_replicate]
      simp

/-- The word attached to an exponent vector has that exponent vector. -/
@[simp]
theorem ckWordExponent_ckFueterExponentWord
    {n : ℕ} (α : Fin n →₀ ℕ) :
    ckWordExponent (ckFueterExponentWord α) = α := by
  have h : ((ckFueterExponentWord α).map fun i => Finsupp.single i (1 : ℕ)).sum
      = (α.toMultiset.map fun i => Finsupp.single i (1 : ℕ)).sum := by
    conv_rhs => rw [← Multiset.coe_toList α.toMultiset]
    rfl
  rw [ckWordExponent, h, multiset_sum_map_single_toMultiset]

/-- **Reduction of the classical identification to monogenicity**, phrased for
exponent vectors: `V_α = CK(x^α)` as soon as `V_α` is CK-monogenic. -/
theorem ckFueterPolynomial_eq_ckFueterMonomial_of_ckDirac_eq_zero
    {n : ℕ} (α : Fin n →₀ ℕ) (h : ckDirac (ckFueterPolynomial α) = 0) :
    ckFueterPolynomial α = ckFueterMonomial 1 α := by
  have hh := ckFueterSymmetrized_eq_ckFueterMonomial_of_ckDirac_eq_zero
    (ckFueterExponentWord α) h
  rwa [ckWordExponent_ckFueterExponentWord] at hh

theorem ckFueterExponentWord_single_perm
    {n : ℕ} (i : Fin n) (d : ℕ) :
    (ckFueterExponentWord (Finsupp.single i d)).Perm (List.replicate d i) := by
  rw [← Multiset.coe_eq_coe, ckFueterExponentWord, Multiset.coe_toList,
    Finsupp.toMultiset_single, Multiset.nsmul_singleton, Multiset.coe_replicate]

theorem ckFueterExponentWord_pair_perm
    {n : ℕ} (a b : Fin n) :
    (ckFueterExponentWord (Finsupp.single a 1 + Finsupp.single b 1)).Perm
      [a, b] := by
  rw [← Multiset.coe_eq_coe, ckFueterExponentWord, Multiset.coe_toList,
    Finsupp.toMultiset_add, Finsupp.toMultiset_single,
    Finsupp.toMultiset_single]
  simp
  rfl

theorem ckFueterExponentWord_triple_perm
    {n : ℕ} (a b c : Fin n) :
    (ckFueterExponentWord
      (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1)).Perm
      [a, b, c] := by
  rw [← Multiset.coe_eq_coe, ckFueterExponentWord, Multiset.coe_toList,
    Finsupp.toMultiset_add, Finsupp.toMultiset_add, Finsupp.toMultiset_single,
    Finsupp.toMultiset_single, Finsupp.toMultiset_single]
  simp
  rfl

/-- `V_{d εᵢ}` is the honest ambient power `zᵢ^d`. -/
theorem ckFueterPolynomial_single
    {n : ℕ} (i : Fin n) (d : ℕ) :
    ckFueterPolynomial (Finsupp.single i d) = ckFueterVariable i ^ d := by
  rw [ckFueterPolynomial,
    ckFueterSymmetrized_of_perm (ckFueterExponentWord_single_perm i d),
    ckFueterSymmetrized_replicate]

/-- **The classical identification for a single repeated coordinate:**
`V_{d εᵢ} = CK(xᵢ^d)`. -/
theorem ckFueterPolynomial_single_eq_ckFueterMonomial
    {n : ℕ} (i : Fin n) (d : ℕ) :
    ckFueterPolynomial (Finsupp.single i d) =
      ckFueterMonomial 1 (Finsupp.single i d) := by
  rw [ckFueterPolynomial_single, ckFueterVariable_pow_eq_ckFueterMonomial]

/-- **The classical identification in degree two:**
`V_{εᵢ + ε_j} = ½(zᵢ z_j + z_j zᵢ) = CK(xᵢ x_j)`. -/
theorem ckFueterPolynomial_pair_eq_ckFueterMonomial
    {n : ℕ} (a b : Fin n) :
    ckFueterPolynomial (Finsupp.single a 1 + Finsupp.single b 1) =
      ckFueterMonomial 1 (Finsupp.single a 1 + Finsupp.single b 1) := by
  rw [ckFueterPolynomial,
    ckFueterSymmetrized_of_perm (ckFueterExponentWord_pair_perm a b),
    ckFueterSymmetrized_pair_eq_ckFueterMonomial]

/-- **The classical identification in degree three.** -/
theorem ckFueterPolynomial_triple_eq_ckFueterMonomial
    {n : ℕ} (a b c : Fin n) :
    ckFueterPolynomial
        (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) =
      ckFueterMonomial 1
        (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) := by
  rw [ckFueterPolynomial,
    ckFueterSymmetrized_of_perm (ckFueterExponentWord_triple_perm a b c),
    ckFueterSymmetrized_triple_eq_ckFueterMonomial]

/-- The product over the word of `α` is `∏ᵢ sᵢ^{αᵢ}`. -/
theorem prod_map_ckFueterExponentWord {n : ℕ} (α : Fin n →₀ ℕ) (s : Fin n → ℝ) :
    ((ckFueterExponentWord α).map s).prod = α.prod fun i e => s i ^ e := by
  classical
  rw [ckFueterExponentWord, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

end CliffordAnalysis

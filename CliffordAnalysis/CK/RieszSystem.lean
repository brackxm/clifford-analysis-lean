/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.ConjugatePotential
public import CliffordAnalysis.Euclidean.MonomialProduct
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The Riesz system and harmonic potentials

A vector field `F = (F₀, F₁, …, Fₙ)` on `ℝ^{n+1}` solves the *Riesz system* [Del07, (1.2)],
[BDS02, (1)] if `div F = 0` and `curl F = 0` (`RieszSystem`).  Riesz observed that this is
monogenicity in disguise [Del07, (1.3)–(1.4)]; with the paravector `F₀ + e₀ ∑ⱼ ēⱼ Fⱼ` of the
source read in the CK coordinates (`e₀` as `1`, `R9`/`F10`), the statement is

`D(f₀ + ∑ⱼ eⱼ fⱼ) = 0  ⟺  (f₀, −f₁, …, −fₙ) solves the Riesz system`

(`ckDirac_ckParavectorField_eq_zero_iff`; the sign is [BDS02, p. 1557]'s `F* = (U, −V₁, …, −Vₘ)`).
[Del07, Lemma 2.1 and p. 1050] then says that `D̄` is an isomorphism from `H(ℝ^{m+1}; k+1)`, the
real solid harmonics of degree `k + 1`, onto `M⁺(ℝ^{m+1}; ℝ ⊕ e₀ℝ^{0,m}; k)`, the paravector-valued
homogeneous monogenic polynomials of degree `k`: `solidHarmonicEquivParavectorMonogenic`.

## The argument

* `D(f₀ + ∑ⱼ eⱼfⱼ) = ∂₀f₀ + ∑ⱼ eⱼ(∂ⱼf₀ + ∂₀fⱼ) + ∑ᵢⱼ eᵢeⱼ ∂ᵢfⱼ` (`ckDirac_ckParavectorField`).
  Its coordinates in the monomial basis `e_S` (`ckCoord`, through mathlib's
  `TensorProduct.equivFinsuppOfBasisLeft`) at `S = ∅`, `{k}`, `{a, b}` are `div`, the mixed
  `curl` components and the spatial `curl` components of `(f₀, −fⱼ)`
  (`ckCoord_empty_ckDirac_ckParavectorField` and its two siblings), since `eᵢ² = −1` and
  `eᵢeⱼ = ±e_{{i,j}}` for `i ≠ j` (`euclideanCliffordBasis_repr_generator_mul`).  That gives `⟹`.
  For `⟸`, a symmetric `M` has `∑ᵢⱼ eᵢeⱼ Mᵢⱼ = −∑ᵢ Mᵢᵢ` (`sum_sum_tmul_generator_mul_of_symm`).
* `D̄ H` is the paravector attached to `grad H` for real `H`
  (`ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField`), and it is monogenic iff `H` is harmonic,
  since `D D̄ = Δ`.
* Onto: a solution `F` of the Riesz system, homogeneous of degree `k`, is the gradient of its
  potential `(k + 1)⁻¹ ∑_v x_v F_v` [Del07, (2.2), p. 1051] by `curl F = 0` and Euler's identity
  (`ckGradient_rieszPotential`), and the potential is harmonic by `div F = 0`.  [Del07] proves
  Lemma 2.1 by induction on the dimension, through a primitive in `x₀` (its (2.3), the shape of
  `CK/ConjugatePotential.lean`'s potential); the formula (2.2), which the source states just
  before, is the shorter route and is the one taken.
* One to one: `D̄ H = 0` kills every first derivative of `H`, and a homogeneous polynomial of
  positive degree with zero gradient is zero, by Euler's identity
  (`eq_zero_of_ckConjugateDirac_eq_zero`).

## Scope

Polynomials.  The dimension count [Del07, (2.1)] and the bases of [Del07, Theorems 3.4–3.5] are
`CK/RieszBasis.lean` (`finrank_paravectorMonogenicSubmodule`, `rieszBasis`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### Clifford coordinates of CK polynomials -/

/-- The `e_S`-coordinate of a CK polynomial, a real polynomial in the CK variables. -/
def ckCoord (S : Finset (Fin n)) : CKPolynomial n →ₗ[ℝ] MvPolynomial (Option (Fin n)) ℝ :=
  Finsupp.lapply S ∘ₗ
    (TensorProduct.equivFinsuppOfBasisLeft (euclideanCliffordBasis n)).toLinearMap

theorem ckCoord_tmul (S : Finset (Fin n)) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckCoord S (CKPolynomial.tmul a p) = (euclideanCliffordBasis n).repr a S • p :=
  TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply _ _ _ _

/-- A CK polynomial all of whose Clifford coordinates vanish is zero. -/
theorem eq_zero_of_ckCoord_eq_zero {f : CKPolynomial n} (h : ∀ S, ckCoord S f = 0) : f = 0 := by
  apply (TensorProduct.equivFinsuppOfBasisLeft (euclideanCliffordBasis n)).injective
  rw [map_zero]
  refine Finsupp.ext fun S => ?_
  rw [Finsupp.zero_apply]
  exact h S

theorem euclideanCliffordBasis_repr_generator (j : Fin n) :
    (euclideanCliffordBasis n).repr (euclideanCliffordGenerator j) = Finsupp.single {j} 1 := by
  rw [euclideanCliffordGenerator, ← euclideanCliffordBasis_singleton, Module.Basis.repr_self]

/-- `eᵢ eⱼ = e_{{i,j}}` for `i < j`. -/
theorem euclideanCliffordGenerator_mul_of_lt {i j : Fin n} (h : i < j) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j =
      euclideanCliffordBasis n {i, j} := by
  rw [euclideanCliffordBasis_eq_monomial,
    euclideanCliffordMonomial_insert_of_lt (by simpa using h) (by simpa using h.ne),
    euclideanCliffordMonomial_singleton]
  rfl

/-- The coordinates of `eᵢ eⱼ`: `−1` if `i = j`, else `±e_{{i,j}}`. -/
theorem euclideanCliffordBasis_repr_generator_mul (i j : Fin n) :
    (euclideanCliffordBasis n).repr (euclideanCliffordGenerator i * euclideanCliffordGenerator j) =
      if i = j then -Finsupp.single ∅ 1
      else if i < j then Finsupp.single {i, j} 1 else -Finsupp.single {i, j} 1 := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h.ne, h, ↓reduceIte]
    rw [euclideanCliffordGenerator_mul_of_lt h, Module.Basis.repr_self]
  · simp only [↓reduceIte]
    rw [euclideanCliffordGenerator_sq, map_neg, euclideanCliffordBasis_repr_one_eq_single]
  · simp only [h.ne', not_lt.mpr h.le, ↓reduceIte]
    rw [eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute h.ne'),
      euclideanCliffordGenerator_mul_of_lt h, map_neg, Module.Basis.repr_self, Finset.pair_comm]

/-- Two ordered pairs with the same underlying set are equal. -/
theorem eq_and_eq_of_pair_eq_pair {i j a b : Fin n} (hij : i < j) (hab : a < b)
    (h : ({i, j} : Finset (Fin n)) = {a, b}) : i = a ∧ j = b := by
  have hi : i ∈ ({a, b} : Finset (Fin n)) := h ▸ by simp
  have hj : j ∈ ({a, b} : Finset (Fin n)) := h ▸ by simp
  have ha : a ∈ ({i, j} : Finset (Fin n)) := h.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj ha
  rw [Fin.lt_def] at hij hab
  rw [Fin.ext_iff, Fin.ext_iff] at *
  omega

theorem euclideanCliffordBasis_repr_generator_mul_empty (i j : Fin n) :
    (euclideanCliffordBasis n).repr (euclideanCliffordGenerator i * euclideanCliffordGenerator j) ∅ =
      if i = j then -1 else 0 := by
  rw [euclideanCliffordBasis_repr_generator_mul]
  split_ifs <;> simp

theorem euclideanCliffordBasis_repr_generator_mul_singleton (i j k : Fin n) :
    (euclideanCliffordBasis n).repr (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
      {k} = 0 := by
  rw [euclideanCliffordBasis_repr_generator_mul]
  have hne : i ≠ j → ({i, j} : Finset (Fin n)) ≠ {k} := fun h he => by
    have := congrArg Finset.card he
    rw [Finset.card_pair h, Finset.card_singleton] at this
    omega
  split_ifs with h1 h2
  · simp
  · simp [hne h1]
  · simp [hne h1]

theorem euclideanCliffordBasis_repr_generator_mul_pair (i j : Fin n) {a b : Fin n} (hab : a < b) :
    (euclideanCliffordBasis n).repr (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
      {a, b} =
      (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0) := by
  rw [euclideanCliffordBasis_repr_generator_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h.ne, h, ↓reduceIte]
    rw [Finsupp.single_apply]
    by_cases he : ({i, j} : Finset (Fin n)) = {a, b}
    · obtain ⟨rfl, rfl⟩ := eq_and_eq_of_pair_eq_pair h hab he
      simp [hab.ne, hab.ne']
    · simp only [he, ↓reduceIte]
      have h1 : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ => he (by rw [h1, h2])
      have h2 : ¬ (i = b ∧ j = a) := fun ⟨h1, h2⟩ => by subst h1 h2; exact absurd (h.trans hab) (lt_irrefl _)
      simp [h1, h2]
  · simp only [↓reduceIte]
    have h1 : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ => hab.ne (h1 ▸ h2)
    have h2 : ¬ (i = b ∧ i = a) := fun ⟨h1, h2⟩ => hab.ne (h2 ▸ h1)
    simp [h1, h2]
  · simp only [h.ne', not_lt.mpr h.le, ↓reduceIte]
    rw [Finsupp.neg_apply, Finsupp.single_apply, Finset.pair_comm]
    by_cases he : ({j, i} : Finset (Fin n)) = {a, b}
    · obtain ⟨rfl, rfl⟩ := eq_and_eq_of_pair_eq_pair h hab he
      simp [hab.ne, hab.ne']
    · simp only [he, ↓reduceIte]
      have h1 : ¬ (i = b ∧ j = a) := fun ⟨h1, h2⟩ => he (by rw [h1, h2])
      have h2 : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ => by subst h1 h2; exact absurd (h.trans hab) (lt_irrefl _)
      simp [h1, h2]

/-! ### Paravector-valued fields and the Riesz system -/

/-- The paravector-valued CK polynomial `f₀ + ∑ⱼ eⱼ fⱼ` with real components `f`. -/
def ckParavectorField (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) : CKPolynomial n :=
  CKPolynomial.ofMvPolynomial (f none) +
    ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j) (f (some j))

/-- The Riesz system [Del07, (1.2)], [BDS02, (1)] for a real vector field `F` on `ℝ^{n+1}`:
`div F = 0` and `curl F = 0`. -/
def RieszSystem (F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) : Prop :=
  ∑ v, pderiv v (F v) = 0 ∧ ∀ v w, pderiv w (F v) = pderiv v (F w)

/-- The vector field `(f₀, −f₁, …, −fₙ)` attached to the paravector `f₀ + ∑ⱼ eⱼ fⱼ`
[BDS02, p. 1557], [Del07, (1.4), p. 1049]. -/
def rieszField (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ :=
  fun v => Option.elim v (f none) fun j => -f (some j)

@[simp]
theorem rieszField_none (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    rieszField f none = f none := rfl

@[simp]
theorem rieszField_some (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ)
    (j : Fin n) : rieszField f (some j) = -f (some j) := rfl

/-- `D(f₀ + ∑ⱼ eⱼfⱼ) = ∂₀f₀ + ∑ⱼ eⱼ(∂ⱼf₀ + ∂₀fⱼ) + ∑ᵢⱼ eᵢeⱼ ∂ᵢfⱼ`. -/
theorem ckDirac_ckParavectorField (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    ckDirac (ckParavectorField f) =
      CKPolynomial.ofMvPolynomial (pderiv none (f none)) +
        ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j)
          (pderiv (some j) (f none) + pderiv none (f (some j))) +
        ∑ i, ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
          (pderiv (some i) (f (some j))) := by
  have hsp : ∀ j, ckSpatialDirac
      (CKPolynomial.tmul (euclideanCliffordGenerator j) (f (some j))) =
      ∑ i, CKPolynomial.tmul (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
        (pderiv (some i) (f (some j))) := fun j => by
    rw [ckSpatialDirac_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ckSpatialPartialDerivative_tmul, CKPolynomial.tmul, TensorProduct.smul_tmul',
      smul_eq_mul]
    rfl
  have hsum : ckSpatialDirac (∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j)
      (f (some j))) = ∑ j, ckSpatialDirac
        (CKPolynomial.tmul (euclideanCliffordGenerator j) (f (some j))) := by
    simp only [ckSpatialDirac_eq_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_comm
  rw [ckDirac, ckParavectorField, map_add, ckSpatialDirac_add, ckSpatialDirac_ofMvPolynomial,
    hsum, Finset.sum_congr rfl fun j _ => hsp j, map_sum]
  rw [Finset.sum_comm (f := fun i j => CKPolynomial.tmul
    (euclideanCliffordGenerator i * euclideanCliffordGenerator j) (pderiv (some i) (f (some j))))]
  simp only [ckTimeDerivative_tmul, CKPolynomial.ofMvPolynomial, TensorProduct.tmul_add,
    Finset.sum_add_distrib]
  abel

/-- `∑ᵢⱼ eᵢeⱼ ⊗ Mᵢⱼ = −∑ᵢ Mᵢᵢ` for a symmetric `M`: the frame contraction
`CliffordFrame.contract_symmetric` in the Clifford module `CKPolynomial n`. -/
theorem sum_sum_tmul_generator_mul_of_symm {M : Fin n → Fin n → MvPolynomial (Option (Fin n)) ℝ}
    (hM : ∀ i j, M i j = M j i) :
    ∑ i, ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
      (M i j) = -CKPolynomial.ofMvPolynomial (∑ i, M i i) := by
  have h := (standardCliffordFrame n).contract_symmetric
    (fun i j => CKPolynomial.ofMvPolynomial (M i j)) (fun i j => by rw [hM])
  simp only [CKPolynomial.ofMvPolynomial, CKPolynomial.tmul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, ← TensorProduct.tmul_sum] at h
  exact h

/-! ### Coordinates of `D(f₀ + ∑ⱼ eⱼfⱼ)` -/

section Coordinates

variable (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ)

theorem ckCoord_empty_ckDirac_ckParavectorField :
    ckCoord ∅ (ckDirac (ckParavectorField f)) =
      pderiv none (f none) - ∑ j, pderiv (some j) (f (some j)) := by
  simp only [ckDirac_ckParavectorField, map_add, map_sum, CKPolynomial.ofMvPolynomial,
    ckCoord_tmul, euclideanCliffordBasis_repr_one_eq_single, euclideanCliffordBasis_repr_generator,
    euclideanCliffordBasis_repr_generator_mul_empty, Finsupp.single_apply,
    Finset.singleton_ne_empty, ↓reduceIte, one_smul, zero_smul, Finset.sum_const_zero, add_zero,
    ite_smul, neg_smul, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem ckCoord_singleton_ckDirac_ckParavectorField (k : Fin n) :
    ckCoord {k} (ckDirac (ckParavectorField f)) =
      pderiv (some k) (f none) + pderiv none (f (some k)) := by
  simp only [ckDirac_ckParavectorField, map_add, map_sum, CKPolynomial.ofMvPolynomial,
    ckCoord_tmul, euclideanCliffordBasis_repr_one_eq_single, euclideanCliffordBasis_repr_generator,
    euclideanCliffordBasis_repr_generator_mul_singleton, Finsupp.single_apply,
    (Finset.singleton_ne_empty k).symm, Finset.singleton_inj, ↓reduceIte, ite_smul, one_smul,
    zero_smul, Finset.sum_const_zero, add_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ]

theorem ckCoord_pair_ckDirac_ckParavectorField {a b : Fin n} (hab : a < b) :
    ckCoord {a, b} (ckDirac (ckParavectorField f)) =
      pderiv (some a) (f (some b)) - pderiv (some b) (f (some a)) := by
  have hne : ∀ j : Fin n, ({j} : Finset (Fin n)) ≠ {a, b} := fun j he => by
    have := congrArg Finset.card he
    rw [Finset.card_pair hab.ne, Finset.card_singleton] at this
    omega
  simp only [ckDirac_ckParavectorField, map_add, map_sum, CKPolynomial.ofMvPolynomial,
    ckCoord_tmul, euclideanCliffordBasis_repr_one_eq_single, euclideanCliffordBasis_repr_generator,
    euclideanCliffordBasis_repr_generator_mul_pair _ _ hab, Finsupp.single_apply, hne,
    (Finset.insert_ne_empty a {b}).symm, ↓reduceIte, zero_smul, Finset.sum_const_zero,
    zero_add, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ]

end Coordinates

/-! ### [Del07, (1.4), p. 1049]: monogenic paravectors are solutions of the Riesz system -/

/-- **Riesz's observation** [Del07, (1.4), p. 1049], [BDS02, p. 1557]: the paravector-valued
`f₀ + ∑ⱼ eⱼ fⱼ` is monogenic exactly when `(f₀, −f₁, …, −fₙ)` solves the Riesz system. -/
theorem ckDirac_ckParavectorField_eq_zero_iff
    (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    ckDirac (ckParavectorField f) = 0 ↔ RieszSystem (rieszField f) := by
  constructor
  · intro hD
    have h0 := ckCoord_empty_ckDirac_ckParavectorField f
    have h1 := ckCoord_singleton_ckDirac_ckParavectorField f
    have h2 := fun a b (hab : a < b) => ckCoord_pair_ckDirac_ckParavectorField f hab
    simp only [hD, map_zero] at h0 h1 h2
    have hsym : ∀ i j : Fin n, pderiv (some i) (f (some j)) = pderiv (some j) (f (some i)) := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact sub_eq_zero.mp (h2 i j h).symm
      · rfl
      · exact (sub_eq_zero.mp (h2 j i h).symm).symm
    refine ⟨?_, ?_⟩
    · simp only [Fintype.sum_option, rieszField_none, rieszField_some, map_neg,
        Finset.sum_neg_distrib, ← sub_eq_add_neg]
      exact h0.symm
    · intro v w
      rcases v with _ | i <;> rcases w with _ | j
      · rfl
      · simp only [rieszField_none, rieszField_some, map_neg]
        exact eq_neg_of_add_eq_zero_left (h1 j).symm
      · simp only [rieszField_none, rieszField_some, map_neg]
        exact (eq_neg_of_add_eq_zero_left (h1 i).symm).symm
      · simp only [rieszField_some, map_neg, hsym j i]
  · rintro ⟨hdiv, hcurl⟩
    have hsym : ∀ i j : Fin n, pderiv (some i) (f (some j)) = pderiv (some j) (f (some i)) :=
      fun i j => by simpa using hcurl (some j) (some i)
    have hmix : ∀ j : Fin n, pderiv (some j) (f none) + pderiv none (f (some j)) = 0 :=
      fun j => by
        have := hcurl none (some j)
        simp only [rieszField_none, rieszField_some, map_neg] at this
        rw [this, neg_add_cancel]
    simp only [Fintype.sum_option, rieszField_none, rieszField_some, map_neg,
      Finset.sum_neg_distrib, ← sub_eq_add_neg] at hdiv
    rw [ckDirac_ckParavectorField, sum_sum_tmul_generator_mul_of_symm hsym]
    simp only [hmix, CKPolynomial.tmul, TensorProduct.tmul_zero, Finset.sum_const_zero, add_zero,
      CKPolynomial.ofMvPolynomial, ← sub_eq_add_neg, ← TensorProduct.tmul_sub, hdiv]

/-! ### [Del07, Lemma 2.1]: harmonic potentials -/

/-- The gradient `(∂₀H, ∂₁H, …, ∂ₙH)` of a real polynomial. -/
def ckGradient (H : MvPolynomial (Option (Fin n)) ℝ) :
    Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ :=
  fun v => pderiv v H

theorem rieszField_rieszField (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    rieszField (rieszField f) = f := by
  funext v
  rcases v with _ | j <;> simp

/-- **`D̄H` is the paravector attached to `grad H`** [Del07, (1.4) ff.]: `D̄ H = ∂₀H − ∑ⱼ eⱼ ∂ⱼH`. -/
theorem ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField (H : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugateDirac (CKPolynomial.ofMvPolynomial H) =
      ckParavectorField (rieszField (ckGradient H)) := by
  rw [ckConjugateDirac_ofMvPolynomial, ckParavectorField]
  simp only [rieszField_none, rieszField_some, ckGradient, CKPolynomial.tmul,
    TensorProduct.tmul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The gradient of a harmonic polynomial solves the Riesz system [BDS02, Remark 5 (1)]. -/
theorem rieszSystem_ckGradient {H : MvPolynomial (Option (Fin n)) ℝ}
    (hH : ∑ v, pderiv v (pderiv v H) = 0) : RieszSystem (ckGradient H) :=
  ⟨hH, fun v w => mvPolynomial_pderiv_comm w v H⟩

/-- The potential `(k + 1)⁻¹ ∑_v x_v F_v` of a field `F` [Del07, (2.2), p. 1051]. -/
def rieszPotential (k : ℕ) (F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    MvPolynomial (Option (Fin n)) ℝ :=
  ((k : ℝ) + 1)⁻¹ • ∑ v, X v * F v

/-- **A homogeneous solution of the Riesz system of degree `k` is the gradient of its potential
[Del07, (2.2), p. 1051]**, by Euler's identity. -/
theorem ckGradient_rieszPotential {k : ℕ} {F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ}
    (hF : RieszSystem F) (hk : ∀ v, (F v).IsHomogeneous k) :
    ckGradient (rieszPotential k F) = F := by
  funext w
  have hE := (hk w).sum_X_mul_pderiv
  have hsum : ∑ v, pderiv w (X v * F v) = F w + ∑ v, X v * pderiv v (F w) := by
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · simp [Pi.single_apply]
    · exact Finset.sum_congr rfl fun v _ => by rw [hF.2 v w]
  have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [ckGradient, rieszPotential, Derivation.map_smul, map_sum, hsum, hE,
    ← Nat.cast_smul_eq_nsmul ℝ, show F w + (k : ℝ) • F w = ((k : ℝ) + 1) • F w by
      rw [add_smul, one_smul, add_comm], inv_smul_smul₀ hpos]

theorem isHomogeneous_rieszPotential {k : ℕ} {F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ}
    (hk : ∀ v, (F v).IsHomogeneous k) : (rieszPotential k F).IsHomogeneous (k + 1) := by
  have hsum : (∑ v, X v * F v).IsHomogeneous (k + 1) :=
    IsHomogeneous.sum _ _ _ fun v _ => by simpa [add_comm] using (isHomogeneous_X ℝ v).mul (hk v)
  exact (mem_homogeneousSubmodule _ _).mp
    (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr hsum))

/-- **[Del07, Lemma 2.1], existence**: a homogeneous paravector-valued monogenic polynomial
`f₀ + ∑ⱼ eⱼ fⱼ` of degree `k` is `D̄ H` for a real harmonic `H`, homogeneous of degree `k + 1`,
namely `H = (k + 1)⁻¹ (x₀ f₀ − ∑ⱼ xⱼ fⱼ)` [Del07, (2.2), p. 1051]. -/
theorem exists_ckConjugateDirac_eq_ckParavectorField {k : ℕ}
    {f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ} (hk : ∀ v, (f v).IsHomogeneous k)
    (hD : ckDirac (ckParavectorField f) = 0) :
    ∃ H : MvPolynomial (Option (Fin n)) ℝ,
      H.IsHomogeneous (k + 1) ∧ ∑ v, pderiv v (pderiv v H) = 0 ∧
        ckConjugateDirac (CKPolynomial.ofMvPolynomial H) = ckParavectorField f := by
  have hR := (ckDirac_ckParavectorField_eq_zero_iff f).mp hD
  have hkR : ∀ v, (rieszField f v).IsHomogeneous k := by
    intro v
    rcases v with _ | j
    · exact hk none
    · exact (hk (some j)).neg
  have hG := ckGradient_rieszPotential hR hkR
  refine ⟨rieszPotential k (rieszField f), isHomogeneous_rieszPotential hkR, ?_, ?_⟩
  · have : ∀ v, pderiv v (rieszPotential k (rieszField f)) = rieszField f v :=
      fun v => congrFun hG v
    simp only [this]
    exact hR.1
  · rw [ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField, hG, rieszField_rieszField]

/-- The coordinates of a paravector field: `[f₀ + ∑ⱼ eⱼ fⱼ]_∅ = f₀`. -/
theorem ckCoord_empty_ckParavectorField (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    ckCoord ∅ (ckParavectorField f) = f none := by
  simp [ckParavectorField, CKPolynomial.ofMvPolynomial, ckCoord_tmul,
    euclideanCliffordBasis_repr_one_eq_single, euclideanCliffordBasis_repr_generator]

/-- The coordinates of a paravector field: `[f₀ + ∑ⱼ eⱼ fⱼ]_{{k}} = f_k`. -/
theorem ckCoord_singleton_ckParavectorField
    (f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) (k : Fin n) :
    ckCoord {k} (ckParavectorField f) = f (some k) := by
  simp [ckParavectorField, CKPolynomial.ofMvPolynomial, ckCoord_tmul,
    euclideanCliffordBasis_repr_one_eq_single, euclideanCliffordBasis_repr_generator, Finsupp.single_apply]

/-- **[Del07, Lemma 2.1], uniqueness**: a real polynomial, homogeneous of degree `k + 1`, with
`D̄ H = 0` is zero.  So `D̄` is injective on the solid harmonics of degree `k + 1`. -/
theorem eq_zero_of_ckConjugateDirac_eq_zero {k : ℕ} {H : MvPolynomial (Option (Fin n)) ℝ}
    (hH : H.IsHomogeneous (k + 1))
    (hD : ckConjugateDirac (CKPolynomial.ofMvPolynomial H) = 0) : H = 0 := by
  rw [ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField] at hD
  have hgrad : ∀ v, pderiv v H = 0 := by
    intro v
    rcases v with _ | j
    · simpa [ckCoord_empty_ckParavectorField, ckGradient] using congrArg (ckCoord ∅) hD
    · simpa [ckCoord_singleton_ckParavectorField, ckGradient] using congrArg (ckCoord {j}) hD
  have hE := hH.sum_X_mul_pderiv
  simp only [hgrad, mul_zero, Finset.sum_const_zero] at hE
  exact (smul_eq_zero.mp hE.symm).resolve_left (Nat.succ_ne_zero k)

/-! ### [Del07, p. 1050]: `D̄` as an isomorphism -/

/-- `f ↦ f₀ + ∑ⱼ eⱼ fⱼ`, bundled as a real-linear map. -/
def ckParavectorLinearMap (n : ℕ) :
    (Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) →ₗ[ℝ] CKPolynomial n where
  toFun := ckParavectorField
  map_add' f g := by
    simp only [ckParavectorField, Pi.add_apply, CKPolynomial.ofMvPolynomial, CKPolynomial.tmul,
      TensorProduct.tmul_add, Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    simp only [ckParavectorField, Pi.smul_apply, CKPolynomial.ofMvPolynomial, CKPolynomial.tmul,
      TensorProduct.tmul_smul, Finset.smul_sum, smul_add, RingHom.id_apply]

/-- `H ↦ D̄ H` on real polynomials, bundled as a real-linear map through `grad`. -/
def ckConjugateDiracScalarLinearMap (n : ℕ) :
    MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] CKPolynomial n :=
  ckParavectorLinearMap n ∘ₗ LinearMap.pi fun v =>
    Option.elim v (pderiv none).toLinearMap fun j => -(pderiv (some j)).toLinearMap

theorem ckConjugateDiracScalarLinearMap_apply (H : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugateDiracScalarLinearMap n H = ckConjugateDirac (CKPolynomial.ofMvPolynomial H) := by
  rw [ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField]
  change ckParavectorField _ = _
  congr 1
  funext v
  rcases v with _ | j <;> rfl

/-- The solid harmonics of degree `k` in the `n + 1` CK variables, `H(ℝ^{n+1}; k)`. -/
def solidHarmonicSubmodule (n k : ℕ) : Submodule ℝ (MvPolynomial (Option (Fin n)) ℝ) :=
  homogeneousSubmodule (Option (Fin n)) ℝ k ⊓
    LinearMap.ker (∑ v, (pderiv v).toLinearMap ∘ₗ (pderiv v).toLinearMap)

theorem mem_solidHarmonicSubmodule {k : ℕ} {H : MvPolynomial (Option (Fin n)) ℝ} :
    H ∈ solidHarmonicSubmodule n k ↔ H.IsHomogeneous k ∧ ∑ v, pderiv v (pderiv v H) = 0 := by
  simp [solidHarmonicSubmodule, LinearMap.sum_apply]

/-- The paravector-valued homogeneous monogenic polynomials of degree `k`,
`M⁺(ℝ^{n+1}; ℝ ⊕ e₀ℝ^{0,n}; k)` of [Del07, p. 1050]. -/
def paravectorMonogenicSubmodule (n k : ℕ) : Submodule ℝ (CKPolynomial n) :=
  (Submodule.pi Set.univ fun _ => homogeneousSubmodule (Option (Fin n)) ℝ k).map
      (ckParavectorLinearMap n) ⊓
    ckMonogenicSubmodule n

theorem mem_paravectorMonogenicSubmodule {k : ℕ} {F : CKPolynomial n} :
    F ∈ paravectorMonogenicSubmodule n k ↔
      (∃ f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ,
        (∀ v, (f v).IsHomogeneous k) ∧ ckParavectorField f = F) ∧ ckDirac F = 0 := by
  simp [paravectorMonogenicSubmodule, Submodule.mem_pi, ckParavectorLinearMap]

theorem ckConjugateDiracScalarLinearMap_mem {k : ℕ} {H : MvPolynomial (Option (Fin n)) ℝ}
    (hH : H ∈ solidHarmonicSubmodule n (k + 1)) :
    ckConjugateDiracScalarLinearMap n H ∈ paravectorMonogenicSubmodule n k := by
  obtain ⟨hhom, hΔ⟩ := mem_solidHarmonicSubmodule.mp hH
  rw [ckConjugateDiracScalarLinearMap_apply, mem_paravectorMonogenicSubmodule]
  refine ⟨⟨rieszField (ckGradient H), fun v => ?_,
    (ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField H).symm⟩, ?_⟩
  · have hd : ∀ w, (pderiv w H).IsHomogeneous k := fun w => by
      simpa using hhom.pderiv (i := w)
    rcases v with _ | j
    · exact hd none
    · exact (hd (some j)).neg
  · rw [ckDirac_ckConjugateDirac, ckLaplacian_ofMvPolynomial, hΔ]
    simp [CKPolynomial.ofMvPolynomial]

/-- `D̄` maps the solid harmonics of degree `k + 1` bijectively onto the paravector-valued
homogeneous monogenic polynomials of degree `k`: injective by
`eq_zero_of_ckConjugateDirac_eq_zero`, onto by `exists_ckConjugateDirac_eq_ckParavectorField`. -/
theorem bijective_ckConjugateDiracScalarLinearMap_restrict (k : ℕ) :
    Function.Bijective ((ckConjugateDiracScalarLinearMap n).restrict fun _ hH =>
      ckConjugateDiracScalarLinearMap_mem (k := k) hH) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · rintro ⟨H, hH⟩ h0
    have h0' := congrArg Subtype.val h0
    simp only [LinearMap.restrict_apply, ckConjugateDiracScalarLinearMap_apply,
      Submodule.coe_zero] at h0'
    exact Subtype.ext (eq_zero_of_ckConjugateDirac_eq_zero
      (mem_solidHarmonicSubmodule.mp hH).1 h0')
  · rintro ⟨F, hF⟩
    obtain ⟨⟨f, hf, rfl⟩, hD⟩ := mem_paravectorMonogenicSubmodule.mp hF
    obtain ⟨H, hhom, hΔ, hH⟩ := exists_ckConjugateDirac_eq_ckParavectorField hf hD
    exact ⟨⟨H, mem_solidHarmonicSubmodule.mpr ⟨hhom, hΔ⟩⟩, Subtype.ext
      (by simpa [ckConjugateDiracScalarLinearMap_apply] using hH)⟩

/-- **[Del07, p. 1050 and Lemma 2.1]: `D̄` is a linear isomorphism from the solid harmonics of
degree `k + 1` onto the paravector-valued homogeneous monogenic polynomials of degree `k`.** -/
def solidHarmonicEquivParavectorMonogenic (n k : ℕ) :
    solidHarmonicSubmodule n (k + 1) ≃ₗ[ℝ] paravectorMonogenicSubmodule n k :=
  LinearEquiv.ofBijective _ (bijective_ckConjugateDiracScalarLinearMap_restrict k)

theorem solidHarmonicEquivParavectorMonogenic_apply (k : ℕ)
    (H : solidHarmonicSubmodule n (k + 1)) :
    (solidHarmonicEquivParavectorMonogenic n k H : CKPolynomial n) =
      ckConjugateDirac (CKPolynomial.ofMvPolynomial H) := by
  rw [solidHarmonicEquivParavectorMonogenic, LinearEquiv.ofBijective_apply,
    LinearMap.restrict_apply]
  exact ckConjugateDiracScalarLinearMap_apply _

/-- **[Del07, Lemma 2.1], p. 1052**: every paravector-valued homogeneous monogenic polynomial `F` of
degree `k` is `D̄ H` for a unique solid harmonic `H` of degree `k + 1`. -/
theorem existsUnique_ckConjugateDirac_eq {k : ℕ} {F : CKPolynomial n}
    (hF : F ∈ paravectorMonogenicSubmodule n k) :
    ∃! H, H ∈ solidHarmonicSubmodule n (k + 1) ∧
      ckConjugateDirac (CKPolynomial.ofMvPolynomial H) = F := by
  refine ⟨((solidHarmonicEquivParavectorMonogenic n k).symm ⟨F, hF⟩ :
    MvPolynomial (Option (Fin n)) ℝ), ⟨Submodule.coe_mem _, ?_⟩, ?_⟩
  · rw [← solidHarmonicEquivParavectorMonogenic_apply, LinearEquiv.apply_symm_apply]
  · rintro H ⟨hH, hD⟩
    refine congrArg Subtype.val ((solidHarmonicEquivParavectorMonogenic n k).injective
      (a₁ := ⟨H, hH⟩) (Subtype.ext ?_))
    rw [LinearEquiv.apply_symm_apply, solidHarmonicEquivParavectorMonogenic_apply]
    exact hD

end CliffordAnalysis

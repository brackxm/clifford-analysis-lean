/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.FischerScalarPart
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# `Cl_{0,n}` as an `H*`-algebra

[BDS82, 1.11–1.15, pp. 8–12]: with the inner product `(a, b)₀ = 2ⁿ [a b̄]₀ = 2ⁿ ∑_A a_A b_A`
(`cliffordInnerZero`), the Clifford algebra is a finite-dimensional real `H*`-algebra,

`(a b, c)₀ = (b, ā c)₀ = (a, c b̄)₀`
(`cliffordInnerZero_mul_left`, `cliffordInnerZero_mul_right`),

and a Banach algebra for its norm, `|a b|₀ ≤ |a|₀ |b|₀` (`cliffordInnerZero_mul_self_le`, squared).
The trace `τ(a) = 2ⁿ [a]₀` (`cliffordTrace`) satisfies `τ(a b) = τ(b a)`, is non-singular, and
represents every real-linear functional: `T = τ(a ·)` for exactly one `a`
(`existsUnique_cliffordTrace`).  The left regular representation `θ`, mathlib's
`Algebra.leftMulMatrix` in the monomial basis, is faithful with `θ(ā) = θ(a)ᵀ`
(`leftMulMatrix_cliffordConj`).

The library's own norms on `Cl_{0,n}` omit the factor `2ⁿ`; it is kept here, as in the source.

## The argument

Everything reduces to three facts about the scalar part: it is a trace, `[a b]₀ = [b a]₀`
(`cliffordScalarCoord_mul_comm`); it is conjugation-invariant,
`[ā]₀ = [a]₀` (`cliffordScalarCoord_cliffordConj`); and it reads off coordinates,
`a_A = [ē_A a]₀` (`euclideanCliffordBasis_repr_eq_cliffordScalarCoord`); the first and the
last are in `Polynomial/FischerScalarPart.lean`.  Non-singularity is
`τ(a ā) = 2ⁿ ∑ a_A²`; representation is injectivity plus `dim A = dim A*`.  The norm inequality is
Cauchy–Schwarz on each coefficient `(a b)_S = ∑_T ±a_T b_{T ∆ S}`
(`euclideanCliffordBasis_repr_mul`).

## Paravectors and `p`-vectors

On the paravectors `a₀ + a` [BDS82, 1.11, p. 9]: `λ⃗ λ⃗̄ = λ⃗̄ λ⃗ = ∑ λᵢ²`
(`cliffordParavector_mul_cliffordConj`), the norm is multiplicative up to `2^{n/2}`
(`cliffordInnerZero_cliffordParavector_mul`) and `λ⃗⁻¹ = λ⃗̄ / ∑ λᵢ²`
(`cliffordParavector_mul_inv`).
A `p`-vector has `v̄ = (−1)^{p(p+1)/2} v` (`cliffordConj_eq_smul_of_grade`), so its matrix
`θ(v)` is symmetric for `p ≡ 0, 3` and skew-symmetric for `p ≡ 1, 2 (mod 4)` [BDS82, 1.15, p. 12]
(`leftMulMatrix_transpose_of_grade`, `neg_one_pow_triangle`). The main involution and the
reversion act on a `p`-vector by `(−1)^p` and `(−1)^{p(p−1)/2}` [BDS82, 1.8–1.9, pp. 6–7]
(`involute_eq_smul_of_grade`, `reverse_eq_smul_of_grade`).
-/

@[expose] public section

open Finset

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- The scalar part of the conjugate is the scalar part: `[ā]₀ = [a]₀`. -/
theorem cliffordScalarCoord_cliffordConj (a : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (cliffordConj a) = cliffordScalarCoord n a := by
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr a]
  conv_rhs => rw [← (euclideanCliffordBasis n).sum_repr a]
  simp only [map_sum, map_smul, euclideanCliffordBasis_eq_monomial,
    cliffordConj_euclideanCliffordMonomial]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s = ∅
  · subst hs
    simp
  · have h0 : cliffordScalarCoord n (euclideanCliffordMonomial n s) = 0 := by
      rw [← euclideanCliffordBasis_eq_monomial, cliffordScalarCoord, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hs)]
    rw [h0, smul_zero, smul_zero]

/-! ### The inner product `(a, b)₀ = 2ⁿ [a b̄]₀` [BDS82, 1.11] -/

/-- The inner product of [BDS82, 1.11, p. 8], `(a, b)₀ = 2ⁿ [a b̄]₀ = 2ⁿ ∑_A a_A b_A`. -/
def cliffordInnerZero (n : ℕ) (a b : EuclideanCliffordAlgebra n) : ℝ :=
  2 ^ n * cliffordScalarCoord n (a * cliffordConj b)

/-- `(a, b)₀ = (b, a)₀` [BDS82, 1.11, p. 8]. -/
theorem cliffordInnerZero_comm (a b : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n a b = cliffordInnerZero n b a := by
  rw [cliffordInnerZero, cliffordInnerZero, ← cliffordScalarCoord_cliffordConj (a * _),
    cliffordConj_mul, cliffordConj_cliffordConj]

/-- `(ā, b̄)₀ = (a, b)₀` [BDS82, 1.11, p. 8]. -/
theorem cliffordInnerZero_cliffordConj (a b : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (cliffordConj a) (cliffordConj b) = cliffordInnerZero n a b := by
  rw [cliffordInnerZero, cliffordInnerZero, cliffordConj_cliffordConj, cliffordScalarCoord_mul_comm,
    ← cliffordScalarCoord_cliffordConj (a * _), cliffordConj_mul, cliffordConj_cliffordConj]

/-- `(a, a)₀ = 2ⁿ ∑_A a_A²` [BDS82, 1.11, p. 9]. -/
theorem cliffordInnerZero_self (a : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n a a = 2 ^ n * ∑ s, ((euclideanCliffordBasis n).repr a s) ^ 2 := by
  rw [cliffordInnerZero, cliffordScalarCoord_mul_comm, cliffordScalarCoord_cliffordConj_mul_self]

/-- `(a, a)₀ ≥ 0`. -/
theorem cliffordInnerZero_self_nonneg (a : EuclideanCliffordAlgebra n) :
    0 ≤ cliffordInnerZero n a a := by
  rw [cliffordInnerZero_self]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- **[BDS82, 1.13, Proposition, pp. 10–11]: `Cl_{0,n}` is an `H*`-algebra**, the conjugation
being adjoint to left and to right multiplication: `(a b, c)₀ = (b, ā c)₀ = (a, c b̄)₀`. -/
theorem cliffordInnerZero_mul_left (a b c : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (a * b) c = cliffordInnerZero n b (cliffordConj a * c) := by
  rw [cliffordInnerZero, cliffordInnerZero, cliffordConj_mul, cliffordConj_cliffordConj,
    ← mul_assoc, cliffordScalarCoord_mul_comm (b * _), mul_assoc]

theorem cliffordInnerZero_mul_right (a b c : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (a * b) c = cliffordInnerZero n a (c * cliffordConj b) := by
  rw [cliffordInnerZero, cliffordInnerZero, cliffordConj_mul, cliffordConj_cliffordConj,
    mul_assoc]

/-! ### The trace [BDS82, 1.12, 1.14] -/

/-- The trace `τ(a) = 2ⁿ [a]₀` of [BDS82, 1.14, p. 11]. -/
def cliffordTrace (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] ℝ :=
  (2 : ℝ) ^ n • cliffordScalarCoord n

theorem cliffordTrace_apply (a : EuclideanCliffordAlgebra n) :
    cliffordTrace n a = 2 ^ n * cliffordScalarCoord n a := rfl

/-- `τ(a b) = τ(b a)` [BDS82, 1.14, p. 11]. -/
theorem cliffordTrace_mul_comm (a b : EuclideanCliffordAlgebra n) :
    cliffordTrace n (a * b) = cliffordTrace n (b * a) := by
  rw [cliffordTrace_apply, cliffordTrace_apply, cliffordScalarCoord_mul_comm]

/-- `τ(a b) = (b, ā)₀` [BDS82, 1.12, 1.14, p. 11]. -/
theorem cliffordTrace_mul_eq_cliffordInnerZero (a b : EuclideanCliffordAlgebra n) :
    cliffordTrace n (a * b) = cliffordInnerZero n b (cliffordConj a) := by
  rw [cliffordTrace_apply, cliffordInnerZero, cliffordConj_cliffordConj,
    cliffordScalarCoord_mul_comm]

/-- `τ(e_A b) = 2ⁿ (-1)^{|A|(|A|+1)/2} b_A` [BDS82, 1.14, p. 11]. -/
theorem cliffordTrace_euclideanCliffordMonomial_mul (s : Finset (Fin n))
    (b : EuclideanCliffordAlgebra n) :
    cliffordTrace n (euclideanCliffordMonomial n s * b) =
      2 ^ n * ((-1 : ℝ) ^ (s.card * (s.card + 1) / 2) * (euclideanCliffordBasis n).repr b s) := by
  have hs : euclideanCliffordMonomial n s =
      ((-1 : ℝ) ^ (s.card * (s.card + 1) / 2)) • cliffordConj (euclideanCliffordMonomial n s) := by
    rw [cliffordConj_euclideanCliffordMonomial, euclideanCliffordMonomial_sq_sign, smul_smul,
      ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_smul]
  rw [cliffordTrace_apply, hs, smul_mul_assoc, map_smul, smul_eq_mul,
    ← euclideanCliffordBasis_repr_eq_cliffordScalarCoord]

/-- **The trace is non-singular** [BDS82, 1.12, p. 10]: `τ(a b) = 0` for every `b` forces
`a = 0`. -/
theorem eq_zero_of_forall_cliffordTrace_mul_eq_zero {a : EuclideanCliffordAlgebra n}
    (h : ∀ b, cliffordTrace n (a * b) = 0) : a = 0 := by
  have h1 := h (cliffordConj a)
  rw [cliffordTrace_mul_comm, cliffordTrace_apply] at h1
  have h2 : cliffordScalarCoord n (cliffordConj a * a) = 0 :=
    (mul_eq_zero.mp h1).resolve_left (pow_ne_zero n two_ne_zero)
  exact (cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff a).mp h2

/-- `a ↦ τ(a ·)`, the real-linear map from `Cl_{0,n}` to its dual. -/
def cliffordTraceDual (n : ℕ) :
    EuclideanCliffordAlgebra n →ₗ[ℝ] Module.Dual ℝ (EuclideanCliffordAlgebra n) :=
  (LinearMap.mul ℝ (EuclideanCliffordAlgebra n)).compr₂ (cliffordTrace n)

theorem cliffordTraceDual_apply (a b : EuclideanCliffordAlgebra n) :
    cliffordTraceDual n a b = cliffordTrace n (a * b) := rfl

/-- **The trace represents the real-linear functionals** [BDS82, 1.12, p. 10; 1.14, p. 11]: every
real-linear `T` on `Cl_{0,n}` is `τ(a ·)` for exactly one `a`. -/
theorem existsUnique_cliffordTrace (T : Module.Dual ℝ (EuclideanCliffordAlgebra n)) :
    ∃! a : EuclideanCliffordAlgebra n, ∀ b, T b = cliffordTrace n (a * b) := by
  have hinj : Function.Injective (cliffordTraceDual n) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    exact eq_zero_of_forall_cliffordTrace_mul_eq_zero fun b => by
      rw [← cliffordTraceDual_apply, ha, LinearMap.zero_apply]
  have hsurj : Function.Surjective (cliffordTraceDual n) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hinj
  obtain ⟨a, ha⟩ := hsurj T
  refine ⟨a, fun b => by rw [← ha, cliffordTraceDual_apply], fun a' ha' => hinj ?_⟩
  rw [ha]
  ext b
  rw [cliffordTraceDual_apply, ha' b]

/-! ### The left regular representation [BDS82, 1.15] -/

/-- **The left regular representation is faithful** [BDS82, 1.15, p. 12]: `θ(a)`, the matrix of
`b ↦ a b` in the monomial basis, determines `a`. -/
theorem leftMulMatrix_euclideanCliffordBasis_injective :
    Function.Injective (Algebra.leftMulMatrix (euclideanCliffordBasis n)) :=
  Algebra.leftMulMatrix_injective _

/-- **`θ(ā) = θ(a)ᵀ`** [BDS82, 1.15, p. 12]: the conjugation is the transpose. -/
theorem leftMulMatrix_cliffordConj (a : EuclideanCliffordAlgebra n) :
    Algebra.leftMulMatrix (euclideanCliffordBasis n) (cliffordConj a) =
      (Algebra.leftMulMatrix (euclideanCliffordBasis n) a).transpose := by
  ext s t
  rw [Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    euclideanCliffordBasis_repr_eq_cliffordScalarCoord,
    euclideanCliffordBasis_repr_eq_cliffordScalarCoord, euclideanCliffordBasis_eq_monomial,
    euclideanCliffordBasis_eq_monomial, ← cliffordScalarCoord_cliffordConj (cliffordConj _ * _),
    cliffordConj_mul, cliffordConj_mul, cliffordConj_cliffordConj, cliffordConj_cliffordConj,
    mul_assoc]

/-! ### The norm inequality [BDS82, 1.11] -/

/-- The coefficients of a product: `(a b)_S = ∑_T ε(T, T ∆ S) a_T b_{T ∆ S}`. -/
theorem euclideanCliffordBasis_repr_mul (a b : EuclideanCliffordAlgebra n) (s : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr (a * b) s =
      ∑ t, euclideanMonomialSign t (symmDiff t s) *
        ((euclideanCliffordBasis n).repr a t *
          (euclideanCliffordBasis n).repr b (symmDiff t s)) := by
  classical
  have hpair : ∀ t u, (euclideanCliffordBasis n).repr
      (euclideanCliffordBasis n t * euclideanCliffordBasis n u) s =
        if symmDiff t u = s then euclideanMonomialSign t u else 0 := by
    intro t u
    rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordBasis_eq_monomial,
      euclideanCliffordMonomial_mul, ← euclideanCliffordBasis_eq_monomial, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr a, ← (euclideanCliffordBasis n).sum_repr b]
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, hpair, mul_ite, mul_zero]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (symmDiff t s)]
  · simp only [symmDiff_symmDiff_cancel_left, ite_true]
    ring
  · intro u _ hu
    have h : symmDiff t u ≠ s := fun h => hu (by rw [← h, symmDiff_symmDiff_cancel_left])
    simp only [h, ite_false]
  · exact fun h => absurd (mem_univ _) h

/-- **`|a b|₀ ≤ |a|₀ |b|₀`** [BDS82, 1.11, p. 9], squared: `(a b, a b)₀ ≤ (a, a)₀ (b, b)₀`, that is
`∑_S (a b)_S² ≤ 2ⁿ ∑_S a_S² ∑_S b_S²`. -/
theorem cliffordInnerZero_mul_self_le (a b : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (a * b) (a * b) ≤ cliffordInnerZero n a a * cliffordInnerZero n b b := by
  classical
  rw [cliffordInnerZero_self, cliffordInnerZero_self, cliffordInnerZero_self]
  set A := ∑ s, ((euclideanCliffordBasis n).repr a s) ^ 2
  set B := ∑ s, ((euclideanCliffordBasis n).repr b s) ^ 2
  have hterm : ∀ s, ((euclideanCliffordBasis n).repr (a * b) s) ^ 2 ≤ A * B := by
    intro s
    rw [euclideanCliffordBasis_repr_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun t => (euclideanCliffordBasis n).repr a t)
      (fun t => euclideanMonomialSign t (symmDiff t s) *
        (euclideanCliffordBasis n).repr b (symmDiff t s))
    have hB : ∑ t, (euclideanMonomialSign t (symmDiff t s) *
        (euclideanCliffordBasis n).repr b (symmDiff t s)) ^ 2 = B := by
      have hsign : ∀ t, euclideanMonomialSign t (symmDiff t s) ^ 2 = 1 := fun t => by
        rw [sq, euclideanMonomialSign_mul_self]
      simp only [mul_pow, hsign, one_mul]
      exact Fintype.sum_equiv (Function.Involutive.toPerm (fun t => symmDiff t s)
        fun t => symmDiff_symmDiff_cancel_right s t) _ _ fun t => rfl
    rw [hB] at hcs
    calc (∑ t, euclideanMonomialSign t (symmDiff t s) *
            ((euclideanCliffordBasis n).repr a t *
              (euclideanCliffordBasis n).repr b (symmDiff t s))) ^ 2
        = (∑ t, (euclideanCliffordBasis n).repr a t * (euclideanMonomialSign t (symmDiff t s) *
            (euclideanCliffordBasis n).repr b (symmDiff t s))) ^ 2 := by
          congr 1
          exact sum_congr rfl fun t _ => by ring
      _ ≤ A * B := hcs
  have hsum : ∑ s, ((euclideanCliffordBasis n).repr (a * b) s) ^ 2 ≤ 2 ^ n * (A * B) := by
    calc ∑ s, ((euclideanCliffordBasis n).repr (a * b) s) ^ 2 ≤ ∑ _s : Finset (Fin n), A * B :=
          sum_le_sum fun s _ => hterm s
      _ = 2 ^ n * (A * B) := by
          rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
  nlinarith [hsum, h2]

/-! ### Paravectors [BDS82, 1.11, p. 9] -/

/-- The paravector `a₀ + a`, `a ∈ ℝⁿ`: the source's special Clifford numbers `λ⃗ ∈ A₀ ⊕ A₁`. -/
abbrev cliffordParavector (n : ℕ) (a₀ : ℝ) (v : Fin n → ℝ) : EuclideanCliffordAlgebra n :=
  algebraMap ℝ _ a₀ + CliffordAlgebra.ι (euclideanQuadraticForm n) v

/-- `v² = −|v|²` for a vector. -/
theorem ι_mul_ι_self_eq (v : Fin n → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) v *
        CliffordAlgebra.ι (euclideanQuadraticForm n) v =
      algebraMap ℝ _ (-(∑ i, v i ^ 2)) := by
  rw [CliffordAlgebra.ι_sq_scalar]
  congr 1
  simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, sq]

/-- The conjugate of a paravector: `(a₀ + a)‾ = a₀ − a`. -/
theorem cliffordConj_cliffordParavector (a₀ : ℝ) (v : Fin n → ℝ) :
    cliffordConj (cliffordParavector n a₀ v) =
      algebraMap ℝ _ a₀ - CliffordAlgebra.ι (euclideanQuadraticForm n) v := by
  rw [cliffordParavector, map_add, cliffordConj_ι, Algebra.algebraMap_eq_smul_one, map_smul,
    cliffordConj_one, sub_eq_add_neg]

/-- **`λ⃗ λ⃗̄ = λ⃗̄ λ⃗ = ∑ λᵢ²`** [BDS82, 1.11, p. 9]. -/
theorem cliffordParavector_mul_cliffordConj (a₀ : ℝ) (v : Fin n → ℝ) :
    cliffordParavector n a₀ v * cliffordConj (cliffordParavector n a₀ v) =
      algebraMap ℝ _ (a₀ ^ 2 + ∑ i, v i ^ 2) := by
  have hc := Algebra.commutes a₀ (CliffordAlgebra.ι (euclideanQuadraticForm n) v)
  rw [cliffordConj_cliffordParavector, cliffordParavector]
  calc (algebraMap ℝ _ a₀ + CliffordAlgebra.ι (euclideanQuadraticForm n) v) *
        (algebraMap ℝ _ a₀ - CliffordAlgebra.ι (euclideanQuadraticForm n) v)
      = algebraMap ℝ _ a₀ * algebraMap ℝ _ a₀ -
          CliffordAlgebra.ι (euclideanQuadraticForm n) v *
            CliffordAlgebra.ι (euclideanQuadraticForm n) v +
          (CliffordAlgebra.ι (euclideanQuadraticForm n) v * algebraMap ℝ _ a₀ -
            algebraMap ℝ _ a₀ * CliffordAlgebra.ι (euclideanQuadraticForm n) v) := by noncomm_ring
    _ = algebraMap ℝ _ (a₀ ^ 2 + ∑ i, v i ^ 2) := by
        rw [← hc, sub_self, add_zero, ι_mul_ι_self_eq, ← map_mul, ← map_sub]
        congr 1
        ring

theorem cliffordConj_mul_cliffordParavector (a₀ : ℝ) (v : Fin n → ℝ) :
    cliffordConj (cliffordParavector n a₀ v) * cliffordParavector n a₀ v =
      algebraMap ℝ _ (a₀ ^ 2 + ∑ i, v i ^ 2) := by
  have hc := Algebra.commutes a₀ (CliffordAlgebra.ι (euclideanQuadraticForm n) v)
  rw [cliffordConj_cliffordParavector, cliffordParavector]
  calc (algebraMap ℝ _ a₀ - CliffordAlgebra.ι (euclideanQuadraticForm n) v) *
        (algebraMap ℝ _ a₀ + CliffordAlgebra.ι (euclideanQuadraticForm n) v)
      = algebraMap ℝ _ a₀ * algebraMap ℝ _ a₀ -
          CliffordAlgebra.ι (euclideanQuadraticForm n) v *
            CliffordAlgebra.ι (euclideanQuadraticForm n) v +
          (algebraMap ℝ _ a₀ * CliffordAlgebra.ι (euclideanQuadraticForm n) v -
            CliffordAlgebra.ι (euclideanQuadraticForm n) v * algebraMap ℝ _ a₀) := by noncomm_ring
    _ = algebraMap ℝ _ (a₀ ^ 2 + ∑ i, v i ^ 2) := by
        rw [hc, sub_self, add_zero, ι_mul_ι_self_eq, ← map_mul, ← map_sub]
        congr 1
        ring

/-- `|λ⃗|₀² = 2ⁿ ∑ λᵢ²` [BDS82, 1.11, p. 9]. -/
theorem cliffordInnerZero_cliffordParavector (a₀ : ℝ) (v : Fin n → ℝ) :
    cliffordInnerZero n (cliffordParavector n a₀ v) (cliffordParavector n a₀ v) =
      2 ^ n * (a₀ ^ 2 + ∑ i, v i ^ 2) := by
  rw [cliffordInnerZero, cliffordParavector_mul_cliffordConj, Algebra.algebraMap_eq_smul_one,
    map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one]

/-- **`|λ⃗ μ⃗|₀ = 2^{−n/2} |λ⃗|₀ |μ⃗|₀`** [BDS82, 1.11, p. 9], squared: on paravectors the norm is
multiplicative up to the factor `2^{n/2}`. -/
theorem cliffordInnerZero_cliffordParavector_mul (a₀ b₀ : ℝ) (v w : Fin n → ℝ) :
    2 ^ n * cliffordInnerZero n (cliffordParavector n a₀ v * cliffordParavector n b₀ w)
        (cliffordParavector n a₀ v * cliffordParavector n b₀ w) =
      cliffordInnerZero n (cliffordParavector n a₀ v) (cliffordParavector n a₀ v) *
        cliffordInnerZero n (cliffordParavector n b₀ w) (cliffordParavector n b₀ w) := by
  have hX : cliffordParavector n a₀ v * cliffordParavector n b₀ w *
      cliffordConj (cliffordParavector n a₀ v * cliffordParavector n b₀ w) =
        algebraMap ℝ _ ((b₀ ^ 2 + ∑ i, w i ^ 2) * (a₀ ^ 2 + ∑ i, v i ^ 2)) := by
    rw [cliffordConj_mul, show ∀ x y z u : EuclideanCliffordAlgebra n,
        x * y * (z * u) = x * (y * z) * u from fun _ _ _ _ => by noncomm_ring,
      cliffordParavector_mul_cliffordConj, ← Algebra.commutes, mul_assoc,
      cliffordParavector_mul_cliffordConj, ← map_mul]
  rw [cliffordInnerZero_cliffordParavector, cliffordInnerZero_cliffordParavector, cliffordInnerZero,
    hX, Algebra.algebraMap_eq_smul_one, map_smul, cliffordScalarCoord_one, smul_eq_mul]
  ring

/-- **`λ⃗⁻¹ = λ⃗̄ / ∑ λᵢ²`** [BDS82, 1.11, p. 9] (the source's `2ⁿ λ⃗̄ / |λ⃗|₀²`): a nonzero
paravector is invertible. -/
theorem cliffordParavector_mul_inv (a₀ : ℝ) (v : Fin n → ℝ) (h : a₀ ^ 2 + ∑ i, v i ^ 2 ≠ 0) :
    cliffordParavector n a₀ v *
        ((a₀ ^ 2 + ∑ i, v i ^ 2)⁻¹ • cliffordConj (cliffordParavector n a₀ v)) = 1 ∧
      ((a₀ ^ 2 + ∑ i, v i ^ 2)⁻¹ • cliffordConj (cliffordParavector n a₀ v)) *
        cliffordParavector n a₀ v = 1 := by
  constructor
  · rw [mul_smul_comm, cliffordParavector_mul_cliffordConj, Algebra.algebraMap_eq_smul_one,
      smul_smul,
      inv_mul_cancel₀ h, one_smul]
  · rw [smul_mul_assoc, cliffordConj_mul_cliffordParavector, Algebra.algebraMap_eq_smul_one,
      smul_smul,
      inv_mul_cancel₀ h, one_smul]

/-! ### `p`-vectors and the regular representation [BDS82, 1.10, 1.15] -/

/-- **`v̄ = (−1)^{p(p+1)/2} v` for a `p`-vector** [BDS82, 1.10, p. 8]. -/
theorem cliffordConj_eq_smul_of_grade {v : EuclideanCliffordAlgebra n} {p : ℕ}
    (hv : ∀ S, (euclideanCliffordBasis n).repr v S ≠ 0 → S.card = p) :
    cliffordConj v = ((-1 : ℝ) ^ (p * (p + 1) / 2)) • v := by
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr v]
  conv_rhs => rw [← (euclideanCliffordBasis n).sum_repr v]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : (euclideanCliffordBasis n).repr v S = 0
  · simp [h]
  · rw [map_smul, euclideanCliffordBasis_eq_monomial, cliffordConj_euclideanCliffordMonomial,
      euclideanCliffordMonomial_sq_sign, hv S h, smul_comm]

/-- **`θ(v)ᵀ = (−1)^{p(p+1)/2} θ(v)` for a `p`-vector** [BDS82, 1.15, p. 12]: the matrix of a
`p`-vector is symmetric for `p ≡ 0, 3` and skew-symmetric for `p ≡ 1, 2 (mod 4)`. -/
theorem leftMulMatrix_transpose_of_grade {v : EuclideanCliffordAlgebra n} {p : ℕ}
    (hv : ∀ S, (euclideanCliffordBasis n).repr v S ≠ 0 → S.card = p) :
    (Algebra.leftMulMatrix (euclideanCliffordBasis n) v).transpose =
      ((-1 : ℝ) ^ (p * (p + 1) / 2)) • Algebra.leftMulMatrix (euclideanCliffordBasis n) v := by
  rw [← leftMulMatrix_cliffordConj, cliffordConj_eq_smul_of_grade hv, map_smul]

/-- The sign `(−1)^{p(p+1)/2}` is `1` exactly for `p ≡ 0, 3 (mod 4)`. -/
theorem neg_one_pow_triangle (p : ℕ) :
    (-1 : ℝ) ^ (p * (p + 1) / 2) = if p % 4 = 0 ∨ p % 4 = 3 then 1 else -1 := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ p = 4 * m + r :=
    ⟨p / 4, p % 4, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod p 4).symm⟩
  interval_cases r
  · rw [show (4 * m + 0) * (4 * m + 0 + 1) / 2 = 2 * (m * (4 * m + 1)) by
      rw [show (4 * m + 0) * (4 * m + 0 + 1) = 2 * (2 * (m * (4 * m + 1))) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)], pow_mul]
    simp
  · rw [show (4 * m + 1) * (4 * m + 1 + 1) / 2 = 2 * (m * (4 * m + 3)) + 1 by
      rw [show (4 * m + 1) * (4 * m + 1 + 1) = 2 * (2 * (m * (4 * m + 3)) + 1) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)], pow_succ, pow_mul]
    simp [Nat.add_mod]
  · rw [show (4 * m + 2) * (4 * m + 2 + 1) / 2 = 2 * (m * (4 * m + 5) + 1) + 1 by
      rw [show (4 * m + 2) * (4 * m + 2 + 1) = 2 * (2 * (m * (4 * m + 5) + 1) + 1) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)], pow_succ, pow_mul]
    simp [Nat.add_mod]
  · rw [show (4 * m + 3) * (4 * m + 3 + 1) / 2 = 2 * ((4 * m + 3) * (m + 1)) by
      rw [show (4 * m + 3) * (4 * m + 3 + 1) = 2 * (2 * ((4 * m + 3) * (m + 1))) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)], pow_mul]
    simp [Nat.add_mod]

/-- **The reversion on a monomial** [BDS82, 1.9, p. 7]: `e_A^† = (−1)^{#A(#A−1)/2} e_A`, from
`ā = (a')^†` and the conjugation sign `(−1)^{#A(#A+1)/2}`. -/
theorem reverse_euclideanCliffordMonomial (s : Finset (Fin n)) :
    CliffordAlgebra.reverse (euclideanCliffordMonomial n s) =
      ((-1 : ℝ) ^ (s.card * (s.card - 1) / 2)) • euclideanCliffordMonomial n s := by
  have h : CliffordAlgebra.reverse (euclideanCliffordMonomial n s) =
      cliffordConj (CliffordAlgebra.involute (euclideanCliffordMonomial n s)) := by
    rw [cliffordConj_apply, CliffordAlgebra.involute_involute]
  rw [h, involute_euclideanCliffordMonomial, map_smul, cliffordConj_euclideanCliffordMonomial,
    smul_smul, ← pow_add, ← Nat.choose_two_right,
    show s.card + (s.card + s.card.choose 2) = 2 * s.card + s.card.choose 2 by ring, pow_add,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- The main involution on a `p`-vector is `(−1)^p` [BDS82, 1.8, pp. 6–7]. -/
theorem involute_eq_smul_of_grade {v : EuclideanCliffordAlgebra n} {p : ℕ}
    (hv : ∀ S, (euclideanCliffordBasis n).repr v S ≠ 0 → S.card = p) :
    CliffordAlgebra.involute v = ((-1 : ℝ) ^ p) • v := by
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr v]
  conv_rhs => rw [← (euclideanCliffordBasis n).sum_repr v]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : (euclideanCliffordBasis n).repr v S = 0
  · simp [h]
  · rw [map_smul, euclideanCliffordBasis_eq_monomial, involute_euclideanCliffordMonomial,
      hv S h, smul_comm]

/-- The reversion on a `p`-vector is `(−1)^{p(p−1)/2}` [BDS82, 1.9, p. 7]. -/
theorem reverse_eq_smul_of_grade {v : EuclideanCliffordAlgebra n} {p : ℕ}
    (hv : ∀ S, (euclideanCliffordBasis n).repr v S ≠ 0 → S.card = p) :
    CliffordAlgebra.reverse v = ((-1 : ℝ) ^ (p * (p - 1) / 2)) • v := by
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr v]
  conv_rhs => rw [← (euclideanCliffordBasis n).sum_repr v]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : (euclideanCliffordBasis n).repr v S = 0
  · simp [h]
  · rw [map_smul, euclideanCliffordBasis_eq_monomial, reverse_euclideanCliffordMonomial,
      hv S h, smul_comm]

end CliffordAnalysis

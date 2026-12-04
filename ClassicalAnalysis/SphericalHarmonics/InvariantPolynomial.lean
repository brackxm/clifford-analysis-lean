/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.SphericalHarmonics.Rotation

/-!
# The `O(n)`-invariant real polynomials are the polynomials in `|x|²`

[BDS10, §3]: under the regular action `p ↦ p ∘ A` of `O(n)`, the invariant real polynomials
have the basis `1, |x|², |x|⁴, …` (`orthogonalInvariantPolynomial_iff`, `n ≥ 1`). An invariant `p`
is constant on spheres, since `O(n)` is transitive on them (`exists_reflection_linearSubstMap_eq`),
so `p(x) = q(|x|)` with `q(t) = p(t e₁)`; the reflection `e₁ ↦ −e₁` makes `q` even, and an even `q`
is a polynomial in `t²` (`exists_eq_sum_scalarRadiusSq_pow`). Conversely `|x|²` is invariant.

The source states it as well known for `U(n) ⊂ O(2n)`, from which the case `O(2n)` follows; the
`U(n)` form, through the same core for any polynomial constant on spheres
(`exists_eq_sum_scalarRadiusSq_pow_of_eval_eq`), is `SphericalHarmonics/UnitaryInvariantPolynomial.lean`.
The restriction of a polynomial to a coordinate line is a polynomial
(`exists_polynomial_eval_single`), and a polynomial with `q(−t) = ±q(t)` has coefficients of one
parity only (`coeff_eq_zero_of_eval_neg`).  Split out of
`CliffordAnalysis/Spherical/InvariantPolynomial.lean` on 2026-12-02 (decision D26), where the
Clifford tool `ι_pow_eq_parity` stays.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Matrix

namespace ClassicalAnalysis

variable {n : ℕ}

/-- `|x|²` evaluated. -/
theorem eval_scalarRadiusSq_eq_sum (x : Fin n → ℝ) : eval x (scalarRadiusSq n) = ∑ i, x i ^ 2 := by
  simp [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq]

/-- A real polynomial is `O(n)`-invariant when `p ∘ A = p` for every orthogonal `A`. -/
def OrthogonalInvariantPolynomial (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, scalarLinearSubst (orthogonalMatrix A) p = p

/-- Invariance read on values: `p(A x) = p(x)`. -/
theorem OrthogonalInvariantPolynomial.eval_eq {p : MvPolynomial (Fin n) ℝ}
    (hp : OrthogonalInvariantPolynomial p) {x y : Fin n → ℝ}
    (hxy : ∑ k, x k ^ 2 = ∑ k, y k ^ 2) : eval y p = eval x p := by
  obtain ⟨A, hA, -⟩ := exists_reflection_linearSubstMap_eq hxy
  rw [← hA, ← eval_scalarLinearSubst, hp A]

/-- A real polynomial vanishing everywhere on `ℝ` has zero coefficients. -/
theorem coeff_eq_zero_of_forall_sum {N : ℕ} {d : ℕ → ℝ}
    (h : ∀ x : ℝ, ∑ i ∈ Finset.range N, d i * x ^ i = 0) : ∀ i < N, d i = 0 := by
  have hp : (∑ i ∈ Finset.range N, Polynomial.C (d i) * Polynomial.X ^ i : Polynomial ℝ) = 0 :=
    Polynomial.funext fun x => by simp [Polynomial.eval_finsetSum, h x]
  intro i hi
  have := congrArg (fun p => AddMonoidAlgebra.coeff p i) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    (fun h' => absurd (Finset.mem_range.mpr hi) h')] at this
  simpa using this

/-- The restriction of a polynomial to the line through `eᵢ` is a polynomial. -/
theorem exists_polynomial_eval_single (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    ∃ q : Polynomial ℝ, ∀ t, q.eval t = MvPolynomial.eval (Pi.single i t) p := by
  refine ⟨MvPolynomial.eval₂ Polynomial.C (fun k => if k = i then Polynomial.X else 0) p,
    fun t => ?_⟩
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.eval]
  congr 1
  · ext; simp
  · funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]

/-- **A polynomial with `q(−t) = ε q(t)`, `ε = ±1`, has only coefficients of the parity of `ε`.** -/
theorem coeff_eq_zero_of_eval_neg {q : Polynomial ℝ} {ε : ℝ} (h : ∀ t, q.eval (-t) = ε * q.eval t)
    {m : ℕ} (hm : (-1 : ℝ) ^ m ≠ ε) : q.coeff m = 0 := by
  have hs : ∀ t : ℝ, ∑ j ∈ Finset.range (q.natDegree + 1),
      (q.coeff j * ((-1) ^ j - ε)) * t ^ j = 0 := fun t => by
    have h1 := h t
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum] at h1
    rw [← sub_eq_zero.mpr h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow]
    ring
  by_cases hmN : m < q.natDegree + 1
  · have := coeff_eq_zero_of_forall_sum hs m hmN
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hm)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **A polynomial constant on every sphere is a polynomial in `|x|²`**, `n ≥ 1`: `p(y) = p(x)`
whenever `|x| = |y|`. -/
theorem exists_eq_sum_scalarRadiusSq_pow_of_eval_eq (hn : n ≠ 0) {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ {x y : Fin n → ℝ}, ∑ k, x k ^ 2 = ∑ k, y k ^ 2 → eval y p = eval x p) :
    ∃ (N : ℕ) (c : ℕ → ℝ), p = ∑ j ∈ Finset.range N, C (c j) * scalarRadiusSq n ^ j := by
  obtain ⟨i, -⟩ : ∃ i : Fin n, i = ⟨0, Nat.pos_of_ne_zero hn⟩ := ⟨_, rfl⟩
  obtain ⟨q, hqe⟩ := exists_polynomial_eval_single i p
  have hsq : ∀ t : ℝ, ∑ k, (Pi.single i t : Fin n → ℝ) k ^ 2 = t ^ 2 := fun t => by
    rw [Fintype.sum_eq_single i fun k hk => by simp [hk]]
    simp
  have hodd : ∀ m, Odd m → q.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_eval_neg (ε := 1) (fun t => by
      rw [hqe, hqe, one_mul]
      exact hp (by rw [hsq, hsq, neg_sq])) (by rw [hm.neg_one_pow]; norm_num)
  refine ⟨q.natDegree + 1, fun j => q.coeff (2 * j), MvPolynomial.funext fun x => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (∑ k, x k ^ 2) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = ∑ k, x k ^ 2 := hr ▸ Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
  rw [hp (x := Pi.single i r) (y := x) (by rw [hsq, hr2]), ← hqe,
    Polynomial.eval_eq_sum_range]
  simp only [map_sum, map_mul, eval_C, map_pow, eval_scalarRadiusSq_eq_sum, ← hr2]
  have hpair : ∀ (N : ℕ) (f : ℕ → ℝ), ∑ m ∈ Finset.range (2 * N), f m =
      ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := fun N f => by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ]
        ring
  have hext : ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * r ^ m =
      ∑ m ∈ Finset.range (2 * (q.natDegree + 1)), q.coeff m * r ^ m :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun m _ hm => by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hm; omega), zero_mul]
  rw [hext, hpair]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hodd (2 * j + 1) (odd_two_mul_add_one j), zero_mul, add_zero, pow_mul]

/-- **The `O(n)`-invariant real polynomials are the polynomials in `|x|²`** [BDS10, §3], `n ≥ 1`. -/
theorem exists_eq_sum_scalarRadiusSq_pow (hn : n ≠ 0) {p : MvPolynomial (Fin n) ℝ}
    (hp : OrthogonalInvariantPolynomial p) :
    ∃ (N : ℕ) (c : ℕ → ℝ), p = ∑ j ∈ Finset.range N, C (c j) * scalarRadiusSq n ^ j :=
  exists_eq_sum_scalarRadiusSq_pow_of_eval_eq hn fun hxy => hp.eval_eq hxy

/-- `|x|²` is `O(n)`-invariant. -/
theorem orthogonalInvariantPolynomial_scalarRadiusSq :
    OrthogonalInvariantPolynomial (scalarRadiusSq n) := fun A =>
  MvPolynomial.funext fun y => by
    rw [eval_scalarLinearSubst, eval_scalarRadiusSq_eq_sum, eval_scalarRadiusSq_eq_sum]
    exact euclideanNormSq_linearSubstMap A y

/-- **`p` is `O(n)`-invariant iff it is a polynomial in `|x|²`** [BDS10, §3], `n ≥ 1`. -/
theorem orthogonalInvariantPolynomial_iff (hn : n ≠ 0) (p : MvPolynomial (Fin n) ℝ) :
    OrthogonalInvariantPolynomial p ↔
      ∃ (N : ℕ) (c : ℕ → ℝ), p = ∑ j ∈ Finset.range N, C (c j) * scalarRadiusSq n ^ j := by
  refine ⟨exists_eq_sum_scalarRadiusSq_pow hn, ?_⟩
  rintro ⟨N, c, rfl⟩ A
  simp only [map_sum, map_mul, map_pow, orthogonalInvariantPolynomial_scalarRadiusSq A,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end ClassicalAnalysis

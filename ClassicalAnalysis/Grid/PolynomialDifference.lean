/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.FischerForm
public import ClassicalAnalysis.Grid.GridDifference
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Differences of polynomials

Polynomials in `m` variables over a commutative ring `R` (`MvPolynomial (Fin m) R`) restricted to
the grid `ℤᵐ`, the setting of [BDeSSV09b, §6]: "for polynomials it is not necessary to distinguish
between the continuous and the discrete world". Here:

* `polyShift j c` — the translation `p(x) ↦ p(x + c eⱼ)`, an algebra map; `polyFwd j`,
  `polyBwd j` — **the forward and backward differences of polynomials**
  `Δⱼ⁺p = p(x + eⱼ) − p(x)`, `Δⱼ⁻p = p(x) − p(x − eⱼ)`; `gridFwd_gridPolyFun`,
  `gridBwd_gridPolyFun` — on `ℤᵐ` they are the grid differences `gridFwd`, `gridBwd`;
* `gridPolyFun_injective` — over a domain of characteristic zero a polynomial is determined by
  its values on `ℤᵐ`;
* `degree_add_two_le_polyFwd_sub_pderiv`, `degree_add_two_le_polyBwd_sub_pderiv` — **`Δⱼ^± − ∂ⱼ`
  lowers the degree of a homogeneous polynomial by at least two**: every monomial of
  `(Δⱼ^± − ∂ⱼ)p` has degree at most `k − 2` when `p` is homogeneous of degree `k`;
  `homogeneousComponent_polyFwd_sub_pderiv`, `homogeneousComponent_polyBwd_sub_pderiv` — the same
  for the homogeneous components;
* `homogeneousComponent_succ_X_mul`, `homogeneousComponent_zero_X_mul` — `xⱼ` raises the degree
  by one, as `∂ⱼ` lowers it (`homogeneousComponent_pderiv`, `FischerForm.lean`) (Euler's
  identity `∑ⱼ xⱼ ∂ⱼ p = k p` is mathlib's `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace ClassicalAnalysis

variable {m : ℕ} {R : Type*} [CommRing R]

/-! ## Translations and differences -/

/-- The translation `p(x) ↦ p(x + c eⱼ)` of polynomials. -/
def polyShift (j : Fin m) (c : R) : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R :=
  aeval fun k => X k + C (Pi.single j c k)

/-- **The forward difference of polynomials** `Δⱼ⁺p = p(x + eⱼ) − p(x)` [BDeSSV09b, §6, p. 66]. -/
def polyFwd (j : Fin m) : MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R :=
  (polyShift j 1).toLinearMap - LinearMap.id

/-- **The backward difference of polynomials** `Δⱼ⁻p = p(x) − p(x − eⱼ)` [BDeSSV09b, §6, p. 66].
-/
def polyBwd (j : Fin m) : MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R :=
  LinearMap.id - (polyShift j (-1)).toLinearMap

/-- A polynomial as a function on the grid `ℤᵐ`. -/
def gridPolyFun (p : MvPolynomial (Fin m) R) (x : Fin m → ℤ) : R :=
  eval (fun k => (x k : R)) p

theorem eval_polyShift (j : Fin m) (c : R) (v : Fin m → R) (p : MvPolynomial (Fin m) R) :
    eval v (polyShift j c p) = eval (v + Pi.single j c) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyShift]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp, polyShift, aeval_X, eval_X]
    simp [Pi.add_apply]

theorem gridPolyFun_add_gridUnit (j : Fin m) (p : MvPolynomial (Fin m) R) (x : Fin m → ℤ) :
    gridPolyFun p (x + gridUnit j) = eval ((fun k => (x k : R)) + Pi.single j 1) p := by
  refine congrArg (fun v => eval v p) (funext fun k => ?_)
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

theorem gridPolyFun_sub_gridUnit (j : Fin m) (p : MvPolynomial (Fin m) R) (x : Fin m → ℤ) :
    gridPolyFun p (x - gridUnit j) = eval ((fun k => (x k : R)) + Pi.single j (-1)) p := by
  refine congrArg (fun v => eval v p) (funext fun k => ?_)
  by_cases hk : k = j
  · subst hk; simp [sub_eq_add_neg]
  · simp [hk]

/-- On `ℤᵐ` the forward difference of a polynomial is the grid difference `gridFwd`. -/
theorem gridFwd_gridPolyFun (j : Fin m) (p : MvPolynomial (Fin m) R) :
    gridFwd j (gridPolyFun p) = gridPolyFun (polyFwd j p) := by
  funext x
  rw [gridFwd_apply, gridPolyFun_add_gridUnit]
  simp only [polyFwd, gridPolyFun, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
    LinearMap.id_apply, map_sub, eval_polyShift]

/-- On `ℤᵐ` the backward difference of a polynomial is the grid difference `gridBwd`. -/
theorem gridBwd_gridPolyFun (j : Fin m) (p : MvPolynomial (Fin m) R) :
    gridBwd j (gridPolyFun p) = gridPolyFun (polyBwd j p) := by
  funext x
  rw [gridBwd_apply, gridPolyFun_sub_gridUnit]
  simp only [polyBwd, gridPolyFun, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
    LinearMap.id_apply, map_sub, eval_polyShift]

/-- **A polynomial is determined by its values on `ℤᵐ`** (over a domain of characteristic zero):
a polynomial on `ℤᵐ` is a polynomial on `Rᵐ` [BDeSSV09b, §6, p. 66]. -/
theorem gridPolyFun_injective [IsDomain R] [CharZero R] :
    Function.Injective (gridPolyFun (m := m) (R := R)) := by
  intro p q h
  refine funext_set (fun _ => Set.range (Int.cast : ℤ → R))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun v hv => ?_
  choose x hx using fun k => hv k (Set.mem_univ k)
  have hv : v = fun k => (x k : R) := funext fun k => (hx k).symm
  subst hv
  exact congrFun h x

/-! ## Degrees -/

theorem degree_add_single (d : Fin m →₀ ℕ) (j : Fin m) (n : ℕ) :
    (d + Finsupp.single j n).degree = d.degree + n := by
  rw [map_add, Finsupp.degree_single]

/-- The translation fixes a monomial free of `xⱼ`. -/
theorem polyShift_monomial_of_eq_zero (j : Fin m) (c : R) {β : Fin m →₀ ℕ} (hβ : β j = 0)
    (a : R) : polyShift j c (monomial β a) = monomial β a := by
  rw [polyShift, aeval_monomial, monomial_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, ← C_mul']
  congr 1
  refine Finsupp.prod_congr fun k hk => ?_
  have hkj : k ≠ j := fun h => (Finsupp.mem_support_iff.1 hk) (h ▸ hβ)
  simp [hkj]

/-- The binomial remainder `(X + c)ⁿ − Xⁿ − c n Xⁿ⁻¹ = ∑_{i < n − 1} c^{n − i} (n choose i) Xⁱ`. -/
theorem add_C_pow_sub_sub (j : Fin m) (c : R) (n : ℕ) :
    (X j + C c) ^ n - X j ^ n - C (c * n) * X j ^ (n - 1) =
      ∑ i ∈ range (n - 1), C (c ^ (n - i) * (n.choose i : R)) * X j ^ i := by
  rcases n with _ | _ | k
  · simp
  · simp
  · rw [add_pow, sum_range_succ, sum_range_succ, show k + 2 - 1 = k + 1 by omega,
      show k + 1 + 1 = k + 2 by omega, Nat.choose_self, Nat.sub_self,
      show k + 2 - (k + 1) = 1 by omega, Nat.choose_succ_self_right]
    simp only [pow_zero, pow_one, mul_one, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
    have hs : ∑ x ∈ range (k + 1), X j ^ x * C c ^ (k + 2 - x) * ((k + 2).choose x : MvPolynomial
        (Fin m) R) = ∑ i ∈ range (k + 1), C (c ^ (k + 2 - i) * ((k + 2).choose i : R)) *
          X j ^ i := by
      refine sum_congr rfl fun i _ => ?_
      rw [C_mul, ← map_pow, map_natCast]; ring
    rw [hs]
    simp only [map_mul, map_add, map_natCast, map_ofNat]
    ring

/-- **The translation of a monomial**: `T(xᵅ) − xᵅ − c ∂ⱼxᵅ` has only monomials of degree at most
`|α| − 2`. -/
theorem degree_add_two_le_polyShift_monomial (j : Fin m) (c : R) (α : Fin m →₀ ℕ) (a : R) :
    ∀ d ∈ (polyShift j c (monomial α a) - monomial α a -
      c • pderiv j (monomial α a)).support, d.degree + 2 ≤ α.degree := by
  classical
  set n := α j
  set β := α.erase j
  have hβ : β j = 0 := by simp [β]
  have hα : α = β + Finsupp.single j n := (Finsupp.erase_add_single j α).symm
  have hmon : monomial α a = monomial β a * X j ^ n := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hα]
  have hT : polyShift j c (X j ^ n) = (X j + C c) ^ n := by
    rw [map_pow, polyShift, aeval_X]; simp
  have hD : pderiv j (monomial β a * X j ^ n) = monomial β a * (C (n : R) * X j ^ (n - 1)) := by
    rw [pderiv_mul, pderiv_monomial, hβ, Nat.cast_zero, mul_zero, monomial_zero, zero_mul,
      zero_add, pderiv_pow, pderiv_X_self, mul_one, map_natCast]
  have hexp : polyShift j c (monomial α a) - monomial α a - c • pderiv j (monomial α a) =
      ∑ i ∈ range (n - 1), monomial (β + Finsupp.single j i) (a * (c ^ (n - i) *
        (n.choose i : R))) := by
    rw [hmon, map_mul, polyShift_monomial_of_eq_zero j c hβ, hT, hD, smul_eq_C_mul]
    rw [show monomial β a * (X j + C c) ^ n - monomial β a * X j ^ n -
        C c * (monomial β a * (C (n : R) * X j ^ (n - 1))) = monomial β a *
          ((X j + C c) ^ n - X j ^ n - C (c * n) * X j ^ (n - 1)) by rw [map_mul]; ring,
      add_C_pow_sub_sub, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul_monomial]
  intro d hd
  rw [hexp] at hd
  obtain ⟨i, hi, hdi⟩ := Finset.mem_biUnion.1 (support_sum hd)
  have := support_monomial_subset hdi
  rw [Finset.mem_singleton] at this
  rw [this, degree_add_single, hα, degree_add_single]
  have := Finset.mem_range.1 hi
  omega

/-- **`T − 1 − c∂ⱼ` lowers the degree by two** [BDeSSV09b, Lemma 5, p. 66]: for `p` homogeneous of
degree `k`, every monomial of `p(x + c eⱼ) − p(x) − c ∂ⱼp(x)` has degree at most `k − 2`. -/
theorem degree_add_two_le_polyShift_sub {j : Fin m} (c : R) {p : MvPolynomial (Fin m) R} {k : ℕ}
    (hp : p.IsHomogeneous k) :
    ∀ d ∈ (polyShift j c p - p - c • pderiv j p).support, d.degree + 2 ≤ k := by
  classical
  intro d hd
  have hsum : polyShift j c p - p - c • pderiv j p = ∑ e ∈ p.support,
      (polyShift j c (monomial e (p.coeff e)) - monomial e (p.coeff e) -
        c • pderiv j (monomial e (p.coeff e))) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, smul_sum, sum_sub_distrib]
  rw [hsum] at hd
  obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.1 (support_sum hd)
  have := degree_add_two_le_polyShift_monomial j c e (p.coeff e) d hde
  have hk : e.degree = k := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.1 he)
  omega

/-- **[BDeSSV09b, Lemma 5], p. 66**: `Δⱼ⁺ − ∂ⱼ` turns a homogeneous polynomial of degree `k` into
one whose monomials have degree at most `k − 2`. -/
theorem degree_add_two_le_polyFwd_sub_pderiv {j : Fin m} {p : MvPolynomial (Fin m) R} {k : ℕ}
    (hp : p.IsHomogeneous k) :
    ∀ d ∈ (polyFwd j p - pderiv j p).support, d.degree + 2 ≤ k := by
  have h := degree_add_two_le_polyShift_sub (j := j) (1 : R) hp
  rwa [one_smul, show polyShift j 1 p - p - pderiv j p = polyFwd j p - pderiv j p by
    simp [polyFwd]] at h

/-- **[BDeSSV09b, Lemma 5], p. 66**: `Δⱼ⁻ − ∂ⱼ` turns a homogeneous polynomial of degree `k` into
one whose monomials have degree at most `k − 2`. -/
theorem degree_add_two_le_polyBwd_sub_pderiv {j : Fin m} {p : MvPolynomial (Fin m) R} {k : ℕ}
    (hp : p.IsHomogeneous k) :
    ∀ d ∈ (polyBwd j p - pderiv j p).support, d.degree + 2 ≤ k := by
  have h := degree_add_two_le_polyShift_sub (j := j) (-1 : R) hp
  have e : polyBwd j p - pderiv j p = -(polyShift j (-1) p - p - (-1 : R) • pderiv j p) := by
    simp [polyBwd]; abel
  rw [e]
  intro d hd
  refine h d ?_
  rw [mem_support_iff] at hd ⊢
  rwa [MvPolynomial.coeff_neg, neg_ne_zero] at hd

/-! ## Homogeneous components -/

theorem homogeneousComponent_eq_zero_of_degree {n : ℕ} {p : MvPolynomial (Fin m) R} {k : ℕ}
    (h : ∀ d ∈ p.support, d.degree + 2 ≤ k) (hn : k < n + 2) : homogeneousComponent n p = 0 :=
  homogeneousComponent_eq_zero' _ _ fun d hd hdn => by have := h d hd; omega

/-- The component of degree `n` of `(Δⱼ⁺ − ∂ⱼ)p` only sees the components of `p` of degree at least
`n + 2`. -/
theorem homogeneousComponent_polyFwd_sub_pderiv (j : Fin m) {n i : ℕ} (hi : i < n + 2)
    (p : MvPolynomial (Fin m) R) :
    homogeneousComponent n (polyFwd j (homogeneousComponent i p) -
      pderiv j (homogeneousComponent i p)) = 0 :=
  homogeneousComponent_eq_zero_of_degree
    (degree_add_two_le_polyFwd_sub_pderiv (homogeneousComponent_isHomogeneous i p)) hi

/-- The component of degree `n` of `(Δⱼ⁻ − ∂ⱼ)p` only sees the components of `p` of degree at least
`n + 2`. -/
theorem homogeneousComponent_polyBwd_sub_pderiv (j : Fin m) {n i : ℕ} (hi : i < n + 2)
    (p : MvPolynomial (Fin m) R) :
    homogeneousComponent n (polyBwd j (homogeneousComponent i p) -
      pderiv j (homogeneousComponent i p)) = 0 :=
  homogeneousComponent_eq_zero_of_degree
    (degree_add_two_le_polyBwd_sub_pderiv (homogeneousComponent_isHomogeneous i p)) hi

/-- `xⱼ` raises the degree by one. -/
theorem homogeneousComponent_succ_X_mul (j : Fin m) (n : ℕ) (p : MvPolynomial (Fin m) R) :
    homogeneousComponent (n + 1) (X j * p) = X j * homogeneousComponent n p := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_X_mul', coeff_X_mul']
  by_cases hj : j ∈ d.support
  · have hd : d = (d - Finsupp.single j 1) + Finsupp.single j 1 := by
      rw [tsub_add_cancel_of_le]
      exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj))
    have hdeg : d.degree = (d - Finsupp.single j 1).degree + 1 := by
      conv_lhs => rw [hd]
      rw [degree_add_single]
    simp only [hj, ite_true, coeff_homogeneousComponent, hdeg]
    by_cases h : (d - Finsupp.single j 1).degree = n <;> simp [h]
  · simp [hj]

/-- `xⱼp` has no constant term. -/
theorem homogeneousComponent_zero_X_mul (j : Fin m) (p : MvPolynomial (Fin m) R) :
    homogeneousComponent 0 (X j * p) = 0 := by
  rw [homogeneousComponent_zero]; simp [coeff_X_mul']

end ClassicalAnalysis

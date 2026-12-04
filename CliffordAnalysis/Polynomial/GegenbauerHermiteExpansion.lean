/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordGegenbauer
public import CliffordAnalysis.Polynomial.Angular
public import CliffordAnalysis.Polynomial.OperatorRelations

/-!
# Expansions in Clifford–Gegenbauer and Clifford–Hermite polynomials, and the operator `∂ D_{α−1}`

Four statements of [DSS92, III.1] that `Polynomial/CliffordGegenbauer.lean` and
`Polynomial/CliffordHermite.lean` leave out.  The library's index is `s` (the source's `n`) and its
dimension is `n` (the source's `m`); `N = n + 2k`, and `g_{α,N,s}`, `h_{N,s}` are the radial
polynomials `gegenbauerRadial α N s`, `hermiteRadial N s` with `C^α_s(M) = g_{α,N,s}(x) M` and
`H_s(M) = h_{N,s}(x) M` for `M` homogeneous monogenic of degree `k` — the source's
`C^α_{s,m,k}(x)` and `H_{s,m,k}(x)`.

* **The expansion corollaries** ([DSS92, III.1.1.4, Corollary to Theorem 3, pp. 290–291] and
  [DSS92, III.1.2.3, Corollary to Theorem 3, p. 305]): for a real polynomial `p` of degree at
  most `d` there are unique reals `a_0, …, a_d` with `p = ∑_{j ≤ d} a_j g_{α,N,j}`, and then
  `p(x) M = ∑_{j ≤ d} a_j C^α_j(M)` for **every** `M` homogeneous monogenic of degree `k`
  (`exists_aeval_eq_sum_cliffordGegenbauer`, `eq_of_sum_smul_gegenbauerRadial_eq`, for
  `α > −1`); the same with `h_{N,j}` and `H_j(M)` (`exists_aeval_eq_sum_cliffordHermite`,
  `eq_of_sum_smul_hermiteRadial_eq`).  The proof is triangularity: `g_{α,N,j}` and `h_{N,j}`
  have degree `j` with nonzero leading coefficient (`coeff_gegenbauerRadial_self_ne_zero`,
  `coeff_hermiteRadial_self`), the general fact being `exists_eq_sum_smul_of_triangular` and
  `eq_of_sum_smul_eq_of_triangular`.
* **The odd polynomials through the even ones** ([DSS92, III.1.1.4, Remark (2) after
  Theorem 5, p. 296]): `C^α_{2p+1,m,k}(x) = −2x(α + 2p + 1) C^α_{2p,m,k+1}(x)`
  (`gegenbauerRadial_two_mul_add_one`, and on monogenics
  `cliffordGegenbauer_two_mul_add_one_eq_position`), from
  `o_{α,N}(p, i) = −2(α + 2p + 1) e_{α,N+2}(p, i)`
  (`gegenbauerOddCoeff_eq_mul_gegenbauerEvenCoeff`).
  It is the Gegenbauer counterpart of `H_{2p+1,k} = x H_{2p,k+1}`
  (`hermiteOddSum_eq_polynomialPosition`).
* **The operator `∂ D_{α−1}`** ([DSS92, III.1.1.5, Remark (2) after Theorem 3, p. 303]):
  `∂ D_{α−1} C^α_s(M) = ∂ C^{α−1}_{s+1}(M) = K_{α−1}(s + 1) C^α_s(M)`
  (`polynomialDirac_cliffordGegenbauerStep_sub_one_cliffordGegenbauer`), and on all Clifford
  polynomials `∂ D_{α−1} − D_α ∂ = 2α (x∂ − ∂x) = 2α (n − 2Γ)`
  (`polynomialDirac_cliffordGegenbauerStep_sub`,
  `polynomialDirac_cliffordGegenbauerStep_sub_eq_angular`), with `Γ` the angular operator of
  `Polynomial/Angular.lean`.  The source writes the right side as `2α(1 − Γ − ξΓξ)`; the form
  here goes through the library's `2Γ = n − (x∂ − ∂x)` (`polynomialAngular_two_smul`), and
  `ξΓξ` is not formalized.  The step `∂(x² g) = x² ∂g − 2x g` is
  `polynomialDirac_polynomialPosition_polynomialPosition`.
* **A coincidence of eigenvalues** ([DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302]):
  `C(3/2, 2, 4, 3) = C(3/2, 1, 4, 1) = 30` (`gegenbauerDiracConstant_coincidence`).

## What is not here

The source's coefficient formula `a_j = (p P_k, C^α_j(P_k))_α / ‖C^α_j(P_k)‖²_α` in the proof of
the Corollary is not used (the ball inner product lives in `Ball/`); uniqueness is stated for the
radial expansion `p = ∑ a_j g_{α,N,j}`, which is what makes the `a_j` independent of `M`, not for
the Clifford identity at a single `M`.  The operator-theoretic parts of the Remarks on
pp. 302–303 — `∂` closable from `L²_α` to `L²_{α+1}`, `D_α ∂` and `∂ D_{α−1}` non-negative and
self-adjoint with pure point spectrum, finiteness of the multiplicities — are not formalized; only
their algebraic content on polynomials is.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

open Finset

variable {n : ℕ}

/-! ### Triangular families of real polynomials -/

section Triangular

open Polynomial

/-- **Existence of the expansion in a triangular family**: if `g_j` has no coefficient above `j`
and a nonzero coefficient at `j`, every real polynomial of degree `< d` is `∑_{j < d} a_j g_j`. -/
theorem exists_eq_sum_smul_of_triangular {g : ℕ → ℝ[X]}
    (hzero : ∀ j m, j < m → (g j).coeff m = 0) (hlead : ∀ j, (g j).coeff j ≠ 0) :
    ∀ (d : ℕ) (p : ℝ[X]), p.degree < d → ∃ a : ℕ → ℝ, p = ∑ j ∈ range d, a j • g j := by
  intro d
  induction d with
  | zero =>
      intro p hp
      refine ⟨0, ?_⟩
      ext m
      simpa using (degree_lt_iff_coeff_zero p 0).1 (by exact_mod_cast hp) m (Nat.zero_le m)
  | succ d ih =>
      intro p hp
      obtain ⟨a, ha⟩ := ih (p - (p.coeff d / (g d).coeff d) • g d) (by
        rw [degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases hm.lt_or_eq with h | rfl
        · rw [hzero d m h, mul_zero, sub_zero]
          exact (degree_lt_iff_coeff_zero p (d + 1)).1 (by exact_mod_cast hp) m h
        · field_simp [hlead d]
          ring)
      refine ⟨Function.update a d (p.coeff d / (g d).coeff d), ?_⟩
      rw [sum_range_succ, Function.update_self]
      rw [sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_lt (mem_range.1 hj))]]
      rw [← ha]
      abel

/-- **Uniqueness of the expansion in a triangular family**: the coefficients of `∑_{j < d} a_j g_j`
are determined by the polynomial. -/
theorem eq_of_sum_smul_eq_of_triangular {g : ℕ → ℝ[X]}
    (hzero : ∀ j m, j < m → (g j).coeff m = 0) (hlead : ∀ j, (g j).coeff j ≠ 0) :
    ∀ (d : ℕ) (a b : ℕ → ℝ), ∑ j ∈ range d, a j • g j = ∑ j ∈ range d, b j • g j →
      ∀ j < d, a j = b j := by
  intro d
  induction d with
  | zero => intro a b _ j hj; omega
  | succ d ih =>
      intro a b h
      have hc : ∀ c : ℕ → ℝ, (∑ j ∈ range (d + 1), c j • g j).coeff d = c d * (g d).coeff d := by
        intro c
        rw [finsetSum_coeff, sum_range_succ, sum_eq_zero fun j hj => by
          rw [AddMonoidAlgebra.coeff_smul_apply, hzero j d (mem_range.1 hj), smul_zero]]
        rw [zero_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      have hd : a d = b d := by
        have := congrArg (fun q : ℝ[X] => q.coeff d) h
        simp only [hc] at this
        exact mul_right_cancel₀ (hlead d) this
      rw [sum_range_succ, sum_range_succ, hd, add_left_inj] at h
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih a b h j hj
      · exact hd

/-- The coefficients of `∑_{i ≤ q} c_i X^{2i+r}`. -/
theorem coeff_sum_C_mul_X_pow_two_mul_add (c : ℕ → ℝ) (q r m : ℕ) :
    (∑ i ∈ range (q + 1), C (c i) * X ^ (2 * i + r)).coeff m =
      ∑ i ∈ range (q + 1), if m = 2 * i + r then c i else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]

/-- `∑_{i ≤ q} c_i X^{2i+r}` has no coefficient above `2q + r`. -/
theorem coeff_sum_C_mul_X_pow_two_mul_add_of_lt (c : ℕ → ℝ) {q r m : ℕ} (h : 2 * q + r < m) :
    (∑ i ∈ range (q + 1), C (c i) * X ^ (2 * i + r)).coeff m = 0 := by
  rw [coeff_sum_C_mul_X_pow_two_mul_add]
  exact sum_eq_zero fun i hi => by
    have := mem_range.1 hi
    split_ifs <;> first | rfl | omega

/-- The coefficient of `X^{2q+r}` in `∑_{i ≤ q} c_i X^{2i+r}` is `c_q`. -/
theorem coeff_sum_C_mul_X_pow_two_mul_add_self (c : ℕ → ℝ) (q r : ℕ) :
    (∑ i ∈ range (q + 1), C (c i) * X ^ (2 * i + r)).coeff (2 * q + r) = c q := by
  rw [coeff_sum_C_mul_X_pow_two_mul_add, sum_eq_single q]
  · simp
  · intro i _ hi
    split_ifs <;> first | rfl | omega
  · intro h
    simp at h

end Triangular

/-! ### Degrees and leading coefficients of the radial polynomials -/

/-- The rising product `ρ(y, j)` is positive when all its factors are. -/
theorem gegenbauerRise_pos {y : ℝ} {j : ℕ} (h : ∀ l < j, 0 < y + 2 * l) :
    0 < gegenbauerRise y j :=
  prod_pos fun l hl => h l (mem_range.1 hl)

/-- For `α > −1` the leading even coefficient `e_{α,N}(p, p)` is nonzero. -/
theorem gegenbauerEvenCoeff_self_ne_zero {α : ℝ} (hα : -1 < α) (N p : ℕ) :
    gegenbauerEvenCoeff α N p p ≠ 0 := by
  rw [gegenbauerEvenCoeff_self]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (mul_pos (gegenbauerRise_pos fun l _ => ?_) (gegenbauerRise_pos fun l hl => ?_)).ne'
  · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    linarith

/-- For `α > −1` the leading odd coefficient `o_{α,N}(p, p)` is nonzero. -/
theorem gegenbauerOddCoeff_self_ne_zero {α : ℝ} (hα : -1 < α) (N p : ℕ) :
    gegenbauerOddCoeff α N p p ≠ 0 := by
  rw [gegenbauerOddCoeff_self, neg_ne_zero]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine (mul_pos (gegenbauerRise_pos fun l _ => ?_) (gegenbauerRise_pos fun l _ => ?_)).ne'
  · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith
  · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith

/-- `g_{α,N,s}` has no coefficient above `s`. -/
theorem coeff_gegenbauerRadial_of_lt (α : ℝ) (N : ℕ) {s m : ℕ} (h : s < m) :
    (gegenbauerRadial α N s).coeff m = 0 := by
  rw [gegenbauerRadial]
  exact coeff_sum_C_mul_X_pow_two_mul_add_of_lt _ (by have := Nat.div_add_mod s 2; omega)

/-- **`g_{α,N,s}` has degree `s`**: its coefficient at `s` is the leading coefficient of (1.15),
nonzero for `α > −1` ([DSS92, III.1.1.4, (1.15), p. 289]). -/
theorem coeff_gegenbauerRadial_self_ne_zero {α : ℝ} (hα : -1 < α) (N s : ℕ) :
    (gegenbauerRadial α N s).coeff s ≠ 0 := by
  rw [gegenbauerRadial]
  have h := coeff_sum_C_mul_X_pow_two_mul_add_self (fun i => if s % 2 = 0 then
    gegenbauerEvenCoeff α N (s / 2) i else gegenbauerOddCoeff α N (s / 2) i) (s / 2) (s % 2)
  rw [Nat.div_add_mod] at h
  rw [h]
  split_ifs
  · exact gegenbauerEvenCoeff_self_ne_zero hα N _
  · exact gegenbauerOddCoeff_self_ne_zero hα N _

/-- `h_{N,s}` has no coefficient above `s`. -/
theorem coeff_hermiteRadial_of_lt (N : ℕ) {s m : ℕ} (h : s < m) :
    (hermiteRadial N s).coeff m = 0 := by
  rw [hermiteRadial]
  exact coeff_sum_C_mul_X_pow_two_mul_add_of_lt _ (by have := Nat.div_add_mod s 2; omega)

/-- **`h_{N,s}` is monic of degree `s`** (the source's `b(n, m, k) = 1`, [DSS92, III.1.2.3,
p. 305]). -/
theorem coeff_hermiteRadial_self (N s : ℕ) : (hermiteRadial N s).coeff s = 1 := by
  rw [hermiteRadial]
  have h := coeff_sum_C_mul_X_pow_two_mul_add_self
    (fun i => hermiteCoeff N (s % 2) (s / 2) i) (s / 2) (s % 2)
  rw [Nat.div_add_mod] at h
  rw [h]
  exact hermiteCoeff_self _ _ _

/-! ### The expansion corollaries -/

/-- A natural degree at most `d` is a degree below `d + 1`. -/
theorem degree_lt_succ_of_natDegree_le {p : Polynomial ℝ} {d : ℕ}
    (hp : p.natDegree ≤ d) : p.degree < (d + 1 : ℕ) :=
  (Polynomial.degree_le_of_natDegree_le hp).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))

/-- **[DSS92, III.1.1.4, Corollary to Theorem 3, pp. 290–291]**: for `α > −1` and a real
polynomial `p` of degree at most `d` there are reals `a_0, …, a_d` with
`p = ∑_{j ≤ d} a_j g_{α,n+2k,j}`, and then `p(x) M = ∑_{j ≤ d} a_j C^α_j(M)` for every `M`
homogeneous monogenic of degree `k`. -/
theorem exists_aeval_eq_sum_cliffordGegenbauer {α : ℝ} (hα : -1 < α) (k d : ℕ)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    ∃ a : ℕ → ℝ, (p = ∑ j ∈ range (d + 1), a j • gegenbauerRadial α (n + 2 * k) j) ∧
      ∀ M ∈ homogeneousCliffordSubmodule n k, PolynomialMonogenic M →
        Polynomial.aeval (polynomialPositionLinearMap (n := n)) p M =
          ∑ j ∈ range (d + 1), a j • cliffordGegenbauer α j M := by
  obtain ⟨a, ha⟩ := exists_eq_sum_smul_of_triangular
    (fun _ _ h => coeff_gegenbauerRadial_of_lt α (n + 2 * k) h)
    (coeff_gegenbauerRadial_self_ne_zero hα (n + 2 * k)) (d + 1) p
    (degree_lt_succ_of_natDegree_le hp)
  refine ⟨a, ha, fun M hM hmono => ?_⟩
  rw [ha, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, cliffordGegenbauer_eq_aeval_gegenbauerRadial hM hmono]

/-- **Uniqueness in [DSS92, III.1.1.4, Corollary to Theorem 3]**: for `α > −1` the coefficients
of `∑_{j ≤ d} a_j g_{α,N,j}` are determined by the polynomial. -/
theorem eq_of_sum_smul_gegenbauerRadial_eq {α : ℝ} (hα : -1 < α) (N d : ℕ) {a b : ℕ → ℝ}
    (h : ∑ j ∈ range (d + 1), a j • gegenbauerRadial α N j =
      ∑ j ∈ range (d + 1), b j • gegenbauerRadial α N j) :
    ∀ j ≤ d, a j = b j := fun j hj =>
  eq_of_sum_smul_eq_of_triangular (fun _ _ h => coeff_gegenbauerRadial_of_lt α N h)
    (coeff_gegenbauerRadial_self_ne_zero hα N) (d + 1) a b h j (Nat.lt_succ_of_le hj)

/-- **[DSS92, III.1.2.3, Corollary to Theorem 3, p. 305]**: for a real polynomial `p` of degree
at most `d` there are reals `a_0, …, a_d` with `p = ∑_{j ≤ d} a_j h_{n+2k,j}`, and then
`p(x) M = ∑_{j ≤ d} a_j H_j(M)` for every `M` homogeneous monogenic of degree `k`. -/
theorem exists_aeval_eq_sum_cliffordHermite (k d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    ∃ a : ℕ → ℝ, (p = ∑ j ∈ range (d + 1), a j • hermiteRadial (n + 2 * k) j) ∧
      ∀ M ∈ homogeneousCliffordSubmodule n k, PolynomialMonogenic M →
        Polynomial.aeval (polynomialPositionLinearMap (n := n)) p M =
          ∑ j ∈ range (d + 1), a j • cliffordHermite j M := by
  obtain ⟨a, ha⟩ := exists_eq_sum_smul_of_triangular
    (fun _ _ h => coeff_hermiteRadial_of_lt (n + 2 * k) h)
    (fun j => by rw [coeff_hermiteRadial_self]; exact one_ne_zero) (d + 1) p
    (degree_lt_succ_of_natDegree_le hp)
  refine ⟨a, ha, fun M hM hmono => ?_⟩
  rw [ha, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, cliffordHermite_eq_aeval_hermiteRadial hM hmono]

/-- **Uniqueness in [DSS92, III.1.2.3, Corollary to Theorem 3]**: the coefficients of
`∑_{j ≤ d} a_j h_{N,j}` are determined by the polynomial. -/
theorem eq_of_sum_smul_hermiteRadial_eq (N d : ℕ) {a b : ℕ → ℝ}
    (h : ∑ j ∈ range (d + 1), a j • hermiteRadial N j =
      ∑ j ∈ range (d + 1), b j • hermiteRadial N j) :
    ∀ j ≤ d, a j = b j := fun j hj =>
  eq_of_sum_smul_eq_of_triangular (fun _ _ h => coeff_hermiteRadial_of_lt N h)
    (fun j => by rw [coeff_hermiteRadial_self]; exact one_ne_zero) (d + 1) a b h j
    (Nat.lt_succ_of_le hj)

/-! ### The odd Gegenbauer polynomials through the even ones -/

/-- `o_{α,N}(p, i) = −2(α + 2p + 1) e_{α,N+2}(p, i)`. -/
theorem gegenbauerOddCoeff_eq_mul_gegenbauerEvenCoeff (α : ℝ) (N p i : ℕ) :
    gegenbauerOddCoeff α N p i = -(2 * (α + 2 * p + 1)) * gegenbauerEvenCoeff α (N + 2) p i := by
  have hc : hermiteCoeff N 1 p i = hermiteCoeff (N + 2) 0 p i := by
    simp only [hermiteCoeff, hermiteFactor]
    congr 1
    exact prod_congr rfl fun l _ => by congr 1; omega
  rw [gegenbauerOddCoeff, gegenbauerEvenCoeff, gegenbauerRise_succ, hc]
  push_cast
  ring_nf

/-- **[DSS92, III.1.1.4, Remark (2) after Theorem 5, p. 296]**:
`C^α_{2p+1,m,k}(x) = −2x(α + 2p + 1) C^α_{2p,m,k+1}(x)`, here for the radial polynomials,
`g_{α,N,2p+1} = −2(α + 2p + 1) X g_{α,N+2,2p}`. -/
theorem gegenbauerRadial_two_mul_add_one (α : ℝ) (N p : ℕ) :
    gegenbauerRadial α N (2 * p + 1) =
      Polynomial.C (-(2 * (α + 2 * p + 1))) * Polynomial.X *
        gegenbauerRadial α (N + 2) (2 * p) := by
  simp only [gegenbauerRadial, show (2 * p + 1) / 2 = p by omega,
    show (2 * p + 1) % 2 = 1 by omega, show 2 * p / 2 = p by omega, show 2 * p % 2 = 0 by omega,
    one_ne_zero, ↓reduceIte, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [gegenbauerOddCoeff_eq_mul_gegenbauerEvenCoeff, Polynomial.C_mul, add_zero, pow_succ]
  ring

/-- **[DSS92, III.1.1.4, Remark (2) after Theorem 5, p. 296], on monogenics**: for `M`
homogeneous monogenic of degree `k`,
`C^α_{2p+1}(M) = −2(α + 2p + 1) x g_{α,n+2(k+1),2p}(x) M`. -/
theorem cliffordGegenbauer_two_mul_add_one_eq_position {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (α : ℝ) (p : ℕ) :
    cliffordGegenbauer α (2 * p + 1) M =
      (-(2 * (α + 2 * p + 1))) • polynomialPosition
        (Polynomial.aeval (polynomialPositionLinearMap (n := n))
          (gegenbauerRadial α (n + 2 * (k + 1)) (2 * p)) M) := by
  rw [cliffordGegenbauer_eq_aeval_gegenbauerRadial hM hmono, gegenbauerRadial_two_mul_add_one,
    show n + 2 * k + 2 = n + 2 * (k + 1) by ring]
  simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_apply_eq_comp,
    Module.algebraMap_end_apply]
  rfl

/-! ### The operator `∂ D_{α−1}` -/

/-- `∂(x(x g)) = x(x ∂g) − 2x g`, i.e. `∂(x² g) = x² ∂g − 2x g`. -/
theorem polynomialDirac_polynomialPosition_polynomialPosition (g : CliffordPolynomial n) :
    polynomialDirac (polynomialPosition (polynomialPosition g)) =
      polynomialPosition (polynomialPosition (polynomialDirac g)) -
        (2 : ℝ) • polynomialPosition g := by
  have h1 := polynomialDirac_polynomialPosition_anticomm (polynomialPosition g)
  have h2 := polynomialDirac_polynomialPosition_anticomm g
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    polynomialEuler_polynomialPosition] at h1
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h2
  have h3 : polynomialPosition (polynomialDirac (polynomialPosition g)) =
      -(((2 : ℕ) : ℝ) • polynomialPosition (polynomialEuler g)) -
        ((n : ℕ) : ℝ) • polynomialPosition g -
          polynomialPosition (polynomialPosition (polynomialDirac g)) := by
    rw [eq_sub_of_add_eq h2]
    change polynomialPositionLinearMap _ = _
    simp only [map_sub, map_neg, map_smul]
    rfl
  rw [eq_sub_of_add_eq h1, h3]
  push_cast
  module

/-- **[DSS92, III.1.1.5, Remark (2) after Theorem 3, p. 303]**: on Clifford polynomials,
`∂ D_{α−1} − D_α ∂ = 2α (x∂ − ∂x)`. -/
theorem polynomialDirac_cliffordGegenbauerStep_sub (α : ℝ) (f : CliffordPolynomial n) :
    polynomialDirac (cliffordGegenbauerStep (α - 1) f) -
        cliffordGegenbauerStep α (polynomialDirac f) =
      (2 * α) • (polynomialPosition (polynomialDirac f) -
        polynomialDirac (polynomialPosition f)) := by
  have hlin : ∀ (c : ℝ) (u v w : CliffordPolynomial n),
      polynomialDirac (c • u + v + w) =
        c • polynomialDirac u + polynomialDirac v + polynomialDirac w := by
    intro c u v w
    simp only [← polynomialDiracLinearMap_apply, map_add, map_smul]
  rw [cliffordGegenbauerStep_apply, cliffordGegenbauerStep_apply, hlin,
    polynomialDirac_polynomialPosition_polynomialPosition]
  module

/-- **[DSS92, III.1.1.5, Remark (2) after Theorem 3, p. 303], with `Γ`**:
`∂ D_{α−1} − D_α ∂ = 2α (n − 2Γ)`, through `2Γ = n − (x∂ − ∂x)`; the source writes
`2α(1 − Γ − ξΓξ)`. -/
theorem polynomialDirac_cliffordGegenbauerStep_sub_eq_angular (α : ℝ)
    (f : CliffordPolynomial n) :
    polynomialDirac (cliffordGegenbauerStep (α - 1) f) -
        cliffordGegenbauerStep α (polynomialDirac f) =
      (2 * α) • ((n : ℝ) • f - (2 : ℝ) • polynomialAngular f) := by
  rw [polynomialDirac_cliffordGegenbauerStep_sub, polynomialAngular_two_smul]
  congr 1
  abel

/-- **[DSS92, III.1.1.5, Remark (2) after Theorem 3, p. 303]**: the Clifford–Gegenbauer
polynomials are eigenfunctions of `∂ D_{α−1}`,
`∂ D_{α−1} C^α_s(M) = ∂ C^{α−1}_{s+1}(M) = K_{α−1}(s + 1) C^α_s(M)`, for `M` homogeneous
monogenic of degree `k`. -/
theorem polynomialDirac_cliffordGegenbauerStep_sub_one_cliffordGegenbauer {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (α : ℝ) (s : ℕ) :
    polynomialDirac (cliffordGegenbauerStep (α - 1) (cliffordGegenbauer α s M)) =
      gegenbauerDiracConstant n (α - 1) k (s + 1) • cliffordGegenbauer α s M := by
  have h := polynomialDirac_cliffordGegenbauer_succ hM hmono (α - 1) s
  rw [cliffordGegenbauer_succ, sub_add_cancel] at h
  exact h

/-- **[DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302]**: eigenvalues of `D_α ∂` coincide
for different index and degree, `C(3/2, 2, 4, 3) = C(3/2, 1, 4, 1) = 30` — in the library's
notation `K_{3/2}(2) = 30` for `n = 4`, `k = 3` and `K_{3/2}(1) = 30` for `n = 4`, `k = 1`. -/
theorem gegenbauerDiracConstant_coincidence :
    gegenbauerDiracConstant 4 (3 / 2) 3 2 = 30 ∧ gegenbauerDiracConstant 4 (3 / 2) 1 1 = 30 := by
  have h2 : Even 2 := even_two
  have h1 : ¬ Even 1 := Nat.not_even_one
  simp only [gegenbauerDiracConstant, h2, h1, ↓reduceIte]
  norm_num

end CliffordAnalysis

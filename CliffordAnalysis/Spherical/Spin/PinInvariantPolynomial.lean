/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Spin.SpinInvariantPolynomial
public import CliffordAnalysis.Spherical.PinMonogenicAction
public import CliffordAnalysis.Spherical.Spin.SpinGenerator
public import CliffordAnalysis.Spherical.Spin.CliffordGroup

/-!
# The `Pin(n)`-invariant Clifford polynomials

[BDS10, §4] lets `Pin(m)` act on `End(S)`-valued polynomials by `[s · f](X) = s f(ŝ⁻¹ X s) ŝ⁻¹` and
states that the invariant polynomials have the basis `1, X, X², …`, a superalgebra
`span(1, X², …) ⊕ span(X, X³, …)` graded by the even and odd parts of the Clifford algebra.  Here,
for `Cl_{0,n}`-valued polynomial functions (the real form of `ℂ_n ≅ End(S)`, `n` even):

* `not_pinInvariantFunPrinted_one` — **read as printed the claim fails**: the constant `1` is not
  invariant, `e₁ · 1 · ê₁⁻¹ = e₁ e₁ = −1`, `ŝ⁻¹ = s̃` (`involute_mul_reverse`);
* `pinGradedInvariantFun_iff` — **with the action graded as the superalgebra is**, `s` acting by
  `ŝ⁻¹` on the odd part and by `s⁻¹` on the even part,
  `[s · f](X) = s f₀(ŝ⁻¹ X s) s⁻¹ + s f₁(ŝ⁻¹ X s) ŝ⁻¹` (`gradedPinConj`), the invariant polynomials
  are exactly the `∑_p a_p X^p`, `n ≥ 2`.

For `s ∈ Spin(n)` the graded action is `H(s)` and the invariants are `∑_p X^p (a_p + b_p e_N)`
(`spinInvariantFun_iff`); for an odd `s` it is `s f̂(−s̄ X s) s̄`, and `e₁` sends `a + b e_N` to
`a − b e_N`, so `b_p = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **The grading of the powers `Xᵖ`** [BDS10, §4]: `(ι x)ᵖ` lies in the even part for even `p`
and in the odd part for odd `p`, so `span(1, X², …) ⊕ span(X, X³, …)` is graded by the parity of
the Clifford algebra, with `XᵖX^q = X^{p+q}`. -/
theorem ι_pow_mem_evenOdd (x : EuclideanPoint n) (p : ℕ) :
    ιₙ x ^ p ∈ evenOdd (euclideanQuadraticForm n) (p : ZMod 2) := by
  simpa using SetLike.pow_mem_graded p (ι_mem_evenOdd_one (euclideanQuadraticForm n) x)

/-- **The source's invariance** [BDS10, §4] under `[s · F](X) = s F(ŝ⁻¹ X s) ŝ⁻¹`, `s ∈ Pin(n)`,
with `ŝ⁻¹ = s̃` (`involute_mul_reverse`). -/
def PinInvariantFunPrinted (F : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ∀ (s : pinGroup (euclideanQuadraticForm n)) (x y : EuclideanPoint n),
    ιₙ y = reverse (s : EuclideanCliffordAlgebra n) * ιₙ x * s →
      (s : EuclideanCliffordAlgebra n) * F y * reverse (s : EuclideanCliffordAlgebra n) = F x

/-- `1 ≠ −1` in `Cl_{0,n}`, `n ≥ 1`. -/
theorem one_ne_neg_one_euclideanClifford (hn : 0 < n) : (1 : EuclideanCliffordAlgebra n) ≠ -1 := by
  intro h
  have := (algebraMap_add_smul_euclideanPseudoscalar_inj hn.ne' (a := 1) (b := 0) (c := -1)
    (d := 0) (by simpa using h)).1
  norm_num at this

/-- **The constant `1` is not invariant** under the printed action, `n ≥ 1`: `e₁ 1 ê₁⁻¹ = −1`. -/
theorem not_pinInvariantFunPrinted_one (hn : 0 < n) :
    ¬ PinInvariantFunPrinted (fun _ : EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) := by
  intro h
  have h1 := h (pinGen ⟨0, hn⟩) 0 0 (by simp)
  simp only [pinGen, mul_one, reverse_ι, ι_mul_ι_self_of_unit (sum_standardBasisVector_sq _)] at h1
  exact one_ne_neg_one_euclideanClifford hn h1.symm

/-- `(s̄ x s)^p = s̄ x^p s` for `s ∈ Pin(n)`: `Units.conj_pow` for the unit `s̄`. -/
theorem star_mul_mul_pow (s : pinGroup (euclideanQuadraticForm n)) (x : EuclideanCliffordAlgebra n)
    (p : ℕ) :
    (star (s : EuclideanCliffordAlgebra n) * x * s) ^ p =
      star (s : EuclideanCliffordAlgebra n) * x ^ p * s :=
  Units.conj_pow ⟨_, _, pinGroup.star_mul_self_of_mem s.2, pinGroup.mul_star_self_of_mem s.2⟩ x p

/-- **The graded action** of `s ∈ Pin(n)` on a value `a = a₀ + a₁` (even and odd parts):
`s a₀ s⁻¹ + s a₁ ŝ⁻¹`, `s⁻¹ = s̄`, `ŝ⁻¹ = s̃`. -/
def gradedPinConj (s : pinGroup (euclideanQuadraticForm n)) (a : EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  (s : EuclideanCliffordAlgebra n) * ((1 / 2 : ℝ) • (a + involute a)) *
      star (s : EuclideanCliffordAlgebra n) +
    (s : EuclideanCliffordAlgebra n) * ((1 / 2 : ℝ) • (a - involute a)) *
      reverse (s : EuclideanCliffordAlgebra n)

/-- For an even `s` the graded action is the conjugation `s a s̄`. -/
theorem gradedPinConj_of_pinParity_eq_one {s : pinGroup (euclideanQuadraticForm n)}
    (hs : pinParity s = 1) (a : EuclideanCliffordAlgebra n) :
    gradedPinConj s a = (s : EuclideanCliffordAlgebra n) * a * star (s : EuclideanCliffordAlgebra n) := by
  rw [gradedPinConj, reverse_eq_pinParity_smul_star, hs, one_smul, ← add_mul, ← mul_add]
  congr 2
  module

/-- For an odd `s` the graded action is `s â s̄`. -/
theorem gradedPinConj_of_pinParity_eq_neg_one {s : pinGroup (euclideanQuadraticForm n)}
    (hs : pinParity s = -1) (a : EuclideanCliffordAlgebra n) :
    gradedPinConj s a =
      (s : EuclideanCliffordAlgebra n) * involute a * star (s : EuclideanCliffordAlgebra n) := by
  rw [gradedPinConj, reverse_eq_pinParity_smul_star, hs, neg_one_smul, mul_neg, ← sub_eq_add_neg,
    ← sub_mul, ← mul_sub]
  congr 2
  module

/-- **Invariance under the graded action**: `s F₀(ŝ⁻¹ X s) s⁻¹ + s F₁(ŝ⁻¹ X s) ŝ⁻¹ = F(X)`. -/
def PinGradedInvariantFun (F : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ∀ (s : pinGroup (euclideanQuadraticForm n)) (x y : EuclideanPoint n),
    ιₙ y = reverse (s : EuclideanCliffordAlgebra n) * ιₙ x * s → gradedPinConj s (F y) = F x

/-- The graded action of `s` on `(ŝ⁻¹ X s)^p` is `X^p`. -/
theorem gradedPinConj_ι_pow (s : pinGroup (euclideanQuadraticForm n)) {x y : EuclideanPoint n}
    (hy : ιₙ y = reverse (s : EuclideanCliffordAlgebra n) * ιₙ x * s) (p : ℕ) :
    gradedPinConj s (ιₙ y ^ p) = ιₙ x ^ p := by
  have hss := pinGroup.star_mul_self_of_mem s.2
  have hss' := pinGroup.mul_star_self_of_mem s.2
  have hconj : ∀ v : EuclideanCliffordAlgebra n, v = star (s : EuclideanCliffordAlgebra n) * ιₙ x * s →
      (s : EuclideanCliffordAlgebra n) * v ^ p * star (s : EuclideanCliffordAlgebra n) = ιₙ x ^ p :=
    fun v hv => by
      rw [hv, star_mul_mul_pow, ← mul_assoc, ← mul_assoc, hss', one_mul, mul_assoc,
        hss', mul_one]
  rw [reverse_eq_pinParity_smul_star] at hy
  unfold pinParity at hy
  split_ifs at hy with h
  · have hp : pinParity s = 1 := by unfold pinParity; simp [h]
    rw [gradedPinConj_of_pinParity_eq_one hp]
    exact hconj _ (by rw [hy, one_smul])
  · have hp : pinParity s = -1 := by unfold pinParity; simp [h]
    rw [gradedPinConj_of_pinParity_eq_neg_one hp, map_pow, involute_ι]
    exact hconj _ (by rw [hy, neg_one_smul, neg_mul, neg_mul, neg_neg])

/-- **Conversely, `∑_p a_p X^p` is invariant under the graded action.** -/
theorem pinGradedInvariantFun_sum (N : ℕ) (a : ℕ → ℝ) :
    PinGradedInvariantFun (cliffordPolynomialRealize n (∑ p ∈ Finset.range N,
      polynomialPositionPower p (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p))))) := by
  intro s x y hy
  simp only [map_sum, Finset.sum_apply, cliffordPolynomialRealize_polynomialPositionPower_ofClifford,
    ← Algebra.commutes, ← Algebra.smul_def]
  have hlin : ∀ (c : ℝ) (b : EuclideanCliffordAlgebra n),
      gradedPinConj s (c • b) = c • gradedPinConj s b := fun c b => by
    simp only [gradedPinConj, map_smul, ← smul_add, ← smul_sub, smul_comm c, mul_smul_comm,
      smul_mul_assoc]
  have hadd : ∀ b b' : EuclideanCliffordAlgebra n,
      gradedPinConj s (b + b') = gradedPinConj s b + gradedPinConj s b' := fun b b' => by
    simp only [gradedPinConj, map_add, add_add_add_comm, add_sub_add_comm, smul_add, mul_add,
      add_mul]
  have hsum : ∀ (t : Finset ℕ) (g : ℕ → EuclideanCliffordAlgebra n),
      gradedPinConj s (∑ p ∈ t, g p) = ∑ p ∈ t, gradedPinConj s (g p) := fun t g => by
    induction t using Finset.induction_on with
    | empty => simp [gradedPinConj]
    | insert p t hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, hadd, ih]
  rw [hsum]
  exact Finset.sum_congr rfl fun p _ => by rw [hlin, gradedPinConj_ι_pow s hy]

/-- `e₁ â e₁⁻¹` for `a = c + d e_N`: `c − d e_N`. -/
theorem gen_mul_involute_mul_star (hn : 0 < n) (c d : ℝ) :
    ιₙ (standardBasisVector ⟨0, hn⟩) *
        involute (algebraMap ℝ _ c + d • euclideanPseudoscalar n) *
        star (ιₙ (standardBasisVector ⟨0, hn⟩)) =
      algebraMap ℝ _ c - d • euclideanPseudoscalar n := by
  set u := ιₙ (standardBasisVector (⟨0, hn⟩ : Fin n))
  have huu : u * u = -1 := ι_mul_ι_self_of_unit (sum_standardBasisVector_sq _)
  have hinv : involute (euclideanPseudoscalar n) = ((-1 : ℝ) ^ n) • euclideanPseudoscalar n := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, one_smul]
      exact involute_eq_of_mem_even (euclideanPseudoscalar_mem_even h)
    · rw [h.neg_one_pow, neg_one_smul]
      exact involute_euclideanPseudoscalar_of_odd h
  have hNu := euclideanPseudoscalar_mul_gen (n := n) ⟨0, hn⟩
  have hu : u * euclideanPseudoscalar n * u = -((-1 : ℝ) ^ (n - 1)) • euclideanPseudoscalar n := by
    have : euclideanPseudoscalar n * u = ((-1 : ℝ) ^ (n - 1)) • (u * euclideanPseudoscalar n) := hNu
    rw [mul_assoc, this, mul_smul_comm, ← mul_assoc, huu, neg_one_mul, smul_neg, neg_smul]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : (-1 : ℝ) ^ (k + 1) * (-1) ^ k = -1 := by
    rw [← pow_add, show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num
  have e1 : ∀ c' d' : ℝ, u * (algebraMap ℝ _ c' + d' • euclideanPseudoscalar (k + 1)) * u =
      c' • (u * u) + d' • (u * euclideanPseudoscalar (k + 1) * u) := fun c' d' => by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one]
  rw [map_add, AlgHom.commutes, map_smul, hinv, star_ι, mul_neg, smul_smul, e1, huu, hu,
    Nat.add_sub_cancel, Algebra.algebraMap_eq_smul_one]
  have h2 : (-1 : ℝ) ^ (k * 2) = 1 := Even.neg_one_pow ⟨k, by ring⟩
  match_scalars <;> first | ring1 | linear_combination (-d) * h2

/-- **The graded-invariant polynomials are the `∑_p a_p X^p`**, `n ≥ 2`. -/
theorem exists_eq_sum_of_pinGradedInvariantFun (hn : 2 ≤ n) {f : CliffordPolynomial n}
    (h : PinGradedInvariantFun (cliffordPolynomialRealize n f)) :
    ∃ (N : ℕ) (a : ℕ → ℝ), f = ∑ p ∈ Finset.range N,
      polynomialPositionPower p (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p))) := by
  -- invariance under `Spin(n)`
  have hspin : SpinInvariantFun (cliffordPolynomialRealize n f) := fun s x => by
    have hp : pinParity ⟨(s : EuclideanCliffordAlgebra n), s.2.1⟩ = 1 := by
      unfold pinParity
      simp [involute_eq_of_mem_even (spinGroup.mem_even s.2)]
    have hy := h ⟨(s : EuclideanCliffordAlgebra n), s.2.1⟩ x (linearSubstMap (spinMatrix s) x)
      (by rw [ι_linearSubstMap_spinMatrix, reverse_eq_pinParity_smul_star, hp, one_smul])
    rwa [gradedPinConj_of_pinParity_eq_one hp] at hy
  obtain ⟨N, a, b, rfl⟩ := exists_eq_sum_of_spinInvariantFun hn hspin
  refine ⟨N, a, cliffordPolynomialRealize_injective n (funext fun x => ?_)⟩
  -- the odd generator `u = e₁` kills the `e_N` part
  have hn0 : 0 < n := by omega
  set u : pinGroup (euclideanQuadraticForm n) := pinGen ⟨0, hn0⟩
  have hu : (u : EuclideanCliffordAlgebra n) = ιₙ (standardBasisVector ⟨0, hn0⟩) := rfl
  have hne : involute (u : EuclideanCliffordAlgebra n) ≠ u := by
    rw [hu, involute_ι]
    intro h0
    have h1 := congrArg (· * ιₙ (standardBasisVector (⟨0, hn0⟩ : Fin n))) h0
    simp only [neg_mul, ι_mul_ι_self_of_unit (sum_standardBasisVector_sq _), neg_neg] at h1
    exact one_ne_neg_one_euclideanClifford hn0 h1
  have hpu : pinParity u = -1 := by unfold pinParity; simp [hne]
  set e := standardBasisVector (⟨0, hn0⟩ : Fin n)
  set y : EuclideanPoint n := x - (2 * ∑ k, e k * x k) • e
  have hy : ιₙ y = reverse (u : EuclideanCliffordAlgebra n) * ιₙ x * u := by
    rw [hu, reverse_ι, ι_mul_ι_mul_ι_of_unit (sum_standardBasisVector_sq _)]
  have hinv := h u x y hy
  rw [gradedPinConj_of_pinParity_eq_neg_one hpu] at hinv
  have hstar : star (u : EuclideanCliffordAlgebra n) * ιₙ x * u = -ιₙ y := by
    rw [hy, reverse_eq_pinParity_smul_star, hpu, neg_one_smul, neg_mul, neg_mul, neg_neg]
  simp only [map_sum, Finset.sum_apply, cliffordPolynomialRealize_polynomialPositionPower_ofClifford,
    map_mul, map_pow, involute_ι, Finset.mul_sum, Finset.sum_mul] at hinv ⊢
  -- `F(x) = ∑ xᵖ (a_p − b_p e_N)`
  have hterm : ∀ p, (u : EuclideanCliffordAlgebra n) * ((-ιₙ y) ^ p *
      involute (algebraMap ℝ _ (a p) + b p • euclideanPseudoscalar n)) *
        star (u : EuclideanCliffordAlgebra n) =
      ιₙ x ^ p * (algebraMap ℝ _ (a p) - b p • euclideanPseudoscalar n) := fun p => by
    rw [← hstar, star_mul_mul_pow, ← gen_mul_involute_mul_star hn0, ← hu]
    simp only [← mul_assoc]
    rw [pinGroup.mul_star_self_of_mem u.2, one_mul]
  simp only [hterm] at hinv
  -- so `∑ b_p xᵖ e_N = 0`
  have hB : (∑ p ∈ Finset.range N, b p • ιₙ x ^ p) * euclideanPseudoscalar n = 0 := by
    have h2 : (2 : ℝ) • ((∑ p ∈ Finset.range N, b p • ιₙ x ^ p) * euclideanPseudoscalar n) = 0 := by
      have h0 := sub_eq_zero.mpr hinv.symm
      rw [← Finset.sum_sub_distrib] at h0
      rw [← h0, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_add, mul_sub, mul_smul_comm, smul_mul_assoc]
      module
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hB0 : ∑ p ∈ Finset.range N, b p • ιₙ x ^ p = 0 := by
    have := congrArg (· * euclideanPseudoscalar n) hB
    simp only [mul_assoc, euclideanPseudoscalar_mul_self, mul_smul_comm, mul_one, zero_mul] at this
    exact (smul_eq_zero.mp this).resolve_left (pow_ne_zero _ (by norm_num))
  have hsplit : ∀ p, ιₙ x ^ p * (algebraMap ℝ _ (a p) + b p • euclideanPseudoscalar n) =
      ιₙ x ^ p * algebraMap ℝ _ (a p) + (b p • ιₙ x ^ p) * euclideanPseudoscalar n := fun p => by
    rw [mul_add, mul_smul_comm, smul_mul_assoc]
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hB0, zero_mul, add_zero]

/-- **[BDS10, §4], corrected**: for `n ≥ 2`, a `Cl_{0,n}`-valued polynomial is invariant under the
graded action of `Pin(n)` exactly when it is `∑_p a_p X^p`. -/
theorem pinGradedInvariantFun_iff (hn : 2 ≤ n) (f : CliffordPolynomial n) :
    PinGradedInvariantFun (cliffordPolynomialRealize n f) ↔
      ∃ (N : ℕ) (a : ℕ → ℝ), f = ∑ p ∈ Finset.range N,
        polynomialPositionPower p (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p))) :=
  ⟨exists_eq_sum_of_pinGradedInvariantFun hn, fun ⟨N, a, h⟩ => h ▸ pinGradedInvariantFun_sum N a⟩

/-- **[BDS10, §4] as printed fails**: for `n ≥ 1` the invariant polynomials under
`s f(ŝ⁻¹ X s) ŝ⁻¹` are not the span of `1, X, X², …`, since `1` is not invariant. -/
theorem not_pinInvariantFunPrinted_iff (hn : 0 < n) :
    ¬ ∀ f : CliffordPolynomial n, PinInvariantFunPrinted (cliffordPolynomialRealize n f) ↔
      ∃ (N : ℕ) (a : ℕ → ℝ), f = ∑ p ∈ Finset.range N,
        polynomialPositionPower p (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p))) := by
  intro h
  have h1 := (h (∑ p ∈ Finset.range 1,
    polynomialPositionPower p (CliffordPolynomial.ofClifford (algebraMap ℝ _ 1)))).2
    ⟨1, fun _ => 1, rfl⟩
  refine not_pinInvariantFunPrinted_one hn ?_
  convert h1 using 1
  funext x
  have := cliffordPolynomialRealize_polynomialPositionPower_ofClifford (n := n) 0 1 x
  rw [polynomialPositionPower_zero] at this
  simp [this]

end CliffordAnalysis

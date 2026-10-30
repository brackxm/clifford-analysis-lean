/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.GeneralizedCK
public import CliffordAnalysis.Harmonic.HarmonicConvergence
public import CliffordAnalysis.Spherical.CauchyKernel

/-!
# The generalized CK extension of a power series, axis of any dimension

[DSS92, II.5.1, Theorem 5.1.1, pp. 265–267]: for `ℝ^m = ℝ^p × ℝ^q`, `P_k ∈ M⁺(p; k)` and `A₀`
analytic on the axis `ℝ^q`, `∑_l x^l P_k(x) A_l(y)`, `A_l` derived from `A₀` by `∂_y`, is monogenic.
`Polynomial/GeneralizedCK.lean` proves this for polynomials, with complementary blocks `S` (the
variable `x`) and `T` (the axis `y`) of any sizes; this file passes to a Clifford-valued power
series `A₀(y) = ∑_α y^α a_α` in the variables of `T`, convergent for `‖y‖ < R`:

* `generalizedCKPowerTerm` — the polynomial extension of `P · y^α a_α`, `generalizedCKExtension` of
  degree `|α|`.
* `norm_realize_blockDirac_iterate_polyScalarMul_le` — `‖∂_T^l (y^β F)‖ ≤ (L |T|)^l |β|^{(l)} ρ^{|β|−l} ‖F‖`
  at `z` with `|zᵢ| ≤ ρ`, for `F` free of the variables of `T`, `|β|^{(l)}` the falling factorial,
  so `∂_T^l (y^β F) = 0` for `l > |β|` (`blockDirac_iterate_polyScalarMul_eq_zero`).
* `norm_realize_generalizedCKPowerTerm_le` — **`‖GCK(P y^α a_α)(z)‖ ≤ (C ‖z‖)^{|α|} K ‖P(z)‖ ‖a_α‖`**, `C` depending
  only on `n` and `T`: `|c_l| ≤ 1/l!` (`abs_generalizedCKCoeff_le`) and `∑_l (|α| choose l) A^l = (1 + A)^{|α|}`.
* `generalizedCKPowerSeries`, `generalizedCKPowerSeries_monogenic` — **Theorem 5.1.1 for a power
  series `A₀`**: the series `∑_α GCK(P y^α a_α)` converges locally uniformly on `C ‖z‖ < R` and is
  monogenic there (Weierstrass' theorem, `smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn`); for
  an entire `A₀`, on all of `ℝⁿ`.

## Deviations from the source

The source's `A₀` is analytic on a domain of `ℝ^q`; here it is one power series around `0`, with the
neighbourhood `C ‖z‖ < R` of `0` (sup norm) rather than a maximal one. `P` is any Clifford polynomial
with `∂_{x_S} P = 0`, `E_S P = k P` and no dependence on the variables of `T`. The terms are summed over
the multi-indices `α` of `A₀`, not over the powers `l` of `x`; for each `α` the sum over `l` is the
polynomial extension of `Polynomial/GeneralizedCK.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Set
open scoped ENNReal NNReal

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ### Multiplication by a scalar polynomial and by a constant on the right -/

/-- Multiplication by a real polynomial `q`. -/
def polyScalarMul (q : MvPolynomial (Fin n) ℝ) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)
    (LinearMap.mulLeft ℝ q)

@[simp]
theorem polyScalarMul_tmul (q : MvPolynomial (Fin n) ℝ) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polyScalarMul q (CliffordPolynomial.tmul a p) = CliffordPolynomial.tmul a (q * p) :=
  rfl

/-- Right multiplication by a constant `c`. -/
def polyMulRight (c : EuclideanCliffordAlgebra n) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  TensorProduct.map (LinearMap.mulRight ℝ c) LinearMap.id

@[simp]
theorem polyMulRight_tmul (c a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polyMulRight c (CliffordPolynomial.tmul a p) = CliffordPolynomial.tmul (a * c) p :=
  rfl

/-- Induction on Clifford polynomials through the pure tensors `CliffordPolynomial.tmul a p`. -/
@[elab_as_elim]
private theorem tmul_induction {motive : CliffordPolynomial n → Prop} (F : CliffordPolynomial n)
    (tmul : ∀ a p, motive (CliffordPolynomial.tmul a p))
    (add : ∀ F G, motive F → motive G → motive (F + G)) : motive F :=
  TensorProduct.inductionOn F tmul add

theorem cliffordPolynomialRealize_polyScalarMul (q : MvPolynomial (Fin n) ℝ) (F : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polyScalarMul q F) x =
      MvPolynomial.eval x q • cliffordPolynomialRealize n F x := by
  induction F using tmul_induction with
  | tmul a p =>
      rw [polyScalarMul_tmul, cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul,
        MvPolynomial.eval_mul, mul_smul]
  | add F G hF hG => simp only [map_add, Pi.add_apply, hF, hG, smul_add]

theorem cliffordPolynomialRealize_polyMulRight (c : EuclideanCliffordAlgebra n) (F : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polyMulRight c F) x = cliffordPolynomialRealize n F x * c := by
  induction F using tmul_induction with
  | tmul a p =>
      rw [polyMulRight_tmul, cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, smul_mul_assoc]
  | add F G hF hG => simp only [map_add, Pi.add_apply, hF, hG, add_mul]

theorem polyScalarMul_zero_left (F : CliffordPolynomial n) : polyScalarMul 0 F = 0 := by
  induction F using tmul_induction with
  | tmul a p => rw [polyScalarMul_tmul, zero_mul, CliffordPolynomial.tmul_zero]
  | add F G hF hG => rw [map_add, hF, hG, add_zero]

theorem polyScalarMul_neg_left (q : MvPolynomial (Fin n) ℝ) (F : CliffordPolynomial n) :
    polyScalarMul (-q) F = -polyScalarMul q F := by
  induction F using tmul_induction with
  | tmul a p =>
      simp only [polyScalarMul_tmul, CliffordPolynomial.tmul, neg_mul, TensorProduct.tmul_neg]
  | add F G hF hG => rw [map_add, map_add, hF, hG, neg_add]

theorem polyMulRight_zero (F : CliffordPolynomial n) : polyMulRight 0 F = 0 := by
  induction F using tmul_induction with
  | tmul a p => rw [polyMulRight_tmul, mul_zero, CliffordPolynomial.zero_tmul]
  | add F G hF hG => rw [map_add, hF, hG, add_zero]

/-- **Leibniz' rule** `∂ᵢ(q F) = (∂ᵢ q) F + q ∂ᵢ F`. -/
theorem polynomialPartialDerivative_polyScalarMul (i : Fin n) (q : MvPolynomial (Fin n) ℝ)
    (F : CliffordPolynomial n) :
    polynomialPartialDerivative i (polyScalarMul q F) =
      polyScalarMul (MvPolynomial.pderiv i q) F + polyScalarMul q (polynomialPartialDerivative i F) := by
  induction F using tmul_induction with
  | tmul a p =>
      simp only [polyScalarMul_tmul, polynomialPartialDerivative_tmul, CliffordPolynomial.tmul,
        Derivation.leibniz, ← TensorProduct.tmul_add, smul_eq_mul]
      exact congrArg _ (by ring)
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add, map_add]; abel

theorem polynomialCoordinateMultiplication_polyScalarMul (i : Fin n) (q : MvPolynomial (Fin n) ℝ)
    (F : CliffordPolynomial n) :
    polynomialCoordinateMultiplication i (polyScalarMul q F) =
      polyScalarMul q (polynomialCoordinateMultiplication i F) := by
  induction F using tmul_induction with
  | tmul a p =>
      simp only [polyScalarMul_tmul, polynomialCoordinateMultiplication_tmul, mul_left_comm]
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]

theorem polynomialPartialDerivative_polyMulRight (i : Fin n) (c : EuclideanCliffordAlgebra n)
    (F : CliffordPolynomial n) :
    polynomialPartialDerivative i (polyMulRight c F) = polyMulRight c (polynomialPartialDerivative i F) := by
  induction F using tmul_induction with
  | tmul a p => simp only [polyMulRight_tmul, polynomialPartialDerivative_tmul]
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]

theorem polynomialCoordinateMultiplication_polyMulRight (i : Fin n) (c : EuclideanCliffordAlgebra n)
    (F : CliffordPolynomial n) :
    polynomialCoordinateMultiplication i (polyMulRight c F) =
      polyMulRight c (polynomialCoordinateMultiplication i F) := by
  induction F using tmul_induction with
  | tmul a p => simp only [polyMulRight_tmul, polynomialCoordinateMultiplication_tmul]
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]

theorem polyMulRight_smul (c b : EuclideanCliffordAlgebra n) (F : CliffordPolynomial n) :
    polyMulRight c (b • F) = b • polyMulRight c F := by
  induction F using tmul_induction with
  | tmul a p =>
      simp [polyMulRight, CliffordPolynomial.tmul, TensorProduct.smul_tmul', mul_assoc]
  | add F G hF hG => rw [smul_add, map_add, map_add, hF, hG, smul_add]

theorem blockDirac_polyMulRight (U : Finset (Fin n)) (c : EuclideanCliffordAlgebra n)
    (F : CliffordPolynomial n) : blockDirac U (polyMulRight c F) = polyMulRight c (blockDirac U F) := by
  rw [blockDirac_apply, blockDirac_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [polynomialPartialDerivative_polyMulRight, polyMulRight_smul]

theorem blockEuler_polyMulRight (U : Finset (Fin n)) (c : EuclideanCliffordAlgebra n)
    (F : CliffordPolynomial n) : blockEuler U (polyMulRight c F) = polyMulRight c (blockEuler U F) := by
  rw [blockEuler_apply, blockEuler_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [polynomialPartialDerivative_polyMulRight, polynomialCoordinateMultiplication_polyMulRight]

/-- `∂_U (q F) = ∑_{i ∈ U} eᵢ (∂ᵢ q) F + q ∂_U F`. -/
theorem blockDirac_polyScalarMul (U : Finset (Fin n)) (q : MvPolynomial (Fin n) ℝ)
    (F : CliffordPolynomial n) :
    blockDirac U (polyScalarMul q F) =
      ∑ i ∈ U, euclideanCliffordGenerator i • polyScalarMul (MvPolynomial.pderiv i q) F +
        polyScalarMul q (blockDirac U F) := by
  rw [blockDirac_apply, blockDirac_apply, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [polynomialPartialDerivative_polyScalarMul, smul_add, map_smul]

/-- `∂_U (q F) = q ∂_U F` when `q` does not depend on the variables of `U`. -/
theorem blockDirac_polyScalarMul_of_pderiv_eq_zero {U : Finset (Fin n)} {q : MvPolynomial (Fin n) ℝ}
    (hq : ∀ i ∈ U, MvPolynomial.pderiv i q = 0) (F : CliffordPolynomial n) :
    blockDirac U (polyScalarMul q F) = polyScalarMul q (blockDirac U F) := by
  rw [blockDirac_polyScalarMul, Finset.sum_eq_zero fun i hi => by
    rw [hq i hi, polyScalarMul_zero_left, smul_zero], zero_add]

/-- `∂_U (q F) = ∑_{i ∈ U} (∂ᵢ q)(eᵢ F)` when `F` does not depend on the variables of `U`. -/
theorem blockDirac_polyScalarMul_of_partial_eq_zero {U : Finset (Fin n)} (q : MvPolynomial (Fin n) ℝ)
    {F : CliffordPolynomial n} (hF : ∀ i ∈ U, polynomialPartialDerivative i F = 0) :
    blockDirac U (polyScalarMul q F) =
      ∑ i ∈ U, polyScalarMul (MvPolynomial.pderiv i q) (euclideanCliffordGenerator i • F) := by
  rw [blockDirac_polyScalarMul, blockDirac_apply, Finset.sum_eq_zero (s := U)
    (f := fun i => euclideanCliffordGenerator i • polynomialPartialDerivative i F)
    fun i hi => by rw [hF i hi, smul_zero], map_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

theorem blockEuler_polyScalarMul_of_pderiv_eq_zero {U : Finset (Fin n)} {q : MvPolynomial (Fin n) ℝ}
    (hq : ∀ i ∈ U, MvPolynomial.pderiv i q = 0) (F : CliffordPolynomial n) :
    blockEuler U (polyScalarMul q F) = polyScalarMul q (blockEuler U F) := by
  rw [blockEuler_apply, blockEuler_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [polynomialPartialDerivative_polyScalarMul, hq i hi, polyScalarMul_zero_left, zero_add,
      polynomialCoordinateMultiplication_polyScalarMul]

/-! ### Monomials -/

theorem pderiv_monomial_eq_zero {α : Fin n →₀ ℕ} {i : Fin n} (h : α i = 0) (c : ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.monomial α c) = 0 := by
  simp [MvPolynomial.pderiv_monomial, h]

theorem abs_eval_monomial_le {z : EuclideanPoint n} {ρ : ℝ} (hz : ∀ i, |z i| ≤ ρ)
    (β : Fin n →₀ ℕ) (c : ℝ) :
    |MvPolynomial.eval z (MvPolynomial.monomial β c)| ≤ |c| * ρ ^ β.degree := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow, abs_mul, Finset.abs_prod, Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_)
    (abs_nonneg _)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _

theorem degree_sub_single_add_one {β : Fin n →₀ ℕ} {i : Fin n} (h : 1 ≤ β i) :
    (β - Finsupp.single i 1).degree + 1 = β.degree := by
  have hle : Finsupp.single i 1 ≤ β := by
    intro j
    by_cases hj : i = j
    · subst hj; simpa using h
    · simp [hj]
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, Finsupp.degree_single]

/-! ### Bounds -/

/-- The product of `Cl_{0,n}` is bounded in coordinates. -/
theorem norm_coord_mul_le (u v : EuclideanCliffordAlgebra n) :
    ‖𝔈 (u * v)‖ ≤ ‖cliffordMulCoord n‖ * ‖𝔈 u‖ * ‖𝔈 v‖ := by
  rw [← cliffordMulCoord_apply]
  exact (cliffordMulCoord n).le_opNorm₂ _ _

/-- A bound for left multiplication by every generator. -/
def generatorMulConst (n : ℕ) : ℝ :=
  ‖cliffordMulCoord n‖ * (1 + ∑ i, ‖euclideanCliffordCoordinateEquiv n (euclideanCliffordGenerator i)‖)

theorem generatorMulConst_nonneg : 0 ≤ generatorMulConst n :=
  mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _))

theorem norm_generator_mul_le (i : Fin n) (v : EuclideanCliffordAlgebra n) :
    ‖𝔈 (euclideanCliffordGenerator i * v)‖ ≤ generatorMulConst n * ‖𝔈 v‖ := by
  refine (norm_coord_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
  exact (Finset.single_le_sum (f := fun j => ‖𝔈 (euclideanCliffordGenerator j)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

theorem cliffordPolynomialRealize_generator_smul (i : Fin n) (F : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (euclideanCliffordGenerator i • F) x =
      euclideanCliffordGenerator i * cliffordPolynomialRealize n F x := by
  rw [cliffordPolynomialRealize_clifford_smul]; rfl

/-- **`‖∂_T^l (y^β F)(z)‖ ≤ (L |T|)^l |β|^{(l)} c ρ^{|β|−l} ‖F(z)‖`** for `|zᵢ| ≤ ρ`, `F` free of
the variables of `T`, `c ≥ 0` the coefficient of the monomial. -/
theorem norm_realize_blockDirac_iterate_polyScalarMul_le (T : Finset (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : EuclideanPoint n} (hz : ∀ i, |z i| ≤ ρ) (l : ℕ) :
    ∀ (β : Fin n →₀ ℕ) (c : ℝ) (F : CliffordPolynomial n), 0 ≤ c →
      (∀ t ∈ T, polynomialPartialDerivative t F = 0) →
      ‖𝔈 (cliffordPolynomialRealize n ((blockDirac T)^[l] (polyScalarMul (MvPolynomial.monomial β c) F)) z)‖ ≤
        (generatorMulConst n * T.card) ^ l * (β.degree.descFactorial l : ℝ) * c * ρ ^ (β.degree - l) *
          ‖𝔈 (cliffordPolynomialRealize n F z)‖ := by
  have hL := generatorMulConst_nonneg (n := n)
  induction l with
  | zero =>
    intro β c F hc _
    rw [Function.iterate_zero, id, cliffordPolynomialRealize_polyScalarMul, map_smul, norm_smul,
      Real.norm_eq_abs]
    have h := abs_eval_monomial_le hz β c
    rw [abs_of_nonneg hc] at h
    simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  | succ l ih =>
    intro β c F hc hF
    rw [Function.iterate_succ_apply, blockDirac_polyScalarMul_of_partial_eq_zero _ hF,
      ← Module.End.coe_pow, map_sum, map_sum, Finset.sum_apply, map_sum]
    simp only [Module.End.coe_pow, MvPolynomial.pderiv_monomial]
    set A := (generatorMulConst n * T.card) ^ l * generatorMulConst n *
      (β.degree.descFactorial (l + 1) : ℝ) * c * ρ ^ (β.degree - (l + 1)) *
        ‖𝔈 (cliffordPolynomialRealize n F z)‖ with hA
    have hA0 : 0 ≤ A := by positivity
    have hterm : ∀ t ∈ T, ‖𝔈 (cliffordPolynomialRealize n ((blockDirac T)^[l]
        (polyScalarMul (MvPolynomial.monomial (β - Finsupp.single t 1) (c * β t))
          (euclideanCliffordGenerator t • F))) z)‖ ≤ A := fun t _ => by
      have hF' : ∀ t' ∈ T, polynomialPartialDerivative t' (euclideanCliffordGenerator t • F) = 0 :=
        fun t' ht' => by rw [map_smul, hF t' ht', smul_zero]
      refine (ih _ _ _ (by positivity) hF').trans ?_
      rw [cliffordPolynomialRealize_generator_smul]
      have hg := norm_generator_mul_le t (cliffordPolynomialRealize n F z)
      rcases Nat.eq_zero_or_pos (β t) with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_mul]; exact hA0
      · have hd := degree_sub_single_add_one hpos
        set d' := (β - Finsupp.single t 1).degree
        have hβt : (β t : ℝ) ≤ β.degree := by
          rw [Finsupp.degree_eq_sum]
          exact_mod_cast Finset.single_le_sum (f := fun j => β j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ t)
        have hdesc : (d'.descFactorial l : ℝ) * β t ≤ (β.degree.descFactorial (l + 1) : ℝ) := by
          rw [← hd, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [← hd] at hβt; exact_mod_cast hβt
        have hpow : β.degree - (l + 1) = d' - l := by omega
        rw [hA, hpow]
        calc (generatorMulConst n * T.card) ^ l * (d'.descFactorial l : ℝ) * (c * β t) * ρ ^ (d' - l) *
              ‖𝔈 (euclideanCliffordGenerator t * cliffordPolynomialRealize n F z)‖
            ≤ (generatorMulConst n * T.card) ^ l * (d'.descFactorial l : ℝ) * (c * β t) * ρ ^ (d' - l) *
              (generatorMulConst n * ‖𝔈 (cliffordPolynomialRealize n F z)‖) :=
              mul_le_mul_of_nonneg_left hg (by positivity)
          _ = (generatorMulConst n * T.card) ^ l * generatorMulConst n *
              ((d'.descFactorial l : ℝ) * β t) * c * ρ ^ (d' - l) *
                ‖𝔈 (cliffordPolynomialRealize n F z)‖ := by ring
          _ ≤ _ := by gcongr
    calc ‖∑ t ∈ T, 𝔈 (cliffordPolynomialRealize n ((blockDirac T)^[l]
          (polyScalarMul (MvPolynomial.monomial (β - Finsupp.single t 1) (c * β t))
            (euclideanCliffordGenerator t • F))) z)‖
        ≤ ∑ t ∈ T, A := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hA]; ring

/-- `∂_T^l (y^β F) = 0` for `l > |β|`, `F` free of the variables of `T`. -/
theorem blockDirac_iterate_polyScalarMul_eq_zero (T : Finset (Fin n)) {l : ℕ} {β : Fin n →₀ ℕ}
    (hl : β.degree < l) (c : ℝ) {F : CliffordPolynomial n}
    (hF : ∀ t ∈ T, polynomialPartialDerivative t F = 0) :
    (blockDirac T)^[l] (polyScalarMul (MvPolynomial.monomial β c) F) = 0 := by
  -- reduce to `c ≥ 0`
  have key : ∀ c : ℝ, 0 ≤ c →
      (blockDirac T)^[l] (polyScalarMul (MvPolynomial.monomial β c) F) = 0 := fun c hc => by
    apply cliffordPolynomialRealize_injective n
    funext z
    rw [map_zero, Pi.zero_apply]
    apply (𝔈).injective
    rw [map_zero, ← norm_le_zero_iff]
    refine (norm_realize_blockDirac_iterate_polyScalarMul_le T (norm_nonneg z)
      (fun i => (Real.norm_eq_abs (z i)).symm.le.trans (norm_le_pi_norm z i)) l β c F hc hF).trans ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.2 hl]
    simp
  rcases le_or_gt 0 c with hc | hc
  · exact key c hc
  · simpa only [map_neg, polyScalarMul_neg_left, iterate_map_neg, neg_eq_zero] using
      key (-c) (by linarith)

/-- `|c(b)| ≥ b` for the block Fischer constant, `m ≥ 1`. -/
theorem le_abs_blockFischerConst {m : ℕ} (hm : 1 ≤ m) (k b : ℕ) :
    (b : ℝ) ≤ |blockFischerConst m k b| := by
  unfold blockFischerConst
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  split_ifs
  · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  · rw [abs_neg, abs_of_nonneg (by linarith)]; linarith

/-- **`|c_l| ≤ 1/l!`**. -/
theorem abs_generalizedCKCoeff_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : ∀ l, |generalizedCKCoeff m k l| ≤
    1 / l.factorial
  | 0 => by simp [generalizedCKCoeff]
  | l + 1 => by
    have ih := abs_generalizedCKCoeff_le hm k l
    have hb := le_abs_blockFischerConst hm k (l + 1)
    have hl1 : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
    rw [generalizedCKCoeff, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.factorial_succ, Nat.cast_mul]
    calc 1 / |blockFischerConst m k (l + 1)| * |generalizedCKCoeff m k l|
        ≤ 1 / ((l + 1 : ℕ) : ℝ) * (1 / l.factorial) :=
          mul_le_mul (one_div_le_one_div_of_le hl1 hb) ih (abs_nonneg _) (by positivity)
      _ = 1 / (((l + 1 : ℕ) : ℝ) * l.factorial) := by rw [one_div_mul_one_div]

/-- `‖x_S^l G(z)‖ ≤ (n L ρ)^l ‖G(z)‖` for `|zᵢ| ≤ ρ`. -/
theorem norm_realize_blockPosition_iterate_le (S : Finset (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : EuclideanPoint n} (hz : ∀ i, |z i| ≤ ρ) (l : ℕ) (G : CliffordPolynomial n) :
    ‖𝔈 (cliffordPolynomialRealize n ((blockPosition S)^[l] G) z)‖ ≤
      (n * generatorMulConst n * ρ) ^ l * ‖𝔈 (cliffordPolynomialRealize n G z)‖ := by
  have hL := generatorMulConst_nonneg (n := n)
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', blockPosition_apply, map_sum, Finset.sum_apply, map_sum]
    set N := ‖𝔈 (cliffordPolynomialRealize n ((blockPosition S)^[l] G) z)‖
    have hterm : ∀ s ∈ S, ‖𝔈 (cliffordPolynomialRealize n (euclideanCliffordGenerator s •
        polynomialCoordinateMultiplication s ((blockPosition S)^[l] G)) z)‖ ≤
          generatorMulConst n * ρ * N := fun s _ => by
      rw [cliffordPolynomialRealize_generator_smul,
        cliffordPolynomialRealize_polynomialCoordinateMultiplication, mul_smul_comm, map_smul,
        norm_smul, Real.norm_eq_abs]
      calc |z s| * ‖𝔈 (euclideanCliffordGenerator s * cliffordPolynomialRealize n
            ((blockPosition S)^[l] G) z)‖ ≤ ρ * (generatorMulConst n * N) :=
            mul_le_mul (hz s) (norm_generator_mul_le _ _) (norm_nonneg _) hρ
        _ = _ := by ring
    have hcard : (S.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ S).trans (Fintype.card_fin n).le
    calc ‖∑ s ∈ S, 𝔈 (cliffordPolynomialRealize n (euclideanCliffordGenerator s •
          polynomialCoordinateMultiplication s ((blockPosition S)^[l] G)) z)‖
        ≤ ∑ s ∈ S, generatorMulConst n * ρ * N := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = S.card * (generatorMulConst n * ρ * N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (generatorMulConst n * ρ * N) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (n * generatorMulConst n * ρ) * ((n * generatorMulConst n * ρ) ^ l *
            ‖𝔈 (cliffordPolynomialRealize n G z)‖) := by
          have := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ n * generatorMulConst n * ρ)
          nlinarith
      _ = _ := by ring

/-- The constant `C = 1 + n L² |T|` of the convergence region. -/
def generalizedCKRadiusConst (n : ℕ) (T : Finset (Fin n)) : ℝ :=
  1 + n * generatorMulConst n * (generatorMulConst n * T.card)

theorem one_le_generalizedCKRadiusConst (T : Finset (Fin n)) : 1 ≤
    generalizedCKRadiusConst n T := by
  have := generatorMulConst_nonneg (n := n)
  unfold generalizedCKRadiusConst
  have : 0 ≤ (n : ℝ) * generatorMulConst n * (generatorMulConst n * T.card) := by positivity
  linarith

/-- The terms `c_l x_S^l ∂_T^l (y^α F)` of `GCK(y^α F)` at `z`, `|zᵢ| ≤ ρ`, have norms summing to at most
`(C ρ)^{|α|} ‖F(z)‖`. -/
theorem sum_norm_realize_generalizedCKExtension_term_le {S T : Finset (Fin n)}
    (hS : 1 ≤ S.card) (k : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {z : EuclideanPoint n} (hz : ∀ i, |z i| ≤ ρ) (α : Fin n →₀ ℕ)
    {F : CliffordPolynomial n} (hF : ∀ t ∈ T, polynomialPartialDerivative t F = 0) :
    ∑ l ∈ range (α.degree + 1), ‖𝔈 (cliffordPolynomialRealize n (generalizedCKCoeff S.card k l •
      (blockPosition S)^[l] ((blockDirac T)^[l] (polyScalarMul (MvPolynomial.monomial α 1) F))) z)‖ ≤
      (generalizedCKRadiusConst n T * ρ) ^ α.degree * ‖𝔈 (cliffordPolynomialRealize n F z)‖ := by
  have hL := generatorMulConst_nonneg (n := n)
  set d := α.degree
  set N := ‖𝔈 (cliffordPolynomialRealize n F z)‖
  set B := n * generatorMulConst n * (generatorMulConst n * T.card) with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ l ∈ range (d + 1), ‖𝔈 (cliffordPolynomialRealize n (generalizedCKCoeff S.card k l •
      (blockPosition S)^[l] ((blockDirac T)^[l] (polyScalarMul (MvPolynomial.monomial α 1) F))) z)‖ ≤
        (d.choose l : ℝ) * B ^ l * ρ ^ d * N := fun l hl => by
    have hld : l ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [map_smul, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs]
    have h1 := norm_realize_blockPosition_iterate_le S hρ hz l
      ((blockDirac T)^[l] (polyScalarMul (MvPolynomial.monomial α 1) F))
    have h2 := norm_realize_blockDirac_iterate_polyScalarMul_le T hρ hz l α 1 F zero_le_one hF
    have hc := abs_generalizedCKCoeff_le hS k l
    have hdesc : (d.descFactorial l : ℝ) = l.factorial * d.choose l := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose d l
    have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
    have hρpow : ρ ^ l * ρ ^ (d - l) = ρ ^ d := by rw [← pow_add, Nat.add_sub_cancel' hld]
    calc |generalizedCKCoeff S.card k l| * ‖𝔈 (cliffordPolynomialRealize n ((blockPosition S)^[l]
          ((blockDirac T)^[l] (polyScalarMul (MvPolynomial.monomial α 1) F))) z)‖
        ≤ (1 / l.factorial) * ((n * generatorMulConst n * ρ) ^ l *
            ((generatorMulConst n * T.card) ^ l * (d.descFactorial l : ℝ) * 1 * ρ ^ (d - l) * N)) :=
          mul_le_mul hc (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (norm_nonneg _)
            (by positivity)
      _ = (d.choose l : ℝ) * B ^ l * (ρ ^ l * ρ ^ (d - l)) * N := by
          rw [hdesc, hB]; field_simp; ring
      _ = _ := by rw [hρpow]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, generalizedCKRadiusConst, ← hB, mul_pow, add_comm 1 B,
      add_pow]
  simp only [one_pow, mul_one, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **`‖GCK(y^α F)(z)‖ ≤ (C ρ)^{|α|} ‖F(z)‖`** for `|zᵢ| ≤ ρ`, `F` free of the variables of `T`. -/
theorem norm_realize_generalizedCKExtension_polyScalarMul_le {S T : Finset (Fin n)}
    (hS : 1 ≤ S.card) (k : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {z : EuclideanPoint n} (hz : ∀ i, |z i| ≤ ρ) (α : Fin n →₀ ℕ)
    {F : CliffordPolynomial n} (hF : ∀ t ∈ T, polynomialPartialDerivative t F = 0) :
    ‖𝔈 (cliffordPolynomialRealize n (generalizedCKExtension S T k α.degree
        (polyScalarMul (MvPolynomial.monomial α 1) F)) z)‖ ≤
      (generalizedCKRadiusConst n T * ρ) ^ α.degree * ‖𝔈 (cliffordPolynomialRealize n F z)‖ := by
  rw [generalizedCKExtension, map_sum, Finset.sum_apply, map_sum]
  exact (norm_sum_le _ _).trans (sum_norm_realize_generalizedCKExtension_term_le hS k hρ hz α hF)

/-! ### The series -/

/-- The polynomial extension of `P(x) y^α a_α`: `generalizedCKExtension` of `y^α (P a_α)`, of degree
`|α|`. -/
def generalizedCKPowerTerm (S T : Finset (Fin n)) (k : ℕ) (P : CliffordPolynomial n)
    (a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) : CliffordPolynomial n :=
  generalizedCKExtension S T k α.degree (polyScalarMul (MvPolynomial.monomial α 1)
      (polyMulRight (a α) P))

/-- **The generalized CK extension of `P(x) A₀(y)`**, `A₀(y) = ∑_α y^α a_α`: `∑_α GCK(P y^α a_α)`,
summed in coordinates. -/
def generalizedCKPowerSeries (S T : Finset (Fin n)) (k : ℕ) (P : CliffordPolynomial n)
    (a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) (z : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' α, 𝔈 (cliffordPolynomialRealize n (generalizedCKPowerTerm S T k P a α) z))

/-- Each term is monogenic. -/
theorem polynomialDirac_generalizedCKPowerTerm {S T : Finset (Fin n)} (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hS : S.Nonempty) {k : ℕ} {P : CliffordPolynomial n} (hPD : blockDirac S P = 0)
    (hPE : blockEuler S P = (k : ℝ) • P) (hPT : ∀ t ∈ T, polynomialPartialDerivative t P = 0)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n} (ha : ∀ α, a α ≠ 0 → ∀ s ∈ S, α s = 0)
    (α : Fin n →₀ ℕ) : polynomialDirac (generalizedCKPowerTerm S T k P a α) = 0 := by
  by_cases h0 : a α = 0
  · simp [generalizedCKPowerTerm, h0, polyMulRight_zero, generalizedCKExtension,
      polynomialDirac_zero]
  · have hα := ha α h0
    have hq : ∀ s ∈ S, MvPolynomial.pderiv s (MvPolynomial.monomial α (1 : ℝ)) = 0 :=
      fun s hs => pderiv_monomial_eq_zero (hα s hs) 1
    have hPaT : ∀ t ∈ T, polynomialPartialDerivative t (polyMulRight (a α) P) = 0 := fun t ht => by
      rw [polynomialPartialDerivative_polyMulRight, hPT t ht, map_zero]
    refine polynomialDirac_generalizedCKExtension hST hcov hS ?_ ?_ ?_
    · rw [blockDirac_polyScalarMul_of_pderiv_eq_zero hq, blockDirac_polyMulRight, hPD, map_zero, map_zero]
    · rw [blockEuler_polyScalarMul_of_pderiv_eq_zero hq, blockEuler_polyMulRight, hPE, map_smul,
        LinearMap.map_smul_of_tower]
    · exact blockDirac_iterate_polyScalarMul_eq_zero T (Nat.lt_succ_self _) 1 hPaT

/-- The terms are bounded by `K (C ‖z‖)^{|α|} ‖P(z)‖ ‖a_α‖`, `K` the bound of the product. -/
theorem norm_realize_generalizedCKPowerTerm_le {S T : Finset (Fin n)} (hS : 1 ≤ S.card) (k : ℕ)
    {P : CliffordPolynomial n} (hPT : ∀ t ∈ T, polynomialPartialDerivative t P = 0)
    (a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) (z : EuclideanPoint n) :
    ‖𝔈 (cliffordPolynomialRealize n (generalizedCKPowerTerm S T k P a α) z)‖ ≤
      (generalizedCKRadiusConst n T * ‖z‖) ^ α.degree *
        (‖cliffordMulCoord n‖ * ‖𝔈 (cliffordPolynomialRealize n P z)‖ * ‖𝔈 (a α)‖) := by
  have hPaT : ∀ t ∈ T, polynomialPartialDerivative t (polyMulRight (a α) P) = 0 := fun t ht => by
    rw [polynomialPartialDerivative_polyMulRight, hPT t ht, map_zero]
  refine (norm_realize_generalizedCKExtension_polyScalarMul_le hS k (norm_nonneg z)
    (fun i => (Real.norm_eq_abs (z i)).symm.le.trans (norm_le_pi_norm z i)) α hPaT).trans ?_
  rw [cliffordPolynomialRealize_polyMulRight]
  have := one_le_generalizedCKRadiusConst (n := n) T
  exact mul_le_mul_of_nonneg_left (norm_coord_mul_le _ _) (by positivity)

/-- **Theorem 5.1.1 for a power series** [DSS92, II.5.1, pp. 265–267]: for complementary blocks
`S`, `T`, `S` nonempty, `n ≥ 2`, `P` with `∂_{x_S} P = 0`, `E_S P = k P` and free of the variables of
`T`, and `A₀(y) = ∑_α y^α a_α` in the variables of `T` with `∑_α ‖a_α‖ r^{|α|} < ∞` for `r < R`, the
generalized CK extension `∑_α GCK(P y^α a_α)` is smooth and monogenic on `C ‖z‖ < R`, `C = generalizedCKRadiusConst n T`. -/
theorem generalizedCKPowerSeries_monogenic (hn : 2 ≤ n) {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hcov : S ∪ T = Finset.univ) (hS : S.Nonempty) {k : ℕ} {P : CliffordPolynomial n}
    (hPD : blockDirac S P = 0) (hPE : blockEuler S P = (k : ℝ) • P)
    (hPT : ∀ t ∈ T, polynomialPartialDerivative t P = 0)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n} (ha : ∀ α, a α ≠ 0 → ∀ s ∈ S, α s = 0)
    {R : ℝ≥0∞} (hsum : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun α => ‖𝔈 (a α)‖ * (r : ℝ) ^ α.degree) :
    CliffordContDiffOn 2 (generalizedCKPowerSeries S T k P a)
        {z | ENNReal.ofReal (generalizedCKRadiusConst n T * ‖z‖) < R} ∧
      Set.EqOn (smoothDirac (generalizedCKPowerSeries S T k P a)) 0
        {z | ENNReal.ofReal (generalizedCKRadiusConst n T * ‖z‖) < R} := by
  have hS1 : 1 ≤ S.card := Finset.card_pos.2 hS
  set C := generalizedCKRadiusConst n T
  have hC : 1 ≤ C := one_le_generalizedCKRadiusConst T
  set ρ : EuclideanPoint n → ℝ := fun z => C * ‖z‖
  have hρ : Continuous ρ := continuous_const.mul continuous_norm
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => by positivity
  set B : ℝ≥0 → Set (EuclideanPoint n) := fun r => {z | ρ z < r}
  have hΩ : {z | ENNReal.ofReal (ρ z) < R} = ⋃ r ∈ {r : ℝ≥0 | (r : ℝ≥0∞) < R}, B r := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, B]
    constructor
    · intro h
      obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
      exact ⟨r, h2, (ENNReal.ofReal_lt_coe_iff (hρ0 z)).1 h1⟩
    · rintro ⟨r, hr, hz⟩
      exact ((ENNReal.ofReal_lt_coe_iff (hρ0 z)).2 hz).trans hr
  have hBo : ∀ r, IsOpen (B r) := fun r => isOpen_lt hρ continuous_const
  have hopen : IsOpen {z | ENNReal.ofReal (ρ z) < R} := by
    rw [hΩ]; exact isOpen_biUnion fun r _ => hBo r
  -- partial sums are realized monogenic polynomials
  set Fs : Finset (Fin n →₀ ℕ) → EuclideanPoint n → EuclideanCliffordAlgebra n := fun s =>
    cliffordPolynomialRealize n (∑ α ∈ s, generalizedCKPowerTerm S T k P a α)
  have hFs : ∀ s, CliffordContDiffOn 2 (Fs s) {z | ENNReal.ofReal (ρ z) < R} ∧
      Set.EqOn (smoothDirac (Fs s)) 0 {z | ENNReal.ofReal (ρ z) < R} := fun s => by
    refine ⟨((cliffordPolynomialRealize_smooth _).cliffordContDiff 2).contDiffOn, fun z _ => ?_⟩
    have hD : polynomialDirac (∑ α ∈ s, generalizedCKPowerTerm S T k P a α) = 0 := by
      rw [← polynomialDiracLinearMap_apply, map_sum]
      exact Finset.sum_eq_zero fun α _ => by
        rw [polynomialDiracLinearMap_apply]
        exact polynomialDirac_generalizedCKPowerTerm hST hcov hS hPD hPE hPT ha α
    change smoothDirac (cliffordPolynomialRealize n _) z = 0
    rw [smoothDirac_cliffordPolynomialRealize, hD, map_zero]; rfl
  -- locally uniform convergence in coordinates
  have hconv : TendstoLocallyUniformlyOn (fun s => cliffordCoordinates (Fs s))
      (cliffordCoordinates (generalizedCKPowerSeries S T k P a)) atTop
          {z | ENNReal.ofReal (ρ z) < R} := by
    rw [hΩ]
    refine tendstoLocallyUniformlyOn_biUnion (fun r _ => hBo r) fun r hr => ?_
    have hCpos : (0 : ℝ) < C := by linarith
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanPoint n) (r / C)).exists_bound_of_continuousOn
      ((cliffordPolynomialRealize_smooth P).continuous.continuousOn)
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have hT := tendstoUniformlyOn_tsum (((hsum r hr).mul_left (‖cliffordMulCoord n‖ * max M 0)))
      (f := fun α z => 𝔈 (cliffordPolynomialRealize n (generalizedCKPowerTerm S T k P a α) z))
          (s := B r)
      fun α z hz => by
        refine (norm_realize_generalizedCKPowerTerm_le hS1 k hPT a α z).trans ?_
        have hzr : C * ‖z‖ ≤ r := le_of_lt hz
        have hzb : z ∈ Metric.closedBall (0 : EuclideanPoint n) (r / C) := by
          rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hCpos, mul_comm]; exact hzr
        have hPz : ‖𝔈 (cliffordPolynomialRealize n P z)‖ ≤ max M 0 := (hM z hzb).trans (le_max_left _ _)
        calc (C * ‖z‖) ^ α.degree * (‖cliffordMulCoord n‖ * ‖𝔈 (cliffordPolynomialRealize n P z)‖ *
              ‖𝔈 (a α)‖)
            ≤ (r : ℝ) ^ α.degree * (‖cliffordMulCoord n‖ * max M 0 * ‖𝔈 (a α)‖) := by
              gcongr
          _ = _ := by ring
    refine hT.tendstoLocallyUniformlyOn.congr_right ?_ |>.congr ?_
    · intro z _
      simp [generalizedCKPowerSeries, cliffordCoordinates_apply]
    · intro s z _
      simp [Fs, cliffordCoordinates_apply, map_sum]
  -- Weierstrass
  set e := euclideanSpaceEquiv n
  refine smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn hn hopen (l := atTop)
    (Eventually.of_forall hFs) ?_
  exact hconv.comp e (fun v hv => hv) e.continuous.continuousOn

end CliffordAnalysis

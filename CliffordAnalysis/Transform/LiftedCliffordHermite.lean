/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.LiftedHermiteVector
public import CliffordAnalysis.Transform.TwoIndexCliffordMorletWavelet
public import CliffordAnalysis.Transform.CliffordJacobiPolynomial

/-!
# The (generalized) lifted Clifford–Hermite polynomials

[BDeSDeSS08, §§7.1, 8.1]: the CK extension of `xˡ e^{−|x|²/2} P_k(x)`, `P_k` an inner spherical monogenic of degree
`k`, generates the **generalized lifted Clifford–Hermite polynomials** `H*_{s,ℓ,k}`,

`H*_{s,ℓ,k}(x) P_k(x) = (−1)^s e^{|x|²/2} ∂^s [xˡ e^{−|x|²/2} P_k(x)]` [BDeSDeSS08, (6)],

real polynomials in the vector variable (`liftedCliffordHermite m k ℓ s x`, with the coefficients of
`liftedHermiteVector (m + 2k) ℓ s`); `k = 0`, `P_0 = 1` gives the lifted polynomials `H*_{s,ℓ}` of §7.1.

* `vecPolyAct_liftedHermiteVector` — `H*_{s,ℓ,k} P_k = H_s(xˡ P_k)`, the Clifford–Hermite operator `(x − ∂)^s` of
  [DSS92] applied to `xˡ P_k`, whence the Rodrigues formula (`liftedCliffordHermite_mul_eq_rodrigues`) and the
  recurrence (7) (`liftedCliffordHermite_succ_mul`);
* `liftedCliffordHermite_succ_of_even`, `liftedCliffordHermite_succ_of_odd` — [BDeSDeSS08, Proposition 2];
* `liftedCliffordHermite_zero_left` — `H*_{s,0,k} P_k = H_{s,k} P_k`; `twoIndexHermite_zero_snd` —
  `H_{k,ℓ}(x, 0) = (−i)^ℓ H*_{k,ℓ}(x)` [BDeSDeSS08, Remark 4].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔖" => smoothDiracWeylC m

variable (m) in
/-- **The generalized lifted Clifford–Hermite polynomial** `H*_{s,ℓ,k}(x)` [BDeSDeSS08, §8.1]; `k = 0` gives the
lifted polynomial `H*_{s,ℓ}(x)` of §7.1. -/
def liftedCliffordHermite (k ℓ s : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  Polynomial.aeval (ιₘ x) (liftedHermiteVector ((m : ℝ) + 2 * k) ℓ s)

/-- `xˡ P_k(x)` is the realization of `vecPolyAct Xˡ P_k`. -/
theorem realize_vecPolyAct_X_pow (M : CliffordPolynomial m) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (vecPolyAct (X ^ ℓ) M) x = ιₘ x ^ ℓ * cliffordPolynomialRealize m M x := by
  rw [cliffordPolynomialRealize_vecPolyAct, map_pow, aeval_X]

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial m} (hM : M ∈ homogeneousCliffordSubmodule m k)
  (hmono : PolynomialMonogenic M)
include hM hmono

/-- **`H*_{s,ℓ,k} P_k = H_s(xˡ P_k)`**: the generalized lifted polynomials are the Clifford–Hermite operator
`(x − ∂)^s` applied to `xˡ P_k`. -/
theorem vecPolyAct_liftedHermiteVector (ℓ s : ℕ) :
    vecPolyAct (liftedHermiteVector ((m : ℝ) + 2 * k) ℓ s) M = cliffordHermite s (vecPolyAct (X ^ ℓ) M) := by
  induction s with
  | zero => rw [liftedHermiteVector_zero, cliffordHermite_zero]
  | succ s ih =>
    rw [liftedHermiteVector_succ, vecPolyAct_sub, vecPolyAct_X_mul, ← polynomialDirac_vecPolyAct hM hmono, ih,
      cliffordHermite_succ]

/-- `H*_{s,ℓ,k}(x) P_k(x)` is the realization of `H_s(xˡ P_k)`. -/
theorem liftedCliffordHermite_mul_realize (ℓ s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m M x =
      cliffordPolynomialRealize m (cliffordHermite s (vecPolyAct (X ^ ℓ) M)) x := by
  rw [← vecPolyAct_liftedHermiteVector hM hmono, cliffordPolynomialRealize_vecPolyAct]
  rfl

/-- **The Rodrigues formula** [BDeSDeSS08, (6)]:
`H*_{s,ℓ,k}(x) P_k(x) = (−1)^s e^{|x|²/2} ∂^s [xˡ e^{−|x|²/2} P_k(x)]`. -/
theorem liftedCliffordHermite_mul_eq_rodrigues (ℓ s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m M x =
      ((-1 : ℝ) ^ s * Real.exp (euclideanNormSq x / 2)) •
        smoothDirac^[s] (fun y => Real.exp (-euclideanNormSq y / 2) • (ιₘ y ^ ℓ * cliffordPolynomialRealize m M y)) x := by
  have hf : (fun y => Real.exp (-euclideanNormSq y / 2) • cliffordPolynomialRealize m (vecPolyAct (X ^ ℓ) M) y) =
      fun y => Real.exp (-euclideanNormSq y / 2) • (ιₘ y ^ ℓ * cliffordPolynomialRealize m M y) :=
    funext fun y => by rw [realize_vecPolyAct_X_pow]
  rw [liftedCliffordHermite_mul_realize hM hmono, cliffordPolynomialRealize_cliffordHermite_eq_rodrigues, hf,
    iterate_neg_smoothDirac, Pi.smul_apply, smul_smul, mul_comm]

/-- **The recurrence relation** [BDeSDeSS08, (7)]:
`H*_{s+1,ℓ,k}(x) P_k(x) = (x − ∂)[H*_{s,ℓ,k}(x) P_k(x)]`. -/
theorem liftedCliffordHermite_succ_mul (ℓ s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ (s + 1) x * cliffordPolynomialRealize m M x =
      ιₘ x * (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m M x) -
        smoothDirac (fun y => liftedCliffordHermite m k ℓ s y * cliffordPolynomialRealize m M y) x := by
  have hf : (fun y => liftedCliffordHermite m k ℓ s y * cliffordPolynomialRealize m M y) =
      cliffordPolynomialRealize m (cliffordHermite s (vecPolyAct (X ^ ℓ) M)) :=
    funext (liftedCliffordHermite_mul_realize hM hmono ℓ s)
  rw [hf, smoothDirac_cliffordPolynomialRealize, liftedCliffordHermite_mul_realize hM hmono,
    liftedCliffordHermite_mul_realize hM hmono, cliffordHermite_succ, map_sub, Pi.sub_apply,
    cliffordPolynomialRealize_polynomialPosition]
  rfl

/-- `H*_{s,0,k} P_k = H_{s,k} P_k`: for `ℓ = 0` the generalized Clifford–Hermite polynomials of [BS01b]. -/
theorem liftedCliffordHermite_zero_left (s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k 0 s x * cliffordPolynomialRealize m M x =
      cliffordHermiteRadial m k s x * cliffordPolynomialRealize m M x := by
  rw [liftedCliffordHermite_mul_realize hM hmono, cliffordHermiteRadial_mul_realize hM hmono, pow_zero,
    vecPolyAct_one]

/-- **The fundamental formula** [BDeSDeSS08, §2]: `∂[xˢ P_k] = −s xˢ⁻¹ P_k` for even `s`,
`−(s + 2k + m − 1) xˢ⁻¹ P_k` for odd `s`. -/
theorem realize_polynomialDirac_vecPolyAct_X_pow (s : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialDirac (vecPolyAct (X ^ s) M)) x =
      -(vectorDiracConstant ((m : ℝ) + 2 * k) s • (ιₘ x ^ (s - 1) * cliffordPolynomialRealize m M x)) := by
  rw [polynomialDirac_vecPolyAct hM hmono, cliffordPolynomialRealize_vecPolyAct, vectorDirac_X_pow', map_neg,
    aeval_ι_C_mul_X_pow, neg_mul, smul_mul_assoc]

end Monogenic

/-- `H*_{s,0} = H_s` [BDeSDeSS08, Remark 4]. -/
theorem liftedCliffordHermite_zero_zero (s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m 0 0 s x = cliffordHermiteRadial m 0 s x := by
  have h := liftedCliffordHermite_zero_left (m := m) ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one s x
  simpa [cliffordPolynomialRealize_ofClifford_one] using h

/-- **The Rodrigues formula of the lifted polynomials** [BDeSDeSS08, §7.1]:
`H*_{s,ℓ}(x) = (−1)^s e^{|x|²/2} ∂^s [xˡ e^{−|x|²/2}]`. -/
theorem liftedCliffordHermite_eq_rodrigues (ℓ s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m 0 ℓ s x = ((-1 : ℝ) ^ s * Real.exp (euclideanNormSq x / 2)) •
      smoothDirac^[s] (fun y => Real.exp (-euclideanNormSq y / 2) • ιₘ y ^ ℓ) x := by
  have h := liftedCliffordHermite_mul_eq_rodrigues (m := m) ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ℓ s x
  simpa [cliffordPolynomialRealize_ofClifford_one] using h

/-! ## Proposition 2 -/

/-- **[BDeSDeSS08, Proposition 2 A)]**: for `s + ℓ` even, `H*_{s+1,ℓ,k}(x) = (x − ∂)[H*_{s,ℓ,k}(x)]`. -/
theorem liftedCliffordHermite_succ_of_even (k ℓ : ℕ) {s : ℕ} (hs : Even (s + ℓ)) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ (s + 1) x =
      ιₘ x * liftedCliffordHermite m k ℓ s x - smoothDirac (liftedCliffordHermite m k ℓ s) x := by
  rw [show liftedCliffordHermite m k ℓ s = fun y => Polynomial.aeval (ιₘ y)
    (liftedHermiteVector ((m : ℝ) + 2 * k) ℓ s) from rfl, smoothDirac_aeval_ι]
  rw [liftedCliffordHermite, liftedHermiteVector_succ_of_even _ (m : ℝ) ℓ hs, map_sub, map_mul, aeval_X]

/-- **[BDeSDeSS08, Proposition 2 B)]**: for `s + ℓ` odd and `x ≠ 0`,
`H*_{s+1,ℓ,k}(x) = (x − ∂)[H*_{s,ℓ,k}(x)] − 2k (x/|x|²) H*_{s,ℓ,k}(x)`. -/
theorem liftedCliffordHermite_succ_of_odd (k ℓ : ℕ) {s : ℕ} (hs : Odd (s + ℓ)) {x : EuclideanPoint m}
    (hx : euclideanNormSq x ≠ 0) :
    liftedCliffordHermite m k ℓ (s + 1) x =
      ιₘ x * liftedCliffordHermite m k ℓ s x - smoothDirac (liftedCliffordHermite m k ℓ s) x -
        (2 * (k : ℝ)) • (((euclideanNormSq x)⁻¹ • ιₘ x) * liftedCliffordHermite m k ℓ s x) := by
  set G := liftedHermiteVector ((m : ℝ) + 2 * k) ℓ s with hG
  have hodd : ∀ j, Even j → G.coeff j = 0 := fun j hj =>
    coeff_liftedHermiteVector_parity _ ℓ (by rw [add_assoc]; exact hj.add_odd hs)
  have hD : smoothDirac (liftedCliffordHermite m k ℓ s) x = Polynomial.aeval (ιₘ x) (vectorDirac (m : ℝ) G) := by
    rw [show liftedCliffordHermite m k ℓ s = fun y => Polynomial.aeval (ιₘ y) G from rfl, smoothDirac_aeval_ι]
  have hdiv : Polynomial.aeval (ιₘ x) (divX G) = -((euclideanNormSq x)⁻¹ • (ιₘ x * Polynomial.aeval (ιₘ x) G)) := by
    have h1 := congrArg (Polynomial.aeval (ιₘ x)) (X_mul_eq_X_sq_mul_divX (hodd 0 ⟨0, rfl⟩))
    simp only [map_mul, aeval_X, pow_two] at h1
    rw [ι_mul_ι_self x, smul_mul_assoc, one_mul] at h1
    rw [h1, smul_smul, show (euclideanNormSq x)⁻¹ * -euclideanNormSq x = -1 by field_simp, neg_one_smul, neg_neg]
  rw [liftedCliffordHermite, show ((m : ℝ) + 2 * k) = (m : ℝ) + 2 * k from rfl,
    liftedHermiteVector_succ_of_odd (m : ℝ) (2 * k) ℓ hs, map_add, map_sub, map_mul, aeval_X, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, hdiv, hD]
  rw [show liftedCliffordHermite m k ℓ s x = Polynomial.aeval (ιₘ x) G from rfl, ← hG]
  simp only [smul_mul_assoc, one_mul, smul_neg]
  abel

/-! ## The examples -/

/-- **`H*_{0,ℓ,k}(x) = xˡ`, `H*_{1,ℓ,k}(x) = x^{ℓ+1} + C_{ℓ,k} x^{ℓ−1}`** [BDeSDeSS08, §§7.1, 8.1], with `C_{j,k} = j`
for even `j`, `j + m + 2k − 1` for odd `j` and the coefficients of negative powers zero. -/
theorem liftedCliffordHermite_zero_one (k ℓ : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ 0 x = ιₘ x ^ ℓ ∧
      liftedCliffordHermite m k ℓ 1 x =
        ιₘ x ^ (ℓ + 1) + vectorDiracConstant ((m : ℝ) + 2 * k) ℓ • ιₘ x ^ (ℓ - 1) := by
  refine ⟨by rw [liftedCliffordHermite, liftedHermiteVector_zero, map_pow, aeval_X], ?_⟩
  rw [liftedCliffordHermite, liftedHermiteVector_one, map_add, aeval_ι_C_mul_X_pow, map_pow, aeval_X]

/-- **`H*_{2,ℓ,k}(x) = x^{ℓ+2} + (C_ℓ + C_{ℓ+1}) xˡ + C_ℓ C_{ℓ−1} x^{ℓ−2}`** [BDeSDeSS08, §§7.1, 8.1]. -/
theorem liftedCliffordHermite_two (k ℓ : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ 2 x = ιₘ x ^ (ℓ + 2) +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ + vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ + 1)) • ιₘ x ^ ℓ +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ * vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ - 1)) • ιₘ x ^ (ℓ - 2) := by
  rw [liftedCliffordHermite, liftedHermiteVector_two, map_add, map_add, aeval_ι_C_mul_X_pow, aeval_ι_C_mul_X_pow,
    map_pow, aeval_X]

/-- **`H*_{3,ℓ,k}(x) = x^{ℓ+3} + (C_ℓ + C_{ℓ+1} + C_{ℓ+2}) x^{ℓ+1} + C_ℓ(C_{ℓ−1} + C_ℓ + C_{ℓ+1}) x^{ℓ−1}
+ C_ℓ C_{ℓ−1} C_{ℓ−2} x^{ℓ−3}`** [BDeSDeSS08, §§7.1, 8.1]. -/
theorem liftedCliffordHermite_three (k ℓ : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ 3 x = ιₘ x ^ (ℓ + 3) +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ + vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ + 1) +
        vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ + 2)) • ιₘ x ^ (ℓ + 1) +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ * (vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ - 1) +
        vectorDiracConstant ((m : ℝ) + 2 * k) ℓ + vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ + 1))) • ιₘ x ^ (ℓ - 1) +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ * vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ - 1) *
        vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ - 2)) • ιₘ x ^ (ℓ - 3) := by
  rw [liftedCliffordHermite, liftedHermiteVector_three, map_add, map_add, map_add, aeval_ι_C_mul_X_pow,
    aeval_ι_C_mul_X_pow, aeval_ι_C_mul_X_pow, map_pow, aeval_X]

/-! ## Scalar and vector values -/

/-- A real polynomial with only powers of the parity `e` is `c xᵉ` in the vector variable. -/
theorem exists_aeval_ι_eq_smul_pow {p : ℝ[X]} {e : ℕ} (he : e < 2) (hp : ∀ j, j % 2 ≠ e → p.coeff j = 0)
    (x : EuclideanPoint m) : ∃ c : ℝ, Polynomial.aeval (ιₘ x) p = c • ιₘ x ^ e := by
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * (-euclideanNormSq x) ^ (j / 2), ?_⟩
  rw [aeval_eq_sum_range, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j % 2 = e
  · rw [← Nat.div_add_mod j 2, hj, ι_pow_two_mul_add, smul_smul, show (2 * (j / 2) + e) / 2 = j / 2 by omega]
  · rw [hp j hj, zero_smul, zero_mul, zero_smul]

/-- **`H*_{s,ℓ,k}(x)` is scalar valued for `s + ℓ` even and vector valued for `s + ℓ` odd** [BDeSDeSS08, §§7.1, 8.1]:
`H*_{s,ℓ,k}(x) = c x^{(s+ℓ) mod 2}` with `c` real. -/
theorem exists_liftedCliffordHermite_eq_smul (k ℓ s : ℕ) (x : EuclideanPoint m) :
    ∃ c : ℝ, liftedCliffordHermite m k ℓ s x = c • ιₘ x ^ ((s + ℓ) % 2) :=
  exists_aeval_ι_eq_smul_pow (Nat.mod_lt _ two_pos) (fun j hj => coeff_liftedHermiteVector_parity _ ℓ (by
    rw [Nat.odd_iff]; omega)) x

/-- **`H*_{s,ℓ,k}(−x) = (−1)^{s+ℓ} H*_{s,ℓ,k}(x)`**: only even powers for `s + ℓ` even, only odd ones for `s + ℓ` odd. -/
theorem liftedCliffordHermite_neg (k ℓ s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ s (-x) = ((-1 : ℝ) ^ (s + ℓ)) • liftedCliffordHermite m k ℓ s x := by
  rw [liftedCliffordHermite, liftedCliffordHermite, map_neg, aeval_eq_sum_range, aeval_eq_sum_range,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd (j + s + ℓ) with h | h
  · have hmod : j % 2 = (s + ℓ) % 2 := by
      rw [add_assoc] at h
      have := Nat.even_add.1 h
      rcases Nat.even_or_odd j with hj | hj
      · rw [Nat.even_iff.1 hj, Nat.even_iff.1 (this.1 hj)]
      · have hs : ¬ Even (s + ℓ) := fun hs => (Nat.not_even_iff_odd.2 hj) (this.2 hs)
        rw [Nat.odd_iff.1 hj, Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hs)]
    rw [← neg_one_smul ℝ (ιₘ x), _root_.smul_pow, smul_comm, neg_one_pow_eq_pow_mod_two, hmod,
      ← neg_one_pow_eq_pow_mod_two]
  · rw [coeff_liftedHermiteVector_parity _ ℓ h, zero_smul, zero_smul, smul_zero]

/-! ## Remark 4: the two-index polynomials at `t = 0` -/

theorem cliffordSmooth_aeval_ι (p : ℝ[X]) : CliffordSmooth fun x : EuclideanPoint m => Polynomial.aeval (ιₘ x) p := by
  have h : (fun x : EuclideanPoint m => Polynomial.aeval (ιₘ x) p) =
      cliffordPolynomialRealize m (vecPolyAct p (CliffordPolynomial.ofClifford 1)) := funext fun x => by
    rw [cliffordPolynomialRealize_vecPolyAct, cliffordPolynomialRealize_ofClifford_one, mul_one]
  rw [h]; exact cliffordPolynomialRealize_smooth _

/-- `(x − ∂)^k [xˡ]` at `t = 0` is `H*_{k,ℓ}(x)`. -/
theorem twoIndexCreation_zero_pow_apply (k ℓ : ℕ) :
    (((twoIndexCreation m 0 ^ k) (((𝔖).pos ^ ℓ) (smoothOneC m))) : E → V) =
      cliffordCFun (liftedCliffordHermite m 0 ℓ k) := by
  induction k with
  | zero =>
    funext x
    rw [pow_zero, one_apply_eq_self, pos_pow_smoothOneC_apply, cliffordCFun_apply, liftedCliffordHermite,
      liftedHermiteVector_zero, Polynomial.aeval_X_pow]
  | succ k ih =>
    funext x
    have hd : diracC m (((twoIndexCreation m 0 ^ k) (((𝔖).pos ^ ℓ) (smoothOneC m))) : E → V) x =
        cliffordCFun (smoothDirac (liftedCliffordHermite m 0 ℓ k)) x := by
      rw [ih]
      exact congrFun (diracC_cliffordCFun (cliffordSmooth_aeval_ι (m := m)
        (liftedHermiteVector ((m : ℝ) + 2 * (0 : ℕ)) ℓ k))) x
    rw [pow_succ', mul_apply_eq_comp]
    generalize (twoIndexCreation m 0 ^ k) (((𝔖).pos ^ ℓ) (smoothOneC m)) = G at ih hd ⊢
    simp only [twoIndexCreation, LinearMap.sub_apply, smoothVecMulC_zero, LinearMap.zero_apply, smul_zero, sub_zero,
      cliffordSmoothFun.sub_apply]
    rw [smoothDiracWeylC_pos_apply', smoothDiracWeylC_dirac_apply', hd, congrFun ih x, cliffordCFun_apply,
      cliffordCFun_apply, cliffordCFun_apply, cliffordVecCL_apply, euclideanVec, cliffordCoordMul_cliffordC,
      ← map_sub]
    congr 1
    rw [show liftedCliffordHermite m 0 ℓ k = fun y => Polynomial.aeval (ιₘ y)
      (liftedHermiteVector ((m : ℝ) + 2 * (0 : ℕ)) ℓ k) from rfl, smoothDirac_aeval_ι, liftedCliffordHermite,
      liftedHermiteVector_succ]
    simp

/-- **[BDeSDeSS08, Remark 4]**: `H_{k,ℓ}(x, 0) = (−i)^ℓ H*_{k,ℓ}(x)`. -/
theorem twoIndexHermite_zero_snd (k ℓ : ℕ) (x : E) :
    twoIndexHermite m k ℓ x 0 = (-Complex.I) ^ ℓ • cliffordC m (liftedCliffordHermite m 0 ℓ k (WithLp.ofLp x)) := by
  rw [twoIndexHermite, twoIndexHermiteSmooth, map_smul, cliffordSmoothFun.smul_apply,
    congrFun (twoIndexCreation_zero_pow_apply k ℓ) x, cliffordCFun_apply]

/-! ## The CK extension -/

theorem analyticAt_exp_neg_half_euclideanNormSq (y : EuclideanPoint m) :
    AnalyticAt ℝ (fun x : EuclideanPoint m => Real.exp (-euclideanNormSq x / 2)) y :=
  analyticAt_rexp.comp (((analyticAt_euclideanNormSq y).neg).div analyticAt_const two_ne_zero)

/-- **The CK extension of `xˡ e^{−|x|²/2} P_k(x)`** [BDeSDeSS08, §§7.1, 8.1]: monogenic on an `x₀`-normal
neighbourhood of `ℝᵐ`, with `G*(x₀, x) = e^{−|x|²/2} ∑ₛ x₀ˢ/s! H*_{s,ℓ,k}(x) P_k(x)` near each `(0, x)`, in
coordinates, `m ≥ 1`. -/
theorem exists_lifted_ckExtension (hm : m ≠ 0) {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (ℓ : ℕ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = Real.exp (-euclideanNormSq x / 2) • (ιₘ x ^ ℓ * cliffordPolynomialRealize m M x)) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun s : ℕ => (t ^ s / s.factorial) • euclideanCliffordCoordinateEquiv m
              (Real.exp (-euclideanNormSq x / 2) • (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m M x)))
            (euclideanCliffordCoordinateEquiv m (F (t, x))) := by
  set f : EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun x => Real.exp (-euclideanNormSq x / 2) • cliffordPolynomialRealize m (vecPolyAct (X ^ ℓ) M) x with hf
  have han : ∀ y ∈ (Set.univ : Set (EuclideanPoint m)), HasMultiPowerSeriesAt f y := fun y _ =>
    hasMultiPowerSeriesAt_of_analyticAt (by
      simp only [hf, map_smul]
      exact (analyticAt_exp_neg_half_euclideanNormSq y).smul (analyticAt_cliffordCoordinates_realize _ y))
  obtain ⟨U, hU, F, hF, hF0⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm isOpen_univ han
  refine ⟨U, hU, F, hF, fun x => by rw [hF0 x trivial]; simp only [hf, realize_vecPolyAct_X_pow], fun x => ?_⟩
  obtain ⟨r, hr, h⟩ := hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU.1 hF isOpen_univ
    (fun y _ => hF0 y trivial) (Set.mem_univ x) (hU.2.1 x trivial)
  refine ⟨r, hr, fun t ht => ?_⟩
  have e' : ∀ s : ℕ, (fun g => -smoothDirac g)^[s] f x =
      Real.exp (-euclideanNormSq x / 2) • (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m M x) := by
    intro s
    rw [hf, ← show (fun x => gaussian x • cliffordPolynomialRealize m (vecPolyAct (X ^ ℓ) M) x) =
      fun x => Real.exp (-euclideanNormSq x / 2) • cliffordPolynomialRealize m (vecPolyAct (X ^ ℓ) M) x from rfl,
      ← gaussian_smul_realize_cliffordHermite, liftedCliffordHermite_mul_realize hM hmono]
    rfl
  simpa only [e'] using h t ht

/-! ## The orthogonality relations -/

theorem hermiteInner_sum_smul_left' {ι : Type*} (t : Finset ι) (a : ι → ℝ) (A : ι → CliffordPolynomial m)
    (B : CliffordPolynomial m) :
    hermiteInner (∑ i ∈ t, a i • A i) B = ∑ i ∈ t, a i • hermiteInner (A i) B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hermiteInner_zero_left]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hermiteInner_add_left, ih, hermiteInner_smul_left]

theorem hermiteInner_sum_smul_right' {ι : Type*} (t : Finset ι) (a : ι → ℝ) (A : CliffordPolynomial m)
    (B : ι → CliffordPolynomial m) :
    hermiteInner A (∑ i ∈ t, a i • B i) = ∑ i ∈ t, a i • hermiteInner A (B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hermiteInner_zero_right]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hermiteInner_add_right, ih, hermiteInner_smul_right]

theorem cliffordHermite_cliffordHermite (s j : ℕ) (P : CliffordPolynomial m) :
    cliffordHermite s (cliffordHermite j P) = cliffordHermite (s + j) P := by
  rw [cliffordHermite, cliffordHermite, cliffordHermite, ← mul_apply_eq_comp, ← pow_add]

/-- **The expansion `H*_{s,ℓ,k} P_k = ∑_{j ≤ ℓ} a_j H_{s+j,k} P_k`** in the generalized Clifford–Hermite polynomials,
`xˡ = ∑_{j ≤ ℓ} a_j h_j` in the vector variable of `ℝ^{m+2k}`. -/
theorem exists_cliffordHermite_vecPolyAct_X_pow_eq_sum (k ℓ : ℕ) :
    ∃ a : ℕ → ℝ, ∀ M : CliffordPolynomial m, M ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic M →
      ∀ s, cliffordHermite s (vecPolyAct (X ^ ℓ) M) = ∑ j ∈ Finset.range (ℓ + 1), a j • cliffordHermite (s + j) M := by
  obtain ⟨a, -, ha⟩ := exists_aeval_eq_sum_cliffordHermite (n := m) k ℓ (X ^ ℓ) (natDegree_X_pow_le ℓ)
  refine ⟨a, fun M hM hmono s => ?_⟩
  rw [show vecPolyAct (X ^ ℓ) M = Polynomial.aeval (polynomialPositionLinearMap (n := m)) (X ^ ℓ) M from rfl,
    ha M hM hmono, cliffordHermite, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← cliffordHermite, cliffordHermite_cliffordHermite]

/-- The integral of [BDeSDeSS08, Theorem 3] as the Gaussian pairing of the polynomials `H_s(xˡ P_k)`. -/
theorem cliffordIntegral_lifted_eq_hermiteInner {k k' : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k') (hQm : PolynomialMonogenic Q) (ℓ s s' : ℕ) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m P x) *
        (liftedCliffordHermite m k' ℓ s' x * cliffordPolynomialRealize m Q x))) =
      hermiteInner (cliffordHermite s (vecPolyAct (X ^ ℓ) P)) (cliffordHermite s' (vecPolyAct (X ^ ℓ) Q)) := by
  simp_rw [liftedCliffordHermite_mul_realize hP hPm, liftedCliffordHermite_mul_realize hQ hQm]
  rfl

/-- **[BDeSDeSS08, Theorem 3 (i), (iii)]**: for `P ∈ M_k`, `Q ∈ M_{k'}`,
`∫ (H*_{s,ℓ,k} P)† H*_{s',ℓ,k'} Q e^{−|x|²/2} dV(x) = 0` when `k ≠ k'`, `s' > s + ℓ` or `s > s' + ℓ`. -/
theorem cliffordIntegral_lifted_eq_zero {k k' : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k') (hQm : PolynomialMonogenic Q) {ℓ s s' : ℕ}
    (h : k ≠ k' ∨ s + ℓ < s' ∨ s' + ℓ < s) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m P x) *
        (liftedCliffordHermite m k' ℓ s' x * cliffordPolynomialRealize m Q x))) = 0 := by
  rw [cliffordIntegral_lifted_eq_hermiteInner hP hPm hQ hQm]
  obtain ⟨a, ha⟩ := exists_cliffordHermite_vecPolyAct_X_pow_eq_sum (m := m) k ℓ
  obtain ⟨b, hb⟩ := exists_cliffordHermite_vecPolyAct_X_pow_eq_sum (m := m) k' ℓ
  rw [ha P hP hPm, hb Q hQ hQm, hermiteInner_sum_smul_left']
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hermiteInner_sum_smul_right', Finset.sum_eq_zero fun j' hj' => ?_, smul_zero]
  rw [Finset.mem_range] at hj hj'
  rw [hermiteInner_cliffordHermite_eq_zero hP hPm hQ hQm (by omega), smul_zero]

/-- `∫ F(−x) = ∫ F(x)` on `ℝᵐ`. -/
theorem cliffordIntegral_comp_neg (F : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    cliffordIntegral (fun x => F (-x)) = cliffordIntegral F := by
  rw [cliffordIntegral, cliffordIntegral, integral_neg_eq_self (fun x => euclideanCliffordCoordinateEquiv m (F x))]

/-- An odd integrand has integral zero. -/
theorem cliffordIntegral_eq_zero_of_odd {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : ∀ x, F (-x) = -F x) : cliffordIntegral F = 0 := by
  have h := cliffordIntegral_comp_neg F
  simp_rw [hF] at h
  have h2 : cliffordIntegral (fun x => -F x) = -cliffordIntegral F := by
    rw [cliffordIntegral, cliffordIntegral]; simp [integral_neg]
  rw [h2] at h
  have h3 : (2 : ℝ) • cliffordIntegral F = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- **[BDeSDeSS08, Theorem 3 (ii)]**: for `s` and `s'` of different parity the integral vanishes. -/
theorem cliffordIntegral_lifted_eq_zero_of_odd {k k' : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k') (hQm : PolynomialMonogenic Q) {ℓ s s' : ℕ}
    (h : Odd (s + s')) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m P x) *
        (liftedCliffordHermite m k' ℓ s' x * cliffordPolynomialRealize m Q x))) = 0 := by
  by_cases hk : k = k'
  · subst hk
    refine cliffordIntegral_eq_zero_of_odd fun x => ?_
    have hPn : cliffordPolynomialRealize m P (-x) = ((-1 : ℝ) ^ k) • cliffordPolynomialRealize m P x := by
      rw [← neg_one_smul ℝ x, cliffordPolynomialRealize_smul_of_mem_homogeneous hP]
    have hQn : cliffordPolynomialRealize m Q (-x) = ((-1 : ℝ) ^ k) • cliffordPolynomialRealize m Q x := by
      rw [← neg_one_smul ℝ x, cliffordPolynomialRealize_smul_of_mem_homogeneous hQ]
    have e : ((-1 : ℝ) ^ (s + ℓ + k)) * (-1) ^ (s' + ℓ + k) = -1 := by
      rw [← pow_add, show s + ℓ + k + (s' + ℓ + k) = (s + s') + 2 * (ℓ + k) by ring, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one, h.neg_one_pow]
    rw [euclideanNormSq_neg, liftedCliffordHermite_neg, liftedCliffordHermite_neg, hPn, hQn, smul_mul_smul_comm,
      smul_mul_smul_comm, map_smul, smul_mul_smul_comm, ← pow_add, ← pow_add, e, neg_one_smul, smul_neg]
  · exact cliffordIntegral_lifted_eq_zero hP hPm hQ hQm (Or.inl hk)

/-- **[BDeSDeSS08, Theorem 2]**: `∫ (H*_{s,ℓ})† H*_{s',ℓ} e^{−|x|²/2} dV = 0` when `s` and `s'` have different
parity or `s' > s + ℓ`. -/
theorem cliffordIntegral_liftedCliffordHermite_eq_zero {ℓ s s' : ℕ} (h : Odd (s + s') ∨ s + ℓ < s') :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m 0 ℓ s x) * liftedCliffordHermite m 0 ℓ s' x)) = 0 := by
  have hP := ofClifford_one_mem_homogeneousCliffordSubmodule (m := m)
  have hPm := polynomialMonogenic_ofClifford_one (m := m)
  have H : cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m 0 ℓ s x * cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x) *
        (liftedCliffordHermite m 0 ℓ s' x * cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x))) = 0 := by
    rcases h with h | h
    · exact cliffordIntegral_lifted_eq_zero_of_odd hP hPm hP hPm h
    · exact cliffordIntegral_lifted_eq_zero hP hPm hP hPm (Or.inr (Or.inl h))
  simpa only [cliffordPolynomialRealize_ofClifford_one, mul_one] using H

/-- `⟨P, (x − ∂) Q⟩ = −⟨∂P, Q⟩` for the Gaussian pairing. -/
theorem hermiteInner_cliffordHermite_succ_right (P Q : CliffordPolynomial m) (s : ℕ) :
    hermiteInner P (cliffordHermite (s + 1) Q) = -hermiteInner (polynomialDirac P) (cliffordHermite s Q) := by
  rw [← cliffordConj_hermiteInner, cliffordHermite_succ, ← neg_sub, hermiteInner_neg_left,
    hermiteInner_dirac_sub_position, map_neg, cliffordConj_hermiteInner]

/-- `(x^{2u})† x^{2u+2} = −|x|^{4u+2}`. -/
theorem cliffordConj_ι_pow_two_mul_mul_ι_pow (x : EuclideanPoint m) (u : ℕ) :
    cliffordConj (ιₘ x ^ (2 * u)) * ιₘ x ^ (2 * (u + 1)) =
      -(euclideanNormSq x ^ (2 * u + 1)) • (1 : EuclideanCliffordAlgebra m) := by
  rw [cliffordConj_pow, cliffordConj_ι, (even_two_mul u).neg_pow, ← pow_add,
    show 2 * u + 2 * (u + 1) = 2 * (2 * u + 1) by ring, pow_mul, sq, ι_mul_ι_self, _root_.smul_pow, one_pow,
    (odd_two_mul_add_one u).neg_pow]

/-- **[BDeSDeSS08, §7.1, p. 14], corrected**: for `t ≥ 1`,
`∫ (H*_{0,2t})† H*_{2,2t} e^{−|x|²/2} dV = −2t(2t + m − 2) ∫ |x|^{4t−2} e^{−|x|²/2} dV`. -/
theorem cliffordIntegral_liftedCliffordHermite_zero_two {t : ℕ} (ht : 0 < t) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m 0 (2 * t) 0 x) * liftedCliffordHermite m 0 (2 * t) 2 x)) =
      (-(2 * t * (2 * t + m - 2) : ℝ) *
        ∫ x : EuclideanPoint m, euclideanNormSq x ^ (2 * t - 1) * Real.exp (-euclideanNormSq x / 2)) •
          (1 : EuclideanCliffordAlgebra m) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have hP := ofClifford_one_mem_homogeneousCliffordSubmodule (m := m)
  have hPm := polynomialMonogenic_ofClifford_one (m := m)
  have h := cliffordIntegral_lifted_eq_hermiteInner hP hPm hP hPm (2 * (u + 1)) 0 2
  simp only [cliffordPolynomialRealize_ofClifford_one, mul_one] at h
  rw [h, cliffordHermite_zero, hermiteInner_cliffordHermite_succ_right, hermiteInner_cliffordHermite_succ_right,
    cliffordHermite_zero, neg_neg, polynomialDirac_vecPolyAct hP hPm, polynomialDirac_vecPolyAct hP hPm]
  have hp : vectorDirac ((m : ℝ) + 2 * (0 : ℕ)) (vectorDirac ((m : ℝ) + 2 * (0 : ℕ)) (X ^ (2 * (u + 1)))) =
      C ((2 * (u + 1 : ℕ) * (2 * (u + 1 : ℕ) + m - 2) : ℝ)) * X ^ (2 * u) := by
    rw [vectorDirac_X_pow', vectorDirac_neg, vectorDirac_C_mul_X_pow_eq, neg_neg,
      show 2 * (u + 1) - 1 = 2 * u + 1 by omega, show 2 * u + 1 - 1 = 2 * u by omega, vectorDiracConstant_even,
      vectorDiracConstant_odd]
    congr 2; push_cast; ring
  rw [hp, hermiteInner, gaussianInner, ← integral_const_mul, ← cliffordIntegral_smul_const]
  congr 1; funext x
  rw [cliffordPolynomialRealize_vecPolyAct, cliffordPolynomialRealize_vecPolyAct,
    cliffordPolynomialRealize_ofClifford_one, mul_one, mul_one, map_mul, aeval_C, Polynomial.aeval_X_pow,
    Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_mul_assoc,
    cliffordConj_ι_pow_two_mul_mul_ι_pow, smul_smul, smul_smul, gaussian, show 2 * (u + 1) - 1 = 2 * u + 1 by omega]
  congr 1; push_cast; ring

/-- `∫ |x|² e^{−|x|²/2} dV = m (2π)^{m/2}`. -/
theorem integral_euclideanNormSq_mul_exp (hm : 0 < m) :
    ∫ x : EuclideanPoint m, euclideanNormSq x * Real.exp (-euclideanNormSq x / 2) =
      m * Real.sqrt (2 * Real.pi) ^ m := by
  have hP := ofClifford_one_mem_homogeneousCliffordSubmodule (m := m)
  have hPm := polynomialMonogenic_ofClifford_one (m := m)
  have h := cliffordIntegral_lifted_eq_hermiteInner hP hPm hP hPm 0 1 1
  simp only [cliffordPolynomialRealize_ofClifford_one, mul_one, pow_zero, vecPolyAct_one,
    (liftedCliffordHermite_zero_one (m := m) 0 0 _).2, zero_add, pow_one, vectorDiracConstant_zero, zero_smul,
    add_zero] at h
  rw [hermiteInner_cliffordHermite_one_self hm 1] at h
  have h2 : cliffordIntegral (fun x : EuclideanPoint m => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (ιₘ x) * ιₘ x)) =
        (∫ x : EuclideanPoint m, euclideanNormSq x * Real.exp (-euclideanNormSq x / 2)) •
          (1 : EuclideanCliffordAlgebra m) := by
    rw [← cliffordIntegral_smul_const]
    congr 1; funext x
    have := cliffordConj_ι_pow_mul_ι_pow x 1
    rw [pow_one, pow_one] at this
    rw [this, smul_smul, mul_comm]
  rw [h2] at h
  have h3 := smul_left_injective ℝ (CliffordAnalysis.euclideanClifford_one_ne_zero (n := m)) h
  rw [h3]
  have hG : Real.Gamma (((1 + 1) / 2 : ℕ) + (m : ℝ) / 2) = (m / 2) * Real.Gamma ((m : ℝ) / 2) := by
    rw [show (((1 + 1) / 2 : ℕ) : ℝ) = 1 by norm_num, add_comm, Real.Gamma_add_one (by positivity)]
  have hG0 : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hG]
  field_simp
  norm_num

/-- The printed value of the example in [BDeSDeSS08, §7.1, p. 14],
`∫ (H*_{0,2t})† H*_{2,2t} e^{−|x|²/2} dV = −2t(2t − 2 + m)`, fails for every `m ≥ 1` (at `t = 1` the integral is
`−2m · m (2π)^{m/2}`); `cliffordIntegral_liftedCliffordHermite_zero_two` keeps the factor
`∫ |x|^{4t−2} e^{−|x|²/2} dV`. -/
theorem not_forall_cliffordIntegral_liftedCliffordHermite_zero_two_printed (hm : 0 < m) :
    ¬ ∀ t : ℕ, 0 < t → cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m 0 (2 * t) 0 x) * liftedCliffordHermite m 0 (2 * t) 2 x)) =
        (-(2 * t * (2 * t - 2 + m) : ℝ)) • (1 : EuclideanCliffordAlgebra m) := by
  intro h
  have h1 := h 1 one_pos
  rw [cliffordIntegral_liftedCliffordHermite_zero_two one_pos] at h1
  have h2 := smul_left_injective ℝ (CliffordAnalysis.euclideanClifford_one_ne_zero (n := m)) h1
  simp only [Nat.cast_one, mul_one, show 2 * 1 - 1 = 1 by rfl, pow_one] at h2
  rw [integral_euclideanNormSq_mul_exp hm] at h2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt zero_le_one]; nlinarith [Real.pi_gt_three]
  have hp : Real.sqrt (2 * Real.pi) ≤ Real.sqrt (2 * Real.pi) ^ m := le_self_pow₀ hs.le hm.ne'
  have h3 : (2 * m : ℝ) * (m * Real.sqrt (2 * Real.pi) ^ m - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · nlinarith

end CliffordAnalysis

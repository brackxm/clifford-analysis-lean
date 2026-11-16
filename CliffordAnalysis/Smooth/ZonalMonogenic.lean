/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.Homogenization
public import ClassicalAnalysis.Gegenbauer.Rodrigues
public import CliffordAnalysis.Euclidean.BivectorLie
public import CliffordAnalysis.Polynomial.PositionPowerDirac
public import CliffordAnalysis.Smooth.RightDirac
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Fischer decomposition of `⟨u, x⟩^k/k!` into zonal monogenics

[BDeSS03, §5, p. 10] quotes from Sommen and Jancewicz (J. Anal. Math. 71, 1997) the expansion

`(1/k!) ⟨u, x⟩^k = ∑_{s=0}^k u^s Z_{k,s}(u, x) x^s`,

with `Z_{k,s}` homogeneous of degree `k − s` in `u` and in `x`, left monogenic in `u`, right
monogenic in `x`, `Z_{k,s} = Z_{k−s}/(B_{s,k−s} ⋯ B_{1,k−s})`, `B_{2s,k} = −2s`,
`B_{2s+1,k} = −(2s + 2k + m)` and

`Z_k(u, x) = Γ(m/2 − 1)/(2^{k+1} Γ(k + m/2)) (|u||x|)^k ((k + m − 2) C_k^{m/2−1}(t) +
(m − 2) (u ∧ x)/(|u||x|) C_{k−1}^{m/2}(t))`,  `t = ⟨u, x⟩/(|u||x|)`.

## Definitions

The printed `Z_k` divides by `|u||x|`; here it is the polynomial obtained from the weighted
homogenization `H_k f(q, P) = ∑_j f_{k−2j} q^{k−2j} P^j` of `ClassicalAnalysis/Gegenbauer/
Homogenization.lean` at `q = ⟨u, x⟩`, `P = |u|²|x|²`:

* `zonalMonogenic m k u x = H_k f_k(q, P) + H_{k−1} g_k(q, P) (u ∧ x)` with
  `f_k = c_k (k + m − 2) C_k^{m/2−1}` (`zonalScalarPolynomial`) and `g_k = c_k (C_k^{m/2−1})'`
  (`zonalBivectorPolynomial`), `c_k = Γ(m/2 − 1)/(2^{k+1} Γ(k + m/2))`
  (`zonalMonogenicConstant`); `(C_k^{m/2−1})' = (m − 2) C_{k−1}^{m/2}`;
* `fischerZonalCoefficient m s k = B_{s,k}`, `fischerZonalDenominator m s k = B_{s,k} ⋯ B_{1,k}`,
  `fischerZonalMonogenic m k s u x = Z_{k,s}(u, x)`.

## Main results

* `zonalMonogenic_eq_gegenbauer`, `zonalMonogenic_zero` — for `u, x ≠ 0` and `k ≥ 1` the printed
  formula, and `Z_0 = 1` for `m ≥ 3`; `zonalMonogenic_succ_eq_sum` — the explicit Gegenbauer sums;
* `smoothDirac_zonalForm` — the Dirac operator on `H_a f(q, P) + H_b g(q, P)(u ∧ x)`; for `Z_k`
  its two coefficients vanish by `f_{n+1}' = (n + m − 1) g_{n+1}` and the Gegenbauer equation
  (`zonalPolynomial_differentialEquation`);
* `sum_ι_pow_mul_fischerZonalMonogenic_mul_ι_pow` — **the decomposition**, `m ≥ 3`, all `u, x`;
* `fischerZonalMonogenic_smul_left`, `fischerZonalMonogenic_smul_right` — homogeneity of
  degree `k − s` in `u` and in `x`;
* `smoothMonogenic_fischerZonalMonogenic` — left monogenic in `u`;
  `smoothRightDirac_fischerZonalMonogenic`, `smoothRightMonogenicAt_fischerZonalMonogenic` — right
  monogenic in `x`, through `reverse_fischerZonalMonogenic`: `(Z_{k,s}(u, x))~ = Z_{k,s}(x, u)`.

## Proof of the decomposition

`u^{2r} = (−|u|²)^r` and `u (a + b (u ∧ x)) x = (−qa + (P − q²) b) + (a + qb)(u ∧ x)` put every term
`u^s Z_{k,s} x^s` in the form `H_k σ_s(q, P) + H_{k−1} ω_s(q, P)(u ∧ x)`. Pairing `s = 2r, 2r + 1`,
`ω_{2r} + ω_{2r+1} = 0` and `σ_{2r} + σ_{2r+1}` is the coefficient of `C_{k−2r}^{m/2−1}` in
`t^k/k!` (`fischerZonal_pair_bivector`, `fischerZonal_pair_scalar`), so the sum is
`H_k(t^k/k!) = q^k/k!`.

## Departures

At `m = 2` the printed constant `Γ(m/2 − 1) = Γ(0)` is undefined; the decomposition is stated
for `m ≥ 3` (the definitions, homogeneity and monogenicity hold for every `m`, with Mathlib's
value `Γ(0) = 0`). `C_{−1} = 0` in the printed `Z_0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis Polynomial Finset

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Definitions -/

/-- The constant `c_k = Γ(m/2 − 1)/(2^{k+1} Γ(k + m/2))` of [BDeSS03, §5, p. 10]. -/
def zonalMonogenicConstant (m k : ℕ) : ℝ :=
  Real.Gamma ((m : ℝ) / 2 - 1) / (2 ^ (k + 1) * Real.Gamma ((k : ℝ) + m / 2))

/-- The scalar polynomial `f_k = c_k (k + m − 2) C_k^{m/2−1}` of `Z_k`. -/
def zonalScalarPolynomial (m k : ℕ) : ℝ[X] :=
  C (zonalMonogenicConstant m k * ((k : ℝ) + m - 2)) * gegenbauerPolynomial ((m : ℝ) / 2 - 1) k

/-- The bivector polynomial `g_k = c_k (C_k^{m/2−1})' = c_k (m − 2) C_{k−1}^{m/2}` of `Z_k`. -/
def zonalBivectorPolynomial (m k : ℕ) : ℝ[X] :=
  C (zonalMonogenicConstant m k) * derivative (gegenbauerPolynomial ((m : ℝ) / 2 - 1) k)

/-- **The zonal monogenic `Z_k(u, x)`** [BDeSS03, §5, p. 10], as a polynomial:
`H_k f_k(⟨u, x⟩, |u|²|x|²) + H_{k−1} g_k(⟨u, x⟩, |u|²|x|²) (u ∧ x)`. -/
def zonalMonogenic (m k : ℕ) (u x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  algebraMap ℝ _ (weightedHomogenization k (zonalScalarPolynomial m k) (u ⬝ᵥ x)
      (euclideanNormSq u * euclideanNormSq x)) +
    weightedHomogenization (k - 1) (zonalBivectorPolynomial m k) (u ⬝ᵥ x)
      (euclideanNormSq u * euclideanNormSq x) • wedgeBivector u x

/-- The Fischer coefficient `B_{s,k}` of [BDeSS03, §5, p. 10]: `B_{2s,k} = −2s`,
`B_{2s+1,k} = −(2s + 2k + m)`; `∂_u(u^s M_k) = B_{s,k} u^{s−1} M_k` for `M_k` monogenic of
degree `k`. -/
def fischerZonalCoefficient (m s k : ℕ) : ℝ :=
  -positionPowerDiracConstant m k s

/-- The product `B_{s,k} B_{s−1,k} ⋯ B_{1,k}`. -/
def fischerZonalDenominator (m s k : ℕ) : ℝ :=
  ∏ i ∈ Icc 1 s, fischerZonalCoefficient m i k

/-- **The zonal monogenic `Z_{k,s}(u, x) = Z_{k−s}(u, x)/(B_{s,k−s} ⋯ B_{1,k−s})`**
[BDeSS03, §5, p. 10]. -/
def fischerZonalMonogenic (m k s : ℕ) (u x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (fischerZonalDenominator m s (k - s))⁻¹ • zonalMonogenic m (k - s) u x

/-! ## The Fischer coefficients -/

/-- `B_{2s,k} = −2s`. -/
theorem fischerZonalCoefficient_two_mul (s k : ℕ) :
    fischerZonalCoefficient m (2 * s) k = -(2 * s : ℝ) := by
  rw [fischerZonalCoefficient, positionPowerDiracConstant, ite_eq_left (even_two_mul s)]
  push_cast
  ring

/-- `B_{2s+1,k} = −(2s + 2k + m)`. -/
theorem fischerZonalCoefficient_two_mul_add_one (s k : ℕ) :
    fischerZonalCoefficient m (2 * s + 1) k = -(2 * s + 2 * k + m : ℝ) := by
  rw [fischerZonalCoefficient, positionPowerDiracConstant,
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one s))]
  push_cast
  ring

/-- `B_{2r,j} ⋯ B_{1,j} = 4^r r! (j + m/2)_r`. -/
theorem fischerZonalDenominator_two_mul (r j : ℕ) :
    fischerZonalDenominator m (2 * r) j =
      4 ^ r * (r.factorial : ℝ) * (ascPochhammer ℝ r).eval ((j : ℝ) + m / 2) := by
  induction r with
  | zero => simp [fischerZonalDenominator]
  | succ r ih =>
      rw [fischerZonalDenominator, show 2 * (r + 1) = 2 * r + 1 + 1 by ring,
        prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega), ← fischerZonalDenominator, ih,
        show 2 * r + 1 + 1 = 2 * (r + 1) by ring, fischerZonalCoefficient_two_mul,
        fischerZonalCoefficient_two_mul_add_one, ascPochhammer_succ_eval, Nat.factorial_succ,
        pow_succ]
      push_cast
      ring

/-- `B_{2r+1,j} ⋯ B_{1,j} = −2 · 4^r r! (j + m/2)_{r+1}`. -/
theorem fischerZonalDenominator_two_mul_add_one (r j : ℕ) :
    fischerZonalDenominator m (2 * r + 1) j =
      -(2 * 4 ^ r * (r.factorial : ℝ) * (ascPochhammer ℝ (r + 1)).eval ((j : ℝ) + m / 2)) := by
  rw [fischerZonalDenominator, prod_Icc_succ_top (by omega), ← fischerZonalDenominator,
    fischerZonalDenominator_two_mul, fischerZonalCoefficient_two_mul_add_one,
    ascPochhammer_succ_eval]
  ring

/-- `c_j = 1/(2^{j+1} (m/2 − 1)_{j+1})` for `m ≥ 3`. -/
theorem zonalMonogenicConstant_eq (hm : 3 ≤ m) (j : ℕ) :
    zonalMonogenicConstant m j =
      1 / (2 ^ (j + 1) * (ascPochhammer ℝ (j + 1)).eval ((m : ℝ) / 2 - 1)) := by
  have hlam : 0 < (m : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hG := Gamma_add_nat_eq_ascPochhammer_mul hlam (j + 1)
  rw [zonalMonogenicConstant, show (j : ℝ) + m / 2 = (m : ℝ) / 2 - 1 + ((j + 1 : ℕ) : ℝ) by
    push_cast; ring, hG]
  have hG0 : Real.Gamma ((m : ℝ) / 2 - 1) ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  have h1 : 0 < (ascPochhammer ℝ (j + 1)).eval ((m : ℝ) / 2 - 1) := ascPochhammer_pos _ _ hlam
  generalize Real.Gamma ((m : ℝ) / 2 - 1) = G at hG0 ⊢
  field_simp

/-- **The constants of the pairing**: with `d_r = 1/(2^{k+1} r! (m/2 − 1)_{k−r+1})`,
`c_{k−2r}/(B_{2r,k−2r} ⋯ B_{1,k−2r}) = d_r`. -/
theorem zonalMonogenicConstant_div_fischerZonalDenominator_two_mul (hm : 3 ≤ m) {k r : ℕ}
    (hr : 2 * r ≤ k) :
    zonalMonogenicConstant m (k - 2 * r) / fischerZonalDenominator m (2 * r) (k - 2 * r) =
      1 / (2 ^ (k + 1) * (r.factorial : ℝ) *
        (ascPochhammer ℝ (k - r + 1)).eval ((m : ℝ) / 2 - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 * r := ⟨k - 2 * r, by omega⟩
  rw [zonalMonogenicConstant_eq hm, fischerZonalDenominator_two_mul, Nat.add_sub_cancel,
    show j + 2 * r - r + 1 = (j + 1) + r by omega]
  have hmul := congrArg (Polynomial.eval ((m : ℝ) / 2 - 1)) (ascPochhammer_mul ℝ (j + 1) r)
  rw [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at hmul
  rw [← hmul, show (m : ℝ) / 2 - 1 + ((j + 1 : ℕ) : ℝ) = (j : ℝ) + m / 2 by push_cast; ring]
  have hlam : 0 < (m : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 : 0 < (ascPochhammer ℝ (j + 1)).eval ((m : ℝ) / 2 - 1) := ascPochhammer_pos _ _ hlam
  have h2 : 0 < (ascPochhammer ℝ r).eval ((j : ℝ) + m / 2) :=
    ascPochhammer_pos _ _ (by positivity)
  have h3 : (0 : ℝ) < r.factorial := by positivity
  rw [show (4 : ℝ) ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num,
    show j + 2 * r + 1 = (j + 1) + 2 * r by ring, pow_add]
  field_simp
  ring

/-- `c_{k−2r−1}/(B_{2r+1,k−2r−1} ⋯ B_{1,k−2r−1}) = −d_r`. -/
theorem zonalMonogenicConstant_div_fischerZonalDenominator_two_mul_add_one (hm : 3 ≤ m)
    {k r : ℕ} (hr : 2 * r + 1 ≤ k) :
    zonalMonogenicConstant m (k - (2 * r + 1)) /
        fischerZonalDenominator m (2 * r + 1) (k - (2 * r + 1)) =
      -(1 / (2 ^ (k + 1) * (r.factorial : ℝ) *
        (ascPochhammer ℝ (k - r + 1)).eval ((m : ℝ) / 2 - 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + (2 * r + 1) := ⟨k - (2 * r + 1), by omega⟩
  rw [zonalMonogenicConstant_eq hm, fischerZonalDenominator_two_mul_add_one, Nat.add_sub_cancel,
    show j + (2 * r + 1) - r + 1 = (j + 1) + (r + 1) by omega]
  have hmul := congrArg (Polynomial.eval ((m : ℝ) / 2 - 1)) (ascPochhammer_mul ℝ (j + 1) (r + 1))
  rw [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at hmul
  rw [← hmul, show (m : ℝ) / 2 - 1 + ((j + 1 : ℕ) : ℝ) = (j : ℝ) + m / 2 by push_cast; ring]
  have hlam : 0 < (m : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 : 0 < (ascPochhammer ℝ (j + 1)).eval ((m : ℝ) / 2 - 1) := ascPochhammer_pos _ _ hlam
  have h2 : 0 < (ascPochhammer ℝ (r + 1)).eval ((j : ℝ) + m / 2) :=
    ascPochhammer_pos _ _ (by positivity)
  have h3 : (0 : ℝ) < r.factorial := by positivity
  rw [show (4 : ℝ) ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num,
    show j + (2 * r + 1) + 1 = (j + 1) + 1 + 2 * r by ring, pow_add, pow_succ]
  field_simp
  ring

/-! ## The polynomials `f_k`, `g_k` -/

/-- `f_k` has degree at most `k`. -/
theorem natDegree_zonalScalarPolynomial_le (m k : ℕ) :
    (zonalScalarPolynomial m k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (natDegree_gegenbauerPolynomial_le _ _)

/-- `g_k` has degree at most `k − 1`. -/
theorem natDegree_zonalBivectorPolynomial_le (m k : ℕ) :
    (zonalBivectorPolynomial m k).natDegree ≤ k - 1 :=
  (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans
    (Nat.sub_le_sub_right (natDegree_gegenbauerPolynomial_le _ _) 1))

/-- `g_0 = 0`: the printed `C_{−1}` vanishes. -/
theorem zonalBivectorPolynomial_zero (m : ℕ) : zonalBivectorPolynomial m 0 = 0 := by
  simp [zonalBivectorPolynomial]

/-- `deg(t f) ≤ n + 1` for `deg f ≤ n`. -/
theorem natDegree_X_mul_le_of_le {f : ℝ[X]} {n : ℕ} (hf : f.natDegree ≤ n) :
    (X * f).natDegree ≤ n + 1 :=
  natDegree_mul_le.trans (by have := natDegree_X_le (R := ℝ); omega)

/-! ## Vectors and the bivector `u ∧ x` -/

/-- `u ∧ x = ux + ⟨u, x⟩`. -/
theorem wedgeBivector_eq_ι_mul_ι_add (u x : EuclideanPoint m) :
    wedgeBivector u x = ιₘ u * ιₘ x + algebraMap ℝ _ (u ⬝ᵥ x) := by
  rw [ι_mul_ι_eq_wedgeBivector, sub_add_cancel]

/-- **`u (a + b (u ∧ x)) x = (−qa + (P − q²) b) + (a + qb)(u ∧ x)`**, `q = ⟨u, x⟩`,
`P = |u|²|x|²`. -/
theorem ι_mul_zonalForm_mul_ι (u x : EuclideanPoint m) (a b : ℝ) :
    ιₘ u * (algebraMap ℝ _ a + b • wedgeBivector u x) * ιₘ x =
      algebraMap ℝ _ (-(u ⬝ᵥ x) * a +
          (euclideanNormSq u * euclideanNormSq x - (u ⬝ᵥ x) ^ 2) * b) +
        (a + (u ⬝ᵥ x) * b) • wedgeBivector u x := by
  have h4 : ιₘ u * (ιₘ u * ιₘ x) * ιₘ x =
      (euclideanNormSq u * euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) := by
    rw [show ιₘ u * (ιₘ u * ιₘ x) * ιₘ x = (ιₘ u * ιₘ u) * (ιₘ x * ιₘ x) by noncomm_ring,
      ι_mul_ι_self, ι_mul_ι_self, smul_mul_smul_comm, one_mul, neg_mul_neg]
  rw [wedgeBivector_eq_ι_mul_ι_add]
  simp only [Algebra.algebraMap_eq_smul_one, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, smul_add, h4]
  module

/-- Scalars pass through the products: `a Z b = (ab) Z`. -/
theorem algebraMap_mul_mul_algebraMap (a b : ℝ) (Z : EuclideanCliffordAlgebra m) :
    algebraMap ℝ _ a * Z * algebraMap ℝ _ b = (a * b) • Z := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, smul_smul, mul_comm]

/-- `Z_j` in the form `a + b (u ∧ x)`. -/
theorem smul_zonalMonogenic (c : ℝ) (j : ℕ) (u x : EuclideanPoint m) :
    c • zonalMonogenic m j u x =
      algebraMap ℝ _ (weightedHomogenization j (C c * zonalScalarPolynomial m j) (u ⬝ᵥ x)
          (euclideanNormSq u * euclideanNormSq x)) +
        weightedHomogenization (j - 1) (C c * zonalBivectorPolynomial m j) (u ⬝ᵥ x)
          (euclideanNormSq u * euclideanNormSq x) • wedgeBivector u x := by
  rw [zonalMonogenic, weightedHomogenization_C_mul, weightedHomogenization_C_mul, smul_add,
    smul_smul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]

/-! ## The terms `u^s Z_{k,s} x^s` -/

/-- The even terms: `u^{2r} Z_{k,2r} x^{2r} = H_k(κ f_j) + H_{k−1}(κ g_j)(u ∧ x)`,
`j = k − 2r`, `κ = 1/(B_{2r,j} ⋯ B_{1,j})`. -/
theorem ι_pow_mul_fischerZonalMonogenic_mul_ι_pow_two_mul (u x : EuclideanPoint m) {k r : ℕ}
    (hr : 2 * r ≤ k) :
    ιₘ u ^ (2 * r) * fischerZonalMonogenic m k (2 * r) u x * ιₘ x ^ (2 * r) =
      algebraMap ℝ _ (weightedHomogenization k
          (C (fischerZonalDenominator m (2 * r) (k - 2 * r))⁻¹ *
            zonalScalarPolynomial m (k - 2 * r)) (u ⬝ᵥ x)
          (euclideanNormSq u * euclideanNormSq x)) +
        weightedHomogenization (k - 1)
          (C (fischerZonalDenominator m (2 * r) (k - 2 * r))⁻¹ *
            zonalBivectorPolynomial m (k - 2 * r)) (u ⬝ᵥ x)
          (euclideanNormSq u * euclideanNormSq x) • wedgeBivector u x := by
  rw [ι_pow_two_mul_eq_algebraMap, ι_pow_two_mul_eq_algebraMap, algebraMap_mul_mul_algebraMap,
    ← mul_pow, neg_mul_neg,
    fischerZonalMonogenic, smul_zonalMonogenic, smul_add, smul_smul, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 * r := ⟨k - 2 * r, by omega⟩
  rw [Nat.add_sub_cancel, weightedHomogenization_add_two_mul ((natDegree_C_mul_le _ _).trans
    (natDegree_zonalScalarPolynomial_le m j))]
  congr 2
  rcases j with _ | j
  · simp [zonalBivectorPolynomial_zero, weightedHomogenization_zero]
  · rw [show j + 1 + 2 * r - 1 = j + 1 - 1 + 2 * r by omega]
    exact (weightedHomogenization_add_two_mul ((natDegree_C_mul_le _ _).trans
      (natDegree_zonalBivectorPolynomial_le m (j + 1))) r _ _).symm

/-- The odd terms: `u^{2r+1} Z_{k,2r+1} x^{2r+1} = H_k(κ (g_j − t f_j − t² g_j)) +
H_{k−1}(κ (f_j + t g_j))(u ∧ x)`, `j = k − 2r − 1`, `κ = 1/(B_{2r+1,j} ⋯ B_{1,j})`. -/
theorem ι_pow_mul_fischerZonalMonogenic_mul_ι_pow_two_mul_add_one (u x : EuclideanPoint m)
    {k r : ℕ} (hr : 2 * r + 1 ≤ k) :
    ιₘ u ^ (2 * r + 1) * fischerZonalMonogenic m k (2 * r + 1) u x * ιₘ x ^ (2 * r + 1) =
      algebraMap ℝ _ (weightedHomogenization k
          (C (fischerZonalDenominator m (2 * r + 1) (k - (2 * r + 1)))⁻¹ *
            (zonalBivectorPolynomial m (k - (2 * r + 1)) -
              X * zonalScalarPolynomial m (k - (2 * r + 1)) -
              X * (X * zonalBivectorPolynomial m (k - (2 * r + 1))))) (u ⬝ᵥ x)
          (euclideanNormSq u * euclideanNormSq x)) +
        weightedHomogenization (k - 1)
          (C (fischerZonalDenominator m (2 * r + 1) (k - (2 * r + 1)))⁻¹ *
            (zonalScalarPolynomial m (k - (2 * r + 1)) +
              X * zonalBivectorPolynomial m (k - (2 * r + 1)))) (u ⬝ᵥ x)
          (euclideanNormSq u * euclideanNormSq x) • wedgeBivector u x := by
  set κ := (fischerZonalDenominator m (2 * r + 1) (k - (2 * r + 1)))⁻¹
  rw [pow_succ, pow_succ', ι_pow_two_mul_eq_algebraMap, ι_pow_two_mul_eq_algebraMap,
    show algebraMap ℝ _ ((-euclideanNormSq u) ^ r) * ιₘ u *
        fischerZonalMonogenic m k (2 * r + 1) u x *
        (ιₘ x * algebraMap ℝ _ ((-euclideanNormSq x) ^ r)) =
      algebraMap ℝ _ ((-euclideanNormSq u) ^ r) *
        (ιₘ u * fischerZonalMonogenic m k (2 * r + 1) u x * ιₘ x) *
          algebraMap ℝ _ ((-euclideanNormSq x) ^ r) by noncomm_ring,
    algebraMap_mul_mul_algebraMap, ← mul_pow, neg_mul_neg, fischerZonalMonogenic,
    smul_zonalMonogenic, ι_mul_zonalForm_mul_ι, smul_add, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul]
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 + 2 * r := ⟨k - (2 * r + 1), by omega⟩
  have hkj : k - (2 * r + 1) = j := by omega
  simp only [κ] at *
  rw [hkj]
  set q := u ⬝ᵥ x
  set P := euclideanNormSq u * euclideanNormSq x
  set κ' := (fischerZonalDenominator m (2 * r + 1) j)⁻¹
  have hf := natDegree_zonalScalarPolynomial_le m j
  have hg := natDegree_zonalBivectorPolynomial_le m j
  congr 2
  · simp only [weightedHomogenization_C_mul, weightedHomogenization_sub]
    rw [hj, weightedHomogenization_add_two_mul (natDegree_X_mul_le_of_le hf),
      weightedHomogenization_X_mul]
    rcases j with _ | j
    · simp [zonalBivectorPolynomial_zero, weightedHomogenization_zero]
      ring
    · rw [show j + 1 + 1 + 2 * r = j + 2 * (r + 1) by ring,
        weightedHomogenization_add_two_mul (hg.trans (by omega)),
        show j + 2 * (r + 1) = (j + 1 + 1) + 2 * r by ring,
        weightedHomogenization_add_two_mul (natDegree_X_mul_le_of_le
          (natDegree_X_mul_le_of_le (hg.trans (by omega)))),
        weightedHomogenization_X_mul, weightedHomogenization_X_mul, Nat.add_sub_cancel]
      ring
  · simp only [weightedHomogenization_C_mul, weightedHomogenization_add]
    rw [hj, show j + 1 + 2 * r - 1 = j + 2 * r by omega, weightedHomogenization_add_two_mul hf]
    rcases j with _ | j
    · simp [zonalBivectorPolynomial_zero, weightedHomogenization_zero]
      ring
    · rw [weightedHomogenization_add_two_mul (natDegree_X_mul_le_of_le (hg.trans (by omega))),
        weightedHomogenization_X_mul, Nat.add_sub_cancel]
      ring

/-! ## The pairs `(2r, 2r + 1)` -/

/-- `d_r = 1/(2^{k+1} r! (m/2 − 1)_{k−r+1})`, and the coefficient of `C_{k−2r}` in `t^k/k!` is
`(2(k − 2r) + m − 2) d_r`. -/
theorem gegenbauerPowerCoeff_eq_mul (hm : 3 ≤ m) (k r : ℕ) (hr : 2 * r ≤ k) :
    gegenbauerPowerCoeff ((m : ℝ) / 2 - 1) k r =
      1 / (2 ^ (k + 1) * (r.factorial : ℝ) *
          (ascPochhammer ℝ (k - r + 1)).eval ((m : ℝ) / 2 - 1)) *
        (2 * ((k - 2 * r : ℕ) : ℝ) + m - 2) := by
  have hlam : 0 < (m : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 : 0 < (ascPochhammer ℝ (k - r + 1)).eval ((m : ℝ) / 2 - 1) := ascPochhammer_pos _ _ hlam
  have h3 : (0 : ℝ) < r.factorial := by positivity
  rw [gegenbauerPowerCoeff, Nat.cast_sub hr, pow_succ]
  push_cast
  field_simp
  ring

/-- **The scalar parts of a pair**: `κ_{2r} f_{k−2r} + κ_{2r+1}(g − t f − t² g)_{k−2r−1}` is the
coefficient `(2(k − 2r) + m − 2) d_r C_{k−2r}` of `t^k/k!`. The identity
`(n + 1) C_{n+1} = (n + 2λ) t C_n − (1 − t²) C_n'`. -/
theorem fischerZonal_pair_scalar (hm : 3 ≤ m) {k r : ℕ} (hr : 2 * r + 1 ≤ k) :
    C (fischerZonalDenominator m (2 * r) (k - 2 * r))⁻¹ * zonalScalarPolynomial m (k - 2 * r) +
        C (fischerZonalDenominator m (2 * r + 1) (k - (2 * r + 1)))⁻¹ *
          (zonalBivectorPolynomial m (k - (2 * r + 1)) -
            X * zonalScalarPolynomial m (k - (2 * r + 1)) -
            X * (X * zonalBivectorPolynomial m (k - (2 * r + 1)))) =
      C (gegenbauerPowerCoeff ((m : ℝ) / 2 - 1) k r) *
        gegenbauerPolynomial ((m : ℝ) / 2 - 1) (k - 2 * r) := by
  have h1 := zonalMonogenicConstant_div_fischerZonalDenominator_two_mul hm (by omega : 2 * r ≤ k)
  have h2 := zonalMonogenicConstant_div_fischerZonalDenominator_two_mul_add_one hm hr
  rw [gegenbauerPowerCoeff_eq_mul hm k r (by omega)]
  generalize 1 / (2 ^ (k + 1) * (r.factorial : ℝ) *
    (ascPochhammer ℝ (k - r + 1)).eval ((m : ℝ) / 2 - 1)) = d at h1 h2 ⊢
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 + 2 * r := ⟨k - 2 * r - 1, by omega⟩
  rw [show n + 1 + 2 * r - 2 * r = n + 1 by omega,
    show n + 1 + 2 * r - (2 * r + 1) = n by omega] at *
  have e1 : C (fischerZonalDenominator m (2 * r) (n + 1))⁻¹ * C (zonalMonogenicConstant m (n + 1)) =
      C d := by rw [← C_mul, inv_mul_eq_div, h1]
  have e2 : C (fischerZonalDenominator m (2 * r + 1) n)⁻¹ * C (zonalMonogenicConstant m n) =
      -C d := by rw [← C_mul, inv_mul_eq_div, h2, C_neg]
  have G2 := gegenbauerPolynomial_succ_mul_eq ((m : ℝ) / 2 - 1) n
  rw [show (n : ℝ) + 2 * ((m : ℝ) / 2 - 1) = n + m - 2 by ring] at G2
  simp only [zonalScalarPolynomial, zonalBivectorPolynomial, map_add, map_sub, map_mul,
    map_natCast, map_one, map_ofNat, Nat.cast_add, Nat.cast_one] at G2 ⊢
  set Cn := gegenbauerPolynomial ((m : ℝ) / 2 - 1) n
  set Cn1 := gegenbauerPolynomial ((m : ℝ) / 2 - 1) (n + 1)
  linear_combination ((n : ℝ[X]) + 1 + m - 2) * Cn1 * e1 +
    (derivative Cn - X * (((n : ℝ[X]) + m - 2) * Cn) - X * (X * derivative Cn)) * e2 +
    (-C d) * G2

/-- **The bivector parts of a pair cancel**: `κ_{2r} g_{k−2r} + κ_{2r+1}(f + t g)_{k−2r−1} = 0`,
by `C_{n+1}' = (n + 2λ) C_n + t C_n'`. -/
theorem fischerZonal_pair_bivector (hm : 3 ≤ m) {k r : ℕ} (hr : 2 * r + 1 ≤ k) :
    C (fischerZonalDenominator m (2 * r) (k - 2 * r))⁻¹ * zonalBivectorPolynomial m (k - 2 * r) +
        C (fischerZonalDenominator m (2 * r + 1) (k - (2 * r + 1)))⁻¹ *
          (zonalScalarPolynomial m (k - (2 * r + 1)) +
            X * zonalBivectorPolynomial m (k - (2 * r + 1))) = 0 := by
  have h1 := zonalMonogenicConstant_div_fischerZonalDenominator_two_mul hm (by omega : 2 * r ≤ k)
  have h2 := zonalMonogenicConstant_div_fischerZonalDenominator_two_mul_add_one hm hr
  generalize 1 / (2 ^ (k + 1) * (r.factorial : ℝ) *
    (ascPochhammer ℝ (k - r + 1)).eval ((m : ℝ) / 2 - 1)) = d at h1 h2 ⊢
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 + 2 * r := ⟨k - 2 * r - 1, by omega⟩
  rw [show n + 1 + 2 * r - 2 * r = n + 1 by omega,
    show n + 1 + 2 * r - (2 * r + 1) = n by omega] at *
  have e1 : C (fischerZonalDenominator m (2 * r) (n + 1))⁻¹ * C (zonalMonogenicConstant m (n + 1)) =
      C d := by rw [← C_mul, inv_mul_eq_div, h1]
  have e2 : C (fischerZonalDenominator m (2 * r + 1) n)⁻¹ * C (zonalMonogenicConstant m n) =
      -C d := by rw [← C_mul, inv_mul_eq_div, h2, C_neg]
  have G1 := derivative_gegenbauerPolynomial_succ_eq ((m : ℝ) / 2 - 1) n
  rw [show (n : ℝ) + 2 * ((m : ℝ) / 2 - 1) = n + m - 2 by ring] at G1
  simp only [zonalScalarPolynomial, zonalBivectorPolynomial, map_add, map_sub, map_mul,
    map_natCast, map_ofNat] at G1 ⊢
  set Cn := gegenbauerPolynomial ((m : ℝ) / 2 - 1) n
  set Cn1 := gegenbauerPolynomial ((m : ℝ) / 2 - 1) (n + 1)
  linear_combination derivative Cn1 * e1 + (((n : ℝ[X]) + m - 2) * Cn + X * derivative Cn) * e2 +
    C d * G1

/-- The last even term, `2r = k`: `κ_k f_0 = (m − 2) d_r C_0`. -/
theorem fischerZonal_last_scalar (hm : 3 ≤ m) {k r : ℕ} (hr : 2 * r = k) :
    C (fischerZonalDenominator m (2 * r) (k - 2 * r))⁻¹ * zonalScalarPolynomial m (k - 2 * r) =
      C (gegenbauerPowerCoeff ((m : ℝ) / 2 - 1) k r) *
        gegenbauerPolynomial ((m : ℝ) / 2 - 1) (k - 2 * r) := by
  have h1 := zonalMonogenicConstant_div_fischerZonalDenominator_two_mul hm (le_of_eq hr)
  rw [gegenbauerPowerCoeff_eq_mul hm k r hr.le, ← h1, show k - 2 * r = 0 by omega,
    zonalScalarPolynomial, ← mul_assoc, ← C_mul]
  congr 2
  push_cast
  ring

/-! ## The decomposition -/

/-- **The Fischer decomposition of `⟨u, x⟩^k/k!` into zonal monogenics** [BDeSS03, §5, p. 10]:
`∑_{s=0}^k u^s Z_{k,s}(u, x) x^s = (1/k!) ⟨u, x⟩^k` for all `u, x ∈ ℝ^m`, `m ≥ 3`. -/
theorem sum_ι_pow_mul_fischerZonalMonogenic_mul_ι_pow (hm : 3 ≤ m) (k : ℕ)
    (u x : EuclideanPoint m) :
    ∑ s ∈ range (k + 1), ιₘ u ^ s * fischerZonalMonogenic m k s u x * ιₘ x ^ s =
      algebraMap ℝ _ ((u ⬝ᵥ x) ^ k / k.factorial) := by
  rw [sum_range_succ_eq_sum_two_mul]
  have hpair : ∀ r ∈ range (k / 2 + 1),
      (ιₘ u ^ (2 * r) * fischerZonalMonogenic m k (2 * r) u x * ιₘ x ^ (2 * r) +
        if 2 * r + 1 ≤ k then
          ιₘ u ^ (2 * r + 1) * fischerZonalMonogenic m k (2 * r + 1) u x * ιₘ x ^ (2 * r + 1)
        else 0) =
      algebraMap ℝ _ (weightedHomogenization k
        (C (gegenbauerPowerCoeff ((m : ℝ) / 2 - 1) k r) *
          gegenbauerPolynomial ((m : ℝ) / 2 - 1) (k - 2 * r)) (u ⬝ᵥ x)
        (euclideanNormSq u * euclideanNormSq x)) := by
    intro r hr
    rw [mem_range] at hr
    by_cases h : 2 * r + 1 ≤ k
    · rw [ite_eq_left h, ι_pow_mul_fischerZonalMonogenic_mul_ι_pow_two_mul u x (by omega),
        ι_pow_mul_fischerZonalMonogenic_mul_ι_pow_two_mul_add_one u x h,
        ← fischerZonal_pair_scalar hm h, weightedHomogenization_add, map_add]
      have hW := congrArg (fun f => weightedHomogenization (k - 1) f (u ⬝ᵥ x)
        (euclideanNormSq u * euclideanNormSq x)) (fischerZonal_pair_bivector hm h)
      simp only [weightedHomogenization_add, weightedHomogenization_zero] at hW
      rw [add_add_add_comm, ← add_smul, hW, zero_smul, add_zero]
    · rw [ite_eq_right h, add_zero,
        ι_pow_mul_fischerZonalMonogenic_mul_ι_pow_two_mul u x (by omega),
        fischerZonal_last_scalar hm (by omega : 2 * r = k), show k - 2 * r = 0 by omega,
        zonalBivectorPolynomial_zero, mul_zero, weightedHomogenization_zero, zero_smul, add_zero]
  rw [sum_congr rfl hpair, ← map_sum, ← weightedHomogenization_sum, ← gegenbauerPowerSum,
    ← X_pow_div_factorial_eq_sum_gegenbauerPolynomial (by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith), weightedHomogenization_C_mul, weightedHomogenization_X_pow, div_eq_inv_mul]

/-! ## Smoothness and coordinate derivatives of the zonal forms -/

/-- `H_k f(φ, ψ)` is as smooth as `φ` and `ψ`. -/
theorem contDiff_weightedHomogenization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (k : ℕ) (f : ℝ[X]) {φ ψ : E → ℝ} (hφ : ContDiff ℝ n φ)
    (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (fun y => weightedHomogenization k f (φ y) (ψ y)) := by
  unfold weightedHomogenization
  fun_prop

/-- `y ↦ ⟨y, x⟩` is smooth. -/
theorem contDiff_dotProduct_const {n : WithTop ℕ∞} (x : EuclideanPoint m) :
    ContDiff ℝ n (fun y : EuclideanPoint m => y ⬝ᵥ x) := by
  simp only [dotProduct]
  fun_prop

/-- A sum `∑ᵢ φᵢ Gᵢ` of smooth real functions times constants is smooth. -/
theorem cliffordSmooth_sum_smul_const {ι : Type*} [Fintype ι] {φ : ι → EuclideanPoint m → ℝ}
    (hφ : ∀ i, ContDiff ℝ ⊤ (φ i)) (G : ι → EuclideanCliffordAlgebra m) :
    CliffordSmooth (fun y => ∑ i, φ i y • G i) := by
  unfold CliffordSmooth
  simp only [map_sum, map_smul]
  exact ContDiff.sum fun i _ => ((hφ i).of_le le_top).smul contDiff_const

/-- `∂ₗ (∑ᵢ φᵢ Gᵢ) = ∑ᵢ (∂ₗ φᵢ) Gᵢ` at a point, for constants `Gᵢ`. -/
theorem smoothPartial_sum_smul_const_apply {ι : Type*} [Fintype ι] (l : Fin m)
    (u : EuclideanPoint m) (φ : ι → EuclideanPoint m → ℝ) (φ' : ι → ℝ)
    (G : ι → EuclideanCliffordAlgebra m)
    (hφ : ∀ i, HasDerivAt (fun t => φ i (Function.update u l t)) (φ' i) (u l)) :
    smoothPartial l (fun y => ∑ i, φ i y • G i) u = ∑ i, φ' i • G i := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  rw [smoothPartial, LinearEquiv.apply_symm_apply]
  funext s
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (HasDerivAt.fun_sum fun i _ => (hφ i).mul_const _).deriv

/-- `a + b (y ∧ x) = (a + b⟨y, x⟩) + ∑ᵢ (b yᵢ) eᵢ x`. -/
theorem algebraMap_add_smul_wedgeBivector_eq_sum (a b : ℝ) (y x : EuclideanPoint m) :
    algebraMap ℝ _ a + b • wedgeBivector y x =
      ∑ o : Option (Fin m), (o.elim (a + b * (y ⬝ᵥ x)) fun i => b * y i) •
        (o.elim 1 fun i => ιₘ (standardBasisVector i) * ιₘ x) := by
  rw [Fintype.sum_option]
  simp only [Option.elim]
  rw [wedgeBivector_eq_ι_mul_ι_add, ι_eq_sum_smul_generator y, sum_mul]
  simp only [Algebra.algebraMap_eq_smul_one, smul_add, Finset.smul_sum, smul_mul_assoc, smul_smul,
    add_smul]
  abel

/-- The derivative of `⟨y, x⟩` along the `l`-th coordinate line. -/
theorem hasDerivAt_update_dotProduct (u x : EuclideanPoint m) (l : Fin m) :
    HasDerivAt (fun t => Function.update u l t ⬝ᵥ x) (x l) (u l) := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_pi.1 (hasDerivAt_update u l (u l)) i).mul_const (x i)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact h

/-- **The Dirac operator on the zonal forms** `F(y) = H_a f(q, P) + H_b g(q, P)(y ∧ x)`,
`q = ⟨y, x⟩`, `P = |y|²|x|²`:
`∂F = (∂_q H_a f − q ∂_q H_b g − 2P ∂_P H_b g + (1 − m) H_b g) x +
|x|² (2 ∂_P H_a f + ∂_q H_b g + 2q ∂_P H_b g) y`. -/
theorem smoothDirac_zonalForm (a b : ℕ) (f g : ℝ[X]) (x u : EuclideanPoint m) :
    smoothDirac (fun y => algebraMap ℝ _ (weightedHomogenization a f (y ⬝ᵥ x)
        (euclideanNormSq y * euclideanNormSq x)) +
        weightedHomogenization b g (y ⬝ᵥ x) (euclideanNormSq y * euclideanNormSq x) •
          wedgeBivector y x) u =
      (weightedHomogenizationDerivQ a f (u ⬝ᵥ x) (euclideanNormSq u * euclideanNormSq x) -
          (u ⬝ᵥ x) * weightedHomogenizationDerivQ b g (u ⬝ᵥ x)
            (euclideanNormSq u * euclideanNormSq x) -
          2 * (euclideanNormSq u * euclideanNormSq x) * weightedHomogenizationDerivP b g (u ⬝ᵥ x)
            (euclideanNormSq u * euclideanNormSq x) +
          (1 - m) * weightedHomogenization b g (u ⬝ᵥ x) (euclideanNormSq u * euclideanNormSq x)) •
        ιₘ x +
      (euclideanNormSq x * (2 * weightedHomogenizationDerivP a f (u ⬝ᵥ x)
            (euclideanNormSq u * euclideanNormSq x) +
          weightedHomogenizationDerivQ b g (u ⬝ᵥ x) (euclideanNormSq u * euclideanNormSq x) +
          2 * (u ⬝ᵥ x) * weightedHomogenizationDerivP b g (u ⬝ᵥ x)
            (euclideanNormSq u * euclideanNormSq x))) • ιₘ u := by
  set q := u ⬝ᵥ x
  set P := euclideanNormSq u * euclideanNormSq x
  set A := weightedHomogenization a f q P
  set B := weightedHomogenization b g q P
  set QA := weightedHomogenizationDerivQ a f q P
  set PA := weightedHomogenizationDerivP a f q P
  set QB := weightedHomogenizationDerivQ b g q P
  set PB := weightedHomogenizationDerivP b g q P
  have hpartial : ∀ l : Fin m, smoothPartial l (fun y => algebraMap ℝ _ (weightedHomogenization a f
      (y ⬝ᵥ x) (euclideanNormSq y * euclideanNormSq x)) +
        weightedHomogenization b g (y ⬝ᵥ x) (euclideanNormSq y * euclideanNormSq x) •
          wedgeBivector y x) u =
      (QA * x l + PA * (2 * u l * euclideanNormSq x) +
          (QB * x l + PB * (2 * u l * euclideanNormSq x)) * q + B * x l) •
          (1 : EuclideanCliffordAlgebra m) +
        (QB * x l + PB * (2 * u l * euclideanNormSq x)) • (ιₘ u * ιₘ x) +
        B • (ιₘ (standardBasisVector l) * ιₘ x) := by
    intro l
    simp_rw [algebraMap_add_smul_wedgeBivector_eq_sum]
    have hq := hasDerivAt_update_dotProduct u x l
    have hP := (hasDerivAt_euclideanNormSq_update u l).mul_const (euclideanNormSq x)
    have hA := hasDerivAt_weightedHomogenization a f hq hP
    have hB := hasDerivAt_weightedHomogenization b g hq hP
    simp only [Function.update_eq_self] at hA hB
    have hcoord : ∀ i, HasDerivAt (fun t => Function.update u l t i)
        ((Pi.single l (1 : ℝ) : Fin m → ℝ) i) (u l) :=
      fun i => hasDerivAt_pi.1 (hasDerivAt_update u l (u l)) i
    rw [smoothPartial_sum_smul_const_apply l u _
      (fun o => o.elim ((QA * x l + PA * (2 * u l * euclideanNormSq x)) +
          ((QB * x l + PB * (2 * u l * euclideanNormSq x)) * q + B * x l))
        fun i => (QB * x l + PB * (2 * u l * euclideanNormSq x)) * u i +
          B * (Pi.single l (1 : ℝ) : Fin m → ℝ) i)]
    · rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [ι_eq_sum_smul_generator u, sum_mul]
      simp only [add_smul, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_mul_assoc,
        Finset.smul_sum, smul_smul]
      abel
    · intro o
      rcases o with _ | i
      · simpa only [Option.elim, Function.update_eq_self] using hA.fun_add (hB.fun_mul hq)
      · simpa only [Option.elim, Function.update_eq_self] using hB.fun_mul (hcoord i)
  simp only [smoothDirac, hpartial, smul_eq_mul, mul_add, mul_smul_comm, mul_one,
    Finset.sum_add_distrib]
  have hgen : ∀ l : Fin m, ιₘ (standardBasisVector l) * (ιₘ (standardBasisVector l) * ιₘ x) =
      -ιₘ x := fun l => by rw [← mul_assoc, gen_mul_gen_self, neg_one_mul]
  simp only [hgen, smul_neg, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show ∑ l : Fin m, (QB * x l + PB * (2 * u l * euclideanNormSq x)) •
        (ιₘ (standardBasisVector l) * (ιₘ u * ιₘ x)) =
      (∑ l : Fin m, (QB * x l + PB * (2 * u l * euclideanNormSq x)) •
        ιₘ (standardBasisVector l)) * (ιₘ u * ιₘ x) by
      rw [sum_mul]; simp only [smul_mul_assoc]]
  rw [← ι_eq_sum_smul_generator, ← ι_eq_sum_smul_generator]
  have hv1 : (fun l => QA * x l + PA * (2 * u l * euclideanNormSq x) +
      (QB * x l + PB * (2 * u l * euclideanNormSq x)) * q + B * x l) =
      (QA + q * QB + B) • x + (2 * euclideanNormSq x * (PA + q * PB)) • u := by
    funext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hv2 : (fun l => QB * x l + PB * (2 * u l * euclideanNormSq x)) =
      QB • x + (2 * euclideanNormSq x * PB) • u := by
    funext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hxux : ιₘ x * (ιₘ u * ιₘ x) = euclideanNormSq x • ιₘ u - (2 * q) • ιₘ x := by
    have h := ι_mul_ι_add_ι_mul_ι x u
    rw [dotProduct_comm] at h
    rw [← mul_assoc, show ιₘ x * ιₘ u = algebraMap ℝ _ (-2 * q) - ιₘ u * ιₘ x by
      rw [← h]; abel, sub_mul, mul_assoc, ι_mul_ι_self, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    module
  have huux : ιₘ u * (ιₘ u * ιₘ x) = (-euclideanNormSq u) • ιₘ x := by
    rw [← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul]
  rw [hv1, hv2]
  simp only [map_add, map_smul, add_mul, smul_mul_assoc, hxux, huux]
  simp only [P]
  module

/-- The zonal forms are smooth. -/
theorem cliffordSmooth_zonalForm (a b : ℕ) (f g : ℝ[X]) (x : EuclideanPoint m) :
    CliffordSmooth (fun y => algebraMap ℝ _ (weightedHomogenization a f (y ⬝ᵥ x)
        (euclideanNormSq y * euclideanNormSq x)) +
        weightedHomogenization b g (y ⬝ᵥ x) (euclideanNormSq y * euclideanNormSq x) •
          wedgeBivector y x) := by
  have hP : ContDiff ℝ ⊤ (fun y : EuclideanPoint m => euclideanNormSq y * euclideanNormSq x) :=
    contDiff_euclideanNormSq.mul contDiff_const
  have hA := contDiff_weightedHomogenization a f (contDiff_dotProduct_const x) hP
  have hB := contDiff_weightedHomogenization b g (contDiff_dotProduct_const x) hP
  set φ : Option (Fin m) → EuclideanPoint m → ℝ := fun o y => o.elim
    (weightedHomogenization a f (y ⬝ᵥ x) (euclideanNormSq y * euclideanNormSq x) +
      weightedHomogenization b g (y ⬝ᵥ x) (euclideanNormSq y * euclideanNormSq x) * (y ⬝ᵥ x))
    fun i => weightedHomogenization b g (y ⬝ᵥ x) (euclideanNormSq y * euclideanNormSq x) * y i
    with hφ
  have hF : (fun y => algebraMap ℝ _ (weightedHomogenization a f (y ⬝ᵥ x)
        (euclideanNormSq y * euclideanNormSq x)) +
        weightedHomogenization b g (y ⬝ᵥ x) (euclideanNormSq y * euclideanNormSq x) •
          wedgeBivector y x) = fun y => ∑ o, φ o y •
        (o.elim 1 fun i => ιₘ (standardBasisVector i) * ιₘ x) :=
    funext fun y => algebraMap_add_smul_wedgeBivector_eq_sum _ _ y x
  rw [hF]
  refine cliffordSmooth_sum_smul_const (fun o => ?_) _
  rcases o with _ | i
  · exact hA.add (hB.mul (contDiff_dotProduct_const x))
  · exact hB.mul (contDiff_apply ℝ (fun _ => ℝ) i)

/-! ## Monogenicity -/

/-- `f_{n+1}' = (n + m − 1) g_{n+1}`. -/
theorem derivative_zonalScalarPolynomial_succ (m n : ℕ) :
    derivative (zonalScalarPolynomial m (n + 1)) =
      C ((n : ℝ) + m - 1) * zonalBivectorPolynomial m (n + 1) := by
  rw [zonalScalarPolynomial, zonalBivectorPolynomial, derivative_C_mul, ← mul_assoc, ← C_mul]
  congr 2
  push_cast
  ring

/-- The Gegenbauer equation in the form needed for `∂_u Z_k = 0`:
`(n + 2) f − t f' + g' + t((n + 1) g − t g') = 0` for `f = f_{n+2}`, `g = g_{n+2}`. -/
theorem zonalPolynomial_differentialEquation (m n : ℕ) :
    C ((n : ℝ) + 2) * zonalScalarPolynomial m (n + 2) -
        X * derivative (zonalScalarPolynomial m (n + 2)) +
        derivative (zonalBivectorPolynomial m (n + 2)) +
        X * (C ((n : ℝ) + 1) * zonalBivectorPolynomial m (n + 2) -
          X * derivative (zonalBivectorPolynomial m (n + 2))) = 0 := by
  have ode := gegenbauerPolynomial_differentialEquation ((m : ℝ) / 2 - 1) (n + 2)
  rw [show 2 * ((m : ℝ) / 2 - 1) + 1 = m - 1 by ring,
    show ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) + 2 * ((m : ℝ) / 2 - 1)) = (n + 2) * (n + m) by
      push_cast; ring] at ode
  simp only [zonalScalarPolynomial, zonalBivectorPolynomial, derivative_C_mul] at ode ⊢
  simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one, Nat.cast_add,
    Nat.cast_ofNat] at ode ⊢
  set c := C (zonalMonogenicConstant m (n + 2))
  set G := gegenbauerPolynomial ((m : ℝ) / 2 - 1) (n + 2)
  linear_combination c * ode

/-- **`Z_k` is left monogenic in `u`**, with every real multiple: `∂_u (c Z_k(u, x)) = 0`. -/
theorem smoothDirac_smul_zonalMonogenic (c : ℝ) (k : ℕ) (x : EuclideanPoint m) :
    smoothDirac (fun u => c • zonalMonogenic m k u x) = 0 := by
  funext u
  simp_rw [smul_zonalMonogenic]
  rw [smoothDirac_zonalForm]
  set q := u ⬝ᵥ x
  set P := euclideanNormSq u * euclideanNormSq x
  have hX : weightedHomogenizationDerivQ k (C c * zonalScalarPolynomial m k) q P -
      q * weightedHomogenizationDerivQ (k - 1) (C c * zonalBivectorPolynomial m k) q P -
      2 * P * weightedHomogenizationDerivP (k - 1) (C c * zonalBivectorPolynomial m k) q P +
      (1 - m) * weightedHomogenization (k - 1) (C c * zonalBivectorPolynomial m k) q P = 0 := by
    have E := weightedHomogenization_euler (k - 1) (C c * zonalBivectorPolynomial m k) q P
    rcases k with _ | n
    · simp [zonalBivectorPolynomial_zero, weightedHomogenizationDerivQ,
        weightedHomogenizationDerivP, weightedHomogenization]
    · rw [Nat.add_sub_cancel] at E ⊢
      have h := congrArg (fun f => weightedHomogenization n f q P)
        (derivative_zonalScalarPolynomial_succ m n)
      simp only [weightedHomogenization_C_mul] at h
      rw [weightedHomogenizationDerivQ_succ, derivative_C_mul]
      simp only [weightedHomogenization_C_mul] at E ⊢
      rw [h]
      linear_combination -E
  have hU : 2 * weightedHomogenizationDerivP k (C c * zonalScalarPolynomial m k) q P +
      weightedHomogenizationDerivQ (k - 1) (C c * zonalBivectorPolynomial m k) q P +
      2 * q * weightedHomogenizationDerivP (k - 1) (C c * zonalBivectorPolynomial m k) q P = 0 := by
    rcases k with _ | _ | n
    · simp [weightedHomogenizationDerivP_zero, weightedHomogenizationDerivQ_zero]
    · simp [weightedHomogenizationDerivP_zero, weightedHomogenizationDerivP_one,
        weightedHomogenizationDerivQ_zero]
    · rw [show n + 2 - 1 = n + 1 from rfl, two_mul_weightedHomogenizationDerivP_add_two,
        weightedHomogenizationDerivQ_succ, two_mul_mul_weightedHomogenizationDerivP_succ,
        ← weightedHomogenization_add, ← weightedHomogenization_add]
      have h := zonalPolynomial_differentialEquation m n
      have h' : C ((n : ℝ) + 2) * (C c * zonalScalarPolynomial m (n + 2)) -
          X * derivative (C c * zonalScalarPolynomial m (n + 2)) +
          derivative (C c * zonalBivectorPolynomial m (n + 2)) +
          X * (C ((n : ℝ) + 1) * (C c * zonalBivectorPolynomial m (n + 2)) -
            X * derivative (C c * zonalBivectorPolynomial m (n + 2))) = 0 := by
        simp only [derivative_C_mul]
        linear_combination C c * h
      rw [h', weightedHomogenization_zero]
  rw [hX, hU, mul_zero, zero_smul, zero_smul, add_zero]
  rfl

/-- `Z_{k,s}` in the zonal form. -/
theorem fischerZonalMonogenic_eq (k s : ℕ) (u x : EuclideanPoint m) :
    fischerZonalMonogenic m k s u x =
      algebraMap ℝ _ (weightedHomogenization (k - s)
          (C (fischerZonalDenominator m s (k - s))⁻¹ * zonalScalarPolynomial m (k - s)) (u ⬝ᵥ x)
          (euclideanNormSq u * euclideanNormSq x)) +
        weightedHomogenization (k - s - 1)
          (C (fischerZonalDenominator m s (k - s))⁻¹ * zonalBivectorPolynomial m (k - s))
          (u ⬝ᵥ x) (euclideanNormSq u * euclideanNormSq x) • wedgeBivector u x :=
  smul_zonalMonogenic _ _ u x

/-- **`Z_{k,s}(u, x)` is left monogenic in `u`** [BDeSS03, §5, p. 10]: smooth, and
`∂_u Z_{k,s}(u, x) = 0`. -/
theorem smoothMonogenic_fischerZonalMonogenic (k s : ℕ) (x : EuclideanPoint m) :
    SmoothMonogenic (fun u => fischerZonalMonogenic m k s u x) := by
  refine ⟨?_, smoothDirac_smul_zonalMonogenic _ _ x⟩
  simp_rw [fischerZonalMonogenic_eq]
  exact cliffordSmooth_zonalForm _ _ _ _ x

/-- Reversion exchanges the arguments of `u ∧ x`. -/
theorem reverse_wedgeBivector (u x : EuclideanPoint m) :
    CliffordAlgebra.reverse (wedgeBivector u x) = wedgeBivector x u := by
  rw [wedgeBivector, wedgeBivector, map_smul, map_sub, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι]

/-- **Reversion exchanges the arguments of `Z_k`**: `(Z_k(u, x))~ = Z_k(x, u)`. -/
theorem reverse_zonalMonogenic (k : ℕ) (u x : EuclideanPoint m) :
    CliffordAlgebra.reverse (zonalMonogenic m k u x) = zonalMonogenic m k x u := by
  rw [zonalMonogenic, zonalMonogenic, map_add, map_smul, CliffordAlgebra.reverse.commutes,
    reverse_wedgeBivector, dotProduct_comm, mul_comm (euclideanNormSq u)]

/-- Reversion exchanges the arguments of `Z_{k,s}`. -/
theorem reverse_fischerZonalMonogenic (k s : ℕ) (u x : EuclideanPoint m) :
    CliffordAlgebra.reverse (fischerZonalMonogenic m k s u x) =
      fischerZonalMonogenic m k s x u := by
  rw [fischerZonalMonogenic, fischerZonalMonogenic, map_smul, reverse_zonalMonogenic]

/-- `x ↦ Z_{k,s}(u, x)` is smooth. -/
theorem cliffordSmooth_fischerZonalMonogenic_right (k s : ℕ) (u : EuclideanPoint m) :
    CliffordSmooth (fun x => fischerZonalMonogenic m k s u x) := by
  have h := (smoothMonogenic_fischerZonalMonogenic k s u).1.comp_linearMap
    (CliffordAlgebra.reverse (Q := euclideanQuadraticForm m))
  simpa only [reverse_fischerZonalMonogenic] using h

/-- **`Z_{k,s}(u, x)` is right monogenic in `x`** [BDeSS03, §5, p. 10]:
`Z_{k,s}(u, x) ∂_x = ∑ⱼ ∂_{xⱼ} Z_{k,s}(u, x) eⱼ = 0`. -/
theorem smoothRightDirac_fischerZonalMonogenic (k s : ℕ) (u : EuclideanPoint m) :
    smoothRightDirac (fun x => fischerZonalMonogenic m k s u x) = 0 := by
  funext y
  rw [smoothRightDirac_apply_eq_reverse
    ((cliffordSmooth_fischerZonalMonogenic_right k s u).differentiable_cliffordCoordinates y)]
  have h : smoothReverse (fun x => fischerZonalMonogenic m k s u x) =
      fun x => fischerZonalMonogenic m k s x u :=
    funext fun x => reverse_fischerZonalMonogenic k s u x
  rw [h, (smoothMonogenic_fischerZonalMonogenic k s u).2]
  simp

/-- Right monogenicity at every point, in the library's pointwise form. -/
theorem smoothRightMonogenicAt_fischerZonalMonogenic (k s : ℕ) (u y : EuclideanPoint m) :
    SmoothRightMonogenicAt (fun x => fischerZonalMonogenic m k s u x) y :=
  ⟨(cliffordSmooth_fischerZonalMonogenic_right k s u).contDiffAt,
    congrFun (smoothRightDirac_fischerZonalMonogenic k s u) y⟩

/-! ## Homogeneity -/

/-- `(cu) ∧ x = c (u ∧ x)`. -/
theorem wedgeBivector_smul_left (c : ℝ) (u x : EuclideanPoint m) :
    wedgeBivector (c • u) x = c • wedgeBivector u x := by
  rw [wedgeBivector, wedgeBivector, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    smul_comm]

/-- `u ∧ (cx) = c (u ∧ x)`. -/
theorem wedgeBivector_smul_right (c : ℝ) (u x : EuclideanPoint m) :
    wedgeBivector u (c • x) = c • wedgeBivector u x := by
  rw [wedgeBivector, wedgeBivector, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    smul_comm]

/-- `Z_k(cu, x) = c^k Z_k(u, x)`. -/
theorem zonalMonogenic_smul_left (k : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    zonalMonogenic m k (c • u) x = c ^ k • zonalMonogenic m k u x := by
  rw [zonalMonogenic, zonalMonogenic, smul_dotProduct, euclideanNormSq_smul, smul_eq_mul,
    mul_assoc, weightedHomogenization_mul_mul_sq, weightedHomogenization_mul_mul_sq,
    wedgeBivector_smul_left, smul_add, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul, smul_smul]
  rcases k with _ | k
  · simp [zonalBivectorPolynomial_zero, weightedHomogenization_zero]
  · rw [Nat.add_sub_cancel, pow_succ]
    congr 2
    ring

/-- `Z_k(u, cx) = c^k Z_k(u, x)`. -/
theorem zonalMonogenic_smul_right (k : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    zonalMonogenic m k u (c • x) = c ^ k • zonalMonogenic m k u x := by
  rw [zonalMonogenic, zonalMonogenic, dotProduct_smul, euclideanNormSq_smul, smul_eq_mul,
    mul_left_comm, weightedHomogenization_mul_mul_sq, weightedHomogenization_mul_mul_sq,
    wedgeBivector_smul_right, smul_add, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul, smul_smul]
  rcases k with _ | k
  · simp [zonalBivectorPolynomial_zero, weightedHomogenization_zero]
  · rw [Nat.add_sub_cancel, pow_succ]
    congr 2
    ring

/-- **`Z_{k,s}` is homogeneous of degree `k − s` in `u`** [BDeSS03, §5, p. 10]. -/
theorem fischerZonalMonogenic_smul_left (k s : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    fischerZonalMonogenic m k s (c • u) x = c ^ (k - s) • fischerZonalMonogenic m k s u x := by
  rw [fischerZonalMonogenic, fischerZonalMonogenic, zonalMonogenic_smul_left, smul_comm]

/-- **`Z_{k,s}` is homogeneous of degree `k − s` in `x`** [BDeSS03, §5, p. 10]. -/
theorem fischerZonalMonogenic_smul_right (k s : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    fischerZonalMonogenic m k s u (c • x) = c ^ (k - s) • fischerZonalMonogenic m k s u x := by
  rw [fischerZonalMonogenic, fischerZonalMonogenic, zonalMonogenic_smul_right, smul_comm]

/-! ## The printed form of `Z_k` -/

/-- `(C_{n+1}^{m/2−1})' = (m − 2) C_n^{m/2}`. -/
theorem derivative_gegenbauerPolynomial_zonal (m n : ℕ) :
    derivative (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (n + 1)) =
      C ((m : ℝ) - 2) * gegenbauerPolynomial ((m : ℝ) / 2) n := by
  rw [derivative_gegenbauerPolynomial, show (m : ℝ) / 2 - 1 + 1 = (m : ℝ) / 2 by ring,
    show 2 * ((m : ℝ) / 2 - 1) = m - 2 by ring]

/-- **`Z_k` by the explicit Gegenbauer sums**: for `k ≥ 1`, `q = ⟨u, x⟩`, `P = |u|²|x|²`,
`Z_k = c_k ((k + m − 2) ∑_j (−1)^j (m/2 − 1)_{k−j}/(j!(k−2j)!) (2q)^{k−2j} P^j +
(m − 2) ∑_j (−1)^j (m/2)_{k−1−j}/(j!(k−1−2j)!) (2q)^{k−1−2j} P^j (u ∧ x))`: the homogenized
`(|u||x|)^k C_k^{m/2−1}(t)` and `(|u||x|)^{k−1} C_{k−1}^{m/2}(t)`. -/
theorem zonalMonogenic_succ_eq_sum (n : ℕ) (u x : EuclideanPoint m) :
    zonalMonogenic m (n + 1) u x = zonalMonogenicConstant m (n + 1) •
      (algebraMap ℝ _ (((n + 1 : ℕ) + (m : ℝ) - 2) *
          ∑ j ∈ range ((n + 1) / 2 + 1), (-1) ^ j *
            (ascPochhammer ℝ (n + 1 - j)).eval ((m : ℝ) / 2 - 1) /
              ((j.factorial : ℝ) * ((n + 1 - 2 * j).factorial : ℝ)) *
            (2 * (u ⬝ᵥ x)) ^ (n + 1 - 2 * j) * (euclideanNormSq u * euclideanNormSq x) ^ j) +
        (((m : ℝ) - 2) *
          ∑ j ∈ range (n / 2 + 1), (-1) ^ j * (ascPochhammer ℝ (n - j)).eval ((m : ℝ) / 2) /
              ((j.factorial : ℝ) * ((n - 2 * j).factorial : ℝ)) *
            (2 * (u ⬝ᵥ x)) ^ (n - 2 * j) * (euclideanNormSq u * euclideanNormSq x) ^ j) •
          wedgeBivector u x) := by
  rw [zonalMonogenic, zonalScalarPolynomial, zonalBivectorPolynomial,
    derivative_gegenbauerPolynomial_zonal, Nat.add_sub_cancel, weightedHomogenization_C_mul,
    ← mul_assoc, ← C_mul, weightedHomogenization_C_mul, weightedHomogenization_gegenbauerPolynomial,
    weightedHomogenization_gegenbauerPolynomial, smul_add, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul]
  congr 2 <;> ring

/-- The weighted homogenizations at `q = ρt`, `P = ρ²`. -/
theorem zonalMonogenic_eq_of_eq_mul {k : ℕ} (hk : 1 ≤ k) {u x : EuclideanPoint m} {ρ t : ℝ}
    (hρ : ρ ≠ 0) (hq : u ⬝ᵥ x = ρ * t) (hP : euclideanNormSq u * euclideanNormSq x = ρ ^ 2) :
    zonalMonogenic m k u x = (zonalMonogenicConstant m k * ρ ^ k) •
      (algebraMap ℝ _ (((k : ℝ) + m - 2) * (gegenbauerPolynomial ((m : ℝ) / 2 - 1) k).eval t) +
        (((m : ℝ) - 2) / ρ * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t) •
          wedgeBivector u x) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [zonalMonogenic, hq, hP, zonalScalarPolynomial, zonalBivectorPolynomial,
    weightedHomogenization_C_mul, weightedHomogenization_C_mul,
    weightedHomogenization_mul_sq (fun i h => coeff_gegenbauerPolynomial_ne_zero h),
    weightedHomogenization_mul_sq (fun i h => coeff_derivative_gegenbauerPolynomial_ne_zero h),
    derivative_gegenbauerPolynomial_zonal, Nat.add_sub_cancel, eval_mul, eval_C, smul_add,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul]
  congr 2
  · ring
  · field_simp
    ring

/-- **The printed form of `Z_k`** [BDeSS03, §5, p. 10], `k ≥ 1`, `u, x ≠ 0`:
`Z_k(u, x) = Γ(m/2 − 1)/(2^{k+1} Γ(k + m/2)) (|u||x|)^k ((k + m − 2) C_k^{m/2−1}(t) +
(m − 2) (u ∧ x)/(|u||x|) C_{k−1}^{m/2}(t))`, `t = ⟨u, x⟩/(|u||x|)`. -/
theorem zonalMonogenic_eq_gegenbauer {k : ℕ} (hk : 1 ≤ k) {u x : EuclideanPoint m} (hu : u ≠ 0)
    (hx : x ≠ 0) :
    zonalMonogenic m k u x =
      (Real.Gamma ((m : ℝ) / 2 - 1) / (2 ^ (k + 1) * Real.Gamma ((k : ℝ) + m / 2)) *
          (Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x)) ^ k) •
        (algebraMap ℝ _ (((k : ℝ) + m - 2) * (gegenbauerPolynomial ((m : ℝ) / 2 - 1) k).eval
            ((u ⬝ᵥ x) / (Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x)))) +
          (((m : ℝ) - 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval
              ((u ⬝ᵥ x) / (Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x)))) •
            ((Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x))⁻¹ •
              wedgeBivector u x)) := by
  have hρ : Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (euclideanNormSq_pos hu)).ne'
      (Real.sqrt_pos.mpr (euclideanNormSq_pos hx)).ne'
  rw [zonalMonogenic_eq_of_eq_mul hk hρ (mul_div_cancel₀ _ hρ).symm (by
    rw [mul_pow, Real.sq_sqrt (euclideanNormSq_nonneg u), Real.sq_sqrt (euclideanNormSq_nonneg x)]),
    zonalMonogenicConstant, smul_smul]
  congr 3
  ring

/-- `Z_0 = c_0 (m − 2)`, the printed `Z_0` with `C_{−1} = 0`. -/
theorem zonalMonogenic_zero_eq (u x : EuclideanPoint m) :
    zonalMonogenic m 0 u x = algebraMap ℝ _ (zonalMonogenicConstant m 0 * ((m : ℝ) - 2)) := by
  simp [zonalMonogenic, zonalScalarPolynomial, zonalBivectorPolynomial_zero,
    weightedHomogenization]

/-- `Z_0 = 1` for `m ≥ 3`. -/
theorem zonalMonogenic_zero (hm : 3 ≤ m) (u x : EuclideanPoint m) : zonalMonogenic m 0 u x = 1 := by
  rw [zonalMonogenic_zero_eq, zonalMonogenicConstant_eq hm]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) / 2 - 1 ≠ 0 := by linarith
  have h2 : (m : ℝ) - 2 ≠ 0 := by linarith
  simp only [zero_add, pow_one, ascPochhammer_one, eval_X]
  rw [show 1 / (2 * ((m : ℝ) / 2 - 1)) * ((m : ℝ) - 2) = 1 by field_simp, map_one]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteL2
public import CliffordAnalysis.Euclidean.BivectorLie

/-!
# The Clifford–Hermite transform

[BDeSS03, §6] builds a higher-dimensional Hermite transform of a real signal `L` on `ℝᵐ` from the
radial Clifford–Hermite polynomials `H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}` and the window
`V^σ(x) = e^{−|x|²/(2σ²)}`, `σ > 0`.  This file states its objects and proves its displayed
identities, together with the generalized polynomials `H_{n,k}` and constants `γ_{n,k}` of
[BDeSS03, §7], which the radial ones are the case `k = 0` of.

## Main definitions

* `cliffordHermiteWindow σ x` — the window `V^σ(x) = e^{−|x|²/(2σ²)}`;
* `cliffordHermiteWeight σ P x` — the weight `W^σ(x) = ∑_{p ∈ P} V^σ(x − p)` of a sampling set `P`;
* `cliffordHermiteRadial m k n x` — the polynomial `H_{n,k}(x) = H_{n,m+2k,0}(x)`, the radial
  Hermite polynomial of `ℝ^{m+2k}` in the vector variable of `ℝᵐ`, so that
  `H_{n,k}(x) P_k(x) = H_n(P_k)(x)` for an inner spherical monogenic `P_k` of degree `k`; the
  radial `H_n` is `cliffordHermiteRadial m 0 n`;
* `cliffordHermiteTransformConst m n k` — `γ_{n,k}`, with `γ_n = γ_{n,0}`;
* `cliffordHermiteTransformFunction σ n x` — `K_n^σ(x) = V^σ(x) H_n(√2 x/σ)`;
* `cliffordHermiteCoeff σ L n p` — the Clifford–Hermite coefficients
  `L_n^σ(p) = 2^{m/2}/(σᵐ γ_n) ∫ L(x) H_n(√2(x − p)/σ) V^σ(x − p)² dx`;
* `cliffordHermiteFilter σ n x` — the filter functions `D_n^σ(x) = 2^{m/2}/(σᵐ γ_n) H_n(−√2 x/σ) V^σ(−x)²`.

## Main results

* `mul_tsum_cliffordHermiteWindow_div` — the decomposition **(5)** `L = W⁻¹ ∑_p L V^σ(· − p)`;
* `cliffordHermiteRadial_zero_eq_rodrigues` — `H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}`;
* `cliffordHermiteRadial_eq_profile_smul`, `cliffordHermiteRadial_neg`,
  `cliffordConj_cliffordHermiteRadial` — `H_{n,k}(x) = h(|x|²) xⁿ ᵐᵒᵈ ²`, so `H_{n,k}(−x) =
  (−1)ⁿ H_{n,k}(x)` and `H̄_{n,k}(x) = H_{n,k}(−x)`;
* `cliffordHermiteTransformConst_two_mul`, `cliffordHermiteTransformConst_two_mul_add_one` — the
  printed `γ_{2p,k}`, `γ_{2p+1,k}`; `cliffordHermiteTransformConst_eq` — `γ_{n,k}` is the library's
  `cliffordHermiteGamma` times the area `A_m` of `S^{m−1}`;
* `cliffordIntegral_cliffordConj_cliffordHermiteRadial_mul` — **the orthogonality relation**
  `∫ H̄_n(√2x/σ) H_{n'}(√2x/σ) V^σ(x)² dx = σᵐ/2^{m/2} γ_n δ_{nn'}`;
* `cliffordHermiteCoeff_eq_transformFunction` — the second form of `L_n^σ(p)` with `K_n^σ`;
  `cliffordHermiteCoeff_even`, `cliffordHermiteCoeff_odd` — the coefficients are scalar for even
  `n` and vectors for odd `n`;
* `cliffordHermiteFilter_eq`, `cliffordHermiteFilter_eq_iterate_smoothDirac` — the second and third
  forms of `D_n^σ`; `cliffordHermiteCoeff_eq_integral_filter` — `L_n^σ(p) = ∫ D_n^σ(p − x) L(x) dx`.

## The sampling set

[BDeSS03, (5)] takes "`P` a sampling grid in `ℝᵐ`".  Here `P` is any set of points with
`∑_{p ∈ P} V^σ(x − p)` summable, the sum being the weight; for the lattice `Tℤᵐ` it is
`hermiteWeightMulti` of `ClassicalAnalysis/HermiteTransform/HermiteTransformMultiPattern.lean` up to its
normalizing constant.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The window and the weight -/

/-- The window `V^σ(x) = e^{−|x|²/(2σ²)}` of [BDeSS03, §6]. -/
def cliffordHermiteWindow (σ : ℝ) (x : EuclideanPoint m) : ℝ :=
  Real.exp (-euclideanNormSq x / (2 * σ ^ 2))

/-- The weight `W^σ(x) = ∑_{p ∈ P} V^σ(x − p)` of a sampling set `P` [BDeSS03, §6]. -/
def cliffordHermiteWeight (σ : ℝ) (P : Set (EuclideanPoint m)) (x : EuclideanPoint m) : ℝ :=
  ∑' p : P, cliffordHermiteWindow σ (x - (p : EuclideanPoint m))

/-- The window is positive. -/
theorem cliffordHermiteWindow_pos (σ : ℝ) (x : EuclideanPoint m) : 0 < cliffordHermiteWindow σ x :=
  Real.exp_pos _

/-- `V^σ(x)² = e^{−|x|²/σ²}`. -/
theorem cliffordHermiteWindow_sq (σ : ℝ) (x : EuclideanPoint m) :
    cliffordHermiteWindow σ x ^ 2 = Real.exp (-euclideanNormSq x / σ ^ 2) := by
  rw [cliffordHermiteWindow, sq, ← Real.exp_add]
  congr 1
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · field_simp; ring

/-- `V^σ(−x) = V^σ(x)`. -/
theorem cliffordHermiteWindow_neg (σ : ℝ) (x : EuclideanPoint m) :
    cliffordHermiteWindow σ (-x) = cliffordHermiteWindow σ x := by
  rw [cliffordHermiteWindow, euclideanNormSq_neg, cliffordHermiteWindow]

/-- `V^σ(x)² = γ(√2 x/σ)`, `γ` the Gaussian `e^{−|y|²/2}`. -/
theorem cliffordHermiteWindow_sq_eq_gaussian {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanPoint m) :
    cliffordHermiteWindow σ x ^ 2 = gaussian ((√2 / σ) • x) := by
  rw [cliffordHermiteWindow_sq, gaussian, euclideanNormSq_smul, div_pow, Real.sq_sqrt zero_le_two]
  congr 1
  field_simp

/-- **The weight is positive** for a nonempty sampling set with summable translates. -/
theorem cliffordHermiteWeight_pos {σ : ℝ} {P : Set (EuclideanPoint m)} (hP : P.Nonempty)
    {x : EuclideanPoint m} (hs : Summable fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint m))) :
    0 < cliffordHermiteWeight σ P x := by
  obtain ⟨p, hp⟩ := hP
  exact hs.tsum_pos (fun q => (cliffordHermiteWindow_pos σ _).le) ⟨p, hp⟩
    (cliffordHermiteWindow_pos σ _)

/-- **[BDeSS03, (5)]**: `L(x) = W^σ(x)⁻¹ ∑_{p ∈ P} L(x) V^σ(x − p)`, wherever the weight is
nonzero. -/
theorem mul_tsum_cliffordHermiteWindow_div {σ : ℝ} {P : Set (EuclideanPoint m)} (L : EuclideanPoint m → ℝ)
    {x : EuclideanPoint m} (hW : cliffordHermiteWeight σ P x ≠ 0) :
    L x = 1 / cliffordHermiteWeight σ P x * ∑' p : P, L x * cliffordHermiteWindow σ (x - (p : EuclideanPoint m)) := by
  rw [tsum_mul_left, ← cliffordHermiteWeight]
  field_simp

/-! ## The polynomials `H_{n,k}` -/

variable (m) in
/-- **The radial Clifford–Hermite polynomial** `H_{n,k}(x) = H_{n,m+2k,0}(x)` of [BDeSS03, §§5–7]:
the radial Hermite polynomial `hermiteRadial (m + 2k) n` of `ℝ^{m+2k}` evaluated at the vector
variable `x` of `ℝᵐ`.  For `k = 0` it is the radial `H_n(x) = (x − ∂)ⁿ 1`
(`cliffordHermiteRadial_zero`), and for an inner spherical monogenic `P_k` of degree `k`,
`H_{n,k}(x) P_k(x) = H_n(P_k)(x)` (`cliffordHermiteRadial_mul_realize`). -/
def cliffordHermiteRadial (k n : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  Polynomial.aeval (ιₘ x) (hermiteRadial (m + 2 * k) n)

/-- `H_{0,k} = 1`. -/
theorem cliffordHermiteRadial_index_zero (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k 0 x = 1 := by
  simp [cliffordHermiteRadial, hermiteRadial, hermiteCoeff_self]

/-- Realizing `h(x) P` gives `h(x) P(x)`. -/
theorem cliffordPolynomialRealize_aeval_polynomialPosition (h : Polynomial ℝ)
    (P : CliffordPolynomial m) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (Polynomial.aeval (polynomialPositionLinearMap (n := m)) h P) x =
      Polynomial.aeval (ιₘ x) h * cliffordPolynomialRealize m P x := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, hp, hq, map_add, add_mul]
  | monomial j a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
      Module.algebraMap_end_apply, polynomialPositionLinearMap_pow_apply, map_smul,
      Pi.smul_apply, cliffordPolynomialRealize_polynomialPositionPower,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]

/-- **`H_{n,0}` is the radial Clifford–Hermite polynomial** `H_n(x) = ((x − ∂)ⁿ 1)(x)`. -/
theorem cliffordHermiteRadial_zero (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x =
      cliffordPolynomialRealize m (cliffordHermite n (CliffordPolynomial.ofClifford 1)) x := by
  rw [cliffordHermite_ofClifford_one, cliffordPolynomialRealize_aeval_polynomialPosition,
    CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul,
    mul_one]
  rfl

/-- **`H_{n,k}(x) P_k(x) = H_n(P_k)(x)`** for an inner spherical monogenic `P_k` of degree `k`
([DSS92, III.1.2.3, Corollary to Theorem 1]). -/
theorem cliffordHermiteRadial_mul_realize {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (x : EuclideanPoint m) :
    cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x =
      cliffordPolynomialRealize m (cliffordHermite n P) x := by
  rw [cliffordHermite_eq_aeval_hermiteRadial hP hPm, cliffordPolynomialRealize_aeval_polynomialPosition]
  rfl

/-- `∂ᵢ (c f) = c ∂ᵢ f` for a real constant `c`, with no differentiability hypothesis. -/
theorem smoothPartial_real_smul (i : Fin m) (c : ℝ) (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartial i (c • f) = c • smoothPartial i f := by
  funext x
  simp only [smoothPartial, Pi.smul_apply, map_smul]
  rw [← map_smul]
  congr 1
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field']

/-- `∂ (c f) = c ∂ f` for a real constant `c`, with no differentiability hypothesis. -/
theorem smoothDirac_real_smul (c : ℝ) (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothDirac (c • f) = c • smoothDirac f := by
  funext x
  simp only [smoothDirac, smoothPartial_real_smul, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- `∂ⁿ (c f) = c ∂ⁿ f` for a real constant `c`. -/
theorem iterate_smoothDirac_real_smul (n : ℕ) (c : ℝ) (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothDirac^[n] (c • f) = c • smoothDirac^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, smoothDirac_real_smul, Function.iterate_succ_apply']

/-- `(−∂)ⁿ f = (−1)ⁿ ∂ⁿ f`. -/
theorem iterate_neg_smoothDirac (n : ℕ) (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    (fun h => -smoothDirac h)^[n] f = ((-1 : ℝ) ^ n) • smoothDirac^[n] f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', smoothDirac_real_smul,
      pow_succ, mul_comm, mul_smul, neg_one_smul]

/-- **Rodrigues' formula** [BDeSS03, §6]: `H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}`, `∂` the
Dirac operator. -/
theorem cliffordHermiteRadial_zero_eq_rodrigues (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x =
      ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
        (smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x := by
  rw [cliffordHermiteRadial_zero, cliffordPolynomialRealize_cliffordHermite_eq_rodrigues,
    iterate_neg_smoothDirac, Pi.smul_apply, smul_smul, mul_comm]
  simp [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]

/-! ## Parity and conjugation -/

/-- The scalar profile `h` of `H_{n}` in `ℝ^N`: `H(x) = h(|x|²) x^{n mod 2}`,
`h(t) = ∑_{i ≤ ⌊n/2⌋} c(i) (−t)ⁱ` with the coefficients of `hermiteRadial N n`. -/
def hermiteRadialProfile (N n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n / 2 + 1), hermiteCoeff N (n % 2) (n / 2) i * (-t) ^ i

/-- `x^{2i+e} = (−|x|²)ⁱ x^e`. -/
theorem ι_pow_two_mul_add (x : EuclideanPoint m) (i e : ℕ) :
    ιₘ x ^ (2 * i + e) = (-euclideanNormSq x) ^ i • ιₘ x ^ e := by
  rw [pow_add, pow_mul, sq, ι_mul_ι_self, smul_pow, one_pow, smul_mul_assoc, one_mul]

/-- **`H_{n,k}(x) = h(|x|²) x^{n mod 2}`**: even orders are scalar, odd orders are vectors. -/
theorem cliffordHermiteRadial_eq_profile_smul (k n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k n x =
      hermiteRadialProfile (m + 2 * k) n (euclideanNormSq x) • ιₘ x ^ (n % 2) := by
  rw [cliffordHermiteRadial, hermiteRadial, hermiteRadialProfile, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ι_pow_two_mul_add,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]

/-- `H_{n,k}(−x) = (−1)ⁿ H_{n,k}(x)`. -/
theorem cliffordHermiteRadial_neg (k n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k n (-x) = ((-1 : ℝ) ^ n) • cliffordHermiteRadial m k n x := by
  rw [cliffordHermiteRadial_eq_profile_smul, cliffordHermiteRadial_eq_profile_smul, euclideanNormSq_neg,
    map_neg, smul_comm]
  congr 1
  rcases Nat.even_or_odd n with h | h
  · rw [Nat.even_iff.1 h, h.neg_one_pow]; simp
  · rw [Nat.odd_iff.1 h, h.neg_one_pow]; simp

/-- **`H̄_{n,k}(x) = H_{n,k}(−x)`**, the bar the Clifford conjugation. -/
theorem cliffordConj_cliffordHermiteRadial (k n : ℕ) (x : EuclideanPoint m) :
    cliffordConj (cliffordHermiteRadial m k n x) = cliffordHermiteRadial m k n (-x) := by
  rw [cliffordHermiteRadial_eq_profile_smul, cliffordHermiteRadial_eq_profile_smul, euclideanNormSq_neg,
    map_smul]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- An even-order `H_{n,k}` only depends on `|x|²`. -/
theorem cliffordHermiteRadial_eq_of_even {n : ℕ} (hn : Even n) (k : ℕ) {x y : EuclideanPoint m}
    (hxy : euclideanNormSq x = euclideanNormSq y) :
    cliffordHermiteRadial m k n x = cliffordHermiteRadial m k n y := by
  rw [cliffordHermiteRadial_eq_profile_smul, cliffordHermiteRadial_eq_profile_smul, hxy,
    Nat.even_iff.1 hn, pow_zero, pow_zero]

/-! ## The constants `γ_{n,k}` -/

variable (m) in
/-- **The constants `γ_{n,k}`** of [BDeSS03, §§6–7],
`γ_{n,k} = 2^{n+m/2+k} ⌊n/2⌋! π^{m/2} Γ(m/2 + k + ⌈n/2⌉)/Γ(m/2)`, in one formula for both
parities (`cliffordHermiteTransformConst_two_mul`, `cliffordHermiteTransformConst_two_mul_add_one`);
`γ_n = γ_{n,0}`. -/
def cliffordHermiteTransformConst (n k : ℕ) : ℝ :=
  2 ^ ((n : ℝ) + m / 2 + k) * (n / 2).factorial * π ^ ((m : ℝ) / 2) *
    Real.Gamma ((m : ℝ) / 2 + k + ((n + 1) / 2 : ℕ)) / Real.Gamma ((m : ℝ) / 2)

/-- **[BDeSS03, §7]**: `γ_{2p,k} = 2^{2p+m/2+k} p! π^{m/2} Γ(m/2 + k + p)/Γ(m/2)`. -/
theorem cliffordHermiteTransformConst_two_mul (p k : ℕ) :
    cliffordHermiteTransformConst m (2 * p) k =
      2 ^ (2 * (p : ℝ) + m / 2 + k) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + k + p) / Real.Gamma ((m : ℝ) / 2) := by
  rw [cliffordHermiteTransformConst, show 2 * p / 2 = p by omega, show (2 * p + 1) / 2 = p by omega]
  push_cast; ring_nf

/-- **[BDeSS03, §7]**: `γ_{2p+1,k} = 2^{2p+m/2+k+1} p! π^{m/2} Γ(m/2 + k + p + 1)/Γ(m/2)`. -/
theorem cliffordHermiteTransformConst_two_mul_add_one (p k : ℕ) :
    cliffordHermiteTransformConst m (2 * p + 1) k =
      2 ^ (2 * (p : ℝ) + m / 2 + k + 1) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + k + p + 1) / Real.Gamma ((m : ℝ) / 2) := by
  rw [cliffordHermiteTransformConst, show (2 * p + 1) / 2 = p by omega,
    show (2 * p + 1 + 1) / 2 = p + 1 by omega]
  push_cast; ring_nf

/-- **[BDeSS03, §6]**: `γ_{2p} = 2^{2p+m/2} p! π^{m/2} Γ(m/2 + p)/Γ(m/2)`. -/
theorem cliffordHermiteTransformConst_two_mul_zero (p : ℕ) :
    cliffordHermiteTransformConst m (2 * p) 0 =
      2 ^ (2 * (p : ℝ) + m / 2) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + p) / Real.Gamma ((m : ℝ) / 2) := by
  rw [cliffordHermiteTransformConst_two_mul]
  push_cast; ring_nf

/-- **[BDeSS03, §6]**: `γ_{2p+1} = 2^{2p+m/2+1} p! π^{m/2} Γ(m/2 + p + 1)/Γ(m/2)`. -/
theorem cliffordHermiteTransformConst_two_mul_add_one_zero (p : ℕ) :
    cliffordHermiteTransformConst m (2 * p + 1) 0 =
      2 ^ (2 * (p : ℝ) + m / 2 + 1) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + p + 1) / Real.Gamma ((m : ℝ) / 2) := by
  rw [cliffordHermiteTransformConst_two_mul_add_one]
  push_cast; ring_nf

/-- **`γ_{n,k} = γ^{lib}_{n,k} A_m`**: the source's constant is the library's `cliffordHermiteGamma`
(the norm of `H_n(P_k)` per unit of `∫_{S^{m−1}} P̄_k P_k dσ`) times the area
`A_m = 2π^{m/2}/Γ(m/2)` of `S^{m−1}` — the source's tacit normalization `∫ P̄_k P_k dσ = A_m`. -/
theorem cliffordHermiteTransformConst_eq (n k : ℕ) :
    cliffordHermiteTransformConst m n k =
      cliffordHermiteGamma m n k * (sphereMeasure m).real Set.univ := by
  rw [sphereMeasure_real_univ_eq_two_mul, cliffordHermiteTransformConst, cliffordHermiteGamma,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  have h2 : (2 : ℝ) ^ ((n : ℝ) + m / 2 + k) = 2 ^ ((n : ℝ) + k + m / 2 - 1) * 2 := by
    rw [← Real.rpow_add_one (by norm_num)]; ring_nf
  rw [h2, show (1 / 2 : ℝ) * m = m / 2 by ring,
    show ((m : ℝ) / 2 + k + ((n + 1) / 2 : ℕ)) = ((n + 1) / 2 : ℕ) + ((k : ℝ) + m / 2) by ring]
  ring

/-- `γ_{n,k} > 0` for `m ≥ 1`. -/
theorem cliffordHermiteTransformConst_pos (hm : 0 < m) (n k : ℕ) :
    0 < cliffordHermiteTransformConst m n k := by
  rw [cliffordHermiteTransformConst_eq]
  exact mul_pos (cliffordHermiteGamma_pos hm n k) (sphereMeasure_real_univ_pos hm)

/-- **`⟨H_n, H_n⟩ = γ_n`**: the Gaussian norm of the radial `H_n` is `γ_n` ([DSS92, III.1.2.3,
Theorem 6] at `k = 0`). -/
theorem hermiteInner_cliffordHermite_one_self_eq_const (hm : 0 < m) (n : ℕ) :
    hermiteInner (cliffordHermite n (CliffordPolynomial.ofClifford 1))
        (cliffordHermite n (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) =
      cliffordHermiteTransformConst m n 0 • (1 : EuclideanCliffordAlgebra m) := by
  rw [hermiteInner_cliffordHermite_one_self hm]
  congr 1
  rw [cliffordHermiteTransformConst, Nat.cast_zero, add_zero, add_zero,
    Real.rpow_add two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m,
    ← Real.rpow_mul (by positivity), Real.mul_rpow zero_le_two Real.pi_pos.le]
  ring_nf

/-- **The orthogonality relation** of the radial `H_ℓ` ([BDeSDeSS07, (2.3)]):
`⟨H_ℓ, H_t⟩ = γ_ℓ δ_{ℓt}`. -/
theorem hermiteInner_cliffordHermite_one (hm : 0 < m) (ℓ t : ℕ) :
    hermiteInner (cliffordHermite ℓ (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)))
        (cliffordHermite t (CliffordPolynomial.ofClifford 1)) =
      if ℓ = t then cliffordHermiteTransformConst m ℓ 0 • (1 : EuclideanCliffordAlgebra m) else 0 := by
  split_ifs with h
  · subst h; exact hermiteInner_cliffordHermite_one_self_eq_const hm ℓ
  · exact hermiteInner_cliffordHermite_eq_zero (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1) (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1) (Or.inl h)

/-! ## Vector-valued integrals -/

/-- `∫ x(F) = x(∫ F)` for a vector-valued `F`, with no integrability hypothesis: the embedding
`v ↦ v` of `ℝᵐ` into `ℝ_{0,m}` has the continuous left inverse `vectorPart`. -/
theorem cliffordIntegral_ι (F : EuclideanPoint m → EuclideanPoint m) :
    cliffordIntegral (fun x => ιₘ (F x)) = ιₘ (∫ x, F x) := by
  let T : EuclideanPoint m →L[ℝ] EuclideanCliffordCoordinates m :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv m).toLinearMap ∘ₗ ιₘ)
  let S : EuclideanCliffordCoordinates m →L[ℝ] EuclideanPoint m :=
    LinearMap.toContinuousLinearMap (vectorPart m ∘ₗ (euclideanCliffordCoordinateEquiv m).symm.toLinearMap)
  have hT : ∀ v, T v = euclideanCliffordCoordinateEquiv m (ιₘ v) := fun _ => rfl
  have hST : ∀ v, S (T v) = v := fun v => by
    change vectorPart m ((euclideanCliffordCoordinateEquiv m).symm
      (euclideanCliffordCoordinateEquiv m (ιₘ v))) = v
    rw [LinearEquiv.symm_apply_apply, vectorPart_ι]
  simp only [cliffordIntegral]
  by_cases hF : Integrable F
  · rw [show (fun x => euclideanCliffordCoordinateEquiv m (ιₘ (F x))) = fun x => T (F x) from rfl,
      T.integral_comp_comm hF, hT, LinearEquiv.symm_apply_apply]
  · have hnot : ¬ Integrable fun x => euclideanCliffordCoordinateEquiv m (ιₘ (F x)) := by
      intro h
      apply hF
      have := S.integrable_comp h
      simpa only [← hT, hST] using this
    rw [integral_undef hnot, integral_undef hF, map_zero, map_zero]

/-! ## The orthogonality relation -/

/-- **The orthogonality relation** of [BDeSS03, §6]: for `m ≥ 1`, `σ > 0`,
`∫ H̄_n(√2 x/σ) H_{n'}(√2 x/σ) V^σ(x)² dx = σᵐ/2^{m/2} γ_n δ_{nn'}`. -/
theorem cliffordIntegral_cliffordConj_cliffordHermiteRadial_mul (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (n n' : ℕ) :
    cliffordIntegral (fun x => cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (cliffordHermiteRadial m 0 n ((√2 / σ) • x)) *
          cliffordHermiteRadial m 0 n' ((√2 / σ) • x))) =
      if n = n' then (σ ^ m / 2 ^ ((m : ℝ) / 2) * cliffordHermiteTransformConst m n 0) •
        (1 : EuclideanCliffordAlgebra m) else 0 := by
  set G : EuclideanPoint m → EuclideanCliffordAlgebra m := fun y => gaussian y •
    (cliffordConj (cliffordPolynomialRealize m (cliffordHermite n (CliffordPolynomial.ofClifford 1)) y) *
      cliffordPolynomialRealize m (cliffordHermite n' (CliffordPolynomial.ofClifford 1)) y) with hG
  have h : (fun x => cliffordHermiteWindow σ x ^ 2 •
      (cliffordConj (cliffordHermiteRadial m 0 n ((√2 / σ) • x)) *
        cliffordHermiteRadial m 0 n' ((√2 / σ) • x))) = fun x => G ((√2 / σ) • x) := by
    funext x
    rw [cliffordHermiteWindow_sq_eq_gaussian hσ.ne', cliffordHermiteRadial_zero,
      cliffordHermiteRadial_zero]
  have hc : |((√2 / σ) ^ m)⁻¹| = σ ^ m / 2 ^ ((m : ℝ) / 2) := by
    rw [abs_of_pos (by positivity), div_pow, inv_div, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul zero_le_two]
    ring_nf
  rw [h, cliffordIntegral_comp_smul, hc]
  rw [hG]
  change _ • hermiteInner _ _ = _
  split_ifs with hn
  · subst hn
    rw [hermiteInner_cliffordHermite_one_self_eq_const hm, smul_smul]
  · rw [hermiteInner_cliffordHermite_eq_zero (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1) (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1) (Or.inl hn), smul_zero]

/-! ## The Clifford–Hermite coefficients -/

/-- **The orthogonal functions** `K_n^σ(x) = V^σ(x) H_n(√2 x/σ)` of [BDeSS03, §6]. -/
def cliffordHermiteTransformFunction (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  cliffordHermiteWindow σ x • cliffordHermiteRadial m 0 n ((√2 / σ) • x)

/-- **The Clifford–Hermite coefficients** of a real signal `L` [BDeSS03, §6]:
`L_n^σ(p) = 2^{m/2}/(σᵐ γ_n) ∫ L(x) H_n(√2(x − p)/σ) V^σ(x − p)² dx`. -/
def cliffordHermiteCoeff (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  (2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0)) •
    cliffordIntegral fun x =>
      (L x * cliffordHermiteWindow σ (x - p) ^ 2) • cliffordHermiteRadial m 0 n ((√2 / σ) • (x - p))

/-- **[BDeSS03, §6]**, the second form of the coefficients:
`L_n^σ(p) = 2^{m/2}/(σᵐ γ_n) ∫ L(x) K_n^σ(x − p) V^σ(x − p) dx`. -/
theorem cliffordHermiteCoeff_eq_transformFunction (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ)
    (p : EuclideanPoint m) :
    cliffordHermiteCoeff σ L n p =
      (2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0)) •
        cliffordIntegral fun x =>
          (L x * cliffordHermiteWindow σ (x - p)) • cliffordHermiteTransformFunction σ n (x - p) := by
  rw [cliffordHermiteCoeff]
  congr 2
  funext x
  rw [cliffordHermiteTransformFunction, smul_smul, mul_assoc, ← sq]

/-- The coefficients as an integral of `h(|x − p|²) x^{n mod 2}`, `h` the profile of `H_n`. -/
theorem cliffordHermiteCoeff_eq_profile (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ)
    (p : EuclideanPoint m) :
    cliffordHermiteCoeff σ L n p =
      (2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0)) •
        cliffordIntegral fun x =>
          (L x * cliffordHermiteWindow σ (x - p) ^ 2 *
            hermiteRadialProfile m n (euclideanNormSq ((√2 / σ) • (x - p)))) •
              ιₘ ((√2 / σ) • (x - p)) ^ (n % 2) := by
  rw [cliffordHermiteCoeff]
  congr 2
  funext x
  rw [cliffordHermiteRadial_eq_profile_smul, smul_smul]
  rfl

/-- **The coefficients of even order are scalars** [BDeSS03, §6]. -/
theorem cliffordHermiteCoeff_even {n : ℕ} (hn : Even n) (σ : ℝ) (L : EuclideanPoint m → ℝ)
    (p : EuclideanPoint m) :
    ∃ r : ℝ, cliffordHermiteCoeff σ L n p = r • (1 : EuclideanCliffordAlgebra m) := by
  rw [cliffordHermiteCoeff_eq_profile]
  simp_rw [Nat.even_iff.1 hn, pow_zero]
  rw [cliffordIntegral_smul_const, smul_smul]
  exact ⟨_, rfl⟩

/-- **The coefficients of odd order are vectors** [BDeSS03, §6]. -/
theorem cliffordHermiteCoeff_odd {n : ℕ} (hn : Odd n) (σ : ℝ) (L : EuclideanPoint m → ℝ)
    (p : EuclideanPoint m) :
    ∃ v : EuclideanPoint m, cliffordHermiteCoeff σ L n p = ιₘ v := by
  rw [cliffordHermiteCoeff_eq_profile]
  simp_rw [Nat.odd_iff.1 hn, pow_one, ← map_smul]
  rw [cliffordIntegral_ι, ← map_smul]
  exact ⟨_, rfl⟩

/-! ## The filter functions -/

/-- `∂ᵢ [f(c ·)](x) = c (∂ᵢ f)(c x)`, with no differentiability hypothesis. -/
theorem smoothPartial_comp_smul (i : Fin m) (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (c : ℝ) (x : EuclideanPoint m) :
    smoothPartial i (fun y => f (c • y)) x = c • smoothPartial i f (c • x) := by
  simp only [smoothPartial]
  rw [← map_smul]
  congr 1
  funext s
  have hu : ∀ t : ℝ, c • Function.update x i t = Function.update (c • x) i (c * t) := by
    intro t
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp only [hu, Pi.smul_apply, smul_eq_mul]
  exact deriv_comp_mul_left c (fun t => euclideanCliffordCoordinateEquiv m (f (Function.update (c • x) i t)) s) (x i)

/-- `∂ [f(c ·)](x) = c (∂ f)(c x)`. -/
theorem smoothDirac_comp_smul (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (c : ℝ)
    (x : EuclideanPoint m) :
    smoothDirac (fun y => f (c • y)) x = c • smoothDirac f (c • x) := by
  simp only [smoothDirac, smoothPartial_comp_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- `∂ⁿ [f(c ·)](x) = cⁿ (∂ⁿ f)(c x)`. -/
theorem iterate_smoothDirac_comp_smul (n : ℕ) (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (c : ℝ) (x : EuclideanPoint m) :
    smoothDirac^[n] (fun y => f (c • y)) x = c ^ n • smoothDirac^[n] f (c • x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show smoothDirac^[n] (fun y => f (c • y)) = c ^ n • fun y => smoothDirac^[n] f (c • y) from
        funext ih, smoothDirac_real_smul, Pi.smul_apply, smoothDirac_comp_smul, smul_smul, pow_succ]

/-- `∂ⁿ e^{−|x|²/2} = (−1)ⁿ e^{−|x|²/2} H_n(x)`, Rodrigues' formula solved for the derivative. -/
theorem iterate_smoothDirac_gaussian (n : ℕ) (x : EuclideanPoint m) :
    smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x =
      ((-1) ^ n * Real.exp (-euclideanNormSq x / 2)) • cliffordHermiteRadial m 0 n x := by
  rw [cliffordHermiteRadial_zero_eq_rodrigues, smul_smul]
  have h : (-1 : ℝ) ^ n * Real.exp (-euclideanNormSq x / 2) * ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) = 1 := by
    rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← Real.exp_add,
      show -euclideanNormSq x / 2 + euclideanNormSq x / 2 = 0 by ring, Real.exp_zero]
  rw [h, one_smul]

/-- **The Clifford–Hermite filter functions** of [BDeSS03, §6]:
`D_n^σ(x) = 2^{m/2}/(σᵐ γ_n) H_n(−√2 x/σ) V^σ(−x)²`. -/
def cliffordHermiteFilter (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0)) •
    (cliffordHermiteWindow σ (-x) ^ 2 • cliffordHermiteRadial m 0 n (-(√2 / σ) • x))

/-- **[BDeSS03, §6]**, the second form of the filter functions:
`D_n^σ(x) = (−1)ⁿ 2^{m/2}/(σᵐ γ_n) H_n(√2 x/σ) e^{−|x|²/σ²}`. -/
theorem cliffordHermiteFilter_eq (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteFilter σ n x =
      ((-1) ^ n * 2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0) *
        Real.exp (-euclideanNormSq x / σ ^ 2)) • cliffordHermiteRadial m 0 n ((√2 / σ) • x) := by
  rw [cliffordHermiteFilter, cliffordHermiteWindow_neg, cliffordHermiteWindow_sq, neg_smul,
    cliffordHermiteRadial_neg, smul_smul, smul_smul]
  congr 1
  ring

/-- **[BDeSS03, §6]**, the third form of the filter functions:
`D_n^σ(x) = 2^{(m−n)/2} σ^{n−m}/γ_n ∂ⁿ e^{−|x|²/σ²}`. -/
theorem cliffordHermiteFilter_eq_iterate_smoothDirac {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    (x : EuclideanPoint m) :
    cliffordHermiteFilter σ n x =
      (2 ^ (((m : ℝ) - n) / 2) * σ ^ ((n : ℝ) - m) / cliffordHermiteTransformConst m n 0) •
        smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • (1 : EuclideanCliffordAlgebra m)) x := by
  set G : EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun z => Real.exp (-euclideanNormSq z / 2) • (1 : EuclideanCliffordAlgebra m) with hG
  have hg : (fun y : EuclideanPoint m => Real.exp (-euclideanNormSq y / σ ^ 2) • (1 : EuclideanCliffordAlgebra m)) =
      fun y => G ((√2 / σ) • y) := by
    funext y
    rw [← cliffordHermiteWindow_sq, cliffordHermiteWindow_sq_eq_gaussian hσ.ne', gaussian]
  rw [hg, iterate_smoothDirac_comp_smul, hG, iterate_smoothDirac_gaussian, cliffordHermiteFilter_eq, smul_smul,
    smul_smul]
  congr 1
  have he : Real.exp (-euclideanNormSq ((√2 / σ) • x) / 2) = Real.exp (-euclideanNormSq x / σ ^ 2) := by
    rw [← gaussian, ← cliffordHermiteWindow_sq_eq_gaussian hσ.ne', cliffordHermiteWindow_sq]
  rw [he]
  have h2 : (√2 : ℝ) ^ n = 2 ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; ring_nf
  have hs : σ ^ ((n : ℝ) - m) = σ ^ n / σ ^ m := by
    rw [Real.rpow_sub hσ, Real.rpow_natCast, Real.rpow_natCast]
  have h3 : (2 : ℝ) ^ (((m : ℝ) - n) / 2) * 2 ^ ((n : ℝ) / 2) = 2 ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]; ring_nf
  rw [div_pow, h2, hs]
  have hσn : σ ^ n ≠ 0 := pow_ne_zero _ hσ.ne'
  field_simp
  rw [← h3]

/-- **[BDeSS03, §6]**: the coefficients are the convolution of the signal with the filter
functions, `L_n^σ(p) = ∫ D_n^σ(p − x) L(x) dx`. -/
theorem cliffordHermiteCoeff_eq_integral_filter (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ)
    (p : EuclideanPoint m) :
    cliffordHermiteCoeff σ L n p = cliffordIntegral fun x => L x • cliffordHermiteFilter σ n (p - x) := by
  rw [cliffordHermiteCoeff, ← cliffordIntegral_real_smul]
  congr 1
  funext x
  rw [cliffordHermiteFilter, neg_sub, neg_smul, ← smul_neg, neg_sub]
  module

/-- The profile `h(|y|²)` of `H_{n}` in `ℝ^N` as a polynomial in `y`. -/
def hermiteRadialProfilePoly (N n : ℕ) : MvPolynomial (Fin m) ℝ :=
  ∑ i ∈ Finset.range (n / 2 + 1),
    MvPolynomial.C (hermiteCoeff N (n % 2) (n / 2) i) * (-scalarRadiusSq m) ^ i

/-- The polynomial `h(|y|²)` evaluated. -/
theorem eval_hermiteRadialProfilePoly (N n : ℕ) (y : EuclideanPoint m) :
    MvPolynomial.eval y (hermiteRadialProfilePoly N n) = hermiteRadialProfile N n (euclideanNormSq y) := by
  simp [hermiteRadialProfilePoly, hermiteRadialProfile, scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, euclideanNormSq]

end CliffordAnalysis

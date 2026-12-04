/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteWaveletTransform
public import CliffordAnalysis.CKSmooth.GaussianCKExtension
public import CliffordAnalysis.Smooth.CliffordGegenbauerHermiteLimit
public import CliffordAnalysis.Hardy.HilbertDiracBoundary
public import CliffordAnalysis.FunctionTheory.CliffordOrthogonalPolynomials

/-!
# The radial Clifford–Hermite polynomials and the Clifford–Hermite wavelets in `ℝᵐ`

[BS00, §§2.3–2.4] for every dimension `m`, the radial Hermite polynomials `H_n = H_{n,0}` of
`Spherical/CliffordHermiteTransform.lean` and the wavelets `ψ_n = e^{−|x|²/2} H_n`:

* `hermiteRadial_le_four`, `cliffordHermiteRadial_le_four` — `H₀ = 1`, `H₁ = x`, `H₂ = x² + m`,
  `H₃ = x³ + (m + 2) x`, `H₄ = x⁴ + 2(m + 2) x² + m(m + 2)`, with `x² = −|x|²`;
* `cliffordHermiteRadial_succ` — the recurrence `H_{n+1}(x) = (x − ∂) H_n(x)`;
* `cliffordIntegral_gaussian_smul_ι_pow_mul_cliffordHermiteRadial` — the orthogonality
  `∫ e^{−|x|²/2} x^{n'} H_n(x) dx = 0` for `n' < n`, and
  `cliffordIntegral_gaussian_smul_cliffordHermiteRadial_mul` — `∫ e^{−|x|²/2} H_{n'} H_n = 0`;
* `cliffordIntegral_ι_pow_mul_cliffordHermiteWavelet` — the vanishing moments
  `∫ xʲ ψ_n(x) dx = 0`, `j < n`;
* `cliffordHermiteWavelet_two_mul`, `cliffordHermiteWavelet_two_mul_add_one` —
  `ψ_{2N} = (−Δ)ᴺ e^{−|x|²/2}`, `ψ_{2N+1} = −∂ ψ_{2N}`;
* `hasSum_hermiteGenerating_cliffordHermiteWavelet`, `cliffordHermiteGenerating_eq_ckGaussian` — the
  monogenic extension `G₀` of `e^{−|x|²/2}`: `G₀(x₀, x) = ∑ₙ x₀ⁿ/n! ψ_n(x)`, and `G₀` is the CK
  product `exp(−z₁²/2) ⊙ ⋯ ⊙ exp(−z_m²/2)`;
* `cliffordHermiteOddPoly`, `cliffordHermiteWavelet_two_mul_add_one_eq` — `H_{2N+1}(x) = B_N(|x|²) x`,
  `B_N` a polynomial of degree `N`;
* `ckProduct_ckFueterVariable_eq_symmetrized` — `zⱼ ⊙ zₖ = CK(xⱼ xₖ) = ½ (zⱼ zₖ + zₖ zⱼ)` [BS00, §2.1].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The first radial Hermite polynomials -/

/-- The radial Hermite polynomials for `n ≤ 4`: `1`, `X`, `X² + m`, `X³ + (m + 2) X`,
`X⁴ + 2(m + 2) X² + m(m + 2)`. -/
theorem hermiteRadial_le_four (m : ℕ) :
    hermiteRadial m 0 = 1 ∧ hermiteRadial m 1 = Polynomial.X ∧
      hermiteRadial m 2 = Polynomial.X ^ 2 + Polynomial.C (m : ℝ) ∧
      hermiteRadial m 3 = Polynomial.X ^ 3 + Polynomial.C ((m : ℝ) + 2) * Polynomial.X ∧
      hermiteRadial m 4 = Polynomial.X ^ 4 + Polynomial.C (2 * ((m : ℝ) + 2)) * Polynomial.X ^ 2 +
        Polynomial.C ((m : ℝ) * (m + 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hermiteRadial, hermiteCoeff, hermiteFactor, Finset.sum_range_succ,
      Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ] <;> (try simp only [map_ofNat]) <;> ring

/-- **The first radial Hermite polynomials** [BS00, §2.3]:
`H₀ = 1`, `H₁ = x`, `H₂ = x² + m = −|x|² + m`, `H₃ = x³ + (m + 2) x = x(−|x|² + m + 2)`,
`H₄ = x⁴ + 2(m + 2) x² + m(m + 2)`. -/
theorem cliffordHermiteRadial_le_four (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 0 x = 1 ∧ cliffordHermiteRadial m 0 1 x = ιₘ x ∧
      cliffordHermiteRadial m 0 2 x = ιₘ x ^ 2 + (m : ℝ) • 1 ∧
      cliffordHermiteRadial m 0 2 x = (-euclideanNormSq x + m) • 1 ∧
      cliffordHermiteRadial m 0 3 x = ιₘ x ^ 3 + ((m : ℝ) + 2) • ιₘ x ∧
      cliffordHermiteRadial m 0 3 x = ιₘ x * ((-euclideanNormSq x + m + 2) • 1) ∧
      cliffordHermiteRadial m 0 4 x = ιₘ x ^ 4 + (2 * ((m : ℝ) + 2)) • ιₘ x ^ 2 + ((m : ℝ) * (m + 2)) • 1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hermiteRadial_le_four m
  have hsq : ιₘ x ^ 2 = (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) := by
    rw [sq, ι_mul_ι_self]
  have e0 : cliffordHermiteRadial m 0 0 x = 1 := by
    rw [cliffordHermiteRadial, mul_zero, add_zero, h0, map_one]
  have e1 : cliffordHermiteRadial m 0 1 x = ιₘ x := by
    rw [cliffordHermiteRadial, mul_zero, add_zero, h1, Polynomial.aeval_X]
  have e2 : cliffordHermiteRadial m 0 2 x = ιₘ x ^ 2 + (m : ℝ) • 1 := by
    rw [cliffordHermiteRadial, mul_zero, add_zero, h2, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
  have e3 : cliffordHermiteRadial m 0 3 x = ιₘ x ^ 3 + ((m : ℝ) + 2) • ιₘ x := by
    rw [cliffordHermiteRadial, mul_zero, add_zero, h3, map_add, map_pow, Polynomial.aeval_X, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have e4 : cliffordHermiteRadial m 0 4 x =
      ιₘ x ^ 4 + (2 * ((m : ℝ) + 2)) • ιₘ x ^ 2 + ((m : ℝ) * (m + 2)) • 1 := by
    rw [cliffordHermiteRadial, mul_zero, add_zero, h4, map_add, map_add, map_pow, Polynomial.aeval_X, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine ⟨e0, e1, e2, ?_, e3, ?_, e4⟩
  · rw [e2, hsq, ← add_smul]
  · rw [e3, pow_succ, hsq, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← add_smul]
    congr 1
    ring

/-- **The recurrence relation** [BS00, §2.3]: `H_{n+1}(x) = (x − ∂) H_n(x)`. -/
theorem cliffordHermiteRadial_succ (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 (n + 1) x =
      ιₘ x * cliffordHermiteRadial m 0 n x - smoothDirac (cliffordHermiteRadial m 0 n) x := by
  have hfun : cliffordHermiteRadial m 0 n = fun y =>
      cliffordPolynomialRealize m (cliffordHermite n (CliffordPolynomial.ofClifford 1)) y :=
    funext (cliffordHermiteRadial_zero n)
  rw [cliffordHermiteRadial_zero, cliffordHermite_succ, map_sub, cliffordPolynomialRealize_polynomialPosition,
    ← smoothDirac_cliffordPolynomialRealize, Pi.sub_apply, smoothPosition, hfun]

/-- `H_n` as a polynomial in `x`: `H_n(x) = ∑_{j ≤ n} c_j xʲ`. -/
theorem cliffordHermiteRadial_eq_sum (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x =
      ∑ j ∈ Finset.range (n + 1), (hermiteRadial m n).coeff j • (ιₘ x ^ j : EuclideanCliffordAlgebra m) := by
  rw [cliffordHermiteRadial, mul_zero, add_zero]
  exact Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_hermiteRadial_le m n)) _

/-! ## Orthogonality and the vanishing moments -/

/-- **The orthogonality to the lower powers** [BS00, §2.3]: `∫ e^{−|x|²/2} x^{n'} H_n(x) dx = 0` for
`n' < n`. -/
theorem cliffordIntegral_gaussian_smul_ι_pow_mul_cliffordHermiteRadial {n j : ℕ} (hj : j < n) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • (ιₘ x ^ j * cliffordHermiteRadial m 0 n x)) = 0 := by
  set P : CliffordPolynomial m := polynomialPositionPower j (CliffordPolynomial.ofClifford 1)
  set Q : CliffordPolynomial m := cliffordHermite n (CliffordPolynomial.ofClifford 1)
  have hP : P ∈ homogeneousCliffordSubmodule m (0 + j) :=
    polynomialPositionPower_mem_homogeneous j (CliffordPolynomial.ofClifford_mem_degree_zero 1)
  have hzero : hermiteInner P Q = 0 := by
    rw [← cliffordConj_hermiteInner, hermiteInner_cliffordHermite, polynomialDiracLinearMap_pow_apply,
      polynomialDiracIterate_eq_zero_of_mem_homogeneous_of_lt hP (by omega), hermiteInner_zero_right,
      smul_zero, map_zero]
  have hP' : ∀ x, cliffordPolynomialRealize m P x = ιₘ x ^ j := fun x => by
    simp [P, cliffordPolynomialRealize_polynomialPositionPower, CliffordPolynomial.ofClifford,
      cliffordPolynomialRealize_tmul]
  have h0 : cliffordIntegral (fun x => gaussian x •
      (cliffordConj (cliffordPolynomialRealize m P x) * cliffordPolynomialRealize m Q x)) = 0 := hzero
  have hpt : ∀ x : EuclideanPoint m, gaussian x •
      (cliffordConj (cliffordPolynomialRealize m P x) * cliffordPolynomialRealize m Q x) =
        ((-1 : ℝ) ^ j) • (Real.exp (-euclideanNormSq x / 2) • (ιₘ x ^ j * cliffordHermiteRadial m 0 n x)) := by
    intro x
    rw [hP', ← cliffordHermiteRadial_zero, cliffordConj_pow, cliffordConj_ι, neg_pow, gaussian,
      mul_assoc, Algebra.smul_def ((-1 : ℝ) ^ j), map_pow, map_neg, map_one, mul_smul_comm]
  simp only [hpt, cliffordIntegral_real_smul] at h0
  exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))

/-- **The mutual orthogonality** [BS00, §2.3]: `∫ e^{−|x|²/2} H_{n'}(x) H_n(x) dx = 0`, `n' < n`. -/
theorem cliffordIntegral_gaussian_smul_cliffordHermiteRadial_mul (hm : 0 < m) {n n' : ℕ} (hn : n' < n) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m 0 n' x * cliffordHermiteRadial m 0 n x)) = 0 := by
  have h := cliffordIntegral_cliffordConj_cliffordHermiteRadial_mul hm (Real.sqrt_pos.2 two_pos) n' n
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn.ne), div_self (Real.sqrt_pos.2 two_pos).ne'] at h
  have hpt : ∀ x : EuclideanPoint m, cliffordHermiteWindow √2 x ^ 2 •
      (cliffordConj (cliffordHermiteRadial m 0 n' ((1 : ℝ) • x)) * cliffordHermiteRadial m 0 n ((1 : ℝ) • x)) =
      ((-1 : ℝ) ^ n') • (Real.exp (-euclideanNormSq x / 2) •
        (cliffordHermiteRadial m 0 n' x * cliffordHermiteRadial m 0 n x)) := fun x => by
    rw [one_smul, cliffordHermiteWindow_sq, Real.sq_sqrt zero_le_two, cliffordConj_cliffordHermiteRadial,
      cliffordHermiteRadial_neg, smul_mul_assoc, smul_comm]
  simp only [hpt, cliffordIntegral_real_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))

/-- **The vanishing moments** [BS00, §2.4]: `∫ xʲ ψ_n(x) dx = 0` for `j = 0, …, n − 1`. -/
theorem cliffordIntegral_ι_pow_mul_cliffordHermiteWavelet {n j : ℕ} (hj : j < n) :
    cliffordIntegral (fun x : EuclideanPoint m => ιₘ x ^ j * cliffordHermiteWavelet m n x) = 0 := by
  have h := cliffordIntegral_gaussian_smul_ι_pow_mul_cliffordHermiteRadial (m := m) hj
  simp only [cliffordHermiteWavelet, mul_smul_comm] at h ⊢
  exact h

/-- **Zero momentum** [BS00, §2.4]: `∫ e^{−|x|²/2} H_n(x) dx = 0` for `n > 0`. -/
theorem cliffordIntegral_cliffordHermiteWavelet {n : ℕ} (hn : 0 < n) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • cliffordHermiteRadial m 0 n x) = 0 := by
  have h := cliffordIntegral_gaussian_smul_ι_pow_mul_cliffordHermiteRadial (m := m) hn
  simp only [pow_zero, one_mul] at h
  exact h

/-! ## The Clifford–Hermite wavelets as Marr wavelets -/

theorem cliffordSmooth_gaussian_smul_one_m :
    CliffordSmooth fun y : EuclideanPoint m => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m) := by
  unfold CliffordSmooth
  simp only [map_smul]
  exact (contDiff_euclideanNormSq.neg.div_const 2).exp.smul contDiff_const

theorem cliffordHermiteWavelet_eq_fun (n : ℕ) :
    cliffordHermiteWavelet m n = ((-1 : ℝ) ^ n) • smoothDirac^[n]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) :=
  funext fun x => cliffordHermiteWavelet_eq_iterate_smoothDirac n x

/-- **The Clifford–Hermite wavelets of even order are the Marr wavelets** [BS00, §2.4]:
`ψ_{2N} = (−Δ)ᴺ e^{−|x|²/2}`. -/
theorem cliffordHermiteWavelet_two_mul (N : ℕ) :
    cliffordHermiteWavelet m (2 * N) = (fun f => -smoothLaplacian f)^[N]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) := by
  rw [cliffordHermiteWavelet_eq_fun, pow_mul, neg_one_sq, one_pow, one_smul]
  have hg := cliffordSmooth_gaussian_smul_one_m (m := m)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 + 2 * N by ring, Function.iterate_add_apply, ih, Function.iterate_succ_apply']
    rw [Function.iterate_one]
    have hs : CliffordSmooth ((fun f => -smoothLaplacian f)^[N]
        (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) := by
      rw [← ih]; exact CliffordAnalysis.cliffordSmooth_smoothDirac_iterate hg _
    rw [smoothDirac_sq hs, Function.iterate_succ_apply']

/-- **[BS00, §2.4]**: `ψ_{2N+1} = −∂ ψ_{2N} = −∂ ψ_N^{Marr}`. -/
theorem cliffordHermiteWavelet_two_mul_add_one (N : ℕ) :
    cliffordHermiteWavelet m (2 * N + 1) = -smoothDirac (cliffordHermiteWavelet m (2 * N)) := by
  rw [cliffordHermiteWavelet_eq_fun, cliffordHermiteWavelet_eq_fun, Function.iterate_succ_apply',
    smoothDirac_real_smul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul, one_smul]

/-- `ψ₂ = −Δ e^{−|x|²/2} = (m − |x|²) e^{−|x|²/2}`, the Marr wavelet. -/
theorem cliffordHermiteWavelet_two (x : EuclideanPoint m) :
    cliffordHermiteWavelet m 2 x =
        -smoothLaplacian (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x ∧
      cliffordHermiteWavelet m 2 x = (((m : ℝ) - euclideanNormSq x) * Real.exp (-euclideanNormSq x / 2)) • 1 := by
  refine ⟨congrFun (cliffordHermiteWavelet_two_mul (m := m) 1) x, ?_⟩
  rw [cliffordHermiteWavelet, (cliffordHermiteRadial_le_four x).2.2.2.1, smul_smul, mul_comm]
  ring_nf

/-! ## The generating function `G₀` -/

variable (m) in
/-- **The monogenic extension `G₀` of `e^{−|x|²/2}`** to `ℝ^{m+1}` [BS00, §2.3]: the CK extension of
`CKSmooth/HermiteGenerating.lean` for `M = 1`. -/
def cliffordHermiteGenerating : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
  hermiteGeneratingSeries m 0 0 (CliffordPolynomial.ofClifford 1)

/-- **`G₀` is monogenic in the whole of `ℝ^{m+1}`**, `(∂_{x₀} + ∂_x) G₀ = 0`. -/
theorem smoothCKMonogenicOnNhd_cliffordHermiteGenerating (hm : 1 ≤ m) :
    SmoothCKMonogenicOnNhd (cliffordHermiteGenerating m) Set.univ :=
  smoothCKMonogenicOnNhd_hermiteGeneratingSeries hm CliffordAnalysis.ofClifford_one_mem_homogeneousMonogenicSubmodule 0

/-- **`G₀(0, x) = e^{−|x|²/2} = ∏ⱼ e^{−xⱼ²/2}`**. -/
theorem cliffordHermiteGenerating_zero_fst (hm : 1 ≤ m) (x : EuclideanPoint m) :
    cliffordHermiteGenerating m (0, x) = Real.exp (-euclideanNormSq x / 2) • 1 ∧
      Real.exp (-euclideanNormSq x / 2) = ∏ j, Real.exp (-x j ^ 2 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [cliffordHermiteGenerating, hermiteGeneratingSeries_zero_zero_fst hm
      CliffordAnalysis.ofClifford_one_mem_homogeneousMonogenicSubmodule, gaussian]
    simp [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
  · rw [← Real.exp_sum, euclideanNormSq, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **`G₀ = exp(−z₁²/2) ⊙ ⋯ ⊙ exp(−z_m²/2)`** [BS00, §2.3]: `G₀` is the CK extension of the product
of the restrictions `e^{−xⱼ²/2}` of the monogenic functions `exp(−zⱼ²/2)`, the library's
`ckGaussian (−1/2)`. -/
theorem cliffordHermiteGenerating_eq_ckGaussian (hm : 1 ≤ m) :
    cliffordHermiteGenerating m = ckGaussian (-1 / 2) := by
  refine eq_ckGaussian_of_zero_fst (by omega) _ (smoothCKMonogenicOnNhd_cliffordHermiteGenerating hm) fun x => ?_
  rw [← ckGaussian_zero_fst_eq_prod, ckGaussian_zero_fst, (cliffordHermiteGenerating_zero_fst hm x).1,
    Algebra.algebraMap_eq_smul_one, euclideanNormSq]
  congr 2
  ring

/-- **The generating function** [BS00, §§2.3–2.4]:
`G₀(x₀, x) = e^{−|x|²/2} ∑ₙ x₀ⁿ/n! H_n(x) = ∑ₙ x₀ⁿ/n! ψ_n(x)`, in coordinates. -/
theorem hasSum_hermiteGenerating_cliffordHermiteWavelet (hm : 1 ≤ m) (p : ℝ × EuclideanPoint m) :
    HasSum (fun n => (p.1 ^ n / n.factorial) • euclideanCliffordCoordinateEquiv m (cliffordHermiteWavelet m n p.2))
      (euclideanCliffordCoordinateEquiv m (cliffordHermiteGenerating m p)) := by
  have h := hasSum_hermiteGenerating hm CliffordAnalysis.ofClifford_one_mem_homogeneousMonogenicSubmodule p
  simp only [← cliffordHermiteRadial_zero, gaussian] at h
  exact h

/-! ## The odd wavelets -/

variable (m) in
/-- **The polynomial `B_N`** of [BS00, §2.6]: `H_{2N+1}(x) = B_N(|x|²) x`. -/
def cliffordHermiteOddPoly (N : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (hermiteCoeff m 1 N i * (-1) ^ i) * Polynomial.X ^ i

theorem eval_cliffordHermiteOddPoly (N : ℕ) (t : ℝ) :
    (cliffordHermiteOddPoly m N).eval t = hermiteRadialProfile m (2 * N + 1) t := by
  rw [cliffordHermiteOddPoly, hermiteRadialProfile, show (2 * N + 1) / 2 = N by omega,
    show (2 * N + 1) % 2 = 1 by omega]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, neg_pow t, mul_assoc]

/-- **[BS00, §2.6]**: `ψ_{2N+1}(x) = e^{−|x|²/2} B_N(|x|²) x`, `B_N` a scalar polynomial of degree `N`
in `|x|²`. -/
theorem cliffordHermiteWavelet_two_mul_add_one_eq (N : ℕ) :
    (cliffordHermiteOddPoly m N).natDegree = N ∧ ∀ x : EuclideanPoint m,
      cliffordHermiteWavelet m (2 * N + 1) x =
        (Real.exp (-euclideanNormSq x / 2) * (cliffordHermiteOddPoly m N).eval (euclideanNormSq x)) • ιₘ x := by
  refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_), fun x => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  · simp only [cliffordHermiteOddPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single N (fun i _ hiN => by simp [hiN.symm])
      (fun h => absurd (Finset.self_mem_range_succ N) h)]
    simp [hermiteCoeff]
  · rw [cliffordHermiteWavelet, cliffordHermiteRadial_eq_profile_smul, show (2 * N + 1) % 2 = 1 by omega, pow_one,
      eval_cliffordHermiteOddPoly, smul_smul, mul_zero, add_zero]

/-- **`zⱼ ⊙ zₖ = CK(xⱼ xₖ) = ½ (zⱼ zₖ + zₖ zⱼ)`** [BS00, §2.1], the CK product of two Fueter variables
and their symmetrized ambient product, for all `j, k`. -/
theorem ckProduct_ckFueterVariable_eq_symmetrized (j k : Fin m) :
    ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        ckFueterMonomial 1 (Finsupp.single j 1 + Finsupp.single k 1) ∧
      ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        (2 : ℝ)⁻¹ • (ckFueterVariable j * ckFueterVariable k + ckFueterVariable k * ckFueterVariable j) := by
  have h1 : ∀ i : Fin m, ckFueterVariable i = ckFueterMonomial 1 (Finsupp.single i 1) := fun i => by
    rw [ckFueterVariable_eq_ckBookFueterPolynomial, ckBookFueterPolynomial]
    simp [ckExponentFactorial, Finsupp.single_apply, apply_ite Nat.factorial]
  have h : ckProduct (ckFueterVariable j) (ckFueterVariable k) =
      ckFueterMonomial 1 (Finsupp.single j 1 + Finsupp.single k 1) := by
    rw [h1 j, h1 k, ckProduct_ckFueterMonomial, one_mul]
  exact ⟨h, by rw [h, ← ckFueterSymmetrized_pair_eq_ckFueterMonomial, ckFueterSymmetrized_pair]⟩

end CliffordAnalysis

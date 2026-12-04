/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.WaveletAdmissibility
public import CliffordAnalysis.Transform.GeneralizedCliffordHermiteTransformSystem
public import CliffordAnalysis.Transform.CliffordWaveletSpin

/-!
# [BS01b]: The generalized Clifford–Hermite continuous wavelet transform

F. Brackx and F. Sommen, "The generalized Clifford–Hermite continuous wavelet transform," *Advances in
Applied Clifford Algebras* **11** (2001), Suppl. 1, 219–231 (doi:10.1007/BF03042219, Zbl 1221.42058).
Read in full in the authors' LaTeX source and its preprint PDF (13 pp.), whose page numbers the
docstrings give; every formula was checked on the rendered pages.  §1, pp. 1–2: the one-dimensional
CWT, admissibility and the Marr wavelet.  §2.1, pp. 3–4: Clifford analysis.  §2.2, pp. 4–5: the
generalized Hermite polynomials.  §2.3, pp. 5–6: the generalized Clifford–Hermite wavelets.  §2.4,
pp. 6–10: the generalized Clifford–Hermite CWT, the Parseval formula and the THEOREM.  §3.1,
pp. 10–12: the modified heat equation and the first order system.  §3.2, p. 12: the wavelet
differential equation.  The paper has one numbered statement (the THEOREM of p. 9) and no numbered
displays; every claim-making display is stated.

The setting.  `ℝ_m` is `EuclideanCliffordAlgebra m` (`ℝ_{0,m}`), `ℂ_m` the coordinates
`CliffordCoordVec m` with the conjugation `λ ↦ λ†`; `Spin(m)` is mathlib's `spinGroup`, `ds` its Haar
measure `spinHaar m`.  The generalized Clifford–Hermite polynomials are `cliffordHermiteRadial m k n`,
the wavelets `ψ_{n,k}` are `genCliffordHermiteWavelet P k n` (on `ℝ_{0,m}`) and
`genCliffordHermiteWaveletSchwartz m P k n` (in `𝓢(ℝᵐ; ℂ_m)`), `P_k ∈ M_k` an inner spherical monogenic
(`P ∈ homogeneousCliffordSubmodule m k`, `PolynomialMonogenic P`).  The family
`ψ^{a,b,s}(x) = a^{−m/2} ψ̄(s̄ (x − b) s / a) s̄` is `cliffordSpinAdjointFamily` (`ℂ_m`) and
`genCliffordHermiteSpinFamily` (`ℝ_{0,m}`, for §3), the transform `T_{n,k} f = F_{n,k}` is
`cliffordSpinAdjointTransform`, the inner product `[F, G]` is `cliffordSpinWaveletBracket`, the
admissibility constant `C_ψ` is `cliffordSpinAdmissibility`, the admissibility conditions are
`CliffordSpinAdjointAdmissible`; `f̂(u) = ∫ e^{−i⟨u, x⟩} f(x) dx` is `cliffordHat`.

Where the formal statement departs from the paper:

* `P_k` has values in `ℝ_{0,m}` (`CliffordPolynomial m`), the signals and transforms in `ℂ_m`;
  `m ≥ 2` wherever `Spin(m)` is integrated over (the Haar measure on the `σ`-algebra pulled back
  from `SO(m)`, normalized to the total mass `a_m = σ(S^{m−1})`, the normalization in which
  `C_ψ = ∫ |ψ̂(u)|²/|u|ᵐ du`; the paper does not normalize `ds`);
* the mother wavelet and the signals are Schwartz functions (`ψ ∈ L₁ ∩ L₂`, `f, g ∈ L₂` in the paper);
  the reconstruction is stated weakly, as its pairing with a Schwartz `g`; the isometry as the
  equality of the iterated `L²` norms, in `[0, ∞]`; "no surjection" as: some element of
  `L²(ℝ₊ × ℝᵐ × Spin(m), C^{−1} a^{−(m+1)} da db ds)` is not, almost everywhere, a transform;
* "`ψ̂‾ ψ̂` real valued" is `∃ r : ℝ, ψ̂(u)† ψ̂(u) = r`; "a basic wavelet function" is read as the
  Parseval formula `[F_ψ, G_ψ] = ⟨f, g⟩`; the admissibility condition "`∫ ψ̂‾ ψ̂ du/|u|ᵐ < ∞`" as
  the integrability of `|ψ̂(u)|²/|u|ᵐ` (under (i) the two agree, `section_2_4_real`); the
  definition of `C_{n,k}` by the integral over `Spin(m) × (0, ∞)` and the first line of its
  simplification are read in `[0, ∞]` under (i) for `ψ̄`, the remaining lines as Clifford-valued
  integrals; THEOREM (ii) for `(n, k) ≠ (0, 0)` (the paper's standing assumption of §2.3);
* the orthogonal basis `{H_{n,k} P_k^{(j)}}` of `L²(ℝᵐ, e^{−|x|²/2})` is read as the Hilbert sum
  of the finite-dimensional pieces `H_n(M_k) = {H_{n,k} P_k : P_k ∈ M_k}` of the real Hilbert space
  `L²(ℝᵐ, e^{−|x|²/2} dx; ℝ_{0,m})` (Euclidean coordinates, the inner product the scalar part); the
  orthogonal basis of `L²(ℝ, e^{−x²/2})` as the Hilbert basis `Heₙ/√n!` of `L²(γ)`, `γ` the standard
  Gaussian measure;
* `P_k(i∂_u)` is read as `iᵏ P_k(∂_u)` (`P_k` homogeneous of degree `k`, the coefficients acting on
  the left), `P_k(∂)` the operator `cliffordPolynomialDiffOp`;
* in §3 the heat operator `∂_t + ∂²_x` is `∂_t − Δ_x` (`∂² = −Δ`, `section_2_1_laplace`), each equation
  stated as a `t`-derivative in the coordinates of `ℝ_{0,m}`, with `x/√(2t) = (2t)^{−1/2} x`; the
  paper's `ψ̄^{√(2t),b,s}_{n,k}` of §3.2 is the conjugate of the family;
* the transforms `F_{n,k}(√(2t), b, s)` of §3.1's special wavelet system are those of signals with values in
  `ℝ_{0,m}` and integrable coordinates (`genCliffordHermiteSpinTransform`);
* "the functions `Ψ` are not the only solutions" is stated by the solution `e^{x₀} t^{1/4}`,
  independent of `b`;
* typographical slips read as intended: "a good candidates" (p. 6), the closing parenthesis of the
  first display of §3.2 (p. 12), the missing `= 0` of the wavelet differential equation (p. 12).

Not stated: the remarks on applications and the history of the subject (pp. 1–2, 10), which make no
mathematical claim; the definitions of the one-dimensional CWT, of the Marr wavelet, of the even
subalgebra and of `Γ(m)`, `Γ⁺`, `Spin(m)` (mathlib's `spinGroup`).

The section *Errata* states the printed forms that the library refutes, each proved by one
declaration (`decisions.md` D25).

This file is [BS01b]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial
open scoped RealInnerProductSpace ENNReal
open ClassicalAnalysis

namespace CliffordAnalysis.BS01b

/-! ## §1: the one-dimensional CWT (pp. 1–2) -/

/-- **[BS01b, §1]**, p. 2: an admissible `g ∈ L¹` has mean value zero. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BS01b, §1]**, p. 2: an admissible real `g ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BS01b, §1]**, p. 2: `g ∈ L¹` decays to zero at infinity, `∫_{|x|>R} |g| → 0`. -/
theorem section_1_decay {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x|}, ‖g x‖) atTop (𝓝 0) :=
  tendsto_integral_norm_abs_gt hg

/-- **[BS01b, §1]**, p. 2: the Clifford–Hermite wavelets of [BS00] are real (`n` even) or vector valued
(`n` odd). -/
theorem section_1_parity {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x =
      if Even n then (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) • 1
      else (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermiteWavelet_radialType n x

/-- **[BS01b, §1]**, p. 2: … and show vanishing moments of any order, `∫ xʲ ψ_n(x) dx = 0`, `j < n`. -/
theorem section_1_moments {m n j : ℕ} (hj : j < n) :
    cliffordIntegral (fun x : EuclideanPoint m => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j *
      cliffordHermiteWavelet m n x) = 0 :=
  cliffordIntegral_ι_pow_mul_cliffordHermiteWavelet hj

/-! ## §2.1: Clifford analysis (pp. 3–4) -/

/-- **[BS01b, §2.1]**, p. 3: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_1_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BS01b, §2.1]**, p. 3: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_1_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BS01b, §2.1]**, p. 3: in `ℂ_m` the conjugation is conjugate linear, `ī = −i`. -/
theorem section_2_1_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BS01b, §2.1]**, p. 3: the inversion is the anti-involution with `eⱼ† = eⱼ`. -/
theorem section_2_1_inversion {m : ℕ} (j : Fin m) :
    CliffordAlgebra.reverse (euclideanCliffordGenerator j) = euclideanCliffordGenerator j :=
  CliffordAlgebra.reverse_ι _

/-- **[BS01b, §2.1]**, p. 3: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_2_1_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BS01b, §2.1]**, p. 3: `Spin(m)` covers `SO(m)`. -/
theorem section_2_1_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} :=
  range_spinOrthogonal

/-- **[BS01b, §2.1]**, p. 3: the covering is two-fold. -/
theorem section_2_1_two_fold {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔
      (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 :=
  spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one s

/-- **[BS01b, §2.1]**, p. 4: the Dirac operator splits the Laplacian, `Δ = −∂²`. -/
theorem section_2_1_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BS01b, §2.1]**, p. 4: `dim M_k = (m + k − 2)!/((m − 2)! k!)`, as the real dimension
`2ᵐ C(m + k − 2, k)`. -/
theorem section_2_1_dim {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial m k) = 2 ^ m * (m + k - 2).choose k :=
  finrank_homogeneousMonogenic_closedForm hm k

/-! ## §2.2: the generalized Hermite polynomials (pp. 4–5) -/

/-- **[BS01b, §2.2]**, p. 4: `H_n(x) = (−1)ⁿ e^{x²/2} dⁿ/dxⁿ e^{−x²/2}`. -/
theorem section_2_2_hermite (n : ℕ) (x : ℝ) :
    aeval x (hermite n) = (-1 : ℝ) ^ n * deriv^[n] (fun y => Real.exp (-(y ^ 2 / 2))) x * Real.exp (x ^ 2 / 2) :=
  hermite_eq_deriv_gaussian' n x

/-- **[BS01b, §2.2]**, p. 4: `∫ e^{−x²/2} H_n(x) H_{n'}(x) dx = √(2π) n! δ_{nn'}`. -/
theorem section_2_2_orthogonality (n n' : ℕ) :
    ∫ x, aeval x (hermite n) * aeval x (hermite n') * Real.exp (-(x ^ 2) / 2) =
      if n = n' then √(2 * π) * n'.factorial else 0 :=
  integral_aeval_hermite_mul_aeval_hermite_mul_exp n n'

/-- **[BS01b, §2.2]**, p. 4: the `H_n/√n!` are a Hilbert basis of `L²(γ)`, `γ` the standard Gaussian. -/
theorem section_2_2_basis :
    ⇑hermiteGaussHilbertBasis = fun n => (√(n.factorial : ℝ))⁻¹ • hermiteGaussLp n :=
  coe_hermiteGaussHilbertBasis

/-- **[BS01b, §2.2]**, p. 4: `e^{|x|²/2} (−∂)ⁿ (e^{−|x|²/2} P_k) = H_{n,k} P_k`. -/
theorem section_2_2_generalized {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (x : EuclideanPoint m) :
    Real.exp (euclideanNormSq x / 2) • ((fun h => -smoothDirac h)^[n]
      (fun y => gaussian y • cliffordPolynomialRealize m P y)) x =
        cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x :=
  exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize hP hPm n x

/-- **[BS01b, §2.2]**, p. 4: `H_{n,k}` is a polynomial of degree `n` in `x` with real coefficients
depending on `k`: `H_{n,k}(x) = h(x)` with `h = hermiteRadial (m + 2k) n` monic of degree `n`. -/
theorem section_2_2_degree {m : ℕ} (k n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k n x =
        Polynomial.aeval (CliffordAlgebra.ι (euclideanQuadraticForm m) x) (hermiteRadial (m + 2 * k) n) ∧
      (hermiteRadial (m + 2 * k) n).coeff n = 1 ∧ (hermiteRadial (m + 2 * k) n).natDegree ≤ n :=
  ⟨rfl, coeff_hermiteRadial_self (m + 2 * k) n, natDegree_hermiteRadial_le (m + 2 * k) n⟩

/-- **[BS01b, §2.2]**, p. 4: `H_{2n+1,k} = (x − ∂) H_{2n,k}`. -/
theorem section_2_2_odd {m : ℕ} (k n : ℕ) :
    (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * cliffordHermiteRadial m k (2 * n) y -
      smoothDirac (cliffordHermiteRadial m k (2 * n)) y) = cliffordHermiteRadial m k (2 * n + 1) :=
  ι_mul_cliffordHermiteRadial_sub_smoothDirac k n

/-- **[BS01b, §2.2]**, p. 4: `H_{2n+2,k} = (x − ∂) H_{2n+1,k} − 2k (x/|x|²) H_{2n+1,k}`, `x ≠ 0`. -/
theorem section_2_2_even {m : ℕ} {y : EuclideanPoint m} (hy : y ≠ 0) (k n : ℕ) :
    cliffordHermiteRadial m k (2 * n + 2) y =
      CliffordAlgebra.ι (euclideanQuadraticForm m) y * cliffordHermiteRadial m k (2 * n + 1) y -
        smoothDirac (cliffordHermiteRadial m k (2 * n + 1)) y -
          (2 * (k : ℝ)) • (((euclideanNormSq y)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
            cliffordHermiteRadial m k (2 * n + 1) y) :=
  cliffordHermiteRadial_two_mul_add_two_eq_sub hy k n

/-- **[BS01b, §2.2]**, p. 5: `H_{0,k} = 1`, `H_{2,k} = x² + 2k + m`,
`H_{4,k} = x⁴ + 2(2k + m + 2)x² + (2k + m)(2k + m + 2)`. -/
theorem section_2_2_examples_even {m : ℕ} (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k 0 x = 1 ∧
      cliffordHermiteRadial m k 2 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 + (2 * (k : ℝ) + m) • 1 ∧
      cliffordHermiteRadial m k 4 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 4 +
        (2 * (2 * (k : ℝ) + m + 2)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 +
          ((2 * (k : ℝ) + m) * (2 * k + m + 2)) • 1 :=
  cliffordHermiteRadial_even_le_four k x

/-- **[BS01b, §2.2]**, p. 5: `H_{1,k} = x`, `H_{3,k} = x³ + (2k + m + 2) x`. -/
theorem section_2_2_examples_odd {m : ℕ} (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k 1 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ∧
      cliffordHermiteRadial m k 3 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 3 +
        (2 * (k : ℝ) + m + 2) • CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  ⟨(cliffordHermiteRadial_odd_le_five k x).2.1, cliffordHermiteRadial_three k x⟩

/-- **[BS01b, §2.2]**, p. 5, the orthogonality relation: for `P ∈ M_k`, `Q ∈ M_{k'}`, `n ≠ n'` or `k ≠ k'`,
`∫ e^{−|x|²/2} (H_{n,k} P)‾ H_{n',k'} Q dx = 0`. -/
theorem section_2_2_orthogonality_generalized {m k k' : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k') (hQm : PolynomialMonogenic Q) {n n' : ℕ} (h : n ≠ n' ∨ k ≠ k') :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x) *
        (cliffordHermiteRadial m k' n' x * cliffordPolynomialRealize m Q x))) = 0 :=
  cliffordIntegral_exp_cliffordConj_cliffordHermiteRadial_mul_eq_zero hP hPm hQ hQm h

/-- **[BS01b, §2.2]**, p. 5: the `H_{n,k} P_k` form an orthogonal basis of `L²(ℝᵐ, e^{−|x|²/2})`:
`L² = ⨁̂_{n,k} H_n(M_k)`, `m ≥ 1`, the class of `H_n(P)` being `x ↦ H_{n,k}(x) P(x)`. -/
theorem section_2_2_basis_generalized {m : ℕ} (hm : 0 < m) :
    IsHilbertSum ℝ (fun i => cliffordHermiteL2 m i) (fun i => (cliffordHermiteL2 m i).subtypeₗᵢ) ∧
      ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
        ∀ n : ℕ, cliffordGaussianL2Realize m (cliffordHermite n P) =ᵐ[gaussianMeasure m]
          fun x => cliffordEuclideanCoords m (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x) :=
  ⟨cliffordHermiteL2_isHilbertSum hm, fun _ _ hP hPm n => cliffordGaussianL2Realize_cliffordHermite_ae_eq hP hPm n⟩

/-- **[BS01b, §2.2]**, p. 5: for `k = 0`, `H_{n,0} = e^{|x|²/2} (−∂)ⁿ e^{−|x|²/2}`, the radial Hermite
polynomials. -/
theorem section_2_2_radial {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x = ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
      (smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x :=
  cliffordHermiteRadial_zero_eq_rodrigues n x

/-! ## §2.3: the generalized Clifford–Hermite wavelets (pp. 5–6) -/

/-- **[BS01b, §2.3]**, p. 5: zero momentum, `∫ e^{−|x|²/2} H_{n,k} P_k dx = 0`, `(n, k) ≠ (0, 0)`. -/
theorem section_2_3_zero_momentum {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x)) = 0 :=
  cliffordIntegral_exp_cliffordHermiteRadial_mul_eq_zero hP hPm h

/-- **[BS01b, §2.3]**, p. 5: `ψ_{n,k} = e^{−|x|²/2} H_{n,k} P_k = (−1)ⁿ ∂ⁿ (e^{−|x|²/2} P_k)`. -/
theorem section_2_3_wavelet {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteWavelet P k n x =
        Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x) ∧
      genCliffordHermiteWavelet P k n x = ((-1 : ℝ) ^ n) • smoothDirac^[n]
        (fun y => Real.exp (-euclideanNormSq y / 2) • cliffordPolynomialRealize m P y) x :=
  ⟨rfl, genCliffordHermiteWavelet_eq_iterate_smoothDirac hP hPm n x⟩

/-- **[BS01b, §2.3]**, p. 5: `ψ_{n,k} ∈ L¹ ∩ L²`. -/
theorem section_2_3_integrable {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => cliffordC m (genCliffordHermiteWavelet P k n (WithLp.ofLp x))) ∧
      MemLp (fun x : EuclideanSpace ℝ (Fin m) => cliffordC m (genCliffordHermiteWavelet P k n (WithLp.ofLp x))) 2 :=
  integrable_genCliffordHermiteWavelet hP hPm n

/-- **[BS01b, §2.3]**, p. 6: for `k = 0` they are the Clifford–Hermite wavelets of [BS00]. -/
theorem section_2_3_radial {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteWavelet (CliffordPolynomial.ofClifford 1) 0 n x = cliffordHermiteWavelet m n x :=
  genCliffordHermiteWavelet_one n x

/-- **[BS01b, §2.3]**, p. 6: `ψ̂_{n,k}(u) = (2π)^{m/2} (−i)ⁿ uⁿ P_k(i∂_u) e^{−|u|²/2}`, with
`P_k(i∂_u) = iᵏ P_k(∂_u)`. -/
theorem section_2_3_fourier {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 0 < m) (n : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) • cliffordC m (genCliffordHermiteWavelet P k n (WithLp.ofLp x)) =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ n * Complex.I ^ k) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ n *
          cliffordPolynomialDiffOp P (fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) (WithLp.ofLp u)) :=
  integral_cexp_smul_genCliffordHermiteWavelet_diffOp hP hPm hm n u

/-- **[BS01b, §2.3]**, p. 6: … `= (2π)^{m/2} (−i)^{n+k} e^{−|u|²/2} uⁿ P_k(u)`. -/
theorem section_2_3_fourier_eval {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 0 < m) (n : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ (n + k) *
          (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ n *
          cliffordPolynomialRealize m P (WithLp.ofLp u)) :=
  cliffordHat_genCliffordHermiteWaveletSchwartz hP hPm hm n u

/-- **[BS01b, §2.3]**, p. 6: "again a product of the Gaussian function with a polynomial of degree
`n + k`": `uⁿ P_k(u)` is the realization of `xⁿ P_k`, homogeneous of degree `k + n`. -/
theorem section_2_3_fourier_degree {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (n : ℕ) (x : EuclideanPoint m) :
    polynomialPosition^[n] P ∈ homogeneousCliffordSubmodule m (k + n) ∧
      cliffordPolynomialRealize m (polynomialPosition^[n] P) x =
        CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ n * cliffordPolynomialRealize m P x :=
  ⟨polynomialPosition_iterate_mem_homogeneous hP n, cliffordPolynomialRealize_iterate_polynomialPosition P n x⟩

/-! ## §2.4: the generalized Clifford–Hermite CWT (pp. 6–10) -/

section Section24

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin m)
local notation "Vₘ" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BS01b, §2.4]**, p. 6: `ψ^{a,b,s}(x) = a^{−m/2} ψ̄(s̄ (x − b) s / a) s̄`. -/
theorem section_2_4_family (ψ : Eₘ → Vₘ) (a : ℝ) (b : Eₘ) (s : Spin) (x : Eₘ) :
    cliffordSpinAdjointFamily ψ a b s x = (a ^ (-(m : ℝ) / 2)) • cliffordCoordMul
      (cliffordDagger m (ψ (a⁻¹ • (spinSandwich s).symm (x - b)))) (cliffordC m (star (s : EuclideanCliffordAlgebra m))) :=
  rfl

/-- **[BS01b, §2.4]**, p. 6: the Fourier transform of the family, `a > 0`:
`ψ̂^{a,b,s}(u) = e^{−i⟨b, u⟩} ψ̂^{a,0,s}(u) = e^{−i⟨b, u⟩} ψ̂^{a,0,1}(s̄us) s̄ = a^{m/2} e^{−i⟨b, u⟩} (ψ̄)^(a s̄us) s̄`. -/
theorem section_2_4_family_fourier (ψ : Eₘ → Vₘ) {a : ℝ} (ha : 0 < a) (b : Eₘ) (s : Spin) (u : Eₘ) :
    cliffordHat (cliffordSpinAdjointFamily ψ a b s) u =
        Complex.exp (-(Complex.I * ⟪u, b⟫)) • cliffordHat (cliffordSpinAdjointFamily ψ a 0 s) u ∧
      cliffordHat (cliffordSpinAdjointFamily ψ a 0 s) u =
        cliffordCoordMul (cliffordHat (cliffordSpinAdjointFamily ψ a 0 1) ((spinSandwich s).symm u))
          (cliffordC m (star (s : EuclideanCliffordAlgebra m))) ∧
      cliffordCoordMul (cliffordHat (cliffordSpinAdjointFamily ψ a 0 1) ((spinSandwich s).symm u))
          (cliffordC m (star (s : EuclideanCliffordAlgebra m))) =
        (a ^ ((m : ℝ) / 2)) • cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y))
          (a • (spinSandwich s).symm u)) (cliffordC m (star (s : EuclideanCliffordAlgebra m))) ∧
      cliffordHat (cliffordSpinAdjointFamily ψ a b s) u =
        Complex.exp (-(Complex.I * ⟪u, b⟫)) • ((a ^ ((m : ℝ) / 2)) • cliffordCoordMul
          (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u))
            (cliffordC m (star (s : EuclideanCliffordAlgebra m)))) :=
  cliffordHat_cliffordSpinAdjointFamily ψ ha b s u

/-- **[BS01b, §2.4]**, p. 7: `T f(a, b, s) = ⟨ψ^{a,b,s}, f⟩ = ∫ (ψ^{a,b,s})† f = a^{−m/2} ∫ s ψ(s̄ (x − b) s / a) f(x) dx`. -/
theorem section_2_4_transform (ψ f : Eₘ → Vₘ) (a : ℝ) (b : Eₘ) (s : Spin) :
    cliffordSpinAdjointTransform ψ f a b s = ∫ x, cliffordPairingC m (cliffordSpinAdjointFamily ψ a b s x) (f x) ∧
      cliffordSpinAdjointTransform ψ f a b s = (a ^ (-(m : ℝ) / 2)) •
        ∫ x, cliffordCoordMul (cliffordMulC (s : EuclideanCliffordAlgebra m) (ψ (a⁻¹ • (spinSandwich s).symm (x - b))))
          (f x) :=
  ⟨rfl, cliffordSpinAdjointTransform_eq_integral ψ f a b s⟩

/-- **[BS01b, §2.4]**, p. 7: `T_{n,k} f(a, b, s) = a^{−m/2} ∫ s e^{−|x−b|²/(2a²)} H_{n,k}(y) P_k(y) f(x) dx`,
`y = s̄ (x − b) s / a`, `a ≠ 0`. -/
theorem section_2_4_transform_hermite {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (f : Eₘ → Vₘ) {a : ℝ} (ha : a ≠ 0) (b : Eₘ) (s : Spin) :
    cliffordSpinAdjointTransform (genCliffordHermiteWaveletSchwartz m P k n) f a b s = (a ^ (-(m : ℝ) / 2)) •
      ∫ x, cliffordCoordMul (cliffordMulC (s : EuclideanCliffordAlgebra m)
        (cliffordC m (Real.exp (-‖x - b‖ ^ 2 / (2 * a ^ 2)) •
          (cliffordHermiteRadial m k n (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b))) *
            cliffordPolynomialRealize m P (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b))))))) (f x) :=
  cliffordSpinAdjointTransform_genCliffordHermiteWaveletSchwartz hP hPm n f ha b s

/-- **[BS01b, §2.4]**, p. 7: the transform in terms of the Fourier transform, `a > 0`. -/
theorem section_2_4_fourier (ψ f : SchwartzMap Eₘ Vₘ) {a : ℝ} (ha : 0 < a) (b : Eₘ) (s : Spin) :
    cliffordSpinAdjointTransform ψ f a b s =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m (cliffordHat (cliffordSpinAdjointFamily ψ a b s) u)
          (cliffordHat f u) ∧
      cliffordSpinAdjointTransform ψ f a b s =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m ((a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I * ⟪b, u⟫)) •
          cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u))
            (cliffordC m (star (s : EuclideanCliffordAlgebra m))))) (cliffordHat f u) ∧
      cliffordSpinAdjointTransform ψ f a b s =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordMulC (s : EuclideanCliffordAlgebra m) (cliffordHat (fun u =>
          cliffordCoordMul (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u)))
            (cliffordHat f u)) (-b)) :=
  cliffordSpinAdjointTransform_eq_cliffordHat ψ f ha b s

/-- **[BS01b, §2.4]**, p. 7, the first line of the Parseval chain:
`[F, G] = C^{−1}(2π)^{−2m} ∫_{Spin(m)} ∫ ∫₀^∞ (s X̂_f(−b))† s X̂_g(−b) da/a db ds`,
`X_f(u) = (ψ̄)^(a s̄us)† f̂(u)`. -/
theorem section_2_4_parseval_1 (ψ f g : SchwartzMap Eₘ Vₘ) (C : ℝ) :
    cliffordSpinWaveletBracket m C (cliffordSpinAdjointTransform ψ f) (cliffordSpinAdjointTransform ψ g) =
      C⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), (((2 * π) ^ (2 * m))⁻¹ * a⁻¹ : ℝ) •
        cliffordPairingC m
          (cliffordMulC (s : EuclideanCliffordAlgebra m) (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m
            (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u))) (cliffordHat f u)) (-b)))
          (cliffordMulC (s : EuclideanCliffordAlgebra m) (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m
            (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u))) (cliffordHat g u)) (-b))))
        ∂spinHaar m :=
  cliffordSpinWaveletBracket_cliffordSpinAdjointTransform_eq_cliffordHat ψ f g C

/-- **[BS01b, §2.4]**, p. 7, the second line of the Parseval chain, under (i) and (ii), `m ≥ 2`, `C ≠ 0`:
`[F, G] = C^{−1}(2π)^{−m} ∫_{Spin(m)} ∫ ∫₀^∞ f̂(u)† (ψ̄)^(a s̄us) s̄ s (ψ̄)^(a s̄us)† ĝ(u) da/a du ds`. -/
theorem section_2_4_parseval_2 (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (hC : cliffordSpinAdmissibility m ψ ≠ 0)
    (f g : SchwartzMap Eₘ Vₘ) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinAdjointTransform ψ f)
        (cliffordSpinAdjointTransform ψ g) =
      ((cliffordSpinAdmissibility m ψ * (2 * π) ^ m)⁻¹ : ℝ) • ∫ s, (∫ u, ∫ a in Ioi (0 : ℝ), a⁻¹ •
        cliffordPairingC m (cliffordHat f u) (cliffordCoordMul (cliffordCoordMul (cliffordCoordMul (cliffordCoordMul
          (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u))
            (cliffordC m (star (s : EuclideanCliffordAlgebra m)))) (cliffordC m (s : EuclideanCliffordAlgebra m)))
              (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y)) (a • (spinSandwich s).symm u))))
                (cliffordHat g u))) ∂spinHaar m :=
  cliffordSpinWaveletBracket_cliffordSpinAdjointTransform_eq_integral hm hi hii hC f g

/-- **[BS01b, §2.4]**, p. 8: under (i), `(ψ̄)^(v) (ψ̄)^(v)† = |(ψ̄)^(v)|²` is real, so `s̄ s = 1` leaves it
alone. -/
theorem section_2_4_real (ψ : Eₘ → Vₘ)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      (r : ℂ) • cliffordC m 1) (v : Eₘ) :
    cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) v)
        (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y)) v)) =
      ((‖cliffordHat (fun y => cliffordDagger m (ψ y)) v‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 :=
  cliffordHat_cliffordDagger_mul_cliffordDagger ψ hi v

/-- **[BS01b, §2.4]**, p. 8: the desired result, `[F, G] = (2π)^{−m} ⟨f̂, ĝ⟩ = ⟨f, g⟩`, `m ≥ 2`, `C_ψ ≠ 0`. -/
theorem section_2_4_parseval (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ} (hψ : CliffordSpinAdjointAdmissible ψ)
    (hC : cliffordSpinAdmissibility m ψ ≠ 0) (f g : SchwartzMap Eₘ Vₘ) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinAdjointTransform ψ f)
        (cliffordSpinAdjointTransform ψ g) =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m (cliffordHat f u) (cliffordHat g u) ∧
      cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinAdjointTransform ψ f)
        (cliffordSpinAdjointTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  ⟨(cliffordSpinWaveletBracket_cliffordSpinAdjointTransform hm hψ hC f g).trans
    (integral_cliffordPairingC_cliffordHat f g).symm, cliffordSpinWaveletBracket_cliffordSpinAdjointTransform hm hψ hC f g⟩

/-- **[BS01b, §2.4]**, p. 8: the admissibility constant: for `u ≠ 0`, `m ≥ 2`,
`∫_{Spin(m)} ∫₀^∞ |(ψ̄)^(a s̄us)|² da/a ds = ∫₀^∞ ∫_{S^{m−1}} |(ψ̄)^(rω)|² dω dr/r = ∫ |(ψ̄)^(u)|²/|u|ᵐ du`. -/
theorem section_2_4_admissibility (hm : 2 ≤ m) (ψ : SchwartzMap Eₘ Vₘ) {u : Eₘ} (hu : u ≠ 0) :
    ∫⁻ s, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ *
        ‖cliffordHat (cliffordDaggerSchwartz ψ) (a • (spinSandwich s).symm u)‖ ^ 2)) ∂spinHaar m =
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat (cliffordDaggerSchwartz ψ) (r • (η : Eₘ))‖ ^ 2)
          ∂sphereMeasure m ∧
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat (cliffordDaggerSchwartz ψ) (r • (η : Eₘ))‖ ^ 2)
          ∂sphereMeasure m =
        ∫⁻ v, ENNReal.ofReal (‖cliffordHat (cliffordDaggerSchwartz ψ) v‖ ^ 2 / ‖v‖ ^ m) :=
  lintegral_cliffordHat_chain hm (cliffordDaggerSchwartz ψ) hu

/-- **[BS01b, §2.4]**, p. 8, the rest of the chain: `∫ (ψ̄)^(u)(ψ̄)^(u)†/|u|ᵐ = ∫ (ψ̄)^(u) ψ̂(−u)/|u|ᵐ
= ∫ ψ̂(−u)† ψ̂(−u)/|u|ᵐ = ∫ ψ̂(u)† ψ̂(u)/|u|ᵐ`. -/
theorem section_2_4_constant_chain (ψ : Eₘ → Vₘ) :
    ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) u)
        (cliffordDagger m (cliffordHat (fun y => cliffordDagger m (ψ y)) u)) =
        ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) u) (cliffordHat ψ (-u)) ∧
      ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat (fun y => cliffordDagger m (ψ y)) u) (cliffordHat ψ (-u)) =
        ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordDagger m (cliffordHat ψ (-u))) (cliffordHat ψ (-u)) ∧
      ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordDagger m (cliffordHat ψ (-u))) (cliffordHat ψ (-u)) =
        ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) :=
  integral_cliffordHat_adjoint_chain ψ

/-- **[BS01b, §2.4]**, p. 8: "it is sufficient to assume `ψ̂‾ ψ̂` real valued": then
`∫ ψ̂† ψ̂/|u|ᵐ = ∫ |ψ̂|²/|u|ᵐ`. -/
theorem section_2_4_constant_real (ψ : Eₘ → Vₘ)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      (r : ℂ) • cliffordC m 1) :
    ∫ u, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      ((∫ u, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m : ℝ) : ℂ) • cliffordC m 1 :=
  integral_cliffordDagger_cliffordHat_mul_eq ψ hi

/-- **[BS01b, §2.4]**, p. 8: "in that case it is also automatically positive": `λ† λ = r` forces `r = |λ|²`. -/
theorem section_2_4_positive {v : Vₘ} {r : ℝ} (h : cliffordCoordMul (cliffordDagger m v) v = (r : ℂ) • cliffordC m 1) :
    r = ‖v‖ ^ 2 :=
  eq_norm_sq_of_cliffordDagger_mul_self h

/-- **[BS01b, §2.4]**, p. 8: `C_ψ = ∫ |ψ̂(u)|²/|u|ᵐ du`, in either normalization of the Fourier transform. -/
theorem section_2_4_constant (ψ : SchwartzMap Eₘ Vₘ) :
    cliffordSpinAdmissibility m ψ = ∫ u : Eₘ, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m :=
  cliffordSpinAdmissibility_eq_cliffordHat ψ

/-- **[BS01b, THEOREM (i)]**, p. 9: a function with `ψ̂‾ ψ̂` real valued and `∫ |ψ̂(u)|²/|u|ᵐ du < ∞` is a
basic wavelet function: it is admissible, so the Parseval formula holds (`section_2_4_parseval`). -/
theorem theorem_i (ψ : SchwartzMap Eₘ Vₘ)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat ψ u)) (cliffordHat ψ u) =
      (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) : CliffordSpinAdjointAdmissible ψ :=
  cliffordSpinAdjointAdmissible_of_cliffordHat ψ hi hii

/-- **[BS01b, THEOREM (i)]**, p. 9: the admissibility condition implies zero momentum, `∫ ψ = 0`. -/
theorem theorem_i_zero_momentum (hm : 0 < m) (ψ : SchwartzMap Eₘ Vₘ)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) : ∫ x, ψ x = 0 :=
  integral_eq_zero_of_integrable_cliffordHat hm ψ hii

/-- **[BS01b, THEOREM (ii)]**, p. 9: if `P̄_k P_k` is real valued, so is `ψ̂‾_{n,k} ψ̂_{n,k}`. -/
theorem theorem_ii_real (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P)
    (hreal : ∀ x, ∃ r : ℝ, cliffordConj (cliffordPolynomialRealize m P x) * cliffordPolynomialRealize m P x =
      algebraMap ℝ (EuclideanCliffordAlgebra m) r) (n : ℕ) (u : Eₘ) :
    ∃ r : ℝ, cliffordCoordMul (cliffordDagger m (cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u))
      (cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u) = (r : ℂ) • cliffordC m 1 :=
  exists_cliffordDagger_cliffordHat_mul_genCliffordHermiteWaveletSchwartz hm hP hPm hreal n u

/-- **[BS01b, THEOREM (ii)]**, p. 9: `∫ |ψ̂_{n,k}(u)|²/|u|ᵐ du < ∞`, `(n, k) ≠ (0, 0)`. -/
theorem theorem_ii_integrable (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0) :
    Integrable fun u : Eₘ => ‖cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u‖ ^ 2 / ‖u‖ ^ m :=
  integrable_norm_sq_cliffordHat_genCliffordHermiteWaveletSchwartz_div hm hP hPm h

/-- **[BS01b, THEOREM (ii)]**, p. 9: the generalized Clifford–Hermite wavelets of the first kind are
admissible. -/
theorem theorem_ii (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P)
    (hreal : ∀ x, ∃ r : ℝ, cliffordConj (cliffordPolynomialRealize m P x) * cliffordPolynomialRealize m P x =
      algebraMap ℝ (EuclideanCliffordAlgebra m) r) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0) :
    CliffordSpinAdjointAdmissible (genCliffordHermiteWaveletSchwartz m P k n) :=
  cliffordSpinAdjointAdmissible_genCliffordHermiteWaveletSchwartz hm hP hPm hreal h

/-- **[BS01b, THEOREM (iii)]**, p. 9: `T_{n,k}` maps `L²(ℝᵐ)` isometrically into
`L²(ℝ₊ × ℝᵐ × Spin(m), C_{n,k}^{−1} a^{−(m+1)} da db ds)`, `m ≥ 2`. -/
theorem theorem_iii (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P)
    (hreal : ∀ x, ∃ r : ℝ, cliffordConj (cliffordPolynomialRealize m P x) * cliffordPolynomialRealize m P x =
      algebraMap ℝ (EuclideanCliffordAlgebra m) r) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0) (f : SchwartzMap Eₘ Vₘ) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinAdjointTransform (genCliffordHermiteWaveletSchwartz m P k n) f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m (genCliffordHermiteWaveletSchwartz m P k n) * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinAdjointTransform hm
    (cliffordSpinAdjointAdmissible_genCliffordHermiteWaveletSchwartz (by omega) hP hPm hreal h) f

/-- **[BS01b, §2.4]**, p. 9: `T_ψ` is no surjection onto `L²(ℝ₊ × ℝᵐ × Spin(m), C^{−1} a^{−(m+1)} da db ds)`. -/
theorem section_2_4_not_surjective (hm : 0 < m) (ψ : SchwartzMap Eₘ Vₘ) {C : ℝ} (hC : 0 < C) :
    ∃ G : Lp Vₘ 2 ((cliffordWaveletMeasure m C).prod (spinHaar m)), ∀ f : Lp Vₘ 2 (volume : Measure Eₘ),
      ¬ (fun p : (ℝ × Eₘ) × Spin => cliffordSpinAdjointTransform ψ f p.1.1 p.1.2 p.2) =ᵐ[(cliffordWaveletMeasure m C).prod
        (spinHaar m)] G :=
  exists_not_ae_eq_cliffordSpinAdjointTransform hm ψ hC

/-- **[BS01b, §2.4]**, p. 10: the reconstruction `f = C^{−1} ∫∫∫ ψ^{a,b,s} F(a, b, s) da/a^{m+1} db ds`,
weakly, `m ≥ 2`. -/
theorem section_2_4_reconstruction (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ} (hψ : CliffordSpinAdjointAdmissible ψ)
    (hC : cliffordSpinAdmissibility m ψ ≠ 0) (f g : SchwartzMap Eₘ Vₘ) :
    (cliffordSpinAdmissibility m ψ)⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordSpinAdjointFamily ψ a b s x))
          (cliffordSpinAdjointTransform ψ f a b s)) ∂spinHaar m =
      ∫ x, cliffordPairingC m (g x) (f x) :=
  cliffordSpinAdjointTransform_reconstruction hm hψ hC f g

/-- **[BS01b, §2.4]**, p. 10: `C^{−1} ∫∫∫ ψ^{a,b,s}(x) F(a, b, s) da/a^{m+1} db ds = [ψ̄^{a,b,s}(x), F]`. -/
theorem section_2_4_reconstruction_bracket (C : ℝ) (Φ F : ℝ → Eₘ → Spin → Vₘ) :
    cliffordSpinWaveletBracket m C (fun a b s => cliffordDagger m (Φ a b s)) F =
      C⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordCoordMul (Φ a b s) (F a b s)) ∂spinHaar m :=
  cliffordSpinWaveletBracket_cliffordDagger_eq C Φ F

end Section24

/-! ## §3.1: the modified heat equation (pp. 10–12) -/

section Section31

variable {m k : ℕ} {P : CliffordPolynomial m}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BS01b, §3.1]**, p. 10: `ψ_{0,0} = e^{−|x|²/2}` has non-vanishing zero momentum,
`∫ e^{−|x|²/2} dx = (2π)^{m/2}`. -/
theorem section_3_1_gaussian (hm : 0 < m) :
    (∀ y : EuclideanPoint m, twoSidedHermiteWavelet (CliffordPolynomial.ofClifford 1) 0 0 y =
        gaussian y • (1 : EuclideanCliffordAlgebra m)) ∧
      ∫ y : EuclideanPoint m, gaussian y = (2 * π) ^ ((m : ℝ) / 2) ∧ (2 * π) ^ ((m : ℝ) / 2) ≠ 0 :=
  integral_twoSidedHermiteWavelet_zero hm

/-- **[BS01b, §3.1]**, p. 10: the printed `h = (2π)^{−m} ψ_{0,0}` gives `h_t = (2π)^{−m/2}` times the heat
kernel, with `∫ h_t = (2π)^{−m/2}` (see the Errata). -/
theorem section_3_1_window {t : ℝ} (ht : 0 < t) (x : Fin m → ℝ) :
    printedHeatKernel m t x = (2 * π) ^ (-(m : ℝ) / 2) * euclideanHeatKernel m t x ∧
      ∫ y : Fin m → ℝ, printedHeatKernel m t y = (2 * π) ^ (-(m : ℝ) / 2) :=
  printedHeatKernel_eq ht x

/-- **[BS01b, §3.1]**, p. 10: the heat kernel `(4πt)^{−m/2} e^{−|x|²/(4t)}` is the fundamental solution
of `∂_t − Δ`: `∂_t h_t = Δ h_t` … -/
theorem section_3_1_heat_kernel {t : ℝ} (ht : 0 < t) (z : Fin m → ℝ) :
    HasDerivAt (fun s => euclideanHeatKernel m s z)
      (∑ i, coordLineDeriv i (coordLineDeriv i (euclideanHeatKernel m t)) z) t :=
  hasDerivAt_euclideanHeatKernel_eq_sum ht z

/-- **[BS01b, §3.1]**, p. 10: … with `∫ h_t = 1`. -/
theorem section_3_1_heat_kernel_mass {t : ℝ} (ht : 0 < t) : ∫ x : Fin m → ℝ, euclideanHeatKernel m t x = 1 :=
  integral_euclideanHeatKernel ht

/-- **[BS01b, §3.1]**, p. 10: the generalized Clifford–Hermite wavelets are no longer solutions of the
heat equation: if `∂_t ψ^{√(2t),b,s}_{n,k}(x) = Δ_b ψ^{√(2t),b,s}_{n,k}(x)`, then `ψ^{√(2t),b,s}_{n,k}(x) = 0`. -/
theorem section_3_1_not_heat (hm : 0 < m) (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (n : ℕ) (s : Spin) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m)
    (h : HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteSpinFamily P k n √(2 * t) b' s x) b)) t) :
    genCliffordHermiteSpinFamily P k n √(2 * t) b s x = 0 :=
  eq_zero_of_hasDerivAt_genCliffordHermiteSpinFamily_heat hm hP hPm n s ht b x h

/-- **[BS01b, §3.1]**, p. 11: `ψ_{n,k}(x/√(2t)) = (−1)ⁿ (2t)^{n/2} ∂ⁿ(e^{−|x|²/(4t)} P_k(x/√(2t)))`. -/
theorem section_3_1_dilate (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x) =
      ((-1) ^ n * (2 * t) ^ ((n : ℝ) / 2)) • smoothDirac^[n] (fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
        cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x :=
  genCliffordHermiteWavelet_smul_eq hP hPm n ht x

/-- **[BS01b, §3.1]**, p. 11: `(−1)ⁿ 2^{−n/2} t^{−n/2} t^{−(m−k)/2} ψ_{n,k}(x/√(2t))
= ∂ⁿ(t^{−(m−k)/2} e^{−|x|²/(4t)} P_k(x/√(2t)))`. -/
theorem section_3_1_dilate_rpow (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    ((-1) ^ n * 2 ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) * t ^ (-((m : ℝ) - k) / 2)) •
        genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x) =
      smoothDirac^[n] (fun x' => (t ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
        cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x :=
  rpow_smul_genCliffordHermiteWavelet_smul_eq hP hPm n ht x

/-- **[BS01b, §3.1]**, p. 11, corrected: `(∂_t − Δ)(e^{−|x|²/(4t)} P_k(x/√(2t)))
= ((m + k)/(2t)) e^{−|x|²/(4t)} P_k(x/√(2t))` (see the Errata). -/
theorem section_3_1_heat_1 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℝ}
    (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 (Real.exp (-euclideanNormSq x / (4 * s)) •
        cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
        (((m : ℝ) + k) / (2 * t)) • (Real.exp (-euclideanNormSq x / (4 * t)) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t :=
  hasDerivAt_exp_smul_realize_heat hP (PolynomialMonogenic.polynomialHarmonic P hPm) ht x

/-- **[BS01b, §3.1]**, p. 11, corrected: `(∂_t − Δ)(t^{−(m+k)/2} e^{−|x|²/(4t)} P_k(x/√(2t))) = 0`. -/
theorem section_3_1_heat_2 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℝ}
    (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 ((s ^ (-((m : ℝ) + k) / 2) * Real.exp (-euclideanNormSq x / (4 * s))) •
        cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
          cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  hasDerivAt_rpow_exp_smul_realize_heat hP (PolynomialMonogenic.polynomialHarmonic P hPm) ht x

/-- **[BS01b, §3.1]**, p. 11, corrected: `(∂_t − Δ)(t^{−(m+n+k)/2} ψ_{n,k}(x/√(2t))) = 0`. -/
theorem section_3_1_heat_3 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((r ^ (-((m : ℝ) + n + k) / 2)) •
        genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + n + k) / 2)) •
        genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  hasDerivAt_rpow_smul_genCliffordHermiteWavelet_heat hP hPm n ht x

/-- **[BS01b, §3.1]**, p. 11, corrected: `(∂_t − Δ)(t^{−(m+2(n+k))/4} t^{−m/4} ψ_{n,k}(x/√(2t))) = 0`. -/
theorem section_3_1_heat_4 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((r ^ (-((m : ℝ) + 2 * ((n : ℝ) + k)) / 4) * r ^ (-(m : ℝ) / 4)) •
        genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + 2 * ((n : ℝ) + k)) / 4) * t ^ (-(m : ℝ) / 4)) •
        genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  hasDerivAt_rpow_mul_rpow_smul_genCliffordHermiteWavelet_heat hP hPm n ht x

/-- **[BS01b, §3.1]**, p. 11, corrected: `(∂_t − Δ − (m + 2(n + k))/(4t))(t^{−m/4} ψ_{n,k}(x/√(2t))) = 0`. -/
theorem section_3_1_heat_5 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((r ^ (-(m : ℝ) / 4)) • genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
      (𝔈 (smoothLaplacian (fun x' => (t ^ (-(m : ℝ) / 4)) •
          genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
        (((m : ℝ) + 2 * ((n : ℝ) + k)) / (4 * t)) •
          ((t ^ (-(m : ℝ) / 4)) • genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t :=
  hasDerivAt_rpow_quarter_smul_genCliffordHermiteWavelet hP hPm n ht x

/-- **[BS01b, §3.1]**, p. 11: `ψ^{√(2t),b,s}_{n,k}(x) = (2t)^{−m/4} ψ̄_{n,k}(s̄ (x − b) s/√(2t)) s̄`. -/
theorem section_3_1_family (P : CliffordPolynomial m) (k n : ℕ) {t : ℝ} (ht : 0 ≤ t) (b : EuclideanPoint m) (s : Spin)
    (x : EuclideanPoint m) :
    genCliffordHermiteSpinFamily P k n √(2 * t) b s x = ((2 * t) ^ (-(m : ℝ) / 4)) •
      (cliffordConj (genCliffordHermiteWavelet P k n (spinPointRotation s ((√(2 * t))⁻¹ • (x - b)))) *
        star (s : EuclideanCliffordAlgebra m)) :=
  genCliffordHermiteSpinFamily_sqrt P k n ht b s x

/-- **[BS01b, §3.1]**, p. 11, corrected: the modified heat equation
`(∂_t − Δ_b − (m + 2(n + k))/(4t)) ψ^{√(2t),b,s}_{n,k}(x) = 0`. -/
theorem section_3_1_modified (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (s : Spin) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
      (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteSpinFamily P k n √(2 * t) b' s x) b +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • genCliffordHermiteSpinFamily P k n √(2 * t) b s x)) t :=
  hasDerivAt_genCliffordHermiteSpinFamily_sqrt hP hPm n s ht b x

/-- **[BS01b, §3.1]**, p. 11: `−∂ψ_{n,k} = ψ_{n+1,k}`. -/
theorem section_3_1_dirac (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ) :
    -smoothDirac (genCliffordHermiteWavelet P k n) = genCliffordHermiteWavelet P k (n + 1) :=
  neg_smoothDirac_genCliffordHermiteWavelet hP hPm n

/-- **[BS01b, §3.1]**, p. 12: `√(2t) ∂_b ψ_{n,k}((x − b)/√(2t)) = ψ_{n+1,k}((x − b)/√(2t))`, `t > 0`. -/
theorem section_3_1_dirac_b (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    √(2 * t) • smoothDirac (fun b' => genCliffordHermiteWavelet P k n ((√(2 * t))⁻¹ • (x - b'))) b =
      genCliffordHermiteWavelet P k (n + 1) ((√(2 * t))⁻¹ • (x - b)) :=
  smul_smoothDirac_genCliffordHermiteWavelet_right hP hPm n (Real.sqrt_pos.2 (mul_pos two_pos ht)).ne' b x

/-- **[BS01b, §3.1]**, p. 12, the first equation of the system:
`√(2t) (ψ^{√(2t),b,s}_{n,k}) ∂_b + ψ^{√(2t),b,s}_{n+1,k} = 0`, `t > 0`. -/
theorem section_3_1_system_1 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (s : Spin) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    √(2 * t) • smoothRightDirac (fun b' => genCliffordHermiteSpinFamily P k n √(2 * t) b' s x) b +
      genCliffordHermiteSpinFamily P k (n + 1) √(2 * t) b s x = 0 :=
  smul_smoothRightDirac_genCliffordHermiteSpinFamily_add hP hPm n (Real.sqrt_pos.2 (mul_pos two_pos ht)).ne' s b x

/-- **[BS01b, §3.1]**, p. 12, the second equation of the system, corrected:
`√(2t) (∂_t − (m + 2(n + k))/(4t)) ψ^{√(2t),b,s}_{n,k} − (ψ^{√(2t),b,s}_{n+1,k}) ∂_b = 0`. -/
theorem section_3_1_system_2 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (s : Spin) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
      (𝔈 ((√(2 * t))⁻¹ • smoothRightDirac (fun b' => genCliffordHermiteSpinFamily P k (n + 1) √(2 * t) b' s x) b +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • genCliffordHermiteSpinFamily P k n √(2 * t) b s x)) t :=
  hasDerivAt_genCliffordHermiteSpinFamily_system hP hPm n s ht b x

/-- **[BS01b, §3.1]**, p. 12, the first equation of the special wavelet system for the transforms:
`√(2t) ∂_b F_{n,k}(√(2t), b, s) − F_{n+1,k}(√(2t), b, s) = 0`, `t > 0`. -/
theorem section_3_1_transform_system_1 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (n : ℕ) {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : Integrable (cliffordCoordinates f)) (s : Spin)
    {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) :
    √(2 * t) • smoothDirac (fun b' => genCliffordHermiteSpinTransform P k n f √(2 * t) b' s) b -
      genCliffordHermiteSpinTransform P k (n + 1) f √(2 * t) b s = 0 :=
  smul_smoothDirac_genCliffordHermiteSpinTransform_sub hP hPm n hf s ht b

/-- **[BS01b, §3.1]**, p. 12, the second equation of the special wavelet system for the transforms,
corrected: `√(2t) (∂_t − (m + 2(n + k))/(4t)) F_{n,k}(√(2t), b, s) + ∂_b F_{n+1,k}(√(2t), b, s) = 0`. -/
theorem section_3_1_transform_system_2 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (n : ℕ) {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : Integrable (cliffordCoordinates f)) (s : Spin)
    {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinTransform P k n f √(2 * r) b s))
      (𝔈 (-((√(2 * t))⁻¹ • smoothDirac (fun b' => genCliffordHermiteSpinTransform P k (n + 1) f √(2 * t) b' s) b) +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • genCliffordHermiteSpinTransform P k n f √(2 * t) b s)) t :=
  hasDerivAt_genCliffordHermiteSpinTransform_system hP hPm n hf s ht b

end Section31

/-! ## §3.2: the wavelet differential equation (p. 12) -/

section Section32

variable {m k : ℕ} {P : CliffordPolynomial m}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BS01b, §3.2]**, p. 12, corrected (`λ = 2(n + k) + m`):
`(∂_t − Δ_b) e^{λx₀} ψ̄^{√(2t),b,s}_{n,k} = (λ/(4t)) e^{λx₀} ψ̄^{√(2t),b,s}_{n,k} = (1/(4t)) ∂_{x₀}(e^{λx₀} ψ̄^{√(2t),b,s}_{n,k})`. -/
theorem section_3_2_display (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (s : Spin) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) (b x : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) r x₀ b s x))
        (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) t x₀ b' s x) b +
          (((m : ℝ) + 2 * (n + k)) / (4 * t)) • genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) t x₀ b s x)) t ∧
      HasDerivAt (fun y₀ => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) t y₀ b s x))
        (𝔈 ((2 * ((n : ℝ) + k) + m) • genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) t x₀ b s x)) x₀ :=
  ⟨hasDerivAt_genCliffordHermiteUmbrella_t hP hPm n s _ ht x₀ b x, hasDerivAt_genCliffordHermiteUmbrella_x₀ P k n _ t x₀ b s x⟩

/-- **[BS01b, §3.2]**, p. 12, corrected: the wavelet differential equation
`(∂_t − Δ_b − (1/(4t)) ∂_{x₀}) Ψ = 0`, `Ψ = e^{(2(n+k)+m) x₀} ψ̄^{√(2t),b,s}_{n,k}`, `t > 0`. -/
theorem section_3_2_wavelet_equation (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (n : ℕ) (s : Spin) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) (b x : EuclideanPoint m) (D : EuclideanCliffordAlgebra m)
    (hD : HasDerivAt (fun y₀ => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) t y₀ b s x)) (𝔈 D) x₀) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) r x₀ b s x))
      (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) + k) + m) t x₀ b' s x) b +
        (1 / (4 * t)) • D)) t :=
  hasDerivAt_genCliffordHermiteUmbrella hP hPm n s ht x₀ b x D hD

/-- **[BS01b, §3.2]**, p. 12: the `Ψ` are not the only solutions: `u = e^{x₀} t^{1/4}` solves the
wavelet differential equation. -/
theorem section_3_2_other_solutions (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 ((Real.exp x₀ * r ^ ((1 : ℝ) / 4)) • (1 : EuclideanCliffordAlgebra m))) (𝔈 (smoothLaplacian
      (fun _ : EuclideanPoint m => (Real.exp x₀ * t ^ ((1 : ℝ) / 4)) • (1 : EuclideanCliffordAlgebra m)) b +
        (1 / (4 * t)) • ((Real.exp x₀ * t ^ ((1 : ℝ) / 4)) • (1 : EuclideanCliffordAlgebra m)))) t ∧
      HasDerivAt (fun y₀ => Real.exp y₀ * t ^ ((1 : ℝ) / 4)) (Real.exp x₀ * t ^ ((1 : ℝ) / 4)) x₀ :=
  hasDerivAt_exp_mul_rpow_quarter x₀ ht b

end Section32

/-! ## Errata -/

section Errata

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BS01b, §3.1]**, p. 10, `h = (2π)^{−m} ψ_{0,0}` as printed: `h_t` is not the fundamental solution of
the heat operator, `∫ h_t ≠ 1`, `m ≥ 1` (the normalization is `(2π)^{−m/2}`). -/
theorem section_3_1_window_printed (hm : 0 < m) :
    ¬ ∀ t : ℝ, 0 < t → ∫ y : Fin m → ℝ, printedHeatKernel m t y = 1 :=
  not_forall_integral_printedHeatKernel_eq_one hm

/-- **[BS01b, §3.1]**, p. 11, the coefficient `(m − k)/(2t)` as printed is false, `m ≥ 2`. -/
theorem section_3_1_heat_1_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 (Real.exp (-euclideanNormSq x / (4 * s)) •
          cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => Real.exp (-euclideanNormSq x' / (4 * t)) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
          (((m : ℝ) - k) / (2 * t)) • (Real.exp (-euclideanNormSq x / (4 * t)) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t :=
  not_forall_hasDerivAt_exp_smul_realize_monogenic_printed hm

/-- **[BS01b, §3.1]**, p. 11, the exponent `−(m − k)/2` as printed is false, `m ≥ 2`. -/
theorem section_3_1_heat_2_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun s => 𝔈 ((s ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x / (4 * s))) •
          cliffordPolynomialRealize m P (((2 * s) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) - k) / 2) * Real.exp (-euclideanNormSq x' / (4 * t))) •
            cliffordPolynomialRealize m P (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  not_forall_hasDerivAt_rpow_exp_smul_realize_monogenic_printed hm

/-- **[BS01b, §3.1]**, p. 11, the exponent `−(m + n − k)/2` as printed is false, `m ≥ 2`. -/
theorem section_3_1_heat_3_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 ((r ^ (-((m : ℝ) + n - k) / 2)) •
          genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + n - k) / 2)) •
          genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  not_forall_hasDerivAt_rpow_smul_genCliffordHermiteWavelet_printed hm

/-- **[BS01b, §3.1]**, p. 11, the exponents `−(m + 2(n − k))/4` and `−m/4` as printed are false, `m ≥ 2`. -/
theorem section_3_1_heat_4_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 ((r ^ (-((m : ℝ) + 2 * ((n : ℝ) - k)) / 4) * r ^ (-(m : ℝ) / 4)) •
          genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-((m : ℝ) + 2 * ((n : ℝ) - k)) / 4) * t ^ (-(m : ℝ) / 4)) •
          genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x)) t :=
  not_forall_hasDerivAt_rpow_mul_rpow_smul_genCliffordHermiteWavelet_printed hm

/-- **[BS01b, §3.1]**, p. 11, the coefficient `(m + 2(n − k))/(4t)` of `t^{−m/4} ψ_{n,k}` as printed is false,
`m ≥ 2`. -/
theorem section_3_1_heat_5_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 ((r ^ (-(m : ℝ) / 4)) • genCliffordHermiteWavelet P k n (((2 * r) ^ (-(1 : ℝ) / 2)) • x)))
        (𝔈 (smoothLaplacian (fun x' => (t ^ (-(m : ℝ) / 4)) •
            genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x')) x +
          (((m : ℝ) + 2 * ((n : ℝ) - k)) / (4 * t)) •
            ((t ^ (-(m : ℝ) / 4)) • genCliffordHermiteWavelet P k n (((2 * t) ^ (-(1 : ℝ) / 2)) • x)))) t :=
  not_forall_hasDerivAt_rpow_quarter_smul_genCliffordHermiteWavelet_printed hm

/-- **[BS01b, §3.1]**, p. 11, the modified heat equation as printed, with `(m + 2(n − k))/(4t)`, is false,
`m ≥ 2`. -/
theorem section_3_1_modified_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ b x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
        (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteSpinFamily P k n √(2 * t) b' s x) b +
          (((m : ℝ) + 2 * ((n : ℝ) - k)) / (4 * t)) • genCliffordHermiteSpinFamily P k n √(2 * t) b s x)) t :=
  not_forall_hasDerivAt_genCliffordHermiteSpinFamily_printed hm

/-- **[BS01b, §3.1]**, p. 12, the second equation of the system as printed is false, `m ≥ 2`. -/
theorem section_3_1_system_2_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ b x : EuclideanPoint m,
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinFamily P k n √(2 * r) b s x))
        (𝔈 ((√(2 * t))⁻¹ • smoothRightDirac (fun b' => genCliffordHermiteSpinFamily P k (n + 1) √(2 * t) b' s x) b +
          (((m : ℝ) + 2 * ((n : ℝ) - k)) / (4 * t)) • genCliffordHermiteSpinFamily P k n √(2 * t) b s x)) t :=
  not_forall_hasDerivAt_genCliffordHermiteSpinFamily_system_printed hm

/-- **[BS01b, §3.1]**, p. 12, the second equation of the special wavelet system for the transforms,
as printed, with `(m + 2(n − k))/(4t)`, is false, `m ≥ 2`. -/
theorem section_3_1_transform_system_2_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ (b : EuclideanPoint m) (f : EuclideanPoint m → EuclideanCliffordAlgebra m),
      Integrable (cliffordCoordinates f) →
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinTransform P k n f √(2 * r) b s))
        (𝔈 (-((√(2 * t))⁻¹ • smoothDirac (fun b' => genCliffordHermiteSpinTransform P k (n + 1) f √(2 * t) b' s) b) +
          (((m : ℝ) + 2 * ((n : ℝ) - k)) / (4 * t)) • genCliffordHermiteSpinTransform P k n f √(2 * t) b s)) t :=
  not_forall_hasDerivAt_genCliffordHermiteSpinTransform_system_printed hm

/-- **[BS01b, §3.2]**, p. 12, the first display as printed, with `λ = 2(n − k) + m`, is false, `m ≥ 2`. -/
theorem section_3_2_display_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ (x₀ : ℝ) (b x : EuclideanPoint m),
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) r x₀ b s x))
        (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) t x₀ b' s x) b +
          ((2 * ((n : ℝ) - k) + m) / (4 * t)) • genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) t x₀ b s x)) t :=
  not_forall_hasDerivAt_genCliffordHermiteUmbrella_t_printed hm

/-- **[BS01b, §3.2]**, p. 12, the umbrella wavelets as printed, `e^{(2(n−k)+m) x₀} ψ̄^{√(2t),b,s}_{n,k}`, do not
satisfy the wavelet differential equation, `m ≥ 2`. -/
theorem section_3_2_wavelet_equation_printed (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial m), P ∈ homogeneousCliffordSubmodule m k → PolynomialMonogenic P →
      ∀ (n : ℕ) (s : Spin) (t : ℝ), 0 < t → ∀ (x₀ : ℝ) (b x : EuclideanPoint m) (D : EuclideanCliffordAlgebra m),
      HasDerivAt (fun y₀ => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) t y₀ b s x)) (𝔈 D) x₀ →
      HasDerivAt (fun r => 𝔈 (genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) r x₀ b s x))
        (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteUmbrella P k n (2 * ((n : ℝ) - k) + m) t x₀ b' s x) b +
          (1 / (4 * t)) • D)) t :=
  not_forall_hasDerivAt_genCliffordHermiteUmbrella_printed hm

end Errata

end CliffordAnalysis.BS01b

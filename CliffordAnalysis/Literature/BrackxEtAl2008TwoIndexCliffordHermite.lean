/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LiftedCliffordHermiteWavelet
public import CliffordAnalysis.Transform.TwoIndexCliffordHermiteZonal
public import CliffordAnalysis.Spherical.Spin.PinSurjective
public import CliffordAnalysis.Transform.HermiteWaveletLine

/-!
# [BDeSDeSS08]: Two-index Clifford–Hermite polynomials with applications in wavelet analysis

F. Brackx, H. De Schepper, N. De Schepper and F. Sommen, "Two-index Clifford–Hermite polynomials with
applications in wavelet analysis," *J. Math. Anal. Appl.* 341 (2008), no. 1, 120–130
(doi:10.1016/j.jmaa.2007.10.009, Zbl 1143.30021).  Read in full in the authors' 20-page preprint of 2007-09-23
(the corpus's TeX source and its PDF), whose page numbers the docstrings give.  §1, pp. 2–4: introduction.  §2,
pp. 5–7: the Clifford toolbox, display (2).  §3, pp. 7–9: the two-index polynomials, displays (3), (4).  §4,
pp. 9–11: Proposition 1, Remarks 1–2, Theorem 1, the zonal expansion.  §5, pp. 11–12: the Clifford–Morlet
wavelets, Lemma 3.  §6, p. 12: `ℓ = 0`.  §7, pp. 13–15: the lifted polynomials (Remark 4, Theorem 2) and wavelets.
§8, pp. 16–19: the generalized lifted polynomials ((6), (7), Proposition 2, Theorem 3) and wavelets (Lemma 5).

The setting.  `ℝ_{0,m}` is `EuclideanCliffordAlgebra m`, the vector variable `x` is
`CliffordAlgebra.ι (euclideanQuadraticForm m) x`; `ℂ_m` is `CliffordCoordVec m` with `cliffordCoordMul`,
`cliffordDagger` and `cliffordC m`; `x` read in `ℂ_m` is `cliffordVecCL m x`.  `H_{k,ℓ}(x, t)` is
`twoIndexHermite m k ℓ x t`, the Gabor weight `e^{i⟨x,t⟩ − |x|²/2}` is `gaborWeight x t`, the right Dirac operator
in `t` is `rightDiracC m`, the Clifford–Morlet wavelet `ψ_{k,ℓ}(·, t)` is `cliffordMorletSchwartz m k ℓ t`.
`H*_{s,ℓ,k}` is `liftedCliffordHermite m k ℓ s` (real coefficients `liftedHermiteVector (m + 2k) ℓ s` in the vector
variable; `k = 0` for `H*_{s,ℓ}`), the paper's undefined `C_j` (`C_{j,k}`) is `vectorDiracConstant (m + 2k) j`
(`j` for even `j`, `j + m + 2k − 1` for odd `j`), `P_k` is a Clifford polynomial homogeneous of degree `k` and
monogenic, the Gaussian pairing `∫ P† Q e^{−|x|²/2}` of polynomials is `hermiteInner`.  `ψ*_{s,ℓ,k}` is
`liftedHermiteWaveletSchwartz m P k ℓ s` (`P = 1`, `k = 0` for `ψ*_{s,ℓ}`), its CWT `liftedHermiteCWT m ℓ s` with
constant `liftedHermiteAdmissibility m ℓ s`; `𝓕` is `unitaryFourier`, `ψ̂ = (2π)^{m/2}𝓕` is `cliffordHat`.

Where the formal statement departs from the paper:

* the index names: the paper writes `H*_{k,ℓ}` in §7 and `H*_{s,ℓ,k}` in §8; the library uses the second order
  of arguments throughout;
* the complex Dirac operator `∂_{z^c} = ½(∂_x + i∂_t)` acts on `ℂ_m`-valued functions of `(x, t)`, both Dirac
  operators from the left (`complexDiracC`); `H_k(z^c)` is the real polynomial `H_k` evaluated at `z^c = x − it` in
  `ℂ_m` (`cliffordComplexVecEval`); the CK extension `F*` of the complex Gabor weight is `F₁ + iF₂` with `F₁`, `F₂`
  the CK extensions of its real and imaginary parts, each on its own `x₀`-normal neighbourhood, with its series near
  each `(0, x)`;
* the zonal monogenics `Z_{p,s}` are `fischerZonal`: [BDeSS03]'s for `m ≥ 3`, and for `m = 2` the plane zonal
  monogenics `(−1)ˢ C(p, ⌊s/2⌋)/(2ᵖ p!) (−t x)^{p−s}` (`planeZonal`), where the Gegenbauer construction degenerates;
* the double CK extension `G*` of §3 is read through its coefficients: `H_{k,ℓ}` is built by the creation operator
  `x − it − ∂_x` from `H_{0,ℓ} = (−ix)^ℓ`, the Rodrigues formulas (4) and `∂_t^ℓ e^φ = (ix)^ℓ e^φ` are proved;
  the CK extension in `x` of `xˡ e^{−|x|²/2} P_k` is proved with its series (§§7.1, 8.1);
* the degree statements of Remark 2 are read as "`H_{k,ℓ} − (−i)^ℓ x^{k+ℓ}` has degree `< k + ℓ` in `x`" and
  "`H_{k,ℓ} − (−i)^{k+ℓ} t^k x^ℓ` has degree `< k` in `t`";
* Proposition 2 B is stated off the origin, where `x/|x|²` is defined;
* the orthogonality relations are proved through the Gaussian pairing (Theorem 3) and parity, not the paper's
  spherical-coordinate argument;
* the mother wavelet conditions of §8.2 take `P_kP_k†` scalar (as the paper does) and `P_k ≠ 0`; the CWT with
  rotations is that of [BS01]; the Parseval formulas are stated for Schwartz signals; the moment and Fourier
  statements take `m ≥ 1`, the Parseval formulas `m ≥ 2`.

Not stated: the remarks on applications in §1, the definitions of monogenicity, of spherical monogenics and of
`x₀`-normal neighbourhoods, and "candidates for mother wavelets".

The section *Errata* states the printed forms the library refutes (D25): the Parseval formula on the line with
`C_ψ` (p. 3; the integral over `a > 0` gives `C_ψ/2`, as in [BDeSS06d]) and the example of §7.1 (p. 14),
`∫ (H*_{0,2t})† H*_{2,2t} e^{−|x|²/2} = −2t(2t − 2 + m)`, which drops the factor `∫ |x|^{4t−2} e^{−|x|²/2} dV`.

This file is [BDeSDeSS08]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Polynomial
open scoped RealInnerProductSpace
open ClassicalAnalysis

namespace CliffordAnalysis.BDeSDeSS08

/-! ## §1: introduction (pp. 2–4) -/

/-- **[BDeSDeSS08, §1]**, p. 3: an admissible `ψ ∈ L¹` has zero momentum. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BDeSDeSS08, §1]**, p. 3: an admissible real `ψ ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BDeSDeSS08, §1]**, p. 4: the Clifford–Hermite wavelets refine the Marr wavelets, `ψ_{2N} = (−Δ)ᴺ e^{−|x|²/2}`. -/
theorem section_1_marr {m : ℕ} (N : ℕ) :
    cliffordHermiteWavelet m (2 * N) = (fun f => -smoothLaplacian f)^[N]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) :=
  cliffordHermiteWavelet_two_mul N

/-- **[BDeSDeSS08, §1]**, p. 4: `ψ_{2N+1} = −∂ ψ_{2N}`. -/
theorem section_1_marr_odd {m : ℕ} (N : ℕ) :
    cliffordHermiteWavelet m (2 * N + 1) = -smoothDirac (cliffordHermiteWavelet m (2 * N)) :=
  cliffordHermiteWavelet_two_mul_add_one N

/-! ## §2: the Clifford toolbox (pp. 5–7) -/

/-- **[BDeSDeSS08, §2]**, p. 5: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeSDeSS08, §2]**, p. 5: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BDeSDeSS08, §2]**, p. 5: the Hermitian conjugate `λ† = ∑ λ_A^c ē_A` is conjugate linear. -/
theorem section_2_hermitian_conjugate {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BDeSDeSS08, §2]**, p. 6: the vector variable `x = ∑ eⱼxⱼ`. -/
theorem section_2_vector {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      ∑ i, x i • CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) :=
  ι_eq_sum_smul_generator x

/-- **[BDeSDeSS08, §2]**, p. 6: `x y = x · y + x ∧ y` with `x · y = −⟨x, y⟩`. -/
theorem section_2_product {m : ℕ} (x y : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      wedgeBivector x y - algebraMap ℝ (EuclideanCliffordAlgebra m) (x ⬝ᵥ y) :=
  ι_mul_ι_eq_wedgeBivector x y

/-- **[BDeSDeSS08, §2]**, p. 6: `x² = −|x|²`. -/
theorem section_2_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BDeSDeSS08, §2]**, p. 6: every `s ∈ Spin(m)` is a product of an even number of unit vectors. -/
theorem section_2_spin {m : ℕ} (hm : 0 < m) (s : spinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), Even w.length ∧ (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) = (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod :=
  exists_eq_prod_of_mem_spinGroup hm s

/-- **[BDeSDeSS08, §2]**, p. 6: `Spin(m)` covers `SO(m)`. -/
theorem section_2_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} :=
  range_spinOrthogonal

/-- **[BDeSDeSS08, §2]**, p. 6: the rotation of `s ∈ Spin(m)` is `T(x) = s x s̄`. -/
theorem section_2_rotation {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanSpace ℝ (Fin m)) :
    euclideanVec (spinSandwich s x) =
      (s : EuclideanCliffordAlgebra m) * euclideanVec x * star (s : EuclideanCliffordAlgebra m) :=
  euclideanVec_spinSandwich s x

/-- **[BDeSDeSS08, §2]**, p. 6: the Dirac operator factorizes the Laplacian, `Δ = −∂²`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSDeSS08, §2]**, p. 6: a real-analytic function on an open `Ω ⊆ ℝᵐ` has a CK extension, monogenic on an
`x₀`-normal neighbourhood of `Ω`. -/
theorem section_2_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm hΩ hf

/-- **[BDeSDeSS08, (2)]**, p. 7: the CK extension is `F*(x₀, x) = ∑ (−1)ˡ x₀ˡ/ℓ! ∂ˡ F(x)` near `x₀ = 0`, in
coordinates. -/
theorem formula_2 {m : ℕ} (hm : m ≠ 0) {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ∀ y ∈ Ω, F (0, y) = f y) {x : EuclideanPoint m} (hx : x ∈ Ω) (hxU : ((0 : ℝ), x) ∈ U) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun k => (t ^ k / k.factorial) •
          euclideanCliffordCoordinateEquiv m ((fun g => -smoothDirac g)^[k] f x))
        (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU hF hΩ hf hx hxU

/-- **[BDeSDeSS08, §2]**, p. 7: the fundamental formulae `∂[xˢ P_k] = −s xˢ⁻¹ P_k` (`s` even),
`−(s + 2k + m − 1) xˢ⁻¹ P_k` (`s` odd), for an inner spherical monogenic `P_k`. -/
theorem section_2_fundamental {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialDirac (vecPolyAct (X ^ s) P)) x =
      -(vectorDiracConstant ((m : ℝ) + 2 * k) s •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (s - 1) * cliffordPolynomialRealize m P x)) :=
  realize_polynomialDirac_vecPolyAct_X_pow hP hPm s x

/-! ## §3: the two-index Clifford–Hermite polynomials (pp. 7–9) -/

/-- **[BDeSDeSS08, §3]**, p. 7: `(x − it)² = −|x|² + |t|² + 2i⟨x, t⟩`, a scalar. -/
theorem section_3_square {m : ℕ} (x t : EuclideanSpace ℝ (Fin m)) :
    cliffordCoordMul (cliffordVecCL m x - Complex.I • cliffordVecCL m t)
        (cliffordVecCL m x - Complex.I • cliffordVecCL m t) =
      ((-‖x‖ ^ 2 + ‖t‖ ^ 2 : ℝ) + 2 * ⟪x, t⟫ * Complex.I) • cliffordC m 1 :=
  cliffordCoordMul_sub_I_smul_self x t

/-- **[BDeSDeSS08, §3]**, p. 7: `e^{i⟨x,t⟩ − |x|²/2} = exp((x − it)²/2) e^{−|t|²/2}`. -/
theorem section_3_weight {m : ℕ} (x t : EuclideanSpace ℝ (Fin m)) :
    gaborWeight x t = Complex.exp ((((-‖x‖ ^ 2 + ‖t‖ ^ 2 : ℝ) : ℂ) + 2 * ⟪x, t⟫ * Complex.I) / 2) *
      (Real.exp (-‖t‖ ^ 2 / 2) : ℂ) :=
  gaborWeight_eq_exp_sq x t

/-- **[BDeSDeSS08, (3)]**, p. 8: `H_k(x) = (−1)ᵏ ∂ᵏ[e^{−|x|²/2}] e^{|x|²/2}`. -/
theorem formula_3 {m : ℕ} (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 k x = ((-1) ^ k * Real.exp (euclideanNormSq x / 2)) •
      (smoothDirac^[k] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x :=
  cliffordHermiteRadial_zero_eq_rodrigues k x

/-- **[BDeSDeSS08, §3]**, p. 9: `∂_t^ℓ e^{i⟨x,t⟩} = (ix)^ℓ e^{i⟨x,t⟩}`, the derivatives in `t` acting from the
right. -/
theorem section_3_t_derivative {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (ℓ : ℕ) :
    (rightDiracC m)^[ℓ] (fun s => gaborWeight y s • cliffordC m 1) =
      fun s => gaborWeight y s • (Complex.I ^ ℓ •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp y) ^ ℓ)) :=
  iterate_rightDiracC_gaborWeight y ℓ

/-- **[BDeSDeSS08, §3]**, p. 9: the Rodrigues formula
`H_{k,ℓ} = (−1)^{k+ℓ} e^{−φ} ∂_x^k ∂_t^ℓ [e^φ]`, `φ = i⟨x, t⟩ − |x|²/2`, read for the Clifford–Morlet wavelet
`e^φ H_{k,ℓ}`. -/
theorem section_3_rodrigues {m : ℕ} (k ℓ : ℕ) (t x : EuclideanSpace ℝ (Fin m)) :
    cliffordMorletSchwartz m k ℓ t x = ((-1 : ℂ) ^ (k + ℓ)) •
      (diracC m)^[k] (fun y => (rightDiracC m)^[ℓ] (fun s => gaborWeight y s • cliffordC m 1) t) x :=
  cliffordMorletSchwartz_eq_iterate k ℓ t x

/-- **[BDeSDeSS08, (4)]**, p. 9: `H_{k,ℓ}(x, t) = (−1)^{k+ℓ} e^{−φ} ∂_x^k [e^φ (ix)^ℓ]`. -/
theorem formula_4 {m : ℕ} (k ℓ : ℕ) (x t : EuclideanSpace ℝ (Fin m)) :
    twoIndexHermite m k ℓ x t = ((-1 : ℂ) ^ (k + ℓ) * (gaborWeight x t)⁻¹) •
      (diracC m)^[k] (fun y => gaborWeight y t •
        (Complex.I ^ ℓ • cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp y) ^ ℓ))) x :=
  twoIndexHermite_rodrigues k ℓ x t

/-- **[BDeSDeSS08, §3]**, p. 9: `H_{0,ℓ}(x, t) = (−ix)^ℓ`. -/
theorem section_3_zero {m : ℕ} (ℓ : ℕ) (x t : EuclideanSpace ℝ (Fin m)) :
    twoIndexHermite m 0 ℓ x t =
      (-Complex.I) ^ ℓ • cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) ^ ℓ) :=
  twoIndexHermite_zero ℓ x t

/-- **[BDeSDeSS08, §3]**, p. 8: the CK extension of the Gabor weight in `x`, `t` a parameter: the CK extensions
`F₁`, `F₂` of its real and imaginary parts give `F* = F₁ + iF₂ = ∑ₖ x₀ᵏ/k! H_{k,0}(x, t) e^{i⟨x,t⟩ − |x|²/2}` near
each `(0, x)`, `m ≥ 1`. -/
theorem section_3_ck_extension {m : ℕ} (hm : m ≠ 0) (t : EuclideanSpace ℝ (Fin m)) :
    ∃ U₁ U₂, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U₁ ∧
      IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U₂ ∧
      ∃ F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
        SmoothCKMonogenicOnNhd F₁ U₁ ∧ SmoothCKMonogenicOnNhd F₂ U₂ ∧
        (∀ x : EuclideanSpace ℝ (Fin m), cliffordC m (F₁ (0, WithLp.ofLp x)) +
          Complex.I • cliffordC m (F₂ (0, WithLp.ofLp x)) = gaborWeight x t • cliffordC m 1) ∧
        ∀ x : EuclideanSpace ℝ (Fin m), ∃ r > 0, ∀ x₀ : ℝ, |x₀| < r →
          HasSum (fun k => ((x₀ ^ k / k.factorial : ℝ) : ℂ) • (gaborWeight x t • twoIndexHermite m k 0 x t))
            (cliffordC m (F₁ (x₀, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (x₀, WithLp.ofLp x))) :=
  exists_gaborWeight_ckExtension hm t

/-- **[BDeSDeSS08, §3]**, p. 8: the series of `F*` in the radial Clifford–Hermite polynomials of the complex vector
variable, `F*(x₀, x) = ∑ₖ x₀ᵏ/k! H_k(z^c) e^{i⟨x,t⟩ − |x|²/2}`, `z^c = x − it`, `m ≥ 1`. -/
theorem section_3_ck_series {m : ℕ} (hm : 0 < m) (t : EuclideanSpace ℝ (Fin m))
    {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanSpace ℝ (Fin m)} {x₀ : ℝ}
    (h : HasSum (fun k => ((x₀ ^ k / k.factorial : ℝ) : ℂ) • (gaborWeight x t • twoIndexHermite m k 0 x t))
      (cliffordC m (F₁ (x₀, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (x₀, WithLp.ofLp x)))) :
    HasSum (fun k => ((x₀ ^ k / k.factorial : ℝ) : ℂ) • (gaborWeight x t •
        cliffordComplexVecEval m (hermiteRadial (m + 2 * 0) k) (cliffordVecCL m x - Complex.I • cliffordVecCL m t)))
      (cliffordC m (F₁ (x₀, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (x₀, WithLp.ofLp x))) :=
  hasSum_gaborWeight_ckExtension_complex hm t h

/-- **[BDeSDeSS08, §3]**, p. 8: `∂_xᵏ [e^{i⟨x,t⟩ − |x|²/2}] = ∂_{z^c}ᵏ [exp((z^c)²/2)] e^{−|t|²/2}` with the complex
Dirac operator `∂_{z^c} = ½(∂_x + i∂_t)`. -/
theorem section_3_complex_dirac {m : ℕ} (k : ℕ) (x t : EuclideanSpace ℝ (Fin m)) :
    (diracC m)^[k] (fun y => gaborWeight y t • cliffordC m 1) x =
      (Real.exp (-‖t‖ ^ 2 / 2) : ℂ) • (complexDiracC m)^[k] (fun y s => gaborSq y s • cliffordC m 1) x t :=
  iterate_diracC_gaborWeight_eq_complexDiracC k x t

/-- **[BDeSDeSS08, §3]**, p. 8: `∂_{z^c}ᵏ [exp((z^c)²/2)] = (−1)ᵏ exp((z^c)²/2) H_{k,0}(x, t)`. -/
theorem section_3_complex_dirac_hermite {m : ℕ} (k : ℕ) :
    (complexDiracC m)^[k] (fun x t => gaborSq x t • cliffordC m 1) =
      fun x t => ((-1) ^ k * gaborSq x t) • twoIndexHermite m k 0 x t :=
  iterate_complexDiracC_gaborSq k

/-- **[BDeSDeSS08, §4]**, p. 10: the Fischer expansion `⟨x, t⟩ᵖ/p! = ∑_{s ≤ p} xˢ Z_{p,s}(x, t) tˢ`, `m ≥ 2`. -/
theorem section_4_fischer {m : ℕ} (hm : 2 ≤ m) (p : ℕ) (x t : EuclideanPoint m) :
    ∑ s ∈ Finset.range (p + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s * fischerZonal m p s x t *
      CliffordAlgebra.ι (euclideanQuadraticForm m) t ^ s =
      algebraMap ℝ _ ((x ⬝ᵥ t) ^ p / p.factorial) :=
  sum_ι_pow_mul_fischerZonal_mul_ι_pow hm p x t

/-- **[BDeSDeSS08, §4]**, p. 10: `Z_{p,s}` is homogeneous of degree `p − s` in `x` and in `t`, left monogenic in `x`
and right monogenic in `t`. -/
theorem section_4_zonal {m : ℕ} (p s : ℕ) (c : ℝ) (x t : EuclideanPoint m) :
    fischerZonal m p s (c • x) t = c ^ (p - s) • fischerZonal m p s x t ∧
      fischerZonal m p s x (c • t) = c ^ (p - s) • fischerZonal m p s x t ∧
      SmoothMonogenic (fun y => fischerZonal m p s y t) ∧
      smoothRightDirac (fun y => fischerZonal m p s x y) = 0 :=
  ⟨fischerZonal_smul_left p s c x t, fischerZonal_smul_right p s c x t,
    smoothMonogenic_fischerZonal p s t, smoothRightDirac_fischerZonal p s x⟩

/-- **[BDeSDeSS08, §4]**, pp. 10–11: the expansion of the two-index polynomials in generalized lifted Clifford–Hermite
polynomials and zonal monogenics,
`H_{k,ℓ}(x, t) = (−1)^ℓ ∑ₚ i^{p+ℓ} (∑_{s ≤ p} H*_{k,s+ℓ,p−s}(x) Z_{p,s}(x, t) tˢ) e^{−i⟨x,t⟩}`, `m ≥ 2`. -/
theorem section_4_zonal_expansion {m : ℕ} (hm : 2 ≤ m) (k ℓ : ℕ) (x t : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun p => ((-1) ^ ℓ * Complex.I ^ (p + ℓ) * Complex.exp (-(((⟪x, t⟫ : ℝ) : ℂ) * Complex.I))) •
        ∑ s ∈ Finset.range (p + 1), cliffordC m (liftedCliffordHermite m (p - s) (s + ℓ) k (WithLp.ofLp x) *
          fischerZonal m p s (WithLp.ofLp x) (WithLp.ofLp t) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp t) ^ s))
      (twoIndexHermite m k ℓ x t) :=
  hasSum_twoIndexHermite_zonal hm k ℓ x t

/-- **[BDeSDeSS08, §6]**, p. 12: `H_{k,0}(x, t) = H_k(z^c)`, the radial Clifford–Hermite polynomial `H_k` at the
complex vector `z^c = x − it` of `ℂ_m`, `m ≥ 1`. -/
theorem section_6 {m : ℕ} (hm : 0 < m) (k : ℕ) (x t : EuclideanSpace ℝ (Fin m)) :
    twoIndexHermite m k 0 x t =
      cliffordComplexVecEval m (hermiteRadial (m + 2 * 0) k) (cliffordVecCL m x - Complex.I • cliffordVecCL m t) :=
  twoIndexHermite_zero_right_eq hm k x t

/-- **[BDeSDeSS08, §6]**, p. 12: at a real vector `p(z)` is the real evaluation, so `H_k(z^c)` extends `H_k(x)`. -/
theorem section_6_real {m : ℕ} (p : Polynomial ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordComplexVecEval m p (cliffordVecCL m x) =
      cliffordC m (Polynomial.aeval (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x)) p) :=
  cliffordComplexVecEval_cliffordVecCL p x

/-! ## §4: properties (pp. 9–11) -/

/-- **[BDeSDeSS08, Proposition 1]**, p. 9: `H_{k+1,ℓ} = (x − it − ∂_x)[H_{k,ℓ}]`. -/
theorem proposition_1_left {m : ℕ} (k ℓ : ℕ) (x t : EuclideanSpace ℝ (Fin m)) :
    twoIndexHermite m (k + 1) ℓ x t =
      cliffordCoordMul (cliffordVecCL m x - Complex.I • cliffordVecCL m t) (twoIndexHermite m k ℓ x t) -
        diracC m (fun y => twoIndexHermite m k ℓ y t) x :=
  twoIndexHermite_succ k ℓ x t

/-- **[BDeSDeSS08, Proposition 1]**, p. 9: `H_{k,ℓ+1} = [H_{k,ℓ}](−ix − ∂_t)`, both acting from the right. -/
theorem proposition_1_right {m : ℕ} (k ℓ : ℕ) (x t : EuclideanSpace ℝ (Fin m)) :
    twoIndexHermite m k (ℓ + 1) x t =
      cliffordCoordMul (twoIndexHermite m k ℓ x t) ((-Complex.I) • cliffordVecCL m x) -
        rightDiracC m (fun t' => twoIndexHermite m k ℓ x t') t :=
  twoIndexHermite_succ_right k ℓ x t

/-- **[BDeSDeSS08, Remark 2]**, p. 9: `H_{k,ℓ}` is a polynomial of degree `k + ℓ` in `x`, with leading term
`(−i)^ℓ x^{k+ℓ}`. -/
theorem remark_2_x {m : ℕ} (k ℓ : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    (fun x => twoIndexHermite m k ℓ x t) ∈ clifPolyFun m (k + ℓ) ∧
      (fun x => twoIndexHermite m k ℓ x t -
        (-Complex.I) ^ ℓ • cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) ^ (k + ℓ))) ∈
        clifPolyFun m (k + ℓ - 1) :=
  ⟨twoIndexHermite_mem_clifPolyFun k ℓ t, twoIndexHermite_sub_lead_mem_clifPolyFun k ℓ t⟩

/-- **[BDeSDeSS08, Remark 2]**, p. 9: `H_{k,ℓ}` is a polynomial of degree `k` in `t`, with leading term
`(−i)^{k+ℓ} t^k x^ℓ`. -/
theorem remark_2_t {m : ℕ} (k ℓ : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    (fun t => twoIndexHermite m k ℓ x t) ∈ clifPolyFun m k ∧
      (fun t => twoIndexHermite m k ℓ x t - (-Complex.I) ^ (k + ℓ) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp t) ^ k *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) ^ ℓ)) ∈ clifPolyFun m (k - 1) :=
  ⟨twoIndexHermite_mem_clifPolyFun_snd k ℓ x, twoIndexHermite_sub_lead_mem_clifPolyFun_snd k ℓ x⟩

/-- **[BDeSDeSS08, Theorem 1]**, p. 9: for `k' > k + ℓ`, `∫ H_{k,ℓ}† H_{k',ℓ} e^{i⟨x,t⟩ − |x|²/2} dV(x) = 0`. -/
theorem theorem_1 {m : ℕ} {k k' ℓ : ℕ} (h : k + ℓ < k') (t : EuclideanSpace ℝ (Fin m)) :
    ∫ x, gaborWeight x t • cliffordCoordMul (cliffordDagger m (twoIndexHermite m k ℓ x t))
      (twoIndexHermite m k' ℓ x t) = 0 :=
  integral_twoIndexHermite_orthogonal h t

/-! ## §5: the Clifford–Morlet wavelets (pp. 11–12) -/

/-- **[BDeSDeSS08, §5]**, p. 11: `ψ_{k,ℓ}(x, t) = e^{i⟨x,t⟩ − |x|²/2} H_{k,ℓ}(x, t)`. -/
theorem section_5_wavelet {m : ℕ} (k ℓ : ℕ) (t x : EuclideanSpace ℝ (Fin m)) :
    cliffordMorletSchwartz m k ℓ t x = gaborWeight x t • twoIndexHermite m k ℓ x t :=
  cliffordMorletSchwartz_apply k ℓ t x

/-- **[BDeSDeSS08, §5]**, p. 11: `ψ_{k,ℓ} ∈ L¹ ∩ L²`. -/
theorem section_5_integrable {m : ℕ} (k ℓ : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    Integrable (cliffordMorletSchwartz m k ℓ t) ∧ MemLp (cliffordMorletSchwartz m k ℓ t) 2 :=
  integrable_memLp_cliffordMorletSchwartz k ℓ t

/-- **[BDeSDeSS08, §5]**, p. 11: zero momentum, `k > 0`. -/
theorem section_5_zero_momentum {m : ℕ} {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    ∫ x, cliffordMorletSchwartz m k ℓ t x = 0 :=
  integral_cliffordMorletSchwartz hk ℓ t

/-- **[BDeSDeSS08, §5]**, p. 11: the vanishing moments `∫ xʲ ψ_{k,ℓ}(x, t) dV(x) = 0`, `j < k`. -/
theorem section_5_moments {m : ℕ} {j k : ℕ} (hjk : j < k) (ℓ : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    ∫ x, cliffordCoordMul (cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) ^ j))
      (cliffordMorletSchwartz m k ℓ t x) = 0 :=
  integral_vecPow_mul_cliffordMorletSchwartz hjk ℓ t

/-- **[BDeSDeSS08, §5]**, p. 11: the Clifford–Morlet wavelets are not `Spin(m)`-invariant, `t ≠ 0`, `m ≥ 2`. -/
theorem section_5_not_spin {m : ℕ} (hm : 2 ≤ m) (k ℓ : ℕ) {t : EuclideanSpace ℝ (Fin m)} (ht : t ≠ 0) :
    ∃ s : spinGroup (euclideanQuadraticForm m),
      cliffordSpinRotate s (cliffordMorletSchwartz m k ℓ t) ≠ cliffordMorletSchwartz m k ℓ t :=
  exists_cliffordSpinRotate_cliffordMorletSchwartz_ne hm k ℓ ht

/-- **[BDeSDeSS08, Lemma 3]**, p. 12: `𝓕[ψ_{k,ℓ}](ξ) = (−i)^k (−1)^ℓ ξ^k H_ℓ(ξ − t) e^{−|ξ−t|²/2}`, `m ≥ 1`. -/
theorem lemma_3 {m : ℕ} (hm : 0 < m) (k ℓ : ℕ) (t ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ (cliffordMorletSchwartz m k ℓ t) ξ =
      ((-Complex.I) ^ k * (-1) ^ ℓ * (Real.exp (-‖ξ - t‖ ^ 2 / 2) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp ξ) ^ k *
          cliffordHermiteRadial m 0 ℓ (WithLp.ofLp (ξ - t))) :=
  unitaryFourier_cliffordMorletSchwartz hm k ℓ t ξ

/-- **[BDeSDeSS08, §5]**, p. 12: `𝓕[ψ_{k,ℓ}] 𝓕[ψ_{k,ℓ}]†` is scalar valued. -/
theorem section_5_scalar {m : ℕ} (hm : 0 < m) (k ℓ : ℕ) (t ξ : EuclideanSpace ℝ (Fin m)) :
    ∃ r : ℝ, cliffordCoordMul (cliffordHat (cliffordMorletSchwartz m k ℓ t) ξ)
      (cliffordDagger m (cliffordHat (cliffordMorletSchwartz m k ℓ t) ξ)) = (r : ℂ) • cliffordC m 1 :=
  exists_cliffordHat_mul_dagger_cliffordMorletSchwartz hm k ℓ t ξ

/-- **[BDeSDeSS08, §5]**, p. 12: the admissibility constant `C_{k,ℓ,t}` is finite and positive, `k > 0`, `m ≥ 2`. -/
theorem section_5_constant {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    CliffordSpinAdmissible (cliffordMorletSchwartz m k ℓ t) ∧
      0 < cliffordSpinAdmissibility m (cliffordMorletSchwartz m k ℓ t) :=
  ⟨cliffordSpinAdmissible_cliffordMorletSchwartz (by omega) hk ℓ t,
    cliffordSpinAdmissibility_cliffordMorletSchwartz_pos hm hk ℓ t⟩

/-- **[BDeSDeSS08, §5]**, p. 12: the Clifford–Morlet CWT is an isometry, `[T f, T g] = ⟨f, g⟩` for Schwartz
signals, `k > 0`, `m ≥ 2`. -/
theorem section_5_parseval {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (t : EuclideanSpace ℝ (Fin m))
    (f g : CliffordSchwartz m) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m (cliffordMorletSchwartz m k ℓ t))
        (cliffordSpinWaveletTransform (cliffordMorletSchwartz m k ℓ t) f)
        (cliffordSpinWaveletTransform (cliffordMorletSchwartz m k ℓ t) g) =
      ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_cliffordMorletSchwartz hm hk ℓ t f g

/-! ## §7: `t = 0`, the lifted Clifford–Hermite polynomials and wavelets (pp. 13–15) -/

/-- **[BDeSDeSS08, §7.1]**, p. 13: the Rodrigues formula `H*_{s,ℓ} = (−1)^s e^{|x|²/2} ∂^s[xˡ e^{−|x|²/2}]`. -/
theorem section_7_1_rodrigues {m : ℕ} (ℓ s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m 0 ℓ s x = ((-1 : ℝ) ^ s * Real.exp (euclideanNormSq x / 2)) •
      smoothDirac^[s] (fun y => Real.exp (-euclideanNormSq y / 2) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) y ^ ℓ) x :=
  liftedCliffordHermite_eq_rodrigues ℓ s x

/-- **[BDeSDeSS08, Remark 4]**, p. 13: `H_{k,ℓ}(x, 0) = (−i)^ℓ H*_{k,ℓ}(x)`. -/
theorem remark_4 {m : ℕ} (k ℓ : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    twoIndexHermite m k ℓ x 0 = (-Complex.I) ^ ℓ • cliffordC m (liftedCliffordHermite m 0 ℓ k (WithLp.ofLp x)) :=
  twoIndexHermite_zero_snd k ℓ x

/-- **[BDeSDeSS08, Remark 4]**, p. 13: `H*_{k,0} = H_k`. -/
theorem remark_4_zero {m : ℕ} (s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m 0 0 s x = cliffordHermiteRadial m 0 s x :=
  liftedCliffordHermite_zero_zero s x

/-- **[BDeSDeSS08, §7.2]**, p. 15: `ψ*_{s,ℓ}(x) = e^{−|x|²/2} H*_{s,ℓ}(x)`. -/
theorem section_7_2_wavelet {m : ℕ} (ℓ s : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s x =
      cliffordC m (Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) •
        liftedCliffordHermite m 0 ℓ s (WithLp.ofLp x)) :=
  liftedHermiteWaveletSchwartz_one_apply ℓ s x

/-- **[BDeSDeSS08, §7.2]**, p. 15: `ψ*_{s,ℓ}` is scalar valued (`s + ℓ` even) or vector valued (`s + ℓ` odd). -/
theorem section_7_2_parity {m : ℕ} (ℓ s : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ∃ c : ℝ, liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s x =
      cliffordC m (c • CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) ^ ((s + ℓ) % 2)) :=
  exists_liftedHermiteWaveletSchwartz_one_eq ℓ s x

/-- **[BDeSDeSS08, §7.2]**, p. 15: the lifted Clifford–Hermite wavelets are `Spin(m)`-invariant. -/
theorem section_7_2_spin {m : ℕ} (ℓ s : ℕ) (σ : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinRotate σ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) =
      liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s :=
  cliffordSpinRotate_liftedHermiteWaveletSchwartz_one ℓ s σ

/-- **[BDeSDeSS08, §7.2]**, p. 15: `𝓕[ψ*_{s,ℓ}](ξ) = (−i)^{s+ℓ} ξ^s H_ℓ(ξ) e^{−|ξ|²/2}`, `m ≥ 1`. -/
theorem section_7_2_fourier {m : ℕ} (hm : 0 < m) (ℓ s : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) ξ =
      ((-Complex.I) ^ (s + ℓ) * (Real.exp (-euclideanNormSq (WithLp.ofLp ξ) / 2) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp ξ) ^ s *
          cliffordHermiteRadial m 0 ℓ (WithLp.ofLp ξ)) :=
  unitaryFourier_liftedHermiteWaveletSchwartz_one hm ℓ s ξ

/-- **[BDeSDeSS08, §7.2]**, p. 15: `𝓕[ψ*_{s,ℓ}] 𝓕[ψ*_{s,ℓ}]†` is radial. -/
theorem section_7_2_radial {m : ℕ} (hm : 0 < m) (ℓ s : ℕ) :
    ∃ g : ℝ → ℝ, ∀ ξ : EuclideanSpace ℝ (Fin m),
      cliffordCoordMul (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) ξ)
        (cliffordDagger m
          (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) ξ)) =
        (g ‖ξ‖ : ℂ) • cliffordC m 1 :=
  exists_unitaryFourier_mul_dagger_liftedHermiteWaveletSchwartz_one hm ℓ s

/-- **[BDeSDeSS08, §7.2]**, p. 15: `C*_{s,ℓ} = (2π)^m/A_m ∫ 𝓕[ψ*] 𝓕[ψ*]†/|ξ|ᵐ dV(ξ)`, finite and positive for
`s > 0`, `m ≥ 1`. -/
theorem section_7_2_constant {m : ℕ} (hm : 0 < m) {ℓ s : ℕ} (hs : 0 < s) :
    (liftedHermiteAdmissibility m ℓ s : ℂ) • cliffordC m 1 = ((2 * Real.pi) ^ m / sphereArea m : ℝ) •
      ∫ u : EuclideanSpace ℝ (Fin m), (‖u‖ ^ m)⁻¹ • cliffordCoordMul
        (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) u)
        (cliffordDagger m
          (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) u)) ∧
      0 < liftedHermiteAdmissibility m ℓ s :=
  ⟨liftedHermiteAdmissibility_eq_integral hm ℓ s, liftedHermiteAdmissibility_pos hm hs⟩

/-- **[BDeSDeSS08, §7.2]**, p. 15: the lifted Clifford–Hermite CWT
`F_{s,ℓ}(a, b) = a^{−m/2} ∫ ψ*_{s,ℓ}((x − b)/a)† f(x) dV(x)` is an isometry, `[F, G] = ⟨f, g⟩` for Schwartz
signals, `s > 0`, `m ≥ 2`. -/
theorem section_7_2_parseval {m : ℕ} (hm : 2 ≤ m) {ℓ s : ℕ} (hs : 0 < s) (f g : CliffordSchwartz m) :
    cliffordWaveletBracket (liftedHermiteAdmissibility m ℓ s) (liftedHermiteCWT m ℓ s f)
      (liftedHermiteCWT m ℓ s g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordWaveletBracket_liftedHermiteCWT hm hs f g

/-! ## §8: the generalized lifted Clifford–Hermite polynomials and wavelets (pp. 16–19) -/

/-- **[BDeSDeSS08, §8.1]**, p. 16: the CK extension `G*` of `xˡ e^{−|x|²/2} P_k` and its series
`G* = e^{−|x|²/2} ∑ x₀ˢ/s! H*_{s,ℓ,k} P_k`, `m ≥ 1`. -/
theorem section_8_1_ck_extension {m : ℕ} (hm : m ≠ 0) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (ℓ : ℕ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint m)) U ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = Real.exp (-euclideanNormSq x / 2) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ ℓ * cliffordPolynomialRealize m P x)) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun s : ℕ => (t ^ s / s.factorial) • euclideanCliffordCoordinateEquiv m
              (Real.exp (-euclideanNormSq x / 2) • (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m P x)))
            (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  exists_lifted_ckExtension hm hP hPm ℓ

/-- **[BDeSDeSS08, (6)]**, p. 16: `H*_{s,ℓ,k} P_k = (−1)^s e^{|x|²/2} ∂^s[xˡ e^{−|x|²/2} P_k]`. -/
theorem formula_6 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m P x =
      ((-1 : ℝ) ^ s * Real.exp (euclideanNormSq x / 2)) •
        smoothDirac^[s] (fun y => Real.exp (-euclideanNormSq y / 2) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) y ^ ℓ * cliffordPolynomialRealize m P y)) x :=
  liftedCliffordHermite_mul_eq_rodrigues hP hPm ℓ s x

/-- **[BDeSDeSS08, (7)]**, p. 16: `H*_{s+1,ℓ,k} P_k = (x − ∂)[H*_{s,ℓ,k} P_k]`. -/
theorem formula_7 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ (s + 1) x * cliffordPolynomialRealize m P x =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x * (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m P x) -
        smoothDirac (fun y => liftedCliffordHermite m k ℓ s y * cliffordPolynomialRealize m P y) x :=
  liftedCliffordHermite_succ_mul hP hPm ℓ s x

/-- **[BDeSDeSS08, §§7.1, 8.1]**, pp. 13, 16: `H*_{0,ℓ,k} = xˡ`, `H*_{1,ℓ,k} = x^{ℓ+1} + C_{ℓ,k} x^{ℓ−1}`. -/
theorem section_8_1_first {m : ℕ} (k ℓ : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ 0 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ ℓ ∧
      liftedCliffordHermite m k ℓ 1 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (ℓ + 1) +
        vectorDiracConstant ((m : ℝ) + 2 * k) ℓ • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (ℓ - 1) :=
  liftedCliffordHermite_zero_one k ℓ x

/-- **[BDeSDeSS08, §§7.1, 8.1]**, pp. 13, 16: `H*_{2,ℓ,k} = x^{ℓ+2} + (C_ℓ + C_{ℓ+1}) xˡ + C_ℓC_{ℓ−1} x^{ℓ−2}`. -/
theorem section_8_1_second {m : ℕ} (k ℓ : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ 2 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (ℓ + 2) +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ + vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ + 1)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ ℓ +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ * vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ - 1)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (ℓ - 2) :=
  liftedCliffordHermite_two k ℓ x

/-- **[BDeSDeSS08, §§7.1, 8.1]**, pp. 13, 16: `H*_{3,ℓ,k}`. -/
theorem section_8_1_third {m : ℕ} (k ℓ : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ 3 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (ℓ + 3) +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ + vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ + 1) +
        vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ + 2)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (ℓ + 1) +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ * (vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ - 1) +
        vectorDiracConstant ((m : ℝ) + 2 * k) ℓ + vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ + 1))) •
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (ℓ - 1) +
      (vectorDiracConstant ((m : ℝ) + 2 * k) ℓ * vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ - 1) *
        vectorDiracConstant ((m : ℝ) + 2 * k) (ℓ - 2)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (ℓ - 3) :=
  liftedCliffordHermite_three k ℓ x

/-- **[BDeSDeSS08, §§7.1, 8.1]**, pp. 13, 16: `H*_{s,ℓ,k}` has degree `s + ℓ` with leading coefficient `1`. -/
theorem section_8_1_degree (μ : ℝ) (ℓ s : ℕ) :
    (liftedHermiteVector μ ℓ s).natDegree = s + ℓ ∧ (liftedHermiteVector μ ℓ s).coeff (s + ℓ) = 1 :=
  ⟨natDegree_liftedHermiteVector μ ℓ s, coeff_liftedHermiteVector_self μ ℓ s⟩

/-- **[BDeSDeSS08, §7.1]**, p. 13: the lowest coefficient (degree `ℓ − s`) is `C_ℓ C_{ℓ−1} ⋯ C_{ℓ−(s−1)}`. -/
theorem section_7_1_lowest (μ : ℝ) {ℓ s : ℕ} (h : s ≤ ℓ) :
    (liftedHermiteVector μ ℓ s).coeff (ℓ - s) = ∏ i ∈ Finset.range s, vectorDiracConstant μ (ℓ - i) :=
  coeff_liftedHermiteVector_sub μ h

/-- **[BDeSDeSS08, §§7.1, 8.1]**, pp. 13, 16: only powers of the parity of `s + ℓ` occur. -/
theorem section_8_1_parity (μ : ℝ) (ℓ : ℕ) {s j : ℕ} (h : Odd (j + s + ℓ)) :
    (liftedHermiteVector μ ℓ s).coeff j = 0 :=
  coeff_liftedHermiteVector_parity μ ℓ h

/-- **[BDeSDeSS08, §§7.1, 8.1]**, pp. 13, 16: `H*_{s,ℓ,k}` is scalar (`s + ℓ` even) or vector valued. -/
theorem section_8_1_scalar_vector {m : ℕ} (k ℓ s : ℕ) (x : EuclideanPoint m) :
    ∃ c : ℝ, liftedCliffordHermite m k ℓ s x = c • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ ((s + ℓ) % 2) :=
  exists_liftedCliffordHermite_eq_smul k ℓ s x

/-- **[BDeSDeSS08, Proposition 2 A]**, p. 17: for `s`, `ℓ` of the same parity `H*_{s+1,ℓ,k} = (x − ∂)[H*_{s,ℓ,k}]`. -/
theorem proposition_2_A {m : ℕ} (k ℓ : ℕ) {s : ℕ} (hs : Even (s + ℓ)) (x : EuclideanPoint m) :
    liftedCliffordHermite m k ℓ (s + 1) x = CliffordAlgebra.ι (euclideanQuadraticForm m) x *
      liftedCliffordHermite m k ℓ s x - smoothDirac (liftedCliffordHermite m k ℓ s) x :=
  liftedCliffordHermite_succ_of_even k ℓ hs x

/-- **[BDeSDeSS08, Proposition 2 B]**, p. 17: for `s`, `ℓ` of different parity
`H*_{s+1,ℓ,k} = (x − ∂)[H*_{s,ℓ,k}] − 2k x/|x|² H*_{s,ℓ,k}`, `x ≠ 0`. -/
theorem proposition_2_B {m : ℕ} (k ℓ : ℕ) {s : ℕ} (hs : Odd (s + ℓ)) {x : EuclideanPoint m}
    (hx : euclideanNormSq x ≠ 0) :
    liftedCliffordHermite m k ℓ (s + 1) x = CliffordAlgebra.ι (euclideanQuadraticForm m) x *
      liftedCliffordHermite m k ℓ s x - smoothDirac (liftedCliffordHermite m k ℓ s) x -
        (2 * (k : ℝ)) • (((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
          liftedCliffordHermite m k ℓ s x) :=
  liftedCliffordHermite_succ_of_odd k ℓ hs hx

/-- **[BDeSDeSS08, §8.1]**, p. 16: with `m` changed to `m + 2k`, the lifted polynomials are the generalized ones,
`H*_{s,0,k} P_k = H_{s,k} P_k`. -/
theorem section_8_1_generalized {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) (x : EuclideanPoint m) :
    liftedCliffordHermite m k 0 s x * cliffordPolynomialRealize m P x =
      cliffordHermiteRadial m k s x * cliffordPolynomialRealize m P x :=
  liftedCliffordHermite_zero_left hP hPm s x

/-- **[BDeSDeSS08, Theorem 2]**, p. 14: `∫ (H*_{s,ℓ})† H*_{s',ℓ} e^{−|x|²/2} dV = 0` when `s`, `s'` have different
parity or `s' > s + ℓ`. -/
theorem theorem_2 {m : ℕ} {ℓ s s' : ℕ} (h : Odd (s + s') ∨ s + ℓ < s') :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m 0 ℓ s x) * liftedCliffordHermite m 0 ℓ s' x)) = 0 :=
  cliffordIntegral_liftedCliffordHermite_eq_zero h

/-- **[BDeSDeSS08, §7.1]**, p. 14, corrected (see `section_7_1_example_printed`):
`∫ (H*_{0,2t})† H*_{2,2t} e^{−|x|²/2} dV = −2t(2t + m − 2) ∫ |x|^{4t−2} e^{−|x|²/2} dV`, `t ≥ 1`. -/
theorem section_7_1_example {m : ℕ} {t : ℕ} (ht : 0 < t) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m 0 (2 * t) 0 x) * liftedCliffordHermite m 0 (2 * t) 2 x)) =
      (-(2 * t * (2 * t + m - 2) : ℝ) *
        ∫ x : EuclideanPoint m, euclideanNormSq x ^ (2 * t - 1) * Real.exp (-euclideanNormSq x / 2)) •
          (1 : EuclideanCliffordAlgebra m) :=
  cliffordIntegral_liftedCliffordHermite_zero_two ht

/-- **[BDeSDeSS08, Theorem 3]**, p. 17: `∫ (H*_{s,ℓ,k}P_k)† H*_{s',ℓ,k'}P_{k'} e^{−|x|²/2} dV = 0` when (i) `k ≠ k'`
or (iii) `s' > s + ℓ` or `s > s' + ℓ`. -/
theorem theorem_3_i_iii {m k k' : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k') (hQm : PolynomialMonogenic Q) {ℓ s s' : ℕ}
    (h : k ≠ k' ∨ s + ℓ < s' ∨ s' + ℓ < s) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m P x) *
        (liftedCliffordHermite m k' ℓ s' x * cliffordPolynomialRealize m Q x))) = 0 :=
  cliffordIntegral_lifted_eq_zero hP hPm hQ hQm h

/-- **[BDeSDeSS08, Theorem 3 (ii)]**, p. 17: the integral vanishes for `s`, `s'` of different parity. -/
theorem theorem_3_ii {m k k' : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k') (hQm : PolynomialMonogenic Q) {ℓ s s' : ℕ} (h : Odd (s + s')) :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m k ℓ s x * cliffordPolynomialRealize m P x) *
        (liftedCliffordHermite m k' ℓ s' x * cliffordPolynomialRealize m Q x))) = 0 :=
  cliffordIntegral_lifted_eq_zero_of_odd hP hPm hQ hQm h

/-- **[BDeSDeSS08, §8.2]**, p. 19: `ψ*_{s,ℓ,k}(x) = e^{−|x|²/2} H*_{s,ℓ,k}(x) P_k(x)`. -/
theorem section_8_2_wavelet {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ s : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    liftedHermiteWaveletSchwartz m P k ℓ s x =
      cliffordC m (Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) •
        (liftedCliffordHermite m k ℓ s (WithLp.ofLp x) * cliffordPolynomialRealize m P (WithLp.ofLp x))) :=
  liftedHermiteWaveletSchwartz_apply hP hPm ℓ s x

/-- **[BDeSDeSS08, §§7.2, 8.2]**, pp. 15, 19: `ψ*_{s,ℓ,k} ∈ L¹ ∩ L²`. -/
theorem section_8_2_integrable {m : ℕ} (P : CliffordPolynomial m) (k ℓ s : ℕ) :
    Integrable (liftedHermiteWaveletSchwartz m P k ℓ s) ∧ MemLp (liftedHermiteWaveletSchwartz m P k ℓ s) 2 :=
  integrable_memLp_liftedHermiteWaveletSchwartz P k ℓ s

/-- **[BDeSDeSS08, §§7.2, 8.2]**, pp. 15, 19: zero momentum for `(s, k) ≠ (0, 0)`, `m ≥ 1`. -/
theorem section_8_2_zero_momentum {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 0 < m) {ℓ s : ℕ} (h : s ≠ 0 ∨ k ≠ 0) :
    ∫ x, liftedHermiteWaveletSchwartz m P k ℓ s x = 0 :=
  integral_liftedHermiteWaveletSchwartz hP hPm hm h

/-- **[BDeSDeSS08, §§7.2, 8.2]**, pp. 15, 19: the vanishing moments up to order `s − 1`. -/
theorem section_8_2_moments {m : ℕ} {j s : ℕ} (hjs : j < s) (P : CliffordPolynomial m) (k ℓ : ℕ) :
    ∫ x, cliffordCoordMul (cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) ^ j))
      (liftedHermiteWaveletSchwartz m P k ℓ s x) = 0 :=
  integral_vecPow_mul_liftedHermiteWaveletSchwartz hjs P k ℓ

/-- **[BDeSDeSS08, Lemma 5]**, p. 19: `𝓕[ψ*_{s,ℓ,k}](ξ) = (−i)^{s+k+ℓ} ξ^s H_{ℓ,k}(ξ) P_k(ξ) e^{−|ξ|²/2}`, `m ≥ 1`. -/
theorem lemma_5 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 0 < m) (ℓ s : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ (liftedHermiteWaveletSchwartz m P k ℓ s) ξ =
      ((-Complex.I) ^ (s + k + ℓ) * (Real.exp (-euclideanNormSq (WithLp.ofLp ξ) / 2) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp ξ) ^ s *
          (cliffordHermiteRadial m k ℓ (WithLp.ofLp ξ) * cliffordPolynomialRealize m P (WithLp.ofLp ξ))) :=
  unitaryFourier_liftedHermiteWaveletSchwartz hP hPm hm ℓ s ξ

/-- **[BDeSDeSS08, §8.2]**, p. 19: for `P_k P_k†` scalar the mother wavelet conditions hold: `ψ̂* ψ̂*†` is scalar,
`ψ*` is admissible and, for `P_k ≠ 0`, its constant is positive; `(s, k) ≠ (0, 0)`, `m ≥ 1`. -/
theorem section_8_2_conditions {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 0 < m)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (hP0 : ∃ x, cliffordPolynomialRealize m P x ≠ 0) {ℓ s : ℕ} (h : s ≠ 0 ∨ k ≠ 0) :
    (∀ ξ, ∃ r : ℝ, cliffordCoordMul (cliffordHat (liftedHermiteWaveletSchwartz m P k ℓ s) ξ)
      (cliffordDagger m (cliffordHat (liftedHermiteWaveletSchwartz m P k ℓ s) ξ)) = (r : ℂ) • cliffordC m 1) ∧
      CliffordSpinAdmissible (liftedHermiteWaveletSchwartz m P k ℓ s) ∧
      0 < cliffordSpinAdmissibility m (liftedHermiteWaveletSchwartz m P k ℓ s) :=
  ⟨exists_cliffordHat_mul_dagger_liftedHermiteWaveletSchwartz hP hPm hm hPP ℓ s,
    cliffordSpinAdmissible_liftedHermiteWaveletSchwartz hP hPm hm hPP h,
    cliffordSpinAdmissibility_liftedHermiteWaveletSchwartz_pos hP hPm hm hPP hP0 h⟩

/-- **[BDeSDeSS08, §8.2]**, p. 19: the generalized lifted Clifford–Hermite CWT with rotations is an isometry,
`[T f, T g] = ⟨f, g⟩` for Schwartz signals, `P_k P_k†` scalar, `P_k ≠ 0`, `(s, k) ≠ (0, 0)`, `m ≥ 2`. -/
theorem section_8_2_parseval {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 2 ≤ m)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (hP0 : ∃ x, cliffordPolynomialRealize m P x ≠ 0) {ℓ s : ℕ} (h : s ≠ 0 ∨ k ≠ 0) (f g : CliffordSchwartz m) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m (liftedHermiteWaveletSchwartz m P k ℓ s))
        (cliffordSpinWaveletTransform (liftedHermiteWaveletSchwartz m P k ℓ s) f)
        (cliffordSpinWaveletTransform (liftedHermiteWaveletSchwartz m P k ℓ s) g) =
      ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_liftedHermiteWaveletSchwartz hP hPm hm hPP hP0 h f g

/-! ## Errata -/

/-- **[BDeSDeSS08, §1]**, p. 3, the Parseval formula on the line as printed, with `C_ψ = 2π ∫ |𝓕ψ|²/|ξ| dξ`, is
false: for the first Hermite wavelet the integral over `a > 0` is `(C_ψ/2) ⟨f, g⟩`. -/
theorem section_1_parseval_printed :
    ¬ ∀ f g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1),
      cliffordWaveletBracket (waveletAdmissibilityConst fun x => (hermiteWavelet 1 x : ℂ))
        (cliffordWaveletTransform (hermiteWaveletLine 1) f) (cliffordWaveletTransform (hermiteWaveletLine 1) g) =
        ∫ x, cliffordPairingC 1 (f x) (g x) :=
  not_forall_cliffordWaveletBracket_hermiteWaveletLine_printed le_rfl

/-- **[BDeSDeSS08, §7.1]**, p. 14, the example as printed,
`∫ (H*_{0,2t})† H*_{2,2t} e^{−|x|²/2} dV = −2t(2t − 2 + m)`, is false for every `m ≥ 1` (at `t = 1` the integral is
`−2m · m(2π)^{m/2}`; `section_7_1_example` keeps the factor `∫ |x|^{4t−2} e^{−|x|²/2} dV`). -/
theorem section_7_1_example_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ t : ℕ, 0 < t → cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (liftedCliffordHermite m 0 (2 * t) 0 x) * liftedCliffordHermite m 0 (2 * t) 2 x)) =
        (-(2 * t * (2 * t - 2 + m) : ℝ)) • (1 : EuclideanCliffordAlgebra m) :=
  not_forall_cliffordIntegral_liftedCliffordHermite_zero_two_printed hm

end CliffordAnalysis.BDeSDeSS08

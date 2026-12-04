/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.BiaxialCliffordHermiteWavelet
public import CliffordAnalysis.Spherical.Spin.PinSurjective
public import CliffordAnalysis.Transform.HermiteWaveletLine

/-!
# [BDeSS03c]: The bi-axial Clifford–Hermite continuous wavelet transform

F. Brackx, N. De Schepper and F. Sommen, "The bi-axial Clifford–Hermite continuous wavelet transform,"
*Journal of Natural Geometry* 24 (2003), no. 1–2, 81–100 (Zbl 1044.65096).  Read in full in the authors' preprint (the
corpus's TeX source and its 17-page PDF), whose page numbers the docstrings give; the journal's pages were not seen.
§1, pp. 1–3: the one-dimensional CWT.  §2, pp. 4–6: Clifford analysis.  §3.1, pp. 6–8: the bi-axial Clifford–Hermite
polynomials.  §3.2, pp. 8–9: the bi-axial Clifford–Hermite wavelets.  §3.3, pp. 9–11: the bi-axial Clifford–Hermite
CWT.  §4.1, pp. 12–13: the generalized bi-axial polynomials, display (1).  §4.2, pp. 13–14: the generalized
wavelets.  §4.3, pp. 14–16: the generalized CWT.  §5, pp. 16–17: conclusion.

The setting.  `ℝ^{p+q} = ℝᵖ × ℝ^q` with the blocks `firstBlock p q`, `secondBlock p q`; the vector variables
`x = ∑ⱼ xⱼeⱼ`, `y = ∑ⱼ yⱼe_{p+j}` are `blockVar (firstBlock p q) z`, `blockVar (secondBlock p q) z`, `|x|²` is
`blockNormSq (firstBlock p q) z`; the weight `e^{−a|x|²/2} e^{−b|y|²/2}` is the diagonal Gaussian
`diagGaussian (biaxialWeights p q a b)`.  `P_k(x) P_l(y)` is `polyEmbed (Fin.castAddEmb q) P * polyEmbed (Fin.natAddEmb p) Q`
for `P ∈ M(p; k)`, `Q ∈ M(q; l)`, and more generally any `M` separately monogenic of degree `(k, l)`
(`separatelyMonogenicSubmodule`); `H_{j,p+q,a,b,k,l}` is `biaxialHermite p q a b k l j` (`k = l = 0` for `H_{j,p+q,a,b}`),
the one-block `H_{s,p,a,k}` on `ℝᵖ` is `scaledCliffordHermite p a k s`, both through the real polynomials
`scaledHermiteVector`.  The wavelets `ψ_{n,a,b,k,l}` are `biaxialWaveletSchwartz p q a b k l M n` in `𝓢(ℝ^{p+q}; ℂ_{p+q})`
(`M = 1`, `k = l = 0` for `ψ_{n,a,b}`); the paper's `Ψ(z) := ψ(x, y)` is the same function.  The family, the transform,
the inner product `[F, G]` and the constant are those of [BS01]: `cliffordSpinWaveletFamily`,
`cliffordSpinWaveletTransform`, `cliffordSpinWaveletBracket`, `cliffordSpinAdmissibility`; `𝓕f(u) = ∫ e^{−i⟨x,u⟩} f(x)` is
`cliffordHat`.

Where the formal statement departs from the paper:

* `H_{j,p+q,a,b,k,l}` is defined by the decomposition formulae, which the paper derives; the defining property, the
  CK extension `G* = e^{−a|x|²/2} e^{−b|y|²/2} ∑ tʲ/j! H_j P_k P_l`, is proved (`section_4_1_ck_extension`) with the
  recurrence and the Rodrigues formula; the one-block polynomials `H_{l,p,a}(x)` of the decomposition are read in
  `ℝ^{p+q}` at the block's vector variable (their image under `ℝ_{0,p} ⊂ ℝ_{0,p+q}`, `section_3_1_one_block_embed`);
* the CK extensions live on an `x₀`-normal neighbourhood of `ℝ^{p+q}` and their series hold near each `(0, z)`, in
  coordinates;
* "`H_k` is a polynomial of degree `k`" is read as "`A^k 1 − (a x + b y)^k` lies in the span of the `x^α y^β`,
  `α + β < k`", with `(a x + b y)^k ≠ 0` off the origin; for `H_{l,p,a}` as the exact degree of its real polynomial;
* the Fourier transform of the generalized wavelets (p. 14) is stated with `P_k(i∂_u) e^{−|u|²/(2a)}` and
  `P_l(i∂_v) e^{−|v|²/(2b)}` written out as `(−i)ᵏ a^{−k} P_k(u) e^{−|u|²/(2a)}` and `(−i)ˡ b^{−l} P_l(v) e^{−|v|²/(2b)}`,
  their values by Hobson's formula (as for [BDeSS03, §7]);
* the even-valuedness of `P_k`, `P_l` is not needed and not assumed; the mother wavelet conditions and the Parseval
  formulas take `P_k P̄_k`, `P_l P̄_l` real (the paper's condition), `P_k, P_l ≠ 0` for the positivity of `C`;
* the transforms, the Parseval formulas and the reconstruction are stated for Schwartz signals, the non-surjectivity
  as in [BS01]; `ds` is the Haar measure `spinHaar` of total mass `A_{p+q}`, the normalization in which
  `∫_{Spin} ∫₀^∞` becomes `∫_{S^{p+q−1}} ∫₀^∞` (the paper does not normalize `ds`); `p + q ≥ 2` where `Spin(p+q)` is
  integrated over, `p + q ≥ 1` for the Fourier transforms;
* `A_{p−1}` (undefined in the paper, quoted from [BDeSS03]) is read as in [BDeSS03]: the area of `S^{p−1}`; the formula
  for `S_k(∂ₓ) e^{−|x|²/2}` then needs `p ≥ 2` for `Γ((p − 1)/2)`.

Not stated: the remarks on time-frequency analysis and applications (pp. 1–3), the definitions of the STFT, of the
two-dimensional CWT with rotation angle (the case `p + q = 2` of §3.3) and of the even subalgebra, the Clifford group
and `Spin(m)` (mathlib's `spinGroup`); "good candidates for mother wavelets", the shape remarks of §5 ("elliptical
form", "more details can be recognized", the "linear case" `a ≪ 1 ≪ b`) and the poly-axial outlook, which make no
mathematical claim.

The section *Errata* states the printed forms that the library refutes (D25): the Parseval formula on the line with
`C_g` (p. 3; the integral over `a > 0` gives `C_g/2`); the constant of `S_k(∂ₓ) e^{−|x|²/2}` (p. 15,
`A_{p−1} Γ((p−1)/2)/(2π^{(p−1)/2})` for `1`, as in [BDeSS03, §5]); and the constant
`2^{p+q−4} π² (A_{p−1} A_{q−1} Γ((p−1)/2) Γ((q−1)/2))²` for `(2π)^{p+q}` it carries into `ψ̂ψ̂‾` (p. 15) and
`C_{n,a,b,k,l}` (p. 16), each refuted at `p = q = 3`.

This file is [BDeSS03c]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Polynomial
open scoped RealInnerProductSpace
open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS03c

/-! ## §1: the one-dimensional CWT (pp. 1–3) -/

/-- **[BDeSS03c, §1]**, p. 3: for `g` also in `L¹`, the admissibility condition implies `∫ g = 0`. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BDeSS03c, §1]**, p. 3: an admissible real `g ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BDeSS03c, §1]**, p. 3, corrected (see `section_1_parseval_printed`): the Parseval formula
`[F, G] = ⟨f, g⟩` with the admissibility constant `C` of the transform over `a > 0`. -/
theorem section_1_parseval {ψ : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0) (f g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)) :
    cliffordWaveletBracket C (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      ∫ x, cliffordPairingC 1 (f x) (g x) :=
  cliffordWaveletBracket_eq (m := 1) one_pos hψ hC f g

/-! ## §2: Clifford analysis (pp. 4–6) -/

/-- **[BDeSS03c, §2]**, p. 4: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeSS03c, §2]**, p. 4: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BDeSS03c, §2]**, p. 4: in `ℂ_m` the conjugation has `ī = −i`. -/
theorem section_2_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BDeSS03c, §2]**, p. 4: the inversion is the anti-involution with `eⱼ† = eⱼ`. -/
theorem section_2_inversion {m : ℕ} (j : Fin m) :
    CliffordAlgebra.reverse (euclideanCliffordGenerator j) = euclideanCliffordGenerator j :=
  CliffordAlgebra.reverse_ι _

/-- **[BDeSS03c, §2]**, p. 4: the vector variable `x = ∑ eⱼxⱼ`. -/
theorem section_2_vector {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      ∑ i, x i • CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) :=
  ι_eq_sum_smul_generator x

/-- **[BDeSS03c, §2]**, p. 4: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_2_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BDeSS03c, §2]**, p. 5: the Dirac operator splits the Laplacian, `Δ_m = −∂²`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSS03c, §2]**, p. 5: `Δ_{m+1} = (∂_{x₀} + ∂)(∂_{x₀} + ∂̄)`, on CK polynomials. -/
theorem section_2_laplace_ck {m : ℕ} (f : CKPolynomial m) : ckDirac (ckConjugateDirac f) = ckLaplacian f :=
  ckDirac_ckConjugateDirac f

/-- **[BDeSS03c, §2]**, p. 5: a real-analytic function on an open `Ω ⊆ ℝᵐ` has a CK extension, monogenic on an
`x₀`-normal neighbourhood of `Ω`. -/
theorem section_2_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm hΩ hf

/-- **[BDeSS03c, §2]**, p. 5: the CK extension is unique on an `x₀`-normal neighbourhood. -/
theorem section_2_ck_unique {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint m)} {U : Set (ℝ × EuclideanPoint m)}
    (hU : IsX0NormalNhd Ω U) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (h₁ : SmoothCKMonogenicOnNhd F₁ U) (h₂ : SmoothCKMonogenicOnNhd F₂ U) (h : ∀ x ∈ Ω, F₁ (0, x) = F₂ (0, x)) :
    Set.EqOn F₁ F₂ U :=
  hU.eqOn_of_smoothCKMonogenicOnNhd hm h₁ h₂ h

/-- **[BDeSS03c, §2]**, p. 5: the CK product of two (CK) polynomials is monogenic. -/
theorem section_2_ck_product_monogenic {m : ℕ} (F G : CKPolynomial m) : ckDirac (ckProduct F G) = 0 :=
  ckDirac_ckProduct F G

/-- **[BDeSS03c, §2]**, p. 5: `zⱼ ⊙ zₖ = CK(xⱼxₖ) = ½(zⱼzₖ + zₖzⱼ)`, `zⱼ = xⱼ − x₀eⱼ`. -/
theorem section_2_ck_product {m : ℕ} (j k : Fin m) :
    ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        ckFueterMonomial 1 (Finsupp.single j 1 + Finsupp.single k 1) ∧
      ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        (2 : ℝ)⁻¹ • (ckFueterVariable j * ckFueterVariable k + ckFueterVariable k * ckFueterVariable j) :=
  ckProduct_ckFueterVariable_eq_symmetrized j k

/-- **[BDeSS03c, §2]**, p. 6: `Spin(m)` covers `SO(m)`. -/
theorem section_2_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} :=
  range_spinOrthogonal

/-- **[BDeSS03c, §2]**, p. 6: the covering is two-fold. -/
theorem section_2_two_fold {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔ (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 :=
  spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one s

/-- **[BDeSS03c, §2]**, p. 6: the Fourier transform `𝓕f(u) = ∫ e^{−i⟨x,u⟩} f(x) dx`. -/
theorem section_2_fourier {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat f u = ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) • f x :=
  rfl

/-! ## §3.1: the bi-axial Clifford–Hermite polynomials (pp. 6–8) -/

section Section3

variable {p q : ℕ}

local notation "Eₚ" => EuclideanSpace ℝ (Fin (p + q))
local notation "ιₚ" => CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
local notation "X₁" => blockVar (firstBlock p q)
local notation "X₂" => blockVar (secondBlock p q)
local notation "𝔈ₚ" => euclideanCliffordCoordinateEquiv (p + q)

/-- **[BDeSS03c, §3.1]**, p. 6: `x + y` is the vector variable of `ℝ^{p+q}`. -/
theorem section_3_1_sum (z : EuclideanPoint (p + q)) : X₁ z + X₂ z = ιₚ z :=
  blockVar_add_blockVar firstBlock_disjoint_secondBlock firstBlock_union_secondBlock z

/-- **[BDeSS03c, §3.1]**, p. 6: the weight `e^{−a|x|²/2} e^{−b|y|²/2}` is the diagonal Gaussian of the weights. -/
theorem section_3_1_weight (a b : ℝ) (z : EuclideanPoint (p + q)) :
    diagGaussian (biaxialWeights p q a b) z =
      Real.exp (-(a * blockNormSq (firstBlock p q) z) / 2) * Real.exp (-(b * blockNormSq (secondBlock p q) z) / 2) :=
  diagGaussian_biaxialWeights a b z

/-- **[BDeSS03c, §3.1]**, p. 6: the CK extension `F*` of `e^{−a|x|²/2} e^{−b|y|²/2}` and its series
`F*(t, x, y) = e^{−a|x|²/2} e^{−b|y|²/2} ∑ tᵏ/k! H_{k,p+q,a,b}(x, y)`, `p + q ≥ 1`. -/
theorem section_3_1_ck_extension (hm : p + q ≠ 0) (a b : ℝ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint (p + q))) U ∧
      ∃ F : ℝ × EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q), SmoothCKMonogenicOnNhd F U ∧
        (∀ z, F (0, z) = diagGaussian (biaxialWeights p q a b) z • cliffordPolynomialRealize (p + q) 1 z) ∧
        ∀ z, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun j : ℕ => (t ^ j / j.factorial) • 𝔈ₚ (diagGaussian (biaxialWeights p q a b) z •
              (biaxialHermite p q a b 0 0 j z * cliffordPolynomialRealize (p + q) 1 z))) (𝔈ₚ (F (t, z))) :=
  exists_biaxial_ckExtension hm one_mem_separately

/-- **[BDeSS03c, §3.1]**, p. 6: `∂ₓ + ∂_y` is the Dirac operator of `ℝ^{p+q}`. -/
theorem section_3_1_dirac (F : CliffordPolynomial (p + q)) :
    polynomialDirac F = blockDirac (firstBlock p q) F + blockDirac (secondBlock p q) F :=
  polynomialDirac_eq_blockDirac_add firstBlock_disjoint_secondBlock firstBlock_union_secondBlock F

/-- **[BDeSS03c, §3.1]**, p. 6: the recurrence `H_{k+1} = (a x + b y) H_k − (∂ₓ + ∂_y) H_k`, on Clifford polynomials:
`H_k = A^k 1`. -/
theorem section_3_1_recurrence (a b : ℝ) (k : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b 0 0 k z =
      cliffordPolynomialRealize (p + q) ((biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ k) 1) z :=
  biaxialHermite_eq_realize a b k z

/-- **[BDeSS03c, §3.1]**, p. 6: the creation operator `A = a x + b y − (∂ₓ + ∂_y)`. -/
theorem section_3_1_creation (a b : ℝ) (F : CliffordPolynomial (p + q)) :
    biaxialCreation (firstBlock p q) (secondBlock p q) a b F =
      a • blockPosition (firstBlock p q) F + b • blockPosition (secondBlock p q) F - polynomialDirac F :=
  biaxialCreation_apply a b F

/-- **[BDeSS03c, §3.1]**, p. 6: `H_0 = 1`, `H_1 = a x + b y`, `H_2 = a²x² + b²y² + ap + bq`. -/
theorem section_3_1_examples (a b : ℝ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b 0 0 0 z = 1 ∧ biaxialHermite p q a b 0 0 1 z = a • X₁ z + b • X₂ z ∧
      biaxialHermite p q a b 0 0 2 z = a ^ 2 • X₁ z ^ 2 + b ^ 2 • X₂ z ^ 2 +
        (a * ((p : ℝ) + 2 * (0 : ℕ)) + b * ((q : ℝ) + 2 * (0 : ℕ))) • 1 :=
  biaxialHermite_zero_one_two a b 0 0 z

/-- **[BDeSS03c, §3.1]**, p. 7: `H_3 = x(a³x² + ab²y² + a(ap + bq) + 2a²) + y(b³y² + a²bx² + b(ap + bq) + 2b²)`. -/
theorem section_3_1_third (a b : ℝ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b 0 0 3 z =
      X₁ z * (a ^ 3 • X₁ z ^ 2 + (a * b ^ 2) • X₂ z ^ 2 + (a * (a * p + b * q) + 2 * a ^ 2) • 1) +
        X₂ z * (b ^ 3 • X₂ z ^ 2 + (a ^ 2 * b) • X₁ z ^ 2 + (b * (a * p + b * q) + 2 * b ^ 2) • 1) :=
  biaxialHermite_three_zero a b z

/-- **[BDeSS03c, §3.1]**, p. 7: `H_k` is a polynomial of degree `k`: `A^{k} 1 − (a x + b y)^{k} 1` is a combination of
the `x^α y^β`, `α + β < k` (`k ≥ 1`) … -/
theorem section_3_1_degree (a b : ℝ) (j : ℕ) :
    (biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ (j + 1)) 1 -
        ((a • blockPosition (firstBlock p q) + b • blockPosition (secondBlock p q)) ^ (j + 1)) 1 ∈
      biaxialSpan (firstBlock p q) (secondBlock p q) 1 j :=
  biaxialCreation_pow_sub_mem_biaxialSpan a b j

/-- **[BDeSS03c, §3.1]**, p. 7: … and the top-degree part `(a x + b y)ᵏ` does not vanish off the origin, `a, b > 0`. -/
theorem section_3_1_degree_top {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : EuclideanPoint (p + q)} (hz : z ≠ 0) (k : ℕ) :
    (a • X₁ z + b • X₂ z) ^ k ≠ 0 :=
  smul_blockVar_add_pow_ne_zero ha hb hz k

/-- **[BDeSS03c, §3.1]**, p. 7: `H_{2k}` is scalar valued, `H_{2k+1}` vector valued. -/
theorem section_3_1_scalar_vector (a b : ℝ) (k : ℕ) (z : EuclideanPoint (p + q)) :
    (∃ r : ℝ, biaxialHermite p q a b 0 0 (2 * k) z = r • 1) ∧
      biaxialHermite p q a b 0 0 (2 * k + 1) z ∈ LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm (p + q))) :=
  biaxialHermite_scalar_vector a b 0 0 k z

/-- **[BDeSS03c, §3.1]**, p. 7: the Rodrigues formula
`H_k = (−1)ᵏ e^{a|x|²/2} e^{b|y|²/2} (∂ₓ + ∂_y)ᵏ (e^{−a|x|²/2} e^{−b|y|²/2})`. -/
theorem section_3_1_rodrigues (a b : ℝ) (k : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b 0 0 k z * cliffordPolynomialRealize (p + q) 1 z =
      ((-1 : ℝ) ^ k * (Real.exp (a * blockNormSq (firstBlock p q) z / 2) * Real.exp (b * blockNormSq (secondBlock p q) z / 2))) •
        smoothDirac^[k] (fun y => (Real.exp (-(a * blockNormSq (firstBlock p q) y) / 2) *
          Real.exp (-(b * blockNormSq (secondBlock p q) y) / 2)) • cliffordPolynomialRealize (p + q) 1 y) z :=
  biaxialHermite_mul_eq_rodrigues one_mem_separately k z

/-- **[BDeSS03c, §3.1]**, p. 7: the one-block polynomials `H_{l,p,a}` (and the `H_{l,p,a,k}` of §4.1) are generated by
the CK extension of `e^{−a|x|²/2} P_k(x)` on `ℝᵖ`, `p ≥ 1`. -/
theorem section_3_1_one_block_ck {a : ℝ} (hp : p ≠ 0) {k : ℕ} {P : CliffordPolynomial p}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint p)) U ∧
      ∃ F : ℝ × EuclideanPoint p → EuclideanCliffordAlgebra p, SmoothCKMonogenicOnNhd F U ∧
        (∀ x, F (0, x) = Real.exp (-(a * euclideanNormSq x) / 2) • cliffordPolynomialRealize p P x) ∧
        ∀ x, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun l : ℕ => (t ^ l / l.factorial) • euclideanCliffordCoordinateEquiv p
              (Real.exp (-(a * euclideanNormSq x) / 2) • (scaledCliffordHermite p a k l x * cliffordPolynomialRealize p P x)))
            (euclideanCliffordCoordinateEquiv p (F (t, x))) :=
  exists_scaled_ckExtension hp a hP hPm

/-- **[BDeSS03c, §3.1]**, p. 7: the one-block polynomials, `H_{l,p,a}(x) = (−1)ˡ e^{a|x|²/2} ∂ₓˡ e^{−a|x|²/2}` on `ℝᵖ`
(`k = 0`, `P_0 = 1`; the generalized `H_{l,p,a,k} P_k` of §4.1 likewise). -/
theorem section_3_1_one_block_rodrigues {k : ℕ} {P : CliffordPolynomial p} (hP : P ∈ homogeneousCliffordSubmodule p k)
    (hPm : PolynomialMonogenic P) (a : ℝ) (l : ℕ) (x : EuclideanPoint p) :
    scaledCliffordHermite p a k l x * cliffordPolynomialRealize p P x =
      ((-1 : ℝ) ^ l * Real.exp (a * euclideanNormSq x / 2)) •
        smoothDirac^[l] (fun y => Real.exp (-(a * euclideanNormSq y) / 2) • cliffordPolynomialRealize p P y) x :=
  scaledCliffordHermite_mul_eq_rodrigues hP hPm a l x

/-- **[BDeSS03c, §3.1]**, p. 7: `H_{l,p,a}` is a polynomial of degree `l` in `x`, `a ≠ 0`. -/
theorem section_3_1_one_block_degree (μ : ℝ) {a : ℝ} (ha : a ≠ 0) (l : ℕ) :
    (scaledHermiteVector μ a l).natDegree = l ∧ (scaledHermiteVector μ a l).coeff l = a ^ l :=
  ⟨natDegree_scaledHermiteVector ha l, coeff_scaledHermiteVector_self μ a l⟩

/-- **[BDeSS03c, §3.1]**, p. 7: `H_{2l,p,a}` contains only even powers of `x`, `H_{2l+1,p,a}` only odd ones. -/
theorem section_3_1_one_block_parity (μ a : ℝ) {l j : ℕ} (h : Odd (j + l)) : (scaledHermiteVector μ a l).coeff j = 0 :=
  coeff_scaledHermiteVector_parity μ a h

/-- **[BDeSS03c, §3.1]**, p. 7: the `H_{l,p,a}(x)` are mutually orthogonal in `ℝᵖ` for the weight `e^{−a|x|²/2}`,
`a > 0` (with the generalized `H_{l,p,a,k} P_k` of §4.1: `j ≠ i` or `k ≠ k'`). -/
theorem section_3_1_one_block_orthogonality {a : ℝ} (ha : 0 < a) {k k' : ℕ} {P P' : CliffordPolynomial p}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P)
    (hP' : P' ∈ homogeneousCliffordSubmodule p k') (hP'm : PolynomialMonogenic P') {j i : ℕ} (h : j ≠ i ∨ k ≠ k') :
    cliffordIntegral (fun x => Real.exp (-(a * euclideanNormSq x) / 2) •
      (cliffordConj (scaledCliffordHermite p a k j x * cliffordPolynomialRealize p P x) *
        (scaledCliffordHermite p a k' i x * cliffordPolynomialRealize p P' x))) = 0 :=
  cliffordIntegral_scaledCliffordHermite_eq_zero ha hP hPm hP' hP'm h

/-- **[BDeSS03c, §3.1]**, p. 7: the one-block factor at `x` is the image of `H_{l,p,a,k}(x)` under `ℝ_{0,p} ⊂ ℝ_{0,p+q}`. -/
theorem section_3_1_one_block_embed (h : ℝ[X]) (z : EuclideanPoint (p + q)) :
    aeval (X₁ z) h = CliffordAlgebra.map (coordExtendIsometry (Fin.castAddEmb q))
      (aeval (CliffordAlgebra.ι (euclideanQuadraticForm p) (z ∘ Fin.castAddEmb q)) h) :=
  aeval_blockVar_firstBlock_eq_map h z

/-- **[BDeSS03c, §3.1]**, p. 7: the decomposition `H_{2l} = ∑ⱼ C(l, j) H_{2j,p,a}(x) H_{2(l−j),q,b}(y)`. -/
theorem section_3_1_decomposition_even (a b : ℝ) (l : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b 0 0 (2 * l) z = ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) •
      (aeval (X₁ z) (scaledHermiteVector ((p : ℝ) + 2 * (0 : ℕ)) a (2 * j)) *
        aeval (X₂ z) (scaledHermiteVector ((q : ℝ) + 2 * (0 : ℕ)) b (2 * (l - j)))) :=
  biaxialHermite_two_mul a b 0 0 l z

/-- **[BDeSS03c, §3.1]**, p. 7: the decomposition
`H_{2l+1} = ∑ⱼ C(l, j) (H_{2j+1,p,a}(x) H_{2(l−j),q,b}(y) + H_{2j,p,a}(x) H_{2(l−j)+1,q,b}(y))`. -/
theorem section_3_1_decomposition_odd (a b : ℝ) (l : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b 0 0 (2 * l + 1) z = ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) •
      (aeval (X₁ z) (scaledHermiteVector ((p : ℝ) + 2 * (0 : ℕ)) a (2 * j + 1)) *
          aeval (X₂ z) (scaledHermiteVector ((q : ℝ) + 2 * (0 : ℕ)) b (2 * (l - j))) +
        aeval (X₁ z) (scaledHermiteVector ((p : ℝ) + 2 * (0 : ℕ)) a (2 * j)) *
          aeval (X₂ z) (scaledHermiteVector ((q : ℝ) + 2 * (0 : ℕ)) b (2 * (l - j) + 1))) :=
  biaxialHermite_two_mul_add_one a b 0 0 l z

/-- **[BDeSS03c, §3.1]**, p. 8: the mutual orthogonality in `ℝ^{p+q}`,
`∫ e^{−a|x|²/2} e^{−b|y|²/2} H̄_{n'} H_n = 0`, `n' ≠ n`, `a, b > 0`. -/
theorem section_3_1_orthogonality {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n' n : ℕ} (h : n' ≠ n) :
    cliffordIntegral (fun z => (Real.exp (-(a * blockNormSq (firstBlock p q) z) / 2) *
        Real.exp (-(b * blockNormSq (secondBlock p q) z) / 2)) •
      (cliffordConj (biaxialHermite p q a b 0 0 n' z * cliffordPolynomialRealize (p + q) 1 z) *
        (biaxialHermite p q a b 0 0 n z * cliffordPolynomialRealize (p + q) 1 z))) = 0 :=
  cliffordIntegral_biaxialHermite_eq_zero ha hb one_mem_separately one_mem_separately (Or.inl h)

/-! ## §3.2: the bi-axial Clifford–Hermite wavelets (pp. 8–9) -/

/-- **[BDeSS03c, §3.2]**, p. 8: `∫ e^{−a|x|²/2} e^{−b|y|²/2} H_n = 0` for `n > 0`. -/
theorem section_3_2_mean_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0) :
    cliffordIntegral (fun z => (Real.exp (-(a * blockNormSq (firstBlock p q) z) / 2) *
        Real.exp (-(b * blockNormSq (secondBlock p q) z) / 2)) •
      (cliffordConj (biaxialHermite p q a b 0 0 0 z * cliffordPolynomialRealize (p + q) 1 z) *
        (biaxialHermite p q a b 0 0 n z * cliffordPolynomialRealize (p + q) 1 z))) = 0 :=
  cliffordIntegral_biaxialHermite_eq_zero ha hb one_mem_separately one_mem_separately (Or.inl (Ne.symm hn))

/-- **[BDeSS03c, §3.2]**, p. 8: `ψ_{n,a,b} = e^{−a|x|²/2} e^{−b|y|²/2} H_{n,p+q,a,b}`. -/
theorem section_3_2_wavelet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (z : Eₚ) :
    biaxialWaveletSchwartz p q a b 0 0 1 n z = cliffordC (p + q) (diagGaussian (biaxialWeights p q a b) (WithLp.ofLp z) •
      (biaxialHermite p q a b 0 0 n (WithLp.ofLp z) * cliffordPolynomialRealize (p + q) 1 (WithLp.ofLp z))) :=
  biaxialWaveletSchwartz_apply ha hb one_mem_separately n z

/-- **[BDeSS03c, §3.2]**, p. 8: `ψ_{n,a,b} = (−1)ⁿ (∂ₓ + ∂_y)ⁿ (e^{−a|x|²/2} e^{−b|y|²/2})`. -/
theorem section_3_2_wavelet_rodrigues {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (z : Eₚ) :
    biaxialWaveletSchwartz p q a b 0 0 1 n z = cliffordC (p + q) (((-1 : ℝ) ^ n) • smoothDirac^[n]
      (fun y => diagGaussian (biaxialWeights p q a b) y • cliffordPolynomialRealize (p + q) 1 y) (WithLp.ofLp z)) :=
  biaxialWaveletSchwartz_apply_rodrigues ha hb one_mem_separately n z

/-- **[BDeSS03c, §3.2]**, p. 8: `ψ_{n,a,b} ∈ L¹ ∩ L²`. -/
theorem section_3_2_integrable (a b : ℝ) (n : ℕ) :
    Integrable (biaxialWaveletSchwartz p q a b 0 0 1 n) ∧ MemLp (biaxialWaveletSchwartz p q a b 0 0 1 n) 2 :=
  ⟨(biaxialWaveletSchwartz p q a b 0 0 1 n).integrable, (biaxialWaveletSchwartz p q a b 0 0 1 n).memLp 2⟩

/-- **[BDeSS03c, §3.2]**, p. 8: zero momentum, `∫ ψ_{n,a,b} = 0`, `n > 0`. -/
theorem section_3_2_zero_momentum (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0) :
    ∫ z, biaxialWaveletSchwartz p q a b 0 0 1 n z = 0 :=
  integral_biaxialWaveletSchwartz hm ha hb one_mem_separately (Or.inl hn)

/-- **[BDeSS03c, §3.2]**, p. 8: `ψ_{n,a,b}` is alternatively scalar (`n` even) or vector (`n` odd) valued. -/
theorem section_3_2_scalar_vector (a b : ℝ) (n : ℕ) (z : EuclideanPoint (p + q)) :
    (∃ r : ℝ, biaxialHermite p q a b 0 0 (2 * n) z = r • 1) ∧
      biaxialHermite p q a b 0 0 (2 * n + 1) z ∈ LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm (p + q))) :=
  biaxialHermite_scalar_vector a b 0 0 n z

/-- **[BDeSS03c, §3.2]**, p. 8: `F* = ∑ tⁿ/n! ψ_{n,a,b}`, near each `(0, z)`, in coordinates. -/
theorem section_3_2_ck_series (hm : p + q ≠ 0) (a b : ℝ) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint (p + q))) U ∧
      ∃ F : ℝ × EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q), SmoothCKMonogenicOnNhd F U ∧
        (∀ z, F (0, z) = diagGaussian (biaxialWeights p q a b) z • cliffordPolynomialRealize (p + q) 1 z) ∧
        ∀ z, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun j : ℕ => (t ^ j / j.factorial) • 𝔈ₚ (diagGaussian (biaxialWeights p q a b) z •
              (biaxialHermite p q a b 0 0 j z * cliffordPolynomialRealize (p + q) 1 z))) (𝔈ₚ (F (t, z))) :=
  exists_biaxial_ckExtension hm one_mem_separately

/-- **[BDeSS03c, §3.2]**, p. 8: `𝓕ψ_{n,a,b}(u, v) = (−i)ⁿ (2π)^{(p+q)/2} (1/a)^{p/2} (1/b)^{q/2} (u + v)ⁿ
e^{−|u|²/(2a)} e^{−|v|²/(2b)}`, `p + q ≥ 1`. -/
theorem section_3_2_fourier (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (u : Eₚ) :
    cliffordHat (biaxialWaveletSchwartz p q a b 0 0 1 n) u =
      ((-Complex.I) ^ n * (((2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (√a ^ p * √b ^ q)⁻¹ *
        diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp u) : ℝ) : ℂ)) • cliffordC (p + q) (ιₚ (WithLp.ofLp u) ^ n) :=
  cliffordHat_biaxialWaveletSchwartz_one hm ha hb n u

/-- **[BDeSS03c, §3.2]**, p. 9: the vanishing moments `∫ (x + y)ʲ ψ_{n,a,b} = 0`, `j < n`. -/
theorem section_3_2_moments (a b : ℝ) {j n : ℕ} (hjn : j < n) :
    ∫ z, cliffordCoordMul (cliffordC (p + q) (ιₚ (WithLp.ofLp z) ^ j)) (biaxialWaveletSchwartz p q a b 0 0 1 n z) = 0 :=
  integral_vecPow_mul_biaxialWaveletSchwartz hjn 1

end Section3

/-! ## §3.3: the bi-axial Clifford–Hermite CWT (pp. 9–11) -/

section Section33

variable {p q : ℕ}

local notation "Eₚ" => EuclideanSpace ℝ (Fin (p + q))
local notation "Vₚ" => CliffordCoordVec (p + q)
local notation "Spin" => spinGroup (euclideanQuadraticForm (p + q))
local notation "ψ" => biaxialWaveletSchwartz p q

/-- **[BDeSS03c, §3.3]**, p. 9: `Ψ^{α,z',s}(z) = α^{−(p+q)/2} s Ψ(s̄ (z − z') s / α) s̄`. -/
theorem section_3_3_family (a b : ℝ) (n : ℕ) (α : ℝ) (z' : Eₚ) (s : Spin) (z : Eₚ) :
    cliffordSpinWaveletFamily (ψ a b 0 0 1 n) α z' s z =
      (α ^ (-((p + q : ℕ) : ℝ) / 2)) • cliffordSpinConj s (ψ a b 0 0 1 n (α⁻¹ • (spinSandwich s).symm (z - z'))) :=
  cliffordSpinWaveletFamily_apply _ α z' s z

/-- **[BDeSS03c, §3.3]**, p. 9: `𝓕Ψ^{α,z',s}(ξ) = α^{(p+q)/2} e^{−i⟨z',ξ⟩} s 𝓕Ψ(α s̄ξs) s̄`, `α > 0`. -/
theorem section_3_3_family_fourier (a b : ℝ) (n : ℕ) {α : ℝ} (hα : 0 < α) (z' : Eₚ) (s : Spin) (ξ : Eₚ) :
    cliffordHat (cliffordSpinWaveletFamily (ψ a b 0 0 1 n) α z' s) ξ =
      Complex.exp (-(Complex.I * ⟪ξ, z'⟫)) • ((α ^ (((p + q : ℕ) : ℝ) / 2)) •
        cliffordSpinConj s (cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ))) :=
  (cliffordHat_cliffordSpinWaveletFamily _ hα z' s ξ).2.2.2

/-- **[BDeSS03c, §3.3]**, p. 9: `T f(α, z', s) = ⟨Ψ^{α,z',s}, f⟩ = ∫ (Ψ^{α,z',s})‾ f`. -/
theorem section_3_3_transform (a b : ℝ) (n : ℕ) (f : Eₚ → Vₚ) (α : ℝ) (z' : Eₚ) (s : Spin) :
    cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f α z' s =
      ∫ z, cliffordPairingC (p + q) (cliffordSpinWaveletFamily (ψ a b 0 0 1 n) α z' s z) (f z) :=
  cliffordSpinWaveletTransform_eq _ f α z' s

/-- **[BDeSS03c, §3.3]**, p. 9: the transform in terms of the Fourier transform,
`F = (2π)^{−(p+q)} ⟨𝓕Ψ^{α,z',s}, 𝓕f⟩ = α^{(p+q)/2}/(2π)^{p+q} 𝓕(s 𝓕Ψ‾(α s̄ξs) s̄ 𝓕f)(−z')`, `α > 0`. -/
theorem section_3_3_fourier (a b : ℝ) (n : ℕ) (f : SchwartzMap Eₚ Vₚ) {α : ℝ} (hα : 0 < α) (z' : Eₚ) (s : Spin) :
    cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f α z' s =
        (((2 * Real.pi) ^ (p + q))⁻¹ : ℝ) • ∫ ξ, cliffordPairingC (p + q)
          (cliffordHat (cliffordSpinWaveletFamily (ψ a b 0 0 1 n) α z' s) ξ) (cliffordHat f ξ) ∧
      cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f α z' s =
        (((2 * Real.pi) ^ (p + q))⁻¹ : ℝ) • ∫ ξ, cliffordPairingC (p + q) ((α ^ (((p + q : ℕ) : ℝ) / 2)) •
          (Complex.exp (-(Complex.I * ⟪z', ξ⟫)) •
            cliffordSpinConj s (cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ)))) (cliffordHat f ξ) ∧
      cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f α z' s =
        ((α ^ (((p + q : ℕ) : ℝ) / 2) / (2 * Real.pi) ^ (p + q) : ℝ)) • cliffordHat (fun ξ =>
          cliffordCoordMul (cliffordSpinConj s (cliffordDagger (p + q)
            (cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ)))) (cliffordHat f ξ)) (-z') :=
  cliffordSpinWaveletTransform_eq_cliffordHat (ψ a b 0 0 1 n) f hα z' s

/-- **[BDeSS03c, §3.3]**, p. 10: the chain of the Parseval formula, first line,
`[F, G] = C^{−1}(2π)^{−2(p+q)} ∫_{Spin} ∫ ∫₀^∞ 𝓕(s 𝓕Ψ‾(α s̄ξs) s̄ 𝓕f)(−z')‾ 𝓕(s 𝓕Ψ‾(α s̄ξs) s̄ 𝓕g)(−z') dα/α dz' ds`. -/
theorem section_3_3_chain_first (a b : ℝ) (n : ℕ) (f g : SchwartzMap Eₚ Vₚ) (C : ℝ) :
    cliffordSpinWaveletBracket (p + q) C (cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f)
        (cliffordSpinWaveletTransform (ψ a b 0 0 1 n) g) =
      C⁻¹ • ∫ s, (∫ z', ∫ α in Ioi (0 : ℝ), (((2 * Real.pi) ^ (2 * (p + q)))⁻¹ * α⁻¹ : ℝ) •
        cliffordPairingC (p + q)
          (cliffordHat (fun ξ => cliffordCoordMul (cliffordSpinConj s (cliffordDagger (p + q)
            (cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ)))) (cliffordHat f ξ)) (-z'))
          (cliffordHat (fun ξ => cliffordCoordMul (cliffordSpinConj s (cliffordDagger (p + q)
            (cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ)))) (cliffordHat g ξ)) (-z'))) ∂spinHaar (p + q) :=
  cliffordSpinWaveletBracket_eq_cliffordHat_chain (ψ a b 0 0 1 n) f g C

/-- **[BDeSS03c, §3.3]**, p. 10: the chain of the Parseval formula, `[F, G] = (C (2π)^{p+q})^{−1} ∫ 𝓕f(ξ)‾
(∫_{Spin} ∫₀^∞ s 𝓕Ψ(α s̄ξs) 𝓕Ψ‾(α s̄ξs) s̄ dα/α ds) 𝓕g(ξ) dξ`, `p + q ≥ 2`, `n > 0`, `a, b > 0`. -/
theorem section_3_3_chain (hm : 2 ≤ p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0)
    (hC : cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n) ≠ 0) (f g : SchwartzMap Eₚ Vₚ) :
    cliffordSpinWaveletBracket (p + q) (cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n))
        (cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f) (cliffordSpinWaveletTransform (ψ a b 0 0 1 n) g) =
      ((cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n) * (2 * Real.pi) ^ (p + q))⁻¹ : ℝ) • ∫ ξ,
        cliffordPairingC (p + q) (cliffordHat f ξ) (cliffordCoordMul (∫ s, (∫ α in Ioi (0 : ℝ), α⁻¹ • cliffordSpinConj s
          (cliffordCoordMul (cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ))
            (cliffordDagger (p + q) (cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ))))) ∂spinHaar (p + q))
          (cliffordHat g ξ)) :=
  cliffordSpinWaveletBracket_eq_integral_cliffordHat hm (exists_cliffordHat_mul_dagger_biaxialWaveletSchwartz (by omega)
    ha hb one_mem_separately exists_realize_one_mul_cliffordConj n)
    (integrable_biaxialWaveletSchwartz_admissibility (by omega) ha hb one_mem_separately (Or.inl hn)) hC f g

/-- **[BDeSS03c, §3.3]**, p. 11: `𝓕Ψ 𝓕Ψ‾` is real valued, `= |c|² |u|^{2n}`. -/
theorem section_3_3_real (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (u : Eₚ) :
    ∃ r : ℝ, cliffordCoordMul (cliffordHat (ψ a b 0 0 1 n) u) (cliffordDagger (p + q) (cliffordHat (ψ a b 0 0 1 n) u)) =
      (r : ℂ) • cliffordC (p + q) 1 :=
  exists_cliffordHat_mul_dagger_biaxialWaveletSchwartz hm ha hb one_mem_separately
    exists_realize_one_mul_cliffordConj n u

/-- **[BDeSS03c, §3.3]**, p. 11: with `𝓕Ψ 𝓕Ψ‾` real and `s s̄ = 1`, `s 𝓕Ψ(η) 𝓕Ψ‾(η) s̄ = |𝓕Ψ(η)|²`. -/
theorem section_3_3_spin_real (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (s : Spin) (η : Eₚ) :
    cliffordSpinConj s (cliffordCoordMul (cliffordHat (ψ a b 0 0 1 n) η) (cliffordDagger (p + q) (cliffordHat (ψ a b 0 0 1 n) η))) =
      ((‖cliffordHat (ψ a b 0 0 1 n) η‖ ^ 2 : ℝ) : ℂ) • cliffordC (p + q) 1 :=
  cliffordSpinConj_cliffordHat_mul_dagger (exists_cliffordHat_mul_dagger_biaxialWaveletSchwartz hm ha hb
    one_mem_separately exists_realize_one_mul_cliffordConj n) s η

/-- **[BDeSS03c, §3.3]**, p. 11: the admissibility condition, `∫_{Spin} ∫₀^∞ s 𝓕Ψ(α s̄ξs) 𝓕Ψ‾(α s̄ξs) s̄ dα/α ds = C_{n,a,b}`
for every `ξ ≠ 0`, `p + q ≥ 2`, `n ≥ 1`. -/
theorem section_3_3_admissibility_condition (hm : 2 ≤ p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0)
    {ξ : Eₚ} (hξ : ξ ≠ 0) :
    ∫ s, (∫ α in Ioi (0 : ℝ), α⁻¹ • cliffordSpinConj s (cliffordCoordMul (cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ))
        (cliffordDagger (p + q) (cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ))))) ∂spinHaar (p + q) =
      cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n) • cliffordC (p + q) 1 :=
  integral_cliffordSpinConj_cliffordHat_mul_dagger hm _ (exists_cliffordHat_mul_dagger_biaxialWaveletSchwartz (by omega)
    ha hb one_mem_separately exists_realize_one_mul_cliffordConj n)
    (integrable_biaxialWaveletSchwartz_admissibility (by omega) ha hb one_mem_separately (Or.inl hn)) hξ

/-- **[BDeSS03c, §3.3]**, p. 11: the substitution `ξ = (r/α) ω`, `s̄ωs = η`: for `ξ ≠ 0`, `p + q ≥ 2`,
`∫_{Spin} ∫₀^∞ |𝓕Ψ(α s̄ξs)|² dα/α ds = ∫₀^∞ ∫_{S^{p+q−1}} |𝓕Ψ(rη)|² dη dr/r = ∫ |𝓕Ψ(t)|²/|t|^{p+q} dt`. -/
theorem section_3_3_substitution (hm : 2 ≤ p + q) (a b : ℝ) (n : ℕ) {ξ : Eₚ} (hξ : ξ ≠ 0) :
    ∫⁻ s, (∫⁻ α in Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ * ‖cliffordHat (ψ a b 0 0 1 n) (α • (spinSandwich s).symm ξ)‖ ^ 2))
        ∂spinHaar (p + q) =
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat (ψ a b 0 0 1 n) (r • (η : Eₚ))‖ ^ 2)
          ∂sphereMeasure (p + q) ∧
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat (ψ a b 0 0 1 n) (r • (η : Eₚ))‖ ^ 2)
          ∂sphereMeasure (p + q) =
        ∫⁻ t, ENNReal.ofReal (‖cliffordHat (ψ a b 0 0 1 n) t‖ ^ 2 / ‖t‖ ^ (p + q)) :=
  lintegral_cliffordHat_chain hm _ hξ

/-- **[BDeSS03c, §3.3]**, p. 11: `C_{n,a,b} = ∫ 𝓕Ψ(t) 𝓕Ψ‾(t) dt/|t|^{p+q}`. -/
theorem section_3_3_constant (a b : ℝ) (n : ℕ) :
    cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n) = ∫ t : Eₚ, ‖cliffordHat (ψ a b 0 0 1 n) t‖ ^ 2 / ‖t‖ ^ (p + q) :=
  cliffordSpinAdmissibility_eq_cliffordHat _

/-- **[BDeSS03c, §3.3]**, p. 11: `C_{n,a,b} = (2π)^{p+q} (1/a)^p (1/b)^q ∫ |u + v|^{2n} e^{−|u|²/a} e^{−|v|²/b}
du dv/|u + v|^{p+q}`. -/
theorem section_3_3_constant_explicit (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n) =
      (2 * Real.pi) ^ (p + q) * ((√a ^ (p + 2 * 0) * √b ^ (q + 2 * 0)) ^ 2)⁻¹ *
        ∫ u : Eₚ, ‖u‖ ^ (2 * n) * (fun _ => (1 : ℝ)) (WithLp.ofLp u) *
          (Real.exp (-blockNormSq (firstBlock p q) (WithLp.ofLp u) / a) *
            Real.exp (-blockNormSq (secondBlock p q) (WithLp.ofLp u) / b)) / ‖u‖ ^ (p + q) :=
  cliffordSpinAdmissibility_biaxialWaveletSchwartz hm ha hb one_mem_separately realize_one_mul_cliffordConj n

/-- **[BDeSS03c, §3.3]**, p. 11: `C_{n,a,b} < ∞` for `n ≥ 1`. -/
theorem section_3_3_finite (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0) :
    Integrable fun t : Eₚ => ‖cliffordHat (ψ a b 0 0 1 n) t‖ ^ 2 / ‖t‖ ^ (p + q) :=
  integrable_biaxialWaveletSchwartz_admissibility hm ha hb one_mem_separately (Or.inl hn)

/-- **[BDeSS03c, §3.3]**, p. 11: `C_{n,a,b} > 0`, `n ≥ 1`. -/
theorem section_3_3_positive (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0) :
    0 < cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n) :=
  cliffordSpinAdmissibility_biaxialWaveletSchwartz_one_pos hm ha hb hn

/-- **[BDeSS03c, §3.3]**, p. 11: the admissibility conditions hold, `n ≥ 1`. -/
theorem section_3_3_admissible (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0) :
    CliffordSpinAdmissible (ψ a b 0 0 1 n) :=
  cliffordSpinAdmissible_biaxialWaveletSchwartz_one hm ha hb hn

/-- **[BDeSS03c, §3.3]**, p. 11: the Parseval formula `⟨f, g⟩ = [F_{n,a,b}, G_{n,a,b}]`, `p + q ≥ 2`, `n ≥ 1`. -/
theorem section_3_3_parseval (hm : 2 ≤ p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0)
    (f g : SchwartzMap Eₚ Vₚ) :
    cliffordSpinWaveletBracket (p + q) (cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n))
      (cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f) (cliffordSpinWaveletTransform (ψ a b 0 0 1 n) g) =
        ∫ x, cliffordPairingC (p + q) (f x) (g x) :=
  cliffordSpinWaveletBracket_eq hm (section_3_3_admissible (by omega) ha hb hn)
    (section_3_3_positive (by omega) ha hb hn).ne' f g

/-- **[BDeSS03c, §3.3]**, p. 11: the BCHCWT is an isometry between the two `L²` spaces. -/
theorem section_3_3_isometry (hm : 2 ≤ p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0)
    (f : SchwartzMap Eₚ Vₚ) :
    ∫⁻ s, (∫⁻ z', ∫⁻ α in Ioi (0 : ℝ), ENNReal.ofReal ((α ^ (p + q + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f α z' s‖ ^ 2)) ∂spinHaar (p + q) =
      ENNReal.ofReal (cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n) * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform hm (section_3_3_admissible (by omega) ha hb hn) f

/-- **[BDeSS03c, §3.3]**, p. 11: `T_{n,a,b}` is no surjection onto `L²(ℝ₊ × ℝ^{p+q} × Spin(p+q), C⁻¹ α^{−(p+q+1)}
dα dz' ds)`. -/
theorem section_3_3_not_surjective (hm : 0 < p + q) (a b : ℝ) (n : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ G : Lp Vₚ 2 ((cliffordWaveletMeasure (p + q) C).prod (spinHaar (p + q))), ∀ f : Lp Vₚ 2 (volume : Measure Eₚ),
      ¬ (fun x : (ℝ × Eₚ) × Spin => cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f x.1.1 x.1.2 x.2) =ᵐ[(cliffordWaveletMeasure (p + q) C).prod
        (spinHaar (p + q))] G :=
  exists_not_ae_eq_cliffordSpinWaveletTransform hm _ hC

/-- **[BDeSS03c, §3.3]**, p. 11: the reconstruction `f = C⁻¹ ∫∫∫ Ψ^{α,z',s} F(α, z', s) dα/α^{p+q+1} dz' ds`,
weakly, `p + q ≥ 2`, `n ≥ 1`. -/
theorem section_3_3_reconstruction (hm : 2 ≤ p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0)
    (f g : SchwartzMap Eₚ Vₚ) :
    (cliffordSpinAdmissibility (p + q) (ψ a b 0 0 1 n))⁻¹ • ∫ s, (∫ z', ∫ α in Ioi (0 : ℝ), ((α ^ (p + q + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger (p + q) (g x))
          (cliffordSpinWaveletFamily (ψ a b 0 0 1 n) α z' s x))
          (cliffordSpinWaveletTransform (ψ a b 0 0 1 n) f α z' s)) ∂spinHaar (p + q) =
      ∫ x, cliffordPairingC (p + q) (g x) (f x) :=
  cliffordSpinWaveletTransform_reconstruction hm (section_3_3_admissible (by omega) ha hb hn)
    (section_3_3_positive (by omega) ha hb hn).ne' f g

end Section33

/-! ## §4: the generalized bi-axial Clifford–Hermite CWT (pp. 12–16) -/

section Section4

variable {p q : ℕ}

local notation "Eₚ" => EuclideanSpace ℝ (Fin (p + q))
local notation "Vₚ" => CliffordCoordVec (p + q)
local notation "ιₚ" => CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
local notation "X₁" => blockVar (firstBlock p q)
local notation "X₂" => blockVar (secondBlock p q)
local notation "𝔈ₚ" => euclideanCliffordCoordinateEquiv (p + q)
local notation "L" => polyEmbed (Fin.castAddEmb q)
local notation "R" => polyEmbed (Fin.natAddEmb p)
local notation "ψ" => biaxialWaveletSchwartz p q

/-- **[BDeSS03c, §4.1]**, p. 12: `P_k(x) P_l(y)` is separately monogenic of degree `(k, l)`: `∂ₓ(P_kP_l) = 0`,
`∂_y(P_kP_l) = 0`, homogeneous of degree `k` in `x` and `l` in `y`. -/
theorem section_4_1_product {k l : ℕ} {P : CliffordPolynomial p} {Q : CliffordPolynomial q}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule q l) (hQm : PolynomialMonogenic Q) :
    L P * R Q ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l :=
  polyEmbed_mul_mem hP hPm hQ hQm

/-- **[BDeSS03c, §4.1]**, p. 12: `P_k(x) P_l(y)` realized is `P_k(x) P_l(y)`. -/
theorem section_4_1_product_realize (P : CliffordPolynomial p) (Q : CliffordPolynomial q) (z : EuclideanPoint (p + q)) :
    cliffordPolynomialRealize (p + q) (L P * R Q) z = cliffordPolynomialRealize (p + q) (L P) z * cliffordPolynomialRealize (p + q) (R Q) z :=
  cliffordPolynomialRealize_mul _ _ z

/-- **[BDeSS03c, §4.1]**, p. 12: even `P_k(x)` and `P_l(y)` commute. -/
theorem section_4_1_commute {P : CliffordPolynomial p} {Q : CliffordPolynomial q}
    (hP : polyInvolute p P = P) : Commute (L P) (R Q) :=
  commute_polyEmbed_of_even hP Q

/-- **[BDeSS03c, §4.1]**, p. 12: the CK extension `G*` of `e^{−a|x|²/2} e^{−b|y|²/2} P_k(x) P_l(y)` and its series
`G* = e^{−a|x|²/2} e^{−b|y|²/2} ∑ tʲ/j! H_{j,p+q,a,b,k,l} P_k P_l`, which define `H_{j,p+q,a,b,k,l}`. -/
theorem section_4_1_ck_extension (hm : p + q ≠ 0) (a b : ℝ) {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint (p + q))) U ∧
      ∃ F : ℝ × EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q), SmoothCKMonogenicOnNhd F U ∧
        (∀ z, F (0, z) = diagGaussian (biaxialWeights p q a b) z • cliffordPolynomialRealize (p + q) M z) ∧
        ∀ z, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun j : ℕ => (t ^ j / j.factorial) • 𝔈ₚ (diagGaussian (biaxialWeights p q a b) z •
              (biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z))) (𝔈ₚ (F (t, z))) :=
  exists_biaxial_ckExtension hm hM

/-- **[BDeSS03c, §4.1]**, p. 12: `H_{j,k,l} P_k P_l = A^j(P_k P_l)`, the recurrence `H_{j+1} P = (a x + b y − ∂) (H_j P)`. -/
theorem section_4_1_recurrence {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (a b : ℝ) (j : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z =
      cliffordPolynomialRealize (p + q) ((biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ j) M) z :=
  biaxialHermite_mul_realize hM a b j z

/-- **[BDeSS03c, §4.1]**, p. 12: the Rodrigues formula
`H_{j,k,l} P_k P_l = (−1)ʲ e^{a|x|²/2} e^{b|y|²/2} (∂ₓ + ∂_y)ʲ (e^{−a|x|²/2} e^{−b|y|²/2} P_k P_l)`. -/
theorem section_4_1_rodrigues {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (a b : ℝ) (j : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z =
      ((-1 : ℝ) ^ j * (Real.exp (a * blockNormSq (firstBlock p q) z / 2) * Real.exp (b * blockNormSq (secondBlock p q) z / 2))) •
        smoothDirac^[j] (fun y => (Real.exp (-(a * blockNormSq (firstBlock p q) y) / 2) *
          Real.exp (-(b * blockNormSq (secondBlock p q) y) / 2)) • cliffordPolynomialRealize (p + q) M y) z :=
  biaxialHermite_mul_eq_rodrigues hM j z

/-- **[BDeSS03c, §4.1]**, p. 12: the decomposition of `H_{2t,k,l}` in the one-block `H_{2i,p,a,k}(x)`, `H_{2(t−i),q,b,l}(y)`. -/
theorem section_4_1_decomposition_even (a b : ℝ) (k l t : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l (2 * t) z = ∑ i ∈ Finset.range (t + 1), (t.choose i : ℝ) •
      (aeval (X₁ z) (scaledHermiteVector ((p : ℝ) + 2 * k) a (2 * i)) *
        aeval (X₂ z) (scaledHermiteVector ((q : ℝ) + 2 * l) b (2 * (t - i)))) :=
  biaxialHermite_two_mul a b k l t z

/-- **[BDeSS03c, §4.1]**, p. 12: the decomposition of `H_{2t+1,k,l}`. -/
theorem section_4_1_decomposition_odd (a b : ℝ) (k l t : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l (2 * t + 1) z = ∑ i ∈ Finset.range (t + 1), (t.choose i : ℝ) •
      (aeval (X₁ z) (scaledHermiteVector ((p : ℝ) + 2 * k) a (2 * i + 1)) *
          aeval (X₂ z) (scaledHermiteVector ((q : ℝ) + 2 * l) b (2 * (t - i))) +
        aeval (X₁ z) (scaledHermiteVector ((p : ℝ) + 2 * k) a (2 * i)) *
          aeval (X₂ z) (scaledHermiteVector ((q : ℝ) + 2 * l) b (2 * (t - i) + 1))) :=
  biaxialHermite_two_mul_add_one a b k l t z

/-- **[BDeSS03c, (1)]**, p. 13: `∫ e^{−a|x|²/2} e^{−b|y|²/2} P̄_l P̄_k H̄_{j,k,l} H_{i,k',l'} P_{k'} P_{l'} = 0` for
`j ≠ i`, `k ≠ k'` or `l ≠ l'`, `a, b > 0`. -/
theorem formula_1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l k' l' : ℕ} {M M' : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (hM' : M' ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k' l') {j i : ℕ}
    (h : j ≠ i ∨ k ≠ k' ∨ l ≠ l') :
    cliffordIntegral (fun z => (Real.exp (-(a * blockNormSq (firstBlock p q) z) / 2) *
        Real.exp (-(b * blockNormSq (secondBlock p q) z) / 2)) •
      (cliffordConj (biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z) *
        (biaxialHermite p q a b k' l' i z * cliffordPolynomialRealize (p + q) M' z))) = 0 :=
  cliffordIntegral_biaxialHermite_eq_zero ha hb hM hM' h

/-- **[BDeSS03c, §4.1]**, p. 13: `H_{1,k,l} = a x + b y`, `H_{2,k,l} = a²x² + b²y² + a(p + 2k) + b(q + 2l)`. -/
theorem section_4_1_examples (a b : ℝ) (k l : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l 0 z = 1 ∧ biaxialHermite p q a b k l 1 z = a • X₁ z + b • X₂ z ∧
      biaxialHermite p q a b k l 2 z = a ^ 2 • X₁ z ^ 2 + b ^ 2 • X₂ z ^ 2 +
        (a * ((p : ℝ) + 2 * k) + b * ((q : ℝ) + 2 * l)) • 1 :=
  biaxialHermite_zero_one_two a b k l z

/-- **[BDeSS03c, §4.1]**, p. 13: `H_{3,k,l} = a³x³ + b³y³ + ab²xy² + a²byx² + a(a(p + 2k) + b(q + 2l) + 2a)x
+ b(a(p + 2k) + b(q + 2l) + 2b)y`. -/
theorem section_4_1_third (a b : ℝ) (k l : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b k l 3 z = a ^ 3 • X₁ z ^ 3 + b ^ 3 • X₂ z ^ 3 + (a * b ^ 2) • (X₁ z * X₂ z ^ 2) +
      (a ^ 2 * b) • (X₂ z * X₁ z ^ 2) + (a * (a * ((p : ℝ) + 2 * k) + b * ((q : ℝ) + 2 * l) + 2 * a)) • X₁ z +
      (b * (a * ((p : ℝ) + 2 * k) + b * ((q : ℝ) + 2 * l) + 2 * b)) • X₂ z :=
  biaxialHermite_three a b k l z

/-- **[BDeSS03c, §4.1]**, p. 13: for `k = l = 0` the generalized polynomials are the bi-axial ones of §3.1. -/
theorem section_4_1_reduce (a b : ℝ) (j : ℕ) (z : EuclideanPoint (p + q)) :
    biaxialHermite p q a b 0 0 j z = cliffordPolynomialRealize (p + q) ((biaxialCreation (firstBlock p q) (secondBlock p q) a b ^ j) 1) z :=
  biaxialHermite_eq_realize a b j z

/-- **[BDeSS03c, §4.2]**, p. 13: zero momentum, `∫ ψ_{n,a,b,k,l} = 0` for `(n, k, l) ≠ (0, 0, 0)`. -/
theorem section_4_2_zero_momentum (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ}
    {M : CliffordPolynomial (p + q)} (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0) : ∫ z, ψ a b k l M n z = 0 :=
  integral_biaxialWaveletSchwartz hm ha hb hM h

/-- **[BDeSS03c, §4.2]**, p. 13: `ψ_{n,a,b,k,l} = e^{−a|x|²/2} e^{−b|y|²/2} H_{n,k,l} P_k P_l`. -/
theorem section_4_2_wavelet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (n : ℕ) (z : Eₚ) :
    ψ a b k l M n z = cliffordC (p + q) (diagGaussian (biaxialWeights p q a b) (WithLp.ofLp z) •
      (biaxialHermite p q a b k l n (WithLp.ofLp z) * cliffordPolynomialRealize (p + q) M (WithLp.ofLp z))) :=
  biaxialWaveletSchwartz_apply ha hb hM n z

/-- **[BDeSS03c, §4.2]**, p. 13: `ψ_{n,a,b,k,l} = (−1)ⁿ (∂ₓ + ∂_y)ⁿ (e^{−a|x|²/2} e^{−b|y|²/2} P_k P_l)`. -/
theorem section_4_2_wavelet_rodrigues {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (n : ℕ) (z : Eₚ) :
    ψ a b k l M n z = cliffordC (p + q) (((-1 : ℝ) ^ n) • smoothDirac^[n]
      (fun y => diagGaussian (biaxialWeights p q a b) y • cliffordPolynomialRealize (p + q) M y) (WithLp.ofLp z)) :=
  biaxialWaveletSchwartz_apply_rodrigues ha hb hM n z

/-- **[BDeSS03c, §4.2]**, p. 13: `ψ_{n,a,b,k,l} ∈ L¹ ∩ L²`. -/
theorem section_4_2_integrable (a b : ℝ) (k l : ℕ) (M : CliffordPolynomial (p + q)) (n : ℕ) :
    Integrable (ψ a b k l M n) ∧ MemLp (ψ a b k l M n) 2 :=
  ⟨(ψ a b k l M n).integrable, (ψ a b k l M n).memLp 2⟩

/-- **[BDeSS03c, §4.2]**, p. 13: `G* = ∑ tⁿ/n! ψ_{n,a,b,k,l}`, near each `(0, z)`, in coordinates. -/
theorem section_4_2_ck_series (hm : p + q ≠ 0) (a b : ℝ) {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) :
    ∃ U, IsX0NormalNhd (Set.univ : Set (EuclideanPoint (p + q))) U ∧
      ∃ F : ℝ × EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q), SmoothCKMonogenicOnNhd F U ∧
        (∀ z, F (0, z) = diagGaussian (biaxialWeights p q a b) z • cliffordPolynomialRealize (p + q) M z) ∧
        ∀ z, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun j : ℕ => (t ^ j / j.factorial) • 𝔈ₚ (diagGaussian (biaxialWeights p q a b) z •
              (biaxialHermite p q a b k l j z * cliffordPolynomialRealize (p + q) M z))) (𝔈ₚ (F (t, z))) :=
  exists_biaxial_ckExtension hm hM

/-- **[BDeSS03c, §4.2]**, p. 14: `𝓕ψ_{n,a,b,k,l}(u, v) = (−i)ⁿ (1/a)^{p/2} (1/b)^{q/2} (2π)^{(p+q)/2} (u + v)ⁿ
P_k(i∂_u) e^{−|u|²/(2a)} P_l(i∂_v) e^{−|v|²/(2b)}`, with `P_k(i∂_u) e^{−|u|²/(2a)} = (−i)ᵏ a^{−k} P_k(u) e^{−|u|²/(2a)}`
and `P_l(i∂_v) e^{−|v|²/(2b)} = (−i)ˡ b^{−l} P_l(v) e^{−|v|²/(2b)}` written out, `p + q ≥ 1`. -/
theorem section_4_2_fourier (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) (n : ℕ) (u : Eₚ) :
    cliffordHat (ψ a b k l M n) u =
      ((((2 * Real.pi) ^ (((p + q : ℕ) : ℝ) / 2) * (√a ^ (p + 2 * k) * √b ^ (q + 2 * l))⁻¹ *
        diagGaussian (biaxialWeights p q a⁻¹ b⁻¹) (WithLp.ofLp u) : ℝ) : ℂ) * (-Complex.I) ^ (n + k + l)) •
        cliffordC (p + q) (ιₚ (WithLp.ofLp u) ^ n * cliffordPolynomialRealize (p + q) M (WithLp.ofLp u)) :=
  cliffordHat_biaxialWaveletSchwartz hm ha hb hM n u

/-- **[BDeSS03c, §4.3]**, p. 14: `Ψ^{α,z',s}_{n,a,b,k,l}(z) = α^{−(p+q)/2} s Ψ(s̄ (z − z') s / α) s̄`. -/
theorem section_4_3_family (a b : ℝ) (k l : ℕ) (M : CliffordPolynomial (p + q)) (n : ℕ) (α : ℝ) (z' : Eₚ)
    (s : spinGroup (euclideanQuadraticForm (p + q))) (z : Eₚ) :
    cliffordSpinWaveletFamily (ψ a b k l M n) α z' s z =
      (α ^ (-((p + q : ℕ) : ℝ) / 2)) • cliffordSpinConj s (ψ a b k l M n (α⁻¹ • (spinSandwich s).symm (z - z'))) :=
  cliffordSpinWaveletFamily_apply _ α z' s z

/-- **[BDeSS03c, §4.3]**, p. 14: `T_{n,a,b,k,l} f(α, z', s) = ⟨Ψ^{α,z',s}, f⟩`. -/
theorem section_4_3_transform (a b : ℝ) (k l : ℕ) (M : CliffordPolynomial (p + q)) (n : ℕ) (f : Eₚ → Vₚ) (α : ℝ)
    (z' : Eₚ) (s : spinGroup (euclideanQuadraticForm (p + q))) :
    cliffordSpinWaveletTransform (ψ a b k l M n) f α z' s =
      ∫ z, cliffordPairingC (p + q) (cliffordSpinWaveletFamily (ψ a b k l M n) α z' s z) (f z) :=
  cliffordSpinWaveletTransform_eq _ f α z' s

/-- **[BDeSS03c, §4.3]**, p. 15: the Parseval formula holds with `C_{n,a,b,k,l} = ∫ 𝓕ψ 𝓕ψ‾ du dv/|u + v|^{p+q}` when
`𝓕ψ 𝓕ψ‾` is real valued (and `|𝓕ψ|²/|t|^{p+q}` integrable, `C ≠ 0`), `p + q ≥ 2`. -/
theorem section_4_3_parseval_general (hm : 2 ≤ p + q) (a b : ℝ) (k l : ℕ) (M : CliffordPolynomial (p + q)) (n : ℕ)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat (ψ a b k l M n) u)
      (cliffordDagger (p + q) (cliffordHat (ψ a b k l M n) u)) = (r : ℂ) • cliffordC (p + q) 1)
    (hii : Integrable fun u : Eₚ => ‖cliffordHat (ψ a b k l M n) u‖ ^ 2 / ‖u‖ ^ (p + q))
    (hC : cliffordSpinAdmissibility (p + q) (ψ a b k l M n) ≠ 0) (f g : SchwartzMap Eₚ Vₚ) :
    cliffordSpinWaveletBracket (p + q) (cliffordSpinAdmissibility (p + q) (ψ a b k l M n))
      (cliffordSpinWaveletTransform (ψ a b k l M n) f) (cliffordSpinWaveletTransform (ψ a b k l M n) g) =
        ∫ x, cliffordPairingC (p + q) (f x) (g x) :=
  cliffordSpinWaveletBracket_eq hm (cliffordSpinAdmissible_of_cliffordHat _ hi hii) hC f g

/-- **[BDeSS03c, §4.3]**, p. 15: `C_{n,a,b,k,l} = ∫ 𝓕ψ(t) 𝓕ψ‾(t) dt/|t|^{p+q}`. -/
theorem section_4_3_constant (a b : ℝ) (k l : ℕ) (M : CliffordPolynomial (p + q)) (n : ℕ) :
    cliffordSpinAdmissibility (p + q) (ψ a b k l M n) = ∫ t : Eₚ, ‖cliffordHat (ψ a b k l M n) t‖ ^ 2 / ‖t‖ ^ (p + q) :=
  cliffordSpinAdmissibility_eq_cliffordHat _

/-- **[BDeSS03c, §4.3]**, p. 15: when `𝓕ψ 𝓕ψ‾` is real valued, `C_{n,a,b,k,l} ≥ 0` (positive for `M ≠ 0`, see
`section_4_3_positive`). -/
theorem section_4_3_nonneg (a b : ℝ) (k l : ℕ) (M : CliffordPolynomial (p + q)) (n : ℕ) :
    0 ≤ cliffordSpinAdmissibility (p + q) (ψ a b k l M n) :=
  cliffordSpinAdmissibility_nonneg _

/-- **[BDeSS03c, §4.3]**, p. 15: Hobson's formula on `ℝᵖ`, `S_k(∂ₓ) e^{−|x|²/2} = (−1)ᵏ S_k(x) e^{−|x|²/2}` for `S_k`
harmonic and homogeneous of degree `k` (corrected, see `section_4_3_hobson_printed`). -/
theorem section_4_3_hobson {k : ℕ} {S : MvPolynomial (Fin p) ℝ} (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S)
    (x : EuclideanPoint p) : scalarPolynomialDiffOp S gaussian x = (-1) ^ k * MvPolynomial.eval x S * gaussian x :=
  scalarPolynomialDiffOp_gaussian_of_harmonic hS hH x

/-- **[BDeSS03c, §4.3]**, p. 15, corrected (see `section_4_3_fourier_product_printed`):
`𝓕ψ 𝓕ψ‾ = (2π)^{p+q} (1/a)^{p+2k} (1/b)^{q+2l} (u + v)ⁿ P_k P_l P̄_l P̄_k (−(u + v))ⁿ e^{−|u|²/a} e^{−|v|²/b}`. -/
theorem section_4_3_fourier_product (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ}
    {M : CliffordPolynomial (p + q)} (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (n : ℕ) (u : Eₚ) :
    cliffordCoordMul (cliffordHat (ψ a b k l M n) u) (cliffordDagger (p + q) (cliffordHat (ψ a b k l M n) u)) =
      (((2 * Real.pi) ^ (p + q) * ((√a ^ (p + 2 * k) * √b ^ (q + 2 * l)) ^ 2)⁻¹ *
        (Real.exp (-blockNormSq (firstBlock p q) (WithLp.ofLp u) / a) *
          Real.exp (-blockNormSq (secondBlock p q) (WithLp.ofLp u) / b)) : ℝ) : ℂ) •
        cliffordC (p + q) (ιₚ (WithLp.ofLp u) ^ n * cliffordPolynomialRealize (p + q) M (WithLp.ofLp u) *
          cliffordConj (cliffordPolynomialRealize (p + q) M (WithLp.ofLp u)) * (-ιₚ (WithLp.ofLp u)) ^ n) :=
  cliffordHat_mul_dagger_biaxialWaveletSchwartz hm ha hb hM n u

/-- **[BDeSS03c, §4.3]**, p. 15: `𝓕ψ 𝓕ψ‾` is real valued if `P_k P̄_k` and `P_l P̄_l` are. -/
theorem section_4_3_real_of {k l : ℕ} (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : CliffordPolynomial p} {Q : CliffordPolynomial q}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule q l) (hQm : PolynomialMonogenic Q)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize p P x * cliffordConj (cliffordPolynomialRealize p P x) = r • 1)
    (hQQ : ∀ y, ∃ r : ℝ, cliffordPolynomialRealize q Q y * cliffordConj (cliffordPolynomialRealize q Q y) = r • 1)
    (n : ℕ) (u : Eₚ) :
    ∃ r : ℝ, cliffordCoordMul (cliffordHat (ψ a b k l (L P * R Q) n) u)
      (cliffordDagger (p + q) (cliffordHat (ψ a b k l (L P * R Q) n) u)) = (r : ℂ) • cliffordC (p + q) 1 :=
  exists_cliffordHat_mul_dagger_polyEmbed hm ha hb hP hPm hQ hQm hPP hQQ n u

/-- **[BDeSS03c, §4.3]**, p. 15: … and only if, for `P_k` even and `P_k, P_l ≠ 0`: `𝓕ψ 𝓕ψ‾` real valued for every `u` forces
`P_k P̄_k` and `P_l P̄_l` real valued. -/
theorem section_4_3_real_only_if {k l : ℕ} (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : CliffordPolynomial p} {Q : CliffordPolynomial q}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule q l) (hQm : PolynomialMonogenic Q)
    (hPe : polyInvolute p P = P)
    (hP0 : ∃ x, cliffordPolynomialRealize p P x ≠ 0) (hQ0 : ∃ y, cliffordPolynomialRealize q Q y ≠ 0) (n : ℕ)
    (h : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat (ψ a b k l (L P * R Q) n) u)
      (cliffordDagger (p + q) (cliffordHat (ψ a b k l (L P * R Q) n) u)) = (r : ℂ) • cliffordC (p + q) 1) :
    (∀ x, ∃ r : ℝ, cliffordPolynomialRealize p P x * cliffordConj (cliffordPolynomialRealize p P x) = r • 1) ∧
      (∀ y, ∃ r : ℝ, cliffordPolynomialRealize q Q y * cliffordConj (cliffordPolynomialRealize q Q y) = r • 1) :=
  real_of_exists_cliffordHat_mul_dagger_polyEmbed hm ha hb hP hPm hQ hQm hPe hP0 hQ0 n h

/-- **[BDeSS03c, §4.3]**, p. 15: the "only if" needs `P_k, P_l ≠ 0`: on `ℝ^{4+1}`, for the even `P_0 = e₁e₂ + e₃e₄`
(`P_0 P̄_0 = 2 − 2e₁e₂e₃e₄`) and `P_l = 0`, `𝓕ψ 𝓕ψ‾ = 0` is real valued. -/
theorem section_4_3_real_only_if_zero :
    ¬ ∀ (P : CliffordPolynomial 4) (Q : CliffordPolynomial 1), P ∈ homogeneousCliffordSubmodule 4 0 →
      PolynomialMonogenic P → Q ∈ homogeneousCliffordSubmodule 1 0 → PolynomialMonogenic Q →
      polyInvolute 4 P = P → polyInvolute 1 Q = Q →
      (∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat (biaxialWaveletSchwartz 4 1 1 1 0 0
          (polyEmbed (Fin.castAddEmb 1) P * polyEmbed (Fin.natAddEmb 4) Q) 0) u)
        (cliffordDagger (4 + 1) (cliffordHat (biaxialWaveletSchwartz 4 1 1 1 0 0
          (polyEmbed (Fin.castAddEmb 1) P * polyEmbed (Fin.natAddEmb 4) Q) 0) u)) = (r : ℂ) • cliffordC (4 + 1) 1) →
      ∀ x, ∃ r : ℝ, cliffordPolynomialRealize 4 P x * cliffordConj (cliffordPolynomialRealize 4 P x) = r • 1 :=
  not_forall_real_of_cliffordHat_zero

/-- **[BDeSS03c, §4.3]**, p. 16, corrected (see `section_4_3_constant_explicit_printed`): for `P_k P̄_k`, `P_l P̄_l` real,
`C_{n,a,b,k,l} = (2π)^{p+q} (1/a)^{p+2k} (1/b)^{q+2l} ∫ |u + v|^{2n}/|u + v|^{p+q} P_k P̄_k P_l P̄_l e^{−|u|²/a}
e^{−|v|²/b} du dv`. -/
theorem section_4_3_constant_explicit (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ}
    {P : CliffordPolynomial p} {Q : CliffordPolynomial q}
    (hP : P ∈ homogeneousCliffordSubmodule p k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule q l) (hQm : PolynomialMonogenic Q)
    {rP : EuclideanPoint p → ℝ} {rQ : EuclideanPoint q → ℝ}
    (hPP : ∀ x, cliffordPolynomialRealize p P x * cliffordConj (cliffordPolynomialRealize p P x) = rP x • 1)
    (hQQ : ∀ y, cliffordPolynomialRealize q Q y * cliffordConj (cliffordPolynomialRealize q Q y) = rQ y • 1) (n : ℕ) :
    cliffordSpinAdmissibility (p + q) (ψ a b k l (L P * R Q) n) =
      (2 * Real.pi) ^ (p + q) * ((√a ^ (p + 2 * k) * √b ^ (q + 2 * l)) ^ 2)⁻¹ *
        ∫ u : Eₚ, ‖u‖ ^ (2 * n) * (fun z => rP (z ∘ Fin.castAddEmb q) * rQ (z ∘ Fin.natAddEmb p)) (WithLp.ofLp u) *
          (Real.exp (-blockNormSq (firstBlock p q) (WithLp.ofLp u) / a) *
            Real.exp (-blockNormSq (secondBlock p q) (WithLp.ofLp u) / b)) / ‖u‖ ^ (p + q) :=
  cliffordSpinAdmissibility_biaxialWaveletSchwartz hm ha hb (polyEmbed_mul_mem hP hPm hQ hQm)
    (realize_polyEmbed_mul_mul_cliffordConj hPP hQQ) n

/-- **[BDeSS03c, §4.3]**, p. 16: `C_{n,a,b,k,l} < ∞` since `(n, k, l) ≠ (0, 0, 0)`. -/
theorem section_4_3_finite (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0) :
    Integrable fun t : Eₚ => ‖cliffordHat (ψ a b k l M n) t‖ ^ 2 / ‖t‖ ^ (p + q) :=
  integrable_biaxialWaveletSchwartz_admissibility hm ha hb hM h

/-- **[BDeSS03c, §4.3]**, p. 15: `C_{n,a,b,k,l}` is positive for `M M̄` real, `M ≠ 0`, `(n, k, l) ≠ (0, 0, 0)`. -/
theorem section_4_3_positive (hm : 0 < p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (hMM : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize (p + q) M x * cliffordConj (cliffordPolynomialRealize (p + q) M x) = r • 1)
    (hM0 : ∃ x, cliffordPolynomialRealize (p + q) M x ≠ 0) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0) :
    0 < cliffordSpinAdmissibility (p + q) (ψ a b k l M n) :=
  cliffordSpinAdmissibility_biaxialWaveletSchwartz_pos hm ha hb hM hMM hM0 h

/-- **[BDeSS03c, §4.3]**, p. 15: the GBCHCWT satisfies the Parseval formula `[F, G] = ⟨f, g⟩` for `M M̄` real,
`M ≠ 0`, `(n, k, l) ≠ (0, 0, 0)`, `p + q ≥ 2`. -/
theorem section_4_3_parseval (hm : 2 ≤ p + q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {M : CliffordPolynomial (p + q)}
    (hM : M ∈ separatelyMonogenicSubmodule (firstBlock p q) (secondBlock p q) k l)
    (hMM : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize (p + q) M x * cliffordConj (cliffordPolynomialRealize (p + q) M x) = r • 1)
    (hM0 : ∃ x, cliffordPolynomialRealize (p + q) M x ≠ 0) {n : ℕ} (h : n ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0) (f g : SchwartzMap Eₚ Vₚ) :
    cliffordSpinWaveletBracket (p + q) (cliffordSpinAdmissibility (p + q) (ψ a b k l M n))
      (cliffordSpinWaveletTransform (ψ a b k l M n) f) (cliffordSpinWaveletTransform (ψ a b k l M n) g) =
        ∫ x, cliffordPairingC (p + q) (f x) (g x) :=
  cliffordSpinWaveletBracket_eq hm (cliffordSpinAdmissible_biaxialWaveletSchwartz (by omega) ha hb hM hMM h)
    (cliffordSpinAdmissibility_biaxialWaveletSchwartz_pos (by omega) ha hb hM hMM hM0 h).ne' f g

end Section4

/-! ## §5: conclusion (pp. 16–17) -/

/-- **[BDeSS03c, §5]**, p. 16: for `a = b = 1` the bi-axial wavelets are the Clifford–Hermite wavelets of [BS00]. -/
theorem section_5_circular {p q : ℕ} (n : ℕ) (z : EuclideanSpace ℝ (Fin (p + q))) :
    biaxialWaveletSchwartz p q 1 1 0 0 1 n z = cliffordC (p + q) (cliffordHermiteWavelet (p + q) n (WithLp.ofLp z)) :=
  biaxialWaveletSchwartz_one_one n z

/-- **[BDeSS03c, §5]**, p. 16: `a = b` is the spherically symmetric case: the weight is `e^{−a|z|²/2}`. -/
theorem section_5_spherical {p q : ℕ} (a : ℝ) (z : EuclideanPoint (p + q)) :
    diagGaussian (biaxialWeights p q a a) z = Real.exp (-(a * euclideanNormSq z) / 2) :=
  diagGaussian_biaxialWeights_self a z

/-- **[BDeSS03c, §5]**, p. 16: for `a ≠ b` the weight generating the wavelets is not spherically symmetric. -/
theorem section_5_not_spherical {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {a b : ℝ} (hab : a ≠ b) :
    ∃ z z' : EuclideanPoint (p + q), euclideanNormSq z = 1 ∧ euclideanNormSq z' = 1 ∧
      diagGaussian (biaxialWeights p q a b) z ≠ diagGaussian (biaxialWeights p q a b) z' :=
  exists_diagGaussian_biaxialWeights_ne hp hq hab

/-! ## Errata -/

/-- **[BDeSS03c, §1]**, p. 3, the Parseval formula on the line as printed, with `C_g = ∫ |ĝ|²/|ξ| dξ`, is false: for
the first Hermite wavelet the integral over `a > 0` is `(C_g/2) ⟨f, g⟩`. -/
theorem section_1_parseval_printed :
    ¬ ∀ f g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1),
      cliffordWaveletBracket (waveletAdmissibilityConst fun x => (hermiteWavelet 1 x : ℂ))
        (cliffordWaveletTransform (hermiteWaveletLine 1) f) (cliffordWaveletTransform (hermiteWaveletLine 1) g) =
        ∫ x, cliffordPairingC 1 (f x) (g x) :=
  not_forall_cliffordWaveletBracket_hermiteWaveletLine_printed le_rfl

/-- **[BDeSS03c, §4.3]**, p. 15, the formula `S_k(∂ₓ) e^{−|x|²/2} = (−1)ᵏ/(2π^{(p−1)/2}) A_{p−1} Γ((p−1)/2) S_k(x)
e^{−|x|²/2}` as printed is false (`p = 3`, `S_0 = 1`, `x = 0`, where it reads `1 = 2`). -/
theorem section_4_3_hobson_printed : ¬ ∀ m : ℕ, 2 ≤ m → ∀ (k : ℕ) (S : MvPolynomial (Fin m) ℝ),
    S.IsHomogeneous k → ScalarHarmonic S → ∀ x : EuclideanPoint m,
      scalarPolynomialDiffOp S gaussian x =
        (-1) ^ k / (2 * π ^ (((m : ℝ) - 1) / 2)) * (sphereMeasure m).real Set.univ *
          Real.Gamma (((m : ℝ) - 1) / 2) * MvPolynomial.eval x S * gaussian x :=
  not_forall_scalarPolynomialDiffOp_gaussian_printed

/-- **[BDeSS03c, §4.3]**, p. 15, the display of `𝓕ψ 𝓕ψ‾` as printed, with `2^{p+q−4} π² (A_{p−1} A_{q−1} Γ((p−1)/2)
Γ((q−1)/2))²` for `(2π)^{p+q}`, is false (`p = q = 3`, `a = b = 1`, `n = k = l = 0`, `u = 0`). -/
theorem section_4_3_fourier_product_printed :
    ¬ ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin (3 + 3))),
      cliffordCoordMul (cliffordHat (biaxialWaveletSchwartz 3 3 a b 0 0 1 n) u)
          (cliffordDagger (3 + 3) (cliffordHat (biaxialWaveletSchwartz 3 3 a b 0 0 1 n) u)) =
        ((printedBiaxialConstant 3 3 * (a⁻¹) ^ 3 * (b⁻¹) ^ 3 *
          diagGaussian (biaxialWeights 3 3 a⁻¹ b⁻¹) (WithLp.ofLp u) ^ 2 : ℝ) : ℂ) •
          cliffordC (3 + 3) (CliffordAlgebra.ι (euclideanQuadraticForm (3 + 3)) (WithLp.ofLp u) ^ n *
            cliffordPolynomialRealize (3 + 3) 1 (WithLp.ofLp u) *
            cliffordConj (cliffordPolynomialRealize (3 + 3) 1 (WithLp.ofLp u)) *
            (-CliffordAlgebra.ι (euclideanQuadraticForm (3 + 3)) (WithLp.ofLp u)) ^ n) :=
  not_forall_cliffordHat_mul_dagger_biaxialWaveletSchwartz_printed

/-- **[BDeSS03c, §4.3]**, p. 16, the display of `C_{n,a,b,k,l}` as printed is false (`p = q = 3`, `a = b = 1`,
`n = 1`, `k = l = 0`). -/
theorem section_4_3_constant_explicit_printed :
    ¬ ∀ (a b : ℝ), 0 < a → 0 < b → ∀ n : ℕ, 0 < n →
      cliffordSpinAdmissibility (3 + 3) (biaxialWaveletSchwartz 3 3 a b 0 0 1 n) =
        printedBiaxialConstant 3 3 * (a⁻¹) ^ 3 * (b⁻¹) ^ 3 *
          ∫ u : EuclideanSpace ℝ (Fin (3 + 3)), ‖u‖ ^ (2 * n) / ‖u‖ ^ (3 + 3) * 1 *
            (Real.exp (-blockNormSq (firstBlock 3 3) (WithLp.ofLp u) / a) *
              Real.exp (-blockNormSq (secondBlock 3 3) (WithLp.ofLp u) / b)) :=
  not_forall_cliffordSpinAdmissibility_biaxialWaveletSchwartz_printed

end CliffordAnalysis.BDeSS03c

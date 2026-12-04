/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordGaussianDerivative
public import CliffordAnalysis.Transform.CliffordGaborUncertainty
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic
public import CliffordAnalysis.Spherical.CliffordHermiteTransformRadial
public import CliffordAnalysis.Spherical.GeneralizedCliffordHermiteExpansion
public import CliffordAnalysis.Spherical.QuaternionHermiteTransform
public import ClassicalAnalysis.Fourier.QuaternionicGabor

/-!
# [BDeSS06e]: Clifford–Hermite and two-dimensional Clifford–Gabor filters for early vision

F. Brackx, N. De Schepper and F. Sommen, "Clifford–Hermite and two-dimensional Clifford–Gabor filters for early
vision," in K. Gürlebeck and C. Könke (eds.), *17th International Conference on the Application of Computer Science
and Mathematics in Architecture and Civil Engineering* (IKM 2006, Weimar, 12–14 July 2006), digital proceedings;
no DOI and no zbMATH record found.  Read in full in the authors' 22-page PDF in the proceedings' format (dated
2006-05-14), whose pages the docstrings give.  §1, pp. 2–3: introduction.  §2, pp. 3–5: Clifford algebra and
analysis, (1)–(4).  §3.1, pp. 5–7: the one-dimensional Hermite filters, (5)–(7), Remark 3.1.  §3.2, pp. 7–8: the
Clifford–Hermite filters, (8)–(11), Remark 3.2.  §4.1, pp. 8–10: complex Gaussian derivative filters, (12).
§4.2, pp. 10–12: their Clifford analysis version, (13), (14), `k_{L²}`.  §5.1, pp. 12–14: one-dimensional complex and
real Gabor filters, (15).  §5.2, pp. 14–15: the quaternionic Gabor filters of Bülow and Sommer, (16), and those of
Ebling and Scheuermann.  §5.3, pp. 15–20: the two-dimensional Clifford–Gabor filters, (17)–(21), Remark 5.1, the
relations to the other Gabor filters, and their localization, (22), (23).  §6, pp. 20–21: Gaussian derivatives and
real Gabor filters.

The setting.  `ℝ_{p,q}` is `SigCliffordAlgebra p q`, `ℝ_{0,m}` is `EuclideanCliffordAlgebra m`, `ℂ_m` the coordinate
space `CliffordCoordVec m`, with the product `cliffordCoordMul`, the Hermitian conjugation `cliffordDagger m` and the
embedding `cliffordC m`; `𝓕` of (2) is the unitary transform `unitaryFourier` on `𝓢(ℝᵐ; ℂ_m)`
(`unitaryFourierIntegral` on functions).  In §3.1, `Hₙ` is `physHermite n`, `V`, `Kₙ`, `dₙ^σ`, `W` and `cₙ(kT)` are
[BDeSS03]'s `hermiteWindow`, `hermiteTransformFunction`, `hermiteFilter`, `hermiteWeight` and `hermiteCoefficient`;
in §3.2 the radial Clifford–Hermite polynomials are `cliffordHermiteRadial m 0 n`, the filters
`cliffordHermiteFilter`, `γₙ` is `cliffordHermiteTransformConst m n 0`.  The Gaussian derivatives `Dₙ` of §4.1 are
`gaussDeriv N a n`, those of §4.2 `cliffordGaussDeriv N a n`, their `L²` norm `cliffordL2Norm`, `A_m` the area
`(sphereMeasure m).real univ`.  `F_cl` of §5.1.1 is `gaborFourier`, the Gabor filters `complexGabor`, `cosGabor`,
`sinGabor` (`u₀` the paper's `u*`) and `complexGaborAngular` (in the angular frequency); the two-dimensional complex
Gabor filter with a symmetric Gaussian is `planeGabor`.  `𝓕_{𝓗^±}` is [BDeSS06]'s `planeCliffordFourier (±1)`, the
Clifford–Gabor filters `h^±(x; y*, σ)` its `cliffordGaborFilter (±1) y* σ`, `P^±` are `idemPlus`, `idemMinus`,
`e₁₂ = bivector12`, `exp(t e₁₂) = planeExp t`, `e₁₂x = quarterTurn x`.  The uncertainties: `(Δ)²` along a unit
vector `v` about `c` is `spreadSq f v c`.

Where the formal statement departs from the paper:

* the expansions (7) and (10) "under very general conditions" are read in `L²`; (7) holds for every localized signal in
  `L²(ℝ)`, while (10) and the expansion of the complete signal (p. 8) fail for `m ≥ 2` (*Errata*); the coefficients
  of a finite expansion and the radial case are stated as [BDeSS03] states them; `K_j†` is the conjugate `K̄_j`, the
  `K_j` being real Clifford-valued;
* the orthogonality of the radial Clifford–Hermite polynomials is stated at the scale `√2/σ` with the weight
  `V(x)² = e^{−|x|²/σ²}` of §3.2 (at `σ = √2` the weight `e^{−|x|²/2}`);
* Remark 3.1: "the maxima of the Hermite functions have all about the same height" makes no precise claim and is not
  stated; "they maximize the uncertainty principle" is read as the value `(2k + 1)/2` of their uncertainty product,
  `1/2` only for `h₀` (the minimum of (22)); "the same functional form" as `𝓕[hₖ] = (−i)ᵏ hₖ`;
* §4.1: "`‖Dₙ‖₁ ≈ σ^{−n}` and `‖Dₙ‖₂ ≈ σ^{−n}`" is read for the amplitude, respectively energy, normalized Gaussian with
  `a = 1/(2σ²)` as `‖Dₙ‖ = c σ^{−n}` with `c` independent of `σ`; "the relative sign … such that the Fourier energy at
  negative frequencies compensates" is stated through the Fourier transforms of the two filters, `(iy)^{2s}(1 − kσy)`
  and `(iy)^{2s−1} i(y − k/σ)` times `𝓕[D₀]`; the criteria 1–5 of [8] are not statements;
* §4.2: the closed forms are stated for `m = 2j` (`j ≥ 1`) and `m = 2j + 1`, with `(n − 1 + m/2)! = (n + j − 1)!` and
  `1·3⋯(2n + m − 2) = ∏_{i < n + j} (2i + 1)`; `k_{L²}` is characterized for `k ≥ 0` by `‖D_{2s}‖₂ = kσ^{∓1}‖D_{2s∓1}‖₂`,
  the norms of the even and odd parts; the ratio `‖Dₙ‖₂/‖D_{n−1}‖₂ = √(n − 1 + m/2)/σ` is stated once for both parities
  of `m`;
* §5.1.2: the transfer function of the sine filter carries the factor `i` (*Errata*);
* §5.2.1: the `N` of (16) is read as the amplitude normalization `N = λ/(2πσ²)`, `λ` the aspect ratio (written `ε` in
  the paper), the one for which `H^q` is the printed Gaussian; the signals are functions on `ℝ × ℝ`;
* §5.2.2 and §5.3.2: the pseudoscalar `e₁₂` of `ℝ_{2,0}` is read as `e₁₂` of `ℝ_{0,2}` (both square to `−1`); the
  Gaussian of `h^e` is the symmetric one of §5.3.2 (so `g(x′) = g(x)`);
* §5.3.3: the uncertainties are taken for Schwartz signals, the Clifford-valued ones in `𝓢(ℝ²; ℂ₂)`; the paper's
  formulas for `Δ` are second moments about `0`, while the text calls `(Δx)²` "the variance": the statement that the
  complex Gabor filters minimize (22) and (23) is read with the spectral spread about the mean frequency `y*` (the
  variance); with the printed formulas the product is `(σ/√2)√(1/(2σ²) + y*²) > 1/2` for `y* ≠ 0`, also stated; for the
  Clifford–Gabor filters the printed equation `∫ y₁² e^{−σ²|y−y*|²}/∫ e^{−σ²|y−y*|²} = 1/(2σ²)` is false (*Errata*);
* §6: the asymptotics of the Hermite polynomials are proved with the remainder `O(s^{−1/4})` uniformly on bounded
  sets of `x`; "`Dₙ ≈ …`" is read as equality up to the constant `κₙ` and the relative remainder `O(s^{−1/4})`;
  "`D₁` can be approximated perfectly by Gabor filters" as: for every `ε > 0` a sine Gabor filter of the same scale is
  within `ε‖D₁‖₂²` of `D₁` in `‖·‖₂²`.

Not stated: the introduction and the historical remarks (pp. 2–3, 18: Heisenberg 1927, Wiener 1925, Gabor 1946), the
modelling remarks on receptive fields, field sizes and orientation selectivity by rotation (p. 6), Remark 3.2's
pointers to the literature beyond what the library proves, the criteria of [8] for `k` (pp. 9–10), the applications of
Gabor filters (p. 13), "we have not succeeded yet in obtaining such a closed form in arbitrary dimension" (p. 16),
Michaelis's numerical fit errors `10%` for `D₂` and `6%` for `D₃` (p. 21, numerical experiments without a stated fit
criterion), and the closing outlook (p. 21).

The section *Errata* states the printed forms that the library refutes (D25): the Fourier transform of the Hermite
filters without `(2π)^{−1/2}` (p. 6); (10) (p. 7) and the expansion of the complete signal (p. 8) "under very general
conditions"; the transfer function of the sine Gabor filter without `i` (p. 14); `(Δy₁)² = 1/(2σ²)` for the
Clifford–Gabor filters (p. 20).

This file is [BDeSS06e]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff
open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS06e

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₂" => CliffordCoordVec 2

/-! ## §2: Clifford algebra and Clifford analysis -/

/-- **[BDeSS06e, §2]**, p. 3: the rules of `ℝ_{p,q}`, `eⱼ² = 1` (`j ≤ p`), `e_{p+j}² = −1`, `eⱼeₖ + eₖeⱼ = 0`
(`j ≠ k`). -/
theorem section_2_rules (p q : ℕ) :
    (∀ a : Fin p, CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.castAdd q a)) *
        CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.castAdd q a)) = 1) ∧
      (∀ b : Fin q, CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.natAdd p b)) *
        CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.natAdd p b)) = -1) ∧
      ∀ i j : Fin (p + q), i ≠ j →
        CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q i) *
            CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q j) +
          CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q j) *
            CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q i) = 0 :=
  sigClifford_rules p q

/-- **[BDeSS06e, §2]**, p. 3: the canonical basis `e_A = e_{j₁} ⋯ e_{jₖ}` of `ℝ_{p,q}`, `A = {j₁ < ⋯ < jₖ}`. -/
theorem section_2_basis {p q : ℕ} (S : Finset (Fin (p + q))) : sigCliffordBasis p q S = sigMonomial p q S :=
  sigCliffordBasis_eq_sigMonomial S

/-- **[BDeSS06e, §2]**, p. 3: the multi-vector structure `λ = ∑ₖ [λ]ₖ`. -/
theorem section_2_multivector {m : ℕ} (a : EuclideanCliffordAlgebra m) :
    ∑ r ∈ Finset.range (m + 1), gradeProj m r a = a :=
  sum_gradeProj a

/-- **[BDeSS06e, §2]**, p. 3: the pseudoscalar of `ℝ_{p,q}` squares to `±1`, `e_M² = (−1)^{m(m−1)/2 + q}`. -/
theorem section_2_pseudoscalar_sq (p q : ℕ) :
    sigPseudoscalar p q * sigPseudoscalar p q = algebraMap ℝ _ ((-1 : ℝ) ^ ((p + q).choose 2 + q)) :=
  sigPseudoscalar_mul_self p q

/-- **[BDeSS06e, §2]**, p. 3: in `ℝ_{0,m}` the pseudoscalar commutes or anti-commutes with the `k`-vectors. -/
theorem section_2_pseudoscalar_commute {m p : ℕ} {v : EuclideanCliffordAlgebra m}
    (hv : ∀ S, (euclideanCliffordBasis m).repr v S ≠ 0 → S.card = p) :
    euclideanPseudoscalar m * v = ((-1 : ℝ) ^ (p * (m - 1))) • (v * euclideanPseudoscalar m) :=
  euclideanPseudoscalar_mul_eq_of_grade hv

/-- **[BDeSS06e, §2]**, p. 3: the multiplication is associative but not commutative. -/
theorem section_2_associative :
    (∀ (m : ℕ) (a b c : EuclideanCliffordAlgebra m), a * b * c = a * (b * c)) ∧
      euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0 = -bivector12 ∧
      euclideanCliffordGenerator (0 : Fin 2) * euclideanCliffordGenerator 1 ≠
        euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0 :=
  clifford_assoc_not_comm

/-- **[BDeSS06e, §2]**, p. 3: a norm algebra, `|λμ| ≤ 2ᵐ|λ||μ|`, `|λ + μ| ≤ |λ| + |μ|`. -/
theorem section_2_norm_mul {m : ℕ} (x y : CliffordCoordVec m) :
    ‖cliffordCoordMul x y‖ ≤ 2 ^ m * ‖x‖ * ‖y‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_cliffordCoordMul_le_and_add_le x y

/-- **[BDeSS06e, §2]**, p. 3: the Hermitian conjugation, `(λμ)† = μ†λ†`. -/
theorem section_2_dagger_mul {m : ℕ} (x y : CliffordCoordVec m) :
    cliffordDagger m (cliffordCoordMul x y) = cliffordCoordMul (cliffordDagger m y) (cliffordDagger m x) :=
  cliffordDagger_mul x y

/-- **[BDeSS06e, §2]**, p. 3: `(μ_A e_A)† = μ_A^c e_A^†`. -/
theorem section_2_dagger_basis {m : ℕ} (c : ℂ) (A : Finset (Fin m)) :
    cliffordDagger m (c • cliffordC m (euclideanCliffordBasis m A)) =
      starRingEnd ℂ c • cliffordC m (cliffordConj (euclideanCliffordBasis m A)) :=
  cliffordDagger_smul_cliffordC c _

/-- **[BDeSS06e, §2]**, p. 3: `eⱼ† = −eⱼ`. -/
theorem section_2_dagger_generator {m : ℕ} (j : Fin m) :
    cliffordDagger m (cliffordC m (euclideanCliffordGenerator j)) = -cliffordC m (euclideanCliffordGenerator j) :=
  cliffordDagger_cliffordC_generator j

/-- **[BDeSS06e, §2]**, p. 4: the Hermitian inner product `(λ, μ) = [λ†μ]₀`. -/
theorem section_2_inner {m : ℕ} (x y : CliffordCoordVec m) :
    inner ℂ x y = cliffordCoordMul (cliffordDagger m x) y ∅ :=
  inner_eq_cliffordDagger_mul x y

/-- **[BDeSS06e, §2]**, p. 4: `|λ|² = [λ†λ]₀ = ∑_A |λ_A|²`. -/
theorem section_2_norm {m : ℕ} (x : CliffordCoordVec m) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul (cliffordDagger m x) x ∅ ∧ ‖x‖ ^ 2 = ∑ A, ‖x A‖ ^ 2 :=
  norm_sq_eq_cliffordDagger_mul_self_eq_sum x

/-- **[BDeSS06e, §2]**, p. 4: the vector variable `x = ∑ eⱼxⱼ`. -/
theorem section_2_vector {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      ∑ i, x i • CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) :=
  ι_eq_sum_smul_generator x

/-- **[BDeSS06e, §2]**, p. 4: `xy = x · y + x ∧ y`, `x · y = −⟨x, y⟩`, `x ∧ y = ½(xy − yx)`. -/
theorem section_2_product {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      (-dotProduct x y) • (1 : EuclideanCliffordAlgebra m) +
        (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y -
          CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  ι_mul_ι_eq_dot_add_wedge x y

/-- **[BDeSS06e, §2]**, p. 4: `x ∧ y = ∑_{i<j} eᵢeⱼ(xᵢyⱼ − xⱼyᵢ)`. -/
theorem section_2_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) • euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDeSS06e, §2]**, p. 4: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSS06e, (1)]**, p. 4: the Dirac operator factorizes the Laplacian, `Δ_m = −∂²`. -/
theorem equation_1 {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSS06e, §2]**, p. 4: by (1), monogenic functions are harmonic. -/
theorem section_2_monogenic_harmonic {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : SmoothMonogenic f) : smoothLaplacian f = 0 :=
  hf.smoothLaplacian_eq_zero

/-- **[BDeSS06e, (2)]**, p. 4: `𝓕[f](y) = (2π)^{−m/2} ∫ exp(−i⟨y, x⟩) f(x) dV(x)`. -/
theorem equation_2 {m : ℕ} (hm : 0 < m) (f : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ f y = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x :=
  (cliffordFourierPlus_toLp hm f).2 y

/-- **[BDeSS06e, §2]**, p. 5: the multiplication rule `𝓕[x f] = i∂_y 𝓕[f]`. -/
theorem section_2_multiplication_rule {m : ℕ} :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).pos =
      Complex.I • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeylFourier m).F) :=
  (schwartzDiracWeylFourier m).F_pos

/-- **[BDeSS06e, (3)]**, p. 5: the differentiation rule `𝓕[∂_x f] = iy 𝓕[f]`. -/
theorem equation_3 {m : ℕ} :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).dirac =
      Complex.I • ((schwartzDiracWeyl m).pos * (schwartzDiracWeylFourier m).F) :=
  (schwartzDiracWeylFourier m).F_dirac

/-- **[BDeSS06e, §2]**, p. 5: the Parseval formula `⟨f, g⟩ = ⟨𝓕[f], 𝓕[g]⟩`, `⟨f, g⟩ = ∫ f† g dV`. -/
theorem section_2_parseval {m : ℕ} (f g : CliffordSchwartz m) :
    ∫ x, cliffordCoordMul (cliffordDagger m (f x)) (g x) =
      ∫ y, cliffordCoordMul (cliffordDagger m (unitaryFourier _ _ f y)) (unitaryFourier _ _ g y) :=
  integral_dagger_mul_unitaryFourier f g

/-- **[BDeSS06e, (4)]**, p. 5: `‖f‖₂ = ‖𝓕[f]‖₂`, `‖f‖₂² = ∫ |f|²`. -/
theorem equation_4 {m : ℕ} (f : CliffordSchwartz m) :
    ∫ y, ‖unitaryFourier _ _ f y‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  integral_norm_sq_unitaryFourier f

/-! ## §3.1: the classical one-dimensional Hermite filters -/

/-- **[BDeSS06e, (5)]**, p. 5: `f(x) = W(x)⁻¹ ∑ₖ f(x) V(x − kT)`. -/
theorem equation_5 (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ) (x : ℝ) :
    L x = (hermiteWeight σ T x)⁻¹ * ∑' k : ℤ, L x * hermiteWindow σ (x - k * T) :=
  eq_hermiteWeight_inv_mul_tsum hσ hT L x

/-- **[BDeSS06e, §3.1]**, p. 6: `W` is the weight function, positive. -/
theorem section_3_1_weight (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) : 0 < hermiteWeight σ T x :=
  hermiteWeight_pos hσ hT x

/-- **[BDeSS06e, §3.1]**, p. 6: the `Kₙ(· − a)` are orthonormal (an orthonormal basis of `L²(ℝ)`). -/
theorem section_3_1_orthonormal (σ : ℝ) (hσ : 0 < σ) (a : ℝ) :
    ⇑(hermiteTransformBasis hσ a) = fun n => hermiteTransformLp σ n a :=
  coe_hermiteTransformBasis hσ a

/-- **[BDeSS06e, (6)]**, p. 6: the Rodrigues formula `Hₙ(x) = (−1)ⁿ e^{x²} dⁿ/dxⁿ e^{−x²}`. -/
theorem equation_6 (n : ℕ) (x : ℝ) :
    physHermite n x = (-1) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y => Real.exp (-y ^ 2)) x :=
  physHermite_eq_iteratedDeriv n x

/-- **[BDeSS06e, (7)]**, p. 6: `V(x − kT) f(x) = ∑ₙ cₙ(kT) Kₙ(x − kT)` in `L²(ℝ)`. -/
theorem equation_7 (σ T : ℝ) (hσ : 0 < σ) (L : ℝ → ℝ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) • hermiteTransformLp σ n (k * T)) (hL.toLp _) :=
  hasSum_hermiteCoefficient_smul_hermiteTransformLp hσ hL

/-- **[BDeSS06e, §3.1]**, p. 6: `cₙ(kT) = (f ∗ dₙ^σ)(kT)`. -/
theorem section_3_1_convolution (σ T : ℝ) (L : ℝ → ℝ) (n : ℕ) (k : ℤ) :
    hermiteCoefficient σ L n (k * T) = convolution L (hermiteFilter σ n) (ContinuousLinearMap.mul ℝ ℝ) volume (k * T) :=
  hermiteCoefficient_eq_convolution σ L n (k * T)

/-- **[BDeSS06e, §3.1]**, p. 6: `dₙ^σ(x) = (−1)ⁿ/√(2ⁿ n!) Hₙ(x/σ) V(x)²`. -/
theorem section_3_1_filter (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = (-1) ^ n / √(2 ^ n * (n.factorial : ℝ)) * (1 / (σ * √π)) *
      physHermite n (x / σ) * Real.exp (-x ^ 2 / σ ^ 2) :=
  hermiteFilter_eq hσ n x

/-- **[BDeSS06e, §3.1]**, p. 6: the Hermite filters are Gaussian derivatives, `dₙ^σ = σⁿ/√(2ⁿ n!) dⁿ/dxⁿ V²`. -/
theorem section_3_1_filter_derivative (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = σ ^ n / √(2 ^ n * (n.factorial : ℝ)) *
      iteratedDeriv n (fun y => 1 / (σ * √π) * Real.exp (-y ^ 2 / σ ^ 2)) x :=
  hermiteFilter_eq_iteratedDeriv hσ n x

/-- **[BDeSS06e, §3.1]**, p. 6, corrected (see `section_3_1_fourier_printed`): the Fourier transform (2) of the
Hermite filter, `𝓕[dₙ^σ](y) = σⁿ/√(2ⁿ n!) (iy)ⁿ (2π)^{−1/2} e^{−σ²y²/4}`, a Gaussian modulated by a monomial. -/
theorem section_3_1_fourier {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (y : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteFilter σ n x : ℂ)) y =
      ((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) * (Complex.I * y) ^ n *
        (((√(2 * π))⁻¹ * Real.exp (-(σ ^ 2 * y ^ 2) / 4) : ℝ) : ℂ) :=
  unitaryFourierIntegral_hermiteFilter hσ n y

/-- **[BDeSS06e, §3.1]**, p. 6: the expansion of the complete signal `f = W⁻¹ ∑ₙ ∑ₖ cₙ(kT) Kₙ(· − kT)` in `L²(ℝ)`,
for `f ∈ L²(ℝ)` with `∑ₖ ‖V(· − kT) f‖₂ < ∞`. -/
theorem section_3_1_expansion (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ) (hL : MemLp L 2 volume)
    (hs : Summable fun k : ℤ => √(∫ x, (hermiteWindow σ (x - k * T) * L x) ^ 2)) :
    HasSum (fun n => ∑' k : ℤ,
        hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _) (hL.toLp L) :=
  hasSum_tsum_hermiteCoefficient_smul_hermitePattern hσ hT hL hs

/-- **[BDeSS06e, §3.1]**, p. 6: the Hermite transform in higher dimension, tensorially. -/
theorem section_3_1_tensorial {m : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume)
    (hs : Summable fun k : Fin m → ℤ => √(∫ x, (hermiteWindowMulti σ (x - hermiteGridPoint T k) * L x) ^ 2)) :
    HasSum (fun α => ∑' k : Fin m → ℤ, hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
        (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _) (hL.toLp L) :=
  hasSum_tsum_hermiteCoefficientMulti_smul_hermitePatternMulti hσ hT hL hs

/-- **[BDeSS06e, Remark 3.1]**, p. 7: the reconstruction functions `Kₙ` are Hermite functions,
`Kₙ(x) = (√π σ)^{−1/2}(2ⁿ n!)^{−1/2} hₙ(x/σ)`. -/
theorem remark_3_1_hermite_functions (σ : ℝ) (n : ℕ) (x : ℝ) :
    hermiteTransformFunction σ n x =
      (√(√π * σ))⁻¹ * (√(2 ^ n * (n.factorial : ℝ)))⁻¹ * hermiteFunction n (x / σ) :=
  ClassicalAnalysis.hermiteTransformFunction_eq σ n x

/-- **[BDeSS06e, Remark 3.1]**, p. 7: the uncertainty product of the Hermite functions, `Δx Δy = (2k + 1)/2`, the
minimum `1/2` of (22) for `h₀` only. -/
theorem remark_3_1_uncertainty (k : ℕ) :
    √(spreadSq (fun x => (hermiteFunction k x : ℂ)) 1 0) *
        √(spreadSq (unitaryFourierIntegral fun x => (hermiteFunction k x : ℂ)) 1 0) = (2 * k + 1) / 2 ∧
      ((2 * k + 1) / 2 = (1 / 2 : ℝ) ↔ k = 0) :=
  sqrt_spreadSq_hermiteFunction k

/-- **[BDeSS06e, Remark 3.1]**, p. 7: the Fourier transform of a Hermite function has its functional form,
`𝓕[hₖ] = (−i)ᵏ hₖ`. -/
theorem remark_3_1_fourier (k : ℕ) (y : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteFunction k x : ℂ)) y = (-Complex.I) ^ k * (hermiteFunction k y : ℂ) :=
  unitaryFourierIntegral_hermiteFunction k y

/-! ## §3.2: the Clifford–Hermite filters -/

/-- **[BDeSS06e, (8)]**, p. 7: `Hₙ(x) = (−1)ⁿ exp(|x|²/2) ∂ⁿ exp(−|x|²/2)`. -/
theorem equation_8 (m n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x =
      ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
        (smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x :=
  cliffordHermiteRadial_zero_eq_rodrigues n x

/-- **[BDeSS06e, §3.2]**, p. 7: the radial Clifford–Hermite polynomials are orthogonal for the exponential weight. -/
theorem section_3_2_orthogonal (m : ℕ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n n' : ℕ) :
    cliffordIntegral (fun x => cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (cliffordHermiteRadial m 0 n ((√2 / σ) • x)) * cliffordHermiteRadial m 0 n' ((√2 / σ) • x))) =
      if n = n' then (σ ^ m / 2 ^ ((m : ℝ) / 2) * cliffordHermiteTransformConst m n 0) •
        (1 : EuclideanCliffordAlgebra m) else 0 :=
  cliffordIntegral_cliffordConj_cliffordHermiteRadial_mul hm hσ n n'

/-- **[BDeSS06e, §3.2]**, p. 7: `Hₙ` is a polynomial of degree `n` in `x` with real coefficients, with only powers
of the parity of `n`. -/
theorem section_3_2_polynomial (N n : ℕ) :
    (hermiteRadial N n).coeff n = 1 ∧ (∀ j, n < j → (hermiteRadial N n).coeff j = 0) ∧
      ∀ j, j % 2 ≠ n % 2 → (hermiteRadial N n).coeff j = 0 :=
  hermiteRadial_degree_parity N n

/-- **[BDeSS06e, §3.2]**, p. 7: `H_{2n}` is scalar valued. -/
theorem section_3_2_scalar {m n : ℕ} (hn : Even n) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordHermiteRadial m 0 n x = algebraMap ℝ (EuclideanCliffordAlgebra m) c :=
  cliffordHermiteRadial_even_eq_algebraMap hn 0 x

/-- **[BDeSS06e, §3.2]**, p. 7: `H_{2n+1}` is vector valued. -/
theorem section_3_2_vector {m n : ℕ} (hn : Odd n) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordHermiteRadial m 0 n x = c • CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermiteRadial_odd_eq_smul hn 0 x

/-- **[BDeSS06e, (9)]**, p. 7: `f(x) = W(x)⁻¹ ∑_{p ∈ P} f(x) V(x − p)`, `W ≠ 0`. -/
theorem equation_9 (m : ℕ) {σ : ℝ} {P : Set (EuclideanPoint m)} (L : EuclideanPoint m → ℝ) {x : EuclideanPoint m}
    (hW : cliffordHermiteWeight σ P x ≠ 0) :
    L x = 1 / cliffordHermiteWeight σ P x * ∑' p : P, L x * cliffordHermiteWindow σ (x - (p : EuclideanPoint m)) :=
  mul_tsum_cliffordHermiteWindow_div L hW

/-- **[BDeSS06e, (10)]**, p. 7, corrected: the coefficients of a finite expansion
`V(x − p) f(x) = ∑_{j ∈ I} a_j K_j†(x − p)` are the `c_j(p)`. -/
theorem equation_10_coefficients (m : ℕ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) {L : EuclideanPoint m → ℝ}
    {p : EuclideanPoint m} (I : Finset ℕ) (a : ℕ → EuclideanCliffordAlgebra m)
    (h : ∀ x, (cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) =
      ∑ j ∈ I, a j * cliffordConj (cliffordHermiteTransformFunction σ j (x - p)))
    {n : ℕ} (hn : n ∈ I) :
    a n = cliffordHermiteCoeff σ L n p :=
  eq_cliffordHermiteCoeff_of_eq_sum hm hσ I a h hn

/-- **[BDeSS06e, (10)]**, p. 7, corrected: for a signal radial about `p`, (10) holds in `L²`. -/
theorem equation_10 (m : ℕ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) {L : EuclideanPoint m → ℝ}
    {p : EuclideanPoint m} {g : ℝ → ℝ} (hg : Measurable g) (hrad : ∀ z, L (p + z) = g (euclideanNorm z))
    (hL : MemLp (fun x => cliffordHermiteWindow σ (x - p) * L x) 2 volume) :
    Tendsto (fun N => ∫ x, ‖cliffordEuclideanCoords m
      ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) -
        ∑ j ∈ Finset.range N, cliffordHermiteCoeff σ L j p *
          cliffordConj (cliffordHermiteTransformFunction σ j (x - p)))‖ ^ 2) atTop (𝓝 0) :=
  tendsto_integral_cliffordHermiteExpansion_of_radial hm hσ hg hrad hL

/-- **[BDeSS06e, §3.2]**, p. 7: `cₙ(p) = (f ∗ dₙ^σ)(p)`. -/
theorem section_3_2_convolution (m : ℕ) (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    cliffordHermiteCoeff σ L n p = cliffordIntegral fun x => L x • cliffordHermiteFilter σ n (p - x) :=
  cliffordHermiteCoeff_eq_integral_filter σ L n p

/-- **[BDeSS06e, (11)]**, p. 8: `dₙ^σ(x) = (−1)ⁿ 2^{m/2}/(σᵐγₙ) Hₙ(√2x/σ) V(x)²`. -/
theorem equation_11 (m : ℕ) (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteFilter σ n x =
      ((-1) ^ n * 2 ^ ((m : ℝ) / 2) / (σ ^ m * cliffordHermiteTransformConst m n 0) *
        Real.exp (-euclideanNormSq x / σ ^ 2)) • cliffordHermiteRadial m 0 n ((√2 / σ) • x) :=
  cliffordHermiteFilter_eq σ n x

/-- **[BDeSS06e, (11)]**, p. 8, the second form: `dₙ^σ(x) = 2^{(m−n)/2} σ^{n−m}/γₙ ∂ⁿ V(x)²`. -/
theorem equation_11_derivative (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteFilter σ n x =
      (2 ^ (((m : ℝ) - n) / 2) * σ ^ ((n : ℝ) - m) / cliffordHermiteTransformConst m n 0) •
        smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • (1 : EuclideanCliffordAlgebra m)) x :=
  cliffordHermiteFilter_eq_iterate_smoothDirac hσ n x

/-- **[BDeSS06e, §3.2]**, p. 8: `γₙ` depends on the parity of `n`: `γ_{2p} = 2^{2p+m/2} p! π^{m/2} Γ(m/2+p)/Γ(m/2)`. -/
theorem section_3_2_gamma_even (m p : ℕ) :
    cliffordHermiteTransformConst m (2 * p) 0 =
      2 ^ (2 * (p : ℝ) + m / 2) * p.factorial * π ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2 + p) /
        Real.Gamma ((m : ℝ) / 2) :=
  cliffordHermiteTransformConst_two_mul_zero p

/-- **[BDeSS06e, §3.2]**, p. 8: `γ_{2p+1} = 2^{2p+m/2+1} p! π^{m/2} Γ(m/2+p+1)/Γ(m/2)`. -/
theorem section_3_2_gamma_odd (m p : ℕ) :
    cliffordHermiteTransformConst m (2 * p + 1) 0 =
      2 ^ (2 * (p : ℝ) + m / 2 + 1) * p.factorial * π ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2 + p + 1) /
        Real.Gamma ((m : ℝ) / 2) :=
  cliffordHermiteTransformConst_two_mul_add_one_zero p

/-- **[BDeSS06e, §3.2]**, p. 8: in spherical co-ordinates `y = ρξ`,
`𝓕[dₙ^σ](y) = (iσ)ⁿ/(γₙ 2^{n/2}) ξⁿ ρⁿ e^{−σ²ρ²/4}`. -/
theorem section_3_2_fourier {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (ρ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ‖ξ‖ = 1) :
    ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x, Complex.exp (-(Complex.I * ⟪x, ρ • ξ⟫)) •
        cliffordC m (cliffordHermiteFilter σ n (WithLp.ofLp x)) =
      ((Complex.I * σ) ^ n / (cliffordHermiteTransformConst m n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
          ((ρ ^ n * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp ξ) ^ n) :=
  unitary_cliffordHermiteFilter_polar hm hσ n ρ hξ

/-- **[BDeSS06e, §3.2]**, p. 8: the Clifford–Hermite filters are polar separable. -/
theorem section_3_2_polar_separable {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ∃ (A : ℝ → ℂ) (B : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m), ∀ ρ : ℝ, ∀ ξ, ‖ξ‖ = 1 →
      ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x, Complex.exp (-(Complex.I * ⟪x, ρ • ξ⟫)) •
        cliffordC m (cliffordHermiteFilter σ n (WithLp.ofLp x)) = A ρ • B ξ :=
  cliffordHermiteFilter_polar_separable hm hσ n

/-- **[BDeSS06e, §3.2]**, p. 8, corrected: combining (9) and (10), wherever (10) holds at every grid point and the
weight is periodic, `f(x) = ∑_p ∑_j c_j(p) Q_j(x − p)`, `Q_j = K_j†/W`. -/
theorem section_3_2_decomposition (m : ℕ) {σ : ℝ} {P : Set (EuclideanPoint m)}
    {L : EuclideanPoint m → ℝ} {x : EuclideanPoint m}
    (h6 : ∀ p ∈ P, HasSum (fun j => euclideanCliffordCoordinateEquiv m
        (cliffordHermiteCoeff σ L j p * cliffordConj (cliffordHermiteTransformFunction σ j (x - p))))
      (euclideanCliffordCoordinateEquiv m ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m))))
    (hW : HasSum (fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint m))) (cliffordHermiteWeight σ P x))
    (hW0 : cliffordHermiteWeight σ P x ≠ 0)
    (hper : ∀ p ∈ P, cliffordHermiteWeight σ P (x - p) = cliffordHermiteWeight σ P x) :
    HasSum (fun p : P => ∑' j, euclideanCliffordCoordinateEquiv m
        (cliffordHermiteCoeff σ L j p * cliffordHermitePattern σ P j (x - (p : EuclideanPoint m))))
      (euclideanCliffordCoordinateEquiv m (L x • (1 : EuclideanCliffordAlgebra m))) :=
  hasSum_cliffordHermiteCoeff_mul_pattern h6 hW hW0 hper

/-- **[BDeSS06e, Remark 3.2 (1)]**, p. 8: the Clifford–Hermite transform in quaternionic analysis: the
`ℍ`-Hermite polynomials `Hₙ(x) = (−1)ⁿ exp(|x|²/2) ∂ⁿ exp(−|x|²/2)` of [BDeSSqh]. -/
theorem remark_3_2_i (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite n x =
      ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
        spaceQuaternionDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : Quaternion ℝ)) x :=
  quaternionHermite_eq_rodrigues n x

/-- **[BDeSS06e, Remark 3.2 (2)]**, p. 8: the generalized Clifford–Hermite transform of [BDeSS03, §7], its
coefficients the convolutions with the generalized filters. -/
theorem remark_3_2_ii (m : ℕ) (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ) (L : EuclideanPoint m → ℝ) (n : ℕ)
    (p : EuclideanPoint m) :
    genCliffordHermiteCoeff σ P k L n p = cliffordIntegral fun x => L x • genCliffordHermiteFilter σ P k n (p - x) :=
  genCliffordHermiteCoeff_eq_integral_filter σ P k L n p

/-- **[BDeSS06e, Remark 3.2 (3)]**, p. 8: the Clifford–Hermite transform and the Clifford–Hermite CWT of
[BDeSS03, §8]: `cₙ^{√2μ}(p) = μ^{−m/2} γₙ⁻¹ \overline{Lₙ(μ, p)}`. -/
theorem remark_3_2_iii (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    cliffordHermiteCoeff (√2 * μ) L n p =
      (μ ^ ((m : ℝ) / 2) * cliffordHermiteTransformConst m n 0)⁻¹ • cliffordConj (cliffordHermiteCWT L n μ p) :=
  cliffordHermiteCoeff_sqrt_two_mul_eq_cliffordConj_cliffordHermiteCWT hμ L n p

/-! ## §4.1: complex Gaussian derivative filters on the line -/

/-- **[BDeSS06e, §4.1]**, p. 9: the amplitude normalization `N₁ = √(a/π)`. -/
theorem section_4_1_amplitude {a : ℝ} (ha : 0 < a) : ∫ x : ℝ, √(a / π) * Real.exp (-a * x ^ 2) = 1 :=
  integral_gauss_amplitude ha

/-- **[BDeSS06e, §4.1]**, p. 9: the energy normalization `N₂ = (2a/π)^{1/4}`. -/
theorem section_4_1_energy {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, ((2 * a / π) ^ (1 / 4 : ℝ) * Real.exp (-a * x ^ 2)) ^ 2 = 1 :=
  integral_gauss_energy ha

/-- **[BDeSS06e, §4.1]**, p. 9: `a = 1/(2σ²)`, `σ` the standard deviation of the amplitude normalized Gaussian. -/
theorem section_4_1_standard {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, x ^ 2 * (√((2 * σ ^ 2)⁻¹ / π) * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2)) = σ ^ 2 :=
  integral_sq_mul_gauss_amplitude hσ

/-- **[BDeSS06e, (12)]**, p. 9: `Dₙ = dⁿ/dxⁿ D₀ = (−1)ⁿ N (√a)ⁿ Hₙ(√a x) e^{−ax²}`. -/
theorem equation_12 {a : ℝ} (ha : 0 ≤ a) (N : ℝ) (n : ℕ) (x : ℝ) :
    gaussDeriv N a n x = (-1) ^ n * N * √a ^ n * physHermite n (√a * x) * Real.exp (-a * x ^ 2) :=
  gaussDeriv_eq ha N n x

/-- **[BDeSS06e, §4.1]**, p. 9: `𝓕[Dₙ](y) = (iy)ⁿ 𝓕[D₀](y) = N/√(2a) (iy)ⁿ e^{−y²/(4a)}`. -/
theorem section_4_1_fourier (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) (y : ℝ) :
    unitaryFourierIntegral (fun x => (gaussDeriv N a n x : ℂ)) y =
      (Complex.I * y) ^ n * ((N / √(2 * a) * Real.exp (-y ^ 2 / (4 * a)) : ℝ) : ℂ) :=
  unitaryFourierIntegral_gaussDeriv N ha n y

/-- **[BDeSS06e, §4.1]**, p. 9: `‖Dₙ‖₁ ≈ σ^{−n}`, for the amplitude normalized Gaussian with `a = 1/(2σ²)`. -/
theorem section_4_1_norm_one (n : ℕ) :
    ∃ c : ℝ, ∀ σ : ℝ, 0 < σ → ∫ x, |gaussDeriv (1 / (√(2 * π) * σ)) (1 / (2 * σ ^ 2)) n x| = c * σ⁻¹ ^ n :=
  integral_abs_gaussDeriv_amplitude n

/-- **[BDeSS06e, §4.1]**, p. 9: `‖Dₙ‖₂ ≈ σ^{−n}`, for the energy normalized Gaussian with `a = 1/(2σ²)`. -/
theorem section_4_1_norm_two (n : ℕ) :
    ∃ c : ℝ, ∀ σ : ℝ, 0 < σ →
      √(∫ x, gaussDeriv ((1 / (π * σ ^ 2)) ^ (1 / 4 : ℝ)) (1 / (2 * σ ^ 2)) n x ^ 2) = c * σ⁻¹ ^ n :=
  sqrt_integral_sq_gaussDeriv_energy n

/-- **[BDeSS06e, §4.1]**, p. 9: the complex Gaussian derivative filter `F = D_{2s} + ikσD_{2s+1}` and its Fourier
transform `(iy)^{2s}(1 − kσy) 𝓕[D₀]`. -/
theorem section_4_1_filter_odd {σ : ℝ} (hσ : 0 < σ) (N k : ℝ) (s : ℕ) (y : ℝ) :
    unitaryFourierIntegral (cgdFilterOdd N σ k s) y =
      (Complex.I * y) ^ (2 * s) * (1 - k * σ * y) *
        unitaryFourierIntegral (fun x => (gaussDeriv N (1 / (2 * σ ^ 2)) 0 x : ℂ)) y :=
  unitaryFourierIntegral_cgdFilterOdd hσ N k s y

/-- **[BDeSS06e, §4.1]**, p. 9: the complex Gaussian derivative filter `F = D_{2s} − ikσ^{−1}D_{2s−1}` and its
Fourier transform `(iy)^{2s−1} i(y − k/σ) 𝓕[D₀]`. -/
theorem section_4_1_filter_even {σ : ℝ} (hσ : 0 < σ) (N k : ℝ) (t : ℕ) (y : ℝ) :
    unitaryFourierIntegral (cgdFilterEven N σ k t) y =
      (Complex.I * y) ^ (2 * t + 1) * (Complex.I * (y - k / σ)) *
        unitaryFourierIntegral (fun x => (gaussDeriv N (1 / (2 * σ ^ 2)) 0 x : ℂ)) y :=
  unitaryFourierIntegral_cgdFilterEven hσ N k t y

/-! ## §4.2: complex Gaussian derivative filters in Clifford analysis -/

/-- **[BDeSS06e, §4.2]**, p. 10: the amplitude normalization `N₁ = (a/π)^{m/2}`. -/
theorem section_4_2_amplitude {m : ℕ} {a : ℝ} (ha : 0 < a) :
    ∫ x : EuclideanSpace ℝ (Fin m), (a / π) ^ ((m : ℝ) / 2) * Real.exp (-a * ‖x‖ ^ 2) = 1 :=
  integral_gauss_amplitude_euclidean ha

/-- **[BDeSS06e, §4.2]**, p. 10: the energy normalization `N₂ = (2a/π)^{m/4}`. -/
theorem section_4_2_energy {m : ℕ} {a : ℝ} (ha : 0 < a) :
    ∫ x : EuclideanSpace ℝ (Fin m), ((2 * a / π) ^ ((m : ℝ) / 4) * Real.exp (-a * ‖x‖ ^ 2)) ^ 2 = 1 :=
  integral_gauss_energy_euclidean ha

/-- **[BDeSS06e, §4.2]**, p. 10: `Dₙ = ∂ⁿ D₀ = (−1)ⁿ N (√(2a))ⁿ Hₙ(√(2a) x) e^{−a|x|²}`. -/
theorem section_4_2_derivatives {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (N : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordGaussDeriv N a n x =
      ((-1) ^ n * N * √(2 * a) ^ n * Real.exp (-a * euclideanNormSq x)) •
        cliffordHermiteRadial m 0 n (√(2 * a) • x) :=
  cliffordGaussDeriv_eq ha N n x

/-- **[BDeSS06e, §4.2]**, p. 10: a derivative of even order is even in `x`, of odd order odd. -/
theorem section_4_2_parity {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (N : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordGaussDeriv N a n (-x) = ((-1 : ℝ) ^ n) • cliffordGaussDeriv N a n x :=
  cliffordGaussDeriv_neg ha N n x

/-- **[BDeSS06e, §4.2]**, p. 11: the derivatives of even order are scalar valued. -/
theorem section_4_2_scalar {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (N : ℝ) {n : ℕ} (hn : Even n) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordGaussDeriv N a n x = algebraMap ℝ (EuclideanCliffordAlgebra m) c :=
  cliffordGaussDeriv_even ha N hn x

/-- **[BDeSS06e, §4.2]**, p. 11: the derivatives of odd order are vector valued. -/
theorem section_4_2_vector {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (N : ℝ) {n : ℕ} (hn : Odd n) (x : EuclideanPoint m) :
    ∃ v : EuclideanPoint m, cliffordGaussDeriv N a n x = CliffordAlgebra.ι (euclideanQuadraticForm m) v :=
  cliffordGaussDeriv_odd ha N hn x

/-- **[BDeSS06e, §4.2]**, p. 11: `𝓕[Dₙ](y) = N (1/√(2a))ᵐ (iy)ⁿ e^{−|y|²/(4a)}`. -/
theorem section_4_2_fourier {m : ℕ} (hm : 0 < m) (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha n) y =
      ((N * (1 / √(2 * a)) ^ m * Real.exp (-‖y‖ ^ 2 / (4 * a)) : ℝ) * Complex.I ^ n : ℂ) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp y) ^ n) :=
  unitaryFourier_cliffordGaussDerivSchwartz hm N ha n y

/-- **[BDeSS06e, §4.2]**, p. 11: by the differentiation rule (3), `𝓕[Dₙ](y) = (iy)ⁿ 𝓕[D₀](y)`. -/
theorem section_4_2_differentiation {m : ℕ} (hm : 0 < m) (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha n) y =
      Complex.I ^ n • cliffordMulC (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp y) ^ n)
        (unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha 0) y) :=
  unitaryFourier_cliffordGaussDerivSchwartz_eq_mul hm N ha n y

/-- **[BDeSS06e, §4.2]**, p. 11: `|𝓕[Dₙ](y)|² = [𝓕[Dₙ]† 𝓕[Dₙ]]₀ = N²(1/(2a))ᵐ e^{−|y|²/(2a)} |y|^{2n}`. -/
theorem section_4_2_fourier_sq {m : ℕ} (hm : 0 < m) (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha n) y‖ ^ 2 =
      N ^ 2 * (1 / (2 * a)) ^ m * Real.exp (-‖y‖ ^ 2 / (2 * a)) * ‖y‖ ^ (2 * n) :=
  norm_unitaryFourier_cliffordGaussDerivSchwartz_sq hm N ha n y

/-- **[BDeSS06e, (13)]**, p. 11: `‖Dₙ‖₂ = ‖𝓕[Dₙ]‖₂ = N (1/(2a))^{m/2} (∫ e^{−|y|²/(2a)} |y|^{2n} dV(y))^{1/2}`. -/
theorem equation_13 {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 ≤ N) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    cliffordL2Norm m (cliffordGaussDeriv N a n) =
        √(∫ y, ‖unitaryFourier _ _ (cliffordGaussDerivSchwartz m N ha n) y‖ ^ 2) ∧
      cliffordL2Norm m (cliffordGaussDeriv N a n) =
        N * (1 / (2 * a)) ^ ((m : ℝ) / 2) *
          √(∫ y : EuclideanSpace ℝ (Fin m), Real.exp (-‖y‖ ^ 2 / (2 * a)) * ‖y‖ ^ (2 * n)) :=
  cliffordL2Norm_gaussDeriv_eq_fourier hm hN ha n

/-- **[BDeSS06e, (13)]**, p. 11, in spherical co-ordinates: `∫ e^{−|y|²/(2a)}|y|^{2n} dV = A_m ∫₀^∞ e^{−ρ²/(2a)}
ρ^{2n+m−1} dρ`, `A_m` the area of `S^{m−1}`. -/
theorem equation_13_spherical {m : ℕ} (hm : 0 < m) (a : ℝ) (n : ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin m), Real.exp (-‖y‖ ^ 2 / (2 * a)) * ‖y‖ ^ (2 * n) =
      (sphereMeasure m).real univ * ∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ ^ 2 / (2 * a)) * ρ ^ (2 * n + m - 1) :=
  integral_gauss_mul_norm_pow_eq_radial hm a n

/-- **[BDeSS06e, §4.2]**, p. 11, the integral of [9] for `ℓ = 2k`:
`∫₀^∞ x^{2k} e^{−αx²} dx = 1·3⋯(2k−1) √π/(2^{k+1} α^{k+1/2})`. -/
theorem section_4_2_table_even {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-α * x ^ 2) =
      oddDoubleFactorial k * √π / (2 ^ (k + 1) * α ^ ((k : ℝ) + 1 / 2)) :=
  integral_Ioi_pow_mul_exp_neg_mul_sq_even hα k

/-- **[BDeSS06e, §4.2]**, p. 11, the integral of [9] for `ℓ = 2k + 1`: `∫₀^∞ x^{2k+1} e^{−αx²} dx = k!/(2α^{k+1})`. -/
theorem section_4_2_table_odd {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * k + 1) * Real.exp (-α * x ^ 2) = k.factorial / (2 * α ^ (k + 1)) :=
  integral_Ioi_pow_mul_exp_neg_mul_sq_odd hα k

/-- **[BDeSS06e, §4.2]**, p. 11: for `m` even, `‖Dₙ‖₂ = N √(A_m (n − 1 + m/2)! 2^{n−m/2−1} a^{n−m/2})`. -/
theorem section_4_2_norm_even {j : ℕ} (hj : 0 < j) {N : ℝ} (hN : 0 ≤ N) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    cliffordL2Norm (2 * j) (cliffordGaussDeriv N a n) =
      N * √((sphereMeasure (2 * j)).real univ * (n + j - 1).factorial * 2 ^ ((n : ℝ) - j - 1) * a ^ ((n : ℝ) - j)) :=
  cliffordL2Norm_gaussDeriv_even hj hN ha n

/-- **[BDeSS06e, §4.2]**, p. 11: for `m` odd, `‖Dₙ‖₂ = N √(A_m 1·3⋯(2n+m−2) √π a^{n−m/2}/2^{m+1/2})`. -/
theorem section_4_2_norm_odd (j : ℕ) {N : ℝ} (hN : 0 ≤ N) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    cliffordL2Norm (2 * j + 1) (cliffordGaussDeriv N a n) =
      N * √((sphereMeasure (2 * j + 1)).real univ * oddDoubleFactorial (n + j) * √π *
        a ^ ((n : ℝ) - ((2 * j + 1 : ℕ) : ℝ) / 2) / 2 ^ (((2 * j + 1 : ℕ) : ℝ) + 1 / 2)) :=
  cliffordL2Norm_gaussDeriv_odd j hN ha n

/-- **[BDeSS06e, (14)]**, p. 11, `m` even: with `a = 1/(2σ²)`, `‖Dₙ‖₂ = N √(A_m (n − 1 + m/2)! σ^{m−2n}/2)`. -/
theorem equation_14_even {j : ℕ} (hj : 0 < j) {N : ℝ} (hN : 0 ≤ N) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    cliffordL2Norm (2 * j) (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) n) =
      N * √((sphereMeasure (2 * j)).real univ * (n + j - 1).factorial * σ ^ (((2 * j : ℕ) : ℝ) - 2 * n) / 2) :=
  cliffordL2Norm_gaussDeriv_even_sigma hj hN hσ n

/-- **[BDeSS06e, (14)]**, p. 11, `m` odd: `‖Dₙ‖₂ = N √(A_m 1·3⋯(2n+m−2) √π σ^{m−2n}/2^{n+m/2+1/2})`. -/
theorem equation_14_odd (j : ℕ) {N : ℝ} (hN : 0 ≤ N) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    cliffordL2Norm (2 * j + 1) (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) n) =
      N * √((sphereMeasure (2 * j + 1)).real univ * oddDoubleFactorial (n + j) * √π *
        σ ^ (((2 * j + 1 : ℕ) : ℝ) - 2 * n) / 2 ^ ((n : ℝ) + ((2 * j + 1 : ℕ) : ℝ) / 2 + 1 / 2)) :=
  cliffordL2Norm_gaussDeriv_odd_sigma j hN hσ n

/-- **[BDeSS06e, §4.2]**, p. 12: the dependence on the order and the amplitude is `σ^{−n}`. -/
theorem section_4_2_dependence {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∃ c : ℝ, ∀ σ : ℝ, 0 < σ →
      cliffordL2Norm m (cliffordGaussDeriv ((1 / (π * σ ^ 2)) ^ ((m : ℝ) / 4)) (1 / (2 * σ ^ 2)) n) = c * σ⁻¹ ^ n :=
  cliffordL2Norm_gaussDeriv_energy hm n

/-- **[BDeSS06e, §4.2]**, p. 12: `‖Dₙ‖₂/‖D_{n−1}‖₂ = √(n − 1 + m/2)/σ`, for `m` even and for `m` odd. -/
theorem section_4_2_ratio {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (n + 1)) =
      √(n + m / 2) / σ * cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) n) :=
  cliffordL2Norm_gaussDeriv_succ hm hN hσ n

/-- **[BDeSS06e, §4.2]**, p. 12: for `F = D_{2s} − ikσ^{−1}D_{2s−1}`, `k_{L²} = √(n − 1 + m/2)`, `n = 2s`. -/
theorem section_4_2_kL2_even {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) (t : ℕ) (k : ℝ) :
    cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 2)) =
        k * σ⁻¹ * cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 1)) ↔
      k = √(((2 * t + 2 : ℕ) : ℝ) - 1 + m / 2) :=
  kL2_even hm hN hσ t k

/-- **[BDeSS06e, §4.2]**, p. 12: for `F = D_{2s} + ikσD_{2s+1}`, `k_{L²} = 1/√(n − 1 + m/2)`, `n = 2s + 1`. -/
theorem section_4_2_kL2_odd {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) (s : ℕ) (k : ℝ) :
    cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (2 * s)) =
        k * σ * cliffordL2Norm m (cliffordGaussDeriv N (1 / (2 * σ ^ 2)) (2 * s + 1)) ↔
      k = 1 / √(((2 * s + 1 : ℕ) : ℝ) - 1 + m / 2) :=
  kL2_odd hm hN hσ s k

/-! ## §5.1: the classical one-dimensional Gabor filters -/

/-- **[BDeSS06e, §5.1.1]**, p. 13: `∫ g = 1` exactly for `N = 1/(√(2π)σ)`, `g` of (15). -/
theorem equation_15 {σ : ℝ} (hσ : 0 < σ) (N : ℝ) :
    ∫ x : ℝ, N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) = 1 ↔ N = 1 / (√(2 * π) * σ) :=
  integral_gaborGauss_eq_one_iff hσ N

/-- **[BDeSS06e, §5.1.1]**, p. 13: `h(x) = g(x) e^{i2πu*x} = g(x) e^{iy*x} = g(x) e^{icx/σ}`, `y* = 2πu*`, `c = y*σ`. -/
theorem section_5_1_1_parameters {σ : ℝ} (hσ : σ ≠ 0) (N u₀ x : ℝ) :
    complexGabor N σ u₀ x = complexGaborAngular N σ (2 * π * u₀) x ∧
      complexGaborAngular N σ (2 * π * u₀) x =
        ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * Complex.exp (((2 * π * u₀ * σ) * x / σ : ℝ) * Complex.I) :=
  complexGabor_eq_angular hσ N u₀ x

/-- **[BDeSS06e, §5.1.1]**, p. 13: the transfer function `H(u) = F_cl[h](u) = Nσ e^{−2π²σ²(u − u*)²}`, which is
`(1/√(2π)) e^{−2π²σ²(u − u*)²}` for the amplitude normalized `N`. -/
theorem section_5_1_1_transfer {σ : ℝ} (hσ : 0 < σ) (N u₀ u : ℝ) :
    gaborFourier (complexGabor N σ u₀) u = ((N * σ * Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2)) : ℝ) : ℂ) :=
  gaborFourier_complexGabor hσ N u₀ u

/-- **[BDeSS06e, §5.1]**, p. 14: the transfer functions in the angular frequency `y = 2πu`. -/
theorem section_5_1_angular {σ : ℝ} (hσ : 0 < σ) (N y₀ y : ℝ) :
    gaborFourier (complexGabor N σ (y₀ / (2 * π))) (y / (2 * π)) =
        ((N * σ * Real.exp (-(σ ^ 2 * (y - y₀) ^ 2 / 2))) : ℝ) ∧
      gaborFourier (fun x => (cosGabor N σ (y₀ / (2 * π)) x : ℂ)) (y / (2 * π)) =
        ((N * σ / 2 * (Real.exp (-(σ ^ 2 * (y + y₀) ^ 2 / 2)) + Real.exp (-(σ ^ 2 * (y - y₀) ^ 2 / 2))) : ℝ) : ℂ) ∧
      gaborFourier (fun x => (sinGabor N σ (y₀ / (2 * π)) x : ℂ)) (y / (2 * π)) =
        Complex.I * ((N * σ / 2 * (Real.exp (-(σ ^ 2 * (y + y₀) ^ 2 / 2)) -
          Real.exp (-(σ ^ 2 * (y - y₀) ^ 2 / 2))) : ℝ) : ℂ) :=
  gaborFourier_angular hσ N y₀ y

/-- **[BDeSS06e, §5.1.1]**, p. 14: Gabor filters are bandpass filters, the energy centered around `u*` in the positive
half of the frequency domain. -/
theorem section_5_1_1_bandpass {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : 0 < N) (u₀ : ℝ) :
    (∀ u, ‖gaborFourier (complexGabor N σ u₀) u‖ ≤ ‖gaborFourier (complexGabor N σ u₀) u₀‖) ∧
      (0 < u₀ → ∀ u, 0 < u → ‖gaborFourier (complexGabor N σ u₀) (-u)‖ < ‖gaborFourier (complexGabor N σ u₀) u‖) :=
  gaborFourier_complexGabor_bandpass hσ hN u₀

/-- **[BDeSS06e, §5.1.2]**, p. 14: the real Gabor filters are the real and imaginary parts of the complex one. -/
theorem section_5_1_2_parts (N σ u₀ x : ℝ) :
    complexGabor N σ u₀ x = (cosGabor N σ u₀ x : ℂ) + (sinGabor N σ u₀ x : ℂ) * Complex.I :=
  complexGabor_eq N σ u₀ x

/-- **[BDeSS06e, §5.1.2]**, p. 14: `h_c(x) = g(x) cos(cx/σ)`, `h_s(x) = g(x) sin(cx/σ)`, `c = y*σ`. -/
theorem section_5_1_2_parameters {σ : ℝ} (hσ : σ ≠ 0) (N u₀ x : ℝ) :
    cosGabor N σ u₀ x = N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.cos ((2 * π * u₀ * σ) * x / σ) ∧
      sinGabor N σ u₀ x = N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin ((2 * π * u₀ * σ) * x / σ) :=
  cosGabor_sinGabor_eq hσ N u₀ x

/-- **[BDeSS06e, §5.1.2]**, p. 14: `H_c(u) = (Nσ/2)(e^{−σ²2π²(u+u*)²} + e^{−σ²2π²(u−u*)²})`. -/
theorem section_5_1_2_cos {σ : ℝ} (hσ : 0 < σ) (N u₀ u : ℝ) :
    gaborFourier (fun x => (cosGabor N σ u₀ x : ℂ)) u =
      ((N * σ / 2 * (Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u + u₀) ^ 2)) +
        Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2))) : ℝ) : ℂ) :=
  gaborFourier_cosGabor hσ N u₀ u

/-- **[BDeSS06e, §5.1.2]**, p. 14, corrected (see `section_5_1_2_sin_printed`):
`H_s(u) = i (Nσ/2)(e^{−σ²2π²(u+u*)²} − e^{−σ²2π²(u−u*)²})`. -/
theorem section_5_1_2_sin {σ : ℝ} (hσ : 0 < σ) (N u₀ u : ℝ) :
    gaborFourier (fun x => (sinGabor N σ u₀ x : ℂ)) u =
      Complex.I * ((N * σ / 2 * (Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u + u₀) ^ 2)) -
        Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2))) : ℝ) : ℂ) :=
  gaborFourier_sinGabor hσ N u₀ u

/-! ## §5.2: two-dimensional Gabor filters of other types -/

/-- **[BDeSS06e, §5.2.1]**, p. 14: `exp(iθ)` in `ℍ`. -/
theorem section_5_2_1_exp_i (θ : ℝ) : quatExpI θ = NormedSpace.exp (θ • (⟨0, 1, 0, 0⟩ : Quaternion ℝ)) :=
  quatExpI_eq_exp θ

/-- **[BDeSS06e, §5.2.1]**, p. 14: `exp(jθ)` in `ℍ`. -/
theorem section_5_2_1_exp_j (θ : ℝ) : quatExpJ θ = NormedSpace.exp (θ • (⟨0, 0, 1, 0⟩ : Quaternion ℝ)) :=
  quatExpJ_eq_exp θ

/-- **[BDeSS06e, §5.2.1]**, p. 15: the quaternionic Gabor filters are shifted Gaussians in the quaternionic
frequency domain, `H^q(u) = exp(−2π²σ²((u₁ − u₁*)² + (u₂ − u₂*)²/λ²))`. -/
theorem section_5_2_1_transfer {σ asp : ℝ} (hσ : 0 < σ) (hasp : 0 < asp) (u₀ u : ℝ × ℝ) :
    quatFourier (quatGabor (asp / (2 * π * σ ^ 2)) σ asp u₀) u =
      ((Real.exp (-(2 * π ^ 2 * σ ^ 2 * ((u.1 - u₀.1) ^ 2 + (u.2 - u₀.2) ^ 2 / asp ^ 2))) : ℝ) : Quaternion ℝ) :=
  quatFourier_quatGabor hσ hasp u₀ u

/-- **[BDeSS06e, §5.2.2]**, p. 15: the pseudoscalars `e₁₂ ∈ ℝ_{2,0}`, `e₁₂₃ ∈ ℝ_{3,0}` of the Ebling–Scheuermann
kernels square to `−1`, as `e₁₂ ∈ ℝ_{0,2}`, and `e₁₂₃` is central. -/
theorem section_5_2_2_pseudoscalars :
    sigPseudoscalar 2 0 * sigPseudoscalar 2 0 = -1 ∧ sigPseudoscalar 3 0 * sigPseudoscalar 3 0 = -1 ∧
      bivector12 * bivector12 = -1 ∧ sigPseudoscalar 3 0 ∈ Subalgebra.center ℝ (SigCliffordAlgebra 3 0) :=
  eblingScheuermann_pseudoscalars

/-- **[BDeSS06e, §5.2.2]**, p. 15: the two-dimensional Clifford–Fourier transform of Ebling and Scheuermann. -/
theorem section_5_2_2_transform {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : E2 → ℂ₂) (y : E2) :
    eblingScheuermannFourier f y = (2 * π) • planeCliffordFourier σ f (σ • quarterTurn y) :=
  eblingScheuermannFourier_eq hσ f y

/-! ## §5.3.1: the two-dimensional Clifford–Gabor filters -/

/-- **[BDeSS06e, §5.3.1]**, p. 15: `𝓕 = exp(−iπ/2 𝓗)`, `𝓗 = ½(−Δ + r² − m)`. -/
theorem section_5_3_1_exp {m : ℕ} (hm : 0 < m) : fourierL2 m = oscillatorExp hm :=
  fourierL2_eq_oscillatorExp hm

/-- **[BDeSS06e, §5.3.1]**, p. 15: the operator exponential as the series `∑ₖ (1/k!)(−iπ/2)ᵏ 𝓗ᵏ`. -/
theorem section_5_3_1_series {m : ℕ} (hm : 0 < m) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    HasSum (fun n : ℕ => ((-(Complex.I * ((π / 2 : ℝ) : ℂ))) ^ n / n.factorial : ℂ) •
      ((schwartzDiracWeyl m).oscillator ^ n) f) (unitaryFourier _ _ f) :=
  hasSum_oscillator_unitaryFourier hm hf

/-- **[BDeSS06e, §5.3.1]**, p. 15: the pair `𝓕_{𝓗^±}` has the standard Fourier transform as its average. -/
theorem section_5_3_1_average {m : ℕ} (hm : 0 < m) (σ : ℝ) :
    (cliffordSpectralExp hm (fun i => oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 4)).comp
      (cliffordSpectralExp hm (fun i => oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 4)) =
        fourierL2 m ∧
    (cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 4)).comp
      (cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 4)) =
      cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 2) :=
  cliffordSpectralExp_sqrt hm σ

/-- **[BDeSS06e, §5.3.1]**, p. 16: the closed form `𝓕_{𝓗^±}[f](y) = (1/2π) ∫ exp(±(y ∧ x)) f(x) dV(x)`. -/
theorem section_5_3_1_closed_form {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2) :
    (∀ x y : E2, HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ * (-(Complex.I * ((σ * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((1 : ℝ) * ⟪x, y⟫))) • cliffordC 2 1)) y)
        (cliffordC 2 (planeExp (σ * wedge12 y x)))) ∧
      ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = (fun y => (2 * π)⁻¹ • ∫ x,
          cliffordMulC (planeExp (σ * wedge12 y x)) (φ x)) ∧
        planeCliffordFourierL2 σ (φ.toLp 2) = ψ.toLp 2 :=
  planeCliffordFourierL2_integral_representation hσ φ

/-- **[BDeSS06e, §5.3.1]**, p. 16: the closed form generalizes the `L¹` results ([BDeSS06, Theorem 5.1]). -/
theorem section_5_3_1_L1 {f : E2 → ℂ₂} (hf : Integrable f) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    MemLp (planeCliffordFourier σ f) ⊤ volume ∧ Continuous (planeCliffordFourier σ f) ∧
      Tendsto (planeCliffordFourier σ f) (cocompact E2) (𝓝 0) ∧
      ∀ y, ‖planeCliffordFourier σ f y‖ ≤ 4 / π * ∫ x, ‖f x‖ :=
  planeCliffordFourier_integrable hf hσ

/-- **[BDeSS06e, §5.3.1]**, p. 16: … and the `L²` results: `𝓕_{𝓗^±}` is unitary on `L²(ℝ²; ℂ₂)`. -/
theorem section_5_3_1_L2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    planeCliffordFourierL2 σ ∈ unitary (ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2) :=
  planeCliffordFourierL2_mem_unitary hσ

/-- **[BDeSS06e, (17)]**, p. 16: `h^±(x) = g(x) cos(x₁y₂* − x₂y₁*) ± e₁₂ g(x) sin(x₁y₂* − x₂y₁*)`, a parabivector. -/
theorem equation_17 {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ : E2) (τ : ℝ) (z : E2) :
    cliffordGaborFilter s y₀ τ z =
      ((gaussDensityPlane τ z * Real.cos (z 0 * y₀ 1 - z 1 * y₀ 0) : ℝ) : ℂ) • cliffordC 2 1 +
        ((s * gaussDensityPlane τ z * Real.sin (z 0 * y₀ 1 - z 1 * y₀ 0) : ℝ) : ℂ) • cliffordC 2 bivector12 :=
  cliffordGaborFilter_eq_cos_sin hs y₀ τ z

/-- **[BDeSS06e, §5.3.1]**, p. 16: both filters `𝒢^±` have the transfer function
`H^±(y) = 𝓕_{𝓗^±}[h^±](y) = (1/2π) exp(−σ²/2 |y − y*|²)`. -/
theorem section_5_3_1_transfer {τ : ℝ} (hτ : τ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ y : E2) :
    planeCliffordFourier s (cliffordGaborFilter s y₀ τ) y =
      (((2 * π)⁻¹ * Real.exp (-(τ ^ 2 / 2 * ‖y - y₀‖ ^ 2)) : ℝ) : ℂ) • cliffordC 2 1 :=
  planeCliffordFourier_cliffordGaborFilter hτ hs y₀ y

/-- **[BDeSS06e, §5.3.1]**, p. 16: the Clifford–Gabor filters are bandpass filters. -/
theorem section_5_3_1_bandpass {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ y : E2) :
    ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y‖ ≤ ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y₀‖ ∧
      ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y₀‖ = (2 * π)⁻¹ :=
  norm_planeCliffordFourier_cliffordGaborFilter_le hσ hs y₀ y

/-! ## §5.3.2: relationship with other Gabor filters -/

/-- **[BDeSS06e, (18)]**, p. 16: `P^+ + P^− = 1`, `P^+P^− = P^−P^+ = 0`, `(P^±)² = P^±`, and `P^±` are self-adjoint. -/
theorem equation_18 :
    idemPlus + idemMinus = cliffordC 2 1 ∧ cliffordCoordMul idemPlus idemPlus = idemPlus ∧
      cliffordCoordMul idemMinus idemMinus = idemMinus ∧
      cliffordCoordMul idemPlus idemMinus = 0 ∧ cliffordCoordMul idemMinus idemPlus = 0 ∧
      cliffordDagger 2 idemPlus = idemPlus ∧ cliffordDagger 2 idemMinus = idemMinus :=
  idem_relations

/-- **[BDeSS06e, §5.3.2]**, p. 16: `P^±` are orthogonal: `|P^+a + P^−b|² = |P^+a|² + |P^−b|²`. -/
theorem section_5_3_2_orthogonal (a b : ℂ₂) :
    ‖cliffordCoordMul idemPlus a + cliffordCoordMul idemMinus b‖ ^ 2 =
      ‖cliffordCoordMul idemPlus a‖ ^ 2 + ‖cliffordCoordMul idemMinus b‖ ^ 2 :=
  norm_idemPlus_add_idemMinus_sq a b

/-- **[BDeSS06e, (19)]**, p. 17: `P^+ i = P^+(−e₁₂) = (−e₁₂)P^+`, `P^− i = P^− e₁₂ = e₁₂ P^−`. -/
theorem equation_19 :
    cliffordCoordMul idemPlus (Complex.I • cliffordC 2 bivector12) = idemPlus ∧
      cliffordCoordMul idemPlus (Complex.I • cliffordC 2 1) = cliffordCoordMul idemPlus (-cliffordC 2 bivector12) ∧
      cliffordCoordMul idemPlus (-cliffordC 2 bivector12) = cliffordCoordMul (-cliffordC 2 bivector12) idemPlus ∧
      cliffordCoordMul idemMinus (Complex.I • cliffordC 2 bivector12) = -idemMinus ∧
      cliffordCoordMul idemMinus (Complex.I • cliffordC 2 1) = cliffordCoordMul idemMinus (cliffordC 2 bivector12) ∧
      cliffordCoordMul idemMinus (cliffordC 2 bivector12) = cliffordCoordMul (cliffordC 2 bivector12) idemMinus :=
  idem_bivector12

/-- **[BDeSS06e, (20)]**, p. 17: `h^+(x) = g(x) P^+ exp(e₁₂ t) + g(x) P^− exp(e₁₂ t)`. -/
theorem equation_20 (s : ℝ) (y₀ : E2) (σ : ℝ) (x : E2) :
    cliffordGaborFilter s y₀ σ x =
      cliffordCoordMul idemPlus (cliffordGaborFilter s y₀ σ x) + cliffordCoordMul idemMinus (cliffordGaborFilter s y₀ σ x) :=
  cliffordGaborFilter_eq_idem s y₀ σ x

/-- **[BDeSS06e, §5.3.2]**, p. 17, the series step: `P^+(e₁₂)ᵏ = P^+(−i)ᵏ`, `P^−(e₁₂)ᵏ = P^− iᵏ`. -/
theorem section_5_3_2_powers (k : ℕ) :
    cliffordCoordMul idemPlus (Complex.I ^ k • cliffordC 2 (bivector12 ^ k)) = idemPlus ∧
      cliffordCoordMul idemPlus (cliffordC 2 (bivector12 ^ k)) = (-Complex.I) ^ k • idemPlus ∧
      cliffordCoordMul idemMinus (Complex.I ^ k • cliffordC 2 (bivector12 ^ k)) = (-1 : ℂ) ^ k • idemMinus ∧
      cliffordCoordMul idemMinus (cliffordC 2 (bivector12 ^ k)) = Complex.I ^ k • idemMinus :=
  idem_bivector12_pow k

/-- **[BDeSS06e, §5.3.2]**, p. 17: `P^+ exp(e₁₂ t) = P^+ exp(−it)`, `P^− exp(e₁₂ t) = P^− exp(it)`. -/
theorem section_5_3_2_series (t : ℝ) :
    cliffordCoordMul idemPlus (cliffordC 2 (planeExp t)) = Complex.exp (-(Complex.I * t)) • idemPlus ∧
      cliffordCoordMul idemMinus (cliffordC 2 (planeExp t)) = Complex.exp (Complex.I * t) • idemMinus :=
  idem_planeExp t

/-- **[BDeSS06e, (21)]**, p. 17: `h^+(x) = P^+ h(x₂, −x₁) + P^− h(−x₂, x₁) = P^+ h(−e₁₂x) + P^− h(e₁₂x)`. -/
theorem equation_21 (σ : ℝ) (y₀ x : E2) :
    cliffordGaborFilter 1 y₀ σ x =
      cliffordCoordMul idemPlus (planeGabor σ y₀ (-quarterTurn x) • cliffordC 2 1) +
        cliffordCoordMul idemMinus (planeGabor σ y₀ (quarterTurn x) • cliffordC 2 1) :=
  cliffordGaborFilter_plus_eq_planeGabor σ y₀ x

/-- **[BDeSS06e, §5.3.2]**, p. 17: `h^−(x) = P^+ h(e₁₂x) + P^− h(−e₁₂x)`. -/
theorem section_5_3_2_minus (σ : ℝ) (y₀ x : E2) :
    cliffordGaborFilter (-1) y₀ σ x =
      cliffordCoordMul idemPlus (planeGabor σ y₀ (quarterTurn x) • cliffordC 2 1) +
        cliffordCoordMul idemMinus (planeGabor σ y₀ (-quarterTurn x) • cliffordC 2 1) :=
  cliffordGaborFilter_minus_eq_planeGabor σ y₀ x

/-- **[BDeSS06e, §5.3.2]**, p. 17: `e₁₂x = (−x₂, x₁)`. -/
theorem section_5_3_2_e12 (y : E2) :
    bivector12 * CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp y) =
      CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp (quarterTurn y)) :=
  bivector12_mul_ι y

/-- **[BDeSS06e, Remark 5.1]**, p. 17: `x ↦ e₁₂x` and `x ↦ −e₁₂x` are the anti-clockwise and the clockwise
rotation over a right angle. -/
theorem remark_5_1 (x : E2) :
    rotationPlane (π / 2) x = quarterTurn x ∧ rotationPlane (-(π / 2)) x = -quarterTurn x :=
  remark_quarterTurn x

/-- **[BDeSS06e, §5.3.2]**, p. 17: `h^+(x) = P^+ h^{−y₂*}(x₁) h^{y₁*}(x₂) + P^− h^{y₂*}(x₁) h^{−y₁*}(x₂)`, and the
similar result for `h^−`. -/
theorem section_5_3_2_one_dimensional {σ : ℝ} (hσ : 0 < σ) (y₀ x : E2) :
    cliffordGaborFilter 1 y₀ σ x =
        cliffordCoordMul idemPlus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 0) (x 1)) • cliffordC 2 1) +
        cliffordCoordMul idemMinus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 0) (x 1)) • cliffordC 2 1) ∧
      cliffordGaborFilter (-1) y₀ σ x =
        cliffordCoordMul idemPlus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 0) (x 1)) • cliffordC 2 1) +
        cliffordCoordMul idemMinus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 0) (x 1)) • cliffordC 2 1) :=
  cliffordGaborFilter_eq_prod hσ y₀ x

/-- **[BDeSS06e, §5.3.2]**, p. 18: `h^e(x) = g(x) exp(e₁₂(y₁*x₁ + y₂*x₂)) = h^±(±x₂, ∓x₁) = h^±(∓e₁₂x)`. -/
theorem section_5_3_2_ebling (σ : ℝ) (y₀ x : E2) :
    ((gaussDensityPlane σ x : ℝ) : ℂ) • cliffordC 2 (planeExp ⟪y₀, x⟫) = cliffordGaborFilter 1 y₀ σ (-quarterTurn x) ∧
      ((gaussDensityPlane σ x : ℝ) : ℂ) • cliffordC 2 (planeExp ⟪y₀, x⟫) =
        cliffordGaborFilter (-1) y₀ σ (quarterTurn x) :=
  eblingScheuermannGabor_eq σ y₀ x

/-! ## §5.3.3: localization in the spatial and in the frequency domain -/

/-- **[BDeSS06e, (22)]**, p. 18: the uncertainty principle `Δx Δy ≥ 1/2` for a one-dimensional complex signal. -/
theorem equation_22 (f : SchwartzMap ℝ ℂ) (hf : f ≠ 0) :
    1 / 2 ≤ √(spreadSq f 1 0) * √(spreadSq (unitaryFourier ℝ ℂ f) 1 0) :=
  half_le_sqrt_spreadSq_mul f hf (by simp)

/-- **[BDeSS06e, §5.3.3]**, p. 18: the spreads of the complex Gabor filter, `Δx² = σ²/2`, the mean frequency `y*`,
`Δy² = 1/(2σ²)` about it and `1/(2σ²) + y*²` about `0`. -/
theorem section_5_3_3_gabor_spreads {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : N ≠ 0) (y₀ : ℝ) :
    spreadSq (complexGaborAngular N σ y₀) 1 0 = σ ^ 2 / 2 ∧
      (∫ y, y * ‖unitaryFourierIntegral (complexGaborAngular N σ y₀) y‖ ^ 2) /
          ∫ y, ‖unitaryFourierIntegral (complexGaborAngular N σ y₀) y‖ ^ 2 = y₀ ∧
      spreadSq (unitaryFourierIntegral (complexGaborAngular N σ y₀)) 1 y₀ = 1 / (2 * σ ^ 2) ∧
      spreadSq (unitaryFourierIntegral (complexGaborAngular N σ y₀)) 1 0 = 1 / (2 * σ ^ 2) + y₀ ^ 2 :=
  spreadSq_complexGaborAngular hσ hN y₀

/-- **[BDeSS06e, §5.3.3]**, p. 18: the complex Gabor filters minimize (22), `Δx Δy = 1/2` (the spectral spread about
the mean); with the spread about `0` the product exceeds `1/2` for `y* ≠ 0`. -/
theorem section_5_3_3_gabor {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : N ≠ 0) (y₀ : ℝ) :
    √(spreadSq (complexGaborAngular N σ y₀) 1 0) * √(spreadSq (unitaryFourierIntegral (complexGaborAngular N σ y₀)) 1 y₀) =
        1 / 2 ∧
      (y₀ ≠ 0 → 1 / 2 < √(spreadSq (complexGaborAngular N σ y₀) 1 0) *
        √(spreadSq (unitaryFourierIntegral (complexGaborAngular N σ y₀)) 1 0)) :=
  complexGaborAngular_joint_localization hσ hN y₀

/-- **[BDeSS06e, (23)]**, p. 18: Daugman's relation `Δx₁ Δx₂ Δy₁ Δy₂ ≥ 1/4`. -/
theorem equation_23 (f : SchwartzMap E2 ℂ) (hf : f ≠ 0) :
    1 / 4 ≤ √(spreadSq f (EuclideanSpace.single 0 1) 0) * √(spreadSq f (EuclideanSpace.single 1 1) 0) *
      √(spreadSq (unitaryFourier _ ℂ f) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (unitaryFourier _ ℂ f) (EuclideanSpace.single 1 1) 0) :=
  quarter_le_sqrt_spreadSq_plane f hf

/-- **[BDeSS06e, §5.3.3]**, p. 19: two-dimensional complex Gabor filters achieve the minimum product
`Δx₁ Δx₂ Δy₁ Δy₂ = 1/4`. -/
theorem section_5_3_3_gabor_plane {σ : ℝ} (hσ : σ ≠ 0) (y₀ : E2) :
    √(spreadSq (planeGabor σ y₀) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (planeGabor σ y₀) (EuclideanSpace.single 1 1) 0) *
        √(spreadSq (unitaryFourierIntegral (planeGabor σ y₀)) (EuclideanSpace.single 0 1) (y₀ 0)) *
        √(spreadSq (unitaryFourierIntegral (planeGabor σ y₀)) (EuclideanSpace.single 1 1) (y₀ 1)) = 1 / 4 :=
  planeGabor_joint_localization hσ y₀

/-- **[BDeSS06e, §5.3.3]**, p. 19: the energy distribution of a `ℂ₂`-valued signal,
`|f|² = [f f†]₀ = |f₀|² + |f₁|² + |f₂|² + |f₁₂|²`. -/
theorem section_5_3_3_energy (v : ℂ₂) : ((‖v‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul v (cliffordDagger 2 v) ∅ :=
  norm_sq_eq_mul_dagger v

/-- **[BDeSS06e, §5.3.3]**, p. 19: the uncertainty relation for `ℂ₂`-valued signals, the spectral spreads taken with
`𝓕_{𝓗^±}`, is Daugman's (23). -/
theorem section_5_3_3_clifford {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz 2) (hf : f ≠ 0) :
    1 / 4 ≤ √(spreadSq (⇑f) (EuclideanSpace.single 0 1) 0) * √(spreadSq (⇑f) (EuclideanSpace.single 1 1) 0) *
      √(spreadSq (planeCliffordFourier σ f) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (planeCliffordFourier σ f) (EuclideanSpace.single 1 1) 0) :=
  quarter_le_sqrt_spreadSq_planeCliffordFourier hσ f hf

/-- **[BDeSS06e, §5.3.3]**, p. 19: `exp(±(x ∧ y*))† = exp(∓(x ∧ y*))`. -/
theorem section_5_3_3_dagger (t : ℝ) : cliffordDagger 2 (cliffordC 2 (planeExp t)) = cliffordC 2 (planeExp (-t)) :=
  cliffordDagger_cliffordC_planeExp t

/-- **[BDeSS06e, §5.3.3]**, p. 19: `[h^±(h^±)†]₀ = [g²]₀`. -/
theorem section_5_3_3_gabor_energy {s : ℝ} (y₀ : E2) (σ : ℝ) (x : E2) :
    cliffordCoordMul (cliffordGaborFilter s y₀ σ x) (cliffordDagger 2 (cliffordGaborFilter s y₀ σ x)) =
      ((gaussDensityPlane σ x ^ 2 : ℝ) : ℂ) • cliffordC 2 1 :=
  cliffordGaborFilter_mul_dagger y₀ σ x

/-- **[BDeSS06e, §5.3.3]**, p. 19: `|h^±(x)|² = e^{−|x|²/σ²}/(4π²σ⁴)`. -/
theorem section_5_3_3_gabor_norm {s : ℝ} (y₀ : E2) (σ : ℝ) (x : E2) :
    ‖cliffordGaborFilter s y₀ σ x‖ ^ 2 = gaussDensityPlane σ x ^ 2 ∧
      gaussDensityPlane σ x ^ 2 = (4 * π ^ 2 * σ ^ 4)⁻¹ * Real.exp (-‖x‖ ^ 2 / σ ^ 2) :=
  norm_cliffordGaborFilter_sq y₀ σ x

/-- **[BDeSS06e, §5.3.3]**, p. 20: `|𝓕_{𝓗^±}[h^±](y)|² = e^{−σ²|y−y*|²}/(4π²)`. -/
theorem section_5_3_3_fourier_sq {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ y : E2) :
    ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y‖ ^ 2 =
      ((2 * π)⁻¹) ^ 2 * Real.exp (-(σ ^ 2) * ‖y - y₀‖ ^ 2) :=
  norm_planeCliffordFourier_cliffordGaborFilter_sq hσ hs y₀ y

/-- **[BDeSS06e, §5.3.3]**, pp. 19–20, corrected (see `section_5_3_3_spreads_printed`): for `𝒢^±`, `(Δxⱼ)² = σ²/2`;
the mean frequency is `yⱼ*`, `(Δyⱼ)² = 1/(2σ²)` about it and `1/(2σ²) + yⱼ*²` about `0`. -/
theorem section_5_3_3_spreads {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ : E2) (j : Fin 2) :
    spreadSq (cliffordGaborFilter s y₀ σ) (EuclideanSpace.single j 1) 0 = σ ^ 2 / 2 ∧
      (∫ y, y j * ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y‖ ^ 2) /
          (∫ y, ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y‖ ^ 2) = y₀ j ∧
      spreadSq (planeCliffordFourier s (cliffordGaborFilter s y₀ σ)) (EuclideanSpace.single j 1) (y₀ j) =
        1 / (2 * σ ^ 2) ∧
      spreadSq (planeCliffordFourier s (cliffordGaborFilter s y₀ σ)) (EuclideanSpace.single j 1) 0 =
        1 / (2 * σ ^ 2) + y₀ j ^ 2 :=
  spreadSq_cliffordGaborFilter hσ hs y₀ j

/-- **[BDeSS06e, §5.3.3]**, p. 20, corrected: the Clifford–Gabor filters are jointly optimally localized,
`Δx₁ Δx₂ Δy₁ Δy₂ = 1/4` with the spectral spreads about the means. -/
theorem section_5_3_3_joint {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ : E2) :
    √(spreadSq (cliffordGaborFilter s y₀ σ) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (cliffordGaborFilter s y₀ σ) (EuclideanSpace.single 1 1) 0) *
        √(spreadSq (planeCliffordFourier s (cliffordGaborFilter s y₀ σ)) (EuclideanSpace.single 0 1) (y₀ 0)) *
        √(spreadSq (planeCliffordFourier s (cliffordGaborFilter s y₀ σ)) (EuclideanSpace.single 1 1) (y₀ 1)) =
      1 / 4 :=
  cliffordGaborFilter_joint_localization hσ hs y₀

/-! ## §6: derivatives of Gaussians and Gabor filters -/

/-- **[BDeSS06e, §6]**, p. 20: with `a = 1/σ_h²`, `Dₙ(x) = (−1)ⁿ N σ_h^{−n} Hₙ(x/σ_h) e^{−x²/σ_h²}`. -/
theorem section_6_derivatives {σ : ℝ} (hσ : 0 < σ) (N : ℝ) (n : ℕ) (x : ℝ) :
    gaussDeriv N (1 / σ ^ 2) n x = (-1) ^ n * N * σ⁻¹ ^ n * physHermite n (x / σ) * Real.exp (-x ^ 2 / σ ^ 2) :=
  gaussDeriv_inv_sq hσ N n x

/-- **[BDeSS06e, §6]**, p. 20: they coincide, up to a constant, with the Hermite filters of §3.1. -/
theorem section_6_hermite_filters {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = σ ^ n / √(2 ^ n * (n.factorial : ℝ)) * gaussDeriv (1 / (σ * √π)) (1 / σ ^ 2) n x :=
  hermiteFilter_eq_gaussDeriv hσ n x

/-- **[BDeSS06e, §6]**, p. 20 ([23]): `H_{2s}(x) = (−1)ˢ 2ˢ (2s−1)!! e^{x²/2} [cos(√(4s+1) x) + O(s^{−1/4})]`. -/
theorem section_6_hermite_even {X : ℝ} (hX : 0 ≤ X) :
    ∃ C, ∀ s : ℕ, 1 ≤ s → ∀ x : ℝ, |x| ≤ X →
      |physHermite (2 * s) x -
          (-1) ^ s * 2 ^ s * oddDoubleFactorial s * Real.exp (x ^ 2 / 2) * Real.cos (√(4 * s + 1) * x)| ≤
        C * (s : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ s * oddDoubleFactorial s * Real.exp (x ^ 2 / 2)) :=
  abs_physHermite_two_mul_sub_le hX

/-- **[BDeSS06e, §6]**, p. 20 ([23]):
`H_{2s+1}(x) = (−1)ˢ 2^{s+1/2} (2s−1)!! √(2s+1) e^{x²/2} [sin(√(4s+3) x) + O(s^{−1/4})]`. -/
theorem section_6_hermite_odd {X : ℝ} (hX : 0 ≤ X) :
    ∃ C, ∀ s : ℕ, 1 ≤ s → ∀ x : ℝ, |x| ≤ X →
      |physHermite (2 * s + 1) x -
          (-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1) * Real.exp (x ^ 2 / 2) *
            Real.sin (√(4 * s + 3) * x)| ≤
        C * (s : ℝ) ^ (-(1 / 4 : ℝ)) * ((2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1) * Real.exp (x ^ 2 / 2)) :=
  abs_physHermite_two_mul_add_one_sub_le hX

/-- **[BDeSS06e, §6]**, p. 20: for `n` even, `Dₙ ≈ exp(−x²/(2σ_h²)) cos(√(2n+1) x/σ_h)`. -/
theorem section_6_even {σ : ℝ} (hσ : 0 < σ) (N : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ C, ∀ s : ℕ, 1 ≤ s → ∀ x : ℝ, |x / σ| ≤ X →
      |gaussDeriv N (1 / σ ^ 2) (2 * s) x - N * σ⁻¹ ^ (2 * s) * ((-1) ^ s * 2 ^ s * oddDoubleFactorial s) *
          Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.cos (√(4 * s + 1) * (x / σ))| ≤
        C * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
          (|N * σ⁻¹ ^ (2 * s) * ((-1) ^ s * 2 ^ s * oddDoubleFactorial s)| * Real.exp (-x ^ 2 / (2 * σ ^ 2))) :=
  abs_gaussDeriv_two_mul_sub_le hσ N hX

/-- **[BDeSS06e, §6]**, p. 20: for `n` odd, `Dₙ ≈ exp(−x²/(2σ_h²)) sin(√(2n+1) x/σ_h)`. -/
theorem section_6_odd {σ : ℝ} (hσ : 0 < σ) (N : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ C, ∀ s : ℕ, 1 ≤ s → ∀ x : ℝ, |x / σ| ≤ X →
      |gaussDeriv N (1 / σ ^ 2) (2 * s + 1) x -
          (-(N * σ⁻¹ ^ (2 * s + 1))) * ((-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1)) *
            Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin (√(4 * s + 3) * (x / σ))| ≤
        C * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
          (|(-(N * σ⁻¹ ^ (2 * s + 1))) * ((-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1))| *
            Real.exp (-x ^ 2 / (2 * σ ^ 2))) :=
  abs_gaussDeriv_two_mul_add_one_sub_le hσ N hX

/-- **[BDeSS06e, §6]**, p. 21: `D₁` (with `a = 1/(2σ²)`) is approximated perfectly by sine Gabor filters of the same
scale. -/
theorem section_6_first_derivative {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : N ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M c : ℝ, 0 < c ∧
      ∫ x, (gaussDeriv N (1 / (2 * σ ^ 2)) 1 x - M * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin (c * x / σ)) ^ 2 ≤
        ε * ∫ x, gaussDeriv N (1 / (2 * σ ^ 2)) 1 x ^ 2 :=
  exists_sinGabor_approx_gaussDeriv_one hσ hN hε

/-! ## Errata -/

/-- **Erratum to [BDeSS06e, §3.1], p. 6**, as printed: `𝓕[dₙ^σ](y) = σⁿ/√(2ⁿ n!) (iy)ⁿ e^{−σ²y²/4}` with the
transform (2) — refuted at `σ = 1`, `n = 0`, `y = 0`. -/
theorem section_3_1_fourier_printed :
    ¬ ∀ σ : ℝ, 0 < σ → ∀ (n : ℕ) (y : ℝ),
      unitaryFourierIntegral (fun x => (hermiteFilter σ n x : ℂ)) y =
        ((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) * (Complex.I * y) ^ n *
          ((Real.exp (-(σ ^ 2 * y ^ 2) / 4) : ℝ) : ℂ) :=
  unitaryFourierIntegral_hermiteFilter_printed

/-- **Erratum to [BDeSS06e, (10)], p. 7**, as printed: "under very general conditions"
`V(x − p) f(x) = ∑_j c_j(p) K_j†(x − p)` — refuted for `m ≥ 2` already for Schwartz signals. -/
theorem equation_10_printed (m : ℕ) (hm : 2 ≤ m) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint m → ℝ,
      (∃ f : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℝ, ∀ x, L x = f ((euclideanSpaceEquiv m).symm x)) →
      ∀ p x : EuclideanPoint m,
        euclideanCliffordCoordinateEquiv m ((cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m)) =
          ∑' j, euclideanCliffordCoordinateEquiv m
            (cliffordHermiteCoeff σ L j p * cliffordConj (cliffordHermiteTransformFunction σ j (x - p))) :=
  not_forall_cliffordHermiteLocalizedExpansion_printed hm σ

/-- **Erratum to [BDeSS06e, §3.2], p. 8**, as printed: the decomposition of the complete signal
`f(x) = W(x)⁻¹ ∑_j ∑_{p ∈ P} c_j(p) K_j†(x − p)` — refuted on every lattice `Tℤᵐ`, `m ≥ 2`. -/
theorem section_3_2_decomposition_printed (m : ℕ) (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint m → ℝ, ∀ x : EuclideanPoint m,
      euclideanCliffordCoordinateEquiv m (L x • (1 : EuclideanCliffordAlgebra m)) =
        ∑' j, ∑' p : cliffordHermiteLattice (m := m) T, euclideanCliffordCoordinateEquiv m
          ((cliffordHermiteWeight σ (cliffordHermiteLattice T) x)⁻¹ •
            (cliffordHermiteCoeff σ L j p * cliffordConj (cliffordHermiteTransformFunction σ j (x - (p : EuclideanPoint m))))) :=
  not_forall_cliffordHermiteExpansion_weight_printed hm hT σ

/-- **Erratum to [BDeSS06e, §5.1.2], p. 14**, as printed: `H_s(u) = (Nσ/2)(e^{−σ²2π²(u+u*)²} − e^{−σ²2π²(u−u*)²})`,
without the factor `i` — refuted at `N = σ = u* = u = 1`. -/
theorem section_5_1_2_sin_printed :
    ¬ ∀ N σ u₀ u : ℝ, 0 < σ →
      gaborFourier (fun x => (sinGabor N σ u₀ x : ℂ)) u =
        ((N * σ / 2 * (Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u + u₀) ^ 2)) -
          Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2))) : ℝ) : ℂ) :=
  gaborFourier_sinGabor_printed

/-- **Erratum to [BDeSS06e, §5.3.3], p. 20**, as printed: `(Δy₁)² = ∫ y₁² e^{−σ²|y−y*|²}/∫ e^{−σ²|y−y*|²} = 1/(2σ²)`
for the Clifford–Gabor filters — refuted at `σ = 1`, `y* = e₁` (the quotient is `3/2`). -/
theorem section_5_3_3_spreads_printed :
    ¬ ∀ (σ : ℝ), 0 < σ → ∀ y₀ : E2,
      spreadSq (planeCliffordFourier 1 (cliffordGaborFilter 1 y₀ σ)) (EuclideanSpace.single 0 1) 0 = 1 / (2 * σ ^ 2) :=
  spreadSq_cliffordGaborFilter_printed

end CliffordAnalysis.BDeSS06e

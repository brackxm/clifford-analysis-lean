/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereConjugateHarmonic
public import CliffordAnalysis.Hardy.HalfSpaceConjugateHarmonic
public import CliffordAnalysis.Hardy.SpherePlemelj
public import CliffordAnalysis.Hardy.DiracEigenHardyModes
public import CliffordAnalysis.Harmonic.MonogenicModule
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic
public import CliffordAnalysis.Spherical.SurfaceFischer
public import ClassicalAnalysis.Fourier.FourierMultiplierL2
public import ClassicalAnalysis.PotentialTheory.LogFundamental
public import CliffordAnalysis.Hardy.GeneralizedCauchyBoundary
public import CliffordAnalysis.Hardy.HilbertTransformDilation
public import CliffordAnalysis.Spherical.GeneralizedHilbertKernels
public import CliffordAnalysis.Spherical.GeneralizedHilbertSobolev

/-!
# [BDKD05b]: Generalized multi-dimensional Hilbert transforms involving spherical monogenics

F. Brackx, B. De Knock and H. De Schepper, "Generalized multi-dimensional Hilbert transform
involving spherical monogenics in the framework of Clifford analysis," in T. E. Simos et al. (eds.),
*ICNAAM 2005, International Conference on Numerical Analysis and Applied Mathematics 2005*,
Wiley-VCH, Weinheim, 2005, 911–914 (Zbl 1087.44502; no DOI recorded), an extended abstract.  Read in
a scan of the print (4 pp., 911–914) and the authors' LaTeX source; the printed pages are cited.
§1, p. 911: introduction.  §2, pp. 911–912: the classical Hilbert transform, `P(1)`–`P(6)`, the
Cauchy kernel and its boundary values.  §3, pp. 913–914: the two generalizations, Propositions
3.1–3.2, `H_p` and the closing remark.

The journal paper, F. Brackx, B. De Knock and H. De Schepper, "Generalized multidimensional
Hilbert transforms in Clifford analysis," *International Journal of Mathematics and Mathematical
Sciences* 2006, Article ID 98145, 19 pp., doi:10.1155/IJMMS/2006/98145 (Zbl 1114.30050), cited as
**[BDKD05bb]**, is the full version of the abstract: its §§4–5 are the abstract's §§2–3 with proofs,
and it adds §§2–3 (Clifford analysis, the four families and their convolutions: Lemmas 3.1–3.3,
Proposition 3.4), Lemma 5.2, Propositions 5.3–5.4, Corollary 5.5.  Read in the publisher's PDF
(pp. 1–19) and the authors' LaTeX source; the printed pages are cited.  §1, pp. 1–3.  §2, pp. 3–5.
§3, pp. 5–10.  §4, pp. 10–11.  §5.1, pp. 12–13.  §5.2, pp. 13–18.  Its results not in [BDKD05b] are
stated here with the suffix `_b`.  The abstract numbers Propositions 3.1–3.2 what the journal
numbers Propositions 5.1, 5.3.

The setting: `R_{0,m}` (`EuclideanCliffordAlgebra m`), `P_p = ∑ₖPₖbₖ` homogeneous monogenic of degree
`p` (`IsCliffordMonogenicHomogeneous p P b`, the `bₖ` linearly independent; vector-valued,
`IsVectorMonogenicHomogeneous`, where `W` enters), the normalized families of [BDKD06], [BDKD06b] read
through every linear functional `ℓ` on `R_{0,m}` (`sphericalTStarDual`, `sphericalUStarCoord`,
`sphericalVStarCoord`, `sphericalWStarCoord`), `T*_{μ,0}`, `U*_{μ,0}` those of `P₀ = 1` (`onePoly`,
`oneCoeff`; `T*_{μ,0} = ℓ(1)T*_μ`, `sphericalTStarDual_one`); `P_p(∂)` acting from the right and the
left (`polyDerivRight`, `polyDerivLeft`, through the symbol of `Pₖ(∂)`); the convolution of
Clifford-valued tempered distributions `ℓ(A ∗ B) = ∑_{I,J} ℓ(e_Ie_J)A_I ∗ B_J`, genuine through the
Fourier transform (`IsCliffordConvolution`); `c_{m,q}` (`convConstPow`), `a_{n,p}` (`cauchyConst`),
the kernels `H` (`hilbertFamily`), `H_p` (`hilbertPFamily`), `δ` (`deltaFamily`) and `C_p`
(`generalizedCauchyFamily`, in `ℝ^{m+1}`; the function `ckGeneralizedCauchyKernel` of the CK model).  §§2, 4 are read in the settings of [BDKDE05b] and
[BDeS05] (the CK model of `ℝ^{m+1}`, Clifford-valued test functions, the Riesz transforms on `L²`).

Where the formal statement departs from the papers:

* the convolutions of Lemmas 3.1–3.3 and Proposition 3.4 are stated as genuine convolutions on the
  region where the Fourier transforms of both factors are functions (`Re λ < −p`, `Re μ < −q`,
  `Re(λ + μ) < −m − p − q`, with the papers' exclusions of the poles of `c_{m,q}`); the papers define
  the `∗`-operator elsewhere by analytic continuation, as the right-hand side, which is not stated;
  Lemma 3.1 is [BDKDE06]'s Propositions 4.1–4.2 on its region `Ω`;
* the Gamma quotients of Lemma 3.2 are read as Pochhammer symbols, `Γ(−λ/2)/Γ(−λ/2 − p) =
  (−λ/2 − p)_p`, which makes the identities hold for every `(λ, p)`, as the paper claims;
* `C_p` (5.6) is read as the distribution `−(1/(πa_{m+1,p}))Ũ*_{−m−2p,p}` of `ℝ^{m+1}` built on `e₀P_p`,
  as the paper's (5.10)–(5.11) do, with `P_p` given on `ℝ^{m+1}` independent of `x₀`; `D_x = ē₀∂` is
  read through `ℓ ∘ (ē₀·)`; Proposition 5.1 (i) is stated for `p = 0` (for `p ≥ 1`, `C_p ∉ L₁^loc`:
  `|C_p(x)| ~ |x|^{−m−p}` in `ℝ^{m+1}`, `proposition_5_1_i_printed`), its limit at infinity not;
* `a_{m,p}` of (5.16), not defined in the paper, is (5.7) with `m + 1` replaced by `m`;
* `P(3)`–`P(5)` on `L²` are stated for the components of `𝓗`, the Riesz transforms on `L²(ℝ^m; ℂ)`
  ([BDKDE05b]'s reading); `P(4)` on the symbol `(iω)² = 1`; `P(6)` on Clifford-valued test functions
  ([BDeS05]'s reading); (4.4) for the CK model's Cauchy kernel (all `(p)`-kernels, `p = 0` being
  (4.4));
* (5.35)–(5.36) are stated as the kernel identities `H P_p(∂) = H_p`, `H ∗ H_p = P_p(∂)δ` of the
  operator identities `𝓗[P_p(∂)f] = 𝓗_p[f]`, `𝓗[𝓗_p[f]] = P_p(∂)f`;
* Lemma 5.2's failure is stated as the non-existence of the limit (which the printed form asserts),
  for `m = p = 1`; the failure of "`H_p ∈ L₁`" at `m = 1`, `p = 0`, through `1/x`;
* `P(1)`, `P(2)` are stated for the principal value `hilbertTransform` on Clifford-valued test
  functions ([BDeS05]'s reading), `P(2)` for `a > 0` (the journal's range) with the homogeneity of
  degree `−m` of `hilbertKernel`;
* the adjointness remark after (5.5) is stated on the symbol of `T*_{−m−p,p}` for vector-valued
  `P_p` (`T_{−m−p,p}` is a positive multiple): `conj σ_{ℓ∘conj} = (−1)^{p+1}σ_ℓ`; the claim that
  (5.5) excludes an analogue of `P(4)` is read as "no `cT_{−m−p,p}`, `c ≠ 0`, is its own
  convolution inverse";
* Proposition 5.3 and (5.27)–(5.28) are stated in the CK model of [BDeS05]: `C_p(x₀, x) =
  (1/a_{m+1,p}) (x₀ − x)P_p(x)/(x₀² + |x|²)^{(m+1)/2+p}` (`ckGeneralizedCauchyKernel`) on `ℝ × ℝ^m`,
  the paravector `x₀ − x` for the papers' `x̄e₀`, so that `ē₀` does not appear in
  `C_p(0±) = ±½P_p(∂)δ + ½H_p` (for `p = 0`, `C₀` is [BDeS05]'s `E`,
  `proposition_5_1_iii_cauchyKernelE`); read through every `ℓ`, on every Schwartz test function;
  (5.27) is stated for the kernel divided by `a_{m+1,p}`, (5.28) for `−(1/a_{m+1,p})xP_p`; the proof
  is the Fourier one (Gaussian subordination and the Hecke identity), not the papers' route through
  the false Lemma 5.2;
* Proposition 5.4 and Corollary 5.5 are read in the same CK model: Clifford-valued distributions of
  `ℝ^m` with values in `R_{0,m}` (`𝓗 = H ∗` with symbol `iω` in place of `ē₀H ∗`), given by their
  coordinates in the basis `e_A` (`cliffordOfCoords`); `W₂ⁿ` is mathlib's `MemSobolev n 2`
  coordinatewise (`IsCoordSobolev`), and `H²(ℝ^{m+1}_+)` is read through its identification with
  `H²(ℝ^m)` and the characterization (5.32) (`IsCliffordHardyBoundary`: (C1) `g ∈ L²`, (C2)
  `𝓗[g] = g` as a genuine convolution); `𝓗_p[f] = H_p ∗ f` is a genuine convolution, "bounded" is
  the estimate with the norms `‖(1 + |ξ|²)^{s/2}𝓕f‖₂` (equal to mathlib's by Plancherel, not
  stated), the constant depending on `ℓ`; the paper's proof ("`H_p ∈ L₁`") is replaced by the symbol
  identity `(iω)·½(1 + iω)(2πi)ᵖP_p(ξ) = ½(1 + iω)(2πi)ᵖP_p(ξ)`;
* Remark 5.6 is stated as the kernel identities `H_p = c ∂ᵖT_{−m−p,p}` (odd `p`), `H_p = c ∂ᵖU_{−m−p,p}`
  (even `p`), with the constants corrected (`remark_5_6_printed`).

Not stated: `P(5)` beyond the Riesz components; the claims after (5.5) that the operator is not
unitary and that no generalized Cauchy kernel has `T_{−m−p,p}` in its boundary values; the
identification of `H²(ℝ^{m+1}_+)` with `H²(ℝ^m)` and the limit (5.33) of `C_p[f]` for `f ∈ W₂ⁿ`; the
definitions (3.5)–(3.6), (5.6)–(5.7), (5.30); §1's commentary and the closing comparisons (which
properties each generalization keeps).

The section *Errata* states, for the papers' errors that the library refutes, the printed form and its
failure, each proved by one declaration (`decisions.md` D25).

This file is [BDKD05b]'s reference key: `references.md` points here and records how the papers were
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real Module
open scoped ContDiff Distributions SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian
open scoped ComplexInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis.BDKD05b

/-! ### §1: the Hilbert transform ([BDKD05b, §2], p. 911; [BDKD05bb, §1], pp. 1–2) -/

/-- **[BDKD05b, §2], p. 911; [BDKD05bb, (1.2)], p. 2**: the Hilbert transform of the line, `𝓗[f] = (1/π) Pv ∫ f(y)/(x − y) dy`, as the operator `H = i𝓗` on `L²(ℝ)`, the multiplier `sgn ξ` -/
theorem section_1_hilbert_line {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hV : finrank ℝ V = 1) {v : V}
    (hv : ‖v‖ = 1) :
    (∀ f : Lp ℂ 2 (volume : Measure V),
      lineHilbertL2 V v f = Complex.I • rieszTransformL2 V v f) ∧
      (∀ f : 𝓢(V, ℂ), (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
        temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar V v (-1)) f y) ∧
      (∀ f, lineHilbertL2 V v (lineHilbertL2 V v f) = f) ∧
      (∀ f g, ⟪lineHilbertL2 V v f, g⟫ = ⟪f, lineHilbertL2 V v g⟫) ∧
      ∀ f, ‖lineHilbertL2 V v f‖ = ‖f‖ :=
  lineHilbertL2_properties hV hv

/-- **[BDKD05b, §2], p. 911; [BDKD05bb, (1.3)–(1.4)], p. 2**: the Riesz transforms `R_j = (2/a_{m+1}) Pv (x_j − y_j)/|x − y|^{m+1} ∗` on Schwartz functions, the components of `𝓗 = ∑ e_jR_j` -/
theorem section_1_riesz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) :
    (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
      temperedConvolve (((Real.Gamma ((finrank ℝ V + 1) / 2) /
        Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y :=
  rieszTransformL2_toLp v f

/-! ### §2: Clifford analysis ([BDKD05bb, §2], pp. 3–5) -/

/-- **[BDKD05bb, (2.2)–(2.3)], p. 3**: `xy + yx = −2⟨x, y⟩` -/
theorem equation_2_3_b {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDKD05bb, §2], p. 3**: `x² = −|x|²` -/
theorem section_2_sq_b {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDKD05bb, §2], p. 4**: `x̄ = −x` for a vector -/
theorem section_2_conj_b {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDKD05bb, (2.5)], p. 4**: `E = (1/a_m) x̄/|x|^m` is the fundamental solution of `∂` -/
theorem equation_2_5_b {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m :=
  distributionalDirac_cliffordOfFun_fundamentalSolution hm

/-- **[BDKD05bb, §2], p. 4**: `(∂f)‾ = −f̄∂`, so `f` is left monogenic iff `f̄` is right monogenic -/
theorem section_2_conj_dirac_b {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) :=
  smoothRightDirac_cliffordConj hf

/-- **[BDKD05bb, §2], p. 4**: `−∂² = Δ` -/
theorem section_2_laplace_b {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDKD05bb, §2], p. 4**: a monogenic function is harmonic and smooth -/
theorem section_2_harmonic_b {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDKD05bb, (2.6)], p. 4**: `∂ = ω∂_r + (1/r)∂_ω` in spherical coordinates -/
theorem equation_2_6_b {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-- **[BDKD05bb, (2.7)], p. 4**: `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²`, as `r²Δ = (E + Γ)(m − 2 + E − Γ)` -/
theorem equation_2_7_b {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    euclideanNormSq x • smoothLaplacian f x =
      smoothEuler (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x +
        smoothAngular (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x :=
  euclideanNormSq_smul_smoothLaplacian hf x

/-- **[BDKD05bb, (2.9)], p. 5**: `F[∂f] = 2πiyF[f]`, in a coordinate -/
theorem equation_2_9_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (φ : 𝓢(V, ℂ)) (e x : V) :
    𝓕 (∂_{e} φ) x = (2 * π * Complex.I * ⟪x, e⟫_ℝ) * 𝓕 φ x :=
  fourier_lineDerivOp_apply φ e x

/-! ### §3: four families of distributions ([BDKD05bb, §3], pp. 5–10) -/

/-- **[BDKD05bb, (3.1)], p. 5**: `T*_{λ,p} = π^{(λ+m)/2+p}T_{λ,p}/Γ((λ+m)/2+p)`, coordinate `bₖ` -/
theorem equation_3_1_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_of_ne hb hφ hcs hm k hs

/-- **[BDKD05bb, (3.1)], p. 5**: `T*_{−m−2p−2l,p}`, coordinate `bₖ` -/
theorem equation_3_1_exceptional_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
          ((hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_exceptional hb hφ hcs hm k l

/-- **[BDKD05bb, (3.2)], p. 5**: `U*_{λ,p} = π^{(λ+m+1)/2+p}U_{λ,p}/Γ((λ+m+1)/2+p)`, coordinate `ℓ` -/
theorem equation_3_2_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalUStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalU m p P b s φ) : ℂ) :=
  hP.sphericalUStarCoord_testSchwartz_ofReal hφ hcs hb hm ℓ hs

/-- **[BDKD05bb, (3.2)], p. 5**: `U*_{−m−2p−2l−1,p}`, coordinate `ℓ` -/
theorem equation_3_2_exceptional_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalUStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (euclideanCliffordGenerator i * b k)) : ℝ) : ℂ) :=
  hP.sphericalUStarCoord_testSchwartz_exceptional hφ hcs hb hm ℓ l

/-- **[BDKD05bb, (3.3)], p. 5**: `V*_{λ,p}`, coordinate `ℓ` -/
theorem equation_3_3_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalVStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalV m p P b s φ) : ℂ) :=
  hP.sphericalVStarCoord_testSchwartz_ofReal hφ hcs hb hm ℓ hs

/-- **[BDKD05bb, (3.3)], p. 5**: `V*_{−m−2p−2l−1,p}`, coordinate `ℓ` -/
theorem equation_3_3_exceptional_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalVStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (b k * euclideanCliffordGenerator i)) : ℝ) : ℂ) :=
  hP.sphericalVStarCoord_testSchwartz_exceptional hφ hcs hb hm ℓ l

/-- **[BDKD05bb, (3.4)], p. 5**: `W*_{λ,p}`, coordinate `ℓ` -/
theorem equation_3_4_b {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalWStarCoord m p P ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (ℓ (sphericalMonogenicW m p P s φ) : ℂ) :=
  hP.sphericalWStarCoord_testSchwartz_of_ne hφ hcs hm ℓ hs

/-- **[BDKD05bb, (3.4)], p. 5**: `W*_{−m−2p−2l,p}`, coordinate `ℓ` -/
theorem equation_3_4_exceptional_b {m p : ℕ} (hm : 0 < m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalWStarCoord m p P ℓ (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 2) * ((p + l + 1).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) :
          ℝ) : ℂ) * (((-1) ^ (p + l + 1) *
            hessianTrace^[p + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalWStarCoord_testSchwartz_exceptional' hφ hcs hm ℓ l

/-- **[BDKD05bb, Lemma 3.1 (i), (3.7)], p. 6**: `T*_{λ,0} ∗ T*_{μ,0} = c_m(λ, μ)T*_{λ+μ+m,0}`, a genuine convolution on [BDKDE06]'s `Ω` where finite -/
theorem lemma_3_1_i_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (h : (α, β) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolution (tStar V α) (tStar V β) (convConst V α β • tStar V (α + β + finrank ℝ V)) :=
  isTemperedConvolution_tStar_tStar_of_mem h hdef

/-- **[BDKD05bb, Lemma 3.1 (ii), (3.8)], p. 6**: `T*_{λ,0} ∗ U*_{μ,0} = U*_{μ,0} ∗ T*_{λ,0} = c_m(λ, μ − 1)U*_{λ+μ+m,0}`, in a direction -/
theorem lemma_3_1_ii_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : (α + 1, β) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedConvolution (uStar V v α) (tStar V β)
        (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) ∧
      IsTemperedConvolution (tStar V β) (uStar V v α)
        (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) :=
  isTemperedConvolution_uStar_tStar_of_mem v h hdef

/-- **[BDKD05bb, Lemma 3.1 (iii), (3.9)], p. 7**: `U*_{λ,0} ∗ U*_{μ,0} = −2π/(λ + μ + m) c_m(λ − 1, μ − 1)T*_{λ+μ+m,0}`, the scalar part -/
theorem lemma_3_1_iii_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {α β : ℂ}
    (h : (α + 1, β + 1) ∈ convOmegaSet (finrank ℝ V)) (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      ((-convConstUU V α β) • tStar V (α + β + finrank ℝ V)) :=
  isTemperedConvolutionSum_uStar_uStar_of_mem b h hdef

/-- **[BDKD05bb, (3.14)], p. 7**: `T*_{λ,p} = π^pΓ((λ + m)/2)/Γ((λ + m)/2 + p) T*_{λ,0}P_p(x)`, coordinate `bₖ` -/
theorem equation_3_14_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (k : ι) {s : ℂ}
    (hs : ∀ l : ℕ, l < p → s ≠ -m - 2 * l) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    sphericalTStarCoord m p P k s φ = (Real.pi : ℂ) ^ p / pochC ((s + m) / 2) p *
      tStar (EuclideanSpace ℝ (Fin m)) s (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) :=
  hP.sphericalTStarCoord_eq_tStar hb hm k hs φ

/-- **[BDKD05bb, (3.15)], p. 8**: `F[T*_{λ,p}] = i^{−p}T*_{−λ−m−2p,p}`, coordinate `bₖ` -/
theorem equation_3_15_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (k : ι) (s : ℂ) :
    𝓕 (sphericalTStarCoord m p P k s) =
      ((-Complex.I) ^ p) • sphericalTStarCoord m p P k (-s - m - 2 * p) :=
  hP.fourier_sphericalTStarCoord hb hm k s

/-- **[BDKD05bb, Lemma 3.2, (3.12)], p. 7**: `(−2)ᵖ Γ(−λ/2)/Γ(−λ/2 − p) T*_{λ,p} = T*_{λ+2p,0}P_p(∂)`
for every `(λ, p)`, the Gamma quotient read as `(−λ/2 − p)_p`. -/
theorem lemma_3_2_T_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    polyDerivRight m P b p (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ (s + 2 * p)) =
      fun ℓ => ((-2 : ℂ) ^ p * pochC (-s / 2 - p) p) • sphericalTStarDual m p P b ℓ s :=
  hP.polyDerivRight_tStarZero hb hm s

/-- **[BDKD05bb, Lemma 3.2, (3.13)], p. 7**: `(−2)ᵖ Γ(−(λ − 1)/2)/Γ(−(λ − 1)/2 − p) U*_{λ,p} =
U*_{λ+2p,0}P_p(∂)` for every `(λ, p)`, the Gamma quotient read as `(−(λ − 1)/2 − p)_p`. -/
theorem lemma_3_2_U_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    polyDerivRight m P b p (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ (s + 2 * p)) =
      fun ℓ => ((-2 : ℂ) ^ p * pochC (-(s - 1) / 2 - p) p) • sphericalUStarCoord m p P b ℓ s :=
  hP.polyDerivRight_uStarZero hb hm s

/-- **[BDKD05bb, Lemma 3.3 (i), (3.18)], p. 8**: `T*_{λ,p} ∗ T*_{μ,0} = c_m(λ, μ)T*_{λ+μ+m,p}`, a
genuine convolution for `Re λ < −p`, `Re μ < 0`, `Re(λ + μ) < −m − p`. -/
theorem lemma_3_3_i_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) s t •
        sphericalTStarDual m p P b ℓ (s + t + m)) :=
  hP.isCliffordConvolution_tStar_tStarZero hb hm hs ht hst

/-- **[BDKD05bb, Lemma 3.3 (i), (3.18)], p. 8**: `T*_{μ,0} ∗ T*_{λ,p} = c_m(λ, μ)T*_{λ+μ+m,p}`. -/
theorem lemma_3_3_i_comm_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) s t •
        sphericalTStarDual m p P b ℓ (s + t + m)) :=
  hP.isCliffordConvolution_tStarZero_tStar hb hm hs ht hst

/-- **[BDKD05bb, Lemma 3.3 (ii), (3.19)], p. 8**: `T*_{λ,p} ∗ U*_{μ,0} = c_m(λ, μ − 1)V*_{λ+μ+m,p}`,
a genuine convolution for `Re λ < −p`, `Re μ < 0`, `Re(λ + μ) < −m − p`. -/
theorem lemma_3_3_ii_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) s (t - 1) •
        sphericalVStarCoord m p P b ℓ (s + t + m)) :=
  hP.isCliffordConvolution_tStar_uStarZero hb hm hs ht hst

/-- **[BDKD05bb, Lemma 3.3 (ii), (3.19)], p. 8**: `U*_{μ,0} ∗ T*_{λ,p} = c_m(λ, μ − 1)U*_{λ+μ+m,p}`. -/
theorem lemma_3_3_ii_comm_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) s (t - 1) •
        sphericalUStarCoord m p P b ℓ (s + t + m)) :=
  hP.isCliffordConvolution_uStarZero_tStar hb hm hs ht hst

/-- **[BDKD05bb, Lemma 3.3 (iii), (3.20)], p. 8**: `U*_{λ,p} ∗ T*_{μ,0} = c_m(λ − 1, μ)U*_{λ+μ+m,p}`,
a genuine convolution for `Re λ < −p`, `Re μ < 0`, `Re(λ + μ) < −m − p`. -/
theorem lemma_3_3_iii_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) (s - 1) t •
        sphericalUStarCoord m p P b ℓ (s + t + m)) :=
  hP.isCliffordConvolution_uStar_tStarZero hb hm hs ht hst

/-- **[BDKD05bb, Lemma 3.3 (iii), (3.20)], p. 8**: `T*_{μ,0} ∗ U*_{λ,p} = c_m(λ − 1, μ)U*_{λ+μ+m,p}`. -/
theorem lemma_3_3_iii_comm_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => sphericalUStarCoord m p P b ℓ s)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) (s - 1) t •
        sphericalUStarCoord m p P b ℓ (s + t + m)) :=
  hP.isCliffordConvolution_tStarZero_uStar hb hm hs ht hst

/-- **[BDKD05bb, Lemma 3.3 (iv), (3.21)], p. 8**: `U*_{λ,p} ∗ U*_{μ,0} = 2π/((λ + μ + 2m + 2p)
(λ + μ + m)) c_m(λ − 1, μ − 1)[(m − 2)T*_{λ+μ+m,p} + (λ + μ + m)W*_{λ+μ+m,p}]` for
`λ + μ ≠ −2m − 2p`, a genuine convolution for `Re λ < −p`, `Re μ < 0`, `Re(λ + μ) < −m − p`. -/
theorem lemma_3_3_iv_b {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {s t : ℂ} (hs : s.re < -(p : ℝ)) (ht : t.re < 0)
    (hst : (s + t).re < -(m : ℝ) - p) (h2 : s + t ≠ -2 * m - 2 * p) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ s)
      (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => (2 * Real.pi / ((s + t + 2 * m + 2 * p) * (s + t + m)) *
        convConst (EuclideanSpace ℝ (Fin m)) (s - 1) (t - 1)) •
          (((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (s + t + m) +
            (s + t + m) • sphericalWStarCoord m p P ℓ (s + t + m))) :=
  hP.isCliffordConvolution_uStar_uStarZero hm hs ht hst h2

/-- **[BDKD05bb, Lemma 3.3 (iv), (3.21)], p. 8**: `U*_{μ,0} ∗ U*_{λ,p} = −2π/(λ + μ + m)
c_m(λ − 1, μ − 1)T*_{λ+μ+m,p}`, a genuine convolution on the same region. -/
theorem lemma_3_3_iv_comm_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => sphericalUStarCoord m p P b ℓ s)
      (fun ℓ => (-2 * Real.pi / (s + t + m) *
        convConst (EuclideanSpace ℝ (Fin m)) (s - 1) (t - 1)) •
          sphericalTStarDual m p P b ℓ (s + t + m)) :=
  hP.isCliffordConvolution_uStarZero_uStar hb hm hs ht hst

/-- **[BDKD05bb, Proposition 3.4 (i), (3.26)], p. 9**: `T*_{λ,p} ∗ T*_{μ,q} =
c_{m,q}(λ, μ)T*_{λ+μ+m+2q,p}P_q(∂)` for `λ + μ ≠ −m − 2q + 2l`, a genuine convolution for
`Re λ < −p`, `Re μ < −q`, `Re(λ + μ) < −m − p − q`. -/
theorem proposition_3_4_i_b {m p q : ℕ} (hm : 0 < m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    {Q : ι' → EuclideanPoint m → ℝ} {b' : ι' → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (hQ : IsCliffordMonogenicHomogeneous q Q b') (hb' : LinearIndependent ℝ b') {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * q + 2 * l) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m q Q b' ℓ t)
      (fun ℓ => convConstPow m q s t •
        polyDerivRight m Q b' q (fun ℓ => sphericalTStarDual m p P b ℓ (s + t + m + 2 * q)) ℓ) :=
  hP.isCliffordConvolution_tStar_tStar hb hQ hb' hm hs ht hst hpole

/-- **[BDKD05bb, Proposition 3.4 (i), (3.26)], p. 9**, second form: `T*_{λ,p} ∗ T*_{μ,q} =
c_{m,p}(λ, μ)P_p(∂)T*_{λ+μ+m+2p,q}` for `λ + μ ≠ −m − 2p + 2l`. -/
theorem proposition_3_4_i_left_b {m p q : ℕ} (hm : 0 < m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    {Q : ι' → EuclideanPoint m → ℝ} {b' : ι' → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (hQ : IsCliffordMonogenicHomogeneous q Q b') (hb' : LinearIndependent ℝ b') {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * p + 2 * l) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m q Q b' ℓ t)
      (fun ℓ => convConstPow m p s t •
        polyDerivLeft m P b p (fun ℓ => sphericalTStarDual m q Q b' ℓ (s + t + m + 2 * p)) ℓ) :=
  hP.isCliffordConvolution_tStar_tStar' hb hQ hb' hm hs ht hst hpole

/-- **[BDKD05bb, Proposition 3.4 (ii), (3.27)], p. 9**: `U*_{λ,p} ∗ T*_{μ,q} =
c_{m,q}(λ − 1, μ)U*_{λ+μ+m+2q,p}P_q(∂)` for `λ + μ ≠ −m − 2q + 2l + 1`. -/
theorem proposition_3_4_ii_b {m p q : ℕ} (hm : 0 < m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    {Q : ι' → EuclideanPoint m → ℝ} {b' : ι' → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (hQ : IsCliffordMonogenicHomogeneous q Q b') (hb' : LinearIndependent ℝ b') {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * q + 2 * l + 1) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m q Q b' ℓ t)
      (fun ℓ => convConstPow m q (s - 1) t •
        polyDerivRight m Q b' q (fun ℓ => sphericalUStarCoord m p P b ℓ (s + t + m + 2 * q)) ℓ) :=
  hP.isCliffordConvolution_uStar_tStar hb hQ hb' hm hs ht hst hpole

/-- **[BDKD05bb, Proposition 3.4 (iii), (3.28)], p. 10**: `T*_{λ,p} ∗ U*_{μ,q} =
c_{m,q}(λ, μ − 1)V*_{λ+μ+m+2q,p}P_q(∂)` for `λ + μ ≠ −m − 2q + 2l + 1`. -/
theorem proposition_3_4_iii_b {m p q : ℕ} (hm : 0 < m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    {Q : ι' → EuclideanPoint m → ℝ} {b' : ι' → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (hQ : IsCliffordMonogenicHomogeneous q Q b') (hb' : LinearIndependent ℝ b') {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * q + 2 * l + 1) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalUStarCoord m q Q b' ℓ t)
      (fun ℓ => convConstPow m q s (t - 1) •
        polyDerivRight m Q b' q (fun ℓ => sphericalVStarCoord m p P b ℓ (s + t + m + 2 * q)) ℓ) :=
  hP.isCliffordConvolution_tStar_uStar hb hQ hb' hm hs ht hst hpole

/-- **[BDKD05bb, Proposition 3.4 (iv), (3.29)], p. 10**: `U*_{λ,p} ∗ U*_{μ,q} =
2π/((λ + μ + 2m + 2p + 2q)(λ + μ + m + 2q)) c_{m,q}(λ − 1, μ − 1)[(m − 2)T*_{λ+μ+m+2q,p} +
(λ + μ + m + 2q)W*_{λ+μ+m+2q,p}]P_q(∂)` for `λ + μ ≠ −m − 2q + 2l`, `λ + μ ≠ −2m − 2p − 2q`. -/
theorem proposition_3_4_iv_b {m p q : ℕ} (hm : 0 < m) {ι' : Type*} [Fintype ι']
    {P : Fin m → EuclideanPoint m → ℝ} {Q : ι' → EuclideanPoint m → ℝ}
    {b' : ι' → EuclideanCliffordAlgebra m} (hP : IsVectorMonogenicHomogeneous p P)
    (hQ : IsCliffordMonogenicHomogeneous q Q b') (hb' : LinearIndependent ℝ b') {s t : ℂ}
    (hs : s.re < -(p : ℝ)) (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * q + 2 * l) (h2 : s + t ≠ -2 * m - 2 * p - 2 * q) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m p P euclideanCliffordGenerator ℓ s)
      (fun ℓ => sphericalUStarCoord m q Q b' ℓ t)
      (fun ℓ => (2 * Real.pi / ((s + t + 2 * m + 2 * p + 2 * q) * (s + t + m + 2 * q)) *
        convConstPow m q (s - 1) (t - 1)) •
          polyDerivRight m Q b' q (fun ℓ =>
            ((m : ℂ) - 2) • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (s + t + m + 2 * q) +
              (s + t + m + 2 * q) • sphericalWStarCoord m p P ℓ (s + t + m + 2 * q)) ℓ) :=
  hP.isCliffordConvolution_uStar_uStar hQ hb' hm hs ht hst hpole h2

/-- **[BDKD05bb, (3.30)], p. 10**: `c_{m,0} = c_m`. -/
theorem equation_3_30_b {m : ℕ} (α β : ℂ) :
    convConstPow m 0 α β = convConst (EuclideanSpace ℝ (Fin m)) α β :=
  convConstPow_zero α β

/-! ### §4: the classical Hilbert transform ([BDKD05b, §2], pp. 911–912; [BDKD05bb, §4], pp. 10–11) -/

/-- **[BDKD05b, §2], p. 912; [BDKD05bb, (4.2)], p. 10**: `H = (2/a_{m+1}) Pv ω̄/r^m = −(2/a_{m+1})U*_{−m,0}`, in coordinates -/
theorem equation_4_2 {m : ℕ} (j : Fin m) (φ : EuclideanPoint m → ℝ) :
    2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ)) φ =
      -(Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
        normalizedRadialUCoord m j (-(m : ℝ)) φ :=
  hilbertKernel_eq_normalizedRadialUCoord j φ

/-- **[BDKD05b, §2], p. 912; [BDKD05bb, (4.4)], p. 10**: the Cauchy kernel is the fundamental solution of the Cauchy–Riemann operator (at `p = 0`; the `(p)`-kernels `E∂ᵖ` of [BDeS05] in general) -/
theorem equation_4_4 {m : ℕ} (p : ℕ) :
    ckDistributionalDirac m ((ckDistributionalSpatialRightDirac m)^[p]
        (ckOfFun (ckFundamentalSolution m))) =
      (ckDistributionalSpatialRightDirac m)^[p] (ckDelta m) :=
  ckDistributionalDirac_cauchyKernelDiracPow p

/-- **[BDKD05b, P(1)], p. 912; [BDKD05bb, P(1)], p. 11**: `𝓗` is translation invariant,
`𝓗[f(· − t)](x) = 𝓗[f](x − t)`, for the principal value `hilbertTransform` -/
theorem property_1 {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (t x : EuclideanPoint m) :
    hilbertTransform m (fun y => f (y - t)) x = hilbertTransform m f (x - t) :=
  hilbertTransform_comp_sub f t x

/-- **[BDKD05b, P(2)], p. 912; [BDKD05bb, P(2)], p. 11**: `H` is homogeneous of degree `−m`,
`𝓗(ax) = a^{−m}𝓗(x)` for `a > 0` -/
theorem property_2_homogeneous {m : ℕ} {a : ℝ} (ha : 0 < a) (x : EuclideanPoint m) :
    hilbertKernel m (a • x) = (a ^ m)⁻¹ • hilbertKernel m x :=
  hilbertKernel_smul ha x

/-- **[BDKD05b, P(2)], p. 912; [BDKD05bb, P(2)], p. 11**: `𝓗` is dilation invariant,
`𝓗[f(a·)](x) = 𝓗[f](ax)` for `a > 0`, on Clifford-valued test functions (the abstract's "for all
`a ∈ ℝ`" fails, `property_2_printed`) -/
theorem property_2 {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) {a : ℝ} (ha : 0 < a)
    (x : EuclideanPoint m) :
    hilbertTransform m (fun y => f (a • y)) x = hilbertTransform m f (a • x) :=
  hilbertTransform_comp_smul hm hf hfc ha x

/-- **[BDKD05b, P(2)], p. 912; [BDKD05bb, P(2)], p. 11**: at `a = −1` the kernel is odd,
`𝓗[f(−·)](x) = −𝓗[f](−x)` -/
theorem property_2_reflection {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f)
    (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    hilbertTransform m (fun y => f (-y)) x = -hilbertTransform m f (-x) :=
  hilbertTransform_comp_neg hm hf hfc x

/-- **[BDKD05b, P(3)], p. 912; [BDKD05bb, P(3)–P(5)], p. 11**: `𝓗` is bounded on `L₂`: its components `R_j` are bounded, skew-adjoint and `∑ⱼ R_j² = −1` -/
theorem property_3_L2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    (∀ (v : V) (f : Lp ℂ 2 (volume : Measure V)), ‖rieszTransformL2 V v f‖ ≤ ‖v‖ * ‖f‖) ∧
      (∀ (v : V) (f g : Lp ℂ 2 (volume : Measure V)),
        ⟪rieszTransformL2 V v f, g⟫ = -⟪f, rieszTransformL2 V v g⟫) ∧
      (∀ (v w : V) (f : Lp ℂ 2 (volume : Measure V)),
        rieszTransformL2 V v (rieszTransformL2 V w f) =
          rieszTransformL2 V w (rieszTransformL2 V v f)) ∧
      ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (f : Lp ℂ 2 (volume : Measure V)),
        ∑ i, rieszTransformL2 V (b i) (rieszTransformL2 V (b i) f) = -f :=
  rieszTransformL2_properties

/-- **[BDKD05b, P(4)], p. 912; [BDKD05bb, P(4)], p. 11**: `𝓗² = 1`, on the symbol `(iω)² = 1` -/
theorem property_4 {m : ℕ} {x : EuclideanPoint m} (hx : x ≠ 0) :
    iVec (unitDirection x) * iVec (unitDirection x) = 1 :=
  iVec_unitDirection_mul_self hx

/-- **[BDKD05b, §2], p. 912; [BDKD05bb, P(6), (4.5)–(4.6)], p. 11**: `C(0±, x) = ±½δ + ē₀½H`, on Clifford-valued test functions -/
theorem equation_4_6 {m : ℕ} (hm : 1 ≤ m)
    {Ψ : EuclideanPoint m → EuclideanCliffordAlgebra m} (hΨ : CliffordSmooth Ψ)
    (hΨc : HasCompactSupport (cliffordCoordinates Ψ)) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm x},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m x * Ψ x)) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x) * Ψ x))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (Ψ 0) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x) * Ψ x))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (Ψ 0) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyKernel_pairing hm hΨ hΨc

/-- **[BDKD05bb, (4.7)], p. 11**: `lim (1/a_{m+1}) 2x₀/|x₀ + x|^{m+1} = ±δ`, `lim (1/a_{m+1}) 2x̄/|x₀ + x|^{m+1} = H`; at `x₀ → 0+` this is (5.18), p. 15 -/
theorem equation_4_7_b {m : ℕ} (hm : 1 ≤ m)
    {Ψ : EuclideanPoint m → EuclideanCliffordAlgebra m} (hΨ : CliffordSmooth Ψ)
    (hΨc : HasCompactSupport (cliffordCoordinates Ψ)) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm x},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m x * Ψ x)) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, (((sphereMeasure (m + 1)).real univ)⁻¹ *
          (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
            euclideanCliffordCoordinateEquiv m (Ψ x))
        (𝓝[>] 0) (𝓝 (euclideanCliffordCoordinateEquiv m (Ψ 0))) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, (((sphereMeasure (m + 1)).real univ)⁻¹ *
          (2 * x₀ * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
            euclideanCliffordCoordinateEquiv m (Ψ x))
        (𝓝[<] 0) (𝓝 (-euclideanCliffordCoordinateEquiv m (Ψ 0))) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m
          ((((sphereMeasure (m + 1)).real univ)⁻¹ *
            (2 * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
              -CliffordAlgebra.ι (euclideanQuadraticForm m) x * Ψ x))
        (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m
          ((((sphereMeasure (m + 1)).real univ)⁻¹ *
            (2 * (x₀ ^ 2 + euclideanNormSq x) ^ (-((m : ℝ) + 1) / 2))) •
              -CliffordAlgebra.ι (euclideanQuadraticForm m) x * Ψ x))
        (𝓝[<] 0) (𝓝 h) :=
  tendsto_poisson_pairing hm hΨ hΨc

/-- **[BDKD05bb, (4.8)], p. 11**: the Plemelj–Sokhotzki formulae `C^±[f] = ±½f + ½𝓗[f]`, for Clifford-valued test functions -/
theorem equation_4_8_b {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * f (x - u))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyTransform_plemelj hm hf hfc x

/-! ### §5: the generalizations ([BDKD05b, §3], pp. 913–914; [BDKD05bb, §5], pp. 12–18) -/

/-- **[BDKD05b, §3], p. 913; [BDKD05bb, (5.1)], p. 12**: `T_{−m−p,p} = Fp P_p(ω)/r^m = Pv P_p(ω)/r^m` -/
theorem equation_5_1_T {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicT_principalValue hp hm hφ hcs ℓ

/-- **[BDKD05b, §3], p. 913; [BDKD05bb, (5.1)], p. 12**: `U_{−m−p,p} = Pv ωP_p(ω)/r^m` -/
theorem equation_5_1_U {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
            ∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicU m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicU_principalValue hm hpm hφ hcs ℓ

/-- **[BDKD05b, §3], p. 913; [BDKD05bb, (5.1)], p. 12**: `V_{−m−p,p} = Pv P_p(ω)ω/r^m` -/
theorem equation_5_1_V {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicV m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicV_principalValue hm hpm hφ hcs ℓ

/-- **[BDKD05b, §3], p. 913; [BDKD05bb, (5.1)], p. 12**: `W_{−m−p,p} = Pv ωP_p(ω)ω/r^m` -/
theorem equation_5_1_W {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
            (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - p) φ))) :=
  tendsto_dual_sphericalMonogenicW_principalValue hp hm hP hφ hcs ℓ

/-- **[BDKD05b, §3], p. 913; [BDKD05bb, (5.1)], p. 12**: `Pv S_{p+1}(ω)/r^m = −(U_{−m−p,p} + V_{−m−p,p})/(2(p + 1))` -/
theorem equation_5_1_S {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∃ c : ℝ, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 c) ∧
      sphericalMonogenicU m p P (-(m : ℝ) - p) φ + sphericalMonogenicV m p P (-(m : ℝ) - p) φ =
        (-2 * ((p : ℝ) + 1) * c) • (1 : EuclideanCliffordAlgebra m) :=
  hP.exists_tendsto_scalar_principalValue_U_add_V hm hpm hS hSs hSh hφ hcs

/-- **[BDKD05b, §3], p. 913; [BDKD05bb, (5.1)], p. 12**: `Pv ωS_{p+1}(ω)/r^m = −(W_{−m−p,p} − T_{−m−p,p})/(2(p + 1))` -/
theorem equation_5_1_omegaS {m p : ℕ} (hm : 0 < m) (hp : 2 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous (p - 1) P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∃ c : Fin m → ℝ, (∀ j, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (((euclideanNorm y)⁻¹ • y) j * S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 (c j))) ∧
      (-(1 / (2 * (p : ℝ)))) • (sphericalMonogenicW m (p - 1) P (-(m : ℝ) - p + 1) φ -
        sphericalMonogenicT m (p - 1) P (-(m : ℝ) - p + 1) φ) =
        ∑ j, c j • euclideanCliffordGenerator j :=
  tendsto_sphericalHarmonicU_principalValue hm hp hP hS hSs hSh hφ hcs

/-- **[BDKD05bb, (5.2)], p. 12**: the cancellation `∫_{S^{m−1}} Ω(ω) dω = 0` -/
theorem equation_5_2_b {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    (1 ≤ p → ∑ k, (∫ u, P k (euclideanSpaceEquiv m u) ∂sphereMeasure m) •
        euclideanCliffordGenerator k = 0) ∧
      (1 < p + m → ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (euclideanCliffordGenerator i * euclideanCliffordGenerator k) = 0) ∧
      (1 < p + m → ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (euclideanCliffordGenerator k * euclideanCliffordGenerator i) = 0) ∧
      (1 ≤ p → ∑ i, ∑ k, ∑ j, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u) *
        (euclideanSpaceEquiv m u) j ∂sphereMeasure m) •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k *
            euclideanCliffordGenerator j) = 0) :=
  sum_integral_sphere_sphericalMonogenicKernels hP

/-- **[BDKD05bb, (5.3)], p. 12**: `F[T_{−m−p,p}] = i^{−p}π^{m/2}Γ(p/2)/Γ((m + p)/2) P_p(ω)` -/
theorem equation_5_3_T_b {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (∑ k, P k x • euclideanCliffordGenerator k)) fun x =>
      (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        Real.Gamma (((m : ℝ) + p) / 2) : ℝ) : ℂ) * ℓ (∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_T hm hp ℓ

/-- **[BDKD05bb, (5.3)], p. 12**: `F[U_{−m−p,p}] = i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) ωP_p(ω)` -/
theorem equation_5_3_U_b {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        ∑ k, P k x • euclideanCliffordGenerator k)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_U hm ℓ

/-- **[BDKD05bb, (5.3)], p. 12**: `F[V_{−m−p,p}] = i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) P_p(ω)ω` -/
theorem equation_5_3_V_b {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ ((∑ k, P k x • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
        ℓ ((∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  hP.hasPrincipalValueFourier_V hm ℓ

/-- **[BDKD05bb, (5.3)], p. 12**: `F[W_{−m−p,p}]` -/
theorem equation_5_3_W_b {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x))
      fun x => (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) +
          ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_W hm hp ℓ

/-- **[BDKD05bb, (5.8)], p. 13**: `∂U*_{λ,p} = −2πT*_{λ−1,p}` -/
theorem equation_5_8_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (s : ℂ) :
    cliffordDiracLeft (fun ℓ => sphericalUStarCoord m p P b ℓ s) = fun ℓ =>
      (-(2 * Real.pi : ℂ)) • sphericalTStarDual m p P b ℓ (s - 1) :=
  hP.cliffordDiracLeft_sphericalUStar hb hm s

/-- **[BDKD05b, P(3)], p. 912; [BDKD05bb, P(3)], p. 11**: the Fourier symbol of the Hilbert kernel
is the bounded function `F[H] = iω`, read through `ℓ` (the abstract's form). -/
theorem property_3 {m : ℕ} (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (hilbertFamily m ℓ))
      (fun ξ => Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) :=
  isFunctionDist_fourier_hilbertFamily hm ℓ

/-- **[BDKD05bb, (5.5)], p. 13**: `T_{−m−p,p} ∗ T_{−m−p,p} = (−1)ᵖ/2ᵖ π^{m/2} Γ(m/2)/Γ(p)
[Γ(p/2)/Γ((m + p)/2)]² T_{−m,p}P_p(∂)`, `p ≥ 1`, `T_{−m−p,p} = Γ(p/2)/π^{p/2} T*_{−m−p,p}`,
`T_{−m,p} = Γ(p)/πᵖ T*_{−m,p}`, a genuine convolution. -/
theorem equation_5_5_b {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) :
    IsCliffordConvolution m
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        sphericalTStarDual m p P b ℓ (-m - p))
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        sphericalTStarDual m p P b ℓ (-m - p))
      (fun ℓ => ((-1) ^ p / 2 ^ p * (Real.pi : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma ((m : ℂ) / 2) /
          Complex.Gamma p * (Complex.Gamma ((p : ℂ) / 2) / Complex.Gamma (((m : ℂ) + p) / 2)) ^ 2) •
        polyDerivRight m P b p (fun ℓ => (Complex.Gamma p / (Real.pi : ℂ) ^ p) •
          sphericalTStarDual m p P b ℓ (-m)) ℓ) :=
  hP.isCliffordConvolution_hilbertT hb hm hp

/-- **[BDKD05bb, §5.1], p. 13**: `T_{−m−p,p}` coincides with its adjoint up to a minus sign when `p`
is even, on the symbol, for vector-valued `P_p`: `F[T*_{−m−p,p}] = σ_ℓ`,
`σ_ℓ(ξ) = (−i)ᵖ π^{(m+p)/2}/Γ((m + p)/2) |ξ|^{−p} ℓ(P_p(ξ))`, and
`conj σ_{ℓ ∘ conj} = (−1)^{p+1}σ_ℓ`
(`T_{−m−p,p} = Γ(p/2)/π^{p/2} T*_{−m−p,p}`, a positive multiple). -/
theorem section_5_1_adjoint_b {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    (∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      IsFunctionDist (𝓕 (sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-m - p)))
        (fun ξ => ((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) p) *
          ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) * (ℓ (polyAt m P euclideanCliffordGenerator ξ) : ℂ)))) ∧
    ∀ (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (ξ : EuclideanSpace ℝ (Fin m)),
      starRingEnd ℂ (((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) p) *
          ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) *
            ((ℓ ∘ₗ cliffordConj) (polyAt m P euclideanCliffordGenerator ξ) : ℂ))) =
        (-1) ^ (p + 1) * (((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) p) *
          ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) * (ℓ (polyAt m P euclideanCliffordGenerator ξ) : ℂ))) :=
  hP.isFunctionDist_fourier_tStar_adjoint hm

/-- **[BDKD05b, Proposition 3.1 (ii)], p. 913; [BDKD05bb, Proposition 5.1 (ii)], p. 13**:
`D_xC_p = P_p(∂)δ` in distributional sense, `D_x = ē₀∂`, for `P_p` homogeneous monogenic of degree
`p`, independent of `x₀`. -/
theorem proposition_5_1_ii {m p : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint (m + 1) → ℝ} {b : ι → EuclideanCliffordAlgebra (m + 1)}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (h0 : ∀ k x, coordDeriv 0 (P k) x = 0) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    cliffordDiracLeft (generalizedCauchyFamily m p P b)
        (ℓ ∘ₗ LinearMap.mulLeft ℝ (-euclideanCliffordGenerator 0)) =
      polyDerivLeft (m + 1) P b p (deltaFamily (m + 1)) ℓ :=
  hP.cauchyRiemann_generalizedCauchyFamily hb h0 ℓ

/-- **[BDKD05b, Proposition 3.1 (i), (iii)], p. 913; [BDKD05bb, Proposition 5.1 (i), (iii), (5.15)],
pp. 13–14**: for `p = 0`, `C₀` is the locally integrable Cauchy kernel `(1/a_{m+1}) x̄e₀/|x|^{m+1}`. -/
theorem proposition_5_1_iii {m : ℕ} (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    IsFunctionDist (generalizedCauchyFamily m 0 onePoly oneCoeff ℓ)
      (fun x => ((1 / cauchyConst (m + 1) 0 : ℝ) : ℂ) * ((‖x‖ : ℂ) ^ (-((m + 1 : ℕ) : ℂ)) *
        (ℓ (-vecAt (m + 1) x * euclideanCliffordGenerator 0) : ℂ))) :=
  isFunctionDist_generalizedCauchyFamily_zero ℓ

/-- **[BDKD05b, Proposition 3.1 (iii)], p. 913; [BDKD05bb, (5.15)], p. 14**: in the CK model,
`C₀` is the Cauchy kernel `E(x₀, x) = (1/a_{m+1})(x₀ − x)/|x₀ + x|^{m+1}` of [BDeS05]. -/
theorem proposition_5_1_iii_cauchyKernelE {m : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin m)) :
    ckGeneralizedCauchyKernel m 0 onePoly oneCoeff z =
      cauchyKernelE m (z.1, euclideanSpaceEquiv m z.2) :=
  ckGeneralizedCauchyKernel_zero z

/-- **[BDKD05bb, (5.16)], p. 14**: `E_p = (1/a_{m,p}) x̄P_p(x)/|x|^{m+2p} = −(1/(πa_{m,p}))
U*_{−m−2p+1,p}` satisfies `∂E_p = P_p(∂)δ`. -/
theorem equation_5_16_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) :
    cliffordDiracLeft (fun ℓ => (-(1 / (Real.pi * cauchyConst m p : ℂ))) •
      sphericalUStarCoord m p P b ℓ (-m - 2 * p + 1)) = polyDerivLeft m P b p (deltaFamily m) :=
  hP.cliffordDiracLeft_fundamentalP hb hm

/-- **[BDKD05bb, (5.27)], p. 16**: `lim_{x₀→0±} x₀P_p(x)/|x₀ + x|^{m+1+2p} = ±½a_{m+1,p}P_p(∂)δ`,
read through `ℓ`, on every Schwartz function (the kernel divided by `a_{m+1,p}`). -/
theorem equation_5_27_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ *
        (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p)) * x₀) • polyAt m P b x) : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ)) ∧
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ *
        (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p)) * x₀) • polyAt m P b x) : ℂ) * φ x)
      (𝓝[<] 0) (𝓝 (-((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ))) :=
  hP.tendsto_poissonPart hb hm ℓ φ

/-- **[BDKD05bb, (5.28)], p. 16**: `lim_{x₀→0±} e₀xP_p(x)/|x₀ + x|^{m+1+2p} = e₀ Fp ωP_p(ω)/r^{m+p}`,
in the CK model and normalized: `−(1/a_{m+1,p}) xP_p(x)/|x₀ + x|^{m+1+2p} → ½H_p`, read through
`ℓ`, on every Schwartz function. -/
theorem equation_5_28_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ *
        (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p))) • -(vecAt m x * polyAt m P b x)) : ℂ) *
          φ x)
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) :=
  hP.tendsto_conjPoissonPart hb hm ℓ φ

/-- **[BDKD05b, Proposition 3.2], p. 913; [BDKD05bb, Proposition 5.3, (5.25)–(5.26), (5.29)],
pp. 15–16**: `C_p(0±, x) = lim_{x₀→0±} C_p(x₀, x) = ±½P_p(∂)δ(x) + ē₀½H_p(x)`,
`H_p = (2/a_{m+1,p}) Fp ω̄P_p(ω)/r^{m+p} = −(2/a_{m+1,p})U*_{−m−2p,p}`, in the CK model (no `ē₀`),
read through `ℓ`, on every Schwartz function. -/
theorem proposition_5_3 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (ckGeneralizedCauchyKernel m p P b (x₀, x)) : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ +
        (1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) ∧
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (ckGeneralizedCauchyKernel m p P b (x₀, x)) : ℂ) * φ x)
      (𝓝[<] 0) (𝓝 (-((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ) +
        (1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) :=
  hP.tendsto_ckGeneralizedCauchyKernel hb hm ℓ φ

/-- **[BDKD05bb, (5.31)], p. 16**: `F[H_p] = −(2/a_{m+1,p}) i^{−p−1}U*_{0,p}`. -/
theorem equation_5_31_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (hilbertPFamily m p P b ℓ) =
      (-(2 / (cauchyConst (m + 1) p : ℂ)) * (-Complex.I) ^ (p + 1)) •
        sphericalUStarCoord m p P b ℓ 0 :=
  hP.fourier_hilbertPFamily hb hm ℓ

/-- **[BDKD05bb, (5.31)], p. 16, as a function**: `F[H_p] = i(2πi)ᵖ ωP_p(ξ)`, a polynomial of degree
`p` times the bounded `iω`, `ωP_p(ξ) = ξP_p(ξ)/|ξ|` (`hilbertPSymbol`). -/
theorem equation_5_31_function_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (hilbertPFamily m p P b ℓ)) fun ξ =>
      Complex.I * (2 * Real.pi * Complex.I) ^ p * (ℓ (hilbertPSymbol m P b ξ) : ℂ) :=
  hP.isFunctionDist_fourier_hilbertPFamily_symbol hb hm ℓ

/-- **[BDKD05bb, (5.35)], p. 17**: `𝓗[P_p(∂)f] = 𝓗_p[f]`, as the kernel identity
`H P_p(∂) = H_p`, i.e. `−(2/a_{m+1})U*_{−m,0}P_p(∂) = −(2/a_{m+1,p})U*_{−m−2p,p}`. -/
theorem equation_5_35_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) :
    polyDerivRight m P b p (hilbertFamily m) = hilbertPFamily m p P b :=
  hP.polyDerivRight_hilbertFamily hb hm

/-- **[BDKD05bb, (5.36)], p. 17**: `𝓗[𝓗_p[f]] = P_p(∂)f`, as the kernel identity `H ∗ H_p =
P_p(∂)δ`, a genuine convolution. -/
theorem equation_5_36_b {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) :
    IsCliffordConvolution m (hilbertFamily m) (hilbertPFamily m p P b)
      (polyDerivLeft m P b p (deltaFamily m)) :=
  hP.isCliffordConvolution_hilbertFamily_hilbertPFamily hb hm

/-- **[BDKD05bb, Proposition 5.4, (5.33)–(5.36)], pp. 16–17**: the
generalized Cauchy transform maps `W₂ⁿ(ℝ^m; R_{0,m})`, `n ≥ p`, into the Hardy space: the boundary
value `½P_p(∂)f + ½𝓗_p[f]` (5.33), `𝓗_p[f] = H_p ∗ f` a genuine convolution, is square integrable
(C1) and fixed by `𝓗` (C2) of (5.32). -/
theorem proposition_5_4_b {m p n : ℕ} (hm : 0 < m) (hpn : p ≤ n) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {u : Finset (Fin m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)} (hu : IsCoordSobolev m n u) :
    ∃ W : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
      IsCliffordConvolution m (hilbertPFamily m p P b) (cliffordOfCoords m u) W ∧
      IsCliffordHardyBoundary m fun ℓ =>
        (1 / 2 : ℂ) • polyDerivLeft m P b p (cliffordOfCoords m u) ℓ + (1 / 2 : ℂ) • W ℓ :=
  hP.hilbertPFamily_conv_mem_hardy hb hm (by exact_mod_cast hpn) hu

/-- **[BDKD05b, §3], p. 914; [BDKD05bb, §5.2, p. 16, and Corollary 5.5], p. 17**: `𝓗_p` is a
bounded linear operator `W₂ⁿ → W₂^{n−p}`, `n ≥ p`: `𝓗_p[f] = H_p ∗ f` is a genuine convolution with
coordinates in `W₂^{n−p}`, and `‖(1 + |ξ|²)^{(n−p)/2}F[ℓ(𝓗_p f)]‖₂ ≤ C ∑_J ‖(1 + |ξ|²)^{n/2}𝓕f_J‖₂`
with `C` independent of `f` (the Sobolev norms on the Fourier side). -/
theorem corollary_5_5 {m p n : ℕ} (hm : 0 < m) (hpn : p ≤ n) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ C, 0 ≤ C ∧ ∀ (u : Finset (Fin m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
      (û : Finset (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ),
      (∀ J, IsFunctionDist (𝓕 (u J)) (û J)) →
      (∀ J, MemLp (fun ξ => (sobolevWeight n ξ : ℂ) * û J ξ) 2) →
      ∃ W : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
        IsCliffordConvolution m (hilbertPFamily m p P b) (cliffordOfCoords m u) W ∧
        (∀ ℓ', TemperedDistribution.MemSobolev ((n : ℝ) - p) 2 (W ℓ')) ∧
        ∃ ŵ : EuclideanSpace ℝ (Fin m) → ℂ, IsFunctionDist (𝓕 (W ℓ)) ŵ ∧
          eLpNorm (fun ξ => (sobolevWeight ((n : ℝ) - p) ξ : ℂ) * ŵ ξ) 2 ≤
            ENNReal.ofReal C * ∑ J, eLpNorm (fun ξ => (sobolevWeight n ξ : ℂ) * û J ξ) 2 :=
  hP.hilbertPFamily_conv_sobolev_bound hb hm (by exact_mod_cast hpn) ℓ

/-- **[BDKD05b, §3], p. 914; [BDKD05bb, Remark 5.6, (5.37)], p. 18**, with the constants corrected
(the printed ones fail, `remark_5_6_printed`): `H_p = −Γ((m + p)/2)/(π^{m/2}Γ(p/2)) ∂ᵖT_{−m−p,p}`
for odd `p`, `H_p = −Γ((m + p + 1)/2)/(π^{m/2}Γ((p + 1)/2)) ∂ᵖU_{−m−p,p}` for even `p`,
`T_{−m−p,p} = Γ(p/2)/π^{p/2} T*_{−m−p,p}`, `U_{−m−p,p} = Γ((p + 1)/2)/π^{(p+1)/2} U*_{−m−p,p}`,
`∂ᵖ` the `p`-fold left Dirac operator, as kernel identities (`𝓗_p[f] = ē₀H_p ∗ f`). -/
theorem remark_5_6 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) :
    (Odd p → hilbertPFamily m p P b = fun ℓ =>
      ((-(Real.Gamma (((m : ℝ) + p) / 2) /
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2))) : ℝ) : ℂ) •
        cliffordDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
            sphericalTStarDual m p P b ℓ (-m - p)) ℓ) ∧
    (Even p → hilbertPFamily m p P b = fun ℓ =>
      ((-(Real.Gamma (((m : ℝ) + p + 1) / 2) /
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2))) : ℝ) : ℂ) •
        cliffordDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
            sphericalUStarCoord m p P b ℓ (-m - p)) ℓ) :=
  hP.hilbertPFamily_eq_iterate hb hm

/-! ### Errata -/

/-- **[BDKD05bb, §2], p. 4, as printed**: the outer spherical monogenics `Q_p(ω) = ωP_p(ω)`, the restriction of `Q_p(x) = x̄P_p(x)/|x|^{m+2p}`, fail: the restriction is `−ωP_p(ω)` (as in [BDKDE05b]) -/
theorem section_2_outer_b_printed :
    ¬ ∀ n k : ℕ, ∀ P ∈ homogeneousMonogenicSubmodule n k, ∀ u : EuclideanPoint n,
      euclideanNorm u = 1 →
      (euclideanNorm u ^ (n + 2 * k))⁻¹ •
          (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) u) *
            cliffordPolynomialRealize n P u) =
        CliffordAlgebra.ι (euclideanQuadraticForm n) u * cliffordPolynomialRealize n P u :=
  not_outerSphericalMonogenic_restrict_printed

/-- **[BDKD05bb, P(3)], p. 11, as printed**: `F[H] = (2i/a_{m+1})ω` fails; the symbol is `iω`
(`property_3`, as [BDKD05b, p. 912] prints it); at `m = 1`, `a₂ = 2π`. -/
theorem property_3_b_printed :
    ¬ ∀ m : ℕ, 0 < m → ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      IsFunctionDist (𝓕 (hilbertFamily m ℓ))
        (fun ξ => (2 * Complex.I / (cauchyConst (m + 1) 0 : ℂ)) *
          ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) :=
  not_forall_fourier_hilbertFamily_printed

/-- **[BDKD05bb, Lemma 5.2, (5.17)], p. 15, as printed**: `lim_{x₀→0+} x₀/|x₀ + x|^{m+1+2p} =
(1/(2^{p+1}p!)) a_{m+1,p}∂^{2p}δ` fails for every `p ≥ 1` (and every `m ≥ 1`): against a bump
equal to `1` near `0` the pairing grows like `x₀^{−2p}`, so no limit exists; the proof cancels `x`
in `x·A = x·B`. The case `p = 0` is (5.18) (`equation_4_7_b`). -/
theorem lemma_5_2_b_printed :
    ¬ ∀ m p : ℕ, 0 < m → ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ L : ℝ, Tendsto (fun x₀ : ℝ => ∫ x, x₀ * (x₀ ^ 2 + ‖x‖ ^ 2) ^
        (-((finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) + 1 + 2 * p) / 2) * φ x) (𝓝[>] 0) (𝓝 L) :=
  not_forall_exists_tendsto_poissonPower_printed

/-- **[BDKD05bb, proof of Proposition 5.4], p. 17, as printed**: "`H_p ∈ L₁`" fails; at `p = 0`,
`m = 1` the Hilbert kernel `(2/a₂)x̄/|x|² = −(1/π)e₁/x` of the line is not integrable. -/
theorem proposition_5_4_b_printed : ¬ Integrable (fun x : ℝ => x⁻¹) :=
  not_integrable_inv

/-- **[BDKD05b, P(2)], p. 912, as printed**: "`𝓗[f(ay)](x) = 𝓗[f](ax)`, for all `a ∈ ℝ`" fails
(already for `a ≠ 0`): at `a = −1`, `𝓗[f(−·)](x) = −𝓗[f](−x)` (`property_2_reflection`), and at
`m = 1` a bump `φ ≥ 0` about `2` has `𝓗[φ](0) ≠ 0`; the journal [BDKD05bb, P(2)], p. 11, has
`a > 0` (`property_2`). -/
theorem property_2_printed :
    ¬ ∀ m : ℕ, 1 ≤ m → ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, CliffordSmooth f →
      HasCompactSupport (cliffordCoordinates f) → ∀ a : ℝ, a ≠ 0 → ∀ x : EuclideanPoint m,
        hilbertTransform m (fun y => f (a • y)) x = hilbertTransform m f (a • x) :=
  not_forall_hilbertTransform_comp_smul_printed

/-- **[BDKD05b, Proposition 3.1 (i)], p. 913; [BDKD05bb, Proposition 5.1 (i)], p. 13, as printed**:
"`C_p ∈ L₁^loc(ℝ^{m+1}; R_{0,m+1})` for all `p`" fails for `p ≥ 1`: `|C_p(x)| ~ |x|^{−m−p}`; at
`m = 2`, `p = 1`, `P = (0, x₂, x₁)` (`x₂e₁ + x₁e₂`, not depending on `x₀`), a coordinate of the
function (5.6) `(1/a_{3,1}) x̄e₀P₁(x)/|x|⁵` is homogeneous of degree `−3` on `ℝ³`, continuous and
nonzero at `e₁`, hence not locally integrable. -/
theorem proposition_5_1_i_printed :
    ¬ ∀ (m p : ℕ) (ι : Type) [Fintype ι] (P : ι → EuclideanPoint (m + 1) → ℝ)
      (b : ι → EuclideanCliffordAlgebra (m + 1)), IsCliffordMonogenicHomogeneous p P b →
      LinearIndependent ℝ b → (∀ k x, coordDeriv 0 (P k) x = 0) →
      ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1)),
        LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) => 1 / cauchyConst (m + 1) p *
          (‖x‖ ^ (-((m + 1 + 2 * p : ℕ) : ℝ)) *
            ℓ (-vecAt (m + 1) x * euclideanCliffordGenerator 0 * polyAt (m + 1) P b x))) volume :=
  fun h => not_forall_locallyIntegrable_generalizedCauchyKernel_printed fun p ι _ P b =>
    h 2 p ι P b

/-- **[BDKD05b, §3], p. 913; [BDKD05bb, §5.1], p. 13, as printed**: "`T_{−m−p,p} ∗ f` does not
satisfy an analogue of property `P(4)`" (`𝓗² = 1`; the abstract: the generalized transforms "do not
satisfy P(4)–P(6)"), read as: no multiple `cT_{−m−p,p}`, `c ≠ 0`, is its own convolution inverse —
fails for `m = 2`, `p = 1`, `P = (x₁, x₀)`, where `P(ξ)² = −|ξ|²` makes the factor
`T_{−m,p}P_p(∂)` of (5.5) a multiple of `δ`: `(T_{−3,1}/(2π)) ∗ (T_{−3,1}/(2π)) = δ`. -/
theorem section_5_1_property_4_printed :
    ¬ ∀ (m p : ℕ) (P : Fin m → EuclideanPoint m → ℝ), IsVectorMonogenicHomogeneous p P → 0 < m →
      1 ≤ p → ¬ ∃ c : ℂ, c ≠ 0 ∧
        IsCliffordConvolution m
          (fun ℓ => c • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-m - p))
          (fun ℓ => c • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-m - p))
          (deltaFamily m) :=
  fun h => not_forall_not_isCliffordConvolution_tStar_printed fun p P hP hp =>
    h 2 p P hP two_pos hp

/-- **[BDKD05b, §3], p. 914; [BDKD05bb, Remark 5.6, (5.37)], p. 18, as printed**: the constants
`−1/(2^{(p+1)/2}(p − 2)!!) Γ((m + p)/2)/Γ((m + 2p + 1)/2)` (odd `p`, `∂ᵖT_{−m−p,p}`) and
`1/(2^{p/2}(p − 1)!!) Γ((m + p + 1)/2)/Γ((m + 2p + 1)/2)` (even `p`, `∂ᵖU_{−m−p,p}`) fail: at
`m = 2`, `p = 1`, `P = (x₁, x₀)` the printed constant is `−1/3`, the true one `−1/(2π)` (`remark_5_6`), and
`H₁ ≠ 0`; in general the true constants are `−Γ((m + p)/2)/(π^{m/2}Γ(p/2))` and
`−Γ((m + p + 1)/2)/(π^{m/2}Γ((p + 1)/2))`. -/
theorem remark_5_6_printed :
    ¬ ∀ (m p : ℕ) (P : Fin m → EuclideanPoint m → ℝ), IsVectorMonogenicHomogeneous p P → 0 < m →
      (Odd p → hilbertPFamily m p P euclideanCliffordGenerator = fun ℓ =>
        ((-(1 / (2 ^ ((p + 1) / 2) * ((p - 2).doubleFactorial : ℝ))) *
            (Real.Gamma (((m : ℝ) + p) / 2) / Real.Gamma (((m : ℝ) + 2 * p + 1) / 2)) : ℝ) : ℂ) •
          cliffordDiracLeft^[p] (fun ℓ =>
            ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
              sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-m - p)) ℓ) ∧
      (Even p → hilbertPFamily m p P euclideanCliffordGenerator = fun ℓ =>
        (((1 / (2 ^ (p / 2) * ((p - 1).doubleFactorial : ℝ))) *
            (Real.Gamma (((m : ℝ) + p + 1) / 2) /
              Real.Gamma (((m : ℝ) + 2 * p + 1) / 2)) : ℝ) : ℂ) •
          cliffordDiracLeft^[p] (fun ℓ =>
            ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
              sphericalUStarCoord m p P euclideanCliffordGenerator ℓ (-m - p)) ℓ) :=
  fun h => not_forall_hilbertPFamily_eq_iterate_printed fun p P hP => h 2 p P hP two_pos

end CliffordAnalysis.BDKD05b

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.AppellSequence
public import CliffordAnalysis.Axial.ShiftedAppellSequence
public import CliffordAnalysis.CKSmooth.Leibniz
public import CliffordAnalysis.GeneralizedPower.TwoSidedCKExtension
public import CliffordAnalysis.GeneralizedTaylor.AnalyticCKExtensionGlobal

/-!
# [Pen13]: Shifted Appell sequences in Clifford analysis

D. Peña Peña, "Shifted Appell sequences in Clifford analysis," *Results in Mathematics* 63(3–4),
1145–1157, 2013, doi:10.1007/s00025-012-0259-5 (read in the preprint arXiv:1102.4373v1, 8 pages;
page numbers below are the preprint's).

The paper's numbered results and claim-making displays, stated as the paper states them, each
proved by one declaration of the library. The setting: `ℝ_{0,m}` (`EuclideanCliffordAlgebra m`,
`m` written `n` below as in the library); the polynomials on `ℝ^{m+1}` are `CKPolynomial n`, those
on `ℝᵐ` `CliffordPolynomial n`; `∂ₓ = ∂ₓ₀ + ∂ₓ` is `ckDirac`, `∂̄ₓ = ∂ₓ₀ − ∂ₓ` `ckConjugateDirac`,
`∂ₓ` on `ℝᵐ` `polynomialDirac` (and `smoothDirac` on functions); `CK` is `ckExtension`, the
restriction to `x₀ = 0` `ckBoundaryEval`, `x₀ʲ` times a lifted polynomial `ckScalarPolynomialMul
(X none ^ j) (ckBoundaryLift ·)`, `xᵗ·` `polynomialPositionPower t`; `P(k)` is
`homogeneousCliffordSubmodule n k`, `M⁺(k)` `homogeneousMonogenicSubmodule n k` (or a
`P ∈ P(k)` with `PolynomialMonogenic P`), the homogeneous polynomials of degree `k` on `ℝ^{m+1}`
`homogeneousCKSubmodule n k`; `β_k(t)` is `positionPowerDiracConstant n k t`; the shifted Appell
condition (1) is `IsShiftedAppellSequence`, `λ^{k,ν}_n` `shiftedAppellLambda n (k − ν) ν n`,
`μ^{k,ν}_j` `shiftedAppellMu n (k − ν) ν j`, `M^{k,ν}_n` `shiftedAppellSequence n (k − ν) ν P n`.

Where the formal statements depart from the paper:

* `m ≥ 1` throughout §§2–3 and in Theorem 1 (for `m = 0` the monogenic polynomials are the
  constants and no nonzero constant starts a shifted Appell sequence); Theorem 3 for `m ≥ 1`;
* Theorem 2 for analytic `g` is stated, as in [PSS17b], as existence and uniqueness on an
  `x₀`-normal neighbourhood of `ℝᵐ` (analytic: a convergent multiple power series near every point)
  with the series near `x₀ = 0`; on all of `ℝ^{m+1}` as printed it holds for polynomial `g` (the
  case the paper uses) and fails in general (erratum below); the Remark and (5) are stated for
  polynomials, the case used;
* "degree `κ`" of a polynomial on `ℝ^{m+1}` is read as: its homogeneous components of degree `> κ`
  vanish (`ckHomogeneousComponent`); a polynomial sequence (index = degree) as: the component of
  degree `n` of `Pₙ` is nonzero and those of higher degree vanish;
* the Euler polynomials of p. 2 are defined by the recursion `Eₙ = tⁿ − ½ ∑_{k<n} C(n, k) E_k`; the
  Hermite polynomials are the probabilists' `Heₙ` (the physicists' `Hₙ′ = 2n Hₙ₋₁` are no Appell
  sequence);
* the Remark of p. 6 compares with formula (8) of the preprint [18] = arXiv:1102.1833v1, read in
  its HTML rendering: `Mₙᵏ = n!/∏_{s=0}^{n} β_k(s) CK[xⁿPₖ]` with `β_k(0) = 1`.

Errata (`…_printed`): Theorem 2 as printed (every function analytic in `ℝᵐ` has a monogenic
extension to `ℝ^{m+1}`) is false; `g(x₁) = (1 + x₁²)⁻¹`, `m = 1`, has none.

This file is [Pen13]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Filter Polynomial
open scoped Topology

open ClassicalAnalysis

namespace CliffordAnalysis.Pen13

/-! ## §1 Preliminaries -/

/-- **[Pen13, p. 1]**: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_1_relations {n : ℕ} (j k : Fin n) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j =
      if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[Pen13, p. 1]**: `dim ℝ_{0,m} = 2ᵐ`. -/
theorem section_1_dimension (n : ℕ) :
    Module.finrank ℝ (EuclideanCliffordAlgebra n) = 2 ^ n :=
  finrank_euclideanCliffordAlgebra n

/-- **[Pen13, p. 2]**: `Δₓ = ∂ₓ∂̄ₓ`. -/
theorem section_1_laplace {n : ℕ} (f : CKPolynomial n) :
    ckDirac (ckConjugateDirac f) = ckLaplacian f :=
  ckDirac_ckConjugateDirac f

/-- **[Pen13, p. 2]**: `Δₓ = ∂̄ₓ∂ₓ`. -/
theorem section_1_laplace' {n : ℕ} (f : CKPolynomial n) :
    ckConjugateDirac (ckDirac f) = ckLaplacian f :=
  ckConjugateDirac_ckDirac f

/-- **[Pen13, p. 2]**: every monogenic function is harmonic. -/
theorem section_1_harmonic {n : ℕ} {f : CKPolynomial n} (hf : ckDirac f = 0) :
    ckLaplacian f = 0 :=
  ckLaplacian_eq_zero_of_ckDirac_eq_zero hf

/-- **[Pen13, p. 2]**: the hypercomplex derivative of a monogenic `f`: `½∂̄ₓf = ∂ₓ₀f = −∂ₓf`. -/
theorem section_1_hypercomplex_derivative {n : ℕ} {F : CKPolynomial n} (hF : ckDirac F = 0) :
    (1 / 2 : ℝ) • ckConjugateDirac F = ckTimeDerivative F ∧
      ckTimeDerivative F = -ckSpatialDirac F :=
  half_smul_ckConjugateDirac_of_ckDirac_eq_zero hF

/-- **[Pen13, p. 2]**: `{tⁿ}` is an Appell sequence. -/
theorem section_1_appell_pow {R : Type*} [CommRing R] [IsDomain R] [CharZero R] :
    IsAppellSequence fun n => (X : R[X]) ^ n :=
  isAppellSequence_X_pow

/-- **[Pen13, p. 2]**: the Bernoulli polynomials form an Appell sequence. -/
theorem section_1_appell_bernoulli : IsAppellSequence (bernoulli : ℕ → ℚ[X]) :=
  isAppellSequence_bernoulli

/-- **[Pen13, p. 2]**: the Euler polynomials form an Appell sequence. -/
theorem section_1_appell_euler : IsAppellSequence eulerPolynomial :=
  isAppellSequence_eulerPolynomial

/-- **[Pen13, p. 2]**: the Hermite polynomials form an Appell sequence. -/
theorem section_1_appell_hermite : IsAppellSequence (hermite : ℕ → ℤ[X]) :=
  isAppellSequence_hermite

/-- **[Pen13, p. 3]**: the first term of a polynomial sequence is a constant. -/
theorem section_1_constant_first_term {n : ℕ} {M : ℕ → CKPolynomial n}
    (hM : IsCKPolynomialSequence M) : ∃ a, M 0 = CKPolynomial.tmul a 1 :=
  hM.exists_eq_tmul

/-- **[Pen13, p. 3]**: the shifted Appell sequences are closed under addition. -/
theorem section_1_module_add {n : ℕ} {M N : ℕ → CKPolynomial n}
    (hM : IsShiftedAppellSequence M) (hN : IsShiftedAppellSequence N) :
    IsShiftedAppellSequence (M + N) :=
  hM.add hN

/-- **[Pen13, p. 3]**: the shifted Appell sequences are closed under right multiplication by
Clifford numbers. -/
theorem section_1_module_mul {n : ℕ} {M : ℕ → CKPolynomial n} (hM : IsShiftedAppellSequence M)
    (a : EuclideanCliffordAlgebra n) : IsShiftedAppellSequence fun j => ckRightMul a (M j) :=
  hM.rightMul a

/-- **[Pen13, p. 3]**: a monogenic polynomial `P_κ` of degree `κ` is `∑_{k=0}^{κ} P_k`, `P_k`
homogeneous monogenic of degree `k`. -/
theorem section_1_decomposition {n : ℕ} {F : CKPolynomial n} {κ : ℕ} (hF : ckDirac F = 0)
    (hκ : ∀ d, κ < d → ckHomogeneousComponent d F = 0) :
    F = ∑ d ∈ Finset.range (κ + 1), ckHomogeneousComponent d F ∧
      ∀ d, ckHomogeneousComponent d F ∈ homogeneousCKSubmodule n d ∧
        ckDirac (ckHomogeneousComponent d F) = 0 :=
  eq_sum_ckHomogeneousComponent_of_ckDirac_eq_zero hF hκ

/-- **[Pen13, Theorem 1], p. 3**: every homogeneous monogenic polynomial `P_k` of degree `k` in
`ℝ^{m+1}` is the first term `M₀` of a shifted Appell sequence (of homogeneous polynomials). -/
theorem theorem_1 {n : ℕ} (hn : n ≠ 0) {k : ℕ} {F : CKPolynomial n}
    (hF : F ∈ homogeneousCKSubmodule n k) (hD : ckDirac F = 0) :
    ∃ M : ℕ → CKPolynomial n, IsShiftedAppellSequence M ∧ M 0 = F ∧
      ∀ j, M j ∈ homogeneousCKSubmodule n (k + j) :=
  exists_isShiftedAppellSequence_of_mem_homogeneousCKSubmodule hn hF hD

/-- **[Pen13, Abstract]**: every monogenic polynomial in `ℝ^{m+1}` is the first term of a shifted
Appell sequence. -/
theorem abstract {n : ℕ} (hn : n ≠ 0) {F : CKPolynomial n} (hD : ckDirac F = 0) :
    ∃ M : ℕ → CKPolynomial n, IsShiftedAppellSequence M ∧ M 0 = F :=
  exists_isShiftedAppellSequence hn hD

/-! ## §2 Some fundamental results -/

/-- **[Pen13, (2)], p. 4**: `∂ₓ(φg) = ∂ₓ(φ)g + φ(∂ₓg)` for a real `φ`. -/
theorem equation_2 {m : ℕ} {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} {c : EuclideanPoint m → ℝ} (hc : DifferentiableAt ℝ c x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothDirac (fun y => c y • g y) x =
      smoothDirac (fun y => c y • (1 : EuclideanCliffordAlgebra m)) x * g x +
        c x • smoothDirac g x :=
  smoothDirac_smul_apply hc hg

/-- **[Pen13, (3)], p. 4**: `∂ₓ(fg) = (∂ₓf)g − f(∂ₓg) − 2∑ⱼ fⱼ ∂ₓⱼg` for a vector field `f`. -/
theorem equation_3 {m : ℕ} {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} {f : EuclideanPoint m → EuclideanPoint m} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) (f y) * g y) x =
      smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) (f y)) x * g x -
          CliffordAlgebra.ι (euclideanQuadraticForm m) (f x) * smoothDirac g x -
        (2 : ℝ) • ∑ j, f x j • smoothPartial j g x :=
  smoothDirac_vector_mul_apply hf hg

/-- **[Pen13, (4)], p. 4**: `∂ₓ(x^{t+1}P_k) = −β_k(t + 1) xᵗ P_k` for `P_k ∈ M⁺(k)`. -/
theorem equation_4 {n k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (t : ℕ) :
    polynomialDirac (polynomialPositionPower (t + 1) M) =
      -(positionPowerDiracConstant n k (t + 1) • polynomialPositionPower t M) :=
  polynomialDirac_polynomialPositionPower_succ hM hmono t

/-- **[Pen13, Theorem 2], p. 4, as printed, is false**: not every function analytic in `ℝᵐ` has a
monogenic extension to `ℝ^{m+1}`. -/
theorem theorem_2_printed :
    ¬ ∀ (m : ℕ), 1 ≤ m → ∀ g : EuclideanPoint m → EuclideanCliffordAlgebra m,
      (∀ y, HasMultiPowerSeriesAt g y) →
        ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
          SmoothCKMonogenicOnNhd F univ ∧ ∀ x, F (0, x) = g x :=
  not_forall_exists_smoothCKMonogenicOnNhd_univ_printed

/-- **[Pen13, Theorem 2], p. 4**: a function analytic in an open `Ω ⊆ ℝᵐ` (in particular in `ℝᵐ`)
has a monogenic extension to an `x₀`-normal neighbourhood of `Ω`. -/
theorem theorem_2 {n : ℕ} (hn : n ≠ 0) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ (U : Set (ℝ × EuclideanPoint n)), IsX0NormalNhd Ω U ∧
      ∃ (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n),
        SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hn hΩ hf

/-- **[Pen13, Theorem 2], p. 4**: the extension is unique; with the Remark of p. 4, a monogenic
function is determined by its restriction to `x₀ = 0`. -/
theorem theorem_2_unique {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanPoint n)}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsX0NormalNhd Ω U)
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (h₁ : SmoothCKMonogenicOnNhd F₁ U) (h₂ : SmoothCKMonogenicOnNhd F₂ U)
    (h : ∀ x ∈ Ω, F₁ (0, x) = F₂ (0, x)) : EqOn F₁ F₂ U :=
  hU.eqOn_of_smoothCKMonogenicOnNhd hn h₁ h₂ h

/-- **[Pen13, Theorem 2], p. 4**: `CK[g](x) = ∑ⱼ ((−x₀)ʲ/j!) ∂ₓʲ g(x)` near `x₀ = 0`. -/
theorem theorem_2_series {m : ℕ} (hm : 1 ≤ m) {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hΩU : ∀ x ∈ Ω, ((0 : ℝ), x) ∈ U)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hFg : ∀ x ∈ Ω, F (0, x) = g x)
    {x : EuclideanPoint m} (hx : x ∈ Ω) :
    ∀ᶠ x₀ in 𝓝 (0 : ℝ),
      HasSum (fun j => euclideanCliffordCoordinateEquiv m
          (((-x₀) ^ j / (j.factorial : ℝ)) • smoothDirac^[j] g x))
        (euclideanCliffordCoordinateEquiv m (F (x₀, x))) :=
  eventually_hasSum_ckSeries hm hU hF hΩ hΩU hFg hx

/-- **[Pen13, Theorem 2], p. 4, for polynomial `g`**: `CK[g]` is the unique monogenic extension of
`g` to `ℝ^{m+1}`, `CK[g] = ∑ⱼ ((−x₀)ʲ/j!) ∂ₓʲ g`. -/
theorem theorem_2_polynomial {n : ℕ} (g : CliffordPolynomial n) :
    (ckDirac (ckExtension g) = 0 ∧ ckBoundaryEval (ckExtension g) = g) ∧
      (∀ F : CKPolynomial n, ckDirac F = 0 → ckBoundaryEval F = g → F = ckExtension g) ∧
        ckExtension g =
          ∑ j ∈ Finset.range (polynomialDiracNilpotenceIndex g + 1),
            ((-1 : ℝ) ^ j / (j.factorial : ℝ)) •
              ckScalarPolynomialMul (MvPolynomial.X none ^ j)
                (ckBoundaryLift (polynomialDiracIterate j g)) :=
  ckExtension_spec g

/-- **[Pen13, Remark], p. 4**: `f = CK[f|_{x₀=0}]` for a monogenic `f`. -/
theorem remark_p4 {n : ℕ} (f : CKPolynomial n) (hf : ckDirac f = 0) :
    f = ckExtension (ckBoundaryEval f) :=
  eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero f hf

/-- **[Pen13, (5)], p. 4**: `½∂̄ₓCK[g] = −∂ₓCK[g] = −CK[∂ₓg]`. -/
theorem equation_5 {n : ℕ} (g : CliffordPolynomial n) :
    (1 / 2 : ℝ) • ckConjugateDirac (ckExtension g) = -ckSpatialDirac (ckExtension g) ∧
      -ckSpatialDirac (ckExtension g) = -ckExtension (polynomialDirac g) :=
  half_smul_ckConjugateDirac_ckExtension g

/-- **[Pen13, Theorem 3], p. 5 (Almansi–Fischer decomposition)**:
`P(k) = ⨁_{ν=0}^{k} x^ν M⁺(k − ν)`. -/
theorem theorem_3 {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (positionMonogenicPiece n d) ∧
      ⨆ s, positionMonogenicPiece n d s = (homogeneousCliffordSubmodule n d).restrictScalars ℝ :=
  cliffordFischer_internal_directSum hn d

/-! ## §3 Proof of the main result -/

/-- **[Pen13, p. 5]**: `M^{k,ν}₀ = CK[x^ν P_{k−ν}]
= (∑_{j=0}^{ν} (μ^{k,ν}_j/j!) x₀ʲ x^{ν−j}) P_{k−ν}`. -/
theorem section_3_first_term {n d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (hmono : PolynomialMonogenic P) (ν : ℕ) :
    ckExtension (polynomialPositionPower ν P) =
      ∑ j ∈ Finset.range (ν + 1), (shiftedAppellMu n d ν j / (j.factorial : ℝ)) •
        ckScalarPolynomialMul (MvPolynomial.X none ^ j)
          (ckBoundaryLift (polynomialPositionPower (ν - j) P)) :=
  ckExtension_polynomialPositionPower_eq_sum_shiftedAppellMu hP hmono ν

/-- **[Pen13, Lemma 1], p. 5**: `M^{k,ν}_n = λ^{k,ν}_n CK[x^{ν+n} P_{k−ν}]` is a shifted Appell
sequence. -/
theorem lemma_1 {n : ℕ} (hn : n ≠ 0) {d ν : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (hmono : PolynomialMonogenic P) :
    IsShiftedAppellSequence (shiftedAppellSequence n d ν P) :=
  isShiftedAppellSequence_shiftedAppellSequence hn hP hmono

/-- **[Pen13, Lemma 1], p. 5**: `M^{k,ν}_n` is homogeneous of degree `k + n`, `k = d + ν`. -/
theorem lemma_1_homogeneous {n d ν : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (j : ℕ) :
    shiftedAppellSequence n d ν P j ∈ homogeneousCKSubmodule n (d + ν + j) :=
  shiftedAppellSequence_mem_homogeneous hP j

/-- **[Pen13, Lemma 1, proof], p. 5**: the explicit form of `M^{k,ν}_n`. -/
theorem lemma_1_explicit {n : ℕ} (hn : n ≠ 0) {d ν : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (hmono : PolynomialMonogenic P) (j : ℕ) :
    shiftedAppellSequence n d ν P j =
      (j.factorial : ℝ) •
        (∑ i ∈ Finset.range j,
            (shiftedAppellLambda n d ν (j - i) / ((i.factorial : ℝ) * ((j - i).factorial : ℝ))) •
              ckScalarPolynomialMul (MvPolynomial.X none ^ i)
                (ckBoundaryLift (polynomialPositionPower (ν + j - i) P)) +
          ∑ i ∈ Finset.Icc j (ν + j), (shiftedAppellMu n d ν (i - j) / (i.factorial : ℝ)) •
              ckScalarPolynomialMul (MvPolynomial.X none ^ i)
                (ckBoundaryLift (polynomialPositionPower (ν + j - i) P))) :=
  shiftedAppellSequence_eq_sum hn hP hmono j

/-- **[Pen13, Lemma 1, proof], p. 6**: `β_{k−ν}(ν + n) λ^{k,ν}_n = n λ^{k,ν}_{n−1}`. -/
theorem lemma_1_step {n : ℕ} (hn : n ≠ 0) (d ν j : ℕ) :
    shiftedAppellLambda n d ν (j + 1) * positionPowerDiracConstant n d (ν + j + 1) =
      ((j : ℝ) + 1) * shiftedAppellLambda n d ν j :=
  shiftedAppellLambda_succ_mul hn d ν j

/-- **[Pen13, Remark], p. 6**: `{M^{k,0}_n}` is the sequence of [18]. -/
theorem remark_p6 (n d : ℕ) (P : CliffordPolynomial n) (j : ℕ) :
    shiftedAppellSequence n d 0 P j =
      ((j.factorial : ℝ) /
          ∏ s ∈ Finset.range (j + 1), if s = 0 then 1 else positionPowerDiracConstant n d s) •
        ckExtension (polynomialPositionPower j P) :=
  shiftedAppellSequence_zero_eq n d P j

/-- **[Pen13, proof of Theorem 1], p. 6**: the `P_{k−ν} ∈ M⁺(k − ν)` with
`P_k|_{x₀=0} = ∑_ν x^ν P_{k−ν}` are unique. -/
theorem theorem_1_proof_unique {n d : ℕ} (hn : 0 < n) {M M' : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s))
    (hM' : ∀ s ∈ Finset.range (d + 1), M' s ∈ homogeneousMonogenicSubmodule n (d - s))
    (heq : Finset.sum (Finset.range (d + 1)) (fun s => polynomialPositionPower s (M s)) =
      Finset.sum (Finset.range (d + 1)) (fun s => polynomialPositionPower s (M' s))) :
    ∀ s ∈ Finset.range (d + 1), M s = M' s :=
  homogeneousCliffordFischer_classical_unique hn hM hM' heq

end CliffordAnalysis.Pen13

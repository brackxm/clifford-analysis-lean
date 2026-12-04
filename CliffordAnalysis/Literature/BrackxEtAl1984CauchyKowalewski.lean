/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.CKBoundaryAnalytic
public import CliffordAnalysis.CKSmooth.PyramidCKExtension
public import CliffordAnalysis.CKSmooth.SphereCKExtension
public import CliffordAnalysis.CK.ConjugateDiracExtension
public import CliffordAnalysis.CKSmooth.SurfaceCKExtension
public import CliffordAnalysis.CKSmooth.FantappieRadonDomains

/-!
# [BDS84]: Cauchy–Kowalewski theorems in Clifford analysis: a survey

F. Brackx, R. Delanghe and F. Sommen, "Cauchy–Kowalewski theorems in Clifford analysis: a
survey," *Proceedings of the 11th Winter School*, Supplemento ai Rendiconti del Circolo Matematico
di Palermo, Serie II, numero 3, 55–70, 1984.

The survey's numbered results the library proves, each stated as the survey states it and proved
by one declaration of the library.  The setting: `A = Cl_{0,n}`, functions of
`x = (x₀, x⃗) ∈ ℝ × ℝⁿ` (`m = n`), `D = ∂₀ + ∑ eᵢ∂ᵢ` (`smoothCKDirac`), left monogenic functions
`SmoothCKMonogenicOnNhd`, read in coordinates (`ckCoordinates`); the Clifford norm is the
Euclidean norm of the coefficients, `|a|₀ = 2^{n/2}|a|` (`cliffordInnerZero`).

Where the formal statement departs from the survey:

* `m = n`; monogenic functions are `C^∞` by definition, where the survey asks `C¹`;
* §2's `|ab| ≤ 2^{n/2}|a||b|` is the squared form `(ab, ab)₀ ≤ (a, a)₀ (b, b)₀` of
  `|a|₀ = 2^{n/2}|a|`;
* "analytic in `Ω⃗`" is a multiple power series near every point (`HasMultiPowerSeriesAt`);
* Theorem 1 is stated for the bracketed series (2), in the Taylor terms `P_k f` (`ckTaylorTerm`),
  pointwise and uniformly on the compact subsets of the ball, the entire case on those of
  `ℝ^{m+1}`, and for the multiple series (1) on `B(0, (√2 − 1)R)` in the Dirac form of the
  library (`smoothDirac` on `ℝ^{n+1}`, values in `Cl_{0,n+1}`), as absolute convergence;
* Proposition 2 is stated for polynomials, where the series is finite;
* Theorem 3 is stated with the conclusion that the series (3) is monogenic on
  `C_{m+1}(0, 2^{−m/2}R)` and equals `f⃗` on `C_m`, the coefficients of `f⃗` given with `|·|₀`;
* the CK product (i)–(iv) is stated for polynomials, a real algebra on the monogenic CK
  polynomials;
* the exponential `E(t, x)` is stated as a monogenic function equal to `∏ⱼ exp(tⱼxⱼeⱼ)` on `x₀ = 0`;
* §7's analytic surface `Σ` (`IsAnalyticSurface`) is, near each of its points, the zero set of a
  function `φ` analytic on an open `U` with `Dφ ≠ 0` there, its unit normal `N = ∇φ/|∇φ|` on
  `Σ ∩ U`, so that `Σ` is embedded and oriented by `N`, as the survey's `N(p)` presumes; `g` is
  analytic in `Σ` (`IsSurfaceAnalytic`) when near each point of `Σ` its coordinates are the trace
  of a function analytic at that point;
* Definition 5 (i) asks `(p_x, n_x)` unique among the pairs whose normal segment (iii) lies in
  `ω` (`IsNormalNhd`): read among all `p ∈ Σ`, `t ∈ ℝ` (`IsNormalNhdPrinted`) no open set
  containing `Sᵐ` is normal (`definition_5_printed`), against the survey's own case `Σ = Sᵐ`;
  (iii)'s segment is taken closed, `p_x ∈ Σ ⊆ ω` anyway;
* Theorem 4's maximal normal neighbourhood is maximal under inclusion among the normal
  neighbourhoods carrying a monogenic extension of `g`, and the extension is unique on it;
* §7 is also stated for `Σ = Sᵐ`, the extension living on an annulus, for `Cl_{0,n+1}`-valued
  functions on `ℝ^{n+1}`; §8's optimality is stated for the three regions `Π(R)`, `Π̃(R)`,
  `Π*(R)`, and Theorem 6 for the polydisc `Λ(R)`, the data given by coefficients;
* §8's `Aᶜ = ℂ ⊗ A` is taken in coordinates (`ComplexCliffordCoordinates`), left multiplication
  by `eⱼ` the complexified one (`ccGenMul`), and an `Aᶜ`-valued function is left monogenic when
  its real and imaginary parts are (`ComplexCKMonogenicOn`); the kernel is monogenic in `u` in
  that sense (`section_8_kernel_monogenic`);
* `𝒪'_{(ℓ)}(Ω̄*; Aᶜ)` is read on scalar germs: a left `Aᶜ`-linear functional on `Aᶜ`-valued germs
  is determined by `T φ = T̃(φ · 1)`, `T̃(∑_A φ_A e_A) = ∑_A e_A T φ_A`, so `T` is an `Aᶜ`-valued
  `ℂ`-linear functional on the germs of holomorphic functions near `Ω̄*`, continuous for
  `lim ind_{ε > 0} 𝒪(Ω*_ε)` as `|T φ| ≤ C sup_K |φ|`, `K` a compact subset of `Ω*_ε`
  (`IsAnalyticFunctional`), and `⟨T_ζ, P(u, ζ)⟩ = T(P_∅(u, ·)) + ∑ⱼ eⱼ T(Pⱼ(u, ·))`
  (`fantappieRadon`); the multiple Taylor series is a family `b_β`, `β ∈ ℕ^{n+1}`, with
  `∑_β |u^β b_β| < ∞` and `∑_β u^β b_β = 𝒫(T)(u)`; `n ≥ 1`;
* `B*(0, R)` is the printed `{∑ⱼ |ζⱼ|² < R²}` (`hermitianBall`); Theorem 5 pairs it with
  `Π*(R) = {|x₀| + |x| < 1/R}` as [BDS82, 33.12] does, the printed `Π*(R⁻¹) = {|x₀| + |x| < R}`
  being refuted for `R = 2` (`theorem_5_ball_printed`);
* Theorem 6 extends `f⃗` from `Ω*_rest` to the region with that trace, `Π̃(R)` for `Λ(R)`, `Π(R)`
  for `Λ̃(R)` and `Π*(R⁻¹)` for `B*(0, R)`, as [BDS82, 33.16] does: the survey's "respectively"
  would pair `Λ(R)` with `Π(R)` and `Λ̃(R)` with `Π̃(R)`, whose traces are not `Ω*_rest`;
* the isomorphism announced before Theorem 5 is stated as Theorem 5's two halves, `𝒫` into the
  left monogenic functions with an absolutely convergent multiple Taylor series and onto them;
* not stated: Definition 6 and the structure formula of §7, `f(x) = ∑ n_xᵏ f_k(x)` with the
  operators `Γ_k`, which the survey describes without a statement to prove beyond Theorem 4 and
  Proposition 2; the formula of Proposition 2 for analytic `f⃗`, which Theorem 6 quotes; the CK
  product of entire functions; the one-variable model `P(T)(u) = ⟨T_ζ, 1/(1 − uζ)⟩` and
  Hayman's theorem [8], which §8 quotes as motivation.

Each declaration's docstring gives the page. This file is [BDS84]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric InnerProductSpace
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BDS84

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **[BDS84, §2], p. 57**: `|ab| ≤ 2^{n/2} |a| |b|`, i.e. `|ab|₀ ≤ |a|₀ |b|₀`. -/
theorem section_2 (a b : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (a * b) (a * b) ≤ cliffordInnerZero n a a * cliffordInnerZero n b b :=
  cliffordInnerZero_mul_self_le a b

/-- **[BDS84, §3], p. 58**: `M(Ω; A) ⊂ Harm(Ω; A)`. -/
theorem section_3_harmonic {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) :
    HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω) :=
  harmonicOnNhd_ckCoordinates_comp hΩ hF

/-- **[BDS84, §3], p. 58**: `M(Ω; A) ⊂ 𝒜(Ω; A)`. -/
theorem section_3_analytic (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) :
    AnalyticOnNhd ℝ (ckCoordinates F) Ω :=
  analyticOnNhd_ckCoordinates hn hΩ hF

/-- **[BDS84, §3], p. 58**: with the topology of uniform compact convergence `M(Ω; A)` is a
Fréchet module: a locally uniform limit of left monogenic functions is left monogenic. -/
theorem section_3_frechet (hn : 1 ≤ n) {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ᶠ k in l, SmoothCKMonogenicOnNhd (F k) Ω)
    (hlim : TendstoLocallyUniformlyOn (fun k => ckCoordinates (F k)) (ckCoordinates f) l Ω) :
    SmoothCKMonogenicOnNhd f Ω :=
  smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn hn hΩ hF hlim

/-- **[BDS84, Theorem 1], p. 59**, the series (2): for `f` left monogenic in `B(0, R)`,
`f = ∑_k P_k f` in `B(0, R)`. -/
theorem theorem_1_bracketed (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hB : ball y₀ R ⊆ ckSpaceEquiv n ⁻¹' Ω)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ ball y₀ R) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F (ckSpaceEquiv n y₀) k) (ckSpaceEquiv n (x - y₀)))
      (ckCoordinates F (ckSpaceEquiv n x)) :=
  hasSum_ckTaylorTerm_of_ball_subset hn hΩ hF hB hx

/-- **[BDS84, Theorem 1], p. 59**, uniformly: for `f` left monogenic in `B(0, R)`, the series
`∑_k P_k f` converges uniformly on the compact subsets of `B(0, R)`. -/
theorem theorem_1_uniform (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hB : ball y₀ R ⊆ ckSpaceEquiv n ⁻¹' Ω) :
    TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F (ckSpaceEquiv n y₀) k) (ckSpaceEquiv n (x - y₀)))
      (fun x => ckCoordinates F (ckSpaceEquiv n x)) atTop (ball y₀ R) :=
  tendstoLocallyUniformlyOn_ckTaylorTerm hn hΩ hF hB

/-- **[BDS84, Theorem 1], p. 59**, the entire case: for `f` left monogenic in the whole of
`ℝ^{m+1}`, the series `∑_k P_k f` converges in `ℝ^{m+1}`, uniformly on compact sets. -/
theorem theorem_1_entire (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F univ) :
    TendstoLocallyUniformly (fun N x => ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ •
        ckCoordinates (ckTaylorTerm F 0 k) (ckSpaceEquiv n x))
      (fun x => ckCoordinates F (ckSpaceEquiv n x)) atTop :=
  tendstoLocallyUniformly_ckTaylorTerm_of_entire hn hF

/-- **[BDS84, Theorem 1], p. 59**, the series (1): the multiple power series of a monogenic `f`
in `B(0, R)` converges in `B(0, (√2 − 1)R)`, with the homogeneous parts `P_k f`. -/
theorem theorem_1_multiple (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U)
    (hD : EqOn (smoothDirac f) 0 U) {R : ℝ} (hR : 0 < R) (hB : euclideanBall 0 R ⊆ U) :
    ∃ a : (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates (n + 1),
      (∀ k x, multiDegreePart a k x =
        ((k.factorial : ℝ))⁻¹ • 𝔈 (n + 1) (cliffordTaylorTerm f 0 k x)) ∧
      ∀ x, euclideanNorm x < (Real.sqrt 2 - 1) * R →
        HasSum (fun α => monomialPow α x • a α) (𝔈 (n + 1) (f x)) ∧
          Summable fun α => ‖monomialPow α x • a α‖ :=
  exists_hasSum_monomialPow_smul hn hU hf hD hR hB

/-- **[BDS84, Proposition 1], p. 60**: if `f ∈ M(Ω; A)` and `Ω ∩ {x₀ = 0} = Ω⃗ ≠ ∅`, then
`f|Ω⃗ ∈ 𝒜(Ω⃗; A)`. -/
theorem proposition_1 (hn : 1 ≤ n) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    {y : EuclideanPoint n} (hy : ((0 : ℝ), y) ∈ Ω) : HasMultiPowerSeriesAt (fun x => F (0, x)) y :=
  hasMultiPowerSeriesAt_ckRestriction hn hΩ hF hy

/-- **[BDS84, Theorem 2], p. 60** (Cauchy–Kowalewski): let `f⃗ ∈ 𝒜(Ω⃗; A)`; then there exist a
maximal `x₀`-normal open neighbourhood `Ω` of `Ω⃗` and a unique `f ∈ M(Ω; A)` with
`f(0 + x⃗) = f⃗(x⃗)`. -/
theorem theorem_2 (hn : n ≠ 0) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    IsX0NormalNhd Ω (ckMaxNormalNhd f Ω) ∧
      ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd F (ckMaxNormalNhd f Ω) ∧ (∀ x ∈ Ω, F (0, x) = f x) ∧
        (∀ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
          SmoothCKMonogenicOnNhd G (ckMaxNormalNhd f Ω) → (∀ x ∈ Ω, G (0, x) = f x) →
            EqOn G F (ckMaxNormalNhd f Ω)) ∧
        ∀ V : Set (ℝ × EuclideanPoint n), IsX0NormalNhd Ω V →
          ∀ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
            SmoothCKMonogenicOnNhd G V → (∀ x ∈ Ω, G (0, x) = f x) →
              V ⊆ ckMaxNormalNhd f Ω ∧ EqOn G F V :=
  exists_ckMaxNormalNhd_extension hn hΩ hf

/-- **[BDS84, Proposition 2], p. 61**, for polynomials:
`f(x) = ∑_k (−1)ᵏ D̄[x₀^{2k+1}/(2k+1)! Δᵏ f⃗(x⃗)]` is the CK extension of `f⃗`. -/
theorem proposition_2 (f : CliffordPolynomial n) {K : ℕ}
    (hK : polynomialDiracNilpotenceIndex f < 2 * K) :
    ckExtension f = ∑ k ∈ Finset.range K, ((-1 : ℝ) ^ k) • ckConjugateDirac
      (ckScalarPolynomialMul (MvPolynomial.C (((2 * k + 1).factorial : ℝ))⁻¹ *
        MvPolynomial.X none ^ (2 * k + 1)) (ckBoundaryLift (polynomialLaplacian^[k] f))) :=
  ckExtension_eq_sum_ckConjugateDirac f hK

/-- **[BDS84, Theorem 3], pp. 61–62**: if the multiple power series of `f⃗` converges in
`C_m(0, R)`, the series (3) is a left monogenic function in `C_{m+1}(0, 2^{−m/2}R)`. -/
theorem theorem_3 (hn : n ≠ 0) (c : EuclideanPoint n) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : Fin n → ℝ, (∀ i, 0 < r i ∧ r i < ρ i) →
      Summable fun α => cliffordNormZero n (a α) * α.prod fun i e => r i ^ e) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries c a) (ckPyramid c fun i => ρ i / Real.sqrt (2 ^ n)) :=
  smoothCKMonogenicOnNhd_ckAnalyticSeries_ckPyramid hn c hρ ha

/-- **[BDS84, Theorem 3], p. 62**: the series (3) is `f⃗` on `x₀ = 0`. -/
theorem theorem_3_restriction (c : EuclideanPoint n)
    (a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    ckAnalyticSeries c a (0, x) =
      (𝔈 n).symm (∑' α, (α.prod fun i e => (x - c) i ^ e) • 𝔈 n (a α)) :=
  ckAnalyticSeries_zero_fst c a x

/-- **[BDS84, Definition 4, Corollary], p. 62**: if `f⃗` is entire-analytic then its left
CK extension is left monogenic in the whole of `ℝ^{m+1}`. -/
theorem corollary_3 (hn : n ≠ 0) (c : EuclideanPoint n)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → Summable fun α => ‖𝔈 n (a α)‖ * r ^ α.degree) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries c a) univ :=
  smoothCKMonogenicOnNhd_univ_ckAnalyticSeries hn c ha

/-- **[BDS84, §6, the CK product (i)], p. 62**: it is associative. -/
theorem ckProduct_i (F G H : CKPolynomial n) :
    ckProduct (ckProduct F G) H = ckProduct F (ckProduct G H) :=
  ckProduct_assoc F G H

/-- **[BDS84, §6, the CK product (ii)], p. 62**: if `f|ℝᵐ` and `g|ℝᵐ` commute then
`f ⊙_L g = g ⊙_L f`. -/
theorem ckProduct_ii {F G : CKPolynomial n} (h : Commute (ckBoundaryEval F) (ckBoundaryEval G)) :
    ckProduct F G = ckProduct G F :=
  ckProduct_comm_of_commute h

/-- **[BDS84, §6, the CK product (iii)], p. 62**: `1 ⊙ f = f ⊙ 1 = f`. -/
theorem ckProduct_iii (F : CKPolynomial n) (hF : ckDirac F = 0) :
    ckProduct (ckProductOne n) F = F ∧ ckProduct F (ckProductOne n) = F :=
  ⟨ckProductOne_ckProduct_of_monogenic F hF, ckProduct_ckProductOne_of_monogenic F hF⟩

/-- **[BDS84, §6, the CK product (iv)], p. 62**: `(M(ℝ^{m+1}; A), +, ⊙_L)` is a real algebra,
isomorphic through the restriction to `x₀ = 0` to the algebra of `A`-valued polynomials. -/
theorem ckProduct_iv : Nonempty (ckMonogenicSubmodule n ≃ₐ[ℝ] CliffordPolynomial n) :=
  ⟨ckBoundaryAlgEquiv n⟩

/-- **[BDS84, §6, the exponential function], pp. 63–64**: `E(t, x)` is left monogenic in
`ℝ^{m+1}`. -/
theorem exponential {t : EuclideanPoint n} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (cliffordExp t) p = 0 :=
  smoothCKDirac_cliffordExp ht p

/-- **[BDS84, §6, the exponential function], p. 63**: `E(t, x⃗) = ∏ⱼ exp(tⱼxⱼeⱼ)` on `x₀ = 0`. -/
theorem exponential_restriction (t x : EuclideanPoint n) :
    cliffordExp t (0, x) = cliffordExpBoundary t x :=
  cliffordExp_zero_fst t x

/-- **[BDS84, §7], p. 65**, `Σ = Sᵐ`: an analytic `g` on the unit sphere has a monogenic extension
to a neighbourhood of the sphere. -/
theorem section_7_sphere (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsStereographicAnalytic f) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd F (euclideanAnnulus 0 (1 - ε) (1 + ε)) ∧
        ∀ x, euclideanNormSq x = 1 → F x = f x :=
  exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic hn hf

/-- **[BDS84, Definition 5 (i)], p. 64**, as printed: with `(p_x, n_x)` unique among all
`p ∈ Σ`, `n ∈ ℝ` with `x = p + n N(p)`, the unit sphere `Sᵐ`, an analytic surface with unit
normal `N(x) = x`, has no normal neighbourhood: `(1 + ε, 0)` lies on the normals at `(±1, 0)`. -/
theorem definition_5_printed :
    IsAnalyticSurface (ckUnitSphere n) id ∧ ¬ ∃ Ω, IsNormalNhdPrinted (ckUnitSphere n) id Ω :=
  ⟨isAnalyticSurface_ckUnitSphere, not_isNormalNhdPrinted_ckUnitSphere⟩

/-- **[BDS84, Theorem 4], p. 65**: let `g` be analytic in `Σ`; then there exists a unique left
monogenic function `f` in a maximal normal open neighbourhood `Ω` of `Σ` such that `f|Σ = g`. -/
theorem theorem_4 (hn : n ≠ 0) {S : Set (ℝ × EuclideanPoint n)}
    {N : ℝ × EuclideanPoint n → ℝ × EuclideanPoint n} (hS : IsAnalyticSurface S N)
    {g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : IsSurfaceAnalytic S (ckCoordinates g)) :
    ∃ Ω, IsNormalNhd S N Ω ∧
      (∃ f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd f Ω ∧ ∀ p ∈ S, f p = g p) ∧
      (∀ f₁ f₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd f₁ Ω → SmoothCKMonogenicOnNhd f₂ Ω →
        (∀ p ∈ S, f₁ p = g p) → (∀ p ∈ S, f₂ p = g p) → EqOn f₁ f₂ Ω) ∧
      ∀ Ω', IsNormalNhd S N Ω' → Ω ⊆ Ω' →
        (∃ f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
          SmoothCKMonogenicOnNhd f Ω' ∧ ∀ p ∈ S, f p = g p) → Ω' = Ω :=
  surfaceCKExtension hn hS hg

/-- **[BDS84, §8], p. 69**: the region `Π(R)` is optimal with respect to absolute convergence. -/
theorem section_8_optimal {R : EuclideanSpace ℝ (Fin n)}
    (hR : ∀ j, 0 ≤ euclideanSpaceEquiv n R j) : IsAbsConvOptimal (radonDomain R) :=
  isAbsConvOptimal_radonDomain hR

/-- **[BDS84, §8], p. 69**: the region `Π̃(R)` is optimal with respect to absolute convergence. -/
theorem section_8_optimal_tilde {R : EuclideanPoint n} (hR : ∀ j, 0 < R j) :
    IsAbsConvOptimal (radonDomainTilde R) :=
  isAbsConvOptimal_radonDomainTilde hR

/-- **[BDS84, §8], p. 69**: the region `Π*(R⁻¹)` is optimal with respect to absolute convergence. -/
theorem section_8_optimal_star (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    IsAbsConvOptimal (radonDomainStar (n := n) R) :=
  isAbsConvOptimal_radonDomainStar hn hR

/-- **[BDS84, Theorem 6], p. 69**, `Ω* = Λ(R)`: the restriction `f⃗` of a holomorphic function in
the polydisc admits a unique left monogenic extension to `Π̃(R)`, whose multiple Taylor series
converges absolutely there, which is optimal. -/
theorem theorem_6 (hn : n ≠ 0) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : EuclideanPoint n, (∀ j, 0 ≤ r j) → (∀ j, r j < R j) →
      Summable fun α => ‖𝔈 n (a α)‖ * α.prod fun j k => r j ^ k) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries 0 a) (radonDomainTilde R) ∧
      (∀ x : EuclideanPoint n, ckAnalyticSeries 0 a (0, x) =
        (𝔈 n).symm (∑' α, (α.prod fun j k => x j ^ k) • 𝔈 n (a α))) ∧
      (∀ p ∈ radonDomainTilde R,
        Summable (fun β => ‖𝔈 n (planeWaveMonomial p β • ckAnalyticTaylorCoeff a β)‖) ∧
        HasSum (fun β => 𝔈 n (planeWaveMonomial p β • ckAnalyticTaylorCoeff a β))
          (𝔈 n (ckAnalyticSeries 0 a p))) ∧
      IsAbsConvOptimal (radonDomainTilde R) :=
  ckAnalyticSeries_radonDomainTilde hn hR ha

/-- **[BDS84, §8], p. 67**, the kernel: where `∑ⱼ |uⱼ| |ζⱼ| + |u₀| |ζ| < 1`, the denominator
`d = (1 − ⟨u, ζ⟩)² + u₀² ∑ⱼ ζⱼ²` does not vanish and
`P(u, ζ) = (1 − ⟨u, ζ⟩ − u₀ ζ)/d = ∑ₖ (⟨u, ζ⟩ e₀ − u₀ ζ)ᵏ`: with
`(⟨u, ζ⟩ − u₀ ζ)ᵏ = Sₖ + Vₖ ζ`, `∑ₖ Sₖ = (1 − ⟨u, ζ⟩)/d` and `∑ₖ Vₖ = −u₀/d`. -/
theorem section_8_kernel {u : Fin (n + 1) → ℝ} {ζ : Fin n → ℂ} (h : kernelRadius u ζ < 1) :
    kernelDen u ζ ≠ 0 ∧
      HasSum (fun k => kernelEval u ζ (kernelScalar n k))
        ((1 - kernelInnerVal u ζ) / kernelDen u ζ) ∧
      HasSum (fun k => kernelEval u ζ (kernelVector n k)) (-(u 0 : ℂ) / kernelDen u ζ) :=
  hasSum_kernelEval h

/-- **[BDS84, §8], p. 67**: the kernel is holomorphic in `ζ` off the zeros `S` of its
denominator. -/
theorem section_8_kernel_holomorphic (p : ℝ × EuclideanPoint n) {ζ : Fin n → ℂ}
    (hd : kernelDen (ckVec p) ζ ≠ 0) :
    DifferentiableAt ℂ (radonKernelScalarC p) ζ ∧
      ∀ j, DifferentiableAt ℂ (radonKernelVectorC p j) ζ :=
  differentiableAt_radonKernel p hd

/-- **[BDS84, §8], p. 67**: the kernel is monogenic in `u` off the zeros `S` of its
denominator: the real and imaginary parts of `P(u, ζ) = P_∅ + ∑ⱼ eⱼ Pⱼ` are. -/
theorem section_8_kernel_monogenic (ζ : Fin n → ℂ) {p : ℝ × EuclideanPoint n}
    (hd : kernelDen (ckVec p) ζ ≠ 0) :
    SmoothCKMonogenicAt (smoothCKParavector fun v q => (radonKernelComp ζ v q).re) p ∧
      SmoothCKMonogenicAt (smoothCKParavector fun v q => (radonKernelComp ζ v q).im) p :=
  ⟨by simpa using smoothCKMonogenicAt_radonKernel ζ hd Complex.reCLM,
    by simpa using smoothCKMonogenicAt_radonKernel ζ hd Complex.imCLM⟩

/-- **[BDS84, Theorem 5], p. 68**, `Ω* = Λ(R)`: let `T ∈ 𝒪'_{(ℓ)}(Λ̄(R); Aᶜ)`; then
`𝒫(T)(u) = ⟨T_ζ, P(u, ζ)⟩` is left monogenic in `Π(R) = {|x₀| |R| + ∑ⱼ Rⱼ |xⱼ| < 1}` and its
multiple Taylor series expansion about the origin converges absolutely in `Π(R)`. -/
theorem theorem_5_polydisc (hn : n ≠ 0) {R : EuclideanSpace ℝ (Fin n)}
    (hR : ∀ j, 0 < euclideanSpaceEquiv n R j)
    {T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n}
    (hT : IsAnalyticFunctional (closure (openPolydisc 0 (euclideanSpaceEquiv n R))) T) :
    ComplexCKMonogenicOn (fantappieRadon T) (radonDomain R) ∧
      ∀ p ∈ radonDomain R,
        Summable (fun β => ‖planeWaveMonomial p β • fantappieTaylorCoeff T β‖) ∧
        HasSum (fun β => planeWaveMonomial p β • fantappieTaylorCoeff T β) (fantappieRadon T p) :=
  fantappieRadon_polydisc hn hR hT

/-- **[BDS84, Theorem 5], p. 68**, `Ω* = Λ(R)`, conversely: if `f` is left monogenic in `Π(R)`
such that its multiple Taylor series converges absolutely in `Π(R)`, then there exists
`T ∈ 𝒪'_{(ℓ)}(Λ̄(R); Aᶜ)` such that `𝒫(T) = f`. -/
theorem theorem_5_polydisc_converse (hn : n ≠ 0) {R : EuclideanSpace ℝ (Fin n)}
    (hR : ∀ j, 0 < euclideanSpaceEquiv n R j)
    {f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n}
    (hf : ComplexCKMonogenicOn f (radonDomain R))
    {b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n}
    (hb : ∀ p ∈ radonDomain R, Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
      HasSum (fun β => planeWaveMonomial p β • b β) (f p)) :
    ∃ T, IsAnalyticFunctional (closure (openPolydisc 0 (euclideanSpaceEquiv n R))) T ∧
      ∀ p ∈ radonDomain R, fantappieRadon T p = f p :=
  exists_fantappieRadon_eq_polydisc hn hR hf hb

/-- **[BDS84, Theorem 5], p. 68**, `Ω* = Λ̃(R)`: let `T ∈ 𝒪'_{(ℓ)}(cl Λ̃(R); Aᶜ)`,
`Λ̃(R) = {∑ⱼ Rⱼ |ζⱼ| < 1}`; then `𝒫(T)` is left monogenic in `Π̃(R) = ⋂ⱼ {|x₀| + |xⱼ| < Rⱼ}` and its
multiple Taylor series expansion about the origin converges absolutely in `Π̃(R)`. -/
theorem theorem_5_simplex (hn : n ≠ 0) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n}
    (hT : IsAnalyticFunctional (closure (reinhardtSimplex R)) T) :
    ComplexCKMonogenicOn (fantappieRadon T) (radonDomainTilde R) ∧
      ∀ p ∈ radonDomainTilde R,
        Summable (fun β => ‖planeWaveMonomial p β • fantappieTaylorCoeff T β‖) ∧
        HasSum (fun β => planeWaveMonomial p β • fantappieTaylorCoeff T β) (fantappieRadon T p) :=
  fantappieRadon_simplex hn hR hT

/-- **[BDS84, Theorem 5], p. 68**, `Ω* = Λ̃(R)`, conversely: a left monogenic `f` in `Π̃(R)` whose
multiple Taylor series converges absolutely there is `𝒫(T)`, `T ∈ 𝒪'_{(ℓ)}(cl Λ̃(R); Aᶜ)`. -/
theorem theorem_5_simplex_converse (hn : n ≠ 0) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n}
    (hf : ComplexCKMonogenicOn f (radonDomainTilde R))
    {b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n}
    (hb : ∀ p ∈ radonDomainTilde R, Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
      HasSum (fun β => planeWaveMonomial p β • b β) (f p)) :
    ∃ T, IsAnalyticFunctional (closure (reinhardtSimplex R)) T ∧
      ∀ p ∈ radonDomainTilde R, fantappieRadon T p = f p :=
  exists_fantappieRadon_eq_simplex hn hR hf hb

/-- **[BDS84, Theorem 5], p. 68**, `Ω* = B*(0, R)`, with the region `Π*(R) = {|x₀| + |x| < 1/R}`
(the printed `Π*(R⁻¹) = {|x₀| + |x| < R}` is refuted by `theorem_5_ball_printed`): let
`T ∈ 𝒪'_{(ℓ)}(B̄*(0, R); Aᶜ)`; then `𝒫(T)` is left monogenic in `Π*(R)` and its multiple Taylor
series expansion about the origin converges absolutely there. -/
theorem theorem_5_ball (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n}
    (hT : IsAnalyticFunctional (closure (hermitianBall R)) T) :
    ComplexCKMonogenicOn (fantappieRadon T) (radonDomainStar R) ∧
      ∀ p ∈ radonDomainStar R,
        Summable (fun β => ‖planeWaveMonomial p β • fantappieTaylorCoeff T β‖) ∧
        HasSum (fun β => planeWaveMonomial p β • fantappieTaylorCoeff T β) (fantappieRadon T p) :=
  fantappieRadon_hermitian hn hR hT

/-- **[BDS84, Theorem 5], p. 68**, `Ω* = B*(0, R)`, conversely, with `Π*(R) = {|x₀| + |x| < 1/R}`:
a left monogenic `f` in `Π*(R)` whose multiple Taylor series converges absolutely there is
`𝒫(T)`, `T ∈ 𝒪'_{(ℓ)}(B̄*(0, R); Aᶜ)`. -/
theorem theorem_5_ball_converse (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n}
    (hf : ComplexCKMonogenicOn f (radonDomainStar R))
    {b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n}
    (hb : ∀ p ∈ radonDomainStar R, Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
      HasSum (fun β => planeWaveMonomial p β • b β) (f p)) :
    ∃ T, IsAnalyticFunctional (closure (hermitianBall R)) T ∧
      ∀ p ∈ radonDomainStar R, fantappieRadon T p = f p :=
  exists_fantappieRadon_eq_hermitian hn hR hf hb

/-- **[BDS84, Theorem 5], p. 68**, `Ω* = B*(0, R)`, as printed: with `Π*(R⁻¹) = {|x₀| + |x| < R}`
the transform of `T ∈ 𝒪'_{(ℓ)}(B̄*(0, R); Aᶜ)` need not be left monogenic in `Π*(R⁻¹)`: for `R = 2`
the evaluation at `(2, 0, …, 0)` gives `1/(1 − 2x₁)` on the `x₁`-axis. -/
theorem theorem_5_ball_printed (hn : n ≠ 0) :
    ¬ ∀ R : ℝ, 0 < R → ∀ T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n,
      IsAnalyticFunctional (closure (hermitianBall R)) T →
        ComplexCKMonogenicOn (fantappieRadon T) (radonDomainStar R⁻¹) := fun h => by
  obtain ⟨T, hT, hnot⟩ := not_complexCKMonogenicOn_fantappieRadon_hermitian hn
  exact hnot (h 2 two_pos T hT)

/-- **[BDS84, Theorem 6], p. 69**, `Ω* = Λ̃(R)`: let `f⃗(ζ)` be an `Aᶜ`-valued holomorphic function in
`Λ̃(R)` and `f⃗(x)` its restriction to `Λ̃(R)_rest = {∑ⱼ Rⱼ |xⱼ| < 1}`; then `f⃗(x)` admits a unique
left monogenic extension `f(x)` to `Π(R)`; its multiple Taylor series expansion about the origin
converges absolutely in `Π(R)`, which is optimal with respect to absolute convergence. -/
theorem theorem_6_simplex (hn : n ≠ 0) {R : EuclideanPoint n} (hR : ∀ j, 0 < R j)
    {g : (Fin n → ℂ) → ComplexCliffordCoordinates n}
    (hg : DifferentiableOn ℂ g (reinhardtSimplex R)) :
    ∃ f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n,
      ComplexCKMonogenicOn f (radonDomain ((euclideanSpaceEquiv n).symm R)) ∧
      (∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomain ((euclideanSpaceEquiv n).symm R) →
        f (0, x) = g fun j => (x j : ℂ)) ∧
      (∀ f' : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n,
        ComplexCKMonogenicOn f' (radonDomain ((euclideanSpaceEquiv n).symm R)) →
        (∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomain ((euclideanSpaceEquiv n).symm R) →
          f' (0, x) = g fun j => (x j : ℂ)) →
        EqOn f' f (radonDomain ((euclideanSpaceEquiv n).symm R))) ∧
      (∃ b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n,
        ∀ p ∈ radonDomain ((euclideanSpaceEquiv n).symm R),
          Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
          HasSum (fun β => planeWaveMonomial p β • b β) (f p)) ∧
      IsAbsConvOptimal (radonDomain ((euclideanSpaceEquiv n).symm R)) :=
  fantappie_theorem_6_simplex hn hR hg

/-- **[BDS84, Theorem 6], p. 69**, `Ω* = B*(0, R)`: let `f⃗(ζ)` be an `Aᶜ`-valued holomorphic
function in `B*(0, R)` and `f⃗(x)` its restriction to `B*(0, R)_rest = {|x| < R}`; then `f⃗(x)`
admits a unique left monogenic extension `f(x)` to `Π*(R⁻¹) = {|x₀| + |x| < R}`; its multiple
Taylor series expansion about the origin converges absolutely there, which is optimal with
respect to absolute convergence. -/
theorem theorem_6_ball (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {g : (Fin n → ℂ) → ComplexCliffordCoordinates n}
    (hg : DifferentiableOn ℂ g (hermitianBall R)) :
    ∃ f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n,
      ComplexCKMonogenicOn f (radonDomainStar R⁻¹) ∧
      (∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomainStar (n := n) R⁻¹ →
        f (0, x) = g fun j => (x j : ℂ)) ∧
      (∀ f' : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n,
        ComplexCKMonogenicOn f' (radonDomainStar R⁻¹) →
        (∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomainStar (n := n) R⁻¹ →
          f' (0, x) = g fun j => (x j : ℂ)) → EqOn f' f (radonDomainStar R⁻¹)) ∧
      (∃ b : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n,
        ∀ p ∈ radonDomainStar R⁻¹, Summable (fun β => ‖planeWaveMonomial p β • b β‖) ∧
          HasSum (fun β => planeWaveMonomial p β • b β) (f p)) ∧
      IsAbsConvOptimal (radonDomainStar (n := n) R⁻¹) :=
  fantappie_theorem_6_hermitian hn hR hg

end CliffordAnalysis.BDS84

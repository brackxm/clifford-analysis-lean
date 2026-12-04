/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.FinitePartResidue
public import CliffordAnalysis.Hardy.DiracEigenHardyModes
public import CliffordAnalysis.Harmonic.MonogenicModule
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# [BDKD05]: Multivector spherical monogenics, spherical means and distributions

F. Brackx, B. De Knock and H. De Schepper, "Multi-vector spherical monogenics, spherical means and
distributions in Clifford analysis," *Acta Mathematica Sinica, English Series* 21(5), 2005,
1197–1208, doi:10.1007/s10114-005-0556-y (Zbl 1159.30027; the data from zbMATH and Crossref).
Read in the authors' preprint (20 pp., numbered 1–20, dated June 10, 2003), whose page numbers are
the ones cited here; the published pagination has no fixed offset from them.  §1, pp. 1–2:
introduction.  §2, pp. 2–4: Clifford analysis.  §3, pp. 4–10: multivector spherical monogenics,
Propositions 3.1, 3.8, 3.10, Lemmas 3.2, 3.4, 3.6, Corollary 3.11, Remarks 3.3, 3.5, 3.7, 3.9,
3.12.  §4, pp. 10–12: the finite parts `Fp x₊^μ`, Lemma 4.1, the generalized spherical means and
the distributions.  §5, pp. 12–15: Propositions 5.1–5.7, Remarks 5.3, 5.8.  §6, pp. 15–16:
Propositions 6.1–6.3.  §7, pp. 16–17: Propositions 7.1–7.3.  §8, pp. 17–18: Propositions
8.1–8.3.  §9, pp. 18–19: Propositions 9.1–9.3.  The paper generalizes [BDS04, Part II] and
[BDS03] from vector-valued to `s`-vector valued spherical monogenics.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting is that of `Literature/BrackxEtAl2004SphericalMeans.lean`,
Part II: `R_{0,m}`, `eⱼ² = −1`, `∂ = ∑ⱼ eⱼ∂ⱼ` (`smoothDirac`, from the right `smoothRightDirac`),
`x` and `ω = x/|x|` read in `R_{0,m}` through `ι`, `a_m = (sphereMeasure m).real univ`,
`p_e = 2⌊p/2⌋`, `e = p − p_e`, `k = ⌊p/2⌋`, scalar test functions `φ`, real smooth with compact
support.  The `s`-vector valued `P_p^{(s)} = ∑ₖ Pₖbₖ` is homogeneous of degree `p`, left and right
monogenic (`IsCliffordMonogenicHomogeneous p P b`: the coordinates `Pₖ` smooth with
`Pₖ(tx) = tᵖPₖ(x)`), the constants `bₖ` being `s`-vectors (`hb : ∀ k, bₖ ∈ C^s`, `euclideanGrade
m s`), for instance the `e_A`, `#A = s`.  For an `s`-vector `a`,
`∑ᵢ eᵢaeᵢ = (−1)^{s+1}(m − 2s)a` (`sum_gen_mul_mul_gen_of_mem_euclideanGrade`), which brings the
paper's `s`-dependent constant.  The means of §4 times `a_m` are written through
`sphereIntegralRadialWeight m w φ r = ∫ w(ω)φ(rω) dσ`, with `rᵉ` for odd `p`:
`a_mΣ⁰_{p,s}[φ] = ∑ₖ rᵉM_{Pₖ}[φ] bₖ`, `a_mΣ¹_{p,s}[φ] = ∑ᵢₖ rᵉM_{xᵢPₖ}[φ] eᵢbₖ`,
`a_mΣ³_{p,s}[φ] = ∑ᵢₖ rᵉM_{xᵢPₖ}[φ] bₖeᵢ`, `a_mΣ²_{p,s}[φ] = ∑ᵢₖⱼ rᵉM_{xᵢPₖxⱼ}[φ] eᵢbₖeⱼ`; the
distributions `⟨T^{(s)}_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ⁰_{p,s}[φ]⟩`, … are
`cliffordSphericalT m p P b λ φ`, `…U`, `…V`, `…W`, with the finite part `finitePartPow` of every
real exponent (the pseudofunction at the negative integers).  The Dirac operator acts on a
Clifford-valued functional of real test functions by `⟨∂F, φ⟩ = −∑ⱼ eⱼ⟨F, ∂ⱼφ⟩`
(`leftDiracFunctional`) and `⟨F∂, φ⟩ = −∑ⱼ ⟨F, ∂ⱼφ⟩eⱼ` (`rightDiracFunctional`).  `∂_ω` on the
unit sphere is `∂_ωF = ∂F − ωEF`, `F∂_ω = F∂ − (EF)ω` (`sphericalDiracOmega`,
`sphericalDiracOmegaRight`), each function read through its homogeneous extension; `x • a` and
`x ∧ a` are `vectorInner x a`, `vectorOuter x a`, `∂^−F = ∂ • F` and `∂^+F = ∂ ∧ F` are
`smoothDiracInner`, `smoothDiracOuter`; `Δ = −∂²`, and `Δ* = r²Δ − E² − (m − 2)E`
(`cliffordLaplaceBeltrami`), the reading of `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²`.

Where the formal statement departs from the paper:

* `λ` is real, the paper's complex (the continuation in a complex `λ` is the coordinatewise one of
  [BDS04, §9], `BDS04.section_9_T`, `BDS04.section_9_UV`, which holds for every family of
  coordinates); the identities are stated on one test function at a time, the distributions as
  Clifford-valued functionals of real test functions;
* `P_p^{(s)}` is given by its coordinates in a family of `s`-vectors `bₖ` and assumed left and right
  monogenic, which for an `s`-vector valued function are the same (`∂P = ∂ • P + ∂ ∧ P`,
  `P∂ = (−1)^{s−1}∂ • P + (−1)^s∂ ∧ P`); `Δ` on Clifford-valued functions is `−∂²`;
* the constant `(−1)^s(m − 2s)` is written `−(−1)^{s+1}(m − 2s)`, the form in which
  `∑ᵢ eᵢbₖeᵢ = (−1)^{s+1}(m − 2s)bₖ` enters;
* Proposition 3.1, Lemmas 3.4 and 3.6 hold for every `s` and `p` (the paper: `s ≠ 0`, `p ≠ 0`); in
  Lemma 3.6 `(m + 2E + 2)f x` is written `(m + 2)fx + 2(Ef)x`; Lemma 3.2 is stated as
  `∂(xf) + x∂f = −2Ef − mf` at a point where `f` is differentiable;
* Proposition 3.8 is stated at a point of the unit sphere, each function through its homogeneous
  polynomial extension, `∂²_ωP_p` as `∂_ω` of the extension `−pxP_p` of `∂_ωP_p`, and
  `∂P_p(ω) = −(p/r)ωP_p(ω)` at `x = rω ≠ 0` for `y ↦ P_p(y/|y|)`; the Laplace–Beltrami formulas
  on the Clifford-valued `P_p`, `xP_p`, `P_px`, `xP_px`;
* the outer spherical monogenics `Q^{(s,l)}_p`, `Q^{(s,r)}_p` are stated off the origin, the right
  monogenicity of `Q^{(s,r)}_p` through the reversion, `bₖ^† = (−1)^{s(s−1)/2}bₖ`;
* Remark 3.9 is stated for `p + m ≥ 2` (the library's proof divides by `p + m − 1`) and, for
  `∫P_p(ω)dS = 0`, in coordinates for linearly independent `bₖ` (the `e_A`); its `p = 0` case,
  `∫dS = a_m`, is the definition of `a_m`;
* Proposition 3.10 (i)–(ii) and Corollary 3.11 (ii) are stated for `s ≥ 1` (the paper:
  `s ∈ ℕ ∖ {0}`), Corollary 3.11 (i) for `p − s + m ≠ 0` (it fails only at `p = 0`, `s = m`, where
  `x ∧ P_p = 0`); "spherical harmonic" as harmonic (`−∂²S = 0`) and homogeneous of degree `p + 1`;
* Remark 3.12 is stated for a family of vectors `bₖ`, as the case `s = 1` of Corollary 3.11 (iii),
  (iv), with `S^{(2)}_{p+1}`, `T^{(0)}_{p+1}` written out;
* §4 restates [BDS04, §1] for real `μ`, the residues as limits from the strips on either side,
  the holomorphy for `φ` seen as complex-valued; Lemma 4.1 with `(1/xᵏ)φ` read as the test
  function `ψ`, `ψ(x) = φ(x)/xᵏ` for `x ≠ 0`, whose existence is part of the statement, its
  first formula for `μ ∉ {0, 1, …, k − 1}`, its second for `n = 0, …, k − 1` with `⟨x₊ⁿ, ψ⟩` the
  integral;
* Proposition 5.1 is stated in coordinates, times `a_m`, for both parities of `p` at once, `C(l)`
  written out and the pairings by [BDS04, Remark 8.5]:
  `⟨(∂^{2K+1}δ)P_p, φ⟩ = (−1)^{K+1}∑ⱼₖ ∂ⱼΔ^K(Pₖφ)(0) eⱼbₖ`; `Σ¹_{p,s}` and `Σ³_{p,s}` have the same
  coordinates, assembled with `eⱼbₖ` and `bₖeⱼ`;
* Proposition 5.2 is stated for `f = ∑ₐ fₐcₐ` with scalar test functions `fₐ` and constants `cₐ`,
  times `a_m` (and `r`), `r > 0`, `∂_ωf` by the coordinates `|x|∂ⱼ − (xⱼ/|x|)E` of `∂_ω`;
* Propositions 5.4–5.7 are stated times `a_m r`, `r > 0`, for both parities at once, the vector
  `∂φ` written on the side where `∂` acts;
* Propositions 6.2, 7.2, 8.2, 9.2 are stated as the cases `l = 0` of 6.3 (i), 7.3 (i), 8.3 (i),
  9.3 (i), which are stated for every `l ≥ 0`; the δ-terms are written out in coordinates:
  `a_m/((2K)! C(K)) P_pΔ^Kδ` as `∑ₖ (a_m/((2K)! C(K)))Δ^K(Pₖφ)(0) bₖ`,
  `a_m/((2K)! C(K)) xP_px Δ^Kδ` as `∑ᵢₖⱼ (a_m/((2K)! C(K)))Δ^K(xᵢPₖxⱼφ)(0) eᵢbₖeⱼ`, and
  `a_m(−1)^{K+1}/((2K + 1)! C(K + 1)) (∂^{2K+1}δ)P_p` as
  `∑ⱼₖ (a_m/((2K + 1)! C(K + 1)))∂ⱼΔ^K(Pₖφ)(0) eⱼbₖ`, `C(l)` written out;
* Propositions 6.1, 7.1 for `λ + m − 1 + p_e ∉ {0, −1, …}` hold more generally off the negative
  odd (resp. even) integers; Propositions 8.1, 9.1 likewise, and are stated as printed.

Not stated:

* the definitions: of `R_{0,m}`, its basis `e_A`, the `k`-vectors and the identification of `ℝ^m`
  with the vectors, conjugation (`ēⱼ = −eⱼ`), the Dirac operator, left and right monogenicity, the
  modules of test functions and left and right Clifford distributions (§2); of `∂^±F`, `v • F`,
  `v ∧ F` (§3, the library's `smoothDiracInner`, `smoothDiracOuter`, `vectorInner`,
  `vectorOuter`, whose grades are proved); of `x₊^μ`, `Fp x₊^μ`, the monomial pseudofunctions,
  `Y = Fp x₊^0`, the means `Σ^{(j)}_{p,s}` and the distributions `T^{(s)}_{λ,p}`, …,
  `W^{(s)}_{λ,p}` and `C(l)` (§§4–5, the library's definitions above);
* the formula `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²` of §2, which the library takes as the definition
  of `Δ*`, so that it is no claim;
* Remarks 3.5, 3.7, 5.3, 5.8, which comment on the role of `s` and `p` and on the organization of
  the paper, and the commentary of §1 and of §8 ("one can easily construct the proofs");
* the recollection of [BDS04] in §3 that `P_p = ∂T_{p+1}` for a vector-valued `P_p` with
  `xP_p + P_px = −2(p + 1)T_{p+1}`, stated as [BDS04, §7] (`section_3_vector`);
* the pointer to the paper of F. Brackx, R. Delanghe and F. Sommen on differential forms and
  multivector functions, from which §3 takes nothing beyond the definitions of `∂^±`.

The section *Errata* states, for the paper's errors that the library refutes, the printed form
and its failure, each proved by one declaration (`decisions.md` D25).

The paper also writes, in the proof of Proposition 9.3, `W_{−m−2k−t−1,2k}` for the
`W_{−m−2k−t+1,2k}` its next lines use, and `(−1)^{t+1}` for the coefficient `−1` of
`(1/t!)∂_r^tΣ³_{2k,s}[φ](0)` (the source of the printed sign of Proposition 9.3 (ii), refuted
below); and in the proof of Proposition 5.6 a stray `[∂φ]` after the first integral: slips in
proofs, not refuted.

This file is [BDKD05]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BDKD05

/-! ### §2: Clifford analysis -/

/-- **[BDKD05, §2], p. 3**: for a vector `x`, `x² = x • x = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDKD05, §2], p. 3**: for vectors, `x • y = −⟨x, y⟩ = ½(xy + yx)`: `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDKD05, §2], p. 3**: `x ∧ y = ∑_{i<j} eᵢⱼ(xᵢyⱼ − xⱼyᵢ) = ½(xy − yx)`. -/
theorem section_2_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDKD05, §2], p. 3**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDKD05, §2], p. 3**: `Eₘ(x) = (1/a_m) x̄/|x|^m` is the fundamental solution of the Dirac
operator, `∂Eₘ = δ`. -/
theorem section_2_fundamental_solution {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m :=
  distributionalDirac_cliffordOfFun_fundamentalSolution hm

/-- **[BDKD05, §2], p. 3**: `(∂f)‾ = f̄∂̄ = −f̄∂`, so that `f` is left monogenic iff `f̄` is right
monogenic: `f̄∂ = −(∂f)‾`. -/
theorem section_2_conj_dirac {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) :=
  smoothRightDirac_cliffordConj hf

/-- **[BDKD05, §2], p. 3**: the Dirac operator factorizes the Laplace operator, `−∂² = Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDKD05, §2], p. 3**: a monogenic function in `Ω` is harmonic in `Ω`. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDKD05, §2], p. 4**: in spherical coordinates `∂ = ω∂_r + (1/r)∂_ω = ω(∂_r − (1/r)ω∂_ω)`,
here `∂ = ω(∂_r + Γ/r)` with `Γ = −ω∂_ω`, at `x ≠ 0`. -/
theorem section_2_spherical {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-! ### §3: multivector spherical monogenics -/

/-- **[BDKD05, Proposition 3.1 (i)], p. 4**: `∂(xP_p^{(s)}) = (P_p^{(s)}x)∂ = −(m + 2p)P_p^{(s)}`. -/
theorem proposition_3_1_i {m p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    (x : EuclideanPoint m) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • b k) x = -((m : ℝ) + 2 * p) • ∑ k, P k x • b k ∧
      smoothRightDirac (fun y => (∑ k, P k y • b k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x = -((m : ℝ) + 2 * p) • ∑ k, P k x • b k :=
  ⟨hP.smoothDirac_position_mul_vector x, hP.smoothRightDirac_mul_position_vector x⟩

/-- **[BDKD05, Proposition 3.1 (ii)], p. 4**: `∂(P_p^{(s)}x) = (xP_p^{(s)})∂ =
(−1)^{s+1}(m − 2s)P_p^{(s)}` (for every `p`, the paper's `p ≠ 0` included). -/
theorem proposition_3_1_ii {m p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m s)
    (hP : IsCliffordMonogenicHomogeneous p P b) (x : EuclideanPoint m) :
    smoothDirac (fun y => (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • ∑ k, P k x • b k ∧
      smoothRightDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • b k) x = ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • ∑ k, P k x • b k :=
  ⟨hP.smoothDirac_mul_position (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) x,
    hP.smoothRightDirac_position_mul_vector
      (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) x⟩

/-- **[BDKD05, Proposition 3.1 (iii)], p. 4**: `∂(xP_p^{(s)}x) = −(m + 2p + 2)P_p^{(s)}x +
(−1)^s(m − 2s)xP_p^{(s)}`. -/
theorem proposition_3_1_iii {m p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m s)
    (hP : IsCliffordMonogenicHomogeneous p P b) (x : EuclideanPoint m) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * (∑ k, P k y • b k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
      -((m : ℝ) + 2 * p + 2) • ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • b k) :=
  hP.smoothDirac_position_mul_mul_position
    (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) x

/-- **[BDKD05, Proposition 3.1 (iv)], p. 4**: `(xP_p^{(s)}x)∂ = −(m + 2p + 2)xP_p^{(s)} +
(−1)^s(m − 2s)P_p^{(s)}x`. -/
theorem proposition_3_1_iv {m p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m s)
    (hP : IsCliffordMonogenicHomogeneous p P b) (x : EuclideanPoint m) :
    smoothRightDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * (∑ k, P k y • b k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
      -((m : ℝ) + 2 * p + 2) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • b k) -
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
          ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  hP.smoothRightDirac_position_mul_mul_position
    (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) x

/-- **[BDKD05, Proposition 3.1 (v)], p. 4**, with `Δ = −∂²`: `ΔP_p^{(s)} = Δ(xP_p^{(s)}) =
Δ(P_p^{(s)}x) = 0`. -/
theorem proposition_3_1_v {m p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m s)
    (hP : IsCliffordMonogenicHomogeneous p P b) (x : EuclideanPoint m) :
    -smoothDirac (smoothDirac (fun y => ∑ k, P k y • b k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • b k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => (∑ k, P k y • b k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x = 0 :=
  hP.neg_smoothDirac_smoothDirac_eq_zero
    (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) x

/-- **[BDKD05, Proposition 3.1 (vi)], p. 4**, with `Δ = −∂²`: `Δ(xP_p^{(s)}x) =
2(−1)^{s+1}(m − 2s)P_p^{(s)}` (for every `p`). -/
theorem proposition_3_1_vi {m p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m s)
    (hP : IsCliffordMonogenicHomogeneous p P b) (x : EuclideanPoint m) :
    -smoothDirac (smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x =
      (2 * ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s))) • ∑ k, P k x • b k :=
  hP.neg_smoothDirac_smoothDirac_position_mul_mul_position
    (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) x

/-- **[BDKD05, Lemma 3.2], p. 5**: for a function `f` differentiable at `x`,
`∂(xf) = −mf − 2Ef − x(∂f)` and `(fx)∂ = −mf − 2Ef − (f∂)x`, `E = ∑ⱼ xⱼ∂ⱼ`. -/
theorem lemma_3_2 {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * f y) x +
        CliffordAlgebra.ι (euclideanQuadraticForm m) x * smoothDirac f x =
      -((2 : ℝ) • smoothEuler f x) - (m : ℝ) • f x ∧
      smoothRightDirac (fun y => f y * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x +
          smoothRightDirac f x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
        -((2 : ℝ) • smoothEuler f x) - (m : ℝ) • f x :=
  ⟨smoothDirac_smoothPosition_add hf, smoothRightDirac_mul_position_add hf⟩

/-- **[BDKD05, Remark 3.3], p. 5**: for `f` homogeneous of degree `p`, `Ef = pf`. -/
theorem remark_3_3 {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {p : ℝ}
    {x : EuclideanPoint m} (hhom : ∀ t : ℝ, 0 < t → f (t • x) = t ^ p • f x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler f x = p • f x :=
  smoothEuler_eq_smul_of_homogeneous hhom hf

/-- **[BDKD05, Lemma 3.4], p. 5**: for an `s`-vector function `f`,
`∂(fx) = (∂f)x + (−1)^{s+1}(m − 2s)f` and `(xf)∂ = x(f∂) + (−1)^{s+1}(m − 2s)f` (for every `s`). -/
theorem lemma_3_4 {m s : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hs : f x ∈ euclideanGrade m s) :
    smoothDirac (fun y => f y * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        smoothDirac f x * CliffordAlgebra.ι (euclideanQuadraticForm m) x +
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • f x ∧
      smoothRightDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * f y) x =
        CliffordAlgebra.ι (euclideanQuadraticForm m) x * smoothRightDirac f x +
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • f x :=
  ⟨smoothDirac_mul_position_eq hf (sum_gen_mul_mul_gen_of_mem_euclideanGrade hs),
    smoothRightDirac_position_mul_eq hf (sum_gen_mul_mul_gen_of_mem_euclideanGrade hs)⟩

/-- **[BDKD05, Lemma 3.6], p. 6**: for an `s`-vector function `f`,
`∂(xfx) = −(m + 2E + 2)fx − x(∂f)x + (−1)^s(m − 2s)xf` and
`(xfx)∂ = −(m + 2E + 2)xf − x(f∂)x + (−1)^s(m − 2s)fx`. -/
theorem lemma_3_6 {m s : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hs : f x ∈ euclideanGrade m s) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * f y *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + 2) • (f x * CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
          (2 : ℝ) • (smoothEuler f x * CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
          CliffordAlgebra.ι (euclideanQuadraticForm m) x * smoothDirac f x *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            (CliffordAlgebra.ι (euclideanQuadraticForm m) x * f x) ∧
      smoothRightDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * f y *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + 2) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * f x) -
          (2 : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * smoothEuler f x) -
          CliffordAlgebra.ι (euclideanQuadraticForm m) x * smoothRightDirac f x *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            (f x * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  ⟨smoothDirac_position_mul_mul_position_eq hf (sum_gen_mul_mul_gen_of_mem_euclideanGrade hs),
    smoothRightDirac_position_mul_mul_position_eq hf
      (sum_gen_mul_mul_gen_of_mem_euclideanGrade hs)⟩

/-- **[BDKD05, Proposition 3.8], p. 7**: `∂P_p^{(s)}(ω) = −(p/r)ωP_p^{(s)}(ω)` and
`P_p^{(s)}(ω)∂ = −(p/r)P_p^{(s)}(ω)ω` at `x = rω ≠ 0`. -/
theorem proposition_3_8_dirac {m p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac (fun y => ∑ k, P k ((euclideanNorm y)⁻¹ • y) • b k) x =
        (-(p : ℝ) / euclideanNorm x) • (CliffordAlgebra.ι (euclideanQuadraticForm m)
          ((euclideanNorm x)⁻¹ • x) * ∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k) ∧
      smoothRightDirac (fun y => ∑ k, P k ((euclideanNorm y)⁻¹ • y) • b k) x =
        (-(p : ℝ) / euclideanNorm x) • ((∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x)) :=
  ⟨hP.smoothDirac_sphere hx, hP.smoothRightDirac_sphere hx⟩

/-- **[BDKD05, Proposition 3.8], p. 7**, on the unit sphere: `∂_ωP_p^{(s)} = −pωP_p^{(s)}`,
`P_p^{(s)}∂_ω = −pP_p^{(s)}ω`, `ω∂_ωP_p^{(s)} = P_p^{(s)}∂_ωω = pP_p^{(s)}` and
`∂_ω(ωP_p^{(s)}) = (P_p^{(s)}ω)∂_ω = −(m + p − 1)P_p^{(s)}`. -/
theorem proposition_3_8_omega {m p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    (sphericalDiracOmega (fun y => ∑ k, P k y • b k) x =
        -(p : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • b k) ∧
      sphericalDiracOmegaRight (fun y => ∑ k, P k y • b k) x =
        -(p : ℝ) • ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x)) ∧
    (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        sphericalDiracOmega (fun y => ∑ k, P k y • b k) x = (p : ℝ) • ∑ k, P k x • b k ∧
      sphericalDiracOmegaRight (fun y => ∑ k, P k y • b k) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x = (p : ℝ) • ∑ k, P k x • b k) ∧
    (sphericalDiracOmega (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • b k) x = -((m : ℝ) + p - 1) • ∑ k, P k x • b k ∧
      sphericalDiracOmegaRight (fun y => (∑ k, P k y • b k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + p - 1) • ∑ k, P k x • b k) :=
  ⟨hP.sphericalDiracOmega_vector x, hP.position_mul_sphericalDiracOmega_vector hx,
    hP.sphericalDiracOmega_position_mul hx⟩

/-- **[BDKD05, Proposition 3.8], p. 7**, on the unit sphere, the corrected forms:
`∂_ω(P_p^{(s)}ω) = (ωP_p^{(s)})∂_ω = (−1)^{s+1}(m − 2s)P_p^{(s)} − (p + 1)ωP_p^{(s)}ω` (printed
`(−1)^{s+1}(m − 2)`, `proposition_3_8_printed`), `∂_ω(ωP_p^{(s)}ω) = −(m + p)P_p^{(s)}ω +
(−1)^s(m − 2s)ωP_p^{(s)}` and `(ωP_p^{(s)}ω)∂_ω = −(m + p)ωP_p^{(s)} + (−1)^s(m − 2s)P_p^{(s)}ω`
(for every `p`, the paper's `p ≠ 0` included). -/
theorem proposition_3_8_omega_sandwich {m p s : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    (sphericalDiracOmega (fun y => (∑ k, P k y • b k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • ∑ k, P k x • b k -
          ((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
            (∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) ∧
      sphericalDiracOmegaRight (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • b k) x =
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • ∑ k, P k x • b k -
          ((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
            (∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x)) ∧
    (sphericalDiracOmega (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + p) • ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • b k) ∧
      sphericalDiracOmegaRight (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + p) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • b k) -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x)) :=
  ⟨hP.sphericalDiracOmega_mul_position (sum_gen_mul_mul_gen_of_mem_euclideanGrade <| hb ·) x,
    hP.sphericalDiracOmega_position_mul_mul_position
      (sum_gen_mul_mul_gen_of_mem_euclideanGrade <| hb ·) hx⟩

/-- **[BDKD05, Proposition 3.8], p. 7**: `∂²_ωP_p^{(s)} = P_p^{(s)}∂²_ω = p(m + p − 1)P_p^{(s)}`
on the unit sphere, `∂_ω` applied to the extension `−pxP_p^{(s)}` of `∂_ωP_p^{(s)}`. -/
theorem proposition_3_8_omega_sq {m p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    sphericalDiracOmega (fun y => -(p : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • b k)) x = ((p : ℝ) * ((m : ℝ) + p - 1)) • ∑ k, P k x • b k ∧
      sphericalDiracOmegaRight (fun y => -(p : ℝ) • ((∑ k, P k y • b k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x =
        ((p : ℝ) * ((m : ℝ) + p - 1)) • ∑ k, P k x • b k :=
  hP.sphericalDiracOmega_sq_vector hx

/-- **[BDKD05, Proposition 3.8], p. 7**, on the unit sphere: `Δ*P_p^{(s)} = −p(p + m − 2)P_p^{(s)}`,
`Δ*(ωP_p^{(s)}) = −(p + 1)(m + p − 1)ωP_p^{(s)}`, `Δ*(P_p^{(s)}ω) = −(p + 1)(m + p − 1)P_p^{(s)}ω`
and `Δ*(ωP_p^{(s)}ω) = 2(−1)^{s+1}(m − 2s)P_p^{(s)} − (m + p)(p + 2)ωP_p^{(s)}ω`. -/
theorem proposition_3_8_laplace_beltrami {m p s : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    cliffordLaplaceBeltrami (fun y => ∑ k, P k y • b k) x =
        (-((p : ℝ) * (p + m - 2))) • ∑ k, P k x • b k ∧
      cliffordLaplaceBeltrami (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • b k) x =
        (-((p + 1 : ℝ) * (m + p - 1))) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • b k) ∧
      cliffordLaplaceBeltrami (fun y => (∑ k, P k y • b k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        (-((p + 1 : ℝ) * (m + p - 1))) •
          ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) ∧
      cliffordLaplaceBeltrami (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        (2 * ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s))) • ∑ k, P k x • b k -
          (((m : ℝ) + p) * (p + 2)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
            (∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  hP.cliffordLaplaceBeltrami_sphere (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) hx

/-- **[BDKD05, §3], pp. 7–8**: `r^pP_p^{(s)}(ω) = P_p^{(s)}(x)`, a left and right monogenic
homogeneous `s`-vector valued polynomial whose restriction to the sphere is `P_p^{(s)}(ω)`. -/
theorem section_3_inner {m p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m s)
    (hP : IsCliffordMonogenicHomogeneous p P b) {x : EuclideanPoint m} (hx : x ≠ 0) :
    euclideanNorm x ^ p • ∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k = ∑ k, P k x • b k ∧
      ∑ k, P k x • b k ∈ euclideanGrade m s ∧
      smoothDirac (fun y => ∑ k, P k y • b k) = 0 ∧ smoothRightDirac (fun y => ∑ k, P k y • b k) = 0 :=
  ⟨hP.rpow_smul_sphere hx, sum_smul_mem_euclideanGrade hb _, hP.left, hP.right⟩

/-- **[BDKD05, §3], p. 8**: `Q^{(s,l)}_p = xP_p^{(s)}/r^{m+2p}` is left and
`Q^{(s,r)}_p = P_p^{(s)}x/r^{m+2p}` right monogenic off the origin, and they are
`ωP_p^{(s)}(ω)/r^{m+p−1}` and `P_p^{(s)}(ω)ω/r^{m+p−1}`, homogeneous of degree `−(m + p − 1)`. -/
theorem section_3_outer {m p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m s)
    (hP : IsCliffordMonogenicHomogeneous p P b) {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) y * ∑ k, P k y • b k)) x = 0 ∧
      smoothRightDirac (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) •
        ((∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x = 0 ∧
      (euclideanNorm x ^ (-((m : ℝ) + 2 * p)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • b k) =
        euclideanNorm x ^ (-((m : ℝ) + p - 1)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
            ∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k) ∧
      euclideanNorm x ^ (-((m : ℝ) + 2 * p)) •
          ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
        euclideanNorm x ^ (-((m : ℝ) + p - 1)) •
          ((∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x))) :=
  ⟨hP.smoothDirac_outer_left hx, hP.smoothRightDirac_outer_right
    (fun k => reverse_eq_neg_one_pow_smul_of_mem_euclideanGrade (hb k)) hx,
    hP.outer_eq_rpow_sphere hx⟩

/-- **[BDKD05, Remark 3.9], p. 8**: `∫ωP_p^{(s)}(ω) dS = ∫P_p^{(s)}(ω)ω dS = 0` (`p + m ≥ 2`),
assembled. -/
theorem remark_3_9 {m p : ℕ} (hpm : 1 < p + m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) :
    ∑ j, ∑ k, (∫ u, (euclideanSpaceEquiv m u) j * P k (euclideanSpaceEquiv m u) ∂sphereMeasure m) •
        (euclideanCliffordGenerator j * b k) = 0 ∧
      ∑ j, ∑ k, (∫ u, (euclideanSpaceEquiv m u) j * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (b k * euclideanCliffordGenerator j) = 0 :=
  hP.sum_integral_sphere_coord_mul_smul_eq_zero hpm

/-- **[BDKD05, Remark 3.9], p. 8**: `∫P_p^{(s)}(ω) dS = 0` for `p ≥ 1`, `P_p^{(s)}(ω)` being a
spherical harmonic, in coordinates for linearly independent `bₖ`. -/
theorem remark_3_9_mean {m p : ℕ} (hp : 1 ≤ p) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hli : LinearIndependent ℝ b) (hP : IsCliffordMonogenicHomogeneous p P b) (k : ι) :
    ∫ u, P k (euclideanSpaceEquiv m u) ∂sphereMeasure m = 0 :=
  hP.integral_sphere_eq_zero hli hp k

/-- **[BDKD05, §3], p. 8**, recalling [BDS04, §7]: for a vector-valued `P_p = ∂T_{p+1}`,
`T_{p+1}` homogeneous of degree `p + 1`, `xP_p + P_px = −2(p + 1)T_{p+1}`. -/
theorem section_3_vector {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • euclideanCliffordGenerator k) +
        (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-2 * ((p : ℝ) + 1) * S x) • (1 : EuclideanCliffordAlgebra m) :=
  IsVectorMonogenicHomogeneous.position_mul_add_mul_position hS hSs hSh x

/-- **[BDKD05, §3], p. 8**: for an `s`-vector valued `F`, `∂F = ∂^−F + ∂^+F` with
`∂^−F = [∂F]_{s−1}` an `(s − 1)`-vector and `∂^+F = [∂F]_{s+1}` an `(s + 1)`-vector; and
`vF = v • F + v ∧ F` with `v • F = [vF]_{s−1}`, `v ∧ F = [vF]_{s+1}`. -/
theorem section_3_split {m s : ℕ} {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : ∀ y, F y ∈ euclideanGrade m s) (x v : EuclideanPoint m) :
    smoothDiracInner F x + smoothDiracOuter F x = smoothDirac F x ∧
      smoothDiracInner F x ∈ euclideanGrade m (s - 1) ∧
      smoothDiracOuter F x ∈ euclideanGrade m (s + 1) ∧
      vectorInner v (F x) + vectorOuter v (F x) = CliffordAlgebra.ι (euclideanQuadraticForm m) v * F x ∧
      vectorInner v (F x) ∈ euclideanGrade m (s - 1) ∧
      vectorOuter v (F x) ∈ euclideanGrade m (s + 1) :=
  ⟨smoothDiracInner_add_smoothDiracOuter F x, smoothDiracInner_mem_euclideanGrade hF x,
    smoothDiracOuter_mem_euclideanGrade hF x, vectorInner_add_vectorOuter v (F x),
    vectorInner_mem_euclideanGrade v (hF x), vectorOuter_mem_euclideanGrade v (hF x)⟩

/-- **[BDKD05, Proposition 3.10 (i), (ii)], p. 9**: `∂^−(x • P_p^{(s)}) = 0` and
`∂^+(x • P_p^{(s)}) = −(p + s)P_p^{(s)}`, `s ≥ 1`. -/
theorem proposition_3_10_i_ii {m p s : ℕ} (hs : 1 ≤ s) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    (x : EuclideanPoint m) :
    smoothDiracInner (fun y => vectorInner y (∑ k, P k y • b k)) x = 0 ∧
      smoothDiracOuter (fun y => vectorInner y (∑ k, P k y • b k)) x =
        (-((p : ℝ) + s)) • ∑ k, P k x • b k :=
  hP.smoothDirac_inner_outer_vectorInner_position hs hb x

/-- **[BDKD05, Proposition 3.10 (iii), (iv)], p. 9**: `∂^−(x ∧ P_p^{(s)}) = −(p − s + m)P_p^{(s)}`
and `∂^+(x ∧ P_p^{(s)}) = 0`. -/
theorem proposition_3_10_iii_iv {m p s : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    (x : EuclideanPoint m) :
    smoothDiracInner (fun y => vectorOuter y (∑ k, P k y • b k)) x =
        (-((p : ℝ) - s + m)) • ∑ k, P k x • b k ∧
      smoothDiracOuter (fun y => vectorOuter y (∑ k, P k y • b k)) x = 0 :=
  hP.smoothDirac_inner_outer_vectorOuter_position hb x

/-- **[BDKD05, Proposition 3.10], proof, p. 9**: `∂(x • P_p^{(s)}) = −(p + s)P_p^{(s)}` and
`∂(x ∧ P_p^{(s)}) = −(p − s + m)P_p^{(s)}`, i.e. `∂(xP_p^{(s)} + (−1)^{s+1}P_p^{(s)}x) =
−2(p + s)P_p^{(s)}` and `∂(xP_p^{(s)} + (−1)^sP_p^{(s)}x) = −2(p − s + m)P_p^{(s)}`. -/
theorem proposition_3_10_proof {m p s : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    (x : EuclideanPoint m) :
    smoothDirac (fun y => vectorInner y (∑ k, P k y • b k)) x =
        (-((p : ℝ) + s)) • ∑ k, P k x • b k ∧
      smoothDirac (fun y => vectorOuter y (∑ k, P k y • b k)) x =
        (-((p : ℝ) - s + m)) • ∑ k, P k x • b k :=
  ⟨hP.smoothDirac_vectorInner_position hb x, hP.smoothDirac_vectorOuter_position hb x⟩

/-- **[BDKD05, Proposition 3.10], proof, p. 9**: `P_p^{(s)} • x = (−1)^{s−1}x • P_p^{(s)}` and
`P_p^{(s)} ∧ x = (−1)^s x ∧ P_p^{(s)}`: the `(s − 1)`- and `(s + 1)`-vector parts of
`P_p^{(s)}x = (−1)^{s−1}x • P_p^{(s)} + (−1)^s x ∧ P_p^{(s)}`, `s ≥ 1`. -/
theorem proposition_3_10_swap {m s : ℕ} (hs : 1 ≤ s) {a : EuclideanCliffordAlgebra m}
    (ha : a ∈ euclideanGrade m s) (x : Fin m → ℝ) :
    a * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      ((-1 : ℝ) ^ (s - 1)) • vectorInner x a + ((-1 : ℝ) ^ s) • vectorOuter x a :=
  mul_ι_eq_vectorInner_add_vectorOuter hs x ha

/-- **[BDKD05, Corollary 3.11 (i)], pp. 9–10**: `S_{p+1}^{(s+1)} = −x ∧ P_p^{(s)}/(p − s + m)` is an
`(s + 1)`-vector valued harmonic homogeneous polynomial of degree `p + 1` with
`∂^−S_{p+1}^{(s+1)} = P_p^{(s)}`, `∂^+S_{p+1}^{(s+1)} = 0` and `∂S_{p+1}^{(s+1)} = P_p^{(s)}`. -/
theorem corollary_3_11_i {m p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m s)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hκ : (p : ℝ) - s + m ≠ 0)
    (x : EuclideanPoint m) :
    (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) x ∈
        euclideanGrade m (s + 1) ∧
      (∀ (t : ℝ) (y : EuclideanPoint m),
        (-((p : ℝ) - s + m)⁻¹) • vectorOuter (t • y) (∑ k, P k (t • y) • b k) =
          t ^ (p + 1) • ((-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k))) ∧
      -smoothDirac (smoothDirac
        (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k))) x = 0 ∧
      smoothDiracInner
        (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) x =
          ∑ k, P k x • b k ∧
      smoothDiracOuter
        (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) x = 0 ∧
      smoothDirac
        (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) x =
          ∑ k, P k x • b k :=
  hP.smul_vectorOuter_position_properties hb hκ x

/-- **[BDKD05, Corollary 3.11 (ii)], p. 10**: `T_{p+1}^{(s−1)} = −x • P_p^{(s)}/(p + s)` is an
`(s − 1)`-vector valued harmonic homogeneous polynomial of degree `p + 1` with
`∂^−T_{p+1}^{(s−1)} = 0`, `∂^+T_{p+1}^{(s−1)} = P_p^{(s)}` and `∂T_{p+1}^{(s−1)} = P_p^{(s)}`,
`s ≥ 1`. -/
theorem corollary_3_11_ii {m p s : ℕ} (hs : 1 ≤ s) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    (x : EuclideanPoint m) :
    (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) x ∈
        euclideanGrade m (s - 1) ∧
      (∀ (t : ℝ) (y : EuclideanPoint m),
        (-((p : ℝ) + s)⁻¹) • vectorInner (t • y) (∑ k, P k (t • y) • b k) =
          t ^ (p + 1) • ((-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k))) ∧
      -smoothDirac (smoothDirac
        (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k))) x = 0 ∧
      smoothDiracInner
        (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) x = 0 ∧
      smoothDiracOuter
        (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) x =
          ∑ k, P k x • b k ∧
      smoothDirac
        (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) x =
          ∑ k, P k x • b k :=
  hP.smul_vectorInner_position_properties hs hb x

/-- **[BDKD05, Corollary 3.11 (iii), (iv)], p. 10**: `xP_p^{(s)} + (−1)^sP_p^{(s)}x =
2x ∧ P_p^{(s)}` and `xP_p^{(s)} + (−1)^{s+1}P_p^{(s)}x = 2x • P_p^{(s)}`; with
`S_{p+1}^{(s+1)}`, `T_{p+1}^{(s−1)}` of (i), (ii) these are `−2(p − s + m)S_{p+1}^{(s+1)}` and
`−2(p + s)T_{p+1}^{(s−1)}`. -/
theorem corollary_3_11_iii_iv {m s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m s)
    (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • b k) +
        ((-1 : ℝ) ^ s) • ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
        (2 : ℝ) • vectorOuter x (∑ k, P k x • b k) ∧
      CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • b k) +
        ((-1 : ℝ) ^ (s + 1)) • ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
        (2 : ℝ) • vectorInner x (∑ k, P k x • b k) :=
  IsCliffordMonogenicHomogeneous.position_mul_add_neg_one_pow_mul_position hb x

/-- **[BDKD05, Remark 3.12], p. 10**: for vector-valued `P_p^{(1)}`,
`xP_p^{(1)} − P_p^{(1)}x = 2x ∧ P_p^{(1)} = −2(p + m − 1)S_{p+1}^{(2)}` and
`xP_p^{(1)} + P_p^{(1)}x = 2x • P_p^{(1)} = −2(p + 1)T_{p+1}^{(0)}`, the case `s = 1` of
Corollary 3.11 (iii), (iv). -/
theorem remark_3_12 {m : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hb : ∀ k, b k ∈ euclideanGrade m 1)
    (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • b k) +
        ((-1 : ℝ) ^ 1) • ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
        (2 : ℝ) • vectorOuter x (∑ k, P k x • b k) ∧
      CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • b k) +
        ((-1 : ℝ) ^ (1 + 1)) • ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
        (2 : ℝ) • vectorInner x (∑ k, P k x • b k) :=
  IsCliffordMonogenicHomogeneous.position_mul_add_neg_one_pow_mul_position hb x

/-! ### §4: the finite parts `Fp x₊^μ`, Lemma 4.1 -/

/-- **[BDKD05, §4], p. 10**: for `−n − 1 < μ < −n`, or `n = 0` and `μ > −1`, the integral
`∫₀^∞ x^μ(φ(x) − φ(0) − φ′(0)x − ⋯ − φ^{(n−1)}(0)xⁿ⁻¹/(n − 1)!) dx` defining
`⟨Fp x₊^μ, φ⟩` converges. -/
theorem section_4_integrable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {n : ℕ}
    {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    IntegrableOn (fun x => x ^ μ * (φ x - taylorAtZero φ n x)) (Ioi 0) :=
  integrableOn_finitePart hφ hc h1 h2

/-- **[BDKD05, §4], p. 10**: for `−n − 1 < μ < −n`,
`⟨Fp x₊^μ, φ⟩ = lim_{ε→0⁺} (∫_ε^∞ x^μ φ(x) dx + φ(0) ε^{μ+1}/(μ + 1) + ⋯ +
φ^{(n−1)}(0)/(n − 1)! ε^{μ+n}/(μ + n))`. -/
theorem section_4 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {n : ℕ} {μ : ℝ}
    (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ φ)) :=
  tendsto_finitePart hφ hc h1 h2

/-- **[BDKD05, §4], pp. 10–11**: as a function of `μ`, `⟨x₊^μ, φ⟩` is holomorphic in `Re μ > −1`,
and by analytic continuation `⟨Fp x₊^μ, φ⟩` is holomorphic in `ℂ ∖ {−1, −2, …}`, equal to the
finite part on the real strips; the singular points `−n` are simple poles with residue
`(−1)^{n−1}/(n − 1)! δ^{(n−1)}` (here at `−n − 1`). -/
theorem section_4_holomorphic {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∀ μ : ℂ, -1 < μ.re → DifferentiableAt ℂ
        (fun μ : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) μ) ∧
      (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
        DifferentiableAt ℂ (finitePartCont fun x => (φ x : ℂ)) μ) ∧
      (∀ μ : ℂ, -1 < μ.re → finitePartCont (fun x => (φ x : ℂ)) μ =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) ∧
      (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
        finitePartCont (fun x => (φ x : ℂ)) μ = finitePart N μ φ) ∧
      ∀ n : ℕ, Tendsto (fun μ : ℂ => (μ + n + 1) * finitePartCont (fun x => (φ x : ℂ)) μ)
        (𝓝[≠] (-(n : ℂ) - 1))
        (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n φ 0 : ℝ) : ℂ)))) :=
  finitePartCont_ofReal hφ hc

/-- **[BDKD05, §4], p. 11**: the singular points `μ = −n` of `Fp x₊^μ` are simple poles with
residue `(−1)^{n−1}/(n − 1)! δ^{(n−1)}`, as limits from the strip below and the strip above. -/
theorem section_4_residue {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {n : ℕ}
    (hn : 1 ≤ n) :
    Tendsto (fun μ => (μ + n) * finitePart n μ φ) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) ∧
      Tendsto (fun μ => (μ + n) * finitePart (n - 1) μ φ) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) :=
  tendsto_mul_finitePart_delta hφ hc hn

/-- **[BDKD05, §4], p. 11**: `(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`, `μ ≠ 0, −1, −2, …`:
`−⟨Fp x₊^μ, φ′⟩ = μ⟨Fp x₊^{μ−1}, φ⟩` for `−N < μ < −N + 1`, or `N = 0` and `μ > 0`. -/
theorem section_4_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {N : ℕ}
    {μ : ℝ} (h1 : -(N : ℝ) < μ) (h2 : N = 0 ∨ μ < -(N : ℝ) + 1) :
    -finitePart (N - 1) μ (deriv φ) = μ * finitePart N (μ - 1) φ :=
  finitePart_deriv hφ hc h1 h2

/-- **[BDKD05, §4], p. 11**: `x Fp x₊^μ = Fp x₊^{μ+1}`, `μ ≠ −1, −2, …`: `⟨Fp x₊^μ, xφ⟩ =
⟨Fp x₊^{μ+1}, φ⟩`, the strip index `n` of `μ` becoming `n − 1` for `μ + 1`. -/
theorem section_4_multiplication {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (μ : ℝ) :
    finitePart n μ (fun x => x * φ x) = finitePart (n - 1) (μ + 1) φ :=
  finitePart_mul_id hφ n μ

/-- **[BDKD05, §4], p. 11**: the monomial pseudofunctions `Fp x₊^{−n}`:
`⟨Fp x₊^{−n}, φ⟩ = lim_{ε→0⁺} (∫_ε^∞ x^{−n}φ(x) dx + φ(0) ε^{−n+1}/(−n + 1) + ⋯ +
φ^{(n−2)}(0)/(n − 2)! ε^{−1}/(−1) + φ^{(n−1)}(0)/(n − 1)! ln ε)`. -/
theorem section_4_pseudofunction {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * φ x) + ∑ j ∈ Finset.range (n - 1),
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ ((j : ℝ) - n + 1) / ((j : ℝ) - n + 1)) +
        iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ) * Real.log ε)
      (𝓝[>] 0) (𝓝 (pseudofunction n φ)) :=
  tendsto_pseudofunction hφ hc hn

/-- **[BDKD05, §4], p. 11**: `(d/dx) Fp x₊^{−n} = (−n) Fp x₊^{−n−1} + (−1)ⁿ (1/n!) δ⁽ⁿ⁾`,
`⟨δ⁽ⁿ⁾, φ⟩ = (−1)ⁿφ⁽ⁿ⁾(0)`. -/
theorem section_4_pseudofunction_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (n : ℕ) :
    -pseudofunction n (deriv φ) = -(n : ℝ) * pseudofunction (n + 1) φ +
      (-1) ^ n / (n.factorial : ℝ) * ((-1) ^ n * iteratedDeriv n φ 0) :=
  pseudofunction_deriv_delta hφ hc n

/-- **[BDKD05, §4], p. 11**: `x Fp x₊^{−1} = Y(x)`, the Heaviside distribution:
`⟨Fp x₊^{−1}, xφ⟩ = ∫₀^∞ φ`. -/
theorem section_4_pseudofunction_mul_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    pseudofunction 1 (fun x => x * φ x) = ∫ x in Ioi 0, φ x :=
  pseudofunction_one_mul_id hφ hc

/-- **[BDKD05, §4], p. 11**: `x Fp x₊^{−n} = Fp x₊^{−n+1}`, `n = 2, 3, …`, here for `n + 1`:
`⟨Fp x₊^{−n−1}, xφ⟩ = ⟨Fp x₊^{−n}, φ⟩`. -/
theorem section_4_pseudofunction_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    pseudofunction (n + 1) (fun x => x * φ x) = pseudofunction n φ :=
  pseudofunction_mul_id hφ n

/-- **[BDKD05, Lemma 4.1], p. 11**: if `φ(0) = φ′(0) = ⋯ = φ^{(k−1)}(0) = 0`, then `(1/xᵏ)φ` is a
test function, `⟨Fp x₊^μ, (1/xᵏ)φ⟩ = ⟨Fp x₊^{μ−k}, φ⟩` for `μ ∉ {0, 1, …, k − 1}` and
`⟨x₊ⁿ, (1/xᵏ)φ⟩ = ⟨Fp x₊^{n−k}, φ⟩` for `n = 0, 1, …, k − 1`. -/
theorem lemma_4_1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {k : ℕ}
    (h0 : ∀ j < k, iteratedDeriv j φ 0 = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, x ≠ 0 → ψ x = φ x / x ^ k) ∧
      (∀ μ : ℝ, (∀ i : ℕ, i < k → μ ≠ i) → finitePartPow μ ψ = finitePartPow (μ - k) φ) ∧
      ∀ n : ℕ, n < k → ∫ x in Ioi 0, x ^ n * ψ x = finitePartPow ((n : ℝ) - k) φ :=
  exists_finitePartPow_div_pow hφ hc h0

/-! ### §5: generalized spherical means -/

/-- **[BDKD05, Proposition 5.1 (i)], pp. 12–13**: `Σ⁰_{p,s}[φ]` is an even test function on the
real `r`-axis, its derivatives of odd order vanish at `r = 0`, and
`{∂_r^{2l}Σ⁰_{p,s}}_{r=0} = (2l)!/((p_e + 2l)! C(p_e/2 + l)) Δ^{p_e/2+l}(φP_p^{(s)})(0)`; in
coordinates and times `a_m`. -/
theorem proposition_5_1_i_zero {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (k : ι) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ (-r) =
      r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) ∧
    (∀ n : ℕ, Odd n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 = 0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 =
        (2 * l).factorial / ((2 * (p / 2 + l)).factorial *
          (2 ^ (2 * (p / 2 + l)) * (p / 2 + l).factorial / (2 * (p / 2 + l)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l : ℕ)) / Real.Gamma (m / 2)))) *
          ((sphereMeasure m).real univ * (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) :=
  hP.mean_taylor hm hφ k

/-- **[BDKD05, Proposition 5.1 (i)], pp. 12–13**: `Σ²_{p,s}[φ]` is an even test function on the
real `r`-axis, its derivatives of odd order vanish at `r = 0`, and
`{∂_r^{2l}Σ²_{p,s}}_{r=0} = (2l)!/((p_e + 2l + 2)! C(p_e/2 + l + 1))
Δ^{p_e/2+l+1}(xP_p^{(s)}xφ)(0)`; in coordinates and times `a_m`. -/
theorem proposition_5_1_i_two {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin m) (k : ι) (j : Fin m) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ (-r) =
      r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) ∧
    (∀ n : ℕ, Odd n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) 0 =
        0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) 0 =
        (2 * l).factorial / ((2 * (p / 2 + l + 1)).factorial *
          (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial / (2 * (p / 2 + l + 1)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
          ((sphereMeasure m).real univ *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) :=
  hP.sandwichMean_taylor hm hφ i k j

/-- **[BDKD05, Proposition 5.1 (ii)], p. 13**: `Σ¹_{p,s}[φ]` and `Σ³_{p,s}[φ]` are odd test
functions on the real `r`-axis, their derivatives of even order vanish at `r = 0`, and
`{∂_r^{2l+1}Σ¹_{p,s}}_{r=0} = (2l + 1)!/((p_e + 2l + 1)!) (−1)^{p_e/2+l+1}/C(p_e/2 + l + 1)
⟨(∂^{p_e+2l+1}δ)P_p^{(s)}, φ⟩`; in coordinates (the same for `Σ¹` and `Σ³`), times `a_m`, the
pairing written out. -/
theorem proposition_5_1_ii {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (j : Fin m) (k : ι) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ (-r) =
      -(r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r)) ∧
    (∀ n : ℕ, Even n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 = 0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l + 1)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 =
        (2 * l + 1).factorial / ((2 * (p / 2 + l) + 1).factorial *
          (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
            (2 * (p / 2 + l + 1)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
          ((sphereMeasure m).real univ *
            coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) :=
  hP.coordMean_taylor hm hφ j k

/-- **[BDKD05, Proposition 5.2], p. 13**: `Σ⁰[∂f] = (∂_r + (m − 1)/r)Σ¹[f]` for a Clifford-valued
`f = ∑ₐ fₐcₐ`, times `a_m r`, `r > 0`. -/
theorem proposition_5_2_i {m : ℕ} (hm : 0 < m) {κ : Type*} [Fintype κ]
    {f : κ → EuclideanPoint m → ℝ} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (c : κ → EuclideanCliffordAlgebra m) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ a, sphereIntegralRadial m (coordDeriv j (f a)) r • (euclideanCliffordGenerator j * c a) =
      r • ∑ j, ∑ a, deriv (sphereIntegralRadialCoord m j (f a)) r •
          (euclideanCliffordGenerator j * c a) +
        ((m : ℝ) - 1) • ∑ j, ∑ a, sphereIntegralRadialCoord m j (f a) r •
          (euclideanCliffordGenerator j * c a) :=
  mul_sum_sphereIntegralRadial_coordDeriv_smul hm hf c hr

/-- **[BDKD05, Proposition 5.2], p. 13**: `Σ¹[∂f] = −∂_rΣ⁰[f]` for `f = ∑ₐ fₐcₐ`, times `a_m r`. -/
theorem proposition_5_2_ii {m : ℕ} {κ : Type*} [Fintype κ] {f : κ → EuclideanPoint m → ℝ}
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (c : κ → EuclideanCliffordAlgebra m) (r : ℝ) :
    r • ∑ i, ∑ j, ∑ a, sphereIntegralRadialCoord m i (coordDeriv j (f a)) r •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j * c a) =
      -r • ∑ a, deriv (sphereIntegralRadial m (f a)) r • c a :=
  mul_sum_sphereIntegralRadialCoord_coordDeriv_smul hf c r

/-- **[BDKD05, Proposition 5.2], p. 13**: `Σ⁰[∂_ωf] = (m − 1)Σ¹[f]` for `f = ∑ₐ fₐcₐ`, times
`a_m`, `r > 0`. -/
theorem proposition_5_2_iii {m : ℕ} (hm : 0 < m) {κ : Type*} [Fintype κ]
    {f : κ → EuclideanPoint m → ℝ} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (c : κ → EuclideanCliffordAlgebra m) {r : ℝ} (hr : 0 < r) :
    ∑ j, ∑ a, sphereIntegralRadial m (angularDeriv m j (f a)) r •
        (euclideanCliffordGenerator j * c a) =
      ((m : ℝ) - 1) • ∑ j, ∑ a, sphereIntegralRadialCoord m j (f a) r •
        (euclideanCliffordGenerator j * c a) :=
  sum_sphereIntegralRadial_angularDeriv_smul hm hf c hr

/-- **[BDKD05, Proposition 5.2], p. 13**: `Σ¹[∂_ωf] = 0` for `f = ∑ₐ fₐcₐ`, times `a_m`, `r > 0`. -/
theorem proposition_5_2_iv {m : ℕ} {κ : Type*} [Fintype κ] {f : κ → EuclideanPoint m → ℝ}
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (c : κ → EuclideanCliffordAlgebra m) {r : ℝ} (hr : 0 < r) :
    ∑ i, ∑ j, ∑ a, sphereIntegralRadialCoord m i (angularDeriv m j (f a)) r •
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j * c a) = 0 :=
  sum_sphereIntegralRadialCoord_angularDeriv_smul hf c hr

/-- **[BDKD05, Proposition 5.4 (i)], p. 14**: `Σ⁰_{p,s}[φ∂] = (∂_r + (m + p_e − 1)/r)Σ¹_{p,s}[φ]`,
`Σ⁰_{p,s}[φ∂]` the mean of `rᵉ(∂φ)P_p^{(s)}(ω)`; times `a_m r`, `r > 0`. -/
theorem proposition_5_4_i {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator j * b k) =
      r • ∑ j, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ t) r •
          (euclideanCliffordGenerator j * b k) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1) • ∑ j, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) •
          (euclideanCliffordGenerator j * b k) :=
  mul_mean_dirac_left hm hP hφ hr

/-- **[BDKD05, Proposition 5.4 (ii)], p. 14**: `Σ⁰_{p,s}[∂φ] = (∂_r + (m + p_e − 1)/r)Σ³_{p,s}[φ]`,
`Σ⁰_{p,s}[∂φ]` the mean of `rᵉP_p^{(s)}(ω)(∂φ)`; times `a_m r`, `r > 0`. -/
theorem proposition_5_4_ii {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) (coordDeriv j φ) r) •
        (b k * euclideanCliffordGenerator j) =
      r • ∑ j, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ t) r •
          (b k * euclideanCliffordGenerator j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1) • ∑ j, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) •
          (b k * euclideanCliffordGenerator j) :=
  mul_mean_dirac_right hm hP hφ hr

/-- **[BDKD05, Proposition 5.5 (i)], p. 14**: `rΣ¹_{p,s}[φ∂] = (−r∂_r + 2p − p_e)Σ⁰_{p,s}[φ]`
(`2p − p_e = p + e`), `Σ¹_{p,s}[φ∂]` the mean of `rᵉ(∂φ)ωP_p^{(s)}(ω)`; times `a_m`, `r > 0`. -/
theorem proposition_5_5_i {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator j * (euclideanCliffordGenerator i * b k)) =
      -r • ∑ k, deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ t) r • b k +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ)) •
          ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • b k :=
  mul_mean_coord_dirac_left hm hP hφ hr

/-- **[BDKD05, Proposition 5.5 (ii)], p. 14**: `rΣ³_{p,s}[∂φ] = (−r∂_r + 2p − p_e)Σ⁰_{p,s}[φ]`,
`Σ³_{p,s}[∂φ]` the mean of `rᵉP_p^{(s)}(ω)ω(∂φ)`; times `a_m`, `r > 0`. -/
theorem proposition_5_5_ii {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        ((b k * euclideanCliffordGenerator i) * euclideanCliffordGenerator j) =
      -r • ∑ k, deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ t) r • b k +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ)) •
          ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • b k :=
  mul_mean_coord_dirac_right hm hP hφ hr

/-- **[BDKD05, Proposition 5.6], p. 14**: `rΣ¹_{p,s}[∂φ] = (r∂_r + m + p_e)Σ²_{p,s}[φ] +
(−1)^s(m − 2s)Σ⁰_{p,s}[φ]`, `Σ¹_{p,s}[∂φ]` the mean of `rᵉωP_p^{(s)}(ω)(∂φ)`; times `a_m`,
`r > 0`. -/
theorem proposition_5_6_i {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) =
      r • ∑ i, ∑ k, ∑ j, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r •
          (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) • ∑ i, ∑ k, ∑ j, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
          (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) -
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
          ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • b k :=
  mul_sandwichMean_rightDirac hm hP (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) hφ hr

/-- **[BDKD05, Proposition 5.6], p. 14**: `rΣ³_{p,s}[φ∂] = (r∂_r + m + p_e)Σ²_{p,s}[φ] +
(−1)^s(m − 2s)Σ⁰_{p,s}[φ]`, `Σ³_{p,s}[φ∂]` the mean of `rᵉ(∂φ)P_p^{(s)}(ω)ω`; times `a_m`,
`r > 0`. -/
theorem proposition_5_6_ii {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator j * b k * euclideanCliffordGenerator i) =
      r • ∑ i, ∑ k, ∑ j, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r •
          (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) • ∑ i, ∑ k, ∑ j, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
          (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) -
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
          ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • b k :=
  mul_sandwichMean_leftDirac hm hP (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) hφ hr

/-- **[BDKD05, Proposition 5.7 (i)], p. 15**: `rΣ²_{p,s}[∂φ] = (−r∂_r + 2p − p_e + 1)Σ¹_{p,s}[φ] +
(−1)^{s+1}(m − 2s)Σ³_{p,s}[φ]`, `Σ²_{p,s}[∂φ]` the mean of `rᵉωP_p^{(s)}(ω)ω(∂φ)`; times `a_m`,
`r > 0`. -/
theorem proposition_5_7_i {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x * x l) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator l *
          euclideanCliffordGenerator j) =
      -r • ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ t) r •
          (euclideanCliffordGenerator i * b k) +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ) + 1) • ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
          (euclideanCliffordGenerator i * b k) +
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
          (b k * euclideanCliffordGenerator i) :=
  mul_sandwichMean_dirac_right hm hP (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) hφ
    hr

/-- **[BDKD05, Proposition 5.7 (ii)], p. 15**: `rΣ²_{p,s}[φ∂] = (−r∂_r + 2p − p_e + 1)Σ³_{p,s}[φ] +
(−1)^{s+1}(m − 2s)Σ¹_{p,s}[φ]`, `Σ²_{p,s}[φ∂]` the mean of `rᵉ(∂φ)ωP_p^{(s)}(ω)ω`; times `a_m`,
`r > 0`. -/
theorem proposition_5_7_ii {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x * x l) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator j * (euclideanCliffordGenerator i * b k *
          euclideanCliffordGenerator l)) =
      -r • ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ t) r •
          (b k * euclideanCliffordGenerator i) +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ) + 1) • ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
          (b k * euclideanCliffordGenerator i) +
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
          (euclideanCliffordGenerator i * b k) :=
  mul_sandwichMean_dirac_left hm hP (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) hφ
    hr

/-! ### §6: the Dirac operator on `T^{(s)}_{λ,p}` -/

/-- **[BDKD05, Proposition 6.1], p. 15**: for `λ + m − 1 + p_e ≠ 0, −1, −2, …`,
`∂T^{(s)}_{λ,p} = λU^{(s)}_{λ−1,p}` and `T^{(s)}_{λ,p}∂ = λV^{(s)}_{λ−1,p}`. -/
theorem proposition_6_1 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {lam : ℝ}
    (hlam : ∀ n : ℕ, lam + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (cliffordSphericalT m p P b lam) φ =
        lam • cliffordSphericalU m p P b (lam - 1) φ ∧
      rightDiracFunctional (cliffordSphericalT m p P b lam) φ =
        lam • cliffordSphericalV m p P b (lam - 1) φ :=
  (dirac_cliffordSpherical_of_ne hm hP hφ hcs hlam).1

/-- **[BDKD05, Propositions 6.2, 6.3 (i)], p. 16**: for `λ + m − 1 + p_e = −2l`,
`∂T^{(s)}_{−m+1−p_e−2l,p} = −(m + p_e + 2l − 1)U^{(s)}_{−m−p_e−2l,p}`, and the same for
`T^{(s)}_{λ,p}∂` with `V`; `l = 0` is Proposition 6.2. -/
theorem proposition_6_2_6_3_i {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional
        (cliffordSphericalT m p P b (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l - 1)) •
          cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ ∧
      rightDiracFunctional
        (cliffordSphericalT m p P b (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l - 1)) •
          cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ :=
  dirac_cliffordSphericalT_at_even hm hP hφ hcs l

/-- **[BDKD05, Proposition 6.3 (ii)], p. 16**: for `λ + m − 1 + p_e = −2l − 1`,
`∂T^{(s)}_{−m−p_e−2l,p} = −(m + p_e + 2l)U^{(s)}_{−m−p_e−2l−1,p} +
a_m(−1)^{K+1}(∂^{2K+1}δ)P_p^{(s)}/((2K + 1)! C(K + 1))`, `K = p_e/2 + l`, and the same for
`T^{(s)}_{λ,p}∂` with `V`; the δ-term written out. -/
theorem proposition_6_3_ii {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional (cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l)) •
          cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
        ∑ j, ∑ k, ((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
          ((2 * (p / 2 + l) + 1).factorial *
            (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
              (2 * (p / 2 + l + 1)).factorial *
              (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
          (euclideanCliffordGenerator j * b k) ∧
      rightDiracFunctional
        (cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l)) •
          cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
        ∑ j, ∑ k, ((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
          ((2 * (p / 2 + l) + 1).factorial *
            (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
              (2 * (p / 2 + l + 1)).factorial *
              (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
          (b k * euclideanCliffordGenerator j) :=
  dirac_cliffordSphericalT_at_odd hm hP hφ hcs l

/-! ### §7: the Dirac operator on `U^{(s)}_{λ,p}` and `V^{(s)}_{λ,p}` (I) -/

/-- **[BDKD05, Proposition 7.1], p. 16**: for `λ + m − 1 + p_e ≠ 0, −1, −2, …`,
`∂U^{(s)}_{λ,p} = V^{(s)}_{λ,p}∂ = −(λ + m − 1 + 2p)T^{(s)}_{λ−1,p}`. -/
theorem proposition_7_1 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {lam : ℝ}
    (hlam : ∀ n : ℕ, lam + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (cliffordSphericalU m p P b lam) φ =
        (-(lam + m - 1 + 2 * p)) • cliffordSphericalT m p P b (lam - 1) φ ∧
      rightDiracFunctional (cliffordSphericalV m p P b lam) φ =
        (-(lam + m - 1 + 2 * p)) • cliffordSphericalT m p P b (lam - 1) φ :=
  (dirac_cliffordSpherical_of_ne hm hP hφ hcs hlam).2

/-- **[BDKD05, Propositions 7.2, 7.3 (i)], pp. 16–17**: for `λ + m − 1 + p_e = −2l`,
`∂U^{(s)}_{−m−p_e−2l+1,p} = V^{(s)}_{−m−p_e−2l+1,p}∂ = (2l − 2p + p_e)T^{(s)}_{−m−p_e−2l,p} −
a_m/((p_e + 2l)! C(p_e/2 + l)) P_p^{(s)}Δ^{p_e/2+l}δ`; `l = 0` is Proposition 7.2. -/
theorem proposition_7_2_7_3_i {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional
        (cliffordSphericalU m p P b (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 2 * p) •
          cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
        ∑ k, ((sphereMeasure m).real univ / ((2 * (p / 2 + l)).factorial *
          (2 ^ (2 * (p / 2 + l)) * (p / 2 + l).factorial / (2 * (p / 2 + l)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l : ℕ)) / Real.Gamma (m / 2)))) *
          (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) • b k ∧
      rightDiracFunctional
        (cliffordSphericalV m p P b (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 2 * p) •
          cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
        ∑ k, ((sphereMeasure m).real univ / ((2 * (p / 2 + l)).factorial *
          (2 ^ (2 * (p / 2 + l)) * (p / 2 + l).factorial / (2 * (p / 2 + l)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l : ℕ)) / Real.Gamma (m / 2)))) *
          (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) • b k :=
  dirac_cliffordSphericalUV_at_even hm hP hφ hcs l

/-- **[BDKD05, Proposition 7.3 (ii)], p. 17**: for `λ + m − 1 + p_e = −2l − 1`,
`∂U^{(s)}_{−m−p_e−2l,p} = V^{(s)}_{−m−p_e−2l,p}∂ = (2l − 2p + p_e + 1)T^{(s)}_{−m−p_e−2l−1,p}`. -/
theorem proposition_7_3_ii {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 1 - 2 * p) •
          cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ ∧
      rightDiracFunctional
        (cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 1 - 2 * p) •
          cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ :=
  dirac_cliffordSphericalUV_at_odd hm hP hφ hcs l

/-! ### §8: the Dirac operator on `U^{(s)}_{λ,p}` and `V^{(s)}_{λ,p}` (II) -/

/-- **[BDKD05, Proposition 8.1], p. 17**: for `λ + m − 1 + p_e ≠ 0, −1, −2, …`,
`U^{(s)}_{λ,p}∂ = ∂V^{(s)}_{λ,p} = (λ − 1)W^{(s)}_{λ−1,p} + (−1)^{s+1}(m − 2s)T^{(s)}_{λ−1,p}`. -/
theorem proposition_8_1 {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {lam : ℝ}
    (hlam : ∀ n : ℕ, Even n → (0 < n ∨ p % 2 = 0) →
      lam + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    rightDiracFunctional (cliffordSphericalU m p P b lam) φ =
        (lam - 1) • cliffordSphericalW m p P b (lam - 1) φ +
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • cliffordSphericalT m p P b (lam - 1) φ ∧
      leftDiracFunctional (cliffordSphericalV m p P b lam) φ =
        (lam - 1) • cliffordSphericalW m p P b (lam - 1) φ +
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • cliffordSphericalT m p P b (lam - 1) φ :=
  dirac_cliffordSphericalUV_W_of_ne hm hP (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k))
    hφ hcs hlam

/-- **[BDKD05, Propositions 8.2, 8.3 (i)], pp. 17–18**, corrected: for `λ + m − 1 + p_e = −2l`,
`U^{(s)}_{−m−p_e−2l+1,p}∂ = ∂V^{(s)}_{−m−p_e−2l+1,p} = (−1)^{s+1}(m − 2s)T^{(s)}_{−m−p_e−2l,p} −
(m + p_e + 2l)W^{(s)}_{−m−p_e−2l,p} + a_m/((p_e + 2l + 2)! C(p_e/2 + l + 1))
xP_p^{(s)}xΔ^{p_e/2+l+1}δ`; `l = 0` is Proposition 8.2; printed with `(−1)^s(m − 2s)T`
(`proposition_8_2_printed`, `proposition_8_3_i_printed`). -/
theorem proposition_8_2_8_3_i {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    rightDiracFunctional
        (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + l + 1)).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) ∧
      leftDiracFunctional
        (cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + l + 1)).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) :=
  dirac_cliffordSphericalUV_W_at_even hm hP
    (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) hφ hcs l

/-- **[BDKD05, Proposition 8.3 (ii)], p. 18**, corrected: for `λ + m − 1 + p_e = −2l − 1`,
`U^{(s)}_{−m−p_e−2l,p}∂ = ∂V^{(s)}_{−m−p_e−2l,p} = (−1)^{s+1}(m − 2s)T^{(s)}_{−m−p_e−2l−1,p} −
(m + p_e + 2l + 1)W^{(s)}_{−m−p_e−2l−1,p}`; printed with `(−1)^s(m − 2s)T`
(`proposition_8_3_ii_printed`). -/
theorem proposition_8_3_ii {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    rightDiracFunctional (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l + 1) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ ∧
      leftDiracFunctional (cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l + 1) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ :=
  dirac_cliffordSphericalUV_W_at_odd hm hP
    (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) hφ hcs l

/-! ### §9: the Dirac operator on `W^{(s)}_{λ,p}` -/

/-- **[BDKD05, Proposition 9.1], p. 18**: for `λ + m − 1 + p_e ≠ 0, −1, −2, …`,
`∂W^{(s)}_{λ,p} = −(λ + m + 2p)V^{(s)}_{λ−1,p} + (−1)^s(m − 2s)U^{(s)}_{λ−1,p}` and
`W^{(s)}_{λ,p}∂ = −(λ + m + 2p)U^{(s)}_{λ−1,p} + (−1)^s(m − 2s)V^{(s)}_{λ−1,p}`. -/
theorem proposition_9_1 {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {lam : ℝ}
    (hlam : ∀ n : ℕ, Odd n → lam + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (cliffordSphericalW m p P b lam) φ =
        (-(lam + m + 2 * p)) • cliffordSphericalV m p P b (lam - 1) φ -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • cliffordSphericalU m p P b (lam - 1) φ ∧
      rightDiracFunctional (cliffordSphericalW m p P b lam) φ =
        (-(lam + m + 2 * p)) • cliffordSphericalU m p P b (lam - 1) φ -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) • cliffordSphericalV m p P b (lam - 1) φ :=
  dirac_cliffordSphericalW_of_ne hm hP (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k))
    hφ hcs hlam

/-- **[BDKD05, Propositions 9.2, 9.3 (i)], pp. 18–19**: for `λ + m − 1 + p_e = −2l`,
`∂W^{(s)}_{−m−p_e−2l+1,p} = −(2p − p_e − 2l + 1)V^{(s)}_{−m−p_e−2l,p} +
(−1)^s(m − 2s)U^{(s)}_{−m−p_e−2l,p}` and the same for `W^{(s)}_{λ,p}∂` with `U`, `V` exchanged;
`l = 0` is Proposition 9.2. -/
theorem proposition_9_2_9_3_i {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional
        (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) •
            cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ ∧
      rightDiracFunctional
        (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) •
            cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ :=
  dirac_cliffordSphericalW_at_even hm hP
    (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) hφ hcs l

/-- **[BDKD05, Proposition 9.3 (ii)], p. 19**, corrected: for `λ + m − 1 + p_e = −2l − 1`,
`∂W^{(s)}_{−m−p_e−2l,p} = −(2p − p_e − 2l)V^{(s)}_{−m−p_e−2l−1,p} +
(−1)^s(m − 2s)U^{(s)}_{−m−p_e−2l−1,p} − a_m(−1)^{K+1}/((2K + 1)! C(K + 1)) P_p^{(s)}(∂^{2K+1}δ)`,
`K = p_e/2 + l`, the δ-term written out (`(−1)^{K+1}⟨P_p(∂^{2K+1}δ), φ⟩ =
∑ⱼₖ ∂ⱼΔ^K(Pₖφ)(0) bₖeⱼ`), and the same for `W^{(s)}_{λ,p}∂` with `U`, `V` exchanged; printed with
`+a_m(−1)^{K+1}…` (`proposition_9_3_ii_printed`). -/
theorem proposition_9_3_ii {m p s : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hb : ∀ k, b k ∈ euclideanGrade m s) (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) •
            cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ∑ j, ∑ k, ((sphereMeasure m).real univ *
            coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
            ((2 * (p / 2 + l) + 1).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
            (b k * euclideanCliffordGenerator j) ∧
      rightDiracFunctional (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) •
            cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2 * s)) •
            cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ∑ j, ∑ k, ((sphereMeasure m).real univ *
            coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
            ((2 * (p / 2 + l) + 1).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
            (euclideanCliffordGenerator j * b k) :=
  dirac_cliffordSphericalW_at_odd hm hP
    (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) hφ hcs l

/-! ### Errata: the printed forms that fail -/

/-- **[BDKD05, Proposition 3.8], p. 7**, as printed: `∂_ω(P_p^{(s)}(ω)ω) =
(−1)^{s+1}(m − 2)P_p^{(s)}(ω) − (p + 1)ωP_p^{(s)}(ω)ω`, for `(−1)^{s+1}(m − 2s)`
(`proposition_3_8_omega_sandwich`); it fails at `m = 3`, `s = 2`, `p = 1`, `P = x₀e_Ne₀ − x₁e_Ne₁`,
`ω = e₀`. -/
theorem proposition_3_8_printed :
    ¬ ∀ (m p s : ℕ) (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ x : EuclideanPoint m,
      euclideanNorm x = 1 →
      sphericalDiracOmega (fun y => (∑ k, P k y • b k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2)) • ∑ k, P k x • b k -
          ((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • b k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  not_forall_sphericalDiracOmega_mul_position_printed

/-- **[BDKD05, Proposition 8.2], p. 17**, as printed: `U^{(s)}_{−m−p_e+1,p}∂ =
(−1)^s(m − 2s)T^{(s)}_{−m−p_e,p} − (m + p_e)W^{(s)}_{−m−p_e,p} + …`, for the `(−1)^{s+1}(m − 2s)`
of Proposition 8.1 (`proposition_8_2_8_3_i`); it fails at `m = 3`, `s = 1`, `p = 1`,
`P = (x₀, −x₁, 0)`, `φ(y) = y₀|y|²ψ(|y|²)`, where `T_{−3,1}φ ≠ 0`. -/
theorem proposition_8_2_printed :
    ¬ ∀ (m p s : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ φ : EuclideanPoint m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      rightDiracFunctional (cliffordSphericalU m p P b (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) + 1)) φ =
        ((-1 : ℝ) ^ s * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ)) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) •
            cliffordSphericalW m p P b (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ)) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + 1)).factorial *
              (2 ^ (2 * (p / 2 + 1)) * (p / 2 + 1).factorial / (2 * (p / 2 + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) :=
  not_forall_rightDirac_cliffordSphericalU_printed

/-- **[BDKD05, Proposition 8.3 (i)], p. 18**, as printed: with `(−1)^s(m − 2s)T` for
`(−1)^{s+1}(m − 2s)T` (`proposition_8_2_8_3_i`); it fails at `m = 3`, `s = 1`, `p = 1`, `l = 1`,
`P = (x₀, −x₁, 0)`, `φ(y) = y₀|y|²ψ(|y|²)`, where `T_{−5,1}φ ≠ 0`. -/
theorem proposition_8_3_i_printed :
    ¬ ∀ (m p s : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ φ : EuclideanPoint m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ l : ℕ, 1 ≤ l →
      rightDiracFunctional
          (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        ((-1 : ℝ) ^ s * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + l + 1)).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) :=
  not_forall_rightDirac_cliffordSphericalU_at_even_printed

/-- **[BDKD05, Proposition 8.3 (ii)], p. 18**, as printed: with `(−1)^s(m − 2s)T` for
`(−1)^{s+1}(m − 2s)T` (`proposition_8_3_ii`); it fails at `m = 3`, `s = 1`, `p = 1`, `l = 0`,
`P = (x₀, −x₁, 0)`, `φ(y) = y₀|y|²ψ(|y|²)`, where `T_{−4,1}φ ≠ 0`. -/
theorem proposition_8_3_ii_printed :
    ¬ ∀ (m p s : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ φ : EuclideanPoint m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ l : ℕ,
      rightDiracFunctional (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((-1 : ℝ) ^ s * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l + 1) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ :=
  not_forall_rightDirac_cliffordSphericalU_at_odd_printed

/-- **[BDKD05, Proposition 9.3 (ii)], p. 19**, as printed: with `+a_m(−1)^{K+1}/((2K + 1)! C(K + 1))
P_p^{(s)}(∂^{2K+1}δ)` for `−` (`proposition_9_3_ii`); it fails at `m = 3`, `s = 1`, `p = 1`,
`l = 1`, `P = (x₀, −x₁, 0)`, `φ(y) = (y₀² − y₁²)ψ(|y|²)`, where the scalar part of the δ-term is
a positive multiple of `∫(ω₀² − ω₁²)² dσ`. -/
theorem proposition_9_3_ii_printed :
    ¬ ∀ (m p s : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ φ : EuclideanPoint m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ l : ℕ,
      leftDiracFunctional (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) •
            cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
          ((-1 : ℝ) ^ s * ((m : ℝ) - 2 * s)) •
            cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
          ∑ j, ∑ k, ((sphereMeasure m).real univ *
            coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
            ((2 * (p / 2 + l) + 1).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
            (b k * euclideanCliffordGenerator j) :=
  not_forall_leftDirac_cliffordSphericalW_at_odd_printed

end CliffordAnalysis.BDKD05

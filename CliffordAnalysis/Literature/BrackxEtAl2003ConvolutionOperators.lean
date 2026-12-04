/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.FinitePartResidue
public import CliffordAnalysis.Hardy.DiracEigenHardyModes
public import CliffordAnalysis.Harmonic.MonogenicModule
public import ClassicalAnalysis.DistributionTheory.PrincipalValueInverse
public import CliffordAnalysis.Spherical.SphericalHarmonicPrincipalValue

/-!
# [BDS03]: Spherical means, distributions and convolution operators in Clifford analysis

F. Brackx, R. Delanghe and F. Sommen, "Spherical means, distributions and convolution operators in
Clifford analysis," *Chinese Annals of Mathematics* 24B(2), 2003, 133–146; read in the authors'
preprint (19 pp., numbered 1–19, "received by the editors January 1, 2003"), whose page numbers are
the ones cited here.  Its p. 1 is the printed p. 133; no other correspondence is given.  The
paper is the sequel of [BDS04] (its [2]), whose Part II it recalls in §§2–3.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `R_{0,m}`, `eⱼ² = −1`, the Dirac operator
`∂ = ∑ⱼ eⱼ∂ⱼ` on `ℝ^m`, `x = rω`, `a_m = 2π^{m/2}/Γ(m/2)` the area of `S^{m−1}`
(`(sphereMeasure m).real univ`), scalar test functions `φ`, real smooth with compact support.
`P_p = ∑ₖ Pₖeₖ` is a vector-valued homogeneous polynomial of degree `p`, left and right monogenic
(`IsVectorMonogenicHomogeneous p P`: the coordinates `Pₖ` smooth with `Pₖ(tx) = tᵖPₖ(x)`,
`smoothDirac P = smoothRightDirac P = 0`); `x` and `ω = x/|x|` are read in `R_{0,m}` through `ι`,
`p_e = 2⌊p/2⌋`, `e = p − p_e`, `k = ⌊p/2⌋`, `μ = λ + m − 1`.  As in [BDS04], the spherical means
times `a_m` are written through `sphereIntegralRadialWeight m w φ r = ∫ w(ω)φ(rω) dσ`:
`a_mΣ⁰_p[φ] = ∑ₖ rᵉM_{Pₖ}[φ] eₖ`, `a_mΣ¹_p[φ] = ∑ᵢₖ rᵉM_{xᵢPₖ}[φ] eᵢeₖ`,
`a_mΣ³_p[φ] = ∑ᵢₖ rᵉM_{xᵢPₖ}[φ] eₖeᵢ` and the new mean of §4,
`a_mΣ²_p[φ] = ∑ᵢₖⱼ rᵉM_{xᵢPₖxⱼ}[φ] eᵢeₖeⱼ`, the mean of `rᵉωP_p(ω)ωφ(rω)`; the distributions
`⟨T_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ⁰_p[φ]⟩`, `U_{λ,p}`, `V_{λ,p}` (`sphericalMonogenicT`, `…U`,
`…V`) and `⟨W_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ²_p[φ]⟩` (`sphericalMonogenicW`) apply the finite
part `finitePartPow` of every real exponent (`weightedFinitePart m e ν w φ = ⟨Fp r₊^ν,
rᵉM_w[φ]⟩`), the pseudofunction at the negative integers.  The Dirac operator acts on a
Clifford-valued functional of real test functions by `⟨∂F, φ⟩ = −∑ⱼ eⱼ⟨F, ∂ⱼφ⟩`
(`leftDiracFunctional`) and `⟨F∂, φ⟩ = −∑ⱼ ⟨F, ∂ⱼφ⟩eⱼ` (`rightDiracFunctional`).  The
distributions `T^{(h)}_{λ,p} = −(1/2p)(U_{λ+1,p−1} + V_{λ+1,p−1})` and
`U^{(h)}_{λ,p} = −(1/2p)(W_{λ+1,p−1} − T_{λ+1,p−1})` of §6 are `sphericalHarmonicT m p P λ` and
`sphericalHarmonicU m p P λ`, `P` of degree `p − 1`.  On the real line `⟨Fp x₊^μ, φ⟩` on the strip
`−n − 1 < μ < −n` (or `n = 0`, `μ > −1`) is `finitePart n μ φ`, the monomial pseudofunction
`⟨Fp x₊^{−n}, φ⟩` is `pseudofunction n φ`, and `finitePartPow μ φ` is `⟨Fp x₊^μ, φ⟩` for every
real `μ`.

Where the formal statement departs from the paper:

* `λ` and `μ` are real, the paper's complex (the continuation in a complex `λ` is [BDS04, §9],
  `BDS04.section_9_T`, `BDS04.section_9_UV`); the identities are stated on one test function at
  a time, the distributions as Clifford-valued functionals of real test functions;
* `P_p` is given by its coordinates and assumed left and right monogenic (the paper: "left (and
  hence also right)"); the facts of §2 that the paper states "in `ℝ^m`" are stated at every point
  `x`, so in particular on the unit sphere; the Laplacian of a Clifford-valued function is
  `−∂²`;
* §3 restates [BDS04, §1] for real `μ`, the residues as limits from the strips on either side of
  `μ = −n`, the holomorphy for `φ` seen as complex-valued; Lemma 3.1 with `(1/xᵏ)φ` read as the
  test function `ψ`, `ψ(x) = φ(x)/xᵏ` for `x ≠ 0`, whose existence is part of the statement, its
  first formula for every `μ ∉ {0, 1, …, k − 1}` (which contains the printed
  `μ ∉ {k − 1, k − 2, …}`), its second for the negative integers `n` through the first and for
  `n = 0, …, k − 1` with `⟨x₊ⁿ, ψ⟩ = ∫₀^∞ xⁿψ`;
* the generalized spherical mean `Σ²_p` is defined in §4 for `p ≥ 1`; the library's `Σ²_p` and
  `W_{λ,p}`, and the results of §§4–5, hold for every `p`;
* Proposition 4.1 is stated in coordinates, times `a_m`, for both parities at once, in its second
  form `Δ^{k+l+1}(xP_pxφ)(0)` (the first, `(−1)^{k+l+1}∂^{2k+2l+2}`, is the same by `∂² = −Δ`, and
  the third is the pairing `⟨xP_px Δ^{k+l+1}δ, φ⟩ = Δ^{k+l+1}(xP_pxφ)(0)`), written out in
  coordinates `Δ^K(xᵢPₖxⱼφ)(0)`, `C(l) = 2^{2l}l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`;
* Proposition 4.2 is stated times `a_m`, for `r > 0`, both parities at once, `Σ¹_p[∂φ]` the mean of
  `rᵉωP_p(ω)∂φ(rω)` (`∑ⱼᵢₖ rᵉM_{xᵢPₖ}[∂ⱼφ] eᵢeₖeⱼ`) and `Σ³_p[φ∂]` the mean of
  `rᵉ(φ∂)(rω)P_p(ω)ω` (`eⱼeₖeᵢ`), the vector `∂φ` written on the side where `∂` acts;
* Propositions 5.1–5.3 are stated for both parities at once, `U_{λ,p}∂` and `∂V_{λ,p}` as the two
  conjuncts; Proposition 5.3 (i), (iii) for every `l ≥ 0`, `l = 0` being Proposition 5.2, its
  δ-term written out as `a_m/((2K)! C(K)) ∑ᵢₖⱼ Δ^K(xᵢPₖxⱼφ)(0) eᵢeₖeⱼ`, `K = k + l + 1` (it
  vanishes for odd `p`, as the paper's Proposition 4.1 shows, and is kept as printed);
* Example 1 is stated for every `p`, both of the paper's cases `p = 2k`, `λ = −2k` and
  `p = 2k + 1`, `λ = −2k − 1` at once, for `m ≥ 2`, the "direct calculation" as the identity of
  distributions with the locally integrable functions written out;
* §6: the kernels `k(ω)` are read through every linear functional `ℓ` of `R_{0,m}`, `k ∈ L²` as
  `ℓ ∘ k ∈ L²(S^{m−1})`, `∫k dS = 0` assembled in coordinates; the principal values
  `T_{−m−p,p} = Pv P_p(ω)/r^m`, …, `W_{−m−p,p} = Pv ωP_p(ω)ω/r^m` as limits of
  `∫_{|x|>ε} ℓ(k(ω))φ(x)/|x|^m dV(x)` (the coordinates alone carry logarithmic terms that cancel in
  the sum); the convolution `K ∗ φ` for `φ` smooth with compact support, the paper's
  `φ ∈ S(ℝ^m)`, its limit taken over `|y − x| > ε` (the printed `ℝ^m ∖ B(0, ε)` excises the origin
  instead of the singularity `x = y`); `U_{−m,0} = V_{−m,0} = Pv ω/r^m` for `P_0 = 1`, which is not
  vector valued, is [BDS04]'s `U_{−m}` of Part I (`radialFinitePartCoord`), in coordinates,
  `V_{−m,0} = U_{−m,0}` since `P_0ω = ωP_0`;
* §6: `T^{(h)}_{λ,p} = Fp r^{λ+p}S_p(ω)` and `U^{(h)}_{λ,p} = Fp r^{λ+p}ωS_p(ω)` are stated with
  `P_{p−1} = ∂S_p`, `S_p` homogeneous of degree `p`, as `⟨Fp r₊^{λ+p+m−1}, ∫ S_p(ω)φ(rω) dσ⟩` and
  its vector analogue; `T^{(h)}_{−m−p,p} = Pv S_p(ω)/r^m` for `m ≥ 2` (at `p = 1` the kernels
  `ωP_0`, `P_0ω` need it), and `U^{(h)}_{−m−p,p} = Pv ωS_p(ω)/r^m` and the decomposition of
  `Pv ωS_p(ω)/r^m` for `p ≥ 2`, the kernels `P_{p−1}(ω)` and `ωP_{p−1}(ω)ω` of the list being
  taken for `p − 1 ≥ 1` (at `p = 1`, `ωS_1(ω)` has a nonzero mean and no principal value); the
  identities `−2pωS_p(ω) = ωP_{p−1}(ω)ω − P_{p−1}(ω)` and
  `ωS_p(ω) = ωR_p(ω) + P_{p−1}(ω)/(m + 2p − 2)` are stated for `p + 1`, as
  `−2(p + 1)ωS_{p+1}(ω) = ωP_p(ω)ω − P_p(ω)` and `ωS_{p+1}(ω) = ωR_{p+1}(ω) + P_p(ω)/(m + 2p)`;
* not stated: the setting of §2 (the algebra `R_{0,m}`, its basis `e_A`, the `k`-vectors, the
  identification of `ℝ^m` with the vectors, `x ∧ y` defined as `½(xy − yx)`, conjugation defined
  by `ēⱼ = −eⱼ`, the Dirac operator, monogenicity, the modules of test functions and the
  definition of left and right Clifford distributions), the definitions of `Σ⁰_p`, `Σ¹_p`, `Σ³_p`,
  `Σ²_p`, `T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}`, `W_{λ,p}`, `T^{(h)}_{λ,p}`, `U^{(h)}_{λ,p}` (the library's
  definitions above), and the notation `Fp (1/r) k(ω)` of §6; the formula
  `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²` of §2, which the library takes as the definition of the
  Laplace–Beltrami operator (as in [BDS04]); the decompositions `xP_p = −⟨x, ∂⟩S_{p+1} +
  x ∧ ∂S_{p+1}` and `P_px = −⟨x, ∂⟩S_{p+1} − x ∧ ∂S_{p+1}` of §2, which are the definitions
  `xy = −⟨x, y⟩ + x ∧ y`, `yx = −⟨x, y⟩ − x ∧ y` at `y = ∂S_{p+1}` (their sum is
  `section_2_scalar`); the motivations of §§1, 5 and 6, which comment on the method ("as
  `ω² = −1` no other combinations are possible", "the symmetry in the indices would be broken
  down", "we could also have decomposed … using `T_{−m−p−1,p+1}` and `U_{−m−p,p}`"), and the
  pointer to [9, Theorem VI.3.1] for the convolution operators, from which the paper takes nothing
  beyond their form.

The section *Errata* states, for the paper's errors that the library refutes, the printed form
and its failure, each proved by one declaration (`decisions.md` D25).

The paper also prints `S_{p+1}(x) = R_{p+1}(x) − xP_p(x)/(m + 2k)` on p. 5, with `k` undefined
there, for the `m + 2p` it prints on p. 17 (`section_2_scalar_decomposition`), a misprint with no
false statement behind it, not refuted.

This file is [BDS03]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

namespace CliffordAnalysis.BDS03

/-! ### §1: introduction -/

/-- **[BDS03, §1], p. 2**: up to constants, `U_{−m,0}` reduces to `Pv ω/r^m`:
`⟨U_{−m}, φ⟩ = lim_{ε→0⁺} ∫_{|x|>ε} (ω/r^m)φ(x) dV(x)`, in coordinates (`P_0 = 1`). -/
theorem section_1_principal_value {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y))
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) :=
  tendsto_setIntegral_coord_div_rpow_neg hm hφ hcs j

/-- **[BDS03, §1], p. 2**: `U_{−m+1,0}` reduces to a fundamental solution of `∂`:
`∂U_{−m+1} = −a_mδ`, the scalar part `∑ⱼ⟨U_{1−m}, ∂ⱼφ⟩ⱼ = −a_mφ(0)` (`P_0 = 1`). -/
theorem section_1_fundamental_dirac {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    ∑ j, radialFinitePartCoord m j (1 - m) (coordDeriv j φ) =
      -((sphereMeasure m).real univ * φ 0) :=
  sum_radialFinitePartCoord_coordDeriv_one_sub hφ hcs

/-- **[BDS03, §1], p. 2**: `T_{−m+2,0}` reduces to a fundamental solution of the Laplace operator:
`⟨T_{2−m}, Δφ⟩ = (2 − m)a_mφ(0)` (`P_0 = 1`). -/
theorem section_1_fundamental_laplace {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    radialFinitePart m (2 - m) (hessianTrace φ) = (2 - m) * ((sphereMeasure m).real univ * φ 0) :=
  radialFinitePart_hessianTrace hφ hcs

/-- **[BDS03, §1], p. 2**: for `λ = −p` one obtains the inner and outer spherical monogenics:
`T_{−p,p} = P_p(ω)`, `U_{−p,p} = ωP_p(ω)`, `V_{−p,p} = P_p(ω)ω`, `ω = y/|y|`. -/
theorem section_1_inner_outer {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    sphericalMonogenicT m p P (-p) φ =
        ∑ k, (∫ y, P k ((euclideanNorm y)⁻¹ • y) * φ y) • euclideanCliffordGenerator k ∧
      sphericalMonogenicU m p P (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k) ∧
      sphericalMonogenicV m p P (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) •
        (euclideanCliffordGenerator k * euclideanCliffordGenerator i) :=
  sphericalMonogenic_neg_self_eq_integral hm hP hφ hcs

/-! ### §2: Clifford analysis -/

/-- **[BDS03, §2], p. 4**: for a vector `x`, `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDS03, §2], p. 3**: for vectors, `⟨x, y⟩ = −½(xy + yx)`: `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDS03, §2], p. 4**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDS03, §2], p. 4**: `(∂f)‾ = f̄∂̄ = −f̄∂`, so that `f` is left monogenic iff `f̄` is right
monogenic: `f̄∂ = −(∂f)‾`. -/
theorem section_2_conj_dirac {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) :=
  smoothRightDirac_cliffordConj hf

/-- **[BDS03, §2], p. 4**: the Dirac operator factorizes the Laplace operator, `−∂² = Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDS03, §2], p. 4**: a monogenic function in `Ω` is harmonic in `Ω`. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDS03, §2], p. 4**: `Eₘ(x) = (1/a_m) x̄/|x|^m` is the fundamental solution of the Dirac
operator, `∂Eₘ = δ`. -/
theorem section_2_fundamental_solution {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m :=
  distributionalDirac_cliffordOfFun_fundamentalSolution hm

/-- **[BDS03, §2], p. 4**: in spherical coordinates `∂ = ω∂_r + (1/r)∂_ω = ω(∂_r − (1/r)ω∂_ω)`,
here `∂ = ω(∂_r + Γ/r)` with `Γ = −ω∂_ω`, at `x ≠ 0`. -/
theorem section_2_spherical {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-- **[BDS03, §2], p. 5**: for a vector-valued homogeneous monogenic `P_p`,
`∂(xP_p(x)) = (P_p(x)x)∂ = −(m + 2p)P_p(x)` and `∂(P_p(x)x) = (xP_p(x))∂ = (m − 2)P_p(x)`. -/
theorem section_2_dirac {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (x : EuclideanPoint m) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) x =
        -((m : ℝ) + 2 * p) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      smoothRightDirac (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + 2 * p) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      smoothDirac (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      smoothRightDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) x =
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k :=
  ⟨hP.smoothDirac_position_mul_vector x, hP.smoothRightDirac_mul_position_vector x,
    hP.smoothDirac_mul_position sum_euclideanCliffordGenerator_sandwich x, hP.smoothRightDirac_position_mul_vector sum_euclideanCliffordGenerator_sandwich x⟩

/-- **[BDS03, §2], p. 5**: `ΔP_p = Δ(xP_p) = Δ(P_px) = 0`, with `Δ = −∂²`; so the inner and outer
spherical monogenics `P_p(ω)`, `ωP_p(ω)`, `P_p(ω)ω` are spherical harmonics (p. 6), the restrictions
of the harmonic homogeneous `P_p(x)`, `xP_p(x)`, `P_p(x)x`. -/
theorem section_2_laplace_vector {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (x : EuclideanPoint m) :
    -smoothDirac (smoothDirac (fun y => ∑ k, P k y • euclideanCliffordGenerator k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x = 0 :=
  hP.neg_smoothDirac_smoothDirac_eq_zero sum_euclideanCliffordGenerator_sandwich x

/-- **[BDS03, §2], p. 5**: for `P_p = ∂S_{p+1}`, `S_{p+1}` homogeneous of degree `p + 1`,
`xP_p(x) + P_p(x)x = −2(p + 1)S_{p+1}(x)` is scalar valued (and so
`ωP_p(ω) + P_p(ω)ω = −2(p + 1)S_{p+1}(ω)`, p. 6). -/
theorem section_2_scalar {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • euclideanCliffordGenerator k) +
        (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-2 * ((p : ℝ) + 1) * S x) • (1 : EuclideanCliffordAlgebra m) :=
  IsVectorMonogenicHomogeneous.position_mul_add_mul_position hS hSs hSh x

/-- **[BDS03, §2], p. 5**: `R_{p+1}(x) = −(1/(2p + 2))((m − 2)/(m + 2p) xP_p(x) + P_p(x)x)` is a left
monogenic homogeneous function of degree `p + 1`, `m ≥ 1`. -/
theorem section_2_monogenic_part {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (x : EuclideanPoint m) :
    smoothDirac (fun y => (-(1 / (2 * (p : ℝ) + 2))) •
      ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) +
        (∑ k, P k y • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x = 0 ∧
    ∀ t : ℝ, 0 < t → (-(1 / (2 * (p : ℝ) + 2))) •
      ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) (t • x) *
        ∑ k, P k (t • x) • euclideanCliffordGenerator k) +
        (∑ k, P k (t • x) • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (t • x)) =
      t ^ ((p : ℝ) + 1) • ((-(1 / (2 * (p : ℝ) + 2))) •
      ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        ∑ k, P k x • euclideanCliffordGenerator k) +
        (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x)) :=
  ⟨hP.smoothDirac_monogenicPart hm x, hP.monogenicPart_homogeneous x⟩

/-- **[BDS03, §2], pp. 5–6**: `S_{p+1}(x) = R_{p+1}(x) − xP_p(x)/(m + 2p)` (printed `m + 2k` on
p. 5), for `P_p = ∂S_{p+1}`, `m ≥ 1`; on the unit sphere
`S_{p+1}(ω) = R_{p+1}(ω) − ωP_p(ω)/(m + 2p)` (p. 6, and §6, p. 17). -/
theorem section_2_scalar_decomposition {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    (x : EuclideanPoint m) :
    S x • (1 : EuclideanCliffordAlgebra m) =
      (-(1 / (2 * (p : ℝ) + 2))) •
        ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) +
          (∑ k, P k x • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
        (1 / ((m : ℝ) + 2 * p)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) :=
  IsVectorMonogenicHomogeneous.scalar_eq_monogenicPart_sub hm hS hSs hSh x

/-- **[BDS03, §2], p. 6**: on the unit sphere `∂P_p(ω) = −(p/r)ωP_p(ω)` and
`P_p(ω)∂ = −(p/r)P_p(ω)ω`, `m ≥ 2`: `T_{−p,p} = P_p(ω)`, `U_{−p−1,p} = ωP_p(ω)/r`,
`V_{−p−1,p} = P_p(ω)ω/r`, `∂T_{−p,p} = −pU_{−p−1,p}`, `T_{−p,p}∂ = −pV_{−p−1,p}`. -/
theorem section_2_dirac_sphere {m p : ℕ} (hm : 2 ≤ m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    sphericalMonogenicT m p P (-p) φ =
        ∑ k, (∫ y, P k ((euclideanNorm y)⁻¹ • y) * φ y) • euclideanCliffordGenerator k ∧
      sphericalMonogenicU m p P (-p - 1) φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k) ∧
      sphericalMonogenicV m p P (-p - 1) φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) •
        (euclideanCliffordGenerator k * euclideanCliffordGenerator i) ∧
      leftDiracFunctional (sphericalMonogenicT m p P (-p)) φ =
        (-(p : ℝ)) • sphericalMonogenicU m p P (-p - 1) φ ∧
      rightDiracFunctional (sphericalMonogenicT m p P (-p)) φ =
        (-(p : ℝ)) • sphericalMonogenicV m p P (-p - 1) φ :=
  ⟨cliffordSphericalT_neg_self (by omega) hP hφ hcs, cliffordSphericalU_neg_self_sub_one hm hP
    hφ hcs, cliffordSphericalV_neg_self_sub_one hm hP hφ hcs,
    dirac_cliffordSphericalT_neg_self hm hP hφ hcs⟩

/-- **[BDS03, §2], p. 6**, the formulas for `∂_ω` on the unit sphere, `∂_ωF = ∂F − ωEF`,
`F∂_ω = F∂ − (EF)ω` (`∂ = ω∂_r + ∂_ω/r`, `E = r∂_r`), each function read through its homogeneous
polynomial extension: `∂_ωP_p = −pωP_p`, `P_p∂_ω = −pP_pω`, `ω∂_ωP_p = P_p∂_ωω = pP_p`,
`∂_ω(ωP_p) = (P_pω)∂_ω = −(m + p − 1)P_p`, `∂_ω(P_pω) = (ωP_p)∂_ω = (m − 2)P_p − (p + 1)ωP_pω`, and
`∂_ω²P_p = P_p∂_ω² = p(m + p − 1)P_p`. -/
theorem section_2_omega {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    (sphericalDiracOmega (fun y => ∑ k, P k y • euclideanCliffordGenerator k) x =
        -(p : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) ∧
      sphericalDiracOmegaRight (fun y => ∑ k, P k y • euclideanCliffordGenerator k) x =
        -(p : ℝ) • ((∑ k, P k x • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x)) ∧
    (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        sphericalDiracOmega (fun y => ∑ k, P k y • euclideanCliffordGenerator k) x =
        (p : ℝ) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      sphericalDiracOmegaRight (fun y => ∑ k, P k y • euclideanCliffordGenerator k) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
        (p : ℝ) • ∑ k, P k x • euclideanCliffordGenerator k) ∧
    (sphericalDiracOmega (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) x =
        -((m : ℝ) + p - 1) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      sphericalDiracOmegaRight (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + p - 1) • ∑ k, P k x • euclideanCliffordGenerator k) ∧
    (sphericalDiracOmega (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k -
          ((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
            (∑ k, P k x • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) ∧
      sphericalDiracOmegaRight (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) x =
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k -
          ((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
            (∑ k, P k x • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x)) ∧
    (sphericalDiracOmega (fun y => -(p : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k)) x =
        ((p : ℝ) * ((m : ℝ) + p - 1)) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      sphericalDiracOmegaRight (fun y => -(p : ℝ) • ((∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x =
        ((p : ℝ) * ((m : ℝ) + p - 1)) • ∑ k, P k x • euclideanCliffordGenerator k) :=
  ⟨hP.sphericalDiracOmega_vector x, hP.position_mul_sphericalDiracOmega_vector hx,
    hP.sphericalDiracOmega_position_mul hx, hP.sphericalDiracOmega_mul_position sum_euclideanCliffordGenerator_sandwich x,
    hP.sphericalDiracOmega_sq_vector hx⟩

/-- **[BDS03, §2], p. 6**: `Δ*P_p(ω) = −p(p + m − 2)P_p(ω)`, in coordinates, `Δ*` read through
`Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²`: `Δ* = r²Δ − E² − (m − 2)E`. -/
theorem section_2_laplace_beltrami {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (k : Fin m) {x : EuclideanPoint m}
    (hx : euclideanNorm x = 1) :
    euclideanNorm x ^ 2 * hessianTrace (P k) x - eulerOp (eulerOp (P k)) x -
        ((m : ℝ) - 2) * eulerOp (P k) x = -((p : ℝ) * (p + m - 2)) * P k x :=
  hP.laplaceBeltrami_coord linearIndependent_euclideanCliffordGenerator k hx

/-- **[BDS03, §2], p. 6**: the outer spherical monogenics: `Q^{(l)}_p(x) = ωP_p(ω)/r^{m+p−1} =
xP_p(x)/r^{m+2p}` and `Q^{(r)}_p(x) = P_p(ω)ω/r^{m+p−1} = P_p(x)x/r^{m+2p}` are left, respectively
right, monogenic homogeneous functions of order `−(m + p − 1)` in `ℝ^m ∖ {0}`, with restrictions
`ωP_p(ω)` and `P_p(ω)ω` to the unit sphere. -/
theorem section_2_outer {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          ∑ k, P k y • euclideanCliffordGenerator k)) x = 0 ∧
      smoothRightDirac (fun y => euclideanNorm y ^ (-((m : ℝ) + 2 * p)) •
        ((∑ k, P k y • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x = 0 ∧
      (euclideanNorm x ^ (-((m : ℝ) + 2 * p)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) =
        euclideanNorm x ^ (-((m : ℝ) + p - 1)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
            ∑ k, P k ((euclideanNorm x)⁻¹ • x) • euclideanCliffordGenerator k) ∧
      euclideanNorm x ^ (-((m : ℝ) + 2 * p)) • ((∑ k, P k x • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
        euclideanNorm x ^ (-((m : ℝ) + p - 1)) •
          ((∑ k, P k ((euclideanNorm x)⁻¹ • x) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x))) :=
  ⟨hP.smoothDirac_outer_left hx,
    hP.smoothRightDirac_outer_right (fun k => by rw [one_smul]; exact CliffordAlgebra.reverse_ι _) hx,
    hP.outer_eq_rpow_sphere hx⟩

/-! ### §3: the picture thus far -/

/-- **[BDS03, §3], p. 7**: for `−n − 1 < μ < −n`, or `n = 0` and `μ > −1`, the integral
`∫₀^∞ x^μ(φ(x) − φ(0) − φ′(0)x − ⋯ − φ^{(n−1)}(0)xⁿ⁻¹/(n − 1)!) dx` defining `⟨Fp x₊^μ, φ⟩`
converges. -/
theorem section_3_integrable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    IntegrableOn (fun x => x ^ μ * (φ x - taylorAtZero φ n x)) (Ioi 0) :=
  integrableOn_finitePart hφ hc h1 h2

/-- **[BDS03, §3], p. 7**: for `−n − 1 < μ < −n`,
`⟨Fp x₊^μ, φ⟩ = lim_{ε→0⁺} (∫_ε^∞ x^μ φ(x) dx + φ(0) ε^{μ+1}/(μ + 1) + ⋯ +
φ^{(n−1)}(0)/(n − 1)! ε^{μ+n}/(μ + n))`. -/
theorem section_3 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ φ)) :=
  tendsto_finitePart hφ hc h1 h2

/-- **[BDS03, §3], p. 7**: as a function of `μ`, `x₊^μ` is holomorphic in `Re μ > −1`, and by
analytic continuation `Fp x₊^μ` is holomorphic in `ℂ ∖ {−1, −2, …}`, equal to the finite part on
the real strips; the singular points `−n` are simple poles with residue
`(−1)^{n−1}/(n − 1)! δ^{(n−1)}` (here at `−n − 1`, `(−1)ⁿ/n! δ⁽ⁿ⁾`). -/
theorem section_3_holomorphic {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) :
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

/-- **[BDS03, §3], p. 7**: the singular points `μ = −n`, `n ∈ ℕ`, of `Fp x₊^μ` are simple poles
with residue `(−1)^{n−1}/(n − 1)! δ^{(n−1)}`: `(μ + n)⟨Fp x₊^μ, φ⟩` tends to
`(−1)^{n−1}/(n − 1)! ⟨δ^{(n−1)}, φ⟩` as `μ → −n` from the strip below and from the strip above. -/
theorem section_3_residue {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ => (μ + n) * finitePart n μ φ) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) ∧
      Tendsto (fun μ => (μ + n) * finitePart (n - 1) μ φ) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) :=
  tendsto_mul_finitePart_delta hφ hc hn

/-- **[BDS03, §3], p. 7**: the derivative `(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`, `μ ≠ 0, −1, −2, …`:
`−⟨Fp x₊^μ, φ′⟩ = μ⟨Fp x₊^{μ−1}, φ⟩` for `−N < μ < −N + 1`, or `N = 0` and `μ > 0`. -/
theorem section_3_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {N : ℕ} {μ : ℝ} (h1 : -(N : ℝ) < μ)
    (h2 : N = 0 ∨ μ < -(N : ℝ) + 1) :
    -finitePart (N - 1) μ (deriv φ) = μ * finitePart N (μ - 1) φ :=
  finitePart_deriv hφ hc h1 h2

/-- **[BDS03, §3], p. 7**: the multiplication rule `x Fp x₊^μ = Fp x₊^{μ+1}`,
`μ ≠ −1, −2, …`: `⟨Fp x₊^μ, xφ⟩ = ⟨Fp x₊^{μ+1}, φ⟩`, the strip index `n` of `μ` becoming `n − 1`
for `μ + 1`. -/
theorem section_3_multiplication {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (n : ℕ) (μ : ℝ) : finitePart n μ (fun x => x * φ x) = finitePart (n - 1) (μ + 1) φ :=
  finitePart_mul_id hφ n μ

/-- **[BDS03, §3], p. 8**: the monomial pseudofunctions `Fp x₊^{−n}`, `n ∈ ℕ`:
`⟨Fp x₊^{−n}, φ⟩ = lim_{ε→0⁺} (∫_ε^∞ x^{−n}φ(x) dx + φ(0) ε^{−n+1}/(−n + 1) + ⋯ +
φ^{(n−2)}(0)/(n − 2)! ε^{−1}/(−1) + φ^{(n−1)}(0)/(n − 1)! ln ε)`. -/
theorem section_3_pseudofunction {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * φ x) + ∑ j ∈ Finset.range (n - 1),
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ ((j : ℝ) - n + 1) / ((j : ℝ) - n + 1)) +
        iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ) * Real.log ε)
      (𝓝[>] 0) (𝓝 (pseudofunction n φ)) :=
  tendsto_pseudofunction hφ hc hn

/-- **[BDS03, §3], p. 8**: the derivatives of the pseudofunctions,
`(d/dx) Fp x₊^{−n} = (−n) Fp x₊^{−n−1} + (−1)ⁿ (1/n!) δ⁽ⁿ⁾`, `⟨δ⁽ⁿ⁾, φ⟩ = (−1)ⁿφ⁽ⁿ⁾(0)`. -/
theorem section_3_pseudofunction_derivative {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ) (n : ℕ) :
    -pseudofunction n (deriv φ) = -(n : ℝ) * pseudofunction (n + 1) φ +
      (-1) ^ n / (n.factorial : ℝ) * ((-1) ^ n * iteratedDeriv n φ 0) :=
  pseudofunction_deriv_delta hφ hc n

/-- **[BDS03, §3], p. 8**: the multiplication rule `x Fp x₊^{−1} = Y(x)`, the Heaviside
distribution: `⟨Fp x₊^{−1}, xφ⟩ = ∫₀^∞ φ`. -/
theorem section_3_pseudofunction_mul_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    pseudofunction 1 (fun x => x * φ x) = ∫ x in Ioi 0, φ x :=
  pseudofunction_one_mul_id hφ hc

/-- **[BDS03, §3], p. 8**: the multiplication rule `x Fp x₊^{−n} = Fp x₊^{−n+1}`,
`n = 2, 3, 4, …`, here for `n + 1`: `⟨Fp x₊^{−n−1}, xφ⟩ = ⟨Fp x₊^{−n}, φ⟩`. -/
theorem section_3_pseudofunction_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (n : ℕ) : pseudofunction (n + 1) (fun x => x * φ x) = pseudofunction n φ :=
  pseudofunction_mul_id hφ n

/-- **[BDS03, Lemma 3.1], p. 8**: if `φ(0) = φ′(0) = ⋯ = φ^{(k−1)}(0) = 0`, then
`⟨x₊^μ, (1/xᵏ)φ⟩ = ⟨x₊^{μ−k}, φ⟩` for `μ ∉ {k − 1, k − 2, …}` (here for every `μ ∉ {0, …, k − 1}`,
`Fp x₊^μ` the pseudofunction at the negative integers, which gives the printed
`⟨Fp x₊ⁿ, (1/xᵏ)φ⟩ = ⟨Fp x₊^{n−k}, φ⟩` for `n < 0`), and `⟨x₊ⁿ, (1/xᵏ)φ⟩ = ⟨Fp x₊^{n−k}, φ⟩` for
`n = k − 1, …, 0`; `(1/xᵏ)φ` is a test function. -/
theorem lemma_3_1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {k : ℕ} (h0 : ∀ j < k, iteratedDeriv j φ 0 = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      (∀ x, x ≠ 0 → ψ x = φ x / x ^ k) ∧
      (∀ μ : ℝ, (∀ i : ℕ, i < k → μ ≠ i) → finitePartPow μ ψ = finitePartPow (μ - k) φ) ∧
      ∀ n : ℕ, n < k → ∫ x in Ioi 0, x ^ n * ψ x = finitePartPow ((n : ℝ) - k) φ :=
  exists_finitePartPow_div_pow hφ hc h0

/-- **[BDS03, Proposition 3.2 (i), (ii)], p. 9** (and §1, p. 2): for
`λ + m − 1 + p_e ≠ 0, −1, −2, …`, `∂T_{λ,p} = λU_{λ−1,p}` and `T_{λ,p}∂ = λV_{λ−1,p}`. -/
theorem proposition_3_2_i_ii {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (sphericalMonogenicT m p P s) φ =
        s • sphericalMonogenicU m p P (s - 1) φ ∧
      rightDiracFunctional (sphericalMonogenicT m p P s) φ =
        s • sphericalMonogenicV m p P (s - 1) φ :=
  (dirac_cliffordSpherical_of_ne hm hP hφ hcs hs).1

/-- **[BDS03, Proposition 3.2 (iii)], p. 9** (and §1, p. 2), corrected: for
`λ + m − 1 + p_e ≠ 0, −1, −2, …`, `∂U_{λ,p} = V_{λ,p}∂ = −(λ + m − 1 + 2p)T_{λ−1,p}`, i.e.
`−(λ + m − 1 + 4k)T_{λ−1,2k}` and `−(λ + m + 1 + 4k)T_{λ−1,2k+1}` ([BDS04, Proposition 11.1]); printed
`2p_e` (`proposition_3_2_iii_printed`). -/
theorem proposition_3_2_iii {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (sphericalMonogenicU m p P s) φ =
        (-(s + m - 1 + 2 * p)) • sphericalMonogenicT m p P (s - 1) φ ∧
      rightDiracFunctional (sphericalMonogenicV m p P s) φ =
        (-(s + m - 1 + 2 * p)) • sphericalMonogenicT m p P (s - 1) φ :=
  (dirac_cliffordSpherical_of_ne hm hP hφ hcs hs).2

/-! ### §4: the generalized spherical mean `Σ²_p` -/

/-- **[BDS03, §4], p. 10**: `Σ²_p[φ]` is vector valued: by `ωP_p(ω)ω = P_p(ω) − 2⟨ω, P_p(ω)⟩ω`,
`a_mΣ²_p[φ](r) = ∑ⱼ (rᵉM_{Pⱼ}[φ](r) − 2rᵉM_{xⱼ⟨x, P⟩}[φ](r)) eⱼ`. -/
theorem section_4 {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ} (hφ : Continuous φ)
    (r : ℝ) :
    ∑ i, ∑ k, ∑ j, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) =
      ∑ j, (r ^ (p % 2) * sphereIntegralRadialWeight m (P j) φ r -
        2 * (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * ∑ k, x k * P k x) φ r)) •
          euclideanCliffordGenerator j :=
  sandwichMean_eq_sum_smul_generator hP hφ r

/-- **[BDS03, Proposition 4.1], p. 10**: `Σ²_p[φ]` is an even function of `r`, its odd order
derivatives vanish at `r = 0`, and `{∂_r^{2l}Σ²_p[φ]}_{r=0} = (2l)!/((2k + 2l + 2)! C(k + l + 1))
Δ^{k+l+1}(xP_p(x)xφ(x))|_{x=0}`, `k = ⌊p/2⌋`, `C(l) = 2^{2l}l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`; in
coordinates `rᵉM_{xᵢPₖxⱼ}[φ]` and times `a_m`. -/
theorem proposition_4_1 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (i k j : Fin m) :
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

/-- **[BDS03, Proposition 4.2], p. 11**: `rΣ¹_p[∂φ] = rΣ³_p[φ∂] =
(r∂_r + (m + p_e))Σ²_p[φ] − (m − 2)Σ⁰_p[φ]`, times `a_m`, for `r > 0`. -/
theorem proposition_4_2 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) =
      r • ∑ i, ∑ k, ∑ j, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) • ∑ i, ∑ k, ∑ j, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) -
        ((m : ℝ) - 2) • ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) •
          euclideanCliffordGenerator k ∧
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator j * euclideanCliffordGenerator k * euclideanCliffordGenerator i) =
      r • ∑ i, ∑ k, ∑ j, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) • ∑ i, ∑ k, ∑ j, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) -
        ((m : ℝ) - 2) • ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) •
          euclideanCliffordGenerator k :=
  ⟨mul_sandwichMean_rightDirac hm hP sum_euclideanCliffordGenerator_sandwich hφ hr, mul_sandwichMean_leftDirac hm hP sum_euclideanCliffordGenerator_sandwich hφ hr⟩

/-! ### §5: the distributions `W_{λ,p}` -/

/-- **[BDS03, §5], p. 12**: the distributions `W_{λ,p}` are vector valued:
`⟨W_{λ,p}, φ⟩ = ∑ⱼ (⟨Fp r₊^{μ+p_e}, rᵉM_{Pⱼ}[φ]⟩ − 2⟨Fp r₊^{μ+p_e}, rᵉM_{xⱼ⟨x, P⟩}[φ]⟩) eⱼ`. -/
theorem section_5 {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    sphericalMonogenicW m p P s φ = ∑ j,
      (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P j) φ -
        2 * weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun x => x j * ∑ k, x k * P k x) φ) • euclideanCliffordGenerator j :=
  sphericalMonogenicW_eq_sum_smul_generator hP hφ hcs s

/-- **[BDS03, Proposition 5.1], p. 12**: for `λ + m − 1 + p_e ≠ 0, −1, −2, …`,
`U_{λ,p}∂ = ∂V_{λ,p} = (λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}`. -/
theorem proposition_5_1 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    rightDiracFunctional (sphericalMonogenicU m p P s) φ =
        (s - 1) • sphericalMonogenicW m p P (s - 1) φ +
          ((m : ℝ) - 2) • sphericalMonogenicT m p P (s - 1) φ ∧
      leftDiracFunctional (sphericalMonogenicV m p P s) φ =
        (s - 1) • sphericalMonogenicW m p P (s - 1) φ +
          ((m : ℝ) - 2) • sphericalMonogenicT m p P (s - 1) φ :=
  dirac_cliffordSphericalUV_W_of_ne hm hP sum_euclideanCliffordGenerator_sandwich hφ hcs fun n _ _ => hs n

/-- **[BDS03, Example 1], p. 13**, `m ≥ 2`, at `λ = −p` (the paper's `p = 2k`, `λ = −2k` and
`p = 2k + 1`, `λ = −2k − 1`): `U_{−p,p} = ωP_p(ω)`, `T_{−p−1,p} = P_p(ω)/r`,
`W_{−p−1,p} = ωP_p(ω)ω/r`, and `U_{−p,p}∂ = (m − 2)P_p(ω)/r − (p + 1)ωP_p(ω)ω/r =
(λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}`, also for `∂V_{−p,p}`. -/
theorem example_1 {m p : ℕ} (hm : 2 ≤ m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    sphericalMonogenicU m p P (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k) ∧
      sphericalMonogenicT m p P (-p - 1) φ = ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (P k ((euclideanNorm y)⁻¹ • y) * φ y)) • euclideanCliffordGenerator k ∧
      sphericalMonogenicW m p P (-p - 1) φ = ∑ i, ∑ k, ∑ j, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) *
          ((euclideanNorm y)⁻¹ • y) j * φ y)) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k * euclideanCliffordGenerator j) ∧
      rightDiracFunctional (sphericalMonogenicU m p P (-p)) φ =
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (-p - 1) φ -
          ((p : ℝ) + 1) • sphericalMonogenicW m p P (-p - 1) φ ∧
      leftDiracFunctional (sphericalMonogenicV m p P (-p)) φ =
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (-p - 1) φ -
          ((p : ℝ) + 1) • sphericalMonogenicW m p P (-p - 1) φ :=
  rightDirac_sphericalMonogenicU_neg_self hm hP hφ hcs

/-- **[BDS03, Proposition 5.2], p. 14**: for `λ + m − 1 + p_e = 0`,
`U_{−m−p_e+1,p}∂ = ∂V_{−m−p_e+1,p} = (m − 2)T_{−m−p_e,p} − (m + p_e)W_{−m−p_e,p} +
a_m/((2k + 2)! C(k + 1)) xP_p(x)x Δ^{k+1}δ(x)`, `k = ⌊p/2⌋`, the last term applied to `φ` written
out as `∑ᵢₖⱼ Δ^{k+1}(xᵢPₖxⱼφ)(0) eᵢeₖeⱼ`. -/
theorem proposition_5_2 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    rightDiracFunctional
        (sphericalMonogenicU m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) + 1)) φ =
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ)) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) •
            sphericalMonogenicW m p P (-m - ((2 * (p / 2) : ℕ) : ℝ)) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + 1)).factorial *
              (2 ^ (2 * (p / 2 + 1)) * (p / 2 + 1).factorial /
                (2 * (p / 2 + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * euclideanCliffordGenerator k *
              euclideanCliffordGenerator j) ∧
      leftDiracFunctional
        (sphericalMonogenicV m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) + 1)) φ =
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ)) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) •
            sphericalMonogenicW m p P (-m - ((2 * (p / 2) : ℕ) : ℝ)) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + 1)).factorial *
              (2 ^ (2 * (p / 2 + 1)) * (p / 2 + 1).factorial /
                (2 * (p / 2 + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * euclideanCliffordGenerator k *
              euclideanCliffordGenerator j) :=
  by simpa using dirac_cliffordSphericalUV_W_at_even hm hP sum_euclideanCliffordGenerator_sandwich hφ hcs 0

/-- **[BDS03, Proposition 5.3 (i), (iii)], p. 15**: for `λ + m − 1 + p_e = −2l` (`s = 2l`),
`U_{−m−p_e−2l+1,p}∂ = ∂V_{−m−p_e−2l+1,p} = (m − 2)T_{−m−p_e−2l,p} − (m + p_e + 2l)W_{−m−p_e−2l,p} +
a_m/((2k + 2l + 2)! C(k + l + 1)) xP_p(x)x Δ^{k+l+1}δ(x)`, `k = ⌊p/2⌋`, stated for every `l ≥ 0`
(`l = 0` is Proposition 5.2), the last term applied to `φ` written out. -/
theorem proposition_5_3_i_iii {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    rightDiracFunctional
        (sphericalMonogenicU m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l) •
            sphericalMonogenicW m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + l + 1)).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * euclideanCliffordGenerator k *
              euclideanCliffordGenerator j) ∧
      leftDiracFunctional
        (sphericalMonogenicV m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l) •
            sphericalMonogenicW m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + l + 1)).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * euclideanCliffordGenerator k *
              euclideanCliffordGenerator j) :=
  dirac_cliffordSphericalUV_W_at_even hm hP sum_euclideanCliffordGenerator_sandwich hφ hcs l

/-- **[BDS03, Proposition 5.3 (ii), (iv)], p. 15**: for `λ + m − 1 + p_e = −2l − 1`,
`U_{−m−p_e−2l,p}∂ = ∂V_{−m−p_e−2l,p} = (m − 2)T_{−m−p_e−2l−1,p} −
(m + p_e + 2l + 1)W_{−m−p_e−2l−1,p}`. -/
theorem proposition_5_3_ii_iv {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    rightDiracFunctional (sphericalMonogenicU m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((m : ℝ) - 2) •
            sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l + 1) •
            sphericalMonogenicW m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ ∧
      leftDiracFunctional (sphericalMonogenicV m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((m : ℝ) - 2) •
            sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l + 1) •
            sphericalMonogenicW m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ :=
  dirac_cliffordSphericalUV_W_at_odd hm hP sum_euclideanCliffordGenerator_sandwich hφ hcs l

/-! ### §6: convolution operators -/

/-- **[BDS03, §6], p. 16**: the kernels `k(ω)`, `P_p(ω)`, `ωP_p(ω)`, `P_p(ω)ω`, `ωP_p(ω)ω`, are in
`L²(S^{m−1})`, read through every linear functional `ℓ` of `R_{0,m}`. -/
theorem section_6_kernels {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    MemLp (fun u : unitSphere m => ℓ (∑ k, P k (euclideanSpaceEquiv m u) •
        euclideanCliffordGenerator k)) 2 (sphereMeasure m) ∧
      MemLp (fun u : unitSphere m => ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m)
        (euclideanSpaceEquiv m u) * ∑ k, P k (euclideanSpaceEquiv m u) •
          euclideanCliffordGenerator k)) 2 (sphereMeasure m) ∧
      MemLp (fun u : unitSphere m => ℓ ((∑ k, P k (euclideanSpaceEquiv m u) •
        euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m u))) 2
        (sphereMeasure m) ∧
      MemLp (fun u : unitSphere m => ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m)
        (euclideanSpaceEquiv m u) * (∑ k, P k (euclideanSpaceEquiv m u) •
          euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m u))) 2
        (sphereMeasure m) :=
  memLp_two_sphericalMonogenicKernels hP ℓ

/-- **[BDS03, §6], p. 16**: `∫_{S^{m−1}} k(ω) dS(ω) = 0` for `k = P_p(ω)` (`p ≥ 1`),
`ωP_p(ω)`, `P_p(ω)ω` (`p ≥ 0`, here `p + m ≥ 2`) and `ωP_p(ω)ω` (`p ≥ 1`), assembled. -/
theorem section_6_kernels_mean {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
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

/-- **[BDS03, §6], p. 16**: `T_{−m−p,p} = Fp (1/r)P_p(ω) = Pv P_p(ω)/r^m`, `p ≥ 1`, read through
every linear functional `ℓ`: `ℓ⟨T_{−m−p,p}, φ⟩ = lim_{ε→0⁺} ∫_{|x|>ε} ℓ(P_p(ω)) φ(x)/|x|^m dV(x)`. -/
theorem section_6_T {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicT_principalValue hp hm hφ hcs ℓ

/-- **[BDS03, §6], p. 16**: `U_{−m−p,p} = Fp (1/r)ωP_p(ω) = Pv ωP_p(ω)/r^m`, read through every
linear functional. -/
theorem section_6_U {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
            ∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicU m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicU_principalValue hm hpm hφ hcs ℓ

/-- **[BDS03, §6], p. 16**: `V_{−m−p,p} = Fp (1/r)P_p(ω)ω = Pv P_p(ω)ω/r^m`, read through every
linear functional. -/
theorem section_6_V {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicV m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicV_principalValue hm hpm hφ hcs ℓ

/-- **[BDS03, §6], p. 16**: `W_{−m−p,p} = Fp (1/r)ωP_p(ω)ω = Pv ωP_p(ω)ω/r^m`, `p ≥ 1`, read
through every linear functional. -/
theorem section_6_W {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
            (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - p) φ))) :=
  tendsto_dual_sphericalMonogenicW_principalValue hp hm hP hφ hcs ℓ

/-- **[BDS03, §6], pp. 16–17**: the principal value distributions lead to the convolution
operators `K ∗ φ = lim_{ε→0⁺} ∫_{|y−x|>ε} K(y − x) φ(x) dV(x)`, `K(x) = k(ω)/r^m`: the limit exists
and is the distribution applied to `φ(y − ·)`, for the four kernels, read through every linear
functional `ℓ`. -/
theorem section_6_convolution {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanPoint m) :
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • euclideanCliffordGenerator k) *
            φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - p) fun z => φ (y - z)))) ∧
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m)
              ((euclideanNorm (y - x))⁻¹ • (y - x)) *
            ∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • euclideanCliffordGenerator k) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicU m p P (-(m : ℝ) - p) fun z => φ (y - z)))) ∧
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m)
              ((euclideanNorm (y - x))⁻¹ • (y - x))) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicV m p P (-(m : ℝ) - p) fun z => φ (y - z)))) ∧
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        euclideanNorm (y - x) ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m)
              ((euclideanNorm (y - x))⁻¹ • (y - x)) *
            (∑ k, P k ((euclideanNorm (y - x))⁻¹ • (y - x)) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m)
              ((euclideanNorm (y - x))⁻¹ • (y - x))) * φ x))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - p) fun z => φ (y - z)))) :=
  tendsto_convolution_sphericalMonogenic hp hm hP hφ hcs ℓ y

/-- **[BDS03, §6], p. 17**: for `p = 0` and `P_0 = 1`, `U_{−m,0} = V_{−m,0} = Pv ω/r^m`, the
higher-dimensional principal value distribution of [3]: [BDS04]'s `U_{−m}`, in coordinates,
`⟨U_{−m}, φ⟩ = lim_{ε→0⁺} ∫_{|x|>ε} (ω/r^m)φ(x) dV(x)`. -/
theorem section_6_delanghe {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y))
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) :=
  tendsto_setIntegral_coord_div_rpow_neg hm hφ hcs j

/-- **[BDS03, §6], p. 17**, recalled from [BDS04, Example 9.1]:
`U_{−m−p,p} + V_{−m−p,p} = Pv ωP_p(ω)/r^m + Pv P_p(ω)ω/r^m = −2(p + 1) Pv S_{p+1}(ω)/r^m` for
`P_p = ∂S_{p+1}`: `⟨U_{−m−p,p}, φ⟩ + ⟨V_{−m−p,p}, φ⟩ = −2(p + 1)c` with
`c = lim_{ε→0⁺} ∫_{|x|>ε} S_{p+1}(ω)φ(x)/|x|^m dV(x)`. -/
theorem section_6_decomposition {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hcs : HasCompactSupport φ) :
    ∃ c : ℝ, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 c) ∧
      sphericalMonogenicU m p P (-(m : ℝ) - p) φ + sphericalMonogenicV m p P (-(m : ℝ) - p) φ =
        (-2 * ((p : ℝ) + 1) * c) • (1 : EuclideanCliffordAlgebra m) :=
  hP.exists_tendsto_scalar_principalValue_U_add_V hm hpm hS hSs hSh hφ hcs

/-- **[BDS03, §6], p. 17**: `T^{(h)}_{λ,p} = −(1/2p)(U_{λ+1,p−1} + V_{λ+1,p−1}) = Fp r^{λ+p}S_p(ω)`,
for `P_{p−1} = ∂S_p`, `S_p` homogeneous of degree `p ≥ 1`: the scalar
`⟨Fp r₊^{λ+p+m−1}, ∫ S_p(ω)φ(rω) dσ⟩`. -/
theorem section_6_T_harmonic {m p : ℕ} (hp : 1 ≤ p) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous (p - 1) P) {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    sphericalHarmonicT m p P s φ =
      weightedFinitePart m 0 (s + p + m - 1) S φ • (1 : EuclideanCliffordAlgebra m) :=
  sphericalHarmonicT_eq hp hP hS hSs hSh hφ hcs s

/-- **[BDS03, §6], p. 17**: `⟨T^{(h)}_{λ,2k}, φ⟩ = −(a_m/4k)⟨Fp r₊^{λ+m+2k−2},
Σ¹_{2k−1}[φ] + Σ³_{2k−1}[φ]⟩`, `k ≥ 1`. -/
theorem section_6_T_harmonic_even {m k : ℕ} (hk : 1 ≤ k) {P : Fin m → EuclideanPoint m → ℝ}
    {φ : EuclideanPoint m → ℝ} (s : ℝ) :
    sphericalHarmonicT m (2 * k) P s φ = (-(1 / (4 * (k : ℝ)))) •
      ∑ i, ∑ l, weightedFinitePart m 1 (s + m + 2 * k - 2) (fun x => x i * P l x) φ •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator l +
          euclideanCliffordGenerator l * euclideanCliffordGenerator i) :=
  sphericalHarmonicT_two_mul hk s

/-- **[BDS03, §6], p. 17**: `⟨T^{(h)}_{λ,2k+1}, φ⟩ = −(a_m/(2(2k + 1)))⟨Fp r₊^{λ+m+2k},
Σ¹_{2k}[φ] + Σ³_{2k}[φ]⟩`. -/
theorem section_6_T_harmonic_odd {m : ℕ} (k : ℕ) {P : Fin m → EuclideanPoint m → ℝ}
    {φ : EuclideanPoint m → ℝ} (s : ℝ) :
    sphericalHarmonicT m (2 * k + 1) P s φ = (-(1 / (2 * (2 * (k : ℝ) + 1)))) •
      ∑ i, ∑ l, weightedFinitePart m 0 (s + m + 2 * k) (fun x => x i * P l x) φ •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator l +
          euclideanCliffordGenerator l * euclideanCliffordGenerator i) :=
  sphericalHarmonicT_two_mul_add_one k s

/-- **[BDS03, §6], p. 17**: the scalar principal value distribution is among them,
`T^{(h)}_{−m−p,p} = Pv S_p(ω)/r^m`, `m ≥ 2`: `⟨T^{(h)}_{−m−p,p}, φ⟩ = c` with
`c = lim_{ε→0⁺} ∫_{|x|>ε} S_p(ω)φ(x)/|x|^m dV(x)`. -/
theorem section_6_T_harmonic_principal_value {m p : ℕ} (hm : 2 ≤ m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous (p - 1) P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hcs : HasCompactSupport φ) :
    ∃ c : ℝ, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 c) ∧
      sphericalHarmonicT m p P (-(m : ℝ) - p) φ = c • (1 : EuclideanCliffordAlgebra m) :=
  tendsto_sphericalHarmonicT_principalValue hm hp hP hS hSs hSh hφ hcs

/-- **[BDS03, §6], p. 17**: `−2pωS_p(ω) = ωP_{p−1}(ω)ω − P_{p−1}(ω)`, here for `p + 1`:
`ωP_p(ω)ω − P_p(ω) = −2(p + 1)S_{p+1}(ω)ω` on the unit sphere, `P_p = ∂S_{p+1}`. -/
theorem section_6_sandwich {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x - ∑ k, P k x • euclideanCliffordGenerator k =
      (-2 * ((p : ℝ) + 1) * S x) • CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  IsVectorMonogenicHomogeneous.sandwich_sub_eq_smul hS hSs hSh hx

/-- **[BDS03, §6], p. 18**: `Pv ωS_p(ω)/r^m = −(1/2p)(Pv ωP_{p−1}(ω)ω/r^m − Pv P_{p−1}(ω)/r^m) =
−(1/2p)(W_{−m−p+1,p−1} − T_{−m−p+1,p−1})`, `p ≥ 2`: each coordinate of the right side is
`lim_{ε→0⁺} ∫_{|x|>ε} ωⱼS_p(ω) φ(x)/|x|^m dV(x)`. -/
theorem section_6_U_decomposition {m p : ℕ} (hm : 0 < m) (hp : 2 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous (p - 1) P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hcs : HasCompactSupport φ) :
    ∃ c : Fin m → ℝ, (∀ j, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (((euclideanNorm y)⁻¹ • y) j * S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 (c j))) ∧
      (-(1 / (2 * (p : ℝ)))) • (sphericalMonogenicW m (p - 1) P (-(m : ℝ) - p + 1) φ -
        sphericalMonogenicT m (p - 1) P (-(m : ℝ) - p + 1) φ) =
        ∑ j, c j • euclideanCliffordGenerator j :=
  tendsto_sphericalHarmonicU_principalValue hm hp hP hS hSs hSh hφ hcs

/-- **[BDS03, §6], p. 18**: `ωS_p(ω) = ωR_p(ω) + P_{p−1}(ω)/(m + 2p − 2)`, here for `p + 1`:
`S_{p+1}(ω)ω = ωR_{p+1}(ω) + P_p(ω)/(m + 2p)` on the unit sphere, `m ≥ 1`. -/
theorem section_6_omega_scalar {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    S x • CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x * ((-(1 / (2 * (p : ℝ) + 2))) •
        ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) +
          (∑ k, P k x • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x)) +
        (1 / ((m : ℝ) + 2 * p)) • ∑ k, P k x • euclideanCliffordGenerator k :=
  IsVectorMonogenicHomogeneous.scalar_smul_eq_mul_monogenicPart_add hm hS hSs hSh hx

/-- **[BDS03, §6], p. 18**: `U^{(h)}_{λ,p} = −(1/2p)(W_{λ+1,p−1} − T_{λ+1,p−1}) = Fp r^{λ+p}ωS_p(ω)`,
for `P_{p−1} = ∂S_p`: `∑ⱼ ⟨Fp r₊^{λ+p+m−1}, ∫ ωⱼS_p(ω)φ(rω) dσ⟩ eⱼ`. -/
theorem section_6_U_harmonic {m p : ℕ} (hp : 1 ≤ p) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous (p - 1) P) {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    sphericalHarmonicU m p P s φ =
      ∑ j, weightedFinitePart m 0 (s + p + m - 1) (fun x => x j * S x) φ •
        euclideanCliffordGenerator j :=
  sphericalHarmonicU_eq hp hP hS hSs hSh hφ hcs s

/-- **[BDS03, §6], p. 18**: `⟨U^{(h)}_{λ,2k}, φ⟩ = −(a_m/4k)⟨Fp r₊^{λ+m+2k−2},
Σ²_{2k−1}[φ] − Σ⁰_{2k−1}[φ]⟩`, `k ≥ 1`. -/
theorem section_6_U_harmonic_even {m k : ℕ} (hk : 1 ≤ k) {P : Fin m → EuclideanPoint m → ℝ}
    {φ : EuclideanPoint m → ℝ} (s : ℝ) :
    sphericalHarmonicU m (2 * k) P s φ = (-(1 / (4 * (k : ℝ)))) •
      (∑ i, ∑ l, ∑ j, weightedFinitePart m 1 (s + m + 2 * k - 2) (fun x => x i * P l x * x j) φ •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator l *
            euclideanCliffordGenerator j) -
        ∑ l, weightedFinitePart m 1 (s + m + 2 * k - 2) (P l) φ • euclideanCliffordGenerator l) :=
  sphericalHarmonicU_two_mul hk s

/-- **[BDS03, §6], p. 18**, corrected: `⟨U^{(h)}_{λ,2k+1}, φ⟩ = −(a_m/(2(2k + 1)))⟨Fp r₊^{λ+m+2k},
Σ²_{2k}[φ] − Σ⁰_{2k}[φ]⟩`; printed with `+` (`section_6_U_harmonic_odd_printed`). -/
theorem section_6_U_harmonic_odd {m : ℕ} (k : ℕ) {P : Fin m → EuclideanPoint m → ℝ}
    {φ : EuclideanPoint m → ℝ} (s : ℝ) :
    sphericalHarmonicU m (2 * k + 1) P s φ = (-(1 / (2 * (2 * (k : ℝ) + 1)))) •
      (∑ i, ∑ l, ∑ j, weightedFinitePart m 0 (s + m + 2 * k) (fun x => x i * P l x * x j) φ •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator l *
            euclideanCliffordGenerator j) -
        ∑ l, weightedFinitePart m 0 (s + m + 2 * k) (P l) φ • euclideanCliffordGenerator l) :=
  sphericalHarmonicU_two_mul_add_one k s

/-- **[BDS03, §6], p. 18**: the vector-valued principal value distribution is among them,
`U^{(h)}_{−m−p,p} = Pv ωS_p(ω)/r^m`, `p ≥ 2`: each coordinate of `⟨U^{(h)}_{−m−p,p}, φ⟩` is
`lim_{ε→0⁺} ∫_{|x|>ε} ωⱼS_p(ω) φ(x)/|x|^m dV(x)`. -/
theorem section_6_U_harmonic_principal_value {m p : ℕ} (hm : 0 < m) (hp : 2 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous (p - 1) P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ p * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hcs : HasCompactSupport φ) :
    ∃ c : Fin m → ℝ, (∀ j, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (((euclideanNorm y)⁻¹ • y) j * S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 (c j))) ∧
      sphericalHarmonicU m p P (-(m : ℝ) - p) φ = ∑ j, c j • euclideanCliffordGenerator j :=
  tendsto_sphericalHarmonicU_principalValue hm hp hP hS hSs hSh hφ hcs

/-! ### Errata: the printed forms that fail -/

/-- **[BDS03, Proposition 3.2 (iii)], p. 9** (and §1, p. 2), as printed:
`∂U_{λ,p} = V_{λ,p}∂ = −(λ + m − 1 + 2p_e)T_{λ−1,p}`, for the `2p` of [BDS04, Proposition 11.1]
(`proposition_3_2_iii`); it fails for odd `p`: at `m = 2`, `p = 1`, `P_1 = (x₁, x₀)`, `λ = 1`, where
the sides are `−4T_{0,1}` and `−2T_{0,1}`, and `T_{0,1} ≠ 0`. -/
theorem proposition_3_2_iii_printed :
    IsVectorMonogenicHomogeneous 1 gradientProductPlane ∧
      ∃ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
        leftDiracFunctional (sphericalMonogenicU 2 1 gradientProductPlane 1) φ ≠
          (-((1 : ℝ) + ((2 : ℕ) : ℝ) - 1 + 2 * ((2 * (1 / 2) : ℕ) : ℝ))) •
            sphericalMonogenicT 2 1 gradientProductPlane (1 - 1) φ :=
  ⟨isVectorMonogenicHomogeneous_gradientProductPlane,
    exists_leftDirac_sphericalMonogenicU_ne_printed⟩

/-- **[BDS03, §6], p. 18**, as printed: `⟨U^{(h)}_{λ,2k+1}, φ⟩ =
−(a_m/(2(2k + 1)))⟨Fp r₊^{λ+m+2k}, Σ²_{2k}[φ] + Σ⁰_{2k}[φ]⟩`, for the `−` of the definition
`U^{(h)}_{λ,2k+1} = −(1/(2(2k + 1)))(W_{λ+1,2k} − T_{λ+1,2k})` (`section_6_U_harmonic_odd`); it
fails at `m = 1`, `k = 0`, `P_0 = e₀`, `λ = −1`, where the two differ by `T_{0,0} = ∫ φ`. -/
theorem section_6_U_harmonic_odd_printed :
    IsVectorMonogenicHomogeneous (2 * 0)
        (fun k (_ : EuclideanPoint 1) => if k = 0 then (1 : ℝ) else 0) ∧
      ∃ φ : EuclideanPoint 1 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
        sphericalHarmonicU 1 (2 * 0 + 1)
            (fun k (_ : EuclideanPoint 1) => if k = 0 then (1 : ℝ) else 0) (-1) φ ≠
          (-(1 / (2 * (2 * ((0 : ℕ) : ℝ) + 1)))) •
            (∑ i, ∑ l, ∑ j, weightedFinitePart 1 0 (-1 + ((1 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ))
                (fun x => x i * (if l = 0 then (1 : ℝ) else 0) * x j) φ •
                (euclideanCliffordGenerator i * euclideanCliffordGenerator l *
                  euclideanCliffordGenerator j) +
              ∑ l, weightedFinitePart 1 0 (-1 + ((1 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ))
                (fun _ => if l = 0 then (1 : ℝ) else 0) φ • euclideanCliffordGenerator l) :=
  ⟨isVectorMonogenicHomogeneous_const 1 0, exists_sphericalHarmonicU_ne_printed⟩

end CliffordAnalysis.BDS03

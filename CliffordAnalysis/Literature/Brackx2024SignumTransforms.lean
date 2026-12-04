/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.SignumHilbertTransform
public import ClassicalAnalysis.RadialDistribution.SignumTestConverse

/-!
# [Bra24b]: Integral transforms of signumdistributions

F. Brackx, "Integral transforms of signumdistributions," manuscript, 2024-02-29.

The manuscript's results the library proves, each stated as the manuscript states it and proved by
one declaration of the library.  The manuscript's setting is `ℝ^m` with `x = rω`, `r = |x|`,
`ω = x/|x| ∈ S^{m−1}`, scalar-valued distributions `T ∈ D′(ℝ^m)`, and the space
`Ω(ℝ^m; ℝ^m) = {ωφ : φ ∈ D(ℝ^m)}`.  In §1 the library's is the same: test functions
`𝓓(euclideanOpens m, ℝ)` on `EuclideanPoint m`, `ωφ` being `signumMul φ` and `Ω` the image
`signumTestSpace m` of `φ ↦ ωφ`, with `D(ℝ^m) ≃ Ω` (`signumEquiv hm`, `m ≥ 1`); a
signumdistribution (Definition 1, p. 3) is a functional on `Ω` (`SignumDistribution m`), the
associated signumdistribution `T^∨ = ωT` of a distribution `T` is `toSignum hm T`, and the
distribution `ˢS^∧ = (−ω)ˢS` associated to a signumdistribution is `ofSignum hm ˢS`.  The
distributions `T_λ = Fp r^λ` and `U_λ = ω Fp r^λ` of Definition 2 (p. 5) are, through the
spherical means, `radialFinitePart m λ` and the coordinates `radialFinitePartCoord m i λ` of `U_λ`:
`a_m Σ⁰[φ]` is `sphereIntegralRadial m φ`, `a_m Σ¹[φ]` has the coordinates
`sphereIntegralRadialCoord m i φ`, `Fp r₊^μ` is `finitePart` and `a_m = (sphereMeasure m).real univ`.
From §2 on the library works with tempered functionals on Schwartz functions `𝓢(V, ℂ)` on a real
inner product space `V` of dimension `d = Module.finrank ℝ V`, the manuscript's `m`: the Fourier
transform `⟨F[T], φ⟩ = ⟨T, F⁻¹[φ]⟩` of p. 5 is `fourierDual T`, `T_λ = |x|^λ` for `−d < λ ≤ 0` is
`normPowFunctional`, a tempered signumdistribution (Definition 4, p. 18) is a functional on
`Ω_𝓢 = ω𝓢` (`TemperedSignum V`), with `T^∨ = toSignumS T` and `ˢU^∧ = ofSignumS ˢU`, and the
signumFourier transform `G[ˢU] = ξ F[(−ω)ˢU]` of Definition 3 (p. 9) is `signumFourier`, by
definition.  In Example 9 `ˢU_λ = ωT_λ` is `toSignumS` of `T_λ`.

The manuscript's distributions with values in `ℂ ⊗ ℝ_{0,m}` (from (5) on: `∂T`, `xT`, `U_λ`, the
products and convolutions, the signumFourier transform of §§3–7) are those of [Bra24a]
(`Literature/Brackx2024CliffordDistributionsRevisited.lean`): `CliffordDist m` on the real test
functions, `T_λ = distT m λ`, `U_λ = distU m λ` for complex `λ`, `δ = deltaD m`, `x`, `∂`, `E`, `Γ`,
`Δ`, `r²`, `Δ*` (`vecMulD`, `diracD`, `eulerD`, `gammaD`, `lapD`, `normSqMulD`, `lapBeltramiD`),
signumdistributions `CliffordSignum m` with `T^∨ = vee T`, `ˢU^∧ = wedge ˢU`, `ˢT_λ = signumT m λ`,
`ˢU_λ = signumU m λ`, the cross operators `rT = radialMulD T`, `∂_ωT = angularDerivD T`, the class
`[∂_rT] = radialDerivD T`, and the signum-partners `x`, `D`, `E`, `r²`, `Z`, `Z*`, `Δ*` on
signumdistributions (`sVecMul`, `sDirac`, `sEuler`, `sNormSqMul`, `sLap`, `sZStar`,
`sLapBeltrami`). Such a `T` is tempered when it is the restriction of a tempered distribution
(`IsTemperedD`, `Distribution/TemperedClifford.lean`), its Fourier transform `F[T] = fourierD T`
is the restriction of the transform of its (unique) extension, and the signumFourier transform of a
signumdistribution is `G[ˢU] = signumFourierD ˢU = (F[ˢU^∧])^∨`. The constant `1` is `oneD m`
(`T_0 = 1`), `ω = ξ = U_0`, `x = y = U_1 = x·1`, `r = ρ = T_1`, `ˢω = ˢξ = 1^∨`, `ˢ1 = ˢT_0`,
`ˢr = ˢρ = ˢT_1`, `ˢy = ˢU_1`; the Hilbert kernel is `H = hilbertKernelD m`.

Where the formal statement departs from the manuscript:

* distributions and signumdistributions are linear functionals, as in [Bra24a], Definition 1
  being the type `SignumDistribution m` (`CliffordSignum m` from (5) on); the manuscript's topology on
  `Ω` through the spaces `V`, `W` of p. 2 is that of `D(ℝ^m)` (`IsSignumDistribution`,
  `Distribution/SignumContinuity.lean`), and boundedness is not carried by the type; Lemma 1 is stated in its two
  directions on the test functions themselves (`lemma_1`, `lemma_1_converse`, the latter with a test
  function on `ℝ × S^{m−1}` read as a smooth function on `ℝ × ℝ^m` taken on the Euclidean sphere);
  in §1 they are real-valued, as the manuscript's scalar-valued `T`;
* the formulæ of §2 recalled for "functions with the necessary smoothness": (3), (4) and the
  symbols (i)–(iii) are stated for Schwartz functions, as before, and (5), (6), (i)–(iv) for
  tempered distributions with values in `ℂ ⊗ ℝ_{0,m}` (`equation_5`, `equation_6`,
  `section_2_symbol_*`), `Δ*_x = (m − 2)Γ_x − Γ_x²` being [Bra24a]'s `lapBeltramiD`;
* the Fourier transform of a tempered distribution is mathlib's, `⟨F[T], φ⟩ = ⟨T, F[φ]⟩`, the
  transform consistent with `F[f](y) = ∫ f(x)e^{−2πi⟨x,y⟩}dx` and with (5); the printed
  `⟨F[T], φ⟩ = ⟨T, F⁻¹[φ]⟩` of p. 5 agrees with it on the even distributions (`T_λ`, `δ`, `1`)
  and is kept, as `fourierDual`, in `fourier_T`, `definition_3`, `example_9` and
  `proposition_8`, the scalar statements of §§2–3, 6;
* `F[T_λ]` and `F[U_λ]` (p. 6) carry the manuscript's exceptional values as hypotheses; Example 14
  needs also `λ ≠ −1` (`F[T_0] = δ`) and Example 18 `λ ≠ −m + 1 − 2ℓ` (where `T_{λ−1}` and the class
  `[∂_rU_λ]` of [Bra24a] need it);
* the product of distributions (p. 7) and the convolutions are the genuine ones (`IsProductD`,
  `IsConvolutionD`, `Distribution/TemperedCliffordProduct.lean`): `S ∗ T = W` when
  `F[W] = F[S] · F[T]` is a product of functions, or with a smooth factor of temperate growth, read
  in the coordinates of a basis of `ℂ ⊗ ℝ_{0,m}`; both are unique (`section_2_product_unique`). The
  manuscript's "whenever the Fourier transforms and the convolution involved do exist" is read so:
  the Hilbert transform `H[T] = H ∗ T` (Definition 7) is the predicate `IsHilbertD T W`, and
  `H[H[T]] = T`, `H[∂T] = ∂H[T]` and the diagram of p. 24 are stated for `T` whose Fourier
  transform is a function, where `H ∗ T` is genuine;
* Definitions 5, 6 and 8 are the predicates `IsSConvolutionL`, `IsSConvolutionR`,
  `IsSConvolutionLR`, `IsSProductL`, `IsSProductR`, `IsSProductLR`, `IsHilbertS` on the associated
  distributions, stated (`definition_5`, `definition_6`, `definition_8`) on associated
  signumdistributions;
* an equality with a class `∂_ρS` or `[∂_rT]` (Examples 8, 11–13, 15–19, Propositions 2–3) is read
  as a membership in the class, scaled where the manuscript scales it; the radial distributions of
  Propositions 2–3 are those with `ΓT = 0`; the operator `−∂_ξξ` of Examples 19–20 is `∂_ξ ∘ (−ξ)`,
  `angularDerivD ∘ wedge`;
* Example 18's "this result does not equal `2πiρF[U_λ]`" is stated as the exact relation, the two
  differing by the factor `(λ + m − 1)/λ`.

The section *Errata* states, for the manuscript's errors that the library refutes, the printed form
and its failure, each proved by one declaration (`decisions.md` D25); the README's errors found in
the sources lists them with the corrected forms. Example 1 is stated there on `D(ℝ^m)`, its
`U_{−λ+1−m}` and `T_{−λ−m}` through Definition 2 in coordinates, `yⱼT` acting by
`⟨yⱼT, φ⟩ = ⟨T, xⱼφ⟩`; its corrected form is `example_1`.

This file is [Bra24b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped Distributions SchwartzMap FourierTransform LineDeriv Laplacian Pointwise

open ClassicalAnalysis

namespace CliffordAnalysis.Bra24b

/-! ### §1: signumdistributions -/

/-- **[Bra24b, (1)], p. 3**: the signumdistribution `T^∨ = ωT` associated to a distribution `T`
satisfies `⟨T^∨, ωφ⟩ = −⟨T, φ⟩` for all test functions `φ ∈ D(ℝ^m)`. -/
theorem equation_1 {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    (φ : 𝓓(euclideanOpens m, ℝ)) : toSignum hm T (signumEquiv hm φ) = -T φ :=
  toSignum_apply hm T φ

/-- **[Bra24b, (2)], p. 3**: the distribution `ˢS^∧ = (−ω)ˢS` associated to a signumdistribution
`ˢS` satisfies `⟨ˢS, ωφ⟩ = −⟨ˢS^∧, φ⟩`. -/
theorem equation_2 {m : ℕ} (hm : 0 < m) (S : SignumDistribution m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : S (signumEquiv hm φ) = -ofSignum hm S φ := by
  rw [ofSignum_apply, neg_neg]

/-- **[Bra24b, §1], p. 3**: `T^{∨∧} = T`. -/
theorem vee_wedge {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    ofSignum hm (toSignum hm T) = T :=
  ofSignum_toSignum hm T

/-- **[Bra24b, §1], p. 3**: `ˢS^{∧∨} = ˢS`. -/
theorem wedge_vee {m : ℕ} (hm : 0 < m) (S : SignumDistribution m) :
    toSignum hm (ofSignum hm S) = S :=
  toSignum_ofSignum hm S

/-- **[Bra24b, Proposition 1], p. 3**: given the distribution `T`, its associated
signumdistribution `T^∨` is uniquely determined: a signumdistribution `ˢS` with
`⟨ˢS, ωφ⟩ = −⟨T, φ⟩` for all `φ` is `T^∨`. -/
theorem proposition_1 {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    {S : SignumDistribution m} (hS : ∀ φ, S (signumEquiv hm φ) = -T φ) : S = toSignum hm T :=
  eq_toSignum_of_forall hm T hS

/-- **[Bra24b, Lemma 1], p. 2**, the direction from `D(ℝ^m)` to `V`: `φ̃(r, ω) = φ(rω)` is even,
`φ̃(−r, −ω) = φ̃(r, ω)`, and `{∂_rⁿφ̃(r, ω)}|_{r=0}` is a homogeneous polynomial of degree `n` in
`(ω₁, …, ω_m)`, for every `n ∈ ℕ` (for all `ω ∈ ℝ^m`). -/
theorem lemma_1 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    (∀ (r : ℝ) (v : EuclideanPoint m), φ ((-r) • (-v)) = φ (r • v)) ∧
      ∀ n : ℕ, ∃ P : MvPolynomial (Fin m) ℝ, P.IsHomogeneous n ∧
        ∀ v : EuclideanPoint m,
          iteratedDeriv n (fun s : ℝ => φ (s • v)) 0 = MvPolynomial.eval v P :=
  ⟨sphericalTest_even φ, exists_isHomogeneous_iteratedDeriv_sphericalTest hφ⟩

/-- **[Bra24b, Lemma 1], p. 2**, the direction from `V` to `D(ℝ^m)` (after Helgason): every even
`φ(r, ω) ∈ D(ℝ × S^{m−1})` whose `{∂_rⁿφ(r, ω)}|_{r=0}` are homogeneous polynomials of degree `n`
is `φ̃(r, ω) = φ(rω)` for a test function `φ(x) ∈ D(ℝ^m)`; `S^{m−1}` is the Euclidean unit sphere
`|ω| = 1`, a test function on `ℝ × S^{m−1}` a smooth function on `ℝ × ℝ^m` taken on it. -/
theorem lemma_1_converse {m : ℕ} {ψ : ℝ × EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hsupp : ∃ R : ℝ, ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → R < |r| →
      ψ (r, w) = 0)
    (heven : ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → ψ (-r, -w) = ψ (r, w))
    (hhom : ∀ n : ℕ, ∃ P : MvPolynomial (Fin m) ℝ, P.IsHomogeneous n ∧
      ∀ w : EuclideanPoint m, euclideanNorm w = 1 →
        iteratedDeriv n (fun r : ℝ => ψ (r, w)) 0 = MvPolynomial.eval w P) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → φ (r • w) = ψ (r, w) :=
  exists_contDiff_hasCompactSupport_smul_eq_of_isHomogeneous hψ hsupp heven hhom

/-! ### §2: the Fourier transform -/

/-- **[Bra24b, (3)], p. 4**: `F[∂_{x_j} f] = 2πi yⱼ F(y)`. -/
theorem equation_3 {m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (j : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) :
    (𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
        𝓢(EuclideanSpace ℝ (Fin m), ℂ)) y = 2 * π * Complex.I * y j * 𝓕 f y := by
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp [EuclideanSpace.inner_single_right, mul_assoc]

/-- **[Bra24b, (4)], p. 4**: `F[xⱼ f] = −(1/2πi) ∂_{y_j} F(y)`. -/
theorem equation_4 {m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (j : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin m) => x j) f) y =
      -(1 / (2 * π * Complex.I)) * (∂_{EuclideanSpace.single j (1 : ℝ)}
        (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) y := by
  rw [SchwartzMap.lineDerivOp_fourier_eq]
  simp [EuclideanSpace.inner_single_right, ← mul_assoc, pi_ne_zero]

/-- **[Bra24b, §2 (i)], p. 4**: the scalar Euler operator `E_x = ∑ⱼ xⱼ∂_{x_j}` has Fourier symbol
`−(E_y + m)`: `F[E_x f] = −(E_y + m) F[f]`. -/
theorem section_2_symbol_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) :
    𝓕 (fun x => fderiv ℝ (f : V → ℂ) x x) =
      fun y => -((Module.finrank ℝ V : ℂ) * 𝓕 (f : V → ℂ) y + fderiv ℝ (𝓕 (f : V → ℂ)) y y) :=
  fourier_fderiv_self f

/-- **[Bra24b, §2 (ii)], p. 5**: the bivector angular momentum operator `Γ_x` has Fourier symbol
`Γ_y`, in components: `F[L_{jk} f] = L_{jk} F[f]` for `L_{jk} = xⱼ∂_{x_k} − x_k∂_{x_j}`. -/
theorem section_2_symbol_ii {m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (j k : Fin m) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin m) =>
        (x j : ℂ) * fderiv ℝ (f : EuclideanSpace ℝ (Fin m) → ℂ) x (EuclideanSpace.single k 1) -
          (x k : ℂ) * fderiv ℝ (f : EuclideanSpace ℝ (Fin m) → ℂ) x (EuclideanSpace.single j 1)) =
      fun y => (y j : ℂ) * fderiv ℝ (𝓕 (f : EuclideanSpace ℝ (Fin m) → ℂ)) y
          (EuclideanSpace.single k 1) -
        (y k : ℂ) * fderiv ℝ (𝓕 (f : EuclideanSpace ℝ (Fin m) → ℂ)) y (EuclideanSpace.single j 1) :=
  fourier_angularMomentum f j k

/-- **[Bra24b, §2 (iii)], p. 5**: the Laplace operator `Δ_x` has Fourier symbol `−4π²ρ²`,
`ρ = |y|`: `F[Δ_x f] = −4π²ρ² F[f]`. -/
theorem section_2_symbol_iii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) :
    𝓕 ((Δ f : 𝓢(V, ℂ)) : V → ℂ) =
      fun y => ((-(4 * π ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ) * 𝓕 (f : V → ℂ) y :=
  fourier_laplacian f

/-- **[Bra24b, §2 (i)], p. 6**: `T_{−m+2}` is, up to a constant, the fundamental solution of the
Laplace operator, `Δ T_{−m+2} = −a_m (m − 2) δ`: `⟨T_{2−m}, Δφ⟩ = (2 − m) a_m φ(0)`. -/
theorem section_2_i {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hcs : HasCompactSupport φ) :
    radialFinitePart m (2 - m) (hessianTrace φ) = (2 - m) * ((sphereMeasure m).real univ * φ 0) :=
  radialFinitePart_hessianTrace hφ hcs

/-- **[Bra24b, §2 (ii)], p. 6**: `U_{−m+1}` is, up to a constant, the fundamental solution of the
Dirac operator, `∂ U_{−m+1} = −a_m δ`: its scalar part `∑ⱼ ⟨U_{1−m}, ∂ⱼφ⟩ⱼ = −a_m φ(0)`, and its
bivector part vanishes, `⟨U_{1−m}, ∂ⱼφ⟩ₖ = ⟨U_{1−m}, ∂ₖφ⟩ⱼ`. -/
theorem section_2_ii {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    ∑ j, radialFinitePartCoord m j (1 - m) (coordDeriv j φ) =
        -((sphereMeasure m).real univ * φ 0) ∧
      ∀ j k : Fin m, radialFinitePartCoord m k (1 - m) (coordDeriv j φ) =
        radialFinitePartCoord m j (1 - m) (coordDeriv k φ) :=
  ⟨sum_radialFinitePartCoord_coordDeriv_one_sub hφ hcs,
    fun j k => radialFinitePartCoord_coordDeriv_comm hφ j k (1 - m)⟩

/-- **[Bra24b, §2], p. 6**: the Fourier image of `T_λ`,
`F[T_λ] = π^{−λ−m/2} Γ((λ + m)/2)/Γ(−λ/2) T_{−λ−m}`, here for `−m < λ < 0`. -/
theorem fourier_T {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {l : ℝ} (hl : l < 0)
    (hld : -(Module.finrank ℝ V : ℝ) < l) :
    fourierDual (normPowFunctional (V := V) hl.le hld) =
      ((π ^ (-l - Module.finrank ℝ V / 2) * Real.Gamma ((l + Module.finrank ℝ V) / 2) /
        Real.Gamma (-l / 2) : ℝ) : ℂ) •
        normPowFunctional (V := V) (neg_sub_finrank_nonpos hld) (neg_finrank_lt_neg_sub_finrank hl) :=
  fourierDual_normPowFunctional hl hld

/-! ### §2: the Fourier transform of tempered distributions with values in `ℂ ⊗ ℝ_{0,m}` -/

/-- **[Bra24b, (5)], p. 4**: `F[∂_x f] = 2πi y F`, for tempered `f`. -/
theorem equation_5 {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (diracD T) = (2 * Real.pi * Complex.I) • vecMulD (fourierD T) :=
  fourierD_diracD hT

/-- **[Bra24b, (6)], p. 4**: `F[x f] = −(1/2πi) ∂_y F`, for tempered `f`. -/
theorem equation_6 {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (vecMulD T) = -(1 / (2 * Real.pi * Complex.I)) • diracD (fourierD T) :=
  fourierD_vecMulD hT

/-- **[Bra24b, §2 (i)], p. 5**: the Euler operator has Fourier symbol `−(E_y + m)`, on tempered
distributions with values in `ℂ ⊗ ℝ_{0,m}`. -/
theorem section_2_symbol_i_tempered {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (eulerD T) = -(eulerD (fourierD T) + (m : ℂ) • fourierD T) :=
  fourierD_eulerD hT

/-- **[Bra24b, §2 (ii)], p. 5**: `Γ_x` has Fourier symbol `Γ_y`, on tempered distributions. -/
theorem section_2_symbol_ii_tempered {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (gammaD T) = gammaD (fourierD T) :=
  fourierD_gammaD hT

/-- **[Bra24b, §2 (iii)], p. 5**: `Δ_x` has Fourier symbol `−4π²ρ²`, on tempered distributions. -/
theorem section_2_symbol_iii_tempered {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (lapD T) = (-(4 * (Real.pi : ℂ) ^ 2)) • normSqMulD (fourierD T) :=
  fourierD_lapD hT

/-- **[Bra24b, §2 (iv)], p. 5**: the Laplace–Beltrami operator `Δ*_x = (m − 2)Γ_x − Γ_x²` has
Fourier symbol `Δ*_y`. -/
theorem section_2_symbol_iv {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (lapBeltramiD T) = lapBeltramiD (fourierD T) :=
  fourierD_lapBeltramiD hT

/-- **[Bra24b, §2], p. 5**: the Fourier transform is an isomorphism of the tempered distributions,
`F⁻¹[F[T]] = T`. -/
theorem section_2_fourier_inverse {m : ℕ} {T : CliffordDist m} (h : IsTemperedD T) :
    fourierInvD (fourierD T) = T :=
  fourierInvD_fourierD h

/-- **[Bra24b, §2], p. 5**: `F[F⁻¹[T]] = T`. -/
theorem section_2_fourier_inverse' {m : ℕ} {T : CliffordDist m} (h : IsTemperedD T) :
    fourierD (fourierInvD T) = T :=
  fourierD_fourierInvD h

/-- **[Bra24b, §2], p. 7**: the flip operator `R[T](x) = T(−x)`, `⟨RT, φ⟩ = ⟨T, φ(−·)⟩`, for
tempered `T`. -/
theorem section_2_reflection {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T)
    (φ : 𝓓(euclideanOpens m, ℝ)) : reflectD T φ = T (testReflect φ) :=
  reflectD_apply hT φ

/-- **[Bra24b, §2], p. 7**: `F⁻¹ = RF = FR`, the two-sided inverse of `F`. -/
theorem section_2_fourier_inverse_reflection {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierInvD T = reflectD (fourierD T) ∧ fourierInvD T = fourierD (reflectD T) :=
  fourierInvD_eq_reflectD_fourierD hT

/-- **[Bra24b, Definition 2], p. 5**: `T_λ = Fp r^λ` is tempered, the restriction to `D(ℝ^m)` of the
tempered `π^{−(λ+m)/2}Γ((λ + m)/2)T*_λ`, for `λ ≠ −m − 2ℓ`. -/
theorem definition_2_T {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    restrictT (tempT s) = distT m s :=
  restrictT_tempT hm hs

/-- **[Bra24b, Definition 2], p. 5**: `U_λ = ω Fp r^λ` is tempered, for `λ ≠ −m − 2ℓ − 1`. -/
theorem definition_2_U {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1) :
    restrictT (tempU s) = distU m s :=
  restrictT_tempU hm hs

/-- **[Bra24b, §2 (iii)], p. 6**: the Hilbert kernel `H = −(2/a_{m+1}) Pv ω/r^m = −(2/a_{m+1})
U_{−m}`. -/
theorem section_2_iii {m : ℕ} :
    hilbertKernelD m = (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distU m (-m) :=
  hilbertKernelD_eq_sphereArea

/-- **[Bra24b, §2 (iv)], p. 6**: `∂H = H∂ = −(2/a_{m+1}) Fp 1/r^{m+1}`, and `H∂ ∗ H∂ = −Δδ`: `H∂` is
the convolution kernel of `(−Δ)^{1/2}`. -/
theorem section_2_iv {m : ℕ} (hm : 0 < m) :
    diracD (hilbertKernelD m) = (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1) ∧
      rightDiracD (hilbertKernelD m) = (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1) ∧
      IsConvolutionD ((-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1))
        ((-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1)) (-lapD (deltaD m)) :=
  hilbertDiracKernel_eq_sphereArea hm

/-- **[Bra24b, §2], p. 6**: `F[T_λ] = π^{−λ−m/2} Γ((λ + m)/2)/Γ(−λ/2) T_{−λ−m}` for `λ ≠ −m, −m − 2,
…` and `λ ≠ 0, 2, 4, …`. -/
theorem fourier_T_general {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l)
    (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    fourierD (distT m s) =
      ((Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) •
        distT m (-s - m) :=
  fourierD_distT hm hs hs'

/-- **[Bra24b, §2], p. 6**: `F[U_λ] = (−i) π^{−λ−m/2} Γ((λ + m + 1)/2)/Γ((−λ + 1)/2) U_{−λ−m}` for
`λ ≠ −m − 1, −m − 3, …` and `λ ≠ 1, 3, …`. -/
theorem fourier_U {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1)
    (hs' : ∀ l : ℕ, s ≠ 2 * l + 1) :
    fourierD (distU m s) =
      (-Complex.I * ((Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m + 1) / 2) /
        Complex.Gamma ((-s + 1) / 2))) • distU m (-s - m) :=
  fourierD_distU hm hs hs'

/-- **[Bra24b, Example 1]**, corrected: for `λ ≠ −m − 2ℓ, 2ℓ`,
`F[∂T_λ] = F[λU_{λ−1}] = λ(−i)π^{−λ+1−m/2}Γ((λ + m)/2)/Γ((−λ + 2)/2) U_{−λ+1−m}
= 2iπ^{−λ+1−m/2}Γ((λ + m)/2)/Γ(−λ/2) U_{−λ+1−m}` and
`2πiyF[T_λ] = 2πiyπ^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2) T_{−λ−m}
= 2iπ^{−λ+1−m/2}Γ((λ + m)/2)/Γ(−λ/2) U_{−λ+1−m}`: `2πiy` is the Fourier symbol of `∂`. -/
theorem example_1 {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l)
    (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    fourierD (diracD (distT m s)) = fourierD (s • distU m (s - 1)) ∧
      fourierD (s • distU m (s - 1)) = (s * -Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s + m) / 2) / Complex.Gamma ((-s + 2) / 2))) • distU m (-s + 1 - m) ∧
      fourierD (s • distU m (s - 1)) = (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • distU m (-s + 1 - m) ∧
      (2 * Real.pi * Complex.I) • vecMulD (fourierD (distT m s)) =
        (2 * Real.pi * Complex.I) • vecMulD (((Real.pi : ℂ) ^ (-s - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) • distT m (-s - m)) ∧
      (2 * Real.pi * Complex.I) • vecMulD (fourierD (distT m s)) =
        (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • distU m (-s + 1 - m) :=
  fourierD_diracD_distT hm hs hs'

/-- **[Bra24b, Example 2]**: for `λ ≠ −m − 2ℓ, 2ℓ`,
`F[xT_λ] = F[U_{λ+1}] = (−i)π^{−λ−1−m/2}Γ((λ + m + 2)/2)/Γ(−λ/2) U_{−λ−1−m}
= (−i)π^{−λ−1−m/2}((λ + m)/2)Γ((λ + m)/2)/Γ(−λ/2) U_{−λ−1−m}` and
`−(1/2πi)∂F[T_λ] = −(1/2πi)∂[π^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2) T_{−λ−m}]
= (1/2i)π^{−λ−1−m/2}(λ + m)Γ((λ + m)/2)/Γ(−λ/2) U_{−λ−1−m}`: `−(1/2πi)∂_y` is the Fourier symbol
of `x`. -/
theorem example_2 {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l)
    (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    fourierD (vecMulD (distT m s)) = fourierD (distU m (s + 1)) ∧
      fourierD (distU m (s + 1)) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • distU m (-s - 1 - m) ∧
      fourierD (distU m (s + 1)) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        ((s + m) / 2) * Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) •
          distU m (-s - 1 - m) ∧
      -(1 / (2 * Real.pi * Complex.I)) • diracD (fourierD (distT m s)) =
        -(1 / (2 * Real.pi * Complex.I)) • diracD (((Real.pi : ℂ) ^ (-s - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) • distT m (-s - m)) ∧
      -(1 / (2 * Real.pi * Complex.I)) • diracD (fourierD (distT m s)) =
        (1 / (2 * Complex.I) * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) * (s + m) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • distU m (-s - 1 - m) :=
  fourierD_vecMulD_distT hm hs hs'

/-! ### §2, pp. 7–8: products and convolutions -/

/-- **[Bra24b, §2], p. 7**: the product `S · T = F[F⁻¹[S] ∗ F⁻¹[T]]`, where it exists (genuine), is
unique. -/
theorem section_2_product_unique {m : ℕ} {P Q R R' : CliffordDist m} (h : IsProductD P Q R)
    (h' : IsProductD P Q R') : R = R' :=
  IsProductD.unique h h'

/-- **[Bra24b, §2], p. 7**: the convolution, where it exists (genuine), is unique. -/
theorem section_2_convolution_unique {m : ℕ} {S T W W' : CliffordDist m} (h : IsConvolutionD S T W)
    (h' : IsConvolutionD S T W') : W = W' :=
  IsConvolutionD.unique h h'

/-- **[Bra24b, Example 3], p. 8**: `1 · T = T` for every Fourier transformable (tempered) `T`. -/
theorem example_3 {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) : IsProductD (oneD m) T T :=
  isProductD_oneD hT

/-- **[Bra24b, Example 4], p. 8**: `iξ · iξ = 1`. -/
theorem example_4 {m : ℕ} (hm : 0 < m) :
    IsProductD (Complex.I • distU m 0) (Complex.I • distU m 0) (oneD m) :=
  isProductD_I_distU_zero hm

/-- **[Bra24b, Example 4], p. 8**: `F⁻¹[iξ] = H`. -/
theorem example_4_inverse {m : ℕ} (hm : 0 < m) :
    fourierInvD (Complex.I • distU m 0) = hilbertKernelD m :=
  fourierInvD_I_distU_zero hm

/-- **[Bra24b, §2], p. 8**: the constant of `H = −Γ((m + 1)/2)/π^{(m+1)/2} U_{−m} = −(2/a_{m+1}) Pv
ω/r^m`: `2/a_{m+1} = Γ((m + 1)/2)/π^{(m+1)/2}`. -/
theorem section_2_hilbert_kernel {m : ℕ} :
    ((2 / sphereArea (m + 1) : ℝ) : ℂ) = hilbertConst (EuclideanSpace ℝ (Fin m)) :=
  two_div_sphereArea_succ

/-- **[Bra24b, (7)], p. 8**: `H ∗ H = δ`, a genuine convolution. -/
theorem equation_7 {m : ℕ} (hm : 0 < m) :
    IsConvolutionD (hilbertKernelD m) (hilbertKernelD m) (deltaD m) :=
  isConvolutionD_hilbertKernelD hm

/-- **[Bra24b, §2], p. 8**: `∂T = ∂δ ∗ T`, so `F[∂T] = F[∂δ] · F[T] = 2πiy · F[T]`. -/
theorem section_2_dirac_convolution {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    IsConvolutionD (diracD (deltaD m)) T (diracD T) :=
  isConvolutionD_diracD_deltaD hT

/-- **[Bra24b, §2], p. 8**: `F[∂δ] = 2πiy`. -/
theorem section_2_fourier_dirac_delta {m : ℕ} :
    fourierD (diracD (deltaD m)) = (2 * Real.pi * Complex.I) • vecMulD (oneD m) :=
  fourierD_diracD_deltaD

/-- **[Bra24b, §2], p. 8**: the product `x · T` by the smooth function `x` is `xT`. -/
theorem section_2_vector_product {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    IsProductD (vecMulD (oneD m)) T (vecMulD T) :=
  isProductD_vecMulD_oneD hT

/-- **[Bra24b, §2], p. 8**: `F⁻¹[x] = (1/2πi)∂δ`. -/
theorem section_2_fourier_inv_x {m : ℕ} :
    fourierInvD (vecMulD (oneD m)) = (1 / (2 * Real.pi * Complex.I)) • diracD (deltaD m) :=
  fourierInvD_vecMulD_oneD

/-- **[Bra24b, §2], p. 8**: `F⁻¹[x · T] = F⁻¹[x] ∗ F⁻¹[T]`, whence `F[x · T] = −(1/2πi)∂F[T]`
(`equation_6`). -/
theorem section_2_vector_convolution {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    IsConvolutionD (fourierInvD (vecMulD (oneD m))) (fourierInvD T) (fourierInvD (vecMulD T)) :=
  isConvolutionD_fourierInvD_vecMulD hT


/-! ### §3: the signumFourier transform -/

/-- **[Bra24b, Definition 3], p. 9**: the signumFourier transform of the signumdistribution
`T^∨ = ωT` associated to `T` is the signumdistribution associated to `F[T]`, `G[ωT] = ξ F[T]`. -/
theorem definition_3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) : signumFourier (toSignumS T) = toSignumS (fourierDual T) :=
  signumFourier_toSignumS T

/-- **[Bra24b, Example 9], p. 11**: the signumFourier transform of `ˢU_λ = ωT_λ` is
`G[ˢU_λ] = π^{−λ−m/2} Γ((λ + m)/2)/Γ(−λ/2) ˢU_{−λ−m}`, here for `−m < λ < 0`. -/
theorem example_9 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {l : ℝ} (hl : l < 0)
    (hld : -(Module.finrank ℝ V : ℝ) < l) :
    signumFourier (toSignumS (normPowFunctional (V := V) hl.le hld)) =
      ((π ^ (-l - Module.finrank ℝ V / 2) * Real.Gamma ((l + Module.finrank ℝ V) / 2) /
        Real.Gamma (-l / 2) : ℝ) : ℂ) •
        toSignumS (normPowFunctional (V := V) (neg_sub_finrank_nonpos hld)
          (neg_finrank_lt_neg_sub_finrank hl)) :=
  signumFourier_toSignumS_normPowFunctional hl hld


/-- **[Bra24b, Definition 3], p. 9**: `G[ωT] = ξF[T]`, for distributions with values in `ℂ ⊗
ℝ_{0,m}`; `G[ˢU] = ξF[(−ω)ˢU]` is `signumFourierD`, by definition. -/
theorem definition_3_clifford {m : ℕ} (T : CliffordDist m) :
    signumFourierD (vee T) = vee (fourierD T) :=
  signumFourierD_vee T

/-- **[Bra24b, Example 5]**: `G[ˢω] = ξδ`, `ˢω = 1^∨`. -/
theorem example_5 {m : ℕ} : signumFourierD (vee (oneD m)) = vee (deltaD m) :=
  signumFourierD_vee_oneD

/-- **[Bra24b, Example 6]**: `G[ωδ] = ξ`, `ξ = 1^∨`. -/
theorem example_6 {m : ℕ} : signumFourierD (vee (deltaD m)) = vee (oneD m) :=
  signumFourierD_vee_deltaD

/-- **[Bra24b, Example 7]**: `F[−ω] = iΓ((m + 1)/2)/π^{(m+1)/2} U_{−m}` and
`G[ˢ1] = −iΓ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`, `ˢ1 = ˢT_0 = (−ω)^∨`. -/
theorem example_7 {m : ℕ} (hm : 0 < m) :
    fourierD (-distU m 0) = (Complex.I * hilbertConst (EuclideanSpace ℝ (Fin m))) • distU m (-m) ∧
      signumFourierD (signumT m 0) =
        (-Complex.I * hilbertConst (EuclideanSpace ℝ (Fin m))) • signumT m (-m) :=
  signumFourierD_signumT_zero hm

/-- **[Bra24b, Example 8], p. 11**: `F[−x] = (1/2πi)∂δ`, `G[ˢr] = (1/2πi)ξ∂δ` and `ξ∂δ = −∂_ρδ`, `ˢr
= ˢT_1`. -/
theorem example_8 {m : ℕ} (hm : 0 < m) :
    fourierD (-vecMulD (oneD m)) = (1 / (2 * Real.pi * Complex.I)) • diracD (deltaD m) ∧
      signumFourierD (signumT m 1) = (1 / (2 * Real.pi * Complex.I)) • vee (diracD (deltaD m)) ∧
      vee (diracD (deltaD m)) ∈ -radialDerivD (deltaD m) :=
  signumFourierD_signumT_one hm

/-- **[Bra24b, Example 9]**: `G[ˢU_λ] = π^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2) ˢU_{−λ−m}`,
`λ ≠ −m − 2ℓ, 2ℓ`. -/
theorem example_9_general {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l)
    (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    signumFourierD (signumU m s) =
      ((Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) •
        signumU m (-s - m) :=
  signumFourierD_signumU hm hs hs'

/-- **[Bra24b, Example 10]**: `G[ˢT_λ] = −iπ^{−λ−m/2}Γ((λ + m + 1)/2)/Γ((−λ + 1)/2) ˢT_{−λ−m}`,
`λ ≠ −m − 2ℓ − 1, 2ℓ + 1`. -/
theorem example_10 {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1)
    (hs' : ∀ l : ℕ, s ≠ 2 * l + 1) :
    signumFourierD (signumT m s) =
      (-Complex.I * ((Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m + 1) / 2) /
        Complex.Gamma ((-s + 1) / 2))) • signumT m (-s - m) :=
  signumFourierD_signumT hm hs hs'


/-! ### §4: properties of the signumFourier transform -/

/-- **[Bra24b, Proposition 2]**: `G[rT] = (1/2πi)ξ∂_yF[T]`, `rT = (−xT)^∨`. -/
theorem proposition_2 {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (radialMulD T) =
      (1 / (2 * Real.pi * Complex.I)) • vee (diracD (fourierD T)) :=
  signumFourierD_radialMulD hT

/-- **[Bra24b, Proposition 2], the radial case**: for `ΓT = 0`,
`G[rT] = −(1/2πi)∂_ρF[T]`, i.e. `G[rT] ∈ −(1/2πi)[∂_ρF[T]]`. -/
theorem proposition_2_radial {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T)
    (hΓ : gammaD T = 0) :
    signumFourierD (radialMulD T) ∈
      (-(1 / (2 * Real.pi * Complex.I))) • radialDerivD (fourierD T) :=
  signumFourierD_radialMulD_mem hT hΓ

/-- **[Bra24b, Example 11]**: `rδ = 0`, `F[δ] = 1` and `∂_ρF[δ] = 0`, i.e. `0 ∈ [∂_ρ1]`. -/
theorem example_11 {m : ℕ} (hm : 0 < m) :
    radialMulD (deltaD m) = 0 ∧ fourierD (deltaD m) = oneD m ∧
      (0 : CliffordSignum m) ∈ radialDerivD (oneD m) :=
  radialMulD_deltaD_fourierD hm

/-- **[Bra24b, Example 12], p. 12**: for `T = 1`: `F[−x] = (1/2πi)∂δ`, `G[ˢr] = (1/2πi)ξ∂δ =
−(1/2πi)∂_ρδ`. -/
theorem example_12 {m : ℕ} (hm : 0 < m) :
    fourierD (-vecMulD (oneD m)) = (1 / (2 * Real.pi * Complex.I)) • diracD (deltaD m) ∧
      signumFourierD (signumT m 1) = (1 / (2 * Real.pi * Complex.I)) • vee (diracD (deltaD m)) ∧
      vee (diracD (deltaD m)) ∈ -radialDerivD (deltaD m) :=
  signumFourierD_signumT_one hm

/-- **[Bra24b, Example 13]**: `−xT_λ = −U_{λ+1}`,
`F[−U_{λ+1}] = iπ^{−λ−1−m/2}Γ((λ + m + 2)/2)/Γ(−λ/2) U_{−λ−1−m}`, its `ξ`-image
`−iπ^{−λ−1−m/2}Γ((λ + m + 2)/2)/Γ(−λ/2) ˢT_{−λ−1−m}`, `rT_λ = ˢT_{λ+1}`, `G[rT_λ]` the same, and
`−(1/2πi)∂_ρF[T_λ]` the same, for `λ ≠ −m − 2ℓ, 2ℓ`. -/
theorem example_13 {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    -vecMulD (distT m s) = -distU m (s + 1) ∧
      fourierD (-distU m (s + 1)) = (Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • distU m (-s - 1 - m) ∧
      vee (fourierD (-distU m (s + 1))) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s - 1 - m) ∧
      radialMulD (distT m s) = signumT m (s + 1) ∧
      signumFourierD (radialMulD (distT m s)) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s - 1 - m) ∧
      (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) * Complex.Gamma ((s + m + 2) / 2) /
        Complex.Gamma (-s / 2))) • signumT m (-s - 1 - m) ∈
          (-(1 / (2 * Real.pi * Complex.I))) • radialDerivD (fourierD (distT m s)) :=
  signumFourierD_radialMulD_distT hm hs hs'

/-- **[Bra24b, Example 14]**: `−xU_λ = T_{λ+1}`,
`F[T_{λ+1}] = π^{−λ−1−m/2}Γ((λ + m + 1)/2)/Γ(−(λ + 1)/2) T_{−λ−1−m}`, its `ξ`-image the same
multiple of `ˢU_{−λ−1−m}`, `rU_λ = ˢU_{λ+1}` and `G[rU_λ]` the same, for `λ ≠ −m − 2ℓ − 1` and
`λ + 1 ≠ 2ℓ`. -/
theorem example_14 {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1) (hs' : ∀ l : ℕ, s + 1 ≠ 2 * l) :
    -vecMulD (distU m s) = distT m (s + 1) ∧
      fourierD (distT m (s + 1)) = ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 1) / 2) / Complex.Gamma (-(s + 1) / 2)) • distT m (-s - 1 - m) ∧
      vee (fourierD (distT m (s + 1))) = ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 1) / 2) / Complex.Gamma (-(s + 1) / 2)) •
          signumU m (-s - 1 - m) ∧
      radialMulD (distU m s) = signumU m (s + 1) ∧
      signumFourierD (radialMulD (distU m s)) = ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 1) / 2) / Complex.Gamma (-(s + 1) / 2)) •
          signumU m (-s - 1 - m) :=
  signumFourierD_radialMulD_distU hm hs hs'

/-- **[Bra24b, Proposition 3]**: for `xS = ET`, `ξF[S] ∈ G[∂_rT]` (`G[∂_rT] = ξF[−ω∂_rT]`), and for
every constant `c`, `ξF[S] + ξc ∈ G[∂_rT]`: `S + cδ ∈ [x⁻¹ET]`, `F[cδ] = c`. -/
theorem proposition_3 {m : ℕ} {T S : CliffordDist m} (hS : S ∈ divX (eulerD T))
    (hSt : IsTemperedD S) (c : ComplexClifford m) :
    vee S ∈ radialDerivD T ∧ signumFourierD (vee S) = vee (fourierD S) ∧
      vee (S + lmulD c (deltaD m)) ∈ radialDerivD T ∧
      signumFourierD (vee (S + lmulD c (deltaD m))) =
        vee (fourierD S) + vee (lmulD c (oneD m)) :=
  mem_radialDerivD_signumFourierD hS hSt c

/-- **[Bra24b, Proposition 3], the radial case**: for `ΓT = 0`, `−∂T ∈ [−ω∂_rT]`, so
`(−∂T)^∨ ∈ [∂_rT]`, and `G[(−∂T)^∨] = 2πiρF[T]`, `ρF[T] = r F[T]` the cross product. -/
theorem proposition_3_radial {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T)
    (hΓ : gammaD T = 0) :
    vee (-diracD T) ∈ radialDerivD T ∧
      signumFourierD (vee (-diracD T)) = (2 * Real.pi * Complex.I) • radialMulD (fourierD T) :=
  signumFourierD_radialDerivD_radial hT hΓ

/-- **[Bra24b, Example 15]**: for `T = x`: `1 ∈ [x⁻¹Ex] = [−ω∂_rx]`, `F[1] = δ`, `ˢω ∈ [∂_rx]` and
`G[ˢω] = ξδ`. -/
theorem example_15 {m : ℕ} (hm : 0 < m) :
    oneD m ∈ divX (eulerD (vecMulD (oneD m))) ∧ fourierD (oneD m) = deltaD m ∧
      vee (oneD m) ∈ radialDerivD (vecMulD (oneD m)) ∧
      signumFourierD (vee (oneD m)) = vee (deltaD m) :=
  signumFourierD_radialDerivD_vecMulD_oneD hm

/-- **[Bra24b, Example 16]**: for `T = δ`: `−∂δ ∈ [x⁻¹Eδ] = [−ω∂_rδ]`, `F[−∂δ] = −2πiy`,
`ξF[−∂δ] = 2πiˢρ` and `G[∂_rδ] = 2πiˢρ`. -/
theorem example_16 {m : ℕ} (hm : 0 < m) :
    -diracD (deltaD m) ∈ divX (eulerD (deltaD m)) ∧
      fourierD (-diracD (deltaD m)) = -(2 * Real.pi * Complex.I) • vecMulD (oneD m) ∧
      vee (fourierD (-diracD (deltaD m))) = (2 * Real.pi * Complex.I) • signumT m 1 ∧
      signumFourierD (vee (-diracD (deltaD m))) = (2 * Real.pi * Complex.I) • signumT m 1 :=
  signumFourierD_radialDerivD_deltaD hm

/-- **[Bra24b, Example 17]**: for `T = T_λ`, `λ ≠ −m − 2ℓ, 2ℓ`: `−ω∂_rT_λ = −∂T_λ = −λU_{λ−1}`,
`F[−λU_{λ−1}] = iλπ^{−λ+1−m/2}Γ((λ + m)/2)/Γ((−λ + 2)/2) U_{−λ+1−m}`, its `ξ`-image
`2iπ^{−λ+1−m/2}Γ((λ + m)/2)/Γ(−λ/2) ˢT_{−λ+1−m}`, `λˢT_{λ−1} ∈ [∂_rT_λ]`, `G[λˢT_{λ−1}]` the same,
and `2πiρF[T_λ]` the same. -/
theorem example_17 {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    -diracD (distT m s) = -(s • distU m (s - 1)) ∧
      -(s • distU m (s - 1)) ∈ divX (eulerD (distT m s)) ∧
      fourierD (-(s • distU m (s - 1))) = (Complex.I * s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s + m) / 2) / Complex.Gamma ((-s + 2) / 2))) • distU m (-s + 1 - m) ∧
      vee (fourierD (-(s • distU m (s - 1)))) =
        (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s + 1 - m) ∧
      s • signumT m (s - 1) ∈ radialDerivD (distT m s) ∧
      signumFourierD (s • signumT m (s - 1)) =
        (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s + 1 - m) ∧
      (2 * Real.pi * Complex.I) • radialMulD (fourierD (distT m s)) =
        (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) * Complex.Gamma ((s + m) / 2) /
          Complex.Gamma (-s / 2))) • signumT m (-s + 1 - m) :=
  signumFourierD_radialDerivD_distT hm hs hs'

/-- **[Bra24b, Example 18]**: for `T = U_λ`: `−ω∂_rU_λ = λT_{λ−1}`,
`F[λT_{λ−1}] = λπ^{−λ+1−m/2}Γ((λ − 1 + m)/2)/Γ((−λ + 1)/2) T_{−λ+1−m}`, its `ξ`-image the same
multiple of `ˢU_{−λ+1−m}`, `λˢU_{λ−1} ∈ [∂_rU_λ]` and `G[λˢU_{λ−1}]` the same; and `2πiρF[U_λ]` is
`(λ + m − 1)/λ` times it, so not equal to it for `m ≠ 1`, `U_λ` not being radial. For
`λ ∉ {−m + 1 − n}`, `λ ≠ 2ℓ + 1`. -/
theorem example_18 {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1) (hs₁ : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1)
    (hs' : ∀ l : ℕ, s ≠ 2 * l + 1) :
    s • distT m (s - 1) ∈ divX (eulerD (distU m s)) ∧
      fourierD (s • distT m (s - 1)) = (s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s - 1 + m) / 2) / Complex.Gamma ((-s + 1) / 2))) • distT m (-s + 1 - m) ∧
      vee (fourierD (s • distT m (s - 1))) = (s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s - 1 + m) / 2) / Complex.Gamma ((-s + 1) / 2))) •
          signumU m (-s + 1 - m) ∧
      s • signumU m (s - 1) ∈ radialDerivD (distU m s) ∧
      signumFourierD (s • signumU m (s - 1)) = (s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s - 1 + m) / 2) / Complex.Gamma ((-s + 1) / 2))) •
          signumU m (-s + 1 - m) ∧
      (2 * Real.pi * Complex.I) • radialMulD (fourierD (distU m s)) =
        ((s + m - 1) * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) * Complex.Gamma ((s - 1 + m) / 2) /
          Complex.Gamma ((-s + 1) / 2))) • signumU m (-s + 1 - m) :=
  signumFourierD_radialDerivD_distU hm hs hs₁ hs'

/-- **[Bra24b, Proposition 4]**: `G[∂_ωT] = ∂_ξF[T]`, `∂_ωT = (ΓT)^∨`. -/
theorem proposition_4 {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (angularDerivD T) = angularDerivD (fourierD T) :=
  signumFourierD_angularDerivD hT

/-- **[Bra24b, Example 19]**: for `T = x`: `F[x] = −(1/2πi)∂δ`, `∂_ξF[x] = ((m − 1)/2πi)∂_ρδ`,
`ωx = −ˢr`, `G[−ˢr] = (1/2πi)∂_ρδ` and `−∂_ξξG[−ˢr] = ((m − 1)/2πi)∂_ρδ`. -/
theorem example_19 {m : ℕ} (hm : 0 < m) :
    fourierD (vecMulD (oneD m)) = -(1 / (2 * Real.pi * Complex.I)) • diracD (deltaD m) ∧
      angularDerivD (fourierD (vecMulD (oneD m))) ∈
        (((m : ℂ) - 1) / (2 * Real.pi * Complex.I)) • radialDerivD (deltaD m) ∧
      vee (vecMulD (oneD m)) = -signumT m 1 ∧
      signumFourierD (-signumT m 1) ∈ (1 / (2 * Real.pi * Complex.I)) • radialDerivD (deltaD m) ∧
      angularDerivD (wedge (signumFourierD (-signumT m 1))) ∈
        (((m : ℂ) - 1) / (2 * Real.pi * Complex.I)) • radialDerivD (deltaD m) :=
  signumFourierD_vecMulD_oneD hm

/-- **[Bra24b, Example 20]**: for `T = ω`: `F[ω] = −iΓ((m + 1)/2)/π^{(m+1)/2} U_{−m}`,
`∂_ξF[ω] = −i(1 − m)Γ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`, `ωω = −ˢ1`,
`G[−ˢ1] = iΓ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}` and
`−∂_ξξG[−ˢ1] = −i(1 − m)Γ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`. -/
theorem example_20 {m : ℕ} (hm : 0 < m) :
    fourierD (distU m 0) = (-Complex.I * hilbertConst (EuclideanSpace ℝ (Fin m))) • distU m (-m) ∧
      angularDerivD (fourierD (distU m 0)) =
        (-Complex.I * (1 - m) * hilbertConst (EuclideanSpace ℝ (Fin m))) • signumT m (-m) ∧
      vee (distU m 0) = -signumT m 0 ∧
      signumFourierD (-signumT m 0) =
        (Complex.I * hilbertConst (EuclideanSpace ℝ (Fin m))) • signumT m (-m) ∧
      angularDerivD (wedge (signumFourierD (-signumT m 0))) =
        (-Complex.I * (1 - m) * hilbertConst (EuclideanSpace ℝ (Fin m))) • signumT m (-m) :=
  signumFourierD_distU_zero hm

/-! ### §5: actions on signumdistributions -/

/-- **[Bra24b, §5]**: `G[x(ωT)] = −(1/2πi)DG[ωT]`. -/
theorem section_5 {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sVecMul (vee T)) =
      -(1 / (2 * Real.pi * Complex.I)) • sDirac (signumFourierD (vee T)) :=
  signumFourierD_sVecMul hT

/-- **[Bra24b, Proposition 5]**: `G[D(ωT)] = 2πi yG[ωT] = −2πiρF[T]`. -/
theorem proposition_5 {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sDirac (vee T)) =
        (2 * Real.pi * Complex.I) • sVecMul (signumFourierD (vee T)) ∧
      signumFourierD (sDirac (vee T)) = -(2 * Real.pi * Complex.I) • radialMulD (fourierD T) :=
  signumFourierD_sDirac hT

/-- **[Bra24b, Proposition 6 (i)]**: `G[r²ωT] = −(1/4π²)ZG[ωT] = −(1/4π²)ξΔF[T]`. -/
theorem proposition_6_i {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sNormSqMul (vee T)) =
        (-(1 / (4 * (Real.pi : ℂ) ^ 2))) • sLap (signumFourierD (vee T)) ∧
      signumFourierD (sNormSqMul (vee T)) =
        (-(1 / (4 * (Real.pi : ℂ) ^ 2))) • vee (lapD (fourierD T)) :=
  signumFourierD_sNormSqMul hT

/-- **[Bra24b, Proposition 6 (ii)]**: `G[EωT] = −(E + m)G[ωT] = −ξ(E + m)F[T]`. -/
theorem proposition_6_ii {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sEuler (vee T)) =
        -(sEuler (signumFourierD (vee T)) + (m : ℂ) • signumFourierD (vee T)) ∧
      signumFourierD (sEuler (vee T)) = -vee (eulerD (fourierD T) + (m : ℂ) • fourierD T) :=
  signumFourierD_sEuler hT

/-- **[Bra24b, Proposition 6 (iii)]**: `G[∂_ω²ωT] = ∂_ξ²G[ωT] = ξ∂_ξ²F[T]`. -/
theorem proposition_6_iii {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (angularDerivD (sAngularDeriv (vee T))) =
        angularDerivD (sAngularDeriv (signumFourierD (vee T))) ∧
      signumFourierD (angularDerivD (sAngularDeriv (vee T))) = vee (angularSqD (fourierD T)) :=
  signumFourierD_angularDerivD_sAngularDeriv hT

/-- **[Bra24b, Proposition 6 (iv)]**: `G[Z*ωT] = Z*G[ωT] = ξΔ*F[T]`, `Z* = Δ*^∨`. -/
theorem proposition_6_iv {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sZStar (vee T)) = sZStar (signumFourierD (vee T)) ∧
      signumFourierD (sZStar (vee T)) = vee (lapBeltramiD (fourierD T)) :=
  signumFourierD_sZStar hT

/-- **[Bra24b, Proposition 6 (v)]**: `G[Δ*ωT] = Δ*G[ωT] = ξZ*F[T]`, `Δ*` on signumdistributions
being `Z*^∨`. -/
theorem proposition_6_v {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sLapBeltrami (vee T)) = sLapBeltrami (signumFourierD (vee T)) ∧
      signumFourierD (sLapBeltrami (vee T)) = vee (zStarD (fourierD T)) :=
  signumFourierD_sLapBeltrami hT

/-- **[Bra24b, Proposition 6 (vi)]**, corrected: `G[ZωT] = −4π²ρ²G[ωT] = −4π²ρ²ξF[T]`. -/
theorem proposition_6_vi {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sLap (vee T)) =
        (-(4 * (Real.pi : ℂ) ^ 2)) • sNormSqMul (signumFourierD (vee T)) ∧
      signumFourierD (sLap (vee T)) =
        (-(4 * (Real.pi : ℂ) ^ 2)) • vee (normSqMulD (fourierD T)) :=
  signumFourierD_sLap hT

/-- **[Bra24b, Proposition 7]**: if `L` has Fourier symbol `L̃` on tempered distributions, its
signum-partner `L^∨ = ωL(−ω)` has signumFourier symbol `L̃^∨ = ξL̃(−ξ)`:
`G[L^∨ˢU] = L̃^∨G[ˢU]`. -/
theorem proposition_7 {m : ℕ} {L L' : CliffordDist m →ₗ[ℂ] CliffordDist m}
    (h : ∀ T, IsTemperedD T → fourierD (L T) = L' (fourierD T)) {U : CliffordSignum m}
    (hU : IsTemperedS U) :
    signumFourierD (signumPartner L U) = signumPartner L' (signumFourierD U) :=
  signumFourierD_signumPartner h hU


/-! ### §6: tempered signumdistributions -/

/-- **[Bra24b, Proposition 8], p. 18**: for a tempered signumdistribution `T^∨ = ωT` and all
`φ ∈ S(ℝ^m)`, `⟨G[ωT], ξφ⟩ = ⟨ωT, G⁻¹[ξφ]⟩`, where `G⁻¹[ξφ] = ωF⁻¹[φ]`. -/
theorem proposition_8 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (φ : 𝓢(V, ℂ)) :
    signumFourier (toSignumS T) (signumSchwartzEquiv V φ) =
      toSignumS T (signumSchwartzEquiv V (𝓕⁻ φ)) :=
  signumFourier_toSignumS_apply T φ

/-- **[Bra24b, Proposition 8], p. 18**: the inverse `G⁻¹` of the statement exists: the
signumFourier transform is one-to-one and onto on the tempered signumdistributions. -/
theorem proposition_8_inverse {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    Function.Bijective (signumFourier (V := V)) :=
  signumFourier_bijective


/-- **[Bra24b, Definition 5]**, on associated signumdistributions. -/
theorem definition_5 {m : ℕ} (S T W : CliffordDist m) :
    (IsSConvolutionL (vee S) T (vee W) ↔ IsConvolutionD S T W) ∧
      (IsSConvolutionR S (vee T) (vee W) ↔ IsConvolutionD S T W) ∧
      (IsSConvolutionLR (vee S) (vee T) (-W) ↔ IsConvolutionD S T W) :=
  isSConvolution_vee_iff S T W

/-- **[Bra24b, Example 21]**: `(ωδ) ∗ T = ω(δ ∗ T) = ωT = δ ∗ (ωT)` and `(ωδ) ∗ (ωT) = −T`. -/
theorem example_21 {m : ℕ} {T : CliffordDist m} (hT : IsTemperedD T) :
    IsConvolutionD (deltaD m) T T ∧ IsSConvolutionL (vee (deltaD m)) T (vee T) ∧
      IsSConvolutionR (deltaD m) (vee T) (vee T) ∧
      IsSConvolutionLR (vee (deltaD m)) (vee T) (-T) :=
  isSConvolution_vee_deltaD hT

/-- **[Bra24b, Example 22]**: `ωH = Γ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`, and
`(ωH) ∗ T = ω(H ∗ T) = H ∗ (ωT)`: `(H, H)` is a signum-pair. -/
theorem example_22 {m : ℕ} (T W : CliffordDist m) :
    vee (hilbertKernelD m) = hilbertConst (EuclideanSpace ℝ (Fin m)) • signumT m (-m) ∧
      (IsConvolutionD (hilbertKernelD m) T W ↔
        IsSConvolutionL (vee (hilbertKernelD m)) T (vee W)) ∧
      (IsConvolutionD (hilbertKernelD m) T W ↔
        IsSConvolutionR (hilbertKernelD m) (vee T) (vee W)) :=
  isSConvolution_vee_hilbertKernelD T W

/-- **[Bra24b, Definition 6]**, on associated signumdistributions. -/
theorem definition_6 {m : ℕ} (U V W : CliffordDist m) :
    (IsSProductL (vee U) V (vee W) ↔ IsProductD U V W) ∧
      (IsSProductR U (vee V) (vee W) ↔ IsProductD U V W) ∧
      (IsSProductLR (vee U) (vee V) (-W) ↔ IsProductD U V W) :=
  isSProduct_vee_iff U V W

/-- **[Bra24b, Example 23]**: `ˢξ · V = ξV`, `ˢξ = 1^∨`, for tempered `V`. -/
theorem example_23 {m : ℕ} {V : CliffordDist m} (hV : IsTemperedD V) :
    IsSProductL (vee (oneD m)) V (vee V) :=
  isSProductL_vee_oneD hV

/-- **[Bra24b, Example 24]**: `F⁻¹[−ξ] = iH`, `ˢ1 · V = −ξ(ξ · V)` (when `ξ · V` exists),
`ˢ1 · ξ = ˢξ` and `ˢ1 · 1 = ˢ1`, `ˢ1 = ˢT_0 = (−ξ)^∨`. -/
theorem example_24 {m : ℕ} (hm : 0 < m) :
    fourierInvD (-distU m 0) = Complex.I • hilbertKernelD m ∧
      (∀ V P : CliffordDist m, IsProductD (distU m 0) V P →
        IsSProductL (signumT m 0) V (-vee P)) ∧
      IsSProductL (signumT m 0) (distU m 0) (vee (oneD m)) ∧
      IsSProductL (signumT m 0) (oneD m) (signumT m 0) :=
  isSProductL_signumT_zero hm

/-- **[Bra24b, Example 25]**: `ˢρ · ξ = ˢy`, `ˢρ = (−y)^∨ = ˢT_1`, `ˢy = ρ^∨ = ˢU_1`. -/
theorem example_25 {m : ℕ} (hm : 0 < m) :
    IsSProductL (signumT m 1) (distU m 0) (signumU m 1) :=
  isSProductL_signumT_one_distU_zero hm

/-- **[Bra24b, Proposition 9 (i)]**: for a genuine `S ∗ T = W`:
`G[(ωS) ∗ T] = G[S ∗ (ωT)] = G[ω(S ∗ T)] = G[ωS] · F[T] = F[S] · G[ωT]`. -/
theorem proposition_9_i {m : ℕ} {S T W : CliffordDist m} (h : IsConvolutionD S T W) :
    IsSConvolutionL (vee S) T (vee W) ∧ IsSConvolutionR S (vee T) (vee W) ∧
      signumFourierD (vee W) = vee (fourierD W) ∧
      IsSProductL (signumFourierD (vee S)) (fourierD T) (signumFourierD (vee W)) ∧
      IsSProductR (fourierD S) (signumFourierD (vee T)) (signumFourierD (vee W)) :=
  signumFourierD_isConvolutionD h

/-- **[Bra24b, Proposition 9 (ii)]**: `F[(ωS) ∗ (ωT)] = −F[S] · F[T]`. -/
theorem proposition_9_ii {m : ℕ} {S T V : CliffordDist m}
    (h : IsSConvolutionLR (vee S) (vee T) V) :
    IsProductD (fourierD S) (fourierD T) (-fourierD V) :=
  fourierD_isSConvolutionLR h


/-! ### §7: the Hilbert transform -/

/-- **[Bra24b, (8)]**: `F[H[T]] = F[H] · F[T] = iξ · F[T]`. -/
theorem equation_8 {m : ℕ} (hm : 0 < m) (T W : CliffordDist m) :
    IsHilbertD T W ↔
      IsTemperedD T ∧ IsTemperedD W ∧
        IsProductD (Complex.I • distU m 0) (fourierD T) (fourierD W) :=
  isHilbertD_iff hm T W

/-- **[Bra24b, §7]: `H[H[T]] = T`**, for `T` whose Fourier transform is a function. -/
theorem section_7_involutive {m : ℕ} (hm : 0 < m) {T W W' : CliffordDist m}
    {t : (EuclideanSpace ℝ (Fin m)) → ComplexClifford m} (hF : IsFunctionD (fourierD T) t)
    (h : IsHilbertD T W)
    (h' : IsHilbertD W W') : W' = T :=
  IsHilbertD.involutive hm hF h h'

/-- **[Bra24b, §7]**: `H[δ] = H`. -/
theorem section_7_delta {m : ℕ} (hm : 0 < m) : IsHilbertD (deltaD m) (hilbertKernelD m) :=
  isHilbertD_deltaD hm

/-- **[Bra24b, §7]**: `H[∂δ] = H ∗ ∂δ = H∂ = −Γ((m + 1)/2)/π^{(m+1)/2} T_{−m−1}`, with
`F[H[∂δ]] = F[H] · F[∂δ] = iξ · 2πiy = 2πρ`: the Fourier symbol of `H∂ = ∂H` is `2πρ`. -/
theorem section_7_dirac_delta {m : ℕ} (hm : 0 < m) :
    IsHilbertD (diracD (deltaD m)) ((-hilbertConst (EuclideanSpace ℝ (Fin m))) • distT m (-m - 1)) ∧
      diracD (hilbertKernelD m) = (-hilbertConst (EuclideanSpace ℝ (Fin m))) • distT m (-m - 1) ∧
      rightDiracD (hilbertKernelD m) =
        (-hilbertConst (EuclideanSpace ℝ (Fin m))) • distT m (-m - 1) ∧
      fourierD ((-hilbertConst (EuclideanSpace ℝ (Fin m))) • distT m (-m - 1)) =
        (2 * Real.pi : ℂ) • distT m 1 ∧
      IsProductD (Complex.I • distU m 0) ((2 * Real.pi * Complex.I) • vecMulD (oneD m))
        ((2 * Real.pi : ℂ) • distT m 1) ∧
      IsProductD (distU m 0) (vecMulD (oneD m)) (-distT m 1) :=
  isHilbertD_diracD_deltaD hm

/-- **[Bra24b, §7]: `H[∂T] = ∂H[T]`**, for `T` whose Fourier transform is a function. -/
theorem section_7_dirac_commute {m : ℕ} (hm : 0 < m) {T W : CliffordDist m}
    {t : (EuclideanSpace ℝ (Fin m)) → ComplexClifford m}
    (hF : IsFunctionD (fourierD T) t) (h : IsHilbertD T W) :
    IsHilbertD (diracD T) (diracD W) :=
  IsHilbertD.diracD hm hF h

/-- **[Bra24b, Definition 8], p. 21**: `H[ˢU] = ωH[(−ω)ˢU]`; on associated signumdistributions,
`H[ωT] = ωH[T]`. -/
theorem definition_8 {m : ℕ} (T W : CliffordDist m) :
    IsHilbertS (vee T) (vee W) ↔ IsHilbertD T W :=
  isHilbertS_vee_iff T W

/-- **[Bra24b, Example 26]**: `H[ωδ] = ωH[δ] = ωH = Γ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`,
`G[ωH] = ξF[H] = ξiξ = (−i)ˢ1`, and for `H[T] = W`, `G[H[ωT]] = (−i)ˢ1 · F[T] = iξ · (ξF[T])`. -/
theorem example_26 {m : ℕ} (hm : 0 < m) :
    IsHilbertS (vee (deltaD m)) (vee (hilbertKernelD m)) ∧
      vee (hilbertKernelD m) = hilbertConst (EuclideanSpace ℝ (Fin m)) • signumT m (-m) ∧
      signumFourierD (vee (hilbertKernelD m)) = (-Complex.I) • signumT m 0 ∧
      ∀ T W : CliffordDist m, IsHilbertD T W →
        IsHilbertS (vee T) (vee W) ∧
        IsSProductL ((-Complex.I) • signumT m 0) (fourierD T) (signumFourierD (vee W)) ∧
        IsSProductR (Complex.I • distU m 0) (signumFourierD (vee T)) (signumFourierD (vee W)) :=
  isHilbertS_vee_deltaD hm

/-- **[Bra24b, Example 27]**: `ξ · 1 = ξ`, `ξ · ˢξ = −ˢ1`, `ξξ = −ˢ1`, and the diagram of `δ`:
`F[δ] = 1`, `H[δ] = H`, `iξ · 1 = iξ`, `G[ωδ] = ˢξ`, `iξ · ˢξ = (−i)ˢ1 = G[ωH]`. -/
theorem example_27 {m : ℕ} (hm : 0 < m) :
    IsProductD (distU m 0) (oneD m) (distU m 0) ∧
      IsSProductR (distU m 0) (vee (oneD m)) (-signumT m 0) ∧
      vee (distU m 0) = -signumT m 0 ∧
      fourierD (deltaD m) = oneD m ∧ IsHilbertD (deltaD m) (hilbertKernelD m) ∧
      IsProductD (Complex.I • distU m 0) (oneD m) (Complex.I • distU m 0) ∧
      signumFourierD (vee (deltaD m)) = vee (oneD m) ∧
      IsSProductR (Complex.I • distU m 0) (vee (oneD m)) ((-Complex.I) • signumT m 0) ∧
      signumFourierD (vee (hilbertKernelD m)) = (-Complex.I) • signumT m 0 :=
  hilbert_diagram_deltaD hm

/-- **[Bra24b, Example 28]**: the diagram of `H`: `H[H] = δ`, `F[H] = iξ`, `iξ · iξ = 1`,
`iξ · (−i)ˢ1 = ˢξ`. -/
theorem example_28 {m : ℕ} (hm : 0 < m) :
    IsHilbertD (hilbertKernelD m) (deltaD m) ∧
      fourierD (hilbertKernelD m) = Complex.I • distU m 0 ∧
      IsProductD (Complex.I • distU m 0) (Complex.I • distU m 0) (oneD m) ∧
      IsSProductR (Complex.I • distU m 0) ((-Complex.I) • signumT m 0) (vee (oneD m)) :=
  hilbert_diagram_hilbertKernelD hm

/-- **[Bra24b, Example 29]**: the diagram of `∂δ`: `ξ · y = −ρ`, `ξ · ˢρ = ˢy`, `F[∂δ] = 2πiy`,
`H[∂δ] = ∂H = −(2/a_{m+1})T_{−m−1}`, `iξ · 2πiy = 2πρ`, `G[−∂_rδ] = −2πiˢρ`,
`ω∂H = −(2/a_{m+1})ˢU_{−m−1}`, `G[ω∂H] = 2πˢy`, `iξ · (−2πiˢρ) = 2πˢy`; and the direct computation
`G[−(2/a_{m+1})ˢU_{−m−1}] = −(2/a_{m+1})π^{m/2+1}Γ(−1/2)/Γ((m + 1)/2) ˢU_1 = 2πˢU_1`. -/
theorem example_29 {m : ℕ} (hm : 0 < m) :
    IsProductD (distU m 0) (vecMulD (oneD m)) (-distT m 1) ∧
      IsSProductR (distU m 0) (signumT m 1) (signumU m 1) ∧
      fourierD (diracD (deltaD m)) = (2 * Real.pi * Complex.I) • vecMulD (oneD m) ∧
      IsHilbertD (diracD (deltaD m)) (diracD (hilbertKernelD m)) ∧
      diracD (hilbertKernelD m) = (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distT m (-m - 1) ∧
      IsProductD (Complex.I • distU m 0) ((2 * Real.pi * Complex.I) • vecMulD (oneD m))
        ((2 * Real.pi : ℂ) • distT m 1) ∧
      signumFourierD (-vee (-diracD (deltaD m))) = (-(2 * Real.pi * Complex.I)) • signumT m 1 ∧
      vee (diracD (hilbertKernelD m)) =
        (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • signumU m (-m - 1) ∧
      signumFourierD (vee (diracD (hilbertKernelD m))) = (2 * Real.pi : ℂ) • signumU m 1 ∧
      IsSProductR (Complex.I • distU m 0) ((-(2 * Real.pi * Complex.I)) • signumT m 1)
        ((2 * Real.pi : ℂ) • signumU m 1) ∧
      signumFourierD ((-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • signumU m (-m - 1)) =
        (-((2 / sphereArea (m + 1) : ℝ) : ℂ) * ((Real.pi : ℂ) ^ ((m : ℂ) / 2 + 1) *
          Complex.Gamma (-1 / 2) / Complex.Gamma (((m : ℂ) + 1) / 2))) • signumU m 1 ∧
      -((2 / sphereArea (m + 1) : ℝ) : ℂ) * ((Real.pi : ℂ) ^ ((m : ℂ) / 2 + 1) *
          Complex.Gamma (-1 / 2) / Complex.Gamma (((m : ℂ) + 1) / 2)) = 2 * Real.pi :=
  hilbert_diagram_diracD_deltaD hm

/-- **[Bra24b, §7], the diagram of p. 24**, for `T` whose Fourier transform is a function and
`H[T] = W`: `F[H[T]] = iξ · F[T]`, `G[ωT] = ξF[T]`, `G[H[ωT]] = (−i)ˢ1 · F[T]`,
`F[∂T] = 2πiyF[T]`, `H[∂T] = ∂H[T] = H∂ ∗ T` (the operator `(−Δ)^{1/2}`), `F[∂H[T]] = 2πρ · F[T]`,
`G[ω∂T] = −2πiˢρ · F[T]` and `G[ω∂H[T]] = 2πˢy · F[T]`. -/
theorem section_7_diagram {m : ℕ} (hm : 0 < m) {T W : CliffordDist m}
    {t : (EuclideanSpace ℝ (Fin m)) → ComplexClifford m}
    (hF : IsFunctionD (fourierD T) t) (h : IsHilbertD T W) :
    IsProductD (Complex.I • distU m 0) (fourierD T) (fourierD W) ∧
      signumFourierD (vee T) = vee (fourierD T) ∧
      IsSProductL ((-Complex.I) • signumT m 0) (fourierD T) (signumFourierD (vee W)) ∧
      fourierD (diracD T) = (2 * Real.pi * Complex.I) • vecMulD (fourierD T) ∧
      IsHilbertD (diracD T) (diracD W) ∧
      IsConvolutionD ((-hilbertConst (EuclideanSpace ℝ (Fin m))) • distT m (-m - 1)) T (diracD W) ∧
      IsProductD ((2 * Real.pi : ℂ) • distT m 1) (fourierD T) (fourierD (diracD W)) ∧
      IsSProductL ((-(2 * Real.pi * Complex.I)) • signumT m 1) (fourierD T)
        (signumFourierD (vee (diracD T))) ∧
      IsSProductL ((2 * Real.pi : ℂ) • signumU m 1) (fourierD T)
        (signumFourierD (vee (diracD W))) :=
  hilbert_diagram hm hF h

/-! ### Errata: the printed forms that fail -/

/-- **[Bra24b, Example 1], pp. 6–7**, as printed: for `−m < λ < 0`,
`F[∂T_λ] = F[λU_{λ−1}] = λ(−i)π^{−λ+1−m/2} Γ((λ+m)/2)/Γ((−λ+2)/2) U_{−λ+1−m}
= 2(−i)π^{−λ+1−m/2} Γ((λ+m)/2)/Γ(−λ/2) U_{−λ+1−m}` and
`2πi y F(T_λ) = 2πi y π^{−λ−m/2} Γ((λ+m)/2)/Γ(−λ/2) T_{−λ−m}
= −2iπ^{−λ+1−m/2} Γ((λ+m)/2)/Γ(−λ/2) U_{−λ+1−m}` fail in their last equalities: in a coordinate
`j`, `⟨yⱼT, φ⟩ = ⟨T, xⱼφ⟩`, both differ on some test function `φ`. -/
theorem example_1_printed {m : ℕ} {l : ℝ} (hl : l < 0) (hlm : -(m : ℝ) < l) :
    ∃ (j : Fin m) (φ : EuclideanPoint m → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      HasCompactSupport φ ∧
      (l : ℂ) * (-Complex.I) * ((Real.pi ^ (-l + 1 - m / 2) * Real.Gamma ((l + m) / 2) /
          Real.Gamma ((-l + 2) / 2) : ℝ) : ℂ) * (radialFinitePartCoord m j (-l + 1 - m) φ : ℂ) ≠
        2 * (-Complex.I) * ((Real.pi ^ (-l + 1 - m / 2) * Real.Gamma ((l + m) / 2) /
          Real.Gamma (-l / 2) : ℝ) : ℂ) * (radialFinitePartCoord m j (-l + 1 - m) φ : ℂ) ∧
      2 * (Real.pi : ℂ) * Complex.I * ((Real.pi ^ (-l - m / 2) * Real.Gamma ((l + m) / 2) /
          Real.Gamma (-l / 2) : ℝ) : ℂ) * (radialFinitePart m (-l - m) (fun x => x j * φ x) : ℂ) ≠
        -2 * Complex.I * ((Real.pi ^ (-l + 1 - m / 2) * Real.Gamma ((l + m) / 2) /
          Real.Gamma (-l / 2) : ℝ) : ℂ) * (radialFinitePartCoord m j (-l + 1 - m) φ : ℂ) :=
  exists_radialFinitePartCoord_ne_printedFourierDirac hl hlm

/-- **[Bra24b, Proposition 3], p. 13**, as printed: `G[∂_rT] = ξF[S] + ξc` for one `S` with `xS =
ET` and the constants `c` fails for `m ≥ 2`: the class `G[∂_rT]` contains an element of the form
`ξF[S] + ξc` for no `c` (the printed proof's `[x⁻¹ET] = S + δc` is [Bra24a, Lemma 1], refuted
there). -/
theorem proposition_3_printed {m : ℕ} (hm : 2 ≤ m) {T S : CliffordDist m}
    (hS : S ∈ divX (eulerD T)) (hSt : IsTemperedD S) :
    ∃ R ∈ radialDerivD T, IsTemperedS R ∧
      ∀ c : ComplexClifford m, signumFourierD R ≠ vee (fourierD S) + vee (lmulD c (oneD m)) :=
  exists_mem_radialDerivD_signumFourierD_ne hm hS hSt

/-- **[Bra24b, Proposition 6 (vi)], p. 17**, as printed: `G[Z_xωT] = −4πρ²G[ωT]` fails (at `T = δ`);
the factor is `−4π²ρ²` (`proposition_6_vi`). -/
theorem proposition_6_vi_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ T : CliffordDist m, IsTemperedD T →
      signumFourierD (sLap (vee T)) =
        (-(4 * (Real.pi : ℂ))) • sNormSqMul (signumFourierD (vee T)) :=
  not_forall_signumFourierD_sLap_printed hm

/-- **[Bra24b, §7], pp. 23–24**, as printed: `H∂ ∗ T = (−Δ)^{−1/2}[T]` fails: `H∂ ∗ H∂` would then
be a fundamental solution of `−Δ`, while `H∂ ∗ H∂ = −Δδ`; `H∂` is the kernel of `(−Δ)^{1/2}` (p. 6,
`section_2_iv`). -/
theorem section_7_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∃ W : CliffordDist m,
      IsConvolutionD ((-hilbertConst (EuclideanSpace ℝ (Fin m))) • distT m (-m - 1))
      ((-hilbertConst (EuclideanSpace ℝ (Fin m))) • distT m (-m - 1)) W ∧ -lapD W = deltaD m :=
  not_exists_isConvolutionD_hilbertDirac_inv_printed hm

/-- **[Bra24b, §7], p. 24**, as printed: the arrow `2πρ · F[T] ← iξ· − 2πyF[T]` fails already at `T
= δ`: `iξ · 2πy ≠ 2πρ` (`iξ · 2πiy = 2πρ`, `example_29`). -/
theorem section_7_diagram_printed {m : ℕ} (hm : 0 < m) :
    ¬ IsProductD (Complex.I • distU m 0) ((2 * Real.pi : ℂ) • vecMulD (oneD m))
      ((2 * Real.pi : ℂ) • distT m 1) :=
  not_isProductD_I_distU_zero_two_pi_vecMulD_printed hm

end CliffordAnalysis.Bra24b

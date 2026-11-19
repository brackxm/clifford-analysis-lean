/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.Signum
public import ClassicalAnalysis.Fourier.SignumFourier
public import CliffordAnalysis.Spherical.FinitePartRadialDirac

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

Where the formal statement departs from the manuscript:

* distributions and signumdistributions are linear functionals without topology: the manuscript's
  topology on `Ω` through the spaces `V`, `W` of p. 2 and Lemma 1 is not built, so Definition 1 is
  the type `SignumDistribution m`; in §1 they are real-valued, as the manuscript's scalar-valued
  `T`; from §2 on complex-valued, on `𝓢(V, ℂ)`, and `ωφ` is represented by the functional
  `v ↦ φ(x)⟨ω(x), v⟩`;
* `λ` is real, the manuscript's complex `λ`;
* (i) and (ii) of p. 6 are stated on test functions: (i) as `⟨T_{2−m}, Δφ⟩ = (2 − m) a_m φ(0)`,
  `Δ` being `hessianTrace`; (ii) in coordinates, `∂ⱼφ` being `coordDeriv j φ` and
  `⟨∂U, φ⟩ = −∑ⱼ eⱼ ⟨U, ∂ⱼφ⟩`: its scalar part `∑ⱼ ⟨U_{1−m}, ∂ⱼφ⟩ⱼ = −a_m φ(0)` and its bivector
  part `⟨U_{1−m}, ∂ⱼφ⟩ₖ = ⟨U_{1−m}, ∂ₖφ⟩ⱼ`;
* (3), (4) and the Fourier symbols (i)–(iii) of pp. 4–5 are stated for Schwartz functions
  `f ∈ 𝓢(ℝ^m, ℂ)`, the manuscript's functions "with the necessary smoothness": (3), (4) and (ii) on
  `EuclideanSpace ℝ (Fin m)`, at each point `y`, `∂_{x_j} f` being the derivative `∂_{eⱼ} f` along
  `eⱼ = EuclideanSpace.single j 1` and `xⱼ f` the Schwartz function
  `SchwartzMap.smulLeftCLM ℂ (· j) f`; (i) and (iii) on `𝓢(V, ℂ)`, `E_x f(x)` being `∂f(x)[x]`;
  the bivector `Γ_x = −∑_{j<k} eⱼeₖ L_{jk}` of (ii) in its components, the angular momenta
  `L_{jk} = xⱼ∂_{x_k} − x_k∂_{x_j}`;
* the Fourier image `F[T_λ]` of p. 6 and Example 9 are stated on the strip `−d < λ < 0` only, where
  `T_λ` is the function `|x|^λ`;
* Proposition 8 is stated with `G⁻¹[ξφ] = ωF⁻¹[φ]`, as the manuscript's proof computes it, `G`
  acting on functionals and not on test functions; that `G` has an inverse is stated with it;
* not restated, because the library cannot yet express them in the manuscript's terms: Lemma 1
  (p. 2), which needs the test functions `D(R × S^{m−1})` and the spaces `V`, `W` (the library has
  the direction from `D(ℝ^m)` to `V` only); the formulæ (5) and (6), which need Clifford-valued
  Schwartz functions with complex scalars; the Fourier symbol (iv) of the Laplace–Beltrami operator
  `Δ*_x = (m − 2)Γ_x − Γ_x²`, which the library does not define; (iii) and (iv) of p. 6, on the
  Hilbert kernel `H` and the Hilbert–Dirac operator, and Examples 3–4, which need convolutions and
  products of distributions; `F[U_λ]` (p. 6) and Examples 1–2 (of Example 1 only its printed form,
  in *Errata*), which need `U_λ` as a tempered functional, and `F[T_λ]` off the strip
  `−m < λ < 0`, which needs the finite parts `Fp r^λ` on `𝓢`; and the statements of §§3–7 beyond
  those above (Examples 5–8 and 10–29, the products and convolutions of pp. 7–8, (7) `H ∗ H = δ`,
  Propositions 2–7 and 9, Definitions 5–8 and the Hilbert transform of §7), which need the actions
  of `r`, `x`, `∂_r`, `∂_ω`, `D_x` and the Laplace operators on signumdistributions, `F[δ] = 1`,
  `F[1] = δ` on `𝓢(V, ℂ)`, and the convolutions and products of §6.

The section *Errata* states, for the manuscript's errors that the library refutes, the printed form
and its failure, each proved by one declaration (`decisions.md` D25); the README's errors found in
the sources lists them with the corrected forms.  Example 1 is stated there on `D(ℝ^m)`, its
`U_{−λ+1−m}` and `T_{−λ−m}` through Definition 2 in coordinates, `yⱼT` acting by
`⟨yⱼT, φ⟩ = ⟨T, xⱼφ⟩`.

This file is [Bra24b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped Distributions SchwartzMap FourierTransform LineDeriv Laplacian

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

end CliffordAnalysis.Bra24b

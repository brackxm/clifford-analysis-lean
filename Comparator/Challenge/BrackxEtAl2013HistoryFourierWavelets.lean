/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Fourier.QuaternionFourierForms
public import CliffordAnalysis.Euclidean.SignatureSplit
public import CliffordAnalysis.Transform.CliffordProductKernel
public import CliffordAnalysis.Transform.FourierRight
public import CliffordAnalysis.Transform.FractionalCliffordFourier
public import CliffordAnalysis.Transform.EvenCliffordFourierSchwartz
public import CliffordAnalysis.Spherical.Spin.PinSurjective

/-!
# The comparator challenge: [BHS13]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2013HistoryFourierWavelets.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Real

open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BHS13

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₂" => CliffordCoordVec 2

/-! ## §1.1: quaternion Fourier transforms -/

/-- **[BHS13, (1.1)]**, p. 2: Ernst and Delsuc's transform `F(ω) = ∫∫ f(t) e^{iω₁t₁} e^{jω₂t₂} dt`. -/
theorem equation_1_1 (f : ℝ × ℝ → Quaternion ℝ) (ω : ℝ × ℝ) :
    quatFourierErnst f ω = ∫ t : ℝ × ℝ, f t * quatExpI (ω.1 * t.1) * quatExpJ (ω.2 * t.2) := sorry

/-- **[BHS13, §1.1]**, p. 2: "the exponentials … do not commute (with each other, or with the
'signal' function `f`)". -/
theorem section_1_1_noncommuting :
    quatExpI (π / 2) * quatExpJ (π / 2) ≠ quatExpJ (π / 2) * quatExpI (π / 2) ∧
      quatExpI (π / 2) * ⟨0, 0, 1, 0⟩ ≠ (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * quatExpI (π / 2) := sorry

/-- **[BHS13, (1.2)]**, p. 2: Ell's two-sided transform `F(ω) = ∫∫ e^{iω₁t₁} f(t) e^{jω₂t₂} dt`. -/
theorem equation_1_2 (f : ℝ × ℝ → Quaternion ℝ) (ω : ℝ × ℝ) :
    quatFourierEll f ω = ∫ t : ℝ × ℝ, quatExpI (ω.1 * t.1) * f t * quatExpJ (ω.2 * t.2) := sorry

/-- **[BHS13, §1.1]**, p. 2: for complex signals (NMR) the quaternion aspect only separates the two
dimensions: the forms (1.1) and (1.2) agree. -/
theorem section_1_1_complex_signals (g : ℝ × ℝ → ℂ) (ω : ℝ × ℝ) :
    quatFourierErnst (fun t => Quaternion.ofComplex (g t)) ω =
      quatFourierEll (fun t => Quaternion.ofComplex (g t)) ω := sorry

/-- **[BHS13, §1.1]**, p. 2: Ell's formulation, "with trivial changes", is Bülow's (2.9):
`F(ω) = F^q[f](−ω/(2π))`. -/
theorem section_1_1_bulow (f : ℝ × ℝ → Quaternion ℝ) (ω : ℝ × ℝ) :
    quatFourierEll f ω = quatFourier f (-ω.1 / (2 * π), -ω.2 / (2 * π)) := sorry

/-- **[BHS13, §1.1]**, p. 2: a unit quaternion `μ` with zero scalar part is a root of `−1`, and
`e^{μθ} = cos θ + μ sin θ`. -/
theorem section_1_1_root {μ : Quaternion ℝ} (hμ : μ.re = 0) (h1 : ‖μ‖ = 1) (θ : ℝ) :
    μ * μ = -1 ∧ quatExp μ θ = NormedSpace.exp (θ • μ) := sorry

/-- **[BHS13, (1.3)]**, p. 3: Sangwine and Ell's `F(ω) = ∫∫ e^{μ(ω₁t₁ + ω₂t₂)} f(t) dt`. -/
theorem equation_1_3 (μ : Quaternion ℝ) (f : ℝ × ℝ → Quaternion ℝ) (ω : ℝ × ℝ) :
    quatFourierSangwineEll μ f ω = ∫ t : ℝ × ℝ, quatExp μ (ω.1 * t.1 + ω.2 * t.2) * f t := sorry

/-- **[BHS13, (1.4)]**, p. 3: the transform of a one-dimensional signal `F(ω) = ∫ e^{μωt} f(t) dt`. -/
theorem equation_1_4 (μ : Quaternion ℝ) (f : ℝ → Quaternion ℝ) (ω : ℝ) :
    quatFourierLine μ f ω = ∫ t : ℝ, quatExp μ (ω * t) * f t := sorry

/-- **[BHS13, (1.4)]**, p. 3: "such a transform makes sense only if the signal function has
quaternion values": with `μ = i`, on a complex signal it is the classical `∫ e^{iωt} g(t) dt`. -/
theorem equation_1_4_complex {g : ℝ → ℂ} (hg : Integrable g) (ω : ℝ) :
    quatFourierLine ⟨0, 1, 0, 0⟩ (fun t => Quaternion.ofComplex (g t)) ω =
      Quaternion.ofComplex (∫ t, Complex.exp ((ω * t : ℝ) * Complex.I) * g t) := sorry

/-! ## §1.2: splitting quaternions -/

/-- **[BHS13, (1.5)]**, p. 3: Hitzer's split `q± = ½(q ± iqj)`, `q = q₊ + q₋`, with
`q₊ = ½(q₀ + q₃)(1 + k) + ½(q₁ − q₂)(i − j)` and `q₋ = ½(q₀ − q₃)(1 − k) + ½(q₁ + q₂)(i + j)`. -/
theorem equation_1_5 (q : Quaternion ℝ) :
    quatSplitPlus q + quatSplitMinus q = q ∧
      quatSplitPlus q = ⟨(q.re + q.imK) / 2, (q.imI - q.imJ) / 2, (q.imJ - q.imI) / 2,
        (q.re + q.imK) / 2⟩ ∧
      quatSplitMinus q = ⟨(q.re - q.imK) / 2, (q.imI + q.imJ) / 2, (q.imI + q.imJ) / 2,
        (q.imK - q.re) / 2⟩ := sorry

/-- **[BHS13, (1.5)]**, p. 3: `iq±j = ±q±`, and the split is orthogonal, `|q|² = |q₊|² + |q₋|²`. -/
theorem equation_1_5_orthogonal (q : Quaternion ℝ) :
    (⟨0, 1, 0, 0⟩ * quatSplitPlus q * ⟨0, 0, 1, 0⟩ = quatSplitPlus q ∧
      ⟨0, 1, 0, 0⟩ * quatSplitMinus q * ⟨0, 0, 1, 0⟩ = -quatSplitMinus q) ∧
    inner ℝ (quatSplitPlus q) (quatSplitMinus q) = 0 ∧
      ‖q‖ ^ 2 = ‖quatSplitPlus q‖ ^ 2 + ‖quatSplitMinus q‖ ^ 2 := sorry

/-! ## §2.1: square roots of `−1` and Clifford–Fourier transforms -/

/-- **[BHS13, (2.1)]**, p. 4: the trivector `i₃ = e₁e₂e₃` of `Cℓ_{3,0}` satisfies `i₃² = −1` and is
central. -/
theorem equation_2_1 :
    sigPseudoscalar 3 0 * sigPseudoscalar 3 0 = -1 ∧
      sigPseudoscalar 3 0 ∈ Subalgebra.center ℝ (SigCliffordAlgebra 3 0) := sorry

/-- **[BHS13, (2.2), (2.3)]**, p. 4: the pseudoscalar `i₂ = e₁e₂` of `Cℓ_{2,0}` satisfies `i₂² = −1`. -/
theorem equation_2_2 : sigPseudoscalar 2 0 * sigPseudoscalar 2 0 = -1 := sorry

/-- **[BHS13, (2.4), (2.5)]**, p. 5: Ebling and Scheuermann's transform with the kernel
`exp(−e₁e₂(ω₁x₁ + ω₂x₂))`. -/
theorem equation_2_4 (f : E2 → ℂ₂) (y : E2) :
    eblingScheuermannFourier f y = ∫ x, cliffordMulC (planeExp (-⟪x, y⟫)) (f x) := sorry

/-- **[BHS13, (2.7)]**, p. 5: for `n ≡ 3 (mod 4)` the pseudoscalar `iₙ = e₁ ⋯ eₙ` of `Cℓ_{n,0}`
squares to `−1` and is central. -/
theorem equation_2_7 {n : ℕ} (hn : n % 4 = 3) :
    sigPseudoscalar n 0 * sigPseudoscalar n 0 = -1 ∧
      sigPseudoscalar n 0 ∈ Subalgebra.center ℝ (SigCliffordAlgebra n 0) := sorry

/-- **[BHS13, (2.8)]**, p. 5: for `n ≡ 2 (mod 4)` the pseudoscalar squares to `−1`, "but it ceases to
be central". -/
theorem equation_2_8 {n : ℕ} (hn : n % 4 = 2) :
    sigPseudoscalar n 0 * sigPseudoscalar n 0 = -1 ∧
      sigPseudoscalar n 0 ∉ Subalgebra.center ℝ (SigCliffordAlgebra n 0) := sorry

/-- **[BHS13, §2.1]**, pp. 5–6: of the pseudoscalars of `Cℓ_{n,0}`, exactly those with
`n ≡ 2, 3 (mod 4)` are square roots of `−1`. -/
theorem section_2_1_square_roots (n : ℕ) :
    sigPseudoscalar n 0 * sigPseudoscalar n 0 = -1 ↔ n % 4 = 2 ∨ n % 4 = 3 := sorry

/-! ## §2.2: the Clifford–Fourier transform in the light of Clifford analysis -/

/-- **[BHS13, (2.9)]**, p. 7: Bülow and Sommer's quaternionic Fourier transform
`F^q[f](u) = ∫ exp(−2πiu₁x₁) f(x) exp(−2πju₂x₂) dx`. -/
theorem equation_2_9 (f : ℝ × ℝ → Quaternion ℝ) (u : ℝ × ℝ) :
    quatFourier f u = ∫ x : ℝ × ℝ, quatExpI (-(2 * π * u.1 * x.1)) * f x * quatExpJ (-(2 * π * u.2 * x.2)) := sorry

/-- **[BHS13, (2.10)]**, p. 7: the Clifford–Fourier transform of Bülow and Sommer in `ℝ_{0,m}`,
`F^cl[f](u) = ∫ f(x) exp(−2πe₁u₁x₁) ⋯ exp(−2πe_m u_m x_m) dx`, [BDS82]'s right transform with the kernel
`∏ⱼ exp(xⱼtⱼeⱼ)` at `t = −2πu`. -/
theorem equation_2_10 {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordCoordinates m) (u : EuclideanPoint m) :
    kernelTransformRight (List.finRange m) f (-(2 * π) • u) = ∫ x, cliffordMulCoord m (f x)
      (euclideanCliffordCoordinateEquiv m (cliffordExpProduct x (List.finRange m) (-(2 * π) • u))) := sorry

/-- **[BHS13, (2.12)]**, p. 7: the Clifford–Fourier kernel
`exp(−2πe₁u₁x₁) ⋯ exp(−2πe_m u_m x_m)` in `ℝ_{0,m}`, `exp(θeⱼ) = cos θ + eⱼ sin θ`. -/
theorem equation_2_12 {m : ℕ} (x u : EuclideanPoint m) :
    cliffordExpProduct x (List.finRange m) (-(2 * π) • u) =
      (List.ofFn fun j : Fin m => Real.cos (2 * π * u j * x j) • (1 : EuclideanCliffordAlgebra m) -
        Real.sin (2 * π * u j * x j) • euclideanCliffordGenerator j).prod := sorry

/-- **[BHS13, (2.10)]**, p. 7: "for `m = 1` and interpreting `e₁` as the imaginary unit `i`, the
Clifford–Fourier transform reduces to the standard Fourier transform on the real line". -/
theorem equation_2_10_one (f : ℝ → EuclideanCliffordAlgebra 1) (u : ℝ) :
    ∫ x : ℝ, euclideanComplexEquiv (f x * cliffordExpProduct (fun _ => x) (List.finRange 1)
        (fun _ => -(2 * π * u))) =
      ∫ x : ℝ, Complex.exp (-(2 * π * u * x : ℝ) * Complex.I) * euclideanComplexEquiv (f x) := sorry

/-- **[BHS13, (2.10)]**, p. 7: "for `m = 2` the quaternionic Fourier transform (2.9) is recovered when
restricting to real signals", under `ℝ_{0,2} ≅ ℍ`. -/
theorem equation_2_10_two (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    ∫ x : ℝ × ℝ, cliffordQuaternionEquiv (algebraMap ℝ _ (f x) *
        cliffordExpProduct ![x.1, x.2] (List.finRange 2) ![-(2 * π * u.1), -(2 * π * u.2)]) =
      quatFourier (fun x => (f x : Quaternion ℝ)) u := sorry

/-- **[BHS13, §2.2]**, p. 8: "one can realize `√(−Δ_m)` as the Dirac operator", `∂² = −Δ`. -/
theorem section_2_2_factorization {m : ℕ} :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian := sorry

/-- **[BHS13, (2.13)]**, p. 8: `𝓕 = exp(−iπ/2 𝓗)` on `L²(ℝᵐ; ℂ_m)`. -/
theorem equation_2_13 {m : ℕ} (hm : 0 < m) : fourierL2 m = oscillatorExp hm := sorry

/-- **[BHS13, (2.13)]**, p. 8, the power series: `𝓕[f] = ∑ₖ (1/k!)(−iπ/2)ᵏ 𝓗ᵏ[f]` on the span of
the Clifford–Hermite functions. -/
theorem equation_2_13_series {m : ℕ} (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    HasSum (fun n : ℕ => ((-(Complex.I * ((π / 2 : ℝ) : ℂ))) ^ n / n.factorial : ℂ) •
      ((schwartzDiracWeyl m).oscillator ^ n) f) (unitaryFourier _ _ f) := sorry

/-- **[BHS13, (2.14)]**, p. 8: `𝓗 = ½(−Δ_m + r² − m)`. -/
theorem equation_2_14 {m : ℕ} :
    (schwartzDiracWeyl m).oscillator = (1 / 2 : ℂ) • (-(schwartzDiracWeyl m).laplacian +
      (schwartzDiracWeyl m).normSq - (m : _)) := sorry

/-- **[BHS13, (2.13), (2.14)]**, p. 8: with the Hamiltonian `−½(Δ_m − r²)` of the harmonic
oscillator, `𝓕 = exp(iπm/4) exp(iπ/4 (Δ_m − r²))`. -/
theorem equation_2_13_oscillator {m : ℕ} (hm : 0 < m) :
    fourierL2 m = Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) • harmonicOscExp hm (π / 4) := sorry

/-- **[BHS13, (2.15)]**, p. 8:
`𝓕_{𝓗^±} = exp(iπm/4) exp(∓iπΓ/2) exp(iπ/4 (Δ_m − r²))` (`σ = ±1`). -/
theorem equation_2_15 {m : ℕ} (hm : 0 < m) (σ : ℝ) :
    evenCliffordFourierL2 hm σ = Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) •
      (gammaRotExp hm (-(σ * (π / 2)))).comp (harmonicOscExp hm (π / 4)) := sorry

/-- **[BHS13, §2.2]**, p. 8: the pair `𝓕_{𝓗^±}`, "the harmonic average of which is precisely the
standard Fourier transform": `𝓕_{𝓗^+} 𝓕_{𝓗^−} = 𝓕_{𝓗^−} 𝓕_{𝓗^+} = 𝓕²`. -/
theorem section_2_2_harmonic_average {m : ℕ} (hm : 0 < m) :
    (evenCliffordFourierL2 hm 1).comp (evenCliffordFourierL2 hm (-1)) =
        (fourierL2 m).comp (fourierL2 m) ∧
      (evenCliffordFourierL2 hm (-1)).comp (evenCliffordFourierL2 hm 1) =
        (fourierL2 m).comp (fourierL2 m) := sorry

/-- **[BHS13, (2.16)]**, p. 8: in dimension two,
`𝓕_{𝓗^±}[f](ξ) = (1/2π) ∫ exp(±e₁₂(ξ₁x₂ − ξ₂x₁)) f(x) dx`, for Schwartz functions `f`. -/
theorem equation_2_16 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = (fun ξ => (2 * π)⁻¹ • ∫ x,
        cliffordMulC (planeExp (σ * wedge12 ξ x)) (f x)) ∧
      evenCliffordFourierL2 two_pos σ (f.toLp 2) = ψ.toLp 2 := sorry

/-- **[BHS13, (2.17), (2.18)]**, pp. 8–9: the transform of Ebling and Scheuermann,
`𝓕^e[f](ξ) = 2π 𝓕_{𝓗^±}[f](∓ξ₂, ±ξ₁) = 2π 𝓕_{𝓗^±}[f](±e₁₂ξ)`. -/
theorem equation_2_18 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : E2 → ℂ₂) (y : E2) :
    eblingScheuermannFourier f y = (2 * π) • planeCliffordFourier σ f (σ • quarterTurn y) := sorry

/-- **[BHS13, §2.2]**, p. 9: in even dimension `𝓕_{𝓗^±}` is an integral transform, with the kernel
`K_±` of [BDeSS10, (10)]. -/
theorem section_2_2_even_dimension {m : ℕ} (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz m) :
    (evenCliffordFourierL2 (two_pos.trans_le hm) σ (f.toLp 2) :
        EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      evenCliffordFourierIntegral m σ f := sorry

/-- **[BHS13, (2.19)]**, p. 9: the fractional Clifford–Fourier transform
`F_{α,β} = exp(iαm/2) exp(iβΓ) exp(iα/2 (Δ_m − r²))`. -/
theorem equation_2_19 {m : ℕ} (hm : 0 < m) (α β : ℝ) :
    fractionalCliffordFourier hm α β = Complex.exp (Complex.I * ((α * m / 2 : ℝ) : ℂ)) •
      (gammaRotExp hm β).comp (harmonicOscExp hm (α / 2)) := sorry

/-- **[BHS13, (2.19)]**, p. 9: `F_{α,β}` generalizes "both the standard fractional Fourier transform
and the Clifford–Fourier transform": `F_{α,0} = exp(−iα𝓗)`, `F_{π/2,0} = 𝓕`,
`F_{π/2,∓π/2} = 𝓕_{𝓗^±}`. -/
theorem equation_2_19_special {m : ℕ} (hm : 0 < m) (α σ : ℝ) :
    fractionalCliffordFourier hm α 0 = cliffordFractionalFourier hm α ∧
      fractionalCliffordFourier hm (π / 2) 0 = fourierL2 m ∧
      fractionalCliffordFourier hm (π / 2) (-(σ * (π / 2))) = evenCliffordFourierL2 hm σ := sorry

/-- **[BHS13, (2.19)]**, p. 9: `F_{0,0} = I` and `F_{α,β} F_{α',β'} = F_{α+α',β+β'}`. -/
theorem equation_2_19_group {m : ℕ} (hm : 0 < m) (α β α' β' : ℝ) :
    fractionalCliffordFourier hm 0 0 = ContinuousLinearMap.id ℂ _ ∧
      (fractionalCliffordFourier hm α β).comp (fractionalCliffordFourier hm α' β') =
        fractionalCliffordFourier hm (α + α') (β + β') := sorry

/-! ## §3.1: Clifford wavelets in Clifford analysis -/

/-- **[BHS13, §3.1]**, p. 10: "the special orthogonal group `SO(m)` is doubly covered by the spin
group `Spin(m)`". -/
theorem section_3_1_spin {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
        {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} ∧
      ∀ s : spinGroup (euclideanQuadraticForm m), spinOrthogonal s = 1 ↔
        (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 := sorry

end CliffordAnalysis.Comparator.BHS13

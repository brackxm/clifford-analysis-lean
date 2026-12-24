/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Transform.EvenCliffordFourierSchwartz

/-!
# The comparator challenge: [BDeSS10]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2010CliffordFourierKernel.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Real Finset

open scoped RealInnerProductSpace ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSS10

variable {m : ℕ}

/-! ### §2: the Clifford analysis toolkit -/

/-- **[BDeSS10, §2], p. 719**: `x ξ = x · ξ + x ∧ ξ`, `x · ξ = −⟨x, ξ⟩`. -/
theorem section_2_product (x ξ : EuclideanSpace ℝ (Fin m)) :
    euclideanWedge x ξ = euclideanVec x * euclideanVec ξ + algebraMap ℝ _ ⟪x, ξ⟫ := sorry

/-- **[BDeSS10, §2], p. 719**: `x² = −|x|²`. -/
theorem section_2_sq (x : EuclideanSpace ℝ (Fin m)) :
    euclideanVec x * euclideanVec x = algebraMap ℝ _ (-‖x‖ ^ 2) := sorry

/-- **[BDeSS10, (1)], p. 719**: `(x ∧ t)² = −|x ∧ t|² = ⟨x, t⟩² − |x|²|t|²`. -/
theorem equation_1 (x t : EuclideanSpace ℝ (Fin m)) :
    euclideanWedge x t * euclideanWedge x t = algebraMap ℝ _ (-wedgeNormSq x t) ∧
      -wedgeNormSq x t = ⟪x, t⟫ ^ 2 - ‖x‖ ^ 2 * ‖t‖ ^ 2 := sorry

/-- **[BDeSS10, §2], p. 719**: `Δ_m = −∂²`. -/
theorem section_2_laplace :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian := sorry

/-- **[BDeSS10, §2], p. 720**: `dim M⁺_ℓ(k) = C(m + k − 2, m − 2)` (as a real vector space,
`2ᵐ C(m + k − 2, k)`). -/
theorem section_2_dim (hm : 0 < m) (k : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial m k) = 2 ^ m * (m + k - 2).choose k := sorry

/-- **[BDeSS10, (2)], p. 720**: `Γ[P_k] = −k P_k`. -/
theorem equation_2 {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (x : EuclideanPoint m) :
    smoothAngular (cliffordPolynomialRealize m P) x =
      -((k : ℝ) • cliffordPolynomialRealize m P x) := sorry

/-- **[BDeSS10, (3)], p. 720**: `Γ[x P_k] = (k + m − 1) x P_k`. -/
theorem equation_3 {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) :
    polynomialAngular (polynomialPositionPower (2 * 0 + 1) P) =
      ((k + m : ℝ) - 1) • polynomialPositionPower (2 * 0 + 1) P := sorry

/-- **[BDeSS10, (4)], p. 720**: the `φ_{s,k,j}` constitute an orthogonal basis of `L²(ℝᵐ)`:
`L²(ℝᵐ; ℂ_m)` is the Hilbert sum of the `𝒱_{s,k} = span_ℂ {φ_{s,P} : P ∈ M⁺_ℓ(k)}`. -/
theorem equation_4 (hm : 0 < m) :
    IsHilbertSum ℂ (fun i => cliffordHermitePiece m i) fun i => (cliffordHermitePiece m i).subtypeₗᵢ := sorry

/-- **[BDeSS10, (4)], p. 720**: `φ_{s,P}(x) = exp(−|x|²/2) H_{s,k}(√2x) P(√2x)`. -/
theorem equation_4_function (s : ℕ) (P : CliffordPolynomial m) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m s P x = Real.exp (-(‖x‖ ^ 2) / 2) •
      cliffordC m (cliffordPolynomialRealize m (cliffordHermite s P) (fun j => √2 * x j)) := sorry

/-- **[BDeSS10, §2], p. 720**: `H_{2s,k}` contains only even powers of `x`, `H_{2s+1,k}` only odd
ones. -/
theorem section_2_hermite_parity {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧
      cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P := sorry

/-! ### §3: the Clifford–Fourier transform -/

/-- **[BDeSS10, (5)], p. 720**: `𝓕[f](ξ) = (2π)^{−m/2} ∫ exp(−i⟨x, ξ⟩) f(x) dV(x)`. -/
theorem equation_5 (hm : 0 < m) (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ f ξ = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
      ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • f x := sorry

/-- **[BDeSS10, (6)], p. 720**: `𝓕 = exp(−iπ/2 𝓗)` on `L²(ℝᵐ; ℂ_m)`. -/
theorem equation_6 (hm : 0 < m) : fourierL2 m = oscillatorExp hm := sorry

/-- **[BDeSS10, §3], p. 720**: `𝓕[φ_{s,k,j}] = exp(−i(s + k)π/2) φ_{s,k,j}`. -/
theorem section_3_fourier_eigen (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m s P) =
      (-Complex.I) ^ (s + k) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS10, §3], p. 720**: `𝓗[φ_{s,k,j}] = (s + k) φ_{s,k,j}`. -/
theorem section_3_oscillator_eigen {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).oscillator (cliffordHermiteFunction m s P) =
      ((s + k : ℕ) : ℂ) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS10, §3], p. 721**: `exp(−iπ/2 𝓗)[φ_{s,k,j}] = ∑ₙ (1/n!)(−iπ/2)ⁿ (s + k)ⁿ φ_{s,k,j} =
exp(−iπ/2 (s + k)) φ_{s,k,j}`. -/
theorem section_3_exp_eigen {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    HasSum (fun n : ℕ => ((-(Complex.I * ((π / 2 : ℝ) : ℂ))) ^ n / n.factorial : ℂ) •
        ((schwartzDiracWeyl m).oscillator ^ n) (cliffordHermiteFunction m s P))
      (Complex.exp (-(Complex.I * ((π / 2 : ℝ) : ℂ)) * ((s + k : ℕ) : ℂ)) •
        cliffordHermiteFunction m s P) := sorry

/-- **[BDeSS10, §3], p. 721**: `𝓕_{𝓗^±} = exp(−iπ/2 𝓗^±)`, `𝓗^± = 𝓗 ± Γ`: on `φ_{s,P}` it is
`exp(−iπ/2 (s + k ± γ_{s,k}))`, `γ_{s,k}` the eigenvalue of `Γ`. -/
theorem section_3_definition (hm : 0 < m) (σ : ℝ) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm σ ((cliffordHermiteFunction m s P).toLp 2) =
      evenCliffordFourierEigen m σ s k • (cliffordHermiteFunction m s P).toLp 2 := sorry

/-- **[BDeSS10, §3], p. 721**: the geometric average, `𝓕² = 𝓕_{𝓗^+} 𝓕_{𝓗^−}`. -/
theorem section_3_geometric_mean (hm : 0 < m) :
    (evenCliffordFourierL2 hm 1).comp (evenCliffordFourierL2 hm (-1)) =
        (fourierL2 m).comp (fourierL2 m) ∧
      (evenCliffordFourierL2 hm (-1)).comp (evenCliffordFourierL2 hm 1) =
        (fourierL2 m).comp (fourierL2 m) := sorry

/-- **[BDeSS10, §3], p. 721**: in dimension two,
`𝓕_{𝓗^±}[f](ξ) = (1/2π) ∫ exp(±(ξ ∧ x)) f(x) dV(x)`. -/
theorem section_3_two {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : EuclideanSpace ℝ (Fin 2) → _) = planeCliffordFourier σ f ∧
      evenCliffordFourierL2 two_pos σ (f.toLp 2) = ψ.toLp 2 := sorry

/-! ### §4: the Fourier–Bessel transform -/

/-- **[BDeSS10, §4], p. 721**: `𝓕_bes[f](ξ) = (2π)^{−m/2} ∫ J(x ∧ ξ) f(x) dV(x)`. -/
theorem section_4_definition (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m f ξ = ((2 * π) ^ (-((m : ℝ) / 2)) : ℝ) •
      ∫ x, cliffordCoordMul (fourierBesselKernel m (x, ξ)) (f x) := sorry

/-- **[BDeSS10, §4], p. 721**: the kernel
`J(x ∧ ξ) = 2^{(m−3)/2} Γ((m−1)/2) |x ∧ ξ|^{(3−m)/2} (J_{(m−3)/2}(|x ∧ ξ|)
+ (x ∧ ξ)/|x ∧ ξ| J_{(m−1)/2}(|x ∧ ξ|))`. -/
theorem section_4_kernel (hm : 2 ≤ m) {x ξ : EuclideanSpace ℝ (Fin m)} (hw : 0 < wedgeNormSq x ξ) :
    fourierBesselKernel m (x, ξ) =
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2)) •
          (besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ) • 1 +
            (besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) •
                euclideanWedge x ξ)) := sorry

/-- **[BDeSS10, §4], p. 721**: in dimension two the Clifford–Fourier and the Fourier–Bessel
transform coincide, `𝓕_bes[f](ξ) = 𝓕_{𝓗^−}[f](ξ) = 𝓕_{𝓗^+}[f](−ξ)`. -/
theorem section_4_two (f : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierBessel 2 f ξ = planeCliffordFourier (-1) f ξ ∧
      fourierBessel 2 f ξ = planeCliffordFourier 1 f (-ξ) := sorry

/-- **[BDeSS10, Proposition 1 (i)], p. 721**, the differentiation rule:
`𝓕_bes[∂ₓ f](ξ) = −ξ 𝓕_bes[f](−ξ)`. -/
theorem proposition_1_i (hm : 2 ≤ m) (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m ((schwartzDiracWeyl m).dirac f) ξ =
      -cliffordMulC (euclideanVec ξ) (fourierBessel m f (-ξ)) := sorry

/-- **[BDeSS10, Proposition 1 (ii)], p. 721**, the multiplication rule:
`𝓕_bes[x f](ξ) = −∂_ξ[𝓕_bes[f](−ξ)]`. -/
theorem proposition_1_ii (hm : 2 ≤ m) (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m ((schwartzDiracWeyl m).pos f) ξ =
      -(smoothDiracWeylC m).dirac (smoothReflectC (fourierBesselC hm f)) ξ := sorry

/-- **[BDeSS10, Proposition 2], p. 721**, the reflection property:
`𝓕_bes[f(−x)](ξ) = 𝓕_bes[f](−ξ)`. -/
theorem proposition_2 (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m (fun x => f (-x)) ξ = fourierBessel m f (-ξ) := sorry

/-- **[BDeSS10, §4], p. 722**, `k` even:
`𝓕_bes[H_{2p,k}(√2x) P_k e^{−|x|²/2}] = (−1)^{k/2}√π Γ((m−1)/2)/(Γ((−k+1)/2)Γ((k+m−1)/2))
(−1)^p H_{2p,k}(√2ξ) P_k e^{−|ξ|²/2}`. -/
theorem section_4_spectrum_even_even (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Even k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p) P) =
      (((-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) * (-1) ^ p : ℝ) :
          ℂ) • toSmoothC (cliffordHermiteFunction m (2 * p) P) := sorry

/-- **[BDeSS10, §4], p. 722**, `k` even:
`𝓕_bes[H_{2p+1,k}(√2x) P_k e^{−|x|²/2}] = (−1)^{k/2}√π Γ((m−1)/2)/(Γ((1−k)/2)Γ((k+m−1)/2))
(−1)^p H_{2p+1,k}(√2ξ) e^{−|ξ|²/2} P_k`. -/
theorem section_4_spectrum_even_odd (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Even k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p + 1) P) =
      (((-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) * (-1) ^ p : ℝ) :
          ℂ) • toSmoothC (cliffordHermiteFunction m (2 * p + 1) P) := sorry

/-- **[BDeSS10, §4], p. 722**, `k` odd:
`𝓕_bes[H_{2p,k}(√2x) P_k e^{−|x|²/2}] = (−1)^{(k−1)/2}√π Γ((m−1)/2)/(Γ(−k/2)Γ((k+m)/2))
(−1)^p H_{2p,k}(√2ξ) e^{−|ξ|²/2} P_k`. -/
theorem section_4_spectrum_odd_even (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Odd k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p) P) =
      (((-1) ^ ((k - 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) * (-1) ^ p : ℝ) : ℂ) •
          toSmoothC (cliffordHermiteFunction m (2 * p) P) := sorry

/-- **[BDeSS10, §4], p. 722**, `k` odd:
`𝓕_bes[H_{2p+1,k}(√2x) P_k e^{−|x|²/2}] = (−1)^{(k+1)/2}√π Γ((m−1)/2)/(Γ(−k/2)Γ((k+m)/2))
(−1)^p H_{2p+1,k}(√2ξ) e^{−|ξ|²/2} P_k`. -/
theorem section_4_spectrum_odd_odd (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Odd k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p + 1) P) =
      (((-1) ^ ((k + 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) * (-1) ^ p : ℝ) : ℂ) •
          toSmoothC (cliffordHermiteFunction m (2 * p + 1) P) := sorry

/-! ### §5: the Clifford–Fourier transform through the Fourier–Bessel transform -/

/-- **[BDeSS10, §5], p. 722**: `𝓕_{𝓗^+}[φ_{2p,k}] = (−1)^p φ_{2p,k}`. -/
theorem section_5_plus_even (hm : 0 < m) (p : ℕ) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm 1 ((cliffordHermiteFunction m (2 * p) P).toLp 2) =
      ((-1 : ℂ) ^ p) • (cliffordHermiteFunction m (2 * p) P).toLp 2 := sorry

/-- **[BDeSS10, §5], p. 722**: `𝓕_{𝓗^+}[φ_{2p+1,k}] = (−1)^{p+k} (−i)ᵐ φ_{2p+1,k}`. -/
theorem section_5_plus_odd (hm : 0 < m) (p : ℕ) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm 1 ((cliffordHermiteFunction m (2 * p + 1) P).toLp 2) =
      ((-1 : ℂ) ^ (p + k) * (-Complex.I) ^ m) • (cliffordHermiteFunction m (2 * p + 1) P).toLp 2 := sorry

/-- **[BDeSS10, §5], p. 722**: `𝓕_{𝓗^−}[φ_{2p,k}] = (−1)^{p+k} φ_{2p,k}`. -/
theorem section_5_minus_even (hm : 0 < m) (p : ℕ) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm (-1) ((cliffordHermiteFunction m (2 * p) P).toLp 2) =
      ((-1 : ℂ) ^ (p + k)) • (cliffordHermiteFunction m (2 * p) P).toLp 2 := sorry

/-- **[BDeSS10, §5], p. 722**: `𝓕_{𝓗^−}[φ_{2p+1,k}] = (−1)^{p+1} iᵐ φ_{2p+1,k}`. -/
theorem section_5_minus_odd (hm : 0 < m) (p : ℕ) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm (-1) ((cliffordHermiteFunction m (2 * p + 1) P).toLp 2) =
      ((-1 : ℂ) ^ (p + 1) * Complex.I ^ m) • (cliffordHermiteFunction m (2 * p + 1) P).toLp 2 := sorry

/-- **[BDeSS10, (7)], p. 722**: `Γ(n + z) = z(z + 1)⋯(z + n − 1) Γ(z)`. -/
theorem equation_7_i (n : ℕ) {z : ℝ} (hz : 0 < z) :
    Real.Gamma (n + z) = (∏ j ∈ Finset.range n, (z + j)) * Real.Gamma z := sorry

/-- **[BDeSS10, (7)], p. 722**: `Γ(1/2 + z) Γ(1/2 − z) = π/cos(πz)`. -/
theorem equation_7_ii (z : ℝ) :
    Real.Gamma (1 / 2 + z) * Real.Gamma (1 / 2 - z) = π / Real.cos (π * z) := sorry

/-- **[BDeSS10, §5.1], pp. 722–723**: for `m` even,
`Γ((k+m−1)/2) Γ((−k+1)/2) = ((k+1)/2)((k+3)/2)⋯((k+m−3)/2) Γ(1/2 + k/2) Γ(1/2 − k/2)`. -/
theorem section_5_1_gamma_step {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) (k : ℕ) :
    Real.Gamma (((k : ℝ) + m - 1) / 2) * Real.Gamma ((-(k : ℝ) + 1) / 2) =
      (∏ j ∈ Finset.range (m / 2 - 1), (((k : ℝ) + 1) / 2 + j)) *
        (Real.Gamma (1 / 2 + (k : ℝ) / 2) * Real.Gamma (1 / 2 - (k : ℝ) / 2)) := sorry

/-- **[BDeSS10, §5.1], p. 723**: for `m` and `k` even,
`Γ((k+m−1)/2) Γ((−k+1)/2) = 2^{1−m/2} (k+1)(k+3)⋯(k+m−3) π (−1)^{k/2}`. -/
theorem section_5_1_gamma {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {k : ℕ} (hk : Even k) :
    Real.Gamma (((k : ℝ) + m - 1) / 2) * Real.Gamma ((-(k : ℝ) + 1) / 2) =
      2 ^ (1 - (m : ℝ) / 2) * oddShiftProduct (m / 2 - 1) k * π * (-1) ^ (k / 2) := sorry

/-- **[BDeSS10, §5.1], p. 723**: the eigenvalue of `𝓕_bes` for `k` even,
`(−1)^{k/2}√π Γ((m−1)/2)/(Γ((−k+1)/2)Γ((k+m−1)/2)) = 2^{m/2−1} Γ((m−1)/2)/(√π Q(k))`. -/
theorem section_5_1_eigen {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {k : ℕ} (hk : Even k) :
    (-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) =
      2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (((m : ℝ) - 1) / 2) / √π *
        (oddShiftProduct (m / 2 - 1) k)⁻¹ := sorry

/-- **[BDeSS10, §5.1], p. 723**: `Q(k) = (k + m − 3)(k + m − 5)⋯(k + 1) = (k + m − 3)‼/(k − 1)‼`. -/
theorem section_5_1_Q {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) (k : ℕ) :
    oddShiftProduct (m / 2 - 1) k = ((k + m - 3)‼ : ℝ) / ((k - 1)‼ : ℝ) := sorry

/-- **[BDeSS10, §5.1], p. 723**: `Q` is a polynomial of degree `m/2 − 1`. -/
theorem section_5_1_Q_polynomial (n : ℕ) : (oddShiftPoly n).natDegree = n := sorry

/-- **[BDeSS10, §5.1], p. 723**: `−Γ_ξ[φ_{2p,k}] = k φ_{2p,k}`, hence
`Q(−Γ_ξ + c)[φ] = Q(k + c) φ`, in the form: `Q(−Γ + c)` acts on `φ_{s,P}` by `Q(c − γ_{s,k})`. -/
theorem section_5_1_Q_gamma (n : ℕ) (c : ℝ) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    smoothOddShift m n c (toSmoothC (cliffordHermiteFunction m s P)) =
      ((oddShiftProduct n (c - cliffordHermiteGammaEigenvalue m k s) : ℝ) : ℂ) •
        toSmoothC (cliffordHermiteFunction m s P) := sorry

/-- **[BDeSS10, §5.1], p. 723**: `Γ φ_{s,P} = −k φ_{s,P}` for `s` even, `(m − 1 + k) φ_{s,P}` for
`s` odd (by (2) and (3)). -/
theorem section_5_gamma_eigen {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    (schwartzDiracWeyl m).gamma (cliffordHermiteFunction m s P) =
      (cliffordHermiteGammaEigenvalue m k s : ℂ) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS10, §§5.1, 5.4], pp. 723, 725** (and (A) of §5.5): for `m` even and `s + k` even,
`𝓕_{𝓗^±}[φ_{s,k}] = c_m Q(−Γ_ξ)[𝓕_bes[φ_{s,k}]]`. -/
theorem section_5_same_parity (hme : Even m) (hm : 2 ≤ m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {s k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (h : Even (s + k)) :
    toSmoothC (evenCliffordFourierSeries m σ (cliffordHermiteFunction m s P)) =
      ((evenDimConstant m : ℝ) : ℂ) •
        smoothOddShift m (m / 2 - 1) 0 (fourierBesselC hm (cliffordHermiteFunction m s P)) := sorry

/-- **[BDeSS10, §§5.2, 5.3], pp. 724–725** (and (B) of §5.5): for `m` even and `s + k` odd,
`∓𝓕_{𝓗^±}[φ_{s,k}] = c_m Q(−Γ_ξ + I)[𝓕_bes[φ_{s,k}]]`. -/
theorem section_5_different_parity (hme : Even m) (hm : 2 ≤ m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {s k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (h : Odd (s + k)) :
    toSmoothC (evenCliffordFourierSeries m σ (cliffordHermiteFunction m s P)) =
      ((-σ * evenDimConstant m : ℝ) : ℂ) •
        smoothOddShift m (m / 2 - 1) 1 (fourierBesselC hm (cliffordHermiteFunction m s P)) := sorry

/-- **[BDeSS10, Remark 1], p. 723**: `Γ(1/2 − n) = (−1)ⁿ √π 2^{2n} n!/(2n)!`. -/
theorem remark_1_gamma (n : ℕ) :
    Real.Gamma (1 / 2 - n) = (-1) ^ n * √π * 2 ^ (2 * n) * n ! / (2 * n)! := sorry

/-- **[BDeSS10, Remark 1], p. 723**: for `m` odd and `k` even, `Γ((k+m−1)/2) = ((k+m−3)/2)!`. -/
theorem remark_1_factorial {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) {k : ℕ} (hk : Even k) :
    Real.Gamma (((k : ℝ) + m - 1) / 2) = ((k + m - 3) / 2)! := sorry

/-- **[BDeSS10, Remark 1], p. 723**: `((k+m−3)/2)! = (k+m−3)‼/2^{(k+m−3)/2}`. -/
theorem remark_1_double_factorial {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) {k : ℕ} (hk : Even k) :
    (((k + m - 3) / 2)! : ℝ) = ((k + m - 3)‼ : ℝ) / 2 ^ ((k + m - 3) / 2) := sorry

/-- **[BDeSS10, Remark 1], p. 723**: for `m` odd and `k` even,
`Γ((k+m−1)/2) Γ((−k+1)/2) = 2^{(3−m)/2} (k+m−3)‼ (−1)^{k/2} √π/(k−1)‼`. -/
theorem remark_1_gamma_product {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) {k : ℕ} (hk : Even k) :
    Real.Gamma (((k : ℝ) + m - 1) / 2) * Real.Gamma ((-(k : ℝ) + 1) / 2) =
      2 ^ ((3 - (m : ℝ)) / 2) * ((k + m - 3)‼ : ℝ) * (-1) ^ (k / 2) * √π / ((k - 1)‼ : ℝ) := sorry

/-- **[BDeSS10, Remark 1], p. 724**: for `m` odd the eigenvalue is
`Γ((m−1)/2)(k−1)‼ 2^{(m−3)/2}/(k+m−3)‼`. -/
theorem remark_1_eigen {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) {k : ℕ} (hk : Even k) :
    (-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) =
      Real.Gamma (((m : ℝ) - 1) / 2) * ((k - 1)‼ : ℝ) / ((k + m - 3)‼ : ℝ) *
        2 ^ (((m : ℝ) - 3) / 2) := sorry

/-- **[BDeSS10, Remark 1], p. 724**: for `m` odd the method fails: `(k+m−3)‼/(k−1)‼` is not a
polynomial in `k`. -/
theorem remark_1_not_polynomial {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    ¬ ∃ P : Polynomial ℝ, ∀ k : ℕ, Even k →
      P.eval (k : ℝ) = ((k + m - 3)‼ : ℝ) / ((k - 1)‼ : ℝ) := sorry

/-- **[BDeSS10, §5.2], p. 724**: `Γ((k+m)/2) Γ(−k/2) = Γ((m−2)/2 + (k+2)/2) Γ(1/2 − (k+1)/2) =
((k+2)/2)⋯((k+m−2)/2) Γ(1/2 + (k+1)/2) Γ(1/2 − (k+1)/2)`. -/
theorem section_5_2_gamma_step {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) (k : ℕ) :
    Real.Gamma (((k : ℝ) + m) / 2) * Real.Gamma (-(k : ℝ) / 2) =
      (∏ j ∈ Finset.range (m / 2 - 1), (((k : ℝ) + 2) / 2 + j)) *
        (Real.Gamma (((k : ℝ) + 2) / 2) * Real.Gamma (-(k : ℝ) / 2)) := sorry

/-- **[BDeSS10, §5.2], p. 724**: `Γ(1/2 + (k+1)/2) Γ(1/2 − (k+1)/2) = π/cos(π(k+1)/2)`. -/
theorem section_5_2_reflection (k : ℝ) :
    Real.Gamma ((k + 2) / 2) * Real.Gamma (-k / 2) = π / Real.cos (π * ((k + 1) / 2)) := sorry

/-- **[BDeSS10, §5.2], p. 724**: for `m` even and `k` odd,
`Γ((k+m)/2) Γ(−k/2) = 2^{1−m/2} (k+m−2)‼/k‼ π (−1)^{(k+1)/2}`. -/
theorem section_5_2_gamma {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {k : ℕ} (hk : Odd k) :
    Real.Gamma (((k : ℝ) + m) / 2) * Real.Gamma (-(k : ℝ) / 2) =
      2 ^ (1 - (m : ℝ) / 2) * (((k + m - 2)‼ : ℝ) / (k‼ : ℝ)) * π * (-1) ^ ((k + 1) / 2) := sorry

/-- **[BDeSS10, §5.2], p. 724**: `(k+m−2)‼/k‼ = Q(k + 1)`. -/
theorem section_5_2_Q {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) (k : ℕ) :
    ((k + m - 2)‼ : ℝ) / (k‼ : ℝ) = oddShiftProduct (m / 2 - 1) ((k : ℝ) + 1) := sorry

/-- **[BDeSS10, §5.2], p. 724**: for `k` odd the eigenvalue of `𝓕_bes` is
`2^{m/2−1}Γ((m−1)/2)/√π · (−1)/Q(k + 1)` (times `(−1)^p`). -/
theorem section_5_2_eigen {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {k : ℕ} (hk : Odd k) :
    (-1) ^ ((k - 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) =
      2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (((m : ℝ) - 1) / 2) / √π * (-1) *
        (oddShiftProduct (m / 2 - 1) ((k : ℝ) + 1))⁻¹ := sorry

/-- **[BDeSS10, §5.3], p. 725**: `Q(−k − m + 2) = (−1)^{m/2−1} Q(k)`. -/
theorem section_5_3_Q (n : ℕ) (k : ℝ) :
    oddShiftProduct n (-k - (2 * n + 2) + 2) = (-1) ^ n * oddShiftProduct n k := sorry

/-- **[BDeSS10, §5.4], p. 725**: `Q(−(k + m − 1)) = (−1)^{m/2−1} Q(k + 1)`. -/
theorem section_5_4_Q (n : ℕ) (k : ℝ) :
    oddShiftProduct n (-(k + (2 * n + 2) - 1)) = (-1) ^ n * oddShiftProduct n (k + 1) := sorry

/-- **[BDeSS10, §5.3], p. 725**: `(±i)ᵐ = (−1)^{m/2}` for `m` even. -/
theorem section_5_3_I_pow {m : ℕ} (hm : Even m) :
    Complex.I ^ m = (-1) ^ (m / 2) ∧ (-Complex.I) ^ m = (-1) ^ (m / 2) := sorry

/-- **[BDeSS10, §5.5], p. 725**: `f = f^e + f^o = ½(I + S)f + ½(I − S)f`. -/
theorem section_5_5_decomposition (f : CliffordSchwartz m) :
    schwartzEvenPart f + schwartzOddPart f = f := sorry

/-- **[BDeSS10, §5.5], p. 726**: `𝓕_bes S = S 𝓕_bes`. -/
theorem section_5_5_reflect (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    fourierBesselC hm (schwartzReflect m f) = smoothReflectC (fourierBesselC hm f) := sorry

/-- **[BDeSS10, §5.5], pp. 725–726**: `𝓕_{𝓗^±} ½(I+S) = c_m Q(−Γ_ξ) 𝓕_bes ½(I+S)
= c_m Q(−Γ_ξ) ½(I+S) 𝓕_bes` on `𝒟`. -/
theorem section_5_5_even (hme : Even m) (hm : 2 ≤ m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    toSmoothC (evenCliffordFourierSeries m σ (schwartzEvenPart f)) =
        ((evenDimConstant m : ℝ) : ℂ) •
          smoothOddShift m (m / 2 - 1) 0 (fourierBesselC hm (schwartzEvenPart f)) ∧
      toSmoothC (evenCliffordFourierSeries m σ (schwartzEvenPart f)) =
        ((evenDimConstant m : ℝ) : ℂ) •
          smoothOddShift m (m / 2 - 1) 0 (smoothEvenPart m (fourierBesselC hm f)) := sorry

/-- **[BDeSS10, §5.5], pp. 725–726**: `𝓕_{𝓗^±} ½(I−S) = ∓c_m Q(−Γ_ξ + I) 𝓕_bes ½(I−S)
= ∓c_m Q(−Γ_ξ + I) ½(I−S) 𝓕_bes` on `𝒟`. -/
theorem section_5_5_odd (hme : Even m) (hm : 2 ≤ m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    toSmoothC (evenCliffordFourierSeries m σ (schwartzOddPart f)) =
        ((-σ * evenDimConstant m : ℝ) : ℂ) •
          smoothOddShift m (m / 2 - 1) 1 (fourierBesselC hm (schwartzOddPart f)) ∧
      toSmoothC (evenCliffordFourierSeries m σ (schwartzOddPart f)) =
        ((-σ * evenDimConstant m : ℝ) : ℂ) •
          smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f)) := sorry

/-- **[BDeSS10, (8)], p. 726**:
`𝓕_{𝓗^+} = c_m {Q(−Γ_ξ)(I+S)/2 − Q(−Γ_ξ + I)(I−S)/2} 𝓕_bes` on `𝒟`. -/
theorem equation_8 (hme : Even m) (hm : 2 ≤ m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    toSmoothC (evenCliffordFourierSeries m 1 f) = ((evenDimConstant m : ℝ) : ℂ) •
      (smoothOddShift m (m / 2 - 1) 0 (smoothEvenPart m (fourierBesselC hm f)) -
        smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f))) := sorry

/-- **[BDeSS10, (9)], p. 726**:
`𝓕_{𝓗^−} = c_m {Q(−Γ_ξ)(I+S)/2 + Q(−Γ_ξ + I)(I−S)/2} 𝓕_bes` on `𝒟`. -/
theorem equation_9 (hme : Even m) (hm : 2 ≤ m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    toSmoothC (evenCliffordFourierSeries m (-1) f) = ((evenDimConstant m : ℝ) : ℂ) •
      (smoothOddShift m (m / 2 - 1) 0 (smoothEvenPart m (fourierBesselC hm f)) +
        smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f))) := sorry

/-! ### §6: the closed form of the kernel -/

/-- **[BDeSS10, Theorem 1, (10)], p. 726**: in even dimension the integral kernel of
`𝓕_{𝓗^±}` is `c_m {Q(−Γ_ξ)(I+S)/2 [J(x ∧ ξ)] ∓ Q(−Γ_ξ + I)(I−S)/2 [J(x ∧ ξ)]}`: for every
`f ∈ 𝓢(ℝᵐ; ℂ_m)`, `𝓕_{𝓗^±}[f](ξ) = (2π)^{−m/2} ∫ K_±(x, ξ) f(x) dx` for almost every `ξ`. -/
theorem theorem_1_schwartz (hme : Even m) (hm : 2 ≤ m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (f : CliffordSchwartz m) :
    (evenCliffordFourierL2 (two_pos.trans_le hm) σ (f.toLp 2) :
        EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      evenCliffordFourierIntegral m σ f := sorry

/-- **[BDeSS10, Theorem 1, (10)], p. 726**, on `L²`: for every `f ∈ 𝓢(ℝᵐ; ℂ_m)` the integral
`ξ ↦ (2π)^{−m/2} ∫ K_±(x, ξ) f(x) dx` is square integrable and its class is `𝓕_{𝓗^±}[f]`. -/
theorem theorem_1_schwartz_L2 (hme : Even m) (hm : 2 ≤ m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (f : CliffordSchwartz m) :
    evenCliffordFourierL2 (two_pos.trans_le hm) σ (f.toLp 2) =
      (memLp_evenCliffordFourierIntegral hme hm hσ f).toLp _ := sorry

/-- **[BDeSS10, Theorem 1, (10)], p. 726**, on `𝒟`, pointwise: in even dimension the integral
kernel of `𝓕_{𝓗^±}` is `c_m {Q(−Γ_ξ)(I+S)/2 [J(x ∧ ξ)] ∓ Q(−Γ_ξ + I)(I−S)/2 [J(x ∧ ξ)]}`: for `f ∈ 𝒟`,
`𝓕_{𝓗^±}[f](ξ) = (2π)^{−m/2} ∫ K_±(x, ξ) f(x) dx`. -/
theorem theorem_1 (hme : Even m) (hm : 2 ≤ m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) (ξ : EuclideanSpace ℝ (Fin m)) :
    evenCliffordFourierSeries m σ f ξ = evenCliffordFourierIntegral m σ f ξ := sorry

/-- **[BDeSS10, Theorem 1, (10)], p. 726**, on `L²`: for `f ∈ 𝒟`, `𝓕_{𝓗^±}[f]` is the Schwartz
function `ξ ↦ (2π)^{−m/2} ∫ K_±(x, ξ) f(x) dx`. -/
theorem theorem_1_L2 (hme : Even m) (hm : 2 ≤ m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    ∃ ψ : CliffordSchwartz m, (ψ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =
        evenCliffordFourierIntegral m σ f ∧
      evenCliffordFourierL2 (two_pos.trans_le hm) σ (f.toLp 2) = ψ.toLp 2 := sorry

/-- **[BDeSS10, Theorem 1], p. 726**: the even part of the Fourier–Bessel kernel is scalar,
`(I+S)/2 [J(x ∧ ξ)] = 2^{(m−3)/2} Γ((m−1)/2) |x ∧ ξ|^{(3−m)/2} J_{(m−3)/2}(|x ∧ ξ|)`. -/
theorem theorem_1_even_part {x ξ : EuclideanSpace ℝ (Fin m)} (hw : 0 < wedgeNormSq x ξ) :
    kernelEvenPart (fourierBesselKernel m) (x, ξ) =
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ)) •
          1) := sorry

/-- **[BDeSS10, Theorem 1], p. 726**: the odd part of the Fourier–Bessel kernel is bivector-valued,
`(I−S)/2 [J(x ∧ ξ)] = 2^{(m−3)/2} Γ((m−1)/2) |x ∧ ξ|^{(1−m)/2} J_{(m−1)/2}(|x ∧ ξ|) (x ∧ ξ)`. -/
theorem theorem_1_odd_part (hm : 2 ≤ m) {x ξ : EuclideanSpace ℝ (Fin m)}
    (hw : 0 < wedgeNormSq x ξ) :
    kernelOddPart (fourierBesselKernel m) (x, ξ) =
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x ξ) ^ ((1 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ)) •
          euclideanWedge x ξ) := sorry

/-- **[BDeSS10, §6.1], p. 726**: `c_2 = 1` (and `Q = 1`). -/
theorem section_6_1_constant : evenDimConstant 2 = 1 := sorry

/-- **[BDeSS10, §6.1], p. 726**: `J_{1/2}(z) = (πz/2)^{−1/2} sin z`. -/
theorem section_6_1_half {z : ℝ} (hz : 0 < z) :
    besselJ (1 / 2) z = (π * z / 2) ^ (-1 / 2 : ℝ) * Real.sin z := sorry

/-- **[BDeSS10, §6.1], p. 726**: `J_{−1/2}(z) = (πz/2)^{−1/2} cos z`. -/
theorem section_6_1_neg_half {z : ℝ} (hz : 0 < z) :
    besselJ (-1 / 2) z = (π * z / 2) ^ (-1 / 2 : ℝ) * Real.cos z := sorry

/-- **[BDeSS10, §6.1], p. 727**: for `m = 2` the kernel (10) is
`√(π/2)|x ∧ ξ|^{1/2} J_{−1/2}(|x ∧ ξ|) ∓ √(π/2)(x ∧ ξ)/|x ∧ ξ|^{1/2} J_{1/2}(|x ∧ ξ|)`. -/
theorem section_6_1_bessel (σ : ℝ) {x ξ : EuclideanSpace ℝ (Fin 2)} (hw : 0 < wedgeNormSq x ξ) :
    evenCliffordFourierKernel 2 σ (x, ξ) =
      cliffordC 2
        ((√(π / 2) * √(wedgeNormSq x ξ) ^ (1 / 2 : ℝ) * besselJ (-1 / 2) √(wedgeNormSq x ξ)) • 1 -
        (σ * (√(π / 2) / √(wedgeNormSq x ξ) ^ (1 / 2 : ℝ) * besselJ (1 / 2) √(wedgeNormSq x ξ))) •
          euclideanWedge x ξ) := sorry

/-- **[BDeSS10, §6.1], p. 727**: `= cos|x ∧ ξ| ∓ (x ∧ ξ)/|x ∧ ξ| sin|x ∧ ξ|`. -/
theorem section_6_1_cos_sin (σ : ℝ) {x ξ : EuclideanSpace ℝ (Fin 2)} (hw : 0 < wedgeNormSq x ξ) :
    evenCliffordFourierKernel 2 σ (x, ξ) =
      cliffordC 2 (Real.cos √(wedgeNormSq x ξ) • 1 -
        (σ * (Real.sin √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ))) • euclideanWedge x ξ) := sorry

/-- **[BDeSS10, §6.1], p. 727**: `= exp(∓(x ∧ ξ))`, the two-dimensional Clifford–Fourier kernel
`exp(±(ξ ∧ x))`, everywhere. -/
theorem section_6_1_exp {σ : ℝ} (hσ : σ ^ 2 = 1) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    evenCliffordFourierKernel 2 σ (x, ξ) = cliffordC 2 (planeExp (σ * wedge12 ξ x)) := sorry

/-- **[BDeSS10, §6.2], p. 727**: `c_4 = 1` and `Q(k) = k + 1`. -/
theorem section_6_2_constants :
    evenDimConstant 4 = 1 ∧ ∀ k, oddShiftProduct (4 / 2 - 1) k = k + 1 := sorry

/-- **[BDeSS10, §6.2], p. 727**: `Γ_ξ[ξ] = (m − 1) ξ`. -/
theorem section_6_2_gamma_vector (x ξ : EuclideanSpace ℝ (Fin m)) :
    kernelGamma (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      cliffordC m (euclideanVec p.2)) (x, ξ) = cliffordC m (((m : ℝ) - 1) • euclideanVec ξ) := sorry

/-- **[BDeSS10, §6.2], p. 727**: `Γ_ξ[⟨ξ, x⟩] = x ∧ ξ`. -/
theorem section_6_2_gamma_inner (x ξ : EuclideanSpace ℝ (Fin m)) :
    kernelGamma (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      cliffordC m (⟪p.2, p.1⟫ • 1)) (x, ξ) = cliffordC m (euclideanWedge x ξ) := sorry

/-- **[BDeSS10, (11)], p. 727**: `Γ_ξ[ξ ∧ x] = Γ_ξ[ξx + ⟨ξ, x⟩] = 3ξx + x ∧ ξ
= −3⟨ξ, x⟩ + 2(ξ ∧ x)` for `m = 4`. -/
theorem equation_11 (x ξ : EuclideanSpace ℝ (Fin 4)) :
    kernelGamma (fun p => cliffordC 4 (euclideanVec p.2 * euclideanVec p.1 + ⟪p.2,
        p.1⟫ • 1)) (x, ξ) =
        cliffordC 4 ((3 : ℝ) • (euclideanVec ξ * euclideanVec x) + euclideanWedge x ξ) ∧
      kernelGamma (fun p => cliffordC 4 (euclideanVec p.2 * euclideanVec p.1 + ⟪p.2,
          p.1⟫ • 1)) (x, ξ) =
        cliffordC 4 ((-3 * ⟪ξ, x⟫) • 1 + (2 : ℝ) • euclideanWedge ξ x) := sorry

/-- **[BDeSS10, §6.2], p. 727**: `Γ_ξ[|x ∧ ξ|²] = Γ_ξ[|x|²|ξ|² − ⟨x, ξ⟩²] = −2⟨x, ξ⟩ Γ_ξ[⟨x, ξ⟩]
= −2⟨x, ξ⟩(x ∧ ξ)`. -/
theorem section_6_2_gamma_wedgeSq (x ξ : EuclideanSpace ℝ (Fin m)) :
    kernelGamma (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cliffordC m ((‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) • 1)) (x, ξ) =
        (-2 * ⟪x, ξ⟫) • kernelGamma (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          cliffordC m (⟪p.1, p.2⟫ • 1)) (x, ξ) ∧
      kernelGamma (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          cliffordC m ((‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) • 1)) (x, ξ) =
        cliffordC m ((-2 * ⟪x, ξ⟫) • euclideanWedge x ξ) := sorry

/-- **[BDeSS10, §6.2], p. 727**: `Γ_ξ[|x ∧ ξ|²] = 2|x ∧ ξ| Γ_ξ[|x ∧ ξ|]`. -/
theorem section_6_2_gamma_chain {x ξ : EuclideanSpace ℝ (Fin m)} (hw : 0 < wedgeNormSq x ξ) :
    kernelGamma (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cliffordC m (wedgeNormSq p.1 p.2 • 1)) (x, ξ) =
      (2 * √(wedgeNormSq x ξ)) • kernelGamma
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          cliffordC m (√(wedgeNormSq p.1 p.2) • 1)) (x, ξ) := sorry

/-- **[BDeSS10, (12)], p. 727**: `Γ_ξ[|x ∧ ξ|] = ⟨x, ξ⟩(ξ ∧ x)/|x ∧ ξ|`. -/
theorem equation_12 {x ξ : EuclideanSpace ℝ (Fin m)} (hw : 0 < wedgeNormSq x ξ) :
    kernelGamma (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        cliffordC m (√(wedgeNormSq p.1 p.2) • 1)) (x, ξ) =
      cliffordC m ((⟪x, ξ⟫ / √(wedgeNormSq x ξ)) • euclideanWedge ξ x) := sorry

/-- **[BDeSS10, §6.2], p. 727**: `J_ν′(z) = J_{ν−1}(z) − (ν/z) J_ν(z)`. -/
theorem section_6_2_bessel_deriv {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    HasDerivAt (besselJ ν) (besselJ (ν - 1) z - ν / z * besselJ ν z) z := sorry

/-- **[BDeSS10, §6.2], p. 727**: `J_{ν−1}(z) − 2(ν/z) J_ν(z) = −J_{ν+1}(z)`. -/
theorem section_6_2_bessel_recurrence {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    besselJ (ν - 1) z - 2 * ν / z * besselJ ν z = -besselJ (ν + 1) z := sorry

/-- **[BDeSS10, §6.2], p. 727**: `(I+S)/2 [J(x ∧ ξ)] = √(π/2)|x ∧ ξ|^{−1/2} J_{1/2}(|x ∧ ξ|)` for
`m = 4`. -/
theorem section_6_2_even_part {x ξ : EuclideanSpace ℝ (Fin 4)} (hw : 0 < wedgeNormSq x ξ) :
    kernelEvenPart (fourierBesselKernel 4) (x, ξ) =
      cliffordC 4
        ((√(π / 2) * √(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ) * besselJ (1 / 2) √(wedgeNormSq x ξ)) • 1) := sorry

/-- **[BDeSS10, §6.2], p. 727**: `Q(−Γ_ξ)(I+S)/2[J(x ∧ ξ)] = √(π/2)|x ∧ ξ|^{−1/2} (J_{1/2}(|x ∧ ξ|)
+ (ξ ∧ x)/|x ∧ ξ| J_{3/2}(|x ∧ ξ|)⟨x, ξ⟩)` for `m = 4`. -/
theorem section_6_2_even {x ξ : EuclideanSpace ℝ (Fin 4)} (hw : 0 < wedgeNormSq x ξ) :
    kernelOddShift 1 0 (kernelEvenPart (fourierBesselKernel 4)) (x, ξ) =
      cliffordC 4 ((√(π / 2) * √(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ)) •
        (besselJ (1 / 2) √(wedgeNormSq x ξ) • 1 +
          (besselJ (3 / 2) √(wedgeNormSq x ξ) * ⟪x, ξ⟫ / √(wedgeNormSq x ξ)) •
              euclideanWedge ξ x)) := sorry

/-- **[BDeSS10, §6.2], p. 727**: `(I−S)/2 [J(x ∧ ξ)] = √(π/2)|x ∧ ξ|^{−3/2} J_{3/2}(|x ∧ ξ|)(x ∧ ξ)`
for `m = 4`. -/
theorem section_6_2_odd_part {x ξ : EuclideanSpace ℝ (Fin 4)} (hw : 0 < wedgeNormSq x ξ) :
    kernelOddPart (fourierBesselKernel 4) (x, ξ) =
      cliffordC 4
        ((√(π / 2) * √(wedgeNormSq x ξ) ^ (-3 / 2 : ℝ) * besselJ (3 / 2) √(wedgeNormSq x ξ)) •
          euclideanWedge x ξ) := sorry

/-- **[BDeSS10, §6.2], p. 727**: `Q(−Γ_ξ + I)(I−S)/2[J(x ∧ ξ)] = (−Γ_ξ + 2I)[…]
= −√(π/2)|x ∧ ξ|^{−1/2} J_{1/2}(|x ∧ ξ|)⟨x, ξ⟩` for `m = 4`. -/
theorem section_6_2_odd {x ξ : EuclideanSpace ℝ (Fin 4)} (hw : 0 < wedgeNormSq x ξ) :
    kernelOddShift 1 1 (kernelOddPart (fourierBesselKernel 4)) (x, ξ) =
      cliffordC 4 ((-(√(π / 2) * √(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ) *
        besselJ (1 / 2) √(wedgeNormSq x ξ) * ⟪x, ξ⟫)) • 1) := sorry

/-- **[BDeSS10, §6.2], p. 727**: the kernel of `𝓕_{𝓗^±}` for `m = 4`,
`√(π/2)|x ∧ ξ|^{−1/2}((1 ± ⟨x, ξ⟩) J_{1/2}(|x ∧ ξ|) + (ξ ∧ x)/|x ∧ ξ| J_{3/2}(|x ∧ ξ|)⟨x, ξ⟩)`. -/
theorem section_6_2_kernel (σ : ℝ) {x ξ : EuclideanSpace ℝ (Fin 4)} (hw : 0 < wedgeNormSq x ξ) :
    evenCliffordFourierKernel 4 σ (x, ξ) =
      cliffordC 4 ((√(π / 2) * √(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ)) •
        (((1 + σ * ⟪x, ξ⟫) * besselJ (1 / 2) √(wedgeNormSq x ξ)) • 1 +
          (besselJ (3 / 2) √(wedgeNormSq x ξ) * ⟪x, ξ⟫ / √(wedgeNormSq x ξ)) •
              euclideanWedge ξ x)) := sorry

/-- **[BDeSS10, §6.3], p. 727**: the kernel of `𝓕_{𝓗^±}` for `m = 6`,
`√(π/2){|x ∧ ξ|^{−1/2}(J_{1/2} + ⟨x,ξ⟩²/|x ∧ ξ| J_{3/2}) ± |x ∧ ξ|^{−3/2}(2⟨x,ξ⟩J_{3/2}
+ (ξ ∧ x)J_{3/2} + ⟨x,ξ⟩²/|x ∧ ξ| (ξ ∧ x) J_{5/2})}`, the Bessel functions at `|x ∧ ξ|`. -/
theorem section_6_3_kernel (σ : ℝ) {x ξ : EuclideanSpace ℝ (Fin 6)} (hw : 0 < wedgeNormSq x ξ) :
    evenCliffordFourierKernel 6 σ (x, ξ) =
      cliffordC 6 (√(π / 2) •
        ((√(wedgeNormSq x ξ) ^ (-1 / 2 : ℝ) * (besselJ (1 / 2) √(wedgeNormSq x ξ) +
              ⟪x, ξ⟫ ^ 2 / √(wedgeNormSq x ξ) * besselJ (3 / 2) √(wedgeNormSq x ξ)) +
            σ * (√(wedgeNormSq x ξ) ^ (-3 / 2 : ℝ) *
              (2 * ⟪x, ξ⟫ * besselJ (3 / 2) √(wedgeNormSq x ξ)))) • 1 +
          (σ * (√(wedgeNormSq x ξ) ^ (-3 / 2 : ℝ) * (besselJ (3 / 2) √(wedgeNormSq x ξ) +
            ⟪x, ξ⟫ ^ 2 / √(wedgeNormSq x ξ) * besselJ (5 / 2) √(wedgeNormSq x ξ)))) •
                euclideanWedge ξ x)) := sorry

/-- **[BDeSS10, §6.3], p. 727**: `c_6 = 1/3` and `Q(k) = (k + 1)(k + 3)`. -/
theorem section_6_3_constants :
    evenDimConstant 6 = 1 / 3 ∧ ∀ k, oddShiftProduct (6 / 2 - 1) k = (k + 1) * (k + 3) := sorry

end CliffordAnalysis.Comparator.BDeSS10

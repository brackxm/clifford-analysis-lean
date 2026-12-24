/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.GeneralizedPower.GaussianFundamentalSolution

/-!
# The comparator challenge: [PS09]

Generated from `CliffordAnalysis/Literature/PenaPenaSommen2009MonogenicGaussian.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Set Complex Finset

open scoped ContDiff Nat Real

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.PS09

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## §1: the introduction -/

/-- **[PS09, p. 2]**: the Gaussian fundamental solution `E(x) = x̄/|x|^{m+1} + M(x)`, `M` entire
two-sided monogenic (`proposition_3`), satisfies `|E(x)| ≤ C exp(−|x|²/2)` for `|x₀| ≤ K`, `|x| ≥ R`. -/
theorem introduction_estimate {m : ℕ} (hm : Odd m) {K R : ℝ} (hK : 0 < K) (hR : 0 < R) :
    ∃ C, ∀ p : ℝ × EuclideanPoint m, |p.1| ≤ K → R ≤ ckNorm p →
      cliffordAbs (ckCauchyKernel m p + gaussianFundamentalRemainder m p) ≤
        C * Real.exp (-ckNorm p ^ 2 / 2) := sorry

/-! ## §3: Fueter's theorem -/

/-- **[PS09, p. 5]** ([Som00]): for odd `m`, `f = u + iv` holomorphic in an open `Ξ ⊂ ℂ₊` and `Pₖ`
homogeneous monogenic of degree `k`, `Ft[f(z), Pₖ(x)] = Δₓ^{k+(m−1)/2}[(u(x₀, r) + ω v(x₀, r))
Pₖ(x)]` is monogenic in `Ω̃`. -/
theorem section_3_fueter {m k : ℕ} (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (fueterTransform m k f P) (radialAxialDomain m (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS09, (3)], p. 5**: `(A + ωB) Pₖ` is monogenic in `Ω̃` if and only if
`∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B`, `∂ₓ₀B + ∂ᵣA = 0`. -/
theorem equation_3 {m k : ℕ} (hm : 1 ≤ m) {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hP0 : P ≠ 0) {A B : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ ∞ A Ξ) (hB : ContDiffOn ℝ ∞ B Ξ) :
    SmoothCKMonogenicOnNhd (radialAxialMul m A B (cliffordPolynomialRealize m P))
        (radialAxialDomain m Ξ) ↔
      ∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + m - 1) / t 1 * B t ∧
        coordDeriv 0 B t + coordDeriv 1 A t = 0 := sorry

/-- **[PS09, pp. 5–6]** ([PQS06]): `Ft[f, Pₖ] = (A + ωB) Pₖ` with
`A = (2k + m − 1)!! D_r(k + (m−1)/2){u}`, `B = (2k + m − 1)!! D^r(k + (m−1)/2){v}`. -/
theorem section_3_closed_form {m k : ℕ} (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    EqOn (fueterTransform m k f P)
      (radialAxialMul m
        (fun t => ((2 * k + m - 1)‼ : ℝ) * (invCoordDeriv 1)^[k + (m - 1) / 2] (holPlaneRe f) t)
        (fun t => ((2 * k + m - 1)‼ : ℝ) * (derivInvCoord 1)^[k + (m - 1) / 2] (holPlaneIm f) t)
        (cliffordPolynomialRealize m P)) (radialAxialDomain m (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS09, p. 6, (i)]**: `D^r(n){∂ᵣf} = ∂ᵣ D_r(n){f}`. -/
theorem section_3_i {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t 1 ≠ 0)
    {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n] (coordDeriv 1 f)) (coordDeriv 1 ((invCoordDeriv 1)^[n] f)) Ω := sorry

/-- **[PS09, p. 6, (ii)]**: `D_r(n){∂ᵣf} − ∂ᵣ D^r(n){f} = (2n/r) D^r(n){f}`. -/
theorem section_3_ii {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t 1 ≠ 0)
    {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (fun t => (invCoordDeriv 1)^[n] (coordDeriv 1 f) t -
        coordDeriv 1 ((derivInvCoord 1)^[n] f) t)
      (fun t => 2 * n / t 1 * (derivInvCoord 1)^[n] f t) Ω := sorry

/-- **[PS09, p. 6, (iii)]**: `D_r(n){fg} = ∑_ν C(n, ν) D_r(n − ν){f} D_r(ν){g}`. -/
theorem section_3_iii {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t 1 ≠ 0)
    {f g : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] (fun t => f t * g t))
      (fun t => ∑ ν ∈ range (n + 1), (n.choose ν : ℝ) * (invCoordDeriv 1)^[n - ν] f t *
        (invCoordDeriv 1)^[ν] g t) Ω := sorry

/-- **[PS09, p. 6, (iv)]**: `D^r(n){fg} = ∑_ν C(n, ν) D_r(n − ν){f} D^r(ν){g}`. -/
theorem section_3_iv {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t 1 ≠ 0)
    {f g : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n] (fun t => f t * g t))
      (fun t => ∑ ν ∈ range (n + 1), (n.choose ν : ℝ) * (invCoordDeriv 1)^[n - ν] f t *
        (derivInvCoord 1)^[ν] g t) Ω := sorry

/-- **[PS09, p. 6]**: for `u + iv` holomorphic, `A = D_r(K){u}`, `B = D^r(K){v}` satisfy
`∂ₓ₀A − ∂ᵣB = (2K/r) B`, `∂ₓ₀B + ∂ᵣA = 0` (with `2K = 2k + m − 1` this is (3)). -/
theorem section_3_vekua {K : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, t 1 ≠ 0)
    {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 u t - coordDeriv 1 v t = 0)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 v t + coordDeriv 1 u t = 0) :
    (∀ t ∈ Ξ, coordDeriv 0 ((invCoordDeriv 1)^[K] u) t - coordDeriv 1 ((derivInvCoord 1)^[K] v) t =
      2 * K / t 1 * (derivInvCoord 1)^[K] v t) ∧
    (∀ t ∈ Ξ, coordDeriv 0 ((derivInvCoord 1)^[K] v) t + coordDeriv 1 ((invCoordDeriv 1)^[K] u) t = 0) := sorry

/-- **[PS09, p. 7]**: `Ft[cf(z), Pₖ] = c Ft[f(z), Pₖ]`, `c ∈ ℝ`. -/
theorem section_3_smul {m k : ℕ} (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (c : ℝ) :
    EqOn (fueterTransform m k (fun z => c * f z) P) (c • fueterTransform m k f P)
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS09, p. 7]**: `Ft[f(z) + g(z), Pₖ] = Ft[f(z), Pₖ] + Ft[g(z), Pₖ]`. -/
theorem section_3_add {m k : ℕ} (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ) (hg : DifferentiableOn ℂ g Ξ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    EqOn (fueterTransform m k (fun z => f z + g z) P)
      (fueterTransform m k f P + fueterTransform m k g P) (radialAxialDomain m (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS09, p. 7]**: `Ft[if(z), Pₖ] ≠ i Ft[f(z), Pₖ]`: for `m = 3`, `Ft[z, 1] = 0` while
`Ft[iz, 1](x) ≠ 0` for `x ≠ 0`. -/
theorem section_3_I_mul {p : ℝ × EuclideanPoint 3} (hp : p.2 ≠ 0) :
    fueterTransform 3 0 (· ^ 1) 1 = 0 ∧ fueterTransform 3 0 (fun z => I * z) 1 p ≠ 0 := sorry

/-- **[PS09, p. 7]**: for `k = 0`, `Ft[f(z), 1] ∂ₓ̄ = 0` in `Ω̃` (`∂ₓ̄ Ft[f(z), 1] = 0` is
`section_3_fueter`). -/
theorem section_3_two_sided {m : ℕ} (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m (planeToC ⁻¹' Ξ)) :
    smoothCKRightDirac (fueterTransform m 0 f 1) p = 0 := sorry

/-! ### Examples -/

/-- **[PS09, (4)], p. 7**: `D_r(n){r} = (−1)^{n+1} (2n − 3)!!/r^{2n−1}`. -/
theorem equation_4_left {n : ℕ} (hn : 1 ≤ n) {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) :
    (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => s 1) t =
      (-1) ^ (n + 1) * ((2 * n - 3)‼ : ℝ) / t 1 ^ (2 * n - 1) := sorry

/-- **[PS09, (4)], p. 7**: `D^r(n){x₀} = (−1)ⁿ (2n − 1)!! x₀/r^{2n}`. -/
theorem equation_4_right (n : ℕ) {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) :
    (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => s 0) t =
      (-1) ^ n * ((2 * n - 1)‼ : ℝ) * t 0 / t 1 ^ (2 * n) := sorry

/-- **[PS09, Example 1], p. 7**: `Ft[iz, Pₖ](x) = (−1)^{k+(m−1)/2} (2k + m − 1)!! (2k + m − 4)!!
(1/r^{2k+m−2} + (2k + m − 2) x₀ x/r^{2k+m}) Pₖ(x)`, `x ≠ 0`. -/
theorem example_1 {m k : ℕ} (hm : Odd m) (hk : 3 ≤ 2 * k + m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m k (fun z => I * z) P p =
      ((-1) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) * ((2 * k + m - 4)‼ : ℝ)) •
        ((1 / √(euclideanNormSq p.2) ^ (2 * k + m - 2)) • (1 : EuclideanCliffordAlgebra m) +
          (((2 * k + m - 2 : ℕ) : ℝ) * p.1 / √(euclideanNormSq p.2) ^ (2 * k + m)) •
            CliffordAlgebra.ι (euclideanQuadraticForm m) p.2) *
        cliffordPolynomialRealize m P p.2 := sorry

/-- **[PS09, (5)], p. 7**: `D_r(n){x₀/(x₀² + r²)} = (−1)ⁿ 2ⁿ n! x₀/(x₀² + r²)^{n+1}`. -/
theorem equation_5 (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => s 0 / (s 0 ^ 2 + s 1 ^ 2)))
      (fun s => (-1) ^ n * 2 ^ n * n.factorial * s 0 / (s 0 ^ 2 + s 1 ^ 2) ^ (n + 1))
      {s | s 1 ≠ 0} := sorry

/-- **[PS09, (6)], p. 7**: `D^r(n){r/(x₀² + r²)} = (−1)ⁿ 2ⁿ n! r/(x₀² + r²)^{n+1}`. -/
theorem equation_6 (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => s 1 / (s 0 ^ 2 + s 1 ^ 2)))
      (fun s => (-1) ^ n * 2 ^ n * n.factorial * s 1 / (s 0 ^ 2 + s 1 ^ 2) ^ (n + 1))
      {s | s 1 ≠ 0} := sorry

/-- **[PS09, Example 2], p. 8**: `Ft[1/z, Pₖ](x) = (−1)^{k+(m−1)/2} ((2k + m − 1)!!)²
x̄/|x|^{2k+m+1} Pₖ(x)`, `x ≠ 0`. -/
theorem example_2 {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m k (fun z => z⁻¹) P p =
      ((-1) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) ^ 2 / ckNorm p ^ (2 * k + m + 1)) •
        ckParavectorConj p * cliffordPolynomialRealize m P p.2 := sorry

/-- **[PS09, p. 8]** (the CK extension, for polynomials): `CK[f] = ∑ₙ (−x₀)ⁿ/n! ∂ₓⁿ f`. -/
theorem section_3_ck_series {m : ℕ} (g : CliffordPolynomial m) :
    ckExtension g = ∑ j ∈ range (polynomialDiracNilpotenceIndex g + 1), ckSeriesTerm j g := sorry

/-- **[PS09, p. 8]**: `CK[f]` is a monogenic extension of `f` and the only one. -/
theorem section_3_ck_unique {m : ℕ} (g : CliffordPolynomial m) (F : CKPolynomial m)
    (hF : ckDirac F = 0) (hg : ckBoundaryEval F = g) : F = ckExtension g := sorry

/-- **[PS09, Example 3], p. 8**: for `f(z) = zⁿ`, `u(x₀, r) + ω v(x₀, r) = ∑_ν C(n, ν) x₀^{n−ν} xᵛ`. -/
theorem example_3_axial {m : ℕ} (n : ℕ) (p : ℝ × EuclideanPoint m) :
    radialAxialMul m (holPlaneRe (· ^ n)) (holPlaneIm (· ^ n)) (fun _ => 1) p =
      ∑ ν ∈ range (n + 1), ((n.choose ν : ℝ) * p.1 ^ (n - ν)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) p.2 ^ ν := sorry

/-- **[PS09, Example 3], p. 8**: `Ft[zⁿ, Pₖ]` is a homogeneous monogenic polynomial of degree
`n − k − m + 1` whose restriction to `x₀ = 0` is `c x^{n−(2k+m−1)} Pₖ(x)`, `c ∈ ℝ`, and which is
therefore `c CK[x^{n−(2k+m−1)} Pₖ]`. -/
theorem example_3 {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {n : ℕ} (hn : 2 * k + m - 1 ≤ n) :
    ∃ (Q : CKPolynomial m) (c : ℝ), fueterTransform m k (· ^ n) P = ckRealize m Q ∧
      Q ∈ homogeneousCKMonogenicSubmodule m (n + 1 - k - m) ∧
      ckBoundaryEval Q = c • polynomialPositionPower (n - (2 * k + m - 1)) P ∧
      Q = c • ckExtension (polynomialPositionPower (n - (2 * k + m - 1)) P) := sorry

/-- **[PS09, Example 3], p. 8**: `Ft[zⁿ, Pₖ] = 0` for `n < 2k + m − 1` (the degree would be
negative). -/
theorem example_3_low {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {n : ℕ} (hn : n < 2 * k + m - 1) :
    fueterTransform m k (· ^ n) P = 0 := sorry

/-- **[PS09, Proposition 1], p. 8**: for odd `m` and `H(z) = ∑ₙ cₙ zⁿ` entire with `cₙ ∈ ℝ`,
`Ft[H(z), Pₖ(x)]` is (off the axis) the entire monogenic function
`∑_{n ≥ 2k+m−1} Cₙ CK[x^{n−(2k+m−1)} Pₖ(x)]`, `Cₙ ∈ ℝ`. -/
theorem proposition_1 {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {c : ℕ → ℝ} {H : ℂ → ℂ}
    (hH : ∀ z, HasSum (fun n => ((c n : ℝ) : ℂ) * z ^ n) (H z)) :
    SmoothCKMonogenicOnNhd (fueterEntireSeries m k c P) univ ∧
      (∀ p, HasSum (fun s => (c (s + (2 * k + m - 1)) * fueterPowerConstant m k s) •
          𝔈 m (ckRealize m (ckExtension (polynomialPositionPower s P)) p))
        (𝔈 m (fueterEntireSeries m k c P p))) ∧
      EqOn (fueterTransform m k H P) (fueterEntireSeries m k c P) {p | p.2 ≠ 0} := sorry

/-! ## §4: the monogenic Gaussian distribution -/

/-- **[PS09, p. 9]** ([DSS92]): `CK[exp(−|x|²/2)](x) = exp(−|x|²/2) ∑ₙ x₀ⁿ/n! Hₙ(x)`. -/
theorem section_4_series {m : ℕ} (hm : 1 ≤ m) (p : ℝ × EuclideanPoint m) :
    HasSum (fun s => (p.1 ^ s / s.factorial) • 𝔈 m
        (gaussian p.2 • cliffordPolynomialRealize m (cliffordHermite s 1) p.2))
      (𝔈 m (ckGaussianExtension m p)) := sorry

/-- **[PS09, p. 9]**: `H_{n+1}(x) = x Hₙ(x) − ∂ₓHₙ(x)`. -/
theorem section_4_recurrence {m : ℕ} (s : ℕ) :
    cliffordHermite (s + 1) (1 : CliffordPolynomial m) =
      polynomialPosition (cliffordHermite s 1) - polynomialDirac (cliffordHermite s 1) := sorry

/-- **[PS09, p. 9]**: `H_{2n}(x) = ∑_ν C(n, ν) cₙ(ν) x^{2(n−ν)}`, `cₙ(ν) = ∏_{l=1}^ν (m + 2(n − l))`. -/
theorem section_4_even {m : ℕ} (n : ℕ) :
    cliffordHermite (2 * n) (1 : CliffordPolynomial m) =
      ∑ ν ∈ range (n + 1), ((n.choose ν : ℝ) * hermiteAxisCoeff m n ν) •
        polynomialPositionPower (2 * (n - ν)) (1 : CliffordPolynomial m) := sorry

/-- **[PS09, p. 9]**: `H_{2n+1}(x) = ∑_ν C(n, ν) c_{n+1}(ν) x^{2(n−ν)+1}`. -/
theorem section_4_odd {m : ℕ} (n : ℕ) :
    cliffordHermite (2 * n + 1) (1 : CliffordPolynomial m) =
      ∑ ν ∈ range (n + 1), ((n.choose ν : ℝ) * hermiteAxisCoeff m (n + 1) ν) •
        polynomialPositionPower (2 * (n - ν) + 1) (1 : CliffordPolynomial m) := sorry

/-- **[PS09, p. 9]**: `CK[exp(−|x|²/2)](x)|_{x=0} = ∑ₙ x₀^{2n}/(2n)! cₙ(n)`. -/
theorem section_4_axis_series {m : ℕ} (hm : 1 ≤ m) (x₀ : ℝ) :
    HasSum (fun n => (x₀ ^ (2 * n) / (2 * n).factorial * hermiteAxisCoeff m n n) •
        𝔈 m (1 : EuclideanCliffordAlgebra m)) (𝔈 m (ckGaussianExtension m (x₀, 0))) := sorry

/-- **[PS09, p. 9]**: for odd `m = 2M + 1`, `∑ₙ cₙ(n) x₀^{2n}/(2n)!` is the Taylor series of
`exp(x₀²/2)(1 + ∑_{n=1}^M ∏_{ν=1}^n (m − (2ν − 1)) x₀^{2n}/(2n)!)`. -/
theorem section_4_taylor (M : ℕ) (x₀ : ℝ) :
    HasSum (fun n => x₀ ^ (2 * n) / (2 * n).factorial * oddRisingCoeff (2 * M + 1) n)
      (Real.exp (x₀ ^ 2 / 2) *
        (1 + ∑ n ∈ Icc 1 M, oddFallingCoeff (2 * M + 1) n * x₀ ^ (2 * n) / (2 * n).factorial)) := sorry

/-- **[PS09, p. 9]**: for odd `m`, `CK[exp(−|x|²/2)](x)|_{x=0}
= exp(x₀²/2)(1 + ∑_{n=1}^{(m−1)/2} ∏_{ν=1}^n (m − (2ν − 1)) x₀^{2n}/(2n)!)`. -/
theorem section_4_axis (M : ℕ) (x₀ : ℝ) :
    ckGaussianExtension (2 * M + 1) (x₀, 0) =
      (Real.exp (x₀ ^ 2 / 2) * (1 + ∑ n ∈ Icc 1 M,
        (∏ ν ∈ Icc 1 n, (((2 * M + 1 : ℕ) : ℝ) - (2 * ν - 1))) * x₀ ^ (2 * n) /
          (2 * n).factorial)) • (1 : EuclideanCliffordAlgebra (2 * M + 1)) := sorry

/-- **[PS09, (7)], p. 10**: `D_r(n){exp((x₀² − r²)/2)} = (−1)ⁿ exp((x₀² − r²)/2)`. -/
theorem equation_7 (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2)))
      (fun s => (-1) ^ n * Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2)) {s | s 1 ≠ 0} := sorry

/-- **[PS09, (8)], p. 10**: `D_r(n){cos(x₀r)} = ∑_{ν=1}^n a_ν^{(n)} x₀ᵛ/r^{2n−ν} cos(x₀r + νπ/2)`. -/
theorem equation_8 {n : ℕ} (hn : 1 ≤ n) {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) :
    (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.cos (s 0 * s 1)) t =
      ∑ ν ∈ Icc 1 n, invCoordDerivCoeff n ν * t 0 ^ ν / t 1 ^ (2 * n - ν) *
        Real.cos (t 0 * t 1 + ν * π / 2) := sorry

/-- **[PS09, (9)], p. 10**: `D_r(n){sin(x₀r)} = ∑_{ν=1}^n a_ν^{(n)} x₀ᵛ/r^{2n−ν} sin(x₀r + νπ/2)`. -/
theorem equation_9 {n : ℕ} (hn : 1 ≤ n) {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) :
    (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)) t =
      ∑ ν ∈ Icc 1 n, invCoordDerivCoeff n ν * t 0 ^ ν / t 1 ^ (2 * n - ν) *
        Real.sin (t 0 * t 1 + ν * π / 2) := sorry

/-- **[PS09, (10)], p. 10**:
`D^r(n){sin(x₀r)} = ∑_{ν=0}^n a_{ν+1}^{(n+1)} x₀ᵛ/r^{2n−ν} sin(x₀r + νπ/2)`. -/
theorem equation_10 (n : ℕ) {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) :
    (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)) t =
      ∑ ν ∈ range (n + 1), invCoordDerivCoeff (n + 1) (ν + 1) * t 0 ^ ν / t 1 ^ (2 * n - ν) *
        Real.sin (t 0 * t 1 + ν * π / 2) := sorry

/-- **[PS09, p. 10]**: `a_1^{(n)} = (−1)^{n+1} (2n − 3)!!`. -/
theorem section_4_coeff_one {n : ℕ} (hn : 1 ≤ n) :
    invCoordDerivCoeff n 1 = (-1) ^ (n + 1) * ((2 * n - 3)‼ : ℝ) := sorry

/-- **[PS09, p. 10]**: `a_ν^{(n+1)} = −(2n − ν) a_ν^{(n)} + a_{ν−1}^{(n)}`, `ν = 2, …, n`. -/
theorem section_4_coeff_rec {n ν : ℕ} (hν : 2 ≤ ν) :
    invCoordDerivCoeff (n + 1) ν =
      -((2 * n : ℝ) - ν) * invCoordDerivCoeff n ν + invCoordDerivCoeff n (ν - 1) := sorry

/-- **[PS09, p. 10]**: `a_n^{(n)} = 1`. -/
theorem section_4_coeff_self (n : ℕ) : invCoordDerivCoeff n n = 1 := sorry

/-- **[PS09, p. 10]**: `D_r(n){exp((x₀² − r²)/2) cos(x₀r)}
= exp((x₀² − r²)/2) ∑_ν C(n, ν) (−1)^{n−ν} D_r(ν){cos(x₀r)}`. -/
theorem section_4_leibniz_cos (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n]
        (fun s : Fin 2 → ℝ => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * Real.cos (s 0 * s 1)))
      (fun s => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * ∑ ν ∈ range (n + 1),
        (n.choose ν : ℝ) * (-1) ^ (n - ν) *
          (invCoordDeriv 1)^[ν] (fun s : Fin 2 → ℝ => Real.cos (s 0 * s 1)) s)
      {s | s 1 ≠ 0} := sorry

/-- **[PS09, p. 10]**: `D^r(n){exp((x₀² − r²)/2) sin(x₀r)}
= exp((x₀² − r²)/2) ∑_ν C(n, ν) (−1)^{n−ν} D^r(ν){sin(x₀r)}`. -/
theorem section_4_leibniz_sin (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n]
        (fun s : Fin 2 → ℝ => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * Real.sin (s 0 * s 1)))
      (fun s => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * ∑ ν ∈ range (n + 1),
        (n.choose ν : ℝ) * (-1) ^ (n - ν) *
          (derivInvCoord 1)^[ν] (fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)) s)
      {s | s 1 ≠ 0} := sorry

/-- **[PS09, p. 11]**: `Ft[exp(z²/2), Pₖ](x) = (2k + m − 1)!! exp((x₀² − r²)/2)
(∑_ν C(K, ν)(−1)^{K−ν} D_r(ν){cos(x₀r)} + ω ∑_ν C(K, ν)(−1)^{K−ν} D^r(ν){sin(x₀r)}) Pₖ(x)`,
`K = k + (m − 1)/2`, `x ≠ 0`. -/
theorem section_4_fueter_gaussian {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m k (fun z => Complex.exp (z ^ 2 / 2)) P p =
      (((2 * k + m - 1)‼ : ℝ) * Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2)) •
        ((∑ ν ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose ν : ℝ) *
            (-1) ^ (k + (m - 1) / 2 - ν) * (invCoordDeriv 1)^[ν]
              (fun s : Fin 2 → ℝ => Real.cos (s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
              (1 : EuclideanCliffordAlgebra m) +
          (∑ ν ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose ν : ℝ) *
            (-1) ^ (k + (m - 1) / 2 - ν) * (derivInvCoord 1)^[ν]
              (fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
            ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) p.2)) *
          cliffordPolynomialRealize m P p.2 := sorry

/-- **[PS09, p. 11]**: for `k = 0` the restriction of `Ft[exp(z²/2), Pₖ]` to `x₀ = 0` is
`(−1)^{(m−1)/2} (2k + m − 1)!! exp(−|x|²/2)`. -/
theorem section_4_restriction {m : ℕ} (hm : Odd m) {x : EuclideanPoint m} (hx : x ≠ 0) :
    fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2)) 1 (0, x) =
      ((-1) ^ ((m - 1) / 2) * ((m - 1)‼ : ℝ) * gaussian x) • (1 : EuclideanCliffordAlgebra m) := sorry

/-- **[PS09, Proposition 2], p. 11**, `x ≠ 0`: for odd `m`,
`CK[exp(−|x|²/2)](x) = (−1)^{(m−1)/2} Ft[exp(z²/2), 1](x)/(m − 1)!!`. -/
theorem proposition_2 {m : ℕ} (hm : Odd m) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    ckGaussianExtension m p =
      ((-1) ^ ((m - 1) / 2) / ((m - 1)‼ : ℝ)) •
        fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2)) 1 p := sorry

/-- **[PS09, Proposition 2], p. 11**, `x = 0`: for odd `m = 2M + 1`,
`CK[exp(−|x|²/2)](x) = exp(x₀²/2)(1 + ∑_{n=1}^M ∏_{ν=1}^n (m − (2ν − 1)) x₀^{2n}/(2n)!)`. -/
theorem proposition_2_axis (M : ℕ) (x₀ : ℝ) :
    ckGaussianExtension (2 * M + 1) (x₀, 0) =
      (Real.exp (x₀ ^ 2 / 2) * (1 + ∑ n ∈ Icc 1 M,
        (∏ ν ∈ Icc 1 n, (((2 * M + 1 : ℕ) : ℝ) - (2 * ν - 1))) * x₀ ^ (2 * n) /
          (2 * n).factorial)) • (1 : EuclideanCliffordAlgebra (2 * M + 1)) := sorry

/-- **[PS09, p. 11]**, `m = 3`, `x ≠ 0`: `CK[exp(−|x|²/2)](x) = exp((x₀² − r²)/2)
(cos(x₀r) + (x₀/r) sin(x₀r) + ω (sin(x₀r) + sin(x₀r)/r² − (x₀/r) cos(x₀r)))`. -/
theorem section_4_three {p : ℝ × EuclideanPoint 3} (hp : p.2 ≠ 0) :
    ckGaussianExtension 3 p =
      Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2) •
        ((Real.cos (p.1 * √(euclideanNormSq p.2)) +
            p.1 / √(euclideanNormSq p.2) * Real.sin (p.1 * √(euclideanNormSq p.2))) •
            (1 : EuclideanCliffordAlgebra 3) +
          (Real.sin (p.1 * √(euclideanNormSq p.2)) +
              Real.sin (p.1 * √(euclideanNormSq p.2)) / √(euclideanNormSq p.2) ^ 2 -
            p.1 / √(euclideanNormSq p.2) * Real.cos (p.1 * √(euclideanNormSq p.2))) •
            ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 3) p.2)) := sorry

/-- **[PS09, p. 11]**, `m = 3`, `x = 0`: `CK[exp(−|x|²/2)](x) = exp(x₀²/2)(1 + x₀²)`. -/
theorem section_4_three_axis (x₀ : ℝ) :
    ckGaussianExtension 3 (x₀, 0) =
      (Real.exp (x₀ ^ 2 / 2) * (1 + x₀ ^ 2)) • (1 : EuclideanCliffordAlgebra 3) := sorry

/-! ## §5: the Gaussian fundamental solution -/

/-- **[PS09, p. 12]**: `exp(z²/2)/z = exp((x² − y²)/2)/(x² + y²) (x cos(xy) + y sin(xy)
+ i(x sin(xy) − y cos(xy)))`, real part. -/
theorem section_5_re :
    holPlaneRe (fun z => Complex.exp (z ^ 2 / 2) / z) = fun s =>
      Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) *
        (s 0 * Real.cos (s 0 * s 1) + s 1 * Real.sin (s 0 * s 1)) / (s 0 ^ 2 + s 1 ^ 2) := sorry

/-- **[PS09, p. 12]**, imaginary part. -/
theorem section_5_im :
    holPlaneIm (fun z => Complex.exp (z ^ 2 / 2) / z) = fun s =>
      Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) *
        (s 0 * Real.sin (s 0 * s 1) - s 1 * Real.cos (s 0 * s 1)) / (s 0 ^ 2 + s 1 ^ 2) := sorry

/-- **[PS09, p. 12]**: `exp(z²/2)/z = 1/z + H(z)`. -/
theorem section_5_decomposition (z : ℂ) :
    Complex.exp (z ^ 2 / 2) / z = z⁻¹ + gaussianFundamentalEntire z := sorry

/-- **[PS09, p. 12]**: `H` is entire with real Taylor coefficients. -/
theorem section_5_entire (z : ℂ) :
    HasSum (fun n => (gaussianFundamentalCoeff n : ℂ) * z ^ n) (gaussianFundamentalEntire z) := sorry

/-- **[PS09, p. 12]**: `Ft[exp(z²/2)/z, 1] = (m − 1)!! (D_r((m−1)/2){e (x₀ cos(x₀r) + r sin(x₀r))/
(x₀² + r²)} + ω D^r((m−1)/2){e (x₀ sin(x₀r) − r cos(x₀r))/(x₀² + r²)})`, `e = exp((x₀² − r²)/2)`. -/
theorem section_5_explicit {m : ℕ} (hm : Odd m) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2) / z) 1 p =
      radialAxialMul m
        (fun t => ((m - 1)‼ : ℝ) * (invCoordDeriv 1)^[(m - 1) / 2] (fun s =>
          Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) *
            (s 0 * Real.cos (s 0 * s 1) + s 1 * Real.sin (s 0 * s 1)) / (s 0 ^ 2 + s 1 ^ 2)) t)
        (fun t => ((m - 1)‼ : ℝ) * (derivInvCoord 1)^[(m - 1) / 2] (fun s =>
          Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) *
            (s 0 * Real.sin (s 0 * s 1) - s 1 * Real.cos (s 0 * s 1)) / (s 0 ^ 2 + s 1 ^ 2)) t)
        (fun _ => 1) p := sorry

/-- **[PS09, p. 12]**: `Ft[exp(z²/2)/z, 1](x) = exp((x₀² − r²)/2)(α(x₀, r) + ω β(x₀, r))`, `α`, `β`
real. -/
theorem section_5_alpha_beta {m : ℕ} (hm : Odd m) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2) / z) 1 p =
      Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2) •
        (gaussianFundamentalAlpha m p • (1 : EuclideanCliffordAlgebra m) +
          gaussianFundamentalBeta m p •
            ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) p.2)) := sorry

/-- **[PS09, p. 12]**: for `K, R > 0`, `|α(x₀, r) + ω β(x₀, r)| ≤ C` for `|x₀| ≤ K`, `r ≥ R`. -/
theorem section_5_bound {m : ℕ} {K R : ℝ} (hK : 0 < K) (hR : 0 < R) :
    ∃ C, ∀ p : ℝ × EuclideanPoint m, |p.1| ≤ K → R ≤ √(euclideanNormSq p.2) →
      cliffordAbs (gaussianFundamentalAlpha m p • (1 : EuclideanCliffordAlgebra m) +
        gaussianFundamentalBeta m p •
          ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) p.2)) ≤ C := sorry

/-- **[PS09, Proposition 3], p. 13**: for odd `m`, `Ft[exp(z²/2)/z, 1]` equals, up to the constant
`(−1)^{(m−1)/2}((m − 1)!!)²`, `x̄/|x|^{m+1} + M(x)`, `M` entire two-sided monogenic. -/
theorem proposition_3 {m : ℕ} (hm : Odd m) :
    SmoothCKMonogenicOnNhd (gaussianFundamentalRemainder m) univ ∧
      (∀ p, smoothCKRightDirac (gaussianFundamentalRemainder m) p = 0) ∧
      ∀ p : ℝ × EuclideanPoint m, p.2 ≠ 0 →
        fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2) / z) 1 p =
          ((-1) ^ ((m - 1) / 2) * ((m - 1)‼ : ℝ) ^ 2) •
            (ckCauchyKernel m p + gaussianFundamentalRemainder m p) := sorry

/-- **[PS09, Proposition 3], p. 13**: for `|x₀| ≤ K` and `r ≥ R`,
`|Ft[exp(z²/2)/z, 1](x)| ≤ C exp(−r²/2)`. -/
theorem proposition_3_bound {m : ℕ} (hm : Odd m) {K R : ℝ} (hK : 0 < K) (hR : 0 < R) :
    ∃ C, ∀ p : ℝ × EuclideanPoint m, |p.1| ≤ K → R ≤ √(euclideanNormSq p.2) →
      cliffordAbs (fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2) / z) 1 p) ≤
        C * Real.exp (-(√(euclideanNormSq p.2)) ^ 2 / 2) := sorry

end CliffordAnalysis.Comparator.PS09

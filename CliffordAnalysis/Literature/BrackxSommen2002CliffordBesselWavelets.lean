/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.WaveletAdmissibility
public import CliffordAnalysis.Transform.CliffordBesselParseval

/-!
# [BS02]: Clifford–Bessel wavelets in Euclidean space

F. Brackx and F. Sommen, "Clifford–Bessel wavelets in Euclidean space," *Math. Methods Appl. Sci.*
**25** (2002), no. 16–18, 1479–1491 (doi:10.1002/mma.383, Zbl 1036.42033).  Read in full in the
authors' LaTeX source and its 15-page preprint PDF, whose page numbers the docstrings give (the
journal's pages could not be mapped); a scan of a printout of the same preprint, annotated with the
journal's name, volume and year, carries the same text and page breaks.  §1, pp. 1–2: the
one-dimensional CWT.  §2, pp. 3–5: Clifford analysis, the Cauchy transform and the projections `P^±`.
§3, pp. 5–6: the primitive Clifford–Bessel wavelet.  §4, pp. 7–9: its Fourier transform.  §5,
pp. 9–10: the basic Clifford–Bessel wavelet.  §6, pp. 10–12: the "half" Clifford–Bessel CWT.  §7,
pp. 12–14: the complete Clifford–Bessel CWT and the CK extensions.  The paper has no numbered
statements other than Properties 1–3 (p. 6); every claim-making display is stated.

The setting.  `ℝ_{0,m}` is `EuclideanCliffordAlgebra m`, `ℂ_m` the coordinates `CliffordCoordVec m`
with the conjugation `λ ↦ λ†` (`ē_j = −e_j`, `ī = −i`), points `EuclideanPoint m` (Clifford layer) or
`EuclideanSpace ℝ (Fin m)` (Fourier analysis); the paper's `m > 1` is `2 ≤ m` where it matters, `1 ≤ m`
elsewhere.  `A(r) = r^{1−m/2} J_{m/2−1}(r)` is `besselProfileA m (r²)` (`A′(r) = −r^{1−m/2}J_{m/2}(r)`),
`φ` is `besselPrimitive m` (its CK extension `besselPrimitiveCK m`, in `ℂ_m` `besselPrimitiveC m`), the
parts `A(r)` and `ωA′(r)` are `besselPrimitiveScalar m`, `besselPrimitiveVector m`; `ψ_α`, `Ψ_α`, `Ψ̃_α`
are `besselWavelet m α`, `besselWaveletScalar m α`, `besselWaveletVector m α` (in `ℂ_m`
`besselWaveletC m α`, …), `ψ̂_α` is `besselWaveletHat m α`, `χ_{1/a≤ρ≤α/a} ρ^{1−m}` is `besselShell m α a`,
`½(1 ± iξ)` is `heavisideC m (±1)`, `F^±` is `besselTwinTransform m (±1) α`, `C` is
`besselAdmissibility m α`; `f̂(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` is `cliffordHat`, `ψ^{a,b,s}` is
`cliffordSpinWaveletFamily`, `F(a, b, s) = ⟨ψ^{a,b,s}, f⟩` is `cliffordSpinWaveletTransform`, `[F, G]` is
`cliffordSpinWaveletBracket`, `ds` the Haar measure `spinHaar m` of `Axial/SpecialOrthogonalHaar.lean`.

Where the formal statement departs from the paper:

* §1 as in [BS01]: the one-dimensional CWT is the case `m = 1` of the Clifford transform, its frequency
  form read with the unitary transform `ĝ_u = (2π)^{−1/2} ĝ`; the vanishing moments for `q(x)c`, `q` a
  real polynomial of degree `≤ N`;
* the Cauchy–Riemann factorization `Δ_{m+1} = (∂_{x₀} + ∂)(∂_{x₀} − ∂)` is stated on CK polynomials; the
  Cauchy transform is monogenic off the support of a continuous density of compact support (the kernel
  `x̄/|x|^{m+1}`, the paper's `E_{m+1}` up to `a_{m+1}`); the projections `P^±` as the one-sided limits of
  the Plemelj–Sokhotski formula for Clifford-valued test functions, `P^±f = ½f ± ½H[f]` (so that
  `P⁺f + P⁻f = f`, `P⁺f − P⁻f = H[f]`); their Fourier forms on the symbols `½(1 ± iξ)`, whose sum is `1`
  and difference `iξ`, the symbol of `H`; the isomorphism `L_p ≅ H^p(ℝ^{m+1}_+)` (p. 4), quoted from
  [GM91], is not stated;
* the system of p. 5 is stated for `A`, `B` differentiable on `r > 0`, as `(∂_{x₀} + ∂)G = 0` off the
  axis; "`A` satisfies the Bessel equation" through `B = −A′` near `r`;
* the Fourier transforms of the non-integrable `φ`, `φ̄` and `A` are the distributions
  `f ↦ ∫ φ(λx) f̂(x) dx` on `ℂ_m`-valued Schwartz `f` (`λ` real; the paper's `λ > 0`), with `f` on the
  right or on the left; `(1 + iy)φ̂ = 0` as `⟨φ̂, (1 + iy)f⟩ = 0` and `φ̂(1 + iy) = 0` as
  `⟨f(1 + iy), φ̂⟩ = 0` (Clifford products do not commute); `δ(λη + u)` read through these pairings;
* `ψ_α ∈ L²` with Fourier transform `ψ̂_α`: `ψ_α(x) = (2π)^{−m} ∫ e^{i⟨x, y⟩} ψ̂_α(y) dy` pointwise, and in
  `L²` in mathlib's normalization `𝓕ψ_α(ξ) = ψ̂_α(2πξ)`; the "zero momenta of all orders" (p. 10) as
  `ψ̂_α = 0` on the unit ball, so that every derivative of `ψ̂_α` at the origin vanishes (`ψ_α` decays
  like `r^{−(m+1)/2}` and is not integrable, so the moments do not converge absolutely);
* the transforms are stated for Schwartz signals (`f ∈ L²` in the paper), `a > 0`; `F^±` for `f` with
  `P^±f̂ = f̂` (`f ∈ P^±L²`); the integrals over `Spin(m)` for `spinHaar m`, whose total mass is the
  paper's "volume(Spin(m))"; the admissibility remark (p. 12) with that mass equal to `σ(S^{m−1})`;
* typographical slips read as intended: `ξ = |y|` for `ξ = y/|y|` and `f̂(ξ)` for `f̂(y)` (p. 5),
  `exp(−⟨y, u⟩)` for `exp(−i⟨y, u⟩)` (p. 9), `[4])` (p. 11).

Not stated: the remarks on wavelet analysis and its applications (pp. 1–2), the definitions of the
Clifford group, the even subalgebra and monogenicity (p. 4).  The remark that `φ ∉ L²(ℝᵐ)` (p. 6) is
stated for `φ` in `ℂ_m`.

The section *Errata* states the printed forms that the library refutes, each proved by one
declaration (`decisions.md` D25).

This file is [BS02]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set SchwartzMap
open scoped RealInnerProductSpace
open ClassicalAnalysis

namespace CliffordAnalysis.BS02

/-! ## §1: the one-dimensional CWT (pp. 1–2) -/

section Line

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "V₁" => CliffordCoordVec 1

/-- **[BS02, §1]**, p. 2: `F(a, b) = √a ∫ ĝ(ay)‾ f̂(y) e^{iby} dy`, the unitary Fourier transform
`ĝ_u = (2π)^{−1/2} ĝ`, `a > 0`. -/
theorem section_1_frequency (g f : SchwartzMap E₁ V₁) {a : ℝ} (ha : 0 < a) (b : E₁) :
    cliffordWaveletTransform g f a b = (a ^ (((1 : ℕ) : ℝ) / 2)) • ∫ u, Complex.exp (Complex.I * ⟪b, u⟫) •
      cliffordCoordMul (cliffordDagger 1 (((2 * π) ^ (-((1 : ℕ) : ℝ) / 2)) • cliffordHat g (a • u)))
        (((2 * π) ^ (-((1 : ℕ) : ℝ) / 2)) • cliffordHat f u) :=
  cliffordWaveletTransform_eq_unitaryHat g f ha b

/-- **[BS02, §1]**, p. 2: an admissible `g ∈ L¹` has mean value zero. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BS02, §1]**, p. 2: an admissible real `g ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BS02, §1]**, p. 2: `g ∈ L¹` decays to zero at infinity, `∫_{|x|>R} |g| → 0`. -/
theorem section_1_decay {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x|}, ‖g x‖) atTop (𝓝 0) :=
  tendsto_integral_norm_abs_gt hg

/-- **[BS02, §1]**, p. 2: with vanishing moments up to degree `N` the CWT filters out polynomial
behaviour of the signal up to degree `N`. -/
theorem section_1_moments {g : SchwartzMap E₁ V₁} {N : ℕ}
    (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0) {q : E₁ → ℝ} (hq : q ∈ polyBelow 1 (N + 1)) (c : V₁)
    {a : ℝ} (ha : 0 < a) (b : E₁) : cliffordWaveletTransform g (fun x => q x • c) a b = 0 :=
  cliffordWaveletTransform_polyBelow_eq_zero hg hq c ha b

end Line

/-! ## §2: Clifford analysis (pp. 3–5) -/

/-- **[BS02, §2]**, p. 3: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BS02, §2]**, p. 3: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BS02, §2]**, p. 3: in `ℂ_m` the conjugation is conjugate linear, `ī = −i`. -/
theorem section_2_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BS02, §2]**, p. 3: the inversion is the anti-involution with `eⱼ† = eⱼ`. -/
theorem section_2_inversion {m : ℕ} (j : Fin m) :
    CliffordAlgebra.reverse (euclideanCliffordGenerator j) = euclideanCliffordGenerator j :=
  CliffordAlgebra.reverse_ι _

/-- **[BS02, §2]**, p. 3: `x² = −|x|²`. -/
theorem section_2_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BS02, §2]**, p. 4: `Spin(m)` covers `SO(m)`. -/
theorem section_2_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} :=
  range_spinOrthogonal

/-- **[BS02, §2]**, p. 4: the covering is two-fold. -/
theorem section_2_two_fold {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔
      (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 :=
  spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one s

/-- **[BS02, §2]**, p. 4: the Cauchy–Riemann operator splits the Laplacian of `ℝ^{m+1}`,
`Δ_{m+1} = (∂_{x₀} + ∂)(∂_{x₀} − ∂)`, on CK polynomials. -/
theorem section_2_laplace_ck {m : ℕ} (f : CKPolynomial m) : ckDirac (ckConjugateDirac f) = ckLaplacian f :=
  ckDirac_ckConjugateDirac f

/-- **[BS02, §2]**, p. 4: the Dirac operator splits the Laplacian, `Δ_m = −∂²`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BS02, §2]**, p. 4: `∂ = ω∂_r + (1/r)∂_ω` in spherical coordinates. -/
theorem section_2_spherical {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-- **[BS02, §2]**, p. 4: `E_{m+1}(x₀, x) = (1/a_{m+1})(x₀ − x)/|x₀ + x|^{m+1}` is the fundamental
solution of the Cauchy–Riemann operator. -/
theorem section_2_fundamental_solution {m : ℕ} :
    ckDistributionalDirac m (ckOfFun (ckFundamentalSolution m)) = ckDelta m :=
  ckDistributionalDirac_ckFundamentalSolution

/-- **[BS02, §2]**, p. 4: the Cauchy transform is monogenic in `ℝ^{m+1}` off the support of the density. -/
theorem section_2_cauchy_transform {m : ℕ} {u : EuclideanPoint m → EuclideanCliffordCoordinates m}
    (hu : Continuous u) (huc : HasCompactSupport u) :
    SmoothCKMonogenicOnNhd (cliffordCauchyTransform u) ((fun t => ((0 : ℝ), t)) '' tsupport u)ᶜ :=
  smoothCKMonogenicOnNhd_cliffordCauchyTransform hu huc

/-- **[BS02, §2]**, p. 5: `P⁺f = lim_{x₀→0+} C f = ½f + ½H[f]` and `P⁻f = −lim_{x₀→0−} C f = ½f − ½H[f]`,
so `P⁺f + P⁻f = f` and `P⁺f − P⁻f = H[f]`, for a Clifford-valued test function `f`. -/
theorem section_2_projections {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * f (x - u))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyTransform_plemelj hm hf hfc x

/-- **[BS02, §2]**, p. 5: the symbols of `P^±`, `½(1 ± iξ)`, add up to `1`. -/
theorem section_2_symbols_add {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    heavisideC m 1 u + heavisideC m (-1) u = cliffordC m 1 :=
  heavisideC_add u

/-- **[BS02, §2]**, p. 5: their difference is `iξ`, the symbol of the Hilbert transform. -/
theorem section_2_symbols_sub {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    heavisideC m 1 u - heavisideC m (-1) u = Complex.I • cliffordC m (euclideanVec u) :=
  heavisideC_sub u

/-! ## §3: the primitive Clifford–Bessel wavelet (pp. 5–6) -/

section Primitive

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **[BS02, §3]**, p. 5: `G(x₀, x) = e^{x₀}(A(r) + ωB(r))` is monogenic off the axis iff
`A + ((1 − m)/r) B − B′ = 0` and `A′ + B = 0`. -/
theorem section_3_system (hm : 1 ≤ m) {A B : ℝ → ℝ}
    (hA : ∀ r, 0 < r → DifferentiableAt ℝ A r) (hB : ∀ r, 0 < r → DifferentiableAt ℝ B r) :
    (∀ (t : ℝ) (x : EuclideanPoint m), x ≠ 0 →
        smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp q.1 •
          (A (euclideanNorm q.2) • (1 : EuclideanCliffordAlgebra m) +
            B (euclideanNorm q.2) • ((euclideanNorm q.2)⁻¹ • ιₘ q.2))) (t, x) = 0) ↔
      ∀ r, 0 < r → A r + (1 - m) / r * B r - deriv B r = 0 ∧ deriv A r + B r = 0 :=
  smoothCKDirac_radial_eq_zero_iff hm hA hB

/-- **[BS02, §3]**, p. 5: the second equation gives `B = −A′`. -/
theorem section_3_B {A B : ℝ → ℝ} {r : ℝ} (h : deriv A r + B r = 0) : B r = -deriv A r :=
  eq_neg_deriv_of_system h

/-- **[BS02, §3]**, p. 6: with `B = −A′`, `A″ + ((m − 1)/r) A′ + A = 0`. -/
theorem section_3_bessel_equation {A B : ℝ → ℝ} {r : ℝ} (hBA : B =ᶠ[𝓝 r] fun t => -deriv A t)
    (h : A r + (1 - m) / r * B r - deriv B r = 0) :
    deriv (deriv A) r + ((m : ℝ) - 1) / r * deriv A r + A r = 0 :=
  bessel_of_system hBA h

/-- **[BS02, §3]**, p. 6: `G(x₀, x) = e^{x₀}(A(r) − ωA′(r)) = e^{x₀} φ(x)`. -/
theorem section_3_G (x₀ : ℝ) (x : EuclideanPoint m) :
    besselPrimitiveCK m (x₀, x) = exp x₀ • besselPrimitive m x :=
  besselPrimitiveCK_eq_exp_smul x₀ x

/-- **[BS02, §3]**, p. 6: `A(r) = r^{1−m/2} J_{m/2−1}(r)` solves `A″ + ((m − 1)/r) A′ + A = 0`. -/
theorem section_3_bessel (hm : 1 ≤ m) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv fun t => besselProfileA m (t ^ 2)) r +
        ((m : ℝ) - 1) / r * deriv (fun t => besselProfileA m (t ^ 2)) r + besselProfileA m (r ^ 2) = 0 :=
  besselProfileA_ode hm hr

/-- **[BS02, §3]**, p. 6: the regular solution `A(r) = r^{1−m/2} J_{m/2−1}(r)`, `r > 0`. -/
theorem section_3_A (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    besselProfileA m (r ^ 2) = r ^ (1 - (m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) r :=
  besselProfileA_sq hm hr

/-- **[BS02, §3]**, p. 6: `A(0) = 2^{1−m/2}/Γ(m/2)`, finite: `A` is regular at the origin. -/
theorem section_3_A_zero : besselProfileA m 0 = (besselWaveletConst m)⁻¹ :=
  besselProfileA_zero

/-- **[BS02, §3]**, p. 6: `A′(r) = −r^{1−m/2} J_{m/2}(r)`, `r > 0`. -/
theorem section_3_A_deriv (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => besselProfileA m (t ^ 2)) (-(r ^ (1 - (m : ℝ) / 2) * besselJ ((m : ℝ) / 2) r)) r :=
  hasDerivAt_besselProfileA_sq hm hr

/-- **[BS02, §3]**, p. 6: `φ = A(r) − ωA′(r)`. -/
theorem section_3_phi (x : EuclideanPoint m) :
    besselPrimitive m x = besselPrimitiveScalar m x - besselPrimitiveVector m x :=
  besselPrimitive_eq_scalar_sub_vector x

/-- **[BS02, §3]**, p. 6: `ωA′(r)` with `A′(r) = (d/dr) A(r)`, `r > 0`. -/
theorem section_3_omega_A' (hm : 0 < m) {x : EuclideanPoint m} (hx : 0 < euclideanNorm x) :
    besselPrimitiveVector m x =
      deriv (fun t => besselProfileA m (t ^ 2)) (euclideanNorm x) • ((euclideanNorm x)⁻¹ • ιₘ x) :=
  besselPrimitiveVector_eq hm hx

/-- **[BS02, §3]**, p. 6: `φ = (1 − ∂)A(r)`. -/
theorem section_3_phi_dirac (hm : 1 ≤ m) (x : EuclideanPoint m) :
    besselPrimitive m x = besselPrimitiveScalar m x - smoothDirac (besselPrimitiveScalar m) x :=
  besselPrimitive_eq_sub_smoothDirac hm x

/-- **[BS02, §3]**, p. 6: `φ = r^{1−m/2}(J_{m/2−1}(r) + ωJ_{m/2}(r))`, corrected, `r > 0`. -/
theorem section_3_phi_bessel (hm : 0 < m) {x : EuclideanPoint m} (hx : 0 < euclideanNorm x) :
    besselPrimitive m x = euclideanNorm x ^ (1 - (m : ℝ) / 2) •
      (besselJ ((m : ℝ) / 2 - 1) (euclideanNorm x) • (1 : EuclideanCliffordAlgebra m) +
        besselJ ((m : ℝ) / 2) (euclideanNorm x) • ((euclideanNorm x)⁻¹ • ιₘ x)) :=
  besselPrimitive_eq_besselJ hm hx

/-- **[BS02, §3]**, p. 6: the conjugate `φ̄ = A(r) + ωA′(r)`. -/
theorem section_3_conj (x : EuclideanPoint m) :
    cliffordConj (besselPrimitive m x) = besselPrimitiveScalar m x + besselPrimitiveVector m x :=
  besselPrimitiveConj_eq_scalar_add_vector x

/-- **[BS02, §3]**, p. 6: `φ̄ = (1 + ∂)A(r)`. -/
theorem section_3_conj_dirac (hm : 1 ≤ m) (x : EuclideanPoint m) :
    cliffordConj (besselPrimitive m x) = besselPrimitiveScalar m x + smoothDirac (besselPrimitiveScalar m) x :=
  besselPrimitiveConj_eq_add_smoothDirac hm x

/-- **[BS02, §3, Property 1]**, p. 6: `∂φ = −φ`. -/
theorem property_1_left (hm : 1 ≤ m) : smoothDirac (besselPrimitive m) = -besselPrimitive m :=
  smoothDirac_besselPrimitive hm

/-- **[BS02, §3, Property 1]**, p. 6: `φ∂ = −φ`. -/
theorem property_1_right (hm : 1 ≤ m) : smoothRightDirac (besselPrimitive m) = -besselPrimitive m :=
  smoothRightDirac_besselPrimitive hm

/-- **[BS02, §3, Property 1]**, p. 6, corrected: `∂φ̄ = φ̄`. -/
theorem property_1_conj_left (hm : 1 ≤ m) :
    smoothDirac (fun x => cliffordConj (besselPrimitive m x)) = fun x => cliffordConj (besselPrimitive m x) :=
  smoothDirac_besselPrimitiveConj hm

/-- **[BS02, §3, Property 1]**, p. 6, corrected: `φ̄∂ = φ̄`. -/
theorem property_1_conj_right (hm : 1 ≤ m) :
    smoothRightDirac (fun x => cliffordConj (besselPrimitive m x)) = fun x => cliffordConj (besselPrimitive m x) :=
  smoothRightDirac_besselPrimitiveConj hm

/-- **[BS02, §3, Property 2]**, p. 6: `Δˡφ = (−1)ˡφ`. -/
theorem property_2 (hm : 1 ≤ m) (l : ℕ) :
    smoothLaplacian^[l] (besselPrimitive m) = ((-1 : ℝ) ^ l) • besselPrimitive m :=
  smoothLaplacian_iterate_besselPrimitive hm l

/-- **[BS02, §3, Property 2]**, p. 6: `Δˡφ̄ = (−1)ˡφ̄`. -/
theorem property_2_conj (hm : 1 ≤ m) (l : ℕ) :
    smoothLaplacian^[l] (fun x => cliffordConj (besselPrimitive m x)) =
      ((-1 : ℝ) ^ l) • fun x => cliffordConj (besselPrimitive m x) :=
  smoothLaplacian_iterate_besselPrimitiveConj hm l

/-- **[BS02, §3, Property 3]**, p. 6: `(Δ + k²) φ(kx) = 0`. -/
theorem property_3 (hm : 1 ≤ m) (k : ℝ) (x : EuclideanPoint m) :
    smoothLaplacian (fun y => besselPrimitive m (k • y)) x + (k ^ 2) • besselPrimitive m (k • x) = 0 :=
  helmholtz_besselPrimitive hm k x

/-- **[BS02, §3, Property 3]**, p. 6: `(Δ + k²) φ̄(kx) = 0`. -/
theorem property_3_conj (hm : 1 ≤ m) (k : ℝ) (x : EuclideanPoint m) :
    smoothLaplacian (fun y => cliffordConj (besselPrimitive m (k • y))) x +
      (k ^ 2) • cliffordConj (besselPrimitive m (k • x)) = 0 :=
  helmholtz_besselPrimitiveConj hm k x

/-- **[BS02, §3]**, p. 6: `φ` is not in `L²(ℝᵐ)`, so it is not a proper wavelet. -/
theorem section_3_not_L2 (hm : 1 ≤ m) : ¬ MemLp (besselPrimitiveC m) 2 :=
  not_memLp_besselPrimitiveC hm

end Primitive

/-! ## §4: the Fourier transform of the primitive wavelet (pp. 7–9) -/

section FourierPrimitive

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-- **[BS02, §4]**, p. 7: `φ̂(y)(1 + iy) = 0`: `⟨φ̂, (1 + iy) f⟩ = 0`. -/
theorem section_4_relation_right (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (oneAddIVec y) (f y)) :
    ∫ x, cliffordCoordMul (besselPrimitiveC m x) (cliffordHat g x) = 0 :=
  integral_besselPrimitiveC_mul_cliffordHat_oneAddIVec hm hg

/-- **[BS02, §4]**, p. 7: `(1 + iy) φ̂(y) = 0`: `⟨f(1 + iy), φ̂⟩ = 0`. -/
theorem section_4_relation_left (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (f y) (oneAddIVec y)) :
    ∫ x, cliffordCoordMul (cliffordHat g x) (besselPrimitiveC m x) = 0 :=
  integral_cliffordHat_oneAddIVec_mul_besselPrimitiveC hm hg

/-- **[BS02, §4]**, p. 7: `φ̄̂(y)(1 − iy) = 0`. -/
theorem section_4_relation_conj_right (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (oneSubIVec y) (f y)) :
    ∫ x, cliffordCoordMul (besselPrimitiveConjC m x) (cliffordHat g x) = 0 :=
  integral_besselPrimitiveConjC_mul_cliffordHat_oneSubIVec hm hg

/-- **[BS02, §4]**, p. 7: `(1 − iy) φ̄̂(y) = 0`. -/
theorem section_4_relation_conj_left (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (f y) (oneSubIVec y)) :
    ∫ x, cliffordCoordMul (cliffordHat g x) (besselPrimitiveConjC m x) = 0 :=
  integral_cliffordHat_oneSubIVec_mul_besselPrimitiveConjC hm hg

/-- **[BS02, §4]**, pp. 7–8: `φ̂(λx)(u) = (1 − (1/λ) iu) Â(λr)(u)`, `λ ≠ 0`. -/
theorem section_4_phi_hat_A (hm : 0 < m) {c : ℝ} (hc : c ≠ 0) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (cliffordC m 1 - (Complex.I / c) • cliffordC m (euclideanVec y)) (f y)) :
    ∫ x, cliffordCoordMul (besselPrimitiveC m (c • x)) (cliffordHat f x) =
      ∫ x, (besselProfileA m ((c * ‖x‖) ^ 2) : ℂ) • cliffordHat g x :=
  integral_besselPrimitiveC_eq_besselProfileA hm hc hg

/-- **[BS02, §4]**, p. 7: `φ̄̂(λx)(u) = (1 + (1/λ) iu) Â(λr)(u)`, `λ ≠ 0`. -/
theorem section_4_conj_hat_A (hm : 0 < m) {c : ℝ} (hc : c ≠ 0) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (cliffordC m 1 + (Complex.I / c) • cliffordC m (euclideanVec y)) (f y)) :
    ∫ x, cliffordCoordMul (besselPrimitiveConjC m (c • x)) (cliffordHat f x) =
      ∫ x, (besselProfileA m ((c * ‖x‖) ^ 2) : ℂ) • cliffordHat g x :=
  integral_besselPrimitiveConjC_eq_besselProfileA hm hc hg

/-- **[BS02, §4]**, pp. 7–8: `(1 − ρ²) Â = 0`. -/
theorem section_4_one_sub_rho_sq (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) • f y) :
    ∫ x, (besselProfileA m ((1 * ‖x‖) ^ 2) : ℂ) • cliffordHat g x = 0 :=
  integral_besselProfileA_smul_cliffordHat_one_sub hm hg

/-- **[BS02, §4]**, p. 7: `∫_{S^{m−1}} exp(−irλ⟨ω, η⟩) dη = (2π)^{m/2} J_{m/2−1}(λr)/(λ^{m/2−1} r^{m/2−1})`,
`λ, r > 0`, independent of `ω`. -/
theorem section_4_bessel_integral (hm : 0 < m) (ω : unitSphere m) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∫ u : unitSphere m, Complex.exp (-(Complex.I * (r * c * ⟪(ω : E), (u : E)⟫))) ∂sphereMeasure m =
      (((2 * π) ^ ((m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) (c * r) /
        (c ^ ((m : ℝ) / 2 - 1) * r ^ ((m : ℝ) / 2 - 1)) : ℝ) : ℂ) :=
  integral_sphere_cexp_neg_besselJ hm ω hc hr

/-- **[BS02, §4]**, p. 7: the Fourier transform of the Fourier kernel, `(2π)ᵐ δ(y + u)`. -/
theorem section_4_kernel (f : 𝓢(E, V)) (u : E) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) • cliffordHat f x = ((2 * π) ^ m : ℝ) • f (-u) :=
  integral_cexp_neg_smul_cliffordHat f u

/-- **[BS02, §4]**, p. 7: `λ^{1−m/2} r^{1−m/2} J_{m/2−1}(λr) = A(λr)`. -/
theorem section_4_A_lambda (hm : 0 < m) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    c ^ (1 - (m : ℝ) / 2) * (r ^ (1 - (m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) (c * r)) =
      besselProfileA m ((c * r) ^ 2) :=
  rpow_mul_rpow_mul_besselJ hm hc hr

/-- **[BS02, §4]**, p. 8: `(2π)^{−m/2} ⟨Â(λr), f⟩ = ∫_{S^{m−1}} f(λη) dη`. -/
theorem section_4_A_hat (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, (besselProfileA m ((c * ‖x‖) ^ 2) : ℂ) • cliffordHat f x =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, f (c • (u : E)) ∂sphereMeasure m :=
  integral_besselProfileA_smul_cliffordHat hm f c

/-- **[BS02, §4]**, p. 8: `⟨Â, f⟩ = (2π)^{m/2} a_m f̃(1)`, `f̃` the spherical mean. -/
theorem section_4_spherical_mean (hm : 0 < m) (f : 𝓢(E, V)) :
    ∫ x, (besselProfileA m ((1 * ‖x‖) ^ 2) : ℂ) • cliffordHat f x =
      ((2 * π) ^ ((m : ℝ) / 2) * (sphereMeasure m).real univ : ℝ) • sphericalMeanC m f 1 :=
  integral_besselProfileA_smul_cliffordHat_eq_sphericalMean hm f

/-- **[BS02, §4]**, p. 8: `⟨φ̂(λx), f⟩ = (2π)^{m/2} ∫_{S^{m−1}} (1 − iξ) f(λξ) dξ`. -/
theorem section_4_phi_hat (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, cliffordCoordMul (besselPrimitiveC m (c • x)) (cliffordHat f x) =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, cliffordCoordMul (oneSubIVec (u : E))
        (f (c • (u : E))) ∂sphereMeasure m :=
  integral_besselPrimitiveC_mul_cliffordHat hm f c

/-- **[BS02, §4]**, p. 8: the same with `f` on the left. -/
theorem section_4_phi_hat_left (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, cliffordCoordMul (cliffordHat f x) (besselPrimitiveC m (c • x)) =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, cliffordCoordMul (f (c • (u : E)))
        (oneSubIVec (u : E)) ∂sphereMeasure m :=
  integral_cliffordHat_mul_besselPrimitiveC hm f c

/-- **[BS02, §4]**, p. 9: `⟨φ̄̂, f⟩ = (2π)^{m/2} ∫_{S^{m−1}} (1 + iξ) f(ξ) dξ`. -/
theorem section_4_conj_hat (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, cliffordCoordMul (besselPrimitiveConjC m (c • x)) (cliffordHat f x) =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, cliffordCoordMul (oneAddIVec (u : E))
        (f (c • (u : E))) ∂sphereMeasure m :=
  integral_besselPrimitiveConjC_mul_cliffordHat hm f c

/-- **[BS02, §4]**, p. 9: the same with `f` on the left. -/
theorem section_4_conj_hat_left (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, cliffordCoordMul (cliffordHat f x) (besselPrimitiveConjC m (c • x)) =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, cliffordCoordMul (f (c • (u : E)))
        (oneAddIVec (u : E)) ∂sphereMeasure m :=
  integral_cliffordHat_mul_besselPrimitiveConjC hm f c

/-- **[BS02, §§4–5]**, pp. 9–10: `∫_{S^{m−1}} e^{i⟨x, ξ⟩}(1 − iξ) dξ = (2π)^{m/2} φ(x)`. -/
theorem section_4_plane_wave (hm : 0 < m) (x : E) :
    ∫ u : unitSphere m, Complex.exp (Complex.I * ⟪x, (u : E)⟫) • oneSubIVec (u : E) ∂sphereMeasure m =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • besselPrimitiveC m x :=
  integral_sphere_cexp_smul_one_sub hm x

end FourierPrimitive

/-! ## §5: the basic Clifford–Bessel wavelet (pp. 9–10) -/

section Wavelet

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **[BS02, §5]**, p. 9: `ψ_α(x) = ∫₁^α (A(λr) − ωA′(λr)) dλ`. -/
theorem section_5_psi (α : ℝ) (x : EuclideanPoint m) :
    besselWavelet m α x = cliffordIntervalIntegral m 1 α fun t =>
      besselPrimitiveScalar m (t • x) - besselPrimitiveVector m (t • x) := by
  simp_rw [← besselPrimitive_eq_scalar_sub_vector]; rfl

/-- **[BS02, §5]**, p. 9: `ψ_α(x) = ∫₁^α r^{1−m/2}(J_{m/2−1}(λr) + ωJ_{m/2}(λr)) λ^{1−m/2} dλ`. -/
theorem section_5_psi_bessel (hm : 0 < m) {α : ℝ} (hα : 1 ≤ α) {x : EuclideanPoint m}
    (hx : 0 < euclideanNorm x) :
    besselWavelet m α x = cliffordIntervalIntegral m 1 α fun t =>
      (euclideanNorm x ^ (1 - (m : ℝ) / 2) * t ^ (1 - (m : ℝ) / 2)) •
        (besselJ ((m : ℝ) / 2 - 1) (t * euclideanNorm x) • (1 : EuclideanCliffordAlgebra m) +
          besselJ ((m : ℝ) / 2) (t * euclideanNorm x) • ((euclideanNorm x)⁻¹ • ιₘ x)) :=
  besselWavelet_eq_besselJ hm hα hx

/-- **[BS02, §5]**, p. 9, corrected: `ψ_α(x) = (1/r) ∫_r^{αr} (J_{m/2−1}(t) + ωJ_{m/2}(t)) t^{1−m/2} dt`. -/
theorem section_5_psi_substitution (hm : 0 < m) {α : ℝ} (hα : 1 ≤ α) {x : EuclideanPoint m}
    (hx : 0 < euclideanNorm x) :
    besselWavelet m α x = (euclideanNorm x)⁻¹ • cliffordIntervalIntegral m (euclideanNorm x) (α * euclideanNorm x)
      fun u => u ^ (1 - (m : ℝ) / 2) •
        (besselJ ((m : ℝ) / 2 - 1) u • (1 : EuclideanCliffordAlgebra m) +
          besselJ ((m : ℝ) / 2) u • ((euclideanNorm x)⁻¹ • ιₘ x)) :=
  besselWavelet_eq_besselJ_subst hm hα hx

/-- **[BS02, §5]**, p. 9: `ψ_α ∈ L²(ℝᵐ)`. -/
theorem section_5_L2 (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) : MemLp (besselWaveletC m α) 2 :=
  memLp_besselWaveletC hm hα

/-- **[BS02, §5]**, p. 9: `ψ̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} (1 − iξ)/ρ^{m−1}`, as
`ψ_α(x) = (2π)^{−m} ∫ e^{i⟨x, y⟩} ψ̂_α(y) dy`. -/
theorem section_5_fourier (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (x : E) :
    besselWaveletC m α x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) • besselWaveletHat m α y :=
  besselWaveletC_eq_integral hm hα x

/-- **[BS02, §5]**, p. 9: the Fourier transform of `ψ_α` in `L²` is `ψ̂_α`, mathlib's `𝓕ψ_α(ξ) = ψ̂_α(2πξ)`. -/
theorem section_5_fourier_L2 (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    ((FourierTransform.fourier ((memLp_besselWaveletC hm hα).toLp _) : Lp V 2 (volume : Measure E)) : E → V)
      =ᵐ[volume] fun ξ => besselWaveletHat m α ((2 * π) • ξ) :=
  fourier_besselWaveletC hm hα

/-- **[BS02, §5]**, p. 9: `ψ̂_α ∈ L²(ℝᵐ)`. -/
theorem section_5_hat_L2 (hm : 1 ≤ m) (α : ℝ) : MemLp (besselWaveletHat m α) 2 :=
  memLp_two_besselWaveletHat hm α

/-- **[BS02, §5]**, p. 10, corrected: `(ψ̂_α)^(u) = (2π)ᵐ ψ_α(−u)`. -/
theorem section_5_hat_hat (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (u : E) :
    ∫ y, Complex.exp (-(Complex.I * ⟪y, u⟫)) • besselWaveletHat m α y = ((2 * π) ^ m : ℝ) • besselWaveletC m α (-u) :=
  integral_cexp_neg_smul_besselWaveletHat hm hα u

/-- **[BS02, §5]**, p. 10: `ψ̂_α` is supported on `1 ≤ ρ ≤ α`, whence the zero momenta. -/
theorem section_5_moments (α : ℝ) {y : E} (hy : ‖y‖ < 1) : besselWaveletHat m α y = 0 :=
  besselWaveletHat_eq_zero_of_norm_lt α hy

end Wavelet

/-! ## §6: the "half" Clifford–Bessel CWT (pp. 10–12) -/

section HalfCWT

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BS02, §6]**, p. 10: `ψ_α^{a,b,s}(x) = a^{−m/2} s ψ_α(s̄(x − b)s/a) s̄ = ψ_α^{a,b,1}(x)`: `ψ_α` is
`Spin(m)`-invariant. -/
theorem section_6_family (hm : 1 ≤ m) (α : ℝ) (s : Spin) :
    cliffordSpinRotate s (besselWaveletC m α) = besselWaveletC m α :=
  cliffordSpinRotate_besselWaveletC hm α s

/-- **[BS02, §6]**, p. 11: `ψ̂_α^{a,b,s}(y) = e^{−i⟨b, y⟩} a^{m/2} ψ̂_α(ay)`. -/
theorem section_6_family_fourier (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) {a : ℝ} (ha : 0 < a) (b : E) (s : Spin)
    (x : E) :
    cliffordSpinWaveletFamily (besselWaveletC m α) a b s x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y,
      Complex.exp (Complex.I * ⟪x, y⟫) • (Complex.exp (-(Complex.I * ⟪b, y⟫)) • (a ^ ((m : ℝ) / 2)) •
        besselWaveletHat m α (a • y)) := by
  rw [cliffordSpinWaveletFamily, cliffordSpinRotate_besselWaveletC hm]
  exact cliffordWaveletFamily_of_fourierInv (besselWaveletC_eq_integral hm hα) ha b x

/-- **[BS02, §6]**, p. 11: `ψ̂_α(ay) = (2π)^{m/2} a^{1−m} χ_{1/a≤ρ≤α/a} (1 − iξ)/ρ^{m−1}`. -/
theorem section_6_hat_dilate {α a : ℝ} (ha : 0 < a) (y : E) :
    besselWaveletHat m α (a • y) =
      ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ)) * besselShell m α a y) • oneSubIVec (‖y‖⁻¹ • y) :=
  besselWaveletHat_smul_eq ha y

/-- **[BS02, §6]**, p. 10: `F(a, b, s) = (2π)^{−m} ⟨ψ̂_α^{a,b,s}, f̂⟩`. -/
theorem section_6_transform_fourier (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a)
    (b : E) (s : Spin) :
    cliffordSpinWaveletTransform (besselWaveletC m α) f a b s = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, cliffordPairingC m
      (Complex.exp (-(Complex.I * ⟪b, y⟫)) • (a ^ ((m : ℝ) / 2)) • besselWaveletHat m α (a • y)) (cliffordHat f y) := by
  rw [cliffordSpinWaveletTransform, cliffordSpinRotate_besselWaveletC hm]
  exact cliffordWaveletTransform_of_fourierInv (integrable_besselWaveletHat hm α) (measurable_besselWaveletHat α)
    (besselWaveletC_eq_integral hm hα) f ha b

/-- **[BS02, §6]**, p. 11: `F(a, b, s) = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} (1 − iξ)/ρ^{m−1} f̂(y) dy`. -/
theorem section_6_transform (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E)
    (s : Spin) :
    cliffordSpinWaveletTransform (besselWaveletC m α) f a b s =
      ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordCoordMul (oneSubIVec (‖y‖⁻¹ • y)) (cliffordHat f y)) :=
  cliffordSpinWaveletTransform_besselWaveletC hm hα f ha b s

/-- **[BS02, §6]**, p. 11: `F(a, b, s) = (2π)^{−m/2} a^{1−m/2} ∫ … 2 P⁻f̂(y) dy = 2F⁻(a, b, s)`. -/
theorem section_6_transform_projection (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a)
    (b : E) (s : Spin) :
    cliffordSpinWaveletTransform (besselWaveletC m α) f a b s = (2 : ℂ) • besselTwinTransform m (-1) α f a b s :=
  cliffordSpinWaveletTransform_besselWaveletC_eq_two_smul hm hα f ha b s

/-- **[BS02, §6]**, p. 11: the CWT has a non-trivial kernel: `F = 0` for `f = P⁺f`. -/
theorem section_6_kernel (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) {f : 𝓢(E, V)}
    (hf : ∀ y : E, cliffordCoordMul (oneSubIVec (‖y‖⁻¹ • y)) (cliffordHat f y) = 0) {a : ℝ} (ha : 0 < a) (b : E)
    (s : Spin) :
    cliffordSpinWaveletTransform (besselWaveletC m α) f a b s = 0 :=
  cliffordSpinWaveletTransform_besselWaveletC_eq_zero hm hα hf ha b s

/-- **[BS02, §6]**, p. 11: the twin transforms
`F^±(a, b, s) = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m} (P^±f)^(y) dy`, with
`(P^±f)^ = ½(1 ± iξ) f̂`. -/
theorem section_6_twin (σ α : ℝ) (f : 𝓢(E, V)) (a : ℝ) (b : E) (s : Spin) :
    besselTwinTransform m σ α f a b s = ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) • ∫ y,
      Complex.exp (Complex.I * ⟪b, y⟫) • (besselShell m α a y • cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y))
        (cliffordHat f y)) :=
  rfl

/-- **[BS02, §6]**, p. 12: the Parseval chain,
`[F^±, G^±] = (2π)^{−m} ∫ (P^±f)^(y)† (P^±g)^(y) dy`, `m > 1`, `α > 1`. -/
theorem section_6_parseval_chain (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) (σ : ℝ) (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (besselAdmissibility m α) (besselTwinTransform m σ α f)
        (besselTwinTransform m σ α g) =
      ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, cliffordPairingC m (cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat f y))
        (cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat g y)) :=
  cliffordSpinWaveletBracket_besselTwinTransform hm hα σ f g

/-- **[BS02, §6]**, p. 12: the Parseval formula `⟨f^±, g^±⟩ = [F^±, G^±]` for `f^±, g^± ∈ P^±L²`. -/
theorem section_6_parseval (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) (σ : ℝ) {f g : 𝓢(E, V)}
    (hf : ∀ y : E, cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat f y) = cliffordHat f y)
    (hg : ∀ y : E, cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat g y) = cliffordHat g y) :
    cliffordSpinWaveletBracket m (besselAdmissibility m α) (besselTwinTransform m σ α f)
        (besselTwinTransform m σ α g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_besselTwinTransform_of_proj hm hα σ hf hg

/-- **[BS02, §6]**, p. 12: `C = (2π)ᵐ ∫_{Spin(m)} ∫₀^∞ a^{1−2m} ρ^{2−2m} χ²_{1/a≤ρ≤α/a} da ds`, for every `ρ > 0`. -/
theorem section_6_constant (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) {ρ : ℝ} (hρ : 0 < ρ) :
    besselAdmissibility m α = (2 * π) ^ m * ∫ _s, (∫ a in Ioi (0 : ℝ), a ^ (1 - 2 * (m : ℝ)) *
      ρ ^ (2 - 2 * (m : ℝ)) * (indicator {a : ℝ | ρ⁻¹ ≤ a ∧ a ≤ α / ρ} (fun _ => (1 : ℝ)) a) ^ 2) ∂spinHaar m :=
  besselAdmissibility_eq hm hα hρ

/-- **[BS02, §6]**, p. 12: `C = (2π)ᵐ vol(Spin(m)) (1 − α^{2−2m})/(2m − 2)`. -/
theorem section_6_constant_value (α : ℝ) :
    besselAdmissibility m α = (2 * π) ^ m * (spinHaar m).real univ * ((1 - α ^ (2 - 2 * (m : ℝ))) / (2 * m - 2)) :=
  rfl

/-- **[BS02, §6]**, p. 12, (i): `Ψ̂_α Ψ̂_α†` is real valued. -/
theorem section_6_admissible_real (α : ℝ) (u : E) :
    ∃ r : ℝ, cliffordCoordMul (besselWaveletScalarHat m α u) (cliffordDagger m (besselWaveletScalarHat m α u)) =
      (r : ℂ) • cliffordC m 1 :=
  besselWaveletScalarHat_mul_dagger α u

/-- **[BS02, §6]**, p. 12, (ii): `C = ∫ |Ψ̂_α(u)|²/|u|ᵐ du < ∞`. -/
theorem section_6_admissible_integral (hm : 2 ≤ m) {α : ℝ} (hα : 1 < α) :
    besselAdmissibility m α = ∫ u, ‖besselWaveletScalarHat m α u‖ ^ 2 / ‖u‖ ^ m :=
  besselAdmissibility_eq_integral_norm_sq hm hα

end HalfCWT

/-! ## §7: the complete Clifford–Bessel CWT (pp. 12–13) -/

section CompleteCWT

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BS02, §7]**, p. 12: `F = F⁺ + F⁻ = ⟨Ψ_α^{a,b,s}, f⟩`. -/
theorem section_7_complete (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E)
    (s : Spin) :
    cliffordSpinWaveletTransform (besselWaveletScalarC m α) f a b s =
      besselTwinTransform m 1 α f a b s + besselTwinTransform m (-1) α f a b s :=
  cliffordSpinWaveletTransform_besselWaveletScalarC_eq_add hm hα f ha b s

/-- **[BS02, §7]**, p. 12, corrected:
`F(a, b, s) = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m} f̂(y) dy`. -/
theorem section_7_complete_fourier (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a)
    (b : E) (s : Spin) :
    cliffordSpinWaveletTransform (besselWaveletScalarC m α) f a b s =
      ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordHat f y) :=
  cliffordSpinWaveletTransform_besselWaveletScalarC hm hα f ha b s

/-- **[BS02, §7]**, p. 12: `(P⁺f)^ + (P⁻f)^ = f̂`. -/
theorem section_7_projections (u : E) : heavisideC m 1 u + heavisideC m (-1) u = cliffordC m 1 :=
  heavisideC_add u

/-- **[BS02, §7]**, p. 13: `Ψ̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} ρ^{1−m}`. -/
theorem section_7_Psi_hat (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (x : E) :
    besselWaveletScalarC m α x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) •
      besselWaveletScalarHat m α y :=
  besselWaveletScalarC_eq_integral hm hα x

/-- **[BS02, §7]**, p. 13: `Ψ_α` has zero momenta of all orders: `Ψ̂_α = 0` on the unit ball. -/
theorem section_7_Psi_moments (α : ℝ) {y : E} (hy : ‖y‖ < 1) : besselWaveletScalarHat m α y = 0 :=
  indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) (fun h => absurd h.1 (not_le.2 hy)) _

/-- **[BS02, §7]**, p. 13: `Ψ_α` is `Spin(m)`-invariant. -/
theorem section_7_Psi_spin (α : ℝ) (s : Spin) :
    cliffordSpinRotate s (besselWaveletScalarC m α) = besselWaveletScalarC m α :=
  cliffordSpinRotate_besselWaveletScalarC α s

/-- **[BS02, §7]**, p. 13: `F⁺ − F⁻ = ⟨Ψ̃_α^{a,b,s}, f⟩`. -/
theorem section_7_difference (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E)
    (s : Spin) :
    cliffordSpinWaveletTransform (besselWaveletVectorC m α) f a b s =
      besselTwinTransform m 1 α f a b s - besselTwinTransform m (-1) α f a b s :=
  cliffordSpinWaveletTransform_besselWaveletVectorC_eq_sub hm hα f ha b s

/-- **[BS02, §7]**, p. 13, corrected: `F⁺ − F⁻ = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m}
(Hf)^(y) dy`, `(Hf)^ = iξ f̂`. -/
theorem section_7_difference_fourier (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a)
    (b : E) (s : Spin) :
    cliffordSpinWaveletTransform (besselWaveletVectorC m α) f a b s =
      ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordCoordMul (Complex.I • cliffordC m (euclideanVec (‖y‖⁻¹ • y)))
          (cliffordHat f y)) :=
  cliffordSpinWaveletTransform_besselWaveletVectorC hm hα f ha b s

/-- **[BS02, §7]**, p. 13: `(P⁺f)^ − (P⁻f)^ = iξ f̂ = (Hf)^`. -/
theorem section_7_hilbert_symbol (u : E) :
    heavisideC m 1 u - heavisideC m (-1) u = Complex.I • cliffordC m (euclideanVec u) :=
  heavisideC_sub u

/-- **[BS02, §7]**, p. 13: `Ψ̃̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} iξ/ρ^{m−1}`. -/
theorem section_7_Psi_tilde_hat (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (x : E) :
    besselWaveletVectorC m α x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) •
      besselWaveletVectorHat m α y :=
  besselWaveletVectorC_eq_integral hm hα x

end CompleteCWT

/-! ## §7: the CK extensions (p. 14) -/

section CK

variable {m : ℕ}

/-- **[BS02, §7]**, p. 14: `e^{x₀} φ(x)` is the CK extension of `φ`. -/
theorem section_7_ck_phi (hm : 1 ≤ m) :
    CKSmooth (fun q : ℝ × EuclideanPoint m => exp q.1 • besselPrimitive m q.2) ∧
      smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp q.1 • besselPrimitive m q.2) = 0 :=
  smoothCKMonogenic_exp_smul_besselPrimitive hm

/-- **[BS02, §7]**, p. 14: `e^{−x₀} φ̄(x)` is the CK extension of `φ̄`. -/
theorem section_7_ck_conj (hm : 1 ≤ m) :
    CKSmooth (fun q : ℝ × EuclideanPoint m => exp (-q.1) • cliffordConj (besselPrimitive m q.2)) ∧
      smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp (-q.1) • cliffordConj (besselPrimitive m q.2)) = 0 :=
  smoothCKMonogenic_exp_neg_smul_besselPrimitiveConj hm

/-- **[BS02, §7]**, p. 14: `cosh(x₀) A(r) − sinh(x₀) ωA′(r)` is the CK extension of `A(r)`. -/
theorem section_7_ck_A (hm : 1 ≤ m) :
    CKSmooth (fun q : ℝ × EuclideanPoint m =>
        cosh q.1 • besselPrimitiveScalar m q.2 + (-sinh q.1) • besselPrimitiveVector m q.2) ∧
      smoothCKDirac (fun q : ℝ × EuclideanPoint m =>
        cosh q.1 • besselPrimitiveScalar m q.2 + (-sinh q.1) • besselPrimitiveVector m q.2) = 0 :=
  smoothCKMonogenic_besselPrimitiveScalar hm

/-- **[BS02, §7]**, p. 14: `−sinh(x₀) A(r) + cosh(x₀) ωA′(r)` is the CK extension of `ωA′(r)`. -/
theorem section_7_ck_omega_A' (hm : 1 ≤ m) :
    CKSmooth (fun q : ℝ × EuclideanPoint m =>
        (-sinh q.1) • besselPrimitiveScalar m q.2 + cosh q.1 • besselPrimitiveVector m q.2) ∧
      smoothCKDirac (fun q : ℝ × EuclideanPoint m =>
        (-sinh q.1) • besselPrimitiveScalar m q.2 + cosh q.1 • besselPrimitiveVector m q.2) = 0 :=
  smoothCKMonogenic_besselPrimitiveVector hm

/-- **[BS02, §7]**, p. 14, corrected: `∫₁^α e^{λx₀} φ(λx) dλ` is the CK extension of `ψ_α`. -/
theorem section_7_ck_psi (hm : 1 ≤ m) (α : ℝ) :
    CKSmooth (besselWaveletCK (m := m) α) ∧ smoothCKDirac (besselWaveletCK (m := m) α) = 0 :=
  smoothCKMonogenic_besselWaveletCK hm α

/-- **[BS02, §7]**, p. 14: its restriction to `x₀ = 0` is `ψ_α`. -/
theorem section_7_ck_psi_restriction (α : ℝ) (x : EuclideanPoint m) : besselWaveletCK α (0, x) = besselWavelet m α x :=
  besselWaveletCK_zero α x

/-- **[BS02, §7]**, p. 14, corrected: `∫₁^α e^{−λx₀} φ̄(λx) dλ` is the CK extension of `ψ̄_α`. -/
theorem section_7_ck_psi_conj (hm : 1 ≤ m) (α : ℝ) :
    CKSmooth (besselWaveletConjCK (m := m) α) ∧ smoothCKDirac (besselWaveletConjCK (m := m) α) = 0 :=
  smoothCKMonogenic_besselWaveletConjCK hm α

/-- **[BS02, §7]**, p. 14: its restriction to `x₀ = 0` is `ψ̄_α`. -/
theorem section_7_ck_psi_conj_restriction (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletConjCK α (0, x) = cliffordConj (besselWavelet m α x) :=
  besselWaveletConjCK_zero hm α x

/-- **[BS02, §7]**, p. 14, corrected: the CK extension of `Ψ_α`. -/
theorem section_7_ck_Psi (hm : 1 ≤ m) (α : ℝ) :
    CKSmooth (besselWaveletScalarCK (m := m) α) ∧ smoothCKDirac (besselWaveletScalarCK (m := m) α) = 0 :=
  smoothCKMonogenic_besselWaveletScalarCK hm α

/-- **[BS02, §7]**, p. 14: its restriction to `x₀ = 0` is `Ψ_α`. -/
theorem section_7_ck_Psi_restriction (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletScalarCK α (0, x) = besselWaveletScalar m α x :=
  besselWaveletScalarCK_zero α x

/-- **[BS02, §7]**, p. 14, corrected: the CK extension of `Ψ̃_α`. -/
theorem section_7_ck_Psi_tilde (hm : 1 ≤ m) (α : ℝ) :
    CKSmooth (besselWaveletVectorCK (m := m) α) ∧ smoothCKDirac (besselWaveletVectorCK (m := m) α) = 0 :=
  smoothCKMonogenic_besselWaveletVectorCK hm α

/-- **[BS02, §7]**, p. 14: its restriction to `x₀ = 0` is `Ψ̃_α`. -/
theorem section_7_ck_Psi_tilde_restriction (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletVectorCK α (0, x) = besselWaveletVector m α x :=
  besselWaveletVectorCK_zero α x

/-- **[BS02, §7]**, p. 13: `Ψ_α = ½(ψ̄_α + ψ_α)`. -/
theorem section_7_Psi (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletScalar m α x = (1 / 2 : ℝ) • (cliffordConj (besselWavelet m α x) + besselWavelet m α x) :=
  besselWaveletScalar_eq_half hm α x

/-- **[BS02, §7]**, p. 13: `Ψ_α` is real valued, `Ψ_α(x) = ∫₁^α A(λr) dλ`. -/
theorem section_7_Psi_real (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletScalar m α x =
      (∫ t in (1 : ℝ)..α, besselProfileA m (euclideanNormSq (t • x))) • (1 : EuclideanCliffordAlgebra m) :=
  besselWaveletScalar_eq α x

/-- **[BS02, §7]**, p. 13: `Ψ̃_α = ½(ψ̄_α − ψ_α)`. -/
theorem section_7_Psi_tilde (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletVector m α x = (1 / 2 : ℝ) • (cliffordConj (besselWavelet m α x) - besselWavelet m α x) :=
  besselWaveletVector_eq_half hm α x

/-- **[BS02, §7]**, p. 13: `Ψ̃_α` is vector valued, `Ψ̃_α(x) = ω ∫₁^α A′(λr) dλ`. -/
theorem section_7_Psi_tilde_vector (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletVector m α x =
      (-∫ t in (1 : ℝ)..α, t * besselProfileB m (euclideanNormSq (t • x))) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  besselWaveletVector_eq α x

end CK

/-! ## Errata -/

section Errata

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-- **[BS02, §3]**, p. 6, as printed: the last line of the display of `φ`,
`φ = r^{1−m/2}(J_{m/2−1}(r) − ωJ_{m/2}(r))`, is false: the sign of `ωJ_{m/2}` is `+`. -/
theorem section_3_phi_printed (hm : 1 ≤ m) :
    ¬ ∀ x : EuclideanPoint m, 0 < euclideanNorm x → besselPrimitive m x = euclideanNorm x ^ (1 - (m : ℝ) / 2) •
      (besselJ ((m : ℝ) / 2 - 1) (euclideanNorm x) • (1 : EuclideanCliffordAlgebra m) -
        besselJ ((m : ℝ) / 2) (euclideanNorm x) •
          ((euclideanNorm x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x)) :=
  not_forall_besselPrimitive_eq_printed hm

/-- **[BS02, §3, Property 1]**, p. 6, as printed for the conjugate, `∂φ̄ = −φ̄`, is false (`∂φ̄ = φ̄`). -/
theorem property_1_conj_printed (hm : 1 ≤ m) :
    smoothDirac (fun x => cliffordConj (besselPrimitive m x)) ≠ -fun x => cliffordConj (besselPrimitive m x) :=
  not_smoothDirac_besselPrimitiveConj_eq_neg_printed hm

/-- **[BS02, §4]**, p. 8, as printed: the display `φ̂(λx)(u) = (1 − (1/λ) iu) ∫_{S^{m−1}} δ(λη + u) dη`, i.e.
`⟨φ̂(λx), f⟩ = ∫_{S^{m−1}} (1 − iξ) f(λξ) dξ`, lacks the factor `(2π)^{m/2}`. -/
theorem section_4_phi_hat_printed (hm : 0 < m) :
    ¬ ∀ (f : 𝓢(E, V)) (c : ℝ), ∫ x, cliffordCoordMul (besselPrimitiveC m (c • x)) (cliffordHat f x) =
      ∫ u : unitSphere m, cliffordCoordMul (oneSubIVec (u : E)) (f (c • (u : E))) ∂sphereMeasure m :=
  not_forall_integral_besselPrimitiveC_printed hm

/-- **[BS02, §5]**, p. 9, as printed: the last line of the display of `ψ_α`, with `t^{−m/2−1}`, is false for every
`α > 1`; the exponent is `1 − m/2`. -/
theorem section_5_psi_printed (hm : 0 < m) {α : ℝ} (hα : 1 < α) :
    ¬ ∀ x : EuclideanPoint m, 0 < euclideanNorm x → besselWavelet m α x =
      (euclideanNorm x)⁻¹ • cliffordIntervalIntegral m (euclideanNorm x) (α * euclideanNorm x) fun u =>
        u ^ (-((m : ℝ) / 2) - 1) • (besselJ ((m : ℝ) / 2 - 1) u • (1 : EuclideanCliffordAlgebra m) +
          besselJ ((m : ℝ) / 2) u • ((euclideanNorm x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x)) :=
  not_forall_besselWavelet_eq_printed hm hα

/-- **[BS02, §5]**, p. 10, as printed: `(ψ̂_α)^(u) = (2π)^{m/2} ψ_α(u)` is false, `α > 1`; it is `(2π)ᵐ ψ_α(−u)`. -/
theorem section_5_hat_hat_printed (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α) :
    ¬ ∀ u : E, ∫ y, Complex.exp (-(Complex.I * ⟪y, u⟫)) • besselWaveletHat m α y =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • besselWaveletC m α u :=
  not_forall_integral_cexp_neg_smul_besselWaveletHat_printed hm hα

/-- **[BS02, §7]**, p. 14, as printed: the CK extension `exp(x₀) ψ_α(x)` of the table is false: it is not monogenic
for `α ≠ 1` (the extension is `∫₁^α e^{λx₀} φ(λx) dλ`). -/
theorem section_7_ck_psi_printed (hm : 1 ≤ m) {α : ℝ} (hα : α ≠ 1) :
    smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp q.1 • besselWavelet m α q.2) (0, 0) ≠ 0 :=
  smoothCKDirac_exp_smul_besselWavelet_ne_zero hm hα

/-- **[BS02, §7]**, p. 12, as printed: the frequency form of the complete transform,
`F⁺ + F⁻ = (2π)^{−m} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} f̂(y) dy`, is false (`(2π)^{−m/2}`, `ρ^{1−m}`). -/
theorem section_7_complete_printed (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α) :
    ¬ ∀ (f : 𝓢(E, V)) (a : ℝ), 0 < a → ∀ b s, besselTwinTransform m 1 α f a b s + besselTwinTransform m (-1) α f a b s =
      (((2 * π) ^ m : ℝ)⁻¹ * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (indicator {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a} (fun _ => (1 : ℝ)) y • cliffordHat f y) :=
  not_forall_besselTwinTransform_add_printed hm hα

/-- **[BS02, §7]**, p. 13, as printed: the frequency form of `F⁺ − F⁻`,
`(2π)^{−m} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} (Hf)^(y) dy`, is false (`(2π)^{−m/2}`, `ρ^{1−m}`). -/
theorem section_7_difference_printed (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α) :
    ¬ ∀ (f : 𝓢(E, V)) (a : ℝ), 0 < a → ∀ b s, besselTwinTransform m 1 α f a b s - besselTwinTransform m (-1) α f a b s =
      (((2 * π) ^ m : ℝ)⁻¹ * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (indicator {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a} (fun _ => (1 : ℝ)) y •
          cliffordCoordMul (Complex.I • cliffordC m (euclideanVec (‖y‖⁻¹ • y))) (cliffordHat f y)) :=
  not_forall_besselTwinTransform_sub_printed hm hα

end Errata

end CliffordAnalysis.BS02

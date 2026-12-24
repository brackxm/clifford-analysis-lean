/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Literature.DeMartinoEtAl2023FueterSceQian
public import CliffordAnalysis.GeneralizedPower.HarmonicCKPreliminaries
public import CliffordAnalysis.GeneralizedPower.HarmonicGeneralizedCKSeries
public import CliffordAnalysis.GeneralizedPower.HarmonicFueterSceCK
public import CliffordAnalysis.GeneralizedPower.HarmonicCKExamples
public import CliffordAnalysis.GeneralizedPower.HarmonicAppellBasis
public import CliffordAnalysis.Axial.PlaneWaveMoments

/-!
# [DG26]: The harmonic generalized CK extension and the Fueter–Sce theorem

A. De Martino and A. Guzmán Adán, "On the harmonic generalized Cauchy–Kovalevskaya extension and
its connection with the Fueter–Sce theorem," *Trans. Amer. Math. Soc.* 379 (2026), 5391–5428,
doi:10.1090/tran/9614, read in the arXiv version, arXiv:2501.12265v2; the pages cited are the
preprint's.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library. The setting is that of [DDG23] (`Literature/DeMartinoEtAl2023FueterSceQian.lean`):
`R_m`-valued functions of the paravector `x₀ + x` on `R^{m+1}`, the library's
`ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n` with `m = n`; `𝒟 = ∂_{x₀} + ∂_x` is
`smoothCKDirac`, `𝒟̄ = ∂_{x₀} − ∂_x` is `smoothCKConjugateDirac`, `Δ_{m+1}` is
`smoothCKLaplacian`, `Δ_x` is `smoothLaplacian`, `[·]_k` is `gradeProj n k`; harmonic on a
neighbourhood of `Ω` is `SmoothCKHarmonicOnNhd`. An intrinsic holomorphic `f` on `Ω₂` and its
slice function `f(x₀ + x) = α(x₀, |x|) + ωβ(x₀, |x|)` are `f` holomorphic on an open `D ⊆ ℂ` with
`f(z̄) = f(z)‾` and `smoothAxial n (holA f) (holB f)` on `axialDomain n (holDomain D)`; for odd
`m` the paper's `m` is `2M + 1` (or `2M + 3` where `m ≥ 3`); an axially harmonic function
(Definition 2.18) is `∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` with smooth real `a_S`, `b_S`,
harmonic. `HGCK[A₀, A₁]` is `harmonicGeneralizedCK n A₀ A₁`, defined by (3.2), its Bessel
operators read through their power series as in [DDG23, (2.8)]; `GCK[f₀]` is
`generalizedCKAnalytic f₀`; the initial functions live in the coordinates `𝔈 =
euclideanCliffordCoordinateEquiv n`, a real function `a` as `fun t => a t • 𝔈 1`; `γ_m` for
`m = 2M + 1` is `fueterSceConst M`; `P_k^m` is `harmonicAppellPolynomial n k` and `Q_k^m`
`ckAppellPolynomial n k`, realized by `ckRealize`; `σ_m = (sphereMeasure m).real univ =
2π^{m/2}/Γ(m/2)`, so the paper's `Γ(m/2)/(2π^{m/2})` is `σ_m⁻¹`.

Where the formal statement departs from the paper:

* the identities of §§3–6 for functions defined by series (`HGCK`, `GCK`, the plane wave integrals)
  hold near every point of the axis (on `axialDomain n (Metric.ball (t₀, 0) ε)` or the diamond
  `|x₀ − t₀| + |x| < ε`); the paper states them on `Ω`; Theorem 3.1's uniqueness is the uniqueness of
  the axially harmonic function with given initial functions (on a connected axially symmetric
  open set meeting the axis), and the second initial function `−(1/m)∂_x F(x₀, 0)` is
  `∑_S b_S(x₀, 0) e_S` (`smoothCKSpatialDirac_sum_smoothAxial_axis`);
* functions on `Ω₁` are real-analytic near each point; data of the slice extension `S[f₀]` are
  restrictions of intrinsic holomorphic functions (Theorem 2.15, Corollary 2.19, Propositions 5.8
  and 5.9), as in [DDG23];
* Lemma 2.12 is stated off the axis for `α`, `β` differentiable (twice for `Δ`) near `(x₀, |x|)`,
  as `axialPolarMul n α β 1`; Theorem 2.10 needs only `𝒟f = 0` at the point; Lemma 2.8 holds for
  `p = 0` too; Lemma 5.1 is for `h` smooth on an open set of `r > 0`; Lemma 5.4 (5.2) is for
  `1 ≤ ℓ`, `(ℓ − 1)!` being undefined at `ℓ = 0`, where `Δ^{(m−1)/2} 𝒟 f = 0` is stated separately;
* Theorem 4.2 is stated for scalar harmonic `P_k`, `k ≤ j`, both parities, `m ≥ 2`; Theorem 4.3,
  Propositions 5.10, 6.9 and 6.14 have cosh and sinh through their series, sinh acting on a
  primitive; Proposition 5.8 is for odd `m`;
* (6.6) is stated multiplied out and for real `a`; Lemma 6.2 for `m ≥ 1`, Lemma 6.7 2) for
  `m ≥ 2` and its Gamma identity for every `ℓ ∈ ℕ`; Theorem 6.5 with `|x|` the paravector norm;
  Proposition 6.6 without `|x| < 1`; Theorem 6.4 and Proposition 6.10 for every `k`, `m`;
* Theorem 6.12's basis statement for data given by power series about `0`;
* the examples of §3 are stated for `|x| > 0`, `J̃_ν(ρ) = ρ^{−ν} J_ν(ρ)` and `ω|x|^{2ℓ+1}` as
  `x|x|^{2ℓ}`;
* errata (README errata, each with a `_printed` refutation): (2.9); Examples 2 and 3 of §3;
  Theorem 4.2; Theorem 4.3; the lower squares of (5.6) and (5.14); (5.9); Proposition 6.6;
  Proposition 6.13's exponent; Proposition 6.14; Theorem 6.15's first two identities;
* not restated: the diagrams beyond the identities stated, and Remark 2.11, a restatement of
  Theorem 2.13's series.

This file is [DG26]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Topology Set MeasureTheory Real

open scoped Nat ContDiff

open Polynomial (aeval hermite)
open MvPolynomial (eval)
open Finset (range)
open Complex (I)

open ClassicalAnalysis

namespace CliffordAnalysis.DG26

variable {n : ℕ} {f : ℂ → ℂ} {D : Set ℂ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### §2: preliminaries -/

/-- **[DG26, Theorem 2.3], p. 4** (the representation theorem, quoted from [9]): a slice monogenic
`f` on `Ω = Ω₂ × S^{m−1}` is `f(u + ωv) = α(u, v) + ωβ(u, v)` with `α` even, `β` odd in `v`
(2.1), and the Cauchy–Riemann system (2.2); `α`, `β` real analytic. -/
theorem theorem_2_3 {n : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω₀ : unitSphere n) :
    (∀ η : unitSphere n, ∀ z ∈ D,
      f (slicePoint η z) = sliceEven f ω₀ z + sliceUnit η * sliceOdd f ω₀ z) ∧
    (∀ z, sliceEven f ω₀ (conj z) = sliceEven f ω₀ z ∧ sliceOdd f ω₀ (conj z) = -sliceOdd f ω₀ z) ∧
    (∀ z ∈ D,
      fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (sliceEven f ω₀ w)) z 1 =
          fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (sliceOdd f ω₀ w)) z I ∧
        fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (sliceEven f ω₀ w)) z I =
          -fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (sliceOdd f ω₀ w)) z 1) ∧
    AnalyticOnNhd ℝ (fun z => euclideanCliffordCoordinateEquiv n (sliceEven f ω₀ z)) D ∧
      AnalyticOnNhd ℝ (fun z => euclideanCliffordCoordinateEquiv n (sliceOdd f ω₀ z)) D :=
  DDG23.theorem_2_4 hD hc hsymm hx₀ hf ω₀

/-- **[DG26, Theorem 2.5], p. 6**: the slice extension `S_C` maps `H(Ω₂) ⊗ R_m` into `SM(Ω)` and is
inverted by the restriction to the real line. -/
theorem theorem_2_5 {n : ℕ} {F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : ∀ z ∈ D, F (conj z) = conj (F z))
    (hFd : DifferentiableOn ℂ F D) (c : EuclideanCliffordAlgebra n) :
    IsSliceMonogenicOn (fun p => sliceExtension F p * c) (axialSliceDomain D) ∧
      ∀ x : ℝ, sliceExtension F (x, (0 : EuclideanPoint n)) =
        algebraMap ℝ (EuclideanCliffordAlgebra n) (F x).re :=
  DDG23.theorem_2_6 hD hsymm hF hFd c

/-- **[DG26, Theorem 2.5], p. 6**, injectivity: a slice monogenic function is determined by its
restriction to the real line. -/
theorem theorem_2_5_injective {n : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f f' : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D))
    (hf' : IsSliceMonogenicOn f' (axialSliceDomain D))
    (heq : ∀ x : ℝ, (x : ℂ) ∈ D → f (x, 0) = f' (x, 0)) :
    EqOn f f' (axialSliceDomain D) :=
  DDG23.theorem_2_6_injective hD hc hsymm hx₀ hf hf' heq

/-- **[DG26, Theorem 2.5], p. 6**, surjectivity: `SM(Ω) ≅ H(Ω₂) ⊗ R_m`. -/
theorem theorem_2_5_surjective {n : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω₀ : unitSphere n) :
    (∀ A, DifferentiableOn ℂ (sliceComponent f ω₀ A) D ∧
      ∀ z, sliceComponent f ω₀ A (conj z) = conj (sliceComponent f ω₀ A z)) ∧
    ∀ p ∈ axialSliceDomain D,
      f p = ∑ A, sliceExtension (sliceComponent f ω₀ A) p * euclideanCliffordBasis n A :=
  DDG23.theorem_2_6_surjective hD hc hsymm hx₀ hf ω₀

/-- **[DG26, Lemma 2.8, (2.4)], p. 6**, `j = 2p`: `Δ_x(x^{2p}) = −4p(m/2 + p − 1) x^{2p−2}`. -/
theorem lemma_2_8_even (p : ℕ) (x : EuclideanPoint n) :
    smoothLaplacian (fun y => ιₙ y ^ (2 * p)) x =
      (-4 * p * ((n : ℝ) / 2 + p - 1)) • ιₙ x ^ (2 * p - 2) :=
  smoothLaplacian_ι_pow_two_mul p x

/-- **[DG26, Lemma 2.8, (2.4)], p. 6**, `j = 2p + 1`: `Δ_x(x^{2p+1}) = −4p(m/2 + p) x^{2p−1}`. -/
theorem lemma_2_8_odd (p : ℕ) (x : EuclideanPoint n) :
    smoothLaplacian (fun y => ιₙ y ^ (2 * p + 1)) x =
      (-4 * p * ((n : ℝ) / 2 + p)) • ιₙ x ^ (2 * p - 1) :=
  smoothLaplacian_ι_pow_two_mul_add_one p x

/-- **[DG26, Theorem 2.10, (2.7)], p. 7**, the Vekua system: for `f = α(x₀, r) + ωβ(x₀, r)`
monogenic at `x ≠ 0`, `∂₀α − ∂_rβ = (m−1)/r β` and `∂₀β + ∂_rα = 0`. -/
theorem theorem_2_10 {α β : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) (hα : ContDiffAt ℝ 1 α (p.1, euclideanNorm p.2))
    (hβ : ContDiffAt ℝ 1 β (p.1, euclideanNorm p.2))
    (hf : smoothCKDirac (axialPolarMul n α β fun _ => 1) p = 0) :
    axialTimeDeriv α (p.1, euclideanNorm p.2) - axialRadialDeriv β (p.1, euclideanNorm p.2) =
        ((n : ℝ) - 1) / euclideanNorm p.2 * β (p.1, euclideanNorm p.2) ∧
      axialTimeDeriv β (p.1, euclideanNorm p.2) + axialRadialDeriv α (p.1, euclideanNorm p.2) =
        0 :=
  vekua_of_smoothCKDirac_axialPolarMul_one hp hα hβ hf

/-- **[DG26, Lemma 2.12, (2.8)], p. 7**: `𝒟 f = (∂₀α − ∂_rβ − (m−1)/r β) + ω(∂₀β + ∂_rα)`, off the
axis. -/
theorem lemma_2_12_dirac {α β : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) (hα : ContDiffAt ℝ 1 α (p.1, euclideanNorm p.2))
    (hβ : ContDiffAt ℝ 1 β (p.1, euclideanNorm p.2)) :
    smoothCKDirac (axialPolarMul n α β fun _ => 1) p =
      (axialTimeDeriv α (p.1, euclideanNorm p.2) - axialRadialDeriv β (p.1, euclideanNorm p.2) -
          ((n : ℝ) - 1) / euclideanNorm p.2 * β (p.1, euclideanNorm p.2)) •
          (1 : EuclideanCliffordAlgebra n) +
        (axialTimeDeriv β (p.1, euclideanNorm p.2) + axialRadialDeriv α (p.1, euclideanNorm p.2)) •
          ιₙ ((euclideanNorm p.2)⁻¹ • p.2) :=
  smoothCKDirac_axialPolarMul_one hp hα hβ

/-- **[DG26, Lemma 2.12], p. 7**: `𝒟̄ f = (∂₀α + ∂_rβ + (m−1)/r β) + ω(∂₀β − ∂_rα)`, off the axis. -/
theorem lemma_2_12_conjugateDirac {α β : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) (hα : ContDiffAt ℝ 1 α (p.1, euclideanNorm p.2))
    (hβ : ContDiffAt ℝ 1 β (p.1, euclideanNorm p.2)) :
    smoothCKConjugateDirac (axialPolarMul n α β fun _ => 1) p =
      (axialTimeDeriv α (p.1, euclideanNorm p.2) + axialRadialDeriv β (p.1, euclideanNorm p.2) +
          ((n : ℝ) - 1) / euclideanNorm p.2 * β (p.1, euclideanNorm p.2)) •
          (1 : EuclideanCliffordAlgebra n) +
        (axialTimeDeriv β (p.1, euclideanNorm p.2) - axialRadialDeriv α (p.1, euclideanNorm p.2)) •
          ιₙ ((euclideanNorm p.2)⁻¹ • p.2) :=
  smoothCKConjugateDirac_axialPolarMul_one hp hα hβ

/-- **[DG26, Lemma 2.12, (2.9)], p. 7**, corrected: `Δ f = ∂₀²α + ∂_r²α + (m−1)/r ∂_rα +
ω(∂₀²β + ∂_r²β + (m−1)∂_r(β/r))`, off the axis (README errata). -/
theorem lemma_2_12_laplacian {α β : ℝ × ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) (hα : ContDiffAt ℝ 2 α (p.1, euclideanNorm p.2))
    (hβ : ContDiffAt ℝ 2 β (p.1, euclideanNorm p.2)) :
    smoothCKLaplacian (axialPolarMul n α β fun _ => 1) p =
      (axialTimeDeriv (axialTimeDeriv α) (p.1, euclideanNorm p.2) +
          axialRadialDeriv (axialRadialDeriv α) (p.1, euclideanNorm p.2) +
          ((n : ℝ) - 1) / euclideanNorm p.2 * axialRadialDeriv α (p.1, euclideanNorm p.2)) •
          (1 : EuclideanCliffordAlgebra n) +
        (axialTimeDeriv (axialTimeDeriv β) (p.1, euclideanNorm p.2) +
            axialRadialDeriv (axialRadialDeriv β) (p.1, euclideanNorm p.2) +
            ((n : ℝ) - 1) * axialRadialDeriv (fun q => β q / q.2) (p.1, euclideanNorm p.2)) •
          ιₙ ((euclideanNorm p.2)⁻¹ • p.2) :=
  smoothCKLaplacian_axialPolarMul_one hp hα hβ

/-- **[DG26, Lemma 2.12, (2.9)], p. 7**, as printed: with `2/r ∂_rα` for `(m−1)/r ∂_rα` and `∂₀²β`
without `ω` the formula fails, for `m = 2`, `α = r²`, `β = 0`. -/
theorem lemma_2_12_laplacian_printed :
    ¬ ∀ (α β : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint 2), ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
      p.2 ≠ 0 →
      smoothCKLaplacian (axialPolarMul 2 α β fun _ => 1) p =
        (axialTimeDeriv (axialTimeDeriv α) (p.1, euclideanNorm p.2) +
            axialTimeDeriv (axialTimeDeriv β) (p.1, euclideanNorm p.2) +
            axialRadialDeriv (axialRadialDeriv α) (p.1, euclideanNorm p.2) +
            2 / euclideanNorm p.2 * axialRadialDeriv α (p.1, euclideanNorm p.2)) •
            (1 : EuclideanCliffordAlgebra 2) +
          (axialRadialDeriv (axialRadialDeriv β) (p.1, euclideanNorm p.2) +
              ((2 : ℝ) - 1) * axialRadialDeriv (fun q => β q / q.2) (p.1, euclideanNorm p.2)) •
            CliffordAlgebra.ι (euclideanQuadraticForm 2) ((euclideanNorm p.2)⁻¹ • p.2) :=
  not_smoothCKLaplacian_axialPolarMul_one_eq_printed

/-- **[DG26, Theorem 2.13, (2.10)], p. 7** (quoted from [14]): the generalized CK extension of an
analytic `f₀`, monogenic near `Ω₁`, in Bessel form, `f₀` on the axis. -/
theorem theorem_2_13 {n : ℕ} (hn : n ≠ 0) {f₀ : ℝ → EuclideanCliffordCoordinates n}
    {Ω₁ : Set ℝ} (hf : AnalyticOnNhd ℝ f₀ Ω₁) :
    (∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ (∀ t ∈ Ω₁, ((t, 0) : ℝ × EuclideanPoint n) ∈ U) ∧
      SmoothCKMonogenicOnNhd (generalizedCKAnalytic f₀) U ∧ ∀ p ∈ U,
        euclideanCliffordCoordinateEquiv n (generalizedCKAnalytic f₀ p) =
          generalizedCKBesselEvenOp n (euclideanNorm p.2) f₀ p.1 +
            euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 *
              (euclideanCliffordCoordinateEquiv n).symm
                (generalizedCKBesselOddOp n (euclideanNorm p.2) (deriv f₀) p.1))) ∧
      ∀ t : ℝ, euclideanCliffordCoordinateEquiv n (generalizedCKAnalytic f₀ (t, 0)) = f₀ t :=
  DDG23.theorem_2_10 hn hf

/-- **[DG26, Theorem 2.14], p. 8** (the Fueter–Sce theorem): for `m = 2M + 1` and `f` intrinsic
holomorphic, `Δ^{(m−1)/2}[α(x₀, r) + ωβ(x₀, r)]` is monogenic on `Ω = Ω₂ × S^{m−1}`. -/
theorem theorem_2_14 (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (axialDomain (2 * m + 1) (holDomain D)) :=
  DDG23.equation_1_2 m hD hf hint

/-- **[DG26, Theorem 2.15], p. 8**: `Δ^{(m−1)/2} ∘ S[f₀]` is axially monogenic, `m = 2M + 1`, for
`f₀` the restriction of an intrinsic holomorphic `f`. -/
theorem theorem_2_15 (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (axialDomain (2 * m + 1) (holDomain D)) ∧
    EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (smoothAxial (2 * m + 1) (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holA f) q)
        (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holB f) q))
      (axialDomain (2 * m + 1) (holDomain D)) :=
  DDG23.theorem_3_2 m hD hf hint

/-- **[DG26, Theorem 2.16, (2.11)], p. 8** (from [15]): for `m = 2M + 1`,
`Δ^{(m−1)/2} f(x₀ + x) = γ_m GCK[f^{(m−1)}]` near every real point,
`γ_m = (−1)^{(m−1)/2} 2^{m−1}/(m−1)! Γ((m+1)/2)² = (−1)^M (2M)!!/(2M − 1)!!`. -/
theorem theorem_2_16 (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (generalizedCKAnalytic fun t => ((-1) ^ m * ((2 * m)‼ : ℝ) / ((2 * m - 1)‼ : ℝ) *
          (iteratedDeriv (2 * m) f t).re) • euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) :=
  DDG23.theorem_4_2 m hD hf hint ht₀

/-- **[DG26, Remark 2.17], p. 8**: Theorem 2.16 in every dimension `m`, `τ_m` the series of the
Fueter–Sce–Qian map over a Taylor expansion. -/
theorem remark_2_17 {n : ℕ} (hn : n ≠ 0) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        (euclideanCliffordCoordinateEquiv n ((qianLambda n / (n - 1)!) • generalizedCKAnalytic
          (deriv^[n - 1] fun s => (f s).re •
            euclideanCliffordCoordinateEquiv n (1 : EuclideanCliffordAlgebra n)) p)) :=
  DDG23.theorem_4_7 hn hD hf hint ht₀

/-- **[DG26, Corollary 2.19], p. 8**: for `m = 2M + 3`, `g = Δ^{(m−3)/2} 𝒟 S[f₀]` is axially
harmonic on `Ω`, and `𝒟̄ g = Δ^{(m−1)/2} S[f₀]` is axially monogenic there. -/
theorem corollary_2_19 (M : ℕ)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKHarmonicOnNhd
        (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f))))
        (axialDomain (2 * M + 3) (holDomain D)) ∧
      (∃ A : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ A (holDomain D) ∧
        EqOn (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f))))
          (smoothAxial (2 * M + 3) A fun _ => 0) (axialDomain (2 * M + 3) (holDomain D))) ∧
      EqOn (smoothCKConjugateDirac
          (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f)))))
        (smoothCKLaplacian^[M + 1] (smoothAxial (2 * M + 3) (holA f) (holB f)))
        (axialDomain (2 * M + 3) (holDomain D)) ∧
      SmoothCKMonogenicOnNhd (smoothCKLaplacian^[M + 1] (smoothAxial (2 * M + 3) (holA f) (holB f)))
        (axialDomain (2 * M + 3) (holDomain D)) :=
  axiallyHarmonic_smoothCKLaplacian_iterate_smoothCKDirac_holomorphic M hD hf hint

/-! ### §3: the harmonic generalized CK extension -/

/-- **[DG26, Theorem 3.1, (3.2)], p. 9**, existence: for analytic `A₀`, `A₁` on `Ω₁`, the harmonic
generalized CK extension `HGCK[A₀, A₁]` of (3.2) is harmonic on an axially symmetric open
neighbourhood `axialDomain n V` of `Ω₁`. -/
theorem theorem_3_1 (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {Ω₁ : Set ℝ} (h₀ : AnalyticOnNhd ℝ A₀ Ω₁)
    (h₁ : AnalyticOnNhd ℝ A₁ Ω₁) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (∀ t ∈ Ω₁, (t, (0 : ℝ)) ∈ V) ∧
      SmoothCKHarmonicOnNhd (harmonicGeneralizedCK n A₀ A₁) (axialDomain n V) :=
  exists_smoothCKHarmonicOnNhd_harmonicGeneralizedCK hn h₀ h₁

/-- **[DG26, Theorem 3.1, (3.1), (3.5), (3.6)], pp. 9–10**: `HGCK[A₀, A₁] = ∑ⱼ xʲ Aⱼ(x₀)`,
`A_{2j} = Γ(m/2)/(2^{2j} j! Γ(m/2+j)) ∂^{2j}A₀`,
`A_{2j+1} = Γ(m/2+1)/(2^{2j} j! Γ(m/2+j+1)) ∂^{2j}A₁`, near the axis. -/
theorem theorem_3_1_series (hn : n ≠ 0) {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n}
    {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀) (h₁ : AnalyticAt ℝ A₁ t₀) :
    ∃ R > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < R →
      HasSum (fun j => 𝔈 (ιₙ p.2 ^ j * (𝔈).symm (harmonicGeneralizedCKCoeff n A₀ A₁ j p.1)))
        (𝔈 (harmonicGeneralizedCK n A₀ A₁ p)) :=
  hasSum_harmonicGeneralizedCK hn h₀ h₁

/-- **[DG26, Theorem 3.1], p. 9**: `HGCK[A₀, A₁]` is of axial type near the axis,
`∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` with smooth `a_S`, `b_S`. -/
theorem theorem_3_1_axial (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀)
    (h₁ : AnalyticAt ℝ A₁ t₀) :
    ∃ ε > 0, ∃ a b : Finset (Fin n) → ℝ × ℝ → ℝ,
      (∀ S, ContDiffOn ℝ ∞ (a S) (Metric.ball (t₀, 0) ε)) ∧
      (∀ S, ContDiffOn ℝ ∞ (b S) (Metric.ball (t₀, 0) ε)) ∧
      EqOn (harmonicGeneralizedCK n A₀ A₁)
        (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
        (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  exists_harmonicGeneralizedCK_eq_sum_smoothAxial hn h₀ h₁

/-- **[DG26, Theorem 3.1, (3.3)], p. 9**: `HGCK[A₀, A₁](x₀, 0) = A₀(x₀)`. -/
theorem theorem_3_1_eq_3_3_first (A₀ A₁ : ℝ → EuclideanCliffordCoordinates n) (t : ℝ) :
    𝔈 (harmonicGeneralizedCK n A₀ A₁ (t, 0)) = A₀ t :=
  harmonicGeneralizedCK_axis A₀ A₁ t

/-- **[DG26, Theorem 3.1, (3.3)], p. 9**: `−(1/m) ∂_x HGCK[A₀, A₁](x₀, 0) = A₁(x₀)`, written
`∂_x HGCK(x₀, 0) = −m A₁(x₀)`. -/
theorem theorem_3_1_eq_3_3_second (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {t : ℝ} (h₀ : AnalyticAt ℝ A₀ t)
    (h₁ : AnalyticAt ℝ A₁ t) :
    𝔈 (smoothCKSpatialDirac (harmonicGeneralizedCK n A₀ A₁) (t, 0)) = -((n : ℝ) • A₁ t) :=
  smoothCKSpatialDirac_harmonicGeneralizedCK_axis hn h₀ h₁

/-- **[DG26, Theorem 3.1], p. 9**, uniqueness: an axially harmonic function on a connected axially
symmetric open set meeting the axis whose two initial functions vanish is zero. -/
theorem theorem_3_1_uniqueness (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a b : Finset (Fin n) → ℝ × ℝ → ℝ}
    (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U) (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hF : SmoothCKHarmonicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U)
    (h0 : ∀ t, (t, (0 : ℝ)) ∈ U → ∀ S, a S (t, 0) = 0 ∧ b S (t, 0) = 0) :
    EqOn (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) 0
      (axialDomain n U) :=
  eqOn_zero_of_sum_smoothAxial_harmonic hn hU hUc ha hb hF ht₀ h0

/-- **[DG26, §3, p. 10]**: `HGCK : (A(Ω₁) ⊗ R_m)² → AH(Ω)` is onto: every axially harmonic
function is, near the axis, the harmonic extension of its initial functions, which are analytic. -/
theorem section_3_bijection (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hF : SmoothCKHarmonicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) :
    AnalyticAt ℝ (fun t => 𝔈 (∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S))
        t₀ ∧
      AnalyticAt ℝ (fun t => 𝔈 (∑ S, b S (t, 0) • euclideanCliffordBasis n S)) t₀ ∧
      ∃ ε > 0, EqOn (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
        (harmonicGeneralizedCK n
          (fun t => 𝔈 (∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S))
          (fun t => 𝔈 (∑ S, b S (t, 0) • euclideanCliffordBasis n S)))
        (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  eqOn_harmonicGeneralizedCK_of_axial hn hU ha hb hF ht₀

/-- **[DG26, Remark 3.2], p. 11**: `HGCK[A₀, A₁] = HGCK[A₀, 0] + HGCK[0, A₁]`. -/
theorem remark_3_2 (A₀ A₁ : ℝ → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) :
    harmonicGeneralizedCK n A₀ A₁ p =
      harmonicGeneralizedCK n A₀ 0 p + harmonicGeneralizedCK n 0 A₁ p :=
  harmonicGeneralizedCK_add_zero A₀ A₁ p

/-- **[DG26, Proposition 3.3, (3.9)], p. 11**: for real analytic `A₀`, `A₁` and a primitive `𝒜₁` of
`A₁`, `HGCK[A₀, A₁] = [GCK[A₀]]₀ + m [GCK[𝒜₁]]₁` near the axis. -/
theorem proposition_3_3_eq_3_9 (hn : n ≠ 0) {a₀ a₁ 𝒜 : ℝ → ℝ} {t₀ : ℝ}
    (h₀ : AnalyticAt ℝ a₀ t₀) (h𝒜 : AnalyticAt ℝ 𝒜 t₀)
    (hd : ∀ᶠ s in 𝓝 t₀, HasDerivAt 𝒜 (a₁ s) s) :
    ∃ ε > 0, EqOn (harmonicGeneralizedCK n (fun s => a₀ s • 𝔈 1) (fun s => a₁ s • 𝔈 1))
      (fun p => gradeProj n 0 (generalizedCKAnalytic (fun s => a₀ s • 𝔈 1) p) +
        (n : ℝ) • gradeProj n 1 (generalizedCKAnalytic (fun s => 𝒜 s • 𝔈 1) p))
      (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  exists_eqOn_harmonicGeneralizedCK_smul_one hn h₀ h𝒜 hd

/-- **[DG26, Proposition 3.3, (3.10)], p. 11**: `GCK[A₀] = HGCK[A₀, 0] + (1/m) HGCK[0, ∂₀A₀]`
wherever the series of `GCK[A₀]` converges. -/
theorem proposition_3_3_eq_3_10 (hn : n ≠ 0)
    (A₀ : ℝ → EuclideanCliffordCoordinates n) {p : ℝ × EuclideanPoint n}
    (h : Summable (generalizedCKAxisTerm A₀ p.1 p.2)) :
    generalizedCKAnalytic A₀ p = harmonicGeneralizedCK n A₀ 0 p +
      (1 / (n : ℝ)) • harmonicGeneralizedCK n 0 (deriv A₀) p :=
  generalizedCKAnalytic_eq_harmonicGeneralizedCK_add hn A₀ h

/-- **[DG26, (3.15)], p. 12** (from [17, Remark 2.1]): `GCK[e^{x₀}] = Γ(m/2) 2^{m/2−1}
(J̃_{m/2−1}(|x|) + J̃_{m/2}(|x|) x) e^{x₀}`, `J̃_ν(ρ) = ρ^{−ν}J_ν(ρ)`, for `|x| > 0`. -/
theorem equation_3_15 (hn : n ≠ 0) (v : EuclideanCliffordCoordinates n)
    (t : ℝ) {x : EuclideanPoint n} (hx : 0 < euclideanNorm x) :
    𝔈 (generalizedCKAnalytic (fun u => exp u • v) (t, x)) =
      (Gamma (n / 2) * 2 ^ ((n : ℝ) / 2 - 1) * exp t) •
        ((euclideanNorm x ^ (-((n : ℝ) / 2 - 1)) *
            besselJ ((n : ℝ) / 2 - 1) (euclideanNorm x)) • v +
          (euclideanNorm x ^ (-((n : ℝ) / 2)) * besselJ ((n : ℝ) / 2) (euclideanNorm x)) •
            𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * (𝔈).symm v)) :=
  generalizedCKAnalytic_exp_eq_besselTilde hn v t hx

/-- **[DG26, (3.16)], p. 12** (from [17]): the generalized CK extension of `e^{−x₀²/2}` through the
Hermite polynomials `H_n`, on all of `ℝ^{m+1}` (the paper applies it to `e^{−x₀²}`, README
errata). -/
theorem equation_3_16 (hn : n ≠ 0) (v : EuclideanCliffordCoordinates n)
    (t : ℝ) (x : EuclideanPoint n) :
    𝔈 (generalizedCKAnalytic (fun u => exp (-(u ^ 2 / 2)) • v) (t, x)) =
      (Gamma (n / 2) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ)) / (Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial)) *
          exp (-(t ^ 2 / 2))) • v -
        (Gamma (n / 2) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ + 1)) /
            (Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial)) * exp (-(t ^ 2 / 2))) •
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * (𝔈).symm v) :=
  generalizedCKAnalytic_gaussian_eq hn v t x

/-- **[DG26, §3, Example 1], p. 12**: `HGCK[e^{x₀}, e^{x₀}] = Γ(m/2) 2^{m/2−1}(J̃_{m/2−1}(|x|) +
m J̃_{m/2}(|x|) x) e^{x₀}`, `|x| > 0`. -/
theorem example_1 (hn : n ≠ 0) (t : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    𝔈 (harmonicGeneralizedCK n (fun u => exp u • 𝔈 1) (fun u => exp u • 𝔈 1) (t, x)) =
      (Gamma (n / 2) * 2 ^ ((n : ℝ) / 2 - 1) * exp t) •
        ((euclideanNorm x ^ (-((n : ℝ) / 2 - 1)) *
            besselJ ((n : ℝ) / 2 - 1) (euclideanNorm x)) • 𝔈 1 +
          ((n : ℝ) * (euclideanNorm x ^ (-((n : ℝ) / 2)) *
            besselJ ((n : ℝ) / 2) (euclideanNorm x))) • 𝔈 (ιₙ x)) :=
  harmonicGeneralizedCK_exp_exp hn t hx

/-- **[DG26, §3, Example 2], p. 12**, corrected: for `A₀ = e^{x₀}`, `A₁ = −x₀e^{−x₀²/2}` (primitive
`e^{−x₀²/2}`), the printed formula holds (README errata). -/
theorem example_2 (hn : n ≠ 0) (t : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    𝔈 (harmonicGeneralizedCK n (fun u => exp u • 𝔈 1)
        (fun u => (-u * exp (-(u ^ 2 / 2))) • 𝔈 1) (t, x)) =
      Gamma (n / 2) • ((2 ^ ((n : ℝ) / 2 - 1) * (euclideanNorm x ^ (-((n : ℝ) / 2 - 1)) *
          besselJ ((n : ℝ) / 2 - 1) (euclideanNorm x)) * exp t) • 𝔈 1 -
        ((n : ℝ) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ + 1)) /
            (Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial)) *
          exp (-(t ^ 2 / 2))) • 𝔈 (ιₙ x)) :=
  harmonicGeneralizedCK_exp_gaussianDeriv hn t hx

/-- **[DG26, §3, Example 2], p. 12**, as printed: for `A₁ = −2x₀e^{−x₀²}` the formula fails. -/
theorem example_2_printed (hn : n ≠ 0) :
    ¬ ∀ p : ℝ × EuclideanPoint n, 0 < euclideanNorm p.2 →
      𝔈 (harmonicGeneralizedCK n (fun u => exp u • 𝔈 1)
          (fun u => (-2 * u * exp (-u ^ 2)) • 𝔈 1) p) =
        Gamma (n / 2) • ((2 ^ ((n : ℝ) / 2 - 1) * (euclideanNorm p.2 ^ (-((n : ℝ) / 2 - 1)) *
            besselJ ((n : ℝ) / 2 - 1) (euclideanNorm p.2)) * exp p.1) • 𝔈 1 -
          ((n : ℝ) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm p.2 ^ (2 * ℓ) *
            aeval p.1 (hermite (2 * ℓ + 1)) /
              (Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial)) *
            exp (-(p.1 ^ 2 / 2))) • 𝔈 (ιₙ p.2)) :=
  not_harmonicGeneralizedCK_exp_gaussian_printed hn

/-- **[DG26, §3, Example 3], p. 12**, corrected: `HGCK[e^{−x₀²/2}, e^{x₀}]`, with the factor
`2^{m/2−1}` in the vector part (README errata). -/
theorem example_3 (hn : n ≠ 0) (t : ℝ) {x : EuclideanPoint n}
    (hx : 0 < euclideanNorm x) :
    𝔈 (harmonicGeneralizedCK n (fun u => exp (-(u ^ 2 / 2)) • 𝔈 1) (fun u => exp u • 𝔈 1)
        (t, x)) =
      Gamma (n / 2) • (((∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ)) / (Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial)) *
          exp (-(t ^ 2 / 2))) • 𝔈 1 +
        ((n : ℝ) * 2 ^ ((n : ℝ) / 2 - 1) * (euclideanNorm x ^ (-((n : ℝ) / 2)) *
          besselJ ((n : ℝ) / 2) (euclideanNorm x)) * exp t) • 𝔈 (ιₙ x)) :=
  harmonicGeneralizedCK_gaussian_exp hn t hx

/-- **[DG26, §3, Example 3], p. 12**, as printed (`A₀ = e^{−x₀²}`, no factor `2^{m/2−1}`): fails. -/
theorem example_3_printed (hn : n ≠ 0) :
    ¬ ∀ p : ℝ × EuclideanPoint n, 0 < euclideanNorm p.2 →
      𝔈 (harmonicGeneralizedCK n (fun u => exp (-u ^ 2) • 𝔈 1) (fun u => exp u • 𝔈 1) p) =
        Gamma (n / 2) • (((∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm p.2 ^ (2 * ℓ) *
            aeval p.1 (hermite (2 * ℓ)) / (Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial)) *
            exp (-(p.1 ^ 2 / 2))) • 𝔈 1 +
          ((n : ℝ) * (euclideanNorm p.2 ^ (-((n : ℝ) / 2)) *
            besselJ ((n : ℝ) / 2) (euclideanNorm p.2)) * exp p.1) • 𝔈 (ιₙ p.2)) :=
  not_harmonicGeneralizedCK_gaussian_exp_printed hn

/-! ### §4: plane waves -/

/-- **[DG26, Theorem 4.1], p. 12** (from [18]): `GCK[f₀] = Γ(m/2)/(2π^{m/2})
∫ exp(⟨ω, x⟩ω∂₀) dS_ω f₀`, the exponential through its series, near the axis. -/
theorem theorem_4_1 {n : ℕ} (hn : n ≠ 0) {f₀ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f₀ t₀) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      (sphereMeasure n).real univ • euclideanCliffordCoordinateEquiv n (generalizedCKAnalytic f₀ p) =
        ∫ η, ∑' j : ℕ, ((j ! : ℝ)⁻¹) • euclideanCliffordCoordinateEquiv n
          (((p.2 ⬝ᵥ spherePoint η) • CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint η)) ^ j *
            (euclideanCliffordCoordinateEquiv n).symm (iteratedDeriv j f₀ p.1)) ∂sphereMeasure n :=
  DDG23.theorem_5_2_first hn hf

/-- **[DG26, Theorem 4.2], p. 13** (Funk–Hecke), corrected: for `P_k` harmonic homogeneous of degree
`k`, `k ≤ j`, `j − k` even, `∫ ⟨x, ω⟩ʲ P_k(ω) dS_ω = j!/(j−k)! 2π^{(m−1)/2}/2ᵏ
Γ((j−k+1)/2)/Γ((m+j+k)/2) |x|^{j−k} P_k(x)`, `m ≥ 2` (README errata). -/
theorem theorem_4_2 (hn : 2 ≤ n) {k j : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n k) (x : EuclideanPoint n)
    (hkj : k ≤ j) (hjk : Even (j - k)) :
    ∫ η, (x ⬝ᵥ spherePoint η) ^ j * eval (spherePoint η) p ∂sphereMeasure n =
      funkHeckePowerConstant n j k * euclideanNorm x ^ (j - k) * eval x p :=
  integral_dotProduct_pow_mul_harmonic_of_even hn hp x hkj hjk

/-- **[DG26, Theorem 4.2], p. 13**: for `j − k` odd the integral vanishes. -/
theorem theorem_4_2_odd (hn : 2 ≤ n) {k j : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n k) (x : EuclideanPoint n)
    (hkj : k ≤ j) (hjk : ¬ Even (j - k)) :
    ∫ η, (x ⬝ᵥ spherePoint η) ^ j * eval (spherePoint η) p ∂sphereMeasure n = 0 :=
  integral_dotProduct_pow_mul_harmonic_of_odd hn hp x hkj hjk

/-- **[DG26, Theorem 4.2], p. 13**, as printed: for `j = 1`, `k = 0`, `P₀ = 1` the left side is `0`,
the printed right side is not. -/
theorem theorem_4_2_printed (hn : n ≠ 0) {x : EuclideanPoint n} (hx : x ≠ 0) :
    ∫ η, (x ⬝ᵥ spherePoint η) ^ 1 * 1 ∂sphereMeasure n ≠
      funkHeckePowerConstant n 1 0 * euclideanNorm x ^ (1 - 0) * 1 :=
  integral_dotProduct_pow_one_ne_printed hn hx

/-- **[DG26, Theorem 4.2], p. 13**, as printed for homogeneous `P_k`: `P₂ = |x|²`, `j = 2` fails. -/
theorem theorem_4_2_harmonic_printed (hn : n ≠ 0) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    ∫ η, (x ⬝ᵥ spherePoint η) ^ 2 * (spherePoint η ⬝ᵥ spherePoint η) ∂sphereMeasure n ≠
      funkHeckePowerConstant n 2 2 * euclideanNorm x ^ (2 - 2) * (x ⬝ᵥ x) :=
  integral_dotProduct_sq_mul_normSq_ne_printed hn hx

/-- **[DG26, (4.1)], p. 13**: `x^{2j} = (−1)ʲ|x|^{2j} = (−1)ʲΓ(m/2+j)/(2π^{(m−1)/2}Γ(j+1/2))
∫⟨x, ω⟩^{2j} dS_ω`. -/
theorem equation_4_1 (hn : n ≠ 0) (x : EuclideanPoint n) (j : ℕ) :
    ιₙ x ^ (2 * j) = ((-1) ^ j * euclideanNorm x ^ (2 * j)) • (1 : EuclideanCliffordAlgebra n) ∧
      ιₙ x ^ (2 * j) = ((-1) ^ j * Gamma (n / 2 + j) / (2 * √π ^ (n - 1) * Gamma (j + 1 / 2)) *
        ∫ η, (x ⬝ᵥ spherePoint η) ^ (2 * j) ∂sphereMeasure n) •
        (1 : EuclideanCliffordAlgebra n) :=
  ι_pow_two_mul_eq_integral hn x j

/-- **[DG26, (4.2)], p. 13**: `x^{2j+1} = (−1)ʲ x|x|^{2j} = (−1)ʲΓ(m/2+j+1)/((2j+1)π^{(m−1)/2}
Γ(j+1/2)) ∫⟨x, ω⟩^{2j+1} ω dS_ω`. -/
theorem equation_4_2 (hn : n ≠ 0) (x : EuclideanPoint n) (j : ℕ) :
    ιₙ x ^ (2 * j + 1) = ((-1) ^ j * euclideanNorm x ^ (2 * j)) • ιₙ x ∧
      𝔈 (ιₙ x ^ (2 * j + 1)) = ((-1) ^ j * Gamma (n / 2 + j + 1) /
        ((2 * j + 1) * √π ^ (n - 1) * Gamma (j + 1 / 2))) •
          ∫ η, (x ⬝ᵥ spherePoint η) ^ (2 * j + 1) • 𝔈 (ιₙ (spherePoint η)) ∂sphereMeasure n :=
  ι_pow_two_mul_add_one_eq_integral hn x j

/-- **[DG26, Theorem 4.3], p. 13**, corrected: `HGCK[A₀, A₁] = Γ(m/2)/(2π^{m/2}) ∫ [cosh(⟨x, ω⟩ω∂₀)
[A₀] + m sinh(⟨x, ω⟩ω∂₀)[𝒜₁]] dS_ω`, `𝒜₁′ = A₁`, cosh and sinh through their series, near the axis
(README errata). -/
theorem theorem_4_3 (hn : n ≠ 0)
    {A₀ A₁ 𝒜₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀)
    (h₁ : AnalyticAt ℝ A₁ t₀) (h𝒜 : deriv 𝒜₁ =ᶠ[𝓝 t₀] A₁) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      (sphereMeasure n).real univ • 𝔈 (harmonicGeneralizedCK n A₀ A₁ p) =
        ∫ η, (∑' j : ℕ, (((2 * j) ! : ℝ)⁻¹) •
            𝔈 (((p.2 ⬝ᵥ spherePoint η) • ιₙ (spherePoint η)) ^ (2 * j) *
              (𝔈).symm (iteratedDeriv (2 * j) A₀ p.1)) +
          (n : ℝ) • ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
            𝔈 (((p.2 ⬝ᵥ spherePoint η) • ιₙ (spherePoint η)) ^ (2 * j + 1) *
              (𝔈).symm (iteratedDeriv (2 * j + 1) 𝒜₁ p.1))) ∂sphereMeasure n :=
  smul_harmonicGeneralizedCK_eq_integral_cosh_sinh_primitive hn h₀ h₁ h𝒜

/-- **[DG26, Theorem 4.3], p. 13**, as printed (`m sinh(⟨x, ω⟩ω∂₀)[A₁]`): for `A₀ = 0`, `A₁ = 1` the
printed right side is `0`, while `HGCK[0, 1] = x`. -/
theorem theorem_4_3_printed (hn : n ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) :
    (sphereMeasure n).real univ • 𝔈 (harmonicGeneralizedCK n 0 (fun _ => 𝔈 1) p) ≠
      ∫ η, (∑' j : ℕ, (((2 * j) ! : ℝ)⁻¹) •
          𝔈 (((p.2 ⬝ᵥ spherePoint η) • ιₙ (spherePoint η)) ^ (2 * j) *
            (𝔈).symm (iteratedDeriv (2 * j) (0 : ℝ → EuclideanCliffordCoordinates n) p.1)) +
        (n : ℝ) • ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
          𝔈 (((p.2 ⬝ᵥ spherePoint η) • ιₙ (spherePoint η)) ^ (2 * j + 1) *
            (𝔈).symm (iteratedDeriv (2 * j + 1) (fun _ => 𝔈 1) p.1))) ∂sphereMeasure n :=
  smul_harmonicGeneralizedCK_ne_integral_printed hn hp

/-! ### §5: the Fueter–Sce theorem -/

/-- **[DG26, Lemma 5.1], p. 14**: for `h(x₀, r)` with `(∂₀² + ∂_r²)h = 0`,
`Δʲ h = ∏_{ℓ=1}^j (m − 2ℓ + 1) ((1/r)∂_r)ʲ h` and `Δʲ ωh = ∏ (m − 2ℓ + 1) ω (∂_r(1/r))ʲ h`. -/
theorem lemma_5_1 {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hVpos : ∀ q ∈ V, 0 < q.2) {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h V)
    (hharm : ∀ q ∈ V,
      axialTimeDeriv (axialTimeDeriv h) q + axialRadialDeriv (axialRadialDeriv h) q = 0)
    (j : ℕ) {p : ℝ × EuclideanPoint n} (hpV : (p.1, Real.sqrt (euclideanNormSq p.2)) ∈ V) :
    smoothCKLaplacian^[j] (fun p => h (p.1, Real.sqrt (euclideanNormSq p.2)) •
        (1 : EuclideanCliffordAlgebra n)) p =
      ((∏ ℓ ∈ Finset.Icc 1 j, ((n : ℝ) - 2 * ℓ + 1)) *
        sliceInvMulRadialDeriv^[j] h (p.1, Real.sqrt (euclideanNormSq p.2))) •
        (1 : EuclideanCliffordAlgebra n) ∧
    smoothCKLaplacian^[j] (fun p => h (p.1, Real.sqrt (euclideanNormSq p.2)) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) ((Real.sqrt (euclideanNormSq p.2))⁻¹ • p.2))
        p =
      ((∏ ℓ ∈ Finset.Icc 1 j, ((n : ℝ) - 2 * ℓ + 1)) *
        sliceRadialDerivInvMul^[j] h (p.1, Real.sqrt (euclideanNormSq p.2))) •
        CliffordAlgebra.ι (euclideanQuadraticForm n)
          ((Real.sqrt (euclideanNormSq p.2))⁻¹ • p.2) :=
  smoothCKLaplacian_iterate_radial_of_harmonic hV hVpos hh hharm j hpV

/-- **[DG26, Lemma 5.2], p. 14**: `αⱼ = ((1/r)∂_r)ʲα`, `βⱼ = (∂_r(1/r))ʲβ` satisfy
`∂₀αⱼ = ∂_rβⱼ + (2j/r)βⱼ`, `∂_rαⱼ = −∂₀βⱼ`; for `j = 0` Remark 5.3. -/
theorem lemma_5_2 (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) (j : ℕ) {q : ℝ × ℝ} (hq0 : 0 < q.2)
    (hq : (q.1, q.2 ^ 2) ∈ holDomain D) :
    axialTimeDeriv (sliceInvMulRadialDeriv^[j] (holRe f)) q =
        axialRadialDeriv (sliceRadialDerivInvMul^[j] (holIm f)) q +
          2 * j / q.2 * (sliceRadialDerivInvMul^[j] (holIm f)) q ∧
      axialRadialDeriv (sliceInvMulRadialDeriv^[j] (holRe f)) q =
        -axialTimeDeriv (sliceRadialDerivInvMul^[j] (holIm f)) q :=
  holRe_holIm_sliceCauchyRiemann_iterate hD hf hint j hq0 hq

/-- **[DG26, Lemma 5.4, (5.1)], p. 14**: `Δ^{(m−2ℓ−1)/2} f = 2^{(m−2ℓ−1)/2} ((m−1)/2)!/ℓ!
[((1/r)∂_r)^{(m−2ℓ−1)/2}α + ω(∂_r(1/r))^{(m−2ℓ−1)/2}β]`, off the axis. -/
theorem lemma_5_4_eq_5_1 (M ℓ : ℕ) (hℓ : ℓ ≤ M) (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {p : ℝ × EuclideanPoint (2 * M + 1)} (hp : p ∈ axialDomain (2 * M + 1) (holDomain D))
    (hp2 : p.2 ≠ 0) :
    smoothCKLaplacian^[M - ℓ] (smoothAxial (2 * M + 1) (holA f) (holB f)) p =
      (2 ^ (M - ℓ) * M ! / ℓ ! * sliceInvMulRadialDeriv^[M - ℓ] (holRe f)
          (p.1, Real.sqrt (euclideanNormSq p.2))) • (1 : EuclideanCliffordAlgebra (2 * M + 1)) +
        (2 ^ (M - ℓ) * M ! / ℓ ! * sliceRadialDerivInvMul^[M - ℓ] (holIm f)
          (p.1, Real.sqrt (euclideanNormSq p.2))) •
          CliffordAlgebra.ι (euclideanQuadraticForm (2 * M + 1))
            ((Real.sqrt (euclideanNormSq p.2))⁻¹ • p.2) :=
  smoothCKLaplacian_iterate_holomorphic_slice M ℓ hℓ hD hf hint hp hp2

/-- **[DG26, Lemma 5.4, (5.2)], p. 14**: `Δ^{(m−2ℓ−1)/2} 𝒟 f = −2^{(m−2ℓ+1)/2} ((m−1)/2)!/(ℓ−1)!
(1/r)(∂_r(1/r))^{(m−2ℓ−1)/2}β`, `1 ≤ ℓ`, off the axis. -/
theorem lemma_5_4_eq_5_2 (M ℓ : ℕ) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ M) (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {p : ℝ × EuclideanPoint (2 * M + 1)}
    (hp : p ∈ axialDomain (2 * M + 1) (holDomain D)) (hp2 : p.2 ≠ 0) :
    smoothCKLaplacian^[M - ℓ] (smoothCKDirac (smoothAxial (2 * M + 1) (holA f) (holB f))) p =
      (-(2 ^ (M - ℓ + 1) * M ! / (ℓ - 1)!) * ((Real.sqrt (euclideanNormSq p.2))⁻¹ *
        sliceRadialDerivInvMul^[M - ℓ] (holIm f) (p.1, Real.sqrt (euclideanNormSq p.2)))) •
        (1 : EuclideanCliffordAlgebra (2 * M + 1)) :=
  smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_slice M ℓ hℓ1 hℓ hD hf hint hp hp2

/-- **[DG26, Lemma 5.4, (5.2)], p. 14**, `ℓ = 0`: `Δ^{(m−1)/2} 𝒟 f = 0`. -/
theorem lemma_5_4_eq_5_2_zero (M : ℕ) (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    EqOn (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 1) (holA f) (holB f))))
      0 (axialDomain (2 * M + 1) (holDomain D)) :=
  smoothCKLaplacian_iterate_smoothCKDirac_holomorphic_eq_zero M hD hf hint

/-- **[DG26, Theorem 5.6, (5.5)], p. 15**: for `m = 2M + 3` and `f` intrinsic holomorphic,
`Δ^{(m−3)/2} 𝒟[f(x₀ + x)] = γ_m HGCK[f^{(m−2)}, 0]` near every real point. -/
theorem theorem_5_6 (M : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn
      (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f))))
      (harmonicGeneralizedCK (2 * M + 3) (fun t => (fueterSceConst (M + 1) *
          (iteratedDeriv (2 * M + 1) f t).re) • euclideanCliffordCoordinateEquiv _ 1) 0)
      (axialDomain (2 * M + 3) (Metric.ball (t₀, 0) ε)) :=
  eqOn_smoothCKLaplacian_iterate_smoothCKDirac_harmonicGeneralizedCK M hD hf hint ht₀

/-- **[DG26, (5.6), p. 15, and (5.14), p. 17]**, the lower squares, corrected:
`𝒟̄ HGCK[A₀, A₁] = GCK[∂₀A₀] + m GCK[A₁]` near the axis. -/
theorem theorem_5_6_diagram (hn : n ≠ 0)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (h₀ : AnalyticAt ℝ A₀ t₀)
    (h₁ : AnalyticAt ℝ A₁ t₀) :
    ∃ ε > 0, EqOn (smoothCKConjugateDirac (harmonicGeneralizedCK n A₀ A₁))
      (fun p => generalizedCKAnalytic (deriv A₀) p + (n : ℝ) • generalizedCKAnalytic A₁ p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  smoothCKConjugateDirac_harmonicGeneralizedCK hn h₀ h₁

/-- **[DG26, (5.6), p. 15]**, as printed: `𝒟̄ ∘ HGCK = GCK ∘ ∂₀P₁` fails on `(0, 1)`. -/
theorem theorem_5_6_diagram_printed (hn : n ≠ 0) (t : ℝ) :
    smoothCKConjugateDirac (harmonicGeneralizedCK n 0 fun _ => 𝔈 1) (t, 0) ≠
      generalizedCKAnalytic (deriv (0 : ℝ → EuclideanCliffordCoordinates n)) (t, 0) :=
  smoothCKConjugateDirac_harmonicGeneralizedCK_ne_printed hn t

/-- **[DG26, Corollary 5.7], p. 16**: `𝒟[f(x₀ + x)] = −2 HGCK[f′, 0]`, `m = 3`, near every real point. -/
theorem corollary_5_7 {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ}
    (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn (smoothCKDirac (smoothAxial 3 (holA f) (holB f)))
      (fun p => (-2 : ℝ) • harmonicGeneralizedCK 3
        (fun t => (deriv f t).re • euclideanCliffordCoordinateEquiv 3 1) 0 p)
      (axialDomain 3 (Metric.ball (t₀, 0) ε)) :=
  eqOn_smoothCKDirac_harmonicGeneralizedCK hD hf hint ht₀

/-- **[DG26, Corollary 5.7, (5.9)], p. 16**, as printed (`(√π/2)(|x|∂₀/2)^{−1/2}J_{1/2}(|x|∂₀)∂₀f
= HGCK[f′, 0]`): fails for `f(z) = z²` at `(1, 0)`. -/
theorem corollary_5_7_printed :
    smoothCKDirac (smoothAxial 3 (holA fun z => z ^ 2) (holB fun z => z ^ 2)) (1, 0) ≠
      harmonicGeneralizedCK 3
        (fun t => (deriv (fun z : ℂ => z ^ 2) t).re • euclideanCliffordCoordinateEquiv 3 1) 0
        (1, 0) :=
  smoothCKDirac_sq_ne_printed

/-- **[DG26, Proposition 5.8], p. 17**: `[Δ^{(m−1)/2} S[f₀]]₀` is axially harmonic, `m = 2M + 1`. -/
theorem proposition_5_8_scalar (M : ℕ)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKHarmonicOnNhd (fun p => gradeProj (2 * M + 1) 0
        (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
        (axialDomain (2 * M + 1) (holDomain D)) ∧
      ∃ A : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ A (holDomain D) ∧
        EqOn (fun p => gradeProj (2 * M + 1) 0
          (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
          (smoothAxial (2 * M + 1) A fun _ => 0) (axialDomain (2 * M + 1) (holDomain D)) :=
  axiallyHarmonic_gradeProj_zero_smoothCKLaplacian_iterate_holomorphic M hD hf hint

/-- **[DG26, Proposition 5.8], p. 17**: `[Δ^{(m−1)/2} S[f₀]]₁` is axially harmonic, `m = 2M + 1`. -/
theorem proposition_5_8_vector (M : ℕ)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKHarmonicOnNhd (fun p => gradeProj (2 * M + 1) 1
        (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
        (axialDomain (2 * M + 1) (holDomain D)) ∧
      ∃ B : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ B (holDomain D) ∧
        EqOn (fun p => gradeProj (2 * M + 1) 1
          (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
          (smoothAxial (2 * M + 1) (fun _ => 0) B) (axialDomain (2 * M + 1) (holDomain D)) :=
  axiallyHarmonic_gradeProj_one_smoothCKLaplacian_iterate_holomorphic M hD hf hint

/-- **[DG26, Proposition 5.9, (5.12)], p. 17**: `[Δ^{(m−1)/2} f]₁ = (γ_m/m) HGCK[0, f^{(m)}]`. -/
theorem proposition_5_9_eq_5_12 (M : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn
      (fun p => gradeProj (2 * M + 1) 1
        (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
      (harmonicGeneralizedCK (2 * M + 1) 0 (fun t => (fueterSceConst M / (2 * M + 1) *
          (iteratedDeriv (2 * M + 1) f t).re) • euclideanCliffordCoordinateEquiv _ 1))
      (axialDomain (2 * M + 1) (Metric.ball (t₀, 0) ε)) :=
  eqOn_gradeProj_one_smoothCKLaplacian_iterate_harmonicGeneralizedCK M hD hf hint ht₀

/-- **[DG26, Proposition 5.9, (5.13)], p. 17**: `[Δ^{(m−1)/2} f]₀ = γ_m HGCK[f^{(m−1)}, 0]`. -/
theorem proposition_5_9_eq_5_13 (M : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn
      (fun p => gradeProj (2 * M + 1) 0
        (smoothCKLaplacian^[M] (smoothAxial (2 * M + 1) (holA f) (holB f)) p))
      (harmonicGeneralizedCK (2 * M + 1) (fun t => (fueterSceConst M *
          (iteratedDeriv (2 * M) f t).re) • euclideanCliffordCoordinateEquiv _ 1) 0)
      (axialDomain (2 * M + 1) (Metric.ball (t₀, 0) ε)) :=
  eqOn_gradeProj_zero_smoothCKLaplacian_iterate_harmonicGeneralizedCK M hD hf hint ht₀

/-- **[DG26, Proposition 5.10], p. 18**: `Δ^{(m−3)/2} 𝒟 f = γ_m Γ(m/2)/(2π^{m/2})
∫ cosh(⟨x, ω⟩ω∂₀) f^{(m−2)}(x₀) dS_ω`, `m = 2M + 3`, near every real point. -/
theorem proposition_5_10 (M : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, ∀ p ∈ axialDomain (2 * M + 3) (Metric.ball (t₀, 0) ε),
      (sphereMeasure (2 * M + 3)).real univ • euclideanCliffordCoordinateEquiv _
          (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA f) (holB f))) p) =
        ∫ η, ∑' j : ℕ, (((2 * j).factorial : ℝ)⁻¹) • euclideanCliffordCoordinateEquiv _
          (((p.2 ⬝ᵥ spherePoint η) •
            CliffordAlgebra.ι (euclideanQuadraticForm _) (spherePoint η)) ^ (2 * j) *
          (euclideanCliffordCoordinateEquiv _).symm (iteratedDeriv (2 * j) (fun t : ℝ =>
            (fueterSceConst (M + 1) * (iteratedDeriv (2 * M + 1) f t).re) •
              euclideanCliffordCoordinateEquiv (2 * M + 3) 1) p.1)) ∂sphereMeasure _ :=
  smul_smoothCKLaplacian_iterate_smoothCKDirac_eq_integral_cosh M hD hf hint ht₀

/-! ### §6: harmonic polynomials -/

/-- **[DG26, Lemma 6.2, (6.4)], p. 19**: `(m − 1) T_k^k(m) = (k + m − 1) 𝒯_k^k(m)`. -/
theorem lemma_6_2_eq_6_4 (hn : n ≠ 0) (k : ℕ) :
    ((n : ℝ) - 1) * harmonicPochhammerCoeff n k k =
      ((k : ℝ) + n - 1) * appellPochhammerCoeff n k k :=
  sub_one_mul_harmonicPochhammerCoeff_self hn k

/-- **[DG26, Lemma 6.2, (6.5)], p. 19**: `(m − 1) T_s^k(m) = (k + m − 1) 𝒯_s^k(m) − k 𝒯_s^{k−1}(m)`. -/
theorem lemma_6_2_eq_6_5 (hn : n ≠ 0) {k s : ℕ} (hs : s < k) :
    ((n : ℝ) - 1) * harmonicPochhammerCoeff n k s =
      ((k : ℝ) + n - 1) * appellPochhammerCoeff n k s -
        k * appellPochhammerCoeff n (k - 1) s :=
  sub_one_mul_harmonicPochhammerCoeff hn hs

/-- **[DG26, (6.6)], p. 19**: `(a)_ℓ = (ℓ + a − 1)(a)_{ℓ−1}`. -/
theorem equation_6_6_first (a : ℝ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (ascPochhammer ℝ ℓ).eval a = ((ℓ : ℝ) + a - 1) * (ascPochhammer ℝ (ℓ - 1)).eval a :=
  ascPochhammer_eval_eq_mul_pred a hℓ

/-- **[DG26, (6.6)], p. 19**: `(a − 1)/(a − 1)_ℓ = (a + ℓ − 1)/(a)_ℓ`, multiplied out. -/
theorem equation_6_6_second (a : ℝ) (ℓ : ℕ) :
    (a - 1) * (ascPochhammer ℝ ℓ).eval a = (a + ℓ - 1) * (ascPochhammer ℝ ℓ).eval (a - 1) :=
  sub_one_mul_ascPochhammer_eval a ℓ

/-- **[DG26, (6.6)], p. 19**: `(a)_ℓ − ℓ(a)_{ℓ−1} = (a − 1)_ℓ`. -/
theorem equation_6_6_third (a : ℝ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (ascPochhammer ℝ ℓ).eval a - ℓ * (ascPochhammer ℝ (ℓ - 1)).eval a =
      (ascPochhammer ℝ ℓ).eval (a - 1) :=
  ascPochhammer_eval_sub_mul_pred a hℓ

/-- **[DG26, Proposition 6.3, (6.7)], p. 19**: `(m − 1)P_k^m = (k + m − 1)Q_k^m − k x Q_{k−1}^m`. -/
theorem proposition_6_3 (hn : n ≠ 0) (k : ℕ) :
    ((n : ℝ) - 1) • harmonicAppellPolynomial n k =
      ((k : ℝ) + n - 1) • ckAppellPolynomial n k -
        (k : ℝ) • (ckPosition n * ckAppellPolynomial n (k - 1)) :=
  sub_one_smul_harmonicAppellPolynomial hn k

/-- **[DG26, Theorem 6.4], p. 20**: `P_k^m` is harmonic. -/
theorem theorem_6_4 (hn : n ≠ 0) (k : ℕ) :
    ckLaplacian (harmonicAppellPolynomial n k) = 0 :=
  ckLaplacian_harmonicAppellPolynomial hn k

/-- **[DG26, Theorem 6.4 and Proposition 6.10], pp. 20, 23**: `P_k^m` is of axial type and
real-valued, `P_k^m(x) = a(x₀, |x|²)`. -/
theorem theorem_6_4_axial (k : ℕ) :
    ckRealize n (harmonicAppellPolynomial n k) =
      smoothAxial n (harmonicAppellAxial n k) fun _ => 0 :=
  ckRealize_harmonicAppellPolynomial k

/-- **[DG26, Theorem 6.5], p. 20**: `|1 − x|^{−(m−1)} = ∑_k (m−1)_k/k! P_k^m(x)`, `|x| < 1`. -/
theorem theorem_6_5 (hn : n ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ^ 2 + euclideanNormSq p.2 < 1) :
    HasSum (fun k => ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) / k.factorial) •
        euclideanCliffordCoordinateEquiv n (ckRealize n (harmonicAppellPolynomial n k) p))
      (√((1 - p.1) ^ 2 + euclideanNormSq p.2) ^ (-((n : ℝ) - 1)) •
        euclideanCliffordCoordinateEquiv n 1) :=
  hasSum_harmonicAppellPolynomial hn hp

/-- **[DG26, Proposition 6.6], p. 21**, corrected: `P_k^m(x) = k!/(m−1)_k |x|ᵏ C_k^{(m−1)/2}(x₀/|x|)`,
`|x|` the paravector norm (README errata). -/
theorem proposition_6_6 (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckRealize n (harmonicAppellPolynomial n k) p =
      (k.factorial / (ascPochhammer ℝ k).eval ((n : ℝ) - 1) *
        √(p.1 ^ 2 + euclideanNormSq p.2) ^ k *
          (gegenbauerPolynomial (((n : ℝ) - 1) / 2) k).eval
            (p.1 / √(p.1 ^ 2 + euclideanNormSq p.2))) • (1 : EuclideanCliffordAlgebra n) :=
  ckRealize_harmonicAppellPolynomial_eq_gegenbauer k p

/-- **[DG26, Proposition 6.6], p. 21**, as printed with the argument `x/|x|`: fails for `k = 1`. -/
theorem proposition_6_6_printed (hn : 2 ≤ n)
    {p : ℝ × EuclideanPoint n} (h0 : p.1 = 0) (hx : p.2 ≠ 0) :
    ckRealize n (harmonicAppellPolynomial n 1) p ≠
      ((Nat.factorial 1 / (ascPochhammer ℝ 1).eval ((n : ℝ) - 1)) *
          √(p.1 ^ 2 + euclideanNormSq p.2)) •
        Polynomial.aeval ((√(p.1 ^ 2 + euclideanNormSq p.2))⁻¹ •
            (p.1 • (1 : EuclideanCliffordAlgebra n) +
              CliffordAlgebra.ι (euclideanQuadraticForm n) p.2))
          (gegenbauerPolynomial (((n : ℝ) - 1) / 2) 1) :=
  ckRealize_harmonicAppellPolynomial_one_ne_printed hn h0 hx

/-- **[DG26, Lemma 6.7 1)], p. 21**: `T_s^k(m) = T_{k−s}^k(m)`. -/
theorem lemma_6_7_symm {k s : ℕ} (hs : s ≤ k) :
    harmonicPochhammerCoeff n k s = harmonicPochhammerCoeff n k (k - s) :=
  harmonicPochhammerCoeff_symm hs

/-- **[DG26, Lemma 6.7 2)], p. 21**: `∑_s T_s^k(m) = 1`, `m ≥ 2`. -/
theorem lemma_6_7_sum (hn : 2 ≤ n) (k : ℕ) :
    ∑ s ∈ range (k + 1), harmonicPochhammerCoeff n k s = 1 :=
  sum_harmonicPochhammerCoeff hn k

/-- **[DG26, Lemma 6.7, (6.11)], p. 21**: `T_s^k(m) = C(k, s) Γ(m−1)/Γ(m−1+k)
Γ((m−1)/2+k−s)Γ((m−1)/2+s)/Γ((m−1)/2)²`. -/
theorem lemma_6_7_eq_6_11 (hn : 2 ≤ n) {k s : ℕ} (hs : s ≤ k) :
    harmonicPochhammerCoeff n k s = (k.choose s : ℝ) *
      (Real.Gamma ((n : ℝ) - 1) / Real.Gamma ((n : ℝ) - 1 + k)) *
      (Real.Gamma (((n : ℝ) - 1) / 2 + k - s) * Real.Gamma (((n : ℝ) - 1) / 2 + s) /
        Real.Gamma (((n : ℝ) - 1) / 2) ^ 2) :=
  harmonicPochhammerCoeff_eq_Gamma hn hs

/-- **[DG26, proof of Lemma 6.7], p. 21**: `∑_s C(k, s) Γ(ℓ+1+k−s)Γ(ℓ+1+s) =
Γ(2ℓ+k+2)/((ℓ+1) C(2ℓ+1, ℓ+1))`. -/
theorem lemma_6_7_gamma (ℓ k : ℕ) :
    ∑ s ∈ range (k + 1), (k.choose s : ℝ) *
        (Real.Gamma ((ℓ : ℝ) + 1 + k - s) * Real.Gamma ((ℓ : ℝ) + 1 + s)) =
      Real.Gamma (2 * (ℓ : ℝ) + k + 2) / (((ℓ : ℝ) + 1) * ((2 * ℓ + 1).choose (ℓ + 1) : ℝ)) :=
  sum_choose_mul_Gamma_mul_Gamma ℓ k

/-- **[DG26, Theorem 6.8, (6.12)], p. 22**: `Δ^{(m−3)/2} 𝒟 xᵏ = γ_m k!/(k−m+2)! HGCK[x₀^{k−m+2}, 0]`,
`m = 2M + 3`, `k ≥ m − 2`, near every axis point. -/
theorem theorem_6_8_eq_6_12 (M : ℕ) {k : ℕ} (hk : 2 * M + 1 ≤ k)
    (t₀ : ℝ) :
    ∃ ε > 0, EqOn
      (smoothCKLaplacian^[M] (smoothCKDirac (smoothAxial (2 * M + 3) (holA fun z => z ^ k)
        (holB fun z => z ^ k))))
      (fun p => (fueterSceConst (M + 1) * (k.factorial / (k - (2 * M + 1)).factorial : ℝ)) •
        harmonicGeneralizedCK (2 * M + 3)
          (fun t => t ^ (k - (2 * M + 1)) • euclideanCliffordCoordinateEquiv _ 1) 0 p)
      (axialDomain (2 * M + 3) (Metric.ball (t₀, 0) ε)) :=
  eqOn_smoothCKLaplacian_iterate_smoothCKDirac_pow M hk t₀

/-- **[DG26, Theorem 6.8, (6.13), and Proposition 6.13, (6.19)], pp. 22, 25**: `H_k^0 = HGCK[x₀ᵏ, 0] =
P_k^m` near every axis point, `m ≥ 2`. -/
theorem theorem_6_8_eq_6_13 (hn : 2 ≤ n) (k : ℕ) (t₀ : ℝ) :
    ∃ ε > 0, EqOn (harmonicAppellScalar n k) (ckRealize n (harmonicAppellPolynomial n k))
      (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  exists_eqOn_harmonicAppellScalar hn k t₀

/-- **[DG26, Proposition 6.9], p. 23**: `HGCK[x₀ᵏ, 0] = Γ(m/2)/(2π^{m/2}) ∫ cosh(⟨x, ω⟩ω∂₀)x₀ᵏ dS_ω`. -/
theorem proposition_6_9 (hn : n ≠ 0) (k : ℕ) (t₀ : ℝ) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      (sphereMeasure n).real univ •
          𝔈 (harmonicGeneralizedCK n (fun t : ℝ => t ^ k • 𝔈 1) 0 p) =
        ∫ η, ∑' j : ℕ, (((2 * j) ! : ℝ)⁻¹) •
          𝔈 (((p.2 ⬝ᵥ spherePoint η) • ιₙ (spherePoint η)) ^ (2 * j) *
            (𝔈).symm (iteratedDeriv (2 * j) (fun t : ℝ => t ^ k • 𝔈 1) p.1)) ∂sphereMeasure n :=
  smul_harmonicGeneralizedCK_pow_zero_eq_integral_cosh hn k t₀

/-- **[DG26, Remark 6.11], p. 24**: for `m = 3`, `P_k^3 = 1/(k+1) ∑_s x^{k−s} x̄ˢ`. -/
theorem remark_6_11 (k : ℕ) :
    harmonicAppellPolynomial 3 k =
      (1 / ((k : ℝ) + 1)) • ∑ s ∈ range (k + 1), ckPosition 3 ^ (k - s) * ckConjPosition 3 ^ s :=
  harmonicAppellPolynomial_three k

/-- **[DG26, Theorem 6.12], p. 24**: `H_k^0 = HGCK[x₀ᵏ, 0] = [Q_k^m]₀`. -/
theorem theorem_6_12_scalar (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    harmonicAppellScalar n k p = gradeProj n 0 (ckRealize n (ckAppellPolynomial n k) p) :=
  harmonicAppellScalar_eq_gradeProj hn k p

/-- **[DG26, Theorem 6.12], p. 24**: `H_k^1 = HGCK[0, x₀ᵏ] = m/(k+1) [Q_{k+1}^m]₁`. -/
theorem theorem_6_12_vector (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    harmonicAppellVector n k p =
      ((n : ℝ) / (k + 1)) • gradeProj n 1 (ckRealize n (ckAppellPolynomial n (k + 1)) p) :=
  harmonicAppellVector_eq_gradeProj hn k p

/-- **[DG26, Theorem 6.12], p. 24**: the axially harmonic functions are generated by the `H_k^0`,
`H_k^1`: near the origin `F = ∑ⱼ H_j^0 aⱼ + ∑_ℓ H_ℓ^1 b_ℓ`. -/
theorem theorem_6_12_basis (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hF : SmoothCKHarmonicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ U) :
    ∃ ε > 0, ∃ c d : ℕ → EuclideanCliffordAlgebra n,
      ∀ p ∈ axialDomain n (Metric.ball (0, 0) ε),
        Summable (fun k => 𝔈 (harmonicAppellScalar n k p * c k)) ∧
        Summable (fun k => 𝔈 (harmonicAppellVector n k p * d k)) ∧
        𝔈 (∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) =
          ∑' k, 𝔈 (harmonicAppellScalar n k p * c k) +
            ∑' k, 𝔈 (harmonicAppellVector n k p * d k) :=
  exists_eq_tsum_harmonicAppell_of_axial hn hU ha hb hF h0

/-- **[DG26, Theorem 6.12], p. 24**: `HGCK[∑ x₀ʲ aⱼ, ∑ x₀^ℓ b_ℓ] = ∑ⱼ H_j^0 aⱼ + ∑_ℓ H_ℓ^1 b_ℓ`. -/
theorem theorem_6_12_series (hn : n ≠ 0) {R : ℝ}
    {a b : ℕ → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (a k)‖ * r ^ k)
    (hb : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (b k)‖ * r ^ k)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} (hA₀ : ∀ s, |s| < R → A₀ s = ∑' k, s ^ k • 𝔈 (a k))
    (hA₁ : ∀ s, |s| < R → A₁ s = ∑' k, s ^ k • 𝔈 (b k)) {p : ℝ × EuclideanPoint n}
    (hp : |p.1| + euclideanNorm p.2 < R) :
    Summable (fun k => 𝔈 (harmonicAppellScalar n k p * a k)) ∧
      Summable (fun k => 𝔈 (harmonicAppellVector n k p * b k)) ∧
      𝔈 (harmonicGeneralizedCK n A₀ A₁ p) =
        ∑' k, 𝔈 (harmonicAppellScalar n k p * a k) +
          ∑' k, 𝔈 (harmonicAppellVector n k p * b k) :=
  harmonicGeneralizedCK_eq_tsum_harmonicAppell hn ha hb hA₀ hA₁ hp

/-- **[DG26, (6.22)], p. 26**: `Q_k^m = H_k^0 + (k/m) H_{k−1}^1`. -/
theorem theorem_6_15_eq_6_22 (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckAppellPolynomial n k) p =
      harmonicAppellScalar n k p + ((k : ℝ) / n) • harmonicAppellVector n (k - 1) p :=
  ckRealize_ckAppellPolynomial_eq_add hn k p

/-- **[DG26, Proposition 6.13, (6.21)], p. 25**: `𝒯_s^{k+1} − T_s^{k+1} = T_s^{k+1}(k+1−2s)/(m+k)`. -/
theorem proposition_6_13_coefficients (hn : 2 ≤ n) {k s : ℕ}
    (hs : s ≤ k + 1) :
    appellPochhammerCoeff n (k + 1) s - harmonicPochhammerCoeff n (k + 1) s =
      harmonicPochhammerCoeff n (k + 1) s * (((k : ℝ) + 1 - 2 * s) / ((n : ℝ) + k)) :=
  appellPochhammerCoeff_sub_harmonicPochhammerCoeff hn hs

/-- **[DG26, Proposition 6.14], p. 25**, corrected: `H_k^1 = Γ(m/2+1)/π^{m/2}
∫ sinh(⟨x, ω⟩ω∂₀)[x₀^{k+1}/(k+1)] dS_ω` (README errata). -/
theorem proposition_6_14 (hn : n ≠ 0) (k : ℕ) (t₀ : ℝ) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      𝔈 (harmonicGeneralizedCK n 0 (fun t : ℝ => t ^ k • 𝔈 1) p) =
        (Real.Gamma (n / 2 + 1) / Real.sqrt Real.pi ^ n) •
          ∫ η, ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
            𝔈 (((p.2 ⬝ᵥ spherePoint η) • ιₙ (spherePoint η)) ^ (2 * j + 1) *
              (𝔈).symm (iteratedDeriv (2 * j + 1)
                (fun t : ℝ => (t ^ (k + 1) / ((k : ℝ) + 1)) • 𝔈 1) p.1)) ∂sphereMeasure n :=
  harmonicGeneralizedCK_zero_pow_eq_integral_sinh hn k t₀

/-- **[DG26, Proposition 6.14], p. 25**, as printed (`Γ(m+1)/π^{m/2} ∫ sinh(⟨x, ω⟩ω∂₀)x₀ᵏ`): fails
for `k = 0`. -/
theorem proposition_6_14_printed {p : ℝ × EuclideanPoint n}
    (hp : p.2 ≠ 0) :
    𝔈 (harmonicGeneralizedCK n 0 (fun t => t ^ 0 • 𝔈 1) p) ≠
      (Real.Gamma (n + 1) / Real.sqrt Real.pi ^ n) •
        ∫ η, ∑' j : ℕ, (((2 * j + 1) ! : ℝ)⁻¹) •
          𝔈 (((p.2 ⬝ᵥ spherePoint η) • ιₙ (spherePoint η)) ^ (2 * j + 1) *
            (𝔈).symm (iteratedDeriv (2 * j + 1) (fun t => t ^ 0 • 𝔈 1) p.1)) ∂sphereMeasure n :=
  harmonicGeneralizedCK_zero_pow_zero_ne_integral_printed hp

/-- **[DG26, Proposition 6.13], p. 25**, corrected: `H_k^1 = m/((k+1)(m+k)) ∑_{s≤k+1} C(k+1, s)
((m−1)/2)_s((m−1)/2)_{k+1−s}/(m−1)_{k+1} (k+1−2s) x^{k+1−s} x̄ˢ` (the paper prints `x^{k−s}`,
README errata), near every axis point, `m ≥ 2`. -/
theorem proposition_6_13 (hn : 2 ≤ n) (k : ℕ) (t₀ : ℝ) :
    ∃ ε > 0, EqOn (harmonicAppellVector n k)
      (ckRealize n (∑ s ∈ Finset.range (k + 2),
        ((n : ℝ) / ((k + 1) * (n + k)) * (((k + 1).choose s : ℝ) *
          ((ascPochhammer ℝ s).eval (((n : ℝ) - 1) / 2) *
            (ascPochhammer ℝ (k + 1 - s)).eval (((n : ℝ) - 1) / 2)) /
          (ascPochhammer ℝ (k + 1)).eval ((n : ℝ) - 1)) * ((k : ℝ) + 1 - 2 * s)) •
          (ckPosition n ^ (k + 1 - s) * ckConjPosition n ^ s)))
      (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  exists_eqOn_harmonicAppellVector hn k t₀

/-- **[DG26, Theorem 6.15], p. 26**, corrected: `∂₀H_{k+1}^0 = ((k+1)/m)⟨∂_x, H_k^1⟩`, `⟨∂_x, F⟩ =
−[∂_x F]₀` (README errata). -/
theorem theorem_6_15_first (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (harmonicAppellScalar n (k + 1)) p =
      (((k : ℝ) + 1) / n) • -gradeProj n 0 (smoothCKSpatialDirac (harmonicAppellVector n k) p) :=
  smoothCKTimeDerivative_harmonicAppellScalar_eq_inner hn k p

/-- **[DG26, Theorem 6.15], p. 26**, as printed (`∂₀H_k^0 = −⟨∂_x, H_{k−1}^1⟩`): fails for `k = 1`. -/
theorem theorem_6_15_first_printed (hn : n ≠ 0)
    (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (harmonicAppellScalar n 1) p ≠
      gradeProj n 0 (smoothCKSpatialDirac (harmonicAppellVector n 0) p) :=
  smoothCKTimeDerivative_harmonicAppellScalar_one_ne_printed hn p

/-- **[DG26, Theorem 6.15], p. 26**, corrected: `∂_x H_{k+1}^0 = −((k+1)/m) ∂₀H_k^1` (README errata). -/
theorem theorem_6_15_second (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    smoothCKSpatialDirac (harmonicAppellScalar n (k + 1)) p =
      -((((k : ℝ) + 1) / n) • smoothCKTimeDerivative (harmonicAppellVector n k) p) :=
  smoothCKSpatialDirac_harmonicAppellScalar_eq hn k p

/-- **[DG26, Theorem 6.15], p. 26**, as printed (`∂_x H_k^0 = (k/m) ∂₀H_{k−1}^1`): fails for `k = 2`. -/
theorem theorem_6_15_second_printed (hn : n ≠ 0)
    (p : ℝ × EuclideanPoint n) (hx : p.2 ≠ 0) :
    smoothCKSpatialDirac (harmonicAppellScalar n 2) p ≠
      ((2 : ℝ) / n) • smoothCKTimeDerivative (harmonicAppellVector n 1) p :=
  smoothCKSpatialDirac_harmonicAppellScalar_two_ne_printed hn p hx

/-- **[DG26, Theorem 6.15], p. 26**: `∂_x ∧ H_k^1 = 0`. -/
theorem theorem_6_15_third (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    gradeProj n 2 (smoothCKSpatialDirac (harmonicAppellVector n k) p) = 0 :=
  gradeProj_two_smoothCKSpatialDirac_harmonicAppellVector hn k p

/-- **[DG26, (6.25)], p. 26**, corrected: `⟨∂_x, H_k^1⟩ = m H_k^0` (the paper has `k`). -/
theorem theorem_6_15_eq_6_25 (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    -gradeProj n 0 (smoothCKSpatialDirac (harmonicAppellVector n k) p) =
      (n : ℝ) • harmonicAppellScalar n k p :=
  neg_gradeProj_zero_smoothCKSpatialDirac_harmonicAppellVector hn k p

/-- **[DG26, (6.28)], p. 26**, corrected: `∂₀H_{k+1}^0 = (k+1) H_k^0` (the paper has `−`). -/
theorem theorem_6_15_eq_6_28 (hn : n ≠ 0) (k : ℕ) :
    smoothCKTimeDerivative (harmonicAppellScalar n (k + 1)) =
      ((k : ℝ) + 1) • harmonicAppellScalar n k :=
  smoothCKTimeDerivative_harmonicAppellScalar hn k

end CliffordAnalysis.DG26

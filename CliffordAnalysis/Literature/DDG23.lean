/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SliceFueterSce
public import CliffordAnalysis.GeneralizedPower.SliceFueterSceGeneralizedCK
public import CliffordAnalysis.GeneralizedPower.FueterSceGlobal
public import CliffordAnalysis.GeneralizedPower.FueterSceQianHolomorphic
public import CliffordAnalysis.GeneralizedPower.GeneralizedCKKelvin
public import CliffordAnalysis.GeneralizedPower.GeneralizedCKMonomialPlaneWave
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal
public import CliffordAnalysis.GeneralizedPower.SegalBargmannFueterSce
public import CliffordAnalysis.CKSmooth.AxialUniquenessClifford
public import CliffordAnalysis.CKSmooth.GeneralizedCKAxial
public import CliffordAnalysis.CKSmooth.GeneralizedCKBessel
public import CliffordAnalysis.CKSmooth.FueterSceSlice
public import CliffordAnalysis.Axial.AppellPochhammer
public import CliffordAnalysis.Axial.AppellPlaneWave
public import CliffordAnalysis.Analysis.Gaussian.SegalBargmannLp
public import CliffordAnalysis.FunctionTheory.FueterQuaternion

/-!
# [DDG23]: On the connection between the Fueter–Sce–Qian theorem and the generalized CK-extension

A. De Martino, K. Diki and A. Guzmán Adán, "On the connection between the Fueter–Sce–Qian theorem
and the generalized CK-extension," *Results in Mathematics* 78 (2023), 55, read in the arXiv
version, arXiv:2203.03490v1; the pages cited are the preprint's.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The paper's setting is `R_m`-valued functions of the paravector
`x = x₀ + x`, `x = ∑ⱼ eⱼxⱼ`, on `R^{m+1}`, the Cauchy–Riemann operator `D_x = ∂_{x₀} + ∂_x`, and
`m` the dimension of `x`.  The library's is the same with `m = n`: functions
`ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n`, monogenic on an open set
(`SmoothCKMonogenicOnNhd`), `Δ` the Laplacian of `ℝ^{n+1}` (`smoothCKLaplacian`); for odd `m`,
where `τ_m = Δ^{(m−1)/2}`, the paper's `m` is `2m + 1` here.  An intrinsic holomorphic `f` on
`Ω₂ ⊆ ℂ` (Definition 2.5) is `f` holomorphic on an open `D` with `f(z̄) = f(z)‾`, and its slice
function `f(x₀ + x) = α(x₀, |x|) + ωβ(x₀, |x|)` is `smoothAxial (2m + 1) (holA f) (holB f)` on
`{x₀ + x : x₀ ± i|x| ∈ D}` (`axialDomain _ (holDomain D)`), or `sliceExtension f`; a slice
monogenic function (Definition 2.1) on the axially symmetric slice domain
`Ω = Ω₂ × S^{m−1}` (Definition 2.2) is `IsSliceMonogenicOn f (axialSliceDomain D)`, `f(u + vω)`
being `f (slicePoint ω z)`, `z = u + iv`.  An axial function `A(x₀, |x|) + ωB(x₀, |x|)`
(Definition 2.8) is written `a(x₀, |x|²) + x b(x₀, |x|²)` (`smoothAxial`), or
`∑_S (a_S + x b_S) e_S` with Clifford coefficients.  `GCK[f₀]` is `generalizedCKAnalytic f₀`,
the series `∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j)` of Remark 2.9 in the coordinates
`𝔈 = euclideanCliffordCoordinateEquiv n`; `Q_k^m` of (4.8) is `ckAppellPolynomial n k`;
`P^{(ℓ)}` of Definition 4.3 is `monogenicMonomial n ℓ`,
`λ_m` is `qianLambda`, `E` times `σ_{m+1}` is `ckCauchyKernel`, and `I` is `ckInversion`; the dual
Radon transform `σ_m Ř` is `sliceRadon`, `σ_m` the area `(sphereMeasure m).real univ` of `S^{m−1}`;
`U`, `e^{Δ₀/2}`, `U_s = S ∘ e^{Δ₀/2} = S_C ∘ U` and `U_a = GCK ∘ e^{Δ₀/2}` of §6 are
`segalBargmann`, `heatSemigroup`, `sliceExtension ∘ segalBargmann` and
`σ_m⁻¹ sliceRadon ∘ sliceExtension ∘ segalBargmann`.  Fueter's (1.1) is stated in the paper's
quaternion setting, that of `Literature/Bra76a.lean`: `f : ℝ⁴ → ℍ`, `q = q₀ + q` (`quaternionPoint`,
`q = Im q`) and `D_q = ∂_{q₀} + i∂_{q₁} + j∂_{q₂} + k∂_{q₃}` (`quaternionDirac`).

Where the formal statement departs from the paper:

* for odd `m` the paper's `γ_m = (−1)^{(m−1)/2} (m − 1)!!/(m − 2)!!` of Theorem 4.2 is
  `fueterSceConst m` (written out in Theorem 4.2, Remark 4.8 and Corollary 4.9); for every `m` the
  Fueter–Sce–Qian map on powers is the right-hand side of Theorem 4.4 (`fueterSceQianPow`) without
  its factor `(−1)^{(1−m)/2}`, common to both sides and not real for even `m`, so the constant of
  Theorems 4.7, 5.3 and 6.7 is `λ_m/(m − 1)!`, the paper's `γ_m` without that factor; `τ_m[f]` is
  the series `∑_ℓ a_ℓ τ_m[(x − c)^ℓ]` over a Taylor expansion of `f` about a real `c`, the paper's
  translation argument (proof of Theorem 4.7, p. 13);
* the identities of §§4–6 hold near every point of the axis (on `axialDomain _ (ball (t₀, 0) ε)` or
  `|x₀ − t₀| + |x| < ε`), and near axis points `t₀ ≠ 0` where `x₀^ℓ` or Theorem 4.4 enter; the
  paper states them on `Ω`; values are compared in the coordinates `𝔈`;
* the first equality of Theorem 4.2 has `((1/r)∂_r)^{(m−1)/2}[α](x₀, 0)` as the limit `r → 0`,
  for `α(x₀, r) = Re f(x₀ + ir)`; the first equality of Theorem 5.2 has the exponential
  `exp(⟨ω, x⟩ω∂_{x₀}) f₀(x₀)` as the series `∑ⱼ (⟨x, ω⟩ω)ʲ f₀⁽ʲ⁾(x₀)/j!`, near every point where
  `f₀` is analytic; Corollary 4.9 holds in every dimension off the origin, with the constant
  `λ_m/(m − 1)!` of Theorem 4.7;
* functions on `Ω₁ ⊆ ℝ` are real-analytic near each point (`AnalyticOnNhd`), with values in the
  coordinates of `R_m`; Theorem 2.10 holds on an open neighbourhood of `Ω₁`, its uniqueness for
  `a_S`, `b_S` smooth in `(x₀, |x|²)` on a connected axially symmetric open set meeting the axis,
  and (2.8) in the Bessel operators `generalizedCKBesselEvenOp`, `generalizedCKBesselOddOp`, the
  paper's `Γ(m/2)(|x|∂_{x₀}/2)^{−m/2}[(|x|∂_{x₀}/2)J_{m/2−1} + (x∂_{x₀}/2)J_{m/2}]` through their
  power series;
* Theorem 2.4 gives `α`, `β` as the even and odd parts `sliceEven`, `sliceOdd` along a unit `ω₀`,
  analytic in coordinates, the Cauchy–Riemann system as `∂ᵤα = ∂ᵥβ`, `∂ᵥα = −∂ᵤβ` in coordinates;
  Theorem 2.6 is stated as: `S_C[F] c` is slice monogenic and `F` on the axis, two slice monogenic
  functions equal on the axis are equal, and every slice monogenic function is `∑_A S_C[F_A] e_A`
  with `F_A` intrinsic holomorphic; (2.6) on a disc about `x₀`;
* Lemma 4.1 is stated for `α = a(x₀, r²)`, `β = r b(x₀, r²)` with `(a, b)` solving the axial
  Cauchy–Riemann system, off the axis; Lemma 4.5 (ii) has `sgn(t₀)` for `sgn(x₀)` near `t₀`;
  Proposition 4.6 is indexed by `j = k − 1`;
* (4.8) is stated with its bars exchanged, `∑_j T_j^k(m) x^{k−j} x̄ʲ`, and the printed
  `∑_j T_j^k(m) x̄^{k−j} xʲ` is stated not to be monogenic for `k ≥ 1`
  (README errata); its (ii) for `k + 1`;
* the plane-wave integrands `(x₀ + ⟨x, ω⟩ω)ᵏ` of Theorem 5.3 and Remark 5.5 are written
  `ψ_ω((x₀ − i⟨x, ω⟩)ᵏ)` (`planeWaveHom ω`); Remark 5.5 is stated for `∂₀ʲ(σ_{m+1}E)`, without the
  normalization `(−1)ʲλ_m/j!` of `P^{(−(j+1))}`, and `Ř` throughout without `σ_m⁻¹`;
* §6 is for real `f ∈ L²(ℝ)` (complex `f` in Theorem 6.3 and the image of `U`, as norms), the
  weight `dv_m` with its constant `2/(√π σ_m)` moved to the right; `H_a` with the inner product
  induced by `Ř` is `axialBargmannSpace`; Lemma 6.6 on `W^{k,2}` is along chains of weak
  derivatives in `L²`, and Theorem 6.7's second formula on `W^{m−1,2}` likewise;
* not restated, because the library cannot yet express them in the paper's terms: Theorem 3.3,
  which needs the slice extension `S[f₀]` of every real-analytic `f₀` (the library builds it for
  restrictions of intrinsic holomorphic functions only); Theorem 4.4 for even `m`, whose factor
  `(−1)^{(1−m)/2}` is not real and whose `τ_m` of (3.3) is the Fourier multiplier on all of
  `R^{m+1}`, which the library has coordinatewise for `ℓ = −k` only
  (`GeneralizedPower/FueterSceQianFourier.lean`; `τ_m[x^ℓ]` is otherwise the library's definition,
  `fueterSceQianPow`); Theorems 3.2, 4.2, 4.7 and 5.3 on the whole of `Ω` rather than near the
  axis, which need `τ_m` (even `m`) and `GCK` off the convergence of their series; Remarks 6.2 and
  6.4, on `C_m`-valued functions, which need the complex Clifford algebra; and the diagrams
  (6.3)–(6.7) beyond the identities stated.

Theorem 3.2 for odd `m` is the paper's headline `thm:fueter-sce-holomorphic`; Sommen's
generalization is `Literature/Som00.lean`.  This file is [DDG23]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set MeasureTheory

open scoped Nat

namespace CliffordAnalysis.DDG23

local notation "ℍ" => Quaternion ℝ

/-! ### §1: introduction -/

/-- **[DDG23, (1.1)], p. 2**: Fueter's theorem, for `f = α + iβ` intrinsic holomorphic,
`F(q₀, q) = Δ_q(α(q₀, |q|) + (q/|q|) β(q₀, |q|))` is monogenic, `D_q F = 0`, wherever
`q₀ + i|q| ∈ D`; `Δ_q = ∑ⱼ ∂_{qⱼ}²` is the four-dimensional Laplacian. -/
theorem equation_1_1 {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {x : EuclideanPoint 4}
    (hx : (x 0 : ℂ) + ‖(quaternionPoint x).im‖ * I ∈ D) :
    quaternionDirac (fun y => ∑ j : Fin 4, quaternionPartial j (quaternionPartial j (fun z =>
        (((f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).re : ℝ) : ℍ) +
          (f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).im •
            (‖(quaternionPoint z).im‖⁻¹ • (quaternionPoint z).im))) y) x = 0 :=
  quaternionDirac_quaternionLaplacian_holomorphic hD hf hint hx

/-- **[DDG23, (1.2)], p. 2**: Sce's theorem, for odd `m` and `f = α + iβ` intrinsic holomorphic,
`G = Δ^{(m−1)/2}(α(x₀, |x|) + (x/|x|)β(x₀, |x|))` is in the kernel of `D_x`. -/
theorem equation_1_2 (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (axialDomain (2 * m + 1) (holDomain D)) :=
  smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m hD hf hint

/-! ### §2: slice monogenic and axial monogenic functions -/

/-- **[DDG23, Theorem 2.4], p. 5**: the representation formula, `f(u + vw) = α(u, v) + wβ(u, v)`
for every unit `w`, with `α`, `β` real analytic on `Ω₂`, `α` even and `β` odd in `v` (2.2), and the
Cauchy–Riemann system `∂ᵤα − ∂ᵥβ = 0`, `∂ᵥα + ∂ᵤβ = 0`. -/
theorem theorem_2_4 {n : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω₀ : unitSphere n) :
    (∀ ω : unitSphere n, ∀ z ∈ D,
      f (slicePoint ω z) = sliceEven f ω₀ z + sliceUnit ω * sliceOdd f ω₀ z) ∧
    (∀ z, sliceEven f ω₀ (conj z) = sliceEven f ω₀ z ∧ sliceOdd f ω₀ (conj z) = -sliceOdd f ω₀ z) ∧
    (∀ z ∈ D,
      fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (sliceEven f ω₀ w)) z 1 =
          fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (sliceOdd f ω₀ w)) z I ∧
        fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (sliceEven f ω₀ w)) z I =
          -fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (sliceOdd f ω₀ w)) z 1) ∧
    AnalyticOnNhd ℝ (fun z => euclideanCliffordCoordinateEquiv n (sliceEven f ω₀ z)) D ∧
      AnalyticOnNhd ℝ (fun z => euclideanCliffordCoordinateEquiv n (sliceOdd f ω₀ z)) D :=
  ⟨fun ω _ hz => eq_sliceEven_add_sliceOdd hD hc hsymm hx₀ hf ω₀ ω hz, fun z =>
    ⟨sliceEven_conj f ω₀ z, sliceOdd_conj f ω₀ z⟩, fun _ hz => fderiv_sliceEven_eq hsymm hf ω₀ hz,
    analyticOnNhd_sliceEven_and_sliceOdd hD hsymm hf ω₀⟩

/-- **[DDG23, Theorem 2.6], p. 6**: the slice extension `S_C`, `α + iβ ↦ α(x₀, |x|) + ωβ(x₀, |x|)`,
maps `H(Ω₂) ⊗ R_m` into `SM(Ω)`, and is inverted by the restriction to the real line. -/
theorem theorem_2_6 {n : ℕ} {F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : ∀ z ∈ D, F (conj z) = conj (F z))
    (hFd : DifferentiableOn ℂ F D) (c : EuclideanCliffordAlgebra n) :
    IsSliceMonogenicOn (fun p => sliceExtension F p * c) (axialSliceDomain D) ∧
      ∀ x : ℝ, sliceExtension F (x, (0 : EuclideanPoint n)) =
        algebraMap ℝ (EuclideanCliffordAlgebra n) (F x).re :=
  ⟨isSliceMonogenicOn_sliceExtension_mul hD hsymm hF hFd c, sliceExtension_ofReal F⟩

/-- **[DDG23, Theorem 2.6], p. 6**, injectivity: a slice monogenic function on `Ω` is determined by
its restriction to the real line. -/
theorem theorem_2_6_injective {n : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f f' : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D))
    (hf' : IsSliceMonogenicOn f' (axialSliceDomain D))
    (heq : ∀ x : ℝ, (x : ℂ) ∈ D → f (x, 0) = f' (x, 0)) :
    EqOn f f' (axialSliceDomain D) :=
  eqOn_of_isSliceMonogenicOn hD hc hsymm hx₀ hf hf' heq

/-- **[DDG23, Theorem 2.6], p. 6**, surjectivity: `SM(Ω) ≅ H(Ω₂) ⊗ R_m`, every slice monogenic
function is `∑_A S_C[F_A] e_A` with `F_A` intrinsic holomorphic on `Ω₂`. -/
theorem theorem_2_6_surjective {n : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω₀ : unitSphere n) :
    (∀ A, DifferentiableOn ℂ (sliceComponent f ω₀ A) D ∧
      ∀ z, sliceComponent f ω₀ A (conj z) = conj (sliceComponent f ω₀ A z)) ∧
    ∀ p ∈ axialSliceDomain D,
      f p = ∑ A, sliceExtension (sliceComponent f ω₀ A) p * euclideanCliffordBasis n A :=
  ⟨fun A => ⟨differentiableOn_sliceComponent hsymm hf ω₀ A, sliceComponent_conj f ω₀ A⟩,
    fun _ hp => eq_sum_sliceExtension_sliceComponent hD hc hsymm hx₀ hf ω₀ hp⟩

/-- **[DDG23, (2.6)], p. 6**: `S = exp(x∂_{x₀})`, `S[f₀](x) = ∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/j!`, for `f₀` the
restriction of `F` intrinsic holomorphic on a disc of radius `R` about `x₀` and `|x| < R`. -/
theorem equation_2_6 {n : ℕ} {F : ℂ → ℂ} {p : ℝ × EuclideanPoint n} {R : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball (p.1 : ℂ) R))
    (hF : ∀ z ∈ Metric.ball (p.1 : ℂ) R, F (conj z) = conj (F z)) (hp : euclideanNorm p.2 < R)
    (η₀ : unitSphere n) :
    HasSum (fun j => euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ j *
          algebraMap ℝ _ ((j.factorial : ℝ)⁻¹ * (iteratedDeriv j F p.1).re)))
      (euclideanCliffordCoordinateEquiv n (sliceExtension F p)) :=
  hasSum_sliceExtension hf hF hp η₀

/-- **[DDG23, Theorem 2.10], p. 7**: the generalized CK extension of a real-analytic `f₀` on
`Ω₁`, `f(x₀, x) = ∑ⱼ xʲ fⱼ(x₀)`, converges on a neighbourhood of `Ω₁`, is monogenic there, is
given by the Bessel formula (2.8), and restricts to `f₀` on the real line. -/
theorem theorem_2_10 {n : ℕ} (hn : n ≠ 0) {f₀ : ℝ → EuclideanCliffordCoordinates n}
    {Ω₁ : Set ℝ} (hf : AnalyticOnNhd ℝ f₀ Ω₁) :
    (∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ (∀ t ∈ Ω₁, ((t, 0) : ℝ × EuclideanPoint n) ∈ U) ∧
      SmoothCKMonogenicOnNhd (generalizedCKAnalytic f₀) U ∧ ∀ p ∈ U,
        euclideanCliffordCoordinateEquiv n (generalizedCKAnalytic f₀ p) =
          generalizedCKBesselEvenOp n (euclideanNorm p.2) f₀ p.1 +
            euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 *
              (euclideanCliffordCoordinateEquiv n).symm
                (generalizedCKBesselOddOp n (euclideanNorm p.2) (deriv f₀) p.1))) ∧
      ∀ t : ℝ, euclideanCliffordCoordinateEquiv n (generalizedCKAnalytic f₀ (t, 0)) = f₀ t :=
  ⟨generalizedCKAnalytic_eq_bessel hn hf, generalizedCKAnalytic_axis f₀⟩

/-- **[DDG23, Theorem 2.10], p. 7**, uniqueness: an axial monogenic function vanishing on the
real line vanishes. -/
theorem theorem_2_10_uniqueness {n : ℕ} (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a b : Finset (Fin n) → ℝ × ℝ → ℝ}
    (ha : ∀ S, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b S) U)
    (hF : SmoothCKMonogenicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U)
    (h0 : ∀ t, (t, (0 : ℝ)) ∈ U →
      ∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S = 0) :
    EqOn (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) 0
      (axialDomain n U) :=
  eqOn_zero_of_sum_smoothAxial_axis hn hU hUc ha hb hF ht₀ h0

/-- **[DDG23, Theorem 2.10], p. 7**, the isomorphism `GCK : A(Ω₁) ⊗ R_m → AM(Ω)` with the
restriction as its inverse: an axial monogenic function is real-analytic on the real line and is
`GCK` of its restriction there. -/
theorem theorem_2_10_isomorphism {n : ℕ} (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b S) U)
    (hG : SmoothCKMonogenicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U) :
    AnalyticAt ℝ (fun t => euclideanCliffordCoordinateEquiv n
        (∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S)) t₀ ∧
      ∃ ε > 0, EqOn (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S)
        (generalizedCKAnalytic fun t => euclideanCliffordCoordinateEquiv n
          (∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S))
        (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  eqOn_generalizedCKAnalytic_of_axial hn hU ha hb hG ht₀

/-! ### §3: the Fueter–Sce–Qian theorem -/

/-- **[DDG23, Theorem 3.2], p. 8**, for odd `m`, where `τ_m = Δ^{(m−1)/2}`: for `f` intrinsic
holomorphic, `τ_m[f(x₀ + x)]` is axially monogenic on `Ω = {(x₀, x) : (x₀, |x|) ∈ Ω₂}`: monogenic,
and `A(x₀, |x|²) + x B(x₀, |x|²)` with `A = 4ᵐ m! ∂_sᵐ a`, `B = 4ᵐ m! ∂_sᵐ b`. -/
theorem theorem_3_2 (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (axialDomain (2 * m + 1) (holDomain D)) ∧
    EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (smoothAxial (2 * m + 1) (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holA f) q)
        (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holB f) q))
      (axialDomain (2 * m + 1) (holDomain D)) :=
  ⟨smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m hD hf hint,
    eqOn_smoothCKLaplacian_iterate_holomorphic m hD hf hint⟩

/-- **[DDG23, §3], p. 9**, for odd `m`: combining Theorems 2.6 and 3.3, `τ_m : SM(Ω) → AM(Ω)`:
`Δ^{(m−1)/2} f` of a slice monogenic `f` is monogenic on `Ω` and equals
`∑_A (A_A(x₀, |x|²) + x B_A(x₀, |x|²)) e_A`. -/
theorem section_3_mapping (m : ℕ)
    {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] f) (axialSliceDomain D) ∧
    EqOn (smoothCKLaplacian^[m] f) (fun q => ∑ A, smoothAxial (2 * m + 1)
      (fun r => 4 ^ m * m.factorial *
        axialRadialDeriv^[m] (holA (sliceComponent f (firstUnitVector m) A)) r)
      (fun r => 4 ^ m * m.factorial *
        axialRadialDeriv^[m] (holB (sliceComponent f (firstUnitVector m) A)) r) q *
        euclideanCliffordBasis (2 * m + 1) A) (axialSliceDomain D) :=
  ⟨smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_of_isSliceMonogenicOn m hD hc hsymm hx₀ hf,
    eqOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn m hD hc hsymm hx₀ hf⟩

/-- **[DDG23, Theorem 3.2], p. 8**, every dimension `m`: for `f` intrinsic holomorphic,
`τ_m[f(x₀ + x)]` is monogenic near every real point of `Ω₂`, of the axial form
`λ_m/(m − 1)! (A + xB)` with `A`, `B` the Bessel operators of (2.8) on `∂^{m−1} f`. -/
theorem theorem_3_2_every_dimension {n : ℕ} (hn : n ≠ 0) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ ((t₀, 0) : ℝ × EuclideanPoint n) ∈ U ∧
      SmoothCKMonogenicOnNhd (fun p => (euclideanCliffordCoordinateEquiv n).symm
        (∑' ℓ, euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))) U ∧
      ∀ p ∈ U, ∑' ℓ, euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)) =
        (qianLambda n / (n - 1)!) • (generalizedCKBesselEvenOp n (euclideanNorm p.2)
          (deriv^[n - 1] fun s => (f s).re •
            euclideanCliffordCoordinateEquiv n (1 : EuclideanCliffordAlgebra n)) p.1 +
          euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 *
            (euclideanCliffordCoordinateEquiv n).symm
            (generalizedCKBesselOddOp n (euclideanNorm p.2)
              (deriv (deriv^[n - 1] fun s => (f s).re •
                euclideanCliffordCoordinateEquiv n (1 : EuclideanCliffordAlgebra n))) p.1))) :=
  exists_smoothCKMonogenicOnNhd_fueterSceQian_holomorphic hn hD hf hint ht₀

/-! ### §4: the Fueter–Sce–Qian theorem and the generalized CK extension -/

/-- **[DDG23, Lemma 4.1], p. 9**, odd `m`: `τ_m[α + wβ] = A + wB` with
`A = (m − 1)!! ((1/r)∂_r)^{(m−1)/2} α`, `B = (m − 1)!! (∂_r (1/r))^{(m−1)/2} β`, off the axis. -/
theorem lemma_4_1 (m : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a U)
    (hb : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : p ∈ axialDomain (2 * m + 1) U) (hp2 : p.2 ≠ 0) :
    smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b) p =
      ((2 * m)‼ * (sliceInvMulRadialDeriv^[m] fun q => a (q.1, q.2 ^ 2))
          (p.1, Real.sqrt (euclideanSqNorm p.2))) • (1 : EuclideanCliffordAlgebra (2 * m + 1)) +
        ((2 * m)‼ * (sliceRadialDerivInvMul^[m] fun q => q.2 * b (q.1, q.2 ^ 2))
          (p.1, Real.sqrt (euclideanSqNorm p.2))) •
          CliffordAlgebra.ι (euclideanQuadraticForm (2 * m + 1))
            ((Real.sqrt (euclideanSqNorm p.2))⁻¹ • p.2) :=
  smoothCKLaplacian_iterate_slice m hU ha hb h₀ h₁ hp hp2

/-- **[DDG23, Theorem 4.2], p. 9**, the first equality, odd `m`:
`Δ^{(m−1)/2}[f(x₀ + x)] = (m − 1)!! GCK[((1/r)∂_r)^{(m−1)/2}[α](x₀, 0)]`, the value at `r = 0` the
limit `r → 0`, near every real point of `Ω₂`. -/
theorem theorem_4_2_first (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, ∃ L : ℝ → ℝ,
      (∀ t, |t - t₀| < ε → Tendsto (fun r =>
        ((fun g : ℝ → ℝ => fun s => s⁻¹ * deriv g s)^[m] (fun s => holRe f (t, s))) r)
          (𝓝[≠] 0) (𝓝 (L t))) ∧
      EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
        (generalizedCKAnalytic fun t =>
          (((2 * m)‼ : ℝ) * L t) • euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
        (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) :=
  exists_tendsto_iterate_inv_mul_deriv_holRe_eqOn m hD hf hint ht₀

/-- **[DDG23, Theorem 4.2], p. 9**: for `m` odd and `f` intrinsic holomorphic,
`Δ^{(m−1)/2}[f(x₀ + x)] = (−1)^{(m−1)/2} (m − 1)!!/(m − 2)!! GCK[f^{(m−1)}(x₀)]`. -/
theorem theorem_4_2 (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (generalizedCKAnalytic fun t => ((-1) ^ m * ((2 * m)‼ : ℝ) / ((2 * m - 1)‼ : ℝ) *
          (iteratedDeriv (2 * m) f t).re) • euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  rw [← fueterSceConst_eq_doubleFactorial]
  exact eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m hD hf hint ht₀

/-- **[DDG23, Theorem 4.4], p. 11**, odd `m`, where `τ_m = Δ^{(m−1)/2}`:
`τ_m[xˡ] = (−1)^{(1−m)/2}` times `sgn(−x₀)^{m−1} P^{(ℓ)}` for `ℓ < 0`, `0` for `0 ≤ ℓ ≤ m − 2` and
`P^{(ℓ+1−m)}` for `m − 1 ≤ ℓ`, near every axis point `t₀ ≠ 0`. -/
theorem theorem_4_4 (m : ℕ) (ℓ : ℤ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ∃ ε > 0, EqOn
      (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ ℓ) (holB fun z => z ^ ℓ)))
      (fun p => ((-1 : ℝ) ^ m) •
        if ℓ < 0 then ((SignType.sign (-p.1) : ℝ) ^ (2 * m + 1 - 1)) •
          monogenicMonomial (2 * m + 1) ℓ p
        else if ℓ ≤ ((2 * m + 1 : ℕ) : ℤ) - 2 then 0
        else monogenicMonomial (2 * m + 1) (ℓ + 1 - ((2 * m + 1 : ℕ) : ℤ)) p)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) :=
  eqOn_smoothCKLaplacian_iterate_zpow_fueterSceQianPow m ℓ ht₀

/-- **[DDG23, Lemma 4.5 (i)], p. 11**: the Kelvin inversion `I` preserves axial monogenicity:
`I[a + x b]` is axial, `a₁ + x b₁`, and monogenic where `a + x b` is. -/
theorem lemma_4_5_i {n : ℕ} {a b : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hF : SmoothCKMonogenicOnNhd (smoothAxial n a b) (axialDomain n V)) :
    (∀ p, ckInversion (smoothAxial n a b) p = smoothAxial n (kelvinA n a b) (kelvinB n a b) p) ∧
      SmoothCKMonogenicOnNhd (smoothAxial n (kelvinA n a b) (kelvinB n a b))
        ({0}ᶜ ∩ ckInversionMap ⁻¹' axialDomain n V) :=
  ⟨ckCauchyKernel_mul_smoothAxial_ckInversionMap a b, smoothCKMonogenicOnNhd_smoothAxial_kelvin hF⟩

/-- **[DDG23, Lemma 4.5 (ii)], p. 11**: `I ∘ GCK[f₀] = sgn(x₀)^{m+1} GCK[x₀^{−m} f₀(x₀^{−1})]`,
near every axis point `t₀ ≠ 0`. -/
theorem lemma_4_5_ii {n : ℕ} (hn : n ≠ 0)
    {f₀ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ}
    (ht₀ : t₀ ≠ 0) (hf : AnalyticAt ℝ f₀ t₀⁻¹) :
    ∃ ε > 0, EqOn (ckInversion (generalizedCKAnalytic f₀))
      (generalizedCKAnalytic fun t => ((SignType.sign t₀ : ℝ) ^ (n + 1) * t ^ (-(n : ℤ))) • f₀ t⁻¹)
      (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  eqOn_ckInversion_generalizedCKAnalytic hn ht₀ hf

/-- **[DDG23, Proposition 4.6], p. 12**, for `k = j + 1`: (4.3)
`P^{(−k)} = λ_m (m+k−2)!/((k−1)!(m−1)!) sgn(x₀)^{m−1} GCK[x₀^{−k−m+1}]` and (4.4)
`P^{(k−1)} = λ_m (m+k−2)!/((k−1)!(m−1)!) GCK[x₀^{k−1}]`, near every axis point `t₀ ≠ 0`. -/
theorem proposition_4_6 {n : ℕ} (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (j : ℕ) :
    (∃ ε > 0, ε ≤ |t₀| ∧ EqOn (monogenicMonomialNeg n j)
      (fun p => (qianLambda n * (n + j - 1)! / (j ! * (n - 1)!) *
          (SignType.sign p.1 : ℝ) ^ (n - 1)) •
        generalizedCKAnalytic
          (fun t => t ^ (-(n : ℤ) - j) • euclideanCliffordCoordinateEquiv n 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε))) ∧
    ∃ ε > 0, EqOn (monogenicMonomialPos n j)
      (fun p => (qianLambda n * (n + j - 1)! / (j ! * (n - 1)!)) •
        generalizedCKAnalytic (fun t => t ^ j • euclideanCliffordCoordinateEquiv n 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  ⟨eqOn_monogenicMonomialNeg_generalizedCKAnalytic hn ht₀ j,
    eqOn_monogenicMonomialPos_generalizedCKAnalytic hn ht₀ j⟩

/-- **[DDG23, Proposition 4.6], p. 12**, for `k = j + 1`, equivalently: (4.5)
`P^{(−k)} = λ_m/(m−1)! sgn(−x₀)^{m−1} GCK ∘ ∂^{m−1}[x₀^{−k}]` and (4.6)
`P^{(k−1)} = λ_m/(m−1)! GCK ∘ ∂^{m−1}[x₀^{m+k−2}]`, near every axis point `t₀ ≠ 0`. -/
theorem proposition_4_6_derivative {n : ℕ} (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (j : ℕ) :
    (∃ ε > 0, ε ≤ |t₀| ∧ EqOn (monogenicMonomialNeg n j)
      (fun p => (qianLambda n / (n - 1)! * (SignType.sign (-p.1) : ℝ) ^ (n - 1)) •
        generalizedCKAnalytic
          (deriv^[n - 1] fun t => t ^ (-((j : ℤ) + 1)) • euclideanCliffordCoordinateEquiv n 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε))) ∧
    ∃ ε > 0, EqOn (monogenicMonomialPos n j)
      (fun p => (qianLambda n / (n - 1)!) •
        generalizedCKAnalytic
          (deriv^[n - 1] fun t => t ^ (n + j - 1) • euclideanCliffordCoordinateEquiv n 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  ⟨eqOn_monogenicMonomialNeg_generalizedCKAnalytic_iterate_deriv hn ht₀ j,
    eqOn_monogenicMonomialPos_generalizedCKAnalytic_iterate_deriv hn ht₀ j⟩

/-- **[DDG23, Theorem 4.7], p. 12**: for every dimension `m` and `f` intrinsic holomorphic,
`τ_m[f(x₀ + x)] = (−1)^{(1−m)/2} 2^{m−1}/(m−1)! Γ((m+1)/2)² GCK ∘ ∂^{m−1}[f(x₀)]`, near every real
point of `Ω₂`, `τ_m[f]` the series of `τ_m` over a Taylor expansion of `f` about a real `c`. -/
theorem theorem_4_7 {n : ℕ} (hn : n ≠ 0) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        (euclideanCliffordCoordinateEquiv n ((qianLambda n / (n - 1)!) • generalizedCKAnalytic
          (deriv^[n - 1] fun s => (f s).re •
            euclideanCliffordCoordinateEquiv n (1 : EuclideanCliffordAlgebra n)) p)) :=
  exists_hasSum_fueterSceQianPow_holomorphic hn hD hf hint ht₀

/-- **[DDG23, Remark 4.8], p. 13**: for odd `m`,
`(−1)^{(1−m)/2} 2^{m−1}/(m − 1)! Γ((m + 1)/2)² = (−1)^{(m−1)/2} (m − 1)!!/(m − 2)!!`. -/
theorem remark_4_8 (m : ℕ) :
    (-1) ^ m * 2 ^ (2 * m) / ((2 * m).factorial : ℝ) *
        Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 =
      (-1) ^ m * ((2 * m)‼ : ℝ) / ((2 * m - 1)‼ : ℝ) := by
  rw [← fueterSceConst_eq_Gamma, fueterSceConst_eq_doubleFactorial]

/-- **[DDG23, (4.8)], p. 14**, with the bars exchanged:
`Q_k^m = ∑ⱼ T_j^k(m) x^{k−j} x̄ʲ`, `T_j^k(m) = k!/(m)_k ((m+1)/2)_{k−j} ((m−1)/2)_j/((k−j)! j!)`;
(i) `(∂_{x₀} + ∂_x) Q_k^m = 0`; (ii) `½(∂_{x₀} − ∂_x) Q_{k+1}^m = (k + 1) Q_k^m`;
(iii) `∑ⱼ T_j^k(m) = 1`; and `Q_k^m(x₀ + 0) = x₀ᵏ`. -/
theorem equation_4_8 {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        ddg23AppellCoeff n k j • (ckPosition n ^ (k - j) * ckConjPosition n ^ j) =
      ckAppellPolynomial n k ∧
    ckDirac (ckAppellPolynomial n k) = 0 ∧
    (1 / 2 : ℝ) • ckConjugateDirac (ckAppellPolynomial n (k + 1)) =
      ((k : ℝ) + 1) • ckAppellPolynomial n k ∧
    ∑ j ∈ Finset.range (k + 1), ddg23AppellCoeff n k j = 1 ∧
    ∀ t : ℝ, ckRealize n (ckAppellPolynomial n k) (t, 0) = t ^ k • 1 :=
  ⟨ddg23AppellPolynomial_eq hn k, ckDirac_ckAppellPolynomial hn k,
    ckConjugateDirac_ckAppellPolynomial hn k, sum_ddg23AppellCoeff hn k,
    ckRealize_ckAppellPolynomial_axis k⟩

/-- **[DDG23, (4.8)], p. 14**, as printed: `∑ⱼ T_j^k(m) x̄^{k−j} xʲ` is not monogenic for any
`k ≥ 1`, against (4.8) (i). -/
theorem equation_4_8_printed {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    ckDirac (∑ j ∈ Finset.range (k + 1),
      ddg23AppellCoeff n k j • (ckConjPosition n ^ (k - j) * ckPosition n ^ j)) ≠ 0 :=
  ckDirac_ddg23PrintedAppellPolynomial_ne_zero hn hk

/-- **[DDG23, Corollary 4.9], p. 14**, odd `m`: `τ_m[x^{m−1+k}] = γ_m (m − 1 + k)!/k! Q_k^m(x)`,
`γ_m = (−1)^{(m−1)/2} (m − 1)!!/(m − 2)!!`. -/
theorem corollary_4_9 (m k : ℕ) :
    smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ (2 * m + k))
        (holB fun z => z ^ (2 * m + k))) =
      fun p => ((-1) ^ m * ((2 * m)‼ : ℝ) / ((2 * m - 1)‼ : ℝ) * ((2 * m + k) ! / k ! : ℝ)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) k) p := by
  rw [← fueterSceConst_eq_doubleFactorial]; exact smoothCKLaplacian_iterate_pow_add_eq m k

/-- **[DDG23, Corollary 4.9], p. 14**, in every dimension:
`τ_m[x^{m−1+k}] = γ_m (m − 1 + k)!/k! Q_k^m(x)`, off the origin. -/
theorem corollary_4_9_every_dimension {n : ℕ} (hn : n ≠ 0) (k : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : p ≠ 0) :
    fueterSceQianPow n ((n - 1 + k : ℕ) : ℤ) p =
      (qianLambda n / (n - 1)! * ((n - 1 + k)! / k ! : ℝ)) •
        ckRealize n (ckAppellPolynomial n k) p :=
  fueterSceQianPow_eq_smul_ckAppellPolynomial hn k hp

/-! ### §5: the dual Radon transform -/

/-- **[DDG23, Theorem 5.2], p. 15**, the first equality:
`GCK[f₀](x₀, x) = σ_m⁻¹ ∫_{S^{m−1}} exp(⟨ω, x⟩ω∂_{x₀}) dS_ω f₀(x₀)`, the exponential
`∑ⱼ (⟨ω, x⟩ω)ʲ f₀⁽ʲ⁾(x₀)/j!`, near every point `t₀` where `f₀` is analytic. -/
theorem theorem_5_2_first {n : ℕ} (hn : n ≠ 0) {f₀ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f₀ t₀) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      (sphereMeasure n).real univ • euclideanCliffordCoordinateEquiv n (generalizedCKAnalytic f₀ p) =
        ∫ ω, ∑' j : ℕ, ((j ! : ℝ)⁻¹) • euclideanCliffordCoordinateEquiv n
          (((p.2 ⬝ᵥ spherePoint ω) • CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)) ^ j *
            (euclideanCliffordCoordinateEquiv n).symm (iteratedDeriv j f₀ p.1)) ∂sphereMeasure n :=
  smul_generalizedCKAnalytic_eq_integral_tsum_iteratedDeriv hn hf

/-- **[DDG23, Theorem 5.2], p. 15**: the plane wave decomposition of the generalized CK
extension, `GCK[f₀](x₀, x) = σ_m⁻¹ ∫_{S^{m−1}} f(x₀ + ⟨x, ω⟩ω) dS_ω`, `f = S[f₀]`, that is
`GCK = Ř ∘ S` (5.1): here for `f` slice monogenic and `f₀` its restriction to the real line. -/
theorem theorem_5_2 {n : ℕ} (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (η₀ : unitSphere n) {t₀ : ℝ}
    (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      euclideanCliffordCoordinateEquiv n (sliceRadon f p) = (sphereMeasure n).real Set.univ •
        euclideanCliffordCoordinateEquiv n
          (generalizedCKAnalytic (fun s => euclideanCliffordCoordinateEquiv n (f (s, 0))) p) :=
  exists_sliceRadon_eq_generalizedCKAnalytic hn hD hc hsymm hx₀ hf η₀ ht₀

/-- **[DDG23, Theorem 5.3], p. 16**, odd `m`:
`τ_m[f(x₀ + x)] = γ_m σ_m⁻¹ ∫ f^{(m−1)}(x₀ + ω⟨x, ω⟩) dS_ω`, near every real point of `Ω₂`. -/
theorem theorem_5_3 (m : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, ∀ p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε),
      fueterSceConst m • ∫ η, euclideanCliffordCoordinateEquiv (2 * m + 1)
        (planeWaveHom η (iteratedDeriv (2 * m) f ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I)))
          ∂sphereMeasure (2 * m + 1) =
        (sphereMeasure (2 * m + 1)).real univ • euclideanCliffordCoordinateEquiv (2 * m + 1)
          ((smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f))) p) :=
  smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate m hD hf hint ht₀

/-- **[DDG23, Theorem 5.3], p. 16**, every dimension `m`: `τ_m[f(x₀ + x)] = γ_m GCK[f^{(m−1)}] =
γ_m σ_m⁻¹ ∫ f^{(m−1)}(x₀ + ω⟨x, ω⟩) dS_ω`, near every real point of `Ω₂`. -/
theorem theorem_5_3_every_dimension {n : ℕ} (hn : n ≠ 0) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        ((qianLambda n / (n - 1)! / (sphereMeasure n).real Set.univ) •
          ∫ η, euclideanCliffordCoordinateEquiv n (planeWaveHom η (iteratedDeriv (n - 1) f
            ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I))) ∂sphereMeasure n) :=
  exists_hasSum_fueterSceQianPow_planeWave hn hD hf hint ht₀

/-- **[DDG23, (5.3)], p. 16**: `τ_m ∘ S = γ_m Ř ∘ S ∘ ∂^{m−1}`, every dimension `m`, near every
real point of `Ω₂`. -/
theorem equation_5_3 {n : ℕ} (hn : n ≠ 0) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        ((qianLambda n / (n - 1)! / (sphereMeasure n).real Set.univ) •
          euclideanCliffordCoordinateEquiv n
            (sliceRadon (sliceExtension (iteratedDeriv (n - 1) f)) p)) :=
  exists_hasSum_fueterSceQianPow_sliceRadon hn hD hsymm hf hint ht₀

/-- **[DDG23, Corollary 5.4], p. 16**: `Q_k^m(x₀, x) = GCK[x₀ᵏ] = σ_m⁻¹ ∫ (x₀ + ⟨x, ω⟩ω)ᵏ dS_ω`. -/
theorem corollary_5_4 {n : ℕ} (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    generalizedCKAnalytic (fun t => t ^ k • euclideanCliffordCoordinateEquiv n 1) p =
        ckRealize n (ckAppellPolynomial n k) p ∧
      ∫ ω, euclideanCliffordCoordinateEquiv n
        ((algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 + (p.2 ⬝ᵥ spherePoint ω) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)) ^ k) ∂sphereMeasure n =
      (sphereMeasure n).real Set.univ •
        euclideanCliffordCoordinateEquiv n (ckRealize n (ckAppellPolynomial n k) p) :=
  ⟨generalizedCKAnalytic_pow_smul_one hn k p, integral_planeWave_pow_eq_ckAppellPolynomial hn k p⟩

/-- **[DDG23, Remark 5.5], p. 16**: the plane wave decomposition of the monogenic monomials of
negative order, `P^{(−k)} ∝ sgn(x₀)^{m+1} σ_m⁻¹ ∫ (x₀ + ⟨x, ω⟩ω)^{−k−m+1} dS_ω`, here for
`∂₀ʲ(σ_{m+1}E)`, `k = j + 1`, near every axis point `t₀ ≠ 0`. -/
theorem remark_5_5 {n : ℕ} (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (j : ℕ) :
    ∃ ε > 0, ∀ p ∈ axialDomain n (Metric.ball (t₀, 0) ε),
      (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) •
        ∫ η, euclideanCliffordCoordinateEquiv n (planeWaveHom η
          (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) ^ (-(n : ℤ) - j))) ∂sphereMeasure n =
        (SignType.sign t₀ : ℝ) ^ (n + 1) • (sphereMeasure n).real univ •
          euclideanCliffordCoordinateEquiv n ((smoothCKTimeDerivative^[j] (ckCauchyKernel n)) p) :=
  integral_planeWave_iterate_ckCauchyKernel hn ht₀ j

/-- **[DDG23, Remark 5.5], p. 16**, `k = 1`: the plane wave decomposition of the Cauchy kernel,
`E(x) = sgn(x₀)^{m+1}/(σ_m σ_{m+1}) ∫ (x₀ + ⟨x, ω⟩ω)^{−m} dS_ω`, for `x₀ ≠ 0`. -/
theorem remark_5_5_cauchy_kernel {n : ℕ} (hn : n ≠ 0) {p : ℝ × EuclideanPoint n} (hp : p.1 ≠ 0) :
    ∫ η, euclideanCliffordCoordinateEquiv n
        (planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) ^ (-(n : ℤ))))
        ∂sphereMeasure n = (SignType.sign p.1 : ℝ) ^ (n + 1) •
      (sphereMeasure n).real univ • euclideanCliffordCoordinateEquiv n (ckCauchyKernel n p) :=
  integral_planeWave_ckCauchyKernel_of_ne_zero hn hp

/-! ### §6: coherent state transforms -/

/-- **[DDG23, (6.1)–(6.2)], p. 17**: `u(t, x₀) = ∫ ρ(t, x₀ − y) g(y) dy` solves the heat equation
`½ ∂²_{x₀} u = ∂_t u` for `t > 0`, with `u(t, x₀) → g(x₀)` as `t → 0⁺` where `g` is continuous;
`g` is the paper's `φ`. -/
theorem equation_6_2 {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    (∀ t : ℝ, 0 < t → ∀ x : ℝ, HasDerivAt (fun s => heatSolution g s x)
      ((1 / 2) * deriv (deriv (heatSolution g t)) x) t) ∧
    ∀ x : ℝ, ContinuousAt g x → Tendsto (fun t => heatSolution g t x) (𝓝[>] 0) (𝓝 (g x)) :=
  ⟨fun _ ht x => heatSolution_heat_equation hg ht x, fun _ hc => tendsto_heatSolution hg hc⟩

/-- **[DDG23, §6.1], p. 17**: `U` is an isometry of `L²(ℝ, dx₀)` into `HL²(ℂ, e^{−y²} dx₀ dy)`, up
to the constant `√π`. -/
theorem section_6_1 {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun p : ℝ × ℝ =>
        ‖segalBargmannC f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * Real.exp (-(p.2 ^ 2))) ∧
      ∫ p : ℝ × ℝ, ‖segalBargmannC f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * Real.exp (-(p.2 ^ 2)) =
        Real.sqrt Real.pi * ∫ t, ‖f t‖ ^ 2 :=
  integrable_and_integral_norm_sq_segalBargmannC hf

/-- **[DDG23, §6.1], p. 17**: the image of `L²(ℝ, dx₀)` under `U` is `HL²(ℂ, e^{−y²} dx₀ dy)`, the
entire functions square integrable for `e^{−y²} dx₀ dy`. -/
theorem section_6_1_image (F : ℂ → ℂ) :
    (∃ f : ℝ → ℂ, MemLp f 2 volume ∧ F = segalBargmannC f) ↔ Differentiable ℂ F ∧
      Integrable fun p : ℝ × ℝ => ‖F ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * Real.exp (-(p.2 ^ 2)) :=
  exists_segalBargmannC_eq_iff F

/-- **[DDG23, Theorem 6.3], p. 18**: (i) `|U_s[f]|²` is integrable for
`dv_m = 2/(√π σ_m) e^{−|x|²}|x|^{1−m} dx₀ dx`, and (ii)
`∫ f g dx₀ = 2/(√π σ_m) ∫ ⟨U_s[f], U_s[g]⟩ e^{−|x|²}/|x|^{m−1} dx₀ dx`. -/
theorem theorem_6_3 {n : ℕ} (hn : n ≠ 0) {f g : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    Integrable (fun p : ℝ × EuclideanPoint n =>
        ‖cliffordCoeffVector (sliceExtension (segalBargmann f) p)‖ ^ 2 *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1))
      (volume.prod volume) ∧
    ∫ p : ℝ × EuclideanPoint n,
        inner ℝ (cliffordCoeffVector (sliceExtension (segalBargmann f) p))
            (cliffordCoeffVector (sliceExtension (segalBargmann g) p)) *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1) =
      (sphereMeasure n).real univ / 2 * Real.sqrt Real.pi * ∫ t, f t * g t :=
  ⟨integrable_norm_sq_sliceExtension_segalBargmann hn hf,
    integral_inner_sliceExtension_segalBargmann hn hf hg⟩

/-- **[DDG23, Theorem 6.3], p. 18**, for `f ∈ L²(ℝ, dx₀) ⊗ ℂ`: `|U_s[f]|²` is integrable for
`dv_m` with integral `∫ |f|² dx₀`. -/
theorem theorem_6_3_complex {n : ℕ} (hn : n ≠ 0) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun p : ℝ × EuclideanPoint n => ‖complexSliceSegalBargmann f p‖ ^ 2 *
        Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1)) (volume.prod volume) ∧
      ∫ p : ℝ × EuclideanPoint n, ‖complexSliceSegalBargmann f p‖ ^ 2 *
          Real.exp (-(euclideanNorm p.2 ^ 2)) / euclideanNorm p.2 ^ (n - 1) ∂(volume.prod volume) =
        (sphereMeasure n).real univ / 2 * (Real.sqrt Real.pi * ∫ t, ‖f t‖ ^ 2) :=
  integrable_and_integral_norm_sq_complexSliceSegalBargmann hn hf

/-- **[DDG23, Theorem 6.5], p. 19**: `U_a = GCK ∘ e^{Δ₀/2} = Ř ∘ S ∘ e^{Δ₀/2} = Ř ∘ U_s`, axial
monogenic on `R^{m+1}`. -/
theorem theorem_6_5 {n : ℕ} (hn : n ≠ 0) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    (∀ p : ℝ × EuclideanPoint n,
      euclideanCliffordCoordinateEquiv n (sliceRadon (sliceExtension (segalBargmann f)) p) =
        (sphereMeasure n).real Set.univ • euclideanCliffordCoordinateEquiv n
          (generalizedCKAnalytic
            (fun s : ℝ => heatSemigroup f s • euclideanCliffordCoordinateEquiv n 1) p)) ∧
    SmoothCKMonogenicOnNhd (sliceRadon (sliceExtension (n := n) (segalBargmann f))) univ :=
  ⟨sliceRadon_sliceExtension_segalBargmann hn hf,
    smoothCKMonogenicOnNhd_sliceRadon_segalBargmann hn hf⟩

/-- **[DDG23, Theorem 6.5], p. 19**: the restriction of `Ř` is injective on `H_s`, so an
isomorphism of `H_s` onto `H_a`: `Ř ∘ U_s f = Ř ∘ U_s g` on the real line gives `f = g`. -/
theorem theorem_6_5_isomorphism {n : ℕ} (hn : n ≠ 0) {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : ∀ x₀ : ℝ, sliceRadon (sliceExtension (n := n) (segalBargmann f)) (x₀, 0) =
      sliceRadon (sliceExtension (segalBargmann g)) (x₀, 0)) : f =ᵐ[volume] g :=
  ae_eq_of_sliceRadon_sliceExtension_segalBargmann_eq hn hf hg h

/-- **[DDG23, Theorem 6.5], p. 19**: `U_a = Ř ∘ U_s` is unitary for the inner product on `H_a`
induced by `Ř`, up to the constant of `dv_m`. -/
theorem theorem_6_5_unitary {n : ℕ} [NeZero n] (F G : Lp ℝ 2 (volume : Measure ℝ)) :
    axialBargmannInner n (sliceRadonSegalBargmannEquiv n F) (sliceRadonSegalBargmannEquiv n G) =
      (sphereMeasure n).real univ / 2 * Real.sqrt Real.pi * inner ℝ F G :=
  axialBargmannInner_sliceRadonSegalBargmannEquiv F G

/-- **[DDG23, Lemma 6.6], p. 20**: `e^{Δ₀/2} ∘ ∂_{x₀} = ∂_{x₀} ∘ e^{Δ₀/2}` on `W^{1,2}(ℝ, dx₀)`. -/
theorem lemma_6_6 {f f' : ℝ → ℝ} (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume)
    (hw : IsWeakDeriv f f') (x : ℝ) :
    HasDerivAt (heatSemigroup f) (heatSemigroup f' x) x :=
  hasDerivAt_heatSemigroup_of_isWeakDeriv hf hf' hw x

/-- **[DDG23, Lemma 6.6], p. 20**, on `W^{k,2}(ℝ, dx₀)`: `∂ʲ e^{Δ₀/2} F₀ = e^{Δ₀/2} Fⱼ`, `j ≤ k`,
for `F₀, …, F_k ∈ L²` with `F_{j+1}` the weak derivative of `Fⱼ`. -/
theorem lemma_6_6_iterate {F : ℕ → ℝ → ℝ} {k : ℕ}
    (hw : ∀ j < k, IsWeakDeriv (F j) (F (j + 1))) (hL : ∀ j ≤ k, MemLp (F j) 2 volume) {j : ℕ}
    (hj : j ≤ k) : iteratedDeriv j (heatSemigroup (F 0)) = heatSemigroup (F j) :=
  iteratedDeriv_heatSemigroup_of_isWeakDeriv hw hL hj

/-- **[DDG23, Theorem 6.7], p. 20**, odd `m`: on `L²(ℝ, dx₀)`,
`τ_m ∘ S ∘ e^{Δ₀/2} = γ_m GCK ∘ ∂^{m−1} ∘ e^{Δ₀/2}`, near every point of the axis. -/
theorem theorem_6_7 (m : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 volume) (t₀ : ℝ) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) (segalBargmann f)))
      (generalizedCKAnalytic fun t =>
        (fueterSceConst m * iteratedDeriv (2 * m) (heatSemigroup f) t) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) :=
  eqOn_smoothCKLaplacian_iterate_segalBargmann m hf t₀

/-- **[DDG23, Theorem 6.7], p. 20**, odd `m`: on `W^{m−1,2}(ℝ, dx₀)`,
`τ_m ∘ S ∘ e^{Δ₀/2} = γ_m U_a ∘ ∂^{m−1} = γ_m Ř ∘ U_s ∘ ∂^{m−1}`, near every point of the axis. -/
theorem theorem_6_7_sobolev (m : ℕ) {F : ℕ → ℝ → ℝ}
    (hw : ∀ j < 2 * m, IsWeakDeriv (F j) (F (j + 1))) (hL : ∀ j ≤ 2 * m, MemLp (F j) 2 volume)
    (t₀ : ℝ) :
    (∃ ε > 0, EqOn (smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) (segalBargmann (F 0))))
      (generalizedCKAnalytic fun t =>
        (fueterSceConst m * heatSemigroup (F (2 * m)) t) •
          euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε))) ∧
    ∃ ε > 0, ∀ p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε),
      euclideanCliffordCoordinateEquiv (2 * m + 1)
          ((smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) (segalBargmann (F 0)))) p) =
        (fueterSceConst m / (sphereMeasure (2 * m + 1)).real Set.univ) •
          euclideanCliffordCoordinateEquiv (2 * m + 1)
            (sliceRadon (sliceExtension (segalBargmann (F (2 * m)))) p) :=
  ⟨eqOn_smoothCKLaplacian_iterate_segalBargmann_of_isWeakDeriv m hw hL t₀,
    eqOn_smoothCKLaplacian_iterate_segalBargmann_sliceRadon_of_isWeakDeriv m hw hL t₀⟩

/-- **[DDG23, Theorem 6.7], p. 20**, every dimension `m`: on `L²(ℝ, dx₀)`,
`τ_m ∘ S ∘ e^{Δ₀/2} = γ_m GCK ∘ ∂^{m−1} ∘ e^{Δ₀/2}`, `τ_m[U f]` the series over the Taylor
coefficients of `U f` at `0`, near every axis point `t₀ ≠ 0`. -/
theorem theorem_6_7_every_dimension {n : ℕ} (hn : n ≠ 0) {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (segalBargmannCoeff f ℓ • fueterSceQianPow n ℓ p))
        (euclideanCliffordCoordinateEquiv n ((qianLambda n / (n - 1).factorial) •
          generalizedCKAnalytic
            (deriv^[n - 1] fun s => heatSemigroup f s • euclideanCliffordCoordinateEquiv n 1) p)) :=
  hasSum_fueterSceQianPow_segalBargmann hn hf ht₀

/-- **[DDG23, Theorem 6.7], p. 20**, every dimension `m`: on `W^{m−1,2}(ℝ, dx₀)`,
`τ_m ∘ S ∘ e^{Δ₀/2} = γ_m U_a ∘ ∂^{m−1} = γ_m Ř ∘ U_s ∘ ∂^{m−1}`, the first near every axis point
`t₀ ≠ 0`, the second near every point of the axis. -/
theorem theorem_6_7_sobolev_every_dimension {n : ℕ} (hn : n ≠ 0) {F : ℕ → ℝ → ℝ}
    (hw : ∀ j < n - 1, IsWeakDeriv (F j) (F (j + 1))) (hL : ∀ j ≤ n - 1, MemLp (F j) 2 volume)
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    (∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (segalBargmannCoeff (F 0) ℓ • fueterSceQianPow n ℓ p))
        (euclideanCliffordCoordinateEquiv n ((qianLambda n / (n - 1).factorial) •
          generalizedCKAnalytic
            (fun s => heatSemigroup (F (n - 1)) s • euclideanCliffordCoordinateEquiv n 1) p))) ∧
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff (segalBargmann (F 0)) c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        ((qianLambda n / (n - 1).factorial / (sphereMeasure n).real Set.univ) •
          euclideanCliffordCoordinateEquiv n
            (sliceRadon (sliceExtension (segalBargmann (F (n - 1)))) p)) :=
  ⟨hasSum_fueterSceQianPow_segalBargmann_of_isWeakDeriv hn hw hL ht₀,
    exists_hasSum_fueterSceQianPow_segalBargmann_sliceRadon hn hw hL t₀⟩

end CliffordAnalysis.DDG23

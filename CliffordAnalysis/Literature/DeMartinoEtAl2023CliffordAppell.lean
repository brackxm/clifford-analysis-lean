/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PolyanalyticAppellSeries
public import CliffordAnalysis.GeneralizedPower.AppellFockHardy
public import CliffordAnalysis.GeneralizedPower.FueterSceInverseGlobal

/-!
# [DDG23b]: The Fueter–Sce mapping and the Clifford–Appell polynomials

A. De Martino, K. Diki and A. Guzmán Adán, "The Fueter–Sce mapping and the Clifford–Appell
polynomials," *Proc. Edinburgh Math. Soc.* 66(3) (2023), 642–688,
doi:10.1017/s0013091523000329, read in the preprint arXiv:2305.06998v1 (33 pages); the pages
cited are the preprint's.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library. The setting is that of [DDG23] (`Literature/DeMartinoEtAl2023FueterSceQian.lean`):
`R_n`-valued functions of `x = x₀ + x` on `ℝ^{n+1}`, `ℝ × EuclideanPoint n` here, with values in
`EuclideanCliffordAlgebra n`; for odd `n` the paper's `n` is `2m + 1` and
`Δ^{(n−1)/2}_{ℝ^{n+1}} = smoothCKLaplacian^[m]`. The paravector is `ckParavector p` and its
conjugate `ckParavectorConj p`; the Clifford–Appell polynomial `P_k^n(x)` of (3.1) is
`ckRealize n (ckAppellPolynomial n k) p`; `|a|` is `cliffordAbs a` and `|x|` is `ckNorm p`;
`γₙ = (−1)^{(n−1)/2} 2^{n−1}/(n−1)! Γ((n+1)/2)²` is `fueterSceConst m` (`fueterSceConst_eq_Gamma`);
`GCK[f₀]` is `generalizedCKAnalytic f₀`, `f₀` read in the coordinates
`𝔈 = euclideanCliffordCoordinateEquiv`; a slice power series `∑ₖ xᵏ αₖ` is
`sliceSeries 0 α (ckParavector p)` and a Clifford–Appell series `∑ₖ P_k(x) αₖ` is
`generalizedCKSeries 0 α p`; the slice elementary functions `eˣ, sinh x, …` of Definition 3.6 are
`sliceExtension Complex.exp`, … and the monogenic ones of Definition 3.7 are `monogenicExp m`, …;
`⊙_GCK` and `^{−⊙}` (Definitions 3.13–3.14) are `gckProduct` and `gckInverse`; the inner product
and norm of `HM(Ω_b)` (Definition 4.1) are `appellInner b` and `appellNorm b` on coefficient
sequences, `HS(Ω_c)` alike with the weight `c`; `bₖ` of (4.5) is `fueterSceWeight m c` and `βₖ`
of (4.6) is `fueterSceCoeff m α`.

Where the formal statement departs from the paper:

* Theorem 2.4 is stated in the direction the paper states (a function of the form
  `α + Iβ` with the Cauchy–Riemann system is slice monogenic; the even–odd conditions are not
  needed for it); the converse is [DDG23, Theorem 2.4]; Theorem 2.6 needs `n ≥ 1`, its ball being
  in an open set on which `f` is slice monogenic; Theorem 2.8 as in [DDG23, Theorem 2.6], with
  `A(Ω₁)` the restrictions of intrinsic holomorphic functions, as the paper defines it;
  Theorems 2.11, 2.15 and Remark 2.16 near every point of the axis, as in [DDG23];
* Theorem 3.5 has its Taylor coefficients on the right, `P_k(x) f⁽ᵏ⁾(0)/k!`, `AM(U)` being a right
  module; an axially monogenic function is `∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` with smooth
  `a_S`, `b_S`, as in [DDG23];
* the identities of §3.2 hold on all of `ℝ^{n+1}`, those of Theorem 4.3 on the interior of `Ω_c`,
  where `Δ` acts; the estimate (4.3) is also proved without the factor `2ⁿ`;
* Theorem 3.8 for `SINH` sums from `k = 0`, as its proof and the table on p. 12 do, and for `SIN`,
  `COS` carries the factor `(−1)^{(n−1)/2}` of (3.9); Corollary 4.5 has `|γₙ|` (errata, with the
  printed forms refuted below);
* Theorem 5.3 is also proved without the factor `2^{n/2}`; Theorem 6.3's bound, without it, is
  true as stated; Proposition 5.9 holds as `∂̄/2 ∘ M − M ∘ ∂̄/2 = I` (`proposition_5_9_printed`
  refutes `[M, ∂̄/2] = I`); (6.6) is refuted as printed and Theorem 6.8 uses `backwardShift`, the
  operator `S` applied to `f − f(0)`, with the shift identities on `|x₀| + |x| < 1`, where the
  generalized CK series of a radius-one axis function converges; Example 3 needs `n ≥ 3`;
  Proposition 6.7 for `k = 1` holds off `x₀ = 0`; `τ_{M+1}` is read off the axis, where `V` acts;
  Remark 7.17 is proved on balls about the origin and, through the inverse Fueter–Sce theorem
  of [CPSS14]'s method, on domains vertically convex towards the real axis and on every `Ω_D`
  with `D ∩ {Im z > 0}` simply connected (annuli about a real point among them); as printed, on
  every axially symmetric slice domain, it fails for `n ≥ 3` (errata,
  `remark_7_17_tau_printed`, `remark_7_17_C_printed`): on `D = ℂ ∖ {±i}` the axially monogenic
  `τ(arctan)` is no Fueter–Sce image (`remark_7_17_counterexample`);
* not restated: the complex spaces `H(Ω_c)` of [4] recalled before (4.1), whose Clifford
  counterparts are; (3.11), the CK-product of [9, Prop. 3.7] with constants `c_k` the paper does
  not give; Remark 3.16 and Remark 4.8, which state no new identity.

This file is [DDG23b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set MeasureTheory Finset

open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis.DDG23b

/-! ### §1: introduction -/

/-- **[DDG23b, (1.1)], p. 2**: for odd `n = 2m + 1` and `k > n − 1`,
`Δ^{(n−1)/2} xᵏ = (−1)^{(n−1)/2} 2^{n−1}/(n−1)! Γ((n+1)/2)² k!/(k−n+1)! P^n_{k+1−n}(x)`. -/
theorem equation_1_1 (m k : ℕ) (hk : 2 * m < k) :
    smoothCKLaplacian^[m] (fun p : ℝ × EuclideanPoint (2 * m + 1) => ckParavector p ^ k) =
      fun p => ((-1) ^ m * 2 ^ (2 * m) / ((2 * m).factorial : ℝ) *
          Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 * (k ! / (k - 2 * m) ! : ℝ)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (k - 2 * m)) p := by
  rw [(smoothCKLaplacian_iterate_ckParavector_pow m k).1 hk, fueterSceConst_eq_Gamma]

/-! ### §2: preliminaries -/

/-- **[DDG23b, Theorem 2.4], p. 4**, the representation formula: `f(u + Iv) = α(u, v) + Iβ(u, v)`
with `α`, `β` differentiable and `∂ᵤα − ∂ᵥβ = 0`, `∂ᵥα + ∂ᵤβ = 0` is slice monogenic. -/
theorem theorem_2_4 {n : ℕ} {D : Set ℂ} (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {α β : ℂ → EuclideanCliffordAlgebra n}
    (hα : ∀ z ∈ D, DifferentiableAt ℝ (fun w => euclideanCliffordCoordinateEquiv n (α w)) z)
    (hβ : ∀ z ∈ D, DifferentiableAt ℝ (fun w => euclideanCliffordCoordinateEquiv n (β w)) z)
    (hCR₁ : ∀ z ∈ D, fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (α w)) z 1 -
      fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (β w)) z I = 0)
    (hCR₂ : ∀ z ∈ D, fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (α w)) z I +
      fderiv ℝ (fun w => euclideanCliffordCoordinateEquiv n (β w)) z 1 = 0)
    (hf : ∀ (ω : unitSphere n) (z : ℂ), z ∈ D → f (slicePoint ω z) = α z + sliceUnit ω * β z) :
    IsSliceMonogenicOn f (axialSliceDomain D) :=
  isSliceMonogenicOn_of_eq_add_mul hD hsymm hα hβ hCR₁ hCR₂ hf

/-- **[DDG23b, Remark 2.5], p. 5**: `β(x₀, 0) = 0`, `β` being odd in `v`. -/
theorem remark_2_5 {E : Type*} [AddCommGroup E] [Module ℝ E] {β : ℂ → E}
    (hβ : ∀ z, β (conj z) = -β z) (x₀ : ℝ) : β x₀ = 0 :=
  eq_zero_of_odd hβ x₀

/-- **[DDG23b, Theorem 2.6], p. 5**: a slice monogenic `f` near the ball `B(0, R)` is a power
series `f(x) = ∑ₖ xᵏ aₖ` on it. -/
theorem theorem_2_6 {n : ℕ} (hn : n ≠ 0) {U : Set (ℝ × EuclideanPoint n)}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsSliceMonogenicOn f U) {R : ℝ}
    (hR : 0 < R) (hU : {p | ckNorm p < R} ⊆ U) :
    ∃ a : ℕ → EuclideanCliffordAlgebra n, ∀ p, ckNorm p < R →
      HasSum (fun k => euclideanCliffordCoordinateEquiv n (ckParavector p ^ k * a k))
        (euclideanCliffordCoordinateEquiv n (f p)) :=
  exists_hasSum_of_isSliceMonogenicOn hn hf hR hU

/-- **[DDG23b, Theorem 2.8], p. 5**: `SM(Ω) ≅ H(D) ⊗ R_n`: the slice extension `S_C` maps
intrinsic holomorphic functions to slice monogenic ones and is inverted by the restriction to the
real line, a slice monogenic function is determined by that restriction, and every slice monogenic
function is `∑_A S_C[F_A] e_A` with `F_A` intrinsic holomorphic. -/
theorem theorem_2_8 {n : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D) :
    (∀ F : ℂ → ℂ, (∀ z ∈ D, F (conj z) = conj (F z)) → DifferentiableOn ℂ F D →
      ∀ c : EuclideanCliffordAlgebra n,
        IsSliceMonogenicOn (fun p => sliceExtension F p * c) (axialSliceDomain D) ∧
        ∀ x : ℝ, sliceExtension F (x, (0 : EuclideanPoint n)) = algebraMap ℝ _ (F x).re) ∧
    (∀ f f' : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      IsSliceMonogenicOn f (axialSliceDomain D) → IsSliceMonogenicOn f' (axialSliceDomain D) →
      (∀ x : ℝ, (x : ℂ) ∈ D → f (x, 0) = f' (x, 0)) → EqOn f f' (axialSliceDomain D)) ∧
    ∀ f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      IsSliceMonogenicOn f (axialSliceDomain D) → ∀ ω₀ : unitSphere n,
      ∀ p ∈ axialSliceDomain D,
        f p = ∑ A, sliceExtension (sliceComponent f ω₀ A) p * euclideanCliffordBasis n A :=
  ⟨fun _ hF hFd c => ⟨isSliceMonogenicOn_sliceExtension_mul hD hsymm hF hFd c,
    sliceExtension_ofReal _⟩, fun _ _ hf hf' heq => eqOn_of_isSliceMonogenicOn hD hc hsymm hx₀ hf
    hf' heq, fun _ hf ω₀ _ hp => eq_sum_sliceExtension_sliceComponent hD hc hsymm hx₀ hf ω₀ hp⟩

/-- **[DDG23b, (2.2)], p. 5**: `S = exp(x∂_{x₀})`, `S[f₀](x) = ∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/j!`, for `f₀` the
restriction of `F` intrinsic holomorphic on a disc of radius `R` about `x₀` and `|x| < R`. -/
theorem equation_2_2 {n : ℕ} {F : ℂ → ℂ} {p : ℝ × EuclideanPoint n} {R : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball (p.1 : ℂ) R))
    (hF : ∀ z ∈ Metric.ball (p.1 : ℂ) R, F (conj z) = conj (F z)) (hp : euclideanNorm p.2 < R)
    (η₀ : unitSphere n) :
    HasSum (fun j => euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ j *
          algebraMap ℝ _ ((j.factorial : ℝ)⁻¹ * (iteratedDeriv j F p.1).re)))
      (euclideanCliffordCoordinateEquiv n (sliceExtension F p)) :=
  hasSum_sliceExtension hf hF hp η₀

/-- **[DDG23b, Theorem 2.11], p. 6**: the generalized CK extension of a real-analytic `f₀` on `Ω₁`
converges on a neighbourhood of `Ω₁`, is monogenic there, is given by the Bessel formula (2.3), and
restricts to `f₀` on the real line. -/
theorem theorem_2_11 {n : ℕ} (hn : n ≠ 0) {f₀ : ℝ → EuclideanCliffordCoordinates n}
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

/-- **[DDG23b, Theorem 2.11], p. 6**, the isomorphism `GCK : A(Ω₁) ⊗ R_n → AM(Ω)` with the
restriction as its inverse: an axially monogenic function is real-analytic on the real line and is
`GCK` of its restriction there. -/
theorem theorem_2_11_isomorphism {n : ℕ} (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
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

/-- **[DDG23b, Theorem 2.12], p. 7**, the Fueter–Sce mapping theorem, odd `n = 2m + 1`:
`Δ^{(n−1)/2}[α(x₀, r) + ωβ(x₀, r)]` is axially monogenic on `Ω = D × S^{n−1}`, for `α + iβ`
intrinsic holomorphic on `D`. -/
theorem theorem_2_12 (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (axialDomain (2 * m + 1) (holDomain D)) :=
  smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m hD hf hint

/-- **[DDG23b, Theorem 2.13], p. 7**, the Fueter–Sce mapping theorem on `S[A(Ω₁) ⊗ R_n]`: for `f`
slice monogenic on the axially symmetric slice domain `Ω`, `Δ^{(n−1)/2} f` is axially monogenic
on `Ω`, `∑_A (A_A(x₀, |x|²) + x B_A(x₀, |x|²)) e_A`. -/
theorem theorem_2_13 (m : ℕ)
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

/-- **[DDG23b, Remark 2.14], p. 7**: Qian's Fueter–Sce theorem in every dimension `n`: for `f`
intrinsic holomorphic, `τₙ[f(x₀ + x)]` is monogenic near every real point of `D`. -/
theorem remark_2_14 {n : ℕ} (hn : n ≠ 0) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ ((t₀, 0) : ℝ × EuclideanPoint n) ∈ U ∧
      SmoothCKMonogenicOnNhd (fun p => (euclideanCliffordCoordinateEquiv n).symm
        (∑' ℓ, euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))) U :=
  let ⟨c, U, hU, hU0, hm, _⟩ := exists_smoothCKMonogenicOnNhd_fueterSceQian_holomorphic hn hD hf hint ht₀
  ⟨c, U, hU, hU0, hm⟩

/-- **[DDG23b, Theorem 2.15, (2.4)], p. 7**: for odd `n = 2m + 1` and `f` intrinsic holomorphic,
`Δ^{(n−1)/2} f(x₀ + x) = γₙ GCK[f^{(n−1)}(x₀)]`,
`γₙ = (−1)^{(n−1)/2} 2^{n−1}/(n − 1)! Γ((n + 1)/2)²`, near every real point of `D`. -/
theorem theorem_2_15 (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (generalizedCKAnalytic fun t => ((-1) ^ m * 2 ^ (2 * m) / ((2 * m).factorial : ℝ) *
          Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 * (iteratedDeriv (2 * m) f t).re) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  rw [← fueterSceConst_eq_Gamma]
  exact eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m hD hf hint ht₀

/-- **[DDG23b, Theorem 2.15, diagram (2.5)], p. 7**: `Δ^{(n−1)/2} ∘ S = GCK ∘ γₙ ∂^{n−1}` on
`A(Ω₁) ⊗ R_n`: for `f` slice monogenic on `Ω`, near every point of `D ∩ ℝ`,
`Δᵐ f = GCK[γₙ f₀⁽ⁿ⁻¹⁾]`, `f₀ = f|_ℝ` in coordinates. -/
theorem equation_2_5 (m : ℕ)
    {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] f)
      (generalizedCKAnalytic fun t => fueterSceConst m • fun A =>
        iteratedDeriv (2 * m) (fun s => euclideanCliffordCoordinateEquiv (2 * m + 1) (f (s, 0)) A) t)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) :=
  eqOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn_generalizedCK m hD hc hsymm hx₀ hf ht₀

/-- **[DDG23b, Remark 2.16], p. 7**: Theorem 2.15 in every dimension `n` [DDG23, Theorem 4.7]:
`τₙ[f(x₀ + x)] = λₙ/(n − 1)! GCK[f^{(n−1)}(x₀)]` near every real point of `D`, `τₙ[f]` the series
of `τₙ` over a Taylor expansion of `f` about a real `c`. -/
theorem remark_2_16 {n : ℕ} (hn : n ≠ 0) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => euclideanCliffordCoordinateEquiv n
          (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        (euclideanCliffordCoordinateEquiv n ((qianLambda n / (n - 1)!) • generalizedCKAnalytic
          (deriv^[n - 1] fun s => (f s).re •
            euclideanCliffordCoordinateEquiv n (1 : EuclideanCliffordAlgebra n)) p)) :=
  exists_hasSum_fueterSceQianPow_holomorphic hn hD hf hint ht₀

/-! ### §3.1: the Clifford–Appell polynomials -/

/-- **[DDG23b, (3.1)–(3.2)], p. 7**: `P_k^n(x) = ∑_s T_s^k(n) x^{k−s} x̄ˢ`,
`T_s^k(n) = (k choose s) ((n+1)/2)_{k−s} ((n−1)/2)_s/(n)_k` (`appellPochhammerCoeff`). -/
theorem equation_3_1 {n : ℕ} (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckAppellPolynomial n k) p = ∑ j ∈ range (k + 1),
      appellPochhammerCoeff n k j • (ckParavector p ^ (k - j) * ckParavectorConj p ^ j) :=
  ckRealize_ckAppellPolynomial_eq_sum hn k p

/-- **[DDG23b, (3.3)], p. 8**: `∑_s T_s^k(n) = 1`. -/
theorem equation_3_3 {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    ∑ j ∈ range (k + 1), appellPochhammerCoeff n k j = 1 :=
  sum_appellPochhammerCoeff hn k

/-- **[DDG23b, (3.4)], p. 8**: the Appell property `½ ∂̄ P_{k+1} = (k + 1) P_k`. -/
theorem equation_3_4 {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (fun p => (1 / 2 : ℝ) • smoothCKConjugateDirac (ckRealize n (ckAppellPolynomial n (k + 1))) p) =
      fun p => ((k : ℝ) + 1) • ckRealize n (ckAppellPolynomial n k) p :=
  smoothCKConjugateDirac_ckAppellPolynomial hn k

/-- **[DDG23b, p. 8]**: the Clifford–Appell polynomials are (axially) monogenic on `ℝ^{n+1}`. -/
theorem appell_monogenic {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    SmoothCKMonogenicOnNhd (ckRealize n (ckAppellPolynomial n k)) Set.univ :=
  (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
    (mem_ckMonogenicSubmodule.2 (ckDirac_ckAppellPolynomial hn k))

/-- **[DDG23b, p. 8, and (3.5)]**: `P_k^n(x₀ + 0) = x₀ᵏ`, so `P_k^n = GCK[x₀ᵏ]`. -/
theorem equation_3_5 {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (∀ t : ℝ, ckRealize n (ckAppellPolynomial n k) (t, 0) = t ^ k • 1) ∧
      ∀ p, generalizedCKAnalytic (fun t => t ^ k • euclideanCliffordCoordinateEquiv n 1) p =
        ckRealize n (ckAppellPolynomial n k) p :=
  ⟨ckRealize_ckAppellPolynomial_axis k, generalizedCKAnalytic_pow_smul_one hn k⟩

/-- **[DDG23b, Theorem 3.1, (3.6)], p. 8**: `Δ^{(n−1)/2} x^{n+k−1} = γₙ (n+k−1)!/k! P_k^n(x)`. -/
theorem theorem_3_1 (m k : ℕ) :
    smoothCKLaplacian^[m] (fun p : ℝ × EuclideanPoint (2 * m + 1) => ckParavector p ^ (2 * m + k)) =
      fun p => ((-1) ^ m * 2 ^ (2 * m) / ((2 * m).factorial : ℝ) *
          Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 * ((2 * m + k) ! / k ! : ℝ)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) k) p :=
  smoothCKLaplacian_iterate_ckParavector_pow_add m k

/-- **[DDG23b, Remark 3.2], p. 8**, `n = 3`: `Δ_{ℝ⁴} x^{k+2} = −2(k + 2)(k + 1) P³_k(x)`. -/
theorem remark_3_2 (k : ℕ) :
    smoothCKLaplacian (fun p : ℝ × EuclideanPoint 3 => ckParavector p ^ (k + 2)) =
      fun p => (-2 * ((k : ℝ) + 2) * ((k : ℝ) + 1)) • ckRealize 3 (ckAppellPolynomial 3 k) p :=
  smoothCKLaplacian_ckParavector_pow_add_two k

/-- **[DDG23b, Corollary 3.3], p. 8**: `Δ^{(n−1)/2} xʲ` is `γₙ j!/(j−n+1)! P_{j+1−n}` for
`j > n − 1`, `γₙ (n − 1)!` for `j = n − 1` and `0` for `j < n − 1`. -/
theorem corollary_3_3 (m j : ℕ) :
    (2 * m < j → smoothCKLaplacian^[m] (fun p : ℝ × EuclideanPoint (2 * m + 1) =>
        ckParavector p ^ j) = fun p => (fueterSceConst m * (j ! / (j - 2 * m) ! : ℝ)) •
          ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (j - 2 * m)) p) ∧
    (j = 2 * m → smoothCKLaplacian^[m] (fun p : ℝ × EuclideanPoint (2 * m + 1) =>
        ckParavector p ^ j) = fun _ => (fueterSceConst m * ((2 * m) ! : ℝ)) • 1) ∧
    (j < 2 * m → smoothCKLaplacian^[m] (fun p : ℝ × EuclideanPoint (2 * m + 1) =>
        ckParavector p ^ j) = 0) :=
  smoothCKLaplacian_iterate_ckParavector_pow m j

/-! ### §3.2: elementary functions -/

/-- **[DDG23b, Theorem 3.4], p. 9**: a monogenic `f` near the origin is
`∑ₖ ∑_{|k| = k} P_k(x) a_k` near the origin, `P_k = CK[x^k]` the Fueter polynomials. -/
theorem theorem_3_4 {n : ℕ} (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) (h0 : (0 : ℝ × EuclideanPoint n) ∈ Ω) :
    ∃ a : (k : ℕ) → HomogeneousExponent n k → EuclideanCliffordAlgebra n,
      ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanPoint n), HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (ckRealize n (∑ α : HomogeneousExponent n k, ckRightMul (a k α) (ckFueterPolynomial α.1)) q))
        (euclideanCliffordCoordinateEquiv n (F q)) :=
  exists_hasSum_ckFueterPolynomial hn hΩ hF h0

/-- **[DDG23b, Theorem 3.5], p. 9**: an axially monogenic `f` near the origin is
`f(x) = ∑ₖ P_k^n(x) f⁽ᵏ⁾(0)/k!` near the origin. -/
theorem theorem_3_5 {n : ℕ} (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b S) U)
    (hG : SmoothCKMonogenicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ U) :
    ∃ ε > 0, ∀ p, ckNorm p < ε → HasSum (fun k => euclideanCliffordCoordinateEquiv n
      (ckRealize n (ckAppellPolynomial n k) p * ((k ! : ℝ)⁻¹ •
        (euclideanCliffordCoordinateEquiv n).symm (iteratedDeriv k (fun t =>
          euclideanCliffordCoordinateEquiv n (∑ S, smoothAxial n (a S) (b S) (t, 0) *
            euclideanCliffordBasis n S)) 0))))
      (euclideanCliffordCoordinateEquiv n (∑ S, smoothAxial n (a S) (b S) p *
        euclideanCliffordBasis n S)) :=
  exists_hasSum_ckAppellPolynomial_of_axial hn hU ha hb hG h0

/-- **[DDG23b, Definition 3.6], p. 10**: `eˣ = ∑ₖ xᵏ/k!`. -/
theorem definition_3_6_exp (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((k ! : ℝ)⁻¹ • ckParavector p ^ k))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.exp p)) :=
  hasSum_sliceExtension_exp m p

/-- **[DDG23b, Definition 3.6], p. 10**: `sinh(x) = ∑ₖ x^{2k+1}/(2k + 1)!`. -/
theorem definition_3_6_sinh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        (((2 * k + 1) ! : ℝ)⁻¹ • ckParavector p ^ (2 * k + 1)))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.sinh p)) :=
  hasSum_sliceExtension_sinh m p

/-- **[DDG23b, Definition 3.6], p. 10**: `cosh(x) = ∑ₖ x^{2k}/(2k)!`. -/
theorem definition_3_6_cosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        (((2 * k) ! : ℝ)⁻¹ • ckParavector p ^ (2 * k)))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.cosh p)) :=
  hasSum_sliceExtension_cosh m p

/-- **[DDG23b, Definition 3.6], p. 10**: `sin(x) = ∑ₖ (−1)ᵏ x^{2k+1}/(2k + 1)!`. -/
theorem definition_3_6_sin (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        (((-1) ^ k / (2 * k + 1) ! : ℝ) • ckParavector p ^ (2 * k + 1)))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.sin p)) :=
  hasSum_sliceExtension_sin m p

/-- **[DDG23b, Definition 3.6], p. 10**: `cos(x) = ∑ₖ (−1)ᵏ x^{2k}/(2k)!`. -/
theorem definition_3_6_cos (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        (((-1) ^ k / (2 * k) ! : ℝ) • ckParavector p ^ (2 * k)))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (sliceExtension Complex.cos p)) :=
  hasSum_sliceExtension_cos m p

/-- **[DDG23b, (3.8)], p. 10**: `Δ^{(n−1)/2}(eˣ) = γₙ GCK[e^{x₀}]` on `ℝ^{n+1}`. -/
theorem equation_3_8 (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicExp m p = fueterSceConst m • generalizedCKAnalytic
      (fun t => Real.exp t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p :=
  monogenicExp_eq_generalizedCKAnalytic m p

/-- **[DDG23b, (3.9)], p. 10**: `Δ^{(n−1)/2}(sinh x) = γₙ GCK[sinh x₀]`. -/
theorem equation_3_9_sinh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicSinh m p = fueterSceConst m • generalizedCKAnalytic
      (fun t => Real.sinh t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p :=
  monogenicSinh_eq_generalizedCKAnalytic m p

/-- **[DDG23b, (3.9)], p. 10**: `Δ^{(n−1)/2}(cosh x) = γₙ GCK[cosh x₀]`. -/
theorem equation_3_9_cosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicCosh m p = fueterSceConst m • generalizedCKAnalytic
      (fun t => Real.cosh t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p :=
  monogenicCosh_eq_generalizedCKAnalytic m p

/-- **[DDG23b, (3.9)], p. 10**: `Δ^{(n−1)/2}(cos x) = γₙ (−1)^{(n−1)/2} GCK[cos x₀]`. -/
theorem equation_3_9_cos (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicCos m p = (fueterSceConst m * (-1) ^ m) • generalizedCKAnalytic
      (fun t => Real.cos t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p :=
  monogenicCos_eq_generalizedCKAnalytic m p

/-- **[DDG23b, (3.9)], p. 10**: `Δ^{(n−1)/2}(sin x) = γₙ (−1)^{(n−1)/2} GCK[sin x₀]`. -/
theorem equation_3_9_sin (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicSin m p = (fueterSceConst m * (-1) ^ m) • generalizedCKAnalytic
      (fun t => Real.sin t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p :=
  monogenicSin_eq_generalizedCKAnalytic m p

/-- **[DDG23b, Theorem 3.8], p. 10**: `EXP(x) = γₙ ∑ₖ P_k^n(x)/k!`. -/
theorem theorem_3_8_exp (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) ((fueterSceConst m / k !) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) k) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicExp m p)) :=
  hasSum_monogenicExp m p

/-- **[DDG23b, Theorem 3.8], p. 10**, from `k = 0` (table p. 12): `SINH(x) = γₙ ∑ₖ
P_{2k+1}^n(x)/(2k + 1)!`. -/
theorem theorem_3_8_sinh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((fueterSceConst m / (2 * k + 1) !) •
          ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k + 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicSinh m p)) :=
  hasSum_monogenicSinh m p

/-- **[DDG23b, Theorem 3.8], p. 10**, as printed: the series for `SINH` from `k = 1` is not
`SINH(x)`. -/
theorem theorem_3_8_sinh_printed (m : ℕ) :
    ¬ ∀ p : ℝ × EuclideanPoint (2 * m + 1), HasSum (fun k => euclideanCliffordCoordinateEquiv
      (2 * m + 1) ((fueterSceConst m / (2 * (k + 1) + 1) !) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * (k + 1) + 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicSinh m p)) :=
  hasSum_monogenicSinh_printed m

/-- **[DDG23b, Theorem 3.8], p. 11**: `COSH(x) = γₙ ∑ₖ P_{2k}^n(x)/(2k)!`. -/
theorem theorem_3_8_cosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((fueterSceConst m / (2 * k) !) •
          ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicCosh m p)) :=
  hasSum_monogenicCosh m p

/-- **[DDG23b, Theorem 3.8], p. 11**, with the factor `(−1)^{(n−1)/2}` of (3.9):
`COS(x) = γₙ (−1)^{(n−1)/2} ∑ₖ (−1)ᵏ P_{2k}^n(x)/(2k)!`. -/
theorem theorem_3_8_cos (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((fueterSceConst m * (-1) ^ m * ((-1) ^ k / (2 * k) !)) •
          ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicCos m p)) :=
  hasSum_monogenicCos m p

/-- **[DDG23b, Theorem 3.8], p. 11**, as printed: `γₙ ∑ₖ (−1)ᵏ P_{2k}^n(x)/(2k)!` is not
`COS(x)` (for `n = 3`). -/
theorem theorem_3_8_cos_printed :
    ¬ ∀ (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)), HasSum (fun k =>
      euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((fueterSceConst m * ((-1) ^ k / (2 * k) !)) •
          ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicCos m p)) :=
  hasSum_monogenicCos_printed

/-- **[DDG23b, Theorem 3.8], p. 11**, with the factor `(−1)^{(n−1)/2}` of (3.9):
`SIN(x) = γₙ (−1)^{(n−1)/2} ∑ₖ (−1)ᵏ P_{2k+1}^n(x)/(2k + 1)!`. -/
theorem theorem_3_8_sin (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((fueterSceConst m * (-1) ^ m * ((-1) ^ k / (2 * k + 1) !)) •
          ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k + 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicSin m p)) :=
  hasSum_monogenicSin m p

/-- **[DDG23b, Theorem 3.8], p. 11**, as printed: `γₙ ∑ₖ (−1)ᵏ P_{2k+1}^n(x)/(2k + 1)!` is not
`SIN(x)` (for `n = 3`). -/
theorem theorem_3_8_sin_printed :
    ¬ ∀ (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)), HasSum (fun k =>
      euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((fueterSceConst m * ((-1) ^ k / (2 * k + 1) !)) •
          ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (2 * k + 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (monogenicSin m p)) :=
  hasSum_monogenicSin_printed

/-- **[DDG23b, Proposition 3.9], p. 11**: `∂̄ EXP = 2 EXP`. -/
theorem proposition_3_9_exp (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicExp m) p = (2 : ℝ) • monogenicExp m p :=
  smoothCKConjugateDirac_monogenicExp m p

/-- **[DDG23b, Proposition 3.9], p. 11**: `∂̄ SINH = 2 COSH`. -/
theorem proposition_3_9_sinh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicSinh m) p = (2 : ℝ) • monogenicCosh m p :=
  smoothCKConjugateDirac_monogenicSinh m p

/-- **[DDG23b, Proposition 3.9], p. 11**: `∂̄ COSH = 2 SINH`. -/
theorem proposition_3_9_cosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicCosh m) p = (2 : ℝ) • monogenicSinh m p :=
  smoothCKConjugateDirac_monogenicCosh m p

/-- **[DDG23b, Proposition 3.9], p. 11**: `∂̄ SIN = 2 COS`. -/
theorem proposition_3_9_sin (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicSin m) p = (2 : ℝ) • monogenicCos m p :=
  smoothCKConjugateDirac_monogenicSin m p

/-- **[DDG23b, Proposition 3.9], p. 11**: `∂̄ COS = −2 SIN`. -/
theorem proposition_3_9_cos (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    smoothCKConjugateDirac (monogenicCos m) p = (-2 : ℝ) • monogenicSin m p :=
  smoothCKConjugateDirac_monogenicCos m p

/-- **[DDG23b, Remark 3.10], p. 11**: `∂̄ EXP(x) = 2γₙ ∑ₖ k P_{k−1}^n(x)/k!`. -/
theorem remark_3_10 (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((2 * fueterSceConst m * k / k !) •
          ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (k - 1)) p))
      (euclideanCliffordCoordinateEquiv (2 * m + 1) (smoothCKConjugateDirac (monogenicExp m) p)) :=
  hasSum_smoothCKConjugateDirac_monogenicExp m p

/-- **[DDG23b, (3.10)], p. 12**: `|P_k^n(x)| ≤ |x|ᵏ`. -/
theorem equation_3_10 {n : ℕ} (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    cliffordAbs (ckRealize n (ckAppellPolynomial n k) p) ≤ ckNorm p ^ k :=
  cliffordAbs_ckAppellPolynomial_le hn k p

/-- **[DDG23b, Proposition 3.11], p. 11**: `|EXP(x)| ≤ |γₙ| e^{|x|}`. -/
theorem proposition_3_11_exp (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicExp m p) ≤ |fueterSceConst m| * Real.exp (ckNorm p) :=
  cliffordAbs_monogenicExp_le m p

/-- **[DDG23b, Proposition 3.11], p. 12**: `|SINH(x)| ≤ |γₙ| sinh(|x|)`. -/
theorem proposition_3_11_sinh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicSinh m p) ≤ |fueterSceConst m| * Real.sinh (ckNorm p) :=
  cliffordAbs_monogenicSinh_le m p

/-- **[DDG23b, Proposition 3.11], p. 12**: `|COSH(x)| ≤ |γₙ| cosh(|x|)`. -/
theorem proposition_3_11_cosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicCosh m p) ≤ |fueterSceConst m| * Real.cosh (ckNorm p) :=
  cliffordAbs_monogenicCosh_le m p

/-- **[DDG23b, Proposition 3.11], p. 12**: `|SIN(x)| ≤ |γₙ| sinh(|x|)`. -/
theorem proposition_3_11_sin (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicSin m p) ≤ |fueterSceConst m| * Real.sinh (ckNorm p) :=
  cliffordAbs_monogenicSin_le m p

/-- **[DDG23b, Proposition 3.11], p. 12**: `|COS(x)| ≤ |γₙ| cosh(|x|)`. -/
theorem proposition_3_11_cos (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    cliffordAbs (monogenicCos m p) ≤ |fueterSceConst m| * Real.cosh (ckNorm p) :=
  cliffordAbs_monogenicCos_le m p

/-- **[DDG23b, Proposition 3.12], p. 12**: `COSH(x) = (EXP(x) + EXP(−x))/2`. -/
theorem proposition_3_12_cosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicCosh m p = (1 / 2 : ℝ) • (monogenicExp m p + monogenicExp m (-p)) :=
  monogenicCosh_eq m p

/-- **[DDG23b, Proposition 3.12], p. 12**: `SINH(x) = (EXP(x) − EXP(−x))/2`. -/
theorem proposition_3_12_sinh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    monogenicSinh m p = (1 / 2 : ℝ) • (monogenicExp m p - monogenicExp m (-p)) :=
  monogenicSinh_eq m p

/-- **[DDG23b, Lemma 3.15], p. 13**: `COS ⊙_GCK COS + SIN ⊙_GCK SIN = γₙ²`. -/
theorem lemma_3_15_cos (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    gckProduct (monogenicCos m) (monogenicCos m) p + gckProduct (monogenicSin m) (monogenicSin m) p =
      fueterSceConst m ^ 2 • 1 :=
  gckProduct_monogenicCos_add_gckProduct_monogenicSin m p

/-- **[DDG23b, Lemma 3.15], p. 13**: `COSH ⊙_GCK COSH − SINH ⊙_GCK SINH = γₙ²`. -/
theorem lemma_3_15_cosh (m : ℕ) (p : ℝ × EuclideanPoint (2 * m + 1)) :
    gckProduct (monogenicCosh m) (monogenicCosh m) p -
        gckProduct (monogenicSinh m) (monogenicSinh m) p = fueterSceConst m ^ 2 • 1 :=
  gckProduct_monogenicCosh_sub_gckProduct_monogenicSinh m p

/-! ### §4: the range and the kernel of the Fueter–Sce map -/

/-- **[DDG23b, (4.1)], p. 14**: a function of `HS(Ω_c)` converges absolutely on `Ω_c`:
`∑ₖ |x|ᵏ |αₖ| < ∞` when `∑ₖ cₖ |αₖ|² < ∞` and `∑ₖ |x|^{2k}/cₖ < ∞`. -/
theorem equation_4_1 {n : ℕ} {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => c k * cliffordAbs (α k) ^ 2) {p : ℝ × EuclideanPoint n}
    (hp : Summable fun k => ckNorm p ^ (2 * k) / c k) :
    Summable fun k => ckNorm p ^ k * cliffordAbs (α k) :=
  summable_pow_mul_cliffordAbs hc hα (ckNorm_nonneg p) hp

/-- **[DDG23b, Theorem 4.2, (4.3)], p. 15**: the evaluation on `HM(Ω_b)` is bounded,
`|f(x)| ≤ (2ⁿ ∑ₖ |x|^{2k}/bₖ)^{1/2} ‖f‖` on `Ω_b`. -/
theorem theorem_4_2 {n : ℕ} (hn : n ≠ 0) {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    {α : ℕ → EuclideanCliffordAlgebra n} (hα : Summable fun k => b k * cliffordAbs (α k) ^ 2)
    {p : ℝ × EuclideanPoint n} (hp : Summable fun k => ckNorm p ^ (2 * k) / b k) :
    cliffordAbs (generalizedCKSeries 0 α p) ≤
      √(2 ^ n * ∑' k, ckNorm p ^ (2 * k) / b k) * appellNorm b α :=
  cliffordAbs_generalizedCKSeries_le_two_pow_appellNorm hn hb hα hp

/-- **[DDG23b, Theorem 4.2, (4.4)], p. 15**: the reproducing kernel
`K_b(x, y) = ∑ₖ P_k^n(x) P̄_k^n(y)/bₖ` converges on `Ω_b × Ω_b`. -/
theorem theorem_4_2_kernel {n : ℕ} (hn : n ≠ 0) {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    {x y : ℝ × EuclideanPoint n} (hx : Summable fun k => ckNorm x ^ (2 * k) / b k)
    (hy : Summable fun k => ckNorm y ^ (2 * k) / b k) :
    Summable fun k => euclideanCliffordCoordinateEquiv n
      (ckRealize n (ckAppellPolynomial n k) x * appellKernelCoeff b y k) :=
  summable_appellKernel hn hb hx hy

/-- **[DDG23b, Theorem 4.2], p. 15**: `K_y ∈ HM(Ω_b)` and `⟨K_y, f⟩ = f(y)`. -/
theorem theorem_4_2_reproducing {n : ℕ} (hn : n ≠ 0) {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    {α : ℕ → EuclideanCliffordAlgebra n} (hα : Summable fun k => b k * cliffordAbs (α k) ^ 2)
    {y : ℝ × EuclideanPoint n} (hy : Summable fun k => ckNorm y ^ (2 * k) / b k) :
    Summable (fun k => b k * cliffordAbs (appellKernelCoeff b y k) ^ 2) ∧
      appellInner b (appellKernelCoeff b y) α = generalizedCKSeries 0 α y :=
  ⟨summable_appellKernelCoeff hn hb hy, appellInner_appellKernelCoeff hn hb hα hy⟩

/-- **[DDG23b, Theorem 4.3], p. 16**: `Δ^{(n−1)/2} HS(Ω_c) ⊂ HM(Ω_b)`: for `f = ∑ₖ xᵏ αₖ ∈ HS(Ω_c)`,
`c₀ = 1`, `c` non-decreasing, `Δ^{(n−1)/2} f = ∑ₖ P_k^n βₖ` on the interior of `Ω_c` with `βₖ` of
(4.6), and `∑ₖ bₖ |βₖ|² = γₙ² ∑_{k ≥ n−1} cₖ |αₖ|²`, `bₖ` of (4.5). -/
theorem theorem_4_3 (m : ℕ) {c : ℕ → ℝ} (hc0 : c 0 = 1) (hcm : Monotone c)
    {α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k => c k * cliffordAbs (α k) ^ 2) :
    (∀ p ∈ interior {q : ℝ × EuclideanPoint (2 * m + 1) |
        Summable fun k => ckNorm q ^ (2 * k) / c k},
      smoothCKLaplacian^[m] (fun q => sliceSeries 0 α (ckParavector q)) p =
        generalizedCKSeries 0 (fueterSceCoeff m α) p) ∧
    HasSum (fun k => fueterSceWeight m c k * cliffordAbs (fueterSceCoeff m α k) ^ 2)
      (fueterSceConst m ^ 2 * (∑' k, c k * cliffordAbs (α k) ^ 2 -
        ∑ k ∈ range (2 * m), c k * cliffordAbs (α k) ^ 2)) :=
  ⟨fun _ hp => smoothCKLaplacian_iterate_sliceSeries_of_mem_interior m hc0 hcm hα hp,
    hasSum_fueterSceWeight_mul m hα⟩

/-- **[DDG23b, Theorem 4.3], p. 16**, the norm:
`‖Δ^{(n−1)/2} f‖² = γₙ² (‖f‖² − ∑_{k ≤ n−2} cₖ |f⁽ᵏ⁾(0)|²/(k!)²)`, for `f` with a positive radius
of convergence. -/
theorem theorem_4_3_norm (m : ℕ) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    {α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k => c k * cliffordAbs (α k) ^ 2) {R : ℝ} (hR : 0 < R)
    (hαR : ∀ r, 0 ≤ r → r < R →
      Summable fun k => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (α k)‖ * r ^ k) :
    appellNorm (fueterSceWeight m c) (fueterSceCoeff m α) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm c α ^ 2 - ∑ k ∈ range (2 * m),
        c k * cliffordAbs ((euclideanCliffordCoordinateEquiv (2 * m + 1)).symm (iteratedDeriv k
          (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
            (sliceSeries 0 α (ckParavector ((t, 0) : ℝ × EuclideanPoint (2 * m + 1))))) 0)) ^ 2 /
            (k ! : ℝ) ^ 2) :=
  appellNorm_fueterSceCoeff_sq m hc hα hR hαR

/-- **[DDG23b, Proposition 4.4], p. 17**: the Fueter–Sce map from `HS(Ω_c)` onto `HM(Ω_b)`. -/
theorem proposition_4_4 (m : ℕ) {c : ℕ → ℝ} (hc0 : c 0 = 1) (hcm : Monotone c)
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k => fueterSceWeight m c k * cliffordAbs (β k) ^ 2) :
    ∃ α : ℕ → EuclideanCliffordAlgebra (2 * m + 1),
      Summable (fun k => c k * cliffordAbs (α k) ^ 2) ∧
      ∀ p ∈ interior {q : ℝ × EuclideanPoint (2 * m + 1) |
          Summable fun k => ckNorm q ^ (2 * k) / c k},
        smoothCKLaplacian^[m] (fun q => sliceSeries 0 α (ckParavector q)) p =
          generalizedCKSeries 0 β p :=
  exists_smoothCKLaplacian_iterate_sliceSeries_eq m hc0 hcm hβ

/-- **[DDG23b, Corollary 4.5], p. 18**, with `|γₙ|`: on `HS⁰_c`,
`‖Δ^{(n−1)/2} f‖ = |γₙ| ‖f‖`. -/
theorem corollary_4_5 (m : ℕ) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    {α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k => c k * cliffordAbs (α k) ^ 2) (hα0 : ∀ k < 2 * m, α k = 0) :
    appellNorm (fueterSceWeight m c) (fueterSceCoeff m α) = |fueterSceConst m| * appellNorm c α :=
  appellNorm_fueterSceCoeff m hc hα hα0

/-- **[DDG23b, Corollary 4.5], p. 18**, as printed: `‖Δ^{(n−1)/2} f‖ = γₙ ‖f‖` fails for `n = 3`. -/
theorem corollary_4_5_printed :
    ¬ ∀ (m : ℕ) (c : ℕ → ℝ) (α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)), (∀ k, 0 ≤ c k) →
      Summable (fun k => c k * cliffordAbs (α k) ^ 2) → (∀ k < 2 * m, α k = 0) →
      appellNorm (fueterSceWeight m c) (fueterSceCoeff m α) = fueterSceConst m * appellNorm c α :=
  appellNorm_fueterSceCoeff_printed

/-- **[DDG23b, Corollary 4.5], p. 18**: on `HS⁰_c` the inner product is preserved up to `γₙ²`. -/
theorem corollary_4_5_inner (m : ℕ) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    {α δ : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k => c k * cliffordAbs (α k) ^ 2)
    (hδ : Summable fun k => c k * cliffordAbs (δ k) ^ 2) (hα0 : ∀ k < 2 * m, α k = 0) :
    appellInner (fueterSceWeight m c) (fueterSceCoeff m α) (fueterSceCoeff m δ) =
      fueterSceConst m ^ 2 • appellInner c α δ :=
  appellInner_fueterSceCoeff m hc hα hδ hα0

/-- **[DDG23b, Theorem 4.7], p. 20**: a slice monogenic `f` on an axially symmetric slice domain
`Ω` is in the kernel of `Δ^{(n−1)/2}` exactly when `f(x) = ∑_{k ≤ n−2} xᵏ αₖ` on `Ω`. -/
theorem theorem_4_7 (m : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) :
    (∀ p ∈ axialSliceDomain D, smoothCKLaplacian^[m] f p = 0) ↔
      ∃ α : ℕ → EuclideanCliffordAlgebra (2 * m + 1),
        EqOn f (fun p => ∑ k ∈ range (2 * m), ckParavector p ^ k * α k) (axialSliceDomain D) :=
  smoothCKLaplacian_iterate_eq_zero_iff m hD hc hsymm hx₀ hf

/-! ### §4.1: examples -/

/-- **[DDG23b, Example 1], p. 18**, the Hardy space `cₖ = 1`, `n = 2m + 1`:
`bₖ = (k!)²/((k + n − 1)!)²`, `Ω_b = B`,
`‖Δ^{(n−1)/2} f‖² = γₙ² (‖f‖² − ∑_{k ≤ n−2} |f⁽ᵏ⁾(0)|²/(k!)²)`, and
`Δ^{(n−1)/2} ∑ₖ xᵏ αₖ = ∑ₖ P_k^n(x) βₖ` on `B`. -/
theorem example_1 (m : ℕ) {α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k => cliffordAbs (α k) ^ 2) :
    (∀ k, fueterSceWeight m (fun _ => 1) k = (k ! : ℝ) ^ 2 / ((k + 2 * m) ! : ℝ) ^ 2) ∧
    (∀ p : ℝ × EuclideanPoint (2 * m + 1),
      Summable (fun k => ckNorm p ^ (2 * k) / fueterSceWeight m (fun _ => 1) k) ↔
        ckNorm p < 1) ∧
    appellNorm (fueterSceWeight m (fun _ => 1)) (fueterSceCoeff m α) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm (fun _ => 1) α ^ 2 - ∑ k ∈ range (2 * m),
        cliffordAbs ((euclideanCliffordCoordinateEquiv (2 * m + 1)).symm (iteratedDeriv k
          (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
            (sliceSeries 0 α (ckParavector ((t, 0) : ℝ × EuclideanPoint (2 * m + 1))))) 0)) ^ 2 /
            (k ! : ℝ) ^ 2) ∧
    ∀ p : ℝ × EuclideanPoint (2 * m + 1), ckNorm p < 1 →
      smoothCKLaplacian^[m] (fun q => sliceSeries 0 α (ckParavector q)) p =
        generalizedCKSeries 0 (fueterSceCoeff m α) p :=
  ⟨fueterSceWeight_hardy m, summable_div_fueterSceWeight_hardy_iff m,
    appellNorm_fueterSceCoeff_sq_hardy m hα,
    fun _ hp => smoothCKLaplacian_iterate_sliceSeries_hardy m hα hp⟩

/-- **[DDG23b, Example 2], pp. 18–19**, the Bergman space `cₖ = 1/(k + 1)`, `n = 2m + 1`:
`bₖ = (k!)²/((k + n)! (k + n − 1)!)`, `Ω_b = B`,
`‖Δ^{(n−1)/2} f‖² = γₙ² (‖f‖² − ∑_{k ≤ n−2} |f⁽ᵏ⁾(0)|²/((k + 1)! k!))`, and
`Δ^{(n−1)/2} ∑ₖ xᵏ αₖ = ∑ₖ P_k^n(x) βₖ` on `B`. -/
theorem example_2 (m : ℕ) {α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) * cliffordAbs (α k) ^ 2) :
    (∀ k, fueterSceWeight m (fun k => 1 / ((k : ℝ) + 1)) k =
      (k ! : ℝ) ^ 2 / (((k + 2 * m + 1) ! : ℝ) * ((k + 2 * m) ! : ℝ))) ∧
    (∀ p : ℝ × EuclideanPoint (2 * m + 1),
      Summable (fun k => ckNorm p ^ (2 * k) / fueterSceWeight m (fun k => 1 / ((k : ℝ) + 1)) k) ↔
        ckNorm p < 1) ∧
    appellNorm (fueterSceWeight m (fun k => 1 / ((k : ℝ) + 1))) (fueterSceCoeff m α) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm (fun k => 1 / ((k : ℝ) + 1)) α ^ 2 -
        ∑ k ∈ range (2 * m),
          cliffordAbs ((euclideanCliffordCoordinateEquiv (2 * m + 1)).symm (iteratedDeriv k
            (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
              (sliceSeries 0 α (ckParavector ((t, 0) : ℝ × EuclideanPoint (2 * m + 1))))) 0)) ^ 2 /
            (((k + 1) ! : ℝ) * (k ! : ℝ))) ∧
    ∀ p : ℝ × EuclideanPoint (2 * m + 1), ckNorm p < 1 →
      smoothCKLaplacian^[m] (fun q => sliceSeries 0 α (ckParavector q)) p =
        generalizedCKSeries 0 (fueterSceCoeff m α) p :=
  ⟨fueterSceWeight_bergman m, summable_div_fueterSceWeight_bergman_iff m,
    appellNorm_fueterSceCoeff_sq_bergman m hα,
    fun _ hp => smoothCKLaplacian_iterate_sliceSeries_bergman m hα hp⟩

/-- **[DDG23b, Example 3], p. 19**, the Dirichlet space `cₖ = k`, `n = 2m + 1 ≥ 3` (for `n = 1`,
`(k + n − 2)!` is undefined at `k = 0`): `bₖ = (k!)²/((k + n − 1)! (k + n − 2)!)`, `Ω_b = B`,
`‖Δ^{(n−1)/2} f‖² = γₙ² (‖f‖² − ∑_{1 ≤ k ≤ n−2} |f⁽ᵏ⁾(0)|²/(k! (k − 1)!))`, and
`Δ^{(n−1)/2} ∑ₖ xᵏ αₖ = ∑ₖ P_k^n(x) βₖ` on `B`. -/
theorem example_3 {m : ℕ} (hm : 1 ≤ m) {α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k : ℕ => (k : ℝ) * cliffordAbs (α k) ^ 2) :
    (∀ k, fueterSceWeight m (fun k => (k : ℝ)) k =
      (k ! : ℝ) ^ 2 / (((k + 2 * m) ! : ℝ) * ((k + 2 * m - 1) ! : ℝ))) ∧
    (∀ p : ℝ × EuclideanPoint (2 * m + 1),
      Summable (fun k => ckNorm p ^ (2 * k) / fueterSceWeight m (fun k => (k : ℝ)) k) ↔
        ckNorm p < 1) ∧
    appellNorm (fueterSceWeight m (fun k => (k : ℝ))) (fueterSceCoeff m α) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm (fun k => (k : ℝ)) α ^ 2 -
        ∑ k ∈ Ico 1 (2 * m),
          cliffordAbs ((euclideanCliffordCoordinateEquiv (2 * m + 1)).symm (iteratedDeriv k
            (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
              (sliceSeries 0 α (ckParavector ((t, 0) : ℝ × EuclideanPoint (2 * m + 1))))) 0)) ^ 2 /
            ((k ! : ℝ) * ((k - 1) ! : ℝ))) ∧
    ∀ p : ℝ × EuclideanPoint (2 * m + 1), ckNorm p < 1 →
      smoothCKLaplacian^[m] (fun q => sliceSeries 0 α (ckParavector q)) p =
        generalizedCKSeries 0 (fueterSceCoeff m α) p :=
  ⟨fueterSceWeight_dirichlet hm, summable_div_fueterSceWeight_dirichlet_iff hm,
    appellNorm_fueterSceCoeff_sq_dirichlet m hα,
    fun _ hp => smoothCKLaplacian_iterate_sliceSeries_dirichlet m hα hp⟩

/-- **[DDG23b, Example 4], pp. 19–20**, the Fock space `cₖ = k!`, `n = 2m + 1`:
`bₖ = (k!)²/(k + n − 1)!`, `Ω_b = ℝ^{n+1}`,
`‖Δ^{(n−1)/2} f‖² = γₙ² (‖f‖² − ∑_{k ≤ n−2} |f⁽ᵏ⁾(0)|²/k!)`, and
`Δ^{(n−1)/2} ∑ₖ xᵏ αₖ = ∑ₖ P_k^n(x) βₖ` on `ℝ^{n+1}`. -/
theorem example_4 (m : ℕ) {α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) :
    (∀ k, fueterSceWeight m (fun k => (k ! : ℝ)) k = (k ! : ℝ) ^ 2 / ((k + 2 * m) ! : ℝ)) ∧
    (∀ p : ℝ × EuclideanPoint (2 * m + 1),
      Summable fun k => ckNorm p ^ (2 * k) / fueterSceWeight m (fun k => (k ! : ℝ)) k) ∧
    appellNorm (fueterSceWeight m (fun k => (k ! : ℝ))) (fueterSceCoeff m α) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm (fun k => (k ! : ℝ)) α ^ 2 - ∑ k ∈ range (2 * m),
        cliffordAbs ((euclideanCliffordCoordinateEquiv (2 * m + 1)).symm (iteratedDeriv k
          (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
            (sliceSeries 0 α (ckParavector ((t, 0) : ℝ × EuclideanPoint (2 * m + 1))))) 0)) ^ 2 /
            (k ! : ℝ)) ∧
    ∀ p : ℝ × EuclideanPoint (2 * m + 1),
      smoothCKLaplacian^[m] (fun q => sliceSeries 0 α (ckParavector q)) p =
        generalizedCKSeries 0 (fueterSceCoeff m α) p :=
  ⟨fueterSceWeight_fock m, summable_div_fueterSceWeight_fock m,
    appellNorm_fueterSceCoeff_sq_fock m hα, smoothCKLaplacian_iterate_sliceSeries_fock m hα⟩

/-! ### §5: the Clifford–Appell–Fock space -/

/-- **[DDG23b, Remark 5.1], p. 21**: `k!/(k + n − 1)! ≤ 1`, so `F(ℝ^{n+1})` lies in the space
`SB(Ω_b)` of (4.10): `∑ₖ k! |αₖ|² < ∞` gives `∑ₖ (k!)²/(k + n − 1)! |αₖ|² < ∞`. -/
theorem remark_5_1 {n : ℕ} (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) :
    (∀ k, (k ! : ℝ) ^ 2 / ((k + n - 1) ! : ℝ) ≤ k !) ∧
      Summable fun k => (k ! : ℝ) ^ 2 / ((k + n - 1) ! : ℝ) * cliffordAbs (α k) ^ 2 :=
  ⟨factorial_sq_div_factorial_add_le hn, summable_factorial_sq_div_mul_of_fock hn hα⟩

/-- **[DDG23b, Theorem 5.3], p. 22**, the bound without the factor `2^{n/2}`: for
`f = ∑ₖ P_k^n αₖ ∈ F(ℝ^{n+1})`, `|f(x)| ≤ e^{|x|²/2} ‖f‖_F`. -/
theorem theorem_5_3 {n : ℕ} (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) (p : ℝ × EuclideanPoint n) :
    cliffordAbs (generalizedCKSeries 0 α p) ≤
      Real.exp (ckNorm p ^ 2 / 2) * appellNorm (fun k => (k ! : ℝ)) α :=
  cliffordAbs_generalizedCKSeries_le_exp_mul_appellNorm hn hα p

/-- **[DDG23b, Theorem 5.3], p. 22**, the bound as printed: for `f = ∑ₖ P_k^n αₖ ∈ F(ℝ^{n+1})`,
`|f(x)| ≤ 2^{n/2} e^{|x|²/2} ‖f‖_F`. -/
theorem theorem_5_3_printed_bound {n : ℕ} (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) (p : ℝ × EuclideanPoint n) :
    cliffordAbs (generalizedCKSeries 0 α p) ≤
      √(2 ^ n) * Real.exp (ckNorm p ^ 2 / 2) * appellNorm (fun k => (k ! : ℝ)) α :=
  cliffordAbs_generalizedCKSeries_le_sqrt_two_pow_exp_mul_appellNorm hn hα p

/-- **[DDG23b, Theorem 5.3, (5.2)], p. 22**: the reproducing kernel
`K_F(x, y) = ∑ₖ P_k^n(x) P̄_k^n(y)/k!` converges on `ℝ^{n+1} × ℝ^{n+1}`, `K_y ∈ F(ℝ^{n+1})`, and
`⟨K_y, f⟩_F = f(y)`. -/
theorem theorem_5_3_kernel {n : ℕ} (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) (x y : ℝ × EuclideanPoint n) :
    Summable (fun k => euclideanCliffordCoordinateEquiv n (ckRealize n (ckAppellPolynomial n k) x *
      appellKernelCoeff (fun k => (k ! : ℝ)) y k)) ∧
    Summable (fun k =>
      (k ! : ℝ) * cliffordAbs (appellKernelCoeff (fun k => (k ! : ℝ)) y k) ^ 2) ∧
    appellInner (fun k => (k ! : ℝ)) (appellKernelCoeff (fun k => (k ! : ℝ)) y) α =
      generalizedCKSeries 0 α y :=
  ⟨summable_appellKernel_fock hn x y, summable_appellKernelCoeff_fock hn y,
    appellInner_appellKernelCoeff_fock hn hα y⟩

/-- **[DDG23b, Remark 5.4], p. 22**: on the real line `K_F(x₀, y₀) = e^{x₀ y₀}`. -/
theorem remark_5_4 {n : ℕ} (x₀ y₀ : ℝ) :
    generalizedCKSeries 0
      (appellKernelCoeff (fun k => (k ! : ℝ)) ((y₀, 0) : ℝ × EuclideanPoint n)) (x₀, 0) =
        Real.exp (x₀ * y₀) • 1 :=
  generalizedCKSeries_appellKernelCoeff_fock_axis x₀ y₀

/-- **[DDG23b, Lemma 5.5, (5.3)], p. 22**: `P_ℓ^n ⊙_GCK P_k^n = P_{k+ℓ}^n`. -/
theorem lemma_5_5 {n : ℕ} (hn : n ≠ 0) (ℓ k : ℕ) :
    gckProduct (ckRealize n (ckAppellPolynomial n ℓ)) (ckRealize n (ckAppellPolynomial n k)) =
      ckRealize n (ckAppellPolynomial n (k + ℓ)) :=
  gckProduct_ckAppellPolynomial hn ℓ k

/-- **[DDG23b, Definition 5.6, (5.4)–(5.5)], p. 22**: `P_1^n(x) = ((n + 1) x + (n − 1) x̄)/(2n)`,
and the creation operator `M_{P_1^n}(g) = P_1^n ⊙_GCK g` maps `g = ∑ₖ P_k^n βₖ ∈ F(ℝ^{n+1})` to
`∑ₖ P_{k+1}^n βₖ`. -/
theorem definition_5_6 {n : ℕ} (hn : n ≠ 0) {β : ℕ → EuclideanCliffordAlgebra n}
    (hβ : Summable fun k => (k ! : ℝ) * cliffordAbs (β k) ^ 2) :
    (∀ p, ckRealize n (ckAppellPolynomial n 1) p = (1 / (2 * n : ℝ)) •
      (((n : ℝ) + 1) • ckParavector p + ((n : ℝ) - 1) • ckParavectorConj p)) ∧
    gckProduct (ckRealize n (ckAppellPolynomial n 1)) (generalizedCKSeries 0 β) =
      generalizedCKSeries 0 (fun k => if k = 0 then 0 else β (k - 1)) :=
  ⟨ckRealize_ckAppellPolynomial_one hn, creationOp_generalizedCKSeries_fock hn hβ⟩

/-- **[DDG23b, Definition 5.7, (5.6)], p. 22, and proof of Proposition 5.8, p. 23**: the
annihilation operator `∂̄/2` maps `f = ∑ₖ P_k^n αₖ ∈ F(ℝ^{n+1})` to `∑ₖ P_k^n (k + 1) αₖ₊₁`. -/
theorem definition_5_7 {n : ℕ} (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) :
    (fun p => (1 / 2 : ℝ) • smoothCKConjugateDirac (generalizedCKSeries 0 α) p) =
      generalizedCKSeries 0 (fun k => ((k : ℝ) + 1) • α (k + 1)) :=
  annihilationOp_generalizedCKSeries_fock hn hα

/-- **[DDG23b, p. 23]**: `D(M_{P_1^n})` and `D(∂̄/2)` are proper subsets of `F(ℝ^{n+1})`:
`g = ∑ₖ P_k^n/√((k + 1)(k + 1)!)` lies in `F(ℝ^{n+1})`, while `M_{P_1^n} g` and `∂̄g/2` are no
Clifford–Appell series with `∑ₖ k! |δₖ|² < ∞`. -/
theorem domains_5 {n : ℕ} (hn : n ≠ 0) :
    Summable (fun k => (k ! : ℝ) * cliffordAbs (fockDomainCoeff n k) ^ 2) ∧
    (¬ ∃ δ : ℕ → EuclideanCliffordAlgebra n,
      Summable (fun k => (k ! : ℝ) * cliffordAbs (δ k) ^ 2) ∧
        creationOp (generalizedCKSeries 0 (fockDomainCoeff n)) = generalizedCKSeries 0 δ) ∧
    ¬ ∃ δ : ℕ → EuclideanCliffordAlgebra n,
      Summable (fun k => (k ! : ℝ) * cliffordAbs (δ k) ^ 2) ∧
        annihilationOp (generalizedCKSeries 0 (fockDomainCoeff n)) = generalizedCKSeries 0 δ :=
  ⟨summable_fockDomainCoeff, not_exists_creationOp_fockDomainCoeff hn,
    not_exists_annihilationOp_fockDomainCoeff hn⟩

/-- **[DDG23b, Proposition 5.8, (5.7), (5.9)], p. 23**: `⟨∂̄f/2, g⟩_F = ⟨f, M_{P_1^n} g⟩_F`, on the
coefficients `((k + 1) αₖ₊₁)` of `∂̄f/2` (`definition_5_7`) and `(0, β₀, β₁, …)` of
`M_{P_1^n} g` (`definition_5_6`). -/
theorem proposition_5_8 {n : ℕ} (α β : ℕ → EuclideanCliffordAlgebra n) :
    appellInner (fun k => (k ! : ℝ)) (fun k => ((k : ℝ) + 1) • α (k + 1)) β =
      appellInner (fun k => (k ! : ℝ)) α (fun k => if k = 0 then 0 else β (k - 1)) :=
  appellInner_annihilation_fock α β

/-- **[DDG23b, Proposition 5.9], p. 24**, in the order its proof computes:
`∂̄/2 (M_{P_1^n} f) − M_{P_1^n} (∂̄f/2) = f` for `f ∈ F(ℝ^{n+1})`. -/
theorem proposition_5_9 {n : ℕ} (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => (k ! : ℝ) * cliffordAbs (α k) ^ 2) :
    annihilationOp (creationOp (generalizedCKSeries 0 α)) -
      creationOp (annihilationOp (generalizedCKSeries 0 α)) = generalizedCKSeries 0 α :=
  annihilationOp_creationOp_sub_fock hn hα

/-- **[DDG23b, Proposition 5.9], p. 24**, as printed: `[M_{P_1^n}, ∂̄/2] = I` with
`[A, B] = AB − BA` fails on `f = 1`, where the commutator gives `−1`. -/
theorem proposition_5_9_printed {n : ℕ} (hn : n ≠ 0) :
    creationOp (annihilationOp fun _ => (1 : EuclideanCliffordAlgebra n)) -
      annihilationOp (creationOp fun _ => 1) ≠ fun _ => 1 :=
  creationOp_annihilationOp_sub_printed hn

/-! ### §6: the Clifford–Appell–Hardy space -/

/-- **[DDG23b, Remark 6.1], p. 25**: `(k!)²/((k + n − 1)!)² ≤ 1`, so `H_n(B)` lies in the space
of (4.9): `∑ₖ |αₖ|² < ∞` gives `∑ₖ (k!)²/((k + n − 1)!)² |αₖ|² < ∞`. -/
theorem remark_6_1 {n : ℕ} (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => cliffordAbs (α k) ^ 2) :
    (∀ k, (k ! : ℝ) ^ 2 / ((k + n - 1) ! : ℝ) ^ 2 ≤ 1) ∧
      Summable fun k => (k ! : ℝ) ^ 2 / ((k + n - 1) ! : ℝ) ^ 2 * cliffordAbs (α k) ^ 2 :=
  ⟨factorial_sq_div_factorial_add_sq_le_one hn, summable_factorial_sq_div_sq_mul_of_hardy hn hα⟩

/-- **[DDG23b, Theorem 6.3], p. 25**: for `f = ∑ₖ P_k^n αₖ ∈ H_n(B)` and `|x| < 1`,
`|f(x)| ≤ (1 − |x|²)^{−1/2} ‖f‖`. -/
theorem theorem_6_3 {n : ℕ} (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => cliffordAbs (α k) ^ 2) {p : ℝ × EuclideanPoint n} (hp : ckNorm p < 1) :
    cliffordAbs (generalizedCKSeries 0 α p) ≤
      (√(1 - ckNorm p ^ 2))⁻¹ * appellNorm (fun _ => 1) α :=
  cliffordAbs_generalizedCKSeries_le_hardy hn hα hp

/-- **[DDG23b, Theorem 6.3, (6.2)], p. 25**: the reproducing kernel
`K_H(x, y) = ∑ₖ P_k^n(x) P̄_k^n(y)` converges on `B × B`, `K_y ∈ H_n(B)`, and `⟨K_y, f⟩ = f(y)`. -/
theorem theorem_6_3_kernel {n : ℕ} (hn : n ≠ 0) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => cliffordAbs (α k) ^ 2) {x y : ℝ × EuclideanPoint n}
    (hx : ckNorm x < 1) (hy : ckNorm y < 1) :
    Summable (fun k => euclideanCliffordCoordinateEquiv n (ckRealize n (ckAppellPolynomial n k) x *
      appellKernelCoeff (fun _ => 1) y k)) ∧
    Summable (fun k => cliffordAbs (appellKernelCoeff (fun _ => 1) y k) ^ 2) ∧
    appellInner (fun _ => 1) (appellKernelCoeff (fun _ => 1) y) α = generalizedCKSeries 0 α y :=
  ⟨summable_appellKernel_hardy hn hx hy, summable_appellKernelCoeff_hardy hn hy,
    appellInner_appellKernelCoeff_hardy hn hα hy⟩

/-- **[DDG23b, Remark 6.4], p. 25**: for `x₀, y₀ ∈ (−1, 1)`, `K_H(x₀, y₀) = 1/(1 − x₀ y₀)`. -/
theorem remark_6_4 {n : ℕ} {x₀ y₀ : ℝ} (hx : |x₀| < 1) (hy : |y₀| < 1) :
    generalizedCKSeries 0 (appellKernelCoeff (fun _ => 1) ((y₀, 0) : ℝ × EuclideanPoint n))
      (x₀, 0) = (1 - x₀ * y₀)⁻¹ • 1 :=
  generalizedCKSeries_appellKernelCoeff_hardy_axis hx hy

/-- **[DDG23b, Definition 6.6, (6.6)], p. 25**, as printed: with
`S(f) = (P_1^n)^{−⊙_GCK} ⊙_GCK f`, `S(∑ₖ P_k^n αₖ) = ∑ₖ P_{k−1}^n αₖ` on `B` fails for
`f = P_0^n = 1` at `x = (1/2, 0)`, where `S(1) = 2`. -/
theorem definition_6_6_printed {n : ℕ} (hn : n ≠ 0) :
    ¬ ∀ α : ℕ → EuclideanCliffordAlgebra n, Summable (fun k => cliffordAbs (α k) ^ 2) →
      ∀ p : ℝ × EuclideanPoint n, ckNorm p < 1 →
        gckProduct (gckInverse (ckRealize n (ckAppellPolynomial n 1))) (generalizedCKSeries 0 α)
          p = generalizedCKSeries 0 (fun k => α (k + 1)) p :=
  gckProduct_gckInverse_generalizedCKSeries_printed hn

/-- **[DDG23b, Proposition 6.7, (6.5)], p. 25**: `(P_1^n)^{−⊙_GCK} ⊙_GCK P_k^n = P_{k−1}^n` for
`k ≥ 1`; for `k = 1` off the hyperplane `x₀ = 0`. -/
theorem proposition_6_7 {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ × EuclideanPoint n} (hp : 2 ≤ k ∨ p.1 ≠ 0) :
    gckProduct (gckInverse (ckRealize n (ckAppellPolynomial n 1)))
      (ckRealize n (ckAppellPolynomial n k)) p = ckRealize n (ckAppellPolynomial n (k - 1)) p :=
  gckProduct_gckInverse_ckAppellPolynomial hn hk hp

/-- **[DDG23b, Theorem 6.8, (6.6)–(6.8)], p. 26**, with the backward shift
`S(f) = GCK[(f(x₀) − f(0))/x₀]` (`backwardShift`): for `f = ∑ₖ P_k^n αₖ`, `g = ∑ₖ P_k^n βₖ` in
`H_n(B)`, `S f = ∑ₖ P_k^n αₖ₊₁` and `M_{P_1^n} g = ∑ₖ P_{k+1}^n βₖ` on `|x₀| + |x| < 1`, and
`⟨S f, g⟩ = ⟨f, M_{P_1^n} g⟩` on these coefficients. -/
theorem theorem_6_8 {n : ℕ} (hn : n ≠ 0) {α β : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => cliffordAbs (α k) ^ 2) (hβ : Summable fun k => cliffordAbs (β k) ^ 2) :
    (∀ p : ℝ × EuclideanPoint n, |p.1| + euclideanNorm p.2 < 1 →
      backwardShift (generalizedCKSeries 0 α) p = generalizedCKSeries 0 (fun k => α (k + 1)) p ∧
        creationOp (generalizedCKSeries 0 β) p =
          generalizedCKSeries 0 (fun k => if k = 0 then 0 else β (k - 1)) p) ∧
    appellInner (fun _ => 1) (fun k => α (k + 1)) β =
      appellInner (fun _ => 1) α (fun k => if k = 0 then 0 else β (k - 1)) :=
  ⟨fun _ hp => ⟨backwardShift_generalizedCKSeries_hardy hn hα hp,
    creationOp_generalizedCKSeries_hardy hn hβ hp⟩, appellInner_backwardShift_hardy α β⟩

/-! ### §7: Clifford–Appell polyanalytic polynomials -/

/-- **[DDG23b, Proposition 7.2], p. 27**, the polyanalytic decomposition: on an axially symmetric
slice domain `Ω`, `f` is slice polyanalytic of order `M + 1` exactly when
`f(x) = ∑_{k≤M} x̄ᵏ fₖ(x)` on `Ω` with `f₀, …, f_M` slice monogenic. -/
theorem proposition_7_2 {n : ℕ} (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {M : ℕ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} :
    IsSlicePolyanalyticOn M f (axialSliceDomain D) ↔
      ∃ fs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D)) ∧
          EqOn f (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
            (axialSliceDomain D) :=
  isSlicePolyanalyticOn_iff hn hD hc hsymm hx₀

/-- **[DDG23b, Proposition 7.2], p. 27**: the slice monogenic components are unique. -/
theorem proposition_7_2_unique {n : ℕ} (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {M : ℕ}
    {fs gs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D))
    (hgs : ∀ k, IsSliceMonogenicOn (gs k) (axialSliceDomain D))
    (h : EqOn (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
      (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * gs k p) (axialSliceDomain D))
    (k : Fin (M + 1)) : EqOn (fs k) (gs k) (axialSliceDomain D) :=
  eqOn_of_sum_ckParavectorConj_pow_mul_eq hn hD hsymm hfs hgs h k

/-- **[DDG23b, Proposition 7.4], p. 27**: on an open `U`, `f` is polyanalytic monogenic of order
`M` exactly when `f(x) = ∑_{k<M} x₀ᵏ fₖ(x)` on `U` with `f₀, …, f_{M−1}` monogenic. -/
theorem proposition_7_4 {n M : ℕ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) :
    IsPolyanalyticMonogenicOn M f U ↔
      ∃ fs : Fin M → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ k, SmoothCKMonogenicOnNhd (fs k) U) ∧
          EqOn f (fun p => ∑ k : Fin M, p.1 ^ (k : ℕ) • fs k p) U :=
  isPolyanalyticMonogenicOn_iff hU

/-- **[DDG23b, Proposition 7.4], p. 27**: the monogenic components are unique. -/
theorem proposition_7_4_unique {n M : ℕ} {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    {fs gs : Fin M → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, SmoothCKMonogenicOnNhd (fs k) U) (hgs : ∀ k, SmoothCKMonogenicOnNhd (gs k) U)
    (h : EqOn (fun p => ∑ k : Fin M, p.1 ^ (k : ℕ) • fs k p)
      (fun p => ∑ k : Fin M, p.1 ^ (k : ℕ) • gs k p) U)
    (k : Fin M) : EqOn (fs k) (gs k) U :=
  eqOn_of_sum_fst_pow_smul_eq hU hfs hgs h k

/-- **[DDG23b, (7.1)], p. 27**: the monogenic components are
`fₖ = (1/k!) ∑_{s=0}^{M−k} (−x₀)^{M−k−s}/(M−k−s)! ∂^{M−s} f`. -/
theorem equation_7_1 {n M : ℕ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    {fs : Fin M → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, SmoothCKMonogenicOnNhd (fs k) U)
    (hf : EqOn f (fun p => ∑ k : Fin M, p.1 ^ (k : ℕ) • fs k p) U) (k : Fin M) :
    EqOn (fs k) (fun p => (1 / ((k : ℕ) ! : ℝ)) • ∑ s ∈ range (M - k + 1),
      ((-p.1) ^ (M - k - s) / ((M - k - s) ! : ℝ)) • smoothCKDirac^[M - s] f p) U :=
  eqOn_polyanalyticMonogenicComponent hU hfs hf k

/-- **[DDG23b, Definition 7.5], p. 27**: for odd `n = 2m + 1` and `f` slice polyanalytic of order
`M + 1` on `Ω`, the functions `Δ^{(n−1)/2} fₖ` are axially monogenic and
`C_{M+1}(f) = ∑ₖ x₀ᵏ Δ^{(n−1)/2} fₖ` is polyanalytic monogenic of order `M + 1`. -/
theorem definition_7_5 {m M : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSlicePolyanalyticOn M f (axialSliceDomain D)) :
    (∀ k, SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (slicePolyComponent D M f k))
      (axialSliceDomain D)) ∧
      IsPolyanalyticMonogenicOn (M + 1) (polyFueterSceC D M m f) (axialSliceDomain D) :=
  isPolyanalyticMonogenicOn_polyFueterSceC hD hc hsymm hx₀ hf

/-- **[DDG23b, Definition 7.5], p. 27**: `C_{M+1}` is right linear. -/
theorem definition_7_5_linear {m M : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSlicePolyanalyticOn M f (axialSliceDomain D))
    (c : EuclideanCliffordAlgebra (2 * m + 1)) :
    EqOn (polyFueterSceC D M m fun q => f q * c) (fun p => polyFueterSceC D M m f p * c)
      (axialSliceDomain D) :=
  eqOn_polyFueterSceC_mul_const hD hc hsymm hx₀ hf c

/-- **[DDG23b, (7.2)], p. 27**, as printed: the double sum
`∑_{k=0}^{M} ∑_{s=0}^{M−k} (−1)ᵏ (−x₀)^{M−s}/(k! (M−k−s)!) ∂^{M−s} Δ^{(n−1)/2} f` is not
`C_{M+1}(f)`: for `M = 1`, `n = 3` and the slice polyanalytic `f = x̄ x²` at `x = 1` it is
`Δ(x̄ x²) = 12`, while `C₂(f) = −4`. -/
theorem equation_7_2_printed :
    IsSlicePolyanalyticOn 1 (fun q : ℝ × EuclideanPoint (2 * 1 + 1) =>
        ckParavectorConj q * ckParavector q ^ 2) (axialSliceDomain univ) ∧
      polyFueterSceC univ 1 1 (fun q => ckParavectorConj q * ckParavector q ^ 2) ((1 : ℝ), 0) ≠
        ∑ k ∈ range (1 + 1), ∑ s ∈ range (1 - k + 1),
          ((-1) ^ k * (-((1 : ℝ), (0 : EuclideanPoint (2 * 1 + 1))).1) ^ (1 - s) /
            ((k.factorial : ℝ) * ((1 - k - s).factorial : ℝ))) •
            smoothCKDirac^[1 - s] (smoothCKLaplacian^[1]
              fun q => ckParavectorConj q * ckParavector q ^ 2) ((1 : ℝ), 0) :=
  polyFueterSceC_ne_printed

/-- **[DDG23b, (7.2)], p. 27**, as printed: the double sum is `Δ^{(n−1)/2} f` for every `f`. -/
theorem equation_7_2_printed_eq {n : ℕ} (M m : ℕ)
    (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    ∑ k ∈ range (M + 1), ∑ s ∈ range (M - k + 1),
      ((-1) ^ k * (-p.1) ^ (M - s) / ((k.factorial : ℝ) * ((M - k - s).factorial : ℝ))) •
        smoothCKDirac^[M - s] (smoothCKLaplacian^[m] f) p = smoothCKLaplacian^[m] f p :=
  sum_printed_polyFueterSce_eq M m f p

/-- **[DDG23b, Definition 7.6], p. 28**: `τ_{M+1}` is right linear, for `f` smooth on `Ω`, off the
axis where `V` is defined. -/
theorem definition_7_6_linear {m M : ℕ} {Ω : Set (ℝ × EuclideanPoint (2 * m + 1))}
    (hΩ : IsOpen Ω) {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates f) Ω) (c : EuclideanCliffordAlgebra (2 * m + 1)) :
    EqOn (polyFueterSceTau M m fun q => f q * c) (fun p => polyFueterSceTau M m f p * c)
      (Ω ∩ {p | p.2 ≠ 0}) :=
  eqOn_polyFueterSceTau_mul_const hΩ hf c

/-- **[DDG23b, Remark 7.7], p. 28**: functions in the kernel of the global operator `V` are slice
monogenic. -/
theorem remark_7_7 {n : ℕ} {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) Ω) (hV : ∀ p ∈ Ω, p.2 ≠ 0 → globalOperator f p = 0) :
    IsSliceMonogenicOn f Ω :=
  isSliceMonogenicOn_of_globalOperator_eq_zero hΩ hf hV

/-- **[DDG23b, Theorem 7.8], p. 28**: `∂ᵐ C_{M+1}(f) = 2^{−M} τ_{M+1}(f)` on `Ω ∖ ℝ`,
`∂ = ∂₀ + ∑ eⱼ ∂ⱼ`. -/
theorem theorem_7_8 {m M : ℕ} {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSlicePolyanalyticOn M f (axialSliceDomain D)) {p : ℝ × EuclideanPoint (2 * m + 1)}
    (hp : p ∈ axialSliceDomain D) (hp2 : p.2 ≠ 0) :
    smoothCKDirac^[M] (polyFueterSceC D M m f) p = (1 / 2 ^ M : ℝ) • polyFueterSceTau M m f p :=
  smoothCKDirac_iterate_polyFueterSceC hD hc hsymm hx₀ hf hp hp2

/-- **[DDG23b, Theorem 7.9], p. 29**, `j < n − 1`: `C_{M+1}(x̄ᵏ xʲ) = 0`, `0 ≤ k ≤ M`. -/
theorem theorem_7_9_lt {m M k j : ℕ} {D : Set ℂ} (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hk : k ≤ M) (hj : j < 2 * m) :
    EqOn (polyFueterSceC D M m fun q => ckParavectorConj q ^ k * ckParavector q ^ j) 0
      (axialSliceDomain D) :=
  eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_of_lt hD hsymm hk hj

/-- **[DDG23b, Theorem 7.9], p. 29**, `j = n − 1`:
`C_{M+1}(x̄ᵏ x^{n−1}) = x₀ᵏ 4^{(n−1)/2} (−1)^{(n−1)/2} Γ((n+1)/2)²`. -/
theorem theorem_7_9_eq {m M k : ℕ} {D : Set ℂ} (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hk : k ≤ M) :
    EqOn (polyFueterSceC D M m fun q => ckParavectorConj q ^ k * ckParavector q ^ (2 * m))
      (fun p => (p.1 ^ k * 4 ^ m * (-1) ^ m * Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2) •
        (1 : EuclideanCliffordAlgebra (2 * m + 1))) (axialSliceDomain D) :=
  eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_self hD hsymm hk

/-- **[DDG23b, Theorem 7.9], p. 29**, `j ≥ n − 1`: `C_{M+1}(x̄ᵏ xʲ) = Γ((n+1)/2)² 2^{n−1}
(−1)^{(n−1)/2} (n)_{j+1−n}/(j+1−n)! x₀ᵏ P^n_{j+1−n}(x)`. -/
theorem theorem_7_9_ge {m M k j : ℕ} {D : Set ℂ} (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hk : k ≤ M) (hj : 2 * m ≤ j) :
    EqOn (polyFueterSceC D M m fun q => ckParavectorConj q ^ k * ckParavector q ^ j)
      (fun p => (Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 * 2 ^ (2 * m) * (-1) ^ m *
        ((ascPochhammer ℝ (j + 1 - (2 * m + 1))).eval ((2 * m + 1 : ℕ) : ℝ) /
          ((j + 1 - (2 * m + 1)).factorial : ℝ)) * p.1 ^ k) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (j + 1 - (2 * m + 1))) p)
      (axialSliceDomain D) :=
  eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_of_le hD hsymm hk hj

/-- **[DDG23b, Remark 7.10], p. 29**, `n = 3`: `C_{M+1}(q̄ᵏ qʲ) = −2j(j − 1) x₀ᵏ P³_{j−2}(q)`. -/
theorem remark_7_10 {M k j : ℕ} {D : Set ℂ} (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hk : k ≤ M) :
    EqOn (polyFueterSceC D M 1 fun q => ckParavectorConj q ^ k * ckParavector q ^ j)
      (fun p => (-2 * j * ((j : ℝ) - 1) * p.1 ^ k) •
        ckRealize (2 * 1 + 1) (ckAppellPolynomial (2 * 1 + 1) (j - 2)) p) (axialSliceDomain D) :=
  eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_three hD hsymm hk

/-- **[DDG23b, (7.6) and Proposition 7.11], p. 29**: `A_{k,s}(x) = x₀ᵏ P_s(x)` satisfies
`∂̄ A_{k,s} = k A_{k−1,s} + 2s A_{k,s−1}`, `∂̄ = ∂₀ − ∑ eⱼ ∂ⱼ`. -/
theorem proposition_7_11 {n : ℕ} (hn : n ≠ 0) (k s : ℕ) (p : ℝ × EuclideanPoint n) :
    smoothCKConjugateDirac (appellPolyanalytic n k s) p =
      (k : ℝ) • appellPolyanalytic n (k - 1) s p +
        (2 * s : ℝ) • appellPolyanalytic n k (s - 1) p :=
  smoothCKConjugateDirac_appellPolyanalytic hn k s p

/-- **[DDG23b, Theorem 7.12], p. 29**: on the ball `|x| < R`, `C_{M+1}` sends
`∑ₖ x̄ᵏ ∑ⱼ xʲ α_{k,j}` to `∑ₖ x₀ᵏ ∑ₛ P_s(x) β_{k,s}`, `β_{k,s}` the coefficients (4.6) of
`α_{k,·}`. -/
theorem theorem_7_12 {m M : ℕ} {R : ℝ}
    {α : Fin (M + 1) → ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : ∀ k, ∀ r, 0 ≤ r → r < R →
      Summable fun j => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (α k j)‖ * r ^ j)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : ckNorm p < R) :
    polyFueterSceC (Metric.ball 0 R) M m
        (fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) *
          sliceSeries 0 (α k) (ckParavector q)) p =
      ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • generalizedCKSeries 0 (fueterSceCoeff m (α k)) p :=
  polyFueterSceC_sum_sliceSeries hα hp

/-- **[DDG23b, p. 30]** (proof of Theorem 7.13, citing its [10, Proposition 3.4]): for `f` slice
monogenic, `V (x̄ᵏ f) = 2k x̄^{k−1} f` off the axis. -/
theorem theorem_7_13_global_operator {n : ℕ} {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (k : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) (hp2 : p.2 ≠ 0) :
    globalOperator (fun q => ckParavectorConj q ^ k * f q) p =
      (2 * k : ℝ) • (ckParavectorConj p ^ (k - 1) * f p) :=
  globalOperator_ckParavectorConj_pow_mul_of_axialSliceDomain hD hc hsymm hx₀ hf k hp hp2

/-- **[DDG23b, p. 30]** (proof of Theorem 7.13): `Vᵐ (∑_{k≤M} x̄ᵏ fₖ) = 2ᴹ M! f_M` on `Ω ∖ ℝ`. -/
theorem theorem_7_13_global_operator_iterate {n : ℕ} {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {M : ℕ} {fs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D)) :
    EqOn (globalOperator^[M] fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) * fs k q)
      (fun q => ((2 ^ M * M.factorial : ℕ) : ℝ) • fs (Fin.last M) q)
      (axialSliceDomain D ∩ {p | p.2 ≠ 0}) :=
  eqOn_globalOperator_iterate_sum_ckParavectorConj_pow_mul hD hc hsymm hx₀ hfs

/-- **[DDG23b, p. 30]** (proof of Theorem 7.13): `Vᵐ (x̄ᵏ xʲ) = 2ᴹ M! xʲ δ_{M,k}` off the axis,
`k ≤ M`. -/
theorem theorem_7_13_global_operator_monomial {n M k : ℕ} (hk : k ≤ M) (j : ℕ) :
    EqOn (globalOperator^[M] fun q => ckParavectorConj q ^ k * ckParavector q ^ j)
      (fun q => if k = M then ((2 ^ M * M.factorial : ℕ) : ℝ) • ckParavector q ^ j else 0)
      {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
  eqOn_globalOperator_iterate_ckParavectorConj_pow_mul_ckParavector_pow hk j

/-- **[DDG23b, Theorem 7.13], p. 30**, `j < n − 1`: `τ_{M+1}(x̄ᵏ xʲ) = 0` off the axis. -/
theorem theorem_7_13_lt {m M k j : ℕ} (hk : k ≤ M) (hj : j < 2 * m)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M m (fun q => ckParavectorConj q ^ k * ckParavector q ^ j) p = 0 :=
  polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_of_lt hk hj hp2

/-- **[DDG23b, Theorem 7.13], p. 30**, `j = n − 1`: `τ_{M+1}(x̄ᵏ x^{n−1}) =
2^{M+n−1} M! (−1)^{(n−1)/2} [((n−1)/2)!]² δ_{M,k}` off the axis. -/
theorem theorem_7_13_eq {m M k : ℕ} (hk : k ≤ M) {p : ℝ × EuclideanPoint (2 * m + 1)}
    (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M m (fun q => ckParavectorConj q ^ k * ckParavector q ^ (2 * m)) p =
      (2 ^ (M + 2 * m) * M.factorial * (-1) ^ m * (m.factorial : ℝ) ^ 2 *
        if M = k then 1 else 0) • (1 : EuclideanCliffordAlgebra (2 * m + 1)) :=
  polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_self hk hp2

/-- **[DDG23b, Theorem 7.13], p. 30**, `j > n − 1`: `τ_{M+1}(x̄ᵏ xʲ) = 2^{M+n−1} M! Γ((n+1)/2)²
(n)_{j−n+1}/(j−n+1)! (−1)^{(n−1)/2} P^n_{j−n+1}(x) δ_{M,k}` off the axis. -/
theorem theorem_7_13_gt {m M k j : ℕ} (hk : k ≤ M) (hj : 2 * m < j)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M m (fun q => ckParavectorConj q ^ k * ckParavector q ^ j) p =
      (2 ^ (M + 2 * m) * M.factorial * Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 *
        ((ascPochhammer ℝ (j - (2 * m + 1) + 1)).eval ((2 * m + 1 : ℕ) : ℝ) /
          ((j - (2 * m + 1) + 1).factorial : ℝ)) * (-1) ^ m * if M = k then 1 else 0) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (j - (2 * m + 1) + 1)) p :=
  polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_of_lt' hk hj hp2

/-- **[DDG23b, Remark 7.14], p. 30**, `n = 3`, `j < 2`: `τ_{M+1}(q̄ᵏ qʲ) = 0` off the axis. -/
theorem remark_7_14_lt {M k j : ℕ} (hk : k ≤ M) (hj : j < 2)
    {p : ℝ × EuclideanPoint (2 * 1 + 1)} (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M 1 (fun q => ckParavectorConj q ^ k * ckParavector q ^ j) p = 0 :=
  polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_three_of_lt hk hj hp2

/-- **[DDG23b, Remark 7.14], p. 30**, `n = 3`, `j ≥ 2`:
`τ_{M+1}(q̄ᵏ qʲ) = −2^{M+1} M! j(j − 1) δ_{M,k} P³_{j−2}(q)` off the axis (both sides vanish for
`j < 2`). -/
theorem remark_7_14 {M k j : ℕ} (hk : k ≤ M) {p : ℝ × EuclideanPoint (2 * 1 + 1)}
    (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M 1 (fun q => ckParavectorConj q ^ k * ckParavector q ^ j) p =
      (-2 ^ (M + 1) * M.factorial * j * ((j : ℝ) - 1) * if M = k then 1 else 0) •
        ckRealize (2 * 1 + 1) (ckAppellPolynomial (2 * 1 + 1) (j - 2)) p :=
  polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_three hk hp2

/-- **[DDG23b, Proposition 7.15], p. 30**: `∂ᵐ A_{k,j+1−n} = m! δ_{m,k} P^n_{j−n+1}` for
`j > n − 1`, on `ℝ^{n+1}`. -/
theorem proposition_7_15 {m M k j : ℕ} (hk : k ≤ M) (hj : 2 * m < j) :
    smoothCKDirac^[M] (appellPolyanalytic (2 * m + 1) k (j + 1 - (2 * m + 1))) =
      fun p => ((M.factorial : ℝ) * if M = k then 1 else 0) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (j - (2 * m + 1) + 1)) p :=
  smoothCKDirac_iterate_appellPolyanalytic hk hj

/-- **[DDG23b, Theorem 7.16], p. 31**: on the ball `|x| < R`, off the axis, `τ_{M+1}` sends
`∑ₖ x̄ᵏ ∑ⱼ xʲ α_{k,j}` to `2ᴹ M! ∑ₛ P_s(x) β_{M,s}`, `β_{M,s}` the coefficients (4.6) of
`α_{M,·}`. -/
theorem theorem_7_16 {m M : ℕ} {R : ℝ}
    {α : Fin (M + 1) → ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : ∀ k, ∀ r, 0 ≤ r → r < R →
      Summable fun j => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (α k j)‖ * r ^ j)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : ckNorm p < R) (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M m
        (fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) *
          sliceSeries 0 (α k) (ckParavector q)) p =
      ((2 ^ M * M.factorial : ℕ) : ℝ) •
        generalizedCKSeries 0 (fueterSceCoeff m (α (Fin.last M))) p :=
  polyFueterSceTau_sum_sliceSeries hα hp hp2

/-- **[DDG23b, Remark 7.17], p. 31**, citing its [29], on a ball: `τ_{M+1}` is onto the axially
monogenic Clifford–Appell series `∑ₖ P_k(x) cₖ` on `|x| < R`, off the axis. -/
theorem remark_7_17_tau {m M : ℕ} {R : ℝ} (hR : 0 < R)
    {c : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hc : ∀ r, 0 ≤ r → r < R →
      Summable fun k => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k)‖ * r ^ k) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain (Metric.ball 0 R)) ∧
      ∀ p, ckNorm p < R → p.2 ≠ 0 → polyFueterSceTau M m f p = generalizedCKSeries 0 c p :=
  exists_polyFueterSceTau_eq hR hc

/-- **[DDG23b, Remark 7.17], p. 31**, citing its [29], on a ball: `C_{M+1}` is onto the
polyanalytic monogenic series `∑_{k≤M} x₀ᵏ ∑ⱼ P_j(x) c_{k,j}` on `|x| < R`. -/
theorem remark_7_17_C {m M : ℕ} {R : ℝ} (hR : 0 < R)
    {c : Fin (M + 1) → ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hc : ∀ k, ∀ r, 0 ≤ r → r < R →
      Summable fun j => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k j)‖ * r ^ j) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain (Metric.ball 0 R)) ∧
      ∀ p, ckNorm p < R → polyFueterSceC (Metric.ball 0 R) M m f p =
        ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • generalizedCKSeries 0 (c k) p :=
  exists_polyFueterSceC_eq hR hc

/-- **[DDG23b, Remark 7.17], p. 31**, citing its [29], on axially symmetric slice domains vertically
convex towards the real axis (every vertical segment from a point of `D` to `ℝ` lies in `D`:
balls, symmetric rectangles, convex symmetric sets): `τ_{M+1}` is onto the axially monogenic
functions, `n = 2m + 1`. The inverse Fueter–Sce theorem behind it integrates from the axis as
[CPSS14, Theorem 3] integrates from `r = c` (`exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq`). -/
theorem remark_7_17_tau_vertical (m M : ℕ) {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hvert : ∀ z ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ((z.re : ℂ) + (s * z.im : ℝ) * I) ∈ D)
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain D))
    {a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceTau M m f) g (axialSliceDomain D ∩ {p | p.2 ≠ 0}) :=
  exists_polyFueterSceTau_eq_of_vertical m M hD hc hsymm hvert hx₀ hg hax

/-- **[DDG23b, Remark 7.17], p. 31**, citing its [29], on axially symmetric slice domains vertically
convex towards the real axis: `C_{M+1}` is onto the polyanalytic monogenic functions
`∑_{k≤M} x₀ᵏ gₖ`, `gₖ` axially monogenic, `n = 2m + 1`. -/
theorem remark_7_17_C_vertical (m M : ℕ) {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hvert : ∀ z ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ((z.re : ℂ) + (s * z.im : ℝ) * I) ∈ D)
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {gs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hgs : ∀ k, SmoothCKMonogenicOnNhd (gs k) (axialSliceDomain D))
    {a b : Fin (M + 1) → Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : ∀ k, EqOn (gs k) (fun p => ∑ S, smoothAxial (2 * m + 1) (a k S) (b k S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D))
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : EqOn g (fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • gs k p) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceC D M m f) g (axialSliceDomain D) :=
  exists_polyFueterSceC_eq_of_vertical m M hD hc hsymm hvert hx₀ hgs hax hg

/-- **[DDG23b, Remark 7.17], p. 31**, citing its [29], on axially symmetric slice domains `Ω_D`
with `D ∩ {Im z > 0}` simply connected (annuli about a real point, all vertically convex `D`), or
`n = 1`: `τ_{M+1}` is onto the axially monogenic functions, `n = 2m + 1`. -/
theorem remark_7_17_tau_simplyConnected (m M : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    (hsc : m = 0 ∨ IsSimplyConnected (D ∩ {z : ℂ | 0 < z.im}))
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain D))
    {a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceTau M m f) g (axialSliceDomain D ∩ {p | p.2 ≠ 0}) :=
  exists_polyFueterSceTau_eq_of_isSimplyConnected m M hD hc hsymm hx₀ hsc hg hax

/-- **[DDG23b, Remark 7.17], p. 31**, citing its [29], on axially symmetric slice domains `Ω_D`
with `D ∩ {Im z > 0}` simply connected, or `n = 1`: `C_{M+1}` is onto the polyanalytic monogenic
functions `∑_{k≤M} x₀ᵏ gₖ`, `gₖ` axially monogenic, `n = 2m + 1`. -/
theorem remark_7_17_C_simplyConnected (m M : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    (hsc : m = 0 ∨ IsSimplyConnected (D ∩ {z : ℂ | 0 < z.im}))
    {gs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hgs : ∀ k, SmoothCKMonogenicOnNhd (gs k) (axialSliceDomain D))
    {a b : Fin (M + 1) → Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : ∀ k, EqOn (gs k) (fun p => ∑ S, smoothAxial (2 * m + 1) (a k S) (b k S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D))
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : EqOn g (fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • gs k p) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceC D M m f) g (axialSliceDomain D) :=
  exists_polyFueterSceC_eq_of_isSimplyConnected m M hD hc hsymm hx₀ hsc hgs hax hg

/-- **[DDG23b, Remark 7.17], p. 31**, the counterexample: for odd `n = 2m + 1 ≥ 3`, on `Ω_D`,
`D = ℂ ∖ {±i}`, the axially monogenic `τ(arctan) = Δᵐ S_C[arctan]` is not `Δᵐ f` for any `f` slice
monogenic on `Ω_D`; `D ∩ {Im z > 0}` is not simply connected. -/
theorem remark_7_17_counterexample {m : ℕ} (hm : 1 ≤ m) :
    ∃ g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      SmoothCKMonogenicOnNhd g (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I}) ∧
      (∃ a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ,
        EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
          euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I})) ∧
      ∀ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        IsSliceMonogenicOn f (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I}) →
          ¬EqOn (smoothCKLaplacian^[m] f) g
            (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I} ∩ {p | p.2 ≠ 0}) :=
  exists_not_smoothCKLaplacian_iterate_eq_of_ne_I hm

/-- **[DDG23b, Remark 7.17], p. 31**, as printed, for `τ_{M+1}`: "`τ_{m+1}` is surjective" on every
axially symmetric slice domain fails — `n = 3`, `M = 0`, `D = ℂ ∖ {±i}`, `g = τ(arctan)`
(`remark_7_17_counterexample`). -/
theorem remark_7_17_tau_printed :
    ¬∀ (m M : ℕ) (D : Set ℂ), IsOpen D → IsPreconnected D → (∀ z ∈ D, conj z ∈ D) →
      ∀ x₀ : ℝ, (x₀ : ℂ) ∈ D →
      ∀ g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        SmoothCKMonogenicOnNhd g (axialSliceDomain D) →
      ∀ a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ,
        EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
          euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D) →
      ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
          EqOn (polyFueterSceTau M m f) g (axialSliceDomain D ∩ {p | p.2 ≠ 0}) :=
  not_forall_exists_polyFueterSceTau_eq

/-- **[DDG23b, Remark 7.17], p. 31**, as printed, for `C_{M+1}`: "`C_{m+1}` is surjective" on every
axially symmetric slice domain fails — `n = 3`, `M = 0`, `D = ℂ ∖ {±i}`, `g = τ(arctan)`. -/
theorem remark_7_17_C_printed :
    ¬∀ (m M : ℕ) (D : Set ℂ), IsOpen D → IsPreconnected D → (∀ z ∈ D, conj z ∈ D) →
      ∀ x₀ : ℝ, (x₀ : ℂ) ∈ D →
      ∀ gs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        (∀ k, SmoothCKMonogenicOnNhd (gs k) (axialSliceDomain D)) →
      ∀ a b : Fin (M + 1) → Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ,
        (∀ k, EqOn (gs k) (fun p => ∑ S, smoothAxial (2 * m + 1) (a k S) (b k S) p *
          euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) →
      ∀ g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        EqOn g (fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • gs k p) (axialSliceDomain D) →
      ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
          EqOn (polyFueterSceC D M m f) g (axialSliceDomain D) :=
  not_forall_exists_polyFueterSceC_eq

end CliffordAnalysis.DDG23b

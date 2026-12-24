/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterGegenbauerGenerating

/-!
# [DBPS14]: Generating functions of orthogonal polynomials in higher dimensions

H. De Bie, D. Peña Peña and F. Sommen, "Generating functions of orthogonal polynomials in higher
dimensions," *J. Approx. Theory* 178 (2014), 30–40, doi:10.1016/j.jat.2013.11.003 (read in the
preprint arXiv:1304.3493v1, 14 pp.; page numbers below are the preprint's).

The paper's claim-making statements, stated as the paper states them, each proved by one
declaration of the library. The setting: `ℝ_{0,m}` (`EuclideanCliffordAlgebra m`), the points
`(x₀, x)` of `ℝ^{m+1}` (`ℝ × EuclideanPoint m`), monogenicity for `∂ₓ₀ + ∂ₓ`
(`SmoothCKMonogenicOnNhd`), `r = |x|`, `ω = x/r`; a point `(x₀, r)` of the plane is
`Fin 2 → ℝ`, `D_r(n)` and `D^r(n)` are the iterates of `invCoordDeriv 1` and `derivInvCoord 1`, and
on a line their one-variable versions `invDeriv`, `derivInv`; `a_{j,n}` is `invCoordDerivCoeff n j`
(so `b_{j,n} = a_{j+1,n+1}`); `Ft[h(z), Pₖ(x)]` is `fueterTransform m k h Pₖ` on
`Ω = radialAxialDomain m (planeToC ⁻¹' Ξ)`; `D₊ⁿ Pₖ = H_{n,m}(Pₖ)` is `cliffordHermiteTwo n Pₖ`,
`C^{(α)}_{n,m}(Pₖ)` is `cliffordGegenbauerBall α n Pₖ`; `L_n^{(α)}` is `generalizedLaguerre α n`,
`P_n^{(α,β)}` is `jacobiP n α β`, `C_n^{(λ)}` is `gegenbauerPolynomial λ n`, `(a)_n` is
`(ascPochhammer ℝ n).eval a`; `(1 − |x|²)^α` is `ballGegenbauerWeight α`, the unit ball
`unitBallSq m`; `Q_n^{(β)}` is `onePlusSqDerivPoly β n`; the integer powers `xʲ` are
`cliffordVectorZPow x j`. "`F = CK[g]`" is read as: `F` is monogenic on an `x₀`-normal neighbourhood
`U` of the set `Ω` where `g` lives and `F(0, x) = g(x)` on `Ω` (`IsNormalCKExtension F g Ω U`), which
determines `F` (`IsNormalCKExtension.eqOn`); `CK[exp(−|x|²) Pₖ]` is the global
`ckGaussianSquareExtension m k Pₖ`. Values of Clifford-valued series are taken in coordinates
(`euclideanCliffordCoordinateEquiv`).

Where the formal statements depart from the paper:

* Lemma 1 is stated on `x ≠ 0` (the domain `Ω` of Fueter's theorem for the upper half plane), the
  part for `z⁻ⁿ` for `n ≥ 1` (at `n = 0` the printed `c_{3,0}` divides by `(−2)!!`; `z⁰` is the first
  part); the restriction to `x₀ = 0` of its proof is `fueterTransform_zero_fst`;
* Theorem 1 is stated off the axis, where `Ft` is defined;
* Theorem 2 is proved by restricting to `x₀ = 0`, not by applying `Ft` termwise to the binomial
  series (the identity of that proof is `proof_theorem_2_binomial`); it is stated for every CK
  extension on an `x₀`-normal neighbourhood of the unit ball, off the axis;
* Theorem 3 and Corollary 2 are stated for `2k + m ≥ 3`, every real `α`: for `m = 1` (where `k = 0`)
  the printed scalar sum `∑_{n=1}^{0}` is empty and the formula fails (`theorem_3_printed`); their
  sums are real, and the statement says so; Corollary 2 holds for `|x₀|` small, where the series (5)
  converges;
* Corollary 1 is stated for every `x₀` and `r > 0`, the right sides as convergent series;
* Remark 2 is stated as the polynomial identity
  `(2β − 2n + 1)_n Q_n^{(β)}(z) = (−2)ⁿ n! (β − n + 1)_n iⁿ C_n^{(β−n+1/2)}(iz)`; read literally
  ("`Q_n^{(β)}` is a multiple of `iⁿ C_n^{(β−n+1/2)}(iz)`") it fails when `C_n^{(β−n+1/2)} = 0`, e.g.
  `β = 3/2`, `n = 2` (`remark_2_printed`);
* not restated: the recollections of §1 (the Clifford algebra, the factorization of `Δ`), the general
  binomial theorem and the classical generating functions of the Laguerre and Jacobi polynomials,
  and Remark 1, a reference to [PS09].

This file is [DBPS14]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Complex Finset Polynomial
open scoped ContDiff Nat Real

open ClassicalAnalysis

namespace CliffordAnalysis.DBPS14

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## §1: introduction -/

/-- **[DBPS14, (1)], p. 2** ([BDS82, 14.2–14.4]): a function `g` analytic in an open `Ω ⊆ ℝᵐ` has a
monogenic extension on an `x₀`-normal neighbourhood of `Ω`, which near each `(0, x)` is
`∑ₙ (−x₀)ⁿ/n! ∂ₓⁿ g(x)`, in coordinates. -/
theorem equation_1 {m : ℕ} (hm : m ≠ 0) {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hg : ∀ y ∈ Ω, HasMultiPowerSeriesAt g y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      SmoothCKMonogenicOnNhd F U ∧ (∀ x ∈ Ω, F (0, x) = g x) ∧
        ∀ x ∈ Ω, ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun n => (t ^ n / n.factorial) • 𝔈 m (ckGenerated g n x)) (𝔈 m (F (t, x))) :=
  exists_ckExtension_hasSum_ckGenerated hm hΩ hg

/-- **[DBPS14, (1)], p. 2**: the CK extension is unique. -/
theorem equation_1_unique {m : ℕ} (hm : m ≠ 0)
    {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}
    {U₁ U₂ : Set (ℝ × EuclideanPoint m)} (h₁ : IsNormalCKExtension F₁ g Ω U₁)
    (h₂ : IsNormalCKExtension F₂ g Ω U₂) : EqOn F₁ F₂ (U₁ ∩ U₂) :=
  h₁.eqOn hm h₂

/-- **[DBPS14, p. 3]** ([Som00]): for odd `m` and `h = u + iv` holomorphic in an open `Ξ` of the
upper half plane, `Ft[h(z), Pₖ(x)] = Δ^{k+(m−1)/2}[(u(x₀, r) + ω v(x₀, r)) Pₖ(x)]` is monogenic in `Ω`. -/
theorem section_1_fueter {m k : ℕ} (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (fueterTransform m k h P) (radialAxialDomain m (planeToC ⁻¹' Ξ)) :=
  smoothCKMonogenicOnNhd_fueterTransform hm hΞ hΞpos hh hP

/-- **[DBPS14, p. 3]**: `H_{n+1,m}(Pₖ) = D₊ H_{n,m}(Pₖ)`, `D₊ = 2x − ∂ₓ`. -/
theorem section_1_hermite {m : ℕ} (n : ℕ) (f : CliffordPolynomial m) :
    cliffordHermiteTwo (n + 1) f =
      (2 : ℝ) • polynomialPosition (cliffordHermiteTwo n f) - polynomialDirac (cliffordHermiteTwo n f) :=
  cliffordHermiteTwo_succ n f

/-- **[DBPS14, p. 3]**: `D_α f = 2(α + 1) x f − (1 − |x|²) ∂ₓ f`. -/
theorem section_1_D_alpha {m : ℕ} (α : ℝ) (f : CliffordPolynomial m) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (-cliffordGegenbauerStep α f) x =
      (2 * (α + 1)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordPolynomialRealize m f x) -
        (1 - euclideanNormSq x) • cliffordPolynomialRealize m (polynomialDirac f) x :=
  realize_neg_cliffordGegenbauerStep α f x

/-- **[DBPS14, p. 3]**: `C^{(α)}_{n+1,m}(Pₖ) = D_α C^{(α+1)}_{n,m}(Pₖ)`, i.e.
`C^{(α)}_{n,m} = D_α D_{α+1} ⋯ D_{α+n−1}`. -/
theorem section_1_gegenbauer {m : ℕ} (α : ℝ) (n : ℕ) (f : CliffordPolynomial m) :
    cliffordGegenbauerBall α (n + 1) f = -cliffordGegenbauerStep α (cliffordGegenbauerBall (α + 1) n f) :=
  cliffordGegenbauerBall_succ α n f

/-- **[DBPS14, p. 3]**: `H_{n,m}(Pₖ) = H_{n,m,k}(x) Pₖ` with `H_{n,m,k}` a real polynomial of degree
at most `n` in the vector variable. -/
theorem section_1_hermite_polynomial {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ) :
    ∃ g : ℝ[X], g.natDegree ≤ n ∧ cliffordHermiteTwo n P = vecPolyAct g P :=
  cliffordHermiteTwo_eq_aeval hP hPm n

/-- **[DBPS14, p. 3]**: `C^{(α)}_{n,m}(Pₖ) = C^{(α)}_{n,m,k}(x) Pₖ` with `C^{(α)}_{n,m,k}` a real
polynomial of degree at most `n` in the vector variable. -/
theorem section_1_gegenbauer_polynomial {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (α : ℝ) (n : ℕ) :
    ∃ g : ℝ[X], g.natDegree ≤ n ∧ cliffordGegenbauerBall α n P = vecPolyAct g P :=
  cliffordGegenbauerBall_eq_aeval hP hPm α n

/-- **[DBPS14, (2)], p. 3**: `H_{2n,m,k}(x) = 2^{2n} n! L_n^{(k+m/2−1)}(|x|²)`. -/
theorem equation_2_even {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (n : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermiteTwo (2 * n) P) x =
      (2 ^ (2 * n) * n.factorial * (generalizedLaguerre (k + m / 2 - 1) n).eval
        (euclideanNormSq x)) • cliffordPolynomialRealize m P x :=
  realize_cliffordHermiteTwo_two_mul hP n x

/-- **[DBPS14, (2)], p. 3**: `H_{2n+1,m,k}(x) = 2^{2n+1} n! x L_n^{(k+m/2)}(|x|²)`. -/
theorem equation_2_odd {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (n : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermiteTwo (2 * n + 1) P) x =
      (2 ^ (2 * n + 1) * n.factorial * (generalizedLaguerre (k + m / 2) n).eval
        (euclideanNormSq x)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordPolynomialRealize m P x) :=
  realize_cliffordHermiteTwo_two_mul_add_one hP n x

/-- **[DBPS14, (3)], p. 3**: `C^{(α)}_{2n,m,k}(x) = 2^{2n} n! (α + n + 1)_n
P_n^{(k+m/2−1, α)}(1 − 2|x|²)`. -/
theorem equation_3_even {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordGegenbauerBall α (2 * n) P) x =
      (2 ^ (2 * n) * n.factorial * (ascPochhammer ℝ n).eval (α + n + 1) *
        (jacobiP n (k + m / 2 - 1) α).eval (1 - 2 * euclideanNormSq x)) •
        cliffordPolynomialRealize m P x :=
  realize_cliffordGegenbauerBall_two_mul hP α n x

/-- **[DBPS14, (3)], p. 3**: `C^{(α)}_{2n+1,m,k}(x) = 2^{2n+1} n! (α + n + 1)_{n+1} x
P_n^{(k+m/2, α)}(1 − 2|x|²)`. -/
theorem equation_3_odd {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordGegenbauerBall α (2 * n + 1) P) x =
      (2 ^ (2 * n + 1) * n.factorial * (ascPochhammer ℝ (n + 1)).eval (α + n + 1) *
        (jacobiP n (k + m / 2) α).eval (1 - 2 * euclideanNormSq x)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordPolynomialRealize m P x) :=
  realize_cliffordGegenbauerBall_two_mul_add_one hP α n x

/-- **[DBPS14, (4)], p. 4**: `CK[exp(−|x|²) Pₖ](x₀, x) = exp(−|x|²) ∑ₙ x₀ⁿ/n! H_{n,m}(Pₖ)(x)`, the
series converging at every point, `m ≥ 1`. -/
theorem equation_4 {m k : ℕ} (hm : 1 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℝ × EuclideanPoint m) :
    HasSum (fun n => (p.1 ^ n / n.factorial) • 𝔈 m (Real.exp (-euclideanNormSq p.2) •
        cliffordPolynomialRealize m (cliffordHermiteTwo n P) p.2))
      (𝔈 m (ckGaussianSquareExtension m k P p)) :=
  hasSum_ckGaussianSquareExtension hm hP p

/-- **[DBPS14, (4)], p. 4**: `ckGaussianSquareExtension m k Pₖ` is the CK extension of
`exp(−|x|²) Pₖ` on `ℝ^{m+1}`. -/
theorem equation_4_ck {m k : ℕ} (hm : 1 ≤ m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    IsNormalCKExtension (ckGaussianSquareExtension m k P)
      (fun x => Real.exp (-euclideanNormSq x) • cliffordPolynomialRealize m P x) univ univ :=
  isNormalCKExtension_ckGaussianSquareExtension hm hP

/-- **[DBPS14, (5)], p. 4**: `(1 − |x|²)^α Pₖ` has a CK extension on an `x₀`-normal neighbourhood of
the unit ball, which near each `(0, x)` is `∑ₙ x₀ⁿ/n! (1 − |x|²)^{α−n} C^{(α−n)}_{n,m}(Pₖ)(x)`. -/
theorem equation_5 {m : ℕ} (hm : m ≠ 0) (α : ℝ) (P : CliffordPolynomial m) :
    ∃ U F, IsNormalCKExtension F
        (fun x => ballGegenbauerWeight α x • cliffordPolynomialRealize m P x) (unitBallSq m) U ∧
      ∀ x ∈ unitBallSq m, ∃ r > 0, ∀ t : ℝ, |t| < r →
        HasSum (fun n : ℕ => (t ^ n / n.factorial) • 𝔈 m (ballGegenbauerWeight (α - n) x •
            cliffordPolynomialRealize m (cliffordGegenbauerBall (α - n) n P) x))
          (𝔈 m (F (t, x))) :=
  exists_isNormalCKExtension_ballGegenbauerWeight hm α P

/-! ## §2: Fueter's theorem -/

/-- **[DBPS14, (6)], p. 4** ([PQS06]): `Ft[h(z), Pₖ] = (2k + m − 1)!! (D_r(K)[u] + ω D^r(K)[v]) Pₖ`,
`K = k + (m − 1)/2`, in `Ω`. -/
theorem equation_6 {m k : ℕ} (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    EqOn (fueterTransform m k h P)
      (radialAxialMul m
        (fun t => ((2 * k + m - 1)‼ : ℝ) * (invCoordDeriv 1)^[k + (m - 1) / 2] (holPlaneRe h) t)
        (fun t => ((2 * k + m - 1)‼ : ℝ) * (derivInvCoord 1)^[k + (m - 1) / 2] (holPlaneIm h) t)
        (cliffordPolynomialRealize m P)) (radialAxialDomain m (planeToC ⁻¹' Ξ)) :=
  fueterTransform_eqOn hm hΞ hΞpos hh hP

/-- **[DBPS14, (7)], p. 4**: `D_r(n)[u] = ∑_{j=1}^n a_{j,n} r^{j−2n} ∂ᵣʲ u`, in the form
`∑_{j ≤ n} a_{j,n} ∂ᵣʲ u/r^{2n−j}` (`a_{0,n} = 0` for `n ≥ 1`). -/
theorem equation_7 {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t 1 ≠ 0)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] u)
      (fun t => ∑ j ∈ range (n + 1), invCoordDerivCoeff n j * (coordDeriv 1)^[j] u t /
        t 1 ^ (2 * n - j)) Ω :=
  invCoordDeriv_iterate_eqOn_sum hΩ hj hu n

/-- **[DBPS14, p. 5]**: `a_{1,n+1} = −(2n − 1) a_{1,n}`, `n ≥ 1`. -/
theorem section_2_coeff_one {n : ℕ} (hn : 1 ≤ n) :
    invCoordDerivCoeff (n + 1) 1 = -(2 * (n : ℝ) - 1) * invCoordDerivCoeff n 1 :=
  invCoordDerivCoeff_succ_one hn

/-- **[DBPS14, p. 5]**: `a_{j,n+1} = a_{j−1,n} − (2n − j) a_{j,n}`, `j = 2, …, n`. -/
theorem section_2_coeff_rec {n j : ℕ} (hj : 2 ≤ j) :
    invCoordDerivCoeff (n + 1) j = invCoordDerivCoeff n (j - 1) - (2 * (n : ℝ) - j) * invCoordDerivCoeff n j := by
  rw [invCoordDerivCoeff_succ hj]; ring

/-- **[DBPS14, p. 5]**: `a_{n,n} = 1`. -/
theorem section_2_coeff_self (n : ℕ) : invCoordDerivCoeff n n = 1 :=
  invCoordDerivCoeff_self n

/-- **[DBPS14, p. 5]**: `a_{j,n} = (−1)^{n+j} (2n − j − 1)!/(2^{n−j} (n − j)! (j − 1)!)`, `1 ≤ j ≤ n`. -/
theorem section_2_coeff_closed {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    invCoordDerivCoeff n j =
      (-1) ^ (n + j) * ((2 * n - j - 1)! : ℝ) / (2 ^ (n - j) * ((n - j)! : ℝ) * ((j - 1)! : ℝ)) :=
  invCoordDerivCoeff_eq_closed hj hjn

/-- **[DBPS14, (8)], p. 5**: `D^r(n)[v] = ∑_{j=0}^n b_{j,n} r^{j−2n} ∂ᵣʲ v`, `b_{j,n} = a_{j+1,n+1}`. -/
theorem equation_8 {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t 1 ≠ 0)
    {v : (Fin 2 → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n] v)
      (fun t => ∑ j ∈ range (n + 1), invCoordDerivCoeff (n + 1) (j + 1) * (coordDeriv 1)^[j] v t /
        t 1 ^ (2 * n - j)) Ω :=
  derivInvCoord_iterate_eqOn_sum hΩ hj hv n

/-- **[DBPS14, (8)], p. 5**: `b_{j,n} = a_{j+1,n+1} = (−1)^{n+j} (2n − j)!/(2^{n−j} (n − j)! j!)`. -/
theorem equation_8_coeff {n j : ℕ} (hj : j ≤ n) :
    invCoordDerivCoeff (n + 1) (j + 1) =
      (-1) ^ (n + j) * ((2 * n - j)! : ℝ) / (2 ^ (n - j) * ((n - j)! : ℝ) * (j ! : ℝ)) :=
  invCoordDerivCoeff_succ_succ_eq_closed hj

/-- **[DBPS14, p. 5]** ([KF49]): the `(−1)^{n+j} b_{j,n}` are the coefficients of the Bessel
polynomial of degree `n`: `(−1)^{n+j} b_{j,n}` is the coefficient of `x^{n−j}`. -/
theorem section_2_bessel {n j : ℕ} (hj : j ≤ n) :
    (besselPolynomial n).coeff (n - j) = (-1) ^ (n + j) * invCoordDerivCoeff (n + 1) (j + 1) :=
  besselPolynomial_coeff_eq_invCoordDerivCoeff hj

/-- **[DBPS14, (9)], p. 5**: `D_r(n)[fg] = ∑_j C(n, j) D_r(n − j)[f] D_r(j)[g]`. -/
theorem equation_9 {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t 1 ≠ 0)
    {f g : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] (fun t => f t * g t))
      (fun t => ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (invCoordDeriv 1)^[n - j] f t *
        (invCoordDeriv 1)^[j] g t) Ω :=
  invCoordDeriv_iterate_mul_eqOn hΩ hj hf hg n

/-- **[DBPS14, (10)], p. 5**: `D^r(n)[fg] = ∑_j C(n, j) D_r(n − j)[f] D^r(j)[g]`. -/
theorem equation_10 {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t 1 ≠ 0)
    {f g : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n] (fun t => f t * g t))
      (fun t => ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (invCoordDeriv 1)^[n - j] f t *
        (derivInvCoord 1)^[j] g t) Ω :=
  derivInvCoord_iterate_mul_eqOn hΩ hj hf hg n

/-- **[DBPS14, p. 5]**: `Ft[c₁h₁ + c₂h₂, Pₖ] = c₁ Ft[h₁, Pₖ] + c₂ Ft[h₂, Pₖ]`, `c₁, c₂ ∈ ℝ`. -/
theorem section_2_linear {m k : ℕ} (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {h₁ h₂ : ℂ → ℂ} (hh₁ : DifferentiableOn ℂ h₁ Ξ)
    (hh₂ : DifferentiableOn ℂ h₂ Ξ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (c₁ c₂ : ℝ) :
    EqOn (fueterTransform m k (fun z => c₁ * h₁ z + c₂ * h₂ z) P)
      (c₁ • fueterTransform m k h₁ P + c₂ • fueterTransform m k h₂ P)
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) :=
  fueterTransform_linear hm hΞ hΞpos hh₁ hh₂ hP c₁ c₂

/-- **[DBPS14, p. 6]**, proof of Lemma 1: `u(x, y) = ∑_j (−1)ʲ C(n, 2j) x^{n−2j} y^{2j}` for
`h(z) = zⁿ`. -/
theorem proof_lemma_1_re (n : ℕ) (s : Fin 2 → ℝ) :
    holPlaneRe (· ^ n) s =
      ∑ j ∈ range (n / 2 + 1), (-1) ^ j * (n.choose (2 * j) : ℝ) * s 0 ^ (n - 2 * j) * s 1 ^ (2 * j) :=
  holPlaneRe_pow n s

/-- **[DBPS14, p. 6]**, proof of Lemma 1: `v(x, y) = ∑_j (−1)ʲ C(n, 2j + 1) x^{n−(2j+1)} y^{2j+1}`. -/
theorem proof_lemma_1_im (n : ℕ) (s : Fin 2 → ℝ) :
    holPlaneIm (· ^ n) s =
      ∑ j ∈ range ((n + 1) / 2), (-1) ^ j * (n.choose (2 * j + 1) : ℝ) * s 0 ^ (n - (2 * j + 1)) *
        s 1 ^ (2 * j + 1) :=
  holPlaneIm_pow n s

/-- **[DBPS14, p. 6]**, proof of Lemma 1: on `x₀ = 0`,
`Ft[h, Pₖ](0, x) = (2k + m − 1)!! (D_r(K)[Re h(ir)] + ω D^r(K)[Im h(ir)]) Pₖ(x)`. -/
theorem proof_lemma_1_restriction {m k : ℕ} (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {x : EuclideanPoint m}
    (hx : ((0 : ℝ), x) ∈ radialAxialDomain m (planeToC ⁻¹' Ξ)) :
    fueterTransform m k h P (0, x) =
      ((((2 * k + m - 1)‼ : ℝ) * invDeriv^[k + (m - 1) / 2] (fun σ => (h (σ * I)).re)
          (√(euclideanNormSq x))) • (1 : EuclideanCliffordAlgebra m) +
        (((2 * k + m - 1)‼ : ℝ) * derivInv^[k + (m - 1) / 2] (fun σ => (h (σ * I)).im)
          (√(euclideanNormSq x))) •
          ((√(euclideanNormSq x))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x)) *
        cliffordPolynomialRealize m P x :=
  fueterTransform_zero_fst hm hΞ hΞpos hh hP hx

/-- **[DBPS14, Lemma 1], p. 5**, `n < 2k + m − 1`: `Ft[zⁿ, Pₖ] = 0`. -/
theorem lemma_1_pow_low {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {n : ℕ} (hn : n < 2 * k + m - 1) :
    fueterTransform m k (· ^ n) P = 0 :=
  fueterTransform_pow_eq_zero hm hP hn

/-- **[DBPS14, Lemma 1], p. 5**, `n ≥ 2k + m − 1`: `Ft[zⁿ, Pₖ] = c_{1,n} CK[x^{n−(2k+m−1)} Pₖ]` on
`x ≠ 0`, `c_{1,n} = (−2)^{k+(m−1)/2} (2k + m − 1)!! ⌊n/2⌋!/(⌊n/2⌋ − (k + (m − 1)/2))!`. -/
theorem lemma_1_pow {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {n : ℕ} (hn : 2 * k + m - 1 ≤ n) :
    IsNormalCKExtension (fueterTransform m k (· ^ n) P)
      (fun x => ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) * ((n / 2)! : ℝ) /
          ((n / 2 - (k + (m - 1) / 2))! : ℝ)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (n - (2 * k + m - 1)) *
          cliffordPolynomialRealize m P x))
      {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) :=
  isNormalCKExtension_fueterTransform_pow hm hP hn

/-- **[DBPS14, Lemma 1], p. 5**: `Ft[izⁿ, Pₖ] = (−1)^{k+(m−1)/2} (2k + m − 1)!! c_{2,n} CK[x^{n−(2k+m−2)}/r Pₖ]` on `x ≠ 0`,
`c_{2,n} = ∏_{j=1}^{k+(m−1)/2} (n − (2j − 1))` for even `n`, `∏_{j=0}^{k+(m−3)/2} (n − 2j)` for odd `n`. -/
theorem lemma_1_I_mul_pow {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (n : ℕ) :
    IsNormalCKExtension (fueterTransform m k (fun z => I * z ^ n) P)
      (fun x => ((-1) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
          (if Even n then ∏ j ∈ Icc 1 (k + (m - 1) / 2), ((n : ℝ) - (2 * j - 1))
            else ∏ j ∈ range (k + (m - 1) / 2), ((n : ℝ) - 2 * j))) •
        ((√(euclideanNormSq x))⁻¹ • cliffordVectorZPow x ((n : ℤ) - (2 * k + m - 2)) *
          cliffordPolynomialRealize m P x))
      {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) :=
  isNormalCKExtension_fueterTransform_I_mul_pow hm hP n

/-- **[DBPS14, Lemma 1], p. 6**: `Ft[z⁻ⁿ, Pₖ] = (2k + m − 1)!! c_{3,n} CK[x^{−(n+2k+m−1)} Pₖ]` on `x ≠ 0`, `n ≥ 1`,
`c_{3,n} = (n + 2k + m − 3)!!/(n − 2)!!` for even `n`, `(n + 2k + m − 2)!!/(n − 1)!!` for odd `n`. -/
theorem lemma_1_inv_pow {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {n : ℕ} (hn : 1 ≤ n) :
    IsNormalCKExtension (fueterTransform m k (fun z => (z ^ n)⁻¹) P)
      (fun x => (((2 * k + m - 1)‼ : ℝ) *
          (if Even n then ((n + 2 * k + m - 3)‼ : ℝ) / ((n - 2)‼ : ℝ)
            else ((n + 2 * k + m - 2)‼ : ℝ) / ((n - 1)‼ : ℝ))) •
        (cliffordVectorZPow x (-((n : ℤ) + 2 * k + m - 1)) * cliffordPolynomialRealize m P x))
      {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) :=
  isNormalCKExtension_fueterTransform_inv_pow hm hP hn

/-- **[DBPS14, Lemma 1], p. 6**: `Ft[iz⁻ⁿ, Pₖ] = (2k + m − 1)!! c_{4,n} CK[x^{−(n+2k+m−2)}/r Pₖ]` on `x ≠ 0`,
`c_{4,n} = (n + 2k + m − 2)!!/(n − 1)!!` for even `n`, `(n + 2k + m − 3)!!/(n − 2)!!` for odd `n`. -/
theorem lemma_1_I_mul_inv_pow {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (n : ℕ) :
    IsNormalCKExtension (fueterTransform m k (fun z => I * (z ^ n)⁻¹) P)
      (fun x => (((2 * k + m - 1)‼ : ℝ) *
          (if Even n then ((n + 2 * k + m - 2)‼ : ℝ) / ((n - 1)‼ : ℝ)
            else ((n + 2 * k + m - 3)‼ : ℝ) / ((n - 2)‼ : ℝ))) •
        ((√(euclideanNormSq x))⁻¹ • cliffordVectorZPow x (-((n : ℤ) + 2 * k + m - 2)) *
          cliffordPolynomialRealize m P x))
      {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) :=
  isNormalCKExtension_fueterTransform_I_mul_inv_pow hm hP n

/-- **[DBPS14, p. 7]**: `D_r(n) exp(x₀² − r²) = (−2)ⁿ exp(x₀² − r²)`. -/
theorem section_3_gaussian (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.exp (s 0 ^ 2 - s 1 ^ 2)))
      (fun s => (-2) ^ n * Real.exp (s 0 ^ 2 - s 1 ^ 2)) {s | s 1 ≠ 0} :=
  invCoordDeriv_iterate_gaussianSq n

/-- **[DBPS14, p. 7]**: `D_r(n)[exp(x₀² − r²) cos(2x₀r)] = exp(x₀² − r²) ∑_j C(n, j)(−2)^{n−j} D_r(j)[cos(2x₀r)]`. -/
theorem section_3_leibniz_cos (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n]
        (fun s : Fin 2 → ℝ => Real.exp (s 0 ^ 2 - s 1 ^ 2) * Real.cos (2 * s 0 * s 1)))
      (fun s => Real.exp (s 0 ^ 2 - s 1 ^ 2) * ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * (-2) ^ (n - j) *
          (invCoordDeriv 1)^[j] (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)) s)
      {s | s 1 ≠ 0} :=
  invCoordDeriv_iterate_gaussianSq_mul_cos n

/-- **[DBPS14, p. 7]**: `D^r(n)[exp(x₀² − r²) sin(2x₀r)] = exp(x₀² − r²) ∑_j C(n, j)(−2)^{n−j} D^r(j)[sin(2x₀r)]`. -/
theorem section_3_leibniz_sin (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n]
        (fun s : Fin 2 → ℝ => Real.exp (s 0 ^ 2 - s 1 ^ 2) * Real.sin (2 * s 0 * s 1)))
      (fun s => Real.exp (s 0 ^ 2 - s 1 ^ 2) * ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * (-2) ^ (n - j) *
          (derivInvCoord 1)^[j] (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)) s)
      {s | s 1 ≠ 0} :=
  derivInvCoord_iterate_gaussianSq_mul_sin n

/-- **[DBPS14, p. 8]**: `Ft[exp(z²), Pₖ]/(2k + m − 1)!! = exp(x₀² − r²)(∑_j C(K, j)(−2)^{K−j} D_r(j)[cos(2x₀r)]
+ ω ∑_j C(K, j)(−2)^{K−j} D^r(j)[sin(2x₀r)]) Pₖ`, off the axis. -/
theorem section_3_fueter_exp_sq {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m k (fun z => Complex.exp (z ^ 2)) P p =
      (((2 * k + m - 1)‼ : ℝ) * Real.exp (p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2)) •
        ((∑ j ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose j : ℝ) *
            (-2) ^ (k + (m - 1) / 2 - j) * (invCoordDeriv 1)^[j]
              (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
              (1 : EuclideanCliffordAlgebra m) +
          (∑ j ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose j : ℝ) *
            (-2) ^ (k + (m - 1) / 2 - j) * (derivInvCoord 1)^[j]
              (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
            ((√(euclideanNormSq p.2))⁻¹ •
              CliffordAlgebra.ι (euclideanQuadraticForm m) p.2)) * cliffordPolynomialRealize m P p.2 :=
  fueterTransform_exp_sq hm hP hp

/-- **[DBPS14, p. 8]**: `D_r(n)[cos(2x₀r)] = ∑_{j=1}^n (−1)^{n+j} (2n − j − 1)!/(2^{n−2j} (n − j)! (j − 1)!) x₀ʲ/r^{2n−j} cos(2x₀r + jπ/2)`. -/
theorem section_3_cos {t : Fin 2 → ℝ} {n : ℕ} (hn : 1 ≤ n) (ht : t 1 ≠ 0) :
    (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)) t =
      ∑ j ∈ Finset.Icc 1 n, (-1) ^ (n + j) * ((2 * n - j - 1)! : ℝ) /
        ((2 : ℝ) ^ ((n : ℤ) - 2 * j) * ((n - j)! : ℝ) * ((j - 1)! : ℝ)) *
          t 0 ^ j / t 1 ^ (2 * n - j) * Real.cos (2 * t 0 * t 1 + j * π / 2) :=
  invCoordDeriv_iterate_cos_two_mul hn ht

/-- **[DBPS14, p. 8]**: `D^r(n)[sin(2x₀r)] = ∑_{j=0}^n (−1)^{n+j} (2n − j)!/(2^{n−2j} (n − j)! j!) x₀ʲ/r^{2n−j} sin(2x₀r + jπ/2)`. -/
theorem section_3_sin {t : Fin 2 → ℝ} (n : ℕ) (ht : t 1 ≠ 0) :
    (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)) t =
      ∑ j ∈ range (n + 1), (-1) ^ (n + j) * ((2 * n - j)! : ℝ) /
        ((2 : ℝ) ^ ((n : ℤ) - 2 * j) * ((n - j)! : ℝ) * (j ! : ℝ)) *
          t 0 ^ j / t 1 ^ (2 * n - j) * Real.sin (2 * t 0 * t 1 + j * π / 2) :=
  derivInvCoord_iterate_sin_two_mul n ht

/-- **[DBPS14, p. 8]**: `Ft[exp(z²), Pₖ](0, x) = (−2)^{k+(m−1)/2} (2k + m − 1)!! exp(−|x|²) Pₖ(x)`. -/
theorem section_3_restriction {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {x : EuclideanPoint m} (hx : x ≠ 0) :
    fueterTransform m k (fun z => Complex.exp (z ^ 2)) P (0, x) =
      ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) * Real.exp (-euclideanNormSq x)) •
        cliffordPolynomialRealize m P x :=
  fueterTransform_exp_sq_zero_fst hm hP hx

/-- **[DBPS14, Theorem 1], p. 7**: for odd `m`, off the axis,
`CK[exp(−|x|²) Pₖ] = Ft[exp(z²), Pₖ]/((−2)^{k+(m−1)/2} (2k + m − 1)!!)`. -/
theorem theorem_1 {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    ckGaussianSquareExtension m k P p =
      ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ))⁻¹ •
        fueterTransform m k (fun z => Complex.exp (z ^ 2)) P p :=
  ckGaussianSquareExtension_eq_fueterTransform hm hP hp

/-- **[DBPS14, Theorem 1], p. 7**: `CK[exp(−|x|²) Pₖ] = exp(x₀² − r²)(∑_j C(K, j)(−2)^{−j} D_r(j)[cos(2x₀r)]
+ ω ∑_j C(K, j)(−2)^{−j} D^r(j)[sin(2x₀r)]) Pₖ`, off the axis. -/
theorem theorem_1_closed {m k : ℕ} (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    ckGaussianSquareExtension m k P p =
      Real.exp (p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) •
        ((∑ j ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose j : ℝ) *
            ((-2) ^ j)⁻¹ * (invCoordDeriv 1)^[j]
              (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
              (1 : EuclideanCliffordAlgebra m) +
          (∑ j ∈ range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose j : ℝ) *
            ((-2) ^ j)⁻¹ * (derivInvCoord 1)^[j]
              (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)) ![p.1, √(euclideanNormSq p.2)]) •
            ((√(euclideanNormSq p.2))⁻¹ •
              CliffordAlgebra.ι (euclideanQuadraticForm m) p.2)) * cliffordPolynomialRealize m P p.2 :=
  ckGaussianSquareExtension_eq hm hP hp

/-- **[DBPS14, p. 8]**, `m = 3`, `Pₖ = 1`: `CK[exp(−|x|²)] = exp(x₀² − r²)(cos(2x₀r) + (x₀/r) sin(2x₀r)
+ ω(sin(2x₀r) + sin(2x₀r)/(2r²) − (x₀/r) cos(2x₀r)))`, off the axis. -/
theorem section_3_three {p : ℝ × EuclideanPoint 3} (hp : p.2 ≠ 0) :
    ckGaussianSquareExtension 3 0 1 p =
      Real.exp (p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) •
        ((Real.cos (2 * p.1 * √(euclideanNormSq p.2)) +
            p.1 / √(euclideanNormSq p.2) * Real.sin (2 * p.1 * √(euclideanNormSq p.2))) •
            (1 : EuclideanCliffordAlgebra 3) +
          (Real.sin (2 * p.1 * √(euclideanNormSq p.2)) +
              Real.sin (2 * p.1 * √(euclideanNormSq p.2)) / (2 * √(euclideanNormSq p.2) ^ 2) -
            p.1 / √(euclideanNormSq p.2) * Real.cos (2 * p.1 * √(euclideanNormSq p.2))) •
            ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 3) p.2)) :=
  ckGaussianSquareExtension_three hp

/-- **[DBPS14, Corollary 1 (i)], p. 9**: `∑_{n=0}^K C(K, n)(−2)^{−n} D_r(n)[cos(2x₀r)]
= exp(−x₀²) ∑ₙ 2^{2n} n! x₀^{2n}/(2n)! L_n^{(k+m/2−1)}(r²)`. -/
theorem corollary_1_i {m : ℕ} (hm : Odd m) (k : ℕ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => Real.exp (-x₀ ^ 2) * (2 ^ (2 * n) * n.factorial * x₀ ^ (2 * n) /
        (2 * n).factorial * (generalizedLaguerre (k + m / 2 - 1) n).eval (r ^ 2)))
      (∑ n ∈ Finset.range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose n : ℝ) *
        ((-2) ^ n)⁻¹ * (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1))
          ![x₀, r]) :=
  hasSum_laguerre_cos hm k x₀ hr

/-- **[DBPS14, Corollary 1 (ii)], p. 9**: `∑_{n=0}^K C(K, n)(−2)^{−n} D^r(n)[sin(2x₀r)]
= exp(−x₀²) ∑ₙ 2^{2n+1} n! x₀^{2n+1}/(2n + 1)! r L_n^{(k+m/2)}(r²)`. -/
theorem corollary_1_ii {m : ℕ} (hm : Odd m) (k : ℕ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => Real.exp (-x₀ ^ 2) * (2 ^ (2 * n + 1) * n.factorial * x₀ ^ (2 * n + 1) /
        (2 * n + 1).factorial * r * (generalizedLaguerre (k + m / 2) n).eval (r ^ 2)))
      (∑ n ∈ Finset.range (k + (m - 1) / 2 + 1), ((k + (m - 1) / 2).choose n : ℝ) *
        ((-2) ^ n)⁻¹ * (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1))
          ![x₀, r]) :=
  hasSum_laguerre_sin hm k x₀ hr

/-- **[DBPS14, p. 9]**, on `x₀ = 0`: `Ft[(1 + z²)^{α+K}, Pₖ](0, x) = (−2)^K (2k + m − 1)!! ∏_{j=1}^K (α + j)
(1 − |x|²)^α Pₖ(x)`, `0 < |x| < 1`. -/
theorem section_4_restriction {m k : ℕ} (hm : Odd m) (α : ℝ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {x : EuclideanPoint m} (hx : x ≠ 0)
    (hx1 : euclideanNormSq x < 1) :
    fueterTransform m k (fun z => (1 + z ^ 2) ^ ((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ)) P (0, x) =
      ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
          ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) •
        (ballGegenbauerWeight α x • cliffordPolynomialRealize m P x) :=
  fueterTransform_one_add_sq_cpow_zero_fst hm α hP hx hx1

/-- **[DBPS14, Theorem 2], p. 9**: `Ft[(1 + z²)^{α+k+(m−1)/2}, Pₖ] = (−2)^{k+(m−1)/2} (2k + m − 1)!!
∏_{j=1}^{k+(m−1)/2} (α + j) CK[(1 − |x|²)^α Pₖ]`, off the axis. -/
theorem theorem_2 {m k : ℕ} (hm : Odd m) (α : ℝ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {U : Set (ℝ × EuclideanPoint m)}
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : IsNormalCKExtension F (fun x => ballGegenbauerWeight α x • cliffordPolynomialRealize m P x)
      (unitBallSq m) U) :
    EqOn (fueterTransform m k (fun z => (1 + z ^ 2) ^ ((α + (k + (m - 1) / 2 : ℕ) : ℝ) : ℂ)) P)
      (fun q => ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
          ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) • F q) (U ∩ {q | q.2 ≠ 0}) :=
  fueterTransform_one_add_sq_cpow_eqOn hm α hP hF

/-- **[DBPS14, p. 10]**, proof of Theorem 2: `C(α + K, n + K) (n + K)!/n! = ∏_{j=1}^K (α + j) C(α, n)`. -/
theorem proof_theorem_2_binomial (α : ℝ) (K n : ℕ) :
    Ring.choose (α + K) (n + K) * ((n + K)! : ℝ) / (n ! : ℝ) =
      (∏ j ∈ Finset.Icc 1 K, (α + j)) * Ring.choose α n :=
  ringChoose_add_mul α K n

/-- **[DBPS14, p. 10]**: `∂_yⁿ u = (iⁿ/2)(∂_zⁿ h + (−1)ⁿ \overline{∂_zⁿ h})`. -/
theorem section_4_dy_u {Ξ : Set ℂ} {f : ℂ → ℂ} (hΞ : IsOpen Ξ) (hf : DifferentiableOn ℂ f Ξ)
    (n : ℕ) {t : Fin 2 → ℝ} (ht : t ∈ planeToC ⁻¹' Ξ) :
    (((coordDeriv 1)^[n] (holPlaneRe f) t : ℝ) : ℂ) =
      I ^ n / 2 * (iteratedDeriv n f (planeToC t) +
        (-1) ^ n * starRingEnd ℂ (iteratedDeriv n f (planeToC t))) :=
  coordDeriv_one_iterate_holPlaneRe_eq hΞ hf n ht

/-- **[DBPS14, p. 10]**: `∂_yⁿ v = −(i^{n+1}/2)(∂_zⁿ h + (−1)^{n+1} \overline{∂_zⁿ h})`. -/
theorem section_4_dy_v {Ξ : Set ℂ} {f : ℂ → ℂ} (hΞ : IsOpen Ξ) (hf : DifferentiableOn ℂ f Ξ)
    (n : ℕ) {t : Fin 2 → ℝ} (ht : t ∈ planeToC ⁻¹' Ξ) :
    (((coordDeriv 1)^[n] (holPlaneIm f) t : ℝ) : ℂ) =
      -(I ^ (n + 1)) / 2 * (iteratedDeriv n f (planeToC t) +
        (-1) ^ (n + 1) * starRingEnd ℂ (iteratedDeriv n f (planeToC t))) :=
  coordDeriv_one_iterate_holPlaneIm_eq hΞ hf n ht

/-- **[DBPS14, p. 10]**: `∂_zⁿ (1 + z²)^β = (1 + z²)^{β−n} Q_n^{(β)}(z)`. -/
theorem section_4_derivative (β : ℝ) (n : ℕ) {z : ℂ} (hz : 1 + z ^ 2 ∈ slitPlane) :
    iteratedDeriv n (fun w : ℂ => (1 + w ^ 2) ^ (β : ℂ)) z =
      (1 + z ^ 2) ^ ((β : ℂ) - n) * aeval z (onePlusSqDerivPoly β n) :=
  iteratedDeriv_one_add_sq_cpow β n hz

/-- **[DBPS14, p. 10]**: `Q_{n+1}^{(β)} = 2(β − n) z Q_n^{(β)} + (1 + z²) ∂_z Q_n^{(β)}`, `Q_0^{(β)} = 1`. -/
theorem section_4_recurrence (β : ℝ) (n : ℕ) :
    onePlusSqDerivPoly β (n + 1) = C (2 * (β - n)) * X * onePlusSqDerivPoly β n +
      (1 + X ^ 2) * derivative (onePlusSqDerivPoly β n) :=
  onePlusSqDerivPoly_succ β n

/-- **[DBPS14, Remark 2], p. 10**, exactly: `(2β − 2n + 1)_n Q_n^{(β)}(z) = (−2)ⁿ n! (β − n + 1)_n iⁿ C_n^{(β−n+1/2)}(iz)`. -/
theorem remark_2 (β : ℝ) (n : ℕ) (z : ℂ) :
    (((ascPochhammer ℝ n).eval (2 * β - 2 * n + 1) : ℝ) : ℂ) * aeval z (onePlusSqDerivPoly β n) =
      (((-2) ^ n * n.factorial * (ascPochhammer ℝ n).eval (β - n + 1) : ℝ) : ℂ) * I ^ n *
        aeval (I * z) (gegenbauerPolynomial (β - n + 1 / 2) n) :=
  onePlusSqDerivPoly_eq_gegenbauer β n z

/-- **[DBPS14, Remark 2], p. 10, as printed**, fails: `Q_2^{(3/2)}(z) = 3(2z² + 1)` is not a multiple of
`i² C_2^{(0)}(iz) = 0`. -/
theorem remark_2_printed :
    ¬ ∃ c : ℂ, ∀ z : ℂ, aeval z (onePlusSqDerivPoly (3 / 2) 2) =
      c * I ^ 2 * aeval (I * z) (gegenbauerPolynomial (3 / 2 - 2 + 1 / 2) 2) :=
  onePlusSqDerivPoly_ne_printed

/-- **[DBPS14, Theorem 3], p. 11**, `2k + m ≥ 3`: `2^{k+(m+1)/2} ∏_{n=1}^K (α + n) CK[(1 − |x|²)^α Pₖ] = (A + ωB) Pₖ`
with the printed sums `A`, `B`, which are real; off the axis. -/
theorem theorem_3 {m k : ℕ} (hm : Odd m) (hk : 3 ≤ 2 * k + m) (α : ℝ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {U : Set (ℝ × EuclideanPoint m)} {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : IsNormalCKExtension F (fun x => ballGegenbauerWeight α x • cliffordPolynomialRealize m P x)
      (unitBallSq m) U) {p : ℝ × EuclideanPoint m} (hpU : p ∈ U) (hp : p.2 ≠ 0) :
    (2 ^ (k + (m + 1) / 2) * ∏ n ∈ Icc 1 (k + (m - 1) / 2), (α + n)) • F p =
        ((gegenbauerClosedScalar m k α p.1 √(euclideanNormSq p.2)).re • (1 : EuclideanCliffordAlgebra m) +
          (gegenbauerClosedVector m k α p.1 √(euclideanNormSq p.2)).re •
            ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) p.2)) *
          cliffordPolynomialRealize m P p.2 ∧
      (gegenbauerClosedScalar m k α p.1 √(euclideanNormSq p.2)).im = 0 ∧ (gegenbauerClosedVector m k α p.1 √(euclideanNormSq p.2)).im = 0 :=
  two_pow_mul_prod_smul_ckExtension_eq hm hk α hP hF hpU hp

/-- **[DBPS14, Theorem 3], p. 11, as printed**, fails for `m = 1`: with `Pₖ = 1`, `α = 0` and `F = 1`,
`2 F = 2` while the printed right side is `0`. -/
theorem theorem_3_printed :
    ∃ (U : Set (ℝ × EuclideanPoint 1)) (F : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1),
      IsNormalCKExtension F (fun x => ballGegenbauerWeight 0 x •
        cliffordPolynomialRealize 1 (1 : CliffordPolynomial 1) x) (unitBallSq 1) U ∧
      ∃ p ∈ U, p.2 ≠ 0 ∧
        (2 ^ (0 + (1 + 1) / 2) * ∏ n ∈ Icc 1 (0 + (1 - 1) / 2 : ℕ), ((0 : ℝ) + n)) • F p ≠
          ((gegenbauerClosedScalar 1 0 0 p.1 √(euclideanNormSq p.2)).re • (1 : EuclideanCliffordAlgebra 1) +
            (gegenbauerClosedVector 1 0 0 p.1 √(euclideanNormSq p.2)).re •
              ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 1) p.2)) *
            cliffordPolynomialRealize 1 (1 : CliffordPolynomial 1) p.2 :=
  two_pow_mul_prod_smul_ckExtension_ne_printed

/-- **[DBPS14, p. 11]**, `m = 3`, `Pₖ = 1`, `α ≠ −1`: `CK[(1 − |x|²)^α] = −(i/2r)(Z(1 + Z²)^α − Z̄(1 + Z̄²)^α)
− (ω/2r)(Z(1 + Z²)^α + Z̄(1 + Z̄²)^α + (i/(2(α + 1)r))((1 + Z²)^{α+1} − (1 + Z̄²)^{α+1}))`. -/
theorem section_4_three {α : ℝ} (hα : α ≠ -1)
    {U : Set (ℝ × EuclideanPoint 3)} {F : ℝ × EuclideanPoint 3 → EuclideanCliffordAlgebra 3}
    (hF : IsNormalCKExtension F (fun x => ballGegenbauerWeight α x •
      cliffordPolynomialRealize 3 (1 : CliffordPolynomial 3) x) (unitBallSq 3) U)
    {p : ℝ × EuclideanPoint 3} (hpU : p ∈ U) (hp : p.2 ≠ 0) :
    F p = (-(I / (2 * √(euclideanNormSq p.2))) *
          (((p.1 : ℂ) + √(euclideanNormSq p.2) * I) *
              (1 + ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ (α : ℂ) -
            starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) *
              (1 + starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ (α : ℂ))).re •
          (1 : EuclideanCliffordAlgebra 3) +
        (-(1 / (2 * √(euclideanNormSq p.2))) *
          (((p.1 : ℂ) + √(euclideanNormSq p.2) * I) *
              (1 + ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ (α : ℂ) +
            starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) *
              (1 + starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ (α : ℂ) +
            I / (2 * (α + 1) * √(euclideanNormSq p.2)) *
              ((1 + ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^ ((α + 1 : ℝ) : ℂ) -
                (1 + starRingEnd ℂ ((p.1 : ℂ) + √(euclideanNormSq p.2) * I) ^ 2) ^
                  ((α + 1 : ℝ) : ℂ)))).re •
          ((√(euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm 3) p.2) :=
  ckExtension_ballGegenbauerWeight_three hα hF hpU hp

/-- **[DBPS14, Corollary 2 (i)], p. 11**, `2k + m ≥ 3`, `0 < r < 1`, `|x₀|` small: the scalar sum of Theorem 3 is
`M ∑ₙ 2^{2n} n! (α − n + 1)_n x₀^{2n}/(2n)! (1 − r²)^{α−2n} P_n^{(k+m/2−1, α−2n)}(1 − 2r²)`. -/
theorem corollary_2_i {m k : ℕ} (hm : Odd m) (hk : 3 ≤ 2 * k + m) (α : ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    ∃ ε > 0, ∀ x₀ : ℝ, |x₀| < ε →
      HasSum (fun n => (((2 ^ (k + (m + 1) / 2) * ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) *
          (2 ^ (2 * n) * n.factorial * (ascPochhammer ℝ n).eval (α - n + 1) * x₀ ^ (2 * n) /
            (2 * n).factorial * (1 - r ^ 2) ^ (α - 2 * n) *
              (jacobiP n (k + m / 2 - 1) (α - 2 * n)).eval (1 - 2 * r ^ 2)) : ℝ) : ℂ))
        (gegenbauerClosedScalar m k α x₀ r) :=
  hasSum_jacobi_scalar hm hk α hr hr1

/-- **[DBPS14, Corollary 2 (ii)], p. 12**: the vector sum of Theorem 3 is
`M ∑ₙ 2^{2n+1} n! (α − n)_{n+1} x₀^{2n+1}/(2n + 1)! (1 − r²)^{α−2n−1} r P_n^{(k+m/2, α−2n−1)}(1 − 2r²)`. -/
theorem corollary_2_ii {m k : ℕ} (hm : Odd m) (hk : 3 ≤ 2 * k + m) (α : ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    ∃ ε > 0, ∀ x₀ : ℝ, |x₀| < ε →
      HasSum (fun n => (((2 ^ (k + (m + 1) / 2) * ∏ j ∈ Icc 1 (k + (m - 1) / 2), (α + j)) *
          (2 ^ (2 * n + 1) * n.factorial * (ascPochhammer ℝ (n + 1)).eval (α - n) *
            x₀ ^ (2 * n + 1) / (2 * n + 1).factorial * (1 - r ^ 2) ^ (α - 2 * n - 1) * r *
              (jacobiP n (k + m / 2) (α - 2 * n - 1)).eval (1 - 2 * r ^ 2)) : ℝ) : ℂ))
        (gegenbauerClosedVector m k α x₀ r) :=
  hasSum_jacobi_vector hm hk α hr hr1


end CliffordAnalysis.DBPS14

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.InverseFueterKernel
public import CliffordAnalysis.GeneralizedPower.InverseFueterCauchyKernel
public import CliffordAnalysis.GeneralizedPower.InverseFueterSphere

/-!
# [CPSS14]: A new integral formula for the inverse Fueter mapping theorem

F. Colombo, D. Peña Peña, I. Sabadini and F. Sommen, "A new integral formula for the inverse
Fueter mapping theorem," *Journal of Mathematical Analysis and Applications* 417(1), 112–122,
2014, doi:10.1016/j.jmaa.2014.03.016 (read in the preprint arXiv:1302.0685v1, 13 pages; page
numbers below are the preprint's).

The paper's numbered results and its claim-making displays, stated as the paper states them, each
proved by one declaration of the library. The setting is that of [PS10]: `ℝ_{0,m}`
(`EuclideanCliffordAlgebra m`), `m = 2M + 1` odd, the points `(x₀, x)` of `ℝ^{m+1}`
(`ℝ × EuclideanPoint m`), `r = |x|`, `ω = x/r`; `Pₖ` a homogeneous monogenic polynomial of degree
`k` (`homogeneousMonogenicSubmodule`) and `N = k + (m − 1)/2 = k + M`. A point `(x₀, r)` of the
plane is a function `Fin 2 → ℝ` (`![x₀, r]`), `∂ₓ₀ = coordDeriv 0`, `∂ᵣ = coordDeriv 1`,
`(r⁻¹∂ᵣ)ⁿ`, `(∂ᵣr⁻¹)ⁿ` are the iterates of `invCoordDeriv 1`, `derivInvCoord 1`; on the line,
`(x⁻¹ d/dx)ⁿ`, `(d/dx x⁻¹)ⁿ` are the iterates of `invDeriv`, `derivInv`. For `h : ℂ → ℂ`,
`u(x₀, r) = Re h(x₀ + ir)`, `v = Im h(x₀ + ir)` are `holPlaneRe h`, `holPlaneIm h`, and conversely
`planePair u v` is `x₀ + ir ↦ u(x₀, r) + iv(x₀, r)`; `Ξ ⊂ ℂ` is read in the plane as
`planeToC ⁻¹' Ξ`. `(A(x₀, r) + ωB(x₀, r)) Pₖ(x)` is `radialAxialMul m A B Pₖ`,
`Ω = {(x₀, x) : (x₀, r) ∈ Ξ}` is `radialAxialDomain m Ξ`, and `Ft[h, Pₖ]` is `fueterMap m k h Pₖ`.
The rectangle `[a, b] × [c, d]` of Theorem 3 is `closedRect a b c d`, its interior `openRect`.
`I₁`, `I₂` of (13), (14) are `vekuaIntegralA N c A`, `vekuaIntegralB N c B`, `K_N` is
`inverseFueterConst N`, and `u`, `v` of (8), (9) are `inverseFueterRe N c A α`,
`inverseFueterIm N c B β`.

Where the formal statements depart from the paper:

* in Remark 2 the first identity is stated for `n ≥ 1` (at `n = 0` its sum is empty); `g` is of
  class `Cⁿ` on an open set avoiding `0`; "the coefficients of the Bessel polynomial" is stated
  for the explicit Bessel polynomial `yₙ(x) = ∑ (n + k)!/((n − k)! k!) (x/2)ᵏ` of [11], which also
  satisfies its differential equation (`besselPolynomial_ode`);
* in (4) and Lemma 1, `f` is continuous on an interval containing `a` (the paper's `[a, b]`), and
  the derivatives are taken at its interior points; in Theorem 2 "solution on `[a, b]`" is read on
  the open interval `(a, b)`, which must avoid `0`, the iterates being differentiable there;
* in Theorem 3, `N ≥ 1` (for `m = 1`, `k = 0`, the formulas (8)–(12) are void and `K_N` is
  undefined); `A`, `B` are of class `C¹` on an open set containing `[a, b] × [c, d]`, where the
  paper says "in `ℝ²`", and satisfy (2) on `[a, b] × [c, d]`; the Fueter primitives live on the
  interior `(a, b) × (c, d)`, and the `αⱼ`, `βⱼ` are differentiable on `(a, b)`. The statement is
  split into: the primitives (8), (9) for any `αⱼ`, `βⱼ` solving (10)–(12) (`theorem_3`), the
  existence of such `αⱼ`, `βⱼ` (`theorem_3_exists`), and the converse, every Fueter primitive is
  of this form, for `Pₖ ≠ 0` (`theorem_3_converse`; for `Pₖ = 0` every `h` is a primitive of
  `H = 0`). The Vekua system is stated in the proof's multiplied form `t (∂ₓ₀A − ∂ₜB) = 2N B`
  where `InverseVekua` needs it on the axis;
* Corollary 1 and Remark 3 are stated on a connected open `Ξ` of the upper half plane, for
  `Pₖ ≠ 0` and `N ≥ 1` (at `N = 0` the bound `2k + m − 2 = −1` truncates to `0` in `ℕ`), with
  `R_{2k+m−2}[z]` the real polynomials of degree at most `2k + m − 2`;
* Example 1 (`k = 0`, `m = 5`) takes `A = x₀/(x₀² + r²)³`, `B = −r/(x₀² + r²)³`, which is
  `(1/64) Ft[1/z, 1]` (the paper's "up to a multiplicative constant");
* Example 2: `N^±` are defined as the sphere integrals of p. 10 with `G` the Cauchy kernel of
  `ℝ⁴` and `A₄ = σ(S³)`; their closed forms hold for `r > 0` off the sphere `x₀ = 0`, `r = 1`;
  the displays `2πI₁ = arctan(2x₀/(1 − x₀² − t²))|_{t=c}^{t=r} = 2 Re(arctan z) − …` need
  `x₀² + r² < 1` (beyond the unit disc `arctan(2x₀/(1 − x₀² − t²))` jumps by `π`), the paper
  omits it; the Fueter primitives `W^±` are proved off the cut `{x₀ = 0, r ≥ 1}` of the principal
  `arctan`, and the identification of the boundary terms with `4πα₀`, `4πrβ₀` is the definition
  of `α₀`, `β₀`.

This file is [CPSS14]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Complex Real Filter Topology
open scoped Nat ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.CPSS14

/-! ## §1: Fueter's theorem and the Fueter map -/

/-- **[CPSS14, Theorem 1], p. 2** ([Som00, Theorem 1]): for `h` holomorphic on an open `Ξ` of the
upper half plane, `Ft[h, Pₖ]` is monogenic on `Ω = {(x₀, x) : x₀ + i|x| ∈ Ξ}`. -/
theorem theorem_1 {M : ℕ} {k : ℕ} {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h Ξc) :
    SmoothCKMonogenicOnNhd (fueterMap (2 * M + 1) k h P)
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) :=
  smoothCKMonogenicOnNhd_fueterMap hP hΞ hΞc hh

/-- **[CPSS14, Remark 1], p. 3**: `Ft[c₁h₁ + c₂h₂, Pₖ] = c₁ Ft[h₁, Pₖ] + c₂ Ft[h₂, Pₖ]`, real
`c₁`, `c₂`, on `Ω̃` for `h₁`, `h₂` holomorphic on `Ξ`. -/
theorem remark_1 {M : ℕ} {k : ℕ} {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k) {Ξc : Set ℂ}
    (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ Ξc) (hh₂ : DifferentiableOn ℂ h₂ Ξc) (c₁ c₂ : ℝ) :
    EqOn (fueterMap (2 * M + 1) k (fun z => (c₁ : ℂ) * h₁ z + (c₂ : ℂ) * h₂ z) P)
      (fun p => c₁ • fueterMap (2 * M + 1) k h₁ P p + c₂ • fueterMap (2 * M + 1) k h₂ P p)
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) :=
  fueterMap_add_smul hP hΞ hΞc hh₁ hh₂ c₁ c₂

/-- **[CPSS14, (1)–(2)], p. 3**: the coefficients `A = (r⁻¹∂ᵣ)ᴺ u`, `B = (∂ᵣ r⁻¹)ᴺ v` of
`Ft[h, Pₖ] = (2N)!! (A + ωB) Pₖ` (`fueterMap_eqOn`) solve the Vekua-type system
`∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B`, `∂ₓ₀B + ∂ᵣA = 0`. -/
theorem equation_2 {M : ℕ} {k : ℕ} {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) :
    (∀ t ∈ planeToC ⁻¹' Ξc, coordDeriv 0 ((invCoordDeriv 1)^[k + M] (holPlaneRe h)) t -
        coordDeriv 1 ((derivInvCoord 1)^[k + M] (holPlaneIm h)) t =
      (2 * k + (2 * M + 1) - 1 : ℝ) / t 1 * (derivInvCoord 1)^[k + M] (holPlaneIm h) t) ∧
    (∀ t ∈ planeToC ⁻¹' Ξc, coordDeriv 0 ((derivInvCoord 1)^[k + M] (holPlaneIm h)) t +
        coordDeriv 1 ((invCoordDeriv 1)^[k + M] (holPlaneRe h)) t = 0) :=
  fueterMap_vekua hΞ hΞc hh

/-! ## §2: repeated integration -/

/-- **[CPSS14, Remark 2], p. 5**, first identity: on an open set avoiding `0`, for `g` of class
`Cⁿ`, `n ≥ 1`, `(x⁻¹ d/dx)ⁿ g = ∑_{j=1}^{n} (−1)^{n+j} a_{j,n} x^{j−2n} g⁽ʲ⁾` (for `n = 0` the
right side is the empty sum). -/
theorem remark_2_invDeriv {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∉ U) {n : ℕ}
    (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g U) :
    EqOn (invDeriv^[n] g)
      (fun x => ∑ j ∈ Finset.Icc 1 n,
        (-1) ^ (n + j) * besselCoeff j n * x ^ ((j : ℤ) - 2 * n) * iteratedDeriv j g x) U :=
  invDeriv_iterate_eqOn hU h0 hn hg

/-- **[CPSS14, Remark 2], p. 5**, second identity: on an open set avoiding `0`, for `g` of class
`Cⁿ`, `(d/dx x⁻¹)ⁿ g = ∑_{j=0}^{n} (−1)^{n+j} a_{j+1,n+1} x^{j−2n} g⁽ʲ⁾`. -/
theorem remark_2_derivInv {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∉ U) {n : ℕ}
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g U) :
    EqOn (derivInv^[n] g)
      (fun x => ∑ j ∈ Finset.range (n + 1),
        (-1) ^ (n + j) * besselCoeff (j + 1) (n + 1) * x ^ ((j : ℤ) - 2 * n) *
          iteratedDeriv j g x) U :=
  derivInv_iterate_eqOn hU h0 hg

/-- **[CPSS14, Remark 2], p. 5**: `a_{j+1,n+1} = (2n − j)!/(2^{n−j} (n − j)! j!)`. -/
theorem remark_2_coeff {j n : ℕ} (hj : j ≤ n) :
    besselCoeff (j + 1) (n + 1) =
      ((2 * n - j)! : ℝ) / (2 ^ (n - j) * ((n - j)! : ℝ) * (j ! : ℝ)) :=
  besselCoeff_succ_succ hj

/-- **[CPSS14, Remark 2], p. 5**: the `a_{j+1,n+1}` are integers,
`a_{j+1,n+1} = C(2n − j, j) (2n − 2j − 1)!!`. -/
theorem remark_2_integer {j n : ℕ} (hj : j ≤ n) :
    besselCoeff (j + 1) (n + 1) = (((2 * n - j).choose j * (2 * n - 2 * j - 1)‼ : ℕ) : ℝ) :=
  besselCoeff_succ_succ_eq_nat hj

/-- **[CPSS14, Remark 2], p. 5**: the `a_{j+1,n+1}` are the coefficients of the Bessel polynomial
of degree `n`: `a_{j+1,n+1}` is the coefficient of `x^{n−j}`. -/
theorem remark_2_bessel {j n : ℕ} (hj : j ≤ n) :
    (besselPolynomial n).coeff (n - j) = besselCoeff (j + 1) (n + 1) :=
  besselPolynomial_coeff hj

/-- **[CPSS14, (4)], p. 5**: `φₙ' = x φ_{n−1}` at the interior points. -/
theorem equation_4_phi {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s)
    (n : ℕ) {x : ℝ} (hx : s ∈ 𝓝 x) :
    HasDerivAt (repeatedPhi f a (n + 1)) (x * repeatedPhi f a n x) x :=
  hasDerivAt_repeatedPhi hs ha hf n hx

/-- **[CPSS14, (4)], p. 5**: `(ψₙ/x)' = ψ_{n−1}` at the interior points `x ≠ 0`. -/
theorem equation_4_psi {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s)
    (n : ℕ) {x : ℝ} (hx : s ∈ 𝓝 x) (hx0 : x ≠ 0) :
    HasDerivAt (fun y => repeatedPsi f a (n + 1) y / y) (repeatedPsi f a n x) x :=
  hasDerivAt_repeatedPsi_div hs ha hf n hx hx0

/-- **[CPSS14, (4)], p. 5**: `φₙ(a) = 0`. -/
theorem equation_4_phi_base {f : ℝ → ℝ} {a : ℝ} (n : ℕ) : repeatedPhi f a (n + 1) a = 0 :=
  repeatedPhi_succ_self n

/-- **[CPSS14, (4)], p. 5**: `ψₙ(a) = 0`. -/
theorem equation_4_psi_base {f : ℝ → ℝ} {a : ℝ} (n : ℕ) : repeatedPsi f a (n + 1) a = 0 :=
  repeatedPsi_succ_self n

/-- **[CPSS14, Lemma 1, (5)], p. 5**: `φₙ(x) = (1/(2n − 2)!!) ∫_a^x t (x² − t²)^{n−1} f(t) dt`
on an interval containing `a` on which `f` is continuous, `n ≥ 1`. -/
theorem lemma_1_5 {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s) {n : ℕ}
    (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ s) :
    repeatedPhi f a n x =
      1 / ((2 * n - 2)‼ : ℝ) * ∫ t in a..x, t * (x ^ 2 - t ^ 2) ^ (n - 1) * f t :=
  repeatedPhi_eq hs ha hf hn hx

/-- **[CPSS14, Lemma 1, (6)], p. 5**: `ψₙ(x) = (x/(2n − 2)!!) ∫_a^x (x² − t²)^{n−1} f(t) dt` on an
interval containing `a` on which `f` is continuous, `n ≥ 1`. -/
theorem lemma_1_6 {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ} (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s) {n : ℕ}
    (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ s) :
    repeatedPsi f a n x = x / ((2 * n - 2)‼ : ℝ) * ∫ t in a..x, (x ^ 2 - t ^ 2) ^ (n - 1) * f t :=
  repeatedPsi_eq hs ha hf hn hx

/-- **[CPSS14, Theorem 2], p. 6**, first equation: for `f` continuous on `[a, b]` and `0 ∉ (a, b)`,
`g` solves `(x⁻¹ d/dx)ⁿ g = f` on `(a, b)` (the iterates `(x⁻¹ d/dx)ⁱ g`, `i < n`, differentiable
there) exactly when `g = φₙ + ∑_{j<n} Cⱼ x^{2j}` on `(a, b)` for real constants `Cⱼ`. -/
theorem theorem_2_phi {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (h0 : (0 : ℝ) ∉ Ioo a b) (n : ℕ) {g : ℝ → ℝ} :
    ((∀ i < n, DifferentiableOn ℝ (invDeriv^[i] g) (Ioo a b)) ∧
        EqOn (invDeriv^[n] g) f (Ioo a b)) ↔
      ∃ C : ℕ → ℝ, EqOn g (fun x => repeatedPhi f a n x + ∑ j ∈ Finset.range n, C j * x ^ (2 * j))
        (Ioo a b) :=
  invDeriv_iterate_solution_iff hab hf h0 n

/-- **[CPSS14, Theorem 2], p. 6**, second equation: for `f` continuous on `[a, b]` and
`0 ∉ (a, b)`, `g` solves `(d/dx x⁻¹)ⁿ g = f` on `(a, b)` (the iterates `(d/dx x⁻¹)ⁱ g / x`,
`i < n`, differentiable there) exactly when `g = ψₙ + ∑_{j<n} C̃ⱼ x^{2j+1}` on `(a, b)` for real
constants `C̃ⱼ`. -/
theorem theorem_2_psi {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (h0 : (0 : ℝ) ∉ Ioo a b) (n : ℕ) {g : ℝ → ℝ} :
    ((∀ i < n, DifferentiableOn ℝ (fun x => derivInv^[i] g x / x) (Ioo a b)) ∧
        EqOn (derivInv^[n] g) f (Ioo a b)) ↔
      ∃ C : ℕ → ℝ, EqOn g
        (fun x => repeatedPsi f a n x + ∑ j ∈ Finset.range n, C j * x ^ (2 * j + 1)) (Ioo a b) :=
  derivInv_iterate_solution_iff hab hf h0 n

/-! ## §3: the inverse Fueter mapping theorem -/

/-- **[CPSS14, (7)], p. 6**, from [PS10]: for `h = u + iv` holomorphic on an open `Ξ` of the upper
half plane, `Ft[h, Pₖ] = (2k + m − 1)!! ((r⁻¹∂ᵣ)^{k+(m−1)/2} u + ω (∂ᵣ r⁻¹)^{k+(m−1)/2} v) Pₖ`. -/
theorem equation_7 {M : ℕ} {k : ℕ} {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k) {Ξc : Set ℂ}
    (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) :
    EqOn (fueterMap (2 * M + 1) k h P)
      (radialAxialMul (2 * M + 1)
        (fun t => ((2 * (k + M))‼ : ℝ) * (invCoordDeriv 1)^[k + M] (holPlaneRe h) t)
        (fun t => ((2 * (k + M))‼ : ℝ) * (derivInvCoord 1)^[k + M] (holPlaneIm h) t)
        (cliffordPolynomialRealize (2 * M + 1) P))
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) :=
  fueterMap_eqOn hP hΞ hΞc hh

/-- **[CPSS14, Theorem 3], p. 7**, the Fueter primitives (8), (9): for `m = 2M + 1`,
`N = k + M ≥ 1`, `A`, `B` of class `C¹` on an open `V ⊇ [a, b] × [c, d]`, `c > 0`, solving the
Vekua-type system (2) on `[a, b] × [c, d]`, and any `αⱼ`, `βⱼ` differentiable on `(a, b)` solving
(10)–(12) there, `h = u + iv` with `u`, `v` of (8), (9) is holomorphic on `(a, b) × i(c, d)` and
`Ft[h, Pₖ] = (A + ωB) Pₖ` on `Ω = {(x₀, x) : (x₀, r) ∈ (a, b) × (c, d)}`. -/
theorem theorem_3 {M : ℕ} {k : ℕ} {P : CliffordPolynomial (2 * M + 1)} {a : ℝ} {b : ℝ} {c : ℝ} {d : ℝ} {A : (Fin 2 → ℝ) → ℝ} {B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hN : 1 ≤ k + M) (hc : 0 < c) (hV : IsOpen V) (hRV : closedRect a b c d ⊆ V)
    (hA : ContDiffOn ℝ 1 A V) (hB : ContDiffOn ℝ 1 B V)
    (v₁ : ∀ t ∈ closedRect a b c d,
      coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + (2 * M + 1) - 1 : ℝ) / t 1 * B t)
    (v₂ : ∀ t ∈ closedRect a b c d, coordDeriv 0 B t + coordDeriv 1 A t = 0)
    {α β : ℕ → ℝ → ℝ} (hα : ∀ j < k + M, DifferentiableOn ℝ (α j) (Ioo a b))
    (hβ : ∀ j < k + M, DifferentiableOn ℝ (β j) (Ioo a b))
    (h10 : ∀ x ∈ Ioo a b, ∀ j < k + M, deriv (α j) x - (2 * j + 1) * β j x =
      (-1) ^ (k + M - j - 1) * inverseFueterConst (k + M) * ((k + M - 1).choose j : ℝ) *
        c ^ (2 * (k + M - j) - 1) * B ![x, c])
    (h11 : ∀ x ∈ Ioo a b, ∀ j < k + M - 1, deriv (β j) x + 2 * (j + 1) * α (j + 1) x =
      (-1) ^ (k + M - j) * inverseFueterConst (k + M) * ((k + M - 1).choose j : ℝ) *
        c ^ (2 * (k + M - j - 1)) * A ![x, c])
    (h12 : ∀ x ∈ Ioo a b, deriv (β (k + M - 1)) x = -inverseFueterConst (k + M) * A ![x, c]) :
    DifferentiableOn ℂ (planePair (inverseFueterRe (k + M) c A α)
        (inverseFueterIm (k + M) c B β)) (planeSet (openRect a b c d)) ∧
      EqOn (fueterMap (2 * M + 1) k (planePair (inverseFueterRe (k + M) c A α)
          (inverseFueterIm (k + M) c B β)) P)
        (radialAxialMul (2 * M + 1) A B (cliffordPolynomialRealize (2 * M + 1) P))
        (radialAxialDomain (2 * M + 1) (openRect a b c d)) :=
  fueterMap_inverseFueter hP hN hc hV hRV hA hB v₁ v₂ hα hβ h10 h11 h12

/-- **[CPSS14, Theorem 3], p. 7**, existence: the system (10)–(12) has differentiable solutions
`αⱼ`, `βⱼ` on `(a, b)`, so the Fueter primitives (8), (9) exist. -/
theorem theorem_3_exists {a : ℝ} {b : ℝ} {c : ℝ} {d : ℝ} {A : (Fin 2 → ℝ) → ℝ} {B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)} (hab : a < b) (hcd : c < d)
    (hRV : closedRect a b c d ⊆ V) (hA : ContinuousOn A V) (hB : ContinuousOn B V) (N : ℕ) :
    ∃ α β : ℕ → ℝ → ℝ, (∀ j < N, DifferentiableOn ℝ (α j) (Ioo a b)) ∧
      (∀ j < N, DifferentiableOn ℝ (β j) (Ioo a b)) ∧ ∀ x ∈ Ioo a b,
        (∀ j < N, deriv (α j) x - (2 * j + 1) * β j x =
          (-1) ^ (N - j - 1) * inverseFueterConst N * ((N - 1).choose j : ℝ) *
            c ^ (2 * (N - j) - 1) * B ![x, c]) ∧
        (∀ j < N - 1, deriv (β j) x + 2 * (j + 1) * α (j + 1) x =
          (-1) ^ (N - j) * inverseFueterConst N * ((N - 1).choose j : ℝ) *
            c ^ (2 * (N - j - 1)) * A ![x, c]) ∧
        deriv (β (N - 1)) x = -inverseFueterConst N * A ![x, c] :=
  exists_inverseFueterCoeff_rect hab hcd hRV hA hB N

/-- **[CPSS14, Theorem 3], p. 7**, the Fueter primitives are given by (8), (9): for `Pₖ ≠ 0`
and `A`, `B` as in `fueterMap_inverseFueter`, every `h = u + iv` holomorphic on
`(a, b) × i(c, d)` with `Ft[h, Pₖ] = (A + ωB) Pₖ` on `Ω` is `u = K_N I₁ + ∑ⱼ αⱼ r^{2j}`,
`v = K_N I₂ + ∑ⱼ βⱼ r^{2j+1}` there, for `αⱼ`, `βⱼ` differentiable on `(a, b)` solving (10)–(12). -/
theorem theorem_3_converse {M : ℕ} {k : ℕ} {P : CliffordPolynomial (2 * M + 1)} {a : ℝ} {b : ℝ} {c : ℝ} {d : ℝ} {A : (Fin 2 → ℝ) → ℝ} {B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)}
    (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k) (hP0 : P ≠ 0)
    (hN : 1 ≤ k + M) (hc : 0 < c) (hcd : c < d) (hV : IsOpen V)
    (hRV : closedRect a b c d ⊆ V) (hA : ContDiffOn ℝ 1 A V) (hB : ContDiffOn ℝ 1 B V)
    (v₁ : ∀ t ∈ closedRect a b c d,
      coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + (2 * M + 1) - 1 : ℝ) / t 1 * B t)
    (v₂ : ∀ t ∈ closedRect a b c d, coordDeriv 0 B t + coordDeriv 1 A t = 0)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (planeSet (openRect a b c d)))
    (hFt : EqOn (fueterMap (2 * M + 1) k h P)
      (radialAxialMul (2 * M + 1) A B (cliffordPolynomialRealize (2 * M + 1) P))
      (radialAxialDomain (2 * M + 1) (openRect a b c d))) :
    ∃ α β : ℕ → ℝ → ℝ, (∀ j < k + M, DifferentiableOn ℝ (α j) (Ioo a b)) ∧
      (∀ j < k + M, DifferentiableOn ℝ (β j) (Ioo a b)) ∧
      (∀ x ∈ Ioo a b, ∀ j < k + M, deriv (α j) x - (2 * j + 1) * β j x =
        (-1) ^ (k + M - j - 1) * inverseFueterConst (k + M) * ((k + M - 1).choose j : ℝ) *
          c ^ (2 * (k + M - j) - 1) * B ![x, c]) ∧
      (∀ x ∈ Ioo a b, ∀ j < k + M - 1, deriv (β j) x + 2 * (j + 1) * α (j + 1) x =
        (-1) ^ (k + M - j) * inverseFueterConst (k + M) * ((k + M - 1).choose j : ℝ) *
          c ^ (2 * (k + M - j - 1)) * A ![x, c]) ∧
      (∀ x ∈ Ioo a b, deriv (β (k + M - 1)) x = -inverseFueterConst (k + M) * A ![x, c]) ∧
      EqOn (holPlaneRe h) (inverseFueterRe (k + M) c A α) (openRect a b c d) ∧
      EqOn (holPlaneIm h) (inverseFueterIm (k + M) c B β) (openRect a b c d) :=
  exists_inverseFueterCoeff_of_fueterMap_eq hP hP0 hN hc hcd hV hRV hA hB v₁ v₂ hh hFt

/-- **[CPSS14, Theorem 3, proof], p. 7**: a smooth `u` of the form (8) has
`(r⁻¹∂ᵣ)ᴺ u = A/(2N)!!` ([CPSS14, Lemma 1 and Theorem 2] on the slices `x₀ = const`). -/
theorem theorem_3_proof_u {N : ℕ} {c : ℝ} {A : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)} {Ξ : Set (Fin 2 → ℝ)} (hN : 1 ≤ N) (hc : 0 ≤ c) (hΞ : IsOpen Ξ)
    (hΞc : ∀ t ∈ Ξ, c < t 1) (hseg : ∀ t ∈ Ξ, ∀ s ∈ Ioc c (t 1), ![t 0, s] ∈ Ξ)
    (hV : ∀ t ∈ Ξ, ∀ s ∈ Icc c (t 1), ![t 0, s] ∈ V) (hA : ContinuousOn A V)
    {α : ℕ → ℝ → ℝ} {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hue : EqOn u (inverseFueterRe N c A α) Ξ) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    (invCoordDeriv 1)^[N] u t = A t / ((2 * N)‼ : ℝ) :=
  invCoordDeriv_iterate_inverseFueterRe hN hc hΞ hΞc hseg hV hA hu hue ht

/-- **[CPSS14, Theorem 3, proof], p. 7**: a smooth `v` of the form (9) has
`(∂ᵣ r⁻¹)ᴺ v = B/(2N)!!`. -/
theorem theorem_3_proof_v {N : ℕ} {c : ℝ} {B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)} {Ξ : Set (Fin 2 → ℝ)} (hN : 1 ≤ N) (hc : 0 ≤ c) (hΞ : IsOpen Ξ)
    (hΞc : ∀ t ∈ Ξ, c < t 1) (hseg : ∀ t ∈ Ξ, ∀ s ∈ Ioc c (t 1), ![t 0, s] ∈ Ξ)
    (hV : ∀ t ∈ Ξ, ∀ s ∈ Icc c (t 1), ![t 0, s] ∈ V) (hB : ContinuousOn B V)
    {β : ℕ → ℝ → ℝ} {v : (Fin 2 → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v Ξ)
    (hve : EqOn v (inverseFueterIm N c B β) Ξ) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    (derivInvCoord 1)^[N] v t = B t / ((2 * N)‼ : ℝ) :=
  derivInvCoord_iterate_inverseFueterIm hN hc hΞ hΞc hseg hV hB hv hve ht

/-- **[CPSS14, Theorem 3, proof], p. 8**: for `A`, `B` solving the Vekua system
`t (∂ₓ₀A − ∂ₜB) = 2N B`, `∂ₓ₀B + ∂ₜA = 0` along the segments from `(x₀, c)` to `(x₀, r)`,
`∂ₓ₀I₁ − ∂ᵣI₂ = −c (r² − c²)^{N−1} B(x₀, c)` and `∂ᵣI₁ + ∂ₓ₀I₂ = r (r² − c²)^{N−1} A(x₀, c)`. -/
theorem theorem_3_proof_integrals {N : ℕ} {c : ℝ} {A : (Fin 2 → ℝ) → ℝ} {B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)} {U : Set (Fin 2 → ℝ)} (hN : 1 ≤ N) (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V)
    (hB : ContDiffOn ℝ 1 B V) (hU : IsOpen U)
    (hUV : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), ![t 0, s] ∈ V)
    (h₁ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1),
      s * (coordDeriv 0 A ![t 0, s] - coordDeriv 1 B ![t 0, s]) = 2 * N * B ![t 0, s])
    (h₂ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), coordDeriv 0 B ![t 0, s] + coordDeriv 1 A ![t 0, s] = 0)
    {t : Fin 2 → ℝ} (ht : t ∈ U) :
    coordDeriv 0 (vekuaIntegralA N c A) t - coordDeriv 1 (vekuaIntegralB N c B) t =
        -c * (t 1 ^ 2 - c ^ 2) ^ (N - 1) * B ![t 0, c] ∧
      coordDeriv 1 (vekuaIntegralA N c A) t + coordDeriv 0 (vekuaIntegralB N c B) t =
        t 1 * (t 1 ^ 2 - c ^ 2) ^ (N - 1) * A ![t 0, c] :=
  vekuaIntegral_cauchyRiemann hN hV hA hB hU hUV h₁ h₂ ht

/-- **[CPSS14, Theorem 3, proof], pp. 8–9**: for `A`, `B` solving the Vekua system along the
segments and `αⱼ`, `βⱼ` differentiable, `u`, `v` of (8), (9) are differentiable and
`∂ₓ₀u − ∂ᵣv = ∑_{j<N} (αⱼ' − (2j + 1)βⱼ) r^{2j} − K_N c (r² − c²)^{N−1} B(x₀, c)`,
`∂ᵣu + ∂ₓ₀v = ∑_{j<N−1} (βⱼ' + 2(j + 1)α_{j+1}) r^{2j+1} + β_{N−1}' r^{2N−1}
  + K_N r (r² − c²)^{N−1} A(x₀, c)`. -/
theorem theorem_3_proof_cauchyRiemann {N : ℕ} {c : ℝ} {A : (Fin 2 → ℝ) → ℝ} {B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)} {U : Set (Fin 2 → ℝ)} (hN : 1 ≤ N) (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V)
    (hB : ContDiffOn ℝ 1 B V) (hU : IsOpen U)
    (hUV : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), ![t 0, s] ∈ V)
    (h₁ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1),
      s * (coordDeriv 0 A ![t 0, s] - coordDeriv 1 B ![t 0, s]) = 2 * N * B ![t 0, s])
    (h₂ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), coordDeriv 0 B ![t 0, s] + coordDeriv 1 A ![t 0, s] = 0)
    {α β : ℕ → ℝ → ℝ} {t : Fin 2 → ℝ} (ht : t ∈ U)
    (hα : ∀ j < N, DifferentiableAt ℝ (α j) (t 0))
    (hβ : ∀ j < N, DifferentiableAt ℝ (β j) (t 0)) :
    DifferentiableAt ℝ (inverseFueterRe N c A α) t ∧
      DifferentiableAt ℝ (inverseFueterIm N c B β) t ∧
      coordDeriv 0 (inverseFueterRe N c A α) t - coordDeriv 1 (inverseFueterIm N c B β) t =
        ∑ j ∈ Finset.range N, (deriv (α j) (t 0) - (2 * j + 1) * β j (t 0)) * t 1 ^ (2 * j) -
          inverseFueterConst N * c * (t 1 ^ 2 - c ^ 2) ^ (N - 1) * B ![t 0, c] ∧
      coordDeriv 1 (inverseFueterRe N c A α) t + coordDeriv 0 (inverseFueterIm N c B β) t =
        ∑ j ∈ Finset.range (N - 1),
            (deriv (β j) (t 0) + 2 * (j + 1) * α (j + 1) (t 0)) * t 1 ^ (2 * j + 1) +
          deriv (β (N - 1)) (t 0) * t 1 ^ (2 * N - 1) +
          inverseFueterConst N * t 1 * (t 1 ^ 2 - c ^ 2) ^ (N - 1) * A ![t 0, c] :=
  inverseFueter_cauchyRiemann_eq hN hV hA hB hU hUV h₁ h₂ ht hα hβ

/-- **[CPSS14, Theorem 3, proof], p. 9**: `u`, `v` of (8), (9) satisfy the Cauchy–Riemann
equations on `U` exactly when the coefficients solve (10)–(12):
`αⱼ' − (2j + 1)βⱼ = (−1)^{N−j−1} K_N C(N−1, j) c^{2(N−j)−1} B(x₀, c)`, `j < N`,
`βⱼ' + 2(j + 1)α_{j+1} = (−1)^{N−j} K_N C(N−1, j) c^{2(N−j−1)} A(x₀, c)`, `j < N − 1`,
`β_{N−1}' = −K_N A(x₀, c)`. -/
theorem theorem_3_proof_iff {N : ℕ} {c : ℝ} {A : (Fin 2 → ℝ) → ℝ} {B : (Fin 2 → ℝ) → ℝ} {V : Set (Fin 2 → ℝ)} {U : Set (Fin 2 → ℝ)} (hN : 1 ≤ N) (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V)
    (hB : ContDiffOn ℝ 1 B V) (hU : IsOpen U)
    (hUV : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), ![t 0, s] ∈ V)
    (h₁ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1),
      s * (coordDeriv 0 A ![t 0, s] - coordDeriv 1 B ![t 0, s]) = 2 * N * B ![t 0, s])
    (h₂ : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), coordDeriv 0 B ![t 0, s] + coordDeriv 1 A ![t 0, s] = 0)
    {α β : ℕ → ℝ → ℝ} (hα : ∀ j < N, ∀ t ∈ U, DifferentiableAt ℝ (α j) (t 0))
    (hβ : ∀ j < N, ∀ t ∈ U, DifferentiableAt ℝ (β j) (t 0)) :
    (∀ t ∈ U, coordDeriv 0 (inverseFueterRe N c A α) t -
          coordDeriv 1 (inverseFueterIm N c B β) t = 0 ∧
        coordDeriv 1 (inverseFueterRe N c A α) t +
          coordDeriv 0 (inverseFueterIm N c B β) t = 0) ↔
      ∀ t ∈ U, (∀ j < N, deriv (α j) (t 0) - (2 * j + 1) * β j (t 0) =
          (-1) ^ (N - j - 1) * inverseFueterConst N * ((N - 1).choose j : ℝ) *
            c ^ (2 * (N - j) - 1) * B ![t 0, c]) ∧
        (∀ j < N - 1, deriv (β j) (t 0) + 2 * (j + 1) * α (j + 1) (t 0) =
          (-1) ^ (N - j) * inverseFueterConst N * ((N - 1).choose j : ℝ) *
            c ^ (2 * (N - j - 1)) * A ![t 0, c]) ∧
        deriv (β (N - 1)) (t 0) = -inverseFueterConst N * A ![t 0, c] :=
  inverseFueter_cauchyRiemann_iff hN hV hA hB hU hUV h₁ h₂ hα hβ

/-- **[CPSS14, p. 9]**, the sentence before Corollary 1, attributed there to its [6, 13]: for
`m = 2M + 1` and `N = k + M ≥ 1`, `Ft[zⁿ, Pₖ] = 0` for `0 ≤ n ≤ 2k + m − 2`, so
`ℝ_{2k+m−2}[z]` lies in the kernel of the Fueter map: `Ft[p, Pₖ] = 0` on `Ω̃`. -/
theorem corollary_1_polynomial {M : ℕ} {k : ℕ} {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hN : 1 ≤ k + M) {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2 * k + (2 * M + 1) - 2) :
    EqOn (fueterMap (2 * M + 1) k (fun z => Polynomial.aeval z p) P) 0
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) :=
  fueterMap_aeval_eq_zero hP hN hΞ hΞc hp

/-- **[CPSS14, Corollary 1], p. 9**: for `m = 2M + 1`, `N = k + M ≥ 1`, `Pₖ ≠ 0` homogeneous
monogenic of degree `k`, and `h` holomorphic on a connected open `Ξ` of the upper half plane,
`Ft[h, Pₖ] = 0` on `Ω̃` exactly when `h` is (on `Ξ`) a polynomial with real coefficients of degree
at most `2k + m − 2`: the kernel of the Fueter map is `ℝ_{2k+m−2}[z]`. -/
theorem corollary_1 {M : ℕ} {k : ℕ} {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hP0 : P ≠ 0) (hN : 1 ≤ k + M) {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞp : IsPreconnected Ξc)
    (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) :
    EqOn (fueterMap (2 * M + 1) k h P) 0 (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) ↔
      ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * k + (2 * M + 1) - 2 ∧
        EqOn h (fun z => Polynomial.aeval z p) Ξc :=
  fueterMap_eq_zero_iff hP hP0 hN hΞ hΞp hΞc hh

/-- **[CPSS14, Remark 3], p. 9**: under the hypotheses of Corollary 1, two holomorphic `h₁`, `h₂`
on `Ξ` have the same Fueter image `Ft[h₁, Pₖ] = Ft[h₂, Pₖ]` on `Ω̃` exactly when `h₁ − h₂` is a
polynomial with real coefficients of degree at most `2k + m − 2` on `Ξ`. -/
theorem remark_3 {M : ℕ} {k : ℕ} {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hP0 : P ≠ 0) (hN : 1 ≤ k + M) {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞp : IsPreconnected Ξc)
    (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h₁ h₂ : ℂ → ℂ} (hh₁ : DifferentiableOn ℂ h₁ Ξc)
    (hh₂ : DifferentiableOn ℂ h₂ Ξc) :
    EqOn (fueterMap (2 * M + 1) k h₁ P) (fueterMap (2 * M + 1) k h₂ P)
        (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) ↔
      ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * k + (2 * M + 1) - 2 ∧
        EqOn (fun z => h₁ z - h₂ z) (fun z => Polynomial.aeval z p) Ξc :=
  fueterMap_eq_iff hP hP0 hN hΞ hΞp hΞc hh₁ hh₂

/-! ## Example 1 -/

/-- **[CPSS14, Example 1], p. 10** (from its refs [12, 13]): for odd `m = 2M + 1`,
`N = k + M` and `Pₖ` homogeneous monogenic of degree `k`, off the axis,
`Ft[1/z, Pₖ](x₀, x) = Δᴺ [(u + ωv) Pₖ] = (−1)ᴺ ((2N)!!)² (x₀ − x)/|x₀ + x|^{2N+2} Pₖ(x)`,
`u + iv = 1/z`; `(2N)!! = (2k + m − 1)!!` and `2N + 2 = 2k + m + 1`. -/
theorem example_1 {M k : ℕ}
    {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    {p : ℝ × EuclideanPoint (2 * M + 1)} (hp : p.2 ≠ 0) :
    smoothCKLaplacian^[k + M] (radialAxialMul (2 * M + 1) (holPlaneRe fun z => z⁻¹)
        (holPlaneIm fun z => z⁻¹) (cliffordPolynomialRealize (2 * M + 1) P)) p =
      ((-1) ^ (k + M) * ((2 * (k + M))‼ : ℝ) ^ 2 /
          (p.1 ^ 2 + euclideanNormSq p.2) ^ (k + M + 1)) •
        (ckParavectorConj p * cliffordPolynomialRealize (2 * M + 1) P p.2) :=
  smoothCKLaplacian_iterate_radialAxialMul_inv hP hp

/-- **[CPSS14, Example 1], p. 10**, the Vekua-type system (2) for `k = 0`, `m = 5`
(`2k + m − 1 = 4`): `A = x₀/(x₀² + r²)³`, `B = −r/(x₀² + r²)³` satisfy
`∂ₓ₀A − ∂ᵣB = (4/r) B` and `∂ₓ₀B + ∂ᵣA = 0` off the axis, `t = (x₀, r)`. -/
theorem example_1_vekua {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) :
    coordDeriv 0 (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t -
        coordDeriv 1 (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t =
      (2 * 0 + 5 - 1 : ℝ) / t 1 * (-t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ∧
    coordDeriv 0 (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t +
        coordDeriv 1 (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t = 0 :=
  cauchyKernelExample_vekua ht

/-- **[CPSS14, Example 1], p. 10**, `k = 0`, `m = 5`: off the axis,
`H = A + ωB = (x₀ − x)/|x₀ + x|⁶` is `Ft[1/z, 1]/64`
(`smoothCKLaplacian_iterate_radialAxialMul_inv` with `N = 2`, `((2N)!!)² = 64`). -/
theorem example_1_H {p : ℝ × EuclideanPoint 5} (hp : p.2 ≠ 0) :
    radialAxialMul 5 (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3)
        (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) (fun _ => 1) p =
      (1 / 64 : ℝ) • smoothCKLaplacian^[2] (radialAxialMul 5 (holPlaneRe fun z => z⁻¹)
        (holPlaneIm fun z => z⁻¹) (cliffordPolynomialRealize 5 1)) p :=
  radialAxialMul_cauchyKernelExample hp

/-- **[CPSS14, Example 1], p. 10**, equation (10) for `N = 2`, `j = 0`: `α₀ = −x₀β₀`,
`β₀ = −(x₀² + 2c²)/(64(x₀² + c²)²)` satisfy
`α₀' − β₀ = (−1)^{N−j−1} K_N C(N − 1, j) c^{2(N−j)−1} B(x₀, c) = −K₂ c³ B(x₀, c)`,
`K_N = 1/(2N ((2N − 2)!!)²)`, `B(x₀, r) = −r/(x₀² + r²)³`. -/
theorem example_1_alpha₀ {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) : HasDerivAt
    (fun x => -x * (-(x ^ 2 + 2 * c ^ 2) / (64 * (x ^ 2 + c ^ 2) ^ 2)))
    ((2 * 0 + 1) * (-(x₀ ^ 2 + 2 * c ^ 2) / (64 * (x₀ ^ 2 + c ^ 2) ^ 2)) +
      (-1) ^ (2 - 0 - 1) * (1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2)) * ((2 - 1).choose 0 : ℝ) *
        c ^ (2 * (2 - 0) - 1) *
          (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![x₀, c]) x₀ :=
  cauchyKernelExample_alpha₀ hc x₀

/-- **[CPSS14, Example 1], p. 10**, equation (10) for `N = 2`, `j = 1`: `α₁ = −x₀β₁`,
`β₁ = 1/(64(x₀² + c²)²)` satisfy `α₁' − 3β₁ = K₂ c B(x₀, c)`. -/
theorem example_1_alpha₁ {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) : HasDerivAt
    (fun x => -x * (1 / (64 * (x ^ 2 + c ^ 2) ^ 2)))
    ((2 * 1 + 1) * (1 / (64 * (x₀ ^ 2 + c ^ 2) ^ 2)) +
      (-1) ^ (2 - 1 - 1) * (1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2)) * ((2 - 1).choose 1 : ℝ) *
        c ^ (2 * (2 - 1) - 1) *
          (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![x₀, c]) x₀ :=
  cauchyKernelExample_alpha₁ hc x₀

/-- **[CPSS14, Example 1], p. 10**, equation (11) for `N = 2`, `j = 0`:
`β₀' + 2α₁ = (−1)^{N−j} K_N C(N − 1, j) c^{2(N−j−1)} A(x₀, c) = K₂ c² A(x₀, c)`,
`A(x₀, r) = x₀/(x₀² + r²)³`. -/
theorem example_1_beta₀ {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) : HasDerivAt
    (fun x => -(x ^ 2 + 2 * c ^ 2) / (64 * (x ^ 2 + c ^ 2) ^ 2))
    (-(2 * (0 + 1)) * (-x₀ * (1 / (64 * (x₀ ^ 2 + c ^ 2) ^ 2))) +
      (-1) ^ (2 - 0) * (1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2)) * ((2 - 1).choose 0 : ℝ) *
        c ^ (2 * (2 - 0 - 1)) *
          (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![x₀, c]) x₀ :=
  cauchyKernelExample_beta₀ hc x₀

/-- **[CPSS14, Example 1], p. 10**, equation (12) for `N = 2`: `β₁' = −K₂ A(x₀, c)`. -/
theorem example_1_beta₁ {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) : HasDerivAt (fun x => 1 / (64 * (x ^ 2 + c ^ 2) ^ 2))
    (-(1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2)) *
      (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![x₀, c]) x₀ :=
  cauchyKernelExample_beta₁ hc x₀

/-- **[CPSS14, Example 1], p. 10**, the integral (13) for `k = 0`, `m = 5` (`N = 2`):
`I₁(x₀, r) = ∫_c^r t (r² − t²)^{N−1} A(x₀, t) dt = (r² − c²)² x₀/(4(x₀² + r²)(x₀² + c²)²)`,
`A(x₀, t) = x₀/(x₀² + t²)³`, for all real `x₀`, `c`, `r` (for `x₀ = 0` both sides vanish). -/
theorem example_1_I₁ (x₀ c r : ℝ) :
    ∫ t in c..r, t * (r ^ 2 - t ^ 2) ^ (2 - 1) * (x₀ / (x₀ ^ 2 + t ^ 2) ^ 3) =
      (r ^ 2 - c ^ 2) ^ 2 * x₀ / (4 * (x₀ ^ 2 + r ^ 2) * (x₀ ^ 2 + c ^ 2) ^ 2) :=
  cauchyKernelExample_integral₁ x₀ c r

/-- **[CPSS14, Example 1], p. 10**, the integral (14) for `k = 0`, `m = 5` (`N = 2`):
`I₂(x₀, r) = r ∫_c^r (r² − t²)^{N−1} B(x₀, t) dt = −(r² − c²)² r/(4(x₀² + r²)(x₀² + c²)²)`,
`B(x₀, t) = −t/(x₀² + t²)³`, when `x₀ ≠ 0` or `c, r > 0` (the integrand is then continuous on
`[c, r]`). -/
theorem example_1_I₂ {x₀ c r : ℝ} (h : x₀ ≠ 0 ∨ 0 < c ∧ 0 < r) :
    r * ∫ t in c..r, (r ^ 2 - t ^ 2) ^ (2 - 1) * (-t / (x₀ ^ 2 + t ^ 2) ^ 3) =
      -(r ^ 2 - c ^ 2) ^ 2 * r / (4 * (x₀ ^ 2 + r ^ 2) * (x₀ ^ 2 + c ^ 2) ^ 2) :=
  cauchyKernelExample_integral₂ h

/-- **[CPSS14, Example 1], p. 10**, (8) for `k = 0`, `m = 5`:
`u = K₂ I₁ + α₀ + α₁ r² = x₀/(64(x₀² + r²))`, `K₂ = 1/(2N ((2N − 2)!!)²) = 1/16`,
for all real `x₀`, `c`, `r`. -/
theorem example_1_u (x₀ c r : ℝ) :
    1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2) *
        (∫ t in c..r, t * (r ^ 2 - t ^ 2) ^ (2 - 1) * (x₀ / (x₀ ^ 2 + t ^ 2) ^ 3)) +
      (-x₀ * (-(x₀ ^ 2 + 2 * c ^ 2) / (64 * (x₀ ^ 2 + c ^ 2) ^ 2)) * r ^ (2 * 0) +
        -x₀ * (1 / (64 * (x₀ ^ 2 + c ^ 2) ^ 2)) * r ^ (2 * 1)) =
      x₀ / (64 * (x₀ ^ 2 + r ^ 2)) :=
  cauchyKernelExample_u x₀ c r

/-- **[CPSS14, Example 1], p. 10**, (9) for `k = 0`, `m = 5`:
`v = K₂ I₂ + β₀ r + β₁ r³ = −r/(64(x₀² + r²))`, when `x₀ ≠ 0` or `c, r > 0`; with
`cauchyKernelExample_u`, `u + iv = 1/(64 z)`, the Cauchy kernel up to the factor `1/64`. -/
theorem example_1_v {x₀ c r : ℝ} (h : x₀ ≠ 0 ∨ 0 < c ∧ 0 < r) :
    1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2) *
        (r * ∫ t in c..r, (r ^ 2 - t ^ 2) ^ (2 - 1) * (-t / (x₀ ^ 2 + t ^ 2) ^ 3)) +
      (-(x₀ ^ 2 + 2 * c ^ 2) / (64 * (x₀ ^ 2 + c ^ 2) ^ 2) * r ^ (2 * 0 + 1) +
        1 / (64 * (x₀ ^ 2 + c ^ 2) ^ 2) * r ^ (2 * 1 + 1)) =
      -r / (64 * (x₀ ^ 2 + r ^ 2)) :=
  cauchyKernelExample_v h

/-! ## Example 2 -/

/-- **[CPSS14, Example 2], p. 11**: `N⁺(q) = (ω/(πr)) (1/(1 + q²) − (1/r) Im(arctan q))`, read on
the slice `ℂ_η` (`η = ω = x/r`): for `z = x₀ + ir` with `r > 0` and `q = x₀ + rη` off the sphere
(`z ≠ i`), `1/(1 + q²)` is `ψ_η(1/(1 + z²))` (`sliceHom`) and `Im(arctan q)` is the real number
`Im(arctan z)`, the same for every branch of `arctan`. -/
theorem example_2_N_plus (η : unitSphere 3) {z : ℂ} (hz : 0 < z.im) (hzI : z ≠ I) :
    cauchySphereMeanPlus (slicePoint η z) = (π * z.im)⁻¹ •
      (sliceUnit η * (sliceHom η (1 / (1 + z ^ 2)) - ((arctan z).im / z.im) • 1)) :=
  cauchySphereMeanPlus_slicePoint η hz hzI

/-- **[CPSS14, Example 2], p. 11**:
`N⁻(q) = (ω/(πr)) (arctan q + q/(1 + q²) − (1/r) Im(q arctan q))`, on the slice `ℂ_η`
(`η = ω = x/r`), for `z = x₀ + ir`, `r > 0`, `z ≠ i`, with the principal `Complex.arctan`. The
real part of `arctan z` cancels, so the formula holds also on the cut `x₀ = 0`, `r > 1`, where
the principal branch jumps. -/
theorem example_2_N_minus (η : unitSphere 3) {z : ℂ} (hz : 0 < z.im) (hzI : z ≠ I) :
    cauchySphereMeanMinus (slicePoint η z) = (π * z.im)⁻¹ •
      (sliceUnit η * (sliceHom η (arctan z + z / (1 + z ^ 2)) -
        ((z * arctan z).im / z.im) • 1)) :=
  cauchySphereMeanMinus_slicePoint η hz hzI

/-- **[CPSS14, Example 2], p. 11**: `N⁺(q) = A⁺(x₀, r) + ω B⁺(x₀, r)` with the printed
`A⁺ = (1/π) 2x₀/((1 + x₀² − r²)² + 4x₀²r²)` and
`B⁺ = (1/(2πr)) (2(1 + x₀² − r²)/((1 + x₀² − r²)² + 4x₀²r²) − (1/(2r)) ln((x₀² + (r + 1)²)/(x₀² +
(r − 1)²)))`, at every `q = x₀ + x` with `r = |x| > 0` off the sphere (`(x₀, r) ≠ (0, 1)`). -/
theorem example_2_N_plus_axial :
    EqOn cauchySphereMeanPlus
      (radialAxialMul 3 cauchySphereMeanPlusA cauchySphereMeanPlusB fun _ => 1)
      (radialAxialDomain 3 {t | 0 < t 1 ∧ t ≠ ![0, 1]}) :=
  cauchySphereMeanPlus_eq_radialAxialMul

/-- **[CPSS14, Example 2], pp. 11–12**: `N⁻(q) = A⁻(x₀, r) + ω B⁻(x₀, r)` with the printed
`A⁻ = (1/(2π)) ((1/(2r)) ln((x₀² + (r − 1)²)/(x₀² + (r + 1)²)) + 2(x₀² + r² − 1)/((1 + x₀² − r²)² +
4x₀²r²))` and `B⁻ = (x₀/(2πr)) ((1/(2r)) ln((x₀² + (r − 1)²)/(x₀² + (r + 1)²)) + 2(1 + x₀² + r²)/
((1 + x₀² − r²)² + 4x₀²r²))`, at every `q` with `r > 0` off the sphere. -/
theorem example_2_N_minus_axial :
    EqOn cauchySphereMeanMinus
      (radialAxialMul 3 cauchySphereMeanMinusA cauchySphereMeanMinusB fun _ => 1)
      (radialAxialDomain 3 {t | 0 < t 1 ∧ t ≠ ![0, 1]}) :=
  cauchySphereMeanMinus_eq_radialAxialMul

/-- **[CPSS14, Example 2], p. 11**, the first integral for `N⁺` (`N = 1`):
`2π I₁ = 2π ∫_c^r t A⁺(x₀, t) dt = arctan(2x₀/(1 − x₀² − t²))|_{t=c}^{t=r}
= 2 Re(arctan z) − arctan(2x₀/(1 − x₀² − c²))`, `z = x₀ + ir`, for `0 < c ≤ r` and
`x₀² + r² < 1`. The source leaves the last condition implicit; it is what keeps
`1 − x₀² − t²` from vanishing on `[c, r]` and puts `z` in the disc where the principal `arctan`
satisfies `2 Re(arctan z) = arctan(2x₀/(1 − |z|²))`. -/
theorem example_2_plus_I₁ {x₀ c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (h : x₀ ^ 2 + r ^ 2 < 1) :
    2 * π * ∫ t in c..r, t * cauchySphereMeanPlusA ![x₀, t] =
        Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - r ^ 2)) -
          Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2)) ∧
      2 * π * ∫ t in c..r, t * cauchySphereMeanPlusA ![x₀, t] =
        2 * (arctan ((x₀ : ℂ) + r * I)).re - Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2)) :=
  integral_mul_cauchySphereMeanPlusA hc hcr h

/-- **[CPSS14, Example 2], p. 11**, the second integral for `N⁺` (`N = 1`):
`2π I₂ = 2πr ∫_c^r B⁺(x₀, t) dt = (r/(2t)) ln((x₀² + (t + 1)²)/(x₀² + (t − 1)²))|_{t=c}^{t=r}
= 2 Im(arctan z) − (r/(2c)) ln((x₀² + (c + 1)²)/(x₀² + (c − 1)²))`, `z = x₀ + ir`, for `0 < c ≤ r`
and `[c, r]` avoiding the singular point `(0, 1)` of `B⁺` (`x₀ ≠ 0`, or `r < 1`, or `1 < c`); no
branch condition is needed, as `Im(arctan z)` does not depend on the branch. -/
theorem example_2_plus_I₂ {x₀ c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (hx : x₀ ≠ 0 ∨ r < 1 ∨ 1 < c) :
    2 * π * r * ∫ t in c..r, cauchySphereMeanPlusB ![x₀, t] =
        r / (2 * r) * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2)) -
          r / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) ∧
      2 * π * r * ∫ t in c..r, cauchySphereMeanPlusB ![x₀, t] =
        2 * (arctan ((x₀ : ℂ) + r * I)).im -
          r / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) :=
  integral_cauchySphereMeanPlusB hc hcr hx

/-- **[CPSS14, Example 2], p. 12**, the first integral for `N⁻` (`N = 1`):
`2π I₁ = 2π ∫_c^r t A⁻(x₀, t) dt = (x₀ arctan(2x₀/(1 − x₀² − t²))
− (t/2) ln((x₀² + (t + 1)²)/(x₀² + (t − 1)²)))|_{t=c}^{t=r} = 2 Re(z arctan z) − (…)|_{t=c}`,
`z = x₀ + ir`, for `0 < c ≤ r` and `x₀² + r² < 1` (left implicit in the source, as for `N⁺`). -/
theorem example_2_minus_I₁ {x₀ c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (h : x₀ ^ 2 + r ^ 2 < 1) :
    2 * π * ∫ t in c..r, t * cauchySphereMeanMinusA ![x₀, t] =
        (x₀ * Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - r ^ 2)) -
            r / 2 * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2))) -
          (x₀ * Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2)) -
            c / 2 * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2))) ∧
      2 * π * ∫ t in c..r, t * cauchySphereMeanMinusA ![x₀, t] =
        2 * (((x₀ : ℂ) + r * I) * arctan ((x₀ : ℂ) + r * I)).re -
          (x₀ * Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2)) -
            c / 2 * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2))) :=
  integral_mul_cauchySphereMeanMinusA hc hcr h

/-- **[CPSS14, Example 2], p. 12**, the second integral for `N⁻` (`N = 1`):
`2π I₂ = 2πr ∫_c^r B⁻(x₀, t) dt = r ((x₀/(2t)) ln((x₀² + (t + 1)²)/(x₀² + (t − 1)²))
+ arctan(2x₀/(1 − x₀² − t²)))|_{t=c}^{t=r} = 2 Im(z arctan z) − r (…)|_{t=c}`, `z = x₀ + ir`, for
`0 < c ≤ r` and `x₀² + r² < 1` (left implicit in the source). -/
theorem example_2_minus_I₂ {x₀ c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (h : x₀ ^ 2 + r ^ 2 < 1) :
    2 * π * r * ∫ t in c..r, cauchySphereMeanMinusB ![x₀, t] =
        r * (x₀ / (2 * r) * Real.log ((x₀ ^ 2 + (r + 1) ^ 2) / (x₀ ^ 2 + (r - 1) ^ 2)) +
            Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - r ^ 2))) -
          r * (x₀ / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) +
            Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2))) ∧
      2 * π * r * ∫ t in c..r, cauchySphereMeanMinusB ![x₀, t] =
        2 * (((x₀ : ℂ) + r * I) * arctan ((x₀ : ℂ) + r * I)).im -
          r * (x₀ / (2 * c) * Real.log ((x₀ ^ 2 + (c + 1) ^ 2) / (x₀ ^ 2 + (c - 1) ^ 2)) +
            Real.arctan (2 * x₀ / (1 - x₀ ^ 2 - c ^ 2))) :=
  integral_cauchySphereMeanMinusB hc hcr h

/-- **[CPSS14, Example 2], p. 11**: `W⁺(z) = arctan z/(2π)` is a Fueter primitive of `N⁺`:
with `W⁺ = u + iv`, `Δ[u(x₀, r) + ω v(x₀, r)] = N⁺` (`m = 3`, `k = 0`, the Fueter map is `Δ¹`)
on `{q : x₀ + ir ∈ Ξ}`, `Ξ` the upper half plane minus the cut `{x₀ = 0, r ≥ 1}` of the
principal `arctan`. -/
theorem example_2_W_plus :
    EqOn (smoothCKLaplacian (radialAxialMul 3 (holPlaneRe fun z => arctan z / (2 * π))
        (holPlaneIm fun z => arctan z / (2 * π)) fun _ => 1)) cauchySphereMeanPlus
      (radialAxialDomain 3 (planeToC ⁻¹' {z : ℂ | 0 < z.im ∧ (z.re ≠ 0 ∨ z.im < 1)})) :=
  smoothCKLaplacian_radialAxialMul_arctan

/-- **[CPSS14, Example 2], p. 12**: `W⁻(z) = z arctan z/(2π)` is a Fueter primitive of `N⁻`:
`Δ[u(x₀, r) + ω v(x₀, r)] = N⁻` for `W⁻ = u + iv`, on `{q : x₀ + ir ∈ Ξ}`, `Ξ` the upper half
plane minus the cut `{x₀ = 0, r ≥ 1}`. -/
theorem example_2_W_minus :
    EqOn (smoothCKLaplacian (radialAxialMul 3 (holPlaneRe fun z => z * arctan z / (2 * π))
        (holPlaneIm fun z => z * arctan z / (2 * π)) fun _ => 1)) cauchySphereMeanMinus
      (radialAxialDomain 3 (planeToC ⁻¹' {z : ℂ | 0 < z.im ∧ (z.re ≠ 0 ∨ z.im < 1)})) :=
  smoothCKLaplacian_radialAxialMul_mul_arctan

end CliffordAnalysis.CPSS14

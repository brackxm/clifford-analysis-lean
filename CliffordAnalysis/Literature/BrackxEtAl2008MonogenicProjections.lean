/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.InversionProjection
public import CliffordAnalysis.Spherical.OrthosymplecticCasimir
public import CliffordAnalysis.Spherical.PositionMonogenicIrreducibility

/-!
# [BDeSES08]: Explicit formulae for monogenic projections

F. Brackx, H. De Schepper, D. Eelbode and V. Souček, "Explicit formulae for monogenic
projections," in T. E. Simos et al. (eds.), *Numerical Analysis and Applied Mathematics*
(ICNAAM 2008, Psalidi, Kos, 16–20 September 2008), *AIP Conference Proceedings* **1048** (2008),
697–700, doi:10.1063/1.2991024, Zbl 1179.30051.  Read in the authors' preprint dated 31 July 2008
(4 pages, printed pages 1–4, which are cited; the published pages 697–700 are not compared).
Introduction, p. 1: the Fischer decomposition, the monogenic projection
`π_M(p) = p + c_{1,k} x∂p + ⋯ + c_{k,k} xᵏ∂ᵏp` and the projections onto the other pieces (both from
[7]), the classical harmonic projection ([1], [5]).  *An application of the Casimir operator*,
pp. 2–3: the Fischer diagram and the irreducibility of its pieces, the `𝔬𝔰𝔭(1|2)` relations, the
Casimir operator, `2(XY + YX) = XY − 2H` and `r²Δ = E(E + m − 2) + Γ(m − 2 − Γ)`, (1), the
eigenvalues of `Γ` on `M_ℓ`, Theorem 1 (pp. 2–3), the spectrum of `Γ`, Theorem 1A (p. 3).
*An application of the inversion*, pp. 3–4: the inversion `I` and its form on `P_k`, inner to
outer spherical monogenics, the dual diagram (p. 3), Theorem 2, the Lemma, (3), (4) and the
proofs (p. 4).

The setting: `m` is the library's `n`; the spinor space `S` is `Cl_{0,n}` itself
(`CliffordPolynomial n`), one of the paper's examples; `P_k(S)` is
`homogeneousCliffordSubmodule n k`, `M_k` is `homogeneousMonogenicSubmodule n k`, `x` is
`polynomialPosition`, `∂` is `polynomialDirac` (on functions `smoothDirac`), `xᵢ` is
`polynomialCoordinateMultiplication i`, `∂ᵢ` is `polynomialPartialDerivative i` (on functions
`smoothPartial i`), `eᵢ` is `euclideanCliffordGenerator i`, `E` is `polynomialEuler`,
`Γ = −x∂ − E` is `polynomialAngular` (`polynomialAngularLinearMap`), `π_M` is
`homogeneousMonogenicProjectionLinearMap`, the Fischer components `M_{k−s}` of `f = ∑ xˢ M_{k−s}`
are `fischerComponent`.  The `𝔬𝔰𝔭(1|2)` operators are those of the Dirac–Weyl system
`polynomialDiracWeyl n` on the polynomials: `F⁺ = pos`, `F⁻ = dirac`, `H = ospH`, `X = ospX`,
`Y = ospY`, `C = polynomialOspCasimir n`, with `r² = normSq`, `Δ = laplacian`, `E = euler`,
`Γ = gamma`.  `|x|^a` is `(∑ xᵢ²)^{a/2}` (`euclideanNormSq x ^ (a/2)`), `I` is `smoothInversion`,
`x/|x|^m` is `cauchyKernel n`, `f(∂)` is `polynomialPartialSubstitution`.  The constants:
`c_{j,k}` is `monogenicProjectionCoeff n k j`, closed form `(−1)ˢ/(2ˢ s! N(N − 2)⋯)`,
`N = n + 2k − 2`; `c_ℓ = ℓ(ℓ + m − 1)` of Theorem 1 is `casimirProjectionValue`, `d_ℓ` of
Theorem 1A is `angularEigenvalue n k ℓ`, the `c_k` of Theorem 2 is `inversionConstant n k`.

Where the formal statement departs from the paper:

* `S = Cl_{0,n}`; the irreducibility of the pieces `xʲ M_ℓ` (p. 2), true for an irreducible spinor
  module, is false for `S = Cl_{0,n}` as real representations; it is stated for invariant right
  `Cl_{0,n}`-submodules, `n ≥ 3`, `e_N² = −1` (`n ≡ 1, 2 (mod 4)`), the cases `n ≡ 0, 3` being split
  by `(1 ± e_N)/2` (`Spherical/MonogenicInvariantSubmodule.lean`);
* the operators of `𝔬𝔰𝔭(1|2)` are realized on the Clifford polynomials and their relations
  stated; "they generate the action of `𝔬𝔰𝔭(1|2)`" is these relations;
* the constants `c_{j,k}` of [7] are given (the paper does not print them): the recursion
  `c_{j+1,k} = (−1)ʲ c_{j,k}/γ_{j+1}` and the closed forms; the projections onto the other pieces
  ("of order `k`, with less lower order terms", p. 1) are `x^{s+i}∂^{s+i}` combinations,
  `s ≤ s + i ≤ k`;
* Theorems 1 and 1A: "differential operators with constant coefficients of order `2k`" (resp.
  `k`) is read as polynomials of degree `2k` (resp. `k`) in `Γ` with real coefficients (`Γ`
  itself has the polynomial coefficients of `x∂`); in Theorem 1A the eigenvalue `d_ℓ` belongs to
  `x^ℓ M_{k−ℓ}`; the printed values `d_ℓ` are refuted without fixing the index reading;
* the Casimir value is constant on `⨁ₖ xᵏ M_ℓ`: stated piece by piece, `C(xˢ M) = λ_ℓ xˢ M`;
* `f(∂)` puts the Clifford coefficients of `f` on the right, `f(∂) g = ∑ ∂^α g · a_α`, which the
  proof of Theorem 2 needs (`f(∂) = ∂ᵢ g(∂)` for `f = xᵢ g` and `I(f) = x f/|x|^{m+2k}`), with
  `∂^α = ∂₀^{α₀}⋯∂_{n−1}^{α_{n−1}}`; the formulas of p. 4 are stated off the origin, Theorem 2 for
  every `k ≥ 0`; the Lemma's `f ∈ M_{k−1}` is `f ∈ M_d`, `d = k − 1`;
* the dual diagram: `Q(S)`, `M̃_k` are the images under `I`; the arrows
  `∂ I(xʲ M) = −κⱼ I(x^{j+1} M)`, `κ₀ = 0`, so the first arrow of each row is zero; the direct sum
  is the uniqueness of the dual expansion;
* not stated: the integral formula for `π_M` and the Dunkl versions ([4], [5], [7]), mentioned
  without a formula; "the fundamental solution" names `x/|x|^m`.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDeSES08]'s reference key.
-/

@[expose] public section

noncomputable section

open Polynomial ClassicalAnalysis

namespace CliffordAnalysis.BDeSES08

/-! ## Introduction ([BDeSES08, p. 1]) -/

/-- **[BDeSES08, Introduction], p. 1**: each `p ∈ P_k(S)` is `p = ∑_{ℓ ≤ k} x^ℓ M_{k−ℓ}`,
`M_{k−ℓ} ∈ M_{k−ℓ}`. -/
theorem introduction_fischer_exists {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    ∃ M : ℕ → CliffordPolynomial n,
      (∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s)) ∧
      f.1 = Finset.sum (Finset.range (d + 1)) (fun s => polynomialPositionPower s (M s)) :=
  homogeneousCliffordFischer_classical_exists hn f

/-- **[BDeSES08, Introduction], p. 1**: the expansion `p = ∑ x^ℓ M_{k−ℓ}` is unique. -/
theorem introduction_fischer_unique {n d : ℕ} (hn : 0 < n) {M M' : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s))
    (hM' : ∀ s ∈ Finset.range (d + 1), M' s ∈ homogeneousMonogenicSubmodule n (d - s))
    (heq : Finset.sum (Finset.range (d + 1)) (fun s => polynomialPositionPower s (M s)) =
      Finset.sum (Finset.range (d + 1)) (fun s => polynomialPositionPower s (M' s))) :
    ∀ s ∈ Finset.range (d + 1), M s = M' s :=
  homogeneousCliffordFischer_classical_unique hn hM hM' heq

/-- **[BDeSES08, Introduction], p. 1**: `π_M` is the component `M_k` of the Fischer expansion. -/
theorem introduction_projection {n d : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n d) :
    (homogeneousMonogenicProjectionLinearMap hn d f).1 = fischerComponent hn f 0 :=
  homogeneousMonogenicProjection_eq_fischerComponent hn f

/-- **[BDeSES08, Introduction], p. 1** (from [7]): the monogenic projection is
`π_M(p) = p + c_{1,k} x∂p + c_{2,k} x²∂²p + ⋯ + c_{k,k} xᵏ∂ᵏp`. -/
theorem introduction_projection_formula {n k : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n k) :
    (homogeneousMonogenicProjectionLinearMap hn k f).1 =
      ∑ i ∈ Finset.range (k + 1),
        monogenicProjectionCoeff n k i • polynomialPositionPower i (polynomialDiracIterate i f.1) :=
  homogeneousMonogenicProjection_eq_sum hn f

/-- **[BDeSES08, Introduction], p. 1**, the constants: `c_{2s,k} = (−1)ˢ / (2ˢ s! ∏_{i<s}(N − 2i))`,
`N = m + 2k − 2`. -/
theorem introduction_constants_even {n : ℕ} (k s : ℕ) :
    monogenicProjectionCoeff n k (2 * s) =
      (-1) ^ s / (2 ^ s * s.factorial *
        ∏ i ∈ Finset.range s, ((n : ℝ) + 2 * k - 2 - 2 * i)) :=
  monogenicProjectionCoeff_even k s

/-- **[BDeSES08, Introduction], p. 1**, the constants:
`c_{2s+1,k} = (−1)ˢ / (2ˢ s! ∏_{i≤s}(N − 2i))`, `N = m + 2k − 2`. -/
theorem introduction_constants_odd {n : ℕ} (k s : ℕ) :
    monogenicProjectionCoeff n k (2 * s + 1) =
      (-1) ^ s / (2 ^ s * s.factorial *
        ∏ i ∈ Finset.range (s + 1), ((n : ℝ) + 2 * k - 2 - 2 * i)) :=
  monogenicProjectionCoeff_odd k s

/-- **[BDeSES08, Introduction], p. 1** (from [7]): the projection onto `xˢ M_{k−s}` is a
differential operator of order `k` built from `x^{s+i}∂^{s+i}`, `i ≤ k − s`, only. -/
theorem introduction_other_projections {n k s : ℕ} (hn : 0 < n) (hs : s ≤ k)
    (f : HomogeneousCliffordPolynomial n k) :
    polynomialPositionPower s (fischerComponent hn f s) =
      (fischerDiracConstant n (k - s) s 0)⁻¹ •
        ∑ i ∈ Finset.range (k - s + 1), monogenicProjectionCoeff n (k - s) i •
          polynomialPositionPower (s + i) (polynomialDiracIterate (s + i) f.1) :=
  polynomialPositionPower_fischerComponent hn hs f

/-- **[BDeSES08, Introduction], p. 1** (from [1], [5]): the classical differential formula
`∑ⱼ cⱼ r^{2j} Δʲ` for the harmonic projection gives a harmonic polynomial. -/
theorem introduction_harmonic_projection {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    PolynomialHarmonic (homogeneousHarmonicProjection n d f) :=
  homogeneousHarmonicProjection_harmonic hn hf

/-- **[BDeSES08, Introduction], p. 1** (from [1], [5]): the harmonic projection fixes harmonic
polynomials. -/
theorem introduction_harmonic_projection_fix {n d : ℕ} {f : CliffordPolynomial n}
    (hh : PolynomialHarmonic f) :
    homogeneousHarmonicProjection n d f = f :=
  homogeneousHarmonicProjection_eq_self_of_harmonic hh

/-! ## An application of the Casimir operator ([BDeSES08, pp. 2–3]) -/

/-- **[BDeSES08, p. 2]**, the arrows of the Fischer diagram: `∂(x^{t+1} M) = −κ_{t+1} xᵗ M` for
`M ∈ M_k`. -/
theorem fischer_diagram_dirac {n k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (t : ℕ) :
    polynomialDirac (polynomialPositionPower (t + 1) M) =
      -(positionPowerDiracConstant n k (t + 1) • polynomialPositionPower t M) :=
  polynomialDirac_polynomialPositionPower_succ hM hmono t

/-- **[BDeSES08, p. 2]**: each space `xʲ M_k` of the diagram is irreducible, in the right-module
form for `n ≥ 3`, `e_N² = −1`. -/
theorem fischer_diagram_irreducible {n : ℕ} (hn : 3 ≤ n)
    (hE : euclideanPseudoscalar n * euclideanPseudoscalar n = -1) {k j : ℕ}
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ positionMonogenicRightSubmodule n k j)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) :
    V = ⊥ ∨ V = positionMonogenicRightSubmodule n k j :=
  eq_bot_or_eq_top_of_spin_invariant_positionMonogenic hn hE hVM hL

/-- **[BDeSES08, p. 2]**: `{x, x} = −2r²`. -/
theorem osp_pos_pos {n : ℕ} :
    (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).pos +
        (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).pos =
      -2 * (polynomialDiracWeyl n).normSq :=
  (polynomialDiracWeyl n).pos_mul_pos_add

/-- **[BDeSES08, p. 2]**: `{∂, ∂} = −2Δ`. -/
theorem osp_dirac_dirac {n : ℕ} :
    (polynomialDiracWeyl n).dirac * (polynomialDiracWeyl n).dirac +
        (polynomialDiracWeyl n).dirac * (polynomialDiracWeyl n).dirac =
      -2 * (polynomialDiracWeyl n).laplacian :=
  (polynomialDiracWeyl n).dirac_mul_dirac_add

/-- **[BDeSES08, p. 2]**: `{∂, x} = −2(E + m/2)`. -/
theorem osp_dirac_pos {n : ℕ} :
    (polynomialDiracWeyl n).dirac * (polynomialDiracWeyl n).pos +
        (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).dirac =
      -((2 : ℝ) • (polynomialDiracWeyl n).ospH) :=
  (polynomialDiracWeyl n).dirac_mul_pos_add

/-- **[BDeSES08, p. 2]**: `[x, r²] = 0`. -/
theorem osp_pos_normSq {n : ℕ} :
    (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).normSq =
      (polynomialDiracWeyl n).normSq * (polynomialDiracWeyl n).pos :=
  (polynomialDiracWeyl n).pos_commute_normSq

/-- **[BDeSES08, p. 2]**: `[x, Δ] = −2∂`. -/
theorem osp_pos_laplacian {n : ℕ} :
    (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).laplacian -
        (polynomialDiracWeyl n).laplacian * (polynomialDiracWeyl n).pos =
      -2 * (polynomialDiracWeyl n).dirac :=
  (polynomialDiracWeyl n).pos_mul_laplacian_sub

/-- **[BDeSES08, p. 2]**: `[x, E + m/2] = −x`. -/
theorem osp_pos_ospH {n : ℕ} :
    (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).ospH -
        (polynomialDiracWeyl n).ospH * (polynomialDiracWeyl n).pos =
      -(polynomialDiracWeyl n).pos :=
  (polynomialDiracWeyl n).pos_mul_ospH_sub

/-- **[BDeSES08, p. 2]**: `[r², Δ] = −4(E + m/2)`. -/
theorem osp_normSq_laplacian {n : ℕ} :
    (polynomialDiracWeyl n).normSq * (polynomialDiracWeyl n).laplacian -
        (polynomialDiracWeyl n).laplacian * (polynomialDiracWeyl n).normSq =
      -((4 : ℝ) • (polynomialDiracWeyl n).ospH) :=
  (polynomialDiracWeyl n).normSq_mul_laplacian_sub

/-- **[BDeSES08, p. 2]**: `[E + m/2, r²] = 2r²`. -/
theorem osp_ospH_normSq {n : ℕ} :
    (polynomialDiracWeyl n).ospH * (polynomialDiracWeyl n).normSq -
        (polynomialDiracWeyl n).normSq * (polynomialDiracWeyl n).ospH =
      2 * (polynomialDiracWeyl n).normSq :=
  (polynomialDiracWeyl n).ospH_mul_normSq_sub

/-- **[BDeSES08, p. 2]**: `[E + m/2, Δ] = −2Δ`. -/
theorem osp_ospH_laplacian {n : ℕ} :
    (polynomialDiracWeyl n).ospH * (polynomialDiracWeyl n).laplacian -
        (polynomialDiracWeyl n).laplacian * (polynomialDiracWeyl n).ospH =
      -2 * (polynomialDiracWeyl n).laplacian :=
  (polynomialDiracWeyl n).ospH_mul_laplacian_sub

/-- **[BDeSES08, p. 2]**, corrected (`casimir_step_printed`): `2(XY + YX) = 4XY − 2H`. -/
theorem casimir_step {n : ℕ} :
    (2 : ℝ) • ((polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY +
        (polynomialDiracWeyl n).ospY * (polynomialDiracWeyl n).ospX) =
      (4 : ℝ) • ((polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY) -
        (2 : ℝ) • (polynomialDiracWeyl n).ospH :=
  (polynomialDiracWeyl n).two_smul_ospX_mul_ospY_add

/-- **[BDeSES08, p. 2]**: `r²Δ = E(E + m − 2) + Δ_LB`, `Δ_LB = Γ(m − 2 − Γ)`. -/
theorem casimir_laplace_beltrami {n : ℕ} :
    (polynomialDiracWeyl n).normSq * (polynomialDiracWeyl n).laplacian =
      (polynomialDiracWeyl n).euler * ((polynomialDiracWeyl n).euler + (n : _) - 2) +
        (polynomialDiracWeyl n).gamma * ((n : _) - 2 - (polynomialDiracWeyl n).gamma) :=
  (polynomialDiracWeyl n).normSq_mul_laplacian

/-- **[BDeSES08, (1)], p. 2**: `C = −Γ(m − 1 − Γ) + m(m − 2)/4`. -/
theorem equation_1 {n : ℕ} :
    polynomialOspCasimir n = -(polynomialAngularLinearMap *
        ((n : Module.End ℝ (CliffordPolynomial n)) - 1 - polynomialAngularLinearMap)) +
      ((n : ℝ) * (n - 2) / 4) • (1 : Module.End ℝ (CliffordPolynomial n)) :=
  polynomialOspCasimir_eq

/-- **[BDeSES08, p. 2]**: the eigenvalue of `Γ` on `M_ℓ` is `−ℓ`. -/
theorem angular_monogenic {n k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) :
    polynomialAngular M = -(k : ℝ) • M :=
  polynomialAngular_of_homogeneous_monogenic hM hmono

/-- **[BDeSES08, p. 2]**: `C` is constant on `⨁ₖ xᵏ M_ℓ`, with value `ℓ(ℓ + m − 1) + m(m − 2)/4`. -/
theorem casimir_constant {n l : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n l) (s : ℕ) :
    polynomialOspCasimir n (polynomialPositionPower s M) =
      ospCasimirValue n l • polynomialPositionPower s M :=
  polynomialOspCasimir_polynomialPositionPower hM s

/-- **[BDeSES08, p. 2]**: the values of `C` for `ℓ ∈ ℕ` are pairwise different. -/
theorem casimir_values_distinct {n : ℕ} (hn : 0 < n) : Function.Injective (ospCasimirValue n) :=
  ospCasimirValue_injective hn

/-- **[BDeSES08, Theorem 1], p. 2**, corrected (`theorem_1_eigenvalue_printed`): the eigenvalue
of `C` on `x^{k−j} Mⱼ` is `j(j + m − 1) + m(m − 2)/4`. -/
theorem theorem_1_eigenvalue {n j : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n j) (s : ℕ) :
    polynomialOspCasimir n (polynomialPositionPower s M) =
      ospCasimirValue n j • polynomialPositionPower s M :=
  polynomialOspCasimir_polynomialPositionPower hM s

/-- **[BDeSES08, Theorem 1], pp. 2–3**: `πⱼ(k) = ∏_{ℓ ≠ j} (−Γ(m − 1 − Γ) − c_ℓ)/(cⱼ − c_ℓ)`,
`c_ℓ = ℓ(ℓ + m − 1)`, is the projection of `P_k` onto `x^{k−j} Mⱼ`. -/
theorem theorem_1 {n k j : ℕ} (hn : 0 < n) (hj : j ≤ k) (f : HomogeneousCliffordPolynomial n k) :
    aeval polynomialAngularLinearMap (casimirProjectionPolynomial n k j) f.1 =
      polynomialPositionPower (k - j) (fischerComponent hn f (k - j)) :=
  aeval_casimirProjectionPolynomial hn hj f

/-- **[BDeSES08, p. 3]**: the projections of Theorem 1 have order `2k` in `Γ`. -/
theorem theorem_1_order {n k j : ℕ} (hn : 0 < n) (hj : j ≤ k) :
    (casimirProjectionPolynomial n k j).natDegree = 2 * k :=
  natDegree_casimirProjectionPolynomial hn hj

/-- **[BDeSES08, p. 3]**: `Γ` has a simple spectrum on `P_k(S)`: its eigenvalues on the pieces are
pairwise different. -/
theorem angular_spectrum_simple {n d : ℕ} (hn : 0 < n) {s t : ℕ} (hs : s ≤ d) (ht : t ≤ d)
    (h : angularEigenvalue n d s = angularEigenvalue n d t) : s = t :=
  angularEigenvalue_injOn hn hs ht h

/-- **[BDeSES08, p. 3]**: the eigenspaces of `Γ` in `P_k(S)` are exactly the Fischer pieces. -/
theorem angular_eigenspaces {n d : ℕ} (hn : 0 < n) {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (hP0 : P ≠ 0) {μ : ℝ}
    (hΓ : polynomialAngular P = μ • P) :
    ∃ s ≤ d, ∃ M ∈ homogeneousMonogenicSubmodule n (d - s),
      M ≠ 0 ∧ P = polynomialPositionPower s M ∧ μ = angularEigenvalue n d s :=
  exists_eq_polynomialPositionPower_of_polynomialAngular_eq_smul hn hP hP0 hΓ

/-- **[BDeSES08, Theorem 1A], p. 3**, the values (corrected, `theorem_1A_printed`): `Γ` acts on
`xˢ M_l` by `−l` for `s` even and `l + m − 1` for `s` odd. -/
theorem theorem_1A_values {n k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    polynomialAngular (polynomialPositionPower s M) =
      (if Even s then -(k : ℝ) else (k + n : ℝ) - 1) • polynomialPositionPower s M :=
  polynomialAngular_polynomialPositionPower hM hmono s

/-- **[BDeSES08, Theorem 1A], p. 3**: `πⱼ(k) = ∏_{ℓ ≠ j} (Γ − d_ℓ)/(dⱼ − d_ℓ)` is the projection
of `P_k` onto `xʲ M_{k−j}`. -/
theorem theorem_1A {n k j : ℕ} (hn : 0 < n) (hj : j ≤ k) (f : HomogeneousCliffordPolynomial n k) :
    aeval polynomialAngularLinearMap (angularProjectionPolynomial n k j) f.1 =
      polynomialPositionPower j (fischerComponent hn f j) :=
  aeval_angularProjectionPolynomial hn hj f

/-- **[BDeSES08, p. 3]**: the projections of Theorem 1A have order `k` in `Γ`. -/
theorem theorem_1A_order {n k j : ℕ} (hn : 0 < n) (hj : j ≤ k) :
    (angularProjectionPolynomial n k j).natDegree = k :=
  natDegree_angularProjectionPolynomial hn hj

/-! ## An application of the inversion ([BDeSES08, pp. 3–4]) -/

/-- **[BDeSES08, p. 3]**: for `f ∈ P_k(S)`, `I(f) = x/|x|^{m+2k} f`. -/
theorem inversion_homogeneous {n d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n P) x =
      euclideanNormSq x ^ (-((n : ℝ) + 2 * d) / 2) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x * cliffordPolynomialRealize n P x) :=
  smoothInversion_realize_of_mem hP hx

/-- **[BDeSES08, p. 3]**: `I` sends inner spherical monogenics to outer ones. -/
theorem inversion_inner_outer {n k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    IsOuterSphericalMonogenic k (smoothInversion (cliffordPolynomialRealize n P)) :=
  isOuterSphericalMonogenic_smoothInversion hP

/-- **[BDeSES08, p. 3]**: `I` sends the constant `1` to `x/|x|^m`. -/
theorem inversion_one {n : ℕ} :
    cauchyKernel n =
      smoothInversion (cliffordPolynomialRealize n (CliffordPolynomial.tmul 1 1)) :=
  cauchyKernel_eq_smoothInversion_one

/-- **[BDeSES08, p. 3]**: `I` maps `xʲ M_k` to `x^{−j} M̃_k`: `I(xʲ f) = (x/|x|²)ʲ I(f)`. -/
theorem inversion_position_power {n l : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n l) (j : ℕ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n (polynomialPositionPower j P)) x =
      ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ j *
        smoothInversion (cliffordPolynomialRealize n P) x :=
  smoothInversion_realize_polynomialPositionPower hP j hx

/-- **[BDeSES08, p. 3]**: `x/|x|² = −x⁻¹`, so `(x/|x|²)ʲ M̃_k = x^{−j} M̃_k`. -/
theorem inversion_inverse {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        (-(euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) = 1 :=
  ι_mul_neg_inv_smul_ι hx

/-- **[BDeSES08, p. 3]**, the dual diagram: `I(f) = ∑ₛ (x/|x|²)ˢ I(M_{k−s})`. -/
theorem dual_diagram {n k : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n k)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n f.1) x =
      ∑ s ∈ Finset.range (k + 1),
        ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ s *
          smoothInversion (cliffordPolynomialRealize n (fischerComponent hn f s)) x :=
  smoothInversion_realize_eq_sum hn f hx

/-- **[BDeSES08, p. 3]**, the dual diagram is a direct sum. -/
theorem dual_diagram_unique {n k : ℕ} (hn : 0 < n) {M N : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (k + 1), M s ∈ homogeneousMonogenicSubmodule n (k - s))
    (hN : ∀ s ∈ Finset.range (k + 1), N s ∈ homogeneousMonogenicSubmodule n (k - s))
    (h : ∀ x : EuclideanPoint n, x ≠ 0 →
      ∑ s ∈ Finset.range (k + 1),
          ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ s *
            smoothInversion (cliffordPolynomialRealize n (M s)) x =
        ∑ s ∈ Finset.range (k + 1),
          ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ s *
            smoothInversion (cliffordPolynomialRealize n (N s)) x) :
    ∀ s ∈ Finset.range (k + 1), M s = N s :=
  eq_of_sum_smoothInversion_eq hn hM hN h

/-- **[BDeSES08, p. 3]**, the arrows of the dual diagram: `∂ I(xʲ M) = −κⱼ I(x^{j+1} M)`. -/
theorem dual_diagram_dirac {n l : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n l) (j : ℕ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac (smoothInversion (cliffordPolynomialRealize n (polynomialPositionPower j M))) x =
      -(positionPowerDiracConstant n l j •
        smoothInversion (cliffordPolynomialRealize n (polynomialPositionPower (j + 1) M)) x) :=
  smoothDirac_smoothInversion_polynomialPositionPower hM j hx

/-- **[BDeSES08, Theorem 2], p. 4**, corrected (`theorem_2_printed`): for `f ∈ P_k`,
`c_k π_M(f) = |x|^{m+2k−2} x f(∂)(x/|x|^m)` with `c_k = (−1)^{k+1}(m + 2k − 2)⋯(m + 2)m`. -/
theorem theorem_2 {n k : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n k)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    inversionConstant n k • cliffordPolynomialRealize n
        (homogeneousMonogenicProjectionLinearMap hn k f).1 x =
      euclideanNormSq x ^ (((n : ℝ) + 2 * k - 2) / 2) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          polynomialPartialSubstitution f.1 (cauchyKernel n) x) :=
  inversionConstant_smul_realize_monogenicProjection hn f hx

/-- **[BDeSES08, p. 4]**, proof of Theorem 2: the right side of (2) is
`I[f(∂) I(1)] = c_k π_M(f)`. -/
theorem theorem_2_inversion {n k : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n k)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (polynomialPartialSubstitution f.1 (cauchyKernel n)) x =
      inversionConstant n k • cliffordPolynomialRealize n
        (homogeneousMonogenicProjectionLinearMap hn k f).1 x :=
  smoothInversion_polynomialPartialSubstitution hn f hx

/-- **[BDeSES08, Lemma], p. 4**, corrected (`lemma_printed`): for `f ∈ M_{k−1}` (`d = k − 1`),
`(m + 2k − 2) π_M(xᵢ f) = I[∂ᵢ I(f)]`. -/
theorem lemma_inversion {n d : ℕ} (hn : 0 < n) {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n d) (i : Fin n) {x : EuclideanPoint n} (hx : x ≠ 0) :
    ((n : ℝ) + 2 * d) • cliffordPolynomialRealize n (homogeneousMonogenicProjectionLinearMap hn
        (d + 1) ⟨polynomialCoordinateMultiplication i M,
          polynomialCoordinateMultiplication_mem_homogeneous i
            ((mem_homogeneousMonogenicSubmodule _).mp hM).1⟩).1 x =
      smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n M))) x :=
  smul_monogenicProjection_eq_smoothInversion hn hM i hx

/-- **[BDeSES08, (3)], p. 4**: `∂ᵢ I(f) = −(m + 2k − 2) xᵢ |x|^{−(m+2k)} x f +
|x|^{−(m+2k−2)}(eᵢ f + x ∂ᵢ f)` for `f` homogeneous of degree `d = k − 1`. -/
theorem equation_3 {n d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) (i : Fin n) :
    smoothPartial i (smoothInversion (cliffordPolynomialRealize n P)) x =
      (-((n : ℝ) + 2 * d) * x i * euclideanNormSq x ^ (-((n : ℝ) + 2 * d) / 2 - 1)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x * cliffordPolynomialRealize n P x) +
        euclideanNormSq x ^ (-((n : ℝ) + 2 * d) / 2) •
          (euclideanCliffordGenerator i * cliffordPolynomialRealize n P x +
            CliffordAlgebra.ι (euclideanQuadraticForm n) x *
              cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) :=
  smoothPartial_smoothInversion_realize_apply hP hx i

/-- **[BDeSES08, (4)], p. 4**, corrected (`equation_4_printed`):
`I[∂ᵢ I(f)] = (m + 2k − 2) xᵢ f + x(x ∂ᵢ f + eᵢ f)`, `d = k − 1`. -/
theorem equation_4 {n d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) (i : Fin n) :
    smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n P))) x =
      ((n : ℝ) + 2 * d) • (x i • cliffordPolynomialRealize n P x) +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
              cliffordPolynomialRealize n (polynomialPartialDerivative i P) x +
            euclideanCliffordGenerator i * cliffordPolynomialRealize n P x) :=
  smoothInversion_smoothPartial_smoothInversion_eq hP hx i

/-- **[BDeSES08, p. 4]**, proof of the Lemma: the right side of (4) is monogenic for
`f ∈ M_d`. -/
theorem lemma_monogenic {n d : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n d) (i : Fin n) :
    polynomialInversionStep n i M ∈ homogeneousMonogenicSubmodule n (d + 1) :=
  polynomialInversionStep_mem_monogenic hM i

/-- **[BDeSES08, p. 4]**, proof of Theorem 2: `π_M(xᵢ g) = π_M[xᵢ π_M(g)]`. -/
theorem proof_theorem_2_projection {n d : ℕ} (hn : 0 < n) (g : HomogeneousCliffordPolynomial n d)
    (i : Fin n) :
    (homogeneousMonogenicProjectionLinearMap hn (d + 1)
        ⟨polynomialCoordinateMultiplication i (homogeneousMonogenicProjectionLinearMap hn d g).1,
          polynomialCoordinateMultiplication_mem_homogeneous i
            ((mem_homogeneousMonogenicSubmodule _).mp
              (homogeneousMonogenicProjectionLinearMap hn d g).2).1⟩).1 =
      (homogeneousMonogenicProjectionLinearMap hn (d + 1)
        ⟨polynomialCoordinateMultiplication i g.1,
          polynomialCoordinateMultiplication_mem_homogeneous i g.2⟩).1 :=
  monogenicProjection_coordinate_monogenicProjection hn g i

/-- **[BDeSES08, p. 4]**, proof of Theorem 2: `π_M(x g′) = 0`. -/
theorem proof_theorem_2_kernel {n d : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n (d + 1))
    (g : HomogeneousCliffordPolynomial n d) (hf : f.1 = polynomialPosition g.1) :
    (homogeneousMonogenicProjectionLinearMap hn (d + 1) f).1 = 0 :=
  homogeneousMonogenicProjection_polynomialPosition hn f g hf

/-! ## Errata: the printed forms that fail -/

/-- **[BDeSES08, p. 2]**, as printed: `2(XY + YX) = XY − 2H`; false on the polynomials for
`n ≥ 1` (the correct step is `4XY − 2H`, `casimir_step`). -/
theorem casimir_step_printed {n : ℕ} (hn : 0 < n) :
    ¬ (2 : ℝ) • ((polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY +
        (polynomialDiracWeyl n).ospY * (polynomialDiracWeyl n).ospX) =
      (polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY -
        (2 : ℝ) • (polynomialDiracWeyl n).ospH :=
  not_two_smul_ospX_mul_ospY_add_printed hn

/-- **[BDeSES08, Theorem 1], p. 2**, as printed: the eigenvalue of `C` on `x^{k−j} Mⱼ` is
`j(j + m − 1)`; false for `n ≥ 3` at `k = j = 0` (it is `j(j + m − 1) + m(m − 2)/4`). -/
theorem theorem_1_eigenvalue_printed {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∀ (k j : ℕ), j ≤ k → ∀ M ∈ homogeneousMonogenicSubmodule n j,
      polynomialOspCasimir n (polynomialPositionPower (k - j) M) =
        ((j : ℝ) * (j + n - 1)) • polynomialPositionPower (k - j) M :=
  not_forall_polynomialOspCasimir_printed hn

/-- **[BDeSES08, Theorem 1A], p. 3**, as printed: the eigenvalues `d_ℓ = −ℓ` (`ℓ` even),
`m + ℓ` (`ℓ` odd), `ℓ ≤ k`, of `Γ` on `P_k`; false: `d₁ = m + 1` is no eigenvalue on `P_1`. -/
theorem theorem_1A_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ k l, l ≤ k → ∃ f ∈ homogeneousCliffordSubmodule n k, f ≠ 0 ∧
      polynomialAngular f = printedAngularValue n l • f :=
  not_forall_exists_polynomialAngular_eq_printed hn

/-- **[BDeSES08, (4)], p. 4**, as printed: `I[∂ᵢ I(f)] = −(m + 2k − 2) xᵢ f + x(x ∂ᵢ f + eᵢ f)`;
false at `f = 1`, `x = eᵢ`. -/
theorem equation_4_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (d : ℕ) (f : CliffordPolynomial n), f ∈ homogeneousMonogenicSubmodule n d →
      ∀ (i : Fin n) (x : EuclideanPoint n), x ≠ 0 →
        smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n f))) x =
          -((n : ℝ) + 2 * d) • (x i • cliffordPolynomialRealize n f x) +
            CliffordAlgebra.ι (euclideanQuadraticForm n) x *
              (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
                  cliffordPolynomialRealize n (polynomialPartialDerivative i f) x +
                euclideanCliffordGenerator i * cliffordPolynomialRealize n f x) :=
  not_smoothInversion_smoothPartial_printed hn

/-- **[BDeSES08, Lemma], p. 4**, as printed: `−(m + 2k − 2) π_M(xᵢ f) = I[∂ᵢ I(f)]`; false for
`n ≥ 2` at `f = 1`, `x = e₀`. -/
theorem lemma_printed {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ (d : ℕ) (M : CliffordPolynomial n) (hM : M ∈ homogeneousMonogenicSubmodule n d)
      (i : Fin n) (x : EuclideanPoint n), x ≠ 0 →
        -((n : ℝ) + 2 * d) • cliffordPolynomialRealize n (homogeneousMonogenicProjectionLinearMap
            (lt_of_lt_of_le two_pos hn) (d + 1) ⟨polynomialCoordinateMultiplication i M,
              polynomialCoordinateMultiplication_mem_homogeneous i
                ((mem_homogeneousMonogenicSubmodule _).mp hM).1⟩).1 x =
          smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n M))) x :=
  not_neg_smul_monogenicProjection_printed hn

/-- **[BDeSES08, Theorem 2], p. 4**, as printed: `c_k π_M(f) = |x|^{m+2k−2} x f(∂)(x/|x|^m)` with
`c_k = (−1)ᵏ(m + 2k − 2)⋯(m + 2)m`; false for `n ≥ 2` at `k = 1`, `f = x₀`, `x = e₀`. -/
theorem theorem_2_printed {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ (k : ℕ) (f : HomogeneousCliffordPolynomial n k) (x : EuclideanPoint n), x ≠ 0 → 0 < k →
      ((-1) ^ k * ∏ j ∈ Finset.range k, ((n : ℝ) + 2 * j)) • cliffordPolynomialRealize n
          (homogeneousMonogenicProjectionLinearMap (lt_of_lt_of_le two_pos hn) k f).1 x =
        euclideanNormSq x ^ (((n : ℝ) + 2 * k - 2) / 2) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
            polynomialPartialSubstitution f.1 (cauchyKernel n) x) :=
  not_inversionFormula_printed hn

end CliffordAnalysis.BDeSES08

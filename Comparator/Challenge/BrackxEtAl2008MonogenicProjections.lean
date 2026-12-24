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
# The comparator challenge: [BDeSES08]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2008MonogenicProjections.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Polynomial ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSES08

/-! ## Introduction ([BDeSES08, p. 1]) -/

/-- **[BDeSES08, Introduction], p. 1**: each `p ∈ P_k(S)` is `p = ∑_{ℓ ≤ k} x^ℓ M_{k−ℓ}`,
`M_{k−ℓ} ∈ M_{k−ℓ}`. -/
theorem introduction_fischer_exists {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    ∃ M : ℕ → CliffordPolynomial n,
      (∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s)) ∧
      f.1 = Finset.sum (Finset.range (d + 1)) (fun s => polynomialPositionPower s (M s)) := sorry

/-- **[BDeSES08, Introduction], p. 1**: the expansion `p = ∑ x^ℓ M_{k−ℓ}` is unique. -/
theorem introduction_fischer_unique {n d : ℕ} (hn : 0 < n) {M M' : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s))
    (hM' : ∀ s ∈ Finset.range (d + 1), M' s ∈ homogeneousMonogenicSubmodule n (d - s))
    (heq : Finset.sum (Finset.range (d + 1)) (fun s => polynomialPositionPower s (M s)) =
      Finset.sum (Finset.range (d + 1)) (fun s => polynomialPositionPower s (M' s))) :
    ∀ s ∈ Finset.range (d + 1), M s = M' s := sorry

/-- **[BDeSES08, Introduction], p. 1**: `π_M` is the component `M_k` of the Fischer expansion. -/
theorem introduction_projection {n d : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n d) :
    (homogeneousMonogenicProjectionLinearMap hn d f).1 = fischerComponent hn f 0 := sorry

/-- **[BDeSES08, Introduction], p. 1** (from [7]): the monogenic projection is
`π_M(p) = p + c_{1,k} x∂p + c_{2,k} x²∂²p + ⋯ + c_{k,k} xᵏ∂ᵏp`. -/
theorem introduction_projection_formula {n k : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n k) :
    (homogeneousMonogenicProjectionLinearMap hn k f).1 =
      ∑ i ∈ Finset.range (k + 1),
        monogenicProjectionCoeff n k i • polynomialPositionPower i (polynomialDiracIterate i f.1) := sorry

/-- **[BDeSES08, Introduction], p. 1**, the constants: `c_{2s,k} = (−1)ˢ / (2ˢ s! ∏_{i<s}(N − 2i))`,
`N = m + 2k − 2`. -/
theorem introduction_constants_even {n : ℕ} (k s : ℕ) :
    monogenicProjectionCoeff n k (2 * s) =
      (-1) ^ s / (2 ^ s * s.factorial *
        ∏ i ∈ Finset.range s, ((n : ℝ) + 2 * k - 2 - 2 * i)) := sorry

/-- **[BDeSES08, Introduction], p. 1**, the constants:
`c_{2s+1,k} = (−1)ˢ / (2ˢ s! ∏_{i≤s}(N − 2i))`, `N = m + 2k − 2`. -/
theorem introduction_constants_odd {n : ℕ} (k s : ℕ) :
    monogenicProjectionCoeff n k (2 * s + 1) =
      (-1) ^ s / (2 ^ s * s.factorial *
        ∏ i ∈ Finset.range (s + 1), ((n : ℝ) + 2 * k - 2 - 2 * i)) := sorry

/-- **[BDeSES08, Introduction], p. 1** (from [7]): the projection onto `xˢ M_{k−s}` is a
differential operator of order `k` built from `x^{s+i}∂^{s+i}`, `i ≤ k − s`, only. -/
theorem introduction_other_projections {n k s : ℕ} (hn : 0 < n) (hs : s ≤ k)
    (f : HomogeneousCliffordPolynomial n k) :
    polynomialPositionPower s (fischerComponent hn f s) =
      (fischerDiracConstant n (k - s) s 0)⁻¹ •
        ∑ i ∈ Finset.range (k - s + 1), monogenicProjectionCoeff n (k - s) i •
          polynomialPositionPower (s + i) (polynomialDiracIterate (s + i) f.1) := sorry

/-- **[BDeSES08, Introduction], p. 1** (from [1], [5]): the classical differential formula
`∑ⱼ cⱼ r^{2j} Δʲ` for the harmonic projection gives a harmonic polynomial. -/
theorem introduction_harmonic_projection {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    PolynomialHarmonic (homogeneousHarmonicProjection n d f) := sorry

/-- **[BDeSES08, Introduction], p. 1** (from [1], [5]): the harmonic projection fixes harmonic
polynomials. -/
theorem introduction_harmonic_projection_fix {n d : ℕ} {f : CliffordPolynomial n}
    (hh : PolynomialHarmonic f) :
    homogeneousHarmonicProjection n d f = f := sorry

/-! ## An application of the Casimir operator ([BDeSES08, pp. 2–3]) -/

/-- **[BDeSES08, p. 2]**, the arrows of the Fischer diagram: `∂(x^{t+1} M) = −κ_{t+1} xᵗ M` for
`M ∈ M_k`. -/
theorem fischer_diagram_dirac {n k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (t : ℕ) :
    polynomialDirac (polynomialPositionPower (t + 1) M) =
      -(positionPowerDiracConstant n k (t + 1) • polynomialPositionPower t M) := sorry

/-- **[BDeSES08, p. 2]**: each space `xʲ M_k` of the diagram is irreducible, in the right-module
form for `n ≥ 3`, `e_N² = −1`. -/
theorem fischer_diagram_irreducible {n : ℕ} (hn : 3 ≤ n)
    (hE : euclideanPseudoscalar n * euclideanPseudoscalar n = -1) {k j : ℕ}
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ positionMonogenicRightSubmodule n k j)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) :
    V = ⊥ ∨ V = positionMonogenicRightSubmodule n k j := sorry

/-- **[BDeSES08, p. 2]**: `{x, x} = −2r²`. -/
theorem osp_pos_pos {n : ℕ} :
    (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).pos +
        (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).pos =
      -2 * (polynomialDiracWeyl n).normSq := sorry

/-- **[BDeSES08, p. 2]**: `{∂, ∂} = −2Δ`. -/
theorem osp_dirac_dirac {n : ℕ} :
    (polynomialDiracWeyl n).dirac * (polynomialDiracWeyl n).dirac +
        (polynomialDiracWeyl n).dirac * (polynomialDiracWeyl n).dirac =
      -2 * (polynomialDiracWeyl n).laplacian := sorry

/-- **[BDeSES08, p. 2]**: `{∂, x} = −2(E + m/2)`. -/
theorem osp_dirac_pos {n : ℕ} :
    (polynomialDiracWeyl n).dirac * (polynomialDiracWeyl n).pos +
        (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).dirac =
      -((2 : ℝ) • (polynomialDiracWeyl n).ospH) := sorry

/-- **[BDeSES08, p. 2]**: `[x, r²] = 0`. -/
theorem osp_pos_normSq {n : ℕ} :
    (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).normSq =
      (polynomialDiracWeyl n).normSq * (polynomialDiracWeyl n).pos := sorry

/-- **[BDeSES08, p. 2]**: `[x, Δ] = −2∂`. -/
theorem osp_pos_laplacian {n : ℕ} :
    (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).laplacian -
        (polynomialDiracWeyl n).laplacian * (polynomialDiracWeyl n).pos =
      -2 * (polynomialDiracWeyl n).dirac := sorry

/-- **[BDeSES08, p. 2]**: `[x, E + m/2] = −x`. -/
theorem osp_pos_ospH {n : ℕ} :
    (polynomialDiracWeyl n).pos * (polynomialDiracWeyl n).ospH -
        (polynomialDiracWeyl n).ospH * (polynomialDiracWeyl n).pos =
      -(polynomialDiracWeyl n).pos := sorry

/-- **[BDeSES08, p. 2]**: `[r², Δ] = −4(E + m/2)`. -/
theorem osp_normSq_laplacian {n : ℕ} :
    (polynomialDiracWeyl n).normSq * (polynomialDiracWeyl n).laplacian -
        (polynomialDiracWeyl n).laplacian * (polynomialDiracWeyl n).normSq =
      -((4 : ℝ) • (polynomialDiracWeyl n).ospH) := sorry

/-- **[BDeSES08, p. 2]**: `[E + m/2, r²] = 2r²`. -/
theorem osp_ospH_normSq {n : ℕ} :
    (polynomialDiracWeyl n).ospH * (polynomialDiracWeyl n).normSq -
        (polynomialDiracWeyl n).normSq * (polynomialDiracWeyl n).ospH =
      2 * (polynomialDiracWeyl n).normSq := sorry

/-- **[BDeSES08, p. 2]**: `[E + m/2, Δ] = −2Δ`. -/
theorem osp_ospH_laplacian {n : ℕ} :
    (polynomialDiracWeyl n).ospH * (polynomialDiracWeyl n).laplacian -
        (polynomialDiracWeyl n).laplacian * (polynomialDiracWeyl n).ospH =
      -2 * (polynomialDiracWeyl n).laplacian := sorry

/-- **[BDeSES08, p. 2]**, corrected (`casimir_step_printed`): `2(XY + YX) = 4XY − 2H`. -/
theorem casimir_step {n : ℕ} :
    (2 : ℝ) • ((polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY +
        (polynomialDiracWeyl n).ospY * (polynomialDiracWeyl n).ospX) =
      (4 : ℝ) • ((polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY) -
        (2 : ℝ) • (polynomialDiracWeyl n).ospH := sorry

/-- **[BDeSES08, p. 2]**: `r²Δ = E(E + m − 2) + Δ_LB`, `Δ_LB = Γ(m − 2 − Γ)`. -/
theorem casimir_laplace_beltrami {n : ℕ} :
    (polynomialDiracWeyl n).normSq * (polynomialDiracWeyl n).laplacian =
      (polynomialDiracWeyl n).euler * ((polynomialDiracWeyl n).euler + (n : _) - 2) +
        (polynomialDiracWeyl n).gamma * ((n : _) - 2 - (polynomialDiracWeyl n).gamma) := sorry

/-- **[BDeSES08, (1)], p. 2**: `C = −Γ(m − 1 − Γ) + m(m − 2)/4`. -/
theorem equation_1 {n : ℕ} :
    polynomialOspCasimir n = -(polynomialAngularLinearMap *
        ((n : Module.End ℝ (CliffordPolynomial n)) - 1 - polynomialAngularLinearMap)) +
      ((n : ℝ) * (n - 2) / 4) • (1 : Module.End ℝ (CliffordPolynomial n)) := sorry

/-- **[BDeSES08, p. 2]**: the eigenvalue of `Γ` on `M_ℓ` is `−ℓ`. -/
theorem angular_monogenic {n k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) :
    polynomialAngular M = -(k : ℝ) • M := sorry

/-- **[BDeSES08, p. 2]**: `C` is constant on `⨁ₖ xᵏ M_ℓ`, with value `ℓ(ℓ + m − 1) + m(m − 2)/4`. -/
theorem casimir_constant {n l : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n l) (s : ℕ) :
    polynomialOspCasimir n (polynomialPositionPower s M) =
      ospCasimirValue n l • polynomialPositionPower s M := sorry

/-- **[BDeSES08, p. 2]**: the values of `C` for `ℓ ∈ ℕ` are pairwise different. -/
theorem casimir_values_distinct {n : ℕ} (hn : 0 < n) : Function.Injective (ospCasimirValue n) := sorry

/-- **[BDeSES08, Theorem 1], p. 2**, corrected (`theorem_1_eigenvalue_printed`): the eigenvalue
of `C` on `x^{k−j} Mⱼ` is `j(j + m − 1) + m(m − 2)/4`. -/
theorem theorem_1_eigenvalue {n j : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n j) (s : ℕ) :
    polynomialOspCasimir n (polynomialPositionPower s M) =
      ospCasimirValue n j • polynomialPositionPower s M := sorry

/-- **[BDeSES08, Theorem 1], pp. 2–3**: `πⱼ(k) = ∏_{ℓ ≠ j} (−Γ(m − 1 − Γ) − c_ℓ)/(cⱼ − c_ℓ)`,
`c_ℓ = ℓ(ℓ + m − 1)`, is the projection of `P_k` onto `x^{k−j} Mⱼ`. -/
theorem theorem_1 {n k j : ℕ} (hn : 0 < n) (hj : j ≤ k) (f : HomogeneousCliffordPolynomial n k) :
    aeval polynomialAngularLinearMap (casimirProjectionPolynomial n k j) f.1 =
      polynomialPositionPower (k - j) (fischerComponent hn f (k - j)) := sorry

/-- **[BDeSES08, p. 3]**: the projections of Theorem 1 have order `2k` in `Γ`. -/
theorem theorem_1_order {n k j : ℕ} (hn : 0 < n) (hj : j ≤ k) :
    (casimirProjectionPolynomial n k j).natDegree = 2 * k := sorry

/-- **[BDeSES08, p. 3]**: `Γ` has a simple spectrum on `P_k(S)`: its eigenvalues on the pieces are
pairwise different. -/
theorem angular_spectrum_simple {n d : ℕ} (hn : 0 < n) {s t : ℕ} (hs : s ≤ d) (ht : t ≤ d)
    (h : angularEigenvalue n d s = angularEigenvalue n d t) : s = t := sorry

/-- **[BDeSES08, p. 3]**: the eigenspaces of `Γ` in `P_k(S)` are exactly the Fischer pieces. -/
theorem angular_eigenspaces {n d : ℕ} (hn : 0 < n) {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (hP0 : P ≠ 0) {μ : ℝ}
    (hΓ : polynomialAngular P = μ • P) :
    ∃ s ≤ d, ∃ M ∈ homogeneousMonogenicSubmodule n (d - s),
      M ≠ 0 ∧ P = polynomialPositionPower s M ∧ μ = angularEigenvalue n d s := sorry

/-- **[BDeSES08, Theorem 1A], p. 3**, the values (corrected, `theorem_1A_printed`): `Γ` acts on
`xˢ M_l` by `−l` for `s` even and `l + m − 1` for `s` odd. -/
theorem theorem_1A_values {n k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    polynomialAngular (polynomialPositionPower s M) =
      (if Even s then -(k : ℝ) else (k + n : ℝ) - 1) • polynomialPositionPower s M := sorry

/-- **[BDeSES08, Theorem 1A], p. 3**: `πⱼ(k) = ∏_{ℓ ≠ j} (Γ − d_ℓ)/(dⱼ − d_ℓ)` is the projection
of `P_k` onto `xʲ M_{k−j}`. -/
theorem theorem_1A {n k j : ℕ} (hn : 0 < n) (hj : j ≤ k) (f : HomogeneousCliffordPolynomial n k) :
    aeval polynomialAngularLinearMap (angularProjectionPolynomial n k j) f.1 =
      polynomialPositionPower j (fischerComponent hn f j) := sorry

/-- **[BDeSES08, p. 3]**: the projections of Theorem 1A have order `k` in `Γ`. -/
theorem theorem_1A_order {n k j : ℕ} (hn : 0 < n) (hj : j ≤ k) :
    (angularProjectionPolynomial n k j).natDegree = k := sorry

/-! ## An application of the inversion ([BDeSES08, pp. 3–4]) -/

/-- **[BDeSES08, p. 3]**: for `f ∈ P_k(S)`, `I(f) = x/|x|^{m+2k} f`. -/
theorem inversion_homogeneous {n d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n P) x =
      euclideanNormSq x ^ (-((n : ℝ) + 2 * d) / 2) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x * cliffordPolynomialRealize n P x) := sorry

/-- **[BDeSES08, p. 3]**: `I` sends inner spherical monogenics to outer ones. -/
theorem inversion_inner_outer {n k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    IsOuterSphericalMonogenic k (smoothInversion (cliffordPolynomialRealize n P)) := sorry

/-- **[BDeSES08, p. 3]**: `I` sends the constant `1` to `x/|x|^m`. -/
theorem inversion_one {n : ℕ} :
    cauchyKernel n =
      smoothInversion (cliffordPolynomialRealize n (CliffordPolynomial.tmul 1 1)) := sorry

/-- **[BDeSES08, p. 3]**: `I` maps `xʲ M_k` to `x^{−j} M̃_k`: `I(xʲ f) = (x/|x|²)ʲ I(f)`. -/
theorem inversion_position_power {n l : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n l) (j : ℕ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n (polynomialPositionPower j P)) x =
      ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ j *
        smoothInversion (cliffordPolynomialRealize n P) x := sorry

/-- **[BDeSES08, p. 3]**: `x/|x|² = −x⁻¹`, so `(x/|x|²)ʲ M̃_k = x^{−j} M̃_k`. -/
theorem inversion_inverse {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        (-(euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) = 1 := sorry

/-- **[BDeSES08, p. 3]**, the dual diagram: `I(f) = ∑ₛ (x/|x|²)ˢ I(M_{k−s})`. -/
theorem dual_diagram {n k : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n k)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (cliffordPolynomialRealize n f.1) x =
      ∑ s ∈ Finset.range (k + 1),
        ((euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ s *
          smoothInversion (cliffordPolynomialRealize n (fischerComponent hn f s)) x := sorry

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
    ∀ s ∈ Finset.range (k + 1), M s = N s := sorry

/-- **[BDeSES08, p. 3]**, the arrows of the dual diagram: `∂ I(xʲ M) = −κⱼ I(x^{j+1} M)`. -/
theorem dual_diagram_dirac {n l : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n l) (j : ℕ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac (smoothInversion (cliffordPolynomialRealize n (polynomialPositionPower j M))) x =
      -(positionPowerDiracConstant n l j •
        smoothInversion (cliffordPolynomialRealize n (polynomialPositionPower (j + 1) M)) x) := sorry

/-- **[BDeSES08, Theorem 2], p. 4**, corrected (`theorem_2_printed`): for `f ∈ P_k`,
`c_k π_M(f) = |x|^{m+2k−2} x f(∂)(x/|x|^m)` with `c_k = (−1)^{k+1}(m + 2k − 2)⋯(m + 2)m`. -/
theorem theorem_2 {n k : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n k)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    inversionConstant n k • cliffordPolynomialRealize n
        (homogeneousMonogenicProjectionLinearMap hn k f).1 x =
      euclideanNormSq x ^ (((n : ℝ) + 2 * k - 2) / 2) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          polynomialPartialSubstitution f.1 (cauchyKernel n) x) := sorry

/-- **[BDeSES08, p. 4]**, proof of Theorem 2: the right side of (2) is
`I[f(∂) I(1)] = c_k π_M(f)`. -/
theorem theorem_2_inversion {n k : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n k)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothInversion (polynomialPartialSubstitution f.1 (cauchyKernel n)) x =
      inversionConstant n k • cliffordPolynomialRealize n
        (homogeneousMonogenicProjectionLinearMap hn k f).1 x := sorry

/-- **[BDeSES08, Lemma], p. 4**, corrected (`lemma_printed`): for `f ∈ M_{k−1}` (`d = k − 1`),
`(m + 2k − 2) π_M(xᵢ f) = I[∂ᵢ I(f)]`. -/
theorem lemma_inversion {n d : ℕ} (hn : 0 < n) {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n d) (i : Fin n) {x : EuclideanPoint n} (hx : x ≠ 0) :
    ((n : ℝ) + 2 * d) • cliffordPolynomialRealize n (homogeneousMonogenicProjectionLinearMap hn
        (d + 1) ⟨polynomialCoordinateMultiplication i M,
          polynomialCoordinateMultiplication_mem_homogeneous i
            ((mem_homogeneousMonogenicSubmodule _).mp hM).1⟩).1 x =
      smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n M))) x := sorry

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
              cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) := sorry

/-- **[BDeSES08, (4)], p. 4**, corrected (`equation_4_printed`):
`I[∂ᵢ I(f)] = (m + 2k − 2) xᵢ f + x(x ∂ᵢ f + eᵢ f)`, `d = k − 1`. -/
theorem equation_4 {n d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) {x : EuclideanPoint n} (hx : x ≠ 0) (i : Fin n) :
    smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n P))) x =
      ((n : ℝ) + 2 * d) • (x i • cliffordPolynomialRealize n P x) +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
              cliffordPolynomialRealize n (polynomialPartialDerivative i P) x +
            euclideanCliffordGenerator i * cliffordPolynomialRealize n P x) := sorry

/-- **[BDeSES08, p. 4]**, proof of the Lemma: the right side of (4) is monogenic for
`f ∈ M_d`. -/
theorem lemma_monogenic {n d : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n d) (i : Fin n) :
    polynomialInversionStep n i M ∈ homogeneousMonogenicSubmodule n (d + 1) := sorry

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
          polynomialCoordinateMultiplication_mem_homogeneous i g.2⟩).1 := sorry

/-- **[BDeSES08, p. 4]**, proof of Theorem 2: `π_M(x g′) = 0`. -/
theorem proof_theorem_2_kernel {n d : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n (d + 1))
    (g : HomogeneousCliffordPolynomial n d) (hf : f.1 = polynomialPosition g.1) :
    (homogeneousMonogenicProjectionLinearMap hn (d + 1) f).1 = 0 := sorry

/-! ## Errata: the printed forms that fail -/

/-- **[BDeSES08, p. 2]**, as printed: `2(XY + YX) = XY − 2H`; false on the polynomials for
`n ≥ 1` (the correct step is `4XY − 2H`, `casimir_step`). -/
theorem casimir_step_printed {n : ℕ} (hn : 0 < n) :
    ¬ (2 : ℝ) • ((polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY +
        (polynomialDiracWeyl n).ospY * (polynomialDiracWeyl n).ospX) =
      (polynomialDiracWeyl n).ospX * (polynomialDiracWeyl n).ospY -
        (2 : ℝ) • (polynomialDiracWeyl n).ospH := sorry

/-- **[BDeSES08, Theorem 1], p. 2**, as printed: the eigenvalue of `C` on `x^{k−j} Mⱼ` is
`j(j + m − 1)`; false for `n ≥ 3` at `k = j = 0` (it is `j(j + m − 1) + m(m − 2)/4`). -/
theorem theorem_1_eigenvalue_printed {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∀ (k j : ℕ), j ≤ k → ∀ M ∈ homogeneousMonogenicSubmodule n j,
      polynomialOspCasimir n (polynomialPositionPower (k - j) M) =
        ((j : ℝ) * (j + n - 1)) • polynomialPositionPower (k - j) M := sorry

/-- **[BDeSES08, Theorem 1A], p. 3**, as printed: the eigenvalues `d_ℓ = −ℓ` (`ℓ` even),
`m + ℓ` (`ℓ` odd), `ℓ ≤ k`, of `Γ` on `P_k`; false: `d₁ = m + 1` is no eigenvalue on `P_1`. -/
theorem theorem_1A_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ k l, l ≤ k → ∃ f ∈ homogeneousCliffordSubmodule n k, f ≠ 0 ∧
      polynomialAngular f = printedAngularValue n l • f := sorry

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
                euclideanCliffordGenerator i * cliffordPolynomialRealize n f x) := sorry

/-- **[BDeSES08, Lemma], p. 4**, as printed: `−(m + 2k − 2) π_M(xᵢ f) = I[∂ᵢ I(f)]`; false for
`n ≥ 2` at `f = 1`, `x = e₀`. -/
theorem lemma_printed {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ (d : ℕ) (M : CliffordPolynomial n) (hM : M ∈ homogeneousMonogenicSubmodule n d)
      (i : Fin n) (x : EuclideanPoint n), x ≠ 0 →
        -((n : ℝ) + 2 * d) • cliffordPolynomialRealize n (homogeneousMonogenicProjectionLinearMap
            (lt_of_lt_of_le two_pos hn) (d + 1) ⟨polynomialCoordinateMultiplication i M,
              polynomialCoordinateMultiplication_mem_homogeneous i
                ((mem_homogeneousMonogenicSubmodule _).mp hM).1⟩).1 x =
          smoothInversion (smoothPartial i (smoothInversion (cliffordPolynomialRealize n M))) x := sorry

/-- **[BDeSES08, Theorem 2], p. 4**, as printed: `c_k π_M(f) = |x|^{m+2k−2} x f(∂)(x/|x|^m)` with
`c_k = (−1)ᵏ(m + 2k − 2)⋯(m + 2)m`; false for `n ≥ 2` at `k = 1`, `f = x₀`, `x = e₀`. -/
theorem theorem_2_printed {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ (k : ℕ) (f : HomogeneousCliffordPolynomial n k) (x : EuclideanPoint n), x ≠ 0 → 0 < k →
      ((-1) ^ k * ∏ j ∈ Finset.range k, ((n : ℝ) + 2 * j)) • cliffordPolynomialRealize n
          (homogeneousMonogenicProjectionLinearMap (lt_of_lt_of_le two_pos hn) k f).1 x =
        euclideanNormSq x ^ (((n : ℝ) + 2 * k - 2) / 2) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
            polynomialPartialSubstitution f.1 (cauchyKernel n) x) := sorry

end CliffordAnalysis.Comparator.BDeSES08

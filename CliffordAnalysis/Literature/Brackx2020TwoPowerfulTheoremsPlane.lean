/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.CauchyKowalevski
public import ClassicalAnalysis.PotentialTheory.PlaneHarmonicCauchyKowalevski
public import CliffordAnalysis.FunctionTheory.DiracHyperplaneCK
public import CliffordAnalysis.Polynomial.PlaneWittFischer
public import CliffordAnalysis.Spherical.HarmonicPolynomialComplexIrreducibility
public import CliffordAnalysis.Spherical.SpinorMonogenicIrreducibility

/-!
# [Bra20]: Two powerful theorems in Clifford analysis (the 2020 version)

F. Brackx, "Two powerful theorems in Clifford analysis," unpublished manuscript (2020), a reworking
of the conference paper [Bra10]: 7 pages, unnumbered, dated April 17, 2020 (the PDF's creation
date), filed as "Two powerful theorems in The Plane".  Read in full in the author's LaTeX source and
its PDF; the page numbers below are those of the PDF (p. 1 is the title page, pp. 6–7 the
bibliography), and the formulas were checked against the rendered pages.

The manuscript drops [Bra10]'s introduction and its basics of p. 1, specialises the decompositions
to the plane, adds an example and keeps the rest of [Bra10]'s text.  Its Euclidean statements,
each stated as the manuscript states it and proved by one declaration of the library:
Fischer's theorem and the decomposition `P(ℝ^m; ℂ) = ⨁_k ⨁_p r^{2p} H_k(ℝ^m; ℂ)` with the `O(m)`
irreducibility of its terms, and (1) and (2), the decompositions in the plane, `m = 2` (p. 2); the
decomposition of `X₁² 𝔣𝔣†` in (2), `X₁² 𝔣𝔣† = M₂ + X M₁ + X² M₀` (pp. 2–3); the splitting
`H_k = M_k + X M_{k−1}` for real, complex and spinor values and `∂² = −Δ` (p. 3); Proposition 1,
the classical Cauchy–Kowalevski theorem, Proposition 2, the holomorphic and harmonic CK extensions
in the plane, and Theorem 1, the monogenic CK extension (p. 4).  Every statement but the example is
[Bra10]'s, read off the same declarations as `Brackx2010TwoPowerfulTheorems.lean`; where the text is
unchanged its printed forms are unchanged too, and the section *Errata* refutes them with the same
declarations.

The setting is [Bra10]'s: `P(ℝ^m; ℂ)` is `MvPolynomial (Fin m) ℂ`, `H_k` is
`harmonicSubmodule ℂ m k`, `r^{2p} H_k` is `harmonicLayer ℂ m (k, p)`, `q(D)` is
`polyDiffOperator q`; `CliffordPolynomial m` and `ComplexCliffordPolynomial m` are the
`ℝ_{0,m}`- and `ℂ_m`-valued polynomials, with `X`, `∂`, `Δ` the operators `polynomialPosition`,
`polynomialDirac`, `polynomialLaplacian` and their complexifications; the spinor-valued polynomials
are the `ℂ_m`-valued `f` with `f I = f` (`spinorPolynomialSubmodule I`), `I` a primitive
idempotent; `Pin(m)` acts by `L(s) f(x) = s f(s̄ x s)` (`pinActionLinear`).  The manuscript does not
define `𝔣`, `𝔣†`; they are the Witt basis of `ℂ₂` of [Bra10, p. 1] and [BDS10] with `n = 1`,
`𝔣 = ½(e₁ − i e₂)`, `𝔣† = −½(e₁ + i e₂)` (`planeWitt`, `planeWittDagger`), and `p(x) a` is
`complexPolynomialConst p a`.

Where the formal statement departs from the manuscript:

* Fischer's theorem, the decompositions, the splitting and `∂² = −Δ` are read as in [Bra10]
  (real `q`; internal direct sums of complex subspaces, (2) degree by degree,
  `P_d(ℝ²; S) = ⨁_{s ≤ d} X^s M_{d−s}(ℝ²; S)`; the splitting in degree `k + 1`, the sum direct);
  `P(ℝ²; S) = P(ℝ²; ℂ) ⊗ S` is read as the definition of the spinor-valued polynomials;
* "each of the terms in the decomposition (1) is an irreducible `O(m)`-module" stands between the
  decomposition for general `m` and (1), its case `m = 2`; it is stated for both; "each of the
  terms in (2) is an irreducible `Pin(m)`-module" is stated at `m = 2`, for every primitive
  idempotent and in particular for `I = 𝔣𝔣†`, which is one (`equation_2_spinor_space`);
* the example: its spinor space is `S = ℂ₂ 𝔣𝔣†`; "`M_k` monogenic homogeneous of degree `k`" is
  membership in `M_k(ℝ²; S)`; `¼ (z^c)² 𝔣𝔣†` is the scalar `¼` times the polynomial `(z^c)² 𝔣𝔣†`,
  and `X₁` is the coordinate `x` (`X 0`); with the printed `M₁ = −¼ z 𝔣` the identity fails and is
  refuted (Errata), and the corrected `M₁ = ¼ z 𝔣†` is proved;
* Propositions 1 and 2 and Theorem 1 as in [Bra10] (the index set `i < k`, `i + |α| ≤ k`; an open
  `Ω ⊇ (−a, a)` and the rhombus `|Re z| + |Im z| < a` for "`|z| < a`"; `ℝ_{0,m}`-valued functions,
  `m ≥ 2`, a normal neighbourhood for the last coordinate).

Not stated (`decisions.md` D1, Hermitean Clifford analysis): the claim that in dimension 2
monogenicity and Hermitean monogenicity coincide, and the unfinished sentence after it ("With
respect to the homogeneous parts of spinor space, the space `M_k`", p. 3), which is commentary;
the kernels `Ker^r_{a,b}(∂_z)`, `Ker^r_{a,b}(∂_z^†)` and their `U(n)` decompositions (i) and (ii)
(p. 3); the splitting of `S^{(r)}` and Theorem 2, the Hermitean monogenic CK extension (p. 5).  Also
not stated: the two illustrations after Proposition 1 (the Cauchy–Riemann and Laplace equations as
instances of it, p. 4), which are Proposition 2's subject.

The section *Errata* states the manuscript's printed forms that the library refutes, each proved by
one declaration (`decisions.md` D25); the README's errors found in the sources lists them with the
corrected forms.

This file is [Bra20]'s reference key: `references.md` points here and records how the manuscript
was read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace MvPolynomial TensorProduct
open ClassicalAnalysis
open scoped Nat

namespace CliffordAnalysis.Bra20

/-! ### The Fischer decomposition (pp. 2–3) -/

/-- **[Bra20, p. 2], Fischer's theorem [Fis18], existence**: for `q` homogeneous of degree `d`
with real coefficients, every complex homogeneous `P` of degree `k + d` is `Q + qR` with `Q`
homogeneous of degree `k + d`, `q(D)Q = 0`, and `R` homogeneous of degree `k`. -/
theorem fischer_theorem {m d k : ℕ} {q : MvPolynomial (Fin m) ℝ} {P : MvPolynomial (Fin m) ℂ}
    (hq : q.IsHomogeneous d) (hP : P.IsHomogeneous (k + d)) :
    ∃ Q R : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (k + d) ∧ R.IsHomogeneous k ∧
      polyDiffOperator (map (algebraMap ℝ ℂ) q) Q = 0 ∧ P = Q + map (algebraMap ℝ ℂ) q * R :=
  exists_fischer_decomposition_of_real hq hP

/-- **[Bra20, p. 2], Fischer's theorem, uniqueness**: for `q ≠ 0` with real coefficients,
`Q + qR = Q' + qR'` with `q(D)Q = q(D)Q' = 0` forces `Q = Q'` and `R = R'`. -/
theorem fischer_theorem_unique {m : ℕ} {q : MvPolynomial (Fin m) ℝ}
    {Q Q' R R' : MvPolynomial (Fin m) ℂ} (hq : q ≠ 0)
    (hQ : polyDiffOperator (map (algebraMap ℝ ℂ) q) Q = 0)
    (hQ' : polyDiffOperator (map (algebraMap ℝ ℂ) q) Q' = 0)
    (h : Q + map (algebraMap ℝ ℂ) q * R = Q' + map (algebraMap ℝ ℂ) q * R') :
    Q = Q' ∧ R = R' :=
  fischer_decomposition_unique_of_real hq hQ hQ' h

/-- **[Bra20, p. 2]**: `P(ℝ^m; ℂ) = ⨁_k ⨁_p r^{2p} H_k(ℝ^m; ℂ)`, an internal direct sum. -/
theorem decomposition (m : ℕ) : DirectSum.IsInternal (harmonicLayer ℂ m) :=
  isInternal_harmonicLayer

/-- **[Bra20, p. 2]**: each term `r^{2p} H_k(ℝ^m; ℂ)` is an irreducible `O(m)`-module: an
invariant complex subspace is `0` or the term. -/
theorem decomposition_irreducible {m : ℕ} (i : ℕ × ℕ)
    (V : Submodule ℂ (MvPolynomial (Fin m) ℂ)) (hV : V ≤ harmonicLayer ℂ m i)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) p, p ∈ V →
      complexLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = harmonicLayer ℂ m i :=
  eq_bot_or_eq_harmonicLayer_of_orthogonal_invariant i V hV hA

/-- **[Bra20, (1)], p. 2**: in the plane, `P(ℝ²; ℂ) = ⨁_k ⨁_p r^{2p} H_k`, an internal direct
sum. -/
theorem equation_1 : DirectSum.IsInternal (harmonicLayer ℂ 2) :=
  isInternal_harmonicLayer

/-- **[Bra20, (1)], p. 2**: each term `r^{2p} H_k` of (1) is an irreducible `O(2)`-module. -/
theorem equation_1_irreducible (i : ℕ × ℕ) (V : Submodule ℂ (MvPolynomial (Fin 2) ℂ))
    (hV : V ≤ harmonicLayer ℂ 2 i)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin 2) ℝ) p, p ∈ V →
      complexLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = harmonicLayer ℂ 2 i :=
  eq_bot_or_eq_harmonicLayer_of_orthogonal_invariant i V hV hA

/-- **[Bra20, (1)], p. 2**: every term `r^{2p} H_k` of (1) is nonzero. -/
theorem equation_1_ne_bot (i : ℕ × ℕ) : harmonicLayer ℂ 2 i ≠ ⊥ :=
  harmonicLayer_ne_bot le_rfl i

/-- **[Bra20, (2)], p. 2**, degree by degree: for an idempotent `I` of `ℂ₂`,
`P_d(ℝ²; S) = ⨁_{s ≤ d} X^s M_{d−s}`, `S = ℂ₂ I`, the pieces independent and spanning. -/
theorem equation_2 {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2} (hI : I * I = I) (d : ℕ) :
    iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d :=
  spinorFischer_internal_directSum two_pos hI d

/-- **[Bra20, (2)], p. 2**: for `I` a primitive idempotent of `ℂ₂`, each term `X^p M_k` of (2) is
an irreducible `Pin(2)`-module: a complex subspace invariant under every `L(s)`, `s ∈ Pin(2)`, is
`0` or the term. -/
theorem equation_2_irreducible {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2} (hI : I * I = I)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra 2, ∃ z : ℂ, I * c * I = z • I) {k p : ℕ}
    {V : Submodule ℂ (ComplexCliffordPolynomial 2)}
    (hV : V ≤ (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower 2 p))
    (hL : ∀ s : pinGroup (euclideanQuadraticForm 2), ∀ f ∈ V,
      (pinActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower 2 p) :=
  spinorPositionMonogenic_eq_bot_or_eq_of_pin_invariant two_pos hI hprim hV hL

/-- **[Bra20, (2)], p. 2**: `𝔣𝔣†` is a nonzero primitive idempotent of `ℂ₂`,
`𝔣𝔣† ℂ₂ 𝔣𝔣† = ℂ 𝔣𝔣†`, so `S = ℂ₂ 𝔣𝔣†` is a spinor space. -/
theorem equation_2_spinor_space :
    planeWitt * planeWittDagger * (planeWitt * planeWittDagger) = planeWitt * planeWittDagger ∧
      planeWitt * planeWittDagger ≠ 0 ∧
      ∀ c, ∃ z : ℂ, planeWitt * planeWittDagger * c * (planeWitt * planeWittDagger) =
        z • (planeWitt * planeWittDagger) :=
  planeWittIdempotent_isPrimitive

/-- **[Bra20, (2)], p. 2**, in full for `S = ℂ₂ 𝔣𝔣†`: the degree-`d` spinor-valued polynomials
are the internal direct sum of the `X^s M_{d−s}(ℝ²; S)`, each a nonzero irreducible
`Pin(2)`-module. -/
theorem equation_2_full (d : ℕ) :
    (iSupIndep (spinorPositionMonogenicPiece (planeWitt * planeWittDagger) d) ∧
      ⨆ s, spinorPositionMonogenicPiece (planeWitt * planeWittDagger) d s =
        spinorHomogeneousSubmodule (planeWitt * planeWittDagger) d) ∧
    ∀ s : Fin (d + 1),
      (spinorPositionMonogenicPiece (planeWitt * planeWittDagger) d s ≠ ⊥ ↔
        2 ≤ 2 ∨ (s : ℕ) = d) ∧
      ∀ V : Submodule ℂ (ComplexCliffordPolynomial 2),
        V ≤ spinorPositionMonogenicPiece (planeWitt * planeWittDagger) d s →
        (∀ g : pinGroup (euclideanQuadraticForm 2), ∀ f ∈ V,
          (pinActionLinear g).baseChange ℂ f ∈ V) →
        V = ⊥ ∨ V = spinorPositionMonogenicPiece (planeWitt * planeWittDagger) d s :=
  spinorFischer_irreducible_pieces two_pos planeWittIdempotent_mul_self
    planeWittIdempotent_ne_zero planeWittIdempotent_primitive d

/-- **[Bra20, pp. 2–3]**, the example: `X₁² 𝔣𝔣† = M₂ + X M₁ + X² M₀` with `M₂ = ¼ (z^c)² 𝔣𝔣†`,
`M₁ = ¼ z 𝔣†` (printed `−¼ z 𝔣`, Errata), `M₀ = −½ 𝔣𝔣†`, `z = x + iy`, `z^c = x − iy`. -/
theorem example_decomposition :
    complexPolynomialConst (X 0 ^ 2) (planeWitt * planeWittDagger) =
      (1 / 4 : ℂ) • complexPolynomialConst ((X 0 - C I * X 1) ^ 2) (planeWitt * planeWittDagger) +
        complexPolynomialPosition 2
          ((1 / 4 : ℂ) • complexPolynomialConst (X 0 + C I * X 1) planeWittDagger) +
        complexPolynomialPositionPower 2 2
          (-(1 / 2 : ℂ) • complexPolynomialConst 1 (planeWitt * planeWittDagger)) :=
  complexPolynomialConst_X_sq_planeWitt

/-- **[Bra20, p. 2]**, the example: `M₂ = ¼ (z^c)² 𝔣𝔣†` is a spinor-valued monogenic homogeneous
polynomial of degree 2, `M₂ ∈ M₂(ℝ²; S)`. -/
theorem example_M₂ :
    (1 / 4 : ℂ) • complexPolynomialConst ((X 0 - C I * X 1) ^ 2) (planeWitt * planeWittDagger) ∈
      spinorMonogenicSubmodule (planeWitt * planeWittDagger) 2 :=
  planeFischer_M₂_mem

/-- **[Bra20, p. 2]**, the example: `M₁ = ¼ z 𝔣†` is a spinor-valued monogenic homogeneous
polynomial of degree 1. -/
theorem example_M₁ :
    (1 / 4 : ℂ) • complexPolynomialConst (X 0 + C I * X 1) planeWittDagger ∈
      spinorMonogenicSubmodule (planeWitt * planeWittDagger) 1 :=
  planeFischer_M₁_mem

/-- **[Bra20, p. 2]**, the example: `M₀ = −½ 𝔣𝔣†` is a spinor-valued monogenic homogeneous
polynomial of degree 0. -/
theorem example_M₀ :
    -(1 / 2 : ℂ) • complexPolynomialConst 1 (planeWitt * planeWittDagger) ∈
      spinorMonogenicSubmodule (planeWitt * planeWittDagger) 0 :=
  planeFischer_M₀_mem


/-- **[Bra20, p. 3]**: `H_k = M_k + X M_{k−1}` for real (`ℝ_{0,m}`-valued) harmonic
polynomials, in degree `k + 1`, the sum direct, `m ≥ 1`. -/
theorem splitting_real {m k : ℕ} (hm : 0 < m) :
    homogeneousHarmonicSubmodule m (k + 1) =
        homogeneousMonogenicSubmodule m (k + 1) ⊔ homogeneousMonogenicPositionSubmodule m k ∧
      Disjoint (homogeneousMonogenicSubmodule m (k + 1))
        (homogeneousMonogenicPositionSubmodule m k) :=
  homogeneousHarmonic_fischer_directSum hm

/-- **[Bra20, p. 3]**: `H_k = M_k + X M_{k−1}` for complex (`ℂ_m`-valued) harmonic polynomials,
in degree `k + 1`, the sum direct, `m ≥ 1`. -/
theorem splitting_complex {m : ℕ} (hm : 0 < m) (k : ℕ) :
    complexHarmonicSubmodule m (k + 1) =
        complexMonogenicSubmodule m (k + 1) ⊔ complexMonogenicPositionSubmodule m k ∧
      Disjoint (complexMonogenicSubmodule m (k + 1)) (complexMonogenicPositionSubmodule m k) :=
  complexHarmonic_fischer_directSum hm k

/-- **[Bra20, p. 3]**: `H_k = M_k + X M_{k−1}` for spinor-valued harmonic polynomials, in degree
`k + 1`, the sum direct, `m ≥ 1`, `I` an idempotent. -/
theorem splitting_spinor {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (k : ℕ) :
    spinorHarmonicSubmodule I (k + 1) =
        spinorMonogenicSubmodule I (k + 1) ⊔ spinorMonogenicPositionSubmodule I k ∧
      Disjoint (spinorMonogenicSubmodule I (k + 1)) (spinorMonogenicPositionSubmodule I k) :=
  spinorHarmonic_fischer_directSum hm hI k

/-- **[Bra20, p. 3]**: the Dirac operator is a square root of the Laplacian, `∂_X² = −Δ`, on
real (`ℝ_{0,m}`-valued) polynomials. -/
theorem dirac_sq {m : ℕ} (f : CliffordPolynomial m) :
    polynomialDirac (polynomialDirac f) = -polynomialLaplacian f :=
  polynomialDirac_sq f

/-- **[Bra20, p. 3]**: `∂_X² = −Δ` on complex (`ℂ_m`-valued) polynomials. -/
theorem dirac_sq_complex {m : ℕ} (f : ComplexCliffordPolynomial m) :
    complexPolynomialDirac m (complexPolynomialDirac m f) = -complexPolynomialLaplacian m f :=
  complexPolynomialDirac_sq f

/-- **[Bra20, p. 3]**: `∂_X² = −Δ` on spinor-valued polynomials, `∂_X f` again spinor-valued. -/
theorem dirac_sq_spinor {m : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    {f : ComplexCliffordPolynomial m} (hf : f ∈ spinorPolynomialSubmodule I) :
    complexPolynomialDirac m f ∈ spinorPolynomialSubmodule I ∧
      complexPolynomialDirac m (complexPolynomialDirac m f) = -complexPolynomialLaplacian m f :=
  spinorPolynomialDirac_sq hf

/-! ### The Cauchy–Kovalevskaya extension (p. 4) -/

/-- **[Bra20, Proposition 1], p. 4**: for `k ≥ 1`, `f₀, …, f_{k−1}` analytic at the origin of
`ℝⁿ` and `F` analytic at the jet of the data, the initial value problem
`∂_t^k h(x, t) = F(x, t, ∂_t^i ∂_x^α h)`, `i < k`, `i + |α| ≤ k`, `∂_t^j h(x, 0) = f_j(x)`,
`j < k`, has a solution analytic on an open preconnected neighbourhood `U` of the origin, and
every analytic solution on `U` is this one. -/
theorem proposition_1 {n k : ℕ} (hk : 0 < k)
    (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → ℝ) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hf : ∀ j < k, AnalyticAt ℝ (f j) 0)
    (hF : AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0)) :
    ∃ U, IsOpen U ∧ IsPreconnected U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
      ∃ h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, AnalyticOnNhd ℝ h U ∧
        (∀ p ∈ U, mixedPartial k 0 h p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p)) ∧
        (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) ∧
        ∀ g, AnalyticOnNhd ℝ g U →
          (∀ p ∈ U, mixedPartial k 0 g p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 g p)) →
          (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 g (x, 0) = f j x) →
            EqOn g h U :=
  cauchyKowalevski_scalar hk F f hf hF

/-- **[Bra20, Proposition 1], p. 4**, for systems: the same for `h` with values in `ℝᴺ`. -/
theorem proposition_1_system {n N k : ℕ} (hk : 0 < k)
    (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → Fin N → ℝ) → (Fin N → ℝ))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) (hf : ∀ j < k, AnalyticAt ℝ (f j) 0)
    (hF : AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0)) :
    ∃ U, IsOpen U ∧ IsPreconnected U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
      ∃ h : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ), AnalyticOnNhd ℝ h U ∧
        (∀ p ∈ U, mixedPartial k 0 h p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p)) ∧
        (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) ∧
        ∀ g, AnalyticOnNhd ℝ g U →
          (∀ p ∈ U, mixedPartial k 0 g p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 g p)) →
          (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 g (x, 0) = f j x) →
            EqOn g h U :=
  cauchyKowalevski hk F f hf hF

/-- **[Bra20, Proposition 1], p. 4**, the uniqueness of the analytic solution: two solutions
analytic at the origin, with the same data, agree near the origin. -/
theorem proposition_1_unique {n N k : ℕ} (hk : 0 < k)
    (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → Fin N → ℝ) → (Fin N → ℝ))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) (hf : ∀ j < k, AnalyticAt ℝ (f j) 0)
    (hF : AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0))
    {g h : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)} (hg : AnalyticAt ℝ g 0)
    (hh : AnalyticAt ℝ h 0)
    (hgP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 g p =
      F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 g p))
    (hhP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 h p =
      F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p))
    (hgD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 g (x, 0) = f j x)
    (hhD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) : g =ᶠ[𝓝 0] h :=
  cauchyKowalevski_germ_unique hk F f hf hF hg hh hgP hhP hgD hhD

/-- **[Bra20, Proposition 2], p. 4**, holomorphic part: for `f₀` real-analytic in `|x| < a`,
`F(z) = exp(iy d/dx)[f₀(x)] = ∑_k (1/k!) i^k y^k f₀^{(k)}(x)` converges on an open `Ω ⊆ ℂ`
containing `(−a, a)`, is holomorphic there, and `F|_ℝ = f₀`. -/
theorem proposition_2 {a : ℝ} {f₀ : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f₀ (Ioo (-a) a)) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ Ω) ∧
      (∀ z ∈ Ω, HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re)
        (holomorphicCKSeries f₀ z)) ∧
      DifferentiableOn ℂ (holomorphicCKSeries f₀) Ω ∧
      ∀ x ∈ Ioo (-a) a, holomorphicCKSeries f₀ x = f₀ x :=
  exists_isOpen_holomorphicCKSeries hf

/-- **[Bra20, Proposition 2], p. 4**, on the disc: if `f₀` is the restriction to `(−a, a)` of a
function `g` holomorphic in `|z| < a`, the series converges to `g` on the rhombus
`|Re z| + |Im z| < a`. -/
theorem proposition_2_rhombus {a : ℝ} {f₀ : ℝ → ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 a)) (hgf : ∀ x ∈ Ioo (-a) a, g x = f₀ x) {z : ℂ}
    (hz : |z.re| + |z.im| < a) :
    HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re) (g z) ∧
      holomorphicCKSeries f₀ z = g z :=
  hasSum_holomorphicCKSeries_of_ball hg hgf hz

/-- **[Bra20, Proposition 2], p. 4**, harmonic part: for `f₀`, `f₁` real-analytic in `|x| < a`,
`G(z) = ∑_j ((−1)^j/(2j)!) y^{2j} f₀^{(2j)}(x) + ∑_j ((−1)^j/(2j+1)!) y^{2j+1} f₁^{(2j)}(x)`
converges on an open `Ω ⊆ ℂ` containing `(−a, a)`, is harmonic there, and `G|_ℝ = f₀`,
`∂G/∂y|_ℝ = f₁`. -/
theorem proposition_2_harmonic {a : ℝ} {f₀ f₁ : ℝ → ℂ}
    (hf₀ : AnalyticOnNhd ℝ f₀ (Ioo (-a) a)) (hf₁ : AnalyticOnNhd ℝ f₁ (Ioo (-a) a)) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ Ω) ∧
      (∀ z ∈ Ω, Summable (harmonicCKEvenTerm f₀ z) ∧ Summable (harmonicCKOddTerm f₁ z)) ∧
      HarmonicOnNhd (harmonicCKSeries f₀ f₁) Ω ∧
      ∀ x ∈ Ioo (-a) a, harmonicCKSeries f₀ f₁ x = f₀ x ∧
        fderiv ℝ (harmonicCKSeries f₀ f₁) x I = f₁ x :=
  exists_isOpen_harmonicCKSeries hf₀ hf₁

/-- **[Bra20, Theorem 1], p. 4**, `m = n + 1 ≥ 2`: an `ℝ_{0,m}`-valued `f̃`, real-analytic in
an open set `Ω̃ ⊆ ℝ^{m−1}` (identified with `X_m = 0`), has a monogenic extension `f` to
an open neighbourhood `Ω` of `Ω̃`, normal for `X_m`, unique there. -/
theorem theorem_1 {n : ℕ} (hn : n ≠ 0) {Ω₀ : Set (EuclideanPoint n)} (hΩ₀ : IsOpen Ω₀)
    {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hf₀ : AnalyticOnNhd ℝ (fun x => euclideanCliffordCoordinateEquiv (n + 1) (f₀ x)) Ω₀) :
    ∃ Ω : Set (EuclideanPoint (n + 1)), IsLastNormalNhd Ω₀ Ω ∧
      ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd f Ω ∧ (∀ x ∈ Ω₀, f (Fin.snoc x 0) = f₀ x) ∧
        ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          SmoothMonogenicOnNhd g Ω → (∀ x ∈ Ω₀, g (Fin.snoc x 0) = f₀ x) → EqOn g f Ω :=
  exists_isLastNormalNhd_smoothMonogenicOnNhd_snoc_eq hn hΩ₀ hf₀

/-- **[Bra20, Theorem 1], p. 4**, the uniqueness: two monogenic functions in a normal
neighbourhood `Ω` of `Ω̃` with the same restriction to `Ω̃` agree in `Ω`. -/
theorem theorem_1_unique {n : ℕ} (hn : n ≠ 0) {Ω₀ : Set (EuclideanPoint n)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsLastNormalNhd Ω₀ Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) (hg : SmoothMonogenicOnNhd g Ω)
    (h : ∀ x ∈ Ω₀, f (Fin.snoc x 0) = g (Fin.snoc x 0)) : EqOn f g Ω :=
  hΩ.eqOn_of_smoothMonogenicOnNhd hn hf hg h

/-- **[Bra20, Theorem 1], p. 4**, the series: if `Ω̃` contains the origin and `f` is monogenic
in an open `Ω ⊇ Ω̃` with `f|_{Ω̃} = f̃`, then near the origin
`f(X₁, …, X_m) = exp(X_m e_m ∂̃)[f̃] = ∑_k (1/k!) X_m^k (e_m ∂̃)^k [f̃]`, in coordinates. -/
theorem theorem_1_series {n : ℕ} (hn : n ≠ 0) {Ω₀ : Set (EuclideanPoint n)} (hΩ₀ : IsOpen Ω₀)
    (h0 : (0 : EuclideanPoint n) ∈ Ω₀) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hsub : ∀ x ∈ Ω₀, (Fin.snoc x 0 : EuclideanPoint (n + 1)) ∈ Ω)
    {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) (hres : ∀ x ∈ Ω₀, f (Fin.snoc x 0) = f₀ x) :
    ∃ V ∈ 𝓝 (0 : EuclideanPoint (n + 1)), ∀ X ∈ V,
      HasSum (fun k : ℕ => (X (Fin.last n) ^ k / (k.factorial : ℝ)) •
          euclideanCliffordCoordinateEquiv (n + 1) ((hyperplaneCKOperator^[k] f₀) (Fin.init X)))
        (euclideanCliffordCoordinateEquiv (n + 1) (f X)) :=
  exists_mem_nhds_hasSum_hyperplaneCKOperator_iterate hn hΩ₀ h0 hΩ hsub hf hres

/-- **[Bra20, Theorem 1], p. 4**, both halves: for `0 ∈ Ω̃`, the monogenic extension to a normal
neighbourhood, unique there, and its series `exp(X_m e_m ∂̃)[f̃]` near the origin. -/
theorem theorem_1_full {n : ℕ} (hn : n ≠ 0) {Ω₀ : Set (EuclideanPoint n)} (hΩ₀ : IsOpen Ω₀)
    (h0 : (0 : EuclideanPoint n) ∈ Ω₀) {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hf₀ : AnalyticOnNhd ℝ (fun x => euclideanCliffordCoordinateEquiv (n + 1) (f₀ x)) Ω₀) :
    ∃ Ω : Set (EuclideanPoint (n + 1)), IsLastNormalNhd Ω₀ Ω ∧
      ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd f Ω ∧ (∀ x ∈ Ω₀, f (Fin.snoc x 0) = f₀ x) ∧
        (∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          SmoothMonogenicOnNhd g Ω → (∀ x ∈ Ω₀, g (Fin.snoc x 0) = f₀ x) → EqOn g f Ω) ∧
        ∃ V ∈ 𝓝 (0 : EuclideanPoint (n + 1)), ∀ X ∈ V,
          HasSum (fun k : ℕ => (X (Fin.last n) ^ k / (k.factorial : ℝ)) •
              euclideanCliffordCoordinateEquiv (n + 1)
                ((hyperplaneCKOperator^[k] f₀) (Fin.init X)))
            (euclideanCliffordCoordinateEquiv (n + 1) (f X)) :=
  exists_isLastNormalNhd_smoothMonogenicOnNhd_snoc_eq_hasSum hn hΩ₀ h0 hf₀

/-! ### Errata: the printed forms that fail -/

/-- **[Bra20, Proposition 1], p. 4**, as printed, with the index set `|α| + i ≤ k`, which admits
`(i, α) = (k, 0)`: then the equation may involve `∂_t^k h` on its right-hand side, and the
statement fails: for `F = J_{(k,0)} + 1` it reads `∂_t^k h = ∂_t^k h + 1` (`n = k = 1`). The
corrected index set `i < k` is `proposition_1`. -/
theorem proposition_1_printed : ¬ ∀ (n k : ℕ), 0 < k →
    ∀ (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndexPrinted n k → ℝ) → ℝ)
      (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j < k, AnalyticAt ℝ (f j) 0) →
      AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0) →
      ∃ U, IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
        ∃ h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, AnalyticOnNhd ℝ h U ∧
          (∀ p ∈ U, mixedPartial k 0 h p =
            F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p)) ∧
          (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) :=
  not_cauchyKowalevski_printed

/-- **[Bra20, Proposition 2], p. 4**, holomorphic part as printed: "`F` is holomorphic in
`|z| < a` and `F|_ℝ = f₀`". It fails for `a = 2`, `f₀(x) = 1/(1 + x²)`: a holomorphic `F` on
`|z| < 2` equal to `f₀` on `(−2, 2)` would satisfy `(1 + z²)F(z) = 1`, false at `z = i`. The
corrected forms are `proposition_2` and `proposition_2_rhombus`. -/
theorem proposition_2_printed :
    ¬ ∀ a > 0, ∀ f₀ : ℝ → ℂ, AnalyticOnNhd ℝ f₀ (Ioo (-a) a) →
      DifferentiableOn ℂ (holomorphicCKSeries f₀) (ball 0 a) ∧
        ∀ x ∈ Ioo (-a) a, holomorphicCKSeries f₀ x = f₀ x :=
  not_holomorphicCKSeries_printed

/-- **[Bra20, Proposition 2], p. 4**, harmonic part as printed: "`G` is harmonic in `|z| < a`,
`G|_ℝ = f₀`, `∂G/∂y|_ℝ = f₁`". It fails for `a = 2`, `f₀(x) = 1/(1 + x²)`, `f₁ = 0`. The
corrected form is `proposition_2_harmonic`. -/
theorem proposition_2_harmonic_printed :
    ¬ ∀ a > 0, ∀ f₀ f₁ : ℝ → ℂ, AnalyticOnNhd ℝ f₀ (Ioo (-a) a) →
      AnalyticOnNhd ℝ f₁ (Ioo (-a) a) →
      HarmonicOnNhd (harmonicCKSeries f₀ f₁) (ball 0 a) ∧
        ∀ x ∈ Ioo (-a) a, harmonicCKSeries f₀ f₁ x = f₀ x ∧
          fderiv ℝ (harmonicCKSeries f₀ f₁) x I = f₁ x :=
  not_harmonicCKSeries_printed

/-- **[Bra20, p. 2]**, the example as printed, with `M₁ = −¼ z 𝔣`: it fails; at `(x, y) = (1, 0)`
it would give `𝔣𝔣† = ¼ + ½ 𝔣𝔣†` in `ℂ₂`, so `0 = 𝔣 · 𝔣𝔣† = ¼ 𝔣`.  The corrected form, with
`M₁ = ¼ z 𝔣†`, is `example_decomposition`. -/
theorem example_decomposition_printed :
    complexPolynomialConst (X 0 ^ 2) (planeWitt * planeWittDagger) ≠
      (1 / 4 : ℂ) • complexPolynomialConst ((X 0 - C I * X 1) ^ 2) (planeWitt * planeWittDagger) +
        complexPolynomialPosition 2
          (-(1 / 4 : ℂ) • complexPolynomialConst (X 0 + C I * X 1) planeWitt) +
        complexPolynomialPositionPower 2 2
          (-(1 / 2 : ℂ) • complexPolynomialConst 1 (planeWitt * planeWittDagger)) :=
  complexPolynomialConst_X_sq_planeWitt_ne

end CliffordAnalysis.Bra20

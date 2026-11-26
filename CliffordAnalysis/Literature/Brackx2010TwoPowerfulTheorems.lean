/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.CauchyKowalevski
public import ClassicalAnalysis.PotentialTheory.PlaneHarmonicCauchyKowalevski
public import CliffordAnalysis.FunctionTheory.DiracHyperplaneCK
public import CliffordAnalysis.Spherical.HarmonicPolynomialComplexIrreducibility
public import CliffordAnalysis.Spherical.SpinorMonogenicIrreducibility
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# [Bra10]: Two powerful theorems in Clifford analysis

F. Brackx, "Two powerful theorems in Clifford analysis," in T. E. Simos, G. Psihoyios and
Ch. Tsitouras (eds.), *Numerical Analysis and Applied Mathematics* (ICNAAM 2010, Rhodes), AIP
Conference Proceedings **1281**, 3–7, 2010, doi:10.1063/1.3498489.  Read in full in the author's
LaTeX source and its PDF (5 pages, unnumbered; the page numbers below are those of the PDF, page 1
being p. 3 of the proceedings), checked against the rendered pages.

The paper's Euclidean statements, each stated as the paper states it and proved by one
declaration of the library: the basics (p. 1: `e_αe_β + e_βe_α = −2δ_{αβ}`, the basis `e_A` of
`ℝ_m` and `ℂ_m`, the Dirac operator and monogenicity); Fischer's theorem (p. 2), the
decompositions (1) and (2) with the irreducibility of their terms, the splitting
`H_k = M_k + X M_{k−1}` for real, complex and spinor values and `∂² = −Δ` (p. 2); Proposition 1,
the classical Cauchy–Kowalevski theorem, and Proposition 2, the holomorphic and harmonic CK
extensions in the plane (p. 3); Theorem 1, the monogenic CK extension (p. 4).  The library's `n`
is the paper's `m` in the Fischer part, and `m = n + 1` in Theorem 1.

The setting: complex-valued polynomials `P(ℝ^m; ℂ)` are `MvPolynomial (Fin m) ℂ`, `H_k` is
`harmonicSubmodule ℂ m k`, `r^{2p} H_k` is `harmonicLayer ℂ m (k, p)`, `q(D)` is
`polyDiffOperator q`; the Clifford-valued polynomials are `CliffordPolynomial m` (real,
`ℝ_{0,m}`-valued) and `ComplexCliffordPolynomial m = ℂ ⊗ CliffordPolynomial m` (`ℂ_m`-valued),
with `X`, `∂`, `Δ` the operators `polynomialPosition`, `polynomialDirac`, `polynomialLaplacian`
and their complexifications; the spinor space is `S = ℂ_m I`, `I` a primitive idempotent, and
the spinor-valued polynomials are the `ℂ_m`-valued `f` with `f I = f`
(`spinorPolynomialSubmodule I`); `Pin(m)` acts by `L(s) f(x) = s f(s̄ x s)` (`pinActionLinear`).

Where the formal statement departs from the paper:

* Fischer's theorem is stated for `q` with real coefficients acting on complex polynomials, the
  condition `q(D)Q_k = 0` as printed; the library's general form over `ℝ` or `ℂ` has `q*(D)` with
  the conjugate coefficients (`exists_hermitian_fischer_decomposition`), and for complex `q` the
  printed condition `q(D)Q = 0` does not give uniqueness (`not_fischer_decomposition_unique_of_complex`,
  `q = x₁ + ix₂`); the paper does not say whether `q` is complex, so this is a reading, not an
  erratum;
* (1) and (2) are internal direct sums of complex subspaces, (2) degree by degree,
  `P_d(ℝ^m; S) = ⨁_{s ≤ d} X^s M_{d−s}(ℝ^m; S)`, for `m ≥ 1`; `O(m)` acts on (1) by
  `p ↦ p(Ax)`, `A ∈ O(m)`; the terms of (1) are nonzero for `m ≥ 2`; irreducibility is "every
  invariant complex subspace of the term is `0` or the term";
* in (2) primitivity of `I` is `I ℂ_m I = ℂ I`; such an `I` exists in every dimension; for `m = 1`
  the terms `X^p M_k(ℝ¹; S)` with `k ≥ 1` are zero (`M_k(ℝ¹; S) = 0`), irreducible only in the
  trivial sense, which the paper does not say; the term `X^p M_k(ℝ^m; S)` is nonzero exactly when
  `m ≥ 2` or `k = 0`;
* the splitting `H_k = M_k + X M_{k−1}` is stated in degree `k + 1`, the sum direct, for `m ≥ 1`;
  "real valued" is read as `ℝ_{0,m}`-valued;
* Proposition 1 is stated for a system of `N` equations and for the scalar equation, `F` analytic
  at the jet of the data, `(0, 0, (∂_x^α f_i(0))_{(i, α)})`, read for "analytic in a
  neighbourhood of the origin" (`F` is a function of the jet, not of `h`); the jet indices are
  `i < k`, `i + |α| ≤ k` (`ckJetIndex`); the printed `|α| + i ≤ k` admits `i = k` and is refuted
  (Errata); the solution is analytic on an open preconnected neighbourhood of the origin and
  unique there among the analytic solutions, and its germ is unique among all solutions analytic
  at `0`; the proof is a contraction in a weighted `ℓ¹` algebra of power series, not the
  majorant method;
* Proposition 2 is stated on an open `Ω ⊆ ℂ` containing `(−a, a)`, on which the series converges
  and is holomorphic (harmonic), equal to `f₀` (with `∂G/∂y = f₁`) on `(−a, a)`, and on the
  rhombus `|Re z| + |Im z| < a` when `f₀` is the restriction of a function holomorphic on
  `|z| < a`; the printed "in `|z| < a`" is refuted (Errata); `f₀`, `f₁` are complex-valued;
* Theorem 1 is stated for `ℝ_{0,m}`-valued functions (the `ℂ_m`-valued case is componentwise,
  `ℂ_m = ℂ ⊗ ℝ_{0,m}`, the operators being real), for `m ≥ 2`, real-analytic in the coordinates
  of `ℝ_{0,m}`; the "open neighbourhood" `Ω` is a normal neighbourhood for the last coordinate
  (`IsLastNormalNhd`: every line `X + ℝe_m` meets `Ω` in an interval through a point of `Ω̃`),
  which the uniqueness needs; the series is stated in coordinates, near `0`.

Not stated (`decisions.md` D1, Hermitean Clifford analysis): the complex structure `J`, the Witt
basis `𝔣_j`, `𝔣_j^†` and its relations, the Hermitean variables `z`, `z^†` and Dirac operators
`∂_z`, `∂_{z^†}`, `Δ_{2n} = 4(∂_z∂_{z^†} + ∂_{z^†}∂_z)`, `z z^† + z^† z = |z|²`, the spinor space
`S_n = ℂ_{2n}I` and its homogeneous parts `S_n^{(r)}` (p. 1); Hermitean monogenicity and the
`U(n)` invariance (p. 2); the bidegree decomposition of `P_k(ℝ^{2n}; S)` and the `U(n)`
decomposition of `M_k` (pp. 2–3); the decompositions (i) and (ii) of `Ker^r_{a,b}` (p. 3); and
Theorem 2, the Hermitean monogenic CK extension (p. 4).  Also not stated: the introduction, and the
two illustrations after Proposition 1 (the Cauchy–Riemann and Laplace equations as instances of
it, p. 3), which are Proposition 2's subject.

The section *Errata* states the paper's printed forms that the library refutes, each proved by
one declaration (`decisions.md` D25); the README's errors found in the sources lists them with the
corrected forms.

This file is [Bra10]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace MvPolynomial TensorProduct
open ClassicalAnalysis
open scoped Nat

namespace CliffordAnalysis.Bra10

/-! ### Basics of Clifford analysis (p. 1) -/

/-- **[Bra10, p. 1]**: `e_αe_β + e_βe_α = −2δ_{αβ}` in `ℝ_m`. -/
theorem basics_relations {m : ℕ} (α β : Fin m) :
    euclideanCliffordGenerator α * euclideanCliffordGenerator β +
        euclideanCliffordGenerator β * euclideanCliffordGenerator α =
      if α = β then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator α β

/-- **[Bra10, p. 1]**: `ℝ_m` is generated additively by the `e_A = e_{j₁} ⋯ e_{j_h}`,
`A = {j₁ < ⋯ < j_h}`, `e_∅ = 1`: the basis of `ℝ_m` indexed by `A` is `e_A`. -/
theorem basics_basis (m : ℕ) (A : Finset (Fin m)) :
    euclideanCliffordBasis m A = euclideanCliffordMonomial m A :=
  euclideanCliffordBasis_eq_monomial m A

/-- **[Bra10, p. 1]**: the `e_A` are also a basis of `ℂ_m = ℂ ⊗ ℝ_m` over `ℂ`. -/
theorem basics_basis_complex (m : ℕ) (A : Finset (Fin m)) :
    Algebra.TensorProduct.basis ℂ (euclideanCliffordBasis m) A =
      (1 : ℂ) ⊗ₜ[ℝ] euclideanCliffordBasis m A :=
  Algebra.TensorProduct.basis_apply _ A

/-- **[Bra10, p. 1]**: the Dirac operator `∂_X = ∑_α e_α ∂_{X_α}`. -/
theorem basics_dirac {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (X : EuclideanPoint m) :
    smoothDirac f X = ∑ α : Fin m, euclideanCliffordGenerator α • smoothPartial α f X :=
  rfl

/-- **[Bra10, p. 1]**: a monogenic function in an open `Ω` is a (smooth) null solution of the
Dirac operator. -/
theorem basics_monogenic {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) :
    SmoothMonogenicOnNhd f Ω ↔ CliffordSmoothOn f Ω ∧ EqOn (smoothDirac f) 0 Ω :=
  smoothMonogenicOnNhd_iff_of_isOpen hΩ

/-! ### The Fischer decomposition (p. 2) -/

/-- **[Bra10, p. 2], Fischer's theorem [Fis18], existence**: for `q` homogeneous of degree `d`
with real coefficients, every complex homogeneous `P` of degree `k + d` is `Q + qR` with `Q`
homogeneous of degree `k + d`, `q(D)Q = 0`, and `R` homogeneous of degree `k`. -/
theorem fischer_theorem {m d k : ℕ} {q : MvPolynomial (Fin m) ℝ} {P : MvPolynomial (Fin m) ℂ}
    (hq : q.IsHomogeneous d) (hP : P.IsHomogeneous (k + d)) :
    ∃ Q R : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (k + d) ∧ R.IsHomogeneous k ∧
      polyDiffOperator (map (algebraMap ℝ ℂ) q) Q = 0 ∧ P = Q + map (algebraMap ℝ ℂ) q * R :=
  exists_fischer_decomposition_of_real hq hP

/-- **[Bra10, p. 2], Fischer's theorem, uniqueness**: for `q ≠ 0` with real coefficients,
`Q + qR = Q' + qR'` with `q(D)Q = q(D)Q' = 0` forces `Q = Q'` and `R = R'`. -/
theorem fischer_theorem_unique {m : ℕ} {q : MvPolynomial (Fin m) ℝ}
    {Q Q' R R' : MvPolynomial (Fin m) ℂ} (hq : q ≠ 0)
    (hQ : polyDiffOperator (map (algebraMap ℝ ℂ) q) Q = 0)
    (hQ' : polyDiffOperator (map (algebraMap ℝ ℂ) q) Q' = 0)
    (h : Q + map (algebraMap ℝ ℂ) q * R = Q' + map (algebraMap ℝ ℂ) q * R') :
    Q = Q' ∧ R = R' :=
  fischer_decomposition_unique_of_real hq hQ hQ' h

/-- **[Bra10, (1)], p. 2**: `P(ℝ^m; ℂ) = ⨁_k ⨁_p r^{2p} H_k(ℝ^m; ℂ)`, an internal direct sum. -/
theorem equation_1 (m : ℕ) : DirectSum.IsInternal (harmonicLayer ℂ m) :=
  isInternal_harmonicLayer

/-- **[Bra10, (1)], p. 2**: each term `r^{2p} H_k(ℝ^m; ℂ)` of (1) is an irreducible
`O(m)`-module: an invariant complex subspace is `0` or the term. -/
theorem equation_1_irreducible {m : ℕ} (i : ℕ × ℕ) (V : Submodule ℂ (MvPolynomial (Fin m) ℂ))
    (hV : V ≤ harmonicLayer ℂ m i)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) p, p ∈ V →
      complexLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = harmonicLayer ℂ m i :=
  eq_bot_or_eq_harmonicLayer_of_orthogonal_invariant i V hV hA

/-- **[Bra10, (1)], p. 2**: for `m ≥ 2` every term `r^{2p} H_k(ℝ^m; ℂ)` of (1) is nonzero. -/
theorem equation_1_ne_bot {m : ℕ} (hm : 2 ≤ m) (i : ℕ × ℕ) : harmonicLayer ℂ m i ≠ ⊥ :=
  harmonicLayer_ne_bot hm i

/-- **[Bra10, (2)], p. 2**, degree by degree: for `m ≥ 1` and an idempotent `I`,
`P_d(ℝ^m; S) = ⨁_{s ≤ d} X^s M_{d−s}(ℝ^m; S)`, `S = ℂ_m I`, the pieces independent and spanning. -/
theorem equation_2 {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} (hI : I * I = I)
    (d : ℕ) :
    iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d :=
  spinorFischer_internal_directSum hm hI d

/-- **[Bra10, (2)], p. 2**: for `m ≥ 1` and `I` a primitive idempotent, each term
`X^p M_k(ℝ^m; S)` of (2) is an irreducible `Pin(m)`-module: a complex subspace invariant under
every `L(s)`, `s ∈ Pin(m)`, is `0` or the term. -/
theorem equation_2_irreducible {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m, ∃ z : ℂ, I * c * I = z • I) {k p : ℕ}
    {V : Submodule ℂ (ComplexCliffordPolynomial m)}
    (hV : V ≤ (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower m p))
    (hL : ∀ s : pinGroup (euclideanQuadraticForm m), ∀ f ∈ V,
      (pinActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower m p) :=
  spinorPositionMonogenic_eq_bot_or_eq_of_pin_invariant hm hI hprim hV hL

/-- **[Bra10, (2)], p. 2**, in full: for `m ≥ 1` and `I` a nonzero primitive idempotent, the
degree-`d` spinor-valued polynomials are the internal direct sum of the `X^s M_{d−s}(ℝ^m; S)`,
each an irreducible `Pin(m)`-module, nonzero exactly when `m ≥ 2` or `s = d`. -/
theorem equation_2_full {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (hI0 : I ≠ 0)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m, ∃ z : ℂ, I * c * I = z • I) (d : ℕ) :
    (iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d) ∧
    ∀ s : Fin (d + 1), (spinorPositionMonogenicPiece I d s ≠ ⊥ ↔ 2 ≤ m ∨ (s : ℕ) = d) ∧
      ∀ V : Submodule ℂ (ComplexCliffordPolynomial m), V ≤ spinorPositionMonogenicPiece I d s →
        (∀ g : pinGroup (euclideanQuadraticForm m), ∀ f ∈ V,
          (pinActionLinear g).baseChange ℂ f ∈ V) →
        V = ⊥ ∨ V = spinorPositionMonogenicPiece I d s :=
  spinorFischer_irreducible_pieces hm hI hI0 hprim d

/-- **[Bra10, (2)], p. 2**: `ℂ_m` has a primitive idempotent `I`, `I² = I ≠ 0`, `I ℂ_m I = ℂ I`,
for every `m`, so the spinor space `S = ℂ_m I` exists. -/
theorem equation_2_spinor_space (m : ℕ) :
    ∃ I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m, I * I = I ∧ I ≠ 0 ∧
      ∀ c, ∃ z : ℂ, I * c * I = z • I :=
  exists_primitive_idempotent m

/-- **[Bra10, (2)], p. 2**: for `m ≥ 1` and a nonzero idempotent `I`, `M_k(ℝ^m; S) ≠ 0` iff
`m ≥ 2` or `k = 0`; for `m = 1` the terms of (2) with `k ≥ 1` are zero. -/
theorem equation_2_ne_bot_iff {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (hI0 : I ≠ 0) (k : ℕ) :
    spinorMonogenicSubmodule I k ≠ ⊥ ↔ 2 ≤ m ∨ k = 0 :=
  spinorMonogenicSubmodule_ne_bot_iff hm hI hI0 k

/-- **[Bra10, p. 2]**: `H_k = M_k + X M_{k−1}` for real (`ℝ_{0,m}`-valued) harmonic
polynomials, in degree `k + 1`, the sum direct, `m ≥ 1`. -/
theorem splitting_real {m k : ℕ} (hm : 0 < m) :
    homogeneousHarmonicSubmodule m (k + 1) =
        homogeneousMonogenicSubmodule m (k + 1) ⊔ homogeneousMonogenicPositionSubmodule m k ∧
      Disjoint (homogeneousMonogenicSubmodule m (k + 1))
        (homogeneousMonogenicPositionSubmodule m k) :=
  homogeneousHarmonic_fischer_directSum hm

/-- **[Bra10, p. 2]**: `H_k = M_k + X M_{k−1}` for complex (`ℂ_m`-valued) harmonic polynomials,
in degree `k + 1`, the sum direct, `m ≥ 1`. -/
theorem splitting_complex {m : ℕ} (hm : 0 < m) (k : ℕ) :
    complexHarmonicSubmodule m (k + 1) =
        complexMonogenicSubmodule m (k + 1) ⊔ complexMonogenicPositionSubmodule m k ∧
      Disjoint (complexMonogenicSubmodule m (k + 1)) (complexMonogenicPositionSubmodule m k) :=
  complexHarmonic_fischer_directSum hm k

/-- **[Bra10, p. 2]**: `H_k = M_k + X M_{k−1}` for spinor-valued harmonic polynomials, in degree
`k + 1`, the sum direct, `m ≥ 1`, `I` an idempotent. -/
theorem splitting_spinor {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (k : ℕ) :
    spinorHarmonicSubmodule I (k + 1) =
        spinorMonogenicSubmodule I (k + 1) ⊔ spinorMonogenicPositionSubmodule I k ∧
      Disjoint (spinorMonogenicSubmodule I (k + 1)) (spinorMonogenicPositionSubmodule I k) :=
  spinorHarmonic_fischer_directSum hm hI k

/-- **[Bra10, p. 2]**: the Dirac operator is a square root of the Laplacian, `∂_X² = −Δ`, on
real (`ℝ_{0,m}`-valued) polynomials. -/
theorem dirac_sq {m : ℕ} (f : CliffordPolynomial m) :
    polynomialDirac (polynomialDirac f) = -polynomialLaplacian f :=
  polynomialDirac_sq f

/-- **[Bra10, p. 2]**: `∂_X² = −Δ` on complex (`ℂ_m`-valued) polynomials. -/
theorem dirac_sq_complex {m : ℕ} (f : ComplexCliffordPolynomial m) :
    complexPolynomialDirac m (complexPolynomialDirac m f) = -complexPolynomialLaplacian m f :=
  complexPolynomialDirac_sq f

/-- **[Bra10, p. 2]**: `∂_X² = −Δ` on spinor-valued polynomials, `∂_X f` again spinor-valued. -/
theorem dirac_sq_spinor {m : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    {f : ComplexCliffordPolynomial m} (hf : f ∈ spinorPolynomialSubmodule I) :
    complexPolynomialDirac m f ∈ spinorPolynomialSubmodule I ∧
      complexPolynomialDirac m (complexPolynomialDirac m f) = -complexPolynomialLaplacian m f :=
  spinorPolynomialDirac_sq hf

/-! ### The Cauchy–Kovalevskaya extension (pp. 3–4) -/

/-- **[Bra10, Proposition 1], p. 3**: for `k ≥ 1`, `f₀, …, f_{k−1}` analytic at the origin of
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

/-- **[Bra10, Proposition 1], p. 3**, for systems: the same for `h` with values in `ℝᴺ`. -/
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

/-- **[Bra10, Proposition 1], p. 3**, the uniqueness of the analytic solution: two solutions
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

/-- **[Bra10, Proposition 2], p. 3**, holomorphic part: for `f₀` real-analytic in `|x| < a`,
`F(z) = exp(iy d/dx)[f₀(x)] = ∑_k (1/k!) i^k y^k f₀^{(k)}(x)` converges on an open `Ω ⊆ ℂ`
containing `(−a, a)`, is holomorphic there, and `F|_ℝ = f₀`. -/
theorem proposition_2 {a : ℝ} {f₀ : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f₀ (Ioo (-a) a)) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ Ω) ∧
      (∀ z ∈ Ω, HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re)
        (holomorphicCKSeries f₀ z)) ∧
      DifferentiableOn ℂ (holomorphicCKSeries f₀) Ω ∧
      ∀ x ∈ Ioo (-a) a, holomorphicCKSeries f₀ x = f₀ x :=
  exists_isOpen_holomorphicCKSeries hf

/-- **[Bra10, Proposition 2], p. 3**, on the disc: if `f₀` is the restriction to `(−a, a)` of a
function `g` holomorphic in `|z| < a`, the series converges to `g` on the rhombus
`|Re z| + |Im z| < a`. -/
theorem proposition_2_rhombus {a : ℝ} {f₀ : ℝ → ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 a)) (hgf : ∀ x ∈ Ioo (-a) a, g x = f₀ x) {z : ℂ}
    (hz : |z.re| + |z.im| < a) :
    HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re) (g z) ∧
      holomorphicCKSeries f₀ z = g z :=
  hasSum_holomorphicCKSeries_of_ball hg hgf hz

/-- **[Bra10, Proposition 2], p. 3**, harmonic part: for `f₀`, `f₁` real-analytic in `|x| < a`,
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

/-- **[Bra10, Theorem 1], p. 4**, `m = n + 1 ≥ 2`: an `ℝ_{0,m}`-valued `f̃`, real-analytic in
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

/-- **[Bra10, Theorem 1], p. 4**, the uniqueness: two monogenic functions in a normal
neighbourhood `Ω` of `Ω̃` with the same restriction to `Ω̃` agree in `Ω`. -/
theorem theorem_1_unique {n : ℕ} (hn : n ≠ 0) {Ω₀ : Set (EuclideanPoint n)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsLastNormalNhd Ω₀ Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) (hg : SmoothMonogenicOnNhd g Ω)
    (h : ∀ x ∈ Ω₀, f (Fin.snoc x 0) = g (Fin.snoc x 0)) : EqOn f g Ω :=
  hΩ.eqOn_of_smoothMonogenicOnNhd hn hf hg h

/-- **[Bra10, Theorem 1], p. 4**, the series: if `Ω̃` contains the origin and `f` is monogenic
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

/-- **[Bra10, Theorem 1], p. 4**, both halves: for `0 ∈ Ω̃`, the monogenic extension to a normal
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

/-- **[Bra10, Proposition 1], p. 3**, as printed, with the index set `|α| + i ≤ k`, which admits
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

/-- **[Bra10, Proposition 2], p. 3**, holomorphic part as printed: "`F` is holomorphic in
`|z| < a` and `F|_ℝ = f₀`". It fails for `a = 2`, `f₀(x) = 1/(1 + x²)`: a holomorphic `F` on
`|z| < 2` equal to `f₀` on `(−2, 2)` would satisfy `(1 + z²)F(z) = 1`, false at `z = i`. The
corrected forms are `proposition_2` and `proposition_2_rhombus`. -/
theorem proposition_2_printed :
    ¬ ∀ a > 0, ∀ f₀ : ℝ → ℂ, AnalyticOnNhd ℝ f₀ (Ioo (-a) a) →
      DifferentiableOn ℂ (holomorphicCKSeries f₀) (ball 0 a) ∧
        ∀ x ∈ Ioo (-a) a, holomorphicCKSeries f₀ x = f₀ x :=
  not_holomorphicCKSeries_printed

/-- **[Bra10, Proposition 2], p. 3**, harmonic part as printed: "`G` is harmonic in `|z| < a`,
`G|_ℝ = f₀`, `∂G/∂y|_ℝ = f₁`". It fails for `a = 2`, `f₀(x) = 1/(1 + x²)`, `f₁ = 0`. The
corrected form is `proposition_2_harmonic`. -/
theorem proposition_2_harmonic_printed :
    ¬ ∀ a > 0, ∀ f₀ f₁ : ℝ → ℂ, AnalyticOnNhd ℝ f₀ (Ioo (-a) a) →
      AnalyticOnNhd ℝ f₁ (Ioo (-a) a) →
      HarmonicOnNhd (harmonicCKSeries f₀ f₁) (ball 0 a) ∧
        ∀ x ∈ Ioo (-a) a, harmonicCKSeries f₀ f₁ x = f₀ x ∧
          fderiv ℝ (harmonicCKSeries f₀ f₁) x I = f₁ x :=
  not_harmonicCKSeries_printed

end CliffordAnalysis.Bra10

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Discrete.Cauchy
public import CliffordAnalysis.Discrete.FundamentalSolution
public import ClassicalAnalysis.Grid.UmbrellaVectors
public import CliffordAnalysis.Harmonic.MonogenicModule
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# [BDeSSV09]: Discrete Clifford analysis: a germ of function theory

F. Brackx, H. De Schepper, F. Sommen and L. Van de Voorde, "Discrete Clifford analysis: a germ
of function theory," in I. Sabadini, M. Shapiro and F. Sommen (eds.), *Hypercomplex Analysis*
(selected papers of the 6th ISAAC congress, Ankara, 2007), Trends in Mathematics, Birkhäuser,
Basel, 2009, pp. 37–53, doi:10.1007/978-3-7643-9893-4_3, Zbl 1173.30034. Read in the authors'
preprint (18 pp., PDF pages 1–18, numbered 1–17 on the page), whose page numbers (equal to the
PDF page numbers) are cited; the published pages 37–53 are these plus 36. §1, pp. 1–2: elements
of continuous Clifford analysis. §2, pp. 3–5: the differences `Δⱼ^±`, the star Laplacian, the
forward and backward basis vectors (Assumptions 2.1–2.3, p. 3), Definition 2.4 (p. 4), (2.1),
the cross Laplacian, `g = 0` and the Witt basis (p. 4), the curvature vectors (pp. 4–5). §3,
pp. 5–7: `ψ_B`, `∂̌`, the oriented boundary, interior and exterior (p. 5), Figure 1 and
Definition 3.1 (p. 6), Example 3.2 with Figure 2 (p. 7). §4, pp. 8–15: Lemma 4.1 (p. 8), the
integral, Lemmas 4.2–4.3 (p. 9), Theorem 4.4, Corollary 4.5, Figure 3 (p. 10), (4.1)–(4.3),
Theorem 4.6 (p. 11), Theorem 4.7, (4.4), Lemma 4.8 (p. 12), (4.6) (p. 13), `G(ξ)²`, (4.7), the
case `m = 2` and the second Figure 3 (p. 14), `m = 3` and Proposition 4.9 (p. 15). §5, p. 16:
conclusions.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library. The setting: the grid `ℤᵐ` is `Fin m → ℤ`, `eⱼ` the unit vector
(`gridUnit j`); `Δⱼ^±` (`gridFwd j`, `gridBwd j`), `Δ*` (`gridStarLaplacian`), `Δ̃ⱼₖ`
(`gridCrossLaplacian j k`); the forward and backward vectors `eⱼ^±` are families `ep em : Fin m → A`
in a ring `A`, an algebra over a commutative ring `R` containing the metric scalar `g`, satisfying
the relations of p. 4 (`IsForwardBackwardBasis g ep em`), realized in the Clifford algebra of
`fbForm g` on `Rᵐ × Rᵐ` (`fbPlus g j`, `fbMinus g j`), the traditional vectors are `eⱼ⁺ + eⱼ⁻`,
the curvature vectors `Bⱼ = eⱼ⁺ − eⱼ⁻`; `∂⁺`, `∂⁻`, `∂` (`discreteDiracFwd`, `discreteDiracBwd`,
`discreteDirac`, acting from the left), `f∂` (`discreteDiracRight`), `∂̌` from the left and the
right (`discreteDiracCheck`, `discreteDiracCheckRight`); `ψ_B` is `B.indicator 1`, `ψ_B∂̌`
(`orientedBoundary`), interior and exterior (`gridInterior`, `gridExterior`), the `ℤᵐ`
neighbourhood (`gridStar`); discrete monogenic (`IsDiscreteMonogenicOn`); `∫ f = ∑_{x ∈ ℤᵐ} f(x)`
is `∑ᶠ x, f x`; `δ` is `Pi.single 0 1`; `GT(x, y)` (`gridTension`); `𝓕` (`gridFourier`),
`G(ξ)` (`frequencySymbol`), `Ê(ξ)` (`symbolInverse`), the denominator of (4.7)
(`gridSymbolDenom g`), the fundamental solution (`discreteFundamentalSolution`). §1 is stated by the
library's `Cl_{0,m}` (`EuclideanCliffordAlgebra m`, `smoothDirac`, `smoothLaplacian`).

Where the formal statement departs from the paper:

* the Clifford algebra of `eⱼ^±` is any ring satisfying the relations; the paper's `ℂ_{2m}` model
  is `fbForm` (over `ℝ` or `ℂ`), its Witt model `wittPlus`, `wittMinus` in `ℂ ⊗ Cl_{0,2m}`;
  Assumptions 2.2–2.3 (isotropy of the directions, reflection invariance) enter as the symmetric
  form of the relations; the paper's `μ = ½` (p. 4) is not defined in the text and not stated;
* "bounded" is "finite" (`isBounded_iff_finite`); functions "defined on `B ∪ supp(ψ_B∂̌)`" are
  given on all of `ℤᵐ`, only their values there entering; a scalar-valued `f` in Lemma 4.1 (ii)
  is `algebraMap R A ∘ f₀`;
* the support of `ψ_B∂̌` is described for linearly independent `eⱼ^±` over `ℤ`, true in the
  model (`linearIndependent_fb`); "`supp(ψ_B∂̌)` always contains points not in `B`" needs `B`
  nonempty and `m ≥ 1`;
* Example 3.2: `∂ₓ[p]` is computed as `∑ⱼ eⱼ ∂ⱼp` with the constant partial derivatives of the
  affine `p`, and the `[4]` claim on degrees `k ≥ 2` is not stated, only the first degree case
  (`discreteDirac_affine`); the labels of Figures 1–3 are not transcribed (Figure 2 is `p*`,
  Figure 3 is `ψ_B∂̌`, whose sum vanishes by Corollary 4.5);
* the fundamental solution `E` of (4.1) is constructed: `E(x) = (2π)^{−m} ∫_{[−π,π]ᵐ} Ê(ξ)
  e^{i⟨ξ,x⟩} dξ` coefficientwise, for `m ≥ 2` and `4(m − 1)g < 1`; the derivation "`ÊG = 1` from
  `E∂̌ = δ`" applies Lemma 4.8 to an `E` without compact support: no finitely supported `E` has
  `E∂̌ = δ` (`G(0) = 0`), and for `m = 1` the coefficients of `Ê` are not integrable;
* the continuity of `𝓕[f]` is stated for normed targets;
* the second "Figure 3" (p. 14) is numbered as the first; its curves for `g > 1/4` are stated
  as the existence of zeros `ξ ≠ 0` of the denominator; the remark "restrict `g` to
  `[0, 1/(4(m − 1))[`" (p. 5) is a recommendation, not stated; the proof of Proposition 4.9 calls
  the `sin²(ξₖ/2)` "smaller than 1" (they are at most `1`, which suffices);
* the proofs' misprints `exp(−i⟨ξ, y ± eⱼ⟩)` (p. 13, Lemma 4.8 (i), for `y ∓ eⱼ`) and
  `exp(∓ξⱼ)` without `i` (p. 13, Lemma 4.8 (iii)) are slips in proofs, not refuted;
* the printed order `(ψ_B∂̌)E(x − y)` of Theorems 4.6–4.7 contradicts their own derivation
  (p. 11), which has `E(x − y)(ψ_B∂̌)`: the theorems are stated in the derived order.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDeSSV09]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open Function Set MeasureTheory
open scoped Real

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSSV09

/-! ## §1: Elements of continuous Clifford analysis ([BDeSSV09, §1], pp. 1–2) -/

/-- **[BDeSSV09, §1], p. 1**: the products `e_A` form a basis of `ℝ_{0,m}`. -/
theorem section_1_basis (m : ℕ) (A : Finset (Fin m)) :
    euclideanCliffordBasis m A = euclideanCliffordMonomial m A :=
  euclideanCliffordBasis_eq_monomial m A

/-- **[BDeSSV09, §1], p. 2**: `x • y = −∑ⱼ xⱼyⱼ = ½(xy + yx)`. -/
theorem section_1_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y +
      CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDeSSV09, §1], p. 2**: `x ∧ y = ∑_{i<j} eᵢⱼ(xᵢyⱼ − xⱼyᵢ) = ½(xy − yx)`. -/
theorem section_1_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDeSSV09, §1], p. 2**: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_1_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSSV09, §1], p. 2**: for a vector, `x̄ = −x`. -/
theorem section_1_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDeSSV09, §1], p. 2**: the Dirac operator factorizes the Laplacian, `Δ = −∂ₓ²`. -/
theorem section_1_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSSV09, §1], p. 2**: monogenicity refines harmonicity. -/
theorem section_1_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDeSSV09, §1], p. 2**: `∂ₓ` is invariant under `Spin(m)`. -/
theorem section_1_spin {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothSpinAction s f) = smoothSpinAction s (smoothDirac f) :=
  smoothDirac_smoothSpinAction s hf

/-! ## §2: Definition of a discrete Dirac operator ([BDeSSV09, §2], pp. 3–5) -/

/-- **[BDeSSV09, §2], p. 3**: `Δⱼ⁺[f](x) = f(x + eⱼ) − f(x)`. -/
theorem section_2_forward {m : ℕ} {M : Type*} [AddCommGroup M] (j : Fin m)
    (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : gridFwd j f x = f (x + gridUnit j) - f x :=
  gridFwd_apply j f x

/-- **[BDeSSV09, §2], p. 3**: `Δⱼ⁻[f](x) = f(x) − f(x − eⱼ)`. -/
theorem section_2_backward {m : ℕ} {M : Type*} [AddCommGroup M] (j : Fin m)
    (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : gridBwd j f x = f x - f (x - gridUnit j) :=
  gridBwd_apply j f x

/-- **[BDeSSV09, §2], p. 3**:
`Δ*[f] = ∑ⱼ (Δⱼ⁺[f] − Δⱼ⁻[f]) = ∑ⱼ (f(x + eⱼ) + f(x − eⱼ)) − 2mf(x)`. -/
theorem section_2_star {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : gridStarLaplacian f x = ∑ j, (gridFwd j f x - gridBwd j f x) :=
  gridStarLaplacian_eq_sum_sub f x

/-- **[BDeSSV09, §2], p. 3**: `Δ* = ∑ⱼ Δⱼ⁺Δⱼ⁻`. -/
theorem section_2_star_fwd_bwd {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : gridStarLaplacian f x = ∑ j, gridFwd j (gridBwd j f) x :=
  gridStarLaplacian_eq_sum_fwd_bwd f x

/-- **[BDeSSV09, §2], p. 3**: `Δ* = ∑ⱼ Δⱼ⁻Δⱼ⁺`. -/
theorem section_2_star_bwd_fwd {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : gridStarLaplacian f x = ∑ j, gridBwd j (gridFwd j f) x :=
  gridStarLaplacian_eq_sum_bwd_fwd f x

/-- **[BDeSSV09, §2, Assumptions 2.1–2.3], p. 3**: with `(eⱼ^±)² = −λ`, the relations of `g` and
`eⱼ⁺ + eⱼ⁻ = eⱼ` generating `ℝ_{0,m}`, `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = 2λ − 1` and
`eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g`. -/
theorem section_2_relations {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Invertible (2 : R)] {g l : R} {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hrefl : ∀ j k, j ≠ k → ep j * em k + em k * ep j = ep k * em j + em j * ep k)
    (he : ∀ j, (ep j + em j) * (ep j + em j) = -1)
    (hee : ∀ j k, j ≠ k → (ep j + em j) * (ep k + em k) + (ep k + em k) * (ep j + em j) = 0) :
    (∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * l - 1)) ∧
      ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g) :=
  anticomm_of_isotropy hp hm hpp hmm hrefl he hee

/-- **[BDeSSV09, Definition 2.4], p. 4**: `∂ = ∂⁺ + ∂⁻ = ∑ⱼ eⱼ⁺Δⱼ⁺ + eⱼ⁻Δⱼ⁻`. -/
theorem definition_2_4 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) :
    discreteDirac ep em f x = ∑ j, (ep j * gridFwd j f x + em j * gridBwd j f x) :=
  discreteDirac_apply ep em f x

/-- **[BDeSSV09, §2], p. 4**: with `(eⱼ^±)² = −λ`,
`∂² = ∑ⱼ (−λ((Δⱼ⁺)² + (Δⱼ⁻)²) + (2λ − 1)Δⱼ⁺Δⱼ⁻) − 2g ∑_{j<k} (Δⱼ⁺ − Δⱼ⁻)(Δₖ⁺ − Δₖ⁻)`. -/
theorem section_2_square {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g l : R}
    {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpm : ∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * l - 1))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hpmne : ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g))
    (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      ∑ j, ((-l) • (gridFwd j (gridFwd j f) x + gridBwd j (gridBwd j f) x) +
        (2 * l - 1) • gridFwd j (gridBwd j f) x) +
      ∑ j, ∑ k ∈ Finset.Ioi j, (-2 * g) •
        ((gridFwd j (gridFwd k f) x - gridFwd j (gridBwd k f) x) -
          (gridBwd j (gridFwd k f) x - gridBwd j (gridBwd k f) x)) :=
  discreteDirac_sq_general hp hm hpm hpp hmm hpmne f x

/-- **[BDeSSV09, §2], p. 4**: the support of `∂²` stays in the unit cube only if `λ = 0`:
`∂²[δ](−2eⱼ) = −λ`. -/
theorem section_2_isotropy {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g l : R}
    {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpm : ∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * l - 1))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hpmne : ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g)) (j : Fin m) :
    discreteDirac ep em (discreteDirac ep em (Pi.single 0 1)) (-(2 • gridUnit j)) =
      algebraMap R A (-l) :=
  discreteDirac_sq_delta hp hm hpm hpp hmm hpmne j

/-- **[BDeSSV09, §2], p. 4**: the relations `(eⱼ^±)² = 0`, `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = −1`,
`eⱼ^±eₖ^± + eₖ^±eⱼ^± = −2g`, `eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g` are realized. -/
theorem section_2_model {m : ℕ} {R : Type*} [CommRing R] (g : R) :
    IsForwardBackwardBasis g (fbPlus (m := m) g) (fbMinus g) :=
  isForwardBackwardBasis_fb g

/-- **[BDeSSV09, §2], p. 4**: the metric is non-degenerate iff `g ≠ −1/4` and
`g ≠ 1/(4(m − 1))`. -/
theorem section_2_nondegenerate {m : ℕ} (hm : 2 ≤ m) (g : ℝ) :
    (∀ v, (∀ w, QuadraticMap.polar (fbForm (m := m) g) v w = 0) → v = 0) ↔
      g ≠ -1 / 4 ∧ g ≠ 1 / (4 * ((m : ℝ) - 1)) :=
  fbForm_nondegenerate_iff' hm g

/-- **[BDeSSV09, (2.1)], p. 4**: `∂² = (4(m − 1)g − 1)Δ* − 2g ∑_{j<k} Δ̃ⱼₖ`. -/
theorem equation_2_1 {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      (4 * ((m : R) - 1) * g - 1) • gridStarLaplacian f x -
        (2 * g) • ∑ j, ∑ k ∈ Finset.Ioi j, gridCrossLaplacian j k f x :=
  discreteDirac_sq h f x

/-- **[BDeSSV09, §2], p. 4**: for `g = 0`, `∂² = −Δ*`. -/
theorem section_2_star_factorization {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ep em : Fin m → A} (h : IsForwardBackwardBasis (0 : R) ep em) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) : discreteDirac ep em (discreteDirac ep em f) x = -gridStarLaplacian f x :=
  discreteDirac_sq_zero h f x

/-- **[BDeSSV09, §2], p. 4**: for `g = 0`, the Witt basis of `ℂ_{2m}` is a model. -/
theorem section_2_witt {m : ℕ} :
    IsForwardBackwardBasis (0 : ℂ) (wittPlus (m := m)) wittMinus :=
  isForwardBackwardBasis_witt

/-- **[BDeSSV09, §2], p. 5**: `Bⱼ² = 1`. -/
theorem section_2_curvature_sq {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (j : Fin m) :
    (ep j - em j) * (ep j - em j) = 1 :=
  h.curv_mul_self j

/-- **[BDeSSV09, §2], p. 5**: `{eⱼ, Bₖ} = 0` for all `j`, `k`. -/
theorem section_2_curvature_orthogonal {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (j k : Fin m) :
    (ep j + em j) * (ep k - em k) + (ep k - em k) * (ep j + em j) = 0 :=
  h.sum_curv_anticomm j k

/-- **[BDeSSV09, §2], p. 5**: `{Bₖ, Bⱼ} = −8g`, `j ≠ k`. -/
theorem section_2_curvature_anticomm {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) {j k : Fin m}
    (hjk : j ≠ k) :
    (ep j - em j) * (ep k - em k) + (ep k - em k) * (ep j - em j) = algebraMap R A (-8 * g) :=
  h.curv_anticomm hjk

/-- **[BDeSSV09, §2], pp. 4–5**: `eⱼ^± = ½(eⱼ ± Bⱼ)`, so that `eⱼ⁺ + eⱼ⁻ = eⱼ`. -/
theorem section_2_curvature_model {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A)
    (j : Fin m) :
    (2⁻¹ : ℂ) • ((ep j + em j) + (ep j - em j)) = ep j ∧
      (2⁻¹ : ℂ) • ((ep j + em j) - (ep j - em j)) = em j :=
  half_sum_add_curv ep em j

/-- **[BDeSSV09, §2], p. 5**: the curvature vectors as an umbrella of unit vectors with
`cos α = −4g` exist only for `−1/4 ≤ g ≤ 1/(4(m − 1))` (`4(m − 1)g ≤ 1`). -/
theorem section_2_umbrella {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hm : 2 ≤ m) {g : ℝ} (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g) :
    -1 / 4 ≤ g ∧ 4 * ((m : ℝ) - 1) * g ≤ 1 :=
  umbrella_bounds hm B h1 h2

/-! ## §3: Discrete monogenic functions ([BDeSSV09, §3], pp. 5–7) -/

/-- **[BDeSSV09, §3], p. 5**: a set of `ℤᵐ` is bounded iff finite. -/
theorem section_3_bounded {m : ℕ} {B : Set (Fin m → ℤ)} : Bornology.IsBounded B ↔ B.Finite :=
  isBounded_iff_finite

/-- **[BDeSSV09, §3], p. 5**: `ψ_B∂̌ = ∑ⱼ eⱼ⁺Δⱼ⁻[ψ_B] + ∑ⱼ eⱼ⁻Δⱼ⁺[ψ_B]`. -/
theorem section_3_oriented_boundary {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    (B : Set (Fin m → ℤ)) :
    orientedBoundary ep em B = discreteDiracCheck ep em (B.indicator 1) :=
  orientedBoundary_eq_check ep em B

/-- **[BDeSSV09, §3], p. 5**: `supp(ψ_B∂̌)` consists of the vertices whose `ℤᵐ` neighbourhood
contains points of `B` and of `co(B)`. -/
theorem section_3_support {m : ℕ} {A : Type*} [Ring A] {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) :
    x ∈ support (orientedBoundary ep em B) ↔
      (gridStar x ∩ B).Nonempty ∧ (gridStar x \ B).Nonempty :=
  mem_support_orientedBoundary_iff hli B x

/-- **[BDeSSV09, §3], p. 5**: `supp(ψ_B∂̌)` contains points not in `B`. -/
theorem section_3_outside {m : ℕ} {A : Type*} [Ring A] {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (hm : 0 < m) {B : Set (Fin m → ℤ)}
    (hB : Bornology.IsBounded B) (hne : B.Nonempty) :
    ∃ x ∉ B, x ∈ support (orientedBoundary ep em B) :=
  exists_mem_support_orientedBoundary_notMem hli hm hB hne

/-- **[BDeSSV09, §3], p. 5**: the interior of `B` consists of the points of `B` whose `ℤᵐ`
neighbourhood lies in `B`. -/
theorem section_3_interior {m : ℕ} {A : Type*} [Ring A] {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) :
    x ∈ gridInterior ep em B ↔ x ∈ B ∧ gridStar x ⊆ B :=
  mem_gridInterior_iff hli B x

/-- **[BDeSSV09, §3], p. 5**: the exterior of `B` is the interior of `co(B)`. -/
theorem section_3_exterior {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    (B : Set (Fin m → ℤ)) : gridExterior ep em B = gridInterior ep em Bᶜ :=
  gridExterior_eq_gridInterior_compl ep em B

/-- **[BDeSSV09, §3], p. 6**: `ℤᵐ` is partitioned into the interior, the exterior and
`supp(ψ_B∂̌)`. -/
theorem section_3_partition {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    (B : Set (Fin m → ℤ)) :
    gridInterior ep em B ∪ gridExterior ep em B ∪ support (orientedBoundary ep em B) = univ ∧
      Disjoint (gridInterior ep em B) (gridExterior ep em B) ∧
      Disjoint (gridInterior ep em B) (support (orientedBoundary ep em B)) ∧
      Disjoint (gridExterior ep em B) (support (orientedBoundary ep em B)) :=
  gridPartition ep em B

/-- **[BDeSSV09, Definition 3.1], p. 6**: discrete (left) monogenicity in `B`. -/
theorem definition_3_1 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (B : Set (Fin m → ℤ))
    (f : (Fin m → ℤ) → A) :
    IsDiscreteMonogenicOn ep em B f ↔ ∀ x ∈ B, discreteDirac ep em f x = 0 :=
  isDiscreteMonogenicOn_iff ep em B f

/-- **[BDeSSV09, Example 3.2], p. 7**: `p*` is discrete monogenic in all of `ℤ²`. -/
theorem example_3_2 {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin 2 → A} (h : IsForwardBackwardBasis g ep em) :
    IsDiscreteMonogenicOn ep em univ (examplePolynomial ep em) :=
  isDiscreteMonogenicOn_examplePolynomial h

/-- **[BDeSSV09, Example 3.2], p. 7**: `∂ₓ[p] = 2e₁e₁⁺ + (−2)e₂e₂⁺ + 2e₁e₁⁻ + (−2)e₂e₂⁻ = 0`. -/
theorem example_3_2_continuous {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin 2 → A} (h : IsForwardBackwardBasis g ep em) :
    (2 : ℤ) • ((ep 0 + em 0) * ep 0) + (-2 : ℤ) • ((ep 1 + em 1) * ep 1) +
      (2 : ℤ) • ((ep 0 + em 0) * em 0) + (-2 : ℤ) • ((ep 1 + em 1) * em 1) = 0 :=
  example_continuous_dirac h

/-- **[BDeSSV09, Example 3.2], p. 7**:
`∂[p*] = 2e₁⁻e₁⁺ + (−2)e₂⁻e₂⁺ + 2e₁⁺e₁⁻ + (−2)e₂⁺e₂⁻ = 0`. -/
theorem example_3_2_discrete {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin 2 → A} (h : IsForwardBackwardBasis g ep em) :
    (2 : ℤ) • (em 0 * ep 0) + (-2 : ℤ) • (em 1 * ep 1) + (2 : ℤ) • (ep 0 * em 0) +
      (-2 : ℤ) • (ep 1 * em 1) = 0 :=
  example_discrete_dirac h

/-- **[BDeSSV09, Example 3.2], p. 7**: `∂ − ∂ₓ` kills the polynomials of the first degree:
on `a + ∑ⱼ xⱼbⱼ`, `∂` acts as `∑ⱼ eⱼbⱼ`, `eⱼ = eⱼ⁺ + eⱼ⁻`. -/
theorem example_3_2_affine {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (a : A)
    (b : Fin m → A) (x : Fin m → ℤ) :
    discreteDirac ep em (fun y => a + ∑ k, y k • b k) x = ∑ j, (ep j + em j) * b j :=
  discreteDirac_affine ep em a b x

/-! ## §4: Some function theoretic results ([BDeSSV09, §4], pp. 8–15) -/

/-- **[BDeSSV09, Lemma 4.1 (i)], p. 8**: `Δⱼ⁺[fg] = Δⱼ⁺[f]g + fΔⱼ⁺[g] + Δⱼ⁺[f]Δⱼ⁺[g]`. -/
theorem lemma_4_1_i_forward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) (f g : (Fin m → ℤ) → A) :
    gridFwd j (f * g) = gridFwd j f * g + f * gridFwd j g + gridFwd j f * gridFwd j g :=
  gridFwd_mul j f g

/-- **[BDeSSV09, Lemma 4.1 (i)], p. 8**: `Δⱼ⁻[fg] = Δⱼ⁻[f]g + fΔⱼ⁻[g] − Δⱼ⁻[f]Δⱼ⁻[g]`. -/
theorem lemma_4_1_i_backward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) (f g : (Fin m → ℤ) → A) :
    gridBwd j (f * g) = gridBwd j f * g + f * gridBwd j g - gridBwd j f * gridBwd j g :=
  gridBwd_mul j f g

/-- **[BDeSSV09, Lemma 4.1 (ii)], p. 8**: for scalar `f`,
`[fg]∂̌ = g(f∂̌) + f(g∂̌) + ∑ⱼ (Δⱼ⁺[f]Δⱼ⁺[g]eⱼ⁻ − Δⱼ⁻[f]Δⱼ⁻[g]eⱼ⁺)`. -/
theorem lemma_4_1_ii {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ep em : Fin m → A) (f : (Fin m → ℤ) → R) (g : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDiracCheckRight ep em ((fun y => algebraMap R A (f y)) * g) x =
      g x * discreteDiracCheckRight ep em (fun y => algebraMap R A (f y)) x +
        algebraMap R A (f x) * discreteDiracCheckRight ep em g x +
        ∑ j, (gridFwd j (fun y => algebraMap R A (f y)) x * gridFwd j g x * em j -
          gridBwd j (fun y => algebraMap R A (f y)) x * gridBwd j g x * ep j) :=
  discreteDiracCheckRight_algebraMap_mul ep em f g x

/-- **[BDeSSV09, Lemma 4.2], p. 9** (corrected): `∫ fΔⱼ⁺[g] = −∫ Δⱼ⁻[f]g` (the printed
`Δⱼ⁺[f]` is `lemma_4_2_printed`). -/
theorem lemma_4_2_forward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * gridFwd j g x = -∑ᶠ x, gridBwd j f x * g x :=
  finsum_mul_gridFwd j h

/-- **[BDeSSV09, Lemma 4.2], p. 9** (corrected): `∫ fΔⱼ⁻[g] = −∫ Δⱼ⁺[f]g`. -/
theorem lemma_4_2_backward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * gridBwd j g x = -∑ᶠ x, gridFwd j f x * g x :=
  finsum_mul_gridBwd j h

/-- **[BDeSSV09, Lemma 4.3], p. 9** (Stokes): `∫ f(∂g) = −∫ (f∂̌)g`. -/
theorem lemma_4_3 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * discreteDirac ep em g x = -∑ᶠ x, discreteDiracCheckRight ep em f x * g x :=
  finsum_mul_discreteDirac ep em h

/-- **[BDeSSV09, Lemma 4.3], p. 9** (Stokes): `∫ f(∂̌g) = −∫ (f∂)g`. -/
theorem lemma_4_3_check {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    {f g : (Fin m → ℤ) → A} (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * discreteDiracCheck ep em g x = -∑ᶠ x, discreteDiracRight ep em f x * g x :=
  finsum_mul_discreteDiracCheck ep em h

/-- **[BDeSSV09, Theorem 4.4], p. 10** (Cauchy): `∫ (ψ_B∂̌)f = 0` for `f` discrete monogenic in
the bounded `B`. -/
theorem theorem_4_4 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) :
    ∑ᶠ x, orientedBoundary ep em B x * f x = 0 :=
  finsum_orientedBoundary_mul ep em hB hf

/-- **[BDeSSV09, Corollary 4.5], p. 10**: `∫ ψ_B∂̌ = 0`. -/
theorem corollary_4_5 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) : ∑ᶠ x, orientedBoundary ep em B x = 0 :=
  finsum_orientedBoundary ep em hB

/-- **[BDeSSV09, (4.1)–(4.2)], p. 11**: `E(x − y)∂̌ = (E∂̌)(x − y)`, so `E∂̌ = δ` gives
`E(· − y)∂̌ = δ(· − y)`. -/
theorem equation_4_2 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (E : (Fin m → ℤ) → A)
    (y x : Fin m → ℤ) :
    discreteDiracCheckRight ep em (fun z => E (z - y)) x =
      discreteDiracCheckRight ep em E (x - y) :=
  discreteDiracCheckRight_comp_sub ep em E y x

/-- **[BDeSSV09, Theorem 4.6], p. 11** (Cauchy–Pompeiu, in the derived order), `y ∈ B`:
`−g(y) = ∫ ψ_B E(x − y)∂g + ∫ E(x − y)(ψ_B∂̌)g + ∫ GT(x, y)g`. -/
theorem theorem_4_6 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    (g : (Fin m → ℤ) → A) {y : Fin m → ℤ} (hy : y ∈ B) :
    -g y = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
        ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * g x +
        ∑ᶠ x, gridTension ep em B E x y * g x :=
  cauchyPompeiu_mem ep em hB hE g hy

/-- **[BDeSSV09, Theorem 4.6], p. 11** (Cauchy–Pompeiu, in the derived order), `y ∈ co(B)`. -/
theorem theorem_4_6_compl {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    {B : Set (Fin m → ℤ)} (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    (g : (Fin m → ℤ) → A) {y : Fin m → ℤ} (hy : y ∉ B) :
    0 = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
        ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * g x +
        ∑ᶠ x, gridTension ep em B E x y * g x :=
  cauchyPompeiu_notMem ep em hB hE g hy

/-- **[BDeSSV09, Theorem 4.7], p. 12** (Cauchy's integral formula, in the derived order),
`y ∈ B`: `−f(y) = ∫ E(x − y)(ψ_B∂̌)f + ∫ GT(x, y)f`. -/
theorem theorem_4_7 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) {y : Fin m → ℤ}
    (hy : y ∈ B) :
    -f y = ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
      ∑ᶠ x, gridTension ep em B E x y * f x :=
  cauchyIntegral_mem ep em hB hE hf hy

/-- **[BDeSSV09, Theorem 4.7], p. 12** (Cauchy's integral formula, in the derived order),
`y ∈ co(B)`. -/
theorem theorem_4_7_compl {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    {B : Set (Fin m → ℤ)} (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) {y : Fin m → ℤ}
    (hy : y ∉ B) :
    0 = ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
      ∑ᶠ x, gridTension ep em B E x y * f x :=
  cauchyIntegral_notMem ep em hB hE hf hy

/-- **[BDeSSV09, (4.4)], p. 12**: the transform of a finitely supported `f` is continuous. -/
theorem equation_4_4_continuous {m : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) : Continuous (gridFourier f) :=
  continuous_gridFourier hf

/-- **[BDeSSV09, (4.4)], p. 12**: the transform of a finitely supported `f` is bounded. -/
theorem equation_4_4_bounded {m : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (ξ : Fin m → ℝ) :
    ‖gridFourier f ξ‖ ≤ ∑ x ∈ hf.toFinset, ‖f x‖ :=
  norm_gridFourier_le hf ξ

/-- **[BDeSSV09, (4.4)], p. 12**: the transform is `2π`-periodic in each `ξⱼ`. -/
theorem equation_4_4_periodic {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : (Fin m → ℤ) → M) (ξ : Fin m → ℝ) (j : Fin m) :
    gridFourier f (ξ + Pi.single j (2 * π)) = gridFourier f ξ :=
  gridFourier_add_two_pi f ξ j

/-- **[BDeSSV09, Lemma 4.8 (i)], p. 12**: `𝓕[f(· + eⱼ)] = exp(iξⱼ)𝓕[f]`. -/
theorem lemma_4_8_i_plus {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (fun x => f (x + gridUnit j)) ξ =
      Complex.exp (Complex.I * ξ j) • gridFourier f ξ :=
  gridFourier_comp_add_gridUnit hf j ξ

/-- **[BDeSSV09, Lemma 4.8 (i)], p. 12**: `𝓕[f(· − eⱼ)] = exp(−iξⱼ)𝓕[f]`. -/
theorem lemma_4_8_i_minus {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (fun x => f (x - gridUnit j)) ξ =
      Complex.exp (-(Complex.I * ξ j)) • gridFourier f ξ :=
  gridFourier_comp_sub_gridUnit hf j ξ

/-- **[BDeSSV09, Lemma 4.8 (ii)], p. 12**: `𝓕[Δⱼ⁺f] = −(1 − exp(iξⱼ))𝓕[f]`. -/
theorem lemma_4_8_ii_forward {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (gridFwd j f) ξ = -(1 - Complex.exp (Complex.I * ξ j)) • gridFourier f ξ :=
  gridFourier_gridFwd hf j ξ

/-- **[BDeSSV09, Lemma 4.8 (ii)], p. 12**: `𝓕[Δⱼ⁻f] = (1 − exp(−iξⱼ))𝓕[f]`. -/
theorem lemma_4_8_ii_backward {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (gridBwd j f) ξ = (1 - Complex.exp (-(Complex.I * ξ j))) • gridFourier f ξ :=
  gridFourier_gridBwd hf j ξ

/-- **[BDeSSV09, Lemma 4.8 (iii)], p. 12**: `𝓕[f∂̌] = 𝓕[f]G`. -/
theorem lemma_4_8_iii {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A)
    {f : (Fin m → ℤ) → A} (hf : (support f).Finite) (ξ : Fin m → ℝ) :
    gridFourier (discreteDiracCheckRight ep em f) ξ = gridFourier f ξ * frequencySymbol ep em ξ :=
  gridFourier_discreteDiracCheckRight ep em hf ξ

/-- **[BDeSSV09, Lemma 4.8 (iv)], p. 12**: `𝓕[δ] = 1`. -/
theorem lemma_4_8_iv {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] (v : M)
    (ξ : Fin m → ℝ) : gridFourier (Pi.single 0 v) ξ = v :=
  gridFourier_single v ξ

/-- **[BDeSSV09, (4.6)], p. 13**: `ÊG = GÊ = 1` for `Ê = G/G²`, where `G² ≠ 0`. -/
theorem equation_4_6 {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {g : ℝ} {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) {ξ : Fin m → ℝ} (hD : gridSymbolDenom g ξ ≠ 0) :
    symbolInverse ep em g ξ * frequencySymbol ep em ξ = 1 ∧
      frequencySymbol ep em ξ * symbolInverse ep em g ξ = 1 :=
  symbolInverse_mul_frequencySymbol h hD

/-- **[BDeSSV09, (4.6)], p. 13**: `ÊG = 1` determines `Ê`. -/
theorem equation_4_6_unique {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {g : ℝ}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis (g : ℂ) ep em) {ξ : Fin m → ℝ}
    (hD : gridSymbolDenom g ξ ≠ 0) {X : A} (hX : X * frequencySymbol ep em ξ = 1) :
    X = symbolInverse ep em g ξ :=
  eq_symbolInverse_of_mul_eq_one h hD hX

/-- **[BDeSSV09, §4], pp. 13–14**: `G(ξ) = ∑ⱼ (1 − cos ξⱼ)Bⱼ + i sin ξⱼ eⱼ`. -/
theorem section_4_symbol_curvature {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (ep em : Fin m → A) (ξ : Fin m → ℝ) :
    frequencySymbol ep em ξ = ∑ j, (((1 - Real.cos (ξ j) : ℝ) : ℂ) • (ep j - em j) +
      (Complex.I * Real.sin (ξ j)) • (ep j + em j)) :=
  frequencySymbol_eq_curvature ep em ξ

/-- **[BDeSSV09, §4], p. 14**:
`G(ξ)² = 4∑ⱼ sin²(ξⱼ/2) − 32g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2)`. -/
theorem section_4_symbol_sq {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {g : ℝ}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis (g : ℂ) ep em) (ξ : Fin m → ℝ) :
    frequencySymbol ep em ξ * frequencySymbol ep em ξ =
      algebraMap ℂ A ((4 * gridSymbolDenom g ξ : ℝ) : ℂ) :=
  frequencySymbol_mul_self h ξ

/-- **[BDeSSV09, (4.7)], p. 14**: `Ê(ξ) = ¼ ∑ⱼ ((1 − cos ξⱼ)Bⱼ + i sin ξⱼ eⱼ) /
(∑ⱼ sin²(ξⱼ/2) − 8g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2))`. -/
theorem equation_4_7 {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A) (g : ℝ)
    (ξ : Fin m → ℝ) :
    symbolInverse ep em g ξ = ((1 / 4 : ℂ) * ((gridSymbolDenom g ξ : ℝ) : ℂ)⁻¹) •
      ∑ j, (((1 - Real.cos (ξ j) : ℝ) : ℂ) • (ep j - em j) +
        (Complex.I * Real.sin (ξ j)) • (ep j + em j)) :=
  symbolInverse_eq ep em g ξ

/-- **[BDeSSV09, §4], pp. 14–15**: the denominator of (4.7) is
`∑ⱼ (1 − 4g ∑_{k≠j} sin²(ξₖ/2)) sin²(ξⱼ/2)` (the rewritings for `m = 2`, `m = 3` and in the
proof of Proposition 4.9). -/
theorem section_4_denominator {m : ℕ} (g : ℝ) (ξ : Fin m → ℝ) :
    gridSymbolDenom g ξ = ∑ j, (1 - 4 * g * ∑ k ∈ Finset.univ.erase j,
      Real.sin (ξ k / 2) ^ 2) * Real.sin (ξ j / 2) ^ 2 :=
  gridSymbolDenom_eq_sum g ξ

/-- **[BDeSSV09, §4], p. 14**: for `m = 2` and `g > 1/4` the denominator has zeros `ξ ≠ 0` in
`(0, 2π)²` (the second Figure 3). -/
theorem section_4_curves {g : ℝ} (hg : 1 / 4 < g) :
    ∃ ξ : Fin 2 → ℝ, (∀ j, ξ j ∈ Ioo 0 (2 * π)) ∧ ξ ≠ 0 ∧ gridSymbolDenom g ξ = 0 :=
  exists_gridSymbolDenom_eq_zero hg

/-- **[BDeSSV09, Proposition 4.9], p. 15**: for `g < 1/(4(m − 1))`, (4.7) holds for all
`ξ ≠ 0` of `[0, 2π)ᵐ`: its denominator does not vanish. -/
theorem proposition_4_9 {m : ℕ} (hm : 2 ≤ m) {g : ℝ} (hg : g < 1 / (4 * ((m : ℝ) - 1)))
    {ξ : Fin m → ℝ} (hξ : ∀ j, ξ j ∈ Ico 0 (2 * π)) (h0 : ξ ≠ 0) : gridSymbolDenom g ξ ≠ 0 :=
  gridSymbolDenom_ne_zero' hm hg hξ h0

/-- **[BDeSSV09, (4.1)], p. 11**: the fundamental solution `E` of `∂̌`, `E∂̌ = δ`, built from
(4.7) by `E(x) = (2π)^{−m} ∫_{[−π,π]ᵐ} Ê(ξ)e^{i⟨ξ,x⟩} dξ`, for `m ≥ 2` and `4(m − 1)g < 1`. -/
theorem equation_4_1 {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (hm : 2 ≤ m) {g : ℝ}
    (hg : 4 * ((m : ℝ) - 1) * g < 1) {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) (x : Fin m → ℤ) :
    discreteDiracCheckRight ep em (discreteFundamentalSolution ep em g) x =
      (Pi.single 0 1 : (Fin m → ℤ) → A) x :=
  discreteFundamentalSolution_isFundamental hm hg h x

/-- **[BDeSSV09, §4], p. 13**: no finitely supported `E` has `E∂̌ = δ`, so `Ê = 𝓕[E]` in the
sense of (4.4) is formal. -/
theorem section_4_no_compact_fundamental {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    [Nontrivial A] (ep em : Fin m → A) {E : (Fin m → ℤ) → A} (hfin : (support E).Finite)
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x) :
    False :=
  not_finite_support_of_isFundamental ep em hfin hE

/-- **[BDeSSV09, (4.7)], p. 14**: for `m = 1` the coefficient of `e₁⁺` in `Ê` is not integrable
on `[−π, π]`: the integral representation of `E` needs `m ≥ 2`. -/
theorem section_4_dimension (g : ℝ) :
    ¬ IntegrableOn (symbolFwdCoeff (m := 1) g 0) (gridTorus 1) :=
  not_integrableOn_symbolFwdCoeff_one g

/-! ## Errata: the printed forms that fail -/

/-- **[BDeSSV09, §2], p. 5**, as printed: the umbrella exists for `g ∈ ]−1/4, 1/4]`,
`g ≠ 1/(4(m − 1))`; false for `m = 3`, `g = 1/4`. -/
theorem section_2_umbrella_printed :
    ¬ ∀ g : ℝ, -1 / 4 < g → g ≤ 1 / 4 → g ≠ 1 / (4 * ((3 : ℕ) - 1 : ℝ)) →
      ∃ B : Fin 3 → EuclideanSpace ℝ (Fin 3), (∀ j, ‖B j‖ = 1) ∧
        ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g :=
  not_umbrella_printed

/-- **[BDeSSV09, Lemma 4.2], p. 9**, as printed: `∫ fΔⱼ^±[g] = −∫ Δⱼ^±[f]g`; false for `m = 1`,
`f = g = δ`. -/
theorem lemma_4_2_printed :
    ¬ ∀ f g : (Fin 1 → ℤ) → ℝ, (support f).Finite ∨ (support g).Finite →
      ∑ᶠ x, f x * gridFwd 0 g x = -∑ᶠ x, gridFwd 0 f x * g x :=
  not_finsum_mul_gridFwd_printed

/-- **[BDeSSV09, Theorem 4.6], p. 11**, as printed, with `(ψ_B∂̌)E(x − y)`: false for `m = 1`. -/
theorem theorem_4_6_printed {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Nontrivial A]
    {g : R} {ep em : Fin 1 → A} (h : IsForwardBackwardBasis g ep em) :
    ¬ ∀ (B : Set (Fin 1 → ℤ)), B.Finite → ∀ E : (Fin 1 → ℤ) → A,
      (∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin 1 → ℤ) → A) x) →
      ∀ (g : (Fin 1 → ℤ) → A), ∀ y ∈ B,
        -g y = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
          ∑ᶠ x, orientedBoundary ep em B x * E (x - y) * g x +
          ∑ᶠ x, gridTension ep em B E x y * g x :=
  not_cauchyPompeiu_printed h

/-- **[BDeSSV09, Theorem 4.7], p. 12**, as printed, with `(ψ_B∂̌)E(x − y)`: false for `m = 1`. -/
theorem theorem_4_7_printed {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Nontrivial A]
    {g : R} {ep em : Fin 1 → A} (h : IsForwardBackwardBasis g ep em) :
    ¬ ∀ (B : Set (Fin 1 → ℤ)), B.Finite → ∀ E : (Fin 1 → ℤ) → A,
      (∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin 1 → ℤ) → A) x) →
      ∀ (f : (Fin 1 → ℤ) → A), IsDiscreteMonogenicOn ep em B f → ∀ y ∈ B,
        -f y = ∑ᶠ x, orientedBoundary ep em B x * E (x - y) * f x +
          ∑ᶠ x, gridTension ep em B E x y * f x :=
  not_cauchyIntegral_printed h

/-- **[BDeSSV09, (4.6)], p. 13**, as printed: `Ê = G/G²` solves `ÊG = 1` "wherever `G(ξ) ≠ 0`";
false for `m = 2`, `g = 1/2`, `ξ = (π/2, π/2)`. -/
theorem equation_4_6_printed :
    ¬ ∀ ξ : Fin 2 → ℝ,
      frequencySymbol (fbPlus (((1 / 2 : ℝ)) : ℂ)) (fbMinus ((1 / 2 : ℝ) : ℂ)) ξ ≠ 0 →
        ∃ X, X * frequencySymbol (fbPlus (((1 / 2 : ℝ)) : ℂ)) (fbMinus ((1 / 2 : ℝ) : ℂ)) ξ =
          1 :=
  not_forall_exists_mul_eq_one_printed

end CliffordAnalysis.BDeSSV09

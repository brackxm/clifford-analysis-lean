/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Discrete.Cauchy
public import CliffordAnalysis.Discrete.CurvatureModel
public import CliffordAnalysis.Discrete.MetricTensor
public import CliffordAnalysis.Discrete.Polynomial
public import ClassicalAnalysis.Grid.GridGraph
public import CliffordAnalysis.Harmonic.MonogenicModule
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# [BDeSSV09b]: Discrete Clifford analysis: an overview

F. Brackx, H. De Schepper, F. Sommen and L. Van de Voorde, "Discrete Clifford analysis: an
overview," *CUBO A Mathematical Journal* **11** (2009), no. 1, 55–71, Zbl 1171.30020 (no DOI).
Read in the published version (PDF pages 1–17 are the printed pages 55–71, which are cited).
§1, pp. 56–58: the Clifford analysis setting. §2, pp. 58–61: the differences `Δⱼ^±`,
Definition 1 (the graph Laplacian), (2), Assumptions 1–3 (p. 59), the metric scalars `λ`, `μ`,
`g`, `M` (p. 59), Definition 2, `∂²` (p. 60), the metric tensor `M` and its determinant, (3),
`Δ̃ⱼₖ` (p. 61). §3, pp. 61–62: the case `g = 0`, the complex structure `J` and the Witt basis.
§4, pp. 62–63: `ψ_B`, `∂̌`, the oriented boundary, interior, exterior, Definition 3 and the
refinement of discrete harmonicity. §5, pp. 63–66: Lemma 1 (Leibniz), Lemmas 2–3, Theorem 1,
Corollary 1, (4)–(6) (p. 64), Theorems 2–3, (7), Lemma 4 (p. 65), (8), (9) (p. 66). §6,
pp. 66–67: Lemma 5, Corollaries 2–3, Propositions 1–2, Corollary 4, Theorem 4, Definition 4,
Corollary 5. §7, pp. 68–70: the curvature vectors, (10)–(11), the umbrella (p. 68), `M̃`, its
determinant and ranks (p. 69), Remark 1 (pp. 69–70).

The overview recaps [BDeSSV09] (`Literature/BrackxEtAl2009DiscreteFunctionTheory.lean`) and goes
beyond it in the graph Laplacian, the metric scalars, the overview's forms of `∂²`, the metric
tensors with their determinants and ranks, the complex structure, the discrete monogenic
polynomials (§6), the curvature model and its umbrella (§7); the shared statements are stated
here by the declarations proving them for [BDeSSV09].

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library. The setting is that of [BDeSSV09]: `ℤᵐ` is `Fin m → ℤ`, `Δⱼ^±`
(`gridFwd j`, `gridBwd j`), `Δ*` (`gridStarLaplacian`), `Δ̃ⱼₖ` (`gridCrossLaplacian j k`), the
forward and backward vectors `eⱼ^±` are `ep em : Fin m → A` in an algebra `A` over a commutative
ring or field, `IsForwardBackwardBasis g ep em` the relations of p. 60, `eⱼ = eⱼ⁺ + eⱼ⁻`,
`Bⱼ = eⱼ⁺ − eⱼ⁻`, `∂` (`discreteDirac`), `∂̌`, `ψ_B∂̌` (`orientedBoundary`), `GT`
(`gridTension`), `𝓕` (`gridFourier`), `G` (`frequencySymbol`), `Ê` (`symbolInverse`). New here:
the graph Laplacian (`graphLaplacian`) of the `ℤᵐ` graph (`gridGraph`); the metric tensors `M`
(`fbMetric`), `M̃` (`curvMetric`); the complex structure (`complexStructure`) on the `2m`
generators of `ℂ_{2m} = ℂ ⊗ Cl_{0,2m}` labelled by `Fin m ⊕ Fin m` (`sumVec`); the polynomials
with values in `A` over a field `K` of characteristic zero (`AlgPoly K A m`), their homogeneous
components (`polyComp`), degrees (`IsAlgPolyDegLE`, `IsAlgPolyDegLT`), the homogeneous
polynomials of degree `k` (`homogSubmodule`), `∂ₓ = ∑ⱼ eⱼ∂ⱼ` (`vecDirac`), `x = ∑ⱼ eⱼxⱼ` (`vecPos`), `∂` on
polynomials (`discreteDiracPoly`), discrete monogenic polynomials (`IsDiscreteMonogenicPoly`),
inner spherical discrete monogenics (`IsInnerSphericalDiscrete`); the curvature vectors
`Bⱼ = ∑ₗ bⱼ⁽ˡ⁾εₗ` (`curvVec`, `εₗ` is `epsilonVec`), the curvature model (`curvPlus`,
`curvMinus`). §1 is stated by the library's `Cl_{0,m}` as for [BDeSSV09].

Where the formal statement departs from the paper:

* the departures of [BDeSSV09] recur: the Clifford algebra of `eⱼ^±` is any ring satisfying the
  relations; "bounded" is "finite"; functions "defined on `B ∪ supp(ψ_B∂̌)`" are given on all of
  `ℤᵐ`; the support of `ψ_B∂̌` is described for `ℤ`-independent `eⱼ^±`; a scalar `f` in
  Lemma 1 (ii) is `algebraMap R A ∘ f₀`; the fundamental solution of (4) is constructed for
  `m ≥ 2` and `4(m − 1)g < 1`, none being finitely supported; the remark "restrict `g` to
  `[0, 1/(4(m − 1))[`" (p. 61) is a recommendation, not stated;
* Definition 1 is stated for any locally finite graph (connectedness plays no role in it);
* `λ + μ = ½` and `g + M = 0` (p. 59) are derived for `algebraMap` injective and `2`
  invertible, the indices `j`, `j ≠ k` witnessing that the relations are not vacuous;
* the metric tensors `M`, `M̃` (pp. 61, 69) are stated by their entries in block form, their
  determinant formulas for `m ≥ 1`, the entries' identification with the Clifford dot products
  as `uv + vu = 2(M)ᵤᵥ`; "J ∈ SO(2m)" is `complexStructure ∈ specialOrthogonalGroup`, and the
  Witt basis vectors `𝔣ⱼ`, `𝔣ⱼᶜ` are the library's `wittPlus`, `wittMinus`;
* "discrete monogenicity constitutes a proper generalization of discrete holomorphy in the
  Isaacs or the Ferrand sense" (p. 63) is a description of the literature, not stated; the
  refinement of discrete harmonicity is stated for functions discrete monogenic in all of `ℤᵐ`
  (`∂²f = 0` needs `∂f = 0` at the neighbours);
* `ξ ∈ ℤᵐ` in (7) (p. 65) is read `ξ ∈ ℝᵐ`: the period `(2π)ᵐ` and Lemma 4 concern real `ξ`;
* §6: polynomials take values in an algebra `A` over a field of characteristic zero and are
  formal (`A ⊗ K[x]`); `algPolyEval` makes them functions on `ℤᵐ` and `gridPolyFun_injective`
  shows the passage loses nothing; "for each polynomial `P(x)` there is `N` such that values on
  any `A ⊂ ℤᵐ` with `|A| = N` determine it" (p. 66) is stated as the determination by the values
  on `ℤᵐ` (for `m ≥ 2` values on a line never suffice); "a polynomial of degree `k − 2`" means of
  degree at most `k − 2`, stated as "the components of degree `n` vanish when `k < n + 2`" (so
  that it is `0` for `k < 2`), and `Rₖ₋₂` has degree below `k − 1`, `Lₖ₋₁` below `k`; a
  "discrete monogenic polynomial" is discrete monogenic in all of `ℤᵐ`; Proposition 2, Theorem 4
  and Corollary 5 need `m ≥ 1`, and the uniqueness in Proposition 2 holds among all polynomials
  `R`; Lemma 5 is stated for scalar polynomials, Corollary 2 for `A`-valued ones; "the converse
  is not true" (p. 67) is shown in the Clifford model for `m = 2`;
* §7: the curvature vectors are `Bⱼ = ∑ₗ bⱼ⁽ˡ⁾εₗ` with `bⱼ ∈ ℝᵐ` and `εₗ = i e_{m+l}` in
  `ℂ ⊗ Cl_{0,2m}`; "a feasible model" is `isForwardBackwardBasis_curv` for an umbrella and
  `exists_umbrella` for its existence; "the `B`'s span a space of dimension 1, resp. `m − 1`"
  (p. 69) is stated in any real inner product space; the explicit angles of [5] are stated for
  `m = 3` (`2π/3`), the general `cos α = −4g` being `angle_umbrella`;
* the printed order `E(x − y)(ψ_B∂̌)` of Theorems 2–3 (p. 65) is the derived order, so the
  erratum of [BDeSSV09, Theorems 4.6–4.7] does not recur.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDeSSV09b]'s reference key.
-/

@[expose] public section

noncomputable section

open Function Set MeasureTheory Matrix
open scoped Real

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSSV09b

/-! ## §1: Introduction to the Clifford analysis setting ([BDeSSV09b, §1], pp. 56–58) -/

/-- **[BDeSSV09b, §1], p. 56**: the products `e_A` form a basis of `ℝ_{0,m}`. -/
theorem section_1_basis (m : ℕ) (A : Finset (Fin m)) :
    euclideanCliffordBasis m A = euclideanCliffordMonomial m A :=
  euclideanCliffordBasis_eq_monomial m A

/-- **[BDeSSV09b, §1], p. 57**: `x • y = −∑ⱼ xⱼyⱼ = ½(xy + yx)`. -/
theorem section_1_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y +
      CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDeSSV09b, §1], p. 57**: `x ∧ y = ∑_{i<j} eᵢⱼ(xᵢyⱼ − xⱼyᵢ) = ½(xy − yx)`. -/
theorem section_1_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDeSSV09b, §1], p. 57**: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_1_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSSV09b, §1], p. 57**: for a vector, `x̄ = −x`. -/
theorem section_1_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDeSSV09b, §1], p. 57**: the Dirac operator factorizes the Laplacian, `Δ = −∂ₓ²`. -/
theorem section_1_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSSV09b, §1], p. 57**: monogenicity refines harmonicity. -/
theorem section_1_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDeSSV09b, §1], p. 57**: `∂ₓ` is invariant under `Spin(m)`. -/
theorem section_1_spin {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothSpinAction s f) = smoothSpinAction s (smoothDirac f) :=
  smoothDirac_smoothSpinAction s hf

/-! ## §2: Definition of a discrete Dirac operator ([BDeSSV09b, §2], pp. 58–61) -/

/-- **[BDeSSV09b, §2], p. 58**: `Δⱼ⁺[f](x) = f(x + eⱼ) − f(x)`. -/
theorem section_2_forward {m : ℕ} {M : Type*} [AddCommGroup M] (j : Fin m)
    (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : gridFwd j f x = f (x + gridUnit j) - f x :=
  gridFwd_apply j f x

/-- **[BDeSSV09b, §2], p. 58**: `Δⱼ⁻[f](x) = f(x) − f(x − eⱼ)`. -/
theorem section_2_backward {m : ℕ} {M : Type*} [AddCommGroup M] (j : Fin m)
    (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : gridBwd j f x = f x - f (x - gridUnit j) :=
  gridBwd_apply j f x

/-- **[BDeSSV09b, Definition 1], p. 58**: on a graph,
`Δf(x) = ∑_{y∼x} (f(y) − f(x)) = ∑_{y∼x} f(y) − (#𝒩ₓ) f(x)`. -/
theorem definition_1 {V M : Type*} [AddCommGroup M] (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → M) (x : V) :
    graphLaplacian G f x = ∑ y ∈ G.neighborFinset x, f y - (G.neighborFinset x).card • f x :=
  graphLaplacian_eq G f x

/-- **[BDeSSV09b, §2], p. 58**: in `ℤᵐ` every vertex has the `2m` neighbours `x ± eⱼ`. -/
theorem section_2_neighbours {m : ℕ} (x : Fin m → ℤ) :
    ((gridGraph m).neighborFinset x).card = 2 * m :=
  card_neighborFinset_gridGraph x

/-- **[BDeSSV09b, (2)], p. 58**: the Laplacian of the `ℤᵐ` graph is the star Laplacian
`Δ*[f](x) = ∑ⱼ (f(x + eⱼ) + f(x − eⱼ)) − 2mf(x)`. -/
theorem equation_2 {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : graphLaplacian (gridGraph m) f x = gridStarLaplacian f x :=
  graphLaplacian_gridGraph f x

/-- **[BDeSSV09b, (2)], p. 58**: `Δ*[f] = ∑ⱼ (Δⱼ⁺[f] − Δⱼ⁻[f])`. -/
theorem equation_2_differences {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : gridStarLaplacian f x = ∑ j, (gridFwd j f x - gridBwd j f x) :=
  gridStarLaplacian_eq_sum_sub f x

/-- **[BDeSSV09b, §2], p. 59**: `Δ* = ∑ⱼ Δⱼ⁺Δⱼ⁻`. -/
theorem section_2_star_fwd_bwd {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : gridStarLaplacian f x = ∑ j, gridFwd j (gridBwd j f) x :=
  gridStarLaplacian_eq_sum_fwd_bwd f x

/-- **[BDeSSV09b, §2], p. 59**: `Δ* = ∑ⱼ Δⱼ⁻Δⱼ⁺`. -/
theorem section_2_star_bwd_fwd {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : gridStarLaplacian f x = ∑ j, gridBwd j (gridFwd j f) x :=
  gridStarLaplacian_eq_sum_bwd_fwd f x

/-- **[BDeSSV09b, Assumptions 1–3], p. 59**: with `(eⱼ^±)² = −λ`, the relations of `g` and
`eⱼ⁺ + eⱼ⁻ = eⱼ`, `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = 2λ − 1` and `eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g`. -/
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

/-- **[BDeSSV09b, §2], p. 59**: with `2Mⱼⱼ = −(eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺) = 2μ` and `2Mⱼₖ = 2M`,
`λ + μ = ½` and `g + M = 0`. -/
theorem section_2_metric_scalars {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Invertible (2 : R)] (hinj : Injective (algebraMap R A)) {g l μ M : R} {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hrefl : ∀ j k, j ≠ k → ep j * em k + em k * ep j = ep k * em j + em j * ep k)
    (he : ∀ j, (ep j + em j) * (ep j + em j) = -1)
    (hee : ∀ j k, j ≠ k → (ep j + em j) * (ep k + em k) + (ep k + em k) * (ep j + em j) = 0)
    (hμ : ∀ j, ep j * em j + em j * ep j = algebraMap R A (-2 * μ))
    (hM : ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (-2 * M)) :
    (∀ _ : Fin m, l + μ = ⅟2) ∧ ∀ j k : Fin m, j ≠ k → g + M = 0 :=
  metric_scalars hinj hp hm hpp hmm hrefl he hee hμ hM

/-- **[BDeSSV09b, Definition 2], p. 60**: `∂ = ∂⁺ + ∂⁻ = ∑ⱼ eⱼ⁺Δⱼ⁺ + ∑ⱼ eⱼ⁻Δⱼ⁻`. -/
theorem definition_2 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) :
    discreteDirac ep em f x = ∑ j, (ep j * gridFwd j f x + em j * gridBwd j f x) :=
  discreteDirac_apply ep em f x

/-- **[BDeSSV09b, §2], p. 60**: `∂² = −λ∑ⱼ (Δⱼ⁺Δⱼ⁺ + Δⱼ⁻Δⱼ⁻) + (2λ − 1)∑ⱼ Δⱼ⁺Δⱼ⁻ +
g ∑_{j≠k} (2Δⱼ⁺Δₖ⁻ − Δⱼ⁻Δₖ⁻ − Δⱼ⁺Δₖ⁺)`. -/
theorem section_2_square {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g l : R}
    {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpm : ∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * l - 1))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hpmne : ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g))
    (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      (-l) • ∑ j, (gridFwd j (gridFwd j f) x + gridBwd j (gridBwd j f) x) +
        (2 * l - 1) • ∑ j, gridFwd j (gridBwd j f) x +
        g • ∑ j, ∑ k ∈ Finset.univ.erase j, ((2 : R) • gridFwd j (gridBwd k f) x -
          gridBwd j (gridBwd k f) x - gridFwd j (gridFwd k f) x) :=
  discreteDirac_sq_overview hp hm hpm hpp hmm hpmne f x

/-- **[BDeSSV09b, §2], p. 60**: the support of `∂²` stays in the unit cube only if `λ = 0`:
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

/-- **[BDeSSV09b, §2], p. 60**: the relations `(eⱼ^±)² = 0`, `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = −1`,
`eⱼ^±eₖ^± + eₖ^±eⱼ^± = −2g`, `eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g` are realized. -/
theorem section_2_model {m : ℕ} {R : Type*} [CommRing R] (g : R) :
    IsForwardBackwardBasis g (fbPlus (m := m) g) (fbMinus g) :=
  isForwardBackwardBasis_fb g

/-- **[BDeSSV09b, §2], pp. 60–61**: the entries of the metric tensor `M` are the dot products
`eᵤ • eᵥ = ½(eᵤeᵥ + eᵥeᵤ)` of `(e₁⁺, …, eₘ⁺, e₁⁻, …, eₘ⁻)`. -/
theorem section_2_metric_tensor {m : ℕ} {F A : Type*} [Field F] [CharZero F] [Ring A]
    [Algebra F A] {g : F} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em)
    (a b : Fin m ⊕ Fin m) :
    Sum.elim ep em a * Sum.elim ep em b + Sum.elim ep em b * Sum.elim ep em a =
      algebraMap F A (2 * fbMetric m g a b) :=
  anticomm_eq_fbMetric h a b

/-- **[BDeSSV09b, §2], p. 61**: the entries of `M`. -/
theorem section_2_metric_entries {m : ℕ} {F : Type*} [Field F] (g : F) (j k : Fin m) :
    fbMetric m g (Sum.inl j) (Sum.inl k) = (if j = k then 0 else -g) ∧
      fbMetric m g (Sum.inl j) (Sum.inr k) = (if j = k then -1 / 2 else g) ∧
      fbMetric m g (Sum.inr j) (Sum.inl k) = (if j = k then -1 / 2 else g) ∧
      fbMetric m g (Sum.inr j) (Sum.inr k) = (if j = k then 0 else -g) :=
  fbMetric_apply g j k

/-- **[BDeSSV09b, §2], p. 61**: `det M = (−1)ᵐ(1 + 4g)ᵐ⁻¹(1 − 4(m − 1)g)/4ᵐ`. -/
theorem section_2_det {m : ℕ} {F : Type*} [Field F] [CharZero F] (hm : 0 < m) (g : F) :
    (fbMetric m g).det =
      (-1) ^ m * (1 + 4 * g) ^ (m - 1) * (1 - 4 * ((m : F) - 1) * g) / 4 ^ m :=
  det_fbMetric hm g

/-- **[BDeSSV09b, §2], p. 61**: the metric is non-degenerate iff `g ≠ −1/4` and
`g ≠ 1/(4(m − 1))`. -/
theorem section_2_nondegenerate {m : ℕ} (hm : 2 ≤ m) (g : ℝ) :
    (∀ v, (∀ w, QuadraticMap.polar (fbForm (m := m) g) v w = 0) → v = 0) ↔
      g ≠ -1 / 4 ∧ g ≠ 1 / (4 * ((m : ℝ) - 1)) :=
  fbForm_nondegenerate_iff' hm g

/-- **[BDeSSV09b, (3)], p. 61**:
`∂² = −∑ⱼ Δⱼ⁺Δⱼ⁻ + g ∑_{j≠k} (Δⱼ⁺Δₖ⁻ + Δₖ⁺Δⱼ⁻ − Δⱼ⁻Δₖ⁻ − Δⱼ⁺Δₖ⁺)`. -/
theorem equation_3 {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      -∑ j, gridFwd j (gridBwd j f) x +
        g • ∑ j, ∑ k ∈ Finset.univ.erase j, (gridFwd j (gridBwd k f) x +
          gridFwd k (gridBwd j f) x - gridBwd j (gridBwd k f) x - gridFwd j (gridFwd k f) x) :=
  discreteDirac_sq_mixed h f x

/-- **[BDeSSV09b, (3)], p. 61**: `∂² = (4(m − 1)g − 1)Δ* − 2g ∑_{j<k} Δ̃ⱼₖ`. -/
theorem equation_3_star {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      (4 * ((m : R) - 1) * g - 1) • gridStarLaplacian f x -
        (2 * g) • ∑ j, ∑ k ∈ Finset.Ioi j, gridCrossLaplacian j k f x :=
  discreteDirac_sq h f x

/-- **[BDeSSV09b, §2], p. 61**: `Δ̃ⱼₖ = f(x + eⱼ + eₖ) + f(x + eⱼ − eₖ) + f(x − eⱼ + eₖ) +
f(x − eⱼ − eₖ) − 4f(x)`, in terms of the differences. -/
theorem section_2_cross {m : ℕ} {M : Type*} [AddCommGroup M] (j k : Fin m) (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) :
    gridFwd j (gridFwd k f) x - gridFwd j (gridBwd k f) x -
        (gridBwd j (gridFwd k f) x - gridBwd j (gridBwd k f) x) =
      gridCrossLaplacian j k f x - 2 • (gridFwd j f x - gridBwd j f x) -
        2 • (gridFwd k f x - gridBwd k f x) :=
  gridSecond_gridSecond j k f x

/-! ## §3: Special case: the star Laplacian factorized ([BDeSSV09b, §3], pp. 61–62) -/

/-- **[BDeSSV09b, §3], p. 62**: for `g = 0`, `∂² = −Δ*`. -/
theorem section_3_star_factorization {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ep em : Fin m → A} (h : IsForwardBackwardBasis (0 : R) ep em) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) : discreteDirac ep em (discreteDirac ep em f) x = -gridStarLaplacian f x :=
  discreteDirac_sq_zero h f x

/-- **[BDeSSV09b, §3], p. 62**: `J ∈ SO(2m)`. -/
theorem section_3_complex_structure {m : ℕ} :
    complexStructure m ∈ Matrix.specialOrthogonalGroup (Fin m ⊕ Fin m) ℝ :=
  complexStructure_mem_specialOrthogonalGroup

/-- **[BDeSSV09b, §3], p. 62**: `J² = −1`. -/
theorem section_3_complex_structure_sq {m : ℕ} :
    complexStructure m * complexStructure m = -1 :=
  complexStructure_mul_self

/-- **[BDeSSV09b, §3], p. 62**: `J[eⱼ] = −e_{m+j}`. -/
theorem section_3_complex_structure_e {m : ℕ} (j : Fin m) :
    complexStructure m *ᵥ Pi.single (Sum.inl j) 1 = -Pi.single (Sum.inr j) 1 :=
  complexStructure_mulVec_inl j

/-- **[BDeSSV09b, §3], p. 62**: `J[e_{m+j}] = eⱼ`. -/
theorem section_3_complex_structure_e' {m : ℕ} (j : Fin m) :
    complexStructure m *ᵥ Pi.single (Sum.inr j) 1 = Pi.single (Sum.inl j) 1 :=
  complexStructure_mulVec_inr j

/-- **[BDeSSV09b, §3], p. 62**: `𝔣ⱼ = ½(eⱼ + iJ[eⱼ]) = ½(eⱼ − ie_{m+j})`. -/
theorem section_3_witt_plus {m : ℕ} (j : Fin m) :
    wittPlus j = (1 / 2 : ℂ) • (sumVec (Pi.single (Sum.inl j) 1) +
      Complex.I • sumVec (complexStructure m *ᵥ Pi.single (Sum.inl j) 1)) :=
  wittPlus_eq_complexStructure j

/-- **[BDeSSV09b, §3], p. 62**: `𝔣ⱼᶜ = ½(eⱼ − iJ[eⱼ]) = ½(eⱼ + ie_{m+j})`. -/
theorem section_3_witt_minus {m : ℕ} (j : Fin m) :
    wittMinus j = (1 / 2 : ℂ) • (sumVec (Pi.single (Sum.inl j) 1) -
      Complex.I • sumVec (complexStructure m *ᵥ Pi.single (Sum.inl j) 1)) :=
  wittMinus_eq_complexStructure j

/-- **[BDeSSV09b, §3], p. 62**: `𝔣ⱼ + 𝔣ⱼᶜ = eⱼ`. -/
theorem section_3_witt_sum {m : ℕ} (j : Fin m) : wittPlus j + wittMinus j = wittGen 0 j :=
  wittPlus_add_wittMinus j

/-- **[BDeSSV09b, §3], p. 62**: the Witt basis satisfies the Grassmann and duality identities,
the relations of `eⱼ^±` for `g = 0`. -/
theorem section_3_witt {m : ℕ} :
    IsForwardBackwardBasis (0 : ℂ) (wittPlus (m := m)) wittMinus :=
  isForwardBackwardBasis_witt

/-! ## §4: Discrete monogenic functions ([BDeSSV09b, §4], pp. 62–63) -/

/-- **[BDeSSV09b, §4], p. 63**: `ψ_B∂̌ = ∑ⱼ eⱼ⁺Δⱼ⁻[ψ_B] + ∑ⱼ eⱼ⁻Δⱼ⁺[ψ_B]`. -/
theorem section_4_oriented_boundary {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    (B : Set (Fin m → ℤ)) :
    orientedBoundary ep em B = discreteDiracCheck ep em (B.indicator 1) :=
  orientedBoundary_eq_check ep em B

/-- **[BDeSSV09b, §4], p. 63**: `supp(ψ_B∂̌)` consists of the vertices whose `ℤᵐ` neighbourhood
contains points of `B` and of `co(B)`. -/
theorem section_4_support {m : ℕ} {A : Type*} [Ring A] {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) :
    x ∈ support (orientedBoundary ep em B) ↔
      (gridStar x ∩ B).Nonempty ∧ (gridStar x \ B).Nonempty :=
  mem_support_orientedBoundary_iff hli B x

/-- **[BDeSSV09b, §4], p. 63**: `supp(ψ_B∂̌)` contains points not in `B`. -/
theorem section_4_outside {m : ℕ} {A : Type*} [Ring A] {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (hm : 0 < m) {B : Set (Fin m → ℤ)}
    (hB : Bornology.IsBounded B) (hne : B.Nonempty) :
    ∃ x ∉ B, x ∈ support (orientedBoundary ep em B) :=
  exists_mem_support_orientedBoundary_notMem hli hm hB hne

/-- **[BDeSSV09b, §4], p. 63**: the interior of `B`. -/
theorem section_4_interior {m : ℕ} {A : Type*} [Ring A] {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) :
    x ∈ gridInterior ep em B ↔ x ∈ B ∧ gridStar x ⊆ B :=
  mem_gridInterior_iff hli B x

/-- **[BDeSSV09b, §4], p. 63**: the exterior of `B` is the interior of `co(B)`. -/
theorem section_4_exterior {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    (B : Set (Fin m → ℤ)) : gridExterior ep em B = gridInterior ep em Bᶜ :=
  gridExterior_eq_gridInterior_compl ep em B

/-- **[BDeSSV09b, §4], p. 63**: `ℤᵐ` is partitioned into the interior, the exterior and
`supp(ψ_B∂̌)`. -/
theorem section_4_partition {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    (B : Set (Fin m → ℤ)) :
    gridInterior ep em B ∪ gridExterior ep em B ∪ support (orientedBoundary ep em B) = univ ∧
      Disjoint (gridInterior ep em B) (gridExterior ep em B) ∧
      Disjoint (gridInterior ep em B) (support (orientedBoundary ep em B)) ∧
      Disjoint (gridExterior ep em B) (support (orientedBoundary ep em B)) :=
  gridPartition ep em B

/-- **[BDeSSV09b, Definition 3], p. 63**: discrete (left) monogenicity in `B`. -/
theorem definition_3 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (B : Set (Fin m → ℤ))
    (f : (Fin m → ℤ) → A) :
    IsDiscreteMonogenicOn ep em B f ↔ ∀ x ∈ B, discreteDirac ep em f x = 0 :=
  isDiscreteMonogenicOn_iff ep em B f

/-- **[BDeSSV09b, §4], p. 63**: discrete monogenicity refines discrete harmonicity: a function
discrete monogenic in all of `ℤᵐ` is annihilated by the mixed Laplacian of (3). -/
theorem section_4_harmonic {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) {f : (Fin m → ℤ) → A}
    (hf : IsDiscreteMonogenicOn ep em univ f) (x : Fin m → ℤ) :
    (4 * ((m : R) - 1) * g - 1) • gridStarLaplacian f x -
      (2 * g) • ∑ j, ∑ k ∈ Finset.Ioi j, gridCrossLaplacian j k f x = 0 :=
  mixedLaplacian_eq_zero h hf x

/-- **[BDeSSV09b, §4], p. 63**: for `g = 0` the mixed Laplacian is the star Laplacian. -/
theorem section_4_star_harmonic {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ep em : Fin m → A} (h : IsForwardBackwardBasis (0 : R) ep em) {f : (Fin m → ℤ) → A}
    (hf : IsDiscreteMonogenicOn ep em univ f) (x : Fin m → ℤ) : gridStarLaplacian f x = 0 :=
  starLaplacian_eq_zero h hf x

/-! ## §5: Some function theoretic results ([BDeSSV09b, §5], pp. 63–66) -/

/-- **[BDeSSV09b, Lemma 1 (i)], p. 63**: `Δⱼ⁺[fg] = Δⱼ⁺[f]g + fΔⱼ⁺[g] + Δⱼ⁺[f]Δⱼ⁺[g]`. -/
theorem lemma_1_i_forward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) (f g : (Fin m → ℤ) → A) :
    gridFwd j (f * g) = gridFwd j f * g + f * gridFwd j g + gridFwd j f * gridFwd j g :=
  gridFwd_mul j f g

/-- **[BDeSSV09b, Lemma 1 (i)], p. 63**: `Δⱼ⁻[fg] = Δⱼ⁻[f]g + fΔⱼ⁻[g] − Δⱼ⁻[f]Δⱼ⁻[g]`. -/
theorem lemma_1_i_backward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) (f g : (Fin m → ℤ) → A) :
    gridBwd j (f * g) = gridBwd j f * g + f * gridBwd j g - gridBwd j f * gridBwd j g :=
  gridBwd_mul j f g

/-- **[BDeSSV09b, Lemma 1 (ii)], p. 63**: for scalar `f`,
`[fg]∂̌ = g(f∂̌) + f(g∂̌) + ∑ⱼ (Δⱼ⁺[f]Δⱼ⁺[g]eⱼ⁻ − Δⱼ⁻[f]Δⱼ⁻[g]eⱼ⁺)`. -/
theorem lemma_1_ii {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ep em : Fin m → A) (f : (Fin m → ℤ) → R) (g : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDiracCheckRight ep em ((fun y => algebraMap R A (f y)) * g) x =
      g x * discreteDiracCheckRight ep em (fun y => algebraMap R A (f y)) x +
        algebraMap R A (f x) * discreteDiracCheckRight ep em g x +
        ∑ j, (gridFwd j (fun y => algebraMap R A (f y)) x * gridFwd j g x * em j -
          gridBwd j (fun y => algebraMap R A (f y)) x * gridBwd j g x * ep j) :=
  discreteDiracCheckRight_algebraMap_mul ep em f g x

/-- **[BDeSSV09b, Lemma 2], p. 64** (corrected): `∫ fΔⱼ⁺[g] = −∫ Δⱼ⁻[f]g` (the printed
`Δⱼ⁺[f]` is `lemma_2_printed`). -/
theorem lemma_2_forward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * gridFwd j g x = -∑ᶠ x, gridBwd j f x * g x :=
  finsum_mul_gridFwd j h

/-- **[BDeSSV09b, Lemma 2], p. 64** (corrected): `∫ fΔⱼ⁻[g] = −∫ Δⱼ⁺[f]g`. -/
theorem lemma_2_backward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * gridBwd j g x = -∑ᶠ x, gridFwd j f x * g x :=
  finsum_mul_gridBwd j h

/-- **[BDeSSV09b, Lemma 3], p. 64** (Stokes): `∫ f(∂g) = −∫ (f∂̌)g`. -/
theorem lemma_3 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * discreteDirac ep em g x = -∑ᶠ x, discreteDiracCheckRight ep em f x * g x :=
  finsum_mul_discreteDirac ep em h

/-- **[BDeSSV09b, Lemma 3], p. 64** (Stokes): `∫ f(∂̌g) = −∫ (f∂)g`. -/
theorem lemma_3_check {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    {f g : (Fin m → ℤ) → A} (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * discreteDiracCheck ep em g x = -∑ᶠ x, discreteDiracRight ep em f x * g x :=
  finsum_mul_discreteDiracCheck ep em h

/-- **[BDeSSV09b, Theorem 1], p. 64** (Cauchy): `∫ (ψ_B∂̌)f = 0` for `f` discrete monogenic in
the bounded `B`. -/
theorem theorem_1 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) :
    ∑ᶠ x, orientedBoundary ep em B x * f x = 0 :=
  finsum_orientedBoundary_mul ep em hB hf

/-- **[BDeSSV09b, Corollary 1], p. 64**: `∫ ψ_B∂̌ = 0`. -/
theorem corollary_1 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) : ∑ᶠ x, orientedBoundary ep em B x = 0 :=
  finsum_orientedBoundary ep em hB

/-- **[BDeSSV09b, (4)], p. 64**: `δ(x) = ∏ⱼ δ_{0xⱼ}`. -/
theorem equation_4 {m : ℕ} {R : Type*} [CommSemiring R] (x : Fin m → ℤ) :
    (Pi.single 0 1 : (Fin m → ℤ) → R) x = ∏ j, if x j = 0 then 1 else 0 :=
  pi_single_eq_prod x

/-- **[BDeSSV09b, (4)], p. 64**: a fundamental solution `E∂̌ = δ` exists (for `m ≥ 2` and
`4(m − 1)g < 1`). -/
theorem equation_4_existence {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (hm : 2 ≤ m) {g : ℝ}
    (hg : 4 * ((m : ℝ) - 1) * g < 1) {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) (x : Fin m → ℤ) :
    discreteDiracCheckRight ep em (discreteFundamentalSolution ep em g) x =
      (Pi.single 0 1 : (Fin m → ℤ) → A) x :=
  discreteFundamentalSolution_isFundamental hm hg h x

/-- **[BDeSSV09b, (5)], p. 64**: `E(x − y)∂̌ = (E∂̌)(x − y)`. -/
theorem equation_5 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (E : (Fin m → ℤ) → A)
    (y x : Fin m → ℤ) :
    discreteDiracCheckRight ep em (fun z => E (z - y)) x =
      discreteDiracCheckRight ep em E (x - y) :=
  discreteDiracCheckRight_comp_sub ep em E y x

/-- **[BDeSSV09b, (5)], p. 64**: `δ(x − y) = ∏ⱼ δ_{xⱼyⱼ}`. -/
theorem equation_5_delta {m : ℕ} {R : Type*} [CommSemiring R] (x y : Fin m → ℤ) :
    (Pi.single 0 1 : (Fin m → ℤ) → R) (x - y) = ∏ j, if x j = y j then 1 else 0 :=
  pi_single_sub_eq_prod x y

/-- **[BDeSSV09b, (6)], p. 64**:
`GT(x, y) = ∑ⱼ (Δⱼ⁺[ψ_B](x)Δⱼ⁺[E(x − y)]eⱼ⁻ − Δⱼ⁻[ψ_B](x)Δⱼ⁻[E(x − y)]eⱼ⁺)`. -/
theorem equation_6 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (B : Set (Fin m → ℤ))
    (E : (Fin m → ℤ) → A) (x y : Fin m → ℤ) :
    gridTension ep em B E x y =
      ∑ j, (gridFwd j (B.indicator 1) x * gridFwd j (fun z => E (z - y)) x * em j -
        gridBwd j (B.indicator 1) x * gridBwd j (fun z => E (z - y)) x * ep j) :=
  gridTension_apply ep em B E x y

/-- **[BDeSSV09b, Theorem 2], p. 65** (Cauchy–Pompeiu), `y ∈ B`:
`−f(y) = ∫ ψ_B E(x − y)∂f + ∫ E(x − y)(ψ_B∂̌)f + ∫ GT(x, y)f`. -/
theorem theorem_2 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    (f : (Fin m → ℤ) → A) {y : Fin m → ℤ} (hy : y ∈ B) :
    -f y = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em f x +
        ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
        ∑ᶠ x, gridTension ep em B E x y * f x :=
  cauchyPompeiu_mem ep em hB hE f hy

/-- **[BDeSSV09b, Theorem 2], p. 65** (Cauchy–Pompeiu), `y ∈ co(B)`. -/
theorem theorem_2_compl {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    {B : Set (Fin m → ℤ)} (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    (f : (Fin m → ℤ) → A) {y : Fin m → ℤ} (hy : y ∉ B) :
    0 = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em f x +
        ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
        ∑ᶠ x, gridTension ep em B E x y * f x :=
  cauchyPompeiu_notMem ep em hB hE f hy

/-- **[BDeSSV09b, Theorem 3], p. 65** (Cauchy's integral formula), `y ∈ B`:
`−f(y) = ∫ E(x − y)(ψ_B∂̌)f + ∫ GT(x, y)f`. -/
theorem theorem_3 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) {y : Fin m → ℤ}
    (hy : y ∈ B) :
    -f y = ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
      ∑ᶠ x, gridTension ep em B E x y * f x :=
  cauchyIntegral_mem ep em hB hE hf hy

/-- **[BDeSSV09b, Theorem 3], p. 65** (Cauchy's integral formula), `y ∈ co(B)`. -/
theorem theorem_3_compl {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    {B : Set (Fin m → ℤ)} (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) {y : Fin m → ℤ}
    (hy : y ∉ B) :
    0 = ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
      ∑ᶠ x, gridTension ep em B E x y * f x :=
  cauchyIntegral_notMem ep em hB hE hf hy

/-- **[BDeSSV09b, (7)], p. 65**: `𝓕[f](ξ) = ∑_{x ∈ ℤᵐ} exp(−i⟨ξ, x⟩)f(x)`, `2π`-periodic in each
`ξⱼ`. -/
theorem equation_7_periodic {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : (Fin m → ℤ) → M) (ξ : Fin m → ℝ) (j : Fin m) :
    gridFourier f (ξ + Pi.single j (2 * π)) = gridFourier f ξ :=
  gridFourier_add_two_pi f ξ j

/-- **[BDeSSV09b, Lemma 4], p. 65**: `𝓕[f(· + eⱼ)] = exp(iξⱼ)𝓕[f]`. -/
theorem lemma_4_plus {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (fun x => f (x + gridUnit j)) ξ =
      Complex.exp (Complex.I * ξ j) • gridFourier f ξ :=
  gridFourier_comp_add_gridUnit hf j ξ

/-- **[BDeSSV09b, Lemma 4], p. 65**: `𝓕[f(· − eⱼ)] = exp(−iξⱼ)𝓕[f]`. -/
theorem lemma_4_minus {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (fun x => f (x - gridUnit j)) ξ =
      Complex.exp (-(Complex.I * ξ j)) • gridFourier f ξ :=
  gridFourier_comp_sub_gridUnit hf j ξ

/-- **[BDeSSV09b, Lemma 4], p. 66**: `𝓕[Δⱼ⁺f] = −(1 − exp(iξⱼ))𝓕[f]`. -/
theorem lemma_4_forward {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (gridFwd j f) ξ = -(1 - Complex.exp (Complex.I * ξ j)) • gridFourier f ξ :=
  gridFourier_gridFwd hf j ξ

/-- **[BDeSSV09b, Lemma 4], p. 66**: `𝓕[Δⱼ⁻f] = (1 − exp(−iξⱼ))𝓕[f]`. -/
theorem lemma_4_backward {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (gridBwd j f) ξ = (1 - Complex.exp (-(Complex.I * ξ j))) • gridFourier f ξ :=
  gridFourier_gridBwd hf j ξ

/-- **[BDeSSV09b, Lemma 4, (8)], p. 66**: `𝓕[f∂̌] = 𝓕[f]G`,
`G(ξ) = ∑ⱼ ((1 − exp(−iξⱼ))eⱼ⁺ + (exp(iξⱼ) − 1)eⱼ⁻)`. -/
theorem equation_8 {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A)
    {f : (Fin m → ℤ) → A} (hf : (support f).Finite) (ξ : Fin m → ℝ) :
    gridFourier (discreteDiracCheckRight ep em f) ξ = gridFourier f ξ * frequencySymbol ep em ξ :=
  gridFourier_discreteDiracCheckRight ep em hf ξ

/-- **[BDeSSV09b, Lemma 4], p. 66**: `𝓕[δ] = 1`. -/
theorem lemma_4_delta {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] (v : M)
    (ξ : Fin m → ℝ) : gridFourier (Pi.single 0 v) ξ = v :=
  gridFourier_single v ξ

/-- **[BDeSSV09b, (9)], p. 66** (where `G(ξ)² ≠ 0`; the printed "wherever `G(ξ) ≠ 0`" is
`equation_9_printed`): `Ê = G/G²` satisfies `ÊG = GÊ = 1`. -/
theorem equation_9 {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {g : ℝ} {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) {ξ : Fin m → ℝ} (hD : gridSymbolDenom g ξ ≠ 0) :
    symbolInverse ep em g ξ * frequencySymbol ep em ξ = 1 ∧
      frequencySymbol ep em ξ * symbolInverse ep em g ξ = 1 :=
  symbolInverse_mul_frequencySymbol h hD

/-- **[BDeSSV09b, (9)], p. 66**: `ÊG = 1` determines `Ê`. -/
theorem equation_9_unique {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {g : ℝ}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis (g : ℂ) ep em) {ξ : Fin m → ℝ}
    (hD : gridSymbolDenom g ξ ≠ 0) {X : A} (hX : X * frequencySymbol ep em ξ = 1) :
    X = symbolInverse ep em g ξ :=
  eq_symbolInverse_of_mul_eq_one h hD hX

/-- **[BDeSSV09b, §5], p. 66**: no finitely supported `E` has `E∂̌ = δ`, so `Ê = 𝓕[E]` with (7)
is formal. -/
theorem section_5_no_compact_fundamental {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    [Nontrivial A] (ep em : Fin m → A) {E : (Fin m → ℤ) → A} (hfin : (support E).Finite)
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x) :
    False :=
  not_finite_support_of_isFundamental ep em hfin hE

/-! ## §6: Discrete monogenic polynomials ([BDeSSV09b, §6], pp. 66–67) -/

/-- **[BDeSSV09b, §6], p. 66**: a polynomial is determined by its values on `ℤᵐ`. -/
theorem section_6_determined {m : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R] :
    Injective (gridPolyFun (m := m) (R := R)) :=
  gridPolyFun_injective

/-- **[BDeSSV09b, §6], p. 66**: on `ℤᵐ` the forward difference of a polynomial is the polynomial
`p(x + eⱼ) − p(x)`. -/
theorem section_6_forward {m : ℕ} {R : Type*} [CommRing R] (j : Fin m)
    (p : MvPolynomial (Fin m) R) : gridFwd j (gridPolyFun p) = gridPolyFun (polyFwd j p) :=
  gridFwd_gridPolyFun j p

/-- **[BDeSSV09b, §6], p. 66**: on `ℤᵐ` the backward difference of a polynomial is the polynomial
`p(x) − p(x − eⱼ)`. -/
theorem section_6_backward {m : ℕ} {R : Type*} [CommRing R] (j : Fin m)
    (p : MvPolynomial (Fin m) R) : gridBwd j (gridPolyFun p) = gridPolyFun (polyBwd j p) :=
  gridBwd_gridPolyFun j p

/-- **[BDeSSV09b, Lemma 5], p. 66**: `Δⱼ⁺ − ∂ⱼ` turns a homogeneous polynomial of degree `k`
into a polynomial of degree at most `k − 2`. -/
theorem lemma_5_forward {m : ℕ} {R : Type*} [CommRing R] {j : Fin m}
    {p : MvPolynomial (Fin m) R} {k : ℕ} (hp : p.IsHomogeneous k) :
    ∀ d ∈ (polyFwd j p - MvPolynomial.pderiv j p).support, d.degree + 2 ≤ k :=
  degree_add_two_le_polyFwd_sub_pderiv hp

/-- **[BDeSSV09b, Lemma 5], p. 66**: `Δⱼ⁻ − ∂ⱼ` turns a homogeneous polynomial of degree `k`
into a polynomial of degree at most `k − 2`. -/
theorem lemma_5_backward {m : ℕ} {R : Type*} [CommRing R] {j : Fin m}
    {p : MvPolynomial (Fin m) R} {k : ℕ} (hp : p.IsHomogeneous k) :
    ∀ d ∈ (polyBwd j p - MvPolynomial.pderiv j p).support, d.degree + 2 ≤ k :=
  degree_add_two_le_polyBwd_sub_pderiv hp

/-- **[BDeSSV09b, §6], p. 66**: `∂` on polynomials is the discrete Dirac operator on `ℤᵐ`. -/
theorem section_6_dirac {m : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (ep em : Fin m → A) (Q : AlgPoly K A m) :
    algPolyEval (discreteDiracPoly ep em Q) = discreteDirac ep em (algPolyEval Q) :=
  algPolyEval_discreteDiracPoly ep em Q

/-- **[BDeSSV09b, §6], p. 66**: a polynomial is discrete monogenic iff `∂` kills it. -/
theorem section_6_monogenic {m : ℕ} {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (ep em : Fin m → A) (Q : AlgPoly K A m) :
    IsDiscreteMonogenicPoly ep em Q ↔ discreteDiracPoly ep em Q = 0 :=
  isDiscreteMonogenicPoly_iff ep em Q

/-- **[BDeSSV09b, Corollary 2], p. 66**: `∂ − ∂ₓ` turns a polynomial of degree `N` into one of
degree at most `N − 2`: its components of degree `n` vanish for `N < n + 2`. -/
theorem corollary_2 {m : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A] (ep em : Fin m → A)
    {Q : AlgPoly K A m} {N n : ℕ} (hQ : IsAlgPolyDegLE Q N) (hn : N < n + 2) :
    polyComp n (discreteDiracRem ep em Q) = 0 :=
  polyComp_discreteDiracRem_eq_zero ep em hQ hn

/-- **[BDeSSV09b, Corollary 2], p. 66**: `∂ − ∂ₓ` is `discreteDiracRem`. -/
theorem corollary_2_eq {m : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (ep em : Fin m → A) (Q : AlgPoly K A m) :
    discreteDiracPoly ep em Q = vecDirac (fun j => ep j + em j) Q + discreteDiracRem ep em Q :=
  discreteDiracPoly_eq ep em Q

/-- **[BDeSSV09b, Corollary 3], p. 66**: a homogeneous polynomial of degree `k` is monogenic iff
`∂` turns it into a polynomial of degree at most `k − 2`. -/
theorem corollary_3 {m : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A] (ep em : Fin m → A)
    {k : ℕ} {Q : AlgPoly K A m} (hQ : Q ∈ homogSubmodule K A m k) :
    vecDirac (fun j => ep j + em j) Q = 0 ↔
      ∀ n, k < n + 2 → polyComp n (discreteDiracPoly ep em Q) = 0 :=
  vecDirac_eq_zero_iff ep em hQ

/-- **[BDeSSV09b, Proposition 1], pp. 66–67**: the homogeneous part `Pₖ` of a discrete monogenic
`Lₖ` of degree at most `k` is an inner spherical monogenic. -/
theorem proposition_1 {m : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (ep em : Fin m → A) {k : ℕ} {L : AlgPoly K A m} (hL : IsAlgPolyDegLE L k)
    (h0 : discreteDiracPoly ep em L = 0) : vecDirac (fun j => ep j + em j) (polyComp k L) = 0 :=
  vecDirac_polyComp_eq_zero ep em hL h0

/-- **[BDeSSV09b, Corollary 4], p. 67**: a homogeneous discrete monogenic polynomial is an inner
spherical monogenic. -/
theorem corollary_4 {m : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A] (ep em : Fin m → A)
    {k : ℕ} {Q : AlgPoly K A m} (hQ : Q ∈ homogSubmodule K A m k)
    (h0 : discreteDiracPoly ep em Q = 0) : vecDirac (fun j => ep j + em j) Q = 0 :=
  vecDirac_eq_zero_of_discrete ep em hQ h0

/-- **[BDeSSV09b, §6], p. 67**: the converse of Corollary 4 is not true. -/
theorem section_6_converse {K : Type*} [Field K] [CharZero K] (g : K) :
    ∃ P ∈ homogSubmodule K (CliffordAlgebra (fbForm (m := 2) g)) 2 2,
      vecDirac (fun j => fbPlus g j + fbMinus g j) P = 0 ∧
        ¬ IsDiscreteMonogenicPoly (fbPlus g) (fbMinus g) P :=
  exists_monogenic_not_discrete g

/-- **[BDeSSV09b, Proposition 2], p. 67**: an inner spherical monogenic `Pₖ` has a unique
`Rₖ₋₂` of degree at most `k − 2` with `Pₖ − xRₖ₋₂` discrete monogenic. -/
theorem proposition_2 {m : ℕ} {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    {g : K} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (hm : 0 < m) {k : ℕ}
    {P : AlgPoly K A m} (hP : P ∈ homogSubmodule K A m k)
    (hDP : vecDirac (fun j => ep j + em j) P = 0) :
    ∃! R : AlgPoly K A m, IsAlgPolyDegLT R (k - 1) ∧
      discreteDiracPoly ep em (P - vecPos (fun j => ep j + em j) R) = 0 :=
  exists_unique_completion h hm hP hDP

/-- **[BDeSSV09b, Theorem 4], p. 67**: a discrete monogenic `Lₖ` of degree at most `k` is
uniquely `Qₖ + Lₖ₋₁`, `Qₖ = Pₖ − xRₖ₋₂` with `Pₖ` an inner spherical monogenic, `Lₖ₋₁`
discrete monogenic of degree at most `k − 1`. -/
theorem theorem_4 {m : ℕ} {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    {g : K} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (hm : 0 < m) {k : ℕ}
    {L : AlgPoly K A m} (hL : IsAlgPolyDegLT L (k + 1)) (h0 : discreteDiracPoly ep em L = 0) :
    ∃! Q : AlgPoly K A m, IsInnerSphericalDiscrete ep em k Q ∧ IsAlgPolyDegLT (L - Q) k ∧
      discreteDiracPoly ep em (L - Q) = 0 :=
  exists_unique_decomposition h hm hL h0

/-- **[BDeSSV09b, Definition 4], p. 67**: the inner spherical discrete monogenics of degree
`k`. -/
theorem definition_4 {m : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (ep em : Fin m → A) (k : ℕ) (Q : AlgPoly K A m) :
    IsInnerSphericalDiscrete ep em k Q ↔ ∃ P R : AlgPoly K A m, P ∈ homogSubmodule K A m k ∧
      vecDirac (fun j => ep j + em j) P = 0 ∧ IsAlgPolyDegLT R (k - 1) ∧
      Q = P - vecPos (fun j => ep j + em j) R ∧ discreteDiracPoly ep em Q = 0 :=
  isInnerSphericalDiscrete_iff ep em k Q

/-- **[BDeSSV09b, Corollary 5], p. 67**: a discrete monogenic `Lₖ` of degree at most `k` is
`Qₖ + Qₖ₋₁ + ⋯ + Q₀` with inner spherical discrete monogenics `Qⱼ` of degree `j`. -/
theorem corollary_5 {m : ℕ} {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    {g : K} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (hm : 0 < m) (k : ℕ) :
    ∀ L : AlgPoly K A m, IsAlgPolyDegLT L (k + 1) → discreteDiracPoly ep em L = 0 →
      ∃ Q : ℕ → AlgPoly K A m, (∀ j ≤ k, IsInnerSphericalDiscrete ep em j (Q j)) ∧
        L = ∑ j ∈ Finset.range (k + 1), Q j :=
  exists_sum h hm k

/-- **[BDeSSV09b, Corollary 5], p. 67**: the `Qⱼ` are unique. -/
theorem corollary_5_unique {m : ℕ} {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    {g : K} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (hm : 0 < m) (k : ℕ) :
    ∀ Q Q' : ℕ → AlgPoly K A m, (∀ j ≤ k, IsInnerSphericalDiscrete ep em j (Q j)) →
      (∀ j ≤ k, IsInnerSphericalDiscrete ep em j (Q' j)) →
      ∑ j ∈ Finset.range (k + 1), Q j = ∑ j ∈ Finset.range (k + 1), Q' j →
      ∀ j ≤ k, Q j = Q' j :=
  sum_unique h hm k

/-! ## §7: A model for the forward and backward basis vectors ([BDeSSV09b, §7], pp. 68–70) -/

/-- **[BDeSSV09b, §7], p. 68**: `eⱼ⁺ = ½(eⱼ + Bⱼ)` and `eⱼ⁻ = ½(eⱼ − Bⱼ)`. -/
theorem section_7_curvature {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A)
    (j : Fin m) :
    (2⁻¹ : ℂ) • ((ep j + em j) + (ep j - em j)) = ep j ∧
      (2⁻¹ : ℂ) • ((ep j + em j) - (ep j - em j)) = em j :=
  half_sum_add_curv ep em j

/-- **[BDeSSV09b, (10)], p. 68**: `Bⱼ² = 1`. -/
theorem equation_10_sq {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (j : Fin m) :
    (ep j - em j) * (ep j - em j) = 1 :=
  h.curv_mul_self j

/-- **[BDeSSV09b, (10)–(11)], p. 68**: `{eₖ, Bⱼ} = 0` for all `j`, `k`. -/
theorem equation_10_11_orthogonal {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (j k : Fin m) :
    (ep j + em j) * (ep k - em k) + (ep k - em k) * (ep j + em j) = 0 :=
  h.sum_curv_anticomm j k

/-- **[BDeSSV09b, (11)], p. 68**: `{Bₖ, Bⱼ} = −8g`, `j ≠ k`. -/
theorem equation_11 {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) {j k : Fin m} (hjk : j ≠ k) :
    (ep j - em j) * (ep k - em k) + (ep k - em k) * (ep j - em j) = algebraMap R A (-8 * g) :=
  h.curv_anticomm hjk

/-- **[BDeSSV09b, §7], p. 68**: `εₗ² = (ie_{m+l})² = +1`. -/
theorem section_7_epsilon {m : ℕ} (l : Fin m) : epsilonVec l * epsilonVec l = 1 :=
  epsilonVec_mul_self l

/-- **[BDeSSV09b, §7], p. 68**: the Clifford dot product of two curvature vectors
`Bⱼ = ∑ₗ bⱼ⁽ˡ⁾εₗ` is their Euclidean inner product: `{Bⱼ, Bₖ} = 2⟨bⱼ, bₖ⟩`. -/
theorem section_7_dot {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)) (j k : Fin m) :
    curvVec b j * curvVec b k + curvVec b k * curvVec b j =
      algebraMap ℂ _ (2 * (inner ℝ (b j) (b k) : ℂ)) :=
  curvVec_anticomm b j k

/-- **[BDeSSV09b, §7], p. 68**: for unit `bⱼ` with `⟨bⱼ, bₖ⟩ = −4g`, `eⱼ^± = ½(eⱼ ± Bⱼ)` satisfy
the relations of §2. -/
theorem section_7_model {m : ℕ} {b : Fin m → EuclideanSpace ℝ (Fin m)} {g : ℝ}
    (h1 : ∀ j, ‖b j‖ = 1) (h2 : ∀ j k, j ≠ k → inner ℝ (b j) (b k) = -4 * g) :
    IsForwardBackwardBasis (g : ℂ) (curvPlus b) (curvMinus b) :=
  isForwardBackwardBasis_curv h1 h2

/-- **[BDeSSV09b, §7], p. 68**: in the model, `eⱼ⁺ + eⱼ⁻ = eⱼ`. -/
theorem section_7_sum {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    curvPlus b j + curvMinus b j = wittGen 0 j :=
  curvPlus_add_curvMinus b j

/-- **[BDeSSV09b, §7], p. 68**: the umbrella needs `−1/4 ≤ g ≤ 1/(4(m − 1))`. -/
theorem section_7_umbrella_bounds {m : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hm : 2 ≤ m) {g : ℝ} (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g) :
    -1 / 4 ≤ g ∧ 4 * ((m : ℝ) - 1) * g ≤ 1 :=
  umbrella_bounds hm B h1 h2

/-- **[BDeSSV09b, §7], p. 68**: for `−1/4 ≤ g ≤ 1/(4(m − 1))` the umbrella exists. -/
theorem section_7_umbrella {m : ℕ} (hm : 0 < m) {g : ℝ} (hg1 : -1 / 4 ≤ g)
    (hg2 : 4 * ((m : ℝ) - 1) * g ≤ 1) :
    ∃ B : Fin m → EuclideanSpace ℝ (Fin m), (∀ j, ‖B j‖ = 1) ∧
      ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g :=
  exists_umbrella hm hg1 hg2

/-- **[BDeSSV09b, §7], p. 68**: a feasible model for `−1/4 ≤ g ≤ 1/(4(m − 1))`. -/
theorem section_7_feasible {m : ℕ} (hm : 0 < m) {g : ℝ} (hg1 : -1 / 4 ≤ g)
    (hg2 : 4 * ((m : ℝ) - 1) * g ≤ 1) :
    ∃ b : Fin m → EuclideanSpace ℝ (Fin m), (∀ j, ‖b j‖ = 1) ∧
      (∀ j k, j ≠ k → inner ℝ (b j) (b k) = -4 * g) ∧
        IsForwardBackwardBasis (g : ℂ) (curvPlus b) (curvMinus b) :=
  exists_curvModel hm hg1 hg2

/-- **[BDeSSV09b, §7], p. 68**: the curvature vectors contain the angle `α`, `cos α = −4g`. -/
theorem section_7_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g : ℝ}
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = -4 * g) :
    InnerProductGeometry.angle x y = Real.arccos (-4 * g) :=
  angle_umbrella hx hy hxy

/-- **[BDeSSV09b, §7], p. 68**: for `g = 0`, `α = π/2`. -/
theorem section_7_angle_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = -4 * 0) :
    InnerProductGeometry.angle x y = π / 2 :=
  angle_umbrella_zero hx hy hxy

/-- **[BDeSSV09b, §7], p. 69**: the entries of `M̃` are the dot products of
`(e₁, …, eₘ, B₁, …, Bₘ)`. -/
theorem section_7_metric_tensor {m : ℕ} {F A : Type*} [Field F] [Ring A] [Algebra F A] {g : F}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (a b : Fin m ⊕ Fin m) :
    Sum.elim (ep + em) (ep - em) a * Sum.elim (ep + em) (ep - em) b +
        Sum.elim (ep + em) (ep - em) b * Sum.elim (ep + em) (ep - em) a =
      algebraMap F A (2 * curvMetric m g a b) :=
  anticomm_eq_curvMetric h a b

/-- **[BDeSSV09b, §7], p. 69**: `det M̃ = (−1)ᵐ(1 + 4g)ᵐ⁻¹(1 − 4(m − 1)g)`. -/
theorem section_7_det {m : ℕ} {F : Type*} [Field F] (hm : 0 < m) (g : F) :
    (curvMetric m g).det = (-1) ^ m * (1 + 4 * g) ^ (m - 1) * (1 - 4 * ((m : F) - 1) * g) :=
  det_curvMetric hm g

/-- **[BDeSSV09b, §7], p. 69**: for `g = −1/4`, `rank M̃ = m + 1`. -/
theorem section_7_rank_quarter {m : ℕ} {F : Type*} [Field F] [CharZero F] (hm : 0 < m) :
    (curvMetric m (-1 / 4 : F)).rank = m + 1 :=
  rank_curvMetric_quarter hm

/-- **[BDeSSV09b, §7], p. 69**: for `g = 1/(4(m − 1))`, `rank M̃ = 2m − 1`. -/
theorem section_7_rank_critical {m : ℕ} {F : Type*} [Field F] [CharZero F] (hm : 2 ≤ m) :
    (curvMetric m (1 / (4 * ((m : F) - 1)))).rank = 2 * m - 1 :=
  rank_curvMetric_critical hm

/-- **[BDeSSV09b, §7], p. 69**: for `g = −1/4` the umbrella closes: the curvature vectors
coincide. -/
theorem section_7_closed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = -4 * (-1 / 4)) : x = y :=
  umbrella_eq_of_quarter hx hy hxy

/-- **[BDeSSV09b, §7], p. 69**: for `g = −1/4` the curvature vectors span a line. -/
theorem section_7_line {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hm : 0 < m) (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * (-1 / 4)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range B)) = 1 :=
  finrank_span_umbrella_quarter hm B h1 h2

/-- **[BDeSSV09b, §7], p. 69**: for `g = 1/(4(m − 1))` the curvature vectors sum to zero. -/
theorem section_7_hyperplane {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hm : 2 ≤ m) (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * (1 / (4 * ((m : ℝ) - 1)))) :
    ∑ j, B j = 0 :=
  sum_umbrella_eq_zero hm B h1 h2

/-- **[BDeSSV09b, §7], p. 69**: for `g = 1/(4(m − 1))` the curvature vectors span an
`(m − 1)`-dimensional space. -/
theorem section_7_span {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hm : 2 ≤ m) (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * (1 / (4 * ((m : ℝ) - 1)))) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range B)) = m - 1 :=
  finrank_span_umbrella hm B h1 h2

/-- **[BDeSSV09b, §7], p. 69**: for `m = 3` and `g = 1/(4(m − 1))` the angle is `2π/3`. -/
theorem section_7_angle_three {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℝ x y = -4 * (1 / (4 * ((3 : ℕ) - 1 : ℝ)))) :
    InnerProductGeometry.angle x y = 2 * π / 3 :=
  angle_umbrella_critical_three hx hy hxy

/-- **[BDeSSV09b, Remark 1], p. 69**: `G(ξ) = ∑ⱼ (1 − cos ξⱼ)Bⱼ + i sin ξⱼ eⱼ`. -/
theorem remark_1_symbol {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A)
    (ξ : Fin m → ℝ) :
    frequencySymbol ep em ξ = ∑ j, (((1 - Real.cos (ξ j) : ℝ) : ℂ) • (ep j - em j) +
      (Complex.I * Real.sin (ξ j)) • (ep j + em j)) :=
  frequencySymbol_eq_curvature ep em ξ

/-- **[BDeSSV09b, Remark 1], p. 69**:
`G(ξ)² = 4∑ⱼ sin²(ξⱼ/2) − 32g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2)`. -/
theorem remark_1_sq {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {g : ℝ} {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) (ξ : Fin m → ℝ) :
    frequencySymbol ep em ξ * frequencySymbol ep em ξ =
      algebraMap ℂ A ((4 * gridSymbolDenom g ξ : ℝ) : ℂ) :=
  frequencySymbol_mul_self h ξ

/-- **[BDeSSV09b, Remark 1], p. 70**: `Ê(ξ) = ¼ ∑ⱼ ((1 − cos ξⱼ)Bⱼ + i sin ξⱼ eⱼ) /
(∑ⱼ sin²(ξⱼ/2) − 8g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2))`. -/
theorem remark_1_inverse {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A)
    (g : ℝ) (ξ : Fin m → ℝ) :
    symbolInverse ep em g ξ = ((1 / 4 : ℂ) * ((gridSymbolDenom g ξ : ℝ) : ℂ)⁻¹) •
      ∑ j, (((1 - Real.cos (ξ j) : ℝ) : ℂ) • (ep j - em j) +
        (Complex.I * Real.sin (ξ j)) • (ep j + em j)) :=
  symbolInverse_eq ep em g ξ

/-- **[BDeSSV09b, Remark 1], p. 70**: in the model the denominator of `Ê(ξ)` is zero exactly
when `G(ξ) = 0`. -/
theorem remark_1_denominator {m : ℕ} {b : Fin m → EuclideanSpace ℝ (Fin m)} {g : ℝ}
    (h1 : ∀ j, ‖b j‖ = 1) (h2 : ∀ j k, j ≠ k → inner ℝ (b j) (b k) = -4 * g) (ξ : Fin m → ℝ) :
    gridSymbolDenom g ξ = 0 ↔ frequencySymbol (curvPlus b) (curvMinus b) ξ = 0 :=
  gridSymbolDenom_eq_zero_iff h1 h2 ξ

/-! ## Errata: the printed forms that fail -/

/-- **[BDeSSV09b, Lemma 2], p. 64**, as printed: `∫ fΔⱼ^±[g] = −∫ Δⱼ^±[f]g`; false for `m = 1`,
`f = g = δ` (the erratum of [BDeSSV09, Lemma 4.2] recurs). -/
theorem lemma_2_printed :
    ¬ ∀ f g : (Fin 1 → ℤ) → ℝ, (support f).Finite ∨ (support g).Finite →
      ∑ᶠ x, f x * gridFwd 0 g x = -∑ᶠ x, gridFwd 0 f x * g x :=
  not_finsum_mul_gridFwd_printed

/-- **[BDeSSV09b, (9)], p. 66**, as printed: `Ê = G/G²` "wherever `G(ξ) ≠ 0`"; false for `m = 2`,
`g = 1/2`, `ξ = (π/2, π/2)` (the erratum of [BDeSSV09, (4.6)] recurs). -/
theorem equation_9_printed :
    ¬ ∀ ξ : Fin 2 → ℝ,
      frequencySymbol (fbPlus (((1 / 2 : ℝ)) : ℂ)) (fbMinus ((1 / 2 : ℝ) : ℂ)) ξ ≠ 0 →
        ∃ X, X * frequencySymbol (fbPlus (((1 / 2 : ℝ)) : ℂ)) (fbMinus ((1 / 2 : ℝ) : ℂ)) ξ =
          1 :=
  not_forall_exists_mul_eq_one_printed

/-- **[BDeSSV09b, §7], p. 68**, as printed: the umbrella exists for `g ∈ ]−1/4, 1/4]`,
`g ≠ 1/(4(m − 1))`; false for `m = 3`, `g = 1/4` (the erratum of [BDeSSV09, §2, p. 5]
recurs). -/
theorem section_7_umbrella_printed :
    ¬ ∀ g : ℝ, -1 / 4 < g → g ≤ 1 / 4 → g ≠ 1 / (4 * ((3 : ℕ) - 1 : ℝ)) →
      ∃ B : Fin 3 → EuclideanSpace ℝ (Fin 3), (∀ j, ‖B j‖ = 1) ∧
        ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g :=
  not_umbrella_printed

end CliffordAnalysis.BDeSSV09b

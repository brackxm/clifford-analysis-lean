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
# The comparator challenge: [BDeSSV09]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2009DiscreteFunctionTheory.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Function Set MeasureTheory

open scoped Real

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSSV09

/-! ## §1: Elements of continuous Clifford analysis ([BDeSSV09, §1], pp. 1–2) -/

/-- **[BDeSSV09, §1], p. 1**: the products `e_A` form a basis of `ℝ_{0,m}`. -/
theorem section_1_basis (m : ℕ) (A : Finset (Fin m)) :
    euclideanCliffordBasis m A = euclideanCliffordMonomial m A := sorry

/-- **[BDeSSV09, §1], p. 2**: `x • y = −∑ⱼ xⱼyⱼ = ½(xy + yx)`. -/
theorem section_1_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y +
      CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) := sorry

/-- **[BDeSSV09, §1], p. 2**: `x ∧ y = ∑_{i<j} eᵢⱼ(xᵢyⱼ − xⱼyᵢ) = ½(xy − yx)`. -/
theorem section_1_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) := sorry

/-- **[BDeSSV09, §1], p. 2**: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_1_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) := sorry

/-- **[BDeSSV09, §1], p. 2**: for a vector, `x̄ = −x`. -/
theorem section_1_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x := sorry

/-- **[BDeSSV09, §1], p. 2**: the Dirac operator factorizes the Laplacian, `Δ = −∂ₓ²`. -/
theorem section_1_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f := sorry

/-- **[BDeSSV09, §1], p. 2**: monogenicity refines harmonicity. -/
theorem section_1_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω := sorry

/-- **[BDeSSV09, §1], p. 2**: `∂ₓ` is invariant under `Spin(m)`. -/
theorem section_1_spin {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothSpinAction s f) = smoothSpinAction s (smoothDirac f) := sorry

/-! ## §2: Definition of a discrete Dirac operator ([BDeSSV09, §2], pp. 3–5) -/

/-- **[BDeSSV09, §2], p. 3**: `Δⱼ⁺[f](x) = f(x + eⱼ) − f(x)`. -/
theorem section_2_forward {m : ℕ} {M : Type*} [AddCommGroup M] (j : Fin m)
    (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : gridFwd j f x = f (x + gridUnit j) - f x := sorry

/-- **[BDeSSV09, §2], p. 3**: `Δⱼ⁻[f](x) = f(x) − f(x − eⱼ)`. -/
theorem section_2_backward {m : ℕ} {M : Type*} [AddCommGroup M] (j : Fin m)
    (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : gridBwd j f x = f x - f (x - gridUnit j) := sorry

/-- **[BDeSSV09, §2], p. 3**:
`Δ*[f] = ∑ⱼ (Δⱼ⁺[f] − Δⱼ⁻[f]) = ∑ⱼ (f(x + eⱼ) + f(x − eⱼ)) − 2mf(x)`. -/
theorem section_2_star {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : gridStarLaplacian f x = ∑ j, (gridFwd j f x - gridBwd j f x) := sorry

/-- **[BDeSSV09, §2], p. 3**: `Δ* = ∑ⱼ Δⱼ⁺Δⱼ⁻`. -/
theorem section_2_star_fwd_bwd {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : gridStarLaplacian f x = ∑ j, gridFwd j (gridBwd j f) x := sorry

/-- **[BDeSSV09, §2], p. 3**: `Δ* = ∑ⱼ Δⱼ⁻Δⱼ⁺`. -/
theorem section_2_star_bwd_fwd {m : ℕ} {M : Type*} [AddCommGroup M] (f : (Fin m → ℤ) → M)
    (x : Fin m → ℤ) : gridStarLaplacian f x = ∑ j, gridBwd j (gridFwd j f) x := sorry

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
      ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g) := sorry

/-- **[BDeSSV09, Definition 2.4], p. 4**: `∂ = ∂⁺ + ∂⁻ = ∑ⱼ eⱼ⁺Δⱼ⁺ + eⱼ⁻Δⱼ⁻`. -/
theorem definition_2_4 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) :
    discreteDirac ep em f x = ∑ j, (ep j * gridFwd j f x + em j * gridBwd j f x) := sorry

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
          (gridBwd j (gridFwd k f) x - gridBwd j (gridBwd k f) x)) := sorry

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
      algebraMap R A (-l) := sorry

/-- **[BDeSSV09, §2], p. 4**: the relations `(eⱼ^±)² = 0`, `eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = −1`,
`eⱼ^±eₖ^± + eₖ^±eⱼ^± = −2g`, `eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = 2g` are realized. -/
theorem section_2_model {m : ℕ} {R : Type*} [CommRing R] (g : R) :
    IsForwardBackwardBasis g (fbPlus (m := m) g) (fbMinus g) := sorry

/-- **[BDeSSV09, §2], p. 4**: the metric is non-degenerate iff `g ≠ −1/4` and
`g ≠ 1/(4(m − 1))`. -/
theorem section_2_nondegenerate {m : ℕ} (hm : 2 ≤ m) (g : ℝ) :
    (∀ v, (∀ w, QuadraticMap.polar (fbForm (m := m) g) v w = 0) → v = 0) ↔
      g ≠ -1 / 4 ∧ g ≠ 1 / (4 * ((m : ℝ) - 1)) := sorry

/-- **[BDeSSV09, (2.1)], p. 4**: `∂² = (4(m − 1)g − 1)Δ* − 2g ∑_{j<k} Δ̃ⱼₖ`. -/
theorem equation_2_1 {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      (4 * ((m : R) - 1) * g - 1) • gridStarLaplacian f x -
        (2 * g) • ∑ j, ∑ k ∈ Finset.Ioi j, gridCrossLaplacian j k f x := sorry

/-- **[BDeSSV09, §2], p. 4**: for `g = 0`, `∂² = −Δ*`. -/
theorem section_2_star_factorization {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ep em : Fin m → A} (h : IsForwardBackwardBasis (0 : R) ep em) (f : (Fin m → ℤ) → A)
    (x : Fin m → ℤ) : discreteDirac ep em (discreteDirac ep em f) x = -gridStarLaplacian f x := sorry

/-- **[BDeSSV09, §2], p. 4**: for `g = 0`, the Witt basis of `ℂ_{2m}` is a model. -/
theorem section_2_witt {m : ℕ} :
    IsForwardBackwardBasis (0 : ℂ) (wittPlus (m := m)) wittMinus := sorry

/-- **[BDeSSV09, §2], p. 5**: `Bⱼ² = 1`. -/
theorem section_2_curvature_sq {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (j : Fin m) :
    (ep j - em j) * (ep j - em j) = 1 := sorry

/-- **[BDeSSV09, §2], p. 5**: `{eⱼ, Bₖ} = 0` for all `j`, `k`. -/
theorem section_2_curvature_orthogonal {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) (j k : Fin m) :
    (ep j + em j) * (ep k - em k) + (ep k - em k) * (ep j + em j) = 0 := sorry

/-- **[BDeSSV09, §2], p. 5**: `{Bₖ, Bⱼ} = −8g`, `j ≠ k`. -/
theorem section_2_curvature_anticomm {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em) {j k : Fin m}
    (hjk : j ≠ k) :
    (ep j - em j) * (ep k - em k) + (ep k - em k) * (ep j - em j) = algebraMap R A (-8 * g) := sorry

/-- **[BDeSSV09, §2], pp. 4–5**: `eⱼ^± = ½(eⱼ ± Bⱼ)`, so that `eⱼ⁺ + eⱼ⁻ = eⱼ`. -/
theorem section_2_curvature_model {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A)
    (j : Fin m) :
    (2⁻¹ : ℂ) • ((ep j + em j) + (ep j - em j)) = ep j ∧
      (2⁻¹ : ℂ) • ((ep j + em j) - (ep j - em j)) = em j := sorry

/-- **[BDeSSV09, §2], p. 5**: the curvature vectors as an umbrella of unit vectors with
`cos α = −4g` exist only for `−1/4 ≤ g ≤ 1/(4(m − 1))` (`4(m − 1)g ≤ 1`). -/
theorem section_2_umbrella {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hm : 2 ≤ m) {g : ℝ} (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g) :
    -1 / 4 ≤ g ∧ 4 * ((m : ℝ) - 1) * g ≤ 1 := sorry

/-! ## §3: Discrete monogenic functions ([BDeSSV09, §3], pp. 5–7) -/

/-- **[BDeSSV09, §3], p. 5**: a set of `ℤᵐ` is bounded iff finite. -/
theorem section_3_bounded {m : ℕ} {B : Set (Fin m → ℤ)} : Bornology.IsBounded B ↔ B.Finite := sorry

/-- **[BDeSSV09, §3], p. 5**: `ψ_B∂̌ = ∑ⱼ eⱼ⁺Δⱼ⁻[ψ_B] + ∑ⱼ eⱼ⁻Δⱼ⁺[ψ_B]`. -/
theorem section_3_oriented_boundary {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    (B : Set (Fin m → ℤ)) :
    orientedBoundary ep em B = discreteDiracCheck ep em (B.indicator 1) := sorry

/-- **[BDeSSV09, §3], p. 5**: `supp(ψ_B∂̌)` consists of the vertices whose `ℤᵐ` neighbourhood
contains points of `B` and of `co(B)`. -/
theorem section_3_support {m : ℕ} {A : Type*} [Ring A] {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) :
    x ∈ support (orientedBoundary ep em B) ↔
      (gridStar x ∩ B).Nonempty ∧ (gridStar x \ B).Nonempty := sorry

/-- **[BDeSSV09, §3], p. 5**: `supp(ψ_B∂̌)` contains points not in `B`. -/
theorem section_3_outside {m : ℕ} {A : Type*} [Ring A] {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (hm : 0 < m) {B : Set (Fin m → ℤ)}
    (hB : Bornology.IsBounded B) (hne : B.Nonempty) :
    ∃ x ∉ B, x ∈ support (orientedBoundary ep em B) := sorry

/-- **[BDeSSV09, §3], p. 5**: the interior of `B` consists of the points of `B` whose `ℤᵐ`
neighbourhood lies in `B`. -/
theorem section_3_interior {m : ℕ} {A : Type*} [Ring A] {ep em : Fin m → A}
    (hli : LinearIndependent ℤ (Sum.elim ep em)) (B : Set (Fin m → ℤ)) (x : Fin m → ℤ) :
    x ∈ gridInterior ep em B ↔ x ∈ B ∧ gridStar x ⊆ B := sorry

/-- **[BDeSSV09, §3], p. 5**: the exterior of `B` is the interior of `co(B)`. -/
theorem section_3_exterior {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    (B : Set (Fin m → ℤ)) : gridExterior ep em B = gridInterior ep em Bᶜ := sorry

/-- **[BDeSSV09, §3], p. 6**: `ℤᵐ` is partitioned into the interior, the exterior and
`supp(ψ_B∂̌)`. -/
theorem section_3_partition {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    (B : Set (Fin m → ℤ)) :
    gridInterior ep em B ∪ gridExterior ep em B ∪ support (orientedBoundary ep em B) = univ ∧
      Disjoint (gridInterior ep em B) (gridExterior ep em B) ∧
      Disjoint (gridInterior ep em B) (support (orientedBoundary ep em B)) ∧
      Disjoint (gridExterior ep em B) (support (orientedBoundary ep em B)) := sorry

/-- **[BDeSSV09, Definition 3.1], p. 6**: discrete (left) monogenicity in `B`. -/
theorem definition_3_1 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (B : Set (Fin m → ℤ))
    (f : (Fin m → ℤ) → A) :
    IsDiscreteMonogenicOn ep em B f ↔ ∀ x ∈ B, discreteDirac ep em f x = 0 := sorry

/-- **[BDeSSV09, Example 3.2], p. 7**: `p*` is discrete monogenic in all of `ℤ²`. -/
theorem example_3_2 {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin 2 → A} (h : IsForwardBackwardBasis g ep em) :
    IsDiscreteMonogenicOn ep em univ (examplePolynomial ep em) := sorry

/-- **[BDeSSV09, Example 3.2], p. 7**: `∂ₓ[p] = 2e₁e₁⁺ + (−2)e₂e₂⁺ + 2e₁e₁⁻ + (−2)e₂e₂⁻ = 0`. -/
theorem example_3_2_continuous {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin 2 → A} (h : IsForwardBackwardBasis g ep em) :
    (2 : ℤ) • ((ep 0 + em 0) * ep 0) + (-2 : ℤ) • ((ep 1 + em 1) * ep 1) +
      (2 : ℤ) • ((ep 0 + em 0) * em 0) + (-2 : ℤ) • ((ep 1 + em 1) * em 1) = 0 := sorry

/-- **[BDeSSV09, Example 3.2], p. 7**:
`∂[p*] = 2e₁⁻e₁⁺ + (−2)e₂⁻e₂⁺ + 2e₁⁺e₁⁻ + (−2)e₂⁺e₂⁻ = 0`. -/
theorem example_3_2_discrete {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {g : R}
    {ep em : Fin 2 → A} (h : IsForwardBackwardBasis g ep em) :
    (2 : ℤ) • (em 0 * ep 0) + (-2 : ℤ) • (em 1 * ep 1) + (2 : ℤ) • (ep 0 * em 0) +
      (-2 : ℤ) • (ep 1 * em 1) = 0 := sorry

/-- **[BDeSSV09, Example 3.2], p. 7**: `∂ − ∂ₓ` kills the polynomials of the first degree:
on `a + ∑ⱼ xⱼbⱼ`, `∂` acts as `∑ⱼ eⱼbⱼ`, `eⱼ = eⱼ⁺ + eⱼ⁻`. -/
theorem example_3_2_affine {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (a : A)
    (b : Fin m → A) (x : Fin m → ℤ) :
    discreteDirac ep em (fun y => a + ∑ k, y k • b k) x = ∑ j, (ep j + em j) * b j := sorry

/-! ## §4: Some function theoretic results ([BDeSSV09, §4], pp. 8–15) -/

/-- **[BDeSSV09, Lemma 4.1 (i)], p. 8**: `Δⱼ⁺[fg] = Δⱼ⁺[f]g + fΔⱼ⁺[g] + Δⱼ⁺[f]Δⱼ⁺[g]`. -/
theorem lemma_4_1_i_forward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) (f g : (Fin m → ℤ) → A) :
    gridFwd j (f * g) = gridFwd j f * g + f * gridFwd j g + gridFwd j f * gridFwd j g := sorry

/-- **[BDeSSV09, Lemma 4.1 (i)], p. 8**: `Δⱼ⁻[fg] = Δⱼ⁻[f]g + fΔⱼ⁻[g] − Δⱼ⁻[f]Δⱼ⁻[g]`. -/
theorem lemma_4_1_i_backward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) (f g : (Fin m → ℤ) → A) :
    gridBwd j (f * g) = gridBwd j f * g + f * gridBwd j g - gridBwd j f * gridBwd j g := sorry

/-- **[BDeSSV09, Lemma 4.1 (ii)], p. 8**: for scalar `f`,
`[fg]∂̌ = g(f∂̌) + f(g∂̌) + ∑ⱼ (Δⱼ⁺[f]Δⱼ⁺[g]eⱼ⁻ − Δⱼ⁻[f]Δⱼ⁻[g]eⱼ⁺)`. -/
theorem lemma_4_1_ii {m : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ep em : Fin m → A) (f : (Fin m → ℤ) → R) (g : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDiracCheckRight ep em ((fun y => algebraMap R A (f y)) * g) x =
      g x * discreteDiracCheckRight ep em (fun y => algebraMap R A (f y)) x +
        algebraMap R A (f x) * discreteDiracCheckRight ep em g x +
        ∑ j, (gridFwd j (fun y => algebraMap R A (f y)) x * gridFwd j g x * em j -
          gridBwd j (fun y => algebraMap R A (f y)) x * gridBwd j g x * ep j) := sorry

/-- **[BDeSSV09, Lemma 4.2], p. 9** (corrected): `∫ fΔⱼ⁺[g] = −∫ Δⱼ⁻[f]g` (the printed
`Δⱼ⁺[f]` is `lemma_4_2_printed`). -/
theorem lemma_4_2_forward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * gridFwd j g x = -∑ᶠ x, gridBwd j f x * g x := sorry

/-- **[BDeSSV09, Lemma 4.2], p. 9** (corrected): `∫ fΔⱼ⁻[g] = −∫ Δⱼ⁺[f]g`. -/
theorem lemma_4_2_backward {m : ℕ} {A : Type*} [Ring A] (j : Fin m) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * gridBwd j g x = -∑ᶠ x, gridFwd j f x * g x := sorry

/-- **[BDeSSV09, Lemma 4.3], p. 9** (Stokes): `∫ f(∂g) = −∫ (f∂̌)g`. -/
theorem lemma_4_3 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {f g : (Fin m → ℤ) → A}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * discreteDirac ep em g x = -∑ᶠ x, discreteDiracCheckRight ep em f x * g x := sorry

/-- **[BDeSSV09, Lemma 4.3], p. 9** (Stokes): `∫ f(∂̌g) = −∫ (f∂)g`. -/
theorem lemma_4_3_check {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    {f g : (Fin m → ℤ) → A} (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * discreteDiracCheck ep em g x = -∑ᶠ x, discreteDiracRight ep em f x * g x := sorry

/-- **[BDeSSV09, Theorem 4.4], p. 10** (Cauchy): `∫ (ψ_B∂̌)f = 0` for `f` discrete monogenic in
the bounded `B`. -/
theorem theorem_4_4 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) :
    ∑ᶠ x, orientedBoundary ep em B x * f x = 0 := sorry

/-- **[BDeSSV09, Corollary 4.5], p. 10**: `∫ ψ_B∂̌ = 0`. -/
theorem corollary_4_5 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) : ∑ᶠ x, orientedBoundary ep em B x = 0 := sorry

/-- **[BDeSSV09, (4.1)–(4.2)], p. 11**: `E(x − y)∂̌ = (E∂̌)(x − y)`, so `E∂̌ = δ` gives
`E(· − y)∂̌ = δ(· − y)`. -/
theorem equation_4_2 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) (E : (Fin m → ℤ) → A)
    (y x : Fin m → ℤ) :
    discreteDiracCheckRight ep em (fun z => E (z - y)) x =
      discreteDiracCheckRight ep em E (x - y) := sorry

/-- **[BDeSSV09, Theorem 4.6], p. 11** (Cauchy–Pompeiu, in the derived order), `y ∈ B`:
`−g(y) = ∫ ψ_B E(x − y)∂g + ∫ E(x − y)(ψ_B∂̌)g + ∫ GT(x, y)g`. -/
theorem theorem_4_6 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    (g : (Fin m → ℤ) → A) {y : Fin m → ℤ} (hy : y ∈ B) :
    -g y = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
        ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * g x +
        ∑ᶠ x, gridTension ep em B E x y * g x := sorry

/-- **[BDeSSV09, Theorem 4.6], p. 11** (Cauchy–Pompeiu, in the derived order), `y ∈ co(B)`. -/
theorem theorem_4_6_compl {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    {B : Set (Fin m → ℤ)} (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    (g : (Fin m → ℤ) → A) {y : Fin m → ℤ} (hy : y ∉ B) :
    0 = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
        ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * g x +
        ∑ᶠ x, gridTension ep em B E x y * g x := sorry

/-- **[BDeSSV09, Theorem 4.7], p. 12** (Cauchy's integral formula, in the derived order),
`y ∈ B`: `−f(y) = ∫ E(x − y)(ψ_B∂̌)f + ∫ GT(x, y)f`. -/
theorem theorem_4_7 {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A) {B : Set (Fin m → ℤ)}
    (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) {y : Fin m → ℤ}
    (hy : y ∈ B) :
    -f y = ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
      ∑ᶠ x, gridTension ep em B E x y * f x := sorry

/-- **[BDeSSV09, Theorem 4.7], p. 12** (Cauchy's integral formula, in the derived order),
`y ∈ co(B)`. -/
theorem theorem_4_7_compl {m : ℕ} {A : Type*} [Ring A] (ep em : Fin m → A)
    {B : Set (Fin m → ℤ)} (hB : B.Finite) {E : (Fin m → ℤ) → A}
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em B f) {y : Fin m → ℤ}
    (hy : y ∉ B) :
    0 = ∑ᶠ x, E (x - y) * orientedBoundary ep em B x * f x +
      ∑ᶠ x, gridTension ep em B E x y * f x := sorry

/-- **[BDeSSV09, (4.4)], p. 12**: the transform of a finitely supported `f` is continuous. -/
theorem equation_4_4_continuous {m : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) : Continuous (gridFourier f) := sorry

/-- **[BDeSSV09, (4.4)], p. 12**: the transform of a finitely supported `f` is bounded. -/
theorem equation_4_4_bounded {m : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (ξ : Fin m → ℝ) :
    ‖gridFourier f ξ‖ ≤ ∑ x ∈ hf.toFinset, ‖f x‖ := sorry

/-- **[BDeSSV09, (4.4)], p. 12**: the transform is `2π`-periodic in each `ξⱼ`. -/
theorem equation_4_4_periodic {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : (Fin m → ℤ) → M) (ξ : Fin m → ℝ) (j : Fin m) :
    gridFourier f (ξ + Pi.single j (2 * π)) = gridFourier f ξ := sorry

/-- **[BDeSSV09, Lemma 4.8 (i)], p. 12**: `𝓕[f(· + eⱼ)] = exp(iξⱼ)𝓕[f]`. -/
theorem lemma_4_8_i_plus {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (fun x => f (x + gridUnit j)) ξ =
      Complex.exp (Complex.I * ξ j) • gridFourier f ξ := sorry

/-- **[BDeSSV09, Lemma 4.8 (i)], p. 12**: `𝓕[f(· − eⱼ)] = exp(−iξⱼ)𝓕[f]`. -/
theorem lemma_4_8_i_minus {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (fun x => f (x - gridUnit j)) ξ =
      Complex.exp (-(Complex.I * ξ j)) • gridFourier f ξ := sorry

/-- **[BDeSSV09, Lemma 4.8 (ii)], p. 12**: `𝓕[Δⱼ⁺f] = −(1 − exp(iξⱼ))𝓕[f]`. -/
theorem lemma_4_8_ii_forward {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (gridFwd j f) ξ = -(1 - Complex.exp (Complex.I * ξ j)) • gridFourier f ξ := sorry

/-- **[BDeSSV09, Lemma 4.8 (ii)], p. 12**: `𝓕[Δⱼ⁻f] = (1 − exp(−iξⱼ))𝓕[f]`. -/
theorem lemma_4_8_ii_backward {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (gridBwd j f) ξ = (1 - Complex.exp (-(Complex.I * ξ j))) • gridFourier f ξ := sorry

/-- **[BDeSSV09, Lemma 4.8 (iii)], p. 12**: `𝓕[f∂̌] = 𝓕[f]G`. -/
theorem lemma_4_8_iii {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A)
    {f : (Fin m → ℤ) → A} (hf : (support f).Finite) (ξ : Fin m → ℝ) :
    gridFourier (discreteDiracCheckRight ep em f) ξ = gridFourier f ξ * frequencySymbol ep em ξ := sorry

/-- **[BDeSSV09, Lemma 4.8 (iv)], p. 12**: `𝓕[δ] = 1`. -/
theorem lemma_4_8_iv {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] (v : M)
    (ξ : Fin m → ℝ) : gridFourier (Pi.single 0 v) ξ = v := sorry

/-- **[BDeSSV09, (4.6)], p. 13**: `ÊG = GÊ = 1` for `Ê = G/G²`, where `G² ≠ 0`. -/
theorem equation_4_6 {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {g : ℝ} {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) {ξ : Fin m → ℝ} (hD : gridSymbolDenom g ξ ≠ 0) :
    symbolInverse ep em g ξ * frequencySymbol ep em ξ = 1 ∧
      frequencySymbol ep em ξ * symbolInverse ep em g ξ = 1 := sorry

/-- **[BDeSSV09, (4.6)], p. 13**: `ÊG = 1` determines `Ê`. -/
theorem equation_4_6_unique {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {g : ℝ}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis (g : ℂ) ep em) {ξ : Fin m → ℝ}
    (hD : gridSymbolDenom g ξ ≠ 0) {X : A} (hX : X * frequencySymbol ep em ξ = 1) :
    X = symbolInverse ep em g ξ := sorry

/-- **[BDeSSV09, §4], pp. 13–14**: `G(ξ) = ∑ⱼ (1 − cos ξⱼ)Bⱼ + i sin ξⱼ eⱼ`. -/
theorem section_4_symbol_curvature {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (ep em : Fin m → A) (ξ : Fin m → ℝ) :
    frequencySymbol ep em ξ = ∑ j, (((1 - Real.cos (ξ j) : ℝ) : ℂ) • (ep j - em j) +
      (Complex.I * Real.sin (ξ j)) • (ep j + em j)) := sorry

/-- **[BDeSSV09, §4], p. 14**:
`G(ξ)² = 4∑ⱼ sin²(ξⱼ/2) − 32g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2)`. -/
theorem section_4_symbol_sq {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {g : ℝ}
    {ep em : Fin m → A} (h : IsForwardBackwardBasis (g : ℂ) ep em) (ξ : Fin m → ℝ) :
    frequencySymbol ep em ξ * frequencySymbol ep em ξ =
      algebraMap ℂ A ((4 * gridSymbolDenom g ξ : ℝ) : ℂ) := sorry

/-- **[BDeSSV09, (4.7)], p. 14**: `Ê(ξ) = ¼ ∑ⱼ ((1 − cos ξⱼ)Bⱼ + i sin ξⱼ eⱼ) /
(∑ⱼ sin²(ξⱼ/2) − 8g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2))`. -/
theorem equation_4_7 {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (ep em : Fin m → A) (g : ℝ)
    (ξ : Fin m → ℝ) :
    symbolInverse ep em g ξ = ((1 / 4 : ℂ) * ((gridSymbolDenom g ξ : ℝ) : ℂ)⁻¹) •
      ∑ j, (((1 - Real.cos (ξ j) : ℝ) : ℂ) • (ep j - em j) +
        (Complex.I * Real.sin (ξ j)) • (ep j + em j)) := sorry

/-- **[BDeSSV09, §4], pp. 14–15**: the denominator of (4.7) is
`∑ⱼ (1 − 4g ∑_{k≠j} sin²(ξₖ/2)) sin²(ξⱼ/2)` (the rewritings for `m = 2`, `m = 3` and in the
proof of Proposition 4.9). -/
theorem section_4_denominator {m : ℕ} (g : ℝ) (ξ : Fin m → ℝ) :
    gridSymbolDenom g ξ = ∑ j, (1 - 4 * g * ∑ k ∈ Finset.univ.erase j,
      Real.sin (ξ k / 2) ^ 2) * Real.sin (ξ j / 2) ^ 2 := sorry

/-- **[BDeSSV09, §4], p. 14**: for `m = 2` and `g > 1/4` the denominator has zeros `ξ ≠ 0` in
`(0, 2π)²` (the second Figure 3). -/
theorem section_4_curves {g : ℝ} (hg : 1 / 4 < g) :
    ∃ ξ : Fin 2 → ℝ, (∀ j, ξ j ∈ Ioo 0 (2 * π)) ∧ ξ ≠ 0 ∧ gridSymbolDenom g ξ = 0 := sorry

/-- **[BDeSSV09, Proposition 4.9], p. 15**: for `g < 1/(4(m − 1))`, (4.7) holds for all
`ξ ≠ 0` of `[0, 2π)ᵐ`: its denominator does not vanish. -/
theorem proposition_4_9 {m : ℕ} (hm : 2 ≤ m) {g : ℝ} (hg : g < 1 / (4 * ((m : ℝ) - 1)))
    {ξ : Fin m → ℝ} (hξ : ∀ j, ξ j ∈ Ico 0 (2 * π)) (h0 : ξ ≠ 0) : gridSymbolDenom g ξ ≠ 0 := sorry

/-- **[BDeSSV09, (4.1)], p. 11**: the fundamental solution `E` of `∂̌`, `E∂̌ = δ`, built from
(4.7) by `E(x) = (2π)^{−m} ∫_{[−π,π]ᵐ} Ê(ξ)e^{i⟨ξ,x⟩} dξ`, for `m ≥ 2` and `4(m − 1)g < 1`. -/
theorem equation_4_1 {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (hm : 2 ≤ m) {g : ℝ}
    (hg : 4 * ((m : ℝ) - 1) * g < 1) {ep em : Fin m → A}
    (h : IsForwardBackwardBasis (g : ℂ) ep em) (x : Fin m → ℤ) :
    discreteDiracCheckRight ep em (discreteFundamentalSolution ep em g) x =
      (Pi.single 0 1 : (Fin m → ℤ) → A) x := sorry

/-- **[BDeSSV09, §4], p. 13**: no finitely supported `E` has `E∂̌ = δ`, so `Ê = 𝓕[E]` in the
sense of (4.4) is formal. -/
theorem section_4_no_compact_fundamental {m : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    [Nontrivial A] (ep em : Fin m → A) {E : (Fin m → ℤ) → A} (hfin : (support E).Finite)
    (hE : ∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin m → ℤ) → A) x) :
    False := sorry

/-- **[BDeSSV09, (4.7)], p. 14**: for `m = 1` the coefficient of `e₁⁺` in `Ê` is not integrable
on `[−π, π]`: the integral representation of `E` needs `m ≥ 2`. -/
theorem section_4_dimension (g : ℝ) :
    ¬ IntegrableOn (symbolFwdCoeff (m := 1) g 0) (gridTorus 1) := sorry

/-! ## Errata: the printed forms that fail -/

/-- **[BDeSSV09, §2], p. 5**, as printed: the umbrella exists for `g ∈ ]−1/4, 1/4]`,
`g ≠ 1/(4(m − 1))`; false for `m = 3`, `g = 1/4`. -/
theorem section_2_umbrella_printed :
    ¬ ∀ g : ℝ, -1 / 4 < g → g ≤ 1 / 4 → g ≠ 1 / (4 * ((3 : ℕ) - 1 : ℝ)) →
      ∃ B : Fin 3 → EuclideanSpace ℝ (Fin 3), (∀ j, ‖B j‖ = 1) ∧
        ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g := sorry

/-- **[BDeSSV09, Lemma 4.2], p. 9**, as printed: `∫ fΔⱼ^±[g] = −∫ Δⱼ^±[f]g`; false for `m = 1`,
`f = g = δ`. -/
theorem lemma_4_2_printed :
    ¬ ∀ f g : (Fin 1 → ℤ) → ℝ, (support f).Finite ∨ (support g).Finite →
      ∑ᶠ x, f x * gridFwd 0 g x = -∑ᶠ x, gridFwd 0 f x * g x := sorry

/-- **[BDeSSV09, Theorem 4.6], p. 11**, as printed, with `(ψ_B∂̌)E(x − y)`: false for `m = 1`. -/
theorem theorem_4_6_printed {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Nontrivial A]
    {g : R} {ep em : Fin 1 → A} (h : IsForwardBackwardBasis g ep em) :
    ¬ ∀ (B : Set (Fin 1 → ℤ)), B.Finite → ∀ E : (Fin 1 → ℤ) → A,
      (∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin 1 → ℤ) → A) x) →
      ∀ (g : (Fin 1 → ℤ) → A), ∀ y ∈ B,
        -g y = ∑ᶠ x, B.indicator 1 x * E (x - y) * discreteDirac ep em g x +
          ∑ᶠ x, orientedBoundary ep em B x * E (x - y) * g x +
          ∑ᶠ x, gridTension ep em B E x y * g x := sorry

/-- **[BDeSSV09, Theorem 4.7], p. 12**, as printed, with `(ψ_B∂̌)E(x − y)`: false for `m = 1`. -/
theorem theorem_4_7_printed {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Nontrivial A]
    {g : R} {ep em : Fin 1 → A} (h : IsForwardBackwardBasis g ep em) :
    ¬ ∀ (B : Set (Fin 1 → ℤ)), B.Finite → ∀ E : (Fin 1 → ℤ) → A,
      (∀ x, discreteDiracCheckRight ep em E x = (Pi.single 0 1 : (Fin 1 → ℤ) → A) x) →
      ∀ (f : (Fin 1 → ℤ) → A), IsDiscreteMonogenicOn ep em B f → ∀ y ∈ B,
        -f y = ∑ᶠ x, orientedBoundary ep em B x * E (x - y) * f x +
          ∑ᶠ x, gridTension ep em B E x y * f x := sorry

/-- **[BDeSSV09, (4.6)], p. 13**, as printed: `Ê = G/G²` solves `ÊG = 1` "wherever `G(ξ) ≠ 0`";
false for `m = 2`, `g = 1/2`, `ξ = (π/2, π/2)`. -/
theorem equation_4_6_printed :
    ¬ ∀ ξ : Fin 2 → ℝ,
      frequencySymbol (fbPlus (((1 / 2 : ℝ)) : ℂ)) (fbMinus ((1 / 2 : ℝ) : ℂ)) ξ ≠ 0 →
        ∃ X, X * frequencySymbol (fbPlus (((1 / 2 : ℝ)) : ℂ)) (fbMinus ((1 / 2 : ℝ) : ℂ)) ξ =
          1 := sorry

end CliffordAnalysis.Comparator.BDeSSV09

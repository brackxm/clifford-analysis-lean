/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Spherical.HilbertSumActions
import CliffordAnalysis.Spherical.MeanValue
import CliffordAnalysis.Scalar.Almansi
import CliffordAnalysis.Polynomial.Almansi

/-!
# The Dirichlet problem for harmonic polynomials on the unit ball

Every polynomial `p` agrees on `S^{n−1}` with a harmonic polynomial (`Spherical/Completeness.lean`).
This file proves that the harmonic polynomial is **unique**, so that the polynomial Dirichlet
problem on the unit ball — given polynomial boundary data `p|_S`, find a harmonic polynomial `h`
with `h|_S = p|_S` — is uniquely solvable, with `deg h ≤ deg p`, and identifies the solution.

## Main results

* `harmonicPolynomialSubmodule`, `scalarHarmonicPolynomialSubmodule` — the harmonic polynomials
  of all degrees, `ker Δ`.  `cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule`: the
  homogeneous components of a harmonic polynomial are harmonic
  (`cliffordHomogeneousComponent_polynomialLaplacian`, `(Δ P)_k = Δ (P_{k+2})`).
* `cliffordHomogeneousComponent_eq_sphereHarmonicComponent` — **the solution, explicitly**: if
  `H` is harmonic and `H|_S = P|_S`, the degree-`k` component of `H` is
  `sphereHarmonicComponent n k P`, the sum of the degree-`k` pieces `H_{d−2j}`, `d − 2j = k`, of the
  harmonic Fischer decompositions `P_d = ∑ⱼ |x|^{2j} H_{d−2j}` of the components of `P`; so
  `H = ∑ₖ sphereHarmonicComponent n k P` (`dirichletSolution_eq_sum`).  Route: `H = ∑ₖ H_k`
  is an expansion of `H|_S` in the `L²(σ)`-orthogonal spaces `H_k(S^{n−1})`, so `H_k|_S` is the
  orthogonal projection `S(k)(P|_S)` (`starProjection_eq_of_hasSum`), which is
  `(sphereHarmonicComponent n k P)|_S` (`cliffordSphericalHarmonicProjection_sphereRestrictL2`);
  restriction is injective on each homogeneous piece.
* `eq_of_polynomialHarmonic_of_sphereRestrict_eq`, `eq_of_scalarHarmonic_of_scalarSphereRestrict_eq`
  — **uniqueness**: two harmonic polynomials with the same restriction to `S^{n−1}` are equal.
* `exists_polynomialHarmonic_sphereRestrict_eq`, `exists_scalarHarmonic_scalarSphereRestrict_eq`
  — **existence with the degree bound**: components of `H` vanish above the degree of `P`, and
  `h.totalDegree ≤ p.totalDegree`.
* `harmonicDirichletEquiv`, `scalarHarmonicDirichletEquiv` — **restriction is a linear
  isomorphism** from the harmonic polynomials onto the restrictions of all polynomials;
  `dirichletSolution`, `scalarDirichletSolution` — the solution operator `p|_S ↦ h`, as a linear
  map on polynomials, with `scalarDirichletSolution_eq_self` on harmonic ones and the explicit
  formula `ofMvPolynomial_homogeneousComponent_scalarDirichletSolution`.
* `exists_mem_unitSphere_isMaxOn_of_scalarHarmonic`, `…_isMinOn_…` — **the maximum principle**:
  a real harmonic polynomial attains its maximum and its minimum over the closed unit ball on the
  sphere.  From the mean-value property: at an interior maximum `x₀` the average of `h` over the
  sphere of radius `1 − |x₀|` about `x₀` is `h(x₀)`, so `h ≡ h(x₀)` on that sphere, which touches
  `S^{n−1}`.

## Hypotheses

Uniqueness, and everything built on it, needs `0 < n`: for `n = 0` the sphere is empty, every
polynomial is a constant and harmonic, and restriction identifies all of them
(`not_injOn_scalarSphereRestrict_zero`).  Existence holds for every `n`.  The maximum principle
needs `0 < n`, for the sphere to be nonempty.

## Sources

Classical; not attributed to the Clifford-analysis sources, none of which states it in this form.

## What is not here

Boundary data that are not restrictions of polynomials: no Poisson kernel, no continuous data.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Set MvPolynomial

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Harmonic polynomials and their homogeneous components -/

/-- The real harmonic polynomials of all degrees, `ker Δ`. -/
def scalarHarmonicPolynomialSubmodule (n : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  LinearMap.ker (scalarLaplacian (n := n))

/-- Membership unfolding; true by `rfl`. -/
@[simp]
theorem mem_scalarHarmonicPolynomialSubmodule (p : MvPolynomial (Fin n) ℝ) :
    p ∈ scalarHarmonicPolynomialSubmodule n ↔ ScalarHarmonic p :=
  Iff.rfl

/-- The Clifford-valued harmonic polynomials of all degrees, `ker Δ`. -/
def harmonicPolynomialSubmodule (n : ℕ) : Submodule ℝ (CliffordPolynomial n) :=
  LinearMap.ker ((polynomialLaplacianLinearMap (n := n)).restrictScalars ℝ)

/-- Membership unfolding. -/
@[simp]
theorem mem_harmonicPolynomialSubmodule (P : CliffordPolynomial n) :
    P ∈ harmonicPolynomialSubmodule n ↔ PolynomialHarmonic P := by
  simp [harmonicPolynomialSubmodule, PolynomialHarmonic]

/-- The Laplacian acts on the scalar factor of a pure tensor: `Δ (a ⊗ p) = a ⊗ Δp`. -/
theorem polynomialLaplacian_tmul (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (scalarLaplacian p) := by
  rw [polynomialLaplacian_eq_sum, scalarLaplacian_apply]
  simp only [polynomialPartialDerivative_tmul]
  exact (TensorProduct.tmul_sum _ _ _).symm

/-- **Components commute with `Δ`**: `(Δ P)_k = Δ(P_{k+2})`, from the scalar
`homogeneousComponent_scalarLaplacian`. -/
theorem cliffordHomogeneousComponent_polynomialLaplacian (k : ℕ) (P : CliffordPolynomial n) :
    cliffordHomogeneousComponent k (polynomialLaplacian P) =
      polynomialLaplacian (cliffordHomogeneousComponent (k + 2) P) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      change cliffordHomogeneousComponent k (polynomialLaplacian (CliffordPolynomial.tmul a p)) =
        polynomialLaplacian (cliffordHomogeneousComponent (k + 2) (CliffordPolynomial.tmul a p))
      rw [polynomialLaplacian_tmul, cliffordHomogeneousComponent_tmul,
        cliffordHomogeneousComponent_tmul, polynomialLaplacian_tmul,
        homogeneousComponent_scalarLaplacian]
  | add P Q hP hQ =>
      rw [polynomialLaplacian_add, map_add, map_add, polynomialLaplacian_add, hP, hQ]

/-- The components of degree `0` and `1` are harmonic. -/
theorem polynomialLaplacian_cliffordHomogeneousComponent_of_lt_two {k : ℕ} (hk : k < 2)
    (P : CliffordPolynomial n) : polynomialLaplacian (cliffordHomogeneousComponent k P) = 0 := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialLaplacian (cliffordHomogeneousComponent k (CliffordPolynomial.tmul a p)) = 0
      rw [cliffordHomogeneousComponent_tmul, polynomialLaplacian_tmul,
        scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (homogeneousComponent_isHomogeneous k p) hk,
        CliffordPolynomial.tmul_zero]
  | add P Q hP hQ => rw [map_add, polynomialLaplacian_add, hP, hQ, add_zero]

/-- **Every homogeneous component of a harmonic polynomial is harmonic.** -/
theorem cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule {P : CliffordPolynomial n}
    (hP : PolynomialHarmonic P) (k : ℕ) :
    cliffordHomogeneousComponent k P ∈ homogeneousHarmonicSubmodule n k := by
  refine (mem_homogeneousHarmonicSubmodule _).2 ⟨cliffordHomogeneousComponent_mem k P, ?_⟩
  by_cases hk : k < 2
  · exact polynomialLaplacian_cliffordHomogeneousComponent_of_lt_two hk P
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [PolynomialHarmonic, ← cliffordHomogeneousComponent_polynomialLaplacian,
      show polynomialLaplacian P = 0 from hP, map_zero]

/-- The components of a Clifford polynomial vanish above some degree. -/
theorem exists_cliffordHomogeneousComponent_eq_zero (P : CliffordPolynomial n) :
    ∃ m, ∀ k, m < k → cliffordHomogeneousComponent k P = 0 := by
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent P
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 := hN (k' + 1) (by omega)
  rw [Finset.sum_range_succ, hN k' (by omega)] at h1
  simpa using h1

/-- A Clifford polynomial whose components vanish above `m` is the sum of its components of
degree `≤ m`. -/
theorem sum_range_cliffordHomogeneousComponent {m : ℕ} {P : CliffordPolynomial n}
    (hP : ∀ k, m < k → cliffordHomogeneousComponent k P = 0) :
    ∑ k ∈ Finset.range (m + 1), cliffordHomogeneousComponent k P = P := by
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent P
  conv_rhs => rw [← hN (max N m) (le_max_left _ _)]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (le_max_right N m)),
    Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
  intro k hk
  exact hP k (by simp only [Finset.mem_Ico] at hk; omega)

/-! ## The components of a harmonic solution are the harmonic Fischer parts of the data -/

/-- A polynomial whose class in `L²(σ; Cl_{0,n})` vanishes vanishes on the sphere: the class is
continuous and `σ` has full support (`sphereScalarInner_self_eq_zero_iff`). -/
theorem sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero {P : CliffordPolynomial n}
    (h : sphereRestrictL2 n P = 0) : sphereRestrict n P = 0 := by
  have h' := inner_sphereRestrictL2 P P
  rw [h, inner_zero_left] at h'
  exact (sphereScalarInner_self_eq_zero_iff (continuous_sphereCoordinates_sphereRestrict P)).1
    h'.symm

/-- **`S(k)` on a harmonic polynomial**: the projection of `H|_S` onto the Clifford-valued `H_k`
is the restriction of the degree-`k` component of `H`, since `H = ∑ₖ H_k` with `H_k` harmonic
is an orthogonal expansion.  No hypothesis on `n`. -/
theorem cliffordSphericalHarmonicProjection_sphereRestrictL2_of_polynomialHarmonic
    {H : CliffordPolynomial n} (hH : PolynomialHarmonic H) (k : ℕ) :
    cliffordSphericalHarmonicProjection n k (sphereRestrictL2 n H) =
      sphereRestrictL2 n (cliffordHomogeneousComponent k H) := by
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero H
  have hsum : HasSum (fun k => sphereRestrictL2 n (cliffordHomogeneousComponent k H))
      (sphereRestrictL2 n H) := by
    have h : HasSum (fun k => sphereRestrictL2 n (cliffordHomogeneousComponent k H))
        (∑ k ∈ Finset.range (m + 1), sphereRestrictL2 n (cliffordHomogeneousComponent k H)) :=
      hasSum_sum_of_ne_finset_zero
        fun k hk => by rw [hm k (by simp only [Finset.mem_range] at hk; omega), map_zero]
    rwa [← map_sum, sum_range_cliffordHomogeneousComponent hm] at h
  exact starProjection_eq_of_hasSum cliffordSphericalHarmonicL2_orthogonalFamily
    (fun k => Submodule.mem_map_of_mem
      (cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule hH k)) hsum k

/-- **The solution of the Dirichlet problem, degree by degree.**  If `H` is harmonic and agrees
with `P` on the sphere, the degree-`k` component of `H` is `sphereHarmonicComponent n k P`, the
degree-`k` harmonic Fischer part of `P` after folding `|x|² = 1`. -/
theorem cliffordHomogeneousComponent_eq_sphereHarmonicComponent (hn : 0 < n)
    {H P : CliffordPolynomial n} (hH : PolynomialHarmonic H)
    (h : sphereRestrict n H = sphereRestrict n P) (k : ℕ) :
    cliffordHomogeneousComponent k H = sphereHarmonicComponent n k P := by
  have hL2 : sphereRestrictL2 n (cliffordHomogeneousComponent k H) =
      sphereRestrictL2 n (sphereHarmonicComponent n k P) := by
    rw [← cliffordSphericalHarmonicProjection_sphereRestrictL2_of_polynomialHarmonic hH,
      sphereRestrictL2_eq_of_sphereRestrict_eq h,
      cliffordSphericalHarmonicProjection_sphereRestrictL2]
  refine sphereRestrict_injOn_homogeneous hn (cliffordHomogeneousComponent_mem k H)
    ((mem_homogeneousHarmonicSubmodule _).1 (sphereHarmonicComponent_mem hn k P)).1 ?_
  rw [← sub_eq_zero, ← map_sub]
  exact sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero (by rw [map_sub, hL2, sub_self])

/-! ## Uniqueness and existence, Clifford-valued -/

/-- **Uniqueness for the polynomial Dirichlet problem**: two harmonic Clifford polynomials with
the same restriction to `S^{n−1}` are equal (`0 < n`). -/
theorem eq_of_polynomialHarmonic_of_sphereRestrict_eq (hn : 0 < n) {H H' : CliffordPolynomial n}
    (hH : PolynomialHarmonic H) (hH' : PolynomialHarmonic H')
    (h : sphereRestrict n H = sphereRestrict n H') : H = H' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_cliffordHomogeneousComponent_eq_zero fun k => ?_
  rw [map_sub, cliffordHomogeneousComponent_eq_sphereHarmonicComponent hn hH h,
    cliffordHomogeneousComponent_eq_sphereHarmonicComponent hn hH' rfl, sub_self]

/-- **Existence with the degree bound**: if the components of `P` vanish above degree `m`, there
is a harmonic `H` with `H|_S = P|_S` whose components vanish above degree `m`, namely
`∑_{d ≤ m} ∑ⱼ H_{d−2j}` from the harmonic Fischer decompositions of the components `P_d`.  No
hypothesis on `n`. -/
theorem exists_polynomialHarmonic_sphereRestrict_eq {m : ℕ} {P : CliffordPolynomial n}
    (hP : ∀ k, m < k → cliffordHomogeneousComponent k P = 0) :
    ∃ H, PolynomialHarmonic H ∧ (∀ k, m < k → cliffordHomogeneousComponent k H = 0) ∧
      sphereRestrict n H = sphereRestrict n P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [PolynomialHarmonic, ← polynomialLaplacianLinearMap_apply],
      fun _ _ => map_zero _, Subsingleton.elim _ _⟩
  have hmem : ∀ d j, j ∈ Finset.range (d / 2 + 1) →
      homogeneousHarmonicFischerComponent n d j (cliffordHomogeneousComponent d P) ∈
        homogeneousHarmonicSubmodule n (d - 2 * j) := fun d j hj =>
    homogeneousHarmonicFischer_reconstruction_components hn
      (cliffordHomogeneousComponent_mem d P) j hj
  refine ⟨∑ d ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (d / 2 + 1),
      homogeneousHarmonicFischerComponent n d j (cliffordHomogeneousComponent d P), ?_, ?_, ?_⟩
  · rw [PolynomialHarmonic, ← polynomialLaplacianLinearMap_apply, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [polynomialLaplacianLinearMap_apply]
    exact ((mem_homogeneousHarmonicSubmodule _).1 (hmem d j hj)).2
  · intro k hk
    rw [map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [cliffordHomogeneousComponent_of_mem ((mem_homogeneousHarmonicSubmodule _).1
      (hmem d j hj)).1]
    exact ite_eq_right_iff.2 fun h => absurd h (by simp only [Finset.mem_range] at hd; omega)
  · conv_rhs => rw [← sum_range_cliffordHomogeneousComponent hP]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    conv_rhs => rw [homogeneousHarmonicFischer_reconstruction (d := d)
      (cliffordHomogeneousComponent d P)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (sphereRestrict_polynomialRadiusPower j _).symm

/-- **The polynomial Dirichlet problem is uniquely solvable** (`0 < n`): for every Clifford
polynomial `P` there is exactly one harmonic `H` with `H|_S = P|_S`. -/
theorem existsUnique_polynomialHarmonic_sphereRestrict_eq (hn : 0 < n) (P : CliffordPolynomial n) :
    ∃! H, PolynomialHarmonic H ∧ sphereRestrict n H = sphereRestrict n P := by
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  obtain ⟨H, hH, -, hHP⟩ := exists_polynomialHarmonic_sphereRestrict_eq hm
  exact ⟨H, ⟨hH, hHP⟩, fun H' hH' =>
    eq_of_polynomialHarmonic_of_sphereRestrict_eq hn hH'.1 hH (hH'.2.trans hHP.symm)⟩

/-- Restriction to the sphere is injective on the harmonic Clifford polynomials. -/
theorem sphereRestrict_injOn_harmonic (hn : 0 < n) :
    InjOn (sphereRestrict n) (harmonicPolynomialSubmodule n) := fun _ hH _ hH' h =>
  eq_of_polynomialHarmonic_of_sphereRestrict_eq hn
    ((mem_harmonicPolynomialSubmodule _).1 hH) ((mem_harmonicPolynomialSubmodule _).1 hH') h

/-- The restrictions of the harmonic polynomials are the restrictions of all polynomials.  No
hypothesis on `n`. -/
theorem map_harmonicPolynomialSubmodule_sphereRestrict :
    (harmonicPolynomialSubmodule n).map (sphereRestrict n) =
      LinearMap.range (sphereRestrict n) := by
  refine le_antisymm (LinearMap.map_le_range) ?_
  rintro _ ⟨P, rfl⟩
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  obtain ⟨H, hH, -, hHP⟩ := exists_polynomialHarmonic_sphereRestrict_eq hm
  exact ⟨H, (mem_harmonicPolynomialSubmodule H).2 hH, hHP⟩

/-- **The Dirichlet isomorphism**: restriction to `S^{n−1}` is a linear isomorphism from the
harmonic Clifford polynomials onto the restrictions of all Clifford polynomials (`0 < n`). -/
def harmonicDirichletEquiv (hn : 0 < n) :
    harmonicPolynomialSubmodule n ≃ₗ[ℝ] LinearMap.range (sphereRestrict n) :=
  (LinearEquiv.ofInjective _ (Set.injOn_iff_injective.1 (sphereRestrict_injOn_harmonic hn))).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_domRestrict,
      map_harmonicPolynomialSubmodule_sphereRestrict]))

/-- The isomorphism is restriction; true by `rfl`. -/
@[simp]
theorem harmonicDirichletEquiv_apply (hn : 0 < n) (H : harmonicPolynomialSubmodule n) :
    (harmonicDirichletEquiv hn H : unitSphere n → EuclideanCliffordAlgebra n) =
      sphereRestrict n H :=
  rfl

/-- **The solution operator of the polynomial Dirichlet problem**, `P ↦ H`: the harmonic
polynomial with the boundary values of `P`, as a linear map on polynomials. -/
def dirichletSolution (hn : 0 < n) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  (harmonicPolynomialSubmodule n).subtype ∘ₗ (harmonicDirichletEquiv hn).symm.toLinearMap ∘ₗ
    (sphereRestrict n).rangeRestrict

/-- The solution is harmonic. -/
theorem polynomialHarmonic_dirichletSolution (hn : 0 < n) (P : CliffordPolynomial n) :
    PolynomialHarmonic (dirichletSolution hn P) :=
  (mem_harmonicPolynomialSubmodule _).1 (Subtype.property _)

/-- The solution has the boundary values of `P`. -/
theorem sphereRestrict_dirichletSolution (hn : 0 < n) (P : CliffordPolynomial n) :
    sphereRestrict n (dirichletSolution hn P) = sphereRestrict n P := by
  exact congrArg Subtype.val
    ((harmonicDirichletEquiv hn).apply_symm_apply ((sphereRestrict n).rangeRestrict P))

/-- Any harmonic polynomial with the boundary values of `P` is the solution. -/
theorem eq_dirichletSolution (hn : 0 < n) {H P : CliffordPolynomial n} (hH : PolynomialHarmonic H)
    (h : sphereRestrict n H = sphereRestrict n P) : H = dirichletSolution hn P :=
  eq_of_polynomialHarmonic_of_sphereRestrict_eq hn hH (polynomialHarmonic_dirichletSolution hn P)
    (h.trans (sphereRestrict_dirichletSolution hn P).symm)

/-- A harmonic polynomial is its own solution. -/
theorem dirichletSolution_eq_self (hn : 0 < n) {H : CliffordPolynomial n}
    (hH : PolynomialHarmonic H) : dirichletSolution hn H = H :=
  (eq_dirichletSolution hn hH rfl).symm

/-- **The solution, explicitly**: the degree-`k` component of `dirichletSolution hn P` is the
degree-`k` harmonic Fischer part `sphereHarmonicComponent n k P` of `P`. -/
theorem cliffordHomogeneousComponent_dirichletSolution (hn : 0 < n) (P : CliffordPolynomial n)
    (k : ℕ) : cliffordHomogeneousComponent k (dirichletSolution hn P) =
      sphereHarmonicComponent n k P :=
  cliffordHomogeneousComponent_eq_sphereHarmonicComponent hn
    (polynomialHarmonic_dirichletSolution hn P) (sphereRestrict_dirichletSolution hn P) k

/-- **The degree bound and the explicit formula**: if the components of `P` vanish above degree
`m`, so do those of the solution, and `H = ∑_{k ≤ m} sphereHarmonicComponent n k P`. -/
theorem dirichletSolution_eq_sum (hn : 0 < n) {m : ℕ} {P : CliffordPolynomial n}
    (hP : ∀ k, m < k → cliffordHomogeneousComponent k P = 0) :
    (∀ k, m < k → cliffordHomogeneousComponent k (dirichletSolution hn P) = 0) ∧
      dirichletSolution hn P = ∑ k ∈ Finset.range (m + 1), sphereHarmonicComponent n k P := by
  obtain ⟨H, hH, hHm, hHP⟩ := exists_polynomialHarmonic_sphereRestrict_eq hP
  rw [← eq_dirichletSolution hn hH hHP]
  refine ⟨hHm, ?_⟩
  conv_lhs => rw [← sum_range_cliffordHomogeneousComponent hHm]
  exact Finset.sum_congr rfl fun k _ =>
    cliffordHomogeneousComponent_eq_sphereHarmonicComponent hn hH hHP k

/-! ## The scalar Dirichlet problem -/

/-- The restriction of an embedded scalar polynomial is the scalar restriction, read in
`Cl_{0,n}`. -/
theorem sphereRestrict_ofMvPolynomial (p : MvPolynomial (Fin n) ℝ) (u : unitSphere n) :
    sphereRestrict n (CliffordPolynomial.ofMvPolynomial p) u =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (scalarSphereRestrict n p u) := by
  simp [sphereRestrict_apply, CliffordPolynomial.ofMvPolynomial, cliffordPolynomialRealize_tmul,
    Algebra.algebraMap_eq_smul_one]

/-- **Uniqueness, scalar**: two real harmonic polynomials with the same restriction to
`S^{n−1}` are equal (`0 < n`); from the Clifford-valued statement through `p ↦ 1 ⊗ p`. -/
theorem eq_of_scalarHarmonic_of_scalarSphereRestrict_eq (hn : 0 < n)
    {h h' : MvPolynomial (Fin n) ℝ} (hh : ScalarHarmonic h) (hh' : ScalarHarmonic h')
    (hr : scalarSphereRestrict n h = scalarSphereRestrict n h') : h = h' :=
  ofMvPolynomial_injective n (eq_of_polynomialHarmonic_of_sphereRestrict_eq hn
    ((polynomialHarmonic_ofMvPolynomial_iff h).2 hh)
    ((polynomialHarmonic_ofMvPolynomial_iff h').2 hh')
    (funext fun u => by rw [sphereRestrict_ofMvPolynomial, sphereRestrict_ofMvPolynomial, hr]))

/-- **Existence with the degree bound, scalar**: every real polynomial `p` agrees on the sphere
with a harmonic polynomial of total degree at most that of `p`.  No hypothesis on `n`. -/
theorem exists_scalarHarmonic_scalarSphereRestrict_eq (p : MvPolynomial (Fin n) ℝ) :
    ∃ h, ScalarHarmonic h ∧ h.totalDegree ≤ p.totalDegree ∧
      scalarSphereRestrict n h = scalarSphereRestrict n p := by
  obtain ⟨q, hq, hqp⟩ := exists_harmonic_scalarSphereRestrict_eq p
  have hle : (⨆ (k : ℕ) (_ : k ≤ p.totalDegree), scalarHarmonicSubmodule n k) ≤
      scalarHarmonicPolynomialSubmodule n ⊓ restrictTotalDegree (Fin n) ℝ p.totalDegree :=
    iSup₂_le fun k hk q hq => by
      rw [mem_scalarHarmonicSubmodule] at hq
      exact ⟨hq.2, (mem_restrictTotalDegree _ _ _).2 (hq.1.totalDegree_le.trans hk)⟩
  obtain ⟨h1, h2⟩ := hle hq
  exact ⟨q, h1, (mem_restrictTotalDegree _ _ _).1 h2, hqp⟩

/-- **The scalar polynomial Dirichlet problem is uniquely solvable** (`0 < n`). -/
theorem existsUnique_scalarHarmonic_scalarSphereRestrict_eq (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) :
    ∃! h, ScalarHarmonic h ∧ scalarSphereRestrict n h = scalarSphereRestrict n p := by
  obtain ⟨h, hh, -, hhp⟩ := exists_scalarHarmonic_scalarSphereRestrict_eq p
  exact ⟨h, ⟨hh, hhp⟩, fun h' hh' =>
    eq_of_scalarHarmonic_of_scalarSphereRestrict_eq hn hh'.1 hh (hh'.2.trans hhp.symm)⟩

/-- Restriction to the sphere is injective on the real harmonic polynomials. -/
theorem scalarSphereRestrict_injOn_scalarHarmonic (hn : 0 < n) :
    InjOn (scalarSphereRestrict n) (scalarHarmonicPolynomialSubmodule n) := fun _ hh _ hh' h =>
  eq_of_scalarHarmonic_of_scalarSphereRestrict_eq hn hh hh' h

/-- For `n = 0` uniqueness fails: `S^{−1}` is empty, and the harmonic polynomials `0` and `1`
have the same restriction. -/
theorem not_injOn_scalarSphereRestrict_zero :
    ¬ InjOn (scalarSphereRestrict 0) (scalarHarmonicPolynomialSubmodule 0) := fun hinj =>
  one_ne_zero (hinj (show ScalarHarmonic (1 : MvPolynomial (Fin 0) ℝ) by
      simp [ScalarHarmonic, scalarLaplacian_apply])
    (show ScalarHarmonic (0 : MvPolynomial (Fin 0) ℝ) by simp [ScalarHarmonic])
    (Subsingleton.elim _ _))

/-- The restrictions of the real harmonic polynomials are the restrictions of all real
polynomials.  No hypothesis on `n`. -/
theorem map_scalarHarmonicPolynomialSubmodule_scalarSphereRestrict :
    (scalarHarmonicPolynomialSubmodule n).map (scalarSphereRestrict n) =
      LinearMap.range (scalarSphereRestrict n) := by
  refine le_antisymm (LinearMap.map_le_range) ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨h, hh, -, hhp⟩ := exists_scalarHarmonic_scalarSphereRestrict_eq p
  exact ⟨h, hh, hhp⟩

/-- **The scalar Dirichlet isomorphism**: restriction to `S^{n−1}` is a linear isomorphism from
the real harmonic polynomials onto the restrictions of all real polynomials (`0 < n`). -/
def scalarHarmonicDirichletEquiv (hn : 0 < n) :
    scalarHarmonicPolynomialSubmodule n ≃ₗ[ℝ] LinearMap.range (scalarSphereRestrict n) :=
  (LinearEquiv.ofInjective _
      (Set.injOn_iff_injective.1 (scalarSphereRestrict_injOn_scalarHarmonic hn))).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_domRestrict,
      map_scalarHarmonicPolynomialSubmodule_scalarSphereRestrict]))

/-- The isomorphism is restriction; true by `rfl`. -/
@[simp]
theorem scalarHarmonicDirichletEquiv_apply (hn : 0 < n) (h : scalarHarmonicPolynomialSubmodule n) :
    (scalarHarmonicDirichletEquiv hn h : unitSphere n → ℝ) = scalarSphereRestrict n h :=
  rfl

/-- **The scalar solution operator**, `p ↦ h`, as a linear map on real polynomials. -/
def scalarDirichletSolution (hn : 0 < n) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (scalarHarmonicPolynomialSubmodule n).subtype ∘ₗ
    (scalarHarmonicDirichletEquiv hn).symm.toLinearMap ∘ₗ (scalarSphereRestrict n).rangeRestrict

/-- The scalar solution is harmonic. -/
theorem scalarHarmonic_scalarDirichletSolution (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    ScalarHarmonic (scalarDirichletSolution hn p) :=
  Subtype.property _

/-- The scalar solution has the boundary values of `p`. -/
theorem scalarSphereRestrict_scalarDirichletSolution (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n (scalarDirichletSolution hn p) = scalarSphereRestrict n p := by
  exact congrArg Subtype.val
    ((scalarHarmonicDirichletEquiv hn).apply_symm_apply ((scalarSphereRestrict n).rangeRestrict p))

/-- Any real harmonic polynomial with the boundary values of `p` is the solution. -/
theorem eq_scalarDirichletSolution (hn : 0 < n) {h p : MvPolynomial (Fin n) ℝ}
    (hh : ScalarHarmonic h) (hr : scalarSphereRestrict n h = scalarSphereRestrict n p) :
    h = scalarDirichletSolution hn p :=
  eq_of_scalarHarmonic_of_scalarSphereRestrict_eq hn hh
    (scalarHarmonic_scalarDirichletSolution hn p)
    (hr.trans (scalarSphereRestrict_scalarDirichletSolution hn p).symm)

/-- A real harmonic polynomial is its own solution. -/
theorem scalarDirichletSolution_eq_self (hn : 0 < n) {h : MvPolynomial (Fin n) ℝ}
    (hh : ScalarHarmonic h) : scalarDirichletSolution hn h = h :=
  (eq_scalarDirichletSolution hn hh rfl).symm

/-- **The degree bound**: `deg h ≤ deg p` for the solution `h` with data `p`. -/
theorem totalDegree_scalarDirichletSolution_le (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) :
    (scalarDirichletSolution hn p).totalDegree ≤ p.totalDegree := by
  obtain ⟨h, hh, hdeg, hhp⟩ := exists_scalarHarmonic_scalarSphereRestrict_eq p
  rw [← eq_scalarDirichletSolution hn hh hhp]
  exact hdeg

/-- **The scalar solution, explicitly**: its degree-`k` component, embedded in `Cl_{0,n}`, is the
degree-`k` harmonic Fischer part of `1 ⊗ p`. -/
theorem ofMvPolynomial_homogeneousComponent_scalarDirichletSolution (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    CliffordPolynomial.ofMvPolynomial (homogeneousComponent k (scalarDirichletSolution hn p)) =
      sphereHarmonicComponent n k (CliffordPolynomial.ofMvPolynomial p) := by
  rw [← cliffordHomogeneousComponent_eq_sphereHarmonicComponent hn
    ((polynomialHarmonic_ofMvPolynomial_iff _).2 (scalarHarmonic_scalarDirichletSolution hn p))
    (funext fun u => by rw [sphereRestrict_ofMvPolynomial, sphereRestrict_ofMvPolynomial,
      scalarSphereRestrict_scalarDirichletSolution])]
  exact (cliffordHomogeneousComponent_tmul k 1 _).symm

/-! ## The maximum principle -/

/-- **The maximum principle for harmonic polynomials** (`0 < n`): a real harmonic polynomial
attains its maximum over the closed unit ball at a point of `S^{n−1}`.  At a maximum `x₀` with
`|x₀| < 1`, the mean value of `h` over the sphere of radius `r = 1 − |x₀|` about `x₀` is `h(x₀)`
(`integral_eval_add_smul_of_scalarHarmonic`); the integrand `h(x₀) − h(x₀ + rω) ≥ 0` is continuous
with integral `0`, so it vanishes, and `x₀ + rω` lies on `S^{n−1}` for `ω = x₀/|x₀|`. -/
theorem exists_mem_unitSphere_isMaxOn_of_scalarHarmonic (hn : 0 < n)
    {p : MvPolynomial (Fin n) ℝ} (hp : ScalarHarmonic p) :
    ∃ u ∈ unitSphere n, IsMaxOn (fun x => eval (euclideanSpaceEquiv n x) p)
      (Metric.closedBall 0 1) u := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => eval (euclideanSpaceEquiv n x) p with hf_def
  have hf : Continuous f :=
    (continuous_eval p).comp (euclideanSpaceEquiv n).continuous
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hf.continuousOn
  have hx₀' : ‖x₀‖ ≤ 1 := by simpa using hx₀
  set r := 1 - ‖x₀‖ with hr
  -- the values on the sphere of radius `r` about `x₀`
  have hball : ∀ ω : unitSphere n, x₀ + r • ω.1 ∈ Metric.closedBall 0 1 := fun ω => by
    rw [mem_closedBall_zero_iff]
    calc ‖x₀ + r • ω.1‖ ≤ ‖x₀‖ + ‖r • ω.1‖ := norm_add_le _ _
      _ = 1 := by rw [norm_smul, mem_unitSphere_iff.1 ω.2, Real.norm_of_nonneg (by linarith)]; ring
  have hcont : Continuous fun ω : unitSphere n => f (x₀ + r • ω.1) :=
    hf.comp (continuous_const.add (continuous_subtype_val.const_smul r))
  have hg : Continuous fun ω : unitSphere n => f x₀ - f (x₀ + r • ω.1) :=
    continuous_const.sub hcont
  have hint : ∫ ω, (f x₀ - f (x₀ + r • ω.1)) ∂sphereMeasure n = 0 := by
    have hmv := integral_eval_add_smul_of_scalarHarmonic hp (euclideanSpaceEquiv n x₀) r
    rw [integral_sub (integrable_const _) (integrable_sphereMeasure_of_continuous hcont),
      integral_const, smul_eq_mul]
    simp only [hf_def, map_add, map_smul]
    rw [hmv]; ring
  have hzero := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (hmax (hball ω)))
    (integrable_sphereMeasure_of_continuous hg)).1 hint
  have heq := (hg.ae_eq_iff_eq (sphereMeasure n) continuous_const).1 hzero
  -- a point of the small sphere on `S^{n−1}`
  obtain ⟨ω, hω⟩ : ∃ ω : unitSphere n, x₀ + r • ω.1 ∈ unitSphere n := by
    rcases eq_or_ne x₀ 0 with h0 | h0
    · obtain ⟨u, hu⟩ := unitSphere_nonempty hn
      exact ⟨⟨u, hu⟩, by simpa [h0, hr] using hu⟩
    · have hx : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨⟨‖x₀‖⁻¹ • x₀, ?_⟩, ?_⟩
      · rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx]
      · have hr0 : 0 ≤ r := by rw [hr]; linarith
        have hsm : x₀ + r • (‖x₀‖⁻¹ • x₀) = (1 + r * ‖x₀‖⁻¹) • x₀ := by
          rw [smul_smul, add_smul, one_smul]
        rw [mem_unitSphere_iff, hsm, norm_smul, Real.norm_of_nonneg (by positivity), add_mul,
          one_mul, mul_assoc, inv_mul_cancel₀ hx, hr]
        ring
  refine ⟨_, hω, fun x hx => ?_⟩
  have h0 : f x₀ - f (x₀ + r • ω.1) = 0 := congrFun heq ω
  have hle : f x ≤ f x₀ := hmax hx
  show f x ≤ f (x₀ + r • ω.1)
  linarith

/-- **The minimum principle**: a real harmonic polynomial attains its minimum over the closed
unit ball at a point of `S^{n−1}` (`0 < n`); the maximum principle for `−h`. -/
theorem exists_mem_unitSphere_isMinOn_of_scalarHarmonic (hn : 0 < n)
    {p : MvPolynomial (Fin n) ℝ} (hp : ScalarHarmonic p) :
    ∃ u ∈ unitSphere n, IsMinOn (fun x => eval (euclideanSpaceEquiv n x) p)
      (Metric.closedBall 0 1) u := by
  obtain ⟨u, hu, hmax⟩ := exists_mem_unitSphere_isMaxOn_of_scalarHarmonic hn
    (show ScalarHarmonic (-p) by rw [ScalarHarmonic, map_neg, show scalarLaplacian p = 0 from hp,
      neg_zero])
  refine ⟨u, hu, fun x hx => ?_⟩
  have := hmax hx
  simp only [map_neg, neg_le_neg_iff] at this ⊢
  exact this

end CliffordAnalysis

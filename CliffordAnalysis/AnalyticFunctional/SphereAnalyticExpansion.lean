/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereAnalyticRestriction
public import CliffordAnalysis.AnalyticFunctional.SphereTrace

/-!
# Analytic functions on the sphere as series of surface spherical monogenics

[BDS82, 28.7, p. 218], `n + 1 ≥ 3`: a function analytic on the unit sphere `S ⊆ ℝ^{n+1}` is, on
`S`, a series `∑ₖ (Pₖ + Qₖ)` of inner surface spherical monogenics `Pₖ = Aₖ|_S` and outer ones
`Qₖ = (x Bₖ)|_S`, `Aₖ, Bₖ ∈ M_k`, with `|Pₖ|, |Qₖ| ≤ C rᵏ` on `S` for some `0 < r < 1`; and
conversely every such series is analytic on `S`.

* `euclideanNormSq_euclideanSpaceEquiv_unitSphere` — points of `unitSphere (n + 1)` are on the
  sphere `|x|² = 1` of `EuclideanPoint (n + 1)`.
* `exists_hasSum_sphereRestrict_of_isStereographicAnalytic` — **the expansion** [BDS82, 28.7]:
  the Cauchy–Kowalewski extension of `f`
  (`exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic`) expanded in its Laurent
  series on the annulus (`exists_hasSum_sphereRestrict_of_annulus`); `r` is taken positive.
* `exists_hasSum_sphereRestrict_of_analyticAt` — the same for `f` with coordinates analytic, in
  mathlib's sense, at every point of `S`.
* `isStereographicAnalytic_of_hasSum_sphereRestrict` — **the converse** [BDS82, 28.7]: a series
  with these bounds is the trace of a function monogenic on `r < |x| < 1/r`
  (`exists_monogenic_hasSum_sphereRestrict`), hence analytic on `S`
  (`isStereographicAnalytic_iff_exists_annulus`), with `ε = 1 − r`.
* `HasGeometricSphericalMonogenicExpansion` — the right-hand side of 28.7, as a predicate.
* `isStereographicAnalytic_iff_hasGeometricSphericalMonogenicExpansion` — **28.7 as an
  equivalence**, and `exists_analyticAt_iff_hasGeometricSphericalMonogenicExpansion` with
  analyticity in mathlib's sense: `f` agrees on `S` with a function analytic at every point of
  `S` if and only if `f|_S` is such a series.

## Deviations from the source

The analytic functions on `S` are read as `IsStereographicAnalytic`, or as agreement on `S` with a
function analytic at the points of `S` (`AnalyticFunctional/SphereAnalyticRestriction.lean`); local
analyticity on the manifold `S^m` is not formalized. The source states the bounds as `|Pₖ f(ω)|, |Qₖ
f(ω)| ≤ C rᵏ` for some `0 < r < 1`, as here; the series is stated on `S` in coordinates, pointwise,
and its convergence in a neighbourhood of `S` to the Cauchy–Kowalewski extension is
`exists_monogenic_hasSum_sphereRestrict` together with the uniqueness theorem
`eqOn_of_sphere_annulus`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- Points of `unitSphere (n + 1)` lie on `|x|² = 1` in `EuclideanPoint (n + 1)`. -/
theorem euclideanNormSq_euclideanSpaceEquiv_unitSphere (ω : unitSphere (n + 1)) :
    euclideanNormSq (euclideanSpaceEquiv (n + 1) ω) = 1 := by
  rw [← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2, one_pow]

/-- **An analytic function on the sphere is a series of surface spherical monogenics**
[BDS82, 28.7, p. 218], `n + 1 ≥ 3`: if `IsStereographicAnalytic f`, then on `S`,
`f = ∑ₖ (Aₖ|_S + (x Bₖ)|_S)` with `Aₖ, Bₖ ∈ M_k` and `|Aₖ|_S|, |(x Bₖ)|_S| ≤ C rᵏ`, `0 < r < 1`. -/
theorem exists_hasSum_sphereRestrict_of_isStereographicAnalytic (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsStereographicAnalytic f) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∃ C r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k (ω : unitSphere (n + 1)),
        ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) ω)‖ ≤ C * r ^ k ∧
        ‖euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)‖ ≤ C * r ^ k) ∧
      ∀ ω : unitSphere (n + 1), HasSum (fun k =>
        euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) ω) +
        euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) (polynomialPosition (B k)) ω))
        (cliffordCoordinates f (euclideanSpaceEquiv (n + 1) ω)) := by
  obtain ⟨ε, hε0, hε1, F, hF, hFf⟩ :=
    exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic (by omega) hf
  obtain ⟨hs, hd⟩ := (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_euclideanAnnulus _ _ _)).1 hF
  obtain ⟨A, B, hAB, ⟨C, r, hr0, hr1, hb⟩, hsum⟩ :=
    exists_hasSum_sphereRestrict_of_annulus hn (by linarith) (by linarith) (by linarith)
      (hs.cliffordContDiffOn 1) hd
  refine ⟨A, B, hAB, ⟨max C 0, max r (1 / 2), lt_max_of_lt_right (by norm_num),
    max_lt hr1 (by norm_num), fun k ω => ?_⟩, fun ω => ?_⟩
  · have hle : C * r ^ k ≤ max C 0 * max r (1 / 2) ^ k :=
      mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hr0 (le_max_left _ _) k)
        (pow_nonneg hr0 k) (le_max_right _ _)
    exact ⟨(hb k ω).1.trans hle, (hb k ω).2.trans hle⟩
  · rw [cliffordCoordinates_apply, ← hFf _ (euclideanNormSq_euclideanSpaceEquiv_unitSphere ω)]
    exact hsum ω

/-- **28.7 for functions analytic at the points of the sphere** [BDS82, 28.7, p. 218],
`n + 1 ≥ 3`: if the coordinates of `f` are analytic at every point of `S`, then `f|_S` is a series
of surface spherical monogenics with geometric bounds. -/
theorem exists_hasSum_sphereRestrict_of_analyticAt (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ∀ x, euclideanNormSq x = 1 → AnalyticAt ℝ (cliffordCoordinates f) x) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∃ C r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k (ω : unitSphere (n + 1)),
        ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) ω)‖ ≤ C * r ^ k ∧
        ‖euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)‖ ≤ C * r ^ k) ∧
      ∀ ω : unitSphere (n + 1), HasSum (fun k =>
        euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) ω) +
        euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) (polynomialPosition (B k)) ω))
        (cliffordCoordinates f (euclideanSpaceEquiv (n + 1) ω)) :=
  exists_hasSum_sphereRestrict_of_isStereographicAnalytic hn
    (isStereographicAnalytic_of_analyticAt (by omega) hf)

/-- **Conversely, a series of surface spherical monogenics with geometric bounds is analytic on
the sphere** [BDS82, 28.7, p. 218], `n + 1 ≥ 3`. -/
theorem isStereographicAnalytic_of_hasSum_sphereRestrict (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    {C r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hb : ∀ k (ω : unitSphere (n + 1)),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) ω)‖ ≤ C * r ^ k ∧
      ‖euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)‖ ≤ C * r ^ k)
    (hsum : ∀ ω : unitSphere (n + 1), HasSum (fun k =>
      euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) ω) +
      euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) ω))
      (cliffordCoordinates f (euclideanSpaceEquiv (n + 1) ω))) :
    IsStereographicAnalytic f := by
  obtain ⟨F, ⟨hs, hd⟩, hFsum⟩ := exists_monogenic_hasSum_sphereRestrict hn hAB hr0 hr1 hb
  have hF : SmoothMonogenicOnNhd F (euclideanAnnulus 0 r r⁻¹) :=
    smoothMonogenicOnNhd_of_cliffordContDiffOn (by omega) (isOpen_euclideanAnnulus _ _ _) hs hd
  refine (isStereographicAnalytic_iff_exists_annulus (by omega)).2
    ⟨1 - r, by linarith, by linarith, F, hF.mono fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · have := hx.1; linarith
  · have h2 : 2 - r ≤ r⁻¹ := by
      rw [le_inv_comm₀ (by linarith) hr0]
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith
    have := hx.2; linarith
  · obtain ⟨ω, hω⟩ : ∃ ω : unitSphere (n + 1), euclideanSpaceEquiv (n + 1) ω = x :=
      ⟨⟨(euclideanSpaceEquiv (n + 1)).symm x, by
        rw [mem_unitSphere_iff, norm_euclideanSpaceEquiv_symm, euclideanNorm, hx,
          Real.sqrt_one]⟩, by simp⟩
    apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
    rw [← cliffordCoordinates_apply, ← cliffordCoordinates_apply, ← hω]
    exact (hFsum ω).unique (hsum ω)

/-- `f|_S = ∑ₖ (Aₖ|_S + (x Bₖ)|_S)` in coordinates, `Aₖ, Bₖ ∈ M_k`, with
`|Aₖ|_S|, |(x Bₖ)|_S| ≤ C rᵏ` on `S` for some `0 < r < 1`: the right-hand side of [BDS82, 28.7]. -/
def HasGeometricSphericalMonogenicExpansion
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) : Prop :=
  ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
    B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
    (∃ C r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k (ω : unitSphere (n + 1)),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) ω)‖ ≤ C * r ^ k ∧
      ‖euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) ω)‖ ≤ C * r ^ k) ∧
    ∀ ω : unitSphere (n + 1), HasSum (fun k =>
      euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) ω) +
      euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) ω))
      (cliffordCoordinates f (euclideanSpaceEquiv (n + 1) ω))

/-- **28.7 as an equivalence** [BDS82, 28.7, p. 218], `n + 1 ≥ 3`: `f` is analytic on the
sphere in the stereographic charts exactly when `f|_S` is a series of surface spherical
monogenics with geometric bounds. -/
theorem isStereographicAnalytic_iff_hasGeometricSphericalMonogenicExpansion (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} :
    IsStereographicAnalytic f ↔ HasGeometricSphericalMonogenicExpansion f :=
  ⟨exists_hasSum_sphereRestrict_of_isStereographicAnalytic hn,
    fun ⟨_, _, hAB, ⟨_, _, hr0, hr1, hb⟩, hsum⟩ =>
      isStereographicAnalytic_of_hasSum_sphereRestrict hn hAB hr0 hr1 hb hsum⟩

/-- **28.7 with analyticity in mathlib's sense** [BDS82, 28.7, p. 218], `n + 1 ≥ 3`: `f` agrees
on the sphere with a function whose coordinates are analytic at every point of the sphere exactly
when `f|_S` is a series of surface spherical monogenics with geometric bounds. -/
theorem exists_analyticAt_iff_hasGeometricSphericalMonogenicExpansion (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} :
    (∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ x, euclideanNormSq x = 1 → AnalyticAt ℝ (cliffordCoordinates g) x) ∧
        ∀ x, euclideanNormSq x = 1 → g x = f x) ↔
      HasGeometricSphericalMonogenicExpansion f := by
  rw [← isStereographicAnalytic_iff_exists_analyticAt (by omega),
    isStereographicAnalytic_iff_hasGeometricSphericalMonogenicExpansion hn]

end CliffordAnalysis

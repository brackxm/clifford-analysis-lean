/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphericalTransformDirac
public import CliffordAnalysis.FunctionTheory.LaurentSplitting

/-!
# The adjoint of a monogenic function through the printed spherical transform

[BDS82, 13.9–13.12, pp. 107–108] for the printed transform `s f = (n − 2)⁻¹ D_r K[f̄]`
(`sphericalTransformDirac`), in `ℝⁿ` with `Cl_{0,n}`, `n = m + 1`, `D̄_u` read as `−D_r` as in
`AnalyticFunctional/SphericalTransformDirac.lean`. The weights of the source cancel the factors the
printed transform puts on the homogeneous terms: `((m − 1)/(m + 2k − 1)) s Pₖ = (I* Pₖ)‾` for `Pₖ ∈
M⁺(k)` and `((1 − m)/(m + 2k + 1)) s(I* Bₖ) = (I* I* Bₖ)‾ = −B̄ₖ`, `(I* ·)‾` the conjugated
inversion (`sphericalTransform`). So the weighted series are the series of `(I* ·)‾`, and the
source's adjoint `f̃` is `(I* f)‾` on the inverted annulus.

## Main results

* `smoothRightMonogenicOnNhd_sphericalTransformDirac_annulus` — **13.9** [BDS82, 13.9, p. 107]:
  for `f` monogenic in `R₁ < |x| < R₂`, `s f` is right monogenic in `1/R₂ < |u| < 1/R₁`.
* `smul_sphericalTransformDirac_of_mem_homogeneousMonogenic`,
  `smul_sphericalTransformDirac_smoothInversion` — the weights of 13.10–13.12 on one term.
* `exists_hasSum_weighted_sphericalTransformDirac_outer` — **13.11 for the printed transform**
  [BDS82, 13.11, p. 107]: for `g` monogenic in `|y| > ρ` with `lim_{y→∞} g(y) = 0`, Laurent series
  `g = ∑ₖ Qₖ g`, `Qₖ g = I* Bₖ`, the series `∑ₖ ((1 − m)/(m + 2k + 1)) s(Qₖ g)(u)` converges on
  `0 < |u| < 1/ρ` to a function `h` right monogenic on all of `|u| < 1/ρ`; `h = (I* g)‾` off `0`.
* `exists_hasSum_adjoint_sphericalTransformDirac` — **the adjoint of 13.12 for the printed
  transform** [BDS82, 13.12, Definition, pp. 107–108]: for `f₁` monogenic in `B(0, R₂)` with
  Taylor terms `Pₖ f₁` and `f₂` monogenic in `|y| > R₁`, vanishing at infinity, with Laurent terms
  `Qₖ f₂`, the series
  `f̃(u) = ∑ₖ ((m − 1)/(m + 2k − 1)) s(Pₖ f₁)(u) + ∑ₖ ((1 − m)/(m + 2k + 1)) s(Qₖ f₂)(u)`
  converges on `1/R₂ < |u| < 1/R₁` to `(I* (f₁ + f₂))‾(u)`, right monogenic there; the sum at
  one point for any such `Pₖ`, `Bₖ` is `hasSum_adjoint_sphericalTransformDirac`.
* `sphericalTransformDirac_adjoint_term_eq` — **the equivalent expressions** [BDS82, 13.12,
  p. 108]: the `k`-th term is `P̄ₖ(u) ū/|u|^{m+2k+1} + Q̄ₖ(u) ū |u|^{m+2k−1}`, the source's
  `P̃ₖ f(u) + Q̃ₖ f(u)`.
* `exists_hasSum_adjoint_sphericalTransformDirac_annulus` — the same for `f` monogenic in the
  annulus `R₁ < |x| < R₂`, split into its Laurent parts (`exists_laurent_split`,
  `exists_laurent_split_sphericalTransform`): `f̃ = (I* f)‾`
  on `1/R₂ < |u| < 1/R₁`, and `s f` is right monogenic there (13.9).

## The two adjoints

The source's adjoint `f̃` is the conjugated inversion `(I* f)‾` of `f` (`sphericalTransform`) on the
inverted annulus, the weights undoing the printed transform's factors. The function of
`exists_hasSum_adjoint` (`AnalyticFunctional/SphericalTransformSeries.lean`) and
`exists_hasSum_adjoint_annulus` (`FunctionTheory/LaurentSplitting.lean`) puts the same weights on
`(I* ·)‾` itself, `∑ₖ ((m − 1)/(m + 2k − 1)) (I* Pₖ)‾ + ∑ₖ ((m − 1)/(m + 2k − 1)) (I* I* Bₖ)‾`: a
right monogenic function on the same annulus, but not the source's `f̃`.

## Not covered

13.13 (`f̃̃ = f`, through the adjoint of the right monogenic `f̃`, which the source does not define)
is in `AnalyticFunctional/SphericalTransformDoubleAdjoint.lean`. The series of 13.11 at `u = 0`,
where the library's printed transform of the outer terms is not the source's polynomial `B̄ₖ`: the
sum `h` is right monogenic at `0`, the series is asserted for `u ≠ 0`. The source's normal
convergence is in `AnalyticFunctional/SphericalTransformNormal.lean`; here the series converge
pointwise, the sums being right monogenic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## 13.9: the printed transform on an annulus -/

/-- `1/R₂ < |u| < 1/R₁` puts `u/|u|²` in the annulus `R₁ < |x| < R₂`. -/
theorem inversionMap_mem_euclideanAnnulus {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h2 : 0 < R₂)
    {u : EuclideanPoint n} (hu₂ : R₂⁻¹ < euclideanNorm u) (hu₁ : euclideanNorm u < R₁⁻¹) :
    u ≠ 0 ∧ inversionMap u ∈ euclideanAnnulus 0 R₁ R₂ := by
  have hu0 : 0 < euclideanNorm u := (inv_pos.2 h2).trans hu₂
  refine ⟨fun h => by simp [h, euclideanNorm, euclideanNormSq] at hu0, ?_⟩
  show R₁ < euclideanNorm (inversionMap u - 0) ∧ euclideanNorm (inversionMap u - 0) < R₂
  rw [sub_zero, euclideanNorm_inversionMap]
  exact ⟨(lt_inv_comm₀ h1 hu0).2 hu₁, (inv_lt_comm₀ hu0 h2).2 hu₂⟩

/-- **The printed spherical transform on an annulus** [BDS82, 13.9, p. 107], `n ≠ 2`: for `f`
monogenic in `R₁ < |x| < R₂`, `0 < R₁ < R₂`, the spherical transform
`s f(u) = (f̄(1/ū) |u|^{1−m}) D̄_u/(1 − m)` (`sphericalTransformDirac`) is right monogenic in
`1/R₂ < |u| < 1/R₁`. -/
theorem smoothRightMonogenicOnNhd_sphericalTransformDirac_annulus (hn : (n : ℝ) ≠ 2)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hf : SmoothMonogenicOnNhd f (euclideanAnnulus 0 R₁ R₂)) :
    SmoothRightMonogenicOnNhd (sphericalTransformDirac f)
      {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} := fun u hu => by
  obtain ⟨hu0, hux⟩ := inversionMap_mem_euclideanAnnulus h1 (h1.trans h12) hu.1 hu.2
  exact hf.sphericalTransformDirac hn (isOpen_euclideanAnnulus 0 R₁ R₂) u ⟨hu0, hux⟩

/-! ## The weights on one term -/

/-- **The weight of 13.10 on an inner term** [BDS82, 13.10, p. 107], `n ≥ 3`: for `P ∈ M⁺(k)` and
`u ≠ 0`, `((m − 1)/(m + 2k − 1)) s P(u) = (I* P)‾(u)`, `m = n − 1`: the weight undoes the factor
of `sphericalTransformDirac_of_mem_homogeneousMonogenic`. -/
theorem smul_sphericalTransformDirac_of_mem_homogeneousMonogenic (hn : 3 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    {u : EuclideanPoint n} (hu : u ≠ 0) :
    (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
        sphericalTransformDirac (cliffordPolynomialRealize n P) u =
      sphericalTransform (cliffordPolynomialRealize n P) u := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (n : ℝ) ≠ 2 := by linarith
  have h1 : (n : ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  have h2 : (n : ℝ) - 2 + 2 * k ≠ 0 := ne_of_gt (by linarith)
  rw [sphericalTransformDirac_of_mem_homogeneousMonogenic hn' hP hu, smul_smul,
    show ((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k) * (((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2)) = 1 by
      field_simp, one_smul]

/-- **The weight of 13.11 on an outer term** [BDS82, 13.11, p. 107], `n ≥ 3`: for `B ∈ M⁺(k)` and
`u ≠ 0`, `((1 − m)/(m + 2k + 1)) s(I* B)(u) = (I* I* B)‾(u)`, `m = n − 1`: `I* B` is an outer
spherical monogenic of order `k`, homogeneous of degree `−(m + k)`, on which the printed transform
is `(1 − 2(m + k)/(m − 1)) = (m + 2k + 1)/(1 − m)` times `(I* ·)‾`
(`sphericalTransformDirac_of_homogeneous`). -/
theorem smul_sphericalTransformDirac_smoothInversion (hn : 3 ≤ n) {k : ℕ}
    {B : CliffordPolynomial n} (hB : B ∈ homogeneousMonogenicSubmodule n k)
    {u : EuclideanPoint n} (hu : u ≠ 0) :
    ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) •
        sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n B)) u =
      sphericalTransform (smoothInversion (cliffordPolynomialRealize n B)) u := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (n : ℝ) ≠ 2 := by linarith
  have h1 : (n : ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  have h2 : (n : ℝ) + 2 * k ≠ 0 := ne_of_gt (by linarith)
  have hQ := isOuterSphericalMonogenic_smoothInversion hB
  rw [(hQ.1 _ (inversionMap_ne_zero hu)).sphericalTransformDirac_of_homogeneous hn' hu
    (a := -((k : ℝ) + n - 1)) fun t ht => hQ.2 t ht _, smul_smul,
    show (2 - (n : ℝ)) / ((n : ℝ) + 2 * k) * (1 + 2 * -((k : ℝ) + n - 1) / ((n : ℝ) - 2)) = 1 by
      field_simp; ring, one_smul]

/-! ## The equivalent expressions -/

/-- **The conjugated inversion of an inner term** [BDS82, 13.12, p. 108]: for `P` homogeneous of
degree `k`, `(I* P)‾(u) = P̄(u) ū/|u|^{m+2k+1}`, `m + 1 = n`. -/
theorem sphericalTransform_realize_eq {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (u : EuclideanPoint n) :
    sphericalTransform (cliffordPolynomialRealize n P) u =
      (euclideanNorm u ^ (n + 2 * k))⁻¹ • (cliffordConj (cliffordPolynomialRealize n P u) *
        cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) u)) := by
  simp only [sphericalTransform, smoothConj]
  rw [smoothInversion_realize_eq hP, map_smul, cliffordConj_mul]

/-- **The conjugated inversion of an outer term** [BDS82, 13.12, p. 108], `n ≥ 2`: for `B`
homogeneous of degree `k`, `Q = I* B` and `u ≠ 0`, `(I* Q)‾(u) = Q̄(u) ū |u|^{m+2k−1}`,
`m + 1 = n`: both sides are `−B̄(u)`, since `I* I* = −1` and `ū ū = −|u|²`. -/
theorem sphericalTransform_smoothInversion_realize_eq (hn : 2 ≤ n) {k : ℕ}
    {B : CliffordPolynomial n} (hB : B ∈ homogeneousCliffordSubmodule n k)
    {u : EuclideanPoint n} (hu : u ≠ 0) :
    sphericalTransform (smoothInversion (cliffordPolynomialRealize n B)) u =
      euclideanNorm u ^ (n + 2 * k - 2) •
        (cliffordConj (smoothInversion (cliffordPolynomialRealize n B) u) *
          cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) u)) := by
  have hr : 0 < euclideanNorm u := Real.sqrt_pos.2
    (lt_of_le_of_ne (euclideanNormSq_nonneg u) (euclideanNormSq_ne_zero hu).symm)
  have hι : cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) u) *
      cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) u) =
        (-(euclideanNorm u ^ 2)) • (1 : EuclideanCliffordAlgebra n) := by
    rw [cliffordConj_ι, neg_mul_neg, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum,
      sq_euclideanNorm, Algebra.algebraMap_eq_smul_one]
    rfl
  have hpow : euclideanNorm u ^ (n + 2 * k) =
      euclideanNorm u ^ (n + 2 * k - 2) * euclideanNorm u ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  simp only [sphericalTransform, smoothConj]
  rw [smoothInversion_smoothInversion hu, smoothInversion_realize_eq hB, map_smul,
    cliffordConj_mul, smul_mul_assoc, mul_assoc, hι, mul_smul_comm, mul_one, smul_smul, smul_smul,
    map_neg, hpow]
  have h0 : euclideanNorm u ^ (n + 2 * k - 2) ≠ 0 := pow_ne_zero _ hr.ne'
  have h2 : euclideanNorm u ^ 2 ≠ 0 := pow_ne_zero _ hr.ne'
  rw [show euclideanNorm u ^ (n + 2 * k - 2) *
      (euclideanNorm u ^ (n + 2 * k - 2) * euclideanNorm u ^ 2)⁻¹ * -euclideanNorm u ^ 2 = -1 by
    field_simp, neg_one_smul]

/-- **The equivalent expressions of the adjoint, term by term** [BDS82, 13.12, p. 108], `n ≥ 3`:
for `P, B ∈ M⁺(k)`, `Q = I* B` and `u ≠ 0`,
`((m − 1)/(m + 2k − 1)) s P(u) + ((1 − m)/(m + 2k + 1)) s Q(u)
  = P̄(u) ū/|u|^{m+2k+1} + Q̄(u) ū |u|^{m+2k−1}`, `s` the printed transform, `m + 1 = n`. -/
theorem sphericalTransformDirac_adjoint_term_eq (hn : 3 ≤ n) {k : ℕ} {P B : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (hB : B ∈ homogeneousMonogenicSubmodule n k)
    {u : EuclideanPoint n} (hu : u ≠ 0) :
    (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
        sphericalTransformDirac (cliffordPolynomialRealize n P) u +
      ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) •
        sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n B)) u =
      (euclideanNorm u ^ (n + 2 * k))⁻¹ • (cliffordConj (cliffordPolynomialRealize n P u) *
          cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) u)) +
        euclideanNorm u ^ (n + 2 * k - 2) •
          (cliffordConj (smoothInversion (cliffordPolynomialRealize n B) u) *
            cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) u)) := by
  rw [smul_sphericalTransformDirac_of_mem_homogeneousMonogenic hn hP hu,
    smul_sphericalTransformDirac_smoothInversion hn hB hu,
    sphericalTransform_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 hP).1,
    sphericalTransform_smoothInversion_realize_eq (by omega)
      ((mem_homogeneousMonogenicSubmodule _).1 hB).1 hu]

/-! ## 13.11 for the printed transform -/

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The series of `(I* I* Bₖ)‾` sums to `(I* g)‾`**: if `g = ∑ₖ I* Bₖ` on `|y| > ρ`, then
`∑ₖ (I* I* Bₖ)‾(u) = (I* g)‾(u)` for `0 < |u| < 1/ρ`, in coordinates: `(I* ·)‾` at `u` is linear in
the value at `u/|u|²`. -/
theorem hasSum_sphericalTransform_smoothInversion_of_hasSum
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℕ → CliffordPolynomial n}
    (hsum : ∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
      (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y))
    {u : EuclideanPoint n} (hu0 : u ≠ 0) (hu : euclideanNorm u < ρ⁻¹) :
    HasSum (fun k : ℕ => cliffordCoordinates
        (sphericalTransform (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
      (cliffordCoordinates (sphericalTransform g) u) := by
  set E := euclideanCliffordCoordinateEquiv n
  have hu0' : 0 < euclideanNorm u := Real.sqrt_pos.2
    (lt_of_le_of_ne (euclideanNormSq_nonneg u) (euclideanNormSq_ne_zero hu0).symm)
  have hy : ρ < euclideanNorm (inversionMap u) := by
    rw [euclideanNorm_inversionMap]
    exact (lt_inv_comm₀ hρ hu0').2 hu
  set Φ : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    sphericalTransformCoordCLM n u
  have h := (hsum (inversionMap u) hy).mapL Φ
  convert h using 1
  · funext k
    simp [Φ, E, cliffordCoordinates_apply, sphericalTransform, smoothConj, smoothInversion]
  · simp [Φ, sphericalTransform, smoothConj, smoothInversion, cliffordCoordinates_apply]

/-- **The series of conjugated inversions outside a ball** [BDS82, 13.8, 13.11, pp. 106–107],
`n ≥ 3`: for `g` monogenic on `|y| > ρ` and vanishing at infinity, with Laurent series
`g = ∑ₖ I* Bₖ`, the series `∑ₖ (I* I* Bₖ)‾(u) = −∑ₖ B̄ₖ(u)` converges on `0 < |u| < 1/ρ` to a
function `h` right monogenic on all of `B(0, 1/ρ)`, the conjugate of the monogenic `−∑ₖ Bₖ`, and
`h = (I* g)‾` off `0`. The weights `1` in `exists_hasSum_smul_sphericalTransform_outer`. -/
theorem exists_hasSum_sphericalTransform_smoothInversion_outer (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0)) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ k, B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y)) ∧
      ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothRightMonogenicOnNhd h {u | euclideanNorm u < ρ⁻¹} ∧
        ∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
          h u = sphericalTransform g u ∧
          HasSum (fun k : ℕ => euclideanCliffordCoordinateEquiv n
            (sphericalTransform (smoothInversion (cliffordPolynomialRealize n (B k))) u))
            (euclideanCliffordCoordinateEquiv n (h u)) := by
  set E := euclideanCliffordCoordinateEquiv n
  obtain ⟨B, hB, hsum', h, hmon, hser⟩ :=
    exists_hasSum_smul_sphericalTransform_outer hn hρ hg hD hlim (c := fun _ => 1)
      (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [one_smul] at hser
  refine ⟨B, hB, hsum', h, hmon, fun u hu0 hu => ?_⟩
  have hh := hser u hu0 hu
  -- the same series sums to `(I* g)‾(u)`
  have hg' : HasSum (fun k : ℕ => E
      (sphericalTransform (smoothInversion (cliffordPolynomialRealize n (B k))) u))
      (E (sphericalTransform g u)) := by
    simpa only [cliffordCoordinates_apply] using
      hasSum_sphericalTransform_smoothInversion_of_hasSum hρ hsum' hu0 hu
  exact ⟨E.injective (hh.unique hg'), hh⟩

/-- **The weighted series of printed transforms outside a ball** [BDS82, 13.11, p. 107], `n ≥ 3`:
for `g` monogenic on `|y| > ρ` with `lim_{y→∞} g(y) = 0`, with Laurent series `g = ∑ₖ Qₖ g`,
`Qₖ g = I* Bₖ` outer spherical monogenics of order `k`, the series
`∑ₖ ((1 − m)/(m + 2k + 1)) s(Qₖ g)(u)`, `s` the printed transform, `m = n − 1`, converges on
`0 < |u| < 1/ρ` to a function `h` right monogenic on all of `B(0, 1/ρ)`, and `h = (I* g)‾` off `0`:
the weights undo the factors of the printed transform
(`smul_sphericalTransformDirac_smoothInversion`). -/
theorem exists_hasSum_weighted_sphericalTransformDirac_outer (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0)) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ k, B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y)) ∧
      ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothRightMonogenicOnNhd h {u | euclideanNorm u < ρ⁻¹} ∧
        ∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
          h u = sphericalTransform g u ∧
          HasSum (fun k : ℕ => ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
            (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
            (euclideanCliffordCoordinateEquiv n (h u)) := by
  obtain ⟨B, hB, hsum, h, hh, hhu⟩ :=
    exists_hasSum_sphericalTransform_smoothInversion_outer hn hρ hg hD hlim
  refine ⟨B, hB, hsum, h, hh, fun u hu0 hu => ⟨(hhu u hu0 hu).1, ?_⟩⟩
  convert (hhu u hu0 hu).2 using 1
  funext k
  rw [cliffordCoordinates_apply, ← map_smul, smul_sphericalTransformDirac_smoothInversion hn (hB k)
    hu0]

/-! ## The adjoint of 13.12 for the printed transform -/

/-- `(I* ·)‾` is additive. -/
theorem sphericalTransform_add (f g : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (u : EuclideanPoint n) :
    sphericalTransform (fun x => f x + g x) u =
      sphericalTransform f u + sphericalTransform g u := by
  simp only [sphericalTransform, smoothConj, smoothInversion, mul_add, map_add]

/-- `(I* ·)‾` commutes with real scalars. -/
theorem sphericalTransform_smul (c : ℝ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (u : EuclideanPoint n) :
    sphericalTransform (c • f) u = c • sphericalTransform f u := by
  simp only [sphericalTransform, smoothConj, smoothInversion, Pi.smul_apply, mul_smul_comm,
    map_smul]

/-- The weighted printed transform of `P ∈ M⁺(k)` realizing `a T` is `a (I* T)‾`, `u ≠ 0`, in
coordinates (`smul_sphericalTransformDirac_of_mem_homogeneousMonogenic`). -/
theorem weighted_sphericalTransformDirac_realize_eq (hn : 3 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {a : ℝ}
    {T : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hPr : cliffordPolynomialRealize n P = a • T) {u : EuclideanPoint n} (hu : u ≠ 0) :
    (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
        cliffordCoordinates (sphericalTransformDirac (cliffordPolynomialRealize n P)) u =
      a • cliffordCoordinates (sphericalTransform T) u := by
  rw [cliffordCoordinates_apply, ← map_smul,
    smul_sphericalTransformDirac_of_mem_homogeneousMonogenic hn hP hu, hPr,
    sphericalTransform_smul, map_smul, cliffordCoordinates_apply]

/-- **The adjoint series at one point** [BDS82, 13.12, Definition, pp. 107–108], `n ≥ 3`: for
`Pₖ ∈ M⁺(k)` realizing the Taylor terms `T_k f₁/k!` at `0` of `f₁` monogenic on an open set
containing `B(0, R₂)`, and `Bₖ ∈ M⁺(k)` with `f₂ = ∑ₖ I* Bₖ` on `|y| > R₁`, the series of the
adjoint sums to `(I* (f₁ + f₂))‾(u)` for `1/R₂ < |u| < 1/R₁`: the inner part by 13.10
(`hasSum_sphericalTransform_cliffordTaylorTerm`), the outer by 13.11
(`hasSum_sphericalTransform_smoothInversion_of_hasSum`). -/
theorem hasSum_adjoint_sphericalTransformDirac (hn : 3 ≤ n)
    {f₁ f₂ : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf₁ : CliffordContDiffOn 2 f₁ Ω) (hD₁ : Set.EqOn (smoothDirac f₁) 0 Ω)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R₂ ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {P B : ℕ → CliffordPolynomial n} (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule n k)
    (hPr : ∀ k, cliffordPolynomialRealize n (P k) =
      ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm f₁ 0 k)
    (hBm : ∀ k, B k ∈ homogeneousMonogenicSubmodule n k)
    (hBsum : ∀ y, R₁ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
      (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates f₂ y))
    {u : EuclideanPoint n} (hu₂ : R₂⁻¹ < euclideanNorm u) (hu₁ : euclideanNorm u < R₁⁻¹) :
    HasSum (fun k : ℕ =>
      (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
          cliffordCoordinates (sphericalTransformDirac (cliffordPolynomialRealize n (P k))) u +
        ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
          (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
      (cliffordCoordinates (sphericalTransform fun x => f₁ x + f₂ x) u) := by
  have hu0 : u ≠ 0 := fun h => by
    rw [h, show euclideanNorm (0 : EuclideanPoint n) = 0 by
      simp [euclideanNorm, euclideanNormSq]] at hu₂
    linarith [inv_pos.2 hR₂]
  -- the inner part: the Laurent series of `(I* f₁)‾`
  have h1 : HasSum (fun k : ℕ => (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
      cliffordCoordinates (sphericalTransformDirac (cliffordPolynomialRealize n (P k))) u)
      (cliffordCoordinates (sphericalTransform f₁) u) := by
    convert hasSum_sphericalTransform_cliffordTaylorTerm (by omega) hΩ hf₁ hD₁ hR₂ hB hu0 hu₂
      using 1
    funext k
    exact weighted_sphericalTransformDirac_realize_eq hn (hP k) (hPr k) hu0
  -- the outer part: 13.11
  have h2 : HasSum (fun k : ℕ => ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
      (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
      (cliffordCoordinates (sphericalTransform f₂) u) := by
    convert hasSum_sphericalTransform_smoothInversion_of_hasSum hR₁ hBsum hu0 hu₁ using 1
    funext k
    rw [cliffordCoordinates_apply, ← map_smul,
      smul_sphericalTransformDirac_smoothInversion hn (hBm k) hu0, cliffordCoordinates_apply]
  convert h1.add h2 using 1
  rw [cliffordCoordinates_apply, sphericalTransform_add, map_add, cliffordCoordinates_apply,
    cliffordCoordinates_apply]

/-- **The adjoint through the printed transform** [BDS82, 13.12, Definition, pp. 107–108],
`n ≥ 3`: for `f₁` monogenic on an open set containing `B(0, R₂)`, with Taylor terms
`Pₖ f₁ = T_k/k!` at `0`, and `f₂` monogenic of class `C²` on `|y| > R₁` and vanishing at infinity,
with Laurent terms `Qₖ f₂ = I* Bₖ`, the adjoint
`f̃(u) = ∑ₖ ((m − 1)/(m + 2k − 1)) s(Pₖ f₁)(u) + ∑ₖ ((1 − m)/(m + 2k + 1)) s(Qₖ f₂)(u)`,
`s` the printed transform, `m = n − 1`, converges for `1/R₂ < |u| < 1/R₁` to
`(I* (f₁ + f₂))‾(u)`, right monogenic there. Term by term, by 13.10 and 13.11
(`smul_sphericalTransformDirac_of_mem_homogeneousMonogenic`,
`exists_hasSum_sphericalTransform_smoothInversion_outer`). -/
theorem exists_hasSum_adjoint_sphericalTransformDirac (hn : 3 ≤ n)
    {f₁ f₂ : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf₁ : SmoothMonogenicOnNhd f₁ Ω) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R₂ ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (hf₂ : CliffordContDiffOn 2 f₂ {y | R₁ < euclideanNorm y})
    (hD₂ : Set.EqOn (smoothDirac f₂) 0 {y | R₁ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates f₂) (Filter.cocompact _) (𝓝 0)) :
    ∃ P B : ℕ → CliffordPolynomial n, (∀ k, P k ∈ homogeneousMonogenicSubmodule n k ∧
      B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ k, cliffordPolynomialRealize n (P k) =
        ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm f₁ 0 k) ∧
      (∀ y, R₁ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates f₂ y)) ∧
      SmoothRightMonogenicOnNhd (sphericalTransform fun x => f₁ x + f₂ x)
        {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} ∧
      ∀ u : EuclideanPoint n, R₂⁻¹ < euclideanNorm u → euclideanNorm u < R₁⁻¹ →
        HasSum (fun k : ℕ =>
          (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
              cliffordCoordinates (sphericalTransformDirac (cliffordPolynomialRealize n (P k))) u +
            ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
              (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
          (cliffordCoordinates (sphericalTransform fun x => f₁ x + f₂ x) u) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hs₁, hD₁⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf₁
  have hc₁ : CliffordContDiffOn 2 f₁ Ω := hs₁.cliffordContDiffOn 2
  obtain ⟨P, hP, hPr⟩ := exists_homogeneousMonogenic_realize_eq_smul_cliffordTaylorTerm hn2 hΩ hc₁
    hD₁ (hB (mem_ball_self hR₂)) fun k => ((k.factorial : ℝ))⁻¹
  obtain ⟨B, hBm, hBsum, -⟩ :=
    exists_hasSum_sphericalTransform_smoothInversion_outer hn hR₁ hf₂ hD₂ hlim
  have hΩ₂ : IsOpen {y : EuclideanPoint n | R₁ < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hm₂ := smoothMonogenicOnNhd_of_cliffordContDiffOn hn2 hΩ₂ hf₂ hD₂
  refine ⟨P, B, fun k => ⟨hP k, hBm k⟩, hPr, hBsum, fun u hu => ?_, fun u hu₂ hu₁ =>
    hasSum_adjoint_sphericalTransformDirac hn hΩ hc₁ hD₁ hR₁ hR₂ hB hP hPr hBm hBsum hu₂ hu₁⟩
  -- `u/|u|²` lies in `Ω` and outside `B(0, R₁)`
  obtain ⟨hu0, hux⟩ := inversionMap_mem_euclideanAnnulus (n := n) hR₁ hR₂ hu.1 hu.2
  have hx2 : euclideanNorm (inversionMap u - 0) < R₂ := hux.2
  have hx1 : R₁ < euclideanNorm (inversionMap u - 0) := hux.1
  rw [sub_zero] at hx1 hx2
  have hmem : (euclideanSpaceEquiv n).symm (inversionMap u) ∈
      ball (0 : EuclideanSpace ℝ (Fin n)) R₂ := by
    rw [mem_ball_zero_iff, norm_euclideanSpaceEquiv_symm]; exact hx2
  have hxΩ := hB hmem
  rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at hxΩ
  have hm : SmoothMonogenicOnNhd (fun x => f₁ x + f₂ x) (Ω ∩ {y | R₁ < euclideanNorm y}) :=
    fun x hx => (hf₁ x hx.1).add (hm₂ x hx.2)
  exact hm.sphericalTransform u ⟨hu0, hxΩ, hx1⟩

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The Laurent split read through `(I* ·)‾`**, `n + 1 ≥ 3`: the split `f = f₁ + f₂` of `f`
monogenic of class `C¹` in `R₁ < |x| < R₂` (`exists_laurent_split`), `f₁` monogenic in `B(0, R₂)`
and `f₂` monogenic of class `C²` on `|y| > R₁`, vanishing at infinity, with
`(I* f)‾ = (I* (f₁ + f₂))‾` on the inverted annulus `1/R₂ < |u| < 1/R₁`. -/
theorem exists_laurent_split_sphericalTransform (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 R₁ R₂))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 R₁ R₂)) :
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd f₁ ((𝔢).symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₂) ∧
      CliffordContDiffOn 2 f₂ {y | R₁ < euclideanNorm y} ∧
      EqOn (smoothDirac f₂) 0 {y | R₁ < euclideanNorm y} ∧
      Tendsto (cliffordCoordinates f₂) (Filter.cocompact _) (𝓝 0) ∧
      EqOn f (fun x => f₁ x + f₂ x) (euclideanAnnulus 0 R₁ R₂) ∧
      EqOn (sphericalTransform f) (sphericalTransform fun x => f₁ x + f₂ x)
        {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} := by
  obtain ⟨f₁, f₂, ⟨hc₁, hd₁⟩, ⟨hc₂, hd₂⟩, hlim, heq⟩ := exists_laurent_split hn h1 h12 hf hD
  have hU : IsOpen ((𝔢).symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₂) :=
    isOpen_ball.preimage (𝔢).symm.continuous
  refine ⟨f₁, f₂, smoothMonogenicOnNhd_of_cliffordContDiffOn (by omega) hU hc₁ hd₁, hc₂, hd₂,
    hlim, heq, fun u hu => ?_⟩
  obtain ⟨-, hux⟩ := inversionMap_mem_euclideanAnnulus h1 (h1.trans h12) hu.1 hu.2
  simp only [sphericalTransform, smoothConj, smoothInversion, heq hux]

/-- **The adjoint of a monogenic function in an annulus through the printed transform**
[BDS82, 13.9, 13.12, pp. 107–108], `n + 1 ≥ 3`: for `f` monogenic of class `C¹` in
`R₁ < |x| < R₂`, split `f = f₁ + f₂` into its Laurent parts (`exists_laurent_split`), `Pₖ f₁` the
Taylor terms of `f₁` and `Qₖ f₂ = I* Bₖ` the Laurent terms of `f₂`; the adjoint
`f̃(u) = ∑ₖ ((m − 1)/(m + 2k − 1)) s(Pₖ f₁)(u) + ∑ₖ ((1 − m)/(m + 2k + 1)) s(Qₖ f₂)(u)`,
`s` the printed transform, `m = n`, converges on `1/R₂ < |u| < 1/R₁` to the conjugated inversion
`(I* f)‾(u)`, right monogenic there; and `s f` is right monogenic there (13.9). -/
theorem exists_hasSum_adjoint_sphericalTransformDirac_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 R₁ R₂))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 R₁ R₂)) :
    SmoothRightMonogenicOnNhd (sphericalTransformDirac f)
      {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} ∧
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      EqOn f (fun x => f₁ x + f₂ x) (euclideanAnnulus 0 R₁ R₂) ∧
      ∃ P B : ℕ → CliffordPolynomial (n + 1),
        (∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
          B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
        (∀ k, cliffordPolynomialRealize (n + 1) (P k) =
          ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm f₁ 0 k) ∧
        (∀ y, R₁ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
          (smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) y))
          (cliffordCoordinates f₂ y)) ∧
        SmoothRightMonogenicOnNhd (sphericalTransform f)
          {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} ∧
        ∀ u : EuclideanPoint (n + 1), R₂⁻¹ < euclideanNorm u → euclideanNorm u < R₁⁻¹ →
          HasSum (fun k : ℕ =>
            ((((n + 1 : ℕ) : ℝ) - 2) / (((n + 1 : ℕ) : ℝ) - 2 + 2 * k)) • cliffordCoordinates
                (sphericalTransformDirac (cliffordPolynomialRealize (n + 1) (P k))) u +
              ((2 - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 2 * k)) • cliffordCoordinates
                (sphericalTransformDirac
                  (smoothInversion (cliffordPolynomialRealize (n + 1) (B k)))) u)
            (cliffordCoordinates (sphericalTransform f) u) := by
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  have hA := isOpen_euclideanAnnulus (0 : EuclideanPoint (n + 1)) R₁ R₂
  have hfm := smoothMonogenicOnNhd_of_cliffordContDiffOn_one (by omega) hA hf hD
  refine ⟨smoothRightMonogenicOnNhd_sphericalTransformDirac_annulus hn' h1 h12 hfm, ?_⟩
  obtain ⟨f₁, f₂, hm₁, hc₂, hd₂, hlim, heq, hst⟩ :=
    exists_laurent_split_sphericalTransform hn h1 h12 hf hD
  obtain ⟨P, B, hPB, hPr, hBsum, hmon, hsum⟩ := exists_hasSum_adjoint_sphericalTransformDirac
    (by omega) (isOpen_ball.preimage (𝔢).symm.continuous) hm₁ h1 (h1.trans h12)
    (fun y hy => by simpa using hy) hc₂ hd₂ hlim
  refine ⟨f₁, f₂, heq, P, B, hPB, hPr, hBsum, fun u hu => ?_, fun u hu₂ hu₁ => ?_⟩
  · refine (hmon u hu).congr_of_eventuallyEq ?_
    have hO : IsOpen {u : EuclideanPoint (n + 1) | R₂⁻¹ < euclideanNorm u ∧
        euclideanNorm u < R₁⁻¹} :=
      (isOpen_lt continuous_const continuous_euclideanNorm).inter
        (isOpen_lt continuous_euclideanNorm continuous_const)
    filter_upwards [hO.mem_nhds hu] with v hv
    exact (hst hv).symm
  · rw [cliffordCoordinates_apply, hst ⟨hu₂, hu₁⟩, ← cliffordCoordinates_apply]
    exact hsum u hu₂ hu₁

end CliffordAnalysis

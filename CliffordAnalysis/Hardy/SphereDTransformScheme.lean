/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereConjugateHarmonic
public import CliffordAnalysis.Hardy.PoissonConeLimit
public import CliffordAnalysis.Spherical.FunkHeckeL2
public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic

/-!
# The scheme of the `D`-transforms: Poisson transform, harmonic complement, boundary value

[BDeSE06, §§3–5]: for `f ∈ L²(S^{n−1}; Cl_{0,n})` the Poisson transform `P[f]` is harmonic off the
sphere, `P^int[f]` and `P^ext[f] = K(P^int[f])` are the harmonic functions inside and outside the
ball with `L²` boundary value `f` (unique; outside, vanishing at infinity, `n ≥ 3`), and the
harmonic complement `−Γ[h]` of `P^int[f]`, `h` the potential of [BDeS04, Theorem 3] with `c = 0`,
`C = 0`, is the Poisson transform of the interior `D`-transform `D^int[f]` of [BDeS09, Definition
7.1], which is its boundary value.

## The construction

Each component `Pᵢ f` of `f` along `L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k` is the restriction of a homogeneous
harmonic polynomial `Πᵢ` of degree `deg i` (`k` on `M_k`, `k + 1` on `ω M_k`,
`sphericalDiracPiecePoly`), on which `Γ` is the scalar `−k`, respectively `k + n − 1`. For bounded
multipliers `ν` the series `∑ νᵢ Πᵢ(x)` (`sphereHarmonicSeries`) converges locally uniformly in the
ball, by the pointwise bound `|Πᵢ(ω)| ≤ √(dim H_k/σ) ‖f‖` of `Spherical/SupBound.lean`, so it is
harmonic and may be differentiated term by term (Weierstrass,
`Harmonic/DerivativeConvergence.lean`): `Γ` acts on it by the eigenvalues. Its trace on the sphere
of radius `r < 1` is the multiplier `∑ νᵢ r^{deg i} Pᵢ f`, which tends to `∑ νᵢ Pᵢ f` in `L²`; and
since the Poisson integral at a point of the ball is an inner product with an `L²` kernel and
reproduces harmonic polynomials, it is the series: `P[∑ νᵢ Pᵢ f] = σ ∑ νᵢ Πᵢ`. With
`νᵢ = 1/(n + deg i − 2)` the series is the potential `h`, the integral
`r^{2−n} ∫₀ʳ ρ^{n−3} P[f](ρω) dρ` being taken term by term (dominated convergence), and
`−λᵢ/(n + deg i − 2)` are the multipliers of `D^int`. Outside the ball `P[f] = −K(P^int[f])`, by the
kernel identity `P(x, ζ) = −|x|^{2−n} P(x*, ζ)`.

## Main results

* `ballPoissonIntegral_sphereMultiplierL2`, `spherePoissonTransform_eq_sphereHarmonicSeries` — the
  Poisson transform as the series; `hasSum_spherePoissonTransform` — `P^int[f] = ∑ₖ S_k[f](x)`.
* `harmonicOnNhd_spherePoissonTransform`, `tendsto_cocompact_spherePoissonTransform` — `P[f]` is
  harmonic in `ℝⁿ ∖ S^{n−1}`, `n ≥ 2`, and vanishes at infinity, `n ≥ 3`;
  `not_forall_tendsto_cocompact_spherePoissonTransform_two_printed`,
  `not_forall_tendsto_cocompact_kelvinTransform_spherePoissonTransform_two_printed` — not for
  `n = 2`.
* `tendsto_trace_spherePoissonTransform`, `eq_spherePoissonTransform_of_tendsto` — the interior
  boundary value, and uniqueness.
* `spherePoissonExterior_properties`, `tendsto_cocompact_kelvinTransform_spherePoissonTransform`,
  `eq_kelvinTransform_spherePoissonTransform_of_tendsto`,
  `hasSum_kelvinTransform_spherePoissonTransform` — `P^ext[f]`: harmonic, boundary value `f`,
  vanishing at infinity, unique (the singularity of its Kelvin inversion at `0` being removable),
  `= ∑ₖ K(S_k[f])`.
* `sphericalConjugatePotential_spherePoissonTransform`, `hasSum_spherePoissonPotential`,
  `hasSum_neg_smoothAngular_spherePoissonPotential` — `h = ∑ₖ S_k[f](x)/(n + k − 2)` and
  `−Γ[h] = −∑ₖ Γ S_k[f](x)/(n + k − 2) = P[D^int f]` in the punctured ball, `n ≥ 3`.
* `sphereInteriorHilbert_sphereRestrictL2_of_mem` — `D^int[S|_S] = (−Γ S/(n + k − 2))|_S` on a
  spherical harmonic of degree `k`; `sphereInteriorHilbert_two_conjugate` — for `n = 2` the circular
  Hilbert transform, `D^int[p|_S] = −e₁e₂ q|_S`, `q` the harmonic conjugate of `p`.
* `hasSum_norm_sq_sphereInteriorHilbert`, `hasSum_inner_sphereInteriorHilbert`,
  `hasSum_inner_sphereInteriorHilbert_prod` — the norm and inner-product expansions of the proof of
  [BDeSE06, Theorem 2]; `not_forall_sq_div_lt_one_printed`,
  `not_forall_norm_sphereInteriorHilbert_le_sq_printed` — two printed steps refuted.
* `isOuterSphericalMonogenic_conj_mul` — `x̄ P_k(x)/|x|^{n+2k}` is an outer spherical monogenic.
* `not_harmonicOnNhd_angularConjugate` — the angular conjugate harmonic `v = −ω w` of [BDeS04] is
  not harmonic: for `u = x₁` in `ℝ³` its `e₁`-coordinate `(|x|² − x₁²)/(2|x|) ≥ 0` would extend
  harmonically to the origin with value `0` while having positive mean on the sphere.

The paper's own statements: `Literature/BrackxEtAl2006NewHilbertTransformSphere.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n

/-! ## The polynomial behind each piece of `L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k` -/

theorem exists_sphericalDiracPieceMonogenic (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) :
    ∃ M ∈ homogeneousMonogenicSubmodule n (Sum.elim id id i),
      sphereRestrictL2 n (Sum.elim (fun _ => M) (fun _ => polynomialPosition M) i) =
        (sphericalDiracPiece n i).starProjection f := by
  cases i with
  | inl k => exact Submodule.starProjection_apply_mem (sphericalDiracPiece n (.inl k)) f
  | inr k =>
    obtain ⟨P, ⟨M, hM, rfl⟩, h⟩ :=
      Submodule.starProjection_apply_mem (sphericalDiracPiece n (.inr k)) f
    exact ⟨M, hM, h⟩

/-- The spherical monogenic behind the `i`-th component of `f`: `P(k) f = M|_S` for `i = inl k`,
`Q(k) f = (x M)|_S` for `i = inr k`. -/
def sphericalDiracPieceMonogenic (n : ℕ) (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) :
    CliffordPolynomial n :=
  (exists_sphericalDiracPieceMonogenic i f).choose

/-- The homogeneous harmonic polynomial whose restriction is the `i`-th component of `f`. -/
def sphericalDiracPiecePoly (n : ℕ) (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) : CliffordPolynomial n :=
  Sum.elim (fun _ => sphericalDiracPieceMonogenic n i f)
    (fun _ => polynomialPosition (sphericalDiracPieceMonogenic n i f)) i

theorem sphericalDiracPieceMonogenic_mem (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) :
    sphericalDiracPieceMonogenic n i f ∈ homogeneousMonogenicSubmodule n (Sum.elim id id i) :=
  (exists_sphericalDiracPieceMonogenic i f).choose_spec.1

theorem sphereRestrictL2_sphericalDiracPiecePoly (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) :
    sphereRestrictL2 n (sphericalDiracPiecePoly n i f) =
      (sphericalDiracPiece n i).starProjection f :=
  (exists_sphericalDiracPieceMonogenic i f).choose_spec.2

theorem sphericalDiracPiecePoly_mem (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) :
    sphericalDiracPiecePoly n i f ∈
      homogeneousHarmonicSubmodule n (sphericalDiracPieceDegree i) := by
  have hM := sphericalDiracPieceMonogenic_mem i f
  cases i with
  | inl k =>
    obtain ⟨h₁, h₂⟩ := (mem_homogeneousMonogenicSubmodule _).1 hM
    exact (mem_homogeneousHarmonicSubmodule _).2 ⟨h₁, PolynomialMonogenic.polynomialHarmonic _ h₂⟩
  | inr k =>
    exact (mem_homogeneousHarmonicSubmodule _).2
      ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 hM).1,
        polynomialHarmonic_polynomialPosition hM⟩

theorem sphericalDiracPiecePoly_mem_homogeneous (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) :
    sphericalDiracPiecePoly n i f ∈ homogeneousCliffordSubmodule n (sphericalDiracPieceDegree i) :=
  ((mem_homogeneousHarmonicSubmodule _).1 (sphericalDiracPiecePoly_mem i f)).1

/-- **`Γ` is scalar on the pieces**: `−k` on `M_k`, `k + n − 1` on `x M_k`. -/
theorem polynomialAngular_sphericalDiracPiecePoly (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) :
    polynomialAngular (sphericalDiracPiecePoly n i f) =
      sphericalDiracEigenvalue n i • sphericalDiracPiecePoly n i f := by
  have hM := sphericalDiracPieceMonogenic_mem i f
  obtain ⟨h₁, h₂⟩ := (mem_homogeneousMonogenicSubmodule _).1 hM
  cases i with
  | inl k => exact polynomialAngular_of_homogeneous_monogenic h₁ h₂
  | inr k =>
    have h := polynomialAngular_polynomialPositionPower_odd h₁ h₂ 0
    simpa [polynomialPositionPower, sphericalDiracEigenvalue, sphericalDiracPiecePoly] using h

/-! ## Pointwise bounds -/

theorem cliffordCoordinatesL2_realize_smul_of_mem_homogeneous {d : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (t : ℝ) (y : 𝔼) :
    cliffordCoordinatesL2 (cliffordPolynomialRealize n P) (t • y) =
      t ^ d • cliffordCoordinatesL2 (cliffordPolynomialRealize n P) y := by
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hP]

theorem norm_cliffordCoordinatesL2_realize_sphericalDiracPiecePoly_le (hn : 1 ≤ n)
    (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) (y : 𝔼) :
    ‖cliffordCoordinatesL2 (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)) y‖ ≤
      ‖y‖ ^ sphericalDiracPieceDegree i *
        (sphericalHarmonicSupConst n (sphericalDiracPieceDegree i) * ‖f‖) := by
  set P := sphericalDiracPiecePoly n i f
  set d := sphericalDiracPieceDegree i
  have hc0 : 0 ≤ sphericalHarmonicSupConst n d * ‖f‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hS : ∀ ω : unitSphere n, ‖cliffordCoordinatesL2 (cliffordPolynomialRealize n P)
      (ω : 𝔼)‖ ≤ sphericalHarmonicSupConst n d * ‖f‖ := fun ω => by
    refine (pi_norm_le_iff_of_nonneg hc0).2 fun s => ?_
    rw [Real.norm_eq_abs]
    have h := abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le
      (sphericalDiracPiecePoly_mem i f) ω s
    rw [sphereRestrictL2_sphericalDiracPiecePoly] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _)
      (Real.sqrt_nonneg _))
  obtain ⟨η, hη⟩ := exists_eq_norm_smul_unitSphere hn y
  conv_lhs => rw [hη]
  rw [cliffordCoordinatesL2_realize_smul_of_mem_homogeneous
    (sphericalDiracPiecePoly_mem_homogeneous i f), norm_smul, norm_pow, norm_norm]
  exact mul_le_mul_of_nonneg_left (hS η) (pow_nonneg (norm_nonneg _) _)

theorem summable_pow_sphericalDiracPieceDegree_mul (hn : 0 < n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) (c : ℝ) :
    Summable fun i : ℕ ⊕ ℕ =>
      r ^ sphericalDiracPieceDegree i *
        (sphericalHarmonicSupConst n (sphericalDiracPieceDegree i) * c) := by
  have h := (summable_pow_mul_sphericalHarmonicSupConst (n := n) hn hr0 hr).mul_right c
  refine Summable.sum _ ?_ ?_
  · refine h.congr fun k => ?_
    simp [sphericalDiracPieceDegree, mul_assoc]
  · refine ((summable_nat_add_iff 1).2 h).congr fun k => ?_
    simp [sphericalDiracPieceDegree, mul_assoc]

/-! ## The harmonic series -/

/-- **The harmonic function `∑ᵢ νᵢ Πᵢ(x)`**, `Πᵢ` the homogeneous harmonic polynomial whose
restriction is the `i`-th component of `f`: for `ν = 1` the Poisson integral of `f`, for
`ν = νᵢ` that of the multiplier transform `∑ νᵢ Pᵢ f`. -/
def sphereHarmonicSeries (n : ℕ) (ν : ℕ ⊕ ℕ → ℝ) (f : CliffordSphereL2 n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => (euclideanCliffordCoordinateEquiv n).symm
    (∑' i, ν i •
      cliffordCoordinates (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)) x)

theorem cliffordCoordinatesL2_sphereHarmonicSeries (ν : ℕ ⊕ ℕ → ℝ) (f : CliffordSphereL2 n)
    (y : 𝔼) :
    cliffordCoordinatesL2 (sphereHarmonicSeries n ν f) y =
      ∑' i, ν i • cliffordCoordinatesL2
        (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)) y := by
  simp [sphereHarmonicSeries, cliffordCoordinatesL2, cliffordCoordinates_apply]

theorem tendstoUniformlyOn_sphereHarmonicSeries (hn : 1 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    TendstoUniformlyOn
      (fun t : Finset (ℕ ⊕ ℕ) => fun y => ∑ i ∈ t, ν i • cliffordCoordinatesL2
        (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)) y)
      (cliffordCoordinatesL2 (sphereHarmonicSeries n ν f)) atTop (closedBall (0 : 𝔼) ρ) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hν (.inl 0))
  have hs := summable_pow_sphericalDiracPieceDegree_mul (n := n) (by omega) hρ0 hρ (C * ‖f‖)
  refine (tendstoUniformlyOn_tsum hs fun i y hy => ?_).congr_right fun y _ =>
    (cliffordCoordinatesL2_sphereHarmonicSeries ν f y).symm
  rw [mem_closedBall_zero_iff] at hy
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul (hν i)
    (norm_cliffordCoordinatesL2_realize_sphericalDiracPiecePoly_le hn i f y)
    (norm_nonneg _) hC).trans ?_
  have h1 : ‖y‖ ^ sphericalDiracPieceDegree i ≤ ρ ^ sphericalDiracPieceDegree i :=
    pow_le_pow_left₀ (norm_nonneg _) hy _
  have h2 : 0 ≤ sphericalHarmonicSupConst n (sphericalDiracPieceDegree i) * ‖f‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  calc C * (‖y‖ ^ sphericalDiracPieceDegree i *
          (sphericalHarmonicSupConst n (sphericalDiracPieceDegree i) * ‖f‖))
      ≤ C * (ρ ^ sphericalDiracPieceDegree i *
          (sphericalHarmonicSupConst n (sphericalDiracPieceDegree i) * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) hC
    _ = _ := by ring

theorem hasSum_sphereHarmonicSeries (hn : 1 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) {y : 𝔼} (hy : ‖y‖ < 1) :
    HasSum (fun i => ν i • cliffordCoordinatesL2
        (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)) y)
      (cliffordCoordinatesL2 (sphereHarmonicSeries n ν f) y) := by
  have h := (tendstoUniformlyOn_sphereHarmonicSeries hn hν f (norm_nonneg y) hy).tendsto_at
    (mem_closedBall_zero_iff.2 le_rfl)
  exact h

theorem tendstoLocallyUniformlyOn_sphereHarmonicSeries (hn : 1 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) :
    TendstoLocallyUniformlyOn
      (fun t : Finset (ℕ ⊕ ℕ) => fun y => ∑ i ∈ t, ν i • cliffordCoordinatesL2
        (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)) y)
      (cliffordCoordinatesL2 (sphereHarmonicSeries n ν f)) atTop (ball (0 : 𝔼) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK hKc
  obtain ⟨ρ', hρ', hKρ'⟩ := exists_lt_subset_ball hKc.isClosed hK
  set ρ := max ρ' 0
  have hKρ : K ⊆ closedBall 0 ρ :=
    hKρ'.trans ((ball_subset_ball (le_max_left _ _)).trans ball_subset_closedBall)
  exact (tendstoUniformlyOn_sphereHarmonicSeries hn hν f (le_max_right _ _)
    (max_lt hρ' one_pos)).mono hKρ

/-- The partial sums as polynomials: `∑_{i ∈ t} νᵢ Πᵢ`. -/
def sphereHarmonicPartialPoly (n : ℕ) (ν : ℕ ⊕ ℕ → ℝ) (f : CliffordSphereL2 n)
    (t : Finset (ℕ ⊕ ℕ)) : CliffordPolynomial n :=
  ∑ i ∈ t, ν i • sphericalDiracPiecePoly n i f

theorem cliffordCoordinatesL2_realize_sphereHarmonicPartialPoly (ν : ℕ ⊕ ℕ → ℝ)
    (f : CliffordSphereL2 n) (t : Finset (ℕ ⊕ ℕ)) :
    cliffordCoordinatesL2 (cliffordPolynomialRealize n (sphereHarmonicPartialPoly n ν f t)) =
      fun y => ∑ i ∈ t, ν i • cliffordCoordinatesL2
        (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)) y := by
  funext y
  simp [sphereHarmonicPartialPoly, cliffordCoordinatesL2, cliffordCoordinates_apply, map_sum,
    map_smul, Finset.sum_apply]

theorem polynomialHarmonic_sphereHarmonicPartialPoly (ν : ℕ ⊕ ℕ → ℝ) (f : CliffordSphereL2 n)
    (t : Finset (ℕ ⊕ ℕ)) : PolynomialHarmonic (sphereHarmonicPartialPoly n ν f t) := by
  have h : sphereHarmonicPartialPoly n ν f t ∈
      LinearMap.ker ((polynomialLaplacianLinearMap (n := n)).restrictScalars ℝ) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (by
      rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, polynomialLaplacianLinearMap_apply]
      exact ((mem_homogeneousHarmonicSubmodule _).1 (sphericalDiracPiecePoly_mem i f)).2)
  rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, polynomialLaplacianLinearMap_apply] at h
  exact h

theorem polynomialAngular_sphereHarmonicPartialPoly (ν : ℕ ⊕ ℕ → ℝ) (f : CliffordSphereL2 n)
    (t : Finset (ℕ ⊕ ℕ)) :
    polynomialAngular (sphereHarmonicPartialPoly n ν f t) =
      sphereHarmonicPartialPoly n (fun i => ν i * sphericalDiracEigenvalue n i) f t := by
  rw [← polynomialAngularLinearMap_apply, sphereHarmonicPartialPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, polynomialAngularLinearMap_apply, polynomialAngular_sphericalDiracPiecePoly,
    smul_smul]

theorem harmonicOnNhd_realize_of_polynomialHarmonic {P : CliffordPolynomial n}
    (hP : PolynomialHarmonic P) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (cliffordPolynomialRealize n P))
      Set.univ := fun _ _ =>
  harmonicAt_of_smoothLaplacian_eqOn_zero (Ω := Set.univ)
    ((cliffordPolynomialRealize_smooth P).cliffordContDiff 2).contDiffOn isOpen_univ
    (fun x _ => by rw [smoothLaplacian_cliffordPolynomialRealize, hP, map_zero])
    (Set.mem_univ _)

theorem tendstoLocallyUniformlyOn_realize_sphereHarmonicPartialPoly (hn : 1 ≤ n)
    {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ} (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) :
    TendstoLocallyUniformlyOn
      (fun t => cliffordCoordinatesL2
        (cliffordPolynomialRealize n (sphereHarmonicPartialPoly n ν f t)))
      (cliffordCoordinatesL2 (sphereHarmonicSeries n ν f)) atTop (ball (0 : 𝔼) 1) := by
  simp_rw [cliffordCoordinatesL2_realize_sphereHarmonicPartialPoly]
  exact tendstoLocallyUniformlyOn_sphereHarmonicSeries hn hν f

/-- **The series is harmonic in the ball**, `n ≥ 2`. -/
theorem harmonicOnNhd_sphereHarmonicSeries (hn : 2 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (sphereHarmonicSeries n ν f))
      (ball (0 : 𝔼) 1) :=
  harmonicOnNhd_of_tendstoLocallyUniformlyOn_pi hn isOpen_ball
    (Eventually.of_forall fun t => (harmonicOnNhd_realize_of_polynomialHarmonic
      (polynomialHarmonic_sphereHarmonicPartialPoly ν f t)).mono (Set.subset_univ _))
    (tendstoLocallyUniformlyOn_realize_sphereHarmonicPartialPoly (by omega) hν f)

theorem euclideanSpaceEquiv_preimage_ball :
    (𝔢) ⁻¹' {x : EuclideanPoint n | euclideanNorm x < 1} = ball (0 : 𝔼) 1 := by
  ext y; simp [euclideanNorm_euclideanSpaceEquiv]

/-- A harmonic coordinate representation is a `C²` function with vanishing Laplacian. -/
theorem cliffordContDiffOn_and_smoothLaplacian_of_harmonicOnNhd
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hu : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 u) ((𝔢) ⁻¹' Ω)) :
    CliffordContDiffOn 2 u Ω ∧ Set.EqOn (smoothLaplacian u) 0 Ω := by
  have hcomp : cliffordCoordinates u = cliffordCoordinatesL2 u ∘ (𝔢).symm := by
    funext x; simp [cliffordCoordinatesL2]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h := (hu ((𝔢).symm x) (by simpa using hx)).1
    rw [hcomp]
    exact (h.comp x (𝔢).symm.contDiff.contDiffAt).contDiffWithinAt
  · have h := (hu ((𝔢).symm x) (by simpa using hx)).2.self_of_nhds
    simp only [smoothLaplacian, Pi.zero_apply]
    rw [h]
    simp

theorem cliffordContDiffOn_sphereHarmonicSeries (hn : 2 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) :
    CliffordContDiffOn 2 (sphereHarmonicSeries n ν f) {x | euclideanNorm x < 1} ∧
      Set.EqOn (smoothLaplacian (sphereHarmonicSeries n ν f)) 0 {x | euclideanNorm x < 1} :=
  cliffordContDiffOn_and_smoothLaplacian_of_harmonicOnNhd
    (by rw [euclideanSpaceEquiv_preimage_ball]; exact harmonicOnNhd_sphereHarmonicSeries hn hν f)

/-! ## Derivatives term by term -/

/-- `∂ⱼ g (x)` through the Fréchet derivative of the coordinate representation on `𝔼`. -/
theorem smoothPartial_eq_fderiv_cliffordCoordinatesL2 (j : Fin n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hd : DifferentiableAt ℝ (cliffordCoordinatesL2 g) ((𝔢).symm x)) :
    smoothPartial j g x = (𝔈).symm (fun s =>
      fderiv ℝ (fun y => cliffordCoordinatesL2 g y s) ((𝔢).symm x) ((𝔢).symm (Pi.single j 1))) := by
  have hcomp : (fun y => 𝔈 (g y)) = cliffordCoordinatesL2 g ∘ (𝔢).symm := by
    funext y; simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
  have hd' : DifferentiableAt ℝ (fun y => 𝔈 (g y)) x := by
    rw [hcomp]; exact hd.comp x (𝔢).symm.differentiableAt
  rw [smoothPartial_eq_fderiv j hd']
  congr 1
  funext s
  rw [hcomp, fderiv_comp x hd (𝔢).symm.differentiableAt, ContinuousLinearEquiv.fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply]
  exact fderiv_apply_apply_of_differentiableAt hd _ s

/-- **First derivatives pass to locally uniform limits of harmonic functions**, `n ≥ 2`. -/
theorem tendsto_smoothPartial_apply_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n) {ι : Type*}
    {l : Filter ι} [l.NeBot] {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω)
    (hF : ∀ᶠ t in l, InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (F t)) ((𝔢) ⁻¹' Ω))
    (hlim : TendstoLocallyUniformlyOn (fun t => cliffordCoordinatesL2 (F t))
      (cliffordCoordinatesL2 f) l ((𝔢) ⁻¹' Ω))
    {x : EuclideanPoint n} (hx : x ∈ Ω) (j : Fin n) :
    Tendsto (fun t => 𝔈 (smoothPartial j (F t) x)) l (𝓝 (𝔈 (smoothPartial j f x))) := by
  have hΩ' : IsOpen ((𝔢) ⁻¹' Ω) := hΩ.preimage (𝔢).continuous
  have hx' : (𝔢).symm x ∈ (𝔢) ⁻¹' Ω := by simpa using hx
  have hf := harmonicOnNhd_of_tendstoLocallyUniformlyOn_pi hn hΩ' hF hlim
  have hdiff : ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n},
      InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 g) ((𝔢) ⁻¹' Ω) →
      DifferentiableAt ℝ (cliffordCoordinatesL2 g) ((𝔢).symm x) := fun hg =>
    (hg _ hx').1.differentiableAt (by norm_num)
  rw [smoothPartial_eq_fderiv_cliffordCoordinatesL2 j (hdiff hf)]
  have hcoord : ∀ s : Finset (Fin n), Tendsto (fun t =>
      fderiv ℝ (fun y => cliffordCoordinatesL2 (F t) y s) ((𝔢).symm x) ((𝔢).symm (Pi.single j 1)))
      l (𝓝 (fderiv ℝ (fun y => cliffordCoordinatesL2 f y s) ((𝔢).symm x)
        ((𝔢).symm (Pi.single j 1)))) := fun s => by
    have hFs : ∀ᶠ t in l, InnerProductSpace.HarmonicOnNhd
        (fun y => cliffordCoordinatesL2 (F t) y s) ((𝔢) ⁻¹' Ω) :=
      hF.mono fun t ht => ht.comp_CLM (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Finset (Fin n) => ℝ) s)
    have hls : TendstoLocallyUniformlyOn (fun t y => cliffordCoordinatesL2 (F t) y s)
        (fun y => cliffordCoordinatesL2 f y s) l ((𝔢) ⁻¹' Ω) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
        s).uniformContinuous.comp_tendstoLocallyUniformlyOn hlim
    exact (tendstoLocallyUniformlyOn_fderiv_apply hn hΩ' hFs hls _).tendsto_at hx'
  have hT : Tendsto (fun t => fun s => fderiv ℝ (fun y => cliffordCoordinatesL2 (F t) y s)
      ((𝔢).symm x) ((𝔢).symm (Pi.single j 1))) l
      (𝓝 (fun s => fderiv ℝ (fun y => cliffordCoordinatesL2 f y s) ((𝔢).symm x)
        ((𝔢).symm (Pi.single j 1)))) := tendsto_pi_nhds.2 hcoord
  rw [LinearEquiv.apply_symm_apply]
  refine hT.congr' ?_
  filter_upwards [hF] with t ht
  rw [smoothPartial_eq_fderiv_cliffordCoordinatesL2 j (hdiff ht), LinearEquiv.apply_symm_apply]

/-- **`Γ` passes to locally uniform limits of harmonic functions**, `n ≥ 2`. -/
theorem tendsto_smoothAngular_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n) {ι : Type*}
    {l : Filter ι} [l.NeBot] {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω)
    (hF : ∀ᶠ t in l, InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (F t)) ((𝔢) ⁻¹' Ω))
    (hlim : TendstoLocallyUniformlyOn (fun t => cliffordCoordinatesL2 (F t))
      (cliffordCoordinatesL2 f) l ((𝔢) ⁻¹' Ω))
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    Tendsto (fun t => 𝔈 (smoothAngular (F t) x)) l (𝓝 (𝔈 (smoothAngular f x))) := by
  have hP := fun j => tendsto_smoothPartial_apply_of_tendstoLocallyUniformlyOn hn hΩ hF hlim hx j
  set A : (Fin n → EuclideanCliffordAlgebra n) →ₗ[ℝ] EuclideanCliffordAlgebra n :=
    -((LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) x)).comp
      (∑ j, (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (standardBasisVector j))).comp (LinearMap.proj j))) - ∑ j, x j • LinearMap.proj j
  set T : (Fin n → EuclideanCliffordCoordinates n) →ₗ[ℝ] EuclideanCliffordCoordinates n :=
    (𝔈).toLinearMap ∘ₗ A ∘ₗ LinearMap.pi fun j => (𝔈).symm.toLinearMap ∘ₗ LinearMap.proj j
  have hT : ∀ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      𝔈 (smoothAngular g x) = T (fun j => 𝔈 (smoothPartial j g x)) := fun g => by
    simp [T, A, smoothAngular, smoothDirac, smoothEuler, smul_eq_mul, Finset.mul_sum]
  simp_rw [hT]
  exact (T.continuous_of_finiteDimensional.tendsto _).comp (tendsto_pi_nhds.2 hP)

theorem tendsto_realize_sphereHarmonicPartialPoly (hn : 1 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    Tendsto (fun t => 𝔈 (cliffordPolynomialRealize n (sphereHarmonicPartialPoly n ν f t) x)) atTop
      (𝓝 (𝔈 (sphereHarmonicSeries n ν f x))) := by
  have hx' : (𝔢).symm x ∈ ball (0 : 𝔼) 1 := by
    simpa [norm_euclideanSpaceEquiv_symm] using hx
  have h := (tendstoLocallyUniformlyOn_realize_sphereHarmonicPartialPoly hn hν f).tendsto_at hx'
  simpa [cliffordCoordinatesL2, cliffordCoordinates_apply] using h

/-- **`Γ` acts on the series by the eigenvalues**: `Γ ∑ νᵢ Πᵢ = ∑ νᵢ λᵢ Πᵢ`, `n ≥ 2`. -/
theorem smoothAngular_sphereHarmonicSeries (hn : 2 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C C' : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (hνe : ∀ i, |ν i * sphericalDiracEigenvalue n i| ≤ C')
    (f : CliffordSphereL2 n) {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    smoothAngular (sphereHarmonicSeries n ν f) x =
      sphereHarmonicSeries n (fun i => ν i * sphericalDiracEigenvalue n i) f x := by
  have hΩ : IsOpen {x : EuclideanPoint n | euclideanNorm x < 1} :=
    isOpen_lt continuous_euclideanNorm continuous_const
  have hlim := tendstoLocallyUniformlyOn_realize_sphereHarmonicPartialPoly (by omega) hν f
  rw [← euclideanSpaceEquiv_preimage_ball] at hlim
  have h1 := tendsto_smoothAngular_of_tendstoLocallyUniformlyOn hn hΩ
    (Eventually.of_forall fun t => (harmonicOnNhd_realize_of_polynomialHarmonic
      (polynomialHarmonic_sphereHarmonicPartialPoly ν f t)).mono (Set.subset_univ _)) hlim
    (x := x) hx
  refine (𝔈).injective (tendsto_nhds_unique h1
    ((tendsto_realize_sphereHarmonicPartialPoly (by omega) hνe f hx).congr fun t => ?_))
  rw [← polynomialAngular_sphereHarmonicPartialPoly, cliffordPolynomialRealize_polynomialAngular]

/-! ## Multipliers: linearity in the symbol, norms, limits -/

section Multiplier

variable {ν μ : ℕ ⊕ ℕ → ℝ} {C D : ℝ}

theorem sphereMultiplierL2_sub (hν : ∀ i, |ν i| ≤ C) (hμ : ∀ i, |μ i| ≤ D)
    (f : CliffordSphereL2 n) :
    sphereMultiplierL2 ν f - sphereMultiplierL2 μ f = sphereMultiplierL2 (ν - μ) f := by
  have hνμ : ∀ i, |(ν - μ) i| ≤ C + D := fun i =>
    (abs_sub _ _).trans (add_le_add (hν i) (hμ i))
  refine eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum fun j => ?_
  rw [map_sub, starProjection_sphereMultiplierL2 hν, starProjection_sphereMultiplierL2 hμ,
    starProjection_sphereMultiplierL2 hνμ, Pi.sub_apply, sub_smul]

theorem hasSum_norm_sq_sphereMultiplierL2 (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) :
    HasSum (fun i => ν i ^ 2 * ‖(sphericalDiracPiece n i).starProjection f‖ ^ 2)
      (‖sphereMultiplierL2 ν f‖ ^ 2) := by
  refine (hasSum_norm_sq_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum
    (sphereMultiplierL2 ν f)).congr_fun fun i => ?_
  rw [starProjection_sphereMultiplierL2 hν, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **Strong convergence of multipliers**: if `μ_t → μ` pointwise with `|μ_t| ≤ C`, then
`∑ μ_t(i) Pᵢ f → ∑ μ(i) Pᵢ f` in `L²`. -/
theorem tendsto_sphereMultiplierL2 {ι : Type*} {l : Filter ι} {m : ι → ℕ ⊕ ℕ → ℝ}
    (hm : ∀ᶠ t in l, ∀ i, |m t i| ≤ C) (hμ : ∀ i, |μ i| ≤ C)
    (hlim : ∀ i, Tendsto (fun t => m t i) l (𝓝 (μ i))) (f : CliffordSphereL2 n) :
    Tendsto (fun t => sphereMultiplierL2 (m t) f) l (𝓝 (sphereMultiplierL2 μ f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hμ (.inl 0))
  set p : ℕ ⊕ ℕ → ℝ := fun i => ‖(sphericalDiracPiece n i).starProjection f‖ ^ 2
  have hp := (hasSum_norm_sq_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum
    f).summable
  have hsq : Tendsto (fun t => ‖sphereMultiplierL2 (m t) f - sphereMultiplierL2 μ f‖ ^ 2) l
      (𝓝 0) := by
    have hfin := tendsto_tsum_of_dominated_convergence (𝓕 := l)
      (f := fun t i => (m t i - μ i) ^ 2 * p i) (g := fun _ => (0 : ℝ))
      (bound := fun i => (2 * C) ^ 2 * p i) (hp.mul_left _) (fun i => by
        simpa using ((((hlim i).sub (tendsto_const_nhds (x := μ i))).pow 2).mul_const (p i)))
      (hm.mono fun t ht i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 := abs_sub (m t i) (μ i)
        have h2 : |m t i - μ i| ≤ 2 * C := by linarith [ht i, hμ i]
        calc (m t i - μ i) ^ 2 = |m t i - μ i| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2)
    rw [tsum_zero] at hfin
    refine hfin.congr' ?_
    filter_upwards [hm] with t ht
    have hd : ∀ i, |(m t - μ) i| ≤ C + C := fun i =>
      (abs_sub _ _).trans (add_le_add (ht i) (hμ i))
    rw [sphereMultiplierL2_sub ht hμ]
    exact (hasSum_norm_sq_sphereMultiplierL2 hd f).tsum_eq
  have h := hsq.sqrt
  simp only [Real.sqrt_zero] at h
  exact h.congr fun t => Real.sqrt_sq (norm_nonneg _)

end Multiplier

/-! ## Traces of the series on spheres -/

theorem abs_mul_pow_le_of_abs_le {a C ρ : ℝ} (ha : |a| ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ) :
    |a * ρ ^ d| ≤ C := by
  rw [abs_mul, abs_pow, abs_of_nonneg hρ0]
  exact (mul_le_mul ha (pow_le_one₀ hρ0 hρ1) (pow_nonneg hρ0 _) ((abs_nonneg _).trans ha)).trans_eq
    (mul_one C)

theorem starProjection_sphericalDiracPiece_starProjection {i j : ℕ ⊕ ℕ} (f : CliffordSphereL2 n) :
    (sphericalDiracPiece n i).starProjection ((sphericalDiracPiece n j).starProjection f) =
      if i = j then (sphericalDiracPiece n i).starProjection f else 0 := by
  split_ifs with hij
  · subst hij
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
  · exact starProjection_eq_zero_of_mem sphericalDiracPiece_isHilbertSum.OrthogonalFamily
      (Ne.symm hij) (Submodule.starProjection_apply_mem _ _)

/-- **The trace of the series on the sphere of radius `r < 1` is the multiplier
`∑ νᵢ r^{deg i} Pᵢ f`.** -/
theorem sphereContinuousL2_trace_sphereHarmonicSeries (hn : 1 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n,
      F ω = cliffordCoordinatesL2 (sphereHarmonicSeries n ν f) (r • (ω : 𝔼))) :
    sphereContinuousL2 n F =
      sphereMultiplierL2 (fun i => ν i * r ^ sphericalDiracPieceDegree i) f := by
  have hνr : ∀ i, |ν i * r ^ sphericalDiracPieceDegree i| ≤ C := fun i =>
    abs_mul_pow_le_of_abs_le (hν i) hr0 hr.le _
  -- the restrictions of the partial sums at radius `r` converge uniformly to `F`
  set G : Finset (ℕ ⊕ ℕ) → CliffordPolynomial n := fun t =>
    sphereHarmonicPartialPoly n (fun i => ν i * r ^ sphericalDiracPieceDegree i) f t
  have hS : Tendsto (fun t => sphereRestrictCoord n (G t)) atTop (𝓝 F) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, ← tendstoUniformlyOn_univ]
    have h := (tendstoUniformlyOn_sphereHarmonicSeries hn hν f hr0 hr).comp
      (fun ω : unitSphere n => r • (ω : 𝔼))
    have hpre : (fun ω : unitSphere n => r • (ω : 𝔼)) ⁻¹' closedBall 0 r = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, mem_closedBall_zero_iff, norm_smul,
        mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0, le_refl,
        Set.mem_univ]
    rw [hpre] at h
    refine h.congr (Eventually.of_forall fun t ω _ => ?_) |>.congr_right fun ω _ => (hF ω).symm
    show ∑ i ∈ t, ν i • cliffordCoordinatesL2
        (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)) (r • (ω : 𝔼)) =
      sphereRestrictCoord n (G t) ω
    simp only [G, sphereHarmonicPartialPoly, map_sum, map_smul, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cliffordCoordinatesL2_realize_smul_of_mem_homogeneous
      (sphericalDiracPiecePoly_mem_homogeneous i f), smul_smul]
    rfl
  refine eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum fun i => ?_
  rw [starProjection_sphereMultiplierL2 hνr]
  have hL := (((sphericalDiracPiece n i).starProjection.continuous.tendsto _).comp
    (((sphereContinuousL2 n).continuous.tendsto F).comp hS))
  refine tendsto_nhds_unique hL (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop {i}] with t ht
  simp only [Function.comp_apply, G, sphereHarmonicPartialPoly]
  change _ = (sphericalDiracPiece n i).starProjection (sphereRestrictL2 n _)
  simp only [map_sum, map_smul, sphereRestrictL2_sphericalDiracPiecePoly,
    starProjection_sphericalDiracPiece_starProjection, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.singleton_subset_iff.1 ht, ite_true]

/-- **The interior boundary value of the series**: as `r → 1⁻`, the traces `ω ↦ ∑ νᵢ Πᵢ(rω)`
converge in `L²` to the multiplier transform `∑ νᵢ Pᵢ f`. -/
theorem tendsto_trace_sphereHarmonicSeries (hn : 1 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F r ω = cliffordCoordinatesL2 (sphereHarmonicSeries n ν f) (r • (ω : 𝔼))) :
    Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 (sphereMultiplierL2 ν f)) := by
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT (zero_lt_one' ℝ)
  have h := tendsto_sphereMultiplierL2 (l := 𝓝[<] (1 : ℝ))
    (m := fun r i => ν i * r ^ sphericalDiracPieceDegree i) (C := C)
    (hev.mono fun r hr i => abs_mul_pow_le_of_abs_le (hν i) hr.1.le hr.2.le _) hν
    (fun i => by
      have := ((continuous_pow (sphericalDiracPieceDegree i)).tendsto 1).const_mul (ν i)
      simpa using this.mono_left nhdsWithin_le_nhds) f
  refine h.congr' ?_
  filter_upwards [hev] with r hr
  exact (sphereContinuousL2_trace_sphereHarmonicSeries hn hν f hr.1.le hr.2 (F r)
    (hF r hr.1 hr.2)).symm

/-! ## The Poisson integral as the series -/

/-- The Poisson kernel `(1 − |x|²)/|x − ζ|ⁿ` at a point `x` off the sphere, as a continuous
function of `ζ ∈ S^{n−1}`. -/
def poissonKernelSphereCM {x : EuclideanPoint n} (hx : euclideanNormSq x ≠ 1) :
    C(unitSphere n, ℝ) :=
  ⟨fun u => (1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ n,
    continuous_const.div ((continuous_euclideanNorm.comp (continuous_const.sub
      ((𝔢).continuous.comp continuous_subtype_val))).pow n)
      fun u => pow_ne_zero _ (euclideanNorm_sub_sphere_ne_zero hx u)⟩

/-- The `L²` class `ζ ↦ P(x, ζ) e_s` against which the `s`-th coordinate of the Poisson integral
at `x` is an inner product. -/
def poissonKernelL2 {x : EuclideanPoint n} (hx : euclideanNormSq x ≠ 1) (s : Finset (Fin n)) :
    CliffordSphereL2 n :=
  sphereContinuousL2 n ⟨fun u => poissonKernelSphereCM hx u • Pi.single s 1,
    (poissonKernelSphereCM hx).continuous.smul continuous_const⟩

/-- **The coordinates of the Poisson integral of an `L²` class are inner products**, so the
Poisson integral at a point off the sphere is continuous in the density. -/
theorem ballPoissonIntegral_apply_eq_inner {x : EuclideanPoint n} (hx : euclideanNormSq x ≠ 1)
    (g : CliffordSphereL2 n) (s : Finset (Fin n)) :
    ballPoissonIntegral (sphereL2Clifford g) x s = inner ℝ (poissonKernelL2 hx s) g := by
  have hi := integrable_ballPoissonIntegrand (integrable_coord_sphereL2Clifford g) hx
  rw [ballPoissonIntegral, eval_integral (fun t => (integrable_pi_iff.1 hi) t) s, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sphereContinuousL2_ae_eq (n := n) ⟨fun u => poissonKernelSphereCM hx u •
    Pi.single s 1, (poissonKernelSphereCM hx).continuous.smul continuous_const⟩] with u hu
  rw [poissonKernelL2, hu]
  simp only [ContinuousMap.coe_mk, map_smul, Pi.smul_apply, smul_eq_mul, inner_smul_left,
    poissonKernelSphereCM, RCLike.conj_to_real]
  congr 1
  have h1 : cliffordCoordinatesEuclideanEquiv n (Pi.single s 1) = EuclideanSpace.single s 1 := rfl
  rw [h1, EuclideanSpace.inner_single_left]
  simp [sphereL2Clifford, cliffordEuclideanCoord, cliffordCoordinatesEuclideanEquiv]

theorem continuous_ballPoissonIntegral {x : EuclideanPoint n} (hx : euclideanNormSq x ≠ 1) :
    Continuous fun g : CliffordSphereL2 n => ballPoissonIntegral (sphereL2Clifford g) x := by
  refine continuous_pi fun s => ?_
  simp_rw [ballPoissonIntegral_apply_eq_inner hx]
  exact continuous_const.inner continuous_id

/-- **The Poisson integral reproduces harmonic polynomials**: `P[Q|_S](x) = σ(S^{n−1}) Q(x)` in the
ball, `n ≥ 2` (`ballPoissonIntegral` carries no factor `1/σ`). -/
theorem ballPoissonIntegral_sphereRestrictL2 (hn : 2 ≤ n) {Q : CliffordPolynomial n}
    (hQ : PolynomialHarmonic Q) {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    ballPoissonIntegral (sphereL2Clifford (sphereRestrictL2 n Q)) x =
      (sphereMeasure n).real Set.univ • 𝔈 (cliffordPolynomialRealize n Q x) := by
  set σ := (sphereMeasure n).real Set.univ
  have hx1 : euclideanNormSq x ≠ 1 := euclideanNormSq_ne_one_of_lt hx
  have hσ : σ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hae : sphereL2Clifford (sphereRestrictL2 n Q) =ᵐ[sphereMeasure n] sphereRestrict n Q := by
    filter_upwards [sphereRestrictL2_ae_eq Q] with u hu
    simp [sphereL2Clifford, hu, cliffordEuclideanCoord]
  rw [ballPoissonIntegral_congr_ae hae]
  funext s
  have hv : InnerProductSpace.HarmonicOnNhd
      (fun y => cliffordCoordinatesL2 (cliffordPolynomialRealize n Q) y s) (ball 0 1) :=
    fun y _ => (harmonicOnNhd_realize_of_polynomialHarmonic hQ y (Set.mem_univ _)).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s)
  have hvc : Continuous fun y => cliffordCoordinatesL2 (cliffordPolynomialRealize n Q) y s :=
    (continuous_apply s).comp (((cliffordPolynomialRealize_smooth Q).cliffordContDiff 0
      ).contDiff_cliffordCoordinatesL2.continuous)
  have hx' : (𝔢).symm x ∈ ball (0 : 𝔼) 1 := by
    simpa [norm_euclideanSpaceEquiv_symm] using hx
  have h := eq_poissonIntegral_of_harmonicOnNhd hn hvc.continuousOn hv hx'
  have hi : Integrable (fun u : unitSphere n => ((1 - euclideanNormSq x) /
      euclideanNorm (x - 𝔢 u) ^ n) • 𝔈 (sphereRestrict n Q u)) (sphereMeasure n) := by
    refine integrable_ballPoissonIntegrand ?_ hx1
    exact integrable_sphereMeasure_of_continuous (continuous_sphereCoordinates_sphereRestrict Q)
  rw [ballPoissonIntegral, eval_integral (fun t => (integrable_pi_iff.1 hi) t) s, Pi.smul_apply,
    smul_eq_mul]
  have hval : 𝔈 (cliffordPolynomialRealize n Q x) s =
      cliffordCoordinatesL2 (cliffordPolynomialRealize n Q) ((𝔢).symm x) s := by
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
  rw [hval, h, poissonIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [poisson_eq_poissonKernelFun, ContinuousLinearEquiv.symm_apply_apply]
  have hQu : 𝔈 (sphereRestrict n Q u) s =
      cliffordCoordinatesL2 (cliffordPolynomialRealize n Q) (u : 𝔼) s := by
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, sphereRestrict_apply]
  rw [hQu]
  have hσ' : (sphereMeasure n).real Set.univ ≠ 0 := hσ
  simp only [σ]
  field_simp

/-- **The Poisson integral of a multiplier transform is the series**: in the ball,
`P[∑ νᵢ Pᵢ f](x) = σ(S^{n−1}) ∑ νᵢ Πᵢ(x)`, `n ≥ 2`. -/
theorem ballPoissonIntegral_sphereMultiplierL2 (hn : 2 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    ballPoissonIntegral (sphereL2Clifford (sphereMultiplierL2 ν f)) x =
      (sphereMeasure n).real Set.univ • 𝔈 (sphereHarmonicSeries n ν f x) := by
  have hx1 : euclideanNormSq x ≠ 1 := euclideanNormSq_ne_one_of_lt hx
  have h2 : HasSum (fun i => ballPoissonIntegral (sphereL2Clifford (ν i •
      (sphericalDiracPiece n i).starProjection f)) x)
      (ballPoissonIntegral (sphereL2Clifford (sphereMultiplierL2 ν f)) x) := by
    refine Pi.hasSum.2 fun s => ?_
    simp_rw [ballPoissonIntegral_apply_eq_inner hx1]
    exact (hasSum_sphereMultiplierL2 hν f).mapL (innerSL ℝ (poissonKernelL2 hx1 s))
  have hterm : ∀ i, ballPoissonIntegral (sphereL2Clifford (ν i •
      (sphericalDiracPiece n i).starProjection f)) x = (sphereMeasure n).real Set.univ •
      (ν i • 𝔈 (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) x)) := fun i => by
    rw [← sphereRestrictL2_sphericalDiracPiecePoly, ← map_smul,
      ballPoissonIntegral_sphereRestrictL2 hn ?_ hx, map_smul, Pi.smul_apply, map_smul]
    have h := polynomialHarmonic_sphereHarmonicPartialPoly ν f {i}
    simpa [sphereHarmonicPartialPoly] using h
  have h3 := (hasSum_sphereHarmonicSeries (by omega) hν f (y := (𝔢).symm x)
    (by simpa [norm_euclideanSpaceEquiv_symm] using hx)).const_smul
      ((sphereMeasure n).real Set.univ)
  simp_rw [hterm] at h2
  refine h2.unique ?_
  simpa [cliffordCoordinatesL2, cliffordCoordinates_apply] using h3

theorem sphereMultiplierL2_one (f : CliffordSphereL2 n) : sphereMultiplierL2 (fun _ => 1) f = f :=
  (hasSum_sphereMultiplierL2 (C := 1) (fun _ => (abs_one).le) f).unique
    (by simpa using hasSum_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum f)

/-- **The Poisson integral of `f ∈ L²` is the series of its components**: in the ball,
`P[f](x) = σ(S^{n−1}) ∑ᵢ Πᵢ(x)`, `n ≥ 2`. -/
theorem ballPoissonIntegral_eq_sphereHarmonicSeries (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    ballPoissonIntegral (sphereL2Clifford f) x =
      (sphereMeasure n).real Set.univ • 𝔈 (sphereHarmonicSeries n (fun _ => 1) f x) := by
  have h := ballPoissonIntegral_sphereMultiplierL2 hn (C := 1) (fun _ => (abs_one).le) f hx
  rwa [sphereMultiplierL2_one] at h

theorem sphereHarmonicSeries_neg (ν : ℕ ⊕ ℕ → ℝ) (f : CliffordSphereL2 n) (x : EuclideanPoint n) :
    sphereHarmonicSeries n (fun i => -ν i) f x = -sphereHarmonicSeries n ν f x := by
  simp [sphereHarmonicSeries, neg_smul, tsum_neg]

/-- The multipliers of the potential `h = ∑ Πᵢ/(n + deg i − 2)` of [BDeS04, Theorem 3] with `c = 0`,
`C = 0`. -/
def sphereConjugatePotentialCoeff (n : ℕ) (i : ℕ ⊕ ℕ) : ℝ :=
  ((n : ℝ) + sphericalDiracPieceDegree i - 2)⁻¹

theorem abs_sphereConjugatePotentialCoeff_le (hn : 2 ≤ n) (i : ℕ ⊕ ℕ) :
    |sphereConjugatePotentialCoeff n i| ≤ 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) ≤ sphericalDiracPieceDegree i := Nat.cast_nonneg _
  unfold sphereConjugatePotentialCoeff
  rw [abs_inv, abs_of_nonneg (by linarith)]
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (n : ℝ) + sphericalDiracPieceDegree i - 2 by linarith)
    with h | h
  · rw [← h, inv_zero]; norm_num
  · rcases i with k | k
    · rcases k with _ | k
      · simp only [sphericalDiracPieceDegree, CharP.cast_eq_zero, add_zero] at h ⊢
        have : (n : ℝ) - 2 = 0 ∨ 1 ≤ (n : ℝ) - 2 := by
          rcases Nat.lt_or_ge n 3 with h3 | h3
          · left; have : n = 2 := by omega
            subst this; norm_num
          · right; have : (3 : ℝ) ≤ n := by exact_mod_cast h3
            linarith
        rcases this with h0 | h1
        · rw [h0] at h; exact absurd h (lt_irrefl 0)
        · exact inv_le_one_of_one_le₀ h1
      · simp only [sphericalDiracPieceDegree] at h ⊢
        push_cast at h ⊢
        exact inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    · simp only [sphericalDiracPieceDegree] at h ⊢
      push_cast at h ⊢
      exact inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])

/-- `−λᵢ/(n + deg i − 2)` are the multipliers of `D^int`: `k/(n + k − 2)` on `M_k`, `−1` on
`ω M_k`. -/
theorem neg_sphereConjugatePotentialCoeff_mul_eigenvalue (hn : 2 ≤ n) (i : ℕ ⊕ ℕ) :
    -(sphereConjugatePotentialCoeff n i * sphericalDiracEigenvalue n i) =
      sphereInteriorHilbertCoeff n i := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases i with k | k
  · simp only [sphereConjugatePotentialCoeff, sphericalDiracPieceDegree, sphericalDiracEigenvalue,
      sphereInteriorHilbertCoeff]
    ring
  · simp only [sphereConjugatePotentialCoeff, sphericalDiracPieceDegree, sphericalDiracEigenvalue,
      sphereInteriorHilbertCoeff]
    have : (n : ℝ) + ((k + 1 : ℕ) : ℝ) - 2 ≠ 0 := by
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    field_simp
    push_cast
    ring

/-- **The harmonic complement**: `w = −Γ h`, `h = ∑ Πᵢ/(n + deg i − 2)`, is the series of `D^int f`,
`n ≥ 2`. -/
theorem neg_smoothAngular_sphereHarmonicSeries_potential (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    -smoothAngular (sphereHarmonicSeries n (sphereConjugatePotentialCoeff n) f) x =
      sphereHarmonicSeries n (sphereInteriorHilbertCoeff n) f x := by
  have hb : ∀ i, |sphereConjugatePotentialCoeff n i * sphericalDiracEigenvalue n i| ≤ 1 :=
    fun i => by
      rw [← abs_neg, neg_sphereConjugatePotentialCoeff_mul_eigenvalue hn]
      exact abs_sphereInteriorHilbertCoeff_le hn i
  rw [smoothAngular_sphereHarmonicSeries hn (abs_sphereConjugatePotentialCoeff_le hn) hb f hx,
    ← sphereHarmonicSeries_neg]
  congr 1
  funext i
  exact neg_sphereConjugatePotentialCoeff_mul_eigenvalue hn i

/-- **The harmonic complement is the Poisson integral of `D^int f`**:
`−Γ h = (1/σ) P[D^int f]` in the ball, `n ≥ 2`. -/
theorem neg_smoothAngular_potential_eq_ballPoissonIntegral (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    (sphereMeasure n).real Set.univ •
        𝔈 (-smoothAngular (sphereHarmonicSeries n (sphereConjugatePotentialCoeff n) f) x) =
      ballPoissonIntegral (sphereL2Clifford (sphereInteriorHilbert n f)) x := by
  rw [neg_smoothAngular_sphereHarmonicSeries_potential hn f hx, sphereInteriorHilbert,
    ballPoissonIntegral_sphereMultiplierL2 hn (abs_sphereInteriorHilbertCoeff_le hn) f hx]

/-! ## Outside the ball: the Kelvin inversion -/

theorem continuousOn_sphereHarmonicSeries (hn : 1 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) :
    ContinuousOn (cliffordCoordinatesL2 (sphereHarmonicSeries n ν f)) (ball (0 : 𝔼) 1) :=
  (tendstoLocallyUniformlyOn_realize_sphereHarmonicPartialPoly hn hν f).continuousOn
    (Frequently.of_forall fun _ =>
      ((cliffordPolynomialRealize_smooth _).cliffordContDiff 0).contDiff_cliffordCoordinatesL2
        |>.continuous.continuousOn)

theorem ne_zero_of_one_lt_euclideanNorm {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    x ≠ 0 := by
  rintro rfl
  simp [euclideanNorm, euclideanNormSq] at hx
  linarith

theorem euclideanNorm_inversionMap_lt_one {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    euclideanNorm (inversionMap x) < 1 := by
  rw [euclideanNorm_inversionMap]; exact inv_lt_one_of_one_lt₀ hx

/-- `|x| → ∞` along the cocompact filter of `EuclideanPoint n`. -/
theorem tendsto_euclideanNorm_cocompact :
    Tendsto (fun x : EuclideanPoint n => euclideanNorm x) (cocompact _) atTop := by
  have h := tendsto_norm_cocompact_atTop.comp
    (((𝔢).symm.toHomeomorph.map_cocompact).le : Tendsto (𝔢).symm.toHomeomorph _ _)
  refine h.congr fun x => ?_
  simp [norm_euclideanSpaceEquiv_symm]

theorem exterior_eq_inversionMap_preimage :
    {x : EuclideanPoint n | 1 < euclideanNorm x} =
      {0}ᶜ ∩ inversionMap ⁻¹' {x : EuclideanPoint n | euclideanNorm x < 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
    Set.mem_preimage, euclideanNorm_inversionMap]
  constructor
  · intro h
    exact ⟨ne_zero_of_one_lt_euclideanNorm h, inv_lt_one_of_one_lt₀ h⟩
  · rintro ⟨hx, h⟩
    exact (inv_lt_one₀ (euclideanNorm_pos_of_ne_zero hx)).1 h

/-- **The Kelvin inversion of the series is harmonic outside the closed ball**, `n ≥ 2`. -/
theorem harmonicOnNhd_kelvinTransform_sphereHarmonicSeries (hn : 2 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) :
    InnerProductSpace.HarmonicOnNhd
      (cliffordCoordinatesL2 (kelvinTransform (sphereHarmonicSeries n ν f)))
      ((𝔢) ⁻¹' {x | 1 < euclideanNorm x}) := by
  obtain ⟨h1, h2⟩ := cliffordContDiffOn_sphereHarmonicSeries hn hν f
  rw [exterior_eq_inversionMap_preimage]
  exact kelvinTransform_harmonicOnNhd (isOpen_lt continuous_euclideanNorm continuous_const) h1 h2

/-- `K[u](rω) = r^{2−n} u(ω/r)` for `r > 0`, `|ω| = 1`. -/
theorem kelvinTransform_smul_unitSphere (u : EuclideanPoint n → EuclideanCliffordAlgebra n)
    {r : ℝ} (hr : 0 < r) (ω : unitSphere n) :
    kelvinTransform u (r • 𝔢 ω) = (r ^ 2) ^ ((2 - (n : ℝ)) / 2) • u (r⁻¹ • 𝔢 ω) := by
  have hsq : euclideanNormSq (r • 𝔢 ω) = r ^ 2 := by
    rw [← sq_euclideanNorm, euclideanNorm_smul_euclideanSpaceEquiv hr.le]
  simp only [kelvinTransform, hsq, inversionMap_eq_smul, smul_smul]
  congr 2
  field_simp

theorem sphereMultiplierL2_const_mul {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ} (hν : ∀ i, |ν i| ≤ C) (c : ℝ)
    (f : CliffordSphereL2 n) :
    c • sphereMultiplierL2 ν f = sphereMultiplierL2 (fun i => c * ν i) f := by
  have hcν : ∀ i, |c * ν i| ≤ |c| * C := fun i => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hν i) (abs_nonneg c)
  refine eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum fun j => ?_
  rw [map_smul, starProjection_sphereMultiplierL2 hν, starProjection_sphereMultiplierL2 hcν,
    smul_smul]

/-- **The trace of the Kelvin inversion on the sphere of radius `r > 1`** is the multiplier
`∑ νᵢ r^{2−n−deg i} Pᵢ f`. -/
theorem sphereContinuousL2_trace_kelvinTransform (hn : 1 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) {r : ℝ} (hr : 1 < r)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2
      (kelvinTransform (sphereHarmonicSeries n ν f)) (r • (ω : 𝔼))) :
    sphereContinuousL2 n F = sphereMultiplierL2
      (fun i => (r ^ 2) ^ ((2 - (n : ℝ)) / 2) * (ν i * r⁻¹ ^ sphericalDiracPieceDegree i)) f := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set c := (r ^ 2) ^ ((2 - (n : ℝ)) / 2)
  have hGc : Continuous fun ω : unitSphere n =>
      cliffordCoordinatesL2 (sphereHarmonicSeries n ν f) (r⁻¹ • (ω : 𝔼)) := by
    refine (continuousOn_sphereHarmonicSeries hn hν f).comp_continuous
      (by fun_prop) fun ω => ?_
    rw [mem_ball_zero_iff, norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs,
      abs_inv, abs_of_pos hr0]
    exact inv_lt_one_of_one_lt₀ hr
  set G : C(unitSphere n, EuclideanCliffordCoordinates n) := ⟨_, hGc⟩
  have hFG : F = c • G := by
    ext ω s
    rw [hF ω]
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul,
      kelvinTransform_smul_unitSphere _ hr0, ContinuousMap.smul_apply, G, ContinuousMap.coe_mk]
    rfl
  rw [hFG, map_smul, sphereContinuousL2_trace_sphereHarmonicSeries hn hν f (inv_nonneg.2 hr0.le)
    (inv_lt_one_of_one_lt₀ hr) G (fun ω => rfl), sphereMultiplierL2_const_mul]
  exact fun i =>
    abs_mul_pow_le_of_abs_le (hν i) (inv_nonneg.2 hr0.le) (inv_le_one_of_one_le₀ hr.le) _

/-- **The exterior boundary value**: as `r → 1⁺`, the traces of the Kelvin inversion of the series
converge in `L²` to the multiplier transform `∑ νᵢ Pᵢ f`, `n ≥ 2`. -/
theorem tendsto_trace_kelvinTransform_sphereHarmonicSeries (hn : 2 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2
      (kelvinTransform (sphereHarmonicSeries n ν f)) (r • (ω : 𝔼))) :
    Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 (sphereMultiplierL2 ν f)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
  set m : ℝ → ℕ ⊕ ℕ → ℝ := fun r i =>
    (r ^ 2) ^ ((2 - (n : ℝ)) / 2) * (ν i * r⁻¹ ^ sphericalDiracPieceDegree i)
  have hm : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∀ i, |m r i| ≤ C := hev.mono fun r hr i => by
    have hr0 : 0 < r := zero_lt_one.trans hr
    have h1 : (r ^ 2) ^ ((2 - (n : ℝ)) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hr.le) (by linarith)
    have h2 : |ν i * r⁻¹ ^ sphericalDiracPieceDegree i| ≤ C :=
      abs_mul_pow_le_of_abs_le (hν i) (inv_nonneg.2 hr0.le) (inv_le_one_of_one_le₀ hr.le) _
    simp only [m]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
  have hlim : ∀ i, Tendsto (fun r => m r i) (𝓝[>] 1) (𝓝 (ν i)) := fun i => by
    have hc : ContinuousAt (fun r : ℝ => (r ^ 2) ^ ((2 - (n : ℝ)) / 2) *
        (ν i * r⁻¹ ^ sphericalDiracPieceDegree i)) 1 := by
      refine ContinuousAt.mul ?_ (continuousAt_const.mul ((continuousAt_inv₀ one_ne_zero).pow _))
      exact ((continuous_pow 2).continuousAt).rpow_const (Or.inl (by norm_num))
    have h := hc.tendsto
    simp only [one_pow, Real.one_rpow, inv_one, one_mul, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine (tendsto_sphereMultiplierL2 hm hν hlim f).congr' ?_
  filter_upwards [hev] with r hr
  exact (sphereContinuousL2_trace_kelvinTransform (by omega) hν f hr (F r) (hF r hr)).symm

/-- `|K[u](x)| ≤ |x|^{2−n} sup_{|y| ≤ 1/2} |u(y)|` and so **the Kelvin inversion of the series
vanishes at infinity**, `n ≥ 3`. -/
theorem tendsto_cocompact_kelvinTransform_sphereHarmonicSeries (hn : 3 ≤ n) {ν : ℕ ⊕ ℕ → ℝ}
    {C : ℝ} (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) :
    Tendsto (cliffordCoordinates (kelvinTransform (sphereHarmonicSeries n ν f)))
      (cocompact (EuclideanPoint n)) (𝓝 0) := by
  set u := sphereHarmonicSeries n ν f
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  -- a bound on the closed ball of radius `1/2`
  have hcont : ContinuousOn (cliffordCoordinates u) {y | euclideanNorm y ≤ 1 / 2} := by
    have h := continuousOn_sphereHarmonicSeries (by omega) hν f
    have hcomp : cliffordCoordinates u = cliffordCoordinatesL2 u ∘ (𝔢).symm := by
      funext y; simp [cliffordCoordinatesL2]
    rw [hcomp]
    refine h.comp (𝔢).symm.continuous.continuousOn fun y hy => ?_
    rw [mem_ball_zero_iff, norm_euclideanSpaceEquiv_symm]
    exact lt_of_le_of_lt hy (by norm_num)
  have hK : IsCompact {y : EuclideanPoint n | euclideanNorm y ≤ 1 / 2} := by
    simpa using isCompact_euclideanNorm_sub_le (0 : EuclideanPoint n) (1 / 2)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [euclideanNorm, euclideanNormSq]))
  have hbound : ∀ᶠ x in cocompact (EuclideanPoint n),
      ‖cliffordCoordinates (kelvinTransform u) x‖ ≤ M * (euclideanNorm x)⁻¹ := by
    filter_upwards [tendsto_euclideanNorm_cocompact.eventually_ge_atTop 2] with x hx
    have hx0 : 0 < euclideanNorm x := by linarith
    have hxsq : 0 < euclideanNormSq x := by rw [← sq_euclideanNorm]; positivity
    have hinv : euclideanNorm (inversionMap x) ≤ 1 / 2 := by
      rw [euclideanNorm_inversionMap]
      rw [inv_le_comm₀ hx0 (by norm_num)]
      linarith
    have hu := hM _ hinv
    have hpow : euclideanNormSq x ^ ((2 - (n : ℝ)) / 2) ≤ (euclideanNorm x)⁻¹ := by
      rw [← sq_euclideanNorm, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      push_cast
      linarith
    simp only [cliffordCoordinates_apply, kelvinTransform, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxsq.le _)]
    rw [cliffordCoordinates_apply] at hu
    calc euclideanNormSq x ^ ((2 - (n : ℝ)) / 2) * ‖𝔈 (u (inversionMap x))‖
        ≤ (euclideanNorm x)⁻¹ * M :=
          mul_le_mul hpow hu (norm_nonneg _) (inv_nonneg.2 hx0.le)
      _ = M * (euclideanNorm x)⁻¹ := mul_comm _ _
  refine squeeze_zero_norm' hbound ?_
  simpa using (tendsto_euclideanNorm_cocompact.inv_tendsto_atTop).const_mul M

/-! ## The Poisson transform `P[f]` on `ℝⁿ ∖ S^{n−1}` -/

/-- `(|x|²)^{(2−n)/2} = |x|²/|x|ⁿ` for `x ≠ 0`. -/
theorem euclideanNormSq_rpow_eq {x : EuclideanPoint n} (hx : 0 < euclideanNorm x) :
    euclideanNormSq x ^ ((2 - (n : ℝ)) / 2) = euclideanNorm x ^ 2 / euclideanNorm x ^ n := by
  rw [← sq_euclideanNorm, ← Real.rpow_natCast (euclideanNorm x) 2, ← Real.rpow_mul hx.le,
    show ((2 : ℕ) : ℝ) * ((2 - (n : ℝ)) / 2) = 2 - n by push_cast; ring,
    Real.rpow_sub hx]
  norm_cast

/-- **The Poisson kernel outside the ball**: `P(x, ζ) = −|x|^{2−n} P(x*, ζ)`, `x* = x/|x|²`, so
`P[F](x) = −|x|^{2−n} P[F](x*)` for `|x| > 1`: outside the ball the Poisson integral is minus the
Kelvin inversion of its values inside. -/
theorem ballPoissonIntegral_eq_neg_kelvin (F : unitSphere n → EuclideanCliffordAlgebra n)
    {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    ballPoissonIntegral F x =
      -(euclideanNormSq x ^ ((2 - (n : ℝ)) / 2) • ballPoissonIntegral F (inversionMap x)) := by
  have hx0 : 0 < euclideanNorm x := zero_lt_one.trans hx
  have hx0' : x ≠ 0 := ne_zero_of_one_lt_euclideanNorm hx
  rw [ballPoissonIntegral, ballPoissonIntegral, ← integral_smul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_smul, ← neg_smul]
  congr 1
  have hζ : euclideanNormSq (𝔢 u) = 1 := euclideanNormSq_euclideanSpaceEquiv u
  have hb : 0 < euclideanNorm (x - 𝔢 u) := by
    rcases (euclideanNorm_nonneg (x - 𝔢 u)).lt_or_eq with h | h
    · exact h
    · exfalso
      refine euclideanNorm_sub_sphere_ne_zero ?_ u h.symm
      rw [← sq_euclideanNorm]; nlinarith
  have hstar :
      euclideanNorm (inversionMap x - 𝔢 u) = euclideanNorm (x - 𝔢 u) / euclideanNorm x := by
    rw [euclideanNorm_sub_comm, inversionMap_eq_smul, euclideanNorm_sub_inv_smul hx0' hζ]
  rw [hstar, euclideanNormSq_inversionMap, euclideanNormSq_rpow_eq hx0, ← sq_euclideanNorm]
  have ha : euclideanNorm x ^ n * (euclideanNorm x)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hx0.ne', one_pow]
  field_simp
  linear_combination (euclideanNorm (x - 𝔢 u) ^ n - euclideanNorm x ^ 2 *
    euclideanNorm (x - 𝔢 u) ^ n) * ha

/-- **The Poisson transform** `P[f](x) = (1/a_n) ∫ (1 − |x|²)/|x − ζ|ⁿ f(ζ) dS(ζ)` on `ℝⁿ`
[BDeSE06, §3 (A)], Clifford-valued. -/
def spherePoissonTransform (n : ℕ) (f : CliffordSphereL2 n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (((sphereMeasure n).real Set.univ)⁻¹ • ballPoissonIntegral (sphereL2Clifford f) x)

/-- In the ball the Poisson transform is the series of the components of `f`. -/
theorem spherePoissonTransform_eq_sphereHarmonicSeries (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    spherePoissonTransform n f x = sphereHarmonicSeries n (fun _ => 1) f x := by
  have hσ : (sphereMeasure n).real Set.univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  rw [spherePoissonTransform, ballPoissonIntegral_eq_sphereHarmonicSeries hn f hx, smul_smul,
    inv_mul_cancel₀ hσ, one_smul, LinearEquiv.symm_apply_apply]

/-- Outside the ball the Poisson transform is minus the Kelvin inversion of the series. -/
theorem spherePoissonTransform_eq_neg_kelvinTransform (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    spherePoissonTransform n f x = -kelvinTransform (sphereHarmonicSeries n (fun _ => 1) f) x := by
  have hinv := euclideanNorm_inversionMap_lt_one hx
  have h := spherePoissonTransform_eq_sphereHarmonicSeries hn f hinv
  rw [spherePoissonTransform] at h ⊢
  rw [ballPoissonIntegral_eq_neg_kelvin _ hx, smul_neg, smul_comm, map_neg, map_smul, h]
  rfl

/-- **`P[f]` is harmonic in `ℝⁿ ∖ S^{n−1}`**, `n ≥ 2`. -/
theorem harmonicOnNhd_spherePoissonTransform (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (spherePoissonTransform n f))
      ((𝔢) ⁻¹' {x | euclideanNorm x ≠ 1}) := by
  intro y hy
  rcases lt_or_gt_of_ne (show euclideanNorm (𝔢 y) ≠ 1 from hy) with h | h
  · have hU : IsOpen ((𝔢) ⁻¹' {x : EuclideanPoint n | euclideanNorm x < 1}) :=
      (isOpen_lt continuous_euclideanNorm continuous_const).preimage (𝔢).continuous
    have heq : cliffordCoordinatesL2 (spherePoissonTransform n f) =ᶠ[𝓝 y]
        cliffordCoordinatesL2 (sphereHarmonicSeries n (fun _ => 1) f) := by
      filter_upwards [hU.mem_nhds h] with z hz
      simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
        spherePoissonTransform_eq_sphereHarmonicSeries hn f hz]
    rw [InnerProductSpace.harmonicAt_congr_nhds heq]
    refine harmonicOnNhd_sphereHarmonicSeries (C := 1) hn (fun _ => (abs_one).le) f y ?_
    simpa [euclideanNorm_euclideanSpaceEquiv] using h
  · have hU : IsOpen ((𝔢) ⁻¹' {x : EuclideanPoint n | 1 < euclideanNorm x}) :=
      (isOpen_lt continuous_const continuous_euclideanNorm).preimage (𝔢).continuous
    have heq : cliffordCoordinatesL2 (spherePoissonTransform n f) =ᶠ[𝓝 y]
        -cliffordCoordinatesL2 (kelvinTransform (sphereHarmonicSeries n (fun _ => 1) f)) := by
      filter_upwards [hU.mem_nhds h] with z hz
      simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, Pi.neg_apply,
        spherePoissonTransform_eq_neg_kelvinTransform hn f hz, map_neg]
    rw [InnerProductSpace.harmonicAt_congr_nhds heq]
    exact (harmonicOnNhd_kelvinTransform_sphereHarmonicSeries (C := 1) hn
      (fun _ => (abs_one).le) f y h).neg

/-- **`P[f]` vanishes at infinity**, `n ≥ 3`. -/
theorem tendsto_cocompact_spherePoissonTransform (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    Tendsto (cliffordCoordinates (spherePoissonTransform n f)) (cocompact (EuclideanPoint n))
      (𝓝 0) := by
  have h := (tendsto_cocompact_kelvinTransform_sphereHarmonicSeries (C := 1) hn
    (fun _ => (abs_one).le) f).neg
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_euclideanNorm_cocompact.eventually_gt_atTop 1] with x hx
  simp only [cliffordCoordinates_apply,
    spherePoissonTransform_eq_neg_kelvinTransform (by omega) f hx, map_neg]

/-! ## Uniqueness of the harmonic extensions with given `L²` boundary values -/

/-- The Poisson integral of a continuous density, coordinatewise: `P[G](x)_s = σ · P_ℝ[G_s](x)`. -/
theorem ballPoissonIntegral_sphereContinuousL2_apply
    (G : C(unitSphere n, EuclideanCliffordCoordinates n))
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) (s : Finset (Fin n)) :
    ballPoissonIntegral (sphereL2Clifford (sphereContinuousL2 n G)) x s =
      (sphereMeasure n).real Set.univ * poissonIntegral n (fun ω => G ω s) ((𝔢).symm x) := by
  have hx1 : euclideanNormSq x ≠ 1 := euclideanNormSq_ne_one_of_lt hx
  have hae : sphereL2Clifford (sphereContinuousL2 n G) =ᵐ[sphereMeasure n]
      fun u => (𝔈).symm (G u) := by
    filter_upwards [sphereContinuousL2_ae_eq G] with u hu
    simp [sphereL2Clifford, hu, cliffordEuclideanCoord]
  rw [ballPoissonIntegral_congr_ae hae]
  have hi : Integrable (fun u : unitSphere n => ((1 - euclideanNormSq x) /
      euclideanNorm (x - 𝔢 u) ^ n) • 𝔈 ((𝔈).symm (G u))) (sphereMeasure n) := by
    refine integrable_ballPoissonIntegrand ?_ hx1
    simpa using integrable_sphereMeasure_of_continuous G.continuous
  rw [ballPoissonIntegral, eval_integral (fun t => (integrable_pi_iff.1 hi) t) s, poissonIntegral,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
  rw [poisson_eq_poissonKernelFun, ContinuousLinearEquiv.symm_apply_apply]
  have hσ : (sphereMeasure n).real Set.univ ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact isEmptyElim u
    · exact (sphereMeasure_real_univ_pos hpos).ne'
  field_simp

/-- **Uniqueness inside**: a function harmonic in the ball whose traces `ω ↦ u(rω)` converge in `L²`
to `f` as `r → 1⁻` is the Poisson transform of `f`, `n ≥ 2`. -/
theorem eq_sphereHarmonicSeries_of_tendsto (hn : 2 ≤ n)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 u) (ball (0 : 𝔼) 1))
    (f : CliffordSphereL2 n) (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 u (r • (ω : 𝔼)))
    (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f))
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    u x = sphereHarmonicSeries n (fun _ => 1) f x := by
  set σ := (sphereMeasure n).real Set.univ
  have hσ : σ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hx1 : euclideanNormSq x ≠ 1 := euclideanNormSq_ne_one_of_lt hx
  set y := (𝔢).symm x
  have hy : ‖y‖ < 1 := by rw [norm_euclideanSpaceEquiv_symm]; exact hx
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT (zero_lt_one' ℝ)
  -- the Poisson representation on the ball of radius `r`
  have hrep : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      σ • cliffordCoordinatesL2 u (r • y) =
        ballPoissonIntegral (sphereL2Clifford (sphereContinuousL2 n (F r))) x := fun r hr => by
    funext s
    rw [ballPoissonIntegral_sphereContinuousL2_apply (F r) hx s, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hus : InnerProductSpace.HarmonicOnNhd (fun z => cliffordCoordinatesL2 u z s)
        (ball (0 : 𝔼) r) := fun z hz => (hu z (ball_subset_ball hr.2.le hz)).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s)
    have hcs : ContinuousOn (fun z => cliffordCoordinatesL2 u z s) (closedBall (0 : 𝔼) r) :=
      ((continuous_apply s).comp_continuousOn (hu.continuousOn)).mono
        (closedBall_subset_ball hr.2)
    have hry : r • y ∈ ball (0 : 𝔼) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      exact mul_lt_of_lt_one_right hr.1 hy
    have h := eq_poissonIntegral_ball_of_harmonicOnNhd hn hr.1 (c := 0) hcs hus hry
    simp only [zero_add, sub_zero, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul] at h
    rw [h]
    congr 1
    funext ω
    rw [hF r hr.1 hr.2 ω]
  have h1 : Tendsto (fun r => ballPoissonIntegral (sphereL2Clifford (sphereContinuousL2 n (F r))) x)
      (𝓝[<] 1) (𝓝 (ballPoissonIntegral (sphereL2Clifford f) x)) :=
    ((continuous_ballPoissonIntegral hx1).tendsto f).comp hlim
  have h2 : Tendsto (fun r : ℝ => σ • cliffordCoordinatesL2 u (r • y)) (𝓝[<] 1)
      (𝓝 (σ • cliffordCoordinatesL2 u y)) := by
    have hc : ContinuousAt (cliffordCoordinatesL2 u) y :=
      hu.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy))
    have hs : Tendsto (fun r : ℝ => r • y) (𝓝[<] 1) (𝓝 y) := by
      have hc : Continuous fun r : ℝ => r • y := by fun_prop
      have := hc.tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (hc.tendsto.comp hs).const_smul σ
  have h3 := tendsto_nhds_unique (h2.congr' (hev.mono fun r hr => hrep r hr)) h1
  rw [ballPoissonIntegral_eq_sphereHarmonicSeries hn f hx] at h3
  have h4 := smul_right_injective _ hσ h3
  apply (𝔈).injective
  simpa [y, cliffordCoordinatesL2, cliffordCoordinates_apply] using h4

/-- **Uniqueness outside**, `n ≥ 3`: a function harmonic outside the closed ball, vanishing at
infinity, whose traces `ω ↦ u(rω)` converge in `L²` to `f` as `r → 1⁺`, is the Kelvin inversion of
the Poisson transform of `f`. The Kelvin inversion `K u` is harmonic in the punctured ball and
`|y|^{n−2} K u(y) = u(y*) → 0`, so `0` is a removable singularity; `K u` is then harmonic in the
ball with boundary value `f`. -/
theorem eq_kelvinTransform_sphereHarmonicSeries_of_tendsto (hn : 3 ≤ n)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 u)
      ((𝔢) ⁻¹' {x | 1 < euclideanNorm x}))
    (hinf : Tendsto (cliffordCoordinates u) (cocompact (EuclideanPoint n)) (𝓝 0))
    (f : CliffordSphereL2 n) (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 u (r • (ω : 𝔼)))
    (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f))
    {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    u x = kelvinTransform (sphereHarmonicSeries n (fun _ => 1) f) x := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set Ω := {x : EuclideanPoint n | 1 < euclideanNorm x}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_euclideanNorm
  obtain ⟨hu2, hΔ⟩ := cliffordContDiffOn_and_smoothLaplacian_of_harmonicOnNhd hu
  set v := kelvinTransform u
  have hpre : (𝔢) ⁻¹' ({0}ᶜ ∩ inversionMap ⁻¹' Ω) = ball (0 : 𝔼) 1 \ {0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
      Ω, Set.mem_ofPred_eq, euclideanNorm_inversionMap, Set.mem_sdiff, mem_ball_zero_iff]
    rw [euclideanNorm_euclideanSpaceEquiv, map_eq_zero_iff _ (𝔢).injective]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨(one_lt_inv₀ (norm_pos_iff.2 h0)).1 h1, h0⟩
    · rintro ⟨h1, h0⟩
      exact ⟨h0, (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h1⟩
  have hv : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 v) (ball (0 : 𝔼) 1 \ {0}) := by
    rw [← hpre]; exact kelvinTransform_harmonicOnNhd hΩ hu2 hΔ
  -- the singularity at `0` is removable, coordinatewise
  have hsmall : ∀ s : Finset (Fin n), Tendsto (fun y : 𝔼 => ‖y‖ ^ (n - 2) *
      cliffordCoordinatesL2 v y s) (𝓝[≠] 0) (𝓝 0) := fun s => by
    have h := ((continuous_apply s).tendsto _).comp (hinf.comp tendsto_inversionMap_nhdsNE)
    simp only [Pi.zero_apply] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hpos : 0 < euclideanNorm (𝔢 y) := by rwa [euclideanNorm_euclideanSpaceEquiv]
    simp only [Function.comp_apply, cliffordCoordinatesL2, cliffordCoordinates_apply, v,
      kelvinTransform, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [euclideanNormSq_rpow_eq hpos, euclideanNorm_euclideanSpaceEquiv, ← mul_assoc]
    have hpow : ‖y‖ ^ (n - 2) * (‖y‖ ^ 2 / ‖y‖ ^ n) = 1 := by
      rw [mul_div_assoc', ← pow_add, Nat.sub_add_cancel hn2, div_self (pow_ne_zero _ hy0.ne')]
    rw [hpow, one_mul]
  have hrem : ∀ s : Finset (Fin n), ∃ c : ℝ, InnerProductSpace.HarmonicOnNhd
      (Function.update (fun y => cliffordCoordinatesL2 v y s) 0 c) (ball (0 : 𝔼) 1) := fun s => by
    have hvs : InnerProductSpace.HarmonicOnNhd (fun y => cliffordCoordinatesL2 v y s)
        (ball (0 : 𝔼) 1 \ {0}) := fun y hy => (hv y hy).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s)
    refine exists_harmonicOnNhd_update_of_eq_poissonIntegral (r := 1 / 2) (by norm_num)
      (by norm_num) hvs fun y hy0 hy => ?_
    exact eq_poissonIntegral_of_punctured hn (by norm_num)
      (hvs.mono (Set.sdiff_subset_sdiff_left (closedBall_subset_ball (by norm_num))))
      (hsmall s) hy0 hy
  choose c hc using hrem
  set w : EuclideanPoint n → EuclideanCliffordAlgebra n := Function.update v 0 ((𝔈).symm c)
  have hw : ∀ y : 𝔼, ∀ s, cliffordCoordinatesL2 w y s =
      Function.update (fun y => cliffordCoordinatesL2 v y s) 0 (c s) y := fun y s => by
    by_cases hy : y = 0
    · subst hy; simp [w, cliffordCoordinatesL2, cliffordCoordinates_apply]
    · have hy' : 𝔢 y ≠ 0 := by simpa using hy
      simp [w, cliffordCoordinatesL2, cliffordCoordinates_apply, hy, hy']
  have hwh : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 w) (ball (0 : 𝔼) 1) :=
    fun y hy => harmonicAt_pi fun s => by
      have := hc s y hy
      rwa [show (fun z => cliffordCoordinatesL2 w z s) =
        Function.update (fun z => cliffordCoordinatesL2 v z s) 0 (c s) from funext fun z => hw z s]
  -- the traces of `w`
  have hFc : ∀ r : ℝ, Continuous fun ω : unitSphere n => ((r ^ 2) ^ ((2 - (n : ℝ)) / 2)) •
      F r⁻¹ ω := fun r => by fun_prop
  set G : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n) := fun r => ⟨_, hFc r⟩
  have hG : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      G r ω = cliffordCoordinatesL2 w (r • (ω : 𝔼)) := fun r hr0 hr1 ω => by
    have hne : r • (ω : 𝔼) ≠ 0 := by
      rw [ne_eq, smul_eq_zero, not_or]
      exact ⟨hr0.ne', fun h => by simpa [h] using ω.2⟩
    funext s
    rw [hw, Function.update_of_ne hne]
    simp only [G, ContinuousMap.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [hF r⁻¹ (one_lt_inv₀ hr0 |>.2 hr1) ω]
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, v, map_smul,
      kelvinTransform_smul_unitSphere u hr0, Pi.smul_apply, smul_eq_mul]
  have hGlim : Tendsto (fun r => sphereContinuousL2 n (G r)) (𝓝[<] 1) (𝓝 f) := by
    have hinv : Tendsto (fun r : ℝ => r⁻¹) (𝓝[<] 1) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((continuousAt_inv₀ (one_ne_zero' ℝ)).tendsto)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
        exact (one_lt_inv₀ hr.1).2 hr.2
    have hc : Tendsto (fun r : ℝ => (r ^ 2) ^ ((2 - (n : ℝ)) / 2)) (𝓝[<] 1) (𝓝 1) := by
      have h := ((continuous_pow 2).continuousAt (x := (1 : ℝ))).rpow_const
        (p := (2 - (n : ℝ)) / 2) (Or.inl (by norm_num))
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have h := hc.smul (hlim.comp hinv)
    rw [one_smul] at h
    refine h.congr fun r => ?_
    simp only [Function.comp_apply, G]
    rw [← map_smul]
    rfl
  -- conclusion
  have hx0 := ne_zero_of_one_lt_euclideanNorm hx
  have hxinv := euclideanNorm_inversionMap_lt_one hx
  have hxinv0 : inversionMap x ≠ 0 := fun h => by
    have h1 := euclideanNorm_inversionMap x
    rw [h] at h1
    have h0 : euclideanNorm (0 : EuclideanPoint n) = 0 := by simp [euclideanNorm, euclideanNormSq]
    rw [h0] at h1
    exact (inv_ne_zero (zero_lt_one.trans hx).ne') h1.symm
  have hwx := eq_sphereHarmonicSeries_of_tendsto hn2 hwh f G hG hGlim hxinv
  rw [show w (inversionMap x) = v (inversionMap x) from Function.update_of_ne hxinv0 _ _] at hwx
  rw [← kelvinTransform_kelvinTransform (u := u) hx0]
  change euclideanNormSq x ^ ((2 - (n : ℝ)) / 2) • v (inversionMap x) = _
  rw [hwx]
  rfl

/-! ## Grouping by degree: the spherical harmonics `S_k[f]` -/

/-- **The homogeneous harmonic polynomial `S_k[f](x)`** whose restriction is the projection
`S(k) f` of `f` onto the Clifford-valued spherical harmonics of degree `k`:
`S_0 = P_0`, `S_{k+1} = P_{k+1} + Q_k`. -/
def sphericalHarmonicComponentPoly (n : ℕ) : ℕ → CliffordSphereL2 n → CliffordPolynomial n
  | 0, f => sphericalDiracPiecePoly n (.inl 0) f
  | k + 1, f => sphericalDiracPiecePoly n (.inl (k + 1)) f + sphericalDiracPiecePoly n (.inr k) f

theorem sphericalHarmonicComponentPoly_mem (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalHarmonicComponentPoly n k f ∈ homogeneousHarmonicSubmodule n k := by
  rcases k with _ | k
  · exact sphericalDiracPiecePoly_mem (.inl 0) f
  · exact Submodule.add_mem _ (sphericalDiracPiecePoly_mem (.inl (k + 1)) f)
      (sphericalDiracPiecePoly_mem (.inr k) f)

theorem sphereRestrictL2_sphericalHarmonicComponentPoly (k : ℕ) (f : CliffordSphereL2 n) :
    sphereRestrictL2 n (sphericalHarmonicComponentPoly n k f) =
      cliffordSphericalHarmonicProjection n k f := by
  rcases k with _ | k
  · rw [cliffordSphericalHarmonicProjection_zero_apply]
    exact sphereRestrictL2_sphericalDiracPiecePoly (.inl 0) f
  · rw [cliffordSphericalHarmonicProjection_succ_apply, sphericalHarmonicComponentPoly, map_add,
      sphereRestrictL2_sphericalDiracPiecePoly, sphereRestrictL2_sphericalDiracPiecePoly]
    rfl

/-- Regrouping a series over `ℕ ⊕ ℕ` by degree: `M_0`; `M_{k+1}` with `ω M_k`. -/
theorem hasSum_sphericalDiracPiece_degree {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : ℕ ⊕ ℕ → E} {a : E} (h : HasSum g a) :
    HasSum (fun k => Nat.casesOn k (g (.inl 0)) fun k => g (.inl (k + 1)) + g (.inr k)) a := by
  have h1 : Summable (g ∘ Sum.inl) := h.summable.comp_injective Sum.inl_injective
  have h2 : Summable (g ∘ Sum.inr) := h.summable.comp_injective Sum.inr_injective
  have ha : a = (∑' k, g (.inl k)) + ∑' k, g (.inr k) :=
    h.unique (h1.hasSum.sum h2.hasSum)
  set c : ℕ → E := fun k => Nat.casesOn k 0 fun k => g (.inr k)
  have hc : HasSum c (∑' k, g (.inr k)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    have h2' := h2.hasSum
    simp only [Function.comp_def] at h2'
    simpa [c] using h2'
  rw [ha]
  refine (h1.hasSum.add hc).congr_fun fun k => ?_
  rcases k with _ | k <;> simp [c]

theorem summable_norm_sphereHarmonicSeries_terms (hn : 1 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) {y : 𝔼} (hy : ‖y‖ < 1) :
    Summable fun i => ‖ν i • cliffordCoordinatesL2
      (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)) y‖ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hν (.inl 0))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    ((summable_pow_sphericalDiracPieceDegree_mul (n := n) (by omega) (norm_nonneg y) hy
      (‖f‖)).mul_left C)
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul (hν i) (norm_cliffordCoordinatesL2_realize_sphericalDiracPiecePoly_le hn i f y)
    (norm_nonneg _) hC).trans_eq ?_
  ring

/-- **The series by degree**: for multipliers depending on the degree only,
`∑ᵢ μ(deg i) Πᵢ(x) = ∑ₖ μ(k) S_k[f](x)`. -/
theorem hasSum_sphericalHarmonicComponentPoly (hn : 1 ≤ n) {μ : ℕ → ℝ} {C : ℝ}
    (hμ : ∀ k, |μ k| ≤ C) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    HasSum (fun k => μ k • 𝔈 (cliffordPolynomialRealize n (sphericalHarmonicComponentPoly n k f) x))
      (𝔈 (sphereHarmonicSeries n (fun i => μ (sphericalDiracPieceDegree i)) f x)) := by
  have hy : ‖(𝔢).symm x‖ < 1 := by rwa [norm_euclideanSpaceEquiv_symm]
  have hν : ∀ i, |μ (sphericalDiracPieceDegree i)| ≤ C := fun i => hμ _
  have h := hasSum_sphericalDiracPiece_degree (hasSum_sphereHarmonicSeries hn hν f hy)
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h
  refine h.congr_fun fun k => ?_
  rcases k with _ | k
  · rfl
  · simp only [sphericalHarmonicComponentPoly, map_add, Pi.add_apply, smul_add,
      sphericalDiracPieceDegree]

/-- **The harmonic complement by degree**: `−Γ S_k/(n + k − 2)` regroups the series of `D^int f`:
`∑ₖ −Γ(S_k[f])(x)/(n + k − 2) = ∑ᵢ cᵢ Πᵢ(x)`, `cᵢ` the multipliers of `D^int`, `n ≥ 2`. -/
theorem hasSum_neg_polynomialAngular_sphericalHarmonicComponentPoly (hn : 2 ≤ n)
    (f : CliffordSphereL2 n) {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    HasSum (fun k : ℕ => -(((n : ℝ) + k - 2)⁻¹ • 𝔈 (cliffordPolynomialRealize n
        (polynomialAngular (sphericalHarmonicComponentPoly n k f)) x)))
      (𝔈 (sphereHarmonicSeries n (sphereInteriorHilbertCoeff n) f x)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : ‖(𝔢).symm x‖ < 1 := by rwa [norm_euclideanSpaceEquiv_symm]
  have hν := abs_sphereInteriorHilbertCoeff_le hn
  have h := hasSum_sphericalDiracPiece_degree (hasSum_sphereHarmonicSeries (by omega) hν f hy)
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h
  refine h.congr_fun fun k => ?_
  rcases k with _ | k
  · simp only [sphericalHarmonicComponentPoly, polynomialAngular_sphericalDiracPiecePoly,
      sphericalDiracEigenvalue, sphereInteriorHilbertCoeff]
    simp
  · simp only [sphericalHarmonicComponentPoly, polynomialAngular_add,
      polynomialAngular_sphericalDiracPiecePoly, map_add, map_smul, Pi.add_apply,
      Pi.smul_apply, smul_add, sphericalDiracEigenvalue, sphereInteriorHilbertCoeff, neg_add,
      smul_smul, ← neg_smul]
    have h1 : (n : ℝ) + ((k + 1 : ℕ) : ℝ) - 2 ≠ 0 := by
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    congr 1
    · congr 1
      push_cast
      field_simp
    · congr 1
      push_cast at h1 ⊢
      field_simp
      ring

/-! ## The potential `h` of [BDeS04, Theorem 3] with `c = 0`, `C = 0` -/

/-- **The potential of the Poisson transform**: for `0 < |x| < 1`, coordinatewise,
`h(x) = r^{2−n} ∫₀ʳ ρ^{n−3} P[f](ρω) dρ = ∑ᵢ Πᵢ(x)/(n + deg i − 2)`, `n ≥ 3`: the integral of the
series term by term (dominated convergence), each term by `sphericalConjugatePotential_homogeneous`.
-/
theorem sphericalConjugatePotential_spherePoissonTransform (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx0 : x ≠ 0) (hx : euclideanNorm x < 1) (s : Finset (Fin n)) :
    sphericalConjugatePotential (fun y => 𝔈 (spherePoissonTransform n f y) s) (fun _ => 0) 0 x =
      𝔈 (sphereHarmonicSeries n (sphereConjugatePotentialCoeff n) f x) s := by
  have hn2 : 2 ≤ n := by omega
  set r := euclideanNorm x with hrdef
  have hr : 0 < r := euclideanNorm_pos_of_ne_zero hx0
  set a : ℕ ⊕ ℕ → ℝ := fun i => 𝔈 (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) x) s
  set ui : ℕ ⊕ ℕ → EuclideanPoint n → ℝ := fun i y =>
    𝔈 (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) y) s
  have hhom : ∀ i y, ∀ t : ℝ, 0 < t → ui i (t • y) = t ^ sphericalDiracPieceDegree i * ui i y :=
    fun i y t _ => by
      simp only [ui, cliffordPolynomialRealize_smul_of_mem_homogeneous
        (sphericalDiracPiecePoly_mem_homogeneous i f), map_smul, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i, sphericalConjugatePotential (ui i) (fun _ => 0) 0 x =
      sphereConjugatePotentialCoeff n i * a i := fun i => by
    rw [sphericalConjugatePotential_homogeneous (by omega) (hhom i) hx0,
      sphereConjugatePotentialCoeff]
    simp only [a, ui]
    ring
  -- the coordinates of the series and their summability
  have hS : ∀ y : EuclideanPoint n, euclideanNorm y < 1 →
      HasSum (fun i => ui i y) (𝔈 (spherePoissonTransform n f y) s) := fun y hy => by
    have hy' : ‖(𝔢).symm y‖ < 1 := by rwa [norm_euclideanSpaceEquiv_symm]
    have h := hasSum_sphereHarmonicSeries (C := 1) (by omega) (fun _ => (abs_one).le) f hy'
    have h' := h.mapL (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s)
    rw [spherePoissonTransform_eq_sphereHarmonicSeries hn2 f hy]
    simpa [ui, cliffordCoordinatesL2, cliffordCoordinates_apply, Function.comp_def] using h'
  have hsum : Summable fun i => |a i| := by
    have hy' : ‖(𝔢).symm x‖ < 1 := by rwa [norm_euclideanSpaceEquiv_symm]
    refine (summable_norm_sphereHarmonicSeries_terms (C := 1) (by omega) (fun _ => (abs_one).le)
      f hy').of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
    rw [one_smul]
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ s)
    simp [a, cliffordCoordinatesL2, cliffordCoordinates_apply, Real.norm_eq_abs]
  -- the integrals
  have hpt : ∀ ρ ∈ Set.uIoc (0 : ℝ) r, euclideanNorm ((ρ / r) • x) < 1 ∧ 0 < ρ / r ∧ ρ / r ≤ 1 :=
    fun ρ hρ => by
      rw [Set.uIoc_of_le hr.le] at hρ
      have h1 : 0 < ρ / r := div_pos hρ.1 hr
      have h2 : ρ / r ≤ 1 := (div_le_one hr).2 hρ.2
      refine ⟨?_, h1, h2⟩
      rw [euclideanNorm_smul, abs_of_pos h1, div_mul_cancel₀ _ hr.ne']
      exact lt_of_le_of_lt hρ.2 hx
  have hpow : ∀ ρ ∈ Set.uIoc (0 : ℝ) r, |ρ ^ ((n : ℤ) - 3)| ≤ 1 := fun ρ hρ => by
    rw [Set.uIoc_of_le hr.le] at hρ
    have h0 : 0 ≤ ρ := hρ.1.le
    have h1 : ρ ≤ 1 := hρ.2.trans hx.le
    rw [show (n : ℤ) - 3 = ((n - 3 : ℕ) : ℤ) by omega, zpow_natCast,
      abs_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_one₀ h0 h1
  have hint : HasSum (fun i => ∫ ρ in (0 : ℝ)..r, ρ ^ ((n : ℤ) - 3) * ui i ((ρ / r) • x))
      (∫ ρ in (0 : ℝ)..r, ρ ^ ((n : ℤ) - 3) *
        (fun y => 𝔈 (spherePoissonTransform n f y) s) ((ρ / r) • x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => |a i|) ?_ ?_
      (Eventually.of_forall fun _ _ => hsum) intervalIntegrable_const ?_
    · intro i
      refine Continuous.aestronglyMeasurable ?_
      have hz : Continuous fun ρ : ℝ => ρ ^ ((n : ℤ) - 3) := by
        rw [show (n : ℤ) - 3 = ((n - 3 : ℕ) : ℤ) by omega]
        simp only [zpow_natCast]
        fun_prop
      refine hz.mul ?_
      simp only [ui]
      have hc := ((cliffordPolynomialRealize_smooth
        (sphericalDiracPiecePoly n i f)).cliffordContDiff 0).continuous
      exact (continuous_apply s).comp (hc.comp (by fun_prop))
    · intro i
      refine Eventually.of_forall fun ρ hρ => ?_
      obtain ⟨-, h1, h2⟩ := hpt ρ hρ
      rw [Real.norm_eq_abs, abs_mul, hhom i x _ h1, abs_mul, abs_pow, abs_of_pos h1]
      have h3 : (ρ / r) ^ sphericalDiracPieceDegree i ≤ 1 := pow_le_one₀ h1.le h2
      calc |ρ ^ ((n : ℤ) - 3)| * ((ρ / r) ^ sphericalDiracPieceDegree i * |ui i x|)
          ≤ 1 * (1 * |ui i x|) := by gcongr; exact hpow ρ hρ
        _ = |a i| := by simp [a, ui]
    · refine Eventually.of_forall fun ρ hρ => ?_
      exact (hS _ (hpt ρ hρ).1).mul_left _
  have hpot := hint.mul_left (r ^ (2 - (n : ℤ)))
  have hpot' : HasSum (fun i => sphereConjugatePotentialCoeff n i * a i)
      (sphericalConjugatePotential (fun y => 𝔈 (spherePoissonTransform n f y) s)
        (fun _ => 0) 0 x) := by
    simp only [sphericalConjugatePotential, add_zero]
    refine hpot.congr_fun fun i => ?_
    rw [← hterm i, sphericalConjugatePotential, add_zero]
  have hy' : ‖(𝔢).symm x‖ < 1 := by rwa [norm_euclideanSpaceEquiv_symm]
  have hR := hasSum_sphereHarmonicSeries (by omega) (abs_sphereConjugatePotentialCoeff_le hn2) f hy'
  have hR' := hR.mapL (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s)
  refine hpot'.unique ?_
  simpa [a, cliffordCoordinatesL2, cliffordCoordinates_apply, Function.comp_def] using hR'

/-- The Poisson transform of a multiplier transform is the series. -/
theorem spherePoissonTransform_sphereMultiplierL2 (hn : 2 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    spherePoissonTransform n (sphereMultiplierL2 ν f) x = sphereHarmonicSeries n ν f x := by
  have hσ : (sphereMeasure n).real Set.univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  rw [spherePoissonTransform, ballPoissonIntegral_sphereMultiplierL2 hn hν f hx, smul_smul,
    inv_mul_cancel₀ hσ, one_smul, LinearEquiv.symm_apply_apply]

/-- The potential `h` of [BDeS04, Theorem 3] for the (Clifford-valued) Poisson transform, `c = 0`,
`C = 0`, taken coordinatewise. -/
def spherePoissonPotential (n : ℕ) (f : CliffordSphereL2 n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm fun s =>
    sphericalConjugatePotential (fun y => euclideanCliffordCoordinateEquiv n
      (spherePoissonTransform n f y) s) (fun _ => 0) 0 x

theorem spherePoissonPotential_eq (hn : 3 ≤ n) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx0 : x ≠ 0) (hx : euclideanNorm x < 1) :
    spherePoissonPotential n f x =
      sphereHarmonicSeries n (sphereConjugatePotentialCoeff n) f x := by
  apply (𝔈).injective
  funext s
  rw [spherePoissonPotential, LinearEquiv.apply_symm_apply,
    sphericalConjugatePotential_spherePoissonTransform hn f hx0 hx]

/-- **The harmonic complement of `P^int[f]`**: `w = −Γ[h]` is the Poisson transform of `D^int f`
in the punctured ball, `n ≥ 3`. -/
theorem neg_smoothAngular_spherePoissonPotential (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx0 : x ≠ 0) (hx : euclideanNorm x < 1) :
    -smoothAngular (spherePoissonPotential n f) x =
      spherePoissonTransform n (sphereInteriorHilbert n f) x := by
  have hU : IsOpen {y : EuclideanPoint n | y ≠ 0 ∧ euclideanNorm y < 1} :=
    isOpen_compl_singleton.inter (isOpen_lt continuous_euclideanNorm continuous_const)
  have heq : spherePoissonPotential n f =ᶠ[𝓝 x]
      sphereHarmonicSeries n (sphereConjugatePotentialCoeff n) f := by
    filter_upwards [hU.mem_nhds ⟨hx0, hx⟩] with y hy
    exact spherePoissonPotential_eq hn f hy.1 hy.2
  rw [smoothAngular_congr_of_eventuallyEq heq,
    neg_smoothAngular_sphereHarmonicSeries_potential (by omega) f hx, sphereInteriorHilbert,
    spherePoissonTransform_sphereMultiplierL2 (by omega) (abs_sphereInteriorHilbertCoeff_le
      (by omega)) f hx]

/-! ## The norm and the inner products of `D^int f` through the spherical monogenic expansion -/

/-- Regrouping a series over `ℕ ⊕ ℕ` by index: `Pₖ` with `Qₖ`. -/
theorem hasSum_sum_inl_add_inr {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : ℕ ⊕ ℕ → E} {a : E} (h : HasSum g a) :
    HasSum (fun k => g (.inl k) + g (.inr k)) a := by
  have h1 : Summable (g ∘ Sum.inl) := h.summable.comp_injective Sum.inl_injective
  have h2 : Summable (g ∘ Sum.inr) := h.summable.comp_injective Sum.inr_injective
  rw [h.unique (h1.hasSum.sum h2.hasSum)]
  exact h1.hasSum.add h2.hasSum

theorem inner_sphericalDiracPiece_eq_zero {i j : ℕ ⊕ ℕ} (hij : i ≠ j) (x y : CliffordSphereL2 n) :
    inner ℝ ((sphericalDiracPiece n i).starProjection x)
      ((sphericalDiracPiece n j).starProjection y) = 0 :=
  (sphericalDiracPiece_isHilbertSum.OrthogonalFamily.isOrtho hij).inner_eq
    (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)

/-- **[BDeSE06, proof of Theorem 2]**: `‖D^int f‖² = ∑ₖ (k/(n + k − 2))² ‖Pₖ f‖² + ‖Qₖ f‖²`,
`n ≥ 2`. -/
theorem hasSum_norm_sq_sphereInteriorHilbert (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    HasSum (fun k : ℕ => ((k : ℝ) / ((n : ℝ) + k - 2)) ^ 2 *
        ‖(sphericalDiracPiece n (.inl k)).starProjection f‖ ^ 2 +
        ‖(sphericalDiracPiece n (.inr k)).starProjection f‖ ^ 2)
      (‖sphereInteriorHilbert n f‖ ^ 2) := by
  have h := hasSum_norm_sq_sphereMultiplierL2 (abs_sphereInteriorHilbertCoeff_le hn) f
  refine (hasSum_sum_inl_add_inr h).congr_fun fun k => ?_
  simp [sphereInteriorHilbertCoeff]

/-- **[BDeSE06, proof of Theorem 2]**: `‖D^int f‖² = ∑ₖ ⟨cₖPₖf − Qₖf, cₖPₖf − Qₖf⟩`. -/
theorem hasSum_inner_self_sphereInteriorHilbert (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    HasSum (fun k : ℕ => inner ℝ
        (((k : ℝ) / ((n : ℝ) + k - 2)) • (sphericalDiracPiece n (.inl k)).starProjection f -
          (sphericalDiracPiece n (.inr k)).starProjection f)
        (((k : ℝ) / ((n : ℝ) + k - 2)) • (sphericalDiracPiece n (.inl k)).starProjection f -
          (sphericalDiracPiece n (.inr k)).starProjection f))
      (‖sphereInteriorHilbert n f‖ ^ 2) := by
  refine (hasSum_norm_sq_sphereInteriorHilbert hn f).congr_fun fun k => ?_
  have h0 := inner_sphericalDiracPiece_eq_zero (n := n) (i := .inl k) (j := .inr k) (by simp) f f
  rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, norm_smul, inner_smul_left, h0, mul_pow,
    Real.norm_eq_abs, sq_abs]
  simp

/-- **[BDeSE06, proof of Theorem 2]**: `⟨D^int f, g⟩ = ∑ₖ cₖ ⟨Pₖf, Pₖg⟩ − ⟨Qₖf, Qₖg⟩`, `n ≥ 2`. -/
theorem hasSum_inner_sphereInteriorHilbert (hn : 2 ≤ n) (f g : CliffordSphereL2 n) :
    HasSum (fun k : ℕ => ((k : ℝ) / ((n : ℝ) + k - 2)) *
        inner ℝ ((sphericalDiracPiece n (.inl k)).starProjection f)
          ((sphericalDiracPiece n (.inl k)).starProjection g) -
        inner ℝ ((sphericalDiracPiece n (.inr k)).starProjection f)
          ((sphericalDiracPiece n (.inr k)).starProjection g))
      (inner ℝ (sphereInteriorHilbert n f) g) := by
  have hν := abs_sphereInteriorHilbertCoeff_le hn
  have h := hasSum_inner_starProjection_of_isHilbertSum (𝕜 := ℝ) sphericalDiracPiece_isHilbertSum
    (sphereInteriorHilbert n f) g
  simp_rw [sphereInteriorHilbert, starProjection_sphereMultiplierL2 hν, inner_smul_left] at h
  refine (hasSum_sum_inl_add_inr h).congr_fun fun k => ?_
  simp [sphereInteriorHilbertCoeff, sub_eq_add_neg]

/-- **[BDeSE06, proof of Theorem 2]**, the double sums:
`⟨D^int f, g⟩ = ∑ₖ ∑ₗ ⟨cₖPₖf − Qₖf, Pₗg + Qₗg⟩ = ∑ₖ ∑ₗ ⟨Pₖf + Qₖf, cₗPₗg − Qₗg⟩ = ⟨f, D^int g⟩`, the
off-diagonal terms vanishing. -/
theorem hasSum_inner_sphereInteriorHilbert_prod (hn : 2 ≤ n) (f g : CliffordSphereL2 n) :
    HasSum (fun p : ℕ × ℕ => inner ℝ
        (((p.1 : ℝ) / ((n : ℝ) + p.1 - 2)) • (sphericalDiracPiece n (.inl p.1)).starProjection f -
          (sphericalDiracPiece n (.inr p.1)).starProjection f)
        ((sphericalDiracPiece n (.inl p.2)).starProjection g +
          (sphericalDiracPiece n (.inr p.2)).starProjection g))
      (inner ℝ (sphereInteriorHilbert n f) g) ∧
    HasSum (fun p : ℕ × ℕ => inner ℝ
        ((sphericalDiracPiece n (.inl p.1)).starProjection f +
          (sphericalDiracPiece n (.inr p.1)).starProjection f)
        (((p.2 : ℝ) / ((n : ℝ) + p.2 - 2)) • (sphericalDiracPiece n (.inl p.2)).starProjection g -
          (sphericalDiracPiece n (.inr p.2)).starProjection g))
      (inner ℝ (sphereInteriorHilbert n f) g) ∧
    inner ℝ (sphereInteriorHilbert n f) g = inner ℝ f (sphereInteriorHilbert n g) := by
  have hdiag : Function.Injective fun k : ℕ => (k, k) := fun a b h => (Prod.mk.inj h).1
  have hz : ∀ (a b : ℕ ⊕ ℕ), a ≠ b → ∀ x y : CliffordSphereL2 n,
      inner ℝ ((sphericalDiracPiece n a).starProjection x)
        ((sphericalDiracPiece n b).starProjection y) = 0 := fun a b hab x y =>
    inner_sphericalDiracPiece_eq_zero hab x y
  have hmix : ∀ k l : ℕ, ∀ x y : CliffordSphereL2 n,
      inner ℝ ((sphericalDiracPiece n (.inl k)).starProjection x)
        ((sphericalDiracPiece n (.inr l)).starProjection y) = 0 ∧
      inner ℝ ((sphericalDiracPiece n (.inr k)).starProjection x)
        ((sphericalDiracPiece n (.inl l)).starProjection y) = 0 := fun k l x y =>
    ⟨hz _ _ (by simp) x y, hz _ _ (by simp) x y⟩
  have h := hasSum_inner_sphereInteriorHilbert hn f g
  refine ⟨?_, ?_, (sphereInteriorHilbert_bounded_selfAdjoint hn).2.2.2 f g⟩
  · rw [← hdiag.hasSum_iff]
    · refine h.congr_fun fun k => ?_
      simp only [Function.comp_apply, inner_sub_left, inner_add_right, inner_smul_left,
        (hmix k k f g).1, (hmix k k f g).2, RCLike.conj_to_real]
      ring
    · rintro ⟨k, l⟩ hkl
      have hne : k ≠ l := fun h => hkl ⟨k, by simp [h]⟩
      simp only [inner_sub_left, inner_add_right, inner_smul_left, (hmix k l f g).1,
        (hmix k l f g).2, hz (.inl k) (.inl l) (by simpa using hne) f g,
        hz (.inr k) (.inr l) (by simpa using hne) f g]
      simp
  · rw [← hdiag.hasSum_iff]
    · refine h.congr_fun fun k => ?_
      simp only [Function.comp_apply, inner_add_left, inner_sub_right, inner_smul_right,
        (hmix k k f g).1, (hmix k k f g).2]
      ring
    · rintro ⟨k, l⟩ hkl
      have hne : k ≠ l := fun h => hkl ⟨k, by simp [h]⟩
      simp only [inner_add_left, inner_sub_right, inner_smul_right, (hmix k l f g).1,
        (hmix k l f g).2, hz (.inl k) (.inl l) (by simpa using hne) f g,
        hz (.inr k) (.inr l) (by simpa using hne) f g]
      simp

/-! ## Two printed steps of the proof of Theorem 2 -/

/-- The multipliers `k/(n + k − 2)` of `D^int` on `M_k`: `(k/(n + k − 2))² < 1` for `n ≥ 3`. -/
theorem sphereInteriorHilbertCoeff_inl_sq_lt_one (hn : 3 ≤ n) (k : ℕ) :
    ((k : ℝ) / ((n : ℝ) + k - 2)) ^ 2 < 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [div_pow, div_lt_one (by nlinarith)]
  nlinarith

/-- **As printed**: "`(k/(m + k − 2))² < 1` for all `k ∈ ℕ`" fails for `m = 2`, where the multiplier
is `k/k = 1`, `k ≥ 1`; it holds for `m ≥ 3` (`sphereInteriorHilbertCoeff_inl_sq_lt_one`), and `≤ 1`
for `m ≥ 2` (`abs_sphereInteriorHilbertCoeff_le`). -/
theorem not_forall_sq_div_lt_one_printed :
    ¬ ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, 1 ≤ k → ((k : ℝ) / ((m : ℝ) + k - 2)) ^ 2 < 1 := by
  intro h
  have := h 2 le_rfl 1 le_rfl
  norm_num at this

/-- **As printed**: "`‖D^int[f]‖ ≤ ‖f‖²`" fails in every dimension `n ≥ 2`: on `f = t ω`, `ω` the
unit normal, `D^int f = −f`, and `‖f‖ = t‖ω‖ ≤ t²‖ω‖²` fails for `t = 1/(2‖ω‖)`; the bound is
`‖D^int f‖ ≤ ‖f‖` (`sphereInteriorHilbert_bounded_selfAdjoint`). -/
theorem not_forall_norm_sphereInteriorHilbert_le_sq_printed (hn : 2 ≤ n) :
    ¬ ∀ f : CliffordSphereL2 n, ‖sphereInteriorHilbert n f‖ ≤ ‖f‖ ^ 2 := by
  intro h
  set w := spherePositionL2 n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1))
  have hw : w ≠ 0 := fun h0 =>
    sphereRestrictL2_one_ne_zero (by omega) ((spherePositionL2 n).map_eq_zero_iff.1 h0)
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hD : sphereInteriorHilbert n w = -w := by
    rw [sphereInteriorHilbert, sphereMultiplierL2_of_mem (abs_sphereInteriorHilbertCoeff_le hn)
      spherePositionL2_one_mem]
    simp [sphereInteriorHilbertCoeff, w]
  set t : ℝ := (2 * ‖w‖)⁻¹
  have ht : 0 < t := by positivity
  have h1 := h (t • w)
  rw [(sphereInteriorHilbert_bounded_selfAdjoint hn).2.1, hD, smul_neg, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht] at h1
  have htw : t * ‖w‖ = 1 / 2 := by simp only [t]; field_simp
  rw [mul_pow, ← mul_pow, htw] at h1
  norm_num at h1

/-! ## The exterior Poisson transform by degree, and the constants -/

/-- **`P^ext[f] = ∑ₖ K(S_k[f])`** outside the ball, `n ≥ 1`. -/
theorem hasSum_kelvinTransform_sphericalHarmonicComponentPoly (hn : 1 ≤ n)
    (f : CliffordSphereL2 n) {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    HasSum (fun k => 𝔈 (kelvinTransform
        (cliffordPolynomialRealize n (sphericalHarmonicComponentPoly n k f)) x))
      (𝔈 (kelvinTransform (sphereHarmonicSeries n (fun _ => 1) f) x)) := by
  have hinv := euclideanNorm_inversionMap_lt_one hx
  have h := (hasSum_sphericalHarmonicComponentPoly (C := 1) (μ := fun _ => 1) hn
    (fun _ => (abs_one).le) f hinv).const_smul (euclideanNormSq x ^ ((2 - (n : ℝ)) / 2))
  simp only [one_smul] at h
  simpa [kelvinTransform, map_smul] using h

/-- `K(S_k)(rω) = r^{2−k−n} S_k(ω)`, `S_k` homogeneous of degree `k`, `r > 0`, `|ω| = 1`. -/
theorem kelvinTransform_realize_smul_unitSphere {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {r : ℝ} (hr : 0 < r) (ω : unitSphere n) :
    kelvinTransform (cliffordPolynomialRealize n P) (r • 𝔢 ω) =
      r ^ ((2 : ℝ) - k - n) • cliffordPolynomialRealize n P (𝔢 ω) := by
  rw [kelvinTransform_smul_unitSphere _ hr, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
    smul_smul]
  congr 1
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, inv_pow, ← Real.rpow_natCast r k,
    ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

/-- The Poisson transform of a constant `a` is `a` in the ball. -/
theorem spherePoissonTransform_const (hn : 2 ≤ n) (a : EuclideanCliffordAlgebra n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    spherePoissonTransform n (sphereRestrictL2 n (CliffordPolynomial.ofClifford a)) x = a := by
  have hσ : (sphereMeasure n).real Set.univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hH : PolynomialHarmonic (CliffordPolynomial.ofClifford a) :=
    PolynomialMonogenic.polynomialHarmonic _ (polynomialDirac_ofClifford a)
  have hr : cliffordPolynomialRealize n (CliffordPolynomial.ofClifford a) x = a := by
    rw [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
    simp
  rw [spherePoissonTransform, ballPoissonIntegral_sphereRestrictL2 hn hH hx, smul_smul,
    inv_mul_cancel₀ hσ, one_smul, LinearEquiv.symm_apply_apply, hr]

/-- The Poisson transform of a constant `a` outside the ball: `P[a](x) = −|x|^{2−n} a`. -/
theorem spherePoissonTransform_const_of_one_lt (hn : 2 ≤ n) (a : EuclideanCliffordAlgebra n)
    {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    spherePoissonTransform n (sphereRestrictL2 n (CliffordPolynomial.ofClifford a)) x =
      -(euclideanNormSq x ^ ((2 - (n : ℝ)) / 2) • a) := by
  have hinv := euclideanNorm_inversionMap_lt_one hx
  rw [spherePoissonTransform_eq_neg_kelvinTransform hn _ hx]
  congr 1
  change euclideanNormSq x ^ ((2 - (n : ℝ)) / 2) • sphereHarmonicSeries n (fun _ => 1) _
    (inversionMap x) = _
  rw [← spherePoissonTransform_eq_sphereHarmonicSeries hn _ hinv,
    spherePoissonTransform_const hn a hinv]

/-- **As printed, `m = 2`**: "`P[f]` vanishes at infinity" fails in the plane: `P[1] = −1` outside
the disc. -/
theorem not_forall_tendsto_cocompact_spherePoissonTransform_two_printed :
    ¬ ∀ f : CliffordSphereL2 2, Tendsto (cliffordCoordinates (spherePoissonTransform 2 f))
      (cocompact (EuclideanPoint 2)) (𝓝 0) := by
  intro h
  have h1 := h (sphereRestrictL2 2 (CliffordPolynomial.ofClifford 1))
  have h2 : Tendsto (cliffordCoordinates (spherePoissonTransform 2
      (sphereRestrictL2 2 (CliffordPolynomial.ofClifford 1)))) (cocompact (EuclideanPoint 2))
      (𝓝 (euclideanCliffordCoordinateEquiv 2 (-1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_euclideanNorm_cocompact.eventually_gt_atTop 1] with x hx
    rw [cliffordCoordinates_apply, spherePoissonTransform_const_of_one_lt le_rfl 1 hx]
    norm_num
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : (-1 : EuclideanCliffordAlgebra 2) = 0 := (euclideanCliffordCoordinateEquiv 2).injective
    (by rw [← h3, map_zero])
  exact one_ne_zero (neg_eq_zero.1 h4)

/-- **As printed, `m = 2`**: "`P^ext[f] = K(P^int[f])` vanishes at infinity" fails in the plane:
`P^ext[1] = 1` outside the disc. -/
theorem not_forall_tendsto_cocompact_kelvinTransform_spherePoissonTransform_two_printed :
    ¬ ∀ f : CliffordSphereL2 2, Tendsto
      (cliffordCoordinates (kelvinTransform (spherePoissonTransform 2 f)))
      (cocompact (EuclideanPoint 2)) (𝓝 0) := by
  intro h
  have h1 := h (sphereRestrictL2 2 (CliffordPolynomial.ofClifford 1))
  have h2 : Tendsto (cliffordCoordinates (kelvinTransform (spherePoissonTransform 2
      (sphereRestrictL2 2 (CliffordPolynomial.ofClifford 1))))) (cocompact (EuclideanPoint 2))
      (𝓝 (euclideanCliffordCoordinateEquiv 2 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_euclideanNorm_cocompact.eventually_gt_atTop 1] with x hx
    have hinv := euclideanNorm_inversionMap_lt_one hx
    rw [cliffordCoordinates_apply, kelvinTransform_two, spherePoissonTransform_const le_rfl 1 hinv]
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : (1 : EuclideanCliffordAlgebra 2) = 0 := (euclideanCliffordCoordinateEquiv 2).injective
    (by rw [← h3, map_zero])
  exact one_ne_zero h4

/-! ## `D^int` on a spherical harmonic, and the plane -/

/-- **`D^int` on a spherical harmonic of degree `k`**: `D^int[S|_S] = (−Γ S/(n + k − 2))|_S`,
`n ≥ 2`. -/
theorem sphereInteriorHilbert_sphereRestrictL2_of_mem (hn : 2 ≤ n) {k : ℕ}
    {S : CliffordPolynomial n} (hS : S ∈ homogeneousHarmonicSubmodule n k) :
    sphereInteriorHilbert n (sphereRestrictL2 n S) =
      sphereRestrictL2 n (-(((n : ℝ) + k - 2)⁻¹ • polynomialAngular S)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hν := abs_sphereInteriorHilbertCoeff_le hn
  rcases k with _ | k
  · rw [homogeneousHarmonicSubmodule_zero] at hS
    obtain ⟨h₁, h₂⟩ := (mem_homogeneousMonogenicSubmodule S).1 hS
    rw [sphereInteriorHilbert, sphereMultiplierL2_of_mem hν (j := .inl 0) ⟨S, hS, rfl⟩,
      polynomialAngular_of_homogeneous_monogenic h₁ h₂]
    simp [sphereInteriorHilbertCoeff]
  · rw [homogeneousHarmonicSubmodule_eq_sup_monogenic_position (by omega)] at hS
    obtain ⟨A, hA, P, ⟨B, hB, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hS
    have hne : (n : ℝ) + k - 1 ≠ 0 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    obtain ⟨-, -, -, -, h5⟩ := polynomialAngular_harmonic_decomposition (by omega) hA hB
    have h5' := h5 hne
    have hcast : ((n : ℝ) + ((k + 1 : ℕ) : ℝ) - 2) = (n : ℝ) + k - 1 := by push_cast; ring
    change sphereInteriorHilbert n (sphereRestrictL2 n (A + polynomialPosition B)) =
      sphereRestrictL2 n (-(((n : ℝ) + ((k + 1 : ℕ) : ℝ) - 2)⁻¹ •
        polynomialAngular (A + polynomialPosition B)))
    have hmB : sphereRestrictL2 n (polynomialPosition B) ∈ sphericalDiracPiece n (.inr k) :=
      ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    rw [hcast, h5', map_add, (sphereInteriorHilbert_bounded_selfAdjoint hn).1,
      sphereInteriorHilbert,
      sphereMultiplierL2_of_mem hν (j := .inl (k + 1)) ⟨A, hA, rfl⟩, sphereInteriorHilbert,
      sphereMultiplierL2_of_mem hν hmB, map_sub, map_smul]
    simp only [sphereInteriorHilbertCoeff, neg_one_smul, sub_eq_add_neg]
    push_cast
    congr 2
    ring

/-- `Γ` in the plane on a real polynomial: `Γ p(x) = −(x₁∂₂p − x₂∂₁p) e₁e₂`. -/
theorem smoothAngular_realize_ofMvPolynomial_two (p : MvPolynomial (Fin 2) ℝ)
    (x : EuclideanPoint 2) :
    smoothAngular (cliffordPolynomialRealize 2 (CliffordPolynomial.ofMvPolynomial p)) x =
      -(x 0 * MvPolynomial.eval x (MvPolynomial.pderiv 1 p) -
          x 1 * MvPolynomial.eval x (MvPolynomial.pderiv 0 p)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0) *
          CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1)) := by
  set e0 := CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0)
  set e1 := CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1)
  have hpart : ∀ i : Fin 2, smoothPartial i
      (cliffordPolynomialRealize 2 (CliffordPolynomial.ofMvPolynomial p)) x =
      MvPolynomial.eval x (MvPolynomial.pderiv i p) • (1 : EuclideanCliffordAlgebra 2) :=
      fun i => by
    rw [smoothPartial_cliffordPolynomialRealize, CliffordPolynomial.ofMvPolynomial,
      polynomialPartialDerivative_tmul, cliffordPolynomialRealize_tmul]
  have h10 : e1 * e0 = -(e0 * e1) := (ι_mul_ι_swap_standardBasisVector 0 1).trans (by
    simp [e0, e1, standardBasisVector])
  rw [smoothAngular_eq_sum_smoothAngularPart]
  simp only [smoothAngularPart, hpart, Fin.sum_univ_two, sub_self, mul_zero, add_zero, zero_add]
  rw [h10]
  simp only [smul_smul, mul_sub, mul_smul_comm, mul_one]
  module

/-- **The interior `D`-transform in the plane is the circular Hilbert transform** (the conjugate
function), up to the imaginary unit `−e₁e₂`: for a real homogeneous harmonic polynomial `p` of
degree `k ≥ 1` with harmonic conjugate `q` (`∂₁p = ∂₂q`, `∂₂p = −∂₁q`, `q` homogeneous of degree
`k`, so `p + iq = c zᵏ`), `D^int[p|_S] = −e₁e₂ q|_S` and `D^ext[p|_S] = e₁e₂ q|_S`. -/
theorem sphereInteriorHilbert_two_conjugate {k : ℕ} (hk : 1 ≤ k) {p q : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule 2 k) (hq : q.IsHomogeneous k)
    (h0 : MvPolynomial.pderiv 0 p = MvPolynomial.pderiv 1 q)
    (h1 : MvPolynomial.pderiv 1 p = -MvPolynomial.pderiv 0 q) :
    sphereInteriorHilbert 2 (sphereRestrictL2 2 (CliffordPolynomial.ofMvPolynomial p)) =
        sphereRestrictL2 2 (CliffordPolynomial.tmul
          (-(CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0) *
            CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1))) q) ∧
      sphereExteriorDTransform 2 (sphereRestrictL2 2 (CliffordPolynomial.ofMvPolynomial p)) =
        sphereRestrictL2 2 (CliffordPolynomial.tmul
          (CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0) *
            CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1)) q) := by
  have hpH : CliffordPolynomial.ofMvPolynomial p ∈ homogeneousHarmonicSubmodule 2 k := by
    obtain ⟨hph, hpΔ⟩ := (mem_scalarHarmonicSubmodule p).1 hp
    exact (mem_homogeneousHarmonicSubmodule _).2
      ⟨CliffordPolynomial.ofMvPolynomial_mem_homogeneous hph,
        (polynomialHarmonic_ofMvPolynomial_iff p).2 hpΔ⟩
  have hD := sphereInteriorHilbert_sphereRestrictL2_of_mem le_rfl hpH
  have heq : sphereRestrictL2 2 (-((((2 : ℕ) : ℝ) + k - 2)⁻¹ •
      polynomialAngular (CliffordPolynomial.ofMvPolynomial p))) =
      sphereRestrictL2 2 (CliffordPolynomial.tmul
        (-(CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0) *
          CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1))) q) := by
    refine sphereRestrictL2_eq_of_sphereRestrict_eq (funext fun u => ?_)
    rw [sphereRestrict_apply, sphereRestrict_apply, map_neg, map_smul, Pi.neg_apply,
      Pi.smul_apply, cliffordPolynomialRealize_polynomialAngular,
      smoothAngular_realize_ofMvPolynomial_two, cliffordPolynomialRealize_tmul, h1, h0]
    set x := euclideanSpaceEquiv 2 u.1
    have hE := congrArg (MvPolynomial.eval x) hq.sum_X_mul_pderiv
    simp only [Fin.sum_univ_two, map_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
      nsmul_eq_mul, map_natCast] at hE
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [map_neg, show (((2 : ℕ) : ℝ) + k - 2) = k by push_cast; ring]
    match_scalars
    field_simp
    linear_combination (-1 : ℝ) * hE
  refine ⟨hD.trans heq, ?_⟩
  rw [sphereExteriorDTransform_two, hD, heq, ← map_neg]
  congr 1
  rw [CliffordPolynomial.tmul, CliffordPolynomial.tmul, ← TensorProduct.neg_tmul, neg_neg]

/-! ## The scheme in terms of the Poisson transform -/

/-- **The interior boundary value of `P[f]`**: the traces of `P[f]` on the spheres of radius
`r < 1` converge to `f` in `L²` as `r → 1⁻`, `n ≥ 2`. -/
theorem tendsto_trace_spherePoissonTransform (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F r ω = cliffordCoordinatesL2 (spherePoissonTransform n f) (r • (ω : 𝔼))) :
    Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f) := by
  have h := tendsto_trace_sphereHarmonicSeries (C := 1) (ν := fun _ => 1) (by omega)
    (fun _ => (abs_one).le) f F fun r hr0 hr1 ω => by
      rw [hF r hr0 hr1 ω]
      have hx : euclideanNorm (𝔢 (r • (ω : 𝔼))) < 1 := by
        rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, mem_unitSphere_iff.1 ω.2, mul_one,
          Real.norm_eq_abs, abs_of_pos hr0]
        exact hr1
      simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
        spherePoissonTransform_eq_sphereHarmonicSeries hn f hx]
  rwa [sphereMultiplierL2_one] at h

/-- **Uniqueness inside, for `P[f]`**: a function harmonic in the ball with `L²` boundary value `f`
is `P[f]` there, `n ≥ 2`. -/
theorem eq_spherePoissonTransform_of_tendsto (hn : 2 ≤ n)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 u) (ball (0 : 𝔼) 1))
    (f : CliffordSphereL2 n) (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 u (r • (ω : 𝔼)))
    (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f))
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    u x = spherePoissonTransform n f x := by
  rw [eq_sphereHarmonicSeries_of_tendsto hn hu f F hF hlim hx,
    spherePoissonTransform_eq_sphereHarmonicSeries hn f hx]

/-- Outside the ball the Kelvin inversion of `P[f]` only sees `P[f]` in the ball. -/
theorem kelvinTransform_spherePoissonTransform_eq (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    kelvinTransform (spherePoissonTransform n f) x =
      kelvinTransform (sphereHarmonicSeries n (fun _ => 1) f) x := by
  have hinv := euclideanNorm_inversionMap_lt_one hx
  simp only [kelvinTransform, spherePoissonTransform_eq_sphereHarmonicSeries hn f hinv]

theorem kelvinTransform_spherePoissonTransform_eventuallyEq (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {y : 𝔼} (hy : 1 < euclideanNorm (𝔢 y)) :
    cliffordCoordinatesL2 (kelvinTransform (spherePoissonTransform n f)) =ᶠ[𝓝 y]
      cliffordCoordinatesL2 (kelvinTransform (sphereHarmonicSeries n (fun _ => 1) f)) := by
  have hU : IsOpen ((𝔢) ⁻¹' {x : EuclideanPoint n | 1 < euclideanNorm x}) :=
    (isOpen_lt continuous_const continuous_euclideanNorm).preimage (𝔢).continuous
  filter_upwards [hU.mem_nhds hy] with z hz
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
    kelvinTransform_spherePoissonTransform_eq hn f hz]

/-- **`P^ext[f] = K(P^int[f])`**: harmonic outside the closed ball, with `L²` boundary value `f` as
`r → 1⁺`, `n ≥ 2`; vanishing at infinity for `n ≥ 3`. -/
theorem spherePoissonExterior_properties (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    InnerProductSpace.HarmonicOnNhd
        (cliffordCoordinatesL2 (kelvinTransform (spherePoissonTransform n f)))
        ((𝔢) ⁻¹' {x | 1 < euclideanNorm x}) ∧
      ∀ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
        (∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2
          (kelvinTransform (spherePoissonTransform n f)) (r • (ω : 𝔼))) →
        Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f) := by
  refine ⟨fun y hy => ?_, fun F hF => ?_⟩
  · rw [InnerProductSpace.harmonicAt_congr_nhds
      (kelvinTransform_spherePoissonTransform_eventuallyEq hn f hy)]
    exact harmonicOnNhd_kelvinTransform_sphereHarmonicSeries (C := 1) hn (fun _ => (abs_one).le)
      f y hy
  · have h := tendsto_trace_kelvinTransform_sphereHarmonicSeries (C := 1) (ν := fun _ => 1) hn
      (fun _ => (abs_one).le) f F fun r hr ω => by
        rw [hF r hr ω]
        have hx : 1 < euclideanNorm (𝔢 (r • (ω : 𝔼))) := by
          rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, mem_unitSphere_iff.1 ω.2, mul_one,
            Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)]
          exact hr
        simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
          kelvinTransform_spherePoissonTransform_eq hn f hx]
    rwa [sphereMultiplierL2_one] at h

theorem tendsto_cocompact_kelvinTransform_spherePoissonTransform (hn : 3 ≤ n)
    (f : CliffordSphereL2 n) :
    Tendsto (cliffordCoordinates (kelvinTransform (spherePoissonTransform n f)))
      (cocompact (EuclideanPoint n)) (𝓝 0) := by
  refine (tendsto_cocompact_kelvinTransform_sphereHarmonicSeries (C := 1) hn
    (fun _ => (abs_one).le) f).congr' ?_
  filter_upwards [tendsto_euclideanNorm_cocompact.eventually_gt_atTop 1] with x hx
  simp only [cliffordCoordinates_apply, kelvinTransform_spherePoissonTransform_eq (by omega) f hx]

/-- **Uniqueness outside, for `P^ext[f]`**, `n ≥ 3`. -/
theorem eq_kelvinTransform_spherePoissonTransform_of_tendsto (hn : 3 ≤ n)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 u)
      ((𝔢) ⁻¹' {x | 1 < euclideanNorm x}))
    (hinf : Tendsto (cliffordCoordinates u) (cocompact (EuclideanPoint n)) (𝓝 0))
    (f : CliffordSphereL2 n) (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 u (r • (ω : 𝔼)))
    (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f))
    {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    u x = kelvinTransform (spherePoissonTransform n f) x := by
  rw [eq_kelvinTransform_sphereHarmonicSeries_of_tendsto hn hu hinf f F hF hlim hx,
    kelvinTransform_spherePoissonTransform_eq (by omega) f hx]

/-- **`P^int[f] = ∑ₖ S_k[f]`** in the ball, `n ≥ 2`. -/
theorem hasSum_spherePoissonTransform (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    HasSum (fun k => 𝔈 (cliffordPolynomialRealize n (sphericalHarmonicComponentPoly n k f) x))
      (𝔈 (spherePoissonTransform n f x)) := by
  have h := hasSum_sphericalHarmonicComponentPoly (C := 1) (μ := fun _ => 1) (by omega)
    (fun _ => (abs_one).le) f hx
  simp only [one_smul] at h
  rwa [spherePoissonTransform_eq_sphereHarmonicSeries hn f hx]

/-- **`P^ext[f] = ∑ₖ K(S_k[f])`** outside the ball, `n ≥ 2`. -/
theorem hasSum_kelvinTransform_spherePoissonTransform (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    HasSum (fun k => 𝔈 (kelvinTransform
        (cliffordPolynomialRealize n (sphericalHarmonicComponentPoly n k f)) x))
      (𝔈 (kelvinTransform (spherePoissonTransform n f) x)) := by
  rw [kelvinTransform_spherePoissonTransform_eq hn f hx]
  exact hasSum_kelvinTransform_sphericalHarmonicComponentPoly (by omega) f hx

/-- **The potential `h = ∑ₖ S_k[f](x)/(n + k − 2)`** in the punctured ball, `n ≥ 3`. -/
theorem hasSum_spherePoissonPotential (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx0 : x ≠ 0) (hx : euclideanNorm x < 1) :
    HasSum (fun k : ℕ => ((n : ℝ) + k - 2)⁻¹ •
        𝔈 (cliffordPolynomialRealize n (sphericalHarmonicComponentPoly n k f) x))
      (𝔈 (spherePoissonPotential n f x)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hμ : ∀ k : ℕ, |((n : ℝ) + k - 2)⁻¹| ≤ 1 := fun k => by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [abs_inv, abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ (by linarith)
  rw [spherePoissonPotential_eq hn f hx0 hx]
  exact hasSum_sphericalHarmonicComponentPoly (by omega) hμ f hx

/-- **The harmonic complement `w = −Γ[h] = −∑ₖ Γ(S_k[f])(x)/(n + k − 2)`**, the Poisson transform of
`D^int f`, in the punctured ball, `n ≥ 3`. -/
theorem hasSum_neg_smoothAngular_spherePoissonPotential (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx0 : x ≠ 0) (hx : euclideanNorm x < 1) :
    HasSum (fun k : ℕ => -(((n : ℝ) + k - 2)⁻¹ • 𝔈 (cliffordPolynomialRealize n
        (polynomialAngular (sphericalHarmonicComponentPoly n k f)) x)))
      (𝔈 (-smoothAngular (spherePoissonPotential n f) x)) ∧
    -smoothAngular (spherePoissonPotential n f) x =
      spherePoissonTransform n (sphereInteriorHilbert n f) x := by
  have h := neg_smoothAngular_spherePoissonPotential hn f hx0 hx
  refine ⟨?_, h⟩
  rw [h, sphereInteriorHilbert, spherePoissonTransform_sphereMultiplierL2 (by omega)
    (abs_sphereInteriorHilbertCoeff_le (by omega)) f hx]
  exact hasSum_neg_polynomialAngular_sphericalHarmonicComponentPoly (by omega) f hx

/-- **The outer spherical monogenics** `Q_k(x) = x̄ P_k(x)/|x|^{m+2k}`: for `P_k` homogeneous
monogenic of degree `k`, `Q_k` is monogenic in `ℝⁿ ∖ {0}` and homogeneous of degree
`−(k + n − 1)`; it is `−I* P_k`. -/
theorem isOuterSphericalMonogenic_conj_mul {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    IsOuterSphericalMonogenic k (fun x => (euclideanNorm x ^ (n + 2 * k))⁻¹ •
      (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) x) *
        cliffordPolynomialRealize n P x)) := by
  have hfun : (fun x => (euclideanNorm x ^ (n + 2 * k))⁻¹ •
      (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) x) *
        cliffordPolynomialRealize n P x)) =
      fun x => (-1 : ℝ) • smoothInversion (cliffordPolynomialRealize n P) x := by
    funext x
    rw [smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule P).1 hP).1, cliffordConj_ι]
    simp
  obtain ⟨h1, h2⟩ := isOuterSphericalMonogenic_smoothInversion hP
  rw [hfun]
  refine ⟨h1.const_smul isOpen_compl_singleton (-1), fun t ht y => ?_⟩
  simp only [h2 t ht y]
  rw [smul_comm]

/-! ## The angular conjugate harmonic is not harmonic -/

section AngularConjugate

local notation "ι₃" => CliffordAlgebra.ι (euclideanQuadraticForm 3)

/-- `Γ(x₁/2) = ¼(e₁ x − x e₁)` in `ℝ³` (indices from `0`). -/
theorem smoothAngular_realize_half_X_zero (x : EuclideanPoint 3) :
    smoothAngular (cliffordPolynomialRealize 3
        (CliffordPolynomial.ofMvPolynomial (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0))) x =
      (1 / 4 : ℝ) • (ι₃ (standardBasisVector 0) * ι₃ x - ι₃ x * ι₃ (standardBasisVector 0)) := by
  set p : MvPolynomial (Fin 3) ℝ := MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0
  have hpart : ∀ i : Fin 3, smoothPartial i
      (cliffordPolynomialRealize 3 (CliffordPolynomial.ofMvPolynomial p)) x =
      MvPolynomial.eval x (MvPolynomial.pderiv i p) • (1 : EuclideanCliffordAlgebra 3) :=
    fun i => by
      rw [smoothPartial_cliffordPolynomialRealize, CliffordPolynomial.ofMvPolynomial,
        polynomialPartialDerivative_tmul, cliffordPolynomialRealize_tmul]
  have hpart' : ∀ i : Fin 3, smoothPartial i
      (cliffordPolynomialRealize 3 (CliffordPolynomial.ofMvPolynomial p)) x =
      (if i = 0 then (1 / 2 : ℝ) else 0) • (1 : EuclideanCliffordAlgebra 3) := fun i => by
    rw [hpart i]
    congr 1
    fin_cases i <;> simp [p, MvPolynomial.pderiv_X]
  rw [smoothAngular_eq_sum_smoothAngularPart, ι_eq_sum_smul_generator x]
  simp only [smoothAngularPart, hpart', Fin.sum_univ_three]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, smul_smul, mul_zero, zero_smul,
    smul_zero, sub_zero, zero_sub, sub_self, mul_one, add_zero, zero_add, mul_neg, smul_neg,
    mul_smul_comm, add_mul, mul_add, smul_mul_assoc, smul_add, smul_sub]
  module

/-- `v = −ω w = (r/2) e₁ − (x₁/(2r)) x` for `w = −Γ(x₁/2)`, `x ≠ 0`. -/
theorem neg_ι_mul_neg_smoothAngular_half_X_zero {x : EuclideanPoint 3} (hx : x ≠ 0) :
    -(ι₃ ((euclideanNorm x)⁻¹ • x) * -smoothAngular (cliffordPolynomialRealize 3
        (CliffordPolynomial.ofMvPolynomial (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0))) x) =
      (euclideanNorm x / 2) • ι₃ (standardBasisVector 0) -
        (x 0 / (2 * euclideanNorm x)) • ι₃ x := by
  have hr : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  have h1 := ι_standardBasisVector_mul_ι_add x 0
  have h2 := ι_mul_ι_self_eq_neg_sq_euclideanNorm x
  have h4 : ι₃ x * ι₃ (standardBasisVector 0) =
      -(ι₃ (standardBasisVector 0) * ι₃ x) + algebraMap ℝ _ (-2 * x 0) := by
    rw [← h1]; abel
  have h3 : ι₃ x * ι₃ (standardBasisVector 0) * ι₃ x =
      euclideanNorm x ^ 2 • ι₃ (standardBasisVector 0) - (2 * x 0) • ι₃ x := by
    calc ι₃ x * ι₃ (standardBasisVector 0) * ι₃ x
        = (-(ι₃ (standardBasisVector 0) * ι₃ x) + algebraMap ℝ _ (-2 * x 0)) * ι₃ x := by
          rw [h4]
      _ = -(ι₃ (standardBasisVector 0) * (ι₃ x * ι₃ x)) + (-2 * x 0) • ι₃ x := by
          rw [add_mul, neg_mul, mul_assoc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul]
      _ = _ := by
          rw [h2, mul_smul_comm, mul_one]
          module
  rw [smoothAngular_realize_half_X_zero, mul_neg, neg_neg, map_smul, smul_mul_assoc,
    mul_smul_comm, mul_sub, ← mul_assoc, ← mul_assoc, h3, h2, smul_mul_assoc, one_mul]
  match_scalars <;> field_simp <;> ring

/-- **The angular conjugate harmonic is not harmonic** [BDeSE06, §3, p. 5]: for `u = x₁` in `ℝ³`
(indices from `0`), the potential `h` of [BDeS04, Theorem 3] with `c = 0`, `C = 0` (`h = x₁/2`),
`w = −Γ[h]` and `v = −ω w`, `ω = x/|x|`, the coordinates of `v` are not harmonic in `ℝ³ ∖ {0}`. The
`e₁`-coordinate of `v` is `g = (|x|² − x₁²)/(2|x|) ≥ 0`: harmonic, it would extend harmonically to
the origin with value `lim g = 0`, while its mean over the unit sphere is positive. -/
theorem not_harmonicOnNhd_angularConjugate :
    ¬ InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (fun x : EuclideanPoint 3 =>
      -(ι₃ ((euclideanNorm x)⁻¹ • x) *
        -smoothAngular (fun y => algebraMap ℝ (EuclideanCliffordAlgebra 3)
          (sphericalConjugatePotential (fun z => z 0) (fun _ => 0) 0 y)) x)))
      ((euclideanSpaceEquiv 3) ⁻¹' {x | x ≠ 0}) := by
  intro hv
  set V : EuclideanPoint 3 → EuclideanCliffordAlgebra 3 := fun x =>
    -(ι₃ ((euclideanNorm x)⁻¹ • x) *
      -smoothAngular (fun y => algebraMap ℝ (EuclideanCliffordAlgebra 3)
        (sphericalConjugatePotential (fun z => z 0) (fun _ => 0) 0 y)) x)
  set P := CliffordPolynomial.ofMvPolynomial (MvPolynomial.C (1 / 2 : ℝ) *
    MvPolynomial.X (0 : Fin 3))
  -- the potential is `x₁/2` off the origin
  have hh : ∀ y : EuclideanPoint 3, y ≠ 0 → algebraMap ℝ (EuclideanCliffordAlgebra 3)
      (sphericalConjugatePotential (fun z => z 0) (fun _ => 0) 0 y) =
      cliffordPolynomialRealize 3 P y := fun y hy => by
    rw [sphericalConjugatePotential_homogeneous (k := 1) (by norm_num)
      (fun x t _ => by simp) hy]
    simp only [P, CliffordPolynomial.ofMvPolynomial, cliffordPolynomialRealize_tmul,
      Algebra.algebraMap_eq_smul_one]
    congr 1
    simp
    ring
  have hV : ∀ x : EuclideanPoint 3, x ≠ 0 → V x = (euclideanNorm x / 2) •
      ι₃ (standardBasisVector 0) - (x 0 / (2 * euclideanNorm x)) • ι₃ x := fun x hx => by
    have hev : (fun y => algebraMap ℝ (EuclideanCliffordAlgebra 3)
        (sphericalConjugatePotential (fun z => z 0) (fun _ => 0) 0 y)) =ᶠ[𝓝 x]
        cliffordPolynomialRealize 3 P := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using hh y hy
    simp only [V]
    rw [smoothAngular_congr_of_eventuallyEq hev]
    exact neg_ι_mul_neg_smoothAngular_half_X_zero hx
  -- the `e₁`-coordinate
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => cliffordCoordinatesL2 V y {0}
  have hcoordι : ∀ x : EuclideanPoint 3, euclideanCliffordCoordinateEquiv 3 (ι₃ x) {0} = x 0 :=
    fun x => by
      rw [ι_eq_sum_smul_generator x, map_sum, Finset.sum_apply]
      simp [euclideanCliffordCoordinateEquiv_ι_standardBasisVector, Pi.single_apply,
        Finset.singleton_inj]
  have hgval : ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 → g y = (‖y‖ ^ 2 - y 0 ^ 2) / (2 * ‖y‖) :=
    fun y hy => by
      have hy' : euclideanSpaceEquiv 3 y ≠ 0 := by simpa using hy
      have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
      simp only [g, cliffordCoordinatesL2, cliffordCoordinates_apply, hV _ hy', map_sub,
        map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcoordι, standardBasisVector,
        Pi.single_eq_same, euclideanNorm_euclideanSpaceEquiv]
      have h0 : euclideanSpaceEquiv 3 y 0 = y 0 := rfl
      rw [h0]
      field_simp
  have hgbound : ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 → 0 ≤ g y ∧ g y ≤ ‖y‖ / 2 :=
    fun y hy => by
      have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
      have hy0 : y 0 ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
      rw [hgval y hy]
      constructor
      · exact div_nonneg (by linarith) (by positivity)
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (y 0)]
  -- harmonic in the punctured ball
  have hgh : InnerProductSpace.HarmonicOnNhd g (ball (0 : EuclideanSpace ℝ (Fin 3)) 2 \ {0}) :=
    fun y hy => (hv y (by simpa using hy.2)).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin 3) => ℝ) {0})
  have hsmall : Tendsto (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ (3 - 2) * g y) (𝓝[≠] 0)
      (𝓝 0) := by
    have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2 / 2) (𝓝[≠] 0) (𝓝 0) := by
      have := ((continuous_norm.pow 2).div_const (2 : ℝ)).tendsto (0 : EuclideanSpace ℝ (Fin 3))
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun y hy => ?_) hlim
    obtain ⟨h0, h1⟩ := hgbound y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one]
    nlinarith [norm_nonneg y]
  obtain ⟨c, hc⟩ := exists_harmonicOnNhd_update_of_eq_poissonIntegral (r := 1) one_pos
    one_lt_two hgh fun y hy0 hy => eq_poissonIntegral_of_punctured le_rfl one_pos
      (hgh.mono (Set.sdiff_subset_sdiff_left (closedBall_subset_ball one_lt_two))) hsmall hy0 hy
  -- the value at the origin is `0`
  have hc0 : c = 0 := by
    have hcont : ContinuousAt (Function.update g 0 c) 0 :=
      (hc 0 (mem_ball_self two_pos)).1.continuousAt
    have h1 : Tendsto (Function.update g 0 c) (𝓝[≠] 0) (𝓝 c) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (Function.update g 0 c) (𝓝[≠] 0) (𝓝 0) := by
      have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ / 2) (𝓝[≠] 0) (𝓝 0) := by
        have := (continuous_norm.div_const (2 : ℝ)).tendsto (0 : EuclideanSpace ℝ (Fin 3))
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun y hy => ?_) hlim
      rw [Function.update_of_ne hy, Real.norm_eq_abs, abs_of_nonneg (hgbound y hy).1]
      exact (hgbound y hy).2
    exact tendsto_nhds_unique h1 h2
  -- the mean value property at the origin
  set G := Function.update g 0 c
  have hGc : ContinuousOn G (closedBall 0 1) :=
    (hc.continuousOn).mono (closedBall_subset_ball one_lt_two)
  have hmv := eq_inv_mul_integral_of_harmonicOnNhd (by norm_num) hGc
    (hc.mono (ball_subset_ball one_le_two))
  have hG0 : G 0 = 0 := by simp [G, hc0]
  have hGω : ∀ ω : unitSphere 3, G ω = (1 - (ω : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) / 2 := fun ω => by
    have hω : ‖(ω : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_unitSphere_iff.1 ω.2
    have hne : (ω : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by simp [h] at hω
    simp only [G, Function.update_of_ne hne, hgval _ hne, hω]
    ring
  have hpos : 0 < ∫ ω, G ω ∂sphereMeasure 3 := by
    set e : unitSphere 3 := ⟨EuclideanSpace.single 1 1, by simp⟩
    have hcont : Continuous fun ω : unitSphere 3 =>
        (1 - (ω : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) / 2 := by
      fun_prop
    simp_rw [hGω]
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun ω => ?_) (x := e) ?_
    · have hω : ‖(ω : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_unitSphere_iff.1 ω.2
      have hle : (ω : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 ≤ 1 := by
        have h := EuclideanSpace.norm_sq_eq (ω : EuclideanSpace ℝ (Fin 3))
        rw [hω, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs] at h
        nlinarith [sq_nonneg ((ω : EuclideanSpace ℝ (Fin 3)) 1),
          sq_nonneg ((ω : EuclideanSpace ℝ (Fin 3)) 2)]
      simp only [Pi.zero_apply]
      linarith
    · simp [e]
  have hσ : 0 < (sphereMeasure 3).real Set.univ := sphereMeasure_real_univ_pos (by norm_num)
  rw [hG0] at hmv
  have := mul_pos (inv_pos.2 hσ) hpos
  linarith

end AngularConjugate

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SpherePlemelj
public import ClassicalAnalysis.SzegoDiagonals.Geometry.SphereTransport
public import CliffordAnalysis.Spherical.ProjectionKernelPlane
public import CliffordAnalysis.Hardy.SphereDTransformScheme

/-!
# The direct value of the double layer on the sphere, and a printed form of `Q_k`

* `continuous_sphereDoubleLayer` — the direct value of the double-layer potential on the unit
  sphere, `W̃(ξ) = −(n − 2) ∫ (1 + ξ∘ζ)/|ξ − ζ|ⁿ u(ζ) dS(ζ)`, `ξ∘ζ = ½(ξζ + ζξ)`, is continuous on
  `S^{n−1}` for `u` the trace of a smooth function: it is the double-layer potential of the smooth
  domain `unitBallDomain n` (`continuousOn_coord_doubleLayer`), whose surface measure is the
  sphere measure and whose normal is `ζ`.
* `eq_zero_of_ae_eq_ι_mul` — an `L²` class with `g = ζ g` almost everywhere is `0`, since
  `ζ x = x` forces `x = −ζ(ζx) = −x`.
* `not_forall_sphericalMonogenicPositionProjection_zero_ae_eq_ι_mul` — hence the projection onto
  `ζ M₀` is not `f ↦ ζ Q(0) f`: the formula of `Q_k` with an extra factor `ζ` in front fails at
  `f = ζ`.

The paper's own statements: `Literature/BrackxDeSchepper2009HilbertTransformSphere.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis ClassicalAnalysis.SzegoDiagonals.ExistingShapeBridge
  ClassicalAnalysis.SzegoDiagonals.ExistingSphereTransport

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `1 + ξ∘ζ = 1 − ⟨ξ, ζ⟩`, `ξ∘ζ = ½(ξζ + ζξ)`. -/
private theorem one_add_half_anticomm_eq (ξ ζ : 𝔼) :
    (1 : EuclideanCliffordAlgebra n) + (1 / 2 : ℝ) • (ιₙ (𝔢 ξ) * ιₙ (𝔢 ζ) + ιₙ (𝔢 ζ) * ιₙ (𝔢 ξ)) =
      (1 - ⟪ξ, ζ⟫_ℝ) • (1 : EuclideanCliffordAlgebra n) := by
  rw [ι_mul_ι_add_ι_mul_ι, Algebra.algebraMap_eq_smul_one, smul_smul]
  have hsum : dotProduct (𝔢 ξ) (𝔢 ζ) = ⟪ξ, ζ⟫_ℝ := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [euclideanSpaceEquiv, mul_comm]
  rw [hsum, sub_eq_add_neg, add_smul, one_smul]
  congr 1
  rw [neg_smul, ← neg_smul]
  congr 1
  ring

/-- **The direct value of the double-layer potential on the sphere is continuous**, `n ≥ 2`:
`ξ ↦ −(n − 2) ∫ (1 + ξ∘ζ)/|ξ − ζ|ⁿ U(ζ) dS(ζ)`, `ξ∘ζ = ½(ξζ + ζξ)`, is continuous on `S^{n−1}` for
`U` smooth, in coordinates. -/
theorem continuous_sphereDoubleLayer (hn : 2 ≤ n)
    {U : EuclideanPoint n → EuclideanCliffordAlgebra n} (hU : CliffordSmooth U) :
    Continuous fun ξ : unitSphere n => 𝔈 ((-((n : ℝ) - 2)) • sphereIntegral fun ζ : unitSphere n =>
      (‖(ξ : 𝔼) - ζ‖ ^ n)⁻¹ •
        ((1 + (1 / 2 : ℝ) • (ιₙ (𝔢 ξ) * ιₙ (𝔢 ζ) + ιₙ (𝔢 ζ) * ιₙ (𝔢 ξ))) * U (𝔢 ζ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set D := unitBallDomain (k + 1)
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : EuclideanSpace ℝ (Fin (k + 1)) =>
      euclideanCliffordCoordinateEquiv (k + 1) (U (euclideanSpaceEquiv (k + 1) z))) :=
    hU.comp (euclideanSpaceEquiv (k + 1)).contDiff
  obtain ⟨K, hK⟩ := hc.contDiffOn.exists_lipschitzOnWith
    (s := closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (by simp)
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
  have hK' : LipschitzOnWith K (fun z => euclideanCliffordCoordinateEquiv (k + 1)
      (U (euclideanSpaceEquiv (k + 1) z))) D.boundary :=
    hK.mono fun z hz => mem_closedBall_zero_iff.2 (norm_eq_one_of_mem_unitBall_boundary hz).le
  have hmem : ∀ ξ : unitSphere (k + 1), (ξ : EuclideanSpace ℝ (Fin (k + 1))) ∈ D.boundary :=
    fun ξ => by
      change ‖(ξ : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 - 1 = 0
      simp [norm_eq_of_mem_sphere ξ]
  have h1 := (continuousOn_coord_doubleLayer D (by omega) hK').comp_continuous
    continuous_subtype_val hmem
  refine h1.congr fun ξ => ?_
  simp only [Function.comp_apply]
  rw [coord_doubleLayer, map_smul, euclideanCliffordCoordinateEquiv_sphereIntegral,
    unitBall_surfaceMeasure_eq_map _ (by omega),
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [sphereCoordinates_apply, gaussKernel]
  rw [unitBall_normal_eq (hmem ζ)]
  rw [one_add_half_anticomm_eq, smul_mul_assoc, one_mul, smul_smul, map_smul]
  congr 1
  have hζ : ‖(ζ : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := norm_eq_of_mem_sphere ζ
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hζ, real_inner_comm, norm_sub_rev,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  ring

/-- **An `L²` class equal almost everywhere to `ζ` times itself is `0`**: `ζx = x` gives
`−x = ζ(ζx) = ζx = x`. -/
theorem eq_zero_of_ae_eq_ι_mul {g : CliffordSphereL2 n}
    (h : g =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (ιₙ (𝔢 (ω : 𝔼)) * sphereL2Clifford g ω)) : g = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [h] with ω hω
  set x := sphereL2Clifford g ω
  have hx : x = ιₙ (𝔢 (ω : 𝔼)) * x := by
    change (cliffordEuclideanCoord n).symm (g ω) = _
    rw [hω, LinearEquiv.symm_apply_apply]
  have hωω := ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv ω)
  have h2 : x = -x := by
    calc x = ιₙ (𝔢 (ω : 𝔼)) * (ιₙ (𝔢 (ω : 𝔼)) * x) := by rw [← hx, ← hx]
      _ = -x := by rw [← mul_assoc, hωω, neg_one_mul]
  have h0 : x = 0 := by
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel x
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  rw [Pi.zero_apply]
  change g ω = 0
  have : g ω = cliffordEuclideanCoord n x := by
    simp [x, sphereL2Clifford]
  rw [this, h0, map_zero]

/-- **`Q(0)` is not `f ↦ ζ Q(0) f`**, `n ≥ 1`: at `f = ζ`, `Q(0) f = ζ ≠ 0`. -/
theorem not_forall_sphericalMonogenicPositionProjection_zero_ae_eq_ι_mul (hn : 1 ≤ n) :
    ¬ ∀ f : CliffordSphereL2 n, sphericalMonogenicPositionProjection n 0 f =ᵐ[sphereMeasure n]
      fun ω => cliffordEuclideanCoord n (ιₙ (𝔢 (ω : 𝔼)) *
        sphereL2Clifford (sphericalMonogenicPositionProjection n 0 f) ω) := by
  intro h
  set f := spherePositionL2 n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1))
  have hf : sphericalMonogenicPositionProjection n 0 f = f :=
    Submodule.starProjection_eq_self_iff.2 spherePositionL2_one_mem
  have h0 := eq_zero_of_ae_eq_ι_mul (h f)
  rw [hf] at h0
  exact sphereRestrictL2_one_ne_zero hn
    ((spherePositionL2 n).map_eq_zero_iff.1 h0)

/-- **The projection `Q(0)` with a factor `ζ` in front, as [BDeS09, §6] prints `Q_k` at `k = 0`**:
`Q(0) f (ζ) = −σ⁻¹ ζ ∫ C_0^ν(⟨ζ, ω⟩) ζ ω f(ω) dσ(ω)` fails, `n ≥ 1`; the right-hand side is
`ζ Q(0) f (ζ)`. -/
theorem not_forall_sphericalMonogenicPositionProjection_zero_ae_eq_mul_printed (hn : 1 ≤ n) :
    ¬ ∀ f : CliffordSphereL2 n, sphericalMonogenicPositionProjection n 0 f =ᵐ[sphereMeasure n]
      fun ω => cliffordEuclideanCoord n
        (-(((sphereMeasure n).real Set.univ)⁻¹ • ιₙ (𝔢 (ω : 𝔼))) * sphereIntegral fun η =>
          (((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) 0).eval
              (inner ℝ (ω : 𝔼) η) • ιₙ (𝔢 (ω : 𝔼))) * ιₙ (𝔢 (η : 𝔼))) * sphereL2Clifford f η) := by
  intro h
  refine not_forall_sphericalMonogenicPositionProjection_zero_ae_eq_ι_mul hn fun f => ?_
  filter_upwards [h f, sphericalMonogenicPositionProjection_zero_ae_eq_printed hn f]
    with ω h1 h2
  have h3 : sphereL2Clifford (sphericalMonogenicPositionProjection n 0 f) ω =
      -((sphereMeasure n).real Set.univ)⁻¹ • sphereIntegral fun η =>
        (((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) 0).eval
            (inner ℝ (ω : 𝔼) η) • ιₙ (𝔢 (ω : 𝔼))) * ιₙ (𝔢 (η : 𝔼))) * sphereL2Clifford f η := by
    change (cliffordEuclideanCoord n).symm _ = _
    rw [h2, LinearEquiv.symm_apply_apply]
  rw [h1, h3, mul_smul_comm, neg_mul, smul_mul_assoc, neg_smul]

/-! ## The series of the harmonic extensions ([BDeS09, Remark 6.1]) -/

/-- The `i`-th piece in the paper's form: `P_k[f](x)` at `inl k`, `x R_k[f](x)` at `inr k`. -/
private theorem cliffordPolynomialRealize_sphericalDiracPiecePoly (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) x =
      Sum.elim (fun k => cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inl k) f) x)
        (fun k => ιₙ x * cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inr k) f) x)
        i := by
  cases i with
  | inl k => rfl
  | inr k =>
    change cliffordPolynomialRealize n (polynomialPosition _) x = _
    rw [cliffordPolynomialRealize_polynomialPosition]
    rfl

/-- `H = ∑ ±Πᵢ` is the multiplier transform with `ν = ±1`. -/
private theorem sphereHilbert_eq_sphereMultiplierL2 (f : CliffordSphereL2 n) :
    sphereHilbert n f = sphereMultiplierL2 (Sum.elim (fun _ => 1) (fun _ => -1)) f := by
  refine (hasSum_sphereHilbert f).unique ?_
  convert hasSum_sphereMultiplierL2 (C := 1) (ν := Sum.elim (fun _ => 1) (fun _ => -1))
    (fun i => by cases i <;> simp) f using 1
  funext i
  cases i <;> simp

/-- **The Poisson integral of a multiplier transform as the series of the pieces**: in the ball,
`P[∑ νᵢ Πᵢ f](x) = ∑ σ νᵢ Πᵢ(x)`, `n ≥ 2`. -/
private theorem hasSum_ballPoissonIntegral_sphereMultiplierL2 (hn : 2 ≤ n) {ν : ℕ ⊕ ℕ → ℝ} {C : ℝ}
    (hν : ∀ i, |ν i| ≤ C) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    HasSum (fun i => (sphereMeasure n).real Set.univ •
        (ν i • 𝔈 (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) x)))
      (ballPoissonIntegral (sphereL2Clifford (sphereMultiplierL2 ν f)) x) := by
  rw [ballPoissonIntegral_sphereMultiplierL2 hn hν f hx]
  have h := (hasSum_sphereHarmonicSeries (by omega) hν f (y := (𝔢).symm x)
    (by simpa [norm_euclideanSpaceEquiv_symm] using hx)).const_smul
      ((sphereMeasure n).real Set.univ)
  simpa [cliffordCoordinatesL2, cliffordCoordinates_apply] using h

/-- **[BDeS09, Remark 6.1], in `B⁺`**: `f⁺(x) = ∑ σ Πᵢ(x)` and `H[f]⁺(x) = ∑ ±σ Πᵢ(x)`, the
Poisson integrals of `f` and `H[f]`, `n ≥ 2`. -/
private theorem hasSum_ballPoissonIntegral_pieces (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    HasSum (fun i => (sphereMeasure n).real Set.univ •
        𝔈 (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) x))
      (ballPoissonIntegral (sphereL2Clifford f) x) ∧
    HasSum (fun i => (sphereMeasure n).real Set.univ •
        (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) i •
          𝔈 (cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) x)))
      (ballPoissonIntegral (sphereL2Clifford (sphereHilbert n f)) x) := by
  refine ⟨?_, ?_⟩
  · have h := hasSum_ballPoissonIntegral_sphereMultiplierL2 hn (C := 1)
      (ν := fun _ => 1) (fun _ => (abs_one).le) f hx
    simpa [sphereMultiplierL2_one] using h
  · rw [sphereHilbert_eq_sphereMultiplierL2]
    exact hasSum_ballPoissonIntegral_sphereMultiplierL2 hn (C := 1)
      (ν := Sum.elim (fun _ => 1) (fun _ => -1)) (fun i => by cases i <;> simp) f hx

/-- The Kelvin inversion of a piece: `|x|^{2−n} Πᵢ(x/|x|²) = Πᵢ(x)/|x|^{n+2dᵢ−2}`,
`n ≥ 2`. -/
private theorem kelvin_realize_sphericalDiracPiecePoly (hn : 2 ≤ n) (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n)
    (x : EuclideanPoint n) :
    (euclideanNorm x ^ (n - 2))⁻¹ • cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f)
        ((euclideanNormSq x)⁻¹ • x) =
      (euclideanNorm x ^ (n + 2 * sphericalDiracPieceDegree i - 2))⁻¹ •
        cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) x := by
  have hh := ((mem_homogeneousHarmonicSubmodule _).1 (sphericalDiracPiecePoly_mem i f)).1
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hh, smul_smul, ← sq_euclideanNorm]
  congr 1
  rw [inv_pow, ← pow_mul, ← mul_inv, ← pow_add]
  congr 2
  omega

/-- **[BDeS09, Remark 6.1], in `B⁻`**: the Kelvin inversions
`f⁻(x) = |x|^{2−n} P[f](x/|x|²) = ∑ σ Πᵢ(x)/|x|^{n+2dᵢ−2}` and
`H[f]⁻(x) = ∑ ±σ Πᵢ(x)/|x|^{n+2dᵢ−2}`, `n ≥ 2`. -/
private theorem hasSum_kelvin_ballPoissonIntegral_pieces (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    HasSum (fun i => (sphereMeasure n).real Set.univ •
        𝔈 ((euclideanNorm x ^ (n + 2 * sphericalDiracPieceDegree i - 2))⁻¹ •
          cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) x))
      ((euclideanNorm x ^ (n - 2))⁻¹ •
        ballPoissonIntegral (sphereL2Clifford f) ((euclideanNormSq x)⁻¹ • x)) ∧
    HasSum (fun i => (sphereMeasure n).real Set.univ •
        (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) i •
          𝔈 ((euclideanNorm x ^ (n + 2 * sphericalDiracPieceDegree i - 2))⁻¹ •
            cliffordPolynomialRealize n (sphericalDiracPiecePoly n i f) x)))
      ((euclideanNorm x ^ (n - 2))⁻¹ •
        ballPoissonIntegral (sphereL2Clifford (sphereHilbert n f)) ((euclideanNormSq x)⁻¹ • x)) := by
  have hy : euclideanNorm ((euclideanNormSq x)⁻¹ • x) < 1 := by
    have := euclideanNorm_inversionMap_lt_one hx
    rwa [inversionMap_eq_smul] at this
  obtain ⟨h1, h2⟩ := hasSum_ballPoissonIntegral_pieces hn f hy
  refine ⟨?_, ?_⟩
  · convert h1.const_smul (euclideanNorm x ^ (n - 2))⁻¹ using 1
    funext i
    rw [← kelvin_realize_sphericalDiracPiecePoly hn i f x]
    simp only [map_smul]
    module
  · convert h2.const_smul (euclideanNorm x ^ (n - 2))⁻¹ using 1
    funext i
    rw [← kelvin_realize_sphericalDiracPiecePoly hn i f x]
    simp only [map_smul]
    module

/-- **[BDeS09, Remark 6.1], the monogenic halves**: in `B⁺`,
`½(f⁺ + H[f]⁺)(x) = ∑ₖ σ P_k[f](x)`; in `B⁻`, `½(f⁻ − H[f]⁻)(x) = ∑ₖ σ x R_k[f](x)/|x|^{n+2k}`,
`n ≥ 2`. -/
theorem hasSum_half_ballPoissonIntegral_add_sphereHilbert (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    (∀ {x : EuclideanPoint n}, euclideanNorm x < 1 →
      HasSum (fun k => (sphereMeasure n).real Set.univ •
          𝔈 (cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inl k) f) x))
        ((1 / 2 : ℝ) • (ballPoissonIntegral (sphereL2Clifford f) x +
          ballPoissonIntegral (sphereL2Clifford (sphereHilbert n f)) x))) ∧
    (∀ {x : EuclideanPoint n}, 1 < euclideanNorm x →
      HasSum (fun k => (sphereMeasure n).real Set.univ •
          𝔈 ((euclideanNorm x ^ (n + 2 * k))⁻¹ •
            (ιₙ x * cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inr k) f) x)))
        ((1 / 2 : ℝ) • ((euclideanNorm x ^ (n - 2))⁻¹ •
          ballPoissonIntegral (sphereL2Clifford f) ((euclideanNormSq x)⁻¹ • x) -
          (euclideanNorm x ^ (n - 2))⁻¹ •
          ballPoissonIntegral (sphereL2Clifford (sphereHilbert n f))
            ((euclideanNormSq x)⁻¹ • x)))) := by
  refine ⟨fun {x} hx => ?_, fun {x} hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hasSum_ballPoissonIntegral_pieces hn f hx
    have h := (h1.add h2).const_smul (1 / 2 : ℝ)
    rw [← Function.Injective.hasSum_iff Sum.inl_injective] at h
    · convert h using 1
      funext k
      simp only [Function.comp_apply, Sum.elim_inl, one_smul]
      rw [cliffordPolynomialRealize_sphericalDiracPiecePoly]
      simp only [Sum.elim_inl]
      module
    · rintro (k | k) hk
      · exact absurd ⟨k, rfl⟩ hk
      · simp only [Sum.elim_inr, neg_smul, one_smul, smul_neg, add_neg_cancel, smul_zero]
  · obtain ⟨h1, h2⟩ := hasSum_kelvin_ballPoissonIntegral_pieces hn f hx
    have h := (h1.sub h2).const_smul (1 / 2 : ℝ)
    rw [← Function.Injective.hasSum_iff Sum.inr_injective] at h
    · convert h using 1
      funext k
      simp only [Function.comp_apply, Sum.elim_inr, neg_smul, one_smul, smul_neg, sub_neg_eq_add]
      rw [cliffordPolynomialRealize_sphericalDiracPiecePoly]
      simp only [Sum.elim_inr, sphericalDiracPieceDegree]
      rw [show n + 2 * (k + 1) - 2 = n + 2 * k by omega]
      module
    · rintro (k | k) hk
      · simp only [Sum.elim_inl, one_smul, sub_self, smul_zero]
      · exact absurd ⟨k, rfl⟩ hk

/-- **[BDeS09, Remark 6.1], the analytic signals**: `P[f] = ½(f + H[f]) = ∑ₖ P_k[f]` and
`P^⊥[f] = ½(f − H[f]) = ∑ₖ Q_k[f]` in `L₂(S^{n−1})`. -/
theorem hasSum_hardyProjection_pieces (f : CliffordSphereL2 n) :
    hardyProjection n f = (1 / 2 : ℝ) • (f + sphereHilbert n f) ∧
      HasSum (fun k => (sphericalDiracPiece n (.inl k)).starProjection f) (hardyProjection n f) ∧
    hardyOuterProjection n f = (1 / 2 : ℝ) • (f - sphereHilbert n f) ∧
      HasSum (fun k => (sphericalDiracPiece n (.inr k)).starProjection f)
        (hardyOuterProjection n f) := by
  have hP : hardyProjection n f = (1 / 2 : ℝ) • (f + sphereHilbert n f) := by
    rw [← sphereCauchyPlus_eq_hardyProjection, sphereCauchyPlus_apply, smul_add]
  have hQ : hardyOuterProjection n f = (1 / 2 : ℝ) • (f - sphereHilbert n f) := by
    rw [eq_sub_of_add_eq' (hardyProjection_add_hardyOuterProjection f), hP]
    module
  have hf := hasSum_starProjection_of_isHilbertSum (sphericalDiracPiece_isHilbertSum (n := n)) f
  have hH := hasSum_sphereHilbert f
  refine ⟨hP, ?_, hQ, ?_⟩
  · rw [hP]
    have h := (hf.add hH).const_smul (1 / 2 : ℝ)
    rw [← Function.Injective.hasSum_iff Sum.inl_injective] at h
    · convert h using 1
      funext k
      simp only [Function.comp_apply, Sum.elim_inl]
      module
    · rintro (k | k) hk
      · exact absurd ⟨k, rfl⟩ hk
      · simp
  · rw [hQ]
    have h := (hf.sub hH).const_smul (1 / 2 : ℝ)
    rw [← Function.Injective.hasSum_iff Sum.inr_injective] at h
    · convert h using 1
      funext k
      simp only [Function.comp_apply, Sum.elim_inr]
      module
    · rintro (k | k) hk
      · simp
      · exact absurd ⟨k, rfl⟩ hk

/-- The pieces of `hasSum_ballPoissonIntegral_pieces` written `P_k[f](x)` and `±x R_k[f](x)`. -/
theorem hasSum_ballPoissonIntegral_sum_elim (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    HasSum (fun i => (sphereMeasure n).real Set.univ • 𝔈
        (Sum.elim (fun k => cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inl k) f) x)
          (fun k => ιₙ x * cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inr k) f) x)
          i))
      (ballPoissonIntegral (sphereL2Clifford f) x) ∧
    HasSum (fun i => (sphereMeasure n).real Set.univ • 𝔈
        (Sum.elim (fun k => cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inl k) f) x)
          (fun k => -(ιₙ x *
            cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inr k) f) x)) i))
      (ballPoissonIntegral (sphereL2Clifford (sphereHilbert n f)) x) := by
  obtain ⟨h1, h2⟩ := hasSum_ballPoissonIntegral_pieces hn f hx
  refine ⟨?_, ?_⟩
  · convert h1 using 2 with i
    rw [cliffordPolynomialRealize_sphericalDiracPiecePoly]
  · convert h2 using 2 with i
    rw [cliffordPolynomialRealize_sphericalDiracPiecePoly]
    cases i <;> simp

/-- The pieces of `hasSum_kelvin_ballPoissonIntegral_pieces` written
`P_k[f](x)/r^{n+2k−2}` and `±x R_k[f](x)/r^{n+2k}`. -/
theorem hasSum_kelvin_ballPoissonIntegral_sum_elim (hn : 2 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    HasSum (fun i => (sphereMeasure n).real Set.univ • 𝔈
        (Sum.elim (fun k => (euclideanNorm x ^ (n + 2 * k - 2))⁻¹ •
            cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inl k) f) x)
          (fun k => (euclideanNorm x ^ (n + 2 * k))⁻¹ •
            (ιₙ x * cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inr k) f) x)) i))
      ((euclideanNorm x ^ (n - 2))⁻¹ •
        ballPoissonIntegral (sphereL2Clifford f) ((euclideanNormSq x)⁻¹ • x)) ∧
    HasSum (fun i => (sphereMeasure n).real Set.univ • 𝔈
        (Sum.elim (fun k => (euclideanNorm x ^ (n + 2 * k - 2))⁻¹ •
            cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inl k) f) x)
          (fun k => -((euclideanNorm x ^ (n + 2 * k))⁻¹ •
            (ιₙ x * cliffordPolynomialRealize n (sphericalDiracPieceMonogenic n (.inr k) f) x))) i))
      ((euclideanNorm x ^ (n - 2))⁻¹ •
        ballPoissonIntegral (sphereL2Clifford (sphereHilbert n f)) ((euclideanNormSq x)⁻¹ • x)) := by
  obtain ⟨h1, h2⟩ := hasSum_kelvin_ballPoissonIntegral_pieces hn f hx
  have hd : ∀ k, n + 2 * (k + 1) - 2 = n + 2 * k := fun k => by omega
  refine ⟨?_, ?_⟩
  · convert h1 using 2 with i
    rw [cliffordPolynomialRealize_sphericalDiracPiecePoly]
    cases i <;> simp [sphericalDiracPieceDegree, hd]
  · convert h2 using 2 with i
    rw [cliffordPolynomialRealize_sphericalDiracPiecePoly]
    cases i <;> simp [sphericalDiracPieceDegree, hd]

private theorem half_gegenbauer_index (n : ℕ) : ((n : ℝ) - 2) / 2 + 1 = (n : ℝ) / 2 := by ring

/-- `P(k + 1)` in the printed form of [BDeSE06, §4] and [BDeS09, §6], the index written `n/2`. -/
theorem sphericalMonogenicProjection_succ_ae_eq_neg_mul_half (hn : 2 ≤ n) (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n (k + 1) f =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (-(((sphereMeasure n).real Set.univ)⁻¹ • ιₙ (𝔢 (ω : 𝔼))) *
        sphereIntegral fun η =>
          ((gegenbauerPolynomial ((n : ℝ) / 2) (k + 1)).eval (inner ℝ (ω : 𝔼) η) • ιₙ (𝔢 (ω : 𝔼)) -
            (gegenbauerPolynomial ((n : ℝ) / 2) k).eval (inner ℝ (ω : 𝔼) η) • ιₙ (𝔢 (η : 𝔼))) *
          sphereL2Clifford f η) := by
  have h := sphericalMonogenicProjection_succ_ae_eq_neg_mul hn k f
  rwa [half_gegenbauer_index] at h

/-- `P(0)` in the printed form, the index written `n/2`. -/
theorem sphericalMonogenicProjection_zero_ae_eq_neg_mul_half (hn : 1 ≤ n) (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n 0 f =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (-(((sphereMeasure n).real Set.univ)⁻¹ • ιₙ (𝔢 (ω : 𝔼))) *
        sphereIntegral fun η =>
          ((gegenbauerPolynomial ((n : ℝ) / 2) 0).eval (inner ℝ (ω : 𝔼) η) • ιₙ (𝔢 (ω : 𝔼))) *
          sphereL2Clifford f η) := by
  have h := sphericalMonogenicProjection_zero_ae_eq_neg_mul hn f
  rwa [half_gegenbauer_index] at h

/-- `Q(k + 1) f (ω) = −σ⁻¹ ∫ (C_{k+1}^{n/2}(t) ω − C_k^{n/2}(t) η) η f(η) dσ(η)`. -/
theorem sphericalMonogenicPositionProjection_succ_ae_eq_half (hn : 2 ≤ n) (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n (k + 1) f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n (-((sphereMeasure n).real Set.univ)⁻¹ • sphereIntegral fun η =>
        (((gegenbauerPolynomial ((n : ℝ) / 2) (k + 1)).eval (inner ℝ (ω : 𝔼) η) •
            ιₙ (𝔢 (ω : 𝔼)) -
          (gegenbauerPolynomial ((n : ℝ) / 2) k).eval (inner ℝ (ω : 𝔼) η) • ιₙ (𝔢 (η : 𝔼))) *
          ιₙ (𝔢 (η : 𝔼))) * sphereL2Clifford f η) := by
  have h := sphericalMonogenicPositionProjection_succ_ae_eq_printed hn k f
  rwa [half_gegenbauer_index] at h

/-- `Q(0) f (ω) = −σ⁻¹ ∫ C_0^{n/2}(t) ω η f(η) dσ(η)`. -/
theorem sphericalMonogenicPositionProjection_zero_ae_eq_half (hn : 1 ≤ n)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n 0 f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n (-((sphereMeasure n).real Set.univ)⁻¹ • sphereIntegral fun η =>
        (((gegenbauerPolynomial ((n : ℝ) / 2) 0).eval (inner ℝ (ω : 𝔼) η) • ιₙ (𝔢 (ω : 𝔼))) *
          ιₙ (𝔢 (η : 𝔼))) * sphereL2Clifford f η) := by
  have h := sphericalMonogenicPositionProjection_zero_ae_eq_printed hn f
  rwa [half_gegenbauer_index] at h

/-- `not_forall_sphericalMonogenicPositionProjection_zero_ae_eq_mul_printed`, the index written
`n/2`. -/
theorem not_forall_sphericalMonogenicPositionProjection_zero_ae_eq_mul_half_printed (hn : 1 ≤ n) :
    ¬ ∀ f : CliffordSphereL2 n, sphericalMonogenicPositionProjection n 0 f =ᵐ[sphereMeasure n]
      fun ω => cliffordEuclideanCoord n
        (-(((sphereMeasure n).real Set.univ)⁻¹ • ιₙ (𝔢 (ω : 𝔼))) * sphereIntegral fun η =>
          (((gegenbauerPolynomial ((n : ℝ) / 2) 0).eval
              (inner ℝ (ω : 𝔼) η) • ιₙ (𝔢 (ω : 𝔼))) * ιₙ (𝔢 (η : 𝔼))) * sphereL2Clifford f η) := by
  have h := not_forall_sphericalMonogenicPositionProjection_zero_ae_eq_mul_printed (n := n) hn
  rwa [half_gegenbauer_index] at h

end CliffordAnalysis

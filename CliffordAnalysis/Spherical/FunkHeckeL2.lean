/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.MonogenicFunkHecke
public import CliffordAnalysis.Spherical.SphericalDiracFunctionalCalculus

/-!
# The Funk–Hecke integrals on `L²(σ; Cl_{0,n})`

[DSS92, III.4.1, (4.3)–(4.4), pp. 337–338] evaluates the plane-wave integrals
`∫ g(⟨x, ω⟩) h(ω) dσ(ω)` by expanding `h` into spherical monogenics,
`h = ∑_k P(k) h + Q(k) h` (II.1.3.4), and applying the Funk–Hecke theorem to each term, `P(k) h`
and `P(k)(ω h)` being spherical harmonics of degrees `k` and `k + 1`.  Here this is done for every
`h ∈ L²(σ; Cl_{0,n})` and `F` continuous on `[−1, 1]` (for `x = ρ ξ` take `F = g(ρ ·)`):

* `funkHeckeIntegral`, `continuous_funkHeckeIntegral`, `funkHeckeL2` — `η ↦ ∫ F(⟨ω, η⟩) h(ω) dσ(ω)`,
  continuous by dominated convergence, and its class `T_F h` in `L²`.
* `integral_comp_inner_smul_sphereRestrictEuclid` — Funk–Hecke for Clifford-valued spherical
  harmonics, in the Euclidean coordinates of `L²`.
* `inner_funkHeckeL2_sphereRestrictL2` — `⟪T_F h, H⟫ = λ_j(F) ⟪h, H⟫` for `H` homogeneous
  harmonic of degree `j`: Fubini for the symmetric kernel `F(⟨ω, η⟩)`.
* `funkHeckeEigenvalue`, `starProjection_funkHeckeL2` — **`T_F` acts on `M_k` by `λ_k(F)` and on
  `ω M_k` by `λ_{k+1}(F)`**: `P_i(T_F h) = μ_i P_i h` for every `h ∈ L²`.
* `hasSum_funkHeckeL2` — **(4.3)–(4.4) for every `h ∈ L²`**:
  `∫ F(⟨ω, ·⟩) h(ω) dσ(ω) = ∑_k λ_k(F) P(k) h + λ_{k+1}(F) Q(k) h` in `L²`.
* `mem_graph_sphereAngularFunL2_funkHeckeL2`, `exists_mem_graph_sphereAngularFunL2_funkHeckeL2` —
  **`T_F = φ(Γ)`** for any `φ` with `φ(−k) = λ_k(F)`, `φ(k + n − 1) = λ_{k+1}(F)`, which exists
  for `n ≥ 2`: the Funk–Hecke integrals are functions of the spherical Dirac operator
  (`Spherical/SphericalDiracFunctionalCalculus.lean`).
* Auxiliary: `exists_abs_le_of_continuousOn_Icc`, `continuous_comp_inner_unitSphere`,
  `sphereRestrictEuclid`, `sphericalDiracPieceDegree`, `exists_harmonic_of_mem_sphericalDiracPiece`.

## Deviations from the source

The source's `g` is complex valued and `h` takes values in `C_m`; here `F` is real (the real and
imaginary parts of `g(ρ ·)` separately) and `h ∈ L²(σ; Cl_{0,n})`, `m = n`, the integral being the
real-linear one.  The source writes the `ω M_k` part as `Q(k) h = −I* P(k) I* h` and applies
Funk–Hecke to `P(k)(ω h)`; here the pieces `ω M_k` of `L²` are used directly, their elements being
restrictions of harmonics of degree `k + 1`.  The source expands formally; here the identity holds
in `L²` with the series converging there, and the plane wave `x = ρ ξ` is read through `F`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- **The Funk–Hecke integral** `η ↦ ∫ F(⟨ω, η⟩) h(ω) dσ(ω)` of a class `h ∈ L²(σ; Cl_{0,n})`,
in Euclidean coordinates: [DSS92, III.4.1, (4.3), p. 337] for `x = η` on the sphere. -/
def funkHeckeIntegral (n : ℕ) (F : ℝ → ℝ) (h : CliffordSphereL2 n) (η : unitSphere n) :
    EuclideanSpace ℝ (Finset (Fin n)) :=
  ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • h ω ∂sphereMeasure n

variable {F : ℝ → ℝ}

/-- `F` is bounded on `[−1, 1]`. -/
theorem exists_abs_le_of_continuousOn_Icc (hF : ContinuousOn F (Icc (-1) 1)) :
    ∃ C, 0 ≤ C ∧ ∀ ω η : unitSphere n, |F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  refine ⟨max C 0, le_max_right _ _, fun ω η => ?_⟩
  have := hC _ (inner_unitSphere_mem_Icc ω η)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- `ω ↦ F(⟨ω, η⟩)` is continuous on the sphere, jointly in `(ω, η)`. -/
theorem continuous_comp_inner_unitSphere (hF : ContinuousOn F (Icc (-1) 1)) :
    Continuous fun p : unitSphere n × unitSphere n =>
      F (inner ℝ (p.1 : EuclideanSpace ℝ (Fin n)) p.2) :=
  hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)) fun p => inner_unitSphere_mem_Icc p.1 p.2

/-- **The Funk–Hecke integral of an `L²` class is continuous**, by dominated convergence. -/
theorem continuous_funkHeckeIntegral (hF : ContinuousOn F (Icc (-1) 1)) (h : CliffordSphereL2 n) :
    Continuous (funkHeckeIntegral n F h) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_of_continuousOn_Icc (n := n) hF
  have hcF := continuous_comp_inner_unitSphere (n := n) hF
  have hint : Integrable (fun ω => ‖h ω‖) (sphereMeasure n) :=
    ((Lp.memLp h).integrable one_le_two).norm
  refine continuous_of_dominated (bound := fun ω => C * ‖h ω‖) (fun η => ?_)
    (fun η => Filter.Eventually.of_forall fun ω => ?_) (hint.const_mul C)
    (Filter.Eventually.of_forall fun ω => ?_)
  · exact (hcF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable h)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC ω η) (norm_nonneg _)
  · exact (hcF.comp (continuous_const.prodMk continuous_id)).smul continuous_const

/-- **The Funk–Hecke integral as a class of `L²(σ; Cl_{0,n})`.** -/
def funkHeckeL2 (hF : ContinuousOn F (Icc (-1) 1)) (h : CliffordSphereL2 n) : CliffordSphereL2 n :=
  ContinuousMap.toLp (E := EuclideanSpace ℝ (Finset (Fin n))) 2 (sphereMeasure n) ℝ
    ⟨funkHeckeIntegral n F h, continuous_funkHeckeIntegral hF h⟩

theorem funkHeckeL2_ae_eq (hF : ContinuousOn F (Icc (-1) 1)) (h : CliffordSphereL2 n) :
    funkHeckeL2 hF h =ᵐ[sphereMeasure n] funkHeckeIntegral n F h :=
  ContinuousMap.coeFn_toLp (E := EuclideanSpace ℝ (Finset (Fin n))) (𝕜 := ℝ) (p := 2)
    (sphereMeasure n) _

/-- The Euclidean coordinates of a restricted polynomial. -/
def sphereRestrictEuclid (n : ℕ) (H : CliffordPolynomial n) (ω : unitSphere n) :
    EuclideanSpace ℝ (Finset (Fin n)) :=
  cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n (sphereRestrict n H ω))

theorem continuous_sphereRestrictEuclid (H : CliffordPolynomial n) :
    Continuous (sphereRestrictEuclid n H) :=
  (cliffordCoordinatesEuclideanEquiv n).continuous.comp
    (continuous_sphereCoordinates_sphereRestrict H)

/-- **Funk–Hecke in Euclidean coordinates**: for `H` homogeneous harmonic of degree `j`,
`∫ F(⟨ω, η⟩) H(ω) dσ(ω) = λ_j(F) H(η)`. -/
theorem integral_comp_inner_smul_sphereRestrictEuclid (hF : ContinuousOn F (Icc (-1) 1)) {j : ℕ}
    {H : CliffordPolynomial n} (hH : H ∈ homogeneousHarmonicSubmodule n j) (η : unitSphere n) :
    ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrictEuclid n H ω
        ∂sphereMeasure n =
      funkHeckeCoefficient n j F • sphereRestrictEuclid n H η := by
  have h := congrArg
    (fun a => cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n a))
    (sphereIntegral_comp_inner_smul_sphereRestrict hF hH η)
  simp only [euclideanCliffordCoordinateEquiv_sphereIntegral, map_smul] at h
  rw [sphereRestrictEuclid, ← h, ← ContinuousLinearEquiv.integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [sphereRestrictEuclid, sphereCoordinates_apply, map_smul]

/-- **The Funk–Hecke operator is symmetric against the spherical harmonics**: for `H` homogeneous
harmonic of degree `j` and `h ∈ L²`, `⟪T_F h, H⟫ = λ_j(F) ⟪h, H⟫` — Fubini for the symmetric kernel
`F(⟨ω, η⟩)`, and Funk–Hecke on `H`. -/
theorem inner_funkHeckeL2_sphereRestrictL2 (hF : ContinuousOn F (Icc (-1) 1))
    (h : CliffordSphereL2 n) {j : ℕ} {H : CliffordPolynomial n}
    (hH : H ∈ homogeneousHarmonicSubmodule n j) :
    inner ℝ (funkHeckeL2 hF h) (sphereRestrictL2 n H) =
      funkHeckeCoefficient n j F * inner ℝ h (sphereRestrictL2 n H) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_of_continuousOn_Icc (n := n) hF
  have hcF := continuous_comp_inner_unitSphere (n := n) hF
  have hY := continuous_sphereRestrictEuclid H
  obtain ⟨D, hD⟩ := (isCompact_univ (X := unitSphere n)).exists_bound_of_continuousOn
    hY.continuousOn
  have hD' : ∀ η, ‖sphereRestrictEuclid n H η‖ ≤ D := fun η => hD η (mem_univ _)
  have hD0 : 0 ≤ max D 0 := le_max_right _ _
  have hYae : sphereRestrictL2 n H =ᵐ[sphereMeasure n] sphereRestrictEuclid n H :=
    sphereRestrictL2_ae_eq H
  have hhint : Integrable (fun ω => ‖h ω‖) (sphereMeasure n) :=
    ((Lp.memLp h).integrable one_le_two).norm
  rw [L2.inner_def, L2.inner_def]
  -- the left side as a double integral
  have hL : ∫ η, inner ℝ (funkHeckeL2 hF h η) (sphereRestrictL2 n H η) ∂sphereMeasure n =
      ∫ η, ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) *
        inner ℝ (h ω) (sphereRestrictEuclid n H η) ∂sphereMeasure n ∂sphereMeasure n := by
    refine integral_congr_ae ?_
    filter_upwards [funkHeckeL2_ae_eq hF h, hYae] with η h1 h2
    rw [h1, h2, funkHeckeIntegral, real_inner_comm, ← integral_inner]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only
      rw [real_inner_comm, real_inner_smul_left]
    · exact Integrable.mono' (hhint.const_mul C)
        ((hcF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable h))
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC ω η) (norm_nonneg _))
  -- Fubini
  have hprod : Integrable (Function.uncurry fun η ω : unitSphere n =>
      F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * inner ℝ (h ω) (sphereRestrictEuclid n H η))
      ((sphereMeasure n).prod (sphereMeasure n)) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod (hhint.const_mul (C * max D 0)))
      ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine ((hcF.comp continuous_swap).aestronglyMeasurable).mul ?_
      exact ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd)).inner
        (hY.comp continuous_fst).aestronglyMeasurable
    · obtain ⟨η, ω⟩ := p
      simp only [Function.uncurry_apply_pair, one_mul, Real.norm_eq_abs, abs_mul]
      have h1 := hC ω η
      have h2 : |inner ℝ (h ω) (sphereRestrictEuclid n H η)| ≤ ‖h ω‖ * max D 0 :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hD' η).trans (le_max_left _ _)) (norm_nonneg _))
      calc |F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)| *
            |inner ℝ (h ω) (sphereRestrictEuclid n H η)| ≤ C * (‖h ω‖ * max D 0) :=
            mul_le_mul h1 h2 (abs_nonneg _) hC0
        _ = C * max D 0 * ‖h ω‖ := by ring
  rw [hL, integral_integral_swap hprod]
  -- the inner integral by Funk–Hecke
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hYae] with ω hω
  rw [hω]
  have hFH := integral_comp_inner_smul_sphereRestrictEuclid hF hH ω
  have hint2 : Integrable (fun η : unitSphere n => F (inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω) •
      sphereRestrictEuclid n H η) (sphereMeasure n) :=
    ((hcF.comp (continuous_id.prodMk continuous_const)).smul hY).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ η : unitSphere n, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) *
          inner ℝ (h ω) (sphereRestrictEuclid n H η) ∂sphereMeasure n
      = inner ℝ (h ω) (∫ η : unitSphere n, F (inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω) •
          sphereRestrictEuclid n H η ∂sphereMeasure n) := by
        rw [← integral_inner hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        simp only
        rw [real_inner_smul_right, real_inner_comm (η : EuclideanSpace ℝ (Fin n))]
    _ = funkHeckeCoefficient n j F * inner ℝ (h ω) (sphereRestrictEuclid n H ω) := by
        rw [hFH, real_inner_smul_right]

/-! ### The Funk–Hecke integral along `L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k` -/

/-- **The eigenvalues of the Funk–Hecke integral**: `λ_k(F)` on `M_k`, `λ_{k+1}(F)` on `ω M_k`,
[DSS92, III.4.1, (4.4), p. 338]. -/
def funkHeckeEigenvalue (n : ℕ) (F : ℝ → ℝ) : ℕ ⊕ ℕ → ℝ
  | .inl k => funkHeckeCoefficient n k F
  | .inr k => funkHeckeCoefficient n (k + 1) F

/-- The harmonic degree of a piece: `k` for `M_k`, `k + 1` for `ω M_k`. -/
def sphericalDiracPieceDegree : ℕ ⊕ ℕ → ℕ
  | .inl k => k
  | .inr k => k + 1

/-- Every element of a piece is the restriction of a homogeneous harmonic of its degree. -/
theorem exists_harmonic_of_mem_sphericalDiracPiece {i : ℕ ⊕ ℕ} {w : CliffordSphereL2 n}
    (hw : w ∈ sphericalDiracPiece n i) :
    ∃ H ∈ homogeneousHarmonicSubmodule n (sphericalDiracPieceDegree i),
      sphereRestrictL2 n H = w := by
  cases i with
  | inl k =>
    obtain ⟨M, hM, rfl⟩ := hw
    exact ⟨M, (mem_homogeneousHarmonicSubmodule M).2
      ⟨((mem_homogeneousMonogenicSubmodule M).1 hM).1, homogeneousMonogenic_harmonic ⟨M, hM⟩⟩,
      rfl⟩
  | inr k =>
    obtain ⟨Q, ⟨M, hM, rfl⟩, rfl⟩ := hw
    exact ⟨polynomialPosition M, (mem_homogeneousHarmonicSubmodule _).2
      ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule M).1 hM).1,
        polynomialHarmonic_polynomialPosition hM⟩, rfl⟩

theorem funkHeckeCoefficient_sphericalDiracPieceDegree (i : ℕ ⊕ ℕ) :
    funkHeckeCoefficient n (sphericalDiracPieceDegree i) F = funkHeckeEigenvalue n F i := by
  cases i <;> rfl

/-- **The Funk–Hecke integral acts on each piece by its eigenvalue**: `P_i(T_F h) = μ_i P_i h`,
`μ = λ_k(F)` on `M_k`, `λ_{k+1}(F)` on `ω M_k`. -/
theorem starProjection_funkHeckeL2 (hF : ContinuousOn F (Icc (-1) 1)) (h : CliffordSphereL2 n)
    (i : ℕ ⊕ ℕ) :
    (sphericalDiracPiece n i).starProjection (funkHeckeL2 hF h) =
      funkHeckeEigenvalue n F i • (sphericalDiracPiece n i).starProjection h := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
  obtain ⟨H, hH, rfl⟩ := exists_harmonic_of_mem_sphericalDiracPiece hw
  have hP := Submodule.starProjection_inner_eq_zero h _ hw
  rw [inner_sub_left] at hP ⊢
  rw [inner_funkHeckeL2_sphereRestrictL2 hF h hH, real_inner_smul_left,
    funkHeckeCoefficient_sphericalDiracPieceDegree, ← sub_eq_zero.1 hP, sub_self]

/-- **The Funk–Hecke integral through the expansion into spherical monogenics** [DSS92, III.4.1,
(4.3)–(4.4), pp. 337–338]: for `F` continuous on `[−1, 1]` and `h ∈ L²(σ; Cl_{0,n})`,
`∫ F(⟨ω, ·⟩) h(ω) dσ(ω) = ∑_k λ_k(F) P(k) h + λ_{k+1}(F) Q(k) h` in `L²`. -/
theorem hasSum_funkHeckeL2 (hF : ContinuousOn F (Icc (-1) 1)) (h : CliffordSphereL2 n) :
    HasSum (fun i => funkHeckeEigenvalue n F i • (sphericalDiracPiece n i).starProjection h)
      (funkHeckeL2 hF h) := by
  simpa only [starProjection_funkHeckeL2 hF h] using
    hasSum_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum (funkHeckeL2 hF h)

/-- **The Funk–Hecke integral is a function of the spherical Dirac operator**: if `φ(−k) = λ_k(F)`
and `φ(k + n − 1) = λ_{k+1}(F)`, then `T_F h = φ(Γ) h` for every `h ∈ L²` — `h` lies in the domain
of `φ(Γ)` and `(h, T_F h)` in its graph. -/
theorem mem_graph_sphereAngularFunL2_funkHeckeL2 (hF : ContinuousOn F (Icc (-1) 1))
    {φ : ℝ → ℝ} (hφ : ∀ i, φ (sphericalDiracEigenvalue n i) = funkHeckeEigenvalue n F i)
    (h : CliffordSphereL2 n) :
    (h, funkHeckeL2 hF h) ∈ (sphereAngularFunL2 n φ).graph := by
  have hμ : φ ∘ sphericalDiracEigenvalue n = funkHeckeEigenvalue n F := funext hφ
  rw [sphereAngularFunL2, hμ, mem_graph_diagonalOperator_iff _ sphericalDiracPiece_isHilbertSum]
  refine ⟨?_, starProjection_funkHeckeL2 hF h⟩
  rw [mem_diagonalDomain]
  simpa only [starProjection_funkHeckeL2 hF h] using
    (hasSum_norm_sq_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum
      (funkHeckeL2 hF h)).summable

/-- For `n ≥ 2` the eigenvalues `−k`, `k + n − 1` of `Γ` are distinct, so every Funk–Hecke
integral is `φ(Γ)` for some `φ`. -/
theorem exists_mem_graph_sphereAngularFunL2_funkHeckeL2 (hn : 2 ≤ n)
    (hF : ContinuousOn F (Icc (-1) 1)) :
    ∃ φ : ℝ → ℝ, ∀ h : CliffordSphereL2 n,
      (h, funkHeckeL2 hF h) ∈ (sphereAngularFunL2 n φ).graph := by
  have hinj : Function.Injective (sphericalDiracEigenvalue n) := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rintro (k | k) (l | l) hkl <;> simp only [sphericalDiracEigenvalue] at hkl
    · rw [show k = l by exact_mod_cast neg_inj.1 hkl]
    · have : (0 : ℝ) ≤ k := k.cast_nonneg
      have : (0 : ℝ) ≤ l := l.cast_nonneg
      linarith
    · have : (0 : ℝ) ≤ k := k.cast_nonneg
      have : (0 : ℝ) ≤ l := l.cast_nonneg
      linarith
    · rw [show k = l by exact_mod_cast (by linarith : (k : ℝ) = l)]
  exact ⟨Function.extend (sphericalDiracEigenvalue n) (funkHeckeEigenvalue n F) 0,
    mem_graph_sphereAngularFunL2_funkHeckeL2 hF fun i => hinj.extend_apply _ _ i⟩

end CliffordAnalysis

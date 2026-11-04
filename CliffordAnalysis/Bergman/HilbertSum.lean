/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Bergman.Density

/-!
# The Bergman space as a Hilbert sum of spherical monogenics

The classes of the inner spherical monogenics `M_k` on the unit ball are mutually orthogonal
[BDS82, (29.8), p. 233] and span a dense subspace of `ML²(B(0,1))` [BDS82, 29.7.2, p. 232]
(`topologicalClosure_bergmanPolynomials`): the Bergman space is their Hilbert sum.

## Main results

* `inner_ballPolynomialL2` — `⟨P, Q⟩ = ∫_{B(0,1)} [P̄ Q]₀ dx` for the classes of polynomials.
* `inner_ballPolynomialL2_eq_zero` — **the classes of `M_j` and `M_k`, `j ≠ k`, are orthogonal**.
* `bergmanPiece`, `bergmanPiece_isHilbertSum` — **`ML²(B(0,1)) = ⨁̂ₖ M_k`**, `n ≥ 2`, and Parseval
  (`hasSum_norm_sq_starProjection_bergmanPiece`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The inner product of the classes of two polynomials** is `∫_{B(0,1)} [P̄ Q]₀ dx`. -/
theorem inner_ballPolynomialL2 (P Q : CliffordPolynomial n) :
    inner ℝ (ballPolynomialL2 n P) (ballPolynomialL2 n Q) =
      ∫ x in euclideanBall 0 1, cliffordScalarCoord n
        (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x) := by
  set e := euclideanSpaceEquiv n
  have hmp := measurePreserving_euclideanSpaceEquiv (n := n)
  have hme := e.toHomeomorph.measurableEmbedding
  have hae : (fun a => inner ℝ ((ballPolynomialL2 n P : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) a)
      ((ballPolynomialL2 n Q : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) a)) =ᵐ[volume.restrict
        (ball (0 : 𝔼) 1)] fun a => inner ℝ (ballCoordinates (cliffordPolynomialRealize n P) a)
          (ballCoordinates (cliffordPolynomialRealize n Q) a) := by
    filter_upwards [ballPolynomialL2_ae_eq P, ballPolynomialL2_ae_eq Q] with a h₁ h₂
    rw [h₁, h₂]
  rw [L2.inner_def, integral_congr_ae hae, ← preimage_euclideanBall_zero_one,
    ← hmp.setIntegral_preimage_emb hme]
  refine setIntegral_congr_fun (e.continuous.measurable (measurableSet_euclideanBall _ _)) fun y _ => ?_
  simp only [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply,
    inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv]

/-- **The classes of the spherical monogenics of different degrees are orthogonal on the ball**
[BDS82, (29.8), p. 233], `n ≥ 2`: `∫_{B(0,1)} [P̄ Q]₀ dx = ∑ᵢ ⟨P(i) P|_S, P(i) Q|_S⟩/(2i + n) = 0` for
`P ∈ M_j`, `Q ∈ M_k`, `j ≠ k` (`hasSum_setIntegral_euclideanBall_cliffordScalarCoord_mul`). -/
theorem inner_ballPolynomialL2_eq_zero (hn : 2 ≤ n) {j k : ℕ} (hjk : j ≠ k)
    {P Q : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n j)
    (hQ : Q ∈ homogeneousMonogenicSubmodule n k) :
    inner ℝ (ballPolynomialL2 n P) (ballPolynomialL2 n Q) = 0 := by
  have hmon : ∀ {i} {M : CliffordPolynomial n}, M ∈ homogeneousMonogenicSubmodule n i →
      CliffordContDiffOn 2 (cliffordPolynomialRealize n M) Set.univ ∧
        Set.EqOn (smoothDirac (cliffordPolynomialRealize n M)) 0 Set.univ := fun hM =>
    ⟨(cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth _)).contDiffOn.of_le (by simp),
      fun x _ => by
        rw [smoothDirac_cliffordPolynomialRealize, ((mem_homogeneousMonogenicSubmodule _).1 hM).2,
          map_zero]⟩
  have hF : ∀ M : CliffordPolynomial n, ∀ ω : unitSphere n, sphereRestrictCoord n M ω =
      cliffordCoordinatesL2 (cliffordPolynomialRealize n M) ((1 : ℝ) • (ω : 𝔼)) := fun M ω => by
    simp [sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_apply,
      cliffordCoordinatesL2, cliffordCoordinates_apply]
  have h := hasSum_setIntegral_euclideanBall_cliffordScalarCoord_mul hn isOpen_univ (hmon hP).1
    (hmon hP).2 (hmon hQ).1 (hmon hQ).2 (R := 2) one_lt_two (fun _ _ => Set.mem_univ _)
    (sphereRestrictCoord n P) (sphereRestrictCoord n Q) (hF P) (hF Q)
  have hproj : ∀ {i l} {M : CliffordPolynomial n}, M ∈ homogeneousMonogenicSubmodule n l →
      sphericalMonogenicProjection n i (sphereContinuousL2 n (sphereRestrictCoord n M)) =
        if i = l then sphereRestrictL2 n M else 0 := fun {i l} {M} hM => by
    have hmem : sphereRestrictL2 n M ∈ sphericalMonogenicL2 n l := ⟨M, hM, rfl⟩
    change (sphericalMonogenicL2 n i).starProjection (sphereRestrictL2 n M) = _
    split_ifs with hil
    · subst hil
      exact Submodule.starProjection_eq_self_iff.2 hmem
    · exact (Submodule.starProjection_apply_eq_zero_iff _).2
        (Submodule.isOrtho_iff_le.1 (sphericalMonogenicL2_isOrtho (Ne.symm hil)) hmem)
  have hzero : ∀ i : ℕ, inner ℝ (sphericalMonogenicProjection n i
      (sphereContinuousL2 n (sphereRestrictCoord n P)))
      (sphericalMonogenicProjection n i (sphereContinuousL2 n (sphereRestrictCoord n Q))) /
        (2 * i + n) = 0 := fun i => by
    rw [hproj hP, hproj hQ]
    split_ifs with h1 h2 <;> simp_all
  simp only [hzero] at h
  rw [inner_ballPolynomialL2]
  exact (hasSum_zero.unique h).symm

/-- The classes of `M_k` inside the Bergman space. -/
def bergmanPiece (n k : ℕ) : Submodule ℝ (bergmanSpace n) :=
  ((homogeneousMonogenicSubmodule n k).map (ballPolynomialL2 n)).comap (bergmanSpace n).subtype

theorem map_ballPolynomialL2_le_bergmanSpace (k : ℕ) :
    (homogeneousMonogenicSubmodule n k).map (ballPolynomialL2 n) ≤ bergmanSpace n :=
  Submodule.map_le_iff_le_comap.2 fun _ hP => ballPolynomialL2_mem_bergmanSpace hP

instance bergmanPiece.instFiniteDimensional (k : ℕ) : FiniteDimensional ℝ (bergmanPiece n k) :=
  LinearEquiv.finiteDimensional
    (Submodule.comapSubtypeEquivOfLe (map_ballPolynomialL2_le_bergmanSpace k)).symm

/-- The pieces are mutually orthogonal, `n ≥ 2` (`inner_ballPolynomialL2_eq_zero`). -/
theorem bergmanPiece_orthogonalFamily (hn : 2 ≤ n) :
    OrthogonalFamily ℝ (fun k => bergmanPiece n k) fun k => (bergmanPiece n k).subtypeₗᵢ := by
  refine orthogonalFamily_iff_pairwise.2 fun j k hjk => ?_
  refine Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv => ?_
  obtain ⟨P, hP, hPu⟩ := hu
  obtain ⟨Q, hQ, hQv⟩ := hv
  rw [Submodule.coe_inner]
  change inner ℝ ((bergmanSpace n).subtype u) ((bergmanSpace n).subtype v) = 0
  rw [← hPu, ← hQv]
  exact inner_ballPolynomialL2_eq_zero hn hjk hP hQ

/-- **The Bergman space is the Hilbert sum of the classes of the spherical monogenics**, `n ≥ 2`:
`ML²(B(0,1)) = ⨁̂ₖ M_k` [BDS82, 29.7.2 and (29.8), pp. 232–233]; orthogonal
(`bergmanPiece_orthogonalFamily`) and total (`topologicalClosure_bergmanPolynomials`). -/
theorem bergmanPiece_isHilbertSum (hn : 2 ≤ n) :
    haveI := completeSpace_bergmanSpace (n := n) hn
    IsHilbertSum ℝ (fun k => bergmanPiece n k) fun k => (bergmanPiece n k).subtypeₗᵢ := by
  have := completeSpace_bergmanSpace (n := n) hn
  refine IsHilbertSum.mkInternal _ (bergmanPiece_orthogonalFamily hn) fun f _ => ?_
  -- the pieces map onto the polynomial part
  have hmap : (⨆ k, bergmanPiece n k).map (bergmanSpace n).subtype = bergmanPolynomials n := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun k => ?_
    rw [bergmanPiece, Submodule.map_comap_subtype, inf_eq_right.2
      (map_ballPolynomialL2_le_bergmanSpace k)]
  have hf : (f : CliffordUnitBallL2 n) ∈ closure (bergmanPolynomials n : Set (CliffordUnitBallL2 n)) := by
    rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe, topologicalClosure_bergmanPolynomials hn]
    exact f.2
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (f : CliffordUnitBallL2 n) ∈ closure (Subtype.val '' ((⨆ k, bergmanPiece n k : Submodule ℝ
    (bergmanSpace n)) : Set (bergmanSpace n)))
  rw [← Submodule.coe_subtype, ← Submodule.map_coe, hmap]
  exact hf

/-- **Parseval in the Bergman space**, `n ≥ 2`: `‖f‖² = ∑ₖ ‖Πₖ f‖²`, `Πₖ` the orthogonal projection
onto the classes of `M_k`. -/
theorem hasSum_norm_sq_starProjection_bergmanPiece (hn : 2 ≤ n) (f : bergmanSpace n) :
    haveI := completeSpace_bergmanSpace (n := n) hn
    HasSum (fun k => ‖(bergmanPiece n k).starProjection f‖ ^ 2) (‖f‖ ^ 2) := by
  have := completeSpace_bergmanSpace (n := n) hn
  exact hasSum_norm_sq_starProjection_of_isHilbertSum (bergmanPiece_isHilbertSum hn) f

end CliffordAnalysis

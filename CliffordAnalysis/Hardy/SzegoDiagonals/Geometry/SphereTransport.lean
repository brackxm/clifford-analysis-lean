/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.ShapeBridge
public import ClassicalAnalysis.SzegoDiagonals.Geometry.SphereTransport

@[expose] public section

/-!
# Transport between the sphere and the actual unit-ball boundary

The spherical measure is originally defined through polar coordinates, whereas
the smooth-domain surface measure is defined from the defining function.  This
file identifies these actual measures using their proved divergence theorems.

Clifford-free, the identification of the two surface measures of the unit sphere and the
retraction onto it:
`ClassicalAnalysis/SzegoDiagonals/Geometry/SphereTransport.lean`.
-/

noncomputable section

open Set MeasureTheory Filter Metric InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingSphereTransport

open ClassicalAnalysis.SzegoDiagonals.ExistingSphereTransport

open ExistingShapeBridge

theorem sphereInclusion_measurePreserving (m : ℕ) (hm : 0 < m) :
    MeasurePreserving (Subtype.val : unitSphere m → EuclideanSpace ℝ (Fin m))
      (sphereMeasure m) (unitBallDomain m).surfaceMeasure :=
  ⟨measurable_subtype_coe, (unitBall_surfaceMeasure_eq_map m hm).symm⟩

/-- Restriction to the sphere is an isometry for the actual Clifford-valued
`L²` spaces. -/
def unitBallToSphereL2 (m : ℕ) (hm : 0 < m) :
    HypersurfaceL2 (unitBallDomain m) →ₗᵢ[ℝ] CliffordSphereL2 m :=
  Lp.compMeasurePreservingₗᵢ ℝ
    (Subtype.val : unitSphere m → EuclideanSpace ℝ (Fin m))
    (sphereInclusion_measurePreserving m hm)

theorem sphereRetraction_measurePreserving (m : ℕ) (hm : 0 < m) :
    MeasurePreserving (sphereRetraction m hm) (unitBallDomain m).surfaceMeasure
      (sphereMeasure m) := by
  refine ⟨measurable_sphereRetraction m hm, ?_⟩
  rw [unitBall_surfaceMeasure_eq_map m hm,
    Measure.map_map (measurable_sphereRetraction m hm) measurable_subtype_coe]
  have he : (sphereRetraction m hm) ∘
      (Subtype.val : unitSphere m → EuclideanSpace ℝ (Fin m)) = id :=
    funext (sphereRetraction_coe m hm)
  rw [he, Measure.map_id]

/-- The isometry from `L²` of the sphere to `L²` of the boundary of the unit ball, inverse to
`unitBallToSphereL2`. -/
def sphereToUnitBallL2 (m : ℕ) (hm : 0 < m) :
    CliffordSphereL2 m →ₗᵢ[ℝ] HypersurfaceL2 (unitBallDomain m) :=
  Lp.compMeasurePreservingₗᵢ ℝ (sphereRetraction m hm)
    (sphereRetraction_measurePreserving m hm)

theorem unitBallToSphereL2_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (unitBallToSphereL2 m hm) := by
  intro f
  refine ⟨sphereToUnitBallL2 m hm f, ?_⟩
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : (sphereRetraction m hm) ∘
      (Subtype.val : unitSphere m → EuclideanSpace ℝ (Fin m)) = id :=
    funext (sphereRetraction_coe m hm)
  simp only [he, Lp.compMeasurePreserving_id_apply]

/-- The actual sphere and unit-ball boundary `L²` spaces are linearly
isometrically equivalent by restriction. -/
def unitBallSphereL2Equiv (m : ℕ) (hm : 0 < m) :
    HypersurfaceL2 (unitBallDomain m) ≃ₗᵢ[ℝ] CliffordSphereL2 m :=
  LinearIsometryEquiv.ofSurjective (unitBallToSphereL2 m hm)
    (unitBallToSphereL2_surjective m hm)

theorem unitBallSphereL2Equiv_apply (m : ℕ) (hm : 0 < m)
    (f : HypersurfaceL2 (unitBallDomain m)) :
    unitBallSphereL2Equiv m hm f = unitBallToSphereL2 m hm f := rfl

/-- On actual continuous boundary densities, restriction is represented by
the same Clifford-valued function on the sphere. -/
theorem unitBallToSphereL2_boundaryL2 (m : ℕ) (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun x => cliffordEuclideanCoord m (u x)) 2
      (unitBallDomain m).surfaceMeasure)
    (F : C(unitSphere m, EuclideanCliffordCoordinates m))
    (hF : ∀ θ, F θ = euclideanCliffordCoordinateEquiv m (u θ)) :
    unitBallToSphereL2 m hm (boundaryL2 (unitBallDomain m) u) =
      sphereContinuousL2 m F := by
  apply Lp.ext
  filter_upwards
    [Lp.coeFn_compMeasurePreserving (boundaryL2 (unitBallDomain m) u)
      (sphereInclusion_measurePreserving m hm),
    (sphereInclusion_measurePreserving m hm).quasiMeasurePreserving.ae
      (boundaryL2_ae_eq hu), sphereContinuousL2_ae_eq F] with θ h₁ h₂ h₃
  change Lp.compMeasurePreserving _ _ (boundaryL2 (unitBallDomain m) u) θ = _
  rw [h₁, Function.comp_apply, h₂, h₃, hF θ]
  rfl

theorem unitBallToSphereL2_monogenicInner_mem_hardyL2 {n : ℕ} (hn : 2 ≤ n + 1)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : g ∈ monogenicInner (unitBallDomain (n + 1))) :
    unitBallToSphereL2 (n + 1) (Nat.succ_pos n)
      (boundaryL2 (unitBallDomain (n + 1))
        (fun x => g (euclideanSpaceEquiv (n + 1) x))) ∈ hardyL2 (n + 1) := by
  let G : C(ℝ × unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)) :=
    ⟨fun p => cliffordCoordinatesL2 g (p.1 •
      (p.2 : EuclideanSpace ℝ (Fin (n + 1)))), by
        exact hg.1.continuous.comp
          ((euclideanSpaceEquiv (n + 1)).continuous.comp
            (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))⟩
  let F := ContinuousMap.curry G
  have hclass := unitBallToSphereL2_boundaryL2 (n + 1) (Nat.succ_pos n)
    (memLp_boundary_of_cliffordSmooth hg.1) (F 1) (fun θ => by simp [F, G,
      cliffordCoordinatesL2, cliffordCoordinates_apply])
  rw [hclass]
  refine mem_hardyL2_of_tendsto hn (isOpen_domainInner _)
    (hg.1.of_le (by simp)).contDiffOn hg.2 ?_ F (fun _ _ _ _ => rfl) ?_
  · rw [preimage_domainInner, unitBall_inner_eq]
  · exact ((sphereContinuousL2 (n + 1)).continuous.tendsto (F 1)).comp
      ((F.continuous.tendsto 1).mono_left nhdsWithin_le_nhds)

theorem unitBallToSphereL2_mem_hardyL2_of_mem {n : ℕ} (hn : 2 ≤ n + 1)
    {f : HypersurfaceL2 (unitBallDomain (n + 1))}
    (hf : f ∈ hardyPlusBoundary (unitBallDomain (n + 1))) :
    unitBallToSphereL2 (n + 1) (Nat.succ_pos n) f ∈ hardyL2 (n + 1) := by
  have hle : hardyPlusBoundary (unitBallDomain (n + 1)) ≤
      (hardyL2 (n + 1)).comap
        (unitBallToSphereL2 (n + 1) (Nat.succ_pos n)).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨g, rfl⟩
      exact unitBallToSphereL2_monogenicInner_mem_hardyL2 hn g.property
    · exact isClosed_hardyL2.preimage
        (unitBallToSphereL2 (n + 1) (Nat.succ_pos n)).continuous
  exact hle hf

theorem unitBallToSphereL2_polynomial (n : ℕ) (P : CliffordPolynomial (n + 1)) :
    unitBallToSphereL2 (n + 1) (Nat.succ_pos n)
      (boundaryL2 (unitBallDomain (n + 1))
        (fun x => cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) x))) =
      sphereRestrictL2 (n + 1) P := by
  exact unitBallToSphereL2_boundaryL2 (n + 1) (Nat.succ_pos n)
    (memLp_boundary_of_cliffordSmooth (cliffordPolynomialRealize_smooth P))
    (sphereRestrictCoord (n + 1) P) (fun θ => rfl)

theorem polynomial_boundary_mem_hardyPlusBoundary (n : ℕ)
    {P : CliffordPolynomial (n + 1)} (hP : PolynomialMonogenic P) :
    boundaryL2 (unitBallDomain (n + 1))
      (fun x => cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) x)) ∈
      hardyPlusBoundary (unitBallDomain (n + 1)) := by
  apply Submodule.le_topologicalClosure
  have hPm := polynomialMonogenic_realize_smoothMonogenic hP
  refine ⟨⟨cliffordPolynomialRealize (n + 1) P, hPm.1, ?_⟩, rfl⟩
  intro x _
  exact congrFun hPm.2 x

theorem unitBallSphereL2Equiv_symm_mem_hardyPlusBoundary {n : ℕ}
    {f : CliffordSphereL2 (n + 1)} (hf : f ∈ hardyL2 (n + 1)) :
    (unitBallSphereL2Equiv (n + 1) (Nat.succ_pos n)).symm f ∈
      hardyPlusBoundary (unitBallDomain (n + 1)) := by
  let E := unitBallSphereL2Equiv (n + 1) (Nat.succ_pos n)
  have hle : hardyL2 (n + 1) ≤
      (hardyPlusBoundary (unitBallDomain (n + 1))).comap E.symm.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · refine iSup_le fun k => ?_
      rintro _ ⟨P, hP, rfl⟩
      change E.symm (sphereRestrictL2 (n + 1) P) ∈
        hardyPlusBoundary (unitBallDomain (n + 1))
      have he : E.symm (sphereRestrictL2 (n + 1) P) =
          boundaryL2 (unitBallDomain (n + 1))
            (fun x => cliffordPolynomialRealize (n + 1) P
              (euclideanSpaceEquiv (n + 1) x)) := by
        apply E.injective
        rw [E.apply_symm_apply]
        exact (unitBallToSphereL2_polynomial n P).symm
      rw [he]
      exact polynomial_boundary_mem_hardyPlusBoundary n
        ((mem_homogeneousMonogenicSubmodule P).1 hP).2
    · exact (Submodule.isClosed_topologicalClosure _).preimage E.symm.continuous
  exact hle hf

/-- Restriction identifies the Hardy subspace defined from smooth monogenic
boundary traces with the spherical spectral Hardy subspace. -/
theorem map_hardyPlusBoundary (n : ℕ) (hn : 2 ≤ n + 1) :
    (hardyPlusBoundary (unitBallDomain (n + 1))).map
      (unitBallToSphereL2 (n + 1) (Nat.succ_pos n)).toLinearMap =
        hardyL2 (n + 1) := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact unitBallToSphereL2_mem_hardyL2_of_mem hn hf
  · intro f hf
    refine ⟨(unitBallSphereL2Equiv (n + 1) (Nat.succ_pos n)).symm f,
      unitBallSphereL2Equiv_symm_mem_hardyPlusBoundary hf, ?_⟩
    exact (unitBallSphereL2Equiv (n + 1) (Nat.succ_pos n)).apply_symm_apply f

/-- The actual hypersurface Szegő projection is carried to the spherical
Hardy projection by the proved `L²` isometry. -/
theorem unitBallToSphereL2_hardyProjection (n : ℕ) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 (unitBallDomain (n + 1))) :
    unitBallToSphereL2 (n + 1) (Nat.succ_pos n)
      ((hypersurfaceHilbertData (unitBallDomain (n + 1)) hn).P f) =
      hardyProjection (n + 1)
        (unitBallToSphereL2 (n + 1) (Nat.succ_pos n) f) := by
  have hmap : ((hypersurfaceHilbertData (unitBallDomain (n + 1)) hn).hardyPlus).map
      (unitBallToSphereL2 (n + 1) (Nat.succ_pos n)).toLinearMap = hardyL2 (n + 1) := by
    rw [← hardyPlusBoundary_eq hn]
    exact map_hardyPlusBoundary n hn
  let : (((hypersurfaceHilbertData (unitBallDomain (n + 1)) hn).hardyPlus).map
      (unitBallToSphereL2 (n + 1) (Nat.succ_pos n)).toLinearMap).HasOrthogonalProjection := by
    rw [hmap]
    infer_instance
  have h := (unitBallToSphereL2 (n + 1) (Nat.succ_pos n)).map_starProjection
    (hypersurfaceHilbertData (unitBallDomain (n + 1)) hn).hardyPlus f
  simp only [hmap] at h
  exact h

end CliffordAnalysis.SzegoDiagonals.ExistingSphereTransport

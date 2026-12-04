/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicAnnulusCauchy

/-!
# Stokes' and Cauchy's theorems on an annulus, for a quaternion variable

For `f`, `g : ℝ⁴ → ℍ` of class `C¹` near the closed annulus `R₁ ≤ |y − c| ≤ R₂`,
`∫_{|y−c|=R₂} f dσ g − ∫_{|y−c|=R₁} f dσ g = ∫_{R₁<|y−c|<R₂} (fD·g + f·Dg)`
(`quaternionBallFlux_sub_eq_integral_annulus`), so for `f` right and `g` left monogenic the two
fluxes agree (`quaternionBallFlux_eq_of_annulus`) [Bra76a, Theorem 2.1, on an annulus].

## The argument

As on balls (`quaternionBallFlux_eq_integral`): through the corner `ℍ ⊂ Cl_{0,3}`, the CK flux, and
`θ`, `Φ` to `ℝ⁴`, where Stokes' theorem on the annulus is
`ballFluxMul_sub_ballFluxMul_eq_integral`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **Stokes' theorem on an annulus**, CK model:
`∫_{|y−c|=R₂} g dσ f − ∫_{|y−c|=R₁} g dσ f = ∫_{R₁<|y−c|<R₂} ((g D) f + g (D f))`. -/
theorem ckBallFlux_sub_eq_integral_annulus {c : EuclideanPoint (n + 1)} {R₁ R₂ : ℝ}
    (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U)
    (hg : ContDiffOn ℝ 1 (fun y => 𝔈 n (g y)) U) (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) U) :
    ckBallFlux c R₂ g f - ckBallFlux c R₁ g f = ∫ y in euclideanAnnulus c R₁ R₂,
      𝔈 n (ckPointRightDirac g y * f y + g y * ckPointDirac f y) := by
  apply ckVectorAlgHom_coordinateMap_injective
  have hg' : CliffordContDiffOn 1 (fun y => ckVectorAlgHom n (g y)) U :=
    cliffordContDiffOn_ckLinearMap (ckVectorAlgHom n).toLinearMap hg
  rw [map_sub, ckCoordinateMap_ckBallFlux, ckCoordinateMap_ckBallFlux,
    ballFluxMul_sub_ballFluxMul_eq_integral h1 h12 hU hsub hg'
      (cliffordContDiffOn_ckLinearMap (ckToVector n) hf),
    ← integral_comp_comm_of_injective _ ckVectorAlgHom_coordinateMap_injective]
  refine setIntegral_congr_fun (isOpen_euclideanAnnulus c R₁ R₂).measurableSet fun y hy => ?_
  have hyU := hsub (euclideanAnnulus_subset c R₁ R₂ hy)
  have hgd := (hg.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
  have hfd := (hf.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
  rw [cliffordCoordinates_apply, ckCoordinateMap_apply, AlgHom.toLinearMap_apply,
    smoothRightDirac_ckVectorAlgHom_mul hgd, smoothDirac_ckToVector hfd, map_add (ckVectorAlgHom n),
    map_mul (ckVectorAlgHom n) (g y), map_add]

local notation "ℍ" => Quaternion ℝ

/-- **Stokes' theorem on an annulus** [Bra76a, Theorem 2.1]: for `f`, `g` of class `C¹` near the
closed annulus, `∫_{|y−c|=R₂} f dσ g − ∫_{|y−c|=R₁} f dσ g = ∫_{R₁<|y−c|<R₂} (fD·g + f·Dg)`. -/
theorem quaternionBallFlux_sub_eq_integral_annulus {c : EuclideanPoint 4} {R₁ R₂ : ℝ}
    (h1 : 0 < R₁) (h12 : R₁ < R₂) {f g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hg : ContDiffOn ℝ 1 g U) :
    quaternionBallFlux c R₂ f g - quaternionBallFlux c R₁ f g =
      ∫ y in euclideanAnnulus c R₁ R₂, (quaternionRightDirac f y * g y + f y * quaternionDirac g y) := by
  apply quaternionCornerCoord_injective
  rw [map_sub, ← quaternionBallFlux_quaternionCorner, ← quaternionBallFlux_quaternionCorner,
    ckBallFlux_sub_eq_integral_annulus h1 h12 hU hsub
      (contDiffOn_quaternionCornerCoord hf) (contDiffOn_quaternionCornerCoord hg),
    ← integral_quaternionCorner]
  refine setIntegral_congr_fun (isOpen_euclideanAnnulus c R₁ R₂).measurableSet fun y _ => ?_
  simp only [ckPointRightDirac_quaternionCorner, ckPointDirac_quaternionCorner,
    quaternionCorner_mul_quaternionCorner, map_add]

/-- **Cauchy's theorem on an annulus**: for `f` right and `g` left monogenic of class `C¹` near the
closed annulus, `∫_{|y−c|=R₂} f dσ g = ∫_{|y−c|=R₁} f dσ g`. -/
theorem quaternionBallFlux_eq_of_annulus {c : EuclideanPoint 4} {R₁ R₂ : ℝ}
    (h1 : 0 < R₁) (h12 : R₁ < R₂) {f g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hg : ContDiffOn ℝ 1 g U) (hDf : EqOn (quaternionRightDirac f) 0 U)
    (hDg : EqOn (quaternionDirac g) 0 U) :
    quaternionBallFlux c R₂ f g = quaternionBallFlux c R₁ f g := by
  rw [← sub_eq_zero, quaternionBallFlux_sub_eq_integral_annulus h1 h12 hU hsub hf hg,
    setIntegral_congr_fun (g := fun _ => 0) (isOpen_euclideanAnnulus c R₁ R₂).measurableSet
      fun y hy => by
        have hy' := hsub (euclideanAnnulus_subset c R₁ R₂ hy)
        simp [hDf hy', hDg hy']]
  simp

/-- **Cauchy's theorem on a ball with holes**: for `g` left monogenic of class `C¹` near a closed
ball minus finitely many points `a_j`, with disjoint closed balls `|y − a_j| ≤ r_j` inside,
`∫_{|y−c|=R} dσ g = ∑_j ∫_{|y−a_j|=r_j} dσ g`. -/
theorem quaternionBallFlux_one_eq_sum {ι : Type*} (s : Finset ι) {c : EuclideanPoint 4} {R : ℝ}
    (hR : 0 < R) {a : ι → EuclideanPoint 4} {r : ι → ℝ} (hr : ∀ j ∈ s, 0 < r j)
    (hin : ∀ j ∈ s, euclideanClosedBall (a j) (r j) ⊆ euclideanBall c R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (euclideanClosedBall (a i) (r i)) (euclideanClosedBall (a j) (r j)))
    {g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R \ a '' s ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hD : EqOn (quaternionDirac g) 0 U) :
    quaternionBallFlux c R (fun _ => 1) g = ∑ j ∈ s, quaternionBallFlux (a j) (r j) (fun _ => 1) g := by
  apply quaternionCornerCoord_injective
  apply ckVectorAlgHom_coordinateMap_injective (n := 3)
  rw [map_sum, map_sum]
  simp only [← quaternionBallFlux_quaternionCorner, ckCoordinateMap_ckBallFlux]
  have hgc : ContDiffOn ℝ 1 (fun y => 𝔈 3 (quaternionCorner (g y))) U :=
    contDiffOn_quaternionCornerCoord hg
  refine ballFluxMul_eq_sum_ballFluxMul s hR hr hin hdisj hU hsub ?_
    (cliffordContDiffOn_ckLinearMap (ckToVector 3) hgc) ?_ ?_
  · unfold CliffordContDiffOn; exact contDiffOn_const
  · intro y _; simp [smoothRightDirac, smoothPartial_const]
  · intro y hy
    have hd := (hgc.differentiableOn one_ne_zero y hy).differentiableAt (hU.mem_nhds hy)
    rw [smoothDirac_ckToVector hd, ckPointDirac_quaternionCorner, hD hy]
    simp

end CliffordAnalysis

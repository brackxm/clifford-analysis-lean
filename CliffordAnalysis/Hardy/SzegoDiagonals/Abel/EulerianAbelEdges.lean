/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.EulerianAbelConvergence
public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelOperatorKernel

@[expose] public section

/-!
# Move the degrees into the three actual Abel edges

The initial ball column and the round evaluation column are both
degree-zero. Write L_i = N T_i + T_i (N+n). The left evaluation
kills the first N and the rightmost N kills the input constant.
Only two binary choices at the internal vertices remain.

The resulting four terms consist of actual projected cap multipliers
and three weighted Abel edges S^b N^a A_r, S=N+n. These edges
have exact spectral coefficients (d+n)^b d^a r^d.
This is the operator algebra needed for the four literal radial
Euler shifts; it does not yet differentiate their integral kernels.

All declarations are uncompiled source candidates.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianAbelEdges

open ExistingAbelRegularity ExistingEulerianTransportCorrection
open ExistingEulerianDegreeRecurrence ExistingEulerianSubsetRecurrence
open ExistingEulerianGraphScale ExistingEulerianAbelConvergence
open ExistingEulerianDiagonalPairing ExistingRoundSphereEndpoints
open ExistingMonogenicReproduction ExistingSmoothMultiplierDegree
open ExistingSecondEulerianJet
open ExistingCauchyColumn ExistingResolventJets ExistingTransportedKernel
open FiniteCoefficient

/-- Both degree and shifted degree are additive on their genuine
common rapid domain. -/
def shiftHom (m : ℕ) (c : ℝ) : Rapid m →+ Rapid m where
  toFun := fun f => ⟨shiftedDegree c f.1 ((rapid_mem f).2 1),
    rapidHardy_shiftedDegree c f.1 (rapid_mem f)⟩
  map_zero' := by
    apply Subtype.ext
    change shiftedDegree c (0 : CliffordSphereL2 m) ((diagonalDomain _ _).zero_mem) = 0
    apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
    intro j
    simp only [starProjection_shiftedDegree,map_zero,smul_zero]
  map_add' := by
    intro f g
    apply Subtype.ext
    have hfg := ((rapid_mem f).add (rapid_mem g)).2 1
    change shiftedDegree c (f.1 + g.1) hfg =
      shiftedDegree c f.1 ((rapid_mem f).2 1) + shiftedDegree c g.1 ((rapid_mem g).2 1)
    exact shiftedDegree_add c f.1 g.1 ((rapid_mem f).2 1) ((rapid_mem g).2 1) hfg

/-- Abel regularization `r^degree` on the rapid Hardy space, as an additive map. -/
def abelHom (m : ℕ) (r : ℝ) : Rapid m →+ Rapid m where
  toFun := rapidAbel m r
  map_zero' := by
    apply Subtype.ext
    exact (sphereAbelL2 m r).map_zero
  map_add' := by
    intro f g
    apply Subtype.ext
    exact (sphereAbelL2 m r).map_add f.1 g.1

theorem abelHom_shiftHom_comm (m : ℕ) (r c : ℝ) (f : Rapid m) :
    abelHom m r (shiftHom m c f) = shiftHom m c (abelHom m r f) := by
  let hf := (rapid_mem f).2 1
  let hg := sphereAbelL2_mem_diagonalDomain (degreeWeight m 1) r hf
  apply Subtype.ext
  change sphereAbelL2 m r (shiftedDegree c f.1 hf) =
    shiftedDegree c (sphereAbelL2 m r f.1) hg
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro j
  simp only [starProjection_sphereAbelL2, starProjection_shiftedDegree, smul_smul]
  rw [mul_comm (ExistingAbelRegularity.abelCoeff r j) (shiftCoeff m c j)]

theorem shiftHom_ball_zero (n : ℕ) :
    shiftHom (n+1) 0 (ballRapid n) = 0 := by
  have h : (ballRapid n).1 ∈ sphericalDiracPiece (n+1) (.inl 0) :=
    sphereRestrictL2_ofClifford_mem _
  apply Subtype.ext
  change shiftedDegree 0 (ballRapid n).1 ((rapid_mem (ballRapid n)).2 1) = 0
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro j
  rw [starProjection_shiftedDegree,map_zero]
  by_cases hj : j = Sum.inl 0
  · subst j
    simp [shiftCoeff_inl]
  · rw [starProjection_eq_zero_of_mem sphericalDiracPiece_isHilbertSum.OrthogonalFamily
      (Ne.symm hj) h,smul_zero]

/-- The four ordered choices of weighted interior edges. Each pair
records powers of N and N+n; keeping the patterns in a list retains
multiplicities in subsequent sums and integration. -/
def weightedEdgePatterns : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1,1,1,0,0,1), (1,1,0,0,0,2), (0,1,1,1,0,1), (0,1,0,1,0,2)]

/-- The sum of `F` over the four weighted interior-edge patterns, with multiplicities. -/
def sumWeightedEdgePatterns {A : Type*} [AddMonoid A]
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → A) : A :=
  (weightedEdgePatterns.map (fun p =>
    F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)).sum

theorem sumWeightedEdgePatterns_eq {A : Type*} [AddMonoid A]
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → A) :
    sumWeightedEdgePatterns F =
      F 1 1 1 0 0 1 + F 1 1 0 0 0 2 + F 0 1 1 1 0 1 + F 0 1 0 1 0 2 := by
  simp [sumWeightedEdgePatterns, weightedEdgePatterns, add_assoc]

/-- Repeated genuine additive maps, with the identity at exponent zero. -/
def repeatHom {X : Type*} [AddCommGroup X] (D : X →+ X) : ℕ → X → X
  | 0, f => f
  | a+1, f => D (repeatHom D a f)

/-- The two exponents record powers of N and of N+n on one
actual regularized interior edge. -/
def weightedRapidEdge (n : ℕ) (r : ℝ) (a b : ℕ) (f : Rapid (n+1)) : Rapid (n+1) :=
  repeatHom (shiftHom (n+1) (n : ℝ)) b
    (repeatHom (shiftHom (n+1) 0) a (abelHom (n+1) r f))

theorem starProjection_repeatHom_shift_inl (m : ℕ) (c : ℝ) (a d : ℕ) (f : Rapid m) :
    (sphericalDiracPiece m (.inl d)).starProjection (repeatHom (shiftHom m c) a f).1 =
      ((d : ℝ)+c)^a • (sphericalDiracPiece m (.inl d)).starProjection f.1 := by
  induction a with
  | zero => simp [repeatHom]
  | succ a ih =>
      change (sphericalDiracPiece m (.inl d)).starProjection
        (shiftedDegree c (repeatHom (shiftHom m c) a f).1
           ((rapid_mem (repeatHom (shiftHom m c) a f)).2 1)) = _
      rw [starProjection_shiftedDegree,shiftCoeff_inl,ih,smul_smul,pow_succ']
 
/-- Exact coefficients for the genuine weighted Abel edge. For
0<r<1 these are d^a (d+n)^b r^d, with no derivative approximation. -/
theorem starProjection_weightedRapidEdge_inl (n : ℕ) (r : ℝ) (a b d : ℕ)
    (f : Rapid (n+1)) :
    (sphericalDiracPiece (n+1) (.inl d)).starProjection (weightedRapidEdge n r a b f).1 =
      (((d : ℝ)+(n : ℝ))^b * (d : ℝ)^a * ExistingAbelRegularity.abelCoeff r (.inl d)) •
        (sphericalDiracPiece (n+1) (.inl d)).starProjection f.1 := by
  unfold weightedRapidEdge
  rw [starProjection_repeatHom_shift_inl,starProjection_repeatHom_shift_inl]
  change ((d : ℝ)+(n : ℝ))^b • ((d : ℝ)+0)^a •
    (sphericalDiracPiece (n+1) (.inl d)).starProjection
      (sphereAbelL2 (n+1) r f.1) = _
  rw [starProjection_sphereAbelL2]
  simp only [add_zero,smul_smul,mul_assoc]

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianAbelEdges

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingAbelRegularity ExistingEulerianTransportCorrection
open ExistingEulerianDegreeRecurrence ExistingEulerianSubsetRecurrence
open ExistingEulerianGraphScale ExistingEulerianAbelConvergence
open ExistingEulerianAbelEdges ExistingAbelOperatorKernel ExistingAbelKernel
open ExistingMonogenicReproduction ExistingSmoothMultiplierDegree ExistingSecondEulerianJet
open ExistingCauchyColumn FiniteCoefficient


/-- The projected multiplier of the `i`-th cap on the rapid Hardy space, as an additive map. -/
def capHom (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    Rapid (n+1) →+ Rapid (n+1) where
  toFun := rapidCap n hm Pprof i
  map_zero' := by
    apply Subtype.ext
    change projectedCapMultiplier n hm Pprof i 0 = 0
    simp [projectedCapMultiplier]
  map_add' := by
    intro f g
    apply Subtype.ext
    change projectedCapMultiplier n hm Pprof i (f.1+g.1) =
      projectedCapMultiplier n hm Pprof i f.1 + projectedCapMultiplier n hm Pprof i g.1
    simp only [projectedCapMultiplier,map_add]

/-- The round Cauchy evaluation with coefficient `e_T` on the rapid Hardy space, as an additive
map. -/
def evaluationHom (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) : Rapid (n+1) →+ ℝ :=
  (cauchyEvaluation n hm Pprof T 0).toLinearMap.toAddMonoidHom.comp
    (rapidSpace (n+1)).subtype.toAddMonoidHom

theorem rapidEulerianL_eq_shiftHom (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (f : Rapid (n+1)) :
    rapidEulerianL n hm Pprof i f =
      shiftHom (n+1) 0 (capHom n hm Pprof i f) +
        capHom n hm Pprof i (shiftHom (n+1) (n : ℝ) f) := by
  apply Subtype.ext
  change eulerianL n hm Pprof i f.1 (rapid_mem f) =
    shiftedDegree 0 (projectedCapMultiplier n hm Pprof i f.1)
       ((rapid_mem (rapidCap n hm Pprof i f)).2 1) +
      projectedCapMultiplier n hm Pprof i (shiftedDegree (n : ℝ) f.1 ((rapid_mem f).2 1))
  rw [shiftedDegree_eq_add (n : ℝ) f.1 ((rapid_mem f).2 1)]
  unfold eulerianL
  simp only [projectedCapMultiplier,map_add,map_smul]
  abel

theorem roundEvaluationColumn_eq_constTrace (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) :
    radialRightCauchyColumn n hm Pprof T 0 =
      sphereRestrictL2 (n+1) (CliffordPolynomial.ofClifford
        (ballKernelConstant n * euclideanCliffordMonomial (n+1) T)) := by
  let a := euclideanCliffordMonomial (n+1) T
  let P := CliffordPolynomial.ofClifford (ballKernelConstant n * a)
  rw [radialRightCauchyColumn_zero_eq_fixedOperator]
  change (mulRightE2 a).compLpL 2 (sphereMeasure (n+1)) (radialCauchyColumn n hm Pprof 0) =
    sphereRestrictL2 (n+1) P
  apply Lp.ext
  filter_upwards [(mulRightE2 a).coeFn_compLpL (radialCauchyColumn n hm Pprof 0),
    radialCauchyColumn_zero_ae_eq_constant n hm Pprof,sphereRestrictL2_ae_eq P] with θ h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  have hP : sphereRestrict (n+1) P θ = ballKernelConstant n * a := by
    simp [P,sphereRestrict_apply,CliffordPolynomial.ofClifford,cliffordPolynomialRealize_tmul]
  rw [hP]
  rw [← cliffordEuclideanCoord_apply]
  rw [← map_smul,mulRightE2_apply] ; rfl

/-- Evaluation at the round center annihilates the actual unbounded
degree. Orthogonality to all positive degrees is exact. -/
theorem evaluationHom_degree_zero (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) (f : Rapid (n+1)) :
    evaluationHom n hm Pprof T (shiftHom (n+1) 0 f) = 0 := by
  let b := radialRightCauchyColumn n hm Pprof T 0
  let K := sphericalDiracPiece (n+1) (.inl 0)
  let z := shiftedDegree 0 f.1 ((rapid_mem f).2 1)
  have hb : b ∈ K := by
    dsimp only [b,K]
    rw [roundEvaluationColumn_eq_constTrace]
    exact sphereRestrictL2_ofClifford_mem _
  have hz : K.starProjection z = 0 := by
    change (sphericalDiracPiece (n+1) (.inl 0)).starProjection
      (shiftedDegree 0 f.1 ((rapid_mem f).2 1)) = 0
    rw [starProjection_shiftedDegree,shiftCoeff_inl]
    simp
  change inner ℝ b z = 0
  calc
    _ = inner ℝ (K.starProjection b) z := by rw [K.starProjection_eq_self_iff.mpr hb]
    _ = inner ℝ b (K.starProjection z) := K.inner_starProjection_left_eq_right _ _
    _ = 0 := by rw [hz,inner_zero_right]

theorem rapidEulerianL_ball_eq_shifted_cap (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    rapidEulerianL n hm Pprof i (ballRapid n) =
      shiftHom (n+1) (n : ℝ) (capHom n hm Pprof i (ballRapid n)) := by
  let f := ballRapid n
  let p := projectedCapMultiplier n hm Pprof i f.1
  let hf := (rapid_mem f).2 1
  let hp := (rapidHardy_projectedCapMultiplier n hm Pprof i f.1 (rapid_mem f)).2 1
  have hzero : shiftedDegree 0 f.1 hf = 0 :=
    congrArg (fun g : Rapid (n+1) => g.1) (shiftHom_ball_zero n)
  apply Subtype.ext
  change shiftedDegree 0 p hp +
    projectedCapMultiplier n hm Pprof i (shiftedDegree 0 f.1 hf) +
    (n : ℝ) • p = shiftedDegree (n : ℝ) p hp
  calc
    _ = shiftedDegree 0 p hp + (n : ℝ) • p := by
      rw [hzero]
      simp [projectedCapMultiplier]
    _ = shiftedDegree (n : ℝ) p hp :=
      (shiftedDegree_eq_add (n : ℝ) p hp).symm

theorem evaluationHom_eulerianL_eq_cap_shift (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) (i : Fin 4) (f : Rapid (n+1)) :
    evaluationHom n hm Pprof T (rapidEulerianL n hm Pprof i f) =
      evaluationHom n hm Pprof T (capHom n hm Pprof i (shiftHom (n+1) (n : ℝ) f)) := by
  rw [rapidEulerianL_eq_shiftHom,map_add,evaluationHom_degree_zero,zero_add]

/-- The evaluation of one weighted edge chain in the order `o`: cap multipliers alternating with
the weighted Abel edges `S^b N^a A_r`, `S = N + n`, applied to the constant column. -/
def weightedEdgePairing (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (T : Finset (Fin (n+1)))
    (o : Order4) (r : Radii) (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) : ℝ :=
  evaluationHom n hm Pprof T
    (capHom n hm Pprof o.1
      (weightedRapidEdge n r.1 a₁ b₁
        (capHom n hm Pprof o.2.1
          (weightedRapidEdge n r.2.1 a₂ b₂
            (capHom n hm Pprof o.2.2.1
              (weightedRapidEdge n r.2.2 a₃ b₃
                (capHom n hm Pprof o.2.2.2 (ballRapid n))))))))

/-- The exact four-term expansion after eliminating both endpoint
degree actions and moving the remaining degree factors onto the
three interior Abel edges. These four terms are the distributive
expansion of the four manuscript Euler shifts. -/
theorem regularizedEulerianPairing_eq_weightedEdges
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (T : Finset (Fin (n+1)))
    (o : Order4) (r : Radii) :
    regularizedEulerianPairing n hm Pprof T o r =
      weightedEdgePairing n hm Pprof T o r 1 1 1 0 0 1 +
      weightedEdgePairing n hm Pprof T o r 1 1 0 0 0 2 +
      weightedEdgePairing n hm Pprof T o r 0 1 1 1 0 1 +
      weightedEdgePairing n hm Pprof T o r 0 1 0 1 0 2 := by
  change evaluationHom n hm Pprof T (rapidEulerianL n hm Pprof o.1
    (abelHom (n+1) r.1 (rapidEulerianL n hm Pprof o.2.1
      (abelHom (n+1) r.2.1 (rapidEulerianL n hm Pprof o.2.2.1
        (abelHom (n+1) r.2.2 (rapidEulerianL n hm Pprof o.2.2.2 (ballRapid n)))))))) = _
  rw [rapidEulerianL_ball_eq_shifted_cap,evaluationHom_eulerianL_eq_cap_shift]
  simp only [rapidEulerianL_eq_shiftHom,map_add,abelHom_shiftHom_comm,
    weightedEdgePairing,weightedRapidEdge,repeatHom] ; abel

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianAbelEdges

open ExistingAbelRegularity ExistingEulerianTransportCorrection
open ExistingEulerianDegreeRecurrence ExistingEulerianSubsetRecurrence
open ExistingEulerianGraphScale ExistingEulerianAbelConvergence
open ExistingEulerianDiagonalPairing ExistingRoundSphereEndpoints
open ExistingMonogenicReproduction ExistingSmoothMultiplierDegree
open ExistingSecondEulerianJet
open ExistingCauchyColumn ExistingResolventJets ExistingTransportedKernel
open FiniteCoefficient

/-- The projected multiplier of the `i`-th plateau cap at width index `k` on the rapid Hardy space,
as an additive map. -/
def capHom (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    Rapid (n+1) →+ Rapid (n+1) where
  toFun := rapidCap n hm k i
  map_zero' := by
    apply Subtype.ext
    change projectedCapMultiplier n hm k i 0 = 0
    simp [projectedCapMultiplier]
  map_add' := by
    intro f g
    apply Subtype.ext
    change projectedCapMultiplier n hm k i (f.1+g.1) =
      projectedCapMultiplier n hm k i f.1 + projectedCapMultiplier n hm k i g.1
    simp only [projectedCapMultiplier,map_add]

/-- The round Cauchy evaluation with coefficient `e_T` for the plateau profiles on the rapid Hardy
space, as an additive map. -/
def evaluationHom (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) : Rapid (n+1) →+ ℝ :=
  (cauchyEvaluation n hm k T 0).toLinearMap.toAddMonoidHom.comp
    (rapidSpace (n+1)).subtype.toAddMonoidHom

theorem rapidEulerianL_eq_shiftHom (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (f : Rapid (n+1)) :
    rapidEulerianL n hm k i f =
      shiftHom (n+1) 0 (capHom n hm k i f) +
        capHom n hm k i (shiftHom (n+1) (n : ℝ) f) :=
  ExistingGeneralRadial.rapidEulerianL_eq_shiftHom n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i f

/-- The actual right-Cauchy column at the ball is exactly a
degree-zero constant Clifford polynomial trace. -/
theorem roundEvaluationColumn_eq_constTrace (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) :
    radialRightCauchyColumn n hm k T 0 =
      sphereRestrictL2 (n+1) (CliffordPolynomial.ofClifford
        (ballKernelConstant n * euclideanCliffordMonomial (n+1) T)) :=
  ExistingGeneralRadial.roundEvaluationColumn_eq_constTrace n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) T

/-- Evaluation at the round center annihilates the actual unbounded
degree. Orthogonality to all positive degrees is exact. -/
theorem evaluationHom_degree_zero (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (f : Rapid (n+1)) :
    evaluationHom n hm k T (shiftHom (n+1) 0 f) = 0 :=
  ExistingGeneralRadial.evaluationHom_degree_zero n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) T f

theorem rapidEulerianL_ball_eq_shifted_cap (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    rapidEulerianL n hm k i (ballRapid n) =
      shiftHom (n+1) (n : ℝ) (capHom n hm k i (ballRapid n)) :=
  ExistingGeneralRadial.rapidEulerianL_ball_eq_shifted_cap n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i

theorem evaluationHom_eulerianL_eq_cap_shift (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (i : Fin 4) (f : Rapid (n+1)) :
    evaluationHom n hm k T (rapidEulerianL n hm k i f) =
      evaluationHom n hm k T (capHom n hm k i (shiftHom (n+1) (n : ℝ) f)) :=
  ExistingGeneralRadial.evaluationHom_eulerianL_eq_cap_shift n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) T i f

/-- A literal three-edge term using the six indicated exponents. -/
def weightedEdgePairing (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1)))
    (o : Order4) (r : Radii) (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) : ℝ :=
  evaluationHom n hm k T
    (capHom n hm k o.1
      (weightedRapidEdge n r.1 a₁ b₁
        (capHom n hm k o.2.1
          (weightedRapidEdge n r.2.1 a₂ b₂
            (capHom n hm k o.2.2.1
              (weightedRapidEdge n r.2.2 a₃ b₃
                (capHom n hm k o.2.2.2 (ballRapid n))))))))

/-- The exact four-term expansion after eliminating both endpoint
degree actions and moving the remaining degree factors onto the
three interior Abel edges. These four terms are the distributive
expansion of the four manuscript Euler shifts. -/
theorem regularizedEulerianPairing_eq_weightedEdges
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1)))
    (o : Order4) (r : Radii) :
    regularizedEulerianPairing n hm k T o r =
      weightedEdgePairing n hm k T o r 1 1 1 0 0 1 +
      weightedEdgePairing n hm k T o r 1 1 0 0 0 2 +
      weightedEdgePairing n hm k T o r 0 1 1 1 0 1 +
      weightedEdgePairing n hm k T o r 0 1 0 1 0 2 :=
  ExistingGeneralRadial.regularizedEulerianPairing_eq_weightedEdges n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) T o r

/-- Scalar check of the exact spectral coefficient bookkeeping.
All three degrees are independent, and all four Euler factors
are recovered with their full area shift n. -/
theorem four_weighted_edge_factors (n x y z : ℝ) :
    (x*(x+n))*y*(z+n) +
      (x*(x+n))*(z+n)^2 +
      (x+n)*(y*(y+n))*(z+n) +
      (x+n)*(y+n)*(z+n)^2 =
      (x+n)*(x+y+n)*(y+z+n)*(z+n) := by ring

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianAbelEdges

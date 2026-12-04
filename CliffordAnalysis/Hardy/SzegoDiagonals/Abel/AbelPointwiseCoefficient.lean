/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Abel.FourEulerProduct
public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelSeparatedLimit

@[expose] public section

/-!
# Pointwise identification of the ambient boundary chain

On a separated four-point path the actual weighted ambient kernels
are the radial words of the three literal Abel edges. The unweighted
endpoint pairing is precisely the grade-four coordinate of abelChain:
the two degree-zero columns give sigma^(-2), while the three kernels
retain their own sphere-area normalizations. The four-factor product
rule identifies the weighted sum with the actual scalar fourOperator.

No singular boundary operator or derivative under a singular integral
is used.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingAbelPointwiseCoefficient

open ExistingFourEulerProduct ExistingWeightedAbelKernel
open ExistingAbelSeparatedLimit ExistingAbelCapFubini
open ExistingEulerianAbelConvergence ExistingEulerianAbelEdges
open ExistingChainCoefficient ExistingClifford ExistingCenters
open ExistingMonogenicReproduction ExistingAbelKernel
open EndpointDifferentiation FiniteCoefficient CapCoefficient

/-- The positive radii `(0, ∞)`. -/
abbrev positiveRadii := Set.Ioi (0 : ℝ)

/-- Literal path in its physical edge order, prior to relabeling
by the original cap labels. -/
def quadConfiguration {m : ℕ} (q : Quad m) : Configuration m :=
  configuration ![q.1,q.2.1,q.2.2.1,q.2.2.2]

/-- The ambient Abel kernel of the edge from `x` to `y` at radius `r`, normalized by the sphere
area. -/
def edgeFamily (m : ℕ) (x y : X m) (r : ℝ) : B m :=
  ambientAbelCLM m ((sphereMeasure m).real Set.univ)
    (r,spherePairData m (x,y))

theorem smooth_edgeFamily (m : ℕ) (x y : X m) (hxy : x ≠ y) :
    ContDiffOn ℝ ∞ (edgeFamily m x y) positiveRadii := by
  apply (smooth_ambientAbelCLM m _).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn
  intro r hr
  exact separated_mem_abelRegion m hr x y hxy

/-- Ambient weighted edges coincide with true radial words of
one-variable edge families all the way through r=1. -/
theorem ambientWeightedEdge_eq_radialWord (m : ℕ) (w : List ℝ)
    (x y : X m) (hxy : x ≠ y) {r : ℝ} (hr : 0 < r) :
    ambientWeightedEdge m w r x y = radialWord w (edgeFamily m x y) r :=
  (ambientRadialWord_slice (abelRegion_isOpen m) (smooth_ambientAbelCLM m _)
    (spherePairData m (x,y)) w (separated_mem_abelRegion m hr x y hxy)).symm

/-- The literal unweighted edge is left multiplication by the
Clifford Abel kernel in its actual Euclidean coordinates. -/
theorem edgeFamily_eq_literal (m : ℕ) (x y : X m) (r : ℝ) :
    edgeFamily m x y r =
      cliffordMulE2 m (cliffordEuclideanCoord m
        (abelKernel ((sphereMeasure m).real Set.univ)
          (euclideanSpaceEquiv m x) (euclideanSpaceEquiv m y) r)) := by
  unfold edgeFamily ambientAbelCLM
  rw [ambientAbelCoord_eq_literal]

/-- The selected coordinate is the real inner product with the
corresponding actual monomial. This uses the released coordinate
formula, not a sign assumption on Clifford conjugation. -/
theorem inner_coord_monomial (m : ℕ) (T : Finset (Fin m))
    (a : EuclideanCliffordAlgebra m) :
    inner ℝ (cliffordEuclideanCoord m (euclideanCliffordMonomial m T))
      (cliffordEuclideanCoord m a) = euclideanCliffordCoordinateEquiv m a T := by
  rw [inner_cliffordEuclideanCoord,
    euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord]

/-- Both actual endpoints carry the reciprocal area of the sphere.
The three kernels carry their own normalization. The output is
precisely the grade-four coefficient of the repository's abelChain,
with its (sigma^2)^(-1) prefactor and noncommuting product order. -/
theorem triplePair_edges_eq_gradeFour (n : ℕ) (hm : 4 ≤ n+1)
    (q : Quad (n+1)) (x y z : ℝ) :
    triplePair (evaluationConstant n (firstFourBlade (n+1) hm))
      (cliffordEuclideanCoord (n+1) (ballKernelConstant n))
      (edgeFamily (n+1) q.1 q.2.1 x)
      (edgeFamily (n+1) q.2.1 q.2.2.1 y)
      (edgeFamily (n+1) q.2.2.1 q.2.2.2 z) =
      gradeFourCoefficient (n+1) hm
        (abelChain ((sphereMeasure (n+1)).real Set.univ) (quadConfiguration q) x y z) := by
  let m := n+1
  let σ := (sphereMeasure m).real Set.univ
  let T := firstFourBlade m hm
  let K₁ := abelKernel σ (euclideanSpaceEquiv m q.1) (euclideanSpaceEquiv m q.2.1) x
  let K₂ := abelKernel σ (euclideanSpaceEquiv m q.2.1) (euclideanSpaceEquiv m q.2.2.1) y
  let K₃ := abelKernel σ (euclideanSpaceEquiv m q.2.2.1) (euclideanSpaceEquiv m q.2.2.2) z
  simp only [triplePair,edgeFamily_eq_literal,cliffordMulE2_apply]
  change inner ℝ (evaluationConstant n T)
      (cliffordEuclideanCoord m (K₁*(K₂*(K₃*ballKernelConstant n)))) =
    gradeFourCoefficient m hm ((σ^2)⁻¹ • (K₁*K₂*K₃))
  have hb : evaluationConstant n T =
      σ⁻¹ • cliffordEuclideanCoord m (euclideanCliffordMonomial m T) := by
    change cliffordEuclideanCoord m ((σ⁻¹ • (1 : EuclideanCliffordAlgebra m)) *
      euclideanCliffordMonomial m T) = _
    rw [smul_mul_assoc,one_mul,map_smul]
  have hv : K₁*(K₂*(K₃*ballKernelConstant n)) =
      σ⁻¹ • (K₁*K₂*K₃) := by
    change K₁*(K₂*(K₃*(σ⁻¹ • (1 : EuclideanCliffordAlgebra m)))) = _
    simp only [mul_smul_comm,mul_one,mul_assoc]
  rw [hb,hv,map_smul,real_inner_smul_left,real_inner_smul_right,inner_coord_monomial,
    map_smul,gradeFourCoefficient_apply]
  simp only [smul_eq_mul,pow_two,mul_inv_rev,T]
  ring

/-- Pointwise comparison at every separated path and every positive
radius triple, including (1,1,1). The four exponent sextuples are
the exact four distributed Euler terms. -/
theorem ambientRegularizedQuadScalar_eq_fourOperator
    (n : ℕ) (hm : 4 ≤ n+1) (q : Quad (n+1))
    (h₁ : q.1 ≠ q.2.1) (h₂ : q.2.1 ≠ q.2.2.1) (h₃ : q.2.2.1 ≠ q.2.2.2)
    (r : Radii) (hr₁ : 0 < r.1) (hr₂ : 0 < r.2.1) (hr₃ : 0 < r.2.2) :
    ambientRegularizedQuadScalar n (firstFourBlade (n+1) hm) r q =
      fourOperator (((n+1 : ℕ) : ℝ) - 1)
        (fun x y z => gradeFourCoefficient (n+1) hm
          (abelChain ((sphereMeasure (n+1)).real Set.univ) (quadConfiguration q) x y z))
        r.1 r.2.1 r.2.2 := by
  let m := n+1
  let T := firstFourBlade m hm
  let b := evaluationConstant n T
  let v := cliffordEuclideanCoord m (ballKernelConstant n)
  let f := edgeFamily m q.1 q.2.1
  let g := edgeFamily m q.2.1 q.2.2.1
  let h := edgeFamily m q.2.2.1 q.2.2.2
  have hf := smooth_edgeFamily m q.1 q.2.1 h₁
  have hg := smooth_edgeFamily m q.2.1 q.2.2.1 h₂
  have hh := smooth_edgeFamily m q.2.2.1 q.2.2.2 h₃
  have he : (fun x y z => gradeFourCoefficient m hm
      (abelChain ((sphereMeasure m).real Set.univ) (quadConfiguration q) x y z)) =
      fun x y z => triplePair b v (f x) (g y) (h z) := by
    funext x y z
    exact (triplePair_edges_eq_gradeFour n hm q x y z).symm
  have hcast : (((n+1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  rw [he,hcast,fourOperator_triplePair isOpen_Ioi b v (n : ℝ) hf hg hh hr₁ hr₂ hr₃]
  simp only [ambientRegularizedQuadScalar,ambientWeightedQuadScalar,
    ambientWeightedEdge_eq_radialWord _ _ _ _ h₁ hr₁,
    ambientWeightedEdge_eq_radialWord _ _ _ _ h₂ hr₂,
    ambientWeightedEdge_eq_radialWord _ _ _ _ h₃ hr₃,
    edgeWord,List.replicate_zero,List.replicate_succ,List.nil_append,List.cons_append,
    List.append_nil,radialWord,b,v,triplePair]
  rfl

theorem ambientBoundaryQuadScalar_eq_fourOperator
    (n : ℕ) (hm : 4 ≤ n+1) (q : Quad (n+1))
    (h₁ : q.1 ≠ q.2.1) (h₂ : q.2.1 ≠ q.2.2.1) (h₃ : q.2.2.1 ≠ q.2.2.2) :
    ambientRegularizedQuadScalar n (firstFourBlade (n+1) hm) (1,1,1) q =
      fourOperator (((n+1 : ℕ) : ℝ) - 1)
        (fun x y z => gradeFourCoefficient (n+1) hm
          (abelChain ((sphereMeasure (n+1)).real Set.univ) (quadConfiguration q) x y z)) 1 1 1 :=
  ambientRegularizedQuadScalar_eq_fourOperator n hm q h₁ h₂ h₃ (1,1,1)
    one_pos one_pos one_pos

end CliffordAnalysis.SzegoDiagonals.ExistingAbelPointwiseCoefficient

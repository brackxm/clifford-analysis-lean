/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.EulerianGraphScale
public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.EulerianDiagonalPairing

@[expose] public section

/-!
# Strong convergence of the genuine Eulerian Abel chains

The compatibility chain uses levels 0,4,12,28,60. The sharper chain
uses levels 0,3,6,9,12, and the joint limit is proved there.
Both realize the same rapid operators at independently varying radii.
The graph realization agrees with the previous rapid Hardy operators,
and evaluation by the actual round Cauchy column is continuous in L².

This proves the source-level limit of the regularized operator pairing
sum to the original mixed coefficient. It does NOT yet identify the
regularized pairings with the differentiated explicit cap kernels.

-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianAbelConvergence

open ExistingQuantitativeHardyMultiplier ExistingAbelRegularity
open ExistingEulerianGraphScale ExistingEulerianSubsetRecurrence
open ExistingEulerianDiagonalPairing ExistingLocalizedFamilies
open FiniteCoefficient OrderedVariation

/-- Triples of Abel radii `(r₁, r₂, r₃)`, one per interior edge. -/
abbrev Radii := ℝ × ℝ × ℝ

/-- Keep the finite levels reducible: rewriting the dependent graph
vectors requires `chainLevel (j+1)` to match `eulerianInputLevel (chainLevel j)`
at the tactic's implicit transparency level. -/
abbrev chainLevel (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ s => eulerianInputLevel s) j

theorem chainLevels :
    [chainLevel 0,chainLevel 1,chainLevel 2,chainLevel 3,chainLevel 4] =
      [0,4,12,28,60] := by decide

/-- Strong Abel approximation along any radius coordinate that
tends to one. The uniform norm bound remains exactly one. -/
theorem hardyAbel_strongApproximation_along {α : Type*} {l : Filter α}
    (m s : ℕ) (r : α → ℝ) (hr : Tendsto r l (𝓝 1)) :
    AbelChain.StrongApproximation (fun a => hardyDegreeAbel m s (r a)) l :=
  ⟨⟨1,Eventually.of_forall fun a => norm_hardyGraphAbel_le m (degreeWeight m s) (r a)⟩,
    fun f => (tendsto_hardyGraphAbel m (degreeWeight m s) f).comp hr⟩

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianAbelConvergence

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingQuantitativeHardyMultiplier ExistingAbelRegularity
open ExistingDegreeScale ExistingEulerianGraphScale ExistingEulerianSubsetRecurrence
open ExistingEulerianTransportCorrection ExistingEulerianDegreeRecurrence
open ExistingSmoothMultiplierDegree ExistingEulerianAbelConvergence
open ExistingSmoothMultiplierCasimir
open RadialGramDensity ReproducingDifferentiation FiniteCoefficient OrderedVariation


/-- The regularized Eulerian chain in the order `o`: the four Eulerian operators interleaved with
Abel regularizations `r^degree` at the radii `r`, applied to the constant column. -/
def regularizedRapidChain (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (o : Order4) (r : Radii) : Rapid (n+1) :=
  rapidEulerianL n hm Pprof o.1
    (rapidAbel (n+1) r.1
      (rapidEulerianL n hm Pprof o.2.1
        (rapidAbel (n+1) r.2.1
          (rapidEulerianL n hm Pprof o.2.2.1
            (rapidAbel (n+1) r.2.2
              (rapidEulerianL n hm Pprof o.2.2.2 (ballRapid n)))))))

/-- The very same regularized chain, realized at five finite
graph levels so strong convergence can be applied. -/
def regularizedGraphChain (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (o : Order4) (r : Radii) : G (n+1) (chainLevel 0) :=
  eulerianGraph n hm Pprof o.1 (chainLevel 0)
    (hardyDegreeAbel (n+1) (chainLevel 1) r.1
      (eulerianGraph n hm Pprof o.2.1 (chainLevel 1)
        (hardyDegreeAbel (n+1) (chainLevel 2) r.2.1
          (eulerianGraph n hm Pprof o.2.2.1 (chainLevel 2)
            (hardyDegreeAbel (n+1) (chainLevel 3) r.2.2
              (eulerianGraph n hm Pprof o.2.2.2 (chainLevel 3)
                (rapidGraph (chainLevel 4) (ballRapid n))))))))

theorem regularizedGraphChain_eq_rapidGraph (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (o : Order4) (r : Radii) :
    regularizedGraphChain n hm Pprof o r = rapidGraph 0 (regularizedRapidChain n hm Pprof o r) := by
  let f4 := ballRapid n
  let f3 := rapidEulerianL n hm Pprof o.2.2.2 f4
  let a3 := rapidAbel (n+1) r.2.2 f3
  let f2 := rapidEulerianL n hm Pprof o.2.2.1 a3
  let a2 := rapidAbel (n+1) r.2.1 f2
  let f1 := rapidEulerianL n hm Pprof o.2.1 a2
  let a1 := rapidAbel (n+1) r.1 f1
  let f0 := rapidEulerianL n hm Pprof o.1 a1
  have h3 : eulerianGraph n hm Pprof o.2.2.2 (chainLevel 3)
      (rapidGraph (chainLevel 4) f4) = rapidGraph (chainLevel 3) f3 :=
    eulerianGraph_rapidGraph n hm Pprof o.2.2.2 (chainLevel 3) f4
  have ha3 := (congrArg (fun g : G (n+1) (chainLevel 3) =>
    hardyDegreeAbel (n+1) (chainLevel 3) r.2.2 g) h3).trans
      (hardyDegreeAbel_rapidGraph (chainLevel 3) r.2.2 f3)
  have h2 := (congrArg (fun g : G (n+1) (chainLevel 3) =>
    eulerianGraph n hm Pprof o.2.2.1 (chainLevel 2) g) ha3).trans
      (eulerianGraph_rapidGraph n hm Pprof o.2.2.1 (chainLevel 2) a3)
  have ha2 := (congrArg (fun g : G (n+1) (chainLevel 2) =>
    hardyDegreeAbel (n+1) (chainLevel 2) r.2.1 g) h2).trans
      (hardyDegreeAbel_rapidGraph (chainLevel 2) r.2.1 f2)
  have h1 := (congrArg (fun g : G (n+1) (chainLevel 2) =>
    eulerianGraph n hm Pprof o.2.1 (chainLevel 1) g) ha2).trans
      (eulerianGraph_rapidGraph n hm Pprof o.2.1 (chainLevel 1) a2)
  have ha1 := (congrArg (fun g : G (n+1) (chainLevel 1) =>
    hardyDegreeAbel (n+1) (chainLevel 1) r.1 g) h1).trans
      (hardyDegreeAbel_rapidGraph (chainLevel 1) r.1 f1)
  have h0 := (congrArg (fun g : G (n+1) (chainLevel 1) =>
    eulerianGraph n hm Pprof o.1 (chainLevel 0) g) ha1).trans
      (eulerianGraph_rapidGraph n hm Pprof o.1 (chainLevel 0) a1)
  exact h0

/-- The same regularized rapid chain at the lower levels 0,2,4,6,8. -/
def regularizedGraphChainTwoLoss (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n + 1)) (o : Order4) (r : Radii) : G (n+1) 0 :=
  eulerianGraphTwoLoss n hm Pprof o.1 0
    (hardyDegreeAbel (n+1) 2 r.1
      (eulerianGraphTwoLoss n hm Pprof o.2.1 2
        (hardyDegreeAbel (n+1) 4 r.2.1
          (eulerianGraphTwoLoss n hm Pprof o.2.2.1 4
            (hardyDegreeAbel (n+1) 6 r.2.2
              (eulerianGraphTwoLoss n hm Pprof o.2.2.2 6
                (rapidGraph 8 (ballRapid n))))))))

theorem regularizedGraphChainTwoLoss_eq_rapidGraph (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n + 1)) (o : Order4) (r : Radii) :
    regularizedGraphChainTwoLoss n hm Pprof o r =
      rapidGraph 0 (regularizedRapidChain n hm Pprof o r) := by
  simp only [regularizedGraphChainTwoLoss,regularizedRapidChain,
    eulerianGraphTwoLoss_rapidGraph,hardyDegreeAbel_rapidGraph]

/-- Full joint limit, not merely a diagonal-radius limit.
No relative rate of approach of the three radii is imposed. -/
theorem tendsto_regularizedGraphChainTwoLoss (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (o : Order4) :
    Tendsto (regularizedGraphChainTwoLoss n hm Pprof o) (𝓝 ((1,1,1) : Radii))
      (𝓝 (rapidGraph 0 (orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o))) := by
  let a : Radii := (1,1,1)
  have h₁ : Tendsto (fun r : Radii => r.1) (𝓝 a) (𝓝 1) :=
    continuous_fst.tendsto a
  have h₂ : Tendsto (fun r : Radii => r.2.1) (𝓝 a) (𝓝 1) :=
    (continuous_fst.comp continuous_snd).tendsto a
  have h₃ : Tendsto (fun r : Radii => r.2.2) (𝓝 a) (𝓝 1) :=
    (continuous_snd.comp continuous_snd).tendsto a
  have h := AbelChain.tendsto_fourfold_regularized_chain
    (eulerianGraphTwoLoss n hm Pprof o.1 0)
    (eulerianGraphTwoLoss n hm Pprof o.2.1 2)
    (eulerianGraphTwoLoss n hm Pprof o.2.2.1 4)
    (eulerianGraphTwoLoss n hm Pprof o.2.2.2 6)
    (fun r : Radii => hardyDegreeAbel (n+1) 2 r.1)
    (fun r : Radii => hardyDegreeAbel (n+1) 4 r.2.1)
    (fun r : Radii => hardyDegreeAbel (n+1) 6 r.2.2)
    (hardyAbel_strongApproximation_along (n+1) 2 _ h₁)
    (hardyAbel_strongApproximation_along (n+1) 4 _ h₂)
    (hardyAbel_strongApproximation_along (n+1) 6 _ h₃)
    (rapidGraph 8 (ballRapid n))
  change Tendsto (regularizedGraphChainTwoLoss n hm Pprof o) (𝓝 a)
    (𝓝 (eulerianGraphTwoLoss n hm Pprof o.1 0
      (eulerianGraphTwoLoss n hm Pprof o.2.1 2
        (eulerianGraphTwoLoss n hm Pprof o.2.2.1 4
          (eulerianGraphTwoLoss n hm Pprof o.2.2.2 6
            (rapidGraph 8 (ballRapid n))))))) at h
  simpa only [eulerianGraphTwoLoss_rapidGraph, orderedChain, a] using h

/-- The same regularized rapid chain at the lower levels 0,3,6,9,12. -/
def regularizedGraphChainLowLoss (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n + 1)) (o : Order4) (r : Radii) : G (n+1) 0 :=
  eulerianGraphLowLoss n hm Pprof o.1 0
    (hardyDegreeAbel (n+1) 3 r.1
      (eulerianGraphLowLoss n hm Pprof o.2.1 3
        (hardyDegreeAbel (n+1) 6 r.2.1
          (eulerianGraphLowLoss n hm Pprof o.2.2.1 6
            (hardyDegreeAbel (n+1) 9 r.2.2
              (eulerianGraphLowLoss n hm Pprof o.2.2.2 9
                (rapidGraph 12 (ballRapid n))))))))

theorem regularizedGraphChainLowLoss_eq_rapidGraph (n : ℕ) (hm : 4 ≤ n+1)
    (Pprof : RadialProfiles (n + 1)) (o : Order4) (r : Radii) :
    regularizedGraphChainLowLoss n hm Pprof o r =
      rapidGraph 0 (regularizedRapidChain n hm Pprof o r) := by
  simp only [regularizedGraphChainLowLoss,regularizedRapidChain,
    eulerianGraphLowLoss_rapidGraph,hardyDegreeAbel_rapidGraph]

/-- Full joint limit, not merely a diagonal-radius limit.
No relative rate of approach of the three radii is imposed. -/
theorem tendsto_regularizedGraphChainLowLoss (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (o : Order4) :
    Tendsto (regularizedGraphChainLowLoss n hm Pprof o) (𝓝 ((1,1,1) : Radii))
      (𝓝 (rapidGraph 0 (orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o))) := by
  have heq : regularizedGraphChainLowLoss n hm Pprof o =
      regularizedGraphChainTwoLoss n hm Pprof o := by
    funext r
    rw [regularizedGraphChainLowLoss_eq_rapidGraph, regularizedGraphChainTwoLoss_eq_rapidGraph]
  rw [heq]
  exact tendsto_regularizedGraphChainTwoLoss n hm Pprof o

/-- Full joint limit, not merely a diagonal-radius limit.
No relative rate of approach of the three radii is imposed. -/
theorem tendsto_regularizedGraphChain (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (o : Order4) :
    Tendsto (regularizedGraphChain n hm Pprof o) (𝓝 ((1,1,1) : Radii))
      (𝓝 (rapidGraph 0 (orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o))) := by
  have heq : regularizedGraphChain n hm Pprof o =
      regularizedGraphChainLowLoss n hm Pprof o := by
    funext r
    rw [regularizedGraphChain_eq_rapidGraph,regularizedGraphChainLowLoss_eq_rapidGraph]
  rw [heq]
  exact tendsto_regularizedGraphChainLowLoss n hm Pprof o

/-- Actual L² convergence follows from the first projection of
the graph norm; no extra smoothness of a moving kernel is used. -/
theorem tendsto_regularizedRapidChain_L2 (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (o : Order4) :
    Tendsto (fun r : Radii => (regularizedRapidChain n hm Pprof o r).1)
      (𝓝 ((1,1,1) : Radii))
      (𝓝 (orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o).1) := by
  let π : G (n+1) 0 → Sph (n+1) := fun f => f.1.1
  have hπ : Continuous π := continuous_subtype_val.fst
  have h := (hπ.tendsto (rapidGraph 0
    (orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o))).comp
      (tendsto_regularizedGraphChainTwoLoss n hm Pprof o)
  change Tendsto (fun r : Radii => π (regularizedGraphChainTwoLoss n hm Pprof o r)) _ _ at h
  simpa only [regularizedGraphChainTwoLoss_eq_rapidGraph,π,rapidGraph_first] using h

/-- The round Cauchy evaluation of the regularized Eulerian chain in the order `o`, coefficient
`e_T`. -/
def regularizedEulerianPairing (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) (o : Order4) (r : Radii) : ℝ :=
  cauchyEvaluation n hm Pprof T 0 (regularizedRapidChain n hm Pprof o r).1

theorem tendsto_regularizedEulerianPairing (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) (o : Order4) :
    Tendsto (regularizedEulerianPairing n hm Pprof T o) (𝓝 ((1,1,1) : Radii))
      (𝓝 (cauchyEvaluation n hm Pprof T 0
        (orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o).1)) :=
  ((cauchyEvaluation n hm Pprof T 0).continuous.tendsto _).comp
    (tendsto_regularizedRapidChain_L2 n hm Pprof o)

/-- Finite sums preserve the joint operator limit, with exactly the
actual list multiplicities. -/
theorem tendsto_regularizedEulerianPairing_sum (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) (os : List Order4) :
    Tendsto (fun r : Radii => (os.map (fun o => regularizedEulerianPairing n hm Pprof T o r)).sum)
      (𝓝 ((1,1,1) : Radii))
      (𝓝 ((os.map (fun o => cauchyEvaluation n hm Pprof T 0
        (orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o).1)).sum)) := by
  induction os with
  | nil => simpa only [List.map_nil,List.sum_nil] using
      (tendsto_const_nhds : Tendsto (fun _ : Radii => (0 : ℝ)) (𝓝 ((1,1,1) : Radii)) (𝓝 0))
  | cons o os ih =>
      simpa only [List.map_cons,List.sum_cons] using
        (tendsto_regularizedEulerianPairing n hm Pprof T o).add ih

/-- The regularized mixed diagonal coefficient: the sum over the 24 orders of the regularized
Eulerian pairings on the first four-blade. -/
def regularizedMixedDiagonal (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (r : Radii) : ℝ :=
  (orders.map (fun o => regularizedEulerianPairing n hm Pprof
    (ExistingClifford.firstFourBlade (n+1) hm) o r)).sum

/-- The original actual mixed coefficient is the joint limit of
the 24 regularized genuine Eulerian pairings. This does not yet
replace the pairings by the explicit differentiated cap kernels. -/
theorem tendsto_regularizedMixedDiagonal (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] :
    Tendsto (regularizedMixedDiagonal n hm Pprof) (𝓝 ((1,1,1) : Radii))
      (𝓝 (mixedDirectional fourDirections (diagonalCoordinate n hm Pprof (ExistingClifford.firstFourBlade (n+1) hm)) 0)) := by
  rw [mixedDiagonal_eq_eulerian_orderedPairings]
  exact tendsto_regularizedEulerianPairing_sum n hm Pprof
    (ExistingClifford.firstFourBlade (n+1) hm) orders

/-- The same limit along any triple approaching (1,1,1) from
within the open unit cube, where the literal kernels are smooth. -/
theorem tendsto_regularizedMixedDiagonal_inside (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] :
    Tendsto (regularizedMixedDiagonal n hm Pprof)
      (𝓝[Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)] ((1,1,1) : Radii))
      (𝓝 (mixedDirectional fourDirections (diagonalCoordinate n hm Pprof (ExistingClifford.firstFourBlade (n+1) hm)) 0)) :=
  (tendsto_regularizedMixedDiagonal n hm Pprof).mono_left nhdsWithin_le_nhds

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianAbelConvergence

open ExistingQuantitativeHardyMultiplier ExistingAbelRegularity
open ExistingEulerianGraphScale ExistingEulerianSubsetRecurrence
open ExistingEulerianDiagonalPairing ExistingLocalizedFamilies
open FiniteCoefficient OrderedVariation

/-- The three independently regularized genuine ordered operators
on the common rapid Hardy intersection. -/
def regularizedRapidChain (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (o : Order4) (r : Radii) : Rapid (n+1) :=
  rapidEulerianL n hm k o.1
    (rapidAbel (n+1) r.1
      (rapidEulerianL n hm k o.2.1
        (rapidAbel (n+1) r.2.1
          (rapidEulerianL n hm k o.2.2.1
            (rapidAbel (n+1) r.2.2
              (rapidEulerianL n hm k o.2.2.2 (ballRapid n)))))))

/-- The very same regularized chain, realized at five finite
graph levels so strong convergence can be applied. -/
def regularizedGraphChain (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (o : Order4) (r : Radii) : G (n+1) (chainLevel 0) :=
  eulerianGraph n hm k o.1 (chainLevel 0)
    (hardyDegreeAbel (n+1) (chainLevel 1) r.1
      (eulerianGraph n hm k o.2.1 (chainLevel 1)
        (hardyDegreeAbel (n+1) (chainLevel 2) r.2.1
          (eulerianGraph n hm k o.2.2.1 (chainLevel 2)
            (hardyDegreeAbel (n+1) (chainLevel 3) r.2.2
              (eulerianGraph n hm k o.2.2.2 (chainLevel 3)
                (rapidGraph (chainLevel 4) (ballRapid n))))))))

theorem regularizedGraphChain_eq_rapidGraph (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (o : Order4) (r : Radii) :
    regularizedGraphChain n hm k o r = rapidGraph 0 (regularizedRapidChain n hm k o r) :=
  ExistingGeneralRadial.regularizedGraphChain_eq_rapidGraph n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) o r

/-- Full joint limit, not merely a diagonal-radius limit.
No relative rate of approach of the three radii is imposed. -/
theorem tendsto_regularizedGraphChain (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (o : Order4) :
    Tendsto (regularizedGraphChain n hm k o) (𝓝 ((1,1,1) : Radii))
      (𝓝 (rapidGraph 0 (orderedChain (rapidEulerianL n hm k) (ballRapid n) o))) :=
  ExistingGeneralRadial.tendsto_regularizedGraphChain n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) o

/-- Actual L² convergence follows from the first projection of
the graph norm; no extra smoothness of a moving kernel is used. -/
theorem tendsto_regularizedRapidChain_L2 (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (o : Order4) :
    Tendsto (fun r : Radii => (regularizedRapidChain n hm k o r).1)
      (𝓝 ((1,1,1) : Radii))
      (𝓝 (orderedChain (rapidEulerianL n hm k) (ballRapid n) o).1) :=
  ExistingGeneralRadial.tendsto_regularizedRapidChain_L2 n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) o

/-- The round Cauchy evaluation of the regularized Eulerian chain in the order `o` for the plateau
profiles at width index `k`, coefficient `e_T`. -/
def regularizedEulerianPairing (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (o : Order4) (r : Radii) : ℝ :=
  cauchyEvaluation n hm k T 0 (regularizedRapidChain n hm k o r).1

theorem tendsto_regularizedEulerianPairing (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (o : Order4) :
    Tendsto (regularizedEulerianPairing n hm k T o) (𝓝 ((1,1,1) : Radii))
      (𝓝 (cauchyEvaluation n hm k T 0
        (orderedChain (rapidEulerianL n hm k) (ballRapid n) o).1)) :=
  ExistingGeneralRadial.tendsto_regularizedEulerianPairing n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) T o

/-- Finite sums preserve the joint operator limit, with exactly the
actual list multiplicities. -/
theorem tendsto_regularizedEulerianPairing_sum (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (os : List Order4) :
    Tendsto (fun r : Radii => (os.map (fun o => regularizedEulerianPairing n hm k T o r)).sum)
      (𝓝 ((1,1,1) : Radii))
      (𝓝 ((os.map (fun o => cauchyEvaluation n hm k T 0
        (orderedChain (rapidEulerianL n hm k) (ballRapid n) o).1)).sum)) :=
  ExistingGeneralRadial.tendsto_regularizedEulerianPairing_sum n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) T os

/-- The regularized mixed coefficient for the plateau profiles: the sum over the 24 orders of the
regularized Eulerian pairings on the first four-blade. -/
def regularizedMixedCoefficient (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (r : Radii) : ℝ :=
  (orders.map (fun o => regularizedEulerianPairing n hm k
    (ExistingClifford.firstFourBlade (n+1) hm) o r)).sum

/-- The original actual mixed coefficient is the joint limit of
the 24 regularized genuine Eulerian pairings. This does not yet
replace the pairings by the explicit differentiated cap kernels. -/
theorem tendsto_regularizedMixedCoefficient (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    Tendsto (regularizedMixedCoefficient n hm k) (𝓝 ((1,1,1) : Radii))
      (𝓝 (mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
        (localizedBumpFamilies n hm) k)) := by
  rw [mixedCoefficient_eq_eulerian_orderedPairings]
  exact tendsto_regularizedEulerianPairing_sum n hm k
    (ExistingClifford.firstFourBlade (n+1) hm) orders

/-- The same limit along any triple approaching (1,1,1) from
within the open unit cube, where the literal kernels are smooth. -/
theorem tendsto_regularizedMixedCoefficient_inside (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    Tendsto (regularizedMixedCoefficient n hm k)
      (𝓝[Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)] ((1,1,1) : Radii))
      (𝓝 (mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
        (localizedBumpFamilies n hm) k)) :=
  (tendsto_regularizedMixedCoefficient n hm k).mono_left nhdsWithin_le_nhds

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianAbelConvergence

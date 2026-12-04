/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.RadialOperatorCore

@[expose] public section

/-!
# Actual mixed-derivative recurrence for the moving Szegő column

The genuine transported column satisfies `s - A s = c`. All three actual
families are now norm-smooth on the admissible parameter region, so the
proved mixed Leibniz rule differentiates this identity at every finite
order. At the unit ball `A = 0`, which removes the term containing the
undifferentiated operator and gives a recurrence in strictly shorter
column-derivative words.

These are derivatives of the actual released Szegő kernel. Identifying the
resulting operator compositions with the manuscript's product-cap chain
integral remains a separate obligation; it is not assumed here.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ReproducingDifferentiation

/-- A word recurrence is determined by any fuel-indexed expansion satisfying
the same successor equation, once the fuel exceeds the word length.
Only strict decrease of the recursive words is needed; no operator
linearity, topology, or initial fuel equation enters this argument. -/
theorem eq_finite_word_expansion {ι G : Type*} [AddCommMonoid G]
    (S C : List ι → G) (A : List ι → G → G)
    (B : List ι → List (List ι × List ι))
    (R : ℕ → List ι → G)
    (hshort : ∀ w p, p ∈ B w → p.2.length < w.length)
    (hS : ∀ w, S w = C w + ((B w).map (fun p => A p.1 (S p.2))).sum)
    (hR : ∀ fuel w,
      R (fuel + 1) w = C w + ((B w).map (fun p => A p.1 (R fuel p.2))).sum)
    (fuel : ℕ) (w : List ι) (hw : w.length < fuel) :
    S w = R fuel w := by
  induction fuel generalizing w with
  | zero => omega
  | succ fuel ih =>
      rw [hS w, hR fuel w]
      apply congrArg (fun l : List G => C w + l.sum)
      apply List.map_congr_left
      intro p hp
      have hlen := hshort w p hp
      rw [ih p.2 (by omega)]

end ClassicalAnalysis.SzegoDiagonals.ReproducingDifferentiation

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open InnerProductSpace ExistingRadialFamily ExistingCauchyColumn ExistingMovingKernel
open ExistingJetBounds ExistingParametricSchur ReproducingDifferentiation
open ExistingSmoothSurfaceVariation ExistingKernelSmoothness


/-- The Szegő kernel column at the origin of the perturbed domain at parameters `t`,
transported to `L²` of the unit sphere. -/
def radialSzegoColumn (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (t : Parameters) :
    CliffordSphereL2 (n + 1) :=
  radialBoundaryTransport (n + 1) hm Pprof t
    (szegoKernelL2 ((Pprof).domain (unitBallDomain (n + 1)) t)
      (by omega) 0)

theorem radialSzegoColumn_smooth (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) :
    ContDiffOn ℝ ∞ (radialSzegoColumn n hm Pprof) (admissibleParameters (n + 1) hm Pprof) :=
  smoothOn_radialSzegoColumn n hm Pprof

/-- The actual transported equation holds for every parameter, including
the total unit-ball fallback outside the admissible region. -/
theorem radialSzegoColumn_equation (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (t : Parameters) :
    radialSzegoColumn n hm Pprof t -
      radialKerzmanSteinFamily n hm Pprof t (radialSzegoColumn n hm Pprof t) =
      radialCauchyColumn n hm Pprof t := by
  unfold radialSzegoColumn radialKerzmanSteinFamily radialCauchyColumn
  rw [transportedKerzmanSteinOp_apply,
    (radialBoundaryTransport (n + 1) hm Pprof t).symm_apply_apply, ← map_sub,
    szegoKernelL2_sub_kerzmanSteinOp (by omega)
      (zero_mem_radial_domainInner (n + 1) hm Pprof t)]

theorem radialSzegoColumn_zero (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) :
    radialSzegoColumn n hm Pprof 0 = radialCauchyColumn n hm Pprof 0 := by
  simpa only [radialKerzmanSteinFamily_zero, zero_apply, sub_zero] using
    radialSzegoColumn_equation n hm Pprof 0

/-- Actual word derivatives; the first label is the outermost derivative. -/
def szegoJet (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) : CliffordSphereL2 (n + 1) :=
  iterDirection coordinateDirection w (radialSzegoColumn n hm Pprof) t

/-- The parameter derivative of the transported Cauchy column along the word `w`; the first
label is the outermost derivative. -/
def cauchyJet (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) : CliffordSphereL2 (n + 1) :=
  iterDirection coordinateDirection w (radialCauchyColumn n hm Pprof) t

/-- The parameter derivative of the transported Kerzman–Stein operator along the word `w`; the
first label is the outermost derivative. -/
def operatorJet (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) : CliffordSphereL2 (n + 1) →L[ℝ] CliffordSphereL2 (n + 1) :=
  iterDirection coordinateDirection w (radialKerzmanSteinFamily n hm Pprof) t

/-- Every actual operator jet appearing in the resolvent recurrence
acts by its corresponding explicit differentiated singular-integral
kernel. This holds for every parameter in the admissible open set. -/
theorem operatorJet_integralRepresentation (n : ℕ)
    (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm Pprof) :
    IntegralRepresentation (operatorJet n hm Pprof w t)
      (radialKSJet n hm Pprof w t) := by
  exact iterDirection_operator_integralRepresentation
    n hm Pprof w.length w (le_refl _) t ht

/-- In particular, the actual kernel formula holds for every operator
word at the round sphere, including all words used by the fourth-order
mixed resolvent expansion. -/
theorem operatorJet_zero_ae_eq_integral (n : ℕ)
    (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (w : List (Fin 4))
    (f : CliffordSphereL2 (n + 1)) :
    operatorJet n hm Pprof w 0 f =ᵐ[sphereMeasure (n + 1)]
      fun θ => ∫ η, radialKSJet n hm Pprof w 0 θ η (f η)
        ∂sphereMeasure (n + 1) :=
  (operatorJet_integralRepresentation n hm Pprof w 0
    (zero_mem_admissibleParameters (n + 1) hm Pprof)).ae_eq f

/-- All actual transported Kerzman–Stein operator jets are smooth on
the admissible parameter region. This follows from the unconditional
operator-norm C-infinity estimates, not from pointwise differentiation of
the singular integral. -/
theorem operatorJet_smooth (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (operatorJet n hm Pprof w)
      (admissibleParameters (n + 1) hm Pprof) := by
  exact contDiffOn_iterDirection
    (admissibleParameters_isOpen (n + 1) hm Pprof)
    (smoothOn_radialKerzmanSteinFamily n hm Pprof)
    coordinateDirection w

/-- The derivative of an actual operator jet in a new coordinate direction
is the jet with that coordinate prepended. The ordering matches the
existing mixed Leibniz and resolvent recurrences exactly. -/
theorem operatorJet_direction (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (w : List (Fin 4)) (i : Fin 4) (t : Parameters) :
    direction (coordinateDirection i) (operatorJet n hm Pprof w) t =
      operatorJet n hm Pprof (i :: w) t := rfl

@[simp] theorem szegoJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (t : Parameters) :
    szegoJet n hm Pprof [] t = radialSzegoColumn n hm Pprof t := rfl

@[simp] theorem cauchyJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (t : Parameters) :
    cauchyJet n hm Pprof [] t = radialCauchyColumn n hm Pprof t := rfl

@[simp] theorem operatorJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (t : Parameters) :
    operatorJet n hm Pprof [] t = radialKerzmanSteinFamily n hm Pprof t := rfl

theorem operatorJet_nil_zero (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) :
    operatorJet n hm Pprof [] 0 = 0 := radialKerzmanSteinFamily_zero n hm Pprof

/-- The differentiated actual equation, before specializing to the ball.
All Leibniz assignments occur with their multiplicities. -/
theorem mixedJet_equation (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm Pprof) :
    szegoJet n hm Pprof w t -
      ((splits w).map (fun p => operatorJet n hm Pprof p.1 t (szegoJet n hm Pprof p.2 t))).sum =
      cauchyJet n hm Pprof w t := by
  have hU := admissibleParameters_isOpen (n + 1) hm Pprof
  have hs := radialSzegoColumn_smooth n hm Pprof
  have hA := smoothOn_radialKerzmanSteinFamily n hm Pprof
  have heq : EqOn
      (fun s => radialSzegoColumn n hm Pprof s -
        radialKerzmanSteinFamily n hm Pprof s (radialSzegoColumn n hm Pprof s))
      (radialCauchyColumn n hm Pprof) (admissibleParameters (n + 1) hm Pprof) :=
    fun s _ => radialSzegoColumn_equation n hm Pprof s
  have hdiff := iterDirection_congr_on hU heq coordinateDirection w ht
  rw [iterDirection_sub hU hs (hA.clm_apply hs) w ht] at hdiff
  change iterDirection coordinateDirection w (radialSzegoColumn n hm Pprof) t -
    iterDirection coordinateDirection w
      (fun s => radialKerzmanSteinFamily n hm Pprof s (radialSzegoColumn n hm Pprof s)) t = _ at hdiff
  rw [iterDirection_clm_apply hU hA hs coordinateDirection w ht] at hdiff
  exact hdiff

/-- At zero amplitude the empty operator word contributes zero. Filtering
the list retains multiplicities of all the other Leibniz assignments. -/
def activeSplits (w : List (Fin 4)) : List (List (Fin 4) × List (Fin 4)) :=
  (splits w).filter (fun p => decide (p.1 ≠ []))

theorem activeSplits_right_length_lt {w : List (Fin 4)}
    {p : List (Fin 4) × List (Fin 4)} (hp : p ∈ activeSplits w) :
    p.2.length < w.length := by
  have hmem := List.mem_filter.mp hp
  have hn : p.1 ≠ [] := of_decide_eq_true hmem.2
  have hl := splits_length hmem.1
  have hpos : 0 < p.1.length := List.length_pos_iff.mpr hn
  omega

theorem splitSum_zero_eq_active (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (w : List (Fin 4)) :
    ((splits w).map (fun p => operatorJet n hm Pprof p.1 0 (szegoJet n hm Pprof p.2 0))).sum =
      ((activeSplits w).map (fun p => operatorJet n hm Pprof p.1 0 (szegoJet n hm Pprof p.2 0))).sum := by
  have hfilter (l : List (List (Fin 4) × List (Fin 4))) :
      (l.map (fun p => operatorJet n hm Pprof p.1 0 (szegoJet n hm Pprof p.2 0))).sum =
      ((l.filter (fun p => decide (p.1 ≠ []))).map
        (fun p => operatorJet n hm Pprof p.1 0 (szegoJet n hm Pprof p.2 0))).sum := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      by_cases hp : p.1 = []
      · simp [hp, ih, radialKerzmanSteinFamily_zero]
      · simp [hp, ih]
  exact hfilter (splits w)

/-- The actual resolvent-jet recurrence at the round sphere. Each column
jet on the right has a strictly shorter word than the left-hand jet. -/
theorem szegoJet_zero_recurrence (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (w : List (Fin 4)) :
    szegoJet n hm Pprof w 0 = cauchyJet n hm Pprof w 0 +
      ((activeSplits w).map (fun p => operatorJet n hm Pprof p.1 0 (szegoJet n hm Pprof p.2 0))).sum := by
  have h := mixedJet_equation n hm Pprof w 0 (zero_mem_admissibleParameters (n + 1) hm Pprof)
  rw [splitSum_zero_eq_active n hm Pprof w] at h
  exact (sub_eq_iff_eq_add).mp h

/-- The first actual parameter derivative of the transported Szegő column. -/
theorem first_szegoJet_zero (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    szegoJet n hm Pprof [i] 0 = cauchyJet n hm Pprof [i] 0 +
      operatorJet n hm Pprof [i] 0 (radialCauchyColumn n hm Pprof 0) := by
  simpa [activeSplits, splits, radialSzegoColumn_zero] using
    szegoJet_zero_recurrence n hm Pprof [i]

theorem direction_radialSzegoColumn_zero (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (i : Fin 4) :
    direction (coordinateDirection i) (radialSzegoColumn n hm Pprof) 0 =
      direction (coordinateDirection i) (radialCauchyColumn n hm Pprof) 0 +
      direction (coordinateDirection i) (radialKerzmanSteinFamily n hm Pprof) 0
        (radialCauchyColumn n hm Pprof 0) :=
  first_szegoJet_zero n hm Pprof i

/-- The actual first Szegő-column variation admits an a.e. integral
formula, with the integrand given by the first differentiated transported
Kerzman–Stein kernel. This directly combines the proved resolvent equation
with the genuine Schur integral representation; it introduces no formal
shape-calculus assumption. -/
theorem first_szegoJet_ae_eq_integral (n : ℕ) (hm : 4 ≤ n + 1)
    (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    szegoJet n hm Pprof [i] 0 =ᵐ[sphereMeasure (n + 1)]
      fun θ => cauchyJet n hm Pprof [i] 0 θ +
        ∫ η, radialKSJet n hm Pprof [i] 0 θ η
          (radialCauchyColumn n hm Pprof 0 η) ∂sphereMeasure (n + 1) := by
  rw [first_szegoJet_zero]
  have hder := first_operatorJet_ae_eq_integral
    n hm Pprof i (radialCauchyColumn n hm Pprof 0)
  have hsum := Lp.coeFn_add (cauchyJet n hm Pprof [i] 0)
    (operatorJet n hm Pprof [i] 0 (radialCauchyColumn n hm Pprof 0))
  filter_upwards [hder, hsum] with θ hd hs
  rw [hs]
  change cauchyJet n hm Pprof [i] 0 θ +
    direction (coordinateDirection i) (radialKerzmanSteinFamily n hm Pprof) 0
      (radialCauchyColumn n hm Pprof 0) θ = _
  rw [hd]

/-- The concrete fourth mixed derivative obeys the actual 15-term
recurrence. The operator word is nonempty in every term; the column
words have order at most three. No cap-chain identification is used. -/
theorem fourth_szegoJet_zero (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) :
    szegoJet n hm Pprof [0, 1, 2, 3] 0 =
      cauchyJet n hm Pprof [0, 1, 2, 3] 0 +
      operatorJet n hm Pprof [0, 1, 2, 3] 0 (radialCauchyColumn n hm Pprof 0) +
      operatorJet n hm Pprof [0, 1, 2] 0 (szegoJet n hm Pprof [3] 0) +
      operatorJet n hm Pprof [0, 1, 3] 0 (szegoJet n hm Pprof [2] 0) +
      operatorJet n hm Pprof [0, 1] 0 (szegoJet n hm Pprof [2, 3] 0) +
      operatorJet n hm Pprof [0, 2, 3] 0 (szegoJet n hm Pprof [1] 0) +
      operatorJet n hm Pprof [0, 2] 0 (szegoJet n hm Pprof [1, 3] 0) +
      operatorJet n hm Pprof [0, 3] 0 (szegoJet n hm Pprof [1, 2] 0) +
      operatorJet n hm Pprof [0] 0 (szegoJet n hm Pprof [1, 2, 3] 0) +
      operatorJet n hm Pprof [1, 2, 3] 0 (szegoJet n hm Pprof [0] 0) +
      operatorJet n hm Pprof [1, 2] 0 (szegoJet n hm Pprof [0, 3] 0) +
      operatorJet n hm Pprof [1, 3] 0 (szegoJet n hm Pprof [0, 2] 0) +
      operatorJet n hm Pprof [1] 0 (szegoJet n hm Pprof [0, 2, 3] 0) +
      operatorJet n hm Pprof [2, 3] 0 (szegoJet n hm Pprof [0, 1] 0) +
      operatorJet n hm Pprof [2] 0 (szegoJet n hm Pprof [0, 1, 3] 0) +
      operatorJet n hm Pprof [3] 0 (szegoJet n hm Pprof [0, 1, 2] 0) := by
  simpa [activeSplits, splits, radialSzegoColumn_zero, add_assoc] using
    szegoJet_zero_recurrence n hm Pprof [0, 1, 2, 3]

/-- The resolvent expansion of the Szegő jets at the unit ball, truncated at depth `fuel`: the
Cauchy jet plus the operator jets applied to the expansions of shorter words. -/
def finiteResolvedJet (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) :
    ℕ → List (Fin 4) → CliffordSphereL2 (n + 1)
  | 0, w => cauchyJet n hm Pprof w 0
  | fuel + 1, w =>
      cauchyJet n hm Pprof w 0 +
        ((activeSplits w).map (fun p =>
          operatorJet n hm Pprof p.1 0 (finiteResolvedJet n hm Pprof fuel p.2))).sum

/-- Every actual Szegő jet is represented by its finite resolvent
expansion once the fuel exceeds the derivative-word length. In particular,
the expansion terminates after at most four nonempty operator words for
the four mixed directions. -/
theorem szegoJet_eq_finiteResolvedJet (n : ℕ) (hm : 4 ≤ n + 1)
    (Pprof : RadialProfiles (n + 1)) (fuel : ℕ) (w : List (Fin 4)) (hw : w.length < fuel) :
    szegoJet n hm Pprof w 0 = finiteResolvedJet n hm Pprof fuel w :=
  eq_finite_word_expansion
    (fun v => szegoJet n hm Pprof v 0) (fun v => cauchyJet n hm Pprof v 0)
    (fun v z => operatorJet n hm Pprof v 0 z) activeSplits
    (finiteResolvedJet n hm Pprof) (fun _ _ hp => activeSplits_right_length_lt hp)
    (szegoJet_zero_recurrence n hm Pprof) (fun _ _ => rfl) fuel w hw

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingResolventJets

open ExistingLocalizedFamilies ExistingCauchyColumn ExistingCauchyRegularity
open ExistingMovingKernel ExistingUniformKernel ExistingJetBounds
open ReproducingDifferentiation ExistingSmoothSurfaceVariation
open ExistingParametricSchur ExistingKernelJets

/-- The actual moving Szegő column in the fixed sphere Hilbert space. -/
def radialSzegoColumn (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters) :
    CliffordSphereL2 (n + 1) :=
  radialBoundaryTransport (n + 1) hm k t
    (szegoKernelL2 ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)
      (by omega) 0)

theorem radialSzegoColumn_smooth (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    ContDiffOn ℝ ∞ (radialSzegoColumn n hm k) (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.radialSzegoColumn_smooth n hm (profiles (n+1) hm k)

/-- The actual transported equation holds for every parameter, including
the total unit-ball fallback outside the admissible region. -/
theorem radialSzegoColumn_equation (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) :
    radialSzegoColumn n hm k t -
      radialKerzmanSteinFamily n hm k t (radialSzegoColumn n hm k t) =
      radialCauchyColumn n hm k t :=
  ExistingGeneralRadial.radialSzegoColumn_equation n hm (profiles (n+1) hm k) t

theorem radialSzegoColumn_zero (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    radialSzegoColumn n hm k 0 = radialCauchyColumn n hm k 0 :=
  ExistingGeneralRadial.radialSzegoColumn_zero n hm (profiles (n+1) hm k)

/-- Actual word derivatives; the first label is the outermost derivative. -/
def szegoJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (w : List (Fin 4))
    (t : Parameters) : CliffordSphereL2 (n + 1) :=
  iterDirection coordinateDirection w (radialSzegoColumn n hm k) t

/-- The parameter derivative of the transported Cauchy column along the word `w`, for the
localized profile family of index `k`. -/
def cauchyJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (w : List (Fin 4))
    (t : Parameters) : CliffordSphereL2 (n + 1) :=
  iterDirection coordinateDirection w (radialCauchyColumn n hm k) t

/-- The parameter derivative of the transported Kerzman–Stein operator along the word `w`, for
the localized profile family of index `k`. -/
def operatorJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (w : List (Fin 4))
    (t : Parameters) : CliffordSphereL2 (n + 1) →L[ℝ] CliffordSphereL2 (n + 1) :=
  iterDirection coordinateDirection w (radialKerzmanSteinFamily n hm k) t

/-- Every actual operator jet appearing in the resolvent recurrence
acts by its corresponding explicit differentiated singular-integral
kernel. This holds for every parameter in the admissible open set. -/
theorem operatorJet_integralRepresentation (n : ℕ)
    (hm : 4 ≤ n + 1) (k : ℕ) (w : List (Fin 4))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) :
    IntegralRepresentation (operatorJet n hm k w t)
      (radialKSJet n hm k w t) :=
  ExistingGeneralRadial.operatorJet_integralRepresentation n hm (profiles (n+1) hm k) w t ht

/-- In particular, the actual kernel formula holds for every operator
word at the round sphere, including all words used by the fourth-order
mixed resolvent expansion. -/
theorem operatorJet_zero_ae_eq_integral (n : ℕ)
    (hm : 4 ≤ n + 1) (k : ℕ) (w : List (Fin 4))
    (f : CliffordSphereL2 (n + 1)) :
    operatorJet n hm k w 0 f =ᵐ[sphereMeasure (n + 1)]
      fun θ => ∫ η, radialKSJet n hm k w 0 θ η (f η)
        ∂sphereMeasure (n + 1) :=
  (operatorJet_integralRepresentation n hm k w 0
    (zero_mem_admissibleParameters (n + 1) hm k)).ae_eq f

/-- All actual transported Kerzman–Stein operator jets are smooth on
the admissible parameter region. This follows from the unconditional
operator-norm C-infinity estimates, not from pointwise differentiation of
the singular integral. -/
theorem operatorJet_smooth (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (operatorJet n hm k w)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.operatorJet_smooth n hm (profiles (n+1) hm k) w

/-- The derivative of an actual operator jet in a new coordinate direction
is the jet with that coordinate prepended. The ordering matches the
existing mixed Leibniz and resolvent recurrences exactly. -/
theorem operatorJet_direction (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (i : Fin 4) (t : Parameters) :
    direction (coordinateDirection i) (operatorJet n hm k w) t =
      operatorJet n hm k (i :: w) t := rfl

@[simp] theorem szegoJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters) :
    szegoJet n hm k [] t = radialSzegoColumn n hm k t := rfl

@[simp] theorem cauchyJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters) :
    cauchyJet n hm k [] t = radialCauchyColumn n hm k t := rfl

@[simp] theorem operatorJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters) :
    operatorJet n hm k [] t = radialKerzmanSteinFamily n hm k t := rfl

theorem operatorJet_nil_zero (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    operatorJet n hm k [] 0 = 0 := radialKerzmanSteinFamily_zero n hm k

/-- The differentiated actual equation, before specializing to the ball.
All Leibniz assignments occur with their multiplicities. -/
theorem mixedJet_equation (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm k) :
    szegoJet n hm k w t -
      ((splits w).map (fun p => operatorJet n hm k p.1 t (szegoJet n hm k p.2 t))).sum =
      cauchyJet n hm k w t :=
  ExistingGeneralRadial.mixedJet_equation n hm (profiles (n+1) hm k) w t ht

/-- At zero amplitude the empty operator word contributes zero. Filtering
the list retains multiplicities of all the other Leibniz assignments. -/
def activeSplits (w : List (Fin 4)) : List (List (Fin 4) × List (Fin 4)) :=
  (splits w).filter (fun p => decide (p.1 ≠ []))

theorem activeSplits_right_length_lt {w : List (Fin 4)}
    {p : List (Fin 4) × List (Fin 4)} (hp : p ∈ activeSplits w) :
    p.2.length < w.length :=
  ExistingGeneralRadial.activeSplits_right_length_lt hp

theorem splitSum_zero_eq_active (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) :
    ((splits w).map (fun p => operatorJet n hm k p.1 0 (szegoJet n hm k p.2 0))).sum =
      ((activeSplits w).map (fun p => operatorJet n hm k p.1 0 (szegoJet n hm k p.2 0))).sum :=
  ExistingGeneralRadial.splitSum_zero_eq_active n hm (profiles (n+1) hm k) w

/-- The actual resolvent-jet recurrence at the round sphere. Each column
jet on the right has a strictly shorter word than the left-hand jet. -/
theorem szegoJet_zero_recurrence (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) :
    szegoJet n hm k w 0 = cauchyJet n hm k w 0 +
      ((activeSplits w).map (fun p => operatorJet n hm k p.1 0 (szegoJet n hm k p.2 0))).sum :=
  ExistingGeneralRadial.szegoJet_zero_recurrence n hm (profiles (n+1) hm k) w

/-- The first actual parameter derivative of the transported Szegő column. -/
theorem first_szegoJet_zero (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (i : Fin 4) :
    szegoJet n hm k [i] 0 = cauchyJet n hm k [i] 0 +
      operatorJet n hm k [i] 0 (radialCauchyColumn n hm k 0) :=
  ExistingGeneralRadial.first_szegoJet_zero n hm (profiles (n+1) hm k) i

theorem direction_radialSzegoColumn_zero (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (i : Fin 4) :
    direction (coordinateDirection i) (radialSzegoColumn n hm k) 0 =
      direction (coordinateDirection i) (radialCauchyColumn n hm k) 0 +
      direction (coordinateDirection i) (radialKerzmanSteinFamily n hm k) 0
        (radialCauchyColumn n hm k 0) :=
  first_szegoJet_zero n hm k i

/-- The actual first Szegő-column variation admits an a.e. integral
formula, with the integrand given by the first differentiated transported
Kerzman–Stein kernel. This directly combines the proved resolvent equation
with the genuine Schur integral representation; it introduces no formal
shape-calculus assumption. -/
theorem first_szegoJet_ae_eq_integral (n : ℕ) (hm : 4 ≤ n + 1)
    (k : ℕ) (i : Fin 4) :
    szegoJet n hm k [i] 0 =ᵐ[sphereMeasure (n + 1)]
      fun θ => cauchyJet n hm k [i] 0 θ +
        ∫ η, radialKSJet n hm k [i] 0 θ η
          (radialCauchyColumn n hm k 0 η) ∂sphereMeasure (n + 1) :=
  ExistingGeneralRadial.first_szegoJet_ae_eq_integral n hm (profiles (n+1) hm k) i

/-- The concrete fourth mixed derivative obeys the actual 15-term
recurrence. The operator word is nonempty in every term; the column
words have order at most three. No cap-chain identification is used. -/
theorem fourth_szegoJet_zero (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    szegoJet n hm k [0, 1, 2, 3] 0 =
      cauchyJet n hm k [0, 1, 2, 3] 0 +
      operatorJet n hm k [0, 1, 2, 3] 0 (radialCauchyColumn n hm k 0) +
      operatorJet n hm k [0, 1, 2] 0 (szegoJet n hm k [3] 0) +
      operatorJet n hm k [0, 1, 3] 0 (szegoJet n hm k [2] 0) +
      operatorJet n hm k [0, 1] 0 (szegoJet n hm k [2, 3] 0) +
      operatorJet n hm k [0, 2, 3] 0 (szegoJet n hm k [1] 0) +
      operatorJet n hm k [0, 2] 0 (szegoJet n hm k [1, 3] 0) +
      operatorJet n hm k [0, 3] 0 (szegoJet n hm k [1, 2] 0) +
      operatorJet n hm k [0] 0 (szegoJet n hm k [1, 2, 3] 0) +
      operatorJet n hm k [1, 2, 3] 0 (szegoJet n hm k [0] 0) +
      operatorJet n hm k [1, 2] 0 (szegoJet n hm k [0, 3] 0) +
      operatorJet n hm k [1, 3] 0 (szegoJet n hm k [0, 2] 0) +
      operatorJet n hm k [1] 0 (szegoJet n hm k [0, 2, 3] 0) +
      operatorJet n hm k [2, 3] 0 (szegoJet n hm k [0, 1] 0) +
      operatorJet n hm k [2] 0 (szegoJet n hm k [0, 1, 3] 0) +
      operatorJet n hm k [3] 0 (szegoJet n hm k [0, 1, 2] 0) :=
  ExistingGeneralRadial.fourth_szegoJet_zero n hm (profiles (n+1) hm k)

/-- Finite resolvent-chain expansion in the actual Cauchy and
Kerzman–Stein jets. The recursion decreases its fuel, and every recursive
operator term has a nonempty word. There are no Szegő-column jets in this
definition. -/
def finiteResolvedJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    ℕ → List (Fin 4) → CliffordSphereL2 (n + 1)
  | 0, w => cauchyJet n hm k w 0
  | fuel + 1, w =>
      cauchyJet n hm k w 0 +
        ((activeSplits w).map (fun p =>
          operatorJet n hm k p.1 0 (finiteResolvedJet n hm k fuel p.2))).sum

/-- Every actual Szegő jet is represented by its finite resolvent
expansion once the fuel exceeds the derivative-word length. In particular,
the expansion terminates after at most four nonempty operator words for
the four mixed directions. -/
theorem szegoJet_eq_finiteResolvedJet (n : ℕ) (hm : 4 ≤ n + 1)
    (k fuel : ℕ) (w : List (Fin 4)) (hw : w.length < fuel) :
    szegoJet n hm k w 0 = finiteResolvedJet n hm k fuel w :=
  eq_finite_word_expansion
    (fun v => szegoJet n hm k v 0) (fun v => cauchyJet n hm k v 0)
    (fun v z => operatorJet n hm k v 0 z) activeSplits
    (finiteResolvedJet n hm k) (fun _ _ hp => activeSplits_right_length_lt hp)
    (szegoJet_zero_recurrence n hm k) (fun _ _ => rfl) fuel w hw

end CliffordAnalysis.SzegoDiagonals.ExistingResolventJets

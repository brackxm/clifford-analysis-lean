/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Abel.WeightedAbelKernel
public import ClassicalAnalysis.SzegoDiagonals.Coefficient.EndpointDifferentiation
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Four Euler factors on a separated three-edge product

For three smooth one-variable families of bounded linear maps, the
scalar endpoint pairing is linear separately in each edge. The
literal manuscript fourOperator is therefore the sum of four actual
weighted edge products. Smoothness is required only on an open
radius interval, not at singular radii outside it.

This is the pointwise calculus bridge, independent of measures,
spectral regularity, and the moving-domain kernel.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter InnerProductSpace
open scoped Topology ContDiff

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingFourEulerProduct

open ExistingWeightedAbelKernel EndpointDifferentiation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bounded linear operator on `E`, one edge of a three-edge product. -/
abbrev Edge (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

/-- The scalar endpoint pairing `⟪b, A (B (C v))⟫` of a three-edge product. -/
def triplePair (b v : E) (A B C : Edge E) : ℝ :=
  inner ℝ b (A (B (C v)))

/-- The pairing `⟪b, A (B (C v))⟫` as a continuous linear functional of the first edge `A`. -/
def firstEdgeCLM (b v : E) (B C : Edge E) : Edge E →L[ℝ] ℝ :=
  (innerSL ℝ b).comp (ContinuousLinearMap.apply ℝ E (B (C v)))

/-- The pairing `⟪b, A (B (C v))⟫` as a continuous linear functional of the middle edge `B`. -/
def middleEdgeCLM (b v : E) (A C : Edge E) : Edge E →L[ℝ] ℝ :=
  ((innerSL ℝ b).comp A).comp (ContinuousLinearMap.apply ℝ E (C v))

/-- The pairing `⟪b, A (B (C v))⟫` as a continuous linear functional of the last edge `C`. -/
def lastEdgeCLM (b v : E) (A B : Edge E) : Edge E →L[ℝ] ℝ :=
  (((innerSL ℝ b).comp A).comp B).comp (ContinuousLinearMap.apply ℝ E v)

theorem firstEdgeCLM_apply (b v : E) (A B C : Edge E) :
    firstEdgeCLM b v B C A = triplePair b v A B C := rfl

theorem middleEdgeCLM_apply (b v : E) (A B C : Edge E) :
    middleEdgeCLM b v A C B = triplePair b v A B C := rfl

theorem lastEdgeCLM_apply (b v : E) (A B C : Edge E) :
    lastEdgeCLM b v A B C = triplePair b v A B C := rfl

variable {O : Set ℝ}

theorem smooth_triplePair_first (b v : E) {f : ℝ → Edge E}
    (hf : ContDiffOn ℝ ∞ f O) (B C : Edge E) :
    ContDiffOn ℝ ∞ (fun r => triplePair b v (f r) B C) O :=
  (firstEdgeCLM b v B C).contDiff.comp_contDiffOn hf

theorem smooth_triplePair_middle (b v : E) {g : ℝ → Edge E}
    (hg : ContDiffOn ℝ ∞ g O) (A C : Edge E) :
    ContDiffOn ℝ ∞ (fun r => triplePair b v A (g r) C) O :=
  (middleEdgeCLM b v A C).contDiff.comp_contDiffOn hg

theorem smooth_triplePair_last (b v : E) {h : ℝ → Edge E}
    (hh : ContDiffOn ℝ ∞ h O) (A B : Edge E) :
    ContDiffOn ℝ ∞ (fun r => triplePair b v A B (h r)) O :=
  (lastEdgeCLM b v A B).contDiff.comp_contDiffOn hh

theorem shift_triplePair_first (hO : IsOpen O) (b v : E) (c : ℝ) {f : ℝ → Edge E}
    (hf : ContDiffOn ℝ ∞ f O) (B C : Edge E) {r : ℝ} (hr : r ∈ O) :
    radialShift c (fun t => triplePair b v (f t) B C) r =
      triplePair b v (radialShift c f r) B C := by
  simpa only [radialWord,firstEdgeCLM_apply] using
    radialWord_clm hO hf (firstEdgeCLM b v B C) [c] hr

theorem shift_triplePair_middle (hO : IsOpen O) (b v : E) (c : ℝ) {g : ℝ → Edge E}
    (hg : ContDiffOn ℝ ∞ g O) (A C : Edge E) {r : ℝ} (hr : r ∈ O) :
    radialShift c (fun t => triplePair b v A (g t) C) r =
      triplePair b v A (radialShift c g r) C := by
  simpa only [radialWord,middleEdgeCLM_apply] using
    radialWord_clm hO hg (middleEdgeCLM b v A C) [c] hr

theorem shift_triplePair_last (hO : IsOpen O) (b v : E) (c : ℝ) {h : ℝ → Edge E}
    (hh : ContDiffOn ℝ ∞ h O) (A B : Edge E) {r : ℝ} (hr : r ∈ O) :
    radialShift c (fun t => triplePair b v A B (h t)) r =
      triplePair b v A B (radialShift c h r) := by
  simpa only [radialWord,lastEdgeCLM_apply] using
    radialWord_clm hO hh (lastEdgeCLM b v A B) [c] hr

/-- The scalar shifts used in the manuscript are the same actual
one-variable radial shifts, including the additive constant. -/
theorem leftShift_eq_radialShift (c : ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    leftShift c F x y = radialShift c (fun t => F t y) x := rfl

theorem rightShift_eq_radialShift (c : ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    rightShift c F x y = radialShift c (F x) y := rfl

theorem mixedShift_eq_twoShifts (c : ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    mixedShift c F x y = leftShift 0 F x y + rightShift c F x y := by
  simp only [mixedShift,leftShift,rightShift,zero_mul,add_zero]
  ring

/-- Locality and additivity of a single Euler shift are independent
of which coordinate of the separated scalar product is differentiated. -/
theorem radialShift_congr_on (hO : IsOpen O) {f g : ℝ → ℝ}
    (he : EqOn f g O) (c : ℝ) : EqOn (radialShift c f) (radialShift c g) O := by
  simpa only [radialWord] using radialWord_congr_on hO he [c]

theorem radialShift_add_of_smooth (hO : IsOpen O) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (c : ℝ) {r : ℝ} (hr : r ∈ O) :
    radialShift c (fun t => f t + g t) r =
      radialShift c f r + radialShift c g r := by
  have h₁ := (hf.contDiffAt (hO.mem_nhds hr)).differentiableAt (by simp)
  have h₂ := (hg.contDiffAt (hO.mem_nhds hr)).differentiableAt (by simp)
  unfold radialShift
  rw [show (fun t => f t + g t) = f + g from rfl, deriv_add h₁ h₂]
  simp only [Pi.add_apply, smul_eq_mul]
  ring

theorem leftShift_rect_congr (hO : IsOpen O) {F G : ℝ → ℝ → ℝ}
    (he : ∀ x ∈ O, ∀ y ∈ O, F x y = G x y)
    (c : ℝ) {x y : ℝ} (hx : x ∈ O) (hy : y ∈ O) :
    leftShift c F x y = leftShift c G x y := by
  simpa only [leftShift_eq_radialShift] using
    radialShift_congr_on hO (f := fun t => F t y) (g := fun t => G t y)
      (fun t ht => he t ht y hy) c hx

theorem rightShift_rect_congr (hO : IsOpen O) {F G : ℝ → ℝ → ℝ}
    (he : ∀ x ∈ O, ∀ y ∈ O, F x y = G x y)
    (c : ℝ) {x y : ℝ} (hx : x ∈ O) (hy : y ∈ O) :
    rightShift c F x y = rightShift c G x y := by
  simpa only [rightShift_eq_radialShift] using
    radialShift_congr_on hO (f := F x) (g := G x)
      (fun t ht => he x hx t ht) c hy

theorem mixedShift_rect_congr (hO : IsOpen O) {F G : ℝ → ℝ → ℝ}
    (he : ∀ x ∈ O, ∀ y ∈ O, F x y = G x y)
    (c : ℝ) {x y : ℝ} (hx : x ∈ O) (hy : y ∈ O) :
    mixedShift c F x y = mixedShift c G x y := by
  rw [mixedShift_eq_twoShifts,mixedShift_eq_twoShifts,
    leftShift_rect_congr hO he 0 hx hy,rightShift_rect_congr hO he c hx hy]

theorem leftShift_add_of_smooth (hO : IsOpen O) {F G : ℝ → ℝ → ℝ} (c : ℝ) {x y : ℝ}
    (hx : x ∈ O)
    (hF : ContDiffOn ℝ ∞ (fun t => F t y) O)
    (hG : ContDiffOn ℝ ∞ (fun t => G t y) O) :
    leftShift c (fun u v => F u v+G u v) x y =
      leftShift c F x y + leftShift c G x y := by
  simpa only [leftShift_eq_radialShift] using radialShift_add_of_smooth hO hF hG c hx

theorem rightShift_add_of_smooth (hO : IsOpen O) {F G : ℝ → ℝ → ℝ} (c : ℝ) {x y : ℝ}
    (hy : y ∈ O) (hF : ContDiffOn ℝ ∞ (F x) O) (hG : ContDiffOn ℝ ∞ (G x) O) :
    rightShift c (fun u v => F u v+G u v) x y =
      rightShift c F x y + rightShift c G x y := by
  simpa only [rightShift_eq_radialShift] using radialShift_add_of_smooth hO hF hG c hy

theorem mixedShift_add_of_smooth (hO : IsOpen O) {F G : ℝ → ℝ → ℝ} (c : ℝ) {x y : ℝ}
    (hx : x ∈ O) (hy : y ∈ O)
    (hF₁ : ContDiffOn ℝ ∞ (fun t => F t y) O)
    (hG₁ : ContDiffOn ℝ ∞ (fun t => G t y) O)
    (hF₂ : ContDiffOn ℝ ∞ (F x) O) (hG₂ : ContDiffOn ℝ ∞ (G x) O) :
    mixedShift c (fun u v => F u v+G u v) x y =
      mixedShift c F x y + mixedShift c G x y := by
  simp only [mixedShift_eq_twoShifts,leftShift_add_of_smooth hO 0 hx hF₁ hG₁,
    rightShift_add_of_smooth hO c hy hF₂ hG₂]
  ring

theorem mixedShift_middle_last (hO : IsOpen O) (b v : E) (c : ℝ) (A : Edge E)
    {g h : ℝ → Edge E} (hg : ContDiffOn ℝ ∞ g O) (hh : ContDiffOn ℝ ∞ h O)
    {y z : ℝ} (hy : y ∈ O) (hz : z ∈ O) :
    mixedShift c (fun y z => triplePair b v A (g y) (h z)) y z =
      triplePair b v A (radialShift 0 g y) (h z) +
        triplePair b v A (g y) (radialShift c h z) := by
  rw [mixedShift_eq_twoShifts,leftShift_eq_radialShift,rightShift_eq_radialShift]
  rw [shift_triplePair_middle hO b v 0 hg A (h z) hy,
    shift_triplePair_last hO b v c hh A (g y) hz]

theorem mixedShift_first_middle (hO : IsOpen O) (b v : E) (c : ℝ) (C : Edge E)
    {f g : ℝ → Edge E} (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    {x y : ℝ} (hx : x ∈ O) (hy : y ∈ O) :
    mixedShift c (fun x y => triplePair b v (f x) (g y) C) x y =
      triplePair b v (radialShift 0 f x) (g y) C +
        triplePair b v (f x) (radialShift c g y) C := by
  rw [mixedShift_eq_twoShifts,leftShift_eq_radialShift,rightShift_eq_radialShift]
  rw [shift_triplePair_first hO b v 0 hf (g y) C hx,
    shift_triplePair_middle hO b v c hg (f x) C hy]

/-- The four literal Euler factors distribute to precisely the
four weighted patterns. All derivative identities hold locally on
O, so no global smoothness across the diagonal singularity is used. -/
theorem fourOperator_triplePair (hO : IsOpen O) (b v : E) (c : ℝ)
    {f g h : ℝ → Edge E}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (hh : ContDiffOn ℝ ∞ h O)
    {x y z : ℝ} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) :
    fourOperator c (fun x y z => triplePair b v (f x) (g y) (h z)) x y z =
      triplePair b v (radialShift c (radialShift 0 f) x)
        (radialShift 0 g y) (radialShift c h z) +
      triplePair b v (radialShift c (radialShift 0 f) x)
        (g y) (radialShift c (radialShift c h) z) +
      triplePair b v (radialShift c f x)
        (radialShift c (radialShift 0 g) y) (radialShift c h z) +
      triplePair b v (radialShift c f x)
        (radialShift c g y) (radialShift c (radialShift c h) z) := by
  let H := radialShift c h
  let J := radialShift 0 g
  let I := radialShift 0 f
  have hH : ContDiffOn ℝ ∞ H O := smooth_radialShift hO hh c
  have hJ : ContDiffOn ℝ ∞ J O := smooth_radialShift hO hg 0
  have hI : ContDiffOn ℝ ∞ I O := smooth_radialShift hO hf 0
  let F := fun x y z => triplePair b v (f x) (g y) (h z)
  let P := fun x y => mixedShift c (rightShift c (F x)) y z
  let P₁ := fun x y => triplePair b v (f x) (J y) (H z)
  let P₂ := fun x y => triplePair b v (f x) (g y) (radialShift c H z)
  have hP : ∀ u ∈ O, ∀ t ∈ O, P u t = P₁ u t+P₂ u t := by
    intro u hu t ht
    have he : ∀ a ∈ O, ∀ b' ∈ O,
        rightShift c (F u) a b' = triplePair b v (f u) (g a) (H b') := by
      intro a ha b' hb'
      rw [rightShift_eq_radialShift]
      exact shift_triplePair_last hO b v c hh (f u) (g a) hb'
    change mixedShift c (rightShift c (F u)) t z = _
    rw [mixedShift_rect_congr hO he c ht hz]
    exact mixedShift_middle_last hO b v c (f u) hg hH ht hz
  let R₁ := fun u t => triplePair b v (I u) (J t) (H z)
  let R₂ := fun u t => triplePair b v (I u) (g t) (radialShift c H z)
  let R₃ := fun u t => triplePair b v (f u) (radialShift c J t) (H z)
  let R₄ := fun u t => triplePair b v (f u) (radialShift c g t) (radialShift c H z)
  have hR : ∀ u ∈ O, ∀ t ∈ O, mixedShift c P u t =
      R₁ u t+R₂ u t+R₃ u t+R₄ u t := by
    intro u hu t ht
    rw [mixedShift_rect_congr hO hP c hu ht]
    rw [mixedShift_add_of_smooth hO c hu ht
      (smooth_triplePair_first b v hf (J t) (H z))
      (smooth_triplePair_first b v hf (g t) (radialShift c H z))
      (smooth_triplePair_middle b v hJ (f u) (H z))
      (smooth_triplePair_middle b v hg (f u) (radialShift c H z))]
    dsimp only [P₁,P₂]
    rw [mixedShift_first_middle hO b v c (H z) hf hJ hu ht,
      mixedShift_first_middle hO b v c (radialShift c H z) hf hg hu ht]
    dsimp only [R₁,R₂,R₃,R₄,I]
    ring
  change leftShift c (mixedShift c P) x y = _
  rw [leftShift_rect_congr hO hR c hx hy]
  let A := firstEdgeCLM b v (J y) (H z) +
    firstEdgeCLM b v (g y) (radialShift c H z)
  let B := firstEdgeCLM b v (radialShift c J y) (H z) +
    firstEdgeCLM b v (radialShift c g y) (radialShift c H z)
  have he : EqOn (fun u => R₁ u y + R₂ u y + R₃ u y + R₄ u y)
      (fun u => A (I u) + B (f u)) O := by
    intro u hu
    simp only [A, B, add_apply, firstEdgeCLM_apply,
      R₁, R₂, R₃, R₄]
    ring
  rw [leftShift_eq_radialShift, radialShift_congr_on hO he c hx]
  have hAdd : radialShift c (fun u => A (I u) + B (f u)) x =
      radialShift c (fun u => A (I u)) x + radialShift c (fun u => B (f u)) x :=
    radialShift_add_of_smooth hO (f := fun u => A (I u)) (g := fun u => B (f u))
      (A.contDiff.comp_contDiffOn hI) (B.contDiff.comp_contDiffOn hf) c hx
  have hA : radialShift c (fun u => A (I u)) x = A (radialShift c I x) := by
    simpa only [A, add_apply, radialWord, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
      radialWord_list_sum_clm hO hI
        [firstEdgeCLM b v (J y) (H z),
          firstEdgeCLM b v (g y) (radialShift c H z)] [c] hx
  have hB : radialShift c (fun u => B (f u)) x = B (radialShift c f x) := by
    simpa only [B, add_apply, radialWord, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
      radialWord_list_sum_clm hO hf
        [firstEdgeCLM b v (radialShift c J y) (H z),
          firstEdgeCLM b v (radialShift c g y) (radialShift c H z)] [c] hx
  rw [hAdd, hA, hB]
  simp only [A, B, add_apply, firstEdgeCLM_apply, I, J, H]
  ring

end ClassicalAnalysis.SzegoDiagonals.ExistingFourEulerProduct

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.PlateauCounterexample
public import ClassicalAnalysis.SzegoDiagonals.Symmetry.EqualAmplitude

@[expose] public section

/-!
# Equal-amplitude calculus for the paper's four-cap family

Repeated real mean-value theorems give an exact evaluation of the normalized
equal-amplitude coefficient at an intermediate point of the parameter cube.
This avoids a multivariable integral or a formal power series. The coordinate
hyperplane vanishing needed for the argument is explicit. Its application to
the actual kernel must be discharged by the geometric reflection argument.

The mixed coefficient and its positive cap limit already follow from the
unconditional verified theorem, with no reflection hypothesis.

Clifford-free, the equal amplitudes:
`ClassicalAnalysis/SzegoDiagonals/Symmetry/EqualAmplitude.lean`.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter Metric
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperEqualAmplitude

open ClassicalAnalysis.SzegoDiagonals.ExistingPaperEqualAmplitude

open ReproducingDifferentiation ExistingClifford ExistingLocalizedFamilies
open ExistingCauchyRegularity ExistingResolventJets ExistingNormalization

/-- The amplitudes `p` lie in the cube `[0, s]⁴`. -/
def parameterCube (s : ℝ) (p : Parameters) : Prop :=
  ∀ i, p i ∈ Icc 0 s

theorem cube_norm_le {s : ℝ} (hs : 0 ≤ s) {p : Parameters}
    (hp : parameterCube s p) : ‖p‖ ≤ s := by
  apply (pi_norm_le_iff_of_nonneg hs).2
  intro i
  rw [Real.norm_of_nonneg (hp i).1]
  exact (hp i).2

theorem cube_mem_ball {s R : ℝ} (hs : 0 ≤ s) (hR : s < R)
    {p : Parameters} (hp : parameterCube s p) :
    p ∈ ball (0 : Parameters) R := by
  rw [mem_ball, dist_zero_right]
  exact lt_of_le_of_lt (cube_norm_le hs hp) hR

/-- Differentiating in one coordinate preserves vanishing on every other
coordinate hyperplane, locally inside the open parameter region. -/
theorem direction_preserves_coordinate_zero {U : Set Parameters} (hU : IsOpen U)
    {f : Parameters → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {i j : Fin 4} (hji : j ≠ i)
    (hz : ∀ p ∈ U, p j = 0 → f p = 0)
    {p : Parameters} (hp : p ∈ U) (hj : p j = 0) :
    direction (coordinateDirection i) f p = 0 := by
  have hd : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)
  rw [← directionalDerivative_eq_direction hd]
  have hc : Continuous (fun t : ℝ => p + t • coordinateDirection i) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => p + t • coordinateDirection i) (𝓝 0) (𝓝 p) := by
    simpa using hc.tendsto (0 : ℝ)
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, p + t • coordinateDirection i ∈ U :=
    ht (hU.mem_nhds hp)
  have heq : (fun t : ℝ => f (p + t • coordinateDirection i)) =ᶠ[𝓝 0]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hmem] with t ht
    apply hz _ ht
    simp [coordinateDirection, Pi.add_apply, Pi.smul_apply, hji, hj]
  simpa [directionalDerivative] using heq.deriv_eq

/-- Contract one coordinate towards zero, leaving all other coordinates
unchanged. The parameter u ranges over [0,1] for either sign of p i. -/
def coordinateSegment (p : Parameters) (i : Fin 4) (u : ℝ) : Parameters :=
  p + ((u-1)*p i) • coordinateDirection i

theorem coordinateSegment_apply (p : Parameters) (i : Fin 4) (u : ℝ) (j : Fin 4) :
    coordinateSegment p i u j = if j = i then u * p i else p j := by
  by_cases hj : j = i
  · subst j
    simp [coordinateSegment, coordinateDirection, Pi.add_apply, Pi.smul_apply, smul_eq_mul] ; ring
  · simp [coordinateSegment, coordinateDirection, Pi.add_apply, Pi.smul_apply, hj]

/-- Both the open parameter ball and the positive parameter cube are
stable under coordinate contraction. -/
theorem coordinateSegment_mem_ball {R : ℝ} {p : Parameters}
    (hp : p ∈ ball (0 : Parameters) R) (i : Fin 4) {u : ℝ}
    (hu : u ∈ Icc 0 1) : coordinateSegment p i u ∈ ball (0 : Parameters) R := by
  rw [mem_ball, dist_zero_right] at hp ⊢
  apply lt_of_le_of_lt _ hp
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
  intro j
  rw [coordinateSegment_apply]
  have hj := (pi_norm_le_iff_of_nonneg (norm_nonneg p)).1 (le_refl ‖p‖) j
  split
  · next h =>
      subst j
      rw [norm_mul, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg (p i)) hu.2).trans hj
  · exact hj

theorem coordinateSegment_mem_cube {s : ℝ} {p : Parameters}
    (hp : parameterCube s p) (i : Fin 4) {u : ℝ}
    (hu : u ∈ Icc 0 1) : parameterCube s (coordinateSegment p i u) := by
  intro j
  rw [coordinateSegment_apply]
  split
  · next h =>
      subst j
      exact ⟨mul_nonneg hu.1 (hp i).1,
        (mul_le_of_le_one_left (hp i).1 hu.2).trans (hp i).2⟩
  · exact hp j

/-- The same normalized segment mean-value identity works in any
coordinate-contraction-stable subset of the smoothness ball. -/
theorem coordinate_mvt_of_contraction {R : ℝ} {S : Set Parameters}
    (hS : S ⊆ ball (0 : Parameters) R)
    (hcontract : ∀ p ∈ S, ∀ i : Fin 4, ∀ u ∈ Icc (0 : ℝ) 1,
      coordinateSegment p i u ∈ S)
    {f : Parameters → ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (i : Fin 4)
    {p : Parameters} (hp : p ∈ S)
    (hz : ∀ x ∈ ball (0 : Parameters) R, x i = 0 → f x = 0) :
    ∃ q : Parameters, q ∈ S ∧
      (∀ j, j ≠ i → q j = p j) ∧
      f p = p i * direction (coordinateDirection i) f q := by
  let line : ℝ → Parameters := fun u => p + ((u-1)*p i) • coordinateDirection i
  have hcoord (u : ℝ) (j : Fin 4) :
      line u j = if j = i then u * p i else p j :=
    coordinateSegment_apply p i u j
  have hmem (u : ℝ) (hu : u ∈ Icc 0 1) : line u ∈ ball (0 : Parameters) R :=
    hS (hcontract p hp i u hu)
  have hline : Continuous line :=
    continuous_const.add (((continuous_id.sub continuous_const).mul continuous_const).smul continuous_const)
  have hcont : ContinuousOn (fun u : ℝ => f (line u)) (Icc 0 1) :=
    hf.continuousOn.comp' hline.continuousOn (fun u hu => hmem u hu)
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => f (line v))
        (p i * direction (coordinateDirection i) f (line u)) u := by
    intro u hu
    have hd := (hf.differentiableOn (by simp) (line u)
      (hmem u ⟨hu.1.le,hu.2.le⟩)).differentiableAt
      (isOpen_ball.mem_nhds (hmem u ⟨hu.1.le,hu.2.le⟩))
    have hv := ((hasDerivAt_id u).sub_const (1 : ℝ)).mul_const (p i)
    have hL : HasDerivAt line (p i • coordinateDirection i) u := by
      have hh := hv.smul_const (coordinateDirection i)
      rw [one_mul] at hh
      exact HasDerivAt.const_add p hh
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt u hL
    rw [map_smul, smul_eq_mul] at hcomp
    exact hcomp
  obtain ⟨c,hc,hM⟩ := exists_hasDerivAt_eq_slope
    (fun u : ℝ => f (line u))
    (fun u : ℝ => p i * direction (coordinateDirection i) f (line u))
    (by norm_num : (0 : ℝ) < 1) hcont hderiv
  have hleft : f (line 0) = 0 := hz _ (hmem 0 (by norm_num)) (by simp [hcoord])
  have hright : line 1 = p := by simp [line]
  rw [hleft, hright] at hM
  refine ⟨line c,hcontract p hp i c ⟨hc.1.le,hc.2.le⟩,?_,?_⟩
  · intro j hj
    simp [hcoord,hj]
  · simpa using hM.symm

/-- Apply the ordinary one-variable mean-value theorem on one coordinate
segment in the cube, while keeping every other coordinate fixed. -/
theorem coordinate_mvt {R s : ℝ} (hs : 0 < s) (hR : s < R)
    {f : Parameters → ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 R))
    (i : Fin 4) {p : Parameters} (hp : parameterCube s p) (hpi : p i = s)
    (hz : ∀ x ∈ ball (0 : Parameters) R, x i = 0 → f x = 0) :
    ∃ q : Parameters, parameterCube s q ∧
      (∀ j, j ≠ i → q j = p j) ∧
      f p = s * direction (coordinateDirection i) f q := by
  obtain ⟨q,hq,hkeep,he⟩ := coordinate_mvt_of_contraction
    (S := {x | parameterCube s x})
    (fun _ hx => cube_mem_ball hs.le hR hx)
    (fun p hp j u hu => coordinateSegment_mem_cube hp j hu)
    hf i hp hz
  rw [hpi] at he
  exact ⟨q,hq,hkeep,he⟩

/-- A coordinate segment from zero to an arbitrary signed amplitude
stays in the same open parameter ball. Its mean-value identity does
not require the amplitude to be positive or nonzero. -/
theorem signed_coordinate_mvt {R : ℝ} {f : Parameters → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (i : Fin 4)
    {p : Parameters} (hp : p ∈ ball 0 R)
    (hz : ∀ x ∈ ball (0 : Parameters) R, x i = 0 → f x = 0) :
    ∃ q : Parameters, q ∈ ball 0 R ∧
      (∀ j, j ≠ i → q j = p j) ∧
      f p = p i * direction (coordinateDirection i) f q := by
  exact coordinate_mvt_of_contraction (S := ball (0 : Parameters) R)
    (fun _ h => h) (fun p hp i u hu => coordinateSegment_mem_ball hp i hu)
    hf i hp hz

private theorem iterDirection_snoc (w : List (Fin 4)) (i : Fin 4)
    (f : Parameters → ℝ) :
    iterDirection coordinateDirection (w ++ [i]) f =
      iterDirection coordinateDirection w (direction (coordinateDirection i) f) := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [List.cons_append,iterDirection,ih]

/-- Repeated coordinate mean-value theorem, preserving a common
coordinate-contraction-stable set throughout the entire word. -/
theorem rectangle_mvt_of_contraction {R : ℝ} {S : Set Parameters}
    (hS : S ⊆ ball (0 : Parameters) R)
    (hcontract : ∀ p ∈ S, ∀ i : Fin 4, ∀ u ∈ Icc (0 : ℝ) 1,
      coordinateSegment p i u ∈ S)
    (w : List (Fin 4)) (hw : w.Nodup) {f : Parameters → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) {p : Parameters}
    (hp : p ∈ S)
    (hz : ∀ i ∈ w, ∀ x ∈ ball (0 : Parameters) R, x i = 0 → f x = 0) :
    ∃ q : Parameters, q ∈ S ∧
      f p = (w.map p).prod * iterDirection coordinateDirection w.reverse f q := by
  induction w generalizing f p with
  | nil => exact ⟨p,hp,by simp [iterDirection]⟩
  | cons i w ih =>
    have hn := List.nodup_cons.mp hw
    obtain ⟨p',hp',hkeep,hstep⟩ := coordinate_mvt_of_contraction hS hcontract hf i hp (hz i (by simp))
    have hsm := contDiffOn_direction isOpen_ball hf (coordinateDirection i)
    have hz' : ∀ j ∈ w, ∀ x ∈ ball (0 : Parameters) R, x j = 0 →
        direction (coordinateDirection i) f x = 0 := by
      intro j hj x hx hzero
      have hji : j ≠ i := by
        intro he
        exact hn.1 (he ▸ hj)
      exact direction_preserves_coordinate_zero isOpen_ball hf hji
        (hz j (by simp [hj])) hx hzero
    obtain ⟨q,hq,hEq⟩ := ih hn.2 hsm hp' hz'
    have hprod : (w.map p').prod = (w.map p).prod := by
      congr 1
      apply List.map_congr_left
      intro j hj
      apply hkeep j
      intro he
      exact hn.1 (he ▸ hj)
    refine ⟨q,hq,?_⟩
    rw [hstep,hEq,hprod,List.map_cons,List.prod_cons,List.reverse_cons,iterDirection_snoc]
    ring

/-- Repeated coordinate mean-value theorem. The coordinates in the list are
distinct; each is initially equal to the common amplitude. The reversed list
records the outermost-first convention of the mixed derivative. -/
theorem rectangle_mvt {R s : ℝ} (hs : 0 < s) (hR : s < R)
    (w : List (Fin 4)) (hw : w.Nodup) {f : Parameters → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) {p : Parameters}
    (hp : parameterCube s p) (hpw : ∀ i ∈ w, p i = s)
    (hz : ∀ i ∈ w, ∀ x ∈ ball (0 : Parameters) R, x i = 0 → f x = 0) :
    ∃ q : Parameters, parameterCube s q ∧
      f p = s ^ w.length * iterDirection coordinateDirection w.reverse f q := by
  obtain ⟨q,hq,he⟩ := rectangle_mvt_of_contraction
    (S := {x | parameterCube s x})
    (fun _ hx => cube_mem_ball hs.le hR hx)
    (fun p hp j u hu => coordinateSegment_mem_cube hp j hu)
    w hw hf hp hz
  have hprod (l : List (Fin 4)) (hl : ∀ i ∈ l, p i = s) :
      (l.map p).prod = s ^ l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, hl i (by simp),
        ih (fun j hj => hl j (by simp [hj])), List.length_cons, pow_succ']
  rw [hprod w hpw] at he
  exact ⟨q,hq,he⟩

/-- Repeated signed coordinate mean-value theorem. The product retains
the signs of the original amplitudes, with all intermediate points
in the same open parameter ball. -/
theorem signed_rectangle_mvt {R : ℝ}
    (w : List (Fin 4)) (hw : w.Nodup) {f : Parameters → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) {p : Parameters}
    (hp : p ∈ ball 0 R)
    (hz : ∀ i ∈ w, ∀ x ∈ ball (0 : Parameters) R, x i = 0 → f x = 0) :
    ∃ q : Parameters, q ∈ ball 0 R ∧
      f p = (w.map p).prod * iterDirection coordinateDirection w.reverse f q := by
  exact rectangle_mvt_of_contraction (S := ball (0 : Parameters) R)
    (fun _ h => h) (fun p hp i u hu => coordinateSegment_mem_ball hp i hu)
    w hw hf hp hz

/-- A positive fourth mixed derivative and coordinate hyperplane
vanishing give an exact local signed factorization with a positive
factor, without requiring a choice of continuous intermediate point. -/
theorem local_positive_fourth_factor {R : ℝ} (hR : 0 < R)
    {f : Parameters → ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 R))
    (hz : ∀ i : Fin 4, ∀ p ∈ ball (0 : Parameters) R, p i = 0 → f p = 0)
    (hpos : 0 < mixedDirectional fourDirections f 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ p ∈ ball (0 : Parameters) r,
      ∃ c : ℝ, 0 < c ∧ f p = (p 0 * p 1 * p 2 * p 3) * c := by
  let G := iterDirection coordinateDirection [0,1,2,3] f
  have hg : ContDiffOn ℝ ∞ G (ball (0 : Parameters) R) :=
    contDiffOn_iterDirection isOpen_ball hf coordinateDirection [0,1,2,3]
  have hzero : (0 : Parameters) ∈ ball 0 R := by simpa using hR
  have hG : ContinuousAt G 0 := hg.continuousOn.continuousAt (ball_mem_nhds _ hR)
  have hmix : mixedDirectional fourDirections f 0 = G 0 := by
    simpa only [G,fourDirections,List.map_cons,List.map_nil] using
      mixedDirectional_eq_iterDirection isOpen_ball hf coordinateDirection [0,1,2,3] hzero
  rw [hmix] at hpos
  have hev : ∀ᶠ q in 𝓝 (0 : Parameters), 0 < G q := hG (Ioi_mem_nhds hpos)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hev
  let r := min R d
  have hr : 0 < r := lt_min hR hd
  have hrR : r ≤ R := min_le_left _ _
  have hsub : ball (0 : Parameters) r ⊆ ball 0 R := ball_subset_ball hrR
  refine ⟨r,hr,hrR,?_⟩
  intro p hp
  obtain ⟨q,hq,he⟩ := signed_rectangle_mvt [3,2,1,0] (by decide)
    (hf.mono hsub) hp (fun i _ x hx hi => hz i x (hsub hx) hi)
  have hq' : q ∈ ball (0 : Parameters) d :=
    ball_subset_ball (min_le_right R d) hq
  refine ⟨G q,hball hq',?_⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at he
  rw [he]
  change _ = (p 0 * p 1 * p 2 * p 3) *
    iterDirection coordinateDirection [0,1,2,3] f q
  ring

/-- A scalar function vanishing on all four coordinate hyperplanes has
the manuscript's normalized fourth-order diagonal limit from the right. -/
theorem equalAmplitude_fourth_ratio_limit {R : ℝ} (hR : 0 < R)
    {f : Parameters → ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 R))
    (hz : ∀ i : Fin 4, ∀ p ∈ ball (0 : Parameters) R, p i = 0 → f p = 0) :
    Tendsto (fun s : ℝ => f (equalAmplitude s) / s^4) (𝓝[>] 0)
      (𝓝 (mixedDirectional fourDirections f 0)) := by
  let G := iterDirection coordinateDirection [0,1,2,3] f
  have hg : ContDiffOn ℝ ∞ G (ball (0 : Parameters) R) :=
    contDiffOn_iterDirection isOpen_ball hf coordinateDirection [0,1,2,3]
  have hzero : (0 : Parameters) ∈ ball 0 R := by simpa using hR
  have hG : ContinuousAt G 0 := hg.continuousOn.continuousAt (ball_mem_nhds _ hR)
  have hmix : mixedDirectional fourDirections f 0 = G 0 := by
    simpa only [G,fourDirections,List.map_cons,List.map_nil] using
      mixedDirectional_eq_iterDirection isOpen_ball hf coordinateDirection [0,1,2,3] hzero
  rw [hmix]
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hG ε hε
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s < min R δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hR hδ))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)),hsmall] with s hs ht
  have hs' : 0 < s := hs
  have hsR := lt_of_lt_of_le ht (min_le_left R δ)
  have hp : parameterCube s (equalAmplitude s) := fun _ => ⟨hs'.le,le_rfl⟩
  obtain ⟨q,hq,hEq⟩ := rectangle_mvt hs' hsR [3,2,1,0] (by decide) hf hp
    (fun _ _ => rfl) (fun i _ => hz i)
  have he : f (equalAmplitude s) = s^4 * G q := by
    simpa only [G,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.length_cons,List.length_nil] using hEq
  have hratio : f (equalAmplitude s) / s^4 = G q :=
    (div_eq_iff (pow_ne_zero 4 (ne_of_gt hs'))).2 (by rw [he]; ring)
  rw [hratio]
  apply hclose
  rw [dist_zero_right]
  exact lt_of_le_of_lt (cube_norm_le hs'.le hq) (lt_of_lt_of_le ht (min_le_right R δ))

/-- The actual grade-four coordinate of the concrete radial family. -/
abbrev paperGradeFour (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) : Parameters → ℝ :=
  diagonalCoordinate n hm k (firstFourBlade (n+1) hm)

theorem paperGradeFour_mixed (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    mixedDirectional fourDirections (paperGradeFour n hm k) 0 =
      mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
        (localizedBumpFamilies n hm) k :=
  (mixedCoefficient_eq_fourth_diagonal n hm k).symm

/-- An unconditional consequence of the proved fourth-variation limit:
all sufficiently narrow formal caps have positive actual mixed coefficient. -/
theorem eventually_positive_actual_mixedCoefficient (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ k : ℕ in atTop, 0 < mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k :=
  (ExistingDependencies.fourthVariation_capLimit n hm)
    (Ioi_mem_nhds (GeneralDimension.normalizedCenterCoefficient_pos hm
      (sphereMeasure_real_univ_pos (Nat.succ_pos n))))

/-- Exact dimension-four limit of the genuine mixed derivative, not a
conditional cap-integral calculation. -/
theorem actual_mixedCoefficient_limit_four :
    Tendsto (mixedCoefficient (ExistingLibrary.successorKernelAPI 3 (by decide))
      (localizedBumpFamilies 3 (by decide))) atTop
      (𝓝 (27 * Real.sqrt 22 / (500 * (2 * Real.pi^2)^5))) := by
  rw [← normalizedCenterCoefficient_actualSphere_four]
  exact ExistingDependencies.fourthVariation_capLimit 3 (by decide)

/-- The actual equal-amplitude asymptotic, conditional only on the
coordinate-hyperplane vanishing supplied by the paper's reflection argument. -/
theorem actual_equalAmplitude_ratio_limit (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (hz : ∀ i : Fin 4, ∀ p ∈ admissibleParameters (n+1) hm k,
      p i = 0 → paperGradeFour n hm k p = 0) :
    Tendsto (fun s : ℝ => paperGradeFour n hm k (equalAmplitude s) / s^4)
      (𝓝[>] 0)
      (𝓝 (mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
        (localizedBumpFamilies n hm) k)) := by
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp (admissibleParameters_isOpen (n+1) hm k)
    0 (zero_mem_admissibleParameters (n+1) hm k)
  have hf := (diagonalCoordinate_smooth n hm k (firstFourBlade (n+1) hm)).mono hsub
  have h := equalAmplitude_fourth_ratio_limit hR hf (fun i p hp hi => hz i p (hsub hp) hi)
  rwa [paperGradeFour_mixed n hm k] at h

/-- Positive actual grade-four coordinate for all sufficiently small positive
equal amplitudes, once coordinate-hyperplane vanishing has been proved. -/
theorem eventually_positive_equalAmplitude_of_coordinate_zero (n : ℕ) (hm : 4 ≤ n+1)
    (hz : ∀ k (i : Fin 4), ∀ p ∈ admissibleParameters (n+1) hm k,
      p i = 0 → paperGradeFour n hm k p = 0) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < paperGradeFour n hm k (equalAmplitude s) := by
  filter_upwards [eventually_positive_actual_mixedCoefficient n hm] with k hk
  have h := (actual_equalAmplitude_ratio_limit n hm k (hz k)) (Ioi_mem_nhds hk)
  filter_upwards [h,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with s hs hp
  exact (div_pos_iff_of_pos_right (pow_pos hp 4)).mp hs

/-- Even without reflection covariance, the positive mixed coefficient
gives an actual nonzero grade-four value in arbitrarily small admissible
parameter balls, for every sufficiently narrow formal cap. -/
theorem arbitrarily_small_gradeFour_witness (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ k : ℕ in atTop, ∀ ε > (0 : ℝ), ∃ p : Parameters,
      p ∈ ball 0 ε ∧ p ∈ admissibleParameters (n+1) hm k ∧
        paperGradeFour n hm k p ≠ 0 := by
  filter_upwards [eventually_positive_actual_mixedCoefficient n hm] with k hk
  intro ε hε
  have hU : IsOpen (ball (0 : Parameters) ε ∩ admissibleParameters (n+1) hm k) :=
    isOpen_ball.inter (admissibleParameters_isOpen (n+1) hm k)
  have h0 : (0 : Parameters) ∈ ball 0 ε ∩ admissibleParameters (n+1) hm k :=
    ⟨by simpa using hε,zero_mem_admissibleParameters (n+1) hm k⟩
  have hmix : mixedDirectional fourDirections (paperGradeFour n hm k) 0 ≠ 0 := by
    rw [paperGradeFour_mixed]
    exact ne_of_gt hk
  obtain ⟨p,hp,hne⟩ := exists_ne_zero_of_mixedDirectional_ne_zero hU h0 fourDirections hmix
  exact ⟨p,hp.1,hp.2,hne⟩

end CliffordAnalysis.SzegoDiagonals.ExistingPaperEqualAmplitude

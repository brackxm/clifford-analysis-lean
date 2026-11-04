/-
Copyright (c) 2023 Geoffrey Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Irving, Michael Brackx
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Means over circles: the measure theory behind `ray`'s subharmonic functions

Vendored from Geoffrey Irving's `ray` (<https://github.com/girving/ray>, commit `53f1708`,
Apache 2.0): `Ray/Misc/Measure.lean`, with `circleMap_Ioc` from `Ray/Misc/Complex.lean` and
`UniformCauchySeqOn.bounded` from `Ray/Misc/Topology.lean`.  Only the declarations that
`ClassicalAnalysis/Subharmonic/Basic.lean` and `ClassicalAnalysis/Subharmonic/Hartogs.lean` use are
ported; the proofs are `ray`'s, adapted to this repository's conventions and moved into the
namespace `ClassicalAnalysis`.

* `itau = (0, 2π]`, the parameter interval of a circle, and `NiceVolume`, a set of finite positive
  measure, with `NiceVolume.itau`.
* `ContinuousOn.integrableOn_sphere`: a function continuous on a closed disc is integrable on its
  boundary circle, parametrised by `itau`.
* `Average.add`, `Average.sub`, `average_linear_comm`, `average_congr_on`: averages are linear.
* `mean_squeeze`: a continuous function bounded by `b` with mean at least `b` is `b` everywhere,
  on a set each of whose points is near positive measure (`LocalVolumeSet`).
* `ContinuousOn.intervalIntegral`: parametric interval integrals of jointly continuous functions
  are continuous.
* `circleMap_Ioc`: every point of a circle is `circleMap c r t` for some `t ∈ (0, 2π]`.
-/

@[expose] public section

noncomputable section

open Filter (atTop Tendsto)
open Function (uncurry)
open MeasureTheory
open Metric (ball closedBall sphere)
open Set (Ioc Icc)
open scoped Real ENNReal Topology

namespace ClassicalAnalysis

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {V : Type} [NormedAddCommGroup V]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {X : Type} [MeasureSpace X] [MetricSpace X] [BorelSpace X]
variable {M : Type} [MeasureSpace M]

/-- Removing a point does not change a set measure-wise, when there are no atoms. -/
theorem ae_minus_point [MeasureTheory.NullSingletonClass (volume : Measure M)] {s : Set M} {x : M} :
    s =ᵐ[volume] (s \ {x} : Set M) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton x)] with y h
  simp [h]

/-- `ray`'s `UniformCauchySeqOn.bounded`: a uniformly Cauchy sequence of continuous functions on a
compact set is uniformly bounded. -/
theorem UniformCauchySeqOn.bounded {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y]
    {f : ℕ → X → Y} {s : Set X} (u : UniformCauchySeqOn f atTop s)
    (fc : ∀ n, ContinuousOn (f n) s) (sc : IsCompact s) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n x, x ∈ s → ‖f n x‖ ≤ b := by
  generalize hc : (fun n ↦ Classical.choose ((sc.bddAbove_image (fc n).norm).exists_ge 0)) = c
  have cs : ∀ n, 0 ≤ c n ∧ ∀ x, x ∈ s → ‖f n x‖ ≤ c n := fun n ↦ by
    simpa only [← hc, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using
      Classical.choose_spec ((sc.bddAbove_image (fc n).norm).exists_ge 0)
  rw [Metric.uniformCauchySeqOn_iff] at u
  rcases u 1 (by norm_num) with ⟨N, H⟩; clear u
  generalize hbs : Finset.image c (Finset.range (N + 1)) = bs
  have c0 : c 0 ∈ bs := by simp [← hbs]; exists 0; simp
  generalize hb : 1 + bs.max' ⟨_, c0⟩ = b
  exists b; constructor
  · rw [← hb]; exact add_nonneg (by norm_num) (_root_.trans (cs 0).1 (Finset.le_max' _ _ c0))
  · intro n x xs
    by_cases nN : n ≤ N
    · have cn : c n ∈ bs := by simp [← hbs]; exists n
      exact _root_.trans ((cs n).2 x xs) (_root_.trans (Finset.le_max' _ _ cn)
        (by simp only [le_add_iff_nonneg_left, zero_le_one, ← hb]))
    · simp at nN
      specialize H N le_rfl n nN.le x xs
      have cN : c N ∈ bs := by simp [← hbs]; exists N
      have bN := _root_.trans ((cs N).2 x xs) (Finset.le_max' _ _ cN)
      rw [dist_eq_norm] at H
      calc ‖f n x‖ = ‖f N x - (f N x - f n x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖f N x‖ + ‖f N x - f n x‖ := norm_sub_le _ _
        _ ≤ bs.max' _ + 1 := add_le_add bN H.le
        _ = 1 + bs.max' ⟨_, c0⟩ := by rw [add_comm]
        _ = b := by simp only [hb]

/-- `ray`'s `NiceVolume`: a measurable set of finite, positive measure, so that multiplication
and division by its measure are invertible operations. -/
structure NiceVolume (s : Set M) : Prop where
  measurable : MeasurableSet s
  finite : volume s < ∞
  pos : volume s > 0

theorem NiceVolume.ne_zero {s : Set M} (sn : NiceVolume s) : volume s ≠ 0 := sn.pos.ne'

theorem NiceVolume.ne_top {s : Set M} (sn : NiceVolume s) : volume s ≠ ⊤ := sn.finite.ne

theorem NiceVolume.real_pos {s : Set M} (sn : NiceVolume s) : 0 < volume.real s :=
  ENNReal.toReal_pos_iff.mpr ⟨sn.pos, sn.finite⟩

/-- Uniform limits of continuous functions and integrals over a compact set commute. -/
theorem TendstoUniformlyOn.integral_tendsto {f : ℕ → X → G} {g : X → G} {s : Set X}
    [SecondCountableTopology G] [IsLocallyFiniteMeasure (volume : Measure X)]
    (u : TendstoUniformlyOn f g atTop s)
    (fc : ∀ n, ContinuousOn (f n) s) (sc : IsCompact s) :
    Tendsto (fun n ↦ ∫ x in s, f n x) atTop (nhds (∫ x in s, g x)) := by
  rcases UniformCauchySeqOn.bounded u.uniformCauchySeqOn fc sc with ⟨b, _, bh⟩
  apply tendsto_integral_of_dominated_convergence (F := f) (f := g) (fun _ ↦ b)
  · intro n; exact (fc n).aestronglyMeasurable sc.measurableSet
  · exact continuousOn_const.integrableOn_compact sc
  · intro n; specialize bh n; rw [ae_restrict_iff' sc.measurableSet]
    exact ae_of_all _ bh
  · rw [ae_restrict_iff' sc.measurableSet]; apply ae_of_all; intro x xs; exact u.tendsto_at xs

/-- `ray`'s `itau`: the parameter interval `(0, 2π]` of a circle. -/
def itau : Set ℝ := Ioc 0 (2 * π)

theorem itau_volume : volume itau = ENNReal.ofReal (2 * π) := by
  simp only [itau, Real.volume_Ioc, sub_zero]

theorem itau_real_volume : volume.real itau = 2 * π := by
  simp only [Measure.real, itau_volume, ENNReal.toReal_ofReal Real.two_pi_pos.le]

theorem NiceVolume.itau : NiceVolume itau :=
  { measurable := by simp only [ClassicalAnalysis.itau, measurableSet_Ioc]
    finite := by simp only [itau_volume, ENNReal.ofReal_lt_top]
    pos := by simp only [itau_volume, gt_iff_lt, ENNReal.ofReal_pos, zero_lt_two,
      mul_pos_iff_of_pos_left, Real.pi_pos] }

theorem measurableSet_itau : MeasurableSet itau := by
  simp only [itau, measurableSet_Ioc]

/-- Continuous functions on a closed disc are integrable on its boundary circle. -/
theorem ContinuousOn.integrableOn_sphere {f : ℂ → V} {c : ℂ} {r : ℝ}
    (fc : ContinuousOn f (closedBall c r)) (rp : 0 < r) :
    IntegrableOn (fun t ↦ f (circleMap c r t)) itau := by
  apply Continuous.integrableOn_Ioc; apply fc.comp_continuous (continuous_circleMap _ _)
  intro t; simp only [Metric.mem_closedBall, Complex.dist_eq, circleMap_sub_center,
    norm_circleMap_zero, abs_of_pos rp, le_refl]

/-- Continuous functions are integrable on `closedBall`. -/
theorem ContinuousOn.integrableOn_closedBall {f : ℂ → V} {c : ℂ} {r : ℝ}
    (fc : ContinuousOn f (closedBall c r)) : IntegrableOn f (closedBall c r) :=
  fc.integrableOn_compact (isCompact_closedBall _ _)

/-- Averages add. -/
theorem Average.add {f g : M → G} {s : Set M} (fi : IntegrableOn f s)
    (gi : IntegrableOn g s) :
    ⨍ z in s, f z + g z = (⨍ z in s, f z) + ⨍ z in s, g z := by
  simp_rw [average_eq, integral_add fi gi, smul_add]

/-- Averages subtract. -/
theorem Average.sub {f g : M → G} {s : Set M} (fi : IntegrableOn f s)
    (gi : IntegrableOn g s) :
    ⨍ z in s, f z - g z = (⨍ z in s, f z) - ⨍ z in s, g z := by
  simp_rw [average_eq, integral_sub fi gi, smul_sub]

/-- Averages commute with continuous linear maps. -/
theorem average_linear_comm [CompleteSpace G] {f : M → G} {s : Set M}
    (fi : IntegrableOn f s) (g : G →L[ℝ] F) : ⨍ x in s, g (f x) = g (⨍ x in s, f x) := by
  simp only [average_eq, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter, map_smul]
  apply congr_arg₂ _ rfl
  exact ContinuousLinearMap.integral_comp_comm _ fi

/-- Averages on a set depend only on the almost-everywhere values within the set. -/
theorem average_congr_on {f g : M → G} {s : Set M} (sn : NiceVolume s)
    (h : ∀ᵐ x, x ∈ s → f x = g x) : ⨍ x in s, f x = ⨍ x in s, g x := by
  simp only [← ae_restrict_iff' sn.measurable] at h; exact average_congr h

/-- `ray`'s `LocalVolumeSet`: every point of `s` is near positive measure in `s`. -/
def LocalVolumeSet (s : Set X) :=
  ∀ x r, x ∈ s → 0 < r → 0 < volume (s ∩ ball x r)

/-- Sets in the closure of their interior have local volume. -/
theorem LocalVolume.closure_interior {M : Type} [MetricSpace M] [MeasureSpace M]
    (s : Set M) (bp : ∀ (x : M) (r), r > 0 → volume (ball x r) > 0)
    (ci : s ⊆ closure (interior s)) : LocalVolumeSet s := by
  intro x r xs rp
  have xci := ci xs
  rcases Metric.mem_closure_iff.mp xci r rp with ⟨y, ys, xy⟩
  rcases Metric.isOpen_iff.mp isOpen_interior y ys with ⟨e, ep, ye⟩
  set t := min e (r - dist x y)
  have es : ball y t ⊆ s ∩ ball x r := by
    simp only [Set.subset_inter_iff]; constructor
    · exact _root_.trans (Metric.ball_subset_ball (by bound)) (_root_.trans ye interior_subset)
    · apply Metric.ball_subset_ball'
      trans r - dist x y + dist y x
      · bound
      · simp [dist_comm]
  exact lt_of_lt_of_le (bp y t (by bound)) (measure_mono es)

/-- `Ioc` has local volume. -/
theorem LocalVolume.Ioc {a b : ℝ} : LocalVolumeSet (Set.Ioc a b) := by
  apply LocalVolume.closure_interior
  · intro x r rp
    simp only [Real.volume_ball, gt_iff_lt, ENNReal.ofReal_pos]
    bound
  · by_cases ab : a = b; · simp only [ab, Set.Ioc_self, Set.empty_subset]
    simp only [interior_Ioc, closure_Ioo ab, Set.Ioc_subset_Icc_self]

/-- `itau` has local volume. -/
theorem LocalVolume.itau : LocalVolumeSet itau := LocalVolume.Ioc

/-- If a mean is at least `b` and each value is at most `b`, then each value is exactly `b`. -/
theorem mean_squeeze {f : X → ℝ} {s : Set X} {b : ℝ} (sn : NiceVolume s)
    (lv : LocalVolumeSet s) (fc : ContinuousOn f s) (fi : IntegrableOn f s)
    (lo : b ≤ ⨍ x in s, f x) (hi : ∀ x, x ∈ s → f x ≤ b) : ∀ x, x ∈ s → f x = b := by
  contrapose lo; rw [average_eq]
  simp only [smul_eq_mul, not_le]
  simp only [not_forall] at lo
  rcases lo with ⟨x, xs, fx'⟩
  have fx := lt_of_le_of_ne (hi x xs) fx'; clear fx'
  rcases Metric.continuousOn_iff.mp fc x xs ((b - f x) / 2) (by linarith) with ⟨e, ep, he⟩
  have vtp' := lv x e xs ep
  generalize ht : s ∩ ball x e = t; rw [ht] at vtp'
  have ts : t ⊆ s := by rw [← ht]; exact Set.inter_subset_left
  have tf : volume t < ⊤ := lt_of_le_of_lt (measure_mono ts) sn.finite
  have tm : MeasurableSet t := by
    rw [← ht]; exact MeasurableSet.inter sn.measurable measurableSet_ball
  have sc : s \ t ∪ t = s := Set.sdiff_union_of_subset ts
  nth_rw 2 [← sc]
  rw [setIntegral_union]
  · simp only [MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter]
    set m := (b + f x) / 2
    set vs := volume.real s
    set vt := volume.real t
    have vsp : vs > 0 := sn.real_pos
    have vtp : vt > 0 := ENNReal.toReal_pos (vtp'.ne') (lt_top_iff_ne_top.mp tf)
    rw [inv_mul_lt_iff₀' vsp]
    have mb : m < b := by
      calc (b + f x) / 2
        _ < (b + b) / 2 := (div_lt_div_iff_of_pos_right (by norm_num)).mpr (by bound)
        _ = b := by ring
    have i0 : ∫ x in s \ t, f x ≤ (vs - vt) * b := by
      have df : volume (s \ t) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) sn.finite
      have dm : MeasurableSet (s \ t) := MeasurableSet.diff sn.measurable tm
      have fb := setIntegral_mono_on (μ := volume) (f := f) (g := fun _ ↦ b) (s := s \ t)
        (fi.mono Set.sdiff_subset (le_refl _)) (integrableOn_const df.ne_top) dm ?_
      · simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
          MeasureTheory.measureReal_sdiff ts tm sn.ne_top, smul_eq_mul] at fb
        exact fb
      · intro y yd; simp at yd; exact hi y yd.left
    have i1 : ∫ x in t, f x ≤ vt * m := by
      have fm := setIntegral_mono_on (μ := volume) (f := f) (g := fun _ ↦ m) (s := t)
        (fi.mono ts (le_refl _)) (integrableOn_const tf.ne_top) tm ?_
      · simp at fm; exact fm
      · intro y yt
        rw [← ht] at yt; simp at yt
        specialize he y yt.left yt.right
        simp [Real.dist_eq] at he
        calc f y
          _ = f x + (f y - f x) := by ring
          _ ≤ f x + |f y - f x| := by bound
          _ ≤ f x + (b - f x) / 2 := by bound
          _ = (b + f x) / 2 := by ring
    calc (∫ x : X in s \ t, f x) + ∫ x : X in t, f x
      _ ≤ (vs - vt) * b + vt * m := by bound
      _ = vs * b - vt * (b - m) := by ring
      _ < vs * b - 0 := (sub_lt_sub_left (by bound) _)
      _ = b * vs := by ring
  · rw [disjoint_comm]; exact Set.disjoint_sdiff_right
  · exact tm
  · exact fi.mono Set.sdiff_subset (le_refl _)
  · exact fi.mono ts (le_refl _)

/-- Interval integrals of a jointly continuous function depend continuously on the parameter. -/
theorem ContinuousOn.intervalIntegral {M : Type} [TopologicalSpace M]
    [FirstCountableTopology M] {f : M → ℝ → G} {s : Set M} {a b : ℝ}
    (fc : ContinuousOn (uncurry f) (s ×ˢ Icc a b)) (sc : IsCompact s) (ab : a ≤ b) :
    ContinuousOn (fun x ↦ ∫ t in a..b, f x t) s := by
  rcases ((sc.prod isCompact_Icc).bddAbove_image fc.norm).exists_ge 0 with ⟨c, _, fb⟩
  simp only [Set.forall_mem_image] at fb
  simp only [Set.forall_prod_set, uncurry] at fb
  have e : ∀ x t, f x t = (uncurry f) (x, t) := by
    simp only [Function.uncurry_apply_pair, forall_const, imp_true_iff]
  intro x xs
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ c)
  · apply eventually_nhdsWithin_of_forall; intro y ys
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    rw [Set.uIoc_of_le ab, (by rfl : f y = fun x ↦ f y x)]; simp_rw [e]; apply fc.comp
    · apply Continuous.continuousOn; exact Continuous.prodMk_right y
    · intro t ts; exact Set.mk_mem_prod ys (Set.Ioc_subset_Icc_self ts)
  · apply eventually_nhdsWithin_of_forall; intro y ys; rw [Set.uIoc_of_le ab]
    apply ae_of_all; intro t ts; apply fb _ ys _ (Set.Ioc_subset_Icc_self ts)
  · exact intervalIntegrable_const
  · apply ae_of_all; intro t ts; simp_rw [e]; apply fc.comp
    · apply Continuous.continuousOn; exact Continuous.prodMk_left t
    · rw [Set.uIoc_of_le ab] at ts
      intro y ys; exact Set.mk_mem_prod ys (Set.Ioc_subset_Icc_self ts)
    · assumption

/-- Lower integrals over a measurable set are monotone in the integrand on that set. -/
theorem set_lintegral_mono_aEMeasurable {s : Set M} {f g : M → ENNReal}
    (sm : MeasurableSet s) (fg : ∀ x, x ∈ s → f x ≤ g x) : ∫⁻ x in s, f x ≤ ∫⁻ x in s, g x := by
  apply lintegral_mono_ae; rw [ae_restrict_iff' sm]; exact ae_of_all _ fg

/-- Every point of a circle is `circleMap c r t` for some `t ∈ (0, 2π]`. -/
theorem circleMap_Ioc {c z : ℂ} {r : ℝ} (zs : z ∈ sphere c r) :
    ∃ t, t ∈ Ioc 0 (2 * π) ∧ z = circleMap c r t := by
  by_cases rp : r < 0
  · simp only [Metric.sphere_eq_empty_of_neg rp, Set.mem_empty_iff_false] at zs
  simp only [not_lt] at rp
  rw [← abs_of_nonneg rp, ← range_circleMap, Set.mem_range] at zs
  rcases zs with ⟨t, ht⟩
  generalize ha : 2 * π = a
  have ap : a > 0 := by rw [← ha]; bound
  generalize hs : t + a - a * ⌈t / a⌉ = s
  use s; constructor
  · simp only [Set.mem_Ioc, sub_pos, tsub_le_iff_right, ← hs]
    constructor
    · calc a * ⌈t / a⌉
        _ < a * (t / a + 1) := by bound
        _ = a / a * t + a := by ring
        _ = t + a := by field_simp [ap.ne']
    · calc a + a * ⌈t / a⌉
        _ ≥ a + a * (t / a) := by bound
        _ = a / a * t + a := by ring
        _ = t + a := by field_simp [ap.ne']
  · simp only [← ht, circleMap, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast, add_right_inj, mul_eq_mul_left_iff, Complex.ofReal_eq_zero, ← hs]
    rw [mul_sub_right_distrib, right_distrib, Complex.exp_sub, Complex.exp_add]
    rw [mul_comm _ (⌈_⌉ : ℂ), mul_assoc, Complex.exp_int_mul, ← ha]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one,
      one_zpow, div_one, true_or]

end ClassicalAnalysis

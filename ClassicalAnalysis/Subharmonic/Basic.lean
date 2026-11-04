/-
Copyright (c) 2023 Geoffrey Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Irving, Michael Brackx
-/
module

public import ClassicalAnalysis.Subharmonic.FubiniBall
public import ClassicalAnalysis.Subharmonic.MaxLog
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Subharmonic and harmonic functions of one complex variable

Vendored from Geoffrey Irving's `ray` (<https://github.com/girving/ray>, commit `53f1708`,
Apache 2.0): the first part of `Ray/Hartogs/Subharmonic.lean`, up to `SubharmonicOn.submean_disk`.
The definitions are `ray`'s verbatim and the proofs are `ray`'s, moved into the namespace
`ClassicalAnalysis`; the last section adds two results that are not in `ray`.

`ray` works with real-valued functions, not with values in `[−∞, ∞)`, and asks continuity where
the usual definition asks upper semicontinuity.  For `f` analytic, `log ‖f‖` is replaced by
`maxLog b ‖f‖ = max b (log ‖f‖)`, which is finite.

* `HarmonicOn f s`: `f : ℂ → E` is continuous on `s` and equal to its mean over every circle
  bounding a closed disc in `s`.
* `SubharmonicOn f s`: `f : ℂ → ℝ` is continuous on `s` and at most its means over small circles
  about each point of `interior s`.
* `SubharmonicOn.mono`, `SubharmonicOn.add`, `SubharmonicOn.const_mul` (for `a ≥ 0`),
  `HarmonicOn.subharmonicOn`, `HarmonicOn.neg`; analytic functions are harmonic
  (`AnalyticOnNhd.harmonicOn`), and `maxLog b ‖f‖` is subharmonic for `f : ℂ → ℂ` analytic
  (`AnalyticOnNhd.maxLogAbsSubharmonicOn`).
* `SubharmonicOn.maximum_principle`: on a compact set, a subharmonic function attains its maximum
  on the frontier.
* Continuous functions on a circle extend to harmonic functions on the disc
  (`continuous_to_harmonic_real`), through Fourier series and the maximum principle; hence the
  submean property holds on every disc in the set (`SubharmonicOn.submean`,
  `subharmonicOn_iff_submean`), and for disc averages (`SubharmonicOn.submean_disk`).
* Not in `ray`: `SubharmonicOn.maximum_principle_frontier`, the maximum principle on an open set
  `D` with compact closure, for `f` continuous on `closure D` and subharmonic on `D` only; and
  `SubharmonicOn.comp_affine`, invariance under `z ↦ a + r z`, `r ≠ 0`.
-/

@[expose] public section

noncomputable section

open Complex (exp I log)
open Filter (Tendsto liminf limsup atTop)
open Function (uncurry)
open MeasureTheory
open Metric (ball closedBall sphere)
open Set (Ioc Icc univ)
open scoped Real NNReal ENNReal Topology ComplexConjugate

namespace ClassicalAnalysis

variable {S : Type} [_root_.RCLike S] [SMulCommClass ℝ S S]
variable {T : Type} [_root_.RCLike T] [SMulCommClass ℝ T T]
variable {E : Type} [NormedAddCommGroup E] [CompleteSpace E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- `f : ℂ → E` is harmonic if it is continuous and equal to means on circles.
    We require the mean property for large circles because it is easy to prove
    for the cases we need, and will be needed for the large submean theorem
    for subharmonic functions. -/
structure HarmonicOn (f : ℂ → E) (s : Set ℂ) : Prop where
  /-- `f` is continuous throughout `s` -/
  cont : ContinuousOn f s
  /-- If a circle bounds a disk contained in `s`, the circle mean is equal to the center value. -/
  mean : ∀ (c : ℂ) (r : ℝ), r > 0 → closedBall c r ⊆ s → f c = ⨍ t in itau, f (circleMap c r t)

/-- `f : ℂ → ℝ` is subharmonic if it is upper semicontinuous and is below means on small disks.
    We require the submean property only locally in the definition (for sufficiently small circles
    in the interior of `s`), but prove the global version below.

    Out of laziness, we assume continuity as well for now.  Ideally we'd allow `-∞` as values, but
    using `ereal` instead of `ℝ` adds many annoying technicalities. -/
structure SubharmonicOn (f : ℂ → ℝ) (s : Set ℂ) : Prop where
  /-- The usual definition requires upper semicontinuity; we use continuity out of laziness. -/
  cont : ContinuousOn f s
  /-- Near each `c ∈ interior s`, for sufficiently small radii, `f c ≤` the circle mean of `f` -/
  submean' : ∀ c, c ∈ interior s → ∃ r, 0 < r ∧
    ∀ s, 0 < s → s < r → f c ≤ ⨍ t in itau, f (circleMap c s t)

/-- Subharmonic functions are subharmonic on smaller sets -/
theorem SubharmonicOn.mono {f : ℂ → ℝ} {s t : Set ℂ} (fs : SubharmonicOn f s) (ts : t ⊆ s) :
    SubharmonicOn f t :=
  { cont := fs.cont.mono ts
    submean' := fun c cs ↦ fs.submean' c (interior_mono ts cs) }

/-- Convex functions of harmonic functions are subharmonic -/
theorem HarmonicOn.convex {f : ℂ → E} {s : Set ℂ} {g : E → ℝ} (fh : HarmonicOn f s)
    (c : Continuous g) (gc : ConvexOn ℝ Set.univ g) : SubharmonicOn (fun z ↦ g (f z)) s :=
  { cont := c.comp_continuousOn fh.cont
    submean' := by
      intro z zs
      rcases Metric.isOpen_iff.mp isOpen_interior z zs with ⟨r, rp, rh⟩
      exists r, rp; intro t tp tr
      have cs : closedBall z t ⊆ s :=
        _root_.trans (Metric.closedBall_subset_ball tr) (_root_.trans rh interior_subset)
      simp only [fh.mean z t tp cs]
      have n := NiceVolume.itau
      apply ConvexOn.map_set_average_le gc c.continuousOn isClosed_univ n.ne_zero n.ne_top
      simp only [Set.mem_univ, Filter.eventually_true]
      exact ContinuousOn.integrableOn_sphere (fh.cont.mono cs) tp
      exact ContinuousOn.integrableOn_sphere ((c.comp_continuousOn fh.cont).mono cs) tp }

/-- Harmonic functions are subharmonic -/
theorem HarmonicOn.subharmonicOn {f : ℂ → ℝ} {s : Set ℂ} (h : HarmonicOn f s) :
    SubharmonicOn (fun z ↦ f z) s := by
  have e : (fun z ↦ f z) = fun z ↦ (fun x ↦ x) (f z) := rfl
  rw [e]; exact h.convex continuous_id (convexOn_id convex_univ)

/-- Norms of harmonic functions are subharmonic -/
theorem HarmonicOn.norm {f : ℂ → E} {s : Set ℂ} (h : HarmonicOn f s) :
    SubharmonicOn (fun z ↦ ‖f z‖) s :=
  h.convex continuous_norm (convexOn_norm convex_univ)

/-- `SubharmonicOn` depends only on values in `s` (`→` version) -/
theorem SubharmonicOn.congr {f g : ℂ → ℝ} {s : Set ℂ} (fs : SubharmonicOn f s)
    (h : Set.EqOn g f s) : SubharmonicOn g s :=
  { cont := fs.cont.congr h
    submean' := by
      intro c cs
      rcases Metric.isOpen_iff.mp isOpen_interior c cs with ⟨r0, r0p, r0s⟩
      rcases fs.submean' c cs with ⟨r1, r1p, sm⟩
      have r01p : min r0 r1 > 0 := by bound
      exists min r0 r1, r01p
      intro t tp tr
      specialize sm t tp (lt_of_lt_of_le tr (by bound))
      have hs : (fun u ↦ f (circleMap c t u)) =ᵐ[volume.restrict itau]
          fun u ↦ g (circleMap c t u) := by
        rw [Filter.EventuallyEq]; rw [ae_restrict_iff' measurableSet_itau]
        apply Filter.Eventually.of_forall
        intro u _; apply h.symm
        apply _root_.trans r0s interior_subset
        simp only [Metric.mem_ball, Complex.dist_eq, circleMap_sub_center, norm_circleMap_zero,
          abs_of_pos tp]
        exact lt_of_lt_of_le tr (by bound)
      rw [average_eq] at sm ⊢
      rwa [← h.symm (interior_subset cs), ← integral_congr_ae hs] }

/-- `SubharmonicOn` depends only on values in `s` (`↔` version) -/
theorem subharmonicOn_congr {f g : ℂ → ℝ} {s : Set ℂ} (h : Set.EqOn f g s) :
    SubharmonicOn f s ↔ SubharmonicOn g s :=
  ⟨fun fs ↦ fs.congr h.symm, fun gs ↦ gs.congr h⟩

/-- Constants are harmonic -/
theorem HarmonicOn.const (a : E) {s : Set ℂ} : HarmonicOn (fun _ ↦ a) s :=
  { cont := continuousOn_const
    mean := by
      intro c r _ _
      rw [average_eq]
      simp [← smul_assoc, smul_eq_mul]
      field_simp [NiceVolume.itau.real_pos.ne']
      simp }

/-- Differences are harmonic -/
theorem HarmonicOn.sub {f g : ℂ → F} {s : Set ℂ} (fh : HarmonicOn f s)
    (gh : HarmonicOn g s) : HarmonicOn (f - g) s :=
  { cont := ContinuousOn.sub fh.cont gh.cont
    mean := by
      intro c r rp cs; simp [fh.mean c r rp cs, gh.mean c r rp cs]
      rw [Average.sub (ContinuousOn.integrableOn_sphere (fh.cont.mono cs) rp)
        (ContinuousOn.integrableOn_sphere (gh.cont.mono cs) rp)] }

/-- Subharmonic functions add (note that they don't subtract) -/
theorem SubharmonicOn.add {f g : ℂ → ℝ} {s : Set ℂ} (fs : SubharmonicOn f s)
    (gs : SubharmonicOn g s) : SubharmonicOn (fun z ↦ f z + g z) s :=
  { cont := fs.cont.add gs.cont
    submean' := by
      intro c cs
      rcases fs.submean' c cs with ⟨r0, r0p, r0m⟩
      rcases gs.submean' c cs with ⟨r1, r1p, r1m⟩
      rcases Metric.isOpen_iff.mp isOpen_interior c cs with ⟨r2, r2p, r2s⟩
      set r := min r0 (min r1 r2)
      have rr1 : r ≤ r1 := le_trans (min_le_right _ _) (by bound)
      have rr2 : r ≤ r2 := le_trans (min_le_right _ _) (by bound)
      use r; use by bound
      intro u up ur
      have us : closedBall c u ⊆ s :=
        _root_.trans (Metric.closedBall_subset_ball (lt_of_lt_of_le ur (by bound)))
          (_root_.trans r2s interior_subset)
      rw [Average.add (ContinuousOn.integrableOn_sphere (fs.cont.mono us) up)
          (ContinuousOn.integrableOn_sphere (gs.cont.mono us) up)]
      have m0 := r0m u up (lt_of_lt_of_le ur (by bound))
      have m1 := r1m u up (lt_of_lt_of_le ur (by bound))
      exact add_le_add m0 m1 }

/-- Negations are harmonic -/
theorem HarmonicOn.neg {f : ℂ → E} {s : Set ℂ} (fh : HarmonicOn f s) :
    HarmonicOn (-f) s := by
  have nh := HarmonicOn.sub (HarmonicOn.const (0 : E)) fh
  have e : (fun _ : ℂ ↦ (0 : E)) - f = -f := by ext; simp
  rwa [← e]

/-- Additions are harmonic -/
theorem HarmonicOn.add {f g : ℂ → E} {s : Set ℂ} (fh : HarmonicOn f s)
    (gh : HarmonicOn g s) : HarmonicOn (f + g) s := by
  have e : f + g = f - -g := by ext; simp
  rw [e]; exact fh.sub gh.neg

/-- Scalar multiples are harmonic -/
theorem HarmonicOn.const_mul {f : ℂ → S} {s : Set ℂ} (fh : HarmonicOn f s) (a : S) :
    HarmonicOn (fun z ↦ a * f z) s :=
  { cont := ContinuousOn.mul continuousOn_const fh.cont
    mean := by
      intro c r rp cs; rw [average_eq]
      simp_rw [← smul_eq_mul, integral_smul, smul_comm _ a, ← average_eq, ← fh.mean c r rp cs] }

/-- Nonnegative scalar multiples are subharmonic -/
theorem SubharmonicOn.const_mul {f : ℂ → ℝ} {s : Set ℂ} {a : ℝ} (fs : SubharmonicOn f s)
    (ap : 0 ≤ a) : SubharmonicOn (fun z ↦ a * f z) s :=
  { cont := ContinuousOn.mul continuousOn_const fs.cont
    submean' := by
      intro c cs; rcases fs.submean' c cs with ⟨r, rp, rm⟩; use r, rp; intro s sp sr
      specialize rm s sp sr
      simp only [average_eq, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul] at rm ⊢
      calc a * f c
        _ ≤ a * ((volume.real itau)⁻¹ * ∫ t in itau, f (circleMap c s t)) := by bound
        _ = (volume.real itau)⁻¹ * (a * ∫ t in itau, f (circleMap c s t)) := by ring
        _ = (volume.real itau)⁻¹ * ∫ t in itau, a * f (circleMap c s t) := by
          rw [integral_const_mul] }

/-- Analytic functions equal circle means -/
theorem AnalyticOnNhd.circle_mean_eq [CompleteSpace H] {f : ℂ → H} {c : ℂ} {r : ℝ}
    (fa : AnalyticOnNhd ℂ f (closedBall c r)) (rp : r > 0) :
    ⨍ t in itau, f (circleMap c r t) = f c := by
  have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty (Metric.mem_ball_self rp) fa.continuousOn ?_
  · simp_rw [circleIntegral, deriv_circleMap, circleMap_sub_center, smul_smul, mul_comm _ I] at h
    field_simp [circleMap_ne_center rp.ne'] at h
    simp only [intervalIntegral.integral_smul] at h
    rw [mul_assoc, ← smul_smul, IsUnit.smul_left_cancel (Ne.isUnit Complex.I_ne_zero)] at h
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
    rw [average_eq, itau, h]
    simp only [MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter, Real.volume_real_Ioc,
      sub_zero]
    rw [max_eq_left Real.two_pi_pos.le]
    rw [← smul_assoc, Complex.real_smul]
    field_simp [Real.pi_ne_zero]
    simp
  · intro z zs; rw [Set.sdiff_empty] at zs
    exact (fa z (Metric.ball_subset_closedBall zs)).differentiableAt

/-- Analytic functions are harmonic -/
theorem AnalyticOnNhd.harmonicOn [CompleteSpace H] {f : ℂ → H} {s : Set ℂ} (fa : AnalyticOnNhd ℂ f s) :
    HarmonicOn f s :=
  { cont := fa.continuousOn
    mean := by intro c r rp cs; rw [AnalyticOnNhd.circle_mean_eq (fa.mono cs) rp] }

/-- Harmonic functions compose with linear maps -/
theorem HarmonicOn.linear [CompleteSpace F] {f : ℂ → E} {s : Set ℂ} (fh : HarmonicOn f s)
    (g : E →L[ℝ] F) : HarmonicOn (fun z ↦ g (f z)) s :=
  { cont := g.continuous.comp_continuousOn fh.cont
    mean := by
      intro c r rp cs
      rw [average_linear_comm (ContinuousOn.integrableOn_sphere (fh.cont.mono cs) rp)]
      rw [fh.mean c r rp cs] }

/-- Real parts of harmonic functions are harmonic -/
theorem HarmonicOn.re {f : ℂ → ℂ} {s : Set ℂ} (fh : HarmonicOn f s) :
    HarmonicOn (fun z ↦ (f z).re) s := by simp only [← Complex.reCLM_apply]; exact fh.linear _

/-- Complex conjugates of harmonic functions are harmonic (since `conj` is linear) -/
theorem HarmonicOn.conj {f : ℂ → ℂ} {s : Set ℂ} (fh : HarmonicOn f s) :
    HarmonicOn (fun z ↦ conj (f z)) s := by
  simpa using fh.linear (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- Real parts of analytic functions are subharmonic -/
theorem AnalyticOnNhd.reSubharmonicOn {f : ℂ → ℂ} {s : Set ℂ} (fa : AnalyticOnNhd ℂ f s) :
    SubharmonicOn (fun z ↦ (f z).re) s :=
  (AnalyticOnNhd.harmonicOn fa).re.subharmonicOn

/-- The submean property holds at minima -/
theorem Minimum.submean {f : ℂ → ℝ} {s : Set ℂ} {c : ℂ} (fc : ContinuousOn f s)
    (cs : c ∈ interior s) (fm : ∀ z, f c ≤ f z) :
    ∃ (r : _), 0 < r ∧ ∀ s, 0 < s → s < r → f c ≤ ⨍ t in itau, f (circleMap c s t) := by
  rcases Metric.isOpen_iff.mp isOpen_interior c cs with ⟨r, rp, rs⟩
  use r, rp; intro t tp tr; rw [average_eq]
  have fg : ∀ (u) (_ : u ∈ itau), f c ≤ f (circleMap c t u) := fun _ _ ↦ fm _
  have ss : closedBall c t ⊆ s :=
    _root_.trans (Metric.closedBall_subset_ball tr) (_root_.trans rs interior_subset)
  have n := NiceVolume.itau
  have m := setIntegral_ge_of_const_le n.measurable n.ne_top fg
    (ContinuousOn.integrableOn_sphere (fc.mono ss) tp)
  simpa only [MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter, smul_eq_mul,
    le_inv_mul_iff₀ n.real_pos, mul_comm, ge_iff_le] using m

/-- `max b (log ‖f z‖)` is subharmonic for analytic `f` (`ℂ` case) -/
theorem AnalyticOnNhd.maxLogAbsSubharmonicOn {f : ℂ → ℂ} {s : Set ℂ} (fa : AnalyticOnNhd ℂ f s)
    (b : ℝ) : SubharmonicOn (fun z ↦ maxLog b ‖f z‖) s :=
  { cont := ContinuousOn.maxLog_norm fa.continuousOn b
    submean' := by
      intro c cs
      by_cases bf : b.exp ≥ ‖f c‖
      · apply Minimum.submean (ContinuousOn.maxLog_norm fa.continuousOn b) cs
        intro z; simp only [maxLog_eq_b bf, le_maxLog]
      simp only [not_le] at bf
      have anz : ‖f c‖ ≠ 0 := (lt_trans (Real.exp_pos _) bf).ne'
      have fac : ContinuousAt f c :=
        fa.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp cs)
      -- We define g carefully to avoid the logarithmic branch cut
      generalize hh : (fun z ↦ Complex.log (‖f c‖ / f c * f z)) = h
      generalize hg : (fun z ↦ (h z).re) = g
      have ha : AnalyticAt ℂ h c := by
        rw [← hh]
        apply (analyticAt_const.mul (fa c (interior_subset cs))).clog
        simp only [Pi.mul_apply]
        field_simp [norm_ne_zero_iff.mp anz]
        exact Complex.ofReal_mem_slitPlane.mpr
          (norm_pos_iff.mpr (ne_zero_of_norm_ne_zero anz))
      rcases Metric.isOpen_iff.mp (isOpen_analyticAt ℂ h) c ha with ⟨r0, r0p, r0a⟩
      rcases Metric.continuousAt_iff.mp fac (‖f c‖ - b.exp) (sub_pos.mpr bf) with
        ⟨r1, r1p, r1h⟩
      set r := min r0 r1
      have fg : Set.EqOn (fun z ↦ maxLog b ‖f z‖) g (ball c r) := by
        intro z zs
        simp only [Metric.mem_ball, Complex.dist_eq] at zs r1h
        specialize r1h (lt_of_lt_of_le zs (by bound))
        have zp : ‖f z‖ > b.exp := by
          calc ‖f z‖
            _ = ‖f c + (f z - f c)‖ := by ring_nf
            _ ≥ ‖f c‖ - ‖f z - f c‖ := by bound
            _ > ‖f c‖ - (‖f c‖ - b.exp) := by bound
            _ = b.exp := by abel
        simp only [maxLog_eq_log zp.le]
        rw [←hg, ←hh]
        simp only [Complex.log_re, norm_mul, norm_div, Complex.norm_real,
          norm_norm, div_self anz, one_mul]
      have gs : SubharmonicOn g (ball c r) := by
        rw [← hg]; apply AnalyticOnNhd.reSubharmonicOn; intro z zs
        exact r0a (Metric.ball_subset_ball (by bound) zs)
      rw [subharmonicOn_congr fg.symm] at gs
      refine gs.submean' c ?_
      rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (by bound) }

/-- If a subharmonic function is maximal at the center of a ball, it is constant on the ball. -/
theorem SubharmonicOn.maximum_principle_ball {f : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (fs : SubharmonicOn f (closedBall c r)) (rp : r > 0) :
    IsMaxOn f (closedBall c r) c → ∀ z, z ∈ closedBall c r → f c = f z := by
  intro cm g gs
  by_cases gc : g = c; · rw [gc]
  generalize hu : ‖g - c‖ = u
  have u0 : u > 0 := by
    simp only [← hu, gt_iff_lt, norm_pos_iff, Ne]
    contrapose gc; simp only [sub_eq_zero] at gc ⊢; exact gc
  have ur : u ≤ r := by
    simp only [Complex.dist_eq, Metric.mem_closedBall] at gs; simp only [←hu, gs]
  generalize hy : (g - c) / u = y
  have y1 : ‖y‖ = 1 := by
    simp only [← hy, ← hu, Complex.norm_div, Complex.norm_real, norm_norm, ne_eq,
      norm_sub_eq_zero_iff.not.mpr gc, not_false_eq_true, div_self]
  generalize hs : (fun t : ℝ ↦ f (c + t * y)) ⁻¹' {f c} = s
  have s0 : (0 : ℝ) ∈ s := by
    simp only [← hs, Set.mem_preimage, Complex.ofReal_zero, MulZeroClass.zero_mul, add_zero,
      Set.mem_singleton]
  have us : u ∈ s := by
    refine IsClosed.mem_of_ge_of_forall_exists_gt ?_ s0 u0.le ?_
    · rw [← hs]; rw [Set.inter_comm]
      refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc isClosed_singleton
      apply fs.cont.comp (Continuous.continuousOn _) _
      · exact continuous_const.add (Continuous.mul Complex.continuous_ofReal continuous_const)
      · intro t ts
        simp only [Set.mem_Icc] at ts
        simp only [y1, abs_of_nonneg ts.1, _root_.trans ts.2 ur, Metric.mem_closedBall,
          dist_self_add_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_one]
    · intro t ts
      simp only [← hs, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_Ico] at ts
      generalize hz : c + t * y = z
      rcases ts with ⟨fz, tp, tu⟩
      have tz : ‖z - c‖ = t := by
        simp only [y1, abs_of_nonneg tp, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_one, ← hz]
      have zs : z ∈ ball c r := by
        simp only [y1, abs_of_nonneg tp, Metric.mem_ball, dist_self_add_left, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_one, ← hz]
        exact lt_of_lt_of_le tu ur
      rw [← interior_closedBall _ rp.ne'] at zs
      rcases fs.submean' z zs with ⟨e, ep, lo⟩
      generalize he' : min (e / 2) (u - t) = e'
      have e'p : e' > 0 := by rw [←he']; exact lt_min (half_pos ep) (by linarith)
      have teu : t + e' ≤ u := by
        rw [← he']; trans t + (u - t)
        · exact add_le_add_right (min_le_right _ _) _
        · simp only [add_sub_cancel, le_refl]
      have e's : e' < e := by rw [← he']; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self ep)
      specialize lo e' e'p e's
      rw [← hz, fz] at lo
      have ss : closedBall z e' ⊆ closedBall c r := by
        apply Metric.closedBall_subset_closedBall'; rw [Complex.dist_eq, tz]; linarith
      have hi : ∀ x, x ∈ itau → f (circleMap z e' x) ≤ f c := by
        intro x _; apply isMaxOn_iff.mp cm; apply ss
        simp only [Complex.dist_eq, Metric.mem_closedBall, circleMap_sub_center,
          norm_circleMap_zero, abs_of_pos e'p, le_refl]
      have fcc : ContinuousOn (fun a ↦ f (circleMap z e' a)) itau := by
        apply (fs.cont.mono ss).comp (continuous_circleMap _ _).continuousOn; intro a _
        simp only [Complex.dist_eq, abs_of_pos e'p, Metric.mem_closedBall, circleMap_sub_center,
          norm_circleMap_zero, le_refl]
      rw [hz] at lo
      have fw := mean_squeeze NiceVolume.itau LocalVolume.itau fcc
        (ContinuousOn.integrableOn_sphere (fs.cont.mono ss) e'p) lo hi
      have eys : z + e' * y ∈ sphere z e' := by
        simp only [Real.norm_eq_abs, abs_of_pos e'p, y1, mem_sphere_iff_norm, add_sub_cancel_left,
          norm_mul, Complex.norm_real, mul_one]
      rcases circleMap_Ioc eys with ⟨a, as, aey⟩
      specialize fw a as; simp only [← aey] at fw
      use t + e'
      simp only [Set.mem_inter_iff, Set.mem_Ioc, lt_add_iff_pos_right]
      refine ⟨?_, e'p, teu⟩
      simp only [← hs, right_distrib, Set.mem_preimage, Complex.ofReal_add, Set.mem_singleton_iff]
      rw [← add_assoc, hz]; exact fw
  simp only [← hs, ← hy, Set.mem_preimage, Set.mem_singleton_iff] at us
  have unz : (u : ℂ) ≠ 0 := by
    simp only [u0.ne', Ne, Complex.ofReal_eq_zero, not_false_iff]
  field_simp [unz] at us
  simpa using us.symm

/-- A subharmonic function achieves its maximum on the boundary -/
theorem SubharmonicOn.maximum_principle {f : ℂ → ℝ} {s : Set ℂ} (fs : SubharmonicOn f s)
    (sc : IsCompact s) (sn : s.Nonempty) : ∃ w, w ∈ frontier s ∧ IsMaxOn f s w := by
  rcases sc.exists_isMaxOn sn fs.cont with ⟨x, xs, xm⟩
  rcases exists_mem_frontier_infDist_compl_eq_dist xs sc.ne_univ with ⟨w, wb, h⟩
  exists w, wb
  generalize hr : ‖w - x‖ = r
  by_cases wx : w = x; · rwa [wx]
  have rp : r > 0 := by
    simp only [← hr, norm_pos_iff, Ne]; exact sub_ne_zero.mpr wx
  rw [dist_comm, Complex.dist_eq, hr] at h
  have rs : closedBall x r ⊆ s := by
    rw [← closure_ball x rp.ne', ← sc.isClosed.closure_eq]; apply closure_mono
    rw [← h]; apply Metric.ball_infDist_compl_subset
  have rm : IsMaxOn f (closedBall x r) x := by intro y ys; exact xm (rs ys)
  have wx : f x = f w := by
    apply SubharmonicOn.maximum_principle_ball (fs.mono rs) rp rm
    simp only [Complex.dist_eq, Metric.mem_closedBall, hr, le_refl]
  intro y ys; rw [← wx]; exact xm ys

/-- A harmonic function achieves its maximum norm on the boundary -/
theorem HarmonicOn.maximum_principle {f : ℂ → E} {s : Set ℂ} (fh : HarmonicOn f s)
    (sc : IsCompact s) (sn : s.Nonempty) : ∃ w, w ∈ frontier s ∧ ∀ z, z ∈ s → ‖f z‖ ≤ ‖f w‖ := by
  rcases fh.norm.maximum_principle sc sn with ⟨w, wf, wh⟩; exists w, wf

omit [CompleteSpace E] in
/-- Uniform limits of harmonic functions are harmonic -/
theorem uniform_harmonic_lim [SecondCountableTopology E] {f : ℕ → ℂ → E} {g : ℂ → E} {s : Set ℂ}
    (h : ∀ n, HarmonicOn (f n) s) (u : TendstoUniformlyOn f g atTop s) : HarmonicOn g s :=
  { cont := u.continuousOn (Filter.Eventually.of_forall fun n ↦ (h n).cont).frequently
    mean := by
      intro c r rp cs
      have m := fun n ↦ (h n).mean c r rp cs
      simp_rw [average_eq] at m ⊢
      have se : itau =ᵐ[volume] Icc 0 (2 * π) := Ioc_ae_eq_Icc
      simp only [MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        setIntegral_congr_set se] at m ⊢
      generalize hv : volume.real itau = v; simp_rw [hv] at m ⊢; clear hv
      have cc : Icc 0 (2 * π) ⊆ circleMap c r ⁻¹' s := by
        rw [Set.subset_def]; intro t _; simp only [Set.mem_preimage]; apply cs
        simp only [Complex.dist_eq, abs_of_pos rp, Metric.mem_closedBall, circleMap_sub_center,
          norm_circleMap_zero, le_refl]
      have fu := (u.comp (circleMap c r)).mono cc
      have fc : ∀ n, ContinuousOn (fun t ↦ f n (circleMap c r t)) (Icc 0 (2 * π)) := by
        intro n; apply Continuous.continuousOn
        apply ((h n).cont.mono cs).comp_continuous (continuous_circleMap _ _); intro t
        simp only [Complex.dist_eq, abs_of_pos rp, Metric.mem_closedBall, circleMap_sub_center,
          norm_circleMap_zero, le_refl]
      have ti' := TendstoUniformlyOn.integral_tendsto fu fc isCompact_Icc
      have ti := ti'.const_smul v⁻¹; clear ti'
      have ci := u.tendsto_at (cs (Metric.mem_closedBall_self (by linarith)))
      simp only [← m, Function.comp_apply] at ti ⊢
      exact tendsto_nhds_unique ci ti }

section HarmonicExtension

/-!
## Harmonic extensions

We show that continuous functions on circles extend to harmonic functions on the interior disk,
by showing that all trigonometric polynomials extend and taking limits.

This is needed below for the global submean property for subharmonic functions.
-/

variable {c : ℂ} {r : ℝ}

theorem rri (rp : 0 < r) (z : ℂ) : c + r * ((↑r)⁻¹ * (z - c)) = z := by
  ring_nf; field_simp [rp.ne']; simp

theorem rir (rp : r > 0) (z : ℂ) : (↑r)⁻¹ * (c + r * z - c) = z := by
  ring_nf; field_simp [rp.ne']

/-- The continuous function `f` on the circle has a Harmonic extension `g` on the disk -/
structure HasExtension (f : C(AddCircle (2*π), S)) (g : ℂ → S) (c : ℂ) (r : ℝ) : Prop where
  gh : HarmonicOn g (closedBall c r)
  b : ∀ t, f t = g (c + r * t.toCircle)

/-- `f` has some harmonic extension to the disk -/
def Extendable (f : C(AddCircle (2*π), S)) (c : ℂ) (r : ℝ) :=
  ∃ g : ℂ → S, HasExtension f g c r

/-- `HasExtension` is linear -/
theorem HasExtension.sub {f0 f1 : C(AddCircle (2*π), ℂ)} {g0 g1 : ℂ → ℂ}
    (e0 : HasExtension f0 g0 c r) (e1 : HasExtension f1 g1 c r) :
    HasExtension (f0 - f1) (g0 - g1) c r :=
  { gh := e0.gh.sub e1.gh
    b := by simp only [e0.b, e1.b, ContinuousMap.coe_sub, Pi.sub_apply, forall_const] }

theorem mem_addCircle_iff_abs {z : ℂ} : ‖z‖ = 1 ↔ ∃ t : AddCircle (2 * π), z = t.toCircle := by
  constructor
  · intro az; rcases (Complex.norm_eq_one_iff z).mp az with ⟨t, h⟩; use t
    simp only [← h, AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp,
      Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [Real.pi_pos.ne']
  · intro h; rcases h with ⟨t, h⟩; simp only [h, Circle.norm_coe]

/-- The extension is bounded by values on the circle -/
theorem Extension.maximum_principle {f : C(Real.Angle, ℂ)} {g : ℂ → ℂ} (e : HasExtension f g c r)
    {b : ℝ} (fb : ∀ z, ‖f z‖ ≤ b) (rp : 0 < r) : ∀ z, z ∈ closedBall c r → ‖g z‖ ≤ b := by
  rcases e.gh.maximum_principle (isCompact_closedBall _ _) (Metric.nonempty_closedBall.mpr rp.le)
    with ⟨w, wf, wh⟩
  intro z zs; specialize wh z zs
  rw [frontier_closedBall _ rp.ne'] at wf; simp at wf
  generalize hw' : (↑r)⁻¹ * (w - c) = w'
  have wf' : ‖w'‖ = 1 := by
    simp only [← hw', Complex.norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos rp, wf]
    field_simp [rp.ne']
  rcases mem_addCircle_iff_abs.mp wf' with ⟨t, tw⟩
  have fg := e.b t
  simp only [← tw, rri rp, ← hw'] at fg
  rw [← fg] at wh
  exact le_trans wh (fb _)

/-- `Real.Angle` is compact (`ray`'s instance, local here). -/
local instance Real.Angle.compactSpace : CompactSpace Real.Angle :=
  @AddCircle.compactSpace _ (fact_iff.mpr Real.two_pi_pos)

/-- `Extendable` is closed (limits of extendable functions are extendable) -/
theorem IsClosed.extendable {s : Set C(Real.Angle, ℂ)} (e : ∀ f, f ∈ s → Extendable f c r)
    (rp : r > 0) : ∀ f, f ∈ closure s → Extendable f c r := by
  intro F Fe
  have fu : FrechetUrysohnSpace C(Real.Angle, ℂ) := by
    apply @FirstCountableTopology.frechetUrysohnSpace
  rw [← seqClosure_eq_closure] at Fe
  rcases Fe with ⟨f, fs, fF⟩
  simp only [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace] at fF
  generalize hg : (fun n ↦ Classical.choose (e _ (fs n))) = g
  have gs : ∀ n, HasExtension (f n) (g n) c r := by
    rw [← hg]; exact fun n ↦ Classical.choose_spec (e _ (fs n))
  have cauchy : UniformCauchySeqOn g atTop (closedBall c r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    simp_rw [Metric.tendstoUniformly_iff, Filter.eventually_atTop] at fF
    intro t tp; rcases fF (t / 4) (by linarith) with ⟨N, H⟩; exists N
    intro a aN b bN z zs
    have eab := (gs a).sub (gs b)
    have fab : ∀ u : Real.Angle, ‖f a u - f b u‖ ≤ t / 2 := by
      intro u
      have ta := H a aN u
      have tb := H b bN u
      rw [← dist_eq_norm]; rw [dist_comm] at ta
      calc dist (f a u) (f b u)
        _ ≤ dist (f a u) (F u) + dist (F u) (f b u) := dist_triangle _ _ _
        _ ≤ t / 4 + t / 4 := by linarith
        _ = t / 2 := by ring_nf
    have m := Extension.maximum_principle eab fab rp z zs
    simp only [Complex.dist_eq, Pi.sub_apply] at m ⊢
    exact lt_of_le_of_lt m (by linarith)
  set G := fun z ↦ Filter.limUnder atTop fun n ↦ g n z
  have gG : TendstoUniformlyOn g G atTop (closedBall c r) := by
    apply UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto cauchy
    intro z zs; exact (cauchy.cauchySeq zs).tendsto_limUnder
  exists G
  exact
    { gh := uniform_harmonic_lim (fun n ↦ (gs n).gh) gG
      b := by
        intro z
        refine (Filter.Tendsto.limUnder_eq ?_).symm
        simp_rw [← (gs _).b]
        exact fF.tendsto_at z }

theorem toCircle_neg {T : ℝ} (x : AddCircle T) : (-x).toCircle = x.toCircle⁻¹ := by
  induction x using QuotientAddGroup.induction_on
  rw [←AddCircle.coe_neg]
  simp only [AddCircle.toCircle, Function.Periodic.lift_coe, mul_neg, Circle.exp_neg]

theorem toCircle_smul {T : ℝ} (n : ℕ) (x : AddCircle T) : (n • x).toCircle = x.toCircle ^ n := by
  refine QuotientAddGroup.induction_on x fun z ↦ ?_
  rw [←AddCircle.coe_nsmul]; simp only [AddCircle.toCircle, Function.Periodic.lift_coe]
  induction n with
  | zero => simp only [Circle.exp_zero, MulZeroClass.mul_zero, pow_zero, zero_smul]
  | succ n h => simp only [succ_nsmul, left_distrib, Circle.exp_add, h, pow_succ]

/-- Fourier terms extend -/
theorem fourierExtend' (rp : r > 0) (n : ℤ) : Extendable (fourier n) c r := by
  have mh : ∀ n : ℕ, HarmonicOn (fun z ↦ ((↑r)⁻¹ * (z - c)) ^ n) (closedBall c r) := by
    intro n; apply AnalyticOnNhd.harmonicOn; refine AnalyticOnNhd.mono ?_ (Set.subset_univ _)
    rw [Complex.analyticOnNhd_iff_differentiableOn isOpen_univ]; apply Differentiable.differentiableOn
    apply Differentiable.pow; apply Differentiable.mul (differentiable_const _)
    apply Differentiable.sub differentiable_id (differentiable_const _)
  rcases n.eq_nat_or_neg with ⟨k, (e | e)⟩
  · simp only [e]
    exists fun z : ℂ ↦ ((↑r)⁻¹ * (z - c)) ^ k
    exact
      { gh := mh k
        b := by
          intro t; rw [rir rp]
          apply Eq.trans fourier_apply
          simp only [natCast_zsmul, toCircle_smul]
          rfl }
  · simp only [e]
    exists fun z : ℂ ↦ conj (((↑r)⁻¹ * (z - c)) ^ k)
    exact
      { gh := (mh k).conj
        b := by
          intro t; rw [rir rp]
          apply Eq.trans fourier_apply
          simp only [neg_smul, natCast_zsmul, toCircle_neg, toCircle_smul, Circle.coe_inv,
            Circle.coe_pow, Complex.inv_def, map_pow, Circle.normSq_coe, one_pow, inv_one,
            Complex.ofReal_one, mul_one] }

/-- Fourier sums extend -/
theorem fourierExtend {f : C(Real.Angle, ℂ)} (rp : r > 0)
    (s : f ∈ Submodule.span ℂ (Set.range (@fourier (2 * π)))) : Extendable f c r := by
  apply Submodule.span_induction (p := fun f _ ↦ Extendable f c r) (hx := s)
  · intro g gs
    simp only [Set.mem_range] at gs
    rcases gs with ⟨n, ng⟩
    rw [← ng]
    exact fourierExtend' rp _
  · use fun _ ↦ 0
    exact
      { gh := HarmonicOn.const _
        b := by simp only [ContinuousMap.coe_zero, Pi.zero_apply, forall_const] }
  · intro x y _ _ ⟨x',xh,xb⟩ ⟨y',yh,yb⟩
    use fun z ↦ x' z + y' z
    exact
      { gh := xh.add yh
        b := by
          simp only [xb, yb, ContinuousMap.coe_add, Pi.add_apply, forall_const] }
  · intro a x _ ⟨x', xh, xb⟩
    use fun z ↦ a * x' z
    exact
      { gh := xh.const_mul _
        b := by
          simp only [xb, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, forall_const] }

/-- All continuous functions on the circle extend to harmonic functions on the disk -/
theorem continuousExtend (f : C(Real.Angle, ℂ)) (c : ℂ) (rp : r > 0) : Extendable f c r := by
  set s : Submodule ℂ C(Real.Angle, ℂ) := Submodule.span ℂ (Set.range (@fourier (2 * π))) with hs
  have se : ∀ f, f ∈ s.carrier → Extendable f c r := fun f fs ↦ fourierExtend rp fs
  have ce : ∀ f, f ∈ closure s.carrier → Extendable f c r := IsClosed.extendable se rp
  have e : closure s.carrier = s.topologicalClosure.carrier := rfl
  rw [e] at ce
  apply ce
  have et : s.topologicalClosure = ⊤ := @span_fourier_closure_eq_top _ (fact_iff.mpr Real.two_pi_pos)
  rw [et]
  trivial

end HarmonicExtension

/-- Everything is "harmonic" on singletons -/
theorem HarmonicOn.subsingleton {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {f : ℂ → S} {s : Set ℂ} (ss : s.Subsingleton) : HarmonicOn f s :=
  { cont := ss.continuousOn _
    mean := by
      intro c r rp cs
      have cm : c ∈ s := cs (Metric.mem_closedBall_self (by linarith))
      have rm : c + r ∈ s := cs (by
        simp only [Metric.mem_closedBall, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos rp, le_refl])
      have e : c = c + r := ss cm rm
      simp [rp.ne'] at e }

/-- Continuous functions on the sphere extend to harmonic functions on the ball (`ℂ` case) -/
theorem continuous_to_harmonic_complex {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (fc : ContinuousOn f (sphere c r)) :
    ∃ g : ℂ → ℂ, HarmonicOn g (closedBall c r) ∧ ∀ z, z ∈ sphere c r → f z = g z := by
  by_cases rp : r ≤ 0
  · use f; use HarmonicOn.subsingleton (Metric.subsingleton_closedBall _ rp); intros; rfl
  simp only [not_le] at rp
  generalize hf' : (fun t : AddCircle (2 * π) ↦ f (c + r * t.toCircle)) = f'
  have fc' : Continuous f' := by
    rw [← hf']; apply fc.comp_continuous
    · exact continuous_const.add
        (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
    · simp only [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_eq_self, rp.le, implies_true]
  rcases continuousExtend ⟨f', fc'⟩ c rp with ⟨g, e⟩
  use g, e.gh; intro z zs
  generalize hz' : (↑r)⁻¹ * (z - c) = z'
  have za' : ‖z'‖ = 1 := by
    simp only [mem_sphere_iff_norm] at zs
    simp only [← hz', Complex.norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos rp, zs, inv_mul_cancel₀ rp.ne']
  rcases mem_addCircle_iff_abs.mp za' with ⟨t, tz⟩
  have rr : c + r * t.toCircle = z := by rw [← tz, ← hz']; exact rri rp _
  have h := e.b t
  nth_rw 2 [← rr]
  rw [← h]
  simp only [← hf']
  show f z = f (c + ↑r * ↑t.toCircle)
  rw [rr]

/-- Continuous functions on the sphere extend to harmonic functions on the ball (`ℝ` case) -/
theorem continuous_to_harmonic_real {f : ℂ → ℝ} {c : ℂ} {r : ℝ} (fc : ContinuousOn f (sphere c r)) :
    ∃ g : ℂ → ℝ, HarmonicOn g (closedBall c r) ∧ ∀ z, z ∈ sphere c r → f z = g z := by
  generalize hf' : (fun z ↦ (f z : ℂ)) = f'
  have fc' : ContinuousOn f' (sphere c r) := by
    rw [← hf']; exact Complex.continuous_ofReal.comp_continuousOn fc
  rcases continuous_to_harmonic_complex fc' with ⟨g, gh, b⟩
  use fun z ↦ (g z).re, gh.re
  intro z zs; simp only [← b z zs, Complex.ofReal_re, ← hf']

/-- If `f : ℂ → ℝ` is subharmonic on a disk, its center value is `≤` the circle mean.

    This is the global version of the local submean property in the definition. -/
theorem SubharmonicOn.submean {f : ℂ → ℝ} {c : ℂ} {r : ℝ} (fs : SubharmonicOn f (closedBall c r))
    (rp : r > 0) : f c ≤ ⨍ t in itau, f (circleMap c r t) := by
  rcases continuous_to_harmonic_real (fs.cont.mono Metric.sphere_subset_closedBall) with ⟨g, gh, fg⟩
  generalize hd : (fun z ↦ f z - g z) = d
  have ds : SubharmonicOn d (closedBall c r) := by rw [← hd]; apply fs.add gh.neg.subharmonicOn
  have dz : ∀ z, z ∈ sphere c r → d z = 0 := by intro z zs; rw [← hd]; simp only [fg z zs, sub_self]
  have dz' : ∀ᵐ t, t ∈ itau → d (circleMap c r t) = 0 := by
    apply ae_of_all; intro t _; apply dz
    simp only [mem_sphere_iff_norm, circleMap_sub_center, norm_circleMap_zero,
      abs_eq_self]
    linarith
  rcases ds.maximum_principle (isCompact_closedBall _ _) ⟨c, Metric.mem_closedBall_self rp.le⟩
    with ⟨w, wf, wm⟩
  rw [frontier_closedBall _ rp.ne'] at wf
  have fd : f = fun z ↦ d z + g z := by funext z; rw [← hd]; simp only [sub_add_cancel]
  simp_rw [fd, Average.add (ContinuousOn.integrableOn_sphere ds.cont rp)
    (ContinuousOn.integrableOn_sphere gh.cont rp)]
  simp only [← gh.mean c r rp (subset_refl _), add_le_add_iff_right]
  simp only [average_congr_on NiceVolume.itau dz', average_zero]
  rw [← dz w wf]; apply wm (Metric.mem_closedBall_self rp.le)

/-- A continuous function is subharmonic if it is globally subharmonic.
    This is useful since there are sometimes fewer technicalities in proving global
    subharmonicity. -/
theorem subharmonicOn_iff_submean {f : ℂ → ℝ} {s : Set ℂ} (fc : ContinuousOn f s) :
    SubharmonicOn f s ↔ ∀ (c : ℂ) (r : ℝ), r > 0 →
      closedBall c r ⊆ s → f c ≤ ⨍ t in itau, f (circleMap c r t) := by
  constructor; · intro fs c r rp cs; exact (fs.mono cs).submean rp
  · intro sm
    exact
      { cont := fc
        submean' := by
          intro c ci
          rcases Metric.isOpen_iff.mp isOpen_interior c ci with ⟨r, rp, rs⟩
          use r, rp; intro t tp tr; apply sm c t tp
          exact _root_.trans (Metric.closedBall_subset_ball tr) (_root_.trans rs interior_subset) }

/-- If `f : ℂ → ℝ` is subharmonic on a disk, its center valus is `≤` the disk average.

    This is the submean property applied to disks, rather than circles. -/
theorem SubharmonicOn.submean_disk {f : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (fs : SubharmonicOn f (closedBall c r)) (rp : r > 0) : f c ≤ ⨍ z in closedBall c r, f z := by
  simp only [average_eq, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
    smul_eq_mul]
  rw [Complex.volume_closedBall' rp.le, fubini_ball fs.cont]
  have m : (fun s ↦ (2 * π * s) • f c) ≤ᵐ[volume.restrict (Ioc 0 r)] fun s ↦
      s • ∫ t : ℝ in Set.Ioc 0 (2 * π), f (circleMap c s t) := by
    rw [Filter.EventuallyLE]; rw [ae_restrict_iff' measurableSet_Ioc]; apply ae_of_all; intro s sr
    simp only [Set.mem_Ioc] at sr
    have e := (fs.mono (Metric.closedBall_subset_closedBall sr.2)).submean sr.1
    rw [smul_eq_mul, ← itau]
    simp only [average_eq, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      smul_eq_mul, itau_real_volume] at e
    generalize hi : ∫ t in itau, f (circleMap c s t) = i
    rw [hi] at e
    calc 2 * π * s * f c
      _ ≤ 2 * π * s * ((2 * π)⁻¹ * i) := by bound
      _ = s * (2 * π * (2 * π)⁻¹) * i := by ring_nf
      _ ≤ s * i := by field_simp [Real.two_pi_pos.ne']; rfl
  have im := integral_mono_ae ?_ ?_ m
  · generalize hi : ∫ s in Ioc 0 r, s • ∫ t in Ioc 0 (2 * π), f (circleMap c s t) = i
    rw [hi] at im; clear hi m
    simp only [← intervalIntegral.integral_of_le rp.le, smul_eq_mul,
      intervalIntegral.integral_mul_const] at im
    rw [intervalIntegral.integral_const_mul] at im
    simp only [integral_id] at im
    ring_nf at im ⊢
    calc f c
      _ = π⁻¹ * r⁻¹^2 * (π * r^2 * f c) := by ring_nf; field_simp [rp.ne', Real.pi_pos.ne']
      _ ≤ π⁻¹ * r⁻¹^2 * i := by bound
  · apply Continuous.integrableOn_Ioc; continuity
  · refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc; apply ContinuousOn.smul continuousOn_id
    simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine ContinuousOn.intervalIntegral ?_ isCompact_Icc Real.two_pi_pos.le
    simp only [Set.Icc_prod_Icc]
    refine fs.cont.comp (Continuous.continuousOn (by continuity)) ?_
    intro (a,b) ts
    simp only [Prod.mk_le_mk, Set.mem_Icc] at ts
    simp only [Metric.mem_closedBall, Complex.dist_eq, circleMap_sub_center, norm_circleMap_zero,
      abs_of_nonneg ts.1.1, ts.2.1]

/-! ## Two additions to `ray`

Neither is in `ray`.  `SubharmonicOn.maximum_principle_frontier` is `ray`'s
`SubharmonicOn.maximum_principle` with an open set `D` for the interior of a compact set: it asks
subharmonicity only on `D`, which may be smaller than the interior of `closure D`.
`SubharmonicOn.comp_affine` is invariance under `z ↦ a + r z`. -/

/-- **The maximum principle on an open set with compact closure**: if `f` is continuous on
`closure D` and subharmonic on the open set `D`, it attains its maximum over `closure D` on
`frontier D`.

`ray`'s proof of `SubharmonicOn.maximum_principle`, with `D` for `interior s`: at a maximum point
`x ∈ D` the closed disc of radius `infDist x Dᶜ` has its interior in `D` and touches
`frontier D`, and `SubharmonicOn.maximum_principle_ball` makes `f` constant on it. -/
theorem SubharmonicOn.maximum_principle_frontier {f : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D)
    (hc : IsCompact (closure D)) (hn : D.Nonempty) (hfc : ContinuousOn f (closure D))
    (hf : SubharmonicOn f D) : ∃ w ∈ frontier D, ∀ z ∈ closure D, f z ≤ f w := by
  rcases hc.exists_isMaxOn hn.closure hfc with ⟨x, xs, xm⟩
  by_cases xD : x ∈ D
  swap
  · refine ⟨x, ?_, fun z zs ↦ xm zs⟩
    rw [frontier, hD.interior_eq]; exact ⟨xs, xD⟩
  have Du : D ≠ Set.univ := by
    rintro rfl; exact noncompact_univ ℂ (by simpa using hc)
  rcases exists_mem_frontier_infDist_compl_eq_dist xD Du with ⟨w, wb, h⟩
  refine ⟨w, wb, ?_⟩
  have wx : w ≠ x := by
    rintro rfl; rw [frontier, hD.interior_eq] at wb; exact wb.2 xD
  generalize hr : ‖w - x‖ = r
  have rp : r > 0 := by
    simp only [← hr, norm_pos_iff, Ne]; exact sub_ne_zero.mpr wx
  rw [dist_comm, Complex.dist_eq, hr] at h
  have bD : ball x r ⊆ D := by rw [← h]; apply Metric.ball_infDist_compl_subset
  have rs : closedBall x r ⊆ closure D := by
    rw [← closure_ball x rp.ne']; exact closure_mono bD
  have fs : SubharmonicOn f (closedBall x r) :=
    { cont := hfc.mono rs
      submean' := fun c cs ↦ hf.submean' c (by
        rw [hD.interior_eq]; rw [interior_closedBall x rp.ne'] at cs; exact bD cs) }
  have rm : IsMaxOn f (closedBall x r) x := fun y ys ↦ xm (rs ys)
  have e : f x = f w := by
    apply SubharmonicOn.maximum_principle_ball fs rp rm
    simp only [Complex.dist_eq, Metric.mem_closedBall, hr, le_refl]
  intro z zs; rw [← e]; exact xm zs

/-- Circle means over `itau` do not change when the circle is rotated by `α`. -/
theorem average_itau_circleMap_add (f : ℂ → ℝ) (c : ℂ) (ρ α : ℝ) :
    ⨍ t in itau, f (circleMap c ρ (t + α)) = ⨍ t in itau, f (circleMap c ρ t) := by
  simp only [average_eq, itau, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  congr 1
  have hp : Function.Periodic (fun t ↦ f (circleMap c ρ t)) (2 * π) := fun t ↦ by
    simp only [periodic_circleMap c ρ t]
  rw [intervalIntegral.integral_comp_add_right (fun t ↦ f (circleMap c ρ t)) α]
  simpa [add_comm] using hp.intervalIntegral_add_eq α 0

/-- **Subharmonicity is preserved by an affine change of variable** `z ↦ a + r z`, `r ≠ 0`.  The
circle of radius `t` about `c` goes to the circle of radius `‖r‖ t` about `a + r c`, rotated by
`arg r`, and rotations do not change circle means. -/
theorem SubharmonicOn.comp_affine {f : ℂ → ℝ} {s : Set ℂ} (hf : SubharmonicOn f s) (a r : ℂ)
    (hr : r ≠ 0) : SubharmonicOn (fun z ↦ f (a + r * z)) ((fun z ↦ a + r * z) ⁻¹' s) := by
  let h : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ r hr).trans (Homeomorph.addLeft a)
  have hh : ⇑h = fun z ↦ a + r * z := by ext z; simp [h]
  have rn : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have key : ∀ c t θ, a + r * circleMap c t θ =
      circleMap (a + r * c) (‖r‖ * t) (θ + Complex.arg r) := by
    intro c t θ
    have e := Complex.norm_mul_exp_arg_mul_I r
    simp only [circleMap, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    linear_combination (-((t : ℂ) * Complex.exp (θ * I))) * e
  refine ⟨hf.cont.comp (by fun_prop) (fun z hz ↦ hz), fun c hc ↦ ?_⟩
  have hc' : a + r * c ∈ interior s := by
    have : c ∈ h ⁻¹' interior s := by rw [h.preimage_interior, hh]; exact hc
    simpa [hh] using this
  obtain ⟨ρ, ρp, hρ⟩ := hf.submean' (a + r * c) hc'
  refine ⟨ρ / ‖r‖, div_pos ρp rn, fun t tp tρ ↦ ?_⟩
  have m := hρ (‖r‖ * t) (mul_pos rn tp) (by rwa [lt_div_iff₀' rn] at tρ)
  simp only [key]
  rw [average_itau_circleMap_add f]
  exact m

end ClassicalAnalysis

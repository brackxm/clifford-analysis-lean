/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceNormalExtension
public import ClassicalAnalysis.SmoothDomain.ParallelVolume

/-!
# The harmonic Hardy space `ℋ₂(Ω⁺)` of a smooth domain

[BDeS08, Remark 9.4, p. 19]: "Let `ℋ₂(Ω⁺)` be the Hardy space of harmonic functions in `Ω⁺` with
a NTBV in `L₂(∂Ω)`. Clearly `H₂(Ω⁺)` is a closed subspace of `ℋ₂(Ω⁺)`."

**Reading.** As for `H₂(Ω^±)` (`CliffordAnalysis/Hardy/HypersurfaceBoundaryValues.lean`), the
non-tangential boundary value in `L₂(∂Ω)` is read as the `L²(∂Ω)` limit of the traces
`ξ ↦ u(ξ − tν(ξ))` on the inner parallel surfaces, and `ℋ₂(Ω⁺)` carries the classical `h²` norm
`‖u‖ = sup_{0 < t ≤ t₀} ‖u(· − tν)‖_{L²(∂Ω)}`, `t₀` the fixed offset radius of `Ω⁺`
(`hardyRadius`). So `ℋ₂(Ω⁺)` is `harmonicHardyInner` of
`CliffordAnalysis/Hardy/HypersurfaceNormalExtension.lean` (coordinates harmonic in `Ω⁺`, with an
interior normal boundary value), normed by `hardyTraceNorm`; "closed" refers to this norm.

* **The norm is finite**: the traces of `u ∈ ℋ₂(Ω⁺)` are bounded in `L²(∂Ω)` for `0 < t ≤ t₀`
  (`bddAbove_norm_innerTrace`): near `t = 0` they converge, on `[t₁, t₀]` they are traces of a
  function continuous on a compact subset of `Ω⁺`. `hardyTraceNorm` is a seminorm on `ℋ₂(Ω⁺)`
  (`hardyTraceSeminorm`) and dominates the boundary value, `‖h‖ ≤ ‖u‖`
  (`norm_le_hardyNorm_of_hasInnerBoundaryValue`).
* **The interior estimate** (`exists_norm_coord_le_hardyNorm`): for every `x ∈ Ω⁺` there is `C`
  with `|u(x)| ≤ C ‖u‖` for all `u ∈ ℋ₂(Ω⁺)`. It is the Clifford-valued case of
  `exists_norm_sq_le_of_harmonicOnNhd`: for `v` harmonic in `Ω⁺` with
  `∫ |v(ζ − sν(ζ))|² dσ(ζ) ≤ B` for `0 < s ≤ t₀`, `|v(x)|² ≤ C B`. Proof: the maximum principle
  on a parallel domain `Ω_c ∋ x` (`abs_le_of_forall_frontier_abs_le`) reduces to points
  `y ∈ ∂Ω_c`; there the mean-value property on a ball `B(y, r)` inside the band
  `Ω_{c−d} ∖ closure Ω_{c+d}` (`exists_parallelDomain_sign`) bounds `|v(y)|²` by
  `|B|⁻¹ ∫_B |v|²` (`norm_sq_le_setIntegral_of_harmonicOnNhd`), and the band estimate
  `∫_B |v|² ≤ C (2d) B` (`ClassicalAnalysis.SmoothDomain.exists_setIntegral_le_parallel`)
  concludes.
* Hence **`hardyTraceNorm` is a norm** on `ℋ₂(Ω⁺)` modulo the values off `Ω⁺`: `‖u‖ = 0` iff
  `u = 0` in `Ω⁺` (`hardyTraceNorm_eq_zero_iff`), and norm convergence implies pointwise
  convergence in `Ω⁺`
  (`tendsto_cliffordCoordinates_of_tendsto_hardyNorm`).
* **`H₂(Ω⁺) ⊆ ℋ₂(Ω⁺)`** (`hardyDomainInner_le_harmonicHardyInner`), and **`H₂(Ω⁺)` is closed in
  `ℋ₂(Ω⁺)`** (`mem_hardyDomainInner_of_tendsto_hardyNorm`, for limits along any filter, and
  `isClosed_hardyDomainInner` for the topology of `hardyTraceSeminorm`): if `u_i ∈ H₂(Ω⁺)` and
  `‖u_i − u‖ → 0` for `u ∈ ℋ₂(Ω⁺)`, the boundary values converge in `L²(∂Ω)`, so the boundary
  value `h` of `u` lies in the closed `H₂⁺(∂Ω)`; `u_i = C[h_i] → C[h]` and `u_i → u` pointwise in
  `Ω⁺`, so `u = C[h]` is monogenic in `Ω⁺`. No uniqueness theorem for the `L²` Dirichlet problem is
  used (compare `mem_hardyDomainInner_of_unique`).

The remark's question whether the orthogonal complement of `H₂(Ω⁺)` in `ℋ₂(Ω⁺)` has a nice
description is left open in the paper; nothing is claimed about it here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff NNReal ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## The mean-value inequality and the interior estimate -/

section InteriorEstimate

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The mean-value inequality for `|v|²`**: a function harmonic in the ball `B(y, r)` of `ℝᵐ`,
`m ≥ 2`, with values in a real Hilbert space and continuous on its closure, satisfies
`|B(y, r)| |v(y)|² ≤ ∫_{B(y, r)} |v|²`. -/
theorem norm_sq_le_setIntegral_of_harmonicOnNhd (hm : 2 ≤ m) {v : E → V} {y : E} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn v (closedBall y r)) (hv : HarmonicOnNhd v (ball y r)) :
    volume.real (ball y r) * ‖v y‖ ^ 2 ≤ ∫ x in ball y r, ‖v x‖ ^ 2 := by
  have hmv := setIntegral_ball_eq_of_harmonicOnNhd hm hr hc hv
  have hiv : IntegrableOn v (ball y r) :=
    (hc.integrableOn_compact (isCompact_closedBall y r)).mono_set ball_subset_closedBall
  have hiv2 : IntegrableOn (fun x => ‖v x‖ ^ 2) (ball y r) :=
    ((hc.norm.pow 2).integrableOn_compact (isCompact_closedBall y r)).mono_set
      ball_subset_closedBall
  have hin : IntegrableOn (fun x => ⟪v y, v x⟫_ℝ) (ball y r) := hiv.const_inner (v y)
  have hfin : volume (ball y r) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : volume.real (ball y r) * ‖v y‖ ^ 2 = ∫ x in ball y r, ⟪v y, v x⟫_ℝ := by
    rw [integral_inner hiv, hmv, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h2 : ∫ x in ball y r, ⟪v y, v x⟫_ℝ ≤ ∫ x in ball y r, (‖v y‖ ^ 2 / 2 + ‖v x‖ ^ 2 / 2) := by
    refine setIntegral_mono_on hin ((integrableOn_const hfin).add (hiv2.div_const 2))
      measurableSet_ball fun x _ => ?_
    have h := real_inner_le_norm (v y) (v x)
    nlinarith [sq_nonneg (‖v y‖ - ‖v x‖)]
  rw [integral_add (integrableOn_const hfin) (hiv2.div_const 2), setIntegral_const,
    integral_div, smul_eq_mul] at h2
  linarith

/-- **The interior estimate for harmonic functions by their parallel traces**: for a smooth domain
`Ω⁺` of `ℝᵐ`, `m ≥ 2`, `t₀ > 0` and `x ∈ Ω⁺` there is `C` such that every `v` harmonic in `Ω⁺`
with values in a real Hilbert space, whose traces satisfy `∫ |v(ζ − sν(ζ))|² dσ(ζ) ≤ B` for
`0 < s ≤ t₀`, has `|v(x)|² ≤ C B`. -/
theorem exists_norm_sq_le_of_harmonicOnNhd (hm : 2 ≤ m) (D : SmoothDomain m) {t₀ : ℝ}
    (ht₀ : 0 < t₀) {x : E} (hx : x ∈ D.inner) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E → V, HarmonicOnNhd v D.inner → ∀ B : ℝ,
      (∀ s, 0 < s → s ≤ t₀ → ∫ ζ, ‖v (ζ - s • D.normal ζ)‖ ^ 2 ∂D.surfaceMeasure ≤ B) →
      ‖v x‖ ^ 2 ≤ C * B := by
  obtain ⟨s₁, hs₁, hs₁1, hs₁L, C₁, hC₁, hvol⟩ := D.exists_setIntegral_le_parallel
  obtain ⟨s₂, hs₂, hs₂L, d₀, hd₀, hsign⟩ := D.exists_parallelDomain_sign
  obtain ⟨s₃, hs₃, hs₃1, hs₃L, hsub3⟩ := D.exists_parallelDomain_subset
  have hL0 : (0 : ℝ) ≤ D.collarLip := D.collarLip.2
  set S := min (min s₁ s₂) (min s₃ t₀)
  have hS : 0 < S := lt_min (lt_min hs₁ hs₂) (lt_min hs₃ ht₀)
  have hS1 : S ≤ s₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hS2 : S ≤ s₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hS3 : S ≤ s₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hSt : S ≤ t₀ := (min_le_right _ _).trans (min_le_right _ _)
  -- a parallel domain containing `x`
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), (D.parallelDomain c).ρ x < 0 ∧ c ∈ Ioc 0 (S / 2) :=
    ((D.tendsto_parallelDomain_ρ x).eventually (gt_mem_nhds hx)).filter_mono
      nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT (half_pos hS))
  obtain ⟨c, hcx, hc0, hcS⟩ := hev.exists
  set d := min (c / 2) d₀
  have hd : 0 < d := lt_min (half_pos hc0) hd₀
  have hdc : d ≤ c / 2 := min_le_left _ _
  set a := c - d
  set b := c + d
  have ha : 0 < a := by simp only [a]; linarith
  have hab : a < b := by simp only [a, b]; linarith
  have hbS : b ≤ S := by simp only [b]; linarith
  have hsL : ∀ s, 0 ≤ s → s ≤ S → |s| * D.collarLip < 1 := fun s hs hsS => by
    rw [abs_of_nonneg hs]
    have : s * D.collarLip ≤ 1 / 2 := le_trans (by gcongr; exact hsS.trans hS1) hs₁L
    linarith
  have hcL := hsL c hc0.le (by linarith)
  -- the parallel surface `∂Ω_c` lies in the band `{ρ_a < 0 < ρ_b} ∩ Ω⁺`
  set Sc := D.parallelMap c '' D.boundary
  have hSc : IsCompact Sc := D.isCompact_boundary.image (D.contDiff_parallelMap c).continuous
  set U := {y | (D.parallelDomain a).ρ y < 0 ∧ 0 < (D.parallelDomain b).ρ y} ∩ D.inner
  have hU : IsOpen U := ((isOpen_lt (D.parallelDomain a).continuous continuous_const).inter
    (isOpen_lt continuous_const (D.parallelDomain b).continuous)).inter D.isOpen_inner
  have hinner : ∀ s, 0 < s → s ≤ S → ∀ ζ ∈ D.boundary, D.parallelMap s ζ ∈ D.inner :=
    fun s hs hsS ζ hζ => (hsub3 s hs (hsS.trans hS3)).1
      (show (D.parallelDomain s).ρ (D.parallelMap s ζ) ≤ 0 by
        rw [D.parallelDomain_ρ_parallelMap (hsL s hs.le hsS)]; exact le_of_eq hζ)
  have hSU : Sc ⊆ U := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hdd : |a - c| ≤ d₀ ∧ |b - c| ≤ d₀ := by
      simp only [a, b]
      rw [show c - d - c = -d by ring, show c + d - c = d by ring, abs_neg, abs_of_pos hd]
      exact ⟨min_le_right _ _, min_le_right _ _⟩
    refine ⟨⟨(hsign ζ hζ c a hc0.le (by linarith) ha.le (by linarith) hdd.1).1
      (by simp only [a]; linarith), (hsign ζ hζ c b hc0.le (by linarith) (by linarith)
      (by linarith) hdd.2).2 (by simp only [b]; linarith)⟩, hinner c hc0 (by linarith) ζ hζ⟩
  obtain ⟨r, hr, hrU⟩ := hSc.exists_cthickening_subset_open hU hSU
  set Vr := volume.real (ball (0 : E) r)
  have hVr : 0 < Vr :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  refine ⟨Vr⁻¹ * (C₁ * (b - a)), by have := hab; positivity, fun v hv B hB => ?_⟩
  have hB0 : 0 ≤ B :=
    (integral_nonneg fun ζ => by positivity).trans (hB c hc0 (by linarith))
  -- the bound on `∂Ω_c`
  have hfront : ∀ y ∈ Sc, ‖v y‖ ^ 2 ≤ Vr⁻¹ * (C₁ * (b - a)) * B := by
    intro y hy
    have hball : closedBall y r ⊆ U := (closedBall_subset_cthickening hy r).trans hrU
    set Kt := closedBall y r ∪
      (fun p : E × ℝ => D.parallelMap p.2 p.1) '' (D.boundary ×ˢ Icc a b)
    have hKt : IsCompact Kt := (isCompact_closedBall y r).union
      ((D.isCompact_boundary.prod isCompact_Icc).image (continuous_fst.sub (continuous_snd.smul
        (D.contDiff_collarField.continuous.comp continuous_fst))))
    have hKin : Kt ⊆ D.inner := union_subset (hball.trans inter_subset_right) (by
      rintro _ ⟨⟨ζ, s⟩, ⟨hζ, hs⟩, rfl⟩
      exact hinner s (ha.trans_le hs.1) (hs.2.trans hbS) ζ hζ)
    have hvc : ContinuousOn (fun z => ‖v z‖ ^ 2) Kt :=
      ((hv.continuousOn.mono hKin).norm.pow 2)
    obtain ⟨g', hg'⟩ := ContinuousMap.exists_restrict_eq hKt.isClosed
      ⟨Kt.domRestrict (fun z => ‖v z‖ ^ 2), hvc.domRestrict⟩
    set g : E → ℝ := fun z => |g' z|
    have hgK : ∀ z ∈ Kt, g z = ‖v z‖ ^ 2 := fun z hz => by
      have h : g' z = ‖v z‖ ^ 2 := by
        simpa using congrArg (fun F : C(Kt, ℝ) => F ⟨z, hz⟩) hg'
      simp only [g, h, abs_pow, abs_norm]
    have hgc : Continuous g := continuous_abs.comp g'.continuous
    have hg0 : ∀ z, 0 ≤ g z := fun z => abs_nonneg _
    have hRband : ∀ z ∈ ball y r,
        (D.parallelDomain a).ρ z < 0 ∧ 0 < (D.parallelDomain b).ρ z :=
      fun z hz => (hball (ball_subset_closedBall hz)).1
    have htr : ∀ s ∈ Icc a b, ∫ ζ, g (ζ - s • D.normal ζ) ∂D.surfaceMeasure ≤ B := by
      intro s hs
      have heq : ∫ ζ, g (ζ - s • D.normal ζ) ∂D.surfaceMeasure =
          ∫ ζ, ‖v (ζ - s • D.normal ζ)‖ ^ 2 ∂D.surfaceMeasure :=
        integral_congr_ae (D.ae_mem_boundary.mono fun ζ hζ => hgK _
          (Or.inr ⟨(ζ, s), ⟨hζ, hs⟩, D.parallelMap_of_mem_boundary hζ s⟩))
      rw [heq]
      exact hB s (ha.trans_le hs.1) (hs.2.trans (hbS.trans hSt))
    have hI := hvol a b ha.le hab (hbS.trans hS1) (ball y r) measurableSet_ball hRband g hgc
      hg0 B htr
    have hmv := norm_sq_le_setIntegral_of_harmonicOnNhd hm hr
      (hv.continuousOn.mono (hball.trans inter_subset_right))
      (hv.mono (ball_subset_closedBall.trans (hball.trans inter_subset_right)))
    have heqI : ∫ z in ball y r, ‖v z‖ ^ 2 = ∫ z in ball y r, g z :=
      setIntegral_congr_fun measurableSet_ball fun z hz =>
        (hgK z (Or.inl (ball_subset_closedBall hz))).symm
    have hVy : volume.real (ball y r) = Vr := by
      simp only [Vr, Measure.real, Measure.addHaar_ball_center]
    rw [hVy, heqI] at hmv
    have h3 : Vr * ‖v y‖ ^ 2 ≤ C₁ * (b - a) * B := hmv.trans hI
    calc ‖v y‖ ^ 2 = Vr⁻¹ * (Vr * ‖v y‖ ^ 2) := by field_simp
      _ ≤ Vr⁻¹ * (C₁ * (b - a) * B) := by gcongr
      _ = Vr⁻¹ * (C₁ * (b - a)) * B := by ring
  -- the maximum principle on `Ω_c`
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hclos : closure (D.parallelDomain c).inner ⊆ D.inner := by
    rw [(D.parallelDomain c).closure_inner]
    exact (hsub3 c hc0 (by linarith)).1
  have hfr : frontier (D.parallelDomain c).inner = Sc := by
    rw [(D.parallelDomain c).frontier_inner, D.parallelDomain_boundary hcL]
  set M := Real.sqrt (Vr⁻¹ * (C₁ * (b - a)) * B)
  set w : E → ℝ := fun z => ⟪v x, v z⟫_ℝ
  have hw : HarmonicOnNhd w (D.parallelDomain c).inner :=
    (hv.mono (subset_closure.trans hclos)).comp_CLM (innerSL ℝ (v x))
  have hwc : ContinuousOn w (closure (D.parallelDomain c).inner) :=
    (continuous_const.inner continuous_id).comp_continuousOn (hv.continuousOn.mono hclos)
  have hM : ∀ z ∈ frontier (D.parallelDomain c).inner, |w z| ≤ ‖v x‖ * M := fun z hz => by
    rw [hfr] at hz
    calc |w z| ≤ ‖v x‖ * ‖v z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v x‖ * M := by
        gcongr
        exact Real.le_sqrt_of_sq_le (hfront z hz)
  have hmax := abs_le_of_forall_frontier_abs_le (D.parallelDomain c).isOpen_inner
    (D.parallelDomain c).isBounded_inner hwc hw hM (subset_closure hcx)
  have h1 : ‖v x‖ ^ 2 ≤ ‖v x‖ * M := by
    have : |w x| = ‖v x‖ ^ 2 := by
      simp only [w, real_inner_self_eq_norm_sq, abs_pow, abs_norm]
    rw [← this]; exact hmax
  have h2 : ‖v x‖ ≤ M := by
    rcases (norm_nonneg (v x)).eq_or_lt with h | h
    · rw [← h]; exact Real.sqrt_nonneg _
    · nlinarith
  calc ‖v x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = Vr⁻¹ * (C₁ * (b - a)) * B := Real.sq_sqrt (by have := hab; positivity)

end InteriorEstimate

/-! ## The `h²` norm on `ℋ₂(Ω⁺)` -/

section HarmonicHardyNorm

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))

variable (D) in
/-- **The offset radius** `t₀` of `Ω⁺`: for `0 < t ≤ t₀` and `ξ ∈ ∂Ω`, `ξ ∓ tν(ξ) ∈ Ω^±`
(a fixed choice from `exists_offset_mem_domain`). The `h²` norm is the supremum of the traces
over `0 < t ≤ t₀`. -/
def hardyRadius : ℝ := (exists_offset_mem_domain (D := D)).choose

/-- The offset radius is positive. -/
theorem hardyRadius_pos : 0 < hardyRadius D := (exists_offset_mem_domain (D := D)).choose_spec.1

/-- For `0 < t ≤ t₀` the inner parallel surface lies in `Ω⁺`. -/
theorem sub_smul_normal_mem_inner {ξ : 𝔼} (hξ : ξ ∈ D.boundary) {t : ℝ} (ht : 0 < t)
    (htt : t ≤ hardyRadius D) : ξ - t • D.normal ξ ∈ D.inner := by
  have h := ((exists_offset_mem_domain (D := D)).choose_spec.2 ξ hξ t ht htt).1
  rwa [domainInner, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] at h

/-- The coordinates of `F` in `ℝ^{2^{n+1}}` with the Euclidean norm, on the inner product model
of `ℝ^{n+1}`: `y ↦ κ(F(y))`. -/
def cliffordEuclideanCoordsL2 (F : EuclideanPoint (n + 1) → 𝔸) (y : 𝔼) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  κ (F (𝔢 y))

/-- The Euclidean coordinates of a function of `ℋ₂(Ω⁺)` are harmonic in `Ω⁺`. -/
theorem harmonicOnNhd_cliffordEuclideanCoordsL2 {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : F ∈ harmonicHardyInner D) : HarmonicOnNhd (cliffordEuclideanCoordsL2 F) D.inner :=
  hF.1.comp_CLM (cliffordCoordinatesEuclideanEquiv (n + 1) :
    EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanSpace ℝ (Finset (Fin (n + 1))))

/-- The traces on `0 < t ≤ t₀` of a function continuous in `Ω⁺` are square integrable. -/
theorem memLp_innerTrace_of_continuousOn {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : ContinuousOn (cliffordCoordinates F) (domainInner D)) {t : ℝ} (ht : 0 < t)
    (htt : t ≤ hardyRadius D) :
    MemLp (fun ξ => κ (innerTrace D F t ξ)) 2 D.surfaceMeasure := by
  refine memLp_of_continuousOn (hF.comp ((𝔢).continuous.comp_continuousOn
    (continuousOn_offset (-t) |>.congr fun ξ _ => ?_)) fun ξ hξ => ?_)
  · simp only [neg_smul, sub_eq_add_neg]
  · exact ((exists_offset_mem_domain (D := D)).choose_spec.2 ξ hξ t ht htt).1

/-- The coordinates of a function of `ℋ₂(Ω⁺)` are continuous in `Ω⁺`. -/
theorem continuousOn_cliffordCoordinates_of_mem {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : F ∈ harmonicHardyInner D) :
    ContinuousOn (cliffordCoordinates F) (domainInner D) :=
  continuousOn_cliffordCoordinates_of_harmonicOnNhd hF.1

/-- **The trace norms as integrals**: `‖u(· − tν)‖² = ∫ |u(ζ − tν(ζ))|² dσ(ζ)` for `0 < t ≤ t₀`. -/
theorem norm_boundaryL2_innerTrace_sq {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : F ∈ harmonicHardyInner D) {t : ℝ} (ht : 0 < t) (htt : t ≤ hardyRadius D) :
    ‖boundaryL2 D (innerTrace D F t)‖ ^ 2 =
      ∫ ζ, ‖cliffordEuclideanCoordsL2 F (ζ - t • D.normal ζ)‖ ^ 2 ∂D.surfaceMeasure :=
  norm_boundaryL2_sq (memLp_innerTrace_of_continuousOn
    (continuousOn_cliffordCoordinates_of_mem hF) ht htt)

/-- **The traces of a function of `ℋ₂(Ω⁺)` are bounded** in `L²(∂Ω)` for `0 < t ≤ t₀`: near
`t = 0` they converge to the boundary value, and for `t₁ ≤ t ≤ t₀` they are traces of a function
continuous on a compact subset of `Ω⁺`. -/
theorem bddAbove_norm_innerTrace {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : F ∈ harmonicHardyInner D) :
    BddAbove (range fun t : Ioc 0 (hardyRadius D) => ‖boundaryL2 D (innerTrace D F t)‖) := by
  obtain ⟨h, hh⟩ := hF.2
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖boundaryL2 D (innerTrace D F t)‖ < ‖h‖ + 1 :=
    hh.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set K := (fun p : 𝔼 × ℝ => p.1 - p.2 • D.normal p.1) '' (D.boundary ×ˢ Icc u (hardyRadius D))
  have hKc : IsCompact K := by
    refine (D.isCompact_boundary.prod isCompact_Icc).image_of_continuousOn ?_
    refine continuousOn_fst.sub (continuousOn_snd.smul ?_)
    exact (D.continuousOn_normal.mono fun ζ hζ => D.gradient_ne_zero ζ hζ).comp continuousOn_fst
      fun p hp => hp.1
  have hKin : K ⊆ D.inner := by
    rintro _ ⟨⟨ζ, t⟩, ⟨hζ, ht⟩, rfl⟩
    exact sub_smul_normal_mem_inner hζ (lt_of_lt_of_le hu ht.1) ht.2
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    ((harmonicOnNhd_cliffordEuclideanCoordsL2 hF).continuousOn.mono hKin)
  refine ⟨max (‖h‖ + 1) (measureUnivNNReal D.surfaceMeasure ^ (2 : ℝ≥0∞).toReal⁻¹ * max M 0),
    ?_⟩
  rintro _ ⟨⟨t, ht0, htt⟩, rfl⟩
  by_cases htu : t < u
  · exact (le_of_lt (hsub ⟨ht0, htu⟩)).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    refine Lp.norm_le_of_ae_bound (le_max_right _ _) ?_
    have hm := memLp_innerTrace_of_continuousOn (continuousOn_cliffordCoordinates_of_mem hF)
      ht0 htt
    filter_upwards [boundaryL2_ae_eq hm, D.ae_mem_boundary] with ζ h1 hζ
    rw [h1]
    exact (hM _ ⟨(ζ, t), ⟨hζ, not_lt.1 htu, htt⟩, rfl⟩).trans (le_max_left _ _)

variable (D) in
/-- **The `h²` norm** of `u` on `Ω⁺`: `sup_{0 < t ≤ t₀} ‖u(· − tν)‖_{L²(∂Ω)}`. -/
def hardyTraceNorm (F : EuclideanPoint (n + 1) → 𝔸) : ℝ :=
  ⨆ t : Ioc 0 (hardyRadius D), ‖boundaryL2 D (innerTrace D F t)‖

/-- The `h²` norm is nonnegative. -/
theorem hardyTraceNorm_nonneg (F : EuclideanPoint (n + 1) → 𝔸) : 0 ≤ hardyTraceNorm D F :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-- Each trace norm is at most the `h²` norm. -/
theorem norm_boundaryL2_innerTrace_le_hardyNorm {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : F ∈ harmonicHardyInner D) {t : ℝ} (ht : 0 < t) (htt : t ≤ hardyRadius D) :
    ‖boundaryL2 D (innerTrace D F t)‖ ≤ hardyTraceNorm D F :=
  le_ciSup (f := fun t : Ioc 0 (hardyRadius D) => ‖boundaryL2 D (innerTrace D F t)‖)
    (bddAbove_norm_innerTrace hF) ⟨t, ht, htt⟩

/-- The `h²` norm is the least bound of the trace norms. -/
theorem hardyTraceNorm_le {F : EuclideanPoint (n + 1) → 𝔸} {M : ℝ}
    (hM : ∀ t, 0 < t → t ≤ hardyRadius D → ‖boundaryL2 D (innerTrace D F t)‖ ≤ M) :
    hardyTraceNorm D F ≤ M := by
  have : Nonempty (Ioc 0 (hardyRadius D)) := ⟨⟨hardyRadius D, hardyRadius_pos, le_rfl⟩⟩
  exact ciSup_le fun t => hM t t.2.1 t.2.2

/-- The trace of a sum, for functions continuous in `Ω⁺`. -/
theorem boundaryL2_innerTrace_add {F G : EuclideanPoint (n + 1) → 𝔸}
    (hF : ContinuousOn (cliffordCoordinates F) (domainInner D))
    (hG : ContinuousOn (cliffordCoordinates G) (domainInner D)) {t : ℝ} (ht : 0 < t)
    (htt : t ≤ hardyRadius D) :
    boundaryL2 D (innerTrace D (F + G) t) =
      boundaryL2 D (innerTrace D F t) + boundaryL2 D (innerTrace D G t) :=
  boundaryL2_add (memLp_innerTrace_of_continuousOn hF ht htt)
    (memLp_innerTrace_of_continuousOn hG ht htt)

/-- The trace of a real multiple, for functions continuous in `Ω⁺`. -/
theorem boundaryL2_innerTrace_smul {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : ContinuousOn (cliffordCoordinates F) (domainInner D)) (c : ℝ) {t : ℝ} (ht : 0 < t)
    (htt : t ≤ hardyRadius D) :
    boundaryL2 D (innerTrace D (c • F) t) = c • boundaryL2 D (innerTrace D F t) :=
  boundaryL2_smul c (memLp_innerTrace_of_continuousOn hF ht htt)

/-- **The triangle inequality** for the `h²` norm on `ℋ₂(Ω⁺)`. -/
theorem hardyTraceNorm_add_le {F G : EuclideanPoint (n + 1) → 𝔸} (hF : F ∈ harmonicHardyInner D)
    (hG : G ∈ harmonicHardyInner D) :
    hardyTraceNorm D (F + G) ≤ hardyTraceNorm D F + hardyTraceNorm D G := by
  refine hardyTraceNorm_le fun t ht htt => ?_
  rw [boundaryL2_innerTrace_add (continuousOn_cliffordCoordinates_of_mem hF)
    (continuousOn_cliffordCoordinates_of_mem hG) ht htt]
  exact (norm_add_le _ _).trans (add_le_add (norm_boundaryL2_innerTrace_le_hardyNorm hF ht htt)
    (norm_boundaryL2_innerTrace_le_hardyNorm hG ht htt))

/-- **Homogeneity** of the `h²` norm on `ℋ₂(Ω⁺)`. -/
theorem hardyTraceNorm_smul {F : EuclideanPoint (n + 1) → 𝔸} (hF : F ∈ harmonicHardyInner D)
    (c : ℝ) : hardyTraceNorm D (c • F) = |c| * hardyTraceNorm D F := by
  have hc := continuousOn_cliffordCoordinates_of_mem hF
  have heq : ∀ t : Ioc 0 (hardyRadius D), ‖boundaryL2 D (innerTrace D (c • F) t)‖ =
      |c| * ‖boundaryL2 D (innerTrace D F t)‖ := fun t => by
    rw [boundaryL2_innerTrace_smul hc c t.2.1 t.2.2, norm_smul, Real.norm_eq_abs]
  rw [hardyTraceNorm, hardyTraceNorm, funext heq, Real.mul_iSup_of_nonneg (abs_nonneg c)]

variable (D) in
/-- **The `h²` seminorm on `ℋ₂(Ω⁺)`**; it vanishes exactly on the functions vanishing in `Ω⁺`
(`hardyTraceNorm_eq_zero_iff`). -/
def hardyTraceSeminorm : Seminorm ℝ (harmonicHardyInner D) :=
  Seminorm.of (fun F => hardyTraceNorm D F) (fun F G => hardyTraceNorm_add_le F.2 G.2)
    (fun c F => by rw [Real.norm_eq_abs]; exact hardyTraceNorm_smul F.2 c)

/-- The `h²` seminorm is the `h²` norm of the underlying function; true by `rfl`. -/
theorem hardyTraceSeminorm_apply (F : harmonicHardyInner D) :
    hardyTraceSeminorm D F = hardyTraceNorm D (F : EuclideanPoint (n + 1) → 𝔸) := rfl

/-- **The boundary value is dominated by the `h²` norm**: `‖h‖ ≤ ‖u‖` for `u ∈ ℋ₂(Ω⁺)` with
interior normal boundary value `h`. -/
theorem norm_le_hardyNorm_of_hasInnerBoundaryValue {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : F ∈ harmonicHardyInner D) {h : HypersurfaceL2 D} (hh : HasInnerBoundaryValue D F h) :
    ‖h‖ ≤ hardyTraceNorm D F := by
  refine le_of_tendsto hh.norm ?_
  filter_upwards [Ioc_mem_nhdsGT hardyRadius_pos] with t ht
  exact norm_boundaryL2_innerTrace_le_hardyNorm hF ht.1 ht.2

/-- **The interior estimate** in `ℋ₂(Ω⁺)` [BDeS08, Remark 9.4]: for every `x ∈ Ω⁺` there is `C`
with `|u(x)| ≤ C ‖u‖` for all `u ∈ ℋ₂(Ω⁺)` (`exists_norm_sq_le_of_harmonicOnNhd`). -/
theorem exists_norm_coord_le_hardyNorm (hn : 2 ≤ n + 1) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F ∈ harmonicHardyInner D,
      ‖κ (F x)‖ ≤ C * hardyTraceNorm D F := by
  obtain ⟨C, hC, hest⟩ := exists_norm_sq_le_of_harmonicOnNhd
    (V := EuclideanSpace ℝ (Finset (Fin (n + 1)))) hn D hardyRadius_pos (x := (𝔢).symm x) hx
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun F hF => ?_⟩
  have h := hest (cliffordEuclideanCoordsL2 F) (harmonicOnNhd_cliffordEuclideanCoordsL2 hF)
    (hardyTraceNorm D F ^ 2) fun s hs hss => by
      rw [← norm_boundaryL2_innerTrace_sq hF hs hss]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_boundaryL2_innerTrace_le_hardyNorm hF hs hss) 2
  have hxx : cliffordEuclideanCoordsL2 F ((𝔢).symm x) = κ (F x) := by
    simp only [cliffordEuclideanCoordsL2, ContinuousLinearEquiv.apply_symm_apply]
  rw [hxx] at h
  calc ‖κ (F x)‖ = Real.sqrt (‖κ (F x)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * hardyTraceNorm D F ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt C * hardyTraceNorm D F := by
      rw [Real.sqrt_mul hC, Real.sqrt_sq (hardyTraceNorm_nonneg F)]

/-- **`hardyTraceNorm` is a norm on `ℋ₂(Ω⁺)`**: `‖u‖ = 0` if and only if `u = 0` in `Ω⁺`. -/
theorem hardyTraceNorm_eq_zero_iff (hn : 2 ≤ n + 1) {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : F ∈ harmonicHardyInner D) : hardyTraceNorm D F = 0 ↔ EqOn F 0 (domainInner D) := by
  constructor
  · intro h0 x hx
    obtain ⟨C, -, hC⟩ := exists_norm_coord_le_hardyNorm hn hx
    have h1 := hC F hF
    rw [h0, mul_zero] at h1
    exact (cliffordEuclideanCoord (n + 1)).injective (by
      rw [Pi.zero_apply, map_zero]; exact norm_le_zero_iff.1 h1)
  · intro h0
    refine le_antisymm (hardyTraceNorm_le fun t ht htt => ?_) (hardyTraceNorm_nonneg F)
    have : boundaryL2 D (innerTrace D F t) = 0 := by
      rw [← boundaryL2_zero_fun (D := D)]
      refine boundaryL2_congr fun ξ hξ => ?_
      have hin : 𝔢 (ξ - t • D.normal ξ) ∈ domainInner D :=
        ((exists_offset_mem_domain (D := D)).choose_spec.2 ξ hξ t ht htt).1
      exact h0 hin
    rw [this, norm_zero]

/-- **Norm convergence implies pointwise convergence in `Ω⁺`**, in coordinates. -/
theorem tendsto_cliffordCoordinates_of_tendsto_hardyNorm (hn : 2 ≤ n + 1) {ι : Type*}
    {l : Filter ι} {u : ι → EuclideanPoint (n + 1) → 𝔸} (hu : ∀ i, u i ∈ harmonicHardyInner D)
    {F : EuclideanPoint (n + 1) → 𝔸} (hF : F ∈ harmonicHardyInner D)
    (hlim : Tendsto (fun i => hardyTraceNorm D (u i - F)) l (𝓝 0)) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    Tendsto (fun i => cliffordCoordinates (u i) x) l (𝓝 (cliffordCoordinates F x)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_le_hardyNorm hn hx
  have hκ : Tendsto (fun i => κ (u i x)) l (𝓝 (κ (F x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by
      simpa using hlim.const_mul C)
    have := hC (u i - F) (Submodule.sub_mem _ (hu i) hF)
    rwa [Pi.sub_apply, map_sub] at this
  have hc := ((cliffordCoordinatesEuclideanEquiv (n + 1)).symm.continuous.tendsto _).comp hκ
  simpa [Function.comp_def, cliffordEuclideanCoord_apply, cliffordCoordinates_apply] using hc

/-- Interior normal boundary values subtract, for functions continuous in `Ω⁺`. -/
theorem HasInnerBoundaryValue.sub_of_continuousOn {F G : EuclideanPoint (n + 1) → 𝔸}
    {g₁ g₂ : HypersurfaceL2 D} (hF : ContinuousOn (cliffordCoordinates F) (domainInner D))
    (hG : ContinuousOn (cliffordCoordinates G) (domainInner D))
    (h₁ : HasInnerBoundaryValue D F g₁) (h₂ : HasInnerBoundaryValue D G g₂) :
    HasInnerBoundaryValue D (F - G) (g₁ - g₂) := by
  have hG' : ContinuousOn (cliffordCoordinates ((-1 : ℝ) • G)) (domainInner D) := by
    have : cliffordCoordinates ((-1 : ℝ) • G) = (-1 : ℝ) • cliffordCoordinates G :=
      funext fun y => by simp [cliffordCoordinates]
    rw [this]; exact hG.const_smul _
  have h := h₁.add_of_continuousOn hF hG' (h₂.const_smul_of_continuousOn hG (-1))
  simpa [sub_eq_add_neg] using h

/-! ## `H₂(Ω⁺)` is a closed subspace of `ℋ₂(Ω⁺)` -/

/-- **`H₂(Ω⁺)` is closed in `ℋ₂(Ω⁺)`** [BDeS08, Remark 9.4]: a function `u ∈ ℋ₂(Ω⁺)` that is a
limit in the `h²` norm of functions `u_i ∈ H₂(Ω⁺)` (along any non-trivial filter) lies in
`H₂(Ω⁺)`. The boundary values `h_i → h` in `L²(∂Ω)` (`‖h_i − h‖ ≤ ‖u_i − u‖`), so `h ∈ H₂⁺(∂Ω)`;
in `Ω⁺`, `u_i = C[h_i] → C[h]` and `u_i → u` pointwise, so `u = C[h]` is monogenic. -/
theorem mem_hardyDomainInner_of_tendsto_hardyNorm (hn : 2 ≤ n + 1) {ι : Type*} {l : Filter ι}
    [l.NeBot] {u : ι → EuclideanPoint (n + 1) → 𝔸} (hu : ∀ i, u i ∈ hardyDomainInner D)
    {F : EuclideanPoint (n + 1) → 𝔸} (hF : F ∈ harmonicHardyInner D)
    (hlim : Tendsto (fun i => hardyTraceNorm D (u i - F)) l (𝓝 0)) : F ∈ hardyDomainInner D := by
  have hu' : ∀ i, u i ∈ harmonicHardyInner D := fun i =>
    hardyDomainInner_le_harmonicHardyInner (hu i)
  obtain ⟨h, hh⟩ := hF.2
  choose hb hhb using fun i => (hu i).2
  -- the boundary values converge
  have hbl : Tendsto hb l (𝓝 h) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim
    exact norm_le_hardyNorm_of_hasInnerBoundaryValue (Submodule.sub_mem _ (hu' i) hF)
      ((hhb i).sub_of_continuousOn (continuousOn_cliffordCoordinates_of_mem (hu' i))
        (continuousOn_cliffordCoordinates_of_mem hF) hh)
  have hplus : h ∈ hardyPlusBoundary D :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hbl
      (Eventually.of_forall fun i => (hhb i).mem_hardyPlusBoundary hn (hu i).1)
  -- `u = C[h]` in `Ω⁺`
  have heq : EqOn F (hypersurfaceCauchyL2 D h) (domainInner D) := fun x hx => by
    have hx' := notMem_domainBoundary_of_mem_domainInner D hx
    have h1 := tendsto_cliffordCoordinates_of_tendsto_hardyNorm hn hu' hF hlim hx
    have h2 : Tendsto (fun i => cliffordCoordinates (u i) x) l
        (𝓝 (cliffordCoordinates (hypersurfaceCauchyL2 D h) x)) := by
      rw [← hypersurfaceCauchyEvalL2_apply D hx']
      refine (((hypersurfaceCauchyEvalL2 D hx').continuous.tendsto h).comp hbl).congr
        fun i => ?_
      simp only [Function.comp_apply, hypersurfaceCauchyEvalL2_apply, cliffordCoordinates_apply]
      rw [← (hhb i).eq_hypersurfaceCauchyL2 (hu i).1 hx]
    exact (euclideanCliffordCoordinateEquiv (n + 1)).injective (tendsto_nhds_unique h1 h2)
  exact ⟨(smoothMonogenicOnNhd_congr (isOpen_domainInner D) heq).2
    (smoothMonogenicOnNhd_hypersurfaceCauchyL2_domainInner hn h), h, hh⟩

/-- **`H₂(Ω⁺)` is a closed subspace of `ℋ₂(Ω⁺)`** [BDeS08, Remark 9.4], for the topology of the
`h²` seminorm `hardyTraceSeminorm`. -/
theorem isClosed_hardyDomainInner (hn : 2 ≤ n + 1) :
    letI := (hardyTraceSeminorm D).toAddGroupSeminorm.toSeminormedAddCommGroup
    IsClosed {F : harmonicHardyInner D |
      (F : EuclideanPoint (n + 1) → 𝔸) ∈ hardyDomainInner D} := by
  let := (hardyTraceSeminorm D).toAddGroupSeminorm.toSeminormedAddCommGroup
  refine IsSeqClosed.isClosed fun u F hu hlim => ?_
  refine mem_hardyDomainInner_of_tendsto_hardyNorm hn (l := atTop) hu F.2 ?_
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim
  exact hlim

end HarmonicHardyNorm

end CliffordAnalysis

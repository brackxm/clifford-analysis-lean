/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Bounded domains with a smooth defining function

A `SmoothDomain m` is a smooth `ρ : ℝᵐ → ℝ` with `{ρ ≤ 1}` compact, nonvanishing gradient on
`{ρ = 0}` and `{ρ < 0}` nonempty. Its interior domain `inner = {ρ < 0}`, exterior domain
`outer = {ρ > 0}` and boundary `boundary = {ρ = 0}`; the outward unit normal
`normal x = ‖∇ρ x‖⁻¹ • ∇ρ x`.

* Topology: `inner`, `outer` open, `boundary` compact, `closure inner = {ρ ≤ 0}`,
  `closure outer = {ρ ≥ 0}`, `frontier inner = boundary`, the boundary nonempty for `m ≥ 1`.
* The collar (`exists_collar`): `‖∇ρ‖ ≥ c > 0` on `{|ρ| ≤ δ}`; every open `U ⊇ ∂Ω` contains a
  collar `{|ρ| ≤ δ}` (`exists_abs_le_subset`).
* The normal: `‖ν‖ = 1` and `ν` smooth on the open set `{∇ρ ≠ 0}` (`exists_unit_extension`),
  `⟪ν, ∇ρ⟫ = ‖∇ρ‖`.
* Curvature bounds on the boundary (`exists_abs_inner_normal_le`, `exists_normal_lipschitz`):
  `|⟪ν ζ, ξ − ζ⟫| ≤ C ‖ξ − ζ‖²`, `‖ν ξ − ν ζ‖ ≤ L ‖ξ − ζ‖`, from a second-order Taylor bound
  with a Lipschitz gradient (`exists_taylor_bound`).
* Normal offsets (`exists_normal_offset`): `ξ − t ν ξ ∈ inner`, `ξ + t ν ξ ∈ outer` for
  `0 < t ≤ t₀`, uniformly in `ξ ∈ boundary`, and the non-tangential separation
  `‖(ξ ∓ t ν ξ) − ζ‖ ≥ c' max t ‖ξ − ζ‖` (`exists_normal_offset_separation`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology InnerProductSpace
open scoped ContDiff

namespace ClassicalAnalysis

/-- A bounded domain of `ℝᵐ` given by a smooth defining function: `ρ` smooth, `{ρ ≤ 1}` compact,
`∇ρ ≠ 0` on `{ρ = 0}` and `{ρ < 0}` nonempty. -/
structure SmoothDomain (m : ℕ) where
  /-- The defining function. -/
  ρ : EuclideanSpace ℝ (Fin m) → ℝ
  /-- The defining function is smooth. -/
  contDiff : ContDiff ℝ ∞ ρ
  /-- The sublevel set `{ρ ≤ 1}` is compact. -/
  isCompact_le_one : IsCompact {x | ρ x ≤ 1}
  /-- The gradient does not vanish on the boundary `{ρ = 0}`. -/
  gradient_ne_zero : ∀ x, ρ x = 0 → gradient ρ x ≠ 0
  /-- The interior domain is nonempty. -/
  exists_neg : ∃ x, ρ x < 0

namespace SmoothDomain

variable {m : ℕ} (D : SmoothDomain m)

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The interior domain `Ω⁺ = {ρ < 0}`. -/
def inner : Set E := {x | D.ρ x < 0}

/-- The exterior domain `Ω⁻ = {ρ > 0}`. -/
def outer : Set E := {x | 0 < D.ρ x}

/-- The boundary `∂Ω = {ρ = 0}`. -/
def boundary : Set E := {x | D.ρ x = 0}

/-- The outward unit normal `ν x = ‖∇ρ x‖⁻¹ • ∇ρ x` (zero where `∇ρ x = 0`). -/
def normal (x : E) : E := ‖gradient D.ρ x‖⁻¹ • gradient D.ρ x

/-! ## Basic regularity and topology -/

/-- The defining function is continuous. -/
theorem continuous : Continuous D.ρ := D.contDiff.continuous

/-- The defining function is differentiable. -/
theorem differentiable : Differentiable ℝ D.ρ := D.contDiff.differentiable (by simp)

/-- `ρ` has derivative `⟪∇ρ x, ·⟫` at every point. -/
theorem hasGradientAt (x : E) : HasGradientAt D.ρ (gradient D.ρ x) x :=
  (D.differentiable x).hasGradientAt

/-- The gradient is smooth. -/
theorem contDiff_gradient : ContDiff ℝ ∞ (gradient D.ρ) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ D.ρ) := D.contDiff.fderiv_right (by simp)
  have : gradient D.ρ = fun x => (toDual ℝ E).symm (fderiv ℝ D.ρ x) := rfl
  rw [this]
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp h

/-- The gradient is continuous. -/
theorem continuous_gradient : Continuous (gradient D.ρ) := D.contDiff_gradient.continuous

/-- `fderiv ρ x v = ⟪∇ρ x, v⟫`. -/
theorem fderiv_apply (x v : E) : fderiv ℝ D.ρ x v = ⟪gradient D.ρ x, v⟫_ℝ := by
  simp [gradient]

/-- The interior domain is open. -/
theorem isOpen_inner : IsOpen D.inner := isOpen_lt D.continuous continuous_const

/-- The exterior domain is open. -/
theorem isOpen_outer : IsOpen D.outer := isOpen_lt continuous_const D.continuous

/-- The boundary is closed. -/
theorem isClosed_boundary : IsClosed D.boundary := isClosed_eq D.continuous continuous_const

/-- The sublevel sets `{ρ ≤ t}`, `t ≤ 1`, are compact. -/
theorem isCompact_le {t : ℝ} (ht : t ≤ 1) : IsCompact {x | D.ρ x ≤ t} :=
  D.isCompact_le_one.of_isClosed_subset (isClosed_le D.continuous continuous_const)
    fun _ hx => le_trans (show _ ≤ t from hx) ht

/-- The boundary is compact. -/
theorem isCompact_boundary : IsCompact D.boundary :=
  (D.isCompact_le zero_le_one).of_isClosed_subset D.isClosed_boundary fun _ hx => le_of_eq hx

/-- The interior domain is bounded. -/
theorem isBounded_inner : Bornology.IsBounded D.inner :=
  (D.isCompact_le zero_le_one).isBounded.subset fun x (hx : D.ρ x < 0) =>
    show D.ρ x ≤ 0 from hx.le

/-- The interior domain is nonempty. -/
theorem nonempty_inner : D.inner.Nonempty := D.exists_neg

/-- The set `{∇ρ ≠ 0}` is open. -/
theorem isOpen_gradient_ne_zero : IsOpen {x : E | gradient D.ρ x ≠ 0} :=
  isOpen_ne_fun D.continuous_gradient continuous_const

/-- The set `{|ρ| ≤ t}` is compact for `t ≤ 1`. -/
theorem isCompact_abs_le {t : ℝ} (ht : t ≤ 1) : IsCompact {x | |D.ρ x| ≤ t} :=
  (D.isCompact_le ht).of_isClosed_subset
    (isClosed_le (continuous_abs.comp D.continuous) continuous_const)
    fun x (hx : |D.ρ x| ≤ t) => show D.ρ x ≤ t from (le_abs_self _).trans hx

/-- **The collar**: there are `δ ∈ (0, 1]` and `c > 0` with `‖∇ρ x‖ ≥ c` whenever `|ρ x| ≤ δ`. -/
theorem exists_collar :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∃ c, 0 < c ∧ ∀ x, |D.ρ x| ≤ δ → c ≤ ‖gradient D.ρ x‖ := by
  -- the critical points in `{ρ ≤ 1}` stay away from the boundary
  set K : Set E := {x | D.ρ x ≤ 1} ∩ {x | gradient D.ρ x = 0}
  have hK : IsCompact K := D.isCompact_le_one.inter_right
    (isClosed_eq D.continuous_gradient continuous_const)
  obtain ⟨η, hη, hηK⟩ : ∃ η, 0 < η ∧ ∀ x ∈ K, η ≤ |D.ρ x| := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn h (continuous_abs.comp D.continuous).continuousOn
    refine ⟨|D.ρ x₀|, abs_pos.2 fun h0 => D.gradient_ne_zero x₀ h0 hx₀.2, fun x hx => hmin hx⟩
  set δ := min (η / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hS : IsCompact {x | |D.ρ x| ≤ δ} := D.isCompact_abs_le hδ1
  have hne : ∀ x, |D.ρ x| ≤ δ → gradient D.ρ x ≠ 0 := by
    intro x hx h0
    have h1 : D.ρ x ≤ 1 := (le_abs_self _).trans (hx.trans hδ1)
    have := hηK x ⟨h1, h0⟩
    have : δ ≤ η / 2 := min_le_left _ _
    linarith
  refine ⟨δ, hδ, hδ1, ?_⟩
  rcases ({x | |D.ρ x| ≤ δ} : Set E).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have : x ∈ ({x | |D.ρ x| ≤ δ} : Set E) := hx
    simp [h] at this
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn h
    (continuous_norm.comp D.continuous_gradient).continuousOn
  exact ⟨‖gradient D.ρ x₀‖, norm_pos_iff.2 (hne x₀ hx₀), fun x hx => hmin hx⟩

/-! ## The unit normal -/

/-- `‖ν x‖ = 1` where `∇ρ x ≠ 0`. -/
theorem norm_normal {x : E} (hx : gradient D.ρ x ≠ 0) : ‖D.normal x‖ = 1 := by
  rw [normal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- `‖ν x‖ ≤ 1` everywhere. -/
theorem norm_normal_le (x : E) : ‖D.normal x‖ ≤ 1 := by
  by_cases hx : gradient D.ρ x = 0
  · simp [normal, hx]
  · exact (D.norm_normal hx).le

/-- `‖ν ξ‖ = 1` on the boundary. -/
theorem norm_normal_of_mem_boundary {ξ : E} (hξ : ξ ∈ D.boundary) : ‖D.normal ξ‖ = 1 :=
  D.norm_normal (D.gradient_ne_zero ξ hξ)

/-- `⟪ν x, ∇ρ x⟫ = ‖∇ρ x‖`. -/
theorem inner_normal_gradient (x : E) : ⟪D.normal x, gradient D.ρ x⟫_ℝ = ‖gradient D.ρ x‖ := by
  rw [normal, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖gradient D.ρ x‖ 0 with h | h
  · simp [h]
  · field_simp

/-- `∇ρ x = ‖∇ρ x‖ • ν x`. -/
theorem gradient_eq_norm_smul_normal (x : E) :
    gradient D.ρ x = ‖gradient D.ρ x‖ • D.normal x := by
  rw [normal, smul_smul]
  rcases eq_or_ne ‖gradient D.ρ x‖ 0 with h | h
  · simp [norm_eq_zero.1 h]
  · rw [mul_inv_cancel₀ h, one_smul]

/-- `⟪v, ∇ρ x⟫ = ‖∇ρ x‖ ⟪v, ν x⟫`. -/
theorem inner_gradient_eq (v x : E) :
    ⟪v, gradient D.ρ x⟫_ℝ = ‖gradient D.ρ x‖ * ⟪v, D.normal x⟫_ℝ := by
  conv_lhs => rw [D.gradient_eq_norm_smul_normal x]
  rw [real_inner_smul_right]

/-- The normal is smooth on the open set `{∇ρ ≠ 0}`. -/
theorem contDiffOn_normal : ContDiffOn ℝ ∞ D.normal {x | gradient D.ρ x ≠ 0} := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hg := D.contDiff_gradient.contDiffAt (x := x)
  exact (((contDiffAt_norm ℝ hx).comp x hg).inv (norm_ne_zero_iff.2 hx)).smul hg

/-- The normal is continuous on `{∇ρ ≠ 0}`. -/
theorem continuousOn_normal : ContinuousOn D.normal {x | gradient D.ρ x ≠ 0} :=
  D.contDiffOn_normal.continuousOn

/-- **A smooth unit extension of the normal**: on an open set `U ⊇ ∂Ω`, `∇ρ ≠ 0`, the normal is
smooth and of norm one. -/
theorem exists_unit_extension : ∃ U : Set E, IsOpen U ∧ D.boundary ⊆ U ∧
    (∀ x ∈ U, gradient D.ρ x ≠ 0) ∧ ContDiffOn ℝ ∞ D.normal U ∧ ∀ x ∈ U, ‖D.normal x‖ = 1 :=
  ⟨_, D.isOpen_gradient_ne_zero, fun x hx => D.gradient_ne_zero x hx, fun _ hx => hx,
    D.contDiffOn_normal, fun _ hx => D.norm_normal hx⟩

/-! ## A second-order Taylor bound -/

/-- **Taylor with a Lipschitz gradient**: there is a ball `closedBall 0 (R + 1)`, with
`{ρ ≤ 1} ⊆ ball 0 R`, on which `∇ρ` is `L`-Lipschitz and
`|ρ y − ρ x − ⟪∇ρ x, y − x⟫| ≤ L ‖y − x‖²`. -/
theorem exists_taylor_bound : ∃ R, 0 < R ∧ {x | D.ρ x ≤ 1} ⊆ ball (0 : E) R ∧ ∃ L, 0 < L ∧
    (∀ x ∈ closedBall (0 : E) (R + 1), ∀ y ∈ closedBall (0 : E) (R + 1),
      ‖gradient D.ρ x - gradient D.ρ y‖ ≤ L * ‖x - y‖) ∧
    ∀ x ∈ closedBall (0 : E) (R + 1), ∀ y ∈ closedBall (0 : E) (R + 1),
      |D.ρ y - D.ρ x - ⟪gradient D.ρ x, y - x⟫_ℝ| ≤ L * ‖y - x‖ ^ 2 := by
  obtain ⟨R₀, hR₀⟩ := D.isCompact_le_one.isBounded.subset_ball (0 : E)
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨R, hR, hR₀.trans (ball_subset_ball (le_max_left _ _)), ?_⟩
  set B := closedBall (0 : E) (R + 1)
  obtain ⟨K, hK⟩ := (D.contDiff_gradient.contDiffOn (s := B)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  set L : ℝ := K + 1
  have hL : 0 < L := by positivity
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖gradient D.ρ x - gradient D.ρ y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    have := hK.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at this
    nlinarith [norm_nonneg (x - y)]
  refine ⟨L, hL, hlip, fun x hx y hy => ?_⟩
  set f : E → ℝ := fun z => D.ρ z - toDual ℝ E (gradient D.ρ x) z
  have hs : segment ℝ x y ⊆ B := (convex_closedBall _ _).segment_subset hx hy
  have hf : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt f
      (toDual ℝ E (gradient D.ρ z) - toDual ℝ E (gradient D.ρ x)) (segment ℝ x y) z := by
    intro z _
    exact (((hasGradientAt_iff_hasFDerivAt.1 (D.hasGradientAt z))).sub
      (toDual ℝ E (gradient D.ρ x)).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ z ∈ segment ℝ x y,
      ‖toDual ℝ E (gradient D.ρ z) - toDual ℝ E (gradient D.ρ x)‖ ≤ L * ‖y - x‖ := by
    intro z hz
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (hlip z (hs hz) x hx).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_segment hz) hL.le)
  have := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hf hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hfe : f y - f x = D.ρ y - D.ρ x - ⟪gradient D.ρ x, y - x⟫_ℝ := by
    simp only [f, toDual_apply_apply, inner_sub_right]
    ring
  rw [hfe, Real.norm_eq_abs] at this
  calc _ ≤ L * ‖y - x‖ * ‖y - x‖ := this
    _ = L * ‖y - x‖ ^ 2 := by ring

/-! ## Curvature bounds on the boundary -/

/-- `‖a/‖a‖ − b/‖b‖‖ ≤ 2 ‖a − b‖ / ‖a‖` for `a ≠ 0`. -/
theorem norm_inv_norm_smul_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : F} (ha : a ≠ 0) (b : F) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ ‖a - b‖ / ‖a‖ := by
    rcases eq_or_ne b 0 with hb | hb
    · simp only [hb, smul_zero, norm_zero]; positivity
    have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
    rw [norm_smul, Real.norm_eq_abs]
    have : (‖a‖⁻¹ - ‖b‖⁻¹) * ‖b‖ = (‖b‖ - ‖a‖) / ‖a‖ := by field_simp
    rw [show |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ = |(‖a‖⁻¹ - ‖b‖⁻¹) * ‖b‖| by
      rw [abs_mul, abs_of_pos hnb], this, abs_div, abs_of_pos hna]
    gcongr
    exact (abs_norm_sub_norm_le b a).trans (norm_sub_rev b a).le
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, norm_norm]
  calc ‖a‖⁻¹ * ‖a - b‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ := by
        rw [inv_mul_eq_div]; linarith
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring

/-- Boundary points lie in `closedBall 0 (R + 1)` when `{ρ ≤ 1} ⊆ ball 0 R`. -/
theorem mem_closedBall_of_mem_boundary {R : ℝ} (hR : {x | D.ρ x ≤ 1} ⊆ ball (0 : E) R)
    {x : E} (hx : x ∈ D.boundary) : x ∈ closedBall (0 : E) (R + 1) :=
  ball_subset_closedBall (ball_subset_ball (by linarith)
    (hR (show D.ρ x ≤ 1 from le_of_eq_of_le hx zero_le_one)))

/-- On the boundary `‖∇ρ‖` is at least the collar constant. -/
theorem le_norm_gradient_of_mem_boundary {δ c : ℝ} (hδ : 0 < δ)
    (hcol : ∀ x, |D.ρ x| ≤ δ → c ≤ ‖gradient D.ρ x‖) {x : E} (hx : x ∈ D.boundary) :
    c ≤ ‖gradient D.ρ x‖ :=
  hcol x (by rw [show D.ρ x = 0 from hx, abs_zero]; exact hδ.le)

/-- **The boundary is curved at most quadratically**: `|⟪ν ζ, ξ − ζ⟫| ≤ C ‖ξ − ζ‖²` for
`ξ, ζ ∈ ∂Ω`. -/
theorem exists_abs_inner_normal_le : ∃ C, 0 < C ∧ ∀ ξ ∈ D.boundary, ∀ ζ ∈ D.boundary,
    |⟪D.normal ζ, ξ - ζ⟫_ℝ| ≤ C * ‖ξ - ζ‖ ^ 2 := by
  obtain ⟨δ, hδ, -, c, hc, hcol⟩ := D.exists_collar
  obtain ⟨R, -, hR, L, hL, -, htay⟩ := D.exists_taylor_bound
  refine ⟨L / c, by positivity, fun ξ hξ ζ hζ => ?_⟩
  have hgζ := D.le_norm_gradient_of_mem_boundary hδ hcol hζ
  have ht := htay ζ (D.mem_closedBall_of_mem_boundary hR hζ) ξ
    (D.mem_closedBall_of_mem_boundary hR hξ)
  rw [show D.ρ ξ = 0 from hξ, show D.ρ ζ = 0 from hζ, sub_self, zero_sub, abs_neg] at ht
  rw [normal, real_inner_smul_left, abs_mul, abs_inv, abs_norm]
  calc ‖gradient D.ρ ζ‖⁻¹ * |⟪gradient D.ρ ζ, ξ - ζ⟫_ℝ| ≤ c⁻¹ * (L * ‖ξ - ζ‖ ^ 2) := by
        gcongr
    _ = L / c * ‖ξ - ζ‖ ^ 2 := by ring

/-- **The normal is Lipschitz on the boundary**: `‖ν ξ − ν ζ‖ ≤ L ‖ξ − ζ‖`. -/
theorem exists_normal_lipschitz : ∃ L, 0 < L ∧ ∀ ξ ∈ D.boundary, ∀ ζ ∈ D.boundary,
    ‖D.normal ξ - D.normal ζ‖ ≤ L * ‖ξ - ζ‖ := by
  obtain ⟨δ, hδ, -, c, hc, hcol⟩ := D.exists_collar
  obtain ⟨R, -, hR, L, hL, hlip, -⟩ := D.exists_taylor_bound
  refine ⟨2 * L / c, by positivity, fun ξ hξ ζ hζ => ?_⟩
  have hgξ := D.le_norm_gradient_of_mem_boundary hδ hcol hξ
  refine (norm_inv_norm_smul_sub_le (D.gradient_ne_zero ξ hξ) _).trans ?_
  have h1 := hlip ξ (D.mem_closedBall_of_mem_boundary hR hξ) ζ
    (D.mem_closedBall_of_mem_boundary hR hζ)
  rw [div_le_iff₀ (hc.trans_le hgξ)]
  calc 2 * ‖gradient D.ρ ξ - gradient D.ρ ζ‖ ≤ 2 * (L * ‖ξ - ζ‖) := by gcongr
    _ = 2 * L / c * ‖ξ - ζ‖ * c := by field_simp
    _ ≤ 2 * L / c * ‖ξ - ζ‖ * ‖gradient D.ρ ξ‖ := by gcongr

/-! ## Normal offsets -/

/-- **Normal offsets**: there is `t₀ > 0` with `ξ − t ν ξ ∈ Ω⁺` and `ξ + t ν ξ ∈ Ω⁻` for every
`ξ ∈ ∂Ω` and `0 < t ≤ t₀`. -/
theorem exists_normal_offset : ∃ t₀, 0 < t₀ ∧ ∀ ξ ∈ D.boundary, ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ξ - t • D.normal ξ ∈ D.inner ∧ ξ + t • D.normal ξ ∈ D.outer := by
  obtain ⟨δ, hδ, -, c, hc, hcol⟩ := D.exists_collar
  obtain ⟨R, -, hR, L, hL, -, htay⟩ := D.exists_taylor_bound
  refine ⟨min 1 (c / (2 * L)), lt_min one_pos (by positivity), fun ξ hξ t ht htt => ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
  have ht2 : t ≤ c / (2 * L) := htt.trans (min_le_right _ _)
  have hξB : ξ ∈ closedBall (0 : E) R :=
    ball_subset_closedBall (hR (show D.ρ ξ ≤ 1 from le_of_eq_of_le hξ zero_le_one))
  have hξB' := D.mem_closedBall_of_mem_boundary hR hξ
  have hν := D.norm_normal_of_mem_boundary hξ
  have hgξ := D.le_norm_gradient_of_mem_boundary hδ hcol hξ
  have hLt : L * t ^ 2 ≤ t * c / 2 := by
    have : L * t ≤ c / 2 := by
      rw [le_div_iff₀ (by positivity)] at ht2
      linarith
    nlinarith
  have hmem : ∀ s : ℝ, |s| ≤ 1 → ξ + s • D.normal ξ ∈ closedBall (0 : E) (R + 1) := by
    intro s hs
    rw [mem_closedBall, dist_zero_right] at hξB ⊢
    calc ‖ξ + s • D.normal ξ‖ ≤ ‖ξ‖ + ‖s • D.normal ξ‖ := norm_add_le _ _
      _ ≤ R + 1 := by rw [norm_smul, hν, mul_one, Real.norm_eq_abs]; linarith
  have hinner : ⟪gradient D.ρ ξ, D.normal ξ⟫_ℝ = ‖gradient D.ρ ξ‖ := by
    rw [real_inner_comm, D.inner_normal_gradient]
  constructor
  · have h := htay ξ hξB' _ (hmem (-t) (by rw [abs_neg, abs_of_pos ht]; exact ht1))
    rw [show D.ρ ξ = 0 from hξ, add_sub_cancel_left, inner_smul_right, hinner, norm_smul,
      hν, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ht] at h
    show D.ρ (ξ - t • D.normal ξ) < 0
    rw [sub_eq_add_neg, ← neg_smul]
    have := (abs_le.1 h).2
    nlinarith
  · have h := htay ξ hξB' _ (hmem t (by rw [abs_of_pos ht]; exact ht1))
    rw [show D.ρ ξ = 0 from hξ, add_sub_cancel_left, inner_smul_right, hinner, norm_smul,
      hν, mul_one, Real.norm_eq_abs, abs_of_pos ht] at h
    show 0 < D.ρ (ξ + t • D.normal ξ)
    have := (abs_le.1 h).1
    nlinarith

/-- **Non-tangential separation**: there are `t₀, c' > 0` with
`‖(ξ − t ν ξ) − ζ‖ ≥ c' max t ‖ξ − ζ‖` and `‖(ξ + t ν ξ) − ζ‖ ≥ c' max t ‖ξ − ζ‖` for
`ξ, ζ ∈ ∂Ω` and `0 < t ≤ t₀`. -/
theorem exists_normal_offset_separation : ∃ t₀, 0 < t₀ ∧ ∃ c', 0 < c' ∧
    ∀ ξ ∈ D.boundary, ∀ ζ ∈ D.boundary, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      c' * max t ‖ξ - ζ‖ ≤ ‖(ξ - t • D.normal ξ) - ζ‖ ∧
      c' * max t ‖ξ - ζ‖ ≤ ‖(ξ + t • D.normal ξ) - ζ‖ := by
  obtain ⟨C, hC, hcurv⟩ := D.exists_abs_inner_normal_le
  refine ⟨1 / (8 * C), by positivity, 1 / 2, by norm_num, fun ξ hξ ζ hζ t ht htt => ?_⟩
  set d := ξ - ζ
  have hν := D.norm_normal_of_mem_boundary hξ
  have hin : |⟪d, D.normal ξ⟫_ℝ| ≤ C * ‖d‖ ^ 2 := by
    have := hcurv ζ hζ ξ hξ
    rw [real_inner_comm, show ζ - ξ = -d by simp [d], inner_neg_left, abs_neg,
      norm_neg] at this
    exact this
  -- the key estimate, for both signs
  have key : ∀ s : ℝ, |s| = t → 1 / 2 * max t ‖d‖ ≤ ‖d + s • D.normal ξ‖ := by
    intro s hs
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsn : ‖s • D.normal ξ‖ = t := by rw [norm_smul, hν, mul_one, Real.norm_eq_abs, hs]
    by_cases hd : ‖d‖ ≤ 1 / (4 * C)
    · have hsq : 3 / 4 * (‖d‖ ^ 2 + t ^ 2) ≤ ‖d + s • D.normal ξ‖ ^ 2 := by
        rw [norm_add_sq_real, hsn, inner_smul_right]
        have h1 : |s * ⟪d, D.normal ξ⟫_ℝ| ≤ t * (C * ‖d‖ ^ 2) := by
          rw [abs_mul, hs]; gcongr
        have h2 : C * ‖d‖ ≤ 1 / 4 := by
          rw [le_div_iff₀ (by positivity)] at hd; linarith
        have h3 : t * (C * ‖d‖ ^ 2) ≤ t * ‖d‖ / 4 := by
          have := mul_le_mul_of_nonneg_left h2 (mul_nonneg ht.le (norm_nonneg d))
          nlinarith
        have h4 := (abs_le.1 h1).1
        nlinarith [sq_nonneg (t - ‖d‖)]
      have hw := norm_nonneg (d + s • D.normal ξ)
      refine max_le ?_ ?_ <;> nlinarith [norm_nonneg d]
    · push Not at hd
      have h2t : 2 * t < ‖d‖ := by
        have : t * (8 * C) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at htt
        rw [div_lt_iff₀ (by positivity)] at hd
        nlinarith
      have hlow : ‖d‖ - t ≤ ‖d + s • D.normal ξ‖ := by
        have := norm_sub_norm_le d (-(s • D.normal ξ))
        rw [sub_neg_eq_add, norm_neg, hsn] at this
        exact this
      refine max_le ?_ ?_ <;> linarith
  have hm : ξ - t • D.normal ξ - ζ = d + (-t) • D.normal ξ := by
    simp only [d, neg_smul]; abel
  have hp : ξ + t • D.normal ξ - ζ = d + t • D.normal ξ := by simp only [d]; abel
  rw [hm, hp]
  exact ⟨key (-t) (by rw [abs_neg, abs_of_pos ht]), key t (abs_of_pos ht)⟩

/-! ## Closures and the frontier -/

/-- The closure of the interior domain is `{ρ ≤ 0}`. -/
theorem closure_inner : closure D.inner = {x | D.ρ x ≤ 0} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : D.ρ x < 0) => show D.ρ x ≤ 0 from hx.le)
      (isClosed_le D.continuous continuous_const)
  intro x (hx : D.ρ x ≤ 0)
  rcases hx.lt_or_eq with hx | hx
  · exact subset_closure hx
  obtain ⟨t₀, ht₀, hoff⟩ := D.exists_normal_offset
  have hlim : Tendsto (fun t : ℝ => x - t • D.normal x) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => x - t • D.normal x) (𝓝 0) (𝓝 (x - (0 : ℝ) • D.normal x)) :=
      (continuous_const.sub (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht using (hoff x hx t ht.1 ht.2).1

/-- The closure of the exterior domain is `{ρ ≥ 0}`. -/
theorem closure_outer : closure D.outer = {x | 0 ≤ D.ρ x} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : 0 < D.ρ x) => show 0 ≤ D.ρ x from hx.le)
      (isClosed_le continuous_const D.continuous)
  intro x (hx : 0 ≤ D.ρ x)
  rcases hx.lt_or_eq with hx | hx
  · exact subset_closure hx
  obtain ⟨t₀, ht₀, hoff⟩ := D.exists_normal_offset
  have hlim : Tendsto (fun t : ℝ => x + t • D.normal x) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => x + t • D.normal x) (𝓝 0) (𝓝 (x + (0 : ℝ) • D.normal x)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht using (hoff x hx.symm t ht.1 ht.2).2

/-- The frontier of the interior domain is the boundary. -/
theorem frontier_inner : frontier D.inner = D.boundary := by
  rw [frontier, D.closure_inner, D.isOpen_inner.interior_eq]
  ext x
  simp only [inner, boundary, Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- The frontier of the exterior domain is the boundary. -/
theorem frontier_outer : frontier D.outer = D.boundary := by
  rw [frontier, D.closure_outer, D.isOpen_outer.interior_eq]
  ext x
  simp only [outer, boundary, Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- The closure of the interior domain is compact. -/
theorem isCompact_closure_inner : IsCompact (closure D.inner) := by
  rw [D.closure_inner]; exact D.isCompact_le zero_le_one

/-- **The boundary is nonempty** in dimension `m ≥ 1`. -/
theorem boundary_nonempty (hm : 0 < m) : D.boundary.Nonempty := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨x, hx⟩ := D.exists_neg
  obtain ⟨y, hy⟩ : ∃ y, 1 < D.ρ y := by
    by_contra h
    push Not at h
    have : IsCompact (univ : Set E) :=
      D.isCompact_le_one.of_isClosed_subset isClosed_univ fun y _ => h y
    exact noncompact_univ E this
  obtain ⟨z, hz⟩ := intermediate_value_univ x y D.continuous ⟨hx.le, by linarith⟩
  exact ⟨z, hz⟩

/-- **Thin collars inside a neighbourhood of the boundary**: every open `U ⊇ ∂Ω` contains
`{|ρ| ≤ δ}` for some `δ ∈ (0, 1]`. -/
theorem exists_abs_le_subset {U : Set E} (hU : IsOpen U) (hbU : D.boundary ⊆ U) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ {x | |D.ρ x| ≤ δ} ⊆ U := by
  set K : Set E := {x | |D.ρ x| ≤ 1} ∩ Uᶜ
  have hK : IsCompact K := (D.isCompact_abs_le le_rfl).inter_right hU.isClosed_compl
  obtain ⟨η, hη, hηK⟩ : ∃ η, 0 < η ∧ ∀ x ∈ K, η ≤ |D.ρ x| := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn h (continuous_abs.comp D.continuous).continuousOn
    exact ⟨|D.ρ x₀|, abs_pos.2 fun h0 => hx₀.2 (hbU h0), fun x hx => hmin hx⟩
  refine ⟨min (η / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, fun x hx => ?_⟩
  by_contra hxU
  have hx' : |D.ρ x| ≤ min (η / 2) 1 := hx
  have := hηK x ⟨hx'.trans (min_le_right _ _), hxU⟩
  have := min_le_left (η / 2) 1
  linarith

end SmoothDomain

end ClassicalAnalysis

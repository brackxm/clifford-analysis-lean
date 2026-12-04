/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceBoundaryValues
public import CliffordAnalysis.CKSmooth.Painleve

/-!
# The split Laplace transform: the estimate (31.2) and the converse of 31.13

[BDS82, 31.13, pp. 260–261], the rest, read for functions as in
`Transform/LaplaceBoundaryValues.lean`: `u = u₁ + u₂` with `u₁` vanishing near the origin
and `u₂` of compact support (both continuous with compact support) stand for `T = T₁ + T₂`, and
`cliffordLaplaceSplit u₁ u₂` is the source's `LT = LT₁ ± ½ FT₂`.

**The estimate (31.2).** For `u₁ = 0` in `B̄(0, R₁)`, `R₁ > 0`, and `u₂ = 0` off `|t| ≤ R₂`,

`‖Lu(x)‖ ≤ C₁ e^{−R₁ |x₀|} + C₂ e^{R₂ |x₀|}` on `ℝ^{n+1}`
(`exists_norm_cliffordLaplaceSplit_le`),

the source's bounds for `f = LT₁` (31.9) and for `g = ±½ FT₂` (30.9) with `k = l = r = 0` and
`δ = 0`. With the source's radii, `u₁ = 0` in `B̄(0, R − ε)` and `u₂ = 0` on `|t| ≥ R − ε/2`,

`‖Lu(x)‖ ≤ C e^{R |x₀|}`   (`exists_norm_cliffordLaplaceSplit_le_exp`),

(31.2) with `k = r = 0`; for a test function `u` and `0 < ε < R` the cut-off splitting of 31.7
gives a transform left monogenic in `ℝ^{n+1}_≠` with this estimate and jump `Fu`
(`exists_cliffordLaplaceSplit_of_contDiff`).

**The converse**, `n ≥ 1`. Let `h` be left monogenic in `ℝ^{n+1}_≠` with one-sided boundary
values `bp(x) = lim h(q)` as `q → (0, x)` within `x₀ > 0` and `bm(x)` within `x₀ < 0`, and with
`bp − bm = F(u₁ + u₂)`, the function reading of `BV h = FT = BV LT`. Then `h − Lu` is, on
`x₀ ≠ 0`, the restriction of a left entire function
(`exists_entire_eq_sub_cliffordLaplaceSplit`); if moreover
`‖h(x)‖ ≤ C (1 + |x|²)^k e^{R |x₀|}` on `x₀ ≠ 0`, `|x|² = x₀² + |x⃗|²`, with the radii above, that
entire function satisfies (31.3), `‖(h − Lu)(x)‖ ≤ C' (1 + |x|²)^k e^{R |x₀|}` on all of
`ℝ^{n+1}` (`exists_entire_eq_sub_cliffordLaplaceSplit_of_norm_le`).

## The argument

The estimate adds `‖L₊u₁(x)‖ ≤ C e^{−R₁ x₀}` on `x₀ ≥ 0` and `‖L₋u₁(x)‖ ≤ C e^{R₁ x₀}` on
`x₀ ≤ 0` (`norm_cliffordLaplaceUpper_le`, `norm_cliffordLaplaceLower_le`) to
`‖Fu₂(x)‖ ≤ C e^{R₂ |x₀|}` (`exists_norm_cliffordFourier_le`). For the converse, `h − Lu` is
`h − G₊` on `x₀ > 0` and `h − G₋` on `x₀ < 0`, `G± = L±u₁ ± ½ Fu₂` entire; its one-sided limits
at `(0, x)` are `bp(x) − G₊(0, x)` and `bm(x) − G₋(0, x)`, equal since
`G₊(0, x) − G₋(0, x) = F(u₁ + u₂)(x)` (`Fu₁ = L₊u₁ − L₋u₁`, `cliffordFourier_eq_sub`). By the
Painlevé theorem across `x₀ = 0` (`smoothCKMonogenicOnNhd_of_tendsto_diff_hyperplane`,
`CKSmooth/Painleve.lean`) the function so defined on `x₀ = 0` is left entire, in place of the
source's "it is easily shown"; the bound passes to `x₀ = 0` by continuity.

Not formalized here: the source's distributions, so neither the boundary values in
`S*_(1)(ℝᵐ; A)` nor their existence for every `h` with (31.2) (here `bp`, `bm` are hypotheses,
limits within the half-spaces, the vertical limits not sufficing:
`exists_tendsto_vertical_not_smoothCKMonogenic`); the factor `1 + 1/|x₀|^r` of (31.2) in the
hypothesis on `h` (here `r = 0`); and the topologies of 31.15 (the modules of 31.14 are
`Transform/LaplaceModules.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- `‖½ v‖ ≤ ‖v‖` in coordinates. -/
theorem norm_coord_half_smul_le (v : EuclideanCliffordAlgebra n) :
    ‖𝔈 ((1 / 2 : ℝ) • v)‖ ≤ ‖𝔈 v‖ := by
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [norm_nonneg (𝔈 v)]

/-- **The estimate of the split transform** [BDS82, 31.13, p. 261, the bounds of `f = LT₁` and
`g`]: for `u₁` continuous with compact support vanishing in `B̄(0, R₁)`, `R₁ > 0`, and `u₂`
continuous with compact support in `|t| ≤ R₂`,
`‖Lu(x)‖ ≤ C₁ e^{−R₁ |x₀|} + C₂ e^{R₂ |x₀|}` on `ℝ^{n+1}`. -/
theorem exists_norm_cliffordLaplaceSplit_le
    {u₁ u₂ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu₁ : Continuous u₁) (hu₁c : HasCompactSupport u₁) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hu₁R : ∀ t, euclideanNorm t ≤ R₁ → u₁ t = 0)
    (hu₂ : Continuous u₂) (hu₂c : HasCompactSupport u₂) {R₂ : ℝ}
    (hu₂R : ∀ t, u₂ t ≠ 0 → euclideanNorm t ≤ R₂) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ p : ℝ × EuclideanPoint n,
      ‖𝔈 (cliffordLaplaceSplit u₁ u₂ p)‖ ≤
        C₁ * Real.exp (-(R₁ * |p.1|)) + C₂ * Real.exp (R₂ * |p.1|) := by
  have hui : Integrable u₁ := hu₁.integrable_of_hasCompactSupport hu₁c
  obtain ⟨C, hC⟩ := exists_norm_cliffordFourier_le hu₂ hu₂c hu₂R
  set B := ‖cliffordMulCoord n‖ *
    (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n)
  have hB : 0 ≤ B := boundaryFourierBound_nonneg
  have hU : 0 ≤ B * ∫ t, ‖orientationUpper u₁ t‖ :=
    mul_nonneg hB (integral_nonneg fun _ => norm_nonneg _)
  have hL : 0 ≤ B * ∫ t, ‖orientationLower u₁ t‖ :=
    mul_nonneg hB (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨B * (∫ t, ‖orientationUpper u₁ t‖) + B * ∫ t, ‖orientationLower u₁ t‖, max C 0,
    add_nonneg hU hL, le_max_right _ _, fun p => ?_⟩
  have hF : ‖𝔈 ((1 / 2 : ℝ) • cliffordFourier u₂ p)‖ ≤ max C 0 * Real.exp (R₂ * |p.1|) :=
    (norm_coord_half_smul_le _).trans ((hC p).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have he := Real.exp_pos (-(R₁ * |p.1|))
  rcases lt_or_ge 0 p.1 with hp | hp
  · rw [cliffordLaplaceSplit, ite_eq_left hp, map_add]
    have h1 := norm_cliffordLaplaceUpper_le hu₁ hui hR₁ hu₁R hp.le
    rw [abs_of_pos hp] at hF ⊢
    have h2 : B * (∫ t, ‖orientationLower u₁ t‖) * Real.exp (-(R₁ * p.1)) ≥ 0 :=
      mul_nonneg hL (Real.exp_pos _).le
    refine (norm_add_le _ _).trans ?_
    nlinarith
  · rw [cliffordLaplaceSplit, ite_eq_right (not_lt.2 hp), map_sub]
    have h1 := norm_cliffordLaplaceLower_le hu₁ hui hR₁ hu₁R hp
    rw [abs_of_nonpos hp] at hF ⊢
    rw [show -(R₁ * -p.1) = R₁ * p.1 by ring]
    have h2 : B * (∫ t, ‖orientationUpper u₁ t‖) * Real.exp (R₁ * p.1) ≥ 0 :=
      mul_nonneg hU (Real.exp_pos _).le
    refine (norm_sub_le _ _).trans ?_
    nlinarith

/-- **The estimate (31.2) for the split transform** [BDS82, 31.13, p. 261, (31.2)]: for
`0 < ε < R`, `u₁` continuous with compact support vanishing in `B̄(0, R − ε)` and `u₂`
continuous with compact support vanishing on `|t| ≥ R − ε/2`, `‖Lu(x)‖ ≤ C e^{R |x₀|}` on
`ℝ^{n+1}`: (31.2) with `k = r = 0`. -/
theorem exists_norm_cliffordLaplaceSplit_le_exp
    {u₁ u₂ : EuclideanPoint n → EuclideanCliffordCoordinates n} {R ε : ℝ} (hε : 0 < ε)
    (hεR : ε < R) (hu₁ : Continuous u₁) (hu₁c : HasCompactSupport u₁)
    (hu₁R : ∀ t, euclideanNorm t ≤ R - ε → u₁ t = 0)
    (hu₂ : Continuous u₂) (hu₂c : HasCompactSupport u₂)
    (hu₂R : ∀ t, R - ε / 2 ≤ euclideanNorm t → u₂ t = 0) :
    ∃ C : ℝ, ∀ p : ℝ × EuclideanPoint n,
      ‖𝔈 (cliffordLaplaceSplit u₁ u₂ p)‖ ≤ C * Real.exp (R * |p.1|) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := exists_norm_cliffordLaplaceSplit_le hu₁ hu₁c
    (by linarith : 0 < R - ε) hu₁R hu₂ hu₂c (R₂ := R)
    fun t ht => by_contra fun h => ht (hu₂R t (by linarith [not_le.1 h]))
  refine ⟨C₁ + C₂, fun p => (hC p).trans ?_⟩
  have ha := abs_nonneg p.1
  have h1 : Real.exp (-((R - ε) * |p.1|)) ≤ Real.exp (R * |p.1|) :=
    Real.exp_le_exp.2 (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hC₁]

/-- **Every test function has a split transform with (31.2)** [BDS82, 31.13, pp. 260–261]: for
`u` smooth with compact support and `0 < ε < R`, the cut-off splitting `u = u₁ + u₂` of 31.7
(`exists_cliffordLaplace_splitting`) gives `Lu` left monogenic in `ℝ^{n+1}_≠`, with jump
`Lu(x₀, x) − Lu(−x₀, x) → Fu(x)` as `x₀ → 0+` and `‖Lu(x)‖ ≤ C e^{R |x₀|}`. -/
theorem exists_cliffordLaplaceSplit_of_contDiff
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ∃ u₁ u₂ : EuclideanPoint n → EuclideanCliffordCoordinates n, u₁ + u₂ = u ∧
      SmoothCKMonogenicOnNhd (cliffordLaplaceSplit u₁ u₂) {p | p.1 ≠ 0} ∧
      (∀ x, Tendsto (fun y => 𝔈 (cliffordLaplaceSplit u₁ u₂ (y, x)) -
        𝔈 (cliffordLaplaceSplit u₁ u₂ (-y, x))) (𝓝[>] 0) (𝓝 (boundaryFourier u x))) ∧
      ∃ C : ℝ, ∀ p : ℝ × EuclideanPoint n,
        ‖𝔈 (cliffordLaplaceSplit u₁ u₂ p)‖ ≤ C * Real.exp (R * |p.1|) := by
  obtain ⟨u₁, u₂, hu₁, hu₁c, hu₁R, hu₂, hu₂c, hu₂R, rfl⟩ :=
    exists_cliffordLaplace_splitting hu huc hε hεR
  have hu₁0 := zero_notMem_tsupport_of_le (by linarith : 0 < R - ε) hu₁R
  exact ⟨u₁, u₂, rfl, smoothCKMonogenicOnNhd_cliffordLaplaceSplit hu₁.continuous hu₁c hu₁0
    hu₂.continuous hu₂c, tendsto_cliffordLaplaceSplit_jump hu₁.continuous hu₁c hu₁0
    hu₂.continuous hu₂c, exists_norm_cliffordLaplaceSplit_le_exp hε hεR hu₁.continuous hu₁c hu₁R
    hu₂.continuous hu₂c hu₂R⟩

/-! ## The converse -/

/-- The jump of the entire extensions `G± = L±u₁ ± ½ Fu₂` on `x₀ = 0` is `F(u₁ + u₂)`. -/
theorem coord_cliffordLaplaceSplit_extension_sub
    {u₁ u₂ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu₁ : Continuous u₁) (hu₁c : HasCompactSupport u₁)
    (hu₁0 : (0 : EuclideanPoint n) ∉ tsupport u₁) (hu₂ : Continuous u₂)
    (hu₂c : HasCompactSupport u₂) (x : EuclideanPoint n) :
    𝔈 (cliffordLaplaceUpper u₁ (0, x) + (1 / 2 : ℝ) • cliffordFourier u₂ (0, x)) -
      𝔈 (cliffordLaplaceLower u₁ (0, x) - (1 / 2 : ℝ) • cliffordFourier u₂ (0, x)) =
      boundaryFourier (u₁ + u₂) x := by
  have h1 := cliffordFourier_eq_sub hu₁ hu₁c hu₁0 (0, x)
  rw [cliffordFourier_zero_fst_eq_boundaryFourier] at h1
  have h2 := cliffordFourier_zero_fst_eq_boundaryFourier u₂ x
  have h3 : boundaryFourier (u₁ + u₂) x = boundaryFourier u₁ x + boundaryFourier u₂ x := by
    simp only [boundaryFourier, Pi.add_apply, map_add]
    exact integral_add (integrable_boundaryFourier_integrand
      (hu₁.integrable_of_hasCompactSupport hu₁c) x) (integrable_boundaryFourier_integrand
      (hu₂.integrable_of_hasCompactSupport hu₂c) x)
  have e1 := congrArg (𝔈) h1
  have e2 := congrArg (𝔈) h2
  simp only [LinearEquiv.apply_symm_apply, map_sub] at e1 e2
  simp only [map_add, map_sub, map_smul, h3, e1, e2]
  module

/-- **The converse of [BDS82, 31.13, p. 261], up to an entire function**, `n ≥ 1`: let `h` be
left monogenic in `ℝ^{n+1}_≠` with one-sided boundary values, `h(q) → bp(x)` as `q → (0, x)`
within `x₀ > 0` and `h(q) → bm(x)` within `x₀ < 0`, whose jump is `bp − bm = F(u₁ + u₂)`, the
function reading of `BV h = FT = BV LT`. Then `h − Lu` is, on `x₀ ≠ 0`, the restriction of a
left entire function: the source's "`h − LT` is a left entire function", here by the
Painlevé theorem across `x₀ = 0`. -/
theorem exists_entire_eq_sub_cliffordLaplaceSplit (hn : 1 ≤ n)
    {u₁ u₂ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu₁ : Continuous u₁) (hu₁c : HasCompactSupport u₁)
    (hu₁0 : (0 : EuclideanPoint n) ∉ tsupport u₁) (hu₂ : Continuous u₂)
    (hu₂c : HasCompactSupport u₂) {h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh : SmoothCKMonogenicOnNhd h {p | p.1 ≠ 0})
    {bp bm : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hbp : ∀ x, Tendsto (ckCoordinates h) (𝓝[{p | 0 < p.1}] (0, x)) (𝓝 (bp x)))
    (hbm : ∀ x, Tendsto (ckCoordinates h) (𝓝[{p | p.1 < 0}] (0, x)) (𝓝 (bm x)))
    (hjump : ∀ x, bp x - bm x = boundaryFourier (u₁ + u₂) x) :
    ∃ g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd g univ ∧ ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 →
        h p - cliffordLaplaceSplit u₁ u₂ p = g p := by
  set Gp : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun q => cliffordLaplaceUpper u₁ q + (1 / 2 : ℝ) • cliffordFourier u₂ q with hGp_def
  set Gm : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun q => cliffordLaplaceLower u₁ q - (1 / 2 : ℝ) • cliffordFourier u₂ q with hGm_def
  have hF := (smoothCKMonogenicOnNhd_cliffordFourier hu₂ hu₂c).const_smul isOpen_univ (1 / 2)
  have hGpc : Continuous (ckCoordinates Gp) := continuous_ckCoordinates_of_entire
    ((smoothCKMonogenicOnNhd_cliffordLaplaceUpper hu₁ hu₁c hu₁0).add isOpen_univ hF)
  have hGmc : Continuous (ckCoordinates Gm) := continuous_ckCoordinates_of_entire
    ((smoothCKMonogenicOnNhd_cliffordLaplaceLower hu₁ hu₁c hu₁0).sub isOpen_univ hF)
  set g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p =>
    if p.1 = 0 then (𝔈).symm (bp p.2) - Gp p else h p - cliffordLaplaceSplit u₁ u₂ p
    with hg_def
  have hgne : ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 →
      g p = h p - cliffordLaplaceSplit u₁ u₂ p := fun p hp => ite_eq_right hp
  refine ⟨g, ?_, fun p hp => (hgne p hp).symm⟩
  have hopen : IsOpen {p : ℝ × EuclideanPoint n | p.1 ≠ 0} :=
    isOpen_ne_fun continuous_fst continuous_const
  have hm : SmoothCKMonogenicOnNhd g (univ \ {p | p.1 = 0}) := by
    intro p hp
    have hp' : p.1 ≠ 0 := hp.2
    have hd := (hh.sub hopen (smoothCKMonogenicOnNhd_cliffordLaplaceSplit hu₁ hu₁c hu₁0 hu₂
      hu₂c)) p hp'
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp'] with q (hq : q.1 ≠ 0)
    exact (hgne q hq).symm
  refine smoothCKMonogenicOnNhd_of_tendsto_diff_hyperplane hn isOpen_univ hm ?_
  rintro ⟨y, x⟩ - (hy : y = 0)
  subst hy
  have hval : ckCoordinates g (0, x) = bp x - ckCoordinates Gp (0, x) := by
    simp only [ckCoordinates, hg_def, ite_eq_left rfl, map_sub, LinearEquiv.apply_symm_apply]
  have hset : univ \ {p : ℝ × EuclideanPoint n | p.1 = 0} =
      {p | 0 < p.1} ∪ {p | p.1 < 0} := by
    ext p
    simp only [Set.mem_sdiff, mem_univ, mem_ofPred_eq, true_and, mem_union]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
  have hpt : Tendsto (fun q : ℝ × EuclideanPoint n => q) (𝓝[{p | 0 < p.1}] (0, x))
      (𝓝 (0, x)) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmt : Tendsto (fun q : ℝ × EuclideanPoint n => q) (𝓝[{p | p.1 < 0}] (0, x))
      (𝓝 (0, x)) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [hset, nhdsWithin_union, hval]
  refine Tendsto.sup ?_ ?_
  · refine ((hbp x).sub ((hGpc.tendsto _).comp hpt)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q.1)
    simp only [Function.comp_apply, ckCoordinates, hgne q hq.ne', cliffordLaplaceSplit,
      ite_eq_left hq, map_sub, hGp_def]
  · have hj : bm x - ckCoordinates Gm (0, x) = bp x - ckCoordinates Gp (0, x) := by
      have := coord_cliffordLaplaceSplit_extension_sub hu₁ hu₁c hu₁0 hu₂ hu₂c x
      have hjx := hjump x
      simp only [ckCoordinates, hGp_def, hGm_def] at this ⊢
      rw [← this] at hjx
      linear_combination (norm := module) -hjx
    rw [← hj]
    refine ((hbm x).sub ((hGmc.tendsto _).comp hmt)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : q.1 < 0)
    simp only [Function.comp_apply, ckCoordinates, hgne q hq.ne, cliffordLaplaceSplit,
      ite_eq_right (not_lt.2 hq.le), map_sub, hGm_def]

/-- **The converse of [BDS82, 31.13, p. 261] with the estimate (31.3)**, `n ≥ 1`: with `u₁`,
`u₂` as in `exists_norm_cliffordLaplaceSplit_le_exp` and `h` as in
`exists_entire_eq_sub_cliffordLaplaceSplit`, if `‖h(x)‖ ≤ C (1 + |x|²)^k e^{R |x₀|}` on
`x₀ ≠ 0`, `|x|² = x₀² + |x⃗|²` ((31.2) with `r = 0`), then `h − Lu` is the restriction to
`x₀ ≠ 0` of a left entire function `g` with `‖g(x)‖ ≤ C' (1 + |x|²)^k e^{R |x₀|}` on all of
`ℝ^{n+1}`, (31.3). -/
theorem exists_entire_eq_sub_cliffordLaplaceSplit_of_norm_le (hn : 1 ≤ n)
    {u₁ u₂ : EuclideanPoint n → EuclideanCliffordCoordinates n} {R ε : ℝ} (hε : 0 < ε)
    (hεR : ε < R) (hu₁ : Continuous u₁) (hu₁c : HasCompactSupport u₁)
    (hu₁R : ∀ t, euclideanNorm t ≤ R - ε → u₁ t = 0)
    (hu₂ : Continuous u₂) (hu₂c : HasCompactSupport u₂)
    (hu₂R : ∀ t, R - ε / 2 ≤ euclideanNorm t → u₂ t = 0)
    {h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hh : SmoothCKMonogenicOnNhd h {p | p.1 ≠ 0})
    {bp bm : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hbp : ∀ x, Tendsto (ckCoordinates h) (𝓝[{p | 0 < p.1}] (0, x)) (𝓝 (bp x)))
    (hbm : ∀ x, Tendsto (ckCoordinates h) (𝓝[{p | p.1 < 0}] (0, x)) (𝓝 (bm x)))
    (hjump : ∀ x, bp x - bm x = boundaryFourier (u₁ + u₂) x) {C : ℝ} {k : ℕ}
    (hgrowth : ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → ‖𝔈 (h p)‖ ≤
      C * (1 + p.1 ^ 2 + ∑ i, p.2 i ^ 2) ^ k * Real.exp (R * |p.1|)) :
    ∃ g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd g univ ∧
      (∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → h p - cliffordLaplaceSplit u₁ u₂ p = g p) ∧
      ∃ C' : ℝ, ∀ p : ℝ × EuclideanPoint n,
        ‖𝔈 (g p)‖ ≤ C' * (1 + p.1 ^ 2 + ∑ i, p.2 i ^ 2) ^ k * Real.exp (R * |p.1|) := by
  have hu₁0 := zero_notMem_tsupport_of_le (by linarith : 0 < R - ε) hu₁R
  obtain ⟨g, hg, hgeq⟩ :=
    exists_entire_eq_sub_cliffordLaplaceSplit hn hu₁ hu₁c hu₁0 hu₂ hu₂c hh hbp hbm hjump
  obtain ⟨Cs, hCs⟩ := exists_norm_cliffordLaplaceSplit_le_exp hε hεR hu₁ hu₁c hu₁R hu₂ hu₂c hu₂R
  refine ⟨g, hg, hgeq, C + max Cs 0, ?_⟩
  set W : ℝ × EuclideanPoint n → ℝ :=
    fun p => (1 + p.1 ^ 2 + ∑ i, p.2 i ^ 2) ^ k * Real.exp (R * |p.1|) with hW_def
  have hWc : Continuous W := by
    rw [hW_def]
    fun_prop
  have hW : ∀ p, Real.exp (R * |p.1|) ≤ W p := fun p => by
    rw [hW_def]
    refine le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ ?_)
    have : 0 ≤ ∑ i, p.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [sq_nonneg p.1]
  have hS : IsClosed {p : ℝ × EuclideanPoint n | ‖𝔈 (g p)‖ ≤ (C + max Cs 0) * W p} :=
    isClosed_le (continuous_ckCoordinates_of_entire hg).norm (continuous_const.mul hWc)
  have hne : ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → ‖𝔈 (g p)‖ ≤ (C + max Cs 0) * W p := by
    intro p hp
    rw [← hgeq p hp, map_sub]
    have h1 := hgrowth p hp
    have h2 : ‖𝔈 (cliffordLaplaceSplit u₁ u₂ p)‖ ≤ max Cs 0 * W p :=
      (hCs p).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (hW p) (le_max_right _ _)))
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (by rw [hW_def]; linarith) h2
  intro p
  rw [mul_assoc]
  by_cases hp : p.1 = 0
  · obtain ⟨y, x⟩ := p
    dsimp only at hp
    subst hp
    have ht : Tendsto (fun y : ℝ => ((y, x) : ℝ × EuclideanPoint n)) (𝓝[>] 0) (𝓝 (0, x)) :=
      ((by fun_prop : Continuous fun y : ℝ => ((y, x) : ℝ × EuclideanPoint n)).tendsto' 0 (0, x)
        rfl).mono_left nhdsWithin_le_nhds
    exact hS.mem_of_tendsto ht (by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact hne (y, x) hy.ne')
  · exact hne p hp

end CliffordAnalysis

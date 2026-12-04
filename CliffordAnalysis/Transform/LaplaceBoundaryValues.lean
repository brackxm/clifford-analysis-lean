/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceConverseSchwartz
public import CliffordAnalysis.Transform.FourierRight

/-!
# The generalized Laplace transform of functions: boundary values, uniqueness, splitting

[BDS82, 31.6–31.14, pp. 256–262], read for functions in place of the tempered distributions
`T ∈ S*_(1)(ℝᵐ; A)` of the source, which the library does not have. A function `u` stands for
the distribution `⟨T_u, ψ⟩ = ∫ ψ u` (the pairing of `Transform/FourierRight.lean`); for `u`
vanishing near the origin the source's `LT(x) = ⟨T_t, E_{2,ε}(t, x)⟩` (31.8, `α_ε = 1` on the
support) is then the `L₊u(x) = ∫ E₂(t, x) u(t) dt` of `Transform/Laplace.lean` on `x₀ > 0`
and `L₋u` on `x₀ < 0`, left monogenic as in the source.

**31.9–31.11.** For `u` continuous and integrable (not only a test function) vanishing in
`B̄(0, R)`, `R > 0`:

`‖L₊u(x)‖ ≤ C e^{−R x₀}` on `x₀ ≥ 0`, `‖L₋u(x)‖ ≤ C e^{R x₀}` on `x₀ ≤ 0`
(`norm_cliffordLaplaceUpper_le`, `norm_cliffordLaplaceLower_le`),

the estimate of Theorem 31.9 with `k = r = 0` and `ε = 0`. For `u` continuous, integrable and
vanishing near the origin, the boundary values exist pointwise, `L₊u(x₀, ·) → F(P₊u)`,
`L₋u(−x₀, ·) → −F(P₋u)`, and the jump is the Fourier transform,

`L₊u(x₀, x) − L₋u(−x₀, x) → Fu(x)` as `x₀ → 0+`   (`tendsto_cliffordLaplace_jump`),

31.10 with `BV LT = FT` pointwise; and Theorem 31.11, for `ψ` integrable,

`lim_{x₀ → 0+} ∫ ψ(x) [L₊u(x₀, x) − L₋u(−x₀, x)] dx = ∫ ψ Fu = ⟨Fu, ψ⟩`
(`tendsto_integral_mul_cliffordLaplace_jump`),

which is `∫ (ψF) u = ⟨u, ψF⟩` for `ψ` continuous as well
(`tendsto_integral_mul_cliffordLaplace_jump_right`).

**31.12.** Uniqueness: `L±u = L±v` on the half-spaces forces `u = v` for `u`, `v` continuous,
integrable, vanishing near the origin, with integrable transforms (`eq_of_cliffordLaplace_eq`).
With Lemma 31.5 (`Transform/LaplaceConverseSchwartz.lean`): a left monogenic `f` on
`x₀ ≠ 0` with `|x^β ∂^α f(x)| ≤ C e^{(ε − R)|x₀|}` is `L±u` for exactly one `u ∈ S_(r)(ℝⁿ; A)`
vanishing in `B̄(0, R)`
(`existsUnique_isRapidlyDecreasing_eq_cliffordLaplace_of_monogenic`).

**31.13–31.14.** No support condition: for `u = u₁ + u₂`, `u₁` vanishing near the origin and
`u₂` of compact support (both continuous with compact support), the source's `LT = LT₁ ± ½ FT₂`,

`Lu = L₊u₁ + ½ Fu₂` on `x₀ > 0`,   `Lu = L₋u₁ − ½ Fu₂` on `x₀ < 0`   (`cliffordLaplaceSplit`),

is left monogenic in `ℝ^{n+1}_≠` (`smoothCKMonogenicOnNhd_cliffordLaplaceSplit`), its jump
across `x₀ = 0` is `F(u₁ + u₂)` (`tendsto_cliffordLaplaceSplit_jump`), and two splittings of
the same function give transforms differing on `x₀ ≠ 0` by the left entire `½ (L₊w + L₋w)`,
`w = u₁ − v₁` (`exists_entire_eq_cliffordLaplaceSplit_sub`), the function counterpart of
`ker BV = Ψ_(r),R` in 31.14. A test function splits with the cut-off `α_ε` of 31.7
(`exists_cliffordLaplace_splitting`): `u₁ = 0` in `B̄(0, R − ε)`, `u₂ = 0` on `|t| ≥ R − ε/2`.

## The argument

For `y ≥ 0`, `L₊u(y, ·) = F(e^{−|t| y} P₊u)` and `L₋u(−y, ·) = −F(e^{−|t| y} P₋u)`
(`cliffordLaplaceUpper_eq_boundaryFourier_of_integrable`), where `P±u` are continuous and
integrable with `u` (`‖Ωu(t)‖ ≤ ∑ⱼ ‖u(S₁ ⋯ Sⱼ₋₁ t)‖`, `integrable_orientationOp_of_integrable`)
and vanish in `B̄(0, R)` with `u`; the bound `‖Fw‖ ≤ B ∫ ‖w‖` gives 31.9, dominated convergence
in `t` the pointwise boundary values, and `F(P₊u) + F(P₋u) = Fu`. For 31.11, dominated
convergence in `x` with the bound `‖ψ(x)‖ B (∫ ‖P₊u‖ + ∫ ‖P₋u‖)`; not the source's Riemann sums.
For 31.12, the jumps give `Fu = Fv`, and `F⁻¹F = id`; not the source's proof, which constructs
`T` from `BV f` and needs Cauchy's and Liouville's theorems. In 31.13 `Fu₂` is the entire
`cliffordFourier` (30.8, in place of 30.17), the jump is `F(u₁) + F(u₂)` by `Fu₁ = L₊u₁ − L₋u₁`
on all of `ℝ^{n+1}` (`cliffordFourier_eq_sub`), and the same identity for `w` shows
`L₊w − ½ Fw = L₋w + ½ Fw = ½ (L₊w + L₋w)`.

Not formalized here: distributions themselves, so neither the estimates of 31.9 with
`(1 + |x₀|^{−k})(1 + |x|²)^r` nor the existence half of 31.12 under that weaker growth (the
`f` of 31.12 need not have function boundary values); the
topological statements of 31.15 (the modules of 31.14 and `ker BV = Ψ` are
`Transform/LaplaceModules.lean`). Orientation (31.16) is
`Transform/LaplaceOrientation.lean`; the estimate (31.2) of `cliffordLaplaceSplit` and the converse
of 31.13 are `Transform/LaplaceSplitConverse.lean`.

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
local notation "𝕄" => cliffordMulCoord n

/-- The constant `B` of `‖Fw‖ ≤ B ∫ ‖w‖` is nonnegative. -/
theorem boundaryFourierBound_nonneg :
    0 ≤ ‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n) := by
  have := cliffordExpFactorBound_nonneg (n := n)
  positivity

/-! ## Integrable functions vanishing near the origin -/

section Integrable

variable {u : EuclideanPoint n → EuclideanCliffordCoordinates n}

/-- `Ωu` is continuous for `u` continuous and vanishing near the origin. -/
theorem continuous_orientationOp_of_zero_notMem (hu : Continuous u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u) : Continuous (orientationOp u) := by
  refine continuous_of_continuousOn_ne_zero (continuousOn_orientationOp hu)
    (K := ⋃ j, reflectBefore j ⁻¹' tsupport u)
    (isClosed_iUnion_of_finite fun j =>
      (isClosed_tsupport u).preimage (continuous_coordReflect _)) ?_ fun t ht => ?_
  · simp only [mem_iUnion, mem_preimage, not_exists]
    intro j
    rwa [reflectBefore_zero]
  · simp only [mem_iUnion, mem_preimage, not_exists] at ht
    simp only [orientationOp]
    rw [Finset.sum_eq_zero fun j _ => by rw [image_eq_zero_of_notMem_tsupport (ht j), smul_zero],
      smul_zero]

/-- `Ωu` is integrable for `u` continuous, integrable and vanishing near the origin:
`‖Ωu(t)‖ ≤ ∑ⱼ ‖u(S₁ ⋯ Sⱼ₋₁ t)‖`. -/
theorem integrable_orientationOp_of_integrable (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u) : Integrable (orientationOp u) := by
  refine (integrable_finsetSum Finset.univ fun j _ =>
    ((measurePreserving_coordReflect (Finset.univ.filter (· < j))).integrable_comp_of_integrable
      hui).norm).mono' (continuous_orientationOp_of_zero_notMem hu h0).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [orientationOp, Finset.smul_sum, smul_smul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_inv_euclideanNorm_mul_le_one t j)

/-- `P₊u` is continuous and integrable with `u`. -/
theorem orientationUpper_continuous_integrable (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u) :
    Continuous (orientationUpper u) ∧ Integrable (orientationUpper u) :=
  ⟨(hu.sub (continuous_orientationOp_of_zero_notMem hu h0)).const_smul _,
    (hui.sub (integrable_orientationOp_of_integrable hu hui h0)).smul _⟩

/-- `P₋u` is continuous and integrable with `u`. -/
theorem orientationLower_continuous_integrable (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u) :
    Continuous (orientationLower u) ∧ Integrable (orientationLower u) :=
  ⟨(hu.add (continuous_orientationOp_of_zero_notMem hu h0)).const_smul _,
    (hui.add (integrable_orientationOp_of_integrable hu hui h0)).smul _⟩

/-- `‖e^{−|t| y} w(t)‖ ≤ ‖w(t)‖` for `y ≥ 0`. -/
theorem norm_exp_neg_smul_le (w : EuclideanPoint n → EuclideanCliffordCoordinates n) {y : ℝ}
    (hy : 0 ≤ y) (t : EuclideanPoint n) :
    ‖Real.exp (-(euclideanNorm t * y)) • w t‖ ≤ ‖w t‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg (Real.sqrt_nonneg (∑ i, t i ^ 2)) hy
  simp only [euclideanNorm, euclideanNormSq] at this ⊢
  linarith

/-- `e^{−|t| y} u` is integrable for `y ≥ 0`. -/
theorem integrable_exp_neg_smul (hu : Continuous u) (hui : Integrable u) {y : ℝ} (hy : 0 ≤ y) :
    Integrable fun t => Real.exp (-(euclideanNorm t * y)) • u t :=
  hui.norm.mono' ((by fun_prop : Continuous fun t : EuclideanPoint n =>
    Real.exp (-(euclideanNorm t * y))).smul hu).aestronglyMeasurable
    (Eventually.of_forall (norm_exp_neg_smul_le u hy))

/-- `L₊u(y, ·) = F(e^{−|t| y} P₊u)` on `y ≥ 0`, for `u` continuous, integrable and vanishing near
the origin. -/
theorem cliffordLaplaceUpper_slice_eq (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u) {y : ℝ} (hy : 0 ≤ y) :
    (fun x => 𝔈 (cliffordLaplaceUpper u (y, x))) =
      boundaryFourier (fun t => Real.exp (-(euclideanNorm t * y)) • orientationUpper u t) :=
  funext fun x => cliffordLaplaceUpper_eq_boundaryFourier_of_integrable hu h0 (y, x)
    (integrable_exp_neg_smul hu hui hy)

/-- `L₋u(−y, ·) = −F(e^{−|t| y} P₋u)` on `y ≥ 0`. -/
theorem cliffordLaplaceLower_slice_eq (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u) {y : ℝ} (hy : 0 ≤ y) :
    (fun x => 𝔈 (cliffordLaplaceLower u (-y, x))) =
      -boundaryFourier (fun t => Real.exp (-(euclideanNorm t * y)) • orientationLower u t) := by
  funext x
  have hi : Integrable fun t => Real.exp (euclideanNorm t * (-y, x).1) • u t := by
    simpa only [mul_neg] using integrable_exp_neg_smul hu hui hy
  have h := cliffordLaplaceLower_eq_neg_boundaryFourier_of_integrable hu h0 (-y, x) hi
  rw [Pi.neg_apply, h]
  simp only [mul_neg]

/-- **The estimate of Theorem 31.9 for functions** [BDS82, 31.9, p. 257]: for `u` continuous,
integrable and vanishing in `B̄(0, R)`, `‖L₊u(x)‖ ≤ C e^{−R x₀}` on `x₀ ≥ 0`, with
`C = B ∫ ‖P₊u‖`. -/
theorem norm_cliffordLaplaceUpper_le (hu : Continuous u) (hui : Integrable u) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) {p : ℝ × EuclideanPoint n}
    (hp : 0 ≤ p.1) :
    ‖𝔈 (cliffordLaplaceUpper u p)‖ ≤
      ‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n) * (∫ t, ‖orientationUpper u t‖) *
        Real.exp (-(R * p.1)) := by
  obtain ⟨y, x⟩ := p
  dsimp only at hp ⊢
  have h0 := zero_notMem_tsupport_of_le hR0 hR
  obtain ⟨hc, hi⟩ := orientationUpper_continuous_integrable hu hui h0
  have h : 𝔈 (cliffordLaplaceUpper u (y, x)) = boundaryFourier
      (fun t => Real.exp (-(euclideanNorm t * y)) • orientationUpper u t) x :=
    congrFun (cliffordLaplaceUpper_slice_eq hu hui h0 hp) x
  rw [h]
  refine (norm_boundaryFourier_le (integrable_exp_neg_smul hc hi hp) x).trans ?_
  rw [mul_assoc _ (∫ t, ‖orientationUpper u t‖), ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_exp_neg_smul hc hi hp).norm
    (hi.norm.mul_const _) fun t => ?_) boundaryFourierBound_nonneg
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp _)]
  by_cases ht : euclideanNorm t ≤ R
  · rw [orientationUpper_eq_zero_of_le hR ht, norm_zero, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_right (not_le.1 ht).le hp
    linarith

/-- **The estimate of Theorem 31.9 for functions, lower part**: `‖L₋u(x)‖ ≤ C e^{R x₀}` on
`x₀ ≤ 0`, with `C = B ∫ ‖P₋u‖`. -/
theorem norm_cliffordLaplaceLower_le (hu : Continuous u) (hui : Integrable u) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ≤ 0) :
    ‖𝔈 (cliffordLaplaceLower u p)‖ ≤
      ‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n) * (∫ t, ‖orientationLower u t‖) *
        Real.exp (R * p.1) := by
  obtain ⟨y, x⟩ := p
  dsimp only at hp ⊢
  have h0 := zero_notMem_tsupport_of_le hR0 hR
  obtain ⟨hc, hi⟩ := orientationLower_continuous_integrable hu hui h0
  have hp' : 0 ≤ -y := by linarith
  have h : 𝔈 (cliffordLaplaceLower u (-(-y), x)) = -boundaryFourier
      (fun t => Real.exp (-(euclideanNorm t * -y)) • orientationLower u t) x :=
    congrFun (cliffordLaplaceLower_slice_eq hu hui h0 hp') x
  rw [neg_neg] at h
  rw [h, norm_neg]
  refine (norm_boundaryFourier_le (integrable_exp_neg_smul hc hi hp') x).trans ?_
  rw [mul_assoc _ (∫ t, ‖orientationLower u t‖), ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_exp_neg_smul hc hi hp').norm
    (hi.norm.mul_const _) fun t => ?_) boundaryFourierBound_nonneg
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp _)]
  by_cases ht : euclideanNorm t ≤ R
  · rw [orientationLower_eq_zero_of_le hR ht, norm_zero, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_right (not_le.1 ht).le hp'
    linarith

/-! ## The boundary values: Theorems 31.10 and 31.11 for functions -/

/-- `L₊u(y, x) → F(P₊u)(x)` as `y → 0+`. -/
theorem tendsto_cliffordLaplaceUpper (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u) (x : EuclideanPoint n) :
    Tendsto (fun y => 𝔈 (cliffordLaplaceUpper u (y, x))) (𝓝[>] 0)
      (𝓝 (boundaryFourier (orientationUpper u) x)) := by
  obtain ⟨hc, hi⟩ := orientationUpper_continuous_integrable hu hui h0
  refine (tendsto_boundaryFourier_damped hc hi x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  exact (congrFun (cliffordLaplaceUpper_slice_eq hu hui h0 hy.le) x).symm

/-- `L₋u(−y, x) → −F(P₋u)(x)` as `y → 0+`. -/
theorem tendsto_cliffordLaplaceLower (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u) (x : EuclideanPoint n) :
    Tendsto (fun y => 𝔈 (cliffordLaplaceLower u (-y, x))) (𝓝[>] 0)
      (𝓝 (-boundaryFourier (orientationLower u) x)) := by
  obtain ⟨hc, hi⟩ := orientationLower_continuous_integrable hu hui h0
  refine (tendsto_boundaryFourier_damped hc hi x).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  exact (congrFun (cliffordLaplaceLower_slice_eq hu hui h0 hy.le) x).symm

/-- `F(P₊u) + F(P₋u) = Fu`. -/
theorem boundaryFourier_orientationUpper_add_orientationLower (hu : Continuous u)
    (hui : Integrable u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u) (x : EuclideanPoint n) :
    boundaryFourier (orientationUpper u) x + boundaryFourier (orientationLower u) x =
      boundaryFourier u x := by
  simp only [boundaryFourier]
  rw [← integral_add
    (integrable_boundaryFourier_integrand (orientationUpper_continuous_integrable hu hui h0).2 x)
    (integrable_boundaryFourier_integrand (orientationLower_continuous_integrable hu hui h0).2 x)]
  simp only [← map_add, ← Pi.add_apply (orientationUpper u), orientationUpper_add_orientationLower]

/-- **The boundary value of the Laplace transform is the Fourier transform, pointwise**
[BDS82, 31.10, p. 257; 31.4, p. 254]: for `u` continuous, integrable and vanishing near the
origin, `L₊u(x₀, x) − L₋u(−x₀, x) → Fu(x)` as `x₀ → 0+`, with `L₊u(x₀, ·) → F(P₊u)` and
`L₋u(−x₀, ·) → −F(P₋u)`. -/
theorem tendsto_cliffordLaplace_jump (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u) (x : EuclideanPoint n) :
    Tendsto (fun y => 𝔈 (cliffordLaplaceUpper u (y, x)) - 𝔈 (cliffordLaplaceLower u (-y, x)))
      (𝓝[>] 0) (𝓝 (boundaryFourier u x)) := by
  have h := (tendsto_cliffordLaplaceUpper hu hui h0 x).sub
    (tendsto_cliffordLaplaceLower hu hui h0 x)
  rwa [sub_neg_eq_add, boundaryFourier_orientationUpper_add_orientationLower hu hui h0] at h

/-- **Theorem [BDS82, 31.11, p. 257] for functions**: for `u` continuous, integrable and
vanishing near the origin and `ψ` integrable,

`lim_{x₀ → 0+} ∫ ψ(x) [L₊u(x₀, x) − L₋u(−x₀, x)] dx = ∫ ψ(x) Fu(x) dx = ⟨Fu, ψ⟩`,

functions paired with test functions as `⟨g, ψ⟩ = ∫ ψ g` (`Transform/FourierRight.lean`);
by dominated convergence with the bound `‖L₊u(x₀, x)‖ ≤ B ∫ ‖P₊u‖`. -/
theorem tendsto_integral_mul_cliffordLaplace_jump (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u)
    {ψ : EuclideanPoint n → EuclideanCliffordCoordinates n} (hψ : Integrable ψ) :
    Tendsto (fun y => ∫ x, 𝕄 (ψ x)
        (𝔈 (cliffordLaplaceUpper u (y, x)) - 𝔈 (cliffordLaplaceLower u (-y, x))))
      (𝓝[>] 0) (𝓝 (∫ x, 𝕄 (ψ x) (boundaryFourier u x))) := by
  obtain ⟨hcU, hiU⟩ := orientationUpper_continuous_integrable hu hui h0
  obtain ⟨hcL, hiL⟩ := orientationLower_continuous_integrable hu hui h0
  set B := ‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)
  have hB : 0 ≤ B := boundaryFourierBound_nonneg
  set C := B * (∫ t, ‖orientationUpper u t‖) + B * ∫ t, ‖orientationLower u t‖
  have hslice : ∀ y : ℝ, 0 < y → ∀ x,
      𝔈 (cliffordLaplaceUpper u (y, x)) - 𝔈 (cliffordLaplaceLower u (-y, x)) =
      boundaryFourier (fun t => Real.exp (-(euclideanNorm t * y)) • orientationUpper u t) x +
        boundaryFourier (fun t => Real.exp (-(euclideanNorm t * y)) • orientationLower u t) x :=
    fun y hy x => by
      have h1 : 𝔈 (cliffordLaplaceUpper u (y, x)) = boundaryFourier
          (fun t => Real.exp (-(euclideanNorm t * y)) • orientationUpper u t) x :=
        congrFun (cliffordLaplaceUpper_slice_eq hu hui h0 hy.le) x
      have h2 : 𝔈 (cliffordLaplaceLower u (-y, x)) = -boundaryFourier
          (fun t => Real.exp (-(euclideanNorm t * y)) • orientationLower u t) x :=
        congrFun (cliffordLaplaceLower_slice_eq hu hui h0 hy.le) x
      rw [h1, h2, sub_neg_eq_add]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖𝕄‖ * ‖ψ x‖ * C) ?_ ?_
    ((hψ.norm.const_mul _).mul_const _) (Eventually.of_forall fun x =>
      (((𝕄 (ψ x)).continuous.tendsto _).comp (tendsto_cliffordLaplace_jump hu hui h0 x)))
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hc : Continuous fun x =>
        𝔈 (cliffordLaplaceUpper u (y, x)) - 𝔈 (cliffordLaplaceLower u (-y, x)) := by
      simp only [hslice y hy]
      exact (continuous_boundaryFourier_of_integrable (integrable_exp_neg_smul hcU hiU hy.le)).add
        (continuous_boundaryFourier_of_integrable (integrable_exp_neg_smul hcL hiL hy.le))
    exact (𝕄).aestronglyMeasurable_comp₂ hψ.1 hc.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    refine Eventually.of_forall fun x => ((𝕄).le_opNorm₂ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hslice y hy x]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_boundaryFourier_le (integrable_exp_neg_smul hcU hiU hy.le) x).trans ?_
      exact mul_le_mul_of_nonneg_left (integral_mono (integrable_exp_neg_smul hcU hiU hy.le).norm
        hiU.norm (norm_exp_neg_smul_le _ hy.le)) hB
    · refine (norm_boundaryFourier_le (integrable_exp_neg_smul hcL hiL hy.le) x).trans ?_
      exact mul_le_mul_of_nonneg_left (integral_mono (integrable_exp_neg_smul hcL hiL hy.le).norm
        hiL.norm (norm_exp_neg_smul_le _ hy.le)) hB

/-- **Theorem [BDS82, 31.11, p. 257] for functions, the transform on the test function**: for
`ψ` continuous and integrable as well, the limit is `⟨u, ψF⟩ = ∫ (ψF)(t) u(t) dt`, the source's
`⟨T, α_ε φF⟩ = ⟨FT, φ⟩`, by the multiplication formula `integral_boundaryFourierRight_mul`. -/
theorem tendsto_integral_mul_cliffordLaplace_jump_right (hu : Continuous u) (hui : Integrable u)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport u)
    {ψ : EuclideanPoint n → EuclideanCliffordCoordinates n} (hψc : Continuous ψ)
    (hψ : Integrable ψ) :
    Tendsto (fun y => ∫ x, 𝕄 (ψ x)
        (𝔈 (cliffordLaplaceUpper u (y, x)) - 𝔈 (cliffordLaplaceLower u (-y, x))))
      (𝓝[>] 0) (𝓝 (∫ t, 𝕄 (boundaryFourierRight ψ t) (u t))) := by
  rw [integral_boundaryFourierRight_mul hψc hψ hu hui]
  exact tendsto_integral_mul_cliffordLaplace_jump hu hui h0 hψ

end Integrable

/-! ## Uniqueness: Theorem 31.12 for functions -/

/-- **The Laplace transform determines the function** [BDS82, 31.12, p. 259, uniqueness]: for
`u`, `v` continuous, integrable, vanishing near the origin, with integrable Fourier transforms
(e.g. in `S_(r)(ℝⁿ; A)`), `L₊u = L₊v` on `x₀ > 0` and `L₋u = L₋v` on `x₀ < 0` force `u = v`:
both jumps are `Fu = Fv`, and `F⁻¹F` is the identity. -/
theorem eq_of_cliffordLaplace_eq {u v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (hui : Integrable u) (hFu : Integrable (boundaryFourier u))
    (hu0 : (0 : EuclideanPoint n) ∉ tsupport u)
    (hv : Continuous v) (hvi : Integrable v) (hFv : Integrable (boundaryFourier v))
    (hv0 : (0 : EuclideanPoint n) ∉ tsupport v)
    (hU : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      cliffordLaplaceUpper u p = cliffordLaplaceUpper v p)
    (hL : ∀ p : ℝ × EuclideanPoint n, p.1 < 0 →
      cliffordLaplaceLower u p = cliffordLaplaceLower v p) :
    u = v := by
  have hF : boundaryFourier u = boundaryFourier v := funext fun x => by
    refine tendsto_nhds_unique (tendsto_cliffordLaplace_jump hu hui hu0 x)
      ((tendsto_cliffordLaplace_jump hv hvi hv0 x).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [hU (y, x) hy, hL (-y, x) (by simpa using hy)]
  rw [← boundaryFourierInv_boundaryFourier_of_integrable hu hui hFu,
    ← boundaryFourierInv_boundaryFourier_of_integrable hv hvi hFv, hF]

/-- **Lemma 31.5 with uniqueness** [BDS82, 31.5, pp. 255–256; 31.12, p. 259]: for `f` left
monogenic in `ℝ^{n+1} ∖ {x₀ = 0}` with `|x^β ∂^α f(x)| ≤ C e^{(ε − R)|x₀|}` for every
`0 < ε < R`, there is exactly one `u ∈ S_(r)(ℝⁿ; A)` vanishing in `B̄(0, R)` with `f = L₊u` on
`x₀ > 0` and `f = L₋u` on `x₀ < 0`: the function counterpart of the source's "unique `T` zero in
`B̊(0, R)` with `LT = f`", under the hypotheses of 31.5 instead of those of 31.12. -/
theorem existsUnique_isRapidlyDecreasing_eq_cliffordLaplace_of_monogenic
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f {p | p.1 ≠ 0}) {R : ℝ} (hR0 : 0 < R)
    (hgrowth : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → (L.map fun j => |p.2 j|).prod *
        ‖ckCoordPartialWord A (ckCoordinates f) p‖ ≤ C * Real.exp ((ε - R) * |p.1|)) :
    ∃! u : EuclideanPoint n → EuclideanCliffordCoordinates n, IsRapidlyDecreasing u ∧
      (∀ t, euclideanNorm t ≤ R → u t = 0) ∧
      (∀ p : ℝ × EuclideanPoint n, 0 < p.1 → f p = cliffordLaplaceUpper u p) ∧
      (∀ p : ℝ × EuclideanPoint n, p.1 < 0 → f p = cliffordLaplaceLower u p) := by
  obtain ⟨u, hu, -, -, hu0, -, -, hLu, hLl⟩ :=
    exists_isRapidlyDecreasing_eq_cliffordLaplace_of_monogenic hf hR0 hgrowth
  refine ⟨u, ⟨hu, hu0, hLu, hLl⟩, fun v ⟨hv, hv0, hLv, hLlv⟩ => ?_⟩
  exact eq_of_cliffordLaplace_eq hv.1.continuous hv.integrable hv.integrable_boundaryFourier
    (zero_notMem_tsupport_of_le hR0 hv0) hu.1.continuous hu.integrable
    hu.integrable_boundaryFourier (zero_notMem_tsupport_of_le hR0 hu0)
    (fun p hp => (hLv p hp).symm.trans (hLu p hp))
    (fun p hp => (hLlv p hp).symm.trans (hLl p hp))

/-! ## The general case: Theorem 31.13 for test functions -/

section Split

/-- The integrand of `L±u`, for `u` continuous with compact support away from the origin, is
integrable. -/
theorem integrable_kernel_mul_of_hasCompactSupport
    {G : EuclideanPoint n → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ContDiffOn ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (G q.2 q.1))
      (univ ×ˢ {t | t ≠ 0}))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u)
    (p : ℝ × EuclideanPoint n) : Integrable fun t => 𝕄 (𝔈 (G t p)) (u t) := by
  have hpt : Continuous fun t : EuclideanPoint n => (p, t) := by fun_prop
  have hGo : ContinuousOn (fun t => 𝔈 (G t p)) {t | t ≠ 0} := by
    have h := hG.continuousOn.comp hpt.continuousOn (fun t ht => ⟨mem_univ _, ht⟩)
    exact h
  refine (continuous_of_continuousOn_ne_zero (((𝕄).continuous.comp_continuousOn hGo).clm_apply
    hu.continuousOn) (isClosed_tsupport u) h0 fun t ht => ?_).integrable_of_hasCompactSupport
    (huc.mono fun t ht h => ht (by simp only [h, map_zero]))
  rw [image_eq_zero_of_notMem_tsupport ht, map_zero]

/-- The integrand of `Fu`, for `u` continuous with compact support, is integrable. -/
theorem integrable_cliffordFourier_integrand
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) (p : ℝ × EuclideanPoint n) :
    Integrable fun t => 𝕄 (𝔈 (cliffordExp t p)) (u t) := by
  have hpt : Continuous fun t : EuclideanPoint n => (p, t) := by fun_prop
  exact (((𝕄).continuous.comp ((contDiff_cliffordExp (n := n)).continuous.comp hpt)).clm_apply
    hu).integrable_of_hasCompactSupport
    (huc.mono fun t ht h => ht (by simp only [h, map_zero]))

variable {u₁ u₂ v₁ v₂ : EuclideanPoint n → EuclideanCliffordCoordinates n}

/-- `L₊u₁ − L₊v₁ = L₊(u₁ − v₁)`, in coordinates. -/
theorem cliffordLaplaceUpper_sub (hu : Continuous u₁) (huc : HasCompactSupport u₁)
    (hu0 : (0 : EuclideanPoint n) ∉ tsupport u₁) (hv : Continuous v₁)
    (hvc : HasCompactSupport v₁) (hv0 : (0 : EuclideanPoint n) ∉ tsupport v₁)
    (p : ℝ × EuclideanPoint n) :
    𝔈 (cliffordLaplaceUpper u₁ p) - 𝔈 (cliffordLaplaceUpper v₁ p) =
      𝔈 (cliffordLaplaceUpper (u₁ - v₁) p) := by
  simp only [cliffordLaplaceUpper, LinearEquiv.apply_symm_apply]
  rw [← integral_sub (integrable_kernel_mul_of_hasCompactSupport contDiffOn_cliffordExpUpper
    hu huc hu0 p) (integrable_kernel_mul_of_hasCompactSupport contDiffOn_cliffordExpUpper
    hv hvc hv0 p)]
  simp only [Pi.sub_apply, map_sub]

/-- `L₋u₁ − L₋v₁ = L₋(u₁ − v₁)`, in coordinates. -/
theorem cliffordLaplaceLower_sub (hu : Continuous u₁) (huc : HasCompactSupport u₁)
    (hu0 : (0 : EuclideanPoint n) ∉ tsupport u₁) (hv : Continuous v₁)
    (hvc : HasCompactSupport v₁) (hv0 : (0 : EuclideanPoint n) ∉ tsupport v₁)
    (p : ℝ × EuclideanPoint n) :
    𝔈 (cliffordLaplaceLower u₁ p) - 𝔈 (cliffordLaplaceLower v₁ p) =
      𝔈 (cliffordLaplaceLower (u₁ - v₁) p) := by
  simp only [cliffordLaplaceLower, LinearEquiv.apply_symm_apply]
  rw [← integral_sub (integrable_kernel_mul_of_hasCompactSupport contDiffOn_cliffordExpLower
    hu huc hu0 p) (integrable_kernel_mul_of_hasCompactSupport contDiffOn_cliffordExpLower
    hv hvc hv0 p)]
  simp only [Pi.sub_apply, map_sub]

/-- `Fu₂ − Fv₂ = F(u₂ − v₂)`, in coordinates. -/
theorem cliffordFourier_sub (hu : Continuous u₂) (huc : HasCompactSupport u₂)
    (hv : Continuous v₂) (hvc : HasCompactSupport v₂) (p : ℝ × EuclideanPoint n) :
    𝔈 (cliffordFourier u₂ p) - 𝔈 (cliffordFourier v₂ p) = 𝔈 (cliffordFourier (u₂ - v₂) p) := by
  simp only [cliffordFourier, LinearEquiv.apply_symm_apply]
  rw [← integral_sub (integrable_cliffordFourier_integrand hu huc p)
    (integrable_cliffordFourier_integrand hv hvc p)]
  simp only [Pi.sub_apply, map_sub]

/-- **The generalized Laplace transform of `u = u₁ + u₂`** [BDS82, 31.13, pp. 260–261], `u₁`
vanishing near the origin and `u₂` of compact support:

`Lu(x) = L₊u₁(x) + ½ Fu₂(x)` for `x₀ > 0`,   `Lu(x) = L₋u₁(x) − ½ Fu₂(x)` for `x₀ < 0`,

the source's `LT = LT₁ ± ½ FT₂` for `T = T₁ + T₂`; the value on `x₀ = 0`, outside the domain
`ℝ^{m+1}_≠` of the source, is that of the lower formula. -/
def cliffordLaplaceSplit (u₁ u₂ : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  if 0 < p.1 then cliffordLaplaceUpper u₁ p + (1 / 2 : ℝ) • cliffordFourier u₂ p
  else cliffordLaplaceLower u₁ p - (1 / 2 : ℝ) • cliffordFourier u₂ p

/-- Without the compact part, the split transform is `L₊u₁` on `x₀ > 0` and `L₋u₁` on
`x₀ ≤ 0`. -/
theorem cliffordLaplaceSplit_zero (u₁ : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) :
    cliffordLaplaceSplit u₁ 0 p =
      if 0 < p.1 then cliffordLaplaceUpper u₁ p else cliffordLaplaceLower u₁ p := by
  have h : cliffordFourier (0 : EuclideanPoint n → EuclideanCliffordCoordinates n) p = 0 := by
    simp [cliffordFourier]
  simp [cliffordLaplaceSplit, h]

/-- **`Lu` is left monogenic in `ℝ^{n+1}_≠`** [BDS82, 31.13, p. 261]: on each half-space it is
the restriction of the entire `L₊u₁ + ½ Fu₂`, resp. `L₋u₁ − ½ Fu₂`. -/
theorem smoothCKMonogenicOnNhd_cliffordLaplaceSplit (hu₁ : Continuous u₁)
    (hu₁c : HasCompactSupport u₁) (hu₁0 : (0 : EuclideanPoint n) ∉ tsupport u₁)
    (hu₂ : Continuous u₂) (hu₂c : HasCompactSupport u₂) :
    SmoothCKMonogenicOnNhd (cliffordLaplaceSplit u₁ u₂) {p | p.1 ≠ 0} := by
  have hF := (smoothCKMonogenicOnNhd_cliffordFourier hu₂ hu₂c).const_smul isOpen_univ (1 / 2)
  intro p hp
  rcases lt_or_gt_of_ne (show p.1 ≠ 0 from hp) with hneg | hpos
  · have hG := (smoothCKMonogenicOnNhd_cliffordLaplaceLower hu₁ hu₁c hu₁0).sub isOpen_univ hF
    refine (hG p (mem_univ _)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show p ∈ {q : ℝ × EuclideanPoint n | q.1 < 0} from hneg)] with q (hq : q.1 < 0)
    exact (ite_eq_right (not_lt.2 hq.le)).symm
  · have hG := (smoothCKMonogenicOnNhd_cliffordLaplaceUpper hu₁ hu₁c hu₁0).add isOpen_univ hF
    refine (hG p (mem_univ _)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show p ∈ {q : ℝ × EuclideanPoint n | 0 < q.1} from hpos)] with q (hq : 0 < q.1)
    exact (ite_eq_left hq).symm

/-- An entire monogenic function is continuous in coordinates. -/
theorem continuous_ckCoordinates_of_entire {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G univ) : Continuous (ckCoordinates G) :=
  continuousOn_univ.1 ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_univ).1 hG).1.continuousOn

/-- **The boundary value of `Lu` is `Fu`** [BDS82, 31.13, p. 261]: for `u = u₁ + u₂` as in
`cliffordLaplaceSplit`, `Lu(x₀, x) − Lu(−x₀, x) → F(u₁ + u₂)(x)` as `x₀ → 0+`; the source's
"`FT = FT₁ + FT₂` is the boundary value of `LT`", pointwise. -/
theorem tendsto_cliffordLaplaceSplit_jump (hu₁ : Continuous u₁)
    (hu₁c : HasCompactSupport u₁) (hu₁0 : (0 : EuclideanPoint n) ∉ tsupport u₁)
    (hu₂ : Continuous u₂) (hu₂c : HasCompactSupport u₂) (x : EuclideanPoint n) :
    Tendsto (fun y => 𝔈 (cliffordLaplaceSplit u₁ u₂ (y, x)) -
        𝔈 (cliffordLaplaceSplit u₁ u₂ (-y, x))) (𝓝[>] 0)
      (𝓝 (boundaryFourier (u₁ + u₂) x)) := by
  have hF := (smoothCKMonogenicOnNhd_cliffordFourier hu₂ hu₂c).const_smul isOpen_univ (1 / 2)
  have hGp := continuous_ckCoordinates_of_entire
    ((smoothCKMonogenicOnNhd_cliffordLaplaceUpper hu₁ hu₁c hu₁0).add isOpen_univ hF)
  have hGm := continuous_ckCoordinates_of_entire
    ((smoothCKMonogenicOnNhd_cliffordLaplaceLower hu₁ hu₁c hu₁0).sub isOpen_univ hF)
  have hp : Tendsto (fun y : ℝ => ((y, x) : ℝ × EuclideanPoint n)) (𝓝[>] 0) (𝓝 (0, x)) :=
    ((by fun_prop : Continuous fun y : ℝ => ((y, x) : ℝ × EuclideanPoint n)).tendsto' 0 (0, x)
      rfl).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun y : ℝ => ((-y, x) : ℝ × EuclideanPoint n)) (𝓝[>] 0) (𝓝 (0, x)) :=
    ((by fun_prop : Continuous fun y : ℝ => ((-y, x) : ℝ × EuclideanPoint n)).tendsto' 0 (0, x)
      (by simp)).mono_left nhdsWithin_le_nhds
  have h := ((hGp.tendsto _).comp hp).sub ((hGm.tendsto _).comp hm)
  have hlim : ckCoordinates (fun q => cliffordLaplaceUpper u₁ q +
        (1 / 2 : ℝ) • cliffordFourier u₂ q) (0, x) -
      ckCoordinates (fun q => cliffordLaplaceLower u₁ q -
        (1 / 2 : ℝ) • cliffordFourier u₂ q) (0, x) = boundaryFourier (u₁ + u₂) x := by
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
    simp only [ckCoordinates, map_add, map_sub, map_smul, h3, e1, e2]
    module
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have eU : cliffordLaplaceSplit u₁ u₂ (y, x) =
      cliffordLaplaceUpper u₁ (y, x) + (1 / 2 : ℝ) • cliffordFourier u₂ (y, x) := ite_eq_left hy
  have eL : cliffordLaplaceSplit u₁ u₂ (-y, x) =
      cliffordLaplaceLower u₁ (-y, x) - (1 / 2 : ℝ) • cliffordFourier u₂ (-y, x) :=
    ite_eq_right (show ¬ (0 : ℝ) < -y by linarith)
  rw [eU, eL]
  rfl

/-- **`Lu` does not depend on the splitting, up to an entire function** [BDS82, 31.13,
pp. 260–261; 31.14, p. 262]: if `u₁ + u₂ = v₁ + v₂` (`u₁`, `v₁` vanishing near the origin), then
`L(u₁, u₂) − L(v₁, v₂)` is, on `x₀ ≠ 0`, the restriction of the left entire function
`½ (L₊w + L₋w)`, `w = u₁ − v₁ = v₂ − u₂`; the function counterpart of `ker BV = Ψ`. -/
theorem exists_entire_eq_cliffordLaplaceSplit_sub (hu₁ : Continuous u₁)
    (hu₁c : HasCompactSupport u₁) (hu₁0 : (0 : EuclideanPoint n) ∉ tsupport u₁)
    (hu₂ : Continuous u₂) (hu₂c : HasCompactSupport u₂) (hv₁ : Continuous v₁)
    (hv₁c : HasCompactSupport v₁) (hv₁0 : (0 : EuclideanPoint n) ∉ tsupport v₁)
    (hv₂ : Continuous v₂) (hv₂c : HasCompactSupport v₂) (huv : u₁ + u₂ = v₁ + v₂) :
    ∃ g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd g univ ∧ ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 →
        cliffordLaplaceSplit u₁ u₂ p - cliffordLaplaceSplit v₁ v₂ p = g p := by
  have hw : Continuous (u₁ - v₁) := hu₁.sub hv₁
  have hwc : HasCompactSupport (u₁ - v₁) := hu₁c.sub hv₁c
  have hw0 : (0 : EuclideanPoint n) ∉ tsupport (u₁ - v₁) := by
    rw [notMem_tsupport_iff_eventuallyEq] at hu₁0 hv₁0 ⊢
    filter_upwards [hu₁0, hv₁0] with t h1 h2
    simp only [Pi.sub_apply, h1, h2, Pi.zero_apply, sub_zero]
  have hw' : v₂ - u₂ = u₁ - v₁ := by
    funext t
    have := congrFun huv t
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    rw [sub_eq_sub_iff_add_eq_add, add_comm (v₂ t), ← this]
  refine ⟨fun p => (1 / 2 : ℝ) •
      (cliffordLaplaceUpper (u₁ - v₁) p + cliffordLaplaceLower (u₁ - v₁) p),
    ((smoothCKMonogenicOnNhd_cliffordLaplaceUpper hw hwc hw0).add isOpen_univ
      (smoothCKMonogenicOnNhd_cliffordLaplaceLower hw hwc hw0)).const_smul isOpen_univ _,
    fun p hp => (𝔈).injective ?_⟩
  have hFw := congrArg (𝔈) (cliffordFourier_eq_sub hw hwc hw0 p)
  have hF := cliffordFourier_sub hv₂ hv₂c hu₂ hu₂c p
  rw [hw'] at hF
  rw [map_sub, ← hF] at hFw
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have hL := cliffordLaplaceLower_sub hu₁ hu₁c hu₁0 hv₁ hv₁c hv₁0 p
    rw [cliffordLaplaceSplit, cliffordLaplaceSplit, ite_eq_right (not_lt.2 hneg.le),
      ite_eq_right (not_lt.2 hneg.le)]
    simp only [map_sub, map_smul, map_add]
    linear_combination (norm := module) hL + (1 / 2 : ℝ) • hFw
  · have hU := cliffordLaplaceUpper_sub hu₁ hu₁c hu₁0 hv₁ hv₁c hv₁0 p
    rw [cliffordLaplaceSplit, cliffordLaplaceSplit, ite_eq_left hpos, ite_eq_left hpos]
    simp only [map_sub, map_smul, map_add]
    linear_combination (norm := module) hU - (1 / 2 : ℝ) • hFw

/-- **The splitting of [BDS82, 31.13, p. 260] with the cut-off of 31.7, p. 256**: for `u`
smooth with compact support and `0 < ε < R`, `u = u₁ + u₂` with `u₁ = α_ε u`, `u₂ = (1 − α_ε) u`
smooth with compact support, `u₁ = 0` in `B̄(0, R − ε)` and `u₂ = 0` on `|t| ≥ R − ε/2`; here
`α_ε(t) = s((|t|² − (R − ε)²) / ((R − ε/2)² − (R − ε)²))`, `s` the smooth transition. -/
theorem exists_cliffordLaplace_splitting
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ∃ u₁ u₂ : EuclideanPoint n → EuclideanCliffordCoordinates n,
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧ (∀ t, euclideanNorm t ≤ R - ε → u₁ t = 0) ∧
      ContDiff ℝ ∞ u₂ ∧ HasCompactSupport u₂ ∧ (∀ t, R - ε / 2 ≤ euclideanNorm t → u₂ t = 0) ∧
      u₁ + u₂ = u := by
  obtain ⟨d, hd_def⟩ : ∃ d, d = (R - ε / 2) ^ 2 - (R - ε) ^ 2 := ⟨_, rfl⟩
  have hd : 0 < d := by
    rw [hd_def]
    nlinarith [mul_pos hε (show 0 < 4 * R - 3 * ε by linarith)]
  obtain ⟨a, ha_def⟩ : ∃ a : EuclideanPoint n → ℝ,
      a = fun t => Real.smoothTransition (((∑ i, t i ^ 2) - (R - ε) ^ 2) / d) := ⟨_, rfl⟩
  have ha : ContDiff ℝ ∞ a := by
    rw [ha_def]
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨a • u, (fun t => 1 - a t) • u, ha.smul hu, huc.smul_left, fun t ht => ?_,
    (contDiff_const.sub ha).smul hu, huc.smul_left, fun t ht => ?_, ?_⟩
  · have h2 : ∑ i, t i ^ 2 ≤ (R - ε) ^ 2 := by
      rw [← euclideanNormSq.eq_1, ← sq_euclideanNorm]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    have h3 : ((∑ i, t i ^ 2) - (R - ε) ^ 2) / d ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [Pi.smul_apply', ha_def]
    beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos h3, zero_smul]
  · have h2 : (R - ε / 2) ^ 2 ≤ ∑ i, t i ^ 2 := by
      rw [← euclideanNormSq.eq_1, ← sq_euclideanNorm]
      exact pow_le_pow_left₀ (by linarith) ht 2
    have h3 : 1 ≤ ((∑ i, t i ^ 2) - (R - ε) ^ 2) / d :=
      (one_le_div hd).2 (by rw [hd_def]; linarith)
    rw [Pi.smul_apply', ha_def]
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le h3, sub_self, zero_smul]
  · funext t
    rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply', ← add_smul,
      show a t + (1 - a t) = 1 by ring, one_smul]

end Split

end CliffordAnalysis

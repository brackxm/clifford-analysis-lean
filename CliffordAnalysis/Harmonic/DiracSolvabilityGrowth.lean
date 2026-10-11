/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.DiracSolvability
import CliffordAnalysis.Harmonic.MonogenicSpace
import Mathlib.Analysis.PSeries

/-!
# `D f = g` with slow growth

For `g` of class `C¹` on `ℝ^{n+1}` with `|g(x)| ≤ c (1 + |x|)^l`, `n + 1 ≥ 2`, there is `f` with `D f = g` and
`|f(x)| ≤ C (1 + |x|)^{2l + 4}` [BDS82, 19.4, p. 162].

* `integral_indicator_euclideanNorm_rpow`, `integral_indicator_euclideanNorm_sub_le_one` — `∫_{|t| ≤ ρ} |t|^{1−N} = σρ` and
  `vol{|x − t| ≤ ρ} = σρ^N/N`.
* `exists_norm_teodorescu_le` — **the Teodorescu transform of data bounded by `M` on `|y| ≤ ρ` is bounded by `K ρ M`**,
  uniformly in the point.
* `cliffordTaylorPoly`, `smoothDirac_cliffordTaylorPoly` — the Taylor polynomial of degree `L` at `0` of a monogenic
  function, monogenic; `norm_cliffordTaylorTerm_le` — **the Cauchy estimates**
  `‖D^m F(0)(x, …, x)/m!‖ ≤ M ((n + 1) e |x|/R)^m` through the interior estimates for the harmonic coordinates;
  `norm_cliffordTaylorPoly_le`, `norm_sub_cliffordTaylorPoly_le` — the polynomial bound and the Taylor remainder.
* `exists_smoothDirac_eq_of_norm_le` — **`D f = g` with slow growth** [BDS82, 19.4].

## The argument

As [BDS82, 19.4] and `exists_smoothDirac_eq_regular`: `g` is cut by annuli into pieces `Gₖ` supported in
`k ≤ |x| ≤ k + 2`, bounded by `c (k + 3)^l`; their Teodorescu transforms `Tₖ` are bounded by `K₀ c (k + 3)^{l+1}`
and monogenic on `|x| < k`. Instead of the Runge approximations of the general case, each `Tₖ`, `k ≥ 2`, is corrected by
its Taylor polynomial of degree `l + 2` at `0`: on `|x| < p` and for `k` beyond `2(n + 1)ep + 3`, the remainder is at
most a constant times `p^{l+3}/(k + 1)²`, so `f = ∑ₖ (Tₖ − Taylor)` converges, and the finitely many other terms grow
like `p^{2l+4}`. The source's `g` is continuous and the equation distributional; here `g` is `C¹`, as in
`exists_smoothDirac_eq_regular`, and `f` is as regular as `g`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The Teodorescu transform of bounded data on a ball -/

/-- `∫_{|t| ≤ ρ} |t|^{1−N} dt = σ ρ`. -/
theorem integral_indicator_euclideanNorm_rpow (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∫ t : EuclideanPoint (n + 1), {t | euclideanNorm t ≤ ρ}.indicator
      (fun t => euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ))) t = (sphereMeasure (n + 1)).real univ * ρ := by
  have h := integral_radial (n := n + 1) (Nat.succ_pos n)
    (fun r => if r ≤ ρ then r ^ (1 - ((n + 1 : ℕ) : ℝ)) else 0)
  have hl : (fun t : EuclideanPoint (n + 1) => {t | euclideanNorm t ≤ ρ}.indicator
      (fun t => euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ))) t) =
      fun t => if euclideanNorm t ≤ ρ then euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ)) else 0 := by
    funext t; simp [Set.indicator_apply]
  rw [hl, h, smul_eq_mul]
  congr 1
  have hr : ∀ r ∈ Ioi (0 : ℝ), r ^ (n + 1 - 1) • (if r ≤ ρ then r ^ (1 - ((n + 1 : ℕ) : ℝ)) else 0) =
      (Ioc 0 ρ).indicator (fun _ => (1 : ℝ)) r := by
    intro r hr
    have hr0 : 0 < r := hr
    simp only [Set.indicator_apply, mem_Ioc, hr0, true_and, smul_eq_mul]
    split_ifs
    · rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; push_cast; simp
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi hr, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul,
    mul_one, measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
  simp [hρ]

/-- `vol{|x − t| ≤ ρ} = σ ρ^N / N`. -/
theorem integral_indicator_euclideanNorm_sub_le_one (x : EuclideanPoint (n + 1)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∫ t : EuclideanPoint (n + 1), {t | euclideanNorm (x - t) ≤ ρ}.indicator (fun _ => (1 : ℝ)) t =
      (sphereMeasure (n + 1)).real univ * (ρ ^ (n + 1) / (n + 1)) := by
  rw [show (fun t : EuclideanPoint (n + 1) => {t | euclideanNorm (x - t) ≤ ρ}.indicator (fun _ => (1 : ℝ)) t) =
      fun t => (fun s : EuclideanPoint (n + 1) => {s | euclideanNorm s ≤ ρ}.indicator (fun _ => (1 : ℝ)) s) (x - t)
      from funext fun t => by simp [Set.indicator_apply],
    integral_sub_left_eq_self (fun s : EuclideanPoint (n + 1) => {s | euclideanNorm s ≤ ρ}.indicator
      (fun _ => (1 : ℝ)) s) volume x]
  have h := integral_radial (n := n + 1) (Nat.succ_pos n) (fun r => if r ≤ ρ then (1 : ℝ) else 0)
  have hl : (fun t : EuclideanPoint (n + 1) => {t | euclideanNorm t ≤ ρ}.indicator (fun _ => (1 : ℝ)) t) =
      fun t => if euclideanNorm t ≤ ρ then (1 : ℝ) else 0 := by
    funext t; simp [Set.indicator_apply]
  rw [hl, h, smul_eq_mul]
  congr 1
  have hr : ∀ r ∈ Ioi (0 : ℝ), r ^ (n + 1 - 1) • (if r ≤ ρ then (1 : ℝ) else 0) =
      (Ioc 0 ρ).indicator (fun r => r ^ n) r := by
    intro r hr
    have hr0 : 0 < r := hr
    simp only [Set.indicator_apply, mem_Ioc, hr0, true_and, smul_eq_mul, Nat.add_sub_cancel]
    split_ifs <;> simp
  rw [setIntegral_congr_fun measurableSet_Ioi hr, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    show Ioc (0 : ℝ) ρ ∩ Ioi 0 = Ioc 0 ρ from inter_eq_left.2 Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hρ, integral_pow]
  ring

/-- **The Teodorescu transform of data bounded by `M` and vanishing off `|y| ≤ ρ` is bounded by `K ρ M`**, `n ≥ 1`,
uniformly in the point: `∫_{|x−t| ≤ ρ} |t|^{1−N} dt ≤ σ ρ + ρ^{1−N} σ ρ^N/N`. -/
theorem exists_norm_teodorescu_le (hn : 1 ≤ n) : ∃ K, 0 ≤ K ∧
    ∀ {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {ρ M : ℝ}, 0 < ρ →
      Continuous (cliffordCoordinates G) → (∀ y, ρ < euclideanNorm y → G y = 0) →
      (∀ y, ‖cliffordCoordinates G y‖ ≤ M) → ∀ x,
      ‖∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * G (x - t)) t‖ ≤ K * ρ * M := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le (n + 1)
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hσ : 0 < σ := hσdef ▸ sphereMeasure_real_univ_pos (Nat.succ_pos n)
  refine ⟨‖𝕄‖ * σ⁻¹ * C * (σ + σ / (n + 1)), by positivity, fun {G ρ M} hρ hGc hGs hGb x => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hGb 0)
  -- the kernel bound
  have hE : ∀ t, ‖cliffordCoordinates (fundamentalSolution (n + 1)) t‖ ≤
      σ⁻¹ * C * euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ)) := fun t => by
    have hcoord : cliffordCoordinates (fundamentalSolution (n + 1)) t =
        (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) t := by
      rw [hσdef]; simp [cliffordCoordinates_apply, fundamentalSolution]
    rw [hcoord, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC t) (by positivity)
  -- the bound function
  obtain ⟨b, hbdef⟩ : ∃ b : EuclideanPoint (n + 1) → ℝ, b = fun t =>
      ‖𝕄‖ * (σ⁻¹ * C) * M * ({t | euclideanNorm t ≤ ρ}.indicator
        (fun t => euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ))) t +
        ρ ^ (1 - ((n + 1 : ℕ) : ℝ)) * {t | euclideanNorm (x - t) ≤ ρ}.indicator (fun _ => (1 : ℝ)) t) :=
    ⟨_, rfl⟩
  have hI1 : Integrable fun t : EuclideanPoint (n + 1) => {t | euclideanNorm t ≤ ρ}.indicator
      (fun t => euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ))) t := by
    have h := integrableOn_euclideanNorm_rpow_ball (n := n + 1) (Nat.succ_pos n)
      (s := 1 - ((n + 1 : ℕ) : ℝ)) (by push_cast; linarith) (ρ + 1)
    rw [integrable_indicator_iff (measurableSet_le continuous_euclideanNorm.measurable measurable_const)]
    exact h.mono_set fun t (ht : euclideanNorm t ≤ ρ) => show euclideanNorm t < ρ + 1 by linarith
  have hI2 : Integrable fun t : EuclideanPoint (n + 1) =>
      {t | euclideanNorm (x - t) ≤ ρ}.indicator (fun _ => (1 : ℝ)) t := by
    have hK : IsCompact {t : EuclideanPoint (n + 1) | euclideanNorm (x - t) ≤ ρ} := by
      simpa [euclideanNorm_sub_comm] using isCompact_euclideanNorm_sub_le x ρ
    exact (integrable_indicator_iff hK.isClosed.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne)
  have hbi : Integrable b := by
    rw [hbdef]; exact (hI1.add (hI2.const_mul _)).const_mul _
  have hbint : ∫ t, b t = ‖𝕄‖ * (σ⁻¹ * C) * M * (σ * ρ + ρ ^ (1 - ((n + 1 : ℕ) : ℝ)) *
      (σ * (ρ ^ (n + 1) / (n + 1)))) := by
    rw [hbdef, integral_const_mul, integral_add hI1 (hI2.const_mul _), integral_const_mul,
      integral_indicator_euclideanNorm_rpow ρ hρ.le, integral_indicator_euclideanNorm_sub_le_one x ρ hρ.le, hσdef]
  have hρpow : ρ ^ (1 - ((n + 1 : ℕ) : ℝ)) * ρ ^ (n + 1) = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hρ]; push_cast; simp
  refine (norm_integral_le_of_norm_le hbi (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · rw [hbdef]
    simp only [cliffordCoordinates_apply]
    rw [← cliffordMulCoord_apply]
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    rw [mul_assoc ‖𝕄‖ ‖𝔈 (fundamentalSolution (n + 1) t)‖, mul_assoc (‖𝕄‖ * (σ⁻¹ * C)), mul_assoc ‖𝕄‖ (σ⁻¹ * C)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg 𝕄)
    by_cases hxt : euclideanNorm (x - t) ≤ ρ
    · have h1 : ‖𝔈 (fundamentalSolution (n + 1) t)‖ ≤ σ⁻¹ * C * euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ)) := hE t
      have h2 := hGb (x - t)
      simp only [cliffordCoordinates_apply] at h2
      have hpos : 0 ≤ euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (euclideanNorm_nonneg t) _
      have hkey : euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ)) ≤
          {t | euclideanNorm t ≤ ρ}.indicator (fun t => euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ))) t +
            ρ ^ (1 - ((n + 1 : ℕ) : ℝ)) * {t | euclideanNorm (x - t) ≤ ρ}.indicator (fun _ => (1 : ℝ)) t := by
        rw [Set.indicator_of_mem (show t ∈ {t | euclideanNorm (x - t) ≤ ρ} from hxt), mul_one]
        by_cases htρ : euclideanNorm t ≤ ρ
        · rw [Set.indicator_of_mem (show t ∈ {t | euclideanNorm t ≤ ρ} from htρ)]
          linarith [Real.rpow_nonneg hρ.le (1 - ((n + 1 : ℕ) : ℝ))]
        · rw [Set.indicator_of_notMem (show t ∉ {t | euclideanNorm t ≤ ρ} from htρ), zero_add]
          exact Real.rpow_le_rpow_of_nonpos hρ (not_le.1 htρ).le (by push_cast; linarith)
      calc ‖𝔈 (fundamentalSolution (n + 1) t)‖ * ‖𝔈 (G (x - t))‖
          ≤ (σ⁻¹ * C * euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ))) * M :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = σ⁻¹ * C * M * euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ)) := by ring
        _ ≤ σ⁻¹ * C * M * _ := mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = _ := by ring
    · have hG0 : G (x - t) = 0 := hGs _ (not_le.1 hxt)
      rw [hG0, map_zero, norm_zero, mul_zero]
      have h1 : 0 ≤ {t | euclideanNorm t ≤ ρ}.indicator (fun t => euclideanNorm t ^ (1 - ((n + 1 : ℕ) : ℝ))) t :=
        Set.indicator_nonneg (fun t _ => Real.rpow_nonneg (euclideanNorm_nonneg t) _) _
      have h2 : 0 ≤ {t | euclideanNorm (x - t) ≤ ρ}.indicator (fun _ => (1 : ℝ)) t :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have h3 := Real.rpow_nonneg hρ.le (1 - ((n + 1 : ℕ) : ℝ))
      have h4 : 0 ≤ σ⁻¹ * C := by positivity
      exact mul_nonneg h4 (mul_nonneg hM0 (add_nonneg h1 (mul_nonneg h3 h2)))
  · rw [hbint]
    field_simp
    rw [hρpow]
    ring

/-! ## Taylor polynomials of monogenic functions -/

/-- The Taylor polynomial of degree `L` at `0`, `∑_{m ≤ L} D^m F(0)(x, …, x)/m!`. -/
def cliffordTaylorPoly (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (L : ℕ)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  ∑ m ∈ Finset.range (L + 1), ((m.factorial : ℝ))⁻¹ • cliffordTaylorTerm F 0 m x

/-- The coordinates of the Taylor polynomial. -/
theorem cliffordCoordinates_cliffordTaylorPoly (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (L : ℕ) : cliffordCoordinates (cliffordTaylorPoly F L) =
      fun x => ∑ m ∈ Finset.range (L + 1), ((m.factorial : ℝ))⁻¹ • cliffordCoordinates (cliffordTaylorTerm F 0 m) x := by
  funext x
  simp [cliffordTaylorPoly, cliffordCoordinates_apply, map_sum, map_smul]

/-- The Taylor polynomial is smooth. -/
theorem contDiff_cliffordTaylorPoly (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (L : ℕ) :
    ContDiff ℝ ⊤ (cliffordCoordinates (cliffordTaylorPoly F L)) := by
  rw [cliffordCoordinates_cliffordTaylorPoly]
  exact ContDiff.sum fun m _ => (contDiff_cliffordTaylorTerm F 0 m).const_smul _

/-- **The Taylor polynomial of a monogenic function is monogenic**, `n + 1 ≥ 2`. -/
theorem smoothDirac_cliffordTaylorPoly (hn : 2 ≤ n + 1) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hF : CliffordContDiffOn 2 F Ω) (hD : EqOn (smoothDirac F) 0 Ω)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ Ω) (L : ℕ) (x : EuclideanPoint (n + 1)) :
    smoothDirac (cliffordTaylorPoly F L) x = 0 := by
  have h0' : 𝔢 0 ∈ Ω := by rw [map_zero]; exact h0
  have hc : ∀ m, CliffordContDiffOn 1 (fun y => ((m.factorial : ℝ))⁻¹ • cliffordTaylorTerm F 0 m y) univ := fun m => by
    unfold CliffordContDiffOn
    have : cliffordCoordinates (fun y => ((m.factorial : ℝ))⁻¹ • cliffordTaylorTerm F 0 m y) =
        fun y => ((m.factorial : ℝ))⁻¹ • cliffordCoordinates (cliffordTaylorTerm F 0 m) y := by
      funext y; simp [cliffordCoordinates_apply]
    rw [this]
    exact (((contDiff_cliffordTaylorTerm F 0 m).const_smul _).of_le (by simp)).contDiffOn
  rw [show cliffordTaylorPoly F L = fun y => ∑ m ∈ Finset.range (L + 1),
      (fun y => ((m.factorial : ℝ))⁻¹ • cliffordTaylorTerm F 0 m y) y from rfl,
    smoothDirac_finset_sum_apply _ isOpen_univ (fun m _ => hc m) (mem_univ x)]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [smoothDirac_const_smul_apply (((contDiff_cliffordTaylorTerm F 0 m).differentiable (by simp)) x),
    smoothDirac_cliffordTaylorTerm hn hΩ hF hD h0' m, Pi.zero_apply, smul_zero]

/-- **The Cauchy estimate for the Taylor terms**, `n + 1 ≥ 2`: for `F` monogenic on a neighbourhood of `|y| ≤ R` with
coordinates bounded by `M` there, `‖D^m F(0)(x, …, x)/m!‖ ≤ M ((n + 1) e |x|/R)^m`, through the interior estimates for
the harmonic coordinates. -/
theorem norm_cliffordTaylorTerm_le (hn : 2 ≤ n + 1) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hF : CliffordContDiffOn 2 F Ω) (hD : EqOn (smoothDirac F) 0 Ω)
    {R M : ℝ} (hR : 0 < R) (hB : closedBall (0 : 𝔼) R ⊆ 𝔢 ⁻¹' Ω)
    (hM : ∀ y ∈ closedBall (0 : 𝔼) R, ‖cliffordCoordinatesL2 F y‖ ≤ M) (m : ℕ) (x : EuclideanPoint (n + 1)) :
    ‖((m.factorial : ℝ))⁻¹ • 𝔈 (cliffordTaylorTerm F 0 m x)‖ ≤
      M * (((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x / R) ^ m := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hR.le))
  have hΩ' : IsOpen (𝔢 ⁻¹' Ω) := hΩ.preimage (𝔢).continuous
  have hharm := hF.harmonicOnNhd hΩ hD
  have hA := analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn hΩ hF hD
  have h0 : (0 : 𝔼) ∈ 𝔢 ⁻¹' Ω := hB (mem_closedBall_self hR.le)
  have hfac : (m : ℝ) ^ m / m.factorial ≤ Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]; exact Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
  have hjf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hx0 := euclideanNorm_nonneg x
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
  have hus : InnerProductSpace.HarmonicOnNhd (fun y => cliffordCoordinatesL2 F y s) (𝔢 ⁻¹' Ω) :=
    hharm.comp_CLM (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ)
  have hbd := norm_iteratedFDeriv_le_of_harmonicOnNhd hn hΩ' hus hR hB
    (fun y hy => (norm_le_pi_norm (cliffordCoordinatesL2 F y) s).trans (hM y hy)) m
  have hcomp := (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ).iteratedFDeriv_comp_left
    ((hA 0 h0).contDiffAt (n := ⊤)) (i := m) le_top
  have hval : 𝔈 (cliffordTaylorTerm F 0 m x) s =
      iteratedFDeriv ℝ m (fun y => cliffordCoordinatesL2 F y s) 0 (fun _ => (𝔢).symm x) := by
    rw [show (fun y => cliffordCoordinatesL2 F y s) =
      (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ) ∘ cliffordCoordinatesL2 F from rfl,
      hcomp]
    simp [cliffordTaylorTerm]
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, hval, abs_inv, Nat.abs_cast]
  have hle : |iteratedFDeriv ℝ m (fun y => cliffordCoordinatesL2 F y s) 0 (fun _ => (𝔢).symm x)| ≤
      ((((n + 1 : ℕ) : ℝ) * m / R) ^ m * M) * euclideanNorm x ^ m := by
    rw [← Real.norm_eq_abs]
    refine ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_euclideanSpaceEquiv_symm]
    exact mul_le_mul_of_nonneg_right hbd (by positivity)
  calc (m.factorial : ℝ)⁻¹ * |iteratedFDeriv ℝ m (fun y => cliffordCoordinatesL2 F y s) 0 (fun _ => (𝔢).symm x)|
      ≤ (m.factorial : ℝ)⁻¹ * (((((n + 1 : ℕ) : ℝ) * m / R) ^ m * M) * euclideanNorm x ^ m) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = M * ((m : ℝ) ^ m / m.factorial) * ((((n + 1 : ℕ) : ℝ) * euclideanNorm x / R) ^ m) := by
        rw [div_pow, div_pow, mul_pow, mul_pow]; field_simp
    _ ≤ M * Real.exp 1 ^ m * ((((n + 1 : ℕ) : ℝ) * euclideanNorm x / R) ^ m) := by gcongr
    _ = M * (((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x / R) ^ m := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring

/-- **The Taylor polynomial is bounded polynomially**: `‖∑_{m ≤ L} D^m F(0)(x, …, x)/m!‖ ≤ (L + 1) M (1 + q)^L`,
`q = (n + 1) e |x|/R`. -/
theorem norm_cliffordTaylorPoly_le (hn : 2 ≤ n + 1) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hF : CliffordContDiffOn 2 F Ω) (hD : EqOn (smoothDirac F) 0 Ω)
    {R M : ℝ} (hR : 0 < R) (hB : closedBall (0 : 𝔼) R ⊆ 𝔢 ⁻¹' Ω)
    (hM : ∀ y ∈ closedBall (0 : 𝔼) R, ‖cliffordCoordinatesL2 F y‖ ≤ M) (L : ℕ) (x : EuclideanPoint (n + 1)) :
    ‖𝔈 (cliffordTaylorPoly F L x)‖ ≤
      (L + 1) * M * (1 + ((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x / R) ^ L := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hR.le))
  have hq0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x / R := by
    have := euclideanNorm_nonneg x; positivity
  have h := congrFun (cliffordCoordinates_cliffordTaylorPoly F L) x
  rw [cliffordCoordinates_apply] at h
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Finset.range (L + 1), ‖((m.factorial : ℝ))⁻¹ • cliffordCoordinates (cliffordTaylorTerm F 0 m) x‖
      ≤ ∑ m ∈ Finset.range (L + 1), M * (1 + ((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x / R) ^ L := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [cliffordCoordinates_apply]
        refine (norm_cliffordTaylorTerm_le hn hΩ hF hD hR hB hM m x).trans
          (mul_le_mul_of_nonneg_left ?_ hM0)
        calc _ ≤ (1 + ((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x / R) ^ m :=
              pow_le_pow_left₀ hq0 (by linarith) m
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **The Taylor remainder**: for `q = (n + 1) e |x|/R ≤ 1/2`, `‖F(x) − ∑_{m ≤ L} D^m F(0)(x, …, x)/m!‖ ≤ 2 M q^{L+1}`,
`n + 1 ≥ 2`. -/
theorem norm_sub_cliffordTaylorPoly_le (hn : 2 ≤ n + 1) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hF : CliffordContDiffOn 2 F Ω) (hD : EqOn (smoothDirac F) 0 Ω)
    {R M : ℝ} (hR : 0 < R) (hB : closedBall (0 : 𝔼) R ⊆ 𝔢 ⁻¹' Ω)
    (hM : ∀ y ∈ closedBall (0 : 𝔼) R, ‖cliffordCoordinatesL2 F y‖ ≤ M) (L : ℕ) {x : EuclideanPoint (n + 1)}
    (hq : 2 * (((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x / R) ≤ 1) :
    ‖𝔈 (F x) - 𝔈 (cliffordTaylorPoly F L x)‖ ≤
      2 * M * (((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x / R) ^ (L + 1) := by
  set q := ((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x / R with hqdef
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hR.le))
  have hx0 := euclideanNorm_nonneg x
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by linarith
  have he : 1 < Real.exp 1 := by have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero; linarith
  have hN : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hxR : euclideanNorm x < R := by
    have h1 : 2 * (((n + 1 : ℕ) : ℝ) * Real.exp 1 * euclideanNorm x) ≤ R := by
      have := hq; rw [hqdef, mul_div_assoc', div_le_one hR] at this; exact this
    have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.exp 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hx0]
  have hball : ball (0 : 𝔼) R ⊆ 𝔢 ⁻¹' Ω := ball_subset_closedBall.trans hB
  have hT := hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ hF hD hball (x := (𝔢).symm x)
    (by rw [mem_ball, dist_zero_right, norm_euclideanSpaceEquiv_symm]; exact hxR)
  simp only [sub_zero, cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.apply_symm_apply]
    at hT
  have hTP : 𝔈 (cliffordTaylorPoly F L x) =
      ∑ m ∈ Finset.range (L + 1), ((m.factorial : ℝ))⁻¹ • 𝔈 (cliffordTaylorTerm F 0 m x) := by
    have h := congrFun (cliffordCoordinates_cliffordTaylorPoly F L) x
    simpa [cliffordCoordinates_apply] using h
  rw [← hT.tsum_eq, hTP, ← hT.summable.sum_add_tsum_nat_add (L + 1), add_sub_cancel_left]
  have hg : HasSum (fun m => M * q ^ (L + 1) * q ^ m) (M * q ^ (L + 1) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  refine (tsum_of_norm_bounded hg fun m => ?_).trans ?_
  · refine (norm_cliffordTaylorTerm_le hn hΩ hF hD hR hB hM (m + (L + 1)) x).trans (le_of_eq ?_)
    rw [← hqdef, pow_add]; ring
  · have : (1 - q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc M * q ^ (L + 1) * (1 - q)⁻¹ ≤ M * q ^ (L + 1) * 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * M * q ^ (L + 1) := by ring

/-! ## `D f = g` with slow growth -/

/-- The arithmetic of the growth estimate in `exists_smoothDirac_eq_of_norm_le`. -/
theorem growth_bound_aux {A K₀ c S₂ r : ℝ} {l L Kp p : ℕ} (hL : L = l + 2) (hA : 0 < A) (hK₀ : 0 ≤ K₀)
    (hc : 0 ≤ c) (hS₂ : 0 ≤ S₂) (hr : 0 ≤ r) (hpΛ : (p : ℝ) ≤ 2 * (1 + r)) (hKp : (Kp : ℝ) ≤ 2 * A * p + 4) :
    ∑ k ∈ Finset.range Kp, ((L : ℝ) + 2) * (K₀ * c * ((k : ℝ) + 3) ^ (l + 1)) * (1 + A * r) ^ L +
        8 * K₀ * c * 3 ^ (l + 1) * (A * p) ^ (L + 1) * S₂ ≤
      ((4 * A + 4) * ((L : ℝ) + 2) * (K₀ * c * (4 * A + 7) ^ (l + 1)) * (1 + A) ^ L +
        8 * K₀ * c * 3 ^ (l + 1) * (2 * A) ^ (L + 1) * S₂) * (1 + r) ^ (2 * l + 4) := by
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = 1 + r := ⟨_, rfl⟩
  rw [← hΛdef] at hpΛ ⊢
  have hΛ : 1 ≤ Λ := by rw [hΛdef]; linarith
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hKpΛ : (Kp : ℝ) ≤ (4 * A + 4) * Λ := by nlinarith
  have h1 : ∑ k ∈ Finset.range Kp, ((L : ℝ) + 2) * (K₀ * c * ((k : ℝ) + 3) ^ (l + 1)) * (1 + A * r) ^ L ≤
      (4 * A + 4) * ((L : ℝ) + 2) * (K₀ * c * (4 * A + 7) ^ (l + 1)) * (1 + A) ^ L * Λ ^ (2 * l + 4) := by
    have hMK : ∀ k ∈ Finset.range Kp, K₀ * c * ((k : ℝ) + 3) ^ (l + 1) ≤
        K₀ * c * (4 * A + 7) ^ (l + 1) * Λ ^ (l + 1) := fun k hk => by
      rw [Finset.mem_range] at hk
      have hk' : (k : ℝ) ≤ Kp := by exact_mod_cast hk.le
      rw [mul_assoc (K₀ * c), ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) _) (by positivity)
    have hA' : (1 + A * r) ^ L ≤ (1 + A) ^ L * Λ ^ L := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [hΛdef]; nlinarith) L
    calc ∑ k ∈ Finset.range Kp, ((L : ℝ) + 2) * (K₀ * c * ((k : ℝ) + 3) ^ (l + 1)) * (1 + A * r) ^ L
        ≤ ∑ _k ∈ Finset.range Kp,
            ((L : ℝ) + 2) * (K₀ * c * (4 * A + 7) ^ (l + 1) * Λ ^ (l + 1)) * ((1 + A) ^ L * Λ ^ L) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul (mul_le_mul_of_nonneg_left (hMK k hk) (by positivity)) hA' (by positivity) (by positivity)
      _ = (Kp : ℝ) * (((L : ℝ) + 2) * (K₀ * c * (4 * A + 7) ^ (l + 1) * Λ ^ (l + 1)) * ((1 + A) ^ L * Λ ^ L)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((4 * A + 4) * Λ) * (((L : ℝ) + 2) * (K₀ * c * (4 * A + 7) ^ (l + 1) * Λ ^ (l + 1)) *
            ((1 + A) ^ L * Λ ^ L)) := by gcongr
      _ = (4 * A + 4) * ((L : ℝ) + 2) * (K₀ * c * (4 * A + 7) ^ (l + 1)) * (1 + A) ^ L * Λ ^ (2 * l + 4) := by
          rw [hL]; ring
  have h2 : 8 * K₀ * c * 3 ^ (l + 1) * (A * p) ^ (L + 1) * S₂ ≤
      8 * K₀ * c * 3 ^ (l + 1) * (2 * A) ^ (L + 1) * S₂ * Λ ^ (2 * l + 4) := by
    have hpow : (A * p) ^ (L + 1) ≤ (2 * A) ^ (L + 1) * Λ ^ (2 * l + 4) := by
      calc (A * p) ^ (L + 1) ≤ (A * (2 * Λ)) ^ (L + 1) := by gcongr
        _ = (2 * A) ^ (L + 1) * Λ ^ (L + 1) := by ring
        _ ≤ (2 * A) ^ (L + 1) * Λ ^ (2 * l + 4) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ (by rw [hL]; omega)) (by positivity)
    calc 8 * K₀ * c * 3 ^ (l + 1) * (A * p) ^ (L + 1) * S₂
        ≤ 8 * K₀ * c * 3 ^ (l + 1) * ((2 * A) ^ (L + 1) * Λ ^ (2 * l + 4)) * S₂ := by gcongr
      _ = _ := by ring
  linarith

/-- **`D f = g` with slow growth** [BDS82, 19.4, p. 162], `n + 1 ≥ 2`: for `g` of class `C¹` on `ℝ^{n+1}` with
`|g(x)| ≤ c (1 + |x|)^l` there is `f` with `D f = g`, of class `C^m` whenever `g` is, and
`|f(x)| ≤ C (1 + |x|)^{2l + 4}`, the source's growth factor. As `exists_smoothDirac_eq_regular`, with the Teodorescu
transforms `Tₖ` of the pieces of `g` corrected by their Taylor polynomials of degree `l + 2` at `0` instead of Runge
approximations. -/
theorem exists_smoothDirac_eq_of_norm_le (hn : 2 ≤ n + 1)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordContDiffOn 1 g univ)
    {c : ℝ} {l : ℕ} (hgb : ∀ x, ‖cliffordCoordinates g x‖ ≤ c * (1 + euclideanNorm x) ^ l) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ m : ℕ, CliffordContDiffOn m g univ → CliffordContDiffOn m f univ) ∧ (∀ x, smoothDirac f x = g x) ∧
      ∃ C, ∀ x, ‖cliffordCoordinates f x‖ ≤ C * (1 + euclideanNorm x) ^ (2 * l + 4) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hc0 : 0 ≤ c := by
    have := (norm_nonneg _).trans (hgb 0)
    simpa [show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by simp [euclideanNorm, euclideanNormSq]] using this
  obtain ⟨K₀, hK₀, hTeo⟩ := exists_norm_teodorescu_le (n := n) hn1
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ((n + 1 : ℕ) : ℝ) * Real.exp 1 := ⟨_, rfl⟩
  have hA : 0 < A := hAdef ▸ by positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = l + 2 := ⟨_, rfl⟩
  -- the cutoffs
  have hcut : ∀ k : ℕ, ∃ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, euclideanNorm x ≤ k + 1 → φ x = 1) ∧
      ∀ x, k + 2 ≤ euclideanNorm x → φ x = 0 := by
    intro k
    have hK : IsCompact {x : EuclideanPoint (n + 1) | euclideanNorm x ≤ k + 1} := by
      simpa using isCompact_euclideanNorm_sub_le (0 : EuclideanPoint (n + 1)) (k + 1)
    obtain ⟨δ, hδ, -, φ, hφc, hφs, hφU, hφr, hφ1⟩ := exists_contDiff_cutoff hK
      (isOpen_lt continuous_euclideanNorm continuous_const) (fun x (hx : euclideanNorm x ≤ k + 1) =>
        show euclideanNorm x < k + 2 by linarith)
    refine ⟨φ, hφc, hφs, hφr, fun x hx => hφ1 x (self_subset_thickening hδ _ hx), fun x hx => ?_⟩
    by_contra h
    have := hφU (subset_tsupport φ h)
    exact absurd hx (not_le.2 this)
  choose φ hφc hφs hφr hφ1 hφ0 using hcut
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℕ → EuclideanPoint (n + 1) → ℝ, χ = fun k => if k = 0 then 0 else φ (k - 1) :=
    ⟨_, rfl⟩
  have hχ0 : χ 0 = 0 := by rw [hχdef]; simp
  have hχs : ∀ k, χ (k + 1) = φ k := fun k => by rw [hχdef]; simp
  have hχc : ∀ k, ContDiff ℝ ∞ (χ k) := fun k => by
    cases k with
    | zero => rw [hχ0]; exact contDiff_const
    | succ k => rw [hχs]; exact hφc k
  have hχcs : ∀ k, HasCompactSupport (χ k) := fun k => by
    cases k with
    | zero => rw [hχ0]; exact HasCompactSupport.zero
    | succ k => rw [hχs]; exact hφs k
  have hχr : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1 := fun k x => by
    cases k with
    | zero => rw [hχ0]; simp
    | succ k => rw [hχs]; exact hφr k x
  have hχ1 : ∀ (k : ℕ) x, 1 ≤ k → euclideanNorm x ≤ k → χ k x = 1 := fun k x hk hx => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hχs]; exact hφ1 j x (by push_cast at hx; linarith)
  have hχz : ∀ (k : ℕ) x, (k : ℝ) + 1 ≤ euclideanNorm x → χ k x = 0 := fun k x hx => by
    cases k with
    | zero => rw [hχ0]; rfl
    | succ k => rw [hχs]; exact hφ0 k x (by push_cast at hx; linarith)
  -- the pieces
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      G = fun k x => (χ (k + 1) x - χ k x) • g x := ⟨_, rfl⟩
  have hGcoord : ∀ k, cliffordCoordinates (G k) = fun x => (χ (k + 1) x - χ k x) • cliffordCoordinates g x :=
    fun k => by funext x; rw [hGdef, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  have hGc : ∀ m : ℕ, CliffordContDiffOn m g univ → ∀ k, CliffordContDiffOn m (G k) univ := fun m hgm k => by
    unfold CliffordContDiffOn; rw [hGcoord]
    exact ((((hχc (k + 1)).sub (hχc k)).of_le (by exact_mod_cast le_top)).smul
      (contDiffOn_univ.1 (show ContDiffOn ℝ m _ univ from hgm))).contDiffOn
  have hGc1 : ∀ k, CliffordContDiffOn 1 (G k) univ := hGc 1 hg
  have hGs : ∀ k, HasCompactSupport (G k) := fun k => by
    refine ((hχcs (k + 1)).sub (hχcs k)).mono fun x hx => ?_
    simp only [Function.mem_support, hGdef, Pi.sub_apply] at hx ⊢
    exact fun h => hx (by rw [h, zero_smul])
  have hGD0 : ∀ (k : ℕ) x, 1 ≤ k → euclideanNorm x ≤ k → G k x = 0 := fun k x hk hx => by
    rw [hGdef]
    simp only
    rw [hχ1 (k + 1) x (by omega) (by push_cast; linarith), hχ1 k x hk hx, sub_self, zero_smul]
  have hGz : ∀ (k : ℕ) y, (k : ℝ) + 2 < euclideanNorm y → G k y = 0 := fun k y hy => by
    rw [hGdef]
    simp only
    rw [hχz (k + 1) y (by push_cast; linarith), hχz k y (by linarith), sub_self, zero_smul]
  have hGb : ∀ k y, ‖cliffordCoordinates (G k) y‖ ≤ c * ((k : ℝ) + 3) ^ l := fun k y => by
    by_cases hy : (k : ℝ) + 2 < euclideanNorm y
    · rw [cliffordCoordinates_apply, hGz k y hy, map_zero, norm_zero]; positivity
    · rw [hGcoord, norm_smul, Real.norm_eq_abs]
      have h1 : |χ (k + 1) y - χ k y| ≤ 1 := by
        have := hχr (k + 1) y; have := hχr k y
        rw [abs_le]; constructor <;> linarith [(hχr (k + 1) y).1, (hχr (k + 1) y).2, (hχr k y).1, (hχr k y).2]
      calc |χ (k + 1) y - χ k y| * ‖cliffordCoordinates g y‖ ≤ 1 * (c * (1 + euclideanNorm y) ^ l) :=
            mul_le_mul h1 (hgb y) (norm_nonneg _) zero_le_one
        _ ≤ c * ((k : ℝ) + 3) ^ l := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [euclideanNorm_nonneg y])
              (by linarith [not_lt.1 hy]) l) hc0
  have hGsum : ∀ N x, ∑ k ∈ Finset.range N, G k x = χ N x • g x := fun N x => by
    rw [hGdef]
    simp only
    rw [← Finset.sum_smul, Finset.sum_range_sub (fun k => χ k x), hχ0, Pi.zero_apply, sub_zero]
  -- their Teodorescu transforms
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      T = fun k x => (𝔈).symm (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * G k (x - t)) t) :=
    ⟨_, rfl⟩
  have hTc : ∀ m : ℕ, CliffordContDiffOn m g univ → ∀ k, CliffordContDiffOn m (T k) univ := fun m hgm k => by
    rw [hTdef]; exact cliffordContDiffOn_teodorescu (hGc m hgm k) (hGs k)
  have hTc1 : ∀ k, CliffordContDiffOn 1 (T k) univ := fun k => by
    rw [hTdef]; exact (smoothDirac_teodorescu (hGc1 k) (hGs k)).1
  have hTD : ∀ k x, smoothDirac (T k) x = G k x := fun k => by
    rw [hTdef]; exact (smoothDirac_teodorescu (hGc1 k) (hGs k)).2
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℝ, M = fun k : ℕ => K₀ * c * ((k : ℝ) + 3) ^ (l + 1) := ⟨_, rfl⟩
  have hM0 : ∀ k, 0 ≤ M k := fun k => by rw [hMdef]; positivity
  have hMmono : ∀ {j k : ℕ}, j ≤ k → M j ≤ M k := fun {j k} hjk => by
    rw [hMdef]
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have hTb : ∀ k x, ‖cliffordCoordinates (T k) x‖ ≤ M k := fun k x => by
    have h := hTeo (G := G k) (ρ := (k : ℝ) + 2) (M := c * ((k : ℝ) + 3) ^ l) (by positivity)
      (continuousOn_univ.1 (show ContDiffOn ℝ 1 _ univ from hGc1 k).continuousOn) (fun y hy => hGz k y hy)
      (hGb k) x
    rw [hTdef]
    simp only [cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
    refine h.trans ?_
    rw [hMdef]
    have h1 : (k : ℝ) + 2 ≤ (k : ℝ) + 3 := by linarith
    calc K₀ * ((k : ℝ) + 2) * (c * ((k : ℝ) + 3) ^ l) ≤ K₀ * ((k : ℝ) + 3) * (c * ((k : ℝ) + 3) ^ l) := by
          gcongr
      _ = K₀ * c * ((k : ℝ) + 3) ^ (l + 1) := by ring
  have hopen : ∀ r : ℝ, IsOpen {x : EuclideanPoint (n + 1) | euclideanNorm x < r} := fun r =>
    isOpen_lt continuous_euclideanNorm continuous_const
  have hdiff : ∀ {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)},
      CliffordContDiffOn 1 u univ → ∀ y, DifferentiableAt ℝ (cliffordCoordinates u) y :=
    fun hu y => CliffordContDiffOn.differentiableAt hu isOpen_univ (mem_univ y)
  have hTm : ∀ k : ℕ, 1 ≤ k → CliffordContDiffOn 2 (T k) {x | euclideanNorm x < k} ∧
      EqOn (smoothDirac (T k)) 0 {x | euclideanNorm x < k} := by
    intro k hk
    have hD0 : EqOn (smoothDirac (T k)) 0 {x | euclideanNorm x < k} := fun x hx => by
      rw [hTD, hGD0 k x hk (le_of_lt hx)]; rfl
    have hsm := smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn (hopen k) ((hTc1 k).mono (subset_univ _)) hD0
    exact ⟨((smoothMonogenicOnNhd_iff_of_isOpen (hopen k)).1 hsm).1.cliffordContDiffOn 2, hD0⟩
  -- the Taylor data
  have hBk : ∀ k : ℕ, 2 ≤ k → closedBall (0 : 𝔼) ((k : ℝ) - 1) ⊆ 𝔢 ⁻¹' {x | euclideanNorm x < k} :=
    fun k _ y hy => by
      rw [mem_closedBall_zero_iff] at hy
      show euclideanNorm (𝔢 y) < k
      rw [euclideanNorm_euclideanSpaceEquiv]; linarith
  have hMk : ∀ k : ℕ, ∀ y ∈ closedBall (0 : 𝔼) ((k : ℝ) - 1), ‖cliffordCoordinatesL2 (T k) y‖ ≤ M k :=
    fun k y _ => hTb k (𝔢 y)
  -- the corrected transforms
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → ℝ, ε = fun k => if 2 ≤ k then -1 else 0 := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      H = fun k x => T k x + ε k • cliffordTaylorPoly (T k) L x := ⟨_, rfl⟩
  have hHcoord : ∀ k, cliffordCoordinates (H k) =
      cliffordCoordinates (T k) + ε k • cliffordCoordinates (cliffordTaylorPoly (T k) L) := fun k => by
    funext x; simp [hHdef, cliffordCoordinates_apply]
  have hHc : ∀ m : ℕ, CliffordContDiffOn m g univ → ∀ k, CliffordContDiffOn m (H k) univ := fun m hgm k => by
    unfold CliffordContDiffOn
    rw [hHcoord]
    exact (show ContDiffOn ℝ m _ univ from hTc m hgm k).add
      ((((contDiff_cliffordTaylorPoly (T k) L).const_smul (ε k)).of_le (by exact_mod_cast le_top)).contDiffOn)
  have hHc1 : ∀ k, CliffordContDiffOn 1 (H k) univ := hHc 1 hg
  have hTPD : ∀ k x, ε k • smoothDirac (cliffordTaylorPoly (T k) L) x = 0 := fun k x => by
    by_cases hk : 2 ≤ k
    · rw [smoothDirac_cliffordTaylorPoly hn (hopen k) (hTm k (by omega)).1 (hTm k (by omega)).2
        (by show euclideanNorm (0 : EuclideanPoint (n + 1)) < k
            rw [show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by simp [euclideanNorm, euclideanNormSq]]
            positivity) L x, smul_zero]
    · rw [hεdef]; simp [hk]
  have hTPdiff : ∀ k x, DifferentiableAt ℝ (cliffordCoordinates (cliffordTaylorPoly (T k) L)) x := fun k x =>
    ((contDiff_cliffordTaylorPoly (T k) L).differentiable (by simp)) x
  have hHD : ∀ k x, smoothDirac (H k) x = G k x := fun k x => by
    have hd2 : DifferentiableAt ℝ (cliffordCoordinates fun y => ε k • cliffordTaylorPoly (T k) L y) x := by
      have : cliffordCoordinates (fun y => ε k • cliffordTaylorPoly (T k) L y) =
          ε k • cliffordCoordinates (cliffordTaylorPoly (T k) L) := by
        funext y; simp [cliffordCoordinates_apply]
      rw [this]; exact (hTPdiff k x).const_smul _
    rw [show H k = fun y => T k y + ε k • cliffordTaylorPoly (T k) L y by rw [hHdef],
      smoothDirac_add_apply (hdiff (hTc1 k) x) hd2, hTD, smoothDirac_const_smul_apply (hTPdiff k x), hTPD, add_zero]
  have hHm : ∀ k : ℕ, 1 ≤ k → CliffordContDiffOn 2 (H k) {x | euclideanNorm x < k} ∧
      EqOn (smoothDirac (H k)) 0 {x | euclideanNorm x < k} := fun k hk => by
    refine ⟨?_, fun x hx => ?_⟩
    · unfold CliffordContDiffOn
      rw [hHcoord]
      exact (show ContDiffOn ℝ 2 _ _ from (hTm k hk).1).add
        ((((contDiff_cliffordTaylorPoly (T k) L).const_smul (ε k)).of_le (by exact_mod_cast le_top)).contDiffOn)
    · rw [hHD, hGD0 k x hk (le_of_lt hx)]; rfl
  -- the bounds
  have hHb1 : ∀ k x, ‖cliffordCoordinates (H k) x‖ ≤ ((L : ℝ) + 2) * M k * (1 + A * euclideanNorm x) ^ L :=
    fun k x => by
      have hx0 := euclideanNorm_nonneg x
      have hpow : 1 ≤ (1 + A * euclideanNorm x) ^ L := one_le_pow₀ (by nlinarith)
      rw [hHcoord, Pi.add_apply, Pi.smul_apply]
      by_cases hk : 2 ≤ k
      · have hε : ε k = -1 := by rw [hεdef]; simp [hk]
        have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have h1 := hTb k x
        have h2 := norm_cliffordTaylorPoly_le hn (hopen k) (hTm k (by omega)).1 (hTm k (by omega)).2
          (by linarith : (0 : ℝ) < (k : ℝ) - 1) (hBk k hk) (hMk k) L x
        rw [← hAdef] at h2
        have hk1 : 0 < (k : ℝ) - 1 := by linarith
        have h3 : (1 + A * euclideanNorm x / ((k : ℝ) - 1)) ^ L ≤ (1 + A * euclideanNorm x) ^ L := by
          refine pow_le_pow_left₀ (by have := div_nonneg (mul_nonneg hA.le hx0) hk1.le; linarith) ?_ L
          have : A * euclideanNorm x / ((k : ℝ) - 1) ≤ A * euclideanNorm x :=
            div_le_self (by positivity) (by linarith)
          linarith
        rw [hε, cliffordCoordinates_apply (cliffordTaylorPoly (T k) L)]
        calc ‖cliffordCoordinates (T k) x + (-1 : ℝ) • 𝔈 (cliffordTaylorPoly (T k) L x)‖
            ≤ ‖cliffordCoordinates (T k) x‖ + ‖𝔈 (cliffordTaylorPoly (T k) L x)‖ := by
              rw [neg_one_smul, ← sub_eq_add_neg]; exact norm_sub_le _ _
          _ ≤ M k * (1 + A * euclideanNorm x) ^ L + ((L : ℝ) + 1) * M k * (1 + A * euclideanNorm x) ^ L := by
              gcongr
              · exact h1.trans (le_mul_of_one_le_right (hM0 k) hpow)
              · exact h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) (hM0 k)))
          _ = _ := by ring
      · have hε : ε k = 0 := by rw [hεdef]; simp [hk]
        rw [hε, zero_smul, add_zero]
        refine (hTb k x).trans ?_
        calc M k = 1 * M k * 1 := by ring
          _ ≤ ((L : ℝ) + 2) * M k * (1 + A * euclideanNorm x) ^ L := by
              gcongr
              all_goals first | linarith | exact hpow | exact hM0 k |
                exact mul_nonneg (by positivity) (hM0 k)
  have hHb2 : ∀ k : ℕ, 2 ≤ k → ∀ x, 2 * (A * euclideanNorm x / ((k : ℝ) - 1)) ≤ 1 →
      ‖cliffordCoordinates (H k) x‖ ≤ 2 * M k * (A * euclideanNorm x / ((k : ℝ) - 1)) ^ (L + 1) := by
    intro k hk x hx
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hε : ε k = -1 := by rw [hεdef]; simp [hk]
    have h := norm_sub_cliffordTaylorPoly_le hn (hopen k) (hTm k (by omega)).1 (hTm k (by omega)).2
      (by linarith : (0 : ℝ) < (k : ℝ) - 1) (hBk k hk) (hMk k) L (x := x) (by rw [← hAdef]; exact hx)
    rw [← hAdef] at h
    rw [hHcoord, Pi.add_apply, Pi.smul_apply, hε, neg_one_smul, ← sub_eq_add_neg]
    simpa [cliffordCoordinates_apply] using h
  -- the thresholds and the tail bounds
  have hA1 : 1 ≤ A := by
    rw [hAdef]
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  obtain ⟨Kp, hKpdef⟩ : ∃ Kp : ℕ → ℕ, Kp = fun p : ℕ => ⌈2 * A * p⌉₊ + 3 := ⟨_, rfl⟩
  have hKp : ∀ p : ℕ, 2 * A * p + 3 ≤ (Kp p : ℝ) ∧ (Kp p : ℝ) ≤ 2 * A * p + 4 := fun p => by
    rw [hKpdef]; push_cast
    constructor
    · linarith [Nat.le_ceil (2 * A * p)]
    · linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * A * (p : ℝ) by positivity)]
  obtain ⟨S₂, hS₂def⟩ : ∃ S₂ : ℝ, S₂ = ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hS₂s : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → ℕ → ℝ, v = fun (p k : ℕ) =>
      8 * K₀ * c * 3 ^ (l + 1) * (A * p) ^ (L + 1) * (1 / ((k : ℝ) + 1) ^ 2) := ⟨_, rfl⟩
  have hv0 : ∀ p k, 0 ≤ v p k := fun p k => by rw [hvdef]; positivity
  have hvs : ∀ p, Summable (v p) := fun p => by rw [hvdef]; exact hS₂s.mul_left _
  have hvt : ∀ p, ∑' k, v p k = 8 * K₀ * c * 3 ^ (l + 1) * (A * p) ^ (L + 1) * S₂ := fun p => by
    rw [hvdef, tsum_mul_left, hS₂def]
  have hHt : ∀ (p k : ℕ), Kp p ≤ k → ∀ x, euclideanNorm x < p → ‖cliffordCoordinates (H k) x‖ ≤ v p k := by
    intro p k hk x hx
    have hk' : (Kp p : ℝ) ≤ k := by exact_mod_cast hk
    have hx0 := euclideanNorm_nonneg x
    have hk3 : (3 : ℝ) ≤ k := by linarith [(hKp p).1, show (0 : ℝ) ≤ 2 * A * p by positivity]
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (k : ℝ) - 1 := ⟨_, rfl⟩
    have hD : 2 ≤ D := by rw [hDdef]; linarith
    have hDp : 2 * A * p + 2 ≤ D := by rw [hDdef]; linarith [(hKp p).1]
    have hcond : 2 * (A * euclideanNorm x / ((k : ℝ) - 1)) ≤ 1 := by
      rw [← hDdef, mul_div_assoc', div_le_one (by linarith)]
      nlinarith
    refine (hHb2 k (by have : (2 : ℝ) ≤ k := by linarith
                       exact_mod_cast this) x hcond).trans ?_
    rw [← hDdef]
    have hq : A * euclideanNorm x / D ≤ A * p / D :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le hA.le) (by linarith)
    have hDpos : 0 < D := by linarith
    have hpow : (A * euclideanNorm x / D) ^ (L + 1) ≤ (A * p / D) ^ (L + 1) :=
      pow_le_pow_left₀ (by positivity) hq _
    have hM : M k ≤ K₀ * c * 3 ^ (l + 1) * D ^ (l + 1) := by
      rw [hMdef, mul_assoc (K₀ * c), ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by rw [hDdef]; linarith) _)
        (by positivity)
    have hk1 : ((k : ℝ) + 1) ^ 2 ≤ 4 * D ^ 2 := by
      rw [hDdef]; nlinarith
    rw [hvdef]
    calc 2 * M k * (A * euclideanNorm x / D) ^ (L + 1)
        ≤ 2 * (K₀ * c * 3 ^ (l + 1) * D ^ (l + 1)) * (A * p / D) ^ (L + 1) := by gcongr
      _ = 2 * K₀ * c * 3 ^ (l + 1) * (A * p) ^ (L + 1) * (1 / D ^ 2) := by
          rw [div_pow, hLdef]; field_simp; ring
      _ ≤ 8 * K₀ * c * 3 ^ (l + 1) * (A * p) ^ (L + 1) * (1 / ((k : ℝ) + 1) ^ 2) := by
          have h1 : 1 / D ^ 2 ≤ 4 * (1 / ((k : ℝ) + 1) ^ 2) := by
            rw [one_div_le (by positivity) (by positivity)]
            field_simp
            linarith
          calc 2 * K₀ * c * 3 ^ (l + 1) * (A * p) ^ (L + 1) * (1 / D ^ 2)
              ≤ 2 * K₀ * c * 3 ^ (l + 1) * (A * p) ^ (L + 1) * (4 * (1 / ((k : ℝ) + 1) ^ 2)) := by gcongr
            _ = _ := by ring
  have hKpp : ∀ p : ℕ, (p : ℝ) < Kp p := fun p => by
    have := (hKp p).1; nlinarith [show (0 : ℝ) ≤ p by positivity]
  -- the solution
  obtain ⟨f, hfdef⟩ : ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f = fun x => (𝔈).symm (∑' k, cliffordCoordinates (H k) x) := ⟨_, rfl⟩
  -- on `|x| < p`, a finite sum plus a monogenic tail
  have hloc : ∀ p : ℕ, 1 ≤ p → ∃ Aa Bb : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ m : ℕ, CliffordContDiffOn m g univ → CliffordContDiffOn m Aa univ) ∧
      (∀ x, euclideanNorm x < p → smoothDirac Aa x = g x) ∧
      CliffordSmoothOn Bb {x | euclideanNorm x < p} ∧ EqOn (smoothDirac Bb) 0 {x | euclideanNorm x < p} ∧
      (∀ x, euclideanNorm x < p → f x = Aa x + Bb x) ∧
      ∀ x, euclideanNorm x < p → Summable fun k => cliffordCoordinates (H k) x := by
    intro p hp
    obtain ⟨F, hFdef⟩ : ∃ F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        F = fun k x => if Kp p ≤ k then H k x else 0 := ⟨_, rfl⟩
    have hFcoord : ∀ k x, cliffordCoordinates (F k) x =
        if Kp p ≤ k then cliffordCoordinates (H k) x else 0 := fun k x => by
      by_cases hk : Kp p ≤ k <;> simp [hFdef, hk, cliffordCoordinates_apply]
    have hFb : ∀ k, ∀ x ∈ {x : EuclideanPoint (n + 1) | euclideanNorm x < p},
        ‖cliffordCoordinates (F k) x‖ ≤ v p k := fun k x hx => by
      rw [hFcoord]
      by_cases hk : Kp p ≤ k
      · simp only [hk, ↓reduceIte]
        exact hHt p k hk x hx
      · simp only [hk, ↓reduceIte, norm_zero]; exact hv0 p k
    have hFm : ∀ k, CliffordContDiffOn 2 (F k) {x | euclideanNorm x < p} ∧
        EqOn (smoothDirac (F k)) 0 {x | euclideanNorm x < p} := fun k => by
      by_cases hk : Kp p ≤ k
      · have hk' : (Kp p : ℝ) ≤ k := by exact_mod_cast hk
        have hsub : {x : EuclideanPoint (n + 1) | euclideanNorm x < p} ⊆ {x | euclideanNorm x < k} :=
          fun x hx => by
            have := hKpp p; have := (show euclideanNorm x < p from hx); show euclideanNorm x < k; linarith
        have hk1 : 1 ≤ k := by
          have : (1 : ℝ) ≤ k := by
            have := hKpp p; have : (1 : ℝ) ≤ p := by exact_mod_cast hp
            linarith
          exact_mod_cast this
        simp only [hFdef, hk, ↓reduceIte]
        exact ⟨(hHm k hk1).1.mono hsub, (hHm k hk1).2.mono hsub⟩
      · simp only [hFdef, hk, ↓reduceIte]
        refine ⟨(contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr fun x _ => by
          simp [cliffordCoordinates_apply], fun x _ => ?_⟩
        simp [smoothDirac, smoothPartial_const]
    obtain ⟨hBc2, hBD⟩ := monogenicOn_tsum hn (hopen p) hFm (hvs p) hFb
    have hBc := ((smoothMonogenicOnNhd_iff_of_isOpen (hopen p)).1
      (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn (hopen p)
        ((show ContDiffOn ℝ 2 _ _ from hBc2).of_le (by norm_num)) hBD)).1
    have hsplit : ∀ x k, cliffordCoordinates (H k) x =
        (if k < Kp p then cliffordCoordinates (H k) x else 0) + cliffordCoordinates (F k) x := fun x k => by
      rw [hFcoord]
      by_cases hk : k < Kp p
      · simp [hk, show ¬ Kp p ≤ k by omega]
      · simp [hk, show Kp p ≤ k by omega]
    have hfin : ∀ x, Summable fun k => if k < Kp p then cliffordCoordinates (H k) x else 0 := fun x =>
      summable_of_ne_finset_zero (s := Finset.range (Kp p)) fun k hk => by
        rw [Finset.mem_range] at hk; simp [hk]
    have hsum : ∀ x ∈ {x : EuclideanPoint (n + 1) | euclideanNorm x < p},
        Summable fun k => cliffordCoordinates (F k) x := fun x hx =>
      Summable.of_norm_bounded (hvs p) fun k => hFb k x hx
    refine ⟨fun x => ∑ k ∈ Finset.range (Kp p), H k x, fun x => (𝔈).symm (∑' k, cliffordCoordinates (F k) x),
      fun m hgm => ?_, fun x hx => ?_, hBc, hBD, fun x hx => ?_, fun x hx => ?_⟩
    · unfold CliffordContDiffOn
      rw [cliffordCoordinates_finset_sum]
      have := ContDiffOn.sum (s := Finset.range (Kp p)) fun k _ => (show ContDiffOn ℝ m _ univ from hHc m hgm k)
      convert this using 1
      funext y
      simp only [Finset.sum_apply]
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hKp1 : 1 ≤ Kp p := by
        have : (1 : ℝ) ≤ Kp p := by linarith [hKpp p]
        exact_mod_cast this
      have hxK : euclideanNorm x ≤ Kp p := by linarith [hKpp p, show euclideanNorm x < p from hx]
      rw [smoothDirac_finset_sum_apply _ isOpen_univ (fun k _ => hHc1 k) (mem_univ x)]
      simp only [hHD]
      rw [hGsum, hχ1 (Kp p) x hKp1 hxK, one_smul]
    · apply (𝔈).injective
      rw [hfdef]
      simp only [LinearEquiv.apply_symm_apply, map_add]
      rw [tsum_congr (hsplit x), (hfin x).tsum_add (hsum x hx), tsum_eq_sum (s := Finset.range (Kp p)) fun k hk => by
        rw [Finset.mem_range] at hk; simp [hk]]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp [hk, cliffordCoordinates_apply]
    · exact ((hfin x).add (hsum x hx)).congr fun k => (hsplit x k).symm
  have hfloc : ∀ x : EuclideanPoint (n + 1), ∃ p : ℕ, 1 ≤ p ∧ euclideanNorm x < p := fun x =>
    ⟨⌈euclideanNorm x⌉₊ + 1, by omega, by have := Nat.le_ceil (euclideanNorm x); push_cast; linarith⟩
  refine ⟨f, fun m hgm => ?_, fun x => ?_, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
    obtain ⟨p, hp, hxp⟩ := hfloc x
    obtain ⟨Aa, Bb, hAc, -, hBc, -, hfAB, -⟩ := hloc p hp
    refine ⟨_, hopen p, hxp, ?_⟩
    have hAB : ContDiffOn ℝ m (cliffordCoordinates fun y => Aa y + Bb y) {y | euclideanNorm y < p} := by
      rw [cliffordCoordinates_add]
      exact ((show ContDiffOn ℝ m _ univ from hAc m hgm).mono (subset_univ _)).add
        (show ContDiffOn ℝ m _ _ from hBc.cliffordContDiffOn m)
    refine (hAB.mono inter_subset_right).congr fun y hy => ?_
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hfAB y hy.2]
  · obtain ⟨p, hp, hxp⟩ := hfloc x
    obtain ⟨Aa, Bb, hAc, hAD, hBc, hBD, hfAB, -⟩ := hloc p hp
    have hev : f =ᶠ[𝓝 x] fun y => Aa y + Bb y :=
      Filter.eventually_of_mem ((hopen p).mem_nhds hxp) fun y hy => hfAB y hy
    have hdB : DifferentiableAt ℝ (cliffordCoordinates Bb) x :=
      hBc.differentiableAt (hopen p) hxp
    rw [smoothDirac_congr_of_eventuallyEq hev, smoothDirac_add_apply (hdiff (hAc 1 hg) x) hdB, hAD x hxp, hBD hxp]
    simp
  · -- the growth
    have hS₂0 : 0 ≤ S₂ := hS₂def ▸ tsum_nonneg fun k => by positivity
    refine ⟨(4 * A + 4) * ((L : ℝ) + 2) * (K₀ * c * (4 * A + 7) ^ (l + 1)) * (1 + A) ^ L +
      8 * K₀ * c * 3 ^ (l + 1) * (2 * A) ^ (L + 1) * S₂, fun x => ?_⟩
    have hx0 := euclideanNorm_nonneg x
    obtain ⟨p, hpdef⟩ : ∃ p : ℕ, p = ⌈euclideanNorm x⌉₊ + 1 := ⟨_, rfl⟩
    have hxp : euclideanNorm x < p := by
      rw [hpdef]; have := Nat.le_ceil (euclideanNorm x); push_cast; linarith
    have hpΛ : (p : ℝ) ≤ 2 * (1 + euclideanNorm x) := by
      rw [hpdef]; push_cast
      linarith [Nat.ceil_lt_add_one hx0]
    obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℝ, b = fun k =>
        (if k < Kp p then ((L : ℝ) + 2) * M k * (1 + A * euclideanNorm x) ^ L else 0) + v p k := ⟨_, rfl⟩
    have hbs : HasSum b (∑ k ∈ Finset.range (Kp p),
        (if k < Kp p then ((L : ℝ) + 2) * M k * (1 + A * euclideanNorm x) ^ L else 0) + ∑' k, v p k) := by
      rw [hbdef]
      exact (hasSum_sum_of_ne_finset_zero fun k hk => by rw [Finset.mem_range] at hk; simp [hk]).add
        (hvs p).hasSum
    have hfx : cliffordCoordinates f x = ∑' k, cliffordCoordinates (H k) x := by
      rw [hfdef, cliffordCoordinates_apply]; simp
    rw [hfx]
    refine (tsum_of_norm_bounded hbs fun k => ?_).trans ?_
    · rw [hbdef]
      by_cases hk : k < Kp p
      · simp only [hk, ↓reduceIte]
        exact (hHb1 k x).trans (le_add_of_nonneg_right (hv0 p k))
      · simp only [hk, ↓reduceIte, zero_add]
        exact hHt p k (by omega) x hxp
    rw [Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.1 hk), hvt, hMdef]
    exact growth_bound_aux hLdef hA hK₀ hc0 hS₂0 hx0 hpΛ (hKp p).2

end CliffordAnalysis

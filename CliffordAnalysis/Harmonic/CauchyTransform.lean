/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.CauchyBall
import CliffordAnalysis.Harmonic.MittagLeffler
import CliffordAnalysis.Harmonic.Liouville

/-!
# The Cauchy transform and the Teodorescu transform

[BDS82, 17–19], for `n + 1 ≥ 1`: the fundamental solution `E` of `D` (`fundamentalSolution`) convolved with densities on
`ℝ^{n+1}` and on open sets.

## The fundamental solution and representation formulas

* `cliffordCoordinates_fundamentalSolution`, `measurable_…`, `locallyIntegrable_…`, `…_neg`, `reverse_fundamentalSolution`,
  `tendsto_cliffordCoordinates_fundamentalSolution_cocompact` — `E` in coordinates: measurable, locally integrable, odd,
  its own reverse, vanishing at infinity.
* `cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac` — `f = E ⋆ D f` for `f` of class `C¹` with
  compact support [BDS82, 17.4–17.5], and `f = E ⋆ D(ψ f)` where `ψ = 1` for `f` of class `C¹` on an open set and `ψ`
  of compact support in it [BDS82, 17.12] (`…_smul`); on the right `f = (f D) ⋆ E`; `f = E ⋆ D(ψ f)` outside a ball and outside any
  compact set [BDS82, 17.14] (`…_cutoff`, `…_of_isCompact`), and `f = E ⋆ D f` for `f` of class `C¹` monogenic outside a
  compact set and vanishing at infinity [BDS82, 17.17] (`…_of_tendsto`).
* `eq_zero_of_integral_fundamentalSolution_mul_eq_zero`, `ae_eq_zero_of_integral_fundamentalSolution_mul_eq_zero`,
  `eq_zero_of_integral_mul_fundamentalSolution_eq_zero` — a density of compact support is determined by its Cauchy
  transform [BDS82, 17.11].
* `integral_mul_eq_zero_iff_integral_mul_fundamentalSolution_eq_zero` — the annihilator of the functions monogenic near a
  compact set [BDS82, 18.3]; `exists_sum_fundamentalSolution_mul_approx` — approximation by Cauchy kernels [BDS82, 18.1],
  through the Riemann sums of a Cauchy integral (`exists_sum_fundamentalSolution_mul_approx_of_integral`).

## The Teodorescu transform

* `smoothDirac_teodorescu`, `smoothRightDirac_teodorescu`, `cliffordContDiffOn_teodorescu` — `D(E ⋆ g) = g` and
  `(g ⋆ E) D = g` for `g` of class `C¹` with compact support, `E ⋆ g` as regular as `g` [BDS82, 19.6];
  `exists_smoothDirac_eq_of_compact` near a compact set; `tendsto_teodorescu_cocompact`, `eq_teodorescu_of_tendsto` — the
  transform vanishes at infinity and is the only such solution.
* `smoothMonogenicOnNhd_integral_fundamentalSolution_mul` — the Cauchy integral of an integrable density is monogenic
  where the density vanishes, by Morera's theorem; for compact support, off it and vanishing at infinity [BDS82, 17.10]
  (`…_of_hasCompactSupport`, `tendsto_integral_fundamentalSolution_mul_cocompact`).
* `smoothDirac_integral_fundamentalSolution_mul_indicator`, `…_regular`, `smoothRightDirac_integral_mul_…` — the
  transform over an open `Ω`, `D ∫_Ω E(x − y) g(y) dy = g` on `Ω`, as regular as `g`, monogenic off `Ω̄`, on both sides.
* `integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero` — integration by parts for compact support [BDS82, 9.2],
  whence `∫ h (D f) = 0` for `h` right monogenic and a monogenic function of compact support vanishes.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The fundamental solution in coordinates -/

/-- `E = −σ(S^{n−1})⁻¹ K` in coordinates. -/
theorem cliffordCoordinates_fundamentalSolution :
    cliffordCoordinates (fundamentalSolution n) =
      fun z => (-((sphereMeasure n).real univ)⁻¹) • cliffordCoordinates (cauchyKernel n) z := by
  funext z; simp [cliffordCoordinates_apply, fundamentalSolution]

/-- The coordinates of `E` are measurable. -/
theorem measurable_cliffordCoordinates_fundamentalSolution :
    Measurable (cliffordCoordinates (fundamentalSolution n)) := by
  rw [cliffordCoordinates_fundamentalSolution]
  exact (measurable_cliffordCoordinates_cauchyKernel (n := n)).const_smul (-((sphereMeasure n).real univ)⁻¹)

/-- The coordinates of `E` are locally integrable. -/
theorem locallyIntegrable_cliffordCoordinates_fundamentalSolution :
    LocallyIntegrable (cliffordCoordinates (fundamentalSolution n)) := by
  rw [cliffordCoordinates_fundamentalSolution]
  exact (locallyIntegrable_cliffordCoordinates_cauchyKernel (n := n)).smul (-((sphereMeasure n).real univ)⁻¹)

/-- `E` is odd. -/
theorem cliffordCoordinates_fundamentalSolution_neg (z : EuclideanPoint n) :
    cliffordCoordinates (fundamentalSolution n) (-z) = -cliffordCoordinates (fundamentalSolution n) z := by
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, fundamentalSolution, fundamentalSolution,
    cauchyKernel_neg, smul_neg, map_neg]

/-- `E` is its own reverse: `Ẽ = E`. -/
theorem reverse_fundamentalSolution (z : EuclideanPoint n) :
    CliffordAlgebra.reverse (fundamentalSolution n z) = fundamentalSolution n z := by
  have := congrFun (smoothReverse_cauchyKernel (n := n)) z
  simp only [smoothReverse] at this
  rw [fundamentalSolution, map_smul, this]

/-- For `n ≥ 2`, `E` vanishes at infinity. -/
theorem tendsto_cliffordCoordinates_fundamentalSolution_cocompact (hn : 2 ≤ n) :
    Tendsto (cliffordCoordinates (fundamentalSolution n)) (cocompact _) (𝓝 0) := by
  rw [cliffordCoordinates_fundamentalSolution]
  simpa using (tendsto_cauchyKernel_cocompact hn).const_smul (-((sphereMeasure n).real univ)⁻¹)

/-- The kernel is bounded away from its pole: `|E(z)| ≤ B` for `|z| ≥ δ`. -/
theorem exists_norm_fundamentalSolution_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, 0 ≤ B ∧ ∀ z : EuclideanPoint (n + 1), δ ≤ euclideanNorm z →
      ‖cliffordCoordinates (fundamentalSolution (n + 1)) z‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le (n + 1)
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hσ : 0 < σ := hσdef ▸ sphereMeasure_real_univ_pos (Nat.succ_pos n)
  refine ⟨σ⁻¹ * (C * δ ^ (1 - ((n + 1 : ℕ) : ℝ))), by positivity, fun z hz => ?_⟩
  have hcoord : cliffordCoordinates (fundamentalSolution (n + 1)) z =
      (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) z := by
    rw [hσdef]; simp [cliffordCoordinates_apply, fundamentalSolution]
  rw [hcoord, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos hσ]
  refine mul_le_mul_of_nonneg_left ((hC z).trans (mul_le_mul_of_nonneg_left ?_ hC0)) (by positivity)
  exact Real.rpow_le_rpow_of_nonpos hδ hz (by push_cast; linarith)

/-! ## Helpers: distances, cutoffs, smoothness -/

/-- `|a − b| = |b − a|` in the coordinate model. -/
theorem euclideanNorm_sub_comm (a b : EuclideanPoint (n + 1)) : euclideanNorm (a - b) = euclideanNorm (b - a) := by
  rw [← norm_euclideanSpaceEquiv_symm, ← norm_euclideanSpaceEquiv_symm, map_sub, map_sub, norm_sub_rev]

/-- A compact `K` inside an open `V` keeps a positive Euclidean distance from the complement of `V`. -/
theorem exists_le_euclideanNorm_sub_of_isCompact {K V : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) : ∃ δ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∉ V, δ ≤ euclideanNorm (x - y) := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hV hKV
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  by_contra h
  rw [not_le] at h
  refine hy (hsub (Metric.mem_thickening_iff.2 ⟨x, hx, ?_⟩))
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_le_euclideanNorm _).trans_lt h

/-- **A smooth cutoff around a compact set**: for `K` compact inside an open `U`, a smooth `φ` with values in `[0, 1]`,
compact support inside `U`, and `φ = 1` on a thickening `thickening δ K ⊆ U`. -/
theorem exists_contDiff_cutoff {K U : Set (EuclideanPoint n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ, 0 < δ ∧ thickening δ K ⊆ U ∧ ∃ φ : EuclideanPoint n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ U ∧ (∀ y, φ y ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ thickening δ K, φ y = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨φ, hφc, hφr, hφs, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := 2 * δ / 3) (E := K)) (isClosed_cthickening (δ := δ / 3) (E := K))
    (cthickening_subset_thickening' (by positivity) (by linarith) K)
  have htsφ : tsupport φ ⊆ cthickening δ K := by
    rw [tsupport, hφs]
    exact (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
  refine ⟨δ / 3, by positivity,
    (thickening_subset_cthickening _ _).trans ((cthickening_mono (by linarith) _).trans hδU), φ, hφc,
    (Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening).of_isClosed_subset
      (isClosed_tsupport φ) htsφ, htsφ.trans hδU, fun y => hφr ⟨y, rfl⟩,
    fun y hy => (hφ1 y).1 (thickening_subset_cthickening _ _ hy)⟩

/-- **A cut-off function is as smooth as the function cut off**: for `φ` smooth with `tsupport φ ⊆ U`, `U` open, and
`f` of class `C^m` on `U`, `φ f` is of class `C^m` on the whole space. -/
theorem contDiff_cliffordCoordinates_smul_of_tsupport_subset {m : ℕ} {φ : EuclideanPoint n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {U : Set (EuclideanPoint n)} (hU : IsOpen U) (hφU : tsupport φ ⊆ U)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn m f U) :
    ContDiff ℝ m (cliffordCoordinates fun y => φ y • f y) := by
  have hcoord : cliffordCoordinates (fun y => φ y • f y) = fun y => φ y • cliffordCoordinates f y := by
    funext y; rw [cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · rw [hcoord]
    exact (hφ.contDiffAt.of_le (by exact_mod_cast le_top)).smul
      ((show ContDiffOn ℝ m (cliffordCoordinates f) U from hf).contDiffAt (hU.mem_nhds hy))
  · have hev : cliffordCoordinates (fun y => φ y • f y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun h' => hy (hφU h'))] with z hz
      rw [hcoord]; simp only [hz, Pi.zero_apply, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- A function cut off by `φ` of compact support has compact support. -/
theorem hasCompactSupport_smul_of_hasCompactSupport {φ : EuclideanPoint n → ℝ} (hφ : HasCompactSupport φ)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : HasCompactSupport fun y => φ y • f y :=
  hφ.mono fun y hy => by
    simp only [Function.mem_support] at hy ⊢
    exact fun h' => hy (by rw [h', zero_smul])

/-- `D` preserves smoothness on an open set. -/
theorem CliffordSmoothOn.smoothDirac {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    CliffordSmoothOn (CliffordAnalysis.smoothDirac f) Ω := by
  rw [cliffordSmoothOn_iff]
  show ContDiffOn ℝ ∞ (cliffordCoordinates fun x => ∑ i ∈ Finset.univ,
    (fun i x => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) •
      CliffordAnalysis.smoothPartial i f x) i x) Ω
  rw [cliffordCoordinates_finset_sum, Finset.sum_fn]
  exact ContDiffOn.sum fun i _ => (hf.smoothPartial hΩ i).clifford_smul _

/-- Negation preserves smoothness on a set. -/
theorem CliffordSmoothOn.neg {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hh : CliffordSmoothOn h Ω) : CliffordSmoothOn (fun x => -h x) Ω := by
  rw [cliffordSmoothOn_iff, show cliffordCoordinates (fun x => -h x) = -cliffordCoordinates h by
    funext y; simp [cliffordCoordinates_apply]]
  exact (show ContDiffOn ℝ ∞ _ _ from hh).neg

/-- `D(−h) = −D h` where `h` is differentiable. -/
theorem smoothDirac_neg_apply {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {x : EuclideanPoint (n + 1)} (hd : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    CliffordAnalysis.smoothDirac (fun y => -h y) x = -CliffordAnalysis.smoothDirac h x := by
  have hdn : DifferentiableAt ℝ (cliffordCoordinates fun y => -h y) x := by
    rw [show cliffordCoordinates (fun y => -h y) = -cliffordCoordinates h by
      funext y; simp [cliffordCoordinates_apply]]
    exact hd.neg
  have h0 := smoothDirac_add_apply hd hdn
  rw [show (fun y => h y + -h y) = fun _ => (0 : EuclideanCliffordAlgebra (n + 1)) from
    funext fun y => add_neg_cancel _] at h0
  have hz : CliffordAnalysis.smoothDirac (fun _ => (0 : EuclideanCliffordAlgebra (n + 1))) x = 0 := by
    simp [CliffordAnalysis.smoothDirac, smoothPartial_const]
  rw [hz] at h0
  rw [eq_neg_iff_add_eq_zero]
  exact (add_comm _ _).trans h0.symm

/-! ## `f = E ⋆ D f`, uniqueness of densities, and approximation by Cauchy kernels -/

/-- **The representation formula for functions of compact support** [BDS82, 17.4–17.5, pp. 144–145]: for `f` of class
`C¹` on `ℝ^{n+1}` with compact support, `f(x) = ∫ E(x − y) D f(y) dy` — `E ⋆ D f = f`, pointwise. The Cauchy–Pompeiu
formula on a ball containing the support and `x`, whose flux vanishes. -/
theorem cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f univ)
    (hfs : HasCompactSupport f) (x : EuclideanPoint (n + 1)) :
    cliffordCoordinates f x =
      ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * smoothDirac f y) y := by
  obtain ⟨ρ, hρ⟩ := hfs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  obtain ⟨R, hRdef⟩ : ∃ R, R = |ρ| + euclideanNorm x + 1 := ⟨_, rfl⟩
  have hout : ∀ y : EuclideanPoint (n + 1), R ≤ euclideanNorm y → y ∉ tsupport f := fun y hy hys => by
    have h1 := hρ y hys
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg y)] at h1
    have := le_abs_self ρ
    have := euclideanNorm_nonneg x
    linarith
  have hf0 : ∀ y : EuclideanPoint (n + 1), R ≤ euclideanNorm y → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (hout y hy)
  have hD0 : ∀ y : EuclideanPoint (n + 1), R ≤ euclideanNorm y → smoothDirac f y = 0 := fun y hy => by
    rw [smoothDirac_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 (hout y hy)),
      show (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) = fun _ => 0 from rfl]
    simp [smoothDirac, smoothPartial_const]
  have hx : x ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R := by
    show euclideanNorm (x - 0) < R
    rw [sub_zero, hRdef]; linarith [abs_nonneg ρ]
  have hR : 0 ≤ R := by rw [hRdef]; linarith [abs_nonneg ρ, euclideanNorm_nonneg x]
  rw [cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub hx isOpen_univ (subset_univ _) hf]
  have hflux : ballFluxMul 0 R (fun y => fundamentalSolution (n + 1) (y - x)) f = 0 := by
    rw [ballFluxMul_congr (g₂ := fun y => fundamentalSolution (n + 1) (y - x)) (f₂ := fun _ => 0) fun u =>
      ⟨rfl, hf0 _ (le_of_eq (by simpa using (euclideanNorm_sphere_point (c := 0) hR u).symm))⟩]
    unfold ballFluxMul
    simp [cliffordCoordinates_apply]
  rw [hflux, zero_sub, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    have : R ≤ euclideanNorm y := by
      have : ¬ euclideanNorm (y - 0) < R := hy
      rw [sub_zero] at this
      exact not_lt.1 this
    simp [cliffordCoordinates_apply, hD0 y this], ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cliffordCoordinates_apply, ← map_neg, ← neg_mul]
  congr 2
  rw [fundamentalSolution, fundamentalSolution, ← neg_sub x y, cauchyKernel_neg, smul_neg, neg_neg]

/-- **The representation formula on a compact set** [BDS82, 17.12, p. 148]: for `f` of class `C¹` on an open `Ω`, `ψ`
smooth with compact support inside `Ω` and `ψ(x) = 1`, `f(x) = ∫ E(x − t) D(ψ f)(t) dt`. For `f` monogenic and `ψ = 1`
near a compact `K`, `D(ψ f)` vanishes near `K`, and the formula holds at every point of `K`. -/
theorem cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_smul {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f Ω)
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    {x : EuclideanPoint (n + 1)} (hx : ψ x = 1) :
    cliffordCoordinates f x = ∫ y, cliffordCoordinates
      (fun y => fundamentalSolution (n + 1) (x - y) * smoothDirac (fun z => ψ z • f z) y) y := by
  have h := cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac
    (contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hψ hΩ hψΩ hf).contDiffOn
    (hasCompactSupport_smul_of_hasCompactSupport hψc f) x
  rw [← h, cliffordCoordinates_apply, cliffordCoordinates_apply, hx, one_smul]

/-- **The representation formula outside a compact set** [BDS82, 17.14, p. 149], for a ball: for `f` monogenic of
class `C¹` on `|y| > R` with `f → 0` at infinity, and the cutoff `ψ`, `0` on `|y| ≤ r₁` and `1` on `|y| ≥ r₂`,
`R < r₁ < r₂`, `f(x) = ∫ E(x − t) D(ψ f)(t) dt` for `|x| > r₂`. -/
theorem cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_cutoff {R r₁ r₂ : ℝ} (hR : 0 ≤ R)
    (h1 : R < r₁) (h12 : r₁ < r₂) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {y | R < euclideanNorm y}) (hD : EqOn (smoothDirac f) 0 {y | R < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) {x : EuclideanPoint (n + 1)}
    (hx : r₂ < euclideanNorm x) :
    cliffordCoordinates f x = ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) *
      smoothDirac (fun z => ballCutoff 0 r₁ r₂ z • f z) y) y := by
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h = fun z => ballCutoff 0 r₁ r₂ z • f z := ⟨_, rfl⟩
  rw [← hhdef]
  have hr₁ : 0 ≤ r₁ := hR.trans h1.le
  have hopen : ∀ r : ℝ, IsOpen {y : EuclideanPoint (n + 1) | r < euclideanNorm y} := fun r =>
    isOpen_lt continuous_const continuous_euclideanNorm
  have hcoord : cliffordCoordinates h = fun z => ballCutoff 0 r₁ r₂ z • cliffordCoordinates f z := by
    funext z; simp [hhdef, cliffordCoordinates_apply]
  have hh0 : ∀ z : EuclideanPoint (n + 1), euclideanNorm z ≤ r₁ → h z = 0 := fun z hz => by
    rw [hhdef]; simp only
    rw [ballCutoff_eq_zero h12 hr₁ (by rwa [sub_zero]), zero_smul]
  have hhf : ∀ z : EuclideanPoint (n + 1), r₂ ≤ euclideanNorm z → h z = f z := fun z hz => by
    rw [hhdef]; simp only
    rw [ballCutoff_eq_one h12 hr₁ (by rwa [sub_zero]), one_smul]
  -- `ψ f` is `C¹` everywhere
  have hhC : CliffordContDiffOn 1 h univ := by
    unfold CliffordContDiffOn
    refine contDiff_iff_contDiffAt.2 (fun y => ?_) |>.contDiffOn
    by_cases hy : euclideanNorm y < r₁
    · have hev : cliffordCoordinates h =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_euclideanNorm continuous_const).mem_nhds hy] with z hz
        rw [cliffordCoordinates_apply, hh0 z (le_of_lt hz), map_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hyR : R < euclideanNorm y := lt_of_lt_of_le h1 (not_lt.1 hy)
      rw [hcoord]
      exact ((contDiff_ballCutoff 0 r₁ r₂).contDiffAt.of_le (by norm_cast)).smul
        ((show ContDiffOn ℝ 1 (cliffordCoordinates f) _ from hf).contDiffAt ((hopen R).mem_nhds hyR))
  -- `D(ψ f) = 0` beyond `r₂`
  have hDh : ∀ y : EuclideanPoint (n + 1), r₂ < euclideanNorm y → smoothDirac h y = 0 := fun y hy => by
    rw [smoothDirac_congr_of_eventuallyEq (g := f) (Filter.eventuallyEq_of_mem ((hopen r₂).mem_nhds hy)
      fun z hz => hhf z (le_of_lt hz))]
    exact hD (show R < euclideanNorm y by linarith)
  -- the Cauchy–Pompeiu formula on large balls
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ y, cliffordCoordinates
      (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac h y) y := ⟨_, rfl⟩
  have hρ : ∀ ρ, max (euclideanNorm x) r₂ < ρ →
      ballFluxMul 0 ρ (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x + I := by
    intro ρ hρ
    have hxρ : x ∈ euclideanBall (0 : EuclideanPoint (n + 1)) ρ := by
      show euclideanNorm (x - 0) < ρ
      rw [sub_zero]; exact (le_max_left _ _).trans_lt hρ
    have hρ0 : 0 ≤ ρ := (euclideanNorm_nonneg x).trans ((le_max_left _ _).trans hρ.le)
    have hcp := cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub hxρ isOpen_univ (subset_univ _) hhC
    rw [ballFluxMul_congr (g₂ := fun y => fundamentalSolution (n + 1) (y - x)) (f₂ := f) fun u =>
      ⟨rfl, hhf _ (by rw [show euclideanNorm (0 + ρ • 𝔢 u) = ρ by
        simpa using euclideanNorm_sphere_point (c := 0) hρ0 u]; exact (le_max_right _ _).trans hρ.le)⟩,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        have : ρ ≤ euclideanNorm y := by
          have : ¬ euclideanNorm (y - 0) < ρ := hy
          rw [sub_zero] at this; exact not_lt.1 this
        simp [cliffordCoordinates_apply, hDh y ((le_max_right _ _).trans_lt (hρ.trans_le this))]] at hcp
    rw [cliffordCoordinates_apply, hhf x hx.le, ← cliffordCoordinates_apply, ← hIdef] at hcp
    rw [hcp]; abel
  have hlimρ := tendsto_ballFluxMul_fundamentalSolution_atTop 0 x hlim
  have h0 : cliffordCoordinates f x + I = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop (max (euclideanNorm x) r₂)).mono
      fun ρ hρ' => (hρ ρ hρ').symm)) hlimρ
  rw [eq_neg_of_add_eq_zero_left h0, hIdef, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cliffordCoordinates_apply, ← map_neg, ← neg_mul]
  congr 2
  rw [fundamentalSolution, fundamentalSolution, ← neg_sub x y, cauchyKernel_neg, smul_neg, neg_neg]

/-- **The representation formula for functions of compact support, on the right** [BDS82, 17.4–17.5]: for `f` of
class `C¹` with compact support, `f(x) = ∫ (f D)(y) E(x − y) dy`, by reversion. -/
theorem cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f univ)
    (hfs : HasCompactSupport f) (x : EuclideanPoint (n + 1)) :
    cliffordCoordinates f x =
      ∫ y, cliffordCoordinates (fun y => smoothRightDirac f y * fundamentalSolution (n + 1) (x - y)) y := by
  have hfc : ContDiffOn ℝ 1 (cliffordCoordinates f) univ := hf
  have hg : CliffordContDiffOn 1 (smoothReverse f) univ := by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).contDiff.comp_contDiffOn hfc
  have hgs : HasCompactSupport (smoothReverse f) := by
    refine hfs.mono fun y hy => ?_
    simp only [Function.mem_support, smoothReverse] at hy ⊢
    exact fun h => hy (by rw [h, map_zero])
  have hL := cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac hg hgs x
  have hR : ∀ v, reverseCoordEquiv (n + 1) (reverseCoordEquiv (n + 1) v) = v := fun v => by
    apply (euclideanCliffordCoordinateEquiv (n + 1)).symm.injective
    simp [reverseCoordEquiv]
    exact CliffordAlgebra.reverse_reverse _
  have hx : cliffordCoordinates f x = reverseCoordEquiv (n + 1) (cliffordCoordinates (smoothReverse f) x) := by
    rw [cliffordCoordinates_smoothReverse, Function.comp_apply, hR]
  rw [hx, hL, ← (reverseCoordEquiv (n + 1)).integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hd : DifferentiableAt ℝ (cliffordCoordinates f) y :=
    CliffordContDiffOn.differentiableAt hfc isOpen_univ (mem_univ y)
  have hE : CliffordAlgebra.reverse (fundamentalSolution (n + 1) (x - y)) = fundamentalSolution (n + 1) (x - y) := by
    have := congrFun (smoothReverse_cauchyKernel (n := n + 1)) (x - y)
    simp only [smoothReverse] at this
    rw [fundamentalSolution, map_smul, this]
  have h2 := smoothRightDirac_apply_eq_reverse hd
  simp only [cliffordCoordinates_apply]
  have hrev : ∀ a, reverseCoordEquiv (n + 1) (𝔈 a) = 𝔈 (CliffordAlgebra.reverse a) := fun a => by
    change 𝔈 (CliffordAlgebra.reverse ((𝔈).symm (𝔈 a))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hrev]
  rw [CliffordAlgebra.reverse.map_mul, hE, ← h2]

/-- **A continuous function of compact support is determined by its Cauchy transform** [BDS82, 17.11, p. 147], for
functions: if `∫ E(y − x) g(x) dx = 0` for almost every `y`, then `g = 0`. Paired with a scalar test function `φ`,
written as `φ = (φ D) ⋆ E` (`cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution`),
`∫ φ g = −∫ (φ D)(y) (E ⋆ g)(y) dy` by Fubini. -/
theorem eq_zero_of_integral_fundamentalSolution_mul_eq_zero
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : Continuous (cliffordCoordinates g))
    (hgs : HasCompactSupport g)
    (h0 : ∀ᵐ y, ∫ x, cliffordCoordinates (fun x => fundamentalSolution (n + 1) (y - x) * g x) x = 0) :
    g = 0 := by
  -- it suffices to test against smooth scalar functions
  suffices hint : ∀ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • cliffordCoordinates g x = 0 by
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable hint
    have heq : cliffordCoordinates g = 0 :=
      (Continuous.ae_eq_iff_eq volume hg continuous_const).1 (hae.mono fun x hx => by rw [hx]; rfl)
    funext x
    have := congrFun heq x
    rw [cliffordCoordinates_apply, Pi.zero_apply] at this
    simpa using this
  intro φ hφ hφs
  -- the scalar function `φ` as a Clifford-valued one
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      Φ = fun y => φ y • (1 : EuclideanCliffordAlgebra (n + 1)) := ⟨_, rfl⟩
  have hΦcoord : cliffordCoordinates Φ = fun y => φ y • 𝔈 1 := by
    funext y; rw [hΦdef, cliffordCoordinates_apply, map_smul]
  have hΦc : ContDiff ℝ 1 (cliffordCoordinates Φ) := by
    rw [hΦcoord]; exact (hφ.of_le (by norm_cast)).smul contDiff_const
  have hΦ : CliffordContDiffOn 1 Φ univ := hΦc.contDiffOn
  have hΦs : HasCompactSupport Φ := hφs.mono fun y hy => by
    simp only [Function.mem_support, hΦdef] at hy ⊢
    exact fun h => hy (by rw [h, zero_smul])
  -- its right Dirac derivative in coordinates
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ψ = cliffordCoordinates (smoothRightDirac Φ) := ⟨_, rfl⟩
  have hΨeq : Ψ = fun y => ∑ i, 𝕄 (fderiv ℝ (cliffordCoordinates Φ) y (standardBasisVector i))
      (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i))) := by
    rw [hΨdef]
    funext y
    simp only [smoothRightDirac, cliffordCoordinates_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← cliffordMulCoord_apply, ← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply i Φ y (hΦc.differentiable one_ne_zero y)]
  have hΨc : Continuous Ψ := by
    rw [hΨeq]
    exact continuous_finsetSum _ fun i _ =>
      ((𝕄).continuous.comp ((hΦc.continuous_fderiv one_ne_zero).clm_apply continuous_const)).clm_apply
        continuous_const
  have hΨ0 : ∀ y, y ∉ tsupport φ → Ψ y = 0 := fun y hy => by
    have hev : cliffordCoordinates Φ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hΦcoord]; simp only [hz, Pi.zero_apply, zero_smul]
    rw [hΨeq]
    simp only [hev.fderiv_eq]
    simp
  -- the kernel
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkm : Measurable Ek := hEkdef ▸ measurable_cliffordCoordinates_fundamentalSolution
  have hEkli : LocallyIntegrable Ek := hEkdef ▸ locallyIntegrable_cliffordCoordinates_fundamentalSolution
  have hEkodd : ∀ z, Ek (-z) = -Ek z := hEkdef ▸ cliffordCoordinates_fundamentalSolution_neg
  -- bounds
  obtain ⟨CΨ₀, hCΨ₀⟩ := hφs.isCompact.exists_bound_of_continuousOn hΨc.continuousOn
  have hCΨ : ∀ y, ‖Ψ y‖ ≤ max CΨ₀ 0 := fun y => by
    by_cases hy : y ∈ tsupport φ
    · exact (hCΨ₀ y hy).trans (le_max_left _ _)
    · rw [hΨ0 y hy, norm_zero]; exact le_max_right _ _
  obtain ⟨Cg₀, hCg₀⟩ := hgs.isCompact.exists_bound_of_continuousOn hg.continuousOn
  have hCg : ∀ x, ‖cliffordCoordinates g x‖ ≤ max Cg₀ 0 := fun x => by
    by_cases hx : x ∈ tsupport g
    · exact (hCg₀ x hx).trans (le_max_left _ _)
    · rw [cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]
      exact le_max_right _ _
  obtain ⟨MK, hMK⟩ := hφs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  obtain ⟨ML, hML⟩ := hgs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  have hnormneg : ∀ z : EuclideanPoint (n + 1), euclideanNorm (-z) = euclideanNorm z := fun z => by
    simp [euclideanNorm, euclideanNormSq]
  have hM : ∀ x ∈ tsupport g, ∀ y ∈ tsupport φ, euclideanNorm (x - y - 0) ≤ ML + MK := fun x hx y hy => by
    rw [sub_zero, sub_eq_add_neg]
    refine (euclideanNorm_add_le' x (-y)).trans ?_
    rw [hnormneg]
    have h1 := hML x hx
    have h2 := hMK y hy
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg _)] at h1 h2
    linarith
  -- the dominating function
  obtain ⟨Dm, hDmdef⟩ : ∃ Dm : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ,
      Dm = fun p => (tsupport φ).indicator (fun _ => (1 : ℝ)) p.2 *
        (euclideanClosedBall 0 (ML + MK)).indicator (fun z => ‖Ek z‖) (p.1 - p.2) := ⟨_, rfl⟩
  have hDm : Integrable Dm (volume.prod volume) := by
    have hK1 : Integrable ((tsupport φ).indicator fun _ : EuclideanPoint (n + 1) => (1 : ℝ)) :=
      (integrableOn_const (hφs.isCompact.measure_lt_top.ne)).integrable_indicator
        (isClosed_tsupport φ).measurableSet
    have hB : Integrable ((euclideanClosedBall (0 : EuclideanPoint (n + 1)) (ML + MK)).indicator
        fun z => ‖Ek z‖) :=
      (show IntegrableOn (fun z => ‖Ek z‖) (euclideanClosedBall 0 (ML + MK)) volume from
        (hEkli.integrableOn_isCompact (isCompact_euclideanClosedBall 0 (ML + MK))).norm).integrable_indicator
        (isCompact_euclideanClosedBall 0 (ML + MK)).isClosed.measurableSet
    rw [hDmdef]
    exact hK1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hB
  have hDm0 : ∀ p, 0 ≤ Dm p := fun p => by
    rw [hDmdef]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  have hDmval : ∀ x ∈ tsupport g, ∀ y ∈ tsupport φ, Dm (x, y) = ‖Ek (x - y)‖ := fun x hx y hy => by
    rw [hDmdef]
    simp only
    rw [indicator_of_mem hy (fun _ => (1 : ℝ)), one_mul]
    exact indicator_of_mem (show x - y ∈ euclideanClosedBall (0 : EuclideanPoint (n + 1)) (ML + MK) from hM x hx y hy)
      (fun z => ‖Ek z‖)
  -- Clifford products in coordinates
  have hassoc : ∀ a b c, 𝕄 (𝕄 a b) c = 𝕄 a (𝕄 b c) := fun a b c => by
    rw [← (𝔈).apply_symm_apply a, ← (𝔈).apply_symm_apply b, ← (𝔈).apply_symm_apply c]
    simp only [cliffordMulCoord_apply, mul_assoc]
  have hmeas2 : ∀ {A B : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)},
      AEStronglyMeasurable A (volume.prod volume) → AEStronglyMeasurable B (volume.prod volume) →
      AEStronglyMeasurable (fun p => 𝕄 (A p) (B p)) (volume.prod volume) := fun hA hB =>
    (𝕄).aestronglyMeasurable_comp₂ hA hB
  have hΨm : AEStronglyMeasurable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => Ψ p.2)
      (volume.prod volume) := (hΨc.comp continuous_snd).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      cliffordCoordinates g p.1) (volume.prod volume) := (hg.comp continuous_fst).aestronglyMeasurable
  have hEm : AEStronglyMeasurable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => Ek (p.1 - p.2))
      (volume.prod volume) := (hEkm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hgnorm : ∀ x, x ∉ tsupport g → cliffordCoordinates g x = 0 := fun x hx => by
    rw [cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hx, map_zero]
  obtain ⟨CΨ, hCΨdef⟩ : ∃ C, C = max CΨ₀ 0 := ⟨_, rfl⟩
  obtain ⟨Cg, hCgdef⟩ : ∃ C, C = max Cg₀ 0 := ⟨_, rfl⟩
  rw [← hCΨdef] at hCΨ
  rw [← hCgdef] at hCg
  have hCΨ0 : 0 ≤ CΨ := hCΨdef ▸ le_max_right _ _
  have hCg0 : 0 ≤ Cg := hCgdef ▸ le_max_right _ _
  have hM0 : 0 ≤ ‖𝕄‖ := (𝕄).opNorm_nonneg
  have hb : ∀ a b : EuclideanCliffordCoordinates (n + 1), ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b =>
    (𝕄).le_opNorm₂ a b
  -- the three double integrands are dominated by `Dm`
  have hF : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      𝕄 (𝕄 (Ψ p.2) (Ek (p.1 - p.2))) (cliffordCoordinates g p.1)) (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * ‖𝕄‖ * CΨ * Cg)).mono' (hmeas2 (hmeas2 hΨm hEm) hgm)
      (Eventually.of_forall fun p => ?_)
    obtain ⟨x, y⟩ := p
    dsimp only
    by_cases hy : y ∈ tsupport φ
    · by_cases hx : x ∈ tsupport g
      · rw [hDmval x hx y hy]
        calc ‖𝕄 (𝕄 (Ψ y) (Ek (x - y))) (cliffordCoordinates g x)‖
            ≤ ‖𝕄‖ * (‖𝕄‖ * ‖Ψ y‖ * ‖Ek (x - y)‖) * ‖cliffordCoordinates g x‖ :=
              (hb _ _).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hb _ _) hM0) (norm_nonneg _))
          _ ≤ ‖𝕄‖ * (‖𝕄‖ * CΨ * ‖Ek (x - y)‖) * Cg := by
              gcongr
              · exact hCΨ y
              · exact hCg x
          _ = ‖𝕄‖ * ‖𝕄‖ * CΨ * Cg * ‖Ek (x - y)‖ := by ring
      · rw [hgnorm x hx, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hCΨ0) hCg0) (hDm0 _)
    · rw [hΨ0 y hy, map_zero, zero_apply, map_zero, zero_apply,
        norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hCΨ0) hCg0) (hDm0 _)
  have hG : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      (tsupport g).indicator (fun _ => (1 : ℝ)) p.1 • 𝕄 (Ψ p.2) (Ek (p.1 - p.2))) (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * CΨ)).mono' ((((measurable_const (a := (1 : ℝ))).indicator
      (isClosed_tsupport g).measurableSet).comp measurable_fst).aestronglyMeasurable.smul (hmeas2 hΨm hEm))
      (Eventually.of_forall fun p => ?_)
    obtain ⟨x, y⟩ := p
    dsimp only
    by_cases hx : x ∈ tsupport g
    · rw [indicator_of_mem hx (fun _ => (1 : ℝ)), one_smul]
      by_cases hy : y ∈ tsupport φ
      · rw [hDmval x hx y hy]
        calc ‖𝕄 (Ψ y) (Ek (x - y))‖ ≤ ‖𝕄‖ * ‖Ψ y‖ * ‖Ek (x - y)‖ := hb _ _
          _ ≤ ‖𝕄‖ * CΨ * ‖Ek (x - y)‖ := by gcongr; exact hCΨ y
      · rw [hΨ0 y hy, map_zero, zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg hM0 (by assumption)) (hDm0 _)
    · rw [indicator_of_notMem hx (fun _ => (1 : ℝ)), zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 (by assumption)) (hDm0 _)
  have hH : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      (tsupport φ).indicator (fun _ => (1 : ℝ)) p.2 • 𝕄 (Ek (p.1 - p.2)) (cliffordCoordinates g p.1))
      (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * Cg)).mono' ((((measurable_const (a := (1 : ℝ))).indicator
      (isClosed_tsupport φ).measurableSet).comp measurable_snd).aestronglyMeasurable.smul (hmeas2 hEm hgm))
      (Eventually.of_forall fun p => ?_)
    obtain ⟨x, y⟩ := p
    dsimp only
    by_cases hy : y ∈ tsupport φ
    · rw [indicator_of_mem hy (fun _ => (1 : ℝ)), one_smul]
      by_cases hx : x ∈ tsupport g
      · rw [hDmval x hx y hy]
        calc ‖𝕄 (Ek (x - y)) (cliffordCoordinates g x)‖
            ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖cliffordCoordinates g x‖ := hb _ _
          _ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * Cg := by gcongr; exact hCg x
          _ = _ := by ring
      · rw [hgnorm x hx, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hM0 (by assumption)) (hDm0 _)
    · rw [indicator_of_notMem hy (fun _ => (1 : ℝ)), zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 (by assumption)) (hDm0 _)
  -- the pairing with `φ`
  have hrep : ∀ x, cliffordCoordinates Φ x = ∫ y, 𝕄 (Ψ y) (Ek (x - y)) := fun x => by
    rw [cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution hΦ hΦs x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hΨdef, hEkdef]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  have hpair : ∀ x, φ x • cliffordCoordinates g x = 𝕄 (cliffordCoordinates Φ x) (cliffordCoordinates g x) :=
    fun x => by
      rw [hΦcoord]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply]
      rw [cliffordCoordinates_apply, cliffordMulCoord_apply, one_mul]
  calc ∫ x, φ x • cliffordCoordinates g x
      = ∫ x, ∫ y, 𝕄 (𝕄 (Ψ y) (Ek (x - y))) (cliffordCoordinates g x) := by
        refine integral_congr_ae (hG.prod_right_ae.mono fun x hx => ?_)
        dsimp only
        by_cases hxL : x ∈ tsupport g
        · have hint : Integrable fun y => 𝕄 (Ψ y) (Ek (x - y)) :=
            hx.congr (Eventually.of_forall fun y => by
              simp only [indicator_of_mem hxL (fun _ => (1 : ℝ)), one_smul])
          rw [hpair, hrep]
          exact (((𝕄).flip (cliffordCoordinates g x)).integral_comp_comm hint).symm
        · rw [hgnorm x hxL]; simp
    _ = ∫ y, ∫ x, 𝕄 (𝕄 (Ψ y) (Ek (x - y))) (cliffordCoordinates g x) :=
        integral_integral_swap (f := fun x y => 𝕄 (𝕄 (Ψ y) (Ek (x - y))) (cliffordCoordinates g x)) hF
    _ = 0 := by
        refine integral_eq_zero_of_ae ((hH.prod_left_ae.and h0).mono fun y hy => ?_)
        obtain ⟨hyint, hy0⟩ := hy
        dsimp only
        by_cases hyK : y ∈ tsupport φ
        · have hint : Integrable fun x => 𝕄 (Ek (x - y)) (cliffordCoordinates g x) :=
            hyint.congr (Eventually.of_forall fun x => by
              simp only [indicator_of_mem hyK (fun _ => (1 : ℝ)), one_smul])
          have hneg : ∫ x, 𝕄 (Ek (x - y)) (cliffordCoordinates g x) =
              -∫ x, cliffordCoordinates (fun x => fundamentalSolution (n + 1) (y - x) * g x) x := by
            rw [← integral_neg]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            rw [show x - y = -(y - x) by abel, hEkodd, map_neg, neg_apply, hEkdef]
            simp only [cliffordCoordinates_apply]
            rw [cliffordMulCoord_apply]
          simp only [hassoc]
          rw [(𝕄 (Ψ y)).integral_comp_comm hint, hneg, hy0, neg_zero, map_zero]
          rfl
        · simp [hΨ0 y hyK]

/-- **A function monogenic near a compact set is a Cauchy integral over a shell** (the step of [BDS82, 18.3–18.4]):
for `f` monogenic of class `C¹` on an open `U ⊇ K`, `K` compact, there are `δ > 0` and `Ψ` continuous with compact
support, vanishing on the `δ`-thickening of `K`, with `f(x) = ∫ E(x − y) Ψ(y) dy` on `K`, in coordinates: `Ψ = D(φ f)`
for a cutoff `φ`. -/
theorem exists_cliffordCoordinates_eq_integral_fundamentalSolution_of_compact {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hKU : K ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) :
    ∃ δ, 0 < δ ∧ ∃ Ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1), Continuous Ψ ∧
      HasCompactSupport Ψ ∧ (∀ y ∈ thickening δ K, Ψ y = 0) ∧
      ∀ x ∈ K, cliffordCoordinates f x = ∫ y, 𝕄 (cliffordCoordinates (fundamentalSolution (n + 1)) (x - y)) (Ψ y) := by
  -- a cutoff, `1` near `K`, supported in `U`
  obtain ⟨δ, hδ, hVU, φ, hφc, hφcpt, hφU, -, hφK⟩ := exists_contDiff_cutoff hK hU hKU
  have hKth : K ⊆ thickening δ K := self_subset_thickening (by positivity) K
  -- `h = φ f`, of class `C¹` with compact support
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h = fun y => φ y • f y := ⟨_, rfl⟩
  have hhcoord : cliffordCoordinates h = fun y => φ y • cliffordCoordinates f y := by
    funext y; rw [hhdef, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  have hhc : ContDiff ℝ 1 (cliffordCoordinates h) := by
    rw [hhdef]; exact contDiff_cliffordCoordinates_smul_of_tsupport_subset hφc hU hφU hf
  have hhs : HasCompactSupport h := hhdef ▸ hasCompactSupport_smul_of_hasCompactSupport hφcpt _
  have hhK : ∀ x ∈ K, h x = f x := fun x hx => by
    rw [hhdef]; simp only; rw [hφK x (hKth hx), one_smul]
  -- its Dirac derivative in coordinates
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ψ = cliffordCoordinates (smoothDirac h) := ⟨_, rfl⟩
  have hΨeq : Ψ = fun y => ∑ i, 𝕄 (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)))
      (fderiv ℝ (cliffordCoordinates h) y (standardBasisVector i)) := by
    rw [hΨdef]
    funext y
    simp only [smoothDirac, cliffordCoordinates_apply, map_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← cliffordMulCoord_apply, ← cliffordCoordinates_apply (smoothPartial i h),
      cliffordCoordinates_smoothPartial_apply i h y (hhc.differentiable one_ne_zero y)]
  have hΨc : Continuous Ψ := by
    rw [hΨeq]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.clm_apply ((hhc.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hΨ0 : ∀ y, y ∉ tsupport φ → Ψ y = 0 := fun y hy => by
    have hev : cliffordCoordinates h =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hhcoord]; simp only [hz, Pi.zero_apply, zero_smul]
    rw [hΨeq]
    simp only [hev.fderiv_eq]
    simp
  have hΨK : ∀ y ∈ thickening δ K, Ψ y = 0 := fun y hy => by
    rw [hΨdef, cliffordCoordinates_apply]
    have hev : h =ᶠ[𝓝 y] f := by
      filter_upwards [isOpen_thickening.mem_nhds hy] with z hz
      rw [hhdef]; simp only; rw [hφK z hz, one_smul]
    rw [smoothDirac_congr_of_eventuallyEq hev,
      hD (hVU hy), Pi.zero_apply, map_zero]
  refine ⟨δ, by positivity, Ψ, hΨc, ?_, hΨK, fun x hx => ?_⟩
  · exact hφcpt.mono' fun y hy => by_contra fun hy' => hy (hΨ0 y hy')
  · rw [cliffordCoordinates_apply, ← hhK x hx, ← cliffordCoordinates_apply,
      cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac hhc.contDiffOn hhs x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hΨdef]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]

/-- **The annihilator of the functions monogenic near a compact set** [BDS82, 18.3, Lemma, p. 151], sufficiency, for a
continuous density: if `g` is continuous with support in the compact `K` and `∫ g(x) E(a − x) dx = 0` for every `a ∉ K`,
then `∫ g f = 0` for every `f` monogenic of class `C¹` on an open `U ⊇ K`. With a cutoff `φ`, `1` near `K` and
supported in `U`, `φ f = E ⋆ D(φ f)` (`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac`), and
`D(φ f)` vanishes near `K`; Fubini. -/
theorem integral_mul_eq_zero_of_integral_mul_fundamentalSolution_eq_zero {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : Continuous (cliffordCoordinates g)) (hgK : tsupport g ⊆ K)
    (hE : ∀ a ∉ K, ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a - x)) x = 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) :
    ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0 := by
  obtain ⟨δ, hδ, Ψ, hΨc, hΨs, hΨK, hrepK⟩ :=
    exists_cliffordCoordinates_eq_integral_fundamentalSolution_of_compact hK hU hKU hf hD
  have hKth : K ⊆ thickening δ K := self_subset_thickening hδ K
  have hΨ0 : ∀ y, y ∉ tsupport Ψ → Ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  -- the kernel
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkm : Measurable Ek := hEkdef ▸ measurable_cliffordCoordinates_fundamentalSolution
  have hEkli : LocallyIntegrable Ek := hEkdef ▸ locallyIntegrable_cliffordCoordinates_fundamentalSolution
  have hEkodd : ∀ z, Ek (-z) = -Ek z := hEkdef ▸ cliffordCoordinates_fundamentalSolution_neg
  -- bounds
  have hgs : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgK
  obtain ⟨CΨ₀, hCΨ₀⟩ := hΨs.isCompact.exists_bound_of_continuousOn hΨc.continuousOn
  obtain ⟨CΨ, hCΨdef⟩ : ∃ C, C = max CΨ₀ 0 := ⟨_, rfl⟩
  have hCΨ : ∀ y, ‖Ψ y‖ ≤ CΨ := fun y => by
    rw [hCΨdef]
    by_cases hy : y ∈ tsupport Ψ
    · exact (hCΨ₀ y hy).trans (le_max_left _ _)
    · rw [hΨ0 y hy, norm_zero]; exact le_max_right _ _
  obtain ⟨Cg₀, hCg₀⟩ := hgs.isCompact.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨Cg, hCgdef⟩ : ∃ C, C = max Cg₀ 0 := ⟨_, rfl⟩
  have hgnorm : ∀ x, x ∉ tsupport g → cliffordCoordinates g x = 0 := fun x hx => by
    rw [cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hx, map_zero]
  have hCg : ∀ x, ‖cliffordCoordinates g x‖ ≤ Cg := fun x => by
    rw [hCgdef]
    by_cases hx : x ∈ tsupport g
    · exact (hCg₀ x hx).trans (le_max_left _ _)
    · rw [hgnorm x hx, norm_zero]; exact le_max_right _ _
  have hCΨ0 : 0 ≤ CΨ := hCΨdef ▸ le_max_right _ _
  have hCg0 : 0 ≤ Cg := hCgdef ▸ le_max_right _ _
  obtain ⟨MK, hMK⟩ := hΨs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  obtain ⟨ML, hML⟩ := hgs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  have hnormneg : ∀ z : EuclideanPoint (n + 1), euclideanNorm (-z) = euclideanNorm z := fun z => by
    simp [euclideanNorm, euclideanNormSq]
  have hM : ∀ x ∈ tsupport g, ∀ y ∈ tsupport Ψ, euclideanNorm (x - y - 0) ≤ ML + MK := fun x hx y hy => by
    rw [sub_zero, sub_eq_add_neg]
    refine (euclideanNorm_add_le' x (-y)).trans ?_
    rw [hnormneg]
    have h1 := hML x hx
    have h2 := hMK y hy
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg _)] at h1 h2
    linarith
  -- the dominating function
  obtain ⟨Dm, hDmdef⟩ : ∃ Dm : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ,
      Dm = fun p => (tsupport Ψ).indicator (fun _ => (1 : ℝ)) p.2 *
        (euclideanClosedBall 0 (ML + MK)).indicator (fun z => ‖Ek z‖) (p.1 - p.2) := ⟨_, rfl⟩
  have hDm : Integrable Dm (volume.prod volume) := by
    have hK1 : Integrable ((tsupport Ψ).indicator fun _ : EuclideanPoint (n + 1) => (1 : ℝ)) :=
      (integrableOn_const (hΨs.isCompact.measure_lt_top.ne)).integrable_indicator
        (isClosed_tsupport Ψ).measurableSet
    have hB : Integrable ((euclideanClosedBall (0 : EuclideanPoint (n + 1)) (ML + MK)).indicator
        fun z => ‖Ek z‖) :=
      (show IntegrableOn (fun z => ‖Ek z‖) (euclideanClosedBall 0 (ML + MK)) volume from
        (hEkli.integrableOn_isCompact (isCompact_euclideanClosedBall 0 (ML + MK))).norm).integrable_indicator
        (isCompact_euclideanClosedBall 0 (ML + MK)).isClosed.measurableSet
    rw [hDmdef]
    exact hK1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hB
  have hDm0 : ∀ p, 0 ≤ Dm p := fun p => by
    rw [hDmdef]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  have hDmval : ∀ x ∈ tsupport g, ∀ y ∈ tsupport Ψ, Dm (x, y) = ‖Ek (x - y)‖ := fun x hx y hy => by
    rw [hDmdef]
    simp only
    rw [indicator_of_mem hy (fun _ => (1 : ℝ)), one_mul]
    exact indicator_of_mem (show x - y ∈ euclideanClosedBall (0 : EuclideanPoint (n + 1)) (ML + MK) from hM x hx y hy)
      (fun z => ‖Ek z‖)
  have hassoc : ∀ a b c, 𝕄 (𝕄 a b) c = 𝕄 a (𝕄 b c) := fun a b c => by
    rw [← (𝔈).apply_symm_apply a, ← (𝔈).apply_symm_apply b, ← (𝔈).apply_symm_apply c]
    simp only [cliffordMulCoord_apply, mul_assoc]
  have hmeas2 : ∀ {A B : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)},
      AEStronglyMeasurable A (volume.prod volume) → AEStronglyMeasurable B (volume.prod volume) →
      AEStronglyMeasurable (fun p => 𝕄 (A p) (B p)) (volume.prod volume) := fun hA hB =>
    (𝕄).aestronglyMeasurable_comp₂ hA hB
  have hΨm : AEStronglyMeasurable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => Ψ p.2)
      (volume.prod volume) := (hΨc.comp continuous_snd).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      cliffordCoordinates g p.1) (volume.prod volume) := (hg.comp continuous_fst).aestronglyMeasurable
  have hEm : AEStronglyMeasurable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => Ek (p.1 - p.2))
      (volume.prod volume) := (hEkm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hM0 : 0 ≤ ‖𝕄‖ := (𝕄).opNorm_nonneg
  have hb : ∀ a b : EuclideanCliffordCoordinates (n + 1), ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b =>
    (𝕄).le_opNorm₂ a b
  have hF : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      𝕄 (𝕄 (cliffordCoordinates g p.1) (Ek (p.1 - p.2))) (Ψ p.2)) (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * ‖𝕄‖ * Cg * CΨ)).mono' (hmeas2 (hmeas2 hgm hEm) hΨm)
      (Eventually.of_forall fun p => ?_)
    obtain ⟨x, y⟩ := p
    dsimp only
    by_cases hy : y ∈ tsupport Ψ
    · by_cases hx : x ∈ tsupport g
      · rw [hDmval x hx y hy]
        calc ‖𝕄 (𝕄 (cliffordCoordinates g x) (Ek (x - y))) (Ψ y)‖
            ≤ ‖𝕄‖ * (‖𝕄‖ * ‖cliffordCoordinates g x‖ * ‖Ek (x - y)‖) * ‖Ψ y‖ :=
              (hb _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ _) hM0) (norm_nonneg _))
          _ ≤ ‖𝕄‖ * (‖𝕄‖ * Cg * ‖Ek (x - y)‖) * CΨ := by
              gcongr
              · exact hCg x
              · exact hCΨ y
          _ = ‖𝕄‖ * ‖𝕄‖ * Cg * CΨ * ‖Ek (x - y)‖ := by ring
      · rw [hgnorm x hx, map_zero, zero_apply, map_zero, zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hCg0) hCΨ0) (hDm0 _)
    · rw [hΨ0 y hy, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hCg0) hCΨ0) (hDm0 _)
  have hG : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      (tsupport g).indicator (fun _ => (1 : ℝ)) p.1 • 𝕄 (Ek (p.1 - p.2)) (Ψ p.2)) (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * CΨ)).mono' ((((measurable_const (a := (1 : ℝ))).indicator
      (isClosed_tsupport g).measurableSet).comp measurable_fst).aestronglyMeasurable.smul (hmeas2 hEm hΨm))
      (Eventually.of_forall fun p => ?_)
    obtain ⟨x, y⟩ := p
    dsimp only
    by_cases hx : x ∈ tsupport g
    · rw [indicator_of_mem hx (fun _ => (1 : ℝ)), one_smul]
      by_cases hy : y ∈ tsupport Ψ
      · rw [hDmval x hx y hy]
        calc ‖𝕄 (Ek (x - y)) (Ψ y)‖ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖Ψ y‖ := hb _ _
          _ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * CΨ := by gcongr; exact hCΨ y
          _ = ‖𝕄‖ * CΨ * ‖Ek (x - y)‖ := by ring
      · rw [hΨ0 y hy, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hM0 hCΨ0) (hDm0 _)
    · rw [indicator_of_notMem hx (fun _ => (1 : ℝ)), zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 hCΨ0) (hDm0 _)
  have hH : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      (tsupport Ψ).indicator (fun _ => (1 : ℝ)) p.2 • 𝕄 (cliffordCoordinates g p.1) (Ek (p.1 - p.2)))
      (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * Cg)).mono' ((((measurable_const (a := (1 : ℝ))).indicator
      (isClosed_tsupport Ψ).measurableSet).comp measurable_snd).aestronglyMeasurable.smul (hmeas2 hgm hEm))
      (Eventually.of_forall fun p => ?_)
    obtain ⟨x, y⟩ := p
    dsimp only
    by_cases hy : y ∈ tsupport Ψ
    · rw [indicator_of_mem hy (fun _ => (1 : ℝ)), one_smul]
      by_cases hx : x ∈ tsupport g
      · rw [hDmval x hx y hy]
        calc ‖𝕄 (cliffordCoordinates g x) (Ek (x - y))‖
            ≤ ‖𝕄‖ * ‖cliffordCoordinates g x‖ * ‖Ek (x - y)‖ := hb _ _
          _ ≤ ‖𝕄‖ * Cg * ‖Ek (x - y)‖ := by gcongr; exact hCg x
      · rw [hgnorm x hx, map_zero, zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg hM0 hCg0) (hDm0 _)
    · rw [indicator_of_notMem hy (fun _ => (1 : ℝ)), zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 hCg0) (hDm0 _)
  calc ∫ x, cliffordCoordinates (fun x => g x * f x) x
      = ∫ x, ∫ y, 𝕄 (𝕄 (cliffordCoordinates g x) (Ek (x - y))) (Ψ y) := by
        refine integral_congr_ae (hG.prod_right_ae.mono fun x hx => ?_)
        dsimp only
        by_cases hxL : x ∈ tsupport g
        · have hint : Integrable fun y => 𝕄 (Ek (x - y)) (Ψ y) :=
            hx.congr (Eventually.of_forall fun y => by
              simp only [indicator_of_mem hxL (fun _ => (1 : ℝ)), one_smul])
          rw [cliffordCoordinates_apply, ← cliffordMulCoord_apply, ← cliffordCoordinates_apply,
            ← cliffordCoordinates_apply, hrepK x (hgK hxL), ← hEkdef,
            ← (𝕄 (cliffordCoordinates g x)).integral_comp_comm hint]
          simp only [hassoc]
        · rw [cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hxL, zero_mul, map_zero, hgnorm x hxL]
          simp
    _ = ∫ y, ∫ x, 𝕄 (𝕄 (cliffordCoordinates g x) (Ek (x - y))) (Ψ y) :=
        integral_integral_swap (f := fun x y => 𝕄 (𝕄 (cliffordCoordinates g x) (Ek (x - y))) (Ψ y)) hF
    _ = 0 := by
        refine integral_eq_zero_of_ae (hH.prod_left_ae.mono fun y hyint => ?_)
        dsimp only
        by_cases hyK : y ∈ thickening δ K
        · simp [hΨK y hyK]
        · by_cases hyΨ : y ∈ tsupport Ψ
          · have hint : Integrable fun x => 𝕄 (cliffordCoordinates g x) (Ek (x - y)) :=
              hyint.congr (Eventually.of_forall fun x => by
                simp only [indicator_of_mem hyΨ (fun _ => (1 : ℝ)), one_smul])
            have hneg : ∫ x, 𝕄 (cliffordCoordinates g x) (Ek (x - y)) =
                -∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (y - x)) x := by
              rw [← integral_neg]
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [show x - y = -(y - x) by abel, hEkodd, map_neg, hEkdef]
              simp only [cliffordCoordinates_apply]
              rw [cliffordMulCoord_apply]
            rw [show (fun x => 𝕄 (𝕄 (cliffordCoordinates g x) (Ek (x - y))) (Ψ y)) =
                fun x => ((𝕄).flip (Ψ y)) (𝕄 (cliffordCoordinates g x) (Ek (x - y))) from rfl,
              ((𝕄).flip (Ψ y)).integral_comp_comm hint, hneg, hE y (fun h' => hyK (hKth h')), neg_zero, map_zero]
            rfl
          · simp [hΨ0 y hyΨ]

/-- **The annihilator of the functions monogenic near a compact set** [BDS82, 18.3, Lemma, p. 151], for a continuous
density `g` supported in the compact `K`: `∫ g f = 0` for every `f` monogenic of class `C¹` near `K` iff
`∫ g(x) E(a − x) dx = 0` for every `a ∉ K`, i.e. `g ⋆ E = 0` off `K`. -/
theorem integral_mul_eq_zero_iff_integral_mul_fundamentalSolution_eq_zero {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : Continuous (cliffordCoordinates g)) (hgK : tsupport g ⊆ K) :
    (∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (U : Set (EuclideanPoint (n + 1))),
      IsOpen U → K ⊆ U → CliffordContDiffOn 1 f U → EqOn (smoothDirac f) 0 U →
        ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0) ↔
      ∀ a ∉ K, ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a - x)) x = 0 := by
  refine ⟨fun h a ha => ?_, fun hE f U hU hKU hf hD =>
    integral_mul_eq_zero_of_integral_mul_fundamentalSolution_eq_zero hK hg hgK hE hU hKU hf hD⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hEa : (fun x => fundamentalSolution (n + 1) (a - x)) =
      fun x => cauchyKernel (n + 1) (x - a) * (σ⁻¹ • (1 : EuclideanCliffordAlgebra (n + 1))) := by
    funext x
    rw [fundamentalSolution, ← neg_sub x a, cauchyKernel_neg, smul_neg, neg_smul, neg_neg, mul_smul_comm, mul_one,
      hσdef]
  exact h _ {a}ᶜ isOpen_compl_singleton (fun x hx h' => ha (h' ▸ hx))
    (hEa ▸ cliffordContDiffOn_cauchyKernel_sub_mul a _) (hEa ▸ smoothDirac_cauchyKernel_sub_mul a _)

/-- **Riemann sums of a Cauchy integral**: for `Ψ` continuous with compact support, vanishing on the `δ`-thickening of a
compact `K`, `x ↦ ∫ E(x − y) Ψ(y) dy` is, uniformly on `K`, within `ε` of a finite sum `∑ₖ E(x − aₖ) cₖ` with all
`aₖ ∉ K`, all in the support of `Ψ`: the integrand is uniformly continuous on `supp Ψ × K`. -/
theorem exists_sum_fundamentalSolution_mul_approx_of_integral {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) {Ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)} (hΨc : Continuous Ψ)
    (hΨs : HasCompactSupport Ψ) (hΨK : ∀ y ∈ thickening δ K, Ψ y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : ℕ → EuclideanPoint (n + 1)) (c : ℕ → EuclideanCliffordAlgebra (n + 1)),
      (∀ k < N, a k ∉ K) ∧ (∀ k < N, a k ∈ tsupport Ψ) ∧
      ∀ x ∈ K, ‖(∫ y, 𝕄 (cliffordCoordinates (fundamentalSolution (n + 1)) (x - y)) (Ψ y)) -
        𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (x - a k) * c k)‖ < ε := by
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = tsupport Ψ := ⟨_, rfl⟩
  have hS : IsCompact S := hSdef ▸ hΨs.isCompact
  have hSK : ∀ y ∈ S, y ∉ thickening δ K := fun y hy hy' => by
    rw [hSdef] at hy
    have : tsupport Ψ ⊆ (thickening δ K)ᶜ :=
      closure_minimal (fun z hz hz' => hz (hΨK z hz')) isOpen_thickening.isClosed_compl
    exact this hy hy'
  have hKth : K ⊆ thickening δ K := self_subset_thickening hδ K
  -- the integrand, continuous on `S × K`
  have hEkc : ∀ z ≠ 0, ContinuousAt Ek z := fun z hz => by
    rw [hEkdef]
    have : cliffordCoordinates (fundamentalSolution (n + 1)) =
        fun z => (-((sphereMeasure (n + 1)).real univ)⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) z := by
      funext z; simp [cliffordCoordinates_apply, fundamentalSolution]
    rw [this]
    exact ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).continuousAt).const_smul
      (-((sphereMeasure (n + 1)).real univ)⁻¹ : ℝ)
  obtain ⟨F, hFdef⟩ : ∃ F : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      F = fun p => 𝕄 (Ek (p.2 - p.1)) (Ψ p.1) := ⟨_, rfl⟩
  have hFc : ContinuousOn F (S ×ˢ K) := fun p hp => by
    have hne : p.2 - p.1 ≠ 0 := fun h0 => hSK p.1 hp.1 (hKth (by rw [← sub_eq_zero.1 h0]; exact hp.2))
    rw [hFdef]
    exact (((𝕄).continuous.continuousAt.comp ((hEkc _ hne).comp
      (f := fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => q.2 - q.1)
      (continuous_snd.sub continuous_fst).continuousAt)).clm_apply
      (hΨc.comp continuous_fst).continuousAt).continuousWithinAt
  obtain ⟨σS, hσSdef⟩ : ∃ v, v = volume.real S := ⟨_, rfl⟩
  have hσS0 : 0 ≤ σS := hσSdef ▸ measureReal_nonneg
  obtain ⟨ε', hε'def⟩ : ∃ e, e = ε / (2 * (σS + 1)) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; positivity
  obtain ⟨η, hη, hηF⟩ := Metric.uniformContinuousOn_iff.1
    ((hS.prod hK).uniformContinuousOn_of_continuous hFc) ε' hε'
  -- a finite cover of `S` by balls of radius `η`, made disjoint
  obtain ⟨t, htS, htcov⟩ := hS.elim_nhds_subcover (fun y => ball y η) (fun y _ => ball_mem_nhds y hη)
  obtain ⟨l, hldef⟩ : ∃ l : List (EuclideanPoint (n + 1)), l = t.toList := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℕ → EuclideanPoint (n + 1), y = fun k => l.getD k 0 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → Set (EuclideanPoint (n + 1)),
      B = fun k => if k < l.length then S ∩ ball (y k) η else ∅ := ⟨_, rfl⟩
  have hyS : ∀ k < l.length, y k ∈ S := fun k hk => by
    rw [hydef]
    simp only [List.getD_eq_getElem _ _ hk]
    exact htS _ (by rw [← Finset.mem_toList, ← hldef]; exact List.getElem_mem hk)
  have hBm : ∀ k, MeasurableSet (B k) := fun k => by
    rw [hBdef]; simp only
    split_ifs
    · exact hS.isClosed.measurableSet.inter measurableSet_ball
    · exact MeasurableSet.empty
  have hBU : ⋃ k, B k = S := by
    apply Subset.antisymm
    · refine iUnion_subset fun k => ?_
      rw [hBdef]; simp only
      split_ifs
      · exact inter_subset_left
      · exact empty_subset _
    · intro z hz
      obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.1 (htcov hz)
      have hwl : w ∈ l := by rw [hldef]; exact Finset.mem_toList.2 hwt
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwl
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [hBdef]; simp only [hk, ↓reduceIte]
      refine ⟨hz, ?_⟩
      rw [hydef]; simp only [List.getD_eq_getElem _ _ hk]
      exact hzw
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → Set (EuclideanPoint (n + 1)), A = disjointed B := ⟨_, rfl⟩
  have hAm : ∀ k, MeasurableSet (A k) := fun k => hAdef ▸ MeasurableSet.disjointed hBm k
  have hAd : Pairwise (Function.onFun Disjoint A) := hAdef ▸ disjoint_disjointed B
  have hAU : ⋃ k, A k = S := by rw [hAdef, iUnion_disjointed, hBU]
  have hAB : ∀ k, A k ⊆ B k := fun k => hAdef ▸ disjointed_subset B k
  have hAN : ∀ k, l.length ≤ k → A k = ∅ := fun k hk => by
    refine subset_empty_iff.1 ((hAB k).trans ?_)
    rw [hBdef]; simp only [not_lt.2 hk, ↓reduceIte, subset_refl]
  have hAS : ∀ k, A k ⊆ S := fun k => (hAB k).trans (by
    rw [hBdef]; simp only; split_ifs
    · exact inter_subset_left
    · exact empty_subset _)
  have hAfin : ∀ k, volume (A k) ≠ ⊤ := fun k =>
    ((measure_mono (hAS k)).trans_lt hS.measure_lt_top).ne
  refine ⟨l.length, y, fun k => (𝔈).symm (volume.real (A k) • Ψ (y k)),
    fun k hk h' => hSK _ (hyS k hk) (hKth h'), fun k hk => hSdef ▸ hyS k hk, fun x hx => ?_⟩
  -- the integral as a sum over the pieces
  have hFx : ContinuousOn (fun z => F (z, x)) S :=
    hFc.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, hx⟩
  have hint : IntegrableOn (fun z => F (z, x)) S := hFx.integrableOn_compact hS
  have hfx : (∫ y, 𝕄 (Ek (x - y)) (Ψ y)) = ∑ k ∈ Finset.range l.length, ∫ z in A k, F (z, x) := by
    rw [show (fun z => 𝕄 (Ek (x - z)) (Ψ z)) = fun z => F (z, x) by rw [hFdef],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun z hz => by
        rw [hSdef] at hz; rw [hFdef]; simp only; rw [image_eq_zero_of_notMem_tsupport hz, map_zero],
      ← hAU, integral_iUnion hAm hAd (hAU ▸ hint)]
    rw [tsum_eq_sum (s := Finset.range l.length) fun k hk => by
      rw [hAN k (not_lt.1 (Finset.mem_range.not.1 hk)), Measure.restrict_empty, integral_zero_measure]]
  have happ : 𝔈 (∑ k ∈ Finset.range l.length, fundamentalSolution (n + 1) (x - y k) *
      (𝔈).symm (volume.real (A k) • Ψ (y k))) = ∑ k ∈ Finset.range l.length, volume.real (A k) • F (y k, x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply, map_smul, hFdef, ← cliffordCoordinates_apply, hEkdef]
  rw [← hEkdef, hfx, happ, ← Finset.sum_sub_distrib]
  -- each piece
  have hpiece : ∀ k ∈ Finset.range l.length,
      ‖(∫ z in A k, F (z, x)) - volume.real (A k) • F (y k, x)‖ ≤ ε' * volume.real (A k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← setIntegral_const, ← integral_sub (hint.mono_set (hAS k)) (integrableOn_const (hAfin k))]
    refine norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 (hAfin k)) fun z hz => ?_
    have hzB := hAB k hz
    rw [hBdef] at hzB
    simp only [hk, ↓reduceIte] at hzB
    rw [← dist_eq_norm]
    refine (hηF (z, x) ⟨hzB.1, hx⟩ (y k, x) ⟨hyS k hk, hx⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hzB.2
  have hsum : ∑ k ∈ Finset.range l.length, volume.real (A k) ≤ σS := by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij => hAd hij) (fun k _ => hAm k) (fun k _ => hAfin k), hσSdef]
    exact measureReal_mono (iUnion₂_subset fun k _ => hAS k) hS.measure_lt_top.ne
  calc ‖∑ k ∈ Finset.range l.length, ((∫ z in A k, F (z, x)) - volume.real (A k) • F (y k, x))‖
      ≤ ∑ k ∈ Finset.range l.length, ε' * volume.real (A k) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hpiece)
    _ = ε' * ∑ k ∈ Finset.range l.length, volume.real (A k) := by rw [Finset.mul_sum]
    _ ≤ ε' * σS := mul_le_mul_of_nonneg_left hsum hε'.le
    _ < ε := by
        rw [hε'def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Approximation by Cauchy kernels** (the first step of Runge's theorem [BDS82, 18.1, (ii), p. 150]): a function
monogenic of class `C¹` near a compact `K` is, uniformly on `K`, within `ε` of a finite sum `∑ₖ E(x − aₖ) cₖ` with all
`aₖ ∉ K`. The function is a Cauchy integral over a shell (`exists_cliffordCoordinates_eq_integral_fundamentalSolution_of_compact`),
and its Riemann sums converge uniformly on `K`. -/
theorem exists_sum_fundamentalSolution_mul_approx {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : ℕ → EuclideanPoint (n + 1)) (c : ℕ → EuclideanCliffordAlgebra (n + 1)),
      (∀ k < N, a k ∉ K) ∧ ∀ x ∈ K, ‖cliffordCoordinates f x -
        𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (x - a k) * c k)‖ < ε := by
  obtain ⟨δ, hδ, Ψ, hΨc, hΨs, hΨK, hrepK⟩ :=
    exists_cliffordCoordinates_eq_integral_fundamentalSolution_of_compact hK hU hKU hf hD
  obtain ⟨N, a, c, haK, -, happ⟩ := exists_sum_fundamentalSolution_mul_approx_of_integral hK hδ hΨc hΨs hΨK hε
  exact ⟨N, a, c, haK, fun x hx => by rw [hrepK x hx]; exact happ x hx⟩

/-! ## The Teodorescu transform -/

/-- **The Teodorescu transform solves `D f = g`** [BDS82, 19.6, p. 164]: for `g` of class `C¹` with compact support,
`T g(x) = ∫ E(t) g(x − t) dt` is of class `C¹` and `D (T g) = g`. Tested against a smooth scalar `φ`: integration by
parts, `φ = (φ D) ⋆ E` (`cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution`) and Fubini give
`∫ φ D(T g) = ∫ φ g`. -/
theorem smoothDirac_teodorescu {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) (hgs : HasCompactSupport g) :
    CliffordContDiffOn 1 (fun x => (𝔈).symm
        (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t)) univ ∧
      ∀ x, smoothDirac (fun x => (𝔈).symm
        (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t)) x = g x := by
  -- the kernel
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkm : Measurable Ek := hEkdef ▸ measurable_cliffordCoordinates_fundamentalSolution
  have hEkli : LocallyIntegrable Ek := hEkdef ▸ locallyIntegrable_cliffordCoordinates_fundamentalSolution
  have hEkodd : ∀ z, Ek (-z) = -Ek z := hEkdef ▸ cliffordCoordinates_fundamentalSolution_neg
  -- `T g` as a convolution
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates g := ⟨_, rfl⟩
  have hGc : ContDiff ℝ 1 G := by rw [hGdef]; exact contDiffOn_univ.1 hg
  have hGs : HasCompactSupport G := by
    rw [hGdef]
    exact hgs.mono fun x hx => by
      simp only [Function.mem_support, cliffordCoordinates_apply] at hx ⊢
      exact fun h => hx (by rw [h, map_zero])
  have hT : (fun x => ∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t) =
      Ek ⋆[𝕄, volume] G := by
    funext x
    rw [convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    rw [hEkdef, hGdef]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  have hUc : ContDiff ℝ 1 (Ek ⋆[𝕄, volume] G) := hGs.contDiff_convolution_right 𝕄 hEkli hGc
  obtain ⟨u, hudef⟩ : ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      u = fun x => (𝔈).symm (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t) :=
    ⟨_, rfl⟩
  rw [← hudef]
  have hucoord : cliffordCoordinates u = Ek ⋆[𝕄, volume] G := by
    funext x; rw [hudef, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply, ← hT]
  have huc : CliffordContDiffOn 1 u univ := by
    unfold CliffordContDiffOn; rw [hucoord]; exact hUc.contDiffOn
  refine ⟨huc, ?_⟩
  -- `D u` in coordinates
  obtain ⟨U, hUdef⟩ : ∃ U, U = Ek ⋆[𝕄, volume] G := ⟨_, rfl⟩
  rw [← hUdef] at hucoord hUc
  obtain ⟨c, hcdef⟩ : ∃ c : Fin (n + 1) → EuclideanCliffordCoordinates (n + 1),
      c = fun i => 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)) := ⟨_, rfl⟩
  have hDu : cliffordCoordinates (smoothDirac u) = fun x => ∑ i, 𝕄 (c i) (fderiv ℝ U x (standardBasisVector i)) := by
    funext x
    simp only [smoothDirac, cliffordCoordinates_apply, map_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← cliffordMulCoord_apply, ← cliffordCoordinates_apply (smoothPartial i u),
      cliffordCoordinates_smoothPartial_apply i u x (by rw [hucoord]; exact hUc.differentiable one_ne_zero x),
      hucoord, hcdef]
  have hDuc : Continuous (cliffordCoordinates (smoothDirac u)) := by
    rw [hDu]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.clm_apply ((hUc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  -- it suffices to test against smooth scalar functions
  suffices hint : ∀ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • (cliffordCoordinates (smoothDirac u) x - G x) = 0 by
    have hc : Continuous fun x => cliffordCoordinates (smoothDirac u) x - G x := hDuc.sub hGc.continuous
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable hint
    have heq : (fun x => cliffordCoordinates (smoothDirac u) x - G x) = 0 :=
      (Continuous.ae_eq_iff_eq volume hc continuous_const).1 (hae.mono fun x hx => by exact hx)
    intro x
    apply (𝔈).injective
    have := congrFun heq x
    rw [Pi.zero_apply, sub_eq_zero, hGdef, cliffordCoordinates_apply, cliffordCoordinates_apply] at this
    exact this
  intro φ hφ hφs
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_cast)
  -- the right Dirac derivative of `φ` in coordinates
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ψ = fun x => ∑ i, fderiv ℝ φ x (standardBasisVector i) • c i := ⟨_, rfl⟩
  have hΨc : Continuous Ψ := by
    rw [hΨdef]
    exact continuous_finsetSum _ fun i _ =>
      ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul continuous_const
  have hΨs : HasCompactSupport Ψ := by
    rw [hΨdef]
    exact (hφs.fderiv (𝕜 := ℝ)).mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      intro h; apply hx; simp [h]
  -- `∫ φ D u = −∫ (φ D) u`
  have hint1 : ∀ i, Integrable fun x => φ x • fderiv ℝ U x (standardBasisVector i) := fun i =>
    (hφ1.continuous.smul ((hUc.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hφs.smul_right)
  have hint2 : ∀ i, Integrable fun x => fderiv ℝ φ x (standardBasisVector i) • U x := fun i =>
    (((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul hUc.continuous).integrable_of_hasCompactSupport
      ((hφs.fderiv_apply (𝕜 := ℝ) (standardBasisVector i)).smul_right)
  have hint3 : Integrable fun x => φ x • U x :=
    (hφ1.continuous.smul hUc.continuous).integrable_of_hasCompactSupport hφs.smul_right
  have hibp : ∀ i, ∫ x, φ x • fderiv ℝ U x (standardBasisVector i) =
      -∫ x, fderiv ℝ φ x (standardBasisVector i) • U x := fun i =>
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (hint2 i) (hint1 i) hint3
      (fun x _ => hφ1.differentiable one_ne_zero x) (fun x _ => hUc.differentiable one_ne_zero x)
  have hlhs : ∫ x, φ x • cliffordCoordinates (smoothDirac u) x = -∫ x, 𝕄 (Ψ x) (U x) := by
    rw [hDu]
    simp only [Finset.smul_sum]
    simp_rw [show ∀ x i, φ x • 𝕄 (c i) (fderiv ℝ U x (standardBasisVector i)) =
      𝕄 (c i) (φ x • fderiv ℝ U x (standardBasisVector i)) from fun x i => (map_smul _ _ _).symm]
    rw [integral_finsetSum _ fun i _ => ((𝕄 (c i)).integrable_comp (hint1 i))]
    simp only [(𝕄 _).integral_comp_comm (hint1 _), hibp, map_neg, Finset.sum_neg_distrib]
    congr 1
    rw [hΨdef]
    simp only [map_sum, map_smul, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply]
    simp_rw [show ∀ x i, fderiv ℝ φ x (standardBasisVector i) • 𝕄 (c i) (U x) =
      𝕄 (c i) (fderiv ℝ φ x (standardBasisVector i) • U x) from fun x i => (map_smul _ _ _).symm]
    rw [integral_finsetSum _ fun i _ => ((𝕄 (c i)).integrable_comp (hint2 i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(𝕄 (c i)).integral_comp_comm (hint2 i)]
  -- `φ = (φ D) ⋆ E`
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      Φ = fun y => φ y • (1 : EuclideanCliffordAlgebra (n + 1)) := ⟨_, rfl⟩
  have hΦcoord : cliffordCoordinates Φ = fun y => φ y • 𝔈 1 := by
    funext y; rw [hΦdef, cliffordCoordinates_apply, map_smul]
  have hΦc : ContDiff ℝ 1 (cliffordCoordinates Φ) := by rw [hΦcoord]; exact hφ1.smul contDiff_const
  have hΦs : HasCompactSupport Φ := hφs.mono fun y hy => by
    simp only [Function.mem_support, hΦdef] at hy ⊢
    exact fun h => hy (by rw [h, zero_smul])
  have hΨR : ∀ x, cliffordCoordinates (smoothRightDirac Φ) x = Ψ x := fun x => by
    simp only [smoothRightDirac, cliffordCoordinates_apply, map_sum]
    rw [hΨdef]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← cliffordMulCoord_apply, ← cliffordCoordinates_apply (smoothPartial i Φ),
      cliffordCoordinates_smoothPartial_apply i Φ x (hΦc.differentiable one_ne_zero x), hΦcoord,
      fderiv_smul_const (hφ1.differentiable one_ne_zero x), ContinuousLinearMap.smulRight_apply, map_smul,
      FunLike.coe_smul, Pi.smul_apply, cliffordMulCoord_apply, one_mul, hcdef]
  have hrepΦ : ∀ y, φ y • 𝔈 1 = ∫ x, 𝕄 (Ψ x) (Ek (y - x)) := fun y => by
    have := cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution hΦc.contDiffOn hΦs y
    rw [hΦcoord] at this
    rw [show φ y • 𝔈 1 = _ from this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← hΨR, hEkdef]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  -- bounds
  obtain ⟨CΨ₀, hCΨ₀⟩ := hΨs.isCompact.exists_bound_of_continuousOn hΨc.continuousOn
  obtain ⟨CΨ, hCΨdef⟩ : ∃ C, C = max CΨ₀ 0 := ⟨_, rfl⟩
  have hΨ0 : ∀ x, x ∉ tsupport Ψ → Ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hG0 : ∀ y, y ∉ tsupport G → G y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hCΨ : ∀ x, ‖Ψ x‖ ≤ CΨ := fun x => by
    rw [hCΨdef]
    by_cases hx : x ∈ tsupport Ψ
    · exact (hCΨ₀ x hx).trans (le_max_left _ _)
    · rw [hΨ0 x hx, norm_zero]; exact le_max_right _ _
  obtain ⟨CG₀, hCG₀⟩ := hGs.isCompact.exists_bound_of_continuousOn hGc.continuous.continuousOn
  obtain ⟨CG, hCGdef⟩ : ∃ C, C = max CG₀ 0 := ⟨_, rfl⟩
  have hCG : ∀ y, ‖G y‖ ≤ CG := fun y => by
    rw [hCGdef]
    by_cases hy : y ∈ tsupport G
    · exact (hCG₀ y hy).trans (le_max_left _ _)
    · rw [hG0 y hy, norm_zero]; exact le_max_right _ _
  have hCΨ0 : 0 ≤ CΨ := hCΨdef ▸ le_max_right _ _
  have hCG0 : 0 ≤ CG := hCGdef ▸ le_max_right _ _
  obtain ⟨MΨ, hMΨ⟩ := hΨs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  obtain ⟨MG, hMG⟩ := hGs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  have hnormneg : ∀ z : EuclideanPoint (n + 1), euclideanNorm (-z) = euclideanNorm z := fun z => by
    simp [euclideanNorm, euclideanNormSq]
  have hM : ∀ y ∈ tsupport G, ∀ x ∈ tsupport Ψ, euclideanNorm (y - x - 0) ≤ MG + MΨ := fun y hy x hx => by
    rw [sub_zero, sub_eq_add_neg]
    refine (euclideanNorm_add_le' y (-x)).trans ?_
    rw [hnormneg]
    have h1 := hMG y hy
    have h2 := hMΨ x hx
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg _)] at h1 h2
    linarith
  have hEkn : ∀ z, ‖Ek (-z)‖ = ‖Ek z‖ := fun z => by rw [hEkodd, norm_neg]
  -- the dominating function, on `(y, x)`
  obtain ⟨Dm, hDmdef⟩ : ∃ Dm : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ,
      Dm = fun p => (tsupport Ψ).indicator (fun _ => (1 : ℝ)) p.2 *
        (euclideanClosedBall 0 (MG + MΨ)).indicator (fun z => ‖Ek z‖) (p.1 - p.2) := ⟨_, rfl⟩
  have hDm : Integrable Dm (volume.prod volume) := by
    have hK1 : Integrable ((tsupport Ψ).indicator fun _ : EuclideanPoint (n + 1) => (1 : ℝ)) :=
      (integrableOn_const (hΨs.isCompact.measure_lt_top.ne)).integrable_indicator
        (isClosed_tsupport Ψ).measurableSet
    have hB : Integrable ((euclideanClosedBall (0 : EuclideanPoint (n + 1)) (MG + MΨ)).indicator
        fun z => ‖Ek z‖) :=
      (show IntegrableOn (fun z => ‖Ek z‖) (euclideanClosedBall 0 (MG + MΨ)) volume from
        (hEkli.integrableOn_isCompact (isCompact_euclideanClosedBall 0 (MG + MΨ))).norm).integrable_indicator
        (isCompact_euclideanClosedBall 0 (MG + MΨ)).isClosed.measurableSet
    rw [hDmdef]
    exact hK1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hB
  have hDm0 : ∀ p, 0 ≤ Dm p := fun p => by
    rw [hDmdef]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  have hDmval : ∀ y ∈ tsupport G, ∀ x ∈ tsupport Ψ, Dm (y, x) = ‖Ek (x - y)‖ := fun y hy x hx => by
    rw [hDmdef]
    simp only
    rw [indicator_of_mem hx (fun _ => (1 : ℝ)), one_mul,
      indicator_of_mem (show y - x ∈ euclideanClosedBall (0 : EuclideanPoint (n + 1)) (MG + MΨ) from hM y hy x hx)
        (fun z => ‖Ek z‖), ← hEkn, neg_sub]
  have hassoc : ∀ a b c, 𝕄 (𝕄 a b) c = 𝕄 a (𝕄 b c) := fun a b c => by
    rw [← (𝔈).apply_symm_apply a, ← (𝔈).apply_symm_apply b, ← (𝔈).apply_symm_apply c]
    simp only [cliffordMulCoord_apply, mul_assoc]
  have hmeas2 : ∀ {A B : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)},
      AEStronglyMeasurable A (volume.prod volume) → AEStronglyMeasurable B (volume.prod volume) →
      AEStronglyMeasurable (fun p => 𝕄 (A p) (B p)) (volume.prod volume) := fun hA hB =>
    (𝕄).aestronglyMeasurable_comp₂ hA hB
  have hΨm : AEStronglyMeasurable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => Ψ p.2)
      (volume.prod volume) := (hΨc.comp continuous_snd).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => G p.1)
      (volume.prod volume) := (hGc.continuous.comp continuous_fst).aestronglyMeasurable
  have hEm : AEStronglyMeasurable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => Ek (p.2 - p.1))
      (volume.prod volume) := (hEkm.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
  have hM0 : 0 ≤ ‖𝕄‖ := (𝕄).opNorm_nonneg
  have hb : ∀ a b : EuclideanCliffordCoordinates (n + 1), ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b =>
    (𝕄).le_opNorm₂ a b
  have hF : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      𝕄 (𝕄 (Ψ p.2) (Ek (p.2 - p.1))) (G p.1)) (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * ‖𝕄‖ * CΨ * CG)).mono' (hmeas2 (hmeas2 hΨm hEm) hGm)
      (Eventually.of_forall fun p => ?_)
    obtain ⟨y, x⟩ := p
    dsimp only
    by_cases hx : x ∈ tsupport Ψ
    · by_cases hy : y ∈ tsupport G
      · rw [hDmval y hy x hx]
        calc ‖𝕄 (𝕄 (Ψ x) (Ek (x - y))) (G y)‖
            ≤ ‖𝕄‖ * (‖𝕄‖ * ‖Ψ x‖ * ‖Ek (x - y)‖) * ‖G y‖ :=
              (hb _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ _) hM0) (norm_nonneg _))
          _ ≤ ‖𝕄‖ * (‖𝕄‖ * CΨ * ‖Ek (x - y)‖) * CG := by
              gcongr
              · exact hCΨ x
              · exact hCG y
          _ = ‖𝕄‖ * ‖𝕄‖ * CΨ * CG * ‖Ek (x - y)‖ := by ring
      · rw [hG0 y hy, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hCΨ0) hCG0) (hDm0 _)
    · rw [hΨ0 x hx, map_zero, zero_apply, map_zero, zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hCΨ0) hCG0) (hDm0 _)
  have hG' : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      (tsupport Ψ).indicator (fun _ => (1 : ℝ)) p.2 • 𝕄 (Ek (p.2 - p.1)) (G p.1)) (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * CG)).mono' ((((measurable_const (a := (1 : ℝ))).indicator
      (isClosed_tsupport Ψ).measurableSet).comp measurable_snd).aestronglyMeasurable.smul (hmeas2 hEm hGm))
      (Eventually.of_forall fun p => ?_)
    obtain ⟨y, x⟩ := p
    dsimp only
    by_cases hx : x ∈ tsupport Ψ
    · rw [indicator_of_mem hx (fun _ => (1 : ℝ)), one_smul]
      by_cases hy : y ∈ tsupport G
      · rw [hDmval y hy x hx]
        calc ‖𝕄 (Ek (x - y)) (G y)‖ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖G y‖ := hb _ _
          _ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * CG := by gcongr; exact hCG y
          _ = ‖𝕄‖ * CG * ‖Ek (x - y)‖ := by ring
      · rw [hG0 y hy, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hM0 hCG0) (hDm0 _)
    · rw [indicator_of_notMem hx (fun _ => (1 : ℝ)), zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 hCG0) (hDm0 _)
  have hH' : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      (tsupport G).indicator (fun _ => (1 : ℝ)) p.1 • 𝕄 (Ψ p.2) (Ek (p.2 - p.1))) (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * CΨ)).mono' ((((measurable_const (a := (1 : ℝ))).indicator
      (isClosed_tsupport G).measurableSet).comp measurable_fst).aestronglyMeasurable.smul (hmeas2 hΨm hEm))
      (Eventually.of_forall fun p => ?_)
    obtain ⟨y, x⟩ := p
    dsimp only
    by_cases hy : y ∈ tsupport G
    · rw [indicator_of_mem hy (fun _ => (1 : ℝ)), one_smul]
      by_cases hx : x ∈ tsupport Ψ
      · rw [hDmval y hy x hx]
        calc ‖𝕄 (Ψ x) (Ek (x - y))‖ ≤ ‖𝕄‖ * ‖Ψ x‖ * ‖Ek (x - y)‖ := hb _ _
          _ ≤ ‖𝕄‖ * CΨ * ‖Ek (x - y)‖ := by gcongr; exact hCΨ x
      · rw [hΨ0 x hx, map_zero, zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg hM0 hCΨ0) (hDm0 _)
    · rw [indicator_of_notMem hy (fun _ => (1 : ℝ)), zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 hCΨ0) (hDm0 _)
  -- Fubini
  have hU : ∀ x, U x = ∫ y, 𝕄 (Ek (x - y)) (G y) := fun x => by
    rw [hUdef, convolution_eq_swap]
  have hrhs : ∫ x, 𝕄 (Ψ x) (U x) = -∫ y, φ y • G y := by
    calc ∫ x, 𝕄 (Ψ x) (U x) = ∫ x, ∫ y, 𝕄 (𝕄 (Ψ x) (Ek (x - y))) (G y) := by
          refine integral_congr_ae (hG'.prod_left_ae.mono fun x hx => ?_)
          dsimp only
          by_cases hxΨ : x ∈ tsupport Ψ
          · have hint : Integrable fun y => 𝕄 (Ek (x - y)) (G y) :=
              hx.congr (Eventually.of_forall fun y => by
                simp only [indicator_of_mem hxΨ (fun _ => (1 : ℝ)), one_smul])
            rw [hU, ← (𝕄 (Ψ x)).integral_comp_comm hint]
            simp only [hassoc]
          · rw [hΨ0 x hxΨ]; simp
      _ = ∫ y, ∫ x, 𝕄 (𝕄 (Ψ x) (Ek (x - y))) (G y) :=
          (integral_integral_swap (f := fun y x => 𝕄 (𝕄 (Ψ x) (Ek (x - y))) (G y)) hF).symm
      _ = ∫ y, -(φ y • G y) := by
          refine integral_congr_ae (hH'.prod_right_ae.mono fun y hy => ?_)
          dsimp only
          by_cases hyG : y ∈ tsupport G
          · have hint : Integrable fun x => 𝕄 (Ψ x) (Ek (x - y)) :=
              hy.congr (Eventually.of_forall fun x => by
                simp only [indicator_of_mem hyG (fun _ => (1 : ℝ)), one_smul])
            have h1 : ∫ x, 𝕄 (Ψ x) (Ek (x - y)) = -(φ y • 𝔈 1) := by
              rw [hrepΦ y, ← integral_neg]
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [show x - y = -(y - x) by abel, hEkodd, map_neg]
            rw [show (fun x => 𝕄 (𝕄 (Ψ x) (Ek (x - y))) (G y)) =
                fun x => ((𝕄).flip (G y)) (𝕄 (Ψ x) (Ek (x - y))) from rfl,
              ((𝕄).flip (G y)).integral_comp_comm hint, h1]
            simp only [ContinuousLinearMap.flip_apply, map_neg, map_smul]
            rw [hGdef, cliffordCoordinates_apply, cliffordMulCoord_apply, one_mul]
          · rw [hG0 y hyG]; simp
      _ = -∫ y, φ y • G y := integral_neg _
  -- conclusion
  have hintφG : Integrable fun y => φ y • G y :=
    (hφ1.continuous.smul hGc.continuous).integrable_of_hasCompactSupport hφs.smul_right
  have hintφD : Integrable fun x => φ x • cliffordCoordinates (smoothDirac u) x :=
    (hφ1.continuous.smul hDuc).integrable_of_hasCompactSupport hφs.smul_right
  simp only [smul_sub]
  rw [integral_sub hintφD hintφG, hlhs, hrhs, neg_neg, sub_self]

/-- **The right Teodorescu transform solves `f D = g`** [BDS82, 19.6, p. 164]: for `g` of class `C¹` with compact
support, `x ↦ ∫ g(x − t) E(t) dt` is of class `C¹` and its right Dirac derivative is `g`; by reversion from
`smoothDirac_teodorescu`, `Ẽ = E`. -/
theorem smoothRightDirac_teodorescu {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) (hgs : HasCompactSupport g) :
    CliffordContDiffOn 1 (fun x => (𝔈).symm
        (∫ t, cliffordCoordinates (fun t => g (x - t) * fundamentalSolution (n + 1) t) t)) univ ∧
      ∀ x, smoothRightDirac (fun x => (𝔈).symm
        (∫ t, cliffordCoordinates (fun t => g (x - t) * fundamentalSolution (n + 1) t) t)) x = g x := by
  have hgc : ContDiffOn ℝ 1 (cliffordCoordinates g) univ := hg
  have hrg : CliffordContDiffOn 1 (smoothReverse g) univ := by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).contDiff.comp_contDiffOn hgc
  have hrgs : HasCompactSupport (smoothReverse g) := by
    refine hgs.mono fun y hy => ?_
    simp only [Function.mem_support, smoothReverse] at hy ⊢
    exact fun h => hy (by rw [h, map_zero])
  obtain ⟨hTc, hTD⟩ := smoothDirac_teodorescu hrg hrgs
  have hE := reverse_fundamentalSolution (n := n + 1)
  have hrev : ∀ w, reverseCoordEquiv (n + 1) w = 𝔈 (CliffordAlgebra.reverse ((𝔈).symm w)) := fun w => rfl
  have h1 : ∀ w, CliffordAlgebra.reverse ((𝔈).symm w) = (𝔈).symm (reverseCoordEquiv (n + 1) w) := fun w => by
    rw [hrev, LinearEquiv.symm_apply_apply]
  obtain ⟨u, hudef⟩ : ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      u = fun x => (𝔈).symm (∫ t, cliffordCoordinates (fun t => g (x - t) * fundamentalSolution (n + 1) t) t) :=
    ⟨_, rfl⟩
  rw [← hudef]
  -- the reverse of `u` is the Teodorescu transform of `g̃`
  have hpt : ∀ x, (𝔈).symm (∫ t, cliffordCoordinates
      (fun t => fundamentalSolution (n + 1) t * smoothReverse g (x - t)) t) = CliffordAlgebra.reverse (u x) := fun x => by
    rw [hudef]
    dsimp only
    rw [h1, ← (reverseCoordEquiv (n + 1)).integral_comp_comm]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [cliffordCoordinates_apply]
    rw [hrev, LinearEquiv.symm_apply_apply, CliffordAlgebra.reverse.map_mul, hE]
    rfl
  have hu : u = smoothReverse (fun x => (𝔈).symm (∫ t, cliffordCoordinates
      (fun t => fundamentalSolution (n + 1) t * smoothReverse g (x - t)) t)) := by
    funext x
    change u x = CliffordAlgebra.reverse _
    beta_reduce
    rw [hpt, CliffordAlgebra.reverse_reverse]
  have huc : CliffordContDiffOn 1 u univ := by
    rw [hu]
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).contDiff.comp_contDiffOn hTc
  refine ⟨huc, fun x => ?_⟩
  have hd : DifferentiableAt ℝ (cliffordCoordinates u) x :=
    CliffordContDiffOn.differentiableAt huc isOpen_univ (mem_univ x)
  rw [smoothRightDirac_apply_eq_reverse hd, hu, smoothReverse_smoothReverse, hTD x]
  exact CliffordAlgebra.reverse_reverse _

/-- **`D f = g` is solvable near a compact set** [BDS82, 19.6, p. 164]: for `g` of class `C¹` on an open `U ⊇ K`,
`K` compact, there are an open `V` with `K ⊆ V ⊆ U` and `f` of class `C¹` on the whole space with `D f = g` on `V`:
the Teodorescu transform (`smoothDirac_teodorescu`) of `φ g`, for a cutoff `φ` equal to `1` on `V`. -/
theorem exists_smoothDirac_eq_of_compact {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ U) (hg : CliffordContDiffOn 1 g U) :
    ∃ V : Set (EuclideanPoint (n + 1)), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordContDiffOn 1 f univ ∧
        ∀ x ∈ V, smoothDirac f x = g x := by
  -- a cutoff, `1` near `K`, supported in `U`
  obtain ⟨δ, hδ, hVU, φ, hφc, hφcpt, hφU, -, hφK⟩ := exists_contDiff_cutoff hK hU hKU
  -- `h = φ g`, of class `C¹` with compact support
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h = fun y => φ y • g y := ⟨_, rfl⟩
  have hhcoord : cliffordCoordinates h = fun y => φ y • cliffordCoordinates g y := by
    funext y; rw [hhdef, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
  have hhc : ContDiff ℝ 1 (cliffordCoordinates h) := by
    rw [hhdef]; exact contDiff_cliffordCoordinates_smul_of_tsupport_subset hφc hU hφU hg
  have hhs : HasCompactSupport h := hhdef ▸ hasCompactSupport_smul_of_hasCompactSupport hφcpt _
  obtain ⟨hTc, hTD⟩ := smoothDirac_teodorescu (show CliffordContDiffOn 1 h univ from hhc.contDiffOn) hhs
  refine ⟨thickening δ K, isOpen_thickening, self_subset_thickening (by positivity) K, hVU, _, hTc,
    fun x hx => ?_⟩
  rw [hTD x, hhdef]
  simp only [hφK x hx, one_smul]

/-- **The Teodorescu transform preserves `C^m`**: for `g` of class `C^m` with compact support,
`x ↦ ∫ E(t) g(x − t) dt` is of class `C^m`, a convolution of the locally integrable `E` with a `C^m` function of
compact support. -/
theorem cliffordContDiffOn_teodorescu {m : ℕ} {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn m g univ) (hgs : HasCompactSupport g) :
    CliffordContDiffOn m (fun x => (𝔈).symm
      (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t)) univ := by
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkli : MeasureTheory.LocallyIntegrable Ek := by
    have hEkK : Ek = fun z => (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) z := by
      rw [hEkdef, hσdef]; funext z; simp [cliffordCoordinates_apply, fundamentalSolution]
    rw [hEkK]; exact (locallyIntegrable_cliffordCoordinates_cauchyKernel (n := n + 1)).smul (-σ⁻¹)
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates g := ⟨_, rfl⟩
  have hGc : ContDiff ℝ m G := by rw [hGdef]; exact contDiffOn_univ.1 hg
  have hGs : HasCompactSupport G := by
    rw [hGdef]
    exact hgs.mono fun x hx => by
      simp only [Function.mem_support, cliffordCoordinates_apply] at hx ⊢
      exact fun h => hx (by rw [h, map_zero])
  have hT : cliffordCoordinates (fun x => (𝔈).symm
      (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t)) =
      MeasureTheory.convolution Ek G 𝕄 MeasureTheory.volume := by
    funext x
    rw [cliffordCoordinates_apply, LinearEquiv.apply_symm_apply, MeasureTheory.convolution_def]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    rw [hEkdef, hGdef]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  unfold CliffordContDiffOn
  rw [hT]
  exact (hGs.contDiff_convolution_right 𝕄 hEkli hGc).contDiffOn

open scoped Pointwise in
/-- **The Teodorescu transform vanishes at infinity**, `n ≥ 1`: for `g` continuous with compact support,
`∫ E(t) g(x − t) dt → 0` as `x → ∞`. Off `L + supp g`, `L` compact with `|E| < ε'` outside, the integrand is at most
`‖𝕄‖ ε' |g|`. -/
theorem tendsto_teodorescu_cocompact (hn : 2 ≤ n + 1) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : Continuous (cliffordCoordinates g)) (hgs : HasCompactSupport g) :
    Tendsto (fun x => ∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t)
      (cocompact _) (𝓝 0) := by
  -- the kernel
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEklim : Tendsto Ek (cocompact _) (𝓝 0) := hEkdef ▸ tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn
  -- the data
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates g := ⟨_, rfl⟩
  have hGs : HasCompactSupport G := by
    rw [hGdef]
    exact hgs.mono fun x hx => by
      simp only [Function.mem_support, cliffordCoordinates_apply] at hx ⊢
      exact fun h => hx (by rw [h, map_zero])
  have hGc : Continuous G := hGdef ▸ hg
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hGs
  obtain ⟨Gn, hGndef⟩ : ∃ Gn, Gn = ∫ y, ‖G y‖ := ⟨_, rfl⟩
  have hGn0 : 0 ≤ Gn := hGndef ▸ integral_nonneg fun y => norm_nonneg _
  have hb : ∀ a b, ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b => (𝕄).le_opNorm₂ a b
  -- the integral after `t ↦ x − y`
  have hT : ∀ x, ∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t =
      ∫ y, 𝕄 (Ek (x - y)) (G y) := fun x => by
    rw [← integral_sub_left_eq_self (fun y => 𝕄 (Ek (x - y)) (G y)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [sub_sub_cancel, hEkdef, hGdef]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ε', hε'def⟩ : ∃ ε', ε' = ε / ((‖𝕄‖ + 1) * (Gn + 1)) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; positivity
  have hkey : ‖𝕄‖ * ε' * Gn < ε := by
    rw [hε'def, show ‖𝕄‖ * (ε / ((‖𝕄‖ + 1) * (Gn + 1))) * Gn =
      ε * (‖𝕄‖ * Gn / ((‖𝕄‖ + 1) * (Gn + 1))) by ring]
    refine mul_lt_of_lt_one_right hε ?_
    rw [div_lt_one (by positivity)]
    nlinarith [norm_nonneg 𝕄]
  obtain ⟨L, hL, hLε⟩ := mem_cocompact.1 (hEklim (ball_mem_nhds 0 hε'))
  have hS : IsCompact (L + tsupport G) := hL.add hGs
  filter_upwards [hS.compl_mem_cocompact] with x hx
  rw [dist_zero_right, hT]
  refine lt_of_le_of_lt ?_ hkey
  rw [hGndef, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hGi.norm).const_mul _) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport G
  · have hxy : x - y ∉ L := fun h => hx (by simpa using Set.add_mem_add h hy)
    have hE : ‖Ek (x - y)‖ < ε' := by
      have := hLε hxy
      simpa [Metric.mem_ball, dist_zero_right] using this
    calc ‖𝕄 (Ek (x - y)) (G y)‖ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖G y‖ := hb _ _
      _ ≤ ‖𝕄‖ * ε' * ‖G y‖ := by gcongr
  · rw [image_eq_zero_of_notMem_tsupport hy, map_zero, norm_zero]
    positivity

/-- **The solution of `D f = g` vanishing at infinity is the Teodorescu transform** [BDS82, 19.6], `n ≥ 1`: for `g`
of class `C¹` with compact support and `f` of class `C¹` on the whole space with `D f = g` and `f → 0` at infinity,
`f(x) = ∫ E(t) g(x − t) dt`. The difference with `smoothDirac_teodorescu`'s solution is entire monogenic and vanishes
at infinity (`tendsto_teodorescu_cocompact`), so it is `0` by Liouville's theorem. -/
theorem eq_teodorescu_of_tendsto (hn : 2 ≤ n + 1) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) (hgs : HasCompactSupport g)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f univ)
    (hD : ∀ x, smoothDirac f x = g x) (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0))
    (x : EuclideanPoint (n + 1)) :
    f x = (𝔈).symm (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t) := by
  obtain ⟨hTc, hTD⟩ := smoothDirac_teodorescu hg hgs
  obtain ⟨T, hTdef⟩ : ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      T = fun x => (𝔈).symm (∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t) :=
    ⟨_, rfl⟩
  rw [← hTdef] at hTc hTD
  have hTlim : Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0) := by
    have hcoordT : cliffordCoordinates T =
        fun x => ∫ t, cliffordCoordinates (fun t => fundamentalSolution (n + 1) t * g (x - t)) t := by
      funext y; rw [hTdef, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
    rw [hcoordT]
    exact tendsto_teodorescu_cocompact hn (contDiffOn_univ.1 hg).continuous hgs
  -- the difference
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h = fun y => f y - T y := ⟨_, rfl⟩
  have hhcoord : cliffordCoordinates h = cliffordCoordinates f - cliffordCoordinates T := by
    funext y; simp only [hhdef, cliffordCoordinates_apply, map_sub, Pi.sub_apply]
  have hfc : ContDiffOn ℝ 1 (cliffordCoordinates f) univ := hf
  have hTc' : ContDiffOn ℝ 1 (cliffordCoordinates T) univ := hTc
  have hhc : CliffordContDiffOn 1 h univ := by
    unfold CliffordContDiffOn; rw [hhcoord]; exact hfc.sub hTc'
  have hdiff : ∀ {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)},
      ContDiffOn ℝ 1 (cliffordCoordinates u) univ → ∀ y, DifferentiableAt ℝ (cliffordCoordinates u) y :=
    fun hu y => CliffordContDiffOn.differentiableAt hu isOpen_univ (mem_univ y)
  have hhD : EqOn (smoothDirac h) 0 univ := fun y _ => by
    have hadd := smoothDirac_add_apply (hdiff (show ContDiffOn ℝ 1 (cliffordCoordinates h) univ from hhc) y)
      (hdiff hTc' y)
    have hfs : (fun z => h z + T z) = f := funext fun z => by rw [hhdef]; exact sub_add_cancel _ _
    rw [hfs, hD, hTD] at hadd
    show smoothDirac h y = 0
    simpa using hadd
  have hsm : SmoothMonogenic h :=
    smoothMonogenicOnNhd_univ.1 (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn isOpen_univ hhc hhD)
  have hlimh : Tendsto (cliffordCoordinates h) (cocompact _) (𝓝 0) := by
    have := hlim.sub hTlim
    rw [sub_zero] at this
    rw [hhcoord]; exact this
  have hconst := eq_const_of_smoothDirac_eq_zero_of_tendsto hn (hsm.1.cliffordContDiff 2) hsm.2 hlimh
  have hlimx : Tendsto (cliffordCoordinates h) (cocompact _) (𝓝 (cliffordCoordinates h x)) := by
    have : cliffordCoordinates h = fun _ => cliffordCoordinates h x :=
      funext fun y => by rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hconst y x]
    rw [this]; exact tendsto_const_nhds
  have h0 : h x = 0 := by
    have := tendsto_nhds_unique hlimx hlimh
    rw [cliffordCoordinates_apply] at this
    exact (𝔈).map_eq_zero_iff.1 this
  have hfT : f x = T x := by
    rw [hhdef] at h0; exact sub_eq_zero.1 h0
  rw [hfT, hTdef]

/-! ## Cauchy integrals of densities -/

/-- **The Cauchy integral of a density is monogenic where the density vanishes** [BDS82, 19.6], `n + 1 ≥ 2`: for
`Ψ` integrable and zero on an open `V`, `x ↦ ∫ E(x − y) Ψ(y) dy` is monogenic on `V`: continuous by dominated
convergence, `E` being bounded away from its pole, and with vanishing fluxes through the spheres in `V` by Fubini and
Cauchy's theorem for `E(· − y)`, so monogenic by Morera's theorem (`smoothMonogenicOnNhd_of_ballFluxMul_eq_zero`). -/
theorem smoothMonogenicOnNhd_integral_fundamentalSolution_mul (hn : 2 ≤ n + 1)
    {Ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hΨ : MeasureTheory.Integrable (cliffordCoordinates Ψ)) {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V)
    (hΨV : ∀ y ∈ V, Ψ y = 0) :
    SmoothMonogenicOnNhd (fun x => (𝔈).symm
      (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ψ y) y)) V := by
  -- the kernel and the density in coordinates
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkK : Ek = fun z => (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) z := by
    rw [hEkdef, hσdef]; funext z; simp [cliffordCoordinates_apply, fundamentalSolution]
  have hEkm : Measurable Ek := hEkdef ▸ measurable_cliffordCoordinates_fundamentalSolution
  have hEkc : ∀ z, z ≠ 0 → ContinuousAt Ek z := fun z hz => by
    rw [hEkK]
    exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).continuousAt.const_smul (-σ⁻¹)
  obtain ⟨P, hPdef⟩ : ∃ P, P = cliffordCoordinates Ψ := ⟨_, rfl⟩
  have hPi : MeasureTheory.Integrable P := hPdef ▸ hΨ
  have hPV : ∀ y ∈ V, P y = 0 := fun y hy => by rw [hPdef, cliffordCoordinates_apply, hΨV y hy, map_zero]
  have hb : ∀ a b, ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b => (𝕄).le_opNorm₂ a b
  obtain ⟨K, hKdef⟩ : ∃ K : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      K = fun x y => 𝕄 (Ek (x - y)) (P y) := ⟨_, rfl⟩
  have hKm : ∀ x, MeasureTheory.AEStronglyMeasurable (K x) := fun x => by
    rw [hKdef]
    exact (𝕄).aestronglyMeasurable_comp₂ (hEkm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      hPi.aestronglyMeasurable
  -- away from `Vᶜ` the integrand is dominated by `‖𝕄‖ B |P|`
  have hdom : ∀ {δ : ℝ}, 0 < δ → ∃ B, 0 ≤ B ∧ ∀ x y, (∀ y' ∉ V, δ ≤ euclideanNorm (x - y')) →
      ‖K x y‖ ≤ ‖𝕄‖ * B * ‖P y‖ := fun {δ} hδ => by
    obtain ⟨B, hB0, hB⟩ := exists_norm_fundamentalSolution_le (n := n) hδ
    refine ⟨B, hB0, fun x y hxy => ?_⟩
    by_cases hy : y ∈ V
    · rw [hKdef]; simp only; rw [hPV y hy, map_zero, norm_zero]; positivity
    · rw [hKdef]
      calc ‖𝕄 (Ek (x - y)) (P y)‖ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖P y‖ := hb _ _
        _ ≤ ‖𝕄‖ * B * ‖P y‖ := by
          gcongr
          rw [hEkdef]; exact hB _ (hxy y hy)
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      Φ = fun x => (𝔈).symm (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ψ y) y) :=
    ⟨_, rfl⟩
  rw [← hΦdef]
  have hΦc : ∀ x, cliffordCoordinates Φ x = ∫ y, K x y := fun x => by
    rw [hΦdef, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hKdef, hEkdef, hPdef]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  -- continuity on `V`
  have hcont : ContinuousOn (cliffordCoordinates Φ) V := by
    refine continuousOn_of_forall_continuousAt fun x₀ hx₀ => ?_
    obtain ⟨δ, hδ, hδV⟩ := exists_le_euclideanNorm_sub_of_isCompact isCompact_singleton hV
      (singleton_subset_iff.2 hx₀)
    obtain ⟨B, hB0, hB⟩ := hdom (half_pos hδ)
    have hnear : ∀ᶠ x in 𝓝 x₀, ∀ y' ∉ V, δ / 2 ≤ euclideanNorm (x - y') := by
      have hc : Continuous fun x : EuclideanPoint (n + 1) => euclideanNorm (x - x₀) :=
        continuous_euclideanNorm.comp (continuous_id.sub continuous_const)
      filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show euclideanNorm (x₀ - x₀) < δ / 2 by
        rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
          simp [euclideanNorm, euclideanNormSq]]; positivity))] with x hx y' hy'
      have h1 := hδV x₀ rfl y' hy'
      have h2 := euclideanNorm_le_sub_add (x₀ - y') (x - y')
      rw [show x₀ - y' - (x - y') = x₀ - x by abel, euclideanNorm_sub_comm x₀ x] at h2
      have h3 : euclideanNorm (x - x₀) < δ / 2 := hx
      linarith
    rw [show cliffordCoordinates Φ = fun x => ∫ y, K x y from funext hΦc]
    refine MeasureTheory.continuousAt_of_dominated (Eventually.of_forall hKm)
      (hnear.mono fun x hx => Eventually.of_forall fun y => hB x y hx)
      ((hPi.norm.const_mul (‖𝕄‖ * B)).congr (Eventually.of_forall fun y => by simp [mul_assoc]))
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ V
    · rw [hKdef]; simp only [hPV y hy, map_zero]; exact continuousAt_const
    · have hne : x₀ - y ≠ 0 := fun h => hy (by rw [← sub_eq_zero.1 h]; exact hx₀)
      have h1 : ContinuousAt (fun x => Ek (x - y)) x₀ :=
        ContinuousAt.comp (f := fun x => x - y) (g := Ek) (hEkc _ hne) (continuousAt_id.sub continuousAt_const)
      have h2 : ContinuousAt (fun x => 𝕄 (Ek (x - y))) x₀ :=
        ContinuousAt.comp (f := fun x => Ek (x - y)) (g := 𝕄) (𝕄).continuous.continuousAt h1
      show ContinuousAt (fun x => K x y) x₀
      rw [hKdef]
      exact h2.clm_apply continuousAt_const
  refine smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hV hcont fun c' ρ hρ hsub => ?_
  -- the flux through a sphere in `V`, by Fubini
  obtain ⟨δ, hδ, hδV⟩ := exists_le_euclideanNorm_sub_of_isCompact (isCompact_euclideanNorm_sub_le c' ρ) hV hsub
  obtain ⟨B, hB0, hB⟩ := hdom hδ
  have hp : Continuous fun u : unitSphere (n + 1) => c' + ρ • 𝔢 u := by fun_prop
  have hpK : ∀ u : unitSphere (n + 1), c' + ρ • 𝔢 u ∈ euclideanClosedBall c' ρ := fun u =>
    show euclideanNorm _ ≤ ρ by rw [euclideanNorm_sphere_point hρ.le u]
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  obtain ⟨BV, hBV⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨J, hJdef⟩ : ∃ J : unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      J = fun (u : unitSphere (n + 1)) y => ρ ^ n • 𝕄 (cliffordVectorCoord (n + 1) (𝔢 u)) (K (c' + ρ • 𝔢 u) y) :=
    ⟨_, rfl⟩
  have hJi : MeasureTheory.Integrable (Function.uncurry J) ((sphereMeasure (n + 1)).prod MeasureTheory.volume) := by
    have hbound : MeasureTheory.Integrable (fun q : unitSphere (n + 1) × EuclideanPoint (n + 1) =>
        (ρ ^ n * ‖𝕄‖ * max BV 0 * ‖𝕄‖ * B) * ‖P q.2‖) ((sphereMeasure (n + 1)).prod MeasureTheory.volume) :=
      (MeasureTheory.integrable_const (ρ ^ n * ‖𝕄‖ * max BV 0 * ‖𝕄‖ * B)).mul_prod hPi.norm
    refine hbound.mono' ?_ (Eventually.of_forall fun q => ?_)
    · rw [hJdef, hKdef]
      refine MeasureTheory.AEStronglyMeasurable.const_smul ((𝕄).aestronglyMeasurable_comp₂
        (hv.comp continuous_fst).aestronglyMeasurable ((𝕄).aestronglyMeasurable_comp₂ ?_
          hPi.aestronglyMeasurable.comp_snd)) (ρ ^ n)
      exact (hEkm.comp ((hp.comp continuous_fst).sub continuous_snd).measurable).aestronglyMeasurable
    · rw [hJdef]
      show ‖ρ ^ n • 𝕄 (cliffordVectorCoord (n + 1) (𝔢 q.1)) (K (c' + ρ • 𝔢 q.1) q.2)‖ ≤ _
      have h1 := hB (c' + ρ • 𝔢 q.1) q.2 (hδV _ (hpK q.1))
      have h2 : ‖cliffordVectorCoord (n + 1) (𝔢 q.1)‖ ≤ max BV 0 := (hBV q.1 (mem_univ _)).trans (le_max_left _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ρ ^ n * ‖𝕄 (cliffordVectorCoord (n + 1) (𝔢 q.1)) (K (c' + ρ • 𝔢 q.1) q.2)‖
          ≤ ρ ^ n * (‖𝕄‖ * ‖cliffordVectorCoord (n + 1) (𝔢 q.1)‖ * ‖K (c' + ρ • 𝔢 q.1) q.2‖) :=
            mul_le_mul_of_nonneg_left (hb _ _) (by positivity)
        _ ≤ ρ ^ n * (‖𝕄‖ * max BV 0 * (‖𝕄‖ * B * ‖P q.2‖)) := by gcongr
        _ = ρ ^ n * ‖𝕄‖ * max BV 0 * ‖𝕄‖ * B * ‖P q.2‖ := by ring
  have hflux1 : ballFluxMul c' ρ (fun _ => 1) Φ = ∫ u, ∫ y, J u y ∂MeasureTheory.volume ∂sphereMeasure (n + 1) := by
    unfold ballFluxMul
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hint : MeasureTheory.Integrable (K (c' + ρ • 𝔢 u)) :=
      (hPi.norm.const_mul (‖𝕄‖ * B)).mono' (hKm _) (Eventually.of_forall fun y => by
        have := hB (c' + ρ • 𝔢 u) y (hδV _ (hpK u)); simpa [mul_assoc] using this)
    simp only [hJdef]
    rw [MeasureTheory.integral_smul, ContinuousLinearMap.integral_comp_comm _ hint, ← hΦc]
    simp [cliffordCoordinates_apply, cliffordVectorCoord_apply, cliffordMulCoord_apply]
  rw [hflux1, MeasureTheory.integral_integral_swap hJi]
  refine (MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)).trans
    (MeasureTheory.integral_zero _ _)
  show ∫ u, J u y ∂sphereMeasure (n + 1) = 0
  by_cases hy : y ∈ V
  · rw [hJdef, hKdef]; simp [hPV y hy]
  -- for `y ∉ V`, Cauchy's theorem for `x ↦ K(x − y) a`
  have hsubV : euclideanClosedBall c' ρ ⊆ {y}ᶜ := fun x hx h => hy (by rw [← show x = y from h]; exact hsub hx)
  have hzero := ballFluxMul_eq_zero hρ isOpen_compl_singleton hsubV
    (g := fun _ => 1) (f := fun x => cauchyKernel (n + 1) (x - y) * ((-σ⁻¹) • Ψ y))
    (by unfold CliffordContDiffOn; exact contDiffOn_const) (cliffordContDiffOn_cauchyKernel_sub_mul y _)
    (fun _ _ => by simp [smoothRightDirac, smoothPartial_const]) (smoothDirac_cauchyKernel_sub_mul y _)
  rw [← hzero, ballFluxMul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
  rw [hJdef, hKdef, hEkdef, hPdef]
  simp only [cliffordCoordinates_apply, cliffordVectorCoord_apply]
  rw [cliffordMulCoord_apply, cliffordMulCoord_apply, fundamentalSolution, hσdef]
  congr 2
  simp only [one_mul, smul_mul_assoc, mul_smul_comm]

open scoped Pointwise in
/-- **The Cauchy integral of a density of bounded support vanishes at infinity**, `n ≥ 1`: for `Ψ` integrable with
bounded support, `∫ E(x − y) Ψ(y) dy → 0` as `x → ∞`. Off `L + S`, `S` the closure of the support and `L` compact
with `|E| < ε'` outside, the integrand is at most `‖𝕄‖ ε' |Ψ|`. -/
theorem tendsto_integral_fundamentalSolution_mul_cocompact (hn : 2 ≤ n + 1)
    {Ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hΨ : MeasureTheory.Integrable (cliffordCoordinates Ψ)) (hbdd : Bornology.IsBounded (Function.support Ψ)) :
    Tendsto (fun x => ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ψ y) y)
      (cocompact _) (𝓝 0) := by
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEklim : Tendsto Ek (cocompact _) (𝓝 0) := hEkdef ▸ tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn
  obtain ⟨P, hPdef⟩ : ∃ P, P = cliffordCoordinates Ψ := ⟨_, rfl⟩
  have hPi : MeasureTheory.Integrable P := hPdef ▸ hΨ
  obtain ⟨Pn, hPndef⟩ : ∃ Pn, Pn = ∫ y, ‖P y‖ := ⟨_, rfl⟩
  have hPn0 : 0 ≤ Pn := hPndef ▸ MeasureTheory.integral_nonneg fun y => norm_nonneg _
  have hb : ∀ a b, ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b => (𝕄).le_opNorm₂ a b
  have hS : IsCompact (closure (Function.support Ψ)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hT : ∀ x, ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ψ y) y =
      ∫ y, 𝕄 (Ek (x - y)) (P y) := fun x => by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hEkdef, hPdef]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ε', hε'def⟩ : ∃ ε', ε' = ε / ((‖𝕄‖ + 1) * (Pn + 1)) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; positivity
  have hkey : ‖𝕄‖ * ε' * Pn < ε := by
    rw [hε'def, show ‖𝕄‖ * (ε / ((‖𝕄‖ + 1) * (Pn + 1))) * Pn =
      ε * (‖𝕄‖ * Pn / ((‖𝕄‖ + 1) * (Pn + 1))) by ring]
    refine mul_lt_of_lt_one_right hε ?_
    rw [div_lt_one (by positivity)]
    nlinarith [norm_nonneg 𝕄]
  obtain ⟨L, hL, hLε⟩ := mem_cocompact.1 (hEklim (ball_mem_nhds 0 hε'))
  filter_upwards [(hL.add hS).compl_mem_cocompact] with x hx
  rw [dist_zero_right, hT]
  refine lt_of_le_of_lt ?_ hkey
  rw [hPndef, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.norm_integral_le_of_norm_le ((hPi.norm).const_mul _) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ closure (Function.support Ψ)
  · have hxy : x - y ∉ L := fun h => hx (by simpa using Set.add_mem_add h hy)
    have hE : ‖Ek (x - y)‖ < ε' := by
      have := hLε hxy
      simpa [Metric.mem_ball, dist_zero_right] using this
    calc ‖𝕄 (Ek (x - y)) (P y)‖ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖P y‖ := hb _ _
      _ ≤ ‖𝕄‖ * ε' * ‖P y‖ := by gcongr
  · have hΨy : Ψ y = 0 := Function.notMem_support.1 fun h => hy (subset_closure h)
    rw [hPdef, cliffordCoordinates_apply, hΨy, map_zero, map_zero, norm_zero]
    positivity

/-- **The Cauchy transform of a density of compact support** [BDS82, 17.10, p. 147], `n + 1 ≥ 2`: for `Ψ` integrable
with compact support, `E ⋆ Ψ` is monogenic off the support of `Ψ` and vanishes at infinity
(`smoothMonogenicOnNhd_integral_fundamentalSolution_mul`, `tendsto_integral_fundamentalSolution_mul_cocompact`). -/
theorem smoothMonogenicOnNhd_integral_fundamentalSolution_mul_of_hasCompactSupport (hn : 2 ≤ n + 1)
    {Ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hΨ : MeasureTheory.Integrable (cliffordCoordinates Ψ)) (hs : HasCompactSupport Ψ) :
    SmoothMonogenicOnNhd (fun x => (𝔈).symm
        (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ψ y) y)) (tsupport Ψ)ᶜ ∧
      Tendsto (fun x => ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ψ y) y)
        (cocompact _) (𝓝 0) :=
  ⟨smoothMonogenicOnNhd_integral_fundamentalSolution_mul hn hΨ (isClosed_tsupport Ψ).isOpen_compl
      fun _ hy => image_eq_zero_of_notMem_tsupport hy,
    tendsto_integral_fundamentalSolution_mul_cocompact hn hΨ (hs.isCompact.isBounded.subset (subset_tsupport Ψ))⟩

/-- **An integrable function of compact support is determined by its Cauchy transform** [BDS82, 17.11, p. 147]: if
`∫ E(y − x) g(x) dx = 0` for almost every `y`, then `g = 0` almost everywhere — closer to the source's measures than
`eq_zero_of_integral_fundamentalSolution_mul_eq_zero`. Paired with a scalar test function `φ = (φ D) ⋆ E`, Fubini
is dominated by `|g(x)| |E(y − x)|` cut off to a ball, a convolution integrand of integrable functions. -/
theorem ae_eq_zero_of_integral_fundamentalSolution_mul_eq_zero
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : MeasureTheory.Integrable (cliffordCoordinates g)) (hgs : HasCompactSupport g)
    (h0 : ∀ᵐ y, ∫ x, cliffordCoordinates (fun x => fundamentalSolution (n + 1) (y - x) * g x) x = 0) :
    cliffordCoordinates g =ᵐ[MeasureTheory.volume] 0 := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates g := ⟨_, rfl⟩
  rw [← hGdef] at hg ⊢
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable fun φ hφ hφs => ?_
  -- the scalar function `φ` as a Clifford-valued one, and its right Dirac derivative
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      Φ = fun y => φ y • (1 : EuclideanCliffordAlgebra (n + 1)) := ⟨_, rfl⟩
  have hΦcoord : cliffordCoordinates Φ = fun y => φ y • 𝔈 1 := by
    funext y; rw [hΦdef, cliffordCoordinates_apply, map_smul]
  have hΦc : ContDiff ℝ 1 (cliffordCoordinates Φ) := by
    rw [hΦcoord]; exact (hφ.of_le (by norm_cast)).smul contDiff_const
  have hΦs : HasCompactSupport Φ := hφs.mono fun y hy => by
    simp only [Function.mem_support, hΦdef] at hy ⊢
    exact fun h => hy (by rw [h, zero_smul])
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ψ = cliffordCoordinates (smoothRightDirac Φ) := ⟨_, rfl⟩
  have hΨeq : Ψ = fun y => ∑ i, 𝕄 (fderiv ℝ (cliffordCoordinates Φ) y (standardBasisVector i))
      (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i))) := by
    rw [hΨdef]
    funext y
    simp only [smoothRightDirac, cliffordCoordinates_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← cliffordMulCoord_apply, ← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply i Φ y (hΦc.differentiable one_ne_zero y)]
  have hΨc : Continuous Ψ := by
    rw [hΨeq]
    exact continuous_finsetSum _ fun i _ =>
      ((𝕄).continuous.comp ((hΦc.continuous_fderiv one_ne_zero).clm_apply continuous_const)).clm_apply
        continuous_const
  have hΨ0 : ∀ y, y ∉ tsupport φ → Ψ y = 0 := fun y hy => by
    have hev : cliffordCoordinates Φ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hΦcoord]; simp only [hz, Pi.zero_apply, zero_smul]
    rw [hΨeq]
    simp only [hev.fderiv_eq]
    simp
  have hΨs : HasCompactSupport Ψ := hφs.mono' fun y hy => by
    by_contra h; exact hy (hΨ0 y h)
  -- the kernel
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkm : Measurable Ek := hEkdef ▸ measurable_cliffordCoordinates_fundamentalSolution
  have hEkli : MeasureTheory.LocallyIntegrable Ek := hEkdef ▸ locallyIntegrable_cliffordCoordinates_fundamentalSolution
  have hEkodd : ∀ z, Ek (-z) = -Ek z := hEkdef ▸ cliffordCoordinates_fundamentalSolution_neg
  have hb : ∀ a b, ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b => (𝕄).le_opNorm₂ a b
  have hassoc : ∀ a b c, 𝕄 (𝕄 a b) c = 𝕄 a (𝕄 b c) := fun a b c => by
    rw [← (𝔈).apply_symm_apply a, ← (𝔈).apply_symm_apply b, ← (𝔈).apply_symm_apply c]
    simp only [cliffordMulCoord_apply, mul_assoc]
  -- bounds and supports
  obtain ⟨CΨ₀, hCΨ₀⟩ := hφs.isCompact.exists_bound_of_continuousOn hΨc.continuousOn
  obtain ⟨CΨ, hCΨdef⟩ : ∃ C, C = max CΨ₀ 0 := ⟨_, rfl⟩
  have hCΨ0 : 0 ≤ CΨ := hCΨdef ▸ le_max_right _ _
  have hCΨ : ∀ y, ‖Ψ y‖ ≤ CΨ := fun y => by
    rw [hCΨdef]
    by_cases hy : y ∈ tsupport φ
    · exact (hCΨ₀ y hy).trans (le_max_left _ _)
    · rw [hΨ0 y hy, norm_zero]; exact le_max_right _ _
  obtain ⟨R₁, hR₁⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hgs.isCompact.isBounded.subset_closedBall 0
  have hyx : ∀ y ∈ tsupport φ, ∀ x ∈ tsupport g, y - x ∈ closedBall (0 : EuclideanPoint (n + 1)) (R₁ + R₂) :=
    fun y hy x hx => by
      rw [mem_closedBall_zero_iff]
      have h1 := mem_closedBall_zero_iff.1 (hR₁ hy)
      have h2 := mem_closedBall_zero_iff.1 (hR₂ hx)
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ R₁ + R₂ := add_le_add h1 h2
  have hgx : ∀ x, x ∉ tsupport g → G x = 0 := fun x hx => by
    rw [hGdef, cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hx, map_zero]
  -- the dominating function on pairs `(y, x)`
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → ℝ,
      h = (closedBall (0 : EuclideanPoint (n + 1)) (R₁ + R₂)).indicator fun z => ‖Ek z‖ := ⟨_, rfl⟩
  have hhi : MeasureTheory.Integrable h := by
    rw [hhdef]
    exact (show MeasureTheory.IntegrableOn (fun z => ‖Ek z‖) (closedBall (0 : EuclideanPoint (n + 1)) (R₁ + R₂))
        MeasureTheory.volume from
      (hEkli.integrableOn_isCompact (isCompact_closedBall 0 (R₁ + R₂))).norm).integrable_indicator
      measurableSet_closedBall
  obtain ⟨Dom, hDomdef⟩ : ∃ Dom : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ,
      Dom = fun p => ‖G p.2‖ * h (p.1 - p.2) := ⟨_, rfl⟩
  have hDom : MeasureTheory.Integrable Dom (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have := (hg.norm).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hhi
    rw [hDomdef]
    simpa using this
  have hDomval : ∀ y ∈ tsupport φ, ∀ x ∈ tsupport g, Dom (y, x) = ‖G x‖ * ‖Ek (x - y)‖ := fun y hy x hx => by
    rw [hDomdef, hhdef]
    dsimp only
    rw [indicator_of_mem (hyx y hy x hx), ← neg_sub x y, hEkodd, norm_neg]
  have hDom0 : ∀ p, 0 ≤ Dom p := fun p => by
    rw [hDomdef, hhdef]
    exact mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  -- the kernel on pairs `(y, x)`
  obtain ⟨K, hKdef⟩ : ∃ K : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      K = fun p => 𝕄 (𝕄 (Ψ p.1) (Ek (p.2 - p.1))) (G p.2) := ⟨_, rfl⟩
  have hKm : MeasureTheory.AEStronglyMeasurable K (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [hKdef]
    exact (𝕄).aestronglyMeasurable_comp₂ ((𝕄).aestronglyMeasurable_comp₂
      (hΨc.comp continuous_fst).aestronglyMeasurable
      (hEkm.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable) hg.aestronglyMeasurable.comp_snd
  have hKb : ∀ p, ‖K p‖ ≤ ‖𝕄‖ * ‖𝕄‖ * CΨ * Dom p := by
    rintro ⟨y, x⟩
    rw [hKdef]
    dsimp only
    by_cases hy : y ∈ tsupport φ
    · by_cases hx : x ∈ tsupport g
      · rw [hDomval y hy x hx]
        calc ‖𝕄 (𝕄 (Ψ y) (Ek (x - y))) (G x)‖ ≤ ‖𝕄‖ * (‖𝕄‖ * ‖Ψ y‖ * ‖Ek (x - y)‖) * ‖G x‖ :=
              (hb _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ _) (𝕄).opNorm_nonneg)
                (norm_nonneg _))
          _ ≤ ‖𝕄‖ * (‖𝕄‖ * CΨ * ‖Ek (x - y)‖) * ‖G x‖ := by gcongr; exact hCΨ y
          _ = ‖𝕄‖ * ‖𝕄‖ * CΨ * (‖G x‖ * ‖Ek (x - y)‖) := by ring
      · rw [hgx x hx, map_zero, norm_zero]
        rw [hDomdef]; dsimp only; rw [hgx x hx, norm_zero, zero_mul, mul_zero]
    · rw [hΨ0 y hy, map_zero, zero_apply, map_zero, zero_apply, norm_zero]
      exact mul_nonneg (by positivity) (hDom0 _)
  have hKi : MeasureTheory.Integrable K (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (hDom.const_mul (‖𝕄‖ * ‖𝕄‖ * CΨ)).mono' hKm (Eventually.of_forall hKb)
  -- the pairing with `φ`
  have hrep : ∀ x, cliffordCoordinates Φ x = ∫ y, 𝕄 (Ψ y) (Ek (x - y)) := fun x => by
    rw [cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution hΦc.contDiffOn hΦs x]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hΨdef, hEkdef]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  have hpair : ∀ x, φ x • G x = 𝕄 (cliffordCoordinates Φ x) (G x) := fun x => by
    rw [hΦcoord, hGdef]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply]
    rw [cliffordCoordinates_apply, cliffordMulCoord_apply, one_mul]
  calc ∫ x, φ x • G x = ∫ x, ∫ y, K (y, x) := by
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hpair, hrep, hKdef]
        dsimp only
        have hint : MeasureTheory.Integrable fun y => 𝕄 (Ψ y) (Ek (x - y)) :=
          (hΨs.convolutionExists_left 𝕄 hΨc hEkli) x
        obtain ⟨L, hLdef⟩ : ∃ L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1),
            L = (𝕄).flip (G x) := ⟨_, rfl⟩
        have hL : ∀ a, L a = 𝕄 a (G x) := fun a => by rw [hLdef, ContinuousLinearMap.flip_apply]
        have := L.integral_comp_comm hint
        simp only [hL] at this
        exact this.symm
    _ = ∫ y, ∫ x, K (y, x) :=
        MeasureTheory.integral_integral_swap (f := fun x y => K (y, x)) (MeasureTheory.integrable_swap_iff.2 hKi)
    _ = 0 := by
        refine (MeasureTheory.integral_congr_ae ?_).trans (MeasureTheory.integral_zero _ _)
        filter_upwards [h0, hDom.prod_right_ae] with y hy hyD
        show ∫ x, K (y, x) = 0
        by_cases hyφ : y ∈ tsupport φ
        · have hint : MeasureTheory.Integrable fun x => 𝕄 (Ek (x - y)) (G x) := by
            refine (hyD.const_mul ‖𝕄‖).mono' ((𝕄).aestronglyMeasurable_comp₂
              (hEkm.comp (measurable_id.sub measurable_const)).aestronglyMeasurable hg.aestronglyMeasurable)
              (Eventually.of_forall fun x => ?_)
            by_cases hx : x ∈ tsupport g
            · rw [hDomval y hyφ x hx]
              calc ‖𝕄 (Ek (x - y)) (G x)‖ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖G x‖ := hb _ _
                _ = ‖𝕄‖ * (‖G x‖ * ‖Ek (x - y)‖) := by ring
            · rw [hgx x hx, map_zero, norm_zero]
              rw [hDomdef]; dsimp only; rw [hgx x hx, norm_zero, zero_mul, mul_zero]
          have hK : (fun x => K (y, x)) = fun x => 𝕄 (Ψ y) (𝕄 (Ek (x - y)) (G x)) := by
            funext x; rw [hKdef]; dsimp only; exact hassoc _ _ _
          obtain ⟨L, hLdef⟩ : ∃ L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1),
              L = 𝕄 (Ψ y) := ⟨_, rfl⟩
          have hL := L.integral_comp_comm hint
          rw [hLdef] at hL
          rw [hK, hL]
          have hzero : ∫ x, 𝕄 (Ek (x - y)) (G x) = 0 := by
            have hneg : ∫ x, 𝕄 (Ek (x - y)) (G x) =
                -∫ x, cliffordCoordinates (fun x => fundamentalSolution (n + 1) (y - x) * g x) x := by
              rw [← MeasureTheory.integral_neg]
              refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [show x - y = -(y - x) by abel, hEkodd, map_neg, neg_apply, hEkdef, hGdef]
              simp only [cliffordCoordinates_apply]
              rw [cliffordMulCoord_apply]
            rw [hneg, hy, neg_zero]
          rw [hzero, map_zero]
        · have hK : (fun x => K (y, x)) = fun _ => 0 := by
            funext x; rw [hKdef]; dsimp only
            rw [hΨ0 y hyφ, map_zero, zero_apply, map_zero, zero_apply]
          rw [hK, MeasureTheory.integral_zero]

/-- **A continuous function of compact support is determined by its right Cauchy transform** [BDS82, 17.11, p. 147],
the case `μ ⋆ E = 0`: if `∫ g(x) E(y − x) dx = 0` for almost every `y`, then `g = 0`; by reversion from
`eq_zero_of_integral_fundamentalSolution_mul_eq_zero`, `Ẽ = E`. -/
theorem eq_zero_of_integral_mul_fundamentalSolution_eq_zero
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : Continuous (cliffordCoordinates g))
    (hgs : HasCompactSupport g)
    (h0 : ∀ᵐ y, ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (y - x)) x = 0) :
    g = 0 := by
  have hE := reverse_fundamentalSolution (n := n + 1)
  have hrev : ∀ w, reverseCoordEquiv (n + 1) w = 𝔈 (CliffordAlgebra.reverse ((𝔈).symm w)) := fun w => rfl
  have hrg : Continuous (cliffordCoordinates (smoothReverse g)) := by
    rw [cliffordCoordinates_smoothReverse]; exact (reverseCoordEquiv (n + 1)).continuous.comp hg
  have hrgs : HasCompactSupport (smoothReverse g) := by
    refine hgs.mono fun y hy => ?_
    simp only [Function.mem_support, smoothReverse] at hy ⊢
    exact fun h => hy (by rw [h, map_zero])
  have h0' : ∀ᵐ y, ∫ x, cliffordCoordinates
      (fun x => fundamentalSolution (n + 1) (y - x) * smoothReverse g x) x = 0 := by
    filter_upwards [h0] with y hy
    have hpt : (fun x => cliffordCoordinates
        (fun x => fundamentalSolution (n + 1) (y - x) * smoothReverse g x) x) =
        fun x => reverseCoordEquiv (n + 1)
          (cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (y - x)) x) := by
      funext x
      simp only [cliffordCoordinates_apply]
      rw [hrev, LinearEquiv.symm_apply_apply, CliffordAlgebra.reverse.map_mul, hE]
      rfl
    rw [hpt, (reverseCoordEquiv (n + 1)).integral_comp_comm, hy, map_zero]
  have hr0 := eq_zero_of_integral_fundamentalSolution_mul_eq_zero hrg hrgs h0'
  funext x
  have := congrFun hr0 x
  simp only [smoothReverse, Pi.zero_apply] at this
  rw [Pi.zero_apply, ← CliffordAlgebra.reverse_reverse (g x), this, map_zero]

/-! ## The Teodorescu transform over a domain -/

/-- **The Teodorescu transform over a domain, as regular as the data** [BDS82, 19.6, p. 164], `n + 1 ≥ 2`: for `g`
of class `C¹` on an open `Ω` and integrable there, `f(x) = ∫_Ω E(x − y) g(y) dy` has `D f = g` on `Ω`, and is of class
`C^m` on `Ω` whenever `g` is. Near `x₀ ∈ Ω`, a cutoff `φ`, `1` near `x₀` and supported in `Ω`, splits `f` into the
transform of `φ g` (`smoothDirac_teodorescu`, `cliffordContDiffOn_teodorescu`) and the Cauchy integral of
`(1 − φ) g`, which vanishes near `x₀` (`smoothMonogenicOnNhd_integral_fundamentalSolution_mul`). -/
theorem smoothDirac_integral_fundamentalSolution_mul_indicator_regular (hn : 2 ≤ n + 1)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g Ω) (hgi : MeasureTheory.Integrable (Ω.indicator (cliffordCoordinates g))) :
    (∀ m : ℕ, CliffordContDiffOn m g Ω → CliffordContDiffOn m (fun x => (𝔈).symm
        (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator g y) y)) Ω) ∧
      ∀ x ∈ Ω, smoothDirac (fun x => (𝔈).symm
        (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator g y) y)) x = g x := by
  obtain ⟨F, hFdef⟩ : ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), F = fun x => (𝔈).symm
      (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator g y) y) := ⟨_, rfl⟩
  rw [← hFdef]
  -- the kernel
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkm : Measurable Ek := hEkdef ▸ measurable_cliffordCoordinates_fundamentalSolution
  have hEkli : MeasureTheory.LocallyIntegrable Ek := hEkdef ▸ locallyIntegrable_cliffordCoordinates_fundamentalSolution
  have hb : ∀ a b, ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b => (𝕄).le_opNorm₂ a b
  obtain ⟨Gi, hGidef⟩ : ∃ Gi, Gi = Ω.indicator (cliffordCoordinates g) := ⟨_, rfl⟩
  have hcoordInd : ∀ y, cliffordCoordinates (Ω.indicator g) y = Gi y := fun y => by
    by_cases hy : y ∈ Ω <;> simp [hGidef, hy, cliffordCoordinates_apply]
  have hFc : ∀ x, cliffordCoordinates F x = ∫ y, 𝕄 (Ek (x - y)) (Gi y) := fun x => by
    rw [hFdef, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hEkdef, ← hcoordInd]
    simp only [cliffordCoordinates_apply]
    rw [cliffordMulCoord_apply]
  -- near each point, the transform of `φ g` plus a monogenic function
  have hloc : ∀ x₀ ∈ Ω, ∃ W : Set (EuclideanPoint (n + 1)), IsOpen W ∧ x₀ ∈ W ∧
      ∃ A B : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordContDiffOn 1 A univ ∧
        (∀ m : ℕ, CliffordContDiffOn m g Ω → CliffordContDiffOn m A univ) ∧
        (∀ x ∈ W, smoothDirac A x = g x) ∧ CliffordSmoothOn B W ∧ EqOn (smoothDirac B) 0 W ∧
        ∀ x ∈ W, F x = A x + B x := by
    intro x₀ hx₀
    obtain ⟨δ, hδ, -, φ, hφc, hφcpt, hφU, hφr, hφK⟩ :=
      exists_contDiff_cutoff (isCompact_singleton (x := x₀)) hΩ (singleton_subset_iff.2 hx₀)
    have hφ01 : ∀ y, |1 - φ y| ≤ 1 := fun y => by
      obtain ⟨h0, h1⟩ := hφr y
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hφΩ : ∀ y ∉ Ω, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hφU h)
    -- `h = φ g`, of class `C¹` with compact support
    obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        h = fun y => φ y • g y := ⟨_, rfl⟩
    have hhcoord : cliffordCoordinates h = fun y => φ y • cliffordCoordinates g y := by
      funext y; rw [hhdef, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
    have hhc : ContDiff ℝ 1 (cliffordCoordinates h) := by
      rw [hhdef]; exact contDiff_cliffordCoordinates_smul_of_tsupport_subset hφc hΩ hφU hg
    have hhcm : ∀ m : ℕ, CliffordContDiffOn m g Ω → ContDiff ℝ m (cliffordCoordinates h) := fun m hgm => by
      rw [hhdef]; exact contDiff_cliffordCoordinates_smul_of_tsupport_subset hφc hΩ hφU hgm
    have hhs : HasCompactSupport h := hhdef ▸ hasCompactSupport_smul_of_hasCompactSupport hφcpt _
    have hHs : HasCompactSupport (cliffordCoordinates h) := hhs.mono fun y hy => by
      simp only [Function.mem_support, cliffordCoordinates_apply] at hy ⊢
      exact fun h' => hy (by rw [h', map_zero])
    have hHGi : ∀ y, cliffordCoordinates h y = φ y • Gi y := fun y => by
      rw [hhcoord, hGidef]
      by_cases hy : y ∈ Ω
      · simp [hy]
      · simp [hy, hφΩ y hy]
    obtain ⟨hAc, hAD⟩ := smoothDirac_teodorescu (show CliffordContDiffOn 1 h univ from hhc.contDiffOn) hhs
    -- `Ψ = (1 − φ) g`, zero near `x₀`
    obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        Ψ = fun y => (1 - φ y) • Ω.indicator g y := ⟨_, rfl⟩
    have hΨcoord : ∀ y, cliffordCoordinates Ψ y = (1 - φ y) • Gi y := fun y => by
      rw [← hcoordInd, hΨdef, cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
    have hΨi : MeasureTheory.Integrable (cliffordCoordinates Ψ) := by
      refine hgi.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
      · rw [show cliffordCoordinates Ψ = fun y => (1 - φ y) • Gi y from funext hΨcoord]
        exact (continuous_const.sub hφc.continuous).aestronglyMeasurable.smul
          (hGidef ▸ hgi).aestronglyMeasurable
      · rw [hΨcoord, norm_smul, Real.norm_eq_abs, ← hGidef]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφ01 y))
    have hΨV : ∀ y ∈ thickening (δ) {x₀}, Ψ y = 0 := fun y hy => by
      rw [hΨdef]; simp only; rw [hφK y hy, sub_self, zero_smul]
    have hBm := smoothMonogenicOnNhd_integral_fundamentalSolution_mul hn hΨi isOpen_thickening hΨV
    obtain ⟨hBs, hBD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_thickening).1 hBm
    -- the neighbourhood
    have hWV : ball x₀ (δ / 2) ⊆ thickening (δ) {x₀} := fun x hx =>
      Metric.mem_thickening_iff.2 ⟨x₀, rfl, (mem_ball.1 hx).trans (by linarith)⟩
    obtain ⟨B₀, hB₀0, hB₀⟩ := exists_norm_fundamentalSolution_le (n := n) (show 0 < δ / 2 by positivity)
    refine ⟨ball x₀ (δ / 2), isOpen_ball, mem_ball_self (by positivity), _, _, hAc, fun m hgm => ?_,
      fun x hx => ?_, hBs.mono hWV, hBD.mono hWV, fun x hx => ?_⟩
    · exact cliffordContDiffOn_teodorescu (show CliffordContDiffOn m h univ from (hhcm m hgm).contDiffOn) hhs
    · rw [hAD x, hhdef]; simp only; rw [hφK x (hWV hx), one_smul]
    -- `F = A + B` on the ball
    have hfar : ∀ y, (1 - φ y) • Gi y ≠ 0 → δ / 2 ≤ euclideanNorm (x - y) := fun y hy => by
      have hyV : y ∉ thickening (δ) {x₀} := fun h' => hy (by rw [hφK y h', sub_self, zero_smul])
      have h1 : δ ≤ dist y x₀ := by
        by_contra h'
        exact hyV (Metric.mem_thickening_iff.2 ⟨x₀, rfl, lt_of_not_ge h'⟩)
      have h2 : dist x x₀ < δ / 2 := mem_ball.1 hx
      have h3 : δ / 2 ≤ ‖x - y‖ := by
        rw [← dist_eq_norm]
        linarith [dist_triangle y x x₀, dist_comm x y]
      exact h3.trans (norm_le_euclideanNorm _)
    have hint1 : MeasureTheory.Integrable fun y => 𝕄 (Ek (x - y)) (cliffordCoordinates h y) := by
      have hconv := hHs.convolutionExists_right 𝕄 hEkli hhc.continuous x
      have := hconv.comp_sub_left x
      simpa only [sub_sub_cancel] using this
    have hint2 : MeasureTheory.Integrable fun y => 𝕄 (Ek (x - y)) ((1 - φ y) • Gi y) := by
      refine (hgi.norm.const_mul (‖𝕄‖ * B₀)).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact (𝕄).aestronglyMeasurable_comp₂ (hEkm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
          ((continuous_const.sub hφc.continuous).aestronglyMeasurable.smul (hGidef ▸ hgi).aestronglyMeasurable)
      · by_cases hy : (1 - φ y) • Gi y = 0
        · rw [hy, map_zero, norm_zero, ← hGidef]; positivity
        · rw [← hGidef]
          calc ‖𝕄 (Ek (x - y)) ((1 - φ y) • Gi y)‖ ≤ ‖𝕄‖ * ‖Ek (x - y)‖ * ‖(1 - φ y) • Gi y‖ := hb _ _
            _ ≤ ‖𝕄‖ * B₀ * ‖Gi y‖ := by
                gcongr
                · rw [hEkdef]; exact hB₀ _ (hfar y hy)
                · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hφ01 y)
            _ = ‖𝕄‖ * B₀ * ‖Gi y‖ := rfl
    apply (𝔈).injective
    rw [← cliffordCoordinates_apply, hFc, map_add]
    simp only [LinearEquiv.apply_symm_apply]
    have hsplit : ∀ y, 𝕄 (Ek (x - y)) (Gi y) =
        𝕄 (Ek (x - y)) (cliffordCoordinates h y) + 𝕄 (Ek (x - y)) ((1 - φ y) • Gi y) := fun y => by
      rw [← map_add, hHGi, ← add_smul, add_sub_cancel, one_smul]
    rw [MeasureTheory.integral_congr_ae (Eventually.of_forall hsplit), MeasureTheory.integral_add hint1 hint2]
    congr 1
    · rw [← MeasureTheory.integral_sub_left_eq_self (fun y => 𝕄 (Ek (x - y)) (cliffordCoordinates h y)) _ x]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [sub_sub_cancel, hEkdef]
      simp only [cliffordCoordinates_apply]
      rw [cliffordMulCoord_apply]
    · refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hEkdef, ← hΨcoord]
      simp only [cliffordCoordinates_apply]
      rw [cliffordMulCoord_apply]
  refine ⟨fun m hgm => contDiffOn_of_locally_contDiffOn fun x₀ hx₀ => ?_, fun x₀ hx₀ => ?_⟩
  · obtain ⟨W, hW, hxW, A, B, -, hAcm, -, hBc, -, hFAB⟩ := hloc x₀ hx₀
    refine ⟨W, hW, hxW, ?_⟩
    have hAB : ContDiffOn ℝ m (cliffordCoordinates fun y => A y + B y) W := by
      rw [cliffordCoordinates_add]
      exact ((show ContDiffOn ℝ m _ univ from hAcm m hgm).mono (subset_univ _)).add
        (show ContDiffOn ℝ m _ _ from hBc.cliffordContDiffOn m)
    refine (hAB.mono inter_subset_right).congr fun y hy => ?_
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hFAB y hy.2]
  · obtain ⟨W, hW, hxW, A, B, hAc, -, hAD, hBc, hBD, hFAB⟩ := hloc x₀ hx₀
    have hev : F =ᶠ[𝓝 x₀] fun y => A y + B y := Filter.eventually_of_mem (hW.mem_nhds hxW) hFAB
    have hdA : DifferentiableAt ℝ (cliffordCoordinates A) x₀ :=
      CliffordContDiffOn.differentiableAt hAc isOpen_univ (mem_univ x₀)
    have hdB : DifferentiableAt ℝ (cliffordCoordinates B) x₀ :=
      hBc.differentiableAt hW hxW
    rw [smoothDirac_congr_of_eventuallyEq hev, smoothDirac_add_apply hdA hdB, hAD x₀ hxW, hBD hxW]
    simp

/-- **The Teodorescu transform over a domain** [BDS82, 19.6, p. 164], `n + 1 ≥ 2`: for `g` of class `C¹` on an open
`Ω` and integrable there, `f(x) = ∫_Ω E(x − y) g(y) dy` is of class `C¹` on `Ω` with `D f = g` there
(`smoothDirac_integral_fundamentalSolution_mul_indicator_regular` with `m = 1`). -/
theorem smoothDirac_integral_fundamentalSolution_mul_indicator (hn : 2 ≤ n + 1) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordContDiffOn 1 g Ω)
    (hgi : MeasureTheory.Integrable (Ω.indicator (cliffordCoordinates g))) :
    CliffordContDiffOn 1 (fun x => (𝔈).symm
        (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator g y) y)) Ω ∧
      ∀ x ∈ Ω, smoothDirac (fun x => (𝔈).symm
        (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator g y) y)) x = g x :=
  ⟨(smoothDirac_integral_fundamentalSolution_mul_indicator_regular hn hΩ hg hgi).1 1 hg,
    (smoothDirac_integral_fundamentalSolution_mul_indicator_regular hn hΩ hg hgi).2⟩

/-- **The Teodorescu transform over a domain off the domain** [BDS82, 19.6], `n + 1 ≥ 2`: for `g` integrable on
`Ω`, `∫_Ω E(x − y) g(y) dy` is monogenic off the closure of `Ω`
(`smoothMonogenicOnNhd_integral_fundamentalSolution_mul`), and for `Ω` bounded it vanishes at infinity
(`tendsto_integral_fundamentalSolution_mul_cocompact`). -/
theorem smoothMonogenicOnNhd_integral_fundamentalSolution_mul_indicator (hn : 2 ≤ n + 1)
    {Ω : Set (EuclideanPoint (n + 1))} {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hgi : MeasureTheory.Integrable (Ω.indicator (cliffordCoordinates g))) :
    SmoothMonogenicOnNhd (fun x => (𝔈).symm
        (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator g y) y))
        (closure Ω)ᶜ ∧
      (Bornology.IsBounded Ω → Tendsto (fun x =>
        ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator g y) y)
        (cocompact _) (𝓝 0)) := by
  have hcoord : cliffordCoordinates (Ω.indicator g) = Ω.indicator (cliffordCoordinates g) := by
    funext y; by_cases hy : y ∈ Ω <;> simp [hy, cliffordCoordinates_apply]
  have hi : MeasureTheory.Integrable (cliffordCoordinates (Ω.indicator g)) := hcoord ▸ hgi
  refine ⟨smoothMonogenicOnNhd_integral_fundamentalSolution_mul hn hi isClosed_closure.isOpen_compl
    fun y hy => indicator_of_notMem (fun h => hy (subset_closure h)) _, fun hΩb => ?_⟩
  exact tendsto_integral_fundamentalSolution_mul_cocompact hn hi
    (hΩb.subset Set.support_indicator_subset)

/-- **The right Teodorescu transform over a domain** [BDS82, 19.6, p. 164], `n + 1 ≥ 2`: for `g` of class `C¹` on an
open `Ω` and integrable there, `f(x) = ∫_Ω g(y) E(x − y) dy` is of class `C¹` on `Ω` with `f D = g` there; by
reversion from `smoothDirac_integral_fundamentalSolution_mul_indicator`, `Ẽ = E`. -/
theorem smoothRightDirac_integral_mul_fundamentalSolution_indicator (hn : 2 ≤ n + 1)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g Ω) (hgi : MeasureTheory.Integrable (Ω.indicator (cliffordCoordinates g))) :
    CliffordContDiffOn 1 (fun x => (𝔈).symm
        (∫ y, cliffordCoordinates (fun y => Ω.indicator g y * fundamentalSolution (n + 1) (x - y)) y)) Ω ∧
      ∀ x ∈ Ω, smoothRightDirac (fun x => (𝔈).symm
        (∫ y, cliffordCoordinates (fun y => Ω.indicator g y * fundamentalSolution (n + 1) (x - y)) y)) x = g x := by
  have hgc : ContDiffOn ℝ 1 (cliffordCoordinates g) Ω := hg
  have hrg : CliffordContDiffOn 1 (smoothReverse g) Ω := by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).contDiff.comp_contDiffOn hgc
  have hrgi : MeasureTheory.Integrable (Ω.indicator (cliffordCoordinates (smoothReverse g))) := by
    have : Ω.indicator (cliffordCoordinates (smoothReverse g)) =
        fun y => (reverseCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ] _)
          (Ω.indicator (cliffordCoordinates g) y) := by
      funext y
      by_cases hy : y ∈ Ω
      · simp [hy, cliffordCoordinates_smoothReverse]
      · simp [hy]
    rw [this]
    exact ContinuousLinearMap.integrable_comp _ hgi
  obtain ⟨hTc, hTD⟩ := smoothDirac_integral_fundamentalSolution_mul_indicator hn hΩ hrg hrgi
  have hE := reverse_fundamentalSolution (n := n + 1)
  have hrev : ∀ w, reverseCoordEquiv (n + 1) w = 𝔈 (CliffordAlgebra.reverse ((𝔈).symm w)) := fun w => rfl
  have h1 : ∀ w, CliffordAlgebra.reverse ((𝔈).symm w) = (𝔈).symm (reverseCoordEquiv (n + 1) w) := fun w => by
    rw [hrev, LinearEquiv.symm_apply_apply]
  have hind : ∀ y, CliffordAlgebra.reverse (Ω.indicator g y) = Ω.indicator (smoothReverse g) y := fun y => by
    by_cases hy : y ∈ Ω
    · simp [hy, smoothReverse]
    · simp [hy]
  obtain ⟨u, hudef⟩ : ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), u = fun x => (𝔈).symm
      (∫ y, cliffordCoordinates (fun y => Ω.indicator g y * fundamentalSolution (n + 1) (x - y)) y) := ⟨_, rfl⟩
  rw [← hudef]
  -- the reverse of `u` is the left transform of `g̃`
  have hpt : ∀ x, (𝔈).symm (∫ y, cliffordCoordinates
      (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator (smoothReverse g) y) y) =
        CliffordAlgebra.reverse (u x) := fun x => by
    rw [hudef]
    dsimp only
    rw [h1, ← (reverseCoordEquiv (n + 1)).integral_comp_comm]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [cliffordCoordinates_apply]
    rw [hrev, LinearEquiv.symm_apply_apply, CliffordAlgebra.reverse.map_mul, hE, hind]
  have hu : u = smoothReverse (fun x => (𝔈).symm (∫ y, cliffordCoordinates
      (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator (smoothReverse g) y) y)) := by
    funext x
    change u x = CliffordAlgebra.reverse _
    beta_reduce
    rw [hpt, CliffordAlgebra.reverse_reverse]
  have huc : CliffordContDiffOn 1 u Ω := by
    rw [hu]
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).contDiff.comp_contDiffOn hTc
  refine ⟨huc, fun x hx => ?_⟩
  have hd : DifferentiableAt ℝ (cliffordCoordinates u) x :=
    CliffordContDiffOn.differentiableAt huc hΩ hx
  rw [smoothRightDirac_apply_eq_reverse hd, hu, smoothReverse_smoothReverse, hTD x hx]
  exact CliffordAlgebra.reverse_reverse _

/-! ## Representation formulas outside a compact set -/

/-- **The representation formula outside a compact set** [BDS82, 17.14, p. 149]: for `K` compact, `f` monogenic of
class `C¹` off `K` with `f → 0` at infinity, and `ψ` of class `C¹`, `0` on an open `W ⊇ K` and `1` off a compact `H`,
`f(x) = ∫ E(x − t) D(ψ f)(t) dt` for `x ∉ H`: the Cauchy–Pompeiu formula for `ψ f` on large balls, whose fluxes
tend to `0` (`tendsto_ballFluxMul_fundamentalSolution_atTop`), as in the case of a ball
(`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_cutoff`). -/
theorem cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_isCompact
    {K H W : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hH : IsCompact H) (hW : IsOpen W) (hKW : K ⊆ W)
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ0 : ∀ y ∈ W, ψ y = 0) (hψ1 : ∀ y ∉ H, ψ y = 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f Kᶜ)
    (hD : EqOn (CliffordAnalysis.smoothDirac f) 0 Kᶜ) (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0))
    {x : EuclideanPoint (n + 1)} (hx : x ∉ H) :
    cliffordCoordinates f x = ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) *
      CliffordAnalysis.smoothDirac (fun z => ψ z • f z) y) y := by
  obtain ⟨h, hhdef⟩ : ∃ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      h = fun z => ψ z • f z := ⟨_, rfl⟩
  rw [← hhdef]
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hHo : IsOpen Hᶜ := hH.isClosed.isOpen_compl
  have hHK : ∀ y, y ∉ H → y ∉ K := fun y hy hyK => by
    have h1 := hψ1 y hy; rw [hψ0 y (hKW hyK)] at h1; exact zero_ne_one h1
  obtain ⟨C, hC⟩ := hH.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  have hCH : ∀ y, C < euclideanNorm y → y ∉ H := fun y hy hyH => by
    have := hC y hyH; rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg y)] at this; linarith
  have hcoord : cliffordCoordinates h = fun z => ψ z • cliffordCoordinates f z := by
    funext z; simp [hhdef, cliffordCoordinates_apply]
  have hhf : ∀ z, z ∉ H → h z = f z := fun z hz => by
    rw [hhdef]; simp only; rw [hψ1 z hz, one_smul]
  -- `ψ f` is `C¹` everywhere
  have hhC : CliffordContDiffOn 1 h univ := by
    unfold CliffordContDiffOn
    refine contDiff_iff_contDiffAt.2 (fun y => ?_) |>.contDiffOn
    by_cases hy : y ∈ W
    · have hev : cliffordCoordinates h =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hW.mem_nhds hy] with z hz
        rw [hcoord]; simp [hψ0 z hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · rw [hcoord]
      exact hψ.contDiffAt.smul
        ((show ContDiffOn ℝ 1 (cliffordCoordinates f) _ from hf).contDiffAt (hKo.mem_nhds fun h' => hy (hKW h')))
  -- `D(ψ f) = 0` off `H`
  have hDh : ∀ y, y ∉ H → CliffordAnalysis.smoothDirac h y = 0 := fun y hy => by
    rw [smoothDirac_congr_of_eventuallyEq (g := f) (Filter.eventuallyEq_of_mem (hHo.mem_nhds hy)
      fun z hz => hhf z hz)]
    exact hD (hHK y hy)
  -- the Cauchy–Pompeiu formula on large balls
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ y, cliffordCoordinates
      (fun y => fundamentalSolution (n + 1) (y - x) * CliffordAnalysis.smoothDirac h y) y := ⟨_, rfl⟩
  have hρ : ∀ ρ, max (euclideanNorm x) C < ρ →
      ballFluxMul 0 ρ (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x + I := by
    intro ρ hρ
    have hxρ : x ∈ euclideanBall (0 : EuclideanPoint (n + 1)) ρ := by
      show euclideanNorm (x - 0) < ρ
      rw [sub_zero]; exact (le_max_left _ _).trans_lt hρ
    have hρ0 : 0 ≤ ρ := (euclideanNorm_nonneg x).trans ((le_max_left _ _).trans hρ.le)
    have hcp := cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub hxρ isOpen_univ (subset_univ _) hhC
    rw [ballFluxMul_congr (g₂ := fun y => fundamentalSolution (n + 1) (y - x)) (f₂ := f) fun u =>
      ⟨rfl, hhf _ (hCH _ (by rw [show euclideanNorm (0 + ρ • 𝔢 u) = ρ by
        simpa using euclideanNorm_sphere_point (c := 0) hρ0 u]; exact (le_max_right _ _).trans_lt hρ))⟩,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        have : ρ ≤ euclideanNorm y := by
          have : ¬ euclideanNorm (y - 0) < ρ := hy
          rw [sub_zero] at this; exact not_lt.1 this
        simp [cliffordCoordinates_apply, hDh y (hCH y ((le_max_right _ _).trans_lt (hρ.trans_le this)))]] at hcp
    rw [cliffordCoordinates_apply, hhf x hx, ← cliffordCoordinates_apply, ← hIdef] at hcp
    rw [hcp]; abel
  have hlimρ := tendsto_ballFluxMul_fundamentalSolution_atTop 0 x hlim
  have h0 : cliffordCoordinates f x + I = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop (max (euclideanNorm x) C)).mono
      fun ρ hρ' => (hρ ρ hρ').symm)) hlimρ
  rw [eq_neg_of_add_eq_zero_left h0, hIdef, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cliffordCoordinates_apply, ← map_neg, ← neg_mul]
  congr 2
  rw [fundamentalSolution, fundamentalSolution, ← neg_sub x y, cauchyKernel_neg, smul_neg, neg_neg]

/-- **A `C¹` function monogenic outside a compact set and vanishing at infinity is `E ⋆ D f`** [BDS82, 17.17, p. 149]:
for `f` of class `C¹` on `ℝ^{n+1}` with `D f = 0` off a compact `H` and `f → 0` at infinity,
`f(x) = ∫ E(x − t) D f(t) dt` for every `x` — the Cauchy–Pompeiu formula on large balls, whose fluxes tend to `0`
(`tendsto_ballFluxMul_fundamentalSolution_atTop`); for compact support this is
`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac`. -/
theorem cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_tendsto {H : Set (EuclideanPoint (n + 1))}
    (hH : IsCompact H) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f univ) (hD : ∀ y, y ∉ H → CliffordAnalysis.smoothDirac f y = 0)
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) (x : EuclideanPoint (n + 1)) :
    cliffordCoordinates f x = ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) *
      CliffordAnalysis.smoothDirac f y) y := by
  obtain ⟨C, hC⟩ := hH.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  have hCH : ∀ y, C < euclideanNorm y → y ∉ H := fun y hy hyH => by
    have := hC y hyH; rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg y)] at this; linarith
  -- the Cauchy–Pompeiu formula on large balls
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ y, cliffordCoordinates
      (fun y => fundamentalSolution (n + 1) (y - x) * CliffordAnalysis.smoothDirac f y) y := ⟨_, rfl⟩
  have hρ : ∀ ρ, max (euclideanNorm x) C < ρ →
      ballFluxMul 0 ρ (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x + I := by
    intro ρ hρ
    have hxρ : x ∈ euclideanBall (0 : EuclideanPoint (n + 1)) ρ := by
      show euclideanNorm (x - 0) < ρ
      rw [sub_zero]; exact (le_max_left _ _).trans_lt hρ
    have hcp := cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub hxρ isOpen_univ (subset_univ _) hf
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        have : ρ ≤ euclideanNorm y := by
          have : ¬ euclideanNorm (y - 0) < ρ := hy
          rw [sub_zero] at this; exact not_lt.1 this
        simp [cliffordCoordinates_apply, hD y (hCH y ((le_max_right _ _).trans_lt (hρ.trans_le this)))]] at hcp
    rw [← hIdef] at hcp
    rw [hcp]; abel
  have hlimρ := tendsto_ballFluxMul_fundamentalSolution_atTop 0 x hlim
  have h0 : cliffordCoordinates f x + I = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop (max (euclideanNorm x) C)).mono
      fun ρ hρ' => (hρ ρ hρ').symm)) hlimρ
  rw [eq_neg_of_add_eq_zero_left h0, hIdef, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cliffordCoordinates_apply, ← map_neg, ← neg_mul]
  congr 2
  rw [fundamentalSolution, fundamentalSolution, ← neg_sub x y, cauchyKernel_neg, smul_neg, neg_neg]

/-! ## Integration by parts -/

/-- **Integration by parts for the Dirac operator** [BDS82, 9.2, p. 52], the case of compact support: for `g`, `f` of
class `C¹` on `ℝ^{n+1}`, `f` of compact support, `∫ ((g D) f + g (D f)) = 0` — Stokes' theorem on a ball containing the
support (`ballFluxMul_eq_integral`), through whose sphere the flux vanishes. -/
theorem integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordContDiffOn 1 g univ)
    (hf : CliffordContDiffOn 1 f univ) (hfs : HasCompactSupport f) :
    ∫ x, cliffordCoordinates
      (fun y => smoothRightDirac g y * f y + g y * CliffordAnalysis.smoothDirac f y) x = 0 := by
  obtain ⟨C, hC⟩ := hfs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  obtain ⟨R, hRdef⟩ : ∃ R, R = max C 0 + 1 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hout : ∀ y, R ≤ euclideanNorm y → y ∉ tsupport f := fun y hy hyf => by
    have := hC y hyf
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg y)] at this
    rw [hRdef] at hy
    linarith [le_max_left C 0]
  have hf0 : ∀ y, y ∉ tsupport f → f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hDf0 : ∀ y, y ∉ tsupport f → CliffordAnalysis.smoothDirac f y = 0 := fun y hy => by
    rw [smoothDirac_congr_of_eventuallyEq (g := fun _ => (0 : EuclideanCliffordAlgebra (n + 1)))
      (notMem_tsupport_iff_eventuallyEq.1 hy)]
    simp [CliffordAnalysis.smoothDirac, smoothPartial_const]
  have hflux := ballFluxMul_eq_integral hR isOpen_univ (subset_univ _) hg hf (c := 0)
  have hzero : ballFluxMul 0 R g f = 0 := by
    unfold ballFluxMul
    refine (MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)).trans
      (MeasureTheory.integral_zero _ _)
    have hu : euclideanNorm (0 + R • 𝔢 u) = R := by
      simpa using euclideanNorm_sphere_point (c := 0) hR.le u
    simp only [cliffordCoordinates_apply]
    rw [hf0 _ (hout _ hu.ge), mul_zero, map_zero, smul_zero]
  rw [hzero] at hflux
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_] at hflux
  · exact hflux.symm
  have hyR : R ≤ euclideanNorm y := by
    have : ¬ euclideanNorm (y - 0) < R := hy
    rw [sub_zero] at this; exact not_lt.1 this
  simp [cliffordCoordinates_apply, hf0 y (hout y hyR), hDf0 y (hout y hyR)]

/-- **A monogenic function of compact support vanishes**: a `C¹` function on `ℝ^{n+1}` of compact support with
`D f = 0` is `0`, being `E ⋆ D f` (`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac`). -/
theorem eq_zero_of_hasCompactSupport_of_smoothDirac_eq_zero
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiffOn 1 f univ)
    (hfs : HasCompactSupport f) (hD : ∀ x, CliffordAnalysis.smoothDirac f x = 0) : f = 0 := by
  funext x
  have h := cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac hf hfs x
  simp only [hD, mul_zero] at h
  rw [cliffordCoordinates_apply] at h
  simpa [cliffordCoordinates_apply] using h

/-- **`D f` annihilates the right monogenic functions** when `f` has compact support: for `f` of class `C¹` with compact
support and `h` of class `C¹` on `ℝ^{n+1}` with `h D = 0`, `∫ h (D f) = 0` — the moment conditions on `g` for
`D f = g` to have a solution of compact support; integration by parts
(`integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero`). -/
theorem integral_mul_smoothDirac_eq_zero_of_smoothRightDirac_eq_zero
    {h f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hh : CliffordContDiffOn 1 h univ)
    (hhD : ∀ x, smoothRightDirac h x = 0) (hf : CliffordContDiffOn 1 f univ) (hfs : HasCompactSupport f) :
    ∫ x, cliffordCoordinates (fun y => h y * CliffordAnalysis.smoothDirac f y) x = 0 := by
  have := integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero hh hf hfs
  simpa only [hhD, zero_mul, zero_add] using this

end CliffordAnalysis

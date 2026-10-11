/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.CauchyTransform
import CliffordAnalysis.Harmonic.Morera

/-!
# The annihilator of the functions monogenic outside a compact set

For a compact `K` and an open `ω ⊇ K`, a density `g` continuous with compact support off `ω`
annihilates the functions monogenic off `K` and vanishing at infinity — the source's
`M̃(ℝ^{n+1} ∖ K)` — once `g ⋆ E = 0` on `ω`; conversely, if it annihilates them, `g ⋆ E = 0` on
`K` [BDS82, 18.19, Lemma, p. 158]. Here `g ⋆ E (a) = ∫ g(x) E(a − x) dx`, the source's `μ ⋆ E`
for the measure `μ = g dx`.

* `integral_mul_eq_zero_of_eq_integral_fundamentalSolution` — Fubini for a Cauchy integral:
  if `f = ∫ E(· − y) Ψ(y) dy` on the support of `g` and `g ⋆ E` vanishes on the support of `Ψ`,
  then `∫ g f = 0`. The argument of the sufficiency half of [BDS82, 18.3]
  (`integral_mul_eq_zero_of_integral_mul_fundamentalSolution_eq_zero`), freed from its cutoff.
* `integral_mul_eq_zero_of_tendsto` — **the sufficiency of [BDS82, 18.19]**: with a cutoff `φ`,
  `1` near `K` and supported in `ω`, `f = E ⋆ D((1 − φ) f)` off `supp φ`
  (`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_isCompact`, the
  source's Cauchy formula outside a compact set [BDS82, 17.15]), and `D((1 − φ) f)` lives in `ω`.
* `fundamentalSolution_sub_mem_of_mem`, `integral_mul_fundamentalSolution_eq_zero_of_mem` — the
  first step of the necessity: `E(a − ·)`, `a ∈ K`, is monogenic off `K` and vanishes at
  infinity, so `g ⋆ E (a) = 0`.

## Scope

The source's measures are continuous densities here, as in the library's [BDS82, 18.3]. The
source's `ω` is bounded with each component meeting `K`; sufficiency needs neither. Necessity is
proved on `K` only: the source passes from `μ ⋆ E (aᵢ) = 0` at one point `aᵢ ∈ ωᵢ ∩ K` to
`μ ⋆ E = 0` on the component `ωᵢ` by analyticity, which needs the vanishing of all derivatives
at `aᵢ` (the derivatives `∂^α E(aᵢ − ·)` are in `M̃(ℝ^{n+1} ∖ K)` as well, as in the proof of
[BDS82, 18.20]); that step is not formalized here.

See the reference key in `references.md`.
-/
noncomputable section

open MeasureTheory Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

/-- **Fubini for a Cauchy integral against a density** (the computation of [BDS82, 18.3, Lemma,
p. 151] and [BDS82, 18.19, Lemma, p. 158]): for `g` and `Ψ` continuous with compact support, if
`f(x) = ∫ E(x − y) Ψ(y) dy` for `x` in the support of `g` and `∫ g(x) E(y − x) dx = 0` for `y` in
the support of `Ψ`, then `∫ g f = 0`; `E` is odd. -/
theorem integral_mul_eq_zero_of_eq_integral_fundamentalSolution
    {g : 𝕏 → 𝔸}
    (hg : Continuous (cliffordCoordinates g)) (hgs : HasCompactSupport g)
    {Ψ : 𝕏 → ℭ} (hΨc : Continuous Ψ)
    (hΨs : HasCompactSupport Ψ)
    (hE : ∀ y ∈ tsupport Ψ,
      ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (y - x)) x = 0)
    {f : 𝕏 → 𝔸}
    (hrep : ∀ x ∈ tsupport g, cliffordCoordinates f x =
      ∫ y, 𝕄 (cliffordCoordinates (fundamentalSolution (n + 1)) (x - y)) (Ψ y)) :
    ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0 := by
  have hΨ0 : ∀ y, y ∉ tsupport Ψ → Ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  -- the kernel
  obtain ⟨Ek, hEkdef⟩ : ∃ Ek : 𝕏 → ℭ,
      Ek = cliffordCoordinates (fundamentalSolution (n + 1)) := ⟨_, rfl⟩
  have hEkm : Measurable Ek := hEkdef ▸ measurable_cliffordCoordinates_fundamentalSolution
  have hEkli : LocallyIntegrable Ek :=
    hEkdef ▸ locallyIntegrable_cliffordCoordinates_fundamentalSolution
  have hEkodd : ∀ z, Ek (-z) = -Ek z := hEkdef ▸ cliffordCoordinates_fundamentalSolution_neg
  -- bounds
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
  obtain ⟨MK, hMK⟩ :=
    hΨs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  obtain ⟨ML, hML⟩ :=
    hgs.isCompact.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
  have hnormneg : ∀ z : 𝕏, euclideanNorm (-z) = euclideanNorm z := fun z => by
    simp [euclideanNorm, euclideanNormSq]
  have hM : ∀ x ∈ tsupport g, ∀ y ∈ tsupport Ψ, euclideanNorm (x - y - 0) ≤ ML + MK :=
    fun x hx y hy => by
    rw [sub_zero, sub_eq_add_neg]
    refine (euclideanNorm_add_le' x (-y)).trans ?_
    rw [hnormneg]
    have h1 := hML x hx
    have h2 := hMK y hy
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg _)] at h1 h2
    linarith
  -- the dominating function
  obtain ⟨Dm, hDmdef⟩ : ∃ Dm : 𝕏 × 𝕏 → ℝ,
      Dm = fun p => (tsupport Ψ).indicator (fun _ => (1 : ℝ)) p.2 *
        (euclideanClosedBall 0 (ML + MK)).indicator (fun z => ‖Ek z‖) (p.1 - p.2) := ⟨_, rfl⟩
  have hDm : Integrable Dm (volume.prod volume) := by
    have hK1 : Integrable ((tsupport Ψ).indicator fun _ : 𝕏 => (1 : ℝ)) :=
      (integrableOn_const (hΨs.isCompact.measure_lt_top.ne)).integrable_indicator
        (isClosed_tsupport Ψ).measurableSet
    have hB : Integrable ((euclideanClosedBall (0 : 𝕏) (ML + MK)).indicator
        fun z => ‖Ek z‖) :=
      (show IntegrableOn (fun z => ‖Ek z‖) (euclideanClosedBall 0 (ML + MK)) volume from
        (hEkli.integrableOn_isCompact (isCompact_euclideanClosedBall 0 (ML + MK))).norm)
        |>.integrable_indicator
        (isCompact_euclideanClosedBall 0 (ML + MK)).isClosed.measurableSet
    rw [hDmdef]
    exact hK1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hB
  have hDm0 : ∀ p, 0 ≤ Dm p := fun p => by
    rw [hDmdef]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  have hDmval : ∀ x ∈ tsupport g, ∀ y ∈ tsupport Ψ, Dm (x, y) = ‖Ek (x - y)‖ := fun x hx y hy => by
    rw [hDmdef]
    simp only
    rw [indicator_of_mem hy (fun _ => (1 : ℝ)), one_mul]
    exact indicator_of_mem (show x - y ∈ euclideanClosedBall (0 : 𝕏) (ML + MK) from hM x hx y hy)
      (fun z => ‖Ek z‖)
  have hassoc : ∀ a b c, 𝕄 (𝕄 a b) c = 𝕄 a (𝕄 b c) := fun a b c => by
    rw [← (𝔈).apply_symm_apply a, ← (𝔈).apply_symm_apply b, ← (𝔈).apply_symm_apply c]
    simp only [cliffordMulCoord_apply, mul_assoc]
  have hmeas2 : ∀ {A B : 𝕏 × 𝕏 → ℭ},
      AEStronglyMeasurable A (volume.prod volume) → AEStronglyMeasurable B (volume.prod volume) →
      AEStronglyMeasurable (fun p => 𝕄 (A p) (B p)) (volume.prod volume) := fun hA hB =>
    (𝕄).aestronglyMeasurable_comp₂ hA hB
  have hΨm : AEStronglyMeasurable (fun p : 𝕏 × 𝕏 => Ψ p.2)
      (volume.prod volume) := (hΨc.comp continuous_snd).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun p : 𝕏 × 𝕏 =>
      cliffordCoordinates g p.1) (volume.prod volume) :=
    (hg.comp continuous_fst).aestronglyMeasurable
  have hEm : AEStronglyMeasurable (fun p : 𝕏 × 𝕏 => Ek (p.1 - p.2))
      (volume.prod volume) := (hEkm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hM0 : 0 ≤ ‖𝕄‖ := (𝕄).opNorm_nonneg
  have hb : ∀ a b : ℭ, ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b =>
    (𝕄).le_opNorm₂ a b
  have hF : Integrable (fun p : 𝕏 × 𝕏 =>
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
              (hb _ _).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hb _ _) hM0) (norm_nonneg _))
          _ ≤ ‖𝕄‖ * (‖𝕄‖ * Cg * ‖Ek (x - y)‖) * CΨ := by
              gcongr
              · exact hCg x
              · exact hCΨ y
          _ = ‖𝕄‖ * ‖𝕄‖ * Cg * CΨ * ‖Ek (x - y)‖ := by ring
      · rw [hgnorm x hx, map_zero, zero_apply, map_zero, zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hCg0) hCΨ0) (hDm0 _)
    · rw [hΨ0 y hy, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hCg0) hCΨ0) (hDm0 _)
  have hG : Integrable (fun p : 𝕏 × 𝕏 =>
      (tsupport g).indicator (fun _ => (1 : ℝ)) p.1 • 𝕄 (Ek (p.1 - p.2)) (Ψ p.2))
      (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * CΨ)).mono' ((((measurable_const (a := (1 : ℝ))).indicator
      (isClosed_tsupport g).measurableSet).comp measurable_fst).aestronglyMeasurable.smul
      (hmeas2 hEm hΨm))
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
  have hH : Integrable (fun p : 𝕏 × 𝕏 =>
      (tsupport Ψ).indicator (fun _ => (1 : ℝ)) p.2 •
        𝕄 (cliffordCoordinates g p.1) (Ek (p.1 - p.2)))
      (volume.prod volume) := by
    refine (hDm.const_mul (‖𝕄‖ * Cg)).mono' ((((measurable_const (a := (1 : ℝ))).indicator
      (isClosed_tsupport Ψ).measurableSet).comp measurable_snd).aestronglyMeasurable.smul
      (hmeas2 hgm hEm))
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
            ← cliffordCoordinates_apply, hrep x hxL, ← hEkdef,
            ← (𝕄 (cliffordCoordinates g x)).integral_comp_comm hint]
          simp only [hassoc]
        · rw [cliffordCoordinates_apply, image_eq_zero_of_notMem_tsupport hxL, zero_mul, map_zero,
            hgnorm x hxL]
          simp
    _ = ∫ y, ∫ x, 𝕄 (𝕄 (cliffordCoordinates g x) (Ek (x - y))) (Ψ y) :=
        integral_integral_swap
          (f := fun x y => 𝕄 (𝕄 (cliffordCoordinates g x) (Ek (x - y))) (Ψ y)) hF
    _ = 0 := by
        refine integral_eq_zero_of_ae (hH.prod_left_ae.mono fun y hyint => ?_)
        dsimp only
        by_cases hyΨ : y ∈ tsupport Ψ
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
            ((𝕄).flip (Ψ y)).integral_comp_comm hint, hneg, hE y hyΨ, neg_zero, map_zero]
          rfl
        · simp [hΨ0 y hyΨ]

/-- **The annihilator of the functions monogenic outside a compact set** [BDS82, 18.19, Lemma,
p. 158], sufficiency, for a continuous density, `n + 1 ≥ 2`: let `K ⊆ ω` be compact and open,
`g` continuous with compact support off `ω`, with `∫ g(x) E(a − x) dx = 0` for every `a ∈ ω`.
Then `∫ g f = 0` for every `f` monogenic of class `C¹` on `ℝ^{n+1} ∖ K` with `f → 0` at
infinity. As in the source: outside a cutoff `φ`, `1` near `K` and supported in `ω`,
`f = E ⋆ D((1 − φ) f)` (Cauchy's formula outside a compact set, [BDS82, 17.15]), and
`D((1 − φ) f)` lives in `ω`; Fubini. -/
theorem integral_mul_eq_zero_of_tendsto (hn : 2 ≤ n + 1) {K ω : Set 𝕏}
    (hK : IsCompact K) (hω : IsOpen ω) (hKω : K ⊆ ω)
    {g : 𝕏 → 𝔸}
    (hg : Continuous (cliffordCoordinates g)) (hgs : HasCompactSupport g)
    (hgω : Disjoint (tsupport g) ω)
    (hE : ∀ a ∈ ω,
      ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a - x)) x = 0)
    {f : 𝕏 → 𝔸}
    (hf : CliffordContDiffOn 1 f Kᶜ) (hD : EqOn (smoothDirac f) 0 Kᶜ)
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0 := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  -- the cutoff `1 − φ`
  obtain ⟨δ, hδ, -, φ, hφc, hφcpt, hφω, -, hφ1⟩ := exists_contDiff_cutoff hK hω hKω
  set H := tsupport φ
  have hH : IsCompact H := hφcpt.isCompact
  have hKH : K ⊆ H := fun y hy => subset_tsupport φ (by
    rw [Function.mem_support, hφ1 y (self_subset_thickening hδ K hy)]; exact one_ne_zero)
  have hψc := (contDiff_const (c := (1 : ℝ))).sub hφc
  have hψ0 : ∀ y ∈ thickening δ K, 1 - φ y = 0 := fun y hy => by rw [hφ1 y hy, sub_self]
  have hψ1 : ∀ y ∉ H, 1 - φ y = 1 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, sub_zero]
  have hψK : tsupport (fun y => 1 - φ y) ⊆ Kᶜ := fun y hy hyK => by
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hy
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ K hyK)] with z hz
      using hψ0 z hz
  -- `f` is smooth off `K`, and `(1 − φ) f` everywhere
  obtain ⟨hfs, -⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hKo).1
    (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn hKo hf hD)
  have hψf : CliffordSmoothOn (fun y => (1 - φ y) • f y) univ := by
    rw [cliffordSmoothOn_iff]
    exact (contDiff_infty.2 fun m => contDiff_cliffordCoordinates_smul_of_tsupport_subset hψc hKo
      hψK (hfs.cliffordContDiffOn m)).contDiffOn
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : 𝕏 → ℭ,
      Ψ = cliffordCoordinates (smoothDirac fun y => (1 - φ y) • f y) := ⟨_, rfl⟩
  have hΨc : Continuous Ψ := by
    rw [hΨdef, ← continuousOn_univ]
    exact (cliffordSmoothOn_iff.1 (hψf.smoothDirac isOpen_univ)).continuousOn
  have hΨH : ∀ y ∉ H, Ψ y = 0 := fun y hy => by
    have hev : (fun y => (1 - φ y) • f y) =ᶠ[𝓝 y] f := by
      filter_upwards [hH.isClosed.isOpen_compl.mem_nhds hy] with z hz
      rw [hψ1 z hz, one_smul]
    rw [hΨdef, cliffordCoordinates_apply, smoothDirac_congr_of_eventuallyEq hev,
      hD (fun h => hy (hKH h)), Pi.zero_apply, map_zero]
  have hΨs : HasCompactSupport Ψ := HasCompactSupport.intro hH fun y hy => hΨH y hy
  have hΨω : tsupport Ψ ⊆ ω := (closure_minimal (s := Function.support Ψ)
    (fun y hy => by_contra fun hy' => (Function.mem_support.1 hy) (hΨH y hy'))
    hH.isClosed).trans hφω
  refine integral_mul_eq_zero_of_eq_integral_fundamentalSolution hg hgs hΨc hΨs
    (fun y hy => hE y (hΨω hy)) fun x hx => ?_
  have hxH : x ∉ H := fun h => hgω.ne_of_mem hx (hφω h) rfl
  rw [cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_isCompact hK hH
    isOpen_thickening (self_subset_thickening hδ K) (hψc.of_le (by simp)) hψ0 hψ1 hf hD hlim hxH]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hΨdef, cliffordCoordinates_apply, cliffordMulCoord_apply]

/-- The Cauchy kernel `x ↦ E(a − x)` with pole `a ∈ K` is monogenic of class `C¹` off `K` and
vanishes at infinity, `n + 1 ≥ 2`: it lies in the source's `M̃(ℝ^{n+1} ∖ K)` [BDS82, 18.19,
p. 158]. -/
theorem fundamentalSolution_sub_mem_of_mem (hn : 2 ≤ n + 1) {K : Set 𝕏}
    {a : 𝕏} (ha : a ∈ K) :
    CliffordContDiffOn 1 (fun x => fundamentalSolution (n + 1) (a - x)) Kᶜ ∧
      EqOn (smoothDirac fun x => fundamentalSolution (n + 1) (a - x)) 0 Kᶜ ∧
      Tendsto (cliffordCoordinates fun x => fundamentalSolution (n + 1) (a - x))
        (cocompact _) (𝓝 0) := by
  obtain ⟨c, hcdef⟩ : ∃ c : 𝔸,
      c = ((sphereMeasure (n + 1)).real univ)⁻¹ • (1 : 𝔸) :=
    ⟨_, rfl⟩
  have hEa : (fun x => fundamentalSolution (n + 1) (a - x)) =
      fun x => cauchyKernel (n + 1) (x - a) * c := by
    funext x
    rw [fundamentalSolution, ← neg_sub x a, cauchyKernel_neg, smul_neg, neg_smul, neg_neg,
      hcdef, mul_smul_comm, mul_one]
  have hsub : Kᶜ ⊆ {a}ᶜ := fun x hx h' => hx (h' ▸ ha)
  refine ⟨?_, ?_, ?_⟩
  · rw [hEa]
    exact (show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub_mul a c).mono hsub
  · rw [hEa]
    exact (smoothDirac_cauchyKernel_sub_mul a c).mono hsub
  · have h := (tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn).comp
      (Homeomorph.subLeft a).isClosedEmbedding.tendsto_cocompact
    exact h

/-- **The annihilator of the functions monogenic outside a compact set** [BDS82, 18.19, Lemma,
p. 158], the first step of necessity, `n + 1 ≥ 2`: if `∫ g f = 0` for every `f` monogenic of
class `C¹` off the compact `K` with `f → 0` at infinity, then `∫ g(x) E(a − x) dx = 0` for every
`a ∈ K`, i.e. `g ⋆ E = 0` on `K`, by `f = E(a − ·)`. -/
theorem integral_mul_fundamentalSolution_eq_zero_of_mem (hn : 2 ≤ n + 1)
    {K : Set 𝕏} {g : 𝕏 → 𝔸}
    (h : ∀ f : 𝕏 → 𝔸,
      CliffordContDiffOn 1 f Kᶜ → EqOn (smoothDirac f) 0 Kᶜ →
        Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) →
          ∫ x, cliffordCoordinates (fun x => g x * f x) x = 0)
    {a : 𝕏} (ha : a ∈ K) :
    ∫ x, cliffordCoordinates (fun x => g x * fundamentalSolution (n + 1) (a - x)) x = 0 :=
  let ⟨h1, h2, h3⟩ := fundamentalSolution_sub_mem_of_mem hn ha
  h _ h1 h2 h3

end CliffordAnalysis

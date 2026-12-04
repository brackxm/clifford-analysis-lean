/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierDistributionIntegral

/-!
# The boundary value of the split Laplace transform of a tempered distribution

[BDS82, 31.13, p. 261]: for `T ∈ S*_(1)(ℝᵐ; A)` without support condition, written
`T = T₁ + T₂` with `T₂` of compact support, "`FT(x⃗) = FT₁(x⃗) + FT₂(x⃗)` is the
`S*_(1)`-boundary value of the function `LT`" given by `LT₁ ± ½ FT₂` on `ℝ^{m+1}_±`. Here, tested
against a real test function `φ`, for `T` tempered of finite order split by a cut-off `α`
(`cliffordLaplaceDistSplit`, `Transform/LaplaceDistributionSplit.lean`):

* `continuous_integral_smul_of_continuous` — `y ↦ ∫ φ(x) g(y, x) dx` is continuous for `g`
  continuous;
* `tendsto_integral_smul_cliffordLaplaceDistSplit_jump` — **`BV LT = FT`, tested against `φ`**:
  `∫ φ(x) [LT(y, x) − LT(−y, x)] dx → ⟨T, φF⟩` as `y → 0+`, the jump of `LT₁` giving
  `⟨T, α φF⟩` (31.11) and that of `± ½ FT₂` giving `∫ φ(x) FT₂(0, x) dx = ⟨T, (1 − α) φF⟩` (30.16,
  `integral_smul_cliffordFourierDist_zero`).

## Deviations from the source

* `T` is a tempered functional of finite order, `T₁ = T(α ·)` and `T₂ = T((1 − α) ·)`, `φ` real,
  smooth with compact support; the boundary value is the limit of the tested jumps, not a limit in
  `S*`, and `⟨FT, φ⟩` is read as `⟨T, φF⟩`. For functions the pointwise statement is
  `tendsto_cliffordLaplaceSplit_jump`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The tested transforms of a continuous function are continuous**: for `φ` real, continuous
with compact support and `g` continuous, `y ↦ ∫ φ(x) g(y, x) dx` is continuous. -/
theorem continuous_integral_smul_of_continuous {φ : EuclideanPoint n → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {g : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hg : Continuous g) : Continuous fun y : ℝ => ∫ x, φ x • g (y, x) := by
  have hc : Continuous (fun (y : ℝ) (x : EuclideanPoint n) => φ x • g (y, x)).uncurry :=
    (hφ.comp continuous_snd).smul (hg.comp (continuous_fst.prodMk continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := volume) hc hφc.isCompact
  refine h.congr fun y => ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- **The boundary value of the split transform is `FT`, tested against `φ`** [BDS82, 31.13,
p. 261]: for `T` tempered of order `k` without support condition, split by `α` into
`T₁ = T(α ·)` and `T₂ = T((1 − α) ·)`, and `φ` a real test function,
`∫ φ(x) [LT(y, x) − LT(−y, x)] dx → ⟨T, φF⟩` as `y → 0+`, `LT = LT₁ ± ½ FT₂`
(`cliffordLaplaceDistSplit`): the jump of `LT₁` tends to `⟨T, α φF⟩` (31.11,
`tendsto_integral_smul_cliffordLaplaceDist_jump`), that of `± ½ FT₂` to `∫ φ FT₂(0, ·) =
⟨T, (1 − α) φF⟩` (30.16, `integral_smul_cliffordFourierDist_zero`). -/
theorem tendsto_integral_smul_cliffordLaplaceDistSplit_jump
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) {r : ℝ}
    (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1)
    {φ : EuclideanPoint n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun y => ∫ x, φ x • (𝔈 (cliffordLaplaceDistSplit T α (y, x)) -
      𝔈 (cliffordLaplaceDistSplit T α (-y, x)))) (𝓝[>] 0)
      (𝓝 (T (boundaryFourierScalar φ))) := by
  have hφ0 := hφ.continuous
  have hα1' : ∀ t, max r ρ ≤ euclideanNorm t → α t = 1 := fun t ht =>
    hα1 t ((le_max_left _ _).trans ht)
  obtain ⟨C', hT₂⟩ := exists_isFiniteOrderFunctional_cutoff_compl hT hα hαb
    (lt_max_of_lt_right hρ) le_rfl hα1'
  set T₂ : (EuclideanPoint n → EuclideanCliffordCoordinates n) →
    EuclideanCliffordCoordinates n := fun w => T fun t => (1 - α t) • w t
  have hF2 : Continuous fun p => 𝔈 (cliffordFourierDist T₂ p) :=
    continuous_cliffordFourierDist (fun _ _ h₁ h₂ => hT₂.map_sub h₁ h₂) hT₂.norm_le
  set g : ℝ → EuclideanCliffordCoordinates n := fun y =>
    ∫ x, φ x • 𝔈 (cliffordFourierDist T₂ (y, x))
  have hg : Continuous g := continuous_integral_smul_of_continuous hφ0 hφc hF2
  have hg0 : g 0 = T₂ (boundaryFourierScalar φ) :=
    integral_smul_cliffordFourierDist_zero hT₂ hφ0 hφc
  have hJ := tendsto_integral_smul_cliffordLaplaceDist_jump hT hα hρ hα0 hαb hφ hφc
  have hgy : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgny : Tendsto (fun y => g (-y)) (𝓝[>] 0) (𝓝 (g 0)) := by
    have h' := ((hg.comp continuous_neg).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Function.comp_apply, neg_zero] at h'
    exact h'
  have hlim := hJ.add ((hgy.add hgny).const_smul (1 / 2 : ℝ))
  have hΨ := (isRapidlyDecreasing_boundaryFourierScalar hφ hφc).1
  have htarget : T (fun t => α t • boundaryFourierScalar φ t) + (1 / 2 : ℝ) • (g 0 + g 0) =
      T (boundaryFourierScalar φ) := by
    rw [hg0, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    change T (fun t => α t • boundaryFourierScalar φ t) +
      T (fun t => (1 - α t) • boundaryFourierScalar φ t) = T (boundaryFourierScalar φ)
    rw [← hT.map_add (w₁ := fun t => α t • boundaryFourierScalar φ t)
      (w₂ := fun t => (1 - α t) • boundaryFourierScalar φ t) (hα.smul hΨ)
      ((contDiff_const.sub hα).smul hΨ)]
    congr 1
    funext t
    simp only [Pi.add_apply]
    rw [← add_smul, add_sub_cancel, one_smul]
  rw [← htarget]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hcU : Continuous fun x : EuclideanPoint n => 𝔈 (cliffordLaplaceUpperDist T α (y, x)) :=
    (contDiffOn_ckCoordinates_cliffordLaplaceUpperDist hT hα hρ hα0 hαb).continuousOn
      |>.comp_continuous (continuous_const.prodMk continuous_id) fun _ => hy
  have hcL : Continuous fun x : EuclideanPoint n => 𝔈 (cliffordLaplaceLowerDist T α (-y, x)) :=
    (contDiffOn_ckCoordinates_cliffordLaplaceLowerDist hT hα hρ hα0 hαb).continuousOn
      |>.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
        show -y < 0 from neg_lt_zero.2 hy
  have hcF : ∀ z : ℝ, Continuous fun x : EuclideanPoint n => 𝔈 (cliffordFourierDist T₂ (z, x)) :=
    fun z => hF2.comp (continuous_const.prodMk continuous_id)
  have hint : ∀ {h : EuclideanPoint n → EuclideanCliffordCoordinates n}, Continuous h →
      Integrable fun x => φ x • h x := fun hh =>
    (hφ0.smul hh).integrable_of_hasCompactSupport hφc.smul_right
  have hpt : ∀ x, φ x • (𝔈 (cliffordLaplaceDistSplit T α (y, x)) -
      𝔈 (cliffordLaplaceDistSplit T α (-y, x))) =
      (φ x • 𝔈 (cliffordLaplaceUpperDist T α (y, x)) -
        φ x • 𝔈 (cliffordLaplaceLowerDist T α (-y, x))) +
      (1 / 2 : ℝ) • (φ x • 𝔈 (cliffordFourierDist T₂ (y, x)) +
        φ x • 𝔈 (cliffordFourierDist T₂ (-y, x))) := fun x => by
    have hny : ¬ (0 < -y) := not_lt.2 (neg_nonpos.2 hy.le)
    have h1 : 0 < (y, x).1 := hy
    have h2 : ¬ 0 < (-y, x).1 := hny
    simp only [cliffordLaplaceDistSplit, h1, h2, ↓reduceIte, map_add, map_sub, map_smul,
      smul_add, smul_sub]
    module
  have hA : Integrable fun x => φ x • 𝔈 (cliffordLaplaceUpperDist T α (y, x)) -
      φ x • 𝔈 (cliffordLaplaceLowerDist T α (-y, x)) := (hint hcU).sub (hint hcL)
  have hB : Integrable fun x => φ x • 𝔈 (cliffordFourierDist T₂ (y, x)) +
      φ x • 𝔈 (cliffordFourierDist T₂ (-y, x)) := (hint (hcF y)).add (hint (hcF (-y)))
  have hB' : Integrable fun x => (1 / 2 : ℝ) • (φ x • 𝔈 (cliffordFourierDist T₂ (y, x)) +
      φ x • 𝔈 (cliffordFourierDist T₂ (-y, x))) := hB.smul (1 / 2 : ℝ)
  simp_rw [hpt]
  rw [integral_add hA hB', integral_smul, integral_add (hint (hcF y)) (hint (hcF (-y)))]
  congr 1
  simp_rw [smul_sub]

end CliffordAnalysis

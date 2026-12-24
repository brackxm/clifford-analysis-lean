/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HardyHpHalfSpace
public import ClassicalAnalysis.Lp.WeakLpLimitEuclidean

/-!
# The Poisson representation of `Hᵖ(ℝ₊^{m+1})`, `1 < p < ∞`

For `F ∈ Hᵖ(ℝ₊^{m+1})` (`Hardy/HardyHpHalfSpace.lean`), `1 < p < ∞`, whose slices satisfy the
semigroup property `F(·, x₀ + s) = P_s ∗ F(·, x₀)` (`x₀, s > 0`)
:

* `IsHardyHpUpperHS.exists_poisson_of_semigroup` — **`F = P[F⁺]`** for some `F⁺ ∈ Lᵖ(ℝᵐ)`;
* `IsHardyHpUpperHS.poisson_representation_of_semigroup` — moreover **`‖F‖_{Hᵖ} = ‖F⁺‖_p`**,
  **`F(·, x₀) → F⁺` in `Lᵖ`** as `x₀ → 0⁺`, and `F⁺` is unique almost everywhere;
* `IsHardyUpperHS.poisson_representation` — the hypothesis holds on `H²(ℝ₊^{m+1})`
  (`IsHardyUpperHS.eq_integral_poisson_add`), so at `p = 2` the representation is unconditional.

## The argument

The real coordinates of the slices `F(·, x₀)` in a basis of `ℂ_{m+1}` are bounded in `Lᵖ`; along an
ultrafilter finer than `x₀ → 0⁺` they have weak limits `h_k ∈ Lᵖ` tested on `L^q`
(`ClassicalAnalysis.exists_ultrafilter_tendsto_integral_mul_euclidean`). The kernel `P_s(x − ·)` is
bounded and integrable, so lies in `L^q`; pairing the semigroup identity
`F(x, x₀ + s) = ∫ P_s(x − y) F(y, x₀) dy` with it and letting `x₀ → 0⁺` along the ultrafilter gives
`F(x, s) = ∫ P_s(x − y) F⁺(y) dy`, `F⁺ = ∑ₖ hₖ bₖ`, by continuity of `F` at `(x, s)`. The norm, the
`Lᵖ` boundary limit and uniqueness follow from the Poisson integral being an approximate identity
in `Lᵖ` (`ClassicalAnalysis.tendsto_eLpNorm_poisson_sub`).

The semigroup property itself holds for every `F ∈ Hᵖ`, `1 < p < ∞`, `m ≥ 1`
(`IsHardyHpUpperHS.eq_integral_poisson_add`, `Hardy/HardyHpSemigroup.lean`), which states the
representation without the hypothesis (`IsHardyHpUpperHS.poisson_representation`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter Topology
open scoped ENNReal

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-- The Poisson kernel `y ↦ P_s(x − y)` is in `L^r` for every real `r ≥ 1`: it is integrable and
bounded. -/
private theorem memLp_halfSpacePoisson_sub {s : ℝ} (hs : 0 < s) (x : 𝔼) {r : ℝ} (hr : 1 ≤ r) :
    MemLp (fun y => halfSpacePoisson m s (x - y)) (ENNReal.ofReal r) := by
  set c : ℝ := Real.Gamma (((m : ℝ) + 1) / 2) / Real.pi ^ (((m : ℝ) + 1) / 2) *
    2 ^ (((m : ℝ) + 1) / 2) * (s / s ^ (m + 1))
  have hb : ∀ y, halfSpacePoisson m s (x - y) ≤ c := fun y => by
    refine (halfSpacePoisson_le hs _).trans ?_
    have h0 : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    simp only [c]
    gcongr
    linarith [norm_nonneg (x - y)]
  have hc : 0 ≤ c := (halfSpacePoisson_pos hs 0).le.trans (by simpa using hb x)
  have hi : Integrable fun y => halfSpacePoisson m s (x - y) :=
    (integrable_halfSpacePoisson hs).comp_sub_left x
  have hm : AEStronglyMeasurable (fun y => halfSpacePoisson m s (x - y)) :=
    hi.aestronglyMeasurable
  have hr0 : 0 < r := by linarith
  refine lt_top_iff_ne_top.2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hr0.le]
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
      hi.2.ne) (?_ : _ ≤ ENNReal.ofReal c ^ (r - 1) * ∫⁻ y, ‖halfSpacePoisson m s (x - y)‖ₑ))
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun y => ?_
  have hy : ‖halfSpacePoisson m s (x - y)‖ₑ ≤ ENNReal.ofReal c := by
    rw [Real.eNorm_of_nonneg (halfSpacePoisson_pos hs _).le]
    exact ENNReal.ofReal_le_ofReal (hb y)
  rcases eq_or_ne ‖halfSpacePoisson m s (x - y)‖ₑ 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos hr0]
    exact zero_le
  · have ht : ‖halfSpacePoisson m s (x - y)‖ₑ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
    calc ‖halfSpacePoisson m s (x - y)‖ₑ ^ r
        = ‖halfSpacePoisson m s (x - y)‖ₑ ^ ((r - 1) + 1) := by ring_nf
      _ = ‖halfSpacePoisson m s (x - y)‖ₑ ^ (r - 1) * ‖halfSpacePoisson m s (x - y)‖ₑ := by
        rw [ENNReal.rpow_add _ _ h0 ht, ENNReal.rpow_one]
      _ ≤ _ := by gcongr

/-- **The Poisson representation of `F ∈ Hᵖ(ℝ₊^{m+1})`, `1 < p < ∞`, under the semigroup
property**: if `F(·, x₀ + s) = P_s ∗ F(·, x₀)` for `x₀, s > 0`, then `F = P[F⁺]` on `x₀ > 0` for
some `F⁺ ∈ Lᵖ(ℝᵐ)`, a weak limit of the slices. -/
theorem IsHardyHpUpperHS.exists_poisson_of_semigroup {p : ℝ≥0∞} {F : 𝔼 × ℝ → CliffordC m}
    (hp : 1 < p) (hpt : p ≠ ∞)
    (hF : IsHardyHpUpperHS p F)
    (hsg : ∀ z s, 0 < z → 0 < s → ∀ x,
      F (x, z + s) = ∫ y, halfSpacePoisson m s (x - y) • F (y, z)) :
    ∃ f : 𝔼 → CliffordC m, MemLp f p ∧
      ∀ q : 𝔼 × ℝ, 0 < q.2 → F q = ∫ y, halfSpacePoisson m q.2 (q.1 - y) • f y := by
  set P := p.toReal with hP_def
  have hP : 1 < P := by
    have := ENNReal.toReal_strict_mono hpt hp
    simpa using this
  set Q := P.conjExponent
  have hpq : P.HolderConjugate Q := Real.HolderConjugate.conjExponent hP
  have hPp : ENNReal.ofReal P = p := ENNReal.ofReal_toReal hpt
  have := hpq.symm.ennrealOfReal
  -- coordinates
  set b := Module.finBasis ℝ (CliffordC m)
  set e := b.equivFunL
  set c : Fin (Module.finrank ℝ (CliffordC m)) → CliffordC m →L[ℝ] ℝ := fun k =>
    (ContinuousLinearMap.proj k).comp e.toContinuousLinearMap
  have hc : ∀ k v, c k v = b.repr v k := fun k v => rfl
  have hcb : ∀ k v, ‖c k v‖ ≤ ‖e.toContinuousLinearMap‖ * ‖v‖ := fun k v =>
    (norm_le_pi_norm (e v) k).trans (e.toContinuousLinearMap.le_opNorm v)
  have hopen : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hFc : ∀ q : 𝔼 × ℝ, 0 < q.2 → ContinuousAt F q := fun q hq =>
    hF.1.1.continuousOn.continuousAt (hopen.mem_nhds hq)
  have hslice : ∀ z, 0 < z → Continuous fun x => F (x, z) := fun z hz =>
    continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (f := fun y : 𝔼 => (y, z)) (hFc (x, z) hz)
        (continuous_id.prodMk continuous_const).continuousAt
  -- the bounded family of coordinates
  set g : ℝ → Fin (Module.finrank ℝ (CliffordC m)) → 𝔼 → ℝ := fun z k x =>
    if 0 < z then c k (F (x, z)) else 0
  have hgm : ∀ z k, Measurable (g z k) := fun z k => by
    by_cases hz : 0 < z
    · simp only [g, hz, ite_true]
      exact ((c k).continuous.comp (hslice z hz)).measurable
    · simp only [g, hz, ite_false]
      exact measurable_const
  set M : ℝ≥0∞ := (‖e.toContinuousLinearMap‖₊ : ℝ≥0∞) * hardyNormHS m p F
  have hM : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hF.2.ne
  have hgb : ∀ z k, eLpNorm (g z k) (ENNReal.ofReal P) volume ≤ M := fun z k => by
    rw [hPp]
    by_cases hz : 0 < z
    · simp only [g, hz, ite_true]
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        ((c k).continuous.comp (hslice z hz)).aestronglyMeasurable
        (c := ‖e.toContinuousLinearMap‖₊) (Eventually.of_forall fun x => by
          rw [← NNReal.coe_le_coe]
          push_cast
          exact hcb k (F (x, z))) p).trans ?_
      rw [ENNReal.smul_def, smul_eq_mul]
      exact mul_le_mul_right (eLpNorm_slice_le_hardyNormHS p F hz) _
    · simp only [g, hz, ite_false, eLpNorm_fun_zero]
      exact zero_le
  obtain ⟨U, hU, h, hh, hlim⟩ := exists_ultrafilter_tendsto_integral_mul_euclidean hpq
    (𝓝[>] (0 : ℝ)) g hgm hM hgb
  set f : 𝔼 → CliffordC m := fun y => ∑ k, h k y • b k
  have hhp : ∀ k, MemLp (h k) p := fun k => hPp ▸ (hh k).2.1
  refine ⟨f, ?_, ?_⟩
  · exact memLp_finsetSum _ fun k _ =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b k)).comp_memLp' (hhp k)
  rintro ⟨x, s⟩ (hs : 0 < s)
  have hψ : MemLp (fun y => halfSpacePoisson m s (x - y)) (ENNReal.ofReal Q) :=
    memLp_halfSpacePoisson_sub hs x hpq.symm.lt.le
  have hcoord : ∀ k, c k (F (x, s)) = ∫ y, halfSpacePoisson m s (x - y) * h k y := by
    intro k
    have h1 := hlim k _ hψ
    have h2 : Tendsto (fun z => c k (F (x, z + s))) (U : Filter ℝ) (𝓝 (c k (F (x, s)))) := by
      refine (((c k).continuous.tendsto _).comp ?_).mono_left hU
      have hc' : Continuous fun z : ℝ => (x, z + s) :=
        continuous_const.prodMk (continuous_id.add continuous_const)
      have := ((hFc (x, s) hs).tendsto.comp (hc'.tendsto' 0 (x, s) (by simp)))
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h2 (h1.congr' ?_)
    filter_upwards [hU self_mem_nhdsWithin] with z (hz : 0 < z)
    simp only [g, hz, ite_true]
    have hFz : MemLp (fun y => F (y, z)) (ENNReal.ofReal P) := hPp ▸ hF.memLp hz
    have hint : Integrable fun y => halfSpacePoisson m s (x - y) • F (y, z) :=
      memLp_one_iff_integrable.1 (hψ.smul hFz)
    rw [hsg z s hz hs x, ← (c k).integral_comp_comm hint]
    simp only [map_smul, smul_eq_mul]
  have hint : ∀ k, Integrable fun y => halfSpacePoisson m s (x - y) * h k y := fun k =>
    hψ.integrable_mul ((hh k).2.1)
  calc F (x, s) = ∑ k, c k (F (x, s)) • b k := (b.sum_repr _).symm
    _ = ∑ k, ∫ y, halfSpacePoisson m s (x - y) • (h k y • b k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcoord k, ← integral_smul_const]
        simp only [smul_smul]
    _ = ∫ y, halfSpacePoisson m s (x - y) • f y := by
        rw [← integral_finsetSum _ fun k _ => ?_]
        · simp only [f, Finset.smul_sum]
        · simpa only [smul_smul] using (hint k).smul_const (b k)

/-- **The Poisson representation of `F ∈ Hᵖ(ℝ₊^{m+1})`, `1 < p < ∞`, under the semigroup
property**, with the norm and the boundary value: `F = P[F⁺]` for a unique `F⁺ ∈ Lᵖ(ℝᵐ)`,
`‖F‖_{Hᵖ} = ‖F⁺‖_p`, and `F(·, x₀) → F⁺` in `Lᵖ` as `x₀ → 0⁺`. -/
theorem IsHardyHpUpperHS.poisson_representation_of_semigroup {p : ℝ≥0∞} {F : 𝔼 × ℝ → CliffordC m}
    (hp : 1 < p) (hpt : p ≠ ∞)
    (hF : IsHardyHpUpperHS p F)
    (hsg : ∀ z s, 0 < z → 0 < s → ∀ x,
      F (x, z + s) = ∫ y, halfSpacePoisson m s (x - y) • F (y, z)) :
    ∃ f : 𝔼 → CliffordC m, MemLp f p ∧
      (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = ∫ y, halfSpacePoisson m q.2 (q.1 - y) • f y) ∧
      hardyNormHS m p F = eLpNorm f p volume ∧
      Tendsto (fun z => eLpNorm (fun x => F (x, z) - f x) p volume) (𝓝[>] 0) (𝓝 0) ∧
      ∀ f' : 𝔼 → CliffordC m, MemLp f' p →
        (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = ∫ y, halfSpacePoisson m q.2 (q.1 - y) • f' y) →
          f' =ᵐ[volume] f := by
  obtain ⟨f, hf, hFf⟩ := hF.exists_poisson_of_semigroup hp hpt hsg
  obtain ⟨hn, ht⟩ := hardyNormHS_eq_and_tendsto_of_poisson hp.le hpt hf hFf
  refine ⟨f, hf, hFf, hn, ht, fun f' hf' hFf' => ae_eq_of_poisson_eq hp.le hpt hf' hf
    fun z hz x => ?_⟩
  rw [← hFf' (x, z) hz, hFf (x, z) hz]

/-- **The Poisson representation on `H²(ℝ₊^{m+1})`**, unconditionally: the semigroup property
holds there (`IsHardyUpperHS.eq_integral_poisson_add`), `m ≥ 1`. -/
theorem IsHardyUpperHS.poisson_representation {F : 𝔼 × ℝ → CliffordC m}
    (hm : 0 < m) (hF : IsHardyUpperHS F) :
    ∃ f : 𝔼 → CliffordC m, MemLp f 2 ∧
      (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = ∫ y, halfSpacePoisson m q.2 (q.1 - y) • f y) ∧
      hardyNormHS m 2 F = eLpNorm f 2 volume ∧
      Tendsto (fun z => eLpNorm (fun x => F (x, z) - f x) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
      ∀ f' : 𝔼 → CliffordC m, MemLp f' 2 →
        (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = ∫ y, halfSpacePoisson m q.2 (q.1 - y) • f' y) →
          f' =ᵐ[volume] f :=
  (isHardyHpUpperHS_two_iff.2 hF).poisson_representation_of_semigroup
    (by norm_num : (1 : ℝ≥0∞) < 2)
    ENNReal.ofNat_ne_top fun _ _ hz hs x => hF.eq_integral_poisson_add hm hz hs x

end CliffordAnalysis

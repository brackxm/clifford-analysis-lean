/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HardyHpMollification
public import CliffordAnalysis.Hardy.HardyHpRepresentation
public import CliffordAnalysis.Hardy.MultivectorHarmonicConjugate
public import CliffordAnalysis.Harmonic.HalfSpaceLiouville

/-!
# The semigroup property of `Hᵖ(ℝ₊^{m+1})`, `1 < p < ∞`

For `F ∈ Hᵖ(ℝ₊^{m+1})` (`Hardy/HardyHpHalfSpace.lean`), `1 < p < ∞`, `m ≥ 1`
(the bounded-harmonic route):

* `IsHardyHpUpperHS.eq_integral_poisson_add` — **the semigroup property**
  `F(x̲, x₀ + s) = ∫ P_s(x̲ − y) F(y, x₀) dy` for `x₀, s > 0`;
* `IsHardyHpUpperHS.poisson_representation` — hence, unconditionally, **`F = P[F⁺]`** for a unique
  `F⁺ ∈ Lᵖ(ℝᵐ)`, `‖F‖_{Hᵖ} = ‖F⁺‖_p`, and `F(·, x₀) → F⁺` in `Lᵖ`
  (`IsHardyHpUpperHS.poisson_representation_of_semigroup`, `Hardy/HardyHpRepresentation.lean`);
* `IsHardyHpUpperHS.ae_tendsto_nontangential` — **`F⁺` is the non-tangential limit of `F`**
  almost everywhere (`ClassicalAnalysis.ae_tendsto_integral_halfSpacePoisson_nontangential`).

## The argument

`F` is only `C¹`, so it is first mollified in `x̲` by a test function `ψ`: `ψ ⋆ F` is `C²` and
harmonic (`Hardy/HardyHpMollification.lean`) and bounded by Hölder, `‖ψ ⋆ F‖ ≤ ‖ψ‖_q ‖F‖_{Hᵖ}`. The
Poisson integral of an `Lᵖ` function is continuous and harmonic on `x₀ > 0` (the locally uniform
limit of the Poisson integrals of compactly supported continuous approximants, which are
harmonic as Poisson integrals of `L²` functions), and tends to the boundary value at points of
continuity of bounded data (`tendsto_integral_halfSpacePoisson_of_continuousAt`). So for fixed
`x₀` the difference `(ψ ⋆ F)(·, x₀ + s) − P_s ∗ (ψ ⋆ F)(·, x₀)` is bounded and harmonic on `s > 0`,
continuous on `s ≥ 0` and zero at `s = 0`, hence zero (`eq_zero_of_harmonic_halfSpace`: odd
reflection and Liouville). By Fubini both sides are mollifications of the continuous functions
`F(·, x₀ + s)` and `P_s ∗ F(·, x₀)`, and normed bumps of radius `→ 0` recover them.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter Topology Metric InnerProductSpace
open scoped ENNReal Convolution

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

local notation "L2" => Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

/-! ## The Poisson integral of an `Lᵖ` function -/

/-- The Poisson integral `P[g](x̲, x₀) = ∫ P_{x₀}(x̲ − y) g(y) dy`. -/
private def poissonHS (g : 𝔼 → CliffordC m) (q : 𝔼 × ℝ) : CliffordC m :=
  ∫ y, halfSpacePoisson m q.2 (q.1 - y) • g y

/-- `P_s(v) ≤ k δ^{−m}` for `s ≥ δ > 0`. -/
private theorem halfSpacePoisson_le_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) (v : 𝔼) :
    halfSpacePoisson m s v ≤ Real.Gamma (((m : ℝ) + 1) / 2) / Real.pi ^ (((m : ℝ) + 1) / 2) *
      2 ^ (((m : ℝ) + 1) / 2) * (δ ^ m)⁻¹ := by
  have hs0 : 0 < s := hδ.trans_le hs
  refine (halfSpacePoisson_le hs0 v).trans ?_
  have h0 : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  gcongr
  exact (div_add_pow_le_inv_pow hs0 (norm_nonneg v)).trans (by gcongr)

/-- `‖P_s(x − ·)‖_r ≤ C` uniformly in `x` and `s ≥ δ`, for `r ≥ 1`. -/
private theorem exists_eLpNorm_halfSpacePoisson_sub_le {δ : ℝ} (hδ : 0 < δ) {r : ℝ}
    (hr : 1 ≤ r) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s, δ ≤ s → ∀ x : 𝔼,
      eLpNorm (fun y => halfSpacePoisson m s (x - y)) (ENNReal.ofReal r) volume ≤ C := by
  set c : ℝ := Real.Gamma (((m : ℝ) + 1) / 2) / Real.pi ^ (((m : ℝ) + 1) / 2) *
      2 ^ (((m : ℝ) + 1) / 2) * (δ ^ m)⁻¹
  have hr0 : 0 < r := by linarith
  have hct : ENNReal.ofReal c ^ (r - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  refine ⟨(ENNReal.ofReal c ^ (r - 1)) ^ (1 / r),
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hct, fun s hs x => ?_⟩
  have hs0 : 0 < s := hδ.trans_le hs
  have hi : Integrable fun y => halfSpacePoisson m s (x - y) :=
    (integrable_halfSpacePoisson hs0).comp_sub_left x
  have h1 : ∫⁻ y, ‖halfSpacePoisson m s (x - y)‖ₑ = 1 := by
    rw [lintegral_congr fun y => Real.eNorm_of_nonneg (halfSpacePoisson_pos hs0 _).le,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun y => (halfSpacePoisson_pos hs0 _).le),
      integral_sub_left_eq_self (halfSpacePoisson m s) volume x, integral_halfSpacePoisson hs0,
      ENNReal.ofReal_one]
  have hpt : ∀ y, ‖halfSpacePoisson m s (x - y)‖ₑ ^ r ≤
      ENNReal.ofReal c ^ (r - 1) * ‖halfSpacePoisson m s (x - y)‖ₑ := fun y => by
    have hy : ‖halfSpacePoisson m s (x - y)‖ₑ ≤ ENNReal.ofReal c := by
      rw [Real.eNorm_of_nonneg (halfSpacePoisson_pos hs0 _).le]
      exact ENNReal.ofReal_le_ofReal (halfSpacePoisson_le_of_le hδ hs _)
    rcases eq_or_ne ‖halfSpacePoisson m s (x - y)‖ₑ 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos hr0]
      exact zero_le
    · have ht : ‖halfSpacePoisson m s (x - y)‖ₑ ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
      calc ‖halfSpacePoisson m s (x - y)‖ₑ ^ r
          = ‖halfSpacePoisson m s (x - y)‖ₑ ^ ((r - 1) + 1) := by ring_nf
        _ = ‖halfSpacePoisson m s (x - y)‖ₑ ^ (r - 1) * ‖halfSpacePoisson m s (x - y)‖ₑ := by
          rw [ENNReal.rpow_add _ _ h0 ht, ENNReal.rpow_one]
        _ ≤ _ := by gcongr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
    hi.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
  gcongr
  calc ∫⁻ y, ‖halfSpacePoisson m s (x - y)‖ₑ ^ r
      ≤ ∫⁻ y, ENNReal.ofReal c ^ (r - 1) * ‖halfSpacePoisson m s (x - y)‖ₑ := lintegral_mono hpt
    _ = _ := by rw [lintegral_const_mul' _ _ hct, h1, mul_one]

/-- `P_s(x − ·) ∈ L^r`, `r ≥ 1`. -/
private theorem memLp_halfSpacePoisson_sub' {s : ℝ} (hs : 0 < s) (x : 𝔼) {r : ℝ} (hr : 1 ≤ r) :
    MemLp (fun y => halfSpacePoisson m s (x - y)) (ENNReal.ofReal r) := by
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_halfSpacePoisson_sub_le (m := m) hs hr
  exact (hb s le_rfl x).trans_lt hC.lt_top

/-- **Hölder for the Poisson integral**: `‖P_s ∗ g(x)‖ ≤ ‖P_s(x − ·)‖_Q ‖g‖_P`. -/
private theorem enorm_poisson_le {P Q : ℝ} (hPQ : P.HolderConjugate Q) {g : 𝔼 → CliffordC m}
    (hg : AEStronglyMeasurable g) (s : ℝ) (x : 𝔼) :
    ‖∫ y, halfSpacePoisson m s (x - y) • g y‖ₑ ≤
      eLpNorm (fun y => halfSpacePoisson m s (x - y)) (ENNReal.ofReal Q) volume *
        eLpNorm g (ENNReal.ofReal P) volume := by
  have : ENNReal.HolderTriple (ENNReal.ofReal Q) (ENNReal.ofReal P) 1 := hPQ.symm.ennrealOfReal
  have hPm : AEStronglyMeasurable (fun y => halfSpacePoisson m s (x - y)) :=
    ((measurable_halfSpacePoisson s).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal Q) (q := ENNReal.ofReal P) (r := 1)
    hPm hg
  rwa [eLpNorm_one_eq_lintegral_eNorm (hPm.smul hg)] at h

/-- `P_s(x − ·) g` is integrable for `g ∈ L^P`. -/
private theorem integrable_poisson_smul {P Q : ℝ} (hPQ : P.HolderConjugate Q)
    {g : 𝔼 → CliffordC m} (hg : MemLp g (ENNReal.ofReal P)) {s : ℝ} (hs : 0 < s) (x : 𝔼) :
    Integrable fun y => halfSpacePoisson m s (x - y) • g y := by
  have : ENNReal.HolderTriple (ENNReal.ofReal Q) (ENNReal.ofReal P) 1 := hPQ.symm.ennrealOfReal
  exact memLp_one_iff_integrable.1 ((memLp_halfSpacePoisson_sub' hs x hPQ.symm.lt.le).smul hg)

/-- **The Poisson integral of `g ∈ Lᵖ`, `1 < p < ∞`, is continuous and harmonic** on `x₀ > 0`, in
mathlib's sense after any real-linear functional, in the coordinates of `ℝ^{m+1}`: the locally
uniform limit of the Poisson integrals of compactly supported continuous approximants, harmonic
as Poisson integrals of `L²` functions (`isHarmonicHardyHS_poissonL2`). -/
private theorem continuousOn_harmonic_poissonHS (hm : 0 < m) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ∞) {g : 𝔼 → CliffordC m} (hg : MemLp g p) :
    ContinuousOn (poissonHS g) {q | 0 < q.2} ∧ ∀ ℓ : CliffordC m →L[ℝ] ℝ,
      HarmonicOnNhd (fun y => ℓ (poissonHS g (halfSpaceCoordEquiv m y))) {y | 0 < y 0} := by
  set P := p.toReal
  have hP : 1 < P := by simpa using ENNReal.toReal_strict_mono hpt hp
  set Q := P.conjExponent
  have hPQ : P.HolderConjugate Q := Real.HolderConjugate.conjExponent hP
  have hPp : ENNReal.ofReal P = p := ENNReal.ofReal_toReal hpt
  have hS : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  -- compactly supported continuous approximants
  have hex : ∀ k : ℕ, ∃ g' : 𝔼 → CliffordC m, HasCompactSupport g' ∧
      eLpNorm (g - g') p volume ≤ (k : ℝ≥0∞)⁻¹ ∧ Continuous g' ∧ MemLp g' p :=
    fun k => hg.exists_hasCompactSupport_eLpNorm_sub_le hpt
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  choose gk hgkc hgkn hgkcont hgkp using hex
  -- the approximants have harmonic Poisson integrals
  have hharm : ∀ k, ContDiffOn ℝ 2 (poissonHS (gk k)) {q | 0 < q.2} ∧
      ∀ q : 𝔼 × ℝ, 0 < q.2 → halfSpaceLaplacian (poissonHS (gk k)) q = 0 := fun k => by
    have h2 : MemLp (gk k) 2 := (hgkcont k).memLp_of_hasCompactSupport (hgkc k)
    have he : ∀ q : 𝔼 × ℝ, 0 < q.2 → poissonL2 m (h2.toLp (gk k)) q = poissonHS (gk k) q :=
      fun q _ => integral_congr_ae (by
        filter_upwards [h2.coeFn_toLp] with y hy
        rw [hy])
    obtain ⟨hC, hΔ, -⟩ := isHarmonicHardyHS_poissonL2 (L := 1) (h2.toLp (gk k))
      (fun q _ => by simp)
    exact ⟨hC.congr fun q hq => (he q hq).symm, fun q hq => by
      rw [← halfSpaceLaplacian_congr he hq]
      exact hΔ q hq⟩
  -- locally uniform convergence on `x₀ > 0`
  have hlim : TendstoLocallyUniformlyOn (fun k => poissonHS (gk k)) (poissonHS g) atTop
      {q : 𝔼 × ℝ | 0 < q.2} := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun q₀ hq₀ => ?_
    have hδ : 0 < q₀.2 / 2 := half_pos hq₀
    obtain ⟨C, hC, hCb⟩ := exists_eLpNorm_halfSpacePoisson_sub_le (m := m) hδ hPQ.symm.lt.le
    have hq₀' : q₀ ∈ {q : 𝔼 × ℝ | q₀.2 / 2 < q.2} := by
      simp only [Set.mem_ofPred_eq]
      linarith [show (0 : ℝ) < q₀.2 from hq₀]
    refine ⟨{q | q₀.2 / 2 < q.2}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_snd).mem_nhds hq₀'), ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun k : ℕ => C * (k : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC)
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 ht) (ENNReal.ofReal (ε / 2))
      (by simpa using half_pos hε)] with k hk q hq
    have hq0 : 0 < q.2 := hδ.trans hq
    have hdiff : poissonHS g q - poissonHS (gk k) q =
        ∫ y, halfSpacePoisson m q.2 (q.1 - y) • (g - gk k) y := by
      simp only [poissonHS, Pi.sub_apply, smul_sub]
      rw [integral_sub (integrable_poisson_smul hPQ (hPp ▸ hg) hq0 q.1)
        (integrable_poisson_smul hPQ (hPp ▸ hgkp k) hq0 q.1)]
    rw [dist_eq_norm, hdiff]
    have hb := (enorm_poisson_le hPQ (hg.aestronglyMeasurable.sub (hgkp k).aestronglyMeasurable)
      q.2 q.1).trans (mul_le_mul' (hCb q.2 hq.le q.1) ((hPp ▸ le_rfl : eLpNorm (g - gk k)
        (ENNReal.ofReal P) volume ≤ eLpNorm (g - gk k) p volume).trans (hgkn k)))
    have h3 := hb.trans hk
    rw [← ofReal_norm] at h3
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    linarith
  refine ⟨hlim.continuousOn (Frequently.of_forall fun k => (hharm k).1.continuousOn), fun ℓ => ?_⟩
  have hΦ : Set.MapsTo (halfSpaceCoordEquiv m) {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0}
      {q : 𝔼 × ℝ | 0 < q.2} := fun y hy => hy
  have hlim' := ℓ.uniformContinuous.comp_tendstoLocallyUniformlyOn
    (hlim.comp _ hΦ (halfSpaceCoordEquiv m).continuous.continuousOn)
  exact harmonicOnNhd_of_tendstoLocallyUniformlyOn (by omega)
    (isOpen_lt continuous_const (by fun_prop))
    (Eventually.of_forall fun k => harmonicOnNhd_comp_halfSpaceCoordEquiv (hharm k).1 (hharm k).2 ℓ)
    hlim'


/-! ## The semigroup property -/

/-- **The semigroup property for the mollified function**: for a test function `ψ`,
`(ψ ⋆ F)(·, z + s) = P_s ∗ (ψ ⋆ F)(·, z)`. The difference `W` of the two sides, as functions of
`(x̲, s)`, is harmonic on `s > 0` (`contDiffOn_two_mollifyHS`, `continuousOn_harmonic_poissonHS`),
bounded (Hölder), continuous up to `s = 0` with zero boundary values
(`tendsto_integral_halfSpacePoisson_of_continuousAt`), hence `0`
(`eq_zero_of_harmonic_halfSpace`). -/
private theorem mollifyHS_add_eq_integral_poisson (hm : 0 < m) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ∞) {F : 𝔼 × ℝ → CliffordC m} (hF : IsHardyHpUpperHS p F) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) {z : ℝ} (hz : 0 < z) {s : ℝ}
    (hs : 0 < s) (x : 𝔼) :
    mollifyHS ψ F (x, s + z) = ∫ y, halfSpacePoisson m s (x - y) • mollifyHS ψ F (y, z) := by
  set P := p.toReal
  have hP : 1 < P := by simpa using ENNReal.toReal_strict_mono hpt hp
  set Q := P.conjExponent
  have hPQ : P.HolderConjugate Q := Real.HolderConjugate.conjExponent hP
  have hPp : ENNReal.ofReal P = p := ENNReal.ofReal_toReal hpt
  set Φ := halfSpaceCoordEquiv m
  -- the shifted function and its mollification
  set Fz : 𝔼 × ℝ → CliffordC m := fun q => F (q.1, q.2 + z)
  have hFz : IsMonogenicHS Fz {q | -z < q.2} := by
    simpa using hF.1.comp_add_snd z
  set G := mollifyHS ψ Fz
  have hG : ∀ q : 𝔼 × ℝ, G q = mollifyHS ψ F (q.1, q.2 + z) := fun q => by
    simp only [G, mollifyHS, Fz, Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.mk_sub_mk]
  have hGc : ContDiffOn ℝ 2 G {q | -z < q.2} := contDiffOn_two_mollifyHS hFz hψ hψc
  have hGΔ : ∀ q : 𝔼 × ℝ, -z < q.2 → halfSpaceLaplacian G q = 0 := fun q hq =>
    halfSpaceLaplacian_mollifyHS hFz hψ hψc hq
  have hGcont : ContinuousOn G {q | -z < q.2} := hGc.continuousOn
  have hFzp : ∀ t, -z < t → MemLp (fun x => Fz (x, t)) p := fun t ht =>
    hF.memLp (show 0 < t + z by linarith)
  set B : ℝ := (eLpNorm ψ (ENNReal.ofReal Q) volume).toReal * (hardyNormHS m p F).toReal
  have hGb : ∀ q : 𝔼 × ℝ, 0 ≤ q.2 → ‖G q‖ ≤ B := fun q hq => by
    refine (norm_mollifyHS_le hPQ hψ.continuous hψc
      (hPp.symm ▸ hFzp q.2 (by linarith))).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hF.2.ne
      (hPp ▸ eLpNorm_slice_le_hardyNormHS p F (show 0 < q.2 + z by linarith)))
      ENNReal.toReal_nonneg
  -- the boundary function `f = (ψ ⋆ F)(·, z)` and its Poisson integral `U`
  set f : 𝔼 → CliffordC m := fun y => G (y, 0)
  have hfc : Continuous f := hGcont.comp_continuous (continuous_id.prodMk continuous_const)
    fun y => show -z < (0 : ℝ) by linarith
  have hfb : ∀ y, ‖f y‖ ≤ B := fun y => hGb (y, 0) le_rfl
  have hfp : MemLp f p := memLp_mollifyHS hFz hψ hψc hp.le hpt (show -z < (0 : ℝ) by linarith)
    (hFzp 0 (by linarith))
  obtain ⟨hUc, hUh⟩ := continuousOn_harmonic_poissonHS hm hp hpt hfp
  set U := poissonHS f
  have hUb : ∀ q : 𝔼 × ℝ, 0 < q.2 → ‖U q‖ ≤ B := fun q hq => by
    have hi : Integrable fun y => halfSpacePoisson m q.2 (q.1 - y) :=
      (integrable_halfSpacePoisson hq).comp_sub_left q.1
    have h1 : ∫ y, halfSpacePoisson m q.2 (q.1 - y) = 1 := by
      rw [integral_sub_left_eq_self (halfSpacePoisson m q.2) volume q.1]
      exact integral_halfSpacePoisson hq
    calc ‖U q‖ ≤ ∫ y, halfSpacePoisson m q.2 (q.1 - y) * B :=
          norm_integral_le_of_norm_le (hi.mul_const B) (Eventually.of_forall fun y => by
            rw [norm_smul, Real.norm_of_nonneg (halfSpacePoisson_pos hq _).le]
            exact mul_le_mul_of_nonneg_left (hfb y) (halfSpacePoisson_pos hq _).le)
      _ = B := by rw [integral_mul_const, h1, one_mul]
  -- `W = G − V`, `V = U` on `x₀ > 0` and `f` on `x₀ ≤ 0`
  set V : 𝔼 × ℝ → CliffordC m := fun q => if 0 < q.2 then U q else f q.1
  set W : 𝔼 × ℝ → CliffordC m := fun q => G q - V q
  have hS : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hVc : ContinuousOn V {q | 0 ≤ q.2} := by
    rintro ⟨x₀, t⟩ (ht : 0 ≤ t)
    rcases ht.lt_or_eq with ht | ht
    · have hV : V =ᶠ[𝓝 (x₀, t)] U := Filter.eventually_of_mem (hS.mem_nhds ht) fun q hq => by
        simp only [V, show 0 < q.2 from hq, ↓reduceIte]
      exact ((hUc.continuousAt (hS.mem_nhds ht)).congr hV.symm).continuousWithinAt
    · subst ht
      have hset : {q : 𝔼 × ℝ | 0 ≤ q.2} = {q | 0 < q.2} ∪ {q | q.2 = 0} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_union, le_iff_lt_or_eq, eq_comm]
      rw [hset, continuousWithinAt_union]
      have hV0 : V (x₀, 0) = f x₀ := by simp [V]
      constructor
      · rw [ContinuousWithinAt, hV0]
        refine (tendsto_integral_halfSpacePoisson_of_continuousAt hfc.aestronglyMeasurable hfb
          hfc.continuousAt).congr' (eventually_nhdsWithin_of_forall fun q hq => ?_)
        simp only [V, show 0 < q.2 from hq, ↓reduceIte, U, poissonHS]
      · refine ((hfc.comp continuous_fst).continuousWithinAt).congr (fun q hq => ?_) hV0
        simp only [V, Function.comp_apply, show q.2 = 0 from hq, lt_irrefl, ↓reduceIte]
  have hWc : ContinuousOn W {q | 0 ≤ q.2} :=
    (hGcont.mono fun q (hq : q ∈ {q : 𝔼 × ℝ | 0 ≤ q.2}) =>
      show -z < q.2 by have : 0 ≤ q.2 := hq; linarith).sub hVc
  have hW0 : ∀ x, W (x, 0) = 0 := fun x => by simp [W, V, f]
  have hWb : ∀ q : 𝔼 × ℝ, 0 ≤ q.2 → ‖W q‖ ≤ 2 * B := fun q hq => by
    refine (norm_sub_le _ _).trans ?_
    have hV : ‖V q‖ ≤ B := by
      by_cases h : 0 < q.2
      · simp only [V, h, ↓reduceIte]; exact hUb q h
      · simp only [V, h, ↓reduceIte]; exact hfb _
    linarith [hGb q hq]
  have hWh : ∀ ℓ : CliffordC m →L[ℝ] ℝ, HarmonicOnNhd (fun y => ℓ (W (Φ y)))
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} := fun ℓ y hy => by
    have h1 := harmonicOnNhd_comp_halfSpaceCoordEquiv
      (hGc.mono fun q (hq : q ∈ {q : 𝔼 × ℝ | 0 < q.2}) =>
        show -z < q.2 by have : 0 < q.2 := hq; linarith)
      (fun q hq => hGΔ q (by linarith)) ℓ y hy
    refine (harmonicAt_congr_nhds ?_).2 (h1.sub (hUh ℓ y hy))
    filter_upwards [(isOpen_lt continuous_const (by fun_prop) :
      IsOpen {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0}).mem_nhds hy] with y' hy'
    have : 0 < (Φ y').2 := hy'
    simp only [W, V, this, ↓reduceIte, map_sub, Pi.sub_apply, Φ]
  -- `W = 0`
  have hW : W (x, s) = 0 := by
    set w := W (x, s)
    let ℓ : CliffordC m →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)
    have h := eq_zero_of_harmonic_halfSpace hm (u := fun q => ℓ (W q)) (hWh ℓ)
      (ℓ.continuous.comp_continuousOn hWc) (fun x => by simp only [hW0, map_zero])
      (M := ‖ℓ‖ * (2 * B)) (fun q hq => by
        rw [← Real.norm_eq_abs]
        exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hWb q hq) (norm_nonneg _)))
      (q := (x, s)) hs.le
    have hw : ‖w‖ ^ 2 = 0 := by
      rw [← h]
      simp only [ℓ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        innerSL_apply_apply, Complex.reCLM_apply, w]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    simpa using hw
  have hGU : G (x, s) = U (x, s) := by
    simpa [W, V, hs, sub_eq_zero] using hW
  rw [hG] at hGU
  rw [hGU]
  simp only [U, poissonHS, f, hG, zero_add]

/-- **The semigroup property of `Hᵖ(ℝ₊^{m+1})`**, `1 < p < ∞`, `m ≥ 1`:
`F(x̲, x₀ + s) = ∫ P_s(x̲ − y) F(y, x₀) dy` for `x₀, s > 0`. Mollified in `x̲` by a test function
it is `mollifyHS_add_eq_integral_poisson`; by Fubini both sides are the mollifications of
`F(·, x₀ + s)` and of `P_s ∗ F(·, x₀)`, continuous functions, which normed bumps of radius
`→ 0` recover (`ContDiffBump.convolution_tendsto_right_of_continuous`). -/
theorem IsHardyHpUpperHS.eq_integral_poisson_add (hm : 0 < m) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ∞) {F : 𝔼 × ℝ → CliffordC m} (hF : IsHardyHpUpperHS p F) {z s : ℝ} (hz : 0 < z)
    (hs : 0 < s) (x : 𝔼) :
    F (x, z + s) = ∫ y, halfSpacePoisson m s (x - y) • F (y, z) := by
  set P := p.toReal
  have hP : 1 < P := by simpa using ENNReal.toReal_strict_mono hpt hp
  set Q := P.conjExponent
  have hPQ : P.HolderConjugate Q := Real.HolderConjugate.conjExponent hP
  have hPp : ENNReal.ofReal P = p := ENNReal.ofReal_toReal hpt
  have hslice : ∀ t, 0 < t → Continuous fun y => F (y, t) := fun t ht =>
    hF.1.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ht
  set g : 𝔼 → CliffordC m := fun y => F (y, z)
  have hgc : Continuous g := hslice z hz
  have hgp : MemLp g (ENNReal.ofReal P) := hPp ▸ hF.memLp hz
  set h : 𝔼 → CliffordC m := fun x => ∫ y, halfSpacePoisson m s (x - y) • g y
  have hhc : Continuous h := by
    have h1 := (continuousOn_harmonic_poissonHS hm hp hpt (hF.memLp hz)).1.comp_continuous
      (continuous_id.prodMk continuous_const : Continuous fun x : 𝔼 => (x, s)) fun _ => hs
    exact h1
  set D : 𝔼 → CliffordC m := fun x => F (x, z + s) - h x
  have hDc : Continuous D := (hslice (z + s) (by linarith)).sub hhc
  -- the mollified identity, after Fubini
  have key : ∀ ψ : 𝔼 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ u, ψ u • D (x - u) = 0 := by
    intro ψ hψ hψc
    have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
    have h1 := mollifyHS_add_eq_integral_poisson hm hp hpt hF hψ hψc hz hs x
    have hL : mollifyHS ψ F (x, s + z) = ∫ u, ψ u • F (x - u, z + s) := by
      simp only [mollifyHS, Prod.mk_sub_mk, sub_zero, add_comm s z]
    -- Fubini on `K(u, y) = ψ(u) P_s(x − y) g(y − u)`
    set K : 𝔼 × 𝔼 → CliffordC m := fun q =>
      ψ q.1 • (halfSpacePoisson m s (x - q.2) • g (q.2 - q.1))
    have hKm : AEStronglyMeasurable K (volume.prod volume) :=
      (hψ.continuous.comp continuous_fst).aestronglyMeasurable.smul
        ((((measurable_halfSpacePoisson s).comp (measurable_const.sub measurable_id)).comp
          measurable_snd).aestronglyMeasurable.smul
          (hgc.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable)
    have hgu : ∀ u, MemLp (fun y => g (y - u)) (ENNReal.ofReal P) := fun u =>
      hgp.comp_measurePreserving (measurePreserving_sub_right volume u)
    set C : ℝ := (eLpNorm (fun y => halfSpacePoisson m s (x - y)) (ENNReal.ofReal Q) volume *
      eLpNorm g (ENNReal.ofReal P) volume).toReal
    have hCt : eLpNorm (fun y => halfSpacePoisson m s (x - y)) (ENNReal.ofReal Q) volume *
        eLpNorm g (ENNReal.ofReal P) volume ≠ ∞ :=
      ENNReal.mul_ne_top (memLp_halfSpacePoisson_sub' hs x hPQ.symm.lt.le).ne hgp.ne
    have hin : ∀ u, ∫ y, ‖halfSpacePoisson m s (x - y) • g (y - u)‖ ≤ C := fun u => by
      have : ENNReal.HolderTriple (ENNReal.ofReal Q) (ENNReal.ofReal P) 1 :=
        hPQ.symm.ennrealOfReal
      have hPm : AEStronglyMeasurable (fun y => halfSpacePoisson m s (x - y)) :=
        ((measurable_halfSpacePoisson s).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
      have hgm : AEStronglyMeasurable (fun y => g (y - u)) :=
        (hgc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      have hb := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal Q) (q := ENNReal.ofReal P)
        (r := 1) hPm hgm
      have he : eLpNorm (fun y => g (y - u)) (ENNReal.ofReal P) volume =
          eLpNorm g (ENNReal.ofReal P) volume :=
        eLpNorm_comp_measurePreserving hgc.aestronglyMeasurable
          (measurePreserving_sub_right volume u)
      rw [eLpNorm_one_eq_lintegral_eNorm (hPm.smul hgm), he] at hb
      rw [integral_norm_eq_lintegral_eNorm (f := fun y => halfSpacePoisson m s (x - y) • g (y - u))
        (hPm.smul hgm)]
      exact ENNReal.toReal_mono hCt hb
    have hK : Integrable K (volume.prod volume) := by
      refine (integrable_prod_iff hKm).2 ⟨Eventually.of_forall fun u =>
        (integrable_poisson_smul hPQ (hgu u) hs x).smul (ψ u), ?_⟩
      refine Integrable.mono' (hψi.norm.mul_const C) hKm.norm.integral_prod_right'
        (Eventually.of_forall fun u => ?_)
      simp only [K, norm_smul]
      rw [integral_const_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by simpa only [← norm_smul] using hin u)
        (norm_nonneg _)
    have hR : ∫ y, halfSpacePoisson m s (x - y) • mollifyHS ψ F (y, z) =
        ∫ u, ψ u • h (x - u) := by
      have hm' : ∀ y, mollifyHS ψ F (y, z) = ∫ u, ψ u • g (y - u) := fun y => by
        simp only [mollifyHS, Prod.mk_sub_mk, sub_zero, g]
      simp_rw [hm', ← integral_smul]
      calc ∫ y, ∫ a, halfSpacePoisson m s (x - y) • ψ a • g (y - a)
          = ∫ y, ∫ a, K (a, y) := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            refine integral_congr_ae (Eventually.of_forall fun a => ?_)
            simp only [K]
            rw [smul_comm]
        _ = ∫ a, ∫ y, K (a, y) := (integral_integral_swap (f := fun u y => K (u, y)) hK).symm
        _ = _ := ?_
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [K, h]
      rw [integral_smul]
      congr 1
      rw [← integral_add_right_eq_self (μ := volume)
        (fun y => halfSpacePoisson m s (x - y) • g (y - u)) u]
      simp only [add_sub_cancel_right, show ∀ y, x - (y + u) = x - u - y from fun y => by abel]
    have hi1 : Integrable fun u => ψ u • F (x - u, z + s) :=
      (hψ.continuous.smul ((hslice (z + s) (by linarith)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (hψc.smul_right)
    have hi2 : Integrable fun u => ψ u • h (x - u) :=
      (hψ.continuous.smul (hhc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (hψc.smul_right)
    simp only [D, smul_sub]
    rw [integral_sub hi1 hi2, ← hL, ← hR, h1, sub_self]
  -- normed bumps of radius `→ 0`
  let φ : ℕ → ContDiffBump (0 : 𝔼) := fun k =>
    ⟨((k : ℝ) + 2)⁻¹, ((k : ℝ) + 1)⁻¹, by positivity, by
      gcongr; linarith⟩
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at this
    exact this
  have hlim := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hDc x
  have h0 : ∀ k, ((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) x = 0 :=
    fun k => by
      rw [convolution_def]
      simpa only [ContinuousLinearMap.lsmul_apply] using
        key _ (φ k).contDiff_normed (φ k).hasCompactSupport_normed
  have hD0 : D x = 0 := tendsto_nhds_unique hlim (by simp only [h0]; exact tendsto_const_nhds)
  exact sub_eq_zero.1 hD0

/-- **The Poisson representation of `Hᵖ(ℝ₊^{m+1})`, `1 < p < ∞`**, `m ≥ 1`: `F = P[F⁺]` for a
unique `F⁺ ∈ Lᵖ(ℝᵐ)`, `‖F‖_{Hᵖ} = ‖F⁺‖_p`, and `F(·, x₀) → F⁺` in `Lᵖ` as `x₀ → 0⁺`; the
semigroup hypothesis of `IsHardyHpUpperHS.poisson_representation_of_semigroup` holds
(`IsHardyHpUpperHS.eq_integral_poisson_add`). -/
theorem IsHardyHpUpperHS.poisson_representation (hm : 0 < m) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ∞) {F : 𝔼 × ℝ → CliffordC m} (hF : IsHardyHpUpperHS p F) :
    ∃ f : 𝔼 → CliffordC m, MemLp f p ∧
      (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = ∫ y, halfSpacePoisson m q.2 (q.1 - y) • f y) ∧
      hardyNormHS m p F = eLpNorm f p volume ∧
      Tendsto (fun z => eLpNorm (fun x => F (x, z) - f x) p volume) (𝓝[>] 0) (𝓝 0) ∧
      ∀ f' : 𝔼 → CliffordC m, MemLp f' p →
        (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = ∫ y, halfSpacePoisson m q.2 (q.1 - y) • f' y) →
          f' =ᵐ[volume] f :=
  hF.poisson_representation_of_semigroup hp hpt fun _ _ hz hs x =>
    hF.eq_integral_poisson_add hm hp hpt hz hs x

/-- **Non-tangential boundary values of `Hᵖ(ℝ₊^{m+1})`**, `1 < p < ∞`, `m ≥ 1`: the boundary value
`F⁺ ∈ Lᵖ` of the representation `F = P[F⁺]` is, for almost every `x₀` and every aperture `α > 0`,
the limit of `F(x̲, x₀')` as `(x̲, x₀') → (x₀, 0)` inside the cone `|x̲ − x₀| < α x₀'`
(`ClassicalAnalysis.ae_tendsto_integral_halfSpacePoisson_nontangential`). -/
theorem IsHardyHpUpperHS.ae_tendsto_nontangential (hm : 0 < m) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ∞) {F : 𝔼 × ℝ → CliffordC m} (hF : IsHardyHpUpperHS p F) :
    ∃ f : 𝔼 → CliffordC m, MemLp f p ∧
      (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = ∫ y, halfSpacePoisson m q.2 (q.1 - y) • f y) ∧
      ∀ᵐ x₀, ∀ α, 0 < α → Tendsto F (𝓝[{q | 0 < q.2 ∧ ‖q.1 - x₀‖ < α * q.2}] (x₀, 0))
        (𝓝 (f x₀)) := by
  obtain ⟨f, hf, hFf, -⟩ := hF.poisson_representation hm hp hpt
  refine ⟨f, hf, hFf, ?_⟩
  filter_upwards [ae_tendsto_integral_halfSpacePoisson_nontangential hf hp.le hpt] with x₀ hx₀ α hα
  exact (hx₀ α hα).congr' (eventually_nhdsWithin_of_forall fun q hq => (hFf q hq.1).symm)

end CliffordAnalysis

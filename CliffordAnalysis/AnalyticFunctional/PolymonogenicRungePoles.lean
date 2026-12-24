/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicRungeInfinity

/-!
# The `(k)`-poles are regular at infinity

[DB80b, §4], in the CK model, the paper's `k` written `k + 1`: the functions of `𝓡(a)`,
`((x₀ − a₀)ˢ/s!) X_{l₁…l_q}(x − a)`, `s ≤ k`, belong to `M̃_k(∁K; A)` for every compact `K ∋ a`
(`mem_ckRegularAtInfinitySet_of_mem_ckRungePoles`), so `𝓡*(α) ⊆ M̃_k(∁K; A)` for `α ⊆ K`
(`ckRungePoleSpan_subset_ckRegularAtInfinitySet`), the first remark of the proof of
[DB80b, Theorem 4.1]; and the direction "only if" of **[DB80b, Lemma 4.1]**
(`eqOn_zero_of_forall_ckRegularAtInfinitySet`), with both directions together in
`forall_ckMeasureIntegralRightCoords_eq_zero_iff_eqOn`.

## The argument

Up to a real factor, `((x₀ − a₀)ˢ/s!) X_{l}(x − a)` is the spatial derivative
`∂^q E_{s+1}(a − x)/∂x_{l₁}⋯∂x_{l_q}` (`ckPartialWord_succ_ckPolyFundamentalSolution_sub`), and
`E_{s+1}(a − x) = ±E_{s+1}(x − a)`, the Cauchy transform of a Dirac measure, is in `M̃_s` off every
ball about `a` (`mem_ckRegularAtInfinitySet_sub_right`). A spatial derivative of a translate is
the locally uniform limit of difference quotients of translates (`tendstoLocallyUniformlyOn_slope`),
which stay in `M̃_s` off a slightly smaller ball; `M̃_s` being closed
(`mem_ckRegularAtInfinitySet_of_tendstoLocallyUniformlyOn`, [DB79, Theorem 3.1]), induction on the
word gives the derivatives. Then `M̃_s ⊆ M̃_k` for `s ≤ k`, since `g_{k+1}Dᵏ⁻ˢ = g_{s+1}`
(`IsCKRegularAtInfinityDist.of_le`), and the extension condition does not depend on the set, only
on the behaviour off a compact set (`IsCKRegularAtInfinityADist.of_isCompact_compl`), which moves
the result from the complement of a ball to `∁K`.

Lemma 4.1 "only if" is then the paper's: annihilating `𝓡(a)`, `a ∈ K`, makes `μ ∗ E_k` vanish on the
component of `ω` through `a` (`eqOn_zero_of_forall_ckRungePoles`, the Taylor coefficients at `a`),
each component of `ω` meeting `K`; the paper's "`μ ∗ E_k(aᵢ) = 0`, hence `μ ∗ E_k = 0` in each
`ωᵢ`" needs all the derivatives at `aᵢ`, which these functions give.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## Difference quotients -/

/-- **Difference quotients converge locally uniformly to the directional derivative**, for `Γ` of
class `C¹` on an open set. -/
private theorem tendstoLocallyUniformlyOn_slope {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Γ : E → F}
    {U : Set E} (hU : IsOpen U) (hΓ : ContDiffOn ℝ 1 Γ U) (v : E) :
    TendstoLocallyUniformlyOn (fun (h : ℝ) x => h⁻¹ • (Γ (x + h • v) - Γ x))
      (fun x => fderiv ℝ Γ x v) (𝓝[≠] 0) U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro L hLU hL
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open hU hLU
  have hC : IsCompact (cthickening δ L) := hL.cthickening
  have hd : ContinuousOn (fderiv ℝ Γ) U := hΓ.continuousOn_fderiv_of_isOpen hU le_rfl
  have huc := hC.uniformContinuousOn_of_continuous (hd.mono hδU)
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := huc (ε / 2 / (‖v‖ + 1)) (by positivity)
  have hρ : 0 < min δ η / (‖v‖ + 1) := by positivity
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℝ) hρ)] with h hh x hx
  obtain ⟨hh0, hhρ⟩ := hh
  have hh0' : h ≠ 0 := hh0
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hhρ
  have hhv : |h| * ‖v‖ < min δ η := by
    have h1 : |h| * (‖v‖ + 1) < min δ η := by
      rwa [lt_div_iff₀ (by positivity)] at hhρ
    nlinarith [abs_nonneg h]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (h • v) ∈ cthickening δ L ∧
      dist (x + t • (h • v)) x ≤ min δ η := fun t ht => by
    have hd : dist (x + t • (h • v)) x ≤ |h| * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * (|h| * ‖v‖) ≤ 1 * (|h| * ‖v‖) := by gcongr; exact ht.2
        _ = |h| * ‖v‖ := one_mul _
    refine ⟨?_, hd.trans hhv.le⟩
    exact mem_cthickening_of_dist_le _ x δ L hx (hd.trans (hhv.le.trans (min_le_left _ _)))
  set φ : ℝ → F := fun t => Γ (x + t • (h • v)) - t • fderiv ℝ Γ x (h • v)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
      (fderiv ℝ Γ (x + t • (h • v)) (h • v) - fderiv ℝ Γ x (h • v)) (Icc 0 1) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ Γ (x + t • (h • v)) :=
      (hΓ.contDiffAt (hU.mem_nhds (hδU (hseg t ht).1))).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun t : ℝ => x + t • (h • v)) (h • v) t := by
      simpa using ((hasDerivAt_id t).smul_const (h • v)).const_add x
    have h2 := hdiff.hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (hasDerivAt_id t).smul_const (fderiv ℝ Γ x (h • v))
    simp only [id, one_smul] at h3
    exact (h2.sub h3).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ Γ (x + t • (h • v)) (h • v) - fderiv ℝ Γ x (h • v)‖ ≤ ε / 2 * |h| := by
    intro t ht
    have hts := hseg t (Ico_subset_Icc_self ht)
    have hxC : x ∈ cthickening δ L := self_subset_cthickening L hx
    have hle := hηε _ hts.1 _ hxC (hts.2.trans (min_le_right _ _))
    rw [← sub_apply]
    calc ‖(fderiv ℝ Γ (x + t • (h • v)) - fderiv ℝ Γ x) (h • v)‖
        ≤ ‖fderiv ℝ Γ (x + t • (h • v)) - fderiv ℝ Γ x‖ * ‖h • v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε / 2 / (‖v‖ + 1) * (|h| * ‖v‖) := by
          rw [dist_eq_norm] at hle
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
      _ ≤ ε / 2 * |h| := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : |h| * ‖v‖ ≤ |h| * (‖v‖ + 1) := by nlinarith [abs_nonneg h]
          nlinarith [abs_nonneg h]
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hφ hbd
  have heq : φ 1 - φ 0 = h • (h⁻¹ • (Γ (x + h • v) - Γ x) - fderiv ℝ Γ x v) := by
    simp only [φ, one_smul, zero_smul, add_zero, sub_zero, smul_sub, smul_smul,
      mul_inv_cancel₀ hh0', one_smul, map_smul, one_mul, zero_mul, zero_smul, add_zero]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs] at hmv
  have habs : 0 < |h| := abs_pos.2 hh0'
  rw [dist_eq_norm, norm_sub_rev]
  have : ‖h⁻¹ • (Γ (x + h • v) - Γ x) - fderiv ℝ Γ x v‖ ≤ ε / 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  linarith

/-! ## `M̃_k` off a compact set, and as `k` grows -/

section Regular

variable {k : ℕ} {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}

/-- **The extension condition does not depend on the set**: regular at infinity with respect to a
set with compact complement means regular at infinity with respect to any set. -/
theorem IsCKRegularAtInfinityADist.of_isCompact_compl {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))}
    (h : IsCKRegularAtInfinityADist k f Ω₁) (hΩ₁ : IsCompact Ω₁ᶜ) :
    IsCKRegularAtInfinityADist k f Ω₂ := by
  rintro T ⟨K, hK, -, hT⟩
  exact h T ⟨K ∪ Ω₁ᶜ, hK.union hΩ₁, subset_union_right,
    fun φ hφ => hT φ (hφ.trans (compl_subset_compl.2 subset_union_left))⟩

/-- An element of `M̃_k(Ω₁; A)`, `∁Ω₁` compact, left `(k+1)`-monogenic in `Ω₂`, is in
`M̃_k(Ω₂; A)`. -/
theorem mem_ckRegularAtInfinitySet_of_isCompact_compl {Ω₁ Ω₂ : Set (EuclideanPoint (n + 1))}
    (hf : f ∈ ckRegularAtInfinitySet k Ω₁) (hΩ₁ : IsCompact Ω₁ᶜ)
    (h₂ : f ∈ ckPolymonogenicSet k Ω₂) : f ∈ ckRegularAtInfinitySet k Ω₂ :=
  ⟨h₂.1, h₂.2, hf.2.2.of_isCompact_compl hΩ₁⟩

private theorem mem_ckPolymonogenicSet_congr {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hfg : EqOn f g Ω) (hf : f ∈ ckPolymonogenicSet k Ω) : g ∈ ckPolymonogenicSet k Ω :=
  ⟨hf.1.congr fun y hy => by rw [hfg hy], fun y hy => by
    rw [← (ckPointDirac_iterate_eventuallyEq (k + 1)
      (Filter.eventually_of_mem (hΩ.mem_nhds hy) hfg)).eq_of_nhds]
    exact hf.2 hy⟩

/-- `M̃_k(Ω; A)` sees only the values in `Ω`. -/
theorem mem_ckRegularAtInfinitySet_congr {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hfg : EqOn f g Ω) (hf : f ∈ ckRegularAtInfinitySet k Ω) : g ∈ ckRegularAtInfinitySet k Ω := by
  obtain ⟨h1, h2⟩ := mem_ckPolymonogenicSet_congr hΩ hfg ⟨hf.1, hf.2.1⟩
  refine ⟨h1, h2, ?_⟩
  rintro T ⟨K, hK, hΩK, hT⟩
  refine hf.2.2 T ⟨K, hK, hΩK, fun φ hφ => ?_⟩
  rw [hT φ hφ]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · simp only
    rw [hfg (compl_subset_comm.1 hΩK (hφ hx))]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- `g_{s+j+1} Dʲ = g_{s+1}`. -/
private theorem ckDistributionalRightDirac_iterate_ckFundDist (s : ℕ) :
    ∀ j, (ckDistributionalRightDirac n)^[j] (ckFundDist n (s + j)) = ckFundDist n s
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply, show s + (j + 1) = (s + j) + 1 by omega, ckFundDist,
      ckDistributionalRightDirac_ckPolyFundamentalSolution_succ]
    exact ckDistributionalRightDirac_iterate_ckFundDist s j

/-- **Regular at infinity with respect to `g_{s+1}` implies with respect to `g_{k+1}`**, `s ≤ k`:
`g_{k+1} ∗ D^{k+1}T = (g_{k+1}D^{k−s}) ∗ D^{s+1}T = g_{s+1} ∗ D^{s+1}T`. -/
theorem IsCKRegularAtInfinityDist.of_le {s : ℕ} (hsk : s ≤ k) {T : CKDistribution n}
    (h : IsCKRegularAtInfinityDist s T) : IsCKRegularAtInfinityDist k T := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hsk
  have hit : (ckDistributionalDirac n)^[s + j + 1] T =
      (ckDistributionalDirac n)^[j] ((ckDistributionalDirac n)^[s + 1] T) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  refine ⟨?_, ?_⟩
  · rw [hit]
    exact isCompact_dsupport_of_subset h.1 (dsupport_ckDistributionalDirac_iterate_subset j _)
  · rw [hit, ckConvLeft_ckDistributionalDirac_iterate j h.1,
      ckDistributionalRightDirac_iterate_ckFundDist]
    exact h.2

/-- **`M̃_s(Ω; A) ⊆ M̃_k(Ω; A)`** for `s ≤ k`, `Ω` open, `n ≥ 1`. -/
theorem mem_ckRegularAtInfinitySet_of_le (hn : 1 ≤ n) {s : ℕ} (hsk : s ≤ k)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hf : f ∈ ckRegularAtInfinitySet s Ω) :
    f ∈ ckRegularAtInfinitySet k Ω := by
  have hsm := contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hΩ hf.1 hf.2.1
  refine ⟨hsm.of_le (by exact_mod_cast le_top), fun y hy => ?_,
    fun T hT => (hf.2.2 T hT).of_le hsk⟩
  rw [show k + 1 = (k - s) + (s + 1) by omega, Function.iterate_add_apply]
  exact ckPointDirac_iterate_eqOn_zero_of_eqOn_zero hΩ hf.2.1 (k - s) hy

end Regular

/-! ## The derivatives of `E_{s+1}` -/

section Poles

/-- `G` smooth and `(s+1)`-monogenic off `0`, its translates in `M̃_s` off every ball about the
pole. -/
private def RegularTranslates (s : ℕ) (G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    Prop :=
  ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) {0}ᶜ ∧ EqOn (ckPointDirac^[s + 1] G) 0 {0}ᶜ ∧
    ∀ a r, 0 < r → (fun x => G (x - a)) ∈ ckRegularAtInfinitySet s (closedBall a r)ᶜ

private theorem translate_mem_ckPolymonogenicSet {s : ℕ}
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hGs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) {0}ᶜ) (hGD : EqOn (ckPointDirac^[s + 1] G) 0 {0}ᶜ)
    (a : EuclideanPoint (n + 1)) : (fun x => G (x - a)) ∈ ckPolymonogenicSet s {a}ᶜ := by
  refine ⟨(hGs.comp (contDiffOn_id.sub contDiffOn_const) fun x hx => ?_).of_le
    (by exact_mod_cast le_top), fun x hx => ?_⟩
  · exact sub_ne_zero.2 hx
  · rw [ckPointDirac_iterate_comp_sub]
    exact hGD (sub_ne_zero.2 hx)

/-- The step: `∂ⱼG` inherits the property from `G`. -/
private theorem regularTranslates_ckPartial (hn : 1 ≤ n) {s : ℕ}
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hG : RegularTranslates s G)
    (j : Fin (n + 1)) : RegularTranslates s (ckPartial j G) := by
  obtain ⟨hGs, hGD, hGr⟩ := hG
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint (n + 1))) := isOpen_compl_singleton
  obtain ⟨h1, h2⟩ := ckPartial_smooth_monogenic hU hGs hGD j
  refine ⟨h1, h2, fun a r hr => ?_⟩
  set Ω : Set (EuclideanPoint (n + 1)) := (closedBall a r)ᶜ
  have hΩ : IsOpen Ω := isClosed_closedBall.isOpen_compl
  have hΩc : IsCompact Ωᶜ := by rw [compl_compl]; exact isCompact_closedBall a r
  have hΩa : Ω ⊆ {a}ᶜ := fun x hx hxa => hx (by
    rw [mem_singleton_iff.1 hxa]; exact mem_closedBall_self hr.le)
  have hmem := translate_mem_ckPolymonogenicSet h1 h2 a
  set e : EuclideanPoint (n + 1) := standardBasisVector j
  set hs : ℕ → ℝ := fun m => r / 2 / (m + 1)
  have hspos : ∀ m, 0 < hs m := fun m => by positivity
  have hsle : ∀ m, hs m ≤ r / 2 := fun m =>
    div_le_self (by positivity) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hs0 : Tendsto hs atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun m => (hspos m).ne'⟩
    simpa [hs, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / 2))
  set F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun m x =>
    G (x - (a - hs m • e)) * algebraMap ℝ _ (hs m)⁻¹ + G (x - a) * algebraMap ℝ _ (-(hs m)⁻¹)
  have hF : ∀ m, F m ∈ ckRegularAtInfinitySet s Ω := fun m => by
    have hsub : Ω ⊆ (closedBall (a - hs m • e) (r / 2))ᶜ := fun x hx hx' => by
      refine hx (mem_closedBall.2 ?_)
      have he : ‖hs m • e‖ ≤ r / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hspos m)]
        have he1 : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          simp only [e, standardBasisVector, Pi.single_apply]; split_ifs <;> simp
        calc hs m * ‖e‖ ≤ hs m * 1 := by gcongr
          _ ≤ r / 2 := by rw [mul_one]; exact hsle m
      calc dist x a ≤ dist x (a - hs m • e) + dist (a - hs m • e) a := dist_triangle _ _ _
        _ ≤ r / 2 + r / 2 := by
            gcongr
            · exact mem_closedBall.1 hx'
            · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact he
        _ = r := by ring
    have hA := hGr (a - hs m • e) (r / 2) (by positivity)
    have hA' : (fun x => G (x - (a - hs m • e))) ∈ ckRegularAtInfinitySet s Ω :=
      ⟨hA.1.mono hsub, hA.2.1.mono hsub, hA.2.2.of_isCompact_compl
        (by rw [compl_compl]; exact isCompact_closedBall _ _)⟩
    exact add_mem_ckRegularAtInfinitySet hΩ hΩc (mul_const_mem_ckRegularAtInfinitySet hΩ hΩc hA' _)
      (mul_const_mem_ckRegularAtInfinitySet hΩ hΩc (hGr a r hr) _)
  set Γ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n := fun y => 𝔈 n (G (y - a))
  have hΓ : ContDiffOn ℝ 1 Γ {a}ᶜ :=
    (hGs.comp (contDiffOn_id.sub contDiffOn_const) fun x hx => sub_ne_zero.2 hx).of_le
      (by exact_mod_cast le_top)
  have hsl := (tendstoLocallyUniformlyOn_slope isOpen_compl_singleton hΓ e).mono hΩa
  have hlim : TendstoLocallyUniformlyOn (fun m y => 𝔈 n (F m y))
      (fun y => 𝔈 n (ckPartial j G (y - a))) atTop Ω := by
    have hcomp : TendstoLocallyUniformlyOn (fun m y => (hs m)⁻¹ • (Γ (y + hs m • e) - Γ y))
        (fun y => fderiv ℝ Γ y e) atTop Ω := by
      intro u hu x hx
      obtain ⟨t, ht, hev⟩ := hsl u hu x hx
      exact ⟨t, ht, hs0.eventually hev⟩
    refine (hcomp.congr fun m y _ => ?_).congr_right fun y _ => ?_
    · simp only [F, Γ, map_add, ← Algebra.commutes, ← Algebra.smul_def, map_smul]
      rw [show y - (a - hs m • e) = y + hs m • e - a by abel, smul_sub, neg_smul]
      abel
    · simp only [Γ]
      rw [← coords_ckPartial, ckPartial_comp_sub]
  exact mem_ckRegularAtInfinitySet_of_tendstoLocallyUniformlyOn hn hΩ hΩc hF
    ⟨hmem.1.mono hΩa, hmem.2.mono hΩa⟩ hlim

private theorem regularTranslates_ckPartialWord (hn : 1 ≤ n) {s r : ℕ} (w : Fin r → Fin (n + 1)) :
    ∀ {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}, RegularTranslates s G →
      RegularTranslates s (ckPartialWord w G) := by
  induction r with
  | zero => exact fun hG => hG
  | succ r ih => exact fun hG => ih (Fin.tail w) (regularTranslates_ckPartial hn hG (w 0))

/-- `(−1)^{s+1} E_{s+1}`, that is `z ↦ E_{s+1}(−z)`, has the property. -/
private theorem regularTranslates_ckPolyFundamentalSolution (hn : 1 ≤ n) (s : ℕ) :
    RegularTranslates s fun z => ckPolyFundamentalSolution n s z *
      algebraMap ℝ (EuclideanCliffordAlgebra n) ((-1 : ℝ) ^ (s + 1)) := by
  have hE : ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPolyFundamentalSolution n s y)) {0}ᶜ :=
    contDiffOn_ckPolyFundamentalSolution s
  have hEc : ∀ c : EuclideanCliffordAlgebra n, ContDiffOn ℝ ∞
      (fun y => 𝔈 n (ckPolyFundamentalSolution n s y * c)) {0}ᶜ := fun c => by
    have h := (cliffordCoordMulRight c).contDiff.comp_contDiffOn hE
    simpa only [Function.comp_def, cliffordCoordMulRight_apply] using h
  have hED : EqOn (ckPointDirac^[s + 1] (ckPolyFundamentalSolution n s)) 0 {0}ᶜ := fun y hy => by
    have := (ckPolyFundamentalSolution_sub_mem_ckPolymonogenicSet (n := n) s 0).2
      (show y ∈ ({0}ᶜ : Set (EuclideanPoint (n + 1))) from hy)
    simpa [ckPointDirac_iterate_comp_sub] using this
  refine ⟨hEc _, fun y hy => ?_, fun a r hr => ?_⟩
  · rw [ckPointDirac_iterate_mul_const_eqOn_of_le isOpen_compl_singleton
      (hE.of_le (by exact_mod_cast le_top)) _ (s + 1) le_rfl hy]
    simp [hED hy]
  · exact mul_const_mem_ckRegularAtInfinitySet isClosed_closedBall.isOpen_compl
      (by rw [compl_compl]; exact isCompact_closedBall a r)
      (mem_ckRegularAtInfinitySet_sub_right hn s (isCompact_closedBall a r)
        (mem_closedBall_self hr.le)) _

/-- `∂_w(H ∘ (−·)) = (−1)^{|w|} (∂_w H) ∘ (−·)`, for any `H`. -/
theorem ckPartialWord_comp_neg {r : ℕ} (w : Fin r → Fin (n + 1)) :
    ∀ (H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (y : EuclideanPoint (n + 1)),
      ckPartialWord w (fun z => H (-z)) y = (-1 : ℝ) ^ r • ckPartialWord w H (-y) := by
  induction r with
  | zero => intro H y; simp [ckPartialWord]
  | succ r ih =>
    intro H y
    change ckPartialWord (Fin.tail w) (ckPartial (w 0) fun z => H (-z)) y =
      (-1 : ℝ) ^ (r + 1) • ckPartialWord (Fin.tail w) (ckPartial (w 0) H) (-y)
    rw [show ckPartial (w 0) (fun z => H (-z)) = fun z => -ckPartial (w 0) H (-z) from
      funext fun z => ckPartial_comp_neg (w 0) H z, ckPartialWord_neg]
    dsimp only
    rw [ih (Fin.tail w) (ckPartial (w 0) H) y, pow_succ, mul_neg_one, neg_smul]

/-- **The functions of `𝓡(a)` are regular at infinity**: for `K` compact and `a ∈ K`, each
`((x₀ − a₀)ˢ/s!) X_{l₁…l_q}(x − a)`, `s ≤ k`, belongs to `M̃_k(∁K; A)`, `n ≥ 1` [DB80b, proof of
Theorem 4.1, p. 209]. -/
theorem mem_ckRegularAtInfinitySet_of_mem_ckRungePoles (hn : 1 ≤ n) {k : ℕ}
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) {a : EuclideanPoint (n + 1)}
    (ha : a ∈ K) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : h ∈ ckRungePoles k a) : h ∈ ckRegularAtInfinitySet k Kᶜ := by
  obtain ⟨s, hsk, q, l, rfl⟩ := hh
  set c : ℝ := ((sphereMeasure (n + 1)).real univ)⁻¹ * (-1 : ℝ) ^ s
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne')
    (pow_ne_zero _ (by norm_num))
  set G₀ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun z =>
    ckPolyFundamentalSolution n s z * algebraMap ℝ (EuclideanCliffordAlgebra n) ((-1 : ℝ) ^ (s + 1))
  have hG₀ : G₀ = fun z => ckPolyFundamentalSolution n s (-z) := funext fun z => by
    simp only [G₀, ckPolyFundamentalSolution_neg, ← Algebra.commutes, ← Algebra.smul_def]
  set W := ckPartialWord (Fin.succ ∘ l) G₀
  have hW := regularTranslates_ckPartialWord hn (Fin.succ ∘ l)
    (regularTranslates_ckPolyFundamentalSolution hn s)
  set C : ℝ := c⁻¹ * (-1 : ℝ) ^ q
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  -- the representation through `W`
  have hrep : EqOn (fun x => W (x - a) * algebraMap ℝ (EuclideanCliffordAlgebra n) C)
      (fun x => ckAxisMonomial s (x - a) • ckRungeX l (x - a)) {a}ᶜ := fun x hx => by
    have hax : a ≠ x := fun h => hx (h ▸ rfl)
    have h1 := ckPartialWord_succ_ckPolyFundamentalSolution_sub hn s l hax
    have h2 := ckPartialWord_comp_neg (Fin.succ ∘ l) (ckPolyFundamentalSolution n s) (x - a)
    rw [← hG₀, neg_sub] at h2
    simp only [W, ← Algebra.commutes, ← Algebra.smul_def, h2, h1, smul_smul, C]
    congr 1
    change c⁻¹ * (-1 : ℝ) ^ q * ((-1 : ℝ) ^ q * (c * ckAxisMonomial s (x - a))) = _
    rw [show c⁻¹ * (-1 : ℝ) ^ q * ((-1 : ℝ) ^ q * (c * ckAxisMonomial s (x - a))) =
      ((-1 : ℝ) ^ q * (-1) ^ q) * (c⁻¹ * c) * ckAxisMonomial s (x - a) by ring, ← mul_pow,
      inv_mul_cancel₀ hc]
    norm_num
  have hKa : Kᶜ ⊆ {a}ᶜ := fun x hx hxa => hx (by rw [mem_singleton_iff.1 hxa]; exact ha)
  have hpol : (fun x => ckAxisMonomial s (x - a) • ckRungeX l (x - a)) ∈
      ckPolymonogenicSet k Kᶜ := by
    have := (mem_ckPolymonogenicSet_of_mem_ckRungePoles (c := a) hn ⟨s, hsk, q, l, rfl⟩).1
    exact ⟨this.1.mono hKa, this.2.mono hKa⟩
  have hball : (fun x => W (x - a) * algebraMap ℝ (EuclideanCliffordAlgebra n) C) ∈
      ckRegularAtInfinitySet k (closedBall a 1)ᶜ :=
    mem_ckRegularAtInfinitySet_of_le hn hsk isClosed_closedBall.isOpen_compl
      (mul_const_mem_ckRegularAtInfinitySet isClosed_closedBall.isOpen_compl
        (by rw [compl_compl]; exact isCompact_closedBall a 1) (hW.2.2 a 1 one_pos) _)
  refine mem_ckRegularAtInfinitySet_congr hKo (hrep.mono hKa) ?_
  exact mem_ckRegularAtInfinitySet_of_isCompact_compl hball
    (by rw [compl_compl]; exact isCompact_closedBall a 1)
    (mem_ckPolymonogenicSet_congr hKo (fun x hx => (hrep (hKa hx)).symm) hpol)

/-- **`𝓡*(α) ⊆ M̃_k(∁K; A)`** for `α ⊆ K` compact, `n ≥ 1` [DB80b, proof of Theorem 4.1, p. 209]:
each element of `𝓡*(α)` is a right `A`-linear combination of functions of the `𝓡(a)`, `a ∈ α`. -/
theorem ckRungePoleSpan_subset_ckRegularAtInfinitySet (hn : 1 ≤ n) (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) {α : Set (EuclideanPoint (n + 1))}
    (hαK : α ⊆ K) : ckRungePoleSpan k α ⊆ ckRegularAtInfinitySet k Kᶜ := by
  rintro g ⟨N, h, c, hh, rfl⟩
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hKc : IsCompact Kᶜᶜ := by rwa [compl_compl]
  have key : ∀ t : Finset (Fin N),
      (fun x => ∑ i ∈ t, h i x * c i) ∈ ckRegularAtInfinitySet k Kᶜ := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact zero_mem_ckRegularAtInfinitySet (k := k) hKc
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      obtain ⟨p, hp, hhp⟩ := hh i
      exact add_mem_ckRegularAtInfinitySet hKo hKc (mul_const_mem_ckRegularAtInfinitySet hKo hKc
        (mem_ckRegularAtInfinitySet_of_mem_ckRungePoles hn hK (hαK hp) hhp) (c i)) ih
  simpa using key Finset.univ

end Poles

/-! ## [DB80b, Lemma 4.1] -/

section Lemma41

variable {μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1))}
  [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]

/-- **The direction "only if" of [DB80b, Lemma 4.1], p. 208**: let `K` be compact, `ω ⊇ K` open with
each component meeting `K`, and `μ` an `A`-valued measure carried by a compact `Q` off `ω`; if
`∫ dμ(x) f(x) = 0` for all `f ∈ M̃_k(∁K; A)`, then `μ ∗ E_k = 0` in `ω`. -/
theorem eqOn_zero_of_forall_ckRegularAtInfinitySet (hn : 1 ≤ n) (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) {W : Set (EuclideanPoint (n + 1))}
    (hWK : ∀ x ∈ W, ∃ a ∈ K, a ∈ connectedComponentIn W x) {Q : Set (EuclideanPoint (n + 1))}
    (hQ : IsCompact Q) (hQs : ∀ s, μp s Qᶜ = 0 ∧ μm s Qᶜ = 0) (hQW : Disjoint Q W)
    (hann : ∀ f ∈ ckRegularAtInfinitySet k Kᶜ, ckMeasureIntegralRightCoords μp μm f = 0) :
    EqOn (ckCauchyTransformRightCoords k μp μm) 0 W := fun x hx => by
  obtain ⟨a, haK, haC⟩ := hWK x hx
  exact eqOn_zero_of_forall_ckRungePoles hn k hQ hQs isPreconnected_connectedComponentIn
    (fun y hy hyQ => hQW.ne_of_mem hyQ (connectedComponentIn_subset _ _ hy) rfl) haC
    (fun h hh => hann h (mem_ckRegularAtInfinitySet_of_mem_ckRungePoles hn hK haK hh))
    (mem_connectedComponentIn hx)

/-- **[DB80b, Lemma 4.1], p. 208**: let `K` be compact, `ω ⊇ K` open with each component meeting
`K`, and `μ` an `A`-valued measure carried by a compact `Q` off `ω`. Then `∫ dμ(x) f(x) = 0` for all
`f ∈ M̃_k(∁K; A)` iff `μ ∗ E_k = 0` in `ω`. -/
theorem forall_ckMeasureIntegralRightCoords_eq_zero_iff_eqOn (hn : 1 ≤ n) (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) {W : Set (EuclideanPoint (n + 1))}
    (hW : IsOpen W) (hKW : K ⊆ W) (hWK : ∀ x ∈ W, ∃ a ∈ K, a ∈ connectedComponentIn W x)
    {Q : Set (EuclideanPoint (n + 1))} (hQ : IsCompact Q) (hQs : ∀ s, μp s Qᶜ = 0 ∧ μm s Qᶜ = 0)
    (hQW : Disjoint Q W) :
    (∀ f ∈ ckRegularAtInfinitySet k Kᶜ, ckMeasureIntegralRightCoords μp μm f = 0) ↔
      EqOn (ckCauchyTransformRightCoords k μp μm) 0 W :=
  ⟨eqOn_zero_of_forall_ckRegularAtInfinitySet hn k hK hWK hQ hQs hQW,
    fun h0 _ hf => ckMeasureIntegralRightCoords_eq_zero_of_eqOn_nhds k hK hW hKW hQ hQs hQW h0 hf⟩

end Lemma41

end CliffordAnalysis

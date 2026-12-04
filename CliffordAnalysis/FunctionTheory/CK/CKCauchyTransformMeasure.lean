/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotential
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicBergmanModule
public import ClassicalAnalysis.DistributionTheory.MeasureTestFunction

/-!
# A measure is determined by its Cauchy transform

[DB79, Theorem 4.3, p. 29]: an `A`-valued measure `μ = ∑_B μ_B e_B` with compact support vanishes
iff its left Cauchy transform `E_k ∗ μ = ∑_B ∫ g_{k+1}(x − t) e_B dμ_B(t)` vanishes almost everywhere
(`eq_iff_ae_ckCauchyTransform_eq_zero`), and iff its right Cauchy transform does
(`eq_iff_ae_ckCauchyTransformRight_eq_zero`), the parts `μ_B = μ_B⁺ − μ_B⁻` given as pairs of finite
measures.

## The argument

* For `ψ` of class `C^{k+1}` with compact support and a finite measure `ρ` on a compact set,
  `∫ (ψ D^{k+1})(x) ∫ g_{k+1}(x − t) c dρ(t) dx = (−1)^{k+1} ∫ ψ c dρ`
  (`integral_ckPointRightDirac_iterate_mul_ckCauchyTransform`): Fubini's theorem, the majorant
  being `|g_{k+1}|` on the compact `supp ψ − supp ρ`, and the right-handed representation
  `ψ = (ψ D^{k+1}) ∗ g_{k+1}`.
* With `ψ = φ` real and `c = e_B`, a transform vanishing a.e. gives `∫ φ dμ_B⁺ = ∫ φ dμ_B⁻` for all
  smooth `φ` with compact support, so `μ_B⁺ = μ_B⁻`
  (`ClassicalAnalysis.ext_of_forall_integral_contDiff_eq`).
* The reversion takes `e_B g_{k+1}` to `±g_{k+1} e_B`, the right transform to the left one of the
  measures with the parts of sign `−1` exchanged.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- The coordinates of `g_{k+1}` are measurable: continuous off the origin. -/
theorem measurable_ckPolyFundamentalSolution (k : ℕ) :
    Measurable fun z => 𝔈 n (ckPolyFundamentalSolution n k z) :=
  measurable_of_continuousOn_compl_singleton 0
    ((contDiffOn_ckPolyFundamentalSolution k).continuousOn.mono fun _ hz => hz)

/-- **`∫ (ψ D^{k+1}) (g_{k+1} c ∗ ρ) = (−1)^{k+1} ∫ ψ c dρ`**, for `ψ` of class `C^{k+1}` with
compact support and `ρ` a finite measure carried by a compact set, with the integrability of the
left side. -/
theorem integral_ckPointRightDirac_iterate_mul_ckCauchyTransform (k : ℕ)
    {ρ : Measure (EuclideanPoint (n + 1))} [IsFiniteMeasure ρ] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hρK : ρ Kᶜ = 0)
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hψ : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y))) (hψc : HasCompactSupport ψ)
    (c : EuclideanCliffordAlgebra n) :
    Integrable (fun x => 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
        (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * c) ∂ρ))) ∧
      ∫ x, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
        (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * c) ∂ρ)) =
      (-1 : ℝ) ^ (k + 1) • ∫ t, 𝔈 n (ψ t * c) ∂ρ := by
  set Ψ := ckPointRightDirac^[k + 1] ψ with hΨdef
  set M := cliffordMulCoord n with hM
  clear_value M
  set g : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun z => 𝔈 n (ckPolyFundamentalSolution n k z * c) with hgdef
  have hg_eq : g = fun z => cliffordCoordMulRight c (𝔈 n (ckPolyFundamentalSolution n k z)) :=
    funext fun z => (cliffordCoordMulRight_apply c _).symm
  have hgm : Measurable g := by
    rw [hg_eq]
    exact (cliffordCoordMulRight c).continuous.measurable.comp (measurable_ckPolyFundamentalSolution k)
  have hΨ : Continuous fun x => 𝔈 n (Ψ x) := by
    have h := contDiffOn_ckPointRightDirac_iterate (m := 0) (k + 1) isOpen_univ
      (by simpa using hψ.contDiffOn)
    exact continuousOn_univ.1 h.continuousOn
  have hΨc : HasCompactSupport Ψ := hψc.mono' fun t ht => by
    by_contra h
    exact ht (ckPointRightDirac_iterate_eq_zero_of_notMem_tsupport (k + 1) h)
  set KΨ := tsupport Ψ
  set D := (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => p.1 - p.2) '' (KΨ ×ˢ K)
  have hD : IsCompact D := (IsCompact.prod hΨc hK).image continuous_sub
  obtain ⟨C, hC⟩ := hΨc.isCompact.exists_bound_of_continuousOn hΨ.continuousOn
  have hC0 : ∀ x, ‖𝔈 n (Ψ x)‖ ≤ max C 0 := fun x => by
    by_cases hx : x ∈ KΨ
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]; exact le_max_right _ _
  set gD := D.indicator g
  have hgD : Integrable gD := by
    refine (integrable_indicator_iff hD.measurableSet).2 ?_
    rw [hg_eq]
    exact (cliffordCoordMulRight c).integrable_comp
      ((locallyIntegrable_ckPolyFundamentalSolution k).integrableOn_isCompact hD)
  have hgDm : Measurable gD := hgm.indicator hD.measurableSet
  -- the majorant `(x, t) ↦ |g_D(x − t)|` on `volume × ρ`
  set P : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ := fun p => ‖gD (p.1 - p.2)‖
  have hP : Integrable P (volume.prod ρ) := by
    refine (integrable_prod_iff' (hgDm.comp measurable_sub).norm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun t => (hgD.comp_sub_right t).norm, ?_⟩
    have : ∀ t, ∫ x, ‖P (x, t)‖ = ∫ x, ‖gD x‖ := fun t => by
      simp only [P, norm_norm]
      exact integral_sub_right_eq_self (fun x => ‖gD x‖) t
    exact (integrable_const (μ := ρ) (∫ x, ‖gD x‖)).congr (Eventually.of_forall fun t => (this t).symm)
  have hKae : ∀ᵐ p ∂((volume : Measure (EuclideanPoint (n + 1))).prod ρ), p.2 ∈ K := by
    have hnull : ((volume : Measure (EuclideanPoint (n + 1))).prod ρ) (univ ×ˢ Kᶜ) = 0 := by rw [Measure.prod_prod, hρK, mul_zero]
    exact (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun p hp => by simpa using hp
  have hgD_eq : ∀ x t, x ∈ KΨ → t ∈ K → gD (x - t) = g (x - t) := fun x t hx ht =>
    indicator_of_mem (show x - t ∈ D from ⟨(x, t), ⟨hx, ht⟩, rfl⟩) _
  have hF : ∀ x t, 𝔈 n (Ψ x * (ckPolyFundamentalSolution n k (x - t) * c)) =
      M (𝔈 n (Ψ x)) (g (x - t)) := fun x t => by
    simp only [g, hM, cliffordMulCoord_apply]
  have hFint : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      𝔈 n (Ψ p.1 * (ckPolyFundamentalSolution n k (p.1 - p.2) * c))) (volume.prod ρ) := by
    simp only [hF]
    refine (hP.const_mul (‖M‖ * max C 0)).mono'
      (M.continuous₂.comp_aestronglyMeasurable₂ (hΨ.comp continuous_fst).aestronglyMeasurable
        (hgm.comp measurable_sub).aestronglyMeasurable) ?_
    filter_upwards [hKae] with p hp
    by_cases hx : p.1 ∈ KΨ
    · calc ‖M (𝔈 n (Ψ p.1)) (g (p.1 - p.2))‖ ≤ ‖M‖ * ‖𝔈 n (Ψ p.1)‖ * ‖g (p.1 - p.2)‖ :=
            M.le_opNorm₂ _ _
        _ ≤ ‖M‖ * max C 0 * P p := by
            simp only [P, hgD_eq p.1 p.2 hx hp]
            gcongr
            exact hC0 _
    · simp only [image_eq_zero_of_notMem_tsupport hx, map_zero, zero_apply,
        norm_zero]
      exact mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg M) (le_max_right _ _))
        (norm_nonneg _)
  -- the left side, `x` by `x`
  have hleft : ∀ᵐ x, 𝔈 n (Ψ x * (𝔈 n).symm (∫ t, g (x - t) ∂ρ)) =
      ∫ t, 𝔈 n (Ψ x * (ckPolyFundamentalSolution n k (x - t) * c)) ∂ρ := by
    filter_upwards [hP.prod_right_ae] with x hx
    by_cases hxK : x ∈ KΨ
    · have hKt : ∀ᵐ t ∂ρ, t ∈ K := measure_eq_zero_iff_ae_notMem.1 hρK |>.mono fun t ht => by
        simpa using ht
      have hint : Integrable (fun t => g (x - t)) ρ := by
        refine hx.mono' (hgm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
        filter_upwards [hKt] with t ht
        simp only [P, hgD_eq x t hxK ht, le_refl]
      rw [← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply, ← hM,
        ← (M (𝔈 n (Ψ x))).integral_comp_comm hint]
      simp only [hF]
    · simp [image_eq_zero_of_notMem_tsupport hxK]
  refine ⟨(hFint.integral_prod_left).congr (hleft.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae hleft, integral_integral_swap hFint, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  -- the inner integral is the right-handed representation of `ψ` at `y`
  have hrep := ckCoords_eq_integral_right_of_hasCompactSupport k hψ hψc y
  have hsym : ∀ x, ckPolyFundamentalSolution n k (y - x) =
      (-1 : ℝ) ^ (k + 1) • ckPolyFundamentalSolution n k (x - y) := fun x => by
    rw [show y - x = -(x - y) by abel, ckPolyFundamentalSolution_neg]
  simp only [hsym, mul_smul_comm, map_smul] at hrep
  rw [integral_smul] at hrep
  have hint : Integrable fun x => 𝔈 n (Ψ x * ckPolyFundamentalSolution n k (x - y)) := by
    have h := integrableOn_bilin_continuousOn (n := n) M.flip
      (((locallyIntegrable_comp_sub_right (locallyIntegrable_ckPolyFundamentalSolution (n := n) k)
        y).integrableOn_isCompact hΨc)) hΨ.continuousOn hΨc hΨc.measurableSet subset_rfl
    rw [integrableOn_iff_integrable_of_support_subset] at h
    · refine h.congr (.of_forall fun x => ?_)
      simp only [ContinuousLinearMap.flip_apply, hM, cliffordMulCoord_apply]
    · intro x hx
      by_contra hxK
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])
  have hcomm := (M.flip (𝔈 n c)).integral_comp_comm hint
  simp only [ContinuousLinearMap.flip_apply] at hcomm
  calc ∫ x, 𝔈 n (Ψ x * (ckPolyFundamentalSolution n k (x - y) * c))
      = ∫ x, M (𝔈 n (Ψ x * ckPolyFundamentalSolution n k (x - y))) (𝔈 n c) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [hM, cliffordMulCoord_apply, mul_assoc]
    _ = M (∫ x, 𝔈 n (Ψ x * ckPolyFundamentalSolution n k (x - y))) (𝔈 n c) := hcomm
    _ = (-1 : ℝ) ^ (k + 1) • 𝔈 n (ψ y * c) := by
        have h1 : ∫ x, 𝔈 n (Ψ x * ckPolyFundamentalSolution n k (x - y)) =
            (-1 : ℝ) ^ (k + 1) • 𝔈 n (ψ y) := by
          rw [hrep, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        rw [h1, map_smul]
        simp [hM, cliffordMulCoord_apply]

/-- **[DB79, Theorem 4.3], p. 29**: an `A`-valued measure `μ = ∑_B (μ_B⁺ − μ_B⁻) e_B` with compact
support is `0` iff its left Cauchy transform `E_k ∗ μ` vanishes almost everywhere. -/
theorem eq_iff_ae_ckCauchyTransform_eq_zero (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]
    (hc : ∃ K, IsCompact K ∧ ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    (∀ s, μp s = μm s) ↔ ∀ᵐ x, ∑ s, ((∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
        euclideanCliffordMonomial n s) ∂μp s) -
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n s) ∂μm s) =
        0 := by
  constructor
  · intro h
    exact Eventually.of_forall fun x => by simp [h]
  intro H s₀
  obtain ⟨K, hK, hKs⟩ := hc
  refine ClassicalAnalysis.ext_of_forall_integral_contDiff_eq hK (hKs s₀).1 (hKs s₀).2
    fun φ hφ hφc => ?_
  set e := euclideanCliffordMonomial n
  set ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (φ y)
  have hψe : ∀ y, 𝔈 n (ψ y) = φ y • 𝔈 n 1 := fun y => by
    simp only [ψ, Algebra.algebraMap_eq_smul_one, map_smul]
  have hψ : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y)) := by
    simp only [hψe]
    exact (hφ.of_le (by exact_mod_cast le_top)).smul contDiff_const
  have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
  have hp := fun s => integral_ckPointRightDirac_iterate_mul_ckCauchyTransform k (ρ := μp s) hK
    (hKs s).1 hψ hψc (e s)
  have hm := fun s => integral_ckPointRightDirac_iterate_mul_ckCauchyTransform k (ρ := μm s) hK
    (hKs s).2 hψ hψc (e s)
  -- `∫ (ψ D^{k+1}) (E_k ∗ μ) = 0`
  have hzero : ∫ x, ∑ s, (𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
      (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * e s) ∂μp s)) -
      𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
      (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * e s) ∂μm s))) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [H] with x hx
    have hlin : ∀ a b : Finset (Fin n) → EuclideanCliffordCoordinates n,
        ∑ s, (𝔈 n ((ckPointRightDirac^[k + 1] ψ) x * (𝔈 n).symm (a s)) -
          𝔈 n ((ckPointRightDirac^[k + 1] ψ) x * (𝔈 n).symm (b s))) =
        𝔈 n ((ckPointRightDirac^[k + 1] ψ) x * (𝔈 n).symm (∑ s, (a s - b s))) := fun a b => by
      simp only [map_sum, map_sub, Finset.mul_sum, mul_sub]
    rw [hlin, hx, map_zero, mul_zero, map_zero]
  rw [integral_finsetSum (f := fun s x => 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
      (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * e s) ∂μp s)) -
      𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
      (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * e s) ∂μm s)))
      Finset.univ fun s _ => (hp s).1.sub (hm s).1,
    Finset.sum_congr rfl fun s _ => by rw [integral_sub (hp s).1 (hm s).1, (hp s).2, (hm s).2]]
    at hzero
  -- read off the `s₀`-coordinate
  have hψs : ∀ s y, 𝔈 n (ψ y * e s) = φ y • 𝔈 n (e s) := fun s y => by
    simp only [ψ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
  simp only [hψs, integral_smul_const] at hzero
  have hcoord : ∀ s s', 𝔈 n (e s) s' = if s = s' then 1 else 0 := fun s s' => by
    simp only [e]
    rw [← euclideanCliffordBasis_eq_monomial]
    change (euclideanCliffordBasis n).repr _ s' = _
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  have h0 := congrFun hzero s₀
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcoord, mul_ite,
    mul_one, mul_zero, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single s₀ (fun s _ hs => by simp [hs]) (by simp)] at h0
  simp only [ite_true] at h0
  have h2 : (-1 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← mul_sub] at h0
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left h2)

local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-- **[DB79, Theorem 4.3], p. 29**, on the right: `μ = 0` iff its right Cauchy transform
`μ ∗ E_k = ∑_B e_B ∫ g_{k+1}(x − t) dμ_B(t)` vanishes almost everywhere; by reversion, which takes
`e_B g_{k+1}` to `±g_{k+1} e_B`, from `eq_iff_ae_ckCauchyTransform_eq_zero`. -/
theorem eq_iff_ae_ckCauchyTransformRight_eq_zero (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]
    (hc : ∃ K, IsCompact K ∧ ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    (∀ s, μp s = μm s) ↔ ∀ᵐ x, ∑ s, ((∫ t, 𝔈 n (euclideanCliffordMonomial n s *
        ckPolyFundamentalSolution n k (x - t)) ∂μp s) -
      ∫ t, 𝔈 n (euclideanCliffordMonomial n s * ckPolyFundamentalSolution n k (x - t)) ∂μm s) =
        0 := by
  set σ : Finset (Fin n) → ℝ := fun s => (-1 : ℝ) ^ (s.card * (s.card - 1) / 2)
  have hσ : ∀ s, σ s = 1 ∨ σ s = -1 := fun s => neg_one_pow_eq_or ℝ _
  -- the measures with the parts of sign `−1` exchanged
  set νp : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) :=
    fun s => if σ s = 1 then μp s else μm s
  set νm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) :=
    fun s => if σ s = 1 then μm s else μp s
  have : ∀ s, IsFiniteMeasure (νp s) := fun s => by
    simp only [νp]; split_ifs <;> infer_instance
  have : ∀ s, IsFiniteMeasure (νm s) := fun s => by
    simp only [νm]; split_ifs <;> infer_instance
  have hcν : ∃ K, IsCompact K ∧ ∀ s, νp s Kᶜ = 0 ∧ νm s Kᶜ = 0 := by
    obtain ⟨K, hK, hKs⟩ := hc
    refine ⟨K, hK, fun s => ?_⟩
    simp only [νp, νm]
    split_ifs
    · exact hKs s
    · exact ⟨(hKs s).2, (hKs s).1⟩
  have heq : (∀ s, μp s = μm s) ↔ ∀ s, νp s = νm s := by
    refine forall_congr' fun s => ?_
    simp only [νp, νm]
    split_ifs
    · rfl
    · exact eq_comm
  -- the reverse of the right transform is the left transform of `ν`
  have hrev : ∀ x, reverseCoordEquiv n (∑ s, ((∫ t, 𝔈 n (euclideanCliffordMonomial n s *
        ckPolyFundamentalSolution n k (x - t)) ∂μp s) -
      ∫ t, 𝔈 n (euclideanCliffordMonomial n s * ckPolyFundamentalSolution n k (x - t)) ∂μm s)) =
      ∑ s, ((∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
        euclideanCliffordMonomial n s) ∂νp s) -
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n s) ∂νm s) := by
    intro x
    have hone : ∀ (ρ : Measure (EuclideanPoint (n + 1))) (s : Finset (Fin n)),
        reverseCoordEquiv n (∫ t, 𝔈 n (euclideanCliffordMonomial n s *
          ckPolyFundamentalSolution n k (x - t)) ∂ρ) =
        σ s • ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n s) ∂ρ :=
      fun ρ s => by
        rw [← (reverseCoordEquiv n).integral_comp_comm, ← integral_smul]
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [← coords_reverse, CliffordAlgebra.reverse.map_mul,
          reverse_ckPolyFundamentalSolution, reverse_euclideanCliffordMonomial, mul_smul_comm,
          map_smul, σ]
    simp only [map_sum, map_sub, hone]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [νp, νm]
    rcases hσ s with h | h
    · simp [h]
    · have h1 : ¬(-1 : ℝ) = 1 := by norm_num
      simp [h, h1]
      abel
  rw [heq, eq_iff_ae_ckCauchyTransform_eq_zero k νp νm hcν]
  refine Filter.eventually_congr (.of_forall fun x => ?_)
  rw [← hrev x, map_eq_zero_iff _ (reverseCoordEquiv n).injective]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionExtendedMonogenic
public import CliffordAnalysis.FunctionTheory.PolymonogenicRepresentation

/-!
# The space `F_k(Ω, ℍ)` of left-`(k)`-monogenic functions

[BraHM, §4] for `f : ℝ⁴ → ℍ`: Weierstrass' theorem for a sequence of left-`(k)`-monogenic
functions which is Cauchy for uniform convergence on the compact subsets of `Ω`
(`exists_limit_of_uniformCauchySeqOn`, [BraHM, Theorem 4.1]), so `F_k(Ω, ℍ)` is complete; and the
representation `f(x) = ∫ g_k(x − t) Dᵏ(φf)(t) dt⁴` for a cutoff `φ ∈ D(Ω, ℝ)` with `φ(x) = 1`
([BraHM, Corollary 4.2], `eq_integral_smul_cutoff`), from the Cauchy–Pompeiu formula for `Dᵏ` on a
ball containing the support of `φf` and the parity `g_k(−z) = (−1)ᵏ g_k(z)`
(`quaternionKernel_succ_neg`), as for the CK operator in
`FunctionTheory/PolymonogenicRepresentation.lean`.

The paper's own statements: `Literature/BrackxQuaternionHilbertModule.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-- **`g_{k+1}(−z) = (−1)^{k+1} g_{k+1}(z)`**. -/
theorem quaternionKernel_succ_neg (k : ℕ) (z : EuclideanPoint 4) :
    quaternionKernel (k + 1) (-z) = (-1 : ℝ) ^ (k + 1) • quaternionKernel (k + 1) z := by
  rw [quaternionKernel_succ_eq]
  simp only
  rw [ckPolyFundamentalSolution_neg, map_smul]

/-- `Dʲ` of a function vanishing near `y` vanishes near `y`. -/
theorem quaternionDirac_iterate_eventuallyEq_zero (j : ℕ) {g : EuclideanPoint 4 → ℍ}
    {y : EuclideanPoint 4} (hg : g =ᶠ[𝓝 y] 0) : quaternionDirac^[j] g =ᶠ[𝓝 y] 0 := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    filter_upwards [ih.eventuallyEq_nhds] with z hz
    rw [Function.iterate_succ_apply', quaternionDirac_congr_of_eventuallyEq hz]
    simp [quaternionDirac, quaternionPartial]

theorem quaternionDirac_iterate_eq_zero_of_notMem_tsupport (j : ℕ) {g : EuclideanPoint 4 → ℍ}
    {y : EuclideanPoint 4} (hy : y ∉ tsupport g) : (quaternionDirac^[j] g) y = 0 :=
  (quaternionDirac_iterate_eventuallyEq_zero j (notMem_tsupport_iff_eventuallyEq.1 hy)).eq_of_nhds

/-- **`g = g_k ∗ Dᵏg`** for `g ∈ C_k(ℝ⁴; ℍ)` with compact support, `k ≥ 1`:
`g(x) = ∫ g_k(x − t) Dᵏg(t) dt⁴`. -/
theorem eq_integral_quaternionKernel_of_hasCompactSupport {k : ℕ} (hk : 0 < k)
    {g : EuclideanPoint 4 → ℍ} (hg : ContDiff ℝ k g) (hgc : HasCompactSupport g)
    (x : EuclideanPoint 4) :
    g x = ∫ t, quaternionKernel k (x - t) * (quaternionDirac^[k] g) t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨B, hB⟩ := hgc.isCompact.exists_bound_of_continuousOn
    (f := fun y => euclideanNorm (y - x))
    ((continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).continuousOn)
  set R : ℝ := max B 0 + 1
  have hR : 0 < R := by positivity
  have hsupp : ∀ y, R ≤ euclideanNorm (y - x) → y ∉ tsupport g := fun y hy hmem => by
    have := hB y hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)] at this
    linarith [le_max_left B 0]
  have hx : x ∈ euclideanBall x R := by
    show euclideanNorm (x - x) < R
    rw [sub_self, show (0 : EuclideanPoint 4) = 𝔢 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]
    exact hR
  rw [eq_sum_quaternionBallFlux_add (Nat.succ_pos m) hx isOpen_univ (subset_univ _)
    hg.contDiffOn]
  have hflux : ∀ j, quaternionBallFlux x R (fun y => quaternionKernel (j + 1) (y - x))
      (quaternionDirac^[j] g) = 0 := fun j => by
    refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
    have hu : euclideanNorm (x + R • 𝔢 u - x) = R := by
      rw [add_sub_cancel_left, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
        Real.norm_eq_abs, abs_of_pos hR, norm_eq_of_mem_sphere u, mul_one]
    simp [quaternionDirac_iterate_eq_zero_of_notMem_tsupport j (hsupp _ hu.ge)]
  simp only [hflux, smul_zero, Finset.sum_const_zero, zero_add]
  rw [← integral_smul, setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    rw [show x - t = -(t - x) by abel, quaternionKernel_succ_neg, smul_mul_assoc]
  · rw [quaternionDirac_iterate_eq_zero_of_notMem_tsupport (m + 1)
      (hsupp t (not_lt.1 fun h => ht h)), mul_zero, smul_zero]

/-- `φf` is of class `C_m` on `ℝ⁴` for `f ∈ C_m(Ω)` and `φ` smooth with `tsupport φ ⊆ Ω`. -/
theorem contDiff_smul_of_tsupport_subset_quaternion {m : ℕ} {Ω : Set (EuclideanPoint 4)}
    (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ m f Ω)
    {φ : EuclideanPoint 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφΩ : tsupport φ ⊆ Ω) :
    ContDiff ℝ m (fun y => φ y • f y) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ Ω
  · exact (hφ.contDiffAt.of_le (by exact_mod_cast le_top)).smul (hf.contDiffAt (hΩ.mem_nhds hy))
  · have h0 : (fun z => φ z • f z) =ᶠ[𝓝 y] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hφΩ h)).mono fun z hz => by
        simp [show φ z = 0 from hz]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- **[BraHM, Corollary 4.2]**: for `f ∈ C_k(Ω; ℍ)`, `k ≥ 1`, and `φ ∈ D(Ω, ℝ)` with `φ(x) = 1`,
`f(x) = ∫ g_k(x − t) Dᵏ(fφ)(t) dt⁴`. -/
theorem eq_integral_smul_cutoff {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f Ω) {φ : EuclideanPoint 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω)
    {x : EuclideanPoint 4} (hx : φ x = 1) :
    f x = ∫ t, quaternionKernel k (x - t) * (quaternionDirac^[k] fun y => φ y • f y) t := by
  rw [← eq_integral_quaternionKernel_of_hasCompactSupport hk
    (contDiff_smul_of_tsupport_subset_quaternion hΩ hf hφ hφΩ) hφc.smul_right x, hx, one_smul]

/-- **[BraHM, Theorem 4.1]** (Weierstrass): a sequence of left-`(k)`-monogenic functions in `Ω`
which is Cauchy for uniform convergence on the compact subsets of `Ω` converges, uniformly on them,
to a left-`(k)`-monogenic `f`, and `Dʲfᵢ → Dʲf` uniformly on them. -/
theorem exists_limit_of_uniformCauchySeqOn {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ i, ContDiffOn ℝ k (F i) Ω ∧ EqOn (quaternionDirac^[k] (F i)) 0 Ω)
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn F atTop K) :
    ∃ f : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) ∧
      ∀ j, TendstoLocallyUniformlyOn (fun i => quaternionDirac^[j] (F i))
        (quaternionDirac^[j] f) atTop Ω := by
  have hpt : ∀ x ∈ Ω, CauchySeq fun i => F i x := fun x hx =>
    (hC {x} (singleton_subset_iff.2 hx) isCompact_singleton).cauchySeq (mem_singleton x)
  choose! f hf using fun x hx => cauchySeq_tendsto_of_complete (hpt x hx)
  have hlim : TendstoLocallyUniformlyOn F f atTop Ω :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).2 fun K hK hKc =>
      (hC K hK hKc).tendstoUniformlyOn_of_tendsto fun x hx => hf x (hK hx)
  have h := quaternionDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn hΩ
    (Eventually.of_forall hF) hlim
  exact ⟨f, ⟨h.1.of_le (by exact_mod_cast le_top), h.2⟩, fun j =>
    (tendstoLocallyUniformlyOn_quaternionDirac_iterate hΩ (Eventually.of_forall hF) hlim j).2⟩

end CliffordAnalysis

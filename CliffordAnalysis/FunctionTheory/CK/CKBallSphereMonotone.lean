/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKSubconstant
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicBergmanModule
public import CliffordAnalysis.AnalyticFunctional.RadialMeansHarmonic

/-!
# The sphere integrals of a monogenic function increase

[DB78, Lemma 4.1, p. 572]: for `f` left monogenic in `B_R = B(0, R) ⊆ ℝ^{n+1}` for the CK operator,
`n ≥ 1`, `r ↦ ∫_{∂B_r} |f|₀² dS` increases on `[0, R)` (`monotoneOn_ckBallSphereNormSq`).

## The argument

`|f|₀² = 2ⁿ ∑_A f_A²` (`sq_norm_ofCl`), so `∫_{∂B_r} |f|₀² dS = 2ⁿ ∑_A ∫_{∂B_r} f_A² dS`
(`ckBallSphereNormSq_eq_sum`); the coordinates `f_A` are harmonic, and the sphere integrals of a
harmonic function increase (`monotoneOn_scalarSphereIntegralSq`), after `z ↦ Rz`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory InnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **`∫_{∂B_r} |f|₀² dS = 2ⁿ ∑_A ∫_{∂B_r} f_A² dS`**, for `f` continuous on `∂B_r`. -/
theorem ckBallSphereNormSq_eq_sum {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {r : ℝ} (hc : Continuous fun ω : unitSphere (n + 1) =>
      𝔈 n (f (𝔢 (r • (ω : EuclideanSpace ℝ (Fin (n + 1))))))) :
    ckBallSphereNormSq f r = 2 ^ n * ∑ s, scalarSphereIntegralSq (fun z => 𝔈 n (f (𝔢 z)) s) r := by
  have hi : ∀ s, Integrable (fun ω : unitSphere (n + 1) =>
      𝔈 n (f (𝔢 (r • (ω : EuclideanSpace ℝ (Fin (n + 1)))))) s ^ 2) (sphereMeasure (n + 1)) :=
    fun s => integrable_sphereMeasure_of_continuous (((continuous_apply s).comp hc).pow 2)
  unfold ckBallSphereNormSq scalarSphereIntegralSq
  simp_rw [sq_norm_ofCl, ← map_smul, Nat.add_sub_cancel]
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun s _ => hi s,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **[DB78, Lemma 4.1], p. 572**: the sphere integrals `∫_{∂B_r} |f|₀² dS` of `f` left monogenic in
`B(0, R)`, `n ≥ 1`, increase in `r ∈ [0, R)`. -/
theorem monotoneOn_ckBallSphereNormSq (hn : 1 ≤ n) {R : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKMonogenicBall R f) :
    MonotoneOn (ckBallSphereNormSq f) (Ico 0 R) := by
  intro r hr t ht hrt
  have hR : 0 < R := hr.1.trans_lt hr.2
  set u : Finset (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun s z => 𝔈 n (f (𝔢 z)) s
  have hpre : 𝔢 ⁻¹' euclideanBall 0 R = ball 0 R := by
    ext z
    rw [mem_preimage, mem_euclideanBall_iff, map_zero]
  have hH : HarmonicOnNhd (fun z => 𝔈 n (f (𝔢 z))) (ball 0 R) :=
    hpre ▸ harmonicOnNhd_ckCoords_of_ckPointDirac hn (isOpen_euclideanBall 0 R) hf.1 hf.2
  have hu : ∀ s, HarmonicOnNhd (u s) (ball 0 R) := fun s =>
    hH.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s)
  -- the sphere integrals of `f_A` are those of `z ↦ f_A(Rz)`, harmonic in `B(0, 1)`
  have hv : ∀ s, MonotoneOn (scalarSphereIntegralSq fun z => u s (0 + R • z)) (Ico 0 1) :=
    fun s => monotoneOn_scalarSphereIntegralSq (n := n + 1) (by omega)
      (harmonicOnNhd_comp_add_smul_ball hR (hu s))
  have hscale : ∀ s (ρ : ℝ), scalarSphereIntegralSq (u s) ρ =
      R ^ n * scalarSphereIntegralSq (fun z => u s (0 + R • z)) (ρ / R) := fun s ρ => by
    unfold scalarSphereIntegralSq
    simp_rw [zero_add, smul_smul, mul_div_cancel₀ ρ hR.ne', Nat.add_sub_cancel, div_pow]
    field_simp
  have hcont : ∀ ρ ∈ Ico 0 R, Continuous fun ω : unitSphere (n + 1) =>
      𝔈 n (f (𝔢 (ρ • (ω : EuclideanSpace ℝ (Fin (n + 1)))))) := fun ρ hρ =>
    continuous_iff_continuousAt.2 fun ω => by
      have hm : ρ • (ω : EuclideanSpace ℝ (Fin (n + 1))) ∈ ball 0 R := by
        rw [mem_ball_zero_iff, norm_smul, mem_unitSphere_iff.mp ω.2, mul_one, Real.norm_eq_abs,
          abs_of_nonneg hρ.1]
        exact hρ.2
      exact ContinuousAt.comp (g := fun z => 𝔈 n (f (𝔢 z)))
        (f := fun ω : unitSphere (n + 1) => ρ • (ω : EuclideanSpace ℝ (Fin (n + 1))))
        (hH _ hm).1.continuousAt (continuous_subtype_val.const_smul ρ).continuousAt
  rw [ckBallSphereNormSq_eq_sum (hcont r hr), ckBallSphereNormSq_eq_sum (hcont t ht)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
  rw [hscale s r, hscale s t]
  refine mul_le_mul_of_nonneg_left (hv s ?_ ?_ (div_le_div_of_nonneg_right hrt hR.le))
    (by positivity)
  · exact ⟨div_nonneg hr.1 hR.le, (div_lt_one hR).2 hr.2⟩
  · exact ⟨div_nonneg ht.1 hR.le, (div_lt_one hR).2 ht.2⟩

/-- `|f|₀²` is continuous where the coordinates of `f` are. -/
theorem continuousOn_sq_norm_ofCl {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {w : Set (EuclideanPoint (n + 1))} (hf : ContinuousOn (fun x => 𝔈 n (f x)) w) :
    ContinuousOn (fun x => ‖CliffordSelf.ofCl (f x)‖ ^ 2) w := by
  simp_rw [sq_norm_ofCl]
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun s _ =>
    ((continuous_apply s).comp_continuousOn hf).pow 2)

/-- **`∫_{B_{R'}} |f|₀² ≤ R' ‖f‖_{2,R}²`** for `f ∈ ML²(∂B_R; A)` and `0 < R' < R`: the ball
integral is `∫₀^{R'} ∫_{∂B_ρ} |f|₀² dS dρ`. -/
theorem setIntegral_euclideanBall_sq_norm_le {R R' : ℝ} (hR' : 0 < R') (hR'R : R' < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSzego R f) :
    ∫ x in euclideanBall 0 R', ‖CliffordSelf.ofCl (f x)‖ ^ 2 ≤ R' * ckSzegoNormSq R f := by
  have hsub : euclideanClosedBall (0 : EuclideanPoint (n + 1)) R' ⊆ euclideanBall 0 R :=
    fun x hx => lt_of_le_of_lt hx hR'R
  have hi : IntegrableOn (fun x => ‖CliffordSelf.ofCl (f x)‖ ^ 2) (euclideanBall 0 R') :=
    ((continuousOn_sq_norm_ofCl (hf.1.1.continuousOn.mono hsub)).integrableOn_compact
      (isCompact_euclideanClosedBall 0 R')).mono_set (euclideanBall_subset_euclideanClosedBall 0 R')
  rw [setIntegral_euclideanBall_of_integrableOn n.succ_pos hi]
  have hS : ∀ ρ ∈ Ioo (0 : ℝ) R', ρ ^ (n + 1 - 1) • ∫ ω, ‖CliffordSelf.ofCl (f (0 + ρ •
      euclideanSpaceEquiv (n + 1) ω))‖ ^ 2 ∂sphereMeasure (n + 1) = ckBallSphereNormSq f ρ :=
    fun ρ _ => by
      rw [ckBallSphereNormSq, integral_const_mul, smul_eq_mul, Nat.add_sub_cancel]
      simp_rw [zero_add]
  rw [setIntegral_congr_fun measurableSet_Ioo hS]
  calc ∫ ρ in Ioo 0 R', ckBallSphereNormSq f ρ
      ≤ ∫ ρ in Ioo 0 R', ckSzegoNormSq R f := by
        refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ =>
          integral_nonneg fun _ => mul_nonneg (pow_nonneg hρ.1.le _) (sq_nonneg _))
          (integrable_const _) (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ => ?_)
        exact le_csSup hf.2 ⟨ρ, ⟨hρ.1, hρ.2.trans hR'R⟩, rfl⟩
    _ = R' * ckSzegoNormSq R f := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hR'.le, sub_zero, smul_eq_mul]

/-- **[DB78, Theorem 4.2, Corollary 1], p. 575**: on a compact `K ⊆ B_R`,
`sup_K |f|₀ ≤ C ‖f‖_{2,R}` for all `f ∈ ML²(∂B_R; A)`, `n ≥ 1`: the bound of `ML²_1(B_{R'}; A)`
[DB78, Theorem 3.2, Corollary 1] on a ball `B_{R'} ⊇ K`, `R' < R`. -/
theorem exists_norm_le_ckSzegoNorm (hn : 1 ≤ n) {R : ℝ} {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKB : K ⊆ euclideanBall 0 R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), IsCKSzego R f →
      ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * √(ckSzegoNormSq R f) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ t ht => absurd ht (notMem_empty t)⟩
  -- a ball `B_{R'}`, `R' < R`, containing `K`
  obtain ⟨R', hR', hR'R, hKR'⟩ : ∃ R', 0 < R' ∧ R' < R ∧ K ⊆ euclideanBall 0 R' := by
    obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn hne continuous_euclideanNorm.continuousOn
    have ha : euclideanNorm t₀ < R := by simpa [euclideanBall] using hKB ht₀
    refine ⟨(euclideanNorm t₀ + R) / 2, ?_, by linarith, fun t ht => ?_⟩
    · linarith [euclideanNorm_nonneg t₀]
    · have : euclideanNorm t ≤ euclideanNorm t₀ := hmax ht
      simp only [euclideanBall, mem_ofPred_eq, sub_zero]
      linarith
  set Ω := euclideanBall (0 : EuclideanPoint (n + 1)) R'
  obtain ⟨C, hC⟩ := exists_norm_le_ckBergmanNorm (k := 1) one_pos hn (isOpen_euclideanBall 0 R')
    hK hKR'
  refine ⟨max C 0 * √R' + 1, by positivity, fun f hf t ht => ?_⟩
  have hsub : Ω ⊆ euclideanBall 0 R := fun x hx => lt_trans hx hR'R
  have hB : IsCKBergman 1 Ω f := by
    refine ⟨(hf.1.1.mono hsub).of_le (by norm_num), fun x hx => hf.1.2 (hsub hx), ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    have hsub' : euclideanClosedBall (0 : EuclideanPoint (n + 1)) R' ⊆ euclideanBall 0 R :=
      fun x hx => lt_of_le_of_lt hx hR'R
    exact ((continuousOn_sq_norm_ofCl (hf.1.1.continuousOn.mono hsub')).integrableOn_compact
      (isCompact_euclideanClosedBall 0 R')).mono_set
      (euclideanBall_subset_euclideanClosedBall 0 R')
  have hnorm : ckBergmanNorm 1 Ω f ≤ √R' * √(ckSzegoNormSq R f) := by
    rw [← Real.sqrt_mul hR'.le, ckBergmanNorm]
    refine Real.sqrt_le_sqrt ?_
    simpa [ckSelf] using setIntegral_euclideanBall_sq_norm_le hR' hR'R hf
  calc ‖CliffordSelf.ofCl (f t)‖ ≤ C * ckBergmanNorm 1 Ω f := hC f hB t ht
    _ ≤ max C 0 * ckBergmanNorm 1 Ω f :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (ckBergmanNorm_nonneg _)
    _ ≤ max C 0 * (√R' * √(ckSzegoNormSq R f)) :=
        mul_le_mul_of_nonneg_left hnorm (le_max_right _ _)
    _ ≤ (max C 0 * √R' + 1) * √(ckSzegoNormSq R f) := by
        nlinarith [Real.sqrt_nonneg (ckSzegoNormSq R f)]

/-- **[DB78, Theorem 4.1], p. 573**: for `t ∈ B_R` there is `C(t) > 0` with
`|f(t)|₀ ≤ C(t) ‖f‖_{2,R}` for all `f ∈ ML²(∂B_R; A)`, `n ≥ 1`. -/
theorem exists_norm_apply_le_ckSzegoNorm (hn : 1 ≤ n) {R : ℝ} {t : EuclideanPoint (n + 1)}
    (ht : t ∈ euclideanBall 0 R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), IsCKSzego R f →
      ‖CliffordSelf.ofCl (f t)‖ ≤ C * √(ckSzegoNormSq R f) := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_ckSzegoNorm hn isCompact_singleton (singleton_subset_iff.2 ht)
  exact ⟨C, hC, fun f hf => h f hf t rfl⟩

/-! ## [DB78, Theorem 4.2] -/

/-- `x ≤ a + b`, `b² ≤ c` give `x² ≤ 2a² + 2c` for `x, a ≥ 0`. -/
theorem sq_add_le_of_le {x a b c : ℝ} (h : x ≤ a + b) (hb : b ^ 2 ≤ c)
    (hx : 0 ≤ x := by positivity) : x ^ 2 ≤ 2 * a ^ 2 + 2 * c := by
  nlinarith [sq_nonneg (a - b), mul_self_le_mul_self hx h]

/-- `(ā b)_A = 2⁻ⁿ (b, a e_A)₀`. -/
theorem coord_cliffordConj_mul (a b : EuclideanCliffordAlgebra n) (s : Finset (Fin n)) :
    𝔈 n (cliffordConj a * b) s =
      (2 ^ n)⁻¹ * cliffordInnerZero n b (a * euclideanCliffordMonomial n s) := by
  rw [euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord, cliffordInnerZero,
    inv_mul_cancel_left₀ (by positivity), cliffordConj_mul, ← mul_assoc,
    cliffordScalarCoord_mul_comm]

/-- The polarization `(u, v)₀ = (|u + v|₀² − |u − v|₀²)/4`. -/
theorem cliffordInnerZero_eq_polar (u v : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n u v =
      (‖CliffordSelf.ofCl (u + v)‖ ^ 2 - ‖CliffordSelf.ofCl (u - v)‖ ^ 2) / 4 := by
  have h1 := norm_add_sq_real (CliffordSelf.ofCl u) (CliffordSelf.ofCl v)
  have h2 := norm_sub_sq_real (CliffordSelf.ofCl u) (CliffordSelf.ofCl v)
  have h3 : inner ℝ (CliffordSelf.ofCl u) (CliffordSelf.ofCl v) = cliffordInnerZero n u v := rfl
  change _ = (‖CliffordSelf.ofCl u + CliffordSelf.ofCl v‖ ^ 2 -
    ‖CliffordSelf.ofCl u - CliffordSelf.ofCl v‖ ^ 2) / 4
  linarith

/-- On the spheres `∂B_ρ`, `ρ < R`, a function continuous on `B_R` is continuous. -/
theorem continuous_sphere_of_continuousOn {R ρ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) (euclideanBall 0 R)) (hρ : ρ ∈ Ico 0 R) :
    Continuous fun ω : unitSphere (n + 1) => 𝔈 n (f (ρ • 𝔢 ω)) := by
  refine hf.comp_continuous ((continuous_const_smul ρ).comp
    ((euclideanSpaceEquiv (n + 1)).continuous.comp continuous_subtype_val)) fun ω => ?_
  change euclideanNorm (ρ • 𝔢 ω - 0) < R
  rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ.1]
  exact hρ.2

theorem integrable_sphere_sq_norm {ρ : ℝ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hc : Continuous fun ω : unitSphere (n + 1) => 𝔈 n (f (ρ • 𝔢 ω))) :
    Integrable (fun ω : unitSphere (n + 1) => ρ ^ n * ‖CliffordSelf.ofCl (f (ρ • 𝔢 ω))‖ ^ 2)
      (sphereMeasure (n + 1)) := by
  refine integrable_sphereMeasure_of_continuous (continuous_const.mul ?_)
  simp_rw [sq_norm_ofCl]
  exact continuous_const.mul (continuous_finsetSum _ fun s _ =>
    ((continuous_apply s).comp hc).pow 2)

theorem ckBallSphereNormSq_nonneg {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ ckBallSphereNormSq f ρ :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg hρ _) (sq_nonneg _)

/-- `‖f‖_{2,r}² → ‖f‖_{2,R}²` as `r → R⁻` [DB78, Definition 4.1], by Lemma 4.1. -/
theorem tendsto_ckBallSphereNormSq (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSzego R f) :
    Tendsto (ckBallSphereNormSq f) (𝓝[<] R) (𝓝 (ckSzegoNormSq R f)) := by
  have hmono := monotoneOn_ckBallSphereNormSq hn hf.1
  refine tendsto_order.2 ⟨fun l hl => ?_, fun m hm => ?_⟩
  · obtain ⟨_, ⟨ρ, hρ, rfl⟩, hlρ⟩ := exists_lt_of_lt_csSup
      ((nonempty_Ioo.2 hR).image _) hl
    filter_upwards [Ioo_mem_nhdsLT hρ.2] with y hy using
      hlρ.trans_le (hmono ⟨hρ.1.le, hρ.2⟩ ⟨hρ.1.le.trans hy.1.le, hy.2⟩ hy.1.le)
  · filter_upwards [Ioo_mem_nhdsLT hR] with y hy using
      (le_csSup hf.2 (mem_image_of_mem _ hy)).trans_lt hm

/-- **[DB78, Theorem 4.2 (i)], p. 574**: `ML²(∂B_R; A)` is a right `A`-module. -/
theorem IsCKSzego.add_mul_const {R : ℝ} {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKSzego R f) (hg : IsCKSzego R g) (a : EuclideanCliffordAlgebra n) :
    IsCKSzego R (fun x => f x + g x * a) := by
  have hcoord : (fun y => 𝔈 n (f y + g y * a)) =
      fun y => 𝔈 n (f y) + cliffordCoordMulRight a (𝔈 n (g y)) := funext fun y => by
    rw [map_add, cliffordCoordMulRight_apply]
  have hgc : ContDiffOn ℝ 1 (fun y => cliffordCoordMulRight a (𝔈 n (g y))) (euclideanBall 0 R) :=
    (cliffordCoordMulRight a).contDiff.comp_contDiffOn hg.1.1
  have hc : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y + g y * a)) (euclideanBall 0 R) := by
    rw [hcoord]
    exact hf.1.1.add hgc
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ b : EuclideanCliffordAlgebra n,
      ‖CliffordSelf.ofCl (b * a)‖ ≤ L * ‖CliffordSelf.ofCl b‖ := by
    set T : CliffordSelf n →L[ℝ] CliffordSelf n :=
      (cliffordSelfCoordEquiv n : EuclideanCliffordCoordinates n →L[ℝ] CliffordSelf n) ∘L
        cliffordCoordMulRight a ∘L
        ((cliffordSelfCoordEquiv n).symm : CliffordSelf n →L[ℝ] EuclideanCliffordCoordinates n)
    refine ⟨‖T‖, fun b => ?_⟩
    have := T.le_opNorm (CliffordSelf.ofCl b)
    convert this using 2
    have hs : (cliffordSelfCoordEquiv n).symm (CliffordSelf.ofCl b) = 𝔈 n b := by
      rw [ContinuousLinearEquiv.symm_apply_eq, cliffordSelfCoordEquiv_apply,
        LinearEquiv.symm_apply_apply]
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hs,
      cliffordCoordMulRight_apply, cliffordSelfCoordEquiv_apply, LinearEquiv.symm_apply_apply]
  obtain ⟨Mf, hMf⟩ := hf.2
  obtain ⟨Mg, hMg⟩ := hg.2
  refine ⟨⟨hc, fun x hx => ?_⟩, ⟨2 * Mf + 2 * L ^ 2 * Mg, ?_⟩⟩
  · have hdf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x :=
      (hf.1.1.contDiffAt ((isOpen_euclideanBall 0 R).mem_nhds hx)).differentiableAt one_ne_zero
    have hdg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x :=
      (hg.1.1.contDiffAt ((isOpen_euclideanBall 0 R).mem_nhds hx)).differentiableAt one_ne_zero
    have hdga : DifferentiableAt ℝ (fun y => 𝔈 n (g y * a)) x := by
      simp_rw [← cliffordCoordMulRight_apply]
      exact (cliffordCoordMulRight a).differentiableAt.comp x hdg
    rw [ckPointDirac_add hdf hdga, ckPointDirac_mul_const hdg, hf.1.2 hx, hg.1.2 hx]
    simp
  · rintro _ ⟨ρ, hρ, rfl⟩
    have hρ' : ρ ∈ Ico 0 R := ⟨hρ.1.le, hρ.2⟩
    have hle : ckBallSphereNormSq (fun x => f x + g x * a) ρ ≤
        2 * ckBallSphereNormSq f ρ + 2 * L ^ 2 * ckBallSphereNormSq g ρ := by
      have iF := integrable_sphere_sq_norm (f := f)
        (continuous_sphere_of_continuousOn (f := f) hf.1.1.continuousOn hρ')
      have iG := integrable_sphere_sq_norm (f := g)
        (continuous_sphere_of_continuousOn (f := g) hg.1.1.continuousOn hρ')
      have iH := integrable_sphere_sq_norm (f := fun x => f x + g x * a)
        (continuous_sphere_of_continuousOn (f := fun x => f x + g x * a) hc.continuousOn hρ')
      unfold ckBallSphereNormSq
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iF.const_mul 2)
        (iG.const_mul (2 * L ^ 2))]
      refine integral_mono iH ((iF.const_mul 2).add (iG.const_mul _)) fun ω => ?_
      have h1 : ‖CliffordSelf.ofCl (f (ρ • 𝔢 ω) + g (ρ • 𝔢 ω) * a)‖ ≤
          ‖CliffordSelf.ofCl (f (ρ • 𝔢 ω))‖ + ‖CliffordSelf.ofCl (g (ρ • 𝔢 ω) * a)‖ :=
        norm_add_le _ _
      have h5 : ‖CliffordSelf.ofCl (g (ρ • 𝔢 ω) * a)‖ ^ 2 ≤
          L ^ 2 * ‖CliffordSelf.ofCl (g (ρ • 𝔢 ω))‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2
      have h4 := sq_add_le_of_le h1 h5
      exact (mul_le_mul_of_nonneg_left h4 (pow_nonneg hρ.1.le _)).trans_eq (by ring)
    have hf' := hMf (mem_image_of_mem _ hρ)
    have hg' := hMg (mem_image_of_mem _ hρ)
    refine hle.trans ?_
    gcongr

/-- The sphere inner product `(f, g)_{2,ρ}` through `‖·‖_{2,ρ}²`, coordinate by coordinate:
`(f, g)_{2,ρ,A} = 2⁻ⁿ (‖g + f e_A‖_{2,ρ}² − ‖g − f e_A‖_{2,ρ}²)/4`, `ρ < R`. -/
theorem ckBallSphereInner_apply_eq {R ρ : ℝ} (hρ : ρ ∈ Ico 0 R)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) (euclideanBall 0 R))
    (hg : ContinuousOn (fun x => 𝔈 n (g x)) (euclideanBall 0 R)) (s : Finset (Fin n)) :
    ckBallSphereInner f g ρ s = (2 ^ n)⁻¹ / 4 *
      (ckBallSphereNormSq (fun x => g x + f x * euclideanCliffordMonomial n s) ρ -
        ckBallSphereNormSq (fun x => g x + f x * -euclideanCliffordMonomial n s) ρ) := by
  set e := euclideanCliffordMonomial n s
  have hcf := continuous_sphere_of_continuousOn hf hρ
  have hcg := continuous_sphere_of_continuousOn hg hρ
  have hmul : ∀ c : EuclideanCliffordAlgebra n, Continuous fun ω : unitSphere (n + 1) =>
      𝔈 n (g (ρ • 𝔢 ω) + f (ρ • 𝔢 ω) * c) := fun c => by
    simp_rw [map_add, ← cliffordCoordMulRight_apply]
    exact hcg.add ((cliffordCoordMulRight c).continuous.comp hcf)
  have hpol : ∀ ω : unitSphere (n + 1), ∀ t, 𝔈 n (cliffordConj (f (ρ • 𝔢 ω)) * g (ρ • 𝔢 ω)) t =
      (2 ^ n)⁻¹ / 4 * (‖CliffordSelf.ofCl (g (ρ • 𝔢 ω) + f (ρ • 𝔢 ω) *
        euclideanCliffordMonomial n t)‖ ^ 2 - ‖CliffordSelf.ofCl (g (ρ • 𝔢 ω) + f (ρ • 𝔢 ω) *
        -euclideanCliffordMonomial n t)‖ ^ 2) := fun ω t => by
    rw [coord_cliffordConj_mul, cliffordInnerZero_eq_polar, mul_neg, ← sub_eq_add_neg]
    ring
  have hsq : ∀ c : EuclideanCliffordAlgebra n, Continuous fun ω : unitSphere (n + 1) =>
      ‖CliffordSelf.ofCl (g (ρ • 𝔢 ω) + f (ρ • 𝔢 ω) * c)‖ ^ 2 := fun c => by
    simp_rw [sq_norm_ofCl]
    exact continuous_const.mul (continuous_finsetSum _ fun s _ =>
      ((continuous_apply s).comp (hmul c)).pow 2)
  have hint : Integrable (fun ω : unitSphere (n + 1) => ρ ^ n • 𝔈 n (cliffordConj (f (ρ • 𝔢 ω)) *
      g (ρ • 𝔢 ω))) (sphereMeasure (n + 1)) := by
    refine integrable_sphereMeasure_of_continuous (Continuous.const_smul ?_ (ρ ^ n))
    refine continuous_pi fun t => ?_
    simp_rw [hpol _ t]
    exact continuous_const.mul ((hsq _).sub (hsq _))
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
    s).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hproj
  have i1 := integrable_sphere_sq_norm (f := fun x => g x + f x * e) (hmul e)
  have i2 := integrable_sphere_sq_norm (f := fun x => g x + f x * -e) (hmul (-e))
  calc ckBallSphereInner f g ρ s
      = ∫ ω, (ρ ^ n • 𝔈 n (cliffordConj (f (ρ • 𝔢 ω)) * g (ρ • 𝔢 ω))) s
          ∂sphereMeasure (n + 1) := hproj.symm
    _ = ∫ ω, (2 ^ n)⁻¹ / 4 * (ρ ^ n * ‖CliffordSelf.ofCl (g (ρ • 𝔢 ω) + f (ρ • 𝔢 ω) * e)‖ ^ 2 -
          ρ ^ n * ‖CliffordSelf.ofCl (g (ρ • 𝔢 ω) + f (ρ • 𝔢 ω) * -e)‖ ^ 2)
          ∂sphereMeasure (n + 1) := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hpol]
        ring
    _ = _ := by
        rw [integral_const_mul, integral_sub i1 i2]
        rfl

/-- **[DB78, Theorem 4.2 (ii)], p. 574**: `(f, g)_{2,R} = lim_{r → R⁻} (f, g)_{2,r}` exists for
`f, g ∈ ML²(∂B_R; A)`, `n ≥ 1`: each coordinate is a combination of `‖·‖_{2,r}²`. -/
theorem exists_tendsto_ckBallSphereInner (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSzego R f)
    (hg : IsCKSzego R g) :
    ∃ L, Tendsto (ckBallSphereInner f g) (𝓝[<] R) (𝓝 L) := by
  refine ⟨fun s => (2 ^ n)⁻¹ / 4 *
    (ckSzegoNormSq R (fun x => g x + f x * euclideanCliffordMonomial n s) -
      ckSzegoNormSq R (fun x => g x + f x * -euclideanCliffordMonomial n s)),
    tendsto_pi_nhds.2 fun s => ?_⟩
  refine (((tendsto_ckBallSphereNormSq hn hR (hg.add_mul_const hf _)).sub
    (tendsto_ckBallSphereNormSq hn hR (hg.add_mul_const hf _))).const_mul _).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with ρ hρ
  exact (ckBallSphereInner_apply_eq ⟨hρ.1.le, hρ.2⟩ hf.1.1.continuousOn hg.1.1.continuousOn
    s).symm

/-- `τ(a) = 2ⁿ a_∅`, in coordinates. -/
theorem cliffordTrace_symm_apply (v : EuclideanCliffordCoordinates n) :
    cliffordTrace n ((𝔈 n).symm v) = 2 ^ n * v ∅ := by
  have h := euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord ((𝔈 n).symm v) ∅
  rw [LinearEquiv.apply_symm_apply, euclideanCliffordMonomial_empty, cliffordConj_one,
    one_mul] at h
  rw [cliffordTrace_apply, h]

/-- `τ (f, f)_{2,r} = ‖f‖_{2,r}²`, `0 ≤ r < R`. -/
theorem cliffordTrace_ckBallSphereInner_self {R ρ : ℝ} (hρ : ρ ∈ Ico 0 R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) (euclideanBall 0 R)) :
    cliffordTrace n ((𝔈 n).symm (ckBallSphereInner f f ρ)) = ckBallSphereNormSq f ρ := by
  rw [cliffordTrace_symm_apply, ckBallSphereInner_apply_eq hρ hf hf, euclideanCliffordMonomial_empty]
  have h0 : ckBallSphereNormSq (fun x => f x + f x * -1) ρ = 0 := by
    have : (fun x => f x + f x * -1) = fun _ => 0 := funext fun x => by
      rw [mul_neg_one, add_neg_cancel]
    rw [this]
    simp only [ckBallSphereNormSq]
    exact integral_eq_zero_of_ae (ae_of_all _ fun ω => by
      rw [show CliffordSelf.ofCl (0 : EuclideanCliffordAlgebra n) = 0 from rfl, norm_zero]
      simp)
  have h4 : ckBallSphereNormSq (fun x => f x + f x * 1) ρ = 4 * ckBallSphereNormSq f ρ := by
    unfold ckBallSphereNormSq
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [mul_one]
    rw [sq_norm_ofCl, sq_norm_ofCl, map_add]
    simp only [Pi.add_apply, ← two_mul, mul_pow, ← Finset.mul_sum]
    ring
  rw [h0, h4]
  field_simp
  ring

/-- **[DB78, Theorem 4.2 (iii)], p. 574**: `τ (f, f)_{2,r} → ‖f‖_{2,R}²` as `r → R⁻`, `n ≥ 1`. -/
theorem tendsto_cliffordTrace_ckBallSphereInner_self (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSzego R f) :
    Tendsto (fun r => cliffordTrace n ((𝔈 n).symm (ckBallSphereInner f f r))) (𝓝[<] R)
      (𝓝 (ckSzegoNormSq R f)) := by
  refine (tendsto_ckBallSphereNormSq hn hR hf).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with ρ hρ
  exact (cliffordTrace_ckBallSphereInner_self ⟨hρ.1.le, hρ.2⟩ hf.1.1.continuousOn).symm

/-- **[DB78, Theorem 4.2 (iii)], p. 574**: `‖f‖_{2,R} = 0` iff `f = 0` in `B_R`, `n ≥ 1`. -/
theorem ckSzegoNormSq_eq_zero_iff (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSzego R f) :
    ckSzegoNormSq R f = 0 ↔ EqOn f 0 (euclideanBall 0 R) := by
  constructor
  · intro h0 t ht
    obtain ⟨C, -, hC⟩ := exists_norm_apply_le_ckSzegoNorm hn ht
    have := hC f hf
    rw [h0, Real.sqrt_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  · intro h0
    have hS : ∀ ρ ∈ Ioo 0 R, ckBallSphereNormSq f ρ = 0 := fun ρ hρ => by
      refine integral_eq_zero_of_ae (ae_of_all _ fun ω => ?_)
      have hm : ρ • 𝔢 ω ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R := by
        change euclideanNorm (ρ • 𝔢 ω - 0) < R
        rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ.1.le]
        exact hρ.2
      simp only [Pi.zero_apply]
      rw [h0 hm, Pi.zero_apply, show CliffordSelf.ofCl (0 : EuclideanCliffordAlgebra n) = 0 from rfl,
        norm_zero]
      simp
    have himg : ckBallSphereNormSq f '' Ioo 0 R = {0} := by
      ext y
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        exact hS ρ hρ
      · rintro rfl
        exact ⟨R / 2, ⟨by positivity, by linarith⟩, hS _ ⟨by positivity, by linarith⟩⟩
    rw [ckSzegoNormSq, himg, csSup_singleton]

end CliffordAnalysis

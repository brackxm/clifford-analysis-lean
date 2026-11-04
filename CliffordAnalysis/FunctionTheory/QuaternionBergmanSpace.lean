/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionMonogenicSpace

/-!
# The quaternion pre-Hilbert space `A_k(Ω, ℍ)`

[BraHM, §5]: for `Ω ⊆ ℝ⁴` open, `A_k(Ω, ℍ)` is the set of left-`(k)`-monogenic `f : Ω → ℍ` whose
`Dʲf`, `j < k`, are square integrable over `Ω` (`IsQuaternionBergman`), with the `ℍ`-valued inner
product `⟨f, g⟩_k = ∫_Ω ∑_{j<k} conj(Dʲf) Dʲg` (`quaternionBergmanInner`) and the norm
`‖f‖_k = (∫_Ω ∑_{j<k} |Dʲf|²)^{1/2}` (`quaternionBergmanNorm`).  The inner product is additive,
hermitian and right-`ℍ`-linear, satisfies Cauchy–Schwarz, and the norm is definite and subadditive
([BraHM, Lemma 5.2]); point evaluation is bounded,
`|f(t)| ≤ (√(2k)/π) max_{j<k} (r^{j−2}/√(j!)) ‖f‖_k` for every closed ball `B(t, r) ⊆ Ω`
([BraHM, Theorem 5.1], `norm_le_quaternionBergmanNorm`), through the mean value theorem
[Bra76a, Theorem 5.1] and the Cauchy–Schwarz inequality on the ball.

The paper's own statements: `Literature/BrackxQuaternionHilbertModule.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-! ## Linearity of `Dʲ` -/

theorem quaternionDirac_iterate_mul_const_eqOn {W : Set (EuclideanPoint 4)} (hW : IsOpen W)
    {F : EuclideanPoint 4 → ℍ} (hF : ContDiffOn ℝ ∞ F W) (c : ℍ) :
    ∀ j : ℕ, EqOn (quaternionDirac^[j] fun y => F y * c) (fun y => (quaternionDirac^[j] F) y * c) W
  | 0 => fun _ _ => rfl
  | j + 1 => fun y hy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      quaternionDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hy)
        (quaternionDirac_iterate_mul_const_eqOn hW hF c j))]
    exact quaternionDirac_mul_const (((contDiffOn_quaternionDirac_iterate (m := 1) j hW
      (hF.of_le (by exact_mod_cast le_top))).contDiffAt (hW.mem_nhds hy)).differentiableAt
        one_ne_zero) c

/-! ## `A_k(Ω, ℍ)` -/

/-- **`A_k(Ω, ℍ)`** [BraHM, §5]: `f` left-`(k)`-monogenic in `Ω` with `|Dʲf|²` integrable over `Ω`,
`j < k`. -/
def IsQuaternionBergman (k : ℕ) (Ω : Set (EuclideanPoint 4)) (f : EuclideanPoint 4 → ℍ) : Prop :=
  ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω ∧
    ∀ j < k, Integrable (fun x => ‖(quaternionDirac^[j] f) x‖ ^ 2) (volume.restrict Ω)

/-- **`⟨f, g⟩_k = ∫_Ω ∑_{j<k} conj(Dʲf) Dʲg dx⁴`** [BraHM, Definition 5.1]. -/
def quaternionBergmanInner (k : ℕ) (Ω : Set (EuclideanPoint 4)) (f g : EuclideanPoint 4 → ℍ) : ℍ :=
  ∫ x in Ω, ∑ j ∈ Finset.range k, star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] g) x

/-- **`‖f‖_k = (∫_Ω ∑_{j<k} |Dʲf|² dx⁴)^{1/2}`** [BraHM, Definition 5.1]. -/
def quaternionBergmanNorm (k : ℕ) (Ω : Set (EuclideanPoint 4)) (f : EuclideanPoint 4 → ℍ) : ℝ :=
  Real.sqrt (∫ x in Ω, ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2)

variable {k : ℕ} {Ω : Set (EuclideanPoint 4)}

theorem IsQuaternionBergman.contDiffOn (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) : ContDiffOn ℝ ∞ f Ω :=
  contDiffOn_of_quaternionDirac_iterate_eqOn_zero hΩ hf.1 hf.2.1

theorem IsQuaternionBergman.continuousOn (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (j : ℕ) : ContinuousOn (quaternionDirac^[j] f) Ω :=
  (contDiffOn_quaternionDirac_iterate (m := 0) j hΩ
    ((hf.contDiffOn hΩ).of_le (by exact_mod_cast le_top))).continuousOn

theorem IsQuaternionBergman.aestronglyMeasurable (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (j : ℕ) :
    AEStronglyMeasurable (quaternionDirac^[j] f) (volume.restrict Ω) :=
  (hf.continuousOn hΩ j).aestronglyMeasurable hΩ.measurableSet

theorem IsQuaternionBergman.integrable_star_mul (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) {j : ℕ} (hj : j < k) :
    Integrable (fun x => star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] g) x)
      (volume.restrict Ω) := by
  refine (((hf.2.2 j hj).add (hg.2.2 j hj)).div_const 2).mono'
    ((hf.aestronglyMeasurable hΩ j).star.mul (hg.aestronglyMeasurable hΩ j))
    (.of_forall fun x => ?_)
  show ‖star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] g) x‖ ≤
    (‖(quaternionDirac^[j] f) x‖ ^ 2 + ‖(quaternionDirac^[j] g) x‖ ^ 2) / 2
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖(quaternionDirac^[j] f) x‖ - ‖(quaternionDirac^[j] g) x‖)]

theorem IsQuaternionBergman.integrable_sum_star_mul (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) :
    Integrable (fun x => ∑ j ∈ Finset.range k,
      star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] g) x) (volume.restrict Ω) :=
  integrable_finsetSum _ fun _ hj => hf.integrable_star_mul hΩ hg (Finset.mem_range.1 hj)

theorem IsQuaternionBergman.integrable_sum_sq {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) :
    Integrable (fun x => ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2)
      (volume.restrict Ω) :=
  integrable_finsetSum _ fun j hj => hf.2.2 j (Finset.mem_range.1 hj)

theorem IsQuaternionBergman.add (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) :
    IsQuaternionBergman k Ω (fun x => f x + g x) := by
  have hadd := quaternionDirac_iterate_add_eqOn hΩ (hf.contDiffOn hΩ) (hg.contDiffOn hΩ)
  refine ⟨hf.1.add hg.1, fun x hx => by rw [hadd k hx]; simp [hf.2.1 hx, hg.2.1 hx],
    fun j hj => ?_⟩
  have hint : Integrable (fun x => 2 * (‖(quaternionDirac^[j] f) x‖ ^ 2 +
      ‖(quaternionDirac^[j] g) x‖ ^ 2)) (volume.restrict Ω) :=
    ((hf.2.2 j hj).add (hg.2.2 j hj)).const_mul 2
  have hm : AEStronglyMeasurable (quaternionDirac^[j] fun y => f y + g y) (volume.restrict Ω) :=
    ((contDiffOn_quaternionDirac_iterate (m := 0) j hΩ
      (((hf.contDiffOn hΩ).add (hg.contDiffOn hΩ)).of_le (by exact_mod_cast le_top))).continuousOn
        |>.aestronglyMeasurable hΩ.measurableSet)
  refine hint.mono' (hm.norm.pow 2) ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => ?_)
  show ‖‖(quaternionDirac^[j] fun y => f y + g y) x‖ ^ 2‖ ≤
    2 * (‖(quaternionDirac^[j] f) x‖ ^ 2 + ‖(quaternionDirac^[j] g) x‖ ^ 2)
  rw [hadd j hx, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_add_le ((quaternionDirac^[j] f) x) ((quaternionDirac^[j] g) x),
    norm_nonneg ((quaternionDirac^[j] f) x), norm_nonneg ((quaternionDirac^[j] g) x),
    norm_nonneg ((quaternionDirac^[j] f) x + (quaternionDirac^[j] g) x),
    sq_nonneg (‖(quaternionDirac^[j] f) x‖ - ‖(quaternionDirac^[j] g) x‖)]

/-! ## [BraHM, Lemma 5.2] -/

/-- **(i)** `⟨f, g + h⟩_k = ⟨f, g⟩_k + ⟨f, h⟩_k`. -/
theorem quaternionBergmanInner_add_right (hΩ : IsOpen Ω) {f g h : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g)
    (hh : IsQuaternionBergman k Ω h) :
    quaternionBergmanInner k Ω f (fun x => g x + h x) =
      quaternionBergmanInner k Ω f g + quaternionBergmanInner k Ω f h := by
  have hadd := quaternionDirac_iterate_add_eqOn hΩ (hg.contDiffOn hΩ) (hh.contDiffOn hΩ)
  rw [quaternionBergmanInner, setIntegral_congr_fun hΩ.measurableSet (g := fun x =>
      (∑ j ∈ Finset.range k, star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] g) x) +
        ∑ j ∈ Finset.range k, star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] h) x)
      fun x hx => by simp only [hadd _ hx, mul_add, Finset.sum_add_distrib],
    integral_add (hf.integrable_sum_star_mul hΩ hg) (hf.integrable_sum_star_mul hΩ hh)]
  rfl

/-- **(ii)** `⟨f, g⟩_k = conj ⟨g, f⟩_k`. -/
theorem quaternionBergmanInner_comm (f g : EuclideanPoint 4 → ℍ) :
    quaternionBergmanInner k Ω f g = star (quaternionBergmanInner k Ω g f) := by
  rw [quaternionBergmanInner, quaternionBergmanInner]
  let S : ℍ ≃ₗ[ℝ] ℍ :=
    { toFun := star, invFun := star, map_add' := star_add,
      map_smul' := fun r q => Quaternion.star_smul r q, left_inv := star_star,
      right_inv := star_star }
  have h := S.toContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict Ω)
    (fun x => ∑ j ∈ Finset.range k, star ((quaternionDirac^[j] g) x) * (quaternionDirac^[j] f) x)
  simp only [LinearEquiv.coe_toContinuousLinearEquiv', S, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, star_sum, star_mul, star_star] at h
  exact h

/-- **(iii)** `⟨f, gλ⟩_k = ⟨f, g⟩_k λ`. -/
theorem quaternionBergmanInner_mul_const (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) (c : ℍ) :
    quaternionBergmanInner k Ω f (fun x => g x * c) = quaternionBergmanInner k Ω f g * c := by
  have hmul := quaternionDirac_iterate_mul_const_eqOn hΩ (hg.contDiffOn hΩ) c
  rw [quaternionBergmanInner, setIntegral_congr_fun hΩ.measurableSet (g := fun x =>
      ((ContinuousLinearMap.mul ℝ ℍ).flip c) (∑ j ∈ Finset.range k,
        star ((quaternionDirac^[j] f) x) * (quaternionDirac^[j] g) x)) fun x hx => by
      simp only [hmul _ hx, ← mul_assoc, ← Finset.sum_mul, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply'],
    ((ContinuousLinearMap.mul ℝ ℍ).flip c).integral_comp_comm (hf.integrable_sum_star_mul hΩ hg)]
  rfl

/-! ## Cauchy–Schwarz -/

theorem sum_mul_le_sqrt_mul_sqrt_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤ √(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (f i))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s f g))

/-- `∫ F G ≤ (∫ F²)^{1/2} (∫ G²)^{1/2}` for nonnegative `F`, `G` with `F²`, `G²` integrable. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hF0 : ∀ a, 0 ≤ F a) (hG0 : ∀ a, 0 ≤ G a) (hFm : AEStronglyMeasurable F μ)
    (hGm : AEStronglyMeasurable G μ) (hF2 : Integrable (fun a => F a ^ 2) μ)
    (hG2 : Integrable (fun a => G a ^ 2) μ) :
    ∫ a, F a * G a ∂μ ≤ √(∫ a, F a ^ 2 ∂μ) * √(∫ a, G a ^ 2 ∂μ) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (.of_forall hF0)
    (.of_forall hG0) (by rw [h2]; exact (memLp_two_iff_integrable_sq hFm).2 hF2)
    (by rw [h2]; exact (memLp_two_iff_integrable_sq hGm).2 hG2)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two, one_div] using h

/-! ## [BraHM, Lemma 5.2] (iv)–(vi) -/

theorem IsQuaternionBergman.aestronglyMeasurable_sqrt (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) :
    AEStronglyMeasurable (fun x => √(∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2))
      (volume.restrict Ω) :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hf.aestronglyMeasurable hΩ j).norm.pow 2)

theorem quaternionBergmanNorm_sq {f : EuclideanPoint 4 → ℍ} :
    quaternionBergmanNorm k Ω f ^ 2 =
      ∫ x in Ω, ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **`⟨f, f⟩_k = ‖f‖_k²`** [BraHM, Definition 5.1]. -/
theorem quaternionBergmanInner_self {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) :
    quaternionBergmanInner k Ω f f = ((quaternionBergmanNorm k Ω f ^ 2 : ℝ) : ℍ) := by
  have hint := hf.integrable_sum_sq
  rw [quaternionBergmanNorm_sq, quaternionBergmanInner]
  have h := ((Algebra.linearMap ℝ ℍ).toContinuousLinearMap).integral_comp_comm hint
  simp only [LinearMap.coe_toContinuousLinearMap', Algebra.linearMap_apply,
    Quaternion.algebraMap_def] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  rw [← Quaternion.algebraMap_def, map_sum]

/-- `∫_Ω ∑_{j<k} |Dʲf| |Dʲg| ≤ ‖f‖_k ‖g‖_k`. -/
theorem integral_sum_norm_mul_le (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) :
    ∫ x in Ω, ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ * ‖(quaternionDirac^[j] g) x‖ ≤
      quaternionBergmanNorm k Ω f * quaternionBergmanNorm k Ω g := by
  set F : EuclideanPoint 4 → ℝ := fun x => √(∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2)
  set G : EuclideanPoint 4 → ℝ := fun x => √(∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] g) x‖ ^ 2)
  have hF2 : (fun x => F x ^ 2) = fun x => ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2 :=
    funext fun x => Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hG2 : (fun x => G x ^ 2) = fun x => ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] g) x‖ ^ 2 :=
    funext fun x => Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hFG : Integrable (fun x => F x * G x) (volume.restrict Ω) := by
    refine ((hf.integrable_sum_sq.add hg.integrable_sum_sq).div_const 2).mono'
      ((hf.aestronglyMeasurable_sqrt hΩ).mul (hg.aestronglyMeasurable_sqrt hΩ))
      (.of_forall fun x => ?_)
    have h1 := congr_fun hF2 x
    have h2 := congr_fun hG2 x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    show F x * G x ≤ ((∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2) +
      ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] g) x‖ ^ 2) / 2
    nlinarith [sq_nonneg (F x - G x)]
  have hsum : Integrable (fun x => ∑ j ∈ Finset.range k,
      ‖(quaternionDirac^[j] f) x‖ * ‖(quaternionDirac^[j] g) x‖) (volume.restrict Ω) :=
    integrable_finsetSum _ fun j hj => (hf.integrable_star_mul hΩ hg (Finset.mem_range.1 hj)).norm.congr
      (.of_forall fun x => by simp only [norm_mul, norm_star])
  calc _ ≤ ∫ x in Ω, F x * G x :=
        integral_mono hsum hFG fun x => sum_mul_le_sqrt_mul_sqrt_real _ _ _
    _ ≤ √(∫ x in Ω, F x ^ 2) * √(∫ x in Ω, G x ^ 2) :=
        integral_mul_le_sqrt_mul_sqrt (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
          (hf.aestronglyMeasurable_sqrt hΩ) (hg.aestronglyMeasurable_sqrt hΩ)
          (hF2 ▸ hf.integrable_sum_sq) (hG2 ▸ hg.integrable_sum_sq)
    _ = _ := by rw [hF2, hG2]; rfl

/-- **(iv)** `|⟨f, g⟩_k| ≤ ‖f‖_k ‖g‖_k`. -/
theorem norm_quaternionBergmanInner_le (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) :
    ‖quaternionBergmanInner k Ω f g‖ ≤ quaternionBergmanNorm k Ω f * quaternionBergmanNorm k Ω g := by
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (integral_sum_norm_mul_le hΩ hf hg))
  refine integral_mono (hf.integrable_sum_star_mul hΩ hg).norm
    (integrable_finsetSum _ fun j hj =>
      (hf.integrable_star_mul hΩ hg (Finset.mem_range.1 hj)).norm.congr
        (.of_forall fun x => by simp only [norm_mul, norm_star])) fun x => ?_
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [norm_mul, norm_star]

/-- **(v)** `‖f‖_k ≥ 0`. -/
theorem quaternionBergmanNorm_nonneg (f : EuclideanPoint 4 → ℍ) : 0 ≤ quaternionBergmanNorm k Ω f :=
  Real.sqrt_nonneg _

/-- **(v)** `‖f‖_k = 0 ⇔ f = 0` in `Ω`, `k ≥ 1`. -/
theorem quaternionBergmanNorm_eq_zero_iff (hk : 0 < k) (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) : quaternionBergmanNorm k Ω f = 0 ↔ EqOn f 0 Ω := by
  constructor
  · intro h
    have h0 : ∫ x in Ω, ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2 = 0 := by
      rw [← quaternionBergmanNorm_sq, h, sq, mul_zero]
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun j _ =>
      sq_nonneg _) hf.integrable_sum_sq).1 h0
    refine Measure.eqOn_open_of_ae_eq (hae.mono fun x hx => ?_) hΩ (hf.continuousOn hΩ 0)
      continuousOn_const
    have h1 : ‖f x‖ ^ 2 ≤ ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖(quaternionDirac^[j] f) x‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_range.2 hk)
    have h2 : ‖f x‖ ^ 2 ≤ 0 := h1.trans (le_of_eq hx)
    simpa using h2
  · intro h
    have hz : ∀ j, EqOn (quaternionDirac^[j] f) 0 Ω := fun j x hx =>
      (quaternionDirac_iterate_eventuallyEq_zero j
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) h)).eq_of_nhds
    rw [quaternionBergmanNorm, setIntegral_congr_fun hΩ.measurableSet (g := fun _ => 0)
      fun x hx => by simp [hz _ hx]]
    simp

/-- **(vi)** `‖f + g‖_k ≤ ‖f‖_k + ‖g‖_k`. -/
theorem quaternionBergmanNorm_add_le (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) :
    quaternionBergmanNorm k Ω (fun x => f x + g x) ≤
      quaternionBergmanNorm k Ω f + quaternionBergmanNorm k Ω g := by
  have hadd := quaternionDirac_iterate_add_eqOn hΩ (hf.contDiffOn hΩ) (hg.contDiffOn hΩ)
  have hcross : Integrable (fun x => ∑ j ∈ Finset.range k,
      ‖(quaternionDirac^[j] f) x‖ * ‖(quaternionDirac^[j] g) x‖) (volume.restrict Ω) :=
    integrable_finsetSum _ fun j hj => (hf.integrable_star_mul hΩ hg (Finset.mem_range.1 hj)).norm.congr
      (.of_forall fun x => by simp only [norm_mul, norm_star])
  have hle : ∫ x in Ω, ∑ j ∈ Finset.range k,
      ‖(quaternionDirac^[j] fun y => f y + g y) x‖ ^ 2 ≤
      (quaternionBergmanNorm k Ω f + quaternionBergmanNorm k Ω g) ^ 2 := by
    calc _ ≤ ∫ x in Ω, ((∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ ^ 2) +
          2 * (∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] f) x‖ * ‖(quaternionDirac^[j] g) x‖) +
          ∑ j ∈ Finset.range k, ‖(quaternionDirac^[j] g) x‖ ^ 2) := by
          refine setIntegral_mono_on (hf.add hΩ hg).integrable_sum_sq
            ((hf.integrable_sum_sq.add (hcross.const_mul 2)).add hg.integrable_sum_sq)
            hΩ.measurableSet fun x hx => ?_
          simp only [hadd _ hx, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          nlinarith [norm_add_le ((quaternionDirac^[j] f) x) ((quaternionDirac^[j] g) x),
            norm_nonneg ((quaternionDirac^[j] f) x + (quaternionDirac^[j] g) x)]
      _ = quaternionBergmanNorm k Ω f ^ 2 +
          2 * (∫ x in Ω, ∑ j ∈ Finset.range k,
            ‖(quaternionDirac^[j] f) x‖ * ‖(quaternionDirac^[j] g) x‖) +
          quaternionBergmanNorm k Ω g ^ 2 := by
          have hA := hf.integrable_sum_sq
          have hB := hg.integrable_sum_sq
          have hC := hcross.const_mul 2
          have e := integral_add (hA.add hC) hB
          simp only [Pi.add_apply] at e
          rw [e, integral_add hA hC, integral_const_mul, quaternionBergmanNorm_sq,
            quaternionBergmanNorm_sq]
      _ ≤ _ := by nlinarith [integral_sum_norm_mul_le hΩ hf hg]
  calc quaternionBergmanNorm k Ω (fun x => f x + g x)
      ≤ √((quaternionBergmanNorm k Ω f + quaternionBergmanNorm k Ω g) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = _ := Real.sqrt_sq (add_nonneg (quaternionBergmanNorm_nonneg f)
        (quaternionBergmanNorm_nonneg g))

/-! ## [BraHM, Theorem 5.1, Corollary 5.1] -/

/-- `∫_B |Dʲf| ≤ vol(B)^{1/2} (∫_Ω |Dʲf|²)^{1/2}` for a ball `B ⊆ Ω`. -/
theorem integral_norm_le_sqrt_volume_mul (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) {j : ℕ} (hj : j < k) {t : EuclideanPoint 4} {r : ℝ}
    (hsub : euclideanClosedBall t r ⊆ Ω) :
    ∫ u in euclideanBall t r, ‖(quaternionDirac^[j] f) u‖ ≤
      √(volume.real (euclideanBall t r)) * √(∫ x in Ω, ‖(quaternionDirac^[j] f) x‖ ^ 2) := by
  have hB : euclideanBall t r ⊆ Ω := (euclideanBall_subset_euclideanClosedBall t r).trans hsub
  have h2 : Integrable (fun x => ‖(quaternionDirac^[j] f) x‖ ^ 2)
      (volume.restrict (euclideanBall t r)) := (hf.2.2 j hj).mono_measure (Measure.restrict_mono hB le_rfl)
  have hfin : volume (euclideanBall t r) < ⊤ :=
    (measure_mono (euclideanBall_subset_euclideanClosedBall t r)).trans_lt
      (isCompact_euclideanClosedBall t r).measure_lt_top
  have h := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (euclideanBall t r))
    (F := fun _ => (1 : ℝ)) (G := fun u => ‖(quaternionDirac^[j] f) u‖) (fun _ => zero_le_one)
    (fun _ => norm_nonneg _) aestronglyMeasurable_const
    (((hf.aestronglyMeasurable hΩ j).mono_measure (Measure.restrict_mono hB le_rfl)).norm)
    (by
      have h1 : IntegrableOn (fun _ => (1 : ℝ)) (euclideanBall t r) volume :=
        integrableOn_const hfin.ne
      simp only [one_pow]
      exact h1) h2
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  exact setIntegral_mono_set (hf.2.2 j hj) (.of_forall fun _ => sq_nonneg _) (.of_forall hB)

/-- **[BraHM, Theorem 5.1]**: for `f ∈ A_k(Ω, ℍ)`, `k ≥ 1`, and a closed ball `B(t, r) ⊆ Ω`,
`|f(t)| ≤ (√(2k)/π) M ‖f‖_k` for every `M ≥ r^{j−2}/√(j!)`, `j < k`. -/
theorem norm_le_quaternionBergmanNorm (hk : 0 < k) (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) {t : EuclideanPoint 4} {r : ℝ} (hr : 0 < r)
    (hsub : euclideanClosedBall t r ⊆ Ω) {M : ℝ}
    (hM : ∀ j < k, r ^ ((j : ℤ) - 2) / √(j.factorial : ℝ) ≤ M) :
    ‖f t‖ ≤ √(2 * k) / Real.pi * M * quaternionBergmanNorm k Ω f := by
  set B := euclideanBall t r
  set N : ℕ → ℝ := fun j => √(∫ x in Ω, ‖(quaternionDirac^[j] f) x‖ ^ 2)
  have hN0 : ∀ j, 0 ≤ N j := fun j => Real.sqrt_nonneg _
  have hvol : volume.real B = Real.pi ^ 2 / 2 * r ^ 4 := by
    rw [volume_real_euclideanBall (by norm_num) t hr.le, sphereMeasure_real_univ_four]
    push_cast
    ring
  have hsqrtvol : √(volume.real B) = Real.pi * r ^ 2 / √2 := by
    rw [hvol, show Real.pi ^ 2 / 2 * r ^ 4 = (Real.pi * r ^ 2) ^ 2 / 2 by ring, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq (by positivity)]
  have hBΩ : B ⊆ Ω := (euclideanBall_subset_euclideanClosedBall t r).trans hsub
  have hintB : ∀ j, IntegrableOn (fun u => ‖(quaternionDirac^[j] f) u‖) B := fun j =>
    (((hf.continuousOn hΩ j).mono hsub).norm.integrableOn_compact
      (isCompact_euclideanClosedBall t r)).mono_set (euclideanBall_subset_euclideanClosedBall t r)
  -- the mean value theorem and the bound of the integrand
  have h1 : ‖f t‖ ≤ (4 / (r ^ 4 * (2 * Real.pi ^ 2))) *
      ∑ j ∈ Finset.range k, (r ^ j / j.factorial) * ∫ u in B, ‖(quaternionDirac^[j] f) u‖ := by
    rw [eq_smul_integral_sum hk hr hΩ hsub hf.1 hf.2.1, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint : Integrable (fun u => ∑ j ∈ Finset.range k,
        (r ^ j / j.factorial) * ‖(quaternionDirac^[j] f) u‖) (volume.restrict B) :=
      integrable_finsetSum _ fun j _ => (hintB j).const_mul _
    refine (norm_integral_le_of_norm_le hint
      ((ae_restrict_mem (measurableSet_euclideanBall t r)).mono fun u hu => ?_)).trans
      (le_of_eq ?_)
    swap
    · rw [integral_finsetSum _ fun j _ => (hintB j).const_mul _]
      simp_rw [integral_const_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_div, abs_pow, Nat.abs_cast]
    have hu0 : |u 0 - t 0| ≤ r := by
      have := abs_apply_le_euclideanNorm (u - t) 0
      simp only [Pi.sub_apply] at this
      exact this.trans (le_of_lt hu)
    gcongr
  -- Cauchy–Schwarz on the ball
  have h2 : ∀ j ∈ Finset.range k, (r ^ j / j.factorial) * ∫ u in B, ‖(quaternionDirac^[j] f) u‖ ≤
      (r ^ j / j.factorial) * (√(volume.real B) * N j) := fun j hj =>
    mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_volume_mul hΩ hf (Finset.mem_range.1 hj) hsub)
      (by positivity)
  have h3 : ∀ j ∈ Finset.range k, (4 / (r ^ 4 * (2 * Real.pi ^ 2))) *
      ((r ^ j / j.factorial) * (√(volume.real B) * N j)) ≤ √2 / Real.pi * (M * N j) := by
    intro j hj
    have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
    have hsq : √(j.factorial : ℝ) ≤ j.factorial := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hz : r ^ ((j : ℤ) - 2) = r ^ j / r ^ 2 := by
      rw [zpow_sub₀ hr.ne', zpow_natCast]
      norm_num
    have hMj := hM j (Finset.mem_range.1 hj)
    rw [hz] at hMj
    have hle : r ^ j / r ^ 2 / j.factorial ≤ M :=
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by positivity)) hsq).trans hMj
    rw [hsqrtvol]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs2 : 0 < √2 := by positivity
    calc (4 / (r ^ 4 * (2 * Real.pi ^ 2))) * ((r ^ j / j.factorial) *
          (Real.pi * r ^ 2 / √2 * N j))
        = √2 / Real.pi * (r ^ j / r ^ 2 / j.factorial * N j) := by
          field_simp
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring
      _ ≤ √2 / Real.pi * (M * N j) := by gcongr
  -- the sum over `j`
  have h4 : ∑ j ∈ Finset.range k, N j ≤ √k * quaternionBergmanNorm k Ω f := by
    have := sum_mul_le_sqrt_mul_sqrt_real (Finset.range k) (fun _ => (1 : ℝ)) N
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [quaternionBergmanNorm, integral_finsetSum _ fun j hj => hf.2.2 j (Finset.mem_range.1 hj)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hM0 : 0 ≤ M := (div_nonneg (zpow_nonneg hr.le _) (Real.sqrt_nonneg _)).trans (hM 0 hk)
  calc ‖f t‖ ≤ _ := h1
    _ ≤ (4 / (r ^ 4 * (2 * Real.pi ^ 2))) * ∑ j ∈ Finset.range k,
          (r ^ j / j.factorial) * (√(volume.real B) * N j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by positivity)
    _ ≤ ∑ j ∈ Finset.range k, √2 / Real.pi * (M * N j) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum h3
    _ = √2 / Real.pi * M * ∑ j ∈ Finset.range k, N j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ √2 / Real.pi * M * (√k * quaternionBergmanNorm k Ω f) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = √(2 * k) / Real.pi * M * quaternionBergmanNorm k Ω f := by
        rw [Real.sqrt_mul (by norm_num)]; ring

/-- **[BraHM, Corollary 5.1]**: on a compact `K ⊆ Ω`, `sup_K |f| ≤ C ‖f‖_k` for all
`f ∈ A_k(Ω, ℍ)`: the seminorms of `F_k(Ω, ℍ)` are weaker on `A_k(Ω, ℍ)` than its norm. -/
theorem exists_norm_le_quaternionBergmanNorm (hk : 0 < k) (hΩ : IsOpen Ω)
    {K : Set (EuclideanPoint 4)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f →
      ∀ t ∈ K, ‖f t‖ ≤ C * quaternionBergmanNorm k Ω f := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set M : ℝ := ∑ j ∈ Finset.range k, δ ^ ((j : ℤ) - 2) / √(j.factorial : ℝ)
  refine ⟨√(2 * k) / Real.pi * M, fun f hf t ht => norm_le_quaternionBergmanNorm hk hΩ hf hδ
    (fun y hy => hδK ?_) fun j hj => Finset.single_le_sum
      (f := fun j : ℕ => δ ^ ((j : ℤ) - 2) / √(j.factorial : ℝ))
      (fun j _ => div_nonneg (zpow_nonneg hδ.le _) (Real.sqrt_nonneg _)) (Finset.mem_range.2 hj)⟩
  refine Metric.mem_cthickening_of_dist_le y t δ K ht ?_
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hδ.le).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_euclideanNorm (y - t) i).trans hy

/-! ## [BraHM, Theorem 5.2]: completeness -/

/-- **Fatou** for nonnegative real functions: a pointwise limit of integrable `G_r ≥ 0` with
`∫ G_r ≤ c` eventually is integrable with `∫ H ≤ c`. -/
theorem integrable_and_integral_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : ℕ → α → ℝ} {H : α → ℝ} (hG0 : ∀ r a, 0 ≤ G r a) (hGi : ∀ r, Integrable (G r) μ)
    (hHm : AEStronglyMeasurable H μ) (hlim : ∀ᵐ a ∂μ, Tendsto (fun r => G r a) atTop (𝓝 (H a)))
    {c : ℝ} (hc : ∀ᶠ r in atTop, ∫ a, G r a ∂μ ≤ c) : Integrable H μ ∧ ∫ a, H a ∂μ ≤ c := by
  have hH0 : 0 ≤ᵐ[μ] H := hlim.mono fun a ha => ge_of_tendsto' ha fun r => hG0 r a
  have hc0 : 0 ≤ c := by
    obtain ⟨r, hr⟩ := hc.exists
    exact (integral_nonneg (hG0 r)).trans hr
  have hlint : ∫⁻ a, ENNReal.ofReal (H a) ∂μ ≤ ENNReal.ofReal c := by
    calc ∫⁻ a, ENNReal.ofReal (H a) ∂μ
        = ∫⁻ a, liminf (fun r => ENNReal.ofReal (G r a)) atTop ∂μ :=
          lintegral_congr_ae (hlim.mono fun a ha =>
            ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
      _ ≤ liminf (fun r => ∫⁻ a, ENNReal.ofReal (G r a) ∂μ) atTop :=
          lintegral_liminf_le' fun r => (hGi r).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal c := liminf_le_of_frequently_le' (hc.mono fun r hr => by
          rw [← ofReal_integral_eq_lintegral_ofReal (hGi r) (.of_forall (hG0 r))]
          exact ENNReal.ofReal_le_ofReal hr).frequently
  have hint : Integrable H μ :=
    ⟨hHm, (hasFiniteIntegral_iff_ofReal hH0).2 (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hH0 hHm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hc0)

theorem IsQuaternionBergman.mul_const (hΩ : IsOpen Ω) {g : EuclideanPoint 4 → ℍ}
    (hg : IsQuaternionBergman k Ω g) (c : ℍ) : IsQuaternionBergman k Ω (fun x => g x * c) := by
  have hmul := quaternionDirac_iterate_mul_const_eqOn hΩ (hg.contDiffOn hΩ) c
  refine ⟨hg.1.mul contDiffOn_const, fun x hx => by rw [hmul k hx]; simp [hg.2.1 hx],
    fun j hj => ((hg.2.2 j hj).mul_const (‖c‖ ^ 2)).congr
      ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => ?_)⟩
  show ‖(quaternionDirac^[j] g) x‖ ^ 2 * ‖c‖ ^ 2 = ‖(quaternionDirac^[j] fun y => g y * c) x‖ ^ 2
  rw [hmul j hx]
  simp only [norm_mul, mul_pow]

theorem IsQuaternionBergman.sub (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) :
    IsQuaternionBergman k Ω (fun x => f x - g x) := by
  have h := hf.add hΩ (hg.mul_const hΩ (-1))
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at h
  exact h

/-- `‖f − g‖_k² = ∫_Ω ∑_{j<k} |Dʲf − Dʲg|²`. -/
theorem quaternionBergmanNorm_sub_sq (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) :
    quaternionBergmanNorm k Ω (fun x => f x - g x) ^ 2 = ∫ x in Ω, ∑ j ∈ Finset.range k,
      ‖(quaternionDirac^[j] f) x - (quaternionDirac^[j] g) x‖ ^ 2 := by
  rw [quaternionBergmanNorm_sq]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => Finset.sum_congr rfl fun j _ => ?_
  rw [quaternionDirac_iterate_sub_eqOn_of_contDiffOn hΩ
    ((hf.contDiffOn hΩ).of_le (by exact_mod_cast le_top))
    ((hg.contDiffOn hΩ).of_le (by exact_mod_cast le_top)) hx]

/-- **[BraHM, Theorem 5.2]**: `A_k(Ω, ℍ)` is complete: a Cauchy sequence for `‖·‖_k` converges
in `‖·‖_k` to an element of `A_k(Ω, ℍ)`. -/
theorem exists_tendsto_quaternionBergmanNorm (hk : 0 < k) (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint 4 → ℍ} (hF : ∀ i, IsQuaternionBergman k Ω (F i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, quaternionBergmanNorm k Ω (fun x => F r x - F s x) < ε) :
    ∃ f, IsQuaternionBergman k Ω f ∧
      Tendsto (fun i => quaternionBergmanNorm k Ω (fun x => f x - F i x)) atTop (𝓝 0) := by
  -- uniformly Cauchy on the compact subsets, by Corollary 5.1
  have hU : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn F atTop K := by
    intro K hKΩ hK
    obtain ⟨C, hCK⟩ := exists_norm_le_quaternionBergmanNorm hk hΩ hK hKΩ
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hC (ε / (|C| + 1)) (by positivity)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have h1 := hCK _ ((hF m).sub hΩ (hF n)) x hx
    have h2 := hN m hm n hn
    rw [dist_eq_norm]
    calc ‖F m x - F n x‖ ≤ C * quaternionBergmanNorm k Ω (fun x => F m x - F n x) := h1
      _ ≤ |C| * quaternionBergmanNorm k Ω (fun x => F m x - F n x) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (quaternionBergmanNorm_nonneg _)
      _ ≤ |C| * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left h2.le (abs_nonneg C)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg C]
  obtain ⟨f, hf, hlim⟩ := exists_limit_of_uniformCauchySeqOn hΩ (fun i => ⟨(hF i).1, (hF i).2.1⟩) hU
  have hpt : ∀ j, ∀ x ∈ Ω, Tendsto (fun i => (quaternionDirac^[j] (F i)) x) atTop
      (𝓝 ((quaternionDirac^[j] f) x)) := fun j x hx => (hlim j).tendsto_at hx
  have hfs : ContDiffOn ℝ ∞ f Ω := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hΩ hf.1 hf.2
  have hfm : ∀ j, AEStronglyMeasurable (quaternionDirac^[j] f) (volume.restrict Ω) := fun j =>
    ((contDiffOn_quaternionDirac_iterate (m := 0) j hΩ
      (hfs.of_le (by exact_mod_cast le_top))).continuousOn).aestronglyMeasurable hΩ.measurableSet
  -- Fatou, against a fixed `F s`
  have hfatou : ∀ s, ∀ c : ℝ, (∀ᶠ r in atTop,
      quaternionBergmanNorm k Ω (fun x => F r x - F s x) ^ 2 ≤ c) →
      Integrable (fun x => ∑ j ∈ Finset.range k,
        ‖(quaternionDirac^[j] f) x - (quaternionDirac^[j] (F s)) x‖ ^ 2) (volume.restrict Ω) ∧
      ∫ x in Ω, ∑ j ∈ Finset.range k,
        ‖(quaternionDirac^[j] f) x - (quaternionDirac^[j] (F s)) x‖ ^ 2 ≤ c := by
    intro s c hc
    refine integrable_and_integral_le_of_tendsto (G := fun r x => ∑ j ∈ Finset.range k,
        ‖(quaternionDirac^[j] (F r)) x - (quaternionDirac^[j] (F s)) x‖ ^ 2)
      (fun r x => Finset.sum_nonneg fun j _ => sq_nonneg _) (fun r => ?_)
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        ((hfm j).sub ((hF s).aestronglyMeasurable hΩ j)).norm.pow 2)
      ((ae_restrict_mem hΩ.measurableSet).mono fun x hx =>
        tendsto_finsetSum _ fun j _ => (((hpt j x hx).sub tendsto_const_nhds).norm.pow 2))
      (hc.mono fun r hr => by rwa [← quaternionBergmanNorm_sub_sq hΩ (hF r) (hF s)])
    have h := ((hF r).sub hΩ (hF s)).integrable_sum_sq
    refine h.congr ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [quaternionDirac_iterate_sub_eqOn_of_contDiffOn hΩ
      (((hF r).contDiffOn hΩ).of_le (by exact_mod_cast le_top))
      (((hF s).contDiffOn hΩ).of_le (by exact_mod_cast le_top)) hx]
  -- `f ∈ A_k(Ω, ℍ)`
  obtain ⟨N₁, hN₁⟩ := hC 1 one_pos
  have hmem : IsQuaternionBergman k Ω f := by
    refine ⟨hf.1, hf.2, fun j hj => ?_⟩
    obtain ⟨hint, -⟩ := hfatou N₁ 1 (eventually_atTop.2 ⟨N₁, fun r hr => by
      have := hN₁ r hr N₁ le_rfl
      nlinarith [quaternionBergmanNorm_nonneg (k := k) (Ω := Ω) (fun x => F r x - F N₁ x)]⟩)
    have hsum := (hint.const_mul 2).add (((hF N₁).2.2 j hj).const_mul 2)
    refine hsum.mono' ((hfm j).norm.pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖(quaternionDirac^[j] f) x - (quaternionDirac^[j] (F N₁)) x‖ ^ 2 ≤
        ∑ i ∈ Finset.range k, ‖(quaternionDirac^[i] f) x - (quaternionDirac^[i] (F N₁)) x‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖(quaternionDirac^[i] f) x -
        (quaternionDirac^[i] (F N₁)) x‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_range.2 hj)
    have h2 := norm_le_insert' ((quaternionDirac^[j] f) x) ((quaternionDirac^[j] (F N₁)) x)
    show ‖(quaternionDirac^[j] f) x‖ ^ 2 ≤ 2 * (∑ i ∈ Finset.range k,
        ‖(quaternionDirac^[i] f) x - (quaternionDirac^[i] (F N₁)) x‖ ^ 2) +
      2 * ‖(quaternionDirac^[j] (F N₁)) x‖ ^ 2
    nlinarith [norm_nonneg ((quaternionDirac^[j] f) x - (quaternionDirac^[j] (F N₁)) x),
      norm_nonneg ((quaternionDirac^[j] (F N₁)) x), norm_nonneg ((quaternionDirac^[j] f) x),
      sq_nonneg (‖(quaternionDirac^[j] f) x - (quaternionDirac^[j] (F N₁)) x‖ -
        ‖(quaternionDirac^[j] (F N₁)) x‖)]
  refine ⟨f, hmem, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hC (ε / 2) (by positivity)
  refine ⟨N, fun s hs => ?_⟩
  obtain ⟨-, hle⟩ := hfatou s ((ε / 2) ^ 2) (eventually_atTop.2 ⟨N, fun r hr => by
    have := hN r hr s hs
    nlinarith [quaternionBergmanNorm_nonneg (k := k) (Ω := Ω) (fun x => F r x - F s x)]⟩)
  rw [← quaternionBergmanNorm_sub_sq hΩ hmem (hF s)] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (quaternionBergmanNorm_nonneg _)]
  nlinarith [quaternionBergmanNorm_nonneg (k := k) (Ω := Ω) (fun x => f x - F s x)]

end CliffordAnalysis

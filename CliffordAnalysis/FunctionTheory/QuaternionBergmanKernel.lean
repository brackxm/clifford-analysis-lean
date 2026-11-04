/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionBergmanSpace

/-!
# The reproducing kernel of `A_k(Ω, ℍ)`

[BraHM, §5, p. 15]: `A_k(Ω, ℍ)` has a reproducing kernel `K(x, t)`: `K(·, t) ∈ A_k(Ω, ℍ)`,
`conj K(x, t) = K(t, x)` and `f(t) = ⟨K(·, t), f⟩_k` (`exists_quaternionBergmanKernel`).

The functions of `A_k(Ω, ℍ)` vanishing off `Ω` form a real vector space
(`QuaternionBergmanSpace`) on which `Re ⟨f, g⟩_k` is a real inner product, complete by
[BraHM, Theorem 5.2]; point evaluation `f ↦ Re f(t)` is bounded by [BraHM, Corollary 5.1], so the
real Riesz representation gives `g_t` with `Re ⟨g_t, f⟩_k = Re f(t)`, and right `ℍ`-linearity,
`⟨g_t, fλ⟩_k = ⟨g_t, f⟩_k λ`, upgrades it to `⟨g_t, f⟩_k = f(t)`: the quaternion form of the paper's
representation of the bounded right-`ℍ`-functional `T_t`. Every `f ∈ A_k(Ω, ℍ)` agrees on `Ω` with
its restriction `𝟙_Ω f`, which vanishes off `Ω`.

The paper's own statements: `Literature/BrackxQuaternionHilbertModule.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

variable {k : ℕ} {Ω : Set (EuclideanPoint 4)}

/-! ## Locality -/

theorem quaternionDirac_iterate_eventuallyEq (j : ℕ) {F G : EuclideanPoint 4 → ℍ}
    {x : EuclideanPoint 4} (h : F =ᶠ[𝓝 x] G) : quaternionDirac^[j] F =ᶠ[𝓝 x] quaternionDirac^[j] G := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      quaternionDirac_congr_of_eventuallyEq hy]

theorem quaternionDirac_iterate_indicator_eqOn (hΩ : IsOpen Ω) (f : EuclideanPoint 4 → ℍ)
    (j : ℕ) : EqOn (quaternionDirac^[j] (Ω.indicator f)) (quaternionDirac^[j] f) Ω := fun _ hx =>
  (quaternionDirac_iterate_eventuallyEq j (eventually_of_mem (hΩ.mem_nhds hx)
    fun _ hy => indicator_of_mem hy f)).eq_of_nhds

theorem isQuaternionBergman_zero : IsQuaternionBergman k Ω (fun _ => 0) := by
  have h0 : ∀ j, quaternionDirac^[j] (fun _ : EuclideanPoint 4 => (0 : ℍ)) = fun _ => 0 := fun j =>
    Function.iterate_fixed (by funext _; simp [quaternionDirac, quaternionPartial]) j
  exact ⟨contDiffOn_const, fun _ _ => by rw [h0]; rfl, fun j _ => by simp [h0]⟩

theorem IsQuaternionBergman.indicator (hΩ : IsOpen Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) : IsQuaternionBergman k Ω (Ω.indicator f) := by
  have he := quaternionDirac_iterate_indicator_eqOn hΩ f
  refine ⟨hf.1.congr fun y hy => indicator_of_mem hy f, fun x hx => by rw [he k hx, hf.2.1 hx],
    fun j hj => (hf.2.2 j hj).congr ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => ?_)⟩
  simp only [he j hx]

theorem quaternionBergmanInner_indicator_right (hΩ : IsOpen Ω) (g f : EuclideanPoint 4 → ℍ) :
    quaternionBergmanInner k Ω g (Ω.indicator f) = quaternionBergmanInner k Ω g f :=
  setIntegral_congr_fun hΩ.measurableSet fun x hx => by
    simp only [quaternionDirac_iterate_indicator_eqOn hΩ f _ hx]

/-- `Re(a c) = Re(b c)` for every `c` forces `a = b`. -/
theorem quaternion_eq_of_re_mul_eq {a b : ℍ} (h : ∀ c : ℍ, (a * c).re = (b * c).re) : a = b := by
  have h1 := h (star (a - b))
  have h2 : ((a - b) * star (a - b)).re = 0 := by rw [sub_mul, Quaternion.re_sub, h1, sub_self]
  rw [Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_zero] at h2
  exact sub_eq_zero.1 h2

/-! ## [BraHM, Lemma 6.4]: `A_i(Ω, ℍ)` a closed subspace of `A_k(Ω, ℍ)` -/

theorem quaternionDirac_iterate_eqOn_zero_of_le {i j : ℕ} (hΩ : IsOpen Ω) (hij : i ≤ j)
    {f : EuclideanPoint 4 → ℍ} (hf : EqOn (quaternionDirac^[i] f) 0 Ω) :
    EqOn (quaternionDirac^[j] f) 0 Ω := fun x hx => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact (quaternionDirac_iterate_eventuallyEq_zero m
    (eventually_of_mem (hΩ.mem_nhds hx) fun y hy => hf hy)).eq_of_nhds

/-- `A_i(Ω, ℍ) ⊆ A_k(Ω, ℍ)` for `i ≤ k`. -/
theorem IsQuaternionBergman.mono {i : ℕ} (hΩ : IsOpen Ω) (hik : i ≤ k) {f : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman i Ω f) : IsQuaternionBergman k Ω f := by
  refine ⟨(hf.contDiffOn hΩ).of_le (by exact_mod_cast le_top),
    quaternionDirac_iterate_eqOn_zero_of_le hΩ hik hf.2.1, fun j hj => ?_⟩
  by_cases hji : j < i
  · exact hf.2.2 j hji
  · have h0 := quaternionDirac_iterate_eqOn_zero_of_le hΩ (not_lt.1 hji) hf.2.1
    exact (integrable_zero _ _ _).congr ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => by
      simp [h0 hx])

/-- On `A_i(Ω, ℍ)`, the norm of `A_k(Ω, ℍ)`, `i ≤ k`, is that of `A_i(Ω, ℍ)`. -/
theorem quaternionBergmanNorm_eq_of_le {i : ℕ} (hΩ : IsOpen Ω) (hik : i ≤ k)
    {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman i Ω f) :
    quaternionBergmanNorm k Ω f = quaternionBergmanNorm i Ω f := by
  unfold quaternionBergmanNorm
  congr 1
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  rw [← Finset.sum_range_add_sum_Ico _ hik]
  simp only [add_eq_left]
  exact Finset.sum_eq_zero fun j hj => by
    simp [quaternionDirac_iterate_eqOn_zero_of_le hΩ (Finset.mem_Ico.1 hj).1 hf.2.1 hx]

/-- On `A_i(Ω, ℍ)`, the inner product of `A_k(Ω, ℍ)`, `i ≤ k`, is that of `A_i(Ω, ℍ)`. -/
theorem quaternionBergmanInner_eq_of_le {i : ℕ} (hΩ : IsOpen Ω) (hik : i ≤ k)
    {f g : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman i Ω f) :
    quaternionBergmanInner k Ω f g = quaternionBergmanInner i Ω f g := by
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  rw [← Finset.sum_range_add_sum_Ico _ hik]
  simp only [add_eq_left]
  exact Finset.sum_eq_zero fun j hj => by
    simp [quaternionDirac_iterate_eqOn_zero_of_le hΩ (Finset.mem_Ico.1 hj).1 hf.2.1 hx]

/-- **[BraHM, Lemma 6.4]**, closedness: a `‖·‖_k`-limit in `A_k(Ω, ℍ)` of functions of
`A_i(Ω, ℍ)`, `i < k`, belongs to `A_i(Ω, ℍ)`. -/
theorem isQuaternionBergman_of_tendsto {i : ℕ} (hik : i < k) (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint 4 → ℍ} (hF : ∀ n, IsQuaternionBergman i Ω (F n))
    {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f)
    (hlim : Tendsto (fun n => quaternionBergmanNorm k Ω (fun x => f x - F n x)) atTop (𝓝 0)) :
    IsQuaternionBergman i Ω f := by
  have hFk : ∀ n, IsQuaternionBergman k Ω (F n) := fun n => (hF n).mono hΩ hik.le
  -- `∫_Ω |Dⁱf|² ≤ ‖f − Fₙ‖_k²`
  have hle : ∀ n, ∫ x in Ω, ‖(quaternionDirac^[i] f) x‖ ^ 2 ≤
      quaternionBergmanNorm k Ω (fun x => f x - F n x) ^ 2 := fun n => by
    rw [quaternionBergmanNorm_sub_sq hΩ hf (hFk n)]
    refine setIntegral_mono_on (hf.2.2 i hik) ((hf.sub hΩ (hFk n)).integrable_sum_sq.congr
      ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => Finset.sum_congr rfl fun j _ => by
        rw [quaternionDirac_iterate_sub_eqOn_of_contDiffOn hΩ
          ((hf.contDiffOn hΩ).of_le (by exact_mod_cast le_top))
          (((hFk n).contDiffOn hΩ).of_le (by exact_mod_cast le_top)) hx]))
      hΩ.measurableSet fun x hx => ?_
    have h1 := Finset.single_le_sum (f := fun j => ‖(quaternionDirac^[j] f) x -
      (quaternionDirac^[j] (F n)) x‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_range.2 hik)
    simpa [(hF n).2.1 hx] using h1
  have hzero : ∫ x in Ω, ‖(quaternionDirac^[i] f) x‖ ^ 2 = 0 := by
    have h2 := hlim.pow 2
    rw [zero_pow two_ne_zero] at h2
    exact le_antisymm (ge_of_tendsto h2 (Eventually.of_forall hle))
      (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hf.2.2 i hik)).1 hzero
  have hDi : EqOn (quaternionDirac^[i] f) 0 Ω :=
    Measure.eqOn_open_of_ae_eq (hae.mono fun x hx => by simpa using hx) hΩ
      (hf.continuousOn hΩ i) continuousOn_const
  exact ⟨((hf.contDiffOn hΩ).of_le (by exact_mod_cast le_top)), hDi,
    fun j hj => hf.2.2 j (hj.trans hik)⟩

/-! ## The real Hilbert space -/

/-- The functions of `A_k(Ω, ℍ)` vanishing off `Ω`, a real vector space. -/
def quaternionBergmanSubmodule (k : ℕ) (hΩ : IsOpen Ω) : Submodule ℝ (EuclideanPoint 4 → ℍ) where
  carrier := {f | IsQuaternionBergman k Ω f ∧ ∀ x ∉ Ω, f x = 0}
  zero_mem' := ⟨isQuaternionBergman_zero, fun _ _ => rfl⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hΩ hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  smul_mem' r f hf := by
    have e : r • f = fun x => f x * (r : ℍ) := funext fun x => (Quaternion.mul_coe_eq_smul _ _).symm
    rw [e]
    exact ⟨hf.1.mul_const hΩ r, fun x hx => by simp [hf.2 x hx]⟩

/-- **`A_k(Ω, ℍ)`** as a type: its functions vanishing off `Ω`. -/
def QuaternionBergmanSpace (k : ℕ) (hΩ : IsOpen Ω) : Type :=
  quaternionBergmanSubmodule k hΩ

namespace QuaternionBergmanSpace

variable {hΩ : IsOpen Ω}

instance : AddCommGroup (QuaternionBergmanSpace k hΩ) :=
  inferInstanceAs (AddCommGroup (quaternionBergmanSubmodule k hΩ))

instance : Module ℝ (QuaternionBergmanSpace k hΩ) :=
  inferInstanceAs (Module ℝ (quaternionBergmanSubmodule k hΩ))

/-- The function of an element. -/
def val (f : QuaternionBergmanSpace k hΩ) : EuclideanPoint 4 → ℍ :=
  Subtype.val (show quaternionBergmanSubmodule k hΩ from f)

theorem val_mem (f : QuaternionBergmanSpace k hΩ) : IsQuaternionBergman k Ω f.val :=
  (show quaternionBergmanSubmodule k hΩ from f).2.1

theorem val_eq_zero (f : QuaternionBergmanSpace k hΩ) {x : EuclideanPoint 4} (hx : x ∉ Ω) :
    f.val x = 0 :=
  (show quaternionBergmanSubmodule k hΩ from f).2.2 x hx

theorem val_injective : Function.Injective (val : QuaternionBergmanSpace k hΩ → _) :=
  fun f g h => Subtype.val_injective (a₁ := (show quaternionBergmanSubmodule k hΩ from f))
    (a₂ := (show quaternionBergmanSubmodule k hΩ from g)) h

theorem val_add (f g : QuaternionBergmanSpace k hΩ) : (f + g).val = fun x => f.val x + g.val x :=
  rfl

theorem val_sub (f g : QuaternionBergmanSpace k hΩ) : (f - g).val = fun x => f.val x - g.val x :=
  rfl

theorem val_smul (r : ℝ) (f : QuaternionBergmanSpace k hΩ) :
    (r • f).val = fun x => f.val x * (r : ℍ) :=
  funext fun _ => (Quaternion.mul_coe_eq_smul _ _).symm

/-- The element of a function of `A_k(Ω, ℍ)` vanishing off `Ω`. -/
def mk (f : EuclideanPoint 4 → ℍ) (hf : IsQuaternionBergman k Ω f) (h0 : ∀ x ∉ Ω, f x = 0) :
    QuaternionBergmanSpace k hΩ :=
  show quaternionBergmanSubmodule k hΩ from ⟨f, hf, h0⟩

theorem val_mk (f : EuclideanPoint 4 → ℍ) (hf : IsQuaternionBergman k Ω f)
    (h0 : ∀ x ∉ Ω, f x = 0) : (mk (hΩ := hΩ) f hf h0).val = f :=
  rfl

/-- `Re ⟨f, g⟩_k`, a real inner product. -/
instance instCore [hk : Fact (0 < k)] : InnerProductSpace.Core ℝ (QuaternionBergmanSpace k hΩ) where
  inner f g := (quaternionBergmanInner k Ω f.val g.val).re
  conj_inner_symm f g := by
    simp only [starRingEnd_apply, star_trivial]
    rw [quaternionBergmanInner_comm f.val, Quaternion.re_star]
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real]
    rw [quaternionBergmanInner_self f.val_mem, Quaternion.re_coe]
    positivity
  add_left f g h := by
    rw [val_add, quaternionBergmanInner_comm, quaternionBergmanInner_add_right hΩ h.val_mem
      f.val_mem g.val_mem, star_add, Quaternion.re_add, quaternionBergmanInner_comm f.val,
      quaternionBergmanInner_comm g.val, Quaternion.re_star, Quaternion.re_star]
  smul_left f g r := by
    simp only [starRingEnd_apply, star_trivial]
    rw [val_smul, quaternionBergmanInner_comm, quaternionBergmanInner_mul_const hΩ g.val_mem
      f.val_mem, Quaternion.re_star, Quaternion.mul_coe_eq_smul, Quaternion.re_smul, smul_eq_mul,
      quaternionBergmanInner_comm g.val, Quaternion.re_star]
  definite f h := by
    have h1 : quaternionBergmanNorm k Ω f.val ^ 2 = 0 := by
      have := h
      rw [quaternionBergmanInner_self f.val_mem, Quaternion.re_coe] at this
      exact this
    have h2 := (quaternionBergmanNorm_eq_zero_iff hk.out hΩ f.val_mem).1
      (pow_eq_zero_iff two_ne_zero |>.1 h1)
    refine val_injective (funext fun x => ?_)
    by_cases hx : x ∈ Ω
    · exact h2 hx
    · exact f.val_eq_zero hx

variable [Fact (0 < k)]

instance : NormedAddCommGroup (QuaternionBergmanSpace k hΩ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (QuaternionBergmanSpace k hΩ) :=
  InnerProductSpace.ofCore _

theorem inner_eq (f g : QuaternionBergmanSpace k hΩ) :
    ⟪f, g⟫_ℝ = (quaternionBergmanInner k Ω f.val g.val).re :=
  rfl

theorem norm_eq (f : QuaternionBergmanSpace k hΩ) : ‖f‖ = quaternionBergmanNorm k Ω f.val := by
  rw [norm_eq_sqrt_real_inner, inner_eq, quaternionBergmanInner_self f.val_mem, Quaternion.re_coe,
    Real.sqrt_sq (quaternionBergmanNorm_nonneg _)]

end QuaternionBergmanSpace

/-- `‖F‖_k` depends only on `F` in `Ω`. -/
theorem quaternionBergmanNorm_congr (hΩ : IsOpen Ω) {F G : EuclideanPoint 4 → ℍ}
    (h : EqOn F G Ω) : quaternionBergmanNorm k Ω F = quaternionBergmanNorm k Ω G := by
  unfold quaternionBergmanNorm
  congr 1
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => Finset.sum_congr rfl fun j _ => ?_
  rw [(quaternionDirac_iterate_eventuallyEq j (eventually_of_mem (hΩ.mem_nhds hx)
    fun y hy => h hy)).eq_of_nhds]

theorem quaternionBergmanNorm_sub_comm (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) :
    quaternionBergmanNorm k Ω (fun x => f x - g x) = quaternionBergmanNorm k Ω (fun x => g x - f x) := by
  have h : quaternionBergmanNorm k Ω (fun x => f x - g x) ^ 2 =
      quaternionBergmanNorm k Ω (fun x => g x - f x) ^ 2 := by
    rw [quaternionBergmanNorm_sub_sq hΩ hf hg, quaternionBergmanNorm_sub_sq hΩ hg hf]
    simp only [norm_sub_rev]
  exact (pow_left_inj₀ (quaternionBergmanNorm_nonneg _) (quaternionBergmanNorm_nonneg _)
    two_ne_zero).1 h

namespace QuaternionBergmanSpace

variable {hΩ : IsOpen Ω} [Fact (0 < k)]

/-- **[BraHM, Theorem 5.2]**: `A_k(Ω, ℍ)` is a real Hilbert space. -/
instance : CompleteSpace (QuaternionBergmanSpace k hΩ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨f, hf, hlim⟩ := exists_tendsto_quaternionBergmanNorm (Fact.out : 0 < k) hΩ
    (F := fun i => (u i).val) (fun i => (u i).val_mem) fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun r hr s hs => ?_⟩
      have := hN r hr s hs
      rwa [dist_eq_norm, norm_eq, val_sub] at this
  set g : QuaternionBergmanSpace k hΩ := mk (Ω.indicator f) (hf.indicator hΩ)
    fun x hx => indicator_of_notMem hx f
  refine ⟨g, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine hlim.congr fun i => ?_
  rw [norm_eq, val_sub, val_mk, quaternionBergmanNorm_sub_comm hΩ hf (u i).val_mem]
  exact (quaternionBergmanNorm_congr hΩ fun x hx => by simp [indicator_of_mem hx]).symm

/-- `f ↦ Re f(t)`, bounded by [BraHM, Corollary 5.1]. -/
def evalRe (t : EuclideanPoint 4) (ht : t ∈ Ω) : StrongDual ℝ (QuaternionBergmanSpace k hΩ) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (f.val t).re
      map_add' := fun f g => by rw [val_add, Quaternion.re_add]
      map_smul' := fun r f => by
        show ((r • f).val t).re = r • (f.val t).re
        rw [val_smul]
        show (f.val t * (r : ℍ)).re = r • (f.val t).re
        rw [Quaternion.mul_coe_eq_smul, Quaternion.re_smul] }
    (by
      obtain ⟨C, hC⟩ := exists_norm_le_quaternionBergmanNorm (Fact.out : 0 < k) hΩ
        isCompact_singleton (singleton_subset_iff.2 ht)
      refine ⟨C, fun f => ?_⟩
      have h1 := hC f.val f.val_mem t rfl
      have h2 : |(f.val t).re| ≤ ‖f.val t‖ := by
        have : (f.val t).re ^ 2 ≤ ‖f.val t‖ ^ 2 := by
          rw [sq ‖f.val t‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
          nlinarith [sq_nonneg (f.val t).imI, sq_nonneg (f.val t).imJ, sq_nonneg (f.val t).imK]
        exact (Real.abs_le_sqrt this).trans_eq (Real.sqrt_sq (norm_nonneg _))
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      rw [norm_eq]
      exact h2.trans h1)

theorem evalRe_apply (t : EuclideanPoint 4) (ht : t ∈ Ω) (f : QuaternionBergmanSpace k hΩ) :
    evalRe t ht f = (f.val t).re :=
  rfl

/-- `fλ`. -/
def mulRight (f : QuaternionBergmanSpace k hΩ) (c : ℍ) : QuaternionBergmanSpace k hΩ :=
  mk (fun x => f.val x * c) (f.val_mem.mul_const hΩ c) fun x hx => by simp [f.val_eq_zero hx]

/-- **The representer of `T_t`**: `⟨g_t, f⟩_k = f(t)`. -/
theorem quaternionBergmanInner_riesz (t : EuclideanPoint 4) (ht : t ∈ Ω)
    (f : QuaternionBergmanSpace k hΩ) :
    quaternionBergmanInner k Ω
      ((InnerProductSpace.toDual ℝ (QuaternionBergmanSpace k hΩ)).symm (evalRe t ht)).val f.val =
      f.val t := by
  set g := (InnerProductSpace.toDual ℝ (QuaternionBergmanSpace k hΩ)).symm (evalRe t ht)
  refine quaternion_eq_of_re_mul_eq fun c => ?_
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := mulRight f c) (y := evalRe t ht)
  rw [inner_eq, evalRe_apply] at h
  rw [← quaternionBergmanInner_mul_const hΩ g.val_mem f.val_mem c]
  exact h

end QuaternionBergmanSpace

/-- **The reproducing kernel of `A_k(Ω, ℍ)`** [BraHM, §5, p. 15]: there is `K(x, t)` with
`K(·, t) ∈ A_k(Ω, ℍ)`, `conj K(x, t) = K(t, x)` and `f(t) = ⟨K(·, t), f⟩_k` for all
`f ∈ A_k(Ω, ℍ)` and `t ∈ Ω`, `k ≥ 1`. -/
theorem exists_quaternionBergmanKernel (hk : 0 < k) (hΩ : IsOpen Ω) :
    ∃ K : EuclideanPoint 4 → EuclideanPoint 4 → ℍ,
      (∀ t ∈ Ω, IsQuaternionBergman k Ω (fun x => K x t)) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ω, star (K x t) = K t x) ∧
      ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f → ∀ t ∈ Ω,
        f t = quaternionBergmanInner k Ω (fun x => K x t) f := by
  have : Fact (0 < k) := ⟨hk⟩
  classical
  let g : EuclideanPoint 4 → QuaternionBergmanSpace k hΩ := fun t =>
    if ht : t ∈ Ω then (InnerProductSpace.toDual ℝ (QuaternionBergmanSpace k hΩ)).symm
      (QuaternionBergmanSpace.evalRe t ht) else 0
  have hg : ∀ t (ht : t ∈ Ω), g t = (InnerProductSpace.toDual ℝ (QuaternionBergmanSpace k hΩ)).symm
      (QuaternionBergmanSpace.evalRe t ht) := fun t ht => by
    simp only [g, ht, ↓reduceDIte]
  have hrep : ∀ f : EuclideanPoint 4 → ℍ, IsQuaternionBergman k Ω f → ∀ t ∈ Ω,
      f t = quaternionBergmanInner k Ω (g t).val f := by
    intro f hf t ht
    have h := QuaternionBergmanSpace.quaternionBergmanInner_riesz t ht
      (QuaternionBergmanSpace.mk (hΩ := hΩ) (Ω.indicator f) (hf.indicator hΩ)
        fun x hx => indicator_of_notMem hx f)
    rw [QuaternionBergmanSpace.val_mk, quaternionBergmanInner_indicator_right hΩ,
      indicator_of_mem ht] at h
    rw [hg t ht, h]
  refine ⟨fun x t => (g t).val x, fun t _ => (g t).val_mem, fun x hx t ht => ?_,
    fun f hf t ht => hrep f hf t ht⟩
  show star ((g t).val x) = (g x).val t
  rw [hrep _ (g t).val_mem x hx, hrep _ (g x).val_mem t ht, ← quaternionBergmanInner_comm]

end CliffordAnalysis

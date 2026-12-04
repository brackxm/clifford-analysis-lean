/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionBergmanBasis
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionIteratedDerivConvergence

/-!
# The indicator of Fantappié of a functional on `F_k(Ω, ℍ)`

[BraHM, Theorem 4.2]: a right-`ℍ`-functional `T` on `F_k(Ω, ℍ)`, `k ≥ 1`, with
`|T(f)| ≤ C sup_K |f|` for a compact `K ⊆ Ω`, is `T(f) = ∫ t(s) Dᵏ(fφ)(s) ds⁴` for a locally
integrable `t` and every `φ ∈ D(Ω, ℝ)` equal to `1` in an open `U ⊇ K`
(`exists_quaternion_fantappie`).

## The argument

The typescript's: `T` depends on `f|_K` only, and on the subspace of `C(K, ℍ)` of these restrictions
it is right-`ℍ`-linear and bounded; its real part extends by the real Hahn–Banach theorem, and
`T̃(u) = L(u) − L(u i) i − L(u j) j − L(u k) k` is a right-`ℍ`-linear extension
(`exists_quaternion_extension`, the quaternionic Hahn–Banach theorem). By Corollary 4.2, `f` on `K`
is the `C(K, ℍ)`-valued integral of `s ↦ g_k(· − s) Dᵏ(φf)(s)` over `supp φ ∖ U`, where the kernels
are continuous in `s` (`ContinuousMap.curry`), and `T̃` passes through the integral. The typescript
represents `T̃` by a right-`ℍ`-measure `μ` (its Lemma 4.1) and takes `t(s) = ∫ dμ(x) g_k(x − s)`;
here `t(s) = T̃(g_k(· − s)|_K)` for `s ∉ U`, which is the same, and `t = 0` on `U`, where `Dᵏ(φf)`
vanishes.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-! ## Right-`ℍ`-linear extensions -/

local notation "𝐢" => (⟨0, 1, 0, 0⟩ : ℍ)
local notation "𝐣" => (⟨0, 0, 1, 0⟩ : ℍ)
local notation "𝐤" => (⟨0, 0, 0, 1⟩ : ℍ)

theorem quaternion_eq_re_sub (q : ℍ) :
    q = (q.re : ℍ) - ((q * 𝐢).re : ℍ) * 𝐢 - ((q * 𝐣).re : ℍ) * 𝐣 -
      ((q * 𝐤).re : ℍ) * 𝐤 := by
  ext <;> simp

theorem quaternion_eq_sum_units (c : ℍ) :
    c = (c.re : ℍ) + (c.imI : ℍ) * 𝐢 + (c.imJ : ℍ) * 𝐣 + (c.imK : ℍ) * 𝐤 := by
  ext <;> simp

theorem abs_re_le_norm_quaternion (q : ℍ) : |q.re| ≤ ‖q‖ := by
  have h : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg q)]
  exact Real.sqrt_le_sqrt h

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Right multiplication by a constant quaternion on `C(X, ℍ)`. -/
def rightMulConstCLM (c : ℍ) : C(X, ℍ) →L[ℝ] C(X, ℍ) :=
  (ContinuousLinearMap.mul ℝ C(X, ℍ)).flip (ContinuousMap.const X c)

theorem rightMulConstCLM_apply (c : ℍ) (u : C(X, ℍ)) :
    rightMulConstCLM c u = u * ContinuousMap.const X c := rfl

/-- **The right-`ℍ`-linear map of a real functional**:
`T u = L(u) − L(u i) i − L(u j) j − L(u k) k`. -/
def quaternionOfReal (L : C(X, ℍ) →L[ℝ] ℝ) : C(X, ℍ) →L[ℝ] ℍ :=
  L.smulRight (1 : ℍ) - (L.comp (rightMulConstCLM 𝐢)).smulRight 𝐢 -
    (L.comp (rightMulConstCLM 𝐣)).smulRight 𝐣 -
    (L.comp (rightMulConstCLM 𝐤)).smulRight 𝐤

theorem quaternionOfReal_apply (L : C(X, ℍ) →L[ℝ] ℝ) (u : C(X, ℍ)) :
    quaternionOfReal L u = (L u : ℍ) - (L (u * ContinuousMap.const X 𝐢) : ℍ) * 𝐢 -
      (L (u * ContinuousMap.const X 𝐣) : ℍ) * 𝐣 -
      (L (u * ContinuousMap.const X 𝐤) : ℍ) * 𝐤 := by
  have h1 : ∀ r : ℝ, r • (1 : ℍ) = (r : ℍ) := fun r => by ext <;> simp
  simp [quaternionOfReal, rightMulConstCLM_apply, Quaternion.coe_mul_eq_smul, h1]

omit [CompactSpace X] in
theorem mul_const_mul_const (u : C(X, ℍ)) (a b : ℍ) :
    u * ContinuousMap.const X a * ContinuousMap.const X b = u * ContinuousMap.const X (a * b) := by
  ext x <;> simp [mul_assoc]

theorem quaternionOfReal_mul_unit (L : C(X, ℍ) →L[ℝ] ℝ) (u : C(X, ℍ)) :
    quaternionOfReal L (u * ContinuousMap.const X 𝐢) = quaternionOfReal L u * 𝐢 ∧
    quaternionOfReal L (u * ContinuousMap.const X 𝐣) = quaternionOfReal L u * 𝐣 ∧
    quaternionOfReal L (u * ContinuousMap.const X 𝐤) = quaternionOfReal L u * 𝐤 := by
  have hII : 𝐢 * 𝐢 = -1 := by ext <;> simp
  have hJJ : 𝐣 * 𝐣 = -1 := by ext <;> simp
  have hKK : 𝐤 * 𝐤 = -1 := by ext <;> simp
  have hIJ : 𝐢 * 𝐣 = 𝐤 := by ext <;> simp
  have hJI : 𝐣 * 𝐢 = -𝐤 := by ext <;> simp
  have hJK : 𝐣 * 𝐤 = 𝐢 := by ext <;> simp
  have hKJ : 𝐤 * 𝐣 = -𝐢 := by ext <;> simp
  have hKI : 𝐤 * 𝐢 = 𝐣 := by ext <;> simp
  have hIK : 𝐢 * 𝐤 = -𝐣 := by ext <;> simp
  have hneg : ∀ (v : C(X, ℍ)) (a : ℍ),
      v * ContinuousMap.const X (-a) = -(v * ContinuousMap.const X a) := fun v a => by
    ext x <;> simp
  simp only [quaternionOfReal_apply, mul_const_mul_const, hII, hJJ, hKK, hIJ, hJI, hJK, hKJ, hKI,
    hIK, hneg, map_neg]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp

/-- `quaternionOfReal L` is right-`ℍ`-linear. -/
theorem quaternionOfReal_mul_const (L : C(X, ℍ) →L[ℝ] ℝ) (u : C(X, ℍ)) (c : ℍ) :
    quaternionOfReal L (u * ContinuousMap.const X c) = quaternionOfReal L u * c := by
  obtain ⟨hI, hJ, hK⟩ := quaternionOfReal_mul_unit L u
  have hu : u * ContinuousMap.const X c = c.re • u + c.imI • (u * ContinuousMap.const X 𝐢) +
      c.imJ • (u * ContinuousMap.const X 𝐣) + c.imK • (u * ContinuousMap.const X 𝐤) := by
    ext x <;> simp <;> ring
  rw [hu, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hI, hJ, hK]
  conv_rhs => rw [quaternion_eq_sum_units c]
  simp only [mul_add, Quaternion.coe_mul_eq_smul, mul_smul_comm]
  ext <;> simp <;> ring

/-- **Hahn–Banach for right-`ℍ`-linear functionals on `C(X, ℍ)`**: a right-`ℍ`-linear `τ` on a
subspace closed under right multiplication by constants, `‖τ u‖ ≤ C ‖u‖`, extends to a continuous
right-`ℍ`-linear map on `C(X, ℍ)`: the real part extends by the real Hahn–Banach theorem, and
`T u = L(u) − L(u i) i − L(u j) j − L(u k) k` rebuilds it. -/
theorem exists_quaternion_extension (V : Submodule ℝ C(X, ℍ))
    (hV : ∀ u ∈ V, ∀ c : ℍ, u * ContinuousMap.const X c ∈ V) (τ : V →ₗ[ℝ] ℍ)
    (hτ : ∀ (u : V) (c : ℍ), τ ⟨u * ContinuousMap.const X c, hV u u.2 c⟩ = τ u * c) {C : ℝ}
    (hC : ∀ u : V, ‖τ u‖ ≤ C * ‖(u : C(X, ℍ))‖) :
    ∃ T : C(X, ℍ) →L[ℝ] ℍ, (∀ u : V, T u = τ u) ∧
      ∀ u c, T (u * ContinuousMap.const X c) = T u * c := by
  let ℓ : V →L[ℝ] ℝ := ((QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).comp τ).mkContinuous C fun u => by
    rw [Real.norm_eq_abs]
    exact (abs_re_le_norm_quaternion _).trans (hC u)
  obtain ⟨L, hL, -⟩ := exists_extension_norm_eq V ℓ
  refine ⟨quaternionOfReal L, fun u => ?_, quaternionOfReal_mul_const L⟩
  have hc : ∀ c : ℍ, L ((u : C(X, ℍ)) * ContinuousMap.const X c) = (τ u * c).re := fun c => by
    have := hL ⟨_, hV u u.2 c⟩
    simp only at this
    rw [this, LinearMap.mkContinuous_apply, LinearMap.comp_apply, hτ]
    rfl
  have h1 : L u = (τ u).re := by
    rw [hL u, LinearMap.mkContinuous_apply, LinearMap.comp_apply]
    rfl
  rw [quaternionOfReal_apply, h1, hc, hc, hc]
  exact (quaternion_eq_re_sub _).symm

/-! ## `F_k(Ω, ℍ)` restricted to a compact set -/

section Fk

variable {k : ℕ} {Ω : Set (EuclideanPoint 4)}

/-- `f c + g ∈ F_k(Ω, ℍ)` for `f, g ∈ F_k(Ω, ℍ)`. -/
theorem quaternionFk_mul_add (hΩ : IsOpen Ω) {f g : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω)
    (hg : ContDiffOn ℝ k g Ω ∧ EqOn (quaternionDirac^[k] g) 0 Ω) (c : ℍ) :
    ContDiffOn ℝ k (fun x => f x * c + g x) Ω ∧
      EqOn (quaternionDirac^[k] fun x => f x * c + g x) 0 Ω := by
  have hfs := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hΩ hf.1 hf.2
  have hgs := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hΩ hg.1 hg.2
  refine ⟨(hf.1.mul contDiffOn_const).add hg.1, fun y hy => ?_⟩
  rw [quaternionDirac_iterate_add_eqOn hΩ (hfs.mul contDiffOn_const) hgs k hy]
  dsimp only
  rw [quaternionDirac_iterate_mul_const_eqOn hΩ hfs c k hy]
  have h1 := hf.2 hy
  have h2 := hg.2 hy
  simp only [Pi.zero_apply] at h1 h2 ⊢
  rw [h1, h2]
  simp

theorem quaternionFk_zero :
    ContDiffOn ℝ k (fun _ : EuclideanPoint 4 => (0 : ℍ)) Ω ∧
      EqOn (quaternionDirac^[k] fun _ : EuclideanPoint 4 => (0 : ℍ)) 0 Ω :=
  ⟨contDiffOn_const, fun y _ => by rw [quaternionDirac_iterate_zero]; rfl⟩

variable {K : Set (EuclideanPoint 4)} {T : (EuclideanPoint 4 → ℍ) → ℍ} {C : ℝ}

/-- `T 0 = 0` for a right-`ℍ`-functional. -/
theorem quaternionFunctional_zero
    (hT : ∀ f g : EuclideanPoint 4 → ℍ, ∀ c : ℍ,
      (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) →
      (ContDiffOn ℝ k g Ω ∧ EqOn (quaternionDirac^[k] g) 0 Ω) →
      T (fun x => f x * c + g x) = T f * c + T g) : T (fun _ => 0) = 0 := by
  have h := hT _ _ 1 quaternionFk_zero quaternionFk_zero
  simp only [mul_one, add_zero] at h
  have : T (fun _ => 0) + T (fun _ => 0) = T (fun _ => 0) + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

/-- **A functional bounded by `C sup_K |f|` depends on `f` on `K` only.** -/
theorem quaternionFunctional_eq_of_eqOn (hΩ : IsOpen Ω)
    (hT : ∀ f g : EuclideanPoint 4 → ℍ, ∀ c : ℍ,
      (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) →
      (ContDiffOn ℝ k g Ω ∧ EqOn (quaternionDirac^[k] g) 0 Ω) →
      T (fun x => f x * c + g x) = T f * c + T g)
    (hC : ∀ f : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) →
      ∀ M : ℝ, (∀ x ∈ K, ‖f x‖ ≤ M) → ‖T f‖ ≤ C * M)
    {f g : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω)
    (hg : ContDiffOn ℝ k g Ω ∧ EqOn (quaternionDirac^[k] g) 0 Ω) (heq : ∀ x ∈ K, f x = g x) :
    T f = T g := by
  have h := hT g f (-1) hg hf
  have hb := hC _ (quaternionFk_mul_add hΩ hg hf (-1)) 0 fun x hx => by
    simp [heq x hx]
  rw [mul_zero, norm_le_zero_iff, h] at hb
  rw [mul_neg_one] at hb
  exact (neg_add_eq_zero.1 hb).symm

end Fk

/-! ## The indicator of Fantappié -/

/-- **[BraHM, Theorem 4.2]**: a right-`ℍ`-functional `T` on `F_k(Ω, ℍ)`, `k ≥ 1`, with
`|T(f)| ≤ C sup_K |f|`, `K ⊆ Ω` compact, is `T(f) = ∫ t(s) Dᵏ(φf)(s) ds⁴` for a locally integrable
`t`, `φ ∈ D(Ω, ℝ)` equal to `1` on an open `U ⊇ K`: `T` extends to `C(K, ℍ)` (Hahn–Banach), `f`
on `K` is the `C(K, ℍ)`-valued integral `∫ g_k(· − s) Dᵏ(φf)(s) ds` over `supp φ ∖ U`, and
`t(s) = T̃(g_k(· − s))` off `U`. -/
theorem exists_quaternion_fantappie {k : ℕ} (hk : 0 < k) {Ω : Set (EuclideanPoint 4)}
    (hΩ : IsOpen Ω) (T : (EuclideanPoint 4 → ℍ) → ℍ)
    (hT : ∀ f g : EuclideanPoint 4 → ℍ, ∀ c : ℍ,
      (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) →
      (ContDiffOn ℝ k g Ω ∧ EqOn (quaternionDirac^[k] g) 0 Ω) →
      T (fun x => f x * c + g x) = T f * c + T g)
    {K : Set (EuclideanPoint 4)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {C : ℝ}
    (hC : ∀ f : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) →
      ∀ M : ℝ, (∀ x ∈ K, ‖f x‖ ≤ M) → ‖T f‖ ≤ C * M)
    {φ : EuclideanPoint 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) (hφK : ∃ U, IsOpen U ∧ K ⊆ U ∧ EqOn φ 1 U) :
    ∃ t : EuclideanPoint 4 → ℍ, LocallyIntegrable t ∧
      ∀ f : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω) →
        T f = ∫ x, t x * (quaternionDirac^[k] fun y => φ y • f y) x := by
  classical
  obtain ⟨U, hUo, hKU, hφU⟩ := hφK
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set P : (EuclideanPoint 4 → ℍ) → Prop :=
    fun f => ContDiffOn ℝ k f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω with hPdef
  have hcont : ∀ f, P f → ContinuousOn f K := fun f hf =>
    (contDiffOn_of_quaternionDirac_iterate_eqOn_zero hΩ hf.1 hf.2).continuousOn.mono hKΩ
  -- the restrictions to `K`
  let V : Submodule ℝ C(K, ℍ) :=
    { carrier := {u | ∃ f, P f ∧ ∀ x : K, u x = f x}
      zero_mem' := ⟨fun _ => 0, quaternionFk_zero, fun _ => rfl⟩
      add_mem' := by
        rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
        exact ⟨fun x => f x * 1 + g x, quaternionFk_mul_add hΩ hf hg 1, fun x => by
          simp [hu, hv]⟩
      smul_mem' := by
        rintro r u ⟨f, hf, hu⟩
        refine ⟨fun x => f x * (r : ℍ) + (fun _ => (0 : ℍ)) x,
          quaternionFk_mul_add hΩ hf quaternionFk_zero r, fun x => ?_⟩
        show r • u x = f x * (r : ℍ) + 0
        rw [hu, add_zero, ← Quaternion.coe_mul_eq_smul, (Quaternion.coe_commute r (f x)).eq] }
  have hVc : ∀ u ∈ V, ∀ c : ℍ, u * ContinuousMap.const K c ∈ V := by
    rintro u ⟨f, hf, hu⟩ c
    exact ⟨fun x => f x * c + (fun _ => (0 : ℍ)) x, quaternionFk_mul_add hΩ hf quaternionFk_zero c,
      fun x => by simp [hu]⟩
  have hT0 : T (fun _ => 0) = 0 := quaternionFunctional_zero hT
  have hEq := fun {f g : EuclideanPoint 4 → ℍ} (hf : P f) (hg : P g) (h : ∀ x ∈ K, f x = g x) =>
    quaternionFunctional_eq_of_eqOn hΩ hT hC hf hg h
  let τ : V →ₗ[ℝ] ℍ :=
    { toFun := fun u => T (Classical.choose u.2)
      map_add' := fun u v => by
        obtain ⟨hf, hu⟩ := Classical.choose_spec u.2
        obtain ⟨hg, hv⟩ := Classical.choose_spec v.2
        obtain ⟨hw, huv⟩ := Classical.choose_spec (u + v).2
        rw [hEq hw (quaternionFk_mul_add hΩ hf hg 1) fun x hx => by
          rw [← huv ⟨x, hx⟩]; simp [hu ⟨x, hx⟩, hv ⟨x, hx⟩], hT _ _ 1 hf hg, mul_one]
      map_smul' := fun r u => by
        obtain ⟨hf, hu⟩ := Classical.choose_spec u.2
        obtain ⟨hw, hru⟩ := Classical.choose_spec (r • u).2
        rw [hEq hw (quaternionFk_mul_add hΩ hf quaternionFk_zero r) fun x hx => by
          rw [← hru ⟨x, hx⟩]
          show r • (u : C(K, ℍ)) ⟨x, hx⟩ = _ * (r : ℍ) + 0
          rw [hu ⟨x, hx⟩, add_zero, ← Quaternion.coe_mul_eq_smul,
            (Quaternion.coe_commute r _).eq],
          hT _ _ r hf quaternionFk_zero, hT0, add_zero, RingHom.id_apply,
          ← Quaternion.coe_mul_eq_smul, (Quaternion.coe_commute r _).eq] }
  have hτ : ∀ (u : V) (c : ℍ), τ ⟨u * ContinuousMap.const K c, hVc u u.2 c⟩ = τ u * c := by
    intro u c
    obtain ⟨hf, hu⟩ := Classical.choose_spec u.2
    obtain ⟨hw, huc⟩ := Classical.choose_spec (hVc u u.2 c)
    show T _ = T _ * c
    rw [hEq hw (quaternionFk_mul_add hΩ hf quaternionFk_zero c) fun x hx => by
      rw [← huc ⟨x, hx⟩]; simp [hu ⟨x, hx⟩], hT _ _ c hf quaternionFk_zero, hT0, add_zero]
  have hCτ : ∀ u : V, ‖τ u‖ ≤ C * ‖(u : C(K, ℍ))‖ := by
    intro u
    obtain ⟨hf, hu⟩ := Classical.choose_spec u.2
    exact hC _ hf _ fun x hx => by
      rw [← hu ⟨x, hx⟩]; exact (u : C(K, ℍ)).norm_coe_le_norm _
  obtain ⟨Tt, hTt, hTtc⟩ := exists_quaternion_extension V hVc τ hτ hCτ
  have hTres : ∀ f (hf : P f), Tt ⟨K.domRestrict f, (hcont f hf).domRestrict⟩ = T f := by
    intro f hf
    have hu : (⟨K.domRestrict f, (hcont f hf).domRestrict⟩ : C(K, ℍ)) ∈ V := ⟨f, hf, fun _ => rfl⟩
    rw [hTt ⟨_, hu⟩]
    obtain ⟨hg, hgu⟩ := Classical.choose_spec hu
    exact hEq hg hf fun x hx => (hgu ⟨x, hx⟩).symm
  -- the kernels `g_k(· − s)` on `K`, `s ∉ U`
  have hne : ∀ s ∈ Uᶜ, ∀ x ∈ K, x - s ≠ 0 := fun s hs x hx h =>
    hs (sub_eq_zero.1 h ▸ hKU hx)
  let Fc : C((Uᶜ : Set (EuclideanPoint 4)) × K, ℍ) :=
    ⟨fun p => quaternionKernel k (p.2.1 - p.1.1), continuous_iff_continuousAt.2 fun p =>
      (continuousAt_quaternionKernel k (hne _ p.1.2 _ p.2.2)).comp
        (f := fun p : (Uᶜ : Set (EuclideanPoint 4)) × K => (p.2 : EuclideanPoint 4) - p.1)
        (by fun_prop)⟩
  let Gc : C((Uᶜ : Set (EuclideanPoint 4)), C(K, ℍ)) := Fc.curry
  have hGc : ∀ (s : (Uᶜ : Set (EuclideanPoint 4))) (x : K),
      Gc s x = quaternionKernel k (x.1 - s.1) := fun _ _ => rfl
  let g : EuclideanPoint 4 → ℍ := fun s => if hs : s ∈ Uᶜ then Tt (Gc ⟨s, hs⟩) else 0
  have hgcont : ContinuousOn g Uᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Tt.continuous.comp Gc.continuous).congr fun s => ?_
    simp [g, Set.domRestrict, show (s : EuclideanPoint 4) ∉ U from s.2]
  refine ⟨g, ?_, fun f hf => ?_⟩
  · rw [locallyIntegrable_iff]
    intro c hc
    have h1 : IntegrableOn g (c ∩ Uᶜ) :=
      (hgcont.mono inter_subset_right).integrableOn_compact (hc.inter_right hUo.isClosed_compl)
    have h2 : IntegrableOn g (c ∩ U) :=
      (integrableOn_zero (μ := volume)).congr_fun (fun s hs => by simp [g, hs.2])
        (hc.measurableSet.inter hUo.measurableSet)
    exact (h1.union h2).mono_set fun s hs => by
      by_cases hsU : s ∈ U
      · exact Or.inr ⟨hs, hsU⟩
      · exact Or.inl ⟨hs, hsU⟩
  -- the representation of `f` on `K`
  set h := quaternionDirac^[k] fun y => φ y • f y with hhdef
  have hUΩ : U ⊆ Ω := fun s hs => hφΩ (subset_tsupport _ (by simp [hφU hs]))
  have hhU : ∀ s ∈ U, h s = 0 := fun s hs => by
    have heq : (fun y => φ y • f y) =ᶠ[𝓝 s] f :=
      Filter.eventually_of_mem (hUo.mem_nhds hs) fun y hy => by simp [hφU hy]
    rw [hhdef, (quaternionDirac_iterate_eventuallyEq k heq).eq_of_nhds]
    exact hf.2 (hUΩ hs)
  have hhS : ∀ s ∉ tsupport φ, h s = 0 := fun s hs =>
    quaternionDirac_iterate_eq_zero_of_notMem_tsupport k fun hm =>
      hs (tsupport_smul_subset_left _ _ hm)
  have hsm := contDiff_smul_of_tsupport_subset_quaternion hΩ hf.1 hφ hφΩ
  have hhc : Continuous h := continuousOn_univ.1
    (contDiffOn_quaternionDirac_iterate (m := 0) k isOpen_univ
      (by simpa using hsm.contDiffOn)).continuousOn
  set S := tsupport φ ∩ Uᶜ
  have hS : IsCompact S := hφc.isCompact.inter_right hUo.isClosed_compl
  have hSU : S ⊆ Uᶜ := inter_subset_right
  have hoff : ∀ s ∉ S, h s = 0 := fun s hs => by
    by_cases hsU : s ∈ U
    · exact hhU s hsU
    · exact hhS s fun hφs => hs ⟨hφs, hsU⟩
  let Ψ : EuclideanPoint 4 → C(K, ℍ) := fun s =>
    if hs : s ∈ Uᶜ then Gc ⟨s, hs⟩ * ContinuousMap.const K (h s) else 0
  have hΨc : ContinuousOn Ψ Uᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Gc.continuous.mul (ContinuousMap.const'.continuous.comp
      (hhc.comp continuous_subtype_val))).congr fun s => ?_
    simp [Ψ, Set.domRestrict, show (s : EuclideanPoint 4) ∉ U from s.2]
  have hΨi : IntegrableOn Ψ S := (hΨc.mono hSU).integrableOn_compact hS
  have hres : (⟨K.domRestrict f, (hcont f hf).domRestrict⟩ : C(K, ℍ)) = ∫ s in S, Ψ s := by
    ext1 x
    have hx : φ x = 1 := hφU (hKU x.2)
    rw [show (∫ s in S, Ψ s) x = ∫ s in S, Ψ s x from
      ((ContinuousMap.evalCLM ℝ x).integral_comp_comm hΨi).symm]
    show f x = _
    rw [eq_integral_smul_cutoff hk hΩ hf.1 hφ hφc hφΩ hx, ← hhdef,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
        (f := fun s => quaternionKernel k (x - s) * h s) fun s hs => by
          simp only [hoff s hs, mul_zero]]
    refine setIntegral_congr_fun hS.measurableSet fun s hs => ?_
    have hsU : s ∉ U := hSU hs
    simp [Ψ, hsU, hGc]
  have hR : ∫ x, g x * h x = ∫ x in S, g x * h x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      simp only [hoff s hs, mul_zero]).symm
  rw [← hTres f hf, hres, ← ContinuousLinearMap.integral_comp_comm _ hΨi, hR]
  refine setIntegral_congr_fun hS.measurableSet fun s hs => ?_
  have hsU : s ∈ Uᶜ := hSU hs
  simp only [Ψ, g, hsU, ↓reduceDIte]
  exact hTtc _ _

end CliffordAnalysis

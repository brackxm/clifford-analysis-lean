/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionBergmanInductiveLimit
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionBergmanSeparable
public import ClassicalAnalysis.Operator.FunctionalCompletion

/-!
# The functional completion `A_r(Ω, ℍ)` with reproducing kernel `K_∞`

[Bra74, §4] for `f : ℝ⁴ → ℍ`. The union `A(Ω, ℍ) = ⋃_k A_k(Ω, ℍ)` of the spaces of
`FunctionTheory/Quaternion/QuaternionBergmanSpace.lean`, its functions taken to vanish off `Ω`, is
a real pre-Hilbert space `QuaternionBergmanUnion` with `Re ⟨f, g⟩`, `⟨f, g⟩ = ⟨f, g⟩_N` for any `N`
with `f, g ∈ A_N` ([Bra74, §3]); `fλ` is a bounded real operator on it with
`Re ⟨fλ, g⟩ = Re ⟨f, g λ̄⟩`. On `Ω₀ = {t ∈ Ω : lim_k K_k(t, t) < ∞}` (`quaternionOmegaZero`) the
evaluations `f ↦ f(t)` are bounded by `C_t` ([Bra74, Lemma 4.1]), and the functional completion of
`ClassicalAnalysis/Operator/FunctionalCompletion.lean` for them is `A_r(Ω, ℍ)`
(`QuaternionFunctionalCompletion`): functions `Ω₀ → ℍ`, the pointwise limits of the Cauchy sequences
of `A(Ω, ℍ)` ([Bra74, Definition 4.1]), complete ([Bra74, Theorem 4.1]), with `A(Ω, ℍ)` restricted
to `Ω₀` dense in it ([Bra74, Theorem 4.3]) and separable ([Bra74, Theorem 4.4]).

The quaternion inner product of the completion `Â`, `⟨f̂, ĝ⟩ = lim ⟨fₙ, gₙ⟩`, is
`Re ⟨ξ, η⟩ + Re ⟨ξi, η⟩ i + Re ⟨ξj, η⟩ j + Re ⟨ξk, η⟩ k` (`completionQuaternionInner`), and that of
`A_r(Ω, ℍ)` is `⟨f_r, g_r⟩_r = ⟨Pf̂, Pĝ⟩` ([Bra74, Definition 4.2]). For `t ∈ Ω₀` the kernels
`K_k(·, t)` converge in `Â` ([Bra74, Lemma 4.5]) to an element of `Lᗮ` whose function is
`K_∞(·, t) = lim_k K_k(·, t)` ([Bra74, Definition 4.3]), and `⟨K_∞(·, t), f_r⟩_r = f_r(t)` for every
`f_r ∈ A_r(Ω, ℍ)`: `K_∞` is the reproducing kernel of `A_r(Ω, ℍ)` ([Bra74, Theorem 4.2],
`quaternionCompletionInner_kernelLim`).

The paper's own statements: `Literature/Brackx1974QuaternionHilbertSpaces.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology UniformSpace
open scoped InnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

variable {Ω : Set (EuclideanPoint 4)}

/-! ## The inner product does not depend on the level -/

/-- `⟨f, g⟩_a = ⟨f, g⟩_b` for `f ∈ A_a ∩ A_b`. -/
theorem quaternionBergmanInner_eq_of_mem (hΩ : IsOpen Ω) {a b : ℕ} {f : EuclideanPoint 4 → ℍ}
    (ha : IsQuaternionBergman a Ω f) (hb : IsQuaternionBergman b Ω f) (g : EuclideanPoint 4 → ℍ) :
    quaternionBergmanInner a Ω f g = quaternionBergmanInner b Ω f g := by
  rcases le_total a b with h | h
  · exact (quaternionBergmanInner_eq_of_le hΩ h ha).symm
  · exact quaternionBergmanInner_eq_of_le hΩ h hb

/-- `‖f‖_a = ‖f‖_b` for `f ∈ A_a ∩ A_b`. -/
theorem quaternionBergmanNorm_eq_of_mem (hΩ : IsOpen Ω) {a b : ℕ} {f : EuclideanPoint 4 → ℍ}
    (ha : IsQuaternionBergman a Ω f) (hb : IsQuaternionBergman b Ω f) :
    quaternionBergmanNorm a Ω f = quaternionBergmanNorm b Ω f := by
  rcases le_total a b with h | h
  · exact (quaternionBergmanNorm_eq_of_le hΩ h ha).symm
  · exact quaternionBergmanNorm_eq_of_le hΩ h hb

/-- `⟨fλ, g⟩_k = λ̄ ⟨f, g⟩_k`. -/
theorem quaternionBergmanInner_mul_const_left (hΩ : IsOpen Ω) {k : ℕ} {f g : EuclideanPoint 4 → ℍ}
    (hf : IsQuaternionBergman k Ω f) (hg : IsQuaternionBergman k Ω g) (c : ℍ) :
    quaternionBergmanInner k Ω (fun x => f x * c) g = star c * quaternionBergmanInner k Ω f g := by
  rw [quaternionBergmanInner_comm, quaternionBergmanInner_mul_const hΩ hg hf, star_mul,
    ← quaternionBergmanInner_comm]

/-- `⟨f, g⟩_k` depends only on `f` in `Ω`. -/
theorem quaternionBergmanInner_indicator_left (hΩ : IsOpen Ω) {k : ℕ} (f g : EuclideanPoint 4 → ℍ) :
    quaternionBergmanInner k Ω (Ω.indicator f) g = quaternionBergmanInner k Ω f g := by
  rw [quaternionBergmanInner_comm, quaternionBergmanInner_indicator_right hΩ,
    ← quaternionBergmanInner_comm]

theorem quaternion_re_mul_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

/-! ## `A(Ω, ℍ) = ⋃_k A_k(Ω, ℍ)` as a real pre-Hilbert space -/

/-- The functions of `A(Ω, ℍ) = ⋃_k A_k(Ω, ℍ)` vanishing off `Ω`, a real vector space. -/
def quaternionBergmanUnionSubmodule (hΩ : IsOpen Ω) : Submodule ℝ (EuclideanPoint 4 → ℍ) where
  carrier := {f | (∃ k, IsQuaternionBergman k Ω f) ∧ ∀ x ∉ Ω, f x = 0}
  zero_mem' := ⟨⟨0, isQuaternionBergman_zero⟩, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨⟨k, hf⟩, hf0⟩ ⟨⟨m, hg⟩, hg0⟩
    exact ⟨⟨max k m, (hf.mono hΩ (le_max_left _ _)).add hΩ (hg.mono hΩ (le_max_right _ _))⟩,
      fun x hx => by simp [hf0 x hx, hg0 x hx]⟩
  smul_mem' := by
    rintro r f ⟨⟨k, hf⟩, hf0⟩
    have e : r • f = fun x => f x * (r : ℍ) :=
      funext fun x => (Quaternion.mul_coe_eq_smul _ _).symm
    rw [e]
    exact ⟨⟨k, hf.mul_const hΩ r⟩, fun x hx => by simp [hf0 x hx]⟩

/-- **`A(Ω, ℍ)`** as a type: its functions vanishing off `Ω`. -/
abbrev QuaternionBergmanUnion (hΩ : IsOpen Ω) : Type :=
  FunctionSubspace (quaternionBergmanUnionSubmodule hΩ)

namespace QuaternionBergmanUnion

variable {hΩ : IsOpen Ω}

theorem exists_mem (f : QuaternionBergmanUnion hΩ) : ∃ k, IsQuaternionBergman k Ω f.val :=
  (FunctionSubspace.val_mem f).1

theorem val_eq_zero (f : QuaternionBergmanUnion hΩ) {x : EuclideanPoint 4} (hx : x ∉ Ω) :
    f.val x = 0 :=
  (FunctionSubspace.val_mem f).2 x hx

/-- A level `k ≥ 1` with `f ∈ A_k(Ω, ℍ)`. -/
def level (f : QuaternionBergmanUnion hΩ) : ℕ := f.exists_mem.choose + 1

theorem level_pos (f : QuaternionBergmanUnion hΩ) : 0 < f.level := Nat.succ_pos _

theorem mem_level (f : QuaternionBergmanUnion hΩ) : IsQuaternionBergman f.level Ω f.val :=
  f.exists_mem.choose_spec.mono hΩ (Nat.le_succ _)

theorem mem_of_level_le (f : QuaternionBergmanUnion hΩ) {N : ℕ} (h : f.level ≤ N) :
    IsQuaternionBergman N Ω f.val :=
  f.mem_level.mono hΩ h

/-- The element of a function of `A_k(Ω, ℍ)` vanishing off `Ω`. -/
def mk (f : EuclideanPoint 4 → ℍ) {k : ℕ} (hf : IsQuaternionBergman k Ω f)
    (h0 : ∀ x ∉ Ω, f x = 0) : QuaternionBergmanUnion hΩ :=
  FunctionSubspace.mk f ⟨⟨k, hf⟩, h0⟩

theorem val_mk (f : EuclideanPoint 4 → ℍ) {k : ℕ} (hf : IsQuaternionBergman k Ω f)
    (h0 : ∀ x ∉ Ω, f x = 0) : (mk (hΩ := hΩ) f hf h0).val = f :=
  rfl

/-- The element `𝟙_Ω f` of `f ∈ A_k(Ω, ℍ)`. -/
def ofBergman {f : EuclideanPoint 4 → ℍ} {k : ℕ} (hf : IsQuaternionBergman k Ω f) :
    QuaternionBergmanUnion hΩ :=
  mk (Ω.indicator f) (hf.indicator hΩ) fun _ hx => indicator_of_notMem hx f

theorem val_ofBergman {f : EuclideanPoint 4 → ℍ} {k : ℕ} (hf : IsQuaternionBergman k Ω f) :
    (ofBergman (hΩ := hΩ) hf).val = Ω.indicator f :=
  rfl

theorem val_ofBergman_of_mem {f : EuclideanPoint 4 → ℍ} {k : ℕ} (hf : IsQuaternionBergman k Ω f)
    {x : EuclideanPoint 4} (hx : x ∈ Ω) : (ofBergman (hΩ := hΩ) hf).val x = f x :=
  indicator_of_mem hx f

theorem mem_ofBergman {f : EuclideanPoint 4 → ℍ} {k : ℕ} (hf : IsQuaternionBergman k Ω f) :
    IsQuaternionBergman k Ω (ofBergman (hΩ := hΩ) hf).val :=
  hf.indicator hΩ

theorem val_smul (r : ℝ) (f : QuaternionBergmanUnion hΩ) :
    (r • f).val = fun x => f.val x * (r : ℍ) :=
  funext fun _ => (Quaternion.mul_coe_eq_smul _ _).symm

/-- `⟨f, g⟩ = ⟨f, g⟩_N`, `N` the larger level ([Bra74, §3]). -/
def quaternionInner (f g : QuaternionBergmanUnion hΩ) : ℍ :=
  quaternionBergmanInner (max f.level g.level) Ω f.val g.val

/-- **[Bra74, §3]**: `⟨f, g⟩ = ⟨f, g⟩_N` for any `N` with `f ∈ A_N`. -/
theorem quaternionInner_eq {N : ℕ} (f g : QuaternionBergmanUnion hΩ)
    (hf : IsQuaternionBergman N Ω f.val) :
    quaternionInner f g = quaternionBergmanInner N Ω f.val g.val :=
  quaternionBergmanInner_eq_of_mem hΩ (f.mem_of_level_le (le_max_left _ _)) hf g.val

/-- `Re ⟨f, g⟩`, a real inner product. -/
instance instCore : InnerProductSpace.Core ℝ (QuaternionBergmanUnion hΩ) where
  inner f g := (quaternionInner f g).re
  conj_inner_symm f g := by
    simp only [starRingEnd_apply, star_trivial]
    have hf := f.mem_of_level_le (le_max_left f.level g.level)
    have hg := g.mem_of_level_le (le_max_right f.level g.level)
    rw [quaternionInner_eq g f hg, quaternionInner_eq f g hf, quaternionBergmanInner_comm f.val,
      Quaternion.re_star]
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real]
    rw [quaternionInner_eq f f f.mem_level, quaternionBergmanInner_self f.mem_level,
      Quaternion.re_coe]
    positivity
  add_left f g h := by
    set N := max (max f.level g.level) h.level
    have hf := f.mem_of_level_le (N := N) (by omega)
    have hg := g.mem_of_level_le (N := N) (by omega)
    have hh := h.mem_of_level_le (N := N) (by omega)
    rw [quaternionInner_eq f h hf, quaternionInner_eq g h hg,
      quaternionInner_eq (f + g) h (by rw [FunctionSubspace.val_add]; exact hf.add hΩ hg),
      FunctionSubspace.val_add, quaternionBergmanInner_comm,
      quaternionBergmanInner_add_right hΩ hh hf hg, star_add, Quaternion.re_add,
      quaternionBergmanInner_comm f.val, quaternionBergmanInner_comm g.val, Quaternion.re_star,
      Quaternion.re_star]
  smul_left f g r := by
    simp only [starRingEnd_apply, star_trivial]
    set N := max f.level g.level
    have hf := f.mem_of_level_le (N := N) (le_max_left _ _)
    have hg := g.mem_of_level_le (N := N) (le_max_right _ _)
    rw [quaternionInner_eq f g hf,
      quaternionInner_eq (r • f) g (by rw [val_smul]; exact hf.mul_const hΩ r), val_smul,
      quaternionBergmanInner_mul_const_left hΩ hf hg, Quaternion.star_coe,
      Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
  definite f h := by
    have h1 : quaternionBergmanNorm f.level Ω f.val ^ 2 = 0 := by
      have := h
      rw [quaternionInner_eq f f f.mem_level, quaternionBergmanInner_self f.mem_level,
        Quaternion.re_coe] at this
      exact this
    have h2 := (quaternionBergmanNorm_eq_zero_iff f.level_pos hΩ f.mem_level).1
      (pow_eq_zero_iff two_ne_zero |>.1 h1)
    refine FunctionSubspace.val_injective (funext fun x => ?_)
    by_cases hx : x ∈ Ω
    · exact h2 hx
    · exact f.val_eq_zero hx

theorem inner_eq_re (f g : QuaternionBergmanUnion hΩ) : ⟪f, g⟫_ℝ = (quaternionInner f g).re :=
  rfl

/-- `Re ⟨f, g⟩ = Re ⟨f, g⟩_N` for `f ∈ A_N`. -/
theorem inner_eq {N : ℕ} (f g : QuaternionBergmanUnion hΩ) (hf : IsQuaternionBergman N Ω f.val) :
    ⟪f, g⟫_ℝ = (quaternionBergmanInner N Ω f.val g.val).re := by
  rw [inner_eq_re, quaternionInner_eq f g hf]

/-- `‖f‖ = ‖f‖_N` for `f ∈ A_N`. -/
theorem norm_eq {N : ℕ} (f : QuaternionBergmanUnion hΩ) (hf : IsQuaternionBergman N Ω f.val) :
    ‖f‖ = quaternionBergmanNorm N Ω f.val := by
  rw [norm_eq_sqrt_real_inner, inner_eq f f hf, quaternionBergmanInner_self hf, Quaternion.re_coe,
    Real.sqrt_sq (quaternionBergmanNorm_nonneg _)]

/-- `‖𝟙_Ω f − 𝟙_Ω g‖ = ‖f − g‖_N` for `f, g ∈ A_N`. -/
theorem norm_ofBergman_sub {N a b : ℕ} {f g : EuclideanPoint 4 → ℍ}
    (hfa : IsQuaternionBergman a Ω f) (hgb : IsQuaternionBergman b Ω g)
    (hf : IsQuaternionBergman N Ω f) (hg : IsQuaternionBergman N Ω g) :
    ‖ofBergman (hΩ := hΩ) hfa - ofBergman hgb‖ = quaternionBergmanNorm N Ω (fun x => f x - g x) := by
  rw [norm_eq _ (N := N) (by
    rw [FunctionSubspace.val_sub]; exact (hf.indicator hΩ).sub hΩ (hg.indicator hΩ))]
  refine quaternionBergmanNorm_congr hΩ fun x hx => ?_
  simp only [FunctionSubspace.val_sub, val_ofBergman_of_mem _ hx]

/-! ### Right multiplication by a quaternion -/

theorem mem_mulRight (f : QuaternionBergmanUnion hΩ) (c : ℍ) :
    (fun x => f.val x * c) ∈ quaternionBergmanUnionSubmodule hΩ :=
  ⟨⟨f.level, f.mem_level.mul_const hΩ c⟩, fun x hx => by simp [f.val_eq_zero hx]⟩

/-- `f ↦ fλ`, a bounded real operator. -/
def mulRight (c : ℍ) : QuaternionBergmanUnion hΩ →L[ℝ] QuaternionBergmanUnion hΩ :=
  LinearMap.mkContinuous
    { toFun := fun f => FunctionSubspace.mk _ (mem_mulRight f c)
      map_add' := fun f g => FunctionSubspace.val_injective (funext fun x => by
        simp only [FunctionSubspace.val_mk, FunctionSubspace.val_add, add_mul])
      map_smul' := fun r f => FunctionSubspace.val_injective (funext fun x => by
        simp only [FunctionSubspace.val_mk, val_smul, RingHom.id_apply]
        rw [mul_assoc, mul_assoc, ← Quaternion.coe_commutes]) }
    ‖c‖ fun f => by
      have hf := f.mem_level
      have hfc := f.mem_level.mul_const hΩ c
      change ‖FunctionSubspace.mk _ (mem_mulRight f c)‖ ≤ ‖c‖ * ‖f‖
      rw [norm_eq _ (N := f.level) hfc, norm_eq f hf, FunctionSubspace.val_mk]
      refine le_of_eq ((pow_left_inj₀ (quaternionBergmanNorm_nonneg _)
        (mul_nonneg (norm_nonneg _) (quaternionBergmanNorm_nonneg _)) two_ne_zero).1 ?_)
      have h := quaternionBergmanInner_self hfc
      rw [quaternionBergmanInner_mul_const hΩ hfc hf, quaternionBergmanInner_mul_const_left hΩ hf hf,
        quaternionBergmanInner_self hf] at h
      have h' := congrArg QuaternionAlgebra.re h
      rw [Quaternion.re_coe, mul_assoc, Quaternion.coe_commutes, ← mul_assoc,
        Quaternion.star_mul_self, ← Quaternion.coe_mul, Quaternion.re_coe,
        Quaternion.normSq_eq_norm_mul_self] at h'
      rw [← h', mul_pow]
      ring

theorem val_mulRight (c : ℍ) (f : QuaternionBergmanUnion hΩ) :
    (mulRight c f).val = fun x => f.val x * c :=
  rfl

/-- `Re ⟨fλ, g⟩ = Re ⟨f, g λ̄⟩`. -/
theorem inner_mulRight_left (c : ℍ) (f g : QuaternionBergmanUnion hΩ) :
    ⟪mulRight c f, g⟫_ℝ = ⟪f, mulRight (star c) g⟫_ℝ := by
  set N := max f.level g.level
  have hf := f.mem_of_level_le (N := N) (le_max_left _ _)
  have hg := g.mem_of_level_le (N := N) (le_max_right _ _)
  rw [inner_eq _ _ (N := N) (by rw [val_mulRight]; exact hf.mul_const hΩ c), inner_eq f _ hf,
    val_mulRight, val_mulRight, quaternionBergmanInner_mul_const_left hΩ hf hg,
    quaternionBergmanInner_mul_const hΩ hf hg, quaternion_re_mul_comm]

/-- **The quaternion inner product through the real one**:
`⟨f, g⟩ = Re ⟨f, g⟩ + Re ⟨fi, g⟩ i + Re ⟨fj, g⟩ j + Re ⟨fk, g⟩ k`. -/
theorem quaternionInner_eq_sum (f g : QuaternionBergmanUnion hΩ) :
    quaternionInner f g = ⟪f, g⟫_ℝ • (1 : ℍ) + ⟪mulRight ⟨0, 1, 0, 0⟩ f, g⟫_ℝ • ⟨0, 1, 0, 0⟩ +
      ⟪mulRight ⟨0, 0, 1, 0⟩ f, g⟫_ℝ • ⟨0, 0, 1, 0⟩ +
        ⟪mulRight ⟨0, 0, 0, 1⟩ f, g⟫_ℝ • ⟨0, 0, 0, 1⟩ := by
  set N := max f.level g.level
  have hf := f.mem_of_level_le (N := N) (le_max_left _ _)
  have hg := g.mem_of_level_le (N := N) (le_max_right _ _)
  have hm : ∀ c : ℍ, ⟪mulRight c f, g⟫_ℝ = (star c * quaternionInner f g).re := fun c => by
    rw [inner_eq _ _ (N := N) (by rw [val_mulRight]; exact hf.mul_const hΩ c), val_mulRight,
      quaternionBergmanInner_mul_const_left hΩ hf hg, quaternionInner_eq f g hf]
  rw [hm, hm, hm, inner_eq_re]
  ext <;> simp

end QuaternionBergmanUnion

/-! ## `Ω₀` and the evaluations -/

/-- **`Ω₀ = {t ∈ Ω : lim_k K_k(t, t) = C_t² < ∞}`** [Bra74, §4]. -/
def quaternionOmegaZero (Ω : Set (EuclideanPoint 4)) : Set (EuclideanPoint 4) :=
  {t | t ∈ Ω ∧ ∃ c : ℝ, Tendsto (fun k => (quaternionBergmanKernel k Ω t t).re) atTop (𝓝 c)}

/-- `C_t²`. -/
def quaternionOmegaZeroBound (t : quaternionOmegaZero Ω) : ℝ := t.2.2.choose

theorem tendsto_quaternionOmegaZeroBound (t : quaternionOmegaZero Ω) :
    Tendsto (fun k => (quaternionBergmanKernel k Ω t t).re) atTop
      (𝓝 (quaternionOmegaZeroBound t)) :=
  t.2.2.choose_spec

/-- **[Bra74, Lemma 4.1]** on `A(Ω, ℍ)`: `|f(t)| ≤ C_t ‖f‖`, `t ∈ Ω₀`. -/
theorem QuaternionBergmanUnion.norm_apply_le {hΩ : IsOpen Ω} (t : quaternionOmegaZero Ω)
    (f : QuaternionBergmanUnion hΩ) : ‖f.val t‖ ≤ √(quaternionOmegaZeroBound t) * ‖f‖ := by
  rw [QuaternionBergmanUnion.norm_eq f f.mem_level]
  exact norm_le_sqrt_mul_of_tendsto hΩ t.2.1 (tendsto_quaternionOmegaZeroBound t) f.level_pos
    f.mem_level

/-- The evaluation `f ↦ f(t)` at `t ∈ Ω₀`, bounded by [Bra74, Lemma 4.1]. -/
def quaternionEval (hΩ : IsOpen Ω) (t : quaternionOmegaZero Ω) :
    QuaternionBergmanUnion hΩ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := fun f => f.val t
      map_add' := fun f g => by rw [FunctionSubspace.val_add]
      map_smul' := fun r f => by
        rw [QuaternionBergmanUnion.val_smul, RingHom.id_apply]
        exact Quaternion.mul_coe_eq_smul _ _ }
    _ (QuaternionBergmanUnion.norm_apply_le t)

theorem quaternionEval_apply (hΩ : IsOpen Ω) (t : quaternionOmegaZero Ω)
    (f : QuaternionBergmanUnion hΩ) : quaternionEval hΩ t f = f.val t :=
  rfl

/-- **`A_r(Ω, ℍ)`** [Bra74, Definitions 4.1–4.2]: the functional completion of `A(Ω, ℍ)` for the
evaluations on `Ω₀`, a real Hilbert space of functions `Ω₀ → ℍ`. -/
abbrev QuaternionFunctionalCompletion (hΩ : IsOpen Ω) : Type :=
  FunctionalCompletion (quaternionEval hΩ)

/-! ## Right multiplication and the quaternion inner product on the completion -/

namespace QuaternionFunctionalCompletion

variable {hΩ : IsOpen Ω}

/-- `ξ ↦ ξλ` on the completion `Â`. -/
def mulRightExt (c : ℍ) :
    Completion (QuaternionBergmanUnion hΩ) →L[ℝ] Completion (QuaternionBergmanUnion hΩ) :=
  (QuaternionBergmanUnion.mulRight c).completion

theorem evalExt_mulRightExt (c : ℍ) (t : quaternionOmegaZero Ω)
    (ξ : Completion (QuaternionBergmanUnion hΩ)) :
    FunctionalCompletion.evalExt (quaternionEval hΩ) t (mulRightExt c ξ) =
      FunctionalCompletion.evalExt (quaternionEval hΩ) t ξ * c := by
  induction ξ using Completion.induction_on with
  | hp =>
    exact isClosed_eq (by unfold mulRightExt; fun_prop)
      (((ContinuousLinearMap.mul ℝ ℍ).flip c).continuous.comp (by fun_prop))
  | ih f =>
    rw [mulRightExt, ContinuousLinearMap.completion_apply_coe, FunctionalCompletion.evalExt_coe,
      FunctionalCompletion.evalExt_coe, quaternionEval_apply, quaternionEval_apply]
    rfl

theorem inner_mulRightExt_left (c : ℍ) (ξ η : Completion (QuaternionBergmanUnion hΩ)) :
    ⟪mulRightExt c ξ, η⟫_ℝ = ⟪ξ, mulRightExt (star c) η⟫_ℝ := by
  induction ξ, η using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by unfold mulRightExt; fun_prop) (by unfold mulRightExt; fun_prop)
  | ih f g =>
    rw [mulRightExt, mulRightExt, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe, Completion.inner_coe, Completion.inner_coe,
      QuaternionBergmanUnion.inner_mulRight_left]

/-- **The quaternion inner product of `Â`**: `⟨ξ, η⟩ = Re ⟨ξ, η⟩ + Re ⟨ξi, η⟩ i + Re ⟨ξj, η⟩ j +
Re ⟨ξk, η⟩ k`, on `A(Ω, ℍ)` that of [Bra74, §3] (`completionQuaternionInner_coe`) and the limit
`⟨f̂, ĝ⟩ = lim ⟨fₙ, gₙ⟩` of [Bra74, §4] (`tendsto_quaternionInner`). -/
def completionQuaternionInner (ξ η : Completion (QuaternionBergmanUnion hΩ)) : ℍ :=
  ⟪ξ, η⟫_ℝ • (1 : ℍ) + ⟪mulRightExt ⟨0, 1, 0, 0⟩ ξ, η⟫_ℝ • ⟨0, 1, 0, 0⟩ +
    ⟪mulRightExt ⟨0, 0, 1, 0⟩ ξ, η⟫_ℝ • ⟨0, 0, 1, 0⟩ +
      ⟪mulRightExt ⟨0, 0, 0, 1⟩ ξ, η⟫_ℝ • ⟨0, 0, 0, 1⟩

theorem completionQuaternionInner_coe (f g : QuaternionBergmanUnion hΩ) :
    completionQuaternionInner (f : Completion (QuaternionBergmanUnion hΩ))
        (g : Completion (QuaternionBergmanUnion hΩ)) =
      QuaternionBergmanUnion.quaternionInner f g := by
  rw [completionQuaternionInner, QuaternionBergmanUnion.quaternionInner_eq_sum]
  simp only [mulRightExt, ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]

theorem continuous_completionQuaternionInner :
    Continuous fun p : Completion (QuaternionBergmanUnion hΩ) ×
      Completion (QuaternionBergmanUnion hΩ) => completionQuaternionInner p.1 p.2 := by
  unfold completionQuaternionInner mulRightExt
  fun_prop

/-- **`⟨f̂, ĝ⟩ = lim ⟨fₙ, gₙ⟩`** [Bra74, §4]. -/
theorem tendsto_quaternionInner {u v : ℕ → QuaternionBergmanUnion hΩ}
    {ξ η : Completion (QuaternionBergmanUnion hΩ)}
    (hu : Tendsto (fun n => (u n : Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 ξ))
    (hv : Tendsto (fun n => (v n : Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 η)) :
    Tendsto (fun n => QuaternionBergmanUnion.quaternionInner (u n) (v n)) atTop
      (𝓝 (completionQuaternionInner ξ η)) := by
  have h := (continuous_completionQuaternionInner.tendsto (ξ, η)).comp (hu.prodMk_nhds hv)
  simpa only [Function.comp_def, completionQuaternionInner_coe] using h

/-- **`⟨f_r, g_r⟩_r`** [Bra74, Definition 4.2]: the quaternion inner product of the elements
`Pf̂, Pĝ ∈ Lᗮ`. -/
def quaternionInner (f g : QuaternionFunctionalCompletion hΩ) : ℍ :=
  completionQuaternionInner f.val g.val

/-- **[Bra74, Definition 4.2]**: `⟨f_r, g_r⟩_r = ⟨Pf̂, Pĝ⟩` for `f_r`, `g_r` generated by `f̂`,
`ĝ`. -/
theorem quaternionInner_ofCompletion (ξ η : Completion (QuaternionBergmanUnion hΩ)) :
    quaternionInner (FunctionalCompletion.ofCompletion (quaternionEval hΩ) ξ)
        (FunctionalCompletion.ofCompletion (quaternionEval hΩ) η) =
      completionQuaternionInner
        ((FunctionalCompletion.nullSpace (quaternionEval hΩ))ᗮ.starProjection ξ)
        ((FunctionalCompletion.nullSpace (quaternionEval hΩ))ᗮ.starProjection η) :=
  rfl

theorem re_quaternionInner (f g : QuaternionFunctionalCompletion hΩ) :
    (quaternionInner f g).re = ⟪f, g⟫_ℝ := by
  simp [quaternionInner, completionQuaternionInner, FunctionalCompletion.inner_val]

/-! ## The reproducing kernel `K_∞` -/

/-- **`K_∞(x, t) = lim_k K_k(x, t)`** [Bra74, Definition 4.3]. -/
def _root_.CliffordAnalysis.quaternionBergmanKernelLim (Ω : Set (EuclideanPoint 4))
    (x t : EuclideanPoint 4) : ℍ :=
  limUnder atTop fun k => quaternionBergmanKernel k Ω x t

/-- The kernels `K_{k+1}(·, t)` in `A(Ω, ℍ)`. -/
def kernelSeq (hΩ : IsOpen Ω) (t : EuclideanPoint 4) (ht : t ∈ Ω) (k : ℕ) :
    QuaternionBergmanUnion hΩ :=
  QuaternionBergmanUnion.ofBergman (quaternionBergmanKernel_mem (Nat.succ_pos k) hΩ ht)

/-- **[Bra74, Lemma 4.5]**: for `t ∈ Ω₀`, `(K_k(·, t))` is a Cauchy sequence of `A(Ω, ℍ)`. -/
theorem cauchySeq_kernelSeq (t : quaternionOmegaZero Ω) :
    CauchySeq (kernelSeq hΩ t t.2.1) := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := cauchy_quaternionBergmanKernel hΩ t.2.1 (tendsto_quaternionOmegaZeroBound t) ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm, kernelSeq, kernelSeq, QuaternionBergmanUnion.norm_ofBergman_sub
    (N := max (m + 1) (n + 1)) _ _
    ((quaternionBergmanKernel_mem (Nat.succ_pos m) hΩ t.2.1).mono hΩ (le_max_left _ _))
    ((quaternionBergmanKernel_mem (Nat.succ_pos n) hΩ t.2.1).mono hΩ (le_max_right _ _))]
  exact hN m hm n hn

/-- The limit `κ_t ∈ Â` of the kernels `K_k(·, t)`. -/
def kernelLimit (hΩ : IsOpen Ω) (t : quaternionOmegaZero Ω) : Completion (QuaternionBergmanUnion hΩ) :=
  (FunctionalCompletion.exists_tendsto_of_cauchySeq (cauchySeq_kernelSeq (hΩ := hΩ) t)).choose

theorem tendsto_kernelLimit (t : quaternionOmegaZero Ω) :
    Tendsto (fun k => (kernelSeq hΩ t t.2.1 k : Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 (kernelLimit hΩ t)) :=
  (FunctionalCompletion.exists_tendsto_of_cauchySeq (cauchySeq_kernelSeq (hΩ := hΩ) t)).choose_spec

/-- `κ_t` represents `Re f(t)`: `Re ⟨κ_t, f⟩ = Re f(t)` on `A(Ω, ℍ)`. -/
theorem inner_kernelLimit_coe (t : quaternionOmegaZero Ω) (f : QuaternionBergmanUnion hΩ) :
    ⟪kernelLimit hΩ t, (f : Completion (QuaternionBergmanUnion hΩ))⟫_ℝ = (quaternionEval hΩ t f).re := by
  have hlim : Tendsto (fun k => ⟪(kernelSeq hΩ t t.2.1 k : Completion (QuaternionBergmanUnion hΩ)), (f : Completion (QuaternionBergmanUnion hΩ))⟫_ℝ)
      atTop (𝓝 ⟪kernelLimit hΩ t, (f : Completion (QuaternionBergmanUnion hΩ))⟫_ℝ) :=
    (tendsto_kernelLimit (hΩ := hΩ) t).inner tendsto_const_nhds
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop f.level] with k hk
  have hK := quaternionBergmanKernel_mem (Nat.succ_pos k) hΩ t.2.1
  rw [Completion.inner_coe, kernelSeq, QuaternionBergmanUnion.inner_eq _ _
      (QuaternionBergmanUnion.mem_ofBergman hK), QuaternionBergmanUnion.val_ofBergman,
    quaternionBergmanInner_indicator_left hΩ, quaternionEval_apply,
    ← eq_quaternionBergmanInner_kernel (Nat.succ_pos k) hΩ (f.mem_of_level_le (by omega)) t.2.1]

theorem kernelLimit_mem (t : quaternionOmegaZero Ω) :
    kernelLimit hΩ t ∈ (FunctionalCompletion.nullSpace (quaternionEval hΩ))ᗮ ∧
      (FunctionalCompletion.ofCompletion (quaternionEval hΩ) (kernelLimit hΩ t)).val =
        kernelLimit hΩ t :=
  let h := FunctionalCompletion.inner_ofCompletion_eq_of_forall
    (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap (inner_kernelLimit_coe (hΩ := hΩ) t)
  ⟨h.1, h.2.1⟩

/-- **`K_∞(·, t)`, `t ∈ Ω₀`, as an element of `A_r(Ω, ℍ)`**. -/
def kernelLim (hΩ : IsOpen Ω) (t : quaternionOmegaZero Ω) : QuaternionFunctionalCompletion hΩ :=
  FunctionalCompletion.ofCompletion (quaternionEval hΩ) (kernelLimit hΩ t)

/-- **[Bra74, Definition 4.3]**: for `x, t ∈ Ω₀`, `K_k(x, t) → K_∞(x, t)`, the value at `x` of
`kernelLim t`. -/
theorem tendsto_kernel_kernelLim (t x : quaternionOmegaZero Ω) :
    Tendsto (fun k => quaternionBergmanKernel k Ω x t) atTop (𝓝 (kernelLim hΩ t x)) := by
  have h := FunctionalCompletion.tendsto_apply_of_tendsto (ev := quaternionEval hΩ) (tendsto_kernelLimit (hΩ := hΩ) t) x
  rw [kernelLim, FunctionalCompletion.coe_ofCompletion]
  refine (tendsto_add_atTop_iff_nat 1).1 (h.congr fun k => ?_)
  rw [quaternionEval_apply, kernelSeq, QuaternionBergmanUnion.val_ofBergman_of_mem _ x.2.1]

theorem kernelLim_apply (t x : quaternionOmegaZero Ω) :
    kernelLim hΩ t x = quaternionBergmanKernelLim Ω x t :=
  (tendsto_kernel_kernelLim t x).limUnder_eq.symm

/-- **[Bra74, Theorem 4.2]**: `K_∞(x, t)` is the reproducing kernel of `A_r(Ω, ℍ)`:
`⟨K_∞(·, t), f_r⟩_r = f_r(t)` for `t ∈ Ω₀` and every `f_r ∈ A_r(Ω, ℍ)`. -/
theorem quaternionInner_kernelLim (t : quaternionOmegaZero Ω)
    (f : QuaternionFunctionalCompletion hΩ) : quaternionInner (kernelLim hΩ t) f = f t := by
  have hall := FunctionalCompletion.inner_eq_of_forall_coe
    (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap (inner_kernelLimit_coe (hΩ := hΩ) t)
  have hc : ∀ c : ℍ, ⟪mulRightExt c (kernelLimit hΩ t), f.val⟫_ℝ = (f t * star c).re := fun c => by
    rw [inner_mulRightExt_left, hall, evalExt_mulRightExt, FunctionalCompletion.apply_eq]
    rfl
  have h1 : ⟪kernelLimit hΩ t, f.val⟫_ℝ = (f t).re := by
    rw [hall, FunctionalCompletion.apply_eq]
    rfl
  rw [quaternionInner, kernelLim, (kernelLimit_mem t).2, completionQuaternionInner, hc, hc, hc, h1]
  ext <;> simp

/-- **The reproducing kernel is unique** (the step of the proof of [Bra74, Theorem 4.2]): an
element `K` of `A_r(Ω, ℍ)` with `⟨K, f_r⟩_r = f_r(t)` for every `f_r` is `K_∞(·, t)`, since the
real parts of the two inner products are the real inner products. -/
theorem eq_kernelLim_of_quaternionInner (t : quaternionOmegaZero Ω)
    {K : QuaternionFunctionalCompletion hΩ} (hK : ∀ f, quaternionInner K f = f t) :
    K = kernelLim hΩ t :=
  ext_inner_right ℝ fun f => by
    rw [← re_quaternionInner, ← re_quaternionInner, hK, quaternionInner_kernelLim]

/-! ## Density and separability -/

/-- **[Bra74, Theorem 4.3]**: the restrictions to `Ω₀` of the functions of `A(Ω, ℍ)` belong to
`A_r(Ω, ℍ)` and are dense in it. -/
theorem denseRange_ofE :
    DenseRange (FunctionalCompletion.ofE (quaternionEval hΩ)) :=
  FunctionalCompletion.denseRange_ofE

theorem coe_ofE (f : QuaternionBergmanUnion hΩ) :
    ⇑(FunctionalCompletion.ofE (quaternionEval hΩ) f) = fun t : quaternionOmegaZero Ω => f.val t :=
  FunctionalCompletion.coe_ofE f

end QuaternionFunctionalCompletion

namespace QuaternionBergmanUnion

variable {hΩ : IsOpen Ω}

/-- **`A(Ω, ℍ)` is separable** [Bra74, Corollary 3.1]. -/
instance instSeparableSpace : TopologicalSpace.SeparableSpace (QuaternionBergmanUnion hΩ) := by
  obtain ⟨kk, S, hS, hdense⟩ := exists_seq_dense_quaternionBergman hΩ
  refine ⟨⟨Set.range fun i => ofBergman (hΩ := hΩ) (hS i), countable_range _, ?_⟩⟩
  refine Metric.dense_iff.2 fun f ε hε => ?_
  obtain ⟨i, hi⟩ := hdense f.level f.val f.mem_level ε hε
  refine ⟨ofBergman (hS i), ?_, ⟨i, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hf := f.mem_of_level_le (N := max f.level (kk i)) (le_max_left _ _)
  have hSi := (hS i).mono hΩ (le_max_right f.level (kk i))
  rw [norm_eq _ (N := max f.level (kk i)) (by
    rw [FunctionSubspace.val_sub]; exact hf.sub hΩ (hSi.indicator hΩ))]
  refine lt_of_eq_of_lt (quaternionBergmanNorm_congr hΩ fun x hx => ?_) hi
  simp only [FunctionSubspace.val_sub, val_ofBergman_of_mem _ hx]

end QuaternionBergmanUnion

/-- **[Bra74, Theorem 4.4]**: `A_r(Ω, ℍ)` is separable. -/
instance QuaternionFunctionalCompletion.instSeparableSpace {hΩ : IsOpen Ω} :
    TopologicalSpace.SeparableSpace (QuaternionFunctionalCompletion hΩ) :=
  FunctionalCompletion.separableSpace

/-! ## The Cauchy sequences of `A(Ω, ℍ)` in the paper's form -/

namespace QuaternionFunctionalCompletion

variable {hΩ : IsOpen Ω}

/-- A Cauchy sequence `fₙ ∈ A_{kₙ}` of `A(Ω, ℍ)`, Cauchy for `‖fₘ − fₙ‖_{max(kₘ, kₙ)}`, is a Cauchy
sequence of `QuaternionBergmanUnion`. -/
theorem cauchySeq_ofBergman {kk : ℕ → ℕ} {F : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n))
    (hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      quaternionBergmanNorm (max (kk m) (kk n)) Ω (fun x => F m x - F n x) < ε) :
    CauchySeq fun n => QuaternionBergmanUnion.ofBergman (hΩ := hΩ) (hF n) := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := hC ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm, QuaternionBergmanUnion.norm_ofBergman_sub (N := max (kk m) (kk n)) _ _
    ((hF m).mono hΩ (le_max_left _ _)) ((hF n).mono hΩ (le_max_right _ _))]
  exact hN m hm n hn

/-- Conversely a Cauchy sequence of `QuaternionBergmanUnion` is one in the paper's form. -/
theorem cauchy_val_of_cauchySeq {u : ℕ → QuaternionBergmanUnion hΩ} (hu : CauchySeq u) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, quaternionBergmanNorm (max (u m).level (u n).level) Ω
      (fun x => (u m).val x - (u n).val x) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have h := hN m hm n hn
  rwa [dist_eq_norm, QuaternionBergmanUnion.norm_eq _ (N := max (u m).level (u n).level) (by
    rw [FunctionSubspace.val_sub]
    exact ((u m).mem_of_level_le (le_max_left _ _)).sub hΩ
      ((u n).mem_of_level_le (le_max_right _ _))), FunctionSubspace.val_sub] at h

/-- **[Bra74, Definition 4.1]**: a Cauchy sequence `fₙ ∈ A_{kₙ}` of `A(Ω, ℍ)` generates a function
of `A_r(Ω, ℍ)`, `f_r(y) = lim fₙ(y)` on `Ω₀`. -/
theorem exists_tendsto_of_cauchy {kk : ℕ → ℕ} {F : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n))
    (hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      quaternionBergmanNorm (max (kk m) (kk n)) Ω (fun x => F m x - F n x) < ε) :
    ∃ f : QuaternionFunctionalCompletion hΩ, ∀ y : quaternionOmegaZero Ω,
      Tendsto (fun n => F n y) atTop (𝓝 (f y)) := by
  obtain ⟨ξ, hξ⟩ :=
    FunctionalCompletion.exists_tendsto_of_cauchySeq (cauchySeq_ofBergman (hΩ := hΩ) hF hC)
  refine ⟨FunctionalCompletion.ofCompletion (quaternionEval hΩ) ξ, fun y => ?_⟩
  rw [FunctionalCompletion.coe_ofCompletion]
  exact (FunctionalCompletion.tendsto_apply_of_tendsto hξ y).congr fun n => by
    rw [quaternionEval_apply, QuaternionBergmanUnion.val_ofBergman_of_mem _ y.2.1]

/-- **[Bra74, Definition 4.1]**: every function of `A_r(Ω, ℍ)` is generated by a Cauchy sequence
`fₙ ∈ A_{kₙ}` of `A(Ω, ℍ)`. -/
theorem exists_cauchy_tendsto (f : QuaternionFunctionalCompletion hΩ) :
    ∃ (kk : ℕ → ℕ) (F : ℕ → EuclideanPoint 4 → ℍ), (∀ n, IsQuaternionBergman (kk n) Ω (F n)) ∧
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        quaternionBergmanNorm (max (kk m) (kk n)) Ω (fun x => F m x - F n x) < ε) ∧
      ∀ y : quaternionOmegaZero Ω, Tendsto (fun n => F n y) atTop (𝓝 (f y)) := by
  obtain ⟨u, hu, hlim⟩ :=
    (FunctionalCompletion.exists_coe_eq_iff_cauchySeq (ev := quaternionEval hΩ) _).1 ⟨f, rfl⟩
  exact ⟨fun n => (u n).level, fun n => (u n).val, fun n => (u n).mem_level,
    cauchy_val_of_cauchySeq hu, hlim⟩

/-- The paper's `L`: the limit `ξ ∈ Â` of a Cauchy sequence `(fₙ)` lies in `L` iff `fₙ(y) → 0` for
every `y ∈ Ω₀`. -/
theorem mem_nullSpace_iff_tendsto {kk : ℕ → ℕ} {F : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n)) {ξ : Completion (QuaternionBergmanUnion hΩ)}
    (hξ : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hF n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 ξ)) :
    ξ ∈ FunctionalCompletion.nullSpace (quaternionEval hΩ) ↔
      ∀ y : quaternionOmegaZero Ω, Tendsto (fun n => F n y) atTop (𝓝 0) := by
  have h : ∀ y : quaternionOmegaZero Ω, Tendsto (fun n => F n y) atTop
      (𝓝 (FunctionalCompletion.generate (quaternionEval hΩ) ξ y)) := fun y =>
    (FunctionalCompletion.tendsto_apply_of_tendsto hξ y).congr fun n => by
      rw [quaternionEval_apply, QuaternionBergmanUnion.val_ofBergman_of_mem _ y.2.1]
  rw [FunctionalCompletion.mem_nullSpace]
  exact ⟨fun h0 y => by have := h y; rwa [FunctionalCompletion.generate_apply, h0] at this,
    fun h0 y => tendsto_nhds_unique (h y) (h0 y)⟩

/-- **[Bra74, Lemma 4.4]**: two Cauchy sequences generate the same function of `A_r(Ω, ℍ)` iff the
difference of their limits in `Â` lies in `L`. -/
theorem tendsto_sub_iff_sub_mem_nullSpace {kk ll : ℕ → ℕ} {F G : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n)) (hG : ∀ n, IsQuaternionBergman (ll n) Ω (G n))
    {ξ η : Completion (QuaternionBergmanUnion hΩ)}
    (hξ : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hF n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 ξ))
    (hη : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hG n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 η)) :
    (∀ y : quaternionOmegaZero Ω, Tendsto (fun n => F n y - G n y) atTop (𝓝 0)) ↔
      ξ - η ∈ FunctionalCompletion.nullSpace (quaternionEval hΩ) := by
  have hF' : ∀ y : quaternionOmegaZero Ω, Tendsto (fun n => F n y) atTop
      (𝓝 (FunctionalCompletion.generate (quaternionEval hΩ) ξ y)) := fun y =>
    (FunctionalCompletion.tendsto_apply_of_tendsto hξ y).congr fun n => by
      rw [quaternionEval_apply, QuaternionBergmanUnion.val_ofBergman_of_mem _ y.2.1]
  have hG' : ∀ y : quaternionOmegaZero Ω, Tendsto (fun n => G n y) atTop
      (𝓝 (FunctionalCompletion.generate (quaternionEval hΩ) η y)) := fun y =>
    (FunctionalCompletion.tendsto_apply_of_tendsto hη y).congr fun n => by
      rw [quaternionEval_apply, QuaternionBergmanUnion.val_ofBergman_of_mem _ y.2.1]
  rw [← FunctionalCompletion.generate_eq_generate_iff, funext_iff]
  refine forall_congr' fun y => ⟨fun h => ?_, fun h => ?_⟩
  · exact sub_eq_zero.1 (tendsto_nhds_unique ((hF' y).sub (hG' y)) h)
  · simpa [h] using (hF' y).sub (hG' y)

/-- **[Bra74, §4]**: `⟨f̂, ĝ⟩ = lim ⟨fₙ, gₙ⟩` and `‖f̂‖ = lim ‖fₙ‖` for Cauchy sequences
`fₙ ∈ A_{kₙ}`, `gₙ ∈ A_{lₙ}` with limits `f̂`, `ĝ` in `Â`. -/
theorem tendsto_quaternionBergmanInner {kk ll : ℕ → ℕ} {F G : ℕ → EuclideanPoint 4 → ℍ}
    (hF : ∀ n, IsQuaternionBergman (kk n) Ω (F n)) (hG : ∀ n, IsQuaternionBergman (ll n) Ω (G n))
    {ξ η : Completion (QuaternionBergmanUnion hΩ)}
    (hξ : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hF n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 ξ))
    (hη : Tendsto (fun n => (QuaternionBergmanUnion.ofBergman (hG n) :
      Completion (QuaternionBergmanUnion hΩ))) atTop (𝓝 η)) :
    Tendsto (fun n => quaternionBergmanInner (max (kk n) (ll n)) Ω (F n) (G n)) atTop
        (𝓝 (completionQuaternionInner ξ η)) ∧
      Tendsto (fun n => quaternionBergmanNorm (kk n) Ω (F n)) atTop (𝓝 ‖ξ‖) := by
  refine ⟨(tendsto_quaternionInner hξ hη).congr fun n => ?_,
    ((continuous_norm.tendsto ξ).comp hξ).congr fun n => ?_⟩
  · rw [QuaternionBergmanUnion.quaternionInner_eq _ _
      (((hF n).mono hΩ (le_max_left _ (ll n))).indicator hΩ),
      QuaternionBergmanUnion.val_ofBergman, QuaternionBergmanUnion.val_ofBergman,
      quaternionBergmanInner_indicator_left hΩ, quaternionBergmanInner_indicator_right hΩ]
  · rw [Function.comp_apply, Completion.norm_coe,
      QuaternionBergmanUnion.norm_eq _ (QuaternionBergmanUnion.mem_ofBergman (hF n))]
    exact quaternionBergmanNorm_congr hΩ fun x hx =>
      QuaternionBergmanUnion.val_ofBergman_of_mem _ hx

/-- **[Bra74, Theorem 4.3]** (i): the restriction to `Ω₀` of `f ∈ A_k(Ω, ℍ)` is a function of
`A_r(Ω, ℍ)`. -/
theorem exists_eq_restrict {k : ℕ} {f : EuclideanPoint 4 → ℍ} (hf : IsQuaternionBergman k Ω f) :
    ∃ g : QuaternionFunctionalCompletion hΩ, ∀ y : quaternionOmegaZero Ω, g y = f y :=
  ⟨FunctionalCompletion.ofE (quaternionEval hΩ) (QuaternionBergmanUnion.ofBergman hf), fun y => by
    rw [coe_ofE]; exact QuaternionBergmanUnion.val_ofBergman_of_mem _ y.2.1⟩

/-- **[Bra74, Theorem 4.3]** (ii): these restrictions are dense in `A_r(Ω, ℍ)`. -/
theorem exists_restrict_norm_sub_lt (g : QuaternionFunctionalCompletion hΩ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (f : EuclideanPoint 4 → ℍ), IsQuaternionBergman k Ω f ∧
      ∃ g' : QuaternionFunctionalCompletion hΩ, (∀ y : quaternionOmegaZero Ω, g' y = f y) ∧
        ‖g - g'‖ < ε := by
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.1 (denseRange_ofE (hΩ := hΩ)) g ε hε
  refine ⟨u.level, u.val, u.mem_level, _, fun y => by rw [coe_ofE], ?_⟩
  rwa [← dist_eq_norm]

end QuaternionFunctionalCompletion

end CliffordAnalysis

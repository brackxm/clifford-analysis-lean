/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Operator.InternalHilbertSum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert sums of `L₂(ν; E)` lifted fibrewise to `L₂(μ × ν; E)`

[DSS92, II.2.3.1, p. 235] passes from the decomposition `L₂(S; V) = ⨁̂_{(k)} M_{(k)}` on a product
of spheres to `L₂(Ω; V)` on an invariant domain `Ω ≅ Ω̃ × S`: for `f ∈ L₂(Ω; V)` and almost every
radius `r ∈ Ω̃` the fibre `f(r, ·)` lies in `L₂(S; V)`, `Π_{(k)} f` is defined fibrewise, it is
measurable on `Ω̃ × S` "using the integral representation of the projection operators", and the
`Π_{(k)} f` are mutually orthogonal, whence the Lemma `f = ∑_{(k)} Π_{(k)} f`. This file proves
that passage for any σ-finite `μ` on `X` (the radii, with their weight) and `ν` on `Y` (the
sphere), any closed Hilbert sum `L₂(ν; E) = ⨁̂ₖ Vₖ` with countably many finite-dimensional
summands, and any real inner product space `E`.

* `l2Fibre`, `ae_l2Fibre_ae_eq` — the fibre `F_x = F(x, ·) ∈ L₂(ν; E)` of `F ∈ L₂(μ × ν; E)`,
  defined for almost every `x`; it is almost everywhere additive (`ae_l2Fibre_sub`,
  `ae_l2Fibre_sum`).
* `inner_eq_integral_inner_l2Fibre`, `norm_sq_eq_integral_l2Fibre` — **Fubini for `L₂`**:
  `⟪F, G⟫ = ∫_X ⟪F_x, G_x⟫ dμ(x)`, `‖F‖² = ∫_X ‖F_x‖² dμ(x)`.
* `l2Tensor`, `l2Coeff` — `c ⊗ v : (x, y) ↦ c(x) v(y)` for `c ∈ L₂(μ)`, `v ∈ L₂(ν; E)`, and the
  coefficient `x ↦ ⟪v, F_x⟫`, which is in `L₂(μ)` (`memLp_inner_l2Fibre`).
* `fibreLift` — the closed span `Ṽ` of the `c ⊗ v`, `v ∈ V`: the elements of `L₂(μ × ν; E)` with
  fibres in `V`.
* `ae_l2Fibre_starProjection_fibreLift` — **the projection onto `Ṽ` is the fibrewise projection**:
  for `V` finite-dimensional, `(P_Ṽ F)_x = P_V F_x` for almost every `x`; the proof writes
  `P_Ṽ F = ∑ᵢ ⟪bᵢ, F_·⟫ ⊗ bᵢ` for an orthonormal basis `bᵢ` of `V`, whose measurability in
  `(x, y)` is that of the coefficients `x ↦ ∫_Y ⟪bᵢ(y), F(x, y)⟫ dν(y)`.
* `fibreLift_isOrtho`, `fibreLift_iSup_topologicalClosure`, `fibreLift_isHilbertSum` — **the
  lifted Hilbert sum**: `Vₖ ⟂ Vₗ` gives `Ṽₖ ⟂ Ṽₗ`, and if the `Vₖ` (finite-dimensional, `k` in a
  countable set) span a dense subspace of `L₂(ν; E)`, then `L₂(μ × ν; E) = ⨁̂ₖ Ṽₖ`.
* `hasSum_starProjection_fibreLift` — hence `F = ∑ₖ P_{Ṽₖ} F` in `L₂(μ × ν; E)`, the terms
  mutually orthogonal, each the fibrewise projection.

## Deviations from the source

The source states the decomposition for its `Ω`; here it is a statement on any product
`μ × ν`, the polar coordinates of `Ω` being a separate change of variables. Completeness is
proved directly (an `F` orthogonal to every `Ṽₖ` has `⟪v, F_x⟫ = 0` for almost every `x`, each
`v ∈ Vₖ`, hence `F_x = 0`), where the source infers the expansion from the orthogonality of the
fibrewise projections.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ClassicalAnalysis

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν] {E : Type*} [NormedAddCommGroup E]

/-! ## Fibres of `L₂(μ × ν; E)` -/

section Fibre

/-- **The fibre** of `F ∈ L₂(μ × ν; E)` over `x`: the class of `y ↦ F(x, y)` in `L₂(ν; E)`, and
`0` on the null set of `x` where that section is not square integrable. -/
def l2Fibre (F : Lp E 2 (μ.prod ν)) (x : X) : Lp E 2 ν := by
  classical
  exact if h : MemLp (fun y => F (x, y)) 2 ν then h.toLp _ else 0

/-- Almost every section of `F ∈ L₂(μ × ν; E)` is square integrable. -/
theorem ae_memLp_section (F : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => F (x, y)) 2 ν := by
  have hF : MemLp F 2 (μ.prod ν) := Lp.memLp F
  have hi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  filter_upwards [hi.prod_right_ae, hF.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq_norm hm).2 hx

/-- For almost every `x`, the fibre `F_x` is represented by `y ↦ F(x, y)`. -/
theorem ae_l2Fibre_ae_eq (F : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, l2Fibre F x =ᵐ[ν] fun y => F (x, y) := by
  filter_upwards [ae_memLp_section F] with x hx
  simp only [l2Fibre, hx, ↓reduceDIte]
  exact hx.coeFn_toLp

/-- Fibres are determined by an almost everywhere description of `F`. -/
theorem ae_l2Fibre_eq (F : Lp E 2 (μ.prod ν)) {g : X → Lp E 2 ν}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F (x, y) = g x y) : ∀ᵐ x ∂μ, l2Fibre F x = g x := by
  filter_upwards [ae_l2Fibre_ae_eq F, h] with x h₁ h₂
  exact Lp.ext (h₁.trans h₂)

theorem ae_l2Fibre_zero : ∀ᵐ x ∂μ, l2Fibre (0 : Lp E 2 (μ.prod ν)) x = 0 := by
  refine ae_l2Fibre_eq _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_zero (E := E) (p := 2) (μ := μ.prod ν))]
    with x h
  filter_upwards [h, Lp.coeFn_zero (E := E) (p := 2) (μ := ν)] with y h₁ h₂
  rw [h₁, h₂]
  rfl

theorem ae_l2Fibre_add (F G : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, l2Fibre (F + G) x = l2Fibre F x + l2Fibre G x := by
  refine ae_l2Fibre_eq _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_add F G), ae_l2Fibre_ae_eq F,
    ae_l2Fibre_ae_eq G] with x h hF hG
  filter_upwards [h, hF, hG, Lp.coeFn_add (l2Fibre F x) (l2Fibre G x)] with y h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.add_apply, Pi.add_apply, h₂, h₃]

theorem ae_l2Fibre_sub (F G : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, l2Fibre (F - G) x = l2Fibre F x - l2Fibre G x := by
  refine ae_l2Fibre_eq _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_sub F G), ae_l2Fibre_ae_eq F,
    ae_l2Fibre_ae_eq G] with x h hF hG
  filter_upwards [h, hF, hG, Lp.coeFn_sub (l2Fibre F x) (l2Fibre G x)] with y h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.sub_apply, Pi.sub_apply, h₂, h₃]

theorem ae_l2Fibre_sum {κ : Type*} (s : Finset κ) (F : κ → Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, l2Fibre (∑ i ∈ s, F i) x = ∑ i ∈ s, l2Fibre (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ae_l2Fibre_zero
  | insert a s ha ih =>
    filter_upwards [ih, ae_l2Fibre_add (F a) (∑ i ∈ s, F i)] with x h₁ h₂
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h₂, h₁]

variable [InnerProductSpace ℝ E]

/-- `x ↦ ⟪F_x, G_x⟫` is integrable. -/
theorem integrable_inner_l2Fibre (F G : Lp E 2 (μ.prod ν)) :
    Integrable (fun x => ⟪l2Fibre F x, l2Fibre G x⟫) μ := by
  refine (L2.integrable_inner F G).integral_prod_left.congr ?_
  filter_upwards [ae_l2Fibre_ae_eq F, ae_l2Fibre_ae_eq G] with x hF hG
  rw [L2.inner_def]
  exact integral_congr_ae (by filter_upwards [hF, hG] with y h₁ h₂; rw [h₁, h₂])

/-- **Fubini for `L₂`**: `⟪F, G⟫ = ∫_X ⟪F_x, G_x⟫ dμ(x)`. -/
theorem inner_eq_integral_inner_l2Fibre (F G : Lp E 2 (μ.prod ν)) :
    ⟪F, G⟫ = ∫ x, ⟪l2Fibre F x, l2Fibre G x⟫ ∂μ := by
  rw [L2.inner_def, integral_prod _ (L2.integrable_inner F G)]
  refine integral_congr_ae ?_
  filter_upwards [ae_l2Fibre_ae_eq F, ae_l2Fibre_ae_eq G] with x hF hG
  rw [L2.inner_def]
  exact integral_congr_ae (by filter_upwards [hF, hG] with y h₁ h₂; rw [h₁, h₂])

/-- `‖F‖² = ∫_X ‖F_x‖² dμ(x)`. -/
theorem norm_sq_eq_integral_l2Fibre (F : Lp E 2 (μ.prod ν)) :
    ‖F‖ ^ 2 = ∫ x, ‖l2Fibre F x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_inner_l2Fibre]
  simp only [real_inner_self_eq_norm_sq]

theorem integrable_norm_sq_l2Fibre (F : Lp E 2 (μ.prod ν)) :
    Integrable (fun x => ‖l2Fibre F x‖ ^ 2) μ := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_inner_l2Fibre F F

/-- An element with almost all fibres zero is zero. -/
theorem eq_zero_of_ae_l2Fibre_eq_zero {F : Lp E 2 (μ.prod ν)}
    (h : ∀ᵐ x ∂μ, l2Fibre F x = 0) : F = 0 := by
  have h2 : ‖F‖ ^ 2 = 0 := by
    rw [norm_sq_eq_integral_l2Fibre]
    exact integral_eq_zero_of_ae (h.mono fun x hx => by simp [hx])
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

end Fibre

/-! ## Tensors and coefficients -/

section Tensor

variable [InnerProductSpace ℝ E]

omit [SFinite μ] [SFinite ν] in
theorem memLp_tensor (c : Lp ℝ 2 μ) (v : Lp E 2 ν) :
    MemLp (fun z : X × Y => c z.1 • v z.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : X × Y => c z.1 • v z.2) (μ.prod ν) :=
    (Lp.aestronglyMeasurable c).comp_fst.smul (Lp.aestronglyMeasurable v).comp_snd
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hc := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable c)).1 (Lp.memLp c)
  have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  refine (hc.mul_prod hv).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [norm_smul]
  ring

/-- **The tensor** `c ⊗ v : (x, y) ↦ c(x) v(y)` of `c ∈ L₂(μ)` and `v ∈ L₂(ν; E)`. -/
def l2Tensor (c : Lp ℝ 2 μ) (v : Lp E 2 ν) : Lp E 2 (μ.prod ν) := (memLp_tensor c v).toLp _

/-- The fibres of `c ⊗ v` are `c(x) v`. -/
theorem ae_l2Fibre_l2Tensor (c : Lp ℝ 2 μ) (v : Lp E 2 ν) :
    ∀ᵐ x ∂μ, l2Fibre (l2Tensor c v) x = c x • v := by
  refine ae_l2Fibre_eq _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (memLp_tensor c v).coeFn_toLp] with x h
  filter_upwards [h, Lp.coeFn_smul (c x) v] with y h₁ h₂
  change (memLp_tensor c v).toLp _ (x, y) = _
  rw [h₁, h₂]
  rfl

/-- `⟪F, c ⊗ v⟫ = ∫_X c(x) ⟪F_x, v⟫ dμ(x)`. -/
theorem inner_l2Tensor_right (F : Lp E 2 (μ.prod ν)) (c : Lp ℝ 2 μ) (v : Lp E 2 ν) :
    ⟪F, l2Tensor c v⟫ = ∫ x, c x * ⟪l2Fibre F x, v⟫ ∂μ := by
  rw [inner_eq_integral_inner_l2Fibre]
  refine integral_congr_ae ?_
  filter_upwards [ae_l2Fibre_l2Tensor c v] with x h
  rw [h, real_inner_smul_right]

/-- `⟪c ⊗ v, c' ⊗ v'⟫ = 0` when `⟪v, v'⟫ = 0`. -/
theorem inner_l2Tensor_l2Tensor_eq_zero (c c' : Lp ℝ 2 μ) {v v' : Lp E 2 ν}
    (h : ⟪v, v'⟫ = 0) : ⟪l2Tensor c v, l2Tensor c' v'⟫ = 0 := by
  rw [inner_l2Tensor_right]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_l2Fibre_l2Tensor c v] with x hx
  rw [hx, real_inner_smul_left, h]
  simp

/-- **The coefficient** `x ↦ ⟪v, F_x⟫ = ∫_Y ⟪v(y), F(x, y)⟫ dν(y)` is in `L₂(μ)`: it is
measurable as a partial integral over the product, and `|⟪v, F_x⟫| ≤ ‖v‖ ‖F_x‖`. -/
theorem memLp_inner_l2Fibre (v : Lp E 2 ν) (F : Lp E 2 (μ.prod ν)) :
    MemLp (fun x => ⟪v, l2Fibre F x⟫) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => ⟪v, l2Fibre F x⟫) μ := by
    refine (((Lp.aestronglyMeasurable v).comp_snd (μ := μ)).inner
      (Lp.aestronglyMeasurable F)).integral_prod_right'.congr ?_
    filter_upwards [ae_l2Fibre_ae_eq F] with x hF
    rw [L2.inner_def]
    exact integral_congr_ae (by filter_upwards [hF] with y h; rw [h])
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine ((integrable_norm_sq_l2Fibre F).const_mul (‖v‖ ^ 2)).mono' (hm.norm.pow 2) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_pow, norm_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- The coefficient `x ↦ ⟪v, F_x⟫` as a class in `L₂(μ)`. -/
def l2Coeff (v : Lp E 2 ν) (F : Lp E 2 (μ.prod ν)) : Lp ℝ 2 μ :=
  (memLp_inner_l2Fibre v F).toLp _

theorem l2Coeff_ae_eq (v : Lp E 2 ν) (F : Lp E 2 (μ.prod ν)) :
    l2Coeff v F =ᵐ[μ] fun x => ⟪v, l2Fibre F x⟫ :=
  (memLp_inner_l2Fibre v F).coeFn_toLp

end Tensor

/-! ## The lifted subspaces -/

section Lift

variable [InnerProductSpace ℝ E]

variable (μ) in
/-- **The lift of `V ⊆ L₂(ν; E)` to `L₂(μ × ν; E)`**: the closed span of the tensors `c ⊗ v`,
`c ∈ L₂(μ)`, `v ∈ V`. -/
def fibreLift (V : Submodule ℝ (Lp E 2 ν)) : Submodule ℝ (Lp E 2 (μ.prod ν)) :=
  (Submodule.span ℝ
    {F | ∃ (c : Lp ℝ 2 μ) (v : Lp E 2 ν), v ∈ V ∧ l2Tensor c v = F}).topologicalClosure

omit [SFinite μ] [SFinite ν] in
theorem l2Tensor_mem_fibreLift {V : Submodule ℝ (Lp E 2 ν)} (c : Lp ℝ 2 μ) {v : Lp E 2 ν}
    (hv : v ∈ V) : l2Tensor c v ∈ fibreLift μ V :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, v, hv, rfl⟩)

omit [SFinite μ] [SFinite ν] in
/-- To be orthogonal to `Ṽ` it suffices to be orthogonal to the tensors `c ⊗ v`, `v ∈ V`. -/
theorem inner_eq_zero_of_mem_fibreLift {V : Submodule ℝ (Lp E 2 ν)} {F : Lp E 2 (μ.prod ν)}
    (h : ∀ (c : Lp ℝ 2 μ), ∀ v ∈ V, ⟪F, l2Tensor c v⟫ = 0) {G : Lp E 2 (μ.prod ν)}
    (hG : G ∈ fibreLift μ V) : ⟪F, G⟫ = 0 := by
  have hle : fibreLift μ V ≤ (ℝ ∙ F)ᗮ :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
      rintro _ ⟨c, v, hv, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h c v hv)))
      (Submodule.isClosed_orthogonal _)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hG)

variable [CompleteSpace E]

instance (V : Submodule ℝ (Lp E 2 ν)) : CompleteSpace (fibreLift μ V) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [CompleteSpace E] in
/-- **`V ⟂ W` gives `Ṽ ⟂ W̃`.** -/
theorem fibreLift_isOrtho {V W : Submodule ℝ (Lp E 2 ν)} (h : V ⟂ W) :
    fibreLift μ V ⟂ fibreLift μ W := by
  refine Submodule.isOrtho_iff_inner_eq.2 fun F hF G hG => ?_
  refine inner_eq_zero_of_mem_fibreLift (fun c w hw => ?_) hG
  rw [real_inner_comm]
  exact inner_eq_zero_of_mem_fibreLift (fun c' v hv =>
    inner_l2Tensor_l2Tensor_eq_zero c c' (h.symm.inner_eq hw hv)) hF

/-- **The projection onto `Ṽ` is the fibrewise projection onto `V`** ([DSS92, II.2.3.1, p. 235]):
for `V` finite-dimensional, `(P_Ṽ F)_x = P_V F_x` for almost every `x`. With `bᵢ` an orthonormal
basis of `V`, `P_Ṽ F = ∑ᵢ ⟪bᵢ, F_·⟫ ⊗ bᵢ`. -/
theorem ae_l2Fibre_starProjection_fibreLift (V : Submodule ℝ (Lp E 2 ν)) [FiniteDimensional ℝ V]
    (F : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, l2Fibre ((fibreLift μ V).starProjection F) x = V.starProjection (l2Fibre F x) := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :=
    ⟨stdOrthonormalBasis ℝ V⟩
  obtain ⟨G, hGdef⟩ : ∃ G, G = ∑ i, l2Tensor (l2Coeff (b i : Lp E 2 ν) F) (b i : Lp E 2 ν) :=
    ⟨_, rfl⟩
  have hG : ∀ᵐ x ∂μ, l2Fibre G x = V.starProjection (l2Fibre F x) := by
    have h₂ : ∀ᵐ x ∂μ, ∀ i, l2Fibre (l2Tensor (l2Coeff (b i : Lp E 2 ν) F) (b i : Lp E 2 ν)) x
        = l2Coeff (b i : Lp E 2 ν) F x • (b i : Lp E 2 ν) :=
      ae_all_iff.2 fun i => ae_l2Fibre_l2Tensor _ _
    have h₃ : ∀ᵐ x ∂μ, ∀ i, l2Coeff (b i : Lp E 2 ν) F x = ⟪(b i : Lp E 2 ν), l2Fibre F x⟫ :=
      ae_all_iff.2 fun i => l2Coeff_ae_eq _ _
    filter_upwards [ae_l2Fibre_sum Finset.univ fun i =>
      l2Tensor (l2Coeff (b i : Lp E 2 ν) F) (b i : Lp E 2 ν), h₂, h₃] with x h₁ h₂ h₃
    rw [hGdef, h₁, b.starProjection_eq_sum_rankOne]
    simp only [h₂, h₃, FunLike.coe_sum, Finset.sum_apply,
      InnerProductSpace.rankOne_apply]
  have hproj : (fibreLift μ V).starProjection F = G := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
    · rw [hGdef]
      exact Submodule.sum_mem _ fun i _ => l2Tensor_mem_fibreLift _ (b i).2
    · refine inner_eq_zero_of_mem_fibreLift (fun c v hv => ?_) hw
      rw [inner_l2Tensor_right]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_l2Fibre_sub F G, hG] with x h₁ h₂
      rw [h₁, h₂, Submodule.inner_left_of_mem_orthogonal hv
        (Submodule.sub_starProjection_mem_orthogonal _), mul_zero]
      rfl
  rw [hproj]
  exact hG

/-- **The lifted subspaces are dense** ([DSS92, II.2.3.1, p. 235]): if finite-dimensional `Vₖ`,
`k` in a countable set, span a dense subspace of `L₂(ν; E)`, the `Ṽₖ` span a dense subspace of
`L₂(μ × ν; E)`. An `F` orthogonal to all `Ṽₖ` is orthogonal to `⟪v, F_·⟫ ⊗ v`, so
`∫_X ⟪v, F_x⟫² dμ = 0` and `⟪v, F_x⟫ = 0` for almost every `x`, each `v ∈ Vₖ`; running `v` over
bases, `F_x ⟂ Vₖ` for all `k` and almost every `x`, so `F_x = 0`. -/
theorem fibreLift_iSup_topologicalClosure {ι : Type*} [Countable ι]
    (V : ι → Submodule ℝ (Lp E 2 ν)) [∀ k, FiniteDimensional ℝ (V k)]
    (hV : ⊤ ≤ (⨆ k, V k).topologicalClosure) :
    ⊤ ≤ (⨆ k, fibreLift μ (V k)).topologicalClosure := by
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF
  have hk : ∀ k, ∀ G ∈ fibreLift μ (V k), ⟪G, F⟫ = 0 := fun k G hG =>
    (Submodule.mem_orthogonal _ _).1 hF G (Submodule.mem_iSup_of_mem k hG)
  have hv : ∀ k, ∀ v ∈ V k, ∀ᵐ x ∂μ, ⟪v, l2Fibre F x⟫ = 0 := by
    intro k v hv
    have h0 := hk k _ (l2Tensor_mem_fibreLift (l2Coeff v F) hv)
    rw [real_inner_comm, inner_l2Tensor_right] at h0
    have hint : ∫ x, ⟪v, l2Fibre F x⟫ ^ 2 ∂μ = 0 := by
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [l2Coeff_ae_eq v F] with x hx
      rw [hx, real_inner_comm (l2Fibre F x)]
      ring
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
      (memLp_inner_l2Fibre v F).integrable_sq).1 hint
    filter_upwards [hz] with x hx
    exact (pow_eq_zero_iff two_ne_zero).1 hx
  have hall : ∀ᵐ x ∂μ, ∀ k, ∀ i,
      ⟪((Module.finBasis ℝ (V k) i : V k) : Lp E 2 ν), l2Fibre F x⟫ = 0 := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun i => hv k _ (Module.finBasis ℝ (V k) i).2
  have hzero : ∀ᵐ x ∂μ, l2Fibre F x = 0 := by
    filter_upwards [hall] with x hx
    have hle : (⨆ k, V k).topologicalClosure ≤ (ℝ ∙ l2Fibre F x)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun k w hw => ?_)
        (Submodule.isClosed_orthogonal _)
      have hext := (Module.finBasis ℝ (V k)).ext
        (f₁ := (innerSL ℝ (l2Fibre F x)).toLinearMap ∘ₗ (V k).subtype) (f₂ := 0) fun i => by
          simp [real_inner_comm, hx k i]
      have := LinearMap.congr_fun hext ⟨w, hw⟩
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.zero_apply] at this
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 this
    exact inner_self_eq_zero.1
      (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle (hV Submodule.mem_top)))
  exact eq_zero_of_ae_l2Fibre_eq_zero hzero

/-- **`L₂(μ × ν; E) = ⨁̂ₖ Ṽₖ`** ([DSS92, II.2.3.1, p. 235]): the lift of a Hilbert sum
`L₂(ν; E) = ⨁̂ₖ Vₖ` of countably many finite-dimensional, pairwise orthogonal subspaces. -/
theorem fibreLift_isHilbertSum {ι : Type*} [Countable ι] (V : ι → Submodule ℝ (Lp E 2 ν))
    [∀ k, FiniteDimensional ℝ (V k)] (hVo : Pairwise fun k l => V k ⟂ V l)
    (hV : ⊤ ≤ (⨆ k, V k).topologicalClosure) :
    IsHilbertSum ℝ (fun k => fibreLift μ (V k)) fun k => (fibreLift μ (V k)).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _
    (orthogonalFamily_iff_pairwise.2 fun _ _ hkl => fibreLift_isOrtho (hVo hkl))
    (fibreLift_iSup_topologicalClosure V hV)

/-- **`F = ∑ₖ P_{Ṽₖ} F`** in `L₂(μ × ν; E)` ([DSS92, II.2.3.1, Lemma, p. 235]), each term the
fibrewise projection (`ae_l2Fibre_starProjection_fibreLift`). -/
theorem hasSum_starProjection_fibreLift {ι : Type*} [Countable ι]
    (V : ι → Submodule ℝ (Lp E 2 ν)) [∀ k, FiniteDimensional ℝ (V k)]
    (hVo : Pairwise fun k l => V k ⟂ V l) (hV : ⊤ ≤ (⨆ k, V k).topologicalClosure)
    (F : Lp E 2 (μ.prod ν)) :
    HasSum (fun k => (fibreLift μ (V k)).starProjection F) F :=
  hasSum_starProjection_of_isHilbertSum (fibreLift_isHilbertSum V hVo hV) F

end Lift

end ClassicalAnalysis

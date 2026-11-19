/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Operator.FibreHilbertSum

/-!
# Operators commuting with a fibrewise projection

[DSS92, II.2.3.2, Lemma, pp. 236–237] lists operators commuting with the projections `Π_{(k)}`
of `L₂(Ω; V)`: radial ones (`R_j : f ↦ r_j f`), which "follow immediately from the integral
representation", and angular ones (`Ω_j : f ↦ ω_j f`), which commute with the projection on
the sphere. For the fibrewise projection `P_Ṽ` of `L₂(μ × ν; E)` onto the lift `Ṽ` of a
finite-dimensional `V ⊆ L₂(ν; E)` (`ClassicalAnalysis/Operator/FibreHilbertSum.lean`) this file proves both
mechanisms in general.

* `eq_of_ae_l2Fibre_eq`, `ae_eq_of_ae_ae_eq` — an element of `L₂(μ × ν; E)` is determined by
  almost all its fibres, and an a.e.-measurable function on `X × Y` by almost all its sections.
* `starProjection_fibreLift_ae_eq_smul` — **radial multipliers**: if `G(x, y) = φ(x) F(x, y)`
  almost everywhere, `φ` measurable (not necessarily bounded), then
  `P_Ṽ G (x, y) = φ(x) P_Ṽ F (x, y)` almost everywhere.
* `lpMulReal`, `lpMulReal_ae_eq` — multiplication by a bounded measurable real function, a
  continuous operator on `L₂(ρ; E)`; `ae_l2Fibre_lpMulReal_snd`, `ae_l2Fibre_compLpL` — the
  multiplication by `c(y)` and a constant operator `L` act fibrewise on `L₂(μ × ν; E)`.
* `starProjection_fibreLift_comm` — **fibrewise operators**: if `T̃` acts on almost every fibre
  as `T`, and `T P_V = P_V T`, then `T̃ P_Ṽ = P_Ṽ T̃`.

## Deviations from the source

The source states these for its `Π_{(k)}` on `L₂(Ω; V) ∩ C(Ω; V)` through the integral
representation; here they are proved for any fibrewise projection, by the fibre identity
`(P_Ṽ F)_x = P_V F_x` (`ae_l2Fibre_starProjection_fibreLift`), and the unbounded `R_j` enters
through the hypothesis that both `F` and `r_j F` are square integrable.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ClassicalAnalysis

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Determination by fibres -/

/-- **Elements are determined by almost all their fibres.** -/
theorem eq_of_ae_l2Fibre_eq {F G : Lp E 2 (μ.prod ν)}
    (h : ∀ᵐ x ∂μ, l2Fibre F x = l2Fibre G x) : F = G :=
  sub_eq_zero.1 (eq_zero_of_ae_l2Fibre_eq_zero (by
    filter_upwards [ae_l2Fibre_sub F G, h] with x h₁ h₂
    rw [h₁, h₂, sub_self]))

omit [SFinite μ] [InnerProductSpace ℝ E] in
/-- **A.e.-measurable functions agreeing on almost all sections agree almost everywhere.** -/
theorem ae_eq_of_ae_ae_eq {f g : X × Y → E} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν)) (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = g (x, y)) :
    f =ᵐ[μ.prod ν] g := by
  have hs : MeasurableSet {z | hf.mk f z = hg.mk g z} :=
    hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk
  have h' : ∀ᵐ z ∂μ.prod ν, z ∈ {z | hf.mk f z = hg.mk g z} := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hs]
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk, Measure.ae_ae_of_ae_prod hg.ae_eq_mk,
      h] with x h₁ h₂ h₃
    filter_upwards [h₁, h₂, h₃] with y e₁ e₂ e₃
    rw [← e₁, ← e₂, e₃]
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk, h'] with z e₁ e₂ e₃
  rw [e₁, e₂]
  exact e₃

/-! ## Radial multipliers -/

variable [CompleteSpace E]

/-- **Radial multipliers commute with the fibrewise projection** ([DSS92, II.2.3.2, Lemma (ii),
p. 236]): if `G(x, y) = φ(x) F(x, y)` almost everywhere, `φ` a.e.-measurable, then
`P_Ṽ G (x, y) = φ(x) P_Ṽ F (x, y)` almost everywhere. -/
theorem starProjection_fibreLift_ae_eq_smul (V : Submodule ℝ (Lp E 2 ν)) [FiniteDimensional ℝ V]
    {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ) {F G : Lp E 2 (μ.prod ν)}
    (hG : G =ᵐ[μ.prod ν] fun z => φ z.1 • F z) :
    ((fibreLift μ V).starProjection G : X × Y → E) =ᵐ[μ.prod ν]
      fun z => φ z.1 • (fibreLift μ V).starProjection F z := by
  have hfib : ∀ᵐ x ∂μ, l2Fibre G x = φ x • l2Fibre F x := by
    refine ae_l2Fibre_eq G ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hG, ae_l2Fibre_ae_eq F] with x h₁ h₂
    filter_upwards [h₁, h₂, Lp.coeFn_smul (φ x) (l2Fibre F x)] with y e₁ e₂ e₃
    rw [e₁, e₃, Pi.smul_apply, e₂]
  refine ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable _)
    (hφ.comp_fst.smul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [ae_l2Fibre_ae_eq ((fibreLift μ V).starProjection G),
    ae_l2Fibre_ae_eq ((fibreLift μ V).starProjection F),
    ae_l2Fibre_starProjection_fibreLift V G, ae_l2Fibre_starProjection_fibreLift V F, hfib]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₃, h₅, map_smul, ← h₄] at h₁
  filter_upwards [h₁, h₂, Lp.coeFn_smul (φ x) (l2Fibre ((fibreLift μ V).starProjection F) x)]
    with y e₁ e₂ e₃
  rw [← e₁, e₃, Pi.smul_apply, e₂]

/-! ## Fibrewise operators -/

/-- **Fibrewise operators commute with the fibrewise projection** ([DSS92, II.2.3.2, proof of
the Lemma (iii)–(iv), p. 237]): if `T̃` acts on almost every fibre as `T` and `T P_V = P_V T`,
then `T̃ P_Ṽ = P_Ṽ T̃`. -/
theorem starProjection_fibreLift_comm (V : Submodule ℝ (Lp E 2 ν)) [FiniteDimensional ℝ V]
    {T : Lp E 2 ν → Lp E 2 ν} {T' : Lp E 2 (μ.prod ν) → Lp E 2 (μ.prod ν)}
    (hT : ∀ F, ∀ᵐ x ∂μ, l2Fibre (T' F) x = T (l2Fibre F x))
    (hcomm : ∀ f, T (V.starProjection f) = V.starProjection (T f)) (F : Lp E 2 (μ.prod ν)) :
    (fibreLift μ V).starProjection (T' F) = T' ((fibreLift μ V).starProjection F) := by
  refine eq_of_ae_l2Fibre_eq ?_
  filter_upwards [ae_l2Fibre_starProjection_fibreLift V (T' F), hT F,
    hT ((fibreLift μ V).starProjection F), ae_l2Fibre_starProjection_fibreLift V F]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hcomm]

/-! ## Multiplication by a bounded real function -/

section MulReal

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}

omit [CompleteSpace E] in
theorem memLp_mulReal {c : Z → ℝ} (hc : AEStronglyMeasurable c ρ) {C : ℝ}
    (hC : ∀ z, |c z| ≤ C) (H : Lp E 2 ρ) : MemLp (fun z => c z • H z) 2 ρ :=
  (Lp.memLp H).of_le_mul (hc.smul (Lp.aestronglyMeasurable H))
    (Filter.Eventually.of_forall fun z => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

omit [CompleteSpace E] in
/-- **Multiplication by a bounded measurable real function** `c`, `|c| ≤ C`, on `L₂(ρ; E)`. -/
def lpMulReal {c : Z → ℝ} (hc : AEStronglyMeasurable c ρ) {C : ℝ} (hC : ∀ z, |c z| ≤ C) :
    Lp E 2 ρ →L[ℝ] Lp E 2 ρ :=
  LinearMap.mkContinuous
    { toFun := fun H => (memLp_mulReal hc hC H).toLp _
      map_add' := fun H H' => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mulReal hc hC (H + H')).coeFn_toLp,
          (memLp_mulReal hc hC H).coeFn_toLp, (memLp_mulReal hc hC H').coeFn_toLp,
          Lp.coeFn_add H H', Lp.coeFn_add ((memLp_mulReal hc hC H).toLp _)
            ((memLp_mulReal hc hC H').toLp _)] with z h₁ h₂ h₃ h₄ h₅
        rw [h₅, Pi.add_apply, h₁, h₂, h₃, h₄, Pi.add_apply, smul_add]
      map_smul' := fun r H => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mulReal hc hC (r • H)).coeFn_toLp,
          (memLp_mulReal hc hC H).coeFn_toLp, Lp.coeFn_smul r H,
          Lp.coeFn_smul r ((memLp_mulReal hc hC H).toLp _)] with z h₁ h₂ h₃ h₄
        rw [RingHom.id_apply, h₄, Pi.smul_apply, h₁, h₂, h₃, Pi.smul_apply, smul_comm] }
    C fun H => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [(memLp_mulReal hc hC H).coeFn_toLp] with z hz
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hz, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

omit [CompleteSpace E] in
theorem lpMulReal_ae_eq {c : Z → ℝ} (hc : AEStronglyMeasurable c ρ) {C : ℝ}
    (hC : ∀ z, |c z| ≤ C) (H : Lp E 2 ρ) : lpMulReal hc hC H =ᵐ[ρ] fun z => c z • H z :=
  (memLp_mulReal hc hC H).coeFn_toLp

end MulReal

omit [CompleteSpace E] in
/-- Multiplication by `c(y)` acts fibrewise on `L₂(μ × ν; E)`. -/
theorem ae_l2Fibre_lpMulReal_snd {c : Y → ℝ} (hc : AEStronglyMeasurable c ν) {C : ℝ}
    (hC : ∀ y, |c y| ≤ C) (F : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, l2Fibre (lpMulReal (c := fun z : X × Y => c z.2) hc.comp_snd (fun z => hC z.2) F) x
      = lpMulReal hc hC (l2Fibre F x) := by
  refine ae_l2Fibre_eq _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (lpMulReal_ae_eq (c := fun z : X × Y => c z.2)
    hc.comp_snd (fun z => hC z.2) F), ae_l2Fibre_ae_eq F] with x h₁ h₂
  filter_upwards [h₁, h₂, lpMulReal_ae_eq hc hC (l2Fibre F x)] with y e₁ e₂ e₃
  rw [e₁, e₃, e₂]

omit [CompleteSpace E] in
/-- A constant operator `L` acts fibrewise on `L₂(μ × ν; E)`. -/
theorem ae_l2Fibre_compLpL (L : E →L[ℝ] E) (F : Lp E 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, l2Fibre (L.compLpL 2 (μ.prod ν) F) x = L.compLpL 2 ν (l2Fibre F x) := by
  refine ae_l2Fibre_eq _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (L.coeFn_compLpL (μ := μ.prod ν) (p := 2) F),
    ae_l2Fibre_ae_eq F] with x h₁ h₂
  filter_upwards [h₁, h₂, L.coeFn_compLpL (μ := ν) (p := 2) (l2Fibre F x)] with y e₁ e₂ e₃
  rw [e₁, e₃, e₂]

end ClassicalAnalysis

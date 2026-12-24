/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MetricHilbertL2

/-!
# The anisotropic Hilbert transform: the symbol at a plane wave and three printed forms that fail

[BDKD10, §4] restates [BDKD07b] with three slips, refuted here at `G̃ = 𝟏` or `G̃ = 4·𝟏`:

* `not_forall_metricCauchyRiemann_metricCauchyKernel_eq_delta_printed` — `E_G̃` is not the
  fundamental solution of `D_G̃`, `D_G̃E_G̃ = ē₀e⁰δ/√det G̃`, which is `δ/2^{m+1}` at `G̃ = 4·𝟏`;
* `not_forall_metricHilbertSymbol_eq_printed` — the symbol `√(det G̃/det G) i x/⟨x, x⟩_G`, with
  `⟨x, x⟩_G` in place of `|x|_G`;
* `not_forall_metricHilbertL2_sq_printed` — `𝓗_ani² = (det G̃/det G) 𝟏`, without the factor
  `g⁰⁰`.

`metricHilbertSymbol_inv_mulVec` — the symbol `ē⁰ i √(det G̃/det G) G⁻¹a/|G⁻¹a|_G` of `𝓗_ani` at
the frequency `a` ([BDKD10, (123)]).
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis MeasureTheory
open scoped TensorProduct Distributions

namespace CliffordAnalysis

variable {m : ℕ}

/-- **The symbol of `𝓗_ani = ē⁰H_ani ∗` at the frequency `a`** [BDKD10, (123)]:
`ē⁰ i √(det G̃/det G) G⁻¹a/|G⁻¹a|_G`. -/
theorem metricHilbertSymbol_inv_mulVec {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (a : EuclideanPoint m) :
    ((1 : ℂ) ⊗ₜ[ℝ] cliffordConj (metricDualBasis Gt 0)) * metricHilbertSymbol Gt (WithLp.toLp 2 a) =
      (√(Gt.det / (spatialBlock Gt).det) /
          √(metricSq (spatialBlock Gt) ((spatialBlock Gt)⁻¹ *ᵥ a))) •
        (Complex.I ⊗ₜ[ℝ] (cliffordConj (metricDualBasis Gt 0) *
          metricVector Gt (Fin.cons 0 ((spatialBlock Gt)⁻¹ *ᵥ a)))) := by
  have hU : IsUnit (spatialBlock Gt).det := (posDef_spatialBlock hG).isUnit.map Matrix.detMonoidHom
  have h := metricHilbertSymbol_eq hG ((spatialBlock Gt)⁻¹ *ᵥ a)
  rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec] at h
  rw [h, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- `ē₀e⁰ = 1` for `G̃ = 4·𝟏`. -/
private theorem cliffordConj_metricBasis_mul_metricDualBasis_four_smul_one :
    cliffordConj (metricBasis ((4 : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0) *
      metricDualBasis ((4 : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 = 1 :=
  cliffordConj_metricBasis_mul_metricDualBasis_of_mixedRow_eq_zero posDef_four_smul_one
    (funext fun k => by simp [mixedRow, (Fin.succ_ne_zero k).symm])

/-- **[BDKD10, (108)], as printed**: "`E_G̃` is the fundamental solution of `D_G̃`",
`D_G̃E_G̃ = δ`, fails at `G̃ = 4·𝟏`, where `D_G̃E_G̃ = δ/2^{m+1}`. -/
theorem not_forall_metricCauchyRiemann_metricCauchyKernel_eq_delta_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Gt.PosDef → ∀ φ : 𝓓(euclideanOpens (m + 1), ℝ),
      metricDistributionalCauchyRiemann Gt (cliffordOfFun (metricCauchyKernel Gt)) φ =
        φ 0 • euclideanCliffordCoordinateEquiv (m + 1) 1 := by
  intro h
  have h1 := h _ posDef_four_smul_one (originBumpTest (m + 1))
  rw [metricDistributionalCauchyRiemann_cliffordOfFun_metricCauchyKernel posDef_four_smul_one,
    sqrt_det_four_smul_one, originBumpTest_zero, mul_one, one_smul,
    cliffordConj_metricBasis_mul_metricDualBasis_four_smul_one] at h1
  have h3 : (1 : ℝ) < 2 ^ (m + 1) := one_lt_pow₀ (by norm_num) (by omega)
  exact euclideanCliffordCoordinateEquiv_one_ne_zero
    (eq_zero_of_smul_eq_self (by rw [Ne, inv_eq_one]; exact h3.ne') h1)

/-- The imaginary part of the `ℂ` factor, `ℂ ⊗ A → A`, `z ⊗ a ↦ (Im z) a`. -/
private def imTensor (A : Type*) [AddCommGroup A] [Module ℝ A] : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  (TensorProduct.lid ℝ A).toLinearMap ∘ₗ TensorProduct.map Complex.imLm LinearMap.id

private theorem imTensor_I_tmul {A : Type*} [AddCommGroup A] [Module ℝ A] (a : A) :
    imTensor A (Complex.I ⊗ₜ[ℝ] a) = a := by
  simp [imTensor]

/-- **[BDKD10, (116)], as printed**: the symbol `√(det G̃/det G) i x/⟨x, x⟩_G` fails at `G̃ = 𝟏`,
`x = 2e₁`; it is `√(det G̃/det G) i x/|x|_G` (`metricHilbertSymbol_eq`). -/
theorem not_forall_metricHilbertSymbol_eq_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef → ∀ x : EuclideanPoint (m + 1),
      metricHilbertSymbol Gt (WithLp.toLp 2 (spatialBlock Gt *ᵥ x)) =
        (√(Gt.det / (spatialBlock Gt).det) / metricSq (spatialBlock Gt) x) •
          (Complex.I ⊗ₜ[ℝ] metricVector Gt (Fin.cons 0 x)) := by
  intro h
  set x : EuclideanPoint (m + 1) := Pi.single 0 2
  have hG : (1 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ).PosDef := PosDef.one
  have hb : spatialBlock (1 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) = 1 := by
    ext i j; simp [spatialBlock, Matrix.one_apply]
  have hx : metricSq (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) x = 4 := by
    simp [metricSq, x, dotProduct, Pi.single_apply]; norm_num
  have h1 := h 1 hG x
  rw [metricHilbertSymbol_eq hG, hb, hx] at h1
  simp only [det_one, div_one, Real.sqrt_one] at h1
  rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  have h2 := congrArg (imTensor _) h1
  rw [map_smul, map_smul, imTensor_I_tmul] at h2
  have hv : metricVector (1 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) (Fin.cons 0 x) ≠ 0 :=
    metricVector_ne_zero hG fun h0 => by
      have := congrFun h0 (Fin.succ 0)
      simp [x] at this
  have h3 : ((1 / 2 : ℝ) - 1 / 4) • metricVector (1 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)
      (Fin.cons 0 x) = 0 := by rw [sub_smul, h2, sub_self]
  exact hv ((smul_eq_zero.1 h3).resolve_left (by norm_num))

/-- A nonzero element of `L₂(ℝᵐ; ℂ)`. -/
private theorem exists_lp_ne_zero : ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))), f ≠ 0 := by
  refine ⟨indicatorConstLp 2 (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin m)))
    (ε := 1)).measurableSet (measure_ball_lt_top).ne (1 : ℂ), fun h => ?_⟩
  have h2 := congrArg norm h
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_zero, norm_one, one_mul] at h2
  have hpos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' (measure_ball_lt_top).ne
  exact (Real.rpow_pos_of_pos hpos _).ne' h2

/-- **[BDKD10, (117)], as printed**: `𝓗_ani² = (det G̃/det G) 𝟏` fails at `G̃ = 4·𝟏`, where
`det G̃/det G = 4` and `𝓗_ani² = g⁰⁰(det G̃/det G) = 1` (`metricHilbertL2_sq`). -/
theorem not_forall_metricHilbertL2_sq_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef → ∀ F : CliffordFrameL2 (m + 1),
      metricHilbertL2 Gt (metricHilbertL2 Gt F) = ((Gt.det / (spatialBlock Gt).det : ℝ) : ℂ) • F := by
  intro h
  set Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ := (4 : ℝ) • 1
  have hG : Gt.PosDef := posDef_four_smul_one
  have hb : spatialBlock Gt = (4 : ℝ) • 1 := by
    ext i j; simp [Gt, spatialBlock, Matrix.one_apply]
  have hr : Gt.det / (spatialBlock Gt).det = 4 := by
    rw [hb]
    simp only [Gt, det_smul, det_one, mul_one, Fintype.card_fin, pow_succ]
    field_simp
  obtain ⟨f, hf⟩ := exists_lp_ne_zero (m := m + 1)
  set F : CliffordFrameL2 (m + 1) := WithLp.toLp 2 (Pi.single ∅ f)
  have hF : F ≠ 0 := fun h0 => hf (by
    have := congrArg (fun F : CliffordFrameL2 (m + 1) => F.ofLp ∅) h0
    simpa [F] using this)
  have h1 := h Gt hG F
  rw [metricHilbertL2_sq (Nat.succ_pos m) hG, inv_zero_zero_mul_det_div hG, hr] at h1
  have h2 : ((4 : ℝ) : ℂ) • F - ((1 : ℝ) : ℂ) • F = 0 := by rw [← h1, sub_self]
  rw [← sub_smul] at h2
  exact hF ((smul_eq_zero.1 h2).resolve_left (by norm_num))

end CliffordAnalysis

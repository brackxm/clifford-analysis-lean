/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.FourierMultiplierL2
public import ClassicalAnalysis.Algebra.MetricTensor

/-!
# The metric Riesz transforms on `L²`

[BDKD07b, §4]: for a positive definite `G ∈ ℝ^{m×m}`, the components of the anisotropic Hilbert
transform are the Fourier multipliers on `L²(ℝᵐ; ℂ)` (`ℝᵐ = EuclideanSpace ℝ (Fin m)`, mathlib's
`𝓕φ(η) = ∫ e^{−2πi⟨y, η⟩} φ(y) dy`) with the symbols

`τₖ(η) = −i (G⁻¹η)ₖ / (√det G · |η|_{G⁻¹})`  (`metricRieszSymbol`),

the Fourier transforms of `(2/a_{m+1}) Pv yₖ/|y|_G^{m+1}`. Here:

* `norm_metricRieszSymbol_le` — `|τₖ| ≤ √(G⁻¹)ₖₖ/√det G`, by Cauchy–Schwarz for `G⁻¹ = MᵀM`;
* `metricRieszL2_properties` — **the metric Riesz transforms** `Rₖ = T_{τₖ}` are bounded,
  skew-adjoint, commuting, and `∑ₖₗ gₖₗ RₖRₗ = −(det G)⁻¹`, from
  `∑ₖₗ gₖₗ τₖτₗ = −(G⁻¹η)ᵀG(G⁻¹η)/(det G |η|²_{G⁻¹}) = −1/det G`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexInnerProductSpace FourierTransform

namespace ClassicalAnalysis

variable {m : ℕ}

local notation "L²" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

/-- **The metric Riesz symbol** `τₖ(η) = −i (G⁻¹η)ₖ / (√det G |η|_{G⁻¹})`. -/
def metricRieszSymbol (G : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) (η : EuclideanSpace ℝ (Fin m)) :
    ℂ :=
  -Complex.I * (((G⁻¹ *ᵥ η.ofLp) k / (√G.det * √(metricSq G⁻¹ η.ofLp)) : ℝ) : ℂ)

theorem measurable_metricRieszSymbol (G : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    Measurable (metricRieszSymbol G k) := by
  have h1 : Continuous fun η : EuclideanSpace ℝ (Fin m) => (G⁻¹ *ᵥ η.ofLp) k :=
    (continuous_apply k).comp ((Matrix.mulVecLin G⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuous_ofLp 2 _))
  have h2 : Continuous fun η : EuclideanSpace ℝ (Fin m) => √G.det * √(metricSq G⁻¹ η.ofLp) :=
    continuous_const.mul ((continuous_metricSq G⁻¹).comp (PiLp.continuous_ofLp 2 _)).sqrt
  exact measurable_const.mul (Complex.measurable_ofReal.comp (h1.measurable.div h2.measurable))

/-- `|(G⁻¹η)ₖ| ≤ √(G⁻¹)ₖₖ |η|_{G⁻¹}`. -/
theorem abs_inv_mulVec_le {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (k : Fin m)
    (η : Fin m → ℝ) : |(G⁻¹ *ᵥ η) k| ≤ √(G⁻¹ k k) * √(metricSq G⁻¹ η) := by
  have hGi := hG.inv
  have hk : (G⁻¹ *ᵥ η) k = (metricFactor G⁻¹ *ᵥ Pi.single k 1) ⬝ᵥ (metricFactor G⁻¹ *ᵥ η) := by
    rw [dotProduct_mulVec_mulVec, metricFactor_transpose_mul_self hGi]
    simp [dotProduct, Pi.single_apply, mulVec]
  have hkk : G⁻¹ k k = (metricFactor G⁻¹ *ᵥ Pi.single k 1) ⬝ᵥ
      (metricFactor G⁻¹ *ᵥ Pi.single k 1) := by
    rw [← metricSq_eq_dotProduct hGi]
    simp [metricSq, mulVec, dotProduct, Pi.single_apply]
  have hnn : 0 ≤ (metricFactor G⁻¹ *ᵥ Pi.single k 1) ⬝ᵥ (metricFactor G⁻¹ *ᵥ Pi.single k 1) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [hk, hkk, metricSq_eq_dotProduct hGi, ← Real.sqrt_mul hnn]
  refine Real.abs_le_sqrt ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (metricFactor G⁻¹ *ᵥ Pi.single k 1) i) (fun i => (metricFactor G⁻¹ *ᵥ η) i)
  simpa [dotProduct, sq] using this

theorem norm_metricRieszSymbol_le {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (k : Fin m)
    (η : EuclideanSpace ℝ (Fin m)) : ‖metricRieszSymbol G k η‖ ≤ √(G⁻¹ k k) / √G.det := by
  have hd : 0 < √G.det := Real.sqrt_pos.2 hG.det_pos
  rw [metricRieszSymbol, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hd, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (metricSq G⁻¹ η.ofLp)) with h0 | hpos
  · rw [← h0, mul_zero, div_zero]
    positivity
  · rw [div_le_div_iff₀ (mul_pos hd hpos) hd, mul_comm (√G.det), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_inv_mulVec_le hG k _) hd.le

theorem metricRieszSymbol_conj (G : Matrix (Fin m) (Fin m) ℝ) (k : Fin m)
    (η : EuclideanSpace ℝ (Fin m)) :
    starRingEnd ℂ (metricRieszSymbol G k η) = -metricRieszSymbol G k η := by
  simp [metricRieszSymbol, Complex.conj_ofReal]

/-- **`∑ₖₗ gₖₗ τₖτₗ = −(det G)⁻¹`** off the origin. -/
theorem sum_metricRieszSymbol_mul {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {η : EuclideanSpace ℝ (Fin m)} (hη : η ≠ 0) :
    ∑ k, ∑ l, (G k l : ℂ) * (metricRieszSymbol G k η * metricRieszSymbol G l η) =
      -((G.det)⁻¹ : ℝ) := by
  have hη' : η.ofLp ≠ 0 := fun h => hη (by ext i; simpa using congrFun h i)
  have hS := metricSq_pos hG.inv hη'
  have hd := hG.det_pos
  set v := G⁻¹ *ᵥ η.ofLp
  have hvGv : ∑ k, ∑ l, G k l * (v k * v l) = metricSq G⁻¹ η.ofLp := by
    have hU : IsUnit G.det := hG.isUnit.map Matrix.detMonoidHom
    have h1 : metricSq G⁻¹ η.ofLp = v ⬝ᵥ (G *ᵥ v) := by
      rw [metricSq, show G *ᵥ v = η.ofLp by rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec],
        dotProduct_comm]
    rw [h1]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [hG.isHermitian.isSymm.apply l k]
      ring
  have hpt : ∀ k l, (G k l : ℂ) * (metricRieszSymbol G k η * metricRieszSymbol G l η) =
      -((G k l * (v k * v l) / (G.det * metricSq G⁻¹ η.ofLp) : ℝ) : ℂ) := fun k l => by
    simp only [metricRieszSymbol]
    have hsq : √G.det * √(metricSq G⁻¹ η.ofLp) * (√G.det * √(metricSq G⁻¹ η.ofLp)) =
        G.det * metricSq G⁻¹ η.ofLp := by
      rw [show √G.det * √(metricSq G⁻¹ η.ofLp) * (√G.det * √(metricSq G⁻¹ η.ofLp)) =
        (√G.det * √G.det) * (√(metricSq G⁻¹ η.ofLp) * √(metricSq G⁻¹ η.ofLp)) by ring,
        Real.mul_self_sqrt hd.le, Real.mul_self_sqrt hS.le]
    push_cast
    rw [show (G k l : ℂ) * (-Complex.I * ((v k : ℂ) / (↑√G.det * ↑√(metricSq G⁻¹ η.ofLp))) *
        (-Complex.I * ((v l : ℂ) / (↑√G.det * ↑√(metricSq G⁻¹ η.ofLp))))) =
      Complex.I ^ 2 * ((G k l : ℂ) * (v k * v l) /
        ((↑√G.det * ↑√(metricSq G⁻¹ η.ofLp)) * (↑√G.det * ↑√(metricSq G⁻¹ η.ofLp)))) by ring,
      Complex.I_sq]
    rw [show ((√G.det : ℂ) * ↑√(metricSq G⁻¹ η.ofLp)) * (↑√G.det * ↑√(metricSq G⁻¹ η.ofLp)) =
      ((G.det * metricSq G⁻¹ η.ofLp : ℝ) : ℂ) by rw [← hsq]; push_cast; ring]
    push_cast
    ring
  simp only [hpt, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  congr 2
  simp only [← Finset.sum_div]
  rw [hvGv]
  field_simp

/-- **The metric Riesz transform** `Rₖ = T_{τₖ}` on `L²(ℝᵐ; ℂ)`. -/
def metricRieszL2 (G : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) : L² →L[ℂ] L² :=
  fourierMultiplierL2 (metricRieszSymbol G k)

/-- **The metric Riesz transforms on `L²`** [BDKD07b, §4]: bounded, skew-adjoint, commuting, and
`∑ₖₗ gₖₗ RₖRₗ = −(det G)⁻¹`. -/
theorem metricRieszL2_properties (hm0 : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (∀ k (f : L²), ‖metricRieszL2 G k f‖ ≤ √(G⁻¹ k k) / √G.det * ‖f‖) ∧
      (∀ k (f g : L²), ⟪metricRieszL2 G k f, g⟫ = -⟪f, metricRieszL2 G k g⟫) ∧
      (∀ k l (f : L²), metricRieszL2 G k (metricRieszL2 G l f) =
        metricRieszL2 G l (metricRieszL2 G k f)) ∧
      ∀ f : L², ∑ k, ∑ l, (G k l : ℂ) • metricRieszL2 G k (metricRieszL2 G l f) =
        (-((G.det)⁻¹ : ℝ) : ℂ) • f := by
  have hm := measurable_metricRieszSymbol G
  have hb := norm_metricRieszSymbol_le hG
  refine ⟨fun k f => norm_fourierMultiplierL2_le (hm k) (hb k) f, fun k f g => ?_,
    fun k l f => ?_, fun f => ?_⟩
  · exact inner_fourierMultiplierL2_of_conj_eq_neg (hm k) (hb k) (metricRieszSymbol_conj G k) f g
  · exact fourierMultiplierL2_comm (hm k) (hb k) (hm l) (hb l) f
  · have hb2 : ∀ k l ξ, ‖metricRieszSymbol G k ξ * metricRieszSymbol G l ξ‖ ≤
        √(G⁻¹ k k) / √G.det * (√(G⁻¹ l l) / √G.det) := fun k l ξ => by
      rw [norm_mul]
      exact mul_le_mul (hb k ξ) (hb l ξ) (norm_nonneg _) ((norm_nonneg _).trans (hb k ξ))
    have hcomp : ∀ k l, metricRieszL2 G k (metricRieszL2 G l f) = fourierMultiplierL2
        (fun ξ => metricRieszSymbol G k ξ * metricRieszSymbol G l ξ) f := fun k l =>
      fourierMultiplierL2_comp (hm k) (hb k) (hm l) (hb l) f
    have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, hm0⟩ 1, fun h => by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) => v ⟨0, hm0⟩) h⟩⟩
    have h := sum_smul_fourierMultiplierL2_eq_smul (V := EuclideanSpace ℝ (Fin m))
      (Finset.univ : Finset (Fin m × Fin m)) (fun p => (G p.1 p.2 : ℂ))
      (σ := fun p ξ => metricRieszSymbol G p.1 ξ * metricRieszSymbol G p.2 ξ)
      (fun p => (hm p.1).mul (hm p.2)) (fun p => hb2 p.1 p.2)
      (a := -(((G.det)⁻¹ : ℝ) : ℂ)) ((Measure.ae_ne volume 0).mono fun ξ hξ => by
        rw [Finset.univ_product_univ.symm, Finset.sum_product]
        exact sum_metricRieszSymbol_mul hG hξ) f
    rw [Finset.univ_product_univ.symm, Finset.sum_product] at h
    simpa only [hcomp] using h

end ClassicalAnalysis

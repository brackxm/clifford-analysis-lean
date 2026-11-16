/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Complex quaternions in coordinates

The complex quaternions `ℍ_ℂ = ℍ ⊗ ℂ`, with the real quaternions inside them coefficientwise
(`quaternionToComplex`) and the conjugation that also conjugates the complex coefficients,
`ī = −i` (`quaternionConjC`), handled in their complex coordinates `ℂ⁴`: `quaternionCoordC`
(`ℍ → ℂ⁴`), and `ℍ_ℂ ≅ ℂ⁴` (`quaternionCoordCEquiv`, with `quaternionToCoordC` and its inverse
`quaternionOfCoordC` the two linear maps).  In
coordinates the product is a continuous bilinear map (`quaternionMulC`), the conjugation a
continuous antilinear one (`quaternionConjCL`) and `(p, q) ↦ p̄ q` a continuous sesquilinear one
(`quaternionPairingC`), so that the convolution and Plancherel theorems of mathlib apply to
quaternion-valued functions; `|quaternionCoordC q| = |q|` (`norm_quaternionCoordC`).  The integral
of an `ℍ_ℂ`-valued function is taken coordinatewise (`quaternionIntegralC`), and for real
quaternions it is the Bochner integral (`quaternionToComplex_integral`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ClassicalAnalysis

local notation "E4" => EuclideanSpace ℂ (Fin 4)

/-- The real quaternions in the complex quaternions, coefficientwise. -/
def quaternionToComplex : Quaternion ℝ →ₐ[ℝ] Quaternion ℂ where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := by ext <;> simp
  map_mul' p q := by
    ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp
  commutes' r := by ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- **The conjugation of complex quaternions** of the quaternion conjugation together with
`ī = −i` on the complex coefficients. -/
def quaternionConjC (q : Quaternion ℂ) : Quaternion ℂ :=
  ⟨(starRingEnd ℂ) q.re, -(starRingEnd ℂ) q.imI, -(starRingEnd ℂ) q.imJ, -(starRingEnd ℂ) q.imK⟩

/-- The complex coordinates `(re, imI, imJ, imK)` of a real quaternion. -/
def quaternionCoordC : Quaternion ℝ →ₗ[ℝ] EuclideanSpace ℂ (Fin 4) where
  toFun q := WithLp.toLp 2 ![(q.re : ℂ), q.imI, q.imJ, q.imK]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r q := by ext i; fin_cases i <;> simp [Complex.real_smul]

/-- **`ℍ_ℂ ≅ ℂ⁴`**, a complex quaternion and its complex coordinates `(re, imI, imJ, imK)`. -/
def quaternionCoordCEquiv : Quaternion ℂ ≃ₗ[ℂ] E4 where
  toFun q := WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK]
  invFun w := ⟨w 0, w 1, w 2, w 3⟩
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c q := by ext i; fin_cases i <;> simp
  left_inv q := rfl
  right_inv w := by ext i; fin_cases i <;> rfl

/-- The complex coordinates `(re, imI, imJ, imK)` of a complex quaternion. -/
def quaternionToCoordC : Quaternion ℂ →ₗ[ℂ] E4 := quaternionCoordCEquiv.toLinearMap

/-- A complex quaternion from its complex coordinates. -/
def quaternionOfCoordC : E4 →ₗ[ℂ] Quaternion ℂ := quaternionCoordCEquiv.symm.toLinearMap

theorem quaternionCoordCEquiv_apply (q : Quaternion ℂ) :
    quaternionCoordCEquiv q = quaternionToCoordC q := rfl

theorem quaternionCoordCEquiv_symm_apply (w : E4) :
    quaternionCoordCEquiv.symm w = quaternionOfCoordC w := rfl

theorem quaternionOfCoordC_quaternionCoordC (q : Quaternion ℝ) :
    quaternionOfCoordC (quaternionCoordC q) = quaternionToComplex q := rfl

@[simp]
theorem quaternionOfCoordC_quaternionToCoordC (q : Quaternion ℂ) :
    quaternionOfCoordC (quaternionToCoordC q) = q :=
  quaternionCoordCEquiv.symm_apply_apply q

@[simp]
theorem quaternionToCoordC_quaternionOfCoordC (w : E4) :
    quaternionToCoordC (quaternionOfCoordC w) = w :=
  quaternionCoordCEquiv.apply_symm_apply w

theorem quaternionToCoordC_quaternionToComplex (q : Quaternion ℝ) :
    quaternionToCoordC (quaternionToComplex q) = quaternionCoordC q := rfl

/-- `\overline{p q} = q̄ p̄` for complex quaternions. -/
theorem quaternionConjC_mul (p q : Quaternion ℂ) :
    quaternionConjC (p * q) = quaternionConjC q * quaternionConjC p := by
  ext <;> simp [quaternionConjC] <;> ring

theorem quaternionConjC_smul (c : ℂ) (q : Quaternion ℂ) :
    quaternionConjC (c • q) = (starRingEnd ℂ) c • quaternionConjC q := by
  ext <;> simp [quaternionConjC]

theorem quaternionConjC_add (p q : Quaternion ℂ) :
    quaternionConjC (p + q) = quaternionConjC p + quaternionConjC q := by
  ext <;> simp [quaternionConjC] <;> ring

/-- On real quaternions, the conjugation is the quaternion conjugation. -/
theorem quaternionConjC_quaternionToComplex (q : Quaternion ℝ) :
    quaternionConjC (quaternionToComplex q) = quaternionToComplex (star q) := by
  ext <;> simp [quaternionConjC, quaternionToComplex]

/-- The quaternion product in complex coordinates. -/
def quaternionMulC : E4 →L[ℂ] E4 →L[ℂ] E4 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E4 →ₗ[ℂ] E4) ≃ₗ[ℂ] (E4 →L[ℂ] E4)).toLinearMap ∘ₗ
      (((LinearMap.mul ℂ (Quaternion ℂ)).compl₁₂ quaternionOfCoordC quaternionOfCoordC).compr₂
        quaternionToCoordC))

theorem quaternionMulC_apply (v w : E4) :
    quaternionMulC v w = quaternionToCoordC (quaternionOfCoordC v * quaternionOfCoordC w) := rfl

/-- The conjugation in complex coordinates. -/
def quaternionConjCL : E4 →L⋆[ℂ] E4 where
  toFun w := quaternionToCoordC (quaternionConjC (quaternionOfCoordC w))
  map_add' v w := by simp [map_add, quaternionConjC_add]
  map_smul' c w := by simp [map_smul, quaternionConjC_smul]
  cont := by
    let L : E4 →ₗ[ℝ] E4 :=
      { toFun := fun w => quaternionToCoordC (quaternionConjC (quaternionOfCoordC w))
        map_add' := fun v w => by simp [map_add, quaternionConjC_add]
        map_smul' := fun r w => by
          rw [← Complex.coe_smul, map_smul, quaternionConjC_smul, map_smul, Complex.conj_ofReal,
            RingHom.id_apply, Complex.coe_smul] }
    exact L.continuous_of_finiteDimensional

theorem quaternionConjCL_apply (w : E4) :
    quaternionConjCL w = quaternionToCoordC (quaternionConjC (quaternionOfCoordC w)) := rfl

/-- **The quaternionic pairing** `(p, q) ↦ p̄ q` in complex coordinates, a sesquilinear map. -/
def quaternionPairingC : E4 →L⋆[ℂ] E4 →L[ℂ] E4 :=
  quaternionMulC.comp quaternionConjCL

theorem quaternionPairingC_apply (v w : E4) :
    quaternionPairingC v w =
      quaternionToCoordC (quaternionConjC (quaternionOfCoordC v) * quaternionOfCoordC w) := by
  simp [quaternionPairingC, quaternionMulC_apply, quaternionConjCL_apply]

/-- `p q` in coordinates. -/
theorem quaternionCoordC_mul (p q : Quaternion ℝ) :
    quaternionCoordC (p * q) = quaternionMulC (quaternionCoordC p) (quaternionCoordC q) := by
  rw [quaternionMulC_apply, ← quaternionToCoordC_quaternionToComplex, ← quaternionToCoordC_quaternionToComplex,
    ← quaternionToCoordC_quaternionToComplex, map_mul, quaternionOfCoordC_quaternionToCoordC,
    quaternionOfCoordC_quaternionToCoordC]

/-- `p̄ q` in coordinates. -/
theorem quaternionCoordC_star_mul (p q : Quaternion ℝ) :
    quaternionCoordC (star p * q) = quaternionPairingC (quaternionCoordC p) (quaternionCoordC q) := by
  rw [quaternionPairingC_apply, ← quaternionToCoordC_quaternionToComplex, ← quaternionToCoordC_quaternionToComplex,
    ← quaternionToCoordC_quaternionToComplex, quaternionOfCoordC_quaternionToCoordC,
    quaternionOfCoordC_quaternionToCoordC, quaternionConjC_quaternionToComplex, map_mul]

/-- `(s P)‾ (s P) = |s|² |P|²` for `s ∈ ℂ` and a real quaternion `P`. -/
theorem quaternionConjC_smul_mul_smul (s : ℂ) (P : Quaternion ℝ) :
    quaternionConjC (s • quaternionToComplex P) * (s • quaternionToComplex P) =
      ((‖s‖ ^ 2 * Quaternion.normSq P : ℝ) : ℂ) • 1 := by
  have hP : star P * P = Quaternion.normSq P • (1 : Quaternion ℝ) := by
    rw [Quaternion.star_mul_self]
    ext <;> simp
  rw [quaternionConjC_smul, quaternionConjC_quaternionToComplex, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← map_mul, hP, map_smul,
    map_one, ← Complex.coe_smul, smul_smul, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast
  ring_nf

/-- **`\overline{Φ̂ F̂} Φ̂ Ĝ = |Φ̂|² F̄̂ Ĝ`** when `Φ̂ = s P`, `s ∈ ℂ`, `P` a real quaternion. -/
theorem quaternionPairingC_quaternionMulC_smul (s : ℂ) (P : Quaternion ℝ) (v w : E4) :
    quaternionPairingC (quaternionMulC (quaternionToCoordC (s • quaternionToComplex P)) v)
        (quaternionMulC (quaternionToCoordC (s • quaternionToComplex P)) w) =
      ((‖s‖ ^ 2 * Quaternion.normSq P : ℝ) : ℂ) • quaternionPairingC v w := by
  simp only [quaternionPairingC_apply, quaternionMulC_apply, quaternionOfCoordC_quaternionToCoordC]
  rw [quaternionConjC_mul, mul_assoc (quaternionConjC (quaternionOfCoordC v)),
    ← mul_assoc (quaternionConjC (s • quaternionToComplex P)), quaternionConjC_smul_mul_smul,
    smul_mul_assoc, one_mul, mul_smul_comm, map_smul]

/-- `M(r v, r w) = r² M(v, w)` for real `r`. -/
theorem quaternionPairingC_real_smul (r : ℝ) (v w : E4) :
    quaternionPairingC (r • v) (r • w) = (r * r) • quaternionPairingC v w := by
  rw [← Complex.coe_smul, ContinuousLinearMap.map_smulₛₗ, Complex.conj_ofReal,
    ContinuousLinearMap.map_smul_of_tower, FunLike.coe_smul, Pi.smul_apply, Complex.coe_smul, smul_smul]

/-- The conjugation of complex quaternions conjugates the complex coefficients: `ī = −i`. -/
theorem quaternionConjC_I_smul_one : quaternionConjC (Complex.I • 1) = -(Complex.I • 1) := by
  ext <;> simp [quaternionConjC]

/-- The real parts of the complex coordinates, a left inverse of `quaternionCoordC`. -/
def quaternionReCLM : EuclideanSpace ℂ (Fin 4) →L[ℝ] Quaternion ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ⟨(w 0).re, (w 1).re, (w 2).re, (w 3).re⟩
      map_add' := fun v w => by ext <;> simp
      map_smul' := fun r w => by ext <;> simp }

theorem quaternionReCLM_quaternionCoordC (q : Quaternion ℝ) : quaternionReCLM (quaternionCoordC q) = q := by
  ext <;> simp [quaternionReCLM, quaternionCoordC]

theorem quaternionCoordC_injective : Function.Injective quaternionCoordC := fun p q h => by
  rw [← quaternionReCLM_quaternionCoordC p, h, quaternionReCLM_quaternionCoordC]

/-- `quaternionCoordC` as a continuous linear map. -/
def quaternionCoordCLM : Quaternion ℝ →L[ℝ] EuclideanSpace ℂ (Fin 4) :=
  LinearMap.toContinuousLinearMap quaternionCoordC

/-- **The coordinates commute with the integral**, with no integrability hypothesis. -/
theorem quaternionCoordC_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → Quaternion ℝ) :
    quaternionCoordC (∫ x, f x ∂μ) = ∫ x, quaternionCoordC (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · exact (quaternionCoordCLM.integral_comp_comm hf).symm
  · have hnot : ¬ Integrable (fun x => quaternionCoordC (f x)) μ := by
      intro h
      apply hf
      simpa only [quaternionReCLM_quaternionCoordC] using quaternionReCLM.integrable_comp h
    rw [integral_undef hf, integral_undef hnot, map_zero]

/-- The integral of a complex-quaternion-valued function, coordinatewise. -/
def quaternionIntegralC {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → Quaternion ℂ) :
    Quaternion ℂ :=
  quaternionOfCoordC (∫ x, quaternionToCoordC (f x) ∂μ)

/-- The integral of a real-quaternion-valued function, seen in the complex quaternions. -/
theorem quaternionToComplex_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → Quaternion ℝ) :
    quaternionToComplex (∫ x, f x ∂μ) = quaternionIntegralC μ fun x => quaternionToComplex (f x) := by
  rw [quaternionIntegralC]
  simp_rw [quaternionToCoordC_quaternionToComplex]
  rw [← quaternionCoordC_integral, quaternionOfCoordC_quaternionCoordC]

theorem quaternionIntegralC_const_smul {X : Type*} [MeasurableSpace X] (μ : Measure X) (c : ℂ)
    (f : X → Quaternion ℂ) :
    quaternionIntegralC μ (fun x => c • f x) = c • quaternionIntegralC μ f := by
  simp only [quaternionIntegralC, map_smul, integral_smul]

theorem quaternionIntegralC_ofReal_smul_const {X : Type*} [MeasurableSpace X] (μ : Measure X) (r : X → ℝ)
    (q : Quaternion ℂ) :
    quaternionIntegralC μ (fun x => ((r x : ℝ) : ℂ) • q) = (((∫ x, r x ∂μ) : ℝ) : ℂ) • q := by
  simp only [quaternionIntegralC, map_smul]
  rw [integral_smul_const, integral_complex_ofReal, map_smul, quaternionOfCoordC_quaternionToCoordC]

theorem norm_quaternionCoordC (q : Quaternion ℝ) : ‖quaternionCoordC q‖ = ‖q‖ := by
  have h : ‖quaternionCoordC q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    simp [quaternionCoordC, Complex.norm_real, sq_abs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem quaternionIntegralC_congr_Ioi {f g : ℝ → Quaternion ℂ} (h : ∀ a ∈ Set.Ioi (0 : ℝ), f a = g a) :
    quaternionIntegralC (volume.restrict (Set.Ioi 0)) f = quaternionIntegralC (volume.restrict (Set.Ioi 0)) g := by
  rw [quaternionIntegralC, quaternionIntegralC, setIntegral_congr_fun measurableSet_Ioi fun a ha => by rw [h a ha]]

theorem quaternionIntegralC_congr_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → Quaternion ℂ}
    (h : ∀ᵐ x ∂μ, f x = g x) : quaternionIntegralC μ f = quaternionIntegralC μ g := by
  rw [quaternionIntegralC, quaternionIntegralC, integral_congr_ae (h.mono fun x hx => by rw [hx])]

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.Fourier
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Fourier inversion for the hypercomplex Fourier transform

[BDS82, 30.2–30.3, p. 246]. For `e` with `e² = −1` (`e = eⱼ` in the source) the hypercomplex
Fourier transform in one variable is

`F_e φ(x) = ∫ exp(t x e) φ(t) dt`,   `exp(s e) = cos s + e sin s`   (`lineFourier`),

and it is inverted by `φ(t) = (2π)⁻¹ ∫ exp(−t x e) F_e φ(x) dx` (`lineFourier_inversion`,
`lineFourier_inversion_standardBasisVector`) for `φ` continuous and integrable with integrable
cosine and sine transforms. As in the source, the proof reduces to the classical inversion formula:
with `J` left multiplication by `e`, `J² = −1`, `F_e φ = C φ + J S φ` (`lineFourier_eq`) in the
cosine and sine transforms `C`, `S` (`cosTransform`, `sinTransform`), and mathlib's Fourier
inversion (`Continuous.fourierInv_fourier_eq`) for `𝓕 f(w) = C f(2π w) − i S f(2π w)`
(`fourier_ofReal_eq`) gives `(2π)⁻¹ ∫ (cos(t x) C f(x) + sin(t x) S f(x)) dx = f(t)` and
`∫ (sin(t x) C f(x) − cos(t x) S f(x)) dx = 0` (`cos_sin_inversion`, `cos_sin_inversion_vector`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform Real

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The cosine transform `C f(x) = ∫ cos(t x) f(t) dt`. -/
def cosTransform {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) (x : ℝ) : V :=
  ∫ t, Real.cos (t * x) • f t

/-- The sine transform `S f(x) = ∫ sin(t x) f(t) dt`. -/
def sinTransform {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) (x : ℝ) : V :=
  ∫ t, Real.sin (t * x) • f t

theorem integrable_cos_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    (hf : Integrable f) (x : ℝ) : Integrable fun t => Real.cos (t * x) • f t :=
  hf.bdd_smul 1 (by fun_prop : Continuous fun t => Real.cos (t * x)).aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using Real.abs_cos_le_one (t * x))

theorem integrable_sin_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    (hf : Integrable f) (x : ℝ) : Integrable fun t => Real.sin (t * x) • f t :=
  hf.bdd_smul 1 (by fun_prop : Continuous fun t => Real.sin (t * x)).aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using Real.abs_sin_le_one (t * x))

/-- The Fourier transform of a real function through its cosine and sine transforms:
`𝓕 f(w) = C f(2π w) − i S f(2π w)`. -/
theorem fourier_ofReal_eq {f : ℝ → ℝ} (hf : Integrable f) (w : ℝ) :
    𝓕 (fun t => (f t : ℂ)) w =
      ((cosTransform f (2 * π * w) : ℝ) : ℂ) - ((sinTransform f (2 * π * w) : ℝ) : ℂ) * I := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ v : ℝ, Complex.exp (↑(-2 * π * v * w) * I) • (f v : ℂ) =
      ((Real.cos (v * (2 * π * w)) • f v : ℝ) : ℂ) -
        ((Real.sin (v * (2 * π * w)) • f v : ℝ) : ℂ) * I := fun v => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [smul_eq_mul, Complex.ofReal_mul]
    rw [show -2 * π * v * w = -(v * (2 * π * w)) by ring, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp_rw [h1]
  rw [integral_sub, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  · rfl
  · exact (integrable_cos_smul hf _).ofReal
  · exact ((integrable_sin_smul hf _).ofReal).mul_const _

/-- **Fourier inversion through cosine and sine transforms**: for `f` real, continuous and
integrable with `C f`, `S f` integrable,
`(2π)⁻¹ ∫ (cos(t x) C f(x) + sin(t x) S f(x)) dx = f(t)` and
`∫ (sin(t x) C f(x) − cos(t x) S f(x)) dx = 0`. -/
theorem cos_sin_inversion {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f)
    (hC : Integrable (cosTransform f)) (hS : Integrable (sinTransform f)) (t : ℝ) :
    (2 * π)⁻¹ * ∫ x, (Real.cos (x * t) • cosTransform f x + Real.sin (x * t) • sinTransform f x) =
        f t ∧
      ∫ x, (Real.sin (x * t) • cosTransform f x - Real.cos (x * t) • sinTransform f x) = 0 := by
  set g : ℝ → ℂ := fun t => (f t : ℂ)
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hFg : 𝓕 g = fun w => ((cosTransform f (2 * π * w) : ℝ) : ℂ) -
      ((sinTransform f (2 * π * w) : ℝ) : ℂ) * I := funext fun w => fourier_ofReal_eq hf w
  have hgi : Integrable (𝓕 g) := by
    rw [hFg]
    exact (hC.comp_mul_left' h2π).ofReal.sub ((hS.comp_mul_left' h2π).ofReal.mul_const I)
  have hcg : Continuous g := continuous_ofReal.comp hc
  have hig : Integrable g := hf.ofReal
  have hinv := congrFun (hcg.fourierInv_fourier_eq hig hgi) t
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, hFg] at hinv
  set H : ℝ → ℂ := fun x => Complex.exp (↑(x * t) * I) •
    (((cosTransform f x : ℝ) : ℂ) - ((sinTransform f x : ℝ) : ℂ) * I)
  have hH : (fun w : ℝ => Complex.exp (↑(-2 * π * w * -t) * I) •
      (((cosTransform f (2 * π * w) : ℝ) : ℂ) - ((sinTransform f (2 * π * w) : ℝ) : ℂ) * I)) =
      fun w => H (2 * π * w) := by
    funext w
    simp only [H]
    congr 3
    ring_nf
  rw [hH, Measure.integral_comp_mul_left H (2 * π)] at hinv
  have hHe : H = fun x => ((Real.cos (x * t) • cosTransform f x +
      Real.sin (x * t) • sinTransform f x : ℝ) : ℂ) +
      ((Real.sin (x * t) • cosTransform f x - Real.cos (x * t) • sinTransform f x : ℝ) : ℂ) *
        I := by
    funext x
    simp only [H, smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hA : Integrable fun x => Real.cos (x * t) • cosTransform f x +
      Real.sin (x * t) • sinTransform f x :=
    (integrable_cos_smul hC t).add (integrable_sin_smul hS t)
  have hB : Integrable fun x => Real.sin (x * t) • cosTransform f x -
      Real.cos (x * t) • sinTransform f x :=
    (integrable_sin_smul hC t).sub (integrable_cos_smul hS t)
  have hA' : Integrable fun x : ℝ => ((Real.cos (x * t) • cosTransform f x +
      Real.sin (x * t) • sinTransform f x : ℝ) : ℂ) := hA.ofReal
  have hB' : Integrable fun x : ℝ => ((Real.sin (x * t) • cosTransform f x -
      Real.cos (x * t) • sinTransform f x : ℝ) : ℂ) * I := hB.ofReal.mul_const I
  rw [hHe] at hinv
  beta_reduce at hinv
  rw [integral_add hA' hB', integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal] at hinv
  have habs : |(2 * π)⁻¹| = (2 * π)⁻¹ := abs_of_pos (by positivity)
  rw [habs] at hinv
  have hre := congrArg Complex.re hinv
  have him := congrArg Complex.im hinv
  simp only [Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, g,
    smul_eq_mul] at hre him
  simp only [mul_zero, sub_zero, add_zero, mul_one, zero_add] at hre him
  simp only [smul_eq_mul] at hre him ⊢
  refine ⟨hre, ?_⟩
  have hpos : (2 * π)⁻¹ ≠ 0 := by positivity
  exact (mul_eq_zero.1 him).resolve_left hpos

section Vector

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem map_cosTransform (ℓ : V →L[ℝ] ℝ) {f : ℝ → V} (hf : Integrable f) (x : ℝ) :
    ℓ (cosTransform f x) = cosTransform (fun t => ℓ (f t)) x := by
  rw [cosTransform, ← ℓ.integral_comp_comm (integrable_cos_smul hf x), cosTransform]
  simp only [map_smul]

theorem map_sinTransform (ℓ : V →L[ℝ] ℝ) {f : ℝ → V} (hf : Integrable f) (x : ℝ) :
    ℓ (sinTransform f x) = sinTransform (fun t => ℓ (f t)) x := by
  rw [sinTransform, ← ℓ.integral_comp_comm (integrable_sin_smul hf x), sinTransform]
  simp only [map_smul]

/-- **Fourier inversion through cosine and sine transforms, vector-valued**: for `f` continuous
and integrable with `C f`, `S f` integrable,
`(2π)⁻¹ ∫ (cos(t x) C f(x) + sin(t x) S f(x)) dx = f(t)` and
`∫ (sin(t x) C f(x) − cos(t x) S f(x)) dx = 0`. -/
theorem cos_sin_inversion_vector {f : ℝ → V} (hc : Continuous f) (hf : Integrable f)
    (hC : Integrable (cosTransform f)) (hS : Integrable (sinTransform f)) (t : ℝ) :
    (2 * π)⁻¹ • ∫ x, (Real.cos (x * t) • cosTransform f x + Real.sin (x * t) • sinTransform f x) =
        f t ∧
      ∫ x, (Real.sin (x * t) • cosTransform f x - Real.cos (x * t) • sinTransform f x) = 0 := by
  have hA : Integrable fun x => Real.cos (x * t) • cosTransform f x +
      Real.sin (x * t) • sinTransform f x :=
    (integrable_cos_smul hC t).add (integrable_sin_smul hS t)
  have hB : Integrable fun x => Real.sin (x * t) • cosTransform f x -
      Real.cos (x * t) • sinTransform f x :=
    (integrable_sin_smul hC t).sub (integrable_cos_smul hS t)
  have hℓ : ∀ ℓ : V →L[ℝ] ℝ,
      (2 * π)⁻¹ * ∫ x, (Real.cos (x * t) • cosTransform (fun s => ℓ (f s)) x +
      Real.sin (x * t) • sinTransform (fun s => ℓ (f s)) x) = ℓ (f t) ∧
      ∫ x, (Real.sin (x * t) • cosTransform (fun s => ℓ (f s)) x -
        Real.cos (x * t) • sinTransform (fun s => ℓ (f s)) x) = 0 := fun ℓ => by
    refine cos_sin_inversion (ℓ.continuous.comp hc) (ℓ.integrable_comp hf) ?_ ?_ t
    · have := ℓ.integrable_comp hC
      exact this.congr (Eventually.of_forall fun x => map_cosTransform ℓ hf x)
    · have := ℓ.integrable_comp hS
      exact this.congr (Eventually.of_forall fun x => map_sinTransform ℓ hf x)
  have hcomm : ∀ ℓ : V →L[ℝ] ℝ, ∀ x, ℓ (Real.cos (x * t) • cosTransform f x +
      Real.sin (x * t) • sinTransform f x) = Real.cos (x * t) • cosTransform (fun s => ℓ (f s)) x +
      Real.sin (x * t) • sinTransform (fun s => ℓ (f s)) x := fun ℓ x => by
    rw [map_add, map_smul, map_smul, map_cosTransform ℓ hf, map_sinTransform ℓ hf]
  have hcomm' : ∀ ℓ : V →L[ℝ] ℝ, ∀ x, ℓ (Real.sin (x * t) • cosTransform f x -
      Real.cos (x * t) • sinTransform f x) = Real.sin (x * t) • cosTransform (fun s => ℓ (f s)) x -
      Real.cos (x * t) • sinTransform (fun s => ℓ (f s)) x := fun ℓ x => by
    rw [map_sub, map_smul, map_smul, map_cosTransform ℓ hf, map_sinTransform ℓ hf]
  refine ⟨(SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_,
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_⟩
  · rw [map_smul, ← ℓ.integral_comp_comm hA, smul_eq_mul]
    simp_rw [hcomm ℓ]
    exact (hℓ ℓ).1
  · rw [← ℓ.integral_comp_comm hB, map_zero]
    simp_rw [hcomm' ℓ]
    exact (hℓ ℓ).2

end Vector

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The hypercomplex Fourier transform in one variable** [BDS82, 30.2, p. 246]: for `e` with
`e² = −1`, `F_e φ(x) = ∫ exp(t x e) φ(t) dt`, `exp(s e) = cos s + e sin s`, in coordinates. -/
def lineFourier (e : EuclideanCliffordAlgebra n) (u : ℝ → EuclideanCliffordCoordinates n)
    (x : ℝ) : EuclideanCliffordCoordinates n :=
  ∫ t, 𝔈 ((Real.cos (t * x) • (1 : EuclideanCliffordAlgebra n) + Real.sin (t * x) • e) *
    (𝔈).symm (u t))

theorem lineFourier_eq (e : EuclideanCliffordAlgebra n) {u : ℝ → EuclideanCliffordCoordinates n}
    (hu : Integrable u) (x : ℝ) :
    lineFourier e u x = cosTransform u x + cliffordMulCoord n (𝔈 e) (sinTransform u x) := by
  have h : ∀ t, 𝔈 ((Real.cos (t * x) • (1 : EuclideanCliffordAlgebra n) + Real.sin (t * x) • e) *
      (𝔈).symm (u t)) = Real.cos (t * x) • u t +
        cliffordMulCoord n (𝔈 e) (Real.sin (t * x) • u t) := fun t => by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_add, map_smul, map_smul,
      LinearEquiv.apply_symm_apply, map_smul, cliffordMulCoord_apply_coords,
      LinearEquiv.symm_apply_apply]
  simp only [lineFourier, h]
  rw [integral_add (integrable_cos_smul hu x)
    ((cliffordMulCoord n (𝔈 e)).integrable_comp (integrable_sin_smul hu x)),
    (cliffordMulCoord n (𝔈 e)).integral_comp_comm (integrable_sin_smul hu x)]
  rfl

/-- **Fourier inversion for the hypercomplex Fourier transform** [BDS82, 30.3, p. 246]: for `e`
with `e² = −1` and `φ` continuous and integrable with integrable cosine and sine transforms,
`φ(t) = (2π)⁻¹ ∫ exp(−t x e) F_e φ(x) dx`. -/
theorem lineFourier_inversion {e : EuclideanCliffordAlgebra n} (he : e * e = -1)
    {u : ℝ → EuclideanCliffordCoordinates n} (hc : Continuous u) (hu : Integrable u)
    (hC : Integrable (cosTransform u)) (hS : Integrable (sinTransform u)) (t : ℝ) :
    (2 * π)⁻¹ • ∫ x, 𝔈 ((Real.cos (x * t) • (1 : EuclideanCliffordAlgebra n) -
      Real.sin (x * t) • e) * (𝔈).symm (lineFourier e u x)) = u t := by
  set J := cliffordMulCoord n (𝔈 e)
  have hJJ : ∀ v, J (J v) = -v := fun v => by
    simp only [J, cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, ← mul_assoc, he,
      neg_one_mul, map_neg, LinearEquiv.apply_symm_apply]
  have hpt : ∀ x, 𝔈 ((Real.cos (x * t) • (1 : EuclideanCliffordAlgebra n) -
      Real.sin (x * t) • e) * (𝔈).symm (lineFourier e u x)) =
      (Real.cos (x * t) • cosTransform u x + Real.sin (x * t) • sinTransform u x) -
        J (Real.sin (x * t) • cosTransform u x - Real.cos (x * t) • sinTransform u x) := fun x => by
    rw [lineFourier_eq e hu x, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_sub, map_smul,
      map_smul, LinearEquiv.apply_symm_apply]
    have hJ : 𝔈 (e * (𝔈).symm (cosTransform u x + J (sinTransform u x))) =
        J (cosTransform u x) + J (J (sinTransform u x)) := by
      rw [← map_add]
      simp only [J, cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply]
    rw [hJ, hJJ, map_sub, map_smul, map_smul]
    module
  have hA : Integrable fun x => Real.cos (x * t) • cosTransform u x +
      Real.sin (x * t) • sinTransform u x :=
    (integrable_cos_smul hC t).add (integrable_sin_smul hS t)
  have hB : Integrable fun x => Real.sin (x * t) • cosTransform u x -
      Real.cos (x * t) • sinTransform u x :=
    (integrable_sin_smul hC t).sub (integrable_cos_smul hS t)
  simp only [hpt]
  rw [integral_sub hA (J.integrable_comp hB), J.integral_comp_comm hB,
    (cos_sin_inversion_vector hc hu hC hS t).2, map_zero, sub_zero]
  exact (cos_sin_inversion_vector hc hu hC hS t).1

/-- **Fourier inversion for the partial transform `F_j`** [BDS82, 30.3, p. 246]: with `e = eⱼ`,
`φ(t) = (2π)⁻¹ ∫ exp(−t x eⱼ) F_j φ(x) dx`. -/
theorem lineFourier_inversion_standardBasisVector (j : Fin n)
    {u : ℝ → EuclideanCliffordCoordinates n} (hc : Continuous u) (hu : Integrable u)
    (hC : Integrable (cosTransform u)) (hS : Integrable (sinTransform u)) (t : ℝ) :
    (2 * π)⁻¹ • ∫ x, 𝔈 ((Real.cos (x * t) • (1 : EuclideanCliffordAlgebra n) -
      Real.sin (x * t) • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) *
        (𝔈).symm (lineFourier (CliffordAlgebra.ι (euclideanQuadraticForm n)
          (standardBasisVector j)) u x)) = u t :=
  lineFourier_inversion (by rw [CliffordAlgebra.ι_sq_scalar,
    euclideanQuadraticForm_standardBasisVector, map_neg, map_one]) hc hu hC hS t

end CliffordAnalysis

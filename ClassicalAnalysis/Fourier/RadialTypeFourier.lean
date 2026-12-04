/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# The Fourier transform of a function of radial type

A function of radial type `ψ(x) = A(|x|) + x B(|x|)` on a Euclidean space `V` has the Fourier
transform `ψ̂(u) = ∫ e^{−i⟨x, u⟩} ψ(x) dx` of radial type again [BS00, §2.2].  In coordinates free
of any Clifford algebra this says:

* `radialScalarHat_map`, `radialScalarHat_eq_of_norm_eq` — the scalar part
  `S(u) = ∫ e^{−i⟨x, u⟩} A(|x|) dx` is invariant under the linear isometries, hence radial;
* `radialVectorPairing_eq` — the vector part, paired with `w`,
  `P(u, w) = ∫ e^{−i⟨x, u⟩} B(|x|) ⟨x, w⟩ dx`, is `c(u) ⟨u, w⟩` with `c(u) = P(u, u)/|u|²`
  (the components orthogonal to `u` vanish by a reflection);
* `radialVectorCoeff_eq_of_norm_eq` — `c` is radial;
* `exists_radialType_hat` — `S(u) = A'(|u|)`, `P(u, w) = B'(|u|) ⟨u, w⟩`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter
open scoped RealInnerProductSpace

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The scalar part `S(u) = ∫ e^{−i⟨x, u⟩} A(|x|) dx`. -/
def radialScalarHat (A : ℝ → ℂ) (u : V) : ℂ :=
  ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) * A ‖x‖

/-- The vector part paired with `w`: `P(u, w) = ∫ e^{−i⟨x, u⟩} B(|x|) ⟨x, w⟩ dx`. -/
def radialVectorPairing (B : ℝ → ℂ) (u w : V) : ℂ :=
  ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) * (B ‖x‖ * ⟪x, w⟫)

/-- `S(R u) = S(u)` for a linear isometry `R`. -/
theorem radialScalarHat_map (A : ℝ → ℂ) (R : V ≃ₗᵢ[ℝ] V) (u : V) :
    radialScalarHat A (R u) = radialScalarHat A u := by
  rw [radialScalarHat, radialScalarHat,
    ← (R.measurePreserving).integral_comp R.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map]

/-- `P(R u, R w) = P(u, w)` for a linear isometry `R`. -/
theorem radialVectorPairing_map (B : ℝ → ℂ) (R : V ≃ₗᵢ[ℝ] V) (u w : V) :
    radialVectorPairing B (R u) (R w) = radialVectorPairing B u w := by
  rw [radialVectorPairing, radialVectorPairing,
    ← (R.measurePreserving).integral_comp R.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map]

/-- **The scalar part is radial**: `S(u) = S(u')` for `|u| = |u'|`. -/
theorem radialScalarHat_eq_of_norm_eq (A : ℝ → ℂ) {u u' : V} (h : ‖u‖ = ‖u'‖) :
    radialScalarHat A u = radialScalarHat A u' := by
  rw [← Submodule.reflection_sub h, radialScalarHat_map]

theorem radialVectorPairing_neg (B : ℝ → ℂ) (u w : V) :
    radialVectorPairing B u (-w) = -radialVectorPairing B u w := by
  rw [radialVectorPairing, radialVectorPairing, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_neg_right]
  push_cast
  ring

/-- **The components orthogonal to `u` vanish**: `P(u, v) = 0` for `⟨u, v⟩ = 0`. -/
theorem radialVectorPairing_eq_zero_of_inner_eq_zero (B : ℝ → ℂ) {u v : V} (h : ⟪u, v⟫ = 0) :
    radialVectorPairing B u v = 0 := by
  set R := Submodule.reflection (ℝ ∙ v)ᗮ
  have hu : R u = u := Submodule.reflection_mem_subspace_eq_self
    ((Submodule.mem_orthogonal_singleton_iff_inner_right).2 (by rw [real_inner_comm]; exact h))
  have hv : R v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have h2 := radialVectorPairing_map B R u v
  rw [hu, hv, radialVectorPairing_neg] at h2
  linear_combination -h2 / 2

theorem integrable_radialVectorPairing {B : ℝ → ℂ} {w : V}
    (hB : Integrable fun x : V => B ‖x‖ * (⟪x, w⟫ : ℂ)) (u : V) :
    Integrable fun x : V => Complex.exp (-(Complex.I * ⟪x, u⟫)) * (B ‖x‖ * ⟪x, w⟫) := by
  have hc : Continuous fun x : V => Complex.exp (-(Complex.I * ⟪x, u⟫)) := by fun_prop
  refine hB.norm.mono' (hc.aestronglyMeasurable.mul hB.1) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, show -(Complex.I * ⟪x, u⟫) = ((-⟪x, u⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **The vector part is parallel to `u`**: `P(u, w) = c(u) ⟨u, w⟩`, `c(u) = P(u, u)/|u|²`. -/
theorem radialVectorPairing_eq {B : ℝ → ℂ} (hB : ∀ w : V, Integrable fun x : V => B ‖x‖ * (⟪x, w⟫ : ℂ))
    (u w : V) :
    radialVectorPairing B u w = radialVectorPairing B u u / (‖u‖ ^ 2 : ℝ) * ⟪u, w⟫ := by
  by_cases hu : u = 0
  · subst hu
    rw [radialVectorPairing_eq_zero_of_inner_eq_zero B (inner_zero_left w)]
    simp
  have hn : (‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  set a : ℝ := ⟪u, w⟫ / ‖u‖ ^ 2
  set v : V := w - a • u
  have hv : ⟪u, v⟫ = 0 := by
    simp only [v, a, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hw : w = a • u + v := by simp [v]
  have hadd : radialVectorPairing B u (a • u + v) = a * radialVectorPairing B u u + radialVectorPairing B u v := by
    rw [radialVectorPairing, radialVectorPairing, radialVectorPairing, ← integral_const_mul, ← integral_add
      ((integrable_radialVectorPairing (hB u) u).const_mul _) (integrable_radialVectorPairing (hB v) u)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_add_right, inner_smul_right]
    push_cast
    ring
  rw [hw, hadd, radialVectorPairing_eq_zero_of_inner_eq_zero B hv, add_zero, ← hw]
  simp only [a]
  push_cast
  field_simp

/-- The coefficient `c(u) = P(u, u)/|u|²` of the vector part. -/
def radialVectorCoeff (B : ℝ → ℂ) (u : V) : ℂ :=
  radialVectorPairing B u u / (‖u‖ ^ 2 : ℝ)

/-- **The coefficient is radial**: `c(u) = c(u')` for `|u| = |u'|`. -/
theorem radialVectorCoeff_eq_of_norm_eq (B : ℝ → ℂ) {u u' : V} (h : ‖u‖ = ‖u'‖) :
    radialVectorCoeff B u = radialVectorCoeff B u' := by
  rw [radialVectorCoeff, radialVectorCoeff, ← Submodule.reflection_sub h, radialVectorPairing_map,
    LinearIsometryEquiv.norm_map]

/-- **The Fourier transform of a function of radial type is of radial type** [BS00, §2.2]:
`S(u) = A'(|u|)` and `P(u, w) = B'(|u|) ⟨u, w⟩`. -/
theorem exists_radialType_hat [Nontrivial V] (A B : ℝ → ℂ)
    (hB : ∀ w : V, Integrable fun x : V => B ‖x‖ * (⟪x, w⟫ : ℂ)) :
    ∃ A' B' : ℝ → ℂ, ∀ u : V, radialScalarHat A u = A' ‖u‖ ∧
      ∀ w, radialVectorPairing B u w = B' ‖u‖ * ⟪u, w⟫ := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : V)
  set e : V := ‖e₀‖⁻¹ • e₀
  have hne : ∀ u : V, ‖u‖ = ‖‖u‖ • e‖ := fun u => by
    simp [e, norm_smul, norm_ne_zero_iff.2 he₀]
  refine ⟨fun r => radialScalarHat A (r • e), fun r => radialVectorCoeff B (r • e), fun u => ⟨?_, fun w => ?_⟩⟩
  · exact radialScalarHat_eq_of_norm_eq A (hne u)
  · rw [radialVectorPairing_eq hB, ← radialVectorCoeff, radialVectorCoeff_eq_of_norm_eq B (hne u)]

end ClassicalAnalysis

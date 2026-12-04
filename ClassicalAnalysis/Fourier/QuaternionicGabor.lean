/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.GaborFilters
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# The quaternionic Fourier transform and the quaternionic Gabor filters of Bülow and Sommer

For signals `f : ℝ² → ℍ`, as [BDeSS06e, §5.2.1] recalls them:

* `quatExpI θ = e^{iθ}`, `quatExpJ θ = e^{jθ}` in `ℍ`, the quaternion exponentials of `θi` and `θj`
  (`quatExpI_eq_exp`, `quatExpJ_eq_exp`);
* `quatFourier f u = ∫ e^{−2πiu₁x₁} f(x) e^{−2πju₂x₂} dx` — **the quaternionic Fourier transform**;
* `quatGabor N σ λ u₀` — **the quaternionic Gabor filter** `g(x) e^{i2πu₀₁x₁} e^{j2πu₀₂x₂}`,
  `g(x) = N e^{−(x₁² + (λx₂)²)/(2σ²)}`, `λ` the aspect ratio;
* `quatFourier_quatGabor` — **its transfer function**: for the amplitude normalized `N = λ/(2πσ²)`,
  `F^q[h^q](u) = e^{−2π²σ²((u₁ − u₀₁)² + (u₂ − u₀₂)²/λ²)}`, a shifted Gaussian.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex Quaternion

namespace ClassicalAnalysis

/-- `z ↦ re z + (im z) j`, the real-linear embedding of `ℂ` into `ℍ` sending `i` to `j`. -/
def complexToQuatJ : ℂ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ⟨z.re, 0, z.im, 0⟩
      map_add' := fun z w => by ext <;> simp
      map_smul' := fun r z => by ext <;> simp }

theorem complexToQuatJ_apply (z : ℂ) : complexToQuatJ z = ⟨z.re, 0, z.im, 0⟩ := rfl

/-- `e^{iθ} = cos θ + i sin θ` in `ℍ`. -/
def quatExpI (θ : ℝ) : ℍ[ℝ] := Quaternion.ofComplex (cexp (θ * I))

/-- `e^{jθ} = cos θ + j sin θ` in `ℍ`. -/
def quatExpJ (θ : ℝ) : ℍ[ℝ] := complexToQuatJ (cexp (θ * I))

theorem quatExpI_eq (θ : ℝ) : quatExpI θ = ⟨Real.cos θ, Real.sin θ, 0, 0⟩ := by
  show ((cexp (θ * I) : ℂ) : ℍ[ℝ]) = _
  ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem quatExpJ_eq (θ : ℝ) : quatExpJ θ = ⟨Real.cos θ, 0, Real.sin θ, 0⟩ := by
  rw [quatExpJ, complexToQuatJ_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem exp_smul_imaginary (θ : ℝ) {q : ℍ[ℝ]} (hq : q.re = 0) (hq1 : ‖q‖ = 1) :
    NormedSpace.exp (θ • q) = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • q := by
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [hq])]
  rw [norm_smul, hq1, mul_one, Real.norm_eq_abs, smul_smul]
  rcases lt_trichotomy θ 0 with h | h | h
  · have hθ := h.ne
    rw [abs_of_neg h, Real.cos_neg, Real.sin_neg]
    congr 2
    field_simp
  · simp [h]
  · have hθ := h.ne'
    rw [abs_of_pos h]
    congr 2
    field_simp

/-- **`e^{iθ}` is the quaternion exponential of `θi`**. -/
theorem norm_eq_one_of_normSq {q : ℍ[ℝ]} (h : Quaternion.normSq q = 1) : ‖q‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

theorem quatExpI_eq_exp (θ : ℝ) : quatExpI θ = NormedSpace.exp (θ • (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) := by
  rw [exp_smul_imaginary θ rfl (norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num))]
  rw [quatExpI_eq]; ext <;> simp

/-- **`e^{jθ}` is the quaternion exponential of `θj`**. -/
theorem quatExpJ_eq_exp (θ : ℝ) : quatExpJ θ = NormedSpace.exp (θ • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) := by
  rw [exp_smul_imaginary θ rfl (norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num))]
  rw [quatExpJ_eq]; ext <;> simp

theorem quatExpI_mul (α β : ℝ) : quatExpI α * quatExpI β = quatExpI (α + β) := by
  rw [quatExpI, quatExpI, quatExpI, ← map_mul, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem quatExpJ_mul (α β : ℝ) : quatExpJ α * quatExpJ β = quatExpJ (α + β) := by
  rw [quatExpJ_eq, quatExpJ_eq, quatExpJ_eq, Real.cos_add, Real.sin_add]
  ext <;> simp <;> ring

/-- **The quaternionic Fourier transform** `F^q[f](u) = ∫ e^{−2πiu₁x₁} f(x) e^{−2πju₂x₂} dx`. -/
def quatFourier (f : ℝ × ℝ → ℍ[ℝ]) (u : ℝ × ℝ) : ℍ[ℝ] :=
  ∫ x : ℝ × ℝ, quatExpI (-(2 * π * u.1 * x.1)) * f x * quatExpJ (-(2 * π * u.2 * x.2))

/-- **The quaternionic Gabor filter** `h^q(x) = g(x) e^{i2πu₀₁x₁} e^{j2πu₀₂x₂}`,
`g(x) = N e^{−(x₁² + (λx₂)²)/(2σ²)}`. -/
def quatGabor (N σ asp : ℝ) (u₀ : ℝ × ℝ) (x : ℝ × ℝ) : ℍ[ℝ] :=
  ((N * Real.exp (-(x.1 ^ 2 + (asp * x.2) ^ 2) / (2 * σ ^ 2)) : ℝ) : ℍ[ℝ]) *
    quatExpI (2 * π * u₀.1 * x.1) * quatExpJ (2 * π * u₀.2 * x.2)

theorem integrable_gauss_cexp {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    Integrable fun x : ℝ => ((Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp (-(ω * x : ℝ) * I) := by
  have h := integrable_gaborGauss_cexp hσ 1 (-ω)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [one_mul]
  congr 2; push_cast; ring

/-- `∫ ofComplex ∘ F = ofComplex (∫ F)`. -/
theorem integral_ofComplex {F : ℝ → ℂ} (hF : Integrable F) :
    ∫ t, Quaternion.ofComplex (F t) = Quaternion.ofComplex (∫ t, F t) :=
  (LinearMap.toContinuousLinearMap (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]).toLinearMap).integral_comp_comm hF

/-- `∫ complexToQuatJ ∘ F = complexToQuatJ (∫ F)`. -/
theorem integral_complexToQuatJ {F : ℝ → ℂ} (hF : Integrable F) :
    ∫ t, complexToQuatJ (F t) = complexToQuatJ (∫ t, F t) :=
  complexToQuatJ.integral_comp_comm hF

theorem complexToQuatJ_ofReal_mul (r : ℝ) (z : ℂ) :
    complexToQuatJ ((r : ℂ) * z) = (r : ℍ[ℝ]) * complexToQuatJ z := by
  ext <;> simp [complexToQuatJ_apply]

theorem ofComplex_ofReal_mul (r : ℝ) (z : ℂ) :
    Quaternion.ofComplex ((r : ℂ) * z) = (r : ℍ[ℝ]) * Quaternion.ofComplex z := by
  rw [map_mul]; rfl

/-- **The transfer function of the quaternionic Gabor filter**: for `σ, λ > 0` and the amplitude normalized
`N = λ/(2πσ²)`, `F^q[h^q](u) = exp(−2π²σ²((u₁ − u₀₁)² + (u₂ − u₀₂)²/λ²))`. -/
theorem quatFourier_quatGabor {σ asp : ℝ} (hσ : 0 < σ) (hasp : 0 < asp) (u₀ u : ℝ × ℝ) :
    quatFourier (quatGabor (asp / (2 * π * σ ^ 2)) σ asp u₀) u =
      ((Real.exp (-(2 * π ^ 2 * σ ^ 2 * ((u.1 - u₀.1) ^ 2 + (u.2 - u₀.2) ^ 2 / asp ^ 2))) : ℝ) : ℍ[ℝ]) := by
  have hσ' : 0 < σ / asp := div_pos hσ hasp
  set N := asp / (2 * π * σ ^ 2) with hN
  set ω₁ := 2 * π * (u.1 - u₀.1)
  set ω₂ := 2 * π * (u.2 - u₀.2)
  set F₁ : ℝ → ℂ := fun t => ((Real.exp (-t ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp (-(ω₁ * t : ℝ) * I)
  set F₂ : ℝ → ℂ := fun t => ((Real.exp (-t ^ 2 / (2 * (σ / asp) ^ 2)) : ℝ) : ℂ) * cexp (-(ω₂ * t : ℝ) * I)
  set A : ℝ → ℍ[ℝ] := fun t => Quaternion.ofComplex ((N : ℂ) * F₁ t)
  set B : ℝ → ℍ[ℝ] := fun t => complexToQuatJ (F₂ t)
  have c1 : ∀ (r : ℝ) (q : ℍ[ℝ]), q * (r : ℍ[ℝ]) = (r : ℍ[ℝ]) * q := fun r q =>
    (Quaternion.coe_commutes r q).symm
  have hK : ∀ x : ℝ × ℝ, quatExpI (-(2 * π * u.1 * x.1)) * quatGabor N σ asp u₀ x *
      quatExpJ (-(2 * π * u.2 * x.2)) = A x.1 * B x.2 := by
    intro x
    have hA : A x.1 = ((N * Real.exp (-x.1 ^ 2 / (2 * σ ^ 2)) : ℝ) : ℍ[ℝ]) * quatExpI (-(ω₁ * x.1)) := by
      simp only [A, F₁, ← mul_assoc]
      rw [show ((N : ℂ) * ((Real.exp (-x.1 ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)) =
        (((N * Real.exp (-x.1 ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ) by push_cast; ring, ofComplex_ofReal_mul]
      rw [quatExpI]; congr 3; push_cast; ring
    have hB : B x.2 = ((Real.exp (-x.2 ^ 2 / (2 * (σ / asp) ^ 2)) : ℝ) : ℍ[ℝ]) * quatExpJ (-(ω₂ * x.2)) := by
      simp only [B, F₂]
      rw [complexToQuatJ_ofReal_mul, quatExpJ]; congr 3; push_cast; ring
    have hg : ((N * Real.exp (-(x.1 ^ 2 + (asp * x.2) ^ 2) / (2 * σ ^ 2)) : ℝ) : ℍ[ℝ]) =
        ((N * Real.exp (-x.1 ^ 2 / (2 * σ ^ 2)) : ℝ) : ℍ[ℝ]) *
          ((Real.exp (-x.2 ^ 2 / (2 * (σ / asp) ^ 2)) : ℝ) : ℍ[ℝ]) := by
      rw [← Quaternion.coe_mul, mul_assoc, ← Real.exp_add]
      congr 3
      field_simp
      ring
    rw [hA, hB, quatGabor, hg]
    have e1 : quatExpI (-(ω₁ * x.1)) = quatExpI (-(2 * π * u.1 * x.1)) * quatExpI (2 * π * u₀.1 * x.1) := by
      rw [quatExpI_mul]; congr 1; simp only [ω₁]; ring
    have e2 : quatExpJ (-(ω₂ * x.2)) = quatExpJ (2 * π * u₀.2 * x.2) * quatExpJ (-(2 * π * u.2 * x.2)) := by
      rw [quatExpJ_mul]; congr 1; simp only [ω₂]; ring
    rw [e1, e2]
    set a := quatExpI (-(2 * π * u.1 * x.1))
    set b := quatExpI (2 * π * u₀.1 * x.1)
    set c := quatExpJ (2 * π * u₀.2 * x.2)
    set d := quatExpJ (-(2 * π * u.2 * x.2))
    set r₁ := N * Real.exp (-x.1 ^ 2 / (2 * σ ^ 2))
    set r₂ := Real.exp (-x.2 ^ 2 / (2 * (σ / asp) ^ 2))
    calc a * ((r₁ : ℍ[ℝ]) * (r₂ : ℍ[ℝ]) * b * c) * d
        = (a * (r₁ : ℍ[ℝ])) * ((r₂ : ℍ[ℝ]) * b) * c * d := by simp only [mul_assoc]
      _ = ((r₁ : ℍ[ℝ]) * a) * (b * (r₂ : ℍ[ℝ])) * c * d := by rw [c1 r₁ a, c1 r₂ b]
      _ = (r₁ : ℍ[ℝ]) * (a * b) * ((r₂ : ℍ[ℝ]) * (c * d)) := by simp only [mul_assoc]
  have i1 : Integrable fun t => (N : ℂ) * F₁ t := (integrable_gauss_cexp hσ ω₁).const_mul _
  have i2 : Integrable F₂ := integrable_gauss_cexp hσ' ω₂
  have iA : Integrable A := by
    simpa [A] using (LinearMap.toContinuousLinearMap
      (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]).toLinearMap).integrable_comp i1
  have iB : Integrable B := complexToQuatJ.integrable_comp i2
  rw [quatFourier]
  simp_rw [hK]
  have hprod : Integrable (fun z : ℝ × ℝ => A z.1 * B z.2) (volume.prod volume) := iA.mul_prod iB
  rw [Measure.volume_eq_prod, integral_prod _ hprod]
  have hin : ∀ x, ∫ y, A x * B y = A x * ∫ y, B y := fun x =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]) (A x)).integral_comp_comm iB
  simp_rw [hin]
  have hout : ∫ x, A x * ∫ y, B y = (∫ x, A x) * ∫ y, B y :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (∫ y, B y)).integral_comp_comm iA
  rw [hout, integral_ofComplex i1, integral_complexToQuatJ i2, integral_const_mul]
  have h1 := integral_gauss_mul_cexp hσ ω₁
  have h2 := integral_gauss_mul_cexp hσ' ω₂
  simp only [F₁, F₂] at h1 h2 ⊢
  rw [h1, h2, ← Complex.ofReal_mul]
  have hq1 : ∀ r : ℝ, Quaternion.ofComplex (r : ℂ) = (r : ℍ[ℝ]) := fun r => rfl
  have hq2 : ∀ r : ℝ, complexToQuatJ (r : ℂ) = (r : ℍ[ℝ]) := fun r => by
    ext <;> simp [complexToQuatJ_apply]
  rw [hq1, hq2, ← Quaternion.coe_mul]
  congr 1
  have hs : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  rw [show N * (√(2 * π) * σ * Real.exp (-(σ ^ 2 * ω₁ ^ 2) / 2)) *
      (√(2 * π) * (σ / asp) * Real.exp (-((σ / asp) ^ 2 * ω₂ ^ 2) / 2)) =
      (N * (√(2 * π) * √(2 * π)) * σ * (σ / asp)) *
        (Real.exp (-(σ ^ 2 * ω₁ ^ 2) / 2) * Real.exp (-((σ / asp) ^ 2 * ω₂ ^ 2) / 2)) by ring,
    hs, ← Real.exp_add]
  have hN1 : N * (2 * π) * σ * (σ / asp) = 1 := by
    simp only [hN]; field_simp
  rw [hN1, one_mul]
  congr 1
  simp only [ω₁, ω₂]
  field_simp
  ring

end ClassicalAnalysis

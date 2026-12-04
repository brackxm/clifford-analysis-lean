/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordGaborUncertainty
public import CliffordAnalysis.Transform.FourierBesselOperational

/-!
# The two-dimensional Clifford–Fourier transform: further operational rules

[BDeSS09b, §4.5], the survey's account of [BDeSS06]: rules of the two-dimensional
Clifford–Fourier transform `𝓕_σ = planeCliffordFourier σ` (kernel `exp(σ (ξ ∧ x))`, `σ = ±1`)
beyond those of `PlaneCliffordFourier.lean`:

* `norm_cliffordC_planeExp_le`, `norm_integral_planeKernel_le`, `norm_planeCliffordFourier_sub_le` —
  the estimates of [BDeSS09b, §4.5.2] behind Theorem 4.2: `|exp(ξ ∧ x)| ≤ 2`,
  `|∫ exp(ξ ∧ x) f| ≤ 8 ‖f‖₁`, `|𝓕_σ[f](ξ) − 𝓕_σ[f](ξ')| ≤ (8/π) ‖f‖₁`;
* `planeCliffordFourier_parabivector`, `planeCliffordFourier_vector` — the spectrum of a
  parabivector-valued (vector-valued) function is parabivector-valued (vector-valued);
* `planeCliffordFourier_mul_parabivector`, `planeCliffordFourier_mul_vector`,
  `planeCliffordFourier_mul_add` — **the multiplication theorem** [BDeSS09b, Proposition 4.9 (vii)]
  `𝓕_σ[f^p g] = (1/2π) 𝓕_σ[f^p] ∗ 𝓕_σ[g]`, `𝓕_σ[f⃗ g] = (1/2π) 𝓕_σ[f⃗] ∗ 𝓕_{−σ}[g]` for
  Fourier-invertible `f^p`, `f⃗` (`𝓕_σ[f] ∈ L¹` and `f = 𝓕_σ[𝓕_σ[f]]`), from the core
  `planeCliffordFourier_mul_of_commute`; `planeCliffordFourier_convolution_add` — the convolution
  theorem for `f = f^p + f⃗`;
* `planeCliffordFourier_comp_spinSandwich` — **the rotation rule** [BDeSS09b, Proposition 4.9 (viii)]
  `𝓕_σ[f(s x s̄)](ξ) = 𝓕_σ[f](s ξ s̄)`, `s ∈ Spin(2)`, from `wedge12_spinSandwich` and
  `bivector12_mul_spin` (`e₁₂ s = s e₁₂`);
* `planeCliffordFourierSchwartz_mul_planePartialMonomial`,
  `planeCoordMonomial_mul_planePartialMonomial_mul_planeCliffordFourierSchwartz`,
  `norm_planeCoordMonomial_planePartialMonomial_planeCliffordFourierSchwartz_le` — the operator
  relations and the estimate (4.18) in the proof of [BDeSS09b, Theorem 4.3];
* `planeCliffordFourier_one_eq_idem_integral`, `eblingScheuermannFourier_eq_coord`,
  `unitaryFourierIntegral_planeBox_smul` — the forms of [BDeSS09b, §§4.5.3–4.5.4];
  `integral_dagger_mul_planeCliffordFourier_chain`, `inner_planeCliffordFourierL2_left` — the
  steps of the proofs of [BDeSS09b, Lemma 4.7, Proposition 4.11 (v)].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Real Filter Topology LineDeriv Module
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₂" => CliffordCoordVec 2

/-! ## The norm of the kernel -/

/-- `|exp(t e₁₂)| = |cos t + e₁₂ sin t| ≤ |cos t| + |sin t| ≤ 2` (the norm is `1`,
`norm_cliffordC_planeExp`). -/
theorem norm_cliffordC_planeExp_le (t : ℝ) :
    ‖cliffordC 2 (planeExp t)‖ ≤ |Real.cos t| + |Real.sin t| ∧ |Real.cos t| + |Real.sin t| ≤ 2 := by
  refine ⟨?_, by linarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t]⟩
  rw [norm_cliffordC_planeExp]
  have h := Real.cos_sq_add_sin_sq t
  nlinarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t, abs_nonneg (Real.cos t),
    abs_nonneg (Real.sin t), sq_abs (Real.cos t), sq_abs (Real.sin t)]

/-! ## `e₁₂`, `Spin(2)` and the rotation rule -/

/-- `e₁₂` is the pseudoscalar of `ℝ_{0,2}`. -/
theorem bivector12_eq_euclideanPseudoscalar : bivector12 = euclideanPseudoscalar 2 := by
  have h : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [euclideanPseudoscalar, h, euclideanCliffordMonomial_insert_of_lt (by simp) (by simp),
    euclideanCliffordMonomial_singleton]
  rfl

/-- `e₁₂ ω = −ω e₁₂` for a vector `ω` of `ℝ²`. -/
theorem bivector12_mul_ι_anticomm (v : Fin 2 → ℝ) :
    bivector12 * CliffordAlgebra.ι (euclideanQuadraticForm 2) v =
      -(CliffordAlgebra.ι (euclideanQuadraticForm 2) v * bivector12) := by
  have g0 : bivector12 * CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0) * bivector12) := by
    rw [show CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0) =
      euclideanCliffordGenerator 0 from rfl, bivector12_mul_gen_zero, gen_zero_mul_bivector12, neg_neg]
  have g1 : bivector12 * CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1) * bivector12) := by
    rw [show CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1) =
      euclideanCliffordGenerator 1 from rfl, bivector12_mul_gen_one, gen_one_mul_bivector12]
  rw [ι_eq_sum_smul_generator, Fin.sum_univ_two]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, g0, g1, smul_neg, neg_add]

/-- `e₁₂ s = s e₁₂` for `s ∈ Spin(2)`, `s` being even. -/
theorem bivector12_mul_spin (s : spinGroup (euclideanQuadraticForm 2)) :
    bivector12 * (s : EuclideanCliffordAlgebra 2) = (s : EuclideanCliffordAlgebra 2) * bivector12 := by
  rw [bivector12_eq_euclideanPseudoscalar]
  exact commute_euclideanPseudoscalar_of_mem_even (spinGroup.mem_even s.2)


/-- `s (u ∧ ξ) s̄ = (s u s̄) ∧ (s ξ s̄)` for `s ∈ Spin(m)`. -/
theorem euclideanWedge_spinSandwich {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (u ξ : EuclideanSpace ℝ (Fin m)) :
    (s : EuclideanCliffordAlgebra m) * euclideanWedge u ξ * star (s : EuclideanCliffordAlgebra m) =
      euclideanWedge (spinSandwich s u) (spinSandwich s ξ) := by
  have h := euclideanWedge_spinSandwich_symm s (spinSandwich s u) ξ
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  rw [h, ← mul_assoc, ← mul_assoc, spinGroup.mul_star_self_of_mem s.2, one_mul, mul_assoc,
    spinGroup.mul_star_self_of_mem s.2, mul_one]

/-- The coefficient `y₁x₂ − y₂x₁` of `y ∧ x` is invariant under `x ↦ s x s̄`, `s ∈ Spin(2)`. -/
theorem wedge12_spinSandwich (s : spinGroup (euclideanQuadraticForm 2)) (y x : E2) :
    wedge12 (spinSandwich s y) (spinSandwich s x) = wedge12 y x := by
  have h := euclideanWedge_spinSandwich s y x
  rw [euclideanWedge_two, euclideanWedge_two, mul_smul_comm, smul_mul_assoc, ← bivector12_mul_spin,
    mul_assoc, spinGroup.mul_star_self_of_mem s.2, mul_one] at h
  have hb : bivector12 ≠ 0 := fun h0 => by
    have := bivector12_mul_self; rw [h0, zero_mul] at this; exact one_ne_zero (neg_eq_zero.1 this.symm)
  have := smul_left_injective ℝ hb h
  linarith [wedge12_swap (spinSandwich s y) (spinSandwich s x), wedge12_swap y x]

/-- `exp(t e₁₂)` commutes with `s ∈ Spin(2)`. -/
theorem planeExp_commute_spin (s : spinGroup (euclideanQuadraticForm 2)) (t : ℝ) :
    Commute (s : EuclideanCliffordAlgebra 2) (planeExp t) := by
  have h : Commute (s : EuclideanCliffordAlgebra 2) bivector12 := (bivector12_mul_spin s).symm
  exact ((Commute.one_right _).smul_right _).add_right (h.smul_right _)

/-- `exp(ξ ∧ s̄ u s) = s̄ exp(s ξ s̄ ∧ u) s` for `s ∈ Spin(2)`. -/
theorem planeExp_wedge12_spinSandwich_symm (s : spinGroup (euclideanQuadraticForm 2)) (ξ u : E2) :
    planeExp (wedge12 ξ ((spinSandwich s).symm u)) =
      star (s : EuclideanCliffordAlgebra 2) * planeExp (wedge12 (spinSandwich s ξ) u) * s := by
  have hw : wedge12 ξ ((spinSandwich s).symm u) = wedge12 (spinSandwich s ξ) u := by
    rw [← wedge12_spinSandwich s, LinearIsometryEquiv.apply_symm_apply]
  have hc := planeExp_commute_spin (star s) (wedge12 (spinSandwich s ξ) u)
  rw [spinGroup.coe_star] at hc
  rw [hw, hc.eq, mul_assoc, spinGroup.star_mul_self_of_mem s.2, mul_one]

/-- **The rotation rule** `𝓕_σ[f(s x s̄)](ξ) = 𝓕_σ[f](s ξ s̄)`, `s ∈ Spin(2)`. -/
theorem planeCliffordFourier_comp_spinSandwich (s : spinGroup (euclideanQuadraticForm 2)) (σ : ℝ)
    (f : E2 → ℂ₂) (ξ : E2) :
    planeCliffordFourier σ (fun x => f (spinSandwich s x)) ξ =
      planeCliffordFourier σ f (spinSandwich s ξ) := by
  simp only [planeCliffordFourier]
  refine congrArg (fun v : ℂ₂ => (2 * π)⁻¹ • v) ?_
  have h := MeasurePreserving.integral_comp' (f := (spinSandwich s).toHomeomorph.toMeasurableEquiv)
    (spinSandwich s).measurePreserving
    (fun u => cliffordMulC (planeExp (σ * wedge12 (spinSandwich s ξ) u)) (f u))
  simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [wedge12_spinSandwich]

/-- For a rotation-invariant `f`, `f(s x s̄) = f(x)`, the transform is rotation-invariant:
`𝓕_σ[f](s ξ s̄) = 𝓕_σ[f](ξ)`. -/
theorem planeCliffordFourier_spinSandwich_of_invariant {f : E2 → ℂ₂}
    (hf : ∀ (s : spinGroup (euclideanQuadraticForm 2)) x, f (spinSandwich s x) = f x) (σ : ℝ)
    (s : spinGroup (euclideanQuadraticForm 2)) (ξ : E2) :
    planeCliffordFourier σ f (spinSandwich s ξ) = planeCliffordFourier σ f ξ := by
  rw [← planeCliffordFourier_comp_spinSandwich]
  simp only [hf]

/-! ## The kernel identities and the estimates in `L¹` -/

/-- `exp((a + b) e₁₂) = exp(a e₁₂) exp(b e₁₂) = exp(b e₁₂) exp(a e₁₂)`. -/
theorem planeExp_add_and_commute (a b : ℝ) :
    planeExp (a + b) = planeExp a * planeExp b ∧ planeExp a * planeExp b = planeExp b * planeExp a :=
  ⟨planeExp_add a b, by rw [← planeExp_add, add_comm, planeExp_add]⟩

/-- `exp((−ξ) ∧ x) = exp(x ∧ ξ)`. -/
theorem planeExp_wedge12_neg_left (ξ x : E2) : planeExp (wedge12 (-ξ) x) = planeExp (wedge12 x ξ) := by
  rw [wedge12_neg_left, wedge12_swap, neg_neg]

/-- `(ξ ∧ x)‾ = x ∧ ξ` and `exp(ξ ∧ x)‾ = exp(x ∧ ξ)`. -/
theorem cliffordConj_wedge12_smul_bivector12 (ξ x : E2) :
    cliffordConj (wedge12 ξ x • bivector12) = wedge12 x ξ • bivector12 ∧
      cliffordConj (planeExp (wedge12 ξ x)) = planeExp (wedge12 x ξ) := by
  refine ⟨?_, by rw [cliffordConj_planeExp, wedge12_swap, neg_neg]⟩
  rw [map_smul, cliffordConj_bivector12, wedge12_swap, smul_neg, neg_smul, neg_neg]

/-- `exp(ξ ∧ x) exp(x ∧ h) = exp((ξ − h) ∧ x)`. -/
theorem planeExp_wedge12_mul_planeExp (ξ x h : E2) :
    planeExp (wedge12 ξ x) * planeExp (wedge12 x h) = planeExp (wedge12 (ξ - h) x) := by
  rw [← planeExp_add, wedge12_sub_left, wedge12_swap x h, sub_eq_add_neg, neg_neg]

/-- `exp(±(ξ ∧ x)) = cos(ξ₁x₂ − ξ₂x₁) ± e₁₂ sin(ξ₁x₂ − ξ₂x₁)`, written for `t = ξ₁x₂ − ξ₂x₁`,
`σ = ±1`. -/
theorem planeExp_sign_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    planeExp (σ * t) = Real.cos t • 1 + σ • Real.sin t • bivector12 := by
  rcases hσ with rfl | rfl <;> simp [planeExp, Real.cos_neg, Real.sin_neg]

/-- The kernel integral of an integrable `f`: `exp(σ (y ∧ x)) f(x)` is integrable and
`|∫ exp f| ≤ ∫ |exp f| ≤ 4 ∫ |exp| |f| ≤ 8 ∫ |f|`. -/
theorem norm_integral_planeKernel_le {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) (y : E2) :
    Integrable (fun x => cliffordMulC (planeExp (σ * wedge12 y x)) (f x)) ∧
      ‖∫ x, cliffordMulC (planeExp (σ * wedge12 y x)) (f x)‖ ≤
        ∫ x, ‖cliffordMulC (planeExp (σ * wedge12 y x)) (f x)‖ ∧
      ∫ x, ‖cliffordMulC (planeExp (σ * wedge12 y x)) (f x)‖ ≤
        4 * ∫ x, ‖cliffordC 2 (planeExp (σ * wedge12 y x))‖ * ‖f x‖ ∧
      4 * ∫ x, ‖cliffordC 2 (planeExp (σ * wedge12 y x))‖ * ‖f x‖ ≤ 8 * ∫ x, ‖f x‖ := by
  have hn : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun x => norm_nonneg _
  refine ⟨integrable_planeKernel hf _ ((continuous_wedge12_right y).const_mul σ),
    norm_integral_le_integral_norm _, ?_, ?_⟩ <;>
    simp only [norm_cliffordMulC_planeExp, norm_cliffordC_planeExp, one_mul] <;> linarith

/-- `|𝓕_σ[f](y) − 𝓕_σ[f](y')| ≤ (8/π) ‖f‖₁`. -/
theorem norm_planeCliffordFourier_sub_le (σ : ℝ) (f : E2 → ℂ₂) (y y' : E2) :
    ‖planeCliffordFourier σ f y - planeCliffordFourier σ f y'‖ ≤ 8 / π * ∫ x, ‖f x‖ := by
  have hn : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun x => norm_nonneg _
  have h1 := norm_planeCliffordFourier_le σ f y
  have h2 := norm_planeCliffordFourier_le σ f y'
  have hp : (2 * π)⁻¹ * 2 ≤ 8 / π := by
    rw [show (2 * π)⁻¹ * 2 = 1 / π by field_simp]
    exact div_le_div_of_nonneg_right (by norm_num) pi_pos.le
  calc ‖planeCliffordFourier σ f y - planeCliffordFourier σ f y'‖
      ≤ ‖planeCliffordFourier σ f y‖ + ‖planeCliffordFourier σ f y'‖ := norm_sub_le _ _
    _ ≤ ((2 * π)⁻¹ * 2) * ∫ x, ‖f x‖ := by linarith
    _ ≤ 8 / π * ∫ x, ‖f x‖ := mul_le_mul_of_nonneg_right hp hn

/-! ## The multiplication theorem -/

/-- `e₁₂` commutes with `exp(t e₁₂)`. -/
theorem commute_bivector12_planeExp (t : ℝ) : Commute bivector12 (planeExp t) :=
  ((Commute.one_right _).smul_right _).add_right ((Commute.refl _).smul_right _)

/-- If every value of `h` satisfies `e₁₂ v = ε v e₁₂`, so does every value of `𝓕_σ[h]`. -/
theorem planeE_planeCliffordFourier_eq {ε : ℂ} {h : E2 → ℂ₂}
    (hh : ∀ x, planeE (h x) = ε • cliffordMulRightC bivector12 (h x)) (σ : ℝ) (y : E2) :
    planeE (planeCliffordFourier σ h y) =
      ε • cliffordMulRightC bivector12 (planeCliffordFourier σ h y) := by
  set L : ℂ₂ →L[ℂ] ℂ₂ := planeE - ε • cliffordMulRightC bivector12 with hL
  have hcomm : ∀ (t : ℝ) (v : ℂ₂), L (cliffordMulC (planeExp t) v) = cliffordMulC (planeExp t) (L v) := by
    intro t v
    have h1 : planeE (cliffordMulC (planeExp t) v) = cliffordMulC (planeExp t) (planeE v) := by
      rw [← ContinuousLinearMap.comp_apply, cliffordMulC_mul, (commute_bivector12_planeExp t).eq,
        ← cliffordMulC_mul, ContinuousLinearMap.comp_apply]
    have h2 : cliffordMulRightC bivector12 (cliffordMulC (planeExp t) v) =
        cliffordMulC (planeExp t) (cliffordMulRightC bivector12 v) := by
      rw [← ContinuousLinearMap.comp_apply, ← cliffordMulC_comm_cliffordMulRightC,
        ContinuousLinearMap.comp_apply]
    simp only [hL, sub_apply, smul_apply, h1, h2, map_sub, map_smul]
  have hz : L (planeCliffordFourier σ h y) = 0 := by
    rw [planeCliffordFourier, L.map_smul_of_tower]
    by_cases hi : Integrable (fun x => cliffordMulC (planeExp (σ * wedge12 y x)) (h x))
    · have hz' : ∀ x, L (cliffordMulC (planeExp (σ * wedge12 y x)) (h x)) = 0 := fun x => by
        rw [hcomm, hL, sub_apply, smul_apply, hh, sub_self, map_zero]
      rw [← L.integral_comp_comm hi]
      simp only [hz', integral_zero, smul_zero]
    · rw [integral_undef hi, map_zero, smul_zero]
  simpa [hL, sub_eq_zero] using hz

/-- If `e₁₂ v = ε v e₁₂`, `ε = ±1`, then `exp(t e₁₂) v = v exp(εt e₁₂)`. -/
theorem cliffordMulC_planeExp_of_planeE_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {v : ℂ₂}
    (hv : planeE v = (ε : ℂ) • cliffordMulRightC bivector12 v) (t : ℝ) :
    cliffordMulC (planeExp t) v = cliffordMulRightC (planeExp (ε * t)) v := by
  rw [cliffordMulC_planeExp, cliffordMulRightC_planeExp, hv]
  rcases hε with rfl | rfl <;> simp [Real.cos_neg, Real.sin_neg]

/-- A parabivector commutes with `e₁₂`. -/
theorem planeE_parabivector (a b : ℂ) :
    planeE (a • cliffordC 2 1 + b • cliffordC 2 bivector12) =
      ((1 : ℝ) : ℂ) • cliffordMulRightC bivector12 (a • cliffordC 2 1 + b • cliffordC 2 bivector12) := by
  simp only [map_add, map_smul, cliffordMulC_cliffordC, cliffordMulRightC_cliffordC, mul_one, one_mul,
    Complex.ofReal_one, one_smul]

/-- A vector anticommutes with `e₁₂`. -/
theorem planeE_vector (a b : ℂ) :
    planeE (a • cliffordC 2 (euclideanCliffordGenerator 0) + b • cliffordC 2 (euclideanCliffordGenerator 1)) =
      ((-1 : ℝ) : ℂ) • cliffordMulRightC bivector12
        (a • cliffordC 2 (euclideanCliffordGenerator 0) + b • cliffordC 2 (euclideanCliffordGenerator 1)) := by
  simp only [map_add, map_smul, cliffordMulC_cliffordC, cliffordMulRightC_cliffordC,
    bivector12_mul_gen_zero, bivector12_mul_gen_one, gen_zero_mul_bivector12, gen_one_mul_bivector12,
    map_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, smul_neg, neg_add, neg_neg]

/-- The multiplication theorem for `f = 𝓕_σ[P]`, `P` integrable with
`exp(t e₁₂) P(u) = P(u) exp(τt e₁₂)`: `𝓕_σ[f g] = (1/2π) P ∗ 𝓕_{τσ}[g]`. -/
theorem planeCliffordFourier_mul_of_commute {σ τ : ℝ} {P g : E2 → ℂ₂} (hP : Integrable P)
    (hg : Integrable g)
    (hc : ∀ u t, cliffordMulC (planeExp t) (P u) = cliffordMulRightC (planeExp (τ * t)) (P u))
    (ξ : E2) :
    planeCliffordFourier σ (fun x => cliffordCoordMul (planeCliffordFourier σ P x) (g x)) ξ =
      (2 * π)⁻¹ • planeConvolution P (planeCliffordFourier (τ * σ) g) ξ := by
  set G : E2 → E2 → ℂ₂ := fun x u => cliffordCoordMul (P u)
    (cliffordMulC (planeExp (τ * σ * wedge12 (ξ - u) x)) (g x)) with hG
  have hpt : ∀ x u, cliffordMulC (planeExp (σ * wedge12 ξ x))
      (cliffordCoordMul (cliffordMulC (planeExp (σ * wedge12 x u)) (P u)) (g x)) = G x u := by
    intro x u
    have hw : σ * wedge12 ξ x + σ * wedge12 x u = σ * wedge12 (ξ - u) x := by
      rw [wedge12_sub_left, wedge12_swap x u]; ring
    rw [cliffordMulC_cliffordCoordMul, ← ContinuousLinearMap.comp_apply, cliffordMulC_mul,
      ← planeExp_add, hw, hc, ← cliffordCoordMul_cliffordMulC,
      show τ * (σ * wedge12 (ξ - u) x) = τ * σ * wedge12 (ξ - u) x by ring]
  have hin : ∀ x, cliffordMulC (planeExp (σ * wedge12 ξ x))
      (cliffordCoordMul (planeCliffordFourier σ P x) (g x)) = (2 * π)⁻¹ • ∫ u, G x u := by
    intro x
    have hi := integrable_planeKernel hP _ ((continuous_wedge12_right x).const_mul σ)
    rw [planeCliffordFourier, ← Complex.coe_smul, cliffordCoordMul_smul_left, map_smul,
      Complex.coe_smul]
    congr 1
    have h1 := ((cliffordCoordMulL 2).flip (g x)).integral_comp_comm hi
    simp only [ContinuousLinearMap.flip_apply, cliffordCoordMulL_apply] at h1
    rw [← h1, ← planeExpCLE_apply, ← (planeExpCLE _).integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [planeExpCLE_apply, hpt]
  have hc2 : Continuous fun p : E2 × E2 => τ * σ * wedge12 (ξ - p.2) p.1 := by
    simp only [wedge12_apply]; fun_prop
  have hGm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : E2 × E2 =>
        cliffordMulC (planeExp (τ * σ * wedge12 (ξ - p.2) p.1)) (g p.1)) (volume.prod volume) := by
      simp only [cliffordMulC_planeExp]
      exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hc2)).aestronglyMeasurable.smul
        hg.1.comp_fst).add ((Complex.continuous_ofReal.comp
          (Real.continuous_sin.comp hc2)).aestronglyMeasurable.smul
          (planeE.continuous.comp_aestronglyMeasurable hg.1.comp_fst))
    exact (cliffordCoordMulL 2).aestronglyMeasurable_comp₂ hP.1.comp_snd h1
  have hGi : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (integrable_norm_mul_norm_prod hg hP).mono' hGm (Eventually.of_forall fun p => ?_)
    refine (norm_cliffordCoordMul_le _ _).trans (le_of_eq ?_)
    rw [norm_cliffordMulC_planeExp]
    norm_num
    ring
  have hout : ∀ u, ∫ x, G x u =
      ((2 * π : ℝ) : ℂ) • cliffordCoordMul (P u) (planeCliffordFourier (τ * σ) g (ξ - u)) := by
    intro u
    have hi := integrable_planeKernel hg _ ((continuous_wedge12_right (ξ - u)).const_mul (τ * σ))
    have h1 := ((cliffordCoordMulL 2) (P u)).integral_comp_comm hi
    simp only [cliffordCoordMulL_apply] at h1
    rw [h1, planeCliffordFourier, ← Complex.coe_smul, cliffordCoordMul_smul_right, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_smul]
  rw [planeCliffordFourier]
  simp_rw [hin]
  rw [integral_smul, integral_integral_swap hGi]
  simp_rw [hout]
  rw [integral_smul, planeConvolution, convolution_def]
  simp only [cliffordCoordMulL_apply, smul_smul, ← Complex.coe_smul]
  congr 1
  push_cast
  field_simp

/-- `𝓕_σ` is additive on integrable functions. -/
theorem planeCliffordFourier_add {f g : E2 → ℂ₂} (hf : Integrable f) (hg : Integrable g) (σ : ℝ)
    (y : E2) :
    planeCliffordFourier σ (fun x => f x + g x) y = planeCliffordFourier σ f y + planeCliffordFourier σ g y := by
  simp only [planeCliffordFourier, map_add]
  rw [integral_add (integrable_planeKernel hf _ ((continuous_wedge12_right y).const_mul σ))
    (integrable_planeKernel hg _ ((continuous_wedge12_right y).const_mul σ)), smul_add]

/-- `𝓕_σ[f]` depends only on the class of `f` almost everywhere. -/
theorem planeCliffordFourier_congr_ae {f g : E2 → ℂ₂} (h : f =ᵐ[volume] g) (σ : ℝ) (y : E2) :
    planeCliffordFourier σ f y = planeCliffordFourier σ g y := by
  simp only [planeCliffordFourier]
  congr 1
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- `𝓕_σ[P] g` is integrable for integrable `P`, `g`. -/
theorem integrable_cliffordCoordMul_planeCliffordFourier {P g : E2 → ℂ₂} (hP : Integrable P)
    (hg : Integrable g) (σ : ℝ) :
    Integrable fun x => cliffordCoordMul (planeCliffordFourier σ P x) (g x) := by
  have hc := continuous_planeCliffordFourier hP σ
  refine (hg.norm.const_mul (4 * ((2 * π)⁻¹ * ∫ x, ‖P x‖))).mono'
    ((cliffordCoordMulL 2).aestronglyMeasurable_comp₂ hc.aestronglyMeasurable hg.1)
    (Eventually.of_forall fun x => ?_)
  calc ‖cliffordCoordMul (planeCliffordFourier σ P x) (g x)‖
      ≤ 2 ^ 2 * ‖planeCliffordFourier σ P x‖ * ‖g x‖ := norm_cliffordCoordMul_le _ _
    _ ≤ 2 ^ 2 * ((2 * π)⁻¹ * ∫ x, ‖P x‖) * ‖g x‖ := by
        gcongr; exact norm_planeCliffordFourier_le σ P x
    _ = 4 * ((2 * π)⁻¹ * ∫ x, ‖P x‖) * ‖g x‖ := by norm_num

/-- The spectrum of a parabivector-valued `f^p = f₀ + f₁₂ e₁₂` is parabivector-valued:
`𝓕_{𝓗^±}[f^p] = 𝓕_cos[f^p] ± e₁₂ 𝓕_sin[f^p] = 𝓕_cos[f₀] + 𝓕_cos[f₁₂] e₁₂ ± e₁₂ 𝓕_sin[f₀] ∓ 𝓕_sin[f₁₂]`. -/
theorem planeCliffordFourier_parabivector {f₀ f₁₂ : E2 → ℂ} (h₀ : Integrable f₀) (h₁₂ : Integrable f₁₂)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y =
        planeFourierCos (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y +
          σ • planeE (planeFourierSin (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y) ∧
      planeFourierCos (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y +
          σ • planeE (planeFourierSin (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y) =
        planeFourierCos f₀ y • cliffordC 2 1 + planeFourierCos f₁₂ y • cliffordC 2 bivector12 +
          σ • (planeFourierSin f₀ y • cliffordC 2 bivector12) - σ • (planeFourierSin f₁₂ y • cliffordC 2 1) := by
  have hv0 := h₀.smul_const (cliffordC 2 1)
  have hv1 := h₁₂.smul_const (cliffordC 2 bivector12)
  have hv : Integrable (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) := hv0.add hv1
  refine ⟨planeCliffordFourier_eq_cos_add_sin hv hσ y, ?_⟩
  have hE : planeE (cliffordC 2 bivector12) = -cliffordC 2 1 := by
    rw [cliffordMulC_cliffordC, bivector12_mul_self, map_neg]
  rw [planeFourierCos_add hv0 hv1, planeFourierSin_add hv0 hv1, planeFourierCos_smul_const,
    planeFourierCos_smul_const, planeFourierSin_smul_const, planeFourierSin_smul_const, map_add,
    map_smul, map_smul, planeE_cliffordC_one, hE, smul_neg, smul_add, smul_neg, sub_eq_add_neg]
  abel

/-- The spectrum of a vector-valued `f⃗ = f₁e₁ + f₂e₂` is vector-valued:
`𝓕_{𝓗^±}[f⃗] = 𝓕_cos[f₁] e₁ + 𝓕_cos[f₂] e₂ ± e₂ 𝓕_sin[f₁] ∓ e₁ 𝓕_sin[f₂]`. -/
theorem planeCliffordFourier_vector {f₁ f₂ : E2 → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
        f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) y =
      planeFourierCos f₁ y • cliffordC 2 (euclideanCliffordGenerator 0) +
        planeFourierCos f₂ y • cliffordC 2 (euclideanCliffordGenerator 1) +
        σ • (planeFourierSin f₁ y • cliffordC 2 (euclideanCliffordGenerator 1)) -
        σ • (planeFourierSin f₂ y • cliffordC 2 (euclideanCliffordGenerator 0)) := by
  have hv0 := h₁.smul_const (cliffordC 2 (euclideanCliffordGenerator 0))
  have hv1 := h₂.smul_const (cliffordC 2 (euclideanCliffordGenerator 1))
  have hv : Integrable (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) := hv0.add hv1
  rw [planeCliffordFourier_eq_cos_add_sin hv hσ y, planeFourierCos_add hv0 hv1,
    planeFourierSin_add hv0 hv1, planeFourierCos_smul_const, planeFourierCos_smul_const,
    planeFourierSin_smul_const, planeFourierSin_smul_const]
  simp only [map_add, map_smul, planeE_cliffordC_gen_zero, planeE_cliffordC_gen_one, smul_neg,
    smul_add]
  abel

/-- **The multiplication theorem** for a Fourier-invertible parabivector-valued `f^p`:
`𝓕_σ[f^p g] = (1/2π) 𝓕_σ[f^p] ∗ 𝓕_σ[g]`. -/
theorem planeCliffordFourier_mul_parabivector {f₀ f₁₂ : E2 → ℂ} {g : E2 → ℂ₂} {σ : ℝ}
    (hF : Integrable (planeCliffordFourier σ
      (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)))
    (hinv : ∀ x, f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12 = planeCliffordFourier σ
      (planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)) x)
    (hg : Integrable g) (ξ : E2) :
    planeCliffordFourier σ
        (fun x => cliffordCoordMul (f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) (g x)) ξ =
      (2 * π)⁻¹ • planeConvolution (planeCliffordFourier σ
        (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)) (planeCliffordFourier σ g) ξ := by
  have hc : ∀ u t, cliffordMulC (planeExp t) (planeCliffordFourier σ
      (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) u) =
      cliffordMulRightC (planeExp (1 * t)) (planeCliffordFourier σ
        (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) u) := fun u t =>
    cliffordMulC_planeExp_of_planeE_eq (Or.inl rfl)
      (planeE_planeCliffordFourier_eq (fun x => planeE_parabivector (f₀ x) (f₁₂ x)) σ u) t
  have h := planeCliffordFourier_mul_of_commute (σ := σ) hF hg hc ξ
  simp only [← hinv, one_mul] at h
  exact h

/-- **The multiplication theorem** for a Fourier-invertible vector-valued `f⃗`:
`𝓕_σ[f⃗ g] = (1/2π) 𝓕_σ[f⃗] ∗ 𝓕_{−σ}[g]`. -/
theorem planeCliffordFourier_mul_vector {f₁ f₂ : E2 → ℂ} {g : E2 → ℂ₂} {σ : ℝ}
    (hF : Integrable (planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))))
    (hinv : ∀ x, f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1) = planeCliffordFourier σ (planeCliffordFourier σ
        (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) x)
    (hg : Integrable g) (ξ : E2) :
    planeCliffordFourier σ (fun x => cliffordCoordMul (f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
        f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) (g x)) ξ =
      (2 * π)⁻¹ • planeConvolution (planeCliffordFourier σ
        (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) (planeCliffordFourier (-σ) g) ξ := by
  have hc : ∀ u t, cliffordMulC (planeExp t) (planeCliffordFourier σ
      (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
        f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) u) =
      cliffordMulRightC (planeExp (-1 * t)) (planeCliffordFourier σ
        (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) u) := fun u t =>
    cliffordMulC_planeExp_of_planeE_eq (Or.inr rfl)
      (planeE_planeCliffordFourier_eq (fun x => planeE_vector (f₁ x) (f₂ x)) σ u) t
  have h := planeCliffordFourier_mul_of_commute (σ := σ) hF hg hc ξ
  simp only [← hinv, neg_one_mul] at h
  exact h

/-- The convolution theorem for `f = f^p + f⃗`:
`𝓕_σ[f ∗ g] = 2π 𝓕_σ[f^p] 𝓕_σ[g] + 2π 𝓕_σ[f⃗] 𝓕_{−σ}[g]`. -/
theorem planeCliffordFourier_convolution_add {f₀ f₁₂ f₁ f₂ : E2 → ℂ} {g : E2 → ℂ₂}
    (hp : Integrable fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)
    (hv : Integrable fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))
    (hg : Integrable g) (σ : ℝ) (y : E2) :
    planeCliffordFourier σ (planeConvolution (fun x => (f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) +
        (f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) g) y =
      (2 * π) • cliffordCoordMul
          (planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y)
          (planeCliffordFourier σ g y) +
        (2 * π) • cliffordCoordMul
          (planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
            f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) y)
          (planeCliffordFourier (-σ) g y) := by
  set fp : E2 → ℂ₂ := fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12
  set fv : E2 → ℂ₂ := fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
    f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)
  have hae : planeConvolution (fun x => fp x + fv x) g =ᵐ[volume]
      fun x => planeConvolution fp g x + planeConvolution fv g x := by
    filter_upwards [hp.ae_convolution_exists (cliffordCoordMulL 2) hg,
      hv.ae_convolution_exists (cliffordCoordMulL 2) hg] with x h1 h2
    exact h1.add_distrib h2
  have hcp : Integrable (planeConvolution fp g) := hp.integrable_convolution (cliffordCoordMulL 2) hg
  have hcv : Integrable (planeConvolution fv g) := hv.integrable_convolution (cliffordCoordMulL 2) hg
  rw [planeCliffordFourier_congr_ae hae, planeCliffordFourier_add hcp hcv,
    planeCliffordFourier_convolution_parabivector hp hg, planeCliffordFourier_convolution_vector hv hg]

/-- The multiplication theorem for `f = f^p + f⃗`:
`𝓕_σ[f g] = (1/2π) 𝓕_σ[f^p] ∗ 𝓕_σ[g] + (1/2π) 𝓕_σ[f⃗] ∗ 𝓕_{−σ}[g]`. -/
theorem planeCliffordFourier_mul_add {f₀ f₁₂ f₁ f₂ : E2 → ℂ} {g : E2 → ℂ₂} {σ : ℝ}
    (hFp : Integrable (planeCliffordFourier σ
      (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)))
    (hinvp : ∀ x, f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12 = planeCliffordFourier σ
      (planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)) x)
    (hFv : Integrable (planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))))
    (hinvv : ∀ x, f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1) = planeCliffordFourier σ (planeCliffordFourier σ
        (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) x)
    (hg : Integrable g) (ξ : E2) :
    planeCliffordFourier σ (fun x => cliffordCoordMul ((f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) +
        (f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) (g x)) ξ =
      (2 * π)⁻¹ • planeConvolution (planeCliffordFourier σ
          (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)) (planeCliffordFourier σ g) ξ +
        (2 * π)⁻¹ • planeConvolution (planeCliffordFourier σ
          (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
            f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) (planeCliffordFourier (-σ) g) ξ := by
  set fp : E2 → ℂ₂ := fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12
  set fv : E2 → ℂ₂ := fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
    f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)
  have hip : Integrable fun x => cliffordCoordMul (fp x) (g x) := by
    have e : (fun x => cliffordCoordMul (fp x) (g x)) =
        fun x => cliffordCoordMul (planeCliffordFourier σ (planeCliffordFourier σ fp) x) (g x) :=
      funext fun x => by rw [← hinvp x]
    rw [e]; exact integrable_cliffordCoordMul_planeCliffordFourier hFp hg σ
  have hiv : Integrable fun x => cliffordCoordMul (fv x) (g x) := by
    have e : (fun x => cliffordCoordMul (fv x) (g x)) =
        fun x => cliffordCoordMul (planeCliffordFourier σ (planeCliffordFourier σ fv) x) (g x) :=
      funext fun x => by rw [← hinvv x]
    rw [e]; exact integrable_cliffordCoordMul_planeCliffordFourier hFv hg σ
  have e : (fun x => cliffordCoordMul (fp x + fv x) (g x)) =
      fun x => cliffordCoordMul (fp x) (g x) + cliffordCoordMul (fv x) (g x) :=
    funext fun x => cliffordCoordMul_add_left _ _ _
  rw [e, planeCliffordFourier_add hip hiv, planeCliffordFourier_mul_parabivector hFp hinvp hg,
    planeCliffordFourier_mul_vector hFv hinvv hg]

/-! ## The operator relations on `𝓢(ℝ²; ℂ₂)` -/

section Monomials

variable {σ : ℝ}

local notation "𝔉" σ =>
  ((planeCliffordFourierSchwartz σ : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2) :
    Module.End ℂ (CliffordSchwartz 2))

/-- `(𝓕_{𝓗^±})² = I` on `𝓢(ℝ²; ℂ₂)`, as operators. -/
theorem planeCliffordFourierSchwartz_mul_self (hσ : σ = 1 ∨ σ = -1) : (𝔉 σ) * (𝔉 σ) = 1 :=
  LinearMap.ext fun φ => planeCliffordFourierSchwartz_involutive hσ φ

/-- `𝓕_{𝓗^±}[∂^α φ] = (±e₁₂)^{α₁}(∓e₁₂)^{α₂} ξ₁^{α₂} ξ₂^{α₁} 𝓕_{𝓗^±}[φ]`. -/
theorem planeCliffordFourierSchwartz_mul_planePartialMonomial (hσ : σ = 1 ∨ σ = -1) (α : ℕ × ℕ) :
    (𝔉 σ) * planePartialMonomial ℂ₂ α = ((σ : ℂ) ^ α.1 * (-σ : ℂ) ^ α.2) •
      (schwartzE ^ (α.2 + α.1) * (schwartzCoordOp 1 ^ α.1 * schwartzCoordOp 0 ^ α.2) * (𝔉 σ)) := by
  have h := planePartialMonomial_mul_planeCliffordFourierSchwartz hσ α
  have hE : Commute (schwartzE ^ (α.2 + α.1)) (𝔉 σ) :=
    (schwartzE_commute_planeCliffordFourierSchwartz (σ := σ)).pow_left _
  have hI := planeCliffordFourierSchwartz_mul_self hσ
  calc (𝔉 σ) * planePartialMonomial ℂ₂ α = (𝔉 σ) * (planePartialMonomial ℂ₂ α * (𝔉 σ)) * (𝔉 σ) := by
        rw [mul_assoc, mul_assoc, hI, mul_one]
    _ = _ := by
        rw [h, mul_smul_comm, smul_mul_assoc, hE.eq]
        refine congrArg (fun T : Module.End ℂ (CliffordSchwartz 2) =>
          ((σ : ℂ) ^ α.1 * (-σ : ℂ) ^ α.2) • T) ?_
        simp only [mul_assoc]
        rw [← mul_assoc (𝔉 σ) (𝔉 σ), hI, one_mul]

/-- `ξ^α ∂^β 𝓕_{𝓗^±}[φ] = (±e₁₂)^{β₁+α₁}(∓e₁₂)^{β₂+α₂} 𝓕_{𝓗^±}[∂₁^{α₂}∂₂^{α₁}(x₁^{β₂}x₂^{β₁} φ)]`. -/
theorem planeCoordMonomial_mul_planePartialMonomial_mul_planeCliffordFourierSchwartz
    (hσ : σ = 1 ∨ σ = -1) (α β : ℕ × ℕ) :
    planeCoordMonomial ℂ₂ α * (planePartialMonomial ℂ₂ β * (𝔉 σ)) =
      ((σ : ℂ) ^ α.1 * ((-σ : ℂ) ^ α.2 * ((σ : ℂ) ^ β.1 * (-σ : ℂ) ^ β.2))) •
        (schwartzE ^ (β.2 + β.1 + α.2 + α.1) * (𝔉 σ) *
          (planePartialMonomial ℂ₂ (α.2, α.1) * planeCoordMonomial ℂ₂ (β.2, β.1))) := by
  rw [planePartialMonomial_mul_planeCliffordFourierSchwartz hσ, planeCoordMonomial_mul_smul_eq hσ]
  congr 2
  have hc : Commute (schwartzDerivOp 1) (schwartzDerivOp 0) := (schwartzDiracWeyl 2).D_comm 1 0
  have hx : Commute (schwartzCoordOp 1) (schwartzCoordOp 0) := (schwartzDiracWeyl 2).X_comm 1 0
  rw [planePartialMonomial_eq_schwartzDerivOp, planeCoordMonomial_eq_schwartzCoordOp,
    ← (hc.pow_pow α.1 α.2).eq, ← (hx.pow_pow β.1 β.2).eq]
  simp only [mul_assoc]

/-- `|ξ^α ∂^β 𝓕_{𝓗^±}[φ](ξ)| ≤ 4 |(1/2π) ∫ exp(±(ξ ∧ x)) ∂₁^{α₂}∂₂^{α₁}[x₁^{β₂}x₂^{β₁} φ] dx|
≤ (16/π) ∫ |∂₁^{α₂}∂₂^{α₁}[x₁^{β₂}x₂^{β₁} φ]| dx`. -/
theorem norm_planeCoordMonomial_planePartialMonomial_planeCliffordFourierSchwartz_le
    (hσ : σ = 1 ∨ σ = -1) (α β : ℕ × ℕ) (φ : CliffordSchwartz 2) (y : E2) :
    ‖planeCoordMonomial ℂ₂ α (planePartialMonomial ℂ₂ β (planeCliffordFourierSchwartz σ φ)) y‖ ≤
        4 * ‖(2 * π)⁻¹ • ∫ x, cliffordMulC (planeExp (σ * wedge12 y x))
          (planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ) x)‖ ∧
      4 * ‖(2 * π)⁻¹ • ∫ x, cliffordMulC (planeExp (σ * wedge12 y x))
          (planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ) x)‖ ≤
        16 / π * ∫ x, ‖planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ) x‖ := by
  set ψ := planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ)
  have he := norm_planeCoordMonomial_planePartialMonomial_planeCliffordFourierSchwartz hσ α β φ y
  rw [planeCliffordFourierSchwartz_apply hσ] at he
  have hb := norm_planeCliffordFourier_le σ ψ y
  have hn : 0 ≤ ∫ x, ‖ψ x‖ := integral_nonneg fun x => norm_nonneg _
  have hp : 4 * (2 * π)⁻¹ ≤ 16 / π := by
    rw [show 4 * (2 * π)⁻¹ = 2 / π by field_simp; norm_num]
    exact div_le_div_of_nonneg_right (by norm_num) pi_pos.le
  change ‖_‖ ≤ 4 * ‖planeCliffordFourier σ ψ y‖ ∧ 4 * ‖planeCliffordFourier σ ψ y‖ ≤ _
  refine ⟨by rw [he]; linarith [norm_nonneg (planeCliffordFourier σ ψ y)], ?_⟩
  calc 4 * ‖planeCliffordFourier σ ψ y‖ ≤ 4 * ((2 * π)⁻¹ * ∫ x, ‖ψ x‖) := by linarith
    _ = (4 * (2 * π)⁻¹) * ∫ x, ‖ψ x‖ := by ring
    _ ≤ 16 / π * ∫ x, ‖ψ x‖ := mul_le_mul_of_nonneg_right hp hn

/-- The Leibniz bound
`|∂₁^{α₂}∂₂^{α₁}[x₁^{β₂}x₂^{β₁} φ(x)]| ≤ C (1 + |x|²)^{|β|} ∑_{|γ| ≤ |α|} |∂^γ φ(x)|`. -/
theorem exists_bound_planePartialMonomial_planeCoordMonomial (α β : ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : CliffordSchwartz 2) (x : E2),
      ‖planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ) x‖ ≤
        C * ((1 + ‖x‖ ^ 2) ^ (β.2 + β.1) *
          ∑ γ ∈ multiIndexSet (α.2 + α.1), ‖planePartialMonomial ℂ₂ γ φ x‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_mem_planeLeibnizSpan
    (planePartialMonomial_mul_planeCoordMonomial_mem (H := ℂ₂) (α.2, α.1) (β.2, β.1))
  exact ⟨C, hC0, fun φ x => hC φ x⟩

end Monomials

/-! ## The classical transform, the transform of Ebling and Scheuermann, the box function -/

/-- `𝓕_{𝓗^+}[f](ξ) = P^+ (1/2π) ∫ e^{−i(ξ₁x₂ − ξ₂x₁)} f + P^− (1/2π) ∫ e^{−i(ξ₂x₁ − ξ₁x₂)} f`. -/
theorem planeCliffordFourier_one_eq_idem_integral {f : E2 → ℂ₂} (hf : Integrable f) (y : E2) :
    planeCliffordFourier 1 f y =
      cliffordCoordMul idemPlus ((2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 0 * x 1 - y 1 * x 0))) • f x) +
        cliffordCoordMul idemMinus
          ((2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 1 * x 0 - y 0 * x 1))) • f x) := by
  rw [(planeCliffordFourier_eq_fourier_pm hf y).1, (unitaryFourierIntegral_quarterTurn f y).1,
    (unitaryFourierIntegral_quarterTurn f y).2]

/-- `𝓕_σ[f](ξ₁, ξ₂) = (1/2π) ∫ exp(σ e₁₂(ξ₁x₂ − ξ₂x₁)) f(x) dx`. -/
theorem planeCliffordFourier_apply_coord (σ : ℝ) (f : E2 → ℂ₂) (y : E2) :
    planeCliffordFourier σ f y =
      (2 * π)⁻¹ • ∫ x, cliffordMulC (planeExp (σ * (y 0 * x 1 - y 1 * x 0))) (f x) := by
  simp only [planeCliffordFourier, wedge12_apply]

/-- `𝓕^e[f](ξ) = 2π 𝓕_{𝓗^±}[f](∓ξ₂, ±ξ₁) = 2π 𝓕_{𝓗^±}[f](±e₁₂ξ)`. -/
theorem eblingScheuermannFourier_eq_coord {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : E2 → ℂ₂) (y : E2) :
    eblingScheuermannFourier f y = (2 * π) • planeCliffordFourier σ f !₂[-(σ * y 1), σ * y 0] ∧
      eblingScheuermannFourier f y = (2 * π) • planeCliffordFourier σ f (σ • quarterTurn y) := by
  have h : σ • quarterTurn y = !₂[-(σ * y 1), σ * y 0] := by
    ext i; fin_cases i <;> simp [quarterTurn_apply_zero, quarterTurn_apply_one]
  rw [← h]
  exact ⟨eblingScheuermannFourier_eq hσ f y, eblingScheuermannFourier_eq hσ f y⟩

/-- The classical Fourier transform of the box function `A 1_{[a,b]×[c,d]}`:
`𝓕[f](ξ) = −(A/2π)(1/ξ₁ξ₂)(e^{−ibξ₁} − e^{−iaξ₁})(e^{−idξ₂} − e^{−icξ₂})`. -/
theorem unitaryFourierIntegral_planeBox_smul {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (A : ℂ₂)
    {y : E2} (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    unitaryFourierIntegral (fun x => planeBox a b c d x • A) y =
      (-(((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (b * y 0))) - Complex.exp (-(Complex.I * (a * y 0)))) *
        (Complex.exp (-(Complex.I * (d * y 1))) - Complex.exp (-(Complex.I * (c * y 1))))) • A := by
  rw [unitaryFourierIntegral_smul_const, unitaryFourierIntegral_planeBox hab hcd hy0 hy1]

/-! ## `L²` -/

/-- The proof of [BDeSS09b, Lemma 4.7]: `(φ, ψ)₂ = ∫ (𝓕[𝓕[φ]])† ψ = ∫ (𝓕[φ])† 𝓕[ψ]`. -/
theorem integral_dagger_mul_planeCliffordFourier_chain {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (φ ψ : CliffordSchwartz 2) :
    ∫ y, cliffordCoordMul (cliffordDagger 2 (φ y)) (ψ y) =
        ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ (planeCliffordFourier σ φ) y))
          (ψ y) ∧
      ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ (planeCliffordFourier σ φ) y))
          (ψ y) =
        ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ φ y))
          (planeCliffordFourier σ ψ y) := by
  have hφ : Integrable (planeCliffordFourier σ φ) := by
    rw [← funext (planeCliffordFourierSchwartz_apply hσ φ)]
    exact (planeCliffordFourierSchwartz σ φ).integrable
  refine ⟨by simp only [planeCliffordFourier_planeCliffordFourier hσ], ?_⟩
  exact integral_dagger_planeCliffordFourier_mul hφ ψ.integrable σ

/-- `⟨𝔽 f, g⟩ = ⟨𝔽 𝔽 f, 𝔽 g⟩ = ⟨f, 𝔽 g⟩` on `L²(ℝ²; ℂ₂)`. -/
theorem inner_planeCliffordFourierL2_left {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u v : ComplexCliffordL2 2) :
    inner ℂ (planeCliffordFourierL2 σ u) v =
        inner ℂ (planeCliffordFourierL2 σ (planeCliffordFourierL2 σ u)) (planeCliffordFourierL2 σ v) ∧
      inner ℂ (planeCliffordFourierL2 σ (planeCliffordFourierL2 σ u)) (planeCliffordFourierL2 σ v) =
        inner ℂ u (planeCliffordFourierL2 σ v) :=
  ⟨(inner_planeCliffordFourierL2 hσ _ _).symm, by rw [planeCliffordFourierL2_planeCliffordFourierL2 hσ]⟩

end CliffordAnalysis

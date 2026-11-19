/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.PlaneCliffordFourier
public import ClassicalAnalysis.Fourier.PlaneSchwartzSeminorms

/-!
# The two-dimensional Clifford–Fourier transform and the seminorms of `𝓢(ℝ²; ℂ₂)`

[BDeSS06, Theorem 5.2, (3)].  The two systems of seminorms of the paper are those of
`ClassicalAnalysis/Fourier/PlaneSchwartzSeminorms.lean` on `𝓢(ℝ²; ℂ₂)`:
`p*_{ℓ,k}(φ) = sup_y sup_{|α| ≤ k} sup_{|β| ≤ ℓ} |y^α ∂^β φ(y)|` (`seminormStar`) and
`p_{ℓ,k}(φ) = sup_x (1 + |x|²)^ℓ ∑_{|γ| ≤ k} |∂^γ φ(x)|` (`seminormP`), with
`∂^β = ∂₁^{β₁}∂₂^{β₂}` (`planePartialMonomial`) and `x^β = x₁^{β₁}x₂^{β₂}` (`planeCoordMonomial`).

* `norm_planeCoordMonomial_planePartialMonomial_planeCliffordFourierSchwartz` —
  `y^α ∂^β 𝓕_{𝓗^±}[φ] = c e₁₂ⁿ 𝓕_{𝓗^±}[∂^{α'}(x^{β'} φ)]`, `|c| = 1`, `α'`, `β'` the swapped
  multi-indices, from `y₁𝓕 = ±e₁₂ 𝓕∂₂`, `y₂𝓕 = ∓e₁₂ 𝓕∂₁`, `∂₁𝓕 = ±e₁₂ 𝓕x₂`,
  `∂₂𝓕 = ∓e₁₂ 𝓕x₁`;
* `seminormStar_planeCliffordFourierSchwartz_le` — **(3)**:
  `p*_{ℓ,k}(𝓕_{𝓗^±}[φ]) ≤ C p_{ℓ+2,k}(φ)`, from the Leibniz bound
  `exists_bound_of_mem_planeLeibnizSpan`;
* `withSeminorms_seminormStar`, `withSeminorms_seminormP` — **both systems generate the topology
  of `𝓢(ℝ²; ℂ₂)`** (`withSeminorms_planeSeminormStar`, `withSeminorms_planeSeminormP`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Real Filter Topology LineDeriv Module
open scoped RealInnerProductSpace NNReal

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₂" => CliffordCoordVec 2

/-! ## The `ℂ₂`-valued instance

The operators, monomials and seminorms of `ClassicalAnalysis/Fourier/PlaneSchwartzSeminorms.lean` on
`𝓢(ℝ²; ℂ₂)`; `∂ⱼ` and `xⱼ` there are `schwartzDerivOp j` and `schwartzCoordOp j`. -/

theorem schwartzDerivOp_eq_schwartzPartialDerivEnd (j : Fin 2) :
    schwartzDerivOp j = schwartzPartialDerivEnd ℂ₂ j := rfl

theorem schwartzCoordOp_eq_schwartzCoordMulEnd (j : Fin 2) :
    schwartzCoordOp j = schwartzCoordMulEnd ℂ₂ j := rfl

theorem planePartialMonomial_eq_schwartzDerivOp (β : ℕ × ℕ) :
    planePartialMonomial ℂ₂ β = schwartzDerivOp 0 ^ β.1 * schwartzDerivOp 1 ^ β.2 := rfl

theorem planeCoordMonomial_eq_schwartzCoordOp (β : ℕ × ℕ) :
    planeCoordMonomial ℂ₂ β = schwartzCoordOp 0 ^ β.1 * schwartzCoordOp 1 ^ β.2 := rfl

/-- **[BDeSS06, (3)]**: `p*_{ℓ,k}(φ) = sup_y sup_{|α| ≤ k} sup_{|β| ≤ ℓ} |y^α ∂^β φ(y)|` on
`𝓢(ℝ²; ℂ₂)`. -/
abbrev seminormStar (ℓ k : ℕ) (φ : CliffordSchwartz 2) : ℝ := planeSeminormStar ℓ k φ

/-- **[BDeSS06, (3)]**: `p_{ℓ,k}(φ) = sup_x (1 + |x|²)^ℓ ∑_{|γ| ≤ k} |∂^γ φ(x)|` on
`𝓢(ℝ²; ℂ₂)`. -/
abbrev seminormP (ℓ k : ℕ) (φ : CliffordSchwartz 2) : ℝ := planeSeminormP ℓ k φ

/-- `p*_{ℓ,k}` on `𝓢(ℝ²; ℂ₂)` as a seminorm, indexed by `(ℓ, k)`. -/
abbrev seminormStarSeminorm (i : ℕ × ℕ) : Seminorm ℂ (CliffordSchwartz 2) :=
  planeSeminormStarSeminorm ℂ₂ i

/-- `p_{ℓ,k}` on `𝓢(ℝ²; ℂ₂)` as a seminorm. -/
abbrev seminormPSeminorm (i : ℕ × ℕ) : Seminorm ℂ (CliffordSchwartz 2) :=
  planeSeminormPSeminorm ℂ₂ i

/-! ## The intertwining relations -/

/-- `E = e₁₂ ·` on `𝓢(ℝ²; ℂ₂)`. -/
abbrev schwartzE : Module.End ℂ (CliffordSchwartz 2) := schwartzCliffordOp bivector12

theorem schwartzE_apply (ψ : CliffordSchwartz 2) (y : E2) : schwartzE ψ y = planeE (ψ y) := rfl

theorem planeE_idemPlus_eq (v : ℂ₂) :
    planeE (cliffordCoordMul idemPlus v) = (-Complex.I) • cliffordCoordMul idemPlus v := by
  rw [planeE_cliffordCoordMul_idemPlus, cliffordCoordMul_idemPlus_planeE]

theorem planeE_idemMinus_eq (v : ℂ₂) :
    planeE (cliffordCoordMul idemMinus v) = Complex.I • cliffordCoordMul idemMinus v := by
  rw [planeE_cliffordCoordMul_idemMinus, cliffordCoordMul_idemMinus_planeE]

theorem planeCliffordFourierSchwartz_apply' (σ : ℝ) (ψ : CliffordSchwartz 2) (y : E2) :
    planeCliffordFourierSchwartz σ ψ y =
      cliffordCoordMul idemPlus (unitaryFourier E2 ℂ₂ ψ (rotationPlane (σ * (π / 2)) y)) +
        cliffordCoordMul idemMinus (unitaryFourier E2 ℂ₂ ψ (rotationPlane (-(σ * (π / 2))) y)) :=
  rfl

theorem unitaryFourier_derivOp_apply (j : Fin 2) (ψ : CliffordSchwartz 2) (z : E2) :
    unitaryFourier E2 ℂ₂ (schwartzDerivOp j ψ) z =
      (Complex.I * (z j : ℂ)) • unitaryFourier E2 ℂ₂ ψ z := by
  rw [schwartzDerivOp_apply, unitaryFourier_lineDerivOp, smul_apply,
    smulLeftCLM_apply_apply (by fun_prop), inner_unitVec, smul_smul]

theorem ofReal_eq_sign_mul_I_mul_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) :
    (a : ℂ) = σ * ((Complex.I * (σ * a : ℝ)) * -Complex.I) ∧
      (a : ℂ) = σ * ((Complex.I * (-(σ * a) : ℝ)) * Complex.I) := by
  constructor <;> rcases hσ with rfl | rfl <;> push_cast <;>
    linear_combination (a : ℂ) * Complex.I_sq

/-- `y₁ 𝓕_{𝓗^±}[ψ] = ±e₁₂ 𝓕_{𝓗^±}[∂₂ψ]`, `y₂ 𝓕_{𝓗^±}[ψ] = ∓e₁₂ 𝓕_{𝓗^±}[∂₁ψ]`. -/
theorem coordOp_planeCliffordFourierSchwartz {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ψ : CliffordSchwartz 2) :
    schwartzCoordOp 0 (planeCliffordFourierSchwartz σ ψ) =
        (σ : ℂ) • schwartzE (planeCliffordFourierSchwartz σ (schwartzDerivOp 1 ψ)) ∧
      schwartzCoordOp 1 (planeCliffordFourierSchwartz σ ψ) =
        (-σ : ℂ) • schwartzE (planeCliffordFourierSchwartz σ (schwartzDerivOp 0 ψ)) := by
  constructor <;> refine SchwartzMap.ext fun y => ?_ <;>
    rw [schwartzCoordOp_apply, smul_apply, schwartzE_apply, planeCliffordFourierSchwartz_apply',
      planeCliffordFourierSchwartz_apply', unitaryFourier_derivOp_apply,
      unitaryFourier_derivOp_apply, (rotationPlane_sign_mul_pi_div_two hσ y).1,
      (rotationPlane_sign_mul_pi_div_two hσ y).2]
  · have h1 : (σ • quarterTurn y) 1 = σ * y 0 := by simp
    have h2 : (-(σ • quarterTurn y)) 1 = -(σ * y 0) := by simp
    rw [h1, h2]
    generalize unitaryFourier E2 ℂ₂ ψ (σ • quarterTurn y) = u
    generalize unitaryFourier E2 ℂ₂ ψ (-(σ • quarterTurn y)) = u'
    rw [cliffordCoordMul_smul_right, cliffordCoordMul_smul_right, map_add, map_smul, map_smul,
      planeE_idemPlus_eq, planeE_idemMinus_eq]
    simp only [smul_add, smul_smul]
    obtain ⟨e1, e2⟩ := ofReal_eq_sign_mul_I_mul_sign hσ (y 0)
    congr 1
    · rw [← e1]
    · rw [← e2]
  · have h1 : (σ • quarterTurn y) 0 = -(σ * y 1) := by simp
    have h2 : (-(σ • quarterTurn y)) 0 = σ * y 1 := by simp
    rw [h1, h2]
    generalize unitaryFourier E2 ℂ₂ ψ (σ • quarterTurn y) = u
    generalize unitaryFourier E2 ℂ₂ ψ (-(σ • quarterTurn y)) = u'
    rw [cliffordCoordMul_smul_right, cliffordCoordMul_smul_right, map_add, map_smul, map_smul,
      planeE_idemPlus_eq, planeE_idemMinus_eq]
    simp only [smul_add, smul_smul]
    obtain ⟨e1, e2⟩ := ofReal_eq_sign_mul_I_mul_sign hσ (y 1)
    congr 1
    · rw [show (-(σ : ℂ)) * ((Complex.I * ((-(σ * y 1) : ℝ) : ℂ)) * -Complex.I) =
        σ * ((Complex.I * ((σ * y 1 : ℝ) : ℂ)) * -Complex.I) by push_cast; ring, ← e1]
    · rw [show (-(σ : ℂ)) * ((Complex.I * ((σ * y 1 : ℝ) : ℂ)) * Complex.I) =
        σ * ((Complex.I * ((-(σ * y 1)) : ℝ)) * Complex.I) by push_cast; ring, ← e2]

theorem lineDerivOp_unitaryFourier (j : Fin 2) (ψ : CliffordSchwartz 2) :
    ∂_{unitVec j} (unitaryFourier E2 ℂ₂ ψ) =
      (-Complex.I) • unitaryFourier E2 ℂ₂ (schwartzCoordOp j ψ) := by
  have h := unitaryFourier_smulLeftCLM_inner ψ (unitVec j)
  change unitaryFourier E2 ℂ₂ (schwartzCoordOp j ψ) =
    Complex.I • ∂_{unitVec j} (unitaryFourier E2 ℂ₂ ψ) at h
  rw [h, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem rotationPlane_unitVec {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    rotationPlane (σ * (π / 2)) (unitVec 0 : E2) = σ • unitVec 1 ∧
      rotationPlane (-(σ * (π / 2))) (unitVec 0 : E2) = (-σ) • unitVec 1 ∧
      rotationPlane (σ * (π / 2)) (unitVec 1 : E2) = (-σ) • unitVec 0 ∧
      rotationPlane (-(σ * (π / 2))) (unitVec 1 : E2) = σ • unitVec 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [(rotationPlane_sign_mul_pi_div_two hσ _).1,
      (rotationPlane_sign_mul_pi_div_two hσ _).2, unitVec, quarterTurn_single_zero,
      quarterTurn_single_one, smul_neg, neg_smul, neg_neg]

/-- `∂₁ 𝓕_{𝓗^±}[ψ] = ±e₁₂ 𝓕_{𝓗^±}[x₂ψ]`, `∂₂ 𝓕_{𝓗^±}[ψ] = ∓e₁₂ 𝓕_{𝓗^±}[x₁ψ]`. -/
theorem derivOp_planeCliffordFourierSchwartz {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ψ : CliffordSchwartz 2) :
    schwartzDerivOp 0 (planeCliffordFourierSchwartz σ ψ) =
        (σ : ℂ) • schwartzE (planeCliffordFourierSchwartz σ (schwartzCoordOp 1 ψ)) ∧
      schwartzDerivOp 1 (planeCliffordFourierSchwartz σ ψ) =
        (-σ : ℂ) • schwartzE (planeCliffordFourierSchwartz σ (schwartzCoordOp 0 ψ)) := by
  obtain ⟨r1, r2, r3, r4⟩ := rotationPlane_unitVec hσ
  have hexp : ∀ j : Fin 2, schwartzDerivOp j (planeCliffordFourierSchwartz σ ψ) =
      postcompCLM idemPlusL (compCLMOfContinuousLinearEquiv ℂ
        (rotationPlane (σ * (π / 2))).toContinuousLinearEquiv
          (∂_{rotationPlane (σ * (π / 2)) (unitVec j)} (unitaryFourier E2 ℂ₂ ψ))) +
      postcompCLM idemMinusL (compCLMOfContinuousLinearEquiv ℂ
        (rotationPlane (-(σ * (π / 2)))).toContinuousLinearEquiv
          (∂_{rotationPlane (-(σ * (π / 2))) (unitVec j)} (unitaryFourier E2 ℂ₂ ψ))) := by
    intro j
    rw [schwartzDerivOp_apply, planeCliffordFourierSchwartz, ContinuousLinearMap.comp_apply,
      planeRotationSum, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      lineDerivOp_add, lineDerivOp_postcompCLM, lineDerivOp_postcompCLM,
      lineDerivOp_compCLMOfContinuousLinearEquiv, lineDerivOp_compCLMOfContinuousLinearEquiv,
      unitaryFourierCLM_apply]
    rfl
  constructor <;> refine SchwartzMap.ext fun y => ?_
  · rw [hexp, r1, r2, lineDerivOp_left_smul, lineDerivOp_left_smul, lineDerivOp_unitaryFourier]
    rw [smul_apply, schwartzE_apply, planeCliffordFourierSchwartz_apply']
    simp only [add_apply, postcompCLM_apply, compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, smul_apply,
      cliffordCoordMulL_apply]
    generalize unitaryFourier E2 ℂ₂ (schwartzCoordOp 1 ψ) (rotationPlane (σ * (π / 2)) y) = u
    generalize unitaryFourier E2 ℂ₂ (schwartzCoordOp 1 ψ) (rotationPlane (-(σ * (π / 2))) y) = u'
    rw [map_add, planeE_idemPlus_eq, planeE_idemMinus_eq]
    simp only [← Complex.coe_smul, cliffordCoordMul_smul_right, smul_add, smul_smul]
    congr 1; congr 1; push_cast; ring
  · rw [hexp, r3, r4, lineDerivOp_left_smul, lineDerivOp_left_smul, lineDerivOp_unitaryFourier]
    rw [smul_apply, schwartzE_apply, planeCliffordFourierSchwartz_apply']
    simp only [add_apply, postcompCLM_apply, compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, smul_apply,
      cliffordCoordMulL_apply]
    generalize unitaryFourier E2 ℂ₂ (schwartzCoordOp 0 ψ) (rotationPlane (σ * (π / 2)) y) = u
    generalize unitaryFourier E2 ℂ₂ (schwartzCoordOp 0 ψ) (rotationPlane (-(σ * (π / 2))) y) = u'
    rw [map_add, planeE_idemPlus_eq, planeE_idemMinus_eq]
    simp only [← Complex.coe_smul, cliffordCoordMul_smul_right, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> push_cast <;> ring

/-! ## Monomials and derivatives of `𝓕_{𝓗^±}[φ]` -/

section Intertwining

variable {σ : ℝ}

local notation "𝔉" σ =>
  ((planeCliffordFourierSchwartz σ : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2) :
    Module.End ℂ (CliffordSchwartz 2))

theorem schwartzE_commute_derivOp (j : Fin 2) : Commute schwartzE (schwartzDerivOp j) := by
  have h0 := (schwartzDiracWeyl 2).G_D 0 j
  have h1 := (schwartzDiracWeyl 2).G_D 1 j
  change schwartzCliffordOp _ * schwartzDerivOp j = schwartzDerivOp j * schwartzCliffordOp _
    at h0 h1
  change schwartzCliffordOp (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) * _ = _
  rw [← schwartzCliffordOp_mul, mul_assoc, h1, ← mul_assoc, h0, mul_assoc, schwartzCliffordOp_mul]
  rfl

theorem schwartzE_commute_coordOp (j : Fin 2) : Commute schwartzE (schwartzCoordOp j) := by
  have h0 := (schwartzDiracWeyl 2).G_X 0 j
  have h1 := (schwartzDiracWeyl 2).G_X 1 j
  change schwartzCliffordOp _ * schwartzCoordOp j = schwartzCoordOp j * schwartzCliffordOp _
    at h0 h1
  change schwartzCliffordOp (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) * _ = _
  rw [← schwartzCliffordOp_mul, mul_assoc, h1, ← mul_assoc, h0, mul_assoc, schwartzCliffordOp_mul]
  rfl

theorem schwartzE_commute_planeCliffordFourierSchwartz : Commute schwartzE (𝔉 σ) := by
  refine LinearMap.ext fun ψ => SchwartzMap.ext fun y => ?_
  change planeE (planeCliffordFourierSchwartz σ ψ y) =
    planeCliffordFourierSchwartz σ (schwartzE ψ) y
  rw [planeCliffordFourierSchwartz_apply', planeCliffordFourierSchwartz_apply',
    show schwartzE ψ = postcompCLM planeE ψ from rfl, unitaryFourier_postcompCLM, map_add,
    planeE_cliffordCoordMul_idemPlus, planeE_cliffordCoordMul_idemMinus]
  rfl

theorem norm_schwartzE_pow_apply (n : ℕ) (ψ : CliffordSchwartz 2) (y : E2) :
    ‖(schwartzE ^ n) ψ y‖ = ‖ψ y‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, schwartzE_apply, ← ih]
    exact norm_cliffordMulC_of_conj_mul (by rw [cliffordConj_bivector12, neg_mul,
      bivector12_mul_self, neg_neg]) _

theorem mul_planeCliffordFourierSchwartz_eq (hσ : σ = 1 ∨ σ = -1) :
    schwartzCoordOp 0 * (𝔉 σ) = (σ : ℂ) • (schwartzE * (𝔉 σ) * schwartzDerivOp 1) ∧
      schwartzCoordOp 1 * (𝔉 σ) = (-σ : ℂ) • (schwartzE * (𝔉 σ) * schwartzDerivOp 0) ∧
      schwartzDerivOp 0 * (𝔉 σ) = (σ : ℂ) • (schwartzE * (𝔉 σ) * schwartzCoordOp 1) ∧
      schwartzDerivOp 1 * (𝔉 σ) = (-σ : ℂ) • (schwartzE * (𝔉 σ) * schwartzCoordOp 0) :=
  ⟨LinearMap.ext fun ψ => (coordOp_planeCliffordFourierSchwartz hσ ψ).1,
    LinearMap.ext fun ψ => (coordOp_planeCliffordFourierSchwartz hσ ψ).2,
    LinearMap.ext fun ψ => (derivOp_planeCliffordFourierSchwartz hσ ψ).1,
    LinearMap.ext fun ψ => (derivOp_planeCliffordFourierSchwartz hσ ψ).2⟩

end Intertwining

section Monomials

variable {σ : ℝ}

local notation "𝔉" σ =>
  ((planeCliffordFourierSchwartz σ : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2) :
    Module.End ℂ (CliffordSchwartz 2))

theorem planePartialMonomial_mul_planeCliffordFourierSchwartz (hσ : σ = 1 ∨ σ = -1) (β : ℕ × ℕ) :
    planePartialMonomial ℂ₂ β * (𝔉 σ) = ((σ : ℂ) ^ β.1 * (-σ : ℂ) ^ β.2) •
      (schwartzE ^ (β.2 + β.1) * (𝔉 σ) * (schwartzCoordOp 1 ^ β.1 * schwartzCoordOp 0 ^ β.2)) := by
  obtain ⟨-, -, hD0, hD1⟩ := mul_planeCliffordFourierSchwartz_eq hσ
  have h0 := pow_mul_eq_smul_pow_mul_mul_pow hD0 (schwartzE_commute_derivOp 0) β.1
  have h1 := pow_mul_eq_smul_pow_mul_mul_pow hD1 (schwartzE_commute_derivOp 1) β.2
  rw [planePartialMonomial_eq_schwartzDerivOp, mul_assoc, h1,
    pow_mul_smul_eq_smul_pow_add_mul_mul h0 (schwartzE_commute_derivOp 0)]

theorem planeCoordMonomial_mul_smul_eq (hσ : σ = 1 ∨ σ = -1) (α : ℕ × ℕ) (d : ℂ) (n : ℕ)
    (C : Module.End ℂ (CliffordSchwartz 2)) :
    planeCoordMonomial ℂ₂ α * (d • (schwartzE ^ n * (𝔉 σ) * C)) =
      ((σ : ℂ) ^ α.1 * ((-σ : ℂ) ^ α.2 * d)) • (schwartzE ^ (n + α.2 + α.1) * (𝔉 σ) *
        (schwartzDerivOp 1 ^ α.1 * (schwartzDerivOp 0 ^ α.2 * C))) := by
  obtain ⟨hX0, hX1, -, -⟩ := mul_planeCliffordFourierSchwartz_eq hσ
  have h0 := pow_mul_eq_smul_pow_mul_mul_pow hX0 (schwartzE_commute_coordOp 0) α.1
  have h1 := pow_mul_eq_smul_pow_mul_mul_pow hX1 (schwartzE_commute_coordOp 1) α.2
  rw [planeCoordMonomial_eq_schwartzCoordOp, mul_assoc,
    pow_mul_smul_eq_smul_pow_add_mul_mul h1 (schwartzE_commute_coordOp 1),
    pow_mul_smul_eq_smul_pow_add_mul_mul h0 (schwartzE_commute_coordOp 0)]

/-- **`y^α ∂^β 𝓕_{𝓗^±}[φ] = c e₁₂ⁿ 𝓕_{𝓗^±}[∂^{α'}(x^{β'}φ)]`**, `|c| = 1`, `α' = (α₂, α₁)`,
`β' = (β₂, β₁)`. -/
theorem norm_planeCoordMonomial_planePartialMonomial_planeCliffordFourierSchwartz
    (hσ : σ = 1 ∨ σ = -1) (α β : ℕ × ℕ) (φ : CliffordSchwartz 2) (y : E2) :
    ‖planeCoordMonomial ℂ₂ α (planePartialMonomial ℂ₂ β (planeCliffordFourierSchwartz σ φ)) y‖ =
      ‖planeCliffordFourierSchwartz σ
        (planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ)) y‖ := by
  have hT : planeCoordMonomial ℂ₂ α * (planePartialMonomial ℂ₂ β * (𝔉 σ)) =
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
  have hc : ‖((σ : ℂ) ^ α.1 * ((-σ : ℂ) ^ α.2 * ((σ : ℂ) ^ β.1 * (-σ : ℂ) ^ β.2)))‖ = 1 := by
    have : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    simp [this]
  have h := congrArg (fun T : Module.End ℂ (CliffordSchwartz 2) => ‖T φ y‖) hT
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, smul_apply, norm_smul, hc, one_mul,
    norm_schwartzE_pow_apply] at h
  exact h

end Monomials

/-! ## The inequality (3) -/

/-- **[BDeSS06, Theorem 5.2, (3)], p. 9**: `p*_{ℓ,k}(𝓕_{𝓗^±}[φ]) ≤ C p_{ℓ+2,k}(φ)`. -/
theorem seminormStar_planeCliffordFourierSchwartz_le {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ℓ k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : CliffordSchwartz 2,
      seminormStar ℓ k (planeCliffordFourierSchwartz σ φ) ≤ C * seminormP (ℓ + 2) k φ := by
  have hC : ∀ α β : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : CliffordSchwartz 2) (x : E2),
      ‖planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ) x‖ ≤
        C * ((1 + ‖x‖ ^ 2) ^ (β.2 + β.1) *
          ∑ γ ∈ multiIndexSet (α.2 + α.1), ‖planePartialMonomial ℂ₂ γ φ x‖) := fun α β => by
    obtain ⟨C, hC0, hC⟩ := exists_bound_of_mem_planeLeibnizSpan
      (planePartialMonomial_mul_planeCoordMonomial_mem (H := ℂ₂) (α.2, α.1) (β.2, β.1))
    exact ⟨C, hC0, fun φ x => hC φ x⟩
  choose C hC0 hC using hC
  set W := ∫ x : E2, ((1 + ‖x‖ ^ 2) ^ 2)⁻¹
  have hW : 0 ≤ W := integral_nonneg fun x => by positivity
  set K := ∑ α ∈ multiIndexSet k, ∑ β ∈ multiIndexSet ℓ, (2 * π)⁻¹ * (C α β * W)
  have hK : ∀ α ∈ multiIndexSet k, ∀ β ∈ multiIndexSet ℓ, (2 * π)⁻¹ * (C α β * W) ≤ K :=
    fun α hα β hβ => by
      have h1 : (2 * π)⁻¹ * (C α β * W) ≤ ∑ β ∈ multiIndexSet ℓ, (2 * π)⁻¹ * (C α β * W) :=
        Finset.single_le_sum (f := fun β => (2 * π)⁻¹ * (C α β * W))
          (fun β _ => by have := hC0 α β; positivity) hβ
      exact h1.trans (Finset.single_le_sum (f := fun α => ∑ β ∈ multiIndexSet ℓ,
        (2 * π)⁻¹ * (C α β * W)) (fun α _ => Finset.sum_nonneg fun β _ => by
          have := hC0 α β; positivity) hα)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => by
    have := hC0 α β; positivity
  refine ⟨K, hK0, fun φ => ?_⟩
  refine ciSup_le fun y => ciSup_le fun α => ciSup_le fun β => ?_
  obtain ⟨α, hα⟩ := α
  obtain ⟨β, hβ⟩ := β
  rw [mem_multiIndexSet] at hα hβ
  set ψ := planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ)
  rw [norm_planeCoordMonomial_planePartialMonomial_planeCliffordFourierSchwartz hσ,
    planeCliffordFourierSchwartz_apply hσ]
  refine (norm_planeCliffordFourier_le σ ψ y).trans ?_
  have hpt : ∀ x : E2, ‖ψ x‖ ≤ C α β * seminormP (ℓ + 2) k φ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
    intro x
    have hx1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h1 := hC α β φ x
    have h2 : (1 + ‖x‖ ^ 2) ^ (β.2 + β.1) ≤ (1 + ‖x‖ ^ 2) ^ ℓ :=
      pow_le_pow_right₀ hx1 (by omega)
    have h3 : ∑ γ ∈ multiIndexSet (α.2 + α.1), ‖planePartialMonomial ℂ₂ γ φ x‖ ≤
        ∑ γ ∈ multiIndexSet k, ‖planePartialMonomial ℂ₂ γ φ x‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun γ hγ => mem_multiIndexSet.2 ((mem_multiIndexSet.1 hγ).trans (by omega)))
        (fun _ _ _ => norm_nonneg _)
    have h4 := le_planeSeminormP (ℓ + 2) k φ x
    have hpos : 0 < (1 + ‖x‖ ^ 2) ^ 2 := by positivity
    have hS : 0 ≤ ∑ γ ∈ multiIndexSet k, ‖planePartialMonomial ℂ₂ γ φ x‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ‖ψ x‖ ≤ C α β *
          ((1 + ‖x‖ ^ 2) ^ ℓ * ∑ γ ∈ multiIndexSet k, ‖planePartialMonomial ℂ₂ γ φ x‖) := by
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (hC0 α β))
          exact mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = C α β * ((1 + ‖x‖ ^ 2) ^ (ℓ + 2) *
            ∑ γ ∈ multiIndexSet k, ‖planePartialMonomial ℂ₂ γ φ x‖) *
          ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ C α β * seminormP (ℓ + 2) k φ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
          gcongr
          exact hC0 α β
  have hint : ∫ x, ‖ψ x‖ ≤ C α β * seminormP (ℓ + 2) k φ * W := by
    rw [← integral_const_mul]
    exact integral_mono ψ.integrable.norm (integrable_inv_one_add_norm_sq_sq_plane.const_mul _) hpt
  calc (2 * π)⁻¹ * ∫ x, ‖ψ x‖ ≤ (2 * π)⁻¹ * (C α β * seminormP (ℓ + 2) k φ * W) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = (2 * π)⁻¹ * (C α β * W) * seminormP (ℓ + 2) k φ := by ring
    _ ≤ K * seminormP (ℓ + 2) k φ :=
        mul_le_mul_of_nonneg_right (hK α (mem_multiIndexSet.2 hα) β (mem_multiIndexSet.2 hβ))
          (planeSeminormP_nonneg _ _ _)

/-! ## The two systems of seminorms generate the topology of `𝓢(ℝ²; ℂ₂)` -/

/-- **[BDeSS06, Theorem 5.2], p. 9**: the seminorms `p_{ℓ,k}` generate the topology of
`𝓢(ℝ²; ℂ₂)`. -/
theorem withSeminorms_seminormP : WithSeminorms seminormPSeminorm :=
  withSeminorms_planeSeminormP

/-- **[BDeSS06, Theorem 5.2], p. 9**: the seminorms `p*_{ℓ,k}` generate the topology of
`𝓢(ℝ²; ℂ₂)`. -/
theorem withSeminorms_seminormStar : WithSeminorms seminormStarSeminorm :=
  withSeminorms_planeSeminormStar

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral

/-!
# The Cauchy integral formula on a polydisc

[BDeSLES12, (1)].

For a polydisc `D̃ = ∏ⱼ D̃ⱼ`, `D̃ⱼ` the closed disc of centre `cⱼ` and radius `Rⱼ > 0`, and `f`
complex differentiable on `D̃` with values in a complex Banach space, the integral over the
distinguished boundary `∂₀D̃ = ∏ⱼ ∂D̃ⱼ` (mathlib's `torusIntegral`, the iterated contour integral
`∮ ⋯ ∮ (·) dξ₁ ⋯ dξₙ`) reproduces `f` inside:

`f(z) = (2πi)^{−n} ∯_{∂₀D̃} f(ξ)/((ξ₁ − z₁) ⋯ (ξₙ − zₙ)) dξ₁ ⋯ dξₙ`, `zⱼ ∈ D̃ⱼ°`

(`torusIntegral_prod_sub_inv_smul`), by induction on `n`: the torus integral is the contour
integral in `ξ₁` of the torus integral in the remaining variables (`torusIntegral_succ`), the
inner one is `(2πi)^{n} f(ξ₁, z₂, …, zₙ)/(ξ₁ − z₁)` by induction, and the outer one is the
one-variable formula (`DifferentiableOn.circleIntegral_sub_inv_smul`).

* `closedPolydisc`, `openPolydisc` — `∏ⱼ B̄(cⱼ, Rⱼ)` and `∏ⱼ B(cⱼ, Rⱼ)`;
* `torusIntegrable_prod_sub_inv_smul` — the integrand is integrable on the torus;
* `torusIntegral_prod_sub_inv_smul` — **the Cauchy integral formula on a polydisc**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Metric Real

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The closed polydisc `∏ⱼ B̄(cⱼ, Rⱼ)` of `ℂⁿ`. -/
def closedPolydisc {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℝ) : Set (Fin n → ℂ) :=
  univ.pi fun j => closedBall (c j) (R j)

/-- The open polydisc `∏ⱼ B(cⱼ, Rⱼ)` of `ℂⁿ`. -/
def openPolydisc {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℝ) : Set (Fin n → ℂ) :=
  univ.pi fun j => ball (c j) (R j)

theorem torusMap_mem_closedPolydisc {n : ℕ} (c : Fin n → ℂ) {R : Fin n → ℝ} (hR : ∀ j, 0 ≤ R j)
    (θ : Fin n → ℝ) : torusMap c R θ ∈ closedPolydisc c R := fun j _ => by
  simp [torusMap, dist_eq_norm, abs_of_nonneg (hR j)]

/-- The integrand `(∏ⱼ (ξⱼ − zⱼ))⁻¹ f(ξ)` of the Cauchy formula is integrable on the torus, for `f`
continuous on the closed polydisc and `z` in the open one. -/
theorem torusIntegrable_prod_sub_inv_smul {n : ℕ} {c z : Fin n → ℂ} {R : Fin n → ℝ}
    (hR : ∀ j, 0 ≤ R j) {f : (Fin n → ℂ) → E} (hf : ContinuousOn f (closedPolydisc c R))
    (hz : z ∈ openPolydisc c R) :
    TorusIntegrable (fun ξ => (∏ j, (ξ j - z j))⁻¹ • f ξ) c R := by
  have hne : ∀ θ j, torusMap c R θ j - z j ≠ 0 := fun θ j h => by
    have h1 := hz j (mem_univ j)
    have h2 : ‖torusMap c R θ j - c j‖ = R j := by
      simp [torusMap, abs_of_nonneg (hR j)]
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h, h2] at h1
    exact lt_irrefl _ h1
  have hcont : Continuous fun θ : Fin n → ℝ =>
      (∏ j, (torusMap c R θ j - z j))⁻¹ • f (torusMap c R θ) := by
    have htm : Continuous (torusMap c R) := by unfold torusMap; fun_prop
    refine Continuous.smul ?_ (hf.comp_continuous htm (torusMap_mem_closedPolydisc c hR))
    exact (continuous_finsetProd _ fun j _ => (continuous_apply j).comp htm |>.sub
      continuous_const).inv₀ fun θ => Finset.prod_ne_zero_iff.2 fun j _ => hne θ j
  exact hcont.integrableOn_Icc

/-- **The Cauchy integral formula on a polydisc**: for `f` complex differentiable on the closed
polydisc `D̃ = ∏ⱼ B̄(cⱼ, Rⱼ)`, `Rⱼ > 0`, and `z` in the open polydisc,
`∯_{∂₀D̃} (∏ⱼ (ξⱼ − zⱼ))⁻¹ f(ξ) dξ = (2πi)ⁿ f(z)`. -/
theorem torusIntegral_prod_sub_inv_smul [CompleteSpace E] {n : ℕ} {c z : Fin n → ℂ} {R : Fin n → ℝ}
    (hR : ∀ j, 0 < R j) {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (closedPolydisc c R))
    (hz : z ∈ openPolydisc c R) :
    (∯ ξ in T(c, R), (∏ j, (ξ j - z j))⁻¹ • f ξ) = (2 * π * I) ^ n • f z := by
  induction n with
  | zero => simp [Subsingleton.elim z c]
  | succ n ih =>
    rw [torusIntegral_succ (torusIntegrable_prod_sub_inv_smul (fun j => (hR j).le)
      hf.continuousOn hz)]
    have hz0 : z 0 ∈ ball (c 0) (R 0) := hz 0 (mem_univ _)
    have hzs : z ∘ Fin.succ ∈ openPolydisc (c ∘ Fin.succ) (R ∘ Fin.succ) :=
      fun j _ => hz j.succ (mem_univ _)
    -- the inner integral, for `ξ₁` on the circle
    have hinner : ∀ x ∈ sphere (c 0) (R 0),
        (∯ y in T(c ∘ Fin.succ, R ∘ Fin.succ),
            (∏ j, ((Fin.cons x y : Fin (n + 1) → ℂ) j - z j))⁻¹ • f (Fin.cons x y)) =
          (x - z 0)⁻¹ • ((2 * π * I) ^ n • f (Fin.cons x (z ∘ Fin.succ))) := fun x hx => by
      have hxD : x ∈ closedBall (c 0) (R 0) := sphere_subset_closedBall hx
      have hfx : DifferentiableOn ℂ (fun y => f (Fin.cons x y))
          (closedPolydisc (c ∘ Fin.succ) (R ∘ Fin.succ)) := by
        refine hf.comp (Differentiable.differentiableOn (by fun_prop)) ?_
        intro y hy j _
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hxD
        · simpa using hy i (mem_univ _)
      rw [← ih (fun j => hR _) hfx hzs, ← torusIntegral_smul]
      congr 1
      funext y
      rw [Fin.prod_univ_succ, smul_smul, mul_inv]
      simp
    have hg : DifferentiableOn ℂ (fun x => f (Fin.cons x (z ∘ Fin.succ))) (closedBall (c 0) (R 0)) := by
      refine hf.comp (Differentiable.differentiableOn (by fun_prop)) ?_
      intro x hx j _
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hx
      · simpa using (ball_subset_closedBall (hzs i (mem_univ _)))
    rw [circleIntegral.integral_congr (hR 0).le hinner]
    simp_rw [smul_comm _ ((2 * π * I) ^ n)]
    rw [circleIntegral.integral_smul, hg.circleIntegral_sub_inv_smul hz0, smul_smul, ← pow_succ]
    congr 2
    exact Fin.cons_self_tail z

/-- **The Cauchy integral formula on a polydisc**, solved for `f`:
`f(z) = (2πi)^{−n} ∯_{∂₀D̃} f(ξ)/((ξ₁ − z₁) ⋯ (ξₙ − zₙ)) dξ`. -/
theorem eq_inv_smul_torusIntegral [CompleteSpace E] {n : ℕ} {c z : Fin n → ℂ} {R : Fin n → ℝ}
    (hR : ∀ j, 0 < R j) {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (closedPolydisc c R))
    (hz : z ∈ openPolydisc c R) :
    f z = ((2 * π * I) ^ n)⁻¹ • ∯ ξ in T(c, R), (∏ j, (ξ j - z j))⁻¹ • f ξ := by
  rw [torusIntegral_prod_sub_inv_smul hR hf hz, smul_smul, inv_mul_cancel₀ (pow_ne_zero _
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero)),
    one_smul]

end ClassicalAnalysis

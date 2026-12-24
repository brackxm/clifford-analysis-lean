/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A coupled pair of constant-coefficient second-order equations

Clifford-free.  For `n : ℝ` the system

`α'' + n² α + 2n β' = 0`,  `β'' + n² β + 2n α' = 0`

on `ℝ` is the one [MPS10, p. 4] obtains by separating variables, `f₁ = α(x₁) cos(n x₂)`,
`f₂ = β(x₁) sin(n x₂)`, in the inframonogenic equation of the plane
(`CliffordAnalysis/Harmonic/InframonogenicPlane.lean`).  It decouples: `s = α + β` solves
`s'' + 2n s' + n² s = 0` and `d = α − β` solves `d'' − 2n d' + n² d = 0`, both with a double
characteristic root, and `z = s e^{nt}` (resp. `d e^{−nt}`) has `z'' = 0`, so `z` is affine.

## Main results

* `ConstantCoefficientPair` — the system.
* `constantCoefficientPairFirst`, `constantCoefficientPairSecond` — the solutions
  `α = (c₁ + c₂ t) e^{nt} + (c₃ + c₄ t) e^{−nt}`, `β = (c₃ + c₄ t) e^{−nt} − (c₁ + c₂ t) e^{nt}`
  printed in [MPS10, p. 4, (2)–(3)].
* `constantCoefficientPair_iff` — **[MPS10, p. 4, "Solving this system"]**: the `C²` solutions
  of the system are exactly these.
* `deriv_deriv_constantCoefficientPairFirst`, `deriv_deriv_constantCoefficientPairSecond` —
  `α'' = n² α + 2n (c₂ e^{nt} − c₄ e^{−nt})`, `β'' = n² β − 2n (c₂ e^{nt} + c₄ e^{−nt})`, the
  Laplacians of [MPS10, p. 5].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open Real

/-- **[MPS10, p. 4]** The coupled system `α'' + n² α + 2n β' = 0`, `β'' + n² β + 2n α' = 0`
on `ℝ`. -/
def ConstantCoefficientPair (n : ℝ) (α β : ℝ → ℝ) : Prop :=
  ∀ t, deriv (deriv α) t + n ^ 2 * α t + 2 * n * deriv β t = 0 ∧
    deriv (deriv β) t + n ^ 2 * β t + 2 * n * deriv α t = 0

/-- **[MPS10, p. 4, (2)]** The first solution component
`α(t) = (c₁ + c₂ t) e^{nt} + (c₃ + c₄ t) e^{−nt}`. -/
def constantCoefficientPairFirst (c₁ c₂ c₃ c₄ n t : ℝ) : ℝ :=
  (c₁ + c₂ * t) * exp (n * t) + (c₃ + c₄ * t) * exp (-n * t)

/-- **[MPS10, p. 4, (3)]** The second solution component
`β(t) = (c₃ + c₄ t) e^{−nt} − (c₁ + c₂ t) e^{nt}`. -/
def constantCoefficientPairSecond (c₁ c₂ c₃ c₄ n t : ℝ) : ℝ :=
  (c₃ + c₄ * t) * exp (-n * t) - (c₁ + c₂ * t) * exp (n * t)

private theorem hasDerivAt_affine_mul_exp (p q b t : ℝ) :
    HasDerivAt (fun t => (p + q * t) * exp (b * t)) ((q + b * (p + q * t)) * exp (b * t)) t := by
  have h1 : HasDerivAt (fun t => p + q * t) q t := by
    simpa using ((hasDerivAt_id' t).const_mul q).const_add p
  have h2 : HasDerivAt (fun t => exp (b * t)) (exp (b * t) * b) t := by
    simpa using ((hasDerivAt_id' t).const_mul b).exp
  convert h1.mul h2 using 1
  ring

/-- `(p + q t) e^{bt} + (r + s t) e^{−bt}` and its first derivative. -/
private theorem hasDerivAt_pair (p q r s b t : ℝ) :
    HasDerivAt (fun t => (p + q * t) * exp (b * t) + (r + s * t) * exp (-b * t))
      ((q + b * (p + q * t)) * exp (b * t) + (s + -b * (r + s * t)) * exp (-b * t)) t :=
  (hasDerivAt_affine_mul_exp p q b t).add (hasDerivAt_affine_mul_exp r s (-b) t)

private theorem deriv_pair (p q r s b : ℝ) :
    deriv (fun t => (p + q * t) * exp (b * t) + (r + s * t) * exp (-b * t)) =
      fun t => ((q + b * p) + b * q * t) * exp (b * t) +
        ((s - b * r) + -b * s * t) * exp (-b * t) := by
  funext t
  rw [(hasDerivAt_pair p q r s b t).deriv]
  ring

private theorem deriv_deriv_pair (p q r s b t : ℝ) :
    deriv (deriv (fun t => (p + q * t) * exp (b * t) + (r + s * t) * exp (-b * t))) t =
      (2 * b * q + b ^ 2 * (p + q * t)) * exp (b * t) +
        (-2 * b * s + b ^ 2 * (r + s * t)) * exp (-b * t) := by
  rw [deriv_pair, (hasDerivAt_pair _ _ _ _ b t).deriv]
  ring

private theorem constantCoefficientPairSecond_eq (c₁ c₂ c₃ c₄ n : ℝ) :
    constantCoefficientPairSecond c₁ c₂ c₃ c₄ n =
      fun t => (-c₁ + -c₂ * t) * exp (n * t) + (c₃ + c₄ * t) * exp (-n * t) := by
  funext t
  simp only [constantCoefficientPairSecond]
  ring

private theorem constantCoefficientPairFirst_eq (c₁ c₂ c₃ c₄ n : ℝ) :
    constantCoefficientPairFirst c₁ c₂ c₃ c₄ n =
      fun t => (c₁ + c₂ * t) * exp (n * t) + (c₃ + c₄ * t) * exp (-n * t) :=
  rfl

private theorem deriv_constantCoefficientPairFirst (c₁ c₂ c₃ c₄ n t : ℝ) :
    deriv (constantCoefficientPairFirst c₁ c₂ c₃ c₄ n) t =
      ((c₂ + n * c₁) + n * c₂ * t) * exp (n * t) +
        ((c₄ - n * c₃) + -n * c₄ * t) * exp (-n * t) := by
  rw [constantCoefficientPairFirst_eq, deriv_pair]

private theorem deriv_constantCoefficientPairSecond (c₁ c₂ c₃ c₄ n t : ℝ) :
    deriv (constantCoefficientPairSecond c₁ c₂ c₃ c₄ n) t =
      ((-c₂ + n * -c₁) + n * -c₂ * t) * exp (n * t) +
        ((c₄ - n * c₃) + -n * c₄ * t) * exp (-n * t) := by
  rw [constantCoefficientPairSecond_eq, deriv_pair]

/-- `α'' = n² α + 2n (c₂ e^{nt} − c₄ e^{−nt})` for the first component. -/
theorem deriv_deriv_constantCoefficientPairFirst (c₁ c₂ c₃ c₄ n t : ℝ) :
    deriv (deriv (constantCoefficientPairFirst c₁ c₂ c₃ c₄ n)) t =
      n ^ 2 * constantCoefficientPairFirst c₁ c₂ c₃ c₄ n t +
        2 * n * (c₂ * exp (n * t) - c₄ * exp (-n * t)) := by
  rw [constantCoefficientPairFirst_eq, deriv_deriv_pair]
  ring

/-- `β'' = n² β − 2n (c₂ e^{nt} + c₄ e^{−nt})` for the second component. -/
theorem deriv_deriv_constantCoefficientPairSecond (c₁ c₂ c₃ c₄ n t : ℝ) :
    deriv (deriv (constantCoefficientPairSecond c₁ c₂ c₃ c₄ n)) t =
      n ^ 2 * constantCoefficientPairSecond c₁ c₂ c₃ c₄ n t -
        2 * n * (c₂ * exp (n * t) + c₄ * exp (-n * t)) := by
  rw [constantCoefficientPairSecond_eq, deriv_deriv_pair]
  ring

/-- The first component is smooth. -/
theorem contDiff_constantCoefficientPairFirst (c₁ c₂ c₃ c₄ n : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (constantCoefficientPairFirst c₁ c₂ c₃ c₄ n) := by
  unfold constantCoefficientPairFirst
  fun_prop

/-- The second component is smooth. -/
theorem contDiff_constantCoefficientPairSecond (c₁ c₂ c₃ c₄ n : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (constantCoefficientPairSecond c₁ c₂ c₃ c₄ n) := by
  unfold constantCoefficientPairSecond
  fun_prop

/-- The functions (2)–(3) of [MPS10, p. 4] solve the system, for all `cⱼ` and `n`. -/
theorem constantCoefficientPair_first_second (c₁ c₂ c₃ c₄ n : ℝ) :
    ConstantCoefficientPair n (constantCoefficientPairFirst c₁ c₂ c₃ c₄ n)
      (constantCoefficientPairSecond c₁ c₂ c₃ c₄ n) := by
  intro t
  rw [deriv_deriv_constantCoefficientPairFirst, deriv_deriv_constantCoefficientPairSecond,
    deriv_constantCoefficientPairFirst, deriv_constantCoefficientPairSecond]
  simp only [constantCoefficientPairFirst, constantCoefficientPairSecond]
  constructor <;> ring

/-- A `C²` solution of `u'' + 2a u' + a² u = 0` (double root `−a`) is `(p + q t) e^{−at}`:
`w = (u e^{at})'` has `w' = 0`, and then `u e^{at} − w t` is constant. -/
private theorem exists_affine_of_double_root {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (a : ℝ)
    (h : ∀ t, deriv (deriv u) t + 2 * a * deriv u t + a ^ 2 * u t = 0) :
    ∃ p q : ℝ, ∀ t, u t = (p + q * t) * exp (-a * t) := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv u) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hu).2.2.differentiable (by norm_num)
  have he : ∀ t, HasDerivAt (fun t => exp (a * t)) (exp (a * t) * a) t := fun t => by
    simpa using ((hasDerivAt_id' t).const_mul a).exp
  set w : ℝ → ℝ := fun t => deriv u t * exp (a * t) + a * (u t * exp (a * t)) with hw
  have hwd : ∀ t, HasDerivAt w 0 t := fun t => by
    have := ((hd' t).hasDerivAt.mul (he t)).add
      (((hd t).hasDerivAt.mul (he t)).const_mul a)
    convert this using 1
    linear_combination (-exp (a * t)) * h t
  have hw0 : ∀ t, w t = w 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hwd t).differentiableAt) (fun t => (hwd t).deriv) t 0
  set y : ℝ → ℝ := fun t => u t * exp (a * t) - w 0 * t with hy
  have hyd : ∀ t, HasDerivAt y 0 t := fun t => by
    have := ((hd t).hasDerivAt.mul (he t)).sub ((hasDerivAt_id' t).const_mul (w 0))
    convert this using 1
    rw [← hw0 t]
    simp only [hw]
    ring
  refine ⟨y 0, w 0, fun t => ?_⟩
  have hyt : y t = y 0 :=
    is_const_of_deriv_eq_zero (fun t => (hyd t).differentiableAt) (fun t => (hyd t).deriv) t 0
  have hexp : exp (a * t) * exp (-a * t) = 1 := by
    rw [← exp_add, show a * t + -a * t = 0 by ring, exp_zero]
  rw [← hyt]
  simp only [hy]
  linear_combination (-u t) * hexp

/-- **[MPS10, p. 4, "Solving this system"]** The `C²` solutions on `ℝ` of
`α'' + n² α + 2n β' = 0`, `β'' + n² β + 2n α' = 0` are exactly
`α = (c₁ + c₂ t) e^{nt} + (c₃ + c₄ t) e^{−nt}`, `β = (c₃ + c₄ t) e^{−nt} − (c₁ + c₂ t) e^{nt}`,
`cⱼ ∈ ℝ`, for every `n ∈ ℝ` (`n = 0` included). -/
theorem constantCoefficientPair_iff {α β : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (n : ℝ) :
    ConstantCoefficientPair n α β ↔ ∃ c₁ c₂ c₃ c₄ : ℝ,
      α = constantCoefficientPairFirst c₁ c₂ c₃ c₄ n ∧
        β = constantCoefficientPairSecond c₁ c₂ c₃ c₄ n := by
  refine ⟨fun h => ?_, ?_⟩
  · have dα : Differentiable ℝ α := hα.differentiable (by norm_num)
    have dβ : Differentiable ℝ β := hβ.differentiable (by norm_num)
    have dα' : Differentiable ℝ (deriv α) :=
      ((contDiff_succ_iff_deriv (n := 1)).1 hα).2.2.differentiable (by norm_num)
    have dβ' : Differentiable ℝ (deriv β) :=
      ((contDiff_succ_iff_deriv (n := 1)).1 hβ).2.2.differentiable (by norm_num)
    have hs1 : deriv (fun t => α t + β t) = fun t => deriv α t + deriv β t :=
      funext fun t => deriv_add (dα t) (dβ t)
    have hs2 : deriv (deriv (fun t => α t + β t)) =
        fun t => deriv (deriv α) t + deriv (deriv β) t := by
      rw [hs1]; exact funext fun t => deriv_add (dα' t) (dβ' t)
    have hd1 : deriv (fun t => α t - β t) = fun t => deriv α t - deriv β t :=
      funext fun t => deriv_sub (dα t) (dβ t)
    have hd2 : deriv (deriv (fun t => α t - β t)) =
        fun t => deriv (deriv α) t - deriv (deriv β) t := by
      rw [hd1]; exact funext fun t => deriv_sub (dα' t) (dβ' t)
    obtain ⟨p, q, hpq⟩ := exists_affine_of_double_root (hα.add hβ) n fun t => by
      rw [hs2, hs1]
      beta_reduce
      linear_combination (h t).1 + (h t).2
    obtain ⟨p', q', hpq'⟩ := exists_affine_of_double_root (hα.sub hβ) (-n) fun t => by
      rw [hd2, hd1]
      beta_reduce
      linear_combination (h t).1 - (h t).2
    refine ⟨p' / 2, q' / 2, p / 2, q / 2, funext fun t => ?_, funext fun t => ?_⟩
    · have h1 := hpq t
      have h2 := hpq' t
      simp only [neg_neg] at h2
      simp only [constantCoefficientPairFirst]
      linear_combination (h1 + h2) / 2
    · have h1 := hpq t
      have h2 := hpq' t
      simp only [neg_neg] at h2
      simp only [constantCoefficientPairSecond]
      linear_combination (h1 - h2) / 2
  · rintro ⟨c₁, c₂, c₃, c₄, rfl, rfl⟩
    exact constantCoefficientPair_first_second c₁ c₂ c₃ c₄ n

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.VariableLimitIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# `(t⁻¹∂ₜ)ⁿ` and `(∂ₜ t⁻¹)ⁿ` in terms of `∂ₜᵛ`, and their Leibniz rules

[PS09, pp. 6 and 10]. For a smooth real function `f` on an open set `Ω ⊆ ℝᵈ` on which the coordinate
`t = tⱼ` does not vanish, the operators `D(n){f} = ((1/t)∂ₜ)ⁿ f` and `D̄(n){f} = ∂ₜ(D̄(n − 1){f}/t)`
(`invCoordDeriv j`, `derivInvCoord j`, iterated) are combinations of the partial derivatives
`∂ₜᵛ f` with coefficients the powers of `t`:

`D(n){f} = ∑_{ν ≤ n} a_ν^{(n)} ∂ₜᵛ f / t^{2n−ν}`,  `D̄(n){f} = ∑_{ν ≤ n} a_{ν+1}^{(n+1)} ∂ₜᵛ f / t^{2n−ν}`

(`pow_mul_invCoordDeriv_iterate_eqOn`, `invCoordDeriv_iterate_eqOn_sum`, and the same for
`derivInvCoord`), with the coefficients `a_ν^{(n)}` of [PS09, p. 10] (`invCoordDerivCoeff`):
`a_ν^{(n+1)} = −(2n − ν) a_ν^{(n)} + a_{ν−1}^{(n)}`, `a_1^{(n)} = (−1)^{n+1}(2n − 3)!!`, `a_n^{(n)} = 1`.

The Leibniz rules [PS09, p. 6, (iii)–(iv)]:

`D(n){fg} = ∑_ν C(n, ν) D(n − ν){f} D(ν){g}`,  `D̄(n){fg} = ∑_ν C(n, ν) D(n − ν){f} D̄(ν){g}`

(`invCoordDeriv_iterate_mul_eqOn`, `derivInvCoord_iterate_mul_eqOn`): `D` is a derivation and
`D̄(FG) = D(F) G + F D̄(G)`.

## The argument

`t^{2n} D(n){f}` is a polynomial in `t` with coefficients `∂ₜᵛ f`; differentiating it and
multiplying by `t` gives the recursion of the coefficients (`pow_succ_mul_coordDeriv_eqOn`), with
no negative powers of `t`. The Leibniz rules are Pascal's rule (`Finset.sum_choose_succ_mul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff Nat

namespace ClassicalAnalysis

/-! ## The coefficients -/

/-- **The coefficients `a_ν^{(n)}`** of [PS09, p. 10]: `a_0^{(0)} = 1` and
`a_ν^{(n+1)} = −(2n − ν) a_ν^{(n)} + a_{ν−1}^{(n)}` (`a_{−1} = 0`); `t^{2n} D(n){f} = ∑_ν a_ν^{(n)} tᵛ ∂ₜᵛ f`. -/
def invCoordDerivCoeff : ℕ → ℕ → ℝ
  | 0, ν => if ν = 0 then 1 else 0
  | n + 1, 0 => -(2 * n : ℝ) * invCoordDerivCoeff n 0
  | n + 1, ν + 1 => -((2 * n : ℝ) - (ν + 1)) * invCoordDerivCoeff n (ν + 1) + invCoordDerivCoeff n ν

theorem invCoordDerivCoeff_zero_left (ν : ℕ) :
    invCoordDerivCoeff 0 ν = if ν = 0 then 1 else 0 := by
  rw [invCoordDerivCoeff]

theorem invCoordDerivCoeff_succ_succ (n ν : ℕ) :
    invCoordDerivCoeff (n + 1) (ν + 1) =
      -((2 * n : ℝ) - (ν + 1)) * invCoordDerivCoeff n (ν + 1) + invCoordDerivCoeff n ν := by
  rw [invCoordDerivCoeff]

/-- `a_0^{(n)} = 0` for `n ≥ 1`. -/
theorem invCoordDerivCoeff_succ_zero (n : ℕ) : invCoordDerivCoeff (n + 1) 0 = 0 := by
  induction n with
  | zero => simp [invCoordDerivCoeff]
  | succ n ih => rw [invCoordDerivCoeff, ih, mul_zero]

/-- `a_ν^{(n)} = 0` for `ν > n`. -/
theorem invCoordDerivCoeff_eq_zero_of_lt {n ν : ℕ} (h : n < ν) : invCoordDerivCoeff n ν = 0 := by
  induction n generalizing ν with
  | zero => rw [invCoordDerivCoeff_zero_left, ite_eq_right (by omega)]
  | succ n ih =>
    obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + 1 := ⟨ν - 1, by omega⟩
    rw [invCoordDerivCoeff_succ_succ, ih (by omega), ih (by omega)]
    ring

/-- **[PS09, p. 10]**: `a_n^{(n)} = 1`. -/
theorem invCoordDerivCoeff_self (n : ℕ) : invCoordDerivCoeff n n = 1 := by
  induction n with
  | zero => simp [invCoordDerivCoeff]
  | succ n ih =>
    rw [invCoordDerivCoeff_succ_succ, ih, invCoordDerivCoeff_eq_zero_of_lt (by omega)]
    ring

/-- **[PS09, p. 10]**: `a_1^{(n)} = (−1)^{n+1} (2n − 3)!!` for `n ≥ 1`. -/
theorem invCoordDerivCoeff_one {n : ℕ} (hn : 1 ≤ n) :
    invCoordDerivCoeff n 1 = (-1) ^ (n + 1) * ((2 * n - 3)‼ : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [invCoordDerivCoeff]
  | succ n hn ih =>
    rw [invCoordDerivCoeff_succ_succ, ih]
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [invCoordDerivCoeff_succ_zero, add_zero]
    rcases n with _ | n
    · norm_num
    · rw [show 2 * (n + 1 + 1 + 1) - 3 = (2 * (n + 1 + 1) - 3) + 2 by omega,
        Nat.doubleFactorial_add_two, show 2 * (n + 1 + 1) - 3 + 2 = 2 * n + 3 by omega]
      push_cast
      ring

/-- **[PS09, p. 10]**: `a_ν^{(n+1)} = −(2n − ν) a_ν^{(n)} + a_{ν−1}^{(n)}`, `ν = 2, …, n`. -/
theorem invCoordDerivCoeff_succ {n ν : ℕ} (h₁ : 2 ≤ ν) :
    invCoordDerivCoeff (n + 1) ν =
      -((2 * n : ℝ) - ν) * invCoordDerivCoeff n ν + invCoordDerivCoeff n (ν - 1) := by
  obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + 1 := ⟨ν - 1, by omega⟩
  rw [invCoordDerivCoeff_succ_succ, Nat.add_sub_cancel]
  push_cast
  ring

/-! ## Differentiating along a coordinate -/

variable {d : ℕ} {Ω : Set (Fin d → ℝ)} {j : Fin d}

/-- `∂ⱼ tⱼⁿ = n tⱼⁿ⁻¹`. -/
theorem coordDeriv_coord_pow (j : Fin d) (n : ℕ) (t : Fin d → ℝ) :
    coordDeriv j (fun s => s j ^ n) t = n * t j ^ (n - 1) := by
  refine coordDeriv_eq_of_hasDerivAt j (((differentiable_apply j : Differentiable ℝ fun f : Fin d → ℝ => f j) _).pow n) ?_
  simpa using hasDerivAt_pow n (t j)

/-- `∂ⱼ ∑ᵢ cᵢ Fᵢ Hᵢ = ∑ᵢ cᵢ (∂ⱼFᵢ Hᵢ + Fᵢ ∂ⱼHᵢ)`. -/
theorem coordDeriv_sum_mul {t : Fin d → ℝ} (j : Fin d) (s : Finset ℕ) (c : ℕ → ℝ)
    {F H : ℕ → (Fin d → ℝ) → ℝ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) t)
    (hH : ∀ i ∈ s, DifferentiableAt ℝ (H i) t) :
    coordDeriv j (fun x => ∑ i ∈ s, c i * F i x * H i x) t =
      ∑ i ∈ s, c i * (coordDeriv j (F i) t * H i t + F i t * coordDeriv j (H i) t) := by
  have hd : HasFDerivAt (fun x => ∑ i ∈ s, c i * F i x * H i x)
      (∑ i ∈ s, c i • (F i t • fderiv ℝ (H i) t + H i t • fderiv ℝ (F i) t)) t := by
    refine HasFDerivAt.fun_sum fun i hi => ?_
    convert ((hF i hi).hasFDerivAt.mul (hH i hi).hasFDerivAt).const_mul (c i) using 1
    funext x; simp [mul_assoc]
  rw [coordDeriv, hd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, add_apply, smul_eq_mul, coordDeriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The `i`-th coefficient shifted: `0, c₀, c₁, …`. -/
def coeffShift (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | ν + 1 => c ν

/-- **The step of the expansions**: if `tⱼⁿ T = ∑_{ν<N} cᵥ tⱼᵛ gᵥ` on `Ω` with `gᵥ₊₁ = ∂ⱼgᵥ` and
`c_N = 0`, then `tⱼⁿ⁺¹ ∂ⱼT = ∑_{ν<N+1} ((ν − n) cᵥ + cᵥ₋₁) tⱼᵛ gᵥ` on `Ω`. -/
theorem pow_succ_mul_coordDeriv_eqOn (hΩ : IsOpen Ω) {T : (Fin d → ℝ) → ℝ}
    (hT : ContDiffOn ℝ ∞ T Ω) {g : ℕ → (Fin d → ℝ) → ℝ} (hg : ∀ ν, ContDiffOn ℝ ∞ (g ν) Ω)
    (hgs : ∀ ν, EqOn (coordDeriv j (g ν)) (g (ν + 1)) Ω) (c : ℕ → ℝ) {N : ℕ} (hcN : c N = 0)
    (n : ℕ) (h : EqOn (fun t => t j ^ n * T t) (fun t => ∑ ν ∈ range N, c ν * t j ^ ν * g ν t) Ω) :
    EqOn (fun t => t j ^ (n + 1) * coordDeriv j T t)
      (fun t => ∑ ν ∈ range (N + 1), (((ν : ℝ) - n) * c ν + coeffShift c ν) * t j ^ ν * g ν t) Ω := by
  intro t ht
  have hdiff : ∀ {w : (Fin d → ℝ) → ℝ}, ContDiffOn ℝ ∞ w Ω → DifferentiableAt ℝ w t := fun hw =>
    (hw.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)
  have hpow : ∀ k : ℕ, DifferentiableAt ℝ (fun s : Fin d → ℝ => s j ^ k) t := fun k =>
    ((differentiable_apply j : Differentiable ℝ fun f : Fin d → ℝ => f j) _).pow k
  have e := coordDeriv_congr hΩ j h ht
  have e1 := coordDeriv_sum_mul j {0} (fun _ => (1 : ℝ)) (F := fun _ s => s j ^ n)
    (H := fun _ => T) (t := t) (fun _ _ => hpow n) (fun _ _ => hdiff hT)
  have e2 := coordDeriv_sum_mul j (range N) c (F := fun ν s => s j ^ ν) (H := g) (t := t)
    (fun ν _ => hpow ν) (fun ν _ => hdiff (hg ν))
  simp only [Finset.sum_singleton, one_mul] at e1
  simp only [e1, e2, coordDeriv_coord_pow, hgs _ ht] at e
  have hn : t j * ((n : ℝ) * t j ^ (n - 1)) = n * t j ^ n := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have hν : ∀ ν : ℕ, t j * ((ν : ℝ) * t j ^ (ν - 1)) = ν * t j ^ ν := fun ν => by
    rcases ν with _ | ν
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have hT0 := h ht
  simp only at hT0
  -- `tⁿ⁺¹ ∂T = t ∂(tⁿT) − n tⁿ T`
  have key : t j ^ (n + 1) * coordDeriv j T t =
      t j * (↑n * t j ^ (n - 1) * T t + t j ^ n * coordDeriv j T t) - n * (t j ^ n * T t) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc (t j) (t j ^ n), hn, pow_succ]; ring
  have hA : ∑ ν ∈ range (N + 1), (((ν : ℝ) - n) * c ν + coeffShift c ν) * t j ^ ν * g ν t =
      ∑ ν ∈ range N, ((ν : ℝ) * c ν * t j ^ ν * g ν t - n * c ν * t j ^ ν * g ν t +
        c ν * t j ^ (ν + 1) * g (ν + 1) t) := by
    have hA1 : ∑ ν ∈ range (N + 1), ((ν : ℝ) - n) * c ν * t j ^ ν * g ν t =
        ∑ ν ∈ range N, ((ν : ℝ) - n) * c ν * t j ^ ν * g ν t := by
      rw [Finset.sum_range_succ, hcN]; ring
    have hA2 : ∑ ν ∈ range (N + 1), coeffShift c ν * t j ^ ν * g ν t =
        ∑ ν ∈ range N, c ν * t j ^ (ν + 1) * g (ν + 1) t := by
      rw [Finset.sum_range_succ']; simp [coeffShift]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hA1, hA2]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ => by ring
  beta_reduce
  rw [key, e, hT0, hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have := hν ν
  calc t j * (c ν * (↑ν * t j ^ (ν - 1) * g ν t + t j ^ ν * g (ν + 1) t)) - ↑n * (c ν * t j ^ ν * g ν t)
      = c ν * (t j * (↑ν * t j ^ (ν - 1))) * g ν t + c ν * t j ^ (ν + 1) * g (ν + 1) t -
          ↑n * (c ν * t j ^ ν * g ν t) := by rw [pow_succ]; ring
    _ = _ := by rw [this]; ring

/-! ## The expansions -/

/-- The derivative along the `j`-th coordinate line of a function differentiable at `t`. -/
theorem hasDerivAt_update_coordDeriv_of_differentiableAt {T : (Fin d → ℝ) → ℝ} {t : Fin d → ℝ}
    (hT : DifferentiableAt ℝ T t) :
    HasDerivAt (fun τ => T (Function.update t j τ)) (coordDeriv j T t) (t j) := by
  have hl : HasDerivAt (fun τ : ℝ => Function.update t j τ) (Pi.single j 1) (t j) := by
    refine hasDerivAt_pi.2 fun i => ?_
    by_cases hi : i = j
    · subst hi; simpa using hasDerivAt_id' (t i)
    · simpa [Function.update_of_ne hi, Pi.single_apply, hi] using hasDerivAt_const (t j) (t i)
  have hT' : HasFDerivAt T (fderiv ℝ T t) (Function.update t j (t j)) := by
    rw [Function.update_eq_self]; exact hT.hasFDerivAt
  exact hT'.comp_hasDerivAt (t j) hl

theorem differentiableAt_div_coord {T : (Fin d → ℝ) → ℝ} {t : Fin d → ℝ}
    (hT : DifferentiableAt ℝ T t) (ht : t j ≠ 0) : DifferentiableAt ℝ (fun s => T s / s j) t := by
  simp only [div_eq_mul_inv]
  exact hT.mul (((differentiable_apply j : Differentiable ℝ fun f : Fin d → ℝ => f j) t).inv ht)

private theorem pow_mul_div_pow_sub {x : ℝ} (hx : x ≠ 0) {N ν : ℕ} (h : ν ≤ N) (b : ℝ) :
    x ^ N * (b / x ^ (N - ν)) = b * x ^ ν := by
  rw [show x ^ N = x ^ (N - ν) * x ^ ν by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

variable (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t j ≠ 0)
include hΩ hj

omit hj in
theorem contDiffOn_coordDeriv_iterate {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    ContDiffOn ℝ ∞ ((coordDeriv j)^[n] f) Ω :=
  contDiffOn_of_eqOn (((realizesOn_coordDeriv hΩ j).iterate n) (eqOn_smoothOnZeroOf f hf))

theorem contDiffOn_invCoordDeriv_iterate {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    ContDiffOn ℝ ∞ ((invCoordDeriv j)^[n] f) Ω :=
  contDiffOn_of_eqOn (((realizesOn_invCoordDeriv hΩ hj).iterate n) (eqOn_smoothOnZeroOf f hf))

theorem contDiffOn_derivInvCoord_iterate {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    ContDiffOn ℝ ∞ ((derivInvCoord j)^[n] f) Ω :=
  contDiffOn_of_eqOn (((realizesOn_derivInvCoord hΩ hj).iterate n) (eqOn_smoothOnZeroOf f hf))

/-- **`D(n)` in terms of `∂ₜᵛ`**: `tⱼ^{2n} D(n){f} = ∑_{ν ≤ n} a_ν^{(n)} tⱼᵛ ∂ⱼᵛ f` on `Ω`. -/
theorem pow_mul_invCoordDeriv_iterate_eqOn {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (n : ℕ) :
    EqOn (fun t => t j ^ (2 * n) * (invCoordDeriv j)^[n] f t)
      (fun t => ∑ ν ∈ range (n + 1), invCoordDerivCoeff n ν * t j ^ ν * (coordDeriv j)^[ν] f t)
      Ω := by
  induction n with
  | zero => intro t _; simp [invCoordDerivCoeff]
  | succ n ih =>
    have hs := pow_succ_mul_coordDeriv_eqOn hΩ (contDiffOn_invCoordDeriv_iterate hΩ hj hf n)
      (fun ν => contDiffOn_coordDeriv_iterate hΩ hf ν)
      (fun ν t _ => by rw [Function.iterate_succ_apply']) (invCoordDerivCoeff n)
      (invCoordDerivCoeff_eq_zero_of_lt (by omega)) (2 * n) ih
    intro t ht
    have e := hs ht
    simp only at e ⊢
    rw [Function.iterate_succ_apply', invCoordDeriv,
      show t j ^ (2 * (n + 1)) * ((t j)⁻¹ * coordDeriv j ((invCoordDeriv j)^[n] f) t) =
        t j ^ (2 * n + 1) * coordDeriv j ((invCoordDeriv j)^[n] f) t by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ]; field_simp [hj t ht], e]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rcases ν with _ | ν
    · simp [coeffShift, invCoordDerivCoeff]
    · rw [invCoordDerivCoeff_succ_succ, coeffShift]
      push_cast
      ring

/-- **[PS09, p. 10]**: `D(n){f} = ∑_{ν ≤ n} a_ν^{(n)} ∂ⱼᵛ f / tⱼ^{2n−ν}` on `Ω`. -/
theorem invCoordDeriv_iterate_eqOn_sum {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn ((invCoordDeriv j)^[n] f)
      (fun t => ∑ ν ∈ range (n + 1), invCoordDerivCoeff n ν * (coordDeriv j)^[ν] f t /
        t j ^ (2 * n - ν)) Ω := by
  intro t ht
  have e := pow_mul_invCoordDeriv_iterate_eqOn hΩ hj hf n ht
  simp only at e ⊢
  have h0 : t j ^ (2 * n) ≠ 0 := pow_ne_zero _ (hj t ht)
  rw [← mul_right_inj' h0, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν' : ν ≤ 2 * n := by have := Finset.mem_range.1 hν; omega
  rw [pow_mul_div_pow_sub (hj t ht) hν']
  ring

/-- **`D̄(n)` in terms of `∂ₜᵛ`**: `tⱼ^{2n} D̄(n){f} = ∑_{ν ≤ n} a_{ν+1}^{(n+1)} tⱼᵛ ∂ⱼᵛ f` on `Ω`. -/
theorem pow_mul_derivInvCoord_iterate_eqOn {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (n : ℕ) :
    EqOn (fun t => t j ^ (2 * n) * (derivInvCoord j)^[n] f t)
      (fun t => ∑ ν ∈ range (n + 1), invCoordDerivCoeff (n + 1) (ν + 1) * t j ^ ν *
        (coordDeriv j)^[ν] f t) Ω := by
  induction n with
  | zero => intro t _; simp [invCoordDerivCoeff]
  | succ n ih =>
    have hT := contDiffOn_derivInvCoord_iterate hΩ hj hf n
    have hs := pow_succ_mul_coordDeriv_eqOn hΩ hT
      (fun ν => contDiffOn_coordDeriv_iterate hΩ hf ν)
      (fun ν t _ => by rw [Function.iterate_succ_apply']) (fun ν => invCoordDerivCoeff (n + 1) (ν + 1))
      (invCoordDerivCoeff_eq_zero_of_lt (by omega)) (2 * n) ih
    intro t ht
    have e := hs ht
    have e0 := ih ht
    simp only at e e0 ⊢
    have htj := hj t ht
    set T := (derivInvCoord j)^[n] f
    have hTd : DifferentiableAt ℝ T t := (hT.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)
    -- `∂(T/t) = ∂T/t − T/t²`
    have hq : coordDeriv j (fun s => T s / s j) t = coordDeriv j T t / t j - T t / t j ^ 2 := by
      refine coordDeriv_eq_of_hasDerivAt j (differentiableAt_div_coord hTd htj) ?_
      have := (hasDerivAt_update_coordDeriv_of_differentiableAt hTd).mul ((hasDerivAt_id (t j)).inv htj)
      convert this using 1
      · funext τ; simp [div_eq_mul_inv]
      · simp only [Function.update_eq_self, Pi.inv_apply, id_eq]; field_simp; ring
    rw [Function.iterate_succ_apply', derivInvCoord, hq,
      show t j ^ (2 * (n + 1)) * (coordDeriv j T t / t j - T t / t j ^ 2) =
        t j ^ (2 * n + 1) * coordDeriv j T t - t j ^ (2 * n) * T t by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_succ]; field_simp; ring,
      e, e0, show ∑ ν ∈ range (n + 1), invCoordDerivCoeff (n + 1) (ν + 1) * t j ^ ν *
        (coordDeriv j)^[ν] f t = ∑ ν ∈ range (n + 1 + 1), invCoordDerivCoeff (n + 1) (ν + 1) *
          t j ^ ν * (coordDeriv j)^[ν] f t by
        rw [Finset.sum_range_succ _ (n + 1), invCoordDerivCoeff_eq_zero_of_lt (by omega)]; ring,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rcases ν with _ | ν
    · simp [coeffShift, invCoordDerivCoeff_succ_succ (n + 1) 0, invCoordDerivCoeff_succ_zero]
      ring
    · rw [invCoordDerivCoeff_succ_succ (n + 1) (ν + 1), coeffShift]
      push_cast
      ring

/-- **[PS09, p. 10]**: `D̄(n){f} = ∑_{ν ≤ n} a_{ν+1}^{(n+1)} ∂ⱼᵛ f / tⱼ^{2n−ν}` on `Ω`. -/
theorem derivInvCoord_iterate_eqOn_sum {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn ((derivInvCoord j)^[n] f)
      (fun t => ∑ ν ∈ range (n + 1), invCoordDerivCoeff (n + 1) (ν + 1) * (coordDeriv j)^[ν] f t /
        t j ^ (2 * n - ν)) Ω := by
  intro t ht
  have e := pow_mul_derivInvCoord_iterate_eqOn hΩ hj hf n ht
  simp only at e ⊢
  have h0 : t j ^ (2 * n) ≠ 0 := pow_ne_zero _ (hj t ht)
  rw [← mul_right_inj' h0, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν' : ν ≤ 2 * n := by have := Finset.mem_range.1 hν; omega
  rw [pow_mul_div_pow_sub (hj t ht) hν']
  ring

/-! ## The Leibniz rules -/

/-- **[PS09, p. 6, (iii)]**: `D(n){fg} = ∑_ν C(n, ν) D(n − ν){f} D(ν){g}` on `Ω`. -/
theorem invCoordDeriv_iterate_mul_eqOn {f g : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (n : ℕ) :
    EqOn ((invCoordDeriv j)^[n] (fun t => f t * g t))
      (fun t => ∑ ν ∈ range (n + 1), (n.choose ν : ℝ) * (invCoordDeriv j)^[n - ν] f t *
        (invCoordDeriv j)^[ν] g t) Ω := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have hd : ∀ {w : (Fin d → ℝ) → ℝ}, ContDiffOn ℝ ∞ w Ω → DifferentiableAt ℝ w t := fun hw =>
      (hw.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)
    have e := coordDeriv_congr hΩ j ih ht
    rw [coordDeriv_sum_mul j _ _ (fun i _ => hd (contDiffOn_invCoordDeriv_iterate hΩ hj hf _))
      (fun i _ => hd (contDiffOn_invCoordDeriv_iterate hΩ hj hg _))] at e
    rw [Function.iterate_succ_apply', invCoordDeriv, e, Finset.mul_sum]
    beta_reduce
    simp only [mul_assoc]
    rw [Finset.sum_choose_succ_mul (fun i k => (invCoordDeriv j)^[k] f t * (invCoordDeriv j)^[i] g t) n,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hν' : ν ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hν)
    rw [show n + 1 - ν = n - ν + 1 by omega, Function.iterate_succ_apply' _ (n - ν),
      Function.iterate_succ_apply' _ ν, invCoordDeriv, invCoordDeriv]
    ring

/-- **[PS09, p. 6, (iv)]**: `D̄(n){fg} = ∑_ν C(n, ν) D(n − ν){f} D̄(ν){g}` on `Ω`. -/
theorem derivInvCoord_iterate_mul_eqOn {f g : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (n : ℕ) :
    EqOn ((derivInvCoord j)^[n] (fun t => f t * g t))
      (fun t => ∑ ν ∈ range (n + 1), (n.choose ν : ℝ) * (invCoordDeriv j)^[n - ν] f t *
        (derivInvCoord j)^[ν] g t) Ω := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have htj := hj t ht
    have hd : ∀ {w : (Fin d → ℝ) → ℝ}, ContDiffOn ℝ ∞ w Ω → DifferentiableAt ℝ w t := fun hw =>
      (hw.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)
    have ih' : EqOn (fun s => (derivInvCoord j)^[n] (fun t => f t * g t) s / s j)
        (fun s => ∑ ν ∈ range (n + 1), (n.choose ν : ℝ) * (invCoordDeriv j)^[n - ν] f s *
          ((derivInvCoord j)^[ν] g s / s j)) Ω := fun s hs => by
      simp only [ih hs, Finset.sum_div, mul_div_assoc]
    have e := coordDeriv_congr hΩ j ih' ht
    rw [coordDeriv_sum_mul j _ _ (fun i _ => hd (contDiffOn_invCoordDeriv_iterate hΩ hj hf _))
      (fun i _ => differentiableAt_div_coord (hd (contDiffOn_derivInvCoord_iterate hΩ hj hg _)) htj)] at e
    rw [Function.iterate_succ_apply', derivInvCoord, e]
    beta_reduce
    simp only [mul_assoc]
    rw [Finset.sum_choose_succ_mul (fun i k => (invCoordDeriv j)^[k] f t * (derivInvCoord j)^[i] g t) n,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hν' : ν ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hν)
    rw [show n + 1 - ν = n - ν + 1 by omega, Function.iterate_succ_apply' _ (n - ν),
      Function.iterate_succ_apply' (derivInvCoord j) ν, invCoordDeriv, derivInvCoord]
    field_simp

end ClassicalAnalysis

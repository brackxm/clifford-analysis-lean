/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.InverseCoordinateExamples
public import ClassicalAnalysis.Calculus.RepeatedIntegration

/-!
# Closed forms for `D_r(n)` and `D^r(n)`

[DBPS14, pp. 4–5]. The coefficients `a_ν^{(n)}` of `D_r(n) = (r⁻¹∂ᵣ)ⁿ` (`invCoordDerivCoeff`,
defined in `InverseCoordinateExpansion.lean` by [PS09]'s recursion) are given in closed form:

* `invCoordDerivCoeff_eq_closed`, `invCoordDerivCoeff_eq_besselCoeff` —
  `a_{j,n} = (−1)^{n+j} (2n − j − 1)!/(2^{n−j} (n − j)! (j − 1)!)`, `1 ≤ j ≤ n`, the coefficient
  `besselCoeff j n` of [CPSS14, Remark 2] with its sign;
* `invCoordDerivCoeff_succ_succ_eq_closed` — `b_{j,n} = a_{j+1,n+1} = (−1)^{n+j} (2n − j)!/(2^{n−j}
  (n − j)! j!)` ([DBPS14, (8)]);
* `besselPolynomial_coeff_eq_invCoordDerivCoeff` — the `(−1)^{n+j} b_{j,n}` are the coefficients of
  the Bessel polynomial of degree `n` (p. 5).

On a line `x₀ = a` the operators only see the restriction to that line:

* `invCoordDeriv_iterate_apply_vec`, `derivInvCoord_iterate_apply_vec` — for `u` smooth on an open
  `Ω ⊆ {r ≠ 0}`, `D_r(n){u}(a, s) = (s⁻¹ d/ds)ⁿ u(a, ·) (s)` and the same for `D^r(n)` with
  `(d/ds s⁻¹)ⁿ` (`invDeriv`, `derivInv` of [CPSS14]);

and the one-variable iterates on the functions met on the line `x₀ = 0`:

* `invDeriv_iterate_zpow`, `derivInv_iterate_zpow` — `sᵖ`, `p ∈ ℤ`;
* `invDeriv_iterate_exp_neg_sq` — `exp(−s²)`;
* `invDeriv_iterate_one_sub_sq_rpow` — `(1 − s²)^β` on `(0, 1)`;
* `derivInv_iterate_zero`, `invDeriv_iterate_congr`, `derivInv_iterate_congr`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff Nat

namespace ClassicalAnalysis

/-! ## The coefficients in closed form -/

/-- The closed form `c(d, i) = (−1)ᵈ (2d + i)!/(2ᵈ d! i!)` of `a_{i+1, i+1+d}`. -/
private def coeffClosed (d i : ℕ) : ℝ :=
  (-1) ^ d * ((2 * d + i)! : ℝ) / (2 ^ d * (d ! : ℝ) * (i ! : ℝ))

private theorem invCoordDerivCoeff_zero_right {n : ℕ} (hn : 1 ≤ n) : invCoordDerivCoeff n 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact invCoordDerivCoeff_succ_zero n

private theorem invCoordDerivCoeff_add_eq (d : ℕ) : ∀ i : ℕ,
    invCoordDerivCoeff (i + 1 + d) (i + 1) = coeffClosed d i := by
  induction d with
  | zero =>
    intro i
    rw [add_zero, invCoordDerivCoeff_self, coeffClosed]
    have := Nat.cast_ne_zero (R := ℝ) |>.2 (Nat.factorial_ne_zero i)
    simp [this]
  | succ d ih =>
    intro i
    induction i with
    | zero =>
      have e1 := invCoordDerivCoeff_succ_succ (d + 1) 0
      rw [invCoordDerivCoeff_zero_right (by omega), add_zero] at e1
      have e2 := ih 0
      rw [show 0 + 1 + d = d + 1 by ring] at e2
      rw [show 0 + 1 + (d + 1) = d + 1 + 1 by ring, e1, e2, coeffClosed, coeffClosed]
      have f1 : (2 * (d + 1) + 0)! = (2 * d + 2) * ((2 * d + 1) * (2 * d)!) := by
        rw [show 2 * (d + 1) + 0 = 2 * d + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      rw [f1, show 2 * d + 0 = 2 * d by ring, Nat.factorial_succ d]
      push_cast
      field_simp
      ring
    | succ μ ihμ =>
      have e1 := invCoordDerivCoeff_succ_succ (μ + 2 + d) (μ + 1)
      have e2 := ih (μ + 1)
      rw [show μ + 1 + 1 + d = μ + 2 + d by ring] at e2
      have e3 := ihμ
      rw [show μ + 1 + (d + 1) = μ + 2 + d by ring] at e3
      rw [show μ + 1 + 1 + (d + 1) = μ + 2 + d + 1 by ring, e1, e2, e3, coeffClosed, coeffClosed,
        coeffClosed]
      have f1 : (2 * (d + 1) + (μ + 1))! =
          (2 * d + μ + 3) * ((2 * d + μ + 2) * (2 * d + μ + 1)!) := by
        rw [show 2 * (d + 1) + (μ + 1) = 2 * d + μ + 1 + 1 + 1 by ring, Nat.factorial_succ,
          Nat.factorial_succ]
      have f2 : (2 * (d + 1) + μ)! = (2 * d + μ + 2) * (2 * d + μ + 1)! := by
        rw [show 2 * (d + 1) + μ = 2 * d + μ + 1 + 1 by ring, Nat.factorial_succ]
      rw [f1, f2, show 2 * d + (μ + 1) = 2 * d + μ + 1 by ring, Nat.factorial_succ d,
        Nat.factorial_succ μ]
      push_cast
      field_simp
      ring

/-- **[DBPS14, p. 5]**: `a_{1,n+1} = −(2n − 1) a_{1,n}`, `n ≥ 1`. -/
theorem invCoordDerivCoeff_succ_one {n : ℕ} (hn : 1 ≤ n) :
    invCoordDerivCoeff (n + 1) 1 = -(2 * (n : ℝ) - 1) * invCoordDerivCoeff n 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h := invCoordDerivCoeff_succ_succ (n' + 1) 0
  rw [invCoordDerivCoeff_succ_zero] at h
  rw [h]
  push_cast; ring

/-- **[DBPS14, p. 5]**: `a_{j,n} = (−1)^{n+j} (2n − j − 1)!/(2^{n−j} (n − j)! (j − 1)!)`,
`1 ≤ j ≤ n`. -/
theorem invCoordDerivCoeff_eq_closed {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    invCoordDerivCoeff n j =
      (-1) ^ (n + j) * ((2 * n - j - 1)! : ℝ) / (2 ^ (n - j) * ((n - j)! : ℝ) * ((j - 1)! : ℝ)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by omega⟩
  rw [invCoordDerivCoeff_add_eq, coeffClosed, show 2 * (i + 1 + d) - (i + 1) - 1 = 2 * d + i by omega,
    show i + 1 + d - (i + 1) = d by omega, Nat.add_sub_cancel,
    show i + 1 + d + (i + 1) = d + 2 * (i + 1) by ring, pow_add, pow_mul]
  norm_num

/-- **[DBPS14, p. 5]** with [CPSS14, Remark 2]: `a_{j,n} = (−1)^{n+j} a_{j,n}^{CPSS}`, `1 ≤ j ≤ n`. -/
theorem invCoordDerivCoeff_eq_besselCoeff {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    invCoordDerivCoeff n j = (-1) ^ (n + j) * besselCoeff j n := by
  rw [invCoordDerivCoeff_eq_closed hj hjn, besselCoeff, mul_div_assoc]

/-- **[DBPS14, (8)], p. 5**: `b_{j,n} = a_{j+1,n+1} = (−1)^{n+j} (2n − j)!/(2^{n−j} (n − j)! j!)`,
`j ≤ n`. -/
theorem invCoordDerivCoeff_succ_succ_eq_closed {n j : ℕ} (hj : j ≤ n) :
    invCoordDerivCoeff (n + 1) (j + 1) =
      (-1) ^ (n + j) * ((2 * n - j)! : ℝ) / (2 ^ (n - j) * ((n - j)! : ℝ) * (j ! : ℝ)) := by
  rw [invCoordDerivCoeff_eq_closed (by omega) (by omega),
    show 2 * (n + 1) - (j + 1) - 1 = 2 * n - j by omega, show n + 1 - (j + 1) = n - j by omega,
    Nat.add_sub_cancel, show n + 1 + (j + 1) = n + j + 2 by ring, pow_add]
  norm_num

/-- **[DBPS14, p. 5]**: the `(−1)^{n+j} b_{j,n}` are the coefficients of the Bessel polynomial of
degree `n` ([Krall–Frink]): `(−1)^{n+j} b_{j,n}` is the coefficient of `x^{n−j}`. -/
theorem besselPolynomial_coeff_eq_invCoordDerivCoeff {n j : ℕ} (hj : j ≤ n) :
    (besselPolynomial n).coeff (n - j) = (-1) ^ (n + j) * invCoordDerivCoeff (n + 1) (j + 1) := by
  rw [besselPolynomial_coeff hj, invCoordDerivCoeff_eq_besselCoeff (by omega) (by omega),
    ← mul_assoc, ← pow_add, show n + j + (n + 1 + (j + 1)) = 2 * (n + j + 1) by ring, pow_mul]
  norm_num

/-! ## Restriction to a line `x₀ = a` -/

section Line

variable {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hj : ∀ t ∈ Ω, t 1 ≠ 0)

private theorem isOpen_line (a : ℝ) (hΩ : IsOpen Ω) : IsOpen {σ : ℝ | ![a, σ] ∈ Ω} :=
  hΩ.preimage (by fun_prop)

private theorem coordDeriv_one_vec {F : (Fin 2 → ℝ) → ℝ} {a s : ℝ}
    (hF : DifferentiableAt ℝ F ![a, s]) :
    coordDeriv 1 F ![a, s] = deriv (fun σ => F ![a, σ]) s := by
  have hl : DifferentiableAt ℝ (fun σ : ℝ => (![a, σ] : Fin 2 → ℝ)) s :=
    differentiableAt_pi.2 fun i => by fin_cases i <;> simp
  refine coordDeriv_one_of_line hF (fun σ => F ![a, σ]) (fun τ => by simp) ?_
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  exact (hF.comp s hl).hasDerivAt

include hΩ hj

/-- **`D_r(n)` on a line**: for `u` smooth on an open `Ω ⊆ {r ≠ 0}` and `(a, s) ∈ Ω`,
`D_r(n){u}(a, s) = (s⁻¹ d/ds)ⁿ u(a, ·) (s)`. -/
theorem invCoordDeriv_iterate_apply_vec {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (n : ℕ) {a s : ℝ} (hs : ![a, s] ∈ Ω) :
    (invCoordDeriv 1)^[n] u ![a, s] = invDeriv^[n] (fun σ => u ![a, σ]) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hd : DifferentiableAt ℝ ((invCoordDeriv 1)^[n] u) ![a, s] :=
      ((contDiffOn_invCoordDeriv_iterate hΩ hj hu n).differentiableOn (by simp)).differentiableAt
        (hΩ.mem_nhds hs)
    have he : (fun σ => (invCoordDeriv 1)^[n] u ![a, σ]) =ᶠ[𝓝 s]
        invDeriv^[n] (fun σ => u ![a, σ]) :=
      eventuallyEq_of_mem ((isOpen_line a hΩ).mem_nhds hs) fun σ hσ => ih hσ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', invCoordDeriv, invDeriv,
      coordDeriv_one_vec hd, he.deriv_eq]
    simp

/-- **`D^r(n)` on a line**: for `u` smooth on an open `Ω ⊆ {r ≠ 0}` and `(a, s) ∈ Ω`,
`D^r(n){u}(a, s) = (d/ds s⁻¹)ⁿ u(a, ·) (s)`. -/
theorem derivInvCoord_iterate_apply_vec {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (n : ℕ) {a s : ℝ} (hs : ![a, s] ∈ Ω) :
    (derivInvCoord 1)^[n] u ![a, s] = derivInv^[n] (fun σ => u ![a, σ]) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hT := contDiffOn_derivInvCoord_iterate hΩ hj hu n
    have h1 : DifferentiableAt ℝ (fun t : Fin 2 → ℝ => t 1) ![a, s] :=
      (differentiable_apply 1 : Differentiable ℝ fun f : Fin 2 → ℝ => f 1) _
    have hd : DifferentiableAt ℝ (fun t => (derivInvCoord 1)^[n] u t / t 1) ![a, s] := by
      simp only [div_eq_mul_inv]
      exact ((hT.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hs)).mul
        (h1.inv (hj _ hs))
    have he : (fun σ => (derivInvCoord 1)^[n] u ![a, σ] / σ) =ᶠ[𝓝 s]
        fun σ => derivInv^[n] (fun σ => u ![a, σ]) σ / σ :=
      eventuallyEq_of_mem ((isOpen_line a hΩ).mem_nhds hs) fun σ hσ =>
        congrArg (· / σ) (ih hσ)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derivInvCoord, derivInv,
      coordDeriv_one_vec hd]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact he.deriv_eq

end Line

/-! ## One-variable iterates -/

/-- `(s⁻¹ d/ds)ⁿ` only sees its argument on an open set. -/
theorem invDeriv_iterate_congr {U : Set ℝ} (hU : IsOpen U) {g₁ g₂ : ℝ → ℝ} (h : EqOn g₁ g₂ U)
    (n : ℕ) : EqOn (invDeriv^[n] g₁) (invDeriv^[n] g₂) U := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro s hs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', invDeriv, invDeriv,
      (eventuallyEq_of_mem (hU.mem_nhds hs) ih).deriv_eq]

/-- `(d/ds s⁻¹)ⁿ` only sees its argument on an open set. -/
theorem derivInv_iterate_congr {U : Set ℝ} (hU : IsOpen U) {g₁ g₂ : ℝ → ℝ} (h : EqOn g₁ g₂ U)
    (n : ℕ) : EqOn (derivInv^[n] g₁) (derivInv^[n] g₂) U := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro s hs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derivInv, derivInv]
    have he : (fun σ => derivInv^[n] g₁ σ / σ) =ᶠ[𝓝 s] fun σ => derivInv^[n] g₂ σ / σ :=
      eventuallyEq_of_mem (hU.mem_nhds hs) fun σ hσ => congrArg (· / σ) (ih hσ)
    exact he.deriv_eq

private theorem invDeriv_iterate_succ_of_eqOn {U : Set ℝ} (hU : IsOpen U) {g h h' : ℝ → ℝ}
    {n : ℕ} (hn : EqOn (invDeriv^[n] g) h U) (hd : ∀ s ∈ U, HasDerivAt h (h' s) s) :
    EqOn (invDeriv^[n + 1] g) (fun s => s⁻¹ * h' s) U := fun s hs => by
  rw [Function.iterate_succ_apply', invDeriv,
    (eventuallyEq_of_mem (hU.mem_nhds hs) hn).deriv_eq, (hd s hs).deriv]

private theorem derivInv_iterate_succ_of_eqOn {U : Set ℝ} (hU : IsOpen U) {g h h' : ℝ → ℝ}
    {n : ℕ} (hn : EqOn (derivInv^[n] g) h U) (hd : ∀ s ∈ U, HasDerivAt (fun x => h x / x) (h' s) s) :
    EqOn (derivInv^[n + 1] g) h' U := fun s hs => by
  have he : (fun σ => derivInv^[n] g σ / σ) =ᶠ[𝓝 s] fun x => h x / x :=
    eventuallyEq_of_mem (hU.mem_nhds hs) fun σ hσ => congrArg (· / σ) (hn hσ)
  rw [Function.iterate_succ_apply', derivInv, he.deriv_eq, (hd s hs).deriv]

private theorem isOpen_ne_zero : IsOpen {s : ℝ | s ≠ 0} := isOpen_ne

/-- `(s⁻¹ d/ds)ⁿ sᵖ = p(p − 2)⋯(p − 2n + 2) s^{p−2n}`, `p ∈ ℤ`, `s ≠ 0`. -/
theorem invDeriv_iterate_zpow (p : ℤ) (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    invDeriv^[n] (fun σ => σ ^ p) s = (∏ j ∈ range n, ((p : ℝ) - 2 * j)) * s ^ (p - 2 * n) := by
  suffices h : EqOn (invDeriv^[n] (fun σ : ℝ => σ ^ p))
      (fun s => (∏ j ∈ range n, ((p : ℝ) - 2 * j)) * s ^ (p - 2 * n)) {s | s ≠ 0} from h hs
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    refine (invDeriv_iterate_succ_of_eqOn isOpen_ne_zero ih fun s _ =>
      (hasDerivAt_zpow (p - 2 * n) s (Or.inl ‹s ≠ 0›)).const_mul _).trans fun s hs => ?_
    have hs : s ≠ 0 := hs
    simp only [prod_range_succ]
    rw [show p - 2 * ((n + 1 : ℕ) : ℤ) = (p - 2 * n - 1) + (-1) by push_cast; ring,
      zpow_add₀ hs, zpow_neg_one]
    push_cast
    ring

/-- `(d/ds s⁻¹)ⁿ sᵖ = (p − 1)(p − 3)⋯(p − 2n + 1) s^{p−2n}`, `p ∈ ℤ`, `s ≠ 0`. -/
theorem derivInv_iterate_zpow (p : ℤ) (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    derivInv^[n] (fun σ => σ ^ p) s = (∏ j ∈ range n, ((p : ℝ) - 2 * j - 1)) * s ^ (p - 2 * n) := by
  suffices h : EqOn (derivInv^[n] (fun σ : ℝ => σ ^ p))
      (fun s => (∏ j ∈ range n, ((p : ℝ) - 2 * j - 1)) * s ^ (p - 2 * n)) {s | s ≠ 0} from h hs
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    refine derivInv_iterate_succ_of_eqOn isOpen_ne_zero ih fun s hs => ?_
    have hs : s ≠ 0 := hs
    have hd := (hasDerivAt_zpow (p - 2 * n - 1) s (Or.inl hs)).const_mul
      (∏ j ∈ range n, ((p : ℝ) - 2 * j - 1))
    refine (hd.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_ne_zero.mem_nhds hs)
      fun x (hx : x ≠ 0) => ?_)).congr_deriv ?_
    · rw [show p - 2 * n - 1 = (p - 2 * n) + (-1) by ring, zpow_add₀ hx, zpow_neg_one]
      ring
    · simp only [prod_range_succ]
      rw [show p - 2 * n - 1 - 1 = p - 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      push_cast
      ring

/-- `(d/ds s⁻¹)ⁿ 0 = 0`. -/
theorem derivInv_iterate_zero (n : ℕ) : derivInv^[n] (fun _ => (0 : ℝ)) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext s
    simp [derivInv]

/-- `(s⁻¹ d/ds)ⁿ exp(−s²) = (−2)ⁿ exp(−s²)`, `s ≠ 0`. -/
theorem invDeriv_iterate_exp_neg_sq (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    invDeriv^[n] (fun σ => Real.exp (-σ ^ 2)) s = (-2) ^ n * Real.exp (-s ^ 2) := by
  suffices h : EqOn (invDeriv^[n] (fun σ : ℝ => Real.exp (-σ ^ 2)))
      (fun s => (-2) ^ n * Real.exp (-s ^ 2)) {s | s ≠ 0} from h hs
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    refine (invDeriv_iterate_succ_of_eqOn isOpen_ne_zero ih fun s _ =>
      (((hasDerivAt_pow 2 s).neg).exp).const_mul _).trans fun s hs => ?_
    have hs : s ≠ 0 := hs
    simp only [Pi.neg_apply]
    field_simp
    ring

/-- `(s⁻¹ d/ds)ⁿ (1 − s²)^β = ∏_{j<n} (−2(β − j)) (1 − s²)^{β−n}` on `(0, 1)`. -/
theorem invDeriv_iterate_one_sub_sq_rpow (β : ℝ) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    invDeriv^[n] (fun σ => (1 - σ ^ 2) ^ β) s =
      (∏ j ∈ range n, (-2 * (β - j))) * (1 - s ^ 2) ^ (β - n) := by
  suffices h : EqOn (invDeriv^[n] (fun σ : ℝ => (1 - σ ^ 2) ^ β))
      (fun s => (∏ j ∈ range n, (-2 * (β - j))) * (1 - s ^ 2) ^ (β - n)) (Set.Ioo 0 1) from h hs
  have hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < 1 - s ^ 2 := fun s hs => by
    have := hs.1; have := hs.2; nlinarith
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    refine (invDeriv_iterate_succ_of_eqOn isOpen_Ioo ih fun s hs =>
      ((((hasDerivAt_pow 2 s).const_sub 1).rpow_const (Or.inl (hpos s hs).ne'))).const_mul
        _).trans fun s hs => ?_
    have hs0 : s ≠ 0 := hs.1.ne'
    simp only [prod_range_succ]
    rw [show β - ((n + 1 : ℕ) : ℝ) = β - n - 1 by push_cast; ring]
    field_simp
    ring

end ClassicalAnalysis

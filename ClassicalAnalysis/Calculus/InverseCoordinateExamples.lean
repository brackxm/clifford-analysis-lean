/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.InverseCoordinateExpansion
public import ClassicalAnalysis.Calculus.PlanarVekua

/-!
# `D_r(n)` and `D^r(n)` on special functions of `(x₀, r)`

[PS09, (4)–(10), pp. 7 and 10]. In the plane `(t₀, t₁) = (x₀, r)`, off the line `r = 0`, with
`D_r(n) = ((1/r)∂ᵣ)ⁿ` (`invCoordDeriv 1`, iterated) and `D^r(n){f} = ∂ᵣ(D^r(n − 1){f}/r)`
(`derivInvCoord 1`, iterated):

* (4) `D_r(n){r} = (−1)^{n+1}(2n − 3)!!/r^{2n−1}` (`n ≥ 1`), `D^r(n){x₀} = (−1)ⁿ(2n − 1)!! x₀/r^{2n}`
  (`invCoordDeriv_iterate_coord_one`, `derivInvCoord_iterate_coord_zero`);
* (5) `D_r(n){x₀/(x₀² + r²)} = (−1)ⁿ 2ⁿ n! x₀/(x₀² + r²)^{n+1}`, (6) the same for
  `D^r(n){r/(x₀² + r²)}` with `r` in the numerator (`invCoordDeriv_iterate_cauchyRe`,
  `derivInvCoord_iterate_cauchyIm`);
* (7) `D_r(n){exp((x₀² − r²)/2)} = (−1)ⁿ exp((x₀² − r²)/2)` (`invCoordDeriv_iterate_gaussian`);
* (8)–(10) `D_r(n){cos(x₀r)} = ∑_{ν=1}^n a_ν^{(n)} x₀ᵛ/r^{2n−ν} cos(x₀r + νπ/2)`, the same for
  `sin`, and `D^r(n){sin(x₀r)} = ∑_{ν=0}^n a_{ν+1}^{(n+1)} x₀ᵛ/r^{2n−ν} sin(x₀r + νπ/2)`
  (`invCoordDeriv_iterate_cos`, `invCoordDeriv_iterate_sin`, `derivInvCoord_iterate_sin`), from the
  expansions of `ClassicalAnalysis/Calculus/InverseCoordinateExpansion.lean` and
  `∂ᵣᵛ cos(x₀r) = x₀ᵛ cos(x₀r + νπ/2)`.

For `f` holomorphic, `∂ᵣᵛ Re f(x₀ + ir) = Re(iᵛ f⁽ᵛ⁾(x₀ + ir))` and the same for `Im`
(`coordDeriv_one_iterate_holPlaneRe`, `coordDeriv_one_iterate_holPlaneIm`), so that `D_r(n)` and
`D^r(n)` of `Re f`, `Im f` are combinations of the complex derivatives of `f`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset Complex
open scoped ContDiff Nat Real

namespace ClassicalAnalysis

/-- The half planes `r ≠ 0` of the plane `(x₀, r)`. -/
theorem isOpen_coord_one_ne_zero : IsOpen {t : Fin 2 → ℝ | t 1 ≠ 0} :=
  isOpen_ne_fun (continuous_apply 1) continuous_const

private theorem update_one_zero (t : Fin 2 → ℝ) (τ : ℝ) : Function.update t 1 τ 0 = t 0 :=
  Function.update_of_ne (by decide) _ _

private theorem update_one_one (t : Fin 2 → ℝ) (τ : ℝ) : Function.update t 1 τ 1 = τ :=
  Function.update_self _ _ _

/-- `∂ᵣF(t)` from a closed form of `F` along the line through `t` parallel to the `r`-axis. -/
theorem coordDeriv_one_of_line {F : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (hF : DifferentiableAt ℝ F t)
    (g : ℝ → ℝ) (hl : ∀ τ, F ![t 0, τ] = g τ) {D : ℝ} (hg : HasDerivAt g D (t 1)) :
    coordDeriv 1 F t = D := by
  refine coordDeriv_eq_of_hasDerivAt 1 hF ?_
  have : (fun τ => F (Function.update t 1 τ)) = g := by
    funext τ
    rw [← hl τ]
    congr 1
    funext i
    fin_cases i
    · exact update_one_zero t τ
    · exact update_one_one t τ
  rwa [this]

/-! ## Derivatives in `r` of global functions -/

/-- `∂ᵣᵛ (x₀ᵃ cos(x₀r + c)) = x₀^{a+ν} cos(x₀r + c + νπ/2)`. -/
theorem coordDeriv_one_iterate_pow_mul_cos (a : ℕ) (c : ℝ) (ν : ℕ) :
    (coordDeriv 1)^[ν] (fun t : Fin 2 → ℝ => t 0 ^ a * Real.cos (t 0 * t 1 + c)) =
      fun t => t 0 ^ (a + ν) * Real.cos (t 0 * t 1 + (c + ν * (π / 2))) := by
  induction ν generalizing a c with
  | zero => simp
  | succ ν ih =>
    rw [Function.iterate_succ_apply]
    have h1 : coordDeriv 1 (fun t : Fin 2 → ℝ => t 0 ^ a * Real.cos (t 0 * t 1 + c)) =
        fun t => t 0 ^ (a + 1) * Real.cos (t 0 * t 1 + (c + π / 2)) := by
      funext t
      refine coordDeriv_one_of_line (by fun_prop) (fun τ => t 0 ^ a * Real.cos (t 0 * τ + c))
        (fun τ => by simp) ?_
      have := (((hasDerivAt_id (t 1)).const_mul (t 0)).add_const c).cos.const_mul (t 0 ^ a)
      convert this using 1
      · funext τ; simp
      · rw [← add_assoc, Real.cos_add_pi_div_two]
        simp only [id]
        ring
    rw [h1, ih]
    funext t
    congr 2
    · ring
    · push_cast; ring

/-- `∂ᵣᵛ (x₀ᵃ sin(x₀r + c)) = x₀^{a+ν} sin(x₀r + c + νπ/2)`. -/
theorem coordDeriv_one_iterate_pow_mul_sin (a : ℕ) (c : ℝ) (ν : ℕ) :
    (coordDeriv 1)^[ν] (fun t : Fin 2 → ℝ => t 0 ^ a * Real.sin (t 0 * t 1 + c)) =
      fun t => t 0 ^ (a + ν) * Real.sin (t 0 * t 1 + (c + ν * (π / 2))) := by
  induction ν generalizing a c with
  | zero => simp
  | succ ν ih =>
    rw [Function.iterate_succ_apply]
    have h1 : coordDeriv 1 (fun t : Fin 2 → ℝ => t 0 ^ a * Real.sin (t 0 * t 1 + c)) =
        fun t => t 0 ^ (a + 1) * Real.sin (t 0 * t 1 + (c + π / 2)) := by
      funext t
      refine coordDeriv_one_of_line (by fun_prop) (fun τ => t 0 ^ a * Real.sin (t 0 * τ + c))
        (fun τ => by simp) ?_
      have := (((hasDerivAt_id (t 1)).const_mul (t 0)).add_const c).sin.const_mul (t 0 ^ a)
      convert this using 1
      · funext τ; simp
      · rw [← add_assoc, Real.sin_add_pi_div_two]
        simp only [id]
        ring
    rw [h1, ih]
    funext t
    congr 2
    · ring
    · push_cast; ring

/-- `∂ᵣᵛ cos(x₀r) = x₀ᵛ cos(x₀r + νπ/2)`. -/
theorem coordDeriv_one_iterate_cos (ν : ℕ) :
    (coordDeriv 1)^[ν] (fun t : Fin 2 → ℝ => Real.cos (t 0 * t 1)) =
      fun t => t 0 ^ ν * Real.cos (t 0 * t 1 + ν * (π / 2)) := by
  have h := coordDeriv_one_iterate_pow_mul_cos 0 0 ν
  simp only [pow_zero, one_mul, add_zero, zero_add] at h
  exact h

/-- `∂ᵣᵛ sin(x₀r) = x₀ᵛ sin(x₀r + νπ/2)`. -/
theorem coordDeriv_one_iterate_sin (ν : ℕ) :
    (coordDeriv 1)^[ν] (fun t : Fin 2 → ℝ => Real.sin (t 0 * t 1)) =
      fun t => t 0 ^ ν * Real.sin (t 0 * t 1 + ν * (π / 2)) := by
  have h := coordDeriv_one_iterate_pow_mul_sin 0 0 ν
  simp only [pow_zero, one_mul, add_zero, zero_add] at h
  exact h

private theorem coordDeriv_one_const (c : ℝ) : coordDeriv 1 (fun _ : Fin 2 → ℝ => c) = 0 := by
  funext t; simp [coordDeriv]

private theorem coordDeriv_one_coord_zero : coordDeriv 1 (fun t : Fin 2 → ℝ => t 0) = 0 := by
  funext t
  exact coordDeriv_one_of_line (by fun_prop) (fun _ => t 0) (fun τ => by simp)
    (hasDerivAt_const _ _)

private theorem coordDeriv_one_coord_one : coordDeriv 1 (fun t : Fin 2 → ℝ => t 1) = 1 := by
  funext t
  exact coordDeriv_one_of_line (by fun_prop) id (fun τ => by simp) (hasDerivAt_id _)

private theorem coordDeriv_one_iterate_zero (ν : ℕ) : (coordDeriv 1)^[ν] (0 : (Fin 2 → ℝ) → ℝ) = 0 := by
  induction ν with
  | zero => rfl
  | succ ν ih => rw [Function.iterate_succ_apply', ih, coordDeriv_zero]

/-! ## (4) -/

variable {t : Fin 2 → ℝ}

/-- **[PS09, (4)], p. 7**: `D_r(n){r} = (−1)^{n+1} (2n − 3)!!/r^{2n−1}`, `n ≥ 1`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_coord_one {n : ℕ} (hn : 1 ≤ n) (ht : t 1 ≠ 0) :
    (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => s 1) t =
      (-1) ^ (n + 1) * ((2 * n - 3)‼ : ℝ) / t 1 ^ (2 * n - 1) := by
  rw [invCoordDeriv_iterate_eqOn_sum isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => s 1).contDiffOn n ht]
  beta_reduce
  rw [Finset.sum_eq_single 1]
  · rw [Function.iterate_one, coordDeriv_one_coord_one, invCoordDerivCoeff_one hn]
    simp
  · intro ν _ hν
    rcases ν with _ | _ | ν
    · rw [show n = n - 1 + 1 by omega, invCoordDerivCoeff_succ_zero]; simp
    · exact absurd rfl hν
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, coordDeriv_one_coord_one,
        show (1 : (Fin 2 → ℝ) → ℝ) = fun _ => 1 from rfl, coordDeriv_one_const,
        coordDeriv_one_iterate_zero]
      simp
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **[PS09, (4)], p. 7**: `D^r(n){x₀} = (−1)ⁿ (2n − 1)!! x₀/r^{2n}`, `r ≠ 0`. -/
theorem derivInvCoord_iterate_coord_zero (n : ℕ) (ht : t 1 ≠ 0) :
    (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => s 0) t =
      (-1) ^ n * ((2 * n - 1)‼ : ℝ) * t 0 / t 1 ^ (2 * n) := by
  rw [derivInvCoord_iterate_eqOn_sum isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => s 0).contDiffOn n ht]
  beta_reduce
  rw [Finset.sum_eq_single 0]
  · rw [Function.iterate_zero, id, invCoordDerivCoeff_one (by omega),
      show 2 * (n + 1) - 3 = 2 * n - 1 by omega]
    simp only [Nat.sub_zero]
    ring
  · intro ν _ hν
    obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + 1 := ⟨ν - 1, by omega⟩
    rw [Function.iterate_succ_apply, coordDeriv_one_coord_zero, coordDeriv_one_iterate_zero]
    simp
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-! ## (5)–(7) -/

/-- **[PS09, (5)], p. 7**: `D_r(n){x₀/(x₀² + r²)} = (−1)ⁿ 2ⁿ n! x₀/(x₀² + r²)^{n+1}`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_cauchyRe (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => s 0 / (s 0 ^ 2 + s 1 ^ 2)))
      (fun s => (-1) ^ n * 2 ^ n * n.factorial * s 0 / (s 0 ^ 2 + s 1 ^ 2) ^ (n + 1))
      {s | s 1 ≠ 0} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    have hs1 : s 1 ≠ 0 := hs
    have hs' : s 0 ^ 2 + s 1 ^ 2 ≠ 0 := by positivity
    rw [Function.iterate_succ_apply', invCoordDeriv, coordDeriv_congr isOpen_coord_one_ne_zero 1 ih hs]
    have hd : DifferentiableAt ℝ
        (fun s : Fin 2 → ℝ => (-1) ^ n * 2 ^ n * n.factorial * s 0 / (s 0 ^ 2 + s 1 ^ 2) ^ (n + 1)) s :=
      by fun_prop (disch := exact pow_ne_zero _ hs')
    rw [coordDeriv_one_of_line hd
      (fun τ => (-1) ^ n * 2 ^ n * n.factorial * s 0 / (s 0 ^ 2 + τ ^ 2) ^ (n + 1)) (fun τ => by simp)
      (((hasDerivAt_id (s 1)).pow 2).const_add (s 0 ^ 2) |>.pow (n + 1) |>.inv
        (pow_ne_zero _ hs') |>.const_mul ((-1 : ℝ) ^ n * 2 ^ n * n.factorial * s 0) |>.congr_deriv rfl
        |> fun h => by simpa [div_eq_mul_inv] using h)]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp [hs', hs1]
    ring

/-- **[PS09, (6)], p. 7**: `D^r(n){r/(x₀² + r²)} = (−1)ⁿ 2ⁿ n! r/(x₀² + r²)^{n+1}`, `r ≠ 0`. -/
theorem derivInvCoord_iterate_cauchyIm (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => s 1 / (s 0 ^ 2 + s 1 ^ 2)))
      (fun s => (-1) ^ n * 2 ^ n * n.factorial * s 1 / (s 0 ^ 2 + s 1 ^ 2) ^ (n + 1))
      {s | s 1 ≠ 0} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    have hs1 : s 1 ≠ 0 := hs
    have hs' : s 0 ^ 2 + s 1 ^ 2 ≠ 0 := by positivity
    have ih' : EqOn (fun s => (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => s 1 / (s 0 ^ 2 + s 1 ^ 2)) s / s 1)
        (fun s => (-1) ^ n * 2 ^ n * n.factorial / (s 0 ^ 2 + s 1 ^ 2) ^ (n + 1)) {s | s 1 ≠ 0} :=
      fun u hu => by
        simp only [ih hu]
        field_simp [show u 1 ≠ 0 from hu]
    rw [Function.iterate_succ_apply', derivInvCoord,
      coordDeriv_congr isOpen_coord_one_ne_zero 1 ih' hs]
    have hd : DifferentiableAt ℝ
        (fun s : Fin 2 → ℝ => (-1) ^ n * 2 ^ n * n.factorial / (s 0 ^ 2 + s 1 ^ 2) ^ (n + 1)) s :=
      by fun_prop (disch := exact pow_ne_zero _ hs')
    rw [coordDeriv_one_of_line hd
      (fun τ => (-1) ^ n * 2 ^ n * n.factorial / (s 0 ^ 2 + τ ^ 2) ^ (n + 1)) (fun τ => by simp)
      (((hasDerivAt_id (s 1)).pow 2).const_add (s 0 ^ 2) |>.pow (n + 1) |>.inv
        (pow_ne_zero _ hs') |>.const_mul ((-1 : ℝ) ^ n * 2 ^ n * n.factorial) |>.congr_deriv rfl
        |> fun h => by simpa [div_eq_mul_inv] using h)]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp [hs', hs1]
    ring

/-- **[PS09, (7)], p. 10**: `D_r(n){exp((x₀² − r²)/2)} = (−1)ⁿ exp((x₀² − r²)/2)`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_gaussian (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2)))
      (fun s => (-1) ^ n * Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2)) {s | s 1 ≠ 0} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [Function.iterate_succ_apply', invCoordDeriv, coordDeriv_congr isOpen_coord_one_ne_zero 1 ih hs]
    have hd : DifferentiableAt ℝ (fun s : Fin 2 → ℝ => (-1) ^ n * Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2)) s :=
      by fun_prop
    have hl : HasDerivAt (fun τ => (-1) ^ n * Real.exp ((s 0 ^ 2 - τ ^ 2) / 2))
        ((-1) ^ n * (Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * (-(s 1)))) (s 1) := by
      have := ((((hasDerivAt_id (s 1)).pow 2).const_sub (s 0 ^ 2)).div_const 2).exp.const_mul ((-1 : ℝ) ^ n)
      convert this using 1
      simp only [Pi.pow_apply, id_eq]; norm_num
      ring
    rw [coordDeriv_one_of_line hd _ (fun τ => by simp) hl]
    field_simp [show s 1 ≠ 0 from hs]
    ring

/-! ## (8)–(10) -/

private theorem sum_range_succ_eq_sum_Icc {n : ℕ} (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ ν ∈ range (n + 1), f ν = ∑ ν ∈ Finset.Icc 1 n, f ν := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), h0, zero_add]
  rfl

/-- **[PS09, (8)], p. 10**: `D_r(n){cos(x₀r)} = ∑_{ν=1}^n a_ν^{(n)} x₀ᵛ/r^{2n−ν} cos(x₀r + νπ/2)`,
`n ≥ 1`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_cos {n : ℕ} (hn : 1 ≤ n) (ht : t 1 ≠ 0) :
    (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.cos (s 0 * s 1)) t =
      ∑ ν ∈ Finset.Icc 1 n, invCoordDerivCoeff n ν * t 0 ^ ν / t 1 ^ (2 * n - ν) *
        Real.cos (t 0 * t 1 + ν * π / 2) := by
  rw [invCoordDeriv_iterate_eqOn_sum isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.cos (s 0 * s 1)).contDiffOn n ht]
  beta_reduce
  rw [sum_range_succ_eq_sum_Icc]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    rw [coordDeriv_one_iterate_cos]
    ring_nf
  · rw [show n = n - 1 + 1 by omega, invCoordDerivCoeff_succ_zero]; simp

/-- **[PS09, (9)], p. 10**: `D_r(n){sin(x₀r)} = ∑_{ν=1}^n a_ν^{(n)} x₀ᵛ/r^{2n−ν} sin(x₀r + νπ/2)`,
`n ≥ 1`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_sin {n : ℕ} (hn : 1 ≤ n) (ht : t 1 ≠ 0) :
    (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)) t =
      ∑ ν ∈ Finset.Icc 1 n, invCoordDerivCoeff n ν * t 0 ^ ν / t 1 ^ (2 * n - ν) *
        Real.sin (t 0 * t 1 + ν * π / 2) := by
  rw [invCoordDeriv_iterate_eqOn_sum isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)).contDiffOn n ht]
  beta_reduce
  rw [sum_range_succ_eq_sum_Icc]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    rw [coordDeriv_one_iterate_sin]
    ring_nf
  · rw [show n = n - 1 + 1 by omega, invCoordDerivCoeff_succ_zero]; simp

/-- **[PS09, (10)], p. 10**:
`D^r(n){sin(x₀r)} = ∑_{ν=0}^n a_{ν+1}^{(n+1)} x₀ᵛ/r^{2n−ν} sin(x₀r + νπ/2)`, `r ≠ 0`. -/
theorem derivInvCoord_iterate_sin (n : ℕ) (ht : t 1 ≠ 0) :
    (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)) t =
      ∑ ν ∈ range (n + 1), invCoordDerivCoeff (n + 1) (ν + 1) * t 0 ^ ν / t 1 ^ (2 * n - ν) *
        Real.sin (t 0 * t 1 + ν * π / 2) := by
  rw [derivInvCoord_iterate_eqOn_sum isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)).contDiffOn n ht]
  beta_reduce
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [coordDeriv_one_iterate_sin]
  ring_nf

/-! ## The Leibniz rules with (7) -/

/-- **[PS09, p. 10]**: `D_r(n){exp((x₀² − r²)/2) cos(x₀r)}
= exp((x₀² − r²)/2) ∑_ν C(n, ν) (−1)^{n−ν} D_r(ν){cos(x₀r)}`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_gaussian_mul_cos (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n]
        (fun s : Fin 2 → ℝ => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * Real.cos (s 0 * s 1)))
      (fun s => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * ∑ ν ∈ range (n + 1),
        (n.choose ν : ℝ) * (-1) ^ (n - ν) *
          (invCoordDeriv 1)^[ν] (fun s : Fin 2 → ℝ => Real.cos (s 0 * s 1)) s)
      {s | s 1 ≠ 0} := by
  intro s hs
  rw [invCoordDeriv_iterate_mul_eqOn isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2)).contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.cos (s 0 * s 1)).contDiffOn n hs]
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [invCoordDeriv_iterate_gaussian (n - ν) hs]
  ring

/-- **[PS09, p. 10]**: `D^r(n){exp((x₀² − r²)/2) sin(x₀r)}
= exp((x₀² − r²)/2) ∑_ν C(n, ν) (−1)^{n−ν} D^r(ν){sin(x₀r)}`, `r ≠ 0`. -/
theorem derivInvCoord_iterate_gaussian_mul_sin (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n]
        (fun s : Fin 2 → ℝ => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * Real.sin (s 0 * s 1)))
      (fun s => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) * ∑ ν ∈ range (n + 1),
        (n.choose ν : ℝ) * (-1) ^ (n - ν) *
          (derivInvCoord 1)^[ν] (fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)) s)
      {s | s 1 ≠ 0} := by
  intro s hs
  rw [derivInvCoord_iterate_mul_eqOn isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2)).contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)).contDiffOn n hs]
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [invCoordDeriv_iterate_gaussian (n - ν) hs]
  ring

/-- `D_r(ν){cos(x₀r)} = δ_{ν0}` on `x₀ = 0`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_cos_zero (ν : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (invCoordDeriv 1)^[ν] (fun s : Fin 2 → ℝ => Real.cos (s 0 * s 1)) ![0, r] =
      if ν = 0 then 1 else 0 := by
  rcases ν with _ | ν
  · simp
  · rw [invCoordDeriv_iterate_cos (by omega) (by simpa using hr)]
    simp only [Matrix.cons_val_zero, ite_eq_right (Nat.succ_ne_zero ν)]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [zero_pow (by have := (Finset.mem_Icc.1 hj).1; omega)]
    simp

/-- `D^r(ν){sin(x₀r)} = 0` on `x₀ = 0`, `r ≠ 0`. -/
theorem derivInvCoord_iterate_sin_zero (ν : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (derivInvCoord 1)^[ν] (fun s : Fin 2 → ℝ => Real.sin (s 0 * s 1)) ![0, r] = 0 := by
  rw [derivInvCoord_iterate_sin ν (by simpa using hr)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases j with _ | j
  · simp
  · simp

/-! ## Holomorphic functions -/

variable {Ξ : Set ℂ} {f : ℂ → ℂ}

private theorem differentiableAt_comp_planeToC {g : ℂ → ℂ} {t : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (planeToC t)) (L : ℂ →L[ℝ] ℝ) :
    DifferentiableAt ℝ (fun s => L (g (planeToC s))) t := by
  have he : (fun s => L (g (planeToC s))) = L ∘ (g ∘ planeToCLM) := by
    funext s; simp [planeToCLM_apply]
  rw [he]
  refine L.differentiableAt.comp t ((hg.restrictScalars ℝ).comp t ?_)
  exact planeToCLM.differentiableAt

private theorem coordDeriv_one_comp_planeToC {g : ℂ → ℂ} {t : Fin 2 → ℝ}
    (hg : DifferentiableAt ℂ g (planeToC t)) (L : ℂ →L[ℝ] ℝ) :
    coordDeriv 1 (fun s => L (g (planeToC s))) t = L (I * deriv g (planeToC t)) := by
  refine coordDeriv_one_of_line (differentiableAt_comp_planeToC hg L)
    (fun τ => L (g ((t 0 : ℂ) + (τ : ℂ) * I))) (fun τ => by simp [planeToC]) ?_
  have hl : HasDerivAt (fun τ : ℝ => (t 0 : ℂ) + (τ : ℂ) * I) I (t 1) := by
    simpa using ((hasDerivAt_id (t 1 : ℝ)).ofReal_comp.mul_const I).const_add (t 0 : ℂ)
  have hd : HasDerivAt g (deriv g (planeToC t)) ((t 0 : ℂ) + (t 1 : ℂ) * I) := hg.hasDerivAt
  have := L.hasFDerivAt.comp_hasDerivAt (t 1) (hd.comp (t 1) hl)
  rw [mul_comm I]
  exact this

private theorem analyticOnNhd_iteratedDeriv (hΞ : IsOpen Ξ) (hf : DifferentiableOn ℂ f Ξ)
    (ν : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv ν f) Ξ := by
  rw [iteratedDeriv_eq_iterate]
  exact (hf.analyticOnNhd hΞ).iterated_deriv ν

private theorem coordDeriv_one_iterate_holPlane (hΞ : IsOpen Ξ) (hf : DifferentiableOn ℂ f Ξ)
    (L : ℂ →L[ℝ] ℝ) (ν : ℕ) :
    EqOn ((coordDeriv 1)^[ν] (fun s => L (f (planeToC s))))
      (fun s => L (I ^ ν * iteratedDeriv ν f (planeToC s))) (planeToC ⁻¹' Ξ) := by
  induction ν with
  | zero => intro t _; simp
  | succ ν ih =>
    intro t ht
    have hdν : DifferentiableAt ℂ (iteratedDeriv ν f) (planeToC t) :=
      (analyticOnNhd_iteratedDeriv hΞ hf ν (planeToC t) ht).differentiableAt
    rw [Function.iterate_succ_apply', coordDeriv_congr (isOpen_preimage_planeToC hΞ) 1 ih ht,
      coordDeriv_one_comp_planeToC (g := fun z => I ^ ν * iteratedDeriv ν f z) (hdν.const_mul _) L,
      deriv_const_mul _ hdν, iteratedDeriv_succ, pow_succ]
    ring_nf

/-- **`∂ᵣᵛ Re f(x₀ + ir) = Re(iᵛ f⁽ᵛ⁾(x₀ + ir))`** for `f` holomorphic on an open `Ξ`. -/
theorem coordDeriv_one_iterate_holPlaneRe (hΞ : IsOpen Ξ) (hf : DifferentiableOn ℂ f Ξ) (ν : ℕ) :
    EqOn ((coordDeriv 1)^[ν] (holPlaneRe f)) (holPlaneRe (fun z => I ^ ν * iteratedDeriv ν f z))
      (planeToC ⁻¹' Ξ) :=
  coordDeriv_one_iterate_holPlane hΞ hf reCLM ν

/-- **`∂ᵣᵛ Im f(x₀ + ir) = Im(iᵛ f⁽ᵛ⁾(x₀ + ir))`** for `f` holomorphic on an open `Ξ`. -/
theorem coordDeriv_one_iterate_holPlaneIm (hΞ : IsOpen Ξ) (hf : DifferentiableOn ℂ f Ξ) (ν : ℕ) :
    EqOn ((coordDeriv 1)^[ν] (holPlaneIm f)) (holPlaneIm (fun z => I ^ ν * iteratedDeriv ν f z))
      (planeToC ⁻¹' Ξ) :=
  coordDeriv_one_iterate_holPlane hΞ hf imCLM ν

end ClassicalAnalysis

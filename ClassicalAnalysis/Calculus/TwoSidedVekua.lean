/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.InverseVekua

/-!
# The Vekua-type systems of two-sided axial monogenic functions

[PS12, §2, pp. 4–7], Clifford-free. On an open set `Ξ` of the half plane `{(x₀, r) : r > 0}` the
coefficients `A, B, C, D` of `F = A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x`
(`CliffordAnalysis/Axial/TwoSidedAxial.lean`) make `F` left monogenic when they solve the system
(3) (`TwoSidedVekuaLeftOn`) and right monogenic when they solve (4) (`TwoSidedVekuaRightOn`, the
system (3) with `B` and `C` exchanged). With `κ = 2k + m` and `σ = (−1)ˡ(2l − m)`:

* `TwoSidedVekuaOn.left`, `TwoSidedVekuaOn.right` — a solution `(A₁, A₂, A₃)` of the overdetermined
  system (5) gives the solution `(A₁, A₂, A₂, A₃)` of (3) and of (4);
* `coordDeriv_sub_eq_zero_of_twoSided` — a simultaneous solution of (3)–(4) has
  `∂ₓ₀(B − C) = ∂ᵣ(B − C) = 0`, so `B − C` is constant on a connected `Ξ`
  (`exists_sub_eq_const_of_twoSided`); `eq_of_twoSided` — `B = C` where `κ + σ ≠ 0`, which holds
  for `k ≥ 1` (`two_mul_add_add_neg_one_pow_mul_ne_zero`); `not_eq_of_twoSided_printed` — for
  `k = l = 0`, `m = 1` (`Pₖ,ₗ = 1`) the printed conclusion `B = C` fails;
* `twoSidedVekuaOn_exp_iff` — `Aⱼ = e^{x₀} aⱼ(r)` solve (5) exactly when the `aⱼ` solve (6)
  (`TwoSidedBesselSystemOn`); `besselEquation_of_twoSidedBesselSystem` — eliminating `a₃` from the
  last two equations of (6) gives `r a₂″ + (2k + m + 1) a₂′ + r a₂ = 0`;
* `TwoSidedCoeffSystemOn` — the system (5) written for the coefficients `A_{j,n}` of `xⁿ₀/n!` in
  `Aⱼ(x₀, r) = ∑ₙ (xⁿ₀/n!) A_{j,n}(r)`; `TwoSidedCoeffSystemOn.recurrence₁`, `recurrence₂`,
  `recurrence₃` — the recurrence relations of the power series method [PS12, p. 7];
  `twoSidedCoeffSystemOn_iteratedDeriv` — the `x₀`-Taylor coefficients `A_{j,n}(r) = ∂ⁿₓ₀Aⱼ(0, r)`
  of a smooth solution of (5) solve it (`∂ⁿₓ₀` commutes with `∂ᵣ` and `1/r` on `C^∞(Ξ)`);
* `vekuaSeriesCoeff`, `eqOn_vekuaSeriesCoeff_sum`, `exists_vekuaSeriesCoeff` — the closed form
  `A_{2,2n} = ∑_{j=1}^{2n} c_{n,j} A_{2,0}^{(2n−j+1)}/r^{j−1}`, and the same for `A_{2,2n+1}` with
  `A_{2,1}`, with integers `c_{n,j}` computed by the operator `−d² − ((2k + m + 1)/r) d` acting on
  the coefficients of sums `∑ⱼ cⱼ f^{(w−j)}/rʲ` (`diagDerivCoeff`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis

/-! ## The systems (3), (4), (5) -/

/-- **The system (3)** of [PS12, p. 4]: with `t = (x₀, r)`,
`∂ₓ₀A − r∂ᵣB = (2k + m)B + (−1)^{l+1}(2l − m)C`, `∂ₓ₀B + (1/r)∂ᵣA = (−1)ˡ(2l − m)D`,
`∂ₓ₀C − r∂ᵣD = (2k + m + 2)D`, `∂ₓ₀D + (1/r)∂ᵣC = 0` on `Ξ`. -/
structure TwoSidedVekuaLeftOn (k m l : ℕ) (A B C D : (Fin 2 → ℝ) → ℝ) (Ξ : Set (Fin 2 → ℝ)) :
    Prop where
  eq₁ : ∀ t ∈ Ξ, coordDeriv 0 A t - t 1 * coordDeriv 1 B t =
    (2 * k + m : ℝ) * B t + (-1) ^ (l + 1) * (2 * l - m : ℝ) * C t
  eq₂ : ∀ t ∈ Ξ, coordDeriv 0 B t + 1 / t 1 * coordDeriv 1 A t = (-1) ^ l * (2 * l - m : ℝ) * D t
  eq₃ : ∀ t ∈ Ξ, coordDeriv 0 C t - t 1 * coordDeriv 1 D t = (2 * k + m + 2 : ℝ) * D t
  eq₄ : ∀ t ∈ Ξ, coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 C t = 0

/-- **The system (4)** of [PS12, p. 5]: `∂ₓ₀A − r∂ᵣC = (2k + m)C + (−1)^{l+1}(2l − m)B`,
`∂ₓ₀C + (1/r)∂ᵣA = (−1)ˡ(2l − m)D`, `∂ₓ₀B − r∂ᵣD = (2k + m + 2)D`, `∂ₓ₀D + (1/r)∂ᵣB = 0`: the
system (3) with `B` and `C` exchanged. -/
def TwoSidedVekuaRightOn (k m l : ℕ) (A B C D : (Fin 2 → ℝ) → ℝ) (Ξ : Set (Fin 2 → ℝ)) : Prop :=
  TwoSidedVekuaLeftOn k m l A C B D Ξ

/-- **The overdetermined system (5)** of [PS12, Proposition 1, p. 5]:
`∂ₓ₀A₁ − r∂ᵣA₂ = ((2k + m) + (−1)^{l+1}(2l − m))A₂`, `∂ₓ₀A₂ + (1/r)∂ᵣA₁ = (−1)ˡ(2l − m)A₃`,
`∂ₓ₀A₂ − r∂ᵣA₃ = (2k + m + 2)A₃`, `∂ₓ₀A₃ + (1/r)∂ᵣA₂ = 0`. -/
structure TwoSidedVekuaOn (k m l : ℕ) (A₁ A₂ A₃ : (Fin 2 → ℝ) → ℝ) (Ξ : Set (Fin 2 → ℝ)) :
    Prop where
  eq₁ : ∀ t ∈ Ξ, coordDeriv 0 A₁ t - t 1 * coordDeriv 1 A₂ t =
    ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) * A₂ t
  eq₂ : ∀ t ∈ Ξ, coordDeriv 0 A₂ t + 1 / t 1 * coordDeriv 1 A₁ t =
    (-1) ^ l * (2 * l - m : ℝ) * A₃ t
  eq₃ : ∀ t ∈ Ξ, coordDeriv 0 A₂ t - t 1 * coordDeriv 1 A₃ t = (2 * k + m + 2 : ℝ) * A₃ t
  eq₄ : ∀ t ∈ Ξ, coordDeriv 0 A₃ t + 1 / t 1 * coordDeriv 1 A₂ t = 0

variable {k m l : ℕ} {Ξ : Set (Fin 2 → ℝ)}

/-- A solution of (5) gives the solution `(A₁, A₂, A₂, A₃)` of (3). -/
theorem TwoSidedVekuaOn.left {A₁ A₂ A₃ : (Fin 2 → ℝ) → ℝ} (h : TwoSidedVekuaOn k m l A₁ A₂ A₃ Ξ) :
    TwoSidedVekuaLeftOn k m l A₁ A₂ A₂ A₃ Ξ where
  eq₁ t ht := by rw [h.eq₁ t ht]; ring
  eq₂ := h.eq₂
  eq₃ := h.eq₃
  eq₄ := h.eq₄

/-- A solution of (5) gives the solution `(A₁, A₂, A₂, A₃)` of (4). -/
theorem TwoSidedVekuaOn.right {A₁ A₂ A₃ : (Fin 2 → ℝ) → ℝ} (h : TwoSidedVekuaOn k m l A₁ A₂ A₃ Ξ) :
    TwoSidedVekuaRightOn k m l A₁ A₂ A₂ A₃ Ξ :=
  h.left

/-! ## Simultaneous solutions of (3) and (4) -/

private theorem coordDeriv_sub_apply {f g : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (i : Fin 2) :
    coordDeriv i (fun s => f s - g s) t = coordDeriv i f t - coordDeriv i g t := by
  simp only [coordDeriv, fderiv_fun_sub hf hg]
  rfl

/-- **`∂ₓ₀(B − C) = ∂ᵣ(B − C) = 0`** [PS12, p. 5] for a simultaneous solution of (3) and (4), at
a point off `r = 0` where `B` and `C` are differentiable. -/
theorem coordDeriv_sub_eq_zero_of_twoSided {A B C D : (Fin 2 → ℝ) → ℝ}
    (hL : TwoSidedVekuaLeftOn k m l A B C D Ξ) (hR : TwoSidedVekuaRightOn k m l A B C D Ξ)
    {t : Fin 2 → ℝ} (ht : t ∈ Ξ) (ht1 : t 1 ≠ 0) (hB : DifferentiableAt ℝ B t)
    (hC : DifferentiableAt ℝ C t) :
    coordDeriv 0 (fun s => B s - C s) t = 0 ∧ coordDeriv 1 (fun s => B s - C s) t = 0 := by
  rw [coordDeriv_sub_apply hB hC, coordDeriv_sub_apply hB hC]
  have e₂ := hL.eq₂ t ht
  have e₂' := hR.eq₂ t ht
  have e₄ := hL.eq₄ t ht
  have e₄' := hR.eq₄ t ht
  refine ⟨by linear_combination e₂ - e₂', ?_⟩
  have h : 1 / t 1 * (coordDeriv 1 B t - coordDeriv 1 C t) = 0 := by
    linear_combination e₄' - e₄
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (one_div_ne_zero ht1)
  · exact h

/-- **`B − C` is constant** [PS12, p. 5] on a connected open `Ξ` off `r = 0`, for a simultaneous
`C¹` solution of (3) and (4). -/
theorem exists_sub_eq_const_of_twoSided (hΞ : IsOpen Ξ) (hΞc : IsPreconnected Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {A B C D : (Fin 2 → ℝ) → ℝ} (hB : ContDiffOn ℝ 1 B Ξ)
    (hC : ContDiffOn ℝ 1 C Ξ) (hL : TwoSidedVekuaLeftOn k m l A B C D Ξ)
    (hR : TwoSidedVekuaRightOn k m l A B C D Ξ) : ∃ c : ℝ, ∀ t ∈ Ξ, B t - C t = c := by
  have hdB : ∀ t ∈ Ξ, DifferentiableAt ℝ B t := fun t ht =>
    (hB.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero
  have hdC : ∀ t ∈ Ξ, DifferentiableAt ℝ C t := fun t ht =>
    (hC.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero
  refine hΞ.exists_is_const_of_fderiv_eq_zero hΞc
    (fun t ht => ((hdB t ht).sub (hdC t ht)).differentiableWithinAt) fun t ht => ?_
  obtain ⟨h0, h1⟩ := coordDeriv_sub_eq_zero_of_twoSided hL hR ht (hpos t ht).ne' (hdB t ht)
    (hdC t ht)
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v 0 • (Pi.single 0 1 : Fin 2 → ℝ) + v 1 • Pi.single 1 1 := by
    funext i; fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul]
  simp only [coordDeriv] at h0 h1
  simp [h0, h1]

/-- **`B = C`** [PS12, p. 5] at a point off `r = 0` where `B` and `C` are differentiable, for a
simultaneous solution of (3) and (4), provided `(2k + m) + (−1)ˡ(2l − m) ≠ 0`. -/
theorem eq_of_twoSided {A B C D : (Fin 2 → ℝ) → ℝ}
    (hκ : (2 * k + m : ℝ) + (-1) ^ l * (2 * l - m : ℝ) ≠ 0)
    (hL : TwoSidedVekuaLeftOn k m l A B C D Ξ) (hR : TwoSidedVekuaRightOn k m l A B C D Ξ)
    {t : Fin 2 → ℝ} (ht : t ∈ Ξ) (ht1 : t 1 ≠ 0) (hB : DifferentiableAt ℝ B t)
    (hC : DifferentiableAt ℝ C t) : B t = C t := by
  have h1 := (coordDeriv_sub_eq_zero_of_twoSided hL hR ht ht1 hB hC).2
  rw [coordDeriv_sub_apply hB hC] at h1
  have e₁ := hL.eq₁ t ht
  have e₁' := hR.eq₁ t ht
  have h : ((2 * k + m : ℝ) + (-1) ^ l * (2 * l - m : ℝ)) * (B t - C t) = 0 := by
    linear_combination e₁' - e₁ - t 1 * h1
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hκ
  · linarith

/-- `(2k + m) + (−1)ˡ(2l − m) ≠ 0` for `k ≥ 1` and `l ≤ m`: it is `2(k + l)` for even `l` and
`2(k + m − l)` for odd `l`. -/
theorem two_mul_add_add_neg_one_pow_mul_ne_zero (hk : 1 ≤ k) (hl : l ≤ m) :
    (2 * k + m : ℝ) + (-1) ^ l * (2 * l - m : ℝ) ≠ 0 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (l : ℝ) ≤ m := by exact_mod_cast hl
  rcases Nat.even_or_odd l with he | ho
  · rw [he.neg_one_pow]
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  · rw [ho.neg_one_pow]
    nlinarith

private theorem coordDeriv_apply_coord (i j : Fin 2) (t : Fin 2 → ℝ) :
    coordDeriv i (fun s => s j) t = (Pi.single i 1 : Fin 2 → ℝ) j := by
  simp [coordDeriv, fderiv_apply]

private theorem coordDeriv_const' (i : Fin 2) (c : ℝ) (t : Fin 2 → ℝ) :
    coordDeriv i (fun _ => c) t = 0 := by
  simp [coordDeriv]

/-- **[PS12, p. 5], as printed: the conclusion `B = C` fails for `k = l = 0`.** For `m = 1` and
`Pₖ,ₗ = 1` (`k = l = 0`), `A = x₀`, `B = 1`, `C = D = 0` solve (3) and (4) on the half plane, and
`B ≠ C`: here `(2k + m) + (−1)ˡ(2l − m) = 0`, and `F = x₀ + x` is two-sided monogenic. -/
theorem not_eq_of_twoSided_printed :
    ¬ ∀ (k m l : ℕ) (Ξ : Set (Fin 2 → ℝ)) (A B C D : (Fin 2 → ℝ) → ℝ), IsOpen Ξ →
      (∀ t ∈ Ξ, 0 < t 1) → ContDiffOn ℝ 1 A Ξ → ContDiffOn ℝ 1 B Ξ → ContDiffOn ℝ 1 C Ξ →
      ContDiffOn ℝ 1 D Ξ → TwoSidedVekuaLeftOn k m l A B C D Ξ →
      TwoSidedVekuaRightOn k m l A B C D Ξ → ∀ t ∈ Ξ, B t = C t := by
  intro h
  have hΞ : IsOpen {t : Fin 2 → ℝ | 0 < t 1} := isOpen_lt continuous_const (continuous_apply 1)
  have hA : ContDiffOn ℝ 1 (fun t : Fin 2 → ℝ => t 0) {t | 0 < t 1} :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffOn
  have hc : ∀ c : ℝ, ContDiffOn ℝ 1 (fun _ : Fin 2 → ℝ => c) {t | 0 < t 1} :=
    fun c => contDiffOn_const
  have key := h 0 1 0 {t | 0 < t 1} (fun t => t 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) hΞ
    (fun t ht => ht) hA (hc 1) (hc 0) (hc 0)
    ⟨fun t _ => by simp [coordDeriv_apply_coord, coordDeriv_const'],
      fun t _ => by simp [coordDeriv_apply_coord, coordDeriv_const'],
      fun t _ => by simp [coordDeriv_const'], fun t _ => by simp [coordDeriv_const']⟩
    ⟨fun t _ => by simp [coordDeriv_apply_coord, coordDeriv_const'],
      fun t _ => by simp [coordDeriv_apply_coord, coordDeriv_const'],
      fun t _ => by simp [coordDeriv_const'], fun t _ => by simp [coordDeriv_const']⟩
    ![0, 1] (by simp)
  simp at key

/-! ## Exponential solutions: the system (6) -/

/-- **The system (6)** of [PS12, p. 6], for functions of `r` on `U`:
`a₁ − r a₂′ = ((2k + m) + (−1)^{l+1}(2l − m)) a₂`, `a₂ + a₁′/r = (−1)ˡ(2l − m) a₃`,
`a₂ − r a₃′ = (2k + m + 2) a₃`, `a₃ + a₂′/r = 0`. -/
structure TwoSidedBesselSystemOn (k m l : ℕ) (a₁ a₂ a₃ : ℝ → ℝ) (U : Set ℝ) : Prop where
  eq₁ : ∀ r ∈ U, a₁ r - r * deriv a₂ r = ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) * a₂ r
  eq₂ : ∀ r ∈ U, a₂ r + deriv a₁ r / r = (-1) ^ l * (2 * l - m : ℝ) * a₃ r
  eq₃ : ∀ r ∈ U, a₂ r - r * deriv a₃ r = (2 * k + m + 2 : ℝ) * a₃ r
  eq₄ : ∀ r ∈ U, a₃ r + deriv a₂ r / r = 0

private theorem coordDeriv_exp_mul {a : ℝ → ℝ} {t : Fin 2 → ℝ} (ha : DifferentiableAt ℝ a (t 1)) :
    coordDeriv 0 (fun s : Fin 2 → ℝ => Real.exp (s 0) * a (s 1)) t = Real.exp (t 0) * a (t 1) ∧
      coordDeriv 1 (fun s : Fin 2 → ℝ => Real.exp (s 0) * a (s 1)) t =
        Real.exp (t 0) * deriv a (t 1) := by
  have hd : DifferentiableAt ℝ (fun s : Fin 2 → ℝ => Real.exp (s 0) * a (s 1)) t :=
    (Real.differentiable_exp.differentiableAt.comp t (differentiableAt_apply 0 t)).mul
      (ha.comp t (differentiableAt_apply 1 t))
  constructor
  · refine coordDeriv_eq_of_hasDerivAt 0 hd ?_
    simpa using (Real.hasDerivAt_exp (t 0)).mul_const (a (t 1))
  · refine coordDeriv_eq_of_hasDerivAt 1 hd ?_
    simpa using ha.hasDerivAt.const_mul (Real.exp (t 0))

/-- **[PS12, p. 6]: `Aⱼ(x₀, r) = e^{x₀} aⱼ(r)` solve (5) exactly when the `aⱼ` solve (6)**, for
`aⱼ` differentiable on an open `U ⊆ (0, ∞)` and `Ξ = ℝ × U`. -/
theorem twoSidedVekuaOn_exp_iff {U : Set ℝ} (hU : IsOpen U) {a₁ a₂ a₃ : ℝ → ℝ}
    (h₁ : DifferentiableOn ℝ a₁ U) (h₂ : DifferentiableOn ℝ a₂ U) (h₃ : DifferentiableOn ℝ a₃ U) :
    TwoSidedVekuaOn k m l (fun t => Real.exp (t 0) * a₁ (t 1)) (fun t => Real.exp (t 0) * a₂ (t 1))
        (fun t => Real.exp (t 0) * a₃ (t 1)) {t | t 1 ∈ U} ↔
      TwoSidedBesselSystemOn k m l a₁ a₂ a₃ U := by
  have d₁ := fun r (hr : r ∈ U) => h₁.differentiableAt (hU.mem_nhds hr)
  have d₂ := fun r (hr : r ∈ U) => h₂.differentiableAt (hU.mem_nhds hr)
  have d₃ := fun r (hr : r ∈ U) => h₃.differentiableAt (hU.mem_nhds hr)
  constructor
  · intro h
    have pt : ∀ r ∈ U, (![0, r] : Fin 2 → ℝ) ∈ {t : Fin 2 → ℝ | t 1 ∈ U} := fun r hr => by
      simpa using hr
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · have e := h.eq₁ _ (pt r hr)
      rw [(coordDeriv_exp_mul (by simpa using d₁ r hr)).1,
        (coordDeriv_exp_mul (by simpa using d₂ r hr)).2] at e
      simpa using e
    · have e := h.eq₂ _ (pt r hr)
      rw [(coordDeriv_exp_mul (by simpa using d₂ r hr)).1,
        (coordDeriv_exp_mul (by simpa using d₁ r hr)).2] at e
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero, one_mul] at e
      linear_combination e
    · have e := h.eq₃ _ (pt r hr)
      rw [(coordDeriv_exp_mul (by simpa using d₂ r hr)).1,
        (coordDeriv_exp_mul (by simpa using d₃ r hr)).2] at e
      simpa using e
    · have e := h.eq₄ _ (pt r hr)
      rw [(coordDeriv_exp_mul (by simpa using d₃ r hr)).1,
        (coordDeriv_exp_mul (by simpa using d₂ r hr)).2] at e
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero, one_mul] at e
      linear_combination e
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [(coordDeriv_exp_mul (d₁ _ ht)).1, (coordDeriv_exp_mul (d₂ _ ht)).2]
      linear_combination Real.exp (t 0) * h.eq₁ _ ht
    · rw [(coordDeriv_exp_mul (d₂ _ ht)).1, (coordDeriv_exp_mul (d₁ _ ht)).2]
      linear_combination Real.exp (t 0) * h.eq₂ _ ht
    · rw [(coordDeriv_exp_mul (d₂ _ ht)).1, (coordDeriv_exp_mul (d₃ _ ht)).2]
      linear_combination Real.exp (t 0) * h.eq₃ _ ht
    · rw [(coordDeriv_exp_mul (d₃ _ ht)).1, (coordDeriv_exp_mul (d₂ _ ht)).2]
      linear_combination Real.exp (t 0) * h.eq₄ _ ht

/-- **[PS12, p. 6]: eliminating `a₃` from the last two equations of (6)** gives the Bessel-type
equation `r a₂″ + (2k + m + 1) a₂′ + r a₂ = 0`, on an open `U ⊆ (0, ∞)` where `a₂′` is
differentiable. -/
theorem besselEquation_of_twoSidedBesselSystem {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {a₂ a₃ : ℝ → ℝ} (h₂' : DifferentiableOn ℝ (deriv a₂) U)
    (e₃ : ∀ r ∈ U, a₂ r - r * deriv a₃ r = (2 * k + m + 2 : ℝ) * a₃ r)
    (e₄ : ∀ r ∈ U, a₃ r + deriv a₂ r / r = 0) :
    ∀ r ∈ U, r * deriv (deriv a₂) r + (2 * k + m + 1 : ℝ) * deriv a₂ r + r * a₂ r = 0 := by
  intro r hr
  have hr0 := (hUpos r hr).ne'
  have hEq : a₃ =ᶠ[𝓝 r] fun s => -(deriv a₂ s / s) := by
    filter_upwards [hU.mem_nhds hr] with s hs
    linear_combination e₄ s hs
  have hd : HasDerivAt (fun s => -(deriv a₂ s / s))
      (-((deriv (deriv a₂) r * r - deriv a₂ r * 1) / r ^ 2)) r :=
    (((h₂'.differentiableAt (hU.mem_nhds hr)).hasDerivAt).div (hasDerivAt_id r) hr0).neg
  have h3 : deriv a₃ r = -((deriv (deriv a₂) r * r - deriv a₂ r * 1) / r ^ 2) := by
    rw [hEq.deriv_eq, hd.deriv]
  have e := e₃ r hr
  rw [h3, show a₃ r = -(deriv a₂ r / r) by linear_combination e₄ r hr] at e
  field_simp at e
  linear_combination e


/-! ## The power series method -/

/-- **The system (5) for the coefficients of `xⁿ₀/n!`** [PS12, p. 7]: substituting
`Aⱼ(x₀, r) = ∑ₙ (xⁿ₀/n!) A_{j,n}(r)` into (5) and comparing coefficients,
`A_{1,n+1} − r A_{2,n}′ = ((2k + m) + (−1)^{l+1}(2l − m)) A_{2,n}`,
`A_{2,n+1} + (1/r) A_{1,n}′ = (−1)ˡ(2l − m) A_{3,n}`, `A_{2,n+1} − r A_{3,n}′ = (2k + m + 2) A_{3,n}`,
`A_{3,n+1} + (1/r) A_{2,n}′ = 0`. -/
structure TwoSidedCoeffSystemOn (k m l : ℕ) (A₁ A₂ A₃ : ℕ → ℝ → ℝ) (U : Set ℝ) : Prop where
  eq₁ : ∀ n, ∀ r ∈ U, A₁ (n + 1) r - r * deriv (A₂ n) r =
    ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) * A₂ n r
  eq₂ : ∀ n, ∀ r ∈ U, A₂ (n + 1) r + 1 / r * deriv (A₁ n) r =
    (-1) ^ l * (2 * l - m : ℝ) * A₃ n r
  eq₃ : ∀ n, ∀ r ∈ U, A₂ (n + 1) r - r * deriv (A₃ n) r = (2 * k + m + 2 : ℝ) * A₃ n r
  eq₄ : ∀ n, ∀ r ∈ U, A₃ (n + 1) r + 1 / r * deriv (A₂ n) r = 0

namespace TwoSidedCoeffSystemOn

variable {A₁ A₂ A₃ : ℕ → ℝ → ℝ} {U : Set ℝ}

/-- **[PS12, p. 7]: `A_{3,n+1} = −(1/r) A_{2,n}′`**. -/
theorem recurrence₃ (h : TwoSidedCoeffSystemOn k m l A₁ A₂ A₃ U) (n : ℕ) {r : ℝ} (hr : r ∈ U) :
    A₃ (n + 1) r = -(1 / r) * deriv (A₂ n) r := by
  linear_combination h.eq₄ n r hr

/-- **[PS12, p. 7]: `A_{1,n+1} = r A_{2,n}′ + ((2k + m) + (−1)^{l+1}(2l − m)) A_{2,n}`**. -/
theorem recurrence₁ (h : TwoSidedCoeffSystemOn k m l A₁ A₂ A₃ U) (n : ℕ) {r : ℝ} (hr : r ∈ U) :
    A₁ (n + 1) r = r * deriv (A₂ n) r +
      ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) * A₂ n r := by
  linear_combination h.eq₁ n r hr

/-- **[PS12, p. 7]: `A_{2,n+1} = −A_{2,n−1}″ − ((2k + m + 1)/r) A_{2,n−1}′`** for `n ≥ 1`, on an open
`U ⊆ (0, ∞)` where the `A_{2,n}′` are differentiable. -/
theorem recurrence₂ (h : TwoSidedCoeffSystemOn k m l A₁ A₂ A₃ U) (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) (hd : ∀ n, DifferentiableOn ℝ (deriv (A₂ n)) U) {n : ℕ}
    (hn : 1 ≤ n) {r : ℝ} (hr : r ∈ U) :
    A₂ (n + 1) r = -deriv (deriv (A₂ (n - 1))) r -
      (2 * k + m + 1 : ℝ) / r * deriv (A₂ (n - 1)) r := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hr0 := (hUpos r hr).ne'
  have hEq : A₃ (n + 1) =ᶠ[𝓝 r] fun s => -s⁻¹ * deriv (A₂ n) s := by
    filter_upwards [hU.mem_nhds hr] with s hs
    rw [h.recurrence₃ n hs, one_div]
  have hD : HasDerivAt (fun s => -s⁻¹ * deriv (A₂ n) s)
      (-(-(r ^ 2)⁻¹) * deriv (A₂ n) r + -r⁻¹ * deriv (deriv (A₂ n)) r) r :=
    ((hasDerivAt_inv hr0).neg).mul ((hd n).differentiableAt (hU.mem_nhds hr)).hasDerivAt
  have e := h.eq₃ (n + 1) r hr
  rw [hEq.deriv_eq, hD.deriv, hEq.eq_of_nhds] at e
  field_simp at e ⊢
  linear_combination e

end TwoSidedCoeffSystemOn

section Taylor

variable {A₁ A₂ A₃ : (Fin 2 → ℝ) → ℝ}

local notation "∂₀" => coordDeriv (0 : Fin 2)

/-- `∂ⁿₓ₀` applied to `∂ₓ₀X − r∂ᵣY = αY`, on a smooth solution. -/
private theorem iterate_shapeA (hΞ : IsOpen Ξ) (hj : ∀ t ∈ Ξ, t 1 ≠ 0) {X Y : (Fin 2 → ℝ) → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ξ) (hY : ContDiffOn ℝ ∞ Y Ξ) {α : ℝ}
    (h : ∀ t ∈ Ξ, ∂₀ X t - t 1 * coordDeriv 1 Y t = α * Y t) (n : ℕ) {t : Fin 2 → ℝ}
    (ht : t ∈ Ξ) :
    ∂₀^[n + 1] X t - t 1 * coordDeriv 1 (∂₀^[n] Y) t = α * ∂₀^[n] Y t := by
  set D₀ := smoothOnZeroPartial Ξ hΞ 0
  set D₁ := smoothOnZeroPartial Ξ hΞ 1
  set I := invCoordMul Ξ hj
  set x := smoothOnZeroOf X hX
  set y := smoothOnZeroOf Y hY
  have R₀ := realizesOn_coordDeriv hΞ (0 : Fin 2)
  have R₁ := realizesOn_coordDeriv hΞ (1 : Fin 2)
  have hx := eqOn_smoothOnZeroOf X hX
  have hy := eqOn_smoothOnZeroOf Y hY
  have hzero : I (D₀ x) - D₁ y - α • I y = 0 := by
    refine Subtype.ext (funext fun s => ?_)
    by_cases hs : s ∈ Ξ
    · simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, I, invCoordMul, smoothMul_apply]
      rw [← R₀ hx hs, ← R₁ hy hs, ← hy hs]
      have e := h s hs
      have := hj s hs
      field_simp
      linear_combination e
    · exact (I (D₀ x) - D₁ y - α • I y).2.2 s hs
  have c₀₁ : Commute D₀ D₁ := smoothOnZeroPartial_comm hΞ 0 1
  have c₀I : Commute D₀ I := smoothOnZeroPartial_mul_invCoordMul_of_ne hΞ hj (by decide)
  have hn := congrArg (D₀ ^ n) hzero
  rw [map_zero, map_sub, map_sub, map_smul, ← mul_apply_eq_comp, (c₀I.pow_left n).eq,
    mul_apply_eq_comp, ← mul_apply_eq_comp (D₀ ^ n) D₁, (c₀₁.pow_left n).eq,
    mul_apply_eq_comp, ← mul_apply_eq_comp (D₀ ^ n) I, (c₀I.pow_left n).eq,
    mul_apply_eq_comp, ← mul_apply_eq_comp (D₀ ^ n) D₀, ← pow_succ] at hn
  have v := congrFun (congrArg Subtype.val hn) t
  simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Submodule.coe_zero, Pi.zero_apply, I, invCoordMul, smoothMul_apply] at v
  rw [← (R₀.iterate (n + 1)) hx ht, ← R₁ ((R₀.iterate n) hy) ht, ← (R₀.iterate n) hy ht] at v
  have := hj t ht
  field_simp at v
  linear_combination v

/-- `∂ⁿₓ₀` applied to `∂ₓ₀X + (1/r)∂ᵣY = αZ`, on a smooth solution. -/
private theorem iterate_shapeB (hΞ : IsOpen Ξ) (hj : ∀ t ∈ Ξ, t 1 ≠ 0) {X Y Z : (Fin 2 → ℝ) → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ξ) (hY : ContDiffOn ℝ ∞ Y Ξ) (hZ : ContDiffOn ℝ ∞ Z Ξ) {α : ℝ}
    (h : ∀ t ∈ Ξ, ∂₀ X t + 1 / t 1 * coordDeriv 1 Y t = α * Z t) (n : ℕ) {t : Fin 2 → ℝ}
    (ht : t ∈ Ξ) :
    ∂₀^[n + 1] X t + 1 / t 1 * coordDeriv 1 (∂₀^[n] Y) t = α * ∂₀^[n] Z t := by
  set D₀ := smoothOnZeroPartial Ξ hΞ 0
  set D₁ := smoothOnZeroPartial Ξ hΞ 1
  set I := invCoordMul Ξ hj
  set x := smoothOnZeroOf X hX
  set y := smoothOnZeroOf Y hY
  set z := smoothOnZeroOf Z hZ
  have R₀ := realizesOn_coordDeriv hΞ (0 : Fin 2)
  have R₁ := realizesOn_coordDeriv hΞ (1 : Fin 2)
  have hx := eqOn_smoothOnZeroOf X hX
  have hy := eqOn_smoothOnZeroOf Y hY
  have hz := eqOn_smoothOnZeroOf Z hZ
  have hzero : D₀ x + I (D₁ y) - α • z = 0 := by
    refine Subtype.ext (funext fun s => ?_)
    by_cases hs : s ∈ Ξ
    · simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, I,
        invCoordMul, smoothMul_apply]
      rw [← R₀ hx hs, ← R₁ hy hs, ← hz hs]
      have e := h s hs
      rw [one_div] at e
      linear_combination e
    · exact (D₀ x + I (D₁ y) - α • z).2.2 s hs
  have c₀₁ : Commute D₀ D₁ := smoothOnZeroPartial_comm hΞ 0 1
  have c₀I : Commute D₀ I := smoothOnZeroPartial_mul_invCoordMul_of_ne hΞ hj (by decide)
  have hn := congrArg (D₀ ^ n) hzero
  rw [map_zero, map_sub, map_add, map_smul, ← mul_apply_eq_comp (D₀ ^ n) I,
    (c₀I.pow_left n).eq, mul_apply_eq_comp, ← mul_apply_eq_comp (D₀ ^ n) D₁,
    (c₀₁.pow_left n).eq, mul_apply_eq_comp, ← mul_apply_eq_comp (D₀ ^ n) D₀,
    ← pow_succ] at hn
  have v := congrFun (congrArg Subtype.val hn) t
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, I, invCoordMul,
    smoothMul_apply] at v
  rw [← (R₀.iterate (n + 1)) hx ht, ← R₁ ((R₀.iterate n) hy) ht, ← (R₀.iterate n) hz ht] at v
  rw [one_div]
  linear_combination v

/-- `∂ᵣ G(0, r)` is the derivative along the `r`-line. -/
private theorem deriv_line (hΞ : IsOpen Ξ) {G : (Fin 2 → ℝ) → ℝ} (hG : ContDiffOn ℝ ∞ G Ξ)
    {r : ℝ} (hr : (![0, r] : Fin 2 → ℝ) ∈ Ξ) :
    deriv (fun s => G ![0, s]) r = coordDeriv 1 G ![0, r] := by
  have h := hasDerivAt_line_one (differentiableAt_of_mem hΞ hG hr)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h.deriv

/-- **[PS12, p. 7]: the `x₀`-Taylor coefficients of a solution of (5) solve the system of the
coefficients**: for `A₁, A₂, A₃` smooth on the open `Ξ ⊂ ℝ²₊` solving (5), the coefficients
`A_{j,n}(r) = ∂ⁿₓ₀Aⱼ(0, r)` of `Aⱼ(x₀, r) = ∑ₙ (xⁿ₀/n!) A_{j,n}(r)` solve
`TwoSidedCoeffSystemOn` on `{r : (0, r) ∈ Ξ}`; in particular `A_{j,0}(r) = Aⱼ(0, r)` and
`A_{2,1}(r) = ∂ₓ₀A₂(0, r)`. -/
theorem twoSidedCoeffSystemOn_iteratedDeriv (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (h₁ : ContDiffOn ℝ ∞ A₁ Ξ) (h₂ : ContDiffOn ℝ ∞ A₂ Ξ) (h₃ : ContDiffOn ℝ ∞ A₃ Ξ)
    (h : TwoSidedVekuaOn k m l A₁ A₂ A₃ Ξ) :
    TwoSidedCoeffSystemOn k m l (fun n r => ∂₀^[n] A₁ ![0, r]) (fun n r => ∂₀^[n] A₂ ![0, r])
      (fun n r => ∂₀^[n] A₃ ![0, r]) {r | (![0, r] : Fin 2 → ℝ) ∈ Ξ} := by
  have hj : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).ne'
  have hs : ∀ (G : (Fin 2 → ℝ) → ℝ), ContDiffOn ℝ ∞ G Ξ → ∀ n,
      ContDiffOn ℝ ∞ (∂₀^[n] G) Ξ := fun G hG n =>
    contDiffOn_of_eqOn ((realizesOn_coordDeriv hΞ 0).iterate n (eqOn_smoothOnZeroOf G hG))
  have h1 : ∀ r, (![0, r] : Fin 2 → ℝ) 1 = r := fun r => rfl
  refine ⟨fun n r hr => ?_, fun n r hr => ?_, fun n r hr => ?_, fun n r hr => ?_⟩
  · have e := iterate_shapeA hΞ hj h₁ h₂ (h.eq₁) n hr
    rw [h1] at e
    simp only [deriv_line hΞ (hs _ h₂ n) hr]
    exact e
  · have e := iterate_shapeB hΞ hj h₂ h₁ h₃ (h.eq₂) n hr
    rw [h1] at e
    simp only [deriv_line hΞ (hs _ h₁ n) hr]
    exact e
  · have e := iterate_shapeA hΞ hj h₂ h₃ (h.eq₃) n hr
    rw [h1] at e
    simp only [deriv_line hΞ (hs _ h₃ n) hr]
    exact e
  · have e := iterate_shapeB hΞ hj h₃ h₂ h₂ (α := 0) (fun t ht => by rw [h.eq₄ t ht, zero_mul])
      n hr
    rw [h1, zero_mul] at e
    simp only [deriv_line hΞ (hs _ h₂ n) hr]
    exact e

end Taylor

/-! ## The closed form of the coefficients -/

section ClosedForm

/-- The coefficients of the derivative of `∑_{j ≤ w} cⱼ f^{(w−j)}/rʲ`, a sum of the same form of
weight `w + 1`: `(f^{(i)}/rʲ)′ = f^{(i+1)}/rʲ − j f^{(i)}/r^{j+1}`. -/
def diagDerivCoeff (w : ℕ) (c : ℕ → ℤ) (j : ℕ) : ℤ :=
  (if j ≤ w then c j else 0) - if j = 0 then 0 else ((j : ℤ) - 1) * c (j - 1)

/-- **The integer coefficients of the closed form** [PS12, p. 7], indexed from `0`:
`A_{2,2n} = ∑_{j ≤ 2n} c_{n,j+1} A_{2,0}^{(2n−j)}/rʲ`, with `c₀ = δ₀` and the operator
`−d² − (a/r) d`, `a = 2k + m + 1`, acting on the coefficients. -/
def vekuaDiagCoeff (a : ℤ) : ℕ → ℕ → ℤ
  | 0 => fun j => if j = 0 then 1 else 0
  | n + 1 => fun j => -diagDerivCoeff (2 * n + 1) (diagDerivCoeff (2 * n) (vekuaDiagCoeff a n)) j -
      if j = 0 then 0 else a * diagDerivCoeff (2 * n) (vekuaDiagCoeff a n) (j - 1)

/-- **The integers `c_{n,j}` of [PS12, p. 7]**, `j ≥ 1`. -/
def vekuaSeriesCoeff (a : ℤ) (n j : ℕ) : ℤ := vekuaDiagCoeff a n (j - 1)

/-- The sum `∑_{j ≤ w} cⱼ f^{(w−j)}(r)/rʲ`. -/
private def diagSum (f : ℝ → ℝ) (w : ℕ) (c : ℕ → ℤ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (w + 1), (c j : ℝ) * iteratedDeriv (w - j) f r / r ^ j

variable {U : Set ℝ} {f : ℝ → ℝ}

private theorem hasDerivAt_iteratedDeriv (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : ℕ)
    {r : ℝ} (hr : r ∈ U) : HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f r) r := by
  have hd : DifferentiableAt ℝ (iteratedDerivWithin i f U) r :=
    (hf.differentiableOn_iteratedDerivWithin (m := i) (by exact_mod_cast WithTop.coe_lt_top _)
      hU.uniqueDiffOn).differentiableAt (hU.mem_nhds hr)
  have he : iteratedDerivWithin i f U =ᶠ[𝓝 r] iteratedDeriv i f :=
    eventually_of_mem (hU.mem_nhds hr) (iteratedDerivWithin_of_isOpen hU)
  rw [iteratedDeriv_succ]
  exact (hd.congr_of_eventuallyEq he.symm).hasDerivAt

/-- `∑ⱼ cⱼ g(j)/r^{j+1} = ∑ⱼ [j ≠ 0] c_{j−1} g(j − 1)/rʲ`: the shift of the index. -/
private theorem sum_shift (w : ℕ) (c : ℕ → ℝ) (g : ℕ → ℝ) (r : ℝ) :
    ∑ j ∈ Finset.range (w + 1), c j * g j / r ^ (j + 1) =
      ∑ j ∈ Finset.range (w + 2), (if j = 0 then 0 else c (j - 1)) * g (j - 1) / r ^ j := by
  rw [Finset.sum_range_succ' _ (w + 1)]
  simp

/-- **`(∑_{j ≤ w} cⱼ f^{(w−j)}/rʲ)′ = ∑_{j ≤ w+1} c′ⱼ f^{(w+1−j)}/rʲ`**. -/
private theorem hasDerivAt_diagSum (hU : IsOpen U) (hUpos : ∀ r ∈ U, 0 < r)
    (hf : ContDiffOn ℝ ∞ f U) (w : ℕ) (c : ℕ → ℤ) {r : ℝ} (hr : r ∈ U) :
    HasDerivAt (diagSum f w c) (diagSum f (w + 1) (diagDerivCoeff w c) r) r := by
  have hr0 := (hUpos r hr).ne'
  have hterm : ∀ j ∈ Finset.range (w + 1), HasDerivAt
      (fun s => (c j : ℝ) * iteratedDeriv (w - j) f s / s ^ j)
      ((c j : ℝ) * iteratedDeriv (w + 1 - j) f r / r ^ j -
        (j : ℝ) * (c j : ℝ) * iteratedDeriv (w - j) f r / r ^ (j + 1)) r := fun j hj => by
    have hj : j ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h := ((hasDerivAt_iteratedDeriv hU hf (w - j) hr).const_mul (c j : ℝ)).div
      (hasDerivAt_pow j r) (pow_ne_zero j hr0)
    refine h.congr_deriv ?_
    rw [show w - j + 1 = w + 1 - j by omega]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  have hsum := HasDerivAt.fun_sum hterm
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [diagSum]
  · rw [Finset.sum_sub_distrib, diagSum]
    have e₁ : ∑ j ∈ Finset.range (w + 1), (c j : ℝ) * iteratedDeriv (w + 1 - j) f r / r ^ j =
        ∑ j ∈ Finset.range (w + 2), ((if j ≤ w then c j else 0 : ℤ) : ℝ) *
          iteratedDeriv (w + 1 - j) f r / r ^ j := by
      rw [Finset.sum_range_succ _ (w + 1)]
      simp only [show ¬ (w + 1 ≤ w) from by omega, ite_false, Int.cast_zero, zero_mul,
        zero_div, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left_iff.2 fun h => absurd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) h]
    have e₂ := sum_shift w (fun j => (j : ℝ) * (c j : ℝ)) (fun j => iteratedDeriv (w - j) f r) r
    simp only [mul_div_assoc] at e₁ e₂ ⊢
    rw [e₁, e₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [diagDerivCoeff]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Int.cast_sub, Int.cast_mul,
        Int.cast_one, Nat.cast_add, Nat.cast_one]
      rw [show w - j = w + 1 - (j + 1) by omega]
      push_cast
      ring

/-- **[PS12, p. 7]: the closed form of the coefficients.** On an open `U ⊆ (0, ∞)`, for `f`
smooth on `U` and `h₀ = f`, `hₙ₊₁ = −hₙ″ − (a/r) hₙ′` (the recurrence of `A_{2,2n}` and of
`A_{2,2n+1}`, `a = 2k + m + 1`): `hₙ = ∑_{j=1}^{2n} c_{n,j} f^{(2n−j+1)}/r^{j−1}` for `n ≥ 1`,
`c_{n,j} = vekuaSeriesCoeff a n j ∈ ℤ`. -/
theorem eqOn_vekuaSeriesCoeff_sum (a : ℤ) (hU : IsOpen U) (hUpos : ∀ r ∈ U, 0 < r)
    (hf : ContDiffOn ℝ ∞ f U) {h : ℕ → ℝ → ℝ} (h₀ : EqOn (h 0) f U)
    (hrec : ∀ n, ∀ r ∈ U, h (n + 1) r = -deriv (deriv (h n)) r - a / r * deriv (h n) r)
    {n : ℕ} (hn : 1 ≤ n) :
    EqOn (h n) (fun r => ∑ j ∈ Finset.Icc 1 (2 * n),
      (vekuaSeriesCoeff a n j : ℝ) * iteratedDeriv (2 * n - j + 1) f r / r ^ (j - 1)) U := by
  -- the closed form with the index from `0`
  have key : ∀ n, EqOn (h n) (diagSum f (2 * n) (vekuaDiagCoeff a n)) U := by
    intro n
    induction n with
    | zero =>
      intro r hr
      simp [diagSum, vekuaDiagCoeff, h₀ hr]
    | succ n ih =>
      intro r hr
      have hr0 := (hUpos r hr).ne'
      have e1 : deriv (h n) =ᶠ[𝓝 r] diagSum f (2 * n + 1) (diagDerivCoeff (2 * n)
          (vekuaDiagCoeff a n)) := by
        filter_upwards [hU.mem_nhds hr] with s hs
        rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hs)).deriv_eq,
          (hasDerivAt_diagSum hU hUpos hf _ _ hs).deriv]
      have d1 := (hasDerivAt_diagSum hU hUpos hf (2 * n) (vekuaDiagCoeff a n) hr).deriv
      have d2 := (hasDerivAt_diagSum hU hUpos hf (2 * n + 1)
        (diagDerivCoeff (2 * n) (vekuaDiagCoeff a n)) hr).deriv
      rw [hrec n r hr, e1.deriv_eq, d2, (ih.eventuallyEq_of_mem (hU.mem_nhds hr)).deriv_eq, d1]
      have hs := sum_shift (2 * n + 1)
        (fun j => (a : ℝ) * (diagDerivCoeff (2 * n) (vekuaDiagCoeff a n) j : ℝ))
        (fun j => iteratedDeriv (2 * n + 1 - j) f r) r
      simp only [diagSum, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.mul_sum] at hs ⊢
      have hs' : ∑ j ∈ Finset.range (2 * n + 1 + 1), (a : ℝ) / r *
          ((diagDerivCoeff (2 * n) (vekuaDiagCoeff a n) j : ℝ) *
            iteratedDeriv (2 * n + 1 - j) f r / r ^ j) =
          ∑ j ∈ Finset.range (2 * n + 1 + 1), (a : ℝ) *
            (diagDerivCoeff (2 * n) (vekuaDiagCoeff a n) j : ℝ) *
              iteratedDeriv (2 * n + 1 - j) f r / r ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ => by field_simp; ring
      rw [hs', hs, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [vekuaDiagCoeff]
      rcases j with _ | j
      · simp
      · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Int.cast_sub, Int.cast_neg,
          Int.cast_mul]
        rw [show 2 * n + 1 - j = 2 * n + 1 + 1 - (j + 1) by omega]
        ring
  -- the top coefficient vanishes for `n ≥ 1`
  have step : ∀ n, vekuaDiagCoeff a (n + 1) (2 * n + 2) =
      2 * n * (a - 2 * n - 1) * vekuaDiagCoeff a n (2 * n) := fun n => by
    simp only [vekuaDiagCoeff, diagDerivCoeff, show ¬ (2 * n + 2 ≤ 2 * n + 1) from by omega,
      show ¬ (2 * n + 1 ≤ 2 * n) from by omega, show 2 * n + 2 - 1 = 2 * n + 1 from by omega,
      show 2 * n + 1 - 1 = 2 * n from by omega, show 2 * n + 2 ≠ 0 from by omega,
      show 2 * n + 1 ≠ 0 from by omega, ite_false]
    push_cast
    ring
  have top : ∀ n, vekuaDiagCoeff a (n + 1) (2 * (n + 1)) = 0 := by
    intro n
    induction n with
    | zero => rw [show 2 * (0 + 1) = 2 * 0 + 2 by ring, step]; simp
    | succ n ih => rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by ring, step, ih, mul_zero]
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  intro r hr
  rw [key (n + 1) hr, diagSum, Finset.sum_range_succ, top n, Int.cast_zero, zero_mul, zero_div,
    add_zero, ← Finset.Ico_add_one_right_eq_Icc]
  dsimp only
  rw [Finset.sum_Ico_eq_sum_range,
    show 2 * (n + 1) + 1 - 1 = 2 * (n + 1) by omega]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp only [vekuaSeriesCoeff, show 1 + i - 1 = i by omega,
    show 2 * (n + 1) - (1 + i) + 1 = 2 * (n + 1) - i by omega]

/-- **[PS12, p. 7]: the closed form, with integers `c_{n,j}` independent of the solution.** There
are `c_{n,j} ∈ ℤ` such that for every open `U ⊆ (0, ∞)` and every sequence `A_{2,n}` with
`A_{2,0}`, `A_{2,1}` smooth on `U` and `A_{2,n+1} = −A_{2,n−1}″ − ((2k + m + 1)/r) A_{2,n−1}′`
(`n ≥ 1`), `A_{2,2n} = ∑_{j=1}^{2n} c_{n,j} A_{2,0}^{(2n−j+1)}/r^{j−1}` and
`A_{2,2n+1} = ∑_{j=1}^{2n} c_{n,j} A_{2,1}^{(2n−j+1)}/r^{j−1}` on `U`, `n ≥ 1`. -/
theorem exists_vekuaSeriesCoeff (k m : ℕ) : ∃ c : ℕ → ℕ → ℤ, ∀ (U : Set ℝ), IsOpen U →
    (∀ r ∈ U, 0 < r) → ∀ A₂ : ℕ → ℝ → ℝ, ContDiffOn ℝ ∞ (A₂ 0) U → ContDiffOn ℝ ∞ (A₂ 1) U →
    (∀ n, 1 ≤ n → ∀ r ∈ U, A₂ (n + 1) r = -deriv (deriv (A₂ (n - 1))) r -
      (2 * k + m + 1 : ℝ) / r * deriv (A₂ (n - 1)) r) →
    ∀ n, 1 ≤ n → ∀ r ∈ U,
      A₂ (2 * n) r = ∑ j ∈ Finset.Icc 1 (2 * n),
        (c n j : ℝ) * iteratedDeriv (2 * n - j + 1) (A₂ 0) r / r ^ (j - 1) ∧
      A₂ (2 * n + 1) r = ∑ j ∈ Finset.Icc 1 (2 * n),
        (c n j : ℝ) * iteratedDeriv (2 * n - j + 1) (A₂ 1) r / r ^ (j - 1) := by
  refine ⟨vekuaSeriesCoeff (2 * k + m + 1), fun U hU hUpos A₂ h₀ h₁ hrec n hn r hr => ⟨?_, ?_⟩⟩
  · refine eqOn_vekuaSeriesCoeff_sum (2 * k + m + 1) hU hUpos h₀ (h := fun n => A₂ (2 * n))
      (fun _ _ => rfl) (fun n s hs => ?_) hn hr
    have e := hrec (2 * n + 1) (by omega) s hs
    simp only [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, Nat.add_sub_cancel] at e
    rw [e]
    push_cast
    ring
  · refine eqOn_vekuaSeriesCoeff_sum (2 * k + m + 1) hU hUpos h₁ (h := fun n => A₂ (2 * n + 1))
      (fun _ _ => rfl) (fun n s hs => ?_) hn hr
    have e := hrec (2 * n + 2) (by omega) s hs
    simp only [show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring,
      show 2 * n + 2 - 1 = 2 * n + 1 by omega] at e
    rw [e]
    push_cast
    ring

end ClosedForm
end ClassicalAnalysis

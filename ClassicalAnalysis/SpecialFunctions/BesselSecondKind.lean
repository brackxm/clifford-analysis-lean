/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.CylinderVekua
public import ClassicalAnalysis.SpecialFunctions.PlaneWaveConstantsEntire

/-!
# Bessel functions of every real order and the second kind of non-integer order

Clifford-free. `ClassicalAnalysis/SpecialFunctions/NormalizedBessel.lean` and
`BesselFunction.lean` treat `Λ_ν`, `J_ν` for `ν > −1`. Here every real order:

* `summable_abs_normalizedBesselCoeff_of_real` — the series of `Λ_ν` converges absolutely for
  every `ν` (its tail is that of `Λ_{ν+N}`, `ν + N > −1`); `hasDerivAt_tsum_of_succ_mul`,
  `hasDerivAt_normalizedBessel_of_real` — `Λ_ν′ = −Λ_{ν+1}/4`; `normalizedBessel_zero_of_real` —
  `Λ_ν(0) = 1/Γ(ν + 1)`; `normalizedBessel_recurrence_of_real` —
  `(ν + 1)Λ_{ν+1} − (u/4)Λ_{ν+2} = Λ_ν`, through `1/Γ(x) = x/Γ(x + 1)` at every real `x`
  (`inv_Gamma_eq_mul_inv_Gamma_add_one` of `PlaneWaveConstantsEntire.lean`);
* `isCylinderAt_besselJ_of_real` — `J_α` satisfies the recurrence relations of [PS12, p. 3] at
  every order;
* `besselYNonInt` — the Bessel function of the second kind of non-integer order,
  `Y_ν = (J_ν cos νπ − J_{−ν})/sin νπ`; `isCylinderAt_besselYNonInt` — its recurrence relations;
* `besselJ_succ_mul_besselJ_neg_add` — **the Wronskian**:
  `J_{ν+1}(t)J_{−ν}(t) + J_ν(t)J_{−ν−1}(t) = 2/(t Γ(ν + 1)Γ(−ν))`
  (`(t/2)(J_{ν+1}J_{−ν} + J_νJ_{−ν−1})` is a `Λ`-expression in `t²` with zero derivative); hence
  `J_{ν+1}Y_ν − J_νY_{ν+1} = 2/(πt)` for non-integer `ν` (`besselJ_succ_mul_besselYNonInt_sub`);
* `exists_eq_of_radialBessel` — **the general solution** of `r a″ + N a′ + r a = 0` on `r > 0`
  is spanned by two solutions with nonvanishing Wronskian (Abel's identity:
  `r^N (y₁y₂′ − y₁′y₂)` is constant).

The integer orders of `Y` are in `ClassicalAnalysis/SpecialFunctions/BesselIntegerOrder.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real

namespace ClassicalAnalysis

/-! ## `Λ_ν` for every real `ν` -/

/-- `∑_j |c_j| |x|^j < ∞` for every real `ν`: past `N` with `ν + N > −1`, `|c^ν_{N+i}| ≤ 4^{−N}|c^{ν+N}_i|`. -/
theorem summable_abs_normalizedBesselCoeff_of_real (ν x : ℝ) :
    Summable fun j : ℕ => |normalizedBesselCoeff ν j| * |x| ^ j := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν - 1)
  have hν : -1 < ν + N := by linarith
  refine (summable_nat_add_iff N).1 ?_
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((summable_abs_normalizedBesselCoeff hν x).mul_left ((1 / 4) ^ N * |x| ^ N))
  have hG := gamma_add_pos hν i
  have hf : (0 : ℝ) < i.factorial := by positivity
  have hfle : (i.factorial : ℝ) ≤ (i + N).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right i N)
  have e : Gamma (((i + N : ℕ) : ℝ) + ν + 1) = Gamma ((i : ℝ) + (ν + N) + 1) := by
    congr 1; push_cast; ring
  simp only [normalizedBesselCoeff, e, abs_div, abs_pow, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hG, Nat.abs_cast, pow_add]
  rw [show (1 / 4 : ℝ) ^ N * |x| ^ N * ((1 / 4) ^ i / (i.factorial * Gamma (i + (ν + N) + 1)) *
      |x| ^ i) = (1 / 4) ^ i * (1 / 4) ^ N / (i.factorial * Gamma (i + (ν + N) + 1)) *
      (|x| ^ i * |x| ^ N) by ring]
  gcongr

theorem summable_normalizedBessel_of_real (ν u : ℝ) :
    Summable fun j : ℕ => normalizedBesselCoeff ν j * u ^ j :=
  (summable_abs_normalizedBesselCoeff_of_real ν u).of_norm_bounded fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

theorem hasSum_normalizedBessel_of_real (ν u : ℝ) :
    HasSum (fun j : ℕ => normalizedBesselCoeff ν j * u ^ j) (normalizedBessel ν u) :=
  (summable_normalizedBessel_of_real ν u).hasSum

/-- `Λ_ν(0) = 1/Γ(ν + 1)` for every `ν`. -/
theorem normalizedBessel_zero_of_real (ν : ℝ) : normalizedBessel ν 0 = (Gamma (ν + 1))⁻¹ := by
  have h := hasSum_normalizedBessel_of_real ν 0
  have h' : HasSum (fun j : ℕ => normalizedBesselCoeff ν j * (0 : ℝ) ^ j)
      (normalizedBesselCoeff ν 0) := by
    convert hasSum_ite_eq 0 (normalizedBesselCoeff ν 0) using 1
    funext j
    rcases j with _ | j <;> simp
  rw [h.unique h', normalizedBesselCoeff_zero]

/-- `(j + 1) c^ν_{j+1} = −c^{ν+1}_j / 4` for every `ν`. -/
theorem succ_mul_normalizedBesselCoeff_succ' (ν : ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * normalizedBesselCoeff ν (j + 1) =
      -(normalizedBesselCoeff (ν + 1) j / 4) := by
  have hf : (0 : ℝ) < j.factorial := by positivity
  simp only [normalizedBesselCoeff]
  rw [show ((j + 1 : ℕ) : ℝ) + ν + 1 = (j : ℝ) + (ν + 1) + 1 by push_cast; ring,
    Nat.factorial_succ]
  rcases eq_or_ne (Gamma ((j : ℝ) + (ν + 1) + 1)) 0 with hG | hG
  · simp [hG]
  · push_cast
    field_simp
    ring

/-- **Termwise differentiation of `∑ⱼ aⱼ(ν) sʲ`** for coefficients with `∑ |aⱼ(ν)| Rʲ < ∞` and
`(j + 1) a_{j+1}(ν) = −aⱼ(ν + 1)/4`: the derivative in `s` is `−∑ⱼ aⱼ(ν + 1) sʲ / 4`. -/
theorem hasDerivAt_tsum_of_succ_mul {a : ℝ → ℕ → ℝ}
    (ha : ∀ ν R : ℝ, Summable fun j : ℕ => |a ν j| * |R| ^ j)
    (hrel : ∀ (ν : ℝ) (j : ℕ), ((j + 1 : ℕ) : ℝ) * a ν (j + 1) = -(a (ν + 1) j / 4))
    (ν u : ℝ) :
    HasDerivAt (fun s => ∑' j : ℕ, a ν j * s ^ j) (-((∑' j : ℕ, a (ν + 1) j * u ^ j) / 4)) u := by
  have hsm : ∀ ν R : ℝ, Summable fun j : ℕ => a ν j * R ^ j := fun ν R =>
    (ha ν R).of_norm_bounded fun j => by rw [Real.norm_eq_abs, abs_mul, abs_pow]
  set R := |u| + 1 with hR
  have hR0 : 0 < R := by positivity
  set g : ℕ → ℝ → ℝ := fun j y => a ν j * y ^ j with hg
  set g' : ℕ → ℝ → ℝ := fun j y => a ν j * (j * y ^ (j - 1)) with hg'
  have hd : ∀ j y, y ∈ Ioo (-R) R → HasDerivAt (g j) (g' j y) y := fun j y _ => by
    simpa [g, g'] using (hasDerivAt_pow j y).const_mul (a ν j)
  have hb : ∀ j y, y ∈ Ioo (-R) R →
      ‖g' j y‖ ≤ |a ν j| * |2 * R| ^ j / R := fun j y hy => by
    have hy' : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, le_div_iff₀ hR0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases j with _ | j
    · simp
    · rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * R), mul_pow, Nat.add_sub_cancel, pow_succ R j]
      have h2 : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self).le
      calc ((j + 1 : ℕ) : ℝ) * |y| ^ j * R ≤ 2 ^ (j + 1) * R ^ j * R := by gcongr
        _ = 2 ^ (j + 1) * (R ^ j * R) := by ring
  have hsum : Summable fun j : ℕ => |a ν j| * |2 * R| ^ j / R :=
    (ha ν (2 * R)).div_const R
  have hu : u ∈ Ioo (-R) R := ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
  have h := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo hd hb hu
    (hsm ν u) hu
  have hval : HasSum (fun j => g' j u) (-((∑' j : ℕ, a (ν + 1) j * u ^ j) / 4)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, g', CharP.cast_eq_zero, zero_mul, mul_zero,
      sub_zero]
    have h1 := (((hsm (ν + 1) u).hasSum).div_const 4).neg
    refine h1.congr_fun fun j => ?_
    simp only [Nat.add_sub_cancel]
    rw [← mul_assoc, mul_comm (a ν (j + 1)),
      hrel ν j]
    ring
  rw [hval.tsum_eq] at h
  exact h

/-- **`Λ_ν′ = −Λ_{ν+1}/4`** for every `ν`. -/
theorem hasDerivAt_normalizedBessel_of_real (ν u : ℝ) :
    HasDerivAt (normalizedBessel ν) (-(normalizedBessel (ν + 1) u / 4)) u :=
  hasDerivAt_tsum_of_succ_mul summable_abs_normalizedBesselCoeff_of_real
    succ_mul_normalizedBesselCoeff_succ' ν u

/-- `c^ν_j = (−1/4)ʲ (j!)⁻¹ Γ(j + ν + 1)⁻¹`. -/
theorem normalizedBesselCoeff_eq (ν : ℝ) (j : ℕ) :
    normalizedBesselCoeff ν j = (-(1 / 4 : ℝ)) ^ j * ((j.factorial : ℝ))⁻¹ *
      (Gamma (j + ν + 1))⁻¹ := by
  rw [normalizedBesselCoeff, div_eq_mul_inv, mul_inv, mul_assoc]

/-- **The three-term recurrence** `(ν + 1)Λ_{ν+1}(u) − (u/4)Λ_{ν+2}(u) = Λ_ν(u)` for every `ν`. -/
theorem normalizedBessel_recurrence_of_real (ν u : ℝ) :
    (ν + 1) * normalizedBessel (ν + 1) u - u / 4 * normalizedBessel (ν + 2) u =
      normalizedBessel ν u := by
  have hA := (hasSum_nat_add_iff' 1).2 (hasSum_normalizedBessel_of_real ν u)
  have hB := (hasSum_nat_add_iff' 1).2 (hasSum_normalizedBessel_of_real (ν + 1) u)
  have hC := (hasSum_normalizedBessel_of_real (ν + 2) u).mul_left (u / 4)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hA hB
  have hD := (hB.mul_left (ν + 1)).sub hC
  have hterm : ∀ j : ℕ, (ν + 1) * (normalizedBesselCoeff (ν + 1) (j + 1) * u ^ (j + 1)) -
      u / 4 * (normalizedBesselCoeff (ν + 2) j * u ^ j) =
        normalizedBesselCoeff ν (j + 1) * u ^ (j + 1) := fun j => by
    have e1 : (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1))⁻¹ =
        ((j : ℝ) + ν + 2) * (Gamma (((j + 1 : ℕ) : ℝ) + (ν + 1) + 1))⁻¹ := by
      rw [inv_Gamma_eq_mul_inv_Gamma_add_one]; push_cast; ring_nf
    have e3 : (Gamma ((j : ℝ) + (ν + 2) + 1))⁻¹ = (Gamma (((j + 1 : ℕ) : ℝ) + (ν + 1) + 1))⁻¹ := by
      congr 2; push_cast; ring
    have hf : (0 : ℝ) < j.factorial := by positivity
    simp only [normalizedBesselCoeff_eq]
    rw [e1, e3, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  simp only [hterm] at hD
  have hcoef : (ν + 1) * normalizedBesselCoeff (ν + 1) 0 = normalizedBesselCoeff ν 0 := by
    rw [normalizedBesselCoeff_zero, normalizedBesselCoeff_zero, inv_Gamma_eq_mul_inv_Gamma_add_one (ν + 1)]
  have := hD.unique hA
  linarith

/-! ## `J_α` for every order -/

/-- **`J_ν′ = −J_{ν+1} + (ν/z) J_ν`** for every `ν`, `z > 0`. -/
theorem hasDerivAt_besselJ_succ_of_real (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselJ ν) (-besselJ (ν + 1) z + ν / z * besselJ ν z) z := by
  have h1 := ((hasDerivAt_id z).div_const 2).rpow_const (p := ν) (Or.inl (by simp [hz.ne']))
  have h2 := (hasDerivAt_normalizedBessel_of_real ν (z ^ 2)).comp z (hasDerivAt_pow 2 z)
  have hw : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
  have hd : HasDerivAt (besselJ ν) _ z := (h1.mul h2).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [besselJ_eq_rpow_mul_normalizedBessel ν hy]; rfl)
  refine hd.congr_deriv ?_
  simp only [id, Function.comp_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  rw [besselJ_eq_rpow_mul_normalizedBessel _ hz, besselJ_eq_rpow_mul_normalizedBessel _ hz,
    Real.rpow_add_one (by positivity), hw]
  field_simp
  ring

/-- `J_{ν−1} + J_{ν+1} = (2ν/z) J_ν` for every `ν`, `z > 0`. -/
theorem besselJ_add_recurrence_of_real (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    besselJ (ν - 1) z + besselJ (ν + 1) z = 2 * ν / z * besselJ ν z := by
  have hr := normalizedBessel_recurrence_of_real (ν - 1) (z ^ 2)
  rw [show ν - 1 + 1 = ν by ring, show ν - 1 + 2 = ν + 1 by ring] at hr
  rw [besselJ_eq_rpow_mul_normalizedBessel _ hz, besselJ_eq_rpow_mul_normalizedBessel _ hz,
    besselJ_eq_rpow_mul_normalizedBessel _ hz]
  have hz2 : (0 : ℝ) < z / 2 := by positivity
  have e1 : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
    rw [← Real.rpow_add_one hz2.ne', sub_add_cancel]
  have e2 : (z / 2) ^ (ν + 1) = (z / 2) ^ (ν - 1) * (z / 2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hz2]; congr 1; push_cast; ring
  rw [e1, e2, ← hr]
  field_simp
  ring

/-- **`J_α` satisfies the recurrence relations** for every real `α`. -/
theorem isCylinderAt_besselJ_of_real (α : ℝ) : IsCylinderAt besselJ α := fun t ht => by
  have hr := besselJ_add_recurrence_of_real α ht
  refine ⟨hr.symm, (hasDerivAt_besselJ_succ_of_real α ht).congr_deriv ?_⟩
  linear_combination (-1 / 2 : ℝ) * hr

/-! ## The Bessel function of the second kind, non-integer order -/

/-- **The Bessel function of the second kind** `Y_ν = (J_ν cos νπ − J_{−ν})/sin νπ`, for
non-integer `ν` (at integer `ν`, `Y_ν` is a limit and this formula, with `sin νπ = 0`, is not it). -/
def besselYNonInt (ν t : ℝ) : ℝ :=
  (besselJ ν t * Real.cos (ν * π) - besselJ (-ν) t) / Real.sin (ν * π)

/-- **`Y_α` satisfies the recurrence relations** for every non-integer `α`. -/
theorem isCylinderAt_besselYNonInt {α : ℝ} (hα : ∀ n : ℤ, α ≠ n) :
    IsCylinderAt besselYNonInt α := fun t ht => by
  obtain ⟨j1, j2⟩ := isCylinderAt_besselJ_of_real α t ht
  obtain ⟨k1, k2⟩ := isCylinderAt_besselJ_of_real (-α) t ht
  have hs : Real.sin (α * π) ≠ 0 := by
    rw [Real.sin_ne_zero_iff]
    intro n hn
    exact hα n (by field_simp at hn; linarith [hn])
  have cm : Real.cos ((α - 1) * π) = -Real.cos (α * π) := by
    rw [sub_mul, one_mul, Real.cos_sub_pi]
  have cp : Real.cos ((α + 1) * π) = -Real.cos (α * π) := by
    rw [add_mul, one_mul, Real.cos_add_pi]
  have sm : Real.sin ((α - 1) * π) = -Real.sin (α * π) := by
    rw [sub_mul, one_mul, Real.sin_sub_pi]
  have sp : Real.sin ((α + 1) * π) = -Real.sin (α * π) := by
    rw [add_mul, one_mul, Real.sin_add_pi]
  simp only [besselYNonInt, cm, cp, sm, sp, show -(α - 1) = -α + 1 by ring,
    show -(α + 1) = -α - 1 by ring]
  have num : 2 * α / t * (besselJ α t * Real.cos (α * π) - besselJ (-α) t) =
      (besselJ (α - 1) t * Real.cos (α * π) + besselJ (-α + 1) t) +
        (besselJ (α + 1) t * Real.cos (α * π) + besselJ (-α - 1) t) := by
    linear_combination Real.cos (α * π) * j1 + k1
  constructor
  · rw [div_neg, div_neg, mul_div_assoc', num]
    ring
  · have h := ((j2.mul_const (Real.cos (α * π))).sub k2).div_const (Real.sin (α * π))
    refine h.congr_deriv ?_
    field_simp
    ring

/-! ## The Wronskian -/

/-- `(t/2)(J_{ν+1}J_{−ν} + J_νJ_{−ν−1})` as a function of `s = t²`. -/
private def besselWronskianΛ (ν s : ℝ) : ℝ :=
  s / 4 * normalizedBessel (ν + 1) s * normalizedBessel (-ν) s +
    normalizedBessel ν s * normalizedBessel (-ν - 1) s

/-- It is constant, equal to `1/(Γ(ν + 1)Γ(−ν))`. -/
private theorem besselWronskianΛ_eq (ν s : ℝ) :
    besselWronskianΛ ν s = (Gamma (ν + 1))⁻¹ * (Gamma (-ν))⁻¹ := by
  have hd : ∀ x, HasDerivAt (besselWronskianΛ ν)
      (1 / 4 * normalizedBessel (ν + 1) x * normalizedBessel (-ν) x +
        x / 4 * (-(normalizedBessel (ν + 1 + 1) x / 4)) * normalizedBessel (-ν) x +
        x / 4 * normalizedBessel (ν + 1) x * (-(normalizedBessel (-ν + 1) x / 4)) +
        (-(normalizedBessel (ν + 1) x / 4)) * normalizedBessel (-ν - 1) x +
        normalizedBessel ν x * (-(normalizedBessel (-ν - 1 + 1) x / 4))) x := fun x => by
    have := ((((hasDerivAt_id x).div_const 4).mul (hasDerivAt_normalizedBessel_of_real (ν + 1) x)).mul
      (hasDerivAt_normalizedBessel_of_real (-ν) x)).add
      ((hasDerivAt_normalizedBessel_of_real ν x).mul
        (hasDerivAt_normalizedBessel_of_real (-ν - 1) x))
    have e : besselWronskianΛ ν = (fun x => id x / 4) * normalizedBessel (ν + 1) *
        normalizedBessel (-ν) + normalizedBessel ν * normalizedBessel (-ν - 1) := by
      funext y; simp [besselWronskianΛ]
    rw [e]
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply, id]
    ring
  have hconst : ∀ x y, besselWronskianΛ ν x = besselWronskianΛ ν y :=
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]
      have ra := normalizedBessel_recurrence_of_real ν x
      have rb := normalizedBessel_recurrence_of_real (-ν - 1) x
      rw [show ν + 1 + 1 = ν + 2 by ring, show -ν + 1 = -ν - 1 + 2 by ring,
        show -ν - 1 + 1 = -ν by ring]
      rw [show -ν - 1 + 1 = -ν by ring] at rb
      linear_combination (1 / 4 : ℝ) * normalizedBessel (-ν) x * ra +
        (1 / 4 : ℝ) * normalizedBessel (ν + 1) x * rb
  rw [hconst s 0, besselWronskianΛ, normalizedBessel_zero_of_real, normalizedBessel_zero_of_real,
    normalizedBessel_zero_of_real, normalizedBessel_zero_of_real]
  simp only [zero_div, zero_mul, zero_add, show -ν - 1 + 1 = -ν by ring]

/-- **The Wronskian** `J_{ν+1}(t)J_{−ν}(t) + J_ν(t)J_{−ν−1}(t) = 2/(t Γ(ν + 1)Γ(−ν))` for every
`ν`, `t > 0`. -/
theorem besselJ_succ_mul_besselJ_neg_add (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    besselJ (ν + 1) t * besselJ (-ν) t + besselJ ν t * besselJ (-ν - 1) t =
      2 / t * ((Gamma (ν + 1))⁻¹ * (Gamma (-ν))⁻¹) := by
  rw [← besselWronskianΛ_eq ν (t ^ 2), besselWronskianΛ]
  rw [besselJ_eq_rpow_mul_normalizedBessel _ ht, besselJ_eq_rpow_mul_normalizedBessel _ ht,
    besselJ_eq_rpow_mul_normalizedBessel _ ht, besselJ_eq_rpow_mul_normalizedBessel _ ht]
  have ht2 : (0 : ℝ) < t / 2 := by positivity
  have e1 : (t / 2) ^ (ν + 1) * (t / 2) ^ (-ν) = t / 2 := by
    rw [← Real.rpow_add ht2, show ν + 1 + -ν = 1 by ring, Real.rpow_one]
  have e2 : (t / 2) ^ ν * (t / 2) ^ (-ν - 1) = 2 / t := by
    rw [← Real.rpow_add ht2, show ν + (-ν - 1) = -1 by ring, Real.rpow_neg_one]
    field_simp
  have : (t / 2) ^ (ν + 1) * normalizedBessel (ν + 1) (t ^ 2) *
      ((t / 2) ^ (-ν) * normalizedBessel (-ν) (t ^ 2)) +
      (t / 2) ^ ν * normalizedBessel ν (t ^ 2) * ((t / 2) ^ (-ν - 1) *
        normalizedBessel (-ν - 1) (t ^ 2)) =
      ((t / 2) ^ (ν + 1) * (t / 2) ^ (-ν)) * normalizedBessel (ν + 1) (t ^ 2) *
        normalizedBessel (-ν) (t ^ 2) + ((t / 2) ^ ν * (t / 2) ^ (-ν - 1)) *
        normalizedBessel ν (t ^ 2) * normalizedBessel (-ν - 1) (t ^ 2) := by ring
  rw [this, e1, e2]
  field_simp
  ring

/-- **`J_{ν+1}Y_ν − J_νY_{ν+1} = 2/(πt)`** for non-integer `ν`, `t > 0`. -/
theorem besselJ_succ_mul_besselYNonInt_sub {ν : ℝ} (hν : ∀ n : ℤ, ν ≠ n) {t : ℝ}
    (ht : 0 < t) :
    besselJ (ν + 1) t * besselYNonInt ν t - besselJ ν t * besselYNonInt (ν + 1) t = 2 / (π * t) := by
  have hs : Real.sin (ν * π) ≠ 0 := by
    rw [Real.sin_ne_zero_iff]
    intro n hn
    exact hν n (by field_simp at hn; linarith [hn])
  have hW := besselJ_succ_mul_besselJ_neg_add ν ht
  have cp : Real.cos ((ν + 1) * π) = -Real.cos (ν * π) := by rw [add_mul, one_mul, Real.cos_add_pi]
  have sp : Real.sin ((ν + 1) * π) = -Real.sin (ν * π) := by rw [add_mul, one_mul, Real.sin_add_pi]
  have hrefl : (Gamma (ν + 1))⁻¹ * (Gamma (-ν))⁻¹ = -Real.sin (ν * π) / π := by
    have h := Real.Gamma_mul_Gamma_one_sub (-ν)
    rw [show (1 : ℝ) - -ν = ν + 1 by ring, show π * -ν = -(ν * π) by ring, Real.sin_neg] at h
    rw [← mul_inv, mul_comm, h]
    field_simp
  have key : besselJ (ν + 1) t * besselYNonInt ν t - besselJ ν t * besselYNonInt (ν + 1) t =
      -(2 / t * ((Gamma (ν + 1))⁻¹ * (Gamma (-ν))⁻¹)) / Real.sin (ν * π) := by
    rw [← hW]
    simp only [besselYNonInt, cp, sp, show -(ν + 1) = -ν - 1 by ring]
    field_simp
    ring
  rw [key, hrefl]
  field_simp

/-! ## The general solution -/

/-- Abel's identity: `r^N (u v′ − u′ v)` is constant on `r > 0` for two solutions of
`r y″ + N y′ + r y = 0`. -/
private theorem abel_const {N : ℝ} {u u' u'' v v' v'' : ℝ → ℝ}
    (hu : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u (u' r) r) (hu' : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u' (u'' r) r)
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v (v' r) r) (hv' : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v' (v'' r) r)
    (eu : ∀ r ∈ Ioi (0 : ℝ), r * u'' r + N * u' r + r * u r = 0)
    (ev : ∀ r ∈ Ioi (0 : ℝ), r * v'' r + N * v' r + r * v r = 0) {r : ℝ} (hr : 0 < r) :
    r ^ N * (u r * v' r - u' r * v r) = 1 ^ N * (u 1 * v' 1 - u' 1 * v 1) := by
  set φ : ℝ → ℝ := fun r => r ^ N * (u r * v' r - u' r * v r)
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ 0 x := fun x hx => by
    have hx0 : x ≠ 0 := (mem_Ioi.1 hx).ne'
    have h := (Real.hasDerivAt_rpow_const (p := N) (Or.inl hx0)).mul
      (((hu x hx).mul (hv' x hx)).sub ((hu' x hx).mul (hv x hx)))
    refine h.congr_deriv ?_
    have a := eu x hx
    have b := ev x hx
    rw [Real.rpow_sub_one hx0]
    have hv'' : v'' x = -(N * v' x + x * v x) / x := by field_simp; linarith
    have hu'' : u'' x = -(N * u' x + x * u x) / x := by field_simp; linarith
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hv'', hu'']
    field_simp
    ring
  have := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) (mem_Ioi.2 hr) (mem_Ioi.2 one_pos)
  exact this

/-- **The general solution of `r a″ + N a′ + r a = 0` on `r > 0`**: every solution is a combination
of two solutions `y₁`, `y₂` whose Wronskian `y₁y₂′ − y₁′y₂` does not vanish. -/
theorem exists_eq_of_radialBessel {N : ℝ} {y₁ y₂ a : ℝ → ℝ}
    (h₁ : DifferentiableOn ℝ y₁ (Ioi 0)) (h₁' : DifferentiableOn ℝ (deriv y₁) (Ioi 0))
    (h₂ : DifferentiableOn ℝ y₂ (Ioi 0)) (h₂' : DifferentiableOn ℝ (deriv y₂) (Ioi 0))
    (ha : DifferentiableOn ℝ a (Ioi 0)) (ha' : DifferentiableOn ℝ (deriv a) (Ioi 0))
    (e₁ : ∀ r ∈ Ioi (0 : ℝ), r * deriv (deriv y₁) r + N * deriv y₁ r + r * y₁ r = 0)
    (e₂ : ∀ r ∈ Ioi (0 : ℝ), r * deriv (deriv y₂) r + N * deriv y₂ r + r * y₂ r = 0)
    (ea : ∀ r ∈ Ioi (0 : ℝ), r * deriv (deriv a) r + N * deriv a r + r * a r = 0)
    (hW : ∀ r ∈ Ioi (0 : ℝ), y₁ r * deriv y₂ r - deriv y₁ r * y₂ r ≠ 0) :
    ∃ C₁ C₂ : ℝ, ∀ r ∈ Ioi (0 : ℝ), a r = C₁ * y₁ r + C₂ * y₂ r := by
  have D : ∀ {f : ℝ → ℝ}, DifferentiableOn ℝ f (Ioi 0) →
      ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f r) r := fun hf r hr =>
    (hf.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  set W₀ := y₁ 1 * deriv y₂ 1 - deriv y₁ 1 * y₂ 1
  have hW₀ : W₀ ≠ 0 := hW 1 (mem_Ioi.2 one_pos)
  set C₁ := (a 1 * deriv y₂ 1 - deriv a 1 * y₂ 1) / W₀
  set C₂ := (y₁ 1 * deriv a 1 - deriv y₁ 1 * a 1) / W₀
  refine ⟨C₁, C₂, fun r hr => ?_⟩
  set u : ℝ → ℝ := fun r => a r - C₁ * y₁ r - C₂ * y₂ r
  set u' : ℝ → ℝ := fun r => deriv a r - C₁ * deriv y₁ r - C₂ * deriv y₂ r
  set u'' : ℝ → ℝ := fun r =>
    deriv (deriv a) r - C₁ * deriv (deriv y₁) r - C₂ * deriv (deriv y₂) r
  have hu : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u (u' r) r := fun r hr =>
    ((D ha r hr).sub ((D h₁ r hr).const_mul C₁)).sub ((D h₂ r hr).const_mul C₂)
  have hu' : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u' (u'' r) r := fun r hr =>
    ((D ha' r hr).sub ((D h₁' r hr).const_mul C₁)).sub ((D h₂' r hr).const_mul C₂)
  have eu : ∀ r ∈ Ioi (0 : ℝ), r * u'' r + N * u' r + r * u r = 0 := fun r hr => by
    simp only [u, u', u'']
    linear_combination ea r hr - C₁ * e₁ r hr - C₂ * e₂ r hr
  have u1 : u 1 = 0 := by
    simp only [u, C₁, C₂]; field_simp; ring
  have u'1 : u' 1 = 0 := by
    simp only [u', C₁, C₂]; field_simp; ring
  have w1 := abel_const hu hu' (D h₁) (D h₁') eu e₁ hr
  have w2 := abel_const hu hu' (D h₂) (D h₂') eu e₂ hr
  rw [u1, u'1] at w1 w2
  simp only [zero_mul, sub_zero, mul_zero] at w1 w2
  have hrN : r ^ N ≠ 0 := (Real.rpow_pos_of_pos hr N).ne'
  have w1' := (mul_eq_zero.1 w1).resolve_left hrN
  have w2' := (mul_eq_zero.1 w2).resolve_left hrN
  have : u r * (y₁ r * deriv y₂ r - deriv y₁ r * y₂ r) = 0 := by
    linear_combination y₁ r * w2' - y₂ r * w1'
  have hu0 := (mul_eq_zero.1 this).resolve_right (hW r hr)
  simp only [u] at hu0
  linarith

end ClassicalAnalysis

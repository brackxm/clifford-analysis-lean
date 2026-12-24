/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.TwoSidedVekua
public import ClassicalAnalysis.SpecialFunctions.BesselFunction

/-!
# Cylinder functions and the system (6) of two-sided axial monogenic functions

[PS12, pp. 3, 6], Clifford-free. The Bessel functions `J_α`, `Y_α` satisfy the recurrence relations

`(2α/t) Z_α(t) = Z_{α−1}(t) + Z_{α+1}(t)`,  `2 Z_α′(t) = Z_{α−1}(t) − Z_{α+1}(t)`

(`IsCylinderAt Z α`), and so does every linear combination `C₁ J_α + C₂ Y_α`
(`IsCylinderAt.linearCombination`). From them alone:

* `IsCylinderAt.hasDerivAt_rpow_neg_mul` — `(t^{−α} Z_α(t))′ = −t^{−α} Z_{α+1}(t)` [PS12, p. 3];
* `cylinderA₁`, `cylinderA₂`, `cylinderA₃` — with `ν = k + m/2`,
  `a₂ = r^{−ν} Z_ν`, `a₃ = r^{−ν−1} Z_{ν+1}`, `a₁ = ((2k + m) + (−1)^{l+1}(2l − m)) a₂ − r² a₃`;
  `twoSidedBesselSystemOn_cylinder` — they solve the system (6) on `r > 0`, and
  `besselEquation_cylinderA₂` — `a₂` solves `r a₂″ + (2k + m + 1) a₂′ + r a₂ = 0` and
  `neg_one_div_mul_deriv_cylinderA₂` — `a₃ = −a₂′/r` [PS12, p. 6];
* `isCylinderAt_besselJ` — `J_α` satisfies the recurrences for `α > 0`.

Every statement here holds for each family with the two recurrence relations at the orders `ν`,
`ν + 1`, so for `C₁ J + C₂ Y`; `J_α` and `Y_α` at every order are in
`ClassicalAnalysis/SpecialFunctions/BesselSecondKind.lean` and `BesselIntegerOrder.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace ClassicalAnalysis

/-! ## The recurrence relations -/

/-- **The recurrence relations of the cylinder functions at the order `α`** [PS12, p. 3]: for
`t > 0`, `(2α/t) Z_α(t) = Z_{α−1}(t) + Z_{α+1}(t)` and `2 Z_α′(t) = Z_{α−1}(t) − Z_{α+1}(t)`. -/
def IsCylinderAt (Z : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ t, 0 < t → 2 * α / t * Z α t = Z (α - 1) t + Z (α + 1) t ∧
    HasDerivAt (Z α) ((Z (α - 1) t - Z (α + 1) t) / 2) t

variable {Z : ℝ → ℝ → ℝ} {α t : ℝ}

/-- `Z_α′ = (α/t) Z_α − Z_{α+1}`. -/
theorem IsCylinderAt.hasDerivAt_succ (h : IsCylinderAt Z α) (ht : 0 < t) :
    HasDerivAt (Z α) (α / t * Z α t - Z (α + 1) t) t := by
  obtain ⟨h1, h2⟩ := h t ht
  convert h2 using 1
  linear_combination (1 / 2 : ℝ) * h1

/-- `Z_α′ = Z_{α−1} − (α/t) Z_α`. -/
theorem IsCylinderAt.hasDerivAt_pred (h : IsCylinderAt Z α) (ht : 0 < t) :
    HasDerivAt (Z α) (Z (α - 1) t - α / t * Z α t) t := by
  obtain ⟨h1, h2⟩ := h t ht
  convert h2 using 1
  linear_combination (-1 / 2 : ℝ) * h1

/-- **`(t^{−α} Z_α(t))′ = −t^{−α} Z_{α+1}(t)`** [PS12, p. 3]. -/
theorem IsCylinderAt.hasDerivAt_rpow_neg_mul (h : IsCylinderAt Z α) (ht : 0 < t) :
    HasDerivAt (fun s => s ^ (-α) * Z α s) (-(t ^ (-α) * Z (α + 1) t)) t := by
  have := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')).mul (h.hasDerivAt_succ ht)
  convert this using 1
  rw [Real.rpow_sub_one ht.ne']
  field_simp
  ring

/-- The recurrences are linear: `C₁ Z + C₂ W` satisfies them where `Z` and `W` do. -/
theorem IsCylinderAt.linearCombination {W : ℝ → ℝ → ℝ} (hZ : IsCylinderAt Z α)
    (hW : IsCylinderAt W α) (C₁ C₂ : ℝ) :
    IsCylinderAt (fun β s => C₁ * Z β s + C₂ * W β s) α := fun t ht => by
  obtain ⟨z1, z2⟩ := hZ t ht
  obtain ⟨w1, w2⟩ := hW t ht
  refine ⟨by linear_combination C₁ * z1 + C₂ * w1, ?_⟩
  convert (z2.const_mul C₁).add (w2.const_mul C₂) using 1
  ring

/-- **`J_α` satisfies the recurrence relations** for `α > 0`. -/
theorem isCylinderAt_besselJ (hα : 0 < α) : IsCylinderAt besselJ α := fun t ht => by
  have hr := besselJ_sub_recurrence hα ht
  refine ⟨by linear_combination -hr, (hasDerivAt_besselJ hα ht).congr_deriv ?_⟩
  linear_combination (1 / 2 : ℝ) * hr

/-! ## The solution of (6) -/

/-- `a₂(r) = r^{−ν} Z_ν(r)`, `ν = k + m/2` [PS12, p. 6]. -/
def cylinderA₂ (k m : ℕ) (Z : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (-(k + m / 2 : ℝ)) * Z (k + m / 2) r

/-- `a₃(r) = r^{−ν−1} Z_{ν+1}(r)`, `ν = k + m/2` [PS12, p. 6]. -/
def cylinderA₃ (k m : ℕ) (Z : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (-(k + m / 2 : ℝ) - 1) * Z (k + m / 2 + 1) r

/-- `a₁(r) = ((2k + m) + (−1)^{l+1}(2l − m)) a₂(r) − r² a₃(r)` [PS12, p. 6]. -/
def cylinderA₁ (k m l : ℕ) (Z : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) * cylinderA₂ k m Z r -
    r ^ 2 * cylinderA₃ k m Z r

variable {k m l : ℕ}

/-- `a₂′ = −r a₃`. -/
theorem hasDerivAt_cylinderA₂ (hZ : IsCylinderAt Z (k + m / 2)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderA₂ k m Z) (-(r * cylinderA₃ k m Z r)) r := by
  refine (hZ.hasDerivAt_rpow_neg_mul hr).congr_deriv ?_
  simp only [cylinderA₃]
  rw [Real.rpow_sub_one hr.ne']
  field_simp

/-- **[PS12, p. 6]: `a₃ = −a₂′/r`**, so `a₃ = r^{−ν−1} Z_{ν+1}` follows from `a₂ = r^{−ν} Z_ν` and
the last equation of (6). -/
theorem neg_one_div_mul_deriv_cylinderA₂ (hZ : IsCylinderAt Z (k + m / 2)) {r : ℝ} (hr : 0 < r) :
    -(1 / r) * deriv (cylinderA₂ k m Z) r = cylinderA₃ k m Z r := by
  rw [(hasDerivAt_cylinderA₂ hZ hr).deriv]
  field_simp

/-- `a₃′ = (a₂ − (2k + m + 2) a₃)/r`. -/
theorem hasDerivAt_cylinderA₃ (hZ : IsCylinderAt Z (k + m / 2 + 1)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderA₃ k m Z)
      ((cylinderA₂ k m Z r - (2 * k + m + 2 : ℝ) * cylinderA₃ k m Z r) / r) r := by
  have h := (Real.hasDerivAt_rpow_const (p := -(k + m / 2 : ℝ) - 1) (Or.inl hr.ne')).mul
    (hZ.hasDerivAt_pred hr)
  refine h.congr_deriv ?_
  simp only [cylinderA₂, cylinderA₃, show (k : ℝ) + m / 2 + 1 - 1 = k + m / 2 by ring]
  simp only [Real.rpow_sub_one hr.ne']
  field_simp
  ring

/-- `a₁′ = −((2k + m) + (−1)^{l+1}(2l − m)) r a₃ − r a₂ + (2k + m) r a₃`. -/
theorem hasDerivAt_cylinderA₁ (hZ : IsCylinderAt Z (k + m / 2))
    (hZ' : IsCylinderAt Z (k + m / 2 + 1)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderA₁ k m l Z)
      (-(((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) * (r * cylinderA₃ k m Z r)) -
        r * cylinderA₂ k m Z r + (2 * k + m : ℝ) * (r * cylinderA₃ k m Z r)) r := by
  have h := ((hasDerivAt_cylinderA₂ hZ hr).const_mul
    ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ))).sub
    ((hasDerivAt_pow 2 r).mul (hasDerivAt_cylinderA₃ hZ' hr))
  have e : cylinderA₁ k m l Z = (fun y => ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) *
      cylinderA₂ k m Z y) - (fun x => x ^ 2) * cylinderA₃ k m Z := by
    funext y; simp [cylinderA₁]
  rw [e]
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **[PS12, p. 6]: `a₁`, `a₂`, `a₃` solve the system (6)** on `r > 0`, for `Z` with the
recurrence relations at the orders `ν = k + m/2` and `ν + 1`. -/
theorem twoSidedBesselSystemOn_cylinder (hZ : IsCylinderAt Z (k + m / 2))
    (hZ' : IsCylinderAt Z (k + m / 2 + 1)) :
    TwoSidedBesselSystemOn k m l (cylinderA₁ k m l Z) (cylinderA₂ k m Z) (cylinderA₃ k m Z)
      (Ioi 0) where
  eq₁ r hr := by
    rw [(hasDerivAt_cylinderA₂ hZ hr).deriv, cylinderA₁]
    ring
  eq₂ r hr := by
    rw [(hasDerivAt_cylinderA₁ (l := l) hZ hZ' hr).deriv]
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    field_simp
    ring
  eq₃ r hr := by
    rw [(hasDerivAt_cylinderA₃ hZ' hr).deriv]
    field_simp [(mem_Ioi.1 hr).ne']
    ring
  eq₄ r hr := by
    rw [(hasDerivAt_cylinderA₂ hZ hr).deriv]
    field_simp [(mem_Ioi.1 hr).ne']
    ring

/-- **[PS12, p. 6]: `a₂ = r^{−ν} Z_ν` solves `r a₂″ + (2k + m + 1) a₂′ + r a₂ = 0`** on `r > 0`,
`ν = k + m/2`. -/
theorem besselEquation_cylinderA₂ (hZ : IsCylinderAt Z (k + m / 2))
    (hZ' : IsCylinderAt Z (k + m / 2 + 1)) {r : ℝ} (hr : 0 < r) :
    r * deriv (deriv (cylinderA₂ k m Z)) r + (2 * k + m + 1 : ℝ) * deriv (cylinderA₂ k m Z) r +
      r * cylinderA₂ k m Z r = 0 := by
  have hS := twoSidedBesselSystemOn_cylinder (l := 0) hZ hZ'
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (cylinderA₂ k m Z) (-(s * cylinderA₃ k m Z s)) s :=
    fun s hs => hasDerivAt_cylinderA₂ hZ hs
  have hEq : EqOn (deriv (cylinderA₂ k m Z)) (fun s => -(s * cylinderA₃ k m Z s)) (Ioi 0) :=
    fun s hs => (hd s hs).deriv
  refine besselEquation_of_twoSidedBesselSystem isOpen_Ioi (fun s hs => hs) (fun s hs => ?_) hS.eq₃
    hS.eq₄ r hr
  have h := (((hasDerivAt_id s).mul (hasDerivAt_cylinderA₃ hZ' hs)).neg).differentiableAt
  exact (h.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds hs) hEq)).differentiableWithinAt

/-- The derivatives of `a₁`, `a₂`, `a₃` are continuous on `r > 0`: they are `C¹` there. -/
theorem contDiffOn_cylinderA (hZ : IsCylinderAt Z (k + m / 2))
    (hZ' : IsCylinderAt Z (k + m / 2 + 1)) :
    ContDiffOn ℝ 1 (cylinderA₁ k m l Z) (Ioi 0) ∧ ContDiffOn ℝ 1 (cylinderA₂ k m Z) (Ioi 0) ∧
      ContDiffOn ℝ 1 (cylinderA₃ k m Z) (Ioi 0) := by
  have c₂ : ContinuousOn (cylinderA₂ k m Z) (Ioi 0) := fun s hs =>
    (hasDerivAt_cylinderA₂ hZ hs).continuousAt.continuousWithinAt
  have c₃ : ContinuousOn (cylinderA₃ k m Z) (Ioi 0) := fun s hs =>
    (hasDerivAt_cylinderA₃ hZ' hs).continuousAt.continuousWithinAt
  have hid : ContinuousOn (fun s : ℝ => s) (Ioi 0) := continuousOn_id
  have key : ∀ (f f' : ℝ → ℝ), (∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (f' s) s) →
      ContinuousOn f' (Ioi 0) → ContDiffOn ℝ 1 f (Ioi 0) := fun f f' hf hc => by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun s hs => (hf s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (hc.congr fun s hs => (hf s hs).deriv)
  refine ⟨key _ _ (fun s hs => hasDerivAt_cylinderA₁ (l := l) hZ hZ' hs) ?_,
    key _ _ (fun s hs => hasDerivAt_cylinderA₂ hZ hs) ?_,
    key _ _ (fun s hs => hasDerivAt_cylinderA₃ hZ' hs) ?_⟩
  · exact ((continuousOn_const.mul (hid.mul c₃)).neg.sub (hid.mul c₂)).add
      (continuousOn_const.mul (hid.mul c₃))
  · exact (hid.mul c₃).neg
  · exact (c₂.sub (continuousOn_const.mul c₃)).div hid fun s hs => (mem_Ioi.1 hs).ne'

end ClassicalAnalysis

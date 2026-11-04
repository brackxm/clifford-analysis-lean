/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.PolymonogenicQuaternionCauchyIntegral

/-!
# Fueter's formula for homogeneous monogenic functions of a quaternion variable

[Bra76a, §6, p. 14], after Fueter: a smooth `Q : ℝ⁴ → ℍ`, homogeneous of degree `n` and left
monogenic, `DQ = 0`, is

`n! Q(x) = ∑_{s ∈ {1,2,3}ⁿ} z_{s₁}(x) ⋯ z_{sₙ}(x) ∂_{sₙ} ⋯ ∂_{s₁} Q`,  `z_l = x_l − x₀ e_l`

(`factorial_smul_eq_sum_fueterProduct`), the `n`-th derivatives being constants
(`quaternionIterPartial_eq_const`).

## The argument

Euler's identity `∑_α x_α ∂_α Q = n Q` for homogeneous `Q` (`sum_smul_quaternionPartial_eq`), and
`∂₀Q = −∑ e_l ∂_l Q`, give `nQ = ∑_l z_l ∂_l Q`; each `∂_l Q` is again smooth, homogeneous of
degree `n − 1` and monogenic, so induction on `n`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-- The quaternion units `e₁ = i`, `e₂ = j`, `e₃ = k`. -/
def quaternionImagUnit : Fin 3 → ℍ
  | 0 => ⟨0, 1, 0, 0⟩
  | 1 => ⟨0, 0, 1, 0⟩
  | 2 => ⟨0, 0, 0, 1⟩

/-- **Fueter's hypercomplex variables** `z_l = x_l − x₀ e_l`, `l = 1, 2, 3` [Bra76a, §6]. -/
def quaternionZ (l : Fin 3) (x : EuclideanPoint 4) : ℍ :=
  (x l.succ : ℍ) - (x 0 : ℍ) * quaternionImagUnit l

/-- The product `z_{s₁}(x) ⋯ z_{sₙ}(x)`. -/
def fueterProduct {n : ℕ} (s : Fin n → Fin 3) (x : EuclideanPoint 4) : ℍ :=
  (List.ofFn fun i => quaternionZ (s i) x).prod

theorem fueterProduct_cons {n : ℕ} (i : Fin 3) (s : Fin n → Fin 3) (x : EuclideanPoint 4) :
    fueterProduct (Fin.cons i s : Fin (n + 1) → Fin 3) x = quaternionZ i x * fueterProduct s x := by
  simp [fueterProduct, List.ofFn_succ]

/-- The iterated partial derivative `∂_{sₙ} ⋯ ∂_{s₁} Q`, `∂_{s₁}` applied first. -/
def quaternionIterPartial : {n : ℕ} → (Fin n → Fin 4) → (EuclideanPoint 4 → ℍ) →
    EuclideanPoint 4 → ℍ
  | 0, _, Q => Q
  | _ + 1, s, Q => quaternionIterPartial (Fin.tail s) (quaternionPartial (s 0) Q)

/-! ## Homogeneous functions -/

/-- `Q` is homogeneous of degree `n`: `Q(t x) = tⁿ Q(x)`. -/
def QuaternionHomogeneous (n : ℕ) (Q : EuclideanPoint 4 → ℍ) : Prop :=
  ∀ (t : ℝ) x, Q (t • x) = t ^ n • Q x

/-- **Euler's identity** `∑_α x_α ∂_α Q(x) = n Q(x)` for `Q` differentiable and homogeneous of
degree `n`. -/
theorem sum_smul_quaternionPartial_eq {n : ℕ} {Q : EuclideanPoint 4 → ℍ}
    (hQ : Differentiable ℝ Q) (hh : QuaternionHomogeneous n Q) (x : EuclideanPoint 4) :
    ∑ α : Fin 4, x α • quaternionPartial α Q x = (n : ℝ) • Q x := by
  have h1 : HasDerivAt (fun t : ℝ => Q (t • x)) (fderiv ℝ Q x x) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have := (hQ (1 • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hl
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => Q (t • x)) ((n : ℝ) • Q x) 1 := by
    have : (fun t : ℝ => Q (t • x)) = fun t => t ^ n • Q x := funext fun t => hh t x
    rw [this]
    convert (hasDerivAt_pow n (1 : ℝ)).smul_const (Q x) using 1
    simp
  rw [← h1.unique h2]
  have hx : ∑ α : Fin 4, x α • standardBasisVector α = x := by
    funext i
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  calc ∑ α : Fin 4, x α • quaternionPartial α Q x
      = fderiv ℝ Q x (∑ α : Fin 4, x α • standardBasisVector α) := by
        simp only [map_sum, map_smul, quaternionPartial]
    _ = fderiv ℝ Q x x := by rw [hx]

/-- `∂_α` preserves smoothness. -/
theorem contDiff_quaternionPartial {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q) (α : Fin 4) :
    ContDiff ℝ ∞ (quaternionPartial α Q) :=
  (hQ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- **The partials of a homogeneous function of degree `n` are homogeneous of degree `n − 1`.** -/
theorem quaternionHomogeneous_quaternionPartial {n : ℕ} {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q) (α : Fin 4) :
    QuaternionHomogeneous (n - 1) (quaternionPartial α Q) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- degree `0`: `Q` is constant
    subst hn
    have hQc : Q = fun _ => Q 0 := funext fun y => by
      have := hh 0 y; simp only [zero_smul, pow_zero, one_smul] at this; exact this.symm
    have h0 : quaternionPartial α Q = 0 := by
      funext y; rw [hQc]; simp [CliffordAnalysis.quaternionPartial]
    intro t x; simp [h0]
  intro t x
  have hc : Continuous (quaternionPartial α Q) := (contDiff_quaternionPartial hQ α).continuous
  -- for `t ≠ 0`, differentiate `Q(t y) = tⁿ Q(y)` in `y`
  have hne : ∀ t : ℝ, t ≠ 0 →
      quaternionPartial α Q (t • x) = t ^ (n - 1) • quaternionPartial α Q x := by
    intro t ht
    have hd : DifferentiableAt ℝ Q (t • x) := (hQ.differentiable (by simp)) _
    have h1 : HasFDerivAt (fun y => Q (t • y))
        ((fderiv ℝ Q (t • x)).comp (t • ContinuousLinearMap.id ℝ _)) x :=
      hd.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
    have h2 : HasFDerivAt (fun y => Q (t • y)) (t ^ n • fderiv ℝ Q x) x := by
      have : (fun y => Q (t • y)) = fun y => t ^ n • Q y := funext fun y => hh t y
      rw [this]
      exact ((hQ.differentiable (by simp)) x).hasFDerivAt.const_smul (t ^ n)
    have h := congrArg (fun L => L (standardBasisVector α)) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul] at h
    simp only [CliffordAnalysis.quaternionPartial]
    have := congrArg (fun q => t⁻¹ • q) h
    simp only [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
    rw [this, show t⁻¹ * t ^ n = t ^ (n - 1) by
      rw [← Nat.sub_add_cancel hn, pow_succ]; field_simp; simp]
  by_cases ht : t = 0
  · subst ht
    -- by continuity in `t`
    have hdense : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    have hc1 : Continuous fun t : ℝ => quaternionPartial α Q (t • x) := hc.comp (by fun_prop)
    have hc2 : Continuous fun t : ℝ => t ^ (n - 1) • quaternionPartial α Q x := by fun_prop
    exact congrFun (Continuous.ext_on hdense hc1 hc2 fun t ht => hne t ht) 0
  · exact hne t ht

/-- **`D` commutes with `∂_α`** on smooth functions. -/
theorem quaternionDirac_quaternionPartial {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q)
    (α : Fin 4) (x : EuclideanPoint 4) :
    quaternionDirac (quaternionPartial α Q) x = quaternionPartial α (quaternionDirac Q) x := by
  have hd : ∀ b y, DifferentiableAt ℝ (quaternionPartial b Q) y := fun b y =>
    ((contDiff_quaternionPartial hQ b).differentiable (by simp)) y
  have h0 : DifferentiableAt ℝ (fun _ : EuclideanPoint 4 => (0 : ℍ)) x := differentiableAt_const _
  have hD : quaternionDirac Q = fun y => (1 : ℍ) * quaternionPartial 0 Q y +
      ((⟨0, 1, 0, 0⟩ : ℍ) * quaternionPartial 1 Q y + ((⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 Q y +
        ((⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 Q y + 0))) := by
    funext y; simp only [quaternionDirac]; noncomm_ring
  have h3 : DifferentiableAt ℝ (fun y => (⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 Q y + 0) x :=
    ((hd 3 x).const_mul _).add h0
  have h2 : DifferentiableAt ℝ (fun y => (⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 Q y +
      ((⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 Q y + 0)) x := ((hd 2 x).const_mul _).add h3
  have h1 : DifferentiableAt ℝ (fun y => (⟨0, 1, 0, 0⟩ : ℍ) * quaternionPartial 1 Q y +
      ((⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 Q y +
        ((⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 Q y + 0))) x := ((hd 1 x).const_mul _).add h2
  rw [hD, quaternionPartial_const_mul_add (hd 0 x) h1, quaternionPartial_const_mul_add (hd 1 x) h2,
    quaternionPartial_const_mul_add (hd 2 x) h3, quaternionPartial_const_mul_add (hd 3 x) h0]
  have hs := (hQ.contDiffAt (x := x)).isSymmSndFDerivAt (n := ∞) (by simp)
  simp only [quaternionDirac, quaternionPartial_quaternionPartial hQ, hs (standardBasisVector α),
    one_mul]
  rw [show quaternionPartial α (fun _ => (0 : ℍ)) x = 0 by
    simp [CliffordAnalysis.quaternionPartial]]
  simp only [add_zero, add_assoc]

/-! ## Fueter's formula -/

/-- **`n Q = ∑_l z_l ∂_l Q`** for `Q` smooth, homogeneous of degree `n` and left monogenic: Euler's
identity with `∂₀Q = −∑ e_l ∂_l Q`. -/
theorem smul_eq_sum_quaternionZ_mul {n : ℕ} {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q)
    (hh : QuaternionHomogeneous n Q) (hD : ∀ x, quaternionDirac Q x = 0) (x : EuclideanPoint 4) :
    (n : ℝ) • Q x = ∑ l : Fin 3, quaternionZ l x * quaternionPartial l.succ Q x := by
  rw [← sum_smul_quaternionPartial_eq (hQ.differentiable (by simp)) hh x]
  have h0 : quaternionPartial 0 Q x = -(⟨0, 1, 0, 0⟩ * quaternionPartial 1 Q x +
      ⟨0, 0, 1, 0⟩ * quaternionPartial 2 Q x + ⟨0, 0, 0, 1⟩ * quaternionPartial 3 Q x) := by
    have := hD x
    simp only [quaternionDirac] at this
    rw [eq_neg_iff_add_eq_zero, ← this]
    abel
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, quaternionZ, quaternionImagUnit, sub_mul,
    Quaternion.coe_mul_eq_smul, h0]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [smul_mul_assoc]
  module

/-- **Fueter's formula** [Bra76a, §6, p. 14]: for `Q` smooth, homogeneous of degree `n` and left
monogenic, `n! Q(x) = ∑_{s ∈ {1,2,3}ⁿ} z_{s₁}(x) ⋯ z_{sₙ}(x) ∂_{sₙ} ⋯ ∂_{s₁} Q(x)`. -/
theorem factorial_smul_eq_sum_fueterProduct (n : ℕ) {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q) (hD : ∀ x, quaternionDirac Q x = 0)
    (x : EuclideanPoint 4) :
    (n.factorial : ℝ) • Q x =
      ∑ s : Fin n → Fin 3, fueterProduct s x * quaternionIterPartial (Fin.succ ∘ s) Q x := by
  induction n generalizing Q with
  | zero => simp [fueterProduct, quaternionIterPartial]
  | succ n ih =>
    have hPs : ∀ l : Fin 3, ContDiff ℝ ∞ (quaternionPartial l.succ Q) := fun l =>
      contDiff_quaternionPartial hQ _
    have hPh : ∀ l : Fin 3, QuaternionHomogeneous n (quaternionPartial l.succ Q) := fun l => by
      simpa using quaternionHomogeneous_quaternionPartial hQ hh l.succ
    have hPD : ∀ l : Fin 3, ∀ y, quaternionDirac (quaternionPartial l.succ Q) y = 0 := fun l y => by
      rw [quaternionDirac_quaternionPartial hQ]
      have : quaternionDirac Q = fun _ => 0 := funext hD
      rw [this]
      simp [CliffordAnalysis.quaternionPartial]
    calc ((n + 1).factorial : ℝ) • Q x
        = (n.factorial : ℝ) • (((n + 1 : ℕ) : ℝ) • Q x) := by
          rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]
      _ = ∑ l : Fin 3, quaternionZ l x * ((n.factorial : ℝ) • quaternionPartial l.succ Q x) := by
          rw [smul_eq_sum_quaternionZ_mul hQ hh hD x, Finset.smul_sum]
          simp only [mul_smul_comm]
      _ = ∑ l : Fin 3, ∑ s : Fin n → Fin 3, fueterProduct (Fin.cons l s : Fin (n + 1) → Fin 3) x *
            quaternionIterPartial (Fin.succ ∘ (Fin.cons l s : Fin (n + 1) → Fin 3)) Q x := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [ih (hPs l) (hPh l) (hPD l), Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [fueterProduct_cons, mul_assoc]
          rfl
      _ = ∑ s : Fin (n + 1) → Fin 3, fueterProduct s x * quaternionIterPartial (Fin.succ ∘ s) Q x := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun p => rfl

/-- The derivatives of order `n` of a homogeneous function of degree `n` are constant. -/
theorem quaternionIterPartial_eq_const {n : ℕ} {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q)
    (hh : QuaternionHomogeneous n Q) (s : Fin n → Fin 4) (x : EuclideanPoint 4) :
    quaternionIterPartial s Q x = quaternionIterPartial s Q 0 := by
  induction n generalizing Q with
  | zero =>
    have := hh 0 x
    simp only [zero_smul, pow_zero, one_smul] at this
    exact this.symm
  | succ n ih =>
    exact ih (contDiff_quaternionPartial hQ _)
      (by simpa using quaternionHomogeneous_quaternionPartial hQ hh (s 0)) (Fin.tail s)

/-! ## Products with powers of `x₀` -/

/-- `φ_m(t) = tᵐ/m!`. -/
def axisPower (m : ℕ) (t : ℝ) : ℝ := t ^ m / m.factorial

theorem hasDerivAt_axisPower (m : ℕ) (t : ℝ) :
    HasDerivAt (axisPower (m + 1)) (axisPower m t) t := by
  have h := (hasDerivAt_pow (m + 1) t).div_const ((m + 1).factorial : ℝ)
  unfold axisPower
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem axisPower_zero (t : ℝ) : axisPower 0 t = 1 := by simp [axisPower]

/-- **`∂_α(φ(x₀) P) = δ_{α0} φ'(x₀) P + φ(x₀) ∂_α P`**. -/
theorem quaternionPartial_smul_axis {φ : ℝ → ℝ} {φ' : ℝ} {P : EuclideanPoint 4 → ℍ}
    {y : EuclideanPoint 4} (hφ : HasDerivAt φ φ' (y 0)) (hP : DifferentiableAt ℝ P y) (α : Fin 4) :
    quaternionPartial α (fun x => φ (x 0) • P x) y =
      (if α = 0 then φ' else 0) • P y + φ (y 0) • quaternionPartial α P y := by
  have hc : HasFDerivAt (fun x : EuclideanPoint 4 => φ (x 0))
      (φ' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y := by
    have := hφ.comp_hasFDerivAt y (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
      0).hasFDerivAt
    exact this
  have h : fderiv ℝ (fun x => φ (x 0) • P x) y = φ (y 0) • fderiv ℝ P y +
      (φ' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight (P y) :=
    (hc.smul hP.hasFDerivAt).fderiv
  simp only [quaternionPartial, h]
  by_cases hα : α = 0
  · subst hα; simp [standardBasisVector, add_comm]
  · simp [standardBasisVector, hα, Ne.symm hα]

/-- **`D(φ(x₀) P) = φ'(x₀) P + φ(x₀) D P`**. -/
theorem quaternionDirac_smul_axis {φ : ℝ → ℝ} {φ' : ℝ} {P : EuclideanPoint 4 → ℍ}
    {y : EuclideanPoint 4} (hφ : HasDerivAt φ φ' (y 0)) (hP : DifferentiableAt ℝ P y) :
    quaternionDirac (fun x => φ (x 0) • P x) y = φ' • P y + φ (y 0) • quaternionDirac P y := by
  simp only [quaternionDirac, quaternionPartial_smul_axis hφ hP]
  simp only [Fin.isValue, ite_true, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, ite_false, zero_smul, zero_add, mul_smul_comm, smul_add]
  abel

theorem contDiff_axisPower_smul (m : ℕ) {P : EuclideanPoint 4 → ℍ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (fun x : EuclideanPoint 4 => axisPower m (x 0) • P x) := by
  unfold axisPower
  exact (((by fun_prop : ContDiff ℝ ∞ fun x : EuclideanPoint 4 => x 0).pow m).div_const _).smul hP

/-- **`Dʲ(φ_m(x₀) P) = φ_{m−j}(x₀) P`** for `P` smooth and left monogenic, `j ≤ m`. -/
theorem quaternionDirac_iterate_axisPower_smul {P : EuclideanPoint 4 → ℍ} (hP : ContDiff ℝ ∞ P)
    (hD : ∀ x, quaternionDirac P x = 0) {m j : ℕ} (hj : j ≤ m) :
    (quaternionDirac^[j] fun x => axisPower m (x 0) • P x) =
      fun x => axisPower (m - j) (x 0) • P x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    funext y
    obtain ⟨i, hi⟩ : ∃ i, m - j = i + 1 := ⟨m - j - 1, by omega⟩
    rw [hi, quaternionDirac_smul_axis (hasDerivAt_axisPower i (y 0))
      ((hP.differentiable (by simp)) y), hD y, smul_zero, add_zero,
      show m - (j + 1) = i by omega]

/-- `D` of a smooth function is smooth. -/
theorem contDiff_quaternionDirac {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (quaternionDirac Q) :=
  ((((contDiff_quaternionPartial hQ 0).add (contDiff_const.mul (contDiff_quaternionPartial hQ 1))).add
    (contDiff_const.mul (contDiff_quaternionPartial hQ 2))).add
      (contDiff_const.mul (contDiff_quaternionPartial hQ 3)))

theorem contDiff_quaternionDirac_iterate {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q) (j : ℕ) :
    ContDiff ℝ ∞ (quaternionDirac^[j] Q) := by
  induction j with
  | zero => exact hQ
  | succ j ih => rw [Function.iterate_succ_apply']; exact contDiff_quaternionDirac ih

/-- `Dʲ(f − g) = Dʲf − Dʲg` for smooth `f`, `g`. -/
theorem quaternionDirac_iterate_sub {f g : EuclideanPoint 4 → ℍ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    (quaternionDirac^[j] fun x => f x - g x) = fun x => (quaternionDirac^[j] f) x -
      (quaternionDirac^[j] g) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext x
    exact quaternionDirac_sub_apply
      (((contDiff_quaternionDirac_iterate hf j).differentiable (by simp)) x)
      (((contDiff_quaternionDirac_iterate hg j).differentiable (by simp)) x)

/-- `D` lowers the degree of homogeneity by one. -/
theorem quaternionHomogeneous_quaternionDirac {n : ℕ} {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q) :
    QuaternionHomogeneous (n - 1) (quaternionDirac Q) := by
  intro t x
  simp only [quaternionDirac, quaternionHomogeneous_quaternionPartial hQ hh _ t x, mul_smul_comm,
    smul_add]

/-- `Dʲ` lowers the degree of homogeneity by `j`. -/
theorem quaternionHomogeneous_quaternionDirac_iterate {n : ℕ} {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q) (j : ℕ) :
    QuaternionHomogeneous (n - j) (quaternionDirac^[j] Q) := by
  induction j with
  | zero => simpa using hh
  | succ j ih =>
    rw [Function.iterate_succ_apply', show n - (j + 1) = n - j - 1 by omega]
    exact quaternionHomogeneous_quaternionDirac (contDiff_quaternionDirac_iterate hQ j) ih

/-- `φ_m(x₀) R` is homogeneous of degree `m + d` for `R` homogeneous of degree `d`. -/
theorem quaternionHomogeneous_axisPower_smul {m d : ℕ} {R : EuclideanPoint 4 → ℍ}
    (hR : QuaternionHomogeneous d R) :
    QuaternionHomogeneous (m + d) (fun x => axisPower m (x 0) • R x) := by
  intro t x
  simp only [hR t x, axisPower, Pi.smul_apply, smul_eq_mul, smul_smul, pow_add, mul_pow]
  congr 1
  ring

/-- **The decomposition in `x₀`**: a smooth `Q`, homogeneous of degree `n`, with `Dᵏ Q = 0`,
`k ≤ n + 1`, is `∑_{m<k} (x₀ᵐ/m!) R_m` with `R_m` smooth, homogeneous of degree `n − m` and left
monogenic; `R_{k−1} = D^{k−1} Q`. -/
theorem exists_eq_sum_axisPower_smul {n : ℕ} : ∀ (k : ℕ), k ≤ n + 1 → ∀ {Q : EuclideanPoint 4 → ℍ},
    ContDiff ℝ ∞ Q → QuaternionHomogeneous n Q → (∀ x, (quaternionDirac^[k] Q) x = 0) →
    ∃ R : ℕ → EuclideanPoint 4 → ℍ, (∀ m < k, ContDiff ℝ ∞ (R m) ∧
      QuaternionHomogeneous (n - m) (R m) ∧ ∀ x, quaternionDirac (R m) x = 0) ∧
      ∀ x, Q x = ∑ m ∈ Finset.range k, axisPower m (x 0) • R m x
  | 0, _, Q, _, _, hD => ⟨fun _ _ => 0, fun m hm => absurd hm (by omega), fun x => by simpa using hD x⟩
  | k + 1, hk, Q, hQ, hh, hD => by
    set Rk := quaternionDirac^[k] Q
    have hRs : ContDiff ℝ ∞ Rk := contDiff_quaternionDirac_iterate hQ k
    have hRh : QuaternionHomogeneous (n - k) Rk :=
      quaternionHomogeneous_quaternionDirac_iterate hQ hh k
    have hRD : ∀ x, quaternionDirac Rk x = 0 := fun x => by
      have := hD x
      rwa [Function.iterate_succ_apply'] at this
    set Q' := fun x => Q x - axisPower k (x 0) • Rk x
    have hQ's : ContDiff ℝ ∞ Q' := hQ.sub (contDiff_axisPower_smul k hRs)
    have hQ'h : QuaternionHomogeneous n Q' := by
      intro t x
      have h2 := quaternionHomogeneous_axisPower_smul (m := k) hRh t x
      rw [show k + (n - k) = n by omega] at h2
      simp only [Q', hh t x, h2, smul_sub]
    have hQ'D : ∀ x, (quaternionDirac^[k] Q') x = 0 := fun x => by
      have h := congrFun (quaternionDirac_iterate_sub hQ (contDiff_axisPower_smul k hRs) k) x
      rw [quaternionDirac_iterate_axisPower_smul hRs hRD le_rfl] at h
      simp only [Nat.sub_self, axisPower_zero, one_smul] at h
      exact h.trans (sub_self _)
    obtain ⟨R, hR, hQR⟩ := exists_eq_sum_axisPower_smul k (by omega) hQ's hQ'h hQ'D
    refine ⟨Function.update R k Rk, fun m hm => ?_, fun x => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · rw [Function.update_of_ne (by omega)]; exact hR m hm
      · rw [Function.update_self]; exact ⟨hRs, hRh, hRD⟩
    · rw [Finset.sum_range_succ, Function.update_self]
      have : ∀ m ∈ Finset.range k, axisPower m (x 0) • Function.update R k Rk m x =
          axisPower m (x 0) • R m x := fun m hm => by
        rw [Function.update_of_ne (by simpa using (Finset.mem_range.1 hm).ne)]
      rw [Finset.sum_congr rfl this, ← hQR x]
      simp [Q']

/-! ## Fueter's formula for `Dᵏ` -/

theorem differentiable_axisPower (m : ℕ) : Differentiable ℝ (axisPower m) := by
  unfold axisPower; fun_prop

/-- Spatial partials pass through factors `φ_j(x₀)`. -/
theorem quaternionIterPartial_axisPower_smul {d : ℕ} (s : Fin d → Fin 3) (j : ℕ)
    {P : EuclideanPoint 4 → ℍ} (hP : ContDiff ℝ ∞ P) :
    quaternionIterPartial (Fin.succ ∘ s) (fun x => axisPower j (x 0) • P x) =
      fun x => axisPower j (x 0) • quaternionIterPartial (Fin.succ ∘ s) P x := by
  induction d generalizing P with
  | zero => rfl
  | succ d ih =>
    have h : quaternionPartial (s 0).succ (fun x => axisPower j (x 0) • P x) =
        fun x => axisPower j (x 0) • quaternionPartial (s 0).succ P x := by
      funext y
      rw [quaternionPartial_smul_axis ((differentiable_axisPower j (y 0)).hasDerivAt)
        ((hP.differentiable (by simp)) y)]
      simp [Fin.succ_ne_zero]
    change quaternionIterPartial (Fin.succ ∘ Fin.tail s)
      (quaternionPartial (s 0).succ fun x => axisPower j (x 0) • P x) = _
    rw [h, ih (Fin.tail s) (contDiff_quaternionPartial hP _)]
    rfl

/-- Partials of finite sums of smooth functions. -/
theorem quaternionIterPartial_finset_sum {d : ℕ} (s : Fin d → Fin 4) {ι : Type*} (t : Finset ι)
    {F : ι → EuclideanPoint 4 → ℍ} (hF : ∀ i ∈ t, ContDiff ℝ ∞ (F i)) :
    quaternionIterPartial s (fun x => ∑ i ∈ t, F i x) =
      fun x => ∑ i ∈ t, quaternionIterPartial s (F i) x := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    have h : quaternionPartial (s 0) (fun x => ∑ i ∈ t, F i x) =
        fun x => ∑ i ∈ t, quaternionPartial (s 0) (F i) x := by
      funext y
      simp only [quaternionPartial]
      rw [fderiv_fun_sum fun i hi => ((hF i hi).differentiable (by simp)) y, sum_apply]
    change quaternionIterPartial (Fin.tail s) (quaternionPartial (s 0) fun x => ∑ i ∈ t, F i x) = _
    rw [h, ih (Fin.tail s) fun i hi => contDiff_quaternionPartial (hF i hi) _]
    rfl

theorem quaternionDirac_iterate_zero (r : ℕ) :
    (quaternionDirac^[r] fun _ : EuclideanPoint 4 => (0 : ℍ)) = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x; simp [quaternionDirac, quaternionPartial]

/-- **[Bra76a, Theorem 6.1, p. 14]**: a smooth `Q`, homogeneous of degree `n`, with `Dᵏ Q = 0`,
`k ≤ n + 1`, is `Q(x) = ∑_{m<k} ∑_{s ∈ {1,2,3}^{n−m}} (x₀ᵐ/m!)(1/(n−m)!) z_{s₁}(x) ⋯ z_{s_{n−m}}(x)
∂_{s_{n−m}} ⋯ ∂_{s₁} DᵐQ`, the derivatives being constants. -/
theorem eq_sum_fueterProduct_quaternionDirac_iterate {n k : ℕ} (hk : k ≤ n + 1)
    {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q)
    (hD : ∀ x, (quaternionDirac^[k] Q) x = 0) (x : EuclideanPoint 4) :
    Q x = ∑ m ∈ Finset.range k, ∑ s : Fin (n - m) → Fin 3,
      (axisPower m (x 0) * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionIterPartial (Fin.succ ∘ s) (quaternionDirac^[m] Q) x) := by
  obtain ⟨R, hR, hQR⟩ := exists_eq_sum_axisPower_smul k hk hQ hh hD
  have hQfun : Q = fun y => ∑ m ∈ Finset.range k, axisPower m (y 0) • R m y := funext hQR
  -- `DᵐQ = ∑_{m'} Dᵐ(φ_{m'} R_{m'})`
  have hterm : ∀ m m', m' < k → (quaternionDirac^[m] fun y => axisPower m' (y 0) • R m' y) =
      if m ≤ m' then (fun y => axisPower (m' - m) (y 0) • R m' y) else fun _ => 0 := by
    intro m m' hm'
    obtain ⟨hs, -, hDR⟩ := hR m' hm'
    split_ifs with hmm
    · exact quaternionDirac_iterate_axisPower_smul hs hDR hmm
    · have hz := quaternionDirac_iterate_smul_eq_zero m' hs hDR
      obtain ⟨r, hr⟩ : ∃ r, m = r + (m' + 1) := ⟨m - (m' + 1), by omega⟩
      rw [hr, Function.iterate_add_apply]
      change (quaternionDirac^[r] (quaternionDirac^[m' + 1]
        fun x => (x 0 ^ m' / m'.factorial) • R m' x)) = _
      rw [hz]
      exact quaternionDirac_iterate_zero r
  refine (hQR x).trans (Finset.sum_congr rfl fun m hm => ?_)
  have hmk := Finset.mem_range.1 hm
  obtain ⟨hs, hhR, hDR⟩ := hR m hmk
  -- Fueter's formula for `R_m`
  have hF := factorial_smul_eq_sum_fueterProduct (n - m) hs hhR hDR x
  have hfac : ((n - m).factorial : ℝ) ≠ 0 := by positivity
  -- the derivatives of `R_m` are those of `DᵐQ`
  have hder : ∀ s : Fin (n - m) → Fin 3, quaternionIterPartial (Fin.succ ∘ s) (R m) x =
      quaternionIterPartial (Fin.succ ∘ s) (quaternionDirac^[m] Q) x := by
    intro s
    have hDQh : QuaternionHomogeneous (n - m) (quaternionDirac^[m] Q) :=
      quaternionHomogeneous_quaternionDirac_iterate hQ hh m
    rw [quaternionIterPartial_eq_const hs hhR, quaternionIterPartial_eq_const
      (contDiff_quaternionDirac_iterate hQ m) hDQh]
    have hDQ : (quaternionDirac^[m] Q) = fun y => ∑ m' ∈ Finset.range k,
        (quaternionDirac^[m] fun y => axisPower m' (y 0) • R m' y) y := by
      funext y
      rw [hQfun]
      exact quaternionDirac_iterate_finset_sum isOpen_univ
        (fun m' hm' => (contDiff_axisPower_smul m' (hR m' (Finset.mem_range.1 hm')).1).contDiffOn)
        m (mem_univ y)
    rw [hDQ, quaternionIterPartial_finset_sum _ _
      (F := fun m' => quaternionDirac^[m] fun y => axisPower m' (y 0) • R m' y) fun m' hm' =>
      contDiff_quaternionDirac_iterate (contDiff_axisPower_smul m' (hR m' (Finset.mem_range.1 hm')).1) m]
    beta_reduce
    rw [Finset.sum_eq_single m]
    · simp only [hterm m m hmk, le_refl, ↓reduceIte, Nat.sub_self]
      rw [quaternionIterPartial_axisPower_smul s 0 hs]
      simp [axisPower_zero]
    · intro m' hm' hne
      rw [hterm m m' (Finset.mem_range.1 hm')]
      split_ifs with hmm
      · rw [quaternionIterPartial_axisPower_smul s _ (hR m' (Finset.mem_range.1 hm')).1]
        simp [axisPower, show m' - m ≠ 0 by omega]
      · have : quaternionIterPartial (Fin.succ ∘ s) (fun _ : EuclideanPoint 4 => (0 : ℍ)) =
            fun _ => 0 := by
          have := quaternionIterPartial_finset_sum (Fin.succ ∘ s) (∅ : Finset ℕ)
            (F := fun _ _ => (0 : ℍ)) (by simp)
          simpa using this
        rw [this]
    · intro h; exact absurd hm h
  calc axisPower m (x 0) • R m x
      = axisPower m (x 0) • (((n - m).factorial : ℝ)⁻¹ • (((n - m).factorial : ℝ) • R m x)) := by
        rw [smul_smul (((n - m).factorial : ℝ)⁻¹), inv_mul_cancel₀ hfac, one_smul]
    _ = _ := by
        rw [hF, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hder s, smul_smul]

/-! ## Local monogenicity is global -/

/-- A homogeneous function vanishing near `0` vanishes everywhere. -/
theorem QuaternionHomogeneous.eq_zero_of_eventually {d : ℕ} {g : EuclideanPoint 4 → ℍ}
    (hg : QuaternionHomogeneous d g) (h : ∀ᶠ y in 𝓝 (0 : EuclideanPoint 4), g y = 0)
    (x : EuclideanPoint 4) : g x = 0 := by
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htg, htp⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  rw [hg t x] at htg
  exact (smul_eq_zero.1 htg).resolve_left (pow_ne_zero _ (ne_of_gt htp))

/-- **[Bra76a, Theorem 7.1, p. 17]**: a homogeneous polynomial left-`(k)`-monogenic in an open
neighbourhood of the origin is left-`(k)`-monogenic in `ℝ⁴`. -/
theorem quaternionDirac_iterate_eq_zero_of_eqOn_nhds {n k : ℕ} {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q) {U : Set (EuclideanPoint 4)}
    (hU : U ∈ 𝓝 (0 : EuclideanPoint 4)) (hD : EqOn (quaternionDirac^[k] Q) 0 U)
    (x : EuclideanPoint 4) : (quaternionDirac^[k] Q) x = 0 :=
  (quaternionHomogeneous_quaternionDirac_iterate hQ hh k).eq_zero_of_eventually
    (Filter.mem_of_superset hU fun _ hy => hD hy) x

end CliffordAnalysis

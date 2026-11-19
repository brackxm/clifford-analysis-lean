/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicQuaternionCauchyIntegral
public import CliffordAnalysis.FunctionTheory.CK.CKFueterPolynomial

/-!
# Fueter's formula for homogeneous monogenic functions of a quaternion variable

[Bra76a, §6, p. 14], after Fueter: a smooth `Q : ℝ⁴ → ℍ`, homogeneous of degree `n` and left
monogenic, `DQ = 0`, is

`n! Q(x) = ∑_{s ∈ {1,2,3}ⁿ} z_{s₁}(x) ⋯ z_{sₙ}(x) ∂_{sₙ} ⋯ ∂_{s₁} Q`,  `z_l = x_l − x₀ e_l`

(`factorial_smul_eq_sum_fueterProduct`), the `n`-th derivatives being constants
(`quaternionPartialWord_eq_const`).

## The argument

These are the `Cl_{0,3}`-valued theorems of `FunctionTheory/CK/CKFueterPolynomial.lean` at `n = 3`,
read through the corner `σ : ℍ → Cl_{0,3}` as in `FunctionTheory/Polymonogenic/PolymonogenicQuaternion.lean`:
`∂_s(σ ∘ Q) = σ ∘ ∂_s Q` (`ckPartialWord_quaternionCorner`), `σ ∘ Q` is homogeneous exactly when
`Q` is (`ckHomogeneous_quaternionCorner_iff`), `ρ` sends the CK variables `x_l − x₀e_l` to these
(`quaternionCornerHom_ckFueterZ`), so `z_s σ(q) = σ(z_s q)`
(`ckFueterProduct_mul_quaternionCorner`), and `σ` is one-to-one. There the argument is Euler's identity `∑_α x_α ∂_α Q = n Q`
(`sum_smul_quaternionPartial_eq`) with `∂₀Q = −∑ e_l ∂_l Q`, `nQ = ∑_l z_l ∂_l Q`, and induction on
`n`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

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

/-- The iterated partial derivative `∂_{sₙ} ⋯ ∂_{s₁} Q` along the word `s`, `∂_{s₁}` (the letter
`s 0`) applied **first**, as `ckPartialWord` and opposite to `smoothPartialWord` (the head applied
last); the partials commute on smooth functions (`quaternionPartialWord_comp_perm`). -/
def quaternionPartialWord : {n : ℕ} → (Fin n → Fin 4) → (EuclideanPoint 4 → ℍ) →
    EuclideanPoint 4 → ℍ
  | 0, _, Q => Q
  | _ + 1, s, Q => quaternionPartialWord (Fin.tail s) (quaternionPartial (s 0) Q)

@[deprecated (since := "2026-11-18")] alias quaternionIterPartial := quaternionPartialWord

/-! ## Homogeneous functions -/

/-- `Q` is homogeneous of degree `n`: `Q(t x) = tⁿ Q(x)`. -/
def QuaternionHomogeneous (n : ℕ) (Q : EuclideanPoint 4 → ℍ) : Prop :=
  ∀ (t : ℝ) x, Q (t • x) = t ^ n • Q x

/-! ## Through the corner -/

/-- **`∂_s(σ ∘ Q) = σ ∘ ∂_s Q`**. -/
theorem ckPartialWord_quaternionCorner {d : ℕ} (s : Fin d → Fin 4) (Q : EuclideanPoint 4 → ℍ) :
    ckPartialWord s (fun y => quaternionCorner (Q y)) =
      fun y => quaternionCorner (quaternionPartialWord s Q y) := by
  induction d generalizing Q with
  | zero => rfl
  | succ d ih =>
    change ckPartialWord (Fin.tail s) (ckPartial (s 0) fun y => quaternionCorner (Q y)) = _
    rw [show ckPartial (s 0) (fun y => quaternionCorner (Q y)) =
      fun y => quaternionCorner (quaternionPartial (s 0) Q y) from
      funext (ckPartial_quaternionCorner (s 0) Q), ih]
    rfl

/-- `σ ∘ Q` is homogeneous of degree `d` exactly when `Q` is. -/
theorem ckHomogeneous_quaternionCorner_iff {d : ℕ} {Q : EuclideanPoint 4 → ℍ} :
    CKHomogeneous d (fun y => quaternionCorner (Q y)) ↔ QuaternionHomogeneous d Q := by
  simp only [CKHomogeneous, QuaternionHomogeneous, ← map_smul, quaternionCorner_injective.eq_iff]

/-- **`ρ` sends the CK variables `x_l − x₀e_l` to Fueter's.** -/
theorem quaternionCornerHom_ckFueterZ (l : Fin 3) (x : EuclideanPoint 4) :
    quaternionCornerHom (ckFueterZ l x) = quaternionZ l x := by
  fin_cases l <;> ext <;>
    simp [ckFueterZ, quaternionZ, quaternionImagUnit, standardBasisVector, Fin.succ]

theorem quaternionCornerHom_ckFueterProduct {d : ℕ} (s : Fin d → Fin 3) (x : EuclideanPoint 4) :
    quaternionCornerHom (ckFueterProduct s x) = fueterProduct s x := by
  simp only [ckFueterProduct, fueterProduct, map_list_prod, List.map_ofFn, Function.comp_def,
    quaternionCornerHom_ckFueterZ]

/-- **`z_s σ(q) = σ(z_s q)`**. -/
theorem ckFueterProduct_mul_quaternionCorner {d : ℕ} (s : Fin d → Fin 3) (x : EuclideanPoint 4)
    (q : ℍ) :
    ckFueterProduct s x * quaternionCorner q = quaternionCorner (fueterProduct s x * q) := by
  rw [mul_quaternionCorner, quaternionCornerHom_ckFueterProduct]

/-- **Euler's identity** `∑_α x_α ∂_α Q(x) = n Q(x)` for `Q` differentiable and homogeneous of
degree `n`. -/
theorem sum_smul_quaternionPartial_eq {n : ℕ} {Q : EuclideanPoint 4 → ℍ}
    (hQ : Differentiable ℝ Q) (hh : QuaternionHomogeneous n Q) (x : EuclideanPoint 4) :
    ∑ α : Fin 4, x α • quaternionPartial α Q x = (n : ℝ) • Q x := by
  apply quaternionCorner_injective
  have := sum_smul_ckPartial_eq (Q := fun y => quaternionCorner (Q y))
    (quaternionCornerCoord.differentiable.comp hQ) (ckHomogeneous_quaternionCorner_iff.2 hh) x
  simpa only [ckPartial_quaternionCorner, map_sum, map_smul] using this

/-- `∂_α` preserves smoothness. -/
theorem contDiff_quaternionPartial {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q) (α : Fin 4) :
    ContDiff ℝ ∞ (quaternionPartial α Q) :=
  (hQ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- **The partials of a homogeneous function of degree `n` are homogeneous of degree `n − 1`.** -/
theorem quaternionHomogeneous_quaternionPartial {n : ℕ} {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q) (α : Fin 4) :
    QuaternionHomogeneous (n - 1) (quaternionPartial α Q) := by
  have := ckHomogeneous_ckPartial (Q := fun y => quaternionCorner (Q y))
    (quaternionCornerCoord.contDiff.comp hQ) (ckHomogeneous_quaternionCorner_iff.2 hh) α
  rw [show ckPartial α (fun y => quaternionCorner (Q y)) =
    fun y => quaternionCorner (quaternionPartial α Q y) from
    funext (ckPartial_quaternionCorner α Q)] at this
  exact ckHomogeneous_quaternionCorner_iff.1 this

/-- **`D` commutes with `∂_α`** on smooth functions. -/
theorem quaternionDirac_quaternionPartial {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q)
    (α : Fin 4) (x : EuclideanPoint 4) :
    quaternionDirac (quaternionPartial α Q) x = quaternionPartial α (quaternionDirac Q) x := by
  apply quaternionCorner_injective
  rw [← ckPointDirac_quaternionCorner, ← ckPartial_quaternionCorner,
    show (fun y => quaternionCorner (quaternionPartial α Q y)) =
      ckPartial α fun y => quaternionCorner (Q y) from
      funext fun y => (ckPartial_quaternionCorner α Q y).symm,
    show (fun y => quaternionCorner (quaternionDirac Q y)) =
      ckPointDirac fun y => quaternionCorner (Q y) from
      funext fun y => (ckPointDirac_quaternionCorner Q y).symm]
  exact ckPointDirac_ckPartial_of_contDiff (quaternionCornerCoord.contDiff.comp hQ) α x

/-! ## Fueter's formula -/

/-- **`n Q = ∑_l z_l ∂_l Q`** for `Q` smooth, homogeneous of degree `n` and left monogenic: Euler's
identity with `∂₀Q = −∑ e_l ∂_l Q`. -/
theorem smul_eq_sum_quaternionZ_mul {n : ℕ} {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q)
    (hh : QuaternionHomogeneous n Q) (hD : ∀ x, quaternionDirac Q x = 0) (x : EuclideanPoint 4) :
    (n : ℝ) • Q x = ∑ l : Fin 3, quaternionZ l x * quaternionPartial l.succ Q x := by
  apply quaternionCorner_injective
  have := smul_eq_sum_ckFueterZ_mul (Q := fun y => quaternionCorner (Q y))
    (quaternionCornerCoord.contDiff.comp hQ) (ckHomogeneous_quaternionCorner_iff.2 hh)
    (fun y => by rw [ckPointDirac_quaternionCorner, hD y, map_zero]) x
  simpa only [ckPartial_quaternionCorner, mul_quaternionCorner, quaternionCornerHom_ckFueterZ,
    map_smul, map_sum] using this

/-- **Fueter's formula** [Bra76a, §6, p. 14]: for `Q` smooth, homogeneous of degree `n` and left
monogenic, `n! Q(x) = ∑_{s ∈ {1,2,3}ⁿ} z_{s₁}(x) ⋯ z_{sₙ}(x) ∂_{sₙ} ⋯ ∂_{s₁} Q(x)`. -/
theorem factorial_smul_eq_sum_fueterProduct (n : ℕ) {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q) (hD : ∀ x, quaternionDirac Q x = 0)
    (x : EuclideanPoint 4) :
    (n.factorial : ℝ) • Q x =
      ∑ s : Fin n → Fin 3, fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) Q x := by
  apply quaternionCorner_injective
  have := factorial_smul_eq_sum_ckFueterProduct n (Q := fun y => quaternionCorner (Q y))
    (quaternionCornerCoord.contDiff.comp hQ) (ckHomogeneous_quaternionCorner_iff.2 hh)
    (fun y => by rw [ckPointDirac_quaternionCorner, hD y, map_zero]) x
  simpa only [ckPartialWord_quaternionCorner, ckFueterProduct_mul_quaternionCorner, map_smul,
    map_sum] using this

/-- The derivatives of order `n` of a homogeneous function of degree `n` are constant. -/
theorem quaternionPartialWord_eq_const {n : ℕ} {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q)
    (hh : QuaternionHomogeneous n Q) (s : Fin n → Fin 4) (x : EuclideanPoint 4) :
    quaternionPartialWord s Q x = quaternionPartialWord s Q 0 := by
  apply quaternionCorner_injective
  have := ckPartialWord_eq_const (Q := fun y => quaternionCorner (Q y))
    (quaternionCornerCoord.contDiff.comp hQ) (ckHomogeneous_quaternionCorner_iff.2 hh) s x
  simpa only [ckPartialWord_quaternionCorner] using this

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_eq_const := quaternionPartialWord_eq_const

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

/-- `σ(φ_m(x₀) P) = (x₀ᵐ/m!) σ(P)`, the CK form of the product. -/
theorem quaternionCorner_axisPower_smul (m : ℕ) (P : EuclideanPoint 4 → ℍ) :
    (fun x : EuclideanPoint 4 => quaternionCorner (axisPower m (x 0) • P x)) =
      fun x => ckAxisMonomial m x • quaternionCorner (P x) :=
  funext fun _ => map_smul _ _ _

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
  have h := ckPointDirac_iterate_ckAxisMonomial_smul_of_le (P := fun y => quaternionCorner (P y))
    (quaternionCornerCoord.contDiff.comp hP)
    (fun y => by rw [ckPointDirac_quaternionCorner, hD y, map_zero]) hj
  rw [← quaternionCorner_axisPower_smul, ← quaternionCorner_axisPower_smul,
    ckPointDirac_iterate_quaternionCorner] at h
  exact funext fun x => quaternionCorner_injective (congrFun h x)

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
  have h := ckPointDirac_iterate_sub (f := fun y => quaternionCorner (f y))
    (g := fun y => quaternionCorner (g y)) (quaternionCornerCoord.contDiff.comp hf)
    (quaternionCornerCoord.contDiff.comp hg) j
  simp only [← map_sub, ckPointDirac_iterate_quaternionCorner] at h
  exact funext fun x => quaternionCorner_injective (congrFun h x)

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
      ∀ x, Q x = ∑ m ∈ Finset.range k, axisPower m (x 0) • R m x := by
  intro k hk Q hQ hh hD
  obtain ⟨R, hR, hQR⟩ := exists_eq_sum_ckAxisMonomial_smul (Q := fun y => quaternionCorner (Q y)) k
    hk (quaternionCornerCoord.contDiff.comp hQ) (ckHomogeneous_quaternionCorner_iff.2 hh)
    fun x => by simp only [ckPointDirac_iterate_quaternionCorner, hD x, map_zero]
  refine ⟨fun m y => quaternionCornerHom (R m y), fun m hm => ?_, fun x => ?_⟩
  · obtain ⟨hs, hhR, hDR⟩ := hR m hm
    refine ⟨?_, fun t y => by simp only [hhR t y, map_smul], fun y => ?_⟩
    · simp only [quaternionCornerHom_eq_coordInv]
      exact quaternionCornerCoordInv.contDiff.comp hs
    rw [quaternionDirac_quaternionCornerHom (hs.differentiable (by simp) y), hDR y, map_zero]
  · simpa [ckAxisMonomial, axisPower] using congrArg quaternionCornerHom (hQR x)

/-! ## Fueter's formula for `Dᵏ` -/

theorem differentiable_axisPower (m : ℕ) : Differentiable ℝ (axisPower m) := by
  unfold axisPower; fun_prop

/-- Spatial partials pass through factors `φ_j(x₀)`. -/
theorem quaternionPartialWord_axisPower_smul {d : ℕ} (s : Fin d → Fin 3) (j : ℕ)
    {P : EuclideanPoint 4 → ℍ} (hP : ContDiff ℝ ∞ P) :
    quaternionPartialWord (Fin.succ ∘ s) (fun x => axisPower j (x 0) • P x) =
      fun x => axisPower j (x 0) • quaternionPartialWord (Fin.succ ∘ s) P x := by
  have h := ckPartialWord_ckAxisMonomial_smul s j (P := fun y => quaternionCorner (P y))
    (quaternionCornerCoord.contDiff.comp hP)
  rw [← quaternionCorner_axisPower_smul, ckPartialWord_quaternionCorner,
    ckPartialWord_quaternionCorner, ← quaternionCorner_axisPower_smul] at h
  exact funext fun x => quaternionCorner_injective (congrFun h x)

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_axisPower_smul := quaternionPartialWord_axisPower_smul

/-- Partials of finite sums of smooth functions. -/
theorem quaternionPartialWord_finset_sum {d : ℕ} (s : Fin d → Fin 4) {ι : Type*} (t : Finset ι)
    {F : ι → EuclideanPoint 4 → ℍ} (hF : ∀ i ∈ t, ContDiff ℝ ∞ (F i)) :
    quaternionPartialWord s (fun x => ∑ i ∈ t, F i x) =
      fun x => ∑ i ∈ t, quaternionPartialWord s (F i) x := by
  have h := ckPartialWord_finset_sum s t (F := fun i y => quaternionCorner (F i y))
    fun i hi => quaternionCornerCoord.contDiff.comp (hF i hi)
  simp only [← map_sum, ckPartialWord_quaternionCorner] at h
  exact funext fun x => quaternionCorner_injective (congrFun h x)

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_finset_sum := quaternionPartialWord_finset_sum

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
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] Q) x) := by
  apply quaternionCorner_injective
  have := eq_sum_ckFueterProduct_ckPointDirac_iterate (Q := fun y => quaternionCorner (Q y)) hk
    (quaternionCornerCoord.contDiff.comp hQ) (ckHomogeneous_quaternionCorner_iff.2 hh)
    (fun x => by simp only [ckPointDirac_iterate_quaternionCorner, hD x, map_zero]) x
  simpa only [ckPointDirac_iterate_quaternionCorner, ckPartialWord_quaternionCorner,
    ckFueterProduct_mul_quaternionCorner, map_sum, map_smul, ckAxisMonomial, axisPower] using this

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

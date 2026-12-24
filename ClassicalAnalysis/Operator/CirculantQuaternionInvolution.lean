/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Module

/-!
# Circulant `4 × 4` matrices over a quaternion unit

The `4 × 4` analogue of `ClassicalAnalysis.Operator.CirculantHilbertInvolution`. On a real module
`V` let `J` be a real-linear map with `J² = −1` (left multiplication by the quaternion unit `j`)
and let `T : Fin 4 → End V` commute with `J`. With the powers `jPow J k = Jᵏ` (`1, J, −1, −J`,
`jPow_add`), the **Fourier coefficients**

  `jCircCoeff J T k = ¼ ∑ₘ J^(−mk) T m`

form the first column of a circulant matrix, acting on the circulant matrix with first column `g`
by `(jCircOp J T g) a = ∑_c jCircCoeff J T (a − c) (g c)` (`jCircOp`). The `J`-Fourier transform
`ĝ m = ∑_c J^(mc) g c` (`jFourier`, inverse `jFourierInv`: `g a = ¼ ∑ₘ J^(−ma) ĝ m`) diagonalizes
it: `(jCircOp J T g)^ m = T m (ĝ m)` (`jFourier_jCircOp`). Hence circulant operators multiply as
their diagonals (`jCircOp_comp`), `jCircOp J 1 = 1` (`jCircOp_one`), and **four involutions give an
involution** (`jCircOp_comp_self_eq_one`).

For `T 0 = H₀₀`, `T 2 = H₂₂`, `T 1 = ½(H₁₁ + H₃₃ − K₁₃)`, `T 3 = ½(H₁₁ + H₃₃ + K₁₃)`,
`K₁₃ = H₁₃ + H₃₁`, the first column is the printed one (`jCircCoeff_eq_printed`):

`(¼(H₀₀ + H₁₁ + H₂₂ + H₃₃), ¼(H₀₀ − H₂₂ + J K₁₃), ¼(H₀₀ − H₁₁ + H₂₂ − H₃₃), ¼(H₀₀ − H₂₂ − J K₁₃))`.

Finally, the **projections of an involution** `H² = 1`: `P = ½(1 + H)`, `Q = ½(1 − H)` are
complementary idempotents with `P − Q = H`, and `X = range P ⊕ range Q`
(`isCompl_range_involutionPlus_involutionMinus`, from mathlib's `IsIdempotentElem.isCompl`).
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open Finset

section Circulant

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ## Powers of `J` -/

/-- **The powers of `J`**: `jPow J k = Jᵏ`, i.e. `1, J, −1, −J` for `k = 0, 1, 2, 3`. -/
def jPow (J : V →ₗ[ℝ] V) : Fin 4 → V →ₗ[ℝ] V := ![1, J, -1, -J]

@[simp] theorem jPow_zero (J : V →ₗ[ℝ] V) : jPow J 0 = 1 := rfl

@[simp] theorem jPow_one (J : V →ₗ[ℝ] V) : jPow J 1 = J := rfl

@[simp] theorem jPow_two (J : V →ₗ[ℝ] V) : jPow J 2 = -1 := rfl

@[simp] theorem jPow_three (J : V →ₗ[ℝ] V) : jPow J 3 = -J := rfl

@[simp] theorem jPow_neg_one (J : V →ₗ[ℝ] V) : jPow J (-1) = -J := rfl

@[simp] theorem jPow_neg_two (J : V →ₗ[ℝ] V) : jPow J (-2) = -1 := rfl

@[simp] theorem jPow_neg_three (J : V →ₗ[ℝ] V) : jPow J (-3) = J := rfl

/-- `J^(a + b) = J^a J^b`, exponents modulo `4`. -/
theorem jPow_add {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) (a b : Fin 4) :
    jPow J (a + b) = jPow J a ∘ₗ jPow J b := by
  fin_cases a <;> fin_cases b <;>
    simp [LinearMap.neg_comp, LinearMap.comp_neg, hJ, Module.End.one_eq_id]

private theorem jPow_apply_jPow {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) (a b : Fin 4) (x : V) :
    jPow J a (jPow J b x) = jPow J (a + b) x := by
  rw [jPow_add hJ, LinearMap.comp_apply]

/-- An operator commuting with `J` commutes with its powers. -/
private theorem jPow_comp_comm {J S : V →ₗ[ℝ] V} (hS : J ∘ₗ S = S ∘ₗ J) (k : Fin 4) :
    jPow J k ∘ₗ S = S ∘ₗ jPow J k := by
  fin_cases k <;> simp [LinearMap.neg_comp, LinearMap.comp_neg, hS, Module.End.one_eq_id]

private theorem jPow_apply_comm {J S : V →ₗ[ℝ] V} (hS : J ∘ₗ S = S ∘ₗ J) (k : Fin 4) (x : V) :
    jPow J k (S x) = S (jPow J k x) :=
  LinearMap.congr_fun (jPow_comp_comm hS k) x

/-- **Orthogonality**: `∑_c J^(kc) = 4` if `k = 0`, and `0` otherwise. -/
private theorem sum_jPow_mul_apply (J : V →ₗ[ℝ] V) (k : Fin 4) (x : V) :
    ∑ c, jPow J (k * c) x = if k = 0 then (4 : ℝ) • x else 0 := by
  fin_cases k <;> simp [Fin.sum_univ_four]
  module

/-! ## The `J`-Fourier transform -/

private theorem fin4_mul_add_neg (m n c : Fin 4) : m * c + -(n * c) = (m - n) * c := by
  revert m n c; decide

private theorem fin4_neg_mul_add (m a c : Fin 4) : -(m * a) + m * c = (c - a) * m := by
  revert m a c; decide

private theorem fin4_neg_mul_sub (m a c : Fin 4) : -(m * (a - c)) = -(m * a) + m * c := by
  revert m a c; decide

/-- **The `J`-Fourier transform** `ĝ m = ∑_c J^(mc) g c`. -/
def jFourier (J : V →ₗ[ℝ] V) : (Fin 4 → V) →ₗ[ℝ] (Fin 4 → V) :=
  LinearMap.pi fun m => ∑ c, jPow J (m * c) ∘ₗ LinearMap.proj c

theorem jFourier_apply (J : V →ₗ[ℝ] V) (g : Fin 4 → V) (m : Fin 4) :
    jFourier J g m = ∑ c, jPow J (m * c) (g c) := by
  simp [jFourier]

/-- **The inverse `J`-Fourier transform** `ȟ a = ¼ ∑ₘ J^(−ma) h m`. -/
def jFourierInv (J : V →ₗ[ℝ] V) : (Fin 4 → V) →ₗ[ℝ] (Fin 4 → V) :=
  LinearMap.pi fun a => (1 / 4 : ℝ) • ∑ m, jPow J (-(m * a)) ∘ₗ LinearMap.proj m

private theorem jFourierInv_apply (J : V →ₗ[ℝ] V) (h : Fin 4 → V) (a : Fin 4) :
    jFourierInv J h a = (1 / 4 : ℝ) • ∑ m, jPow J (-(m * a)) (h m) := by
  simp [jFourierInv]

/-- The Fourier transform of the inverse transform is the identity. -/
private theorem jFourier_jFourierInv {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) (h : Fin 4 → V) :
    jFourier J (jFourierInv J h) = h := by
  funext m
  simp only [jFourier_apply, jFourierInv_apply, map_smul, map_sum, jPow_apply_jPow hJ]
  rw [← smul_sum, sum_comm]
  have e : ∀ n : Fin 4, ∑ c : Fin 4, jPow J (m * c + -(n * c)) (h n) =
      if m - n = 0 then (4 : ℝ) • h n else 0 := fun n => by
    rw [← sum_jPow_mul_apply]
    exact sum_congr rfl fun c _ => by rw [fin4_mul_add_neg]
  simp only [e, sub_eq_zero, sum_ite_eq, mem_univ, ite_true, smul_smul]
  norm_num

/-- **Fourier inversion**: `g a = ¼ ∑ₘ J^(−ma) ĝ m`. -/
private theorem jFourierInv_jFourier {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) (g : Fin 4 → V) :
    jFourierInv J (jFourier J g) = g := by
  funext a
  simp only [jFourier_apply, jFourierInv_apply, map_sum, jPow_apply_jPow hJ]
  rw [sum_comm]
  have e : ∀ c : Fin 4, ∑ m : Fin 4, jPow J (-(m * a) + m * c) (g c) =
      if c - a = 0 then (4 : ℝ) • g c else 0 := fun c => by
    rw [← sum_jPow_mul_apply]
    exact sum_congr rfl fun m _ => by rw [fin4_neg_mul_add]
  simp only [e, sub_eq_zero, sum_ite_eq', mem_univ, ite_true, smul_smul]
  norm_num

/-- Fourier inversion, written out: `g a = ¼ ∑ₘ J^(−ma) ĝ m`. -/
theorem eq_sum_jFourier {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) (g : Fin 4 → V) (a : Fin 4) :
    g a = (1 / 4 : ℝ) • ∑ m, jPow J (-(m * a)) (jFourier J g m) := by
  rw [← jFourierInv_apply, jFourierInv_jFourier hJ]

/-! ## Circulant operators -/

/-- **The Fourier coefficients** `¼ ∑ₘ J^(−mk) T m`: the first column of the circulant matrix. -/
def jCircCoeff (J : V →ₗ[ℝ] V) (T : Fin 4 → V →ₗ[ℝ] V) (k : Fin 4) : V →ₗ[ℝ] V :=
  (1 / 4 : ℝ) • ∑ m, jPow J (-(m * k)) ∘ₗ T m

/-- **The circulant operator** with first column `jCircCoeff J T`, acting on the circulant matrix
with first column `g`: `(jCircOp J T g) a = ∑_c jCircCoeff J T (a − c) (g c)`. -/
def jCircOp (J : V →ₗ[ℝ] V) (T : Fin 4 → V →ₗ[ℝ] V) : (Fin 4 → V) →ₗ[ℝ] (Fin 4 → V) :=
  LinearMap.pi fun a => ∑ c, jCircCoeff J T (a - c) ∘ₗ LinearMap.proj c

theorem jCircOp_apply (J : V →ₗ[ℝ] V) (T : Fin 4 → V →ₗ[ℝ] V) (g : Fin 4 → V) (a : Fin 4) :
    jCircOp J T g a = ∑ c, jCircCoeff J T (a - c) (g c) := by
  simp [jCircOp]

/-- **The circulant operator in Fourier form**: `jCircOp J T g = (T m ĝ m)ˇ`. -/
private theorem jCircOp_eq_jFourierInv {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) {T : Fin 4 → V →ₗ[ℝ] V}
    (hT : ∀ m, J ∘ₗ T m = T m ∘ₗ J) (g : Fin 4 → V) :
    jCircOp J T g = jFourierInv J (fun m => T m (jFourier J g m)) := by
  funext a
  simp only [jCircOp_apply, jFourierInv_apply, jFourier_apply, jCircCoeff, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, map_sum, ← jPow_apply_comm (hT _),
    jPow_apply_jPow hJ]
  rw [← smul_sum, sum_comm]
  refine congrArg _ (sum_congr rfl fun m _ => sum_congr rfl fun c _ => ?_)
  rw [fin4_neg_mul_sub]

/-- **The Fourier transform diagonalizes circulant operators**: `(jCircOp J T g)^ m = T m ĝ m`. -/
theorem jFourier_jCircOp {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) {T : Fin 4 → V →ₗ[ℝ] V}
    (hT : ∀ m, J ∘ₗ T m = T m ∘ₗ J) (g : Fin 4 → V) (m : Fin 4) :
    jFourier J (jCircOp J T g) m = T m (jFourier J g m) := by
  rw [jCircOp_eq_jFourierInv hJ hT, jFourier_jFourierInv hJ]

/-- **Circulant operators multiply as their diagonals**:
`jCircOp J T ∘ jCircOp J T' = jCircOp J (T T')`. -/
theorem jCircOp_comp {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) {T T' : Fin 4 → V →ₗ[ℝ] V}
    (hT : ∀ m, J ∘ₗ T m = T m ∘ₗ J) (hT' : ∀ m, J ∘ₗ T' m = T' m ∘ₗ J) :
    jCircOp J T ∘ₗ jCircOp J T' = jCircOp J (fun m => T m ∘ₗ T' m) := by
  have hTT' : ∀ m, J ∘ₗ (T m ∘ₗ T' m) = (T m ∘ₗ T' m) ∘ₗ J := fun m => by
    rw [← LinearMap.comp_assoc, hT, LinearMap.comp_assoc, hT', LinearMap.comp_assoc]
  refine LinearMap.ext fun g => ?_
  rw [LinearMap.comp_apply, jCircOp_eq_jFourierInv hJ hT, jCircOp_eq_jFourierInv hJ hTT']
  congr 1
  funext m
  rw [jFourier_jCircOp hJ hT', LinearMap.comp_apply]

/-- `jCircOp J 1 = 1`. -/
theorem jCircOp_one {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) : jCircOp J (fun _ => 1) = 1 := by
  refine LinearMap.ext fun g => ?_
  have h1 : ∀ m : Fin 4, J ∘ₗ (1 : V →ₗ[ℝ] V) = (1 : V →ₗ[ℝ] V) ∘ₗ J := fun _ => rfl
  rw [jCircOp_eq_jFourierInv hJ h1]
  exact jFourierInv_jFourier hJ g

/-- **Four involutions give an involution**: if `T m² = 1` for all `m`, then
`(jCircOp J T)² = 1`. -/
theorem jCircOp_comp_self_eq_one {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -1) {T : Fin 4 → V →ₗ[ℝ] V}
    (hT : ∀ m, J ∘ₗ T m = T m ∘ₗ J) (hTT : ∀ m, T m ∘ₗ T m = 1) :
    jCircOp J T ∘ₗ jCircOp J T = 1 := by
  rw [jCircOp_comp hJ hT hT]
  simp only [hTT]
  exact jCircOp_one hJ

/-- **The printed first column**: for `T 0 = H₀₀`, `T 2 = H₂₂`, `T 1 = ½(H₁₁ + H₃₃ − K₁₃)`,
`T 3 = ½(H₁₁ + H₃₃ + K₁₃)` with `K₁₃ = H₁₃ + H₃₁`, the Fourier coefficients are
`(¼(H₀₀ + H₁₁ + H₂₂ + H₃₃), ¼(H₀₀ − H₂₂ + J K₁₃), ¼(H₀₀ − H₁₁ + H₂₂ − H₃₃),
¼(H₀₀ − H₂₂ − J K₁₃))`. -/
theorem jCircCoeff_eq_printed (J : V →ₗ[ℝ] V) {T : Fin 4 → V →ₗ[ℝ] V}
    {H₀₀ H₁₁ H₂₂ H₃₃ H₁₃ H₃₁ : V →ₗ[ℝ] V} (h0 : T 0 = H₀₀) (h2 : T 2 = H₂₂)
    (h1 : T 1 = (1 / 2 : ℝ) • (H₁₁ + H₃₃ - (H₁₃ + H₃₁)))
    (h3 : T 3 = (1 / 2 : ℝ) • (H₁₁ + H₃₃ + (H₁₃ + H₃₁))) :
    jCircCoeff J T = ![(1 / 4 : ℝ) • (H₀₀ + H₁₁ + H₂₂ + H₃₃),
      (1 / 4 : ℝ) • (H₀₀ - H₂₂ + J ∘ₗ (H₁₃ + H₃₁)),
      (1 / 4 : ℝ) • (H₀₀ - H₁₁ + H₂₂ - H₃₃),
      (1 / 4 : ℝ) • (H₀₀ - H₂₂ - J ∘ₗ (H₁₃ + H₃₁))] := by
  funext k
  fin_cases k <;>
    simp [jCircCoeff, Fin.sum_univ_four, h0, h1, h2, h3, LinearMap.comp_smul, LinearMap.comp_add,
      LinearMap.comp_sub, LinearMap.neg_comp, Module.End.one_eq_id] <;> module

end Circulant

/-! ## The projections of an involution -/

section Involution

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The projection `P = ½(1 + H)` of an involution `H`. -/
def involutionPlus (H : X →ₗ[ℝ] X) : X →ₗ[ℝ] X := (1 / 2 : ℝ) • (1 + H)

/-- The projection `Q = ½(1 − H)` of an involution `H`. -/
def involutionMinus (H : X →ₗ[ℝ] X) : X →ₗ[ℝ] X := (1 / 2 : ℝ) • (1 - H)

variable {H : X →ₗ[ℝ] X}

theorem involutionPlus_add_involutionMinus (H : X →ₗ[ℝ] X) :
    involutionPlus H + involutionMinus H = 1 := by
  unfold involutionPlus involutionMinus
  module

theorem involutionPlus_sub_involutionMinus (H : X →ₗ[ℝ] X) :
    involutionPlus H - involutionMinus H = H := by
  unfold involutionPlus involutionMinus
  module

private theorem apply_apply_of_comp_self (hH : H ∘ₗ H = 1) (x : X) : H (H x) = x :=
  LinearMap.congr_fun hH x

theorem involutionPlus_comp_self (hH : H ∘ₗ H = 1) :
    involutionPlus H ∘ₗ involutionPlus H = involutionPlus H := by
  refine LinearMap.ext fun x => ?_
  simp only [involutionPlus, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    map_add, map_smul, apply_apply_of_comp_self hH, one_apply_eq_self]
  module

theorem involutionMinus_comp_self (hH : H ∘ₗ H = 1) :
    involutionMinus H ∘ₗ involutionMinus H = involutionMinus H := by
  refine LinearMap.ext fun x => ?_
  simp only [involutionMinus, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    map_sub, map_smul, apply_apply_of_comp_self hH, one_apply_eq_self]
  module

theorem involutionPlus_comp_involutionMinus (hH : H ∘ₗ H = 1) :
    involutionPlus H ∘ₗ involutionMinus H = 0 := by
  refine LinearMap.ext fun x => ?_
  simp only [involutionPlus, involutionMinus, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, map_sub, map_smul,
    apply_apply_of_comp_self hH, one_apply_eq_self, LinearMap.zero_apply]
  module

theorem involutionMinus_comp_involutionPlus (hH : H ∘ₗ H = 1) :
    involutionMinus H ∘ₗ involutionPlus H = 0 := by
  refine LinearMap.ext fun x => ?_
  simp only [involutionPlus, involutionMinus, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, map_add, map_smul,
    apply_apply_of_comp_self hH, one_apply_eq_self, LinearMap.zero_apply]
  module

/-- **The decomposition along an involution**: `X = range P ⊕ range Q`. -/
theorem isCompl_range_involutionPlus_involutionMinus (hH : H ∘ₗ H = 1) :
    IsCompl (LinearMap.range (involutionPlus H)) (LinearMap.range (involutionMinus H)) := by
  have hP : IsIdempotentElem (involutionPlus H) := involutionPlus_comp_self hH
  have hQ : involutionMinus H = 1 - involutionPlus H := by
    rw [← involutionPlus_add_involutionMinus H, add_sub_cancel_left]
  rw [hQ, ← LinearMap.IsIdempotentElem.ker_eq_range_one_sub hP]
  exact LinearMap.IsIdempotentElem.isCompl hP

end Involution

end ClassicalAnalysis

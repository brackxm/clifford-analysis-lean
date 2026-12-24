/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicDiracWeyl
public import ClassicalAnalysis.Operator.CirculantQuaternionInvolution

/-!
# The circulant quaternionic Dirac system in Fourier modes

[ABBDeSS12d, §3]. In a real algebra `R` with quaternion units `u = (1, i, j, k)` (`QuatUnits`), let
`D q c` (`q, c = 0, …, 3`) be sixteen elements, to be read as `∂_{X_q} g_c` for the first column
`g` of a circulant `4 × 4` matrix. The column `a` of `𝒟ᵀG` is `(1/16)` times
`∑_c ∑_q ε(c − a, q) u_q D q c` (`QuatUnits.colSys qSign`), the column `a` of the Hermitean
conjugate of `G𝒟ᵀ` is `−(1/16)` times `∑_c ∑_q σ(c − a, q) u_q D q c` (`QuatUnits.colSys
qSignBar`). With the `j`-Fourier transform `ĝ m = ∑_c j^{mc} g_c` (left multiplication by `j`,
`QuatUnits.jL`, and `jFourier` of `ClassicalAnalysis/Operator/CirculantQuaternionInvolution.lean`)
and the **modes**

  `N₀ = (D 0)^ 0`, `N₁ = (D 1 − D 3)^ 1`, `N₂ = (D 2)^ 2`, `N₃ = (D 1 + D 3)^ 3`

(`QuatUnits.modes`), the Fourier transform of either system is a unit multiple of the modes
(`jFourier_colSys_qSign`, `jFourier_colSys_qSignBar`): `4N₀`, `2(i + k)N₃`, `4jN₂`, `2(i − k)N₁`,
resp. their negatives for `m ≠ 0`. Since `(i ± k)² = −2`, **both systems vanish iff the four modes
vanish** (`colSys_qSign_eq_zero_iff`, `colSys_qSignBar_eq_zero_iff`). For `D q c = ∂_{X_q} g_c`
the modes are `∂_{X₀} ĝ₀`, `(∂_{X₁} − ∂_{X₃}) ĝ₁`, `∂_{X₂} ĝ₂`, `(∂_{X₁} + ∂_{X₃}) ĝ₃`: a circulant
matrix is Q-Hermitean monogenic iff its Fourier modes are monogenic for the four Fourier operators
`∂_{P_m}` of [ABBDeSS13, §4].
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace QuatUnits

variable {R : Type*} [Ring R] (Q : QuatUnits R)

private theorem u_mul_u_mul (r q : Fin 4) (x : R) :
    Q.u r * (Q.u q * x) = qMulSign r q • (Q.u (qMulIdx r q) * x) := by
  rw [← mul_assoc, Q.u_mul_u, smul_mul_assoc]

private theorem qj_eq : Q.qj = Q.u 2 := rfl

variable [Algebra ℝ R]

/-- Left multiplication by `j`, real-linear. -/
def jL : R →ₗ[ℝ] R := LinearMap.mulLeft ℝ Q.qj

theorem jL_apply (x : R) : Q.jL x = Q.qj * x := rfl

theorem jL_comp_jL : Q.jL ∘ₗ Q.jL = -1 := by
  refine LinearMap.ext fun x => ?_
  simp [jL, ← mul_assoc, Q.qj_sq]

/-- **The circulant column system** `∑_c ∑_q τ(c − a, q) u_q D q c`, for a sign table `τ`. -/
def colSys (τ : Fin 4 → Fin 4 → ℤ) (D : Fin 4 → Fin 4 → R) (a : Fin 4) : R :=
  ∑ c, ∑ q, τ (c - a) q • (Q.u q * D q c)

/-- The data of the modes: `D 0`, `D 1 − D 3`, `D 2`, `D 1 + D 3`. -/
def modeData (D : Fin 4 → Fin 4 → R) : Fin 4 → Fin 4 → R :=
  ![D 0, D 1 - D 3, D 2, D 1 + D 3]

/-- **The modes** `N_m = (modeData D m)^ m`. -/
def modes (D : Fin 4 → Fin 4 → R) (m : Fin 4) : R :=
  jFourier Q.jL (modeData D m) m

private theorem jL_u_mul (q : Fin 4) (x : R) :
    Q.jL (Q.u q * x) = qMulSign 2 q • (Q.u (qMulIdx 2 q) * x) := by
  rw [jL_apply, qj_eq, u_mul_u_mul]

private theorem jL_apply' (x : R) : Q.jL x = Q.u 2 * x := rfl

private theorem jL_sub (x y : R) : Q.jL (x - y) = Q.jL x - Q.jL y := map_sub _ _ _

private theorem jL_add (x y : R) : Q.jL (x + y) = Q.jL x + Q.jL y := map_add _ _ _

private theorem jL_zsmul (k : ℤ) (x : R) : Q.jL (k • x) = k • Q.jL x := map_zsmul _ _ _

private theorem jFourier_colSys_qSign_0 (D : Fin 4 → Fin 4 → R) :
    jFourier Q.jL (Q.colSys qSign D) 0 = (4 : ℤ) • Q.modes D 0 := by
  simp only [jFourier_apply, colSys, modes, modeData, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceSub, Fin.reduceMul, Matrix.cons_val, qSign, jPow,
    one_apply_eq_self, map_add, smul_add, map_neg, neg_smul, one_smul, u_zero, one_mul]
  abel

private theorem jFourier_colSys_qSign_1 (D : Fin 4 → Fin 4 → R) :
    jFourier Q.jL (Q.colSys qSign D) 1 = (2 : ℤ) • ((Q.u 1 + Q.u 3) * Q.modes D 3) := by
  simp only [jFourier_apply, colSys, modes, modeData, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceSub, Fin.reduceMul, Matrix.cons_val, qSign, jPow,
    one_apply_eq_self, LinearMap.neg_apply, map_add, add_mul, mul_add, u_mul_u_mul, qMulSign,
    qMulIdx, smul_add, smul_neg, map_neg, neg_smul, one_smul, u_zero, one_mul, Pi.add_apply,
    mul_neg, jL_apply']
  abel

private theorem jFourier_colSys_qSign_2 (D : Fin 4 → Fin 4 → R) :
    jFourier Q.jL (Q.colSys qSign D) 2 = (4 : ℤ) • (Q.u 2 * Q.modes D 2) := by
  simp only [jFourier_apply, colSys, modes, modeData, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceSub, Fin.reduceMul, Matrix.cons_val, qSign, jPow,
    one_apply_eq_self, LinearMap.neg_apply, map_add, mul_add, smul_add, smul_neg, map_neg, neg_smul,
    one_smul, u_zero, one_mul, mul_neg]
  abel

private theorem jFourier_colSys_qSign_3 (D : Fin 4 → Fin 4 → R) :
    jFourier Q.jL (Q.colSys qSign D) 3 = (2 : ℤ) • ((Q.u 1 - Q.u 3) * Q.modes D 1) := by
  simp only [jFourier_apply, colSys, modes, modeData, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceSub, Fin.reduceMul, Matrix.cons_val, qSign, jPow,
    one_apply_eq_self, LinearMap.neg_apply, map_add, sub_mul, mul_add, mul_sub, u_mul_u_mul,
    qMulSign, qMulIdx, smul_add, smul_sub, smul_neg, map_neg, neg_smul, one_smul, u_zero, one_mul,
    Pi.sub_apply, mul_neg, jL_apply']
  abel

private theorem jFourier_colSys_qSignBar_0 (D : Fin 4 → Fin 4 → R) :
    jFourier Q.jL (Q.colSys qSignBar D) 0 = (4 : ℤ) • Q.modes D 0 := by
  simp only [jFourier_apply, colSys, modes, modeData, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceSub, Fin.reduceMul, Matrix.cons_val, qSignBar, qSign, ite_false,
    Fin.reduceEq, neg_neg, jPow, one_apply_eq_self, map_add, smul_add, map_neg, neg_smul, one_smul,
    u_zero, one_mul]
  abel_nf

private theorem jFourier_colSys_qSignBar_1 (D : Fin 4 → Fin 4 → R) :
    jFourier Q.jL (Q.colSys qSignBar D) 1 = (-2 : ℤ) • ((Q.u 1 + Q.u 3) * Q.modes D 3) := by
  simp only [jFourier_apply, colSys, modes, modeData, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceSub, Fin.reduceMul, Matrix.cons_val, qSignBar, qSign, ite_false,
    Fin.reduceEq, neg_neg, jPow, one_apply_eq_self, LinearMap.neg_apply, map_add, add_mul, mul_add,
    u_mul_u_mul, qMulSign, qMulIdx, smul_add, smul_neg, map_neg, neg_smul, one_smul, u_zero,
    one_mul, Pi.add_apply, mul_neg, jL_apply']
  abel

private theorem jFourier_colSys_qSignBar_2 (D : Fin 4 → Fin 4 → R) :
    jFourier Q.jL (Q.colSys qSignBar D) 2 = (-4 : ℤ) • (Q.u 2 * Q.modes D 2) := by
  simp only [jFourier_apply, colSys, modes, modeData, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceSub, Fin.reduceMul, Matrix.cons_val, qSignBar, qSign, ite_false,
    Fin.reduceEq, neg_neg, jPow, one_apply_eq_self, LinearMap.neg_apply, map_add, mul_add, smul_add,
    smul_neg, map_neg, neg_smul, one_smul, u_zero, one_mul, mul_neg]
  abel

private theorem jFourier_colSys_qSignBar_3 (D : Fin 4 → Fin 4 → R) :
    jFourier Q.jL (Q.colSys qSignBar D) 3 = (-2 : ℤ) • ((Q.u 1 - Q.u 3) * Q.modes D 1) := by
  simp only [jFourier_apply, colSys, modes, modeData, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.reduceSub, Fin.reduceMul, Matrix.cons_val, qSignBar, qSign, ite_false,
    Fin.reduceEq, neg_neg, jPow, one_apply_eq_self, LinearMap.neg_apply, map_add, sub_mul, mul_add,
    mul_sub, u_mul_u_mul, qMulSign, qMulIdx, smul_add, smul_sub, smul_neg, map_neg, neg_smul,
    one_smul, u_zero, one_mul, Pi.sub_apply, mul_neg, jL_apply']
  abel

private theorem zsmul_eq_zero_iff {k : ℤ} (hk : k ≠ 0) {x : R} : k • x = 0 ↔ x = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℝ]
  exact smul_eq_zero_iff_right (by exact_mod_cast hk)

omit [Algebra ℝ R] in
private theorem u_add_u_mul_self : (Q.u 1 + Q.u 3) * (Q.u 1 + Q.u 3) = -(2 : ℤ) • (1 : R) := by
  simp only [add_mul, mul_add, Q.u_mul_u, qMulSign, qMulIdx, Matrix.cons_val, Fin.isValue, u_zero]
  abel

omit [Algebra ℝ R] in
private theorem u_sub_u_mul_self : (Q.u 1 - Q.u 3) * (Q.u 1 - Q.u 3) = -(2 : ℤ) • (1 : R) := by
  simp only [sub_mul, mul_sub, Q.u_mul_u, qMulSign, qMulIdx, Matrix.cons_val, Fin.isValue, u_zero]
  abel

omit [Algebra ℝ R] in
private theorem u_two_mul_self : Q.u 2 * Q.u 2 = -(1 : ℤ) • (1 : R) := by
  simp only [Q.u_mul_u, qMulSign, qMulIdx, Matrix.cons_val, Fin.isValue, u_zero]

/-- Cancelling a unit `U` with `U² = −c`, `c ≠ 0`, from `k • (U x) = 0`, `k ≠ 0`. -/
private theorem eq_zero_of_zsmul_mul {U x : R} {c k : ℤ} (hU : U * U = -c • (1 : R)) (hc : c ≠ 0)
    (hk : k ≠ 0) (h : k • (U * x) = 0) : x = 0 := by
  have h1 : U * x = 0 := (zsmul_eq_zero_iff hk).1 h
  have h2 : U * (U * x) = -c • x := by rw [← mul_assoc, hU, smul_mul_assoc, one_mul]
  rw [h1, mul_zero, eq_comm, neg_smul, neg_eq_zero] at h2
  exact (zsmul_eq_zero_iff hc).1 h2

private theorem modes_eq_zero_of {D : Fin 4 → Fin 4 → R} {k₀ k₁ k₂ k₃ : ℤ}
    (hk₀ : k₀ ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    (h₀ : k₀ • Q.modes D 0 = 0) (h₁ : k₁ • ((Q.u 1 + Q.u 3) * Q.modes D 3) = 0)
    (h₂ : k₂ • (Q.u 2 * Q.modes D 2) = 0) (h₃ : k₃ • ((Q.u 1 - Q.u 3) * Q.modes D 1) = 0)
    (m : Fin 4) : Q.modes D m = 0 := by
  fin_cases m
  · exact (zsmul_eq_zero_iff hk₀).1 h₀
  · exact eq_zero_of_zsmul_mul Q.u_sub_u_mul_self (by norm_num) hk₃ h₃
  · exact eq_zero_of_zsmul_mul Q.u_two_mul_self (by norm_num) hk₂ h₂
  · exact eq_zero_of_zsmul_mul Q.u_add_u_mul_self (by norm_num) hk₁ h₁

private theorem colSys_eq_zero_of {τ : Fin 4 → Fin 4 → ℤ} {D : Fin 4 → Fin 4 → R}
    (h : ∀ m, jFourier Q.jL (Q.colSys τ D) m = 0) (a : Fin 4) : Q.colSys τ D a = 0 := by
  rw [eq_sum_jFourier Q.jL_comp_jL (Q.colSys τ D) a]
  simp [h]

/-- **The `𝒟ᵀ` system decouples into the modes**: `∑_c ∑_q ε(c − a, q) u_q D q c = 0` for all
`a` iff the four modes vanish. -/
theorem colSys_qSign_eq_zero_iff (D : Fin 4 → Fin 4 → R) :
    (∀ a, Q.colSys qSign D a = 0) ↔ ∀ m, Q.modes D m = 0 := by
  constructor
  · intro h
    have hF : ∀ m, jFourier Q.jL (Q.colSys qSign D) m = 0 := fun m => by
      rw [show Q.colSys qSign D = 0 from funext h, map_zero, Pi.zero_apply]
    refine Q.modes_eq_zero_of (k₀ := 4) (k₁ := 2) (k₂ := 4) (k₃ := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · rw [← jFourier_colSys_qSign_0]; exact hF 0
    · rw [← jFourier_colSys_qSign_1]; exact hF 1
    · rw [← jFourier_colSys_qSign_2]; exact hF 2
    · rw [← jFourier_colSys_qSign_3]; exact hF 3
  · intro h
    refine Q.colSys_eq_zero_of fun m => ?_
    fin_cases m
    · show jFourier Q.jL (Q.colSys qSign D) 0 = 0
      rw [jFourier_colSys_qSign_0, h 0, smul_zero]
    · show jFourier Q.jL (Q.colSys qSign D) 1 = 0
      rw [jFourier_colSys_qSign_1, h 3, mul_zero, smul_zero]
    · show jFourier Q.jL (Q.colSys qSign D) 2 = 0
      rw [jFourier_colSys_qSign_2, h 2, mul_zero, smul_zero]
    · show jFourier Q.jL (Q.colSys qSign D) 3 = 0
      rw [jFourier_colSys_qSign_3, h 1, mul_zero, smul_zero]

/-- **The conjugate system decouples into the same modes**: `∑_c ∑_q σ(c − a, q) u_q D q c = 0`
for all `a` iff the four modes vanish. -/
theorem colSys_qSignBar_eq_zero_iff (D : Fin 4 → Fin 4 → R) :
    (∀ a, Q.colSys qSignBar D a = 0) ↔ ∀ m, Q.modes D m = 0 := by
  constructor
  · intro h
    have hF : ∀ m, jFourier Q.jL (Q.colSys qSignBar D) m = 0 := fun m => by
      rw [show Q.colSys qSignBar D = 0 from funext h, map_zero, Pi.zero_apply]
    refine Q.modes_eq_zero_of (k₀ := 4) (k₁ := -2) (k₂ := -4) (k₃ := -2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · rw [← jFourier_colSys_qSignBar_0]; exact hF 0
    · rw [← jFourier_colSys_qSignBar_1]; exact hF 1
    · rw [← jFourier_colSys_qSignBar_2]; exact hF 2
    · rw [← jFourier_colSys_qSignBar_3]; exact hF 3
  · intro h
    refine Q.colSys_eq_zero_of fun m => ?_
    fin_cases m
    · show jFourier Q.jL (Q.colSys qSignBar D) 0 = 0
      rw [jFourier_colSys_qSignBar_0, h 0, smul_zero]
    · show jFourier Q.jL (Q.colSys qSignBar D) 1 = 0
      rw [jFourier_colSys_qSignBar_1, h 3, mul_zero, smul_zero]
    · show jFourier Q.jL (Q.colSys qSignBar D) 2 = 0
      rw [jFourier_colSys_qSignBar_2, h 2, mul_zero, smul_zero]
    · show jFourier Q.jL (Q.colSys qSignBar D) 3 = 0
      rw [jFourier_colSys_qSignBar_3, h 1, mul_zero, smul_zero]

end QuatUnits

end ClassicalAnalysis

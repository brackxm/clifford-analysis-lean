/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianDiracWeyl
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The quaternionic Hermitean Dirac operators in a Dirac–Weyl system

[ABBDeSS12c, §§2–3]. On `ℝ^{4n}` (`Fin (4 * n + 4)`, the paper's `n` being `n + 1`, the index
`4l + t` the paper's `e_{4l+t+1}`), the three twisted vector variables `X_r = ∑ₐ eₐ (M_r x)ₐ` and
Dirac operators `∂_{X_r} = ∑ₐ eₐ ∑_b (M_r)ₐ_b ∂_b` of the paper are those of the block matrices
`M_r = 1 ⊗ B_r` (`quatStructure`), `B₁ x = (x₂, −x₁, −x₄, x₃)`, `B₂ x = (x₃, x₄, −x₁, −x₂)`,
`B₃ x = (x₄, −x₃, x₂, −x₁)` on each block (`quatBlock`), `M₀ = 1`; this file proves, Clifford-free:

* the twisted operators `twistOp F M = ∑ₐ Gₐ ∑_b M_{ab} F_b` of a Dirac–Weyl system (`twistPos`,
  `twistDirac`), with the anticommutator `{∂_M, ∂_N} = −∑_{bc} (MᵀN + NᵀM)_{bc} ∂_b ∂_c`
  (`twistOp_anticomm`), hence `∂_M² = −Δ`, `X_M² = −|X|²` for `MᵀM = 1` and `{∂_M, ∂_N} = 0`,
  `{X_M, X_N} = 0` for `MᵀN + NᵀM = 0` (`twistDirac_sq`, `twistPos_sq`, `twistDirac_anticomm`,
  `twistPos_anticomm`);
* the blocks: orthogonal, `B_r² = −1` (`r ≥ 1`), pairwise `B_rᵀB_q + B_qᵀB_r = 0` and
  `B_r B_qᵀ + B_q B_rᵀ = 0`, the quaternion relations `B₁B₂ = B₃`, `B₂B₃ = B₁`, `B₃B₁ = B₂`
  (`quatBlock_*`), and the same for `M_r` (`quatStructure_*`);
* the sign table `ε(s, q)` of `Z_s = X₀ ± i X₁ ± j X₂ ± k X₃` (`qSign`), its partner `σ(s, q)` of
  the kernels `𝓔_s = E₀ ∓ i E₁ ∓ j E₂ ∓ k E₃` (`qSignBar`), the quaternion units
  `u = (1, i, j, k)` of a ring (`QuatUnits`, `QuatUnits.u`) and **the algebraic core of the
  circulant `4 × 4` calculus** (`QuatUnits.sum_patA`, `QuatUnits.sum_patB`): for elements
  `T r q` with `T r r = d` and `T r q + T q r = 0` (`r ≠ q`),
  `∑_c ∑_{r,q} σ(a − c, r) ε(b − c, q) u_r u_q T r q = 16 δ_{ab} d` and
  `∑_c ∑_{r,q} ε(c − a, r) σ(c − b, q) u_r u_q T r q = 16 δ_{ab} d` — the computation behind
  Proposition 1 (`𝒟ᵀ𝓔 = δ`), Theorem 2 and the identities `∑ Z_r Z_r† = 16|X|²`,
  `Δ = 16 ∑ ∂_{Z_r} ∂_{Z_r}†`, `16 𝒟ᵀ𝒟† = diag(Δ)`;
* a quaternionic Dirac–Weyl system (`QuaternionicDiracWeylSystem`: a Dirac–Weyl system with
  quaternion units commuting with `Gₐ`, `Xₐ`, `Dₐ`), its variables `Z_s`, `Z_s†` and operators
  `∂_{Z_s}`, `∂_{Z_s}†` (`hZ`, `hZDagger`, `hDZ`, `hDZDagger`), and the identities
  `∑ Z_s Z_s† = ∑ Z_s† Z_s = 16 |X|²` (`sum_hZ_mul_hZDagger`, `sum_hZDagger_mul_hZ`),
  `16 ∑ ∂_{Z_s} ∂_{Z_s}† = 16 ∑ ∂_{Z_s}† ∂_{Z_s} = Δ` (`sum_hDZ_mul_hDZDagger`, …) and
  `16 ∑_c ∂_{Z_{c−a}} ∂_{Z_{c−b}}† = δ_{ab} Δ` (`circ_hDZ_mul_hDZDagger`);
* the realization: any Dirac–Weyl system over a real algebra `R` gives a quaternionic one over
  `R ⊗ ℍ`, with `i = 1 ⊗ i`, `j = 1 ⊗ j` (`DiracWeylSystem.quaternionic`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Quaternion

namespace ClassicalAnalysis

/-! ## Sign tables -/

/-- **The sign table of `Z_s`**: `Z_s = ∑_q ε(s, q) u_q X_q`, `u = (1, i, j, k)` [ABBDeSS12c, p. 5],
`Z₀ = X₀ + iX₁ + jX₂ + kX₃`, `Z₁ = X₀ + iX₁ − jX₂ − kX₃`, `Z₂ = X₀ − iX₁ + jX₂ − kX₃`,
`Z₃ = X₀ − iX₁ − jX₂ + kX₃`. -/
def qSign : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

/-- **The sign table of `𝓔_s`**: `𝓔_s = ∑_q σ(s, q) u_q E_q`, `σ(s, 0) = 1`, `σ(s, q) = −ε(s, q)`
for `q ≥ 1` [ABBDeSS12c, p. 5]. -/
def qSignBar (s q : Fin 4) : ℤ := if q = 0 then qSign s q else -qSign s q

/-- The signs of the products of the units: `u_r u_q = qMulSign r q · u_{qMulIdx r q}`. -/
def qMulSign : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, 1, -1, -1]]

/-- The index of the product of the units: `u_r u_q = ± u_{r ⊕ q}`. -/
def qMulIdx : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

private theorem qMulIdx_comm : ∀ r q : Fin 4, qMulIdx r q = qMulIdx q r := by decide

/-- `u_r u_r = ±1`: the product index of `r` with itself is `0`. -/
@[simp] theorem qMulIdx_self : ∀ r : Fin 4, qMulIdx r r = 0 := by decide

/-- The coefficient table `∑_c σ(a − c, r) ε(b − c, q)` of Theorem 2. -/
def patA (a b r q : Fin 4) : ℤ := ∑ c, qSignBar (a - c) r * qSign (b - c) q

/-- The coefficient table `∑_c ε(c − a, r) σ(c − b, q)` of Proposition 1. -/
def patB (a b r q : Fin 4) : ℤ := ∑ c, qSign (c - a) r * qSignBar (c - b) q

private theorem patA_symm : ∀ a b r q : Fin 4,
    patA a b r q * qMulSign r q = patA a b q r * qMulSign q r := by decide

private theorem patA_diag : ∀ a b : Fin 4,
    ∑ r, patA a b r r * qMulSign r r = if a = b then 16 else 0 := by decide

private theorem patB_symm : ∀ a b r q : Fin 4,
    patB a b r q * qMulSign r q = patB a b q r * qMulSign q r := by decide

private theorem patB_diag : ∀ a b : Fin 4,
    ∑ r, patB a b r r * qMulSign r r = if a = b then 16 else 0 := by decide

/-- The rows of `ε` are orthogonal: `∑_s ε(s, q) ε(s, q') = 4 δ_{qq'}`. -/
theorem sum_qSign_mul_qSign : ∀ q q' : Fin 4,
    ∑ s, qSign s q * qSign s q' = if q = q' then 4 else 0 := by decide

private theorem qSign_zero_right : ∀ s : Fin 4, qSign s 0 = 1 := by decide

private theorem qSign_mul_self : ∀ s q : Fin 4, qSign s q * qSign s q = 1 := by decide

/-! ## Quaternion units in a ring -/

/-- **Quaternion units in a ring**: `i² = j² = −1`, `ji = −ij`. -/
structure QuatUnits (R : Type*) [Ring R] where
  /-- The unit `i`. -/
  qi : R
  /-- The unit `j`. -/
  qj : R
  qi_sq : qi * qi = -1
  qj_sq : qj * qj = -1
  qj_qi : qj * qi = -(qi * qj)

namespace QuatUnits

variable {R : Type*} [Ring R] (Q : QuatUnits R)

/-- The units `u = (1, i, j, k)`, `k = ij`. -/
def u : Fin 4 → R := ![1, Q.qi, Q.qj, Q.qi * Q.qj]

/-- `u₀ = 1`. -/
@[simp] theorem u_zero : Q.u 0 = 1 := rfl
/-- `u₁ = i`. -/
@[simp] theorem u_one : Q.u 1 = Q.qi := rfl
/-- `u₂ = j`. -/
@[simp] theorem u_two : Q.u 2 = Q.qj := rfl
/-- `u₃ = ij`. -/
@[simp] theorem u_three : Q.u 3 = Q.qi * Q.qj := rfl

private theorem qi_qi_mul (x : R) : Q.qi * (Q.qi * x) = -x := by
  rw [← mul_assoc, Q.qi_sq, neg_one_mul]

private theorem qj_qi_mul (x : R) : Q.qj * (Q.qi * x) = -(Q.qi * (Q.qj * x)) := by
  rw [← mul_assoc, Q.qj_qi, neg_mul, mul_assoc]

/-- **The multiplication table of the units**: `u_r u_q = ± u_{r ⊕ q}`. -/
theorem u_mul_u (r q : Fin 4) : Q.u r * Q.u q = qMulSign r q • Q.u (qMulIdx r q) := by
  fin_cases r <;> fin_cases q <;>
    simp [u, qMulSign, qMulIdx, mul_assoc, Q.qi_sq, Q.qj_sq, Q.qj_qi, qi_qi_mul,
      qj_qi_mul]

/-- The square of a unit: `u_r² = ±1`, the sign `qMulSign r r`. -/
theorem u_mul_u_self (r : Fin 4) : Q.u r * Q.u r = qMulSign r r • (1 : R) := by
  rw [u_mul_u]; fin_cases r <;> rfl

/-- **The pairing lemma**: if the integer weights satisfy `W r q ± = W q r ±` (with the signs of
`u_r u_q`, `u_q u_r`), `T r r = d` and `T q r = −T r q`, then
`∑_{r,q} W r q u_r u_q T r q = (∑_r W r r u_r²) d`. -/
theorem sum_sum_zsmul_u_mul (W : Fin 4 → Fin 4 → ℤ) (T : Fin 4 → Fin 4 → R) (d : R)
    (hd : ∀ r, T r r = d) (hT : ∀ r q, r ≠ q → T q r = -T r q)
    (hW : ∀ r q, W r q * qMulSign r q = W q r * qMulSign q r) :
    ∑ r, ∑ q, W r q • (Q.u r * Q.u q * T r q) = (∑ r, W r r * qMulSign r r) • d := by
  have e : ∀ r q, W r q • (Q.u r * Q.u q * T r q) =
      (W r q * qMulSign r q) • (Q.u (qMulIdx r q) * T r q) := fun r q => by
    rw [Q.u_mul_u, smul_mul_assoc, smul_smul]
  simp only [e]
  simp only [Fin.sum_univ_four]
  rw [← hW 0 1, ← hW 0 2, ← hW 0 3, ← hW 1 2, ← hW 1 3, ← hW 2 3,
    hT 0 1 (by decide), hT 0 2 (by decide), hT 0 3 (by decide), hT 1 2 (by decide),
    hT 1 3 (by decide), hT 2 3 (by decide), hd 0, hd 1, hd 2, hd 3]
  rw [qMulIdx_comm 1 0, qMulIdx_comm 2 0, qMulIdx_comm 3 0, qMulIdx_comm 2 1,
    qMulIdx_comm 3 1, qMulIdx_comm 3 2]
  simp only [qMulIdx_self, u_zero, one_mul, mul_neg, smul_neg, add_smul]
  abel

/-- **The algebraic core of Theorem 2**: for `T r r = d` and `T q r = −T r q`,
`∑_c ∑_{r,q} σ(a − c, r) ε(b − c, q) u_r u_q T r q = 16 δ_{ab} d`. -/
theorem sum_patA (T : Fin 4 → Fin 4 → R) (d : R) (hd : ∀ r, T r r = d)
    (hT : ∀ r q, r ≠ q → T q r = -T r q) (a b : Fin 4) :
    ∑ c, ∑ r, ∑ q, (qSignBar (a - c) r * qSign (b - c) q) • (Q.u r * Q.u q * T r q) =
      if a = b then (16 : ℤ) • d else 0 := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin 4) (s := univ) (t := univ)
    (f := fun c q => (qSignBar (a - c) _ * qSign (b - c) q) • (Q.u _ * Q.u q * T _ q))]
  simp_rw [← Finset.sum_smul]
  have h := Q.sum_sum_zsmul_u_mul (patA a b) T d hd hT (patA_symm a b)
  simp only [patA] at h
  have h2 := patA_diag a b
  simp only [patA] at h2
  rw [h, h2]
  split_ifs <;> simp

/-- **The algebraic core of Proposition 1**: for `T r r = d` and `T q r = −T r q`,
`∑_c ∑_{r,q} ε(c − a, r) σ(c − b, q) u_r u_q T r q = 16 δ_{ab} d`. -/
theorem sum_patB (T : Fin 4 → Fin 4 → R) (d : R) (hd : ∀ r, T r r = d)
    (hT : ∀ r q, r ≠ q → T q r = -T r q) (a b : Fin 4) :
    ∑ c, ∑ r, ∑ q, (qSign (c - a) r * qSignBar (c - b) q) • (Q.u r * Q.u q * T r q) =
      if a = b then (16 : ℤ) • d else 0 := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin 4) (s := univ) (t := univ)
    (f := fun c q => (qSign (c - a) _ * qSignBar (c - b) q) • (Q.u _ * Q.u q * T _ q))]
  simp_rw [← Finset.sum_smul]
  have h := Q.sum_sum_zsmul_u_mul (patB a b) T d hd hT (patB_symm a b)
  simp only [patB] at h
  have h2 := patB_diag a b
  simp only [patB] at h2
  rw [h, h2]
  split_ifs <;> simp

end QuatUnits

/-! ## The twisted operators of a Dirac–Weyl system -/

namespace DiracWeylSystem

section Twist

variable {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ} (S : DiracWeylSystem R m)

/-- **The twisted operator** `∑ₐ Gₐ ∑_b M_{ab} F_b` of a family `F` (the coordinates or the partial
derivatives) and a real matrix `M`. -/
def twistOp (F : Fin m → R) (M : Matrix (Fin m) (Fin m) ℝ) : R := ∑ a, S.G a * ∑ b, M a b • F b

/-- **The twisted vector variable** `X_M = ∑ₐ eₐ (M x)ₐ`. -/
def twistPos (M : Matrix (Fin m) (Fin m) ℝ) : R := S.twistOp S.X M

/-- **The twisted Dirac operator** `∂_M = ∑ₐ eₐ ∑_b M_{ab} ∂_b`. -/
def twistDirac (M : Matrix (Fin m) (Fin m) ℝ) : R := S.twistOp S.D M

private theorem sum_P_mul_P {F : Fin m → R} (hF : ∀ i j, F i * F j = F j * F i)
    (M N : Matrix (Fin m) (Fin m) ℝ) :
    (2 : R) * ∑ a, (∑ b, M a b • F b) * (∑ c, N a c • F c) =
      ∑ b, ∑ c, (M.transpose * N + N.transpose * M) b c • (F b * F c) := by
  have e1 : ∑ a, (∑ b, M a b • F b) * (∑ c, N a c • F c) =
      ∑ b, ∑ c, (M.transpose * N) b c • (F b * F c) := by
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have e2 : ∑ b, ∑ c, (N.transpose * M) b c • (F b * F c) =
      ∑ b, ∑ c, (M.transpose * N) b c • (F b * F c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hF, ← Matrix.transpose_apply (N.transpose * M), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [e1, two_mul]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, e2]

/-- **The anticommutator of twisted operators**:
`∂_M ∂_N + ∂_N ∂_M = −2 ∑ₐ (∑_b M_{ab} F_b)(∑_c N_{ac} F_c) = −∑_{bc} (MᵀN + NᵀM)_{bc} F_b F_c`
for commuting `F_b` commuting with the generators. -/
theorem twistOp_anticomm {F : Fin m → R} (hF : ∀ i j, F i * F j = F j * F i)
    (hGF : ∀ i j, S.G i * F j = F j * S.G i) (M N : Matrix (Fin m) (Fin m) ℝ) :
    S.twistOp F M * S.twistOp F N + S.twistOp F N * S.twistOp F M =
      -∑ b, ∑ c, (M.transpose * N + N.transpose * M) b c • (F b * F c) := by
  have hc : ∀ (P : Fin m → ℝ) (k : Fin m), (∑ b, P b • F b) * S.G k =
      S.G k * ∑ b, P b • F b := fun P k => by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hGF]
  have hpq : ∀ (P Q : Fin m → ℝ), (∑ b, P b • F b) * (∑ c, Q c • F c) =
      (∑ c, Q c • F c) * (∑ b, P b • F b) := fun P Q => by
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm, hF]
  have key := sum_mul_sum_anticomm S.G S.G (fun j => ∑ b, M j b • F b)
    (fun k => ∑ c, N k c • F c) (fun j k => hc (M j) k) (fun j k => hc (N k) j)
    (fun j k => hpq (M j) (N k))
  beta_reduce at key
  rw [twistOp, twistOp, key, ← sum_P_mul_P hF M N]
  simp only [S.G_mul_G_add, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, neg_mul,
    Finset.sum_neg_distrib]

/-- **`X_M² = −∑ F_b²`** for an orthogonal `M`, `MᵀM = 1`. -/
private theorem twistOp_sq {F : Fin m → R} (hF : ∀ i j, F i * F j = F j * F i)
    (hGF : ∀ i j, S.G i * F j = F j * S.G i) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.transpose * M = 1) : S.twistOp F M * S.twistOp F M = -∑ b, F b * F b := by
  have h := S.twistOp_anticomm hF hGF M M
  have hs : ∑ b, ∑ c, ((1 : Matrix (Fin m) (Fin m) ℝ) + 1) b c • (F b * F c) =
      (2 : ℝ) • ∑ b, F b * F b := by
    simp only [Matrix.add_apply, Matrix.one_apply, add_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, two_smul]
  rw [hM, hs] at h
  calc S.twistOp F M * S.twistOp F M =
      (1 / 2 : ℝ) • (S.twistOp F M * S.twistOp F M + S.twistOp F M * S.twistOp F M) := by
        rw [← two_smul ℝ, smul_smul]; norm_num
    _ = -∑ b, F b * F b := by rw [h, smul_neg, smul_smul]; norm_num

/-- **`{X_M, X_N} = 0`** for `MᵀN + NᵀM = 0`. -/
private theorem twistOp_anticomm_eq_zero {F : Fin m → R} (hF : ∀ i j, F i * F j = F j * F i)
    (hGF : ∀ i j, S.G i * F j = F j * S.G i) {M N : Matrix (Fin m) (Fin m) ℝ}
    (hMN : M.transpose * N + N.transpose * M = 0) :
    S.twistOp F M * S.twistOp F N + S.twistOp F N * S.twistOp F M = 0 := by
  rw [S.twistOp_anticomm hF hGF M N, hMN]
  simp

/-- **`X_M² = −|X|²`** for `MᵀM = 1`. -/
theorem twistPos_sq {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.transpose * M = 1) :
    S.twistPos M * S.twistPos M = -S.normSq :=
  S.twistOp_sq S.X_comm S.G_X hM

/-- **`∂_M² = −Δ`** for `MᵀM = 1`. -/
theorem twistDirac_sq {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.transpose * M = 1) :
    S.twistDirac M * S.twistDirac M = -S.laplacian :=
  S.twistOp_sq S.D_comm S.G_D hM

/-- **`{X_M, X_N} = 0`** for `MᵀN + NᵀM = 0`. -/
theorem twistPos_anticomm {M N : Matrix (Fin m) (Fin m) ℝ}
    (hMN : M.transpose * N + N.transpose * M = 0) :
    S.twistPos M * S.twistPos N + S.twistPos N * S.twistPos M = 0 :=
  S.twistOp_anticomm_eq_zero S.X_comm S.G_X hMN

/-- **`{∂_M, ∂_N} = 0`** for `MᵀN + NᵀM = 0`. -/
theorem twistDirac_anticomm {M N : Matrix (Fin m) (Fin m) ℝ}
    (hMN : M.transpose * N + N.transpose * M = 0) :
    S.twistDirac M * S.twistDirac N + S.twistDirac N * S.twistDirac M = 0 :=
  S.twistOp_anticomm_eq_zero S.D_comm S.G_D hMN

private theorem twistPos_one : S.twistPos 1 = S.pos := by
  simp [twistPos, twistOp, Matrix.one_apply, pos]

/-- With the identity matrix the twisted Dirac operator is the Dirac operator. -/
theorem twistDirac_one : S.twistDirac 1 = S.dirac := by
  simp [twistDirac, twistOp, Matrix.one_apply, dirac]

end Twist

end DiracWeylSystem

/-! ## The quaternionic structure matrices -/

/-- **The `4 × 4` blocks** over `ℤ`: `B₀ = 1`, `B₁ x = (x₂, −x₁, −x₄, x₃)`,
`B₂ x = (x₃, x₄, −x₁, −x₂)`, `B₃ x = (x₄, −x₃, x₂, −x₁)` [ABBDeSS12c, p. 4]. -/
def quatBlockZ : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ := ![1,
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0],
  !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]

private theorem quatBlockZ_transpose_mul_self :
    ∀ r : Fin 4, (quatBlockZ r).transpose * quatBlockZ r = 1 := by decide

private theorem quatBlockZ_mul_transpose_self :
    ∀ r : Fin 4, quatBlockZ r * (quatBlockZ r).transpose = 1 := by decide

private theorem quatBlockZ_transpose_mul_add : ∀ r q : Fin 4, r ≠ q →
    (quatBlockZ r).transpose * quatBlockZ q + (quatBlockZ q).transpose * quatBlockZ r = 0 := by
  decide

private theorem quatBlockZ_mul_transpose_add : ∀ r q : Fin 4, r ≠ q →
    quatBlockZ r * (quatBlockZ q).transpose + quatBlockZ q * (quatBlockZ r).transpose = 0 := by
  decide

private theorem quatBlockZ_sq : ∀ r : Fin 4, r ≠ 0 → quatBlockZ r * quatBlockZ r = -1 := by decide

/-- The quaternion relations `B₁B₂ = B₃`, `B₂B₃ = B₁`, `B₃B₁ = B₂`. -/
private theorem quatBlockZ_quaternion :
    quatBlockZ 1 * quatBlockZ 2 = quatBlockZ 3 ∧ quatBlockZ 2 * quatBlockZ 3 = quatBlockZ 1 ∧
      quatBlockZ 3 * quatBlockZ 1 = quatBlockZ 2 := by decide

/-- **The bivector table of the sphere averages**: for every `s` and every unit index `t`,
`∑_{u_r u_q = ± u_t} σ(s, r) ε(s, q) (±) B_r B_qᵀ = 4 δ_{t0}`. -/
private theorem quatBlockZ_sphere : ∀ s t : Fin 4,
    ∑ r, ∑ q, (if qMulIdx r q = t then qSignBar s r * qSign s q * qMulSign r q else 0) •
      (quatBlockZ r * (quatBlockZ q).transpose) = if t = 0 then 4 else 0 := by decide

section Structure

variable (n : ℕ)

/-- The index `4l + t` of `ℝ^{4n}`, the paper's `e_{4l + t + 1}`. -/
def quatIndex : Fin (n + 1) × Fin 4 ≃ Fin (4 * n + 4) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem quatIndex_val (l : Fin (n + 1)) (t : Fin 4) :
    (quatIndex n (l, t) : ℕ) = 4 * l + t := by
  simp [quatIndex, finProdFinEquiv]; ring

/-- The block-diagonal embedding `B ↦ 1 ⊗ B` of the `4 × 4` integer matrices into the real
`4n × 4n` matrices, a ring homomorphism. -/
def quatBlockHom : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ :=
  ((Int.castRingHom ℝ).mapMatrix.comp
    (Matrix.reindexAlgEquiv ℤ ℤ (quatIndex n)).toRingEquiv.toRingHom).comp
  { toFun := fun B => Matrix.kronecker (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) B
    map_one' := Matrix.one_kronecker_one
    map_mul' := fun A B => by
      simp only [Matrix.kronecker]; rw [← Matrix.mul_kronecker_mul, one_mul]
    map_zero' := Matrix.kronecker_zero _
    map_add' := fun A B => Matrix.kronecker_add _ _ _ }

private theorem quatBlockHom_apply (B : Matrix (Fin 4) (Fin 4) ℤ) (l l' : Fin (n + 1))
    (t t' : Fin 4) :
    quatBlockHom n B (quatIndex n (l, t)) (quatIndex n (l', t')) =
      if l = l' then (B t t' : ℝ) else 0 := by
  simp [quatBlockHom, Matrix.one_apply]

private theorem quatBlockHom_transpose (B : Matrix (Fin 4) (Fin 4) ℤ) :
    (quatBlockHom n B).transpose = quatBlockHom n B.transpose := by
  ext i j
  simp [quatBlockHom, Matrix.one_apply, eq_comm]

/-- **The quaternionic structure matrices** `M_r = 1 ⊗ B_r` of `ℝ^{4n}`: `X_r = ∑ₐ eₐ (M_r x)ₐ`
[ABBDeSS12c, p. 4]; `M₀ = 1`. -/
def quatStructure (r : Fin 4) : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ :=
  quatBlockHom n (quatBlockZ r)

/-- `M₀ = 1`. -/
theorem quatStructure_zero : quatStructure n 0 = 1 := by
  simp [quatStructure, quatBlockZ]

/-- The entries of `M_r`: the block `B_r` on the diagonal blocks, `0` off them. -/
theorem quatStructure_apply (r : Fin 4) (l l' : Fin (n + 1)) (t t' : Fin 4) :
    quatStructure n r (quatIndex n (l, t)) (quatIndex n (l', t')) =
      if l = l' then (quatBlockZ r t t' : ℝ) else 0 :=
  quatBlockHom_apply n _ l l' t t'

/-- `M_r` is orthogonal: `M_rᵀ M_r = 1`. -/
theorem quatStructure_transpose_mul_self (r : Fin 4) :
    (quatStructure n r).transpose * quatStructure n r = 1 := by
  rw [quatStructure, quatBlockHom_transpose, ← map_mul, quatBlockZ_transpose_mul_self, map_one]

private theorem quatStructure_mul_transpose_self (r : Fin 4) :
    quatStructure n r * (quatStructure n r).transpose = 1 := by
  rw [quatStructure, quatBlockHom_transpose, ← map_mul, quatBlockZ_mul_transpose_self, map_one]

/-- `M_rᵀ M_q + M_qᵀ M_r = 0` for `r ≠ q`. -/
theorem quatStructure_transpose_mul_add {r q : Fin 4} (h : r ≠ q) :
    (quatStructure n r).transpose * quatStructure n q +
      (quatStructure n q).transpose * quatStructure n r = 0 := by
  rw [quatStructure, quatStructure, quatBlockHom_transpose, quatBlockHom_transpose, ← map_mul,
    ← map_mul, ← map_add, quatBlockZ_transpose_mul_add r q h, map_zero]

private theorem quatStructure_mul_transpose_add {r q : Fin 4} (h : r ≠ q) :
    quatStructure n r * (quatStructure n q).transpose +
      quatStructure n q * (quatStructure n r).transpose = 0 := by
  rw [quatStructure, quatStructure, quatBlockHom_transpose, quatBlockHom_transpose, ← map_mul,
    ← map_mul, ← map_add, quatBlockZ_mul_transpose_add r q h, map_zero]

/-- `M_r² = −1` for `r ≥ 1`: the `M_r` are complex structures. -/
private theorem quatStructure_sq {r : Fin 4} (h : r ≠ 0) :
    quatStructure n r * quatStructure n r = -1 := by
  rw [quatStructure, ← map_mul, quatBlockZ_sq r h, map_neg, map_one]

/-- **The quaternion relations** `M₁M₂ = M₃`, `M₂M₃ = M₁`, `M₃M₁ = M₂`. -/
private theorem quatStructure_quaternion :
    quatStructure n 1 * quatStructure n 2 = quatStructure n 3 ∧
      quatStructure n 2 * quatStructure n 3 = quatStructure n 1 ∧
        quatStructure n 3 * quatStructure n 1 = quatStructure n 2 := by
  simp only [quatStructure, ← map_mul, quatBlockZ_quaternion, and_self]

/-- **The bivector table of the sphere averages** for the `M_r`. -/
theorem quatStructure_sphere (s t : Fin 4) :
    ∑ r, ∑ q, (if qMulIdx r q = t then qSignBar s r * qSign s q * qMulSign r q else 0) •
      (quatStructure n r * (quatStructure n q).transpose) = if t = 0 then 4 else 0 := by
  have h := congrArg (quatBlockHom n) (quatBlockZ_sphere s t)
  simp only [map_sum, map_zsmul, map_mul, ← quatBlockHom_transpose] at h
  refine h.trans ?_
  split_ifs
  · exact map_ofNat _ 4
  · exact map_zero _

end Structure

/-! ## The quaternionic Dirac–Weyl system -/

/-- **A quaternionic Dirac–Weyl system**: a Dirac–Weyl system with quaternion units `i`, `j`
commuting with the generators, the coordinates and the partial derivatives. -/
structure QuaternionicDiracWeylSystem (R : Type*) [Ring R] (m : ℕ) extends DiracWeylSystem R m,
    QuatUnits R where
  qi_G : ∀ a, qi * G a = G a * qi
  qj_G : ∀ a, qj * G a = G a * qj
  qi_X : ∀ a, qi * X a = X a * qi
  qj_X : ∀ a, qj * X a = X a * qj
  qi_D : ∀ a, qi * D a = D a * qi
  qj_D : ∀ a, qj * D a = D a * qj

namespace QuaternionicDiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}
  (S : QuaternionicDiracWeylSystem R (4 * n + 4))

/-- The twisted vector variables `X_r` [ABBDeSS12c, p. 4]. -/
def hX (r : Fin 4) : R := S.twistPos (quatStructure n r)

/-- The twisted Dirac operators `∂_{X_r}` [ABBDeSS12c, p. 4]. -/
def hDX (r : Fin 4) : R := S.twistDirac (quatStructure n r)

/-- **The quaternionic Hermitean variables** `Z_s = X₀ ± iX₁ ± jX₂ ± kX₃` [ABBDeSS12c, p. 5]. -/
def hZ (s : Fin 4) : R := ∑ q, qSign s q • (S.u q * S.hX q)

/-- **Their Hermitean conjugates** `Z_s† = −X₀ ± iX₁ ± jX₂ ± kX₃`: `X_r† = −X_r`, `ū = −u`. -/
def hZDagger (s : Fin 4) : R := -∑ q, qSignBar s q • (S.u q * S.hX q)

/-- **The quaternionic Hermitean Dirac operators** `∂_{Z_s} = (1/16)(∂_{X₀} ± i∂_{X₁} ± j∂_{X₂} ±
k∂_{X₃})` [ABBDeSS12c, p. 5]. -/
def hDZ (s : Fin 4) : R := (1 / 16 : ℝ) • ∑ q, qSign s q • (S.u q * S.hDX q)

/-- **Their Hermitean conjugates** `∂_{Z_s}† = −(1/16)(∂_{X₀} ∓ i∂_{X₁} ∓ j∂_{X₂} ∓ k∂_{X₃})`. -/
def hDZDagger (s : Fin 4) : R := -((1 / 16 : ℝ) • ∑ q, qSignBar s q • (S.u q * S.hDX q))

private theorem hX_sq (r : Fin 4) : S.hX r * S.hX r = -S.normSq :=
  S.twistPos_sq (quatStructure_transpose_mul_self n r)

private theorem hX_anticomm {r q : Fin 4} (h : r ≠ q) : S.hX r * S.hX q + S.hX q * S.hX r = 0 :=
  S.twistPos_anticomm (quatStructure_transpose_mul_add n h)

/-- `∂_{X_r}² = −Δ`. -/
theorem hDX_sq (r : Fin 4) : S.hDX r * S.hDX r = -S.laplacian :=
  S.twistDirac_sq (quatStructure_transpose_mul_self n r)

/-- `{∂_{X_r}, ∂_{X_q}} = 0` for `r ≠ q`. -/
theorem hDX_anticomm {r q : Fin 4} (h : r ≠ q) : S.hDX r * S.hDX q + S.hDX q * S.hDX r = 0 :=
  S.twistDirac_anticomm (quatStructure_transpose_mul_add n h)

omit [Algebra ℝ R] in
private theorem u_commute_of {x : R} (hi : S.qi * x = x * S.qi) (hj : S.qj * x = x * S.qj)
    (q : Fin 4) : S.u q * x = x * S.u q := by
  fin_cases q
  · simp
  · exact hi
  · exact hj
  · simp only [QuatUnits.u_three, Fin.reduceFinMk]
    rw [mul_assoc, hj, ← mul_assoc, hi, mul_assoc]

private theorem twistOp_commute {F : Fin (4 * n + 4) → R} {x : R}
    (hG : ∀ a, x * S.G a = S.G a * x) (hF : ∀ a, x * F a = F a * x)
    (M : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ) :
    x * S.twistOp F M = S.twistOp F M * x := by
  simp only [DiracWeylSystem.twistOp, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, hG,
    mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc, hF]

private theorem u_hX (q r : Fin 4) : S.u q * S.hX r = S.hX r * S.u q :=
  S.u_commute_of (S.twistOp_commute S.qi_G S.qi_X _) (S.twistOp_commute S.qj_G S.qj_X _) q

private theorem u_hDX (q r : Fin 4) : S.u q * S.hDX r = S.hDX r * S.u q :=
  S.u_commute_of (S.twistOp_commute S.qi_G S.qi_D _) (S.twistOp_commute S.qj_G S.qj_D _) q

omit [Algebra ℝ R] in
/-- Products `(ε u_r A_r)(σ u_q B_q) = εσ u_r u_q A_r B_q` of combinations of elements commuting
with the units. -/
private theorem sum_mul_sum_u (A B : Fin 4 → R) (hB : ∀ q r, S.u q * A r = A r * S.u q)
    (c d : Fin 4 → ℤ) :
    (∑ r, c r • (S.u r * A r)) * (∑ q, d q • (S.u q * B q)) =
      ∑ r, ∑ q, (c r * d q) • (S.u r * S.u q * (A r * B q)) := by
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_assoc, ← mul_assoc (A r), ← hB q r, mul_assoc, mul_assoc]

omit [Algebra ℝ R] in
private theorem sum_neg_sub {f : Fin 4 → R} : ∑ c, f (0 - c) = ∑ c, f c :=
  Fintype.sum_equiv (Equiv.subLeft 0) _ _ fun _ => rfl

omit [Ring R] [Algebra ℝ R] in
private theorem smul_aux {A : Type*} [Ring A] [Algebra ℝ A] (x : A) :
    (16 : ℝ) • ((1 / 16 : ℝ) * (1 / 16)) • ((16 : ℤ) • x) = x := by
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul]; norm_num

/-- **`∑_s Z_s Z_s† = 16 |X|²`** [ABBDeSS12c, p. 5]. -/
theorem sum_hZ_mul_hZDagger : ∑ s, S.hZ s * S.hZDagger s = (16 : ℤ) • S.normSq := by
  simp only [hZ, hZDagger, mul_neg, Finset.sum_neg_distrib,
    sum_mul_sum_u S S.hX S.hX S.u_hX]
  have h := S.sum_patB (fun r q => S.hX r * S.hX q) (-S.normSq) S.hX_sq
    (fun r q h => eq_neg_of_add_eq_zero_right (S.hX_anticomm h)) 0 0
  simp only [sub_zero, ↓reduceIte, smul_neg] at h
  rw [h, neg_neg]

/-- **`∑_s Z_s† Z_s = 16 |X|²`** [ABBDeSS12c, p. 5]. -/
theorem sum_hZDagger_mul_hZ : ∑ s, S.hZDagger s * S.hZ s = (16 : ℤ) • S.normSq := by
  simp only [hZ, hZDagger, neg_mul, Finset.sum_neg_distrib,
    sum_mul_sum_u S S.hX S.hX S.u_hX]
  have h := S.sum_patA (fun r q => S.hX r * S.hX q) (-S.normSq) S.hX_sq
    (fun r q h => eq_neg_of_add_eq_zero_right (S.hX_anticomm h)) 0 0
  simp only [↓reduceIte, smul_neg] at h
  rw [sum_neg_sub (f := fun c => ∑ r, ∑ q, (qSignBar c r * qSign c q) •
    (S.u r * S.u q * (S.hX r * S.hX q)))] at h
  rw [h, neg_neg]

/-- **`16 ∑_c ∂_{Z_{c−a}} ∂_{Z_{c−b}}† = δ_{ab} Δ`**, i.e. `16 𝒟ᵀ𝒟† = diag(Δ)` [ABBDeSS12c,
p. 8], `𝒟† = (∂_{Z_{a−b}}†)`. -/
theorem circ_hDZ_mul_hDZDagger (a b : Fin 4) :
    (16 : ℝ) • ∑ c, S.hDZ (c - a) * S.hDZDagger (c - b) = if a = b then S.laplacian else 0 := by
  simp only [hDZ, hDZDagger, mul_neg, smul_mul_smul_comm, Finset.sum_neg_distrib,
    sum_mul_sum_u S S.hDX S.hDX S.u_hDX, ← Finset.smul_sum]
  rw [S.sum_patB (fun r q => S.hDX r * S.hDX q) (-S.laplacian) S.hDX_sq
    (fun r q h => eq_neg_of_add_eq_zero_right (S.hDX_anticomm h)) a b]
  split_ifs
  · simp only [smul_neg, neg_neg, smul_aux]
  · simp

/-- **`Δ = 16 ∑_s ∂_{Z_s} ∂_{Z_s}†`** [ABBDeSS12c, p. 5]. -/
theorem sum_hDZ_mul_hDZDagger : (16 : ℝ) • ∑ s, S.hDZ s * S.hDZDagger s = S.laplacian := by
  have h := S.circ_hDZ_mul_hDZDagger 0 0
  simp only [sub_zero, ↓reduceIte] at h
  exact h

/-- **`Δ = 16 ∑_s ∂_{Z_s}† ∂_{Z_s}`** [ABBDeSS12c, p. 5]. -/
theorem sum_hDZDagger_mul_hDZ : (16 : ℝ) • ∑ s, S.hDZDagger s * S.hDZ s = S.laplacian := by
  simp only [hDZ, hDZDagger, neg_mul, smul_mul_smul_comm, Finset.sum_neg_distrib,
    sum_mul_sum_u S S.hDX S.hDX S.u_hDX, ← Finset.smul_sum]
  have h := S.sum_patA (fun r q => S.hDX r * S.hDX q) (-S.laplacian) S.hDX_sq
    (fun r q h => eq_neg_of_add_eq_zero_right (S.hDX_anticomm h)) 0 0
  simp only [↓reduceIte] at h
  rw [sum_neg_sub (f := fun c => ∑ r, ∑ q, (qSignBar c r * qSign c q) •
    (S.u r * S.u q * (S.hDX r * S.hDX q)))] at h
  rw [h]
  simp only [smul_neg, neg_neg, smul_aux]

end QuaternionicDiracWeylSystem

/-! ## The realization on `R ⊗ ℍ` -/

/-- The unit `i` of `ℍ`. -/
def quatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The unit `j` of `ℍ`. -/
def quatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- `i² = −1`. -/
theorem quatI_mul_quatI : quatI * quatI = -1 := by ext <;> simp [quatI]

/-- `j² = −1`. -/
theorem quatJ_mul_quatJ : quatJ * quatJ = -1 := by ext <;> simp [quatJ]

/-- `ji = −ij`. -/
theorem quatJ_mul_quatI : quatJ * quatI = -(quatI * quatJ) := by ext <;> simp [quatI, quatJ]

open TensorProduct in
/-- **The quaternionic extension** of a Dirac–Weyl system over a real algebra `R`: the system on
`R ⊗ ℍ` with `Gₐ ⊗ 1`, `Xₐ ⊗ 1`, `Dₐ ⊗ 1` and the units `1 ⊗ i`, `1 ⊗ j`. -/
def DiracWeylSystem.quaternionic {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ}
    (S : DiracWeylSystem R m) : QuaternionicDiracWeylSystem (R ⊗[ℝ] ℍ[ℝ]) m where
  D i := S.D i ⊗ₜ 1
  X i := S.X i ⊗ₜ 1
  G i := S.G i ⊗ₜ 1
  D_comm i j := by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    S.D_comm]
  X_comm i j := by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    S.X_comm]
  D_X i j := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, S.D_X, add_tmul]
    split_ifs <;> simp [Algebra.TensorProduct.one_def]
  G_D i j := by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    S.G_D]
  G_X i j := by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    S.G_X]
  G_sq i := by rw [Algebra.TensorProduct.tmul_mul_tmul, S.G_sq, mul_one, neg_tmul,
    Algebra.TensorProduct.one_def]
  G_anticomm i j h := by rw [Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, S.G_anticomm i j h, neg_tmul]
  qi := 1 ⊗ₜ quatI
  qj := 1 ⊗ₜ quatJ
  qi_sq := by rw [Algebra.TensorProduct.tmul_mul_tmul, quatI_mul_quatI, mul_one, tmul_neg,
    Algebra.TensorProduct.one_def]
  qj_sq := by rw [Algebra.TensorProduct.tmul_mul_tmul, quatJ_mul_quatJ, mul_one, tmul_neg,
    Algebra.TensorProduct.one_def]
  qj_qi := by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    quatJ_mul_quatI, tmul_neg, one_mul]
  qi_G a := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  qj_G a := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  qi_X a := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  qj_X a := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  qi_D a := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  qj_D a := by simp [Algebra.TensorProduct.tmul_mul_tmul]

end ClassicalAnalysis

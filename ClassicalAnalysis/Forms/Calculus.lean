/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.FiniteSums
public import ClassicalAnalysis.Algebra.WeylSystem

/-!
# The algebra of `d`, `d*`, the contractions and the Euler operator

In a ring `R`, elements `Dᵢ`, `Xᵢ`, `Wᵢ`, `Cᵢ` (`i < n`) with the relations of the partial
derivatives, the coordinates, the exterior multiplications `dxⁱ ∧` and the contractions `∂_{xᵢ} ⌋`
of differential forms on `ℝⁿ`,

`[Dᵢ, Dⱼ] = [Xᵢ, Xⱼ] = 0`, `[Dᵢ, Xⱼ] = δᵢⱼ`, `Wᵢ² = Cᵢ² = 0`, `WᵢWⱼ = −WⱼWᵢ`, `CᵢCⱼ = −CⱼCᵢ`
(`i ≠ j`), `CᵢWⱼ + WⱼCᵢ = δᵢⱼ`, and `Wᵢ`, `Cᵢ` commuting with `Dⱼ`, `Xⱼ`

(`FormCalculus`, extending the Weyl relations `WeylSystem` of
`ClassicalAnalysis/Algebra/WeylSystem.lean`, which carries `E`, `Δ` and `|x|²`), carry the operators of the calculus of differential forms: the exterior derivative
`d = ∑ (dxⁱ ∧) ∂ᵢ`, the co-derivative `d* = ∑ (dxⁱ •) ∂ᵢ = −∑ (∂_{xᵢ} ⌋) ∂ᵢ` (the inner product
`dxⁱ •` being `−∂_{xᵢ} ⌋`), `D = d + d*`, `D̃ = d − d*`, the Euler operator `E = ∑ xᵢ ∂ᵢ`, its
contraction `E⌋ = ∑ xᵢ ∂_{xᵢ}⌋` and inflation `E⌉ = −∑ xᵢ (dxⁱ ∧)`, the fermionic Euler operators
`d⌋ = ∑ (dxⁱ ∧)(∂_{xᵢ} ⌋)` and `d*⌉ = ∑ (∂_{xᵢ} ⌋)(dxⁱ ∧)`, the Lie derivatives
`𝓛_E = E⌋ d + d E⌋`, `𝓛*_E = E⌉ d* + d* E⌉`, and, for a family `Vᵢ` of commuting multipliers (the
coefficients of a vector field `v = ∑ vᵢ ∂ᵢ`), `v⌋ = ∑ vᵢ ∂_{xᵢ}⌋` and `𝓛_v = d v⌋ + v⌋ d`.  Every
identity below is a computation in this algebra:

* `d_mul_d`, `dStar_mul_dStar` — `d² = 0`, `d*² = 0`;
* `d_mul_dStar_add_dStar_mul_d`, `hodgeDirac_mul_self`, `hodgeDiracTilde_mul_self`,
  `hodgeDirac_mul_hodgeDiracTilde`, `hodgeDiracTilde_mul_hodgeDirac` — `dd* + d*d = −Δ`,
  `D² = −Δ`, `D̃² = Δ`, `DD̃ = −D̃D = d*d − dd* = Δ̃`;
* `eulerContract_mul_self`, `eulerInflate_mul_self`, `eulerContract_add_eulerInflate_sq` —
  `(E⌋)² = (E⌉)² = 0`, `(E⌋ + E⌉)² = E⌋E⌉ + E⌉E⌋ = −|x|²`;
* `degreeOp_add_codegreeOp` — `d⌋ + d*⌉ = n`;
* `lieEuler_eq` — `𝓛_E = E + d⌋`; `lieEulerStar_eq` — `𝓛*_E = E + d*⌉`;
* `d_commute_lieEuler`, `eulerContract_commute_lieEuler`, `dStar_commute_lieEulerStar`,
  `eulerInflate_commute_lieEulerStar` — the commutation rules;
* `fieldContract_mul_self`, `d_commute_lie`, `fieldContract_commute_lie` — `(v⌋)² = 0`, and `𝓛_v`
  commutes with `d` and with `v⌋`.

The realizations: the coordinate forms of `ClassicalAnalysis/Forms/Coordinate.lean` and the
multi-vector functions of `CliffordAnalysis/Smooth/MultivectorDirac.lean`.  See the reference key in
`references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-- **The relations of `∂ᵢ`, `xᵢ`, `dxⁱ ∧` and `∂_{xᵢ} ⌋`** in a ring: the Weyl relations of `Dᵢ`,
`Xᵢ` (`WeylSystem`), and the exterior multiplications and contractions. -/
structure FormCalculus (R : Type*) [Ring R] (n : ℕ) extends WeylSystem R n where
  /-- The exterior multiplications `dxⁱ ∧`. -/
  W : Fin n → R
  /-- The contractions `∂_{xᵢ} ⌋`. -/
  C : Fin n → R
  W_sq : ∀ i, W i * W i = 0
  C_sq : ∀ i, C i * C i = 0
  W_anticomm : ∀ i j, i ≠ j → W i * W j = -(W j * W i)
  C_anticomm : ∀ i j, i ≠ j → C i * C j = -(C j * C i)
  C_W : ∀ i j, C i * W j + W j * C i = if i = j then 1 else 0
  W_D : ∀ i j, W i * D j = D j * W i
  W_X : ∀ i j, W i * X j = X j * W i
  C_D : ∀ i j, C i * D j = D j * C i
  C_X : ∀ i j, C i * X j = X j * C i

namespace FormCalculus

variable {R : Type*} [Ring R] {n : ℕ} (S : FormCalculus R n)

/-- The exterior derivative `d = ∑ (dxⁱ ∧) ∂ᵢ`. -/
def d : R := ∑ i, S.W i * S.D i

/-- The co-derivative `d* = ∑ (dxⁱ •) ∂ᵢ = −∑ (∂_{xᵢ} ⌋) ∂ᵢ`. -/
def dStar : R := -∑ i, S.C i * S.D i

/-- `D = d + d*`. -/
def hodgeDirac : R := S.d + S.dStar

/-- `D̃ = d − d*`. -/
def hodgeDiracTilde : R := S.d - S.dStar

/-- The modified Laplacian `Δ̃ = d*d − dd*`. -/
def modLaplacian : R := S.dStar * S.d - S.d * S.dStar

/-- The contraction `E⌋ = ∑ xᵢ ∂_{xᵢ}⌋ = ∑ xᵢ (−dxⁱ •)`. -/
def eulerContract : R := ∑ i, S.X i * S.C i

/-- The inflation `E⌉ = ∑ xᵢ (−dxⁱ ∧)`. -/
def eulerInflate : R := -∑ i, S.X i * S.W i

/-- The fermionic Euler operator `d⌋ = ∑ (dxⁱ ∧)(−dxⁱ •) = ∑ (dxⁱ ∧)(∂_{xᵢ}⌋)`. -/
def degreeOp : R := ∑ i, S.W i * S.C i

/-- The fermionic Euler operator `d*⌉ = ∑ (dxⁱ •)(−dxⁱ ∧) = ∑ (∂_{xᵢ}⌋)(dxⁱ ∧)`. -/
def codegreeOp : R := ∑ i, S.C i * S.W i

/-- The Lie derivative `𝓛_E = E⌋ d + d E⌋`. -/
def lieEuler : R := S.eulerContract * S.d + S.d * S.eulerContract

/-- `𝓛*_E = E⌉ d* + d* E⌉`. -/
def lieEulerStar : R := S.eulerInflate * S.dStar + S.dStar * S.eulerInflate

/-- The contraction `v⌋ = ∑ vᵢ ∂_{xᵢ}⌋` with a vector field `v = ∑ vᵢ ∂ᵢ`. -/
def fieldContract (V : Fin n → R) : R := ∑ i, V i * S.C i

/-- The Lie derivative `𝓛_v = d v⌋ + v⌋ d`. -/
def lie (V : Fin n → R) : R := S.d * S.fieldContract V + S.fieldContract V * S.d

/-! ### `d² = 0`, `d*² = 0` and the Laplacian -/

theorem W_D_W_D (i j : Fin n) :
    S.W i * S.D i * (S.W j * S.D j) = S.W i * S.W j * (S.D i * S.D j) := by
  simp only [mul_assoc]; rw [← mul_assoc (S.D i), ← S.W_D j i, mul_assoc]

theorem C_D_C_D (i j : Fin n) :
    S.C i * S.D i * (S.C j * S.D j) = S.C i * S.C j * (S.D i * S.D j) := by
  simp only [mul_assoc]; rw [← mul_assoc (S.D i), ← S.C_D j i, mul_assoc]

/-- **`d² = 0`**. -/
theorem d_mul_d : S.d * S.d = 0 := by
  rw [d, sum_mul_sum]
  simp_rw [W_D_W_D]
  refine sum_sum_eq_zero_of_antisymm _ (fun i => by rw [S.W_sq, zero_mul]) fun i j h => ?_
  rw [S.W_anticomm i j h, S.D_comm, neg_mul]

/-- **`d*² = 0`**. -/
theorem dStar_mul_dStar : S.dStar * S.dStar = 0 := by
  rw [dStar, neg_mul_neg, sum_mul_sum]
  simp_rw [C_D_C_D]
  refine sum_sum_eq_zero_of_antisymm _ (fun i => by rw [S.C_sq, zero_mul]) fun i j h => ?_
  rw [S.C_anticomm i j h, S.D_comm, neg_mul]

/-- **`dd* + d*d = −Δ`**. -/
theorem d_mul_dStar_add_dStar_mul_d : S.d * S.dStar + S.dStar * S.d = -S.laplacian := by
  rw [d, dStar, mul_neg, neg_mul, sum_mul_sum, sum_mul_sum, ← neg_add]
  congr 1
  have h : ∀ i j, S.W i * S.D i * (S.C j * S.D j) + S.C j * S.D j * (S.W i * S.D i) =
      (S.C j * S.W i + S.W i * S.C j) * (S.D i * S.D j) := by
    intro i j
    rw [add_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (S.D i) (S.C j), ← S.C_D j i, ← mul_assoc (S.D j) (S.W i), ← S.W_D i j,
      mul_assoc, mul_assoc, S.D_comm j i, add_comm]
  rw [show (∑ i, ∑ j, S.C i * S.D i * (S.W j * S.D j)) =
      ∑ i, ∑ j, S.C j * S.D j * (S.W i * S.D i) from sum_comm, ← sum_add_distrib]
  simp_rw [← sum_add_distrib, h, S.C_W]
  rw [WeylSystem.laplacian]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by split_ifs <;> simp_all) (by simp)]
  simp

/-- **`D² = (d + d*)² = dd* + d*d = −Δ`**. -/
theorem hodgeDirac_mul_self :
    S.hodgeDirac * S.hodgeDirac = S.d * S.dStar + S.dStar * S.d ∧
      S.hodgeDirac * S.hodgeDirac = -S.laplacian := by
  have h : S.hodgeDirac * S.hodgeDirac = S.d * S.dStar + S.dStar * S.d := by
    rw [hodgeDirac, add_mul, mul_add, mul_add, S.d_mul_d, S.dStar_mul_dStar]; abel
  exact ⟨h, h.trans S.d_mul_dStar_add_dStar_mul_d⟩

/-- **`D̃² = (d − d*)² = −dd* − d*d = Δ`**. -/
theorem hodgeDiracTilde_mul_self :
    S.hodgeDiracTilde * S.hodgeDiracTilde = -(S.d * S.dStar) - S.dStar * S.d ∧
      S.hodgeDiracTilde * S.hodgeDiracTilde = S.laplacian := by
  have h : S.hodgeDiracTilde * S.hodgeDiracTilde = -(S.d * S.dStar) - S.dStar * S.d := by
    rw [hodgeDiracTilde, sub_mul, mul_sub, mul_sub, S.d_mul_d, S.dStar_mul_dStar]; abel
  refine ⟨h, h.trans ?_⟩
  rw [sub_eq_add_neg, ← neg_add, S.d_mul_dStar_add_dStar_mul_d, neg_neg]

/-- **`DD̃ = d*d − dd* = Δ̃`**. -/
theorem hodgeDirac_mul_hodgeDiracTilde : S.hodgeDirac * S.hodgeDiracTilde = S.modLaplacian := by
  rw [hodgeDirac, hodgeDiracTilde, modLaplacian, add_mul, mul_sub, mul_sub, S.d_mul_d,
    S.dStar_mul_dStar]; abel

/-- **`D̃D = −Δ̃`**. -/
theorem hodgeDiracTilde_mul_hodgeDirac :
    S.hodgeDiracTilde * S.hodgeDirac = -S.modLaplacian := by
  rw [hodgeDirac, hodgeDiracTilde, modLaplacian, sub_mul, mul_add, mul_add, S.d_mul_d,
    S.dStar_mul_dStar]; abel

/-- `d Δ = Δ d`. -/
theorem d_mul_laplacian : S.d * S.laplacian = S.laplacian * S.d := by
  have h := S.d_mul_dStar_add_dStar_mul_d
  have h1 : S.d * (S.d * S.dStar + S.dStar * S.d) = S.d * S.dStar * S.d := by
    rw [mul_add, ← mul_assoc, S.d_mul_d, zero_mul, zero_add, mul_assoc]
  have h2 : (S.d * S.dStar + S.dStar * S.d) * S.d = S.d * S.dStar * S.d := by
    rw [add_mul, mul_assoc S.dStar, S.d_mul_d, mul_zero, add_zero]
  rw [h] at h1 h2
  rw [← neg_neg S.laplacian, mul_neg, neg_mul, h1, h2]

/-- `d* Δ = Δ d*`. -/
theorem dStar_mul_laplacian : S.dStar * S.laplacian = S.laplacian * S.dStar := by
  have h := S.d_mul_dStar_add_dStar_mul_d
  have h1 : S.dStar * (S.d * S.dStar + S.dStar * S.d) = S.dStar * S.d * S.dStar := by
    rw [mul_add, ← mul_assoc S.dStar S.dStar, S.dStar_mul_dStar, zero_mul, add_zero, mul_assoc]
  have h2 : (S.d * S.dStar + S.dStar * S.d) * S.dStar = S.dStar * S.d * S.dStar := by
    rw [add_mul, mul_assoc S.d, S.dStar_mul_dStar, mul_zero, zero_add]
  rw [h] at h1 h2
  rw [← neg_neg S.laplacian, mul_neg, neg_mul, h1, h2]

/-! ### `E⌋` and `E⌉` -/

theorem X_C_X_C (i j : Fin n) :
    S.X i * S.C i * (S.X j * S.C j) = S.X i * S.X j * (S.C i * S.C j) := by
  simp only [mul_assoc]; rw [← mul_assoc (S.C i), S.C_X i j, mul_assoc]

theorem X_W_X_W (i j : Fin n) :
    S.X i * S.W i * (S.X j * S.W j) = S.X i * S.X j * (S.W i * S.W j) := by
  simp only [mul_assoc]; rw [← mul_assoc (S.W i), S.W_X i j, mul_assoc]

/-- **`(E⌋)² = 0`** [Lemma 4.1 (i)]. -/
theorem eulerContract_mul_self : S.eulerContract * S.eulerContract = 0 := by
  rw [eulerContract, sum_mul_sum]
  simp_rw [X_C_X_C]
  refine sum_sum_eq_zero_of_antisymm _ (fun i => by rw [S.C_sq, mul_zero]) fun i j h => ?_
  rw [S.C_anticomm i j h, S.X_comm, mul_neg]

/-- **`(E⌉)² = 0`** [Lemma 4.1 (ii)]. -/
theorem eulerInflate_mul_self : S.eulerInflate * S.eulerInflate = 0 := by
  rw [eulerInflate, neg_mul_neg, sum_mul_sum]
  simp_rw [X_W_X_W]
  refine sum_sum_eq_zero_of_antisymm _ (fun i => by rw [S.W_sq, mul_zero]) fun i j h => ?_
  rw [S.W_anticomm i j h, S.X_comm, mul_neg]

/-- `E⌋ + E⌉ = −∑ xⱼ (Dxʲ ∨)`, `Dxʲ ∨ = dxʲ • + dxʲ ∧ = −∂_{xⱼ}⌋ + dxʲ ∧` [Lemma 4.1 (iii)]. -/
theorem eulerContract_add_eulerInflate :
    S.eulerContract + S.eulerInflate = -∑ j, S.X j * (-S.C j + S.W j) := by
  simp only [eulerContract, eulerInflate, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib]
  abel

/-- `D = d + d* = ∑ (Dxʲ ∨) ∂ⱼ`. -/
theorem hodgeDirac_eq_sum : S.hodgeDirac = ∑ j, (-S.C j + S.W j) * S.D j := by
  simp only [hodgeDirac, d, dStar, add_mul, neg_mul, sum_add_distrib, sum_neg_distrib]
  abel

/-- `E⌋E⌉ + E⌉E⌋ = −|x|²`. -/
theorem eulerContract_mul_eulerInflate_add :
    S.eulerContract * S.eulerInflate + S.eulerInflate * S.eulerContract = -S.normSq := by
  rw [eulerContract, eulerInflate, mul_neg, neg_mul, sum_mul_sum, sum_mul_sum, ← neg_add]
  congr 1
  have h : ∀ i j, S.X i * S.C i * (S.X j * S.W j) + S.X j * S.W j * (S.X i * S.C i) =
      S.X i * S.X j * (S.C i * S.W j + S.W j * S.C i) := by
    intro i j
    simp only [mul_add, mul_assoc]
    rw [← mul_assoc (S.C i) (S.X j), S.C_X, ← mul_assoc (S.W j) (S.X i), S.W_X,
      mul_assoc, mul_assoc, ← mul_assoc (S.X j) (S.X i), S.X_comm j i, mul_assoc]
  rw [show (∑ i, ∑ j, S.X i * S.W i * (S.X j * S.C j)) =
      ∑ i, ∑ j, S.X j * S.W j * (S.X i * S.C i) from sum_comm, ← sum_add_distrib]
  simp_rw [← sum_add_distrib, h, S.C_W]
  rw [WeylSystem.normSq]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by split_ifs <;> simp_all) (by simp)]
  simp

/-- **`(E⌋ + E⌉)² = E⌋E⌉ + E⌉E⌋ = −|x|²`** [Lemma 4.1 (iv)]. -/
theorem eulerContract_add_eulerInflate_sq :
    (S.eulerContract + S.eulerInflate) * (S.eulerContract + S.eulerInflate) =
        S.eulerContract * S.eulerInflate + S.eulerInflate * S.eulerContract ∧
      (S.eulerContract + S.eulerInflate) * (S.eulerContract + S.eulerInflate) = -S.normSq := by
  have h : (S.eulerContract + S.eulerInflate) * (S.eulerContract + S.eulerInflate) =
      S.eulerContract * S.eulerInflate + S.eulerInflate * S.eulerContract := by
    rw [add_mul, mul_add, mul_add, S.eulerContract_mul_self, S.eulerInflate_mul_self]; abel
  exact ⟨h, h.trans S.eulerContract_mul_eulerInflate_add⟩

/-! ### The fermionic Euler operators -/

/-- `d⌋ + d*⌉ = n`. -/
theorem degreeOp_add_codegreeOp : S.degreeOp + S.codegreeOp = (n : R) := by
  rw [degreeOp, codegreeOp, ← sum_add_distrib]
  simp_rw [add_comm (S.W _ * S.C _), S.C_W]
  simp

/-! ### The Lie derivatives of the Euler field -/

/-- The four-term identity behind Lemma 4.2 and Corollary 4.7: for `Aᵢ` commuting with
`Dⱼ` and `Bⱼ` commuting with `Dᵢ`, `∑ᵢⱼ (XᵢAᵢBⱼDⱼ + BⱼDⱼXᵢAᵢ) = ∑ᵢⱼ XᵢDⱼ(AᵢBⱼ + BⱼAᵢ) +
∑ᵢ BᵢAᵢ`. -/
theorem sum_X_mul_sum_D_add (A B : Fin n → R)
    (hAD : ∀ i j, A i * S.D j = S.D j * A i) (hBD : ∀ i j, B i * S.D j = S.D j * B i)
    (hBX : ∀ i j, B i * S.X j = S.X j * B i) :
    (∑ i, S.X i * A i) * (∑ j, B j * S.D j) + (∑ j, B j * S.D j) * (∑ i, S.X i * A i) =
      ∑ i, ∑ j, S.X i * S.D j * (A i * B j + B j * A i) + ∑ i, B i * A i := by
  rw [sum_mul_sum, sum_mul_sum, show (∑ j, ∑ i, B j * S.D j * (S.X i * A i)) =
      ∑ i, ∑ j, B j * S.D j * (S.X i * A i) from sum_comm, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  have hABD : ∀ i j, A i * B j * S.D j = S.D j * (A i * B j) := fun i j => by
    rw [mul_assoc, hBD, ← mul_assoc, hAD, mul_assoc]
  have h : ∀ i j, S.X i * A i * (B j * S.D j) + B j * S.D j * (S.X i * A i) =
      S.X i * S.D j * (A i * B j + B j * A i) + if i = j then B i * A i else 0 := by
    intro i j
    have e1 : S.X i * A i * (B j * S.D j) = S.X i * S.D j * (A i * B j) := by
      rw [mul_assoc, ← mul_assoc (A i), hABD, ← mul_assoc]
    have e2 : B j * S.D j * (S.X i * A i) =
        S.X i * S.D j * (B j * A i) + if i = j then B i * A i else 0 := by
      calc B j * S.D j * (S.X i * A i) = B j * (S.D j * S.X i) * A i := by
            simp only [mul_assoc]
        _ = B j * (S.X i * S.D j) * A i + (if j = i then B j * A i else 0) := by
            rw [S.D_X]; split_ifs <;> simp [mul_add, add_mul]
        _ = S.X i * S.D j * (B j * A i) + if i = j then B i * A i else 0 := by
            congr 1
            · rw [← mul_assoc, hBX, mul_assoc, mul_assoc, ← mul_assoc (B j) (S.D j), hBD]
              simp only [mul_assoc]
            · by_cases h : i = j
              · subst h; simp
              · simp only [h, Ne.symm h, ite_false]
    rw [e1, e2, mul_add]
    abel
  simp_rw [h, sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  simp

/-- **Lemma 4.2**: `𝓛_E = E⌋ d + d E⌋ = E + d⌋`. -/
theorem lieEuler_eq : S.lieEuler = S.euler + S.degreeOp := by
  rw [lieEuler, eulerContract, d,
    S.sum_X_mul_sum_D_add S.C S.W S.C_D S.W_D S.W_X]
  simp_rw [S.C_W]
  rw [WeylSystem.euler, degreeOp]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by split_ifs <;> simp_all) (by simp)]
  simp

/-- **Corollary 4.7**: `𝓛*_E = E⌉ d* + d* E⌉ = E + d*⌉`. -/
theorem lieEulerStar_eq : S.lieEulerStar = S.euler + S.codegreeOp := by
  rw [lieEulerStar, eulerInflate, dStar, neg_mul_neg, neg_mul_neg,
    S.sum_X_mul_sum_D_add S.W S.C S.W_D S.C_D S.C_X]
  simp_rw [add_comm (S.W _ * S.C _), S.C_W]
  rw [WeylSystem.euler, codegreeOp]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by split_ifs <;> simp_all) (by simp)]
  simp

/-! ### Commutation rules -/

theorem d_mul_d_mul (a : R) : S.d * (S.d * a) = 0 := by rw [← mul_assoc, S.d_mul_d, zero_mul]

theorem dStar_mul_dStar_mul (a : R) : S.dStar * (S.dStar * a) = 0 := by
  rw [← mul_assoc, S.dStar_mul_dStar, zero_mul]

theorem eulerContract_mul_eulerContract_mul (a : R) :
    S.eulerContract * (S.eulerContract * a) = 0 := by
  rw [← mul_assoc, S.eulerContract_mul_self, zero_mul]

theorem eulerInflate_mul_eulerInflate_mul (a : R) :
    S.eulerInflate * (S.eulerInflate * a) = 0 := by
  rw [← mul_assoc, S.eulerInflate_mul_self, zero_mul]

/-- `d 𝓛_E = d E⌋ d = 𝓛_E d`. -/
theorem d_commute_lieEuler :
    S.d * S.lieEuler = S.d * S.eulerContract * S.d ∧
      S.lieEuler * S.d = S.d * S.eulerContract * S.d := by
  constructor <;> simp [lieEuler, mul_add, add_mul, mul_assoc, d_mul_d_mul, d_mul_d]

/-- `E⌋ 𝓛_E = E⌋ d E⌋ = 𝓛_E E⌋`. -/
theorem eulerContract_commute_lieEuler :
    S.eulerContract * S.lieEuler = S.eulerContract * S.d * S.eulerContract ∧
      S.lieEuler * S.eulerContract = S.eulerContract * S.d * S.eulerContract := by
  constructor <;> simp [lieEuler, mul_add, add_mul, mul_assoc,
    eulerContract_mul_eulerContract_mul, eulerContract_mul_self]

/-- `d* 𝓛*_E = d* E⌉ d* = 𝓛*_E d*` [Remark 6.1 (ii)]. -/
theorem dStar_commute_lieEulerStar :
    S.dStar * S.lieEulerStar = S.dStar * S.eulerInflate * S.dStar ∧
      S.lieEulerStar * S.dStar = S.dStar * S.eulerInflate * S.dStar := by
  constructor <;> simp [lieEulerStar, mul_add, add_mul, mul_assoc, dStar_mul_dStar_mul,
    dStar_mul_dStar]

/-- `E⌉ 𝓛*_E = E⌉ d* E⌉ = 𝓛*_E E⌉` [Remark 6.1 (ii)]. -/
theorem eulerInflate_commute_lieEulerStar :
    S.eulerInflate * S.lieEulerStar = S.eulerInflate * S.dStar * S.eulerInflate ∧
      S.lieEulerStar * S.eulerInflate = S.eulerInflate * S.dStar * S.eulerInflate := by
  constructor <;> simp [lieEulerStar, mul_add, add_mul, mul_assoc,
    eulerInflate_mul_eulerInflate_mul, eulerInflate_mul_self]

/-! ### The Lie derivative of a vector field -/

/-- **`(v⌋)² = 0`** for commuting multipliers `vᵢ` commuting with the contractions. -/
theorem fieldContract_mul_self (V : Fin n → R) (hV : ∀ i j, V i * V j = V j * V i)
    (hVC : ∀ i j, S.C i * V j = V j * S.C i) :
    S.fieldContract V * S.fieldContract V = 0 := by
  rw [fieldContract, sum_mul_sum]
  have h : ∀ i j, V i * S.C i * (V j * S.C j) = V i * V j * (S.C i * S.C j) := by
    intro i j
    simp only [mul_assoc]; rw [← mul_assoc (S.C i), hVC i j, mul_assoc]
  simp_rw [h]
  refine sum_sum_eq_zero_of_antisymm _ (fun i => by rw [S.C_sq, mul_zero]) fun i j hij => ?_
  rw [S.C_anticomm i j hij, hV, mul_neg]

/-- **`d 𝓛_v = d v⌋ d = 𝓛_v d`**: `𝓛_v` commutes with `d`. -/
theorem d_commute_lie (V : Fin n → R) :
    S.d * S.lie V = S.d * S.fieldContract V * S.d ∧
      S.lie V * S.d = S.d * S.fieldContract V * S.d := by
  constructor <;> simp [lie, mul_add, add_mul, mul_assoc, d_mul_d_mul, d_mul_d]

/-- **`v⌋ 𝓛_v = v⌋ d v⌋ = 𝓛_v v⌋`**: `𝓛_v` commutes with `v⌋`. -/
theorem fieldContract_commute_lie (V : Fin n → R) (hV : ∀ i j, V i * V j = V j * V i)
    (hVC : ∀ i j, S.C i * V j = V j * S.C i) :
    S.fieldContract V * S.lie V = S.fieldContract V * S.d * S.fieldContract V ∧
      S.lie V * S.fieldContract V = S.fieldContract V * S.d * S.fieldContract V := by
  have h0 := S.fieldContract_mul_self V hV hVC
  have h1 : ∀ a, S.fieldContract V * (S.fieldContract V * a) = 0 := fun a => by
    rw [← mul_assoc, h0, zero_mul]
  constructor <;> simp [lie, mul_add, add_mul, mul_assoc, h0, h1]

/-! ### Transport along a ring isomorphism -/

/-- The image of the relations under a ring isomorphism. -/
def map {R' : Type*} [Ring R'] (f : R ≃+* R') : FormCalculus R' n where
  toWeylSystem := S.toWeylSystem.map f
  W i := f (S.W i)
  C i := f (S.C i)
  W_sq i := by rw [← map_mul, S.W_sq, map_zero]
  C_sq i := by rw [← map_mul, S.C_sq, map_zero]
  W_anticomm i j h := by rw [← map_mul, S.W_anticomm i j h, map_neg, map_mul]
  C_anticomm i j h := by rw [← map_mul, S.C_anticomm i j h, map_neg, map_mul]
  C_W i j := by rw [← map_mul, ← map_mul, ← map_add, S.C_W]; split_ifs <;> simp
  W_D i j := by simp only [WeylSystem.map]; rw [← map_mul, S.W_D, map_mul]
  W_X i j := by simp only [WeylSystem.map]; rw [← map_mul, S.W_X, map_mul]
  C_D i j := by simp only [WeylSystem.map]; rw [← map_mul, S.C_D, map_mul]
  C_X i j := by simp only [WeylSystem.map]; rw [← map_mul, S.C_X, map_mul]

section map

variable {R' : Type*} [Ring R'] (f : R ≃+* R')

theorem map_d : (S.map f).d = f S.d := by simp [d, map, WeylSystem.map, map_sum]
theorem map_dStar : (S.map f).dStar = f S.dStar := by simp [dStar, map, WeylSystem.map, map_sum]
theorem map_hodgeDirac : (S.map f).hodgeDirac = f S.hodgeDirac := by
  simp [hodgeDirac, map_d, map_dStar]
theorem map_hodgeDiracTilde : (S.map f).hodgeDiracTilde = f S.hodgeDiracTilde := by
  simp [hodgeDiracTilde, map_d, map_dStar]
theorem map_laplacian : (S.map f).laplacian = f S.laplacian := S.toWeylSystem.map_laplacian f
theorem map_modLaplacian : (S.map f).modLaplacian = f S.modLaplacian := by
  simp [modLaplacian, map_d, map_dStar]
theorem map_normSq : (S.map f).normSq = f S.normSq := S.toWeylSystem.map_normSq f
theorem map_euler : (S.map f).euler = f S.euler := S.toWeylSystem.map_euler f
theorem map_eulerContract : (S.map f).eulerContract = f S.eulerContract := by
  simp [eulerContract, map, WeylSystem.map, map_sum]
theorem map_eulerInflate : (S.map f).eulerInflate = f S.eulerInflate := by
  simp [eulerInflate, map, WeylSystem.map, map_sum]
theorem map_degreeOp : (S.map f).degreeOp = f S.degreeOp := by simp [degreeOp, map, WeylSystem.map, map_sum]
theorem map_codegreeOp : (S.map f).codegreeOp = f S.codegreeOp := by
  simp [codegreeOp, map, WeylSystem.map, map_sum]
theorem map_lieEuler : (S.map f).lieEuler = f S.lieEuler := by
  simp [lieEuler, map_d, map_eulerContract]
theorem map_lieEulerStar : (S.map f).lieEulerStar = f S.lieEulerStar := by
  simp [lieEulerStar, map_dStar, map_eulerInflate]

end map

end FormCalculus

end ClassicalAnalysis

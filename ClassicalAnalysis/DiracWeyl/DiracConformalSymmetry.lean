/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracWeylCasimir
public import ClassicalAnalysis.DiracWeyl.SymplecticSpinorFischer

/-!
# The first-order generalised symmetries of the Dirac operator: `𝔰𝔬(1, m + 1)`

[BDeSELS18, §2, pp. 2–3] in a Dirac–Weyl system over an `ℝ`-algebra: the conformal algebra
`𝔰𝔬(1, m + 1) = 𝔤₋₁ ⊕ 𝔤₀ ⊕ 𝔤₊₁`, `𝔤₋₁ = span ∂ᵢ`, `𝔤₊₁ = span I∂ᵢI`,
`𝔤₀ = 𝔰𝔬(m) ⊕ ℝ(2E + m − 1)`, with

* `I∂ⱼI = −|x|²∂ⱼ + xⱼ(2E + m − 1) + x ∧ eⱼ` (`conformalK`, `x ∧ eⱼ = ½(x eⱼ − eⱼ x)` = `wedgeG`),
  equal to `inversionStep j` (`conformalK_eq_inversionStep`), a generalised symmetry:
  `[I∂ⱼI, ∂] = −2xⱼ ∂` (`conformalK_mul_dirac_sub`, `isGeneralisedSymmetry_conformalK`);
* `dLⱼₖ = Lⱼₖ − ½eⱼₖ` (`conformalL`) a (proper) symmetry, `[dLⱼₖ, ∂] = 0`
  (`conformalL_mul_dirac_sub`), `∂ⱼ` too (`isGeneralisedSymmetry_D`);
* the brackets `[∂ⱼ, I∂ₖI] = δⱼₖ(2E + m) − 2dLⱼₖ` (`D_mul_conformalK_sub`), so
  `[∂ⱼ, I∂ⱼI] = 2E + m − 1` and `[∂ⱼ, I∂ₖI] = −2dLⱼₖ` for `j ≠ k`;
  `[dLⱼₖ, ∂ₗ] = δₗₖ∂ⱼ − δₗⱼ∂ₖ` (`conformalL_mul_D_sub`, `𝔤₋₁` the defining representation);
  the grading `[E, ∂ⱼ] = −∂ⱼ`, `[E, I∂ⱼI] = I∂ⱼI`, `[E, dLⱼₖ] = 0`
  (`euler_mul_D_sub`, `euler_mul_conformalK_sub`, `euler_mul_conformalL_sub`);
* Remark 1: `I∂ⱼI` and `∂ⱼ` map `ker ∂` into itself (`dirac_conformalK_apply_eq_zero`);
* Remark 2, for the Laplace operator: `I∂ⱼI` for `Δ`, `−|x|²∂ⱼ + xⱼ(2E + m − 2)`
  (`conformalKLap`), with `[Δ, ·] = 4xⱼΔ` (`laplacian_mul_conformalKLap_sub`) and
  `[∂ⱼ, ·] = δⱼₖ(2E + m − 2) − 2Lⱼₖ` (`D_mul_conformalKLap_sub`);
* Remark 4: for `I² = −1`, `a₀ + a₁ i ↦ a₀ + a₁ I` (`circleRep`) is multiplicative
  (`circleRep_mul`), sends `i` to `I` (`circleRep_I`) and is injective when `1, I` are independent
  (`circleRep_injective`): `{a₀ + a₁ I : a₀² + a₁² = 1} ≅ U(1)`;
* Remark 3, the matrix factor: `ℝ_{1,1} ≅ ℝ^{2×2}` on the generators (`vahlenE₁`, `vahlenE₂`,
  `vahlen_relations`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ} (S : DiracWeylSystem R m)

/-- **The wedge `x ∧ eⱼ = ½(x eⱼ − eⱼ x)`** [BDeSELS18, p. 3]. -/
def wedgeG (j : Fin m) : R := (1 / 2 : ℝ) • (S.pos * S.G j - S.G j * S.pos)

/-- **`I∂ⱼI = −|x|²∂ⱼ + xⱼ(2E + m − 1) + x ∧ eⱼ`** [BDeSELS18, p. 3], the generators of `𝔤₊₁`. -/
def conformalK (j : Fin m) : R :=
  -(S.normSq * S.D j) + S.X j * (2 * S.euler + (m : R) - 1) + S.wedgeG j

/-- **`dLⱼₖ = Lⱼₖ − ½eⱼeₖ`**, `Lⱼₖ = xⱼ∂ₖ − xₖ∂ⱼ` [BDeSELS18, p. 3], the generators of `𝔰𝔬(m)`. -/
def conformalL (j k : Fin m) : R :=
  S.X j * S.D k - S.X k * S.D j - (1 / 2 : ℝ) • (S.G j * S.G k)

/-- **The first-order generalised symmetries of `Δ` in `𝔤₊₁`**: `−|x|²∂ⱼ + xⱼ(2E + m − 2)`
([BDeSELS18, Remark 2]). -/
def conformalKLap (j : Fin m) : R := -(S.normSq * S.D j) + S.X j * (2 * S.euler + (m : R) - 2)

private theorem half_smul_two_mul (a : R) : (1 / 2 : ℝ) • (2 * a) = a := by
  rw [two_mul, ← two_smul ℝ a, smul_smul]; norm_num

private theorem two_mul_half (a : R) : 2 * ((1 / 2 : ℝ) • a) = a := by
  rw [mul_smul_comm, half_smul_two_mul]

omit [Algebra ℝ R] in
private theorem G_mul_pos (j : Fin m) : S.G j * S.pos = -(S.pos * S.G j) - 2 * S.X j := by
  classical
  have h : ∀ i, S.G j * (S.G i * S.X i) =
      -(S.G i * S.X i * S.G j) - if i = j then 2 * S.X j else 0 := by
    intro i
    rw [mul_assoc, ← S.G_X j i, ← mul_assoc, ← mul_assoc]
    split_ifs with h
    · subst h; rw [S.G_sq]; noncomm_ring
    · rw [S.G_anticomm j i (Ne.symm h)]; noncomm_ring
  simp only [pos, mul_sum, sum_mul]
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, sum_neg_distrib]
  simp

/-- `x ∧ eⱼ = x eⱼ + xⱼ`. -/
theorem wedgeG_eq (j : Fin m) : S.wedgeG j = S.pos * S.G j + S.X j := by
  have h : S.pos * S.G j - S.G j * S.pos = 2 * (S.pos * S.G j + S.X j) := by
    rw [G_mul_pos]; noncomm_ring
  rw [wedgeG, h, half_smul_two_mul]

/-- **`I∂ⱼI` is the step of the inversion formula**: `I∂ⱼI = xⱼ(2E + m) + x²∂ⱼ + x eⱼ`. -/
theorem conformalK_eq_inversionStep (j : Fin m) : S.conformalK j = S.inversionStep j := by
  rw [conformalK, inversionStep, wedgeG_eq, normSq_eq_neg_pos_mul_pos]; noncomm_ring

/-- **[BDeSELS18, p. 3]: `[I∂ⱼI, ∂] = −2xⱼ ∂`**. -/
theorem conformalK_mul_dirac_sub (j : Fin m) :
    S.conformalK j * S.dirac - S.dirac * S.conformalK j = -(2 * S.X j) * S.dirac := by
  rw [conformalK_eq_inversionStep, dirac_mul_inversionStep, inversionStep]; noncomm_ring

/-- **`I∂ⱼI` is a generalised symmetry of `∂`** [BDeSELS18, Definition 1, p. 3]. -/
theorem isGeneralisedSymmetry_conformalK (j : Fin m) :
    IsGeneralisedSymmetry S.dirac (S.conformalK j) :=
  ⟨_, S.conformalK_mul_dirac_sub j⟩

omit [Algebra ℝ R] in
/-- **`∂ⱼ` is a (proper) symmetry of `∂`** [BDeSELS18, p. 3]. -/
theorem isGeneralisedSymmetry_D (j : Fin m) : IsGeneralisedSymmetry S.dirac (S.D j) :=
  ⟨0, by rw [dirac_mul_D, sub_self, zero_mul]⟩

/-- **[BDeSELS18, p. 4]: `[dLⱼₖ, ∂] = 0`**, `dLⱼₖ` a (proper) symmetry of `∂`. -/
theorem conformalL_mul_dirac_sub (j k : Fin m) :
    S.conformalL j k * S.dirac - S.dirac * S.conformalL j k = 0 := by
  have e2 : S.D j * S.G k = S.G k * S.D j := (S.G_D k j).symm
  have hG : S.G j * S.G k * S.dirac - S.dirac * (S.G j * S.G k) =
      2 * (-(S.G j * S.D k) + S.G k * S.D j) := by
    have e : S.dirac * (S.G j * S.G k) =
        -(S.G j * (-(S.G k * S.dirac) - 2 * S.D k)) - 2 * (S.G k * S.D j) := by
      calc S.dirac * (S.G j * S.G k) = (S.dirac * S.G j) * S.G k := by noncomm_ring
        _ = (-(S.G j * S.dirac) - 2 * S.D j) * S.G k := by rw [dirac_mul_G]
        _ = -(S.G j * (S.dirac * S.G k)) - 2 * (S.D j * S.G k) := by noncomm_ring
        _ = _ := by rw [dirac_mul_G, e2]
    rw [e]; noncomm_ring
  have hX : (S.X j * S.D k - S.X k * S.D j) * S.dirac -
      S.dirac * (S.X j * S.D k - S.X k * S.D j) = -(S.G j * S.D k) + S.G k * S.D j := by
    have e : S.dirac * (S.X j * S.D k - S.X k * S.D j) =
        S.X j * (S.D k * S.dirac) + S.G j * S.D k - S.X k * (S.D j * S.dirac) - S.G k * S.D j := by
      calc S.dirac * (S.X j * S.D k - S.X k * S.D j) =
          (S.dirac * S.X j) * S.D k - (S.dirac * S.X k) * S.D j := by noncomm_ring
        _ = (S.X j * S.dirac + S.G j) * S.D k - (S.X k * S.dirac + S.G k) * S.D j := by
          rw [dirac_mul_X, dirac_mul_X]
        _ = S.X j * (S.dirac * S.D k) + S.G j * S.D k - S.X k * (S.dirac * S.D j) -
            S.G k * S.D j := by noncomm_ring
        _ = _ := by rw [dirac_mul_D, dirac_mul_D]
    rw [e]; noncomm_ring
  have h2 : (1 / 2 : ℝ) • (S.G j * S.G k) * S.dirac - S.dirac * ((1 / 2 : ℝ) • (S.G j * S.G k)) =
      -(S.G j * S.D k) + S.G k * S.D j := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hG, half_smul_two_mul]
  rw [conformalL, sub_mul, mul_sub, show ∀ a b c d : R, a - b - (c - d) = (a - c) - (b - d) by
    intros; abel, hX, h2, sub_self]

omit [Algebra ℝ R] in
private theorem D_mul_normSq (j : Fin m) : S.D j * S.normSq = S.normSq * S.D j + 2 * S.X j := by
  classical
  have h : ∀ i, S.D j * (S.X i * S.X i) =
      S.X i * S.X i * S.D j + if j = i then 2 * S.X j else 0 := by
    intro i
    rw [← mul_assoc, S.D_X, add_mul, mul_assoc, S.D_X, mul_add, ← mul_assoc]
    split_ifs with h
    · subst h; noncomm_ring
    · simp
  simp only [WeylSystem.normSq, mul_sum, sum_mul]
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib]
  simp

omit [Algebra ℝ R] in
private theorem D_mul_pos (j : Fin m) : S.D j * S.pos = S.pos * S.D j + S.G j := by
  classical
  have h : ∀ i, S.D j * (S.G i * S.X i) = S.G i * S.X i * S.D j + if j = i then S.G j else 0 := by
    intro i
    rw [← mul_assoc, ← S.G_D i j, mul_assoc, S.D_X, mul_add, ← mul_assoc]
    split_ifs with h
    · subst h; simp
    · simp
  simp only [pos, mul_sum, sum_mul]
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib]
  simp

/-- **[BDeSELS18, p. 3]: `[∂ⱼ, I∂ₖI] = δⱼₖ(2E + m) − 2dLⱼₖ`**. -/
theorem D_mul_conformalK_sub (j k : Fin m) :
    S.D j * S.conformalK k - S.conformalK k * S.D j =
      (if j = k then 2 * S.euler + (m : R) else 0) - 2 * S.conformalL j k := by
  have hE := S.D_mul_euler j
  have hm : S.D j * (m : R) = (m : R) * S.D j := (Nat.cast_commute m (S.D j)).eq.symm
  have hGD : S.D j * S.G k = S.G k * S.D j := (S.G_D k j).symm
  have hL : 2 * S.conformalL j k = 2 * (S.X j * S.D k) - 2 * (S.X k * S.D j) - S.G j * S.G k := by
    rw [conformalL, mul_sub, two_mul_half]; noncomm_ring
  have hT : S.D j * (2 * S.euler + (m : R)) = (2 * S.euler + (m : R)) * S.D j + 2 * S.D j := by
    calc S.D j * (2 * S.euler + (m : R)) = 2 * (S.D j * S.euler) + S.D j * (m : R) := by
          noncomm_ring
      _ = _ := by rw [hE, hm]; noncomm_ring
  have hDD : S.pos * S.pos * S.D k * S.D j = S.pos * S.pos * S.D j * S.D k := by
    rw [mul_assoc _ (S.D k), S.D_comm, ← mul_assoc]
  rw [hL, conformalK_eq_inversionStep, inversionStep]
  calc S.D j * (S.X k * (2 * S.euler + (m : R)) + S.pos * S.pos * S.D k + S.pos * S.G k) -
        (S.X k * (2 * S.euler + (m : R)) + S.pos * S.pos * S.D k + S.pos * S.G k) * S.D j
      = (S.D j * S.X k) * (2 * S.euler + (m : R)) + ((S.D j * S.pos) * S.pos) * S.D k +
          (S.D j * S.pos) * S.G k - S.X k * (2 * S.euler + (m : R)) * S.D j -
          S.pos * S.pos * S.D k * S.D j - S.pos * S.G k * S.D j := by noncomm_ring
    _ = (S.X k * S.D j + if j = k then 1 else 0) * (2 * S.euler + (m : R)) +
          ((S.pos * S.D j + S.G j) * S.pos) * S.D k + (S.pos * S.D j + S.G j) * S.G k -
          S.X k * (2 * S.euler + (m : R)) * S.D j - S.pos * S.pos * S.D j * S.D k -
          S.pos * S.G k * S.D j := by rw [S.D_X, D_mul_pos, hDD]
    _ = S.X k * (S.D j * (2 * S.euler + (m : R))) +
          (if j = k then 1 else 0) * (2 * S.euler + (m : R)) +
          S.pos * (S.D j * S.pos) * S.D k + S.G j * S.pos * S.D k + S.pos * (S.D j * S.G k) +
          S.G j * S.G k - S.X k * (2 * S.euler + (m : R)) * S.D j -
          S.pos * S.pos * S.D j * S.D k - S.pos * S.G k * S.D j := by noncomm_ring
    _ = S.X k * ((2 * S.euler + (m : R)) * S.D j + 2 * S.D j) +
          (if j = k then 1 else 0) * (2 * S.euler + (m : R)) +
          S.pos * (S.pos * S.D j + S.G j) * S.D k + (-(S.pos * S.G j) - 2 * S.X j) * S.D k +
          S.pos * (S.G k * S.D j) + S.G j * S.G k - S.X k * (2 * S.euler + (m : R)) * S.D j -
          S.pos * S.pos * S.D j * S.D k - S.pos * S.G k * S.D j := by
        rw [hT, D_mul_pos, hGD, G_mul_pos]
    _ = _ := by split_ifs <;> noncomm_ring

/-- **[BDeSELS18, p. 3]: `[∂ⱼ, I∂ⱼI] = 2E + m − 1`**. -/
theorem D_mul_conformalK_self_sub (j : Fin m) :
    S.D j * S.conformalK j - S.conformalK j * S.D j = 2 * S.euler + (m : R) - 1 := by
  rw [D_mul_conformalK_sub, ite_eq_left_iff.2 (fun h => absurd rfl h), conformalL, sub_self,
    zero_sub, S.G_sq, smul_neg,
    mul_neg, mul_neg, two_mul_half]
  noncomm_ring

/-- **[BDeSELS18, p. 3]: `[∂ⱼ, I∂ₖI] = −2dLⱼₖ`** for `j ≠ k`. -/
theorem D_mul_conformalK_sub_of_ne {j k : Fin m} (h : j ≠ k) :
    S.D j * S.conformalK k - S.conformalK k * S.D j = -(2 * S.conformalL j k) := by
  rw [D_mul_conformalK_sub, ite_eq_right_iff.2 (fun h' => absurd h' h), zero_sub]

/-- **`𝔤₋₁ ≅ ℝ^m` as an `𝔰𝔬(m)`-module** [BDeSELS18, p. 3]:
`[dLⱼₖ, ∂ₗ] = δₗₖ∂ⱼ − δₗⱼ∂ₖ`. -/
theorem conformalL_mul_D_sub (j k l : Fin m) :
    S.conformalL j k * S.D l - S.D l * S.conformalL j k =
      (if l = k then S.D j else 0) - if l = j then S.D k else 0 := by
  have h1 : S.D l * (S.X j * S.D k) = S.X j * S.D k * S.D l + if l = j then S.D k else 0 := by
    rw [← mul_assoc, S.D_X, add_mul, mul_assoc, S.D_comm]; split_ifs <;> simp [mul_assoc]
  have h2 : S.D l * (S.X k * S.D j) = S.X k * S.D j * S.D l + if l = k then S.D j else 0 := by
    rw [← mul_assoc, S.D_X, add_mul, mul_assoc, S.D_comm]; split_ifs <;> simp [mul_assoc]
  have h3 : S.D l * ((1 / 2 : ℝ) • (S.G j * S.G k)) = (1 / 2 : ℝ) • (S.G j * S.G k) * S.D l := by
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← S.G_D j l, mul_assoc, ← S.G_D k l,
      mul_assoc]
  rw [conformalL, sub_mul, sub_mul, mul_sub, mul_sub, h1, h2, h3]; abel

omit [Algebra ℝ R] in
/-- **The grading of `𝔰𝔬(1, m + 1)`** [BDeSELS18, p. 3]: `[E, ∂ⱼ] = −∂ⱼ`. -/
theorem euler_mul_D_sub (j : Fin m) : S.euler * S.D j - S.D j * S.euler = -S.D j := by
  rw [S.D_mul_euler]; abel

/-- **The grading of `𝔰𝔬(1, m + 1)`** [BDeSELS18, p. 3]: `[E, I∂ⱼI] = I∂ⱼI`. -/
theorem euler_mul_conformalK_sub (j : Fin m) :
    S.euler * S.conformalK j - S.conformalK j * S.euler = S.conformalK j := by
  have hX := S.euler_mul_X j
  have hP := S.euler_mul_pos
  have hD : S.euler * S.D j = S.D j * S.euler - S.D j := by rw [S.D_mul_euler]; abel
  have hGE := (S.G_commute_euler j).symm
  have hm : S.euler * (m : R) = (m : R) * S.euler := (Nat.cast_commute m S.euler).eq.symm
  have hEm : S.euler * (2 * S.euler + (m : R)) = (2 * S.euler + (m : R)) * S.euler := by
    rw [mul_add, hm]; noncomm_ring
  rw [conformalK_eq_inversionStep, inversionStep]
  calc S.euler * (S.X j * (2 * S.euler + (m : R)) + S.pos * S.pos * S.D j + S.pos * S.G j) -
        (S.X j * (2 * S.euler + (m : R)) + S.pos * S.pos * S.D j + S.pos * S.G j) * S.euler
      = (S.euler * S.X j) * (2 * S.euler + (m : R)) + (S.euler * S.pos) * S.pos * S.D j +
          (S.euler * S.pos) * S.G j -
          (S.X j * (2 * S.euler + (m : R)) + S.pos * S.pos * S.D j + S.pos * S.G j) * S.euler := by
        noncomm_ring
    _ = S.X j * (S.euler * (2 * S.euler + (m : R))) + S.X j * (2 * S.euler + (m : R)) +
          S.pos * (S.euler * S.pos) * S.D j + S.pos * S.pos * S.D j + S.pos * (S.euler * S.G j) +
          S.pos * S.G j -
          (S.X j * (2 * S.euler + (m : R)) + S.pos * S.pos * S.D j + S.pos * S.G j) * S.euler := by
        conv_lhs => rw [hX, hP]
        noncomm_ring
    _ = S.X j * ((2 * S.euler + (m : R)) * S.euler) + S.X j * (2 * S.euler + (m : R)) +
          S.pos * S.pos * (S.euler * S.D j) + 2 * (S.pos * S.pos * S.D j) +
          S.pos * (S.G j * S.euler) + S.pos * S.G j -
          (S.X j * (2 * S.euler + (m : R)) + S.pos * S.pos * S.D j + S.pos * S.G j) * S.euler := by
        conv_lhs => rw [hEm, hP, hGE]
        noncomm_ring
    _ = _ := by conv_lhs => rw [hD]
                noncomm_ring

/-- **The grading of `𝔰𝔬(1, m + 1)`** [BDeSELS18, p. 3]: `[E, dLⱼₖ] = 0`. -/
theorem euler_mul_conformalL_sub (j k : Fin m) :
    S.euler * S.conformalL j k - S.conformalL j k * S.euler = 0 := by
  have h1 : ∀ a b : Fin m, S.euler * (S.X a * S.D b) = S.X a * S.D b * S.euler := by
    intro a b
    have hD : S.euler * S.D b = S.D b * S.euler - S.D b := by rw [S.D_mul_euler]; abel
    rw [← mul_assoc, S.euler_mul_X, add_mul, mul_assoc, hD]; noncomm_ring
  have h2 : S.euler * ((1 / 2 : ℝ) • (S.G j * S.G k)) =
      (1 / 2 : ℝ) • (S.G j * S.G k) * S.euler := by
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← S.G_commute_euler j, mul_assoc,
      ← S.G_commute_euler k, mul_assoc]
  rw [conformalL, mul_sub, mul_sub, h1, h1, h2]; noncomm_ring

/-- **[BDeSELS18, Remark 1]**: `I∂ⱼI` maps null solutions of `∂` to null solutions of `∂`
(raising the degree by one, `euler_mul_conformalK_sub`), as `∂ⱼ` does (lowering it). -/
theorem dirac_conformalK_apply_eq_zero {M : Type*} [AddCommGroup M] [Module R M] (j : Fin m)
    {f : M} (hf : S.dirac • f = 0) :
    S.dirac • (S.conformalK j • f) = 0 ∧ S.dirac • (S.D j • f) = 0 := by
  have e : S.dirac * S.conformalK j = S.conformalK j * S.dirac + 2 * S.X j * S.dirac := by
    have h := S.conformalK_mul_dirac_sub j
    calc S.dirac * S.conformalK j = S.conformalK j * S.dirac -
        (S.conformalK j * S.dirac - S.dirac * S.conformalK j) := by abel
      _ = _ := by rw [h]; noncomm_ring
  refine ⟨?_, ?_⟩
  · rw [← mul_smul, e, add_smul, mul_smul, hf, smul_zero, mul_smul, hf, smul_zero, add_zero]
  · rw [← mul_smul, dirac_mul_D, mul_smul, hf, smul_zero]

omit [Algebra ℝ R] in
private theorem laplacian_mul_X (j : Fin m) :
    S.laplacian * S.X j = S.X j * S.laplacian + 2 * S.D j := by
  classical
  have h : ∀ i, S.D i * S.D i * S.X j =
      S.X j * (S.D i * S.D i) + if i = j then 2 * S.D j else 0 := by
    intro i
    rw [mul_assoc, S.D_X, mul_add, ← mul_assoc, S.D_X, add_mul]
    split_ifs with h
    · subst h; noncomm_ring
    · simp [mul_assoc]
  simp only [WeylSystem.laplacian, sum_mul, mul_sum]
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib]
  simp

omit [Algebra ℝ R] in
/-- **[BDeSELS18, Remark 2]**: `[Δ, −|x|²∂ⱼ + xⱼ(2E + m − 2)] = 4xⱼΔ`, a generalised symmetry of
the Laplace operator. -/
theorem laplacian_mul_conformalKLap_sub (j : Fin m) :
    S.laplacian * S.conformalKLap j - S.conformalKLap j * S.laplacian =
      4 * S.X j * S.laplacian := by
  have hN : S.laplacian * S.normSq = S.normSq * S.laplacian + 2 * (2 * S.euler + (m : R)) := by
    have h := S.normSq_mul_laplacian_sub_nat
    calc S.laplacian * S.normSq = S.normSq * S.laplacian -
        (S.normSq * S.laplacian - S.laplacian * S.normSq) := by abel
      _ = _ := by rw [h]; noncomm_ring
  have hE : S.laplacian * S.euler = S.euler * S.laplacian + 2 * S.laplacian := by
    have h := S.euler_mul_laplacian_sub
    calc S.laplacian * S.euler = S.euler * S.laplacian -
        (S.euler * S.laplacian - S.laplacian * S.euler) := by abel
      _ = _ := by rw [h]; noncomm_ring
  have hDE := S.D_mul_euler j
  have hDm : S.D j * (m : R) = (m : R) * S.D j := (Nat.cast_commute m (S.D j)).eq.symm
  have hLm : S.laplacian * (m : R) = (m : R) * S.laplacian :=
    (Nat.cast_commute m S.laplacian).eq.symm
  have hLD : S.laplacian * S.D j = S.D j * S.laplacian := by
    simp only [WeylSystem.laplacian, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, S.D_comm i j, ← mul_assoc, S.D_comm i j,
      mul_assoc]
  rw [conformalKLap]
  calc S.laplacian * (-(S.normSq * S.D j) + S.X j * (2 * S.euler + (m : R) - 2)) -
        (-(S.normSq * S.D j) + S.X j * (2 * S.euler + (m : R) - 2)) * S.laplacian
      = -((S.laplacian * S.normSq) * S.D j) + (S.laplacian * S.X j) * (2 * S.euler + (m : R) - 2)
          + S.normSq * (S.D j * S.laplacian)
          - S.X j * (2 * S.euler + (m : R) - 2) * S.laplacian := by noncomm_ring
    _ = -(S.normSq * (S.laplacian * S.D j)) - 2 * (2 * S.euler + (m : R)) * S.D j
          + S.X j * (2 * (S.laplacian * S.euler) + S.laplacian * (m : R) - 2 * S.laplacian)
          + 2 * (2 * (S.D j * S.euler) + S.D j * (m : R) - 2 * S.D j)
          + S.normSq * (S.D j * S.laplacian)
          - S.X j * (2 * S.euler + (m : R) - 2) * S.laplacian := by
        rw [hN, laplacian_mul_X]; noncomm_ring
    _ = _ := by rw [hLD, hE, hLm, hDE, hDm]; noncomm_ring

omit [Algebra ℝ R] in
/-- **[BDeSELS18, Remark 2]**: `[∂ⱼ, −|x|²∂ₖ + xₖ(2E + m − 2)] = δⱼₖ(2E + m − 2) − 2Lⱼₖ`,
`Lⱼₖ = xⱼ∂ₖ − xₖ∂ⱼ`: the same brackets as for `∂` with `Lⱼₖ` for `dLⱼₖ`. -/
theorem D_mul_conformalKLap_sub (j k : Fin m) :
    S.D j * S.conformalKLap k - S.conformalKLap k * S.D j =
      (if j = k then 2 * S.euler + (m : R) - 2 else 0) - 2 * (S.X j * S.D k - S.X k * S.D j) := by
  have hE := S.D_mul_euler j
  have hm : S.D j * (m : R) = (m : R) * S.D j := (Nat.cast_commute m (S.D j)).eq.symm
  have hT : S.D j * (2 * S.euler + (m : R) - 2) =
      (2 * S.euler + (m : R) - 2) * S.D j + 2 * S.D j := by
    calc S.D j * (2 * S.euler + (m : R) - 2) =
        2 * (S.D j * S.euler) + S.D j * (m : R) - 2 * S.D j := by
          noncomm_ring
      _ = _ := by rw [hE, hm]; noncomm_ring
  rw [conformalKLap]
  calc S.D j * (-(S.normSq * S.D k) + S.X k * (2 * S.euler + (m : R) - 2)) -
        (-(S.normSq * S.D k) + S.X k * (2 * S.euler + (m : R) - 2)) * S.D j
      = -((S.D j * S.normSq) * S.D k) + (S.D j * S.X k) * (2 * S.euler + (m : R) - 2) +
          S.normSq * (S.D k * S.D j) - S.X k * (2 * S.euler + (m : R) - 2) * S.D j := by
        noncomm_ring
    _ = -((S.normSq * S.D j + 2 * S.X j) * S.D k) +
          (S.X k * S.D j + if j = k then 1 else 0) * (2 * S.euler + (m : R) - 2) +
          S.normSq * (S.D j * S.D k) - S.X k * (2 * S.euler + (m : R) - 2) * S.D j := by
        rw [D_mul_normSq, S.D_X, S.D_comm k j]
    _ = -(2 * S.X j * S.D k) + S.X k * (S.D j * (2 * S.euler + (m : R) - 2)) +
          (if j = k then 1 else 0) * (2 * S.euler + (m : R) - 2) -
          S.X k * (2 * S.euler + (m : R) - 2) * S.D j := by noncomm_ring
    _ = -(2 * S.X j * S.D k) + S.X k * ((2 * S.euler + (m : R) - 2) * S.D j + 2 * S.D j) +
          (if j = k then 1 else 0) * (2 * S.euler + (m : R) - 2) -
          S.X k * (2 * S.euler + (m : R) - 2) * S.D j := by rw [hT]
    _ = _ := by
        split_ifs with h
        · subst h; rw [one_mul]; noncomm_ring
        · noncomm_ring

end DiracWeylSystem

/-! ## [BDeSELS18, Remark 4]: the circle of complex structures -/

section CircleRep

variable {R : Type*} [Ring R] [Algebra ℝ R] (J : R)

/-- **`a₀ + a₁ I`** for `a = a₀ + a₁ i ∈ ℂ` [BDeSELS18, Remark 4]. -/
def circleRep (z : ℂ) : R := z.re • (1 : R) + z.im • J

/-- **[BDeSELS18, Remark 4]**: for a complex structure `I` (`I² = −1`), `a ↦ a₀ + a₁ I` is
multiplicative, so `{a₀ + a₁ I : a₀² + a₁² = 1}` is the image of the unit circle `U(1)` as a group,
and it contains `I = circleRep I i`. -/
theorem circleRep_mul (hJ : J * J = -1) (z w : ℂ) :
    circleRep J (z * w) = circleRep J z * circleRep J w := by
  simp only [circleRep, Complex.mul_re, Complex.mul_im, add_mul, mul_add, smul_mul_smul_comm,
    one_mul, mul_one, hJ, smul_neg, sub_smul, add_smul]
  abel

theorem circleRep_one : circleRep J 1 = 1 := by simp [circleRep]

theorem circleRep_I : circleRep J Complex.I = J := by simp [circleRep]

/-- **[BDeSELS18, Remark 4]**: `a ↦ a₀ + a₁ I` is injective when `1, I` are linearly independent
(a complex structure on a nonzero space), so the circle `{a₀ + a₁ I : a₀² + a₁² = 1} ≅ U(1)`. -/
theorem circleRep_injective (hJ : LinearIndependent ℝ ![(1 : R), J]) :
    Function.Injective (circleRep J) := by
  intro z w h
  have h' : (z.re - w.re) • (1 : R) + (z.im - w.im) • J = 0 := by
    simp only [circleRep] at h
    rw [sub_smul, sub_smul, ← sub_eq_zero.2 h]; abel
  have := LinearIndependent.pair_iff.1 hJ _ _ h'
  exact Complex.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)

end CircleRep

/-! ## [BDeSELS18, Remark 3]: `ℝ_{1,1} ≅ ℝ^{2×2}` -/

/-- The image of the generator of square `+1` of `ℝ_{1,1}` in `ℝ^{2×2}`. -/
def vahlenE₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The image of the generator of square `−1` of `ℝ_{1,1}` in `ℝ^{2×2}`. -/
def vahlenE₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- **[BDeSELS18, Remark 3], `ℝ_{1,1} ≅ ℝ^{2×2}`**: two anticommuting matrices of squares `+1` and
`−1`, whose products `1, e₁, e₂, e₁e₂` span `ℝ^{2×2}`. -/
theorem vahlen_relations :
    vahlenE₁ * vahlenE₁ = 1 ∧ vahlenE₂ * vahlenE₂ = -1 ∧
      vahlenE₁ * vahlenE₂ = -(vahlenE₂ * vahlenE₁) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ∃ a b c d : ℝ,
        M = a • 1 + b • vahlenE₁ + c • vahlenE₂ + d • (vahlenE₁ * vahlenE₂) := by
  refine ⟨?_, ?_, ?_, fun M => ⟨(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2, (M 0 1 - M 1 0) / 2,
    (M 1 1 - M 0 0) / 2, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [vahlenE₁, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [vahlenE₂, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [vahlenE₁, vahlenE₂, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [vahlenE₁, vahlenE₂] <;> ring

end ClassicalAnalysis

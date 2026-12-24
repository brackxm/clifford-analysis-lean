/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.FiniteSums
public import ClassicalAnalysis.Algebra.WeylSystem
public import Mathlib.Analysis.Complex.Basic

/-!
# The algebra of the Dirac operator, the position vector and the angular Dirac operator

In a complex algebra `R`, elements `Dᵢ`, `Xᵢ`, `Gᵢ` (`i < m`) with the relations of the partial
derivatives, the coordinates and the left multiplications by the generators of a Clifford algebra,

`[Dᵢ, Dⱼ] = [Xᵢ, Xⱼ] = 0`, `[Dᵢ, Xⱼ] = δᵢⱼ`, `[Gᵢ, Dⱼ] = [Gᵢ, Xⱼ] = 0`, `Gᵢ² = −1`,
`GᵢGⱼ = −GⱼGᵢ` (`i ≠ j`),

(`DiracWeylSystem`, extending the Weyl relations `WeylSystem` of
`ClassicalAnalysis/Algebra/WeylSystem.lean`, which carries `E`, `Δ` and `r²`) carry the operators of Clifford analysis on `ℝᵐ`: the Dirac operator
`∂ = ∑ Gᵢ Dᵢ`, the vector variable `x = ∑ Gᵢ Xᵢ`, the Euler operator `E = ∑ Xᵢ Dᵢ`, the Laplacian
`Δ = ∑ Dᵢ²`, `r² = ∑ Xᵢ²` and the angular Dirac operator `Γ = −∑_{i<j} GᵢGⱼ (XᵢDⱼ − XⱼDᵢ)`.  Every
identity below is a computation in this algebra; `CliffordAnalysis/Spherical/CliffordHermiteFunctions.lean`
realizes it on Clifford-valued Schwartz functions.

* `pos_mul_dirac`, `dirac_mul_pos`, `dirac_mul_dirac`, `pos_mul_pos` — `x ∂ = −E − Γ`,
  `∂ x = −m − E + Γ`, `∂² = −Δ`, `x² = −r²`; `gamma_eq` — `Γ = −½(x ∂ − ∂ x − m)`;
* `gamma_mul_dirac`, `gamma_mul_pos` — `Γ ∂ = ∂ (m − 1 − Γ)`, `Γ x = x (m − 1 − Γ)`, and
  `gamma_pow_mul_dirac`, `gamma_pow_mul_pos` for `Γᵏ`;
  `gamma_commute_laplacian`, `gamma_commute_normSq`, `gamma_commute_euler` — `Γ` commutes with
  `Δ`, `r²` and `E`;
* `oscillator` — `𝓗 = ½(−Δ + r² − m) = ½(∂² − x² − m)`; `opOne`, `opTwo` —
  `O₁ = ½(∂ − x)(∂ + x)`, `O₂ = ½(∂ + x)(∂ − x)`, with `O₁ = 𝓗 + Γ`, `O₂ = 𝓗 − Γ + m`,
  `O₁ + O₂ = ∂² − x²`, `O₁ − O₂ = 2(Γ − m/2)`, `O₁ O₂ = O₂ O₁`; `hPlus`, `hMinus` —
  `𝓗^± = O_{1,2} − m/2`, `𝓗^+ + 𝓗^− = 2𝓗`;
* `DiracWeylFourier` — an element `F` with `F Dᵢ = i Xᵢ F`, `F Xᵢ = i Dᵢ F`, `F Gᵢ = Gᵢ F`, the
  rules of the Fourier transform `(2π)^{−m/2} ∫ e^{−i⟨x, y⟩} f(x) dx`; then `F ∂ = i x F`,
  `F x = i ∂ F`, `F E = −(E + m) F`, and `F` commutes with `Γ`, `𝓗`, `O₁`, `O₂`, `𝓗^±`, while
  `E + m/2` anticommutes with it.

Clifford-free: the generators are any anticommuting square roots of `−1`. See the reference key in
`references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-! ## The relations -/

/-- **The relations of `∂ᵢ`, `xᵢ` and `eᵢ`** in a ring: the Weyl relations of `Dᵢ`, `Xᵢ`
(`WeylSystem`), and anticommuting square roots `Gᵢ` of `−1` commuting with both. -/
structure DiracWeylSystem (R : Type*) [Ring R] (m : ℕ) extends WeylSystem R m where
  /-- The left multiplications by the generators `eᵢ`. -/
  G : Fin m → R
  G_D : ∀ i j, G i * D j = D j * G i
  G_X : ∀ i j, G i * X j = X j * G i
  G_sq : ∀ i, G i * G i = -1
  G_anticomm : ∀ i j, i ≠ j → G i * G j = -(G j * G i)

namespace DiracWeylSystem

variable {R : Type*} [Ring R] {m : ℕ} (S : DiracWeylSystem R m)

/-- The Dirac operator `∂ = ∑ eᵢ ∂ᵢ`. -/
def dirac : R := ∑ i, S.G i * S.D i

/-- The vector variable `x = ∑ eᵢ xᵢ`. -/
def pos : R := ∑ i, S.G i * S.X i

/-- The angular Dirac operator `Γ = −∑_{i<j} eᵢ eⱼ (xᵢ ∂ⱼ − xⱼ ∂ᵢ)`. -/
def gamma : R := -∑ i, ∑ j ∈ Ioi i, S.G i * S.G j * (S.X i * S.D j - S.X j * S.D i)

/-- The bivector sum `∑ᵢⱼ eᵢ eⱼ Tᵢⱼ = −∑ Tᵢᵢ + ∑_{i<j} eᵢ eⱼ (Tᵢⱼ − Tⱼᵢ)`. -/
theorem sum_sum_G_mul_G (T : Fin m → Fin m → R) :
    ∑ i, ∑ j, S.G i * S.G j * T i j =
      -∑ i, T i i + ∑ i, ∑ j ∈ Ioi i, S.G i * S.G j * (T i j - T j i) := by
  rw [ClassicalAnalysis.sum_sum_eq_diag_add_lt, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [S.G_sq, neg_one_mul]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [S.G_anticomm j i (ne_of_gt (mem_Ioi.1 hj))]
    noncomm_ring

/-- `eᵢ eₖ + eₖ eᵢ = −2δᵢₖ`. -/
theorem G_mul_G_add (i k : Fin m) : S.G i * S.G k + S.G k * S.G i = if i = k then -2 else 0 := by
  split_ifs with h
  · subst h; rw [S.G_sq]; norm_num
  · rw [S.G_anticomm i k h]; abel

theorem G_commute_euler (k : Fin m) : S.G k * S.euler = S.euler * S.G k := by
  simp only [WeylSystem.euler, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, S.G_X, mul_assoc, S.G_D, mul_assoc]

/-- **`x ∂ = −E − Γ`**. -/
theorem pos_mul_dirac : S.pos * S.dirac = -S.euler - S.gamma := by
  rw [pos, dirac, sum_mul_sum]
  have h : ∀ i j, S.G i * S.X i * (S.G j * S.D j) = S.G i * S.G j * (S.X i * S.D j) := by
    intro i j
    simp only [mul_assoc]; rw [← mul_assoc (S.X i), ← S.G_X j i, mul_assoc]
  simp_rw [h]
  rw [sum_sum_G_mul_G, gamma, WeylSystem.euler]
  abel

/-- **`∂ x = −m − E + Γ`**. -/
theorem dirac_mul_pos : S.dirac * S.pos = -(m : R) - S.euler + S.gamma := by
  rw [pos, dirac, sum_mul_sum]
  have h : ∀ i j, S.G i * S.D i * (S.G j * S.X j) = S.G i * S.G j * (S.D i * S.X j) := by
    intro i j
    simp only [mul_assoc]; rw [← mul_assoc (S.D i), ← S.G_D j i, mul_assoc]
  simp_rw [h]
  rw [sum_sum_G_mul_G, gamma, WeylSystem.euler]
  have h1 : ∑ i, S.D i * S.X i = ∑ i, S.X i * S.D i + (m : R) := by
    simp only [S.D_X_self, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_one]
  have h2 : ∀ i, ∀ j ∈ Ioi i, S.G i * S.G j * (S.D i * S.X j - S.D j * S.X i) =
      -(S.G i * S.G j * (S.X i * S.D j - S.X j * S.D i)) := by
    intro i j hj
    have hne : i ≠ j := ne_of_lt (mem_Ioi.1 hj)
    rw [S.D_X_of_ne hne, S.D_X_of_ne hne.symm]
    noncomm_ring
  rw [h1, sum_congr rfl fun i _ => sum_congr rfl (h2 i), ← sum_neg_distrib]
  simp_rw [← sum_neg_distrib]
  abel

/-- **`∂² = −Δ`**. -/
theorem dirac_mul_dirac : S.dirac * S.dirac = -S.laplacian := by
  rw [dirac, sum_mul_sum]
  have h : ∀ i j, S.G i * S.D i * (S.G j * S.D j) = S.G i * S.G j * (S.D i * S.D j) := by
    intro i j
    simp only [mul_assoc]; rw [← mul_assoc (S.D i), ← S.G_D j i, mul_assoc]
  simp_rw [h]
  rw [sum_sum_G_mul_G, WeylSystem.laplacian]
  simp [S.D_comm]

/-- **`x² = −r²`**. -/
theorem pos_mul_pos : S.pos * S.pos = -S.normSq := by
  rw [pos, sum_mul_sum]
  have h : ∀ i j, S.G i * S.X i * (S.G j * S.X j) = S.G i * S.G j * (S.X i * S.X j) := by
    intro i j
    simp only [mul_assoc]; rw [← mul_assoc (S.X i), ← S.G_X j i, mul_assoc]
  simp_rw [h]
  rw [sum_sum_G_mul_G, WeylSystem.normSq]
  simp [S.X_comm]

/-- **`Γ = −x ∂ − E`**. -/
theorem gamma_eq_neg_pos_mul_dirac_sub_euler : S.gamma = -(S.pos * S.dirac) - S.euler := by
  rw [pos_mul_dirac]; abel

/-! ## `E` against `xᵢ`, `∂ᵢ`, `x`, `∂` -/

/-- `∂ E = E ∂ + ∂`. -/
theorem dirac_mul_euler : S.dirac * S.euler = S.euler * S.dirac + S.dirac := by
  simp only [dirac, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.D_mul_euler, mul_add, ← mul_assoc, S.G_commute_euler, mul_assoc]

/-- `E x = x E + x`. -/
theorem euler_mul_pos : S.euler * S.pos = S.pos * S.euler + S.pos := by
  simp only [pos, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← S.G_commute_euler, mul_assoc, S.euler_mul_X, mul_add, mul_assoc]

/-! ## `Γ` -/

/-- **`Γ ∂ = ∂ (m − 1 − Γ)`**, i.e. `Γ ∂ + ∂ Γ = (m − 1) ∂`. -/
theorem gamma_mul_dirac : S.gamma * S.dirac = S.dirac * ((m : R) - 1 - S.gamma) := by
  have hg := S.gamma_eq_neg_pos_mul_dirac_sub_euler
  have h1 : S.dirac * S.gamma = -(S.dirac * S.pos) * S.dirac - S.dirac * S.euler := by
    rw [hg]; noncomm_ring
  have h2 : S.dirac * S.gamma = (m : R) * S.dirac - S.gamma * S.dirac - S.dirac := by
    rw [h1, dirac_mul_pos, dirac_mul_euler]; noncomm_ring
  rw [mul_sub, mul_sub, h2, mul_one, (Nat.cast_commute m S.dirac).eq]
  abel

/-- **`Γ x = x (m − 1 − Γ)`**, i.e. `Γ x + x Γ = (m − 1) x`. -/
theorem gamma_mul_pos : S.gamma * S.pos = S.pos * ((m : R) - 1 - S.gamma) := by
  have h1 : S.gamma * S.pos = -S.pos * (S.dirac * S.pos) - S.euler * S.pos := by
    rw [S.gamma_eq_neg_pos_mul_dirac_sub_euler]; noncomm_ring
  rw [h1, dirac_mul_pos, euler_mul_pos]
  noncomm_ring

/-- **`Γᵏ ∂ = ∂ (m − 1 − Γ)ᵏ`**. -/
theorem gamma_pow_mul_dirac (k : ℕ) :
    S.gamma ^ k * S.dirac = S.dirac * ((m : R) - 1 - S.gamma) ^ k :=
  ((SemiconjBy.pow_right S.gamma_mul_dirac.symm k).eq).symm

/-- **`Γᵏ x = x (m − 1 − Γ)ᵏ`**. -/
theorem gamma_pow_mul_pos (k : ℕ) :
    S.gamma ^ k * S.pos = S.pos * ((m : R) - 1 - S.gamma) ^ k :=
  ((SemiconjBy.pow_right S.gamma_mul_pos.symm k).eq).symm

/-- `Γ` commutes with `∂²`. -/
theorem gamma_commute_dirac_sq : S.gamma * (S.dirac * S.dirac) = S.dirac * S.dirac * S.gamma := by
  rw [← mul_assoc, gamma_mul_dirac, mul_assoc, sub_mul, sub_mul, gamma_mul_dirac,
    (Nat.cast_commute m S.dirac).eq]
  noncomm_ring

/-- `Γ` commutes with `x²`. -/
theorem gamma_commute_pos_sq : S.gamma * (S.pos * S.pos) = S.pos * S.pos * S.gamma := by
  rw [← mul_assoc, gamma_mul_pos, mul_assoc, sub_mul, sub_mul, gamma_mul_pos,
    (Nat.cast_commute m S.pos).eq]
  noncomm_ring

/-- An element commuting with every `Gᵢ` and every `Xᵢ Dⱼ` commutes with `Γ`. -/
theorem gamma_mul_of_commute {U : R} (hG : ∀ i, S.G i * U = U * S.G i)
    (hXD : ∀ i j, S.X i * S.D j * U = U * (S.X i * S.D j)) : S.gamma * U = U * S.gamma := by
  simp only [gamma, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, sub_mul, hXD, hXD, ← mul_sub, ← mul_assoc, mul_assoc (S.G i), hG j, ← mul_assoc,
    hG i]
  noncomm_ring

/-- **`Γ` commutes with `Δ`**. -/
theorem gamma_commute_laplacian : S.gamma * S.laplacian = S.laplacian * S.gamma := by
  have h := S.gamma_commute_dirac_sq
  rw [dirac_mul_dirac, mul_neg, neg_mul] at h
  exact neg_injective h

/-- **`Γ` commutes with `r²`**. -/
theorem gamma_commute_normSq : S.gamma * S.normSq = S.normSq * S.gamma := by
  have h := S.gamma_commute_pos_sq
  rw [pos_mul_pos, mul_neg, neg_mul] at h
  exact neg_injective h

/-- **`Γ` commutes with `E`**. -/
theorem gamma_commute_euler : S.gamma * S.euler = S.euler * S.gamma := by
  have h : S.euler * (S.pos * S.dirac) = S.pos * S.dirac * S.euler := by
    have he : S.euler * S.dirac = S.dirac * S.euler - S.dirac := by rw [dirac_mul_euler]; abel
    rw [← mul_assoc, euler_mul_pos, add_mul, mul_assoc, he]
    noncomm_ring
  rw [S.gamma_eq_neg_pos_mul_dirac_sub_euler, sub_mul, mul_sub, neg_mul, mul_neg, h]

variable [Algebra ℂ R]

/-- **`Γ = −½(x ∂ − ∂ x − m)`**. -/
theorem gamma_eq : S.gamma = -((1 / 2 : ℂ) • (S.pos * S.dirac - S.dirac * S.pos - (m : R))) := by
  rw [pos_mul_dirac, dirac_mul_pos]
  have : (-S.euler - S.gamma - (-(m : R) - S.euler + S.gamma) - (m : R)) = (-2 : ℂ) • S.gamma := by
    rw [neg_smul, two_smul]; abel
  rw [this, smul_smul]
  norm_num

/-! ## `𝓗`, `O₁`, `O₂`, `𝓗^±` -/

/-- **The harmonic oscillator** `𝓗 = ½(−Δ + r² − m)`. -/
def oscillator : R := (1 / 2 : ℂ) • (-S.laplacian + S.normSq - (m : R))

/-- `𝓗 = ½(∂² − x² − m)`. -/
theorem oscillator_eq : S.oscillator = (1 / 2 : ℂ) • (S.dirac * S.dirac - S.pos * S.pos - (m : R)) := by
  rw [oscillator, dirac_mul_dirac, pos_mul_pos, sub_neg_eq_add]

/-- `O₁ = ½(∂ − x)(∂ + x)`. -/
def opOne : R := (1 / 2 : ℂ) • ((S.dirac - S.pos) * (S.dirac + S.pos))

/-- `O₂ = ½(∂ + x)(∂ − x)`. -/
def opTwo : R := (1 / 2 : ℂ) • ((S.dirac + S.pos) * (S.dirac - S.pos))

/-- `𝓗^+ = O₁ − m/2`. -/
def hPlus : R := S.opOne - ((m : ℂ) / 2) • 1

/-- `𝓗^− = O₂ − m/2`. -/
def hMinus : R := S.opTwo - ((m : ℂ) / 2) • 1

omit S in
variable (R) in
theorem natCast_eq_smul_one : (m : R) = (m : ℂ) • (1 : R) := by
  rw [Algebra.smul_def, mul_one, map_natCast]

/-- **`O₁ = ½(∂² − x²) + (Γ − m/2)`**. -/
theorem opOne_eq : S.opOne =
    (1 / 2 : ℂ) • (S.dirac * S.dirac - S.pos * S.pos) + (S.gamma - ((m : ℂ) / 2) • 1) := by
  have h : (S.dirac - S.pos) * (S.dirac + S.pos) =
      S.dirac * S.dirac - S.pos * S.pos + (S.dirac * S.pos - S.pos * S.dirac) := by noncomm_ring
  rw [opOne, h, dirac_mul_pos, pos_mul_dirac, natCast_eq_smul_one R]
  module

/-- **`O₂ = ½(∂² − x²) − (Γ − m/2)`**. -/
theorem opTwo_eq : S.opTwo =
    (1 / 2 : ℂ) • (S.dirac * S.dirac - S.pos * S.pos) - (S.gamma - ((m : ℂ) / 2) • 1) := by
  have h : (S.dirac + S.pos) * (S.dirac - S.pos) =
      S.dirac * S.dirac - S.pos * S.pos - (S.dirac * S.pos - S.pos * S.dirac) := by noncomm_ring
  rw [opTwo, h, dirac_mul_pos, pos_mul_dirac, natCast_eq_smul_one R]
  module

/-- **`O₁ = 𝓗 + Γ`**. -/
theorem opOne_eq_oscillator_add : S.opOne = S.oscillator + S.gamma := by
  rw [opOne_eq, oscillator_eq, natCast_eq_smul_one R]
  module

/-- **`O₂ = 𝓗 − Γ + m`**. -/
theorem opTwo_eq_oscillator_sub : S.opTwo = S.oscillator - S.gamma + (m : R) := by
  rw [opTwo_eq, oscillator_eq, natCast_eq_smul_one R]
  module

/-- **`O₁ + O₂ = ∂² − x² = 2(𝓗 + m/2)`**. -/
theorem opOne_add_opTwo : S.opOne + S.opTwo = S.dirac * S.dirac - S.pos * S.pos ∧
    S.opOne + S.opTwo = (2 : ℂ) • (S.oscillator + ((m : ℂ) / 2) • 1) := by
  constructor
  · rw [opOne_eq, opTwo_eq]; module
  · rw [opOne_eq, opTwo_eq, oscillator_eq, natCast_eq_smul_one R]; module

/-- **`O₁ − O₂ = 2(Γ − m/2)`**. -/
theorem opOne_sub_opTwo : S.opOne - S.opTwo = (2 : ℂ) • (S.gamma - ((m : ℂ) / 2) • 1) := by
  rw [opOne_eq, opTwo_eq]; module

/-- `Γ` commutes with `𝓗`. -/
theorem gamma_commute_oscillator : S.gamma * S.oscillator = S.oscillator * S.gamma := by
  rw [oscillator_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_sub, sub_mul,
    gamma_commute_dirac_sq, gamma_commute_pos_sq, (Nat.cast_commute m S.gamma).eq]

/-- **`O₁` and `O₂` commute**. -/
theorem opOne_commute_opTwo : S.opOne * S.opTwo = S.opTwo * S.opOne := by
  rw [opOne_eq_oscillator_add, opTwo_eq_oscillator_sub]
  simp only [add_mul, mul_add, sub_mul, mul_sub, S.gamma_commute_oscillator,
    (Nat.cast_commute m S.gamma).eq, (Nat.cast_commute m S.oscillator).eq]
  abel

/-- **`𝓗^+ = ½(∂² − x²) + Γ − m = 𝓗 + (Γ − m/2)`**. -/
theorem hPlus_eq : S.hPlus = (1 / 2 : ℂ) • (S.dirac * S.dirac - S.pos * S.pos) + S.gamma - (m : R) ∧
    S.hPlus = S.oscillator + (S.gamma - ((m : ℂ) / 2) • 1) := by
  constructor
  · rw [hPlus, opOne_eq, natCast_eq_smul_one R]; module
  · rw [hPlus, opOne_eq_oscillator_add]; module

/-- **`𝓗^− = ½(∂² − x²) − Γ = 𝓗 − (Γ − m/2)`**. -/
theorem hMinus_eq : S.hMinus = (1 / 2 : ℂ) • (S.dirac * S.dirac - S.pos * S.pos) - S.gamma ∧
    S.hMinus = S.oscillator - (S.gamma - ((m : ℂ) / 2) • 1) := by
  constructor
  · rw [hMinus, opTwo_eq]; module
  · rw [hMinus, opTwo_eq_oscillator_sub, natCast_eq_smul_one R]; module

/-- **`𝓗^+ + 𝓗^− = 2𝓗 = ∂² − x² − m = O₁ + O₂ − m`**. -/
theorem hPlus_add_hMinus : S.hPlus + S.hMinus = (2 : ℂ) • S.oscillator ∧
    S.hPlus + S.hMinus = S.dirac * S.dirac - S.pos * S.pos - (m : R) ∧
    S.hPlus + S.hMinus = S.opOne + S.opTwo - (m : R) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hPlus, hMinus, opOne_eq_oscillator_add, opTwo_eq_oscillator_sub, natCast_eq_smul_one R]
    module
  · rw [hPlus, hMinus, opOne_eq, opTwo_eq, natCast_eq_smul_one R]; module
  · rw [hPlus, hMinus, natCast_eq_smul_one R]; module

end DiracWeylSystem

/-! ## The Fourier transform -/

/-- **An element with the commutation rules of the Fourier transform**
`(2π)^{−m/2} ∫ e^{−i⟨x, y⟩} f(x) dx`: `F ∂ᵢ = i yᵢ F`, `F xᵢ = i ∂ᵢ F`, `F eᵢ = eᵢ F`. -/
structure DiracWeylFourier {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (S : DiracWeylSystem R m) where
  /-- The Fourier transform. -/
  F : R
  F_D : ∀ i, F * S.D i = Complex.I • (S.X i * F)
  F_X : ∀ i, F * S.X i = Complex.I • (S.D i * F)
  F_G : ∀ i, F * S.G i = S.G i * F

namespace DiracWeylFourier

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} {S : DiracWeylSystem R m}
  (T : DiracWeylFourier S)

/-- **`F ∂ = i x F`**. -/
theorem F_dirac : T.F * S.dirac = Complex.I • (S.pos * T.F) := by
  simp only [DiracWeylSystem.dirac, DiracWeylSystem.pos, mul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, T.F_G, mul_assoc, T.F_D, mul_smul_comm, mul_assoc]

/-- **`F x = i ∂ F`**. -/
theorem F_pos : T.F * S.pos = Complex.I • (S.dirac * T.F) := by
  simp only [DiracWeylSystem.dirac, DiracWeylSystem.pos, mul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, T.F_G, mul_assoc, T.F_X, mul_smul_comm, mul_assoc]

/-- **`F (∂ − x) = −i (∂ − x) F`**: the creation operator is a Fourier eigen-operator. -/
theorem F_dirac_sub_pos : T.F * (S.dirac - S.pos) = (-Complex.I) • ((S.dirac - S.pos) * T.F) := by
  rw [mul_sub, T.F_dirac, T.F_pos, sub_mul, smul_sub, neg_smul, neg_smul]
  abel

/-- **`F (∂ + x) = i (∂ + x) F`**. -/
theorem F_dirac_add_pos : T.F * (S.dirac + S.pos) = Complex.I • ((S.dirac + S.pos) * T.F) := by
  rw [mul_add, T.F_dirac, T.F_pos, add_mul, smul_add, add_comm]

theorem F_X_D (i j : Fin m) : T.F * (S.X i * S.D j) = -(S.D i * S.X j * T.F) := by
  rw [← mul_assoc, T.F_X, smul_mul_assoc, mul_assoc, T.F_D, mul_smul_comm, smul_smul,
    Complex.I_mul_I, neg_one_smul, mul_assoc]

/-- **`F E = −(E + m) F`**. -/
theorem F_euler : T.F * S.euler = -((S.euler + (m : R)) * T.F) := by
  simp only [WeylSystem.euler, mul_sum, T.F_X_D, S.D_X_self, add_mul, sum_add_distrib,
    one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_neg_distrib, neg_add]
  rw [← sum_mul, mul_neg]

/-- **`F Γ = Γ F`**. -/
theorem F_gamma : T.F * S.gamma = S.gamma * T.F := by
  simp only [DiracWeylSystem.gamma, mul_neg, neg_mul, mul_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := ne_of_lt (mem_Ioi.1 hj)
  rw [← mul_assoc, ← mul_assoc, T.F_G, mul_assoc (S.G i), T.F_G, mul_assoc, mul_assoc, mul_sub,
    T.F_X_D, T.F_X_D, S.D_X_of_ne hne, S.D_X_of_ne hne.symm]
  noncomm_ring

/-- `F ∂² = −x² F`. -/
theorem F_dirac_sq : T.F * (S.dirac * S.dirac) = -(S.pos * S.pos * T.F) := by
  rw [← mul_assoc, T.F_dirac, smul_mul_assoc, mul_assoc, T.F_dirac, mul_smul_comm, smul_smul,
    Complex.I_mul_I, neg_one_smul, mul_assoc]

/-- `F x² = −∂² F`. -/
theorem F_pos_sq : T.F * (S.pos * S.pos) = -(S.dirac * S.dirac * T.F) := by
  rw [← mul_assoc, T.F_pos, smul_mul_assoc, mul_assoc, T.F_pos, mul_smul_comm, smul_smul,
    Complex.I_mul_I, neg_one_smul, mul_assoc]

theorem F_natCast : T.F * (m : R) = (m : R) * T.F := (Nat.cast_commute m T.F).eq.symm

/-- **`𝓗` is Fourier invariant**: `F 𝓗 = 𝓗 F`. -/
theorem F_oscillator : T.F * S.oscillator = S.oscillator * T.F := by
  rw [S.oscillator_eq, mul_smul_comm, smul_mul_assoc, mul_sub, mul_sub, sub_mul, sub_mul,
    T.F_dirac_sq, T.F_pos_sq, T.F_natCast]
  congr 1; abel

/-- **`O₁` is Fourier invariant**. -/
theorem F_opOne : T.F * S.opOne = S.opOne * T.F := by
  rw [S.opOne_eq_oscillator_add, mul_add, add_mul, T.F_oscillator, T.F_gamma]

/-- **`O₂` is Fourier invariant**. -/
theorem F_opTwo : T.F * S.opTwo = S.opTwo * T.F := by
  rw [S.opTwo_eq_oscillator_sub, mul_add, add_mul, mul_sub, sub_mul, T.F_oscillator, T.F_gamma,
    T.F_natCast]

/-- **`𝓗^+` is Fourier invariant**. -/
theorem F_hPlus : T.F * S.hPlus = S.hPlus * T.F := by
  rw [DiracWeylSystem.hPlus, mul_sub, sub_mul, T.F_opOne, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul]

/-- **`𝓗^−` is Fourier invariant**. -/
theorem F_hMinus : T.F * S.hMinus = S.hMinus * T.F := by
  rw [DiracWeylSystem.hMinus, mul_sub, sub_mul, T.F_opTwo, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul]

/-- **`Γ − m/2` is Fourier invariant**. -/
theorem F_gamma_sub : T.F * (S.gamma - ((m : ℂ) / 2) • 1) = (S.gamma - ((m : ℂ) / 2) • 1) * T.F := by
  rw [mul_sub, sub_mul, T.F_gamma, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- **`E + m/2` is Fourier anti-invariant**: `F (E + m/2) = −(E + m/2) F`. -/
theorem F_euler_add : T.F * (S.euler + ((m : ℂ) / 2) • 1) = -((S.euler + ((m : ℂ) / 2) • 1) * T.F) := by
  rw [mul_add, T.F_euler, mul_smul_comm, mul_one, add_mul, add_mul, smul_mul_assoc, one_mul,
    DiracWeylSystem.natCast_eq_smul_one R, smul_mul_assoc, one_mul]
  module

end DiracWeylFourier

end ClassicalAnalysis

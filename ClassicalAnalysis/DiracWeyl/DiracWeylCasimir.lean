/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracWeylLadder

/-!
# The `𝔬𝔰𝔭(1|2)` relations and the Casimir operator of a Dirac–Weyl system

In a Dirac–Weyl system (`ClassicalAnalysis/DiracWeyl/DiracWeylAlgebra.lean`) the odd elements `F⁺ = x`,
`F⁻ = ∂` and the even elements

`H = E + m/2`, `X = ½ r²`, `Y = −½ Δ`

satisfy the relations of the Lie superalgebra `𝔬𝔰𝔭(1|2)`:

`{x, x} = −2r²`, `{∂, ∂} = −2Δ`, `{∂, x} = −2H`, `[x, r²] = 0`, `[x, Δ] = −2∂`, `[x, H] = −x`,
`[r², Δ] = −4H`, `[H, r²] = 2r²`, `[H, Δ] = −2Δ`

(`pos_mul_pos_add`, `dirac_mul_dirac_add`, `dirac_mul_pos_add`, `pos_commute_normSq`,
`pos_mul_laplacian_sub`, `pos_mul_ospH_sub`, `normSq_mul_laplacian_sub`, `ospH_mul_normSq_sub`,
`ospH_mul_laplacian_sub`).  The Casimir element

`C = H² + 2(XY + YX) + ½(F⁺F⁻ − F⁻F⁺)`   (`ospCasimir`)

is a polynomial in the angular Dirac operator `Γ`:

`C = −Γ(m − 1 − Γ) + m(m − 2)/4`   (`ospCasimir_eq`),

through `2(XY + YX) = 4XY − 2H` (`two_smul_ospX_mul_ospY_add`) and
`r²Δ = E(E + m − 2) + Γ(m − 2 − Γ)` (`normSq_mul_laplacian`).  Everything is a computation in the
ring from `x∂ = −E − Γ`, `∂x = −m − E + Γ`, `[∂, E] = ∂`, `[E, x] = x`, `Γ∂ = ∂(m − 1 − Γ)` and
`Γx = x(m − 1 − Γ)`; the halves need an `ℝ`-algebra.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] {m : ℕ} (S : DiracWeylSystem R m)

/-! ## The relations in the ring -/

/-- `Δ = −∂²`. -/
theorem laplacian_eq_neg_dirac_mul_dirac : S.laplacian = -(S.dirac * S.dirac) := by
  rw [dirac_mul_dirac, neg_neg]

/-- `r² = −x²`. -/
theorem normSq_eq_neg_pos_mul_pos : S.normSq = -(S.pos * S.pos) := by
  rw [pos_mul_pos, neg_neg]

/-- `{x, x} = −2r²`. -/
theorem pos_mul_pos_add : S.pos * S.pos + S.pos * S.pos = -2 * S.normSq := by
  rw [pos_mul_pos]; noncomm_ring

/-- `{∂, ∂} = −2Δ`. -/
theorem dirac_mul_dirac_add : S.dirac * S.dirac + S.dirac * S.dirac = -2 * S.laplacian := by
  rw [dirac_mul_dirac]; noncomm_ring

/-- `{∂, x} = −(2E + m)`. -/
theorem dirac_mul_pos_add_nat :
    S.dirac * S.pos + S.pos * S.dirac = -(2 * S.euler + (m : R)) := by
  rw [dirac_mul_pos, pos_mul_dirac]; noncomm_ring

/-- `[x, r²] = 0`. -/
theorem pos_commute_normSq : S.pos * S.normSq = S.normSq * S.pos := by
  rw [normSq_eq_neg_pos_mul_pos]; noncomm_ring

/-- `[x, E] = −x`. -/
theorem pos_mul_euler_sub : S.pos * S.euler - S.euler * S.pos = -S.pos := by
  rw [euler_mul_pos]; noncomm_ring

/-- `[x, Δ] = −2∂`, from `∂²x − x∂² = −2∂` (`dirac_sq_mul_pos`). -/
theorem pos_mul_laplacian_sub : S.pos * S.laplacian - S.laplacian * S.pos = -2 * S.dirac := by
  have h := S.dirac_sq_mul_pos
  calc S.pos * S.laplacian - S.laplacian * S.pos
      = S.dirac * S.dirac * S.pos - S.pos * (S.dirac * S.dirac) := by
        rw [laplacian_eq_neg_dirac_mul_dirac]; noncomm_ring
    _ = -2 * S.dirac := by rw [h]; noncomm_ring

/-- `[E, r²] = 2r²`. -/
theorem euler_mul_normSq_sub : S.euler * S.normSq - S.normSq * S.euler = 2 * S.normSq := by
  have h : S.euler * S.pos - S.pos * S.euler = S.pos := by rw [euler_mul_pos]; abel
  calc S.euler * S.normSq - S.normSq * S.euler
      = -((S.euler * S.pos - S.pos * S.euler) * S.pos +
          S.pos * (S.euler * S.pos - S.pos * S.euler)) := by
        rw [normSq_eq_neg_pos_mul_pos]; noncomm_ring
    _ = 2 * S.normSq := by rw [h, normSq_eq_neg_pos_mul_pos]; noncomm_ring

/-- `[E, Δ] = −2Δ`. -/
theorem euler_mul_laplacian_sub :
    S.euler * S.laplacian - S.laplacian * S.euler = -2 * S.laplacian := by
  have h : S.euler * S.dirac - S.dirac * S.euler = -S.dirac := by rw [dirac_mul_euler]; abel
  calc S.euler * S.laplacian - S.laplacian * S.euler
      = -((S.euler * S.dirac - S.dirac * S.euler) * S.dirac +
          S.dirac * (S.euler * S.dirac - S.dirac * S.euler)) := by
        rw [laplacian_eq_neg_dirac_mul_dirac]; noncomm_ring
    _ = -2 * S.laplacian := by rw [h, laplacian_eq_neg_dirac_mul_dirac]; noncomm_ring

/-- `r²Δ = E(E + m − 2) + Γ(m − 2 − Γ)`, the Laplace–Beltrami operator being `Γ(m − 2 − Γ)`
(`laplaceBeltrami`). -/
theorem normSq_mul_laplacian :
    S.normSq * S.laplacian =
      S.euler * (S.euler + (m : R) - 2) + S.gamma * ((m : R) - 2 - S.gamma) := by
  rw [laplaceBeltrami]; abel

/-- `[r², Δ] = −2(2E + m)`. -/
theorem normSq_mul_laplacian_sub_nat :
    S.normSq * S.laplacian - S.laplacian * S.normSq = -2 * (2 * S.euler + (m : R)) := by
  -- `Δ r² = r² Δ + 2(2E + m)`, from `[x, Δ] = −2∂` and `{∂, x} = −(2E + m)`
  have h1 := S.pos_mul_laplacian_sub
  have h2 := S.dirac_mul_pos_add_nat
  have h1' : S.laplacian * S.pos = S.pos * S.laplacian + 2 * S.dirac := by
    have : S.laplacian * S.pos = S.pos * S.laplacian - (S.pos * S.laplacian -
      S.laplacian * S.pos) := by abel
    rw [this, h1]; noncomm_ring
  calc S.normSq * S.laplacian - S.laplacian * S.normSq
      = -(S.pos * S.pos * S.laplacian) + S.laplacian * S.pos * S.pos := by
        rw [normSq_eq_neg_pos_mul_pos]; noncomm_ring
    _ = -(S.pos * S.pos * S.laplacian) + (S.pos * S.laplacian + 2 * S.dirac) * S.pos := by
        rw [h1']
    _ = -(S.pos * S.pos * S.laplacian) + S.pos * (S.laplacian * S.pos) +
          2 * (S.dirac * S.pos) := by noncomm_ring
    _ = -(S.pos * S.pos * S.laplacian) + S.pos * (S.pos * S.laplacian + 2 * S.dirac) +
          2 * (S.dirac * S.pos) := by rw [h1']
    _ = 2 * (S.dirac * S.pos + S.pos * S.dirac) := by noncomm_ring
    _ = _ := by rw [h2]; noncomm_ring

/-! ## The step of the inversion formula -/

/-- `∂ xᵢ = xᵢ ∂ + eᵢ`. -/
theorem dirac_mul_X (i : Fin m) : S.dirac * S.X i = S.X i * S.dirac + S.G i := by
  classical
  simp only [dirac, Finset.sum_mul, Finset.mul_sum]
  have h : ∀ j, S.G j * S.D j * S.X i =
      S.X i * (S.G j * S.D j) + if j = i then S.G j else 0 := by
    intro j
    rw [mul_assoc, S.D_X, mul_add, ← mul_assoc, S.G_X, mul_assoc]
    split_ifs <;> simp
  simp_rw [h, Finset.sum_add_distrib]
  simp

/-- `∂ eᵢ = −eᵢ ∂ − 2∂ᵢ` (`dirac_mul_G_add_G_mul_dirac`). -/
theorem dirac_mul_G (i : Fin m) : S.dirac * S.G i = -(S.G i * S.dirac) - 2 * S.D i := by
  calc S.dirac * S.G i = (S.dirac * S.G i + S.G i * S.dirac) - S.G i * S.dirac := by abel
    _ = _ := by rw [S.dirac_mul_G_add_G_mul_dirac]; abel

/-- `∂ ∂ᵢ = ∂ᵢ ∂`. -/
theorem dirac_mul_D (i : Fin m) : S.dirac * S.D i = S.D i * S.dirac := by
  simp only [dirac, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, S.D_comm, ← mul_assoc, S.G_D, mul_assoc]

/-- `∂ x² = x² ∂ − 2x` (`pos_sq_mul_dirac`). -/
theorem dirac_mul_pos_mul_pos :
    S.dirac * S.pos * S.pos = S.pos * S.pos * S.dirac - 2 * S.pos := by
  rw [← S.pos_sq_mul_dirac]; noncomm_ring

/-- The operator `Bᵢ = xᵢ(2E + m) + x²∂ᵢ + x eᵢ` of the inversion formula: for `f` homogeneous of
degree `d`, `Bᵢ f = (m + 2d) xᵢ f + x(x ∂ᵢ f + eᵢ f)`. -/
def inversionStep (i : Fin m) : R :=
  S.X i * (2 * S.euler + (m : R)) + S.pos * S.pos * S.D i + S.pos * S.G i

/-- **`∂ Bᵢ = B'ᵢ ∂`**, `B'ᵢ = xᵢ(2E + m + 2) + x²∂ᵢ + x eᵢ`: `Bᵢ` maps monogenics to
monogenics. -/
theorem dirac_mul_inversionStep (i : Fin m) :
    S.dirac * S.inversionStep i =
      (S.X i * (2 * S.euler + (m : R) + 2) + S.pos * S.pos * S.D i + S.pos * S.G i) * S.dirac := by
  have hE := S.dirac_mul_euler
  have hm : S.dirac * (m : R) = (m : R) * S.dirac := (Nat.cast_commute m S.dirac).eq.symm
  have hGE : S.G i * S.euler = S.euler * S.G i := S.G_commute_euler i
  have hGm : S.G i * (m : R) = (m : R) * S.G i := (Nat.cast_commute m (S.G i)).eq.symm
  calc S.dirac * S.inversionStep i
      = (S.dirac * S.X i) * (2 * S.euler + (m : R)) + (S.dirac * S.pos * S.pos) * S.D i +
          (S.dirac * S.pos) * S.G i := by rw [inversionStep]; noncomm_ring
    _ = (S.X i * S.dirac + S.G i) * (2 * S.euler + (m : R)) +
          (S.pos * S.pos * S.dirac - 2 * S.pos) * S.D i +
          (-(S.pos * S.dirac) - 2 * S.euler - (m : R)) * S.G i := by
        rw [dirac_mul_X, dirac_mul_pos_mul_pos, dirac_mul_pos']
    _ = 2 * (S.X i * (S.dirac * S.euler)) + S.X i * (S.dirac * (m : R)) +
          (2 * (S.G i * S.euler) + S.G i * (m : R)) + S.pos * S.pos * (S.dirac * S.D i) -
          2 * S.pos * S.D i - 2 * (S.euler * S.G i) - (m : R) * S.G i -
          S.pos * (S.dirac * S.G i) := by noncomm_ring
    _ = 2 * (S.X i * (S.euler * S.dirac + S.dirac)) + S.X i * ((m : R) * S.dirac) +
          (2 * (S.euler * S.G i) + (m : R) * S.G i) + S.pos * S.pos * (S.D i * S.dirac) -
          2 * S.pos * S.D i - 2 * (S.euler * S.G i) - (m : R) * S.G i -
          S.pos * (-(S.G i * S.dirac) - 2 * S.D i) := by
        rw [hE, hm, hGE, hGm, dirac_mul_D, dirac_mul_G]
    _ = _ := by noncomm_ring

/-! ## The `𝔬𝔰𝔭(1|2)` basis and the Casimir element in an `ℝ`-algebra -/

variable [Algebra ℝ R]

/-- `H = E + m/2`. -/
def ospH : R := S.euler + ((m : ℝ) / 2) • (1 : R)

/-- `X = ½ r²`. -/
def ospX : R := (1 / 2 : ℝ) • S.normSq

/-- `Y = −½ Δ`. -/
def ospY : R := (-(1 / 2) : ℝ) • S.laplacian

/-- **The Casimir element** `C = H² + 2(XY + YX) + ½(F⁺F⁻ − F⁻F⁺)` of `𝔬𝔰𝔭(1|2)`, with
`F⁺ = x`, `F⁻ = ∂`. -/
def ospCasimir : R :=
  S.ospH * S.ospH + (2 : ℝ) • (S.ospX * S.ospY + S.ospY * S.ospX) +
    (1 / 2 : ℝ) • (S.pos * S.dirac - S.dirac * S.pos)

/-- The natural number `m` in an `ℝ`-algebra is `m • 1`. -/
theorem natCast_eq_real_smul_one : (m : R) = (m : ℝ) • (1 : R) := by
  rw [← Algebra.algebraMap_eq_smul_one, map_natCast]

/-- `2 = 2 • 1` in an `ℝ`-algebra. -/
theorem two_eq_real_smul_one : (2 : R) = (2 : ℝ) • (1 : R) := by
  rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]

/-- `2a = 2 • a` in an `ℝ`-algebra. -/
theorem two_mul_eq_smul (a : R) : 2 * a = (2 : ℝ) • a := by
  rw [Algebra.smul_def, map_ofNat]

/-- `2H = 2E + m`. -/
theorem two_smul_ospH : (2 : ℝ) • S.ospH = 2 * S.euler + (m : R) := by
  rw [ospH, two_mul_eq_smul, smul_add, smul_smul, natCast_eq_real_smul_one (R := R)]
  congr 2
  ring

/-- `{∂, x} = −2H`. -/
theorem dirac_mul_pos_add : S.dirac * S.pos + S.pos * S.dirac = -((2 : ℝ) • S.ospH) := by
  rw [dirac_mul_pos_add_nat, two_smul_ospH]

/-- `[x, H] = −x`. -/
theorem pos_mul_ospH_sub : S.pos * S.ospH - S.ospH * S.pos = -S.pos := by
  rw [ospH, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    ← pos_mul_euler_sub]
  abel

/-- `[r², Δ] = −4H`. -/
theorem normSq_mul_laplacian_sub :
    S.normSq * S.laplacian - S.laplacian * S.normSq = -((4 : ℝ) • S.ospH) := by
  rw [normSq_mul_laplacian_sub_nat, ← two_smul_ospH]
  simp only [neg_mul, mul_smul_comm, two_mul_eq_smul]
  module

/-- `[H, r²] = 2r²`. -/
theorem ospH_mul_normSq_sub : S.ospH * S.normSq - S.normSq * S.ospH = 2 * S.normSq := by
  rw [ospH, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    ← euler_mul_normSq_sub]
  abel

/-- `[H, Δ] = −2Δ`. -/
theorem ospH_mul_laplacian_sub :
    S.ospH * S.laplacian - S.laplacian * S.ospH = -2 * S.laplacian := by
  rw [ospH, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    ← euler_mul_laplacian_sub]
  abel

/-- `[X, Y] = H`. -/
theorem ospX_mul_ospY_sub : S.ospX * S.ospY - S.ospY * S.ospX = S.ospH := by
  have h' : S.laplacian * S.normSq = S.normSq * S.laplacian + (4 : ℝ) • S.ospH := by
    rw [← neg_neg ((4 : ℝ) • S.ospH), ← S.normSq_mul_laplacian_sub]; abel
  simp only [ospX, ospY, smul_mul_assoc, mul_smul_comm]
  rw [h']
  module

/-- **`2(XY + YX) = 4XY − 2H`**. -/
theorem two_smul_ospX_mul_ospY_add :
    (2 : ℝ) • (S.ospX * S.ospY + S.ospY * S.ospX) = (4 : ℝ) • (S.ospX * S.ospY) -
      (2 : ℝ) • S.ospH := by
  rw [← S.ospX_mul_ospY_sub]
  module

/-- `XY = −¼ r²Δ`. -/
theorem ospX_mul_ospY : S.ospX * S.ospY = (-(1 / 4) : ℝ) • (S.normSq * S.laplacian) := by
  simp only [ospX, ospY, smul_mul_assoc, mul_smul_comm, smul_smul]
  norm_num

/-- `H² = E(E + m) + m²/4`. -/
theorem ospH_mul_ospH : S.ospH * S.ospH =
    S.euler * (S.euler + (m : R)) + ((m : ℝ) ^ 2 / 4) • (1 : R) := by
  simp only [ospH, natCast_eq_real_smul_one (R := R), mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  module

/-- **The Casimir element through `Γ`** ([6], recalled in [BDeSES08, (1)]):
`C = −Γ(m − 1 − Γ) + m(m − 2)/4`. -/
theorem ospCasimir_eq :
    S.ospCasimir = -(S.gamma * ((m : R) - 1 - S.gamma)) + ((m : ℝ) * (m - 2) / 4) • (1 : R) := by
  have hXY := S.ospX_mul_ospY
  have hL := S.normSq_mul_laplacian
  have h2 := S.two_smul_ospX_mul_ospY_add
  have hpd : S.pos * S.dirac - S.dirac * S.pos =
      (2 : ℝ) • (-S.gamma) + (m : ℝ) • (1 : R) := by
    rw [pos_mul_dirac, dirac_mul_pos, natCast_eq_real_smul_one (R := R)]
    module
  rw [ospCasimir, h2, hXY, hL, hpd, ospH_mul_ospH, ospH]
  simp only [natCast_eq_real_smul_one (R := R), two_eq_real_smul_one (R := R), mul_add, mul_sub,
    mul_smul_comm, smul_smul, mul_one, smul_add, smul_sub, smul_neg, mul_neg, neg_mul]
  module

end DiracWeylSystem

end ClassicalAnalysis

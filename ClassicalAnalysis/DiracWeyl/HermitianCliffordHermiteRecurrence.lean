/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianGaussShift

/-!
# The recurrences of the Hermitean Clifford–Hermite operators

[BDeSDeSS07, §4]: in any Dirac–Weyl system on `ℝ^{n+n}`, with `a = ∂_z`, `b = ∂_z†` and `Δ`,
`a² = b² = 0` and `Δ = 4(ab + ba)` give `4 bab = bΔ` and `4 aba = aΔ` (`four_smul_hDiracDagger_mul_hDirac_mul_hDiracDagger`,
`four_smul_hDirac_mul_hDiracDagger_mul_hDirac`). Applied to the Gaussian shift `a = ∂_z − ½z†`,
`b = ∂_z† − ½z` (`DiracWeylSystem.gaussShift`), whose words `bΔᵖ`, `aΔᵖ`, `abΔᵖ`, `baΔᵖ` give the
`h`-Clifford–Hermite polynomials on `1`, these are the paper's recurrences: the creation of the
even types from the odd ones and back, `H_{2p+1}^{(1)} = 4(−½z + ∂_z†)H_{2p}^{(3)}`, the recurrences
within one type, `H_{2p+1}^{(1)} = 4(−½z + ∂_z†)(−½z† + ∂_z)H_{2p−1}^{(1)}`, their closed forms, and
(4.7), `H_{2p+2}^{(3)} + H_{2p+2}^{(4)} = ¼Δ^{p+1}`. With `(−∂_X)² = Δ'`'s sign, `(−∂_X)^{2p} = (−1)ᵖΔᵖ`
(`neg_dirac_pow_two_mul`), which on `1` is the radial `H_{2p}` and gives (4.2).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (S : DiracWeylSystem R m)

omit [Algebra ℂ R] in
/-- **`(−∂_X)^{2p} = (−1)ᵖ Δᵖ`**. -/
private theorem neg_dirac_pow_two_mul (p : ℕ) : (-S.dirac) ^ (2 * p) = (-1 : R) ^ p * S.laplacian ^ p := by
  rw [pow_mul, neg_sq, sq, dirac_mul_dirac, neg_eq_neg_one_mul, (Commute.neg_one_left _).mul_pow]

variable {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **`4 ∂_z†∂_z∂_z† = ∂_z†Δ`**. -/
private theorem four_smul_hDiracDagger_mul_hDirac_mul_hDiracDagger :
    (4 : ℂ) • (S.hDiracDagger * S.hDirac * S.hDiracDagger) = S.hDiracDagger * S.laplacian := by
  rw [laplacian_eq, mul_smul_comm, mul_add, ← mul_assoc S.hDiracDagger S.hDiracDagger,
    hDiracDagger_mul_hDiracDagger, zero_mul, add_zero, mul_assoc]

/-- **`4 ∂_z∂_z†∂_z = ∂_zΔ`**. -/
private theorem four_smul_hDirac_mul_hDiracDagger_mul_hDirac :
    (4 : ℂ) • (S.hDirac * S.hDiracDagger * S.hDirac) = S.hDirac * S.laplacian := by
  rw [laplacian_eq, mul_smul_comm, mul_add, ← mul_assoc S.hDirac S.hDirac, hDirac_mul_hDirac,
    zero_mul, zero_add, mul_assoc]

/-- **The odd types from the even ones**: `∂_z†Δ^{p+1} = 4 ∂_z†(∂_z∂_z†Δᵖ)`. -/
theorem hDiracDagger_mul_laplacian_pow_succ (p : ℕ) :
    S.hDiracDagger * S.laplacian ^ (p + 1) =
      (4 : ℂ) • (S.hDiracDagger * (S.hDirac * S.hDiracDagger * S.laplacian ^ p)) := by
  rw [pow_succ', ← mul_assoc, ← four_smul_hDiracDagger_mul_hDirac_mul_hDiracDagger, smul_mul_assoc]
  simp only [mul_assoc]

/-- **The odd types from the even ones**: `∂_zΔ^{p+1} = 4 ∂_z(∂_z†∂_zΔᵖ)`. -/
theorem hDirac_mul_laplacian_pow_succ (p : ℕ) :
    S.hDirac * S.laplacian ^ (p + 1) =
      (4 : ℂ) • (S.hDirac * (S.hDiracDagger * S.hDirac * S.laplacian ^ p)) := by
  rw [pow_succ', ← mul_assoc, ← four_smul_hDirac_mul_hDiracDagger_mul_hDirac, smul_mul_assoc]
  simp only [mul_assoc]

/-- **Within type I**: `∂_z†Δ^{p+1} = 4 ∂_z†∂_z(∂_z†Δᵖ)`. -/
theorem hDiracDagger_mul_laplacian_pow_succ' (p : ℕ) :
    S.hDiracDagger * S.laplacian ^ (p + 1) =
      (4 : ℂ) • (S.hDiracDagger * S.hDirac * (S.hDiracDagger * S.laplacian ^ p)) := by
  rw [hDiracDagger_mul_laplacian_pow_succ]
  simp only [mul_assoc]

/-- **Within type II**: `∂_zΔ^{p+1} = 4 ∂_z∂_z†(∂_zΔᵖ)`. -/
theorem hDirac_mul_laplacian_pow_succ' (p : ℕ) :
    S.hDirac * S.laplacian ^ (p + 1) =
      (4 : ℂ) • (S.hDirac * S.hDiracDagger * (S.hDirac * S.laplacian ^ p)) := by
  rw [hDirac_mul_laplacian_pow_succ]
  simp only [mul_assoc]

/-- **Within type III**: `∂_z∂_z†Δ^{p+1} = 4 ∂_z∂_z†(∂_z∂_z†Δᵖ)`. -/
theorem hDirac_mul_hDiracDagger_mul_laplacian_pow_succ (p : ℕ) :
    S.hDirac * S.hDiracDagger * S.laplacian ^ (p + 1) =
      (4 : ℂ) • (S.hDirac * S.hDiracDagger * (S.hDirac * S.hDiracDagger * S.laplacian ^ p)) := by
  rw [mul_assoc, hDiracDagger_mul_laplacian_pow_succ, mul_smul_comm]
  simp only [mul_assoc]

/-- **Within type IV**: `∂_z†∂_zΔ^{p+1} = 4 ∂_z†∂_z(∂_z†∂_zΔᵖ)`. -/
theorem hDiracDagger_mul_hDirac_mul_laplacian_pow_succ (p : ℕ) :
    S.hDiracDagger * S.hDirac * S.laplacian ^ (p + 1) =
      (4 : ℂ) • (S.hDiracDagger * S.hDirac * (S.hDiracDagger * S.hDirac * S.laplacian ^ p)) := by
  rw [mul_assoc, hDirac_mul_laplacian_pow_succ, mul_smul_comm]
  simp only [mul_assoc]

/-- **The closed form of type I**: `∂_z†Δᵖ = 4ᵖ (∂_z†∂_z)ᵖ ∂_z†`. -/
theorem hDiracDagger_mul_laplacian_pow (p : ℕ) :
    S.hDiracDagger * S.laplacian ^ p =
      ((4 : ℂ) ^ p) • ((S.hDiracDagger * S.hDirac) ^ p * S.hDiracDagger) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [hDiracDagger_mul_laplacian_pow_succ', ih, mul_smul_comm, smul_smul, pow_succ', pow_succ']
    simp only [mul_assoc]

/-- **The closed form of type II**: `∂_zΔᵖ = 4ᵖ (∂_z∂_z†)ᵖ ∂_z`. -/
theorem hDirac_mul_laplacian_pow (p : ℕ) :
    S.hDirac * S.laplacian ^ p = ((4 : ℂ) ^ p) • ((S.hDirac * S.hDiracDagger) ^ p * S.hDirac) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [hDirac_mul_laplacian_pow_succ', ih, mul_smul_comm, smul_smul, pow_succ', pow_succ']
    simp only [mul_assoc]

/-- **The closed form of type III**: `∂_z∂_z†Δᵖ = 4ᵖ (∂_z∂_z†)ᵖ ∂_z∂_z†`. -/
theorem hDirac_mul_hDiracDagger_mul_laplacian_pow (p : ℕ) :
    S.hDirac * S.hDiracDagger * S.laplacian ^ p =
      ((4 : ℂ) ^ p) • ((S.hDirac * S.hDiracDagger) ^ p * (S.hDirac * S.hDiracDagger)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [hDirac_mul_hDiracDagger_mul_laplacian_pow_succ, ih, mul_smul_comm, smul_smul, pow_succ', pow_succ']
    simp only [mul_assoc]

/-- **The closed form of type IV**: `∂_z†∂_zΔᵖ = 4ᵖ (∂_z†∂_z)ᵖ ∂_z†∂_z`. -/
theorem hDiracDagger_mul_hDirac_mul_laplacian_pow (p : ℕ) :
    S.hDiracDagger * S.hDirac * S.laplacian ^ p =
      ((4 : ℂ) ^ p) • ((S.hDiracDagger * S.hDirac) ^ p * (S.hDiracDagger * S.hDirac)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [hDiracDagger_mul_hDirac_mul_laplacian_pow_succ, ih, mul_smul_comm, smul_smul, pow_succ', pow_succ']
    simp only [mul_assoc]

/-- **(4.7)**: `∂_z∂_z†Δᵖ + ∂_z†∂_zΔᵖ = ¼Δ^{p+1}`. -/
theorem hDirac_mul_hDiracDagger_add_mul_laplacian_pow (p : ℕ) :
    S.hDirac * S.hDiracDagger * S.laplacian ^ p + S.hDiracDagger * S.hDirac * S.laplacian ^ p =
      (1 / 4 : ℂ) • S.laplacian ^ (p + 1) := by
  rw [← add_mul, pow_succ', laplacian_eq, smul_mul_assoc, smul_smul]
  norm_num

end DiracWeylSystem

end ClassicalAnalysis

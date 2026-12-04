/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracWeylAlgebra

/-!
# A shifted position vector and the powers of the vector variable on a vacuum

In a complex algebra `R` with a Dirac–Weyl system `(Dᵢ, Xᵢ, Gᵢ)`, the shifted coordinates `Xᵢ − cᵢ`, `cᵢ ∈ ℂ`,
satisfy the same relations (`DiracWeylSystem.shift`): for `c = it` the position vector becomes the complex vector
variable `x − it` of [BDeSDeSS08, §3].  On a vector `v` of an `R`-module killed by every `Dᵢ` (a constant function)
the powers of the position vector obey the fundamental formulae

`∂ (xⁿ v) = −Bₙ xⁿ⁻¹ v`, `B_{2j} = 2j`, `B_{2j+1} = 2j + m`

(`dirac_smul_pos_pow_two_mul`, `dirac_smul_pos_pow_two_mul_add_one`), from `∂x + x∂ = −m − 2E` and
`E xⁿ v = n xⁿ v`, and for an inner spherical monogenic `v` of degree `d` (`∂v = 0`, `Ev = d v`) with `m + 2d` for `m`
(`dirac_smul_pos_pow_fundamental'`).  With `W = ⟨x, c⟩` (`linForm`) and `[x − ∂, W] = −c` (`sub_dirac_mul_linForm`):
`(x − ∂)ᵏ Wᵖ = ∑_{b ≤ k} (p)_b W^{p−b} B_{k,b}` and `(x − ∂ − ic)ᵏ = ∑_{b ≤ k} iᵇ B_{k,b}`
(`ring_pow_mul_pow_of_commutator`, `ring_sub_smul_pow`, `B = commCoeff`), the algebra behind the zonal expansion of
[BDeSDeSS08, §4].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] {m : ℕ} (S : DiracWeylSystem R m)

variable [Algebra ℂ R] in
/-- **The shifted system** `(Dᵢ, Xᵢ − cᵢ, Gᵢ)`. -/
def shift (c : Fin m → ℂ) : DiracWeylSystem R m where
  D := S.D
  X j := S.X j - algebraMap ℂ R (c j)
  D_comm := S.D_comm
  X_comm i j := by
    simp only [mul_sub, sub_mul]
    rw [S.X_comm i j, Algebra.commutes (c i) (S.X j), ← Algebra.commutes (c j) (S.X i), ← map_mul, ← map_mul,
      mul_comm (c i)]
    abel
  D_X i j := by
    rw [mul_sub, S.D_X, ← Algebra.commutes, sub_mul]
    abel
  G := S.G
  G_D := S.G_D
  G_X i j := by rw [mul_sub, sub_mul, S.G_X, Algebra.commutes]
  G_sq := S.G_sq
  G_anticomm := S.G_anticomm

variable [Algebra ℂ R] in
theorem shift_dirac (c : Fin m → ℂ) : (S.shift c).dirac = S.dirac := rfl

variable [Algebra ℂ R] in
theorem shift_pos (c : Fin m → ℂ) : (S.shift c).pos = S.pos - ∑ i, c i • S.G i := by
  rw [pos, pos, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change S.G i * (S.X i - algebraMap ℂ R (c i)) = _
  rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def]

/-- `∂x + x∂ = −m − 2E`. -/
theorem dirac_mul_pos_add_pos_mul_dirac :
    S.dirac * S.pos + S.pos * S.dirac = -(m : R) - 2 * S.euler := by
  rw [dirac_mul_pos, pos_mul_dirac, two_mul]
  abel

/-- `∂ⱼ x = x ∂ⱼ + eⱼ`. -/
theorem D_mul_pos (j : Fin m) : S.D j * S.pos = S.pos * S.D j + S.G j := by
  have h : ∀ i, S.D j * (S.G i * S.X i) = S.G i * S.X i * S.D j + if j = i then S.G i else 0 := fun i => by
    rw [← mul_assoc, ← S.G_D, mul_assoc, S.D_X, mul_add, mul_assoc]
    split_ifs <;> simp
  simp only [pos, mul_sum, sum_mul, h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

/-- `∂ⱼ ∂ = ∂ ∂ⱼ`. -/
theorem D_mul_dirac (j : Fin m) : S.D j * S.dirac = S.dirac * S.D j := by
  simp only [dirac, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← S.G_D, mul_assoc, S.D_comm, mul_assoc]

section Vacuum

variable {M : Type*} [AddCommGroup M] [Module R M] {v : M}

include S in
/-- `E v = 0` for a vacuum `v`. -/
theorem euler_smul_of_D (hv : ∀ j, S.D j • v = 0) : S.euler • v = 0 := by
  simp only [WeylSystem.euler, sum_smul, mul_smul, hv, smul_zero, sum_const_zero]

/-- `E xⁿ v = (n + d) xⁿ v` for `E v = d v`. -/
theorem euler_smul_pos_pow' {d : ℕ} (he : S.euler • v = d • v) (n : ℕ) :
    S.euler • ((S.pos ^ n) • v) = (n + d) • ((S.pos ^ n) • v) := by
  induction n with
  | zero => rw [pow_zero, one_smul, he, zero_add]
  | succ n ih =>
    rw [pow_succ', mul_smul, ← mul_smul, euler_mul_pos, add_smul, mul_smul, ih, smul_comm, add_right_comm,
      succ_nsmul]

/-- `∂ x^{n+1} v = −x ∂ xⁿ v − (m + 2(n + d)) xⁿ v` for `E v = d v`. -/
theorem dirac_smul_pos_pow_succ' {d : ℕ} (he : S.euler • v = d • v) (n : ℕ) :
    S.dirac • ((S.pos ^ (n + 1)) • v) =
      -(S.pos • (S.dirac • ((S.pos ^ n) • v))) - (m + 2 * (n + d)) • ((S.pos ^ n) • v) := by
  have h := congrArg (fun T : R => T • ((S.pos ^ n) • v)) (S.dirac_mul_pos_add_pos_mul_dirac)
  simp only [add_smul, sub_smul, neg_smul, mul_smul, euler_smul_pos_pow' S he] at h
  rw [pow_succ', mul_smul, eq_sub_of_add_eq h, two_smul, Nat.cast_smul_eq_nsmul,
    show m + 2 * (n + d) = m + (n + d) + (n + d) by ring, add_nsmul, add_nsmul]
  generalize S.pos ^ n • v = w
  simp only [add_nsmul]
  abel

/-- `∂ v = 0`. -/
theorem dirac_smul_of_D (hv : ∀ j, S.D j • v = 0) : S.dirac • v = 0 := by
  simp only [dirac, sum_smul, mul_smul, hv, smul_zero, sum_const_zero]

/-- **The fundamental formulae** for `∂ v = 0`, `E v = d v` (an inner spherical monogenic of degree `d`):
`∂ x^{2j+1} v = −(2j + m + 2d) x^{2j} v` and `∂ x^{2j+2} v = −(2j + 2) x^{2j+1} v`. -/
theorem dirac_smul_pos_pow_fundamental' {d : ℕ} (hd : S.dirac • v = 0) (he : S.euler • v = d • v) (j : ℕ) :
    S.dirac • ((S.pos ^ (2 * j + 1)) • v) = -((2 * j + (m + 2 * d)) • ((S.pos ^ (2 * j)) • v)) ∧
      S.dirac • ((S.pos ^ (2 * j + 2)) • v) = -((2 * j + 2) • ((S.pos ^ (2 * j + 1)) • v)) := by
  have step : ∀ n, S.pos • ((S.pos ^ n) • v) = (S.pos ^ (n + 1)) • v := fun n => by
    rw [← mul_smul, ← pow_succ']
  have comm : ∀ (k n : ℕ), S.pos • (k • ((S.pos ^ n) • v)) = k • ((S.pos ^ (n + 1)) • v) := fun k n => by
    rw [smul_comm S.pos k, step]
  induction j with
  | zero =>
    have h1 := S.dirac_smul_pos_pow_succ' he 0
    rw [pow_zero, one_smul, hd, smul_zero, neg_zero, zero_sub] at h1
    have h2 := S.dirac_smul_pos_pow_succ' he 1
    simp only [mul_zero, zero_add, pow_one, pow_zero, one_smul] at h1 h2 ⊢
    rw [h1, smul_neg, smul_comm S.pos (m + 2 * d) v, neg_neg] at h2
    refine ⟨h1, ?_⟩
    rw [h2, show m + 2 * (1 + d) = 2 + (m + 2 * d) by ring]
    generalize S.pos • v = w
    generalize m + 2 * d = b
    rw [add_nsmul]
    abel
  | succ j ih =>
    have h1 := S.dirac_smul_pos_pow_succ' he (2 * j + 2)
    rw [ih.2, smul_neg, comm, neg_neg] at h1
    have h2 := S.dirac_smul_pos_pow_succ' he (2 * j + 2 + 1)
    rw [h1, smul_sub, comm, comm] at h2
    simp only [show 2 * j + 1 + 1 = 2 * j + 2 by ring, show 2 * j + 2 + 1 + 1 = 2 * j + 2 + 2 by ring] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring, show 2 * (j + 1) = 2 * j + 2 by ring, h1]
      generalize S.pos ^ (2 * j + 2) • v = w
      rw [show m + 2 * (2 * j + 2 + d) = (2 * j + 2) + ((2 * j + 2) + (m + 2 * d)) by ring]
      generalize 2 * j + 2 + (m + 2 * d) = b
      generalize 2 * j + 2 = a
      rw [add_nsmul]
      abel
    · rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by ring, show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring, h2,
        show m + 2 * (2 * j + 2 + 1 + d) = (m + 2 * (2 * j + 2 + d)) + 2 by ring]
      generalize S.pos ^ (2 * j + 2 + 1) • v = w
      generalize m + 2 * (2 * j + 2 + d) = b
      generalize 2 * j + 2 = a
      rw [add_nsmul, add_nsmul]
      abel

/-- **The fundamental formulae on a vacuum**: `∂ x^{2j+1} v = −(2j + m) x^{2j} v` and
`∂ x^{2j+2} v = −(2j + 2) x^{2j+1} v`. -/
theorem dirac_smul_pos_pow_fundamental (hv : ∀ j, S.D j • v = 0) (j : ℕ) :
    S.dirac • ((S.pos ^ (2 * j + 1)) • v) = -((2 * j + m) • ((S.pos ^ (2 * j)) • v)) ∧
      S.dirac • ((S.pos ^ (2 * j + 2)) • v) = -((2 * j + 2) • ((S.pos ^ (2 * j + 1)) • v)) := by
  have h := S.dirac_smul_pos_pow_fundamental' (d := 0) (S.dirac_smul_of_D hv)
    (by rw [euler_smul_of_D S hv, zero_smul]) j
  simpa using h

end Vacuum

/-! ## The linear form `⟨x, c⟩` -/

section Linear

variable [Algebra ℂ R]

/-- `⟨x, c⟩ = ∑ cⱼ xⱼ`. -/
def linForm (c : Fin m → ℂ) : R := ∑ j, c j • S.X j

/-- `c = ∑ cⱼ eⱼ`. -/
def vecConst (c : Fin m → ℂ) : R := ∑ j, c j • S.G j

theorem pos_mul_linForm (c : Fin m → ℂ) : S.pos * S.linForm c = S.linForm c * S.pos := by
  have ht : ∀ i j, S.G i * S.X i * (c j • S.X j) = c j • S.X j * (S.G i * S.X i) := fun i j => by
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, S.X_comm i j, ← mul_assoc, S.G_X i j, mul_assoc]
  simp only [pos, linForm, sum_mul, mul_sum, ht]
  rw [sum_comm]

theorem dirac_mul_linForm (c : Fin m → ℂ) :
    S.dirac * S.linForm c = S.linForm c * S.dirac + S.vecConst c := by
  have h : ∀ i j, S.G i * S.D i * (c j • S.X j) =
      c j • S.X j * (S.G i * S.D i) + if i = j then c j • S.G i else 0 := fun i j => by
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, S.D_X, mul_add, ← mul_assoc, S.G_X, mul_assoc]
    split_ifs <;> simp [smul_add]
  simp only [dirac, linForm, vecConst, mul_sum, sum_mul, h, sum_add_distrib]
  rw [sum_comm]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [sum_ite_eq]

theorem vecConst_mul_linForm (c c' : Fin m → ℂ) : S.vecConst c * S.linForm c' = S.linForm c' * S.vecConst c := by
  have ht : ∀ i j, c i • S.G i * (c' j • S.X j) = c' j • S.X j * (c i • S.G i) := fun i j => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, S.G_X, mul_comm (c i)]
  simp only [vecConst, linForm, sum_mul, mul_sum, ht]
  rw [sum_comm]

/-- `[x − ∂, ⟨x, c⟩] = −c`. -/
theorem sub_dirac_mul_linForm (c : Fin m → ℂ) :
    (S.pos - S.dirac) * S.linForm c = S.linForm c * (S.pos - S.dirac) - S.vecConst c := by
  rw [sub_mul, mul_sub, S.pos_mul_linForm, S.dirac_mul_linForm]; abel

end Linear

/-! ## Commuting powers of `⟨x, c⟩` past `(x − ∂)ᵏ` -/

/-- The coefficients `B_{k,b}`: `B_{0,0} = 1`, `B_{k+1,b} = A B_{k,b} − G B_{k,b−1}`. -/
def commCoeff (A G : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => A * commCoeff A G k 0
  | k + 1, b + 1 => A * commCoeff A G k (b + 1) - G * commCoeff A G k b

omit S in
theorem commCoeff_of_lt {A G : R} : ∀ k b, k < b → commCoeff A G k b = 0
  | 0, b + 1, _ => rfl
  | k + 1, b + 1, h => by
    rw [commCoeff, commCoeff_of_lt k (b + 1) (by omega), commCoeff_of_lt k b (by omega), mul_zero, mul_zero,
      sub_zero]

omit S in
/-- `A Wᵖ = Wᵖ A − p W^{p−1} G` when `[A, W] = −G`, `[G, W] = 0`. -/
theorem ring_mul_pow_of_commutator {A W G : R} (h : A * W = W * A - G) (hG : G * W = W * G) (p : ℕ) :
    A * W ^ (p + 1) = W ^ (p + 1) * A - (p + 1 : ℕ) • (W ^ p * G) := by
  induction p with
  | zero => simp [h]
  | succ p ih =>
    rw [pow_succ, ← mul_assoc, ih, sub_mul, mul_assoc, h, mul_sub, ← mul_assoc, ← pow_succ, smul_mul_assoc,
      mul_assoc, hG, ← mul_assoc, ← pow_succ, succ_nsmul _ (p + 1)]
    abel

omit S in
/-- **`Aᵏ Wᵖ = ∑_{b ≤ k} (p)_b W^{p−b} B_{k,b}`** (`(p)_b` the falling factorial). -/
theorem ring_pow_mul_pow_of_commutator {A W G : R} (h : A * W = W * A - G) (hG : G * W = W * G) (k p : ℕ) :
    A ^ k * W ^ p = ∑ b ∈ range (k + 1), (p.descFactorial b) • (W ^ (p - b) * commCoeff A G k b) := by
  induction k generalizing p with
  | zero => simp [commCoeff]
  | succ k ih =>
    have hq : ∀ q : ℕ, A * W ^ q = W ^ q * A - q • (W ^ (q - 1) * G) := fun q => by
      rcases q with _ | q
      · simp
      · rw [ring_mul_pow_of_commutator h hG q, Nat.add_sub_cancel]
    rw [pow_succ', mul_assoc, ih, mul_sum]
    simp only [mul_smul_comm, ← mul_assoc, hq, sub_mul, smul_sub, sum_sub_distrib]
    rw [sum_range_succ' _ (k + 1)]
    simp only [commCoeff, mul_sub, smul_sub, sum_sub_distrib, Nat.descFactorial_zero, one_smul, Nat.sub_zero]
    rw [sum_range_succ' (fun b => p.descFactorial b • (W ^ (p - b) * A * commCoeff A G k b)) k,
      sum_range_succ (fun b => p.descFactorial (b + 1) • (W ^ (p - (b + 1)) * (A * commCoeff A G k (b + 1)))) k,
      commCoeff_of_lt k (k + 1) (Nat.lt_succ_self k), mul_zero, mul_zero, smul_zero, add_zero]
    simp only [Nat.descFactorial_zero, one_smul, Nat.sub_zero, mul_assoc]
    have e : ∀ b ∈ range (k + 1), p.descFactorial b • ((p - b) • (W ^ (p - b - 1) * G) * commCoeff A G k b) =
        p.descFactorial (b + 1) • (W ^ (p - (b + 1)) * (G * commCoeff A G k b)) := fun b _ => by
      rw [smul_mul_assoc, smul_smul, Nat.descFactorial_succ, mul_comm (p - b), Nat.sub_sub, mul_assoc]
    rw [sum_congr rfl e]
    abel

omit S in
/-- **`(A − iG)ᵏ = ∑_{b ≤ k} iᵇ B_{k,b}`**. -/
theorem ring_sub_smul_pow [Algebra ℂ R] (A G : R) (k : ℕ) :
    (A - Complex.I • G) ^ k = ∑ b ∈ range (k + 1), Complex.I ^ b • commCoeff A G k b := by
  induction k with
  | zero => simp [commCoeff]
  | succ k ih =>
    rw [pow_succ', ih, mul_sum, sum_range_succ' _ (k + 1)]
    simp only [commCoeff, smul_sub, sum_sub_distrib, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
      pow_zero, one_smul]
    rw [sum_range_succ' (fun b => Complex.I ^ b • (A * commCoeff A G k b)) k,
      sum_range_succ (fun b => Complex.I ^ (b + 1) • (A * commCoeff A G k (b + 1))) k,
      commCoeff_of_lt k (k + 1) (Nat.lt_succ_self k), mul_zero, smul_zero, add_zero, pow_zero, one_smul]
    simp only [pow_succ, mul_comm (Complex.I ^ _) Complex.I]
    abel

end DiracWeylSystem

end ClassicalAnalysis

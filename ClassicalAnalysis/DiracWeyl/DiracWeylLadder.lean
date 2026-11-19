/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracWeylAlgebra
public import ClassicalAnalysis.Operator.LadderOperators

/-!
# The ladder relations of `eⱼ`, `x`, `∂`, `xⱼ`, `∂ⱼ` for `O₁` and `O₂`

In a Dirac–Weyl system (`ClassicalAnalysis/DiracWeyl/DiracWeylAlgebra.lean`), with
`O₁ = ½(∂ − x)(∂ + x)`, `O₂ = ½(∂ + x)(∂ − x)` and `P = ½(∂² − x²)`, the relations
[BDeSS06b, §5] reads off:

* `laplaceBeltrami` — **`Γ(m − 2 − Γ) = r²Δ − E(E + m − 2)`**, so the Laplace–Beltrami operator
  `Δ* = Γ(m − 2 − Γ)` commutes with every `eⱼ` (`G_commute_laplaceBeltrami`);
* `G_commute_halfOsc`, `gamma_commute_halfOsc` — `P` commutes with `eⱼ` and `Γ`;
* `gamma_anticomm_G_two` — for `m = 2`, `Γ eⱼ = −eⱼ Γ`, so `isAntiLadder_G_of_anticomm` —
  `eⱼ ∈ χ⁻_{−m,m}`;
* `tau`, `delta` — `τⱼ = −(Γ eⱼ + eⱼ(Γ − m + 2))`, `δⱼ = [Γ, eⱼ]`; `isLadder_tau` —
  `τⱼ ∈ χ⁺_{0,0}`; `gamma_mul_delta` — `Γ δⱼ = (m − 2)δⱼ − δⱼ Γ`; `isAntiLadder_delta` —
  `δⱼ ∈ χ⁻_{−2,2}`; `tau_add_delta` — `τⱼ + δⱼ = eⱼ(m − 2 − 2Γ)`;
  `commute_tau_of_commute`, `commute_delta_of_commute`, `commute_gammaShift_of_commute` — what
  commutes with `eⱼ` and `Γ` commutes with `τⱼ`, `δⱼ` and `m − 2 − 2Γ`;
* `halfOsc_comm_pos`, `halfOsc_comm_dirac` — **`[P, x] = −∂`, `[P, ∂] = −x`**;
* `opOne_mul_pos`, `opTwo_mul_pos`, `opOne_mul_dirac`, `opTwo_mul_dirac` —
  `O₁x = xO₂ − x − ∂`, `O₂x = xO₁ + x − ∂`, `O₁∂ = ∂O₂ − ∂ − x`, `O₂∂ = ∂O₁ + ∂ − x`;
* `isAntiLadder_pos_add_dirac`, `isAntiLadder_pos_sub_dirac` — `x + ∂ ∈ χ⁻_{−2,0}`,
  `x − ∂ ∈ χ⁻_{0,2}`;
* `pos_mul_G_add_G_mul_pos`, `dirac_mul_G_add_G_mul_dirac` — `x eⱼ + eⱼ x = −2xⱼ`,
  `∂ eⱼ + eⱼ ∂ = −2∂ⱼ`; `X_eq_pos_G`, `D_eq_dirac_G` — `xⱼ = −½(x eⱼ + eⱼ x)`,
  `∂ⱼ = −½(∂ eⱼ + eⱼ ∂)`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] {m : ℕ} (S : DiracWeylSystem R m)

theorem G_commute_X_D (k i j : Fin m) : S.G k * (S.X i * S.D j) = S.X i * S.D j * S.G k := by
  rw [← mul_assoc, S.G_X, mul_assoc, S.G_D, mul_assoc]

theorem G_commute_laplacian (k : Fin m) : S.G k * S.laplacian = S.laplacian * S.G k := by
  simp only [WeylSystem.laplacian, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, S.G_D, mul_assoc, S.G_D, mul_assoc]

theorem G_commute_normSq (k : Fin m) : S.G k * S.normSq = S.normSq * S.G k := by
  simp only [WeylSystem.normSq, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, S.G_X, mul_assoc, S.G_X, mul_assoc]

theorem dirac_mul_pos' : S.dirac * S.pos = -(S.pos * S.dirac) - 2 * S.euler - (m : R) := by
  rw [dirac_mul_pos, pos_mul_dirac]; noncomm_ring

/-- **`Γ(m − 2 − Γ) = r²Δ − E(E + m − 2)`**: the Laplace–Beltrami operator. -/
theorem laplaceBeltrami :
    S.gamma * ((m : R) - 2 - S.gamma) = S.normSq * S.laplacian - S.euler * (S.euler + (m : R) - 2) := by
  have hXE : S.pos * S.euler = S.euler * S.pos - S.pos := by rw [euler_mul_pos]; abel
  have key : S.normSq * S.laplacian = -(S.euler * (-S.euler - S.gamma)) + 2 * (-S.euler - S.gamma) -
      (-S.euler - S.gamma) * (m : R) + (-S.euler - S.gamma) * S.gamma := by
    calc S.normSq * S.laplacian = (S.pos * S.pos) * (S.dirac * S.dirac) := by
          rw [pos_mul_pos, dirac_mul_dirac, neg_mul_neg]
      _ = S.pos * (S.pos * S.dirac) * S.dirac := by noncomm_ring
      _ = -((S.pos * S.euler) * S.dirac) - S.pos * (S.gamma * S.dirac) := by
          rw [pos_mul_dirac]; noncomm_ring
      _ = -((S.euler * S.pos - S.pos) * S.dirac) - S.pos * (S.dirac * ((m : R) - 1 - S.gamma)) := by
          rw [hXE, gamma_mul_dirac]
      _ = -(S.euler * (S.pos * S.dirac)) + 2 * (S.pos * S.dirac) - (S.pos * S.dirac) * (m : R) +
          (S.pos * S.dirac) * S.gamma := by noncomm_ring
      _ = _ := by rw [pos_mul_dirac]
  rw [key]
  noncomm_ring

/-- `eⱼ` commutes with `E`, `Δ` and `r²`, hence with the Laplace–Beltrami operator
`Γ(m − 2 − Γ)`. -/
theorem G_commute_laplaceBeltrami (k : Fin m) :
    Commute (S.G k) (S.gamma * ((m : R) - 2 - S.gamma)) := by
  rw [laplaceBeltrami]
  have hE : Commute (S.G k) S.euler := S.G_commute_euler k
  have hL : Commute (S.G k) S.laplacian := S.G_commute_laplacian k
  have hN : Commute (S.G k) S.normSq := S.G_commute_normSq k
  exact (hN.mul_right hL).sub_right (hE.mul_right ((hE.add_right
    (Nat.cast_commute m _).symm).sub_right (Commute.ofNat_right _ 2)))

/-! ## `P = ½(∂² − x²)` -/

variable [Algebra ℂ R]

/-- `P = ½(∂² − x²) = ½(−Δ + r²)`. -/
def halfOsc : R := (1 / 2 : ℂ) • (S.dirac * S.dirac - S.pos * S.pos)

theorem halfOsc_eq : S.halfOsc = (1 / 2 : ℂ) • (-S.laplacian + S.normSq) := by
  rw [halfOsc, dirac_mul_dirac, pos_mul_pos, sub_neg_eq_add]

theorem opOne_eq_halfOsc : S.opOne = S.halfOsc + (S.gamma - ((m : ℂ) / 2) • 1) := S.opOne_eq

theorem opTwo_eq_halfOsc : S.opTwo = S.halfOsc - (S.gamma - ((m : ℂ) / 2) • 1) := S.opTwo_eq

theorem opOne_add_opTwo_halfOsc : S.opOne + S.opTwo = (2 : ℂ) • S.halfOsc := by
  rw [opOne_eq_halfOsc, opTwo_eq_halfOsc, two_smul]; abel

/-- `P = ½(O₁ + O₂)`. -/
theorem halfOsc_eq_half_opOne_add_opTwo : S.halfOsc = (1 / 2 : ℂ) • (S.opOne + S.opTwo) := by
  rw [opOne_add_opTwo_halfOsc, smul_smul]; norm_num

theorem G_commute_halfOsc (k : Fin m) : Commute (S.G k) S.halfOsc := by
  rw [halfOsc_eq]
  have hL : Commute (S.G k) S.laplacian := S.G_commute_laplacian k
  have hN : Commute (S.G k) S.normSq := S.G_commute_normSq k
  exact (hL.neg_right.add_right hN).smul_right _

theorem gamma_commute_halfOsc : Commute S.gamma S.halfOsc := by
  rw [halfOsc_eq]
  have hL : Commute S.gamma S.laplacian := S.gamma_commute_laplacian
  have hN : Commute S.gamma S.normSq := S.gamma_commute_normSq
  exact (hL.neg_right.add_right hN).smul_right _

/-- An element commuting with `P` and `Γ` is a ladder of degree `(0, 0)`. -/
theorem isLadder_of_commute {T : R} (hP : Commute S.halfOsc T) (hG : Commute S.gamma T) :
    IsLadder S.opOne S.opTwo T (0 : ℂ) 0 := by
  have hc : Commute (S.gamma - ((m : ℂ) / 2) • 1) T :=
    hG.sub_left ((Commute.one_left T).smul_left _)
  rw [isLadder_zero_iff, opOne_eq_halfOsc, opTwo_eq_halfOsc]
  exact ⟨(hP.add_left hc).eq, (hP.sub_left hc).eq⟩

/-- If `PT = TP` and `ΓT = cT − TΓ`, then `T` is an anti-ladder of degree `(c − m, m − c)`. -/
theorem isAntiLadder_of_commute {T : R} (c : ℤ) (hP : Commute S.halfOsc T)
    (hG : S.gamma * T = (c : R) * T - T * S.gamma) :
    IsAntiLadder S.opOne S.opTwo T ((c : ℂ) - m) ((m : ℂ) - c) := by
  rw [← map_intCast (algebraMap ℂ R) c, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at hG
  constructor
  · rw [opOne_eq_halfOsc, opTwo_eq_halfOsc]
    simp only [add_mul, sub_mul, mul_sub, hG, hP.eq, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
    module
  · rw [opOne_eq_halfOsc, opTwo_eq_halfOsc]
    simp only [sub_mul, mul_add, mul_sub, hG, hP.eq, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
    module

/-! ## `eⱼ` -/

omit [Algebra ℂ R] in
/-- For `m = 2`, **`Γ eⱼ = −eⱼ Γ`**. -/
theorem gamma_anticomm_G_two (S : DiracWeylSystem R 2) (k : Fin 2) :
    S.gamma * S.G k = -(S.G k * S.gamma) := by
  have hI0 : Ioi (0 : Fin 2) = {1} := by decide
  have hI1 : Ioi (1 : Fin 2) = ∅ := by decide
  simp only [gamma, Fin.sum_univ_two, hI0, hI1, sum_singleton, sum_empty, add_zero, neg_mul,
    mul_neg, neg_neg]
  set L := S.X 0 * S.D 1 - S.X 1 * S.D 0
  have h01 : S.G 1 * S.G 0 = -(S.G 0 * S.G 1) := by rw [S.G_anticomm 0 1 (by decide)]; abel
  have h00 := S.G_sq 0
  have h11 := S.G_sq 1
  fin_cases k
  · have hL : L * S.G 0 = S.G 0 * L := by
      simp only [L, mul_sub, sub_mul, S.G_commute_X_D]
    have key : S.G 0 * S.G 1 * L * S.G 0 = -(S.G 0 * (S.G 0 * S.G 1 * L)) := by
      calc S.G 0 * S.G 1 * L * S.G 0 = S.G 0 * (S.G 1 * S.G 0) * L := by
            rw [mul_assoc _ L, hL]; noncomm_ring
        _ = -(S.G 0 * (S.G 0 * S.G 1 * L)) := by rw [h01]; noncomm_ring
    show -(S.G 0 * S.G 1 * L * S.G 0) = S.G 0 * (S.G 0 * S.G 1 * L)
    rw [key, neg_neg]
  · have hL : L * S.G 1 = S.G 1 * L := by
      simp only [L, mul_sub, sub_mul, S.G_commute_X_D]
    have key : S.G 0 * S.G 1 * L * S.G 1 = -(S.G 1 * (S.G 0 * S.G 1 * L)) := by
      calc S.G 0 * S.G 1 * L * S.G 1 = S.G 0 * (S.G 1 * S.G 1) * L := by
            rw [mul_assoc _ L, hL]; noncomm_ring
        _ = -(S.G 1 * S.G 0 * S.G 1 * L) := by rw [h01]; noncomm_ring
        _ = -(S.G 1 * (S.G 0 * S.G 1 * L)) := by noncomm_ring
    show -(S.G 0 * S.G 1 * L * S.G 1) = S.G 1 * (S.G 0 * S.G 1 * L)
    rw [key, neg_neg]

/-- **If `Γ eⱼ = −eⱼ Γ`, then `eⱼ ∈ χ⁻_{−m,m}`**: `O₁eⱼ = eⱼO₂ − meⱼ`, `O₂eⱼ = eⱼO₁ + meⱼ`. -/
theorem isAntiLadder_G_of_anticomm (k : Fin m) (h : S.gamma * S.G k = -(S.G k * S.gamma)) :
    IsAntiLadder S.opOne S.opTwo (S.G k) (-(m : ℂ)) (m : ℂ) := by
  have := S.isAntiLadder_of_commute 0 (S.G_commute_halfOsc k).symm
    (by rw [h, Int.cast_zero, zero_mul]; abel)
  simpa using this

/-- `τⱼ = −(Γ eⱼ + eⱼ(Γ − m + 2))`. -/
def tau (k : Fin m) : R := -(S.gamma * S.G k + S.G k * (S.gamma - (m : R) + 2))

/-- `δⱼ = [Γ, eⱼ] = Γ eⱼ − eⱼ Γ`. -/
def delta (k : Fin m) : R := S.gamma * S.G k - S.G k * S.gamma

omit [Algebra ℂ R] in
/-- An element commuting with `eⱼ` and `Γ` commutes with `τⱼ`. -/
theorem commute_tau_of_commute {T : R} (k : Fin m) (hG : Commute T (S.G k))
    (hΓ : Commute T S.gamma) : Commute T (S.tau k) :=
  ((hΓ.mul_right hG).add_right (hG.mul_right ((hΓ.sub_right
    (Nat.cast_commute m _).symm).add_right (Commute.ofNat_right _ 2)))).neg_right

omit [Algebra ℂ R] in
/-- An element commuting with `eⱼ` and `Γ` commutes with `δⱼ`. -/
theorem commute_delta_of_commute {T : R} (k : Fin m) (hG : Commute T (S.G k))
    (hΓ : Commute T S.gamma) : Commute T (S.delta k) :=
  (hΓ.mul_right hG).sub_right (hG.mul_right hΓ)

omit [Algebra ℂ R] in
/-- An element commuting with `Γ` commutes with `m − 2 − 2Γ`. -/
theorem commute_gammaShift_of_commute {T : R} (hΓ : Commute T S.gamma) :
    Commute T ((m : R) - 2 - 2 * S.gamma) :=
  ((Nat.cast_commute m _).symm.sub_right (Commute.ofNat_right _ 2)).sub_right
    ((Commute.ofNat_right _ 2).mul_right hΓ)

omit [Algebra ℂ R] in
/-- **`[Γ, τⱼ] = [Δ*, eⱼ] = 0`**, `Δ* = Γ(m − 2 − Γ)`. -/
theorem gamma_mul_tau_sub (k : Fin m) : S.gamma * S.tau k - S.tau k * S.gamma =
    S.gamma * ((m : R) - 2 - S.gamma) * S.G k - S.G k * (S.gamma * ((m : R) - 2 - S.gamma)) := by
  simp only [tau, mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, Nat.cast_comm]
  noncomm_ring

omit [Algebra ℂ R] in
theorem gamma_commute_tau (k : Fin m) : Commute S.gamma (S.tau k) := by
  have h := S.gamma_mul_tau_sub k
  rw [(S.G_commute_laplaceBeltrami k).eq, sub_self, sub_eq_zero] at h
  exact h

theorem halfOsc_commute_tau (k : Fin m) : Commute S.halfOsc (S.tau k) :=
  S.commute_tau_of_commute k (S.G_commute_halfOsc k).symm S.gamma_commute_halfOsc.symm

/-- **Lemma 1: `τⱼ ∈ χ⁺_{0,0}`.** -/
theorem isLadder_tau (k : Fin m) : IsLadder S.opOne S.opTwo (S.tau k) (0 : ℂ) 0 :=
  S.isLadder_of_commute (S.halfOsc_commute_tau k) (S.gamma_commute_tau k)

omit [Algebra ℂ R] in
/-- **`Γ δⱼ = (m − 2)δⱼ − δⱼ Γ`**. -/
theorem gamma_mul_delta (k : Fin m) :
    S.gamma * S.delta k = ((m : R) - 2) * S.delta k - S.delta k * S.gamma := by
  rw [← sub_eq_zero]
  have e : S.gamma * S.delta k - (((m : R) - 2) * S.delta k - S.delta k * S.gamma) =
      S.G k * (S.gamma * ((m : R) - 2 - S.gamma)) -
        S.gamma * ((m : R) - 2 - S.gamma) * S.G k := by
    simp only [delta, mul_sub, sub_mul, mul_assoc, Nat.cast_comm]
    noncomm_ring
  rw [e, (S.G_commute_laplaceBeltrami k).eq, sub_self]

theorem halfOsc_commute_delta (k : Fin m) : Commute S.halfOsc (S.delta k) :=
  S.commute_delta_of_commute k (S.G_commute_halfOsc k).symm S.gamma_commute_halfOsc.symm

/-- **Lemma 1: `δⱼ ∈ χ⁻_{−2,2}`.** -/
theorem isAntiLadder_delta (k : Fin m) :
    IsAntiLadder S.opOne S.opTwo (S.delta k) (-2 : ℂ) 2 := by
  have := S.isAntiLadder_of_commute ((m : ℤ) - 2) (S.halfOsc_commute_delta k)
    (by push_cast; exact S.gamma_mul_delta k)
  simpa using this

omit [Algebra ℂ R] in
/-- **`τⱼ + δⱼ = eⱼ(m − 2 − 2Γ)`**. -/
theorem tau_add_delta (k : Fin m) : S.tau k + S.delta k = S.G k * ((m : R) - 2 - 2 * S.gamma) := by
  simp only [tau, delta]; noncomm_ring

/-- `m − 2 − 2Γ` is a ladder of degree `(0, 0)`. -/
theorem isLadder_gammaShift : IsLadder S.opOne S.opTwo ((m : R) - 2 - 2 * S.gamma) (0 : ℂ) 0 :=
  S.isLadder_of_commute (S.commute_gammaShift_of_commute S.gamma_commute_halfOsc.symm)
    (S.commute_gammaShift_of_commute (Commute.refl _))

/-! ## `x` and `∂` -/

omit [Algebra ℂ R] in
/-- `∂²x − x∂² = −2∂`. -/
theorem dirac_sq_mul_pos :
    S.dirac * S.dirac * S.pos - S.pos * (S.dirac * S.dirac) = -(2 * S.dirac) := by
  calc S.dirac * S.dirac * S.pos - S.pos * (S.dirac * S.dirac) =
        S.dirac * (S.dirac * S.pos) - S.pos * S.dirac * S.dirac := by noncomm_ring
    _ = S.dirac * (-(S.pos * S.dirac) - 2 * S.euler - (m : R)) - S.pos * S.dirac * S.dirac := by
        rw [dirac_mul_pos']
    _ = -((S.dirac * S.pos) * S.dirac) - 2 * (S.dirac * S.euler) - S.dirac * (m : R) -
        S.pos * S.dirac * S.dirac := by noncomm_ring
    _ = -((-(S.pos * S.dirac) - 2 * S.euler - (m : R)) * S.dirac) -
        2 * (S.euler * S.dirac + S.dirac) - (m : R) * S.dirac - S.pos * S.dirac * S.dirac := by
        rw [dirac_mul_pos', dirac_mul_euler, Nat.cast_comm]
    _ = -(2 * S.dirac) := by noncomm_ring

omit [Algebra ℂ R] in
/-- `x²∂ − ∂x² = 2x`. -/
theorem pos_sq_mul_dirac : S.pos * S.pos * S.dirac - S.dirac * (S.pos * S.pos) = 2 * S.pos := by
  calc S.pos * S.pos * S.dirac - S.dirac * (S.pos * S.pos) =
        S.pos * S.pos * S.dirac - (S.dirac * S.pos) * S.pos := by noncomm_ring
    _ = S.pos * S.pos * S.dirac - (-(S.pos * S.dirac) - 2 * S.euler - (m : R)) * S.pos := by
        rw [dirac_mul_pos']
    _ = S.pos * S.pos * S.dirac + S.pos * (S.dirac * S.pos) + 2 * (S.euler * S.pos) +
        (m : R) * S.pos := by noncomm_ring
    _ = S.pos * S.pos * S.dirac + S.pos * (-(S.pos * S.dirac) - 2 * S.euler - (m : R)) +
        2 * (S.pos * S.euler + S.pos) + S.pos * (m : R) := by
        rw [dirac_mul_pos', euler_mul_pos, Nat.cast_comm]
    _ = 2 * S.pos := by noncomm_ring

/-- **Lemma 2: `[½(∂² − x²), x] = −∂`**. -/
theorem halfOsc_comm_pos : S.halfOsc * S.pos - S.pos * S.halfOsc = -S.dirac := by
  have h1 := S.dirac_sq_mul_pos
  rw [halfOsc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub]
  have : S.dirac * S.dirac * S.pos - S.pos * S.pos * S.pos -
      (S.pos * (S.dirac * S.dirac) - S.pos * (S.pos * S.pos)) = -(2 * S.dirac) := by
    rw [← h1]; noncomm_ring
  rw [this, two_mul]
  module

/-- **Lemma 2: `[½(∂² − x²), ∂] = −x`**. -/
theorem halfOsc_comm_dirac : S.halfOsc * S.dirac - S.dirac * S.halfOsc = -S.pos := by
  have h2 := S.pos_sq_mul_dirac
  rw [halfOsc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub]
  have : S.dirac * S.dirac * S.dirac - S.pos * S.pos * S.dirac -
      (S.dirac * (S.dirac * S.dirac) - S.dirac * (S.pos * S.pos)) = -(2 * S.pos) := by
    rw [← h2]; noncomm_ring
  rw [this, two_mul]
  module

theorem halfOsc_mul_pos : S.halfOsc * S.pos = S.pos * S.halfOsc - S.dirac := by
  have := S.halfOsc_comm_pos
  rw [sub_eq_iff_eq_add] at this
  rw [this]; abel

theorem halfOsc_mul_dirac : S.halfOsc * S.dirac = S.dirac * S.halfOsc - S.pos := by
  have := S.halfOsc_comm_dirac
  rw [sub_eq_iff_eq_add] at this
  rw [this]; abel

theorem opOne_mul_pos : S.opOne * S.pos = S.pos * S.opTwo - S.pos - S.dirac := by
  rw [opOne_eq_halfOsc, opTwo_eq_halfOsc, add_mul, sub_mul, halfOsc_mul_pos, gamma_mul_pos,
    smul_mul_assoc, one_mul, DiracWeylSystem.natCast_eq_smul_one R]
  simp only [mul_sub, mul_smul_comm, mul_one]
  module

theorem opTwo_mul_pos : S.opTwo * S.pos = S.pos * S.opOne + S.pos - S.dirac := by
  rw [opOne_eq_halfOsc, opTwo_eq_halfOsc, sub_mul, sub_mul, halfOsc_mul_pos, gamma_mul_pos,
    smul_mul_assoc, one_mul, DiracWeylSystem.natCast_eq_smul_one R]
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one]
  module

theorem opOne_mul_dirac : S.opOne * S.dirac = S.dirac * S.opTwo - S.dirac - S.pos := by
  rw [opOne_eq_halfOsc, opTwo_eq_halfOsc, add_mul, sub_mul, halfOsc_mul_dirac, gamma_mul_dirac,
    smul_mul_assoc, one_mul, DiracWeylSystem.natCast_eq_smul_one R]
  simp only [mul_sub, mul_smul_comm, mul_one]
  module

theorem opTwo_mul_dirac : S.opTwo * S.dirac = S.dirac * S.opOne + S.dirac - S.pos := by
  rw [opOne_eq_halfOsc, opTwo_eq_halfOsc, sub_mul, sub_mul, halfOsc_mul_dirac, gamma_mul_dirac,
    smul_mul_assoc, one_mul, DiracWeylSystem.natCast_eq_smul_one R]
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one]
  module

/-- **Lemma 3: `x + ∂ ∈ χ⁻_{−2,0}`**. -/
theorem isAntiLadder_pos_add_dirac :
    IsAntiLadder S.opOne S.opTwo (S.pos + S.dirac) (-2 : ℂ) 0 := by
  constructor
  · rw [mul_add, add_mul, opOne_mul_pos, opOne_mul_dirac]; module
  · rw [mul_add, add_mul, opTwo_mul_pos, opTwo_mul_dirac]; module

/-- **Lemma 3: `x − ∂ ∈ χ⁻_{0,2}`**. -/
theorem isAntiLadder_pos_sub_dirac :
    IsAntiLadder S.opOne S.opTwo (S.pos - S.dirac) (0 : ℂ) 2 := by
  constructor
  · rw [mul_sub, sub_mul, opOne_mul_pos, opOne_mul_dirac]; module
  · rw [mul_sub, sub_mul, opTwo_mul_pos, opTwo_mul_dirac]; module

/-! ## `xⱼ` and `∂ⱼ` -/

omit [Algebra ℂ R] in
theorem G_mul_G_add (i k : Fin m) : S.G i * S.G k + S.G k * S.G i = if i = k then -2 else 0 := by
  split_ifs with h
  · subst h; rw [S.G_sq]; norm_num
  · rw [S.G_anticomm i k h]; abel

omit [Algebra ℂ R] in
/-- `x eⱼ + eⱼ x = −2xⱼ`. -/
theorem pos_mul_G_add_G_mul_pos (k : Fin m) :
    S.pos * S.G k + S.G k * S.pos = -(2 * S.X k) := by
  simp only [pos, sum_mul, mul_sum, ← sum_add_distrib]
  have e : ∀ i, S.G i * S.X i * S.G k + S.G k * (S.G i * S.X i) =
      (S.G i * S.G k + S.G k * S.G i) * S.X i := by
    intro i
    rw [mul_assoc, ← S.G_X k i, ← mul_assoc, add_mul, mul_assoc (S.G k)]
  simp only [e, S.G_mul_G_add, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [neg_mul]

omit [Algebra ℂ R] in
/-- `∂ eⱼ + eⱼ ∂ = −2∂ⱼ`. -/
theorem dirac_mul_G_add_G_mul_dirac (k : Fin m) :
    S.dirac * S.G k + S.G k * S.dirac = -(2 * S.D k) := by
  simp only [dirac, sum_mul, mul_sum, ← sum_add_distrib]
  have e : ∀ i, S.G i * S.D i * S.G k + S.G k * (S.G i * S.D i) =
      (S.G i * S.G k + S.G k * S.G i) * S.D i := by
    intro i
    rw [mul_assoc, ← S.G_D k i, ← mul_assoc, add_mul, mul_assoc (S.G k)]
  simp only [e, S.G_mul_G_add, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [neg_mul]

/-- **`xⱼ = −½(x eⱼ + eⱼ x)`**. -/
theorem X_eq_pos_G (k : Fin m) :
    S.X k = -((1 / 2 : ℂ) • (S.pos * S.G k + S.G k * S.pos)) := by
  rw [S.pos_mul_G_add_G_mul_pos, two_mul]; module

/-- **`∂ⱼ = −½(∂ eⱼ + eⱼ ∂)`**. -/
theorem D_eq_dirac_G (k : Fin m) :
    S.D k = -((1 / 2 : ℂ) • (S.dirac * S.G k + S.G k * S.dirac)) := by
  rw [S.dirac_mul_G_add_G_mul_dirac, two_mul]; module

end DiracWeylSystem

end ClassicalAnalysis

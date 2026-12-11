/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianDiracWeyl
public import ClassicalAnalysis.DiracWeyl.DiracWeylIntertwining

/-!
# The Fourier transform of the Hermitean operators

In a Dirac–Weyl system on `ℝ^{n+n}` with an element `F` obeying the commutation rules of the
Fourier transform (`DiracWeylFourier`, `F ∂ᵢ = i xᵢ F`, `F xᵢ = i ∂ᵢ F`, `F eᵢ = eᵢ F`), the
Hermitean variables and Dirac operators of `HermitianDiracWeyl.lean` transform as
[BDeSDeSS08b, (2.5)]:

* `F ∂_z = (i/2) z† F`, `F ∂_z† = (i/2) z F` (`F_hDirac`, `F_hDiracDagger`), the differentiation
  rules;
* `F z = 2i ∂_z† F`, `F z† = 2i ∂_z F` (`F_hz`, `F_hzDagger`), the multiplication rules;
* `F Δ = −|x|² F` (`F_laplacian`), with `|z|² = |x|²` (`hNormSq_eq_normSq`).

And the operator identities behind the Hermitean Clifford–Hermite wavelets of [BDeSDeSS08b]:
`∂_z† − ∂_z = ½∂_X`, `∂_z† + ∂_z = (i/2)∂_{X|}` (`hDiracDagger_sub_hDirac`, `hDiracDagger_add_hDirac`),
`∂_{X|}² = −Δ` (`twistedDirac_mul_twistedDirac`); a linear map
intertwining the generators of two Dirac–Weyl systems intertwines `z`, `z†`, `∂_z`, `∂_z†`
(`IntertwinesC.hermitian`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **`|z|² = |x|²`**: `∑ zⱼ z̄ⱼ = ∑ xᵢ²`. -/
theorem hNormSq_eq_normSq : S.hNormSq = S.normSq := by
  rw [hNormSq, WeylSystem.normSq, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [zCoord, zcCoord]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  rw [S.X_comm (Fin.natAdd n j) (Fin.castAdd n j), smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- **`∂_z† − ∂_z = ½ ∂_X`**. -/
theorem hDiracDagger_sub_hDirac : S.hDiracDagger - S.hDirac = (1 / 2 : ℂ) • S.dirac := by
  rw [dirac_eq, smul_smul]; norm_num

/-- **`∂_z† + ∂_z = (i/2) ∂_{X|}`**. -/
theorem hDiracDagger_add_hDirac : S.hDiracDagger + S.hDirac = (Complex.I / 2) • S.twistedDirac := by
  rw [twistedDirac_eq, smul_smul]
  rw [show Complex.I / 2 * (-2 * Complex.I) = 1 by
    rw [show Complex.I / 2 * (-2 * Complex.I) = -(Complex.I * Complex.I) by ring, Complex.I_mul_I]
    norm_num, one_smul]

/-- **`∂_{X|}² = −Δ`**. -/
theorem twistedDirac_mul_twistedDirac : S.twistedDirac * S.twistedDirac = -S.laplacian := by
  rw [twistedDirac_eq, smul_mul_smul_comm, laplacian_eq]
  have h1 := S.hDirac_mul_hDirac
  have h2 := S.hDiracDagger_mul_hDiracDagger
  simp only [add_mul, mul_add, h1, h2, zero_add, add_zero]
  rw [show (-2 * Complex.I) * (-2 * Complex.I) = -4 by
    rw [show (-2 * Complex.I) * (-2 * Complex.I) = 4 * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]; norm_num, neg_smul]

end DiracWeylSystem

namespace DiracWeylFourier

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} {S : DiracWeylSystem R (n + n)}
  (T : DiracWeylFourier S)

private theorem F_witt (j : Fin n) : T.F * S.witt j = S.witt j * T.F := by
  rw [DiracWeylSystem.witt_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc, T.F_G, T.F_G]

private theorem F_wittDagger (j : Fin n) : T.F * S.wittDagger j = S.wittDagger j * T.F := by
  rw [DiracWeylSystem.wittDagger_eq, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, T.F_G, T.F_G]

/-- `F ∂_{zⱼ} = (i/2) z̄ⱼ F`. -/
private theorem F_dz (j : Fin n) : T.F * S.dz j = (Complex.I / 2) • (S.zcCoord j * T.F) := by
  simp only [DiracWeylSystem.dz, DiracWeylSystem.zcCoord, mul_smul_comm, mul_sub, T.F_D, sub_mul,
    smul_mul_assoc]
  module

/-- `F ∂_{z̄ⱼ} = (i/2) zⱼ F`. -/
private theorem F_dzc (j : Fin n) : T.F * S.dzc j = (Complex.I / 2) • (S.zCoord j * T.F) := by
  simp only [DiracWeylSystem.dzc, DiracWeylSystem.zCoord, mul_smul_comm, mul_add, T.F_D, add_mul,
    smul_mul_assoc]
  module

/-- `F zⱼ = 2i ∂_{z̄ⱼ} F`. -/
private theorem F_zCoord (j : Fin n) : T.F * S.zCoord j = (2 * Complex.I) • (S.dzc j * T.F) := by
  simp only [DiracWeylSystem.zCoord, DiracWeylSystem.dzc, mul_smul_comm, mul_add, T.F_X, add_mul,
    smul_mul_assoc]
  module

/-- `F z̄ⱼ = 2i ∂_{zⱼ} F`. -/
private theorem F_zcCoord (j : Fin n) : T.F * S.zcCoord j = (2 * Complex.I) • (S.dz j * T.F) := by
  simp only [DiracWeylSystem.zcCoord, DiracWeylSystem.dz, mul_smul_comm, mul_sub, T.F_X, sub_mul,
    smul_mul_assoc]
  module

/-- **[BDeSDeSS08b, (2.5)]**: `F ∂_z = (i/2) z† F`. -/
theorem F_hDirac : T.F * S.hDirac = (Complex.I / 2) • (S.hzDagger * T.F) := by
  simp only [DiracWeylSystem.hDirac, DiracWeylSystem.hzDagger, mul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, T.F_wittDagger, mul_assoc, T.F_dz, mul_smul_comm, mul_assoc]

/-- **[BDeSDeSS08b, (2.5)]**: `F ∂_z† = (i/2) z F`. -/
theorem F_hDiracDagger : T.F * S.hDiracDagger = (Complex.I / 2) • (S.hz * T.F) := by
  simp only [DiracWeylSystem.hDiracDagger, DiracWeylSystem.hz, mul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, T.F_witt, mul_assoc, T.F_dzc, mul_smul_comm, mul_assoc]

/-- **[BDeSDeSS08b, §2]**: `F z = 2i ∂_z† F`. -/
theorem F_hz : T.F * S.hz = (2 * Complex.I) • (S.hDiracDagger * T.F) := by
  simp only [DiracWeylSystem.hz, DiracWeylSystem.hDiracDagger, mul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, T.F_witt, mul_assoc, T.F_zCoord, mul_smul_comm, mul_assoc]

/-- **[BDeSDeSS08b, §2]**: `F z† = 2i ∂_z F`. -/
theorem F_hzDagger : T.F * S.hzDagger = (2 * Complex.I) • (S.hDirac * T.F) := by
  simp only [DiracWeylSystem.hzDagger, DiracWeylSystem.hDirac, mul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, T.F_wittDagger, mul_assoc, T.F_zcCoord, mul_smul_comm, mul_assoc]

/-- **`F Δ = −|x|² F`**. -/
theorem F_laplacian : T.F * S.laplacian = -(S.normSq * T.F) := by
  have h := T.F_dirac_sq
  rw [S.dirac_mul_dirac, S.pos_mul_pos, mul_neg, neg_mul, neg_neg] at h
  rw [← h, neg_neg]

/-- `F Δᵖ = (−|x|²)ᵖ F`. -/
theorem F_laplacian_pow (p : ℕ) : T.F * S.laplacian ^ p = (-S.normSq) ^ p * T.F := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, T.F_laplacian, pow_succ, mul_neg, mul_neg, neg_mul,
      mul_assoc]

end DiracWeylFourier

/-- **A map intertwining `∂ⱼ`, `xⱼ`, `eⱼ` intertwines `z`, `z†`, `∂_z`, `∂_z†`**. -/
theorem IntertwinesC.hermitian {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {φ : M →ₗ[ℂ] N} {S : DiracWeylSystem (Module.End ℂ M) (n + n)}
    {T : DiracWeylSystem (Module.End ℂ N) (n + n)} (hD : ∀ j, IntertwinesC φ (S.D j) (T.D j))
    (hX : ∀ j, IntertwinesC φ (S.X j) (T.X j)) (hG : ∀ j, IntertwinesC φ (S.G j) (T.G j)) :
    IntertwinesC φ S.hz T.hz ∧ IntertwinesC φ S.hzDagger T.hzDagger ∧
      IntertwinesC φ S.hDirac T.hDirac ∧ IntertwinesC φ S.hDiracDagger T.hDiracDagger := by
  have hw : ∀ j, IntertwinesC φ (S.witt j) (T.witt j) := fun j => by
    rw [DiracWeylSystem.witt_eq, DiracWeylSystem.witt_eq]
    exact ((hG _).sub ((hG _).smul _)).smul _
  have hwd : ∀ j, IntertwinesC φ (S.wittDagger j) (T.wittDagger j) := fun j => by
    rw [DiracWeylSystem.wittDagger_eq, DiracWeylSystem.wittDagger_eq]
    exact (((hG _).add ((hG _).smul _)).smul _).neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact IntertwinesC.sum _ fun j _ => (hw j).mul ((hX _).add ((hX _).smul _))
  · exact IntertwinesC.sum _ fun j _ => (hwd j).mul ((hX _).sub ((hX _).smul _))
  · exact IntertwinesC.sum _ fun j _ => (hwd j).mul (((hD _).sub ((hD _).smul _)).smul _)
  · exact IntertwinesC.sum _ fun j _ => (hw j).mul (((hD _).add ((hD _).smul _)).smul _)

end ClassicalAnalysis

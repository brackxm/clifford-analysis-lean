/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSphericalMonogenic

/-!
# The Gaussian shift of a Dirac–Weyl system

Conjugating the partial derivatives by the Gaussian `e^{−|x|²/2}` gives `∂ᵢ − xᵢ`:
`∂ᵢ [e^{−|x|²/2} g] = e^{−|x|²/2} (∂ᵢ − xᵢ) g`. In a Dirac–Weyl system `(Dᵢ, Xᵢ, Gᵢ)` over a
complex algebra `R` the triple `(Dᵢ − Xᵢ, Xᵢ, Gᵢ)` is again a Dirac–Weyl system (`gaussShift`),
and every operator built from the generators is carried along: for an element `g` of `R` with
`Dᵢ g = g (Dᵢ − Xᵢ)` and commuting with the `Xᵢ`, `Gᵢ` (multiplication by the Gaussian),
`A g = g A'` with `A'` the same operator of the shifted system (`semiconjBy_D`, …). For the
Hermitean operators of [BDeSS05c, §8] on `ℝ^{2n}`:

* `gaussShift_dz`, `gaussShift_dzc` — `∂_{zⱼ}' = ∂_{zⱼ} − ½ z̄ⱼ`, `∂_{z̄ⱼ}' = ∂_{z̄ⱼ} − ½ zⱼ`;
* `gaussShift_hDirac`, `gaussShift_hDiracDagger` — `∂_z' = ∂_z − ½ z†`, `∂_z†' = ∂_z† − ½ z`;
* `semiconjBy_hDirac`, `semiconjBy_hDiracDagger`, `semiconjBy_laplacian` — `∂_z g = g ∂_z'`,
  `∂_z† g = g ∂_z†'`, `Δ g = g Δ'`, so `D_p(∂_z, ∂_z†, Δ) g = g D_p(∂_z', ∂_z†', Δ')` for the
  four Rodrigues operators `∂_z† Δᵖ`, `∂_z Δᵖ`, `∂_z ∂_z† Δᵖ`, `∂_z† ∂_z Δᵖ`
  (`rodrigues_semiconj`);
* `gaussShift_laplacian_sub_normSq` — `Δ' − |x|² = ∑ᵢ (Dᵢ² − DᵢXᵢ − XᵢDᵢ)`, and
  `normSq_eq_hNormSq` — `|x|² = |z|²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] {m : ℕ} (S : DiracWeylSystem R m)

/-- **The Gaussian shift** `(Dᵢ − Xᵢ, Xᵢ, Gᵢ)` of a Dirac–Weyl system. -/
def gaussShift : DiracWeylSystem R m where
  D j := S.D j - S.X j
  X := S.X
  D_comm i j := by
    have h1 := S.D_X i j
    have h2 := S.D_X j i
    simp only [sub_mul, mul_sub, S.D_comm i j, S.X_comm i j, h1, h2]
    by_cases h : i = j
    · subst h; abel
    · simp only [h, Ne.symm h, ite_false, add_zero]; abel
  X_comm := S.X_comm
  D_X i j := by rw [sub_mul, S.D_X, S.X_comm i j, mul_sub]; abel
  G := S.G
  G_D i j := by rw [mul_sub, sub_mul, S.G_D, S.G_X]
  G_X := S.G_X
  G_sq := S.G_sq
  G_anticomm := S.G_anticomm

@[simp] theorem gaussShift_D (j : Fin m) : S.gaussShift.D j = S.D j - S.X j := rfl

@[simp] theorem gaussShift_X (j : Fin m) : S.gaussShift.X j = S.X j := rfl

@[simp] theorem gaussShift_G (j : Fin m) : S.gaussShift.G j = S.G j := rfl

/-- `Δ' − |x|² = ∑ᵢ (Dᵢ² − DᵢXᵢ − XᵢDᵢ)`. -/
theorem gaussShift_laplacian_sub_normSq :
    S.gaussShift.laplacian - S.normSq = ∑ i, (S.D i * S.D i - S.D i * S.X i - S.X i * S.D i) := by
  simp only [WeylSystem.laplacian, WeylSystem.normSq, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  show (S.D i - S.X i) * (S.D i - S.X i) - S.X i * S.X i = _
  noncomm_ring

variable {g : R}

/-- `Dᵢ g = g Dᵢ'`. -/
private theorem semiconjBy_D (hD : ∀ j, S.D j * g = g * (S.D j - S.X j)) (j : Fin m) :
    SemiconjBy g (S.gaussShift.D j) (S.D j) := (hD j).symm

private theorem semiconjBy_X (hX : ∀ j, S.X j * g = g * S.X j) (j : Fin m) :
    SemiconjBy g (S.gaussShift.X j) (S.X j) := (hX j).symm

private theorem semiconjBy_G (hG : ∀ j, S.G j * g = g * S.G j) (j : Fin m) :
    SemiconjBy g (S.gaussShift.G j) (S.G j) := (hG j).symm

private theorem semiconjBy_sum {ι : Type*} [Fintype ι] {a b : ι → R} (h : ∀ i, SemiconjBy g (a i) (b i)) :
    SemiconjBy g (∑ i, a i) (∑ i, b i) := by
  unfold SemiconjBy at h ⊢
  simp only [mul_sum, sum_mul, h]

/-- `Δ g = g Δ'`. -/
theorem semiconjBy_laplacian (hD : ∀ j, S.D j * g = g * (S.D j - S.X j)) :
    SemiconjBy g S.gaussShift.laplacian S.laplacian := by
  simp only [WeylSystem.laplacian]
  exact semiconjBy_sum fun i =>
    (S.semiconjBy_D hD i).mul_right (S.semiconjBy_D hD i)

section Hermitean

variable [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

private theorem gaussShift_witt (j : Fin n) : S.gaussShift.witt j = S.witt j := rfl

private theorem gaussShift_wittDagger (j : Fin n) : S.gaussShift.wittDagger j = S.wittDagger j := rfl

private theorem gaussShift_zCoord (j : Fin n) : S.gaussShift.zCoord j = S.zCoord j := rfl

private theorem gaussShift_zcCoord (j : Fin n) : S.gaussShift.zcCoord j = S.zcCoord j := rfl

private theorem gaussShift_hz : S.gaussShift.hz = S.hz := rfl

private theorem gaussShift_hzDagger : S.gaussShift.hzDagger = S.hzDagger := rfl

/-- **`|x|² = |z|²`**: `∑ₐ Xₐ² = ∑ⱼ zⱼ z̄ⱼ`. -/
theorem normSq_eq_hNormSq : S.normSq = S.hNormSq := by
  simp only [WeylSystem.normSq, hNormSq, zCoord, zcCoord, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm,
    S.X_comm (Fin.natAdd n j) (Fin.castAdd n j)]
  herm_scalars

/-- **`∂_{zⱼ}' = ∂_{zⱼ} − ½ z̄ⱼ`**. -/
private theorem gaussShift_dz (j : Fin n) :
    S.gaussShift.dz j = S.dz j - (1 / 2 : ℂ) • S.zcCoord j := by
  simp only [dz, zcCoord, gaussShift_D, smul_sub]
  abel

/-- **`∂_{z̄ⱼ}' = ∂_{z̄ⱼ} − ½ zⱼ`**. -/
private theorem gaussShift_dzc (j : Fin n) :
    S.gaussShift.dzc j = S.dzc j - (1 / 2 : ℂ) • S.zCoord j := by
  simp only [dzc, zCoord, gaussShift_D, smul_sub, smul_add]
  abel

/-- **`∂_z' = ∂_z − ½ z†`**. -/
theorem gaussShift_hDirac : S.gaussShift.hDirac = S.hDirac - (1 / 2 : ℂ) • S.hzDagger := by
  simp only [hDirac, hzDagger, gaussShift_dz, gaussShift_wittDagger, mul_sub, mul_smul_comm,
    sum_sub_distrib, smul_sum]

/-- **`∂_z†' = ∂_z† − ½ z`**. -/
theorem gaussShift_hDiracDagger :
    S.gaussShift.hDiracDagger = S.hDiracDagger - (1 / 2 : ℂ) • S.hz := by
  simp only [hDiracDagger, hz, gaussShift_dzc, gaussShift_witt, mul_sub, mul_smul_comm,
    sum_sub_distrib, smul_sum]

variable {g : R}

private theorem semiconjBy_smul {a b : R} (h : SemiconjBy g a b) (c : ℂ) : SemiconjBy g (c • a) (c • b) := by
  unfold SemiconjBy at h ⊢
  rw [mul_smul_comm, h, smul_mul_assoc]

private theorem semiconjBy_dz (hD : ∀ j, S.D j * g = g * (S.D j - S.X j)) (j : Fin n) :
    SemiconjBy g (S.gaussShift.dz j) (S.dz j) :=
  semiconjBy_smul (((S.semiconjBy_D hD _).sub_right
    (semiconjBy_smul (S.semiconjBy_D hD _) Complex.I))) _

private theorem semiconjBy_dzc (hD : ∀ j, S.D j * g = g * (S.D j - S.X j)) (j : Fin n) :
    SemiconjBy g (S.gaussShift.dzc j) (S.dzc j) :=
  semiconjBy_smul (((S.semiconjBy_D hD _).add_right
    (semiconjBy_smul (S.semiconjBy_D hD _) Complex.I))) _

private theorem semiconjBy_witt (hG : ∀ j, S.G j * g = g * S.G j) (j : Fin n) :
    SemiconjBy g (S.gaussShift.witt j) (S.witt j) := by
  rw [gaussShift_witt, witt_eq]
  exact semiconjBy_smul ((S.semiconjBy_G hG _).sub_right
    (semiconjBy_smul (S.semiconjBy_G hG _) Complex.I)) _

private theorem semiconjBy_wittDagger (hG : ∀ j, S.G j * g = g * S.G j) (j : Fin n) :
    SemiconjBy g (S.gaussShift.wittDagger j) (S.wittDagger j) := by
  rw [gaussShift_wittDagger, wittDagger_eq]
  exact (semiconjBy_smul ((S.semiconjBy_G hG _).add_right
    (semiconjBy_smul (S.semiconjBy_G hG _) Complex.I)) _).neg_right

/-- **`∂_z g = g ∂_z'`**. -/
private theorem semiconjBy_hDirac (hD : ∀ j, S.D j * g = g * (S.D j - S.X j))
    (hG : ∀ j, S.G j * g = g * S.G j) : SemiconjBy g S.gaussShift.hDirac S.hDirac :=
  semiconjBy_sum fun j =>
    (S.semiconjBy_wittDagger hG j).mul_right (S.semiconjBy_dz hD j)

/-- **`∂_z† g = g ∂_z†'`**. -/
private theorem semiconjBy_hDiracDagger (hD : ∀ j, S.D j * g = g * (S.D j - S.X j))
    (hG : ∀ j, S.G j * g = g * S.G j) : SemiconjBy g S.gaussShift.hDiracDagger S.hDiracDagger :=
  semiconjBy_sum fun j =>
    (S.semiconjBy_witt hG j).mul_right (S.semiconjBy_dzc hD j)

/-- **The four Rodrigues operators** `∂_z† Δᵖ`, `∂_z Δᵖ`, `∂_z ∂_z† Δᵖ`, `∂_z† ∂_z Δᵖ` carried
through the Gaussian: `A g = g A'`. -/
theorem rodrigues_semiconj (hD : ∀ j, S.D j * g = g * (S.D j - S.X j))
    (hG : ∀ j, S.G j * g = g * S.G j) (p : ℕ) :
    S.hDiracDagger * S.laplacian ^ p * g = g * (S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) ∧
    S.hDirac * S.laplacian ^ p * g = g * (S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) ∧
    S.hDirac * S.hDiracDagger * S.laplacian ^ p * g =
      g * (S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) ∧
    S.hDiracDagger * S.hDirac * S.laplacian ^ p * g =
      g * (S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) := by
  have hL := (S.semiconjBy_laplacian hD).pow_right p
  have h1 := S.semiconjBy_hDirac hD hG
  have h2 := S.semiconjBy_hDiracDagger hD hG
  exact ⟨((h2.mul_right hL).eq).symm, ((h1.mul_right hL).eq).symm,
    (((h1.mul_right h2).mul_right hL).eq).symm, (((h2.mul_right h1).mul_right hL).eq).symm⟩

end Hermitean

end DiracWeylSystem

end ClassicalAnalysis

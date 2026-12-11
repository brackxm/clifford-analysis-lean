/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianIntertwining

/-!
# Hermitean conjugate pairs and harmonic potentials

[BDeSLS13, §§3, 4 and 6]: on `ℝ^{2(n+1)}` the last Witt pair `𝔣_L`, `𝔣_L†` (`L = Fin.last n`,
the paper's `𝔣ₙ`) is singled out and the Hermitean variables and Dirac operators split as
`z = z̃ + 𝔣_L z_L`, `z† = z̃† + 𝔣_L† z̄_L`, `∂_z = ∂̃_z + 𝔣_L† ∂_{z_L}`, `∂_z† = ∂̃_z† + 𝔣_L ∂_{z̄_L}`
(`hz_eq_tilde`, `hzDagger_eq_tilde`, `hDirac_eq_tilde`, `hDiracDagger_eq_tilde`). In any module on
which the Hermitean Dirac–Weyl system acts, for `g⁰`, `g¹` killed by `𝔣_L` (the values
`⋀†(𝔣₁†, …, 𝔣_{n−1}†) I`):

* `g = g⁰ + 𝔣_L† g¹` is `h`-monogenic iff (3.1)–(3.4) hold: `∂̃_z g⁰ = 0`,
  `∂_{z_L} g⁰ − ∂̃_z g¹ = 0`, `∂̃_z† g⁰ + ∂_{z̄_L} g¹ = 0`, `∂̃_z† g¹ = 0` (`hMonogenic_pair_iff`),
  since `A + 𝔣_L† B = 0` with `𝔣_L A = 𝔣_L B = 0` forces `A = B = 0` (`eq_zero_of_add_wittDagger_last`);
* `¼Δ = ∂̃_z∂̃_z† + ∂̃_z†∂̃_z + ∂_{z_L}∂_{z̄_L}` (`laplacian_eq_tilde`), whence (3.5)–(3.7) and the
  harmonicity of a conjugate pair;
* the constructions of Theorems 3, 4, 9 and 9' and Proposition 1 from their data, and the failures
  of the printed Theorem 4 (a solution `G⁰` of `∂_{z_L} G⁰ = ∂̃_z g¹` need not lie in `Ker ∂̃_z`)
  and of the printed equation for `V` in Theorem 9' (its sign), from a nonzero vacuum `c`
  (`Dᵢ c = 0`, `𝔣ⱼ c = 0`);
* the chains of primitives of Corollaries 1–2 ((v)–(vi) from (i)–(iv)), Corollary 3, and the
  algebra of the proof of Theorem 5' for any `∂`, `∂*` of square zero.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + 1 + (n + 1)))

private theorem ite_last_eq_castSucc {α : Type*} [Zero α] [One α] (j : Fin n) :
    (if Fin.last n = j.castSucc then (1 : α) else 0) = 0 := by
  simp [(Fin.castSucc_lt_last j).ne']

theorem ite_castSucc_eq_last {α : Type*} [Zero α] [One α] (j : Fin n) :
    (if j.castSucc = Fin.last n then (1 : α) else 0) = 0 := by
  simp [(Fin.castSucc_lt_last j).ne]

theorem ite_last_eq_last {α : Type*} [Zero α] [One α] :
    (if Fin.last n = Fin.last n then (1 : α) else 0) = 1 := by
  simp

/-- **`∂̃_z = ∑_{j<n} 𝔣ⱼ† ∂_{zⱼ}`**, the Hermitean Dirac operator in all but the last variable. -/
def hDiracTilde : R := ∑ j : Fin n, S.wittDagger j.castSucc * S.dz j.castSucc

/-- **`∂̃_z† = ∑_{j<n} 𝔣ⱼ ∂_{z̄ⱼ}`**. -/
def hDiracDaggerTilde : R := ∑ j : Fin n, S.witt j.castSucc * S.dzc j.castSucc

/-- **`z̃ = ∑_{j<n} 𝔣ⱼ zⱼ`**. -/
def hzTilde : R := ∑ j : Fin n, S.witt j.castSucc * S.zCoord j.castSucc

/-- **`z̃† = ∑_{j<n} 𝔣ⱼ† z̄ⱼ`**. -/
def hzDaggerTilde : R := ∑ j : Fin n, S.wittDagger j.castSucc * S.zcCoord j.castSucc

/-- `z = z̃ + 𝔣_L z_L`. -/
theorem hz_eq_tilde : S.hz = S.hzTilde + S.witt (Fin.last n) * S.zCoord (Fin.last n) := by
  rw [hz, Fin.sum_univ_castSucc]; rfl

/-- `z† = z̃† + 𝔣_L† z̄_L`. -/
theorem hzDagger_eq_tilde :
    S.hzDagger = S.hzDaggerTilde + S.wittDagger (Fin.last n) * S.zcCoord (Fin.last n) := by
  rw [hzDagger, Fin.sum_univ_castSucc]; rfl

/-- `∂_z = ∂̃_z + 𝔣_L† ∂_{z_L}`. -/
theorem hDirac_eq_tilde :
    S.hDirac = S.hDiracTilde + S.wittDagger (Fin.last n) * S.dz (Fin.last n) := by
  rw [hDirac, Fin.sum_univ_castSucc]; rfl

/-- `∂_z† = ∂̃_z† + 𝔣_L ∂_{z̄_L}`. -/
theorem hDiracDagger_eq_tilde :
    S.hDiracDagger = S.hDiracDaggerTilde + S.witt (Fin.last n) * S.dzc (Fin.last n) := by
  rw [hDiracDagger, Fin.sum_univ_castSucc]; rfl

theorem witt_last_mul_hDiracTilde :
    S.witt (Fin.last n) * S.hDiracTilde = -(S.hDiracTilde * S.witt (Fin.last n)) := by
  rw [hDiracTilde, mul_sum, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := S.witt_mul_wittDagger_add (Fin.last n) j.castSucc
  rw [ite_last_eq_castSucc j, add_eq_zero_iff_eq_neg] at h
  rw [← mul_assoc, h, neg_mul, mul_assoc, S.witt_commute_dz, mul_assoc]

theorem wittDagger_last_mul_hDiracTilde :
    S.wittDagger (Fin.last n) * S.hDiracTilde = -(S.hDiracTilde * S.wittDagger (Fin.last n)) := by
  rw [hDiracTilde, mul_sum, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := S.wittDagger_anticomm (Fin.last n) j.castSucc
  rw [add_eq_zero_iff_eq_neg] at h
  rw [← mul_assoc, h, neg_mul, mul_assoc, S.wittDagger_commute_dz, mul_assoc]

private theorem witt_last_mul_hDiracDaggerTilde :
    S.witt (Fin.last n) * S.hDiracDaggerTilde = -(S.hDiracDaggerTilde * S.witt (Fin.last n)) := by
  rw [hDiracDaggerTilde, mul_sum, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := S.witt_anticomm (Fin.last n) j.castSucc
  rw [add_eq_zero_iff_eq_neg] at h
  rw [← mul_assoc, h, neg_mul, mul_assoc, S.witt_commute_dzc, mul_assoc]

theorem wittDagger_last_mul_hDiracDaggerTilde :
    S.wittDagger (Fin.last n) * S.hDiracDaggerTilde =
      -(S.hDiracDaggerTilde * S.wittDagger (Fin.last n)) := by
  rw [hDiracDaggerTilde, mul_sum, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := S.witt_mul_wittDagger_add j.castSucc (Fin.last n)
  rw [ite_castSucc_eq_last j] at h
  rw [← mul_assoc, eq_neg_of_add_eq_zero_right h, neg_mul, mul_assoc,
    S.wittDagger_commute_dzc, mul_assoc]

private theorem dz_last_mul_hDiracTilde :
    S.dz (Fin.last n) * S.hDiracTilde = S.hDiracTilde * S.dz (Fin.last n) := by
  rw [hDiracTilde, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← S.wittDagger_commute_dz, mul_assoc, S.dz_comm, mul_assoc]

private theorem dzc_last_mul_hDiracTilde :
    S.dzc (Fin.last n) * S.hDiracTilde = S.hDiracTilde * S.dzc (Fin.last n) := by
  rw [hDiracTilde, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← S.wittDagger_commute_dzc, mul_assoc, ← S.dz_mul_dzc, mul_assoc]

private theorem dz_last_mul_hDiracDaggerTilde :
    S.dz (Fin.last n) * S.hDiracDaggerTilde = S.hDiracDaggerTilde * S.dz (Fin.last n) := by
  rw [hDiracDaggerTilde, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← S.witt_commute_dz, mul_assoc, S.dz_mul_dzc, mul_assoc]

private theorem dzc_last_mul_hDiracDaggerTilde :
    S.dzc (Fin.last n) * S.hDiracDaggerTilde = S.hDiracDaggerTilde * S.dzc (Fin.last n) := by
  rw [hDiracDaggerTilde, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← S.witt_commute_dzc, mul_assoc, S.dzc_comm, mul_assoc]

/-- **`(∂̃_z)² = 0`**. -/
theorem hDiracTilde_mul_self : S.hDiracTilde * S.hDiracTilde = 0 := by
  refine self_add_self_eq_zero ?_
  rw [hDiracTilde, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.wittDagger_commute_dz k.castSucc j.castSucc).symm)
    (fun j k => (S.wittDagger_commute_dz j.castSucc k.castSucc).symm)
    (fun j k => S.dz_comm j.castSucc k.castSucc)]
  simp [S.wittDagger_anticomm]

/-- **`(∂̃_z†)² = 0`**. -/
theorem hDiracDaggerTilde_mul_self : S.hDiracDaggerTilde * S.hDiracDaggerTilde = 0 := by
  refine self_add_self_eq_zero ?_
  rw [hDiracDaggerTilde, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.witt_commute_dzc k.castSucc j.castSucc).symm)
    (fun j k => (S.witt_commute_dzc j.castSucc k.castSucc).symm)
    (fun j k => S.dzc_comm j.castSucc k.castSucc)]
  simp [S.witt_anticomm]

/-- **`¼Δ = ∂_z∂_z† + ∂_z†∂_z = ∂̃_z∂̃_z† + ∂̃_z†∂̃_z + ∂_{z_L}∂_{z̄_L}`**. -/
theorem laplacian_eq_tilde :
    S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac =
      S.hDiracTilde * S.hDiracDaggerTilde + S.hDiracDaggerTilde * S.hDiracTilde +
        S.dz (Fin.last n) * S.dzc (Fin.last n) := by
  have haQ : S.hDiracTilde * (S.witt (Fin.last n) * S.dzc (Fin.last n)) +
      S.witt (Fin.last n) * S.dzc (Fin.last n) * S.hDiracTilde = 0 := by
    rw [mul_assoc (S.witt _), S.dzc_last_mul_hDiracTilde, ← mul_assoc (S.witt _),
      S.witt_last_mul_hDiracTilde]
    noncomm_ring
  have hbP : S.wittDagger (Fin.last n) * S.dz (Fin.last n) * S.hDiracDaggerTilde +
      S.hDiracDaggerTilde * (S.wittDagger (Fin.last n) * S.dz (Fin.last n)) = 0 := by
    rw [mul_assoc (S.wittDagger _), S.dz_last_mul_hDiracDaggerTilde,
      ← mul_assoc (S.wittDagger _), S.wittDagger_last_mul_hDiracDaggerTilde]
    noncomm_ring
  have hPQ : S.wittDagger (Fin.last n) * S.dz (Fin.last n) * (S.witt (Fin.last n) *
      S.dzc (Fin.last n)) + S.witt (Fin.last n) * S.dzc (Fin.last n) *
        (S.wittDagger (Fin.last n) * S.dz (Fin.last n)) =
      S.dz (Fin.last n) * S.dzc (Fin.last n) := by
    have h := S.witt_mul_wittDagger_add (Fin.last n) (Fin.last n)
    rw [ite_last_eq_last] at h
    calc _ = (S.wittDagger (Fin.last n) * S.witt (Fin.last n) +
          S.witt (Fin.last n) * S.wittDagger (Fin.last n)) *
            (S.dz (Fin.last n) * S.dzc (Fin.last n)) := by
          rw [mul_assoc, ← mul_assoc (S.dz _), ← S.witt_commute_dz, mul_assoc (S.witt _),
            mul_assoc (S.witt _), ← mul_assoc (S.dzc _), ← S.wittDagger_commute_dzc,
            mul_assoc (S.wittDagger _), ← S.dz_mul_dzc]
          noncomm_ring
      _ = _ := by rw [add_comm, h, one_mul]
  rw [S.hDirac_eq_tilde, S.hDiracDagger_eq_tilde, ← hPQ]
  calc _ = S.hDiracTilde * S.hDiracDaggerTilde + S.hDiracDaggerTilde * S.hDiracTilde +
      (S.hDiracTilde * (S.witt (Fin.last n) * S.dzc (Fin.last n)) +
        S.witt (Fin.last n) * S.dzc (Fin.last n) * S.hDiracTilde) +
      (S.wittDagger (Fin.last n) * S.dz (Fin.last n) * S.hDiracDaggerTilde +
        S.hDiracDaggerTilde * (S.wittDagger (Fin.last n) * S.dz (Fin.last n))) +
      (S.wittDagger (Fin.last n) * S.dz (Fin.last n) * (S.witt (Fin.last n) *
        S.dzc (Fin.last n)) + S.witt (Fin.last n) * S.dzc (Fin.last n) *
          (S.wittDagger (Fin.last n) * S.dz (Fin.last n))) := by noncomm_ring
    _ = _ := by rw [haQ, hbP, add_zero, add_zero]


/-! ### Commutation with the coordinates -/

theorem hDiracTilde_mul_zCoord_castSucc (j : Fin n) :
    S.hDiracTilde * S.zCoord j.castSucc =
      S.zCoord j.castSucc * S.hDiracTilde + S.wittDagger j.castSucc := by
  rw [hDiracTilde, sum_mul, mul_sum]
  rw [show S.wittDagger j.castSucc = ∑ k : Fin n, if k = j then S.wittDagger k.castSucc else 0 by
    rw [sum_ite_eq']; simp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.dz_mul_zCoord, mul_add, ← mul_assoc, S.wittDagger_commute_zCoord, mul_assoc]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

private theorem hDiracTilde_mul_zCoord_last :
    S.hDiracTilde * S.zCoord (Fin.last n) = S.zCoord (Fin.last n) * S.hDiracTilde := by
  rw [hDiracTilde, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.dz_mul_zCoord, ite_castSucc_eq_last k,
    add_zero, ← mul_assoc, S.wittDagger_commute_zCoord, mul_assoc]

private theorem hDiracTilde_mul_zcCoord (j : Fin (n + 1)) :
    S.hDiracTilde * S.zcCoord j = S.zcCoord j * S.hDiracTilde := by
  rw [hDiracTilde, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.dz_mul_zcCoord, ← mul_assoc, S.wittDagger_commute_zcCoord, mul_assoc]

private theorem hDiracDaggerTilde_mul_zcCoord_castSucc (j : Fin n) :
    S.hDiracDaggerTilde * S.zcCoord j.castSucc =
      S.zcCoord j.castSucc * S.hDiracDaggerTilde + S.witt j.castSucc := by
  rw [hDiracDaggerTilde, sum_mul, mul_sum]
  rw [show S.witt j.castSucc = ∑ k : Fin n, if k = j then S.witt k.castSucc else 0 by
    rw [sum_ite_eq']; simp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.dzc_mul_zcCoord, mul_add, ← mul_assoc, S.witt_commute_zcCoord, mul_assoc]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

private theorem hDiracDaggerTilde_mul_zcCoord_last :
    S.hDiracDaggerTilde * S.zcCoord (Fin.last n) = S.zcCoord (Fin.last n) * S.hDiracDaggerTilde := by
  rw [hDiracDaggerTilde, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.dzc_mul_zcCoord, ite_castSucc_eq_last k,
    add_zero, ← mul_assoc, S.witt_commute_zcCoord, mul_assoc]

private theorem hDiracDaggerTilde_mul_zCoord (j : Fin (n + 1)) :
    S.hDiracDaggerTilde * S.zCoord j = S.zCoord j * S.hDiracDaggerTilde := by
  rw [hDiracDaggerTilde, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.dzc_mul_zCoord, ← mul_assoc, S.witt_commute_zCoord, mul_assoc]

/-- `∂̃_z† 𝔣ⱼ† = ∂_{z̄ⱼ} − 𝔣ⱼ† ∂̃_z†` for `j < n`. -/
theorem hDiracDaggerTilde_mul_wittDagger_castSucc (j : Fin n) :
    S.hDiracDaggerTilde * S.wittDagger j.castSucc =
      S.dzc j.castSucc - S.wittDagger j.castSucc * S.hDiracDaggerTilde := by
  rw [hDiracDaggerTilde, sum_mul, mul_sum, eq_sub_iff_add_eq, ← sum_add_distrib]
  rw [show S.dzc j.castSucc = ∑ k : Fin n, if k = j then S.dzc k.castSucc else 0 by
    rw [sum_ite_eq']; simp]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← S.wittDagger_commute_dzc, ← mul_assoc, ← mul_assoc, ← add_mul,
    S.witt_mul_wittDagger_add]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk, (Fin.castSucc_injective n).ne hk]

theorem dz_last_mul_zCoord_castSucc (j : Fin n) :
    S.dz (Fin.last n) * S.zCoord j.castSucc = S.zCoord j.castSucc * S.dz (Fin.last n) := by
  rw [S.dz_mul_zCoord, ite_last_eq_castSucc j, add_zero]

theorem dzc_last_mul_zcCoord_castSucc (j : Fin n) :
    S.dzc (Fin.last n) * S.zcCoord j.castSucc = S.zcCoord j.castSucc * S.dzc (Fin.last n) := by
  rw [S.dzc_mul_zcCoord, ite_last_eq_castSucc j, add_zero]

private theorem dz_last_mul_zCoord_last :
    S.dz (Fin.last n) * S.zCoord (Fin.last n) = S.zCoord (Fin.last n) * S.dz (Fin.last n) + 1 := by
  rw [S.dz_mul_zCoord, ite_last_eq_last]

private theorem dzc_last_mul_zcCoord_last :
    S.dzc (Fin.last n) * S.zcCoord (Fin.last n) =
      S.zcCoord (Fin.last n) * S.dzc (Fin.last n) + 1 := by
  rw [S.dzc_mul_zcCoord, ite_last_eq_last]

theorem witt_last_mul_wittDagger_castSucc (j : Fin n) :
    S.witt (Fin.last n) * S.wittDagger j.castSucc = -(S.wittDagger j.castSucc * S.witt (Fin.last n)) := by
  have h := S.witt_mul_wittDagger_add (Fin.last n) j.castSucc
  rw [ite_last_eq_castSucc j] at h
  exact eq_neg_of_add_eq_zero_left h

end Ring

section Module

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + 1 + (n + 1)))

private theorem apply_apply_of_mul_eq' {A B C : Module.End ℂ M} (h : A * B = C) (x : M) :
    A (B x) = C x :=
  LinearMap.congr_fun h x

/-- `𝔣_L 𝔣_L† B = B` for `B` killed by `𝔣_L`. -/
private theorem witt_last_wittDagger_last_apply {B : M} (hB : S.witt (Fin.last n) B = 0) :
    S.witt (Fin.last n) (S.wittDagger (Fin.last n) B) = B := by
  have h := LinearMap.congr_fun (S.witt_mul_wittDagger_add (Fin.last n) (Fin.last n)) B
  rw [ite_last_eq_last, LinearMap.add_apply] at h
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, hB, map_zero, add_zero] at h

/-- **The value spaces of the splitting**: `A + 𝔣_L† B = 0` with `𝔣_L A = 𝔣_L B = 0` iff
`A = B = 0`. -/
theorem eq_zero_of_add_wittDagger_last {A B : M} (hA : S.witt (Fin.last n) A = 0)
    (hB : S.witt (Fin.last n) B = 0) :
    A + S.wittDagger (Fin.last n) B = 0 ↔ A = 0 ∧ B = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, map_zero, add_zero]⟩
  have h1 := congrArg (S.witt (Fin.last n)) h
  rw [map_add, hA, zero_add, S.witt_last_wittDagger_last_apply hB, map_zero] at h1
  rw [h1, map_zero, add_zero] at h
  exact ⟨h, h1⟩

theorem witt_last_hDiracTilde_apply (x : M) :
    S.witt (Fin.last n) (S.hDiracTilde x) = -S.hDiracTilde (S.witt (Fin.last n) x) :=
  LinearMap.congr_fun S.witt_last_mul_hDiracTilde x

theorem witt_last_hDiracDaggerTilde_apply (x : M) :
    S.witt (Fin.last n) (S.hDiracDaggerTilde x) = -S.hDiracDaggerTilde (S.witt (Fin.last n) x) :=
  LinearMap.congr_fun S.witt_last_mul_hDiracDaggerTilde x

private theorem witt_last_dz_apply (j : Fin (n + 1)) (x : M) :
    S.witt (Fin.last n) (S.dz j x) = S.dz j (S.witt (Fin.last n) x) :=
  LinearMap.congr_fun (S.witt_commute_dz _ _) x

private theorem witt_last_dzc_apply (j : Fin (n + 1)) (x : M) :
    S.witt (Fin.last n) (S.dzc j x) = S.dzc j (S.witt (Fin.last n) x) :=
  LinearMap.congr_fun (S.witt_commute_dzc _ _) x

/-- `∂_z(g⁰ + 𝔣_L† g¹) = ∂̃_z g⁰ + 𝔣_L†(∂_{z_L} g⁰ − ∂̃_z g¹)`. -/
theorem hDirac_pair_apply (g₀ g₁ : M) :
    S.hDirac (g₀ + S.wittDagger (Fin.last n) g₁) = S.hDiracTilde g₀ +
      S.wittDagger (Fin.last n) (S.dz (Fin.last n) g₀ - S.hDiracTilde g₁) := by
  have h1 : S.hDiracTilde (S.wittDagger (Fin.last n) g₁) =
      -S.wittDagger (Fin.last n) (S.hDiracTilde g₁) := by
    have := LinearMap.congr_fun S.wittDagger_last_mul_hDiracTilde g₁
    rw [LinearMap.neg_apply, mul_apply_eq_comp, mul_apply_eq_comp] at this
    rw [this, neg_neg]
  have h2 : S.dz (Fin.last n) (S.wittDagger (Fin.last n) g₁) =
      S.wittDagger (Fin.last n) (S.dz (Fin.last n) g₁) :=
    (LinearMap.congr_fun (S.wittDagger_commute_dz _ _) g₁).symm
  have h3 : S.wittDagger (Fin.last n) (S.wittDagger (Fin.last n) (S.dz (Fin.last n) g₁)) = 0 :=
    LinearMap.congr_fun (S.wittDagger_mul_self (Fin.last n)) (S.dz (Fin.last n) g₁)
  rw [S.hDirac_eq_tilde, LinearMap.add_apply, map_add, map_add, mul_apply_eq_comp,
    mul_apply_eq_comp, h2, h3, add_zero, h1, map_sub]
  abel

/-- `∂_z†(g⁰ + 𝔣_L† g¹) = (∂̃_z† g⁰ + ∂_{z̄_L} g¹) + 𝔣_L†(−∂̃_z† g¹)` for `g⁰`, `g¹` killed by
`𝔣_L`. -/
theorem hDiracDagger_pair_apply {g₀ g₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (h₁ : S.witt (Fin.last n) g₁ = 0) :
    S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) g₁) =
      (S.hDiracDaggerTilde g₀ + S.dzc (Fin.last n) g₁) +
        S.wittDagger (Fin.last n) (-S.hDiracDaggerTilde g₁) := by
  have h1 : S.hDiracDaggerTilde (S.wittDagger (Fin.last n) g₁) =
      -S.wittDagger (Fin.last n) (S.hDiracDaggerTilde g₁) := by
    have := LinearMap.congr_fun S.wittDagger_last_mul_hDiracDaggerTilde g₁
    rw [LinearMap.neg_apply, mul_apply_eq_comp, mul_apply_eq_comp] at this
    rw [this, neg_neg]
  have h2 : S.dzc (Fin.last n) (S.wittDagger (Fin.last n) g₁) =
      S.wittDagger (Fin.last n) (S.dzc (Fin.last n) g₁) :=
    (LinearMap.congr_fun (S.wittDagger_commute_dzc _ _) g₁).symm
  have h3 : S.witt (Fin.last n) (S.wittDagger (Fin.last n) (S.dzc (Fin.last n) g₁)) =
      S.dzc (Fin.last n) g₁ :=
    S.witt_last_wittDagger_last_apply (by rw [S.witt_last_dzc_apply, h₁, map_zero])
  rw [S.hDiracDagger_eq_tilde, LinearMap.add_apply, map_add, map_add, mul_apply_eq_comp,
    mul_apply_eq_comp, S.witt_last_dzc_apply, h₀, map_zero, h2, h3, h1, map_neg]
  abel

/-- **(3.1)–(3.4)**: for `g⁰`, `g¹` killed by `𝔣_L`, `g⁰ + 𝔣_L† g¹` is `h`-monogenic iff
`∂̃_z g⁰ = 0`, `∂_{z_L} g⁰ − ∂̃_z g¹ = 0`, `∂̃_z† g⁰ + ∂_{z̄_L} g¹ = 0` and `∂̃_z† g¹ = 0`. -/
theorem hMonogenic_pair_iff {g₀ g₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (h₁ : S.witt (Fin.last n) g₁ = 0) :
    (S.hDirac (g₀ + S.wittDagger (Fin.last n) g₁) = 0 ∧
        S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) g₁) = 0) ↔
      S.hDiracTilde g₀ = 0 ∧ S.dz (Fin.last n) g₀ - S.hDiracTilde g₁ = 0 ∧
        S.hDiracDaggerTilde g₀ + S.dzc (Fin.last n) g₁ = 0 ∧ S.hDiracDaggerTilde g₁ = 0 := by
  rw [S.hDirac_pair_apply, S.hDiracDagger_pair_apply h₀ h₁,
    S.eq_zero_of_add_wittDagger_last (by rw [S.witt_last_hDiracTilde_apply, h₀, map_zero, neg_zero])
      (by rw [map_sub, S.witt_last_dz_apply, S.witt_last_hDiracTilde_apply, h₀, h₁, map_zero,
        map_zero, neg_zero, sub_zero]),
    S.eq_zero_of_add_wittDagger_last
      (by rw [map_add, S.witt_last_hDiracDaggerTilde_apply, S.witt_last_dzc_apply, h₀, h₁, map_zero,
        map_zero, neg_zero, add_zero])
      (by rw [map_neg, S.witt_last_hDiracDaggerTilde_apply, h₁, map_zero, neg_zero, neg_zero]),
    neg_eq_zero]
  tauto

/-- `¼Δx = ∂̃_z∂̃_z†x + ∂̃_z†∂̃_z x + ∂_{z_L}∂_{z̄_L} x`. -/
theorem laplacian_apply_eq_tilde (x : M) :
    S.laplacian x = (4 : ℂ) • (S.hDiracTilde (S.hDiracDaggerTilde x) +
      S.hDiracDaggerTilde (S.hDiracTilde x) + S.dz (Fin.last n) (S.dzc (Fin.last n) x)) := by
  rw [S.laplacian_eq, S.laplacian_eq_tilde]
  rfl

private theorem dzc_wittDagger_apply (j k : Fin (n + 1)) (x : M) :
    S.dzc k (S.wittDagger j x) = S.wittDagger j (S.dzc k x) :=
  (LinearMap.congr_fun (S.wittDagger_commute_dzc j k) x).symm

private theorem hDiracTilde_dzc_apply (x : M) :
    S.hDiracTilde (S.dzc (Fin.last n) x) = S.dzc (Fin.last n) (S.hDiracTilde x) :=
  (LinearMap.congr_fun S.dzc_last_mul_hDiracTilde x).symm

private theorem hDiracDaggerTilde_dz_apply (x : M) :
    S.hDiracDaggerTilde (S.dz (Fin.last n) x) = S.dz (Fin.last n) (S.hDiracDaggerTilde x) :=
  (LinearMap.congr_fun S.dz_last_mul_hDiracDaggerTilde x).symm

private theorem dzc_dz_apply (x : M) :
    S.dzc (Fin.last n) (S.dz (Fin.last n) x) = S.dz (Fin.last n) (S.dzc (Fin.last n) x) :=
  (LinearMap.congr_fun (S.dz_mul_dzc _ _) x).symm

/-- `𝔣_L 𝔣_L† ∂_{z̄_L} ∂_{z_L} g = ∂_{z_L} ∂_{z̄_L} g` for `g` killed by `𝔣_L`. -/
private theorem witt_wittDagger_dzc_dz_apply {g : M} (h : S.witt (Fin.last n) g = 0) :
    S.witt (Fin.last n) (S.wittDagger (Fin.last n) (S.dzc (Fin.last n) (S.dz (Fin.last n) g))) =
      S.dz (Fin.last n) (S.dzc (Fin.last n) g) := by
  rw [S.witt_last_wittDagger_last_apply (by rw [S.witt_last_dzc_apply, S.witt_last_dz_apply, h,
    map_zero, map_zero]), dzc_dz_apply]

/-- **(3.5)** from (3.2)–(3.3): `∂̃_z∂̃_z† g⁰ + ∂_{z_L}∂_{z̄_L} g⁰ = 0`, also written
`[∂̃_z∂̃_z† + (𝔣_L∂_{z̄_L})(𝔣_L†∂_{z_L})] g⁰ = 0`. -/
theorem display_3_5 {g₀ g₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (h32 : S.dz (Fin.last n) g₀ - S.hDiracTilde g₁ = 0)
    (h33 : S.hDiracDaggerTilde g₀ + S.dzc (Fin.last n) g₁ = 0) :
    S.hDiracTilde (S.hDiracDaggerTilde g₀) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₀) = 0 ∧
      S.hDiracTilde (S.hDiracDaggerTilde g₀) + S.witt (Fin.last n) (S.dzc (Fin.last n)
        (S.wittDagger (Fin.last n) (S.dz (Fin.last n) g₀))) = 0 := by
  have e : S.hDiracTilde (S.hDiracDaggerTilde g₀) +
      S.dz (Fin.last n) (S.dzc (Fin.last n) g₀) = 0 := by
    rw [eq_neg_of_add_eq_zero_left h33, map_neg, hDiracTilde_dzc_apply, ← sub_eq_zero.1 h32,
      dzc_dz_apply, neg_add_cancel]
  refine ⟨e, ?_⟩
  rw [S.dzc_wittDagger_apply, S.witt_wittDagger_dzc_dz_apply h₀]
  exact e

/-- **(3.6)** from (3.2)–(3.3): `∂̃_z†∂̃_z g¹ + ∂_{z_L}∂_{z̄_L} g¹ = 0`, also written with
`(𝔣_L∂_{z̄_L})(𝔣_L†∂_{z_L})`. -/
theorem display_3_6 {g₀ g₁ : M} (h₁ : S.witt (Fin.last n) g₁ = 0)
    (h32 : S.dz (Fin.last n) g₀ - S.hDiracTilde g₁ = 0)
    (h33 : S.hDiracDaggerTilde g₀ + S.dzc (Fin.last n) g₁ = 0) :
    S.hDiracDaggerTilde (S.hDiracTilde g₁) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₁) = 0 ∧
      S.hDiracDaggerTilde (S.hDiracTilde g₁) + S.witt (Fin.last n) (S.dzc (Fin.last n)
        (S.wittDagger (Fin.last n) (S.dz (Fin.last n) g₁))) = 0 := by
  have e : S.hDiracDaggerTilde (S.hDiracTilde g₁) +
      S.dz (Fin.last n) (S.dzc (Fin.last n) g₁) = 0 := by
    rw [← sub_eq_zero.1 h32, hDiracDaggerTilde_dz_apply, eq_neg_of_add_eq_zero_left h33, map_neg,
      neg_add_cancel]
  refine ⟨e, ?_⟩
  rw [S.dzc_wittDagger_apply, S.witt_wittDagger_dzc_dz_apply h₁]
  exact e

/-- **(3.7)**: for `g⁰` killed by `𝔣_L` with `∂̃_z g⁰ = 0`,
`¼Δg⁰ = (∂̃_z∂̃_z† + 𝔣_L𝔣_L†∂_{z̄_L}∂_{z_L}) g⁰`. -/
theorem display_3_7 {g₀ : M} (h₀ : S.witt (Fin.last n) g₀ = 0) (h31 : S.hDiracTilde g₀ = 0) :
    (1 / 4 : ℂ) • S.laplacian g₀ = S.hDiracTilde (S.hDiracDaggerTilde g₀) +
      S.witt (Fin.last n) (S.wittDagger (Fin.last n) (S.dzc (Fin.last n)
        (S.dz (Fin.last n) g₀))) := by
  rw [S.laplacian_apply_eq_tilde, smul_smul, h31, map_zero, add_zero,
    S.witt_wittDagger_dzc_dz_apply h₀]
  norm_num

/-- For `g⁰` with `∂̃_z g⁰ = 0`: `Δg⁰ = 0` iff `∂̃_z∂̃_z† g⁰ + ∂_{z_L}∂_{z̄_L} g⁰ = 0`. -/
theorem laplacian_eq_zero_iff_of_hDiracTilde {g₀ : M} (h31 : S.hDiracTilde g₀ = 0) :
    S.laplacian g₀ = 0 ↔
      S.hDiracTilde (S.hDiracDaggerTilde g₀) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₀) = 0 := by
  rw [S.laplacian_apply_eq_tilde, h31, map_zero, add_zero, smul_eq_zero]
  simp

/-- For `g¹` with `∂̃_z† g¹ = 0`: `Δg¹ = 0` iff `∂̃_z†∂̃_z g¹ + ∂_{z_L}∂_{z̄_L} g¹ = 0`. -/
theorem laplacian_eq_zero_iff_of_hDiracDaggerTilde {g₁ : M} (h34 : S.hDiracDaggerTilde g₁ = 0) :
    S.laplacian g₁ = 0 ↔
      S.hDiracDaggerTilde (S.hDiracTilde g₁) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₁) = 0 := by
  rw [S.laplacian_apply_eq_tilde, h34, map_zero, zero_add, smul_eq_zero]
  simp

/-- **Observation (a)**: the components of a Hermitean conjugate pair are harmonic. -/
theorem laplacian_pair_eq_zero {g₀ g₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (h₁ : S.witt (Fin.last n) g₁ = 0)
    (hg : S.hDirac (g₀ + S.wittDagger (Fin.last n) g₁) = 0 ∧
      S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) g₁) = 0) :
    S.laplacian g₀ = 0 ∧ S.laplacian g₁ = 0 := by
  obtain ⟨h31, h32, h33, h34⟩ := (S.hMonogenic_pair_iff h₀ h₁).1 hg
  exact ⟨(S.laplacian_eq_zero_iff_of_hDiracTilde h31).2 (S.display_3_5 h₀ h32 h33).1,
    (S.laplacian_eq_zero_iff_of_hDiracDaggerTilde h34).2 (S.display_3_6 h₁ h32 h33).1⟩

/-- **Observations (b)–(c)**: `g⁰ ∈ Ker ∂̃_z`, and `∂̃_z† g⁰ = 0` iff `∂_{z̄_L} g¹ = 0`;
`g¹ ∈ Ker ∂̃_z†`, and `∂̃_z g¹ = 0` iff `∂_{z_L} g⁰ = 0`. -/
theorem observations_b_c {g₀ g₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (h₁ : S.witt (Fin.last n) g₁ = 0)
    (hg : S.hDirac (g₀ + S.wittDagger (Fin.last n) g₁) = 0 ∧
      S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) g₁) = 0) :
    (S.hDiracTilde g₀ = 0 ∧ (S.hDiracDaggerTilde g₀ = 0 ↔ S.dzc (Fin.last n) g₁ = 0)) ∧
      (S.hDiracDaggerTilde g₁ = 0 ∧ (S.hDiracTilde g₁ = 0 ↔ S.dz (Fin.last n) g₀ = 0)) := by
  obtain ⟨h31, h32, h33, h34⟩ := (S.hMonogenic_pair_iff h₀ h₁).1 hg
  rw [eq_neg_of_add_eq_zero_left h33, neg_eq_zero, sub_eq_zero.1 h32]
  exact ⟨⟨h31, Iff.rfl⟩, h34, Iff.rfl⟩

/-- **The Problem is not uniquely solvable**: adding to `g¹` a `k` with `𝔣_L† k` `h`-monogenic
keeps a Hermitean conjugate pair. -/
theorem hMonogenic_pair_add {g₀ g₁ k : M}
    (hg : S.hDirac (g₀ + S.wittDagger (Fin.last n) g₁) = 0 ∧
      S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) g₁) = 0)
    (hk : S.hDirac (S.wittDagger (Fin.last n) k) = 0 ∧
      S.hDiracDagger (S.wittDagger (Fin.last n) k) = 0) :
    S.hDirac (g₀ + S.wittDagger (Fin.last n) (g₁ + k)) = 0 ∧
      S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) (g₁ + k)) = 0 := by
  have e : g₀ + S.wittDagger (Fin.last n) (g₁ + k) =
      (g₀ + S.wittDagger (Fin.last n) g₁) + S.wittDagger (Fin.last n) k := by
    rw [map_add, add_assoc]
  rw [e, map_add S.hDirac, map_add S.hDiracDagger, hg.1, hg.2, hk.1, hk.2, add_zero]
  exact ⟨rfl, rfl⟩

/-- **After (3.9)**: with `∂_{z̄_L} G¹ = −∂̃_z† g⁰` and (3.5), `∂_{z̄_L}∂_{z_L} g⁰ − ∂_{z̄_L}∂̃_z G¹
= ∂_{z̄_L}∂_{z_L} g⁰ + ∂̃_z∂̃_z† g⁰ = 0`: the variable `z̄_L` does not occur in (3.9). -/
theorem display_after_3_9 {g₀ G₁ : M}
    (h35 : S.hDiracTilde (S.hDiracDaggerTilde g₀) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₀) = 0)
    (hG : S.dzc (Fin.last n) G₁ = -S.hDiracDaggerTilde g₀) :
    S.dzc (Fin.last n) (S.dz (Fin.last n) g₀) - S.dzc (Fin.last n) (S.hDiracTilde G₁) =
        S.dzc (Fin.last n) (S.dz (Fin.last n) g₀) + S.hDiracTilde (S.hDiracDaggerTilde g₀) ∧
      S.dzc (Fin.last n) (S.dz (Fin.last n) g₀ - S.hDiracTilde G₁) = 0 := by
  have e : S.dzc (Fin.last n) (S.hDiracTilde G₁) = -S.hDiracTilde (S.hDiracDaggerTilde g₀) := by
    rw [apply_apply_of_mul_eq' S.dzc_last_mul_hDiracTilde, mul_apply_eq_comp, hG, map_neg]
  refine ⟨by rw [e, sub_neg_eq_add], ?_⟩
  rw [map_sub, e, sub_neg_eq_add, dzc_dz_apply, add_comm]
  exact h35

/-- **Theorem 3 (i)–(iii)**, from the solutions of its system: for `g⁰` killed by `𝔣_L` with
`∂̃_z g⁰ = 0`, `G¹`, `h¹` killed by `𝔣_L` with `∂_{z̄_L} G¹ = −∂̃_z† g⁰`, `∂_{z̄_L} h¹ = 0`,
`∂̃_z h¹ = ∂_{z_L} g⁰ − ∂̃_z G¹`, `∂̃_z† h¹ = 0`, and `∂̃_z† G¹ = 0`, the function `g¹ = G¹ + h¹` has
`∂̃_z† g¹ = 0`, `∂̃_z g¹ = ∂_{z_L} g⁰`, `∂_{z̄_L} g¹ = −∂̃_z† g⁰`, is harmonic, and
`g⁰ + 𝔣_L† g¹` is `h`-monogenic. -/
theorem conjugatePair_of_system {g₀ G₁ h₁ : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (hG₁ : S.witt (Fin.last n) G₁ = 0) (hh₁ : S.witt (Fin.last n) h₁ = 0)
    (h31 : S.hDiracTilde g₀ = 0) (hG : S.dzc (Fin.last n) G₁ = -S.hDiracDaggerTilde g₀)
    (hhc : S.dzc (Fin.last n) h₁ = 0)
    (hh : S.hDiracTilde h₁ = S.dz (Fin.last n) g₀ - S.hDiracTilde G₁)
    (hhd : S.hDiracDaggerTilde h₁ = 0) (hGd : S.hDiracDaggerTilde G₁ = 0) :
    (S.hDiracDaggerTilde (G₁ + h₁) = 0 ∧ S.hDiracTilde (G₁ + h₁) = S.dz (Fin.last n) g₀ ∧
        S.dzc (Fin.last n) (G₁ + h₁) = -S.hDiracDaggerTilde g₀) ∧
      S.laplacian (G₁ + h₁) = 0 ∧
      (S.hDirac (g₀ + S.wittDagger (Fin.last n) (G₁ + h₁)) = 0 ∧
        S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) (G₁ + h₁)) = 0) := by
  have i1 : S.hDiracDaggerTilde (G₁ + h₁) = 0 := by rw [map_add, hGd, hhd, add_zero]
  have i2 : S.hDiracTilde (G₁ + h₁) = S.dz (Fin.last n) g₀ := by
    rw [map_add, hh, add_sub_cancel]
  have i3 : S.dzc (Fin.last n) (G₁ + h₁) = -S.hDiracDaggerTilde g₀ := by
    rw [map_add, hG, hhc, add_zero]
  have hv : S.witt (Fin.last n) (G₁ + h₁) = 0 := by rw [map_add, hG₁, hh₁, add_zero]
  have hm := (S.hMonogenic_pair_iff h₀ hv).2
    ⟨h31, by rw [i2, sub_self], by rw [i3, add_neg_cancel], i1⟩
  exact ⟨⟨i1, i2, i3⟩, (S.laplacian_pair_eq_zero h₀ hv hm).2, hm⟩

/-- **Theorem 4 (i)–(iii)**, with `∂̃_z G⁰ = 0`: for `g¹` killed by `𝔣_L` with `∂̃_z† g¹ = 0`, `G⁰`
with `∂_{z_L} G⁰ = ∂̃_z g¹` and `∂̃_z G⁰ = 0`, and `h⁰ ∈ Ker ∂̃_z` with `∂_{z_L} h⁰ = 0` and
`∂̃_z† h⁰ = −∂_{z̄_L} g¹ − ∂̃_z† G⁰`, all killed by `𝔣_L`, the function `g⁰ = G⁰ + h⁰` has
`∂̃_z g⁰ = 0`, `∂̃_z† g⁰ = −∂_{z̄_L} g¹`, `∂_{z_L} g⁰ = ∂̃_z g¹`, is harmonic, and `g⁰ + 𝔣_L† g¹` is
`h`-monogenic. -/
theorem conjugatePair_of_system' {g₁ G₀ h₀ : M} (h₁ : S.witt (Fin.last n) g₁ = 0)
    (hG₀ : S.witt (Fin.last n) G₀ = 0) (hh₀ : S.witt (Fin.last n) h₀ = 0)
    (h34 : S.hDiracDaggerTilde g₁ = 0) (hG : S.dz (Fin.last n) G₀ = S.hDiracTilde g₁)
    (hGt : S.hDiracTilde G₀ = 0) (hhz : S.dz (Fin.last n) h₀ = 0) (hht : S.hDiracTilde h₀ = 0)
    (hhd : S.hDiracDaggerTilde h₀ = -S.dzc (Fin.last n) g₁ - S.hDiracDaggerTilde G₀) :
    (S.hDiracTilde (G₀ + h₀) = 0 ∧ S.hDiracDaggerTilde (G₀ + h₀) = -S.dzc (Fin.last n) g₁ ∧
        S.dz (Fin.last n) (G₀ + h₀) = S.hDiracTilde g₁) ∧
      S.laplacian (G₀ + h₀) = 0 ∧
      (S.hDirac ((G₀ + h₀) + S.wittDagger (Fin.last n) g₁) = 0 ∧
        S.hDiracDagger ((G₀ + h₀) + S.wittDagger (Fin.last n) g₁) = 0) := by
  have i1 : S.hDiracTilde (G₀ + h₀) = 0 := by rw [map_add, hGt, hht, add_zero]
  have i2 : S.hDiracDaggerTilde (G₀ + h₀) = -S.dzc (Fin.last n) g₁ := by
    rw [map_add, hhd, add_sub_cancel]
  have i3 : S.dz (Fin.last n) (G₀ + h₀) = S.hDiracTilde g₁ := by rw [map_add, hG, hhz, add_zero]
  have hv : S.witt (Fin.last n) (G₀ + h₀) = 0 := by rw [map_add, hG₀, hh₀, add_zero]
  have hm := (S.hMonogenic_pair_iff hv h₁).2
    ⟨i1, by rw [i3, sub_self], by rw [i2, neg_add_cancel], h34⟩
  exact ⟨⟨i1, i2, i3⟩, (S.laplacian_pair_eq_zero hv h₁ hm).1, hm⟩

/-- **(6.1) and Proposition 1**: for `g⁰` killed by `𝔣_L` with `∂̃_z g⁰ = 0`, `F¹`, `W` killed by
`𝔣_L` in `Ker ∂̃_z`, `∂_{z̄_L} F¹ = −g⁰`, `∂_{z̄_L} W = 0` and
`∂̃_z∂̃_z† W = ∂_{z_L} g⁰ − ∂̃_z∂̃_z† F¹`, the potential `H¹ = F¹ + W` has (a)
`∂̃_z∂̃_z† H¹ = ∂_{z_L} g⁰`, (b) `∂̃_z H¹ = 0`, (c) `∂_{z̄_L} H¹ = −g⁰`, (d) `ΔH¹ = 0`; it is killed
by `𝔣_L`, and `g⁰ + 𝔣_L† ∂̃_z† H¹ = −∂_z†[𝔣_L† H¹]` is `h`-monogenic (Theorem 9). -/
theorem potential_first_kind {g₀ F₁ W : M} (h₀ : S.witt (Fin.last n) g₀ = 0)
    (hF : S.witt (Fin.last n) F₁ = 0) (hW : S.witt (Fin.last n) W = 0)
    (h31 : S.hDiracTilde g₀ = 0) (hFt : S.hDiracTilde F₁ = 0) (hFc : S.dzc (Fin.last n) F₁ = -g₀)
    (hWt : S.hDiracTilde W = 0) (hWc : S.dzc (Fin.last n) W = 0)
    (hWe : S.hDiracTilde (S.hDiracDaggerTilde W) =
      S.dz (Fin.last n) g₀ - S.hDiracTilde (S.hDiracDaggerTilde F₁)) :
    (S.hDiracTilde (S.hDiracDaggerTilde (F₁ + W)) = S.dz (Fin.last n) g₀ ∧
        S.hDiracTilde (F₁ + W) = 0 ∧ S.dzc (Fin.last n) (F₁ + W) = -g₀ ∧
        S.laplacian (F₁ + W) = 0) ∧
      S.witt (Fin.last n) (F₁ + W) = 0 ∧
      g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W)) =
        -S.hDiracDagger (S.wittDagger (Fin.last n) (F₁ + W)) ∧
      (S.hDirac (g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W))) = 0 ∧
        S.hDiracDagger (g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W))) = 0) := by
  have a : S.hDiracTilde (S.hDiracDaggerTilde (F₁ + W)) = S.dz (Fin.last n) g₀ := by
    rw [map_add, map_add, hWe, add_sub_cancel]
  have b : S.hDiracTilde (F₁ + W) = 0 := by rw [map_add, hFt, hWt, add_zero]
  have c : S.dzc (Fin.last n) (F₁ + W) = -g₀ := by rw [map_add, hFc, hWc, add_zero]
  have d : S.laplacian (F₁ + W) = 0 := by
    rw [S.laplacian_apply_eq_tilde, a, b, map_zero, add_zero, c, map_neg, add_neg_cancel,
      smul_zero]
  have hv : S.witt (Fin.last n) (F₁ + W) = 0 := by rw [map_add, hF, hW, add_zero]
  have hv' : S.witt (Fin.last n) (S.hDiracDaggerTilde (F₁ + W)) = 0 := by
    rw [S.witt_last_hDiracDaggerTilde_apply, hv, map_zero, neg_zero]
  have e : g₀ + S.wittDagger (Fin.last n) (S.hDiracDaggerTilde (F₁ + W)) =
      -S.hDiracDagger (S.wittDagger (Fin.last n) (F₁ + W)) := by
    have := S.hDiracDagger_pair_apply (g₀ := 0) (g₁ := F₁ + W) (map_zero _) hv
    rw [zero_add, map_zero, zero_add, c] at this
    rw [this, neg_add, neg_neg, ← map_neg, neg_neg]
  have hm := (S.hMonogenic_pair_iff h₀ hv').2 ⟨h31, by rw [a, sub_self],
    by rw [apply_apply_of_mul_eq' S.dzc_last_mul_hDiracDaggerTilde, mul_apply_eq_comp, c,
      map_neg, add_neg_cancel],
    by rw [← mul_apply_eq_comp, S.hDiracDaggerTilde_mul_self, LinearMap.zero_apply]⟩
  exact ⟨⟨a, b, c, d⟩, hv, e, hm⟩

end Module

section Second

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + 1 + (n + 1)))

private theorem hDiracTilde_hDiracTilde_apply (x : M) : S.hDiracTilde (S.hDiracTilde x) = 0 :=
  LinearMap.congr_fun S.hDiracTilde_mul_self x

private theorem hDiracDaggerTilde_hDiracDaggerTilde_apply (x : M) :
    S.hDiracDaggerTilde (S.hDiracDaggerTilde x) = 0 :=
  LinearMap.congr_fun S.hDiracDaggerTilde_mul_self x

private theorem dz_hDiracTilde_apply (x : M) :
    S.dz (Fin.last n) (S.hDiracTilde x) = S.hDiracTilde (S.dz (Fin.last n) x) :=
  LinearMap.congr_fun S.dz_last_mul_hDiracTilde x

/-- **Theorem 9' (i)–(iii)**, with the sign of the equation for `V` corrected: for `g¹` killed by
`𝔣_L` with `∂̃_z† g¹ = 0`, `F⁰`, `V` killed by `𝔣_L` in `Ker ∂̃_z†`, `∂_{z_L} F⁰ = g¹`,
`∂_{z_L} V = 0` and `∂̃_z†∂̃_z V = −∂_{z̄_L} g¹ − ∂̃_z†∂̃_z F⁰`, the potential of the second kind
`H⁰ = F⁰ + V` is killed by `𝔣_L`, harmonic, in `Ker ∂̃_z†`, `g⁰ = ∂̃_z H⁰` is conjugate to `g¹`,
and `g⁰ + 𝔣_L† g¹ = ∂_z H⁰` is `h`-monogenic. -/
theorem potential_second_kind {g₁ F₀ V : M} (h₁ : S.witt (Fin.last n) g₁ = 0)
    (hF : S.witt (Fin.last n) F₀ = 0) (hV : S.witt (Fin.last n) V = 0)
    (h34 : S.hDiracDaggerTilde g₁ = 0) (hFd : S.hDiracDaggerTilde F₀ = 0)
    (hFz : S.dz (Fin.last n) F₀ = g₁) (hVd : S.hDiracDaggerTilde V = 0)
    (hVz : S.dz (Fin.last n) V = 0)
    (hVe : S.hDiracDaggerTilde (S.hDiracTilde V) =
      -S.dzc (Fin.last n) g₁ - S.hDiracDaggerTilde (S.hDiracTilde F₀)) :
    (S.witt (Fin.last n) (F₀ + V) = 0 ∧ S.laplacian (F₀ + V) = 0 ∧
        S.hDiracDaggerTilde (F₀ + V) = 0) ∧
      (S.hDirac (S.hDiracTilde (F₀ + V) + S.wittDagger (Fin.last n) g₁) = 0 ∧
        S.hDiracDagger (S.hDiracTilde (F₀ + V) + S.wittDagger (Fin.last n) g₁) = 0) ∧
      S.hDiracTilde (F₀ + V) + S.wittDagger (Fin.last n) g₁ = S.hDirac (F₀ + V) := by
  have hv : S.witt (Fin.last n) (F₀ + V) = 0 := by rw [map_add, hF, hV, add_zero]
  have hd : S.hDiracDaggerTilde (F₀ + V) = 0 := by rw [map_add, hFd, hVd, add_zero]
  have hz : S.dz (Fin.last n) (F₀ + V) = g₁ := by rw [map_add, hFz, hVz, add_zero]
  have he : S.hDiracDaggerTilde (S.hDiracTilde (F₀ + V)) = -S.dzc (Fin.last n) g₁ := by
    rw [map_add, map_add, hVe, add_sub_cancel]
  have hl : S.laplacian (F₀ + V) = 0 := by
    rw [S.laplacian_apply_eq_tilde, hd, map_zero, zero_add, he, ← S.dzc_dz_apply, hz,
      neg_add_cancel, smul_zero]
  have hv' : S.witt (Fin.last n) (S.hDiracTilde (F₀ + V)) = 0 := by
    rw [S.witt_last_hDiracTilde_apply, hv, map_zero, neg_zero]
  refine ⟨⟨hv, hl, hd⟩, (S.hMonogenic_pair_iff hv' h₁).2 ⟨S.hDiracTilde_hDiracTilde_apply _,
    by rw [dz_hDiracTilde_apply, hz, sub_self], by rw [he, neg_add_cancel], h34⟩, ?_⟩
  rw [S.hDirac_eq_tilde, LinearMap.add_apply, mul_apply_eq_comp, hz]

/-- In Theorem 9', the equation `∂̃_z†∂̃_z V = ∂_{z̄_L} g¹ − ∂̃_z†∂̃_z F⁰` as printed makes
`∂_z H⁰` `h`-monogenic only when `∂_{z̄_L} g¹ = 0`: then `∂̃_z†∂̃_z H⁰ + ∂_{z̄_L} g¹ = 2∂_{z̄_L} g¹`. -/
theorem dzc_eq_zero_of_potential_second_kind_printed {g₁ F₀ V : M}
    (h₁ : S.witt (Fin.last n) g₁ = 0) (hF : S.witt (Fin.last n) F₀ = 0)
    (hV : S.witt (Fin.last n) V = 0) (hFz : S.dz (Fin.last n) F₀ = g₁)
    (hVz : S.dz (Fin.last n) V = 0)
    (hVe : S.hDiracDaggerTilde (S.hDiracTilde V) =
      S.dzc (Fin.last n) g₁ - S.hDiracDaggerTilde (S.hDiracTilde F₀))
    (hm : S.hDiracDagger (S.hDirac (F₀ + V)) = 0) : S.dzc (Fin.last n) g₁ = 0 := by
  have hv : S.witt (Fin.last n) (F₀ + V) = 0 := by rw [map_add, hF, hV, add_zero]
  have hz : S.dz (Fin.last n) (F₀ + V) = g₁ := by rw [map_add, hFz, hVz, add_zero]
  have hv' : S.witt (Fin.last n) (S.hDiracTilde (F₀ + V)) = 0 := by
    rw [S.witt_last_hDiracTilde_apply, hv, map_zero, neg_zero]
  rw [S.hDirac_eq_tilde, LinearMap.add_apply, mul_apply_eq_comp, hz,
    S.hDiracDagger_pair_apply hv' h₁, S.eq_zero_of_add_wittDagger_last
      (by rw [map_add, S.witt_last_hDiracDaggerTilde_apply, hv', S.witt_last_dzc_apply, h₁,
        map_zero, map_zero, neg_zero, add_zero])
      (by rw [map_neg, S.witt_last_hDiracDaggerTilde_apply, h₁, map_zero, neg_zero, neg_zero]),
    map_add, map_add, hVe, add_sub_cancel, ← two_smul ℂ] at hm
  exact (smul_eq_zero.1 hm.1).resolve_left two_ne_zero

/-! ### A vacuum: the counterexamples -/

variable {c : M}

private theorem dz_apply_of_vacuum (hD : ∀ i, S.D i c = 0) (k : Fin (n + 1)) : S.dz k c = 0 := by
  simp [DiracWeylSystem.dz, LinearMap.smul_apply, LinearMap.sub_apply, hD]

private theorem dzc_apply_of_vacuum (hD : ∀ i, S.D i c = 0) (k : Fin (n + 1)) : S.dzc k c = 0 := by
  simp [DiracWeylSystem.dzc, LinearMap.smul_apply, LinearMap.add_apply, hD]

private theorem hDiracTilde_apply_of_vacuum (hD : ∀ i, S.D i c = 0) : S.hDiracTilde c = 0 := by
  simp [hDiracTilde, LinearMap.sum_apply, mul_apply_eq_comp, S.dz_apply_of_vacuum hD]

private theorem hDiracDaggerTilde_apply_of_vacuum (hD : ∀ i, S.D i c = 0) :
    S.hDiracDaggerTilde c = 0 := by
  simp [hDiracDaggerTilde, LinearMap.sum_apply, mul_apply_eq_comp, S.dzc_apply_of_vacuum hD]

private theorem witt_wittDagger_apply_of_vacuum (hf : ∀ j, S.witt j c = 0) (j : Fin (n + 1)) :
    S.witt j (S.wittDagger j c) = c := by
  have h := LinearMap.congr_fun (S.witt_mul_wittDagger_add j j) c
  simpa [mul_apply_eq_comp, hf] using h

/-- **Theorem 4 as printed fails** for `n ≥ 1` (the paper's `n ≥ 2`) in any module with a nonzero
vacuum `c`: `g¹ = 0`, `G⁰ = z₁ c` solves `∂_{z_L} G⁰ = ∂̃_z g¹`, `h⁰ = 0` satisfies the conditions
on `h⁰`, but `∂̃_z(G⁰ + h⁰) = 𝔣₁† c ≠ 0`. -/
theorem not_conjugatePair_of_system'_printed (hn : 0 < n) (hc : c ≠ 0)
    (hD : ∀ i, S.D i c = 0) (hf : ∀ j, S.witt j c = 0) :
    ¬ ∀ g₁ G₀ h₀ : M, S.witt (Fin.last n) g₁ = 0 → S.witt (Fin.last n) G₀ = 0 →
      S.witt (Fin.last n) h₀ = 0 → S.hDiracDaggerTilde g₁ = 0 →
      S.hDiracDaggerTilde (S.hDiracTilde g₁) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₁) = 0 →
      S.dz (Fin.last n) G₀ = S.hDiracTilde g₁ → S.dz (Fin.last n) h₀ = 0 →
      S.hDiracTilde h₀ = 0 →
      S.hDiracDaggerTilde h₀ = -S.dzc (Fin.last n) g₁ - S.hDiracDaggerTilde G₀ →
      S.hDiracTilde (G₀ + h₀) = 0 := by
  intro h
  set j : Fin n := ⟨0, hn⟩
  have e1 : S.witt (Fin.last n) (S.zCoord j.castSucc c) = 0 := by
    rw [apply_apply_of_mul_eq' (S.witt_commute_zCoord _ _), mul_apply_eq_comp, hf, map_zero]
  have e2 : S.dz (Fin.last n) (S.zCoord j.castSucc c) = 0 := by
    rw [apply_apply_of_mul_eq' (S.dz_last_mul_zCoord_castSucc j), mul_apply_eq_comp,
      S.dz_apply_of_vacuum hD, map_zero]
  have e3 : S.hDiracDaggerTilde (S.zCoord j.castSucc c) = 0 := by
    rw [apply_apply_of_mul_eq' (S.hDiracDaggerTilde_mul_zCoord _), mul_apply_eq_comp,
      S.hDiracDaggerTilde_apply_of_vacuum hD, map_zero]
  have e4 : S.hDiracTilde (S.zCoord j.castSucc c) = S.wittDagger j.castSucc c := by
    rw [apply_apply_of_mul_eq' (S.hDiracTilde_mul_zCoord_castSucc j), LinearMap.add_apply,
      mul_apply_eq_comp, S.hDiracTilde_apply_of_vacuum hD, map_zero, zero_add]
  have := h 0 (S.zCoord j.castSucc c) 0 (map_zero _) e1 (map_zero _) (map_zero _)
    (by simp) (by rw [e2, map_zero]) (map_zero _) (map_zero _) (by simp [e3])
  rw [add_zero, e4] at this
  have h2 := S.witt_wittDagger_apply_of_vacuum hf j.castSucc
  rw [this, map_zero] at h2
  exact hc h2.symm

/-- **Theorem 9' as printed fails** for `n ≥ 1` (the paper's `n ≥ 2`) in any module with a nonzero
vacuum `c`: `g¹ = z̄_L c`, `F⁰ = z_L z̄_L c` and `V = z₁ z̄₁ c` satisfy its conditions with
`∂̃_z†∂̃_z V = ∂_{z̄_L} g¹ − ∂̃_z†∂̃_z F⁰ = c`, but `∂_z(F⁰ + V)` is not `h`-monogenic. -/
theorem not_potential_second_kind_printed (hn : 0 < n) (hc : c ≠ 0)
    (hD : ∀ i, S.D i c = 0) (hf : ∀ j, S.witt j c = 0) :
    ¬ ∀ g₁ F₀ V : M, S.witt (Fin.last n) g₁ = 0 → S.hDiracDaggerTilde g₁ = 0 →
      S.hDiracDaggerTilde (S.hDiracTilde g₁) + S.dz (Fin.last n) (S.dzc (Fin.last n) g₁) = 0 →
      S.witt (Fin.last n) F₀ = 0 → S.hDiracDaggerTilde F₀ = 0 → S.dz (Fin.last n) F₀ = g₁ →
      S.witt (Fin.last n) V = 0 → S.hDiracDaggerTilde V = 0 → S.dz (Fin.last n) V = 0 →
      S.hDiracDaggerTilde (S.hDiracTilde V) =
        S.dzc (Fin.last n) g₁ - S.hDiracDaggerTilde (S.hDiracTilde F₀) →
      S.hDiracDagger (S.hDirac (F₀ + V)) = 0 := by
  intro h
  set j : Fin n := ⟨0, hn⟩
  set L := Fin.last n
  have tc := S.hDiracTilde_apply_of_vacuum hD
  have tdc := S.hDiracDaggerTilde_apply_of_vacuum hD
  have dzv := S.dz_apply_of_vacuum hD
  have dzcv := S.dzc_apply_of_vacuum hD
  -- g¹ = z̄_L c
  have g1v : S.witt L (S.zcCoord L c) = 0 := by
    rw [apply_apply_of_mul_eq' (S.witt_commute_zcCoord _ _), mul_apply_eq_comp, hf, map_zero]
  have g1d : S.hDiracDaggerTilde (S.zcCoord L c) = 0 := by
    rw [apply_apply_of_mul_eq' S.hDiracDaggerTilde_mul_zcCoord_last, mul_apply_eq_comp, tdc,
      map_zero]
  have g1t : S.hDiracTilde (S.zcCoord L c) = 0 := by
    rw [apply_apply_of_mul_eq' (S.hDiracTilde_mul_zcCoord _), mul_apply_eq_comp, tc, map_zero]
  have g1c : S.dzc L (S.zcCoord L c) = c := by
    rw [apply_apply_of_mul_eq' S.dzc_last_mul_zcCoord_last, LinearMap.add_apply,
      mul_apply_eq_comp, dzcv, map_zero, zero_add, one_apply_eq_self]
  -- F⁰ = z_L z̄_L c
  have F0v : S.witt L (S.zCoord L (S.zcCoord L c)) = 0 := by
    rw [apply_apply_of_mul_eq' (S.witt_commute_zCoord _ _), mul_apply_eq_comp, g1v, map_zero]
  have F0d : S.hDiracDaggerTilde (S.zCoord L (S.zcCoord L c)) = 0 := by
    rw [apply_apply_of_mul_eq' (S.hDiracDaggerTilde_mul_zCoord _), mul_apply_eq_comp, g1d,
      map_zero]
  have F0z : S.dz L (S.zCoord L (S.zcCoord L c)) = S.zcCoord L c := by
    rw [apply_apply_of_mul_eq' S.dz_last_mul_zCoord_last, LinearMap.add_apply,
      mul_apply_eq_comp, apply_apply_of_mul_eq' (S.dz_mul_zcCoord _ _), mul_apply_eq_comp, dzv,
      map_zero, map_zero, zero_add, one_apply_eq_self]
  have F0t : S.hDiracTilde (S.zCoord L (S.zcCoord L c)) = 0 := by
    rw [apply_apply_of_mul_eq' S.hDiracTilde_mul_zCoord_last, mul_apply_eq_comp, g1t, map_zero]
  -- V = z_j z̄_j c
  have Vv : S.witt L (S.zCoord j.castSucc (S.zcCoord j.castSucc c)) = 0 := by
    rw [apply_apply_of_mul_eq' (S.witt_commute_zCoord _ _), mul_apply_eq_comp,
      apply_apply_of_mul_eq' (S.witt_commute_zcCoord _ _), mul_apply_eq_comp, hf, map_zero,
      map_zero]
  have y_d : S.hDiracDaggerTilde (S.zcCoord j.castSucc c) = 0 := by
    rw [apply_apply_of_mul_eq' (S.hDiracDaggerTilde_mul_zcCoord_castSucc j), LinearMap.add_apply,
      mul_apply_eq_comp, tdc, map_zero, zero_add, hf]
  have Vd : S.hDiracDaggerTilde (S.zCoord j.castSucc (S.zcCoord j.castSucc c)) = 0 := by
    rw [apply_apply_of_mul_eq' (S.hDiracDaggerTilde_mul_zCoord _), mul_apply_eq_comp, y_d,
      map_zero]
  have Vz : S.dz L (S.zCoord j.castSucc (S.zcCoord j.castSucc c)) = 0 := by
    rw [apply_apply_of_mul_eq' (S.dz_last_mul_zCoord_castSucc j), mul_apply_eq_comp,
      apply_apply_of_mul_eq' (S.dz_mul_zcCoord _ _), mul_apply_eq_comp, dzv, map_zero, map_zero]
  have Vt : S.hDiracTilde (S.zCoord j.castSucc (S.zcCoord j.castSucc c)) =
      S.wittDagger j.castSucc (S.zcCoord j.castSucc c) := by
    rw [apply_apply_of_mul_eq' (S.hDiracTilde_mul_zCoord_castSucc j), LinearMap.add_apply,
      mul_apply_eq_comp, apply_apply_of_mul_eq' (S.hDiracTilde_mul_zcCoord _), mul_apply_eq_comp,
      tc, map_zero, map_zero, zero_add]
  have Vdt : S.hDiracDaggerTilde (S.wittDagger j.castSucc (S.zcCoord j.castSucc c)) = c := by
    rw [apply_apply_of_mul_eq' (S.hDiracDaggerTilde_mul_wittDagger_castSucc j),
      LinearMap.sub_apply, mul_apply_eq_comp, y_d, map_zero, sub_zero,
      apply_apply_of_mul_eq' (S.dzc_mul_zcCoord _ _), LinearMap.add_apply, mul_apply_eq_comp, dzcv,
      map_zero, zero_add]
    simp
  have hm := h (S.zcCoord L c) (S.zCoord L (S.zcCoord L c))
    (S.zCoord j.castSucc (S.zcCoord j.castSucc c)) g1v g1d
    (by rw [g1t, map_zero, zero_add, g1c, dzv]) F0v F0d F0z Vv Vd Vz
    (by rw [Vt, Vdt, g1c, F0t, map_zero, sub_zero])
  have := S.dzc_eq_zero_of_potential_second_kind_printed g1v F0v Vv F0z Vz
    (by rw [Vt, Vdt, g1c, F0t, map_zero, sub_zero]) hm
  exact hc (g1c ▸ this)

end Second

/-! ### Chains of primitives -/

section Chains

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **Corollaries 1–2 (v)–(vi)**: for a sequence with `A F_{2k+1} = F_{2k}` and
`B F_{2k+2} = F_{2k+1}`, `(AB)^k F_{2k} = F₀` and `A (BA)^k F_{2k+1} = F₀`. -/
theorem chain_primitives (A B : Module.End ℂ M) (F : ℕ → M)
    (hA : ∀ k, A (F (2 * k + 1)) = F (2 * k)) (hB : ∀ k, B (F (2 * k + 2)) = F (2 * k + 1)) :
    (∀ k, ((A * B) ^ k) (F (2 * k)) = F 0) ∧ ∀ k, A (((B * A) ^ k) (F (2 * k + 1))) = F 0 := by
  have h1 : ∀ k, ((A * B) ^ k) (F (2 * k)) = F 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp,
        show 2 * (k + 1) = 2 * k + 2 by ring, hB, hA, ih]
  refine ⟨h1, fun k => ?_⟩
  induction k with
  | zero => exact hA 0
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp,
      show 2 * (k + 1) + 1 = 2 * (k + 1) + 1 from rfl, hA, show 2 * (k + 1) = 2 * k + 2 by ring,
      hB, ih]

/-- `(AB + BA)^{k+1} = (AB)^{k+1} + (BA)^{k+1}` when `A² = B² = 0`. -/
theorem add_pow_succ_of_sq_eq_zero {A B : Module.End ℂ M} (hA : A * A = 0) (hB : B * B = 0)
    (k : ℕ) : (A * B + B * A) ^ (k + 1) = (A * B) ^ (k + 1) + (B * A) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ (A * B) (k + 1), pow_succ (B * A) (k + 1), add_mul, mul_add,
      mul_add]
    have f1 : A * B * (B * A) = 0 := by rw [mul_assoc, ← mul_assoc B B, hB, zero_mul, mul_zero]
    have f2 : B * A * (A * B) = 0 := by rw [mul_assoc, ← mul_assoc A A, hA, zero_mul, mul_zero]
    have e1 : (A * B) ^ (k + 1) * (B * A) = 0 := by rw [pow_succ, mul_assoc, f1, mul_zero]
    have e2 : (B * A) ^ (k + 1) * (A * B) = 0 := by rw [pow_succ, mul_assoc, f2, mul_zero]
    rw [e1, e2, add_zero, zero_add]

/-- **Corollary 3**: from `F` with `(AB)^k F = M₀`, `A F = 0` and `G` with `(BA)^k G = M₀`,
`B G = 0`, `k ≥ 1`, `H = F − G` has `(AB)^k H = M₀`, `(BA)^k H = −M₀` and `(AB + BA)^k H = 0`,
for `A² = B² = 0`. -/
theorem corollary_3_of_chains {A B : Module.End ℂ M} (hA : A * A = 0) (hB : B * B = 0)
    {k : ℕ} (hk : 1 ≤ k) {F G M₀ : M} (hF : ((A * B) ^ k) F = M₀) (hF0 : A F = 0)
    (hG : ((B * A) ^ k) G = M₀) (hG0 : B G = 0) :
    ((A * B) ^ k) (F - G) = M₀ ∧ ((B * A) ^ k) (F - G) = -M₀ ∧
      ((A * B + B * A) ^ k) (F - G) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e1 : ((A * B) ^ (k + 1)) G = 0 := by
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hG0, map_zero, map_zero]
  have e2 : ((B * A) ^ (k + 1)) F = 0 := by
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hF0, map_zero, map_zero]
  have i1 : ((A * B) ^ (k + 1)) (F - G) = M₀ := by rw [map_sub, hF, e1, sub_zero]
  have i2 : ((B * A) ^ (k + 1)) (F - G) = -M₀ := by rw [map_sub, hG, e2, zero_sub]
  refine ⟨i1, i2, ?_⟩
  rw [add_pow_succ_of_sq_eq_zero hA hB, LinearMap.add_apply, i1, i2, add_neg_cancel]

/-- **The proof of Theorem 5'**: for `A`, `B` of square zero, `A α = φ` and
`(AB + BA) β = −α`, `ψ = α + A B β` has `A ψ = φ` and `B ψ = 0`. -/
theorem exists_primitive_of_laplacian {A B : Module.End ℂ M} (hA : A * A = 0) (hB : B * B = 0)
    {α β φ : M} (hα : A α = φ) (hβ : (A * B + B * A) β = -α) :
    A (α + A (B β)) = φ ∧ B (α + A (B β)) = 0 := by
  refine ⟨by rw [map_add, hα, ← mul_apply_eq_comp A A, hA, LinearMap.zero_apply, add_zero], ?_⟩
  have h1 : B (A (B β)) = -B α := by
    have := congrArg B hβ
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_add, map_neg,
      ← mul_apply_eq_comp B B, hB, LinearMap.zero_apply, add_zero] at this
    exact this
  rw [map_add, h1, add_neg_cancel]

end Chains

end DiracWeylSystem

end ClassicalAnalysis

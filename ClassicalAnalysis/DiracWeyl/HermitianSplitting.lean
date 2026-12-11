/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianHarmonic

/-!
# The splitting of the `h`-monogenic system by spinor degree

[BBDeSESS07b, §5]: the spin-Euler operator `β = ∑ 𝔣ⱼ†𝔣ⱼ` counts the spinor degree, `𝔣ₖ†` raising
and `𝔣ₖ` lowering it by one (`spinEuler_wittDagger_apply_of_eigen`, `spinEuler_witt_apply_of_eigen`,
(5.2)–(5.3)), and so do `∂_z = ∑ 𝔣ⱼ†∂_{zⱼ}` and `∂_z† = ∑ 𝔣ⱼ∂_{zⱼᶜ}`. Parts `F_j` of distinct
spinor degree `j` (`β F_j = j F_j`) therefore have `∂_z F = ∑ ∂_z F_j` with parts of distinct degree
`j + 1`, so `∂_z F = 0` iff every `∂_z F_j = 0`, and likewise for `∂_z†`
(`hDirac_sum_eq_zero_iff`, `hDiracDagger_sum_eq_zero_iff`): the system splits.

The extreme degrees, in any module on which the Hermitean Dirac–Weyl system acts: an `F` killed by
every `𝔣ₖ` (spinor degree `0`, `F = αI`) has `∂_z† F = 0`, and `∂_z F = 0` iff every
`∂_{zⱼ} F = 0` (`hDiracDagger_eq_zero_of_vacuum`, `hDirac_eq_zero_iff_of_vacuum`), since
`𝔣ₖ ∑ⱼ 𝔣ⱼ† Gⱼ = Gₖ` for `Gⱼ` killed by the `𝔣`'s; symmetrically for `F` killed by every `𝔣ₖ†`
(degree `n`, `F = β 𝔣₁†⋯𝔣ₙ†I`), `∂_z F = 0` and `∂_z† F = 0` iff every `∂_{zⱼᶜ} F = 0`
(`hDirac_eq_zero_of_top`, `hDiracDagger_eq_zero_iff_of_top`). In degree `1`, `F = ∑ₖ 𝔣ₖ† Gₖ`,
`∂_z† F = ∑ₖ ∂_{zₖᶜ} Gₖ` (`hDiracDagger_degree_one`) and `∂_z F = 0` iff
`∂_{zⱼ} Gₖ = ∂_{zₖ} Gⱼ` (`hDirac_degree_one_eq_zero_iff`): `[G₁, …, Gₙ]` divergence and rotation
free, the source's characterization for `n = 2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + n))

theorem spinEuler_hDirac_apply_of_eigen {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.spinEuler (S.hDirac F) = (c + 1) • S.hDirac F := by
  have := LinearMap.congr_fun S.spinEuler_mul_hDirac F
  simp only [mul_apply_eq_comp, LinearMap.add_apply, h, map_smul] at this
  rw [this, add_smul, one_smul]

theorem spinEuler_hDiracDagger_apply_of_eigen {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.spinEuler (S.hDiracDagger F) = (c - 1) • S.hDiracDagger F := by
  have := LinearMap.congr_fun S.spinEuler_mul_hDiracDagger F
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, h, map_smul] at this
  rw [this, sub_smul, one_smul]

/-- **(5.2): `𝔣ₖ†` raises the spinor degree by one.** -/
theorem spinEuler_wittDagger_apply_of_eigen (k : Fin n) {F : M} {c : ℂ}
    (h : S.spinEuler F = c • F) :
    S.spinEuler (S.wittDagger k F) = (c + 1) • S.wittDagger k F := by
  have := LinearMap.congr_fun (S.spinEuler_mul_wittDagger k) F
  simp only [mul_apply_eq_comp, LinearMap.add_apply, h, map_smul] at this
  rw [this, add_smul, one_smul]

/-- **(5.3): `𝔣ₖ` lowers the spinor degree by one.** -/
theorem spinEuler_witt_apply_of_eigen (k : Fin n) {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.spinEuler (S.witt k F) = (c - 1) • S.witt k F := by
  have := LinearMap.congr_fun (S.spinEuler_mul_witt k) F
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, h, map_smul] at this
  rw [this, sub_smul, one_smul]

/-- **[BBDeSESS07b, Proposition 5.1], `∂_z`**: for parts `F_j` of spinor degree `j`,
`∂_z ∑ F_j = 0` iff every `∂_z F_j = 0`. -/
theorem hDirac_sum_eq_zero_iff (F : ℕ → M) (N : ℕ)
    (hF : ∀ j ∈ range N, S.spinEuler (F j) = (j : ℂ) • F j) :
    S.hDirac (∑ j ∈ range N, F j) = 0 ↔ ∀ j ∈ range N, S.hDirac (F j) = 0 := by
  rw [map_sum]
  refine ⟨fun h => eq_zero_of_sum_eigen S.spinEuler _ (fun j : ℕ => (j : ℂ) + 1)
    (fun a _ b _ hab => by exact_mod_cast add_right_cancel hab) _
    (fun j hj => S.spinEuler_hDirac_apply_of_eigen (hF j hj)) h,
    fun h => Finset.sum_eq_zero h⟩

/-- **[BBDeSESS07b, Proposition 5.1], `∂_z†`**: for parts `F_j` of spinor degree `j`,
`∂_z† ∑ F_j = 0` iff every `∂_z† F_j = 0`. -/
theorem hDiracDagger_sum_eq_zero_iff (F : ℕ → M) (N : ℕ)
    (hF : ∀ j ∈ range N, S.spinEuler (F j) = (j : ℂ) • F j) :
    S.hDiracDagger (∑ j ∈ range N, F j) = 0 ↔ ∀ j ∈ range N, S.hDiracDagger (F j) = 0 := by
  rw [map_sum]
  refine ⟨fun h => eq_zero_of_sum_eigen S.spinEuler _ (fun j : ℕ => (j : ℂ) - 1)
    (fun a _ b _ hab => by exact_mod_cast sub_left_inj.mp hab) _
    (fun j hj => S.spinEuler_hDiracDagger_apply_of_eigen (hF j hj)) h,
    fun h => Finset.sum_eq_zero h⟩

private theorem witt_wittDagger_apply (j k : Fin n) (G : M) :
    S.witt j (S.wittDagger k G) = (if j = k then G else 0) - S.wittDagger k (S.witt j G) := by
  have := LinearMap.congr_fun (S.witt_mul_wittDagger_add j k) G
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at this
  rw [eq_sub_iff_add_eq, this]
  split_ifs <;> simp

private theorem wittDagger_witt_apply (j k : Fin n) (G : M) :
    S.wittDagger k (S.witt j G) = (if j = k then G else 0) - S.witt j (S.wittDagger k G) := by
  rw [S.witt_wittDagger_apply]; abel

/-- `𝔣ₖ ∑ⱼ 𝔣ⱼ† Gⱼ = Gₖ` for `Gⱼ` killed by every `𝔣`. -/
theorem witt_sum_wittDagger_apply (k : Fin n) {G : Fin n → M} (hG : ∀ j l, S.witt l (G j) = 0) :
    S.witt k (∑ j, S.wittDagger j (G j)) = G k := by
  simp only [map_sum, S.witt_wittDagger_apply, hG, map_zero, sub_zero]
  simp

/-- `𝔣ₖ† ∑ⱼ 𝔣ⱼ Gⱼ = Gₖ` for `Gⱼ` killed by every `𝔣†`. -/
theorem wittDagger_sum_witt_apply (k : Fin n) {G : Fin n → M}
    (hG : ∀ j l, S.wittDagger l (G j) = 0) :
    S.wittDagger k (∑ j, S.witt j (G j)) = G k := by
  simp only [map_sum, S.wittDagger_witt_apply, hG, map_zero, sub_zero]
  simp [eq_comm]

theorem witt_dz_apply (l j : Fin n) (F : M) : S.witt l (S.dz j F) = S.dz j (S.witt l F) := by
  simpa using LinearMap.congr_fun (S.witt_commute_dz l j) F

private theorem witt_dzc_apply (l j : Fin n) (F : M) : S.witt l (S.dzc j F) = S.dzc j (S.witt l F) := by
  simpa using LinearMap.congr_fun (S.witt_commute_dzc l j) F

private theorem wittDagger_dz_apply (l j : Fin n) (F : M) :
    S.wittDagger l (S.dz j F) = S.dz j (S.wittDagger l F) := by
  simpa using LinearMap.congr_fun (S.wittDagger_commute_dz l j) F

private theorem wittDagger_dzc_apply (l j : Fin n) (F : M) :
    S.wittDagger l (S.dzc j F) = S.dzc j (S.wittDagger l F) := by
  simpa using LinearMap.congr_fun (S.wittDagger_commute_dzc l j) F

private theorem hDirac_apply (F : M) : S.hDirac F = ∑ j, S.wittDagger j (S.dz j F) := by
  simp [hDirac, LinearMap.sum_apply, mul_apply_eq_comp]

private theorem hDiracDagger_apply (F : M) : S.hDiracDagger F = ∑ j, S.witt j (S.dzc j F) := by
  simp [hDiracDagger, LinearMap.sum_apply, mul_apply_eq_comp]

/-- **Spinor degree `0`: `∂_z† F = 0`** for `F` killed by every `𝔣ₖ` (`F = αI`). -/
theorem hDiracDagger_eq_zero_of_vacuum {F : M} (hF : ∀ k, S.witt k F = 0) :
    S.hDiracDagger F = 0 := by
  rw [hDiracDagger_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [witt_dzc_apply, hF, map_zero]

/-- **Spinor degree `0`: `∂_z F = 0` iff every `∂_{zⱼ} F = 0`** for `F` killed by every `𝔣ₖ`: `αI`
is `h`-monogenic iff `α` is antiholomorphic. -/
theorem hDirac_eq_zero_iff_of_vacuum {F : M} (hF : ∀ k, S.witt k F = 0) :
    S.hDirac F = 0 ↔ ∀ j, S.dz j F = 0 := by
  rw [hDirac_apply]
  refine ⟨fun h k => ?_, fun h => Finset.sum_eq_zero fun j _ => by rw [h, map_zero]⟩
  rw [← S.witt_sum_wittDagger_apply k (G := fun j => S.dz j F)
    (fun j l => by rw [witt_dz_apply, hF, map_zero]), h, map_zero]

/-- **Spinor degree `n`: `∂_z F = 0`** for `F` killed by every `𝔣ₖ†` (`F = β 𝔣₁†⋯𝔣ₙ†I`). -/
theorem hDirac_eq_zero_of_top {F : M} (hF : ∀ k, S.wittDagger k F = 0) : S.hDirac F = 0 := by
  rw [hDirac_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [wittDagger_dz_apply, hF, map_zero]

/-- **Spinor degree `n`: `∂_z† F = 0` iff every `∂_{zⱼᶜ} F = 0`** for `F` killed by every `𝔣ₖ†`:
`β 𝔣₁†⋯𝔣ₙ†I` is `h`-monogenic iff `β` is holomorphic. -/
theorem hDiracDagger_eq_zero_iff_of_top {F : M} (hF : ∀ k, S.wittDagger k F = 0) :
    S.hDiracDagger F = 0 ↔ ∀ j, S.dzc j F = 0 := by
  rw [hDiracDagger_apply]
  refine ⟨fun h k => ?_, fun h => Finset.sum_eq_zero fun j _ => by rw [h, map_zero]⟩
  rw [← S.wittDagger_sum_witt_apply k (G := fun j => S.dzc j F)
    (fun j l => by rw [wittDagger_dzc_apply, hF, map_zero]), h, map_zero]

/-- **Spinor degree `1`, the divergence**: `∂_z† ∑ₖ 𝔣ₖ† Gₖ = ∑ₖ ∂_{zₖᶜ} Gₖ` for `Gₖ` killed by
every `𝔣`. -/
theorem hDiracDagger_degree_one {G : Fin n → M} (hG : ∀ j l, S.witt l (G j) = 0) :
    S.hDiracDagger (∑ k, S.wittDagger k (G k)) = ∑ k, S.dzc k (G k) := by
  rw [hDiracDagger_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum (S.dzc j)]
  simp only [← wittDagger_dzc_apply]
  exact S.witt_sum_wittDagger_apply j (G := fun k => S.dzc j (G k))
    (fun k l => by rw [witt_dzc_apply, hG, map_zero])

/-- **Spinor degree `1`, the rotation**: `∂_z ∑ₖ 𝔣ₖ† Gₖ = 0` iff `∂_{zⱼ} Gₖ = ∂_{zₖ} Gⱼ` for all
`j`, `k`, for `Gₖ` killed by every `𝔣`. -/
theorem hDirac_degree_one_eq_zero_iff {G : Fin n → M} (hG : ∀ j l, S.witt l (G j) = 0) :
    S.hDirac (∑ k, S.wittDagger k (G k)) = 0 ↔ ∀ j k, S.dz j (G k) = S.dz k (G j) := by
  set H : Fin n → Fin n → M := fun j k => S.dz j (G k) with hHdef
  have hH : ∀ j k l, S.witt l (H j k) = 0 := fun j k l => by
    simp only [hHdef]; rw [witt_dz_apply, hG, map_zero]
  set Y : Fin n → M := fun j => ∑ k, S.wittDagger k (H j k) with hYdef
  have hX : S.hDirac (∑ k, S.wittDagger k (G k)) = ∑ j, S.wittDagger j (Y j) := by
    rw [hDirac_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hYdef, hHdef, map_sum, wittDagger_dz_apply]
  have hfY : ∀ l j, S.witt l (Y j) = H j l := fun l j =>
    S.witt_sum_wittDagger_apply l (G := H j) (fun k l' => hH j k l')
  have hfX : ∀ l, S.witt l (∑ j, S.wittDagger j (Y j)) = Y l - ∑ j, S.wittDagger j (H j l) := by
    intro l
    rw [map_sum]
    simp only [S.witt_wittDagger_apply, hfY, Finset.sum_sub_distrib]
    simp
  have hkey : ∀ l m, S.witt m (S.witt l (∑ j, S.wittDagger j (Y j))) = H l m - H m l := by
    intro l m
    rw [hfX, map_sub, hfY, S.witt_sum_wittDagger_apply m (G := fun j => H j l)
      (fun k l' => hH k l l')]
  have hdd : ∀ j k (x : M), S.wittDagger k (S.wittDagger j x) = -S.wittDagger j (S.wittDagger k x) :=
    fun j k x => by simpa using LinearMap.congr_fun (S.wittDagger_mul_wittDagger k j) x
  rw [hX]
  constructor
  · intro h j k
    have := hkey j k
    rw [h, map_zero, map_zero] at this
    exact (sub_eq_zero.mp this.symm)
  · intro h
    have hT : ∑ j, S.wittDagger j (Y j) = -∑ j, S.wittDagger j (Y j) := by
      simp only [hYdef, map_sum]
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdd, show H k j = H j k from h k j]
    have h2 : (2 : ℂ) • ∑ j, S.wittDagger j (Y j) = 0 := by
      rw [two_smul]; nth_rewrite 2 [hT]; rw [add_neg_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end DiracWeylSystem

end ClassicalAnalysis

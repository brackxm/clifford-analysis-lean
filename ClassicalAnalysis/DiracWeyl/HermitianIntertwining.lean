/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianDiracWeyl

/-!
# The commutation relations of the Hermitean operators

In a Dirac–Weyl system on `ℝ^{n+n}` over a complex algebra (`HermitianDiracWeyl.lean`), the
Hermitean operators `z`, `z†`, `∂_z`, `∂_z†`, `E_z`, `E_{z†}`, `β`, `|z|²` satisfy the commutation
relations [BDeSS08b, §§4–5] rests on:

* `E_z z = z (E_z + 1)`, `E_z z† = z† E_z`, `∂_z E_z = (E_z + 1) ∂_z`, `∂_z† E_z = E_z ∂_z†` and the
  same for `E_{z†}` with the roles of `z`, `z†` exchanged; `E_z |z|² = |z|² (E_z + 1)`;
* `β z = z (β − 1)`, `β z† = z† (β + 1)`, `β ∂_z = ∂_z (β + 1)`, `β ∂_z† = ∂_z† (β − 1)`;
* `∂_z |z|² = |z|² ∂_z + z†`, `∂_z† |z|² = |z|² ∂_z† + z`, and `|z|²` commuting with `z`, `z†`, `β`;
* `E_z`, `E_{z†}`, `β` mutually commuting.

Together with `z² = (z†)² = ∂_z² = (∂_z†)² = 0` and the twin relations (3.1), (3.3), (3.5), (3.6)
they form a rewriting system that moves `|z|²` left and `∂_z`, `∂_z†` right (`herm_normal`), the
tool for the intertwining relations of [BDeSS08b, §5].

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

set_option linter.unusedSectionVars false

/-! ## The coordinates against `E_z`, `E_{z†}`, `|z|²` -/

theorem hEuler_mul_zCoord (j : Fin n) :
    S.hEuler * S.zCoord j = S.zCoord j * S.hEuler + S.zCoord j := by
  simp only [hEuler, sum_mul, mul_sum, mul_assoc, S.dz_mul_zCoord, mul_add, mul_ite, mul_one,
    mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, S.zCoord_comm, mul_assoc]

theorem hEuler_mul_zcCoord (j : Fin n) : S.hEuler * S.zcCoord j = S.zcCoord j * S.hEuler := by
  simp only [hEuler, sum_mul, mul_sum, mul_assoc, S.dz_mul_zcCoord]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← mul_assoc, S.zCoord_mul_zcCoord]

theorem hEulerDagger_mul_zcCoord (j : Fin n) :
    S.hEulerDagger * S.zcCoord j = S.zcCoord j * S.hEulerDagger + S.zcCoord j := by
  simp only [hEulerDagger, sum_mul, mul_sum, mul_assoc, S.dzc_mul_zcCoord, mul_add, mul_ite,
    mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, S.zcCoord_comm, mul_assoc]

theorem hEulerDagger_mul_zCoord (j : Fin n) :
    S.hEulerDagger * S.zCoord j = S.zCoord j * S.hEulerDagger := by
  simp only [hEulerDagger, sum_mul, mul_sum, mul_assoc, S.dzc_mul_zCoord]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← mul_assoc, S.zCoord_mul_zcCoord]

/-! ### The coordinates against `∂_z`, `∂_z†`, `z` -/

/-- `∂_z zₖ = zₖ ∂_z + 𝔣ₖ†`. -/
theorem hDirac_mul_zCoord (k : Fin n) :
    S.hDirac * S.zCoord k = S.zCoord k * S.hDirac + S.wittDagger k := by
  simp only [hDirac, sum_mul, mul_sum, mul_assoc, S.dz_mul_zCoord, mul_add, mul_ite, mul_one,
    mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, S.wittDagger_commute_zCoord, mul_assoc]

/-- `∂_z z̄ₖ = z̄ₖ ∂_z`. -/
theorem hDirac_mul_zcCoord (k : Fin n) : S.hDirac * S.zcCoord k = S.zcCoord k * S.hDirac := by
  simp only [hDirac, sum_mul, mul_sum, mul_assoc, S.dz_mul_zcCoord]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, S.wittDagger_commute_zcCoord]

/-- `∂_z† z̄ₖ = z̄ₖ ∂_z† + 𝔣ₖ`. -/
theorem hDiracDagger_mul_zcCoord (k : Fin n) :
    S.hDiracDagger * S.zcCoord k = S.zcCoord k * S.hDiracDagger + S.witt k := by
  simp only [hDiracDagger, sum_mul, mul_sum, mul_assoc, S.dzc_mul_zcCoord, mul_add, mul_ite,
    mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, S.witt_commute_zcCoord, mul_assoc]

/-- `∂_z† zₖ = zₖ ∂_z†`. -/
theorem hDiracDagger_mul_zCoord (k : Fin n) :
    S.hDiracDagger * S.zCoord k = S.zCoord k * S.hDiracDagger := by
  simp only [hDiracDagger, sum_mul, mul_sum, mul_assoc, S.dzc_mul_zCoord]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, S.witt_commute_zCoord]

/-- `z zₖ = zₖ z`. -/
theorem hz_mul_zCoord (k : Fin n) : S.hz * S.zCoord k = S.zCoord k * S.hz := by
  simp only [hz, sum_mul, mul_sum, mul_assoc, S.zCoord_comm _ k]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, S.witt_commute_zCoord]

/-- `z z̄ₖ = z̄ₖ z`. -/
theorem hz_mul_zcCoord (k : Fin n) : S.hz * S.zcCoord k = S.zcCoord k * S.hz := by
  simp only [hz, sum_mul, mul_sum, mul_assoc, S.zCoord_mul_zcCoord]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, S.witt_commute_zcCoord]

private theorem dz_mul_hEuler (j : Fin n) : S.dz j * S.hEuler = S.hEuler * S.dz j + S.dz j := by
  simp only [hEuler, sum_mul, mul_sum, ← mul_assoc, S.dz_mul_zCoord, add_mul, ite_mul, one_mul,
    zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.dz_comm, ← mul_assoc]

private theorem dzc_mul_hEuler (j : Fin n) : S.dzc j * S.hEuler = S.hEuler * S.dzc j := by
  simp only [hEuler, sum_mul, mul_sum, ← mul_assoc, S.dzc_mul_zCoord]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, mul_assoc, (S.dz_mul_dzc k j).symm]

private theorem dzc_mul_hEulerDagger (j : Fin n) :
    S.dzc j * S.hEulerDagger = S.hEulerDagger * S.dzc j + S.dzc j := by
  simp only [hEulerDagger, sum_mul, mul_sum, ← mul_assoc, S.dzc_mul_zcCoord, add_mul, ite_mul,
    one_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.dzc_comm, ← mul_assoc]

private theorem dz_mul_hEulerDagger (j : Fin n) : S.dz j * S.hEulerDagger = S.hEulerDagger * S.dz j := by
  simp only [hEulerDagger, sum_mul, mul_sum, ← mul_assoc, S.dz_mul_zcCoord]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, mul_assoc, S.dz_mul_dzc]

private theorem dz_mul_hNormSq (j : Fin n) : S.dz j * S.hNormSq = S.hNormSq * S.dz j + S.zcCoord j := by
  simp only [hNormSq, sum_mul, mul_sum, ← mul_assoc, S.dz_mul_zCoord, add_mul, ite_mul, one_mul,
    zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.dz_mul_zcCoord, ← mul_assoc]

theorem dzc_mul_hNormSq (j : Fin n) : S.dzc j * S.hNormSq = S.hNormSq * S.dzc j + S.zCoord j := by
  simp only [hNormSq, mul_sum, ← mul_assoc, S.dzc_mul_zCoord]
  simp only [mul_assoc, S.dzc_mul_zcCoord, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true, sum_mul]

private theorem hNormSq_commute_zCoord (j : Fin n) : S.hNormSq * S.zCoord j = S.zCoord j * S.hNormSq := by
  simp only [hNormSq, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← S.zCoord_mul_zcCoord j k, ← mul_assoc, S.zCoord_comm k j, mul_assoc]

private theorem hNormSq_commute_zcCoord (j : Fin n) :
    S.hNormSq * S.zcCoord j = S.zcCoord j * S.hNormSq := by
  simp only [hNormSq, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.zcCoord_comm k j, ← mul_assoc, S.zCoord_mul_zcCoord k j, mul_assoc]

/-! ## Elements commuting with the coordinates and the derivatives -/

/-- An element commuting with every `Gₐ`, as the `Xᵢ` and `Dᵢ` do. -/
def CommG (a : R) : Prop := ∀ i, S.G i * a = a * S.G i

omit [Algebra ℂ R] in
theorem commG_X (i) : S.CommG (S.X i) := fun j => S.G_X j i
omit [Algebra ℂ R] in
theorem commG_D (i) : S.CommG (S.D i) := fun j => S.G_D j i

omit [Algebra ℂ R] in
private theorem commG_mul {a b : R} (ha : S.CommG a) (hb : S.CommG b) : S.CommG (a * b) :=
  fun i => by rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]

omit [Algebra ℂ R] in
private theorem commG_add {a b : R} (ha : S.CommG a) (hb : S.CommG b) : S.CommG (a + b) :=
  fun i => by rw [mul_add, add_mul, ha, hb]

omit [Algebra ℂ R] in
private theorem commG_sub {a b : R} (ha : S.CommG a) (hb : S.CommG b) : S.CommG (a - b) :=
  fun i => by rw [mul_sub, sub_mul, ha, hb]

private theorem commG_smul (c : ℂ) {a : R} (ha : S.CommG a) : S.CommG (c • a) :=
  fun i => by rw [mul_smul_comm, smul_mul_assoc, ha]

omit [Algebra ℂ R] in
private theorem commG_sum {ι : Type*} (s : Finset ι) {a : ι → R} (ha : ∀ k, S.CommG (a k)) :
    S.CommG (∑ k ∈ s, a k) :=
  fun i => by rw [mul_sum, sum_mul]; exact sum_congr rfl fun k _ => ha k i

theorem commG_zCoord (j : Fin n) : S.CommG (S.zCoord j) :=
  S.commG_add (S.commG_X _) (S.commG_smul _ (S.commG_X _))
theorem commG_zcCoord (j : Fin n) : S.CommG (S.zcCoord j) :=
  S.commG_sub (S.commG_X _) (S.commG_smul _ (S.commG_X _))
private theorem commG_dz (j : Fin n) : S.CommG (S.dz j) :=
  S.commG_smul _ (S.commG_sub (S.commG_D _) (S.commG_smul _ (S.commG_D _)))
private theorem commG_dzc (j : Fin n) : S.CommG (S.dzc j) :=
  S.commG_smul _ (S.commG_add (S.commG_D _) (S.commG_smul _ (S.commG_D _)))
private theorem commG_hEuler : S.CommG S.hEuler :=
  S.commG_sum _ fun j => S.commG_mul (S.commG_zCoord j) (S.commG_dz j)
theorem commG_hEulerDagger : S.CommG S.hEulerDagger :=
  S.commG_sum _ fun j => S.commG_mul (S.commG_zcCoord j) (S.commG_dzc j)
private theorem commG_hNormSq : S.CommG S.hNormSq :=
  S.commG_sum _ fun j => S.commG_mul (S.commG_zCoord j) (S.commG_zcCoord j)

private theorem commG_vecG {a : R} (ha : S.CommG a) (u : Fin (n + n) → ℂ) :
    S.vecG u * a = a * S.vecG u := by
  have ha' : ∀ i, S.G i * a = a * S.G i := ha
  simp only [vecG, CliffordGens.vecG, gens, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ha']

private theorem commG_witt {a : R} (ha : S.CommG a) (j : Fin n) : S.witt j * a = a * S.witt j :=
  S.commG_vecG ha _

theorem commG_wittDagger {a : R} (ha : S.CommG a) (j : Fin n) :
    S.wittDagger j * a = a * S.wittDagger j :=
  S.commG_vecG ha _

/-! ## `E_z`, `E_{z†}`, `|z|²` against the Hermitean vectors and Dirac operators -/

omit [Algebra ℂ R] in
/-- `a (∑ cⱼ pⱼ) = (∑ cⱼ pⱼ) a + ∑ cⱼ qⱼ` when `a cⱼ = cⱼ a` and `a pⱼ = pⱼ a + qⱼ`. -/
private theorem mul_sum_mul_of_comm {ι : Type*} [Fintype ι] (a : R) (c p q : ι → R)
    (hc : ∀ j, a * c j = c j * a) (hp : ∀ j, a * p j = p j * a + q j) :
    a * ∑ j, c j * p j = (∑ j, c j * p j) * a + ∑ j, c j * q j := by
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, hc, mul_assoc, hp, mul_add, mul_assoc]

omit [Algebra ℂ R] in
/-- `(∑ cⱼ pⱼ) a = a (∑ cⱼ pⱼ) + ∑ cⱼ qⱼ` when `cⱼ a = a cⱼ` and `pⱼ a = a pⱼ + qⱼ`. -/
private theorem sum_mul_mul_of_comm {ι : Type*} [Fintype ι] (a : R) (c p q : ι → R)
    (hc : ∀ j, c j * a = a * c j) (hp : ∀ j, p j * a = a * p j + q j) :
    (∑ j, c j * p j) * a = a * (∑ j, c j * p j) + ∑ j, c j * q j := by
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, hp, mul_add, ← mul_assoc, hc, mul_assoc]

theorem hEuler_mul_hz : S.hEuler * S.hz = S.hz * S.hEuler + S.hz := by
  have := mul_sum_mul_of_comm S.hEuler S.witt S.zCoord S.zCoord
    (fun j => (S.commG_witt S.commG_hEuler j).symm) S.hEuler_mul_zCoord
  exact this

theorem hEuler_mul_hzDagger : S.hEuler * S.hzDagger = S.hzDagger * S.hEuler := by
  have := mul_sum_mul_of_comm S.hEuler S.wittDagger S.zcCoord (fun _ => 0)
    (fun j => (S.commG_wittDagger S.commG_hEuler j).symm) (fun j => by rw [add_zero]; exact S.hEuler_mul_zcCoord j)
  simpa [hz, hzDagger, hDirac, hDiracDagger] using this

theorem hEulerDagger_mul_hzDagger : S.hEulerDagger * S.hzDagger = S.hzDagger * S.hEulerDagger + S.hzDagger :=
  mul_sum_mul_of_comm S.hEulerDagger S.wittDagger S.zcCoord S.zcCoord
    (fun j => (S.commG_wittDagger S.commG_hEulerDagger j).symm) S.hEulerDagger_mul_zcCoord

theorem hEulerDagger_mul_hz : S.hEulerDagger * S.hz = S.hz * S.hEulerDagger := by
  have := mul_sum_mul_of_comm S.hEulerDagger S.witt S.zCoord (fun _ => 0)
    (fun j => (S.commG_witt S.commG_hEulerDagger j).symm) (fun j => by rw [add_zero]; exact S.hEulerDagger_mul_zCoord j)
  simpa [hz, hzDagger, hDirac, hDiracDagger] using this

theorem hDirac_mul_hEuler : S.hDirac * S.hEuler = S.hEuler * S.hDirac + S.hDirac :=
  sum_mul_mul_of_comm S.hEuler S.wittDagger S.dz S.dz
    (fun j => S.commG_wittDagger S.commG_hEuler j) S.dz_mul_hEuler

theorem hDirac_mul_hEulerDagger : S.hDirac * S.hEulerDagger = S.hEulerDagger * S.hDirac := by
  have := sum_mul_mul_of_comm S.hEulerDagger S.wittDagger S.dz (fun _ => 0)
    (fun j => S.commG_wittDagger S.commG_hEulerDagger j) (fun j => by rw [add_zero]; exact S.dz_mul_hEulerDagger j)
  simpa [hz, hzDagger, hDirac, hDiracDagger] using this

theorem hDiracDagger_mul_hEulerDagger :
    S.hDiracDagger * S.hEulerDagger = S.hEulerDagger * S.hDiracDagger + S.hDiracDagger :=
  sum_mul_mul_of_comm S.hEulerDagger S.witt S.dzc S.dzc
    (fun j => S.commG_witt S.commG_hEulerDagger j) S.dzc_mul_hEulerDagger

theorem hDiracDagger_mul_hEuler : S.hDiracDagger * S.hEuler = S.hEuler * S.hDiracDagger := by
  have := sum_mul_mul_of_comm S.hEuler S.witt S.dzc (fun _ => 0)
    (fun j => S.commG_witt S.commG_hEuler j) (fun j => by rw [add_zero]; exact S.dzc_mul_hEuler j)
  simpa [hz, hzDagger, hDirac, hDiracDagger] using this

theorem hDirac_mul_hNormSq : S.hDirac * S.hNormSq = S.hNormSq * S.hDirac + S.hzDagger :=
  sum_mul_mul_of_comm S.hNormSq S.wittDagger S.dz S.zcCoord
    (fun j => S.commG_wittDagger S.commG_hNormSq j) S.dz_mul_hNormSq

theorem hDiracDagger_mul_hNormSq : S.hDiracDagger * S.hNormSq = S.hNormSq * S.hDiracDagger + S.hz :=
  sum_mul_mul_of_comm S.hNormSq S.witt S.dzc S.zCoord
    (fun j => S.commG_witt S.commG_hNormSq j) S.dzc_mul_hNormSq

theorem hz_mul_hNormSq : S.hz * S.hNormSq = S.hNormSq * S.hz := by
  have := sum_mul_mul_of_comm S.hNormSq S.witt S.zCoord (fun _ => 0)
    (fun j => S.commG_witt S.commG_hNormSq j) (fun j => by rw [add_zero]; exact (S.hNormSq_commute_zCoord j).symm)
  simpa [hz, hzDagger, hDirac, hDiracDagger] using this

theorem hzDagger_mul_hNormSq : S.hzDagger * S.hNormSq = S.hNormSq * S.hzDagger := by
  have := sum_mul_mul_of_comm S.hNormSq S.wittDagger S.zcCoord (fun _ => 0)
    (fun j => S.commG_wittDagger S.commG_hNormSq j)
    (fun j => by rw [add_zero]; exact (S.hNormSq_commute_zcCoord j).symm)
  simpa [hz, hzDagger, hDirac, hDiracDagger] using this

theorem hEuler_mul_hNormSq : S.hEuler * S.hNormSq = S.hNormSq * S.hEuler + S.hNormSq := by
  simp only [hNormSq, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, S.hEuler_mul_zCoord, add_mul, mul_assoc, S.hEuler_mul_zcCoord, ← mul_assoc]

theorem hEulerDagger_mul_hNormSq :
    S.hEulerDagger * S.hNormSq = S.hNormSq * S.hEulerDagger + S.hNormSq := by
  simp only [hNormSq, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, S.hEulerDagger_mul_zCoord, mul_assoc, S.hEulerDagger_mul_zcCoord, mul_add,
    ← mul_assoc]

private theorem hEuler_mul_hEulerDagger : S.hEuler * S.hEulerDagger = S.hEulerDagger * S.hEuler := by
  simp only [hEulerDagger, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, S.hEuler_mul_zcCoord, mul_assoc, ← sub_eq_zero]
  rw [show S.hEuler * S.dzc j = S.dzc j * S.hEuler from (S.dzc_mul_hEuler j).symm, mul_assoc]
  simp

/-! ## `β` against the Witt basis -/

theorem witt_mul_witt (j k : Fin n) : S.witt j * S.witt k = -(S.witt k * S.witt j) :=
  S.gens.witt_mul_witt j k

theorem wittDagger_mul_wittDagger (j k : Fin n) :
    S.wittDagger j * S.wittDagger k = -(S.wittDagger k * S.wittDagger j) :=
  S.gens.wittDagger_mul_wittDagger j k

theorem wittDagger_mul_witt (j k : Fin n) :
    S.wittDagger k * S.witt j = (if j = k then 1 else 0) - S.witt j * S.wittDagger k :=
  S.gens.wittDagger_mul_witt j k

private theorem witt_mul_wittDagger (j k : Fin n) :
    S.witt k * S.wittDagger j = (if k = j then 1 else 0) - S.wittDagger j * S.witt k := by
  rw [← S.witt_mul_wittDagger_add k j]; abel

theorem witt_mul_self (j : Fin n) : S.witt j * S.witt j = 0 := S.gens.witt_mul_self j

theorem wittDagger_mul_self (j : Fin n) : S.wittDagger j * S.wittDagger j = 0 :=
  S.gens.wittDagger_mul_self j

/-- **`β 𝔣ⱼ = 𝔣ⱼ (β − 1)`**. -/
theorem spinEuler_mul_witt (j : Fin n) :
    S.spinEuler * S.witt j = S.witt j * S.spinEuler - S.witt j := by
  have h : ∀ k, S.wittDagger k * S.witt k * S.witt j =
      S.witt j * (S.wittDagger k * S.witt k) - if j = k then S.witt k else 0 := by
    intro k
    rw [mul_assoc, S.witt_mul_witt k j, mul_neg, ← mul_assoc, S.wittDagger_mul_witt, sub_mul]
    split_ifs <;> simp only [one_mul, zero_mul, mul_assoc] <;> abel
  simp only [spinEuler, sum_mul, mul_sum, h, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]

/-- **`β 𝔣ⱼ† = 𝔣ⱼ† (β + 1)`**. -/
theorem spinEuler_mul_wittDagger (j : Fin n) :
    S.spinEuler * S.wittDagger j = S.wittDagger j * S.spinEuler + S.wittDagger j := by
  have h : ∀ k, S.wittDagger k * S.witt k * S.wittDagger j =
      S.wittDagger j * (S.wittDagger k * S.witt k) + if k = j then S.wittDagger k else 0 := by
    intro k
    rw [mul_assoc, S.witt_mul_wittDagger j k, mul_sub, ← mul_assoc, S.wittDagger_mul_wittDagger k j]
    split_ifs <;> simp only [mul_one, mul_zero, neg_mul, mul_assoc] <;> abel
  simp only [spinEuler, sum_mul, mul_sum, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem spinEuler_commute {a : R} (ha : S.CommG a) : S.spinEuler * a = a * S.spinEuler := by
  simp only [spinEuler, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, S.commG_witt ha, ← mul_assoc, S.commG_wittDagger ha, mul_assoc]

omit [Algebra ℂ R] in
/-- `a (∑ cⱼ pⱼ) = (∑ cⱼ pⱼ) a + ∑ dⱼ pⱼ` when `a cⱼ = cⱼ a + dⱼ` and `a pⱼ = pⱼ a`. -/
private theorem mul_sum_mul_of_comm' {ι : Type*} [Fintype ι] (a : R) (c p d : ι → R)
    (hc : ∀ j, a * c j = c j * a + d j) (hp : ∀ j, a * p j = p j * a) :
    a * ∑ j, c j * p j = (∑ j, c j * p j) * a + ∑ j, d j * p j := by
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, hc, add_mul, mul_assoc, hp, mul_assoc]

theorem spinEuler_mul_hz : S.spinEuler * S.hz = S.hz * S.spinEuler - S.hz := by
  have := mul_sum_mul_of_comm' S.spinEuler S.witt S.zCoord (fun j => -S.witt j)
    (fun j => by rw [S.spinEuler_mul_witt, sub_eq_add_neg])
    (fun j => S.spinEuler_commute (S.commG_zCoord j))
  simp only [neg_mul, sum_neg_distrib, ← sub_eq_add_neg] at this
  exact this

theorem spinEuler_mul_hzDagger : S.spinEuler * S.hzDagger = S.hzDagger * S.spinEuler + S.hzDagger :=
  mul_sum_mul_of_comm' S.spinEuler S.wittDagger S.zcCoord S.wittDagger
    S.spinEuler_mul_wittDagger (fun j => S.spinEuler_commute (S.commG_zcCoord j))

theorem spinEuler_mul_hDirac : S.spinEuler * S.hDirac = S.hDirac * S.spinEuler + S.hDirac :=
  mul_sum_mul_of_comm' S.spinEuler S.wittDagger S.dz S.wittDagger
    S.spinEuler_mul_wittDagger (fun j => S.spinEuler_commute (S.commG_dz j))

theorem spinEuler_mul_hDiracDagger :
    S.spinEuler * S.hDiracDagger = S.hDiracDagger * S.spinEuler - S.hDiracDagger := by
  have := mul_sum_mul_of_comm' S.spinEuler S.witt S.dzc (fun j => -S.witt j)
    (fun j => by rw [S.spinEuler_mul_witt, sub_eq_add_neg])
    (fun j => S.spinEuler_commute (S.commG_dzc j))
  simp only [neg_mul, sum_neg_distrib, ← sub_eq_add_neg] at this
  exact this

/-! ## The rewriting system -/

/-- The Hermitean wedge `z ∧ z† = ½(z z† − z† z)`. -/
def hWedge : R := (1 / 2 : ℂ) • (S.hz * S.hzDagger - S.hzDagger * S.hz)

/-- **`Γ_z = 2 z ∂_z − E_z`**. -/
theorem hGamma_eq : S.hGamma = (2 : ℂ) • (S.hz * S.hDirac) - S.hEuler := by
  rw [S.two_hz_mul_hDirac]; abel

/-- **`Γ_{z†} = 2 z† ∂_z† − E_{z†}`**. -/
theorem hGammaDagger_eq : S.hGammaDagger = (2 : ℂ) • (S.hzDagger * S.hDiracDagger) - S.hEulerDagger := by
  rw [S.two_hzDagger_mul_hDiracDagger]; abel

theorem nf_hz_hNormSq : S.hz * S.hNormSq = S.hNormSq * S.hz :=
  S.hz_mul_hNormSq

theorem nf_hz_hNormSq' (Y : R) : S.hz * (S.hNormSq * Y) = (S.hNormSq * S.hz) * Y := by
  rw [← mul_assoc, S.nf_hz_hNormSq]

theorem nf_hzDagger_hNormSq : S.hzDagger * S.hNormSq = S.hNormSq * S.hzDagger :=
  S.hzDagger_mul_hNormSq

theorem nf_hzDagger_hNormSq' (Y : R) : S.hzDagger * (S.hNormSq * Y) = (S.hNormSq * S.hzDagger) * Y := by
  rw [← mul_assoc, S.nf_hzDagger_hNormSq]

theorem nf_hzDagger_hz : S.hzDagger * S.hz = S.hNormSq - S.hz * S.hzDagger :=
  by rw [← S.hz_mul_hzDagger_add]; abel

theorem nf_hzDagger_hz' (Y : R) : S.hzDagger * (S.hz * Y) = (S.hNormSq - S.hz * S.hzDagger) * Y := by
  rw [← mul_assoc, S.nf_hzDagger_hz]

theorem nf_hEuler_hNormSq : S.hEuler * S.hNormSq = S.hNormSq * S.hEuler + S.hNormSq :=
  S.hEuler_mul_hNormSq

theorem nf_hEuler_hNormSq' (Y : R) : S.hEuler * (S.hNormSq * Y) = (S.hNormSq * S.hEuler + S.hNormSq) * Y := by
  rw [← mul_assoc, S.nf_hEuler_hNormSq]

theorem nf_hEuler_hz : S.hEuler * S.hz = S.hz * S.hEuler + S.hz :=
  S.hEuler_mul_hz

theorem nf_hEuler_hz' (Y : R) : S.hEuler * (S.hz * Y) = (S.hz * S.hEuler + S.hz) * Y := by
  rw [← mul_assoc, S.nf_hEuler_hz]

theorem nf_hEuler_hzDagger : S.hEuler * S.hzDagger = S.hzDagger * S.hEuler :=
  S.hEuler_mul_hzDagger

theorem nf_hEuler_hzDagger' (Y : R) : S.hEuler * (S.hzDagger * Y) = (S.hzDagger * S.hEuler) * Y := by
  rw [← mul_assoc, S.nf_hEuler_hzDagger]

theorem nf_hEulerDagger_hNormSq : S.hEulerDagger * S.hNormSq = S.hNormSq * S.hEulerDagger + S.hNormSq :=
  S.hEulerDagger_mul_hNormSq

theorem nf_hEulerDagger_hNormSq' (Y : R) : S.hEulerDagger * (S.hNormSq * Y) = (S.hNormSq * S.hEulerDagger + S.hNormSq) * Y := by
  rw [← mul_assoc, S.nf_hEulerDagger_hNormSq]

theorem nf_hEulerDagger_hz : S.hEulerDagger * S.hz = S.hz * S.hEulerDagger :=
  S.hEulerDagger_mul_hz

theorem nf_hEulerDagger_hz' (Y : R) : S.hEulerDagger * (S.hz * Y) = (S.hz * S.hEulerDagger) * Y := by
  rw [← mul_assoc, S.nf_hEulerDagger_hz]

theorem nf_hEulerDagger_hzDagger : S.hEulerDagger * S.hzDagger = S.hzDagger * S.hEulerDagger + S.hzDagger :=
  S.hEulerDagger_mul_hzDagger

theorem nf_hEulerDagger_hzDagger' (Y : R) : S.hEulerDagger * (S.hzDagger * Y) = (S.hzDagger * S.hEulerDagger + S.hzDagger) * Y := by
  rw [← mul_assoc, S.nf_hEulerDagger_hzDagger]

theorem nf_hEulerDagger_hEuler : S.hEulerDagger * S.hEuler = S.hEuler * S.hEulerDagger :=
  S.hEuler_mul_hEulerDagger.symm

theorem nf_hEulerDagger_hEuler' (Y : R) : S.hEulerDagger * (S.hEuler * Y) = (S.hEuler * S.hEulerDagger) * Y := by
  rw [← mul_assoc, S.nf_hEulerDagger_hEuler]

theorem nf_spinEuler_hNormSq : S.spinEuler * S.hNormSq = S.hNormSq * S.spinEuler :=
  S.spinEuler_commute S.commG_hNormSq

theorem nf_spinEuler_hNormSq' (Y : R) : S.spinEuler * (S.hNormSq * Y) = (S.hNormSq * S.spinEuler) * Y := by
  rw [← mul_assoc, S.nf_spinEuler_hNormSq]

theorem nf_spinEuler_hz : S.spinEuler * S.hz = S.hz * S.spinEuler - S.hz :=
  S.spinEuler_mul_hz

theorem nf_spinEuler_hz' (Y : R) : S.spinEuler * (S.hz * Y) = (S.hz * S.spinEuler - S.hz) * Y := by
  rw [← mul_assoc, S.nf_spinEuler_hz]

theorem nf_spinEuler_hzDagger : S.spinEuler * S.hzDagger = S.hzDagger * S.spinEuler + S.hzDagger :=
  S.spinEuler_mul_hzDagger

theorem nf_spinEuler_hzDagger' (Y : R) : S.spinEuler * (S.hzDagger * Y) = (S.hzDagger * S.spinEuler + S.hzDagger) * Y := by
  rw [← mul_assoc, S.nf_spinEuler_hzDagger]

theorem nf_spinEuler_hEuler : S.spinEuler * S.hEuler = S.hEuler * S.spinEuler :=
  S.spinEuler_commute S.commG_hEuler

theorem nf_spinEuler_hEuler' (Y : R) : S.spinEuler * (S.hEuler * Y) = (S.hEuler * S.spinEuler) * Y := by
  rw [← mul_assoc, S.nf_spinEuler_hEuler]

theorem nf_spinEuler_hEulerDagger : S.spinEuler * S.hEulerDagger = S.hEulerDagger * S.spinEuler :=
  S.spinEuler_commute S.commG_hEulerDagger

theorem nf_spinEuler_hEulerDagger' (Y : R) : S.spinEuler * (S.hEulerDagger * Y) = (S.hEulerDagger * S.spinEuler) * Y := by
  rw [← mul_assoc, S.nf_spinEuler_hEulerDagger]

theorem nf_hDirac_hNormSq : S.hDirac * S.hNormSq = S.hNormSq * S.hDirac + S.hzDagger :=
  S.hDirac_mul_hNormSq

theorem nf_hDirac_hNormSq' (Y : R) : S.hDirac * (S.hNormSq * Y) = (S.hNormSq * S.hDirac + S.hzDagger) * Y := by
  rw [← mul_assoc, S.nf_hDirac_hNormSq]

theorem nf_hDirac_hz : S.hDirac * S.hz = -(S.hz * S.hDirac) + S.spinEuler + S.hEuler :=
  by rw [add_assoc, ← S.hz_mul_hDirac_add]; abel

theorem nf_hDirac_hz' (Y : R) : S.hDirac * (S.hz * Y) = (-(S.hz * S.hDirac) + S.spinEuler + S.hEuler) * Y := by
  rw [← mul_assoc, S.nf_hDirac_hz]

theorem nf_hDirac_hzDagger : S.hDirac * S.hzDagger = -(S.hzDagger * S.hDirac) :=
  by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, S.hzDagger_mul_hDirac_add]

theorem nf_hDirac_hzDagger' (Y : R) : S.hDirac * (S.hzDagger * Y) = (-(S.hzDagger * S.hDirac)) * Y := by
  rw [← mul_assoc, S.nf_hDirac_hzDagger]

theorem nf_hDirac_hEuler : S.hDirac * S.hEuler = S.hEuler * S.hDirac + S.hDirac :=
  S.hDirac_mul_hEuler

theorem nf_hDirac_hEuler' (Y : R) : S.hDirac * (S.hEuler * Y) = (S.hEuler * S.hDirac + S.hDirac) * Y := by
  rw [← mul_assoc, S.nf_hDirac_hEuler]

theorem nf_hDirac_hEulerDagger : S.hDirac * S.hEulerDagger = S.hEulerDagger * S.hDirac :=
  S.hDirac_mul_hEulerDagger

theorem nf_hDirac_hEulerDagger' (Y : R) : S.hDirac * (S.hEulerDagger * Y) = (S.hEulerDagger * S.hDirac) * Y := by
  rw [← mul_assoc, S.nf_hDirac_hEulerDagger]

theorem nf_hDirac_spinEuler : S.hDirac * S.spinEuler = S.spinEuler * S.hDirac - S.hDirac :=
  by rw [S.spinEuler_mul_hDirac]; abel

theorem nf_hDirac_spinEuler' (Y : R) : S.hDirac * (S.spinEuler * Y) = (S.spinEuler * S.hDirac - S.hDirac) * Y := by
  rw [← mul_assoc, S.nf_hDirac_spinEuler]

theorem nf_hDiracDagger_hNormSq : S.hDiracDagger * S.hNormSq = S.hNormSq * S.hDiracDagger + S.hz :=
  S.hDiracDagger_mul_hNormSq

theorem nf_hDiracDagger_hNormSq' (Y : R) : S.hDiracDagger * (S.hNormSq * Y) = (S.hNormSq * S.hDiracDagger + S.hz) * Y := by
  rw [← mul_assoc, S.nf_hDiracDagger_hNormSq]

theorem nf_hDiracDagger_hz : S.hDiracDagger * S.hz = -(S.hz * S.hDiracDagger) :=
  by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, S.hz_mul_hDiracDagger_add]

theorem nf_hDiracDagger_hz' (Y : R) : S.hDiracDagger * (S.hz * Y) = (-(S.hz * S.hDiracDagger)) * Y := by
  rw [← mul_assoc, S.nf_hDiracDagger_hz]

theorem nf_hDiracDagger_hzDagger : S.hDiracDagger * S.hzDagger = -(S.hzDagger * S.hDiracDagger) + (n : ℂ) • (1 : R) - S.spinEuler + S.hEulerDagger :=
  by
    rw [← natCast_eq_smul_one R]
    calc _ = (S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger) -
          S.hzDagger * S.hDiracDagger := by abel
      _ = _ := by rw [S.hzDagger_mul_hDiracDagger_add]; abel

theorem nf_hDiracDagger_hzDagger' (Y : R) : S.hDiracDagger * (S.hzDagger * Y) = (-(S.hzDagger * S.hDiracDagger) + (n : ℂ) • (1 : R) - S.spinEuler + S.hEulerDagger) * Y := by
  rw [← mul_assoc, S.nf_hDiracDagger_hzDagger]

theorem nf_hDiracDagger_hEuler : S.hDiracDagger * S.hEuler = S.hEuler * S.hDiracDagger :=
  S.hDiracDagger_mul_hEuler

theorem nf_hDiracDagger_hEuler' (Y : R) : S.hDiracDagger * (S.hEuler * Y) = (S.hEuler * S.hDiracDagger) * Y := by
  rw [← mul_assoc, S.nf_hDiracDagger_hEuler]

theorem nf_hDiracDagger_hEulerDagger : S.hDiracDagger * S.hEulerDagger = S.hEulerDagger * S.hDiracDagger + S.hDiracDagger :=
  S.hDiracDagger_mul_hEulerDagger

theorem nf_hDiracDagger_hEulerDagger' (Y : R) : S.hDiracDagger * (S.hEulerDagger * Y) = (S.hEulerDagger * S.hDiracDagger + S.hDiracDagger) * Y := by
  rw [← mul_assoc, S.nf_hDiracDagger_hEulerDagger]

theorem nf_hDiracDagger_spinEuler : S.hDiracDagger * S.spinEuler = S.spinEuler * S.hDiracDagger + S.hDiracDagger :=
  by rw [S.spinEuler_mul_hDiracDagger]; abel

theorem nf_hDiracDagger_spinEuler' (Y : R) : S.hDiracDagger * (S.spinEuler * Y) = (S.spinEuler * S.hDiracDagger + S.hDiracDagger) * Y := by
  rw [← mul_assoc, S.nf_hDiracDagger_spinEuler]

theorem nf_hz_hz : S.hz * S.hz = 0 :=
  S.hz_mul_hz

theorem nf_hz_hz' (Y : R) : S.hz * (S.hz * Y) = (0) * Y := by
  rw [← mul_assoc, S.nf_hz_hz]

theorem nf_hzDagger_hzDagger : S.hzDagger * S.hzDagger = 0 :=
  S.hzDagger_mul_hzDagger

theorem nf_hzDagger_hzDagger' (Y : R) : S.hzDagger * (S.hzDagger * Y) = (0) * Y := by
  rw [← mul_assoc, S.nf_hzDagger_hzDagger]

theorem nf_hDirac_hDirac : S.hDirac * S.hDirac = 0 :=
  S.hDirac_mul_hDirac

theorem nf_hDirac_hDirac' (Y : R) : S.hDirac * (S.hDirac * Y) = (0) * Y := by
  rw [← mul_assoc, S.nf_hDirac_hDirac]

theorem nf_hDiracDagger_hDiracDagger : S.hDiracDagger * S.hDiracDagger = 0 :=
  S.hDiracDagger_mul_hDiracDagger

theorem nf_hDiracDagger_hDiracDagger' (Y : R) : S.hDiracDagger * (S.hDiracDagger * Y) = (0) * Y := by
  rw [← mul_assoc, S.nf_hDiracDagger_hDiracDagger]

/-- Normal-orders an expression in `|z|², z, z†, E_z, E_{z†}, β, ∂_z, ∂_z†`. -/
macro (name := hermNf) "herm_nf" : tactic =>
  `(tactic| (simp only [ClassicalAnalysis.DiracWeylSystem.hGamma_eq,
    ClassicalAnalysis.DiracWeylSystem.hGammaDagger_eq, ClassicalAnalysis.DiracWeylSystem.hWedge,
    ← nsmul_one, mul_add, add_mul, mul_sub, sub_mul, mul_neg,
    neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, one_mul, mul_one, mul_zero, zero_mul,
    smul_add, smul_sub, smul_neg, smul_smul, smul_zero, neg_neg, ClassicalAnalysis.DiracWeylSystem.nf_hz_hNormSq, ClassicalAnalysis.DiracWeylSystem.nf_hz_hNormSq', ClassicalAnalysis.DiracWeylSystem.nf_hzDagger_hNormSq, ClassicalAnalysis.DiracWeylSystem.nf_hzDagger_hNormSq', ClassicalAnalysis.DiracWeylSystem.nf_hzDagger_hz, ClassicalAnalysis.DiracWeylSystem.nf_hzDagger_hz', ClassicalAnalysis.DiracWeylSystem.nf_hEuler_hNormSq, ClassicalAnalysis.DiracWeylSystem.nf_hEuler_hNormSq', ClassicalAnalysis.DiracWeylSystem.nf_hEuler_hz, ClassicalAnalysis.DiracWeylSystem.nf_hEuler_hz', ClassicalAnalysis.DiracWeylSystem.nf_hEuler_hzDagger, ClassicalAnalysis.DiracWeylSystem.nf_hEuler_hzDagger', ClassicalAnalysis.DiracWeylSystem.nf_hEulerDagger_hNormSq, ClassicalAnalysis.DiracWeylSystem.nf_hEulerDagger_hNormSq', ClassicalAnalysis.DiracWeylSystem.nf_hEulerDagger_hz, ClassicalAnalysis.DiracWeylSystem.nf_hEulerDagger_hz', ClassicalAnalysis.DiracWeylSystem.nf_hEulerDagger_hzDagger, ClassicalAnalysis.DiracWeylSystem.nf_hEulerDagger_hzDagger', ClassicalAnalysis.DiracWeylSystem.nf_hEulerDagger_hEuler, ClassicalAnalysis.DiracWeylSystem.nf_hEulerDagger_hEuler', ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hNormSq, ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hNormSq', ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hz, ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hz', ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hzDagger, ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hzDagger', ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hEuler, ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hEuler', ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hEulerDagger, ClassicalAnalysis.DiracWeylSystem.nf_spinEuler_hEulerDagger', ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hNormSq, ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hNormSq', ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hz, ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hz', ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hzDagger, ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hzDagger', ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hEuler, ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hEuler', ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hEulerDagger, ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hEulerDagger', ClassicalAnalysis.DiracWeylSystem.nf_hDirac_spinEuler, ClassicalAnalysis.DiracWeylSystem.nf_hDirac_spinEuler', ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hNormSq, ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hNormSq', ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hz, ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hz', ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hzDagger, ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hzDagger', ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hEuler, ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hEuler', ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hEulerDagger, ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hEulerDagger', ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_spinEuler, ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_spinEuler', ClassicalAnalysis.DiracWeylSystem.nf_hz_hz, ClassicalAnalysis.DiracWeylSystem.nf_hz_hz', ClassicalAnalysis.DiracWeylSystem.nf_hzDagger_hzDagger, ClassicalAnalysis.DiracWeylSystem.nf_hzDagger_hzDagger', ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hDirac, ClassicalAnalysis.DiracWeylSystem.nf_hDirac_hDirac', ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hDiracDagger, ClassicalAnalysis.DiracWeylSystem.nf_hDiracDagger_hDiracDagger']))

/-- Normal-orders an expression in `|z|², z, z†, E_z, E_{z†}, β, ∂_z, ∂_z†` and closes the goal
by `module`. -/
macro (name := hermNormal) "herm_normal" : tactic => `(tactic| (herm_nf <;> module))

/-! ## The intertwining relations [BDeSS08b, §5] -/

/-- **Intertwining with the multiplication operator `z`** [BDeSS08b, §5, Proposition 6], items (i)–(ix). -/
theorem intertwining_hz :
    S.hEuler * S.hz = S.hz * S.hEuler + S.hz ∧
    S.hEulerDagger * S.hz = S.hz * S.hEulerDagger ∧
    S.spinEuler * S.hz = S.hz * (S.spinEuler - 1) ∧
    S.hGamma * S.hz = -(S.hz * (S.hGamma - (2 : ℂ) • S.spinEuler + 1)) ∧
    S.hGammaDagger * S.hz = S.hz * S.hGammaDagger - (2 : ℂ) • (S.hNormSq * S.hDiracDagger) ∧
    (S.hGamma + S.hGammaDagger) * S.hz = -(S.hz * (S.hGamma - S.hGammaDagger - (2 : ℂ) • S.spinEuler + 1)) - (2 : ℂ) • (S.hNormSq * S.hDiracDagger) ∧
    S.hz * S.hDiracDagger * S.hz = 0 ∧
    S.hzDagger * S.hDirac * S.hz = S.hzDagger * (S.spinEuler + (1 / 2 : ℂ) • S.hEuler - (1 / 2 : ℂ) • S.hGamma) ∧
    (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) * S.hz = S.hzDagger * (S.spinEuler + (1 / 2 : ℂ) • S.hEuler - (1 / 2 : ℂ) • S.hGamma) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_normal

/-- **Intertwining with the multiplication operator `z†`** [BDeSS08b, §5, Proposition 7], items (i)–(ix). -/
theorem intertwining_hzDagger :
    S.hEuler * S.hzDagger = S.hzDagger * S.hEuler ∧
    S.hEulerDagger * S.hzDagger = S.hzDagger * S.hEulerDagger + S.hzDagger ∧
    S.spinEuler * S.hzDagger = S.hzDagger * (S.spinEuler + 1) ∧
    S.hGamma * S.hzDagger = S.hzDagger * S.hGamma - (2 : ℂ) • (S.hNormSq * S.hDirac) ∧
    S.hGammaDagger * S.hzDagger = -(S.hzDagger * (S.hGammaDagger - (2 : ℂ) • (n : R) + (2 : ℂ) • S.spinEuler + 1)) ∧
    (S.hGamma + S.hGammaDagger) * S.hzDagger = S.hzDagger * (S.hGamma - S.hGammaDagger + (2 : ℂ) • (n : R) - (2 : ℂ) • S.spinEuler - 1) - (2 : ℂ) • (S.hNormSq * S.hDirac) ∧
    S.hz * S.hDiracDagger * S.hzDagger = S.hz * ((n : R) - S.spinEuler + (1 / 2 : ℂ) • S.hEulerDagger - (1 / 2 : ℂ) • S.hGammaDagger) ∧
    S.hzDagger * S.hDirac * S.hzDagger = 0 ∧
    (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) * S.hzDagger = S.hz * ((n : R) - S.spinEuler + (1 / 2 : ℂ) • S.hEulerDagger - (1 / 2 : ℂ) • S.hGammaDagger) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_normal

/-- **Intertwining with the multiplication operator `z z†`** [BDeSS08b, §5, Proposition 8], items (i)–(ix). -/
theorem intertwining_hz_mul_hzDagger :
    S.hEuler * (S.hz * S.hzDagger) = S.hz * S.hzDagger * (S.hEuler + 1) ∧
    S.hEulerDagger * (S.hz * S.hzDagger) = S.hz * S.hzDagger * (S.hEulerDagger + 1) ∧
    S.spinEuler * (S.hz * S.hzDagger) = S.hz * S.hzDagger * S.spinEuler ∧
    S.hGamma * (S.hz * S.hzDagger) = -(S.hz * S.hzDagger * (S.hGamma - (2 : ℂ) • S.spinEuler - 1)) + (2 : ℂ) • (S.hNormSq * S.hz * S.hDirac) ∧
    S.hGammaDagger * (S.hz * S.hzDagger) = -(S.hz * S.hzDagger * (S.hGammaDagger - (2 : ℂ) • (n : R) + (2 : ℂ) • S.spinEuler + 1)) - S.hNormSq * ((2 : ℂ) • (n : R) - (2 : ℂ) • S.spinEuler + S.hEulerDagger - S.hGammaDagger) ∧
    (S.hGamma + S.hGammaDagger) * (S.hz * S.hzDagger) = -(S.hz * S.hzDagger * (S.hGamma + S.hGammaDagger - (2 : ℂ) • (n : R))) + S.hNormSq * (-((2 : ℂ) • (n : R)) + (2 : ℂ) • S.spinEuler + S.hEuler - S.hEulerDagger + S.hGamma + S.hGammaDagger) ∧
    S.hz * S.hDiracDagger * (S.hz * S.hzDagger) = 0 ∧
    S.hzDagger * S.hDirac * (S.hz * S.hzDagger) = S.hNormSq * S.hzDagger * S.hDirac ∧
    (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) * (S.hz * S.hzDagger) = S.hNormSq * S.hzDagger * S.hDirac := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_normal

/-- **Intertwining with the multiplication operator `z† z`** [BDeSS08b, §5, Proposition 9], items (i)–(ix). -/
theorem intertwining_hzDagger_mul_hz :
    S.hEuler * (S.hzDagger * S.hz) = S.hzDagger * S.hz * (S.hEuler + 1) ∧
    S.hEulerDagger * (S.hzDagger * S.hz) = S.hzDagger * S.hz * (S.hEulerDagger + 1) ∧
    S.spinEuler * (S.hzDagger * S.hz) = S.hzDagger * S.hz * S.spinEuler ∧
    S.hGamma * (S.hzDagger * S.hz) = -(S.hzDagger * S.hz * (S.hGamma - (2 : ℂ) • S.spinEuler + 1)) - S.hNormSq * ((2 : ℂ) • S.spinEuler + S.hEuler - S.hGamma) ∧
    S.hGammaDagger * (S.hzDagger * S.hz) = -(S.hzDagger * S.hz * (S.hGammaDagger - (2 : ℂ) • (n : R) + (2 : ℂ) • S.spinEuler - 1)) + (2 : ℂ) • (S.hNormSq * S.hzDagger * S.hDiracDagger) ∧
    (S.hGamma + S.hGammaDagger) * (S.hzDagger * S.hz) = -(S.hzDagger * S.hz * (S.hGamma + S.hGammaDagger - (2 : ℂ) • (n : R))) + S.hNormSq * (-((2 : ℂ) • S.spinEuler) - S.hEuler + S.hEulerDagger + S.hGamma + S.hGammaDagger) ∧
    S.hz * S.hDiracDagger * (S.hzDagger * S.hz) = S.hNormSq * S.hz * S.hDiracDagger ∧
    S.hzDagger * S.hDirac * (S.hzDagger * S.hz) = 0 ∧
    (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) * (S.hzDagger * S.hz) = S.hNormSq * S.hz * S.hDiracDagger := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_normal

/-- **Intertwining with the multiplication operator `|z|²`** [BDeSS08b, §5, Proposition 10], items (i)–(ix). Item (ii) is `E_{z†} |z|² = |z|² (E_{z†} + 1)`, printed with `E_z` on the right. -/
theorem intertwining_hNormSq :
    S.hEuler * S.hNormSq = S.hNormSq * (S.hEuler + 1) ∧
    S.hEulerDagger * S.hNormSq = S.hNormSq * (S.hEulerDagger + 1) ∧
    S.spinEuler * S.hNormSq = S.hNormSq * S.spinEuler ∧
    S.hGamma * S.hNormSq = S.hNormSq * S.hGamma + (2 : ℂ) • S.hWedge ∧
    S.hGammaDagger * S.hNormSq = S.hNormSq * S.hGammaDagger - (2 : ℂ) • S.hWedge ∧
    (S.hGamma + S.hGammaDagger) * S.hNormSq = S.hNormSq * (S.hGamma + S.hGammaDagger) ∧
    S.hz * S.hDiracDagger * S.hNormSq = S.hNormSq * S.hz * S.hDiracDagger ∧
    S.hzDagger * S.hDirac * S.hNormSq = S.hNormSq * S.hzDagger * S.hDirac ∧
    (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) * S.hNormSq = S.hNormSq * (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_normal

/-- **Intertwining with the multiplication operator `z ∧ z†`** [BDeSS08b, §5, Proposition 11], items (i)–(ix). Item (ix) is `(z ∂_z† + z† ∂_z)(z ∧ z†) = −½ |z|² (z ∂_z† − z† ∂_z)`, the sum of (vii) and (viii),
printed with `+` inside the bracket. -/
theorem intertwining_hWedge :
    S.hEuler * S.hWedge = S.hWedge * (S.hEuler + 1) ∧
    S.hEulerDagger * S.hWedge = S.hWedge * (S.hEulerDagger + 1) ∧
    S.spinEuler * S.hWedge = S.hWedge * S.spinEuler ∧
    S.hGamma * S.hWedge = -(S.hWedge * (S.hGamma - (2 : ℂ) • S.spinEuler)) + S.hNormSq * (S.hEuler + S.spinEuler + (1 / 2 : ℂ) • (1 : R)) ∧
    S.hGammaDagger * S.hWedge = -(S.hWedge * (S.hGammaDagger - (2 : ℂ) • (n : R) + (2 : ℂ) • S.spinEuler)) + S.hNormSq * (-S.hEulerDagger - (n : R) + S.spinEuler - (1 / 2 : ℂ) • (1 : R)) ∧
    (S.hGamma + S.hGammaDagger) * S.hWedge = -(S.hWedge * (S.hGamma + S.hGammaDagger - (2 : ℂ) • (n : R))) + S.hNormSq * (S.hEuler - S.hEulerDagger - (n : R) + (2 : ℂ) • S.spinEuler) ∧
    S.hz * S.hDiracDagger * S.hWedge = -((1 / 2 : ℂ) • (S.hNormSq * S.hz * S.hDiracDagger)) ∧
    S.hzDagger * S.hDirac * S.hWedge = (1 / 2 : ℂ) • (S.hNormSq * S.hzDagger * S.hDirac) ∧
    (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) * S.hWedge = -((1 / 2 : ℂ) • (S.hNormSq * (S.hz * S.hDiracDagger - S.hzDagger * S.hDirac))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_normal

/-- **`E_z + β` commutes with `z`** [BDeSS08b, §5, Corollary 3]. -/
theorem hEuler_add_spinEuler_commute_hz :
    (S.hEuler + S.spinEuler) * S.hz = S.hz * (S.hEuler + S.spinEuler) := by
  herm_normal

/-- **`E_{z†} − β` commutes with `z†`** [BDeSS08b, §5, Corollary 4]. -/
theorem hEulerDagger_sub_spinEuler_commute_hzDagger :
    (S.hEulerDagger - S.spinEuler) * S.hzDagger = S.hzDagger * (S.hEulerDagger - S.spinEuler) := by
  herm_normal

/-- **The `h`-Euler operators commute with the `h`-Gamma operators** [BDeSS08b, §4.1, Lemma 17]. -/
theorem hEuler_commute_hGamma :
    S.hEuler * S.hGamma = S.hGamma * S.hEuler ∧
    S.hEuler * S.hGammaDagger = S.hGammaDagger * S.hEuler ∧
    S.hEulerDagger * S.hGamma = S.hGamma * S.hEulerDagger ∧
    S.hEulerDagger * S.hGammaDagger = S.hGammaDagger * S.hEulerDagger := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> herm_normal

/-- `Γ_z + Γ_{z†}` commutes with `|z|²`, while `[Γ_z, |z|²] = 2 z ∧ z†` [BDeSS08b, §4.1]. -/
private theorem hGamma_add_commute_hNormSq :
    (S.hGamma + S.hGammaDagger) * S.hNormSq = S.hNormSq * (S.hGamma + S.hGammaDagger) := by
  herm_normal

/-- `z z† (z P) = |z|² z P`: `z z† z = |z|² z` [BDeSS08b, §4.2]. -/
theorem hz_mul_hzDagger_mul_hz : S.hz * S.hzDagger * S.hz = S.hNormSq * S.hz := by
  herm_normal

/-- `z† z z† = |z|² z†`. -/
theorem hzDagger_mul_hz_mul_hzDagger : S.hzDagger * S.hz * S.hzDagger = S.hNormSq * S.hzDagger := by
  herm_normal

end DiracWeylSystem

end ClassicalAnalysis

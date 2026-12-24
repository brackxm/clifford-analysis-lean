/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicTwistedVariables
public import ClassicalAnalysis.DiracWeyl.SymplecticCells

/-!
# `osp(4|2)`-monogenicity

[BDeSELS15]. In a Dirac–Weyl system `S` on `ℝ^{4p}` (complex dimension `p + p`, the complex indices
`Fin.castAdd p k`, `Fin.natAdd p k` being the paper's `2k − 1`, `2k`):

* the Hermitean Dirac operators in the dimension `4p`, written over the pairs `(2j − 1, 2j)`,
  `∂_z = ∑ⱼ ∂_{z_{2j−1}}𝔣†_{2j−1} + ∂_{z_{2j}}𝔣†_{2j}`,
  `∂_z† = ∑ⱼ ∂_{z̄_{2j−1}}𝔣_{2j−1} + ∂_{z̄_{2j}}𝔣_{2j}`
  (`hDirac_eq_sum_pairs`, `hDiracDagger_eq_sum_pairs`);
* the anticommutators of the eight odd operators `z, z†, z^J, z^{†J}, ∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}`
  not in [BDeSELS14b] are in `QuaternionicTwistedVariables.lean`: `{z, ∂_z^J} = −2P`,
  `{z†, ∂_z^{†J}} = 2Q`, `{∂_z, z^J} = −2Q`, `{∂_z†, z^{†J}} = 2P` (the multiplicative
  operators `P`, `Q` of the Witt pair `wittPair`), the other eight mixed ones and the four
  twisted squares `0`;
* the printed `𝓔† = ∑ₖ z̄_{2k−1}∂_{z_{2k}} − z̄_{2k}∂_{z_{2k−1}}` is `−𝓔†`
  (`sympEDagger_printed_eq`), and `−𝓔†` is not the Fischer adjoint of `𝓔`
  (`not_hermFischer_sympE_neg_sympEDagger`);
* the spaces `Q^{r,s}_{a,b}` of quaternionic monogenic bihomogeneous functions with values in a
  symplectic cell (`IsQuatCellMonogenic`), and **Definition 2**: `osp(4|2)`-monogenicity,
  quaternionic monogenicity with `𝓔F = 0 = PF` (`IsOspMonogenic`, `isOspMonogenic_iff`);
* for a graded `𝔰𝔩(2)`-module (`GradedSlTwo`): the cells are `Qᵏ` of the bottom ones and the
  mirrored cells `Pᵏ` of the top ones (`cell_eq_map_cell_zero`, `swap_cell_zero`), and `PQ`, `QP`
  act by scalars on each cell (`exists_P_Q_eq_smul`, `exists_Q_P_eq_smul`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-! ## The cells of a graded `𝔰𝔩(2)`-module -/

namespace GradedSlTwo

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (T : GradedSlTwo V)

/-- `S^{s+2k}_s = Qᵏ S^s_s`. -/
theorem cell_eq_map_cell_zero (s k : ℕ) : T.cell s k = (T.cell s 0).map (T.Q ^ k) := by
  rw [cell_zero]; rfl

/-- The mirrored bottom cell, `S^{2p−s}_s = ker Q ∩ S^{2p−s}`. -/
theorem swap_cell_zero (s : ℕ) :
    T.swap.cell s 0 = LinearMap.ker T.Q ⊓ T.S (2 * T.p - s) := by
  rw [cell_zero, swap_S]; rfl

/-- `PQ` acts by a scalar on each cell. -/
theorem exists_P_Q_eq_smul (s k : ℕ) : ∃ c : ℂ, ∀ x ∈ T.cell s k, T.P (T.Q x) = c • x :=
  ⟨_, fun _ hx => T.P_Q_of_mem_cell hx⟩

/-- `QP` acts by a scalar on each cell (`0` on the bottom cell `ker P ∩ Sˢ`). -/
theorem exists_Q_P_eq_smul (s k : ℕ) : ∃ c : ℂ, ∀ x ∈ T.cell s k, T.Q (T.P x) = c • x := by
  cases k with
  | zero =>
    refine ⟨0, fun x hx => ?_⟩
    rw [cell_zero] at hx
    rw [LinearMap.mem_ker.mp hx.1, map_zero, zero_smul]
  | succ k => exact ⟨_, fun _ hx => T.Q_P_of_mem_cell hx⟩

end GradedSlTwo

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {p : ℕ} (S : DiracWeylSystem R (p + p + (p + p)))

/-! ## The Hermitean Dirac operators over the pairs `(2j − 1, 2j)` -/

/-- **[BDeSELS15, p. 3]**: `∂_z = ∑ⱼ ∂_{z_{2j−1}}𝔣†_{2j−1} + ∂_{z_{2j}}𝔣†_{2j}`. -/
theorem hDirac_eq_sum_pairs :
    S.hDirac = ∑ j : Fin p, (S.wittDagger (Fin.castAdd p j) * S.dz (Fin.castAdd p j) +
      S.wittDagger (Fin.natAdd p j) * S.dz (Fin.natAdd p j)) := by
  rw [hDirac, Fin.sum_univ_add, ← sum_add_distrib]

/-- **[BDeSELS15, p. 3]**: `∂_z† = ∑ⱼ ∂_{z̄_{2j−1}}𝔣_{2j−1} + ∂_{z̄_{2j}}𝔣_{2j}`. -/
theorem hDiracDagger_eq_sum_pairs :
    S.hDiracDagger = ∑ j : Fin p, (S.witt (Fin.castAdd p j) * S.dzc (Fin.castAdd p j) +
      S.witt (Fin.natAdd p j) * S.dzc (Fin.natAdd p j)) := by
  rw [hDiracDagger, Fin.sum_univ_add, ← sum_add_distrib]

/-! ## The anticommutators of the eight odd operators -/

section Anticomm

variable [Algebra ℝ R]

/-- **[BDeSELS15, §3]: the anticommutators producing `P` and `Q`**: `{z, ∂_z^J} = −2P`,
`{z†, ∂_z^{†J}} = 2Q`, `{∂_z, z^J} = −2Q`, `{∂_z†, z^{†J}} = 2P`. -/
theorem odd_anticomm_sympP_sympQ :
    S.hz * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hz =
        (-2 : ℂ) • S.wittPair.sympP ∧
      S.hzDagger * S.twistHDiracDagger (twistJ p) + S.twistHDiracDagger (twistJ p) * S.hzDagger =
        (2 : ℂ) • S.wittPair.sympQ ∧
      S.hDirac * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hDirac =
        (-2 : ℂ) • S.wittPair.sympQ ∧
      S.hDiracDagger * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hDiracDagger =
        (2 : ℂ) • S.wittPair.sympP :=
  ⟨S.hz_mul_twistHDirac_add, S.hzDagger_mul_twistHDiracDagger_add, S.hDirac_mul_twistHz_add,
    S.hDiracDagger_mul_twistHzDagger_add⟩

/-- **[BDeSELS15, §3]: the vanishing mixed anticommutators**: `{z, z^J}`, `{z†, z^{†J}}`,
`{z, z^{†J}}`, `{z†, z^J}`, `{∂_z, ∂_z^J}`, `{∂_z†, ∂_z^{†J}}`, `{∂_z, ∂_z^{†J}}`, `{∂_z†, ∂_z^J}`. -/
theorem odd_anticomm_eq_zero :
    S.hz * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hz = 0 ∧
      S.hzDagger * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hzDagger = 0 ∧
      S.hz * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hz = 0 ∧
      S.hzDagger * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hzDagger = 0 ∧
      S.hDirac * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hDirac = 0 ∧
      S.hDiracDagger * S.twistHDiracDagger (twistJ p) +
        S.twistHDiracDagger (twistJ p) * S.hDiracDagger = 0 ∧
      S.hDirac * S.twistHDiracDagger (twistJ p) + S.twistHDiracDagger (twistJ p) * S.hDirac = 0 ∧
      S.hDiracDagger * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hDiracDagger = 0 :=
  ⟨S.hz_mul_twistHz_add, S.hzDagger_mul_twistHzDagger_add, S.hz_mul_twistHzDagger_add,
    S.hzDagger_mul_twistHz_add, S.hDirac_mul_twistHDirac_add,
    S.hDiracDagger_mul_twistHDiracDagger_add, S.hDirac_mul_twistHDiracDagger_add,
    S.hDiracDagger_mul_twistHDirac_add⟩

/-- **The twisted odd operators square to `0`**: `(z^J)² = (z^{†J})² = (∂_z^J)² = (∂_z^{†J})² = 0`. -/
theorem twisted_odd_sq_eq_zero :
    S.twistHz (twistJ p) * S.twistHz (twistJ p) = 0 ∧
      S.twistHzDagger (twistJ p) * S.twistHzDagger (twistJ p) = 0 ∧
      S.twistHDirac (twistJ p) * S.twistHDirac (twistJ p) = 0 ∧
      S.twistHDiracDagger (twistJ p) * S.twistHDiracDagger (twistJ p) = 0 :=
  ⟨S.twistHz_mul_self, S.twistHzDagger_mul_self, S.twistHDirac_mul_self,
    S.twistHDiracDagger_mul_self⟩

end Anticomm

/-! ## The printed `𝓔†` -/

/-- **[BDeSELS15, p. 4] as printed**: `∑ₖ z̄_{2k−1}∂_{z_{2k}} − z̄_{2k}∂_{z_{2k−1}}` is `−𝓔†`. -/
theorem sympEDagger_printed_eq :
    ∑ k : Fin p, (S.zcCoord (Fin.castAdd p k) * S.dz (Fin.natAdd p k) -
      S.zcCoord (Fin.natAdd p k) * S.dz (Fin.castAdd p k)) = -S.sympEDagger := by
  rw [sympEDagger, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => (neg_sub _ _).symm

/-! ## `Q^{r,s}_{a,b}` and Definition 2 -/

section Module

variable [Algebra ℝ R] {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
  [IsScalarTower ℂ R V]

/-- **[BDeSELS15, p. 4]: `Q^{r,s}_{a,b}`**, read in a module `V` of the system: `F` is bihomogeneous
of bidegree `(a, b)` (`E_z F = aF`, `E_{z̄} F = bF`), takes its values in the symplectic cell
`S^{s+2k}_s = Qᵏ(ker P ∩ Sˢ)` (`F = QᵏG`, `PG = 0`, `βG = sG`) and is quaternionic monogenic. -/
def IsQuatCellMonogenic (a b : ℂ) (s k : ℕ) (F : V) : Prop :=
  S.hEuler • F = a • F ∧ S.hEulerDagger • F = b • F ∧
    (∃ G : V, S.wittPair.sympP • G = 0 ∧ S.spinEuler • G = (s : ℂ) • G ∧
      F = (S.wittPair.sympQ ^ k) • G) ∧
    S.IsQuaternionicMonogenic F

/-- **[BDeSELS15, Definition 2]: `osp(4|2)`-monogenicity**: `F` is quaternionic monogenic and a
null solution of `𝓔` and `P`. -/
def IsOspMonogenic (F : V) : Prop :=
  S.IsQuaternionicMonogenic F ∧ S.sympE • F = 0 ∧ S.wittPair.sympP • F = 0

/-- **[BDeSELS15, Definition 2]** with [BDeSELS14, Proposition 13]: `F` is `osp(4|2)`-monogenic iff
`∂_z F = ∂_z† F = ∂_z^J F = ∂_z^{†J} F = 0` and `𝓔F = 0 = PF`. -/
theorem isOspMonogenic_iff (F : V) :
    S.IsOspMonogenic F ↔
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧ S.twistHDirac (twistJ p) • F = 0 ∧
        S.twistHDiracDagger (twistJ p) • F = 0 ∧ S.sympE • F = 0 ∧ S.wittPair.sympP • F = 0 := by
  rw [IsOspMonogenic, isQuaternionicMonogenic_iff]
  simp only [and_assoc]

omit [Module ℂ V] [IsScalarTower ℂ R V] in
/-- An `osp(4|2)`-monogenic function is quaternionic monogenic: Definition 2 refines
Definition 1. -/
theorem IsOspMonogenic.isQuaternionicMonogenic {F : V} (h : S.IsOspMonogenic F) :
    S.IsQuaternionicMonogenic F :=
  h.1

end Module

end DiracWeylSystem

/-! ## The printed `𝓔†` is not the Fischer adjoint of `𝓔` -/

/-- **[BDeSELS15, p. 4] as printed** fails: the printed `𝓔†`, which is `−𝓔†`, is not the adjoint
of `𝓔` for the Fischer product (`𝓔†` is, `hermFischer_sympE`). -/
theorem not_hermFischer_sympE_neg_sympEDagger {p : ℕ} (hp : 0 < p) :
    ¬ ∀ f g : HZPoly (p + p), hermFischer (sympE p f) g = hermFischer f ((-sympEDagger p) g) := by
  intro h
  have h0 : ∀ g, sympEDagger p g = 0 := fun g => by
    have h1 := h (sympEDagger p g) g
    rw [hermFischer_sympE, LinearMap.neg_apply, hermFischer_neg_right, eq_neg_iff_add_eq_zero,
      ← two_mul, mul_eq_zero] at h1
    exact (hermFischer_self_eq_zero_iff _).mp (h1.resolve_left two_ne_zero)
  have h2 := h0 (MvPolynomial.X (zOdd ⟨0, hp⟩))
  rw [sympEDagger_apply, sympEDaggerDer_zOdd] at h2
  exact MvPolynomial.X_ne_zero _ h2

end ClassicalAnalysis

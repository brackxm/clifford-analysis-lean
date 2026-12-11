/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianGelfandTsetlin
public import ClassicalAnalysis.DiracWeyl.HermitianMonogenicBranching
public import ClassicalAnalysis.DiracWeyl.HermitianConjugatePair

/-!
# The first `n − 1` Witt pairs as a Dirac–Weyl system, and `∂_z`, `∂_z†` past an embedding factor

The groundwork of [BDeSL15, §4] (`HermitianSpinorBranching.lean`): on the `A`-valued polynomials
`ℂ[z, zᶜ] ⊗ A` in `n = k + 2` variables (`HPoly A (k + 1 + 1)`, the Hermitean Dirac–Weyl system
`hPolyDW 𝔊`), the first `n − 1` Witt pairs form a Dirac–Weyl system of their own
(`DiracWeylSystem.restrictLast`), whose `z̃`, `z̃†`, `∂̃_z`, `∂̃_z†`, `β̃` are the paper's `z̲`, `z̲†`,
`∂_{z̲}`, `∂_{z̲}†` and the spin-Euler operator of `S_{n−1}`.

* `DiracWeylSystem.restrictLast` and its operators against `𝔣_n`, `𝔣_n†`, `∂_{z_n}`, `∂_{z_nᶜ}`;
* Lemma 1 without conditions (`F^n_{a,b,c,d} = 0` outside `c ≤ a`, `d ≤ b`);
* `hzMulOp` — multiplication by a scalar polynomial;
* `hDirac_hzMulOp_embFactor`, `hDiracDagger_hzMulOp_embFactor` — `∂_z`, `∂_z†` past an embedding
  factor.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

/-! ## The Dirac–Weyl system of the first `n − 1` Witt pairs -/

namespace DiracWeylSystem

section Restrict

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (S : DiracWeylSystem R (m + 1 + (m + 1)))

/-- **The Dirac–Weyl system of the first `m` Witt pairs** of a system with `m + 1` pairs: the
variables `xⱼ`, `y_j`, `j < m`, and the generators `eⱼ`, `e_{n+j}`. -/
def restrictLast : DiracWeylSystem R (m + m) where
  D i := S.D (hckRestrictIdx m i)
  X i := S.X (hckRestrictIdx m i)
  D_comm _ _ := S.D_comm _ _
  X_comm _ _ := S.X_comm _ _
  D_X i j := by simp only [S.D_X, (hckRestrictIdx_injective m).eq_iff]
  G i := S.G (hckRestrictIdx m i)
  G_D _ _ := S.G_D _ _
  G_X _ _ := S.G_X _ _
  G_sq _ := S.G_sq _
  G_anticomm _ _ h := S.G_anticomm _ _ ((hckRestrictIdx_injective m).ne h)

theorem restrictLast_witt (j : Fin m) : S.restrictLast.witt j = S.witt j.castSucc :=
  hckRestrictGens_witt S.gens j

theorem restrictLast_wittDagger (j : Fin m) :
    S.restrictLast.wittDagger j = S.wittDagger j.castSucc :=
  hckRestrictGens_wittDagger S.gens j

theorem restrictLast_zCoord (j : Fin m) : S.restrictLast.zCoord j = S.zCoord j.castSucc := by
  simp only [zCoord, restrictLast, hckRestrictIdx, Fin.addCases_left, Fin.addCases_right]

theorem restrictLast_zcCoord (j : Fin m) : S.restrictLast.zcCoord j = S.zcCoord j.castSucc := by
  simp only [zcCoord, restrictLast, hckRestrictIdx, Fin.addCases_left, Fin.addCases_right]

theorem restrictLast_dz (j : Fin m) : S.restrictLast.dz j = S.dz j.castSucc := by
  simp only [dz, restrictLast, hckRestrictIdx, Fin.addCases_left, Fin.addCases_right]

theorem restrictLast_dzc (j : Fin m) : S.restrictLast.dzc j = S.dzc j.castSucc := by
  simp only [dzc, restrictLast, hckRestrictIdx, Fin.addCases_left, Fin.addCases_right]

private theorem restrictLast_hz : S.restrictLast.hz = S.hzTilde := by
  simp only [hz, hzTilde, restrictLast_witt, restrictLast_zCoord]

private theorem restrictLast_hzDagger : S.restrictLast.hzDagger = S.hzDaggerTilde := by
  simp only [hzDagger, hzDaggerTilde, restrictLast_wittDagger, restrictLast_zcCoord]

theorem restrictLast_hDirac : S.restrictLast.hDirac = S.hDiracTilde := by
  simp only [hDirac, hDiracTilde, restrictLast_wittDagger, restrictLast_dz]

private theorem restrictLast_hDiracDagger : S.restrictLast.hDiracDagger = S.hDiracDaggerTilde := by
  simp only [hDiracDagger, hDiracDaggerTilde, restrictLast_witt, restrictLast_dzc]

/-- `∂_z = ∂̃_z + 𝔣_n† ∂_{z_n}`. -/
theorem hDirac_eq_restrictLast :
    S.hDirac = S.restrictLast.hDirac + S.wittDagger (Fin.last m) * S.dz (Fin.last m) := by
  rw [restrictLast_hDirac, hDirac_eq_tilde]

/-- `∂_z† = ∂̃_z† + 𝔣_n ∂_{z_nᶜ}`. -/
theorem hDiracDagger_eq_restrictLast :
    S.hDiracDagger = S.restrictLast.hDiracDagger + S.witt (Fin.last m) * S.dzc (Fin.last m) := by
  rw [restrictLast_hDiracDagger, hDiracDagger_eq_tilde]

/-- `β = β̃ + 𝔣_n† 𝔣_n`. -/
theorem spinEuler_eq_restrictLast :
    S.spinEuler = S.restrictLast.spinEuler + S.wittDagger (Fin.last m) * S.witt (Fin.last m) := by
  rw [spinEuler, Fin.sum_univ_castSucc]
  simp only [spinEuler, restrictLast_witt, restrictLast_wittDagger]

/-- `E_z = Ẽ_z + z_n ∂_{z_n}`. -/
theorem hEuler_eq_restrictLast :
    S.hEuler = S.restrictLast.hEuler + S.zCoord (Fin.last m) * S.dz (Fin.last m) := by
  rw [hEuler, Fin.sum_univ_castSucc]
  simp only [hEuler, restrictLast_zCoord, restrictLast_dz]

/-- `E_{z†} = Ẽ_{z†} + z_nᶜ ∂_{z_nᶜ}`. -/
theorem hEulerDagger_eq_restrictLast :
    S.hEulerDagger = S.restrictLast.hEulerDagger + S.zcCoord (Fin.last m) * S.dzc (Fin.last m) := by
  rw [hEulerDagger, Fin.sum_univ_castSucc]
  simp only [hEulerDagger, restrictLast_zcCoord, restrictLast_dzc]

/-! ### `𝔣_n`, `𝔣_n†`, `∂_{z_n}`, `∂_{z_nᶜ}` against the operators of the first `n − 1` pairs -/

private theorem witt_last_mul_witt_castSucc (j : Fin m) :
    S.witt (Fin.last m) * S.witt j.castSucc = -(S.witt j.castSucc * S.witt (Fin.last m)) :=
  eq_neg_of_add_eq_zero_left (S.witt_anticomm _ _)

private theorem wittDagger_last_mul_wittDagger_castSucc (j : Fin m) :
    S.wittDagger (Fin.last m) * S.wittDagger j.castSucc =
      -(S.wittDagger j.castSucc * S.wittDagger (Fin.last m)) :=
  eq_neg_of_add_eq_zero_left (S.wittDagger_anticomm _ _)

private theorem wittDagger_last_mul_witt_castSucc (j : Fin m) :
    S.wittDagger (Fin.last m) * S.witt j.castSucc = -(S.witt j.castSucc * S.wittDagger (Fin.last m)) := by
  have h := S.witt_mul_wittDagger_add j.castSucc (Fin.last m)
  rw [ite_castSucc_eq_last j] at h
  exact eq_neg_of_add_eq_zero_right h

omit [Algebra ℂ R] in
private theorem commute_sum_mul {ι : Type*} (s : Finset ι) (a : R) (w T : ι → R)
    (hw : ∀ j, a * w j = w j * a) (hT : ∀ j, a * T j = T j * a) :
    a * ∑ j ∈ s, w j * T j = (∑ j ∈ s, w j * T j) * a :=
  (Commute.sum_right _ _ _ fun j _ => (Commute.mul_right (hw j) (hT j))).eq

omit [Algebra ℂ R] in
private theorem commute_sum_mul_of_anti {ι : Type*} (s : Finset ι) (a : R) (w T : ι → R)
    (hw : ∀ j, a * w j = -(w j * a)) (hT : ∀ j, a * T j = -(T j * a)) :
    a * ∑ j ∈ s, w j * T j = (∑ j ∈ s, w j * T j) * a := by
  refine (Commute.sum_right _ _ _ fun j _ => ?_).eq
  change a * (w j * T j) = w j * T j * a
  rw [← mul_assoc, hw, neg_mul, mul_assoc, hT, mul_neg, neg_neg, mul_assoc]

private theorem witt_last_mul_restrictLast_hz :
    S.witt (Fin.last m) * S.restrictLast.hz = -(S.restrictLast.hz * S.witt (Fin.last m)) := by
  simp only [hz, restrictLast_witt, restrictLast_zCoord]
  exact hck_anticomm_sum _ _ _ _ (S.witt_last_mul_witt_castSucc) fun j => S.witt_commute_zCoord _ _

theorem wittDagger_last_mul_restrictLast_hz :
    S.wittDagger (Fin.last m) * S.restrictLast.hz = -(S.restrictLast.hz * S.wittDagger (Fin.last m)) := by
  simp only [hz, restrictLast_witt, restrictLast_zCoord]
  exact hck_anticomm_sum _ _ _ _ (S.wittDagger_last_mul_witt_castSucc)
    fun j => S.wittDagger_commute_zCoord _ _

private theorem witt_last_mul_restrictLast_hzDagger :
    S.witt (Fin.last m) * S.restrictLast.hzDagger =
      -(S.restrictLast.hzDagger * S.witt (Fin.last m)) := by
  simp only [hzDagger, restrictLast_wittDagger, restrictLast_zcCoord]
  exact hck_anticomm_sum _ _ _ _ (S.witt_last_mul_wittDagger_castSucc)
    fun j => S.witt_commute_zcCoord _ _

theorem wittDagger_last_mul_restrictLast_hzDagger :
    S.wittDagger (Fin.last m) * S.restrictLast.hzDagger =
      -(S.restrictLast.hzDagger * S.wittDagger (Fin.last m)) := by
  simp only [hzDagger, restrictLast_wittDagger, restrictLast_zcCoord]
  exact hck_anticomm_sum _ _ _ _ (S.wittDagger_last_mul_wittDagger_castSucc)
    fun j => S.wittDagger_commute_zcCoord _ _

private theorem witt_last_mul_restrictLast_spinEuler :
    S.witt (Fin.last m) * S.restrictLast.spinEuler = S.restrictLast.spinEuler * S.witt (Fin.last m) := by
  simp only [spinEuler, restrictLast_witt, restrictLast_wittDagger]
  exact commute_sum_mul_of_anti _ _ _ _ S.witt_last_mul_wittDagger_castSucc
    S.witt_last_mul_witt_castSucc

theorem wittDagger_last_mul_restrictLast_spinEuler :
    S.wittDagger (Fin.last m) * S.restrictLast.spinEuler =
      S.restrictLast.spinEuler * S.wittDagger (Fin.last m) := by
  simp only [spinEuler, restrictLast_witt, restrictLast_wittDagger]
  exact commute_sum_mul_of_anti _ _ _ _ S.wittDagger_last_mul_wittDagger_castSucc
    S.wittDagger_last_mul_witt_castSucc

private theorem witt_last_mul_restrictLast_hEuler :
    S.witt (Fin.last m) * S.restrictLast.hEuler = S.restrictLast.hEuler * S.witt (Fin.last m) := by
  simp only [hEuler, restrictLast_zCoord, restrictLast_dz]
  exact commute_sum_mul _ _ _ _ (fun j => S.witt_commute_zCoord _ _) fun j => S.witt_commute_dz _ _

theorem wittDagger_last_mul_restrictLast_hEuler :
    S.wittDagger (Fin.last m) * S.restrictLast.hEuler =
      S.restrictLast.hEuler * S.wittDagger (Fin.last m) := by
  simp only [hEuler, restrictLast_zCoord, restrictLast_dz]
  exact commute_sum_mul _ _ _ _ (fun j => S.wittDagger_commute_zCoord _ _)
    fun j => S.wittDagger_commute_dz _ _

private theorem witt_last_mul_restrictLast_hEulerDagger :
    S.witt (Fin.last m) * S.restrictLast.hEulerDagger =
      S.restrictLast.hEulerDagger * S.witt (Fin.last m) := by
  simp only [hEulerDagger, restrictLast_zcCoord, restrictLast_dzc]
  exact commute_sum_mul _ _ _ _ (fun j => S.witt_commute_zcCoord _ _)
    fun j => S.witt_commute_dzc _ _

private theorem wittDagger_last_mul_restrictLast_hEulerDagger :
    S.wittDagger (Fin.last m) * S.restrictLast.hEulerDagger =
      S.restrictLast.hEulerDagger * S.wittDagger (Fin.last m) := by
  simp only [hEulerDagger, restrictLast_zcCoord, restrictLast_dzc]
  exact commute_sum_mul _ _ _ _ (fun j => S.wittDagger_commute_zcCoord _ _)
    fun j => S.wittDagger_commute_dzc _ _

theorem dz_last_mul_restrictLast_hz :
    S.dz (Fin.last m) * S.restrictLast.hz = S.restrictLast.hz * S.dz (Fin.last m) := by
  simp only [hz, restrictLast_witt, restrictLast_zCoord]
  exact commute_sum_mul _ _ _ _ (fun j => (S.witt_commute_dz _ _).symm)
    fun j => S.dz_last_mul_zCoord_castSucc j

theorem dz_last_mul_restrictLast_hzDagger :
    S.dz (Fin.last m) * S.restrictLast.hzDagger = S.restrictLast.hzDagger * S.dz (Fin.last m) := by
  simp only [hzDagger, restrictLast_wittDagger, restrictLast_zcCoord]
  exact commute_sum_mul _ _ _ _ (fun j => (S.wittDagger_commute_dz _ _).symm)
    fun j => S.dz_mul_zcCoord _ _

private theorem dzc_last_mul_restrictLast_hz :
    S.dzc (Fin.last m) * S.restrictLast.hz = S.restrictLast.hz * S.dzc (Fin.last m) := by
  simp only [hz, restrictLast_witt, restrictLast_zCoord]
  exact commute_sum_mul _ _ _ _ (fun j => (S.witt_commute_dzc _ _).symm)
    fun j => S.dzc_mul_zCoord _ _

private theorem dzc_last_mul_restrictLast_hzDagger :
    S.dzc (Fin.last m) * S.restrictLast.hzDagger = S.restrictLast.hzDagger * S.dzc (Fin.last m) := by
  simp only [hzDagger, restrictLast_wittDagger, restrictLast_zcCoord]
  exact commute_sum_mul _ _ _ _ (fun j => (S.wittDagger_commute_dzc _ _).symm)
    fun j => S.dzc_last_mul_zcCoord_castSucc j

end Restrict

section Derivative

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n)) (j : Fin n)

/-- `∂_{zⱼ}` commutes with `∂_z`. -/
theorem dz_mul_hDirac : S.dz j * S.hDirac = S.hDirac * S.dz j :=
  commute_sum_mul _ _ _ _ (fun _ => (S.wittDagger_commute_dz _ _).symm) fun _ => S.dz_comm _ _

/-- `∂_{zⱼ}` commutes with `∂_z†`. -/
theorem dz_mul_hDiracDagger : S.dz j * S.hDiracDagger = S.hDiracDagger * S.dz j :=
  commute_sum_mul _ _ _ _ (fun _ => (S.witt_commute_dz _ _).symm) fun _ => S.dz_mul_dzc _ _

/-- `∂_{zⱼᶜ}` commutes with `∂_z`. -/
theorem dzc_mul_hDirac : S.dzc j * S.hDirac = S.hDirac * S.dzc j :=
  commute_sum_mul _ _ _ _ (fun _ => (S.wittDagger_commute_dzc _ _).symm)
    fun _ => (S.dz_mul_dzc _ _).symm

/-- `∂_{zⱼᶜ}` commutes with `∂_z†`. -/
theorem dzc_mul_hDiracDagger : S.dzc j * S.hDiracDagger = S.hDiracDagger * S.dzc j :=
  commute_sum_mul _ _ _ _ (fun _ => (S.witt_commute_dzc _ _).symm) fun _ => S.dzc_comm _ _

/-- `∂_{zⱼ}` commutes with `β`. -/
theorem dz_mul_spinEuler : S.dz j * S.spinEuler = S.spinEuler * S.dz j :=
  commute_sum_mul _ _ _ _ (fun _ => (S.wittDagger_commute_dz _ _).symm)
    fun _ => (S.witt_commute_dz _ _).symm

/-- `∂_{zⱼᶜ}` commutes with `β`. -/
theorem dzc_mul_spinEuler : S.dzc j * S.spinEuler = S.spinEuler * S.dzc j :=
  commute_sum_mul _ _ _ _ (fun _ => (S.wittDagger_commute_dzc _ _).symm)
    fun _ => (S.witt_commute_dzc _ _).symm

end Derivative

section Nodal

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + n))

/-- **A spinor degree outside `0, …, n` is `0`**, in any module. -/
theorem eq_zero_of_spinEuler_eq_smul {v : M} {c : ℂ} (h : S.spinEuler v = c • v)
    (hc : ∀ i ∈ Finset.range (n + 1), c ≠ (i : ℂ)) : v = 0 := by
  by_contra hv
  have e := LinearMap.congr_fun S.aeval_spinEuler_nodal v
  rw [Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.2
    ⟨Module.End.mem_eigenspace_iff.2 h, hv⟩), LinearMap.zero_apply, smul_eq_zero] at e
  exact e.elim (Lagrange.eval_nodal_not_at_node hc) hv

end Nodal

section RestrictModule

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {m : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (m + 1 + (m + 1))) (x : M)

private theorem apply_anti' {a b : Module.End ℂ M} (h : a * b = -(b * a)) : a (b x) = -b (a x) := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun h x

theorem apply_apply_comm_of_mul_comm {a b : Module.End ℂ M} (h : a * b = b * a) : a (b x) = b (a x) := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun h x

theorem witt_last_restrictLast_hz_apply :
    S.witt (Fin.last m) (S.restrictLast.hz x) = -S.restrictLast.hz (S.witt (Fin.last m) x) :=
  apply_anti' x S.witt_last_mul_restrictLast_hz

theorem wittDagger_last_restrictLast_hz_apply :
    S.wittDagger (Fin.last m) (S.restrictLast.hz x) =
      -S.restrictLast.hz (S.wittDagger (Fin.last m) x) :=
  apply_anti' x S.wittDagger_last_mul_restrictLast_hz

theorem witt_last_restrictLast_hzDagger_apply :
    S.witt (Fin.last m) (S.restrictLast.hzDagger x) =
      -S.restrictLast.hzDagger (S.witt (Fin.last m) x) :=
  apply_anti' x S.witt_last_mul_restrictLast_hzDagger

theorem wittDagger_last_restrictLast_hzDagger_apply :
    S.wittDagger (Fin.last m) (S.restrictLast.hzDagger x) =
      -S.restrictLast.hzDagger (S.wittDagger (Fin.last m) x) :=
  apply_anti' x S.wittDagger_last_mul_restrictLast_hzDagger

theorem restrictLast_hDirac_witt_last_apply :
    S.restrictLast.hDirac (S.witt (Fin.last m) x) = -S.witt (Fin.last m) (S.restrictLast.hDirac x) := by
  rw [restrictLast_hDirac, S.witt_last_hDiracTilde_apply, neg_neg]

theorem restrictLast_hDirac_wittDagger_last_apply :
    S.restrictLast.hDirac (S.wittDagger (Fin.last m) x) =
      -S.wittDagger (Fin.last m) (S.restrictLast.hDirac x) := by
  rw [restrictLast_hDirac, apply_anti' x S.wittDagger_last_mul_hDiracTilde, neg_neg]

theorem restrictLast_hDiracDagger_witt_last_apply :
    S.restrictLast.hDiracDagger (S.witt (Fin.last m) x) =
      -S.witt (Fin.last m) (S.restrictLast.hDiracDagger x) := by
  rw [restrictLast_hDiracDagger, S.witt_last_hDiracDaggerTilde_apply, neg_neg]

theorem restrictLast_hDiracDagger_wittDagger_last_apply :
    S.restrictLast.hDiracDagger (S.wittDagger (Fin.last m) x) =
      -S.wittDagger (Fin.last m) (S.restrictLast.hDiracDagger x) := by
  rw [restrictLast_hDiracDagger, apply_anti' x S.wittDagger_last_mul_hDiracDaggerTilde, neg_neg]

theorem restrictLast_spinEuler_witt_last_apply :
    S.restrictLast.spinEuler (S.witt (Fin.last m) x) = S.witt (Fin.last m) (S.restrictLast.spinEuler x) :=
  (apply_apply_comm_of_mul_comm x S.witt_last_mul_restrictLast_spinEuler).symm

theorem restrictLast_spinEuler_wittDagger_last_apply :
    S.restrictLast.spinEuler (S.wittDagger (Fin.last m) x) =
      S.wittDagger (Fin.last m) (S.restrictLast.spinEuler x) :=
  (apply_apply_comm_of_mul_comm x S.wittDagger_last_mul_restrictLast_spinEuler).symm

private theorem restrictLast_hEuler_witt_last_apply :
    S.restrictLast.hEuler (S.witt (Fin.last m) x) = S.witt (Fin.last m) (S.restrictLast.hEuler x) :=
  (apply_apply_comm_of_mul_comm x S.witt_last_mul_restrictLast_hEuler).symm

theorem restrictLast_hEuler_wittDagger_last_apply :
    S.restrictLast.hEuler (S.wittDagger (Fin.last m) x) =
      S.wittDagger (Fin.last m) (S.restrictLast.hEuler x) :=
  (apply_apply_comm_of_mul_comm x S.wittDagger_last_mul_restrictLast_hEuler).symm

private theorem restrictLast_hEulerDagger_witt_last_apply :
    S.restrictLast.hEulerDagger (S.witt (Fin.last m) x) =
      S.witt (Fin.last m) (S.restrictLast.hEulerDagger x) :=
  (apply_apply_comm_of_mul_comm x S.witt_last_mul_restrictLast_hEulerDagger).symm

theorem restrictLast_hEulerDagger_wittDagger_last_apply :
    S.restrictLast.hEulerDagger (S.wittDagger (Fin.last m) x) =
      S.wittDagger (Fin.last m) (S.restrictLast.hEulerDagger x) :=
  (apply_apply_comm_of_mul_comm x S.wittDagger_last_mul_restrictLast_hEulerDagger).symm

theorem dz_last_restrictLast_hz_apply :
    S.dz (Fin.last m) (S.restrictLast.hz x) = S.restrictLast.hz (S.dz (Fin.last m) x) :=
  apply_apply_comm_of_mul_comm x S.dz_last_mul_restrictLast_hz

theorem dz_last_restrictLast_hzDagger_apply :
    S.dz (Fin.last m) (S.restrictLast.hzDagger x) = S.restrictLast.hzDagger (S.dz (Fin.last m) x) :=
  apply_apply_comm_of_mul_comm x S.dz_last_mul_restrictLast_hzDagger

theorem dzc_last_restrictLast_hz_apply :
    S.dzc (Fin.last m) (S.restrictLast.hz x) = S.restrictLast.hz (S.dzc (Fin.last m) x) :=
  apply_apply_comm_of_mul_comm x S.dzc_last_mul_restrictLast_hz

theorem dzc_last_restrictLast_hzDagger_apply :
    S.dzc (Fin.last m) (S.restrictLast.hzDagger x) = S.restrictLast.hzDagger (S.dzc (Fin.last m) x) :=
  apply_apply_comm_of_mul_comm x S.dzc_last_mul_restrictLast_hzDagger

theorem dz_last_wittDagger_last_apply :
    S.dz (Fin.last m) (S.wittDagger (Fin.last m) x) = S.wittDagger (Fin.last m) (S.dz (Fin.last m) x) :=
  (apply_apply_comm_of_mul_comm x (S.wittDagger_commute_dz _ _)).symm

theorem dzc_last_wittDagger_last_apply :
    S.dzc (Fin.last m) (S.wittDagger (Fin.last m) x) =
      S.wittDagger (Fin.last m) (S.dzc (Fin.last m) x) :=
  (apply_apply_comm_of_mul_comm x (S.wittDagger_commute_dzc _ _)).symm

theorem dz_last_witt_last_apply :
    S.dz (Fin.last m) (S.witt (Fin.last m) x) = S.witt (Fin.last m) (S.dz (Fin.last m) x) :=
  (apply_apply_comm_of_mul_comm x (S.witt_commute_dz _ _)).symm

theorem dzc_last_witt_last_apply :
    S.dzc (Fin.last m) (S.witt (Fin.last m) x) = S.witt (Fin.last m) (S.dzc (Fin.last m) x) :=
  (apply_apply_comm_of_mul_comm x (S.witt_commute_dzc _ _)).symm

theorem witt_last_wittDagger_last_apply' :
    S.witt (Fin.last m) (S.wittDagger (Fin.last m) x) = x - S.wittDagger (Fin.last m) (S.witt (Fin.last m) x) := by
  have h := LinearMap.congr_fun (S.witt_mul_wittDagger_add (Fin.last m) (Fin.last m)) x
  rw [ite_last_eq_last, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    one_apply_eq_self] at h
  rw [eq_sub_iff_add_eq, h]

end RestrictModule

end DiracWeylSystem

/-! ## Lemma 1 without conditions -/

section Lemma1

variable {k : ℕ}

/-- **(4) for all indices**: `∂_{zⱼ} F^n_{a,b,c,d} = −b(c + 1)/(c + d + n − 1) zⱼᶜ F^n_{a,b−1,c+1,d}`,
`n = k + 2`, `F` being `0` outside `c ≤ a`, `d ≤ b`. -/
theorem pderiv_zlVar_embFactor' (j : Fin (k + 1)) (a b c d : ℕ) :
    pderiv (zlVar (k + 1) j) (embFactor (k + 1) a b c d) =
      (-((b : ℂ) * (c + 1) / (c + d + (k + 1)))) •
        (X (zlcVar (k + 1) j) * embFactor (k + 1) a (b - 1) (c + 1) d) := by
  by_cases h : c + 1 ≤ a ∧ d + 1 ≤ b
  · rw [pderiv_zlVar_embFactor (by omega) j h.1 h.2]
    congr 2
    push_cast
    ring
  · have hL : pderiv (zlVar (k + 1) j) (embFactor (k + 1) a b c d) = 0 := by
      by_cases h' : c ≤ a ∧ d ≤ b
      · exact (pderiv_zlVar_embFactor_eq_zero j (by omega)).1
      · unfold embFactor; rw [ite_eq_right h', map_zero]
    rw [hL]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · unfold embFactor; rw [ite_eq_right (by omega), mul_zero, smul_zero]

/-- **(5) for all indices**: `∂_{zⱼᶜ} F^n_{a,b,c,d} = −a(d + 1)/(c + d + n − 1) zⱼ F^n_{a−1,b,c,d+1}`. -/
private theorem pderiv_zlcVar_embFactor' (j : Fin (k + 1)) (a b c d : ℕ) :
    pderiv (zlcVar (k + 1) j) (embFactor (k + 1) a b c d) =
      (-((a : ℂ) * (d + 1) / (c + d + (k + 1)))) •
        (X (zlVar (k + 1) j) * embFactor (k + 1) (a - 1) b c (d + 1)) := by
  by_cases h : c + 1 ≤ a ∧ d + 1 ≤ b
  · rw [pderiv_zlcVar_embFactor (by omega) j h.1 h.2]
    congr 2
    push_cast
    ring
  · have hL : pderiv (zlcVar (k + 1) j) (embFactor (k + 1) a b c d) = 0 := by
      by_cases h' : c ≤ a ∧ d ≤ b
      · exact (pderiv_zlVar_embFactor_eq_zero j (by omega)).2
      · unfold embFactor; rw [ite_eq_right h', map_zero]
    rw [hL]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · unfold embFactor; rw [ite_eq_right (by omega), mul_zero, smul_zero]

/-- **(6) for all indices**: `∂_{z_n} F^n_{a,b,c,d} = a F^n_{a−1,b,c,d}`. -/
theorem pderiv_zLast_embFactor' (a b c d : ℕ) :
    pderiv (zLastVar (k + 1)) (embFactor (k + 1) a b c d) = (a : ℂ) • embFactor (k + 1) (a - 1) b c d := by
  rcases lt_trichotomy c a with h | rfl | h
  · exact pderiv_zLast_embFactor h
  · rw [pderiv_zLast_embFactor_self]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · rw [embFactor_of_lt_left (by omega), smul_zero]
  · rw [embFactor_of_lt_left h, embFactor_of_lt_left (by omega), map_zero, smul_zero]

/-- **(7) for all indices**: `∂_{z_nᶜ} F^n_{a,b,c,d} = b F^n_{a,b−1,c,d}`. -/
private theorem pderiv_zcLast_embFactor' (a b c d : ℕ) :
    pderiv (zcLastVar (k + 1)) (embFactor (k + 1) a b c d) =
      (b : ℂ) • embFactor (k + 1) a (b - 1) c d := by
  rcases lt_trichotomy d b with h | rfl | h
  · exact pderiv_zcLast_embFactor h
  · rw [pderiv_zcLast_embFactor_self]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [embFactor_of_lt_right (by omega), smul_zero]
  · rw [embFactor_of_lt_right h, embFactor_of_lt_right (by omega), map_zero, smul_zero]

end Lemma1

/-! ## Multiplication by a scalar polynomial -/

section MulOp

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

variable (A) in
/-- The multiplication of `A`-valued polynomials by the scalar polynomial `F`. -/
def hzMulOp (F : HZPoly n) : Module.End ℂ (HPoly A n) := hzPolyOp A (LinearMap.mulLeft ℂ F)

theorem hzMulOp_tmul (F p : HZPoly n) (a : A) : hzMulOp A F (p ⊗ₜ a) = (F * p) ⊗ₜ a := rfl

theorem hzMulOp_mul (F G : HZPoly n) : hzMulOp A (F * G) = hzMulOp A F * hzMulOp A G := by
  rw [hzMulOp, hzMulOp, hzMulOp, ← hzPolyOp_mul]
  exact congrArg _ (LinearMap.ext fun p => by simp)

theorem hzMulOp_apply_apply (F G : HZPoly n) (x : HPoly A n) :
    hzMulOp A F (hzMulOp A G x) = hzMulOp A (F * G) x := by
  rw [hzMulOp_mul, mul_apply_eq_comp]

theorem hzMulOp_add (F G : HZPoly n) : hzMulOp A (F + G) = hzMulOp A F + hzMulOp A G := by
  rw [hzMulOp, hzMulOp, hzMulOp, ← hzPolyOp_add]
  exact congrArg _ (LinearMap.ext fun p => by simp [add_mul])

theorem hzMulOp_sub (F G : HZPoly n) : hzMulOp A (F - G) = hzMulOp A F - hzMulOp A G := by
  rw [hzMulOp, hzMulOp, hzMulOp, ← hzPolyOp_sub]
  exact congrArg _ (LinearMap.ext fun p => by simp [sub_mul])

theorem hzMulOp_smul (c : ℂ) (F : HZPoly n) : hzMulOp A (c • F) = c • hzMulOp A F := by
  rw [hzMulOp, hzMulOp, ← hzPolyOp_smul]
  exact congrArg _ (LinearMap.ext fun p => by simp)

theorem hzMulOp_one : hzMulOp A (1 : HZPoly n) = 1 := by
  rw [hzMulOp, LinearMap.mulLeft_one]; exact hzPolyOp_one

theorem hzMulOp_zero : hzMulOp A (0 : HZPoly n) = 0 := by
  rw [hzMulOp, LinearMap.mulLeft_zero_eq_zero]; exact hzPolyOp_zero

theorem hzMulOp_sum {ι : Type*} (s : Finset ι) (F : ι → HZPoly n) :
    hzMulOp A (∑ i ∈ s, F i) = ∑ i ∈ s, hzMulOp A (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzMulOp_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hzMulOp_add, ih]

private theorem hzMulOp_commute (F G : HZPoly n) : hzMulOp A F * hzMulOp A G = hzMulOp A G * hzMulOp A F := by
  rw [← hzMulOp_mul, ← hzMulOp_mul, mul_comm]

private theorem coefOp_mul_hzMulOp (a : A) (F : HZPoly n) : coefOp a * hzMulOp A F = hzMulOp A F * coefOp a :=
  coefOp_commute_polyOp _ _

private theorem coefOp_hzMulOp_apply (a : A) (F : HZPoly n) (x : HPoly A n) :
    coefOp a (hzMulOp A F x) = hzMulOp A F (coefOp a x) :=
  LinearMap.congr_fun (coefOp_mul_hzMulOp a F) x

private theorem zVarMul_eq_mulLeft (v : Fin (n + n)) : zVarMul v = LinearMap.mulLeft ℂ (X v : HZPoly n) := rfl

private theorem zVarDer_mul_mulLeft (v : Fin (n + n)) (F : HZPoly n) :
    zVarDer v * LinearMap.mulLeft ℂ F =
      LinearMap.mulLeft ℂ (pderiv v F) + LinearMap.mulLeft ℂ F * zVarDer v := by
  refine LinearMap.ext fun p => ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.mulLeft_apply, zVarDer_apply,
    Derivation.leibniz, smul_eq_mul]
  ring

/-- **The Leibniz rule**: `∂ᵥ (F x) = (∂ᵥ F) x + F ∂ᵥ x`. -/
theorem hzPolyOp_zVarDer_hzMulOp (v : Fin (n + n)) (F : HZPoly n) (x : HPoly A n) :
    hzPolyOp A (zVarDer v) (hzMulOp A F x) =
      hzMulOp A (pderiv v F) x + hzMulOp A F (hzPolyOp A (zVarDer v) x) := by
  have h := congrArg (hzPolyOp A) (zVarDer_mul_mulLeft v F)
  rw [hzPolyOp_mul, hzPolyOp_add, hzPolyOp_mul] at h
  exact LinearMap.congr_fun h x

private theorem zVarMul_hzMulOp (v : Fin (n + n)) (F : HZPoly n) (x : HPoly A n) :
    hzPolyOp A (zVarMul v) (hzMulOp A F x) = hzMulOp A F (hzPolyOp A (zVarMul v) x) := by
  rw [zVarMul_eq_mulLeft, ← hzMulOp, hzMulOp_apply_apply, hzMulOp_apply_apply, mul_comm]

private theorem tmul_mem_hPolyHom_of_mem_hzBihom {a b : ℕ} {p : HZPoly n} (hp : p ∈ hzBihom n a b) (x : A) :
    p ⊗ₜ x ∈ hPolyHom A n a b := by
  rw [mem_hzBihom_iff] at hp
  rw [p.as_sum, TensorProduct.sum_tmul]
  exact Submodule.sum_mem _ fun μ hμ =>
    monomial_tmul_mem_hPolyHom (by rw [(hp μ hμ).1]) (by rw [(hp μ hμ).2]) _ _

theorem monomial_one_mem_hzBihom (μ : Fin (n + n) →₀ ℕ) :
    (monomial μ 1 : HZPoly n) ∈ hzBihom n (degZ μ) (degZc μ) := by
  rw [mem_hzBihom_iff]
  intro ν hν
  simp only [support_monomial, one_ne_zero, ite_false, Finset.mem_singleton] at hν
  subst hν; exact ⟨rfl, rfl⟩

/-- **A bihomogeneous factor adds its bidegree**. -/
theorem hzMulOp_mem_hPolyHom {α β : ℕ} {F : HZPoly n} (hF : F ∈ hzBihom n α β) {k l : ℤ}
    {x : HPoly A n} (hx : x ∈ hPolyHom A n k l) : hzMulOp A F x ∈ hPolyHom A n (α + k) (β + l) :=
  mem_hPolyHom_of_generators (fun μ a h1 h2 => by
    rw [hzMulOp_tmul]
    have := tmul_mem_hPolyHom_of_mem_hzBihom (mul_mem_hzBihom hF (monomial_one_mem_hzBihom μ)) a
    rwa [Nat.cast_add, Nat.cast_add, h1, h2] at this) hx

end MulOp

/-! ## The Hermitean Dirac operators past an embedding factor -/

section Leibniz

variable {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1)))

open DiracWeylSystem

/-- The system of the first `n − 1` Witt pairs on `ℂ[z, zᶜ] ⊗ A`. -/
local notation "T𝔊" => DiracWeylSystem.restrictLast (hPolyDW 𝔊)

theorem restrictLast_zCoord_hPolyDW (j : Fin (k + 1)) :
    (T𝔊).zCoord j = hzMulOp A (X (zlVar (k + 1) j)) := by
  rw [restrictLast_zCoord, zCoord_hPolyDW]; rfl

theorem restrictLast_zcCoord_hPolyDW (j : Fin (k + 1)) :
    (T𝔊).zcCoord j = hzMulOp A (X (zlcVar (k + 1) j)) := by
  rw [restrictLast_zcCoord, zcCoord_hPolyDW]; rfl

theorem restrictLast_dz_hPolyDW (j : Fin (k + 1)) :
    (T𝔊).dz j = hzPolyOp A (zVarDer (zlVar (k + 1) j)) := by
  rw [restrictLast_dz, dz_hPolyDW]

theorem restrictLast_dzc_hPolyDW (j : Fin (k + 1)) :
    (T𝔊).dzc j = hzPolyOp A (zVarDer (zlcVar (k + 1) j)) := by
  rw [restrictLast_dzc, dzc_hPolyDW]

theorem restrictLast_witt_hPolyDW (j : Fin (k + 1)) :
    (T𝔊).witt j = coefOp (𝔊.witt j.castSucc) := by
  rw [restrictLast_witt, hPolyDW_witt]

theorem restrictLast_wittDagger_hPolyDW (j : Fin (k + 1)) :
    (T𝔊).wittDagger j = coefOp (𝔊.wittDagger j.castSucc) := by
  rw [restrictLast_wittDagger, hPolyDW_wittDagger]

variable {𝔊}

theorem witt_hzMulOp_apply (j : Fin (k + 1 + 1)) (F : HZPoly (k + 1 + 1)) (x : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).witt j (hzMulOp A F x) = hzMulOp A F ((hPolyDW 𝔊).witt j x) := by
  rw [hPolyDW_witt, coefOp_hzMulOp_apply]

theorem wittDagger_hzMulOp_apply (j : Fin (k + 1 + 1)) (F : HZPoly (k + 1 + 1))
    (x : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).wittDagger j (hzMulOp A F x) = hzMulOp A F ((hPolyDW 𝔊).wittDagger j x) := by
  rw [hPolyDW_wittDagger, coefOp_hzMulOp_apply]

private theorem restrictLast_hz_hzMulOp (F : HZPoly (k + 1 + 1)) (x : HPoly A (k + 1 + 1)) :
    (T𝔊).hz (hzMulOp A F x) = hzMulOp A F ((T𝔊).hz x) := by
  simp only [hz, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, restrictLast_zCoord_hPolyDW,
    restrictLast_witt_hPolyDW, hzMulOp_apply_apply, coefOp_hzMulOp_apply, mul_comm]

private theorem restrictLast_hzDagger_hzMulOp (F : HZPoly (k + 1 + 1)) (x : HPoly A (k + 1 + 1)) :
    (T𝔊).hzDagger (hzMulOp A F x) = hzMulOp A F ((T𝔊).hzDagger x) := by
  simp only [hzDagger, LinearMap.sum_apply, map_sum, mul_apply_eq_comp,
    restrictLast_zcCoord_hPolyDW, restrictLast_wittDagger_hPolyDW, hzMulOp_apply_apply,
    coefOp_hzMulOp_apply, mul_comm]

/-- `∂̃_z (F x) = F ∂̃_z x + ∑ⱼ 𝔣ⱼ† (∂_{zⱼ} F) x`. -/
private theorem restrictLast_hDirac_hzMulOp (F : HZPoly (k + 1 + 1)) (x : HPoly A (k + 1 + 1)) :
    (T𝔊).hDirac (hzMulOp A F x) = hzMulOp A F ((T𝔊).hDirac x) +
      ∑ j, (T𝔊).wittDagger j (hzMulOp A (pderiv (zlVar (k + 1) j) F) x) := by
  simp only [hDirac, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, restrictLast_dz_hPolyDW,
    hzPolyOp_zVarDer_hzMulOp, map_add, ← Finset.sum_add_distrib, restrictLast_wittDagger_hPolyDW,
    coefOp_hzMulOp_apply]
  exact Finset.sum_congr rfl fun j _ => add_comm _ _

/-- `∂̃_z† (F x) = F ∂̃_z† x + ∑ⱼ 𝔣ⱼ (∂_{zⱼᶜ} F) x`. -/
private theorem restrictLast_hDiracDagger_hzMulOp (F : HZPoly (k + 1 + 1)) (x : HPoly A (k + 1 + 1)) :
    (T𝔊).hDiracDagger (hzMulOp A F x) = hzMulOp A F ((T𝔊).hDiracDagger x) +
      ∑ j, (T𝔊).witt j (hzMulOp A (pderiv (zlcVar (k + 1) j) F) x) := by
  simp only [hDiracDagger, LinearMap.sum_apply, map_sum, mul_apply_eq_comp,
    restrictLast_dzc_hPolyDW, hzPolyOp_zVarDer_hzMulOp, map_add, ← Finset.sum_add_distrib,
    restrictLast_witt_hPolyDW, coefOp_hzMulOp_apply]
  exact Finset.sum_congr rfl fun j _ => add_comm _ _

/-- **Lemma 1, (4), for the operators**: `∂̃_z (F_{a,b,c,d} x) = F_{a,b,c,d} ∂̃_z x −
b(c + 1)/(c + d + n − 1) F_{a,b−1,c+1,d} z̃† x`. -/
private theorem restrictLast_hDirac_hzMulOp_embFactor (a b c d : ℕ) (x : HPoly A (k + 1 + 1)) :
    (T𝔊).hDirac (hzMulOp A (embFactor (k + 1) a b c d) x) =
      hzMulOp A (embFactor (k + 1) a b c d) ((T𝔊).hDirac x) +
        (-((b : ℂ) * (c + 1) / (c + d + (k + 1)))) •
          hzMulOp A (embFactor (k + 1) a (b - 1) (c + 1) d) ((T𝔊).hzDagger x) := by
  rw [restrictLast_hDirac_hzMulOp, ← restrictLast_hzDagger_hzMulOp, hzDagger]
  simp only [pderiv_zlVar_embFactor', hzMulOp_smul, LinearMap.smul_apply, map_smul,
    LinearMap.sum_apply, Finset.smul_sum, mul_apply_eq_comp, restrictLast_zcCoord_hPolyDW,
    hzMulOp_apply_apply]

/-- **Lemma 1, (5), for the operators**: `∂̃_z† (F_{a,b,c,d} x) = F_{a,b,c,d} ∂̃_z† x −
a(d + 1)/(c + d + n − 1) F_{a−1,b,c,d+1} z̃ x`. -/
private theorem restrictLast_hDiracDagger_hzMulOp_embFactor (a b c d : ℕ) (x : HPoly A (k + 1 + 1)) :
    (T𝔊).hDiracDagger (hzMulOp A (embFactor (k + 1) a b c d) x) =
      hzMulOp A (embFactor (k + 1) a b c d) ((T𝔊).hDiracDagger x) +
        (-((a : ℂ) * (d + 1) / (c + d + (k + 1)))) •
          hzMulOp A (embFactor (k + 1) (a - 1) b c (d + 1)) ((T𝔊).hz x) := by
  rw [restrictLast_hDiracDagger_hzMulOp, ← restrictLast_hz_hzMulOp, hz]
  simp only [pderiv_zlcVar_embFactor', hzMulOp_smul, LinearMap.smul_apply, map_smul,
    LinearMap.sum_apply, Finset.smul_sum, mul_apply_eq_comp, restrictLast_zCoord_hPolyDW,
    hzMulOp_apply_apply]

/-- **Lemma 1, (6)**: `∂_{z_n} (F_{a,b,c,d} x) = a F_{a−1,b,c,d} x + F_{a,b,c,d} ∂_{z_n} x`. -/
theorem dz_last_hzMulOp_embFactor (a b c d : ℕ) (x : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).dz (Fin.last (k + 1)) (hzMulOp A (embFactor (k + 1) a b c d) x) =
      (a : ℂ) • hzMulOp A (embFactor (k + 1) (a - 1) b c d) x +
        hzMulOp A (embFactor (k + 1) a b c d) ((hPolyDW 𝔊).dz (Fin.last (k + 1)) x) := by
  rw [dz_hPolyDW, hzPolyOp_zVarDer_hzMulOp, pderiv_zLast_embFactor', hzMulOp_smul,
    LinearMap.smul_apply]

/-- **Lemma 1, (7)**: `∂_{z_nᶜ} (F_{a,b,c,d} x) = b F_{a,b−1,c,d} x + F_{a,b,c,d} ∂_{z_nᶜ} x`. -/
theorem dzc_last_hzMulOp_embFactor (a b c d : ℕ) (x : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (hzMulOp A (embFactor (k + 1) a b c d) x) =
      (b : ℂ) • hzMulOp A (embFactor (k + 1) a (b - 1) c d) x +
        hzMulOp A (embFactor (k + 1) a b c d) ((hPolyDW 𝔊).dzc (Fin.last (k + 1)) x) := by
  rw [dzc_hPolyDW, hzPolyOp_zVarDer_hzMulOp, pderiv_zcLast_embFactor', hzMulOp_smul,
    LinearMap.smul_apply]

/-- **`∂_z` past an embedding factor**: `∂_z (F_{a,b,c,d} x) = F_{a,b,c,d} ∂_z x −
b(c + 1)/(c + d + n − 1) F_{a,b−1,c+1,d} z̃† x + a F_{a−1,b,c,d} 𝔣_n† x`. -/
theorem hDirac_hzMulOp_embFactor (a b c d : ℕ) (x : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).hDirac (hzMulOp A (embFactor (k + 1) a b c d) x) =
      hzMulOp A (embFactor (k + 1) a b c d) ((hPolyDW 𝔊).hDirac x) +
        (-((b : ℂ) * (c + 1) / (c + d + (k + 1)))) •
          hzMulOp A (embFactor (k + 1) a (b - 1) (c + 1) d) ((T𝔊).hzDagger x) +
        (a : ℂ) • hzMulOp A (embFactor (k + 1) (a - 1) b c d)
          ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) x) := by
  rw [hDirac_eq_restrictLast, LinearMap.add_apply, LinearMap.add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, restrictLast_hDirac_hzMulOp_embFactor, dz_last_hzMulOp_embFactor, map_add,
    map_smul, wittDagger_hzMulOp_apply, wittDagger_hzMulOp_apply, map_add]
  abel

/-- **`∂_z†` past an embedding factor**: `∂_z† (F_{a,b,c,d} x) = F_{a,b,c,d} ∂_z† x −
a(d + 1)/(c + d + n − 1) F_{a−1,b,c,d+1} z̃ x + b F_{a,b−1,c,d} 𝔣_n x`. -/
theorem hDiracDagger_hzMulOp_embFactor (a b c d : ℕ) (x : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).hDiracDagger (hzMulOp A (embFactor (k + 1) a b c d) x) =
      hzMulOp A (embFactor (k + 1) a b c d) ((hPolyDW 𝔊).hDiracDagger x) +
        (-((a : ℂ) * (d + 1) / (c + d + (k + 1)))) •
          hzMulOp A (embFactor (k + 1) (a - 1) b c (d + 1)) ((T𝔊).hz x) +
        (b : ℂ) • hzMulOp A (embFactor (k + 1) a (b - 1) c d)
          ((hPolyDW 𝔊).witt (Fin.last (k + 1)) x) := by
  rw [hDiracDagger_eq_restrictLast, LinearMap.add_apply, LinearMap.add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, restrictLast_hDiracDagger_hzMulOp_embFactor, dzc_last_hzMulOp_embFactor,
    map_add, map_smul, witt_hzMulOp_apply, witt_hzMulOp_apply, map_add]
  abel

end Leibniz

end ClassicalAnalysis

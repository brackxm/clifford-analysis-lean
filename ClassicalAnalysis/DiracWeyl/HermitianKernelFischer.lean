/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianDimension

/-!
# The Fischer decompositions of the kernels of `∂_z` and `∂_z†`

[BDeSLS10]: on `ℂ[z, zᶜ] ⊗ A` (`hPolyDW 𝔊`), with `P^{(v)}_{a,b}` the polynomials of bidegree
`(a, b)` on which `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` acts as `r = n − v` (`hPolySpin`, the convention of [BDS10]),
`M^{(v)}_{a,b}` its `h`-monogenics (`hMonSpin`) and `Ker ∂_z`, `Ker ∂_z†` its kernels (`kerDz`,
`kerDzD`):

* **Lemma 1** (`KerRel.comm_N_pow`, `KerRel.comm_ZdZ_pow`, `KerRel.comm_ZZd_pow`), for any `Z`,
  `Z†`, `D`, `A` with `Z² = Z†² = 0`, `{D, Z} = A`, `{D, Z†} = 0`, `[A, Z†] = Z†`:
  `[D, N^j] = j N^{j−1} Z†`, `[D, (Z†Z)^{j+1}] = −N^j Z† A`,
  `[D, (Z Z†)^{j+1}] = N^j Z† (A + j + 1)`,
  `N = Z Z† + Z† Z`; with `(z, z†, ∂_z, E_z + β)` (`DiracWeylSystem.kerRel`) and
  `(z†, z, ∂_z†, E_{zᶜ} + n − β)` (`DiracWeylSystem.kerRelDagger`) these are the six identities;
* **Lemma 2** (`hPolySpin_eq_kerDz_sup`, `hPolySpin_eq_kerDzD_sup`): `P^r_{a,b} = Ker ∂_z ⊕
  z Ker^{r+1}_{a−1,b} ∂_z = Ker ∂_z† ⊕ z† Ker^{r−1}_{a,b−1} ∂_z†`, with the projections
  `∂_z z/(a + r)`, `∂_z† z†/(b + n − r)` (`kerDz_projection`, `kerDzD_projection`);
* **(1)** (`fischerPiece`, `iSup_fischerPiece`, `iSupIndep_fischerPiece`): `P^r_{a,b} = M ⊕
  ⨁ |z|^{2j} z† M^{r−1} ⊕ ⨁ |z|^{2j} z M^{r+1} ⊕ ⨁ (z†z)^{j+1} M^r ⊕ ⨁ (z z†)^{j+1} M^r`, the
  spinor-degree-`r` part of (10) of [BDeSES10] (`|z|^{2j} z = z z† ⋯ z`, `hzWord_true_odd`), for
  `A` with a basis in which the generators are skew; beyond the printed ranges of `j` the pieces
  are `{0}` (`fischerPiece_eq_bot`);
* **Theorem 1** (`iSup_kerDzPiece`, `iSupIndep_kerDzPiece`, `iSup_kerDzDPiece`,
  `iSupIndep_kerDzDPiece`): for `a + r ≠ 0`, `Ker^r_{a,b} ∂_z = M ⊕ ⨁ |z|^{2j} z† M^{r−1} ⊕
  ⨁ |z|^{2j}(z†z + (a − j − 1 + r)/(a + r) z z†) M^r`, and for `b + n − r ≠ 0`,
  `Ker^r_{a,b} ∂_z† = M ⊕ ⨁ |z|^{2j} z M^{r+1} ⊕
  ⨁ |z|^{2j}(z z† + (b − j − 1 + n − r)/(b + n − r) z†z) M^r`,
  by the projections of Lemma 2 applied to the pieces of (1) (`map_fischerPiece_kerDz`,
  `map_fischerPiece_kerDzD`); the pieces lie in the word spaces `𝒲_s` of different lengths, which
  are independent;
* **the Remark** (`kerDz_remark`): `Ker^0 ∂_z = M^0`, `Ker^n ∂_z = P^n`, `Ker^0 ∂_z† = P^0`,
  `Ker^n ∂_z† = M^n`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-! ## Lemma 1: the commutators -/

section Comm

variable {R : Type*} [Ring R] [Algebra ℂ R] {Z Zd D A : R}

/-- The relations used: `Z² = Z†² = 0`, `{D, Z} = A`, `{D, Z†} = 0`, `[A, Z†] = Z†`. -/
structure KerRel (Z Zd D A : R) : Prop where
  Z_sq : Z * Z = 0
  Zd_sq : Zd * Zd = 0
  anti_Z : D * Z + Z * D = A
  anti_Zd : D * Zd + Zd * D = 0
  comm_A : A * Zd = Zd * A + Zd

variable (h : KerRel Z Zd D A)
include h

omit [Algebra ℂ R] in
private theorem KerRel.N_mul_Zd : (Z * Zd + Zd * Z) * Zd = Zd * (Z * Zd + Zd * Z) := by
  rw [add_mul, mul_add, mul_assoc Z Zd Zd, h.Zd_sq, mul_zero, zero_add, ← mul_assoc Zd Zd Z,
    h.Zd_sq, zero_mul, add_zero, mul_assoc]

omit [Algebra ℂ R] in
private theorem KerRel.N_mul_Z : (Z * Zd + Zd * Z) * Z = Z * (Z * Zd + Zd * Z) := by
  rw [add_mul, mul_add, mul_assoc Zd Z Z, h.Z_sq, mul_zero, add_zero, ← mul_assoc Z Z Zd,
    h.Z_sq, zero_mul, zero_add, mul_assoc]

omit [Algebra ℂ R] in
/-- `[D, N] = Z†`. -/
theorem KerRel.comm_N : D * (Z * Zd + Zd * Z) - (Z * Zd + Zd * Z) * D = Zd := by
  have e1 : D * Z = A - Z * D := eq_sub_of_add_eq h.anti_Z
  have e2 : D * Zd = -(Zd * D) := eq_neg_of_add_eq_zero_left h.anti_Zd
  calc D * (Z * Zd + Zd * Z) - (Z * Zd + Zd * Z) * D
      = D * Z * Zd + D * Zd * Z - Z * Zd * D - Zd * Z * D := by noncomm_ring
    _ = (A - Z * D) * Zd + -(Zd * D) * Z - Z * Zd * D - Zd * Z * D := by rw [e1, e2]
    _ = A * Zd - Z * (D * Zd) - Zd * (D * Z) - Z * Zd * D - Zd * Z * D := by noncomm_ring
    _ = Zd := by rw [e1, e2, h.comm_A]; noncomm_ring

/-- **`[D, N^j] = j N^{j−1} Z†`**. -/
theorem KerRel.comm_N_pow (j : ℕ) :
    D * (Z * Zd + Zd * Z) ^ j - (Z * Zd + Zd * Z) ^ j * D =
      (j : ℂ) • ((Z * Zd + Zd * Z) ^ (j - 1) * Zd) := by
  set N := Z * Zd + Zd * Z
  have hN : N * Zd = Zd * N := h.N_mul_Zd
  have hc := h.comm_N
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : N ^ j * Zd = Zd * N ^ j := ((Commute.pow_left hN j)).eq
    rcases j with _ | j
    · simpa using hc
    · calc D * N ^ (j + 1 + 1) - N ^ (j + 1 + 1) * D
          = (D * N ^ (j + 1) - N ^ (j + 1) * D) * N + N ^ (j + 1) * (D * N - N * D) := by
            rw [pow_succ]; noncomm_ring
        _ = ((j + 1 : ℕ) : ℂ) • (N ^ j * Zd) * N + N ^ (j + 1) * Zd := by rw [ih, hc]; simp
        _ = ((j + 1 + 1 : ℕ) : ℂ) • (N ^ (j + 1) * Zd) := by
            rw [smul_mul_assoc, mul_assoc, ← hN, ← mul_assoc, ← pow_succ]
            push_cast
            module

omit [Algebra ℂ R] in
theorem KerRel.ZdZ_pow (j : ℕ) : (Zd * Z) ^ (j + 1) = (Z * Zd + Zd * Z) ^ j * (Zd * Z) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have key : (Zd * Z) * (Zd * Z) = (Z * Zd + Zd * Z) * (Zd * Z) := by
      rw [add_mul, mul_assoc Z Zd (Zd * Z), ← mul_assoc Zd Zd Z, h.Zd_sq, zero_mul, mul_zero,
        zero_add]
    rw [pow_succ (Zd * Z), ih, mul_assoc, key, ← mul_assoc, ← pow_succ]

omit [Algebra ℂ R] in
theorem KerRel.ZZd_pow (j : ℕ) : (Z * Zd) ^ (j + 1) = (Z * Zd + Zd * Z) ^ j * (Z * Zd) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have key : (Z * Zd) * (Z * Zd) = (Z * Zd + Zd * Z) * (Z * Zd) := by
      rw [add_mul, mul_assoc Zd Z (Z * Zd), ← mul_assoc Z Z Zd, h.Z_sq, zero_mul, mul_zero,
        add_zero]
    rw [pow_succ (Z * Zd), ih, mul_assoc, key, ← mul_assoc, ← pow_succ]

/-- **`[D, (Z†Z)^{j+1}] = −N^j Z† A`**. -/
theorem KerRel.comm_ZdZ_pow (j : ℕ) :
    D * (Zd * Z) ^ (j + 1) - (Zd * Z) ^ (j + 1) * D = -((Z * Zd + Zd * Z) ^ j * Zd * A) := by
  set N := Z * Zd + Zd * Z
  have e1 : D * Z = A - Z * D := eq_sub_of_add_eq h.anti_Z
  have e2 : D * Zd = -(Zd * D) := eq_neg_of_add_eq_zero_left h.anti_Zd
  have hc := h.comm_N_pow j
  rw [h.ZdZ_pow j]
  calc D * (N ^ j * (Zd * Z)) - N ^ j * (Zd * Z) * D
      = (D * N ^ j - N ^ j * D) * (Zd * Z) + N ^ j * (D * Zd * Z - Zd * Z * D) := by
        noncomm_ring
    _ = (j : ℂ) • (N ^ (j - 1) * Zd) * (Zd * Z) + N ^ j * (-(Zd * D) * Z - Zd * Z * D) := by
        rw [hc, e2]
    _ = -(N ^ j * Zd * A) := by
        rw [smul_mul_assoc, mul_assoc, ← mul_assoc Zd Zd, h.Zd_sq, zero_mul, mul_zero, smul_zero,
          zero_add, neg_mul, mul_assoc Zd D, e1]
        noncomm_ring

/-- **`[D, (Z Z†)^{j+1}] = N^j Z† (A + j + 1)`**. -/
theorem KerRel.comm_ZZd_pow (j : ℕ) :
    D * (Z * Zd) ^ (j + 1) - (Z * Zd) ^ (j + 1) * D =
      (Z * Zd + Zd * Z) ^ j * Zd * (A + ((j + 1 : ℕ) : ℂ) • 1) := by
  set N := Z * Zd + Zd * Z
  have e1 : D * Z = A - Z * D := eq_sub_of_add_eq h.anti_Z
  have e2 : D * Zd = -(Zd * D) := eq_neg_of_add_eq_zero_left h.anti_Zd
  have hN : N * Zd = Zd * N := h.N_mul_Zd
  have hc := h.comm_N_pow j
  have hZdZZd : Zd * (Z * Zd) = N * Zd := by
    rw [hN]; simp only [N, mul_add, ← mul_assoc, h.Zd_sq, zero_mul, add_zero]
  rw [h.ZZd_pow j]
  calc D * (N ^ j * (Z * Zd)) - N ^ j * (Z * Zd) * D
      = (D * N ^ j - N ^ j * D) * (Z * Zd) + N ^ j * (D * Z * Zd - Z * Zd * D) := by
        noncomm_ring
    _ = (j : ℂ) • (N ^ (j - 1) * Zd) * (Z * Zd) + N ^ j * ((A - Z * D) * Zd - Z * Zd * D) := by
        rw [hc, e1]
    _ = (j : ℂ) • (N ^ (j - 1) * (Zd * (Z * Zd))) + N ^ j * (A * Zd - Z * (D * Zd + Zd * D)) := by
        rw [smul_mul_assoc, mul_assoc]; noncomm_ring
    _ = (Z * Zd + Zd * Z) ^ j * Zd * (A + ((j + 1 : ℕ) : ℂ) • 1) := by
        rw [hZdZZd, h.anti_Zd, mul_zero, sub_zero, h.comm_A]
        rcases j with _ | j
        · simp only [Nat.cast_zero, zero_smul, pow_zero, one_mul, zero_add, Nat.cast_one, one_smul]
          rw [mul_add, mul_one]
        · rw [show j + 1 - 1 = j by omega, ← mul_assoc, ← pow_succ]
          push_cast
          simp only [mul_add, mul_smul_comm, mul_one, mul_assoc]
          module

end Comm

/-! ## The relations in a Hermitean Dirac–Weyl system -/

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- `(z, z†, ∂_z, E_z + β)` satisfy the relations: `{∂_z, z} = A = E_z + β`. -/
theorem kerRel : KerRel S.hz S.hzDagger S.hDirac (S.spinEuler + S.hEuler) where
  Z_sq := S.hz_mul_hz
  Zd_sq := S.hzDagger_mul_hzDagger
  anti_Z := by rw [add_comm]; exact S.hz_mul_hDirac_add
  anti_Zd := by rw [add_comm]; exact S.hzDagger_mul_hDirac_add
  comm_A := by rw [add_mul, S.spinEuler_mul_hzDagger, S.hEuler_mul_hzDagger, mul_add]; abel

/-- `(z†, z, ∂_z†, E_{zᶜ} + n − β)` satisfy the relations: `{∂_z†, z†} = B = E_{zᶜ} + n − β`. -/
theorem kerRelDagger :
    KerRel S.hzDagger S.hz S.hDiracDagger (((n : R) - S.spinEuler) + S.hEulerDagger) where
  Z_sq := S.hzDagger_mul_hzDagger
  Zd_sq := S.hz_mul_hz
  anti_Z := by rw [add_comm]; exact S.hzDagger_mul_hDiracDagger_add
  anti_Zd := by rw [add_comm]; exact S.hz_mul_hDiracDagger_add
  comm_A := by
    have h1 : (n : R) * S.hz = S.hz * (n : R) := (Nat.cast_commute n _).eq
    rw [add_mul, sub_mul, S.spinEuler_mul_hz, S.hEulerDagger_mul_hz, h1, mul_add, mul_sub]
    abel

/-- **Lemma 1, the six commutators**, `A = E_z + β`, `B = E_{zᶜ} + n − β`:
`[∂_z, |z|^{2j}] = j |z|^{2(j−1)} z†`, `[∂_z, (z†z)^{j+1}] = −|z|^{2j} z† A`,
`[∂_z, (z z†)^{j+1}] = |z|^{2j} z† (A + j + 1)`, `[∂_z†, |z|^{2j}] = j |z|^{2(j−1)} z`,
`[∂_z†, (z z†)^{j+1}] = −|z|^{2j} z B`, `[∂_z†, (z†z)^{j+1}] = |z|^{2j} z (B + j + 1)`. -/
theorem kerRel_comm (j : ℕ) :
    S.hDirac * S.hNormSq ^ j - S.hNormSq ^ j * S.hDirac =
        (j : ℂ) • (S.hNormSq ^ (j - 1) * S.hzDagger) ∧
      S.hDirac * (S.hzDagger * S.hz) ^ (j + 1) - (S.hzDagger * S.hz) ^ (j + 1) * S.hDirac =
        -(S.hNormSq ^ j * S.hzDagger * (S.spinEuler + S.hEuler)) ∧
      S.hDirac * (S.hz * S.hzDagger) ^ (j + 1) - (S.hz * S.hzDagger) ^ (j + 1) * S.hDirac =
        S.hNormSq ^ j * S.hzDagger * (S.spinEuler + S.hEuler + ((j + 1 : ℕ) : ℂ) • 1) ∧
      S.hDiracDagger * S.hNormSq ^ j - S.hNormSq ^ j * S.hDiracDagger =
        (j : ℂ) • (S.hNormSq ^ (j - 1) * S.hz) ∧
      S.hDiracDagger * (S.hz * S.hzDagger) ^ (j + 1) -
          (S.hz * S.hzDagger) ^ (j + 1) * S.hDiracDagger =
        -(S.hNormSq ^ j * S.hz * (((n : R) - S.spinEuler) + S.hEulerDagger)) ∧
      S.hDiracDagger * (S.hzDagger * S.hz) ^ (j + 1) -
          (S.hzDagger * S.hz) ^ (j + 1) * S.hDiracDagger =
        S.hNormSq ^ j * S.hz *
          (((n : R) - S.spinEuler) + S.hEulerDagger + ((j + 1 : ℕ) : ℂ) • 1) := by
  have h1 := S.kerRel
  have h2 := S.kerRelDagger
  rw [← S.hz_mul_hzDagger_add]
  refine ⟨h1.comm_N_pow j, h1.comm_ZdZ_pow j, h1.comm_ZZd_pow j, ?_, ?_, ?_⟩ <;>
    rw [add_comm (S.hz * S.hzDagger)]
  · exact h2.comm_N_pow j
  · exact h2.comm_ZdZ_pow j
  · exact h2.comm_ZZd_pow j

end DiracWeylSystem

/-! ## The projections of a kernel -/

section Proj

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {Z Zd D A : Module.End ℂ M}
  (h : KerRel Z Zd D A)
include h

/-- `D (N^j Z† m) = 0` for `D m = 0`. -/
private theorem KerRel.D_N_pow_Zd {m : M} (hm : D m = 0) (j : ℕ) :
    D (((Z * Zd + Zd * Z) ^ j * Zd) m) = 0 := by
  have e := LinearMap.congr_fun (h.comm_N_pow j) (Zd m)
  have e2 := LinearMap.congr_fun h.anti_Zd m
  have hZdZd : Zd (Zd m) = 0 := by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun h.Zd_sq m
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.zero_apply, hm, map_zero, add_zero, hZdZd, smul_zero] at e e2
  rw [e2, map_zero, sub_zero] at e
  rw [mul_apply_eq_comp]
  exact e

/-- **The projection `Π = c⁻¹ D Z`** fixes a `D`-free vector on which `A = c`. -/
theorem KerRel.proj_of_ker {c : ℂ} (hc : c ≠ 0) {p : M} (hA : A p = c • p) (hD : D p = 0) :
    (c⁻¹ • (D * Z)) p = p := by
  have e := LinearMap.congr_fun h.anti_Z p
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hD, map_zero, add_zero] at e
  rw [LinearMap.smul_apply, mul_apply_eq_comp, e, hA, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem KerRel.proj_N_pow_Z (c : ℂ) (m : M) (j : ℕ) :
    (c⁻¹ • (D * Z)) (((Z * Zd + Zd * Z) ^ j * Z) m) = 0 := by
  have hc : Z * (Z * Zd + Zd * Z) ^ j = (Z * Zd + Zd * Z) ^ j * Z :=
    ((Commute.pow_right h.N_mul_Z.symm j)).eq
  have e : D * Z * ((Z * Zd + Zd * Z) ^ j * Z) = 0 := by
    rw [mul_assoc, ← mul_assoc Z, hc, mul_assoc, h.Z_sq, mul_zero, mul_zero]
  rw [LinearMap.smul_apply, ← mul_apply_eq_comp, e, LinearMap.zero_apply, smul_zero]

private theorem KerRel.proj_ZZd_pow (c : ℂ) (m : M) (j : ℕ) :
    (c⁻¹ • (D * Z)) (((Z * Zd) ^ (j + 1)) m) = 0 := by
  have e : D * Z * (Z * Zd) ^ (j + 1) = 0 := by
    rw [pow_succ', mul_assoc, ← mul_assoc Z (Z * Zd), ← mul_assoc Z Z, h.Z_sq, zero_mul, zero_mul,
      mul_zero]
  rw [LinearMap.smul_apply, ← mul_apply_eq_comp, e, LinearMap.zero_apply, smul_zero]

/-- `Π (Z†Z)^{j+1} m = N^j (Z†Z + (c'/c) Z Z†) m` for `D m = 0`, `A m = c' m`, where `A = c` on
`(Z†Z)^{j+1} m`. -/
private theorem KerRel.proj_ZdZ_pow {c c' : ℂ} (hc : c ≠ 0) {m : M} (hm : D m = 0) (hA : A m = c' • m)
    (j : ℕ) (hAu : A (((Zd * Z) ^ (j + 1)) m) = c • ((Zd * Z) ^ (j + 1)) m) :
    (c⁻¹ • (D * Z)) (((Zd * Z) ^ (j + 1)) m) =
      ((Z * Zd + Zd * Z) ^ j * (Zd * Z + (c' / c) • (Z * Zd))) m := by
  set N := Z * Zd + Zd * Z
  have e := LinearMap.congr_fun h.anti_Z (((Zd * Z) ^ (j + 1)) m)
  have ec := LinearMap.congr_fun (h.comm_ZdZ_pow j) m
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, hm, map_zero, sub_zero,
    LinearMap.neg_apply, LinearMap.add_apply] at e ec
  have hZN : Z * N ^ j = N ^ j * Z := ((Commute.pow_right h.N_mul_Z.symm j)).eq
  have hZND : Z (D (((Zd * Z) ^ (j + 1)) m)) = -(c' • (N ^ j * (Z * Zd)) m) := by
    have : D (((Zd * Z) ^ (j + 1)) m) = -(c' • (N ^ j * Zd) m) := by
      rw [ec, hA, map_smul, map_smul, mul_apply_eq_comp]
    rw [this, map_neg, map_smul, ← mul_apply_eq_comp, ← mul_assoc, hZN, mul_assoc]
  have hu : ((Zd * Z) ^ (j + 1)) m = (N ^ j * (Zd * Z)) m := by rw [h.ZdZ_pow j]
  rw [LinearMap.smul_apply, mul_apply_eq_comp, ← sub_eq_of_eq_add e.symm, hAu, hZND, hu,
    mul_add, LinearMap.add_apply, mul_smul_comm, LinearMap.smul_apply, sub_neg_eq_add, smul_add,
    smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul, inv_mul_eq_div]

end Proj

/-! ## Lemma 2 and the Remark on `ℂ[z, zᶜ] ⊗ A` -/

section Poly

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **`Ker^r_{a,b} ∂_z`**, `r = n − v`: the polynomials of `P^{(v)}_{a,b}` killed by `∂_z`. -/
def kerDz (a b v : ℤ) : Submodule ℂ (HPoly A n) :=
  hPolySpin 𝔊 a b v ⊓ LinearMap.ker (hPolyDW 𝔊).hDirac

/-- **`Ker^r_{a,b} ∂_z†`**, `r = n − v`. -/
def kerDzD (a b v : ℤ) : Submodule ℂ (HPoly A n) :=
  hPolySpin 𝔊 a b v ⊓ LinearMap.ker (hPolyDW 𝔊).hDiracDagger

variable {𝔊}

/-- `A = E_z + β` is `a + n − v` on `P^{(v)}_{a,b}`. -/
theorem kerA_apply {a b v : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b v) :
    ((hPolyDW 𝔊).spinEuler + (hPolyDW 𝔊).hEuler) f = ((a : ℂ) + n - v) • f := by
  obtain ⟨hh, he⟩ := (mem_hPolySpin 𝔊).1 hf
  rw [LinearMap.add_apply, he, hEuler_hPolyDW_of_mem 𝔊 hh, ← add_smul]
  congr 1; ring

/-- `B = E_{zᶜ} + n − β` is `b + v` on `P^{(v)}_{a,b}`. -/
theorem kerB_apply {a b v : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b v) :
    (((n : Module.End ℂ (HPoly A n)) - (hPolyDW 𝔊).spinEuler) + (hPolyDW 𝔊).hEulerDagger) f =
      ((b : ℂ) + v) • f := by
  obtain ⟨hh, he⟩ := (mem_hPolySpin 𝔊).1 hf
  rw [LinearMap.add_apply, LinearMap.sub_apply, he, hEulerDagger_hPolyDW_of_mem 𝔊 hh,
    natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, ← sub_smul, ← add_smul]
  congr 1; ring

private theorem eq_zero_of_hPolySpin' {a b v : ℤ} {x : HPoly A n} (hx : x ∈ hPolySpin 𝔊 a b v)
    (h : a < 0 ∨ b < 0 ∨ v < 0 ∨ (n : ℤ) < v) : x = 0 :=
  eq_zero_of_hPolySpin 𝔊 hx h

/-- **[BDeSLS10, Lemma 2]**: `P^{(v)}_{a,b} = Ker ∂_z ⊕ z Ker^{(v−1)}_{a−1,b} ∂_z`. -/
theorem hPolySpin_eq_kerDz_sup (a b v : ℤ) :
    hPolySpin 𝔊 a b v = kerDz 𝔊 a b v ⊔ (kerDz 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz ∧
      Disjoint (kerDz 𝔊 a b v) ((kerDz 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz) := by
  set S := hPolyDW 𝔊
  have hR := S.kerRel
  refine ⟨le_antisymm (fun x hx => ?_) (sup_le inf_le_left ?_), Submodule.disjoint_def.2 ?_⟩
  · by_cases hc : (a : ℂ) + n - v = 0
    · have hc' : a + n - v = 0 := by exact_mod_cast hc
      refine Submodule.mem_sup_left ⟨hx, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      by_cases ha : a = 0
      · exact eq_zero_of_hPolySpin 𝔊 (hDirac_mem_hPolySpin 𝔊 hx) (by omega)
      · rw [eq_zero_of_hPolySpin 𝔊 hx (by omega), map_zero]
    have e := LinearMap.congr_fun hR.anti_Z x
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, kerA_apply hx] at e
    have hx' : x = ((a : ℂ) + n - v)⁻¹ • S.hDirac (S.hz x) +
        S.hz (((a : ℂ) + n - v)⁻¹ • S.hDirac x) := by
      rw [map_smul, ← smul_add, e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hx']
    refine Submodule.add_mem_sup ⟨Submodule.smul_mem _ _ ?_, ?_⟩ ⟨_, ⟨Submodule.smul_mem _ _
      (by simpa using hDirac_mem_hPolySpin 𝔊 hx), ?_⟩, rfl⟩
    · simpa using hDirac_mem_hPolySpin 𝔊 (hz_mem_hPolySpin 𝔊 hx)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hDirac_hDirac_apply 𝔊, smul_zero]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hDirac_hDirac_apply 𝔊, smul_zero]
  · rintro _ ⟨y, hy, rfl⟩
    simpa using hz_mem_hPolySpin 𝔊 hy.1
  · rintro x hx ⟨q, hq, rfl⟩
    have e := LinearMap.congr_fun hR.anti_Z q
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mem_ker.1 hq.2,
      map_zero, add_zero] at e
    rw [kerA_apply hq.1, LinearMap.mem_ker.1 hx.2] at e
    by_cases hc : ((a - 1 : ℤ) : ℂ) + n - ((v - 1 : ℤ) : ℂ) = 0
    · have hc' : a - 1 + n - (v - 1) = 0 := by exact_mod_cast hc
      by_cases ha : a = 0
      · rw [eq_zero_of_hPolySpin 𝔊 hq.1 (by omega), map_zero]
      · exact eq_zero_of_hPolySpin 𝔊 hx.1 (by omega)
    · rw [(smul_eq_zero.1 e.symm).resolve_left hc, map_zero]

/-- **[BDeSLS10, Lemma 2]**, the projection: for `a + n − v ≠ 0` (`a + r ≠ 0`),
`P = ∂_z z/(a + r)` maps `P^{(v)}_{a,b}` onto `Ker ∂_z`, with `1 − P` onto `z Ker ∂_z`. -/
theorem kerDz_projection {a b v : ℤ} (hc : (a : ℂ) + n - v ≠ 0) {x : HPoly A n}
    (hx : x ∈ hPolySpin 𝔊 a b v) :
    ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz x) ∈ kerDz 𝔊 a b v ∧
      x - ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz x) ∈
        (kerDz 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz ∧
      (x ∈ kerDz 𝔊 a b v →
        ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz x) = x) := by
  set S := hPolyDW 𝔊
  have e := LinearMap.congr_fun S.kerRel.anti_Z x
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, kerA_apply hx] at e
  refine ⟨⟨Submodule.smul_mem _ _ (by simpa using hDirac_mem_hPolySpin 𝔊 (hz_mem_hPolySpin 𝔊 hx)),
    by rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hDirac_hDirac_apply 𝔊, smul_zero]⟩,
    ⟨((a : ℂ) + n - v)⁻¹ • S.hDirac x, ⟨Submodule.smul_mem _ _
      (by simpa using hDirac_mem_hPolySpin 𝔊 hx), by rw [SetLike.mem_coe, LinearMap.mem_ker,
        map_smul, hDirac_hDirac_apply 𝔊, smul_zero]⟩, ?_⟩, fun hk => ?_⟩
  · rw [map_smul, eq_sub_iff_add_eq, ← smul_add, add_comm (S.hz _), e, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · rw [LinearMap.mem_ker.1 hk.2, map_zero, add_zero] at e
    rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **[BDeSLS10, Lemma 2]**: `P^{(v)}_{a,b} = Ker ∂_z† ⊕ z† Ker^{(v+1)}_{a,b−1} ∂_z†`. -/
theorem hPolySpin_eq_kerDzD_sup (a b v : ℤ) :
    hPolySpin 𝔊 a b v = kerDzD 𝔊 a b v ⊔ (kerDzD 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger ∧
      Disjoint (kerDzD 𝔊 a b v) ((kerDzD 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger) := by
  set S := hPolyDW 𝔊
  have hR := S.kerRelDagger
  refine ⟨le_antisymm (fun x hx => ?_) (sup_le inf_le_left ?_), Submodule.disjoint_def.2 ?_⟩
  · by_cases hc : (b : ℂ) + v = 0
    · have hc' : b + v = 0 := by exact_mod_cast hc
      refine Submodule.mem_sup_left ⟨hx, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      by_cases hb : b = 0
      · exact eq_zero_of_hPolySpin 𝔊 (hDiracDagger_mem_hPolySpin 𝔊 hx) (by omega)
      · rw [eq_zero_of_hPolySpin 𝔊 hx (by omega), map_zero]
    have e := LinearMap.congr_fun hR.anti_Z x
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, kerB_apply hx] at e
    have hx' : x = ((b : ℂ) + v)⁻¹ • S.hDiracDagger (S.hzDagger x) +
        S.hzDagger (((b : ℂ) + v)⁻¹ • S.hDiracDagger x) := by
      rw [map_smul, ← smul_add, e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hx']
    refine Submodule.add_mem_sup ⟨Submodule.smul_mem _ _ ?_, ?_⟩ ⟨_, ⟨Submodule.smul_mem _ _
      (by simpa using hDiracDagger_mem_hPolySpin 𝔊 hx), ?_⟩, rfl⟩
    · simpa using hDiracDagger_mem_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 hx)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hDiracDagger_hDiracDagger_apply 𝔊,
        smul_zero]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hDiracDagger_hDiracDagger_apply 𝔊,
        smul_zero]
  · rintro _ ⟨y, hy, rfl⟩
    simpa using hzDagger_mem_hPolySpin 𝔊 hy.1
  · rintro x hx ⟨q, hq, rfl⟩
    have e := LinearMap.congr_fun hR.anti_Z q
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mem_ker.1 hq.2,
      map_zero, add_zero] at e
    rw [kerB_apply hq.1, LinearMap.mem_ker.1 hx.2] at e
    by_cases hc : ((b - 1 : ℤ) : ℂ) + ((v + 1 : ℤ) : ℂ) = 0
    · have hc' : b - 1 + (v + 1) = 0 := by exact_mod_cast hc
      by_cases hb : b = 0
      · rw [eq_zero_of_hPolySpin 𝔊 hq.1 (by omega), map_zero]
      · exact eq_zero_of_hPolySpin 𝔊 hx.1 (by omega)
    · rw [(smul_eq_zero.1 e.symm).resolve_left hc, map_zero]

/-- **[BDeSLS10, Lemma 2]**, the projection `P† = ∂_z† z†/(b + n − r)`, `b + v ≠ 0`. -/
theorem kerDzD_projection {a b v : ℤ} (hc : (b : ℂ) + v ≠ 0) {x : HPoly A n}
    (hx : x ∈ hPolySpin 𝔊 a b v) :
    ((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger x) ∈ kerDzD 𝔊 a b v ∧
      x - ((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger x) ∈
        (kerDzD 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger ∧
      (x ∈ kerDzD 𝔊 a b v →
        ((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger x) = x) := by
  set S := hPolyDW 𝔊
  have e := LinearMap.congr_fun S.kerRelDagger.anti_Z x
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, kerB_apply hx] at e
  refine ⟨⟨Submodule.smul_mem _ _
    (by simpa using hDiracDagger_mem_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 hx)),
    by rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hDiracDagger_hDiracDagger_apply 𝔊,
      smul_zero]⟩,
    ⟨((b : ℂ) + v)⁻¹ • S.hDiracDagger x, ⟨Submodule.smul_mem _ _
      (by simpa using hDiracDagger_mem_hPolySpin 𝔊 hx), by rw [SetLike.mem_coe,
        LinearMap.mem_ker, map_smul, hDiracDagger_hDiracDagger_apply 𝔊, smul_zero]⟩, ?_⟩,
    fun hk => ?_⟩
  · rw [map_smul, eq_sub_iff_add_eq, ← smul_add, add_comm (S.hzDagger _), e, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · rw [LinearMap.mem_ker.1 hk.2, map_zero, add_zero] at e
    rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **[BDeSLS10, Remark]**: `Ker^0 ∂_z = M^0`, `Ker^n ∂_z = P^n`, `Ker^0 ∂_z† = P^0`,
`Ker^n ∂_z† = M^n` (`r = 0, n` are `v = n, 0`). -/
theorem kerDz_remark (a b : ℤ) :
    kerDz 𝔊 a b n = hMonSpin 𝔊 a b n ∧ kerDz 𝔊 a b 0 = hPolySpin 𝔊 a b 0 ∧
      kerDzD 𝔊 a b n = hPolySpin 𝔊 a b n ∧ kerDzD 𝔊 a b 0 = hMonSpin 𝔊 a b 0 := by
  refine ⟨le_antisymm (fun x hx => ?_) (fun x hx => ?_), le_antisymm inf_le_left
    (fun x hx => ⟨hx, ?_⟩), le_antisymm inf_le_left (fun x hx => ⟨hx, ?_⟩),
    le_antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
  · exact (mem_hMonSpin 𝔊).2 ⟨hx.1, hx.2, eq_zero_of_hPolySpin 𝔊
      (hDiracDagger_mem_hPolySpin 𝔊 hx.1) (by omega)⟩
  · obtain ⟨h1, h2, -⟩ := (mem_hMonSpin 𝔊).1 hx; exact ⟨h1, h2⟩
  · exact eq_zero_of_hPolySpin 𝔊 (hDirac_mem_hPolySpin 𝔊 hx) (by omega)
  · exact eq_zero_of_hPolySpin 𝔊 (hDiracDagger_mem_hPolySpin 𝔊 hx) (by omega)
  · exact (mem_hMonSpin 𝔊).2 ⟨hx.1, eq_zero_of_hPolySpin 𝔊
      (hDirac_mem_hPolySpin 𝔊 hx.1) (by omega), hx.2⟩
  · obtain ⟨h1, -, h3⟩ := (mem_hMonSpin 𝔊).1 hx; exact ⟨h1, h3⟩

end Poly

/-! ## (1): the Fischer decomposition of `P^r_{a,b}` -/

section Fischer

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **Splitting off an eigenvalue**: if each `pᵢ` lies in `W ≤ E_μ` or in an eigenspace `E_c`,
`c ≠ μ`, then `(⨆ pᵢ) ∩ E_μ ≤ W`. -/
theorem iSup_inf_eigenspace_le {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    {ι : Type*} (p : ι → Submodule ℂ V) {W : Submodule ℂ V} {μ : ℂ}
    (hW : W ≤ Module.End.eigenspace f μ)
    (h : ∀ i, p i ≤ W ∨ ∃ c, c ≠ μ ∧ p i ≤ Module.End.eigenspace f c) :
    (⨆ i, p i) ⊓ Module.End.eigenspace f μ ≤ W := by
  have hle : ⨆ i, p i ≤ W ⊔ ⨆ (c : ℂ) (_ : c ≠ μ), Module.End.eigenspace f c := by
    refine iSup_le fun i => ?_
    rcases h i with h | ⟨c, hc, h⟩
    · exact le_sup_of_le_left h
    · exact le_sup_of_le_right (le_iSup₂_of_le c hc h)
  rintro x ⟨hx, hμ⟩
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 (hle hx)
  have hz' : z ∈ Module.End.eigenspace f μ := by
    have := sub_mem hμ (hW hw); rwa [add_sub_cancel_left] at this
  have h0 : z = 0 := Submodule.disjoint_def.1
    ((iSupIndep_def.1 (Module.End.eigenspaces_iSupIndep f)) μ) z hz' hz
  rw [h0, add_zero]; exact hw

/-- `w_{2j+1}^{(1)} = z z† z ⋯ z = |z|^{2j} z`. -/
theorem hzWord_true_odd (j : ℕ) :
    hzWord 𝔊 true (2 * j + 1) = (hPolyDW 𝔊).hNormSq ^ j * (hPolyDW 𝔊).hz := by
  have hR := (hPolyDW 𝔊).kerRel
  rw [← (hPolyDW 𝔊).hz_mul_hzDagger_add]
  set Z := (hPolyDW 𝔊).hz
  set Zd := (hPolyDW 𝔊).hzDagger
  have hc : Commute (Z * Zd) (Z * Zd + Zd * Z) :=
    (Commute.mul_left hR.N_mul_Z.symm hR.N_mul_Zd.symm)
  induction j with
  | zero => simp [hzWord, Z]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, hzWord, hzWord, ih]
    calc Z * (Zd * ((Z * Zd + Zd * Z) ^ j * Z)) = Z * Zd * (Z * Zd + Zd * Z) ^ j * Z := by
          simp only [mul_assoc]
      _ = (Z * Zd + Zd * Z) ^ j * (Z * (Z * Zd + Zd * Z)) := by
          rw [(hc.pow_right j).eq]; simp only [mul_add, ← mul_assoc, hR.Z_sq, zero_mul, zero_add]
      _ = (Z * Zd + Zd * Z) ^ (j + 1) * Z := by rw [← hR.N_mul_Z, pow_succ, mul_assoc]

/-- `w_{2j+1}^{(2)} = z† z z† ⋯ z† = |z|^{2j} z†`. -/
theorem hzWord_false_odd (j : ℕ) :
    hzWord 𝔊 false (2 * j + 1) = (hPolyDW 𝔊).hNormSq ^ j * (hPolyDW 𝔊).hzDagger := by
  have hR := (hPolyDW 𝔊).kerRel
  rw [← (hPolyDW 𝔊).hz_mul_hzDagger_add]
  set Z := (hPolyDW 𝔊).hz
  set Zd := (hPolyDW 𝔊).hzDagger
  have hc : Commute (Zd * Z) (Z * Zd + Zd * Z) :=
    (Commute.mul_left hR.N_mul_Zd.symm hR.N_mul_Z.symm)
  induction j with
  | zero => simp [hzWord, Zd]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, hzWord, hzWord, ih]
    calc Zd * (Z * ((Z * Zd + Zd * Z) ^ j * Zd)) = Zd * Z * (Z * Zd + Zd * Z) ^ j * Zd := by
          simp only [mul_assoc]
      _ = (Z * Zd + Zd * Z) ^ j * (Zd * (Z * Zd + Zd * Z)) := by
          rw [(hc.pow_right j).eq]; simp only [mul_add, ← mul_assoc, hR.Zd_sq, zero_mul, add_zero]
      _ = (Z * Zd + Zd * Z) ^ (j + 1) * Zd := by rw [← hR.N_mul_Zd, pow_succ, mul_assoc]

theorem mem_hPolySpin_of_eq {a b v a' b' v' : ℤ} {f : HPoly A n} (h : f ∈ hPolySpin 𝔊 a b v)
    (ha : a = a') (hb : b = b') (hv : v = v') : f ∈ hPolySpin 𝔊 a' b' v' := by
  subst ha hb hv; exact h

theorem hNormSq_apply_eq (f : HPoly A n) :
    (hPolyDW 𝔊).hNormSq f =
      (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hzDagger f) + (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hz f) := by
  rw [← (hPolyDW 𝔊).hz_mul_hzDagger_add, LinearMap.add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]

theorem hNormSq_pow_mem_hPolySpin {a b v : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b v)
    (j : ℕ) : ((hPolyDW 𝔊).hNormSq ^ j) f ∈ hPolySpin 𝔊 (a + j) (b + j) v := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, hNormSq_apply_eq]
    refine add_mem (mem_hPolySpin_of_eq 𝔊 (hz_mem_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 ih))
      ?_ ?_ ?_) (mem_hPolySpin_of_eq 𝔊 (hzDagger_mem_hPolySpin 𝔊 (hz_mem_hPolySpin 𝔊 ih))
      ?_ ?_ ?_) <;> push_cast <;> ring

/-- **The pieces of (1)** in `P^{(v)}_{a,b}` (`r = n − v`): `none` is `M^{(v)}_{a,b}`,
`(false, false, j)` is `|z|^{2j} z† M^{(v+1)}_{a−j,b−j−1}`, `(false, true, j)` is
`|z|^{2j} z M^{(v−1)}_{a−j−1,b−j}`, `(true, false, j)` is `(z†z)^{j+1} M^{(v)}_{a−j−1,b−j−1}` and
`(true, true, j)` is `(z z†)^{j+1} M^{(v)}_{a−j−1,b−j−1}`. -/
def fischerPiece (a b v : ℤ) : Option (Bool × Bool × ℕ) → Submodule ℂ (HPoly A n)
  | none => hMonSpin 𝔊 a b v
  | some (false, false, j) => (hMonSpin 𝔊 (a - j) (b - j - 1) (v + 1)).map
      ((hPolyDW 𝔊).hNormSq ^ j * (hPolyDW 𝔊).hzDagger)
  | some (false, true, j) => (hMonSpin 𝔊 (a - j - 1) (b - j) (v - 1)).map
      ((hPolyDW 𝔊).hNormSq ^ j * (hPolyDW 𝔊).hz)
  | some (true, false, j) => (hMonSpin 𝔊 (a - j - 1) (b - j - 1) v).map
      (((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ^ (j + 1))
  | some (true, true, j) => (hMonSpin 𝔊 (a - j - 1) (b - j - 1) v).map
      (((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ^ (j + 1))

private theorem pow_hzDagger_hz_eq (j : ℕ) :
    ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ^ (j + 1) =
      (hPolyDW 𝔊).hNormSq ^ j * ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) := by
  rw [← (hPolyDW 𝔊).hz_mul_hzDagger_add]; exact (hPolyDW 𝔊).kerRel.ZdZ_pow j

private theorem pow_hz_hzDagger_eq (j : ℕ) :
    ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ^ (j + 1) =
      (hPolyDW 𝔊).hNormSq ^ j * ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) := by
  rw [← (hPolyDW 𝔊).hz_mul_hzDagger_add]; exact (hPolyDW 𝔊).kerRel.ZZd_pow j

/-- Each piece of (1) lies in `P^{(v)}_{a,b}`. -/
theorem fischerPiece_le (a b v : ℤ) (i : Option (Bool × Bool × ℕ)) :
    fischerPiece 𝔊 a b v i ≤ hPolySpin 𝔊 a b v := by
  rcases i with _ | ⟨_ | _, _ | _, j⟩
  · exact hMonSpin_le 𝔊 a b v
  all_goals
    rintro _ ⟨m, hm, rfl⟩
    have hp := hMonSpin_le 𝔊 _ _ _ hm
  · rw [mul_apply_eq_comp]
    exact mem_hPolySpin_of_eq 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 hp) j)
      (by ring) (by ring) (by ring)
  · rw [mul_apply_eq_comp]
    exact mem_hPolySpin_of_eq 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊 (hz_mem_hPolySpin 𝔊 hp) j)
      (by ring) (by ring) (by ring)
  · rw [pow_hzDagger_hz_eq, mul_apply_eq_comp, mul_apply_eq_comp]
    exact mem_hPolySpin_of_eq 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊
      (hzDagger_mem_hPolySpin 𝔊 (hz_mem_hPolySpin 𝔊 hp)) j) (by ring) (by ring) (by ring)
  · rw [pow_hz_hzDagger_eq, mul_apply_eq_comp, mul_apply_eq_comp]
    exact mem_hPolySpin_of_eq 𝔊 (hNormSq_pow_mem_hPolySpin 𝔊
      (hz_mem_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 hp)) j) (by ring) (by ring) (by ring)

/-- `M_{k,l}` with `β = j` is `M^{(n−j)}_{k,l}`. -/
private theorem hMonPoly_inf_eigenspace (k l : ℤ) (j : ℕ) :
    hMonPoly 𝔊 k l ⊓ Module.End.eigenspace (hPolyDW 𝔊).spinEuler (j : ℂ) =
      hMonSpin 𝔊 k l (n - j) := by
  rw [hMonSpin]; congr 2; push_cast; ring

private theorem hPolyWordPiece_zero (a b : ℤ) (j : ℕ) :
    hPolyWordPiece 𝔊 a b 0 true j = fischerPiece 𝔊 a b (n - j) none := by
  unfold hPolyWordPiece
  rw [ite_eq_right_iff.2 (fun h => absurd h (by simp)), hMonPoly_inf_eigenspace]
  simp [fischerPiece, hzWord, hzWordDeg, Module.End.one_eq_id]

private theorem hPolyWordPiece_true_odd (a b : ℤ) (p j : ℕ) :
    hPolyWordPiece 𝔊 a b (2 * p + 1) true j =
      fischerPiece 𝔊 a b (n - j + 1) (some (false, true, p)) := by
  unfold hPolyWordPiece
  rw [ite_eq_right_iff.2 (fun h => absurd h (by simp)), hMonPoly_inf_eigenspace, hzWord_true_odd]
  simp only [fischerPiece, hzWordDeg]
  congr 2 <;> omega

private theorem hPolyWordPiece_false_odd (a b : ℤ) (p j : ℕ) :
    hPolyWordPiece 𝔊 a b (2 * p + 1) false j =
      fischerPiece 𝔊 a b (n - j - 1) (some (false, false, p)) := by
  unfold hPolyWordPiece
  rw [ite_eq_right_iff.2 (fun h => absurd h (by simp)), hMonPoly_inf_eigenspace, hzWord_false_odd]
  simp only [fischerPiece, hzWordDeg]
  congr 2 <;> omega

private theorem hPolyWordPiece_false_even (a b : ℤ) (p j : ℕ) :
    hPolyWordPiece 𝔊 a b (2 * (p + 1)) false j =
      fischerPiece 𝔊 a b (n - j) (some (true, false, p)) := by
  unfold hPolyWordPiece
  rw [ite_eq_right_iff.2 (fun h => absurd h (by simp)), hMonPoly_inf_eigenspace,
    hzWord_false_two_mul]
  simp only [fischerPiece, hzWordDeg]
  congr 2 <;> omega

private theorem hPolyWordPiece_true_even (a b : ℤ) (p j : ℕ) :
    hPolyWordPiece 𝔊 a b (2 * (p + 1)) true j =
      fischerPiece 𝔊 a b (n - j) (some (true, true, p)) := by
  unfold hPolyWordPiece
  rw [ite_eq_right_iff.2 (fun h => absurd h (by simp)), hMonPoly_inf_eigenspace,
    hzWord_true_two_mul]
  simp only [fischerPiece, hzWordDeg]
  congr 2 <;> omega

/-- A piece of (1) for the spinor degree `v'` lies in `⨆ᵢ` the pieces for `v` or in an eigenspace
of `β` other than `n − v`. -/
private theorem fischerPiece_le_or {a b v v' : ℤ} {U : Submodule ℂ (HPoly A n)}
    {i : Option (Bool × Bool × ℕ)} (hU : U = fischerPiece 𝔊 a b v' i) :
    U ≤ ⨆ i, fischerPiece 𝔊 a b v i ∨
      ∃ c, c ≠ (n : ℂ) - v ∧ U ≤ Module.End.eigenspace (hPolyDW 𝔊).spinEuler c := by
  by_cases hv : v' = v
  · subst hv hU; exact Or.inl (le_iSup _ i)
  · refine Or.inr ⟨(n : ℂ) - v', fun e => hv ?_, hU ▸ (fischerPiece_le 𝔊 a b v' i).trans
      inf_le_right⟩
    have : ((v' : ℤ) : ℂ) = (v : ℂ) := by linear_combination -e
    exact_mod_cast this

variable {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner bA (𝔊.G a * x) y = -basisInner bA x (𝔊.G a * y))
include hG

/-- **(1) spans**: `P^{(v)}_{a,b} = ∑` the pieces of (1). -/
theorem iSup_fischerPiece [FiniteDimensional ℂ A] (a b v : ℤ) :
    ⨆ i, fischerPiece 𝔊 a b v i = hPolySpin 𝔊 a b v := by
  refine le_antisymm (iSup_le (fischerPiece_le 𝔊 a b v)) ?_
  rw [hPolySpin, ← iSup_hPolyWordPiece 𝔊 bA hG a b]
  refine iSup_inf_eigenspace_le _ _
    (iSup_le fun i => (fischerPiece_le 𝔊 a b v i).trans inf_le_right) fun x => ?_
  obtain ⟨s, bb, j⟩ := x
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · rcases p with _ | p
    · cases bb
      · exact Or.inl (by simp [hPolyWordPiece])
      · exact fischerPiece_le_or 𝔊 (hPolyWordPiece_zero 𝔊 a b j)
    · cases bb
      · exact fischerPiece_le_or 𝔊 (hPolyWordPiece_false_even 𝔊 a b p j)
      · exact fischerPiece_le_or 𝔊 (hPolyWordPiece_true_even 𝔊 a b p j)
  · cases bb
    · exact fischerPiece_le_or 𝔊 (hPolyWordPiece_false_odd 𝔊 a b p j)
    · exact fischerPiece_le_or 𝔊 (hPolyWordPiece_true_odd 𝔊 a b p j)

omit hG in
variable (n) in
/-- The word piece of (10) containing each piece of (1). -/
def fischerIdx (v : ℤ) : Option (Bool × Bool × ℕ) → ℕ × Bool × ℕ
  | none => (0, true, ((n : ℤ) - v).toNat)
  | some (false, false, j) => (2 * j + 1, false, ((n : ℤ) - (v + 1)).toNat)
  | some (false, true, j) => (2 * j + 1, true, ((n : ℤ) - (v - 1)).toNat)
  | some (true, false, j) => (2 * (j + 1), false, ((n : ℤ) - v).toNat)
  | some (true, true, j) => (2 * (j + 1), true, ((n : ℤ) - v).toNat)

omit hG in
private theorem fischerIdx_injective (v : ℤ) : Function.Injective (fischerIdx n v) := by
  intro i i' h
  rcases i with _ | ⟨_ | _, _ | _, j⟩ <;> rcases i' with _ | ⟨_ | _, _ | _, j'⟩ <;>
    simp [fischerIdx] at h ⊢ <;> omega

omit hG in
theorem fischerPiece_le_hPolyWordPiece (a b v : ℤ) (i : Option (Bool × Bool × ℕ)) :
    fischerPiece 𝔊 a b v i ≤ hPolyWordPiece 𝔊 a b (fischerIdx n v i).1 (fischerIdx n v i).2.1
      (fischerIdx n v i).2.2 := by
  rcases i with _ | ⟨_ | _, _ | _, j⟩
  · by_cases hw : v ≤ n
    · rw [fischerIdx, hPolyWordPiece_zero, Int.toNat_of_nonneg (by omega), sub_sub_cancel]
    · simp only [fischerPiece]; rw [hMonSpin_eq_bot 𝔊 (by omega)]; exact bot_le
  · by_cases hw : v + 1 ≤ n
    · rw [fischerIdx, hPolyWordPiece_false_odd, Int.toNat_of_nonneg (by omega)]
      exact le_of_eq (by congr 1; ring)
    · simp only [fischerPiece]; rw [hMonSpin_eq_bot 𝔊 (by omega), Submodule.map_bot]; exact bot_le
  · by_cases hw : v - 1 ≤ n
    · rw [fischerIdx, hPolyWordPiece_true_odd, Int.toNat_of_nonneg (by omega)]
      exact le_of_eq (by congr 1; ring)
    · simp only [fischerPiece]; rw [hMonSpin_eq_bot 𝔊 (by omega), Submodule.map_bot]; exact bot_le
  · by_cases hw : v ≤ n
    · rw [fischerIdx, hPolyWordPiece_false_even, Int.toNat_of_nonneg (by omega), sub_sub_cancel]
    · simp only [fischerPiece]; rw [hMonSpin_eq_bot 𝔊 (by omega), Submodule.map_bot]; exact bot_le
  · by_cases hw : v ≤ n
    · rw [fischerIdx, hPolyWordPiece_true_even, Int.toNat_of_nonneg (by omega), sub_sub_cancel]
    · simp only [fischerPiece]; rw [hMonSpin_eq_bot 𝔊 (by omega), Submodule.map_bot]; exact bot_le

/-- **(1) is direct**: the pieces of (1) are independent. -/
theorem iSupIndep_fischerPiece (a b v : ℤ) : iSupIndep (fischerPiece 𝔊 a b v) :=
  ((iSupIndep_hPolyWordPiece 𝔊 bA hG a b).comp (fischerIdx_injective v)).mono
    (fischerPiece_le_hPolyWordPiece 𝔊 a b v)

omit hG in
/-- **The printed ranges of (1)**: the pieces with `j` beyond `min(a, b − 1)`, `min(a − 1, b)`,
`min(a − 1, b − 1)` are `{0}`. -/
theorem fischerPiece_eq_bot (a b v : ℤ) (j : ℕ) :
    (min a (b - 1) < j → fischerPiece 𝔊 a b v (some (false, false, j)) = ⊥) ∧
    (min (a - 1) b < j → fischerPiece 𝔊 a b v (some (false, true, j)) = ⊥) ∧
    (min (a - 1) (b - 1) < j → fischerPiece 𝔊 a b v (some (true, false, j)) = ⊥) ∧
    (min (a - 1) (b - 1) < j → fischerPiece 𝔊 a b v (some (true, true, j)) = ⊥) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [fischerPiece] <;>
    rw [hMonSpin_eq_bot 𝔊 (by omega), Submodule.map_bot]

end Fischer


/-! ## Theorem 1: the decompositions of `Ker^r_{a,b} ∂_z` and `Ker^r_{a,b} ∂_z†` -/

section Kernel

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **The pieces of Theorem 1 (i)** in `Ker^{(v)}_{a,b} ∂_z` (`r = n − v`): `none` is
`M^{(v)}_{a,b}`, `(false, j)` is `|z|^{2j} z† M^{(v+1)}_{a−j,b−j−1}` and `(true, j)` is
`|z|^{2j}(z†z + (a − j − 1 + r)/(a + r) z z†) M^{(v)}_{a−j−1,b−j−1}`. -/
def kerDzPiece (a b v : ℤ) : Option (Bool × ℕ) → Submodule ℂ (HPoly A n)
  | none => hMonSpin 𝔊 a b v
  | some (false, j) => (hMonSpin 𝔊 (a - j) (b - j - 1) (v + 1)).map
      ((hPolyDW 𝔊).hNormSq ^ j * (hPolyDW 𝔊).hzDagger)
  | some (true, j) => (hMonSpin 𝔊 (a - j - 1) (b - j - 1) v).map
      ((hPolyDW 𝔊).hNormSq ^ j * ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz +
        (((a : ℂ) - j - 1 + n - v) / ((a : ℂ) + n - v)) •
          ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger)))

/-- **The pieces of Theorem 1 (ii)** in `Ker^{(v)}_{a,b} ∂_z†` (`r = n − v`): `none` is
`M^{(v)}_{a,b}`, `(false, j)` is `|z|^{2j} z M^{(v−1)}_{a−j−1,b−j}` and `(true, j)` is
`|z|^{2j}(z z† + (b − j − 1 + n − r)/(b + n − r) z†z) M^{(v)}_{a−j−1,b−j−1}`. -/
def kerDzDPiece (a b v : ℤ) : Option (Bool × ℕ) → Submodule ℂ (HPoly A n)
  | none => hMonSpin 𝔊 a b v
  | some (false, j) => (hMonSpin 𝔊 (a - j - 1) (b - j) (v - 1)).map
      ((hPolyDW 𝔊).hNormSq ^ j * (hPolyDW 𝔊).hz)
  | some (true, j) => (hMonSpin 𝔊 (a - j - 1) (b - j - 1) v).map
      ((hPolyDW 𝔊).hNormSq ^ j * ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger +
        (((b : ℂ) - j - 1 + v) / ((b : ℂ) + v)) •
          ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz)))

/-- The coefficient of Theorem 1 (i) in the paper's `r`: `(a − j − 1 + r)/(a + r)`. -/
theorem kerDzPiece_sub (a b r : ℤ) (j : ℕ) :
    kerDzPiece 𝔊 a b (n - r) (some (true, j)) =
      (hMonSpin 𝔊 (a - j - 1) (b - j - 1) (n - r)).map
        ((hPolyDW 𝔊).hNormSq ^ j * ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz +
          (((a : ℂ) - j - 1 + r) / ((a : ℂ) + r)) • ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger))) := by
  simp only [kerDzPiece]
  congr 4; push_cast; ring

/-- The coefficient of Theorem 1 (ii) in the paper's `r`: `(b − j − 1 + n − r)/(b + n − r)`. -/
theorem kerDzDPiece_sub (a b r : ℤ) (j : ℕ) :
    kerDzDPiece 𝔊 a b (n - r) (some (true, j)) =
      (hMonSpin 𝔊 (a - j - 1) (b - j - 1) (n - r)).map
        ((hPolyDW 𝔊).hNormSq ^ j * ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger +
          (((b : ℂ) - j - 1 + n - r) / ((b : ℂ) + n - r)) •
            ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz))) := by
  simp only [kerDzDPiece]
  congr 4; push_cast; ring

/-- **The printed ranges of Theorem 1**: the pieces with `j` beyond `min(a, b − 1)`,
`min(a − 1, b)`, `min(a − 1, b − 1)` are `{0}`. -/
theorem kerDzPiece_eq_bot (a b v : ℤ) (j : ℕ) :
    (min a (b - 1) < j → kerDzPiece 𝔊 a b v (some (false, j)) = ⊥) ∧
    (min (a - 1) (b - 1) < j → kerDzPiece 𝔊 a b v (some (true, j)) = ⊥) ∧
    (min (a - 1) b < j → kerDzDPiece 𝔊 a b v (some (false, j)) = ⊥) ∧
    (min (a - 1) (b - 1) < j → kerDzDPiece 𝔊 a b v (some (true, j)) = ⊥) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [kerDzPiece, kerDzDPiece] <;>
    rw [hMonSpin_eq_bot 𝔊 (by omega), Submodule.map_bot]

private theorem map_map_eq {U : Submodule ℂ (HPoly A n)} {T T' P : Module.End ℂ (HPoly A n)}
    (h : ∀ m ∈ U, P (T m) = T' m) : (U.map T).map P = U.map T' := by
  ext x
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨m, hm, (h m hm).symm⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨T m, ⟨m, hm, rfl⟩, h m hm⟩

private theorem map_map_eq_bot {U : Submodule ℂ (HPoly A n)} {T P : Module.End ℂ (HPoly A n)}
    (h : ∀ m ∈ U, P (T m) = 0) : (U.map T).map P = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  exact (Submodule.mem_bot ℂ).2 (h m hm)

private theorem map_eq_self {U : Submodule ℂ (HPoly A n)} {P : Module.End ℂ (HPoly A n)}
    (h : ∀ m ∈ U, P m = m) : U.map P = U := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩; rw [h m hm]; exact hm
  · intro hx; exact ⟨x, hx, h x hx⟩

theorem hNormSq_eq_add : (hPolyDW 𝔊).hNormSq =
    (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger + (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz :=
  (hPolyDW 𝔊).hz_mul_hzDagger_add.symm

theorem hNormSq_eq_add' : (hPolyDW 𝔊).hNormSq =
    (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz + (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger :=
  (hNormSq_eq_add 𝔊).trans (add_comm _ _)

variable {a b v : ℤ}

/-- **Lemma 2**: `Ker^{(v)}_{a,b} ∂_z = P(P^{(v)}_{a,b})`, `P = ∂_z z/(a + r)`. -/
theorem kerDz_eq_map (hc : (a : ℂ) + n - v ≠ 0) :
    kerDz 𝔊 a b v = (hPolySpin 𝔊 a b v).map
      (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) := by
  refine le_antisymm (fun x hx => ⟨x, hx.1, ?_⟩) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.smul_apply, mul_apply_eq_comp]; exact (kerDz_projection hc hx).1
  · rw [LinearMap.smul_apply, mul_apply_eq_comp]; exact (kerDz_projection hc hx.1).2.2 hx

/-- **Lemma 2**: `Ker^{(v)}_{a,b} ∂_z† = P†(P^{(v)}_{a,b})`, `P† = ∂_z† z†/(b + n − r)`. -/
theorem kerDzD_eq_map (hc : (b : ℂ) + v ≠ 0) :
    kerDzD 𝔊 a b v = (hPolySpin 𝔊 a b v).map
      (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) := by
  refine le_antisymm (fun x hx => ⟨x, hx.1, ?_⟩) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.smul_apply, mul_apply_eq_comp]; exact (kerDzD_projection hc hx).1
  · rw [LinearMap.smul_apply, mul_apply_eq_comp]; exact (kerDzD_projection hc hx.1).2.2 hx

/-- **The proof of Theorem 1 (i)**: `P` fixes `M` and `|z|^{2j} z† M`, kills `|z|^{2j} z M` and
`(z z†)^{j+1} M`, and sends `(z†z)^{j+1} M` to `|z|^{2j}(z†z + (a − j − 1 + r)/(a + r) z z†) M`. -/
theorem map_fischerPiece_kerDz (hc : (a : ℂ) + n - v ≠ 0) (j : ℕ) :
    (fischerPiece 𝔊 a b v none).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) = kerDzPiece 𝔊 a b v none ∧
    (fischerPiece 𝔊 a b v (some (false, false, j))).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) =
      kerDzPiece 𝔊 a b v (some (false, j)) ∧
    (fischerPiece 𝔊 a b v (some (false, true, j))).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) = ⊥ ∧
    (fischerPiece 𝔊 a b v (some (true, false, j))).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) =
      kerDzPiece 𝔊 a b v (some (true, j)) ∧
    (fischerPiece 𝔊 a b v (some (true, true, j))).map
        (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac * (hPolyDW 𝔊).hz)) = ⊥ := by
  set S := hPolyDW 𝔊
  have hR := S.kerRel
  refine ⟨map_eq_self fun m hm => ?_, map_map_eq fun m hm => ?_, map_map_eq_bot fun m hm => ?_,
    map_map_eq fun m hm => ?_, map_map_eq_bot fun m hm => ?_⟩
  · obtain ⟨hp, hD, -⟩ := (mem_hMonSpin 𝔊).1 hm
    exact hR.proj_of_ker hc (kerA_apply hp) hD
  · obtain ⟨-, hD, -⟩ := (mem_hMonSpin 𝔊).1 hm
    have hx : (S.hNormSq ^ j * S.hzDagger) m ∈ hPolySpin 𝔊 a b v :=
      fischerPiece_le 𝔊 a b v (some (false, false, j)) ⟨m, hm, rfl⟩
    refine hR.proj_of_ker hc (kerA_apply hx) ?_
    rw [hNormSq_eq_add]; exact hR.D_N_pow_Zd hD j
  · rw [hNormSq_eq_add]; exact hR.proj_N_pow_Z _ m j
  · obtain ⟨hp, hD, -⟩ := (mem_hMonSpin 𝔊).1 hm
    have hx : ((S.hzDagger * S.hz) ^ (j + 1)) m ∈ hPolySpin 𝔊 a b v :=
      fischerPiece_le 𝔊 a b v (some (true, false, j)) ⟨m, hm, rfl⟩
    have hA : (S.spinEuler + S.hEuler) m = ((a : ℂ) - j - 1 + n - v) • m := by
      rw [kerA_apply hp]; congr 1; push_cast; ring
    rw [hR.proj_ZdZ_pow hc hD hA j (kerA_apply hx), hNormSq_eq_add]
  · exact hR.proj_ZZd_pow _ m j

/-- **The proof of Theorem 1 (ii)**: `P†` fixes `M` and `|z|^{2j} z M`, kills `|z|^{2j} z† M` and
`(z†z)^{j+1} M`, and sends `(z z†)^{j+1} M` to
`|z|^{2j}(z z† + (b − j − 1 + n − r)/(b + n − r) z†z) M`. -/
theorem map_fischerPiece_kerDzD (hc : (b : ℂ) + v ≠ 0) (j : ℕ) :
    (fischerPiece 𝔊 a b v none).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) =
      kerDzDPiece 𝔊 a b v none ∧
    (fischerPiece 𝔊 a b v (some (false, true, j))).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) =
      kerDzDPiece 𝔊 a b v (some (false, j)) ∧
    (fischerPiece 𝔊 a b v (some (false, false, j))).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) = ⊥ ∧
    (fischerPiece 𝔊 a b v (some (true, true, j))).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) =
      kerDzDPiece 𝔊 a b v (some (true, j)) ∧
    (fischerPiece 𝔊 a b v (some (true, false, j))).map
        (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hzDagger)) = ⊥ := by
  set S := hPolyDW 𝔊
  have hR := S.kerRelDagger
  refine ⟨map_eq_self fun m hm => ?_, map_map_eq fun m hm => ?_, map_map_eq_bot fun m hm => ?_,
    map_map_eq fun m hm => ?_, map_map_eq_bot fun m hm => ?_⟩
  · obtain ⟨hp, -, hD⟩ := (mem_hMonSpin 𝔊).1 hm
    exact hR.proj_of_ker hc (kerB_apply hp) hD
  · obtain ⟨-, -, hD⟩ := (mem_hMonSpin 𝔊).1 hm
    have hx : (S.hNormSq ^ j * S.hz) m ∈ hPolySpin 𝔊 a b v :=
      fischerPiece_le 𝔊 a b v (some (false, true, j)) ⟨m, hm, rfl⟩
    refine hR.proj_of_ker hc (kerB_apply hx) ?_
    rw [hNormSq_eq_add']; exact hR.D_N_pow_Zd hD j
  · rw [hNormSq_eq_add']; exact hR.proj_N_pow_Z _ m j
  · obtain ⟨hp, -, hD⟩ := (mem_hMonSpin 𝔊).1 hm
    have hx : ((S.hz * S.hzDagger) ^ (j + 1)) m ∈ hPolySpin 𝔊 a b v :=
      fischerPiece_le 𝔊 a b v (some (true, true, j)) ⟨m, hm, rfl⟩
    have hA : (((n : Module.End ℂ (HPoly A n)) - S.spinEuler) + S.hEulerDagger) m =
        ((b : ℂ) - j - 1 + v) • m := by
      rw [kerB_apply hp]; congr 1; push_cast; ring
    rw [hR.proj_ZdZ_pow hc hD hA j (kerB_apply hx), hNormSq_eq_add']
  · exact hR.proj_ZZd_pow _ m j

variable {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner bA (𝔊.G a * x) y = -basisInner bA x (𝔊.G a * y))

include hG in
/-- **Theorem 1 (i) spans**: for `a + r ≠ 0`, `Ker^r_{a,b} ∂_z = ∑` the pieces. -/
theorem iSup_kerDzPiece [FiniteDimensional ℂ A] (hc : (a : ℂ) + n - v ≠ 0) :
    ⨆ i, kerDzPiece 𝔊 a b v i = kerDz 𝔊 a b v := by
  rw [kerDz_eq_map 𝔊 hc, ← iSup_fischerPiece 𝔊 bA hG, Submodule.map_iSup]
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun i => ?_)
  · rcases i with _ | ⟨_ | _, j⟩
    · exact le_iSup_of_le none (map_fischerPiece_kerDz 𝔊 hc 0).1.ge
    · exact le_iSup_of_le (some (false, false, j)) (map_fischerPiece_kerDz 𝔊 hc j).2.1.ge
    · exact le_iSup_of_le (some (true, false, j)) (map_fischerPiece_kerDz 𝔊 hc j).2.2.2.1.ge
  · rcases i with _ | ⟨_ | _, _ | _, j⟩
    · exact (map_fischerPiece_kerDz 𝔊 hc 0).1.le.trans (le_iSup _ none)
    · exact (map_fischerPiece_kerDz 𝔊 hc j).2.1.le.trans (le_iSup _ _)
    · exact (map_fischerPiece_kerDz 𝔊 hc j).2.2.1.le.trans bot_le
    · exact (map_fischerPiece_kerDz 𝔊 hc j).2.2.2.1.le.trans (le_iSup _ _)
    · exact (map_fischerPiece_kerDz 𝔊 hc j).2.2.2.2.le.trans bot_le

include hG in
/-- **Theorem 1 (ii) spans**: for `b + n − r ≠ 0`, `Ker^r_{a,b} ∂_z† = ∑` the pieces. -/
theorem iSup_kerDzDPiece [FiniteDimensional ℂ A] (hc : (b : ℂ) + v ≠ 0) :
    ⨆ i, kerDzDPiece 𝔊 a b v i = kerDzD 𝔊 a b v := by
  rw [kerDzD_eq_map 𝔊 hc, ← iSup_fischerPiece 𝔊 bA hG, Submodule.map_iSup]
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun i => ?_)
  · rcases i with _ | ⟨_ | _, j⟩
    · exact le_iSup_of_le none (map_fischerPiece_kerDzD 𝔊 hc 0).1.ge
    · exact le_iSup_of_le (some (false, true, j)) (map_fischerPiece_kerDzD 𝔊 hc j).2.1.ge
    · exact le_iSup_of_le (some (true, true, j)) (map_fischerPiece_kerDzD 𝔊 hc j).2.2.2.1.ge
  · rcases i with _ | ⟨_ | _, _ | _, j⟩
    · exact (map_fischerPiece_kerDzD 𝔊 hc 0).1.le.trans (le_iSup _ none)
    · exact (map_fischerPiece_kerDzD 𝔊 hc j).2.2.1.le.trans bot_le
    · exact (map_fischerPiece_kerDzD 𝔊 hc j).2.1.le.trans (le_iSup _ _)
    · exact (map_fischerPiece_kerDzD 𝔊 hc j).2.2.2.2.le.trans bot_le
    · exact (map_fischerPiece_kerDzD 𝔊 hc j).2.2.2.1.le.trans (le_iSup _ _)

private theorem hNormSq_pow_mem_hzWordSpace {s : ℕ} {x : HPoly A n} (hx : x ∈ hzWordSpace 𝔊 s) (j : ℕ) :
    ((hPolyDW 𝔊).hNormSq ^ j) x ∈ hzWordSpace 𝔊 (s + 2 * j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, hNormSq_apply_eq, show s + 2 * (j + 1) = s + 2 * j + 1 + 1 by
      ring]
    exact add_mem (hz_mem_hzWordSpace 𝔊 (hzDagger_mem_hzWordSpace 𝔊 ih))
      (hzDagger_mem_hzWordSpace 𝔊 (hz_mem_hzWordSpace 𝔊 ih))

/-- The length of the words in a piece of Theorem 1. -/
def kerIdx : Option (Bool × ℕ) → ℕ
  | none => 0
  | some (false, j) => 1 + 2 * j
  | some (true, j) => 2 + 2 * j

private theorem kerIdx_injective : Function.Injective kerIdx := by
  intro i i' h
  rcases i with _ | ⟨_ | _, j⟩ <;> rcases i' with _ | ⟨_ | _, j'⟩ <;>
    simp [kerIdx] at h ⊢ <;> omega

private theorem hMonSpin_le_hzWordSpace (k l w : ℤ) : hMonSpin 𝔊 k l w ≤ hzWordSpace 𝔊 0 :=
  fun _ hm => ⟨((mem_hMonSpin 𝔊).1 hm).2.1, ((mem_hMonSpin 𝔊).1 hm).2.2⟩

theorem kerDzPiece_le_hzWordSpace (a b v : ℤ) (i : Option (Bool × ℕ)) :
    kerDzPiece 𝔊 a b v i ≤ hzWordSpace 𝔊 (kerIdx i) ∧
      kerDzDPiece 𝔊 a b v i ≤ hzWordSpace 𝔊 (kerIdx i) := by
  rcases i with _ | ⟨_ | _, j⟩
  · exact ⟨hMonSpin_le_hzWordSpace 𝔊 _ _ _, hMonSpin_le_hzWordSpace 𝔊 _ _ _⟩
  · refine ⟨?_, ?_⟩ <;> rintro _ ⟨m, hm, rfl⟩ <;> rw [mul_apply_eq_comp]
    · exact hNormSq_pow_mem_hzWordSpace 𝔊
        (hzDagger_mem_hzWordSpace 𝔊 (hMonSpin_le_hzWordSpace 𝔊 _ _ _ hm)) j
    · exact hNormSq_pow_mem_hzWordSpace 𝔊
        (hz_mem_hzWordSpace 𝔊 (hMonSpin_le_hzWordSpace 𝔊 _ _ _ hm)) j
  · refine ⟨?_, ?_⟩ <;> rintro _ ⟨m, hm, rfl⟩ <;>
      rw [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        mul_apply_eq_comp] <;>
      refine hNormSq_pow_mem_hzWordSpace 𝔊 (add_mem ?_ (Submodule.smul_mem _ _ ?_)) j
    · exact hzDagger_mem_hzWordSpace 𝔊 (hz_mem_hzWordSpace 𝔊 (hMonSpin_le_hzWordSpace 𝔊 _ _ _ hm))
    · exact hz_mem_hzWordSpace 𝔊 (hzDagger_mem_hzWordSpace 𝔊 (hMonSpin_le_hzWordSpace 𝔊 _ _ _ hm))
    · exact hz_mem_hzWordSpace 𝔊 (hzDagger_mem_hzWordSpace 𝔊 (hMonSpin_le_hzWordSpace 𝔊 _ _ _ hm))
    · exact hzDagger_mem_hzWordSpace 𝔊 (hz_mem_hzWordSpace 𝔊 (hMonSpin_le_hzWordSpace 𝔊 _ _ _ hm))

include hG in
/-- **Theorem 1 (i) is direct**: the pieces of `Ker^r_{a,b} ∂_z` are independent. -/
theorem iSupIndep_kerDzPiece (a b v : ℤ) : iSupIndep (kerDzPiece 𝔊 a b v) :=
  ((iSupIndep_hzWordSpace 𝔊 bA hG).comp kerIdx_injective).mono fun i =>
    (kerDzPiece_le_hzWordSpace 𝔊 a b v i).1

include hG in
/-- **Theorem 1 (ii) is direct**: the pieces of `Ker^r_{a,b} ∂_z†` are independent. -/
theorem iSupIndep_kerDzDPiece (a b v : ℤ) : iSupIndep (kerDzDPiece 𝔊 a b v) :=
  ((iSupIndep_hzWordSpace 𝔊 bA hG).comp kerIdx_injective).mono fun i =>
    (kerDzPiece_le_hzWordSpace 𝔊 a b v i).2

end Kernel


/-! ## The statements in the paper's spinor degree `r = n − v` -/

section SpinorDegree

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {𝔊 : CliffordGens A (n + n)}

/-- **`A p = (a + r) p`** for `p ∈ P^r_{a,b}`. -/
theorem kerA_apply_sub {a b r : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b (n - r)) :
    ((hPolyDW 𝔊).spinEuler + (hPolyDW 𝔊).hEuler) f = ((a : ℂ) + r) • f := by
  rw [kerA_apply hf]; congr 1; push_cast; ring

/-- **`B p = (b + n − r) p`** for `p ∈ P^r_{a,b}`. -/
theorem kerB_apply_sub {a b r : ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 a b (n - r)) :
    (((n : Module.End ℂ (HPoly A n)) - (hPolyDW 𝔊).spinEuler) + (hPolyDW 𝔊).hEulerDagger) f =
      ((b : ℂ) + n - r) • f := by
  rw [kerB_apply hf]; congr 1; push_cast; ring

theorem natCast_add_sub_ne_zero {a r : ℕ} (hr : 1 ≤ r) :
    (((a : ℤ) : ℂ) + n - (((n : ℤ) - r : ℤ) : ℂ)) ≠ 0 := by
  have : ((a + r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : a + r ≠ 0)
  convert this using 1; push_cast; ring

private theorem natCast_add_sub_ne_zero' {b r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n - 1) :
    (((b : ℤ) : ℂ) + (((n : ℤ) - r : ℤ) : ℂ)) ≠ 0 := by
  have : ((b + (n - r) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : b + (n - r) ≠ 0)
  convert this using 1; push_cast [Nat.cast_sub (by omega : r ≤ n)]; ring

variable (𝔊) {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner bA (𝔊.G a * x) y = -basisInner bA x (𝔊.G a * y))
include hG

/-- **Theorem 1 (i)** for `1 ≤ r ≤ n − 1`: `Ker^r_{a,b} ∂_z` is the direct sum of the pieces. -/
theorem kerDz_eq_iSup [FiniteDimensional ℂ A] (a b r : ℕ) (hr : 1 ≤ r) :
    ⨆ i, kerDzPiece 𝔊 a b (n - r) i = kerDz 𝔊 a b (n - r) ∧
      iSupIndep (kerDzPiece 𝔊 a b (n - r)) :=
  ⟨iSup_kerDzPiece 𝔊 bA hG (natCast_add_sub_ne_zero hr), iSupIndep_kerDzPiece 𝔊 bA hG _ _ _⟩

/-- **Theorem 1 (ii)** for `1 ≤ r ≤ n − 1`: `Ker^r_{a,b} ∂_z†` is the direct sum of the pieces. -/
theorem kerDzD_eq_iSup [FiniteDimensional ℂ A] (a b r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n - 1) :
    ⨆ i, kerDzDPiece 𝔊 a b (n - r) i = kerDzD 𝔊 a b (n - r) ∧
      iSupIndep (kerDzDPiece 𝔊 a b (n - r)) :=
  ⟨iSup_kerDzDPiece 𝔊 bA hG (natCast_add_sub_ne_zero' hr hrn),
    iSupIndep_kerDzDPiece 𝔊 bA hG _ _ _⟩

end SpinorDegree

end ClassicalAnalysis

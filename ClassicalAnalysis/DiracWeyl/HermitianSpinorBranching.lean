/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSpinorRestrict

/-!
# The branching of the bihomogeneous `h`-monogenics for `U(n) ↓ U(n − 1)`

[BDeSL15, §4]: on the `A`-valued polynomials `ℂ[z, zᶜ] ⊗ A` in `n = k + 2` variables
(`HPoly A (k + 1 + 1)`, the Hermitean Dirac–Weyl system `hPolyDW 𝔊`), the first `n − 1` Witt pairs
form a Dirac–Weyl system of their own (`DiracWeylSystem.restrictLast`), whose `z̃`, `z̃†`, `∂̃_z`,
`∂̃_z†`, `β̃` are the paper's `z̲`, `z̲†`, `∂_{z̲}`, `∂_{z̲}†` and the spin-Euler operator of `S_{n−1}`.
`M^{n−1,s}_{c,d}` is read inside the same space (`brSub`): the polynomials of bidegree `(c, d)`
independent of `z_n`, `z_nᶜ`, killed by `𝔣_n` (values in `S_{n−1}`), `h`-monogenic for the first
`n − 1` pairs, with `β̃ = s`.

* `hDirac_hzMulOp_embFactor`, `hDiracDagger_hzMulOp_embFactor` — `∂_z`, `∂_z†` past an embedding
  factor, Lemma 1 without conditions (`HermitianSpinorRestrict.lean`);
* `brX`, `brXd` — the embedding factors `X^{n,r,r}_{a,b,c,d}`, `X^{n,r,r−1}_{a,b,c,d}` of
  Proposition 6, as operators;
* `brX_mem`, `brXd_mem` — **Proposition 6**: they map `M^{n−1,r}_{c,d}`, `M^{n−1,r−1}_{c,d}` into
  `M^{n,r}_{a,b}`, by Lemma 2;
* `dz_last_brX`, `dzc_last_brX` — `∂_{z_n} X_{a,b,c,d} = a X_{a−1,b,c,d}`,
  `∂_{z_nᶜ} X_{a,b,c,d} = b X_{a,b−1,c,d}`, whence Proposition 8 (i)–(ii);
* `brX_independent`, `brX_spanning` — **Proposition 5**: the sum is direct and spans
  `M^{n,r}_{a,b}`, by induction on the bidegree through `∂_{z_n}`, `∂_{z_nᶜ}`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

/-! ## `M^{n−1,s}_{c,d}` and the embedding factors `X^{n,r,s}_{a,b,c,d}` -/

section Branch

variable {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1)))

open DiracWeylSystem

local notation "T𝔊" => DiracWeylSystem.restrictLast (hPolyDW 𝔊)

private theorem apply_anti {M : Type*} [AddCommGroup M] [Module ℂ M] {a b : Module.End ℂ M}
    (h : a * b = -(b * a)) (x : M) : a (b x) = -b (a x) := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun h x

private theorem apply_comm {M : Type*} [AddCommGroup M] [Module ℂ M] {a b : Module.End ℂ M}
    (h : a * b = b * a) (x : M) : a (b x) = b (a x) := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun h x

private theorem restrictLast_hNormSq_hPolyDW : (T𝔊).hNormSq = hzMulOp A (zlNormSq (k + 1)) := by
  simp only [hNormSq, restrictLast_zCoord_hPolyDW, restrictLast_zcCoord_hPolyDW, ← hzMulOp_mul,
    zlNormSq, hzMulOp_sum]

/-- `z̃ z̃† y = |z̲|² y − z̃† z̃ y`. -/
private theorem restrictLast_hz_hzDagger_apply (y : HPoly A (k + 1 + 1)) :
    (T𝔊).hz ((T𝔊).hzDagger y) = hzMulOp A (zlNormSq (k + 1)) y - (T𝔊).hzDagger ((T𝔊).hz y) := by
  rw [← restrictLast_hNormSq_hPolyDW, ← (T𝔊).hz_mul_hzDagger_add]
  simp [mul_apply_eq_comp]

variable {𝔊}

variable (𝔊) in
/-- **`M^{n−1,s}_{c,d}` inside `ℂ[z, zᶜ] ⊗ A`**: the polynomials of bidegree `(c, d)`, independent of
`z_n`, `z_nᶜ`, killed by `𝔣_n` (values in `S_{n−1}`), `h`-monogenic for the first `n − 1` Witt
pairs (`∂̃_z M = ∂̃_z† M = 0`), with `β̃ M = s M`. -/
def brSub (c d s : ℕ) :
    Submodule ℂ (HPoly A (k + 1 + 1)) :=
  hPolyHom A (k + 1 + 1) c d ⊓ LinearMap.ker ((hPolyDW 𝔊).dz (Fin.last (k + 1))) ⊓
    LinearMap.ker ((hPolyDW 𝔊).dzc (Fin.last (k + 1))) ⊓
    LinearMap.ker ((hPolyDW 𝔊).witt (Fin.last (k + 1))) ⊓ LinearMap.ker (T𝔊).hDirac ⊓
    LinearMap.ker (T𝔊).hDiracDagger ⊓ Module.End.eigenspace (T𝔊).spinEuler (s : ℂ)

theorem mem_brSub {c d s : ℕ} {M : HPoly A (k + 1 + 1)} :
    M ∈ brSub 𝔊 c d s ↔ M ∈ hPolyHom A (k + 1 + 1) c d ∧
      (hPolyDW 𝔊).dz (Fin.last (k + 1)) M = 0 ∧ (hPolyDW 𝔊).dzc (Fin.last (k + 1)) M = 0 ∧
      (hPolyDW 𝔊).witt (Fin.last (k + 1)) M = 0 ∧ (T𝔊).hDirac M = 0 ∧ (T𝔊).hDiracDagger M = 0 ∧
      (T𝔊).spinEuler M = (s : ℂ) • M := by
  simp only [brSub, Submodule.mem_inf, LinearMap.mem_ker, Module.End.mem_eigenspace_iff, and_assoc]

private theorem restrictLast_hEuler_of_mem_brSub {c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) :
    (T𝔊).hEuler M = (c : ℂ) • M := by
  obtain ⟨hH, hdz, -⟩ := mem_brSub.1 hM
  have h := hEuler_hPolyDW_of_mem 𝔊 hH
  rw [hEuler_eq_restrictLast, LinearMap.add_apply, mul_apply_eq_comp, hdz,
    map_zero, add_zero] at h
  rw [h, Int.cast_natCast]

private theorem restrictLast_hEulerDagger_of_mem_brSub {c d s : ℕ} {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d s) : (T𝔊).hEulerDagger M = (d : ℂ) • M := by
  obtain ⟨hH, -, hdzc, -⟩ := mem_brSub.1 hM
  have h := hEulerDagger_hPolyDW_of_mem 𝔊 hH
  rw [hEulerDagger_eq_restrictLast, LinearMap.add_apply, mul_apply_eq_comp,
    hdzc, map_zero, add_zero] at h
  rw [h, Int.cast_natCast]

variable (𝔊) in
/-- **The embedding factor `X^{n,r,r}_{a,b,c,d}`** of Proposition 6, `n = k + 2`:
`F_{a,b,c,d} − (c + 1)/(c + r) F_{a,b,c+1,d} z̲ 𝔣_n† + C₁ F_{a,b,c+1,d+1} (z̲ z̲† − C₂ z̲† z̲)`,
`C₁ = (c + 1)(d + 1)/((c + d + n − 1)(c + d + n))`, `C₂ = (d + n − r − 1)/(c + r)`. -/
def brX (r a b c d : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  hzMulOp A (embFactor (k + 1) a b c d) -
    (((c : ℂ) + 1) / ((c : ℂ) + r)) •
      (hzMulOp A (embFactor (k + 1) a b (c + 1) d) * (T𝔊).hz *
        (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) +
    (((c : ℂ) + 1) * ((d : ℂ) + 1) / (((c : ℂ) + d + (k + 1)) * ((c : ℂ) + d + (k + 2)))) •
      (hzMulOp A (embFactor (k + 1) a b (c + 1) (d + 1)) *
        ((T𝔊).hz * (T𝔊).hzDagger - (((d : ℂ) + (k + 1) - r) / ((c : ℂ) + r)) •
          ((T𝔊).hzDagger * (T𝔊).hz)))

variable (𝔊) in
/-- **The embedding factor `X^{n,r,r−1}_{a,b,c,d}`** of Proposition 6, `n = k + 2`:
`F_{a,b,c,d} 𝔣_n† − (d + 1)/(d + n − r) F_{a,b,c,d+1} z̲† + C₁ F_{a,b,c+1,d+1} (z̲† z̲ − C₃ z̲ z̲†) 𝔣_n†`,
`C₃ = (c + r − 1)/(d + n − r)`. -/
def brXd (r a b c d : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  hzMulOp A (embFactor (k + 1) a b c d) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) -
    (((d : ℂ) + 1) / ((d : ℂ) + (k + 2) - r)) •
      (hzMulOp A (embFactor (k + 1) a b c (d + 1)) * (T𝔊).hzDagger) +
    (((c : ℂ) + 1) * ((d : ℂ) + 1) / (((c : ℂ) + d + (k + 1)) * ((c : ℂ) + d + (k + 2)))) •
      (hzMulOp A (embFactor (k + 1) a b (c + 1) (d + 1)) *
        ((T𝔊).hzDagger * (T𝔊).hz - (((c : ℂ) + r - 1) / ((d : ℂ) + (k + 2) - r)) •
          ((T𝔊).hz * (T𝔊).hzDagger)) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)))

theorem brX_apply (r a b c d : ℕ) (M : HPoly A (k + 1 + 1)) :
    brX 𝔊 r a b c d M = hzMulOp A (embFactor (k + 1) a b c d) M -
      (((c : ℂ) + 1) / ((c : ℂ) + r)) • hzMulOp A (embFactor (k + 1) a b (c + 1) d)
        ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) +
      (((c : ℂ) + 1) * ((d : ℂ) + 1) / (((c : ℂ) + d + (k + 1)) * ((c : ℂ) + d + (k + 2)))) •
        (hzMulOp A (embFactor (k + 1) a b (c + 1) (d + 1)) ((T𝔊).hz ((T𝔊).hzDagger M)) -
          (((d : ℂ) + (k + 1) - r) / ((c : ℂ) + r)) •
            hzMulOp A (embFactor (k + 1) a b (c + 1) (d + 1)) ((T𝔊).hzDagger ((T𝔊).hz M))) := by
  simp [brX, mul_apply_eq_comp]

theorem brXd_apply (r a b c d : ℕ) (M : HPoly A (k + 1 + 1)) :
    brXd 𝔊 r a b c d M =
      hzMulOp A (embFactor (k + 1) a b c d) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) -
      (((d : ℂ) + 1) / ((d : ℂ) + (k + 2) - r)) • hzMulOp A (embFactor (k + 1) a b c (d + 1))
        ((T𝔊).hzDagger M) +
      (((c : ℂ) + 1) * ((d : ℂ) + 1) / (((c : ℂ) + d + (k + 1)) * ((c : ℂ) + d + (k + 2)))) •
        (hzMulOp A (embFactor (k + 1) a b (c + 1) (d + 1))
            ((T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) -
          (((c : ℂ) + r - 1) / ((d : ℂ) + (k + 2) - r)) •
            hzMulOp A (embFactor (k + 1) a b (c + 1) (d + 1))
              ((T𝔊).hz ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)))) := by
  simp [brXd, mul_apply_eq_comp]

/-- `z̃† z̃ y = |z̲|² y − z̃ z̃† y`. -/
private theorem restrictLast_hzDagger_hz_apply (y : HPoly A (k + 1 + 1)) :
    (T𝔊).hzDagger ((T𝔊).hz y) = hzMulOp A (zlNormSq (k + 1)) y - (T𝔊).hz ((T𝔊).hzDagger y) := by
  rw [restrictLast_hz_hzDagger_apply]; abel

theorem restrictLast_hz_hz_apply (y : HPoly A (k + 1 + 1)) : (T𝔊).hz ((T𝔊).hz y) = 0 := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun (T𝔊).hz_mul_hz y

theorem restrictLast_hzDagger_hzDagger_apply (y : HPoly A (k + 1 + 1)) :
    (T𝔊).hzDagger ((T𝔊).hzDagger y) = 0 := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun (T𝔊).hzDagger_mul_hzDagger y

theorem wittDagger_last_wittDagger_last_apply (y : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) y) = 0 := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun ((hPolyDW 𝔊).wittDagger_mul_self _) y

theorem witt_last_witt_last_apply (y : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((hPolyDW 𝔊).witt (Fin.last (k + 1)) y) = 0 := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun ((hPolyDW 𝔊).witt_mul_self _) y

private theorem hDirac_of_dz_last {y : HPoly A (k + 1 + 1)} (hy : (hPolyDW 𝔊).dz (Fin.last (k + 1)) y = 0) :
    (hPolyDW 𝔊).hDirac y = (T𝔊).hDirac y := by
  rw [hDirac_eq_restrictLast, LinearMap.add_apply, mul_apply_eq_comp, hy, map_zero, add_zero]

private theorem hDiracDagger_of_dzc_last {y : HPoly A (k + 1 + 1)}
    (hy : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) y = 0) :
    (hPolyDW 𝔊).hDiracDagger y = (T𝔊).hDiracDagger y := by
  rw [hDiracDagger_eq_restrictLast, LinearMap.add_apply, mul_apply_eq_comp, hy, map_zero, add_zero]

/-- **Proposition 6, `∂_z`**: `∂_z X^{n,r,r}_{a,b,c,d} M = 0` for `M ∈ M^{n−1,r}_{c,d}`,
`c + r ≠ 0`, by (8)–(10). -/
theorem hDirac_brX {r a b c d : ℕ} (hr : (c : ℂ) + r ≠ 0) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d r) : (hPolyDW 𝔊).hDirac (brX 𝔊 r a b c d M) = 0 := by
  obtain ⟨-, hdz, -, -, hD, -, hβ⟩ := mem_brSub.1 hM
  have hE := restrictLast_hEuler_of_mem_brSub hM
  have dzhz := apply_comm (hPolyDW 𝔊).dz_last_mul_restrictLast_hz
  have dzhzd := apply_comm (hPolyDW 𝔊).dz_last_mul_restrictLast_hzDagger
  have dzfd := apply_comm ((hPolyDW 𝔊).wittDagger_commute_dz (Fin.last (k + 1)) (Fin.last (k + 1))).symm
  have fdhz := apply_anti (hPolyDW 𝔊).wittDagger_last_mul_restrictLast_hz
  have fdhzd := apply_anti (hPolyDW 𝔊).wittDagger_last_mul_restrictLast_hzDagger
  have fdD : ∀ y, (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((T𝔊).hDirac y) =
      -(T𝔊).hDirac ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) y) := by
    rw [restrictLast_hDirac]; exact apply_anti (hPolyDW 𝔊).wittDagger_last_mul_hDiracTilde
  have Dfd : ∀ y, (T𝔊).hDirac ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) y) =
      -(hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((T𝔊).hDirac y) := fun y => by rw [fdD, neg_neg]
  have fdβ := apply_comm (hPolyDW 𝔊).wittDagger_last_mul_restrictLast_spinEuler
  have fdE := apply_comm (hPolyDW 𝔊).wittDagger_last_mul_restrictLast_hEuler
  have h0 : (hPolyDW 𝔊).hDirac M = 0 := by rw [hDirac_of_dz_last hdz, hD]
  have h1 : (hPolyDW 𝔊).hDirac ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) =
      ((r : ℂ) + c) • (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M := by
    rw [hDirac_of_dz_last (by rw [dzhz, dzfd, hdz, map_zero, map_zero]), hDirac_hz_apply, Dfd, hD,
      map_zero, neg_zero, map_zero, neg_zero, zero_add, ← fdβ, hβ, ← fdE, hE, map_smul, map_smul,
      add_smul]
  have h2 : (hPolyDW 𝔊).hDirac ((T𝔊).hz ((T𝔊).hzDagger M)) = ((r : ℂ) + 1 + c) • (T𝔊).hzDagger M := by
    rw [hDirac_of_dz_last (by rw [dzhz, dzhzd, hdz, map_zero, map_zero]), hDirac_hz_apply,
      hDirac_hzDagger_apply, hD, map_zero, neg_zero, map_zero, neg_zero, zero_add,
      spinEuler_hzDagger_apply, hβ, hEuler_hzDagger_apply, hE, map_smul, map_smul]
    module
  have h3 : (hPolyDW 𝔊).hDirac ((T𝔊).hzDagger ((T𝔊).hz M)) = (-((r : ℂ) + c)) • (T𝔊).hzDagger M := by
    rw [hDirac_of_dz_last (by rw [dzhzd, dzhz, hdz, map_zero, map_zero]), hDirac_hzDagger_apply,
      hDirac_hz_apply, hD, map_zero, neg_zero, zero_add, hβ, hE, map_add, map_smul, map_smul]
    module
  have g1 : (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))
      ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) = 0 := by
    rw [fdhz, wittDagger_last_wittDagger_last_apply, map_zero, neg_zero]
  have g2 : (T𝔊).hzDagger ((T𝔊).hz ((T𝔊).hzDagger M)) =
      hzMulOp A (zlNormSq (k + 1)) ((T𝔊).hzDagger M) := by
    rw [restrictLast_hzDagger_hz_apply, restrictLast_hzDagger_hzDagger_apply, map_zero, sub_zero]
  have g3 : (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((T𝔊).hz ((T𝔊).hzDagger M)) =
      hzMulOp A (zlNormSq (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) -
        (T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) := by
    rw [fdhz, fdhzd, map_neg, neg_neg, restrictLast_hz_hzDagger_apply]
  have g4 : (T𝔊).hzDagger ((T𝔊).hzDagger ((T𝔊).hz M)) = 0 := restrictLast_hzDagger_hzDagger_apply _
  have g5 : (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((T𝔊).hzDagger ((T𝔊).hz M)) =
      (T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) := by
    rw [fdhzd, fdhz, map_neg, neg_neg]
  rw [brX_apply]
  simp only [map_add, map_sub, map_smul, hDirac_hzMulOp_embFactor, h0, h1, h2, h3, g1, g2, g3, g4, g5,
    hzMulOp_apply_apply, map_zero, smul_zero, zero_add, add_zero]
  have i1 := embFactor_identity_one k a b c d
  have i2 := embFactor_identity_two k a b (c + 1) d
  have i3 := embFactor_identity_three k a b (c + 1) d
  rw [mul_comm (zlNormSq _)] at i1 i2
  have j1 := congrArg (fun F => hzMulOp A F ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) i1
  have j2 := congrArg (fun F => hzMulOp A F ((T𝔊).hzDagger M)) i2
  have j3 := congrArg (fun F => hzMulOp A F
    ((T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)))) i3
  simp only [hzMulOp_add, hzMulOp_sub, hzMulOp_smul, hzMulOp_zero, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply] at j1 j2 j3
  have nz : ∀ x y : ℂ, ∀ N : ℕ, x = ((N + 1 : ℕ) : ℂ) → y = x → y ≠ 0 := fun x y N h e => by
    rw [e, h]; exact_mod_cast N.succ_ne_zero
  have n1 : (c : ℂ) + d + (k + 1) ≠ 0 := nz _ _ (c + d + k) (by push_cast; ring) rfl
  have n1' : (c : ℂ) + d + (k + 2) - 1 ≠ 0 := nz _ _ (c + d + k) (by push_cast; ring) rfl
  have n2 : (c : ℂ) + d + (k + 2) ≠ 0 := nz _ _ (c + d + k + 1) (by push_cast; ring) rfl
  have n2' : (c : ℂ) + 1 + d + (k + 1) ≠ 0 := nz _ _ (c + d + k + 1) (by push_cast; ring) rfl
  have n2'' : (c : ℂ) + 1 + d + (k + 2) - 1 ≠ 0 := nz _ _ (c + d + k + 1) (by push_cast; ring) rfl
  have n3 : (c : ℂ) + 1 + d + (k + 2) ≠ 0 := nz _ _ (c + d + k + 2) (by push_cast; ring) rfl
  have n3' : (c : ℂ) + 1 + (d + 1) + (k + 1) ≠ 0 := nz _ _ (c + d + k + 2) (by push_cast; ring) rfl
  push_cast at j1 j2 j3 ⊢
  linear_combination (norm := skip) j1 + (-(((c : ℂ) + 1) / ((c : ℂ) + d + (k + 1)))) • j2 +
    (((c : ℂ) + 1) / (((c : ℂ) + r) * ((c : ℂ) + d + (k + 2)))) • j3
  match_scalars <;> field_simp <;> ring

/-- Nonzero denominators `c + d + n + j`. -/
theorem natCast_add_ne_zero' {x y : ℂ} (N : ℕ) (h : x = ((N + 1 : ℕ) : ℂ)) (e : y = x) : y ≠ 0 := by
  rw [e, h]; exact_mod_cast N.succ_ne_zero

/-- **Proposition 6, `∂_z†`**: `∂_z† X^{n,r,r}_{a,b,c,d} M = 0` for `M ∈ M^{n−1,r}_{c,d}`,
`c + r ≠ 0`, by (8) and (10). -/
theorem hDiracDagger_brX {r a b c d : ℕ} (hr : (c : ℂ) + r ≠ 0) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d r) : (hPolyDW 𝔊).hDiracDagger (brX 𝔊 r a b c d M) = 0 := by
  obtain ⟨-, -, hdzc, hf, -, hDd, hβ⟩ := mem_brSub.1 hM
  have hEd := restrictLast_hEulerDagger_of_mem_brSub hM
  have h0 : (hPolyDW 𝔊).hDiracDagger M = 0 := by rw [hDiracDagger_of_dzc_last hdzc, hDd]
  have h1 : (hPolyDW 𝔊).hDiracDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) = 0 := by
    rw [hDiracDagger_of_dzc_last (by rw [dzc_last_restrictLast_hz_apply,
      dzc_last_wittDagger_last_apply, hdzc, map_zero, map_zero]), hDiracDagger_hz_apply,
      restrictLast_hDiracDagger_wittDagger_last_apply, hDd, map_zero, neg_zero, map_zero, neg_zero]
  have h2 : (hPolyDW 𝔊).hDiracDagger ((T𝔊).hz ((T𝔊).hzDagger M)) =
      (-((k : ℂ) + 1 - r + d)) • (T𝔊).hz M := by
    rw [hDiracDagger_of_dzc_last (by rw [dzc_last_restrictLast_hz_apply,
      dzc_last_restrictLast_hzDagger_apply, hdzc, map_zero, map_zero]), hDiracDagger_hz_apply,
      hDiracDagger_hzDagger_apply, hDd, map_zero, neg_zero, zero_add, hβ, hEd]
    simp only [map_add, map_sub, map_smul]
    push_cast
    module
  have h3 : (hPolyDW 𝔊).hDiracDagger ((T𝔊).hzDagger ((T𝔊).hz M)) =
      ((k : ℂ) + 1 - r + 1 + d) • (T𝔊).hz M := by
    rw [hDiracDagger_of_dzc_last (by rw [dzc_last_restrictLast_hzDagger_apply,
      dzc_last_restrictLast_hz_apply, hdzc, map_zero, map_zero]), hDiracDagger_hzDagger_apply,
      hDiracDagger_hz_apply, hDd, map_zero, neg_zero, map_zero, neg_zero, zero_add, spinEuler_hz_apply,
      hβ,
      hEulerDagger_hz_apply, hEd]
    simp only [map_smul]
    push_cast
    module
  have g1 : (T𝔊).hz ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) = 0 :=
    restrictLast_hz_hz_apply _
  have g2 : (T𝔊).hz ((T𝔊).hz ((T𝔊).hzDagger M)) = 0 := restrictLast_hz_hz_apply _
  have g3 : (T𝔊).hz ((T𝔊).hzDagger ((T𝔊).hz M)) = hzMulOp A (zlNormSq (k + 1)) ((T𝔊).hz M) := by
    rw [restrictLast_hz_hzDagger_apply, restrictLast_hz_hz_apply, map_zero, sub_zero]
  have g4 : (hPolyDW 𝔊).witt (Fin.last (k + 1))
      ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) = -(T𝔊).hz M := by
    rw [witt_last_restrictLast_hz_apply, witt_last_wittDagger_last_apply', hf, map_zero, sub_zero]
  have g5 : (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((T𝔊).hz ((T𝔊).hzDagger M)) = 0 := by
    rw [witt_last_restrictLast_hz_apply, witt_last_restrictLast_hzDagger_apply, hf, map_zero,
      neg_zero, map_zero, neg_zero]
  have g6 : (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((T𝔊).hzDagger ((T𝔊).hz M)) = 0 := by
    rw [witt_last_restrictLast_hzDagger_apply, witt_last_restrictLast_hz_apply, hf, map_zero,
      neg_zero, map_zero, neg_zero]
  rw [brX_apply]
  simp only [map_add, map_sub, map_smul, hDiracDagger_hzMulOp_embFactor, h0, h1, h2, h3, g1, g2, g3,
    g4, g5, g6, hf, hzMulOp_apply_apply, map_zero, map_neg, smul_zero, zero_add, add_zero]
  have i8 := embFactor_identity_one k a b c (d + 1)
  have i10 := embFactor_identity_three k a b c d
  rw [mul_comm (zlNormSq _)] at i8
  have j8 := congrArg (fun F => hzMulOp A F ((T𝔊).hz M)) i8
  have j10 := congrArg (fun F => hzMulOp A F ((T𝔊).hz M)) i10
  simp only [hzMulOp_add, hzMulOp_sub, hzMulOp_smul, hzMulOp_zero, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply] at j8 j10
  have n1 : (c : ℂ) + d + (k + 1) ≠ 0 := natCast_add_ne_zero' (c + d + k) (by push_cast; ring) rfl
  have n2 : (c : ℂ) + (d + 1) + (k + 2) - 1 ≠ 0 :=
    natCast_add_ne_zero' (c + d + k + 1) (by push_cast; ring) rfl
  have n3 : (c : ℂ) + (d + 1) + (k + 2) ≠ 0 := natCast_add_ne_zero' (c + d + k + 2) (by push_cast; ring) rfl
  have n4 : (c : ℂ) + 1 + (d + 1) + (k + 1) ≠ 0 :=
    natCast_add_ne_zero' (c + d + k + 2) (by push_cast; ring) rfl
  have n5 : (c : ℂ) + d + (k + 2) ≠ 0 := natCast_add_ne_zero' (c + d + k + 1) (by push_cast; ring) rfl
  push_cast at j8 j10 ⊢
  linear_combination (norm := skip) (1 / ((c : ℂ) + r)) • j10 +
    (((d : ℂ) + 1) * ((d : ℂ) + k + 1 - r) / (((c : ℂ) + r) * ((c : ℂ) + d + (k + 1)))) • j8
  match_scalars <;> field_simp <;> ring

/-- **Proposition 6, `∂_z`, the second factor**: `∂_z X^{n,s+1,s}_{a,b,c,d} M = 0` for
`M ∈ M^{n−1,s}_{c,d}`, `d + n − (s + 1) ≠ 0`, by (9) and (10). -/
theorem hDirac_brXd {s a b c d : ℕ} (hs : (d : ℂ) + (k + 2) - (s + 1) ≠ 0) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d s) : (hPolyDW 𝔊).hDirac (brXd 𝔊 (s + 1) a b c d M) = 0 := by
  obtain ⟨-, hdz, -, -, hD, -, hβ⟩ := mem_brSub.1 hM
  have hE := restrictLast_hEuler_of_mem_brSub hM
  have hDf : (T𝔊).hDirac ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = 0 := by
    rw [restrictLast_hDirac_wittDagger_last_apply, hD, map_zero, neg_zero]
  have dz0 : (hPolyDW 𝔊).dz (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = 0 := by
    rw [dz_last_wittDagger_last_apply, hdz, map_zero]
  have h0 : (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = 0 := by
    rw [hDirac_of_dz_last dz0, hDf]
  have h1 : (hPolyDW 𝔊).hDirac ((T𝔊).hzDagger M) = 0 := by
    rw [hDirac_of_dz_last (by rw [dz_last_restrictLast_hzDagger_apply, hdz, map_zero]),
      hDirac_hzDagger_apply, hD, map_zero, neg_zero]
  have h2 : (hPolyDW 𝔊).hDirac ((T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      (-((s : ℂ) + c)) • (T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) := by
    rw [hDirac_of_dz_last (by rw [dz_last_restrictLast_hzDagger_apply, dz_last_restrictLast_hz_apply,
      dz0, map_zero, map_zero]), hDirac_hzDagger_apply, hDirac_hz_apply, hDf, map_zero, neg_zero,
      zero_add, restrictLast_spinEuler_wittDagger_last_apply, hβ,
      restrictLast_hEuler_wittDagger_last_apply, hE]
    simp only [map_add, map_smul]
    module
  have h3 : (hPolyDW 𝔊).hDirac ((T𝔊).hz ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      ((s : ℂ) + 1 + c) • (T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) := by
    rw [hDirac_of_dz_last (by rw [dz_last_restrictLast_hz_apply, dz_last_restrictLast_hzDagger_apply,
      dz0, map_zero, map_zero]), hDirac_hz_apply, hDirac_hzDagger_apply, hDf, map_zero, neg_zero,
      map_zero, neg_zero, zero_add, spinEuler_hzDagger_apply,
      restrictLast_spinEuler_wittDagger_last_apply, hβ, hEuler_hzDagger_apply,
      restrictLast_hEuler_wittDagger_last_apply, hE]
    simp only [map_smul]
    module
  have g1 : (T𝔊).hzDagger ((T𝔊).hzDagger M) = 0 := restrictLast_hzDagger_hzDagger_apply _
  have g2 : (T𝔊).hzDagger ((T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) = 0 :=
    restrictLast_hzDagger_hzDagger_apply _
  have g3 : (T𝔊).hzDagger ((T𝔊).hz ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      hzMulOp A (zlNormSq (k + 1)) ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) := by
    rw [restrictLast_hzDagger_hz_apply, restrictLast_hzDagger_hzDagger_apply, map_zero, sub_zero]
  have g4 : (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = 0 :=
    wittDagger_last_wittDagger_last_apply _
  have g5 : (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((T𝔊).hzDagger M) =
      -(T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) :=
    wittDagger_last_restrictLast_hzDagger_apply _ _
  have g6 : (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))
      ((T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) = 0 := by
    rw [wittDagger_last_restrictLast_hzDagger_apply, wittDagger_last_restrictLast_hz_apply, g4,
      map_zero, neg_zero, map_zero, neg_zero]
  have g7 : (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))
      ((T𝔊).hz ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) = 0 := by
    rw [wittDagger_last_restrictLast_hz_apply, wittDagger_last_restrictLast_hzDagger_apply, g4,
      map_zero, neg_zero, map_zero, neg_zero]
  rw [brXd_apply]
  simp only [map_add, map_sub, map_smul, hDirac_hzMulOp_embFactor, h0, h1, h2, h3, g1, g2, g3, g4,
    g5, g6, g7, hzMulOp_apply_apply, map_zero, map_neg, smul_zero, zero_add, add_zero]
  have i9 := embFactor_identity_two k a b (c + 1) d
  have i10 := embFactor_identity_three k a b c d
  rw [mul_comm (zlNormSq _)] at i9
  have j9 := congrArg (fun F => hzMulOp A F
    ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) i9
  have j10 := congrArg (fun F => hzMulOp A F
    ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) i10
  simp only [hzMulOp_add, hzMulOp_sub, hzMulOp_smul, hzMulOp_zero, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply] at j9 j10
  have n1 : (c : ℂ) + d + (k + 1) ≠ 0 := natCast_add_ne_zero' (c + d + k) (by push_cast; ring) rfl
  have n2 : (c : ℂ) + 1 + d + (k + 2) - 1 ≠ 0 :=
    natCast_add_ne_zero' (c + d + k + 1) (by push_cast; ring) rfl
  have n3 : (c : ℂ) + 1 + d + (k + 2) ≠ 0 := natCast_add_ne_zero' (c + d + k + 2) (by push_cast; ring) rfl
  have n4 : (c : ℂ) + 1 + (d + 1) + (k + 1) ≠ 0 :=
    natCast_add_ne_zero' (c + d + k + 2) (by push_cast; ring) rfl
  have n5 : (c : ℂ) + d + (k + 2) ≠ 0 := natCast_add_ne_zero' (c + d + k + 1) (by push_cast; ring) rfl
  push_cast at j9 j10 ⊢
  linear_combination (norm := skip) (-(1 / ((d : ℂ) + (k + 2) - (s + 1)))) • j10 +
    (((c : ℂ) + 1) * ((c : ℂ) + s) / (((c : ℂ) + d + (k + 1)) * ((d : ℂ) + (k + 2) - (s + 1)))) • j9
  match_scalars <;> field_simp <;> ring

/-- **Proposition 6, `∂_z†`, the second factor**: `∂_z† X^{n,s+1,s}_{a,b,c,d} M = 0` for
`M ∈ M^{n−1,s}_{c,d}`, `d + n − (s + 1) ≠ 0`, by (8)–(10). -/
theorem hDiracDagger_brXd {s a b c d : ℕ} (hs : (d : ℂ) + (k + 2) - (s + 1) ≠ 0)
    {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) :
    (hPolyDW 𝔊).hDiracDagger (brXd 𝔊 (s + 1) a b c d M) = 0 := by
  obtain ⟨-, -, hdzc, hf, -, hDd, hβ⟩ := mem_brSub.1 hM
  have hEd := restrictLast_hEulerDagger_of_mem_brSub hM
  have hDf : (T𝔊).hDiracDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = 0 := by
    rw [restrictLast_hDiracDagger_wittDagger_last_apply, hDd, map_zero, neg_zero]
  have dzc0 : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = 0 := by
    rw [dzc_last_wittDagger_last_apply, hdzc, map_zero]
  have h0 : (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = 0 := by
    rw [hDiracDagger_of_dzc_last dzc0, hDf]
  have h1 : (hPolyDW 𝔊).hDiracDagger ((T𝔊).hzDagger M) = ((k : ℂ) + 1 - s + d) • M := by
    rw [hDiracDagger_of_dzc_last (by rw [dzc_last_restrictLast_hzDagger_apply, hdzc, map_zero]),
      hDiracDagger_hzDagger_apply, hDd, map_zero, neg_zero, zero_add, hβ, hEd]
    push_cast
    module
  have h2 : (hPolyDW 𝔊).hDiracDagger
      ((T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      ((k : ℂ) + 2 - s + d) • (T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) := by
    rw [hDiracDagger_of_dzc_last (by rw [dzc_last_restrictLast_hzDagger_apply,
      dzc_last_restrictLast_hz_apply, dzc0, map_zero, map_zero]), hDiracDagger_hzDagger_apply,
      hDiracDagger_hz_apply, hDf, map_zero, neg_zero, map_zero, neg_zero, zero_add,
      spinEuler_hz_apply, restrictLast_spinEuler_wittDagger_last_apply, hβ, hEulerDagger_hz_apply,
      restrictLast_hEulerDagger_wittDagger_last_apply, hEd]
    simp only [map_smul]
    push_cast
    module
  have h3 : (hPolyDW 𝔊).hDiracDagger
      ((T𝔊).hz ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      (-((k : ℂ) + 1 - s + d)) • (T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) := by
    rw [hDiracDagger_of_dzc_last (by rw [dzc_last_restrictLast_hz_apply,
      dzc_last_restrictLast_hzDagger_apply, dzc0, map_zero, map_zero]), hDiracDagger_hz_apply,
      hDiracDagger_hzDagger_apply, hDf, map_zero, neg_zero, zero_add,
      restrictLast_spinEuler_wittDagger_last_apply, hβ,
      restrictLast_hEulerDagger_wittDagger_last_apply, hEd]
    simp only [map_add, map_sub, map_smul]
    push_cast
    module
  have g1 : (T𝔊).hz ((T𝔊).hzDagger M) = hzMulOp A (zlNormSq (k + 1)) M - (T𝔊).hzDagger ((T𝔊).hz M) :=
    restrictLast_hz_hzDagger_apply 𝔊 M
  have g2 : (T𝔊).hz ((T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      hzMulOp A (zlNormSq (k + 1)) ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) := by
    rw [restrictLast_hz_hzDagger_apply, restrictLast_hz_hz_apply, map_zero, sub_zero]
  have g3 : (T𝔊).hz ((T𝔊).hz ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) = 0 :=
    restrictLast_hz_hz_apply _
  have g4 : (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = M := by
    rw [witt_last_wittDagger_last_apply', hf, map_zero, sub_zero]
  have g5 : (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((T𝔊).hzDagger M) = 0 := by
    rw [witt_last_restrictLast_hzDagger_apply, hf, map_zero, neg_zero]
  have g6 : (hPolyDW 𝔊).witt (Fin.last (k + 1))
      ((T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      (T𝔊).hzDagger ((T𝔊).hz M) := by
    rw [witt_last_restrictLast_hzDagger_apply, witt_last_restrictLast_hz_apply, g4, map_neg, neg_neg]
  have g7 : (hPolyDW 𝔊).witt (Fin.last (k + 1))
      ((T𝔊).hz ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      hzMulOp A (zlNormSq (k + 1)) M - (T𝔊).hzDagger ((T𝔊).hz M) := by
    rw [witt_last_restrictLast_hz_apply, witt_last_restrictLast_hzDagger_apply, g4, map_neg, neg_neg,
      g1]
  rw [brXd_apply]
  simp only [map_add, map_sub, map_smul, hDiracDagger_hzMulOp_embFactor, h0, h1, h2, h3, g1, g2, g3,
    g4, g5, g6, g7, hzMulOp_apply_apply, map_zero, smul_zero, zero_add, add_zero]
  have i8 := embFactor_identity_one k a b c (d + 1)
  have i9 := embFactor_identity_two k a b c d
  have i10 := embFactor_identity_three k a b c (d + 1)
  rw [mul_comm (zlNormSq _)] at i8 i9
  have j8 := congrArg (fun F => hzMulOp A F
    ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) i8
  have j9 := congrArg (fun F => hzMulOp A F M) i9
  have j10 := congrArg (fun F => hzMulOp A F ((T𝔊).hzDagger ((T𝔊).hz M))) i10
  have j10N := congrArg (fun F => hzMulOp A (F * zlNormSq (k + 1)) M) i10
  simp only [hzMulOp_add, hzMulOp_sub, hzMulOp_smul, hzMulOp_zero, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, sub_mul, smul_mul_assoc,
    zero_mul] at j8 j9 j10 j10N
  have n1 : (c : ℂ) + d + (k + 1) ≠ 0 := natCast_add_ne_zero' (c + d + k) (by push_cast; ring) rfl
  have n1' : (c : ℂ) + d + (k + 2) - 1 ≠ 0 := natCast_add_ne_zero' (c + d + k) (by push_cast; ring) rfl
  have n2 : (c : ℂ) + (d + 1) + (k + 2) - 1 ≠ 0 :=
    natCast_add_ne_zero' (c + d + k + 1) (by push_cast; ring) rfl
  have n2' : (c : ℂ) + (d + 1) + (k + 1) ≠ 0 :=
    natCast_add_ne_zero' (c + d + k + 1) (by push_cast; ring) rfl
  have n3 : (c : ℂ) + (d + 1) + (k + 2) ≠ 0 := natCast_add_ne_zero' (c + d + k + 2) (by push_cast; ring) rfl
  have n4 : (c : ℂ) + 1 + (d + 1) + (k + 1) ≠ 0 :=
    natCast_add_ne_zero' (c + d + k + 2) (by push_cast; ring) rfl
  have n5 : (c : ℂ) + d + (k + 2) ≠ 0 := natCast_add_ne_zero' (c + d + k + 1) (by push_cast; ring) rfl
  push_cast at j8 j9 j10 j10N ⊢
  linear_combination (norm := skip) (-(((d : ℂ) + 1) / ((c : ℂ) + d + (k + 1)))) • j8 + j9 +
    (-(((d : ℂ) + 1) / (((c : ℂ) + d + (k + 2)) * ((d : ℂ) + (k + 2) - (s + 1))))) • j10N +
    (((d : ℂ) + 1) / (((c : ℂ) + d + (k + 2)) * ((d : ℂ) + (k + 2) - (s + 1)))) • j10
  match_scalars <;> field_simp <;> ring

/-! ### Bidegree and spinor degree of `X M` -/

private theorem hzMulOp_embFactor_mem {a b c d : ℕ} {x : HPoly A (k + 1 + 1)}
    (hx : x ∈ hPolyHom A (k + 1 + 1) c d) :
    hzMulOp A (embFactor (k + 1) a b c d) x ∈ hPolyHom A (k + 1 + 1) a b := by
  by_cases h : c ≤ a ∧ d ≤ b
  · have := hzMulOp_mem_hPolyHom (embFactor_mem_hzBihom a b c d) hx
    rwa [Nat.cast_sub h.1, Nat.cast_sub h.2, sub_add_cancel, sub_add_cancel] at this
  · unfold embFactor; rw [ite_eq_right h, hzMulOp_zero, LinearMap.zero_apply]; exact zero_mem _

private theorem restrictLast_hz_mem {c d : ℤ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ hPolyHom A (k + 1 + 1) c d) :
    (T𝔊).hz x ∈ hPolyHom A (k + 1 + 1) (c + 1) d := by
  rw [hz, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_apply_eq_comp, restrictLast_witt_hPolyDW, restrictLast_zCoord, zCoord_hPolyDW]
  exact coefOp_mem_hPolyHom _ (zVarMul_castAdd_mem _ hx)

private theorem restrictLast_hzDagger_mem {c d : ℤ} {x : HPoly A (k + 1 + 1)}
    (hx : x ∈ hPolyHom A (k + 1 + 1) c d) : (T𝔊).hzDagger x ∈ hPolyHom A (k + 1 + 1) c (d + 1) := by
  rw [hzDagger, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_apply_eq_comp, restrictLast_wittDagger_hPolyDW, restrictLast_zcCoord, zcCoord_hPolyDW]
  exact coefOp_mem_hPolyHom _ (zVarMul_natAdd_mem _ hx)

private theorem wittDagger_mem_hPolyHom {c d : ℤ} (j : Fin (k + 1 + 1)) {x : HPoly A (k + 1 + 1)}
    (hx : x ∈ hPolyHom A (k + 1 + 1) c d) : (hPolyDW 𝔊).wittDagger j x ∈ hPolyHom A (k + 1 + 1) c d := by
  rw [hPolyDW_wittDagger]; exact coefOp_mem_hPolyHom _ hx

theorem brX_mem_hPolyHom (r a b c d : ℕ) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ hPolyHom A (k + 1 + 1) c d) : brX 𝔊 r a b c d M ∈ hPolyHom A (k + 1 + 1) a b := by
  rw [brX_apply]
  have h1 := restrictLast_hz_mem (𝔊 := 𝔊) (wittDagger_mem_hPolyHom (𝔊 := 𝔊) (Fin.last (k + 1)) hM)
  have h2 := restrictLast_hz_mem (𝔊 := 𝔊) (restrictLast_hzDagger_mem (𝔊 := 𝔊) hM)
  have h3 := restrictLast_hzDagger_mem (𝔊 := 𝔊) (restrictLast_hz_mem (𝔊 := 𝔊) hM)
  refine add_mem (sub_mem (hzMulOp_embFactor_mem hM) (Submodule.smul_mem _ _
    (hzMulOp_embFactor_mem ?_))) (Submodule.smul_mem _ _ (sub_mem (hzMulOp_embFactor_mem ?_)
      (Submodule.smul_mem _ _ (hzMulOp_embFactor_mem ?_)))) <;> push_cast <;> assumption

/-- `X^{n,r,r−1}_{a,b,c,d}` maps bidegree `(c, d)` to bidegree `(a, b)`. -/
theorem brXd_mem_hPolyHom (r a b c d : ℕ) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ hPolyHom A (k + 1 + 1) c d) : brXd 𝔊 r a b c d M ∈ hPolyHom A (k + 1 + 1) a b := by
  rw [brXd_apply]
  have hf := wittDagger_mem_hPolyHom (𝔊 := 𝔊) (Fin.last (k + 1)) hM
  have h1 := restrictLast_hzDagger_mem (𝔊 := 𝔊) hM
  have h2 := restrictLast_hzDagger_mem (𝔊 := 𝔊) (restrictLast_hz_mem (𝔊 := 𝔊) hf)
  have h3 := restrictLast_hz_mem (𝔊 := 𝔊) (restrictLast_hzDagger_mem (𝔊 := 𝔊) hf)
  refine add_mem (sub_mem (hzMulOp_embFactor_mem hf) (Submodule.smul_mem _ _
    (hzMulOp_embFactor_mem ?_))) (Submodule.smul_mem _ _ (sub_mem (hzMulOp_embFactor_mem ?_)
      (Submodule.smul_mem _ _ (hzMulOp_embFactor_mem ?_)))) <;> push_cast <;> assumption

private theorem spinEuler_hzMulOp (F : HZPoly (k + 1 + 1)) (x : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).spinEuler (hzMulOp A F x) = hzMulOp A F ((hPolyDW 𝔊).spinEuler x) := by
  simp only [spinEuler, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, witt_hzMulOp_apply,
    wittDagger_hzMulOp_apply]

private theorem spinEuler_apply_eq (x : HPoly A (k + 1 + 1)) :
    (hPolyDW 𝔊).spinEuler x = (T𝔊).spinEuler x +
      (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((hPolyDW 𝔊).witt (Fin.last (k + 1)) x) := by
  rw [spinEuler_eq_restrictLast, LinearMap.add_apply, mul_apply_eq_comp]

/-- **`X^{n,r,r}_{a,b,c,d}` keeps the spinor degree `r`**. -/
theorem spinEuler_brX {r a b c d : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d r) :
    (hPolyDW 𝔊).spinEuler (brX 𝔊 r a b c d M) = (r : ℂ) • brX 𝔊 r a b c d M := by
  obtain ⟨-, -, -, hf, -, -, hβ⟩ := mem_brSub.1 hM
  have s0 : (hPolyDW 𝔊).spinEuler M = (r : ℂ) • M := by
    rw [spinEuler_apply_eq, hf, map_zero, add_zero, hβ]
  have s1 : (hPolyDW 𝔊).spinEuler ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) =
      (r : ℂ) • (T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) := by
    rw [spinEuler_apply_eq, spinEuler_hz_apply, restrictLast_spinEuler_wittDagger_last_apply, hβ,
      witt_last_restrictLast_hz_apply, witt_last_wittDagger_last_apply', hf, map_zero, sub_zero,
      map_neg, wittDagger_last_restrictLast_hz_apply, neg_neg, map_smul, map_smul]
    module
  have s2 : (hPolyDW 𝔊).spinEuler ((T𝔊).hz ((T𝔊).hzDagger M)) = (r : ℂ) • (T𝔊).hz ((T𝔊).hzDagger M) := by
    rw [spinEuler_apply_eq, spinEuler_hz_apply, spinEuler_hzDagger_apply, hβ,
      witt_last_restrictLast_hz_apply, witt_last_restrictLast_hzDagger_apply, hf, map_zero, neg_zero,
      map_zero, neg_zero, map_zero, add_zero, map_add, map_smul, map_smul]
    module
  have s3 : (hPolyDW 𝔊).spinEuler ((T𝔊).hzDagger ((T𝔊).hz M)) = (r : ℂ) • (T𝔊).hzDagger ((T𝔊).hz M) := by
    rw [spinEuler_apply_eq, spinEuler_hzDagger_apply, spinEuler_hz_apply, hβ,
      witt_last_restrictLast_hzDagger_apply, witt_last_restrictLast_hz_apply, hf, map_zero, neg_zero,
      map_zero, neg_zero, map_zero, add_zero, map_sub, map_smul, map_smul]
    module
  rw [brX_apply]
  simp only [map_add, map_sub, map_smul, spinEuler_hzMulOp, s0, s1, s2, s3]
  module

/-- **`X^{n,s+1,s}_{a,b,c,d}` raises the spinor degree `s` of `M^{n−1,s}_{c,d}` to `s + 1`**. -/
theorem spinEuler_brXd {s a b c d : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) :
    (hPolyDW 𝔊).spinEuler (brXd 𝔊 (s + 1) a b c d M) = ((s : ℂ) + 1) • brXd 𝔊 (s + 1) a b c d M := by
  obtain ⟨-, -, -, hf, -, -, hβ⟩ := mem_brSub.1 hM
  have hff : (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = M := by
    rw [witt_last_wittDagger_last_apply', hf, map_zero, sub_zero]
  have s0 : (hPolyDW 𝔊).spinEuler ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) =
      ((s : ℂ) + 1) • (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M := by
    rw [spinEuler_apply_eq, hff, restrictLast_spinEuler_wittDagger_last_apply, hβ, map_smul]
    module
  have s1 : (hPolyDW 𝔊).spinEuler ((T𝔊).hzDagger M) = ((s : ℂ) + 1) • (T𝔊).hzDagger M := by
    rw [spinEuler_apply_eq, spinEuler_hzDagger_apply, hβ, witt_last_restrictLast_hzDagger_apply, hf,
      map_zero, neg_zero, map_zero, add_zero, map_smul]
    module
  have s2 : (hPolyDW 𝔊).spinEuler
      ((T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      ((s : ℂ) + 1) • (T𝔊).hzDagger ((T𝔊).hz ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) := by
    simp only [spinEuler_apply_eq, spinEuler_hzDagger_apply, spinEuler_hz_apply,
      restrictLast_spinEuler_wittDagger_last_apply, hβ, witt_last_restrictLast_hzDagger_apply,
      witt_last_restrictLast_hz_apply, hff, map_neg, neg_neg, wittDagger_last_restrictLast_hzDagger_apply,
      wittDagger_last_restrictLast_hz_apply, map_sub, map_smul]
    module
  have s3 : (hPolyDW 𝔊).spinEuler
      ((T𝔊).hz ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M))) =
      ((s : ℂ) + 1) • (T𝔊).hz ((T𝔊).hzDagger ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) := by
    simp only [spinEuler_apply_eq, spinEuler_hz_apply, spinEuler_hzDagger_apply,
      restrictLast_spinEuler_wittDagger_last_apply, hβ, witt_last_restrictLast_hz_apply,
      witt_last_restrictLast_hzDagger_apply, hff, map_neg, neg_neg, wittDagger_last_restrictLast_hz_apply,
      wittDagger_last_restrictLast_hzDagger_apply, map_add, map_smul]
    module
  rw [brXd_apply]
  simp only [map_add, map_sub, map_smul, spinEuler_hzMulOp, s0, s1, s2, s3]
  module

/-! ### Proposition 6 -/

private theorem mem_hMonSpin_iff_r {a b r : ℕ} {G : HPoly A (k + 1 + 1)} :
    G ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - r) ↔ G ∈ hPolyHom A (k + 1 + 1) a b ∧
      (hPolyDW 𝔊).spinEuler G = (r : ℂ) • G ∧ (hPolyDW 𝔊).hDirac G = 0 ∧
        (hPolyDW 𝔊).hDiracDagger G = 0 := by
  rw [mem_hMonSpin, mem_hPolySpin]
  push_cast
  rw [sub_sub_cancel, and_assoc]

/-- **[BDeSL15, Proposition 6]**: `X^{n,r,r}_{a,b,c,d} M^{n−1,r}_{c,d} ⊆ M^{n,r}_{a,b}`
(`c + r ≠ 0`). -/
theorem brX_mem {r a b c d : ℕ} (hr : (c : ℂ) + r ≠ 0) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d r) : brX 𝔊 r a b c d M ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - r) :=
  mem_hMonSpin_iff_r.2 ⟨brX_mem_hPolyHom r a b c d (mem_brSub.1 hM).1, spinEuler_brX hM,
    hDirac_brX hr hM, hDiracDagger_brX hr hM⟩

/-- **[BDeSL15, Proposition 6]**: `X^{n,s+1,s}_{a,b,c,d} M^{n−1,s}_{c,d} ⊆ M^{n,s+1}_{a,b}`
(`d + n − s − 1 ≠ 0`). -/
theorem brXd_mem {s a b c d : ℕ} (hs : (d : ℂ) + (k + 2) - (s + 1) ≠ 0) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d s) :
    brXd 𝔊 (s + 1) a b c d M ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) :=
  mem_hMonSpin_iff_r.2 ⟨brXd_mem_hPolyHom (s + 1) a b c d (mem_brSub.1 hM).1,
    by rw [spinEuler_brXd hM]; push_cast; rfl, hDirac_brXd hs hM, hDiracDagger_brXd hs hM⟩

/-! ### The Appell property of the embedding factors -/

/-- **`∂_{z_n} X^{n,r,r}_{a,b,c,d} = a X^{n,r,r}_{a−1,b,c,d}`** on `M^{n−1,r}_{c,d}`, by (6). -/
theorem dz_last_brX {r a b c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) :
    (hPolyDW 𝔊).dz (Fin.last (k + 1)) (brX 𝔊 r a b c d M) = (a : ℂ) • brX 𝔊 r (a - 1) b c d M := by
  have hdz := (mem_brSub.1 hM).2.1
  simp only [brX_apply, map_add, map_sub, map_smul, dz_last_hzMulOp_embFactor,
    dz_last_restrictLast_hz_apply, dz_last_restrictLast_hzDagger_apply, dz_last_wittDagger_last_apply,
    hdz, map_zero, add_zero]
  module

/-- **`∂_{z_nᶜ} X^{n,r,r}_{a,b,c,d} = b X^{n,r,r}_{a,b−1,c,d}`** on `M^{n−1,r}_{c,d}`, by (7). -/
theorem dzc_last_brX {r a b c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) :
    (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (brX 𝔊 r a b c d M) = (b : ℂ) • brX 𝔊 r a (b - 1) c d M := by
  have hdzc := (mem_brSub.1 hM).2.2.1
  simp only [brX_apply, map_add, map_sub, map_smul, dzc_last_hzMulOp_embFactor,
    dzc_last_restrictLast_hz_apply, dzc_last_restrictLast_hzDagger_apply,
    dzc_last_wittDagger_last_apply, hdzc, map_zero, add_zero]
  module

theorem dz_last_brXd {r a b c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) :
    (hPolyDW 𝔊).dz (Fin.last (k + 1)) (brXd 𝔊 r a b c d M) = (a : ℂ) • brXd 𝔊 r (a - 1) b c d M := by
  have hdz := (mem_brSub.1 hM).2.1
  simp only [brXd_apply, map_add, map_sub, map_smul, dz_last_hzMulOp_embFactor,
    dz_last_restrictLast_hz_apply, dz_last_restrictLast_hzDagger_apply, dz_last_wittDagger_last_apply,
    hdz, map_zero, add_zero]
  module

theorem dzc_last_brXd {r a b c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) :
    (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (brXd 𝔊 r a b c d M) = (b : ℂ) • brXd 𝔊 r a (b - 1) c d M := by
  have hdzc := (mem_brSub.1 hM).2.2.1
  simp only [brXd_apply, map_add, map_sub, map_smul, dzc_last_hzMulOp_embFactor,
    dzc_last_restrictLast_hz_apply, dzc_last_restrictLast_hzDagger_apply,
    dzc_last_wittDagger_last_apply, hdzc, map_zero, add_zero]
  module

theorem brX_of_lt_left {r a b c d : ℕ} (h : a < c) : brX 𝔊 r a b c d = 0 :=
  LinearMap.ext fun x => by
    simp [brX_apply, embFactor_of_lt_left h, embFactor_of_lt_left (show a < c + 1 by omega), hzMulOp_zero]

theorem brX_of_lt_right {r a b c d : ℕ} (h : b < d) : brX 𝔊 r a b c d = 0 :=
  LinearMap.ext fun x => by
    simp [brX_apply, embFactor_of_lt_right h, embFactor_of_lt_right (show b < d + 1 by omega), hzMulOp_zero]

theorem brXd_of_lt_left {r a b c d : ℕ} (h : a < c) : brXd 𝔊 r a b c d = 0 :=
  LinearMap.ext fun x => by
    simp [brXd_apply, embFactor_of_lt_left h, embFactor_of_lt_left (show a < c + 1 by omega), hzMulOp_zero]

theorem brXd_of_lt_right {r a b c d : ℕ} (h : b < d) : brXd 𝔊 r a b c d = 0 :=
  LinearMap.ext fun x => by
    simp [brXd_apply, embFactor_of_lt_right h, embFactor_of_lt_right (show b < d + 1 by omega), hzMulOp_zero]

/-- `X^{n,r,r}_{a,b,a,b} = 1`. -/
theorem brX_self (r a b : ℕ) (M : HPoly A (k + 1 + 1)) : brX 𝔊 r a b a b M = M := by
  simp [brX_apply, embFactor_self, embFactor_of_lt_left (show a < a + 1 by omega), hzMulOp_zero,
    hzMulOp_one]

/-- `X^{n,r,r−1}_{a,b,a,b} = 𝔣_n†`. -/
theorem brXd_self (r a b : ℕ) (M : HPoly A (k + 1 + 1)) :
    brXd 𝔊 r a b a b M = (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M := by
  simp [brXd_apply, embFactor_self, embFactor_of_lt_left (show a < a + 1 by omega),
    embFactor_of_lt_right (show b < b + 1 by omega), hzMulOp_zero, hzMulOp_one]

/-! ### Proposition 5: the branching of `M^{n,r}_{a,b}`, `0 < r < n` -/

private theorem dz_last_mem_hMonSpin {a b v : ℤ} {G : HPoly A (k + 1 + 1)} (hG : G ∈ hMonSpin 𝔊 a b v) :
    (hPolyDW 𝔊).dz (Fin.last (k + 1)) G ∈ hMonSpin 𝔊 (a - 1) b v := by
  obtain ⟨hS, hD, hDd⟩ := (mem_hMonSpin 𝔊).1 hG
  obtain ⟨hH, hβ⟩ := (mem_hPolySpin 𝔊).1 hS
  refine (mem_hMonSpin 𝔊).2 ⟨(mem_hPolySpin 𝔊).2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [dz_hPolyDW]; exact zVarDer_castAdd_mem _ hH
  · rw [← apply_apply_comm_of_mul_comm G ((hPolyDW 𝔊).dz_mul_spinEuler _), hβ, map_smul]
  · rw [← apply_apply_comm_of_mul_comm G ((hPolyDW 𝔊).dz_mul_hDirac _), hD, map_zero]
  · rw [← apply_apply_comm_of_mul_comm G ((hPolyDW 𝔊).dz_mul_hDiracDagger _), hDd, map_zero]

private theorem dzc_last_mem_hMonSpin {a b v : ℤ} {G : HPoly A (k + 1 + 1)} (hG : G ∈ hMonSpin 𝔊 a b v) :
    (hPolyDW 𝔊).dzc (Fin.last (k + 1)) G ∈ hMonSpin 𝔊 a (b - 1) v := by
  obtain ⟨hS, hD, hDd⟩ := (mem_hMonSpin 𝔊).1 hG
  obtain ⟨hH, hβ⟩ := (mem_hPolySpin 𝔊).1 hS
  refine (mem_hMonSpin 𝔊).2 ⟨(mem_hPolySpin 𝔊).2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [dzc_hPolyDW]; exact zVarDer_natAdd_mem _ hH
  · rw [← apply_apply_comm_of_mul_comm G ((hPolyDW 𝔊).dzc_mul_spinEuler _), hβ, map_smul]
  · rw [← apply_apply_comm_of_mul_comm G ((hPolyDW 𝔊).dzc_mul_hDirac _), hD, map_zero]
  · rw [← apply_apply_comm_of_mul_comm G ((hPolyDW 𝔊).dzc_mul_hDiracDagger _), hDd, map_zero]

private theorem dz_last_eq_zero_of_mem_hPolyHom {b : ℤ} {G : HPoly A (k + 1 + 1)}
    (hG : G ∈ hPolyHom A (k + 1 + 1) 0 b) : (hPolyDW 𝔊).dz (Fin.last (k + 1)) G = 0 := by
  have h := zVarDer_castAdd_mem (Fin.last (k + 1)) hG
  rwa [zero_sub, hPolyHom_eq_bot_of_neg_left (by norm_num), Submodule.mem_bot, ← dz_hPolyDW] at h

private theorem dzc_last_eq_zero_of_mem_hPolyHom {a : ℤ} {G : HPoly A (k + 1 + 1)}
    (hG : G ∈ hPolyHom A (k + 1 + 1) a 0) : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) G = 0 := by
  have h := zVarDer_natAdd_mem (Fin.last (k + 1)) hG
  rwa [zero_sub, hPolyHom_eq_bot_of_neg_right (by norm_num), Submodule.mem_bot, ← dzc_hPolyDW] at h

/-- **The polynomials independent of `z_n`, `z_nᶜ`**: `G ∈ M^{n,r}_{a,b}` with
`∂_{z_n} G = ∂_{z_nᶜ} G = 0` is `M⁰ + 𝔣_n† M¹` with `M⁰ = 𝔣_n 𝔣_n† G ∈ M^{n−1,r}_{a,b}`,
`M¹ = 𝔣_n G ∈ M^{n−1,r−1}_{a,b}`. -/
theorem mem_brSub_of_dz_dzc {a b s : ℕ} {G : HPoly A (k + 1 + 1)}
    (hG : G ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)))
    (hz : (hPolyDW 𝔊).dz (Fin.last (k + 1)) G = 0) (hzc : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) G = 0) :
    (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) G) ∈
        brSub 𝔊 a b (s + 1) ∧
      (hPolyDW 𝔊).witt (Fin.last (k + 1)) G ∈ brSub 𝔊 a b s ∧
      G = (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) G) +
        (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((hPolyDW 𝔊).witt (Fin.last (k + 1)) G) := by
  obtain ⟨hH, hβ, hD, hDd⟩ := mem_hMonSpin_iff_r.1 hG
  rw [hDirac_of_dz_last hz] at hD
  rw [hDiracDagger_of_dzc_last hzc] at hDd
  have hβ' : (T𝔊).spinEuler G = ((s + 1 : ℕ) : ℂ) • G -
      (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((hPolyDW 𝔊).witt (Fin.last (k + 1)) G) := by
    rw [← hβ, spinEuler_apply_eq, add_sub_cancel_right]
  have hfH : ∀ {x : HPoly A (k + 1 + 1)}, x ∈ hPolyHom A (k + 1 + 1) a b →
      (hPolyDW 𝔊).witt (Fin.last (k + 1)) x ∈ hPolyHom A (k + 1 + 1) a b := fun hx => by
    rw [hPolyDW_witt]; exact coefOp_mem_hPolyHom _ hx
  refine ⟨mem_brSub.2 ⟨hfH (wittDagger_mem_hPolyHom _ hH), ?_, ?_, ?_, ?_, ?_, ?_⟩,
    mem_brSub.2 ⟨hfH hH, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [dz_last_witt_last_apply, dz_last_wittDagger_last_apply, hz, map_zero, map_zero]
  · rw [dzc_last_witt_last_apply, dzc_last_wittDagger_last_apply, hzc, map_zero, map_zero]
  · exact witt_last_witt_last_apply _
  · rw [restrictLast_hDirac_witt_last_apply, restrictLast_hDirac_wittDagger_last_apply, hD, map_zero,
      neg_zero, map_zero, neg_zero]
  · rw [restrictLast_hDiracDagger_witt_last_apply, restrictLast_hDiracDagger_wittDagger_last_apply, hDd,
      map_zero, neg_zero, map_zero, neg_zero]
  · rw [restrictLast_spinEuler_witt_last_apply, restrictLast_spinEuler_wittDagger_last_apply, hβ',
      map_sub, map_sub, wittDagger_last_wittDagger_last_apply, map_zero, sub_zero, map_smul, map_smul]
  · rw [dz_last_witt_last_apply, hz, map_zero]
  · rw [dzc_last_witt_last_apply, hzc, map_zero]
  · exact witt_last_witt_last_apply _
  · rw [restrictLast_hDirac_witt_last_apply, hD, map_zero, neg_zero]
  · rw [restrictLast_hDiracDagger_witt_last_apply, hDd, map_zero, neg_zero]
  · rw [restrictLast_spinEuler_witt_last_apply, hβ', map_sub, map_smul,
      witt_last_wittDagger_last_apply', witt_last_witt_last_apply, map_zero, sub_zero]
    push_cast
    module
  · rw [witt_last_wittDagger_last_apply', sub_add_cancel]

variable (𝔊) in
/-- The summand `X^{n,r,r}_{a,b,c,d} M^{n−1,r}_{c,d} ⊕ X^{n,r,r−1}_{a,b,c,d} M^{n−1,r−1}_{c,d}` of (13),
`r = s + 1`. -/
def brPiece (s a b c d : ℕ) : Submodule ℂ (HPoly A (k + 1 + 1)) :=
  (brSub 𝔊 c d (s + 1)).map (brX 𝔊 (s + 1) a b c d) ⊔ (brSub 𝔊 c d s).map (brXd 𝔊 (s + 1) a b c d)

variable (𝔊) in
/-- **The right-hand side of (13)**: `⨁_{c ≤ a} ⨁_{d ≤ b} ⨁_{s ∈ {r−1, r}} X^{n,r,s}_{a,b,c,d} M^{n−1,s}_{c,d}`. -/
def brSpan (s a b : ℕ) : Submodule ℂ (HPoly A (k + 1 + 1)) :=
  ⨆ c ∈ Finset.range (a + 1), ⨆ d ∈ Finset.range (b + 1), brPiece 𝔊 s a b c d

variable (𝔊) in
/-- The summands of (13) with `d = b`. -/
def brTop (s a b : ℕ) : Submodule ℂ (HPoly A (k + 1 + 1)) :=
  ⨆ c ∈ Finset.range (a + 1), brPiece 𝔊 s a b c b

private theorem brPiece_le {s a b c d : ℕ} (hs : s ≤ k) :
    brPiece 𝔊 s a b c d ≤ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) := by
  refine sup_le (Submodule.map_le_iff_le_comap.2 fun M hM => brX_mem ?_ hM)
    (Submodule.map_le_iff_le_comap.2 fun M hM => brXd_mem ?_ hM)
  · exact natCast_add_ne_zero' (c + s) (by push_cast; ring) rfl
  · exact natCast_add_ne_zero' (d + (k - s)) (by push_cast [Nat.cast_sub hs]; ring) rfl

theorem brSpan_le {s a b : ℕ} (hs : s ≤ k) :
    brSpan 𝔊 s a b ≤ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) :=
  iSup₂_le fun _ _ => iSup₂_le fun _ _ => brPiece_le hs

private theorem brTop_le_brSpan (s a b : ℕ) : brTop 𝔊 s a b ≤ brSpan 𝔊 s a b :=
  iSup₂_le fun c hc => le_trans (le_iSup₂_of_le b (Finset.self_mem_range_succ b) le_rfl)
    (le_iSup₂_of_le (f := fun c _ => ⨆ d ∈ Finset.range (b + 1), brPiece 𝔊 s a b c d) c hc le_rfl)

private theorem brPiece_le_map_dzc {s a b c d : ℕ} (hb : b ≠ 0) :
    brPiece 𝔊 s a (b - 1) c d ≤ (brPiece 𝔊 s a b c d).map ((hPolyDW 𝔊).dzc (Fin.last (k + 1))) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  refine sup_le ?_ ?_ <;> rintro _ ⟨M, hM, rfl⟩
  · refine ⟨(b : ℂ)⁻¹ • brX 𝔊 (s + 1) a b c d M, Submodule.smul_mem _ _
      (Submodule.mem_sup_left ⟨M, hM, rfl⟩), ?_⟩
    rw [map_smul, dzc_last_brX hM, smul_smul, inv_mul_cancel₀ hb', one_smul]
  · refine ⟨(b : ℂ)⁻¹ • brXd 𝔊 (s + 1) a b c d M, Submodule.smul_mem _ _
      (Submodule.mem_sup_right ⟨M, hM, rfl⟩), ?_⟩
    rw [map_smul, dzc_last_brXd hM, smul_smul, inv_mul_cancel₀ hb', one_smul]

private theorem brPiece_le_map_dz {s a b c d : ℕ} (ha : a ≠ 0) :
    brPiece 𝔊 s (a - 1) b c d ≤ (brPiece 𝔊 s a b c d).map ((hPolyDW 𝔊).dz (Fin.last (k + 1))) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  refine sup_le ?_ ?_ <;> rintro _ ⟨M, hM, rfl⟩
  · refine ⟨(a : ℂ)⁻¹ • brX 𝔊 (s + 1) a b c d M, Submodule.smul_mem _ _
      (Submodule.mem_sup_left ⟨M, hM, rfl⟩), ?_⟩
    rw [map_smul, dz_last_brX hM, smul_smul, inv_mul_cancel₀ ha', one_smul]
  · refine ⟨(a : ℂ)⁻¹ • brXd 𝔊 (s + 1) a b c d M, Submodule.smul_mem _ _
      (Submodule.mem_sup_right ⟨M, hM, rfl⟩), ?_⟩
    rw [map_smul, dz_last_brXd hM, smul_smul, inv_mul_cancel₀ ha', one_smul]

private theorem brSpan_le_map_dzc {s a b : ℕ} (hb : b ≠ 0) :
    brSpan 𝔊 s a (b - 1) ≤ (brSpan 𝔊 s a b).map ((hPolyDW 𝔊).dzc (Fin.last (k + 1))) := by
  refine iSup₂_le fun c hc => iSup₂_le fun d hd => (brPiece_le_map_dzc hb).trans
    (Submodule.map_mono ?_)
  refine le_trans (le_iSup₂_of_le d ?_ le_rfl)
    (le_iSup₂_of_le (f := fun c _ => ⨆ d ∈ Finset.range (b + 1), brPiece 𝔊 s a b c d) c hc le_rfl)
  simp only [Finset.mem_range] at hd ⊢; omega

private theorem brTop_le_map_dz {s a b : ℕ} (ha : a ≠ 0) :
    brTop 𝔊 s (a - 1) b ≤ (brTop 𝔊 s a b).map ((hPolyDW 𝔊).dz (Fin.last (k + 1))) := by
  refine iSup₂_le fun c hc => (brPiece_le_map_dz ha).trans (Submodule.map_mono ?_)
  exact le_iSup₂_of_le (f := fun c _ => brPiece 𝔊 s a b c b) c
    (by simp only [Finset.mem_range] at hc ⊢; omega) le_rfl

private theorem dzc_last_of_mem_brTop {s a b : ℕ} {x : HPoly A (k + 1 + 1)} (hx : x ∈ brTop 𝔊 s a b) :
    (hPolyDW 𝔊).dzc (Fin.last (k + 1)) x = 0 := by
  suffices h : brTop 𝔊 s a b ≤ LinearMap.ker ((hPolyDW 𝔊).dzc (Fin.last (k + 1))) from h hx
  refine iSup₂_le fun c _ => sup_le ?_ ?_ <;> rintro _ ⟨M, hM, rfl⟩ <;> rw [LinearMap.mem_ker]
  · rw [dzc_last_brX hM]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [Nat.cast_zero, zero_smul]
    · rw [brX_of_lt_right (by omega), LinearMap.zero_apply, smul_zero]
  · rw [dzc_last_brXd hM]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [Nat.cast_zero, zero_smul]
    · rw [brXd_of_lt_right (by omega), LinearMap.zero_apply, smul_zero]

private theorem mem_brTop_of_dz_dzc {s a b : ℕ} {G : HPoly A (k + 1 + 1)}
    (hG : G ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)))
    (hz : (hPolyDW 𝔊).dz (Fin.last (k + 1)) G = 0) (hzc : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) G = 0) :
    G ∈ brTop 𝔊 s a b := by
  obtain ⟨h0, h1, e⟩ := mem_brSub_of_dz_dzc hG hz hzc
  refine (le_iSup₂_of_le (f := fun c _ => brPiece 𝔊 s a b c b) a (Finset.self_mem_range_succ a)
    le_rfl) ?_
  rw [e]
  exact add_mem (Submodule.mem_sup_left ⟨_, h0, brX_self _ _ _ _⟩)
    (Submodule.mem_sup_right ⟨_, h1, brXd_self _ _ _ _⟩)

/-- The `h`-monogenics of `M^{n,r}_{a,b}` killed by `∂_{z_nᶜ}` lie in the summands with `d = b`. -/
theorem mem_brTop_of_dzc {s a b : ℕ} (hs : s ≤ k) {G : HPoly A (k + 1 + 1)}
    (hG : G ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)))
    (hzc : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) G = 0) : G ∈ brTop 𝔊 s a b := by
  induction a generalizing G with
  | zero =>
    exact mem_brTop_of_dz_dzc hG (dz_last_eq_zero_of_mem_hPolyHom (𝔊 := 𝔊) (mem_hMonSpin_iff_r.1 hG).1) hzc
  | succ a ih =>
    have h1 : (hPolyDW 𝔊).dz (Fin.last (k + 1)) G ∈
        hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) := by
      simpa using dz_last_mem_hMonSpin hG
    have h2 : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) ((hPolyDW 𝔊).dz (Fin.last (k + 1)) G) = 0 := by
      rw [apply_apply_comm_of_mul_comm G (((hPolyDW 𝔊).dz_mul_dzc _ _).symm), hzc, map_zero]
    obtain ⟨x, hx, hxe⟩ := brTop_le_map_dz (𝔊 := 𝔊) (a := a + 1) (b := b) (s := s) a.succ_ne_zero
      (by simpa using ih h1 h2)
    have hx' : x ∈ hMonSpin 𝔊 (a + 1 : ℕ) b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) :=
      brSpan_le hs (brTop_le_brSpan _ _ _ hx)
    have := mem_brTop_of_dz_dzc (sub_mem hG hx') (by rw [map_sub, hxe, sub_self])
      (by rw [map_sub, hzc, dzc_last_of_mem_brTop hx, sub_self])
    simpa using add_mem this hx

/-- **[BDeSL15, Proposition 5], the spanning**: `M^{n,r}_{a,b} ⊆ ⨁ X^{n,r,s}_{a,b,c,d} M^{n−1,s}_{c,d}`,
`r = s + 1 < n`. -/
theorem hMonSpin_le_brSpan {s a b : ℕ} (hs : s ≤ k) :
    hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) ≤ brSpan 𝔊 s a b := by
  intro G hG
  induction b generalizing G with
  | zero =>
    exact brTop_le_brSpan _ _ _ (mem_brTop_of_dzc hs hG
      (dzc_last_eq_zero_of_mem_hPolyHom (𝔊 := 𝔊) (mem_hMonSpin_iff_r.1 hG).1))
  | succ b ih =>
    have h1 : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) G ∈
        hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) := by
      simpa using dzc_last_mem_hMonSpin hG
    obtain ⟨x, hx, hxe⟩ := brSpan_le_map_dzc (𝔊 := 𝔊) (a := a) (b := b + 1) (s := s)
      b.succ_ne_zero (by simpa using ih h1)
    have hx' := brSpan_le hs hx
    have := mem_brTop_of_dzc hs (sub_mem hG hx') (by rw [map_sub, hxe, sub_self])
    simpa using add_mem (brTop_le_brSpan _ _ _ this) hx

private theorem sum_range_succ_of_last_eq_zero {M : Type*} [AddCommMonoid M] {a : ℕ} (f : ℕ → M)
    (h : f a = 0) : ∑ c ∈ Finset.range (a + 1), f c = ∑ c ∈ Finset.range a, f c := by
  rw [Finset.sum_range_succ, h, add_zero]

/-- **[BDeSL15, Proposition 5], the directness**: `∑_{c ≤ a, d ≤ b} (X^{n,r,r}_{a,b,c,d} M_{c,d} +
X^{n,r,r−1}_{a,b,c,d} M'_{c,d}) = 0` with `M_{c,d} ∈ M^{n−1,r}_{c,d}`, `M'_{c,d} ∈ M^{n−1,r−1}_{c,d}`
forces all `M_{c,d}`, `M'_{c,d}` to vanish, by `∂_{z_n}`, `∂_{z_nᶜ}` and `M + 𝔣_n† M' = 0`. -/
theorem brX_independent {s : ℕ} (M M' : ℕ → ℕ → HPoly A (k + 1 + 1))
    (hM : ∀ c d, M c d ∈ brSub 𝔊 c d (s + 1)) (hM' : ∀ c d, M' c d ∈ brSub 𝔊 c d s) :
    ∀ a b : ℕ, ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      (brX 𝔊 (s + 1) a b c d (M c d) + brXd 𝔊 (s + 1) a b c d (M' c d)) = 0 →
        ∀ c ≤ a, ∀ d ≤ b, M c d = 0 ∧ M' c d = 0 := by
  intro a b
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ N ih =>
  intro hsum
  -- the summands with `c < a`
  have hA : ∀ c < a, ∀ d ≤ b, M c d = 0 ∧ M' c d = 0 := by
    intro c hc d hd
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine ih (a' + b) (by omega) a' b rfl ?_ c (by omega) d hd
    have e := congrArg ((hPolyDW 𝔊).dz (Fin.last (k + 1))) hsum
    simp only [map_sum, map_add, dz_last_brX (hM _ _), dz_last_brXd (hM' _ _), ← smul_add,
      ← Finset.smul_sum, map_zero, Nat.add_sub_cancel] at e
    rw [sum_range_succ_of_last_eq_zero _ (Finset.sum_eq_zero fun d _ => by
      rw [brX_of_lt_left (by omega), brXd_of_lt_left (by omega), LinearMap.zero_apply,
        LinearMap.zero_apply, add_zero])] at e
    exact (smul_eq_zero.1 e).resolve_left (by exact_mod_cast a'.succ_ne_zero)
  -- the summands with `d < b`
  have hB : ∀ c ≤ a, ∀ d < b, M c d = 0 ∧ M' c d = 0 := by
    intro c hc d hd
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    refine ih (a + b') (by omega) a b' rfl ?_ c hc d (by omega)
    have e := congrArg ((hPolyDW 𝔊).dzc (Fin.last (k + 1))) hsum
    simp only [map_sum, map_add, dzc_last_brX (hM _ _), dzc_last_brXd (hM' _ _), ← smul_add,
      ← Finset.smul_sum, map_zero, Nat.add_sub_cancel] at e
    rw [Finset.sum_congr rfl fun c _ => sum_range_succ_of_last_eq_zero _ (by
      rw [brX_of_lt_right (by omega), brXd_of_lt_right (by omega), LinearMap.zero_apply,
        LinearMap.zero_apply, add_zero])] at e
    exact (smul_eq_zero.1 e).resolve_left (by exact_mod_cast b'.succ_ne_zero)
  -- the summand `c = a`, `d = b`
  have hab : M a b = 0 ∧ M' a b = 0 := by
    rw [Finset.sum_eq_single a (fun c hc hca => Finset.sum_eq_zero fun d hd => by
        have := hA c (by simp only [Finset.mem_range] at hc; omega) d
          (by simp only [Finset.mem_range] at hd; omega)
        rw [this.1, this.2, map_zero, map_zero, add_zero])
        (fun h => absurd (Finset.self_mem_range_succ a) h),
      Finset.sum_eq_single b (fun d hd hdb => by
        have := hB a le_rfl d (by simp only [Finset.mem_range] at hd; omega)
        rw [this.1, this.2, map_zero, map_zero, add_zero])
        (fun h => absurd (Finset.self_mem_range_succ b) h), brX_self, brXd_self] at hsum
    exact ((hPolyDW 𝔊).eq_zero_of_add_wittDagger_last (mem_brSub.1 (hM a b)).2.2.2.1
      (mem_brSub.1 (hM' a b)).2.2.2.1).1 hsum
  intro c hc d hd
  rcases lt_or_eq_of_le hc with hc | rfl
  · exact hA c hc d hd
  rcases lt_or_eq_of_le hd with hd | rfl
  · exact hB c le_rfl d hd
  · exact hab

/-! ### Remark 1: `r = 0` and `r = n` -/

/-- `F^n_{0,b,0,d} = C(b, d) (z_nᶜ)^{b−d}`. -/
theorem embFactor_zero_zero (b d : ℕ) (hd : d ≤ b) :
    embFactor (k + 1) 0 b 0 d = ((b.choose d : ℕ) : ℂ) • X (zcLastVar (k + 1)) ^ (b - d) := by
  rw [embFactor_of_le le_rfl hd, embF, Nat.sub_self, Finset.sum_range_one, efMon_of_le le_rfl
    (Nat.zero_le _), pow_zero, one_mul, pow_zero, one_mul, smul_eq_C_mul, Nat.sub_zero]
  congr 2
  simp only [efCoef, Nat.factorial_zero, pow_zero, one_mul, zero_add, Nat.sub_zero, add_zero,
    mul_one, Nat.add_sub_cancel' hd]
  rw [Nat.choose_eq_factorial_div_factorial hd]
  have h1 := Nat.factorial_ne_zero d
  have h2 := Nat.factorial_ne_zero (b - d)
  have h3 := Nat.factorial_ne_zero (d + (k + 1) - 1)
  rw [Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hd) (by positivity)]
  push_cast
  field_simp

/-- `F^n_{a,0,c,0} = C(a, c) z_n^{a−c}`. -/
theorem embFactor_zero_zero' (a c : ℕ) (hc : c ≤ a) :
    embFactor (k + 1) a 0 c 0 = ((a.choose c : ℕ) : ℂ) • X (zLastVar (k + 1)) ^ (a - c) := by
  rw [embFactor_of_le hc le_rfl, embF, Finset.sum_eq_single 0 (fun i _ hi => by
      rw [efMon_of_lt_right (by omega), mul_zero]) (by simp), efMon_of_le (Nat.zero_le _) le_rfl,
    pow_zero, one_mul, Nat.sub_self, pow_zero, mul_one, smul_eq_C_mul, Nat.sub_zero]
  congr 2
  simp only [efCoef, Nat.factorial_zero, pow_zero, one_mul, add_zero, Nat.sub_zero, mul_one,
    Nat.add_sub_cancel' hc]
  rw [Nat.choose_eq_factorial_div_factorial hc]
  have h1 := Nat.factorial_ne_zero c
  have h2 := Nat.factorial_ne_zero (a - c)
  have h3 := Nat.factorial_ne_zero (c + (k + 1) - 1)
  rw [Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hc) (by positivity)]
  push_cast
  field_simp

/-- **[BDeSL15, Proposition 6], `r = 0`**: `X^{n,0,0}_{0,b,0,d} = F^n_{0,b,0,d}`. -/
theorem brX_zero (b d : ℕ) : brX 𝔊 0 0 b 0 d = hzMulOp A (embFactor (k + 1) 0 b 0 d) :=
  LinearMap.ext fun x => by
    simp [brX_apply, embFactor_of_lt_left (show 0 < 0 + 1 by omega), hzMulOp_zero]

/-- **[BDeSL15, Proposition 6], `r = n`**: `X^{n,n,n−1}_{a,0,c,0} = F^n_{a,0,c,0} 𝔣_n†`. -/
theorem brXd_top (a c : ℕ) :
    brXd 𝔊 (k + 1 + 1) a 0 c 0 =
      hzMulOp A (embFactor (k + 1) a 0 c 0) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) :=
  LinearMap.ext fun x => by
    simp [brXd_apply, embFactor_of_lt_right (show 0 < 0 + 1 by omega), hzMulOp_zero,
      mul_apply_eq_comp]

private theorem witt_wittDagger_mem_brSub {a b r : ℕ} {G : HPoly A (k + 1 + 1)}
    (hG : G ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - r))
    (hz : (hPolyDW 𝔊).dz (Fin.last (k + 1)) G = 0) (hzc : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) G = 0) :
    (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) G) ∈
      brSub 𝔊 a b r := by
  obtain ⟨hH, hβ, hD, hDd⟩ := mem_hMonSpin_iff_r.1 hG
  rw [hDirac_of_dz_last hz] at hD
  rw [hDiracDagger_of_dzc_last hzc] at hDd
  have hβ' : (T𝔊).spinEuler G = (r : ℂ) • G -
      (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) ((hPolyDW 𝔊).witt (Fin.last (k + 1)) G) := by
    rw [← hβ, spinEuler_apply_eq, add_sub_cancel_right]
  refine mem_brSub.2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPolyDW_witt]; exact coefOp_mem_hPolyHom _ (wittDagger_mem_hPolyHom _ hH)
  · rw [dz_last_witt_last_apply, dz_last_wittDagger_last_apply, hz, map_zero, map_zero]
  · rw [dzc_last_witt_last_apply, dzc_last_wittDagger_last_apply, hzc, map_zero, map_zero]
  · exact witt_last_witt_last_apply _
  · rw [restrictLast_hDirac_witt_last_apply, restrictLast_hDirac_wittDagger_last_apply, hD, map_zero,
      neg_zero, map_zero, neg_zero]
  · rw [restrictLast_hDiracDagger_witt_last_apply, restrictLast_hDiracDagger_wittDagger_last_apply, hDd,
      map_zero, neg_zero, map_zero, neg_zero]
  · rw [restrictLast_spinEuler_witt_last_apply, restrictLast_spinEuler_wittDagger_last_apply, hβ',
      map_sub, map_sub, wittDagger_last_wittDagger_last_apply, map_zero, sub_zero, map_smul, map_smul]

/-- `M^{n,0}_{0,b}`: the values are killed by `𝔣_n`. -/
private theorem witt_last_eq_zero_of_spin_zero {a b : ℕ} {G : HPoly A (k + 1 + 1)}
    (hG : G ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (0 : ℕ))) :
    (hPolyDW 𝔊).witt (Fin.last (k + 1)) G = 0 := by
  have hβ := (mem_hMonSpin_iff_r.1 hG).2.1
  refine (T𝔊).eq_zero_of_spinEuler_eq_smul (c := -1) ?_ fun i _ h => ?_
  · rw [restrictLast_spinEuler_witt_last_apply, show (T𝔊).spinEuler G = -(hPolyDW 𝔊).wittDagger
        (Fin.last (k + 1)) ((hPolyDW 𝔊).witt (Fin.last (k + 1)) G) by
      rw [← sub_eq_zero, sub_neg_eq_add, ← spinEuler_apply_eq, hβ, Nat.cast_zero, zero_smul],
      map_neg, witt_last_wittDagger_last_apply', witt_last_witt_last_apply, map_zero, sub_zero]
    module
  · have : ((i : ℕ) : ℝ) = -1 := by exact_mod_cast congrArg Complex.re h.symm
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- `M^{n,n}_{a,0}`: the values have an `𝔣_n†`-factor. -/
private theorem witt_wittDagger_eq_zero_of_spin_top {a b : ℕ} {G : HPoly A (k + 1 + 1)}
    (hG : G ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (k + 1 + 1 : ℕ)))
    (hz : (hPolyDW 𝔊).dz (Fin.last (k + 1)) G = 0) (hzc : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) G = 0) :
    (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) G) = 0 := by
  have h := (mem_brSub.1 (witt_wittDagger_mem_brSub hG hz hzc)).2.2.2.2.2.2
  refine (T𝔊).eq_zero_of_spinEuler_eq_smul h fun i hi e => ?_
  have hi' := Finset.mem_range.1 hi
  have : ((k + 1 + 1 : ℕ) : ℂ) = (i : ℂ) := e
  have := Nat.cast_injective this
  omega

theorem brX_zero_mem {b d : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 0 d 0) :
    brX 𝔊 0 0 b 0 d M ∈ hMonSpin 𝔊 (0 : ℕ) b (((k + 1 + 1 : ℕ) : ℤ) - (0 : ℕ)) := by
  obtain ⟨hH, hdz, hdzc, hf, hD, hDd, hβ⟩ := mem_brSub.1 hM
  rw [brX_zero]
  refine mem_hMonSpin_iff_r.2 ⟨hzMulOp_embFactor_mem hH, ?_, ?_, ?_⟩
  · rw [spinEuler_hzMulOp, spinEuler_apply_eq, hf, map_zero, add_zero, hβ, Nat.cast_zero, zero_smul,
      zero_smul, map_zero]
  · rw [hDirac_hzMulOp_embFactor, hDirac_of_dz_last hdz, hD]
    simp [embFactor_of_lt_left, hzMulOp_zero]
  · rw [hDiracDagger_hzMulOp_embFactor, hDiracDagger_of_dzc_last hdzc, hDd, hf]
    simp

theorem brXd_top_mem {a c : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c 0 (k + 1)) :
    brXd 𝔊 (k + 1 + 1) a 0 c 0 M ∈
      hMonSpin 𝔊 a (0 : ℕ) (((k + 1 + 1 : ℕ) : ℤ) - (k + 1 + 1 : ℕ)) := by
  obtain ⟨hH, hdz, hdzc, hf, hD, hDd, hβ⟩ := mem_brSub.1 hM
  have hff : (hPolyDW 𝔊).witt (Fin.last (k + 1)) ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M) = M := by
    rw [witt_last_wittDagger_last_apply', hf, map_zero, sub_zero]
  rw [brXd_top, mul_apply_eq_comp]
  refine mem_hMonSpin_iff_r.2 ⟨hzMulOp_embFactor_mem (wittDagger_mem_hPolyHom _ hH), ?_, ?_, ?_⟩
  · rw [spinEuler_hzMulOp, spinEuler_apply_eq, hff, restrictLast_spinEuler_wittDagger_last_apply, hβ]
    simp only [map_add, map_smul]
    push_cast
    module
  · rw [hDirac_hzMulOp_embFactor, hDirac_of_dz_last (by rw [dz_last_wittDagger_last_apply, hdz,
      map_zero]), restrictLast_hDirac_wittDagger_last_apply, hD, wittDagger_last_wittDagger_last_apply]
    simp
  · rw [hDiracDagger_hzMulOp_embFactor, hDiracDagger_of_dzc_last (by rw [dzc_last_wittDagger_last_apply,
      hdzc, map_zero]), restrictLast_hDiracDagger_wittDagger_last_apply, hDd]
    simp [embFactor_of_lt_right, hzMulOp_zero]

/-- **[BDeSL15, Remark 1], `r = 0`, the spanning**: `M^{n,0}_{0,b} ⊆ ⨁_{d ≤ b} X^{n,0,0}_{0,b,0,d} M^{n−1,0}_{0,d}`. -/
theorem hMonSpin_zero_le (b : ℕ) :
    hMonSpin 𝔊 (0 : ℕ) b (((k + 1 + 1 : ℕ) : ℤ) - (0 : ℕ)) ≤
      ⨆ d ∈ Finset.range (b + 1), (brSub 𝔊 0 d 0).map (brX 𝔊 0 0 b 0 d) := by
  intro G hG
  induction b generalizing G with
  | zero =>
    have hz := dz_last_eq_zero_of_mem_hPolyHom (𝔊 := 𝔊) (mem_hMonSpin_iff_r.1 hG).1
    have hzc := dzc_last_eq_zero_of_mem_hPolyHom (𝔊 := 𝔊) (mem_hMonSpin_iff_r.1 hG).1
    refine (le_iSup₂_of_le (f := fun d _ => (brSub 𝔊 0 d 0).map (brX 𝔊 0 0 0 0 d)) 0
      (by simp) le_rfl) ⟨_, witt_wittDagger_mem_brSub hG hz hzc, ?_⟩
    rw [brX_self, witt_last_wittDagger_last_apply', witt_last_eq_zero_of_spin_zero hG, map_zero,
      sub_zero]
  | succ b ih =>
    have hz := dz_last_eq_zero_of_mem_hPolyHom (𝔊 := 𝔊) (mem_hMonSpin_iff_r.1 hG).1
    have h1 := ih (by simpa using dzc_last_mem_hMonSpin hG)
    -- lift `∂_{z_nᶜ} G` to the summands of degree `b + 1`
    have hlift : (⨆ d ∈ Finset.range (b + 1), (brSub 𝔊 0 d 0).map (brX 𝔊 0 0 b 0 d)) ≤
        (⨆ d ∈ Finset.range (b + 1 + 1), (brSub 𝔊 0 d 0).map (brX 𝔊 0 0 (b + 1) 0 d)).map
          ((hPolyDW 𝔊).dzc (Fin.last (k + 1))) := by
      refine iSup₂_le fun d hd => ?_
      rintro _ ⟨M, hM, rfl⟩
      refine ⟨((b + 1 : ℕ) : ℂ)⁻¹ • brX 𝔊 0 0 (b + 1) 0 d M, Submodule.smul_mem _ _
        ((le_iSup₂_of_le (f := fun d _ => (brSub 𝔊 0 d 0).map (brX 𝔊 0 0 (b + 1) 0 d)) d
          (by simp only [Finset.mem_range] at hd ⊢; omega) le_rfl) ⟨M, hM, rfl⟩), ?_⟩
      rw [map_smul, dzc_last_brX hM, smul_smul, inv_mul_cancel₀ (by exact_mod_cast b.succ_ne_zero),
        one_smul, Nat.add_sub_cancel]
    obtain ⟨x, hx, hxe⟩ := hlift h1
    have hle : (⨆ d ∈ Finset.range (b + 1 + 1), (brSub 𝔊 0 d 0).map (brX 𝔊 0 0 (b + 1) 0 d)) ≤
        hMonSpin 𝔊 (0 : ℕ) (b + 1 : ℕ) (((k + 1 + 1 : ℕ) : ℤ) - (0 : ℕ)) :=
      iSup₂_le fun d _ => Submodule.map_le_iff_le_comap.2 fun M hM => brX_zero_mem hM
    have hxmem := hle hx
    have hG' := sub_mem hG hxmem
    have hz' := dz_last_eq_zero_of_mem_hPolyHom (𝔊 := 𝔊) (mem_hMonSpin_iff_r.1 hG').1
    have hzc' : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (G - x) = 0 := by rw [map_sub, hxe, sub_self]
    have hbase : G - x ∈ (brSub 𝔊 0 (b + 1) 0).map (brX 𝔊 0 0 (b + 1) 0 (b + 1)) :=
      ⟨_, witt_wittDagger_mem_brSub hG' hz' hzc', by
        rw [brX_self, witt_last_wittDagger_last_apply', witt_last_eq_zero_of_spin_zero hG', map_zero,
          sub_zero]⟩
    simpa using add_mem ((le_iSup₂_of_le (f := fun d _ => (brSub 𝔊 0 d 0).map
      (brX 𝔊 0 0 (b + 1) 0 d)) (b + 1) (Finset.self_mem_range_succ _) le_rfl) hbase) hx

/-- **[BDeSL15, Remark 1], `r = n`, the spanning**:
`M^{n,n}_{a,0} ⊆ ⨁_{c ≤ a} X^{n,n,n−1}_{a,0,c,0} M^{n−1,n−1}_{c,0}`. -/
theorem hMonSpin_top_le (a : ℕ) :
    hMonSpin 𝔊 a (0 : ℕ) (((k + 1 + 1 : ℕ) : ℤ) - (k + 1 + 1 : ℕ)) ≤
      ⨆ c ∈ Finset.range (a + 1), (brSub 𝔊 c 0 (k + 1)).map (brXd 𝔊 (k + 1 + 1) a 0 c 0) := by
  intro G hG
  have hbase : ∀ {a : ℕ} {G : HPoly A (k + 1 + 1)},
      G ∈ hMonSpin 𝔊 a (0 : ℕ) (((k + 1 + 1 : ℕ) : ℤ) - (k + 1 + 1 : ℕ)) →
      (hPolyDW 𝔊).dz (Fin.last (k + 1)) G = 0 →
      G ∈ (brSub 𝔊 a 0 (k + 1)).map (brXd 𝔊 (k + 1 + 1) a 0 a 0) := fun {a G} hG hz => by
    have hzc := dzc_last_eq_zero_of_mem_hPolyHom (𝔊 := 𝔊) (mem_hMonSpin_iff_r.1 hG).1
    obtain ⟨-, h1, e⟩ := mem_brSub_of_dz_dzc (s := k + 1) hG hz hzc
    refine ⟨_, h1, ?_⟩
    rw [brXd_self]
    nth_rewrite 2 [e]
    rw [witt_wittDagger_eq_zero_of_spin_top hG hz hzc, zero_add]
  induction a generalizing G with
  | zero =>
    exact (le_iSup₂_of_le (f := fun c _ => (brSub 𝔊 c 0 (k + 1)).map (brXd 𝔊 (k + 1 + 1) 0 0 c 0)) 0
      (by simp) le_rfl) (hbase hG (dz_last_eq_zero_of_mem_hPolyHom (𝔊 := 𝔊) (mem_hMonSpin_iff_r.1 hG).1))
  | succ a ih =>
    have h1 := ih (by simpa using dz_last_mem_hMonSpin hG)
    have hlift : (⨆ c ∈ Finset.range (a + 1), (brSub 𝔊 c 0 (k + 1)).map (brXd 𝔊 (k + 1 + 1) a 0 c 0)) ≤
        (⨆ c ∈ Finset.range (a + 1 + 1),
          (brSub 𝔊 c 0 (k + 1)).map (brXd 𝔊 (k + 1 + 1) (a + 1) 0 c 0)).map
          ((hPolyDW 𝔊).dz (Fin.last (k + 1))) := by
      refine iSup₂_le fun c hc => ?_
      rintro _ ⟨M, hM, rfl⟩
      refine ⟨((a + 1 : ℕ) : ℂ)⁻¹ • brXd 𝔊 (k + 1 + 1) (a + 1) 0 c 0 M, Submodule.smul_mem _ _
        ((le_iSup₂_of_le (f := fun c _ => (brSub 𝔊 c 0 (k + 1)).map
          (brXd 𝔊 (k + 1 + 1) (a + 1) 0 c 0)) c
          (by simp only [Finset.mem_range] at hc ⊢; omega) le_rfl) ⟨M, hM, rfl⟩), ?_⟩
      rw [map_smul, dz_last_brXd hM, smul_smul, inv_mul_cancel₀ (by exact_mod_cast a.succ_ne_zero),
        one_smul, Nat.add_sub_cancel]
    obtain ⟨x, hx, hxe⟩ := hlift h1
    have hle : (⨆ c ∈ Finset.range (a + 1 + 1),
        (brSub 𝔊 c 0 (k + 1)).map (brXd 𝔊 (k + 1 + 1) (a + 1) 0 c 0)) ≤
        hMonSpin 𝔊 (a + 1 : ℕ) (0 : ℕ) (((k + 1 + 1 : ℕ) : ℤ) - (k + 1 + 1 : ℕ)) :=
      iSup₂_le fun c _ => Submodule.map_le_iff_le_comap.2 fun M hM => brXd_top_mem hM
    have hxmem := hle hx
    have hG' := sub_mem hG hxmem
    simpa using add_mem ((le_iSup₂_of_le (f := fun c _ => (brSub 𝔊 c 0 (k + 1)).map
      (brXd 𝔊 (k + 1 + 1) (a + 1) 0 c 0)) (a + 1) (Finset.self_mem_range_succ _) le_rfl)
      (hbase hG' (by rw [map_sub, hxe, sub_self]))) hx

/-- **[BDeSL15, Remark 1], `r = 0`, the directness**. -/
theorem brX_zero_independent (M : ℕ → HPoly A (k + 1 + 1)) (hM : ∀ d, M d ∈ brSub 𝔊 0 d 0) :
    ∀ b : ℕ, ∑ d ∈ Finset.range (b + 1), brX 𝔊 0 0 b 0 d (M d) = 0 → ∀ d ≤ b, M d = 0 := by
  intro b
  induction b with
  | zero => intro h d hd; rw [Finset.sum_range_one, brX_self] at h; rwa [Nat.le_zero.1 hd]
  | succ b ih =>
    intro h
    have e := congrArg ((hPolyDW 𝔊).dzc (Fin.last (k + 1))) h
    simp only [map_sum, dzc_last_brX (hM _), ← Finset.smul_sum, map_zero, Nat.add_sub_cancel] at e
    rw [sum_range_succ_of_last_eq_zero _ (by rw [brX_of_lt_right (by omega), LinearMap.zero_apply])]
      at e
    have hlow := ih ((smul_eq_zero.1 e).resolve_left (by exact_mod_cast b.succ_ne_zero))
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun d hd => by
      rw [hlow d (by simp only [Finset.mem_range] at hd; omega), map_zero], zero_add, brX_self] at h
    intro d hd
    rcases lt_or_eq_of_le hd with hd | rfl
    · exact hlow d (by omega)
    · exact h

/-- **[BDeSL15, Remark 1], `r = n`, the directness**. -/
theorem brXd_top_independent (M : ℕ → HPoly A (k + 1 + 1)) (hM : ∀ c, M c ∈ brSub 𝔊 c 0 (k + 1)) :
    ∀ a : ℕ, ∑ c ∈ Finset.range (a + 1), brXd 𝔊 (k + 1 + 1) a 0 c 0 (M c) = 0 → ∀ c ≤ a, M c = 0 := by
  have hf : ∀ c, M c = 0 ↔ (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) (M c) = 0 := fun c =>
    ⟨fun h => by rw [h, map_zero], fun h => by
      have e := witt_last_wittDagger_last_apply' (hPolyDW 𝔊) (M c)
      rw [(mem_brSub.1 (hM c)).2.2.2.1, map_zero, sub_zero, h, map_zero] at e
      exact e.symm⟩
  intro a
  induction a with
  | zero => intro h c hc; rw [Finset.sum_range_one, brXd_self] at h; rw [Nat.le_zero.1 hc, hf]; exact h
  | succ a ih =>
    intro h
    have e := congrArg ((hPolyDW 𝔊).dz (Fin.last (k + 1))) h
    simp only [map_sum, dz_last_brXd (hM _), ← Finset.smul_sum, map_zero, Nat.add_sub_cancel] at e
    rw [sum_range_succ_of_last_eq_zero _ (by rw [brXd_of_lt_left (by omega), LinearMap.zero_apply])]
      at e
    have hlow := ih ((smul_eq_zero.1 e).resolve_left (by exact_mod_cast a.succ_ne_zero))
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun c hc => by
      rw [hlow c (by simp only [Finset.mem_range] at hc; omega), map_zero], zero_add, brXd_self] at h
    intro c hc
    rcases lt_or_eq_of_le hc with hc | rfl
    · exact hlow c (by omega)
    · exact (hf _).2 h

/-! ### Proposition 8 (iii) for one step -/

theorem iterate_map_smul {W : Type*} [AddCommGroup W] [Module ℂ W] (f : Module.End ℂ W) (j : ℕ)
    (x : ℂ) (y : W) : f^[j] (x • y) = x • f^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

private theorem dz_last_iterate_brX {r a b c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) (j : ℕ) :
    ((hPolyDW 𝔊).dz (Fin.last (k + 1)))^[j] (brX 𝔊 r a b c d M) =
      ((a.descFactorial j : ℕ) : ℂ) • brX 𝔊 r (a - j) b c d M := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, dz_last_brX hM, smul_smul, Nat.sub_sub,
      Nat.descFactorial_succ]
    push_cast; ring_nf

private theorem dzc_last_iterate_brX {r a b c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) (j : ℕ) :
    ((hPolyDW 𝔊).dzc (Fin.last (k + 1)))^[j] (brX 𝔊 r a b c d M) =
      ((b.descFactorial j : ℕ) : ℂ) • brX 𝔊 r a (b - j) c d M := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, dzc_last_brX hM, smul_smul, Nat.sub_sub,
      Nat.descFactorial_succ]
    push_cast; ring_nf

theorem dz_last_iterate_brXd {r a b c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) (j : ℕ) :
    ((hPolyDW 𝔊).dz (Fin.last (k + 1)))^[j] (brXd 𝔊 r a b c d M) =
      ((a.descFactorial j : ℕ) : ℂ) • brXd 𝔊 r (a - j) b c d M := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, dz_last_brXd hM, smul_smul, Nat.sub_sub,
      Nat.descFactorial_succ]
    push_cast; ring_nf

theorem dzc_last_iterate_brXd {r a b c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s)
    (j : ℕ) : ((hPolyDW 𝔊).dzc (Fin.last (k + 1)))^[j] (brXd 𝔊 r a b c d M) =
      ((b.descFactorial j : ℕ) : ℂ) • brXd 𝔊 r a (b - j) c d M := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, dzc_last_brXd hM, smul_smul, Nat.sub_sub,
      Nat.descFactorial_succ]
    push_cast; ring_nf

/-- **Proposition 8 (iii), one step**: `∂_{z_n}^{a−c} ∂_{z_nᶜ}^{b−d} X^{n,r,r}_{a,b,c,d} M =
(a!/c!)(b!/d!) M` for `c ≤ a`, `d ≤ b`. -/
theorem dz_dzc_iterate_brX {r a b c d s : ℕ} (hc : c ≤ a) (hd : d ≤ b) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d s) :
    ((hPolyDW 𝔊).dz (Fin.last (k + 1)))^[a - c] (((hPolyDW 𝔊).dzc (Fin.last (k + 1)))^[b - d]
      (brX 𝔊 r a b c d M)) =
      (((a.descFactorial (a - c) * b.descFactorial (b - d) : ℕ) : ℂ)) • M := by
  rw [dzc_last_iterate_brX hM, iterate_map_smul, dz_last_iterate_brX hM, Nat.sub_sub_self hc,
    Nat.sub_sub_self hd, brX_self, smul_smul]
  push_cast; ring_nf

end Branch

/-! ## The examples of p. 11, `n = 2`, with a vacuum `I` (`𝔣ⱼ I = 0`) -/

section Examples

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (0 + 1 + 1 + (0 + 1 + 1)))

open DiracWeylSystem

local notation "T𝔊" => DiracWeylSystem.restrictLast (hPolyDW 𝔊)

private theorem restrictLast_hz_tmul_two (p : HZPoly (0 + 1 + 1)) (x : A) :
    (T𝔊).hz (p ⊗ₜ x) = (z₁ * p) ⊗ₜ (𝔊.witt 0 * x) := by
  simp only [hz, Fin.sum_univ_one, mul_apply_eq_comp, restrictLast_zCoord_hPolyDW,
    restrictLast_witt_hPolyDW, hzMulOp_tmul, coefOp_tmul]
  rfl

private theorem restrictLast_hzDagger_tmul_two (p : HZPoly (0 + 1 + 1)) (x : A) :
    (T𝔊).hzDagger (p ⊗ₜ x) = (z₁c * p) ⊗ₜ (𝔊.wittDagger 0 * x) := by
  simp only [hzDagger, Fin.sum_univ_one, mul_apply_eq_comp, restrictLast_zcCoord_hPolyDW,
    restrictLast_wittDagger_hPolyDW, hzMulOp_tmul, coefOp_tmul]
  rfl

private theorem wittDagger_last_tmul_two (p : HZPoly (0 + 1 + 1)) (x : A) :
    (hPolyDW 𝔊).wittDagger (Fin.last (0 + 1)) (p ⊗ₜ x) = p ⊗ₜ (𝔊.wittDagger 1 * x) := by
  rw [hPolyDW_wittDagger, coefOp_tmul]; rfl

/-! ### The embedding factors `F^2_{a,b,c,d}` needed -/

private theorem embFactor_two_2_1_2_0 : embFactor (0 + 1) 2 1 2 0 = (z₂c : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 2 1 2 0 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]

private theorem embFactor_two_2_1_1_0 : embFactor (0 + 1) 2 1 1 0 = (2 * z₂ * z₂c - z₁ * z₁c : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 2 1 1 0 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]
  ring

private theorem embFactor_two_2_1_0_0 : embFactor (0 + 1) 2 1 0 0 = (-(z₂ * (2 * z₁ * z₁c - z₂ * z₂c)) : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 2 1 0 0 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]
  ring

private theorem embFactor_two_2_1_0_1 : embFactor (0 + 1) 2 1 0 1 = (z₂ ^ 2 : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 2 1 0 1 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]

private theorem embFactor_two_2_1_1_1 : embFactor (0 + 1) 2 1 1 1 = (2 * z₂ : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 2 1 1 1 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]

private theorem embFactor_two_2_0_1_0 : embFactor (0 + 1) 2 0 1 0 = (2 * z₂ : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 2 0 1 0 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]

private theorem embFactor_two_2_0_0_0 : embFactor (0 + 1) 2 0 0 0 = (z₂ ^ 2 : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 2 0 0 0 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]

private theorem embFactor_two_1_1_1_0 : embFactor (0 + 1) 1 1 1 0 = (z₂c : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 1 1 1 0 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]

private theorem embFactor_two_1_1_0_0 : embFactor (0 + 1) 1 1 0 0 = (-(z₁ * z₁c) + z₂ * z₂c : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 1 1 0 0 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]
  ring

private theorem embFactor_two_1_1_0_1 : embFactor (0 + 1) 1 1 0 1 = (z₂ : HZPoly (0 + 1 + 1)) := by
  change embFactor 1 1 1 0 1 = _
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]


theorem tmul_add_tmul_eq {P Q P' Q' : HZPoly (0 + 1 + 1)} {x y : A} (h1 : P = P') (h2 : Q = Q') :
    P ⊗ₜ[ℂ] x + Q ⊗ₜ[ℂ] y = P' ⊗ₜ[ℂ] x + Q' ⊗ₜ[ℂ] y := by
  rw [h1, h2]

variable {𝔊} {I : A} (hI : ∀ j, 𝔊.witt j * I = 0)
include hI

omit hI in
private theorem vac_two_A01 : 𝔊.witt 0 * 𝔊.wittDagger 1 = -(𝔊.wittDagger 1 * 𝔊.witt 0) := by
  have h := 𝔊.witt_mul_wittDagger_add 0 1
  rw [ite_eq_right (by decide)] at h
  exact eq_neg_of_add_eq_zero_left h

omit hI in
private theorem vac_two_A00 : 𝔊.witt 0 * 𝔊.wittDagger 0 = 1 - 𝔊.wittDagger 0 * 𝔊.witt 0 := by
  have h := 𝔊.witt_mul_wittDagger_add 0 0
  rw [ite_eq_left rfl] at h
  rw [← h, add_sub_cancel_right]

/-- `𝔣₁ 𝔣₂† 𝔣₁† I = −𝔣₂† I`. -/
private theorem vac_two_1 : 𝔊.witt 0 * (𝔊.wittDagger 1 * (𝔊.wittDagger 0 * I)) = -(𝔊.wittDagger 1 * I) := by
  rw [← mul_assoc, vac_two_A01, neg_mul, mul_assoc, ← mul_assoc (𝔊.witt 0), vac_two_A00, sub_mul,
    one_mul, mul_assoc, hI, mul_zero, sub_zero]

omit hI in
/-- `𝔣₁† 𝔣₁† I = 0`. -/
private theorem vac_two_2 : 𝔊.wittDagger 0 * (𝔊.wittDagger 0 * I) = 0 := by
  rw [← mul_assoc, 𝔊.wittDagger_mul_self, zero_mul]

/-- `𝔣₁ 𝔣₁† I = I`. -/
private theorem vac_two_3 : 𝔊.witt 0 * (𝔊.wittDagger 0 * I) = I := by
  rw [← mul_assoc, vac_two_A00, sub_mul, one_mul, mul_assoc, hI, mul_zero, sub_zero]

/-- `𝔣₁ 𝔣₂† I = 0`. -/
private theorem vac_two_4 : 𝔊.witt 0 * (𝔊.wittDagger 1 * I) = 0 := by
  rw [← mul_assoc, vac_two_A01, neg_mul, mul_assoc, hI, mul_zero, neg_zero]

/-- `𝔣₁ 𝔣₁† 𝔣₂† I = 𝔣₂† I`. -/
private theorem vac_two_5 : 𝔊.witt 0 * (𝔊.wittDagger 0 * (𝔊.wittDagger 1 * I)) = 𝔊.wittDagger 1 * I := by
  rw [← mul_assoc, vac_two_A00, sub_mul, one_mul, mul_assoc, vac_two_4 hI, mul_zero, sub_zero]

/-- **`X^{2,r,r}_{a,b,c,d}` on `p 𝔣₁† I`** (`p` in `z₁`, `z₁ᶜ`):
`(F_{a,b,c,d} p − C₁C₂ F_{a,b,c+1,d+1} z₁z₁ᶜ p) 𝔣₁† I + (c + 1)/(c + r) F_{a,b,c+1,d} z₁ p 𝔣₂† I`. -/
theorem brX_two_vac (r a b c d : ℕ) (p : HZPoly (0 + 1 + 1)) :
    brX 𝔊 r a b c d (p ⊗ₜ (𝔊.wittDagger 0 * I)) =
      (embFactor (0 + 1) a b c d * p - ((((c : ℂ) + 1) * ((d : ℂ) + 1) /
          (((c : ℂ) + d + (0 + 1)) * ((c : ℂ) + d + (0 + 2)))) * (((d : ℂ) + (0 + 1) - r) / ((c : ℂ) + r))) •
          (embFactor (0 + 1) a b (c + 1) (d + 1) * (z₁c * (z₁ * p)))) ⊗ₜ (𝔊.wittDagger 0 * I) +
        ((((c : ℂ) + 1) / ((c : ℂ) + r)) • (embFactor (0 + 1) a b (c + 1) d * (z₁ * p))) ⊗ₜ
          (𝔊.wittDagger 1 * I) := by
  rw [brX_apply, wittDagger_last_tmul_two, restrictLast_hz_tmul_two, vac_two_1 hI,
    restrictLast_hzDagger_tmul_two, vac_two_2, tmul_zero, map_zero, restrictLast_hz_tmul_two,
    vac_two_3 hI, restrictLast_hzDagger_tmul_two]
  simp only [hzMulOp_tmul, tmul_neg, map_neg, sub_tmul, ← smul_tmul', map_zero, zero_sub,
    Nat.cast_zero]
  module

/-- **`X^{2,r,r−1}_{a,b,c,d}` on `p I`**: `(F_{a,b,c,d} p − C₁C₃ F_{a,b,c+1,d+1} z₁z₁ᶜ p) 𝔣₂† I −
(d + 1)/(d + 2 − r) F_{a,b,c,d+1} z₁ᶜ p 𝔣₁† I`. -/
theorem brXd_two_vac (r a b c d : ℕ) (p : HZPoly (0 + 1 + 1)) :
    brXd 𝔊 r a b c d (p ⊗ₜ I) =
      (embFactor (0 + 1) a b c d * p - ((((c : ℂ) + 1) * ((d : ℂ) + 1) /
          (((c : ℂ) + d + (0 + 1)) * ((c : ℂ) + d + (0 + 2)))) *
            (((c : ℂ) + r - 1) / ((d : ℂ) + (0 + 2) - r))) •
          (embFactor (0 + 1) a b (c + 1) (d + 1) * (z₁ * (z₁c * p)))) ⊗ₜ (𝔊.wittDagger 1 * I) +
        (-((((d : ℂ) + 1) / ((d : ℂ) + (0 + 2) - r)) • (embFactor (0 + 1) a b c (d + 1) * (z₁c * p)))) ⊗ₜ
          (𝔊.wittDagger 0 * I) := by
  rw [brXd_apply, wittDagger_last_tmul_two, restrictLast_hzDagger_tmul_two, restrictLast_hz_tmul_two,
    vac_two_4 hI, tmul_zero, map_zero, restrictLast_hzDagger_tmul_two, restrictLast_hz_tmul_two,
    vac_two_5 hI]
  simp only [hzMulOp_tmul, neg_tmul, sub_tmul, ← smul_tmul', map_zero, zero_sub, Nat.cast_zero]
  module


/-- Closes a polynomial identity of the `n = 2` lists. -/
local macro "spin_poly" : tactic => `(tactic| (
  try simp only [Nat.reduceAdd, embFactor_two_2_1_2_0, embFactor_two_2_1_1_0, embFactor_two_2_1_0_0, embFactor_two_2_1_0_1, embFactor_two_2_1_1_1, embFactor_two_2_0_1_0, embFactor_two_2_0_0_0, embFactor_two_1_1_1_0, embFactor_two_1_1_0_0, embFactor_two_1_1_0_1, embFactor_self]
  try simp (disch := omega) only [embFactor_of_lt_left, embFactor_of_lt_right, zero_mul, mul_zero,
    smul_zero, sub_zero, zero_sub, neg_zero]
  try simp only [smul_eq_C_mul]
  try norm_num
  try ring_nf))

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,1}_{2,1,2,0} = z₁² z₂ᶜ 𝔣₁† I`. -/
theorem spin_g_2_1_2_0 :
    brX 𝔊 1 2 1 2 0 ((z₁ ^ 2 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = (z₁ ^ 2 * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) := by
  rw [brX_two_vac hI]
  refine (tmul_add_tmul_eq (P' := z₁ ^ 2 * z₂c) (Q' := 0) ?_ ?_).trans (by rw [zero_tmul, add_zero]) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,1}_{2,1,1,0} = z₁² z₂ᶜ 𝔣₂† I + (−z₁² z₁ᶜ + 2z₁z₂z₂ᶜ) 𝔣₁† I`. -/
theorem spin_g_2_1_1_0 :
    brX 𝔊 1 2 1 1 0 ((z₁ : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = (z₁ ^ 2 * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) + (-(z₁ ^ 2 * z₁c) + 2 * z₁ * z₂ * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) := by
  rw [brX_two_vac hI]
  refine (tmul_add_tmul_eq (P' := -(z₁ ^ 2 * z₁c) + 2 * z₁ * z₂ * z₂c) (Q' := z₁ ^ 2 * z₂c) ?_ ?_).trans (add_comm _ _) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,1}_{2,1,0,0} = (−z₁² z₁ᶜ + 2z₁z₂z₂ᶜ) 𝔣₂† I + (−2z₁z₂z₁ᶜ + z₂² z₂ᶜ) 𝔣₁† I`. -/
theorem spin_g_2_1_0_0 :
    brX 𝔊 1 2 1 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = (-(z₁ ^ 2 * z₁c) + 2 * z₁ * z₂ * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) + (-(2 * z₁ * z₂ * z₁c) + z₂ ^ 2 * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) := by
  rw [brX_two_vac hI]
  refine (tmul_add_tmul_eq (P' := -(2 * z₁ * z₂ * z₁c) + z₂ ^ 2 * z₂c) (Q' := -(z₁ ^ 2 * z₁c) + 2 * z₁ * z₂ * z₂c) ?_ ?_).trans (add_comm _ _) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,0}_{2,1,0,1} = z₂² z₁ᶜ 𝔣₂† I`. -/
theorem spin_g_2_1_0_1 :
    brXd 𝔊 1 2 1 0 1 ((z₁c : HZPoly (0 + 1 + 1)) ⊗ₜ I) = (z₂ ^ 2 * z₁c) ⊗ₜ (𝔊.wittDagger 1 * I) := by
  rw [brXd_two_vac hI]
  refine (tmul_add_tmul_eq (P' := z₂ ^ 2 * z₁c) (Q' := 0) ?_ ?_).trans (by rw [zero_tmul, add_zero]) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,0}_{2,1,0,0} = −z₂² z₁ᶜ 𝔣₁† I + (−2z₁z₂z₁ᶜ + z₂² z₂ᶜ) 𝔣₂† I`. -/
theorem spin_gd_2_1_0_0 :
    brXd 𝔊 1 2 1 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ I) = (-(z₂ ^ 2 * z₁c)) ⊗ₜ (𝔊.wittDagger 0 * I) + (-(2 * z₁ * z₂ * z₁c) + z₂ ^ 2 * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) := by
  rw [brXd_two_vac hI]
  refine (tmul_add_tmul_eq (P' := -(2 * z₁ * z₂ * z₁c) + z₂ ^ 2 * z₂c) (Q' := -(z₂ ^ 2 * z₁c)) ?_ ?_).trans (add_comm _ _) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,1}_{2,0,2,0} = z₁² 𝔣₁† I`. -/
theorem spin_g_2_0_2_0 :
    brX 𝔊 1 2 0 2 0 ((z₁ ^ 2 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = (z₁ ^ 2) ⊗ₜ (𝔊.wittDagger 0 * I) := by
  rw [brX_two_vac hI]
  refine (tmul_add_tmul_eq (P' := z₁ ^ 2) (Q' := 0) ?_ ?_).trans (by rw [zero_tmul, add_zero]) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,1}_{2,0,1,0} = z₁² 𝔣₂† I + 2z₁z₂ 𝔣₁† I`. -/
theorem spin_g_2_0_1_0 :
    brX 𝔊 1 2 0 1 0 ((z₁ : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = (z₁ ^ 2) ⊗ₜ (𝔊.wittDagger 1 * I) + (2 * z₁ * z₂) ⊗ₜ (𝔊.wittDagger 0 * I) := by
  rw [brX_two_vac hI]
  refine (tmul_add_tmul_eq (P' := 2 * z₁ * z₂) (Q' := z₁ ^ 2) ?_ ?_).trans (add_comm _ _) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,1}_{2,0,0,0} = 2z₁z₂ 𝔣₂† I + z₂² 𝔣₁† I`. -/
theorem spin_g_2_0_0_0 :
    brX 𝔊 1 2 0 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = (2 * z₁ * z₂) ⊗ₜ (𝔊.wittDagger 1 * I) + (z₂ ^ 2) ⊗ₜ (𝔊.wittDagger 0 * I) := by
  rw [brX_two_vac hI]
  refine (tmul_add_tmul_eq (P' := z₂ ^ 2) (Q' := 2 * z₁ * z₂) ?_ ?_).trans (add_comm _ _) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,0}_{2,0,0,0} = z₂² 𝔣₂† I`. -/
theorem spin_gd_2_0_0_0 :
    brXd 𝔊 1 2 0 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ I) = (z₂ ^ 2) ⊗ₜ (𝔊.wittDagger 1 * I) := by
  rw [brXd_two_vac hI]
  refine (tmul_add_tmul_eq (P' := z₂ ^ 2) (Q' := 0) ?_ ?_).trans (by rw [zero_tmul, add_zero]) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,1}_{1,0} = z₁ z₂ᶜ 𝔣₁† I`. -/
theorem spin_g_1_1_1_0 :
    brX 𝔊 1 1 1 1 0 ((z₁ : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = (z₁ * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) := by
  rw [brX_two_vac hI]
  refine (tmul_add_tmul_eq (P' := z₁ * z₂c) (Q' := 0) ?_ ?_).trans (by rw [zero_tmul, add_zero]) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,1}_{0,0} = z₁ z₂ᶜ 𝔣₂† I + (−z₁z₁ᶜ + z₂z₂ᶜ) 𝔣₁† I`. -/
theorem spin_g_1_1_0_0 :
    brX 𝔊 1 1 1 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = (z₁ * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) + (-(z₁ * z₁c) + z₂ * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) := by
  rw [brX_two_vac hI]
  refine (tmul_add_tmul_eq (P' := -(z₁ * z₁c) + z₂ * z₂c) (Q' := z₁ * z₂c) ?_ ?_).trans (add_comm _ _) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,0}_{0,1} = z₂ z₁ᶜ 𝔣₂† I`. -/
theorem spin_g_1_1_0_1 :
    brXd 𝔊 1 1 1 0 1 ((z₁c : HZPoly (0 + 1 + 1)) ⊗ₜ I) = (z₂ * z₁c) ⊗ₜ (𝔊.wittDagger 1 * I) := by
  rw [brXd_two_vac hI]
  refine (tmul_add_tmul_eq (P' := z₂ * z₁c) (Q' := 0) ?_ ?_).trans (by rw [zero_tmul, add_zero]) <;> spin_poly

/-- **[BDeSL15, §4], p. 11**, `n = 2`: `g^{1,0}_{0,0} = −z₂z₁ᶜ 𝔣₁† I + (−z₁z₁ᶜ + z₂z₂ᶜ) 𝔣₂† I`. -/
theorem spin_gd_1_1_0_0 :
    brXd 𝔊 1 1 1 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ I) = (-(z₂ * z₁c)) ⊗ₜ (𝔊.wittDagger 0 * I) + (-(z₁ * z₁c) + z₂ * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) := by
  rw [brXd_two_vac hI]
  refine (tmul_add_tmul_eq (P' := -(z₁ * z₁c) + z₂ * z₂c) (Q' := -(z₂ * z₁c)) ?_ ?_).trans (add_comm _ _) <;> spin_poly

end Examples

end ClassicalAnalysis

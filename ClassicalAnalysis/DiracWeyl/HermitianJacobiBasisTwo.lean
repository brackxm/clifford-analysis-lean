/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianJacobiEmbedding

/-!
# The Jacobi bases of the spherical Hermitean monogenics in complex dimension 2

[BDeSLS15, §4]: on `ℂ[z₁, z₂, z₁ᶜ, z₂ᶜ] ⊗ A`, `n = 2` (the library's `k = 0`), with a vacuum `I`
(`𝔣ⱼ I = 0`), spinor degree `r = 1`, `Q^{α,β}_l = hjq 1 l α β`.

* `gen_mem_brSub_one`, `gen_mem_brSub_zero` — the generators `z₁^c 𝔣₁† I` of `M^1_{c,0}(1)` and
  `z₁ᶜ^d I` of `M^0_{0,d}(1)`, lifted into `brSub`;
* `jbP`, `jbPt`, `jbQ`, `jbQt` — the basis elements `p`, `p̃`, `q`, `q̃` of Corollary 2;
  `brX_gen_eq_jbP` and its siblings — **§4.1**: [BDeSL15]'s embedding factors on the generators are
  `a! b!` times `p`, `p̃` and `−a! b!` times `q`, `q̃` (`F^2_{a,b,c,d}` through
  `embFactor_eq_hjq_zc`, `embFactor_eq_hjq_z`); `thmX_gen_eq_jbP` and its siblings — the same for
  Theorem 3's `X^{1,1}_{a,b;c,0}`, `X^{1,0}_{a,b;0,d}`, up to nonzero constants;
* `spB_two_eq`, `jbE_linearIndependent`, `jbE_span` — **Corollary 2**: each `g^ν_μ` of [BDeSL15] in
  `M^1_{a,b}(2)` is a nonzero multiple of the element of §4.2 named by its top step, whence these
  are a basis;
* `hMonSpin_two_eq`, `two_independent` — **(9)**, from Theorem 3 and `M^1_{c,d}(1) = 0` for `d ≠ 0`,
  `M^0_{c,d}(1) = 0` for `c ≠ 0`;
* `dz2_jbPn` … `dzc1_jbQn_zero` — **Proposition 2**, the Appell property of the normalized elements
  `jbPn = (a! b!)⁻¹ X^{2,1,1}_{a,b,c,0} z₁^c 𝔣₁† I`, `jbQn = −(a! b!)⁻¹ X^{2,1,0}_{a,b,0,d} z₁ᶜ^d I`
  (equal to `p`/`p̃` and `q`/`q̃` in their ranges): `∂_{z₂}`, `∂_{z₂ᶜ}` lower `a`, `b`;
  `∂_{z₁} p_{a,b;c,0} = p_{a−1,b;c−1,0}`, `∂_{z₁} p_{a,b;0,0} = −q_{a−1,b;0,0}`,
  `∂_{z₁} q_{a,b;0,d} = −q_{a−1,b;0,d+1}`, `∂_{z₁ᶜ} p_{a,b;c,0} = −p_{a,b−1;c+1,0}`,
  `∂_{z₁ᶜ} q_{a,b;0,d} = q_{a,b−1;0,d−1}`, `∂_{z₁ᶜ} q_{a,b;0,0} = p_{a,b−1;0,0}`, by Proposition 1
  (i), (ii), (vi);
* `dz1_jbQ_misprint`, `dzc1_jbP_misprint`, `dz1_jbP_misprint` — three bullets of Proposition 2 lack
  a minus sign: for `a > b`, `∂_{z₁} q_{a,b;0,d}` and `∂_{z₁ᶜ} p_{a,b;c,0}` (`c ≥ a − b`), and for
  `a = b`, `∂_{z₁} p_{a,a;0,0}`; with a `SpinVacuum` the printed forms are false.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct Finset

namespace ClassicalAnalysis

section Two

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (0 + 1 + 1 + (0 + 1 + 1))) (I : A)

open Nat

/-- **[BDeSLS15, Corollary 2], `p_{a,b;c,0}`**, p. 15, for `a − c ≤ b`:
`(a! b!)⁻¹ (z₁^c z₂ᶜ^{b−a+c} Q^{c,b−a+c}_{a−c} 𝔣₁† I + z₁^{c+1} z₂ᶜ^{b−a+c+1}
Q^{c+1,b−a+c+1}_{a−c−1} 𝔣₂† I)`. -/
def jbP (a b c : ℕ) : HPoly A (0 + 1 + 1) :=
  ((a ! * b ! : ℕ) : ℂ)⁻¹ •
    ((z₁ ^ c * z₂c ^ (b + c - a) * hjq 1 (a - c) (c : ℕ) (b + c - a : ℕ)) ⊗ₜ (𝔊.wittDagger 0 * I) +
      (z₁ ^ (c + 1) * z₂c ^ (b + c - a + 1) *
        hjqPred 1 (a - c) (c + 1 : ℕ) (b + c - a + 1 : ℕ)) ⊗ₜ (𝔊.wittDagger 1 * I))

/-- **[BDeSLS15, Corollary 2], `p̃_{a,b;c,0}`**, p. 15, for `a − c > b`:
`((a − c)! (b + c + 1)!)⁻¹ ((b + c + 1) z₁^c z₂^{a−c−b} Q^{c,a−c−b}_b 𝔣₁† I +
(a − c) z₁^{c+1} z₂^{a−c−b−1} Q^{c+1,a−c−b−1}_b 𝔣₂† I)`. -/
def jbPt (a b c : ℕ) : HPoly A (0 + 1 + 1) :=
  (((a - c)! * (b + c + 1)! : ℕ) : ℂ)⁻¹ •
    ((((b + c + 1 : ℕ) : ℂ) • (z₁ ^ c * z₂ ^ (a - c - b) * hjq 1 b (c : ℕ) (a - c - b : ℕ))) ⊗ₜ
        (𝔊.wittDagger 0 * I) +
      (((a - c : ℕ) : ℂ) • (z₁ ^ (c + 1) * z₂ ^ (a - c - b - 1) *
        hjq 1 b (c + 1 : ℕ) (a - c - b - 1 : ℕ))) ⊗ₜ (𝔊.wittDagger 1 * I))

/-- **[BDeSLS15, Corollary 2], `q_{a,b;0,d}`**, p. 15, for `b − d ≤ a`:
`(a! b!)⁻¹ (z₁ᶜ^{d+1} z₂^{a−b+d+1} Q^{d+1,a−b+d+1}_{b−d−1} 𝔣₁† I −
z₁ᶜ^d z₂^{a−b+d} Q^{d,a−b+d}_{b−d} 𝔣₂† I)`. -/
def jbQ (a b d : ℕ) : HPoly A (0 + 1 + 1) :=
  ((a ! * b ! : ℕ) : ℂ)⁻¹ •
    ((z₁c ^ (d + 1) * z₂ ^ (a + d - b + 1) *
        hjqPred 1 (b - d) (d + 1 : ℕ) (a + d - b + 1 : ℕ)) ⊗ₜ (𝔊.wittDagger 0 * I) -
      (z₁c ^ d * z₂ ^ (a + d - b) * hjq 1 (b - d) (d : ℕ) (a + d - b : ℕ)) ⊗ₜ (𝔊.wittDagger 1 * I))

/-- **[BDeSLS15, Corollary 2], `q̃_{a,b;0,d}`**, p. 15, for `b − d > a`:
`((a + d + 1)! (b − d)!)⁻¹ ((b − d) z₁ᶜ^{d+1} z₂ᶜ^{b−d−a−1} Q^{d+1,b−d−a−1}_a 𝔣₁† I −
(a + d + 1) z₁ᶜ^d z₂ᶜ^{b−d−a} Q^{d,b−d−a}_a 𝔣₂† I)`. -/
def jbQt (a b d : ℕ) : HPoly A (0 + 1 + 1) :=
  (((a + d + 1)! * (b - d)! : ℕ) : ℂ)⁻¹ •
    ((((b - d : ℕ) : ℂ) • (z₁c ^ (d + 1) * z₂c ^ (b - d - a - 1) *
        hjq 1 a (d + 1 : ℕ) (b - d - a - 1 : ℕ))) ⊗ₜ (𝔊.wittDagger 0 * I) -
      (((a + d + 1 : ℕ) : ℂ) • (z₁c ^ d * z₂c ^ (b - d - a) * hjq 1 a (d : ℕ) (b - d - a : ℕ))) ⊗ₜ
        (𝔊.wittDagger 1 * I))

/-! ## The generators -/

variable {𝔊 I}

/-- **The generator of `M^1_{c,0}(1)`**: `z₁^c 𝔣₁† I ∈ M^{1,1}_{c,0}`, lifted. -/
theorem gen_mem_brSub_one (hI : ∀ j, 𝔊.witt j * I = 0) (c : ℕ) :
    (z₁ ^ c : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I) ∈ brSub 𝔊 c 0 1 := by
  set R := hckRestrictGens 𝔊
  have hI' : R.witt 0 * I = 0 := by rw [hckRestrictGens_witt]; exact hI _
  have hff : R.witt 0 * R.wittDagger 0 = 1 - R.wittDagger 0 * R.witt 0 := by
    have := R.witt_mul_wittDagger_add 0 0
    rw [ite_eq_left rfl] at this
    exact eq_sub_of_add_eq this
  have hspin : R.spinElt = R.wittDagger 0 * R.witt 0 := by simp [CliffordGens.spinElt]
  have hx : ((X (Fin.castAdd 1 0) ^ c : HZPoly 1) ⊗ₜ (R.wittDagger 0 * I) : HPoly A 1) ∈
      hMonSpin R c 0 (((0 + 1 : ℕ) : ℤ) - (1 : ℕ)) := by
    refine mem_hMonSpin_iff_r'.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [X_pow_eq_monomial]
      exact monomial_tmul_mem_hPolyHom (by rw [degZ_single_castAdd])
        (by rw [degZc_single_castAdd]) 1 _
    · rw [spinEuler_tmul, hspin, mul_assoc, ← mul_assoc (R.witt 0), hff, sub_mul, one_mul,
        mul_assoc, hI', mul_zero, sub_zero, Nat.cast_one, one_smul]
    · rw [hDirac_tmul, Fin.sum_univ_one, ← mul_assoc, R.wittDagger_mul_self, zero_mul, tmul_zero]
    · rw [hDiracDagger_tmul, Fin.sum_univ_one, Derivation.leibniz_pow, pderiv_X_of_ne (by decide),
        smul_zero, smul_zero, zero_tmul]
  have hw : coefOp (𝔊.witt (Fin.last (0 + 1)))
      ((X (Fin.castAdd 1 0) ^ c : HZPoly 1) ⊗ₜ (R.wittDagger 0 * I) : HPoly A 1) = 0 := by
    have h := 𝔊.witt_mul_wittDagger_add (Fin.last (0 + 1)) (0 : Fin 1).castSucc
    rw [ite_eq_right (by decide)] at h
    rw [coefOp_tmul, hckRestrictGens_wittDagger, ← mul_assoc, eq_neg_of_add_eq_zero_left h,
      neg_mul, mul_assoc, hI, mul_zero, neg_zero, tmul_zero]
  have := hLift_mem_brSub hx hw
  rwa [hLift_tmul, map_pow, liftZ_X_castAdd, hckRestrictGens_wittDagger] at this

/-- **The generator of `M^0_{0,d}(1)`**: `z₁ᶜ^d I ∈ M^{1,0}_{0,d}`, lifted. -/
theorem gen_mem_brSub_zero (hI : ∀ j, 𝔊.witt j * I = 0) (d : ℕ) :
    (z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I ∈ brSub 𝔊 0 d 0 := by
  set R := hckRestrictGens 𝔊
  have hI' : R.witt 0 * I = 0 := by rw [hckRestrictGens_witt]; exact hI _
  have hspin : R.spinElt = R.wittDagger 0 * R.witt 0 := by simp [CliffordGens.spinElt]
  have hx : ((X (Fin.natAdd 1 0) ^ d : HZPoly 1) ⊗ₜ I : HPoly A 1) ∈
      hMonSpin R 0 d (((0 + 1 : ℕ) : ℤ) - (0 : ℕ)) := by
    refine mem_hMonSpin_iff_r'.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [X_pow_eq_monomial]
      exact monomial_tmul_mem_hPolyHom (by rw [degZ_single_natAdd])
        (by rw [degZc_single_natAdd]) 1 I
    · rw [spinEuler_tmul, hspin, mul_assoc, hI', mul_zero, tmul_zero, Nat.cast_zero, zero_smul]
    · rw [hDirac_tmul, Fin.sum_univ_one, Derivation.leibniz_pow, pderiv_X_of_ne (by decide),
        smul_zero, smul_zero, zero_tmul]
    · rw [hDiracDagger_tmul, Fin.sum_univ_one, hI', tmul_zero]
  have hw : coefOp (𝔊.witt (Fin.last (0 + 1)))
      ((X (Fin.natAdd 1 0) ^ d : HZPoly 1) ⊗ₜ I : HPoly A 1) = 0 := by
    rw [coefOp_tmul, hI, tmul_zero]
  have := hLift_mem_brSub hx hw
  rwa [hLift_tmul, map_pow, liftZ_X_natAdd] at this

/-! ## The embedding factors on the generators -/

private theorem fac_ne (n : ℕ) : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)

private theorem embF_zc (c l j : ℕ) :
    embFactor (0 + 1) (c + l) (l + j) c 0 = hjq 1 l (c : ℕ) j * z₂c ^ j := by
  have h := embFactor_eq_hjq_zc 1 c 0 l j
  rw [show c + 0 + 1 - 1 = c by omega, zero_add, add_comm l c, Nat.factorial_zero, mul_one,
    div_self (Nat.cast_ne_zero.2 (by positivity)), one_smul] at h
  exact h

private theorem embF_z (c l j : ℕ) :
    embFactor (0 + 1) (c + (l + j)) l c 0 = ((((c + (l + j))! * l ! : ℕ) : ℂ) /
      (((l + c)! * (l + j)! : ℕ) : ℂ)) • (hjq 1 l (c : ℕ) j * z₂ ^ j) := by
  have h := embFactor_eq_hjq_z 1 c 0 l j
  rw [show c + 0 + 1 - 1 = c by omega, zero_add, Nat.factorial_zero, mul_one] at h
  rw [h]
  congr 1
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 (by positivity)) (Nat.cast_ne_zero.2 (by positivity))]
  push_cast; ring

private theorem smul_congr {κ s : ℂ} {P Q : HZPoly (0 + 1 + 1)} (h1 : κ = s) (h2 : P = Q) :
    κ • P = s • Q := by rw [h1, h2]

/-- **The embedding factor `X^{1,1}_{a,b;c,0}` on `z₁^c 𝔣₁† I`, `a − c ≤ b`**: [BDeSL15]'s
`X^{2,1,1}_{a,b,c,0}` gives `a! b! p_{a,b;c,0}`. -/
theorem brX_gen_eq_jbP (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (hca : c ≤ a) (hab : a ≤ b + c) :
    brX 𝔊 1 a b c 0 ((z₁ ^ c : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
      ((a ! * b ! : ℕ) : ℂ) • jbP 𝔊 I a b c := by
  obtain ⟨l, rfl⟩ : ∃ l, a = c + l := ⟨a - c, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = l + j := ⟨b - l, by omega⟩
  have hc : ((c : ℂ) + 1) / ((c : ℂ) + 1) = 1 := div_self (by exact_mod_cast Nat.succ_ne_zero c)
  rw [brX_two_vac hI, jbP, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by positivity)),
    one_smul, show c + l - c = l by omega, show l + j + c - (c + l) = j by omega, embF_zc]
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, sub_self, zero_div, mul_zero, zero_smul,
    sub_zero, hc, one_smul]
  cases l with
  | zero =>
    rw [embFactor_of_lt_left (by omega)]
    refine tmul_add_tmul_eq (by ring) (by simp [hjqPred])
  | succ l =>
    rw [show c + (l + 1) = (c + 1) + l by omega, show l + 1 + j = l + (j + 1) by omega, embF_zc]
    refine tmul_add_tmul_eq (by ring) (by simp only [hjqPred]; ring)

private theorem embF_z' (c b i : ℕ) :
    embFactor (0 + 1) (c + (b + (i + 1))) b (c + 1) 0 = ((((c + (b + (i + 1)))! * b ! : ℕ) : ℂ) /
      (((b + (c + 1))! * (b + i)! : ℕ) : ℂ)) • (hjq 1 b (c + 1 : ℕ) i * z₂ ^ i) := by
  have h := embF_z (c + 1) b i
  rwa [show c + 1 + (b + i) = c + (b + (i + 1)) by omega] at h

private theorem embF_zd (d l i : ℕ) :
    embFactor (0 + 1) (l + i) (d + l) 0 d = hjq 1 l (d : ℕ) i * z₂ ^ i := by
  have h := embFactor_eq_hjq_z 1 0 d l i
  rw [show 0 + d + 1 - 1 = d by omega, zero_add, Nat.factorial_zero, mul_one] at h
  rw [h, div_eq_one_iff_eq (Nat.cast_ne_zero.2 (by positivity)) |>.2
    (by rw [add_comm d l]; push_cast; ring),
    one_smul]

private theorem embF_zcd (d l j : ℕ) :
    embFactor (0 + 1) l (d + (l + j)) 0 d = (((l ! * (d + (l + j))! : ℕ) : ℂ) /
      (((l + d)! * (l + j)! : ℕ) : ℂ)) • (hjq 1 l (d : ℕ) j * z₂c ^ j) := by
  have h := embFactor_eq_hjq_zc 1 0 d l j
  rw [show 0 + d + 1 - 1 = d by omega, zero_add, Nat.factorial_zero, mul_one] at h
  rw [h]
  congr 1
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 (by positivity)) (Nat.cast_ne_zero.2 (by positivity))]
  push_cast; ring

private theorem embF_zcd' (d a t : ℕ) :
    embFactor (0 + 1) a (d + (a + (t + 1))) 0 (d + 1) = (((a ! * (d + (a + (t + 1)))! : ℕ) : ℂ) /
      (((a + (d + 1))! * (a + t)! : ℕ) : ℂ)) • (hjq 1 a (d + 1 : ℕ) t * z₂c ^ t) := by
  have h := embF_zcd (d + 1) a t
  rwa [show d + 1 + (a + t) = d + (a + (t + 1)) by omega] at h

/-- **The embedding factor `X^{1,1}_{a,b;c,0}` on `z₁^c 𝔣₁† I`, `a − c > b`**: [BDeSL15]'s
`X^{2,1,1}_{a,b,c,0}` gives `a! b! p̃_{a,b;c,0}`. -/
theorem brX_gen_eq_jbPt (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (hab : b + c < a) :
    brX 𝔊 1 a b c 0 ((z₁ ^ c : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
      ((a ! * b ! : ℕ) : ℂ) • jbPt 𝔊 I a b c := by
  obtain ⟨i, rfl⟩ : ∃ i, a = c + (b + (i + 1)) := ⟨a - c - b - 1, by omega⟩
  have hc : ((c : ℂ) + 1) / ((c : ℂ) + 1) = 1 := div_self (by exact_mod_cast Nat.succ_ne_zero c)
  rw [brX_two_vac hI, jbPt, smul_smul, show c + (b + (i + 1)) - c = b + (i + 1) by omega,
    show b + (i + 1) - b = i + 1 by omega, Nat.add_sub_cancel, embF_z, embF_z']
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, sub_self, zero_div, mul_zero, zero_smul,
    sub_zero, hc, smul_add, smul_tmul', smul_smul, smul_mul_assoc]
  have e1 : (b : ℂ) + c + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b + c)
  have e2 : (b : ℂ) + i + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b + i)
  refine tmul_add_tmul_eq (smul_congr ?_ (by ring)) (smul_congr ?_ (by ring))
  · rw [show b + c + 1 = (b + c) + 1 by rfl, Nat.factorial_succ (b + c)]
    have := fac_ne (b + c); have := fac_ne (b + (i + 1)); have := fac_ne (c + (b + (i + 1)))
    have := fac_ne b
    push_cast
    field_simp
  · rw [show b + (i + 1) = (b + i) + 1 by omega, Nat.factorial_succ (b + i),
      show b + (c + 1) = b + c + 1 by omega]
    have := fac_ne (b + c + 1); have := fac_ne (b + i); have := fac_ne (c + (b + i + 1))
    have := fac_ne b
    push_cast
    field_simp

/-- **The embedding factor `X^{1,0}_{a,b;0,d}` on `z₁ᶜ^d I`, `b − d ≤ a`**: [BDeSL15]'s
`X^{2,1,0}_{a,b,0,d}` gives `−a! b! q_{a,b;0,d}`. -/
theorem brXd_gen_eq_jbQ (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (hdb : d ≤ b) (hba : b ≤ a + d) :
    brXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) =
      (-((a ! * b ! : ℕ) : ℂ)) • jbQ 𝔊 I a b d := by
  obtain ⟨l, rfl⟩ : ∃ l, b = d + l := ⟨b - d, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = l + i := ⟨a - l, by omega⟩
  have hd : ((d : ℂ) + 1) / ((d : ℂ) + 2 - 1) = 1 := by
    rw [show (d : ℂ) + 2 - 1 = d + 1 by ring]; exact div_self (by exact_mod_cast Nat.succ_ne_zero d)
  rw [brXd_two_vac hI, jbQ, smul_smul, neg_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by positivity)),
    neg_smul, one_smul, neg_sub, show d + l - d = l by omega, show l + i + d - (d + l) = i by omega,
    embF_zd]
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, sub_self, zero_div, mul_zero, zero_smul,
    sub_zero, hd, one_smul]
  rw [sub_eq_add_neg, ← neg_tmul]
  cases l with
  | zero =>
    rw [embFactor_of_lt_right (by omega)]
    refine tmul_add_tmul_eq (by ring) (by simp [hjqPred])
  | succ l =>
    rw [show l + 1 + i = l + (i + 1) by omega, show d + (l + 1) = (d + 1) + l by omega, embF_zd]
    refine tmul_add_tmul_eq (by ring) (by simp only [hjqPred]; ring)

/-- **The embedding factor `X^{1,0}_{a,b;0,d}` on `z₁ᶜ^d I`, `b − d > a`**: [BDeSL15]'s
`X^{2,1,0}_{a,b,0,d}` gives `−a! b! q̃_{a,b;0,d}`. -/
theorem brXd_gen_eq_jbQt (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (hab : a + d < b) :
    brXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) =
      (-((a ! * b ! : ℕ) : ℂ)) • jbQt 𝔊 I a b d := by
  obtain ⟨t, rfl⟩ : ∃ t, b = d + (a + (t + 1)) := ⟨b - d - a - 1, by omega⟩
  have hd : ((d : ℂ) + 1) / ((d : ℂ) + 2 - 1) = 1 := by
    rw [show (d : ℂ) + 2 - 1 = d + 1 by ring]; exact div_self (by exact_mod_cast Nat.succ_ne_zero d)
  rw [brXd_two_vac hI, jbQt, smul_smul, show d + (a + (t + 1)) - d = a + (t + 1) by omega,
    show a + (t + 1) - a = t + 1 by omega, Nat.add_sub_cancel, embF_zcd, embF_zcd']
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, sub_self, zero_div, mul_zero, zero_smul,
    sub_zero, hd, smul_sub, smul_tmul', smul_smul, smul_mul_assoc]
  rw [sub_eq_add_neg, ← neg_tmul, add_comm (_ ⊗ₜ[ℂ] (𝔊.wittDagger 0 * I)), ← neg_smul, ← neg_smul]
  have e1 : (a : ℂ) + d + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + d)
  have e2 : (a : ℂ) + t + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + t)
  refine tmul_add_tmul_eq (smul_congr ?_ (by ring)) (smul_congr ?_ (by ring))
  · rw [Nat.factorial_succ (a + d)]
    have := fac_ne (a + d); have := fac_ne (a + (t + 1)); have := fac_ne (d + (a + (t + 1)))
    have := fac_ne a
    push_cast
    field_simp

  · rw [show a + (t + 1) = (a + t) + 1 by omega, Nat.factorial_succ (a + t),
      show a + (d + 1) = a + d + 1 by omega]
    have := fac_ne (a + d + 1); have := fac_ne (a + t); have := fac_ne (d + (a + t + 1))
    have := fac_ne a
    push_cast
    field_simp


/-- **[BDeSLS15, §4.1], p. 11, `a − c ≤ b`**: Theorem 3's `X^{1,1}_{a,b;c,0}` on `M^1_{c,0}(1)`
is a nonzero multiple of `p_{a,b;c,0}`. -/
theorem thmX_gen_eq_jbP (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (hca : c ≤ a) (hab : a ≤ b + c) :
    ∃ κ : ℂ, κ ≠ 0 ∧ thmX 𝔊 1 a b c 0
      ((z₁ ^ c : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = κ • jbP 𝔊 I a b c := by
  obtain ⟨κ, hκ, h⟩ := thmX_eq_smul_brX (𝔊 := 𝔊) (r := 1) hca (Nat.zero_le b) Nat.one_pos
  refine ⟨κ * ((a ! * b ! : ℕ) : ℂ), mul_ne_zero hκ (Nat.cast_ne_zero.2 (by positivity)), ?_⟩
  rw [h _ (gen_mem_brSub_one hI c), brX_gen_eq_jbP hI hca hab, smul_smul]

/-- **[BDeSLS15, §4.1], p. 11, `a − c > b`**: Theorem 3's `X^{1,1}_{a,b;c,0}` on `M^1_{c,0}(1)`
is a nonzero multiple of `p̃_{a,b;c,0}`. -/
theorem thmX_gen_eq_jbPt (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (hab : b + c < a) :
    ∃ κ : ℂ, κ ≠ 0 ∧ thmX 𝔊 1 a b c 0
      ((z₁ ^ c : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = κ • jbPt 𝔊 I a b c := by
  obtain ⟨κ, hκ, h⟩ := thmX_eq_smul_brX (𝔊 := 𝔊) (r := 1) (by omega : c ≤ a) (Nat.zero_le b)
    Nat.one_pos
  refine ⟨κ * ((a ! * b ! : ℕ) : ℂ), mul_ne_zero hκ (Nat.cast_ne_zero.2 (by positivity)), ?_⟩
  rw [h _ (gen_mem_brSub_one hI c), brX_gen_eq_jbPt hI hab, smul_smul]

/-- **[BDeSLS15, §4.1], p. 11, `b − d ≤ a`**: Theorem 3's `X^{1,0}_{a,b;0,d}` on `M^0_{0,d}(1)`
is a nonzero multiple of `q_{a,b;0,d}`. -/
theorem thmXd_gen_eq_jbQ (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (hdb : d ≤ b) (hba : b ≤ a + d) :
    ∃ κ : ℂ, κ ≠ 0 ∧ thmXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) =
      κ • jbQ 𝔊 I a b d := by
  obtain ⟨κ, hκ, h⟩ := thmXd_eq_smul_brXd (𝔊 := 𝔊) (s := 0) (Nat.zero_le a) hdb le_rfl
  refine ⟨κ * -((a ! * b ! : ℕ) : ℂ),
    mul_ne_zero hκ (neg_ne_zero.2 (Nat.cast_ne_zero.2 (by positivity))), ?_⟩
  have h' : thmXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) =
      κ • brXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) := h _ (gen_mem_brSub_zero hI d)
  rw [h', brXd_gen_eq_jbQ hI hdb hba, smul_smul]

/-- **[BDeSLS15, §4.1], p. 12, `b − d > a`**: Theorem 3's `X^{1,0}_{a,b;0,d}` on `M^0_{0,d}(1)`
is a nonzero multiple of `q̃_{a,b;0,d}`. -/
theorem thmXd_gen_eq_jbQt (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (hab : a + d < b) :
    ∃ κ : ℂ, κ ≠ 0 ∧ thmXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) =
      κ • jbQt 𝔊 I a b d := by
  obtain ⟨κ, hκ, h⟩ := thmXd_eq_smul_brXd (𝔊 := 𝔊) (s := 0) (Nat.zero_le a) (by omega : d ≤ b)
    le_rfl
  refine ⟨κ * -((a ! * b ! : ℕ) : ℂ),
    mul_ne_zero hκ (neg_ne_zero.2 (Nat.cast_ne_zero.2 (by positivity))), ?_⟩
  have h' : thmXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) =
      κ • brXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) := h _ (gen_mem_brSub_zero hI d)
  rw [h', brXd_gen_eq_jbQt hI hab, smul_smul]

/-! ## Corollary 2: the bases of `M^1_{a,b}(2)` -/

variable (𝔊 I) in
/-- **The basis element of §4.2 named by a step `(c, d, e)`**: `p_{a,b;c,0}` or `p̃_{a,b;c,0}` for
`e = 0`, `q_{a,b;0,d}` or `q̃_{a,b;0,d}` for `e = 1`. -/
def jbE (a b : ℕ) (x : Fin (a + 1) × Fin (b + 1) × Fin 2) : HPoly A (0 + 1 + 1) :=
  if (x.2.2 : ℕ) = 0 then (if a - x.1 ≤ b then jbP 𝔊 I a b x.1 else jbPt 𝔊 I a b x.1)
  else (if b - x.2.1 ≤ a then jbQ 𝔊 I a b x.2.1 else jbQt 𝔊 I a b x.2.1)

/-- A pattern of `M^1_{a,b}(2)` with top step `(c, d, 0)` has `d = 0`, and its `g^ν_μ` is
`X^{2,1,1}_{a,b,c,0} z₁^c 𝔣₁† I`. -/
private theorem spB_two_of_step_zero {a b : ℕ} (y : SGTP (0 + 1) 1 a b) (he : (y.step.2.2 : ℕ) = 0) :
    (y.step.2.1 : ℕ) = 0 ∧ spB 𝔊 I y = brX 𝔊 1 a b y.step.1 0
      ((z₁ ^ (y.step.1 : ℕ) : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) := by
  have h : (1 - (y.step.2.2 : ℕ) = 0 ∧ (y.step.1 : ℕ) = 0) ∨
      (1 - (y.step.2.2 : ℕ) = 1 ∧ (y.step.2.1 : ℕ) = 0) := y.tail.2
  have hd : (y.step.2.1 : ℕ) = 0 := by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  refine ⟨hd, ?_⟩
  have e2 : spB (hckRestrictGens 𝔊) I y.tail = (X (Fin.castAdd 1 0) ^ (y.step.1 : ℕ) : HZPoly 1) ⊗ₜ
      ((hckRestrictGens 𝔊).wittDagger 0 * I) := by
    simp only [spB, show 1 - (y.step.2.2 : ℕ) = 1 by omega, one_ne_zero, ite_false]
  rw [spB_eq, e2, hLift_tmul, map_pow, liftZ_X_castAdd, hckRestrictGens_wittDagger, brOp,
    ite_eq_left he, hd]
  rfl

/-- A pattern of `M^1_{a,b}(2)` with top step `(c, d, 1)` has `c = 0`, and its `g^ν_μ` is
`X^{2,1,0}_{a,b,0,d} z₁ᶜ^d I`. -/
private theorem spB_two_of_step_one {a b : ℕ} (y : SGTP (0 + 1) 1 a b) (he : (y.step.2.2 : ℕ) = 1) :
    (y.step.1 : ℕ) = 0 ∧ spB 𝔊 I y = brXd 𝔊 1 a b 0 y.step.2.1
      ((z₁c ^ (y.step.2.1 : ℕ) : HZPoly (0 + 1 + 1)) ⊗ₜ I) := by
  have h : (1 - (y.step.2.2 : ℕ) = 0 ∧ (y.step.1 : ℕ) = 0) ∨
      (1 - (y.step.2.2 : ℕ) = 1 ∧ (y.step.2.1 : ℕ) = 0) := y.tail.2
  have hc : (y.step.1 : ℕ) = 0 := by rcases h with ⟨_, h1⟩ | ⟨h2, _⟩ <;> omega
  refine ⟨hc, ?_⟩
  have e2 : spB (hckRestrictGens 𝔊) I y.tail =
      (X (Fin.natAdd 1 0) ^ (y.step.2.1 : ℕ) : HZPoly 1) ⊗ₜ I := by
    simp only [spB, show 1 - (y.step.2.2 : ℕ) = 0 by omega, ite_true]
  rw [spB_eq, e2, hLift_tmul, map_pow, liftZ_X_natAdd, brOp, ite_eq_right (by omega), hc]

/-- **[BDeSLS15, Corollary 2], p. 15**: every `g^ν_μ` of [BDeSL15] in `M^1_{a,b}(2)` is a nonzero
multiple of the basis element of §4.2 named by its top step. -/
theorem spB_two_eq (hI : ∀ j, 𝔊.witt j * I = 0) {a b : ℕ} (y : SGTP (0 + 1) 1 a b) :
    ∃ κ : ℂ, κ ≠ 0 ∧ spB 𝔊 I y = κ • jbE 𝔊 I a b y.step := by
  have hab : ((a ! * b ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  rcases Nat.lt_or_ge (y.step.2.2 : ℕ) 1 with he | he
  · have he : (y.step.2.2 : ℕ) = 0 := by omega
    obtain ⟨-, h⟩ := spB_two_of_step_zero (𝔊 := 𝔊) (I := I) y he
    have hc := Nat.lt_succ_iff.1 y.step.1.2
    refine ⟨_, hab, ?_⟩
    rw [h, jbE, ite_eq_left he]
    by_cases h' : a - (y.step.1 : ℕ) ≤ b
    · rw [ite_eq_left h', brX_gen_eq_jbP hI hc (by omega)]
    · rw [ite_eq_right h', brX_gen_eq_jbPt hI (by omega)]
  · have he : (y.step.2.2 : ℕ) = 1 := by have := y.step.2.2.2; omega
    obtain ⟨-, h⟩ := spB_two_of_step_one (𝔊 := 𝔊) (I := I) y he
    have hd := Nat.lt_succ_iff.1 y.step.2.1.2
    refine ⟨_, neg_ne_zero.2 hab, ?_⟩
    rw [h, jbE, ite_eq_right (by omega)]
    by_cases h' : b - (y.step.2.1 : ℕ) ≤ a
    · rw [ite_eq_left h', brXd_gen_eq_jbQ hI hd (by omega)]
    · rw [ite_eq_right h', brXd_gen_eq_jbQt hI (by omega)]

/-- **[BDeSLS15, Corollary 2], p. 15, independence**: the basis elements of §4.2 are linearly
independent. -/
theorem jbE_linearIndependent {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) (a b : ℕ) :
    LinearIndependent ℂ (fun y : SGTP (0 + 1) 1 a b => jbE 𝔊 I a b y.step) := by
  choose κ hκ h using spB_two_eq (𝔊 := 𝔊) hV.witt_I (a := a) (b := b)
  have li := (spB_linearIndependent (A := A) (k := 0 + 1) (r := 1) (a := a) (b := b) (𝔊 := 𝔊)
    hV).units_smul
    fun y => Units.mk0 (κ y)⁻¹ (inv_ne_zero (hκ y))
  convert li using 1
  funext y
  rw [Pi.smul_apply', h y, Units.smul_mk0, smul_smul, inv_mul_cancel₀ (hκ y), one_smul]

/-- **[BDeSLS15, Corollary 2], p. 15, spanning**: the basis elements of §4.2 span `M^1_{a,b}(2)`
(values in the range of `ρ`). -/
theorem jbE_span {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {a b : ℕ} {G : HPoly A (0 + 1 + 1)}
    (hG : G ∈ hMonSpin 𝔊 a b (((0 + 1 + 1 : ℕ) : ℤ) - (1 : ℕ))) (hρ : ρ.lTensor _ G = G) :
    G ∈ Submodule.span ℂ (Set.range fun y : SGTP (0 + 1) 1 a b => jbE 𝔊 I a b y.step) := by
  choose κ hκ h using spB_two_eq (𝔊 := 𝔊) hV.witt_I (a := a) (b := b)
  refine Submodule.span_le.2 ?_ (spB_span (k := 0 + 1) hV hG hρ)
  rintro _ ⟨y, rfl⟩
  show spB 𝔊 I y ∈ _
  rw [h y]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)

/-! ## The branching (9) -/

private theorem brSub_one_eq_bot {c d : ℕ} (hd : d ≠ 0) : brSub 𝔊 c d 1 = ⊥ := by
  refine eq_bot_iff.2 fun M hM => ?_
  obtain ⟨x, hx, -, rfl⟩ := exists_hLift_eq_of_mem_brSub hM
  rw [eq_zero_of_mem_hMonSpin_top (n := 0 + 1) hx hd, map_zero]
  rfl

private theorem brSub_zero_eq_bot {c d : ℕ} (hc : c ≠ 0) : brSub 𝔊 c d 0 = ⊥ := by
  refine eq_bot_iff.2 fun M hM => ?_
  obtain ⟨x, hx, -, rfl⟩ := exists_hLift_eq_of_mem_brSub hM
  rw [eq_zero_of_mem_hMonSpin_zero (n := 0 + 1) hx hc, map_zero]
  rfl

variable (𝔊) in
/-- **[BDeSLS15, (9)], p. 10, spanning**: `M^1_{a,b}(2) = ⨁_{c ≤ a} X^{1,1}_{a,b;c,0} M^1_{c,0}(1) ⊕
⨁_{d ≤ b} X^{1,0}_{a,b;0,d} M^0_{0,d}(1)`. -/
theorem hMonSpin_two_eq (a b : ℕ) :
    hMonSpin 𝔊 a b (((0 + 1 + 1 : ℕ) : ℤ) - (1 : ℕ)) =
      (⨆ c ∈ Finset.range (a + 1), (brSub 𝔊 c 0 1).map (thmX 𝔊 1 a b c 0)) ⊔
        ⨆ d ∈ Finset.range (b + 1), (brSub 𝔊 0 d 0).map (thmXd 𝔊 1 a b 0 d) := by
  refine le_antisymm ((hMonSpin_le_thmSpan (k := 0) (s := 0) le_rfl a b).trans
    (iSup₂_le fun c hc => iSup₂_le fun d hd => sup_le ?_ ?_)) (sup_le ?_ ?_)
  · rcases Nat.eq_zero_or_pos d with rfl | hd'
    · exact le_sup_of_le_left (le_iSup₂_of_le c hc le_rfl)
    · rw [brSub_one_eq_bot (c := c) (show d ≠ 0 by omega), Submodule.map_bot]
      exact bot_le
  · rcases Nat.eq_zero_or_pos c with rfl | hc'
    · exact le_sup_of_le_right (le_iSup₂_of_le d hd le_rfl)
    · rw [brSub_zero_eq_bot (by omega), Submodule.map_bot]
      exact bot_le
  · refine iSup₂_le fun c hc => le_trans ?_ (thmSpan_le (k := 0) (s := 0) le_rfl a b)
    exact le_iSup₂_of_le c hc (le_iSup₂_of_le 0 (by simp) le_sup_left)
  · refine iSup₂_le fun d hd => le_trans ?_ (thmSpan_le (k := 0) (s := 0) le_rfl a b)
    exact le_iSup₂_of_le 0 (by simp) (le_iSup₂_of_le d hd le_sup_right)

/-- **[BDeSLS15, (9)], p. 10, directness**: a vanishing sum of the summands of (9) has all
summands zero. -/
theorem two_independent (a b : ℕ) (M M' : ℕ → HPoly A (0 + 1 + 1))
    (hM : ∀ c, M c ∈ brSub 𝔊 c 0 1) (hM' : ∀ d, M' d ∈ brSub 𝔊 0 d 0)
    (h0 : ∑ c ∈ Finset.range (a + 1), thmX 𝔊 1 a b c 0 (M c) +
      ∑ d ∈ Finset.range (b + 1), thmXd 𝔊 1 a b 0 d (M' d) = 0) :
    (∀ c ≤ a, M c = 0) ∧ ∀ d ≤ b, M' d = 0 := by
  have key := thmX_independent (𝔊 := 𝔊) (k := 0) (s := 0) le_rfl a b
    (fun c d => if d = 0 then M c else 0) (fun c d => if c = 0 then M' d else 0)
    (fun c d => by
      by_cases hd : d = 0
      · rw [ite_eq_left hd, hd]; exact hM c
      · rw [ite_eq_right hd]; exact zero_mem _)
    (fun c d => by
      by_cases hc : c = 0
      · rw [ite_eq_left hc, hc]; exact hM' d
      · rw [ite_eq_right hc]; exact zero_mem _)
    (Eq.trans ?_ h0)
  · exact ⟨fun c hc => by simpa using (key c hc 0 (Nat.zero_le _)).1,
      fun d hd => by simpa using (key 0 (Nat.zero_le _) d hd).2⟩
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single 0 (fun d _ hd => by rw [ite_eq_right hd, map_zero])
      (fun h => absurd (by simp) h), ite_eq_left rfl]
  · rw [Finset.sum_eq_single 0 (fun c _ hc => Finset.sum_eq_zero fun d _ => by
      rw [ite_eq_right hc, map_zero]) (fun h => absurd (by simp) h)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ite_eq_left rfl]

/-! ## Proposition 1 in the shape of the basis elements -/

private theorem zlNormSq_one : zlNormSq 1 = z₁ * z₁c := by simp [zlNormSq]

private theorem hjq_zero' (α β : ℝ) : hjq 1 0 α β = 1 := jacQ_zero α β _ _

private theorem D₁_z₁ : pderiv (zlVar 1 0) z₁ = 1 := pderiv_X_self _
private theorem D₁_z₁c : pderiv (zlVar 1 0) z₁c = 0 := pderiv_X_of_ne (by decide)
private theorem D₁_z₂ : pderiv (zlVar 1 0) z₂ = 0 := pderiv_X_of_ne (by decide)
private theorem D₁_z₂c : pderiv (zlVar 1 0) z₂c = 0 := pderiv_X_of_ne (by decide)
private theorem D₁c_z₁ : pderiv (zlcVar 1 0) z₁ = 0 := pderiv_X_of_ne (by decide)
private theorem D₁c_z₁c : pderiv (zlcVar 1 0) z₁c = 1 := pderiv_X_self _
private theorem D₁c_z₂ : pderiv (zlcVar 1 0) z₂ = 0 := pderiv_X_of_ne (by decide)
private theorem D₁c_z₂c : pderiv (zlcVar 1 0) z₂c = 0 := pderiv_X_of_ne (by decide)

/-- Proposition 1 (i) for every `l`: `∂_{z₁} Q^{α,β}_l = −(l + β) z₁ᶜ Q^{α+1,β}_{l−1}`. -/
private theorem pd1_hjq (l : ℕ) {α α' : ℝ} (β : ℝ) (hα : α' = α + 1) :
    pderiv (zlVar 1 0) (hjq 1 l α β) = (-((l : ℂ) + (β : ℂ))) • (z₁c * hjqPred 1 l α' β) := by
  subst hα
  cases l with
  | zero => rw [hjq_zero', Derivation.map_one_eq_zero, hjqPred, mul_zero, smul_zero]
  | succ l =>
    rw [pderiv_zlVar_hjq, hjqPred]
    congr 1
    push_cast; ring

/-- Proposition 1 (ii) for every `l`: `∂_{z₁ᶜ} Q^{α,β}_l = −(l + β) z₁ Q^{α+1,β}_{l−1}`. -/
private theorem pd1c_hjq (l : ℕ) {α α' : ℝ} (β : ℝ) (hα : α' = α + 1) :
    pderiv (zlcVar 1 0) (hjq 1 l α β) = (-((l : ℂ) + (β : ℂ))) • (z₁ * hjqPred 1 l α' β) := by
  subst hα
  cases l with
  | zero => rw [hjq_zero', Derivation.map_one_eq_zero, hjqPred, mul_zero, smul_zero]
  | succ l =>
    rw [pderiv_zlcVar_hjq, hjqPred]
    congr 1
    push_cast; ring

private theorem pd1_hjqPred (l : ℕ) {α α' : ℝ} (β : ℝ) (hα : α' = α + 1) :
    pderiv (zlVar 1 0) (hjqPred 1 l α β) =
      (-((l : ℂ) - 1 + (β : ℂ))) • (z₁c * hjqPred 1 (l - 1) α' β) := by
  cases l with
  | zero => simp [hjqPred]
  | succ l =>
    rw [hjqPred, pd1_hjq l β hα, Nat.add_sub_cancel]
    push_cast; ring_nf

private theorem pd1c_hjqPred (l : ℕ) {α α' : ℝ} (β : ℝ) (hα : α' = α + 1) :
    pderiv (zlcVar 1 0) (hjqPred 1 l α β) =
      (-((l : ℂ) - 1 + (β : ℂ))) • (z₁ * hjqPred 1 (l - 1) α' β) := by
  cases l with
  | zero => simp [hjqPred]
  | succ l =>
    rw [hjqPred, pd1c_hjq l β hα, Nat.add_sub_cancel]
    push_cast; ring_nf

/-- `∂_{z₁}` of `M W Q^{α,β}_l`, `M`, `W` free of `z₁`, by Proposition 1 (i). -/
private theorem pd1_B {M W : HZPoly 2} (hM : pderiv (zlVar 1 0) M = 0)
    (hW : pderiv (zlVar 1 0) W = 0) (l : ℕ) {α α' : ℝ} (β : ℝ) (hα : α' = α + 1) :
    pderiv (zlVar 1 0) (M * W * hjq 1 l α β) =
      (-((l : ℂ) + (β : ℂ))) • (M * z₁c * W * hjqPred 1 l α' β) := by
  rw [Derivation.leibniz, Derivation.leibniz, hM, hW, pd1_hjq l β hα]
  simp only [smul_eq_mul, smul_eq_C_mul, mul_zero, add_zero]
  ring

private theorem pd1_B' {M W : HZPoly 2} (hM : pderiv (zlVar 1 0) M = 0)
    (hW : pderiv (zlVar 1 0) W = 0) (l : ℕ) {α α' : ℝ} (β : ℝ) (hα : α' = α + 1) :
    pderiv (zlVar 1 0) (M * W * hjqPred 1 l α β) =
      (-((l : ℂ) - 1 + (β : ℂ))) • (M * z₁c * W * hjqPred 1 (l - 1) α' β) := by
  rw [Derivation.leibniz, Derivation.leibniz, hM, hW, pd1_hjqPred l β hα]
  simp only [smul_eq_mul, smul_eq_C_mul, mul_zero, add_zero]
  ring

/-- `∂_{z₁ᶜ}` of `M W Q^{α,β}_l`, `M`, `W` free of `z₁ᶜ`, by Proposition 1 (ii). -/
private theorem pd1c_B {M W : HZPoly 2} (hM : pderiv (zlcVar 1 0) M = 0)
    (hW : pderiv (zlcVar 1 0) W = 0) (l : ℕ) {α α' : ℝ} (β : ℝ) (hα : α' = α + 1) :
    pderiv (zlcVar 1 0) (M * W * hjq 1 l α β) =
      (-((l : ℂ) + (β : ℂ))) • (M * z₁ * W * hjqPred 1 l α' β) := by
  rw [Derivation.leibniz, Derivation.leibniz, hM, hW, pd1c_hjq l β hα]
  simp only [smul_eq_mul, smul_eq_C_mul, mul_zero, add_zero]
  ring

private theorem pd1c_B' {M W : HZPoly 2} (hM : pderiv (zlcVar 1 0) M = 0)
    (hW : pderiv (zlcVar 1 0) W = 0) (l : ℕ) {α α' : ℝ} (β : ℝ) (hα : α' = α + 1) :
    pderiv (zlcVar 1 0) (M * W * hjqPred 1 l α β) =
      (-((l : ℂ) - 1 + (β : ℂ))) • (M * z₁ * W * hjqPred 1 (l - 1) α' β) := by
  rw [Derivation.leibniz, Derivation.leibniz, hM, hW, pd1c_hjqPred l β hα]
  simp only [smul_eq_mul, smul_eq_C_mul, mul_zero, add_zero]
  ring

/-- Proposition 1 (vi) in the form
`∂_{z₁} (z₁^{c+1} W Q^{c+1,β}_l) = (l + c + 1) z₁^c W Q^{c,β}_l`. -/
private theorem pd1_A (c l : ℕ) {W : HZPoly 2} (hW : pderiv (zlVar 1 0) W = 0) {α α' : ℝ} (β : ℝ)
    (hα : α = c + 1) (hα' : α' = c) :
    pderiv (zlVar 1 0) (z₁ ^ (c + 1) * W * hjq 1 l α β) =
      ((l : ℂ) + (α : ℂ)) • (z₁ ^ c * W * hjq 1 l α' β) := by
  subst hα hα'
  cases l with
  | zero =>
    rw [hjq_zero', hjq_zero', mul_one, mul_one, Derivation.leibniz, Derivation.leibniz_pow, hW,
      D₁_z₁]
    simp only [smul_eq_mul, smul_eq_C_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, zero_add,
      mul_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, map_add, map_one,
      map_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  | succ l =>
    have hrec : ((c : ℝ) + 1) • hjq 1 (l + 1) ((c : ℝ) + 1) β +
        ((l : ℝ) + 1 + β) • (-zlNormSq 1 * hjq 1 l ((c : ℝ) + 1 + 1) β) =
        ((l : ℝ) + 1 + ((c : ℝ) + 1)) • hjq 1 (l + 1) ((c : ℝ) + 1 - 1) β :=
      jacQ_rec_alpha l _ β _ _
    rw [show (c : ℝ) + 1 - 1 = c by ring, zlNormSq_one] at hrec
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_C_mul, map_add, map_one,
      map_natCast] at hrec
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hW, D₁_z₁, pderiv_zlVar_hjq]
    simp only [smul_eq_mul, smul_eq_C_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, zero_add,
      mul_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, map_add, map_one,
      map_natCast, map_neg, Nat.cast_add, Nat.cast_one]
    linear_combination (z₁ ^ c * W) * hrec

/-- Proposition 1 (vi) in the form
`∂_{z₁ᶜ} (z₁ᶜ^{d+1} W Q^{d+1,β}_l) = (l + d + 1) z₁ᶜ^d W Q^{d,β}_l`. -/
private theorem pd1c_A (c l : ℕ) {W : HZPoly 2} (hW : pderiv (zlcVar 1 0) W = 0) {α α' : ℝ}
    (β : ℝ) (hα : α = c + 1) (hα' : α' = c) :
    pderiv (zlcVar 1 0) (z₁c ^ (c + 1) * W * hjq 1 l α β) =
      ((l : ℂ) + (α : ℂ)) • (z₁c ^ c * W * hjq 1 l α' β) := by
  subst hα hα'
  cases l with
  | zero =>
    rw [hjq_zero', hjq_zero', mul_one, mul_one, Derivation.leibniz, Derivation.leibniz_pow, hW,
      D₁c_z₁c]
    simp only [smul_eq_mul, smul_eq_C_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, zero_add,
      mul_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, map_add, map_one,
      map_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  | succ l =>
    have hrec : ((c : ℝ) + 1) • hjq 1 (l + 1) ((c : ℝ) + 1) β +
        ((l : ℝ) + 1 + β) • (-zlNormSq 1 * hjq 1 l ((c : ℝ) + 1 + 1) β) =
        ((l : ℝ) + 1 + ((c : ℝ) + 1)) • hjq 1 (l + 1) ((c : ℝ) + 1 - 1) β :=
      jacQ_rec_alpha l _ β _ _
    rw [show (c : ℝ) + 1 - 1 = c by ring, zlNormSq_one] at hrec
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_C_mul, map_add, map_one,
      map_natCast] at hrec
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hW, D₁c_z₁c,
      pderiv_zlcVar_hjq]
    simp only [smul_eq_mul, smul_eq_C_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, zero_add,
      mul_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, map_add, map_one,
      map_natCast, map_neg, Nat.cast_add, Nat.cast_one]
    linear_combination (z₁c ^ c * W) * hrec

private theorem pd1_A' (c l : ℕ) {W : HZPoly 2} (hW : pderiv (zlVar 1 0) W = 0) {α α' : ℝ}
    (β : ℝ) (hα : α = c + 1) (hα' : α' = c) :
    pderiv (zlVar 1 0) (z₁ ^ (c + 1) * W * hjqPred 1 l α β) =
      ((l : ℂ) - 1 + (α : ℂ)) • (z₁ ^ c * W * hjqPred 1 l α' β) := by
  cases l with
  | zero => simp [hjqPred]
  | succ l =>
    rw [hjqPred, hjqPred, pd1_A c l hW β hα hα']
    push_cast; ring_nf

private theorem pd1c_A' (c l : ℕ) {W : HZPoly 2} (hW : pderiv (zlcVar 1 0) W = 0) {α α' : ℝ}
    (β : ℝ) (hα : α = c + 1) (hα' : α' = c) :
    pderiv (zlcVar 1 0) (z₁c ^ (c + 1) * W * hjqPred 1 l α β) =
      ((l : ℂ) - 1 + (α : ℂ)) • (z₁c ^ c * W * hjqPred 1 l α' β) := by
  cases l with
  | zero => simp [hjqPred]
  | succ l =>
    rw [hjqPred, hjqPred, pd1c_A c l hW β hα hα']
    push_cast; ring_nf

/-! ## Proposition 2: the Appell property -/

variable (𝔊 I) in
/-- **The normalized basis element `p_{a,b;c,0}`** (or `p̃_{a,b;c,0}`):
`(a! b!)⁻¹ X^{2,1,1}_{a,b,c,0} z₁^c 𝔣₁† I`. -/
def jbPn (a b c : ℕ) : HPoly A (0 + 1 + 1) :=
  ((a ! * b ! : ℕ) : ℂ)⁻¹ • brX 𝔊 1 a b c 0 ((z₁ ^ c : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I))

variable (𝔊 I) in
/-- **The normalized basis element `q_{a,b;0,d}`** (or `q̃_{a,b;0,d}`):
`−(a! b!)⁻¹ X^{2,1,0}_{a,b,0,d} z₁ᶜ^d I`. -/
def jbQn (a b d : ℕ) : HPoly A (0 + 1 + 1) :=
  (-((a ! * b ! : ℕ) : ℂ)⁻¹) • brXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I)

/-- By `brX_gen_eq_jbP`, the normalized element is `p_{a,b;c,0}` for `a − c ≤ b`. -/
theorem jbPn_eq_jbP (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (hca : c ≤ a) (hab : a ≤ b + c) :
    jbPn 𝔊 I a b c = jbP 𝔊 I a b c := by
  rw [jbPn, brX_gen_eq_jbP hI hca hab, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by positivity)), one_smul]

/-- By `brX_gen_eq_jbPt`, the normalized element is `p̃_{a,b;c,0}` for `a − c > b`. -/
theorem jbPn_eq_jbPt (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (hab : b + c < a) :
    jbPn 𝔊 I a b c = jbPt 𝔊 I a b c := by
  rw [jbPn, brX_gen_eq_jbPt hI hab, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by positivity)), one_smul]

/-- By `brXd_gen_eq_jbQ`, the normalized element is `q_{a,b;0,d}` for `b − d ≤ a`. -/
theorem jbQn_eq_jbQ (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (hdb : d ≤ b) (hba : b ≤ a + d) :
    jbQn 𝔊 I a b d = jbQ 𝔊 I a b d := by
  rw [jbQn, brXd_gen_eq_jbQ hI hdb hba, smul_smul, neg_mul_neg,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by positivity)), one_smul]

/-- By `brXd_gen_eq_jbQt`, the normalized element is `q̃_{a,b;0,d}` for `b − d > a`. -/
theorem jbQn_eq_jbQt (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (hab : a + d < b) :
    jbQn 𝔊 I a b d = jbQt 𝔊 I a b d := by
  rw [jbQn, brXd_gen_eq_jbQt hI hab, smul_smul, neg_mul_neg,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by positivity)), one_smul]

private theorem jbP_eq (c l j : ℕ) {a b : ℕ} (ha : a = c + l) (hb : b = l + j) :
    jbP 𝔊 I a b c = (((c + l)! * (l + j)! : ℕ) : ℂ)⁻¹ •
      ((z₁ ^ c * z₂c ^ j * hjq 1 l (c : ℕ) j) ⊗ₜ (𝔊.wittDagger 0 * I) +
        (z₁ ^ (c + 1) * z₂c ^ (j + 1) * hjqPred 1 l (c + 1 : ℕ) (j + 1 : ℕ)) ⊗ₜ
          (𝔊.wittDagger 1 * I)) := by
  subst ha hb
  rw [jbP, show c + l - c = l by omega, show l + j + c - (c + l) = j by omega]

private theorem jbPt_eq (c b i : ℕ) {a : ℕ} (ha : a = c + (b + (i + 1))) :
    jbPt 𝔊 I a b c = (((b + (i + 1))! * (b + c + 1)! : ℕ) : ℂ)⁻¹ •
      ((((b + c + 1 : ℕ) : ℂ) • (z₁ ^ c * z₂ ^ (i + 1) * hjq 1 b (c : ℕ) (i + 1 : ℕ))) ⊗ₜ
          (𝔊.wittDagger 0 * I) +
        (((b + (i + 1) : ℕ) : ℂ) • (z₁ ^ (c + 1) * z₂ ^ i * hjq 1 b (c + 1 : ℕ) i)) ⊗ₜ
          (𝔊.wittDagger 1 * I)) := by
  subst ha
  rw [jbPt, show c + (b + (i + 1)) - c = b + (i + 1) by omega,
    show b + (i + 1) - b = i + 1 by omega, Nat.add_sub_cancel]

private theorem jbQ_eq (d l i : ℕ) {a b : ℕ} (ha : a = l + i) (hb : b = d + l) :
    jbQ 𝔊 I a b d = (((l + i)! * (d + l)! : ℕ) : ℂ)⁻¹ •
      ((z₁c ^ (d + 1) * z₂ ^ (i + 1) * hjqPred 1 l (d + 1 : ℕ) (i + 1 : ℕ)) ⊗ₜ
          (𝔊.wittDagger 0 * I) -
        (z₁c ^ d * z₂ ^ i * hjq 1 l (d : ℕ) i) ⊗ₜ (𝔊.wittDagger 1 * I)) := by
  subst ha hb
  rw [jbQ, show d + l - d = l by omega, show l + i + d - (d + l) = i by omega]

private theorem jbQt_eq (d a t : ℕ) {b : ℕ} (hb : b = d + (a + (t + 1))) :
    jbQt 𝔊 I a b d = (((a + d + 1)! * (a + (t + 1))! : ℕ) : ℂ)⁻¹ •
      ((((a + (t + 1) : ℕ) : ℂ) • (z₁c ^ (d + 1) * z₂c ^ t * hjq 1 a (d + 1 : ℕ) t)) ⊗ₜ
          (𝔊.wittDagger 0 * I) -
        (((a + d + 1 : ℕ) : ℂ) • (z₁c ^ d * z₂c ^ (t + 1) * hjq 1 a (d : ℕ) (t + 1 : ℕ))) ⊗ₜ
          (𝔊.wittDagger 1 * I)) := by
  subst hb
  rw [jbQt, show d + (a + (t + 1)) - d = a + (t + 1) by omega,
    show a + (t + 1) - a = t + 1 by omega, Nat.add_sub_cancel]

private theorem dz0_tmul (p : HZPoly (0 + 1 + 1)) (v : A) :
    (hPolyDW 𝔊).dz 0 (p ⊗ₜ v) = pderiv (zlVar 1 0) p ⊗ₜ v := by
  rw [dz_hPolyDW, hzPolyOp_tmul, zVarDer_apply]; rfl

private theorem dzc0_tmul (p : HZPoly (0 + 1 + 1)) (v : A) :
    (hPolyDW 𝔊).dzc 0 (p ⊗ₜ v) = pderiv (zlcVar 1 0) p ⊗ₜ v := by
  rw [dzc_hPolyDW, hzPolyOp_tmul, zVarDer_apply]; rfl

private theorem pd_pow {v : Fin (1 + 1 + (1 + 1))} {p : HZPoly 2} (hp : pderiv v p = 0) (n : ℕ) :
    pderiv v (p ^ n) = 0 := by
  rw [Derivation.leibniz_pow, hp, smul_zero, smul_zero]

private theorem pd_pow_zero (v : Fin (1 + 1 + (1 + 1))) (p : HZPoly 2) : pderiv v (p ^ 0) = 0 := by
  rw [pow_zero, Derivation.map_one_eq_zero]

private theorem comp_eq {s s' μ : ℂ} {X Y Z : HZPoly 2} (hX : X = μ • Y) (hYZ : Y = Z)
    (h : s * μ = s') : s • X = s' • Z := by
  rw [hX, hYZ, smul_smul, h]

/-- Pushes `∂` into the two components and splits along `𝔣₁† I`, `𝔣₂† I`. -/
local macro "split_comps" : tactic => `(tactic| (
  simp only [map_smul, map_add, map_sub, dz0_tmul, dzc0_tmul, Derivation.map_smul, smul_add,
    smul_sub, smul_tmul', smul_smul, sub_eq_add_neg, ← neg_tmul, map_neg, Derivation.map_neg,
    smul_neg, ← neg_smul, neg_add, neg_neg]
  refine tmul_add_tmul_eq ?_ ?_))

/-- Closes a factorial identity of the normalizing constants. -/
local macro "coef_tac" : tactic =>
  `(tactic| (push_cast; first | (field_simp; done) | (field_simp; ring)))

/-! ### `∂_{z₁}` -/

private theorem dz1_p (hI : ∀ j, 𝔊.witt j * I = 0) (c l j : ℕ) :
    (hPolyDW 𝔊).dz 0 (jbPn 𝔊 I (c + 1 + l) (l + j) (c + 1)) = jbPn 𝔊 I (c + l) (l + j) c := by
  rw [jbPn_eq_jbP hI (by omega) (by omega), jbPn_eq_jbP hI (by omega) (by omega),
    jbP_eq (c + 1) l j rfl rfl, jbP_eq c l j rfl rfl]
  split_comps
  · refine comp_eq (pd1_A c l (pd_pow D₁_z₂c j) _ ?_ rfl) rfl ?_
    · push_cast; ring
    rw [show c + 1 + l = (c + l) + 1 by omega, Nat.factorial_succ]
    have : (c : ℂ) + l + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + l)
    coef_tac
  · refine comp_eq (pd1_A' (c + 1) l (pd_pow D₁_z₂c (j + 1)) _ ?_ rfl) rfl ?_
    · push_cast; ring
    rw [show c + 1 + l = (c + l) + 1 by omega, Nat.factorial_succ]
    have : (c : ℂ) + l + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + l)
    coef_tac

private theorem dz1_pt (hI : ∀ j, 𝔊.witt j * I = 0) (c b i : ℕ) :
    (hPolyDW 𝔊).dz 0 (jbPn 𝔊 I (c + 1 + (b + (i + 1))) b (c + 1)) =
      jbPn 𝔊 I (c + (b + (i + 1))) b c := by
  rw [jbPn_eq_jbPt hI (by omega), jbPn_eq_jbPt hI (by omega), jbPt_eq (c + 1) b i rfl,
    jbPt_eq c b i rfl]
  split_comps
  · refine comp_eq (pd1_A c b (pd_pow D₁_z₂ (i + 1)) _ ?_ rfl) rfl ?_
    · push_cast; ring
    rw [show b + (c + 1) + 1 = (b + c + 1) + 1 by omega, Nat.factorial_succ (b + c + 1)]
    have : (b : ℂ) + c + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b + c + 1)
    coef_tac
  · refine comp_eq (pd1_A (c + 1) b (pd_pow D₁_z₂ i) _ ?_ rfl) rfl ?_
    · push_cast; ring
    rw [show b + (c + 1) + 1 = (b + c + 1) + 1 by omega, Nat.factorial_succ (b + c + 1)]
    have : (b : ℂ) + c + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b + c + 1)
    coef_tac

private theorem dz1_p0p (hI : ∀ j, 𝔊.witt j * I = 0) (l j : ℕ) :
    (hPolyDW 𝔊).dz 0 (jbPn 𝔊 I (l + 1) (l + 1 + j) 0) = -jbQn 𝔊 I l (l + 1 + j) 0 := by
  rw [jbPn_eq_jbP hI (by omega) (by omega), jbQn_eq_jbQt hI (by omega),
    jbP_eq 0 (l + 1) j (by omega) rfl, jbQt_eq 0 l j (by omega)]
  split_comps
  · refine comp_eq (pd1_B (α' := ((0 + 1 : ℕ) : ℝ)) (pd_pow_zero _ _) (pd_pow D₁_z₂c j) (l + 1) _
      ?_) ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show 0 + (l + 1) = l + 1 by omega, show l + 0 + 1 = l + 1 by omega,
      show l + (j + 1) = l + 1 + j by omega]
    coef_tac
  · refine comp_eq (pd1_A' 0 (l + 1) (pd_pow D₁_z₂c (j + 1)) _ ?_ rfl) ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show 0 + (l + 1) = l + 1 by omega, show l + 0 + 1 = l + 1 by omega,
      show l + (j + 1) = l + 1 + j by omega]
    coef_tac

private theorem dz1_p0pt (hI : ∀ j, 𝔊.witt j * I = 0) (b i : ℕ) :
    (hPolyDW 𝔊).dz 0 (jbPn 𝔊 I (b + i + 1) b 0) = -jbQn 𝔊 I (b + i) b 0 := by
  rw [jbPn_eq_jbPt hI (by omega), jbQn_eq_jbQ hI (by omega) (by omega), jbPt_eq 0 b i (by omega),
    jbQ_eq 0 b i rfl (by omega)]
  split_comps
  · refine comp_eq (pd1_B (α' := ((0 + 1 : ℕ) : ℝ)) (pd_pow_zero _ _) (pd_pow D₁_z₂ (i + 1)) b _ ?_)
      ?_ ?_
    · push_cast; ring
    · ring
    rw [show b + (i + 1) = (b + i) + 1 by omega, Nat.factorial_succ (b + i),
      show b + 0 + 1 = b + 1 by omega, Nat.factorial_succ b, show 0 + b = b by omega]
    have : (b : ℂ) + i + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b + i)
    have : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
    coef_tac
  · refine comp_eq (pd1_A 0 b (pd_pow D₁_z₂ i) _ ?_ rfl) ?_ ?_
    · push_cast; ring
    · ring
    rw [show b + (i + 1) = (b + i) + 1 by omega, Nat.factorial_succ (b + i),
      show b + 0 + 1 = b + 1 by omega, Nat.factorial_succ b, show 0 + b = b by omega]
    have : (b : ℂ) + i + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b + i)
    have : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
    coef_tac

private theorem dz1_q (hI : ∀ j, 𝔊.witt j * I = 0) (d l i : ℕ) :
    (hPolyDW 𝔊).dz 0 (jbQn 𝔊 I (l + 1 + i) (d + (l + 1)) d) =
      -jbQn 𝔊 I (l + i) (d + (l + 1)) (d + 1) := by
  rw [jbQn_eq_jbQ hI (by omega) (by omega), jbQn_eq_jbQ hI (by omega) (by omega),
    jbQ_eq d (l + 1) i rfl rfl, jbQ_eq (d + 1) l i rfl (by omega)]
  split_comps
  · refine comp_eq (pd1_B' (α' := ((d + 1 + 1 : ℕ) : ℝ)) (pd_pow D₁_z₁c (d + 1))
      (pd_pow D₁_z₂ (i + 1)) (l + 1) _ ?_) ?_ ?_
    · push_cast; ring
    · simp only [Nat.add_sub_cancel]; ring
    rw [show l + 1 + i = (l + i) + 1 by omega, Nat.factorial_succ (l + i),
      show d + (l + 1) = d + 1 + l by omega]
    have : (l : ℂ) + i + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + i)
    coef_tac
  · refine comp_eq (pd1_B (α' := ((d + 1 : ℕ) : ℝ)) (pd_pow D₁_z₁c d) (pd_pow D₁_z₂ i) (l + 1) _ ?_)
      ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show l + 1 + i = (l + i) + 1 by omega, Nat.factorial_succ (l + i),
      show d + (l + 1) = d + 1 + l by omega]
    have : (l : ℂ) + i + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + i)
    coef_tac

private theorem dz1_qt (hI : ∀ j, 𝔊.witt j * I = 0) (d a t : ℕ) :
    (hPolyDW 𝔊).dz 0 (jbQn 𝔊 I (a + 1) (d + (a + 1 + (t + 1))) d) =
      -jbQn 𝔊 I a (d + (a + 1 + (t + 1))) (d + 1) := by
  rw [jbQn_eq_jbQt hI (by omega), jbQn_eq_jbQt hI (by omega), jbQt_eq d (a + 1) t rfl,
    jbQt_eq (d + 1) a t (by omega)]
  split_comps
  · refine comp_eq (pd1_B (α' := ((d + 1 + 1 : ℕ) : ℝ)) (pd_pow D₁_z₁c (d + 1)) (pd_pow D₁_z₂c t)
      (a + 1) _ ?_) ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show a + (t + 1) = a + t + 1 by omega, show a + 1 + (t + 1) = a + t + 1 + 1 by omega,
      Nat.factorial_succ (a + t + 1), show a + 1 + d + 1 = a + (d + 1) + 1 by omega]
    have : (a : ℂ) + t + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + t + 1)
    coef_tac
  · refine comp_eq (pd1_B (α' := ((d + 1 : ℕ) : ℝ)) (pd_pow D₁_z₁c d) (pd_pow D₁_z₂c (t + 1))
      (a + 1) _ ?_) ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show a + (t + 1) = a + t + 1 by omega, show a + 1 + (t + 1) = a + t + 1 + 1 by omega,
      Nat.factorial_succ (a + t + 1), show a + 1 + d + 1 = a + (d + 1) + 1 by omega]
    have : (a : ℂ) + t + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + t + 1)
    coef_tac

/-! ### `∂_{z₁ᶜ}` -/

private theorem dzc1_p (hI : ∀ j, 𝔊.witt j * I = 0) (c l j : ℕ) :
    (hPolyDW 𝔊).dzc 0 (jbPn 𝔊 I (c + (l + 1)) (l + 1 + j) c) =
      -jbPn 𝔊 I (c + (l + 1)) (l + j) (c + 1) := by
  rw [jbPn_eq_jbP hI (by omega) (by omega), jbPn_eq_jbP hI (by omega) (by omega),
    jbP_eq c (l + 1) j rfl rfl, jbP_eq (c + 1) l j (by omega) rfl]
  split_comps
  · refine comp_eq (pd1c_B (α' := ((c + 1 : ℕ) : ℝ)) (pd_pow D₁c_z₁ c) (pd_pow D₁c_z₂c j) (l + 1) _
      ?_) ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show l + 1 + j = (l + j) + 1 by omega, Nat.factorial_succ (l + j),
      show c + (l + 1) = c + 1 + l by omega]
    have : (l : ℂ) + j + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + j)
    coef_tac
  · refine comp_eq (pd1c_B' (α' := ((c + 1 + 1 : ℕ) : ℝ)) (pd_pow D₁c_z₁ (c + 1))
      (pd_pow D₁c_z₂c (j + 1)) (l + 1) _ ?_) ?_ ?_
    · push_cast; ring
    · simp only [Nat.add_sub_cancel]; ring
    rw [show l + 1 + j = (l + j) + 1 by omega, Nat.factorial_succ (l + j),
      show c + (l + 1) = c + 1 + l by omega]
    have : (l : ℂ) + j + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + j)
    coef_tac

private theorem dzc1_pt (hI : ∀ j, 𝔊.witt j * I = 0) (c b i : ℕ) :
    (hPolyDW 𝔊).dzc 0 (jbPn 𝔊 I (c + (b + 1 + (i + 1))) (b + 1) c) =
      -jbPn 𝔊 I (c + (b + 1 + (i + 1))) b (c + 1) := by
  rw [jbPn_eq_jbPt hI (by omega), jbPn_eq_jbPt hI (by omega), jbPt_eq c (b + 1) i rfl,
    jbPt_eq (c + 1) b i (by omega)]
  split_comps
  · refine comp_eq (pd1c_B (α' := ((c + 1 : ℕ) : ℝ)) (pd_pow D₁c_z₁ c) (pd_pow D₁c_z₂ (i + 1))
      (b + 1) _ ?_) ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show b + 1 + (i + 1) = b + i + 1 + 1 by omega, show b + (i + 1) = b + i + 1 by omega,
      Nat.factorial_succ (b + i + 1), show b + 1 + c + 1 = b + (c + 1) + 1 by omega]
    have : (b : ℂ) + i + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b + i + 1)
    coef_tac
  · refine comp_eq (pd1c_B (α' := ((c + 1 + 1 : ℕ) : ℝ)) (pd_pow D₁c_z₁ (c + 1)) (pd_pow D₁c_z₂ i)
      (b + 1) _ ?_) ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show b + 1 + (i + 1) = b + i + 1 + 1 by omega, show b + (i + 1) = b + i + 1 by omega,
      Nat.factorial_succ (b + i + 1), show b + 1 + c + 1 = b + (c + 1) + 1 by omega]
    have : (b : ℂ) + i + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b + i + 1)
    coef_tac

private theorem dzc1_q (hI : ∀ j, 𝔊.witt j * I = 0) (d l i : ℕ) :
    (hPolyDW 𝔊).dzc 0 (jbQn 𝔊 I (l + i) (d + 1 + l) (d + 1)) = jbQn 𝔊 I (l + i) (d + l) d := by
  rw [jbQn_eq_jbQ hI (by omega) (by omega), jbQn_eq_jbQ hI (by omega) (by omega),
    jbQ_eq (d + 1) l i rfl rfl, jbQ_eq d l i rfl rfl]
  split_comps
  · refine comp_eq (pd1c_A' (d + 1) l (pd_pow D₁c_z₂ (i + 1)) _ ?_ rfl) rfl ?_
    · push_cast; ring
    rw [show d + 1 + l = (d + l) + 1 by omega, Nat.factorial_succ (d + l)]
    have : (d : ℂ) + l + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + l)
    coef_tac
  · refine comp_eq (pd1c_A d l (pd_pow D₁c_z₂ i) _ ?_ rfl) rfl ?_
    · push_cast; ring
    rw [show d + 1 + l = (d + l) + 1 by omega, Nat.factorial_succ (d + l)]
    have : (d : ℂ) + l + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + l)
    coef_tac

private theorem dzc1_qt (hI : ∀ j, 𝔊.witt j * I = 0) (d a t : ℕ) :
    (hPolyDW 𝔊).dzc 0 (jbQn 𝔊 I a (d + 1 + (a + (t + 1))) (d + 1)) =
      jbQn 𝔊 I a (d + (a + (t + 1))) d := by
  rw [jbQn_eq_jbQt hI (by omega), jbQn_eq_jbQt hI (by omega), jbQt_eq (d + 1) a t rfl,
    jbQt_eq d a t rfl]
  split_comps
  · refine comp_eq (pd1c_A (d + 1) a (pd_pow D₁c_z₂c t) _ ?_ rfl) rfl ?_
    · push_cast; ring
    rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega, Nat.factorial_succ (a + d + 1)]
    have : (a : ℂ) + d + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + d + 1)
    coef_tac
  · refine comp_eq (pd1c_A d a (pd_pow D₁c_z₂c (t + 1)) _ ?_ rfl) rfl ?_
    · push_cast; ring
    rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega, Nat.factorial_succ (a + d + 1)]
    have : (a : ℂ) + d + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + d + 1)
    coef_tac

private theorem dzc1_q0 (hI : ∀ j, 𝔊.witt j * I = 0) (l i : ℕ) :
    (hPolyDW 𝔊).dzc 0 (jbQn 𝔊 I (l + 1 + i) (l + 1) 0) = jbPn 𝔊 I (l + 1 + i) l 0 := by
  rw [jbQn_eq_jbQ hI (by omega) (by omega), jbPn_eq_jbPt hI (by omega),
    jbQ_eq 0 (l + 1) i rfl (by omega), jbPt_eq 0 l i (by omega)]
  split_comps
  · refine comp_eq (pd1c_A' 0 (l + 1) (pd_pow D₁c_z₂ (i + 1)) _ ?_ rfl) ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show 0 + (l + 1) = l + 1 by omega, show l + 0 + 1 = l + 1 by omega,
      show l + (i + 1) = l + 1 + i by omega]
    coef_tac
  · refine comp_eq (pd1c_B (α' := ((0 + 1 : ℕ) : ℝ)) (pd_pow_zero _ _) (pd_pow D₁c_z₂ i) (l + 1) _
      ?_) ?_ ?_
    · push_cast; ring
    · simp only [hjqPred]; ring
    rw [show 0 + (l + 1) = l + 1 by omega, show l + 0 + 1 = l + 1 by omega,
      show l + (i + 1) = l + 1 + i by omega]
    coef_tac

private theorem dzc1_q0t (hI : ∀ j, 𝔊.witt j * I = 0) (a t : ℕ) :
    (hPolyDW 𝔊).dzc 0 (jbQn 𝔊 I a (a + (t + 1)) 0) = jbPn 𝔊 I a (a + t) 0 := by
  rw [jbQn_eq_jbQt hI (by omega), jbPn_eq_jbP hI (by omega) (by omega), jbQt_eq 0 a t (by omega),
    jbP_eq 0 a t (by omega) rfl]
  split_comps
  · refine comp_eq (pd1c_A 0 a (pd_pow D₁c_z₂c t) _ ?_ rfl) ?_ ?_
    · push_cast; ring
    · ring
    rw [show a + 0 + 1 = a + 1 by omega, Nat.factorial_succ a,
      show a + (t + 1) = a + t + 1 by omega, Nat.factorial_succ (a + t), show 0 + a = a by omega]
    have : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have : (a : ℂ) + t + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + t)
    coef_tac
  · refine comp_eq (pd1c_B (α' := ((0 + 1 : ℕ) : ℝ)) (pd_pow_zero _ _) (pd_pow D₁c_z₂c (t + 1)) a _
      ?_) ?_ ?_
    · push_cast; ring
    · ring
    rw [show a + 0 + 1 = a + 1 by omega, Nat.factorial_succ a,
      show a + (t + 1) = a + t + 1 by omega, Nat.factorial_succ (a + t), show 0 + a = a by omega]
    have : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have : (a : ℂ) + t + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + t)
    coef_tac

/-! ### Proposition 2 -/

private theorem jbPn_congr {a a' b b' c c' : ℕ} (ha : a = a') (hb : b = b') (hc : c = c') :
    jbPn 𝔊 I a b c = jbPn 𝔊 I a' b' c' := by subst ha hb hc; rfl

private theorem jbQn_congr {a a' b b' d d' : ℕ} (ha : a = a') (hb : b = b') (hd : d = d') :
    jbQn 𝔊 I a b d = jbQn 𝔊 I a' b' d' := by subst ha hb hd; rfl

/-- `p_{a,b;c,0} = 0` for `a < c`. -/
theorem jbPn_of_lt {a b c : ℕ} (h : a < c) : jbPn 𝔊 I a b c = 0 := by
  rw [jbPn, brX_of_lt_left h, LinearMap.zero_apply, smul_zero]

/-- `q_{a,b;0,d} = 0` for `b < d`. -/
theorem jbQn_of_lt {a b d : ℕ} (h : b < d) : jbQn 𝔊 I a b d = 0 := by
  rw [jbQn, brXd_of_lt_right h, LinearMap.zero_apply, smul_zero]

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₂}`**: `∂_{z₂} p_{a,b;c,0} = p_{a−1,b;c,0}` (also for
`p̃`, crossing from `p̃` to `p` at `c = a − b − 1`), `a ≥ 1`; `p_{a−1,b;a,0} = 0` (`jbPn_of_lt`). -/
theorem dz2_jbPn (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (ha : 1 ≤ a) :
    (hPolyDW 𝔊).dz 1 (jbPn 𝔊 I a b c) = jbPn 𝔊 I (a - 1) b c := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  show (hPolyDW 𝔊).dz (Fin.last (0 + 1)) _ = _
  rw [jbPn, jbPn, map_smul, dz_last_brX (gen_mem_brSub_one hI c), smul_smul, Nat.add_sub_cancel]
  congr 1
  rw [Nat.factorial_succ]
  have : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  coef_tac

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₂ᶜ}`**: `∂_{z₂ᶜ} p_{a,b;c,0} = p_{a,b−1;c,0}`,
`b ≥ 1`. -/
theorem dzc2_jbPn (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (hb : 1 ≤ b) :
    (hPolyDW 𝔊).dzc 1 (jbPn 𝔊 I a b c) = jbPn 𝔊 I a (b - 1) c := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  show (hPolyDW 𝔊).dzc (Fin.last (0 + 1)) _ = _
  rw [jbPn, jbPn, map_smul, dzc_last_brX (gen_mem_brSub_one hI c), smul_smul, Nat.add_sub_cancel]
  congr 1
  rw [Nat.factorial_succ b]
  have : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  coef_tac

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₂}`**: `∂_{z₂} q_{a,b;0,d} = q_{a−1,b;0,d}` (also for
`q̃`), `a ≥ 1`. -/
theorem dz2_jbQn (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (ha : 1 ≤ a) :
    (hPolyDW 𝔊).dz 1 (jbQn 𝔊 I a b d) = jbQn 𝔊 I (a - 1) b d := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  show (hPolyDW 𝔊).dz (Fin.last (0 + 1)) _ = _
  rw [jbQn, jbQn, map_smul, dz_last_brXd (gen_mem_brSub_zero hI d), smul_smul, Nat.add_sub_cancel]
  congr 1
  rw [Nat.factorial_succ]
  have : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  coef_tac

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₂ᶜ}`**: `∂_{z₂ᶜ} q_{a,b;0,d} = q_{a,b−1;0,d}`, `b ≥ 1`;
`q_{a,b−1;0,b} = 0` (`jbQn_of_lt`). -/
theorem dzc2_jbQn (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (hb : 1 ≤ b) :
    (hPolyDW 𝔊).dzc 1 (jbQn 𝔊 I a b d) = jbQn 𝔊 I a (b - 1) d := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  show (hPolyDW 𝔊).dzc (Fin.last (0 + 1)) _ = _
  rw [jbQn, jbQn, map_smul, dzc_last_brXd (gen_mem_brSub_zero hI d), smul_smul, Nat.add_sub_cancel]
  congr 1
  rw [Nat.factorial_succ b]
  have : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  coef_tac

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₁}`**: `∂_{z₁} p_{a,b;c,0} = p_{a−1,b;c−1,0}`,
`1 ≤ c ≤ a` (for `p` and for `p̃`). -/
theorem dz1_jbPn (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (hc : 1 ≤ c) (hca : c ≤ a) :
    (hPolyDW 𝔊).dz 0 (jbPn 𝔊 I a b c) = jbPn 𝔊 I (a - 1) b (c - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  by_cases h : a ≤ b + (c + 1)
  · obtain ⟨l, rfl⟩ : ∃ l, a = c + 1 + l := ⟨a - c - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = l + j := ⟨b - l, by omega⟩
    exact (dz1_p hI c l j).trans (jbPn_congr (by omega) rfl (by omega))
  · obtain ⟨i, rfl⟩ : ∃ i, a = c + 1 + (b + (i + 1)) := ⟨a - c - 1 - b - 1, by omega⟩
    exact (dz1_pt hI c b i).trans (jbPn_congr (by omega) rfl (by omega))

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₁}`**: `∂_{z₁} p_{a,b;0,0} = −q_{a−1,b;0,0}`, `a ≥ 1`
(`p → q̃` for `a ≤ b`, `p̃ → q` for `a > b`). -/
theorem dz1_jbPn_zero (hI : ∀ j, 𝔊.witt j * I = 0) {a b : ℕ} (ha : 1 ≤ a) :
    (hPolyDW 𝔊).dz 0 (jbPn 𝔊 I a b 0) = -jbQn 𝔊 I (a - 1) b 0 := by
  by_cases h : a ≤ b
  · obtain ⟨l, rfl⟩ : ∃ l, a = l + 1 := ⟨a - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = l + 1 + j := ⟨b - l - 1, by omega⟩
    exact (dz1_p0p hI l j).trans (congrArg _ (jbQn_congr (by omega) rfl rfl))
  · obtain ⟨i, rfl⟩ : ∃ i, a = b + i + 1 := ⟨a - b - 1, by omega⟩
    exact (dz1_p0pt hI b i).trans (congrArg _ (jbQn_congr (by omega) rfl rfl))

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₁}`**: `∂_{z₁} q_{a,b;0,d} = −q_{a−1,b;0,d+1}`,
`d < b`, `a ≥ 1` (for `q` and for `q̃`). -/
theorem dz1_jbQn (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (ha : 1 ≤ a) (hd : d < b) :
    (hPolyDW 𝔊).dz 0 (jbQn 𝔊 I a b d) = -jbQn 𝔊 I (a - 1) b (d + 1) := by
  by_cases h : b ≤ a + d
  · obtain ⟨l, rfl⟩ : ∃ l, b = d + (l + 1) := ⟨b - d - 1, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, a = l + 1 + i := ⟨a - l - 1, by omega⟩
    exact (dz1_q hI d l i).trans (congrArg _ (jbQn_congr (by omega) rfl rfl))
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, b = d + (a + 1 + (t + 1)) := ⟨b - d - a - 2, by omega⟩
    exact (dz1_qt hI d a t).trans (congrArg _ (jbQn_congr (by omega) rfl rfl))

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₁}`**: `∂_{z₁} q_{a,b;0,b} = 0`. -/
theorem dz1_jbQn_self (hI : ∀ j, 𝔊.witt j * I = 0) (a b : ℕ) :
    (hPolyDW 𝔊).dz 0 (jbQn 𝔊 I a b b) = 0 := by
  rw [jbQn_eq_jbQ hI le_rfl (by omega), jbQ_eq b 0 a (by omega) (by omega)]
  simp [hjqPred, hjq_zero', dz0_tmul, Derivation.leibniz, pd_pow D₁_z₁c, pd_pow D₁_z₂]

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₁ᶜ}`**: `∂_{z₁ᶜ} p_{a,b;c,0} = −p_{a,b−1;c+1,0}`,
`c < a`, `b ≥ 1` (for `p` and for `p̃`). -/
theorem dzc1_jbPn (hI : ∀ j, 𝔊.witt j * I = 0) {a b c : ℕ} (hb : 1 ≤ b) (hc : c < a) :
    (hPolyDW 𝔊).dzc 0 (jbPn 𝔊 I a b c) = -jbPn 𝔊 I a (b - 1) (c + 1) := by
  by_cases h : a ≤ b + c
  · obtain ⟨l, rfl⟩ : ∃ l, a = c + (l + 1) := ⟨a - c - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = l + 1 + j := ⟨b - l - 1, by omega⟩
    exact (dzc1_p hI c l j).trans (congrArg _ (jbPn_congr rfl (by omega) rfl))
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, a = c + (b + 1 + (i + 1)) := ⟨a - c - b - 2, by omega⟩
    exact (dzc1_pt hI c b i).trans (congrArg _ (jbPn_congr rfl (by omega) rfl))

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₁ᶜ}`**: `∂_{z₁ᶜ} p_{a,b;a,0} = 0`. -/
theorem dzc1_jbPn_self (hI : ∀ j, 𝔊.witt j * I = 0) (a b : ℕ) :
    (hPolyDW 𝔊).dzc 0 (jbPn 𝔊 I a b a) = 0 := by
  rw [jbPn_eq_jbP hI le_rfl (by omega), jbP_eq a 0 b (by omega) (by omega)]
  simp only [hjqPred, hjq_zero', mul_zero, zero_tmul, add_zero, mul_one, map_smul, dzc0_tmul,
    Derivation.leibniz, pd_pow D₁c_z₁, pd_pow D₁c_z₂c, smul_zero, zero_add]

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₁ᶜ}`**: `∂_{z₁ᶜ} q_{a,b;0,d} = q_{a,b−1;0,d−1}`,
`1 ≤ d ≤ b` (for `q` and for `q̃`). -/
theorem dzc1_jbQn (hI : ∀ j, 𝔊.witt j * I = 0) {a b d : ℕ} (hd : 1 ≤ d) (hdb : d ≤ b) :
    (hPolyDW 𝔊).dzc 0 (jbQn 𝔊 I a b d) = jbQn 𝔊 I a (b - 1) (d - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  by_cases h : b ≤ a + (d + 1)
  · obtain ⟨l, rfl⟩ : ∃ l, b = d + 1 + l := ⟨b - d - 1, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, a = l + i := ⟨a - l, by omega⟩
    exact (dzc1_q hI d l i).trans (jbQn_congr rfl (by omega) (by omega))
  · obtain ⟨t, rfl⟩ : ∃ t, b = d + 1 + (a + (t + 1)) := ⟨b - d - 1 - a - 1, by omega⟩
    exact (dzc1_qt hI d a t).trans (jbQn_congr rfl (by omega) (by omega))

/-- **[BDeSLS15, Proposition 2], p. 16, `∂_{z₁ᶜ}`**: `∂_{z₁ᶜ} q_{a,b;0,0} = p_{a,b−1;0,0}`, `b ≥ 1`
(`q → p̃` for `b ≤ a`, `q̃ → p` for `b > a`). -/
theorem dzc1_jbQn_zero (hI : ∀ j, 𝔊.witt j * I = 0) {a b : ℕ} (hb : 1 ≤ b) :
    (hPolyDW 𝔊).dzc 0 (jbQn 𝔊 I a b 0) = jbPn 𝔊 I a (b - 1) 0 := by
  by_cases h : b ≤ a
  · obtain ⟨l, rfl⟩ : ∃ l, b = l + 1 := ⟨b - 1, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, a = l + 1 + i := ⟨a - l - 1, by omega⟩
    exact (dzc1_q0 hI l i).trans (jbPn_congr rfl (by omega) rfl)
  · obtain ⟨t, rfl⟩ : ∃ t, b = a + (t + 1) := ⟨b - a - 1, by omega⟩
    exact (dzc1_q0t hI a t).trans (jbPn_congr rfl (by omega) rfl)

/-! ### Three misprints of Proposition 2 -/

/-- The basis element `q_{a,b;0,d}`, `d ≤ b`, is nonzero (it is a nonzero multiple of a `g^ν_μ`). -/
private theorem jbQn_ne_zero {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {a b d : ℕ} (hd : d ≤ b) :
    jbQn 𝔊 I a b d ≠ 0 := by
  let y : SGTP (0 + 1) 1 a b := ⟨(⟨0, by omega⟩, ⟨d, by omega⟩, 1),
    ⟨⟨(), Or.inl ⟨rfl, rfl⟩⟩, Nat.le_of_lt_succ (Fin.is_lt _), by omega, by omega⟩⟩
  have hne := (spB_linearIndependent (A := A) (k := 0 + 1) (r := 1) (a := a) (b := b) (𝔊 := 𝔊)
    hV).ne_zero y
  rw [(spB_two_of_step_one (𝔊 := 𝔊) (I := I) y rfl).2] at hne
  rw [jbQn]
  exact smul_ne_zero (neg_ne_zero.2 (inv_ne_zero (Nat.cast_ne_zero.2 (by positivity)))) hne

/-- The basis element `p_{a,b;c,0}`, `c ≤ a`, is nonzero. -/
private theorem jbPn_ne_zero {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {a b c : ℕ} (hc : c ≤ a) :
    jbPn 𝔊 I a b c ≠ 0 := by
  let y : SGTP (0 + 1) 1 a b := ⟨(⟨c, by omega⟩, ⟨0, by omega⟩, 0),
    ⟨⟨(), Or.inr ⟨rfl, rfl⟩⟩, Nat.le_of_lt_succ (Fin.is_lt _), by omega, by omega⟩⟩
  have hne := (spB_linearIndependent (A := A) (k := 0 + 1) (r := 1) (a := a) (b := b) (𝔊 := 𝔊)
    hV).ne_zero y
  rw [(spB_two_of_step_zero (𝔊 := 𝔊) (I := I) y rfl).2] at hne
  rw [jbPn]
  exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 (by positivity))) hne

private theorem neg_ne_self' {x : HPoly A (0 + 1 + 1)} (hx : x ≠ 0) : -x ≠ x := fun h => hx <| by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel x
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **[BDeSLS15, Proposition 2], p. 17, a misprint**: for `a > b`, `d < b`, the paper prints
`∂_{z₁} q_{a,b;0,d} = q_{a−1,b;0,d+1}`; in fact `∂_{z₁} q_{a,b;0,d} = −q_{a−1,b;0,d+1} ≠
q_{a−1,b;0,d+1}`. -/
theorem dz1_jbQ_misprint {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {a b d : ℕ} (hab : b < a)
    (hd : d < b) :
    (hPolyDW 𝔊).dz 0 (jbQ 𝔊 I a b d) = -jbQ 𝔊 I (a - 1) b (d + 1) ∧
      (hPolyDW 𝔊).dz 0 (jbQ 𝔊 I a b d) ≠ jbQ 𝔊 I (a - 1) b (d + 1) := by
  rw [← jbQn_eq_jbQ hV.witt_I (by omega) (by omega), ← jbQn_eq_jbQ hV.witt_I (by omega) (by omega),
    dz1_jbQn hV.witt_I (by omega) hd]
  exact ⟨rfl, neg_ne_self' (jbQn_ne_zero hV (by omega))⟩

/-- **[BDeSLS15, Proposition 2], p. 17, a misprint**: for `a > b`, `a − b ≤ c < a`, the paper prints
`∂_{z₁ᶜ} p_{a,b;c,0} = p_{a,b−1;c+1,0}`; in fact `∂_{z₁ᶜ} p_{a,b;c,0} = −p_{a,b−1;c+1,0} ≠
p_{a,b−1;c+1,0}`. -/
theorem dzc1_jbP_misprint {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {a b c : ℕ} (hab : b < a)
    (hc : a - b ≤ c) (hca : c < a) :
    (hPolyDW 𝔊).dzc 0 (jbP 𝔊 I a b c) = -jbP 𝔊 I a (b - 1) (c + 1) ∧
      (hPolyDW 𝔊).dzc 0 (jbP 𝔊 I a b c) ≠ jbP 𝔊 I a (b - 1) (c + 1) := by
  rw [← jbPn_eq_jbP hV.witt_I (by omega) (by omega), ← jbPn_eq_jbP hV.witt_I (by omega) (by omega),
    dzc1_jbPn hV.witt_I (by omega) hca]
  exact ⟨rfl, neg_ne_self' (jbPn_ne_zero hV (by omega))⟩

/-- **[BDeSLS15, Proposition 2], p. 17, a misprint**: for `a = b ≥ 1`, the paper prints
`∂_{z₁} p_{a,a;0,0} = q̃_{a−1,a;0,0}`; in fact `∂_{z₁} p_{a,a;0,0} = −q̃_{a−1,a;0,0} ≠
q̃_{a−1,a;0,0}`. -/
theorem dz1_jbP_misprint {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {a : ℕ} (ha : 1 ≤ a) :
    (hPolyDW 𝔊).dz 0 (jbP 𝔊 I a a 0) = -jbQt 𝔊 I (a - 1) a 0 ∧
      (hPolyDW 𝔊).dz 0 (jbP 𝔊 I a a 0) ≠ jbQt 𝔊 I (a - 1) a 0 := by
  rw [← jbPn_eq_jbP hV.witt_I (Nat.zero_le _) (by omega), ← jbQn_eq_jbQt hV.witt_I (by omega),
    dz1_jbPn_zero hV.witt_I ha]
  exact ⟨rfl, neg_ne_self' (jbQn_ne_zero hV (Nat.zero_le _))⟩

end Two

end ClassicalAnalysis

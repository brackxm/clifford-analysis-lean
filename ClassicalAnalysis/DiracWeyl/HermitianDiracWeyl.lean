/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracWeylAlgebra
public import ClassicalAnalysis.Algebra.CliffordGenerators

/-!
# The Hermitean Dirac operators in a Dirac–Weyl system

On `ℝ^{2n}` with coordinates `(x₁, …, xₙ, y₁, …, yₙ)`, here the `n + n` indices
`Fin.castAdd n j` and `Fin.natAdd n j`, a Dirac–Weyl system `S` over a complex algebra `R` (the
partial derivatives `Dᵢ`, the coordinates `Xᵢ`, the generators `Gᵢ` of `DiracWeylAlgebra.lean`)
carries the operators of Hermitean Clifford analysis [BDeSS08b, §§2–3]:

* the Witt elements `𝔣ⱼ = ½(Gⱼ − i G_{n+j})`, `𝔣ⱼ† = −½(Gⱼ + i G_{n+j})` (`witt`, `wittDagger`),
  isotropic with the Grassmann and duality identities `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0`, `𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ† = 0`,
  `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ` (`witt_anticomm`, `wittDagger_anticomm`, `witt_mul_wittDagger_add`), from
  `vecG_anticomm`, `u v + v u = −2 ∑ uₐ vₐ` for complex combinations of the generators;
* the complex coordinates `zⱼ = xⱼ + i yⱼ`, `z̄ⱼ = xⱼ − i yⱼ` and the Cauchy–Riemann operators
  `∂_{zⱼ} = ½(∂_{xⱼ} − i ∂_{yⱼ})`, `∂_{z̄ⱼ} = ½(∂_{xⱼ} + i ∂_{yⱼ})` (`zCoord`, `zcCoord`, `dz`,
  `dzc`), with `[∂_{zₖ}, zⱼ] = [∂_{z̄ₖ}, z̄ⱼ] = δⱼₖ` and the other brackets `0`;
* the Hermitean vector variables `z = ∑ 𝔣ⱼ zⱼ`, `z† = ∑ 𝔣ⱼ† z̄ⱼ` (`hz`, `hzDagger`), the Hermitean
  Dirac operators `∂_z = ∑ 𝔣ⱼ† ∂_{zⱼ}`, `∂_z† = ∑ 𝔣ⱼ ∂_{z̄ⱼ}` (`hDirac`, `hDiracDagger`), the twisted
  vector `X| = ∑ⱼ (yⱼ eⱼ − xⱼ e_{n+j})` and its Dirac operator `∂_{X|}` (`twistedPos`,
  `twistedDirac`); `X = z − z†`, `X| = −i(z + z†)`, `∂_X = 2(∂_z† − ∂_z)`, `∂_{X|} = −2i(∂_z† + ∂_z)`
  (`pos_eq`, `twistedPos_eq`, `dirac_eq`, `twistedDirac_eq`);
* `z² = (z†)² = ∂_z² = (∂_z†)² = 0`, `z z† + z† z = |z|²`, `Δ = 4(∂_z ∂_z† + ∂_z† ∂_z)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (S : DiracWeylSystem R m)

/-- The generators as anticommuting square roots of `−1`. -/
def gens : CliffordGens R m := ⟨S.G, S.G_sq, S.G_anticomm⟩

/-- The vector `∑ₐ uₐ Gₐ` of complex coefficients `u`. -/
abbrev vecG (u : Fin m → ℂ) : R := S.gens.vecG u

private theorem vecG_commute_X (u : Fin m → ℂ) (i : Fin m) : S.vecG u * S.X i = S.X i * S.vecG u := by
  simp only [vecG, CliffordGens.vecG, gens, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, S.G_X]

private theorem vecG_commute_D (u : Fin m → ℂ) (i : Fin m) : S.vecG u * S.D i = S.D i * S.vecG u := by
  simp only [vecG, CliffordGens.vecG, gens, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, S.G_D]

omit [Algebra ℂ R] in
/-- The product of two sums of fermion–boson products `aⱼ pⱼ`, `bₖ qₖ`, the `a`, `b` commuting with
the `p`, `q`, and the `p` with the `q`: `{∑ aⱼpⱼ, ∑ bₖqₖ} = ∑ⱼₖ {aⱼ, bₖ} pⱼ qₖ`. -/
theorem sum_mul_sum_anticomm {ι : Type*} [Fintype ι] (a b p q : ι → R)
    (hbp : ∀ j k, p j * b k = b k * p j) (haq : ∀ j k, q k * a j = a j * q k)
    (hpq : ∀ j k, p j * q k = q k * p j) :
    (∑ j, a j * p j) * (∑ k, b k * q k) + (∑ k, b k * q k) * (∑ j, a j * p j) =
      ∑ j, ∑ k, (a j * b k + b k * a j) * (p j * q k) := by
  rw [sum_mul_sum, sum_mul_sum, sum_comm (f := fun k j => b k * q k * (a j * p j)),
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [add_mul, mul_assoc, ← mul_assoc (p j), hbp, mul_assoc, mul_assoc, mul_assoc,
    ← mul_assoc (q k), haq, mul_assoc, hpq]
  simp only [mul_assoc]

/-! ## The Witt basis, the complex coordinates and the Cauchy–Riemann operators -/

section Hermitean

variable {n : ℕ} (S : DiracWeylSystem R (n + n))

open CliffordGens (castAdd_ne_natAdd natAdd_ne_castAdd castAdd_eq_castAdd_iff wittCoeff
  wittDaggerCoeff)

/-- **The Witt element `𝔣ⱼ = ½(eⱼ − i e_{n+j})`**. -/
def witt (j : Fin n) : R := S.gens.witt j

/-- **The Witt element `𝔣ⱼ† = −½(eⱼ + i e_{n+j})`**. -/
def wittDagger (j : Fin n) : R := S.gens.wittDagger j

theorem witt_eq (j : Fin n) :
    S.witt j = (1 / 2 : ℂ) • (S.G (Fin.castAdd n j) - Complex.I • S.G (Fin.natAdd n j)) :=
  S.gens.witt_eq j

theorem wittDagger_eq (j : Fin n) :
    S.wittDagger j = -((1 / 2 : ℂ) • (S.G (Fin.castAdd n j) + Complex.I • S.G (Fin.natAdd n j))) :=
  S.gens.wittDagger_eq j

theorem witt_anticomm (j k : Fin n) : S.witt j * S.witt k + S.witt k * S.witt j = 0 :=
  S.gens.witt_anticomm j k

theorem wittDagger_anticomm (j k : Fin n) :
    S.wittDagger j * S.wittDagger k + S.wittDagger k * S.wittDagger j = 0 :=
  S.gens.wittDagger_anticomm j k

theorem witt_mul_wittDagger_add (j k : Fin n) :
    S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 :=
  S.gens.witt_mul_wittDagger_add j k

/-- The complex coordinate `zⱼ = xⱼ + i yⱼ`. -/
def zCoord (j : Fin n) : R := S.X (Fin.castAdd n j) + Complex.I • S.X (Fin.natAdd n j)

/-- The conjugate coordinate `z̄ⱼ = xⱼ − i yⱼ`. -/
def zcCoord (j : Fin n) : R := S.X (Fin.castAdd n j) - Complex.I • S.X (Fin.natAdd n j)

/-- The Cauchy–Riemann operator `∂_{zⱼ} = ½(∂_{xⱼ} − i ∂_{yⱼ})`. -/
def dz (j : Fin n) : R := (1 / 2 : ℂ) • (S.D (Fin.castAdd n j) - Complex.I • S.D (Fin.natAdd n j))

/-- The conjugate Cauchy–Riemann operator `∂_{z̄ⱼ} = ½(∂_{xⱼ} + i ∂_{yⱼ})`. -/
def dzc (j : Fin n) : R := (1 / 2 : ℂ) • (S.D (Fin.castAdd n j) + Complex.I • S.D (Fin.natAdd n j))

/-! ### The canonical commutation relations of `zⱼ`, `z̄ⱼ`, `∂_{zⱼ}`, `∂_{z̄ⱼ}` -/

theorem dz_mul_zCoord (k j : Fin n) :
    S.dz k * S.zCoord j = S.zCoord j * S.dz k + if k = j then 1 else 0 := by
  simp only [dz, zCoord, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    S.D_X, castAdd_eq_castAdd_iff, Fin.natAdd_inj, castAdd_ne_natAdd, natAdd_ne_castAdd,
    ite_false, add_zero, smul_add, smul_sub, smul_smul]
  split_ifs <;> herm_scalars

theorem dz_mul_zcCoord (k j : Fin n) : S.dz k * S.zcCoord j = S.zcCoord j * S.dz k := by
  simp only [dz, zcCoord, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    S.D_X, castAdd_eq_castAdd_iff, Fin.natAdd_inj, castAdd_ne_natAdd, natAdd_ne_castAdd,
    ite_false, add_zero, smul_add, smul_sub, smul_smul]
  split_ifs <;> herm_scalars

theorem dzc_mul_zcCoord (k j : Fin n) :
    S.dzc k * S.zcCoord j = S.zcCoord j * S.dzc k + if k = j then 1 else 0 := by
  simp only [dzc, zcCoord, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    S.D_X, castAdd_eq_castAdd_iff, Fin.natAdd_inj, castAdd_ne_natAdd, natAdd_ne_castAdd,
    ite_false, add_zero, smul_add, smul_sub, smul_smul]
  split_ifs <;> herm_scalars

theorem dzc_mul_zCoord (k j : Fin n) : S.dzc k * S.zCoord j = S.zCoord j * S.dzc k := by
  simp only [dzc, zCoord, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    S.D_X, castAdd_eq_castAdd_iff, Fin.natAdd_inj, castAdd_ne_natAdd, natAdd_ne_castAdd,
    ite_false, add_zero, smul_add, smul_smul]
  split_ifs <;> herm_scalars

theorem zCoord_comm (j k : Fin n) : S.zCoord j * S.zCoord k = S.zCoord k * S.zCoord j := by
  simp only [zCoord, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, S.X_comm (Fin.castAdd n j),
    S.X_comm (Fin.natAdd n j)]
  module

theorem zcCoord_comm (j k : Fin n) : S.zcCoord j * S.zcCoord k = S.zcCoord k * S.zcCoord j := by
  simp only [zcCoord, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, S.X_comm (Fin.castAdd n j),
    S.X_comm (Fin.natAdd n j)]
  module

theorem zCoord_mul_zcCoord (j k : Fin n) : S.zCoord j * S.zcCoord k = S.zcCoord k * S.zCoord j := by
  simp only [zCoord, zcCoord, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    S.X_comm (Fin.castAdd n j), S.X_comm (Fin.natAdd n j)]
  module

theorem dz_comm (j k : Fin n) : S.dz j * S.dz k = S.dz k * S.dz j := by
  simp only [dz, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, S.D_comm (Fin.castAdd n j),
    S.D_comm (Fin.natAdd n j)]
  module

theorem dzc_comm (j k : Fin n) : S.dzc j * S.dzc k = S.dzc k * S.dzc j := by
  simp only [dzc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, S.D_comm (Fin.castAdd n j),
    S.D_comm (Fin.natAdd n j)]
  module

theorem dz_mul_dzc (j k : Fin n) : S.dz j * S.dzc k = S.dzc k * S.dz j := by
  simp only [dz, dzc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    S.D_comm (Fin.castAdd n j), S.D_comm (Fin.natAdd n j)]
  module

/-! ### The generators commute with the coordinates and the derivatives -/

private theorem vecG_commute_zCoord (u : Fin (n + n) → ℂ) (k : Fin n) :
    S.vecG u * S.zCoord k = S.zCoord k * S.vecG u := by
  simp only [zCoord, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, vecG_commute_X]

private theorem vecG_commute_zcCoord (u : Fin (n + n) → ℂ) (k : Fin n) :
    S.vecG u * S.zcCoord k = S.zcCoord k * S.vecG u := by
  simp only [zcCoord, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, vecG_commute_X]

private theorem vecG_commute_dz (u : Fin (n + n) → ℂ) (k : Fin n) :
    S.vecG u * S.dz k = S.dz k * S.vecG u := by
  simp only [dz, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, vecG_commute_D]

private theorem vecG_commute_dzc (u : Fin (n + n) → ℂ) (k : Fin n) :
    S.vecG u * S.dzc k = S.dzc k * S.vecG u := by
  simp only [dzc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, vecG_commute_D]

/-! ## The Hermitean vector variables and Dirac operators -/

/-- **The Hermitean vector variable `z = ∑ 𝔣ⱼ zⱼ`**. -/
def hz : R := ∑ j, S.witt j * S.zCoord j

/-- **Its Hermitean conjugate `z† = ∑ 𝔣ⱼ† z̄ⱼ`**. -/
def hzDagger : R := ∑ j, S.wittDagger j * S.zcCoord j

/-- **The Hermitean Dirac operator `∂_z = ∑ 𝔣ⱼ† ∂_{zⱼ}`**. -/
def hDirac : R := ∑ j, S.wittDagger j * S.dz j

/-- **Its Hermitean conjugate `∂_z† = ∑ 𝔣ⱼ ∂_{z̄ⱼ}`**. -/
def hDiracDagger : R := ∑ j, S.witt j * S.dzc j

/-- The twisted vector `X| = ∑ⱼ (yⱼ eⱼ − xⱼ e_{n+j})`. -/
def twistedPos : R :=
  ∑ j, (S.G (Fin.castAdd n j) * S.X (Fin.natAdd n j) - S.G (Fin.natAdd n j) * S.X (Fin.castAdd n j))

/-- The twisted Dirac operator `∂_{X|} = ∑ⱼ (eⱼ ∂_{yⱼ} − e_{n+j} ∂_{xⱼ})`. -/
def twistedDirac : R :=
  ∑ j, (S.G (Fin.castAdd n j) * S.D (Fin.natAdd n j) - S.G (Fin.natAdd n j) * S.D (Fin.castAdd n j))

/-- The `h`-Euler operator `E_z = ∑ zⱼ ∂_{zⱼ}`. -/
def hEuler : R := ∑ j, S.zCoord j * S.dz j

/-- The `h`-Euler operator `E_{z†} = ∑ z̄ⱼ ∂_{z̄ⱼ}`. -/
def hEulerDagger : R := ∑ j, S.zcCoord j * S.dzc j

/-- The `h`-spin-Euler operator `β = ∑ 𝔣ⱼ† 𝔣ⱼ`. -/
def spinEuler : R := ∑ j, S.wittDagger j * S.witt j

/-- `|z|² = ∑ zⱼ z̄ⱼ`. -/
def hNormSq : R := ∑ j, S.zCoord j * S.zcCoord j

/-- The `h`-Gamma operator `Γ_z = 2 z ∧ ∂_z = ∑ⱼₖ (𝔣ⱼ𝔣ₖ† − 𝔣ₖ†𝔣ⱼ) zⱼ ∂_{zₖ}`. -/
def hGamma : R :=
  ∑ j, ∑ k, (S.witt j * S.wittDagger k - S.wittDagger k * S.witt j) * (S.zCoord j * S.dz k)

/-- The `h`-Gamma operator `Γ_{z†} = 2 z† ∧ ∂_z† = ∑ⱼₖ (𝔣ⱼ†𝔣ₖ − 𝔣ₖ𝔣ⱼ†) z̄ⱼ ∂_{z̄ₖ}`. -/
def hGammaDagger : R :=
  ∑ j, ∑ k, (S.wittDagger j * S.witt k - S.witt k * S.wittDagger j) * (S.zcCoord j * S.dzc k)

theorem witt_commute_zCoord (j k : Fin n) : S.witt j * S.zCoord k = S.zCoord k * S.witt j :=
  S.vecG_commute_zCoord _ k

theorem witt_commute_zcCoord (j k : Fin n) : S.witt j * S.zcCoord k = S.zcCoord k * S.witt j :=
  S.vecG_commute_zcCoord _ k

theorem witt_commute_dz (j k : Fin n) : S.witt j * S.dz k = S.dz k * S.witt j :=
  S.vecG_commute_dz _ k

theorem witt_commute_dzc (j k : Fin n) : S.witt j * S.dzc k = S.dzc k * S.witt j :=
  S.vecG_commute_dzc _ k

theorem wittDagger_commute_zCoord (j k : Fin n) :
    S.wittDagger j * S.zCoord k = S.zCoord k * S.wittDagger j :=
  S.vecG_commute_zCoord _ k

theorem wittDagger_commute_zcCoord (j k : Fin n) :
    S.wittDagger j * S.zcCoord k = S.zcCoord k * S.wittDagger j :=
  S.vecG_commute_zcCoord _ k

theorem wittDagger_commute_dz (j k : Fin n) : S.wittDagger j * S.dz k = S.dz k * S.wittDagger j :=
  S.vecG_commute_dz _ k

theorem wittDagger_commute_dzc (j k : Fin n) :
    S.wittDagger j * S.dzc k = S.dzc k * S.wittDagger j :=
  S.vecG_commute_dzc _ k

/-- **`X = z − z†`**. -/
theorem pos_eq : S.pos = S.hz - S.hzDagger := by
  rw [pos, Fin.sum_univ_add, hz, hzDagger, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [witt_eq, wittDagger_eq, zCoord, zcCoord]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, smul_add,
    smul_sub, smul_smul]
  herm_scalars

/-- **`X| = −i(z + z†)`**. -/
theorem twistedPos_eq : S.twistedPos = (-Complex.I) • (S.hz + S.hzDagger) := by
  rw [twistedPos, hz, hzDagger, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [witt_eq, wittDagger_eq, zCoord, zcCoord]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, smul_add,
    smul_sub, smul_smul, smul_neg]
  herm_scalars

/-- **`∂_X = 2(∂_z† − ∂_z)`**. -/
theorem dirac_eq : S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) := by
  rw [dirac, Fin.sum_univ_add, hDirac, hDiracDagger, ← sum_sub_distrib, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [witt_eq, wittDagger_eq, dz, dzc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, smul_add,
    smul_sub, smul_smul]
  herm_scalars

/-- The generator of the rotations `z ↦ e^{iθ} z`: `J = ∑ⱼ (xⱼ ∂_{yⱼ} − yⱼ ∂_{xⱼ})`. -/
def rotGen : R :=
  ∑ j, (S.X (Fin.castAdd n j) * S.D (Fin.natAdd n j) - S.X (Fin.natAdd n j) * S.D (Fin.castAdd n j))

/-- **`E_z = ½(E − iJ)`**. -/
theorem hEuler_eq_euler_rotGen :
    S.hEuler = (1 / 2 : ℂ) • (S.euler - Complex.I • S.rotGen) := by
  rw [WeylSystem.euler, Fin.sum_univ_add, hEuler, rotGen, smul_sum, ← sum_add_distrib, ← sum_sub_distrib,
    smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [zCoord, dz]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  herm_scalars

/-- **`E_{z†} = ½(E + iJ)`**. -/
theorem hEulerDagger_eq_euler_rotGen :
    S.hEulerDagger = (1 / 2 : ℂ) • (S.euler + Complex.I • S.rotGen) := by
  rw [WeylSystem.euler, Fin.sum_univ_add, hEulerDagger, rotGen, smul_sum, ← sum_add_distrib,
    ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [zcCoord, dzc]
  simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  herm_scalars

/-- **`∂_{X|} = −2i(∂_z† + ∂_z)`**, the printed `(2/i)(∂_z† + ∂_z)`. -/
theorem twistedDirac_eq :
    S.twistedDirac = (-2 * Complex.I) • (S.hDiracDagger + S.hDirac) := by
  rw [twistedDirac, hDirac, hDiracDagger, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [witt_eq, wittDagger_eq, dz, dzc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, smul_add,
    smul_sub, smul_smul, smul_neg]
  herm_scalars

/-! ## The products of the Hermitean variables and Dirac operators -/

omit [Algebra ℂ R] in
/-- `(∑ aⱼpⱼ)(∑ bₖqₖ) = ∑ⱼₖ aⱼbₖ pⱼqₖ` when the `pⱼ` commute with the `bₖ`. -/
private theorem sum_mul_sum_of_commute {ι : Type*} [Fintype ι] (a b p q : ι → R)
    (hbp : ∀ j k, p j * b k = b k * p j) :
    (∑ j, a j * p j) * (∑ k, b k * q k) = ∑ j, ∑ k, a j * b k * (p j * q k) := by
  rw [sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← mul_assoc (p j), hbp]
  simp only [mul_assoc]

theorem self_add_self_eq_zero {x : R} (h : x + x = 0) : x = 0 := by
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- **`z² = 0`**. -/
theorem hz_mul_hz : S.hz * S.hz = 0 := by
  refine self_add_self_eq_zero ?_
  rw [hz, sum_mul_sum_anticomm _ _ _ _ (fun j k => (S.witt_commute_zCoord k j).symm)
    (fun j k => (S.witt_commute_zCoord j k).symm) S.zCoord_comm]
  simp [S.witt_anticomm]

/-- **`(z†)² = 0`**. -/
theorem hzDagger_mul_hzDagger : S.hzDagger * S.hzDagger = 0 := by
  refine self_add_self_eq_zero ?_
  rw [hzDagger, sum_mul_sum_anticomm _ _ _ _ (fun j k => (S.wittDagger_commute_zcCoord k j).symm)
    (fun j k => (S.wittDagger_commute_zcCoord j k).symm) S.zcCoord_comm]
  simp [S.wittDagger_anticomm]

/-- **`∂_z² = 0`**. -/
theorem hDirac_mul_hDirac : S.hDirac * S.hDirac = 0 := by
  refine self_add_self_eq_zero ?_
  rw [hDirac, sum_mul_sum_anticomm _ _ _ _ (fun j k => (S.wittDagger_commute_dz k j).symm)
    (fun j k => (S.wittDagger_commute_dz j k).symm) S.dz_comm]
  simp [S.wittDagger_anticomm]

/-- **`(∂_z†)² = 0`**. -/
theorem hDiracDagger_mul_hDiracDagger : S.hDiracDagger * S.hDiracDagger = 0 := by
  refine self_add_self_eq_zero ?_
  rw [hDiracDagger, sum_mul_sum_anticomm _ _ _ _ (fun j k => (S.witt_commute_dzc k j).symm)
    (fun j k => (S.witt_commute_dzc j k).symm) S.dzc_comm]
  simp [S.witt_anticomm]

/-- **`z z† + z† z = |z|²`**. -/
theorem hz_mul_hzDagger_add : S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq := by
  rw [hz, hzDagger, sum_mul_sum_anticomm _ _ _ _ (fun j k => (S.wittDagger_commute_zCoord k j).symm)
    (fun j k => (S.witt_commute_zcCoord j k).symm) S.zCoord_mul_zcCoord, hNormSq]
  simp [S.witt_mul_wittDagger_add]

/-- **`z† ∂_z + ∂_z z† = 0`** [BDeSS08b, (3.5)]. -/
theorem hzDagger_mul_hDirac_add : S.hzDagger * S.hDirac + S.hDirac * S.hzDagger = 0 := by
  rw [hDirac, hzDagger, add_comm, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.wittDagger_commute_dz k j).symm)
    (fun j k => (S.wittDagger_commute_zcCoord j k).symm)
    S.dz_mul_zcCoord]
  simp [S.wittDagger_anticomm]

/-- **`z ∂_z† + ∂_z† z = 0`** [BDeSS08b, (3.6)]. -/
theorem hz_mul_hDiracDagger_add : S.hz * S.hDiracDagger + S.hDiracDagger * S.hz = 0 := by
  rw [hDiracDagger, hz, add_comm, sum_mul_sum_anticomm _ _ _ _
    (fun j k => (S.witt_commute_dzc k j).symm) (fun j k => (S.witt_commute_zCoord j k).symm)
    S.dzc_mul_zCoord]
  simp [S.witt_anticomm]

/-- **`Δ = 4(∂_z ∂_z† + ∂_z† ∂_z)`**. -/
theorem laplacian_eq :
    S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) := by
  rw [hDirac, hDiracDagger, sum_mul_sum_anticomm _ _ _ _ (fun j k => (S.witt_commute_dz k j).symm)
    (fun j k => (S.wittDagger_commute_dzc j k).symm) S.dz_mul_dzc]
  have h : ∀ j k, (S.wittDagger j * S.witt k + S.witt k * S.wittDagger j) * (S.dz j * S.dzc k) =
      if j = k then S.dz j * S.dzc j else 0 := by
    intro j k
    rw [add_comm, S.witt_mul_wittDagger_add k j]
    split_ifs with h1 h2 h2
    · subst h1; rw [one_mul]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [zero_mul]
  simp_rw [h, sum_ite_eq, mem_univ, ite_true, smul_sum, WeylSystem.laplacian, Fin.sum_univ_add,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [dz, dzc, mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, S.D_comm (Fin.natAdd n j) (Fin.castAdd n j)]
  herm_scalars

/-- `∂_z z = ∑ⱼₖ 𝔣ₖ†𝔣ⱼ zⱼ ∂_{zₖ} + β`. -/
private theorem hDirac_mul_hz :
    S.hDirac * S.hz =
      ∑ j, ∑ k, S.wittDagger k * S.witt j * (S.zCoord j * S.dz k) + S.spinEuler := by
  rw [hDirac, hz, sum_mul_sum_of_commute _ _ _ _ (fun k j => (S.witt_commute_dz j k).symm),
    sum_comm, spinEuler, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [S.dz_mul_zCoord, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true]

/-- `z ∂_z = ∑ⱼₖ 𝔣ⱼ𝔣ₖ† zⱼ ∂_{zₖ}`. -/
private theorem hz_mul_hDirac :
    S.hz * S.hDirac = ∑ j, ∑ k, S.witt j * S.wittDagger k * (S.zCoord j * S.dz k) :=
  sum_mul_sum_of_commute _ _ _ _ fun j k => (S.wittDagger_commute_zCoord k j).symm

/-- **`z ∂_z + ∂_z z = β + E_z`** [BDeSS08b, (3.1)]. -/
theorem hz_mul_hDirac_add : S.hz * S.hDirac + S.hDirac * S.hz = S.spinEuler + S.hEuler := by
  rw [hz_mul_hDirac, hDirac_mul_hz, ← add_assoc, ← sum_add_distrib, add_comm]
  congr 1
  rw [hEuler]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  simp_rw [← add_mul, S.witt_mul_wittDagger_add, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]

/-- **`2 z ∂_z = E_z + Γ_z`**. -/
theorem two_hz_mul_hDirac : (2 : ℂ) • (S.hz * S.hDirac) = S.hEuler + S.hGamma := by
  rw [hz_mul_hDirac, hEuler, hGamma, smul_sum]
  have : ∀ j, S.zCoord j * S.dz j =
      ∑ k, (if j = k then (1 : R) else 0) * (S.zCoord j * S.dz k) := by
    intro j
    simp_rw [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp_rw [this, ← sum_add_distrib, smul_sum, ← S.witt_mul_wittDagger_add, ← add_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [two_smul, ← add_mul]
  congr 1
  abel

/-- **`z ∂_z − ∂_z z = −β + Γ_z`** [BDeSS08b, (3.2)]. -/
theorem hz_mul_hDirac_sub : S.hz * S.hDirac - S.hDirac * S.hz = -S.spinEuler + S.hGamma := by
  have h1 := S.hz_mul_hDirac_add
  have h2 := S.two_hz_mul_hDirac
  rw [two_smul] at h2
  have : S.hDirac * S.hz = S.spinEuler + S.hEuler - S.hz * S.hDirac := by rw [← h1]; abel
  rw [this]
  have h3 : S.hGamma = S.hz * S.hDirac + S.hz * S.hDirac - S.hEuler := by rw [h2]; abel
  rw [h3]
  abel

/-- `∑ⱼ 𝔣ⱼ𝔣ⱼ† = n − β`. -/
private theorem sum_witt_mul_wittDagger : ∑ j, S.witt j * S.wittDagger j = (n : R) - S.spinEuler := by
  calc ∑ j, S.witt j * S.wittDagger j = ∑ j, ((1 : R) - S.wittDagger j * S.witt j) :=
        sum_congr rfl fun j _ => by
          have h := S.witt_mul_wittDagger_add j j
          simp only [↓reduceIte] at h
          rw [← h]; abel
    _ = (n : R) - S.spinEuler := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_one, spinEuler]

/-- `∂_z† z† = ∑ⱼₖ 𝔣ₖ𝔣ⱼ† z̄ⱼ ∂_{z̄ₖ} + n − β`. -/
private theorem hDiracDagger_mul_hzDagger :
    S.hDiracDagger * S.hzDagger =
      ∑ j, ∑ k, S.witt k * S.wittDagger j * (S.zcCoord j * S.dzc k) + ((n : R) - S.spinEuler) := by
  rw [hDiracDagger, hzDagger,
    sum_mul_sum_of_commute _ _ _ _ (fun k j => (S.wittDagger_commute_dzc j k).symm), sum_comm,
    ← sum_witt_mul_wittDagger, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [S.dzc_mul_zcCoord, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true]

/-- `z† ∂_z† = ∑ⱼₖ 𝔣ⱼ†𝔣ₖ z̄ⱼ ∂_{z̄ₖ}`. -/
private theorem hzDagger_mul_hDiracDagger :
    S.hzDagger * S.hDiracDagger =
      ∑ j, ∑ k, S.wittDagger j * S.witt k * (S.zcCoord j * S.dzc k) :=
  sum_mul_sum_of_commute _ _ _ _ fun j k => (S.witt_commute_zcCoord k j).symm

/-- **`z† ∂_z† + ∂_z† z† = (n − β) + E_{z†}`** [BDeSS08b, (3.3)]. -/
theorem hzDagger_mul_hDiracDagger_add :
    S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger =
      ((n : R) - S.spinEuler) + S.hEulerDagger := by
  rw [hzDagger_mul_hDiracDagger, hDiracDagger_mul_hzDagger, ← add_assoc, ← sum_add_distrib,
    add_comm]
  congr 1
  rw [hEulerDagger]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  simp_rw [← add_mul, add_comm (S.wittDagger j * _), S.witt_mul_wittDagger_add, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- **`2 z† ∂_z† = E_{z†} + Γ_{z†}`**. -/
theorem two_hzDagger_mul_hDiracDagger :
    (2 : ℂ) • (S.hzDagger * S.hDiracDagger) = S.hEulerDagger + S.hGammaDagger := by
  rw [hzDagger_mul_hDiracDagger, hEulerDagger, hGammaDagger, smul_sum]
  have : ∀ j, S.zcCoord j * S.dzc j =
      ∑ k, (if k = j then (1 : R) else 0) * (S.zcCoord j * S.dzc k) := by
    intro j
    simp_rw [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  simp_rw [this, ← sum_add_distrib, smul_sum, ← S.witt_mul_wittDagger_add, ← add_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [two_smul, ← add_mul]
  congr 1
  abel

/-- **`z† ∂_z† − ∂_z† z† = −(n − β) + Γ_{z†}`** [BDeSS08b, (3.4)]. -/
theorem hzDagger_mul_hDiracDagger_sub :
    S.hzDagger * S.hDiracDagger - S.hDiracDagger * S.hzDagger =
      -((n : R) - S.spinEuler) + S.hGammaDagger := by
  have h1 := S.hzDagger_mul_hDiracDagger_add
  have h2 := S.two_hzDagger_mul_hDiracDagger
  rw [two_smul] at h2
  have : S.hDiracDagger * S.hzDagger =
      ((n : R) - S.spinEuler) + S.hEulerDagger - S.hzDagger * S.hDiracDagger := by
    rw [← h1]; abel
  rw [this]
  have h3 : S.hGammaDagger = S.hzDagger * S.hDiracDagger + S.hzDagger * S.hDiracDagger -
      S.hEulerDagger := by rw [h2]; abel
  rw [h3]
  abel

end Hermitean

end DiracWeylSystem

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.Calculus
public import ClassicalAnalysis.DiracWeyl.HermitianDiracWeyl
public import ClassicalAnalysis.Algebra.GrassmannClifford
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Complex differential forms and the Hermitean Dirac operators

[BDeSLS13, §4, pp. 9–14]. On `ℂⁿ ≅ ℝ^{2n}`, `zⱼ = xⱼ + iyⱼ` (the real coordinates `xⱼ`, `yⱼ` being
`Fin.castAdd n j`, `Fin.natAdd n j`), the complex differential forms are the forms of the calculus
`FormCalculus` of `ClassicalAnalysis/Forms/Calculus.lean` on `ℝ^{2n}` with complex coefficients: in
a ring `R` with `Algebra ℂ R` and the relations of `∂ᵢ`, `xᵢ`, `dxⁱ ∧`, `∂_{xᵢ}⌋`,

* `dzⱼ ∧ = dxⱼ ∧ + i dyⱼ ∧`, `dz̄ⱼ ∧ = dxⱼ ∧ − i dyⱼ ∧` (`dzW`, `dzcW`), the contractions
  `∂_{zⱼ}⌋ = ½(∂_{xⱼ}⌋ − i ∂_{yⱼ}⌋)`, `∂_{z̄ⱼ}⌋ = ½(∂_{xⱼ}⌋ + i ∂_{yⱼ}⌋)` (`czC`, `czcC`), with
  `∂_{zⱼ}⌋ dzₖ = δⱼₖ`, `∂_{zⱼ}⌋ dz̄ₖ = 0` and all four families anticommuting otherwise
  (`czC_dzW`, `czC_dzcW`, …), and `∂_{zⱼ} = ½(∂_{xⱼ} − i∂_{yⱼ})`, `∂_{z̄ⱼ} = ½(∂_{xⱼ} + i∂_{yⱼ})`
  (`Dz`, `Dzc`);
* `∂ = ∑ ∂_{zⱼ} dzⱼ ∧`, `∂̄ = ∑ ∂_{z̄ⱼ} dz̄ⱼ ∧`, `∂* = ∑ ∂_{z̄ⱼ} (−2∂_{zⱼ}⌋)`,
  `∂̄* = ∑ ∂_{zⱼ} (−2∂_{z̄ⱼ}⌋)` (`del`, `delBar`, `delStar`, `delBarStar`), with
  `∂ + ∂̄ = d` and `∂* + ∂̄* = d*` (`del_add_delBar`, `delStar_add_delBarStar`);
* **the Kähler identities** [BDeSLS13, Property 1, p. 10]: `∂² = ∂̄² = ∂*² = ∂̄*² = 0`,
  `∂∂̄* + ∂̄*∂ = 0 = ∂*∂̄ + ∂̄∂*`, `∂∂̄ + ∂̄∂ = 0 = ∂*∂̄* + ∂̄*∂*`,
  `∂∂* + ∂*∂ = −½Δ = ∂̄∂̄* + ∂̄*∂̄` (`del_mul_del`, …, `del_mul_delStar_add`,
  `delBar_mul_delBarStar_add`), each an anticommutator `∑ⱼₖ {aⱼ, bₖ} pⱼ qₖ` of the relations above.

## The models and the dictionary of pp. 12–14

For a `ℂ`-module `N` of coefficients with a Weyl system on `ℝ^{2n}` (the smooth functions, the
polynomials), with `⋀ = ExteriorAlgebra ℂ`:

* `extFormCalculus` — the forms `N ⊗ ⋀ℂᵐ`, `dxⁱ ∧` the left multiplication by `ι eᵢ`, `∂_{xᵢ}⌋`
  the contraction `contractLeft` by the `i`-th coordinate, `∂ᵢ`, `xᵢ` acting on `N`;
* `fockDiracWeyl` — the spinor-valued functions `N ⊗ ⋀ℂⁿ`, the spinor space `𝕊ₙ = ⋀†(𝔣₁†, …, 𝔣ₙ†) I`
  in its Fock realization: `𝔣ⱼ† ↦ wⱼ ∧`, `𝔣ⱼ ↦ wⱼ*⌋`, `I ↦ 1`, the generators
  `eⱼ = 𝔣ⱼ − 𝔣ⱼ†`, `e_{n+j} = i(𝔣ⱼ + 𝔣ⱼ†)` (`GrassmannDualPair.eCov`, `eCovI`); its Witt basis is
  the annihilations and the creations (`fockDiracWeyl_witt`, `fockDiracWeyl_wittDagger`);
* `formsOfSpinors` — `F ↦ F̃`, the identification of [BDeSLS13, p. 12] of `𝕊ₙ^{(r)}`-valued
  functions `φ 𝔣_{i₁}† ⋯ 𝔣_{iᵣ}† I` with the `(r, 0)`-forms `φ (−½dz_{i₁}) ∧ ⋯ ∧ (−½dz_{iᵣ})`
  (`formsOfSpinors_tmul_ι`), the algebra map of `wⱼ ↦ −½dzⱼ`; it is injective
  (`formsOfSpinors_injective`, "`F = 0` iff `F̃ = 0`"), and
  `(∂_z F)~ = −½ ∂F̃`, `(∂_z† F)~ = ∂*F̃` (`formsOfSpinors_hDirac`,
  `formsOfSpinors_hDiracDagger`).

The printed `(∂_z F)~ = (−2)∂F̃` fails (`not_forall_formsOfSpinors_hDirac_printed`): the paper's own
lines before it give `∂F̃ = ∑ ∂_{zⱼ}φ (−2) ω̃ⱼ^{(r+1)} = (−2)(∂_z F)~`, so the factor is the
inverse.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace FormCalculus

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (T : FormCalculus R (n + n))

/-! ## Complex combinations of the wedges, the contractions and the derivatives -/

/-- `∑ᵢ uᵢ dxⁱ ∧` for complex `u`. -/
def wedgeVec (u : Fin (n + n) → ℂ) : R := ∑ i, u i • T.W i

/-- `∑ᵢ uᵢ ∂_{xᵢ}⌋` for complex `u`. -/
def contractVec (u : Fin (n + n) → ℂ) : R := ∑ i, u i • T.C i

/-- `∑ᵢ uᵢ ∂ᵢ` for complex `u`. -/
def derivVec (u : Fin (n + n) → ℂ) : R := ∑ i, u i • T.D i

omit [Algebra ℂ R] in
theorem W_mul_W_add (i j : Fin (n + n)) : T.W i * T.W j + T.W j * T.W i = 0 := by
  by_cases h : i = j
  · subst h; rw [T.W_sq, add_zero]
  · rw [T.W_anticomm i j h, neg_add_cancel]

omit [Algebra ℂ R] in
theorem C_mul_C_add (i j : Fin (n + n)) : T.C i * T.C j + T.C j * T.C i = 0 := by
  by_cases h : i = j
  · subst h; rw [T.C_sq, add_zero]
  · rw [T.C_anticomm i j h, neg_add_cancel]

theorem wedgeVec_anticomm (u v : Fin (n + n) → ℂ) :
    T.wedgeVec u * T.wedgeVec v + T.wedgeVec v * T.wedgeVec u = 0 := by
  rw [wedgeVec, wedgeVec, sum_smul_mul_sum_smul_anticomm]
  simp [W_mul_W_add]

theorem contractVec_anticomm (u v : Fin (n + n) → ℂ) :
    T.contractVec u * T.contractVec v + T.contractVec v * T.contractVec u = 0 := by
  rw [contractVec, contractVec, sum_smul_mul_sum_smul_anticomm]
  simp [C_mul_C_add]

/-- `{∑ uᵢ ∂_{xᵢ}⌋, ∑ vᵢ dxⁱ ∧} = ∑ uᵢ vᵢ`. -/
private theorem contractVec_wedgeVec (u v : Fin (n + n) → ℂ) :
    T.contractVec u * T.wedgeVec v + T.wedgeVec v * T.contractVec u =
      algebraMap ℂ R (∑ i, u i * v i) := by
  rw [contractVec, wedgeVec, sum_smul_mul_sum_smul_anticomm]
  simp only [T.C_W, smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true, map_sum,
    Algebra.algebraMap_eq_smul_one]

theorem wedgeVec_commute_derivVec (u v : Fin (n + n) → ℂ) :
    T.wedgeVec u * T.derivVec v = T.derivVec v * T.wedgeVec u := by
  simp only [wedgeVec, derivVec, sum_mul, mul_sum, smul_mul_smul_comm, T.W_D]
  rw [sum_comm]
  simp only [mul_comm (u _)]

theorem contractVec_commute_derivVec (u v : Fin (n + n) → ℂ) :
    T.contractVec u * T.derivVec v = T.derivVec v * T.contractVec u := by
  simp only [contractVec, derivVec, sum_mul, mul_sum, smul_mul_smul_comm, T.C_D]
  rw [sum_comm]
  simp only [mul_comm (u _)]

private theorem derivVec_comm (u v : Fin (n + n) → ℂ) :
    T.derivVec u * T.derivVec v = T.derivVec v * T.derivVec u := by
  simp only [derivVec, sum_mul, mul_sum, smul_mul_smul_comm]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [mul_comm (v k), T.D_comm]

/-! ## `dzⱼ ∧`, `dz̄ⱼ ∧`, `∂_{zⱼ}⌋`, `∂_{z̄ⱼ}⌋`, `∂_{zⱼ}`, `∂_{z̄ⱼ}` -/

/-- The coefficients of `dzⱼ = dxⱼ + i dyⱼ`. -/
def dzCoeff (j : Fin n) : Fin (n + n) → ℂ := Fin.append (Pi.single j 1) (Pi.single j Complex.I)

/-- The coefficients of `dz̄ⱼ = dxⱼ − i dyⱼ`. -/
def dzcCoeff (j : Fin n) : Fin (n + n) → ℂ := Fin.append (Pi.single j 1) (Pi.single j (-Complex.I))

/-- The coefficients of `∂_{zⱼ} = ½(∂_{xⱼ} − i ∂_{yⱼ})`. -/
def pzCoeff (j : Fin n) : Fin (n + n) → ℂ :=
  Fin.append (Pi.single j (1 / 2)) (Pi.single j (-(Complex.I / 2)))

/-- The coefficients of `∂_{z̄ⱼ} = ½(∂_{xⱼ} + i ∂_{yⱼ})`. -/
def pzcCoeff (j : Fin n) : Fin (n + n) → ℂ :=
  Fin.append (Pi.single j (1 / 2)) (Pi.single j (Complex.I / 2))

/-- **`dzⱼ ∧ = dxⱼ ∧ + i dyⱼ ∧`**. -/
def dzW (j : Fin n) : R := T.wedgeVec (dzCoeff j)

/-- **`dz̄ⱼ ∧ = dxⱼ ∧ − i dyⱼ ∧`**. -/
def dzcW (j : Fin n) : R := T.wedgeVec (dzcCoeff j)

/-- **The contraction `∂_{zⱼ}⌋ = ½(∂_{xⱼ}⌋ − i ∂_{yⱼ}⌋)`**, the dual of `dzⱼ`. -/
def czC (j : Fin n) : R := T.contractVec (pzCoeff j)

/-- **The contraction `∂_{z̄ⱼ}⌋ = ½(∂_{xⱼ}⌋ + i ∂_{yⱼ}⌋)`**, the dual of `dz̄ⱼ`. -/
def czcC (j : Fin n) : R := T.contractVec (pzcCoeff j)

/-- **`∂_{zⱼ} = ½(∂_{xⱼ} − i ∂_{yⱼ})`**. -/
def Dz (j : Fin n) : R := T.derivVec (pzCoeff j)

/-- **`∂_{z̄ⱼ} = ½(∂_{xⱼ} + i ∂_{yⱼ})`**. -/
def Dzc (j : Fin n) : R := T.derivVec (pzcCoeff j)

private theorem wedgeVec_append (u u' : Fin n → ℂ) :
    T.wedgeVec (Fin.append u u') =
      ∑ j, u j • T.W (Fin.castAdd n j) + ∑ j, u' j • T.W (Fin.natAdd n j) := by
  rw [wedgeVec, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem contractVec_append (u u' : Fin n → ℂ) :
    T.contractVec (Fin.append u u') =
      ∑ j, u j • T.C (Fin.castAdd n j) + ∑ j, u' j • T.C (Fin.natAdd n j) := by
  rw [contractVec, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem derivVec_append (u u' : Fin n → ℂ) :
    T.derivVec (Fin.append u u') =
      ∑ j, u j • T.D (Fin.castAdd n j) + ∑ j, u' j • T.D (Fin.natAdd n j) := by
  rw [derivVec, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem dzW_eq (j : Fin n) :
    T.dzW j = T.W (Fin.castAdd n j) + Complex.I • T.W (Fin.natAdd n j) := by
  rw [dzW, dzCoeff, wedgeVec_append]
  simp only [Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, one_smul]

theorem dzcW_eq (j : Fin n) :
    T.dzcW j = T.W (Fin.castAdd n j) - Complex.I • T.W (Fin.natAdd n j) := by
  rw [dzcW, dzcCoeff, wedgeVec_append]
  simp only [Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, one_smul,
    neg_smul, sub_eq_add_neg]

theorem czC_eq (j : Fin n) :
    T.czC j = (1 / 2 : ℂ) • (T.C (Fin.castAdd n j) - Complex.I • T.C (Fin.natAdd n j)) := by
  rw [czC, pzCoeff, contractVec_append]
  simp only [Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  module

theorem czcC_eq (j : Fin n) :
    T.czcC j = (1 / 2 : ℂ) • (T.C (Fin.castAdd n j) + Complex.I • T.C (Fin.natAdd n j)) := by
  rw [czcC, pzcCoeff, contractVec_append]
  simp only [Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  module

theorem Dz_eq (j : Fin n) :
    T.Dz j = (1 / 2 : ℂ) • (T.D (Fin.castAdd n j) - Complex.I • T.D (Fin.natAdd n j)) := by
  rw [Dz, pzCoeff, derivVec_append]
  simp only [Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  module

theorem Dzc_eq (j : Fin n) :
    T.Dzc j = (1 / 2 : ℂ) • (T.D (Fin.castAdd n j) + Complex.I • T.D (Fin.natAdd n j)) := by
  rw [Dzc, pzcCoeff, derivVec_append]
  simp only [Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  module

/-- The pairing `∑ᵢ uᵢ vᵢ` of two coefficient vectors supported at `j` and at `k`. -/
private theorem sum_append_single (j k : Fin n) (a b c d : ℂ) :
    ∑ i, Fin.append (Pi.single j a) (Pi.single j b) i *
        Fin.append (Pi.single (M := fun _ => ℂ) k c) (Pi.single k d) i =
      if j = k then a * c + b * d else 0 := by
  rw [CliffordGens.sum_append_mul_append, CliffordGens.sum_single_mul_single,
    CliffordGens.sum_single_mul_single]
  split_ifs <;> simp

/-- **`∂_{zⱼ}⌋ dzₖ + dzₖ ∂_{zⱼ}⌋ = δⱼₖ`**. -/
theorem czC_dzW (j k : Fin n) :
    T.czC j * T.dzW k + T.dzW k * T.czC j = if j = k then 1 else 0 := by
  rw [czC, dzW, contractVec_wedgeVec, pzCoeff, dzCoeff, sum_append_single]
  split_ifs
  · rw [show (1 / 2 : ℂ) * 1 + -(Complex.I / 2) * Complex.I = 1 by
      field_simp; rw [Complex.I_sq]; ring, map_one]
  · rw [map_zero]

/-- **`∂_{z̄ⱼ}⌋ dz̄ₖ + dz̄ₖ ∂_{z̄ⱼ}⌋ = δⱼₖ`**. -/
theorem czcC_dzcW (j k : Fin n) :
    T.czcC j * T.dzcW k + T.dzcW k * T.czcC j = if j = k then 1 else 0 := by
  rw [czcC, dzcW, contractVec_wedgeVec, pzcCoeff, dzcCoeff, sum_append_single]
  split_ifs
  · rw [show (1 / 2 : ℂ) * 1 + Complex.I / 2 * -Complex.I = 1 by
      field_simp; rw [Complex.I_sq]; ring, map_one]
  · rw [map_zero]

/-- **`∂_{zⱼ}⌋ dz̄ₖ + dz̄ₖ ∂_{zⱼ}⌋ = 0`**. -/
theorem czC_dzcW (j k : Fin n) : T.czC j * T.dzcW k + T.dzcW k * T.czC j = 0 := by
  rw [czC, dzcW, contractVec_wedgeVec, pzCoeff, dzcCoeff, sum_append_single]
  split_ifs
  · rw [show (1 / 2 : ℂ) * 1 + -(Complex.I / 2) * -Complex.I = 0 by
      field_simp; rw [Complex.I_sq]; ring, map_zero]
  · rw [map_zero]

/-- **`∂_{z̄ⱼ}⌋ dzₖ + dzₖ ∂_{z̄ⱼ}⌋ = 0`**. -/
theorem czcC_dzW (j k : Fin n) : T.czcC j * T.dzW k + T.dzW k * T.czcC j = 0 := by
  rw [czcC, dzW, contractVec_wedgeVec, pzcCoeff, dzCoeff, sum_append_single]
  split_ifs
  · rw [show (1 / 2 : ℂ) * 1 + Complex.I / 2 * Complex.I = 0 by
      field_simp; rw [Complex.I_sq]; ring, map_zero]
  · rw [map_zero]

/-- `∑ⱼ ∂_{zⱼ}∂_{z̄ⱼ} = ¼Δ`. -/
theorem sum_Dz_mul_Dzc : ∑ j, T.Dz j * T.Dzc j = (1 / 4 : ℂ) • T.laplacian := by
  rw [WeylSystem.laplacian, Fin.sum_univ_add, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Dz_eq, Dzc_eq]
  simp only [smul_sub, smul_add, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, T.D_comm (Fin.natAdd n j) (Fin.castAdd n j), smul_smul]
  match_scalars <;> norm_num [Complex.ext_iff]

/-- `∑ⱼ ∂_{z̄ⱼ}∂_{zⱼ} = ¼Δ`. -/
private theorem sum_Dzc_mul_Dz : ∑ j, T.Dzc j * T.Dz j = (1 / 4 : ℂ) • T.laplacian := by
  rw [← T.sum_Dz_mul_Dzc]
  exact sum_congr rfl fun j _ => T.derivVec_comm _ _

/-! ## `∂`, `∂̄`, `∂*`, `∂̄*` -/

/-- **`∂ = ∑ ∂_{zⱼ} dzⱼ ∧`**. -/
def del : R := ∑ j, T.dzW j * T.Dz j

/-- **`∂̄ = ∑ ∂_{z̄ⱼ} dz̄ⱼ ∧`**. -/
def delBar : R := ∑ j, T.dzcW j * T.Dzc j

/-- **`∂* = ∑ ∂_{z̄ⱼ} (−2 ∂_{zⱼ}⌋)`**. -/
def delStar : R := ∑ j, ((-2 : ℂ) • T.czC j) * T.Dzc j

/-- **`∂̄* = ∑ ∂_{zⱼ} (−2 ∂_{z̄ⱼ}⌋)`**. -/
def delBarStar : R := ∑ j, ((-2 : ℂ) • T.czcC j) * T.Dz j

/-- The anticommutator of two of `∂`, `∂̄`, `∂*`, `∂̄*`: `∑ⱼₖ {aⱼ, bₖ} pⱼ qₖ`. -/
private theorem anticomm_sum (a b p q : Fin n → R)
    (ha : ∀ j, ∃ u, a j = T.wedgeVec u ∨ a j = T.contractVec u)
    (hb : ∀ k, ∃ v, b k = T.wedgeVec v ∨ b k = T.contractVec v)
    (hp : ∀ j, ∃ u, p j = T.derivVec u) (hq : ∀ k, ∃ v, q k = T.derivVec v) :
    (∑ j, a j * p j) * (∑ k, b k * q k) + (∑ k, b k * q k) * (∑ j, a j * p j) =
      ∑ j, ∑ k, (a j * b k + b k * a j) * (p j * q k) := by
  refine DiracWeylSystem.sum_mul_sum_anticomm _ _ _ _ (fun j k => ?_) (fun j k => ?_)
    fun j k => ?_
  · obtain ⟨u, hu⟩ := hp j
    obtain ⟨v, h | h⟩ := hb k <;> rw [h, hu]
    · exact (T.wedgeVec_commute_derivVec _ _).symm
    · exact (T.contractVec_commute_derivVec _ _).symm
  · obtain ⟨v, hv⟩ := hq k
    obtain ⟨u, h | h⟩ := ha j <;> rw [h, hv]
    · exact (T.wedgeVec_commute_derivVec _ _).symm
    · exact (T.contractVec_commute_derivVec _ _).symm
  · obtain ⟨u, hu⟩ := hp j
    obtain ⟨v, hv⟩ := hq k
    rw [hu, hv, T.derivVec_comm]

theorem smul_contractVec (c : ℂ) (u : Fin (n + n) → ℂ) :
    c • T.contractVec u = T.contractVec (c • u) := by
  simp only [contractVec, smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

private theorem del_anticomm_self : T.del * T.del + T.del * T.del = 0 := by
  rw [del, T.anticomm_sum T.dzW T.dzW T.Dz T.Dz
    (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  simp [dzW, wedgeVec_anticomm]

/-- **[BDeSLS13, Property 1 (i)]**: `∂² = 0`. -/
theorem del_mul_del : T.del * T.del = 0 :=
  DiracWeylSystem.self_add_self_eq_zero T.del_anticomm_self

/-- **[BDeSLS13, Property 1 (i)]**: `∂̄² = 0`. -/
theorem delBar_mul_delBar : T.delBar * T.delBar = 0 := by
  refine DiracWeylSystem.self_add_self_eq_zero ?_
  rw [delBar, T.anticomm_sum T.dzcW T.dzcW T.Dzc T.Dzc
    (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  simp [dzcW, wedgeVec_anticomm]

/-- **[BDeSLS13, Property 1 (i)]**: `∂*² = 0`. -/
theorem delStar_mul_delStar : T.delStar * T.delStar = 0 := by
  refine DiracWeylSystem.self_add_self_eq_zero ?_
  rw [delStar, T.anticomm_sum (fun j => (-2 : ℂ) • T.czC j) (fun j => (-2 : ℂ) • T.czC j) T.Dzc T.Dzc
    (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  simp [czC, T.smul_contractVec, contractVec_anticomm]

/-- **[BDeSLS13, Property 1 (i)]**: `∂̄*² = 0`. -/
theorem delBarStar_mul_delBarStar : T.delBarStar * T.delBarStar = 0 := by
  refine DiracWeylSystem.self_add_self_eq_zero ?_
  rw [delBarStar, T.anticomm_sum (fun j => (-2 : ℂ) • T.czcC j) (fun j => (-2 : ℂ) • T.czcC j) T.Dz T.Dz
    (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  simp [czcC, T.smul_contractVec, contractVec_anticomm]

/-- **[BDeSLS13, Property 1 (ii)]**: `∂∂̄* + ∂̄*∂ = 0`. -/
theorem del_mul_delBarStar_add : T.del * T.delBarStar + T.delBarStar * T.del = 0 := by
  rw [del, delBarStar, T.anticomm_sum T.dzW (fun j => (-2 : ℂ) • T.czcC j) T.Dz T.Dz
    (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, add_comm, T.czcC_dzW, smul_zero, zero_mul]

/-- **[BDeSLS13, Property 1 (ii)]**: `∂*∂̄ + ∂̄∂* = 0`. -/
theorem delStar_mul_delBar_add : T.delStar * T.delBar + T.delBar * T.delStar = 0 := by
  rw [delStar, delBar, T.anticomm_sum (fun j => (-2 : ℂ) • T.czC j) T.dzcW T.Dzc T.Dzc
    (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, T.czC_dzcW, smul_zero, zero_mul]

/-- **[BDeSLS13, Property 1 (iii)]**: `∂∂̄ + ∂̄∂ = 0`. -/
theorem del_mul_delBar_add : T.del * T.delBar + T.delBar * T.del = 0 := by
  rw [del, delBar, T.anticomm_sum T.dzW T.dzcW T.Dz T.Dzc
    (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  simp [dzW, dzcW, wedgeVec_anticomm]

/-- **[BDeSLS13, Property 1 (iii)]**: `∂*∂̄* + ∂̄*∂* = 0`. -/
theorem delStar_mul_delBarStar_add :
    T.delStar * T.delBarStar + T.delBarStar * T.delStar = 0 := by
  rw [delStar, delBarStar, T.anticomm_sum (fun j => (-2 : ℂ) • T.czC j) (fun j => (-2 : ℂ) • T.czcC j) T.Dzc T.Dz
    (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  simp [czC, czcC, T.smul_contractVec, contractVec_anticomm]

/-- **[BDeSLS13, Property 1 (iv)]**: `∂∂* + ∂*∂ = −½Δ`. -/
theorem del_mul_delStar_add :
    T.del * T.delStar + T.delStar * T.del = (-(1 / 2) : ℂ) • T.laplacian := by
  rw [del, delStar, T.anticomm_sum T.dzW (fun j => (-2 : ℂ) • T.czC j) T.Dz T.Dzc
    (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  have h : ∀ j k : Fin n, (T.dzW j * ((-2 : ℂ) • T.czC k) + ((-2 : ℂ) • T.czC k) * T.dzW j) *
      (T.Dz j * T.Dzc k) = if j = k then (-2 : ℂ) • (T.Dz j * T.Dzc k) else 0 := fun j k => by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, add_comm, T.czC_dzW k j]
    split_ifs with h1 h2 h2
    · rw [smul_mul_assoc, one_mul]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [smul_zero, zero_mul]
  rw [sum_congr rfl fun j _ => sum_congr rfl fun k _ => h j k]
  simp only [sum_ite_eq, mem_univ, ite_true, ← smul_sum, T.sum_Dz_mul_Dzc, smul_smul]
  norm_num

/-- **[BDeSLS13, Property 1 (iv)]**: `∂̄∂̄* + ∂̄*∂̄ = −½Δ`. -/
theorem delBar_mul_delBarStar_add :
    T.delBar * T.delBarStar + T.delBarStar * T.delBar = (-(1 / 2) : ℂ) • T.laplacian := by
  rw [delBar, delBarStar, T.anticomm_sum T.dzcW (fun j => (-2 : ℂ) • T.czcC j) T.Dzc T.Dz
    (fun j => ⟨_, Or.inl rfl⟩) (fun j => ⟨_, Or.inr (T.smul_contractVec _ _)⟩) (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩)]
  have h : ∀ j k : Fin n, (T.dzcW j * ((-2 : ℂ) • T.czcC k) + ((-2 : ℂ) • T.czcC k) * T.dzcW j) *
      (T.Dzc j * T.Dz k) = if j = k then (-2 : ℂ) • (T.Dzc j * T.Dz k) else 0 := fun j k => by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, add_comm, T.czcC_dzcW k j]
    split_ifs with h1 h2 h2
    · rw [smul_mul_assoc, one_mul]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [smul_zero, zero_mul]
  rw [sum_congr rfl fun j _ => sum_congr rfl fun k _ => h j k]
  simp only [sum_ite_eq, mem_univ, ite_true, ← smul_sum, T.sum_Dzc_mul_Dz, smul_smul]
  norm_num

/-- **`∂ + ∂̄ = d`** [BDeSLS13, p. 14]. -/
theorem del_add_delBar : T.del + T.delBar = T.d := by
  rw [del, delBar, ← sum_add_distrib, FormCalculus.d, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [dzW_eq, dzcW_eq, Dz_eq, Dzc_eq]
  simp only [add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_sub, mul_add, smul_sub,
    smul_add, smul_smul]
  match_scalars <;> norm_num [Complex.ext_iff]

/-- **`∂* + ∂̄* = d*`** [BDeSLS13, p. 14], `d* = −∑ ∂_{xᵢ}⌋ ∂ᵢ`. -/
theorem delStar_add_delBarStar : T.delStar + T.delBarStar = T.dStar := by
  rw [delStar, delBarStar, ← sum_add_distrib, FormCalculus.dStar, Fin.sum_univ_add,
    ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [czC_eq, czcC_eq, Dz_eq, Dzc_eq]
  simp only [add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_sub, mul_add, smul_sub,
    smul_add, smul_smul]
  match_scalars <;> norm_num [Complex.ext_iff]

end FormCalculus

/-! ## The models -/

namespace WeylSystem

/-- The image of the Weyl relations under a ring homomorphism. -/
def mapHom {R R' : Type*} [Ring R] [Ring R'] {m : ℕ} (S : WeylSystem R m) (f : R →+* R') :
    WeylSystem R' m where
  D i := f (S.D i)
  X i := f (S.X i)
  D_comm i j := by rw [← map_mul, S.D_comm, map_mul]
  X_comm i j := by rw [← map_mul, S.X_comm, map_mul]
  D_X i j := by
    rw [← map_mul, S.D_X, map_add, map_mul]
    split_ifs <;> simp

end WeylSystem

section Exterior

open TensorProduct

variable {m : ℕ}

/-- The exterior multiplication `v ∧` on `⋀ℂᵐ`. -/
def extWedge (v : Fin m → ℂ) : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v)

/-- The contraction `d⌋` on `⋀ℂᵐ` by a linear form `d`. -/
def extContract (d : Module.Dual ℂ (Fin m → ℂ)) : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) d

theorem extWedge_anticomm (v w : Fin m → ℂ) :
    extWedge v * extWedge w + extWedge w * extWedge v = 0 := by
  refine LinearMap.ext fun ξ => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, extWedge, LinearMap.mulLeft_apply,
    LinearMap.zero_apply, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

theorem extContract_anticomm (d d' : Module.Dual ℂ (Fin m → ℂ)) :
    extContract d * extContract d' + extContract d' * extContract d = 0 := by
  refine LinearMap.ext fun ξ => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, extContract, LinearMap.zero_apply]
  rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]

/-- `d⌋(v ∧ ξ) + v ∧ (d⌋ξ) = d(v) ξ`. -/
theorem extContract_extWedge (d : Module.Dual ℂ (Fin m → ℂ)) (v : Fin m → ℂ) :
    extContract d * extWedge v + extWedge v * extContract d = algebraMap ℂ _ (d v) := by
  refine LinearMap.ext fun ξ => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, extContract, extWedge,
    LinearMap.mulLeft_apply, Module.algebraMap_end_apply]
  rw [show ExteriorAlgebra.ι ℂ v = CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin m → ℂ)) v from rfl,
    CliffordAlgebra.contractLeft_ι_mul, sub_add_cancel]

private theorem extWedge_sum (c : Fin m → ℂ) (v : Fin m → Fin m → ℂ) :
    ∑ i, c i • extWedge (v i) = extWedge (∑ i, c i • v i) := by
  refine LinearMap.ext fun ξ => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, extWedge, LinearMap.mulLeft_apply,
    map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]

private theorem extContract_sum (c : Fin m → ℂ) (d : Fin m → Module.Dual ℂ (Fin m → ℂ)) :
    ∑ i, c i • extContract (d i) = extContract (∑ i, c i • d i) := by
  simp only [extContract, map_sum, map_smul]

/-- **`d⌋` commutes with the map of exterior algebras**: `d⌋(⋀L ξ) = ⋀L ((d ∘ L)⌋ξ)`. -/
theorem contractLeft_exteriorMap {m' : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin m' → ℂ))
    (d : Module.Dual ℂ (Fin m' → ℂ)) (ξ : ExteriorAlgebra ℂ (Fin m → ℂ)) :
    extContract d (ExteriorAlgebra.map L ξ) = ExteriorAlgebra.map L (extContract (d ∘ₗ L) ξ) := by
  induction ξ using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [extContract, AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    have h1 : ExteriorAlgebra.map L (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin m → ℂ)) v * x) =
        CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin m' → ℂ)) (L v) * ExteriorAlgebra.map L x := by
      rw [map_mul]
      exact congrArg (· * _) (ExteriorAlgebra.map_apply_ι L v)
    simp only [extContract] at hx ⊢
    rw [h1, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, map_sub,
      map_smul, map_mul, hx, LinearMap.comp_apply,
      show ExteriorAlgebra.map L (CliffordAlgebra.ι 0 v) = CliffordAlgebra.ι 0 (L v) from
        ExteriorAlgebra.map_apply_ι L v]

/-- The forms with coefficients in `N`: `N ⊗ ⋀ℂᵐ`. -/
abbrev ExtForms (N : Type*) [AddCommGroup N] [Module ℂ N] (m : ℕ) :=
  N ⊗[ℂ] ExteriorAlgebra ℂ (Fin m → ℂ)

variable {N : Type*} [AddCommGroup N] [Module ℂ N]

/-- An operator on `⋀ℂᵐ` acting on `N ⊗ ⋀ℂᵐ`. -/
abbrev extL : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)) →ₐ[ℂ] Module.End ℂ (ExtForms N m) :=
  Module.End.lTensorAlgHom ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)) N

/-- An operator on `N` acting on `N ⊗ ⋀ℂᵐ`. -/
abbrev extR : Module.End ℂ N →ₐ[ℂ] Module.End ℂ (ExtForms N m) :=
  Module.End.rTensorAlgHom ℂ N (ExteriorAlgebra ℂ (Fin m → ℂ))

private theorem extL_apply (a : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ))) :
    (extL a : Module.End ℂ (ExtForms N m)) = LinearMap.lTensor N a := rfl

private theorem extR_apply (b : Module.End ℂ N) :
    (extR b : Module.End ℂ (ExtForms N m)) = LinearMap.rTensor _ b := rfl

theorem extL_mul_extR (a : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ))) (b : Module.End ℂ N) :
    extL a * extR b = extR b * (extL a : Module.End ℂ (ExtForms N m)) := by
  rw [extL_apply, extR_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- **The forms with coefficients in `N`** (`N ⊗ ⋀ℂᵐ`) for a Weyl system on `N`: `∂ᵢ`, `xᵢ` on the
coefficients, `dxⁱ ∧` the exterior multiplication by `eᵢ`, `∂_{xᵢ}⌋` the contraction by the `i`-th
coordinate. -/
def extFormCalculus (S : WeylSystem (Module.End ℂ N) m) :
    FormCalculus (Module.End ℂ (ExtForms N m)) m where
  toWeylSystem := S.mapHom (extR (m := m)).toRingHom
  W i := extL (extWedge (Pi.single i 1))
  C i := extL (extContract (LinearMap.proj i))
  W_sq i := by
    rw [← map_mul]
    have h := extWedge_anticomm (Pi.single (M := fun _ => ℂ) i 1) (Pi.single i 1)
    rw [← two_smul ℂ] at h
    rw [(smul_eq_zero.1 h).resolve_left two_ne_zero, map_zero]
  C_sq i := by
    rw [← map_mul]
    have h := extContract_anticomm (m := m) (LinearMap.proj i) (LinearMap.proj i)
    rw [← two_smul ℂ] at h
    rw [(smul_eq_zero.1 h).resolve_left two_ne_zero, map_zero]
  W_anticomm i j _ := by
    rw [← map_mul, ← map_mul, ← map_neg]
    congr 1
    rw [eq_neg_iff_add_eq_zero, extWedge_anticomm]
  C_anticomm i j _ := by
    rw [← map_mul, ← map_mul, ← map_neg]
    congr 1
    rw [eq_neg_iff_add_eq_zero, extContract_anticomm]
  C_W i j := by
    rw [← map_mul, ← map_mul, ← map_add, extContract_extWedge, LinearMap.proj_apply,
      Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  W_D i j := extL_mul_extR _ _
  W_X i j := extL_mul_extR _ _
  C_D i j := extL_mul_extR _ _
  C_X i j := extL_mul_extR _ _

private theorem extL_sum_wedge {m : ℕ} (u : Fin m → ℂ) :
    ∑ i, u i • (extL (extWedge (Pi.single i 1)) : Module.End ℂ (ExtForms N m)) =
      extL (extWedge u) := by
  simp only [← map_smul, ← map_sum, extWedge_sum]
  congr 2
  funext a
  simp [Pi.single_apply]

private theorem extFormCalculus_wedgeVec {n : ℕ} (S : WeylSystem (Module.End ℂ N) (n + n))
    (u : Fin (n + n) → ℂ) : (extFormCalculus S).wedgeVec u = extL (extWedge u) := by
  change ∑ i, u i • extL (extWedge (Pi.single i 1)) = _
  rw [← extL_sum_wedge]

private theorem extFormCalculus_contractVec {n : ℕ} (S : WeylSystem (Module.End ℂ N) (n + n))
    (u : Fin (n + n) → ℂ) :
    (extFormCalculus S).contractVec u = extL (extContract (∑ i, u i • LinearMap.proj i)) := by
  change ∑ i, u i • extL (extContract (LinearMap.proj i)) = _
  simp only [← map_smul, ← map_sum, extContract_sum]

end Exterior

/-! ## The spinor-valued functions: the Fock realization -/

section Fock

open TensorProduct

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {n : ℕ}

/-- The annihilations `wⱼ*⌋` and the creations `wⱼ ∧` on `⋀ℂⁿ`: Grassmann generators and their
duals. -/
def fockPair (n : ℕ) : GrassmannDualPair (Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ))) n where
  f j := extContract (LinearMap.proj j)
  fp j := extWedge (Pi.single j 1)
  f_anticomm j k := extContract_anticomm _ _
  fp_anticomm j k := extWedge_anticomm _ _
  duality j k := by
    rw [extContract_extWedge, LinearMap.proj_apply, Pi.single_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]

/-- The generators `eⱼ = 𝔣ⱼ − 𝔣ⱼ†`, `e_{n+j} = i(𝔣ⱼ + 𝔣ⱼ†)` on `⋀ℂⁿ`. -/
def fockSpinGen (n : ℕ) : Fin (n + n) → Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  Fin.addCases ((fockPair n).eCov 1) ((fockPair n).eCovI 1)

private theorem fockGen_sq_aux {A : Type*} [Ring A] [Algebra ℂ A] {x : A}
    (h : x * x + x * x = algebraMap ℂ A (-2 * ((1 : ℝ) : ℂ))) : x * x = -1 := by
  have h2 : (2 : ℂ) • (x * x) = (2 : ℂ) • (-1 : A) := by
    rw [two_smul, h, Complex.ofReal_one, mul_one, Algebra.algebraMap_eq_smul_one]
    module
  exact smul_right_injective _ two_ne_zero h2

theorem fockGen_sq (i : Fin (n + n)) : fockSpinGen n i * fockSpinGen n i = -1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [fockSpinGen, Fin.addCases_left]
    refine fockGen_sq_aux ?_
    rw [GrassmannDualPair.eCov_anticomm _ _ Matrix.isSymm_one, Matrix.one_apply_eq]
  · simp only [fockSpinGen, Fin.addCases_right]
    refine fockGen_sq_aux ?_
    rw [GrassmannDualPair.eCovI_anticomm _ _ Matrix.isSymm_one, Matrix.one_apply_eq]

theorem fockGen_anticomm (i k : Fin (n + n)) (h : i ≠ k) :
    fockSpinGen n i * fockSpinGen n k = -(fockSpinGen n k * fockSpinGen n i) := by
  rw [eq_neg_iff_add_eq_zero]
  induction i using Fin.addCases <;> induction k using Fin.addCases <;>
    simp only [fockSpinGen, Fin.addCases_left, Fin.addCases_right]
  · rename_i j l
    have hjl : j ≠ l := fun e => h (by rw [e])
    rw [GrassmannDualPair.eCov_anticomm _ _ Matrix.isSymm_one, Matrix.one_apply_ne hjl]
    simp
  · exact GrassmannDualPair.eCov_eCovI_anticomm _ _ Matrix.isSymm_one _ _
  · rw [add_comm]
    exact GrassmannDualPair.eCov_eCovI_anticomm _ _ Matrix.isSymm_one _ _
  · rename_i j l
    have hjl : j ≠ l := fun e => h (by rw [e])
    rw [GrassmannDualPair.eCovI_anticomm _ _ Matrix.isSymm_one, Matrix.one_apply_ne hjl]
    simp

/-- **The spinor-valued functions in the Fock realization**: on `N ⊗ ⋀ℂⁿ`, for a Weyl system on
`ℝ^{2n}` acting on `N`, the Dirac–Weyl system with `eⱼ = 𝔣ⱼ − 𝔣ⱼ†`, `e_{n+j} = i(𝔣ⱼ + 𝔣ⱼ†)`,
`𝔣ⱼ = wⱼ*⌋`, `𝔣ⱼ† = wⱼ ∧`. -/
def fockDiracWeyl (S : WeylSystem (Module.End ℂ N) (n + n)) :
    DiracWeylSystem (Module.End ℂ (ExtForms N n)) (n + n) where
  toWeylSystem := S.mapHom (extR (m := n)).toRingHom
  G i := extL (fockSpinGen n i)
  G_D i j := extL_mul_extR _ _
  G_X i j := extL_mul_extR _ _
  G_sq i := by rw [← map_mul, fockGen_sq, map_neg, map_one]
  G_anticomm i j h := by rw [← map_mul, ← map_mul, ← map_neg, fockGen_anticomm i j h]

private theorem fockPair_eCov (j : Fin n) :
    (fockPair n).eCov 1 j = extContract (LinearMap.proj j) - extWedge (Pi.single j 1) := by
  rw [GrassmannDualPair.eCov, GrassmannDualPair.fCovPlus, sum_one_smul]
  rfl

private theorem fockPair_eCovI (j : Fin n) :
    (fockPair n).eCovI 1 j =
      Complex.I • (extContract (LinearMap.proj j) + extWedge (Pi.single j 1)) := by
  rw [GrassmannDualPair.eCovI, GrassmannDualPair.fCovPlus, sum_one_smul]
  rfl

/-- **The Witt element `𝔣ⱼ` is the annihilation `wⱼ*⌋`**. -/
theorem fockDiracWeyl_witt (S : WeylSystem (Module.End ℂ N) (n + n)) (j : Fin n) :
    (fockDiracWeyl S).witt j = extL (extContract (LinearMap.proj j)) := by
  rw [DiracWeylSystem.witt_eq]
  simp only [fockDiracWeyl, fockSpinGen, Fin.addCases_left, Fin.addCases_right, fockPair_eCov,
    fockPair_eCovI, ← map_smul, ← map_sub]
  congr 1
  rw [smul_smul, Complex.I_mul_I]
  module

/-- **The Witt element `𝔣ⱼ†` is the creation `wⱼ ∧`**. -/
theorem fockDiracWeyl_wittDagger (S : WeylSystem (Module.End ℂ N) (n + n)) (j : Fin n) :
    (fockDiracWeyl S).wittDagger j = extL (extWedge (Pi.single j 1)) := by
  rw [DiracWeylSystem.wittDagger_eq]
  simp only [fockDiracWeyl, fockSpinGen, Fin.addCases_left, Fin.addCases_right, fockPair_eCov,
    fockPair_eCovI, ← map_smul, ← map_add, ← map_neg]
  congr 1
  rw [smul_smul, Complex.I_mul_I]
  module

end Fock

/-! ## The dictionary -/

section Dictionary

open TensorProduct FormCalculus

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {n : ℕ}

/-- `wⱼ ↦ −½ dzⱼ`, `dzⱼ = eⱼ + i e_{n+j}`. -/
def dzEmbed (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + n) → ℂ) :=
  (-(1 / 2) : ℂ) • ∑ j, (LinearMap.proj j).smulRight (dzCoeff j)

private theorem dzEmbed_single (k : Fin n) :
    dzEmbed n (Pi.single k 1) = (-(1 / 2) : ℂ) • dzCoeff k := by
  simp only [dzEmbed, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`F ↦ F̃`** [BDeSLS13, p. 12]: `φ 𝔣_{i₁}† ⋯ 𝔣_{iᵣ}† I ↦ φ (−½dz_{i₁}) ∧ ⋯ ∧ (−½dz_{iᵣ})`, the
algebra map of `wⱼ ↦ −½dzⱼ` on the spinor part. -/
def formsOfSpinors (N : Type*) [AddCommGroup N] [Module ℂ N] (n : ℕ) :
    ExtForms N n →ₗ[ℂ] ExtForms N (n + n) :=
  LinearMap.lTensor N (ExteriorAlgebra.map (dzEmbed n)).toLinearMap

theorem formsOfSpinors_tmul_prod (φ : N) (l : List (Fin n)) :
    formsOfSpinors N n (φ ⊗ₜ (l.map fun i => ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))).prod) =
      φ ⊗ₜ (l.map fun i => (-(1 / 2) : ℂ) • ExteriorAlgebra.ι ℂ (dzCoeff i)).prod := by
  simp only [formsOfSpinors, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_list_prod,
    List.map_map, Function.comp_def, ExteriorAlgebra.map_apply_ι, dzEmbed_single, map_smul]

/-- The left inverse of `dzEmbed`: `u ↦ −2 (u_{xⱼ})ⱼ`. -/
private def dzEmbedInv (n : ℕ) : (Fin (n + n) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  (-2 : ℂ) • LinearMap.pi fun j => LinearMap.proj (Fin.castAdd n j)

private theorem dzEmbedInv_comp : dzEmbedInv n ∘ₗ dzEmbed n = LinearMap.id := by
  refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
  funext j
  simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.id_apply, dzEmbed_single,
    dzEmbedInv, LinearMap.smul_apply, LinearMap.pi_apply, LinearMap.proj_apply, Pi.smul_apply,
    dzCoeff, Fin.append_left, smul_eq_mul, Pi.single_apply]
  split_ifs <;> norm_num

/-- **`F = 0` iff `F̃ = 0`**: `F ↦ F̃` is injective. -/
theorem formsOfSpinors_injective : Function.Injective (formsOfSpinors N n) := by
  have h : LinearMap.lTensor N (ExteriorAlgebra.map (dzEmbedInv n)).toLinearMap ∘ₗ
      formsOfSpinors N n = LinearMap.id := by
    rw [formsOfSpinors, ← LinearMap.lTensor_comp, ← AlgHom.comp_toLinearMap,
      ExteriorAlgebra.map_comp_map, dzEmbedInv_comp, ExteriorAlgebra.map_id]
    exact LinearMap.lTensor_id _ _
  exact Function.LeftInverse.injective (g := LinearMap.lTensor N
    (ExteriorAlgebra.map (dzEmbedInv n)).toLinearMap) fun x => by
      rw [← LinearMap.comp_apply, h, LinearMap.id_apply]

private theorem formsOfSpinors_comp_extL (a : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)))
    (b : Module.End ℂ (ExteriorAlgebra ℂ (Fin (n + n) → ℂ)))
    (h : (ExteriorAlgebra.map (dzEmbed n)).toLinearMap ∘ₗ a =
      b ∘ₗ (ExteriorAlgebra.map (dzEmbed n)).toLinearMap) :
    formsOfSpinors N n ∘ₗ extL a = extL b ∘ₗ formsOfSpinors N n := by
  simp only [formsOfSpinors, extL_apply, ← LinearMap.lTensor_comp, h]

private theorem formsOfSpinors_comp_extR (a : Module.End ℂ N) :
    formsOfSpinors N n ∘ₗ extR a = extR a ∘ₗ formsOfSpinors N n := by
  rw [formsOfSpinors, extR_apply, extR_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- `F̃` of `𝔣ⱼ† F` is `−½ dzⱼ ∧ F̃`. -/
private theorem formsOfSpinors_comp_wittDagger (S : WeylSystem (Module.End ℂ N) (n + n)) (j : Fin n) :
    formsOfSpinors N n ∘ₗ (fockDiracWeyl S).wittDagger j =
      (-(1 / 2) : ℂ) • ((extFormCalculus S).dzW j ∘ₗ formsOfSpinors N n) := by
  rw [fockDiracWeyl_wittDagger, dzW, extFormCalculus_wedgeVec, ← LinearMap.smul_comp, ← map_smul,
    formsOfSpinors_comp_extL]
  refine LinearMap.ext fun ξ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, extWedge, LinearMap.mulLeft_apply,
    map_mul, ExteriorAlgebra.map_apply_ι, dzEmbed_single, map_smul, LinearMap.smul_apply,
    smul_mul_assoc]

/-- `F̃` of `𝔣ⱼ F` is `−2 ∂_{zⱼ}⌋ F̃`. -/
private theorem formsOfSpinors_comp_witt (S : WeylSystem (Module.End ℂ N) (n + n)) (j : Fin n) :
    formsOfSpinors N n ∘ₗ (fockDiracWeyl S).witt j =
      (-2 : ℂ) • ((extFormCalculus S).czC j ∘ₗ formsOfSpinors N n) := by
  rw [fockDiracWeyl_witt, czC, extFormCalculus_contractVec, ← LinearMap.smul_comp, ← map_smul,
    formsOfSpinors_comp_extL]
  have hd : (∑ i, pzCoeff j i • LinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + n) => ℂ) i) ∘ₗ
      dzEmbed n = (-(1 / 2) : ℂ) • LinearMap.proj j := by
    refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_single, dzEmbed_single, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply]
    congr 1
    rw [show (∑ d, pzCoeff j d * dzCoeff k d) = _ from
      sum_append_single j k (1 / 2) (-(Complex.I / 2)) 1 Complex.I]
    split_ifs
    · field_simp; rw [Complex.I_sq]; ring
    · rfl
  refine LinearMap.ext fun ξ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
  rw [contractLeft_exteriorMap, hd]
  simp only [extContract, map_smul, LinearMap.smul_apply, smul_smul]
  norm_num

/-- `F̃` of `∂_{zⱼ} F` is `∂_{zⱼ} F̃`. -/
private theorem formsOfSpinors_comp_dz (S : WeylSystem (Module.End ℂ N) (n + n)) (j : Fin n) :
    formsOfSpinors N n ∘ₗ (fockDiracWeyl S).dz j =
      (extFormCalculus S).Dz j ∘ₗ formsOfSpinors N n := by
  have h1 : (fockDiracWeyl S).dz j =
      extR ((1 / 2 : ℂ) • (S.D (Fin.castAdd n j) - Complex.I • S.D (Fin.natAdd n j))) := by
    simp only [map_smul, map_sub]; rfl
  have h2 : (extFormCalculus S).Dz j =
      extR ((1 / 2 : ℂ) • (S.D (Fin.castAdd n j) - Complex.I • S.D (Fin.natAdd n j))) := by
    rw [Dz_eq]; simp only [map_smul, map_sub]; rfl
  rw [h1, h2, formsOfSpinors_comp_extR]

/-- `F̃` of `∂_{z̄ⱼ} F` is `∂_{z̄ⱼ} F̃`. -/
private theorem formsOfSpinors_comp_dzc (S : WeylSystem (Module.End ℂ N) (n + n)) (j : Fin n) :
    formsOfSpinors N n ∘ₗ (fockDiracWeyl S).dzc j =
      (extFormCalculus S).Dzc j ∘ₗ formsOfSpinors N n := by
  have h1 : (fockDiracWeyl S).dzc j =
      extR ((1 / 2 : ℂ) • (S.D (Fin.castAdd n j) + Complex.I • S.D (Fin.natAdd n j))) := by
    simp only [map_smul, map_add]; rfl
  have h2 : (extFormCalculus S).Dzc j =
      extR ((1 / 2 : ℂ) • (S.D (Fin.castAdd n j) + Complex.I • S.D (Fin.natAdd n j))) := by
    rw [Dzc_eq]; simp only [map_smul, map_add]; rfl
  rw [h1, h2, formsOfSpinors_comp_extR]

/-- **[BDeSLS13, p. 14], corrected**: `(∂_z F)~ = −½ ∂F̃`. -/
theorem formsOfSpinors_hDirac (S : WeylSystem (Module.End ℂ N) (n + n)) (F : ExtForms N n) :
    formsOfSpinors N n ((fockDiracWeyl S).hDirac F) =
      (-(1 / 2) : ℂ) • (extFormCalculus S).del (formsOfSpinors N n F) := by
  have hw := fun j x => LinearMap.congr_fun (formsOfSpinors_comp_wittDagger S j) x
  have hz := fun j x => LinearMap.congr_fun (formsOfSpinors_comp_dz S j) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hw hz
  simp only [DiracWeylSystem.hDirac, del, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, hw, hz,
    Finset.smul_sum]

/-- **[BDeSLS13, p. 14]**: `(∂_z† F)~ = ∂*F̃`. -/
theorem formsOfSpinors_hDiracDagger (S : WeylSystem (Module.End ℂ N) (n + n))
    (F : ExtForms N n) :
    formsOfSpinors N n ((fockDiracWeyl S).hDiracDagger F) =
      (extFormCalculus S).delStar (formsOfSpinors N n F) := by
  have hw := fun j x => LinearMap.congr_fun (formsOfSpinors_comp_witt S j) x
  have hz := fun j x => LinearMap.congr_fun (formsOfSpinors_comp_dzc S j) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hw hz
  simp only [DiracWeylSystem.hDiracDagger, delStar, LinearMap.sum_apply, map_sum,
    mul_apply_eq_comp, hw, hz, LinearMap.smul_apply]

/-- The printed `(∂_z F)~ = (−2)∂F̃` holds only where `∂_z F = 0`: with the corrected form it gives
`−2∂F̃ = −½∂F̃`, so `∂F̃ = 0`, `(∂_z F)~ = 0` and `∂_z F = 0`. -/
theorem formsOfSpinors_hDirac_printed_iff (S : WeylSystem (Module.End ℂ N) (n + n))
    (F : ExtForms N n) :
    formsOfSpinors N n ((fockDiracWeyl S).hDirac F) =
        (-2 : ℂ) • (extFormCalculus S).del (formsOfSpinors N n F) ↔
      (fockDiracWeyl S).hDirac F = 0 := by
  have hc := formsOfSpinors_hDirac S F
  constructor
  · intro h
    have h0 : (extFormCalculus S).del (formsOfSpinors N n F) = 0 := by
      have h3 : ((-2 : ℂ) - (-(1 / 2))) • (extFormCalculus S).del (formsOfSpinors N n F) = 0 := by
        rw [sub_smul, ← h, hc, sub_self]
      exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
    refine formsOfSpinors_injective (N := N) ?_
    rw [hc, h0, smul_zero, map_zero]
  · intro h
    rw [h, map_zero] at hc ⊢
    have h0 : (extFormCalculus S).del (formsOfSpinors N n F) = 0 :=
      (smul_eq_zero.1 hc.symm).resolve_left (by norm_num)
    rw [h0, smul_zero]

end Dictionary

end ClassicalAnalysis

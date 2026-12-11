/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianHodgeStar
public import ClassicalAnalysis.DiracWeyl.HermitianGaussShift
public import Mathlib.Algebra.Lie.Sl2

/-!
# The Kähler operators of the multi-vector functions on `ℝ^{2n}`

[BDeSS11, §§2–5]. In a `FormCalculus` on `ℝ^{2n}` with complex coefficients (the Hermitean
multi-vector functions, `eᵢ ∧ = dxⁱ ∧`, `eᵢ • = −∂_{xᵢ}⌋`):

* the complex conjugation of the operators (`FormCalculus.Conj`), with `(∂_z ∧)ᶜ = −∂_z† ∧`,
  `(∂_z •)ᶜ = −∂_z† •` (Property 2.2);
* the compositions of the Hermitean dot and wedge operators and their bidegree shifts
  (Property 2.5), the decomposition of `∂_X`, `∂_{X|}` (Property 2.7), the bidegree shifts of `∂`,
  `∂ᶜ`, `∂*`, `∂*ᶜ` (Property 3.2), `∂ᶜ = ½(d + i d|)`, … (Property 3.4), the harmonic
  `(p, q)`-forms (Proposition 4.1);
* the contracted and inflated Hermitean Euler operators `E_z⌋ = ∑ zⱼ ∂_{zⱼ}⌋`,
  `E_z⌉ = ∑ zⱼ ∂_{zⱼ}⌉`, … with `∂_{zⱼ}⌉ = −½dz̄ⱼ ∧` (Propositions 4.2–4.5), the eight contracted and
  inflated Hermitean Dirac operators `∂_z ∧⌋ = −∑ 𝔣ⱼ† ∧ 𝔣ⱼ •`, … with their eigenvalues on `𝓔^{p,q}`
  (Proposition 4.6), the fermionic Euler operators recovered from them;
* the Lefschetz operator `L = Ω ∧ = 2i ∂_z ∧⌉` and its dual `Λ = ∑ eⱼ • e_{n+j} • = 2i ∂_z •⌋`
  (`lambdaOp`), their commutators with the Dirac operators (Propositions 5.3, 5.5),
  `[L, Λ] = H = n − d⌋` and the `𝔰𝔩(2)` relations (Propositions 5.6–5.7).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace FormCalculus

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (T : FormCalculus R (n + n))

/-! ## Complex conjugation (Property 2.2) -/

/-- **A complex conjugation of the operators**: a ring endomorphism, conjugate-linear, fixing the
real operators `∂ᵢ`, `xᵢ`, `dxⁱ ∧`, `∂_{xᵢ}⌋`. -/
structure Conj where
  /-- The conjugation. -/
  σ : R →+* R
  map_smul' : ∀ (c : ℂ) (x : R), σ (c • x) = starRingEnd ℂ c • σ x
  map_D : ∀ i, σ (T.D i) = T.D i
  map_W : ∀ i, σ (T.W i) = T.W i
  map_C : ∀ i, σ (T.C i) = T.C i

namespace Conj

variable {T} (c : T.Conj)

private theorem map_wedgeVec (u : Fin (n + n) → ℂ) :
    c.σ (T.wedgeVec u) = T.wedgeVec fun i => starRingEnd ℂ (u i) := by
  simp [wedgeVec, map_sum, c.map_smul', c.map_W]

private theorem map_contractVec (u : Fin (n + n) → ℂ) :
    c.σ (T.contractVec u) = T.contractVec fun i => starRingEnd ℂ (u i) := by
  simp [contractVec, map_sum, c.map_smul', c.map_C]

private theorem map_derivVec (u : Fin (n + n) → ℂ) :
    c.σ (T.derivVec u) = T.derivVec fun i => starRingEnd ℂ (u i) := by
  simp [derivVec, map_sum, c.map_smul', c.map_D]

private theorem conj_append (j : Fin n) (a b : ℂ) :
    (fun i => starRingEnd ℂ (Fin.append (Pi.single j a) (Pi.single j b) i)) =
      Fin.append (Pi.single (M := fun _ => ℂ) j (starRingEnd ℂ a)) (Pi.single j (starRingEnd ℂ b)) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.single_apply] <;> split_ifs <;> simp

private theorem map_dzW (j : Fin n) : c.σ (T.dzW j) = T.dzcW j := by
  rw [dzW, map_wedgeVec, dzCoeff, conj_append, dzcW, dzcCoeff]; simp

private theorem map_czcC (j : Fin n) : c.σ (T.czcC j) = T.czC j := by
  rw [czcC, map_contractVec, pzcCoeff, conj_append, czC, pzCoeff]; simp [map_ofNat, neg_div]

private theorem map_Dz (j : Fin n) : c.σ (T.Dz j) = T.Dzc j := by
  rw [Dz, map_derivVec, pzCoeff, conj_append, Dzc, pzcCoeff]; simp [map_ofNat, neg_div]

/-- **[BDeSS11, Property 2.2 (i)]**: `(∂_z ∧)ᶜ = −∂_z† ∧`. -/
theorem map_hWedge : c.σ T.hWedge = -T.hWedgeDagger := by
  simp only [hWedge, hWedgeDagger, fdW, fW, map_sum, map_mul, c.map_smul', map_dzW, map_Dz,
    ← sum_neg_distrib, smul_mul_assoc, ← neg_smul, map_neg, map_div₀, map_one, map_ofNat]

/-- **[BDeSS11, Property 2.2 (ii)]**: `(∂_z •)ᶜ = −∂_z† •`. -/
theorem map_hDot : c.σ T.hDot = -T.hDotDagger := by
  simp only [hDot, hDotDagger, fdC, fC, map_sum, map_mul, map_czcC, map_Dz, neg_mul,
    sum_neg_distrib, neg_neg]

end Conj

/-! ## Compositions and decompositions (Properties 2.5, 2.7, 3.4) -/

/-- **[BDeSS11, Property 2.7 (iii)–(iv)]**: `(∂_z† ∧) − (∂_z ∧) + (∂_z† •) − (∂_z •) = ½∂_X`,
`(∂_z† ∧) + (∂_z ∧) + (∂_z† •) + (∂_z •) = (i/2)∂_{X|}`. -/
theorem hDirac_decomposition :
    T.hWedgeDagger - T.hWedge + T.hDotDagger - T.hDot = (1 / 2 : ℂ) • T.cliffordSystem.dirac ∧
      T.hWedgeDagger + T.hWedge + T.hDotDagger + T.hDot =
        (Complex.I / 2) • T.cliffordSystem.twistedDirac := by
  refine ⟨?_, ?_⟩
  · rw [cliffordSystem_dirac, smul_add, ← (T.hWedgeDagger_sub_hWedge).1,
      ← (T.hWedgeDagger_sub_hWedge).2]; abel
  · rw [cliffordSystem_twistedDirac, smul_add, ← (T.hWedgeDagger_add_hWedge).1,
      ← (T.hWedgeDagger_add_hWedge).2]; abel

/-- **[BDeSS11, Property 3.4 (iii)–(iv)]**: `∂ᶜ = ½(d + i d|)`, `∂ = ½(d − i d|)`,
`∂* = ½(d* + i d|*)`, `∂*ᶜ = ½(d* − i d|*)`. -/
theorem del_eq_half :
    T.delBar = (1 / 2 : ℂ) • (T.d + Complex.I • T.dTw) ∧
      T.del = (1 / 2 : ℂ) • (T.d - Complex.I • T.dTw) ∧
      T.delStar = (1 / 2 : ℂ) • (T.dStar + Complex.I • T.dStarTw) ∧
      T.delBarStar = (1 / 2 : ℂ) • (T.dStar - Complex.I • T.dStarTw) := by
  have h1 := T.del_add_delBar
  have h2 := T.delBar_sub_del
  have h3 := T.delStar_add_delBarStar
  have h4 := T.delStar_sub_delBarStar
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1, ← h2]; module
  · rw [← h1, ← h2]; module
  · rw [← h3, ← h4]; module
  · rw [← h3, ← h4]; module

section Bidegree

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (T : FormCalculus (Module.End ℂ M) (n + n))

theorem IsBidegree.smul {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) (c : ℂ) :
    T.IsBidegree p q (c • F) :=
  ⟨by simp only [LinearMap.map_smul, hF.1, smul_comm c (p : ℂ) F],
    by simp only [LinearMap.map_smul, hF.2, smul_comm c (q : ℂ) F]⟩

/-- **[BDeSS11, Property 2.5]**: `−(∂_z ∧)(∂_z •) = (∂_z •)(∂_z ∧) : 𝓔^{p,q} → 𝓔^{p+1,q−1}`,
`−(∂_z† ∧)(∂_z† •) = (∂_z† •)(∂_z† ∧) : 𝓔^{p,q} → 𝓔^{p−1,q+1}`,
`(∂_z ∧)(∂_z† ∧) = −(∂_z† ∧)(∂_z ∧) : 𝓔^{p,q} → 𝓔^{p+1,q+1}`,
`(∂_z •)(∂_z† •) = −(∂_z† •)(∂_z •) : 𝓔^{p,q} → 𝓔^{p−1,q−1}`. -/
theorem compositions {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    (-(T.hWedge * T.hDot) = T.hDot * T.hWedge ∧ T.IsBidegree (p + 1) (q - 1) (T.hWedge (T.hDot F))) ∧
      (-(T.hWedgeDagger * T.hDotDagger) = T.hDotDagger * T.hWedgeDagger ∧
        T.IsBidegree (p - 1) (q + 1) (T.hWedgeDagger (T.hDotDagger F))) ∧
      (T.hWedge * T.hWedgeDagger = -(T.hWedgeDagger * T.hWedge) ∧
        T.IsBidegree (p + 1) (q + 1) (T.hWedge (T.hWedgeDagger F))) ∧
      (T.hDot * T.hDotDagger = -(T.hDotDagger * T.hDot) ∧
        T.IsBidegree (p - 1) (q - 1) (T.hDot (T.hDotDagger F))) :=
  ⟨⟨(eq_neg_of_add_eq_zero_right T.hWedge_mul_hDot_add).symm, hF.hDot.hWedge⟩,
    ⟨(eq_neg_of_add_eq_zero_right T.hWedgeDagger_mul_hDotDagger_add).symm,
      hF.hDotDagger.hWedgeDagger⟩,
    ⟨eq_neg_of_add_eq_zero_left T.hWedge_mul_hWedgeDagger_add, hF.hWedgeDagger.hWedge⟩,
    ⟨eq_neg_of_add_eq_zero_left T.hDot_mul_hDotDagger_add, hF.hDotDagger.hDot⟩⟩

/-- **[BDeSS11, Property 3.2]**: `∂ : ⋀^{p,q} → ⋀^{p+1,q}`, `∂ᶜ : ⋀^{p,q} → ⋀^{p,q+1}`,
`∂* : ⋀^{p,q} → ⋀^{p−1,q}`, `∂*ᶜ : ⋀^{p,q} → ⋀^{p,q−1}`. -/
theorem del_bidegree {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree (p + 1) q (T.del F) ∧ T.IsBidegree p (q + 1) (T.delBar F) ∧
      T.IsBidegree (p - 1) q (T.delStar F) ∧ T.IsBidegree p (q - 1) (T.delBarStar F) := by
  have e1 : T.del = (-2 : ℂ) • T.hWedge := by rw [hWedge_eq_del, smul_smul]; norm_num
  have e2 : T.delBar = (2 : ℂ) • T.hWedgeDagger := by rw [hWedgeDagger_eq_delBar, smul_smul]; norm_num
  have e3 : T.delStar = (2 : ℂ) • T.hDotDagger := by rw [hDotDagger_eq_delStar, smul_smul]; norm_num
  have e4 : T.delBarStar = (-2 : ℂ) • T.hDot := by rw [hDot_eq_delBarStar, smul_smul]; norm_num
  rw [e1, e2, e3, e4]
  exact ⟨hF.hWedge.smul _ _, hF.hWedgeDagger.smul _ _, hF.hDotDagger.smul _ _, hF.hDot.smul _ _⟩

private theorem four_iff_del (F : M) :
    (T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0) ↔
      (T.del F = 0 ∧ T.delBar F = 0 ∧ T.delStar F = 0 ∧ T.delBarStar F = 0) := by
  simp only [hWedge_eq_del, hWedgeDagger_eq_delBar, hDotDagger_eq_delStar, hDot_eq_delBarStar,
    LinearMap.smul_apply, smul_eq_zero]
  norm_num
  tauto

/-- **[BDeSS11, Proposition 4.1]**: a `(p, q)`-form is harmonic (`dω = 0`, `d*ω = 0`) iff
`∂ω = ∂ᶜω = ∂*ω = ∂*ᶜω = 0`, iff it is twisted harmonic, iff it is Hermitean monogenic. -/
theorem harmonic_iff {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    ((T.d F = 0 ∧ T.dStar F = 0) ↔
        (T.del F = 0 ∧ T.delBar F = 0 ∧ T.delStar F = 0 ∧ T.delBarStar F = 0)) ∧
      ((T.dTw F = 0 ∧ T.dStarTw F = 0) ↔ (T.d F = 0 ∧ T.dStar F = 0)) ∧
      ((T.cliffordSystem.hDirac F = 0 ∧ T.cliffordSystem.hDiracDagger F = 0) ↔
        (T.d F = 0 ∧ T.dStar F = 0)) := by
  have h := T.dirac_eq_zero_iff hF
  have key : (T.d F = 0 ∧ T.dStar F = 0) ↔
      (T.del F = 0 ∧ T.delBar F = 0 ∧ T.delStar F = 0 ∧ T.delBarStar F = 0) := by
    refine ⟨fun ⟨h1, h2⟩ => (T.four_iff_del F).1 (h.1.1 ?_), fun ⟨h1, h2, h3, h4⟩ => ⟨?_, ?_⟩⟩
    · rw [cliffordSystem_dirac, LinearMap.add_apply, h1, h2, add_zero]
    · rw [← T.del_add_delBar, LinearMap.add_apply, h1, h2, add_zero]
    · rw [← T.delStar_add_delBarStar, LinearMap.add_apply, h3, h4, add_zero]
  have keyTw : (T.dTw F = 0 ∧ T.dStarTw F = 0) ↔
      (T.del F = 0 ∧ T.delBar F = 0 ∧ T.delStar F = 0 ∧ T.delBarStar F = 0) := by
    refine ⟨fun ⟨h1, h2⟩ => (T.four_iff_del F).1 (h.2.1.1 ?_), fun ⟨h1, h2, h3, h4⟩ => ⟨?_, ?_⟩⟩
    · rw [cliffordSystem_twistedDirac, LinearMap.add_apply, h1, h2, add_zero]
    · have : Complex.I • T.dTw F = 0 := by
        rw [← LinearMap.smul_apply, ← T.delBar_sub_del, LinearMap.sub_apply, h1, h2, sub_zero]
      exact (smul_eq_zero.1 this).resolve_left Complex.I_ne_zero
    · have : Complex.I • T.dStarTw F = 0 := by
        rw [← LinearMap.smul_apply, ← T.delStar_sub_delBarStar, LinearMap.sub_apply, h3, h4,
          sub_zero]
      exact (smul_eq_zero.1 this).resolve_left Complex.I_ne_zero
  exact ⟨key, keyTw.trans key.symm, (h.2.2.trans (T.four_iff_del F)).trans key.symm⟩

end Bidegree

/-! ## The contracted and inflated Hermitean Euler operators (Propositions 4.2–4.5) -/

/-- The inflation `∂_{zⱼ}⌉ = ½(∂_{xⱼ}⌉ − i∂_{yⱼ}⌉) = −½ dz̄ⱼ ∧`, `∂_{xᵢ}⌉ = −dxⁱ ∧`. -/
def inflZ (j : Fin n) : R := (-(1 / 2) : ℂ) • T.dzcW j

/-- The inflation `∂_{z̄ⱼ}⌉ = −½ dzⱼ ∧`. -/
def inflZc (j : Fin n) : R := (-(1 / 2) : ℂ) • T.dzW j

/-- **`E_z⌋ = ∑ zⱼ ∂_{zⱼ}⌋`**. -/
def eulerContractZ : R := ∑ j, T.cliffordSystem.zCoord j * T.czC j

/-- **`E_z†⌋ = ∑ z̄ⱼ ∂_{z̄ⱼ}⌋`**. -/
def eulerContractZc : R := ∑ j, T.cliffordSystem.zcCoord j * T.czcC j

/-- **`E_z⌉ = ∑ zⱼ ∂_{zⱼ}⌉`**. -/
def eulerInflateZ : R := ∑ j, T.cliffordSystem.zCoord j * T.inflZ j

/-- **`E_z†⌉ = ∑ z̄ⱼ ∂_{z̄ⱼ}⌉`**. -/
def eulerInflateZc : R := ∑ j, T.cliffordSystem.zcCoord j * T.inflZc j

/-- **`X|•dX• = ∑ⱼ (yⱼ ∂_{xⱼ}⌋ − xⱼ ∂_{yⱼ}⌋)`**, the contraction with the twisted vector. -/
def twistContract : R :=
  ∑ j, (T.X (Fin.natAdd n j) * T.C (Fin.castAdd n j) - T.X (Fin.castAdd n j) * T.C (Fin.natAdd n j))

/-- **`X|•dX∧ = −∑ⱼ (yⱼ dxⱼ ∧ − xⱼ dyⱼ ∧)`**. -/
def twistInflate : R :=
  -∑ j, (T.X (Fin.natAdd n j) * T.W (Fin.castAdd n j) - T.X (Fin.castAdd n j) * T.W (Fin.natAdd n j))

/-- **[BDeSS11, Table 2]**: `𝔣ⱼ† ∧ = ∂_{z̄ⱼ}⌉`, `𝔣ⱼ† • = ∂_{z̄ⱼ}⌋`, `𝔣ⱼ ∧ = −∂_{zⱼ}⌉`,
`𝔣ⱼ • = −∂_{zⱼ}⌋`. -/
theorem table_2 (j : Fin n) :
    T.fdW j = T.inflZc j ∧ T.fdC j = T.czcC j ∧ T.fW j = -T.inflZ j ∧ T.fC j = -T.czC j := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  rw [fW, inflZ, neg_smul, neg_neg]

private theorem zCoord_eq (j : Fin n) :
    T.cliffordSystem.zCoord j = T.X (Fin.castAdd n j) + Complex.I • T.X (Fin.natAdd n j) := rfl

private theorem zcCoord_eq (j : Fin n) :
    T.cliffordSystem.zcCoord j = T.X (Fin.castAdd n j) - Complex.I • T.X (Fin.natAdd n j) := rfl

/-- **[BDeSS11, Proposition 4.2]**: `E_z⌋ + E_z†⌋ = E_X⌋`, `E_z⌉ + E_z†⌉ = E_X⌉`,
`E_z⌋ − E_z†⌋ = i X|•dX• = −i X•dX|•`, `E_z⌉ − E_z†⌉ = i X|•dX∧ = −i X•dX|∧`,
`E_z⌋ + E_z⌉ = −½∑ zⱼ dz̄ⱼ`, `E_z†⌋ + E_z†⌉ = −½∑ z̄ⱼ dzⱼ` (`dz̄ⱼ = dz̄ⱼ • + dz̄ⱼ ∧`,
`dz̄ⱼ • = −2∂_{zⱼ}⌋`). -/
theorem proposition_4_2 :
    T.eulerContractZ + T.eulerContractZc = T.eulerContract ∧
      T.eulerInflateZ + T.eulerInflateZc = T.eulerInflate ∧
      T.eulerContractZ - T.eulerContractZc = Complex.I • T.twistContract ∧
      T.eulerInflateZ - T.eulerInflateZc = Complex.I • T.twistInflate ∧
      T.eulerContractZ + T.eulerInflateZ =
        (-(1 / 2) : ℂ) • ∑ j, T.cliffordSystem.zCoord j * ((-2 : ℂ) • T.czC j + T.dzcW j) ∧
      T.eulerContractZc + T.eulerInflateZc =
        (-(1 / 2) : ℂ) • ∑ j, T.cliffordSystem.zcCoord j * ((-2 : ℂ) • T.czcC j + T.dzW j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eulerContractZ, eulerContractZc, eulerContract, ← sum_add_distrib, Fin.sum_univ_add,
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [zCoord_eq, zcCoord_eq, czC_eq, czcC_eq]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_sub, smul_smul]
    herm_scalars
  · rw [eulerInflateZ, eulerInflateZc, eulerInflate, ← sum_add_distrib, Fin.sum_univ_add,
      ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [zCoord_eq, zcCoord_eq, inflZ, inflZc, dzcW_eq, dzW_eq]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_sub, smul_smul, neg_add]
    herm_scalars
  · rw [eulerContractZ, eulerContractZc, twistContract, ← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [zCoord_eq, zcCoord_eq, czC_eq, czcC_eq]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_sub, smul_smul]
    herm_scalars
  · rw [eulerInflateZ, eulerInflateZc, twistInflate, ← sum_sub_distrib, smul_neg, smul_sum,
      ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [zCoord_eq, zcCoord_eq, inflZ, inflZc, dzcW_eq, dzW_eq]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_sub, smul_smul, neg_sub]
    herm_scalars
  · rw [eulerContractZ, eulerInflateZ, ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inflZ, mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul]; norm_num
  · rw [eulerContractZc, eulerInflateZc, ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inflZc, mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul]; norm_num

omit [Algebra ℂ R] in
/-- `X•dX|• = ∑ⱼ (xⱼ ∂_{yⱼ}⌋ − yⱼ ∂_{xⱼ}⌋) = −X|•dX•`, and the same for `∧`. -/
theorem twist_neg :
    -T.twistContract = ∑ j, (T.X (Fin.castAdd n j) * T.C (Fin.natAdd n j) -
        T.X (Fin.natAdd n j) * T.C (Fin.castAdd n j)) ∧
      -T.twistInflate = -∑ j, (T.X (Fin.castAdd n j) * T.W (Fin.natAdd n j) -
        T.X (Fin.natAdd n j) * T.W (Fin.castAdd n j)) := by
  refine ⟨?_, ?_⟩
  · rw [twistContract, ← sum_neg_distrib]; simp only [neg_sub]
  · rw [twistInflate, neg_neg, ← sum_neg_distrib]; simp only [neg_sub]

/-- `E_z⌋ + E_z⌉ = −z`. -/
private theorem eulerContractZ_add_eulerInflateZ : T.eulerContractZ + T.eulerInflateZ = -T.cliffordSystem.hz := by
  rw [eulerContractZ, eulerInflateZ, ← sum_add_distrib, DiracWeylSystem.hz, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [T.cliffordSystem.witt_commute_zCoord, cliffordSystem_witt, ← mul_add, ← mul_neg, inflZ, fW, fC]
  congr 1; module

/-- `E_z†⌋ + E_z†⌉ = z†`. -/
private theorem eulerContractZc_add_eulerInflateZc :
    T.eulerContractZc + T.eulerInflateZc = T.cliffordSystem.hzDagger := by
  rw [eulerContractZc, eulerInflateZc, ← sum_add_distrib, DiracWeylSystem.hzDagger]
  refine sum_congr rfl fun j _ => ?_
  rw [T.cliffordSystem.wittDagger_commute_zcCoord, cliffordSystem_wittDagger, ← mul_add, inflZc, fdW,
    fdC]
  congr 1; abel

/-- **[BDeSS11, Proposition 4.3]**: `(E_z⌋ + E_z†⌋)² = (E_X⌋)² = 0`, `(E_z⌉ + E_z†⌉)² = (E_X⌉)² = 0`,
`(E_z⌋ + E_z⌉)² = 0`, `(E_z†⌋ + E_z†⌉)² = 0`, and both anticommutators are `−|z|²` (printed
`−|z²|`). -/
theorem proposition_4_3 :
    (T.eulerContractZ + T.eulerContractZc) * (T.eulerContractZ + T.eulerContractZc) = 0 ∧
      (T.eulerInflateZ + T.eulerInflateZc) * (T.eulerInflateZ + T.eulerInflateZc) = 0 ∧
      (T.eulerContractZ + T.eulerInflateZ) * (T.eulerContractZ + T.eulerInflateZ) = 0 ∧
      (T.eulerContractZc + T.eulerInflateZc) * (T.eulerContractZc + T.eulerInflateZc) = 0 ∧
      (T.eulerContractZ + T.eulerInflateZ) * (T.eulerContractZc + T.eulerInflateZc) +
          (T.eulerContractZc + T.eulerInflateZc) * (T.eulerContractZ + T.eulerInflateZ) =
        -T.cliffordSystem.hNormSq ∧
      (T.eulerContractZ + T.eulerContractZc) * (T.eulerInflateZ + T.eulerInflateZc) +
          (T.eulerInflateZ + T.eulerInflateZc) * (T.eulerContractZ + T.eulerContractZc) =
        -T.cliffordSystem.hNormSq := by
  obtain ⟨h1, h2, -⟩ := T.proposition_4_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, T.eulerContract_mul_self]
  · rw [h2, T.eulerInflate_mul_self]
  · rw [eulerContractZ_add_eulerInflateZ, neg_mul_neg, T.cliffordSystem.hz_mul_hz]
  · rw [eulerContractZc_add_eulerInflateZc, T.cliffordSystem.hzDagger_mul_hzDagger]
  · rw [eulerContractZ_add_eulerInflateZ, eulerContractZc_add_eulerInflateZc, neg_mul, mul_neg,
      ← neg_add, T.cliffordSystem.hz_mul_hzDagger_add]
  · rw [h1, h2, T.eulerContract_mul_eulerInflate_add, ← T.cliffordSystem.normSq_eq_hNormSq]; rfl

/-! ### The multi-vector reading (Propositions 4.4–4.5) -/

/-- `z • = ∑ zⱼ 𝔣ⱼ •`. -/
def hzDot : R := ∑ j, T.cliffordSystem.zCoord j * T.fC j

/-- `z ∧ = ∑ zⱼ 𝔣ⱼ ∧`. -/
def hzWedge : R := ∑ j, T.cliffordSystem.zCoord j * T.fW j

/-- `z† • = ∑ z̄ⱼ 𝔣ⱼ† •`. -/
def hzDaggerDot : R := ∑ j, T.cliffordSystem.zcCoord j * T.fdC j

/-- `z† ∧ = ∑ z̄ⱼ 𝔣ⱼ† ∧`. -/
def hzDaggerWedge : R := ∑ j, T.cliffordSystem.zcCoord j * T.fdW j

/-- `X • = ∑ Xₐ eₐ • = −∑ Xₐ ∂_{Xₐ}⌋`. -/
def posDot : R := -∑ a, T.X a * T.C a

/-- `X ∧ = ∑ Xₐ eₐ ∧`. -/
def posWedge : R := ∑ a, T.X a * T.W a

private theorem hzDot_eq : -T.hzDot = T.eulerContractZ := by
  simp [hzDot, eulerContractZ, fC]

private theorem hzWedge_eq : -T.hzWedge = T.eulerInflateZ := by
  simp only [hzWedge, eulerInflateZ, fW, inflZ, ← sum_neg_distrib, mul_smul_comm, neg_smul,
    mul_neg]

private theorem hzDaggerDot_eq : T.hzDaggerDot = T.eulerContractZc := rfl

private theorem hzDaggerWedge_eq : T.hzDaggerWedge = T.eulerInflateZc := rfl

/-- **[BDeSS11, Proposition 4.4]**: `(−z•) + (z†•) = −X•`, `(−z∧) + (z†∧) = −X∧`,
`(−z•) − (z†•) = −iX|•`, `(−z∧) − (z†∧) = −iX|∧`, `(−z•) + (−z∧) = −z`, `(z†•) + (z†∧) = z†`. -/
theorem proposition_4_4 :
    -T.hzDot + T.hzDaggerDot = -T.posDot ∧ -T.hzWedge + T.hzDaggerWedge = -T.posWedge ∧
      -T.hzDot - T.hzDaggerDot = Complex.I • T.twistContract ∧
      -T.hzWedge - T.hzDaggerWedge = Complex.I • T.twistInflate ∧
      -T.hzDot + -T.hzWedge = -T.cliffordSystem.hz ∧
      T.hzDaggerDot + T.hzDaggerWedge = T.cliffordSystem.hzDagger := by
  obtain ⟨h1, h2, h3, h4, -⟩ := T.proposition_4_2
  rw [hzDot_eq, hzWedge_eq, hzDaggerDot_eq, hzDaggerWedge_eq]
  refine ⟨?_, ?_, h3, h4, T.eulerContractZ_add_eulerInflateZ, T.eulerContractZc_add_eulerInflateZc⟩
  · rw [h1, posDot, neg_neg]; rfl
  · rw [h2, posWedge, eulerInflate]

/-- **[BDeSS11, Proposition 4.5]**: `(−X•)(X•) = 0`, `(−X∧)(X∧) = 0`, `(−z• − z∧)² = (−z)² = 0`,
`(z†• + z†∧)² = z†² = 0`, `(−z)z† + z†(−z) = −|z|²`, and
`(−z• + z†• − z∧ + z†∧)(−z∧ + z†∧) + (−z∧ + z†∧)(−z• + z†•) = −|z|²` (printed `−|z²|`). -/
theorem proposition_4_5 :
    -T.posDot * T.posDot = 0 ∧ -T.posWedge * T.posWedge = 0 ∧
      (-T.hzDot - T.hzWedge) * (-T.hzDot - T.hzWedge) = 0 ∧
      (T.hzDaggerDot + T.hzDaggerWedge) * (T.hzDaggerDot + T.hzDaggerWedge) = 0 ∧
      -T.cliffordSystem.hz * T.cliffordSystem.hzDagger +
          T.cliffordSystem.hzDagger * -T.cliffordSystem.hz = -T.cliffordSystem.hNormSq ∧
      (-T.hzDot + T.hzDaggerDot - T.hzWedge + T.hzDaggerWedge) * (-T.hzWedge + T.hzDaggerWedge) +
          (-T.hzWedge + T.hzDaggerWedge) * (-T.hzDot + T.hzDaggerDot) =
        -T.cliffordSystem.hNormSq := by
  obtain ⟨h1, h2, -, -, -, h6⟩ := T.proposition_4_3
  obtain ⟨g1, g2, -, -, g5, g6⟩ := T.proposition_4_4
  have hd : T.posDot = -T.eulerContract := by rw [posDot, eulerContract]
  have hw : T.posWedge = -T.eulerInflate := by rw [posWedge, eulerInflate, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd, neg_neg, mul_neg, T.eulerContract_mul_self, neg_zero]
  · rw [hw, neg_neg, mul_neg, T.eulerInflate_mul_self, neg_zero]
  · rw [sub_eq_add_neg, g5, neg_mul_neg, T.cliffordSystem.hz_mul_hz]
  · rw [g6, T.cliffordSystem.hzDagger_mul_hzDagger]
  · rw [neg_mul, mul_neg, ← neg_add, T.cliffordSystem.hz_mul_hzDagger_add]
  · rw [show -T.hzDot + T.hzDaggerDot - T.hzWedge + T.hzDaggerWedge =
        (-T.hzDot + T.hzDaggerDot) + (-T.hzWedge + T.hzDaggerWedge) by abel, g1, g2, hd, hw,
      neg_neg, neg_neg, add_mul, T.eulerInflate_mul_self, add_zero]
    rw [T.eulerContract_mul_eulerInflate_add, ← T.cliffordSystem.normSq_eq_hNormSq]
    rfl

/-! ## The contracted and inflated Hermitean Dirac operators (Proposition 4.6) -/

/-- **`∂_z ∧⌋ = −∑ 𝔣ⱼ† ∧ 𝔣ⱼ •`**. -/
def hWedgeContract : R := -∑ j, T.fdW j * T.fC j

/-- **`∂_z† ∧⌋ = ∑ 𝔣ⱼ ∧ 𝔣ⱼ† •`**. -/
def hWedgeDaggerContract : R := ∑ j, T.fW j * T.fdC j

/-- **`∂_z† •⌋ = ∑ 𝔣ⱼ • 𝔣ⱼ† •`**. -/
def hDotDaggerContract : R := ∑ j, T.fC j * T.fdC j

/-- **`∂_z •⌋ = −∑ 𝔣ⱼ† • 𝔣ⱼ •`**. -/
def hDotContract : R := -∑ j, T.fdC j * T.fC j

/-- **`∂_z ∧⌉ = −∑ 𝔣ⱼ† ∧ 𝔣ⱼ ∧`**. -/
def hWedgeInflate : R := -∑ j, T.fdW j * T.fW j

/-- **`∂_z† ∧⌉ = ∑ 𝔣ⱼ ∧ 𝔣ⱼ† ∧`**. -/
def hWedgeDaggerInflate : R := ∑ j, T.fW j * T.fdW j

/-- **`∂_z† •⌉ = ∑ 𝔣ⱼ • 𝔣ⱼ† ∧`**. -/
def hDotDaggerInflate : R := ∑ j, T.fC j * T.fdW j

/-- **`∂_z •⌉ = −∑ 𝔣ⱼ† • 𝔣ⱼ ∧`**. -/
def hDotInflate : R := -∑ j, T.fdC j * T.fW j

/-- **`∂⌋ = −½∑ dzⱼ ∧ dz̄ⱼ •`**, `dz̄ⱼ • = −2∂_{zⱼ}⌋`. -/
def delContract : R := (-(1 / 2) : ℂ) • ∑ j, T.dzW j * ((-2 : ℂ) • T.czC j)

/-- **`∂ᶜ⌋ = −½∑ dz̄ⱼ ∧ dzⱼ •`**. -/
def delBarContract : R := (-(1 / 2) : ℂ) • ∑ j, T.dzcW j * ((-2 : ℂ) • T.czcC j)

/-- **`∂*⌉ = −½∑ dz̄ⱼ • dzⱼ ∧`**. -/
def delStarInflate : R := (-(1 / 2) : ℂ) • ∑ j, ((-2 : ℂ) • T.czC j) * T.dzW j

/-- **`∂*ᶜ⌉ = −½∑ dzⱼ • dz̄ⱼ ∧`**. -/
def delBarStarInflate : R := (-(1 / 2) : ℂ) • ∑ j, ((-2 : ℂ) • T.czcC j) * T.dzcW j

private theorem hWedgeContract_eq : T.hWedgeContract = (-(1 / 2) : ℂ) • T.numP := by
  rw [hWedgeContract, numP_eq_fdW_fC, smul_smul]; norm_num

private theorem hWedgeDaggerContract_eq : T.hWedgeDaggerContract = (1 / 2 : ℂ) • T.numQ := by
  rw [hWedgeDaggerContract, numQ_eq_fW_fdC, smul_smul]; norm_num

private theorem sum_fC_fdW : ∑ j, T.fC j * T.fdW j = (n / 2 : ℂ) • (1 : R) - (1 / 2 : ℂ) • T.numP := by
  rw [numP_eq_fdW_fC, smul_smul, sum_congr rfl fun j _ => (eq_sub_of_add_eq (T.fC_fdW j j)),
    sum_sub_distrib]
  simp only [↓reduceIte, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num
  ring_nf

private theorem sum_fdC_fW : ∑ j, T.fdC j * T.fW j = (n / 2 : ℂ) • (1 : R) - (1 / 2 : ℂ) • T.numQ := by
  rw [numQ_eq_fW_fdC, smul_smul, sum_congr rfl fun j _ => (eq_sub_of_add_eq (T.fdC_fW j j)),
    sum_sub_distrib]
  simp only [↓reduceIte, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num
  ring_nf

private theorem hDotDaggerInflate_eq :
    T.hDotDaggerInflate = (n / 2 : ℂ) • (1 : R) - (1 / 2 : ℂ) • T.numP := T.sum_fC_fdW

private theorem hDotInflate_eq : T.hDotInflate = (-(n / 2) : ℂ) • (1 : R) + (1 / 2 : ℂ) • T.numQ := by
  rw [hDotInflate, sum_fdC_fW]; module

private theorem delContract_eq : T.delContract = T.numP := by
  simp only [delContract, numP, mul_smul_comm, ← smul_sum, smul_smul]; norm_num

private theorem delBarContract_eq : T.delBarContract = T.numQ := by
  simp only [delBarContract, numQ, mul_smul_comm, ← smul_sum, smul_smul]; norm_num

private theorem delStarInflate_eq : T.delStarInflate = (n : R) - T.numP := by
  simp only [delStarInflate, smul_mul_assoc, ← smul_sum, smul_smul]
  norm_num
  rw [numP, ← sum_one_eq_natCast, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := T.czC_dzW j j
  simp only [↓reduceIte] at h
  exact eq_sub_of_add_eq h

private theorem delBarStarInflate_eq : T.delBarStarInflate = (n : R) - T.numQ := by
  simp only [delBarStarInflate, smul_mul_assoc, ← smul_sum, smul_smul]
  norm_num
  rw [numQ, ← sum_one_eq_natCast, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := T.czcC_dzcW j j
  simp only [↓reduceIte] at h
  exact eq_sub_of_add_eq h

/-- **[BDeSS11, §4, p. 110]**: `∂_X ∧⌋ = 2(∂_z† ∧⌋ − ∂_z ∧⌋) = −∑ eₐ ∧ eₐ • = d⌋`,
`∂_X •⌉ = 2(∂_z† •⌉ − ∂_z •⌉) = −∑ eₐ • eₐ ∧ = d*⌉`, `∂_X ∧⌉ = 2(∂_z† ∧⌉ − ∂_z ∧⌉) = 0`,
`∂_X •⌋ = 2(∂_z† •⌋ − ∂_z •⌋) = 0`. -/
theorem fermionic_recovery :
    (2 : ℂ) • (T.hWedgeDaggerContract - T.hWedgeContract) = T.degreeOp ∧
      (2 : ℂ) • (T.hDotDaggerInflate - T.hDotInflate) = T.codegreeOp ∧
      (2 : ℂ) • (T.hWedgeDaggerInflate - T.hWedgeInflate) = 0 ∧
      (2 : ℂ) • (T.hDotDaggerContract - T.hDotContract) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hWedgeDaggerContract_eq, hWedgeContract_eq, ← T.numP_add_numQ]; module
  · have hc : T.codegreeOp = ((n : ℂ) + n) • (1 : R) - (T.numP + T.numQ) := by
      rw [numP_add_numQ, eq_sub_iff_add_eq, add_comm, T.degreeOp_add_codegreeOp, Algebra.smul_def,
        mul_one, map_add, map_natCast, Nat.cast_add]
    rw [hc, hDotDaggerInflate_eq, hDotInflate_eq]
    module
  · rw [hWedgeDaggerInflate, hWedgeInflate, sub_neg_eq_add, ← sum_add_distrib]
    rw [sum_eq_zero fun j _ => ?_, smul_zero]
    rw [fW, fdW, smul_mul_smul_comm, smul_mul_smul_comm,
      show (1 / 2 : ℂ) * -(1 / 2) = -(1 / 2) * (1 / 2) by ring, ← smul_add, add_comm,
      T.dzW_dzcW_anticomm, smul_zero]
  · rw [hDotDaggerContract, hDotContract, sub_neg_eq_add, ← sum_add_distrib]
    rw [sum_eq_zero fun j _ => ?_, smul_zero]
    rw [fC, fdC, neg_mul, mul_neg, ← neg_add, T.czC_czcC_anticomm, neg_zero]

section Eigen

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (T : FormCalculus (Module.End ℂ M) (n + n))

/-- **[BDeSS11, Proposition 4.6]**: on `𝓔^{p,q}`, `∂_z ∧⌋ = −p/2`, `∂_z† ∧⌋ = q/2`,
`∂_z† •⌉ = (n − p)/2`, `∂_z •⌉ = (−n + q)/2`. -/
theorem proposition_4_6 {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.hWedgeContract F = (-(p : ℂ) / 2) • F ∧ T.hWedgeDaggerContract F = ((q : ℂ) / 2) • F ∧
      T.hDotDaggerInflate F = (((n : ℂ) - p) / 2) • F ∧
      T.hDotInflate F = ((-(n : ℂ) + q) / 2) • F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hWedgeContract_eq, LinearMap.smul_apply, hF.1, smul_smul]; ring_nf
  · rw [hWedgeDaggerContract_eq, LinearMap.smul_apply, hF.2, smul_smul]; ring_nf
  · rw [hDotDaggerInflate_eq, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hF.1,
      one_apply_eq_self, smul_smul, ← sub_smul]; ring_nf
  · rw [hDotInflate_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hF.2,
      one_apply_eq_self, smul_smul, ← add_smul]; ring_nf

/-- **[BDeSS11, §4, pp. 109–110]**: the Kählerian `∂⌋`, `∂ᶜ⌋`, `∂*⌉`, `∂*ᶜ⌉` on `⋀^{p,q}` have the
eigenvalues `p`, `q`, `n − p`, `n − q` (through Table 3, `∂⌋ = −2 ∂_z ∧⌋`, …), and the fermionic
Euler operators `d⌋ = p + q`, `d*⌉ = 2n − (p + q)`. -/
theorem kaehler_eigen {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.delContract F = (p : ℂ) • F ∧ T.delBarContract F = (q : ℂ) • F ∧
      T.delStarInflate F = ((n : ℂ) - p) • F ∧ T.delBarStarInflate F = ((n : ℂ) - q) • F ∧
      T.degreeOp F = ((p : ℂ) + q) • F ∧ T.codegreeOp F = (((n + n : ℕ) : ℂ) - (p + q)) • F := by
  have hd : T.degreeOp F = ((p : ℂ) + q) • F := by
    rw [← numP_add_numQ, LinearMap.add_apply, hF.1, hF.2, add_smul]
  refine ⟨by rw [delContract_eq, hF.1], by rw [delBarContract_eq, hF.2], ?_, ?_, hd, ?_⟩
  · rw [delStarInflate_eq, LinearMap.sub_apply, natCast_apply_eq_smul, hF.1, sub_smul,
      Nat.cast_smul_eq_nsmul]
  · rw [delBarStarInflate_eq, LinearMap.sub_apply, natCast_apply_eq_smul, hF.2, sub_smul,
      Nat.cast_smul_eq_nsmul]
  · rw [← sub_eq_iff_eq_add'.2 T.degreeOp_add_codegreeOp.symm, LinearMap.sub_apply,
      natCast_apply_eq_smul, hd, sub_smul, Nat.cast_smul_eq_nsmul]

end Eigen

omit [Algebra ℂ R] in
/-- **The fermionic `d⌉ = ∑ dxⁱ ∧ ∂_{xᵢ}⌉ = −∑ dxⁱ ∧ dxⁱ ∧` and `d*⌋ = −∑ dxⁱ • ∂_{xᵢ}⌋` vanish**
([BDeSS11, §4, p. 108]). -/
theorem fermionic_zero : ∑ i, T.W i * -T.W i = 0 ∧ ∑ i, -T.C i * T.C i = 0 := by
  simp [T.W_sq, T.C_sq]

/-! ## The Lefschetz operator and its dual (§5) -/

/-- **`Λ = ∑ⱼ eⱼ • e_{n+j} • = ∑ⱼ ∂_{xⱼ}⌋ ∂_{yⱼ}⌋`** ([BDeSS11, Definition 5.4]). -/
def lambdaOp : R := ∑ j, T.C (Fin.castAdd n j) * T.C (Fin.natAdd n j)

/-- **[BDeSS11, Definition 5.2]**: `Ω ∧ = (−2i)∑ 𝔣ⱼ† ∧ 𝔣ⱼ ∧ = 2i ∂_z ∧⌉`. -/
theorem lefschetz_eq_inflate : T.lefschetz = (2 * Complex.I) • T.hWedgeInflate := by
  rw [lefschetz_eq_witt, hWedgeInflate, smul_neg, ← neg_smul]; ring_nf

/-- **[BDeSS11, Definition 5.4]**: `Λ = (−2i)∑ 𝔣ⱼ† • 𝔣ⱼ • = 2i ∂_z •⌋`. -/
theorem lambdaOp_eq_witt :
    T.lambdaOp = (-2 * Complex.I) • ∑ j, T.fdC j * T.fC j ∧
      T.lambdaOp = (2 * Complex.I) • T.hDotContract := by
  have h : T.lambdaOp = (-2 * Complex.I) • ∑ j, T.fdC j * T.fC j := by
    rw [lambdaOp, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [fdC, fC, czcC_eq, czC_eq]
    simp only [mul_neg, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, T.C_sq,
      T.C_anticomm (Fin.natAdd n j) (Fin.castAdd n j) (CliffordGens.natAdd_ne_castAdd j j),
      smul_zero, smul_add, smul_sub, smul_neg, smul_smul]
    herm_scalars
  refine ⟨h, ?_⟩
  rw [h, hDotContract, smul_neg, ← neg_smul]; ring_nf

omit [Algebra ℂ R] in
private theorem W_mul_W_mul_comm (i j a : Fin (n + n)) :
    T.W i * T.W j * T.W a = T.W a * (T.W i * T.W j) := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left (T.W_mul_W_add j a), mul_neg, ← mul_assoc,
    eq_neg_of_add_eq_zero_left (T.W_mul_W_add i a), neg_mul, neg_neg, mul_assoc]

omit [Algebra ℂ R] in
private theorem C_mul_C_mul_comm (i j a : Fin (n + n)) :
    T.C i * T.C j * T.C a = T.C a * (T.C i * T.C j) := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left (T.C_mul_C_add j a), mul_neg, ← mul_assoc,
    eq_neg_of_add_eq_zero_left (T.C_mul_C_add i a), neg_mul, neg_neg, mul_assoc]

omit [Algebra ℂ R] in
private theorem lefschetz_comm_W (a : Fin (n + n)) : T.lefschetz * T.W a = T.W a * T.lefschetz := by
  simp only [lefschetz, sum_mul, mul_sum, W_mul_W_mul_comm]

omit [Algebra ℂ R] in
private theorem lambdaOp_comm_C (a : Fin (n + n)) : T.lambdaOp * T.C a = T.C a * T.lambdaOp := by
  simp only [lambdaOp, sum_mul, mul_sum, C_mul_C_mul_comm]

omit [Algebra ℂ R] in
private theorem lefschetz_comm_D (a : Fin (n + n)) : T.lefschetz * T.D a = T.D a * T.lefschetz := by
  simp only [lefschetz, sum_mul, mul_sum, mul_assoc, T.W_D]
  simp only [← mul_assoc, T.W_D]

omit [Algebra ℂ R] in
private theorem lambdaOp_comm_D (a : Fin (n + n)) : T.lambdaOp * T.D a = T.D a * T.lambdaOp := by
  simp only [lambdaOp, sum_mul, mul_sum, mul_assoc, T.C_D]
  simp only [← mul_assoc, T.C_D]

omit [Algebra ℂ R] in
/-- `[L, ∂_{xₐ}⌋] = ∑ⱼ (δ_{a, n+j} dxⱼ ∧ − δ_{a, j} dyⱼ ∧)`. -/
private theorem lefschetz_comm_C (a : Fin (n + n)) :
    T.lefschetz * T.C a - T.C a * T.lefschetz =
      ∑ j, ((if a = Fin.natAdd n j then T.W (Fin.castAdd n j) else 0) -
        if a = Fin.castAdd n j then T.W (Fin.natAdd n j) else 0) := by
  rw [lefschetz, sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_mul_sub_eq_anticomm, add_comm (T.W _ * T.C a), T.C_W, add_comm (T.W _ * T.C a), T.C_W]
  split_ifs <;> simp_all

omit [Algebra ℂ R] in
/-- `[Λ, dxᵃ ∧] = ∑ⱼ (δ_{a, n+j} ∂_{xⱼ}⌋ − δ_{a, j} ∂_{yⱼ}⌋)`. -/
private theorem lambdaOp_comm_W (a : Fin (n + n)) :
    T.lambdaOp * T.W a - T.W a * T.lambdaOp =
      ∑ j, ((if Fin.natAdd n j = a then T.C (Fin.castAdd n j) else 0) -
        if Fin.castAdd n j = a then T.C (Fin.natAdd n j) else 0) := by
  rw [lambdaOp, sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_mul_sub_eq_anticomm, T.C_W, T.C_W]
  split_ifs <;> simp_all

omit [Algebra ℂ R] in
private theorem lefschetz_comm_C_castAdd (k : Fin n) :
    T.lefschetz * T.C (Fin.castAdd n k) - T.C (Fin.castAdd n k) * T.lefschetz =
      -T.W (Fin.natAdd n k) := by
  rw [lefschetz_comm_C]
  simp only [CliffordGens.castAdd_ne_natAdd, ite_false, zero_sub, CliffordGens.castAdd_eq_castAdd_iff,
    sum_neg_distrib, sum_ite_eq, mem_univ, ite_true]

omit [Algebra ℂ R] in
private theorem lefschetz_comm_C_natAdd (k : Fin n) :
    T.lefschetz * T.C (Fin.natAdd n k) - T.C (Fin.natAdd n k) * T.lefschetz =
      T.W (Fin.castAdd n k) := by
  rw [lefschetz_comm_C]
  simp only [CliffordGens.natAdd_ne_castAdd, ite_false, sub_zero, Fin.natAdd_inj, sum_ite_eq,
    mem_univ, ite_true]

omit [Algebra ℂ R] in
private theorem lambdaOp_comm_W_castAdd (k : Fin n) :
    T.lambdaOp * T.W (Fin.castAdd n k) - T.W (Fin.castAdd n k) * T.lambdaOp =
      -T.C (Fin.natAdd n k) := by
  rw [lambdaOp_comm_W]
  simp only [CliffordGens.natAdd_ne_castAdd, ite_false, zero_sub, CliffordGens.castAdd_eq_castAdd_iff,
    sum_neg_distrib, sum_ite_eq', mem_univ, ite_true]

omit [Algebra ℂ R] in
private theorem lambdaOp_comm_W_natAdd (k : Fin n) :
    T.lambdaOp * T.W (Fin.natAdd n k) - T.W (Fin.natAdd n k) * T.lambdaOp =
      T.C (Fin.castAdd n k) := by
  rw [lambdaOp_comm_W]
  simp only [CliffordGens.castAdd_ne_natAdd, ite_false, sub_zero, Fin.natAdd_inj, sum_ite_eq',
    mem_univ, ite_true]

private theorem lefschetz_comm_contractVec (u : Fin (n + n) → ℂ) :
    T.lefschetz * T.contractVec u - T.contractVec u * T.lefschetz =
      ∑ j, (u (Fin.natAdd n j) • T.W (Fin.castAdd n j) - u (Fin.castAdd n j) • T.W (Fin.natAdd n j)) := by
  rw [contractVec, mul_sum, sum_mul, ← sum_sub_distrib]
  simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, lefschetz_comm_C, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [smul_sub, smul_ite, smul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

private theorem lambdaOp_comm_wedgeVec (u : Fin (n + n) → ℂ) :
    T.lambdaOp * T.wedgeVec u - T.wedgeVec u * T.lambdaOp =
      ∑ j, (u (Fin.natAdd n j) • T.C (Fin.castAdd n j) - u (Fin.castAdd n j) • T.C (Fin.natAdd n j)) := by
  rw [wedgeVec, mul_sum, sum_mul, ← sum_sub_distrib]
  simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, lambdaOp_comm_W, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [smul_sub, smul_ite, smul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]

omit [Algebra ℂ R] in
theorem comm_sum_mul_D {ι : Type*} [Fintype ι] {A : R} (a b : ι → R)
    (hA : ∀ k, A * b k = b k * A) :
    A * ∑ j, a j * b j - (∑ j, a j * b j) * A = ∑ j, (A * a j - a j * A) * b j := by
  simp only [mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_mul, mul_assoc (a j), ← hA, ← mul_assoc, ← mul_assoc]

private theorem lefschetz_comm_derivVec (u : Fin (n + n) → ℂ) :
    T.lefschetz * T.derivVec u = T.derivVec u * T.lefschetz := by
  simp only [derivVec, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, lefschetz_comm_D]

private theorem lambdaOp_comm_derivVec (u : Fin (n + n) → ℂ) :
    T.lambdaOp * T.derivVec u = T.derivVec u * T.lambdaOp := by
  simp only [derivVec, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, lambdaOp_comm_D]

private theorem sum_single_smul (j : Fin n) (c : ℂ) (f : Fin n → R) :
    ∑ k, Pi.single (M := fun _ => ℂ) j c k • f k = c • f j := by
  rw [sum_eq_single j (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same]

/-- `[L, 𝔣ⱼ •] = i 𝔣ⱼ ∧`. -/
private theorem lefschetz_comm_fC (j : Fin n) :
    T.lefschetz * T.fC j - T.fC j * T.lefschetz = Complex.I • T.fW j := by
  rw [fC, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, czC,
    lefschetz_comm_contractVec, pzCoeff]
  simp only [Fin.append_left, Fin.append_right, sum_sub_distrib, sum_single_smul, fW_eq]
  simp only [smul_sub, smul_smul, neg_sub]
  herm_scalars

/-- `[L, 𝔣ⱼ† •] = −i 𝔣ⱼ† ∧`. -/
private theorem lefschetz_comm_fdC (j : Fin n) :
    T.lefschetz * T.fdC j - T.fdC j * T.lefschetz = (-Complex.I) • T.fdW j := by
  rw [fdC, czcC, lefschetz_comm_contractVec, pzcCoeff]
  simp only [Fin.append_left, Fin.append_right, sum_sub_distrib, sum_single_smul, fdW_eq]
  simp only [smul_add, smul_neg, smul_smul]
  herm_scalars

/-- `[Λ, 𝔣ⱼ ∧] = i 𝔣ⱼ •`. -/
private theorem lambdaOp_comm_fW (j : Fin n) :
    T.lambdaOp * T.fW j - T.fW j * T.lambdaOp = Complex.I • T.fC j := by
  rw [fW, mul_smul_comm, smul_mul_assoc, ← smul_sub, dzcW, lambdaOp_comm_wedgeVec, dzcCoeff]
  simp only [Fin.append_left, Fin.append_right, sum_sub_distrib, sum_single_smul, fC_eq]
  simp only [smul_sub, smul_neg, smul_smul]
  herm_scalars

/-- `[Λ, 𝔣ⱼ† ∧] = −i 𝔣ⱼ† •`. -/
private theorem lambdaOp_comm_fdW (j : Fin n) :
    T.lambdaOp * T.fdW j - T.fdW j * T.lambdaOp = (-Complex.I) • T.fdC j := by
  rw [fdW, mul_smul_comm, smul_mul_assoc, ← smul_sub, dzW, lambdaOp_comm_wedgeVec, dzCoeff]
  simp only [Fin.append_left, Fin.append_right, sum_sub_distrib, sum_single_smul, fdC_eq]
  simp only [smul_sub, smul_add, smul_neg, smul_smul]
  herm_scalars

/-- **[BDeSS11, Proposition 5.3]**: `[L, ∂_X ∧] = 0`, `[L, ∂_X •] = −∂_{X|} ∧`;
`[L, ∂_z† ∧] = [L, ∂_z ∧] = 0`; `[L, ∂_z† •] = i ∂_z† ∧`, `[L, ∂_z •] = −i ∂_z ∧`. -/
theorem proposition_5_3 :
    (T.lefschetz * T.d - T.d * T.lefschetz = 0 ∧
        T.lefschetz * T.dStar - T.dStar * T.lefschetz = -T.dTw) ∧
      (T.lefschetz * T.hWedgeDagger - T.hWedgeDagger * T.lefschetz = 0 ∧
        T.lefschetz * T.hWedge - T.hWedge * T.lefschetz = 0) ∧
      (T.lefschetz * T.hDotDagger - T.hDotDagger * T.lefschetz = Complex.I • T.hWedgeDagger ∧
        T.lefschetz * T.hDot - T.hDot * T.lefschetz = (-Complex.I) • T.hWedge) := by
  have hW : ∀ u, T.lefschetz * T.wedgeVec u = T.wedgeVec u * T.lefschetz := fun u => by
    simp only [wedgeVec, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, lefschetz_comm_W]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [d, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_assoc, lefschetz_comm_W, mul_assoc, lefschetz_comm_D, mul_assoc, sub_self]
  · rw [dStar, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub,
      comm_sum_mul_D _ _ fun i => T.lefschetz_comm_D i, Fin.sum_univ_add, ← sum_add_distrib, dTw]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [lefschetz_comm_C_castAdd, lefschetz_comm_C_natAdd, neg_mul]; abel
  · simp only [hWedgeDagger, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_eq_zero fun j _ => ?_
    have h1 : T.lefschetz * T.fW j = T.fW j * T.lefschetz := by
      rw [fW, mul_smul_comm, smul_mul_assoc, dzcW, hW]
    rw [sub_eq_zero, ← mul_assoc, h1, mul_assoc, show T.lefschetz * T.Dzc j = T.Dzc j * T.lefschetz
      from T.lefschetz_comm_derivVec _, mul_assoc]
  · simp only [hWedge, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_eq_zero fun j _ => ?_
    have h1 : T.lefschetz * T.fdW j = T.fdW j * T.lefschetz := by
      rw [fdW, mul_smul_comm, smul_mul_assoc, dzW, hW]
    rw [sub_eq_zero, ← mul_assoc, h1, mul_assoc, show T.lefschetz * T.Dz j = T.Dz j * T.lefschetz
      from T.lefschetz_comm_derivVec _, mul_assoc]
  · rw [hDotDagger, hWedgeDagger, comm_sum_mul_D _ T.Dzc (fun k => T.lefschetz_comm_derivVec _),
      smul_sum]
    exact sum_congr rfl fun j _ => by rw [lefschetz_comm_fC, smul_mul_assoc]
  · rw [hDot, hWedge, comm_sum_mul_D _ T.Dz (fun k => T.lefschetz_comm_derivVec _), smul_sum]
    exact sum_congr rfl fun j _ => by rw [lefschetz_comm_fdC, smul_mul_assoc]

/-- **[BDeSS11, Proposition 5.5]**: `[Λ, ∂_X ∧] = −∂_{X|} •`, `[Λ, ∂_X •] = 0`;
`[Λ, ∂_z† ∧] = i ∂_z† •`, `[Λ, ∂_z ∧] = −i ∂_z •`; `[Λ, ∂_z† •] = [Λ, ∂_z •] = 0`. -/
theorem proposition_5_5 :
    (T.lambdaOp * T.d - T.d * T.lambdaOp = -T.dStarTw ∧
        T.lambdaOp * T.dStar - T.dStar * T.lambdaOp = 0) ∧
      (T.lambdaOp * T.hWedgeDagger - T.hWedgeDagger * T.lambdaOp = Complex.I • T.hDotDagger ∧
        T.lambdaOp * T.hWedge - T.hWedge * T.lambdaOp = (-Complex.I) • T.hDot) ∧
      (T.lambdaOp * T.hDotDagger - T.hDotDagger * T.lambdaOp = 0 ∧
        T.lambdaOp * T.hDot - T.hDot * T.lambdaOp = 0) := by
  have hC : ∀ u, T.lambdaOp * T.contractVec u = T.contractVec u * T.lambdaOp := fun u => by
    simp only [contractVec, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, lambdaOp_comm_C]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [d, comm_sum_mul_D _ _ fun i => T.lambdaOp_comm_D i, Fin.sum_univ_add, ← sum_add_distrib,
      dStarTw, neg_neg]
    refine sum_congr rfl fun j _ => ?_
    rw [lambdaOp_comm_W_castAdd, lambdaOp_comm_W_natAdd, neg_mul]; abel
  · rw [dStar, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub,
      comm_sum_mul_D _ _ fun i => T.lambdaOp_comm_D i, sum_eq_zero, neg_zero]
    intro i _
    rw [show T.lambdaOp * T.C i - T.C i * T.lambdaOp = 0 by rw [lambdaOp_comm_C, sub_self], zero_mul]
  · rw [hWedgeDagger, hDotDagger, comm_sum_mul_D _ T.Dzc (fun k => T.lambdaOp_comm_derivVec _),
      smul_sum]
    exact sum_congr rfl fun j _ => by rw [lambdaOp_comm_fW, smul_mul_assoc]
  · rw [hWedge, hDot, comm_sum_mul_D _ T.Dz (fun k => T.lambdaOp_comm_derivVec _), smul_sum]
    exact sum_congr rfl fun j _ => by rw [lambdaOp_comm_fdW, smul_mul_assoc]
  · rw [hDotDagger, comm_sum_mul_D _ T.Dzc (fun k => T.lambdaOp_comm_derivVec _)]
    refine sum_eq_zero fun j _ => ?_
    rw [fC, czC, mul_neg, neg_mul, hC, sub_neg_eq_add, neg_add_cancel, zero_mul]
  · rw [hDot, comm_sum_mul_D _ T.Dz (fun k => T.lambdaOp_comm_derivVec _)]
    refine sum_eq_zero fun j _ => ?_
    rw [fdC, czcC, hC, sub_self, zero_mul]

/-- **The operator `H = n − 2(∂_z† ∧⌋ − ∂_z ∧⌋) = n − d⌋`** ([BDeSS11, §5]). -/
def hOp : R := (n : R) - (2 : ℂ) • (T.hWedgeDaggerContract - T.hWedgeContract)

theorem hOp_eq : T.hOp = (n : R) - T.degreeOp := by
  rw [hOp, (T.fermionic_recovery).1]

/-- **[BDeSS11, Proposition 5.6]**: `[L, Λ] = n − d⌋`. -/
theorem lefschetz_comm_lambdaOp : T.lefschetz * T.lambdaOp - T.lambdaOp * T.lefschetz = T.hOp := by
  rw [hOp_eq, lambdaOp, mul_sum, sum_mul, ← sum_sub_distrib, degreeOp, Fin.sum_univ_add,
    ← sum_add_distrib, ← sum_one_eq_natCast, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e : T.lefschetz * (T.C (Fin.castAdd n j) * T.C (Fin.natAdd n j)) -
      T.C (Fin.castAdd n j) * T.C (Fin.natAdd n j) * T.lefschetz =
      (T.lefschetz * T.C (Fin.castAdd n j) - T.C (Fin.castAdd n j) * T.lefschetz) *
        T.C (Fin.natAdd n j) + T.C (Fin.castAdd n j) *
          (T.lefschetz * T.C (Fin.natAdd n j) - T.C (Fin.natAdd n j) * T.lefschetz) := by
    noncomm_ring
  rw [e, lefschetz_comm_C_castAdd, lefschetz_comm_C_natAdd, T.C_mul_W_self, neg_mul]
  abel

omit [Algebra ℂ R] in
private theorem degreeOp_mul_C (a : Fin (n + n)) : T.degreeOp * T.C a = T.C a * T.degreeOp - T.C a := by
  rw [degreeOp_eq_sum_numOp, sum_mul, mul_sum, ← sum_erase_add _ _ (mem_univ a),
    ← sum_erase_add _ _ (mem_univ a), numOp_mul_C_self, add_zero, add_sub_assoc, C_mul_numOp_self,
    sub_self, add_zero]
  exact sum_congr rfl fun i hi => T.numOp_mul_C_of_ne (ne_of_mem_erase hi)

omit [Algebra ℂ R] in
private theorem degreeOp_mul_W (a : Fin (n + n)) : T.degreeOp * T.W a = T.W a * T.degreeOp + T.W a := by
  rw [degreeOp_eq_sum_numOp, sum_mul, mul_sum, ← sum_erase_add _ _ (mem_univ a),
    ← sum_erase_add _ _ (mem_univ a), numOp_mul_W_self, W_mul_numOp_self, add_zero]
  rw [sum_congr rfl fun i hi => T.numOp_mul_W_of_ne (ne_of_mem_erase hi)]

private theorem degreeOp_mul_lambdaOp : T.degreeOp * T.lambdaOp = T.lambdaOp * T.degreeOp - (2 : ℂ) • T.lambdaOp := by
  rw [lambdaOp, mul_sum, sum_mul, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, degreeOp_mul_C, sub_mul, mul_assoc, degreeOp_mul_C]
  simp only [mul_sub, two_smul, ← mul_assoc]; abel

private theorem degreeOp_mul_lefschetz :
    T.degreeOp * T.lefschetz = T.lefschetz * T.degreeOp + (2 : ℂ) • T.lefschetz := by
  rw [lefschetz, mul_sum, sum_mul, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, degreeOp_mul_W, add_mul, mul_assoc, degreeOp_mul_W]
  simp only [mul_add, two_smul, ← mul_assoc]; abel

/-- **[BDeSS11, Proposition 5.7]**: `[L, Λ] = H`, `[H, Λ] = 2Λ`, `[H, L] = −2L`. -/
theorem proposition_5_7 :
    T.lefschetz * T.lambdaOp - T.lambdaOp * T.lefschetz = T.hOp ∧
      T.hOp * T.lambdaOp - T.lambdaOp * T.hOp = (2 : ℂ) • T.lambdaOp ∧
      T.hOp * T.lefschetz - T.lefschetz * T.hOp = (-2 : ℂ) • T.lefschetz := by
  have hc : ∀ x : R, (n : R) * x = x * (n : R) := fun x => Nat.cast_comm n x
  refine ⟨T.lefschetz_comm_lambdaOp, ?_, ?_⟩
  · rw [hOp_eq, sub_mul, mul_sub, hc, degreeOp_mul_lambdaOp]; abel
  · rw [hOp_eq, sub_mul, mul_sub, hc, degreeOp_mul_lefschetz, neg_smul, two_smul]; abel

section Sl2

attribute [local instance 100] LieRing.ofAssociativeRing

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (T : FormCalculus (Module.End ℂ M) (n + n))

/-- **`[L, Λ] F^{p,q} = (n − p − q) F^{p,q}`** ([BDeSS11, Proposition 5.6]), and
`H[∑ F^{p,q}] = ∑ (n − p − q) F^{p,q}`. -/
theorem proposition_5_6 {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    (T.lefschetz * T.lambdaOp - T.lambdaOp * T.lefschetz) F = ((n : ℂ) - p - q) • F := by
  rw [lefschetz_comm_lambdaOp, hOp_eq, LinearMap.sub_apply, natCast_apply_eq_smul,
    ← numP_add_numQ, LinearMap.add_apply, hF.1, hF.2, ← Nat.cast_smul_eq_nsmul ℂ, sub_smul,
    sub_smul]
  abel

theorem hOp_sum {ι : Type*} (s : Finset ι) (p q : ι → ℤ) (F : ι → M)
    (hF : ∀ i, T.IsBidegree (p i) (q i) (F i)) :
    T.hOp (∑ i ∈ s, F i) = ∑ i ∈ s, ((n : ℂ) - p i - q i) • F i := by
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← proposition_5_6 T (hF i), lefschetz_comm_lambdaOp]

/-- **[BDeSS11, Proposition 5.7]**: with a vacuum `ψ ≠ 0` (`∂_{xᵢ}⌋ψ = 0`) and `n ≥ 1`, `(H, Λ, −L)`
is an `𝔰𝔩(2)`-triple. -/
theorem isSl2Triple {ψ : M} (hC : ∀ i, T.C i ψ = 0) (hψ : ψ ≠ 0) (hn : n ≠ 0) :
    IsSl2Triple T.hOp T.lambdaOp (-T.lefschetz) := by
  obtain ⟨h1, h2, h3⟩ := T.proposition_5_7
  refine ⟨fun h => hψ ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun L : Module.End ℂ M => L ψ) h
    simp only [hOp_eq, LinearMap.sub_apply, natCast_apply_eq_smul, degreeOp, LinearMap.sum_apply,
      mul_apply_eq_comp, hC, map_zero, sum_const_zero, sub_zero, LinearMap.zero_apply] at this
    rw [← Nat.cast_smul_eq_nsmul ℂ] at this
    exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hn)
  · rw [LieRing.of_associative_ring_bracket, mul_neg, neg_mul, sub_neg_eq_add, ← h1]; abel
  · rw [LieRing.of_associative_ring_bracket, h2, two_smul, two_smul]
  · rw [LieRing.of_associative_ring_bracket, mul_neg, neg_mul, sub_neg_eq_add,
      show -(T.hOp * T.lefschetz) + T.lefschetz * T.hOp =
        -(T.hOp * T.lefschetz - T.lefschetz * T.hOp) by abel, h3, neg_smul, neg_neg, two_smul,
      two_smul, neg_add, neg_neg]

end Sl2

end FormCalculus

end ClassicalAnalysis

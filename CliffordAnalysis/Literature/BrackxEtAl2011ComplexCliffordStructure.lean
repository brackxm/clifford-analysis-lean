/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.ComplexCliffordSplitting

/-!
# [BDeSS11b]: On the structure of complex Clifford algebra

F. Brackx, H. De Schepper and V. Souček, "On the structure of complex Clifford algebra," *Advances
in Applied Clifford Algebras* **21**(3) (2011), 477–492, doi:10.1007/s00006-010-0270-4
(bibliographic data from Crossref). Read on the authors' preprint PDF of 2010-03-04 (17 pp., its
pages cited; the LaTeX source in the corpus is the same text). §1 (pp. 1–3): introduction. §2 (pp.
3–7): `ℂ_{2n}`, the Witt basis, the Grassmann splitting `⋀^{p,q}_{2n}`, Figure 1. §3 (pp. 7–11):
Lemma 3.1, the spinor spaces, `β`, `βᶜ`, `ω`, Lemma 3.2, Corollary 3.3, Lemma 3.4, Corollary 3.5,
the homogeneous parts and their exact sequences, the cells `𝕌^{(s,v)}`, Figure 2. §4 (pp. 11–13):
Definition 4.1, Lemmas 4.2–4.3, Proposition 4.4, `ℂ^{(j)}_{2n}`, `𝔸^{(j)}_{2n}` and their
coincidence. §5 (pp. 13–14): Definition 5.1, Propositions 5.2–5.3, `𝔹^{(k)}_{2n}`. §6 (pp. 14–15):
`ℂ^{(j,k)}_{2n}`.

The setting: `ℂ_{2n} = ℂ ⊗ Cl_{0,n+n}` with the generators `complexEucGens (n + n)` (`𝔈`); the
statements that use only the Witt relations are stated for any anticommuting square roots of `−1`
(`CliffordGens`, `𝔊`). `Iⱼ = 𝔣ⱼ𝔣ⱼ†`, `Kⱼ = 𝔣ⱼ†𝔣ⱼ` are `wittIdem`, `dualWittIdem`; `β = ∑ Kⱼ`, `βᶜ =
∑ Iⱼ` are `spinElt`, `spinEltC`; `ω = Ω/(2i)` with `Ω = ∑ eⱼe_{n+j}` (`fundForm`); `𝒥`, `𝒦` are
`derivJ`, `squeezeK`; `λ†` is `complexCliffordConj`.

Where the formal statement departs from the paper:

* the Grassmann vector `𝔣†_{j₁} ∧ ⋯ ∧ 𝔣†_{jₚ} ∧ 𝔣_{k₁} ∧ ⋯ ∧ 𝔣_{k_q}` is, up to its sign, the
  ordered product over `j` of `1`, `𝔣ⱼ†`, `𝔣ⱼ` or `𝔣ⱼ† ∧ 𝔣ⱼ` (`grassmannVec`), as in [BDeSS11]:
  factors of different indices commute or anticommute, so the wedge of the vectors is their product
  regrouped by index; the spans `⋀^{p,q}_{2n}` (`grassmannPart`) do not see the sign;
* a spinor space `𝕊_{{j₁,…,j_t}{k₁,…,k_s}}` is indexed by the set `A = {j₁, …, j_t}` of its `I`'s
  (its `K`'s are `Aᶜ`, so `s = |Aᶜ|`, and `v = |A|` for `𝕋_A`); the factors of `P_A` stand in the
  order of `j` (they commute);
* the direct sums `⊕` are internal direct sums (`DirectSum.IsInternal`), or sups of the members of
  an independent family; "`2ⁿ` isomorphic copies of spinor space" is read as: the `2ⁿ` spaces `𝕊_A`
  all have dimension `2ⁿ` (right multiplication by `𝔣ⱼ + 𝔣ⱼ†` maps `𝕊_A` onto `𝕊_{A ∆ {j}}`);
* the exact sequences of §3 are read as: `𝔣ⱼ` maps `𝕊_A^{(v)}` to `𝕊_A^{(v+1)}` and kills
  `𝕊_A^{(n)}`, `𝔣ⱼ†` maps `𝕊_A^{(v+1)}` to `𝕊_A^{(v)}` and kills `𝕊_A^{(0)}`, and the kernel of each
  is the image of the previous one, `𝔣ⱼ` being injective on `𝕊_A^{(0)}` (likewise for the right
  multiplication on `𝕋_A^{(s)}`); those of §2 likewise, with `x ∧ λ = ½(xλ + λ̃x)`,
  `x • λ = ½(xλ − λ̃x)` (`wedgeOp`, `dotOp`, `λ̃` the main involution `complexInvolute`), the
  outer and inner products of a vector with an `r`-vector; the mirror symmetry
  `(⋀^{p,q})† = ⋀^{q,p}` is read elementwise;
* p. 12 writes `𝕌^{(s,v)} = 𝕊^{(v)} ∩ 𝕋^{(s)}` against the definition `𝕊^{(s)} ∩ 𝕋^{(v)}` of p. 10;
  its computation of `𝒥` uses the definition and is symmetric in `s`, `v`; "in each `ℂ^{(j)}` with
  `k` fixed" (p. 14) is read `𝔹^{(k)}`; `ℂ^{(j)} = ⊕_{q−p=j} ⋀^{p,q}` is the `𝒥`-eigenspace in
  `ℂ_{2n}`, where the Grassmann vectors span;
* `𝒦` is the library's `[ℒ, ℒᶜ]` of [BDeSES08c]; `definition_5_1` states that it is `{ω, λ}`;
* the `n = 2` example of p. 13 is stated as span equalities (`exampleCells`, `exampleGrassmann`),
  `f₁† ∧ f₂† ∧ f₁ ∧ f₂` read as the product `(f₁† ∧ f₁)(f₂† ∧ f₂)` (equal up to sign); the figures
  and the comparison with Michelsohn's `Cℓ^{p,q}` (p. 14, an identification with the spaces of
  another paper) illustrate and make no claim of their own.

The section *Errata* states the printed form the library refutes:
`ℂ^{(j,k)}_{2n} = {μ : ωμ = ½(j + k)μ, μω = ½(j − k)μ}` (p. 14; it is `½(k − j)`: `I ∈ ℂ^{(0,n)}`
and `Iω = (n/2) I`).

This file is [BDeSS11b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis Finset

open scoped TensorProduct

namespace CliffordAnalysis.BDeSS11b

/-! ## The Witt relations -/

section Clifford

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- **[BDeSS11b, Lemma 3.2], p. 9**: the spinor space `𝕊_A` consists of eigenvectors of `β` acting
from the right, with eigenvalue `s = |Aᶜ|`. -/
theorem lemma_3_2 (𝔊 : CliffordGens A (n + n)) {B : Finset (Fin n)} {x : A}
    (hx : x ∈ 𝔊.spinorSpace B) : x * 𝔊.spinElt = ((Bᶜ.card : ℕ) : ℂ) • x :=
  𝔊.mul_spinElt_of_mem_spinorSpace hx

/-- **[BDeSS11b, §3], pp. 8–9**: `ℂ_{2n} = ⊕_A ℂ_{2n} P_A`, `∑_A P_A = 1`; `β = ∑ⱼ Kⱼ = n/2 − ω`,
`βᶜ = ∑ⱼ Iⱼ = n/2 + ω = n − β`. -/
theorem section_3_spinor (𝔊 : CliffordGens A (n + n)) :
    ∑ B, 𝔊.spinorIdem B = 1 ∧ DirectSum.IsInternal 𝔊.spinorSpace ∧
      𝔊.spinElt = ∑ j, 𝔊.dualWittIdem j ∧ 𝔊.spinEltC = ∑ j, 𝔊.wittIdem j ∧
      ((1 / (2 * Complex.I)) • 𝔊.fundForm = ((n : ℂ) / 2) • (1 : A) - 𝔊.spinElt ∧
        (1 / (2 * Complex.I)) • 𝔊.fundForm = 𝔊.spinEltC - ((n : ℂ) / 2) • (1 : A)) ∧
      𝔊.spinEltC = (n : A) - 𝔊.spinElt :=
  ⟨𝔊.sum_spinorIdem, 𝔊.isInternal_spinorSpace, 𝔊.spinElt_eq_sum, 𝔊.spinEltC_eq_sum,
    𝔊.fundForm_div n rfl, 𝔊.spinEltC_eq⟩

/-- **[BDeSS11b, Corollary 3.3], p. 9**: for each `s` there are `C(n, s)` spinor spaces with
eigenvalue `s`, and their direct sum `𝕊^{(s)}` is the eigenspace of `β` acting from the right. -/
theorem corollary_3_3 (𝔊 : CliffordGens A (n + n)) :
    (∀ s, (univ.filter fun B : Finset (Fin n) => Bᶜ.card = s).card = n.choose s) ∧
      iSupIndep 𝔊.spinorSpace ∧
      ∀ (s : ℕ) (x : A), x ∈ 𝔊.spinorPart s ↔ x * 𝔊.spinElt = (s : ℂ) • x :=
  ⟨CliffordGens.card_filter_card_compl_eq, 𝔊.isInternal_spinorSpace.submodule_iSupIndep,
    𝔊.mem_spinorPart_iff⟩

/-- **[BDeSS11b, Lemma 3.4], p. 9**: the dual spinor space `𝕋_A` consists of eigenvectors of `βᶜ`
acting from the left, with eigenvalue `v = |A|`. -/
theorem lemma_3_4 (𝔊 : CliffordGens A (n + n)) {B : Finset (Fin n)} {x : A}
    (hx : x ∈ 𝔊.dualSpinorSpace B) : 𝔊.spinEltC * x = ((B.card : ℕ) : ℂ) • x :=
  𝔊.spinEltC_mul_of_mem_dualSpinorSpace hx

/-- **[BDeSS11b, §3], p. 9**: `ℂ_{2n} = ⊕_A P_A ℂ_{2n}`. -/
theorem section_3_dual_spinor (𝔊 : CliffordGens A (n + n)) :
    DirectSum.IsInternal 𝔊.dualSpinorSpace :=
  𝔊.isInternal_dualSpinorSpace

/-- **[BDeSS11b, Corollary 3.5], p. 9**: for each `v` there are `C(n, v)` dual spinor spaces with
eigenvalue `v`, and their direct sum `𝕋^{(v)}` is the eigenspace of `βᶜ` acting from the left. -/
theorem corollary_3_5 (𝔊 : CliffordGens A (n + n)) :
    (∀ v, (univ.filter fun B : Finset (Fin n) => B.card = v).card = n.choose v) ∧
      iSupIndep 𝔊.dualSpinorSpace ∧
      ∀ (v : ℕ) (x : A), x ∈ 𝔊.dualSpinorPart v ↔ 𝔊.spinEltC * x = (v : ℂ) • x :=
  ⟨CliffordGens.card_filter_card_eq, 𝔊.isInternal_dualSpinorSpace.submodule_iSupIndep,
    𝔊.mem_dualSpinorPart_iff⟩

/-- **[BDeSS11b, §3], p. 10**: the exact sequences of the left multiplications by `𝔣ⱼ`, `𝔣ⱼ†` on
the homogeneous parts `𝕊_A^{(v)} = 𝕊_A ∩ 𝕋^{(v)}` of a spinor space. -/
theorem section_3_exact_spinor (𝔊 : CliffordGens A (n + n)) :
    (∀ {B : Finset (Fin n)} {v : ℕ} {x : A}, x ∈ 𝔊.spinorHomPart B v → ∀ j,
      𝔊.witt j * x ∈ 𝔊.spinorHomPart B (v + 1)) ∧
    (∀ {B : Finset (Fin n)} {v : ℕ} {x : A}, x ∈ 𝔊.spinorHomPart B (v + 1) → ∀ j,
      𝔊.wittDagger j * x ∈ 𝔊.spinorHomPart B v) ∧
    (∀ {B : Finset (Fin n)} {x : A}, x ∈ 𝔊.spinorHomPart B 0 → ∀ j, 𝔊.wittDagger j * x = 0) ∧
    (∀ {B : Finset (Fin n)} {x : A}, x ∈ 𝔊.spinorHomPart B n → ∀ j, 𝔊.witt j * x = 0) ∧
    (∀ {B : Finset (Fin n)} {v : ℕ} {x : A}, x ∈ 𝔊.spinorHomPart B (v + 1) → ∀ j,
      𝔊.witt j * x = 0 → ∃ y ∈ 𝔊.spinorHomPart B v, 𝔊.witt j * y = x) ∧
    (∀ {B : Finset (Fin n)} {x : A}, x ∈ 𝔊.spinorHomPart B 0 → ∀ j, 𝔊.witt j * x = 0 → x = 0) ∧
    (∀ {B : Finset (Fin n)} {v : ℕ} {x : A}, x ∈ 𝔊.spinorHomPart B v → ∀ j,
      𝔊.wittDagger j * x = 0 → ∃ y ∈ 𝔊.spinorHomPart B (v + 1), 𝔊.wittDagger j * y = x) :=
  ⟨𝔊.witt_mul_mem_spinorHomPart, 𝔊.wittDagger_mul_mem_spinorHomPart,
    𝔊.wittDagger_mul_eq_zero_of_mem, 𝔊.witt_mul_eq_zero_of_mem, 𝔊.exists_witt_mul_eq,
    𝔊.eq_zero_of_witt_mul_eq_zero, 𝔊.exists_wittDagger_mul_eq⟩

/-- **[BDeSS11b, §3], p. 10**: the exact sequences of the right multiplications by `𝔣ⱼ`, `𝔣ⱼ†` on
the homogeneous parts `𝕋_A^{(s)} = 𝕋_A ∩ 𝕊^{(s)}` of a dual spinor space. -/
theorem section_3_exact_dual_spinor (𝔊 : CliffordGens A (n + n)) :
    (∀ {B : Finset (Fin n)} {s : ℕ} {x : A}, x ∈ 𝔊.dualSpinorHomPart B s → ∀ j,
      x * 𝔊.witt j ∈ 𝔊.dualSpinorHomPart B (s + 1)) ∧
    (∀ {B : Finset (Fin n)} {s : ℕ} {x : A}, x ∈ 𝔊.dualSpinorHomPart B (s + 1) → ∀ j,
      x * 𝔊.wittDagger j ∈ 𝔊.dualSpinorHomPart B s) ∧
    (∀ {B : Finset (Fin n)} {x : A}, x ∈ 𝔊.dualSpinorHomPart B 0 → ∀ j, x * 𝔊.wittDagger j = 0) ∧
    (∀ {B : Finset (Fin n)} {x : A}, x ∈ 𝔊.dualSpinorHomPart B n → ∀ j, x * 𝔊.witt j = 0) ∧
    (∀ {B : Finset (Fin n)} {s : ℕ} {x : A}, x ∈ 𝔊.dualSpinorHomPart B (s + 1) → ∀ j,
      x * 𝔊.witt j = 0 → ∃ y ∈ 𝔊.dualSpinorHomPart B s, y * 𝔊.witt j = x) ∧
    (∀ {B : Finset (Fin n)} {x : A}, x ∈ 𝔊.dualSpinorHomPart B 0 → ∀ j, x * 𝔊.witt j = 0 → x = 0) ∧
    (∀ {B : Finset (Fin n)} {s : ℕ} {x : A}, x ∈ 𝔊.dualSpinorHomPart B s → ∀ j,
      x * 𝔊.wittDagger j = 0 → ∃ y ∈ 𝔊.dualSpinorHomPart B (s + 1), y * 𝔊.wittDagger j = x) :=
  ⟨𝔊.mul_witt_mem_dualSpinorHomPart, 𝔊.mul_wittDagger_mem_dualSpinorHomPart,
    𝔊.mul_wittDagger_eq_zero_of_mem, 𝔊.mul_witt_eq_zero_of_mem, 𝔊.exists_mul_witt_eq,
    𝔊.eq_zero_of_mul_witt_eq_zero, 𝔊.exists_mul_wittDagger_eq⟩

/-- **[BDeSS11b, §3], p. 10**: `𝕌^{(s,v)} = 𝕊^{(s)} ∩ 𝕋^{(v)}`, the joint eigenspace of `β` from
the right and `βᶜ` from the left, and `ℂ_{2n} = ⊕_{s=0}^n ⊕_{v=0}^n 𝕌^{(s,v)}`. -/
theorem section_3_cells (𝔊 : CliffordGens A (n + n)) :
    (∀ (s v : ℕ) (x : A), x ∈ 𝔊.spinorCell s v ↔
      x * 𝔊.spinElt = (s : ℂ) • x ∧ 𝔊.spinEltC * x = (v : ℂ) • x) ∧
      DirectSum.IsInternal fun sv : Fin (n + 1) × Fin (n + 1) => 𝔊.spinorCell sv.1 sv.2 :=
  ⟨𝔊.mem_spinorCell_iff, 𝔊.isInternal_spinorCell⟩

/-- **[BDeSS11b, Definition 4.1], p. 11**: `𝒥[λ] = [ω, λ]`, and
`𝒥[λ] = [βᶜ, λ] = [λ, β] = βᶜλ + λβ − nλ`. -/
theorem definition_4_1 (𝔊 : CliffordGens A (n + n)) (x : A) :
    𝔊.derivJ x = (1 / (2 * Complex.I)) • 𝔊.fundForm * x - x * ((1 / (2 * Complex.I)) • 𝔊.fundForm) ∧
      𝔊.derivJ x = 𝔊.spinEltC * x - x * 𝔊.spinEltC ∧ 𝔊.derivJ x = x * 𝔊.spinElt - 𝔊.spinElt * x ∧
      𝔊.derivJ x = 𝔊.spinEltC * x + x * 𝔊.spinElt - (n : A) * x :=
  𝔊.derivJ_eq_fundForm x

/-- **[BDeSS11b, Lemma 4.2], p. 11**: `𝒥` is a derivation. -/
theorem lemma_4_2 (𝔊 : CliffordGens A (n + n)) (x y : A) :
    𝔊.derivJ (x * y) = 𝔊.derivJ x * y + x * 𝔊.derivJ y :=
  𝔊.derivJ_mul x y

/-- **[BDeSS11b, Lemma 4.3], p. 11**: `𝒥[𝔣ⱼ] = 𝔣ⱼ`, `𝒥[𝔣ⱼ†] = −𝔣ⱼ†`. -/
theorem lemma_4_3 (𝔊 : CliffordGens A (n + n)) (j : Fin n) :
    𝔊.derivJ (𝔊.witt j) = 𝔊.witt j ∧ 𝔊.derivJ (𝔊.wittDagger j) = -𝔊.wittDagger j :=
  ⟨𝔊.derivJ_witt j, 𝔊.derivJ_wittDagger j⟩

/-- **[BDeSS11b, Proposition 4.4], p. 11**: `𝒥` acts on the basis vector `𝔣†_A ∧ 𝔣_B` of
`⋀^{p,q}_{2n}` as `q − p`; so `⋀^{p,q}_{2n}` lies in the eigenspace with eigenvalue `q − p`. -/
theorem proposition_4_4 (𝔊 : CliffordGens A (n + n)) :
    (∀ B C : Finset (Fin n),
      𝔊.derivJ (𝔊.grassmannVec B C) = ((C.card : ℂ) - B.card) • 𝔊.grassmannVec B C) ∧
      ∀ p q : ℕ, 𝔊.grassmannPart p q ≤ Module.End.eigenspace 𝔊.derivJ ((q : ℂ) - p) :=
  ⟨𝔊.derivJ_grassmannVec, 𝔊.grassmannPart_le_eigenspace⟩

/-- **[BDeSS11b, §4], p. 12**: `𝒥[μ] = (v + s − n)μ` on `𝕌^{(s,v)}`, and
`𝔸^{(j)}_{2n} = ⊕_{v+s=j+n} 𝕌^{(s,v)}` is the eigenspace of `𝒥` with eigenvalue `j`. -/
theorem section_4_cells (𝔊 : CliffordGens A (n + n)) :
    (∀ {s v : ℕ} {x : A}, x ∈ 𝔊.spinorCell s v → 𝔊.derivJ x = ((v : ℂ) + s - n) • x) ∧
      ∀ (j : ℤ) (x : A), x ∈ 𝔊.jSpace j ↔ 𝔊.derivJ x = (j : ℂ) • x :=
  ⟨𝔊.derivJ_of_mem_spinorCell, 𝔊.mem_jSpace_iff⟩

/-- **[BDeSS11b, Definition 5.1], p. 13**: `𝒦[λ] = {ω, λ}`, and
`𝒦[λ] = βᶜλ − λβ = nλ − {β, λ} = {βᶜ, λ} − nλ`. -/
theorem definition_5_1 (𝔊 : CliffordGens A (n + n)) (x : A) :
    𝔊.squeezeK x =
        (1 / (2 * Complex.I)) • 𝔊.fundForm * x + x * ((1 / (2 * Complex.I)) • 𝔊.fundForm) ∧
      𝔊.squeezeK x = 𝔊.spinEltC * x - x * 𝔊.spinElt ∧
      𝔊.squeezeK x = (n : A) * x - (𝔊.spinElt * x + x * 𝔊.spinElt) ∧
      𝔊.squeezeK x = 𝔊.spinEltC * x + x * 𝔊.spinEltC - (n : A) * x :=
  𝔊.squeezeK_eq_fundForm x

/-- **[BDeSS11b, Proposition 5.2], p. 13**: `𝒦[λμ] = 𝒦[λ]μ − λ𝒥[μ] = 𝒥[λ]μ + λ𝒦[μ]`. -/
theorem proposition_5_2 (𝔊 : CliffordGens A (n + n)) (x y : A) :
    𝔊.squeezeK (x * y) = 𝔊.squeezeK x * y - x * 𝔊.derivJ y ∧
      𝔊.squeezeK (x * y) = 𝔊.derivJ x * y + x * 𝔊.squeezeK y :=
  𝔊.squeezeK_mul x y

/-- **[BDeSS11b, §5], p. 13**: `𝒦[μ] = (v − s)μ` on `𝕌^{(s,v)}`, and
`𝔹^{(k)}_{2n} = ⊕_{v−s=k} 𝕌^{(s,v)}` is the eigenspace of `𝒦` with eigenvalue `k`. -/
theorem section_5_cells (𝔊 : CliffordGens A (n + n)) :
    (∀ {s v : ℕ} {x : A}, x ∈ 𝔊.spinorCell s v → 𝔊.squeezeK x = ((v : ℂ) - s) • x) ∧
      ∀ (k : ℤ) (x : A), x ∈ 𝔊.kSpace k ↔ 𝔊.squeezeK x = (k : ℂ) • x :=
  ⟨𝔊.squeezeK_of_mem_spinorCell, 𝔊.mem_kSpace_iff⟩

/-- **[BDeSS11b, Proposition 5.3], p. 14**: `𝒥` and `𝒦` commute. -/
theorem proposition_5_3 (𝔊 : CliffordGens A (n + n)) (x : A) :
    𝔊.derivJ (𝔊.squeezeK x) = 𝔊.squeezeK (𝔊.derivJ x) :=
  𝔊.derivJ_squeezeK_comm x

/-- **[BDeSS11b, §6], p. 14**, corrected (`section_6_omega_printed`):
`ℂ^{(j,k)}_{2n} = 𝔸^{(j)} ∩ 𝔹^{(k)} = {μ : 𝒥[μ] = jμ, 𝒦[μ] = kμ}
= {μ : ωμ = ½(j + k)μ, μω = ½(k − j)μ}`. -/
theorem section_6_omega (𝔊 : CliffordGens A (n + n)) (j k : ℤ) (x : A) :
    (x ∈ 𝔊.jkSpace j k ↔ 𝔊.derivJ x = (j : ℂ) • x ∧ 𝔊.squeezeK x = (k : ℂ) • x) ∧
      (x ∈ 𝔊.jkSpace j k ↔ (1 / (2 * Complex.I)) • 𝔊.fundForm * x = (((j : ℂ) + k) / 2) • x ∧
        x * ((1 / (2 * Complex.I)) • 𝔊.fundForm) = (((k : ℂ) - j) / 2) • x) :=
  ⟨𝔊.mem_jkSpace_iff j k x, 𝔊.mem_jkSpace_iff_fundForm j k x⟩

/-- **[BDeSS11b, §6], pp. 14–15**: `ℂ^{(j)}_{2n} = ⊕ ℂ^{(j,k)}_{2n}`, `k` running from `|j| − n` to
`n − |j|` in steps of `2`, and `ℂ_{2n} = ⊕_{j,k} ℂ^{(j,k)}_{2n}`. -/
theorem section_6_decomposition (𝔊 : CliffordGens A (n + n)) :
    (∀ j : ℤ, 𝔊.jSpace j =
      ⨆ k : ℤ, ⨆ (_ : |j| - n ≤ k ∧ k ≤ n - |j| ∧ Even ((n : ℤ) + j + k)), 𝔊.jkSpace j k) ∧
      DirectSum.IsInternal fun jk : ℤ × ℤ => 𝔊.jkSpace jk.1 jk.2 :=
  ⟨𝔊.jSpace_eq_iSup_jkSpace, 𝔊.isInternal_jkSpace⟩

/-- **[BDeSS11b, §6], p. 15**: `𝔸^{(j)} ∩ 𝔹^{(k)} = ℂ^{(j,k)} = 𝕌^{((n+j−k)/2, (n+j+k)/2)}
= 𝕊^{((n+j−k)/2)} ∩ 𝕋^{((n+j+k)/2)}`, and `𝕊^{(s)} ∩ 𝕋^{(v)} = 𝕌^{(s,v)} = ℂ^{(v+s−n, v−s)}`. -/
theorem section_6_cells (𝔊 : CliffordGens A (n + n)) :
    (∀ {j k : ℤ} {s v : ℕ}, 2 * (s : ℤ) = n + j - k → 2 * (v : ℤ) = n + j + k →
      𝔊.jkSpace j k = 𝔊.spinorCell s v) ∧
      ∀ s v : ℕ, 𝔊.spinorCell s v = 𝔊.jkSpace ((v : ℤ) + s - n) ((v : ℤ) - s) :=
  ⟨𝔊.jkSpace_eq_spinorCell, 𝔊.spinorCell_eq_jkSpace⟩

/-- **[BDeSS11b, §4], p. 13**: for `n = 2`, the products of idempotents in Grassmann form,
`f₁f₁†f₂f₂† = ¼ + ½ f₂ ∧ f₂† + ½ f₁ ∧ f₁† + f₁ ∧ f₁† ∧ f₂ ∧ f₂†`, …, the four-fold wedges read as
products of the bivectors. -/
theorem section_4_example_expansions (𝔊 : CliffordGens A (2 + 2)) :
    𝔊.witt 0 * 𝔊.wittDagger 0 * 𝔊.witt 1 * 𝔊.wittDagger 1 = (1 / 4 : ℂ) • 1 +
        (1 / 2 : ℂ) • CliffordGens.wedgeProd (𝔊.witt 1) (𝔊.wittDagger 1) +
        (1 / 2 : ℂ) • CliffordGens.wedgeProd (𝔊.witt 0) (𝔊.wittDagger 0) +
        CliffordGens.wedgeProd (𝔊.witt 0) (𝔊.wittDagger 0) *
          CliffordGens.wedgeProd (𝔊.witt 1) (𝔊.wittDagger 1) ∧
      𝔊.witt 0 * 𝔊.wittDagger 0 * 𝔊.wittDagger 1 * 𝔊.witt 1 = (1 / 4 : ℂ) • 1 +
        (1 / 2 : ℂ) • CliffordGens.wedgeProd (𝔊.wittDagger 1) (𝔊.witt 1) +
        (1 / 2 : ℂ) • CliffordGens.wedgeProd (𝔊.witt 0) (𝔊.wittDagger 0) +
        CliffordGens.wedgeProd (𝔊.witt 0) (𝔊.wittDagger 0) *
          CliffordGens.wedgeProd (𝔊.wittDagger 1) (𝔊.witt 1) ∧
      𝔊.wittDagger 0 * 𝔊.witt 0 * 𝔊.witt 1 * 𝔊.wittDagger 1 = (1 / 4 : ℂ) • 1 +
        (1 / 2 : ℂ) • CliffordGens.wedgeProd (𝔊.witt 1) (𝔊.wittDagger 1) +
        (1 / 2 : ℂ) • CliffordGens.wedgeProd (𝔊.wittDagger 0) (𝔊.witt 0) +
        CliffordGens.wedgeProd (𝔊.wittDagger 0) (𝔊.witt 0) *
          CliffordGens.wedgeProd (𝔊.witt 1) (𝔊.wittDagger 1) ∧
      𝔊.wittDagger 0 * 𝔊.witt 0 * 𝔊.wittDagger 1 * 𝔊.witt 1 = (1 / 4 : ℂ) • 1 +
        (1 / 2 : ℂ) • CliffordGens.wedgeProd (𝔊.wittDagger 1) (𝔊.witt 1) +
        (1 / 2 : ℂ) • CliffordGens.wedgeProd (𝔊.wittDagger 0) (𝔊.witt 0) +
        CliffordGens.wedgeProd (𝔊.wittDagger 0) (𝔊.witt 0) *
          CliffordGens.wedgeProd (𝔊.wittDagger 1) (𝔊.witt 1) :=
  𝔊.example_expansions

end Clifford

/-! ## `ℂ_{2n}` -/

section Model

variable {n : ℕ}

local notation "𝔈" => complexEucGens (n + n)

/-- **[BDeSS11b, §2], p. 6**: the Grassmann structure
`ℂ_{2n} = ⊕_{p=0}^n ⊕_{q=0}^n ⋀^{p,q}_{2n}`, the `4ⁿ` vectors `𝔣†_A ∧ 𝔣_B` being a basis. -/
theorem section_2_grassmann :
    LinearIndependent ℂ (fun BC : Finset (Fin n) × Finset (Fin n) => (𝔈).grassmannVec BC.1 BC.2) ∧
      DirectSum.IsInternal fun pq : ℕ × ℕ => (𝔈).grassmannPart pq.1 pq.2 :=
  ⟨linearIndependent_grassmannVec, isInternal_grassmannPart⟩

/-- **[BDeSS11b, §2], p. 7**: the mirror symmetry `(⋀^{p,q}_{2n})† = ⋀^{q,p}_{2n}` with respect to the
main diagonal. -/
theorem section_2_mirror (p q : ℕ) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    complexCliffordConj (n + n) x ∈ (𝔈).grassmannPart q p ↔ x ∈ (𝔈).grassmannPart p q :=
  complexCliffordConj_mem_grassmannPart_iff p q x

/-- **[BDeSS11b, Lemma 3.1], p. 7**: `Iⱼ`, `Kⱼ` are self-adjoint idempotents, `IⱼIₖ = IₖIⱼ`,
`KⱼKₖ = KₖKⱼ`, `IⱼKₖ = KₖIⱼ` for `j ≠ k`, and `IⱼKⱼ = KⱼIⱼ = 0`. -/
theorem lemma_3_1 :
    (∀ j : Fin n, complexCliffordConj (n + n) ((𝔈).wittIdem j) = (𝔈).wittIdem j ∧
      (𝔈).wittIdem j * (𝔈).wittIdem j = (𝔈).wittIdem j) ∧
    (∀ j : Fin n, complexCliffordConj (n + n) ((𝔈).dualWittIdem j) = (𝔈).dualWittIdem j ∧
      (𝔈).dualWittIdem j * (𝔈).dualWittIdem j = (𝔈).dualWittIdem j) ∧
    (∀ j k : Fin n, (𝔈).wittIdem j * (𝔈).wittIdem k = (𝔈).wittIdem k * (𝔈).wittIdem j) ∧
    (∀ j k : Fin n,
      (𝔈).dualWittIdem j * (𝔈).dualWittIdem k = (𝔈).dualWittIdem k * (𝔈).dualWittIdem j) ∧
    (∀ j k : Fin n, j ≠ k →
      (𝔈).wittIdem j * (𝔈).dualWittIdem k = (𝔈).dualWittIdem k * (𝔈).wittIdem j) ∧
    (∀ j : Fin n,
      (𝔈).wittIdem j * (𝔈).dualWittIdem j = 0 ∧ (𝔈).dualWittIdem j * (𝔈).wittIdem j = 0) :=
  wittIdem_dualWittIdem_relations

/-- **[BDeSS11b, §3], p. 8**: the `2ⁿ` spinor spaces `ℂ_{2n} P_A` and the `2ⁿ` dual spinor spaces
`P_A ℂ_{2n}` all have dimension `2ⁿ`; `ℂ_{2n} I = 𝕊_{{1,…,n}∅}`. -/
theorem section_3_dimension :
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
      (∀ B : Finset (Fin n), Module.finrank ℂ ((𝔈).spinorSpace B) = 2 ^ n) ∧
      (∀ B : Finset (Fin n), Module.finrank ℂ ((𝔈).dualSpinorSpace B) = 2 ^ n) ∧
      (𝔈).spinorIdem univ = (𝔈).hermIdem :=
  ⟨by simp, finrank_hermSpinorSpace, finrank_hermDualSpinorSpace, spinorIdem_univ⟩

/-- **[BDeSS11b, §4], pp. 12–13**: `ℂ^{(j)}_{2n} = ⊕_{q−p=j} ⋀^{p,q}_{2n}` is the eigenspace of `𝒥`
with eigenvalue `j`, so it coincides with `𝔸^{(j)}_{2n} = ⊕_{v+s=j+n} 𝕌^{(s,v)}`. -/
theorem section_4_coincidence (j : ℤ) :
    (∀ x, x ∈ (𝔈).grassmannDiag j ↔ (𝔈).derivJ x = (j : ℂ) • x) ∧
      (𝔈).grassmannDiag j = (𝔈).jSpace j :=
  ⟨fun x => by rw [grassmannDiag_eq_jSpace, CliffordGens.mem_jSpace_iff], grassmannDiag_eq_jSpace j⟩

/-- **[BDeSS11b, §2], p. 6**: the exact sequence
`0 ← ⋀^{p,0} ⇄ ⋀^{p,1} ⇄ ⋯ ⇄ ⋀^{p,n} → 0` of `𝔣ⱼ ∧` (to the right) and `𝔣ⱼ† •` (to the left),
`x ∧ λ = ½(xλ + λ̃x)`, `x • λ = ½(xλ − λ̃x)`. -/
theorem section_2_exact_horizontal (j : Fin n) (p : ℕ) :
    (∀ q, ∀ z ∈ (𝔈).grassmannPart p q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) z ∈ (𝔈).grassmannPart p (q + 1)) ∧
    (∀ q, ∀ z ∈ (𝔈).grassmannPart p (q + 1),
      CliffordGens.dotOp (complexInvolute _) ((𝔈).wittDagger j) z ∈ (𝔈).grassmannPart p q) ∧
    (∀ z ∈ (𝔈).grassmannPart p 0, CliffordGens.dotOp (complexInvolute _) ((𝔈).wittDagger j) z = 0) ∧
    (∀ z ∈ (𝔈).grassmannPart p n, CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) z = 0) ∧
    (∀ q, ∀ z ∈ (𝔈).grassmannPart p (q + 1),
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) z = 0 →
      ∃ y ∈ (𝔈).grassmannPart p q, CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) y = z) ∧
    (∀ z ∈ (𝔈).grassmannPart p 0,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) z = 0 → z = 0) ∧
    ∀ q, ∀ z ∈ (𝔈).grassmannPart p q,
      CliffordGens.dotOp (complexInvolute _) ((𝔈).wittDagger j) z = 0 →
      ∃ y ∈ (𝔈).grassmannPart p (q + 1),
        CliffordGens.dotOp (complexInvolute _) ((𝔈).wittDagger j) y = z :=
  exact_witt_wedge_complex j p

/-- **[BDeSS11b, §2], p. 6**: the exact sequence
`0 ← ⋀^{0,q} ⇄ ⋀^{1,q} ⇄ ⋯ ⇄ ⋀^{n,q} → 0` of `𝔣ⱼ† ∧` (downwards) and `𝔣ⱼ •` (upwards). -/
theorem section_2_exact_vertical (j : Fin n) (q : ℕ) :
    (∀ p, ∀ z ∈ (𝔈).grassmannPart p q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) z ∈ (𝔈).grassmannPart (p + 1) q) ∧
    (∀ p, ∀ z ∈ (𝔈).grassmannPart (p + 1) q,
      CliffordGens.dotOp (complexInvolute _) ((𝔈).witt j) z ∈ (𝔈).grassmannPart p q) ∧
    (∀ z ∈ (𝔈).grassmannPart 0 q, CliffordGens.dotOp (complexInvolute _) ((𝔈).witt j) z = 0) ∧
    (∀ z ∈ (𝔈).grassmannPart n q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) z = 0) ∧
    (∀ p, ∀ z ∈ (𝔈).grassmannPart (p + 1) q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) z = 0 →
      ∃ y ∈ (𝔈).grassmannPart p q, CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) y = z) ∧
    (∀ z ∈ (𝔈).grassmannPart 0 q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) z = 0 → z = 0) ∧
    ∀ p, ∀ z ∈ (𝔈).grassmannPart p q,
      CliffordGens.dotOp (complexInvolute _) ((𝔈).witt j) z = 0 →
      ∃ y ∈ (𝔈).grassmannPart (p + 1) q, CliffordGens.dotOp (complexInvolute _) ((𝔈).witt j) y = z :=
  exact_wittDagger_wedge_complex j q

/-- **[BDeSS11b, §4], p. 13**: in `ℂ_4`, `𝔸^{(0)}_4 = span(f₁f₁†f₂f₂†, f₁f₁†f₂†f₂, f₁†f₁f₂f₂†, f₁†f₁f₂†f₂,
f₁f₂†, f₂f₁†) = span(1, f₁† ∧ f₁, f₂† ∧ f₂, f₁† ∧ f₂, f₁ ∧ f₂†, f₁† ∧ f₂† ∧ f₁ ∧ f₂) = ℂ^{(0)}_4`. -/
theorem section_4_example :
    (complexEucGens (2 + 2)).jSpace 0 = Submodule.span ℂ (complexEucGens (2 + 2)).exampleCells ∧
      Submodule.span ℂ (complexEucGens (2 + 2)).exampleCells =
        Submodule.span ℂ (complexEucGens (2 + 2)).exampleGrassmann ∧
      Submodule.span ℂ (complexEucGens (2 + 2)).exampleGrassmann =
        (complexEucGens (2 + 2)).grassmannDiag 0 :=
  example_jSpace_zero

end Model

/-! ## Errata -/

section Errata

variable {n : ℕ}

/-- **[BDeSS11b, §6], p. 14**, as printed: `ℂ^{(j,k)}_{2n} = {μ : ωμ = ½(j + k)μ, μω = ½(j − k)μ}`.
It fails for `n ≥ 1`: `I ∈ ℂ^{(0,n)}` and `Iω = (n/2) I`, not `−(n/2) I`; the correct form,
`μω = ½(k − j)μ`, is `section_6_omega`. -/
theorem section_6_omega_printed (hn : n ≠ 0) :
    ¬ ∀ (j k : ℤ) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)),
      x ∈ (complexEucGens (n + n)).jkSpace j k ↔
        (1 / (2 * Complex.I)) • (complexEucGens (n + n)).fundForm * x = (((j : ℂ) + k) / 2) • x ∧
          x * ((1 / (2 * Complex.I)) • (complexEucGens (n + n)).fundForm) =
            (((j : ℂ) - k) / 2) • x :=
  not_forall_mem_jkSpace_iff_printed hn

end Errata

end CliffordAnalysis.BDeSS11b

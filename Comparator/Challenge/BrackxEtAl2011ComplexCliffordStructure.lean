/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hermitian.ComplexCliffordSplitting

/-!
# The comparator challenge: [BDeSS11b]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2011ComplexCliffordStructure.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis Finset

open scoped TensorProduct

namespace CliffordAnalysis.Comparator.BDeSS11b

/-! ## The Witt relations -/

section Clifford

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- **[BDeSS11b, Lemma 3.2], p. 9**: the spinor space `𝕊_A` consists of eigenvectors of `β` acting
from the right, with eigenvalue `s = |Aᶜ|`. -/
theorem lemma_3_2 (𝔊 : CliffordGens A (n + n)) {B : Finset (Fin n)} {x : A}
    (hx : x ∈ 𝔊.spinorSpace B) : x * 𝔊.spinElt = ((Bᶜ.card : ℕ) : ℂ) • x := sorry

/-- **[BDeSS11b, §3], pp. 8–9**: `ℂ_{2n} = ⊕_A ℂ_{2n} P_A`, `∑_A P_A = 1`; `β = ∑ⱼ Kⱼ = n/2 − ω`,
`βᶜ = ∑ⱼ Iⱼ = n/2 + ω = n − β`. -/
theorem section_3_spinor (𝔊 : CliffordGens A (n + n)) :
    ∑ B, 𝔊.spinorIdem B = 1 ∧ DirectSum.IsInternal 𝔊.spinorSpace ∧
      𝔊.spinElt = ∑ j, 𝔊.dualWittIdem j ∧ 𝔊.spinEltC = ∑ j, 𝔊.wittIdem j ∧
      ((1 / (2 * Complex.I)) • 𝔊.fundForm = ((n : ℂ) / 2) • (1 : A) - 𝔊.spinElt ∧
        (1 / (2 * Complex.I)) • 𝔊.fundForm = 𝔊.spinEltC - ((n : ℂ) / 2) • (1 : A)) ∧
      𝔊.spinEltC = (n : A) - 𝔊.spinElt := sorry

/-- **[BDeSS11b, Corollary 3.3], p. 9**: for each `s` there are `C(n, s)` spinor spaces with
eigenvalue `s`, and their direct sum `𝕊^{(s)}` is the eigenspace of `β` acting from the right. -/
theorem corollary_3_3 (𝔊 : CliffordGens A (n + n)) :
    (∀ s, (univ.filter fun B : Finset (Fin n) => Bᶜ.card = s).card = n.choose s) ∧
      iSupIndep 𝔊.spinorSpace ∧
      ∀ (s : ℕ) (x : A), x ∈ 𝔊.spinorPart s ↔ x * 𝔊.spinElt = (s : ℂ) • x := sorry

/-- **[BDeSS11b, Lemma 3.4], p. 9**: the dual spinor space `𝕋_A` consists of eigenvectors of `βᶜ`
acting from the left, with eigenvalue `v = |A|`. -/
theorem lemma_3_4 (𝔊 : CliffordGens A (n + n)) {B : Finset (Fin n)} {x : A}
    (hx : x ∈ 𝔊.dualSpinorSpace B) : 𝔊.spinEltC * x = ((B.card : ℕ) : ℂ) • x := sorry

/-- **[BDeSS11b, §3], p. 9**: `ℂ_{2n} = ⊕_A P_A ℂ_{2n}`. -/
theorem section_3_dual_spinor (𝔊 : CliffordGens A (n + n)) :
    DirectSum.IsInternal 𝔊.dualSpinorSpace := sorry

/-- **[BDeSS11b, Corollary 3.5], p. 9**: for each `v` there are `C(n, v)` dual spinor spaces with
eigenvalue `v`, and their direct sum `𝕋^{(v)}` is the eigenspace of `βᶜ` acting from the left. -/
theorem corollary_3_5 (𝔊 : CliffordGens A (n + n)) :
    (∀ v, (univ.filter fun B : Finset (Fin n) => B.card = v).card = n.choose v) ∧
      iSupIndep 𝔊.dualSpinorSpace ∧
      ∀ (v : ℕ) (x : A), x ∈ 𝔊.dualSpinorPart v ↔ 𝔊.spinEltC * x = (v : ℂ) • x := sorry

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
      𝔊.wittDagger j * x = 0 → ∃ y ∈ 𝔊.spinorHomPart B (v + 1), 𝔊.wittDagger j * y = x) := sorry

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
      x * 𝔊.wittDagger j = 0 → ∃ y ∈ 𝔊.dualSpinorHomPart B (s + 1), y * 𝔊.wittDagger j = x) := sorry

/-- **[BDeSS11b, §3], p. 10**: `𝕌^{(s,v)} = 𝕊^{(s)} ∩ 𝕋^{(v)}`, the joint eigenspace of `β` from
the right and `βᶜ` from the left, and `ℂ_{2n} = ⊕_{s=0}^n ⊕_{v=0}^n 𝕌^{(s,v)}`. -/
theorem section_3_cells (𝔊 : CliffordGens A (n + n)) :
    (∀ (s v : ℕ) (x : A), x ∈ 𝔊.spinorCell s v ↔
      x * 𝔊.spinElt = (s : ℂ) • x ∧ 𝔊.spinEltC * x = (v : ℂ) • x) ∧
      DirectSum.IsInternal fun sv : Fin (n + 1) × Fin (n + 1) => 𝔊.spinorCell sv.1 sv.2 := sorry

/-- **[BDeSS11b, Definition 4.1], p. 11**: `𝒥[λ] = [ω, λ]`, and
`𝒥[λ] = [βᶜ, λ] = [λ, β] = βᶜλ + λβ − nλ`. -/
theorem definition_4_1 (𝔊 : CliffordGens A (n + n)) (x : A) :
    𝔊.derivJ x = (1 / (2 * Complex.I)) • 𝔊.fundForm * x - x * ((1 / (2 * Complex.I)) • 𝔊.fundForm) ∧
      𝔊.derivJ x = 𝔊.spinEltC * x - x * 𝔊.spinEltC ∧ 𝔊.derivJ x = x * 𝔊.spinElt - 𝔊.spinElt * x ∧
      𝔊.derivJ x = 𝔊.spinEltC * x + x * 𝔊.spinElt - (n : A) * x := sorry

/-- **[BDeSS11b, Lemma 4.2], p. 11**: `𝒥` is a derivation. -/
theorem lemma_4_2 (𝔊 : CliffordGens A (n + n)) (x y : A) :
    𝔊.derivJ (x * y) = 𝔊.derivJ x * y + x * 𝔊.derivJ y := sorry

/-- **[BDeSS11b, Lemma 4.3], p. 11**: `𝒥[𝔣ⱼ] = 𝔣ⱼ`, `𝒥[𝔣ⱼ†] = −𝔣ⱼ†`. -/
theorem lemma_4_3 (𝔊 : CliffordGens A (n + n)) (j : Fin n) :
    𝔊.derivJ (𝔊.witt j) = 𝔊.witt j ∧ 𝔊.derivJ (𝔊.wittDagger j) = -𝔊.wittDagger j := sorry

/-- **[BDeSS11b, Proposition 4.4], p. 11**: `𝒥` acts on the basis vector `𝔣†_A ∧ 𝔣_B` of
`⋀^{p,q}_{2n}` as `q − p`; so `⋀^{p,q}_{2n}` lies in the eigenspace with eigenvalue `q − p`. -/
theorem proposition_4_4 (𝔊 : CliffordGens A (n + n)) :
    (∀ B C : Finset (Fin n),
      𝔊.derivJ (𝔊.grassmannVec B C) = ((C.card : ℂ) - B.card) • 𝔊.grassmannVec B C) ∧
      ∀ p q : ℕ, 𝔊.grassmannPart p q ≤ Module.End.eigenspace 𝔊.derivJ ((q : ℂ) - p) := sorry

/-- **[BDeSS11b, §4], p. 12**: `𝒥[μ] = (v + s − n)μ` on `𝕌^{(s,v)}`, and
`𝔸^{(j)}_{2n} = ⊕_{v+s=j+n} 𝕌^{(s,v)}` is the eigenspace of `𝒥` with eigenvalue `j`. -/
theorem section_4_cells (𝔊 : CliffordGens A (n + n)) :
    (∀ {s v : ℕ} {x : A}, x ∈ 𝔊.spinorCell s v → 𝔊.derivJ x = ((v : ℂ) + s - n) • x) ∧
      ∀ (j : ℤ) (x : A), x ∈ 𝔊.jSpace j ↔ 𝔊.derivJ x = (j : ℂ) • x := sorry

/-- **[BDeSS11b, Definition 5.1], p. 13**: `𝒦[λ] = {ω, λ}`, and
`𝒦[λ] = βᶜλ − λβ = nλ − {β, λ} = {βᶜ, λ} − nλ`. -/
theorem definition_5_1 (𝔊 : CliffordGens A (n + n)) (x : A) :
    𝔊.squeezeK x =
        (1 / (2 * Complex.I)) • 𝔊.fundForm * x + x * ((1 / (2 * Complex.I)) • 𝔊.fundForm) ∧
      𝔊.squeezeK x = 𝔊.spinEltC * x - x * 𝔊.spinElt ∧
      𝔊.squeezeK x = (n : A) * x - (𝔊.spinElt * x + x * 𝔊.spinElt) ∧
      𝔊.squeezeK x = 𝔊.spinEltC * x + x * 𝔊.spinEltC - (n : A) * x := sorry

/-- **[BDeSS11b, Proposition 5.2], p. 13**: `𝒦[λμ] = 𝒦[λ]μ − λ𝒥[μ] = 𝒥[λ]μ + λ𝒦[μ]`. -/
theorem proposition_5_2 (𝔊 : CliffordGens A (n + n)) (x y : A) :
    𝔊.squeezeK (x * y) = 𝔊.squeezeK x * y - x * 𝔊.derivJ y ∧
      𝔊.squeezeK (x * y) = 𝔊.derivJ x * y + x * 𝔊.squeezeK y := sorry

/-- **[BDeSS11b, §5], p. 13**: `𝒦[μ] = (v − s)μ` on `𝕌^{(s,v)}`, and
`𝔹^{(k)}_{2n} = ⊕_{v−s=k} 𝕌^{(s,v)}` is the eigenspace of `𝒦` with eigenvalue `k`. -/
theorem section_5_cells (𝔊 : CliffordGens A (n + n)) :
    (∀ {s v : ℕ} {x : A}, x ∈ 𝔊.spinorCell s v → 𝔊.squeezeK x = ((v : ℂ) - s) • x) ∧
      ∀ (k : ℤ) (x : A), x ∈ 𝔊.kSpace k ↔ 𝔊.squeezeK x = (k : ℂ) • x := sorry

/-- **[BDeSS11b, Proposition 5.3], p. 14**: `𝒥` and `𝒦` commute. -/
theorem proposition_5_3 (𝔊 : CliffordGens A (n + n)) (x : A) :
    𝔊.derivJ (𝔊.squeezeK x) = 𝔊.squeezeK (𝔊.derivJ x) := sorry

/-- **[BDeSS11b, §6], p. 14**, corrected (`section_6_omega_printed`):
`ℂ^{(j,k)}_{2n} = 𝔸^{(j)} ∩ 𝔹^{(k)} = {μ : 𝒥[μ] = jμ, 𝒦[μ] = kμ}
= {μ : ωμ = ½(j + k)μ, μω = ½(k − j)μ}`. -/
theorem section_6_omega (𝔊 : CliffordGens A (n + n)) (j k : ℤ) (x : A) :
    (x ∈ 𝔊.jkSpace j k ↔ 𝔊.derivJ x = (j : ℂ) • x ∧ 𝔊.squeezeK x = (k : ℂ) • x) ∧
      (x ∈ 𝔊.jkSpace j k ↔ (1 / (2 * Complex.I)) • 𝔊.fundForm * x = (((j : ℂ) + k) / 2) • x ∧
        x * ((1 / (2 * Complex.I)) • 𝔊.fundForm) = (((k : ℂ) - j) / 2) • x) := sorry

/-- **[BDeSS11b, §6], pp. 14–15**: `ℂ^{(j)}_{2n} = ⊕ ℂ^{(j,k)}_{2n}`, `k` running from `|j| − n` to
`n − |j|` in steps of `2`, and `ℂ_{2n} = ⊕_{j,k} ℂ^{(j,k)}_{2n}`. -/
theorem section_6_decomposition (𝔊 : CliffordGens A (n + n)) :
    (∀ j : ℤ, 𝔊.jSpace j =
      ⨆ k : ℤ, ⨆ (_ : |j| - n ≤ k ∧ k ≤ n - |j| ∧ Even ((n : ℤ) + j + k)), 𝔊.jkSpace j k) ∧
      DirectSum.IsInternal fun jk : ℤ × ℤ => 𝔊.jkSpace jk.1 jk.2 := sorry

/-- **[BDeSS11b, §6], p. 15**: `𝔸^{(j)} ∩ 𝔹^{(k)} = ℂ^{(j,k)} = 𝕌^{((n+j−k)/2, (n+j+k)/2)}
= 𝕊^{((n+j−k)/2)} ∩ 𝕋^{((n+j+k)/2)}`, and `𝕊^{(s)} ∩ 𝕋^{(v)} = 𝕌^{(s,v)} = ℂ^{(v+s−n, v−s)}`. -/
theorem section_6_cells (𝔊 : CliffordGens A (n + n)) :
    (∀ {j k : ℤ} {s v : ℕ}, 2 * (s : ℤ) = n + j - k → 2 * (v : ℤ) = n + j + k →
      𝔊.jkSpace j k = 𝔊.spinorCell s v) ∧
      ∀ s v : ℕ, 𝔊.spinorCell s v = 𝔊.jkSpace ((v : ℤ) + s - n) ((v : ℤ) - s) := sorry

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
          CliffordGens.wedgeProd (𝔊.wittDagger 1) (𝔊.witt 1) := sorry

end Clifford

/-! ## `ℂ_{2n}` -/

section Model

variable {n : ℕ}

local notation "𝔈" => complexEucGens (n + n)

/-- **[BDeSS11b, §2], p. 6**: the Grassmann structure
`ℂ_{2n} = ⊕_{p=0}^n ⊕_{q=0}^n ⋀^{p,q}_{2n}`, the `4ⁿ` vectors `𝔣†_A ∧ 𝔣_B` being a basis. -/
theorem section_2_grassmann :
    LinearIndependent ℂ (fun BC : Finset (Fin n) × Finset (Fin n) => (𝔈).grassmannVec BC.1 BC.2) ∧
      DirectSum.IsInternal fun pq : ℕ × ℕ => (𝔈).grassmannPart pq.1 pq.2 := sorry

/-- **[BDeSS11b, §2], p. 7**: the mirror symmetry `(⋀^{p,q}_{2n})† = ⋀^{q,p}_{2n}` with respect to the
main diagonal. -/
theorem section_2_mirror (p q : ℕ) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    complexCliffordConj (n + n) x ∈ (𝔈).grassmannPart q p ↔ x ∈ (𝔈).grassmannPart p q := sorry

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
      (𝔈).wittIdem j * (𝔈).dualWittIdem j = 0 ∧ (𝔈).dualWittIdem j * (𝔈).wittIdem j = 0) := sorry

/-- **[BDeSS11b, §3], p. 8**: the `2ⁿ` spinor spaces `ℂ_{2n} P_A` and the `2ⁿ` dual spinor spaces
`P_A ℂ_{2n}` all have dimension `2ⁿ`; `ℂ_{2n} I = 𝕊_{{1,…,n}∅}`. -/
theorem section_3_dimension :
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
      (∀ B : Finset (Fin n), Module.finrank ℂ ((𝔈).spinorSpace B) = 2 ^ n) ∧
      (∀ B : Finset (Fin n), Module.finrank ℂ ((𝔈).dualSpinorSpace B) = 2 ^ n) ∧
      (𝔈).spinorIdem univ = (𝔈).hermIdem := sorry

/-- **[BDeSS11b, §4], pp. 12–13**: `ℂ^{(j)}_{2n} = ⊕_{q−p=j} ⋀^{p,q}_{2n}` is the eigenspace of `𝒥`
with eigenvalue `j`, so it coincides with `𝔸^{(j)}_{2n} = ⊕_{v+s=j+n} 𝕌^{(s,v)}`. -/
theorem section_4_coincidence (j : ℤ) :
    (∀ x, x ∈ (𝔈).grassmannDiag j ↔ (𝔈).derivJ x = (j : ℂ) • x) ∧
      (𝔈).grassmannDiag j = (𝔈).jSpace j := sorry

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
        CliffordGens.dotOp (complexInvolute _) ((𝔈).wittDagger j) y = z := sorry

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
      ∃ y ∈ (𝔈).grassmannPart (p + 1) q, CliffordGens.dotOp (complexInvolute _) ((𝔈).witt j) y = z := sorry

/-- **[BDeSS11b, §4], p. 13**: in `ℂ_4`, `𝔸^{(0)}_4 = span(f₁f₁†f₂f₂†, f₁f₁†f₂†f₂, f₁†f₁f₂f₂†, f₁†f₁f₂†f₂,
f₁f₂†, f₂f₁†) = span(1, f₁† ∧ f₁, f₂† ∧ f₂, f₁† ∧ f₂, f₁ ∧ f₂†, f₁† ∧ f₂† ∧ f₁ ∧ f₂) = ℂ^{(0)}_4`. -/
theorem section_4_example :
    (complexEucGens (2 + 2)).jSpace 0 = Submodule.span ℂ (complexEucGens (2 + 2)).exampleCells ∧
      Submodule.span ℂ (complexEucGens (2 + 2)).exampleCells =
        Submodule.span ℂ (complexEucGens (2 + 2)).exampleGrassmann ∧
      Submodule.span ℂ (complexEucGens (2 + 2)).exampleGrassmann =
        (complexEucGens (2 + 2)).grassmannDiag 0 := sorry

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
            (((j : ℂ) - k) / 2) • x := sorry

end Errata

end CliffordAnalysis.Comparator.BDeSS11b

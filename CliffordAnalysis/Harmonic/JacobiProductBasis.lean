/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicProductBasis

/-!
# Theorem 4.5: the basis `M^{(i,j)}_{k,ℓ}` of `M⁺(a + b; s)`

Theorem 4.5 of [DSS92, II.4, pp. 262–263]: for bases `P_k^{(i)}` of `M⁺(m₁; k)` and `P_ℓ^{(j)}` of
`M⁺(m₂; ℓ)`, the `M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ}(x₁, x₂) P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)`, `k + ℓ ≤ s`, form
a basis of `M⁺(m; s)`, orthogonal in `L₂(S^{m−1})` when the factors are orthogonal and
`Γ(0, m_j) ∪ {0}`-valued. This file assembles the basis for `ℝ^{a+b} = ℝ^a × ℝ^b`, `a, b ≥ 1`, from
its parts:

* `jacobiProduct_injective`, `range_jacobiProduct` — `P ⊗ Q ↦ S_{s,k,ℓ}(P(x₁) Q(x₂))` is injective
  on `M⁺(a; k) ⊗ M⁺(b; ℓ)` with range `S_{s,k,ℓ} M⁺_{(k,ℓ)}`: the products of bases form a basis of
  `M⁺_{(k,ℓ)}` (`Harmonic/Polyaxial/SeparatelyMonogenicProductBasis.lean`), and `S_{s,k,ℓ}` is injective there
  (`eq_zero_of_jacobiFactor_eq_zero`).
* `jacobiProductEquiv` — `⨁_{k+ℓ≤s} M⁺(a; k) ⊗ M⁺(b; ℓ) ≃ M⁺(a + b; s)`, from the spanning and the
  independence of the `S_{s,k,ℓ} M⁺_{(k,ℓ)}` (`iSup_jacobiFactor_eq`, `iSupIndep_jacobiFactor`,
  `Spherical/Polyaxial/SeparatelyMonogenicBasis.lean`).
* `jacobiProductBasis`, `jacobiProductBasis_apply` — **Theorem 4.5, the basis**: for any bases
  `(B_k)` of the `M⁺(a; k)` and `(C_ℓ)` of the `M⁺(b; ℓ)`, the `S_{s,k,ℓ}(B_k^{(i)}(x₁) C_ℓ^{(j)}(x₂))`,
  indexed by `(k, ℓ)` with `k + ℓ ≤ s` and `(i, j)`, form a basis of `M⁺(a + b; s)`.

## Deviations from the source

Bases here are real bases; the source's are bases of `M⁺(m; k; C)` over the algebra `C` of values,
whose dimensions it counts. For the
basis no `Γ(0, m_j) ∪ {0}`-valuedness is needed. The orthogonality is not restated for the real
basis: for `a ≥ 1` no real basis of `M⁺(a; k)` is orthogonal for the Clifford-valued pairing with
`(P, P)` real and nonzero, since `P e₁` lies in its span and pairing with `P` would make `e₁`
real. It holds for the source's products pairwise (`sphereInner_jacobiFactor_eq_zero` for
different `(k, ℓ)`, `sphereInner_jacobiFactor_polyEmbed_mul_eq_zero` for the same). The basis over
the Clifford algebra, with its orthogonality, is `Harmonic/JacobiProductRightBasis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

namespace CliffordAnalysis

open ClassicalAnalysis

variable {a b : ℕ}

local notation "L" => polyEmbed (Fin.castAddEmb b)
local notation "R" => polyEmbed (Fin.natAddEmb a)

/-! ### Theorem 4.5: the basis of `M⁺(a + b; s)` -/

/-- The basis vectors of `DFinsupp.basis`. -/
theorem dfinsupp_basis_apply {K ι : Type*} [Semiring K] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module K (M i)] {η : ι → Type*}
    (B : ∀ i, Module.Basis (η i) K (M i)) (i : ι) (x : η i) :
    DFinsupp.basis B ⟨i, x⟩ = DFinsupp.single i (B i x) := by
  rw [Module.Basis.apply_eq_iff]
  simp only [DFinsupp.basis]
  simp
  exact (Equiv.symm_apply_eq _).2 (sigmaFinsuppEquivDFinsupp_single (⟨i, x⟩ : Σ i, η i) (1 : K)).symm

/-- `P ⊗ Q ↦ S_{s,k,ℓ}(P(x₁) Q(x₂))`, for `k + ℓ ≤ s`. -/
def jacobiProduct (s : ℕ) (q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}) :
    HomogeneousMonogenicPolynomial a q.1.1 ⊗[ℝ] HomogeneousMonogenicPolynomial b q.1.2 →ₗ[ℝ]
      CliffordPolynomial (a + b) :=
  jacobiFactorLinearMap (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2 ∘ₗ
    separatelyMonogenicProduct q.1.1 q.1.2

theorem jacobiProduct_tmul (s : ℕ) (q : {q : ℕ × ℕ // q.1 + q.2 ≤ s})
    (P : HomogeneousMonogenicPolynomial a q.1.1) (Q : HomogeneousMonogenicPolynomial b q.1.2) :
    jacobiProduct s q (P ⊗ₜ[ℝ] Q) =
      jacobiFactor (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2 (L P * R Q) :=
  rfl

theorem jacobiProduct_injective (ha : 0 < a) (hb : 0 < b) (s : ℕ)
    (q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}) : Function.Injective (jacobiProduct (a := a) (b := b) s q) := by
  intro x y h
  apply separatelyMonogenicProduct_injective
  have hx := range_separatelyMonogenicProduct_le q.1.1 q.1.2 ⟨x, rfl⟩
  have hy := range_separatelyMonogenicProduct_le q.1.1 q.1.2 ⟨y, rfl⟩
  have h' : jacobiFactor (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2
      (separatelyMonogenicProduct q.1.1 q.1.2 x - separatelyMonogenicProduct q.1.1 q.1.2 y) = 0 := by
    rw [← jacobiFactorLinearMap_apply, map_sub]
    exact sub_eq_zero.2 h
  exact sub_eq_zero.1 (eq_zero_of_jacobiFactor_eq_zero ha hb (sub_mem hx hy) q.2 h')

theorem range_jacobiProduct (ha : 0 < a) (hb : 0 < b) (s : ℕ) (q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}) :
    LinearMap.range (jacobiProduct (a := a) (b := b) s q) =
      (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) q.1.1 q.1.2).map
        (jacobiFactorLinearMap (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2) := by
  rw [jacobiProduct, LinearMap.range_comp, range_separatelyMonogenicProduct ha hb]

/-- `⨁_{k+ℓ≤s} M⁺(a; k) ⊗ M⁺(b; ℓ) → CliffordPolynomial (a + b)`, the sum of the
`P ⊗ Q ↦ S_{s,k,ℓ}(P(x₁) Q(x₂))`, through their ranges. -/
def jacobiProductSum (s : ℕ) :
    (Π₀ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s},
        HomogeneousMonogenicPolynomial a q.1.1 ⊗[ℝ] HomogeneousMonogenicPolynomial b q.1.2) →ₗ[ℝ]
      CliffordPolynomial (a + b) :=
  DFinsupp.lsum ℕ (fun q => (LinearMap.range (jacobiProduct (a := a) (b := b) s q)).subtype) ∘ₗ
    DFinsupp.mapRange.linearMap fun q => (jacobiProduct s q).rangeRestrict

theorem jacobiProductSum_single (s : ℕ) (q : {q : ℕ × ℕ // q.1 + q.2 ≤ s})
    (z : HomogeneousMonogenicPolynomial a q.1.1 ⊗[ℝ] HomogeneousMonogenicPolynomial b q.1.2) :
    jacobiProductSum s (DFinsupp.single q z) = jacobiProduct s q z := by
  simp [jacobiProductSum]

theorem jacobiProductSum_injective (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    Function.Injective (jacobiProductSum (a := a) (b := b) s) := by
  rw [jacobiProductSum, LinearMap.coe_comp]
  refine Function.Injective.comp ?_ ?_
  · refine iSupIndep.dfinsupp_lsum_injective ?_
    convert iSupIndep_jacobiFactor ha hb s using 1
    funext q
    exact range_jacobiProduct ha hb s q
  · intro x y h
    refine DFinsupp.ext fun q => jacobiProduct_injective ha hb s q ?_
    have := congrArg (fun z => ((z q : LinearMap.range (jacobiProduct (a := a) (b := b) s q)) :
      CliffordPolynomial (a + b))) h
    simpa using this

theorem range_jacobiProductSum (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    LinearMap.range (jacobiProductSum (a := a) (b := b) s) = homogeneousMonogenicSubmodule (a + b) s := by
  rw [← iSup_jacobiFactor_eq ha hb s]
  refine le_antisymm ?_ (iSup_le fun q => ?_)
  · refine (LinearMap.range_comp_le_range _ _).trans ?_
    rw [← Submodule.iSup_eq_range_dfinsupp_lsum]
    exact iSup_mono fun q => (range_jacobiProduct ha hb s q).le
  · rw [← range_jacobiProduct ha hb s q]
    rintro _ ⟨z, rfl⟩
    exact ⟨DFinsupp.single q z, jacobiProductSum_single s q z⟩

/-- `⨁_{k+ℓ≤s} M⁺(a; k) ⊗ M⁺(b; ℓ) ≃ M⁺(a + b; s)`, `(P_q ⊗ Q_q)_q ↦ ∑_q S_{s,k,ℓ}(P_q(x₁) Q_q(x₂))`. -/
def jacobiProductEquiv (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    (Π₀ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s},
        HomogeneousMonogenicPolynomial a q.1.1 ⊗[ℝ] HomogeneousMonogenicPolynomial b q.1.2) ≃ₗ[ℝ]
      homogeneousMonogenicSubmodule (a + b) s :=
  (LinearEquiv.ofInjective _ (jacobiProductSum_injective ha hb s)).trans
    (LinearEquiv.ofEq _ _ (range_jacobiProductSum ha hb s))

theorem jacobiProductEquiv_apply (ha : 0 < a) (hb : 0 < b) (s : ℕ)
    (z : Π₀ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s},
      HomogeneousMonogenicPolynomial a q.1.1 ⊗[ℝ] HomogeneousMonogenicPolynomial b q.1.2) :
    (jacobiProductEquiv ha hb s z : CliffordPolynomial (a + b)) = jacobiProductSum s z :=
  rfl

/-- **Theorem 4.5, the basis** ([DSS92, II.4, Theorem 4.5, pp. 262–263]): for bases `(P_k^{(i)})`
of `M⁺(a; k)` and `(Q_ℓ^{(j)})` of `M⁺(b; ℓ)`, the `M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ} P_k^{(i)}(x₁)
Q_ℓ^{(j)}(x₂)`, `k + ℓ ≤ s`, form a basis of `M⁺(a + b; s)`. -/
def jacobiProductBasis (ha : 0 < a) (hb : 0 < b) (s : ℕ) {ι κ : ℕ → Type*}
    (B : ∀ k, Module.Basis (ι k) ℝ (HomogeneousMonogenicPolynomial a k))
    (C : ∀ l, Module.Basis (κ l) ℝ (HomogeneousMonogenicPolynomial b l)) :
    Module.Basis (Σ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}, ι q.1.1 × κ q.1.2) ℝ
      (homogeneousMonogenicSubmodule (a + b) s) :=
  let D : Module.Basis (Σ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}, ι q.1.1 × κ q.1.2) ℝ
      (Π₀ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s},
        HomogeneousMonogenicPolynomial a q.1.1 ⊗[ℝ] HomogeneousMonogenicPolynomial b q.1.2) :=
    DFinsupp.basis fun q => (B q.1.1).tensorProduct (C q.1.2)
  D.map (jacobiProductEquiv ha hb s)

theorem jacobiProductBasis_apply (ha : 0 < a) (hb : 0 < b) (s : ℕ) {ι κ : ℕ → Type*}
    (B : ∀ k, Module.Basis (ι k) ℝ (HomogeneousMonogenicPolynomial a k))
    (C : ∀ l, Module.Basis (κ l) ℝ (HomogeneousMonogenicPolynomial b l))
    (q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}) (i : ι q.1.1) (j : κ q.1.2) :
    (jacobiProductBasis ha hb s B C ⟨q, i, j⟩ : CliffordPolynomial (a + b)) =
      jacobiFactor (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2 (L (B q.1.1 i) * R (C q.1.2 j)) := by
  rw [jacobiProductBasis, Module.Basis.map_apply, dfinsupp_basis_apply]
  rw [jacobiProductEquiv_apply, jacobiProductSum_single, Module.Basis.tensorProduct_apply, jacobiProduct_tmul]

end CliffordAnalysis

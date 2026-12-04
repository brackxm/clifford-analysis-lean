/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicBasis
public import CliffordAnalysis.Spherical.CauchyKernel

/-!
# Theorem 4.5: orthogonality of `M^{(i,j)}_{k,ℓ}` for the same `(k, ℓ)`

Theorem 4.5 of [DSS92, II.4, pp. 262–263] builds an orthogonal basis of `M⁺(m; s; C)` from
orthogonal bases `{P_k^{(i)}}` of `M⁺(m₁; k; C)` and `{P_ℓ^{(j)}}` of `M⁺(m₂; ℓ; C)`, all
`Γ(0, m_j) ∪ {0}`-valued: `M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ} P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)`, `k + ℓ ≤ s`.
`Spherical/Polyaxial/SeparatelyMonogenicBasis.lean` proves the spanning, the independence and the
orthogonality for different `(k, ℓ)`; this file proves the orthogonality for the same `(k, ℓ)`,
which the source takes from the orthogonality of the products on `S^{m₁−1} × S^{m₂−1}` (p. 263).

* `jacobiFactor_mem_sepPieceSpan` — `S_{s,k,ℓ} f` is a combination of the pieces
  `x₁^{ε₁} x₂^{ε₂} r₁^{2i} r₂^{2j} f` of `f` itself (`sepPieceSpan`).
* `hermiteInner_sepPiece_eq_zero_of_hermiteInner_eq_zero` — for `f, g ∈ M⁺_{(k,ℓ)}` with
  `⟨f, g⟩ = 0` for the Gaussian pairing, every piece of `f` is orthogonal to every piece of `g`:
  on `S^{a−1} × S^{b−1}` the pieces are `ω^σ f`, `ω^τ g`, orthogonal for `σ ≠ τ`, and for `σ = τ`
  `⟨x^σ f, x^σ g⟩` is a multiple of `⟨f, g⟩` (`hermiteInner_blockPositionMonomial_eq_zero_of_eq_zero`).
* `hermiteInner_jacobiFactor_eq_zero_of_hermiteInner_eq_zero`,
  `sphereInner_jacobiFactor_eq_zero_of_biSphereInner_eq_zero` — **`S_{s,k,ℓ}` preserves
  orthogonality**: `f ⊥ g` on `S^{a−1} × S^{b−1}` gives `S_{s,k,ℓ} f ⊥ S_{s,k,ℓ} g` on `S^{a+b−1}`.
* `biSphereInner_mul_mul`, `biSphereInner_mul_mul_eq_zero` — **products on
  `S^{a−1} × S^{b−1}`**: `(φψ, φ'ψ') = ∫ ψ̄ A ψ'` with `A = ∫ φ̄ φ'`, so the products are orthogonal
  when `A = 0`, or when `A` is real and `ψ ⊥ ψ'`; `exists_integral_conj_mul_self_eq_algebraMap`:
  `A = ∫ φ̄ φ` is real when `φ̄ φ` is, as for `Γ(0, m₁) ∪ {0}`-valued `φ`.
* `sphereInner_jacobiFactor_eq_zero_of_mul` — **the orthogonality of Theorem 4.5 for the same
  `(k, ℓ)`**: `M^{(i,j)}_{k,ℓ} ⊥ M^{(i',j')}_{k,ℓ}` in `L₂(S^{a+b−1})` for `(i, j) ≠ (i', j')`.

## Conventions and deviations

As in `Spherical/Polyaxial/SeparatelyMonogenicBasis.lean`, `ℝ^{a+b} = ℝ^a × ℝ^b`, values in `Cl_{0,a+b}`, and
`S_{s,k,ℓ}` acts on every `f ∈ M⁺_{(k,ℓ)}`. The products `P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)` enter through
their restrictions `φ(ω₁) ψ(ω₂)` to `S^{a−1} × S^{b−1}`; that the products lie in `M⁺_{(k,ℓ)}`
(p. 263), and the theorem with the products themselves, are
`Harmonic/Polyaxial/SeparatelyMonogenicProducts.lean`; that the products of bases form a basis of `M⁺_{(k,ℓ)}`
(with Lemma 4.1, p. 254) is `Harmonic/Polyaxial/SeparatelyMonogenicProductBasis.lean`. The source's
`Γ`-valuedness is used only through
its consequence that `∫ P̄_k^{(i)} P_k^{(i)}` is real, which the case `i = i'`, `j ≠ j'` needs: for a
Clifford-valued `A`, `∫ ψ̄ A ψ'` need not vanish when `∫ ψ̄ ψ'` does.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

/-- The span of the pieces `x₁^{ε₁} x₂^{ε₂} r₁^{2i} r₂^{2j} f` of one polynomial `f`. -/
def sepPieceSpan (a b : ℕ) (f : CliffordPolynomial (a + b)) : Submodule ℝ (CliffordPolynomial (a + b)) :=
  Submodule.span ℝ {x | ∃ i j e₁ e₂, x = sepPiece a b i j e₁ e₂ f}

theorem sepPiece_mem_sepPieceSpan (i j : ℕ) (e₁ e₂ : Bool) (f : CliffordPolynomial (a + b)) :
    sepPiece a b i j e₁ e₂ f ∈ sepPieceSpan a b f :=
  Submodule.subset_span ⟨i, j, e₁, e₂, rfl⟩

/-- **`S_{s,k,ℓ} f` is a combination of the pieces of `f`** ([DSS92, II.4, (4.3)–(4.4), p. 259]),
with real coefficients that do not depend on `f`. -/
theorem jacobiFactor_mem_sepPieceSpan (s k l : ℕ) (f : CliffordPolynomial (a + b)) :
    jacobiFactor (firstBlock a b) (secondBlock a b) s k l f ∈ sepPieceSpan a b f := by
  unfold jacobiFactor
  split_ifs
  · have h := sepPiece_mem_sepPieceSpan (a := a) (b := b) 0 0 false false f
    rwa [sepPiece_ff, radialMonomial_zero_zero] at h
  · rw [jacobiFactorEven, jacobiHomogeneousMul, jacobiHomogeneousMul, map_sum, map_sum]
    refine sub_mem (Submodule.sum_mem _ fun q _ => ?_) (Submodule.sum_mem _ fun q _ => ?_)
    · rw [← sepPiece_ff]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepPieceSpan _ _ _ _ f)
    · rw [map_smul, map_smul, ← sepPiece_tt]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepPieceSpan _ _ _ _ f)
  · rw [jacobiFactorOdd, jacobiHomogeneousMul, jacobiHomogeneousMul, map_sum, map_sum]
    refine sub_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => ?_))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => ?_))
    · rw [map_smul, ← sepPiece_ft]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepPieceSpan _ _ _ _ f)
    · rw [map_smul, ← sepPiece_tf]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepPieceSpan _ _ _ _ f)

/-- `x^σ` preserves Gaussian orthogonality on `M⁺_{(k,ℓ)}`: `⟨x_S A, x_S B⟩ = (2b + #S)⟨A, B⟩`
block by block (`hermiteInner_blockPosition_blockPosition`). -/
theorem hermiteInner_blockPositionMonomial_eq_zero_of_eq_zero {k l : ℕ}
    {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (h : hermiteInner f g = 0) (e₁ e₂ : Bool) :
    hermiteInner (blockPositionMonomial (twoBlocks a b) ![e₁, e₂] f)
      (blockPositionMonomial (twoBlocks a b) ![e₁, e₂] g) = 0 := by
  obtain ⟨hf₁, hf₂, -, -⟩ := mem_separatelyMonogenicSubmodule.mp hf
  obtain ⟨hg₁, hg₂, -, hgE₂⟩ := mem_separatelyMonogenicSubmodule.mp hg
  obtain ⟨-, -, hgE₁, -⟩ := mem_separatelyMonogenicSubmodule.mp hg
  have hd := firstBlock_disjoint_secondBlock (a := a) (b := b)
  -- the second block
  have h₂ : hermiteInner ((blockPosition (secondBlock a b))^[e₂.toNat] f)
      ((blockPosition (secondBlock a b))^[e₂.toNat] g) = 0 := by
    cases e₂
    · simpa using h
    · simp only [Bool.toNat_true, Function.iterate_one]
      rw [hermiteInner_blockPosition_blockPosition _ hf₂ hg₂ hgE₂, h, smul_zero]
  rw [blockPositionMonomial_twoBlocks, blockPositionMonomial_twoBlocks]
  cases e₁
  · simpa using h₂
  · simp only [Bool.toNat_true, Function.iterate_one]
    have hD : ∀ F, blockDirac (firstBlock a b) F = 0 →
        blockDirac (firstBlock a b) ((blockPosition (secondBlock a b))^[e₂.toNat] F) = 0 := by
      intro F hF
      cases e₂
      · simpa using hF
      · simp [blockDirac_blockPosition_of_disjoint hd, hF]
    rw [hermiteInner_blockPosition_blockPosition _ (hD f hf₁) (hD g hg₁)
      (blockEuler_blockPosition_iterate_of_eq_smul hd hgE₁ _), h₂, smul_zero]

/-- **The pieces of Gaussian-orthogonal elements of `M⁺_{(k,ℓ)}` are orthogonal**: for
`f, g ∈ M⁺_{(k,ℓ)}` with `⟨f, g⟩ = 0`, every piece of `f` is orthogonal to every piece of `g`. On
`S^{a−1} × S^{b−1}` the pieces are `ω^σ f`, `ω^τ g`; for `σ ≠ τ` they are orthogonal
(`biSphereInner_blockPositionMonomial_eq_zero`), and for `σ = τ` by
`hermiteInner_blockPositionMonomial_eq_zero_of_eq_zero`. -/
theorem hermiteInner_sepPiece_eq_zero_of_hermiteInner_eq_zero (ha : 0 < a) (hb : 0 < b) {k l : ℕ}
    {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (h : hermiteInner f g = 0) (i j i' j' : ℕ) (e₁ e₂ e₁' e₂' : Bool) :
    hermiteInner (sepPiece a b i j e₁ e₂ f) (sepPiece a b i' j' e₁' e₂' g) = 0 := by
  have hD := fun j => (mem_blockMonogenicSubmodule_of_mem hf j).1
  have hE := fun j => (mem_blockMonogenicSubmodule_of_mem hf j).2
  have hD' := fun j => (mem_blockMonogenicSubmodule_of_mem hg j).1
  have hE' := fun j => (mem_blockMonogenicSubmodule_of_mem hg j).2
  have hd := twoBlocks_disjoint a b
  unfold sepPiece
  rw [hermiteInner_eq_zero_iff_biSphereInner_eq_zero ha hb
    (blockEuler_polyaxialFischerPiece hd ![k, l] hE _ _ 0)
    (blockEuler_polyaxialFischerPiece hd ![k, l] hE _ _ 1)
    (blockEuler_polyaxialFischerPiece hd ![k, l] hE' _ _ 0)
    (blockEuler_polyaxialFischerPiece hd ![k, l] hE' _ _ 1),
    biSphereRestrict_polyaxialFischerPiece, biSphereRestrict_polyaxialFischerPiece]
  by_cases hσ : (![e₁, e₂] : Fin 2 → Bool) = ![e₁', e₂']
  · rw [← hσ]
    rw [← hermiteInner_eq_zero_iff_biSphereInner_eq_zero ha hb
      (blockEuler_blockPositionMonomial _ hd ![k, l] hE _ 0)
      (blockEuler_blockPositionMonomial _ hd ![k, l] hE _ 1)
      (blockEuler_blockPositionMonomial _ hd ![k, l] hE' _ 0)
      (blockEuler_blockPositionMonomial _ hd ![k, l] hE' _ 1)]
    exact hermiteInner_blockPositionMonomial_eq_zero_of_eq_zero hf hg h e₁ e₂
  · exact biSphereInner_blockPositionMonomial_eq_zero ha hb hD hE hD' hE' (Or.inl hσ)

/-- **Theorem 4.5, orthogonality for the same `(k, ℓ)`** ([DSS92, II.4, Theorem 4.5 and its proof,
pp. 262–263]): for `f, g ∈ M⁺_{(k,ℓ)}` orthogonal for the Gaussian pairing, equivalently on
`S^{a−1} × S^{b−1}` (`hermiteInner_eq_zero_iff_biSphereInner_eq_zero`), `S_{s,k,ℓ} f` and
`S_{s,k,ℓ} g` are orthogonal for the Gaussian pairing. -/
theorem hermiteInner_jacobiFactor_eq_zero_of_hermiteInner_eq_zero (ha : 0 < a) (hb : 0 < b)
    {k l : ℕ} {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (h : hermiteInner f g = 0) (s : ℕ) :
    hermiteInner (jacobiFactor (firstBlock a b) (secondBlock a b) s k l f)
      (jacobiFactor (firstBlock a b) (secondBlock a b) s k l g) = 0 := by
  have key : ∀ x ∈ sepPieceSpan a b f, ∀ y ∈ sepPieceSpan a b g, hermiteInner x y = 0 := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, j, e₁, e₂, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨i', j', e₁', e₂', rfl⟩ := hy
            exact hermiteInner_sepPiece_eq_zero_of_hermiteInner_eq_zero ha hb hf hg h _ _ _ _ _ _ _ _
        | zero => exact hermiteInner_zero_right _
        | add y z _ _ hy hz => rw [hermiteInner_add_right, hy, hz, add_zero]
        | smul c y _ hy => rw [hermiteInner_smul_right, hy, smul_zero]
    | zero => exact hermiteInner_zero_left _
    | add x z _ _ hx hz => rw [hermiteInner_add_left, hx, hz, add_zero]
    | smul c x _ hx => rw [hermiteInner_smul_left, hx, smul_zero]
  exact key _ (jacobiFactor_mem_sepPieceSpan s k l f) _ (jacobiFactor_mem_sepPieceSpan s k l g)

/-- **Theorem 4.5, orthogonality for the same `(k, ℓ)`, on the sphere** ([DSS92, II.4, Theorem 4.5
and its proof, pp. 262–263]): for `k + ℓ ≤ s` and `f, g ∈ M⁺_{(k,ℓ)}` orthogonal on
`S^{a−1} × S^{b−1}`, the restrictions of `S_{s,k,ℓ} f` and `S_{s,k,ℓ} g` to `S^{a+b−1}` are
orthogonal in `L₂(S^{a+b−1})`. -/
theorem sphereInner_jacobiFactor_eq_zero_of_biSphereInner_eq_zero (ha : 0 < a) (hb : 0 < b)
    {k l s : ℕ} {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hkl : k + l ≤ s) (h : biSphereInner (biSphereRestrict f) (biSphereRestrict g) = 0) :
    sphereInner
        (sphereRestrict (a + b) (jacobiFactor (firstBlock a b) (secondBlock a b) s k l f))
        (sphereRestrict (a + b) (jacobiFactor (firstBlock a b) (secondBlock a b) s k l g)) = 0 := by
  have hE := fun j => (mem_blockMonogenicSubmodule_of_mem hf j).2
  have hE' := fun j => (mem_blockMonogenicSubmodule_of_mem hg j).2
  have hfg : hermiteInner f g = 0 :=
    (hermiteInner_eq_zero_iff_biSphereInner_eq_zero ha hb (hE 0) (hE 1) (hE' 0) (hE' 1)).2 h
  exact (hermiteInner_eq_zero_iff_sphereInner_eq_zero (by omega)
    (jacobiFactor_mem_homogeneous hf hkl) (jacobiFactor_mem_homogeneous hg hkl)).1
    (hermiteInner_jacobiFactor_eq_zero_of_hermiteInner_eq_zero ha hb hf hg hfg s)

section Factorized

open MeasureTheory

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- **The pairing of factorized functions on `S^{a−1} × S^{b−1}`**: for
`F(ω₁, ω₂) = φ(ω₁) ψ(ω₂)` and `G(ω₁, ω₂) = φ'(ω₁) ψ'(ω₂)`,
`(F, G) = ∫ ψ̄(ω₂) A ψ'(ω₂) dσ(ω₂)` with `A = ∫ φ̄ φ' dσ(ω₁)`: Fubini, and `A` taken out of the
inner integral as a constant. -/
theorem biSphereInner_mul_mul {φ φ' : unitSphere a → EuclideanCliffordAlgebra (a + b)}
    {ψ ψ' : unitSphere b → EuclideanCliffordAlgebra (a + b)}
    (hφ : Continuous fun ω => 𝔈 (φ ω)) (hφ' : Continuous fun ω => 𝔈 (φ' ω))
    (hψ : Continuous fun ω => 𝔈 (ψ ω)) (hψ' : Continuous fun ω => 𝔈 (ψ' ω)) :
    biSphereInner (fun p => φ p.1 * ψ p.2) (fun p => φ' p.1 * ψ' p.2) =
      (𝔈).symm (∫ ω₂, 𝔈 (cliffordConj (ψ ω₂) *
        (𝔈).symm (∫ ω₁, 𝔈 (cliffordConj (φ ω₁) * φ' ω₁) ∂sphereMeasure a) * ψ' ω₂)
          ∂sphereMeasure b) := by
  have hmul : ∀ x y : EuclideanCliffordAlgebra (a + b),
      𝔈 (x * y) = cliffordMulCoord (a + b) (𝔈 x) (𝔈 y) := fun x y => (cliffordMulCoord_apply x y).symm
  have hconj : ∀ x : EuclideanCliffordAlgebra (a + b),
      𝔈 (cliffordConj x) = cliffordConjCoordinates (a + b) (𝔈 x) := fun x =>
      (cliffordConjCoordinates_apply x).symm
  have hmc : ∀ {X : Type} [TopologicalSpace X] {u v : X → EuclideanCliffordCoordinates (a + b)},
      Continuous u → Continuous v → Continuous fun x => cliffordMulCoord (a + b) (u x) (v x) :=
    fun hu hv => ((cliffordMulCoord _).continuous.comp hu).clm_apply hv
  have hcont : Continuous fun p : unitSphere a × unitSphere b =>
      𝔈 (cliffordConj (φ p.1 * ψ p.2) * (φ' p.1 * ψ' p.2)) := by
    simp only [hmul, hconj]
    exact hmc ((cliffordConjCoordinates _).continuous.comp
      (hmc (hφ.comp continuous_fst) (hψ.comp continuous_snd)))
      (hmc (hφ'.comp continuous_fst) (hψ'.comp continuous_snd))
  unfold biSphereInner biSphereMeasure
  rw [integral_prod_symm _ (hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω₂ => ?_)
  set L : EuclideanCliffordCoordinates (a + b) →L[ℝ] EuclideanCliffordCoordinates (a + b) :=
    ((cliffordMulCoord (a + b)).flip (𝔈 (ψ' ω₂))).comp
      (cliffordMulCoord (a + b) (𝔈 (cliffordConj (ψ ω₂))))
  have hL : ∀ c, L c = 𝔈 (cliffordConj (ψ ω₂) * (𝔈).symm c * ψ' ω₂) := fun c => by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hmul,
      LinearEquiv.apply_symm_apply]
  have hint : Integrable (fun ω₁ => 𝔈 (cliffordConj (φ ω₁) * φ' ω₁)) (sphereMeasure a) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    simp only [hmul, hconj]
    exact hmc ((cliffordConjCoordinates _).continuous.comp hφ) hφ'
  show ∫ ω₁, 𝔈 (cliffordConj (φ ω₁ * ψ ω₂) * (φ' ω₁ * ψ' ω₂)) ∂sphereMeasure a =
    𝔈 (cliffordConj (ψ ω₂) *
      (𝔈).symm (∫ ω₁, 𝔈 (cliffordConj (φ ω₁) * φ' ω₁) ∂sphereMeasure a) * ψ' ω₂)
  rw [← hL, ← L.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω₁ => ?_)
  simp only [hL, LinearEquiv.symm_apply_apply, cliffordConj_mul, mul_assoc]

/-- **Products of orthogonal factors are orthogonal on `S^{a−1} × S^{b−1}`**: if
`∫ φ̄ φ' = 0`, or if `∫ φ̄ φ'` is a real number and `∫ ψ̄ ψ' = 0`, then
`(φ(ω₁) ψ(ω₂), φ'(ω₁) ψ'(ω₂)) = 0`. The second case needs the realness: Clifford-valued
`∫ φ̄ φ` need not commute with `ψ̄`. -/
theorem biSphereInner_mul_mul_eq_zero {φ φ' : unitSphere a → EuclideanCliffordAlgebra (a + b)}
    {ψ ψ' : unitSphere b → EuclideanCliffordAlgebra (a + b)}
    (hφ : Continuous fun ω => 𝔈 (φ ω)) (hφ' : Continuous fun ω => 𝔈 (φ' ω))
    (hψ : Continuous fun ω => 𝔈 (ψ ω)) (hψ' : Continuous fun ω => 𝔈 (ψ' ω))
    (h : (∫ ω₁, 𝔈 (cliffordConj (φ ω₁) * φ' ω₁) ∂sphereMeasure a) = 0 ∨
      ((∃ c : ℝ, (𝔈).symm (∫ ω₁, 𝔈 (cliffordConj (φ ω₁) * φ' ω₁) ∂sphereMeasure a) =
          algebraMap ℝ _ c) ∧
        (∫ ω₂, 𝔈 (cliffordConj (ψ ω₂) * ψ' ω₂) ∂sphereMeasure b) = 0)) :
    biSphereInner (fun p => φ p.1 * ψ p.2) (fun p => φ' p.1 * ψ' p.2) = 0 := by
  rw [biSphereInner_mul_mul hφ hφ' hψ hψ']
  rcases h with h | ⟨⟨c, hc⟩, h⟩
  · simp [h]
  · rw [hc]
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, map_smul]
    rw [integral_smul, h, smul_zero, map_zero]

/-- **`∫ φ̄ φ` is real when `φ̄ φ` is**, as for functions with values in the Clifford group
`Γ(0, m) ∪ {0}`, where `x̄ x = |x|²` ([DSS92, II.4, Theorem 4.5, p. 262]). -/
theorem exists_integral_conj_mul_self_eq_algebraMap {n : ℕ}
    {φ : unitSphere n → EuclideanCliffordAlgebra (a + b)}
    (hreal : ∀ ω, ∃ c : ℝ, cliffordConj (φ ω) * φ ω = algebraMap ℝ _ c) :
    ∃ c : ℝ, (𝔈).symm (∫ ω, 𝔈 (cliffordConj (φ ω) * φ ω) ∂sphereMeasure n) = algebraMap ℝ _ c := by
  choose N hN using hreal
  refine ⟨∫ ω, N ω ∂sphereMeasure n, ?_⟩
  have h : ∀ ω, 𝔈 (cliffordConj (φ ω) * φ ω) = N ω • 𝔈 1 := fun ω => by
    rw [hN, Algebra.algebraMap_eq_smul_one, map_smul]
  simp only [h, integral_smul_const, map_smul, LinearEquiv.symm_apply_apply,
    Algebra.algebraMap_eq_smul_one]

/-- **Theorem 4.5, the basis elements `M^{(i,j)}_{k,ℓ}` for the same `(k, ℓ)` are orthogonal**
([DSS92, II.4, Theorem 4.5 and its proof, pp. 262–263]): for `f, g ∈ M⁺_{(k,ℓ)}` whose
restrictions to `S^{a−1} × S^{b−1}` are products `φ(ω₁) ψ(ω₂)`, `φ'(ω₁) ψ'(ω₂)` (the source's
`P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)`), `S_{s,k,ℓ} f ⊥ S_{s,k,ℓ} g` in `L₂(S^{a+b−1})` when `∫ φ̄ φ' = 0`, or
when `∫ φ̄ φ'` is real and `∫ ψ̄ ψ' = 0`. -/
theorem sphereInner_jacobiFactor_eq_zero_of_mul (ha : 0 < a) (hb : 0 < b) {k l s : ℕ}
    {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) (hkl : k + l ≤ s)
    {φ φ' : unitSphere a → EuclideanCliffordAlgebra (a + b)}
    {ψ ψ' : unitSphere b → EuclideanCliffordAlgebra (a + b)}
    (hfφ : biSphereRestrict f = fun p => φ p.1 * ψ p.2)
    (hgφ : biSphereRestrict g = fun p => φ' p.1 * ψ' p.2)
    (hφ : Continuous fun ω => 𝔈 (φ ω)) (hφ' : Continuous fun ω => 𝔈 (φ' ω))
    (hψ : Continuous fun ω => 𝔈 (ψ ω)) (hψ' : Continuous fun ω => 𝔈 (ψ' ω))
    (h : (∫ ω₁, 𝔈 (cliffordConj (φ ω₁) * φ' ω₁) ∂sphereMeasure a) = 0 ∨
      ((∃ c : ℝ, (𝔈).symm (∫ ω₁, 𝔈 (cliffordConj (φ ω₁) * φ' ω₁) ∂sphereMeasure a) =
          algebraMap ℝ _ c) ∧
        (∫ ω₂, 𝔈 (cliffordConj (ψ ω₂) * ψ' ω₂) ∂sphereMeasure b) = 0)) :
    sphereInner
        (sphereRestrict (a + b) (jacobiFactor (firstBlock a b) (secondBlock a b) s k l f))
        (sphereRestrict (a + b) (jacobiFactor (firstBlock a b) (secondBlock a b) s k l g)) = 0 :=
  sphereInner_jacobiFactor_eq_zero_of_biSphereInner_eq_zero ha hb hf hg hkl (by
    rw [hfφ, hgφ]; exact biSphereInner_mul_mul_eq_zero hφ hφ' hψ hψ' h)

end Factorized

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicProducts
public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicDimension

/-!
# The products `P(x₁) Q(x₂)` form a basis of `M⁺_{(k,ℓ)}`

Theorem 4.5 of [DSS92, II.4, pp. 262–263] takes bases `P_k^{(i)}` of `M⁺(m₁; k)` and `P_ℓ^{(j)}` of
`M⁺(m₂; ℓ)` and builds from the products `P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)` a basis of `M⁺_{(k,ℓ)}`;
its proof (p. 263) checks that the products lie in `M⁺_{(k,ℓ)}` and concludes from Lemma 4.1
(p. 254), `dim M⁺_{(k,ℓ)} = dim M⁺(m₁; k) · dim M⁺(m₂; ℓ)`. This file supplies the missing step,
that the products are linearly independent, for `ℝ^{a+b} = ℝ^a × ℝ^b`, `a, b ≥ 1`.

* `cliffordMap_basis_mul_cliffordMap_basis`, `polyEmbed_mul_polyEmbed_cliffordMonomialBasis` —
  `(e_S xᵘ)(x₁) · (e_T xᵛ)(x₂) = e_{S ⊔ T} x^{u ⊔ v}`, the first block's indices first.
* `productIndex_injective`, `blockProduct_injective` — so `F ⊗ G ↦ F(x₁) G(x₂)` sends the basis
  `(e_S xᵘ) ⊗ (e_T xᵛ)` of `CliffordPolynomial a ⊗ CliffordPolynomial b` injectively onto basis
  vectors, and is injective.
* `range_separatelyMonogenicProduct` — **the products span `M⁺_{(k,ℓ)}`**: `P ⊗ Q ↦ P(x₁) Q(x₂)`
  on `M⁺(a; k) ⊗ M⁺(b; ℓ)` is injective, lands in `M⁺_{(k,ℓ)}`
  (`Harmonic/Polyaxial/SeparatelyMonogenicProducts.lean`), and the dimensions agree by Lemma 4.1
  (`Spherical/Polyaxial/SeparatelyMonogenicDimension.lean`).
* `separatelyMonogenicProductEquiv`, `separatelyMonogenicProductBasis` — **Theorem 4.5, the basis**:
  `M⁺(a; k) ⊗ M⁺(b; ℓ) ≃ M⁺_{(k,ℓ)}`, and for bases `(Pᵢ)`, `(Q_j)` the products `Pᵢ(x₁) Q_j(x₂)`
  form a basis of `M⁺_{(k,ℓ)}`.

## Deviations from the source

The source's bases are `Γ(0, m_j) ∪ {0}`-valued; here any bases will do, since
`P(x₁) Q(x₂) ∈ M⁺_{(k,ℓ)}` needs no parity of `P`. Orthogonality of the resulting
`S_{s,k,ℓ} Pᵢ(x₁)Q_j(x₂)` is `sphereInner_jacobiFactor_polyEmbed_mul_eq_zero`, which keeps the
source's realness of `(Pᵢ, Pᵢ)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "map₁" => CliffordAlgebra.map (coordExtendIsometry (Fin.castAddEmb b))
local notation "map₂" => CliffordAlgebra.map (coordExtendIsometry (Fin.natAddEmb a))

/-- The sorted list of `S ⊔ T ⊆ Fin (a + b)`: the first block's indices come first. -/
theorem sort_map_union_map (S : Finset (Fin a)) (T : Finset (Fin b)) :
    (S.map (Fin.castAddEmb b) ∪ T.map (Fin.natAddEmb a)).sort =
      S.sort.map (Fin.castAdd b) ++ T.sort.map (Fin.natAdd a) := by
  classical
  set l := S.sort.map (Fin.castAdd b) ++ T.sort.map (Fin.natAdd a)
  have hpair : l.Pairwise (· ≤ ·) := by
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · refine List.pairwise_map.2 ((Finset.pairwise_sort S (· ≤ ·)).imp fun {i j} h => ?_)
      exact Fin.le_def.2 (by simpa only [Fin.val_castAdd] using Fin.le_def.1 h)
    · refine List.pairwise_map.2 ((Finset.pairwise_sort T (· ≤ ·)).imp fun {i j} h => ?_)
      exact Fin.le_def.2 (by simpa only [Fin.val_natAdd] using Nat.add_le_add_left (Fin.le_def.1 h) a)
    · intro x hx y hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]
      have := i.2
      omega
  have hnodup : l.Nodup := by
    refine List.nodup_append.2 ⟨(Finset.sort_nodup S _).map (Fin.castAdd_injective a b),
      (Finset.sort_nodup T _).map (Fin.natAdd_injective b a), ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    have h := congrArg Fin.val hxy
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h
    have := i.2
    omega
  have hset : l.toFinset = S.map (Fin.castAddEmb b) ∪ T.map (Fin.natAddEmb a) := by
    ext x
    simp [l, Finset.mem_sort, eq_comm]
  rw [← hset]
  exact (List.toFinset_sort _ hnodup).2 hpair

/-- **`map₁(e_S) map₂(e_T) = e_{S ⊔ T}`**: the product of the embedded basis monomials of the two
blocks is the basis monomial of the union. -/
theorem cliffordMap_basis_mul_cliffordMap_basis (S : Finset (Fin a)) (T : Finset (Fin b)) :
    map₁ (euclideanCliffordBasis a S) * map₂ (euclideanCliffordBasis b T) =
      euclideanCliffordBasis (a + b) (S.map (Fin.castAddEmb b) ∪ T.map (Fin.natAddEmb a)) := by
  simp only [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial, sort_map_union_map,
    List.map_append, List.prod_append, map_list_prod, List.map_map]
  congr 2 <;> exact List.map_congr_left fun i _ => cliffordMap_coordExtend_generator _ i

local notation "L" => polyEmbed (Fin.castAddEmb b)
local notation "R" => polyEmbed (Fin.natAddEmb a)

theorem natAdd_ne_castAdd (i : Fin a) (j : Fin b) : Fin.natAdd a j ≠ Fin.castAdd b i := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  have := i.2
  omega

theorem castAdd_mem_union_iff (S : Finset (Fin a)) (T : Finset (Fin b)) (i : Fin a) :
    Fin.castAdd b i ∈ S.map (Fin.castAddEmb b) ∪ T.map (Fin.natAddEmb a) ↔ i ∈ S := by
  simp [natAdd_ne_castAdd]

theorem natAdd_mem_union_iff (S : Finset (Fin a)) (T : Finset (Fin b)) (j : Fin b) :
    Fin.natAdd a j ∈ S.map (Fin.castAddEmb b) ∪ T.map (Fin.natAddEmb a) ↔ j ∈ T := by
  simp [(natAdd_ne_castAdd _ _).symm]

/-- The exponent of `x₁ᵘ x₂ᵛ` on `ℝ^{a+b}`. -/
def blockExponent (u : Fin a →₀ ℕ) (v : Fin b →₀ ℕ) : Fin (a + b) →₀ ℕ :=
  u.mapDomain (Fin.castAddEmb b) + v.mapDomain (Fin.natAddEmb a)

theorem blockExponent_castAdd (u : Fin a →₀ ℕ) (v : Fin b →₀ ℕ) (i : Fin a) :
    blockExponent u v (Fin.castAdd b i) = u i := by
  have h := Finsupp.mapDomain_apply_of_injective (Fin.castAddEmb b).injective u i
  rw [blockExponent, Finsupp.add_apply, ← Fin.coe_castAddEmb, h, Finsupp.mapDomain_of_notMem_range,
    add_zero]
  rintro ⟨j, hj⟩
  exact natAdd_ne_castAdd i j hj

theorem blockExponent_natAdd (u : Fin a →₀ ℕ) (v : Fin b →₀ ℕ) (j : Fin b) :
    blockExponent u v (Fin.natAdd a j) = v j := by
  have h := Finsupp.mapDomain_apply_of_injective (Fin.natAddEmb a).injective v j
  rw [blockExponent, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range, zero_add]
  · exact h
  rintro ⟨i, hi⟩
  exact natAdd_ne_castAdd i j hi.symm

/-- The index `(S ⊔ T, u ⊔ v)` of the product of the monomials `e_S xᵘ` and `e_T xᵛ`. -/
def productIndex (p : (Finset (Fin a) × (Fin a →₀ ℕ)) × (Finset (Fin b) × (Fin b →₀ ℕ))) :
    Finset (Fin (a + b)) × (Fin (a + b) →₀ ℕ) :=
  (p.1.1.map (Fin.castAddEmb b) ∪ p.2.1.map (Fin.natAddEmb a), blockExponent p.1.2 p.2.2)

theorem productIndex_injective : Function.Injective (productIndex (a := a) (b := b)) := by
  rintro ⟨⟨S, u⟩, ⟨T, v⟩⟩ ⟨⟨S', u'⟩, ⟨T', v'⟩⟩ h
  simp only [productIndex, Prod.mk.injEq] at h
  obtain ⟨hS, hu⟩ := h
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · ext i
    rw [← castAdd_mem_union_iff S T, hS, castAdd_mem_union_iff]
  · ext i
    rw [← blockExponent_castAdd u v, hu, blockExponent_castAdd]
  · ext j
    rw [← natAdd_mem_union_iff S T, hS, natAdd_mem_union_iff]
  · ext j
    rw [← blockExponent_natAdd u v, hu, blockExponent_natAdd]

/-- **`(e_S xᵘ)(x₁) (e_T xᵛ)(x₂) = e_{S ⊔ T} x^{u ⊔ v}`**. -/
theorem polyEmbed_mul_polyEmbed_cliffordMonomialBasis (S : Finset (Fin a)) (u : Fin a →₀ ℕ)
    (T : Finset (Fin b)) (v : Fin b →₀ ℕ) :
    L (cliffordMonomialBasis a (S, u)) * R (cliffordMonomialBasis b (T, v)) =
      cliffordMonomialBasis (a + b) (productIndex ((S, u), (T, v))) := by
  rw [cliffordMonomialBasis_apply, cliffordMonomialBasis_apply, polyEmbed_tmul, polyEmbed_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, cliffordMap_basis_mul_cliffordMap_basis,
    MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    productIndex, cliffordMonomialBasis_apply]
  rfl

/-- The product `F ⊗ G ↦ F(x₁) G(x₂)` of Clifford polynomials on the two blocks. -/
def blockProduct : CliffordPolynomial a ⊗[ℝ] CliffordPolynomial b →ₗ[ℝ] CliffordPolynomial (a + b) :=
  TensorProduct.lift ((LinearMap.mul ℝ _).compl₁₂ (L).toLinearMap (R).toLinearMap)

theorem blockProduct_tmul (F : CliffordPolynomial a) (G : CliffordPolynomial b) :
    blockProduct (F ⊗ₜ[ℝ] G) = L F * R G :=
  rfl

/-- **`F ⊗ G ↦ F(x₁) G(x₂)` is injective**: it sends the basis `(e_S xᵘ) ⊗ (e_T xᵛ)` injectively
to the basis `e_{S ⊔ T} x^{u ⊔ v}`. -/
theorem blockProduct_injective : Function.Injective (blockProduct (a := a) (b := b)) := by
  let B := (cliffordMonomialBasis a).tensorProduct (cliffordMonomialBasis b)
  refine LinearMap.injective_of_linearIndependent (v := B) B.span_eq ?_
  convert (cliffordMonomialBasis (a + b)).linearIndependent.comp _ productIndex_injective
  ext1 ⟨⟨S, u⟩, ⟨T, v⟩⟩
  simp only [Function.comp_apply, B, Module.Basis.tensorProduct_apply, blockProduct_tmul,
    polyEmbed_mul_polyEmbed_cliffordMonomialBasis]

/-- The product map `M⁺(a; k) ⊗ M⁺(b; ℓ) → CliffordPolynomial (a + b)`, `P ⊗ Q ↦ P(x₁) Q(x₂)`. -/
def separatelyMonogenicProduct (k l : ℕ) :
    HomogeneousMonogenicPolynomial a k ⊗[ℝ] HomogeneousMonogenicPolynomial b l →ₗ[ℝ]
      CliffordPolynomial (a + b) :=
  blockProduct ∘ₗ TensorProduct.map (Submodule.subtype _) (Submodule.subtype _)

theorem separatelyMonogenicProduct_tmul (k l : ℕ) (P : HomogeneousMonogenicPolynomial a k)
    (Q : HomogeneousMonogenicPolynomial b l) :
    separatelyMonogenicProduct k l (P ⊗ₜ[ℝ] Q) = L P * R Q :=
  rfl

theorem separatelyMonogenicProduct_injective (k l : ℕ) :
    Function.Injective (separatelyMonogenicProduct (a := a) (b := b) k l) :=
  blockProduct_injective.comp (TensorProduct.map_injective_of_flat_flat _ _
    (Submodule.subtype_injective _) (Submodule.subtype_injective _))

theorem range_separatelyMonogenicProduct_le (k l : ℕ) :
    LinearMap.range (separatelyMonogenicProduct (a := a) (b := b) k l) ≤
      separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l := by
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul P Q => exact polyEmbed_mul_mem_separatelyMonogenicSubmodule P.2 Q.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- **The products `P(x₁) Q(x₂)` span `M⁺_{(k,ℓ)}`**: the injective product map has range of
dimension `dim M⁺(a; k) · dim M⁺(b; ℓ) = dim M⁺_{(k,ℓ)}` (Lemma 4.1). -/
theorem range_separatelyMonogenicProduct (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    LinearMap.range (separatelyMonogenicProduct (a := a) (b := b) k l) =
      separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l :=
  Submodule.eq_of_le_of_finrank_eq (range_separatelyMonogenicProduct_le k l) (by
    rw [LinearMap.finrank_range_of_inj (separatelyMonogenicProduct_injective k l),
      Module.finrank_tensorProduct, finrank_separatelyMonogenicSubmodule_eq_mul ha hb])

/-- `M⁺(a; k) ⊗ M⁺(b; ℓ) ≃ M⁺_{(k,ℓ)}`, `P ⊗ Q ↦ P(x₁) Q(x₂)`. -/
def separatelyMonogenicProductEquiv (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    HomogeneousMonogenicPolynomial a k ⊗[ℝ] HomogeneousMonogenicPolynomial b l ≃ₗ[ℝ]
      separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l :=
  (LinearEquiv.ofInjective _ (separatelyMonogenicProduct_injective k l)).trans
    (LinearEquiv.ofEq _ _ (range_separatelyMonogenicProduct ha hb k l))

theorem separatelyMonogenicProductEquiv_apply (ha : 0 < a) (hb : 0 < b) (k l : ℕ)
    (z : HomogeneousMonogenicPolynomial a k ⊗[ℝ] HomogeneousMonogenicPolynomial b l) :
    (separatelyMonogenicProductEquiv ha hb k l z : CliffordPolynomial (a + b)) =
      separatelyMonogenicProduct k l z :=
  rfl

/-- **The products of bases form a basis of `M⁺_{(k,ℓ)}`**. -/
def separatelyMonogenicProductBasis (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {ι κ : Type*}
    (B : Module.Basis ι ℝ (HomogeneousMonogenicPolynomial a k))
    (C : Module.Basis κ ℝ (HomogeneousMonogenicPolynomial b l)) :
    Module.Basis (ι × κ) ℝ (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) :=
  (B.tensorProduct C).map (separatelyMonogenicProductEquiv ha hb k l)

theorem separatelyMonogenicProductBasis_apply (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {ι κ : Type*}
    (B : Module.Basis ι ℝ (HomogeneousMonogenicPolynomial a k))
    (C : Module.Basis κ ℝ (HomogeneousMonogenicPolynomial b l)) (i : ι) (j : κ) :
    (separatelyMonogenicProductBasis ha hb B C (i, j) : CliffordPolynomial (a + b)) =
      L (B i) * R (C j) := by
  rw [separatelyMonogenicProductBasis, Module.Basis.map_apply, Module.Basis.tensorProduct_apply,
    separatelyMonogenicProductEquiv_apply, separatelyMonogenicProduct_tmul]

end CliffordAnalysis

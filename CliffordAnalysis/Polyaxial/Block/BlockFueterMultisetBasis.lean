/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterMultisetBasis
public import CliffordAnalysis.Polyaxial.Block.BlockCliffordBasis

/-!
# The basis `V_{(α)} e_A` of `N` blocks indexed by tuples of multisets

[DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245, and the remark after it, p. 246] for
`ℝ^m = ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}`: the products `V_{(α)}(x) = ∏ⱼ V_{α_j}(x_j)` of the blocks'
Fueter polynomials, indexed by the tuples of combinations `(α) = (α₀, …, α_{N−1})`, `α_j` a
multiset of size `k_j` of `{1, …, a_j}`, times a basis `wᵢ` of `V`, form a basis of the inner
separately spherical monogenics of degree `(k)`. `Polyaxial/Block/BlockFueterExpansion.lean` and
`Polyaxial/Block/BlockCliffordBasis.lean` index by tuples of words with families symmetric in each
word; this file indexes literally by tuples of multisets (`Sym`, through
`Harmonic/Polyaxial/BlockFueterMultisetBasis.lean`), proves the family is a `Basis`, and counts it.

* `polySymOfWord`, `polySymWordCount` — the tuple of multisets of a tuple of words, and the
  number of tuples of words over a tuple of multisets; `polyFueterSymProduct ρ α x` — `V_{(α)}`
  acting on `W`; `polyBlockFueterProduct_eq_polyFueterSymProduct` — `V_{(s)} = V_{(α)}` for `(α)`
  the multisets of `(s)`.
* `polySepHomogeneousMonogenic ρ k` — the real space of `F` with `IsSepDiagPoly ρ k F`.
* `eq_zero_of_sum_polyFueterSymProduct_eq_zero` — **linear independence over the tuples of
  multisets**; `eq_sum_polyFueterSymProduct` — **the expansion**
  `F(x) = ∑_{(α)} V_{(α)}(x) c_{(α)}(F)`.
* `polyFueterSymBasis hcomm bW` — **the basis** `x ↦ V_{(α)}(x) wᵢ`, under the commutation
  hypothesis of (i) (`PolyBlockEvenCommute`); `finrank_polySepHomogeneousMonogenic` —
  `dim = (∏ⱼ C(a_j + k_j − 1, k_j)) · dim W`.
* `polyCliffordFueterSymBasis a k` — in the source's setting `V = Cl_{0,m}`, block `j` acting by
  left multiplication through `ι_j`: the basis `x ↦ V_{(α)}(x) e_A`, `A ⊆ {0, …, m − 1}`;
  `finrank_polySepHomogeneousMonogenic_sourceBlockAction` — `dim = 2^m ∏ⱼ C(a_j + k_j − 1, k_j)`;
  `finrank_polySepHomogeneousMonogenic_eq_prod` — **the product formula**
  `dim M⁺_{(k)} = ∏ⱼ dim M⁺(a_j + 1; k_j)`, with the dimensions of
  `Polynomial/MonogenicDimension.lean`, and `finrank_polySepHomogeneousMonogenic_eq_prod_block`,
  the same with the one-block spaces of `Harmonic/Polyaxial/BlockFueterMultisetBasis.lean`.

## Deviations from the source

The blocks have dimensions `a_j + 1`, the first coordinate of each playing the source's
`x_j^{(1)}`, so the combinations are multisets of `{1, …, a_j}`. "Polynomial" is read as
`IsSepDiagPoly` (homogeneous and monogenic in each block, slice by slice), values in a
finite-dimensional real normed space `W` with block actions `ρ_j`; the basis needs the
commutation hypothesis of Theorem 3.3.1 (i), which holds in the source's setting
(`polyBlockEvenCommute_sourceBlockAction`). The coefficients of the expansion are left as sums of
the mixed derivatives over the tuples of words of `(α)`, not reduced to `(1/α!) ∂^{(α)} F(0)`.
The product formula is a comparison of dimensions; for two blocks it agrees with Lemma 4.1 of
`Spherical/Polyaxial/SeparatelyMonogenicDimension.lean`, but no identification of the two spaces is made.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {N : ℕ} {a k : Fin N → ℕ}

/-- The tuple of multisets `(α_j)_j` of a tuple of words `(s_j)_j`. -/
def polySymOfWord (s : ∀ j, Fin (k j) → Fin (a j)) : ∀ j, Sym (Fin (a j)) (k j) :=
  fun j => symOfWord (s j)

/-- Permuting the letters of one word does not change the tuple of multisets. -/
theorem polySymOfWord_update_comp_perm (s : ∀ j, Fin (k j) → Fin (a j)) (j : Fin N)
    (σ : Equiv.Perm (Fin (k j))) :
    polySymOfWord (Function.update s j (s j ∘ σ)) = polySymOfWord s := by
  funext i
  by_cases h : i = j
  · subst h
    simp only [polySymOfWord, Function.update_self, symOfWord_comp_perm]
  · simp only [polySymOfWord, Function.update_of_ne h]

/-- The number of tuples of words with tuple of multisets `α`. -/
def polySymWordCount (α : ∀ j, Sym (Fin (a j)) (k j)) : ℕ :=
  (Finset.univ.filter fun s : ∀ j, Fin (k j) → Fin (a j) => polySymOfWord s = α).card

/-- Every tuple of multisets is the tuple of multisets of a tuple of words. -/
theorem polySymWordCount_pos (α : ∀ j, Sym (Fin (a j)) (k j)) : 0 < polySymWordCount α :=
  Finset.card_pos.2 ⟨fun j => symWord (α j), by
    simp [polySymOfWord, funext_iff]⟩

/-- The product `ρ₀(V_{α₀}(x₀)) ⋯ ρ_{N−1}(V_{α_{N−1}}(x_{N−1}))` of the blocks' Fueter
polynomials indexed by multisets. -/
def polyFueterSymProduct (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (α : ∀ j, Sym (Fin (a j)) (k j)) (x : ∀ j, EuclideanPoint (a j + 1)) : Module.End ℝ W :=
  (List.ofFn fun j => ρ j (blockFueterSym (α j) (x j))).prod

/-- `V_{(s)} = V_{(α)}` for `(α)` the tuple of multisets of `(s)`. -/
theorem polyBlockFueterProduct_eq_polyFueterSymProduct
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (s : ∀ j, Fin (k j) → Fin (a j)) (x : ∀ j, EuclideanPoint (a j + 1)) :
    polyBlockFueterProduct ρ s x = polyFueterSymProduct ρ (polySymOfWord s) x := by
  simp only [polyBlockFueterProduct, polyFueterSymProduct, polySymOfWord,
    blockFueterPolynomial_eq_blockFueterSym]

/-- `V_{(α)}` is `V_{(s)}` for the chosen words of the multisets. -/
theorem polyFueterSymProduct_eq (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (α : ∀ j, Sym (Fin (a j)) (k j)) (x : ∀ j, EuclideanPoint (a j + 1)) :
    polyFueterSymProduct ρ α x = polyBlockFueterProduct ρ (fun j => symWord (α j)) x := rfl

/-- **Linear independence over the tuples of multisets** [DSS92, II.3.3, Theorem 3.3.1 (ii),
p. 245]: if `∑_{(α)} V_{(α)}(x) c_{(α)} = 0` for all `x`, then every `c_{(α)}` vanishes. -/
theorem eq_zero_of_sum_polyFueterSymProduct_eq_zero
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {c : (∀ j, Sym (Fin (a j)) (k j)) → W}
    (h0 : ∀ x, ∑ α, polyFueterSymProduct ρ α x (c α) = 0) : c = 0 := by
  classical
  have hd := eq_zero_of_sum_polyBlockFueterProduct_eq_zero ρ
    (c := fun s => ((polySymWordCount (polySymOfWord s) : ℝ))⁻¹ • c (polySymOfWord s))
    (fun s j σ => by simp only [polySymOfWord_update_comp_perm]) (fun x => by
      rw [← Finset.sum_fiberwise Finset.univ polySymOfWord, ← h0 x]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_congr rfl fun s hs => by
        rw [polyBlockFueterProduct_eq_polyFueterSymProduct, (Finset.mem_filter.1 hs).2],
        Finset.sum_const, map_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [show ((Finset.univ.filter fun s => polySymOfWord s = α).card : ℝ) =
        polySymWordCount α from rfl, mul_inv_cancel₀
        (by exact_mod_cast (polySymWordCount_pos α).ne'), one_smul])
  funext α
  have h := congrFun hd (fun j => symWord (α j))
  have hα : polySymOfWord (fun j => symWord (α j)) = α := funext fun j => symOfWord_symWord _
  simp only [hα, Pi.zero_apply, smul_eq_zero, inv_eq_zero, Nat.cast_eq_zero,
    (polySymWordCount_pos α).ne', false_or] at h
  exact h

/-- **The space of inner separately spherical monogenics of degree `(k)`**: the `F` that are, in
each block `j`, homogeneous of degree `k_j` and monogenic (`IsSepDiagPoly`). -/
def polySepHomogeneousMonogenic (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (k : Fin N → ℕ) : Submodule ℝ ((∀ j, EuclideanPoint (a j + 1)) → W) where
  carrier := {F | IsSepDiagPoly ρ k F}
  zero_mem' := fun j _ => (blockHomogeneousMonogenic (ρ j) (k j)).zero_mem
  add_mem' := fun hF hG j x => (blockHomogeneousMonogenic (ρ j) (k j)).add_mem (hF j x) (hG j x)
  smul_mem' := fun c _ hF j x => (blockHomogeneousMonogenic (ρ j) (k j)).smul_mem c (hF j x)

/-- Membership in `polySepHomogeneousMonogenic`. -/
theorem mem_polySepHomogeneousMonogenic
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    {F : (∀ j, EuclideanPoint (a j + 1)) → W} :
    F ∈ polySepHomogeneousMonogenic ρ k ↔ IsSepDiagPoly ρ k F :=
  Iff.rfl

/-- The hypothesis of Theorem 3.3.1 (i) for `N` blocks: for `i ≠ j`, `ρ_i(e_p e_q)` commutes with
`ρ_j(e_r)`. -/
def PolyBlockEvenCommute (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) :
    Prop :=
  ∀ i j, i ≠ j → ∀ (p q : Fin (a i + 1)) (r : Fin (a j + 1)),
    Commute (ρ i (CliffordAlgebra.ι (euclideanQuadraticForm (a i + 1)) (standardBasisVector p) *
      CliffordAlgebra.ι (euclideanQuadraticForm (a i + 1)) (standardBasisVector q)))
      (ρ j (CliffordAlgebra.ι (euclideanQuadraticForm (a j + 1)) (standardBasisVector r)))

/-- **(i)** for the multisets: `x ↦ V_{(α)}(x) w` lies in the space. -/
theorem polyFueterSymProduct_mem [FiniteDimensional ℝ W]
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    (hcomm : PolyBlockEvenCommute ρ) (α : ∀ j, Sym (Fin (a j)) (k j)) (w : W) :
    (fun x => polyFueterSymProduct ρ α x w) ∈ polySepHomogeneousMonogenic ρ k :=
  isSepDiagPoly_polyBlockFueterProduct hcomm _ w

/-- **The expansion over the tuples of multisets** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245]:
`F(x) = ∑_{(α)} V_{(α)}(x) c_{(α)}(F)`, with `c_{(α)}(F) = (∏ⱼ kⱼ!)⁻¹ ∑_{(s) ↦ (α)} a_{(s)}(F)`
the sum of the mixed derivatives over the tuples of words of `(α)`. -/
theorem eq_sum_polyFueterSymProduct [FiniteDimensional ℝ W]
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {F : (∀ j, EuclideanPoint (a j + 1)) → W} (hF : IsSepDiagPoly ρ k F)
    (x : ∀ j, EuclideanPoint (a j + 1)) :
    F x = ∑ α : ∀ j, Sym (Fin (a j)) (k j), polyFueterSymProduct ρ α x
      ((∏ j, ((k j).factorial : ℝ))⁻¹ •
        ∑ s ∈ Finset.univ.filter (fun s => polySymOfWord s = α), polyBlockTaylorCoeff s F) := by
  rw [hF.eq_sum_polyBlockFueterProduct x, ← Finset.sum_fiberwise Finset.univ polySymOfWord,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [polyBlockFueterProduct_eq_polyFueterSymProduct, (Finset.mem_filter.1 hs).2]

/-- The family `((α), i) ↦ V_{(α)}(·) wᵢ` in the space, `wᵢ` a basis of `W`. -/
def polyFueterSymFamily [FiniteDimensional ℝ W]
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    (hcomm : PolyBlockEvenCommute ρ) {ι : Type*} (bW : Module.Basis ι ℝ W)
    (q : (∀ j, Sym (Fin (a j)) (k j)) × ι) : polySepHomogeneousMonogenic ρ k :=
  ⟨fun x => polyFueterSymProduct ρ q.1 x (bW q.2), polyFueterSymProduct_mem hcomm q.1 (bW q.2)⟩

/-- **The `V_{(α)} wᵢ` are linearly independent** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245;
remark, p. 246]. -/
theorem linearIndependent_polyFueterSymFamily [FiniteDimensional ℝ W]
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    (hcomm : PolyBlockEvenCommute ρ) {ι : Type*} [Fintype ι] (bW : Module.Basis ι ℝ W) :
    LinearIndependent ℝ (polyFueterSymFamily (k := k) hcomm bW) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : ∀ x, ∑ α, polyFueterSymProduct ρ α x (∑ i, g (α, i) • bW i) = 0 := fun x => by
    have := congrFun (congrArg Subtype.val hg) x
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      polyFueterSymFamily, Fintype.sum_prod_type, ZeroMemClass.coe_zero,
      Pi.zero_apply] at this
    simpa only [map_sum, map_smul] using this
  have hc := eq_zero_of_sum_polyFueterSymProduct_eq_zero ρ h0
  rintro ⟨α, i⟩
  exact (Fintype.linearIndependent_iff.1 bW.linearIndependent) _ (congrFun hc α) i

/-- **The `V_{(α)} wᵢ` span the space** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245; remark,
p. 246]. -/
theorem span_polyFueterSymFamily [FiniteDimensional ℝ W]
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    (hcomm : PolyBlockEvenCommute ρ) {ι : Type*} [Fintype ι] (bW : Module.Basis ι ℝ W) :
    ⊤ ≤ Submodule.span ℝ (Set.range (polyFueterSymFamily (k := k) hcomm bW)) := by
  classical
  rintro ⟨F, hF⟩ -
  obtain ⟨C, hC⟩ : ∃ C : (∀ j, Sym (Fin (a j)) (k j)) → W,
      ∀ x, F x = ∑ α, polyFueterSymProduct ρ α x (C α) :=
    ⟨_, eq_sum_polyFueterSymProduct ρ hF⟩
  have hF' : (⟨F, hF⟩ : polySepHomogeneousMonogenic ρ k) =
      ∑ q : (∀ j, Sym (Fin (a j)) (k j)) × ι, bW.repr (C q.1) q.2 •
        polyFueterSymFamily hcomm bW q := by
    refine Subtype.ext (funext fun x => ?_)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      polyFueterSymFamily, Fintype.sum_prod_type]
    rw [hC x]
    refine Finset.sum_congr rfl fun α _ => ?_
    conv_lhs => rw [← bW.sum_repr (C α)]
    simp only [map_sum, map_smul]
  rw [hF']
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

/-- **The basis of Theorem 3.3.1 (ii) for `N` blocks** [DSS92, II.3.3, p. 245, and the remark
after it, p. 246]: the `x ↦ V_{(α)}(x) wᵢ`, `(α) = (α₀, …, α_{N−1})` a tuple of multisets
(`α_j` of size `k_j` of `{1, …, a_j}`) and `wᵢ` a basis of `W`, form a basis of the inner
separately spherical monogenics of degree `(k)`. -/
def polyFueterSymBasis [FiniteDimensional ℝ W]
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    (hcomm : PolyBlockEvenCommute ρ) {ι : Type*} [Fintype ι] (bW : Module.Basis ι ℝ W) :
    Module.Basis ((∀ j, Sym (Fin (a j)) (k j)) × ι) ℝ (polySepHomogeneousMonogenic ρ k) :=
  Module.Basis.mk (linearIndependent_polyFueterSymFamily hcomm bW)
    (span_polyFueterSymFamily hcomm bW)

/-- The basis vector `((α), i)` is `x ↦ V_{(α)}(x) wᵢ`. -/
@[simp]
theorem polyFueterSymBasis_apply [FiniteDimensional ℝ W]
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    (hcomm : PolyBlockEvenCommute ρ) {ι : Type*} [Fintype ι] (bW : Module.Basis ι ℝ W)
    (q : (∀ j, Sym (Fin (a j)) (k j)) × ι) :
    (polyFueterSymBasis hcomm bW q : (∀ j, EuclideanPoint (a j + 1)) → W) =
      fun x => polyFueterSymProduct ρ q.1 x (bW q.2) := by
  rw [polyFueterSymBasis, Module.Basis.mk_apply]
  rfl

/-- **The dimension count for `N` blocks** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245; compare
II.4, Lemma 4.1, p. 254]: `dim M⁺_{(k)} = (∏ⱼ C(a_j + k_j − 1, k_j)) · dim W`. -/
theorem finrank_polySepHomogeneousMonogenic [FiniteDimensional ℝ W]
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    (hcomm : PolyBlockEvenCommute ρ) :
    Module.finrank ℝ (polySepHomogeneousMonogenic ρ k) =
      (∏ j, (a j + k j - 1).choose (k j)) * Module.finrank ℝ W := by
  rw [Module.finrank_eq_card_basis (polyFueterSymBasis hcomm (Module.finBasis ℝ W)),
    Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin]


/-! ### Values in `Cl_{0,m}` -/

/-- The commutation hypothesis holds for the source's block actions on `Cl_{0,m}`. -/
theorem polyBlockEvenCommute_sourceBlockAction (a : Fin N → ℕ) :
    PolyBlockEvenCommute (sourceBlockAction a) :=
  fun _ _ hij p q r => commute_polyBlockLeftAction (fun j => a j + 1) hij p q r

/-- **The basis `V_{(α)} e_A` in `Cl_{0,m}`** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245, and the
remark after it, p. 246, for `V = Cl_{0,m}`], `m = ∑ⱼ (a_j + 1)`: indexed by the tuples of
multisets `(α)` and the subsets `A ⊆ {0, …, m − 1}`. -/
def polyCliffordFueterSymBasis (a k : Fin N → ℕ) :
    Module.Basis ((∀ j, Sym (Fin (a j)) (k j)) × Finset (Fin (polyDim fun j => a j + 1))) ℝ
      (polySepHomogeneousMonogenic (sourceBlockAction a) k) :=
  polyFueterSymBasis (polyBlockEvenCommute_sourceBlockAction a)
    ((euclideanCliffordBasis _).map (euclideanCliffordCoordinateEquiv _))

/-- The basis vector `((α), A)` is `x ↦ V_{(α)}(x) e_A`,
`V_{(α)}(x) = ι₀(V_{α₀}(x₀)) ⋯ ι_{N−1}(V_{α_{N−1}}(x_{N−1}))`, in coordinates. -/
theorem polyCliffordFueterSymBasis_apply
    (q : (∀ j, Sym (Fin (a j)) (k j)) × Finset (Fin (polyDim fun j => a j + 1))) :
    (polyCliffordFueterSymBasis a k q : (∀ j, EuclideanPoint (a j + 1)) → _) = fun x =>
      euclideanCliffordCoordinateEquiv _
        (polyFueterMonomial (fun j => symWord (q.1 j)) x * euclideanCliffordMonomial _ q.2) := by
  rw [polyCliffordFueterSymBasis, polyFueterSymBasis_apply]
  funext x
  rw [Module.Basis.map_apply, euclideanCliffordBasis_eq_monomial, polyFueterSymProduct_eq,
    polyBlockFueterProduct_sourceBlockAction]

/-- **The dimension count in `Cl_{0,m}`** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245; compare
II.4, Lemma 4.1, p. 254]: `dim M⁺_{(k)} = 2^m ∏ⱼ C(a_j + k_j − 1, k_j)`, `m = ∑ⱼ (a_j + 1)`. -/
theorem finrank_polySepHomogeneousMonogenic_sourceBlockAction (a k : Fin N → ℕ) :
    Module.finrank ℝ (polySepHomogeneousMonogenic (sourceBlockAction a) k) =
      2 ^ (polyDim fun j => a j + 1) * ∏ j, (a j + k j - 1).choose (k j) := by
  rw [finrank_polySepHomogeneousMonogenic (polyBlockEvenCommute_sourceBlockAction a),
    Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fin, mul_comm]

/-- **The product formula** [compare DSS92, II.4, Lemma 4.1, p. 254, for `N` blocks]: the
inner separately spherical monogenics of degree `(k)` in `Cl_{0,m}` have dimension
`∏ⱼ dim M⁺(a_j + 1; k_j)`, the product of the dimensions of the `Cl_{0,a_j+1}`-valued homogeneous
monogenic polynomials of degree `k_j` of `Polynomial/MonogenicDimension.lean`. -/
theorem finrank_polySepHomogeneousMonogenic_eq_prod (a k : Fin N → ℕ) :
    Module.finrank ℝ (polySepHomogeneousMonogenic (sourceBlockAction a) k) =
      ∏ j, Module.finrank ℝ (HomogeneousMonogenicPolynomial (a j + 1) (k j)) := by
  rw [finrank_polySepHomogeneousMonogenic_sourceBlockAction, polyDim_eq_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [finrank_homogeneousMonogenic_closedForm (Nat.succ_pos _),
    show a j + 1 + k j - 2 = a j + k j - 1 by omega]

/-- **One block against the product**: the `N`-block dimension in `Cl_{0,m}` is the product of
the one-block dimensions of `Harmonic/Polyaxial/BlockFueterMultisetBasis.lean`, each counted through its own
basis `V_α e_A` in `Cl_{0,a_j+1}`. -/
theorem finrank_polySepHomogeneousMonogenic_eq_prod_block (a k : Fin N → ℕ) :
    Module.finrank ℝ (polySepHomogeneousMonogenic (sourceBlockAction a) k) =
      ∏ j, Module.finrank ℝ (blockHomogeneousMonogenic (blockLeftRegularAction (a j)) (k j)) := by
  simp only [finrank_polySepHomogeneousMonogenic_eq_prod,
    finrank_blockHomogeneousMonogenic_eq_homogeneousMonogenicPolynomial]

end CliffordAnalysis

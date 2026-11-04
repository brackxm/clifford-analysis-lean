/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.SeparatelyMonogenicJacobi
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialCompleteness

/-!
# Theorem 4.5: `M⁺(m; s)` from the factors `S_{s,k,ℓ} M⁺_{(k,ℓ)}`

For the splitting `ℝ^m = ℝ^{m₁} × ℝ^{m₂}`, Theorem 4.5 of [DSS92, II.4, pp. 262–263] says that
the products `M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ}(x₁, x₂) P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)`, `k + ℓ ≤ s`, form
an orthogonal basis of `M⁺(m; s; C)`, orthogonality meaning orthogonality of the restrictions in
`L₂(S^{m−1}; C)` (p. 262). Its proof (p. 263) puts the products `P_k^{(i)} P_ℓ^{(j)}` in
`M⁺_{(k,ℓ)}`, takes the memberships `M^{(i,j)}_{k,ℓ} ∈ M⁺(m; s)` from Lemmas 4.3–4.4, asserts
the orthogonality for different `(k, ℓ)`, and concludes "in view of Lemma 4.2". This file proves,
for `ℝ^{a+b} = ℝ^a × ℝ^b` (`firstBlock`, `secondBlock`), `a, b ≥ 1`, with
`S_{s,k,ℓ}` = `jacobiFactor` of `Polynomial/SeparatelyMonogenicJacobi.lean` (Lemma 4.4 (ii)
corrected there):

* **Orthogonality for different `(k, ℓ)`** (`sphereInner_jacobiFactor_eq_zero`,
  `hermiteInner_jacobiFactor_eq_zero`): for `(k, ℓ) ≠ (k', ℓ')`, `f ∈ M⁺_{(k,ℓ)}`,
  `g ∈ M⁺_{(k',ℓ')}`, `S_{s,k,ℓ} f ⊥ S_{s,k',ℓ'} g` in `L₂(S^{a+b−1})` and for the Gaussian pairing.
  Both are combinations of block Fischer pieces `x₁^{ε₁} x₂^{ε₂} r₁^{2i} r₂^{2j} f` (`sepPiece`,
  `jacobiFactor_mem_sepSpan`), whose Gaussian pairing is a positive multiple of their pairing on
  `S^{a−1} × S^{b−1}`, where `M^σ_{(k,ℓ)} ⊥ M^τ_{(k',ℓ')}` (`hermiteInner_sepPiece_eq_zero`).
* **Lemma 4.3** (`exists_jacobiFactor_of_mem_sepSpan`, [DSS92, II.4, Lemma 4.3, pp. 256–258]):
  a monogenic polynomial whose block Fischer factors all lie in `M⁺_{(k,ℓ)}` and have codegree `c`
  (the span `sepSpan a b k l c`) is `S_{k+ℓ+c,k,ℓ} f` for some `f ∈ M⁺_{(k,ℓ)}`. The Dirac
  operator gives the recurrence of the source between the factors (`evenComb_relations`,
  `oddComb_relations`), read off with the uniqueness of the block Fischer decomposition, and the
  recurrence determines the factors from the top one (`evenComb_eq_zero_of_relations`,
  `oddComb_eq_zero_of_relations`).
* **Spanning** (`mem_iSup_jacobiFactor`, `iSup_jacobiFactor_eq`): `M⁺(a + b; s) =
  ∑_{k+ℓ≤s} S_{s,k,ℓ} M⁺_{(k,ℓ)}`: the block Fischer decomposition of `P ∈ M⁺(a + b; s)`
  (`polyaxialFischer_isInternal`), grouped by `(k, ℓ, c)`, has groups of degree `s` only (Euler
  operator) and monogenic groups (`∂ₓ` lowers `c` by one), mutually Fischer-orthogonal
  (`eq_zero_of_sum_mem_sepSpan`); Lemma 4.3 applies to each group.
* **Directness and injectivity** (`iSupIndep_jacobiFactor`, `eq_zero_of_jacobiFactor_eq_zero`):
  the spaces `S_{s,k,ℓ} M⁺_{(k,ℓ)}` are independent, and `f ↦ S_{s,k,ℓ} f`
  (`jacobiFactorLinearMap`) is injective on `M⁺_{(k,ℓ)}`; its top coefficient, a Jacobi value
  `P_n(1)`, is positive (`realChoose_pos`). So bases of the `M⁺_{(k,ℓ)}` give, through
  `S_{s,k,ℓ}`, a basis of `M⁺(a + b; s)` with blocks for different `(k, ℓ)` mutually orthogonal.

## Conventions and deviations

As in `Polynomial/SeparatelyMonogenicJacobi.lean`, `S_{s,k,ℓ}` multiplies on the left and acts on
every `f ∈ M⁺_{(k,ℓ)}` rather than on the products `P_k^{(i)} P_ℓ^{(j)}`; values are in
`Cl_{0,a+b}` itself. The source's Lemma 4.2 (p. 255, a dimension count;
`Polynomial/BasisConstruction`) is replaced by the block Fischer decomposition of
`Polynomial/PolyaxialFischer.lean`: the spanning argument needs no dimension of `M⁺_{(k,ℓ)}`. The
basis claim is stated as spanning, independence of the blocks and injectivity of each `S_{s,k,ℓ}`;
the basis itself, with the products, is `Harmonic/JacobiProductBasis.lean`.
The orthogonality of `M^{(i,j)}_{k,ℓ}` and `M^{(i',j')}_{k,ℓ}` for the same `(k, ℓ)` is
`Spherical/JacobiFactorOrthogonality.lean`, and the dimension count of Lemma 4.1
`Spherical/Polyaxial/SeparatelyMonogenicDimension.lean`, and the products `P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)` in
`M⁺_{(k,ℓ)}`, with the `Γ`-valuedness used as realness only,
`Harmonic/Polyaxial/SeparatelyMonogenicProducts.lean`, and that the products of bases form a basis of
`M⁺_{(k,ℓ)}` `Harmonic/Polyaxial/SeparatelyMonogenicProductBasis.lean`. Not formalized: the reduction to
`M⁺(1; k)`, `M⁺(2; ℓ)` (p. 263).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

open ClassicalAnalysis

variable {a b : ℕ}

/-! ### The pieces `x₁^{ε₁} x₂^{ε₂} r₁^{2i} r₂^{2j} f` -/

/-- `r_S^{2i} F` as the scalar multiple by the polynomial `(r_S²)^i`. -/
theorem polynomialScalarMul_blockRadiusSq_pow {n : ℕ} (S : Finset (Fin n)) (i : ℕ)
    (F : CliffordPolynomial n) :
    polynomialScalarMul (blockRadiusSq S ^ i) F = (blockRadiusSqMap S ^ i) F := by
  induction i generalizing F with
  | zero => simp [polynomialScalarMul_one]
  | succ i ih =>
      rw [pow_succ, polynomialScalarMul_mul, ih, pow_succ, Module.End.mul_apply,
        blockRadiusSqMap_apply, blockPosition_blockPosition_self_eq_scalarMul, neg_neg]

/-- **The piece `x₁^{ε₁} x₂^{ε₂} r₁^{2i} r₂^{2j} f`** for `ℝ^{a+b} = ℝ^a × ℝ^b`, as the piece of
the block Fischer decomposition with radial exponents `(i, j)` and `σ = (ε₁, ε₂)`
([DSS92, II.2.2, p. 231]; `polyaxialFischerPiece`). -/
def sepPiece (a b i j : ℕ) (e₁ e₂ : Bool) :
    CliffordPolynomial (a + b) →ₗ[ℝ] CliffordPolynomial (a + b) :=
  polyaxialFischerPiece (twoBlocks a b) (Finsupp.single 0 i + Finsupp.single 1 j) ![e₁, e₂]

/-- `x^σ f` for the two blocks. -/
theorem blockPositionMonomial_twoBlocks (e₁ e₂ : Bool) (f : CliffordPolynomial (a + b)) :
    blockPositionMonomial (twoBlocks a b) ![e₁, e₂] f =
      (blockPosition (firstBlock a b))^[e₁.toNat]
        ((blockPosition (secondBlock a b))^[e₂.toNat] f) := by
  simp [blockPositionMonomial, blockPositionProd, List.finRange_succ, twoBlocks]

/-- The piece in the notation of `Polynomial/SeparatelyMonogenicJacobi.lean`:
`x_S^{ε₁} x_T^{ε₂} r_S^{2i} r_T^{2j} f`. -/
theorem sepPiece_apply (i j : ℕ) (e₁ e₂ : Bool) (f : CliffordPolynomial (a + b)) :
    sepPiece a b i j e₁ e₂ f = (blockPosition (firstBlock a b))^[e₁.toNat]
      ((blockPosition (secondBlock a b))^[e₂.toNat]
        (radialMonomial (firstBlock a b) (secondBlock a b) i j f)) := by
  rw [sepPiece, polyaxialFischerPiece_apply, blockRadial_monomial, Fin.prod_univ_two,
    blockPositionMonomial_twoBlocks, ← blockPosition_iterate_scalarMul,
    ← blockPosition_iterate_scalarMul, polynomialScalarMul_mul, radialMonomial,
    polynomialScalarMul_blockRadiusSq_pow, polynomialScalarMul_blockRadiusSq_pow]
  simp [twoBlocks]

theorem sepPiece_ff (i j : ℕ) (f : CliffordPolynomial (a + b)) :
    sepPiece a b i j false false f = radialMonomial (firstBlock a b) (secondBlock a b) i j f := by
  simp [sepPiece_apply]

theorem sepPiece_tf (i j : ℕ) (f : CliffordPolynomial (a + b)) :
    sepPiece a b i j true false f =
      blockPosition (firstBlock a b) (radialMonomial (firstBlock a b) (secondBlock a b) i j f) := by
  simp [sepPiece_apply]

theorem sepPiece_ft (i j : ℕ) (f : CliffordPolynomial (a + b)) :
    sepPiece a b i j false true f =
      blockPosition (secondBlock a b)
        (radialMonomial (firstBlock a b) (secondBlock a b) i j f) := by
  simp [sepPiece_apply]

theorem sepPiece_tt (i j : ℕ) (f : CliffordPolynomial (a + b)) :
    sepPiece a b i j true true f = blockPosition (firstBlock a b)
      (blockPosition (secondBlock a b)
        (radialMonomial (firstBlock a b) (secondBlock a b) i j f)) := by
  simp [sepPiece_apply]

/-- `M⁺_{(k,ℓ)}` in the two notations. -/
theorem mem_blockMonogenicSubmodule_of_mem {k l : ℕ} {f : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) :
    f ∈ blockMonogenicSubmodule (twoBlocks a b) ![k, l] := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_separatelyMonogenicSubmodule.mp hf
  intro j
  fin_cases j
  · exact ⟨h1, h3⟩
  · exact ⟨h2, h4⟩

/-- `M⁺_{(k)}` in the two notations. -/
theorem mem_separatelyMonogenicSubmodule_of_mem {k : Fin 2 → ℕ} {f : CliffordPolynomial (a + b)}
    (hf : f ∈ blockMonogenicSubmodule (twoBlocks a b) k) :
    f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) (k 0) (k 1) :=
  mem_separatelyMonogenicSubmodule.mpr ⟨(hf 0).1, (hf 1).1, (hf 0).2, (hf 1).2⟩

/-- Distinct indices give distinct Fischer indices. -/
theorem sepIndex_ne {k l i j k' l' i' j' : ℕ} {e₁ e₂ e₁' e₂' : Bool}
    (h : (k, l, i, j, e₁, e₂) ≠ (k', l', i', j', e₁', e₂')) :
    ((Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ), (![e₁, e₂] : Fin 2 → Bool),
        (![k, l] : Fin 2 → ℕ)) ≠
      (Finsupp.single 0 i' + Finsupp.single 1 j', ![e₁', e₂'], ![k', l']) := by
  intro ht
  apply h
  have h1 := congrArg (fun t : (Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ) =>
    (t.2.2 0, t.2.2 1, t.1 0, t.1 1, t.2.1 0, t.2.1 1)) ht
  simpa using h1

/-- **The pieces are Fischer-orthogonal** unless all indices agree
(`cliffordFischerInner_polyaxialFischerPiece_eq_zero`). -/
theorem cliffordFischerInner_sepPiece_eq_zero (ha : 0 < a) (hb : 0 < b)
    {k l i j k' l' i' j' : ℕ} {e₁ e₂ e₁' e₂' : Bool} {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k' l')
    (h : (k, l, i, j, e₁, e₂) ≠ (k', l', i', j', e₁', e₂')) :
    cliffordFischerInner (sepPiece a b i j e₁ e₂ f) (sepPiece a b i' j' e₁' e₂' g) = 0 :=
  cliffordFischerInner_polyaxialFischerPiece_eq_zero (twoBlocks_disjoint a b)
    (twoBlocks_nonempty ha hb) (sepIndex_ne h) (mem_blockMonogenicSubmodule_of_mem hf)
    (mem_blockMonogenicSubmodule_of_mem hg)

/-- The piece determines its factor. -/
theorem sepPiece_injective (ha : 0 < a) (hb : 0 < b) (i j : ℕ) (e₁ e₂ : Bool) :
    Function.Injective (sepPiece a b i j e₁ e₂) :=
  polyaxialFischerPiece_injective (twoBlocks_nonempty ha hb) _ _

/-- **Uniqueness of the factors**: for a finite family of pieces with distinct indices and
factors in `M⁺_{(k,ℓ)}`, a vanishing sum has vanishing factors. -/
theorem eq_zero_of_sum_sepPiece_eq_zero (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {ι : Type*}
    (X : Finset ι) (τ : ι → ℕ × ℕ × Bool × Bool) (hτ : Set.InjOn τ X)
    (Q : ι → CliffordPolynomial (a + b))
    (hQ : ∀ x ∈ X, Q x ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (h : ∑ x ∈ X, sepPiece a b (τ x).1 (τ x).2.1 (τ x).2.2.1 (τ x).2.2.2 (Q x) = 0) :
    ∀ x ∈ X, Q x = 0 := by
  intro x hx
  have h' := congrArg
    (cliffordFischerInner (sepPiece a b (τ x).1 (τ x).2.1 (τ x).2.2.1 (τ x).2.2.2 (Q x))) h
  rw [cliffordFischerInner_sum_right, cliffordFischerInner_zero_right,
    Finset.sum_eq_single_of_mem x hx fun y hy hyx =>
      cliffordFischerInner_sepPiece_eq_zero ha hb (hQ x hx) (hQ y hy) (by
        intro he
        apply hyx
        refine hτ hy hx ?_
        simp only [Prod.mk.injEq] at he
        exact Prod.ext he.2.2.1.symm (Prod.ext he.2.2.2.1.symm
          (Prod.ext he.2.2.2.2.1.symm he.2.2.2.2.2.symm)))] at h'
  have h0 := (cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff _).1
    (by rw [h', map_zero])
  exact sepPiece_injective ha hb _ _ _ _ (h0.trans (map_zero _).symm)

/-- The two blocks of `ℝ^{a+b}` are disjoint. -/
theorem firstBlock_disjoint_secondBlock : Disjoint (firstBlock a b) (secondBlock a b) :=
  twoBlocks_disjoint a b 0 1 (by decide)

/-! ### The spaces `W_{k,ℓ,c}` spanned by the pieces of codegree `c` -/

/-- The pieces `x^σ r^{2i} f` of codegree `2i₁ + 2i₂ + σ₁ + σ₂ = c` over `M⁺_{(k,ℓ)}`. -/
def sepGen (a b k l c : ℕ) : Set (CliffordPolynomial (a + b)) :=
  {F | ∃ i j : ℕ, ∃ e₁ e₂ : Bool,
    ∃ f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l,
      2 * i + 2 * j + e₁.toNat + e₂.toNat = c ∧ F = sepPiece a b i j e₁ e₂ f}

/-- **`W_{k,ℓ,c}`**, the span of the pieces `x^σ r^{2i} f`, `f ∈ M⁺_{(k,ℓ)}`, of codegree `c`:
the polynomials homogeneous of degree `k + ℓ + c` whose block Fischer factors all lie in
`M⁺_{(k,ℓ)}` ([DSS92, II.4, (4.2), p. 256, and Remark (3), p. 260, at the polynomial level]). -/
def sepSpan (a b k l c : ℕ) : Submodule ℝ (CliffordPolynomial (a + b)) :=
  Submodule.span ℝ (sepGen a b k l c)

theorem sepPiece_mem_sepSpan {k l i j c : ℕ} {e₁ e₂ : Bool} {f : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hc : 2 * i + 2 * j + e₁.toNat + e₂.toNat = c) :
    sepPiece a b i j e₁ e₂ f ∈ sepSpan a b k l c :=
  Submodule.subset_span ⟨i, j, e₁, e₂, f, hf, hc, rfl⟩

/-- **The spaces `W_{k,ℓ,c}` are mutually Fischer-orthogonal**. -/
theorem cliffordFischerInner_sepSpan_eq_zero (ha : 0 < a) (hb : 0 < b) {k l c k' l' c' : ℕ}
    (h : (k, l, c) ≠ (k', l', c')) {x y : CliffordPolynomial (a + b)}
    (hx : x ∈ sepSpan a b k l c) (hy : y ∈ sepSpan a b k' l' c') :
    cliffordFischerInner x y = 0 := by
  have hgen : ∀ u ∈ sepGen a b k l c, ∀ v ∈ sepGen a b k' l' c', cliffordFischerInner u v = 0 := by
    rintro _ ⟨i, j, e₁, e₂, f, hf, hc, rfl⟩ _ ⟨i', j', e₁', e₂', g, hg, hc', rfl⟩
    refine cliffordFischerInner_sepPiece_eq_zero ha hb hf hg ?_
    intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact h (by rw [← hc, ← hc'])
  have h1 : ∀ v ∈ sepGen a b k' l' c',
      sepSpan a b k l c ≤ LinearMap.ker ((cliffordFischerBilin (a + b)).flip v) := by
    intro v hv
    refine Submodule.span_le.mpr fun u hu => ?_
    simp [hgen u hu v hv]
  have h2 : sepSpan a b k' l' c' ≤ LinearMap.ker (cliffordFischerBilin (a + b) x) :=
    Submodule.span_le.mpr fun v hv => by simpa using h1 v hv hx
  simpa using h2 hy

/-- **Independence of the `W_{k,ℓ,c}`**: a vanishing finite sum of elements of distinct
`W_{k,ℓ,c}` has vanishing terms. -/
theorem eq_zero_of_sum_mem_sepSpan (ha : 0 < a) (hb : 0 < b) {ι : Type*} (U : Finset ι)
    (g : ι → ℕ × ℕ × ℕ) (hg : Set.InjOn g U) (z : ι → CliffordPolynomial (a + b))
    (hz : ∀ u ∈ U, z u ∈ sepSpan a b (g u).1 (g u).2.1 (g u).2.2) (h : ∑ u ∈ U, z u = 0) :
    ∀ u ∈ U, z u = 0 := by
  intro u hu
  have h' := congrArg (cliffordFischerInner (z u)) h
  rw [cliffordFischerInner_sum_right, cliffordFischerInner_zero_right,
    Finset.sum_eq_single_of_mem u hu fun v hv hvu =>
      cliffordFischerInner_sepSpan_eq_zero ha hb
        (fun he => hvu (hg hv hu (by simpa using he.symm))) (hz u hu) (hz v hv)] at h'
  exact (cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff _).1 (by rw [h', map_zero])

/-- **`E = E_S + E_T` acts on `W_{k,ℓ,c}` by `k + ℓ + c`.** -/
theorem blockEuler_add_of_mem_sepSpan {k l c : ℕ} {x : CliffordPolynomial (a + b)}
    (hx : x ∈ sepSpan a b k l c) :
    (blockEuler (firstBlock a b) + blockEuler (secondBlock a b)) x = ((k + l + c : ℕ) : ℝ) • x := by
  have hle : sepSpan a b k l c ≤ LinearMap.ker
      ((blockEuler (firstBlock a b) + blockEuler (secondBlock a b)) -
        ((k + l + c : ℕ) : ℝ) • LinearMap.id) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, e₁, e₂, f, hf, hc, rfl⟩
    have hE := fun j => (mem_blockMonogenicSubmodule_of_mem hf j).2
    have h0 : blockEuler (firstBlock a b) (sepPiece a b i j e₁ e₂ f) =
        ((2 * i + e₁.toNat + k : ℕ) : ℝ) • sepPiece a b i j e₁ e₂ f := by
      convert blockEuler_polyaxialFischerPiece (twoBlocks_disjoint a b) ![k, l] hE
        (Finsupp.single 0 i + Finsupp.single 1 j) ![e₁, e₂] 0 using 4
      all_goals first | rfl | simp
    have h1 : blockEuler (secondBlock a b) (sepPiece a b i j e₁ e₂ f) =
        ((2 * j + e₂.toNat + l : ℕ) : ℝ) • sepPiece a b i j e₁ e₂ f := by
      convert blockEuler_polyaxialFischerPiece (twoBlocks_disjoint a b) ![k, l] hE
        (Finsupp.single 0 i + Finsupp.single 1 j) ![e₁, e₂] 1 using 4
      all_goals first | rfl | simp
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, h0, h1, ← add_smul, ← sub_smul]
    refine smul_eq_zero_of_left ?_ _
    rw [← hc]
    push_cast
    ring
  simpa [sub_eq_zero] using hle hx

/-- **`∂ₓ` lowers the codegree by one** on a piece: `∂ₓ` maps a piece of codegree `c + 1` over
`M⁺_{(k,ℓ)}` into `W_{k,ℓ,c}` (`blockDirac_add_radialMonomial` and its neighbours). -/
theorem blockDirac_add_sepPiece_mem {k l i j c : ℕ} {e₁ e₂ : Bool} {f : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hc : 2 * i + 2 * j + e₁.toNat + e₂.toNat = c + 1) :
    (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (sepPiece a b i j e₁ e₂ f) ∈
      sepSpan a b k l c := by
  have hST := firstBlock_disjoint_secondBlock (a := a) (b := b)
  rw [LinearMap.add_apply]
  cases e₁ <;> cases e₂ <;> simp only [Bool.toNat_true, Bool.toNat_false] at hc
  · rw [sepPiece_ff, blockDirac_add_radialMonomial hST hf]
    refine add_mem ?_ ?_
    · rcases i with _ | i
      · simp
      · rw [← sepPiece_tf]
        exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
    · rcases j with _ | j
      · simp
      · rw [← sepPiece_ft]
        exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
  · rw [sepPiece_ft, blockDirac_add_blockPosition_right hST hf]
    refine sub_mem ?_ ?_
    · rcases i with _ | i
      · simp
      · rw [← sepPiece_tt]
        exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
    · rw [← sepPiece_ff]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
  · rw [sepPiece_tf, blockDirac_add_blockPosition_left hST hf]
    refine sub_mem (neg_mem ?_) ?_
    · rw [← sepPiece_ff]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
    · rcases j with _ | j
      · simp
      · rw [← sepPiece_tt]
        exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
  · rw [sepPiece_tt, blockDirac_add_blockPosition_blockPosition hST hf]
    refine sub_mem ?_ ?_
    · rw [← sepPiece_tf]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
    · rw [← sepPiece_ft]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))

/-- **`∂ₓ W_{k,ℓ,c+1} ⊆ W_{k,ℓ,c}`.** -/
theorem blockDirac_add_mem_sepSpan {k l c : ℕ} {x : CliffordPolynomial (a + b)}
    (hx : x ∈ sepSpan a b k l (c + 1)) :
    (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) x ∈ sepSpan a b k l c := by
  have hle : sepSpan a b k l (c + 1) ≤
      (sepSpan a b k l c).comap (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, e₁, e₂, f, hf, hc, rfl⟩
    exact blockDirac_add_sepPiece_mem hf hc
  exact hle hx

/-- **`∂ₓ` kills `W_{k,ℓ,0} = M⁺_{(k,ℓ)}`.** -/
theorem blockDirac_add_eq_zero_of_mem_sepSpan_zero {k l : ℕ} {x : CliffordPolynomial (a + b)}
    (hx : x ∈ sepSpan a b k l 0) :
    (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) x = 0 := by
  have hle : sepSpan a b k l 0 ≤
      LinearMap.ker (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, e₁, e₂, f, hf, hc, rfl⟩
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    cases e₁ <;> cases e₂ <;> simp only [Bool.toNat_true, Bool.toNat_false] at hc <;>
      try omega
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, sepPiece_ff,
      blockDirac_add_radialMonomial firstBlock_disjoint_secondBlock hf]
    simp
  exact hle hx

/-! ### Orthogonality for different `(k, ℓ)` -/

/-- **Pieces over different `M⁺_{(k,ℓ)}` are orthogonal for the Gaussian pairing**: both are
block homogeneous, so the pairing is a positive multiple of the pairing on
`S^{a−1} × S^{b−1}` (`hermiteInner_eq_zero_iff_biSphereInner_eq_zero`), where `r₁ = r₂ = 1`
(`biSphereRestrict_polyaxialFischerPiece`) and `M^σ_{(k,ℓ)} ⊥ M^τ_{(k',ℓ')}`
(`biSphereInner_blockPositionMonomial_eq_zero`). -/
theorem hermiteInner_sepPiece_eq_zero (ha : 0 < a) (hb : 0 < b) {k l i j k' l' i' j' : ℕ}
    {e₁ e₂ e₁' e₂' : Bool} {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k' l')
    (h : (k, l) ≠ (k', l')) :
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
    (blockEuler_polyaxialFischerPiece hd ![k', l'] hE' _ _ 0)
    (blockEuler_polyaxialFischerPiece hd ![k', l'] hE' _ _ 1),
    biSphereRestrict_polyaxialFischerPiece, biSphereRestrict_polyaxialFischerPiece]
  exact biSphereInner_blockPositionMonomial_eq_zero ha hb hD hE hD' hE' (Or.inr fun hkl =>
    h (Prod.ext (congrFun hkl 0) (congrFun hkl 1)))

/-- **`W_{k,ℓ,c} ⊥ W_{k',ℓ',c'}` for the Gaussian pairing when `(k, ℓ) ≠ (k', ℓ')`.** -/
theorem hermiteInner_sepSpan_eq_zero (ha : 0 < a) (hb : 0 < b) {k l c k' l' c' : ℕ}
    (h : (k, l) ≠ (k', l')) {x y : CliffordPolynomial (a + b)}
    (hx : x ∈ sepSpan a b k l c) (hy : y ∈ sepSpan a b k' l' c') :
    hermiteInner x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
      induction hy using Submodule.span_induction with
      | mem v hv =>
          obtain ⟨i, j, e₁, e₂, f, hf, -, rfl⟩ := hu
          obtain ⟨i', j', e₁', e₂', g, hg, -, rfl⟩ := hv
          exact hermiteInner_sepPiece_eq_zero ha hb hf hg h
      | zero => exact hermiteInner_zero_right _
      | add v w _ _ hv hw => rw [hermiteInner_add_right, hv, hw, add_zero]
      | smul r v _ hv => rw [hermiteInner_smul_right, hv, smul_zero]
  | zero => exact hermiteInner_zero_left _
  | add u w _ _ hu hw => rw [hermiteInner_add_left, hu, hw, add_zero]
  | smul r u _ hu => rw [hermiteInner_smul_left, hu, smul_zero]

/-- `r_S^0 r_T^0 f = f`. -/
theorem radialMonomial_zero_zero {n : ℕ} (S T : Finset (Fin n)) (f : CliffordPolynomial n) :
    radialMonomial S T 0 0 f = f := by
  simp [radialMonomial]

/-- `S_{s,k,ℓ}` in even codegree `s − k − ℓ = 2N + 2`. -/
private theorem jacobiFactor_add_two_mul {n : ℕ} (S T : Finset (Fin n)) (k l N : ℕ)
    (f : CliffordPolynomial n) :
    jacobiFactor S T (k + l + 2 * (N + 1)) k l f = jacobiFactorEven S T k l N f := by
  have hd : k + l + 2 * (N + 1) ≠ k + l := by omega
  simp only [jacobiFactor, hd, ↓reduceIte, Nat.add_sub_cancel_left, even_two_mul]
  rw [show 2 * (N + 1) / 2 - 1 = N by omega]

/-- `S_{s,k,ℓ}` in odd codegree `s − k − ℓ = 2N + 1`. -/
private theorem jacobiFactor_add_two_mul_add_one {n : ℕ} (S T : Finset (Fin n)) (k l N : ℕ)
    (f : CliffordPolynomial n) :
    jacobiFactor S T (k + l + (2 * N + 1)) k l f = jacobiFactorOdd S T k l N f := by
  have hd : k + l + (2 * N + 1) ≠ k + l := by omega
  have ho : ¬Even (2 * N + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one N)
  simp only [jacobiFactor, hd, ↓reduceIte, Nat.add_sub_cancel_left, ho]
  rw [show (2 * N + 1) / 2 = N by omega]

/-- **`S_{s,k,ℓ} f ∈ W_{k,ℓ,s−k−ℓ}`**: the factor of Theorem 4.5 is a combination of pieces of
codegree `s − k − ℓ` over `M⁺_{(k,ℓ)}` ([DSS92, II.4, (4.3)–(4.4), p. 259]). -/
theorem jacobiFactor_mem_sepSpan {k l s : ℕ} {f : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hkl : k + l ≤ s) :
    jacobiFactor (firstBlock a b) (secondBlock a b) s k l f ∈ sepSpan a b k l (s - (k + l)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [Nat.add_sub_cancel_left]
  rcases Nat.even_or_odd' d with ⟨N, rfl | rfl⟩
  · cases N with
    | zero =>
        have h := sepPiece_mem_sepSpan (i := 0) (j := 0) (e₁ := false) (e₂ := false) hf rfl
        rw [sepPiece_ff, radialMonomial_zero_zero] at h
        simpa [jacobiFactor] using h
    | succ N =>
        rw [jacobiFactor_add_two_mul, jacobiFactorEven, jacobiHomogeneousMul,
          jacobiHomogeneousMul, map_sum, map_sum]
        refine sub_mem (Submodule.sum_mem _ fun q hq => ?_) (Submodule.sum_mem _ fun q hq => ?_)
        · rw [mem_antidiagonal] at hq
          rw [← sepPiece_ff]
          exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
        · rw [mem_antidiagonal] at hq
          rw [map_smul, map_smul, ← sepPiece_tt]
          exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
  · rw [jacobiFactor_add_two_mul_add_one, jacobiFactorOdd, jacobiHomogeneousMul,
      jacobiHomogeneousMul, map_sum, map_sum]
    refine sub_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q hq => ?_))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q hq => ?_))
    · rw [mem_antidiagonal] at hq
      rw [map_smul, ← sepPiece_ft]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))
    · rw [mem_antidiagonal] at hq
      rw [map_smul, ← sepPiece_tf]
      exact Submodule.smul_mem _ _ (sepPiece_mem_sepSpan hf (by simp; omega))

/-- **Theorem 4.5, orthogonality for different `(k, ℓ)`, Gaussian form**
([DSS92, II.4, Theorem 4.5 and its proof, pp. 262–263]): for `k + ℓ ≤ s`, `k' + ℓ' ≤ s`,
`(k, ℓ) ≠ (k', ℓ')`, `f ∈ M⁺_{(k,ℓ)}` and `g ∈ M⁺_{(k',ℓ')}`,
`⟨S_{s,k,ℓ} f, S_{s,k',ℓ'} g⟩ = 0` for the Gaussian pairing. -/
theorem hermiteInner_jacobiFactor_eq_zero (ha : 0 < a) (hb : 0 < b) {s k l k' l' : ℕ}
    {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k' l')
    (hkl : k + l ≤ s) (hkl' : k' + l' ≤ s) (h : (k, l) ≠ (k', l')) :
    hermiteInner (jacobiFactor (firstBlock a b) (secondBlock a b) s k l f)
      (jacobiFactor (firstBlock a b) (secondBlock a b) s k' l' g) = 0 :=
  hermiteInner_sepSpan_eq_zero ha hb h (jacobiFactor_mem_sepSpan hf hkl)
    (jacobiFactor_mem_sepSpan hg hkl')

/-- `S_{s,k,ℓ} f` is homogeneous of degree `s` (`jacobiFactor_mem`). -/
theorem jacobiFactor_mem_homogeneous {k l s : ℕ} {f : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hkl : k + l ≤ s) :
    jacobiFactor (firstBlock a b) (secondBlock a b) s k l f ∈
      homogeneousCliffordSubmodule (a + b) s :=
  ((mem_homogeneousMonogenicSubmodule _).1
    (jacobiFactor_mem firstBlock_disjoint_secondBlock firstBlock_union_secondBlock hf hkl)).1

/-- **Theorem 4.5, orthogonality for different `(k, ℓ)`** ([DSS92, II.4, Theorem 4.5 and its
proof, pp. 262–263]): for `k + ℓ ≤ s`, `k' + ℓ' ≤ s`, `(k, ℓ) ≠ (k', ℓ')`, `f ∈ M⁺_{(k,ℓ)}` and
`g ∈ M⁺_{(k',ℓ')}`, the restrictions of `S_{s,k,ℓ} f` and `S_{s,k',ℓ'} g` to `S^{a+b−1}` are
orthogonal in `L₂(S^{a+b−1})`: `∫ (S_{s,k,ℓ} f)‾ S_{s,k',ℓ'} g dσ = 0`. -/
theorem sphereInner_jacobiFactor_eq_zero (ha : 0 < a) (hb : 0 < b) {s k l k' l' : ℕ}
    {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k' l')
    (hkl : k + l ≤ s) (hkl' : k' + l' ≤ s) (h : (k, l) ≠ (k', l')) :
    sphereInner
        (sphereRestrict (a + b) (jacobiFactor (firstBlock a b) (secondBlock a b) s k l f))
        (sphereRestrict (a + b) (jacobiFactor (firstBlock a b) (secondBlock a b) s k' l' g)) =
      0 :=
  (hermiteInner_eq_zero_iff_sphereInner_eq_zero (by omega) (jacobiFactor_mem_homogeneous hf hkl)
    (jacobiFactor_mem_homogeneous hg hkl')).1
    (hermiteInner_jacobiFactor_eq_zero ha hb hf hg hkl hkl' h)

/-! ### Lemma 4.3: the monogenic elements of `W_{k,ℓ,c}` -/

section Core

variable {k l : ℕ}

theorem radialMonomial_add {n : ℕ} (S T : Finset (Fin n)) (i j : ℕ) (f g : CliffordPolynomial n) :
    radialMonomial S T i j (f + g) = radialMonomial S T i j f + radialMonomial S T i j g := by
  simp [radialMonomial]

theorem radialMonomial_sub {n : ℕ} (S T : Finset (Fin n)) (i j : ℕ) (f g : CliffordPolynomial n) :
    radialMonomial S T i j (f - g) = radialMonomial S T i j f - radialMonomial S T i j g := by
  simp [radialMonomial]

theorem radialMonomial_smul {n : ℕ} (S T : Finset (Fin n)) (i j : ℕ) (c : ℝ)
    (f : CliffordPolynomial n) :
    radialMonomial S T i j (c • f) = c • radialMonomial S T i j f := by
  simp [radialMonomial]

theorem radialMonomial_zero {n : ℕ} (S T : Finset (Fin n)) (i j : ℕ) :
    radialMonomial S T i j (0 : CliffordPolynomial n) = 0 := by
  simp [radialMonomial]

theorem radialMonomial_neg {n : ℕ} (S T : Finset (Fin n)) (i j : ℕ) (f : CliffordPolynomial n) :
    radialMonomial S T i j (-f) = -radialMonomial S T i j f := by
  simp [radialMonomial]

/-- `∂ₓ` on an element of `M⁺(a + b; s)`, block by block. -/
theorem blockDirac_add_eq_zero_of_mem {s : ℕ} {x : CliffordPolynomial (a + b)}
    (hx : x ∈ homogeneousMonogenicSubmodule (a + b) s) :
    (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) x = 0 := by
  have h := ((mem_homogeneousMonogenicSubmodule _).1 hx).2
  rw [PolynomialMonogenic, polynomialDirac_eq_blockDirac_add firstBlock_disjoint_secondBlock
    firstBlock_union_secondBlock] at h
  rwa [LinearMap.add_apply]

/-- **Uniqueness for two families of pieces** with different `σ`. -/
theorem eq_zero_of_sum_sepPiece_add_sum_sepPiece (ha : 0 < a) (hb : 0 < b)
    {e₁ e₂ e₁' e₂' : Bool} (he : (e₁, e₂) ≠ (e₁', e₂')) (X Y : Finset (ℕ × ℕ))
    (U V : ℕ × ℕ → CliffordPolynomial (a + b))
    (hU : ∀ q, U q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hV : ∀ q, V q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (h : ∑ q ∈ X, sepPiece a b q.1 q.2 e₁ e₂ (U q) +
      ∑ q ∈ Y, sepPiece a b q.1 q.2 e₁' e₂' (V q) = 0) :
    (∀ q ∈ X, U q = 0) ∧ ∀ q ∈ Y, V q = 0 := by
  have key := eq_zero_of_sum_sepPiece_eq_zero (k := k) (l := l) ha hb (X.disjSum Y)
    (Sum.elim (fun q => (q.1, q.2, e₁, e₂)) (fun q => (q.1, q.2, e₁', e₂'))) ?_
    (Sum.elim U V) ?_ ?_
  · exact ⟨fun q hq => key (Sum.inl q) (Finset.inl_mem_disjSum.2 hq),
      fun q hq => key (Sum.inr q) (Finset.inr_mem_disjSum.2 hq)⟩
  · rintro (x | x) - (y | y) - hxy <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hxy
    · rw [Prod.ext hxy.1 hxy.2.1]
    · exact absurd (by rw [hxy.2.2.1, hxy.2.2.2]) he
    · exact absurd (by rw [hxy.2.2.1, hxy.2.2.2]) he
    · rw [Prod.ext hxy.1 hxy.2.1]
  · rintro (x | x) - <;> simp [hU, hV]
  · rw [Finset.sum_disjSum]
    simpa using h

/-- The even combinations `∑_{i+j=N+1} r_S^{2i} r_T^{2j} A_{ij} − x_S x_T ∑_{i+j=N}
r_S^{2i} r_T^{2j} D_{ij}`, the shape of `S_{s,k,ℓ} f` for `s − k − ℓ = 2N + 2` (4.3). -/
def evenComb (a b N : ℕ) (A D : ℕ × ℕ → CliffordPolynomial (a + b)) :
    CliffordPolynomial (a + b) :=
  ∑ q ∈ antidiagonal (N + 1), radialMonomial (firstBlock a b) (secondBlock a b) q.1 q.2 (A q) -
    blockPosition (firstBlock a b) (blockPosition (secondBlock a b)
      (∑ q ∈ antidiagonal N, radialMonomial (firstBlock a b) (secondBlock a b) q.1 q.2 (D q)))

/-- Every element of `W_{k,ℓ,2N+2}` is an even combination over `M⁺_{(k,ℓ)}`. -/
theorem exists_evenComb {N : ℕ} {x : CliffordPolynomial (a + b)}
    (hx : x ∈ sepSpan a b k l (2 * N + 2)) :
    ∃ A D : ℕ × ℕ → CliffordPolynomial (a + b),
      (∀ q, A q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) ∧
      (∀ q, D q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) ∧
      x = evenComb a b N A D := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨i, j, e₁, e₂, f, hf, hc, rfl⟩ := hy
      cases e₁ <;> cases e₂ <;> simp only [Bool.toNat_true, Bool.toNat_false] at hc
      · refine ⟨fun q => if q = (i, j) then f else 0, 0, fun q => by
          beta_reduce; split_ifs; exacts [hf, zero_mem _], fun q => zero_mem _, ?_⟩
        rw [sepPiece_ff, evenComb, Finset.sum_eq_single_of_mem (i, j)
          (mem_antidiagonal.2 (by omega)) fun q _ hq => by simp [hq, radialMonomial_zero]]
        simp [radialMonomial_zero]
      · omega
      · omega
      · refine ⟨0, fun q => if q = (i, j) then -f else 0, fun q => zero_mem _, fun q => by
          beta_reduce; split_ifs; exacts [neg_mem hf, zero_mem _], ?_⟩
        rw [sepPiece_tt, evenComb]
        simp only [Pi.zero_apply, radialMonomial_zero, sum_const_zero, zero_sub]
        rw [Finset.sum_eq_single_of_mem (i, j)
          (mem_antidiagonal.2 (by omega)) fun q _ hq => by simp [hq, radialMonomial_zero]]
        simp [radialMonomial_neg]
  | zero =>
      exact ⟨0, 0, fun _ => zero_mem _, fun _ => zero_mem _, by
        simp [evenComb, radialMonomial_zero]⟩
  | add y z _ _ hy hz =>
      obtain ⟨A₁, D₁, hA₁, hD₁, rfl⟩ := hy
      obtain ⟨A₂, D₂, hA₂, hD₂, rfl⟩ := hz
      refine ⟨A₁ + A₂, D₁ + D₂, fun q => add_mem (hA₁ q) (hA₂ q),
        fun q => add_mem (hD₁ q) (hD₂ q), ?_⟩
      simp only [evenComb, Pi.add_apply, radialMonomial_add, sum_add_distrib, map_add]
      abel
  | smul r y _ hy =>
      obtain ⟨A, D, hA, hD, rfl⟩ := hy
      refine ⟨r • A, r • D, fun q => Submodule.smul_mem _ _ (hA q),
        fun q => Submodule.smul_mem _ _ (hD q), ?_⟩
      simp only [evenComb, Pi.smul_apply, radialMonomial_smul, ← smul_sum, map_smul, smul_sub]

/-- `∂ₓ` on an even combination over `M⁺_{(k,ℓ)}`. -/
theorem blockDirac_add_evenComb {A D : ℕ × ℕ → CliffordPolynomial (a + b)}
    (hA : ∀ q, A q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hD : ∀ q, D q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (N : ℕ) :
    (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (evenComb a b N A D) =
      ∑ q ∈ antidiagonal N,
        (blockPosition (firstBlock a b) (radialMonomial (firstBlock a b) (secondBlock a b) q.1 q.2
            ((2 * ((q.1 : ℝ) + 1)) • A (q.1 + 1, q.2) -
              (2 * (q.2 : ℝ) + 2 * l + (secondBlock a b).card) • D q)) +
          blockPosition (secondBlock a b) (radialMonomial (firstBlock a b) (secondBlock a b)
            q.1 q.2 ((2 * ((q.2 : ℝ) + 1)) • A (q.1, q.2 + 1) +
              (2 * (q.1 : ℝ) + 2 * k + (firstBlock a b).card) • D q))) := by
  have hST := firstBlock_disjoint_secondBlock (a := a) (b := b)
  have h1 : ∑ q ∈ antidiagonal (N + 1),
      (blockDirac (firstBlock a b) + blockDirac (secondBlock a b))
        (radialMonomial (firstBlock a b) (secondBlock a b) q.1 q.2 (A q)) =
      ∑ q ∈ antidiagonal N,
        ((2 * ((q.1 : ℝ) + 1)) • blockPosition (firstBlock a b)
            (radialMonomial (firstBlock a b) (secondBlock a b) q.1 q.2 (A (q.1 + 1, q.2))) +
          (2 * ((q.2 : ℝ) + 1)) • blockPosition (secondBlock a b)
            (radialMonomial (firstBlock a b) (secondBlock a b) q.1 q.2 (A (q.1, q.2 + 1)))) := by
    simp only [LinearMap.add_apply]
    rw [sum_congr rfl fun q _ => blockDirac_add_radialMonomial hST (hA q) q.1 q.2,
      sum_add_distrib, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ', sum_add_distrib]
    simp only [Nat.cast_zero, mul_zero, zero_smul, zero_add, Nat.add_sub_cancel]
    congr 1 <;> refine sum_congr rfl fun q _ => ?_ <;> push_cast <;> ring_nf
  rw [evenComb, map_sub, map_sum, h1, map_sum, map_sum, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [LinearMap.add_apply, blockDirac_add_blockPosition_blockPosition hST (hD q)]
  simp only [radialMonomial, map_sub, map_add, map_smul]
  module

theorem card_firstBlock_pos (ha : 0 < a) : (0 : ℝ) < (firstBlock a b).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨_, castAdd_mem_firstBlock (b := b) ⟨0, ha⟩⟩

theorem card_secondBlock_pos (hb : 0 < b) : (0 : ℝ) < (secondBlock a b).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨_, natAdd_mem_secondBlock (a := a) ⟨0, hb⟩⟩

/-- `2x + 2y + c ≠ 0` for `x, y ≥ 0 < c`. -/
private theorem coeff_ne_zero {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c) :
    2 * x + 2 * y + c ≠ 0 :=
  fun _ => by linarith

/-- The real binomial coefficient `(x choose r)` is positive for `x > r − 1`. -/
theorem realChoose_pos {x : ℝ} : ∀ {r : ℕ}, (r : ℝ) - 1 < x → 0 < realChoose x r
  | 0, _ => by simp
  | r + 1, h => by
      push_cast at h
      rw [realChoose_succ]
      exact div_pos (mul_pos (realChoose_pos (by linarith)) (by linarith)) (by positivity)

/-- **The recurrence of Lemma 4.3 in even codegree** ([DSS92, II.4, Lemma 4.3, pp. 257–258]):
for a monogenic even combination over `M⁺_{(k,ℓ)}`, the coefficients of
`x_S r_S^{2i} r_T^{2j}` and `x_T r_S^{2i} r_T^{2j}` in `∂ₓ` vanish. -/
theorem evenComb_relations (ha : 0 < a) (hb : 0 < b) {A D : ℕ × ℕ → CliffordPolynomial (a + b)}
    (hA : ∀ q, A q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hD : ∀ q, D q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    {N : ℕ}
    (h : (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (evenComb a b N A D) = 0) :
    ∀ q ∈ antidiagonal N,
      (2 * ((q.1 : ℝ) + 1)) • A (q.1 + 1, q.2) -
          (2 * (q.2 : ℝ) + 2 * l + (secondBlock a b).card) • D q = 0 ∧
        (2 * ((q.2 : ℝ) + 1)) • A (q.1, q.2 + 1) +
          (2 * (q.1 : ℝ) + 2 * k + (firstBlock a b).card) • D q = 0 := by
  rw [blockDirac_add_evenComb hA hD, sum_add_distrib] at h
  have key := eq_zero_of_sum_sepPiece_add_sum_sepPiece (e₁ := true) (e₂ := false)
    (e₁' := false) (e₂' := true) ha hb (by decide) (antidiagonal N) (antidiagonal N)
    (fun q => (2 * ((q.1 : ℝ) + 1)) • A (q.1 + 1, q.2) -
      (2 * (q.2 : ℝ) + 2 * l + (secondBlock a b).card) • D q)
    (fun q => (2 * ((q.2 : ℝ) + 1)) • A (q.1, q.2 + 1) +
      (2 * (q.1 : ℝ) + 2 * k + (firstBlock a b).card) • D q)
    (fun q => sub_mem (Submodule.smul_mem _ _ (hA _)) (Submodule.smul_mem _ _ (hD q)))
    (fun q => add_mem (Submodule.smul_mem _ _ (hA _)) (Submodule.smul_mem _ _ (hD q)))
    (by simpa only [sepPiece_tf, sepPiece_ft] using h)
  exact fun q hq => ⟨key.1 q hq, key.2 q hq⟩

/-- **Solving the recurrence, even codegree**: the relations of `evenComb_relations` determine an
even combination from its top coefficient `A_{N+1,0}`; if it vanishes, so does the
combination. -/
theorem evenComb_eq_zero_of_relations (hb : 0 < b) {N : ℕ}
    (A D : ℕ × ℕ → CliffordPolynomial (a + b))
    (hrel : ∀ q ∈ antidiagonal N,
      (2 * ((q.1 : ℝ) + 1)) • A (q.1 + 1, q.2) -
          (2 * (q.2 : ℝ) + 2 * l + (secondBlock a b).card) • D q = 0 ∧
        (2 * ((q.2 : ℝ) + 1)) • A (q.1, q.2 + 1) +
          (2 * (q.1 : ℝ) + 2 * k + (firstBlock a b).card) • D q = 0)
    (htop : A (N + 1, 0) = 0) : evenComb a b N A D = 0 := by
  have hT := card_secondBlock_pos (a := a) hb
  have hAj : ∀ j, j ≤ N + 1 → A (N + 1 - j, j) = 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using htop
    | succ j ih =>
        intro hj
        obtain ⟨h1, h2⟩ := hrel (N - j, j) (mem_antidiagonal.2 (by simp; omega))
        simp only at h1 h2
        rw [show N - j + 1 = N + 1 - j by omega, ih (by omega), smul_zero, zero_sub, neg_eq_zero,
          smul_eq_zero] at h1
        have hD0 := h1.resolve_left (coeff_ne_zero (by positivity) (by positivity) hT)
        rw [hD0, smul_zero, add_zero, smul_eq_zero] at h2
        rw [show N + 1 - (j + 1) = N - j by omega]
        exact h2.resolve_left (by positivity)
  have hDq : ∀ q ∈ antidiagonal N, D q = 0 := by
    intro q hq
    have hq' := mem_antidiagonal.1 hq
    obtain ⟨h1, -⟩ := hrel q hq
    rw [show q.1 + 1 = N + 1 - q.2 by omega, hAj _ (by omega), smul_zero, zero_sub, neg_eq_zero,
      smul_eq_zero] at h1
    exact h1.resolve_left (coeff_ne_zero (by positivity) (by positivity) hT)
  rw [evenComb, sum_eq_zero fun q hq => ?_, sum_eq_zero fun q hq => ?_]
  · simp
  · rw [hDq q hq, radialMonomial_zero]
  · have hq' := mem_antidiagonal.1 hq
    rw [show q = (N + 1 - q.2, q.2) from Prod.ext (by simp; omega) rfl, hAj _ (by omega),
      radialMonomial_zero]

/-- A monogenic even combination over `M⁺_{(k,ℓ)}` with vanishing top coefficient vanishes. -/
theorem evenComb_eq_zero_of_monogenic (ha : 0 < a) (hb : 0 < b) {N : ℕ}
    {A D : ℕ × ℕ → CliffordPolynomial (a + b)}
    (h : (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (evenComb a b N A D) = 0)
    (hA : ∀ q, A q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hD : ∀ q, D q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (htop : A (N + 1, 0) = 0) : evenComb a b N A D = 0 :=
  evenComb_eq_zero_of_relations hb A D (evenComb_relations ha hb hA hD h) htop

/-- **Lemma 4.3 in even codegree** ([DSS92, II.4, Lemma 4.3, pp. 256–258; Lemma 4.4 (i),
p. 260]): a monogenic element of `W_{k,ℓ,2N+2}` is `S_{s,k,ℓ} f` for some `f ∈ M⁺_{(k,ℓ)}`. -/
theorem exists_jacobiFactorEven (ha : 0 < a) (hb : 0 < b) {N : ℕ} {x : CliffordPolynomial (a + b)}
    (hx : x ∈ sepSpan a b k l (2 * N + 2))
    (hD : (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) x = 0) :
    ∃ f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l,
      x = jacobiFactorEven (firstBlock a b) (secondBlock a b) k l N f := by
  obtain ⟨A, D, hA, hDm, rfl⟩ := exists_evenComb hx
  have hT := card_secondBlock_pos (a := a) hb
  have hα : realChoose (((N + 1 : ℕ) : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2 - 1)) (N + 1) *
      realChoose (((N + 1 : ℕ) : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2 - 1)) 0 *
        (-1) ^ 0 ≠ 0 := by
    rw [realChoose_zero, pow_zero, mul_one, mul_one]
    refine (realChoose_pos ?_).ne'
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) l]
  set f := (realChoose (((N + 1 : ℕ) : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2 - 1)) (N + 1) *
      realChoose (((N + 1 : ℕ) : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2 - 1)) 0 *
        (-1) ^ 0)⁻¹ • A (N + 1, 0) with hfdef
  have hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l :=
    Submodule.smul_mem _ _ (hA _)
  refine ⟨f, hf, ?_⟩
  have hJ : jacobiFactorEven (firstBlock a b) (secondBlock a b) k l N f = evenComb a b N
      (fun q => (realChoose (((N + 1 : ℕ) : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2 - 1)) q.1 *
        realChoose (((N + 1 : ℕ) : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2 - 1)) q.2 *
          (-1) ^ q.2) • f)
      (fun q => (realChoose ((N : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2)) q.1 *
        realChoose ((N : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2)) q.2 * (-1) ^ q.2) • f) := by
    simp only [jacobiFactorEven, jacobiHomogeneousMul, evenComb, radialMonomial_smul]
  have hlin : evenComb a b N A D - jacobiFactorEven (firstBlock a b) (secondBlock a b) k l N f =
      evenComb a b N
      (fun q => A q - (realChoose (((N + 1 : ℕ) : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2 - 1))
        q.1 * realChoose (((N + 1 : ℕ) : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2 - 1)) q.2 *
          (-1) ^ q.2) • f)
      (fun q => D q - (realChoose ((N : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2)) q.1 *
        realChoose ((N : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2)) q.2 * (-1) ^ q.2) • f) := by
    rw [hJ]
    simp only [evenComb, radialMonomial_sub, sum_sub_distrib, map_sub]
    abel
  have hmono : (blockDirac (firstBlock a b) + blockDirac (secondBlock a b))
      (evenComb a b N A D - jacobiFactorEven (firstBlock a b) (secondBlock a b) k l N f) = 0 := by
    rw [map_sub, hD, blockDirac_add_eq_zero_of_mem (jacobiFactorEven_mem
      firstBlock_disjoint_secondBlock firstBlock_union_secondBlock hf N rfl), sub_zero]
  rw [hlin] at hmono
  have h0 := evenComb_eq_zero_of_monogenic ha hb hmono
    (fun q => sub_mem (hA q) (Submodule.smul_mem _ _ hf))
    (fun q => sub_mem (hDm q) (Submodule.smul_mem _ _ hf))
    (by simp only [hfdef, smul_smul]; rw [mul_inv_cancel₀ hα, one_smul, sub_self])
  rw [← sub_eq_zero, hlin, h0]

/-- The odd combinations `x_T ∑_{i+j=N} r_S^{2i} r_T^{2j} B_{ij} − x_S ∑_{i+j=N}
r_S^{2i} r_T^{2j} C_{ij}`, the shape of `S_{s,k,ℓ} f` for `s − k − ℓ = 2N + 1` (4.4). -/
def oddComb (a b N : ℕ) (B C : ℕ × ℕ → CliffordPolynomial (a + b)) :
    CliffordPolynomial (a + b) :=
  blockPosition (secondBlock a b)
      (∑ q ∈ antidiagonal N, radialMonomial (firstBlock a b) (secondBlock a b) q.1 q.2 (B q)) -
    blockPosition (firstBlock a b)
      (∑ q ∈ antidiagonal N, radialMonomial (firstBlock a b) (secondBlock a b) q.1 q.2 (C q))

/-- Every element of `W_{k,ℓ,2N+1}` is an odd combination over `M⁺_{(k,ℓ)}`. -/
theorem exists_oddComb {N : ℕ} {x : CliffordPolynomial (a + b)}
    (hx : x ∈ sepSpan a b k l (2 * N + 1)) :
    ∃ B C : ℕ × ℕ → CliffordPolynomial (a + b),
      (∀ q, B q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) ∧
      (∀ q, C q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) ∧
      x = oddComb a b N B C := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨i, j, e₁, e₂, f, hf, hc, rfl⟩ := hy
      cases e₁ <;> cases e₂ <;> simp only [Bool.toNat_true, Bool.toNat_false] at hc
      · omega
      · refine ⟨fun q => if q = (i, j) then f else 0, 0, fun q => by
          beta_reduce; split_ifs; exacts [hf, zero_mem _], fun q => zero_mem _, ?_⟩
        rw [sepPiece_ft, oddComb]
        simp only [Pi.zero_apply, radialMonomial_zero, sum_const_zero, map_zero, sub_zero]
        rw [Finset.sum_eq_single_of_mem (i, j)
          (mem_antidiagonal.2 (by omega)) fun q _ hq => by simp [hq, radialMonomial_zero]]
        simp
      · refine ⟨0, fun q => if q = (i, j) then -f else 0, fun q => zero_mem _, fun q => by
          beta_reduce; split_ifs; exacts [neg_mem hf, zero_mem _], ?_⟩
        rw [sepPiece_tf, oddComb]
        simp only [Pi.zero_apply, radialMonomial_zero, sum_const_zero, map_zero, zero_sub]
        rw [Finset.sum_eq_single_of_mem (i, j)
          (mem_antidiagonal.2 (by omega)) fun q _ hq => by simp [hq, radialMonomial_zero]]
        simp [radialMonomial_neg]
      · omega
  | zero =>
      exact ⟨0, 0, fun _ => zero_mem _, fun _ => zero_mem _, by
        simp [oddComb, radialMonomial_zero]⟩
  | add y z _ _ hy hz =>
      obtain ⟨B₁, C₁, hB₁, hC₁, rfl⟩ := hy
      obtain ⟨B₂, C₂, hB₂, hC₂, rfl⟩ := hz
      refine ⟨B₁ + B₂, C₁ + C₂, fun q => add_mem (hB₁ q) (hB₂ q),
        fun q => add_mem (hC₁ q) (hC₂ q), ?_⟩
      simp only [oddComb, Pi.add_apply, radialMonomial_add, sum_add_distrib, map_add]
      abel
  | smul r y _ hy =>
      obtain ⟨B, C, hB, hC, rfl⟩ := hy
      refine ⟨r • B, r • C, fun q => Submodule.smul_mem _ _ (hB q),
        fun q => Submodule.smul_mem _ _ (hC q), ?_⟩
      simp only [oddComb, Pi.smul_apply, radialMonomial_smul, ← smul_sum, map_smul, smul_sub]

/-- `∂ₓ` on an odd combination over `M⁺_{(k,ℓ)}`. -/
theorem blockDirac_add_oddComb {B C : ℕ × ℕ → CliffordPolynomial (a + b)}
    (hB : ∀ q, B q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hC : ∀ q, C q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (N : ℕ) :
    (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (oddComb a b N B C) =
      ∑ q ∈ antidiagonal N, radialMonomial (firstBlock a b) (secondBlock a b) q.1 q.2
          ((2 * (q.1 : ℝ) + 2 * k + (firstBlock a b).card) • C q -
            (2 * (q.2 : ℝ) + 2 * l + (secondBlock a b).card) • B q) +
        ∑ q ∈ antidiagonal N,
          ((2 * (q.1 : ℝ)) • blockPosition (firstBlock a b) (blockPosition (secondBlock a b)
              (radialMonomial (firstBlock a b) (secondBlock a b) (q.1 - 1) q.2 (B q))) +
            (2 * (q.2 : ℝ)) • blockPosition (firstBlock a b) (blockPosition (secondBlock a b)
              (radialMonomial (firstBlock a b) (secondBlock a b) q.1 (q.2 - 1) (C q)))) := by
  have hST := firstBlock_disjoint_secondBlock (a := a) (b := b)
  rw [oddComb, map_sub, map_sum, map_sum, map_sum, map_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, blockDirac_add_blockPosition_right hST (hB q),
    blockDirac_add_blockPosition_left hST (hC q)]
  simp only [radialMonomial, map_sub, map_smul]
  module

/-- **The recurrence of Lemma 4.3 in odd codegree** ([DSS92, II.4, Lemma 4.3, pp. 257–258]):
for a monogenic odd combination over `M⁺_{(k,ℓ)}`, the coefficients of `r_S^{2i} r_T^{2j}` and
`x_S x_T r_S^{2i} r_T^{2j}` in `∂ₓ` vanish. -/
theorem oddComb_relations (ha : 0 < a) (hb : 0 < b) {B C : ℕ × ℕ → CliffordPolynomial (a + b)}
    (hB : ∀ q, B q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hC : ∀ q, C q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    {N : ℕ}
    (h : (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (oddComb a b N B C) = 0) :
    (∀ q ∈ antidiagonal N,
      (2 * (q.1 : ℝ) + 2 * k + (firstBlock a b).card) • C q -
        (2 * (q.2 : ℝ) + 2 * l + (secondBlock a b).card) • B q = 0) ∧
    ∀ M, N = M + 1 → ∀ p ∈ antidiagonal M,
      (2 * ((p.1 : ℝ) + 1)) • B (p.1 + 1, p.2) + (2 * ((p.2 : ℝ) + 1)) • C (p.1, p.2 + 1) = 0 := by
  have hU : ∀ q, (2 * (q.1 : ℝ) + 2 * k + (firstBlock a b).card) • C q -
      (2 * (q.2 : ℝ) + 2 * l + (secondBlock a b).card) • B q ∈
        separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l :=
    fun q => sub_mem (Submodule.smul_mem _ _ (hC q)) (Submodule.smul_mem _ _ (hB q))
  rw [blockDirac_add_oddComb hB hC] at h
  cases N with
  | zero =>
      have h2 : ∑ q ∈ antidiagonal (0 : ℕ),
          ((2 * (q.1 : ℝ)) • blockPosition (firstBlock a b) (blockPosition (secondBlock a b)
              (radialMonomial (firstBlock a b) (secondBlock a b) (q.1 - 1) q.2 (B q))) +
            (2 * (q.2 : ℝ)) • blockPosition (firstBlock a b) (blockPosition (secondBlock a b)
              (radialMonomial (firstBlock a b) (secondBlock a b) q.1 (q.2 - 1) (C q)))) = 0 := by
        simp
      rw [h2, add_zero] at h
      have key := eq_zero_of_sum_sepPiece_add_sum_sepPiece (e₁ := false) (e₂ := false)
        (e₁' := true) (e₂' := true) ha hb (by decide) (antidiagonal 0) ∅ _ _ hU hU
        (by simpa only [sepPiece_ff, sum_empty, add_zero] using h)
      exact ⟨key.1, fun M hM => by omega⟩
  | succ M =>
      have h2 : ∑ q ∈ antidiagonal (M + 1),
          ((2 * (q.1 : ℝ)) • blockPosition (firstBlock a b) (blockPosition (secondBlock a b)
              (radialMonomial (firstBlock a b) (secondBlock a b) (q.1 - 1) q.2 (B q))) +
            (2 * (q.2 : ℝ)) • blockPosition (firstBlock a b) (blockPosition (secondBlock a b)
              (radialMonomial (firstBlock a b) (secondBlock a b) q.1 (q.2 - 1) (C q)))) =
          ∑ p ∈ antidiagonal M, blockPosition (firstBlock a b) (blockPosition (secondBlock a b)
            (radialMonomial (firstBlock a b) (secondBlock a b) p.1 p.2
              ((2 * ((p.1 : ℝ) + 1)) • B (p.1 + 1, p.2) +
                (2 * ((p.2 : ℝ) + 1)) • C (p.1, p.2 + 1)))) := by
        rw [sum_add_distrib, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
        simp only [Nat.cast_zero, mul_zero, zero_smul, zero_add, Nat.add_sub_cancel]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        simp only [radialMonomial, map_add, map_smul]
        push_cast
        ring_nf
      rw [h2] at h
      have key := eq_zero_of_sum_sepPiece_add_sum_sepPiece (e₁ := false) (e₂ := false)
        (e₁' := true) (e₂' := true) ha hb (by decide) (antidiagonal (M + 1)) (antidiagonal M) _
        (fun p => (2 * ((p.1 : ℝ) + 1)) • B (p.1 + 1, p.2) +
          (2 * ((p.2 : ℝ) + 1)) • C (p.1, p.2 + 1)) hU
        (fun p => add_mem (Submodule.smul_mem _ _ (hB _)) (Submodule.smul_mem _ _ (hC _)))
        (by simpa only [sepPiece_ff, sepPiece_tt] using h)
      refine ⟨key.1, fun M' hM' => ?_⟩
      obtain rfl : M' = M := by omega
      exact key.2

/-- **Solving the recurrence, odd codegree**: the relations of `oddComb_relations` determine an odd
combination from its top coefficient `B_{N,0}`; if it vanishes, so does the combination. -/
theorem oddComb_eq_zero_of_relations (ha : 0 < a) (hb : 0 < b) {N : ℕ}
    (B C : ℕ × ℕ → CliffordPolynomial (a + b))
    (hrel : (∀ q ∈ antidiagonal N,
      (2 * (q.1 : ℝ) + 2 * k + (firstBlock a b).card) • C q -
        (2 * (q.2 : ℝ) + 2 * l + (secondBlock a b).card) • B q = 0) ∧
      ∀ M, N = M + 1 → ∀ p ∈ antidiagonal M,
        (2 * ((p.1 : ℝ) + 1)) • B (p.1 + 1, p.2) + (2 * ((p.2 : ℝ) + 1)) • C (p.1, p.2 + 1) = 0)
    (htop : B (N, 0) = 0) : oddComb a b N B C = 0 := by
  have hS := card_firstBlock_pos (b := b) ha
  have hT := card_secondBlock_pos (a := a) hb
  have hBj : ∀ j, j ≤ N → B (N - j, j) = 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using htop
    | succ j ih =>
        intro hj
        have h2 := hrel.2 (N - 1) (by omega) (N - 1 - j, j) (mem_antidiagonal.2 (by simp; omega))
        simp only at h2
        rw [show N - 1 - j + 1 = N - j by omega, ih (by omega), smul_zero, zero_add,
          smul_eq_zero] at h2
        have hC0 := h2.resolve_left (by positivity)
        have h1 := hrel.1 (N - 1 - j, j + 1) (mem_antidiagonal.2 (by simp; omega))
        simp only at h1
        rw [hC0, smul_zero, zero_sub, neg_eq_zero, smul_eq_zero] at h1
        rw [show N - (j + 1) = N - 1 - j by omega]
        refine h1.resolve_left ?_
        push_cast
        exact coeff_ne_zero (by positivity) (by positivity) hT
  have hBq : ∀ q ∈ antidiagonal N, B q = 0 := by
    intro q hq
    have hq' := mem_antidiagonal.1 hq
    rw [show q = (N - q.2, q.2) from Prod.ext (by simp; omega) rfl]
    exact hBj _ (by omega)
  have hCq : ∀ q ∈ antidiagonal N, C q = 0 := by
    intro q hq
    have h1 := hrel.1 q hq
    rw [hBq q hq, smul_zero, sub_zero, smul_eq_zero] at h1
    exact h1.resolve_left (coeff_ne_zero (by positivity) (by positivity) hS)
  rw [oddComb, sum_eq_zero fun q hq => ?_, sum_eq_zero fun q hq => ?_]
  · simp
  · rw [hCq q hq, radialMonomial_zero]
  · rw [hBq q hq, radialMonomial_zero]

/-- A monogenic odd combination over `M⁺_{(k,ℓ)}` with vanishing top coefficient vanishes. -/
theorem oddComb_eq_zero_of_monogenic (ha : 0 < a) (hb : 0 < b) {N : ℕ}
    {B C : ℕ × ℕ → CliffordPolynomial (a + b)}
    (h : (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (oddComb a b N B C) = 0)
    (hB : ∀ q, B q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hC : ∀ q, C q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (htop : B (N, 0) = 0) : oddComb a b N B C = 0 :=
  oddComb_eq_zero_of_relations ha hb B C (oddComb_relations ha hb hB hC h) htop

/-- **Lemma 4.3 in odd codegree** ([DSS92, II.4, Lemma 4.3, pp. 256–258; Lemma 4.4 (ii),
corrected, p. 260]): a monogenic element of `W_{k,ℓ,2N+1}` is `S_{s,k,ℓ} f` for some
`f ∈ M⁺_{(k,ℓ)}`. -/
theorem exists_jacobiFactorOdd (ha : 0 < a) (hb : 0 < b) {N : ℕ} {x : CliffordPolynomial (a + b)}
    (hx : x ∈ sepSpan a b k l (2 * N + 1))
    (hD : (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) x = 0) :
    ∃ f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l,
      x = jacobiFactorOdd (firstBlock a b) (secondBlock a b) k l N f := by
  obtain ⟨B, C, hB, hC, rfl⟩ := exists_oddComb hx
  have hS := card_firstBlock_pos (b := b) ha
  have hT := card_secondBlock_pos (a := a) hb
  have hα : ((l : ℝ) - k - (firstBlock a b).card + 1 - (k + l + 2 * N + 1 : ℕ)) *
      (realChoose ((N : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2)) N *
        realChoose ((N : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2 - 1)) 0 * (-1) ^ 0) ≠ 0 := by
    rw [realChoose_zero, pow_zero, mul_one, mul_one]
    refine mul_ne_zero ?_ (realChoose_pos ?_).ne'
    · push_cast
      intro h0
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
    · have : (0 : ℝ) ≤ l := by positivity
      linarith
  set f := (((l : ℝ) - k - (firstBlock a b).card + 1 - (k + l + 2 * N + 1 : ℕ)) *
      (realChoose ((N : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2)) N *
        realChoose ((N : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2 - 1)) 0 * (-1) ^ 0))⁻¹ •
      B (N, 0) with hfdef
  have hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l :=
    Submodule.smul_mem _ _ (hB _)
  refine ⟨f, hf, ?_⟩
  have hJ : jacobiFactorOdd (firstBlock a b) (secondBlock a b) k l N f = oddComb a b N
      (fun q => (((l : ℝ) - k - (firstBlock a b).card + 1 - (k + l + 2 * N + 1 : ℕ)) *
        (realChoose ((N : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2)) q.1 *
          realChoose ((N : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2 - 1)) q.2 *
            (-1) ^ q.2)) • f)
      (fun q => (((k : ℝ) - l - (secondBlock a b).card + 1 - (k + l + 2 * N + 1 : ℕ)) *
        (realChoose ((N : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2 - 1)) q.1 *
          realChoose ((N : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2)) q.2 *
            (-1) ^ q.2)) • f) := by
    simp only [jacobiFactorOdd, jacobiHomogeneousMul, oddComb, radialMonomial_smul, mul_smul,
      ← smul_sum, map_smul]
  have hlin : oddComb a b N B C - jacobiFactorOdd (firstBlock a b) (secondBlock a b) k l N f =
      oddComb a b N
      (fun q => B q - (((l : ℝ) - k - (firstBlock a b).card + 1 - (k + l + 2 * N + 1 : ℕ)) *
        (realChoose ((N : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2)) q.1 *
          realChoose ((N : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2 - 1)) q.2 *
            (-1) ^ q.2)) • f)
      (fun q => C q - (((k : ℝ) - l - (secondBlock a b).card + 1 - (k + l + 2 * N + 1 : ℕ)) *
        (realChoose ((N : ℝ) + ((l : ℝ) + (secondBlock a b).card / 2 - 1)) q.1 *
          realChoose ((N : ℝ) + ((k : ℝ) + (firstBlock a b).card / 2)) q.2 *
            (-1) ^ q.2)) • f) := by
    rw [hJ]
    simp only [oddComb, radialMonomial_sub, sum_sub_distrib, map_sub]
    abel
  have hmono : (blockDirac (firstBlock a b) + blockDirac (secondBlock a b))
      (oddComb a b N B C - jacobiFactorOdd (firstBlock a b) (secondBlock a b) k l N f) = 0 := by
    rw [map_sub, hD, blockDirac_add_eq_zero_of_mem (jacobiFactorOdd_mem
      firstBlock_disjoint_secondBlock firstBlock_union_secondBlock hf N rfl), sub_zero]
  rw [hlin] at hmono
  have h0 := oddComb_eq_zero_of_monogenic ha hb hmono
    (fun q => sub_mem (hB q) (Submodule.smul_mem _ _ hf))
    (fun q => sub_mem (hC q) (Submodule.smul_mem _ _ hf))
    (by simp only [hfdef, smul_smul]; rw [mul_inv_cancel₀ hα, one_smul, sub_self])
  rw [← sub_eq_zero, hlin, h0]

/-- `W_{k,ℓ,0} ⊆ M⁺_{(k,ℓ)}`. -/
theorem sepSpan_zero_le :
    sepSpan a b k l 0 ≤ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, j, e₁, e₂, f, hf, hc, rfl⟩
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  cases e₁ <;> cases e₂ <;> simp only [Bool.toNat_true, Bool.toNat_false] at hc <;> try omega
  rwa [SetLike.mem_coe, sepPiece_ff, radialMonomial_zero_zero]

/-- **Lemma 4.3** ([DSS92, II.4, Lemma 4.3, pp. 256–258], with Lemma 4.4, p. 260, corrected in
odd codegree): a monogenic element of `W_{k,ℓ,c}` is `S_{k+ℓ+c,k,ℓ} f` for some
`f ∈ M⁺_{(k,ℓ)}`. -/
theorem exists_jacobiFactor_of_mem_sepSpan (ha : 0 < a) (hb : 0 < b) {c : ℕ}
    {x : CliffordPolynomial (a + b)} (hx : x ∈ sepSpan a b k l c)
    (hD : (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) x = 0) :
    ∃ f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l,
      x = jacobiFactor (firstBlock a b) (secondBlock a b) (k + l + c) k l f := by
  rcases Nat.even_or_odd' c with ⟨N, rfl | rfl⟩
  · cases N with
    | zero => exact ⟨x, sepSpan_zero_le hx, by simp [jacobiFactor]⟩
    | succ N =>
        obtain ⟨f, hf, rfl⟩ := exists_jacobiFactorEven ha hb (N := N)
          (by rwa [show 2 * N + 2 = 2 * (N + 1) by ring]) hD
        exact ⟨f, hf, (jacobiFactor_add_two_mul ..).symm⟩
  · obtain ⟨f, hf, rfl⟩ := exists_jacobiFactorOdd ha hb hx hD
    exact ⟨f, hf, (jacobiFactor_add_two_mul_add_one ..).symm⟩

end Core

/-! ### Theorem 4.5: the decomposition of `M⁺(m; s)` -/

/-- **`f ↦ S_{s,k,ℓ} f` as a real-linear map** (`jacobiFactor`). -/
def jacobiFactorLinearMap {n : ℕ} (S T : Finset (Fin n)) (s k l : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n where
  toFun := jacobiFactor S T s k l
  map_add' f g := by
    unfold jacobiFactor
    split_ifs <;> simp only [jacobiFactorEven, jacobiFactorOdd, jacobiHomogeneousMul,
      radialMonomial_add, smul_add, sum_add_distrib, map_add] <;> abel
  map_smul' c f := by
    unfold jacobiFactor
    split_ifs <;> simp only [jacobiFactorEven, jacobiFactorOdd, jacobiHomogeneousMul,
      radialMonomial_smul, smul_sum, map_sum, map_smul, smul_sub, smul_smul, mul_comm c,
      mul_assoc, RingHom.id_apply]

theorem jacobiFactorLinearMap_apply {n : ℕ} (S T : Finset (Fin n)) (s k l : ℕ)
    (f : CliffordPolynomial n) : jacobiFactorLinearMap S T s k l f = jacobiFactor S T s k l f :=
  rfl

/-- A piece of the block Fischer decomposition of `ℝ^{a+b}`, in the notation of `sepPiece`. -/
theorem polyaxialFischerPiece_twoBlocks (t : (Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ))
    (Q : CliffordPolynomial (a + b)) :
    polyaxialFischerPiece (twoBlocks a b) t.1 t.2.1 Q =
      sepPiece a b (t.1 0) (t.1 1) (t.2.1 0) (t.2.1 1) Q := by
  have ht1 : t.1 = Finsupp.single 0 (t.1 0) + Finsupp.single 1 (t.1 1) := by
    ext j
    fin_cases j <;> simp
  have ht2 : t.2.1 = ![t.2.1 0, t.2.1 1] := by
    ext j
    fin_cases j <;> rfl
  rw [sepPiece, ← ht1, ← ht2]

/-- A piece of the block Fischer decomposition of `ℝ^{a+b}` lies in `W_{k,ℓ,c}` for its indices. -/
theorem polyaxialFischerPiece_mem_sepSpan (t : (Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ))
    {Q : CliffordPolynomial (a + b)} (hQ : Q ∈ blockMonogenicSubmodule (twoBlocks a b) t.2.2) :
    polyaxialFischerPiece (twoBlocks a b) t.1 t.2.1 Q ∈
      sepSpan a b (t.2.2 0) (t.2.2 1)
        (2 * t.1 0 + 2 * t.1 1 + (t.2.1 0).toNat + (t.2.1 1).toNat) := by
  rw [polyaxialFischerPiece_twoBlocks]
  exact sepPiece_mem_sepSpan (mem_separatelyMonogenicSubmodule_of_mem hQ) rfl

/-- **Theorem 4.5, the pieces span** ([DSS92, II.4, Theorem 4.5 and its proof, pp. 262–263,
through Lemma 4.2, (4.2) and Lemma 4.3, pp. 255–258]): every `P ∈ M⁺(a + b; s)` is a sum
`∑_{k+ℓ≤s} S_{s,k,ℓ} f_{k,ℓ}` with `f_{k,ℓ} ∈ M⁺_{(k,ℓ)}`. -/
theorem mem_iSup_jacobiFactor (ha : 0 < a) (hb : 0 < b) {s : ℕ} {P : CliffordPolynomial (a + b)}
    (hP : P ∈ homogeneousMonogenicSubmodule (a + b) s) :
    P ∈ ⨆ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s},
      (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) q.1.1 q.1.2).map
        (jacobiFactorLinearMap (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2) := by
  -- the block Fischer decomposition of `P`
  have hP' : P ∈ ⨆ t : (Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ),
      (blockMonogenicSubmodule (twoBlocks a b) t.2.2).map
        (polyaxialFischerPiece (twoBlocks a b) t.1 t.2.1) := by
    rw [(polyaxialFischer_isInternal (twoBlocks a b) (twoBlocks_disjoint a b)
      (twoBlocks_nonempty ha hb)).submodule_iSup_eq_top]
    trivial
  obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.1 hP'
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hF
  set g : (Fin 2 →₀ ℕ) × (Fin 2 → Bool) × (Fin 2 → ℕ) → ℕ × ℕ × ℕ := fun t =>
    (t.2.2 0, t.2.2 1, 2 * t.1 0 + 2 * t.1 1 + (t.2.1 0).toNat + (t.2.1 1).toNat) with hg
  have hμW : ∀ t, (μ t : CliffordPolynomial (a + b)) ∈ sepSpan a b (g t).1 (g t).2.1 (g t).2.2 := by
    intro t
    obtain ⟨Q, hQ, hQe⟩ := (μ t).2
    rw [← hQe]
    exact polyaxialFischerPiece_mem_sepSpan t hQ
  -- grouping the pieces by `(k, ℓ, c)`
  set G : ℕ × ℕ × ℕ → CliffordPolynomial (a + b) := fun u =>
    ∑ t ∈ F with g t = u, (μ t : CliffordPolynomial (a + b)) with hG
  have hGW : ∀ u, G u ∈ sepSpan a b u.1 u.2.1 u.2.2 := fun u =>
    Submodule.sum_mem _ fun t ht => by
      rw [← (mem_filter.1 ht).2]
      exact hμW t
  have hPsum : P = ∑ u ∈ F.image g, G u := by
    rw [hG, sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem g ht), hμ]
  -- the Euler operator: only the pieces of degree `s` survive
  have hE : (blockEuler (firstBlock a b) + blockEuler (secondBlock a b)) P = (s : ℝ) • P := by
    rw [LinearMap.add_apply, ← polynomialEuler_eq_blockEuler_add firstBlock_disjoint_secondBlock
      firstBlock_union_secondBlock, polynomialEuler_eq_nsmul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 hP).1, Nat.cast_smul_eq_nsmul]
  have hGs : ∀ u ∈ F.image g, u.1 + u.2.1 + u.2.2 ≠ s → G u = 0 := by
    have hsum : ∑ u ∈ F.image g, ((((u.1 + u.2.1 + u.2.2 : ℕ) : ℝ) - s) • G u) = 0 := by
      have h : ∑ u ∈ F.image g, ((blockEuler (firstBlock a b) + blockEuler (secondBlock a b))
          (G u) - (s : ℝ) • G u) = 0 := by
        rw [sum_sub_distrib, ← map_sum, ← smul_sum, ← hPsum, hE, sub_self]
      rw [← h]
      refine sum_congr rfl fun u _ => ?_
      rw [blockEuler_add_of_mem_sepSpan (hGW u)]
      module
    have h0 := eq_zero_of_sum_mem_sepSpan ha hb (F.image g) id (Set.injOn_id _) _
      (fun u _ => Submodule.smul_mem _ _ (hGW u)) hsum
    exact fun u hu hne =>
      (smul_eq_zero.1 (h0 u hu)).resolve_left (sub_ne_zero.2 (by exact_mod_cast hne))
  -- the Dirac operator: every group is monogenic
  have hDP := blockDirac_add_eq_zero_of_mem hP
  have hDG : ∀ u ∈ F.image g,
      (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (G u) = 0 := by
    have hzero : ∀ u, ¬0 < u.2.2 →
        (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (G u) = 0 := by
      intro u hu
      have h := hGW u
      rw [show u.2.2 = 0 by omega] at h
      exact blockDirac_add_eq_zero_of_mem_sepSpan_zero h
    have hsum : ∑ u ∈ (F.image g).filter (fun u => 0 < u.2.2),
        (blockDirac (firstBlock a b) + blockDirac (secondBlock a b)) (G u) = 0 := by
      rw [hPsum, map_sum, ← sum_filter_add_sum_filter_not _ (fun u => 0 < u.2.2)] at hDP
      rwa [sum_eq_zero fun u hu => hzero u (mem_filter.1 hu).2, add_zero] at hDP
    have h0 := eq_zero_of_sum_mem_sepSpan ha hb ((F.image g).filter (fun u => 0 < u.2.2))
      (fun u => (u.1, u.2.1, u.2.2 - 1)) ?_ _ ?_ hsum
    · intro u hu
      by_cases h : 0 < u.2.2
      · exact h0 u (mem_filter.2 ⟨hu, h⟩)
      · exact hzero u h
    · intro u hu v hv huv
      have hu' := (mem_filter.1 hu).2
      have hv' := (mem_filter.1 hv).2
      simp only [Prod.mk.injEq] at huv
      exact Prod.ext huv.1 (Prod.ext huv.2.1 (by omega))
    · intro u hu
      have hu' := (mem_filter.1 hu).2
      have h := hGW u
      rw [show u.2.2 = u.2.2 - 1 + 1 by omega] at h
      exact blockDirac_add_mem_sepSpan h
  -- each group of degree `s` is `S_{s,k,ℓ} f`
  rw [hPsum]
  refine Submodule.sum_mem _ fun u hu => ?_
  by_cases hdeg : u.1 + u.2.1 + u.2.2 = s
  · obtain ⟨f, hf, hfe⟩ := exists_jacobiFactor_of_mem_sepSpan ha hb (hGW u) (hDG u hu)
    rw [hfe, hdeg]
    exact Submodule.mem_iSup_of_mem (⟨(u.1, u.2.1), by omega⟩ : {q : ℕ × ℕ // q.1 + q.2 ≤ s})
      ⟨f, hf, rfl⟩
  · rw [hGs u hu hdeg]
    exact zero_mem _

/-- **Theorem 4.5, spanning** ([DSS92, II.4, Theorem 4.5, pp. 262–263]):
`M⁺(a + b; s) = ∑_{k+ℓ≤s} S_{s,k,ℓ} M⁺_{(k,ℓ)}`. -/
theorem iSup_jacobiFactor_eq (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    ⨆ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s},
        (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) q.1.1 q.1.2).map
          (jacobiFactorLinearMap (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2) =
      homogeneousMonogenicSubmodule (a + b) s := by
  refine le_antisymm (iSup_le fun q => Submodule.map_le_iff_le_comap.2 fun f hf => ?_)
    fun P hP => mem_iSup_jacobiFactor ha hb hP
  exact jacobiFactor_mem firstBlock_disjoint_secondBlock firstBlock_union_secondBlock hf q.2

/-- The Gaussian-orthogonal complement of a polynomial, as a real subspace. -/
def hermiteOrthogonal {n : ℕ} (x : CliffordPolynomial n) : Submodule ℝ (CliffordPolynomial n) where
  carrier := {y | hermiteInner x y = 0}
  add_mem' {y z} hy hz := by
    change hermiteInner x (y + z) = 0
    rw [hermiteInner_add_right, show hermiteInner x y = 0 from hy,
      show hermiteInner x z = 0 from hz, add_zero]
  zero_mem' := hermiteInner_zero_right x
  smul_mem' c y hy := by
    change hermiteInner x (c • y) = 0
    rw [hermiteInner_smul_right, show hermiteInner x y = 0 from hy, smul_zero]

/-- **Theorem 4.5, directness** ([DSS92, II.4, Theorem 4.5 and its proof, pp. 262–263]): the
spaces `S_{s,k,ℓ} M⁺_{(k,ℓ)}`, `k + ℓ ≤ s`, are independent, being mutually orthogonal for the
Gaussian pairing (`hermiteInner_jacobiFactor_eq_zero`), which is definite. -/
theorem iSupIndep_jacobiFactor (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    iSupIndep fun q : {q : ℕ × ℕ // q.1 + q.2 ≤ s} =>
      (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) q.1.1 q.1.2).map
        (jacobiFactorLinearMap (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2) := by
  rw [iSupIndep_def]
  intro q
  rw [Submodule.disjoint_def]
  rintro _ ⟨f, hf, rfl⟩ hx
  have hle : (⨆ (j : {q : ℕ × ℕ // q.1 + q.2 ≤ s}) (_ : j ≠ q),
      (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) j.1.1 j.1.2).map
        (jacobiFactorLinearMap (firstBlock a b) (secondBlock a b) s j.1.1 j.1.2)) ≤
      hermiteOrthogonal
        (jacobiFactorLinearMap (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2 f) := by
    refine iSup₂_le fun j hj => ?_
    rintro _ ⟨g, hg, rfl⟩
    refine hermiteInner_jacobiFactor_eq_zero ha hb hf hg q.2 j.2 fun h => hj ?_
    exact Subtype.ext (Prod.ext (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm)
  exact eq_zero_of_cliffordScalarCoord_hermiteInner_self (by
    rw [show hermiteInner _ _ = 0 from hle hx, map_zero])

/-- An even combination as a sum of pieces. -/
theorem evenComb_eq_sum (N : ℕ) (A D : ℕ × ℕ → CliffordPolynomial (a + b)) :
    evenComb a b N A D = ∑ q ∈ antidiagonal (N + 1), sepPiece a b q.1 q.2 false false (A q) +
      ∑ q ∈ antidiagonal N, sepPiece a b q.1 q.2 true true (-D q) := by
  simp only [evenComb, sepPiece_ff, sepPiece_tt, map_neg, map_sum,
    sum_neg_distrib, sub_eq_add_neg]

/-- An odd combination as a sum of pieces. -/
theorem oddComb_eq_sum (N : ℕ) (B C : ℕ × ℕ → CliffordPolynomial (a + b)) :
    oddComb a b N B C = ∑ q ∈ antidiagonal N, sepPiece a b q.1 q.2 false true (B q) +
      ∑ q ∈ antidiagonal N, sepPiece a b q.1 q.2 true false (-C q) := by
  simp only [oddComb, sepPiece_ft, sepPiece_tf, map_neg, map_sum,
    sum_neg_distrib, sub_eq_add_neg]

/-- **`f ↦ S_{s,k,ℓ} f` is injective on `M⁺_{(k,ℓ)}`**: the top piece of `S_{s,k,ℓ} f`,
`r₁^{2n} f` with coefficient `P_n^{(ℓ+m₂/2−1, k+m₁/2−1)}(1) > 0` in even codegree `2n` and
`x₂ r₁^{2n} f` with coefficient `(ℓ − k − m₁ + 1 − s) P_n^{(ℓ+m₂/2, k+m₁/2−1)}(1) ≠ 0` in odd
codegree `2n + 1`, determines `f` (`eq_zero_of_sum_sepPiece_eq_zero`). -/
theorem eq_zero_of_jacobiFactor_eq_zero (ha : 0 < a) (hb : 0 < b) {s k l : ℕ}
    {f : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hkl : k + l ≤ s) (h : jacobiFactor (firstBlock a b) (secondBlock a b) s k l f = 0) :
    f = 0 := by
  have hS := card_firstBlock_pos (b := b) ha
  have hT := card_secondBlock_pos (a := a) hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rcases Nat.even_or_odd' d with ⟨N, rfl | rfl⟩
  · cases N with
    | zero => simpa [jacobiFactor] using h
    | succ N =>
        rw [jacobiFactor_add_two_mul, jacobiFactorEven, jacobiHomogeneousMul,
          jacobiHomogeneousMul] at h
        simp only [← radialMonomial_smul] at h
        change evenComb a b N (fun q => _ • f) (fun q => _ • f) = 0 at h
        rw [evenComb_eq_sum] at h
        have key := eq_zero_of_sum_sepPiece_add_sum_sepPiece ha hb (by decide) _ _ _ _
          (fun q => Submodule.smul_mem _ _ hf) (fun q => neg_mem (Submodule.smul_mem _ _ hf)) h
        have h0 := key.1 (N + 1, 0) (mem_antidiagonal.2 rfl)
        simp only [realChoose_zero, pow_zero, mul_one, smul_eq_zero] at h0
        refine h0.resolve_left (realChoose_pos ?_).ne'
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) l]
  · rw [jacobiFactor_add_two_mul_add_one, jacobiFactorOdd, jacobiHomogeneousMul,
      jacobiHomogeneousMul] at h
    simp only [← radialMonomial_smul, smul_sum, ← map_smul] at h
    change oddComb a b N (fun q => _ • _ • f) (fun q => _ • _ • f) = 0 at h
    rw [oddComb_eq_sum] at h
    have key := eq_zero_of_sum_sepPiece_add_sum_sepPiece ha hb (by decide) _ _ _ _
      (fun q => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hf))
      (fun q => neg_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hf))) h
    have h0 := key.1 (N, 0) (mem_antidiagonal.2 rfl)
    simp only [realChoose_zero, pow_zero, mul_one, smul_eq_zero] at h0
    rcases h0 with h0 | h0 | h0
    · push_cast at h0
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
    · refine absurd h0 (realChoose_pos ?_).ne'
      linarith [Nat.cast_nonneg (α := ℝ) l]
    · exact h0

end CliffordAnalysis

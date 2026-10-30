/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Sym.Card
public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterBasis
public import CliffordAnalysis.Polynomial.MonogenicDimension

/-!
# The Fueter basis of a block indexed by multisets

[DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245, and the remark after it, p. 246]: the Fueter
polynomials `V^{(l)}` of a block, indexed by the combinations `(l)` of `{2, …, m}` with
repetition, multiplied by a basis `wᵢ` of `V`, form a basis of the `V`-valued inner spherical
monogenics of degree `k`. `Harmonic/Polyaxial/BlockFueterBasis.lean` indexes the `V_l` by words with
coefficient families symmetric in the word; this file indexes them literally by multisets
`α ∈ Sym {1, …, a} k`, one `V_α` per multiset, proves that the family is a `Basis` of the space,
and reads off its dimension, compared with the Fischer count of
`Polynomial/MonogenicDimension.lean` (compare [DSS92, II.4, Lemma 4.1, p. 254]).

* `symOfWord l` — the multiset of letters of a word; `symOfWord_comp_perm`,
  `exists_perm_of_symOfWord_eq` — two words have the same multiset iff they differ by a
  permutation (via `Tuple.sort`); `symWord α` — a chosen word of `α`; `symWordCount α` — the
  number `k!/α!` of words of `α`; `sum_word_eq_sum_sym` — for `F` symmetric in the word,
  `∑_l F(l) = ∑_α (k!/α!) F(l_α)`.
* `blockFueterSym α = V_α`, `blockFueterPolynomial_eq_blockFueterSym` — `V_l = V_α` for every
  word `l` of `α`.
* `blockHomogeneousMonogenic ρ k` — the real space of `P : ℝ^{a+1} → W` homogeneous of degree `k`
  (`IsDiagPoly`) with `∂_x P = 0`, `Cl_{0,a+1}` acting on `W` through `ρ`.
* `eq_zero_of_sum_blockFueterSym_eq_zero` — **linear independence over the multisets**:
  `∑_α ρ(V_α(x)) c_α = 0` for all `x` forces `c = 0`.
* `eq_sum_blockFueterSym` — **the expansion over the multisets**:
  `P(x) = ∑_α ((k!/α!)/k!) ρ(V_α(x)) ∂^α P(0)`.
* `blockFueterSymBasis ρ bW` — **Theorem 3.3.1 (ii) with the remark of p. 246**: for a basis
  `bW = (wᵢ)` of `W`, the `x ↦ ρ(V_α(x)) wᵢ`, `(α, i) ∈ Sym {1, …, a} k × ι`, form a basis;
  `finrank_blockHomogeneousMonogenic` — `dim = C(a + k − 1, k) · dim W`.
* `blockCliffordFueterSymBasis a k` — for `V = Cl_{0,a+1}` with the left-regular action
  (`blockLeftRegularAction`), the basis `x ↦ V_α(x) e_A`, `A ⊆ {0, …, a}`;
  `finrank_blockHomogeneousMonogenic_leftRegular` — `dim = 2^{a+1} C(a + k − 1, k)`;
  `finrank_blockHomogeneousMonogenic_eq_homogeneousMonogenicPolynomial` — **consistency**: this
  is the dimension `2^{a+1} C(a + k − 1, k)` of `HomogeneousMonogenicPolynomial (a + 1) k`
  obtained from the Fischer decomposition (`finrank_homogeneousMonogenic_closedForm`).

## Deviations from the source

The block is `ℝ^{a+1}`, its first coordinate `x_0` playing the source's `x^{(1)}`, so the
combinations are multisets of `{1, …, a}` (`Sym (Fin a) k`) rather than of `{2, …, m}`. The
space is one of functions, "polynomial" read as `IsDiagPoly`, with values in a finite-dimensional
real normed space `W` (for `Cl_{0,a+1}`, its coordinates); the source asks `V` to be a
representation space of `Pin(m)`, here any algebra action `ρ` of `Cl_{0,a+1}` on `W`. The
coefficients are `(1/α!) ∂^α P(0)` with `1/α!` written `(k!/α!)/k!`. The consistency theorem
compares the dimension of this function space with that of the space of Clifford polynomials of
`Polynomial/`; no isomorphism between the two spaces is constructed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

section Words

variable {a k : ℕ}

/-- The multiset of letters of a word `l ∈ {1, …, a}^k`, the source's combination `(l)`. -/
def symOfWord (l : Fin k → Fin a) : Sym (Fin a) k :=
  ⟨(List.ofFn l : Multiset (Fin a)), by simp⟩

/-- Permuting the letters of a word does not change its multiset. -/
theorem symOfWord_comp_perm (l : Fin k → Fin a) (σ : Equiv.Perm (Fin k)) :
    symOfWord (l ∘ σ) = symOfWord l :=
  Subtype.ext (Multiset.coe_eq_coe.2 (σ.ofFn_comp_perm l))

/-- Two words with the same multiset of letters differ by a permutation. -/
theorem exists_perm_of_symOfWord_eq {l m : Fin k → Fin a} (h : symOfWord l = symOfWord m) :
    ∃ σ : Equiv.Perm (Fin k), m = l ∘ σ := by
  have hp : List.Perm (List.ofFn l) (List.ofFn m) :=
    Multiset.coe_eq_coe.1 (congrArg Subtype.val h)
  have hs : l ∘ Tuple.sort l = m ∘ Tuple.sort m :=
    List.ofFn_injective <| (((Tuple.sort l).ofFn_comp_perm l).trans
      (hp.trans ((Tuple.sort m).ofFn_comp_perm m).symm)).eq_of_pairwise'
        (Tuple.monotone_sort l).sortedLE_ofFn.pairwise
        (Tuple.monotone_sort m).sortedLE_ofFn.pairwise
  refine ⟨(Tuple.sort m).symm.trans (Tuple.sort l), funext fun i => ?_⟩
  simpa using (congrFun hs ((Tuple.sort m).symm i)).symm

/-- Every multiset of size `k` is the multiset of a word. -/
theorem symOfWord_surjective : Function.Surjective (symOfWord (a := a) (k := k)) := by
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with
  | h L =>
    obtain rfl : L.length = k := hs
    exact ⟨L.get, Subtype.ext (by simp [symOfWord, List.ofFn_get])⟩

/-- A chosen word with multiset `α`. -/
def symWord (α : Sym (Fin a) k) : Fin k → Fin a :=
  Classical.choose (symOfWord_surjective α)

/-- The chosen word has multiset `α`. -/
@[simp]
theorem symOfWord_symWord (α : Sym (Fin a) k) : symOfWord (symWord α) = α :=
  Classical.choose_spec (symOfWord_surjective α)

/-- The number of words with multiset `α`, the multinomial `k! / α!`. -/
def symWordCount (α : Sym (Fin a) k) : ℕ :=
  (Finset.univ.filter fun l : Fin k → Fin a => symOfWord l = α).card

/-- Every multiset of size `k` is the multiset of at least one word. -/
theorem symWordCount_pos (α : Sym (Fin a) k) : 0 < symWordCount α :=
  Finset.card_pos.2 ⟨symWord α, by simp⟩

/-- **Regrouping a sum over words by multisets**: for `F` invariant under permutations of the
word, `∑_l F(l) = ∑_α (k!/α!) F(l_α)`, `l_α` the chosen word of the multiset `α`. -/
theorem sum_word_eq_sum_sym {M : Type*} [AddCommMonoid M] (F : (Fin k → Fin a) → M)
    (hF : ∀ l (σ : Equiv.Perm (Fin k)), F (l ∘ σ) = F l) :
    ∑ l, F l = ∑ α : Sym (Fin a) k, symWordCount α • F (symWord α) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ symOfWord F]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [symWordCount, ← Finset.sum_const]
  refine Finset.sum_congr (by congr) fun l hl => ?_
  have hl' : symOfWord l = symOfWord (symWord α) := by
    rw [symOfWord_symWord]; exact (Finset.mem_filter.1 hl).2
  obtain ⟨σ, hσ⟩ := exists_perm_of_symOfWord_eq hl'
  rw [hσ, hF]

end Words

section Block

variable {a k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `V_{l ∘ σ} = V_l`: the Fueter polynomial depends only on the multiset of the word. -/
theorem blockFueterPolynomial_comp_perm (l : Fin k → Fin a) (σ : Equiv.Perm (Fin k))
    (x : EuclideanPoint (a + 1)) :
    blockFueterPolynomial (l ∘ σ) x = blockFueterPolynomial l x := by
  simp only [blockFueterPolynomial]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => rfl

/-- The Fueter polynomial `V_α` of a multiset `α` of size `k` of `{1, …, a}`, the source's
`V^{(l)}` indexed by the combination `(l)`. -/
def blockFueterSym (α : Sym (Fin a) k) (x : EuclideanPoint (a + 1)) :
    EuclideanCliffordAlgebra (a + 1) :=
  blockFueterPolynomial (symWord α) x

/-- `V_l = V_α` for every word `l` with multiset `α`: the choice of the word does not matter. -/
theorem blockFueterPolynomial_eq_blockFueterSym (l : Fin k → Fin a)
    (x : EuclideanPoint (a + 1)) :
    blockFueterPolynomial l x = blockFueterSym (symOfWord l) x := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_symOfWord_eq (symOfWord_symWord (symOfWord l)).symm
  rw [blockFueterSym, hσ, blockFueterPolynomial_comp_perm]

/-- The derivative of a sum of differentiable functions under `actDirac`. -/
theorem actDirac_add (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    {f g : EuclideanPoint (a + 1) → W} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (y : EuclideanPoint (a + 1)) :
    actDirac ρ (f + g) y = actDirac ρ f y + actDirac ρ g y := by
  rw [actDirac_eq_sum_fderiv ρ ((hf y).add (hg y)), actDirac_eq_sum_fderiv ρ (hf y),
    actDirac_eq_sum_fderiv ρ (hg y), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_add (hf y) (hg y), add_apply, map_add]

/-- `actDirac` commutes with real scalars on differentiable functions. -/
theorem actDirac_smul (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    {f : EuclideanPoint (a + 1) → W} (hf : Differentiable ℝ f) (c : ℝ)
    (y : EuclideanPoint (a + 1)) : actDirac ρ (c • f) y = c • actDirac ρ f y := by
  rw [actDirac_eq_sum_fderiv ρ ((hf y).const_smul c), actDirac_eq_sum_fderiv ρ (hf y),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_smul (hf y), smul_apply, map_smul]

/-- **The space of homogeneous monogenic polynomials of degree `k`** on `ℝ^{a+1}` with values in
`W`, `Cl_{0,a+1}` acting through `ρ`: the source's inner spherical monogenics of degree `k`. -/
def blockHomogeneousMonogenic (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (k : ℕ) : Submodule ℝ (EuclideanPoint (a + 1) → W) where
  carrier := {P | IsDiagPoly k P ∧ ∀ y, actDirac ρ P y = 0}
  zero_mem' := ⟨IsDiagPoly.zero, fun y => by
    simpa using actDirac_smul ρ (f := 0) (differentiable_const 0) 0 y⟩
  add_mem' := fun {P Q} hP hQ => ⟨hP.1.add hQ.1, fun y => by
    rw [actDirac_add ρ (hP.1.contDiff (n := 1)).differentiable_one
      (hQ.1.contDiff (n := 1)).differentiable_one, hP.2, hQ.2, add_zero]⟩
  smul_mem' := fun c P hP => ⟨hP.1.smul c, fun y => by
    rw [actDirac_smul ρ (hP.1.contDiff (n := 1)).differentiable_one, hP.2, smul_zero]⟩

/-- Membership in `blockHomogeneousMonogenic`. -/
theorem mem_blockHomogeneousMonogenic {ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W}
    {P : EuclideanPoint (a + 1) → W} :
    P ∈ blockHomogeneousMonogenic ρ k ↔ IsDiagPoly k P ∧ ∀ y, actDirac ρ P y = 0 :=
  Iff.rfl

/-- `x ↦ ρ(V_α(x)) w` lies in the space: Theorem 3.3.1 (i) for the multiset `α`. -/
theorem blockFueterSym_mem (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (α : Sym (Fin a) k) (w : W) :
    (fun x => ρ (blockFueterSym α x) w) ∈ blockHomogeneousMonogenic ρ k :=
  ⟨isDiagPoly_blockFueterPolynomial ρ _ w, actDirac_blockFueterPolynomial ρ _ w⟩

/-- **Linear independence of the `V_α` over the multisets** [DSS92, II.3.3, Theorem 3.3.1 (ii),
p. 245]: if `∑_α ρ(V_α(x)) c_α = 0` for all `x`, then every `c_α` vanishes. -/
theorem eq_zero_of_sum_blockFueterSym_eq_zero
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {c : Sym (Fin a) k → W}
    (h0 : ∀ x, ∑ α, ρ (blockFueterSym α x) (c α) = 0) : c = 0 := by
  have hd := eq_zero_of_sum_blockFueterPolynomial_eq_zero ρ
    (c := fun l => ((symWordCount (symOfWord l) : ℝ))⁻¹ • c (symOfWord l))
    (fun l σ => by simp only [symOfWord_comp_perm]) (fun x => by
      rw [sum_word_eq_sum_sym _ (fun l σ => by
        simp only [blockFueterPolynomial_comp_perm, symOfWord_comp_perm]), ← h0 x]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [symOfWord_symWord, map_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast (symWordCount_pos α).ne'), one_smul]
      rfl)
  funext β
  simpa only [symOfWord_symWord, Pi.zero_apply, smul_eq_zero, inv_eq_zero,
    Nat.cast_eq_zero, (symWordCount_pos β).ne', false_or] using congrFun hd (symWord β)

/-- **Theorem 3.3.1 (ii) over the multisets** [DSS92, II.3.3, p. 245]: a homogeneous monogenic
polynomial `P` of degree `k` is `P(x) = ∑_α (1/α!) ρ(V_α(x)) ∂^α P(0)`, with
`1/α! = (k!/α!)/k!` and `∂^α P(0) = ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0)` along any word `l` of `α`. -/
theorem eq_sum_blockFueterSym [FiniteDimensional ℝ W]
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {P : EuclideanPoint (a + 1) → W}
    (hP : P ∈ blockHomogeneousMonogenic ρ k) (x : EuclideanPoint (a + 1)) :
    P x = ∑ α : Sym (Fin a) k, (((k.factorial : ℝ))⁻¹ * symWordCount α) •
      ρ (blockFueterSym α x) (blockTaylorCoeff (symWord α) P) := by
  rw [IsDiagPoly.eq_sum_blockFueterPolynomial ρ hP.1 hP.2 x,
    sum_word_eq_sum_sym _ (fun l σ => by
      simp only [blockFueterPolynomial_comp_perm, hP.1.blockTaylorCoeff_comp_perm]),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rfl

/-- The family `(α, i) ↦ ρ(V_α(·)) wᵢ` in the space, `wᵢ` a basis of `W`. -/
def blockFueterSymFamily (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    {ι : Type*} (bW : Module.Basis ι ℝ W) (q : Sym (Fin a) k × ι) :
    blockHomogeneousMonogenic ρ k :=
  ⟨fun x => ρ (blockFueterSym q.1 x) (bW q.2), blockFueterSym_mem ρ q.1 (bW q.2)⟩

/-- **The `ρ(V_α) wᵢ` are linearly independent** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245;
remark, p. 246]. -/
theorem linearIndependent_blockFueterSymFamily
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {ι : Type*} [Fintype ι]
    (bW : Module.Basis ι ℝ W) :
    LinearIndependent ℝ (blockFueterSymFamily (k := k) ρ bW) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : ∀ x, ∑ α, ρ (blockFueterSym α x) (∑ i, g (α, i) • bW i) = 0 := fun x => by
    have := congrFun (congrArg Subtype.val hg) x
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      blockFueterSymFamily, Fintype.sum_prod_type, ZeroMemClass.coe_zero,
      Pi.zero_apply] at this
    simpa only [map_sum, map_smul] using this
  have hc := eq_zero_of_sum_blockFueterSym_eq_zero ρ h0
  rintro ⟨α, i⟩
  exact (Fintype.linearIndependent_iff.1 bW.linearIndependent) _ (congrFun hc α) i

/-- **The `ρ(V_α) wᵢ` span the space** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245; remark,
p. 246]. -/
theorem span_blockFueterSymFamily [FiniteDimensional ℝ W]
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {ι : Type*} [Fintype ι]
    (bW : Module.Basis ι ℝ W) :
    ⊤ ≤ Submodule.span ℝ (Set.range (blockFueterSymFamily (k := k) ρ bW)) := by
  rintro ⟨P, hP⟩ -
  have hP' : (⟨P, hP⟩ : blockHomogeneousMonogenic ρ k) =
      ∑ q : Sym (Fin a) k × ι, ((((k.factorial : ℝ))⁻¹ * symWordCount q.1) *
        bW.repr (blockTaylorCoeff (symWord q.1) P) q.2) • blockFueterSymFamily ρ bW q := by
    refine Subtype.ext (funext fun x => ?_)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      blockFueterSymFamily, Fintype.sum_prod_type]
    rw [eq_sum_blockFueterSym ρ hP x]
    refine Finset.sum_congr rfl fun α _ => ?_
    conv_lhs => rw [← bW.sum_repr (blockTaylorCoeff (symWord α) P)]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [hP']
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

/-- **The basis of Theorem 3.3.1 (ii)** [DSS92, II.3.3, p. 245, and the remark after it, p. 246]:
the `x ↦ ρ(V_α(x)) wᵢ`, `α` a multiset of size `k` of `{1, …, a}` and `wᵢ` a basis of `W`, form a
basis of the homogeneous monogenic polynomials of degree `k`. -/
def blockFueterSymBasis [FiniteDimensional ℝ W]
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {ι : Type*} [Fintype ι]
    (bW : Module.Basis ι ℝ W) :
    Module.Basis (Sym (Fin a) k × ι) ℝ (blockHomogeneousMonogenic ρ k) :=
  Module.Basis.mk (linearIndependent_blockFueterSymFamily ρ bW) (span_blockFueterSymFamily ρ bW)

/-- The basis vector `(α, i)` is `x ↦ ρ(V_α(x)) wᵢ`. -/
@[simp]
theorem blockFueterSymBasis_apply [FiniteDimensional ℝ W]
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {ι : Type*} [Fintype ι]
    (bW : Module.Basis ι ℝ W) (q : Sym (Fin a) k × ι) :
    (blockFueterSymBasis ρ bW q : EuclideanPoint (a + 1) → W) =
      fun x => ρ (blockFueterSym q.1 x) (bW q.2) := by
  rw [blockFueterSymBasis, Module.Basis.mk_apply]
  rfl

/-- **The dimension count** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245; compare II.4,
Lemma 4.1, p. 254]: the homogeneous monogenic polynomials of degree `k` on `ℝ^{a+1}` with values
in `W` have dimension `C(a + k − 1, k) · dim W`, the number of multisets of size `k` of
`{1, …, a}` times `dim W`. -/
theorem finrank_blockHomogeneousMonogenic [FiniteDimensional ℝ W]
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) :
    Module.finrank ℝ (blockHomogeneousMonogenic ρ k) =
      (a + k - 1).choose k * Module.finrank ℝ W := by
  rw [Module.finrank_eq_card_basis (blockFueterSymBasis (k := k) ρ (Module.finBasis ℝ W)),
    Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fin]

end Block

section Clifford

variable {a k : ℕ}

/-- The left-regular action of `Cl_{0,a+1}` on itself, in coordinates: `ρ(A) C = A C`. With it,
`actDirac` is the left Dirac operator `∑ᵢ eᵢ ∂ᵢ` of `Cl_{0,a+1}`-valued functions. -/
def blockLeftRegularAction (a : ℕ) :
    EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ]
      Module.End ℝ (EuclideanCliffordCoordinates (a + 1)) :=
  ((euclideanCliffordCoordinateEquiv (a + 1)).conjAlgEquiv ℝ).toAlgHom.comp
    (Algebra.lmul ℝ _)

/-- `ρ(A) C = A C` in coordinates. -/
theorem blockLeftRegularAction_apply (A C : EuclideanCliffordAlgebra (a + 1)) :
    blockLeftRegularAction a A (euclideanCliffordCoordinateEquiv (a + 1) C) =
      euclideanCliffordCoordinateEquiv (a + 1) (A * C) := by
  simp [blockLeftRegularAction, LinearEquiv.conjAlgEquiv_apply]

/-- The basis `e_A` of `Cl_{0,a+1}`, in coordinates. -/
def blockCliffordCoordinateBasis (a : ℕ) :
    Module.Basis (Finset (Fin (a + 1))) ℝ (EuclideanCliffordCoordinates (a + 1)) :=
  (euclideanCliffordBasis (a + 1)).map (euclideanCliffordCoordinateEquiv (a + 1))

/-- **The basis `V_α e_A`** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245, and the remark after it,
p. 246, for `V = Cl_{0,m}`]: `x ↦ V_α(x) e_A`, `α` a multiset of size `k` of `{1, …, a}` and
`A ⊆ {0, …, a}`, is a basis of the left monogenic homogeneous polynomials of degree `k` on
`ℝ^{a+1}` with values in `Cl_{0,a+1}` (in coordinates). -/
def blockCliffordFueterSymBasis (a k : ℕ) :
    Module.Basis (Sym (Fin a) k × Finset (Fin (a + 1))) ℝ
      (blockHomogeneousMonogenic (blockLeftRegularAction a) k) :=
  blockFueterSymBasis (blockLeftRegularAction a) (blockCliffordCoordinateBasis a)

/-- The basis vector `(α, A)` is `x ↦ V_α(x) e_A`. -/
theorem blockCliffordFueterSymBasis_apply (q : Sym (Fin a) k × Finset (Fin (a + 1))) :
    (blockCliffordFueterSymBasis a k q : EuclideanPoint (a + 1) → _) = fun x =>
      euclideanCliffordCoordinateEquiv (a + 1)
        (blockFueterSym q.1 x * euclideanCliffordMonomial (a + 1) q.2) := by
  rw [blockCliffordFueterSymBasis, blockFueterSymBasis_apply]
  funext x
  rw [blockCliffordCoordinateBasis, Module.Basis.map_apply, euclideanCliffordBasis_eq_monomial,
    blockLeftRegularAction_apply]

/-- **The dimension count in `Cl_{0,a+1}`** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245; compare
II.4, Lemma 4.1, p. 254]: `dim M⁺(a + 1; k) = 2^{a+1} C(a + k − 1, k)`, the number of multisets of
size `k` of `{1, …, a}` times `2^{a+1}`. -/
theorem finrank_blockHomogeneousMonogenic_leftRegular (a k : ℕ) :
    Module.finrank ℝ (blockHomogeneousMonogenic (blockLeftRegularAction a) k) =
      2 ^ (a + 1) * (a + k - 1).choose k := by
  rw [Module.finrank_eq_card_basis (blockCliffordFueterSymBasis a k), Fintype.card_prod,
    Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin, mul_comm]

/-- **Consistency with the polynomial dimension formula**: the space of left monogenic
homogeneous polynomial functions of degree `k` on `ℝ^{a+1}`, counted through the basis `V_α e_A`,
has the dimension of `HomogeneousMonogenicPolynomial (a + 1) k`, counted by the Fischer
decomposition (`finrank_homogeneousMonogenic_closedForm`). -/
theorem finrank_blockHomogeneousMonogenic_eq_homogeneousMonogenicPolynomial (a k : ℕ) :
    Module.finrank ℝ (blockHomogeneousMonogenic (blockLeftRegularAction a) k) =
      Module.finrank ℝ (HomogeneousMonogenicPolynomial (a + 1) k) := by
  rw [finrank_blockHomogeneousMonogenic_leftRegular,
    finrank_homogeneousMonogenic_closedForm (Nat.succ_pos a),
    show a + 1 + k - 2 = a + k - 1 by omega]

end Clifford

end CliffordAnalysis

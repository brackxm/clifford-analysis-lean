/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsMonogenic

/-!
# Surjectivity of `d^{(j)}` and `d″`, and the homology of monogenic forms

[DSS92, IV.4, Lemmas 4.1 and 4.3, Theorems 4.2 and 4.4, pp. 377–379]: when the Dirac operator is
onto the coefficients, the horizontal maps `d^{(j)} : ℰ^{k,j} → ℰ^{k+1,j}` are onto (Lemma 4.3),
hence so is `d″ : ℰ^k → ℰ^{(k+1)″}` (Theorem 4.2); then the complex of monogenic forms is a
subcomplex of the de Rham complex satisfying the hypothesis of Lemma 4.1, so its inclusion induces
an isomorphism on homology (Theorem 4.4).

* `formPieceProj_add`, `formPieceProj_zsmul`, `formPieceProj_sum`, `formPieceProj_sub`,
  `isHomogeneousForm_formPieceProj`,
  `formPieceProj_of_isFormPiece`, `formPieceProj_formPieceProj`, `formPieceProj_dxWedge_iterate` —
  the projections `π^{k,j}` are additive on `k`-forms, idempotent and orthogonal, and commute with
  `(dx)^r ∧ ·`; `IsFormPiece.zsmul`, `IsFormPiece.isHomogeneousForm`.
* `formDirac_sum`, `formDerivComp_add`, `formDeriv_sub`, `formDoublePrimeProj_sub` — additivity.
* `exists_formDirac_eq` — `∂_x` is onto the `k`-forms when it is onto the coefficients.
* `exists_formDerivComp_self_eq`, `exists_isFormPiece_formDerivComp_self_eq`,
  `exists_isFormPiece_formDerivComp_eq` — **Lemma 4.3**: `d^{(j)} : ℰ^{k,j} → ℰ^{k+1,j}` is onto for
  `j ≤ k`, `k + j + 1 ≤ m`, first for `k = j` by induction on `j`, then by the shift `(dx)^{k−j}`.
* `not_succ_mem_doublePrimePieces`, `mem_primePieces_self`, `isPieceSum_formDoublePrimeProj` — the
  pieces of `ℰ^{k″}` have one parity, so `d″` sees only `d^{(i)}` on `ℰ^{k,i}`.
* `exists_formDerivDoublePrime_eq` — **Theorem 4.2**: `d″ : ℰ^k → ℰ^{(k+1)″}` is onto, for the
  forms `M`, and for the forms `M̃` outside `2(k + 1) = m`.
* `subcomplex_cycle`, `subcomplex_boundary` — **Lemma 4.1**, for a predicate `B` on forms closed
  under `d`: every cycle is homologous to a cycle in `B`, and a cycle in `B` that is a boundary is
  the boundary of an element of `B`.
* `formDerivAddHom`, `isMonogenicForm_zero`, `isMonogenicForm_of_formDeriv_zero`,
  `isMonogenicForm_sub_formDeriv`, `exists_isMonogenicForm_sub_formDeriv_of_closed`,
  `exists_isMonogenicForm_formDeriv_eq` — **Theorem 4.4**: the hypothesis of Lemma 4.1 holds for
  the monogenic forms, so a closed `k`-form is a monogenic one plus an exact one, and an exact
  monogenic form is `d` of a monogenic form; i.e. the inclusion of the complex of monogenic forms
  into the de Rham complex induces an isomorphism on homology.

## Deviations from the source

The surjectivity of the Dirac operator is a hypothesis on the coefficient module (it holds for the
smooth functions on `ℝ^m`, `Harmonic/SpinorForms/SpinorFormsSurjectiveSmooth.lean`). The source's proof of
Lemma 4.3 takes `τ` with `dx ∧ ∂_x τ = w` and reads Theorem 2.7 as `d^{(j)}(τ_{j−1} + τ_j) = w`;
the coefficients of Theorem 2.7 enter, and here `τ` is rescaled piece by piece by them
(`dxWedgeFormDiracCoeff`). The middle degree of the forms `M̃`, where the source argues separately
through `∂_x^{(k)}`, is left out here and treated in `SpinorFormsMiddle.lean`. Lemma 4.1 and
Theorem 4.4 are stated as the two halves (onto, one-to-one) of the isomorphism on homology rather
than through quotient groups, and the identification of the homology of the de Rham complex with
`H^k(Ω, S)` (de Rham's theorem) is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

/-! ### The projections are additive -/

omit [Module (EuclideanCliffordAlgebra m) S] in
private theorem isHomogeneousForm_zsmul {k : ℕ} (n : ℤ) {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) : IsHomogeneousForm k (n • w) := fun A hA => by
  rw [Pi.smul_apply, hw A hA, smul_zero]

omit [Module (EuclideanCliffordAlgebra m) S] in
private theorem isHomogeneousForm_sub {k : ℕ} {w v : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w)
    (hv : IsHomogeneousForm k v) : IsHomogeneousForm k (w - v) := fun A hA => by
  rw [Pi.sub_apply, hw A hA, hv A hA, sub_zero]

theorem isHomogeneousForm_formPieceProj (k j : ℕ) (w : Finset (Fin m) → S) :
    IsHomogeneousForm k (formPieceProj k j w) := by
  by_cases hj : j ≤ min k (m - k)
  · obtain ⟨hjk, p, hp, h⟩ := isFormPiece_formPieceProj k j w hj
    rw [h]
    exact hp.isHomogeneousForm_dxWedge_iterate hjk
  · simp only [formPieceProj, hj, ↓reduceIte]
    exact fun _ _ => rfl

theorem formPieceProj_add {k j : ℕ} {v v' : Finset (Fin m) → S} (hv : IsHomogeneousForm k v)
    (hv' : IsHomogeneousForm k v') :
    formPieceProj k j (v + v') = formPieceProj k j v + formPieceProj k j v' := by
  obtain ⟨q, hq, rfl⟩ := exists_isPieceSum_range hv
  obtain ⟨q', hq', rfl⟩ := exists_isPieceSum_range hv'
  have hsum : ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l] (q l) +
      ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l] (q' l) =
      ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l] ((q + q') l) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => (dxWedge_iterate_add _ _ _).symm
  rw [hsum, formPieceProj_of_eq_sum (q := q + q')
    (fun l hl => ⟨(hq l hl).1, (hq l hl).2.add (hq' l hl).2⟩),
    formPieceProj_of_eq_sum hq, formPieceProj_of_eq_sum hq']
  split_ifs
  · exact dxWedge_iterate_add _ _ _
  · rw [add_zero]

theorem formPieceProj_zsmul (n : ℤ) {k j : ℕ} {v : Finset (Fin m) → S}
    (hv : IsHomogeneousForm k v) :
    formPieceProj k j (n • v) = n • formPieceProj k j v := by
  obtain ⟨q, hq, rfl⟩ := exists_isPieceSum_range hv
  have hsum : n • ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l] (q l) =
      ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l] ((n • q) l) := by
    rw [smul_sum]
    exact sum_congr rfl fun l _ => (dxWedge_iterate_zsmul _ _ _).symm
  rw [hsum, formPieceProj_of_eq_sum (q := n • q) (fun l hl => ⟨(hq l hl).1, (hq l hl).2.zsmul n⟩),
    formPieceProj_of_eq_sum hq]
  split_ifs
  · exact dxWedge_iterate_zsmul _ _ _
  · rw [smul_zero]

theorem formPieceProj_sum {k j : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Finset (Fin m) → S}
    (hf : ∀ i ∈ s, IsHomogeneousForm k (f i)) :
    formPieceProj k j (∑ i ∈ s, f i) = ∑ i ∈ s, formPieceProj k j (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [formPieceProj_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, formPieceProj_add (hf a (mem_insert_self a s))
      (isHomogeneousForm_sum _ fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

theorem formPieceProj_sub {k j : ℕ} {v v' : Finset (Fin m) → S} (hv : IsHomogeneousForm k v)
    (hv' : IsHomogeneousForm k v') :
    formPieceProj k j (v - v') = formPieceProj k j v - formPieceProj k j v' := by
  rw [sub_eq_add_neg, ← neg_one_zsmul, formPieceProj_add hv (isHomogeneousForm_zsmul _ hv'),
    formPieceProj_zsmul _ hv',
    neg_one_zsmul, ← sub_eq_add_neg]

/-- `π^{k,j}` of a piece of `ℰ^{k,i}`. -/
theorem formPieceProj_of_isFormPiece {k i j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsFormPiece k i w) : formPieceProj k j w = if j = i then w else 0 := by
  obtain ⟨hik, p, hp, rfl⟩ := hw
  have h := formPieceProj_of_eq_sum (k := k) (L := {i}) (q := fun _ => p)
    (fun l hl => by rw [mem_singleton.1 hl]; exact ⟨hik, hp⟩) j
  rw [sum_singleton] at h
  rw [h]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- `π^{k,j} π^{k,l} = δ_{jl} π^{k,l}`. -/
theorem formPieceProj_formPieceProj (k j l : ℕ) (w : Finset (Fin m) → S) :
    formPieceProj k j (formPieceProj k l w) = if j = l then formPieceProj k l w else 0 := by
  by_cases hl : l ≤ min k (m - k)
  · exact formPieceProj_of_isFormPiece (isFormPiece_formPieceProj k l w hl)
  · have h0 : formPieceProj k l w = 0 := by simp only [formPieceProj, hl, ↓reduceIte]
    rw [h0, formPieceProj_zero]
    simp

/-- `π^{k+r,j} ((dx)^r v) = (dx)^r π^{k,j} v` for a `k`-form `v`. -/
theorem formPieceProj_dxWedge_iterate {k : ℕ} {v : Finset (Fin m) → S} (hv : IsHomogeneousForm k v)
    (r j : ℕ) : formPieceProj (k + r) j (dxWedge^[r] v) = dxWedge^[r] (formPieceProj k j v) := by
  obtain ⟨q, hq, rfl⟩ := exists_isPieceSum_range hv
  have hsum : dxWedge^[r] (∑ l ∈ range (min k (m - k) + 1), dxWedge^[k - l] (q l)) =
      ∑ l ∈ range (min k (m - k) + 1), dxWedge^[k + r - l] (q l) := by
    rw [dxWedge_iterate_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [← Function.iterate_add_apply, show r + (k - l) = k + r - l by
      have := (hq l hl).1; omega]
  rw [hsum, formPieceProj_of_eq_sum (fun l hl => ⟨by have := (hq l hl).1; omega, (hq l hl).2⟩),
    formPieceProj_of_eq_sum hq]
  split_ifs with hj
  · rw [← Function.iterate_add_apply, show r + (k - j) = k + r - j by
      have := (hq j hj).1; omega]
  · rw [dxWedge_iterate_zero]

theorem IsFormPiece.zsmul {k j : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w) (n : ℤ) :
    IsFormPiece k j (n • w) := by
  rw [← isPieceSum_singleton_iff] at hw ⊢
  exact hw.zsmul n

theorem IsFormPiece.isHomogeneousForm {k j : ℕ} {w : Finset (Fin m) → S} (hw : IsFormPiece k j w) :
    IsHomogeneousForm k w := by
  rw [← isPieceSum_singleton_iff] at hw
  exact hw.isHomogeneousForm

/-! ### Surjectivity of `∂_x` and Lemma 4.3 -/

variable (D : Fin m → S →ₗ[EuclideanCliffordAlgebra m] S)

theorem formDirac_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin m) → S) :
    formDirac D (∑ i ∈ s, f i) = ∑ i ∈ s, formDirac D (f i) := by
  funext A
  simp only [formDirac, Finset.sum_apply, euclideanDirac_sum]

/-- **`∂_x` is onto the `k`-forms** when it is onto the coefficients. -/
theorem exists_formDirac_eq (hsurj : Function.Surjective (euclideanDirac D)) {k : ℕ}
    {v : Finset (Fin m) → S} (hv : IsHomogeneousForm k v) :
    ∃ τ, IsHomogeneousForm k τ ∧ formDirac D τ = v := by
  classical
  refine ⟨fun A => if A.card = k then Classical.choose (hsurj (v A)) else 0,
    fun A hA => by simp only [hA, ↓reduceIte], ?_⟩
  funext A
  by_cases hA : A.card = k
  · simp only [formDirac, hA, ↓reduceIte]
    exact Classical.choose_spec (hsurj (v A))
  · simp only [formDirac, hA, ↓reduceIte, euclideanDirac_zero]
    exact (hv A hA).symm

theorem formDerivComp_add {k j : ℕ} {v v' : Finset (Fin m) → S} (hv : IsHomogeneousForm k v)
    (hv' : IsHomogeneousForm k v') :
    formDerivComp D k j (v + v') = formDerivComp D k j v + formDerivComp D k j v' := by
  rw [formDerivComp, formDeriv_add, formPieceProj_add (isHomogeneousForm_formDeriv D hv)
    (isHomogeneousForm_formDeriv D hv')]
  rfl

/-- The first step of Lemma 4.3: every `w ∈ ℰ^{j+1,j}` is `d^{(j)} τ` for a
`j`-form `τ`: with `dx ∧ ∂_x τ' = w` and `τ'_i` the pieces of `τ'`, `τ = ∑_i κ_i τ'_i` with the
coefficients `κ_i` of Theorem 2.7. -/
theorem exists_formDerivComp_self_eq (hsurj : Function.Surjective (euclideanDirac D)) {j : ℕ}
    {w : Finset (Fin m) → S} (hw : IsFormPiece (j + 1) j w) :
    ∃ τ, IsHomogeneousForm j τ ∧ formDerivComp D j j τ = w := by
  have hw' := hw
  obtain ⟨-, b, hb, hwb⟩ := hw
  rw [show j + 1 - j = 1 by omega, Function.iterate_one] at hwb
  obtain ⟨τ', hτ', hDτ'⟩ := exists_formDirac_eq D hsurj hb.1
  have hπ : ∀ i ∈ range (min j (m - j) + 1), IsFormPiece j i (formPieceProj j i τ') :=
    fun i hi => isFormPiece_formPieceProj j i τ' (by have := mem_range.1 hi; omega)
  have hπh : ∀ i, IsHomogeneousForm j (formPieceProj j i τ') := fun i =>
      isHomogeneousForm_formPieceProj j i τ'
  refine ⟨∑ i ∈ range (min j (m - j) + 1), dxWedgeFormDiracCoeff m i j j • formPieceProj j i τ',
    isHomogeneousForm_sum _ fun i _ => isHomogeneousForm_zsmul _ (hπh i), ?_⟩
  have hdh : ∀ i, IsHomogeneousForm (j + 1) (formDeriv D (formPieceProj j i τ')) := fun i =>
    isHomogeneousForm_formDeriv D (hπh i)
  -- `d^{(j)} τ = ∑ κ_i d^{(j)} τ'_i`
  have h1 : formDerivComp D j j
      (∑ i ∈ range (min j (m - j) + 1), dxWedgeFormDiracCoeff m i j j • formPieceProj j i τ') =
      ∑ i ∈ range (min j (m - j) + 1),
        dxWedgeFormDiracCoeff m i j j • formDerivComp D j j (formPieceProj j i τ') := by
    rw [formDerivComp, formDeriv_sum, formPieceProj_sum _ fun i _ =>
      isHomogeneousForm_formDeriv D (isHomogeneousForm_zsmul _ (hπh i))]
    refine sum_congr rfl fun i _ => ?_
    rw [formDeriv_zsmul, formPieceProj_zsmul _ (hdh i)]
    rfl
  -- `w = π^{j+1,j} (dx ∧ ∂_x τ')`
  have h2 : w = formPieceProj (j + 1) j
      (∑ i ∈ range (min j (m - j) + 1), dxWedge (formDirac D (formPieceProj j i τ'))) := by
    rw [← dxWedge_sum, ← formDirac_sum, sum_formPieceProj hτ', hDτ', ← hwb,
      formPieceProj_of_isFormPiece hw']
    simp
  rw [h1, h2]
  have hcomp : ∀ i l, IsHomogeneousForm (j + 1) (formDerivComp D j l (formPieceProj j i τ')) :=
    fun i l => isHomogeneousForm_formPieceProj _ _ _
  rw [formPieceProj_sum _ fun i hi => by
    rw [dxWedge_formDirac_eq_sum D (hπ i hi)]
    exact isHomogeneousForm_sum _ fun l _ => isHomogeneousForm_zsmul _ (hcomp i l)]
  refine sum_congr rfl fun i hi => ?_
  rw [dxWedge_formDirac_eq_sum D (hπ i hi),
    formPieceProj_sum _ fun l _ => isHomogeneousForm_zsmul _ (hcomp i l)]
  simp only [formDerivComp]
  simp only [formPieceProj_zsmul _ (isHomogeneousForm_formPieceProj _ _ _),
    formPieceProj_formPieceProj, smul_ite, smul_zero]
  rw [sum_ite_eq]
  split_ifs with hj
  · rfl
  · have h0 : formPieceProj (j + 1) j (formDeriv D (formPieceProj j i τ')) = 0 :=
      formDerivComp_eq_zero D (hπ i hi) hj
    rw [h0, smul_zero]

/-- **Lemma 4.3 for `k = j`** ([DSS92, IV.4, Lemma 4.3, p. 378]): `d^{(j)} : ℰ^{j,j} → ℰ^{j+1,j}` is
onto for `2j + 1 ≤ m`. -/
theorem exists_isFormPiece_formDerivComp_self_eq (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (hsurj : Function.Surjective (euclideanDirac D)) :
    ∀ {j : ℕ}, 2 * j + 1 ≤ m → ∀ {w : Finset (Fin m) → S}, IsFormPiece (j + 1) j w →
      ∃ p, IsFormPiece j j p ∧ formDerivComp D j j p = w
  | 0, hjm, w, hw => by
    obtain ⟨τ, hτ, hτw⟩ := exists_formDerivComp_self_eq D hsurj hw
    exact ⟨τ, ⟨le_rfl, τ, ⟨hτ, diracContract_of_isHomogeneousForm_zero hτ⟩, rfl⟩, hτw⟩
  | j + 1, hjm, w, hw => by
    obtain ⟨τ, hτ, hτw⟩ := exists_formDerivComp_self_eq D hsurj hw
    -- remove the piece `τ_j` by `d v`, `v ∈ ℰ^{j,j}`
    obtain ⟨v, hv, hvτ⟩ := exists_isFormPiece_formDerivComp_self_eq hD hsurj (j := j) (by omega)
      (isFormPiece_formPieceProj (j + 1) j τ (by omega))
    have hdv : IsHomogeneousForm (j + 1) (formDeriv D v) :=
      isHomogeneousForm_formDeriv D hv.isHomogeneousForm
    set σ := τ - formDeriv D v with hσ
    have hσh : IsHomogeneousForm (j + 1) σ := isHomogeneousForm_sub hτ hdv
    refine ⟨formPieceProj (j + 1) (j + 1) σ,
      isFormPiece_formPieceProj _ _ _ (by omega), ?_⟩
    -- `d^{(j+1)} σ = w`
    have h1 : formDerivComp D (j + 1) (j + 1) σ = w := by
      rw [formDerivComp, hσ, sub_eq_add_neg, formDeriv_add, ← neg_one_zsmul, formDeriv_zsmul,
        formDeriv_formDeriv D hD, smul_zero, add_zero]
      exact hτw
    -- `π^{j+1,j} σ = 0`
    have h2 : formPieceProj (j + 1) j σ = 0 := by
      rw [hσ, formPieceProj_sub hτ hdv]
      exact sub_eq_zero.2 hvτ.symm
    have h3 : formDerivComp D (j + 1) (j + 1) σ =
        formDerivComp D (j + 1) (j + 1) (formPieceProj (j + 1) (j + 1) σ) := by
      conv_lhs => rw [← sum_formPieceProj hσh]
      rw [formDerivComp, formDeriv_sum,
        formPieceProj_sum _ fun i _ => isHomogeneousForm_formDeriv D
            (isHomogeneousForm_formPieceProj _ _ _),
        sum_eq_single (j + 1)]
      · rfl
      · intro i hi hij
        rcases eq_or_ne i j with rfl | hij'
        · rw [h2, formDeriv_zero, formPieceProj_zero]
        · have hi' := mem_range.1 hi
          exact formDerivComp_eq_zero D (k := j + 1) (j := i) (l := j + 1)
            (w := formPieceProj (j + 1) i σ) (isFormPiece_formPieceProj _ _ _ (by omega))
            (by simp only [mem_Icc, not_and_or]; omega)
      · exact fun h => absurd (mem_range.2 (by omega)) h
    rw [← h3, h1]

/-- **Lemma 4.3** ([DSS92, IV.4, Lemma 4.3, p. 378]): `d^{(j)} : ℰ^{k,j} → ℰ^{k+1,j}` is onto for
`j ≤ k`, `k + j + 1 ≤ m`. -/
theorem exists_isFormPiece_formDerivComp_eq (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (hsurj : Function.Surjective (euclideanDirac D)) {k j : ℕ} (hjk : j ≤ k)
    (hkm : k + j + 1 ≤ m) {w : Finset (Fin m) → S} (hw : IsFormPiece (k + 1) j w) :
    ∃ p, IsFormPiece k j p ∧ formDerivComp D k j p = w := by
  obtain ⟨-, b, hb, rfl⟩ := hw
  obtain ⟨r, rfl⟩ : ∃ r, k = j + r := ⟨k - j, by omega⟩
  obtain ⟨p, hp, hpw⟩ := exists_isFormPiece_formDerivComp_self_eq D hD hsurj (j := j) (by omega)
    (w := dxWedge b) ⟨by omega, b, hb, by rw [show j + 1 - j = 1 by omega, Function.iterate_one]⟩
  obtain ⟨-, p', hp', rfl⟩ := hp
  refine ⟨((-1 : ℤ) ^ r) • dxWedge^[r] (dxWedge^[j - j] p'),
    ⟨by omega, ((-1 : ℤ) ^ r) • p', hp'.zsmul _, by
      rw [dxWedge_iterate_zsmul, ← Function.iterate_add_apply, Nat.sub_self,
        show j + r - j = r + 0 by omega]⟩, ?_⟩
  rw [formDerivComp, formDeriv_zsmul, formDeriv_dxWedge_iterate, smul_smul, ← mul_pow,
    show ((-1 : ℤ) * -1) = 1 by norm_num, one_pow, one_smul,
    show j + r + 1 = (j + 1) + r by omega,
    formPieceProj_dxWedge_iterate (isHomogeneousForm_formDeriv D
      (hp'.isHomogeneousForm_dxWedge_iterate le_rfl)) r j]
  rw [formDerivComp] at hpw
  rw [hpw, ← Function.iterate_succ_apply, show j + 1 + r - j = r.succ by omega]

/-! ### Theorem 4.2 -/

theorem mem_primePieces_self {b : Bool} {K : ℕ} (hK : 2 * K < m ∨ (2 * K = m ∧ b = false)) :
    K ∈ primePieces m b K := by
  rw [primePieces]
  split_ifs
  exact mem_filter.2 ⟨mem_range.2 (by omega), by rw [Nat.sub_self]; decide⟩

/-- **The pieces of `ℰ^{K″}` have one parity**: `i` and `i + 1` are never both among them. -/
theorem not_succ_mem_doublePrimePieces {b : Bool} {K i : ℕ} (hi : i ∈ doublePrimePieces m b K)
    (hi1 : i + 1 ∈ doublePrimePieces m b K) : False := by
  simp only [doublePrimePieces, mem_sdiff, mem_range, primePieces] at hi hi1
  split_ifs at hi hi1 with h <;> simp only [mem_filter, mem_range, not_and] at hi hi1
  · have h1 := hi.2 (by omega)
    rw [show K - i = (K - (i + 1)) + 1 by omega, Nat.even_add_one] at h1
    exact h1 (hi1.2 (by omega))
  · have h1 := hi.2 (by omega)
    rw [show m - K - i = (m - K - (i + 1)) + 1 by omega, Nat.odd_add_one] at h1
    exact h1 (hi1.2 (by omega))

/-- `π″ w ∈ ℰ^{K″}`. -/
theorem isPieceSum_formDoublePrimeProj (b : Bool) (K : ℕ) (w : Finset (Fin m) → S) :
    IsPieceSum K (doublePrimePieces m b K) (formDoublePrimeProj b K w) := by
  refine ⟨pieceFamily K w, fun l hl => (pieceFamily_spec K w).1 l (mem_sdiff.1 hl).1, ?_⟩
  rw [formDoublePrimeProj]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ min K (m - K) := by have := mem_range.1 (mem_sdiff.1 hl).1; omega
  simp only [formPieceProj, hl', ↓reduceIte]

theorem formDoublePrimeProj_sub (b : Bool) {K : ℕ} {v v' : Finset (Fin m) → S}
    (hv : IsHomogeneousForm K v) (hv' : IsHomogeneousForm K v') :
    formDoublePrimeProj b K (v - v') = formDoublePrimeProj b K v - formDoublePrimeProj b K v' := by
  simp only [formDoublePrimeProj, formPieceProj_sub hv hv', sum_sub_distrib]

theorem formDeriv_sub (v v' : Finset (Fin m) → S) :
    formDeriv D (v - v') = formDeriv D v - formDeriv D v' := by
  rw [sub_eq_add_neg, ← neg_one_zsmul, formDeriv_add, formDeriv_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg]

/-- **Theorem 4.2** ([DSS92, IV.4, Theorem 4.2, p. 378]): when `∂_x` is onto the coefficients,
`d″ : ℰ^k → ℰ^{(k+1)″}` is onto; for the forms `M̃` the middle degree `2(k + 1) = m` is excluded. -/
theorem exists_formDerivDoublePrime_eq (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (hsurj : Function.Surjective (euclideanDirac D)) {b : Bool} {k : ℕ}
    (hmid : b = false ∨ 2 * (k + 1) ≠ m) {w : Finset (Fin m) → S}
    (hw : IsPieceSum (k + 1) (doublePrimePieces m b (k + 1)) w) :
    ∃ τ, IsHomogeneousForm k τ ∧ formDerivDoublePrime D b k τ = w := by
  by_cases hkm : k + 1 ≤ m
  swap
  · refine ⟨0, fun _ _ => rfl, ?_⟩
    rw [isHomogeneousForm_eq_zero_of_lt (by omega) hw.isHomogeneousForm, formDerivDoublePrime,
      formDeriv_zero, formDoublePrimeProj]
    exact sum_eq_zero fun i _ => formPieceProj_zero _ _
  obtain ⟨q, hq, rfl⟩ := hw
  have hLk : ∀ i ∈ doublePrimePieces m b (k + 1), i ≤ k ∧ k + i + 1 ≤ m := by
    intro i hi
    have hr := mem_range.1 (mem_sdiff.1 hi).1
    refine ⟨?_, by omega⟩
    by_contra hik
    obtain rfl : i = k + 1 := by omega
    apply (mem_sdiff.1 hi).2
    exact mem_primePieces_self (hmid.elim
      (fun h => (Nat.lt_or_ge _ m).imp id fun _ => ⟨by omega, h⟩) fun _ => Or.inl (by omega))
  have hex : ∀ i ∈ doublePrimePieces m b (k + 1), ∃ p, IsFormPiece k i p ∧
      formDerivComp D k i p = dxWedge^[k + 1 - i] (q i) := fun i hi =>
    exists_isFormPiece_formDerivComp_eq D hD hsurj (hLk i hi).1 (hLk i hi).2
      ⟨(hq i hi).1, q i, (hq i hi).2, rfl⟩
  choose! P hP hPd using hex
  refine ⟨∑ i ∈ doublePrimePieces m b (k + 1), P i,
    isHomogeneousForm_sum _ fun i hi => (hP i hi).isHomogeneousForm, ?_⟩
  rw [formDerivDoublePrime, formDoublePrimeProj, formDeriv_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [formPieceProj_sum _ fun i hi => isHomogeneousForm_formDeriv D (hP i hi).isHomogeneousForm,
    sum_eq_single l]
  · exact hPd l hl
  · intro i hi hil
    have hnot : l ∉ Icc (i - 1) (i + 1) := by
      intro hc
      rw [mem_Icc] at hc
      rcases (by omega : l + 1 = i ∨ l = i + 1) with h | h
      · exact not_succ_mem_doublePrimePieces hl (by rw [h]; exact hi)
      · exact not_succ_mem_doublePrimePieces hi (by rw [← h]; exact hl)
    exact formDerivComp_eq_zero D (hP i hi) hnot
  · exact fun h => absurd hl h

/-! ### Lemma 4.1 and Theorem 4.4 -/

section Subcomplex

variable {X : Type*} [AddCommGroup X] (d : X →+ X) (A B : ℕ → X → Prop)

/-- **Lemma 4.1, onto** ([DSS92, IV.4, Lemma 4.1, p. 377]): for a complex `(A_j, d)` and a
subcomplex `B_j` such that every `ω ∈ A_j` with `d ω ∈ B_{j+1}` is `ω − d τ ∈ B_j` for some
`τ ∈ A_{j−1}`, every cycle of `A_{j+1}` is homologous to a cycle of `B_{j+1}`. -/
theorem subcomplex_cycle (hB0 : ∀ j, B j 0)
    (hcond : ∀ j ω, A (j + 1) ω → B (j + 2) (d ω) → ∃ τ, A j τ ∧ B (j + 1) (ω - d τ))
    {j : ℕ} {ω : X} (hω : A (j + 1) ω) (hdω : d ω = 0) : ∃ τ, A j τ ∧ B (j + 1) (ω - d τ) :=
  hcond j ω hω (by rw [hdω]; exact hB0 _)

/-- **Lemma 4.1, one-to-one** ([DSS92, IV.4, Lemma 4.1, p. 377]): under the same hypothesis, an
element of `B_j` that is the boundary of an element of `A_{j−1}` is the boundary of an element of
`B_{j−1}`. -/
theorem subcomplex_boundary (hdd : ∀ x, d (d x) = 0)
    (hcond0 : ∀ ω, A 0 ω → B 1 (d ω) → B 0 ω)
    (hcond : ∀ j ω, A (j + 1) ω → B (j + 2) (d ω) → ∃ τ, A j τ ∧ B (j + 1) (ω - d τ)) :
    ∀ {j : ℕ} {β τ : X}, B (j + 1) β → A j τ → d τ = β → ∃ μ, B j μ ∧ d μ = β
  | 0, β, τ, hβ, hτ, hdτ => ⟨τ, hcond0 τ hτ (by rw [hdτ]; exact hβ), hdτ⟩
  | j + 1, β, τ, hβ, hτ, hdτ => by
    obtain ⟨v, -, hv⟩ := hcond j τ hτ (by rw [hdτ]; exact hβ)
    exact ⟨τ - d v, hv, by rw [map_sub, hdd, sub_zero, hdτ]⟩

end Subcomplex

/-- The de Rham differential as an additive map. -/
def formDerivAddHom : (Finset (Fin m) → S) →+ (Finset (Fin m) → S) where
  toFun := formDeriv D
  map_zero' := formDeriv_zero D
  map_add' := formDeriv_add D

theorem isMonogenicForm_zero (b : Bool) (k : ℕ) :
    IsMonogenicForm D b k (0 : Finset (Fin m) → S) := by
  refine ⟨isPieceSum_zero fun l hl => ?_, ?_⟩
  · have := mem_range.1 (primePieces_subset b k hl); omega
  · rw [formDerivDoublePrime, formDeriv_zero, formDoublePrimeProj]
    exact sum_eq_zero fun i _ => formPieceProj_zero _ _

/-- A `0`-form with `d ω ∈ M^1` is in `M^0`: the hypothesis of Lemma 4.1 in degree `0`. -/
theorem isMonogenicForm_of_formDeriv_zero (hm : 1 ≤ m) {b : Bool} {ω : Finset (Fin m) → S}
    (hω : IsHomogeneousForm 0 ω) (hdω : IsMonogenicForm D b 1 (formDeriv D ω)) :
    IsMonogenicForm D b 0 ω := by
  refine ⟨?_, ?_⟩
  · rw [primePieces_zero hm, isPieceSum_singleton_iff]
    exact ⟨le_rfl, ω, ⟨hω, diracContract_of_isHomogeneousForm_zero hω⟩, rfl⟩
  · rw [formDerivDoublePrime, formDoublePrimeProj_eq_zero_iff b (isHomogeneousForm_formDeriv D hω)]
    exact hdω.1

/-- **The hypothesis of Lemma 4.1 for the monogenic forms** ([DSS92, IV.4, proof of Theorem 4.4,
p. 379]): a `(k + 1)`-form `ω` with `d ω ∈ M^{k+2}` is `ω − d τ ∈ M^{k+1}` for a `k`-form `τ`, by
Theorem 4.2 applied to `π″ ω`. -/
theorem isMonogenicForm_sub_formDeriv (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (hsurj : Function.Surjective (euclideanDirac D)) {b : Bool} {k : ℕ}
    (hmid : b = false ∨ 2 * (k + 1) ≠ m) {ω : Finset (Fin m) → S} (hω : IsHomogeneousForm (k + 1) ω)
    (hdω : IsMonogenicForm D b (k + 2) (formDeriv D ω)) :
    ∃ τ, IsHomogeneousForm k τ ∧ IsMonogenicForm D b (k + 1) (ω - formDeriv D τ) := by
  obtain ⟨τ, hτ, hτω⟩ := exists_formDerivDoublePrime_eq D hD hsurj hmid
    (isPieceSum_formDoublePrimeProj b (k + 1) ω)
  have hdτ : IsHomogeneousForm (k + 1) (formDeriv D τ) := isHomogeneousForm_formDeriv D hτ
  have hsub : IsHomogeneousForm (k + 1) (ω - formDeriv D τ) := isHomogeneousForm_sub hω hdτ
  refine ⟨τ, hτ, ?_, ?_⟩
  · rw [← formDoublePrimeProj_eq_zero_iff b hsub, formDoublePrimeProj_sub b hω hdτ]
    exact sub_eq_zero.2 hτω.symm
  · rw [formDerivDoublePrime, formDeriv_sub, formDeriv_formDeriv D hD, sub_zero,
      formDoublePrimeProj_eq_zero_iff b (isHomogeneousForm_formDeriv D hω)]
    exact hdω.1

/-- **Theorem 4.4, onto** ([DSS92, IV.4, Theorem 4.4, p. 379]): when `∂_x` is onto the
coefficients, every closed `(k + 1)`-form is a monogenic one plus an exact one (for the forms
`M`, or for `M̃` when `2(k + 1) ≠ m`). -/
theorem exists_isMonogenicForm_sub_formDeriv_of_closed (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (hsurj : Function.Surjective (euclideanDirac D)) {b : Bool} {k : ℕ}
    (hmid : b = false ∨ 2 * (k + 1) ≠ m) {ω : Finset (Fin m) → S} (hω : IsHomogeneousForm (k + 1) ω)
    (hdω : formDeriv D ω = 0) :
    ∃ τ, IsHomogeneousForm k τ ∧ IsMonogenicForm D b (k + 1) (ω - formDeriv D τ) :=
  isMonogenicForm_sub_formDeriv D hD hsurj hmid hω (by rw [hdω]; exact isMonogenicForm_zero D b _)

/-- **Theorem 4.4, one-to-one** ([DSS92, IV.4, Theorem 4.4, p. 379]): when `∂_x` is onto the
coefficients, a monogenic `(k + 1)`-form that is `d` of a `k`-form is `d` of a monogenic `k`-form
(for the forms `M`, or for `M̃` when `m` is odd). With
`exists_isMonogenicForm_sub_formDeriv_of_closed` this is the isomorphism of the homology of the
complex of monogenic forms with that of the de Rham complex, through the inclusion. -/
theorem exists_isMonogenicForm_formDeriv_eq (hm : 1 ≤ m) (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (hsurj : Function.Surjective (euclideanDirac D)) {b : Bool}
    (hmid : ∀ j, b = false ∨ 2 * (j + 1) ≠ m) {k : ℕ} {β τ : Finset (Fin m) → S}
    (hβ : IsMonogenicForm D b (k + 1) β) (hτ : IsHomogeneousForm k τ) (hdτ : formDeriv D τ = β) :
    ∃ μ, IsMonogenicForm D b k μ ∧ formDeriv D μ = β :=
  subcomplex_boundary (formDerivAddHom D) IsHomogeneousForm (IsMonogenicForm D b)
    (formDeriv_formDeriv D hD) (fun _ hω hdω => isMonogenicForm_of_formDeriv_zero D hm hω hdω)
    (fun j _ hω hdω => isMonogenicForm_sub_formDeriv D hD hsurj (hmid j) hω hdω) hβ hτ hdτ

end CliffordAnalysis

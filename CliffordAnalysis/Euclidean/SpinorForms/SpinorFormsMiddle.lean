/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsSurjective

/-!
# Theorems 4.2 and 4.4 in the middle degree of the forms `M̃`

[DSS92, IV.4, proof of Theorem 4.2, p. 379; Theorem 4.4, p. 379]: for `m = 2(k + 1)` and the forms
`M̃`, the space `ℰ^{(k+1)″}` contains the top piece `ℰ^{k+1,k+1}`, not reached by the horizontal
maps of Lemma 4.3. The source shows in addition that `d^{(k+1)} : ℰ^{k,k} → ℰ^{k+1,k+1}` is onto,
through the surjectivity of `∂_x^{(k)} : ℰ^{k+1,k} → ℰ^{k+1,k+1}`. With it Theorem 4.2, and so
Theorem 4.4, hold for both choices of the middle splitting.

* `formDiracComp_top_eq_zero` — for `2(k + 1) = m`, `∂_x^{(k+1)}` vanishes on `ℰ^{k+1,k+1}`: the
  `(k + 2)`-forms have no pieces above `k`, so `∂_x p = ∂_x ⌟ d p` has none above `k` either.
* `exists_isFormPiece_formDerivComp_succ_eq` — for `2(k + 1) = m`,
  `d^{(k+1)} : ℰ^{k,k} → ℰ^{k+1,k+1}` is onto: for `w ∈ ℰ^{k+1,k+1}` and `∂_x τ = −2w`, only the
  piece `dx ∧ p₀ ∈ ℰ^{k+1,k}` of `τ` contributes to `∂_x^{(k+1)} τ`, and
  `∂_x^{(k+1)} (dx ∧ p₀) = −2 d^{(k+1)} p₀` by Theorem 2.7.
* `exists_formDerivDoublePrime_eq_of_subset` — `d″` reaches every sum of pieces of `ℰ^{(k+1)″}`
  below the top.
* `isPieceSum_of_formPieceProj_eq_zero` — a sum of pieces with vanishing components off `L'` is a
  sum of pieces over `L'`.
* `exists_formDerivDoublePrime_eq_all` — **Theorem 4.2** for both middle splittings.
* `isMonogenicForm_sub_formDeriv_all`, `exists_isMonogenicForm_sub_formDeriv_of_closed_all`,
  `exists_isMonogenicForm_formDeriv_eq_all` — **Theorem 4.4** for both `M` and `M̃`.

## Deviations from the source

The source obtains the surjectivity of `∂_x^{(k)}` from that of `∂_x` and `∂_x = ∂_x ⌟ d + d ∂_x ⌟`;
here the piece `ℰ^{k+1,k}` of a preimage under `∂_x` is used directly, and the factor `−2` of
Theorem 2.7 is absorbed by solving `∂_x τ = −2 w`. The surjectivity of the Dirac operator on the
coefficients is a hypothesis, as in `SpinorFormsSurjective.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

/-- A sum of pieces over `L` whose components off `L' ⊆ L` vanish is a sum of pieces over `L'`. -/
theorem isPieceSum_of_formPieceProj_eq_zero {K : ℕ} {L L' : Finset ℕ}
    {v : Finset (Fin m) → S} (hv : IsPieceSum K L v) (hL' : L' ⊆ L)
    (h0 : ∀ l ∈ L, l ∉ L' → formPieceProj K l v = 0) : IsPieceSum K L' v := by
  obtain ⟨q, hq, rfl⟩ := hv
  refine isPieceSum_of_sum (fun l hl => (hq l hl).2) (fun l hl => (hq l (hL' hl)).1)
    fun l hl hl' => ?_
  have := h0 l hl hl'
  rw [formPieceProj_of_eq_sum hq] at this
  simpa [hl] using this

variable (D : Fin m → S →ₗ[EuclideanCliffordAlgebra m] S)

/-- For `2(k + 1) = m`, `∂_x^{(k+1)}` vanishes on `ℰ^{k+1,k+1}`. -/
theorem formDiracComp_top_eq_zero {k : ℕ} (hkm : 2 * (k + 1) = m) {w : Finset (Fin m) → S}
    (hw : IsFormPiece (k + 1) (k + 1) w) : formDiracComp D (k + 1) (k + 1) w = 0 := by
  obtain ⟨-, p, hp, rfl⟩ := hw
  rw [Nat.sub_self, Function.iterate_zero, id_eq, formDiracComp]
  have h := formDirac_eq_formDeriv_diracContract_add D p
  rw [hp.2, formDeriv_zero, zero_add] at h
  obtain ⟨q, hq, hdq⟩ := exists_isPieceSum_range (isHomogeneousForm_formDeriv D hp.1)
  have hR : min (k + 1 + 1) (m - (k + 1 + 1)) + 1 = k + 1 := by omega
  rw [hR] at hq hdq
  have hsum : formDirac D p = ∑ l ∈ range (k + 1), dxWedge^[k + 1 - l]
      (((((k + 1 : ℕ) : ℤ) + 1 - (l : ℤ)) * ((l : ℤ) + ((k + 1 : ℕ) : ℤ) - (m : ℤ))) • q l) := by
    rw [h, hdq, diracContract_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [diracContract_dxWedge_iterate_primitive (hq l hl).2 (hq l hl).1, dxWedge_iterate_zsmul]
  rw [hsum, formPieceProj_of_eq_sum (fun l hl => ⟨by have := mem_range.1 hl; omega,
    (hq l hl).2.zsmul _⟩)]
  simp

/-- **For `2(k + 1) = m`, `d^{(k+1)} : ℰ^{k,k} → ℰ^{k+1,k+1}` is onto** ([DSS92, IV.4, proof of
Theorem 4.2, p. 379]), when `∂_x` is onto the coefficients. -/
theorem exists_isFormPiece_formDerivComp_succ_eq (hsurj : Function.Surjective (euclideanDirac D))
    {k : ℕ} (hkm : 2 * (k + 1) = m) {w : Finset (Fin m) → S}
    (hw : IsFormPiece (k + 1) (k + 1) w) :
    ∃ p, IsFormPiece k k p ∧ formDerivComp D k (k + 1) p = w := by
  obtain ⟨τ, hτ, hτw⟩ := exists_formDirac_eq D hsurj (hw.zsmul (-2)).isHomogeneousForm
  have hπ : ∀ i ∈ range (min (k + 1) (m - (k + 1)) + 1),
      IsFormPiece (k + 1) i (formPieceProj (k + 1) i τ) := fun i hi =>
    isFormPiece_formPieceProj _ _ _ (by have := mem_range.1 hi; omega)
  have h1 : (-2 : ℤ) • w = formPieceProj (k + 1) (k + 1) (formDirac D τ) := by
    rw [hτw, formPieceProj_of_isFormPiece (hw.zsmul _)]
    simp
  rw [← sum_formPieceProj hτ, formDirac_sum, formPieceProj_sum _ fun i _ =>
    isHomogeneousForm_formDirac D (isHomogeneousForm_formPieceProj _ _ _), sum_eq_single k] at h1
  · obtain ⟨-, p0, hp0, hπk⟩ := hπ k (mem_range.2 (by omega))
    rw [show k + 1 - k = 1 by omega, Function.iterate_one] at hπk
    refine ⟨p0, ⟨le_rfl, p0, hp0, by rw [Nat.sub_self, Function.iterate_zero, id_eq]⟩, ?_⟩
    have hd0 : IsHomogeneousForm (k + 1) (formDeriv D p0) := isHomogeneousForm_formDeriv D hp0.1
    have hx0 : IsHomogeneousForm (k + 1) (dxWedge (formDirac D p0)) :=
      isHomogeneousForm_dxWedge (isHomogeneousForm_formDirac D hp0.1)
    rw [hπk, formDirac_dxWedge, formPieceProj_add (fun A hA => by
        rw [Pi.smul_apply, hd0 A hA, smul_zero])
      (fun A hA => by rw [Pi.smul_apply, hx0 A hA, smul_zero]),
      formPieceProj_zsmul _ hd0, formPieceProj_zsmul _ hx0] at h1
    have hz : formPieceProj (k + 1) (k + 1) (dxWedge (formDirac D p0)) = 0 := by
      have := formPieceProj_dxWedge_iterate (isHomogeneousForm_formDirac D hp0.1) 1 (k + 1)
      rw [Function.iterate_one] at this
      rw [this]
      simp only [formPieceProj, show ¬(k + 1 ≤ min k (m - k)) by omega, ↓reduceIte, dxWedge_zero]
    rw [hz, smul_zero, add_zero] at h1
    have h2 : (-2 : ℤ) • (formDerivComp D k (k + 1) p0 - w) = 0 := by
      rw [smul_sub, formDerivComp, h1, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_zsmul_fun_eq_zero m (by norm_num) h2)
  · intro i hi hik
    rcases Nat.lt_or_ge i k with h | h
    · exact formDiracComp_eq_zero D (hπ i hi) (by simp only [mem_Icc, not_and_or]; omega)
    · obtain rfl : i = k + 1 := by have := mem_range.1 hi; omega
      exact formDiracComp_top_eq_zero D hkm (hπ _ hi)
  · exact fun h => absurd (mem_range.2 (by omega)) h

/-- `d″` reaches every sum of pieces of `ℰ^{(k+1)″}` with indices `≤ k`, when `∂_x` is onto the
coefficients (the construction of Theorem 4.2). -/
theorem exists_formDerivDoublePrime_eq_of_subset (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (hsurj : Function.Surjective (euclideanDirac D)) {b : Bool} {k : ℕ} {L : Finset ℕ}
    (hL : L ⊆ doublePrimePieces m b (k + 1)) (hLk : ∀ i ∈ L, i ≤ k) {w : Finset (Fin m) → S}
    (hw : IsPieceSum (k + 1) L w) :
    ∃ τ, IsHomogeneousForm k τ ∧ formDerivDoublePrime D b k τ = w := by
  by_cases hkm : k + 1 ≤ m
  swap
  · refine ⟨0, fun _ _ => rfl, ?_⟩
    rw [isHomogeneousForm_eq_zero_of_lt (by omega) hw.isHomogeneousForm, formDerivDoublePrime,
      formDeriv_zero, formDoublePrimeProj]
    exact sum_eq_zero fun i _ => formPieceProj_zero _ _
  obtain ⟨q, hq, rfl⟩ := hw
  have hex : ∀ i ∈ L, ∃ p, IsFormPiece k i p ∧
      formDerivComp D k i p = dxWedge^[k + 1 - i] (q i) := fun i hi =>
    exists_isFormPiece_formDerivComp_eq D hD hsurj (hLk i hi)
      (by have := mem_range.1 (mem_sdiff.1 (hL hi)).1; omega)
      ⟨(hq i hi).1, q i, (hq i hi).2, rfl⟩
  choose! P hP hPd using hex
  refine ⟨∑ i ∈ L, P i, isHomogeneousForm_sum _ fun i hi => (hP i hi).isHomogeneousForm, ?_⟩
  have hterm : ∀ l ∈ doublePrimePieces m b (k + 1),
      formPieceProj (k + 1) l (formDeriv D (∑ i ∈ L, P i)) =
        if l ∈ L then dxWedge^[k + 1 - l] (q l) else 0 := by
    intro l hl
    rw [formDeriv_sum,
      formPieceProj_sum _ fun i hi => isHomogeneousForm_formDeriv D (hP i hi).isHomogeneousForm]
    have hz : ∀ i ∈ L, i ≠ l → formPieceProj (k + 1) l (formDeriv D (P i)) = 0 := by
      intro i hi hil
      have hnot : l ∉ Icc (i - 1) (i + 1) := by
        intro hc
        rw [mem_Icc] at hc
        rcases (by omega : l + 1 = i ∨ l = i + 1) with h | h
        · exact not_succ_mem_doublePrimePieces hl (by rw [h]; exact hL hi)
        · exact not_succ_mem_doublePrimePieces (hL hi) (by rw [← h]; exact hl)
      exact formDerivComp_eq_zero D (hP i hi) hnot
    split_ifs with hlL
    · rw [sum_eq_single l (fun i hi hil => hz i hi hil) (fun h => absurd hlL h)]
      exact hPd l hlL
    · exact sum_eq_zero fun i hi => hz i hi (fun h => hlL (h ▸ hi))
  rw [formDerivDoublePrime, formDoublePrimeProj, sum_congr rfl hterm, sum_ite_mem,
    inter_eq_right.2 hL]

/-- **Theorem 4.2** ([DSS92, IV.4, Theorem 4.2, p. 378]): when `∂_x` is onto the coefficients,
`d″ : ℰ^k → ℰ^{(k+1)″}` is onto, for both choices `M`, `M̃` of the middle splitting. -/
theorem exists_formDerivDoublePrime_eq_all (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (hsurj : Function.Surjective (euclideanDirac D)) (b : Bool) {k : ℕ}
    {w : Finset (Fin m) → S} (hw : IsPieceSum (k + 1) (doublePrimePieces m b (k + 1)) w) :
    ∃ τ, IsHomogeneousForm k τ ∧ formDerivDoublePrime D b k τ = w := by
  by_cases hmid : b = false ∨ 2 * (k + 1) ≠ m
  · exact exists_formDerivDoublePrime_eq D hD hsurj hmid hw
  simp only [not_or, Bool.not_eq_false, ne_eq, not_not] at hmid
  obtain ⟨rfl, hkm⟩ := hmid
  have hcond : ¬(2 * (k + 1) < m ∨ (2 * (k + 1) = m ∧ true = false)) := by
    rintro (h | ⟨-, ⟨⟩⟩)
    omega
  have hkdp : k + 1 ∈ doublePrimePieces m true (k + 1) := by
    rw [doublePrimePieces, mem_sdiff, mem_range]
    refine ⟨by omega, ?_⟩
    simp only [primePieces, hcond, ↓reduceIte, mem_filter, mem_range, not_and]
    intro _
    rw [show m - (k + 1) - (k + 1) = 0 by omega]
    decide
  -- the top piece
  obtain ⟨p, hp, hpw⟩ := exists_isFormPiece_formDerivComp_succ_eq D hsurj hkm
    (w := formPieceProj (k + 1) (k + 1) w)
    (isFormPiece_formPieceProj _ _ _ (by omega))
  have hdp' : IsHomogeneousForm (k + 1) (formDeriv D p) :=
    isHomogeneousForm_formDeriv D hp.isHomogeneousForm
  have hwh : IsHomogeneousForm (k + 1) w := hw.isHomogeneousForm
  have hd''h : IsHomogeneousForm (k + 1) (formDerivDoublePrime D true k p) :=
    isHomogeneousForm_sum _ fun _ _ => isHomogeneousForm_formPieceProj _ _ _
  -- the rest lies below the top
  have hrest : IsPieceSum (k + 1) ((doublePrimePieces m true (k + 1)).erase (k + 1))
      (w - formDerivDoublePrime D true k p) := by
    have hsum : IsPieceSum (k + 1) (doublePrimePieces m true (k + 1))
        (w - formDerivDoublePrime D true k p) := by
      rw [sub_eq_add_neg, ← neg_one_zsmul]
      exact hw.add ((isPieceSum_formDoublePrimeProj true (k + 1) _).zsmul _)
    refine isPieceSum_of_formPieceProj_eq_zero hsum (erase_subset _ _) fun l hl hl' => ?_
    obtain rfl : l = k + 1 := Classical.byContradiction fun h => hl' (mem_erase.2 ⟨h, hl⟩)
    rw [formPieceProj_sub hwh hd''h, formDerivDoublePrime, formDoublePrimeProj,
      formPieceProj_sum _ fun _ _ => isHomogeneousForm_formPieceProj _ _ _]
    simp only [formPieceProj_formPieceProj, sum_ite_eq, hkdp, ↓reduceIte]
    rw [← formDerivComp, hpw, sub_self]
  obtain ⟨τ, hτ, hτw⟩ := exists_formDerivDoublePrime_eq_of_subset D hD hsurj
    (erase_subset _ _) (fun i hi => by
      have h1 := mem_erase.1 hi
      have := mem_range.1 (mem_sdiff.1 h1.2).1
      omega) hrest
  refine ⟨p + τ, isHomogeneousForm_add hp.isHomogeneousForm hτ, ?_⟩
  have hadd : formDerivDoublePrime D true k (p + τ) =
      formDerivDoublePrime D true k p + formDerivDoublePrime D true k τ := by
    simp only [formDerivDoublePrime, formDoublePrimeProj, formDeriv_add, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => formPieceProj_add hdp' (isHomogeneousForm_formDeriv D hτ)
  rw [hadd, hτw]
  abel

/-- **The hypothesis of Lemma 4.1 for the monogenic forms**, for both `M` and `M̃`. -/
theorem isMonogenicForm_sub_formDeriv_all (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (hsurj : Function.Surjective (euclideanDirac D)) (b : Bool) {k : ℕ}
    {ω : Finset (Fin m) → S} (hω : IsHomogeneousForm (k + 1) ω)
    (hdω : IsMonogenicForm D b (k + 2) (formDeriv D ω)) :
    ∃ τ, IsHomogeneousForm k τ ∧ IsMonogenicForm D b (k + 1) (ω - formDeriv D τ) := by
  obtain ⟨τ, hτ, hτω⟩ := exists_formDerivDoublePrime_eq_all D hD hsurj b
    (isPieceSum_formDoublePrimeProj b (k + 1) ω)
  have hdτ : IsHomogeneousForm (k + 1) (formDeriv D τ) := isHomogeneousForm_formDeriv D hτ
  have hsub : IsHomogeneousForm (k + 1) (ω - formDeriv D τ) := fun A hA => by
    rw [Pi.sub_apply, hω A hA, hdτ A hA, sub_zero]
  refine ⟨τ, hτ, ?_, ?_⟩
  · rw [← formDoublePrimeProj_eq_zero_iff b hsub, formDoublePrimeProj_sub b hω hdτ]
    exact sub_eq_zero.2 hτω.symm
  · rw [formDerivDoublePrime, formDeriv_sub, formDeriv_formDeriv D hD, sub_zero,
      formDoublePrimeProj_eq_zero_iff b (isHomogeneousForm_formDeriv D hω)]
    exact hdω.1

/-- **Theorem 4.4, onto** ([DSS92, IV.4, Theorem 4.4, p. 379]), for both `M` and `M̃`: when `∂_x`
is onto the coefficients, every closed `(k + 1)`-form is a monogenic one plus an exact one. -/
theorem exists_isMonogenicForm_sub_formDeriv_of_closed_all
    (hD : ∀ i j v, D i (D j v) = D j (D i v)) (hsurj : Function.Surjective (euclideanDirac D))
    (b : Bool) {k : ℕ} {ω : Finset (Fin m) → S} (hω : IsHomogeneousForm (k + 1) ω)
    (hdω : formDeriv D ω = 0) :
    ∃ τ, IsHomogeneousForm k τ ∧ IsMonogenicForm D b (k + 1) (ω - formDeriv D τ) :=
  isMonogenicForm_sub_formDeriv_all D hD hsurj b hω (by
    rw [hdω]; exact isMonogenicForm_zero D b _)

/-- **Theorem 4.4, one-to-one** ([DSS92, IV.4, Theorem 4.4, p. 379]), for both `M` and `M̃`: a
monogenic `(k + 1)`-form that is `d` of a `k`-form is `d` of a monogenic `k`-form. -/
theorem exists_isMonogenicForm_formDeriv_eq_all (hm : 1 ≤ m)
    (hD : ∀ i j v, D i (D j v) = D j (D i v)) (hsurj : Function.Surjective (euclideanDirac D))
    (b : Bool) {k : ℕ} {β τ : Finset (Fin m) → S} (hβ : IsMonogenicForm D b (k + 1) β)
    (hτ : IsHomogeneousForm k τ) (hdτ : formDeriv D τ = β) :
    ∃ μ, IsMonogenicForm D b k μ ∧ formDeriv D μ = β :=
  subcomplex_boundary (formDerivAddHom D) IsHomogeneousForm (IsMonogenicForm D b)
    (formDeriv_formDeriv D hD) (fun _ hω hdω => isMonogenicForm_of_formDeriv_zero D hm hω hdω)
    (fun _ _ hω hdω => isMonogenicForm_sub_formDeriv_all D hD hsurj b hω hdω) hβ hτ hdτ

end CliffordAnalysis

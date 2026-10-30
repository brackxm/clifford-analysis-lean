/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsMiddle
public import CliffordAnalysis.Harmonic.DiracSolvability
public import CliffordAnalysis.Smooth.SpinorForms.SpinorFormsSmooth

/-!
# Surjectivity of `d″` and the homology of monogenic forms on `ℝ^m`

[DSS92, IV.4, Lemma 4.3, Theorems 4.2 and 4.4, pp. 378–379]: for the smooth `Cl_{0,m}`-valued forms
on `ℝ^m`, `m ≥ 2`, the Dirac operator is onto the smooth functions ([BDS82, 19.6, p. 165],
`exists_smoothDirac_eq_of_cliffordSmoothOn`), so the results of `SpinorFormsSurjective.lean` and
`SpinorFormsMiddle.lean` hold, for both middle splittings `M` and `M̃`.

* `euclideanDirac_smoothPartialLinear_surjective` — `∂_x` is onto `C^∞(ℝ^m; Cl_{0,m})`, `m ≥ 2`
  (the fact the source invokes as "the surjectivity of the Dirac operator on functions").
* `exists_isFormPiece_formDerivComp_eq_smooth` — **Lemma 4.3** for smooth forms on `ℝ^m`.
* `exists_formDerivDoublePrime_eq_smooth` — **Theorem 4.2** for smooth forms on `ℝ^m`.
* `exists_isMonogenicForm_sub_formDeriv_of_closed_smooth`,
  `exists_isMonogenicForm_formDeriv_eq_smooth` — **Theorem 4.4** for smooth forms on `ℝ^m`: every
  closed smooth `(k + 1)`-form is a monogenic one plus an exact one, and an exact monogenic form is
  `d` of a monogenic form, i.e. the inclusion of the monogenic complex into the de Rham complex
  induces an isomorphism on homology.

## Deviations from the source

The source states Theorem 4.4 on a domain `Ω`; here `Ω = ℝ^m`, the domain on which the library
solves `∂_x f = g` (`Harmonic/DiracSolvability.lean`). The identification of the de Rham homology
with `H^k(Ω, S)` is not formalized; on `ℝ^m` the Poincaré lemma is
`Harmonic/SpinorForms/SpinorFormsPoincare.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-- **The Dirac operator is onto the smooth functions on `ℝ^m`**, `m ≥ 2`
([BDS82, 19.6, p. 165]). -/
theorem euclideanDirac_smoothPartialLinear_surjective (hm : 2 ≤ m) :
    Function.Surjective (euclideanDirac (smoothPartialLinear m)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  intro g
  obtain ⟨f, hf, hfg⟩ := exists_smoothDirac_eq_of_cliffordSmoothOn hm
    (cliffordSmoothOn_univ.2 g.2)
  refine ⟨⟨f, cliffordSmoothOn_univ.1 hf⟩, Subtype.ext ?_⟩
  rw [euclideanDirac, coe_dirac_smoothPartialLinear]
  exact funext hfg

/-- **Lemma 4.3 for smooth forms on `ℝ^m`** ([DSS92, IV.4, Lemma 4.3, p. 378]):
`d^{(j)} : ℰ^{k,j} → ℰ^{k+1,j}` is onto for `j ≤ k`, `k + j + 1 ≤ m`, `m ≥ 2`. -/
theorem exists_isFormPiece_formDerivComp_eq_smooth (hm : 2 ≤ m) {k j : ℕ} (hjk : j ≤ k)
    (hkm : k + j + 1 ≤ m) {w : Finset (Fin m) → smoothCliffordSubmodule m}
    (hw : IsFormPiece (k + 1) j w) :
    ∃ p, IsFormPiece k j p ∧ formDerivComp (smoothPartialLinear m) k j p = w :=
  exists_isFormPiece_formDerivComp_eq _ (smoothPartialLinear_comm (n := m))
    (euclideanDirac_smoothPartialLinear_surjective hm) hjk hkm hw

/-- **Theorem 4.2 for smooth forms on `ℝ^m`** ([DSS92, IV.4, Theorem 4.2, p. 378]):
`d″ : ℰ^k → ℰ^{(k+1)″}` is onto, `m ≥ 2`, for both `M` and `M̃`. -/
theorem exists_formDerivDoublePrime_eq_smooth (hm : 2 ≤ m) (b : Bool) {k : ℕ}
    {w : Finset (Fin m) → smoothCliffordSubmodule m}
    (hw : IsPieceSum (k + 1) (doublePrimePieces m b (k + 1)) w) :
    ∃ τ, IsHomogeneousForm k τ ∧ formDerivDoublePrime (smoothPartialLinear m) b k τ = w :=
  exists_formDerivDoublePrime_eq_all _ (smoothPartialLinear_comm (n := m))
    (euclideanDirac_smoothPartialLinear_surjective hm) b hw

/-- **Theorem 4.4 for smooth forms on `ℝ^m`, onto** ([DSS92, IV.4, Theorem 4.4, p. 379]): a closed
smooth `(k + 1)`-form is a monogenic one plus an exact one. -/
theorem exists_isMonogenicForm_sub_formDeriv_of_closed_smooth (hm : 2 ≤ m) (b : Bool) {k : ℕ}
    {ω : Finset (Fin m) → smoothCliffordSubmodule m}
    (hω : IsHomogeneousForm (k + 1) ω) (hdω : formDeriv (smoothPartialLinear m) ω = 0) :
    ∃ τ, IsHomogeneousForm k τ ∧
      IsMonogenicForm (smoothPartialLinear m) b (k + 1) (ω - formDeriv (smoothPartialLinear m) τ) :=
  exists_isMonogenicForm_sub_formDeriv_of_closed_all _ (smoothPartialLinear_comm (n := m))
    (euclideanDirac_smoothPartialLinear_surjective hm) b hω hdω

/-- **Theorem 4.4 for smooth forms on `ℝ^m`, one-to-one** ([DSS92, IV.4, Theorem 4.4, p. 379]): a
monogenic `(k + 1)`-form that is `d` of a smooth `k`-form is `d` of a monogenic `k`-form (for the
forms `M` and `M̃`). -/
theorem exists_isMonogenicForm_formDeriv_eq_smooth (hm : 2 ≤ m) (b : Bool) {k : ℕ}
    {β τ : Finset (Fin m) → smoothCliffordSubmodule m}
    (hβ : IsMonogenicForm (smoothPartialLinear m) b (k + 1) β) (hτ : IsHomogeneousForm k τ)
    (hdτ : formDeriv (smoothPartialLinear m) τ = β) :
    ∃ μ, IsMonogenicForm (smoothPartialLinear m) b k μ ∧ formDeriv (smoothPartialLinear m) μ = β :=
  exists_isMonogenicForm_formDeriv_eq_all _ (by omega) (smoothPartialLinear_comm (n := m))
    (euclideanDirac_smoothPartialLinear_surjective hm) b hβ hτ hdτ

end CliffordAnalysis

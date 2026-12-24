/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.HodgeDeRhamBranching
public import CliffordAnalysis.Ball.CliffordGaussianPoincare
public import CliffordAnalysis.Spherical.HodgeInframonogenic

/-!
# Orthogonality of the branching of the Hodge–de Rham spaces: [BDeSL12, Theorem 3, p. 307]

Theorem 3 of [BDeSL12] decomposes `H^s_k(ℝ^m) = ⨁_{j ≤ k} ⨁_{t=s−1}^{s} X^{s,t,m}_{k,j} H^t_j(ℝ^{m−1})`
(`Ball/HodgeDeRhamBranching.lean`) and calls the decomposition orthogonal in `L²(B_m)`. For the
summands of indices `j`, `j'` with `|j − j'| ≥ 2` the Clifford-valued pairing `∫_{B_m} f̄ g` vanishes
(`gegenbauerInner_hodgeDeRhamEmbeddingFactor_eq_zero`); for `|j − j'| ≤ 1` only its scalar part, the
real inner product of `L²(B_m; Cl_m)`, does. This file proves, for `m = n + 1 ≥ 2`:

* `cliffordScalarCoord_gegenbauerInner_hodgeDeRhamEmbeddingFactor_eq_zero` — **the orthogonality of
  Theorem 3**: for `(j, t) ≠ (j', t')`, `t, t' ∈ {s − 1, s}`, `H ∈ H^t_j(ℝ^{m−1})`,
  `H' ∈ H^{t'}_{j'}(ℝ^{m−1})`, `[∫_{B_m} (X^{s,t,m}_{k,j} H)‾ X^{s,t',m}_{k,j'} H' (1 − |x|²)^α dx]₀ = 0`
  (`α > −1`; `α = 0` is `L²(B_m)`);
* `cliffordScalarCoord_gegenbauerInner_monogenicEmbeddingFactor_mul_eq_zero` — the tool for the
  summands sharing an index: for `f, g ∈ M_i(ℝ^{m−1}, Cl_m)` whose real Gaussian pairings
  `[⟨φ, ψ⟩]₀`, `φ ∈ {f, e_m f}`, `ψ ∈ {g, e_m g}`, vanish, `X^{(r)}_{m,i} f ⊥ X^{(r')}_{m,i} g` for
  the real pairing of `L²(B_m; (1 − |x|²)^α)`.

## Proof

A summand is `X^{(k−j)}_{m,j}(e_m^{s−t} H) + c X^{(k−1−j)}_{m,j+1} G`,
`G = (β^{t−s}(x̲ ∧) + β^{t−s+1}(x̲ •)) e_m^{s−t+1} H ∈ M_{j+1}(ℝ^{m−1}, Cl_m)`. Terms over different
indices are orthogonal by Theorem 1 (`gegenbauerInner_monogenicEmbeddingFactor_mul_eq_zero`). Terms over
the same index `i`: `X^{(r)}_{m,i} f` is a combination of the block Fischer pieces of `f` and `e_m f` for
`ℝ^m = ℝ^{m−1} × ℝ` (`monogenicEmbeddingFactor_mul_mem_branchPieceSpan`); the Gaussian pairing of two
pieces is a positive multiple of their pairing on `S^{m−2} × S^0`, which vanishes for different
`x`-monomials and is a real multiple of the pairing of the seeds otherwise
(`cliffordScalarCoord_hermiteInner_sepPiece_eq_zero_of_eq_zero`). So it remains to pair the seeds:

* **same `j`, `t ≠ t'`** — the seeds `e_m^{s−t} H` and `G` have coefficients `e_A` with
  `#(A ∖ {m}) ≡ t` and `≡ t + 1 (mod 2)` (`lowerParityFilter`), kept by `e_m` and flipped by `x̲ ∧`,
  `x̲ •`; for `t ≠ t'` these are disjoint, so the real pairings vanish pointwise
  (`cliffordScalarCoord_hermiteInner_eq_zero_of_disjoint`);
* **`j' = j + 1`** — the seeds `G` and `e_m^{s−t'} H'` pair by Gaussian integration by parts
  (`cliffordScalarCoord_hermiteInner_polyCoordMul`, from `hermiteInner_partial`) and the adjointness
  `[(eᵢ ∧ a)‾ b]₀ = −[ā (eᵢ • b)]₀` (`cliffordScalarCoord_cliffordConj_vectorOuter_mul`):
  `[⟨x̲ ∧ P, Q⟩]₀ = [⟨∂̲ ∧ P, Q⟩]₀ − [⟨P, ∂̲ • Q⟩]₀` and
  `[⟨x̲ • P, Q⟩]₀ = [⟨∂̲ • P, Q⟩]₀ − [⟨P, ∂̲ ∧ Q⟩]₀`, and `∂̲ ∧`, `∂̲ •` kill `e_m^b H`, `e_m^b H'`
  (the Hodge–de Rham system, `diracOn_lower_eq_zero`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis Finset MvPolynomial CliffordPolynomial

/-! ### The real Gaussian pairing -/

section General

variable {m : ℕ}

/-- `[⟨P, Q⟩]₀ = ∫ [P̄ Q]₀ e^{−|x|²/2} dx` for the Gaussian pairing. -/
private theorem cliffordScalarCoord_hermiteInner_eq_integral (P Q : CliffordPolynomial m) :
    cliffordScalarCoord m (hermiteInner P Q) = ∫ x, gaussian x *
      cliffordScalarCoord m (cliffordConj (cliffordPolynomialRealize m P x) *
        cliffordPolynomialRealize m Q x) := by
  rw [hermiteInner_eq, ← scalarCoordL_apply, LinearEquiv.apply_symm_apply,
    ← (scalarCoordL m).integral_comp_comm (integrable_gaussianTerm _ _ _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianTerm, scalarCoordL_apply, map_one, one_smul, mul_one, map_smul, smul_eq_mul]

/-- The real Gaussian pairing is symmetric. -/
private theorem cliffordScalarCoord_hermiteInner_comm (P Q : CliffordPolynomial m) :
    cliffordScalarCoord m (hermiteInner P Q) = cliffordScalarCoord m (hermiteInner Q P) := by
  rw [← cliffordConj_hermiteInner, cliffordScalarCoord_cliffordConj]

/-- A pointwise adjointness `[(L a)‾ b]₀ = [ā (L' b)]₀` on the coefficients is one for the real
Gaussian pairing. -/
private theorem cliffordScalarCoord_hermiteInner_polyCoeffMap
    {L L' : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m}
    (h : ∀ a b, cliffordScalarCoord m (cliffordConj (L a) * b) =
      cliffordScalarCoord m (cliffordConj a * L' b)) (P Q : CliffordPolynomial m) :
    cliffordScalarCoord m (hermiteInner (polyCoeffMap L P) Q) =
      cliffordScalarCoord m (hermiteInner P (polyCoeffMap L' Q)) := by
  simp only [cliffordScalarCoord_hermiteInner_eq_integral, cliffordPolynomialRealize_polyCoeffMap_apply, h]

/-- **Polynomials with coefficients on disjoint sets of monomials are orthogonal for the real
Gaussian pairing**: `[P̄ Q]₀ = ∑_A P_A Q_A` vanishes pointwise. -/
theorem cliffordScalarCoord_hermiteInner_eq_zero_of_disjoint {p q : Finset (Fin m) → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ A, p A → ¬ q A) {P Q : CliffordPolynomial m}
    (hP : P ∈ coordFilterPolynomials p) (hQ : Q ∈ coordFilterPolynomials q) :
    cliffordScalarCoord m (hermiteInner P Q) = 0 := by
  have hpt : ∀ x, cliffordScalarCoord m (cliffordConj (cliffordPolynomialRealize m P x) *
      cliffordPolynomialRealize m Q x) = 0 := by
    intro x
    rw [mem_coordFilterPolynomials] at hP hQ
    rw [← hP, ← hQ, cliffordPolynomialRealize_polyCoeffMap_apply, cliffordPolynomialRealize_polyCoeffMap_apply,
      cliffordScalarCoord_cliffordConj_mul]
    refine sum_eq_zero fun S _ => ?_
    change euclideanCliffordCoordinateEquiv m _ S * euclideanCliffordCoordinateEquiv m _ S = 0
    rw [coord_cliffordCoordFilter, coord_cliffordCoordFilter]
    by_cases hS : p S
    · simp [h S hS]
    · simp [hS]
  simp [cliffordScalarCoord_hermiteInner_eq_integral, hpt]

/-! ### Adjointness of `eᵢ ∧` and `eᵢ •`, and Gaussian integration by parts -/

/-- `[(eᵢ ∧ P)‾ Q]` against the Gaussian: `[⟨eᵢ ∧ P, Q⟩]₀ = −[⟨P, eᵢ • Q⟩]₀`. -/
private theorem cliffordScalarCoord_hermiteInner_coeffOuter (i : Fin m) (P Q : CliffordPolynomial m) :
    cliffordScalarCoord m (hermiteInner (coeffOuter i P) Q) =
      -cliffordScalarCoord m (hermiteInner P (coeffInner i Q)) := by
  rw [coeffOuter, cliffordScalarCoord_hermiteInner_polyCoeffMap
    (L' := -vectorInnerL (standardBasisVector i)), polyCoeffMap_neg, LinearMap.neg_apply,
    hermiteInner_neg_right, map_neg, coeffInner]
  intro a b
  rw [LinearMap.neg_apply, mul_neg, map_neg]
  exact cliffordScalarCoord_cliffordConj_vectorOuter_mul i a b

/-- `[⟨eᵢ • P, Q⟩]₀ = −[⟨P, eᵢ ∧ Q⟩]₀`. -/
private theorem cliffordScalarCoord_hermiteInner_coeffInner (i : Fin m) (P Q : CliffordPolynomial m) :
    cliffordScalarCoord m (hermiteInner (coeffInner i P) Q) =
      -cliffordScalarCoord m (hermiteInner P (coeffOuter i Q)) := by
  rw [cliffordScalarCoord_hermiteInner_comm (coeffInner i P), cliffordScalarCoord_hermiteInner_comm P,
    cliffordScalarCoord_hermiteInner_coeffOuter, neg_neg]

/-- **Gaussian integration by parts for the real pairing**: `[⟨xᵢ P, Q⟩]₀ = [⟨∂ᵢP, Q⟩]₀ + [⟨P, ∂ᵢQ⟩]₀`,
from `∫ xᵢ φ e^{−|x|²/2} = ∫ ∂ᵢφ e^{−|x|²/2}`. -/
theorem cliffordScalarCoord_hermiteInner_polyCoordMul (i : Fin m) (P Q : CliffordPolynomial m) :
    cliffordScalarCoord m (hermiteInner (polyCoordMul i P) Q) =
      cliffordScalarCoord m (hermiteInner (polyPartial i P) Q) +
        cliffordScalarCoord m (hermiteInner P (polyPartial i Q)) := by
  have h := hermiteInner_partial i Q P
  rw [hermiteInner_sub_right, eq_sub_iff_add_eq] at h
  rw [cliffordScalarCoord_hermiteInner_comm (polyCoordMul i P)]
  change _ = cliffordScalarCoord m (hermiteInner (polynomialPartialDerivative i P) Q) +
    cliffordScalarCoord m (hermiteInner P (polynomialPartialDerivative i Q))
  change cliffordScalarCoord m (hermiteInner Q (polynomialCoordinateMultiplication i P)) = _
  rw [← h, map_add, cliffordScalarCoord_hermiteInner_comm (polynomialPartialDerivative i Q),
    cliffordScalarCoord_hermiteInner_comm Q, add_comm]

private theorem hermiteInner_sum_left' {ι : Type*} (s : Finset ι) (P : ι → CliffordPolynomial m)
    (Q : CliffordPolynomial m) : hermiteInner (∑ i ∈ s, P i) Q = ∑ i ∈ s, hermiteInner (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermiteInner_zero_left]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hermiteInner_add_left, ih]

private theorem polyPartial_polyCoeffMap
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) (i : Fin m)
    (P : CliffordPolynomial m) : polyPartial i (polyCoeffMap L P) = polyCoeffMap L (polyPartial i P) :=
  (congrArg (fun T => T P) (polyCoeffMap_mul_polyPartial L i)).symm

/-- **`x_S ∧` against the Gaussian**: `[⟨x_S ∧ P, Q⟩]₀ = [⟨∂_S ∧ P, Q⟩]₀ − [⟨P, ∂_S • Q⟩]₀`. -/
theorem cliffordScalarCoord_hermiteInner_positionOuterOn (S : Finset (Fin m))
    (P Q : CliffordPolynomial m) :
    cliffordScalarCoord m (hermiteInner (positionOuterOn S P) Q) =
      cliffordScalarCoord m (hermiteInner (diracOuterOn S P) Q) -
        cliffordScalarCoord m (hermiteInner P (diracInnerOn S Q)) := by
  simp only [positionOuterOn, diracOuterOn, diracInnerOn, LinearMap.sum_apply, hermiteInner_sum_left',
    hermiteInner_sum_right, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change cliffordScalarCoord m (hermiteInner (polyCoordMul i (coeffOuter i P)) Q) =
    cliffordScalarCoord m (hermiteInner (coeffOuter i (polyPartial i P)) Q) -
      cliffordScalarCoord m (hermiteInner P (coeffInner i (polyPartial i Q)))
  rw [cliffordScalarCoord_hermiteInner_polyCoordMul, cliffordScalarCoord_hermiteInner_coeffOuter i P,
    coeffOuter, polyPartial_polyCoeffMap, ← coeffOuter]
  ring

/-- **`x_S •` against the Gaussian**: `[⟨x_S • P, Q⟩]₀ = [⟨∂_S • P, Q⟩]₀ − [⟨P, ∂_S ∧ Q⟩]₀`. -/
private theorem cliffordScalarCoord_hermiteInner_positionInnerOn (S : Finset (Fin m))
    (P Q : CliffordPolynomial m) :
    cliffordScalarCoord m (hermiteInner (positionInnerOn S P) Q) =
      cliffordScalarCoord m (hermiteInner (diracInnerOn S P) Q) -
        cliffordScalarCoord m (hermiteInner P (diracOuterOn S Q)) := by
  simp only [positionInnerOn, diracOuterOn, diracInnerOn, LinearMap.sum_apply, hermiteInner_sum_left',
    hermiteInner_sum_right, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change cliffordScalarCoord m (hermiteInner (polyCoordMul i (coeffInner i P)) Q) =
    cliffordScalarCoord m (hermiteInner (coeffInner i (polyPartial i P)) Q) -
      cliffordScalarCoord m (hermiteInner P (coeffOuter i (polyPartial i Q)))
  rw [cliffordScalarCoord_hermiteInner_polyCoordMul, cliffordScalarCoord_hermiteInner_coeffInner i P,
    coeffInner, polyPartial_polyCoeffMap, ← coeffInner]
  ring

end General

/-! ### The pieces of `ℝ^{a+b} = ℝ^a × ℝ^b` and the real pairing -/

section Pieces

variable {a b : ℕ}

/-- The real Gaussian pairing vanishes exactly when the real pairing on `S^{a−1} × S^{b−1}` does,
for polynomials homogeneous in each block. -/
private theorem cliffordScalarCoord_hermiteInner_eq_zero_iff_biSphereInner (ha : 0 < a) (hb : 0 < b)
    {P Q : CliffordPolynomial (a + b)} {k₁ k₂ l₁ l₂ : ℕ}
    (hP₁ : blockEuler (firstBlock a b) P = (k₁ : ℝ) • P)
    (hP₂ : blockEuler (secondBlock a b) P = (k₂ : ℝ) • P)
    (hQ₁ : blockEuler (firstBlock a b) Q = (l₁ : ℝ) • Q)
    (hQ₂ : blockEuler (secondBlock a b) Q = (l₂ : ℝ) • Q) :
    cliffordScalarCoord (a + b) (hermiteInner P Q) = 0 ↔
      cliffordScalarCoord (a + b) (biSphereInner (biSphereRestrict P) (biSphereRestrict Q)) = 0 := by
  rw [hermiteInner_eq_smul_biSphereInner ha hb hP₁ hP₂ hQ₁ hQ₂, map_smul,
    smul_eq_zero_iff_right (mul_pos (gaussianRadialFactor_pos (by omega))
      (gaussianRadialFactor_pos (by omega))).ne']

/-- `x^σ` preserves real Gaussian orthogonality on `M⁺_{(k,ℓ)}`: `⟨x_S A, x_S B⟩ = (2b + #S)⟨A, B⟩`
block by block. -/
private theorem cliffordScalarCoord_hermiteInner_blockPositionMonomial_eq_zero {k l : ℕ}
    {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (h : cliffordScalarCoord (a + b) (hermiteInner f g) = 0) (e₁ e₂ : Bool) :
    cliffordScalarCoord (a + b) (hermiteInner (blockPositionMonomial (twoBlocks a b) ![e₁, e₂] f)
      (blockPositionMonomial (twoBlocks a b) ![e₁, e₂] g)) = 0 := by
  obtain ⟨hf₁, hf₂, -, -⟩ := mem_separatelyMonogenicSubmodule.mp hf
  obtain ⟨hg₁, hg₂, hgE₁, hgE₂⟩ := mem_separatelyMonogenicSubmodule.mp hg
  have hd := firstBlock_disjoint_secondBlock (a := a) (b := b)
  have h₂ : cliffordScalarCoord (a + b) (hermiteInner ((blockPosition (secondBlock a b))^[e₂.toNat] f)
      ((blockPosition (secondBlock a b))^[e₂.toNat] g)) = 0 := by
    cases e₂
    · simpa using h
    · simp only [Bool.toNat_true, Function.iterate_one]
      rw [hermiteInner_blockPosition_blockPosition _ hf₂ hg₂ hgE₂, map_smul, h, smul_zero]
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
      (blockEuler_blockPosition_iterate_of_eq_smul hd hgE₁ _), map_smul, h₂, smul_zero]

/-- **The pieces of real-Gaussian-orthogonal elements of `M⁺_{(k,ℓ)}` are orthogonal for the real
pairing**: the scalar part of `hermiteInner_sepPiece_eq_zero_of_hermiteInner_eq_zero`. -/
theorem cliffordScalarCoord_hermiteInner_sepPiece_eq_zero_of_eq_zero (ha : 0 < a) (hb : 0 < b)
    {k l : ℕ} {f g : CliffordPolynomial (a + b)}
    (hf : f ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (hg : g ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l)
    (h : cliffordScalarCoord (a + b) (hermiteInner f g) = 0) (i j i' j' : ℕ)
    (e₁ e₂ e₁' e₂' : Bool) :
    cliffordScalarCoord (a + b)
      (hermiteInner (sepPiece a b i j e₁ e₂ f) (sepPiece a b i' j' e₁' e₂' g)) = 0 := by
  have hD := fun j => (mem_blockMonogenicSubmodule_of_mem hf j).1
  have hE := fun j => (mem_blockMonogenicSubmodule_of_mem hf j).2
  have hD' := fun j => (mem_blockMonogenicSubmodule_of_mem hg j).1
  have hE' := fun j => (mem_blockMonogenicSubmodule_of_mem hg j).2
  have hd := twoBlocks_disjoint a b
  unfold sepPiece
  rw [cliffordScalarCoord_hermiteInner_eq_zero_iff_biSphereInner ha hb
    (blockEuler_polyaxialFischerPiece hd ![k, l] hE _ _ 0)
    (blockEuler_polyaxialFischerPiece hd ![k, l] hE _ _ 1)
    (blockEuler_polyaxialFischerPiece hd ![k, l] hE' _ _ 0)
    (blockEuler_polyaxialFischerPiece hd ![k, l] hE' _ _ 1),
    biSphereRestrict_polyaxialFischerPiece, biSphereRestrict_polyaxialFischerPiece]
  by_cases hσ : (![e₁, e₂] : Fin 2 → Bool) = ![e₁', e₂']
  · rw [← hσ]
    rw [← cliffordScalarCoord_hermiteInner_eq_zero_iff_biSphereInner ha hb
      (blockEuler_blockPositionMonomial _ hd ![k, l] hE _ 0)
      (blockEuler_blockPositionMonomial _ hd ![k, l] hE _ 1)
      (blockEuler_blockPositionMonomial _ hd ![k, l] hE' _ 0)
      (blockEuler_blockPositionMonomial _ hd ![k, l] hE' _ 1)]
    exact cliffordScalarCoord_hermiteInner_blockPositionMonomial_eq_zero hf hg h e₁ e₂
  · rw [biSphereInner_blockPositionMonomial_eq_zero ha hb hD hE hD' hE' (Or.inl hσ), map_zero]

end Pieces

/-! ### The summands of Theorem 1 sharing an index -/

section Branch

variable {n : ℕ}

private theorem mulGenLast_eq_mul (Q : CliffordPolynomial (n + 1)) :
    mulGenLast n Q = ofClifford (euclideanCliffordGenerator (Fin.last n)) * Q := by
  rw [mulGenLast, polyCoeffMap_mulLeft, smul_eq_ofClifford_mul]

/-- The real Gaussian pairings of the seeds `f`, `e_m f` with `g`, `e_m g` all vanish. -/
private def SeedPerp (n : ℕ) (f g : CliffordPolynomial (n + 1)) : Prop :=
  ∀ φ ∈ ({f, mulGenLast n f} : Set (CliffordPolynomial (n + 1))),
    ∀ ψ ∈ ({g, mulGenLast n g} : Set (CliffordPolynomial (n + 1))),
      cliffordScalarCoord (n + 1) (hermiteInner φ ψ) = 0

private theorem SeedPerp.symm {f g : CliffordPolynomial (n + 1)} (h : SeedPerp n f g) :
    SeedPerp n g f := fun φ hφ ψ hψ => by
  rw [cliffordScalarCoord_hermiteInner_comm]; exact h ψ hψ φ hφ

/-- The pieces of `f, e_m f` and of `g, e_m g` are orthogonal for the real Gaussian pairing. -/
private theorem cliffordScalarCoord_hermiteInner_branchPieceSpan_eq_zero (hn : 0 < n) {i : ℕ}
    {f g : CliffordPolynomial (n + 1)} (hf : f ∈ lowerMonogenicSubmodule n i)
    (hg : g ∈ lowerMonogenicSubmodule n i) (h : SeedPerp n f g) {x y : CliffordPolynomial (n + 1)}
    (hx : x ∈ branchPieceSpan n f) (hy : y ∈ branchPieceSpan n g) :
    cliffordScalarCoord (n + 1) (hermiteInner x y) = 0 := by
  have hsep := lowerMonogenicSubmodule_le_separatelyMonogenic (n := n) i
  have seed : ∀ {F : CliffordPolynomial (n + 1)}, F ∈ lowerMonogenicSubmodule n i →
      ∀ {z}, (∃ (u u' : ℕ) (e₁ e₂ : Bool), z = sepPiece n 1 u u' e₁ e₂ F ∨
        z = sepPiece n 1 u u' e₁ e₂ (ofClifford (euclideanCliffordGenerator (Fin.last n)) * F)) →
      ∃ φ ∈ ({F, mulGenLast n F} : Set (CliffordPolynomial (n + 1))),
        φ ∈ separatelyMonogenicSubmodule (firstBlock n 1) (secondBlock n 1) i 0 ∧
        ∃ (u u' : ℕ) (e₁ e₂ : Bool), z = sepPiece n 1 u u' e₁ e₂ φ := by
    intro F hF z hz
    obtain ⟨u, u', e₁, e₂, rfl | rfl⟩ := hz
    · exact ⟨F, Or.inl rfl, hsep hF, u, u', e₁, e₂, rfl⟩
    · exact ⟨mulGenLast n F, Or.inr rfl, hsep (mulGenLast_mem_lowerMonogenic hF), u, u', e₁, e₂,
        by rw [mulGenLast_eq_mul]⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨φ, hφ, hφm, u, u', e₁, e₂, rfl⟩ := seed hf hx
          obtain ⟨ψ, hψ, hψm, v, v', e₁', e₂', rfl⟩ := seed hg hy
          exact cliffordScalarCoord_hermiteInner_sepPiece_eq_zero_of_eq_zero hn one_pos hφm hψm
            (h φ hφ ψ hψ) _ _ _ _ _ _ _ _
      | zero => rw [hermiteInner_zero_right, map_zero]
      | add y z _ _ hy hz => rw [hermiteInner_add_right, map_add, hy, hz, add_zero]
      | smul c y _ hy => rw [hermiteInner_smul_right, map_smul, hy, smul_zero]
  | zero => rw [hermiteInner_zero_left, map_zero]
  | add x z _ _ hx hz => rw [hermiteInner_add_left, map_add, hx, hz, add_zero]
  | smul c x _ hx => rw [hermiteInner_smul_left, map_smul, hx, smul_zero]

/-- **The summands of Theorem 1 over the same index, for the real pairing**: for `m ≥ 2`, `α > −1`,
`f, g ∈ M_i(ℝ^{m−1}, Cl_m)` with `[⟨φ, ψ⟩]₀ = 0` for the Gaussian pairing, `φ ∈ {f, e_m f}`,
`ψ ∈ {g, e_m g}`, and any `r`, `r'`:
`[∫_{B_m} (X^{(r)}_{m,i} f)‾ X^{(r')}_{m,i} g (1 − |x|²)^α dx]₀ = 0`. -/
theorem cliffordScalarCoord_gegenbauerInner_monogenicEmbeddingFactor_mul_eq_zero (hn : 0 < n)
    {α : ℝ} (hα : -1 < α) {i : ℕ} (r r' : ℕ) {f g : CliffordPolynomial (n + 1)}
    (hf : f ∈ lowerMonogenicSubmodule n i) (hg : g ∈ lowerMonogenicSubmodule n i)
    (h : ∀ φ ∈ ({f, mulGenLast n f} : Set (CliffordPolynomial (n + 1))),
      ∀ ψ ∈ ({g, mulGenLast n g} : Set (CliffordPolynomial (n + 1))),
        cliffordScalarCoord (n + 1) (hermiteInner φ ψ) = 0) :
    cliffordScalarCoord (n + 1) (gegenbauerInner α (monogenicEmbeddingFactor n i r * f)
      (monogenicEmbeddingFactor n i r' * g)) = 0 := by
  rw [gegenbauerInner_eq_smul_hermiteInner (Nat.succ_pos n) hα
    (mul_mem_homogeneousCliffordSubmodule (monogenicEmbeddingFactor_mem_homogeneous i r)
      (mem_lowerMonogenicSubmodule.mp hf).1)
    (mul_mem_homogeneousCliffordSubmodule (monogenicEmbeddingFactor_mem_homogeneous i r')
      (mem_lowerMonogenicSubmodule.mp hg).1), map_smul,
    cliffordScalarCoord_hermiteInner_branchPieceSpan_eq_zero hn hf hg h
      (monogenicEmbeddingFactor_mul_mem_branchPieceSpan i r f)
      (monogenicEmbeddingFactor_mul_mem_branchPieceSpan i r' g), smul_zero]

/-! ### The seeds of the Hodge–de Rham summands -/

/-- The monomials `e_A` with `#(A ∖ {m}) ≡ u (mod 2)`. -/
abbrev lowerParityFilter (n u : ℕ) (A : Finset (Fin (n + 1))) : Prop :=
  (A.erase (Fin.last n)).card % 2 = u % 2

private theorem mem_lowerParityFilter_of_mem_lowerFilter {t : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerFilter n t)) :
    P ∈ coordFilterPolynomials (lowerParityFilter n t) :=
  coordFilterPolynomials_mono (fun A hA => by
    change (A.erase (Fin.last n)).card % 2 = t % 2
    rw [erase_eq_of_notMem hA.2, hA.1]) hP

/-- `e_m` keeps the parity of `#(A ∖ {m})`. -/
private theorem mulGenLast_mem_lowerParityFilter {u : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerParityFilter n u)) :
    mulGenLast n P ∈ coordFilterPolynomials (lowerParityFilter n u) := by
  refine polyCoeffMap_mem_coordFilterPolynomials
    (cliffordCoordFilter_comp_of_monomial _ fun B hB => ?_) hP
  rw [LinearMap.mulLeft_apply, euclideanCliffordGenerator]
  change (B.erase (Fin.last n)).card % 2 = u % 2 at hB
  by_cases hl : Fin.last n ∈ B
  · have hc : lowerParityFilter n u (B.erase (Fin.last n)) := by
      change ((B.erase (Fin.last n)).erase (Fin.last n)).card % 2 = u % 2
      rwa [erase_eq_of_notMem (notMem_erase _ _)]
    rw [gen_mul_monomial_of_mem hl, map_smul, cliffordCoordFilter_monomial]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  · have hc : lowerParityFilter n u (insert (Fin.last n) B) := by
      change ((insert (Fin.last n) B).erase (Fin.last n)).card % 2 = u % 2
      rw [erase_insert hl]
      rwa [erase_eq_of_notMem hl] at hB
    rw [gen_mul_monomial_of_notMem hl, map_smul, cliffordCoordFilter_monomial]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]

private theorem coeffOuter_mem_lowerParityFilter {u : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ coordFilterPolynomials (lowerParityFilter n u)) :
    coeffOuter i P ∈ coordFilterPolynomials (lowerParityFilter n (u + 1)) := by
  refine polyCoeffMap_mem_coordFilterPolynomials
    (cliffordCoordFilter_comp_of_monomial _ fun B hB => ?_) hP
  change cliffordCoordFilter _ (vectorOuter _ _) = vectorOuter _ _
  rw [vectorOuter_gen_monomial_eq]
  split_ifs with h
  · simp
  · have hc : lowerParityFilter n (u + 1) (insert i B) := by
      change ((insert i B).erase (Fin.last n)).card % 2 = (u + 1) % 2
      rw [erase_insert_of_ne hi, card_insert_of_notMem (by simp [h])]
      change (B.erase (Fin.last n)).card % 2 = u % 2 at hB
      omega
    rw [map_smul, cliffordCoordFilter_monomial]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]

private theorem coeffInner_mem_lowerParityFilter {u : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ coordFilterPolynomials (lowerParityFilter n u)) :
    coeffInner i P ∈ coordFilterPolynomials (lowerParityFilter n (u + 1)) := by
  refine polyCoeffMap_mem_coordFilterPolynomials
    (cliffordCoordFilter_comp_of_monomial _ fun B hB => ?_) hP
  change cliffordCoordFilter _ (vectorInner _ _) = vectorInner _ _
  rw [vectorInner_gen_monomial_eq]
  split_ifs with h
  · have hc : lowerParityFilter n (u + 1) (B.erase i) := by
      change ((B.erase i).erase (Fin.last n)).card % 2 = (u + 1) % 2
      have hi' : i ∈ B.erase (Fin.last n) := mem_erase.mpr ⟨hi, h⟩
      rw [erase_right_comm, card_erase_of_mem hi']
      have := card_pos.mpr ⟨i, hi'⟩
      change (B.erase (Fin.last n)).card % 2 = u % 2 at hB
      omega
    rw [map_smul, cliffordCoordFilter_monomial]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  · simp

private theorem positionOuterOn_mem_lowerParityFilter {u : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerParityFilter n u)) :
    positionOuterOn (lowerIndices n) P ∈ coordFilterPolynomials (lowerParityFilter n (u + 1)) := by
  rw [positionOuterOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i hi => polyCoordMul_mem_coordFilterPolynomials i
    (coeffOuter_mem_lowerParityFilter (by simpa using hi) hP)

private theorem positionInnerOn_mem_lowerParityFilter {u : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ coordFilterPolynomials (lowerParityFilter n u)) :
    positionInnerOn (lowerIndices n) P ∈ coordFilterPolynomials (lowerParityFilter n (u + 1)) := by
  rw [positionInnerOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i hi => polyCoordMul_mem_coordFilterPolynomials i
    (coeffInner_mem_lowerParityFilter (by simpa using hi) hP)

private theorem mulGenLast_pow_mem_lowerParityFilter {t : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ coordFilterPolynomials (lowerFilter n t)) (b : ℕ) :
    (mulGenLast n ^ b) H ∈ coordFilterPolynomials (lowerParityFilter n t) := by
  induction b with
  | zero => simpa using mem_lowerParityFilter_of_mem_lowerFilter hH
  | succ b ih => rw [pow_succ', mul_apply_eq_comp]; exact mulGenLast_mem_lowerParityFilter ih

private theorem hdrSecondFactor_apply (s t j : ℕ) (H : CliffordPolynomial (n + 1)) :
    hdrSecondFactor n s t j H =
      hdrBeta n t j ^ ((t : ℤ) - s) • positionOuterOn (lowerIndices n) ((mulGenLast n ^ (s - t + 1)) H) +
        hdrBeta n t j ^ ((t : ℤ) - s + 1) •
          positionInnerOn (lowerIndices n) ((mulGenLast n ^ (s - t + 1)) H) := by
  rw [hdrSecondFactor, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply]

/-- The second seed `G` of `X^{s,t,m}_{k,j} H` has `#(A ∖ {m}) ≡ t + 1`. -/
private theorem hdrSecondFactor_mem_lowerParityFilter {s t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) :
    hdrSecondFactor n s t j H ∈ coordFilterPolynomials (lowerParityFilter n (t + 1)) := by
  have hP := mulGenLast_pow_mem_lowerParityFilter hH.2 (s - t + 1)
  rw [hdrSecondFactor_apply]
  exact add_mem (Submodule.smul_mem _ _ (positionOuterOn_mem_lowerParityFilter hP))
    (Submodule.smul_mem _ _ (positionInnerOn_mem_lowerParityFilter hP))

/-- **Seeds of opposite parity are orthogonal for the real pairing**. -/
private theorem seedPerp_of_lowerParity {u u' : ℕ} (huu : u % 2 ≠ u' % 2)
    {f g : CliffordPolynomial (n + 1)} (hf : f ∈ coordFilterPolynomials (lowerParityFilter n u))
    (hg : g ∈ coordFilterPolynomials (lowerParityFilter n u')) : SeedPerp n f g := by
  have hd : ∀ A, lowerParityFilter n u A → ¬ lowerParityFilter n u' A :=
    fun A h1 h2 => huu (h1.symm.trans h2)
  rintro φ hφ ψ hψ
  have hφ' : φ ∈ coordFilterPolynomials (lowerParityFilter n u) := by
    rcases hφ with rfl | rfl
    exacts [hf, mulGenLast_mem_lowerParityFilter hf]
  have hψ' : ψ ∈ coordFilterPolynomials (lowerParityFilter n u') := by
    rcases hψ with rfl | rfl
    exacts [hg, mulGenLast_mem_lowerParityFilter hg]
  exact cliffordScalarCoord_hermiteInner_eq_zero_of_disjoint hd hφ' hψ'

private theorem diracOuterOn_lower_mulGenLast (Q : CliffordPolynomial (n + 1)) :
    diracOuterOn (lowerIndices n) (mulGenLast n Q) =
      -mulGenLast n (diracOuterOn (lowerIndices n) Q) := by
  simp only [diracOuterOn, LinearMap.sum_apply, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, polyPartial_mulGenLast_apply,
    coeffOuter_mulGenLast_apply (by simpa using hi)]

private theorem diracInnerOn_lower_mulGenLast (Q : CliffordPolynomial (n + 1)) :
    diracInnerOn (lowerIndices n) (mulGenLast n Q) =
      -mulGenLast n (diracInnerOn (lowerIndices n) Q) := by
  simp only [diracInnerOn, LinearMap.sum_apply, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, polyPartial_mulGenLast_apply,
    coeffInner_mulGenLast_apply (by simpa using hi)]

/-- `∂̲ ∧` and `∂̲ •` kill `e_m^b H` for `H ∈ H^t_j(ℝ^{m−1})`. -/
private theorem diracOn_lower_mulGenLast_pow_eq_zero {t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (b : ℕ) :
    diracOuterOn (lowerIndices n) ((mulGenLast n ^ b) H) = 0 ∧
      diracInnerOn (lowerIndices n) ((mulGenLast n ^ b) H) = 0 := by
  induction b with
  | zero => simpa using diracOn_lower_eq_zero hH
  | succ b ih =>
      rw [pow_succ', mul_apply_eq_comp, diracOuterOn_lower_mulGenLast, diracInnerOn_lower_mulGenLast,
        ih.1, ih.2, map_zero, neg_zero]
      exact ⟨rfl, rfl⟩

/-- **`a (x̲ ∧ P) + b (x̲ • P)` is orthogonal for the real Gaussian pairing to every `Q`** when `∂̲ ∧`
and `∂̲ •` kill `P` and `Q`. -/
private theorem cliffordScalarCoord_hermiteInner_lowerPosition_eq_zero {P Q : CliffordPolynomial (n + 1)}
    (hP : diracOuterOn (lowerIndices n) P = 0 ∧ diracInnerOn (lowerIndices n) P = 0)
    (hQ : diracOuterOn (lowerIndices n) Q = 0 ∧ diracInnerOn (lowerIndices n) Q = 0) (a b : ℝ) :
    cliffordScalarCoord (n + 1) (hermiteInner (a • positionOuterOn (lowerIndices n) P +
      b • positionInnerOn (lowerIndices n) P) Q) = 0 := by
  rw [hermiteInner_add_left, hermiteInner_smul_left, hermiteInner_smul_left, map_add, map_smul,
    map_smul, cliffordScalarCoord_hermiteInner_positionOuterOn,
    cliffordScalarCoord_hermiteInner_positionInnerOn, hP.1, hP.2, hQ.1, hQ.2, hermiteInner_zero_left,
    hermiteInner_zero_right]
  simp

/-- The seeds over the index `j + 1`: `G` of `X^{s,t,m}_{k,j} H` against `e_m^b H'` of
`X^{s,t',m}_{k,j+1} H'`. -/
private theorem seedPerp_hdrSecondFactor {s t j t' j' b : ℕ} {H H' : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (hH' : H' ∈ lowerHodgeDeRhamSubmodule n t' j')
    {G : CliffordPolynomial (n + 1)} (hG : G = 0 ∨ G = hdrSecondFactor n s t j H) :
    SeedPerp n G ((mulGenLast n ^ b) H') := by
  rintro φ hφ ψ hψ
  have hψ' : diracOuterOn (lowerIndices n) ψ = 0 ∧ diracInnerOn (lowerIndices n) ψ = 0 := by
    rcases hψ with rfl | rfl
    · exact diracOn_lower_mulGenLast_pow_eq_zero hH' b
    · have h1 := diracOn_lower_mulGenLast_pow_eq_zero hH' (b + 1)
      rwa [pow_succ', mul_apply_eq_comp] at h1
  rcases hG with rfl | rfl
  · rcases hφ with rfl | rfl
    · rw [hermiteInner_zero_left, map_zero]
    · rw [map_zero, hermiteInner_zero_left, map_zero]
  set P := (mulGenLast n ^ (s - t + 1)) H
  have hP := diracOn_lower_mulGenLast_pow_eq_zero hH (s - t + 1)
  rcases hφ with rfl | rfl
  · rw [hdrSecondFactor_apply]
    exact cliffordScalarCoord_hermiteInner_lowerPosition_eq_zero hP hψ' _ _
  · rw [hdrSecondFactor_apply, map_add, map_smul, map_smul,
      show mulGenLast n (positionOuterOn (lowerIndices n) P) =
        -positionOuterOn (lowerIndices n) (mulGenLast n P) by rw [positionOuterOn_mulGenLast, neg_neg],
      show mulGenLast n (positionInnerOn (lowerIndices n) P) =
        -positionInnerOn (lowerIndices n) (mulGenLast n P) by rw [positionInnerOn_mulGenLast, neg_neg],
      smul_neg, smul_neg, ← neg_add, hermiteInner_neg_left, map_neg,
      cliffordScalarCoord_hermiteInner_lowerPosition_eq_zero _ hψ', neg_zero]
    have h1 := diracOn_lower_mulGenLast_pow_eq_zero hH (s - t + 1 + 1)
    rwa [pow_succ', mul_apply_eq_comp] at h1

/-! ### The orthogonality of Theorem 3 -/

/-- A summand of Theorem 3 as `X^{(k−j)}_{m,j}(e_m^{s−t} H) + c X^{(k−1−j)}_{m,j+1} G`, where
`G ∈ M_{j+1}(ℝ^{m−1}, Cl_m)` is `0` or the second factor applied to `H`. -/
private theorem hodgeDeRhamEmbeddingFactor_eq_add_seed {s t k j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (hst : t = s ∨ t + 1 = s) :
    ∃ (c : ℝ) (G : CliffordPolynomial (n + 1)), G ∈ lowerMonogenicSubmodule n (j + 1) ∧
      (G = 0 ∨ G = hdrSecondFactor n s t j H) ∧
      hodgeDeRhamEmbeddingFactor n s t k j H =
        monogenicEmbeddingFactor n j (k - j) * (mulGenLast n ^ (s - t)) H +
          c • (monogenicEmbeddingFactor n (j + 1) (k - 1 - j) * G) := by
  simp only [hodgeDeRhamEmbeddingFactor, hdrEmbeddingFactor, LinearMap.add_apply, mul_apply_eq_comp,
    monogenicEmbeddingOps, monogenicEmbeddingMap_apply]
  by_cases hc : j < k ∧ hdrAlpha n t j ≠ 0
  · refine ⟨hdrAlpha n t j, _, hdrSecondFactor_mem_lower hH hst hc.2, Or.inr rfl, ?_⟩
    simp only [hc.1, ↓reduceIte, LinearMap.smul_apply, mul_apply_eq_comp, monogenicEmbeddingMap_apply]
  · refine ⟨0, 0, Submodule.zero_mem _, Or.inl rfl, ?_⟩
    rw [zero_smul, add_zero]
    split_ifs with hj
    · rw [not_and_or, not_not] at hc
      rcases hc with hc | hc
      · exact absurd hj hc
      · rw [hc, zero_smul, LinearMap.zero_apply, add_zero]
    · rw [LinearMap.zero_apply, add_zero]

/-- Two terms `X^{(r)}_{m,i} f`, `X^{(r')}_{m,i'} g` are orthogonal for the real pairing when
`i ≠ i'` (Theorem 1), or when `i = i'` and the seeds are. -/
private theorem cliffordScalarCoord_gegenbauerInner_term_eq_zero (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    {i i' : ℕ} (r r' : ℕ) {f g : CliffordPolynomial (n + 1)} (hf : f ∈ lowerMonogenicSubmodule n i)
    (hg : g ∈ lowerMonogenicSubmodule n i') (h : i = i' → SeedPerp n f g) :
    cliffordScalarCoord (n + 1) (gegenbauerInner α (monogenicEmbeddingFactor n i r * f)
      (monogenicEmbeddingFactor n i' r' * g)) = 0 := by
  by_cases hii : i = i'
  · subst hii
    exact cliffordScalarCoord_gegenbauerInner_monogenicEmbeddingFactor_mul_eq_zero hn hα r r' hf hg
      (h rfl)
  · rw [gegenbauerInner_monogenicEmbeddingFactor_mul_eq_zero hn hα hii r r' hf hg, map_zero]

/-- **Theorem 3 of [BDeSL12] (p. 307), orthogonality**: for `m = n + 1 ≥ 2`, `α > −1`,
`t, t' ∈ {s − 1, s}`, `(j, t) ≠ (j', t')`, `H ∈ H^t_j(ℝ^{m−1})` and `H' ∈ H^{t'}_{j'}(ℝ^{m−1})`, the
summands `X^{s,t,m}_{k,j} H` and `X^{s,t',m}_{k,j'} H'` are orthogonal in `L²(B_m; (1 − |x|²)^α)` for
the real inner product: `[∫_{B_m} (X^{s,t,m}_{k,j} H)‾ X^{s,t',m}_{k,j'} H' (1 − |x|²)^α dx]₀ = 0`;
`α = 0` is `L²(B_m)`. -/
theorem cliffordScalarCoord_gegenbauerInner_hodgeDeRhamEmbeddingFactor_eq_zero (hn : 0 < n)
    {α : ℝ} (hα : -1 < α) {s t t' k j j' : ℕ} (hne : (j, t) ≠ (j', t'))
    {H H' : CliffordPolynomial (n + 1)} (hH : H ∈ lowerHodgeDeRhamSubmodule n t j)
    (hH' : H' ∈ lowerHodgeDeRhamSubmodule n t' j') (hst : t = s ∨ t + 1 = s)
    (hst' : t' = s ∨ t' + 1 = s) :
    cliffordScalarCoord (n + 1) (gegenbauerInner α (hodgeDeRhamEmbeddingFactor n s t k j H)
      (hodgeDeRhamEmbeddingFactor n s t' k j' H')) = 0 := by
  obtain ⟨c, G, hGm, hG, e⟩ := hodgeDeRhamEmbeddingFactor_eq_add_seed (k := k) hH hst
  obtain ⟨c', G', hGm', hG', e'⟩ := hodgeDeRhamEmbeddingFactor_eq_add_seed (k := k) hH' hst'
  have hQ := mulGenLast_pow_mem_lowerMonogenic (s - t) hH.1
  have hQ' := mulGenLast_pow_mem_lowerMonogenic (s - t') hH'.1
  have hpar : j = j' → t % 2 ≠ t' % 2 := by
    rintro rfl
    have : t ≠ t' := fun h => hne (by rw [h])
    omega
  have hn' : 0 < n + 1 := Nat.succ_pos n
  have h1 := cliffordScalarCoord_gegenbauerInner_term_eq_zero hn hα (k - j) (k - j') hQ hQ'
    fun hjj => seedPerp_of_lowerParity (hpar hjj) (mulGenLast_pow_mem_lowerParityFilter hH.2 _)
      (mulGenLast_pow_mem_lowerParityFilter hH'.2 _)
  have h2 := cliffordScalarCoord_gegenbauerInner_term_eq_zero hn hα (k - j) (k - 1 - j') hQ hGm'
    fun _ => (seedPerp_hdrSecondFactor (b := s - t) hH' hH hG').symm
  have h3 := cliffordScalarCoord_gegenbauerInner_term_eq_zero hn hα (k - 1 - j) (k - j') hGm hQ'
    fun _ => seedPerp_hdrSecondFactor (b := s - t') hH hH' hG
  have hGp : G ∈ coordFilterPolynomials (lowerParityFilter n (t + 1)) := by
    rcases hG with rfl | rfl
    exacts [Submodule.zero_mem _, hdrSecondFactor_mem_lowerParityFilter hH]
  have hGp' : G' ∈ coordFilterPolynomials (lowerParityFilter n (t' + 1)) := by
    rcases hG' with rfl | rfl
    exacts [Submodule.zero_mem _, hdrSecondFactor_mem_lowerParityFilter hH']
  have h4 := cliffordScalarCoord_gegenbauerInner_term_eq_zero hn hα (k - 1 - j) (k - 1 - j') hGm hGm'
    fun hjj => seedPerp_of_lowerParity (u := t + 1) (u' := t' + 1)
      (by have := hpar (by omega); omega) hGp hGp'
  rw [e, e', gegenbauerInner_add_left hn' hα, gegenbauerInner_add_right hn' hα,
    gegenbauerInner_add_right hn' hα]
  simp only [gegenbauerInner_smul_left, gegenbauerInner_smul_right, map_add, map_smul, h1, h2, h3, h4,
    smul_zero, add_zero]

end Branch

end CliffordAnalysis

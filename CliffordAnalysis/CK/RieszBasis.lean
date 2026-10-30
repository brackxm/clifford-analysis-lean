/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FueterExpansion
public import CliffordAnalysis.CK.Gegenbauer
public import CliffordAnalysis.CK.ParavectorExtension
public import CliffordAnalysis.Polynomial.HomogeneousDimension
public import CliffordAnalysis.Scalar.HarmonicDimension

/-!
# Bases of the Riesz system

The paravector-valued homogeneous monogenics of degree `k` on `ℝ^{n+1}` — the homogeneous
polynomial solutions of the Riesz system, `CK/RieszSystem.lean` — have the basis

`B_k ∪ ∂₀ B_{k+1} = {V_α : |α| = k} ∪ {∂₀ V_β : |β| = k + 1}`,

`V_α = CK(x^α)` the Fueter polynomials (`rieszBasis`, [Del07, Theorem 3.4, p. 1057]), and their
harmonic potentials — the solid harmonics `H` of degree `k + 1` with `D̄ H = V_α`, resp. `∂₀ V_β` —
are a basis of the solid harmonics `H(ℝ^{n+1}; k + 1)` (`rieszHarmonicBasis`,
`ckConjugateDirac_rieszHarmonicBasis`, [Del07, Theorem 3.5, pp. 1057–1058]).  Both need `0 < n`.

## The argument

* **Dimension** [Del07, (2.1), (3.7)]: `D̄` is an isomorphism from `H(ℝ^{n+1}; k + 1)` onto the
  paravector monogenics of degree `k` (`solidHarmonicEquivParavectorMonogenic`); renaming the
  variables `Option (Fin n) ≃ Fin (n + 1)` identifies the solid harmonics with
  `scalarHarmonicSubmodule (n + 1)` (`map_solidHarmonicSubmodule`), whose dimension
  `C(n + k + 1, k + 1) − C(n + k − 1, k − 1)` is `K(n, k) + K(n, k + 1)` by Pascal's rule
  (`finrank_paravectorMonogenicSubmodule`).
* **Membership**: `V_α` is paravector-valued (`CK/ParavectorExtension.lean`), with homogeneous
  coordinates (`ckCoord_mem_homogeneousSubmodule`); `∂₀` acts componentwise and
  `∂₀ CK(f) = −CK(D f)` is monogenic.
* **Independence** [Del07, Lemmas 3.1, 3.3]: on `x₀ = 0` the family is `x^α` and `−∇ x^β`; the
  scalar coordinate gives `∑ a_α x^α = 0`, the vector coordinates `∇ ∑ b_β x^β = 0`, and a
  homogeneous polynomial of positive degree with zero gradient vanishes (Euler)
  (`linearIndependent_rieszFamily`).

The basis is built on the solid-harmonic side, where the instances are cheap, and carried across
by `D̄`.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### The dimension count -/

/-- The variables of `ℝ^{n+1}` in the two models, `Option (Fin n) ≃ Fin (n + 1)`. -/
def ckVariableEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) :=
  (_root_.finSuccEquiv n).symm

/-- Renaming the CK variables turns `∑ᵥ ∂ᵥ² H` into the Laplacian of `ℝ^{n+1}`. -/
theorem scalarLaplacian_rename_ckVariableEquiv (H : MvPolynomial (Option (Fin n)) ℝ) :
    scalarLaplacian (rename (ckVariableEquiv n) H) =
      rename (ckVariableEquiv n) (∑ v, pderiv v (pderiv v H)) := by
  rw [scalarLaplacian_apply, map_sum, ← (ckVariableEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pderiv_rename (ckVariableEquiv n).injective, pderiv_rename (ckVariableEquiv n).injective]

/-- The solid harmonics of degree `d` in the CK variables are the harmonics of `ℝ^{n+1}`,
renamed. -/
theorem map_solidHarmonicSubmodule (d : ℕ) :
    (solidHarmonicSubmodule n d).map
        (renameEquiv ℝ (ckVariableEquiv n)).toLinearEquiv.toLinearMap =
      scalarHarmonicSubmodule (n + 1) d := by
  ext Q
  rw [Submodule.mem_map_equiv, mem_solidHarmonicSubmodule, scalarHarmonicSubmodule,
    Submodule.mem_inf, mem_homogeneousSubmodule, LinearMap.mem_ker]
  obtain ⟨H, rfl⟩ : ∃ H, rename (ckVariableEquiv n) H = Q :=
    ⟨rename (ckVariableEquiv n).symm Q, by
      rw [rename_rename, Equiv.self_comp_symm, rename_id]; rfl⟩
  have hH : (renameEquiv ℝ (ckVariableEquiv n)).toLinearEquiv.symm
      (rename (ckVariableEquiv n) H) = H := by
    change rename (ckVariableEquiv n).symm (rename (ckVariableEquiv n) H) = H
    rw [rename_rename, Equiv.symm_comp_self, rename_id]; rfl
  rw [hH, scalarLaplacian_rename_ckVariableEquiv,
    map_eq_zero_iff _ (rename_injective _ (ckVariableEquiv n).injective)]
  refine and_congr ⟨fun h => h.rename_isHomogeneous, fun h => ?_⟩ Iff.rfl
  have := h.rename_isHomogeneous (f := (ckVariableEquiv n).symm)
  rwa [rename_rename, Equiv.symm_comp_self, rename_id] at this

/-- `dim H(ℝ^{n+1}; d)`, read in the CK variables. -/
theorem finrank_solidHarmonicSubmodule (d : ℕ) :
    Module.finrank ℝ (solidHarmonicSubmodule n d) =
      Module.finrank ℝ (scalarHarmonicSubmodule (n + 1) d) := by
  rw [← map_solidHarmonicSubmodule, LinearEquiv.finrank_map_eq]

/-- **The dimension count** [Del07, (2.1), (3.7)]: the paravector-valued homogeneous monogenics of
degree `k` have dimension `N(n + 1, k + 1) = K(n, k) + K(n, k + 1)`, `K(n, k) = C(n + k − 1, k)`
the number of exponents `α ∈ ℕⁿ` with `|α| = k`. -/
theorem finrank_paravectorMonogenicSubmodule (k : ℕ) :
    Module.finrank ℝ (paravectorMonogenicSubmodule n k) =
      Nat.card (HomogeneousExponent n k) + Nat.card (HomogeneousExponent n (k + 1)) := by
  rw [← (solidHarmonicEquivParavectorMonogenic n k).finrank_eq, finrank_solidHarmonicSubmodule,
    natCard_homogeneousExponent, natCard_homogeneousExponent]
  rcases k with _ | d
  · rw [finrank_scalarHarmonic_degree_one (Nat.succ_pos n)]
    simp [Nat.add_comm]
  · rw [finrank_scalarHarmonic_closedForm (Nat.succ_pos n) d,
      show n + 1 + d + 1 = n + d + 1 + 1 by omega, show n + 1 + d - 1 = n + d by omega,
      show n + (d + 1) - 1 = n + d by omega, show n + (d + 1 + 1) - 1 = n + d + 1 by omega,
      Nat.choose_succ_succ (n + d + 1) (d + 1), Nat.choose_succ_succ (n + d) d]
    simp only [Nat.succ_eq_add_one]
    omega

/-! ### The Fueter polynomials and their `x₀`-derivatives are paravector monogenics -/

/-- The Clifford coordinates of a homogeneous CK polynomial are homogeneous. -/
theorem ckCoord_mem_homogeneousSubmodule {d : ℕ} {F : CKPolynomial n}
    (hF : F ∈ homogeneousCKSubmodule n d) (S : Finset (Fin n)) :
    ckCoord S F ∈ homogeneousSubmodule (Option (Fin n)) ℝ d := by
  obtain ⟨x, rfl⟩ := hF
  induction x using TensorProduct.inductionOn with
  | tmul a h =>
      change ckCoord S (CKPolynomial.tmul a (h : MvPolynomial (Option (Fin n)) ℝ)) ∈ _
      rw [ckCoord_tmul]
      exact Submodule.smul_mem _ _ h.2
  | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy

/-- `V_α`, `|α| = k`, is a paravector-valued homogeneous monogenic of degree `k`
[Del07, p. 1054]. -/
theorem ckFueterMonomial_one_mem_paravectorMonogenicSubmodule {k : ℕ}
    (α : HomogeneousExponent n k) :
    ckFueterMonomial 1 α.1 ∈ paravectorMonogenicSubmodule n k := by
  obtain ⟨F, hF⟩ := exists_ckFueterMonomial_one_eq_ckParavectorField α.1
  have hhom := ckFueterMonomial_mem_homogeneous 1 α.1
  rw [α.2] at hhom
  rw [mem_paravectorMonogenicSubmodule]
  refine ⟨⟨F, fun v => ?_, hF.symm⟩, ckDirac_ckFueterMonomial 1 α.1⟩
  rcases v with _ | j
  · have := ckCoord_mem_homogeneousSubmodule hhom ∅
    rwa [hF, ckCoord_empty_ckParavectorField, mem_homogeneousSubmodule] at this
  · have := ckCoord_mem_homogeneousSubmodule hhom {j}
    rwa [hF, ckCoord_singleton_ckParavectorField, mem_homogeneousSubmodule] at this

/-- `∂₀` acts on a paravector field componentwise. -/
theorem ckTimeDerivative_ckParavectorField (F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    ckTimeDerivative (ckParavectorField F) = ckParavectorField fun v => pderiv none (F v) := by
  simp only [ckParavectorField, CKPolynomial.ofMvPolynomial, map_add, map_sum,
    ckTimeDerivative_tmul]

/-- `∂₀ V_β`, `|β| = k + 1`, is a paravector-valued homogeneous monogenic of degree `k`
[Del07, Lemma 3.3, p. 1056]. -/
theorem ckTimeDerivative_ckFueterMonomial_one_mem_paravectorMonogenicSubmodule {k : ℕ}
    (β : HomogeneousExponent n (k + 1)) :
    ckTimeDerivative (ckFueterMonomial 1 β.1) ∈ paravectorMonogenicSubmodule n k := by
  obtain ⟨⟨F, hF, hFV⟩, -⟩ :=
    mem_paravectorMonogenicSubmodule.mp (ckFueterMonomial_one_mem_paravectorMonogenicSubmodule β)
  rw [mem_paravectorMonogenicSubmodule]
  refine ⟨⟨fun v => pderiv none (F v), fun v => by simpa using (hF v).pderiv (i := none), ?_⟩, ?_⟩
  · rw [← hFV, ckTimeDerivative_ckParavectorField]
  · have h := ckDirac_ckExtension (polynomialDirac (CliffordPolynomial.tmul 1 (monomial β.1 1)))
    rw [ckFueterMonomial, ckTimeDerivative_ckExtension]
    rw [ckDirac] at h ⊢
    rw [map_neg, ckSpatialDirac_neg, ← neg_add, h, neg_zero]

/-! ### [Del07, Theorem 3.4]: `B_k ∪ ∂₀ B_{k+1}` is a basis -/

/-- The family `B_k ∪ ∂₀ B_{k+1}`: `V_α`, `|α| = k`, and `∂₀ V_β`, `|β| = k + 1`. -/
def rieszFamily (n k : ℕ) :
    HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1) → paravectorMonogenicSubmodule n k :=
  Sum.elim
    (fun α => ⟨ckFueterMonomial 1 α.1, ckFueterMonomial_one_mem_paravectorMonogenicSubmodule α⟩)
    fun β => ⟨ckTimeDerivative (ckFueterMonomial 1 β.1),
      ckTimeDerivative_ckFueterMonomial_one_mem_paravectorMonogenicSubmodule β⟩

/-- The boundary value of `V_α`, lifted to `ℝ^{n+1}`: the real field `x^α`. -/
theorem ckBoundaryLift_ckBoundaryEval_ckFueterMonomial_one (α : Fin n →₀ ℕ) :
    ckBoundaryLift (ckBoundaryEval (ckFueterMonomial 1 α)) =
      ckParavectorField fun o => o.elim (rename (fun i : Fin n => some i) (monomial α 1))
        fun _ => 0 := by
  rw [ckFueterMonomial, ckBoundaryEval_ckExtension, ckBoundaryLift_tmul]
  simp [ckParavectorField, CKPolynomial.ofMvPolynomial, CKPolynomial.tmul]

/-- The boundary value of `∂₀ V_β`, lifted to `ℝ^{n+1}`: the vector field `−∇ x^β`. -/
theorem ckBoundaryLift_ckBoundaryEval_ckTimeDerivative_ckFueterMonomial_one (β : Fin n →₀ ℕ) :
    ckBoundaryLift (ckBoundaryEval (ckTimeDerivative (ckFueterMonomial 1 β))) =
      ckParavectorField fun o => o.elim 0
        fun j => -rename (fun i : Fin n => some i) (pderiv j (monomial β 1)) := by
  rw [ckFueterMonomial, ckTimeDerivative_ckExtension, map_neg, ckBoundaryEval_ckExtension,
    show CliffordPolynomial.tmul 1 (monomial β 1) =
      CliffordPolynomial.ofMvPolynomial (monomial β (1 : ℝ)) from rfl,
    polynomialDirac_ofMvPolynomial, map_neg, map_sum]
  simp only [ckBoundaryLift_tmul, ckParavectorField, Option.elim, CKPolynomial.ofMvPolynomial,
    CKPolynomial.tmul, TensorProduct.tmul_zero, zero_add, TensorProduct.tmul_neg,
    Finset.sum_neg_distrib]

/-- **[Del07, Lemma 3.1, Lemma 3.3 and Theorem 3.4], independence**: the `V_α`, `|α| = k`, and
the `∂₀ V_β`, `|β| = k + 1`, are linearly independent.  On `x₀ = 0` the family is
`x^α` and `−∇ x^β`: the scalar part forces `∑ a_α x^α = 0`, the vector part `∇ ∑ b_β x^β = 0`. -/
theorem linearIndependent_rieszFamily (k : ℕ) :
    LinearIndependent ℝ fun i => (rieszFamily n k i : CKPolynomial n) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin n) ℝ,
      P = ∑ α : HomogeneousExponent n k, g (Sum.inl α) • monomial α.1 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin n) ℝ,
      Q = ∑ β : HomogeneousExponent n (k + 1), g (Sum.inr β) • monomial β.1 1 := ⟨_, rfl⟩
  have h0 := congrArg (fun F => ckBoundaryLift (ckBoundaryEval F)) hg
  simp only [Fintype.sum_sum_type, map_add, map_sum, LinearMap.map_smul_of_tower, map_zero,
    rieszFamily, Sum.elim_inl, Sum.elim_inr,
    ckBoundaryLift_ckBoundaryEval_ckFueterMonomial_one,
    ckBoundaryLift_ckBoundaryEval_ckTimeDerivative_ckFueterMonomial_one] at h0
  have hscalar := congrArg (ckCoord ∅) h0
  have hvector := fun j : Fin n => congrArg (ckCoord {j}) h0
  simp only [map_add, map_sum, map_smul, ckCoord_empty_ckParavectorField,
    ckCoord_singleton_ckParavectorField, Option.elim, smul_zero, Finset.sum_const_zero, add_zero,
    zero_add, map_zero] at hscalar hvector
  have hrename : Function.Injective (rename (fun i : Fin n => (some i : Option (Fin n)))
      : MvPolynomial (Fin n) ℝ → MvPolynomial (Option (Fin n)) ℝ) :=
    rename_injective _ (Option.some_injective _)
  have hP0 : P = 0 := by
    apply hrename
    rw [map_zero, hP, map_sum, ← hscalar]
    simp only [map_smul]
  have hQ0 : Q = 0 := by
    have hgrad : ∀ j, pderiv j Q = 0 := by
      intro j
      apply hrename
      rw [map_zero, hQ, map_sum, map_sum, ← neg_eq_zero, ← hvector j, ← Finset.sum_neg_distrib]
      simp only [Derivation.map_smul, map_smul, smul_neg]
    have hQhom : Q.IsHomogeneous (k + 1) := by
      rw [← mem_homogeneousSubmodule, hQ]
      exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _
        ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial 1 β.2))
    have hE := hQhom.sum_X_mul_pderiv
    simp only [hgrad, mul_zero, Finset.sum_const_zero] at hE
    exact (smul_eq_zero.mp hE.symm).resolve_left (Nat.succ_ne_zero k)
  rintro (α | β)
  · have := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff α.1) hP0
    simp only [hP, MvPolynomial.coeff_sum] at this
    simpa [MvPolynomial.coeff_monomial, Subtype.val_inj] using this
  · have := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff β.1) hQ0
    simp only [hQ, MvPolynomial.coeff_sum] at this
    simpa [MvPolynomial.coeff_monomial, Subtype.val_inj] using this

/-- The harmonic potentials of the family: `H` with `D̄ H = V_α`, resp. `∂₀ V_β`. -/
def rieszPotentialFamily (n k : ℕ) :
    HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1) → solidHarmonicSubmodule n (k + 1) :=
  fun i => (solidHarmonicEquivParavectorMonogenic n k).symm (rieszFamily n k i)

theorem linearIndependent_rieszPotentialFamily (k : ℕ) :
    LinearIndependent ℝ (rieszPotentialFamily n k) := by
  refine LinearIndependent.of_comp ((paravectorMonogenicSubmodule n k).subtype ∘ₗ
    (solidHarmonicEquivParavectorMonogenic n k).toLinearMap) ?_
  convert linearIndependent_rieszFamily (n := n) k using 1
  funext i
  simp [rieszPotentialFamily]

/-- For `0 < n` the index set is nonempty: `x₁ᵏ`. -/
theorem nonempty_rieszIndex {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nonempty (HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1)) :=
  ⟨Sum.inl (⟨Finsupp.single (⟨0, hn⟩ : Fin n) k, Finsupp.degree_single _ _⟩ :
    HomogeneousExponent n k)⟩

/-- **[Del07, Theorem 3.5]**: for `0 < n`, the harmonic potentials of `V_α`, `|α| = k`, and of
`∂₀ V_β`, `|β| = k + 1` — the solid harmonics `H` of degree `k + 1` with `D̄ H` the given
monogenic — are a basis of the solid harmonics of degree `k + 1` in `n + 1` variables. -/
def rieszHarmonicBasis {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Module.Basis (HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1)) ℝ
      (solidHarmonicSubmodule n (k + 1)) :=
  haveI := nonempty_rieszIndex hn k
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_rieszPotentialFamily k) (by
    rw [(solidHarmonicEquivParavectorMonogenic n k).finrank_eq,
      finrank_paravectorMonogenicSubmodule, Fintype.card_sum, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card])

theorem rieszHarmonicBasis_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (i) :
    rieszHarmonicBasis hn k i = rieszPotentialFamily n k i := by
  have := nonempty_rieszIndex hn k
  rw [rieszHarmonicBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The potentials: `D̄` of the `i`-th harmonic basis vector is `V_α`, resp. `∂₀ V_β`. -/
theorem ckConjugateDirac_rieszHarmonicBasis {n : ℕ} (hn : 0 < n) (k : ℕ) (i) :
    ckConjugateDirac (CKPolynomial.ofMvPolynomial (rieszHarmonicBasis hn k i : _)) =
      (rieszFamily n k i : CKPolynomial n) := by
  rw [← solidHarmonicEquivParavectorMonogenic_apply, rieszHarmonicBasis_apply,
    rieszPotentialFamily, LinearEquiv.apply_symm_apply]

/-- **[Del07, Theorem 3.4]**: for `0 < n`, `B_k ∪ ∂₀ B_{k+1}` — the Fueter polynomials `V_α`,
`|α| = k`, and the `∂₀ V_β`, `|β| = k + 1` — is a real basis of the paravector-valued homogeneous
monogenics of degree `k`. -/
def rieszBasis {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Module.Basis (HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1)) ℝ
      (paravectorMonogenicSubmodule n k) :=
  (rieszHarmonicBasis hn k).map (solidHarmonicEquivParavectorMonogenic n k)

theorem rieszBasis_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (i) :
    rieszBasis hn k i = rieszFamily n k i := by
  rw [rieszBasis, Module.Basis.map_apply, rieszHarmonicBasis_apply, rieszPotentialFamily,
    LinearEquiv.apply_symm_apply]

end CliffordAnalysis

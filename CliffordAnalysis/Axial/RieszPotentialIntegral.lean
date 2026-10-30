/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.RealizationIntertwining
public import CliffordAnalysis.CK.RieszPotentialClosedForm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Riesz bases of [Del07, §3] as printed, and the potential as an integral

`CK/RieszBasis.lean` proves [Del07, Theorems 3.4–3.5] with the second family `∂₀ V_β`, and
`CK/RieszPotentialClosedForm.lean` gives the potential `H̃_α` of `V_α` in the closed form (3.5).
Here the remaining statements of [Del07, §3, pp. 1054–1058] about these objects:

* `eval_rieszPotentialFamily_inl_eq_integral` — (3.3), p. 1054: the harmonic potential of `V_α`
  is the integral of the scalar part `u_α = [V_α]₀` in `x₀`,
  `H̃_α(x₀, x) = ∫₀^{x₀} u_α(t, x) dt`;
* `linearIndependent_rieszPotentialClosedForm` — Corollary 3.2, p. 1056: the `H̃_α`, `|α| = k`,
  are linearly independent;
* `ckConjugateDirac_eq_two_smul_ckTimeDerivative` — the first line of the proof of Lemma 3.3,
  p. 1056: `D̄ V_β = 2 ∂₀ V_β`, for every CK-monogenic polynomial;
* `linearIndependent_ckConjugateDirac_ckFueterMonomial` — Lemma 3.3, p. 1056: the `D̄ V_β`,
  `|β| = k + 1`, are linearly independent;
* `rieszPrintedBasis` — Theorem 3.4, p. 1057, as printed: `B_k ∪ D̄ B_{k+1}` is a basis of the
  paravector-valued homogeneous monogenics of degree `k`;
* `ckConjugateDirac_two_smul_ckCoord_empty` — p. 1057: `H*_β = 2 u_β` is the harmonic potential
  of `D̄ V_β`;
* `rieszHarmonicBasis_apply_closedForm` — Theorem 3.5, pp. 1057–1058, explicitly: the basis
  vectors of `rieszHarmonicBasis` are `H̃_α` and `∂₀ H̃_β = u_β`;
* `ckCoord_singleton_ckFueterMonomial_add_single` — Remark 3, p. 1058, the displayed identity:
  the `e_l`-coordinate of `V_{α+e_l}` is `−(α_l + 1) ∑ⱼ x₀^{2j+1}/(2j+1)! (−Δ_x)ʲ x^α`;
* `planeRieszBasis` — Remark 3, p. 1058, the plane: `Re z₁^{k+1}`, `Re(z₁^{k+1} ē₀ e₁)` are a
  basis of the solid harmonics of degree `k + 1` in two variables, `z₁ = x₁ − x₀ e₁` the Fueter
  variable (`V_{k+1} = z₁^{k+1}`, `ckFueterVariable_pow_eq_ckFueterMonomial`).

The source's `Re(V ē₀ e_l)` is this library's `−[V]_{l}` (`CK/RieszPotential.lean`), whence the
sign in the last item. Differentiation along the `x₀`-line is `mvPolynomial_hasDerivAt_update`
(`Smooth/PolynomialRealization.lean`).

## The argument

(3.3) is the fundamental theorem of calculus along the `x₀`-line: `∂₀ H̃_α = u_α`
(`pderiv_none_rieszPotentialClosedForm`) and `H̃_α` vanishes at `x₀ = 0`, every term carrying an
odd power of `x₀`. For a monogenic `F`, `D F = 0` gives `D̲ F = −∂₀ F`, so
`D̄ F = ∂₀ F − D̲ F = 2 ∂₀ F`; the printed bases are `rieszBasis` and `rieszHarmonicBasis` with the
second family rescaled by the unit `2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### (3.3): the potential as an integral -/

/-- `H̃_α` vanishes at `x₀ = 0`. -/
theorem eval_update_none_zero_rieszPotentialClosedForm (k : ℕ) (α : Fin n →₀ ℕ)
    (y : Option (Fin n) → ℝ) :
    eval (Function.update y none 0) (rieszPotentialClosedForm k α) = 0 := by
  rw [rieszPotentialClosedForm, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp

/-- A real polynomial is continuous along the `x₀`-line. -/
theorem continuous_eval_update_none (p : MvPolynomial (Option (Fin n)) ℝ)
    (y : Option (Fin n) → ℝ) :
    Continuous fun t : ℝ => eval (Function.update y none t) p := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h := (mvPolynomial_hasDerivAt_update p none (Function.update y none t)).continuousAt
  simpa only [Function.update_idem, Function.update_self] using h

/-- **[Del07, (3.3), p. 1054], for the closed form**:
`H̃_α(x₀, x) = ∫₀^{x₀} u_α(t, x) dt`, with `u_α = ∑ₗ t^{2l}/(2l)! (−Δ_x)ˡ x^α`. -/
theorem eval_rieszPotentialClosedForm_eq_integral (k : ℕ) (α : Fin n →₀ ℕ)
    (y : Option (Fin n) → ℝ) :
    eval y (rieszPotentialClosedForm k α) =
      ∫ t in (0 : ℝ)..y none, eval (Function.update y none t) (rieszScalarClosedForm k α) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (y none), HasDerivAt
      (fun t : ℝ => eval (Function.update y none t) (rieszPotentialClosedForm k α))
      (eval (Function.update y none t) (rieszScalarClosedForm k α)) t := by
    intro t _
    have h := mvPolynomial_hasDerivAt_update (rieszPotentialClosedForm k α) none
      (Function.update y none t)
    simpa only [Function.update_idem, Function.update_self,
      pderiv_none_rieszPotentialClosedForm] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_eval_update_none _ y).intervalIntegrable _ _),
    eval_update_none_zero_rieszPotentialClosedForm, sub_zero, Function.update_eq_self]

/-- **[Del07, (3.3), p. 1054]**: the harmonic potential `H̃_α` of `V_α`, `|α| = k` — the solid
harmonic of degree `k + 1` with `D̄ H̃_α = V_α` — is the integral in `x₀` of the scalar part
`u_α = [V_α]₀`: `H̃_α(x₀, x) = ∫₀^{x₀} u_α(t, x) dt`. -/
theorem eval_rieszPotentialFamily_inl_eq_integral {k : ℕ} (α : HomogeneousExponent n k)
    (y : Option (Fin n) → ℝ) :
    eval y (rieszPotentialFamily n k (Sum.inl α) : MvPolynomial (Option (Fin n)) ℝ) =
      ∫ t in (0 : ℝ)..y none,
        eval (Function.update y none t) (ckCoord ∅ (ckFueterMonomial 1 α.1)) := by
  rw [rieszPotentialFamily_inl_eq_closedForm, ckCoord_empty_ckFueterMonomial,
    eval_rieszPotentialClosedForm_eq_integral]

/-! ### Corollary 3.2 -/

/-- **[Del07, Corollary 3.2, p. 1056]**: the harmonic potentials `H̃_α`, `|α| = k`, of the Fueter
polynomials are linearly independent. -/
theorem linearIndependent_rieszPotentialClosedForm (k : ℕ) :
    LinearIndependent ℝ fun α : HomogeneousExponent n k => rieszPotentialClosedForm k α.1 := by
  have h := ((linearIndependent_rieszPotentialFamily (n := n) k).comp Sum.inl
    Sum.inl_injective).map' (solidHarmonicSubmodule n (k + 1)).subtype
      (Submodule.ker_subtype _)
  convert h using 1
  funext α
  exact (rieszPotentialFamily_inl_eq_closedForm α).symm

/-! ### `D̄ V_β = 2 ∂₀ V_β` and the printed Theorem 3.4 -/

/-- **[Del07, proof of Lemma 3.3, p. 1056]**: on a CK-monogenic polynomial, `D̄ F = 2 ∂₀ F`. -/
theorem ckConjugateDirac_eq_two_smul_ckTimeDerivative {F : CKPolynomial n} (hF : ckDirac F = 0) :
    ckConjugateDirac F = (2 : ℝ) • ckTimeDerivative F := by
  rw [ckConjugateDirac, eq_neg_of_add_eq_zero_right hF, sub_neg_eq_add, two_smul]

/-- `D̄ V_β = 2 ∂₀ V_β` [Del07, p. 1056]. -/
theorem ckConjugateDirac_ckFueterMonomial (β : Fin n →₀ ℕ) :
    ckConjugateDirac (ckFueterMonomial 1 β) = (2 : ℝ) • ckTimeDerivative (ckFueterMonomial 1 β) :=
  ckConjugateDirac_eq_two_smul_ckTimeDerivative (ckDirac_ckFueterMonomial 1 β)

/-- The rescaling `1` on `B_k` and `2` on `∂₀ B_{k+1}`, from `∂₀ V_β` to `D̄ V_β = 2 ∂₀ V_β`. -/
def rieszPrintedUnit (n k : ℕ) : HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1) → ℝˣ :=
  Sum.elim (fun _ => 1) fun _ => Units.mk0 2 two_ne_zero

/-- **[Del07, Theorem 3.4, p. 1057], as printed**: for `0 < n`, `B_k ∪ D̄ B_{k+1}` — the Fueter
polynomials `V_α`, `|α| = k`, and the `D̄ V_β`, `|β| = k + 1` — is a real basis of the
paravector-valued homogeneous monogenics of degree `k`. -/
def rieszPrintedBasis {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Module.Basis (HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1)) ℝ
      (paravectorMonogenicSubmodule n k) :=
  (rieszBasis hn k).unitsSMul (rieszPrintedUnit n k)

theorem rieszPrintedBasis_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (i) :
    (rieszPrintedBasis hn k i : CKPolynomial n) =
      Sum.elim (fun α : HomogeneousExponent n k => ckFueterMonomial 1 α.1)
        (fun β : HomogeneousExponent n (k + 1) => ckConjugateDirac (ckFueterMonomial 1 β.1)) i := by
  rw [rieszPrintedBasis, Module.Basis.unitsSMul_apply, Submodule.coe_smul_of_tower,
    rieszBasis_apply]
  rcases i with α | β
  · simp [rieszPrintedUnit, rieszFamily]
  · simp [rieszPrintedUnit, rieszFamily, ckConjugateDirac_ckFueterMonomial]

/-- **[Del07, Lemma 3.3], p. 1056**: the `D̄ V_β = 2 ∂₀ V_β`, `|β| = k + 1`, are linearly
independent. -/
theorem linearIndependent_ckConjugateDirac_ckFueterMonomial (k : ℕ) :
    LinearIndependent ℝ fun β : HomogeneousExponent n (k + 1) =>
      ckConjugateDirac (ckFueterMonomial 1 β.1) := by
  have h := ((linearIndependent_rieszFamily (n := n) k).comp Sum.inr Sum.inr_injective).units_smul
    fun _ => Units.mk0 (2 : ℝ) two_ne_zero
  convert h using 1
  funext β
  exact ckConjugateDirac_ckFueterMonomial β.1

/-! ### Theorem 3.5 explicitly -/

/-- **[Del07, p. 1057]**: `H*_β = 2 u_β`, twice the scalar part of `V_β`, is the harmonic potential
of `D̄ V_β`: it is a solid harmonic of degree `k + 1` with `D̄ H*_β = D̄ V_β`. -/
theorem ckConjugateDirac_two_smul_ckCoord_empty {k : ℕ} (β : HomogeneousExponent n (k + 1)) :
    (2 : ℝ) • ckCoord ∅ (ckFueterMonomial 1 β.1) ∈ solidHarmonicSubmodule n (k + 1) ∧
      ckConjugateDirac (CKPolynomial.ofMvPolynomial ((2 : ℝ) • ckCoord ∅ (ckFueterMonomial 1 β.1)))
        = ckConjugateDirac (ckFueterMonomial 1 β.1) := by
  have hmem := (rieszPotentialFamily n k (Sum.inr β)).2
  rw [rieszPotentialFamily_inr] at hmem
  refine ⟨Submodule.smul_mem _ _ hmem, ?_⟩
  have hD : ckConjugateDirac (CKPolynomial.ofMvPolynomial (ckCoord ∅ (ckFueterMonomial 1 β.1))) =
      ckTimeDerivative (ckFueterMonomial 1 β.1) := by
    rw [← rieszPotentialFamily_inr, ← solidHarmonicEquivParavectorMonogenic_apply,
      rieszPotentialFamily, LinearEquiv.apply_symm_apply]
    rfl
  rw [← ckConjugateDiracScalarLinearMap_apply, map_smul, ckConjugateDiracScalarLinearMap_apply, hD,
    ckConjugateDirac_ckFueterMonomial]

/-- **[Del07, Theorem 3.5, pp. 1057–1058], explicitly**: for `0 < n`, the basis
`rieszHarmonicBasis` of the solid harmonics of degree `k + 1` is
`(H̃_α, ∂₀ H̃_β : |α| = k, |β| = k + 1)`, with `H̃_α` the closed form (3.5). -/
theorem rieszHarmonicBasis_apply_closedForm {n : ℕ} (hn : 0 < n) (k : ℕ) (i) :
    (rieszHarmonicBasis hn k i : MvPolynomial (Option (Fin n)) ℝ) =
      Sum.elim (fun α : HomogeneousExponent n k => rieszPotentialClosedForm k α.1)
        (fun β : HomogeneousExponent n (k + 1) =>
          pderiv none (rieszPotentialClosedForm (k + 1) β.1)) i := by
  rw [rieszHarmonicBasis_apply]
  rcases i with α | β
  · exact rieszPotentialFamily_inl_eq_closedForm α
  · rw [rieszPotentialFamily_inr, ckCoord_empty_ckFueterMonomial]
    exact (pderiv_none_rieszPotentialClosedForm _ _).symm

/-! ### Remark 3 -/

/-- **[Del07, Remark 3, p. 1058]**: for `|α| = k`, the `e_l`-coordinate of `V_{α+e_l}` is
`−(α_l + 1) H̃_α = −(α_l + 1) ∑ⱼ x₀^{2j+1}/(2j+1)! (−Δ_x)ʲ x^α`; the source's
`Re(V_{α+e_l} ē₀ e_l)` is `−[V_{α+e_l}]_{l}`. -/
theorem ckCoord_singleton_ckFueterMonomial_add_single {k : ℕ} (α : HomogeneousExponent n k)
    (l : Fin n) :
    ckCoord {l} (ckFueterMonomial 1 (α.1 + Finsupp.single l 1)) =
      -((α.1 l : ℝ) + 1) • rieszPotentialClosedForm k α.1 := by
  have h := rieszPotentialFamily_inl α l
  rw [rieszPotentialFamily_inl_eq_closedForm] at h
  have hpos : (α.1 l : ℝ) + 1 ≠ 0 := by positivity
  rw [h, smul_smul, neg_mul_neg, mul_inv_cancel₀ hpos, one_smul]

/-! ### Remark 3 in the plane -/

/-- In one spatial variable the only exponent of degree `k` is `k`. -/
theorem HomogeneousExponent.eq_single_of_fin_one {k : ℕ} (α : HomogeneousExponent 1 k) :
    α.1 = Finsupp.single 0 k := by
  have h := α.2
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at h
  refine Finsupp.ext fun i => ?_
  fin_cases i
  simp [h]

instance (k : ℕ) : Unique (HomogeneousExponent 1 k) where
  default := ⟨Finsupp.single 0 k, Finsupp.degree_single _ _⟩
  uniq α := Subtype.ext α.eq_single_of_fin_one

/-- In the plane the index set of [Del07, Theorem 3.5] has two points: `β = k + 1` first, then
`α = k`. -/
def planeRieszIndexEquiv (k : ℕ) :
    HomogeneousExponent 1 k ⊕ HomogeneousExponent 1 (k + 1) ≃ Fin 2 :=
  (Equiv.sumComm _ _).trans <|
    (Equiv.sumCongr (Equiv.ofUnique _ (Fin 1)) (Equiv.ofUnique _ (Fin 1))).trans finSumFinEquiv

/-- **[Del07, Remark 3, p. 1058], the plane**: with `z₁ = x₁ − x₀ e₁` (the source's
`x₁ − x₀ ē₀ e₁`), `Re z₁^{k+1}` and `Re(z₁^{k+1} ē₀ e₁)` — here `[z₁^{k+1}]₀` and
`−[z₁^{k+1}]_{1}` — are a basis of the solid harmonics of degree `k + 1` in two variables. -/
def planeRieszBasis (k : ℕ) : Module.Basis (Fin 2) ℝ (solidHarmonicSubmodule 1 (k + 1)) :=
  ((rieszCoordinateBasis 0 k).unitsSMul (Sum.elim (fun _ => -1) fun _ => 1)).reindex
    (planeRieszIndexEquiv k)

theorem planeRieszBasis_apply (k : ℕ) (i : Fin 2) :
    (planeRieszBasis k i : MvPolynomial (Option (Fin 1)) ℝ) =
      ![ckCoord ∅ (ckFueterVariable 0 ^ (k + 1)),
        -ckCoord {0} (ckFueterVariable 0 ^ (k + 1))] i := by
  rw [planeRieszBasis, Module.Basis.reindex_apply, Module.Basis.unitsSMul_apply,
    Submodule.coe_smul_of_tower, rieszCoordinateBasis_apply,
    ckFueterVariable_pow_eq_ckFueterMonomial]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [show (planeRieszIndexEquiv k).symm 0 = Sum.inr default from rfl]
    simp [HomogeneousExponent.eq_single_of_fin_one]
  · rw [show (planeRieszIndexEquiv k).symm 1 = Sum.inl default from rfl]
    simp [HomogeneousExponent.eq_single_of_fin_one, Finsupp.single_add]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.SolidHarmonicLift
public import CliffordAnalysis.CK.ProductLeibniz

/-!
# The harmonic potentials of the Fueter polynomials, explicitly

`CK/RieszBasis.lean` builds the basis of the solid harmonics `H(ℝ^{n+1}; k + 1)` of
[Del07, Theorem 3.5] from the harmonic potentials of `V_α`, `|α| = k`, and `∂₀ V_β`,
`|β| = k + 1` — the solid harmonics `H` with `D̄ H` the given monogenic — through the inverse of
the isomorphism `D̄`. Here they are identified with coordinates of Fueter polynomials:

* the potential of `∂₀ V_β` is the scalar part `[V_β]₀` [Del07, p. 1057, `H*_β = 2u_β` for
  `D̄ V_β = 2∂₀ V_β`] (`rieszPotentialFamily_inr`);
* for each `l`, the potential of `V_α` is `−(α_l + 1)⁻¹ [V_{α+e_l}]_{l}` [Del07, Remark 3,
  p. 1058, `Re(V_{α+e_l} ē₀ e_l) = (α_l + 1) H̃_α`] (`rieszPotentialFamily_inl`);

so for each `l` the coordinates `[V_{α+e_l}]_{l}` and the scalar parts `[V_β]₀` are a basis of
`H(ℝ^{n+1}; k + 1)` [Del07, Remark 3] (`rieszCoordinateBasis`, `rieszCoordinateBasis_apply`).
The sign agrees with the source's: its vector part `ē₀ v` is this library's `∑ⱼ eⱼ vⱼ`, and
`Re(ē₀ v ē₀ e_l) = −v_l`.

## The argument

`D̄` commutes with the coordinate derivatives (`ckConjugateDirac_ofMvPolynomial_pderiv`), which
preserve harmonicity (`pderiv_mem_solidHarmonicSubmodule`), and the coordinates of `D̄ H` are
`∂₀ H` and `−∂ⱼ H`. If `D̄ H = V_β` then `[V_β]₀ = ∂₀ H` and `D̄ ∂₀ H = ∂₀ V_β`; if
`D̄ H = V_{α+e_l}` then `[V_{α+e_l}]_{l} = −∂_l H` and `D̄ ∂_l H = ∂_l V_{α+e_l} = (α_l + 1) V_α`, as
`∂_l` commutes with the CK extension (`ckSpatialPartialDerivative_ckFueterMonomial_one_add_single`).
`D̄` being injective on solid harmonics, these are the potentials
(`solidHarmonicEquivParavectorMonogenic_symm_eq`), and the basis is `rieszHarmonicBasis` rescaled
by the units `−(α_l + 1)` and `1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

open MvPolynomial

variable {n : ℕ}

/-- Coordinate derivatives act on a paravector field componentwise. -/
theorem ckPartialDerivative_ckParavectorField (v : Option (Fin n))
    (F : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ) :
    ckPartialDerivative v (ckParavectorField F) = ckParavectorField fun w => pderiv v (F w) := by
  simp only [ckParavectorField, CKPolynomial.ofMvPolynomial, map_add, map_sum,
    ckPartialDerivative_tmul]

/-- `D̄ ∂_v H = ∂_v D̄ H` for a real polynomial `H`. -/
theorem ckConjugateDirac_ofMvPolynomial_pderiv (v : Option (Fin n))
    (H : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugateDirac (CKPolynomial.ofMvPolynomial (pderiv v H)) =
      ckPartialDerivative v (ckConjugateDirac (CKPolynomial.ofMvPolynomial H)) := by
  rw [ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField,
    ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField, ckPartialDerivative_ckParavectorField]
  congr 1
  funext w
  rcases w with _ | j
  · exact mvPolynomial_pderiv_comm _ _ _
  · simp only [rieszField_some, ckGradient, map_neg, mvPolynomial_pderiv_comm v (some j)]

/-- The harmonic potential is the unique solid harmonic with the given `D̄`. -/
theorem solidHarmonicEquivParavectorMonogenic_symm_eq {k : ℕ}
    (F : paravectorMonogenicSubmodule n k) {H : MvPolynomial (Option (Fin n)) ℝ}
    (hH : H ∈ solidHarmonicSubmodule n (k + 1))
    (hD : ckConjugateDirac (CKPolynomial.ofMvPolynomial H) = F) :
    ((solidHarmonicEquivParavectorMonogenic n k).symm F : MvPolynomial (Option (Fin n)) ℝ) = H := by
  rw [show (solidHarmonicEquivParavectorMonogenic n k).symm F = ⟨H, hH⟩ from
    (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (by
      rw [solidHarmonicEquivParavectorMonogenic_apply]; exact hD.symm))]

/-- **The potential of `∂₀ V_β` is the scalar part of `V_β`** [Del07, p. 1057]: for `|β| = k + 1`,
the solid harmonic `H` of degree `k + 1` with `D̄ H = ∂₀ V_β` is `[V_β]₀`. -/
theorem rieszPotentialFamily_inr {k : ℕ} (β : HomogeneousExponent n (k + 1)) :
    (rieszPotentialFamily n k (Sum.inr β) : MvPolynomial (Option (Fin n)) ℝ) =
      ckCoord ∅ (ckFueterMonomial 1 β.1) := by
  obtain ⟨H, hHdef⟩ : ∃ H, H = (solidHarmonicEquivParavectorMonogenic n (k + 1)).symm
      ⟨_, ckFueterMonomial_one_mem_paravectorMonogenicSubmodule β⟩ := ⟨_, rfl⟩
  have hD : ckConjugateDirac (CKPolynomial.ofMvPolynomial (H : MvPolynomial (Option (Fin n)) ℝ)) =
      ckFueterMonomial 1 β.1 := by
    rw [← solidHarmonicEquivParavectorMonogenic_apply, hHdef, LinearEquiv.apply_symm_apply]
  have hcoord : ckCoord ∅ (ckFueterMonomial 1 β.1) = pderiv none (H : _) := by
    rw [← hD, ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField,
      ckCoord_empty_ckParavectorField, rieszField_none, ckGradient]
  rw [hcoord, rieszPotentialFamily]
  refine solidHarmonicEquivParavectorMonogenic_symm_eq _
    (pderiv_mem_solidHarmonicSubmodule none H.2) ?_
  rw [ckConjugateDirac_ofMvPolynomial_pderiv, hD]
  rfl

/-- **[Del07, Lemma 3.1], p. 1056**, in degree `k + 1`: the scalar parts `u_β = [V_β]₀`,
`|β| = k + 1`, of the Fueter polynomials are linearly independent. -/
theorem linearIndependent_ckCoord_empty_ckFueterMonomial (k : ℕ) :
    LinearIndependent ℝ fun β : HomogeneousExponent n (k + 1) =>
      ckCoord ∅ (ckFueterMonomial 1 β.1) := by
  have h := ((linearIndependent_rieszPotentialFamily (n := n) k).comp Sum.inr
    Sum.inr_injective).map' (solidHarmonicSubmodule n (k + 1)).subtype (Submodule.ker_subtype _)
  convert h using 1
  funext β
  exact (rieszPotentialFamily_inr β).symm

/-- `α + e_l` has degree `k + 1` when `α` has degree `k`. -/
def HomogeneousExponent.succ {k : ℕ} (α : HomogeneousExponent n k) (l : Fin n) :
    HomogeneousExponent n (k + 1) :=
  ⟨α.1 + Finsupp.single l 1, by simp [α.2]⟩

/-- `∂_l V_{α+e_l} = (α_l + 1) V_α`. -/
theorem ckSpatialPartialDerivative_ckFueterMonomial_one_add_single (α : Fin n →₀ ℕ) (l : Fin n) :
    ckSpatialPartialDerivative l (ckFueterMonomial 1 (α + Finsupp.single l 1)) =
      ((α l : ℝ) + 1) • ckFueterMonomial 1 α := by
  rw [ckFueterMonomial, ckSpatialPartialDerivative_ckExtension, polynomialPartialDerivative_tmul,
    pderiv_monomial, add_tsub_cancel_right, ckFueterMonomial, ← ckExtension_real_smul]
  congr 1
  rw [Finsupp.add_apply, Finsupp.single_eq_same, one_mul, Nat.cast_add, Nat.cast_one]
  rw [show (monomial α) ((α l : ℝ) + 1) = ((α l : ℝ) + 1) • monomial α 1 by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  simp [CliffordPolynomial.tmul, TensorProduct.tmul_smul]

/-- **[Del07, Remark 3, p. 1058]**: the potential of `V_α`, `|α| = k`, is a coordinate of
`V_{α+e_l}`, for every `l`: `H̃_α = −(α_l + 1)⁻¹ [V_{α+e_l}]_{l}`. -/
theorem rieszPotentialFamily_inl {k : ℕ} (α : HomogeneousExponent n k) (l : Fin n) :
    (rieszPotentialFamily n k (Sum.inl α) : MvPolynomial (Option (Fin n)) ℝ) =
      -((α.1 l : ℝ) + 1)⁻¹ • ckCoord {l} (ckFueterMonomial 1 (α.1 + Finsupp.single l 1)) := by
  obtain ⟨H, hHdef⟩ : ∃ H, H = (solidHarmonicEquivParavectorMonogenic n (k + 1)).symm
      ⟨_, ckFueterMonomial_one_mem_paravectorMonogenicSubmodule (HomogeneousExponent.succ α l)⟩ := ⟨_, rfl⟩
  have hD : ckConjugateDirac (CKPolynomial.ofMvPolynomial (H : MvPolynomial (Option (Fin n)) ℝ)) =
      ckFueterMonomial 1 (α.1 + Finsupp.single l 1) := by
    rw [← solidHarmonicEquivParavectorMonogenic_apply, hHdef, LinearEquiv.apply_symm_apply]
    rfl
  have hcoord : ckCoord {l} (ckFueterMonomial 1 (α.1 + Finsupp.single l 1)) =
      -pderiv (some l) (H : _) := by
    rw [← hD, ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField,
      ckCoord_singleton_ckParavectorField, rieszField_some, ckGradient]
  have hpos : (α.1 l : ℝ) + 1 ≠ 0 := by positivity
  rw [hcoord, smul_neg, neg_smul, neg_neg, rieszPotentialFamily]
  refine solidHarmonicEquivParavectorMonogenic_symm_eq _
    (Submodule.smul_mem _ _ (pderiv_mem_solidHarmonicSubmodule (some l) H.2)) ?_
  rw [← ckConjugateDiracScalarLinearMap_apply, map_smul, ckConjugateDiracScalarLinearMap_apply,
    ckConjugateDirac_ofMvPolynomial_pderiv, hD]
  change _ = ckFueterMonomial 1 α.1
  rw [show ckPartialDerivative (some l) = ckSpatialPartialDerivative l from rfl,
    ckSpatialPartialDerivative_ckFueterMonomial_one_add_single, smul_smul, inv_mul_cancel₀ hpos,
    one_smul]

/-- The rescaling of `rieszHarmonicBasis` that turns it into Remark 3's basis. -/
def rieszCoordinateUnit {k : ℕ} (l : Fin n) :
    HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1) → ℝˣ :=
  Sum.elim (fun α => Units.mk0 (-((α.1 l : ℝ) + 1)) (neg_ne_zero.mpr (by positivity))) fun _ => 1

/-- **[Del07, Remark 3, p. 1058; Theorem 3.5]**: for each `l`, the coordinates
`[V_{α+e_l}]_{l}`, `|α| = k`, and the scalar parts `[V_β]₀`, `|β| = k + 1`, of the Fueter
polynomials are a basis of the solid harmonics of degree `k + 1` in `n + 1` variables. -/
def rieszCoordinateBasis (l : Fin n) (k : ℕ) :
    Module.Basis (HomogeneousExponent n k ⊕ HomogeneousExponent n (k + 1)) ℝ
      (solidHarmonicSubmodule n (k + 1)) :=
  (rieszHarmonicBasis l.pos k).unitsSMul (rieszCoordinateUnit l)

theorem rieszCoordinateBasis_apply (l : Fin n) (k : ℕ) (i) :
    (rieszCoordinateBasis l k i : MvPolynomial (Option (Fin n)) ℝ) =
      Sum.elim (fun α : HomogeneousExponent n k =>
          ckCoord {l} (ckFueterMonomial 1 (α.1 + Finsupp.single l 1)))
        (fun β : HomogeneousExponent n (k + 1) => ckCoord ∅ (ckFueterMonomial 1 β.1)) i := by
  rw [rieszCoordinateBasis, Module.Basis.unitsSMul_apply, Submodule.coe_smul_of_tower,
    rieszHarmonicBasis_apply]
  rcases i with α | β
  · have hpos : (α.1 l : ℝ) + 1 ≠ 0 := by positivity
    rw [rieszPotentialFamily_inl α l]
    simp only [rieszCoordinateUnit, Sum.elim_inl, Units.smul_mk0, smul_smul]
    rw [show -((α.1 l : ℝ) + 1) * -((α.1 l : ℝ) + 1)⁻¹ = 1 by field_simp, one_smul]
  · rw [rieszPotentialFamily_inr β]
    simp [rieszCoordinateUnit]

end CliffordAnalysis

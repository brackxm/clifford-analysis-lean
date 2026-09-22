/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.FischerDirectSum
import CliffordAnalysis.Polynomial.RightDirac

/-!
# The Fischer decomposition for right monogenics

Every decomposition in this library so far is about *left* monogenics: `Polynomial/FischerDirectSum.lean`
writes the degree-`d` homogeneous Clifford polynomials as `⨁_s x^s M_{d-s}` with `M_k` the
*left* monogenics and `x` multiplying on the *left*.  `Polynomial/RightDirac.lean` supplies the
right Dirac operator, the right monogenics `M^r_k`, and the left/right duality by grade reversion,
but no decomposition.  This file transports the decomposition through the duality:

`P_d = ⨁_s M^r_{d-s} x^s`,

with `x` now multiplying on the **right** (`polynomialRightPosition`, `f ↦ ∑ᵢ xᵢ f eᵢ`).

## Method

Reversion intertwines the two position operators (`polynomialReverse_polynomialPosition`), so it
carries the piece `x^s M_{d-s}` onto `M^r_{d-s} x^s` (`rightPositionMonogenicPiece_eq_map`).
Independence and spanning then transport along the order isomorphism of submodule lattices
induced by the linear equivalence `polynomialReverseEquiv`; nothing is re-proved.  This is the
same TRANSPORT pattern as the dimension count of the right monogenics in `RightDirac.lean`, and it
is exactly as much as the duality gives: a real-linear statement, since reversion is an
anti-automorphism.

## Scope

Left/right only.  Two-sided monogenicity is still not developed: nothing here decomposes the
space of polynomials killed by both operators, and the right position operator is not shown to
interact with the left Dirac operator.  No orthogonality statement is made for the right pieces
either; the Clifford-valued Fischer form of `Polynomial/FischerInner.lean` is set up for the left
theory.
-/

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-! ## The right position operator -/

/-- The **right position operator** `f ↦ ∑ᵢ xᵢ f eᵢ`, with the generators multiplying on the
right; the mirror image of `polynomialPositionLinearMap`. -/
def polynomialRightPositionLinearMap {n : ℕ} :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ∑ i, (polynomialRightMul (euclideanCliffordGenerator i)).comp
    ((polynomialCoordinateMultiplication i).restrictScalars ℝ)

/-- Apply the right position operator. -/
def polynomialRightPosition {n : ℕ} (f : CliffordPolynomial n) : CliffordPolynomial n :=
  polynomialRightPositionLinearMap f

/-- The right position operator unfolds to the coordinate sum `∑ᵢ xᵢ f eᵢ`; definitional. -/
theorem polynomialRightPosition_eq_sum {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRightPosition f =
      ∑ i, polynomialRightMul (euclideanCliffordGenerator i)
        (polynomialCoordinateMultiplication i f) := by
  simp [polynomialRightPosition, polynomialRightPositionLinearMap, LinearMap.sum_apply]

/-- Reversion fixes the generators. -/
theorem reverse_euclideanCliffordGenerator {n : ℕ} (i : Fin n) :
    CliffordAlgebra.reverse (euclideanCliffordGenerator i) = euclideanCliffordGenerator i :=
  CliffordAlgebra.reverse_ι _

/-- Reversion acts on the Clifford factor, coordinate multiplication on the polynomial factor,
so the two commute. -/
theorem polynomialReverse_polynomialCoordinateMultiplication
    {n : ℕ} (i : Fin n) (f : CliffordPolynomial n) :
    polynomialReverse (polynomialCoordinateMultiplication i f) =
      polynomialCoordinateMultiplication i (polynomialReverse f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p => simp
  | add f g hf hg => simp [hf, hg]

/-- **Reversion intertwines the left and right position operators.** -/
theorem polynomialReverse_polynomialPosition {n : ℕ} (f : CliffordPolynomial n) :
    polynomialReverse (polynomialPosition f) = polynomialRightPosition (polynomialReverse f) := by
  classical
  rw [polynomialPosition_eq_sum, map_sum, polynomialRightPosition_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialReverse_smul, polynomialReverse_polynomialCoordinateMultiplication,
    reverse_euclideanCliffordGenerator]

/-- Iterated right position operator, as a real-linear map. -/
def polynomialRightPositionPowerLinearMap {n : ℕ} :
    ℕ → (CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n)
  | 0 => LinearMap.id
  | s + 1 => (polynomialRightPositionLinearMap (n := n)).comp
      (polynomialRightPositionPowerLinearMap s)

/-- Reversion intertwines the position powers. -/
theorem polynomialReverse_polynomialPositionPower {n : ℕ} (s : ℕ) (f : CliffordPolynomial n) :
    polynomialReverse (polynomialPositionPower s f) =
      polynomialRightPositionPowerLinearMap s (polynomialReverse f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [polynomialPositionPower_succ, polynomialReverse_polynomialPosition, ih]
      rfl

/-- The same, as an identity of linear maps. -/
theorem polynomialReverse_comp_polynomialPositionPowerLinearMap {n : ℕ} (s : ℕ) :
    (polynomialReverse (n := n)).comp (polynomialPositionPowerLinearMap s) =
      (polynomialRightPositionPowerLinearMap s).comp polynomialReverse := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, polynomialPositionPowerLinearMap_apply,
    polynomialReverse_polynomialPositionPower]

/-! ## The right pieces -/

/-- Reversion carries the degree-`k` left monogenics onto the degree-`k` right monogenics, as
submodules. -/
theorem map_polynomialReverse_homogeneousMonogenicSubmodule (n k : ℕ) :
    (homogeneousMonogenicSubmodule n k).map polynomialReverse =
      homogeneousRightMonogenicSubmodule n k := by
  ext f
  rw [Submodule.mem_map, mem_homogeneousRightMonogenicSubmodule]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule g).mp hg
    exact ⟨polynomialReverse_mem_homogeneous hhom,
      (polynomialRightMonogenic_polynomialReverse_iff g).mpr hmono⟩
  · rintro ⟨hhom, hmono⟩
    refine ⟨polynomialReverse f, ?_, polynomialReverse_polynomialReverse f⟩
    refine (mem_homogeneousMonogenicSubmodule _).mpr ⟨polynomialReverse_mem_homogeneous hhom, ?_⟩
    refine (polynomialRightMonogenic_polynomialReverse_iff _).mp ?_
    rwa [polynomialReverse_polynomialReverse]

/-- The `s`-th **right position-monogenic piece** `M^r_{d-s} · x^s` of the degree-`d`
homogeneous Clifford polynomials. -/
def rightPositionMonogenicPiece (n d : ℕ) (s : Fin (d + 1)) :
    Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousRightMonogenicSubmodule n (d - (s : ℕ))).map
    (polynomialRightPositionPowerLinearMap (s : ℕ))

/-- Membership in a right piece. -/
theorem mem_rightPositionMonogenicPiece
    {n d : ℕ} {s : Fin (d + 1)} {f : CliffordPolynomial n} :
    f ∈ rightPositionMonogenicPiece n d s ↔
      ∃ M ∈ homogeneousRightMonogenicSubmodule n (d - (s : ℕ)),
        polynomialRightPositionPowerLinearMap (s : ℕ) M = f := by
  simp [rightPositionMonogenicPiece, Submodule.mem_map]

/-- **The right pieces are the reversions of the left pieces.** -/
theorem rightPositionMonogenicPiece_eq_map (n d : ℕ) (s : Fin (d + 1)) :
    rightPositionMonogenicPiece n d s = (positionMonogenicPiece n d s).map polynomialReverse := by
  rw [rightPositionMonogenicPiece, positionMonogenicPiece, ← Submodule.map_comp,
    polynomialReverse_comp_polynomialPositionPowerLinearMap, Submodule.map_comp,
    map_polynomialReverse_homogeneousMonogenicSubmodule]

/-- The right pieces, as the image of the left ones under the order isomorphism of submodule
lattices induced by reversion. -/
theorem rightPositionMonogenicPiece_eq_orderIso (n d : ℕ) :
    rightPositionMonogenicPiece n d =
      (Submodule.orderIsoMapComap (polynomialReverseEquiv n)) ∘ positionMonogenicPiece n d := by
  funext s
  rw [Function.comp_apply, rightPositionMonogenicPiece_eq_map]
  rfl

/-- **The right pieces are independent**, by transport. -/
theorem rightPositionMonogenicPiece_iSupIndep {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (rightPositionMonogenicPiece n d) := by
  rw [rightPositionMonogenicPiece_eq_orderIso]
  exact (positionMonogenicPiece_iSupIndep hn d).map_orderIso _

/-- Reversion preserves the degree-`d` homogeneous piece, as a submodule. -/
theorem map_polynomialReverse_homogeneousCliffordSubmodule (n d : ℕ) :
    ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).map polynomialReverse =
      (homogeneousCliffordSubmodule n d).restrictScalars ℝ := by
  ext f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact polynomialReverse_mem_homogeneous hg
  · intro hf
    exact ⟨polynomialReverse f, polynomialReverse_mem_homogeneous hf,
      polynomialReverse_polynomialReverse f⟩

/-- **The right pieces span**, by transport: `P_d = ∑_s M^r_{d-s} x^s`. -/
theorem iSup_rightPositionMonogenicPiece {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ⨆ s, rightPositionMonogenicPiece n d s =
      (homogeneousCliffordSubmodule n d).restrictScalars ℝ := by
  simp_rw [rightPositionMonogenicPiece_eq_map]
  rw [← Submodule.map_iSup, iSup_positionMonogenicPiece hn d,
    map_polynomialReverse_homogeneousCliffordSubmodule]

/-- Each right piece consists of polynomials homogeneous of degree `d`. -/
theorem rightPositionMonogenicPiece_le (n d : ℕ) (s : Fin (d + 1)) :
    rightPositionMonogenicPiece n d s ≤
      (homogeneousCliffordSubmodule n d).restrictScalars ℝ := by
  intro f hf
  rw [rightPositionMonogenicPiece_eq_map, Submodule.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact polynomialReverse_mem_homogeneous (positionMonogenicPiece_le n d s hg)

/-- **The right Fischer decomposition** `P_d = ⨁_s M^r_{d-s} x^s`: the right pieces are
independent and span the degree-`d` homogeneous Clifford polynomials. -/
theorem rightCliffordFischer_internal_directSum {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (rightPositionMonogenicPiece n d) ∧
      ⨆ s, rightPositionMonogenicPiece n d s =
        (homogeneousCliffordSubmodule n d).restrictScalars ℝ :=
  ⟨rightPositionMonogenicPiece_iSupIndep hn d, iSup_rightPositionMonogenicPiece hn d⟩

/-- The same as `DirectSum.IsInternal`, inside the degree-`d` homogeneous subtype. -/
theorem rightCliffordFischer_isInternal {n : ℕ} (hn : 0 < n) (d : ℕ) :
    DirectSum.IsInternal fun s : Fin (d + 1) =>
      (rightPositionMonogenicPiece n d s).comap
        ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).subtype :=
  directSum_isInternal_comap_subtype
    (rightPositionMonogenicPiece_iSupIndep hn d) (iSup_rightPositionMonogenicPiece hn d)

end CliffordAnalysis

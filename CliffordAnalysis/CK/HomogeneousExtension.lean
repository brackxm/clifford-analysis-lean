/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Homogeneous
public import CliffordAnalysis.CK.LinearEquivalence

/-!
# Homogeneity of the polynomial CK extension

For homogeneous spatial boundary data of degree `d`, the `j`th CK term has
spatial degree `d-j` after `j` Dirac derivatives and time degree `j`.  Hence its
total CK degree is `d`; once `j > d`, the iterated Dirac derivative vanishes.
Consequently every finite partial CK series, and in particular the canonical
finite CK extension, preserves total homogeneous degree.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Multiplication by a homogeneous scalar CK polynomial adds total degrees. -/
theorem ckScalarPolynomialMul_mem_homogeneous
    {n j d : ℕ}
    {q : MvPolynomial (Option (Fin n)) ℝ}
    (hq : q.IsHomogeneous j)
    {F : CKPolynomial n}
    (hF : F ∈ homogeneousCKSubmodule n d) :
    ckScalarPolynomialMul q F ∈ homogeneousCKSubmodule n (j + d) := by
  rcases hF with ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      rw [map_add, map_add]
      exact (homogeneousCKSubmodule n (j + d)).add_mem hx hy
  | tmul a p =>
      rw [homogeneousCKInclusion_tmul, ckScalarPolynomialMul_tmul]
      exact CKPolynomial.tmul_mem_homogeneous a (hq.mul p.2)

/-- The scalar coefficient `c_j x₀^j` of the `j`th CK series term is
homogeneous of total degree `j`. -/
theorem ckSeriesScalar_isHomogeneous
    {n : ℕ} (j : ℕ) :
    (ckSeriesScalar (n := n) j).IsHomogeneous j := by
  exact MvPolynomial.isHomogeneous_C_mul_X_pow
    (ckSeriesCoefficient j) none j

/-- If the CK series index is larger than the homogeneous boundary degree, the
corresponding term vanishes. -/
theorem ckSeriesTerm_eq_zero_of_degree_lt
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    {j : ℕ} (hdj : d < j) :
    ckSeriesTerm j f = 0 := by
  have hiter0 : polynomialDiracIterate j f = 0 := by
    apply polynomialDiracIterate_eq_zero_of_le
      (polynomialDiracIterate_succ_degree_eq_zero hf)
    omega
  simp [ckSeriesTerm, hiter0]

/-- Every CK series term of homogeneous degree-`d` boundary data is homogeneous
of total CK degree `d`. -/
theorem ckSeriesTerm_mem_homogeneous
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    (j : ℕ) :
    ckSeriesTerm j f ∈ homogeneousCKSubmodule n d := by
  by_cases hj : j ≤ d
  · have hiter := polynomialDiracIterate_mem_homogeneous (j := j) hf
    have hlift := ckBoundaryLift_mem_homogeneous hiter
    have hterm :=
      ckScalarPolynomialMul_mem_homogeneous
        (ckSeriesScalar_isHomogeneous (n := n) j) hlift
    have hdeg : j + (d - j) = d := by omega
    simpa only [ckSeriesTerm, hdeg] using hterm
  · rw [ckSeriesTerm_eq_zero_of_degree_lt hf (by omega)]
    exact (homogeneousCKSubmodule n d).zero_mem

/-- Every finite partial CK series preserves the homogeneous degree of its
boundary datum. -/
theorem ckPartialSeries_mem_homogeneous
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    (N : ℕ) :
    ckPartialSeries N f ∈ homogeneousCKSubmodule n d := by
  induction N with
  | zero =>
      rw [ckPartialSeries_zero]
      exact ckSeriesTerm_mem_homogeneous hf 0
  | succ N ih =>
      rw [ckPartialSeries_succ]
      exact (homogeneousCKSubmodule n d).add_mem ih
        (ckSeriesTerm_mem_homogeneous hf (N + 1))

/-- The canonical finite polynomial CK extension preserves total homogeneous
degree. -/
theorem ckExtension_mem_homogeneous
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    ckExtension f ∈ homogeneousCKSubmodule n d := by
  unfold ckExtension
  exact ckPartialSeries_mem_homogeneous hf (polynomialDiracNilpotenceIndex f)

/-- The degree-`d` CK-monogenic subspace. -/
def homogeneousCKMonogenicSubmodule (n d : ℕ) :
    Submodule ℝ (CKPolynomial n) :=
  (homogeneousCKSubmodule n d).restrictScalars ℝ ⊓ ckMonogenicSubmodule n

/-- Membership unfolding: `homogeneousCKMonogenicSubmodule n d` is *defined* as the
intersection of the degree-`d` homogeneous CK piece with `ckMonogenicSubmodule n`, so the
proof only unfolds that definition. -/
@[simp]
theorem mem_homogeneousCKMonogenicSubmodule
    {n d : ℕ} (F : CKPolynomial n) :
    F ∈ homogeneousCKMonogenicSubmodule n d ↔
      F ∈ homogeneousCKSubmodule n d ∧ ckDirac F = 0 := by
  simp [homogeneousCKMonogenicSubmodule]

/-- CK extension restricted to degree-`d` homogeneous boundary data. -/
def homogeneousCKExtensionLinearMap
    {n d : ℕ} :
    HomogeneousCliffordPolynomial n d →ₗ[ℝ]
      ↥(homogeneousCKMonogenicSubmodule n d) where
  toFun f :=
    ⟨ckExtension f.1,
      (mem_homogeneousCKMonogenicSubmodule (n := n) (d := d) _).2
        ⟨ckExtension_mem_homogeneous f.2, ckDirac_ckExtension f.1⟩⟩
  map_add' f g := by
    apply Subtype.ext
    exact ckExtension_add f.1 g.1
  map_smul' c f := by
    apply Subtype.ext
    exact ckExtension_real_smul c f.1

/-- The degree-restricted CK extension has `ckExtension` as its underlying value, by `rfl`:
bundling only attaches the homogeneity and monogenicity proofs.  Those proofs —
`ckExtension_mem_homogeneous` and `ckDirac_ckExtension` — are the content. -/
@[simp]
theorem homogeneousCKExtensionLinearMap_apply
    {n d : ℕ} (f : HomogeneousCliffordPolynomial n d) :
    (homogeneousCKExtensionLinearMap f).1 = ckExtension f.1 :=
  rfl

end CliffordAnalysis

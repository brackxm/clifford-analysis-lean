/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.ProjectionFormula
public import Mathlib.LinearAlgebra.Projection

/-!
# Image and kernel structure of the homogeneous monogenic projection

This module packages the degree-wise monogenic projection as a genuine linear
projection on the homogeneous polynomial space. Its image is the embedded
monogenic piece and its kernel is the canonical complementary subspace.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- The degree-`d` monogenic polynomials, viewed as a real submodule of the
packaged homogeneous degree-`d` polynomial space. -/
def homogeneousMonogenicInHomogeneousSubmodule (n d : ℕ) :
    Submodule ℝ (HomogeneousCliffordPolynomial n d) where
  carrier := {f | f.1 ∈ homogeneousMonogenicSubmodule n d}
  zero_mem' := (homogeneousMonogenicSubmodule n d).zero_mem
  add_mem' := by
    intro f g hf hg
    exact (homogeneousMonogenicSubmodule n d).add_mem hf hg
  smul_mem' := by
    intro c f hf
    exact (homogeneousMonogenicSubmodule n d).smul_mem c hf

/-- Membership unfolding, `Iff.rfl`: the carrier of
`homogeneousMonogenicInHomogeneousSubmodule` is *defined* as the set of packaged
homogeneous polynomials whose underlying polynomial is monogenic. -/
@[simp]
theorem mem_homogeneousMonogenicInHomogeneousSubmodule
    {n d : ℕ} (f : HomogeneousCliffordPolynomial n d) :
    f ∈ homogeneousMonogenicInHomogeneousSubmodule n d ↔
      f.1 ∈ homogeneousMonogenicSubmodule n d :=
  Iff.rfl

/-- The standard packaged homogeneous monogenic space is linearly equivalent
to the same subspace viewed inside the packaged homogeneous polynomial space. -/
def homogeneousMonogenicInHomogeneousEquiv
    {n d : ℕ} :
    HomogeneousMonogenicPolynomial n d ≃ₗ[ℝ]
      homogeneousMonogenicInHomogeneousSubmodule n d where
  toFun m := ⟨homogeneousMonogenicToHomogeneousLinearMap m, m.2⟩
  invFun m := ⟨m.1.1, m.2⟩
  left_inv m := by
    apply Subtype.ext
    rfl
  right_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_add' m₁ m₂ := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' c m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The degree-wise monogenic projection with codomain expressed as the
monogenic submodule inside the homogeneous source space. -/
noncomputable def homogeneousMonogenicProjectionOntoLinearMap
    {n d : ℕ} (hn : 0 < n) :
    HomogeneousCliffordPolynomial n d →ₗ[ℝ]
      homogeneousMonogenicInHomogeneousSubmodule n d :=
  homogeneousMonogenicInHomogeneousEquiv.toLinearMap.comp
    (homogeneousMonogenicProjectionLinearMap hn d)

/-- The submodule-valued projection fixes its target pointwise. -/
theorem homogeneousMonogenicProjectionOntoLinearMap_fix
    {n d : ℕ} (hn : 0 < n)
    (m : homogeneousMonogenicInHomogeneousSubmodule n d) :
    homogeneousMonogenicProjectionOntoLinearMap hn m.1 = m := by
  let mm : HomogeneousMonogenicPolynomial n d := ⟨m.1.1, m.2⟩
  have hmm : homogeneousMonogenicInHomogeneousEquiv mm = m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  change
    homogeneousMonogenicInHomogeneousEquiv
        (homogeneousMonogenicProjectionLinearMap hn d m.1) = m
  rw [← hmm]
  apply congrArg homogeneousMonogenicInHomogeneousEquiv
  change
    homogeneousMonogenicProjectionLinearMap hn d
        (homogeneousMonogenicToHomogeneousLinearMap mm) = mm
  exact homogeneousMonogenicProjectionLinearMap_fix hn mm

/-- The homogeneous monogenic projector as an endomorphism of the homogeneous
polynomial space. -/
noncomputable def homogeneousMonogenicProjectorEndomorphism
    {n d : ℕ} (hn : 0 < n) :
    HomogeneousCliffordPolynomial n d →ₗ[ℝ]
      HomogeneousCliffordPolynomial n d :=
  (homogeneousMonogenicInHomogeneousSubmodule n d).subtype.comp
    (homogeneousMonogenicProjectionOntoLinearMap hn)

/-- The endomorphism-valued projector is idempotent. -/
theorem homogeneousMonogenicProjectorEndomorphism_idempotent
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    homogeneousMonogenicProjectorEndomorphism hn
        (homogeneousMonogenicProjectorEndomorphism hn f) =
      homogeneousMonogenicProjectorEndomorphism hn f := by
  unfold homogeneousMonogenicProjectorEndomorphism
  simp only [LinearMap.comp_apply]
  have hfix := homogeneousMonogenicProjectionOntoLinearMap_fix hn
    (homogeneousMonogenicProjectionOntoLinearMap hn f)
  exact congrArg Subtype.val hfix

/-- The projector is an idempotent element of the endomorphism algebra. -/
theorem homogeneousMonogenicProjectorEndomorphism_isIdempotentElem
    {n d : ℕ} (hn : 0 < n) :
    IsIdempotentElem
      (homogeneousMonogenicProjectorEndomorphism
        (n := n) (d := d) hn) := by
  apply LinearMap.ext
  intro f
  exact homogeneousMonogenicProjectorEndomorphism_idempotent hn f

/-- The range of the projector endomorphism is exactly the embedded monogenic
submodule. -/
theorem homogeneousMonogenicProjectorEndomorphism_range
    {n d : ℕ} (hn : 0 < n) :
    LinearMap.range
        (homogeneousMonogenicProjectorEndomorphism
          (n := n) (d := d) hn) =
      homogeneousMonogenicInHomogeneousSubmodule n d := by
  apply le_antisymm
  · rintro x ⟨f, rfl⟩
    exact (homogeneousMonogenicProjectionOntoLinearMap hn f).2
  · intro x hx
    let m : homogeneousMonogenicInHomogeneousSubmodule n d := ⟨x, hx⟩
    refine ⟨x, ?_⟩
    unfold homogeneousMonogenicProjectorEndomorphism
    simp only [LinearMap.comp_apply]
    have hfix := homogeneousMonogenicProjectionOntoLinearMap_fix hn m
    have hcoe := congrArg Subtype.val hfix
    simpa [m] using hcoe

/-- The kernel of the projector endomorphism is the same canonical complement
as the kernel of the submodule-valued projection. -/
theorem homogeneousMonogenicProjectorEndomorphism_ker
    {n d : ℕ} (hn : 0 < n) :
    LinearMap.ker
        (homogeneousMonogenicProjectorEndomorphism
          (n := n) (d := d) hn) =
      LinearMap.ker
        (homogeneousMonogenicProjectionOntoLinearMap
          (n := n) (d := d) hn) := by
  ext f
  simp only [LinearMap.mem_ker]
  unfold homogeneousMonogenicProjectorEndomorphism
  simp only [LinearMap.comp_apply]
  constructor
  · intro hf
    apply Subtype.ext
    exact hf
  · intro hf
    exact congrArg Subtype.val hf

/-- The range and kernel of the projector endomorphism are complementary. -/
theorem homogeneousMonogenicProjectorEndomorphism_range_ker_isCompl
    {n d : ℕ} (hn : 0 < n) :
    IsCompl
      (LinearMap.range
        (homogeneousMonogenicProjectorEndomorphism
          (n := n) (d := d) hn))
      (LinearMap.ker
        (homogeneousMonogenicProjectorEndomorphism
          (n := n) (d := d) hn)) := by
  let e := homogeneousMonogenicProjectorEndomorphism
    (n := n) (d := d) hn
  have hidem : ∀ f, e (e f) = e f := by
    intro f
    exact homogeneousMonogenicProjectorEndomorphism_idempotent hn f
  change IsCompl (LinearMap.range e) (LinearMap.ker e)
  constructor
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hxRange, hxKer⟩
    rcases hxRange with ⟨y, rfl⟩
    have hzero : e (e y) = 0 := (LinearMap.mem_ker).mp hxKer
    rw [hidem y] at hzero
    simp [hzero]
  · rw [codisjoint_iff_le_sup]
    intro x hx
    rw [Submodule.mem_sup']
    let u : LinearMap.range e := ⟨e x, ⟨x, rfl⟩⟩
    have hneg : (-1 : ℝ) • e x = -(e x) := by
      apply Subtype.ext
      exact neg_one_smul ℝ (e x).1
    let r : HomogeneousCliffordPolynomial n d := x + (-1 : ℝ) • e x
    have hvKer : e r = 0 := by
      dsimp [r]
      calc
        e (x + (-1 : ℝ) • e x) =
            e x + (-1 : ℝ) • e (e x) := by
              rw [e.map_add, e.map_smul]
        _ = e x + (-1 : ℝ) • e x := by rw [hidem x]
        _ = e x + -(e x) := by rw [hneg]
        _ = 0 := by abel
    let v : LinearMap.ker e := ⟨r, (LinearMap.mem_ker).mpr hvKer⟩
    refine ⟨u, v, ?_⟩
    change e x + r = x
    dsimp [r]
    rw [hneg]
    abel

/-- The monogenic subspace and the kernel of the projection form a direct
complementary pair in the homogeneous polynomial space. -/
theorem homogeneousMonogenicProjection_isCompl
    {n d : ℕ} (hn : 0 < n) :
    IsCompl (homogeneousMonogenicInHomogeneousSubmodule n d)
      (LinearMap.ker
        (homogeneousMonogenicProjectionOntoLinearMap
          (n := n) (d := d) hn)) := by
  have hcompl :=
    homogeneousMonogenicProjectorEndomorphism_range_ker_isCompl
      (n := n) (d := d) hn
  rw [homogeneousMonogenicProjectorEndomorphism_range,
    homogeneousMonogenicProjectorEndomorphism_ker] at hcompl
  exact hcompl

/-- Every homogeneous polynomial splits uniquely into its monogenic projection
plus a kernel term. -/
theorem homogeneousMonogenicProjection_existsUnique_add_kernel
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    ∃ (m : homogeneousMonogenicInHomogeneousSubmodule n d)
      (r : LinearMap.ker
        (homogeneousMonogenicProjectionOntoLinearMap
          (n := n) (d := d) hn)),
      (m.1 : HomogeneousCliffordPolynomial n d) + r.1 = f ∧
      ∀ (m' : homogeneousMonogenicInHomogeneousSubmodule n d)
        (r' : LinearMap.ker
          (homogeneousMonogenicProjectionOntoLinearMap
            (n := n) (d := d) hn)),
        (m'.1 : HomogeneousCliffordPolynomial n d) + r'.1 = f →
          m' = m ∧ r' = r := by
  simpa using
    (Submodule.existsUnique_add_of_isCompl
      (homogeneousMonogenicProjection_isCompl
        (n := n) (d := d) hn) f)

end CliffordAnalysis

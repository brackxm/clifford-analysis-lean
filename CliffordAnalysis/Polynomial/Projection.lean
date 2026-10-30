/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Fischer

/-!
# Homogeneous harmonic and monogenic projections

This file begins the projection layer required by the strengthened Fischer
milestone.  The finite harmonic projector from `Fischer.lean` is bundled as a
real-linear map on each homogeneous degree, and the harmonic Fischer linear
equivalence is used to extract the monogenic summand linearly.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- Iterated polynomial Laplacians are additive. -/
theorem polynomialLaplacianPower_add
    {n : ℕ} (j : ℕ) (f g : CliffordPolynomial n) :
    polynomialLaplacianPower j (f + g) =
      polynomialLaplacianPower j f + polynomialLaplacianPower j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialLaplacianPower_succ, polynomialLaplacianPower_succ,
        polynomialLaplacianPower_succ, ih, polynomialLaplacian_add]

/-- Iterated polynomial Laplacians commute with real scalar multiplication. -/
theorem polynomialLaplacianPower_real_smul
    {n : ℕ} (j : ℕ) (c : ℝ) (f : CliffordPolynomial n) :
    polynomialLaplacianPower j (c • f) =
      c • polynomialLaplacianPower j f := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialLaplacianPower_succ, polynomialLaplacianPower_succ, ih,
        polynomialLaplacian_real_smul]

/-- Each summand in the finite harmonic projector is additive in its input. -/
theorem harmonicProjectionTerm_add
    {n d : ℕ} (j : ℕ) (f g : CliffordPolynomial n) :
    harmonicProjectionTerm n d j (f + g) =
      harmonicProjectionTerm n d j f + harmonicProjectionTerm n d j g := by
  unfold harmonicProjectionTerm
  rw [polynomialLaplacianPower_add, polynomialRadiusPower_add, smul_add]

/-- Each summand in the finite harmonic projector is real-linear in its input. -/
theorem harmonicProjectionTerm_real_smul
    {n d : ℕ} (j : ℕ) (c : ℝ) (f : CliffordPolynomial n) :
    harmonicProjectionTerm n d j (c • f) =
      c • harmonicProjectionTerm n d j f := by
  unfold harmonicProjectionTerm
  rw [polynomialLaplacianPower_real_smul,
    polynomialRadiusPower_real_smul]
  simp [smul_smul, mul_comm]

/-- The finite harmonic projector is additive. -/
theorem homogeneousHarmonicProjection_add
    {n d : ℕ} (f g : CliffordPolynomial n) :
    homogeneousHarmonicProjection n d (f + g) =
      homogeneousHarmonicProjection n d f +
        homogeneousHarmonicProjection n d g := by
  unfold homogeneousHarmonicProjection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact harmonicProjectionTerm_add j f g

/-- The finite harmonic projector commutes with real scalar multiplication. -/
theorem homogeneousHarmonicProjection_real_smul
    {n d : ℕ} (c : ℝ) (f : CliffordPolynomial n) :
    homogeneousHarmonicProjection n d (c • f) =
      c • homogeneousHarmonicProjection n d f := by
  unfold homogeneousHarmonicProjection
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact harmonicProjectionTerm_real_smul j c f

/-- The finite harmonic projector bundled as a real-linear map on the degree-`d`
homogeneous piece. -/
noncomputable def homogeneousHarmonicProjectionLinearMap
    {n d : ℕ} (hn : 0 < n) :
    HomogeneousCliffordPolynomial n d →ₗ[ℝ]
      HomogeneousHarmonicPolynomial n d where
  toFun f :=
    ⟨homogeneousHarmonicProjection n d f.1,
      (mem_homogeneousHarmonicSubmodule _).mpr
        ⟨homogeneousHarmonicProjection_mem_homogeneous f.2,
          homogeneousHarmonicProjection_harmonic hn f.2⟩⟩
  map_add' f g := by
    apply Subtype.ext
    exact homogeneousHarmonicProjection_add f.1 g.1
  map_smul' c f := by
    apply Subtype.ext
    exact homogeneousHarmonicProjection_real_smul c f.1

/-- The bundled harmonic projector has `homogeneousHarmonicProjection` as its underlying
value, by `rfl`: bundling only attaches the homogeneity and harmonicity proofs and
changes no value.  Those two proofs are the content. -/
@[simp]
theorem homogeneousHarmonicProjectionLinearMap_apply
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    (homogeneousHarmonicProjectionLinearMap hn f).1 =
      homogeneousHarmonicProjection n d f.1 :=
  rfl

/-- On a positive homogeneous degree, extract the monogenic summand from a
harmonic polynomial by applying the inverse Fischer equivalence and taking its
first coordinate. -/
noncomputable def homogeneousHarmonicMonogenicProjectionLinearMap
    {n k : ℕ} (hn : 0 < n) :
    HomogeneousHarmonicPolynomial n (k + 1) →ₗ[ℝ]
      HomogeneousMonogenicPolynomial n (k + 1) :=
  (LinearMap.fst ℝ
      (HomogeneousMonogenicPolynomial n (k + 1))
      (HomogeneousMonogenicPolynomial n k)).comp
    (homogeneousHarmonicFischerEquiv hn).symm.toLinearMap

/-- The companion `X M_k` coordinate in the harmonic Fischer splitting. -/
noncomputable def homogeneousHarmonicPositionCoefficientLinearMap
    {n k : ℕ} (hn : 0 < n) :
    HomogeneousHarmonicPolynomial n (k + 1) →ₗ[ℝ]
      HomogeneousMonogenicPolynomial n k :=
  (LinearMap.snd ℝ
      (HomogeneousMonogenicPolynomial n (k + 1))
      (HomogeneousMonogenicPolynomial n k)).comp
    (homogeneousHarmonicFischerEquiv hn).symm.toLinearMap

/-- Reconstruction from the two linear projection coordinates on a harmonic
homogeneous polynomial. -/
theorem homogeneousHarmonic_eq_monogenicProjection_add_position
    {n k : ℕ} (hn : 0 < n)
    (h : HomogeneousHarmonicPolynomial n (k + 1)) :
    h.1 =
      (homogeneousHarmonicMonogenicProjectionLinearMap hn h).1 +
        polynomialPosition
          (homogeneousHarmonicPositionCoefficientLinearMap hn h).1 := by
  let mp := (homogeneousHarmonicFischerEquiv hn).symm h
  have hforward := homogeneousHarmonicFischerEquiv_apply hn mp
  have hinv : homogeneousHarmonicFischerEquiv hn mp = h := by
    exact (homogeneousHarmonicFischerEquiv hn).apply_symm_apply h
  rw [hinv] at hforward
  simpa [homogeneousHarmonicMonogenicProjectionLinearMap,
    homogeneousHarmonicPositionCoefficientLinearMap, mp] using hforward

@[deprecated (since := "2026-09-22")]
alias homogeneousHarmonic_projection_reconstruction :=
  homogeneousHarmonic_eq_monogenicProjection_add_position

/-- Forget monogenicity while preserving homogeneous degree. -/
def homogeneousMonogenicToHomogeneousLinearMap
    {n d : ℕ} :
    HomogeneousMonogenicPolynomial n d →ₗ[ℝ]
      HomogeneousCliffordPolynomial n d where
  toFun f :=
    ⟨f.1, ((mem_homogeneousMonogenicSubmodule f.1).mp f.2).1⟩
  map_add' f g := by rfl
  map_smul' c f := by rfl

/-- Regard a homogeneous monogenic polynomial as homogeneous harmonic. -/
def homogeneousMonogenicToHarmonicLinearMap
    {n d : ℕ} :
    HomogeneousMonogenicPolynomial n d →ₗ[ℝ]
      HomogeneousHarmonicPolynomial n d where
  toFun f :=
    ⟨f.1,
      (mem_homogeneousHarmonicSubmodule _).mpr
        ⟨((mem_homogeneousMonogenicSubmodule f.1).mp f.2).1,
          homogeneousMonogenic_harmonic f⟩⟩
  map_add' f g := by rfl
  map_smul' c f := by rfl

/-- The degree-wise homogeneous monogenic projection. In degree zero every
homogeneous polynomial is already monogenic; in positive degree this is the
harmonic projector followed by the first coordinate of the harmonic Fischer
splitting. -/
noncomputable def homogeneousMonogenicProjectionLinearMap
    {n : ℕ} (hn : 0 < n) :
    (d : ℕ) → HomogeneousCliffordPolynomial n d →ₗ[ℝ]
      HomogeneousMonogenicPolynomial n d
  | 0 =>
      { toFun := fun f => ⟨f.1, mem_homogeneousMonogenicSubmodule_zero f.2⟩
        map_add' := by
          intro f g
          rfl
        map_smul' := by
          intro c f
          rfl }
  | k + 1 =>
      (homogeneousHarmonicMonogenicProjectionLinearMap hn).comp
        (homogeneousHarmonicProjectionLinearMap hn)

/-- The homogeneous monogenic projection fixes monogenic inputs. -/
theorem homogeneousMonogenicProjectionLinearMap_fix
    {n d : ℕ} (hn : 0 < n)
    (m : HomogeneousMonogenicPolynomial n d) :
    homogeneousMonogenicProjectionLinearMap hn d
        (homogeneousMonogenicToHomogeneousLinearMap m) = m := by
  cases d with
  | zero =>
      apply Subtype.ext
      rfl
  | succ k =>
      let h : HomogeneousHarmonicPolynomial n (k + 1) :=
        homogeneousMonogenicToHarmonicLinearMap m
      have hhproj :
          homogeneousHarmonicProjectionLinearMap hn
              (homogeneousMonogenicToHomogeneousLinearMap m) = h := by
        apply Subtype.ext
        exact homogeneousHarmonicProjection_eq_self_of_harmonic
          (homogeneousMonogenic_harmonic m)
      have hequiv :
          homogeneousHarmonicFischerEquiv hn (m, 0) = h := by
        apply Subtype.ext
        rw [homogeneousHarmonicFischerEquiv_apply]
        change m.1 + polynomialPositionLinearMap 0 = m.1
        rw [map_zero, add_zero]
      have hinv :
          (homogeneousHarmonicFischerEquiv hn).symm h = (m, 0) := by
        rw [← hequiv]
        exact (homogeneousHarmonicFischerEquiv hn).symm_apply_apply (m, 0)
      rw [homogeneousMonogenicProjectionLinearMap, LinearMap.comp_apply, hhproj]
      change ((homogeneousHarmonicFischerEquiv hn).symm h).1 = m
      rw [hinv]

/-- Applying the monogenic projection after including its output back into the
homogeneous polynomial space is idempotent. -/
theorem homogeneousMonogenicProjectionLinearMap_idempotent
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    homogeneousMonogenicProjectionLinearMap hn d
        (homogeneousMonogenicToHomogeneousLinearMap
          (homogeneousMonogenicProjectionLinearMap hn d f)) =
      homogeneousMonogenicProjectionLinearMap hn d f := by
  exact homogeneousMonogenicProjectionLinearMap_fix hn
    (homogeneousMonogenicProjectionLinearMap hn d f)

/-- The degree-wise monogenic projection is surjective onto the homogeneous
monogenic piece. -/
theorem homogeneousMonogenicProjectionLinearMap_surjective
    {n d : ℕ} (hn : 0 < n) :
    Function.Surjective (homogeneousMonogenicProjectionLinearMap hn d) := by
  intro m
  refine ⟨homogeneousMonogenicToHomogeneousLinearMap m, ?_⟩
  exact homogeneousMonogenicProjectionLinearMap_fix hn m

end CliffordAnalysis

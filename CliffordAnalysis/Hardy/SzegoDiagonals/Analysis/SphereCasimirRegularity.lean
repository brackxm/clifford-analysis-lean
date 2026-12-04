/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialWeight
public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelRegularity
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.LocalizedFamilies

@[expose] public section

/-!
# Spherical rotational derivatives and Casimir regularity

Realize angular momentum on smooth coefficient traces, identify its
Casimir eigenvalues on homogeneous polynomials and prove finite Hardy
degree-domain membership for their smooth projected traces.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace CliffordAnalysis ClassicalAnalysis
open scoped Topology ContDiff BigOperators

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingSphereGradientIBP

open ExistingRadialWeight

variable {m : ℕ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## Rotational derivatives of smooth coordinate traces -/

/-- The spatial angular momentum derivative in a coordinate plane.
Unlike the radial Euler derivative, this depends only on the
restriction to the sphere. -/
def sphereRotationDerivative
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i j : Fin m) (f : E → W) (x : E) : W :=
  fderiv ℝ f x (angularField i j x)

theorem smooth_sphereRotationDerivative
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i j : Fin m) {f : E → W} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sphereRotationDerivative i j f) := by
  have hfield : ContDiff ℝ ∞ (angularField i j) := by
    unfold angularField
    have hi : ContDiff ℝ ∞ (fun x : E => x i) :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
    have hj : ContDiff ℝ ∞ (fun x : E => x j) :=
      (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff
    exact (hi.smul contDiff_const).sub (hj.smul contDiff_const)
  exact (hf.fderiv_right (by simp)).clm_apply hfield

/-- Genuine sphere integration by parts for each angular momentum
derivative. This uses the released rotation-invariance theorem on
the scalar inner-product function. All terms are integrable because
the differentiated restrictions remain continuous on the compact
sphere. This is the ingredient for spectral regularity of smooth
Hardy multipliers; there is no singular KS integral here. -/
theorem integral_inner_sphereRotationDerivative
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (i j : Fin m) (hij : i ≠ j)
    {f g : E → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ θ : unitSphere m,
      inner ℝ (sphereRotationDerivative i j f θ.1) (g θ.1)
      ∂sphereMeasure m) =
    -(∫ θ : unitSphere m,
      inner ℝ (f θ.1) (sphereRotationDerivative i j g θ.1)
      ∂sphereMeasure m) := by
  have hpair : ContDiff ℝ ∞ (fun x => inner ℝ (f x) (g x)) :=
    hf.inner ℝ hg
  have hzero := integral_fderiv_angularField_eq_zero
    (n := m) (h := fun x => inner ℝ (f x) (g x))
    (U := Set.univ) isOpen_univ
    (hpair.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn
    (r := (1 : ℝ)) (fun _ => Set.mem_univ _) hij
  have hder : (fun θ : unitSphere m =>
      fderiv ℝ (fun x => inner ℝ (f x) (g x)) θ.1
        (angularField i j θ.1)) =
    fun θ => inner ℝ (f θ.1) (sphereRotationDerivative i j g θ.1) +
      inner ℝ (sphereRotationDerivative i j f θ.1) (g θ.1) := by
    funext θ
    exact fderiv_inner_apply ℝ ((hf.differentiable (by simp)) θ.1)
      ((hg.differentiable (by simp)) θ.1) (angularField i j θ.1)
  simp only [one_smul] at hzero
  rw [hder] at hzero
  have hf' := (smooth_sphereRotationDerivative i j hf).continuous
  have hg' := (smooth_sphereRotationDerivative i j hg).continuous
  have hleft : Integrable
      (fun θ : unitSphere m =>
        inner ℝ (f θ.1) (sphereRotationDerivative i j g θ.1))
      (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous
      ((hf.continuous.comp continuous_subtype_val).inner
        (𝕜 := ℝ) (hg'.comp continuous_subtype_val))
  have hright : Integrable
      (fun θ : unitSphere m =>
        inner ℝ (sphereRotationDerivative i j f θ.1) (g θ.1))
      (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous
      ((hf'.comp continuous_subtype_val).inner
        (𝕜 := ℝ) (hg.continuous.comp continuous_subtype_val))
  rw [integral_add hleft hright] at hzero
  exact eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using hzero)

/-! ## Realization of the scalar Casimir on smooth sphere traces -/

/-- The scalar spherical Laplace operator on a smooth ambient
coordinate representative. Only tangential rotational derivatives
occur, so it does not depend on an arbitrary radial extension. -/
def smoothSphereCasimir
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → W) (x : E) : W :=
  ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
    sphereRotationDerivative i j (sphereRotationDerivative i j f) x

theorem smooth_smoothSphereCasimir
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → W} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (smoothSphereCasimir f) := by
  unfold smoothSphereCasimir
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    smooth_sphereRotationDerivative i j (smooth_sphereRotationDerivative i j hf)

/-- Twice applying the actual rotational integration-by-parts
identity moves both derivatives to the other argument. -/
theorem integral_inner_sphereRotationDerivative_sq
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (i j : Fin m) (hij : i ≠ j)
    {f g : E → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ θ : unitSphere m,
      inner ℝ (sphereRotationDerivative i j
        (sphereRotationDerivative i j f) θ.1) (g θ.1)
      ∂sphereMeasure m) =
    (∫ θ : unitSphere m,
      inner ℝ (f θ.1) (sphereRotationDerivative i j
        (sphereRotationDerivative i j g) θ.1)
      ∂sphereMeasure m) := by
  rw [integral_inner_sphereRotationDerivative i j hij
    (smooth_sphereRotationDerivative i j hf) hg,
    integral_inner_sphereRotationDerivative i j hij hf
      (smooth_sphereRotationDerivative i j hg), neg_neg]

/-- Full scalar Casimir symmetry on arbitrary smooth sphere traces,
not just polynomial restrictions. -/
theorem integral_inner_smoothSphereCasimir
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f g : E → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ θ : unitSphere m,
      inner ℝ (smoothSphereCasimir f θ.1) (g θ.1)
      ∂sphereMeasure m) =
    (∫ θ : unitSphere m,
      inner ℝ (f θ.1) (smoothSphereCasimir g θ.1)
      ∂sphereMeasure m) := by
  let D := fun i j (f : E → W) =>
    sphereRotationDerivative i j (sphereRotationDerivative i j f)
  have hD (i j : Fin m) {u : E → W} (hu : ContDiff ℝ ∞ u) :
      Continuous (D i j u) :=
    (smooth_sphereRotationDerivative i j
      (smooth_sphereRotationDerivative i j hu)).continuous
  have hL (i j : Fin m) : Integrable
      (fun θ : unitSphere m => inner ℝ (D i j f θ.1) (g θ.1))
      (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous
      (((hD i j hf).comp continuous_subtype_val).inner
        (𝕜 := ℝ) (hg.continuous.comp continuous_subtype_val))
  have hR (i j : Fin m) : Integrable
      (fun θ : unitSphere m => inner ℝ (f θ.1) (D i j g θ.1))
      (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous
      ((hf.continuous.comp continuous_subtype_val).inner
        (𝕜 := ℝ) ((hD i j hg).comp continuous_subtype_val))
  change (∫ θ : unitSphere m, inner ℝ
      (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, D i j f θ.1) (g θ.1)
      ∂sphereMeasure m) =
    ∫ θ : unitSphere m, inner ℝ (f θ.1)
      (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, D i j g θ.1)
      ∂sphereMeasure m
  simp only [sum_inner, inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hL i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hR i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => hL i j),
    integral_finsetSum _ (fun j _ => hR i j)]
  apply Finset.sum_congr rfl
  intro j hj
  exact integral_inner_sphereRotationDerivative_sq i j (Finset.mem_Ioi.mp hj).ne hf hg

/-- Euclidean-coordinate polynomial realization in the same ambient
space as the sphere rotation fields. -/
def realizedPolynomial (P : CliffordPolynomial m) (x : E) :
    EuclideanSpace ℝ (Finset (Fin m)) :=
  cliffordEuclideanCoord m
    (cliffordPolynomialRealize m P (euclideanSpaceEquiv m x))

theorem smooth_realizedPolynomial (P : CliffordPolynomial m) :
    ContDiff ℝ ∞ (realizedPolynomial P) :=
  (cliffordCoordinatesEuclideanEquiv m).contDiff.comp
    ((cliffordPolynomialRealize_smooth P).comp (euclideanSpaceEquiv m).contDiff)

/-- Actual coordinate-direction Fréchet derivative of a polynomial
realization. Compare the affine coordinate line with the exact
coordinate-update derivative already proved by the vendor. -/
theorem fderiv_realizedPolynomial_single
    (P : CliffordPolynomial m) (i : Fin m) (x : E) :
    fderiv ℝ (realizedPolynomial P) x (EuclideanSpace.single i 1) =
      realizedPolynomial (polynomialPartialDerivative i P) x := by
  let e : E := EuclideanSpace.single i 1
  let line : ℝ → E := fun t => x + (t - x i) • e
  have hl : HasDerivAt line e (x i) := by
    change HasDerivAt (fun t : ℝ => x + (t - x i) • e) e (x i)
    have h := ((hasDerivAt_id (x i)).sub_const (x i)).smul_const e
    simpa only [id_eq, one_smul] using h.const_add x
  have hline : ∀ t : ℝ, euclideanSpaceEquiv m (line t) =
      Function.update (euclideanSpaceEquiv m x) i t := by
    intro t
    ext j
    by_cases hj : j = i
    · subst j
      simp [line, e, euclideanSpaceEquiv_apply_coord]
    · simp [line, e, euclideanSpaceEquiv_apply_coord, hj]
  have h0 : line (x i) = x := by simp [line]
  ext A
  let L : EuclideanSpace ℝ (Finset (Fin m)) →L[ℝ] ℝ := EuclideanSpace.proj A
  have hd := (smooth_realizedPolynomial P).differentiable (by simp) x
  have hF : HasFDerivAt (fun y => L (realizedPolynomial P y))
      (L.comp (fderiv ℝ (realizedPolynomial P) x)) (line (x i)) := by
    rw [h0]
    exact L.hasFDerivAt.comp x hd.hasFDerivAt
  have h := hF.comp_hasDerivAt (x i) hl
  have he : (fun t => L (realizedPolynomial P (line t))) =
      fun t => euclideanCliffordCoordinateEquiv m
        (cliffordPolynomialRealize m P
          (Function.update (euclideanSpaceEquiv m x) i t)) A := by
    funext t
    simp only [realizedPolynomial, L, EuclideanSpace.coe_proj, hline] ; rfl
  change HasDerivAt (fun t => L (realizedPolynomial P (line t)))
    ((L.comp (fderiv ℝ (realizedPolynomial P) x)) e) (x i) at h
  rw [he] at h
  exact h.unique
    (cliffordPolynomialRealize_hasDerivAt_coordinate P i
      (euclideanSpaceEquiv m x) A)

/-- The scalar Casimir's formal angular momentum really is
coordinate multiplication followed by the polynomial derivative.
This is a tensor identity with no analytic assumption. -/
theorem polynomialAngularMomentum_eq_coordinatePartial
    (i j : Fin m) (P : CliffordPolynomial m) :
    polynomialAngularMomentum i j P =
      polynomialCoordinateMultiplication i (polynomialPartialDerivative j P) -
      polynomialCoordinateMultiplication j (polynomialPartialDerivative i P) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialAngularMomentum i j (CliffordPolynomial.tmul a p) = _
      simp only [polynomialAngularMomentum_tmul, scalarAngularMomentum_apply,
        polynomialPartialDerivative_tmul, polynomialCoordinateMultiplication_tmul,
        CliffordPolynomial.tmul, TensorProduct.tmul_sub]
  | add P Q hP hQ =>
      simp only [map_add, hP, hQ]
      abel

/-- Tangential Fréchet differentiation and the released formal
angular momentum agree on every polynomial, in genuine Euclidean
Clifford coordinates. -/
theorem sphereRotationDerivative_realizedPolynomial
    (i j : Fin m) (P : CliffordPolynomial m) :
    sphereRotationDerivative i j (realizedPolynomial P) =
      realizedPolynomial (polynomialAngularMomentum i j P) := by
  funext x
  rw [sphereRotationDerivative, angularField, map_sub, map_smul, map_smul,
    fderiv_realizedPolynomial_single, fderiv_realizedPolynomial_single,
    polynomialAngularMomentum_eq_coordinatePartial]
  simp only [realizedPolynomial, map_sub, Pi.sub_apply,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication,
    euclideanSpaceEquiv_apply_coord, map_smul]

/-- The smooth Casimir agrees exactly with the released polynomial
Casimir; hence the existing eigenvalue computation applies. -/
theorem smoothSphereCasimir_realizedPolynomial (P : CliffordPolynomial m) :
    smoothSphereCasimir (realizedPolynomial P) =
      realizedPolynomial (polynomialCasimirH P) := by
  funext x
  unfold smoothSphereCasimir polynomialCasimirH
  simp only [sphereRotationDerivative_realizedPolynomial, realizedPolynomial,
    map_sum, Finset.sum_apply]

/-! ## All finite Hardy degree weights for smooth traces -/

local notation "C" => EuclideanSpace ℝ (Finset (Fin m))

/-- Continuous restriction to the actual sphere L² space. -/
def smoothSphereTrace (f : E → C) (hf : ContDiff ℝ ∞ f) :
    CliffordSphereL2 m :=
  ContinuousMap.toLp 2 (sphereMeasure m) ℝ
    (⟨fun θ : unitSphere m => f θ.1,
      hf.continuous.comp continuous_subtype_val⟩ :
      ContinuousMap (unitSphere m) C)

theorem smoothSphereTrace_ae (f : E → C) (hf : ContDiff ℝ ∞ f) :
    smoothSphereTrace f hf =ᵐ[sphereMeasure m] fun θ => f θ.1 := by
  unfold smoothSphereTrace
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (sphereMeasure m)
    (⟨fun θ : unitSphere m => f θ.1,
      hf.continuous.comp continuous_subtype_val⟩ :
      ContinuousMap (unitSphere m) C)

/-- The smooth Casimir acts on homogeneous monogenic realizations
with the same scalar eigenvalue as the library's polynomial operator. -/
theorem smoothSphereCasimir_homogeneous
    (d : ℕ) (P : CliffordPolynomial m)
    (hP : P ∈ homogeneousMonogenicSubmodule m d) :
    smoothSphereCasimir (realizedPolynomial P) =
      fun x => (-((d : ℝ) * (d + m - 2))) • realizedPolynomial P x := by
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule P).mp hP
  have hharm : P ∈ homogeneousHarmonicSubmodule m d :=
    (mem_homogeneousHarmonicSubmodule P).mpr
      ⟨hhom, PolynomialMonogenic.polynomialHarmonic P hmono⟩
  rw [smoothSphereCasimir_realizedPolynomial, polynomialCasimirH_eq,
    polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule hharm]
  funext x
  simp only [realizedPolynomial, map_smul, Pi.smul_apply]

/-- The degree projection intertwines the genuine smooth Casimir
with the scalar eigenvalue. Only ordinary integral symmetry and
the polynomial test realization are used. -/
theorem starProjection_smoothSphereCasimir_inl
    (f : E → C) (hf : ContDiff ℝ ∞ f) (d : ℕ) :
    (sphericalDiracPiece m (.inl d)).starProjection
        (smoothSphereTrace (smoothSphereCasimir f) (smooth_smoothSphereCasimir hf)) =
      (-((d : ℝ) * (d + m - 2))) •
        (sphericalDiracPiece m (.inl d)).starProjection (smoothSphereTrace f hf) := by
  let K := sphericalMonogenicL2 m d
  let x := smoothSphereTrace (smoothSphereCasimir f) (smooth_smoothSphereCasimir hf)
  let y := smoothSphereTrace f hf
  let c : ℝ := -((d : ℝ) * (d + m - 2))
  change K.starProjection x = c • K.starProjection y
  apply K.eq_starProjection_of_mem_of_inner_eq_zero
  · exact K.smul_mem c (K.starProjection_apply_mem y)
  · intro v hv
    rw [inner_sub_left, real_inner_smul_left,
      Submodule.inner_starProjection_left_eq_right,
      K.starProjection_eq_self_iff.mpr hv]
    obtain ⟨P, hP, rfl⟩ := hv
    have hPsm := smooth_realizedPolynomial P
    have hL : inner ℝ x (sphereRestrictL2 m P) =
        ∫ θ : unitSphere m,
          inner ℝ (smoothSphereCasimir f θ.1) (realizedPolynomial P θ.1)
          ∂sphereMeasure m := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [smoothSphereTrace_ae (smoothSphereCasimir f)
        (smooth_smoothSphereCasimir hf), sphereRestrictL2_ae_eq P] with θ hθ hPθ
      change x θ = _ at hθ
      rw [hθ,hPθ]
      rfl
    have hR : inner ℝ y (sphereRestrictL2 m P) =
        ∫ θ : unitSphere m, inner ℝ (f θ.1) (realizedPolynomial P θ.1)
          ∂sphereMeasure m := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [smoothSphereTrace_ae f hf, sphereRestrictL2_ae_eq P]
        with θ hθ hPθ
      change y θ = _ at hθ
      rw [hθ,hPθ]
      rfl
    rw [hL,hR,integral_inner_smoothSphereCasimir hf hPsm,
      smoothSphereCasimir_homogeneous d P hP]
    simp only [real_inner_smul_right, integral_const_mul, c, sub_self]

/-- The iterated positive elliptic differential expression
(1 − Δ_S)^s applied to an ambient coordinate function. -/
def casimirPower : ℕ → (E → C) → (E → C)
  | 0, f => f
  | s+1, f => fun x => casimirPower s f x -
      smoothSphereCasimir (casimirPower s f) x

theorem smooth_casimirPower (s : ℕ) (f : E → C) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (casimirPower s f) := by
  induction s with
  | zero => exact hf
  | succ s ih => exact ih.sub (smooth_smoothSphereCasimir ih)

theorem starProjection_casimirPower_inl
    (s d : ℕ) (f : E → C) (hf : ContDiff ℝ ∞ f) :
    (sphericalDiracPiece m (.inl d)).starProjection
      (smoothSphereTrace (casimirPower s f) (smooth_casimirPower s f hf)) =
    ((1 + (d : ℝ) * (d + m - 2)) ^ s) •
      (sphericalDiracPiece m (.inl d)).starProjection (smoothSphereTrace f hf) := by
  induction s with
  | zero => simp [casimirPower]
  | succ s ih =>
      let u := casimirPower s f
      have hu := smooth_casimirPower s f hf
      have he : smoothSphereTrace (casimirPower (s+1) f)
          (smooth_casimirPower (s+1) f hf) =
        smoothSphereTrace u hu -
          smoothSphereTrace (smoothSphereCasimir u) (smooth_smoothSphereCasimir hu) := by
        apply Lp.ext
        filter_upwards [smoothSphereTrace_ae (casimirPower (s+1) f)
          (smooth_casimirPower (s+1) f hf),
          Lp.coeFn_sub (smoothSphereTrace u hu)
            (smoothSphereTrace (smoothSphereCasimir u) (smooth_smoothSphereCasimir hu)),
          smoothSphereTrace_ae u hu,
          smoothSphereTrace_ae (smoothSphereCasimir u) (smooth_smoothSphereCasimir hu)]
          with θ h₁ h₂ h₃ h₄
        rw [h₁,h₂,Pi.sub_apply,h₃,h₄] ; rfl
      rw [he,map_sub,starProjection_smoothSphereCasimir_inl u hu d]
      dsimp only [u]
      rw [ih,pow_succ]
      module

/-- All finite degree weights of the actual Hardy projection of a
smooth trace are square summable. The comparison is with the
ordinary L² norm of the smooth elliptic iterate, via the complete
orthogonal decomposition. No boundedness of the unbounded
degree operator on bare L² is asserted. -/
theorem hardyProjection_smoothSphereTrace_mem_degreeDomain
    (hm : 3 ≤ m) (s : ℕ) (f : E → C) (hf : ContDiff ℝ ∞ f) :
    hardyProjection m (smoothSphereTrace f hf) ∈
      diagonalDomain (sphericalDiracPiece m) (ExistingAbelRegularity.degreeWeight m s) := by
  let p := hardyProjection m (smoothSphereTrace f hf)
  let q := smoothSphereTrace (casimirPower s f) (smooth_casimirPower s f hf)
  have hp : p ∈ hardyL2 m := (hardyL2 m).starProjection_apply_mem _
  rw [mem_diagonalDomain]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    (hasSum_norm_sq_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum q).summable
  intro j
  cases j with
  | inr d =>
      rw [ExistingAbelRegularity.starProjection_inr_eq_zero_of_mem_hardyL2 hp,
        smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
  | inl d =>
      have hproj : (sphericalDiracPiece m (.inl d)).starProjection p =
          (sphericalDiracPiece m (.inl d)).starProjection (smoothSphereTrace f hf) := by
        have h := Submodule.starProjection_comp_starProjection_of_le
          (sphericalMonogenicL2_le_hardyL2 (n := m) d)
        exact congrArg (fun L : CliffordSphereL2 m →L[ℝ] CliffordSphereL2 m =>
          L (smoothSphereTrace f hf)) h
      have hq := starProjection_casimirPower_inl s d f hf
      change (sphericalDiracPiece m (.inl d)).starProjection q = _ at hq
      rw [ExistingAbelRegularity.degreeWeight_inl,hproj,hq]
      have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hgap : 0 ≤ (d : ℝ) + m - 3 := by linarith
      have hbase : 1 + (d : ℝ) ≤ 1 + (d : ℝ) * (d + m - 2) := by
        nlinarith [mul_nonneg hd hgap]
      have hn : 0 ≤ 1 + (d : ℝ) := by positivity
      have hcasimirNonneg : 0 ≤ 1 + (d : ℝ) * (d + m - 2) := hn.trans hbase
      have hpow := pow_le_pow_left₀ hn hbase s
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hn _), abs_of_nonneg (pow_nonneg hcasimirNonneg _)]
      exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hn _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) 2

end CliffordAnalysis.SzegoDiagonals.ExistingSphereGradientIBP

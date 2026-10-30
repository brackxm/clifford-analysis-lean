/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereAnalyticExpansion
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Analytic functions on the sphere manifold

[BDS82, 28.4, p. 215]: "an `A`-valued function is said to be analytic on the unit sphere `S^m` if it
is locally analytic on `S^m`". Mathlib makes the unit sphere of `ℝ^{n+1}` an analytic manifold
(`EuclideanSpace.instIsManifoldSphere`, stereographic charts), so this is `ContMDiff (𝓡 n) 𝓘(ℝ, ·)
ω`. This file shows that it agrees with the readings of `CKSmooth/SphereCKExtension.lean` and
`AnalyticFunctional/SphereAnalyticRestriction.lean`, closing the gap between them and the source's
`a(S^m; A)`; `n ≥ 1`.

* `sphereRadialExtension`, `analyticAt_sphereRadialExtension` — **the radial extension**
  `x ↦ g(x/|x|)` of a function analytic on the sphere manifold is analytic at every `x ≠ 0`: on
  the open manifold `ℝ^{n+1} ∖ {0}` the map `x ↦ x/|x|` is analytic into the sphere
  (`ContMDiff.codRestrict_sphere`), and analyticity on an open subset is analyticity there.
* `exists_smoothMonogenicOnNhd_annulus_of_contMDiff` — **the Cauchy–Kowalewski extension**
  [BDS82, 28.4]: `g` analytic on the sphere manifold, read in coordinates, is the trace of a
  function monogenic on an annulus `1 − ε < |x| < 1 + ε`
  (`exists_smoothMonogenicOnNhd_annulus_of_analyticAt` for the radial extension).
* `contMDiff_sphere_of_smoothMonogenicOnNhd` — conversely the trace of a function monogenic on an
  open set containing `S` is analytic on the sphere manifold: a function analytic on an open set
  composed with the inclusion of the sphere (`contMDiff_coe_sphere`).
* `contMDiff_sphere_iff_isStereographicAnalytic` — **the readings agree** [BDS82, 28.4–28.5]: the
  trace of `f` is analytic on the sphere manifold iff `IsStereographicAnalytic f`, iff
  (`isStereographicAnalytic_iff_exists_annulus`) `f` agrees on `S` with a function monogenic in an
  annulus about `S`.
* `contMDiff_sphere_iff_hasGeometricSphericalMonogenicExpansion` — **28.7** [BDS82, 28.7,
  p. 218], `n + 1 ≥ 3`: the trace of `f` is analytic on the sphere manifold iff it is a series of
  surface spherical monogenics with geometric bounds.

## Deviations from the source

`A`-valued functions are read in the coordinates of `Cl_{0,n+1}` and the analytic structure of
the sphere is mathlib's. The module structure and the topology of 28.5 are not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Metric TopologicalSpace
open scoped Manifold ContDiff

namespace CliffordAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial extension `x ↦ g(x/|x|)`, `0` at the origin. -/
def sphereRadialExtension (g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → F) :
    EuclideanSpace ℝ (Fin (n + 1)) → F :=
  fun x => if hx : x = 0 then 0 else g ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

/-- **The radial extension of a function analytic on the sphere manifold is analytic** off the
origin. -/
theorem analyticAt_sphereRadialExtension {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → F}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, F) ω g) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) :
    AnalyticAt ℝ (sphereRadialExtension g) x := by
  set U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hN : ContDiffOn ℝ ω (fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖y‖⁻¹ • y) U := by
    intro y hy
    have hy' : y ≠ 0 := hy
    exact ((contDiffAt_norm ℝ hy').inv (norm_ne_zero_iff.2 hy')).smul contDiffAt_id
      |>.contDiffWithinAt
  have hN' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ω
      (fun y : U =>
        ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (y : EuclideanSpace ℝ (Fin (n + 1)))) :=
    (contMDiffOn_iff_contDiffOn.2 hN).comp_contMDiff contMDiff_subtype_val fun y => y.2
  have hS : ∀ y : U, ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (y : EuclideanSpace ℝ (Fin (n + 1)))
      ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun y => by
    have : (y : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := y.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 this)]
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hc := hg.comp (hN'.codRestrict_sphere hS)
  have hU : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, F) ω
      (fun y : U => sphereRadialExtension g y) ⟨x, hx⟩ := by
    refine (hc ⟨x, hx⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    have : (y : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := y.2
    simp [sphereRadialExtension, this]
    rfl
  exact (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 hU)).analyticAt
/-- **The Cauchy–Kowalewski extension of a function analytic on the sphere manifold**
[BDS82, 28.4, p. 215], `n ≥ 1`: for `g` analytic on `S^n` (`ContMDiff (𝓡 n) 𝓘(ℝ, ·) ω`, mathlib's
analytic manifold structure on the sphere), read in coordinates, some `F` monogenic on an annulus
`1 − ε < |x| < 1 + ε`, `0 < ε < 1`, has `F = g` on `S^n`. -/
theorem exists_smoothMonogenicOnNhd_annulus_of_contMDiff (hn : n ≠ 0)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanCliffordCoordinates (n + 1)}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ω g) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd F (euclideanAnnulus 0 (1 - ε) (1 + ε)) ∧
        ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          euclideanCliffordCoordinateEquiv (n + 1) (F (euclideanSpaceEquiv (n + 1) v)) = g v := by
  obtain ⟨f, hfdef⟩ : ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f = fun x => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (sphereRadialExtension g ((euclideanSpaceEquiv (n + 1)).symm x)) := ⟨_, rfl⟩
  have hcf : cliffordCoordinates f =
      sphereRadialExtension g ∘ (euclideanSpaceEquiv (n + 1)).symm := by
    funext x; simp [hfdef, cliffordCoordinates_apply]
  have hf : ∀ x, euclideanNormSq x = 1 → AnalyticAt ℝ (cliffordCoordinates f) x := fun x hx => by
    have hx0 : (euclideanSpaceEquiv (n + 1)).symm x ≠ 0 := fun h => by
      have := norm_euclideanSpaceEquiv_symm x
      rw [h, norm_zero, euclideanNorm, hx, Real.sqrt_one] at this
      norm_num at this
    rw [hcf]
    exact (analyticAt_sphereRadialExtension hg hx0).comp
      (((euclideanSpaceEquiv (n + 1)).symm : EuclideanPoint (n + 1) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).analyticAt x)
  obtain ⟨ε, hε0, hε1, F, hF, hFf⟩ := exists_smoothMonogenicOnNhd_annulus_of_analyticAt hn hf
  refine ⟨ε, hε0, hε1, F, hF, fun v => ?_⟩
  have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have hv0 : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h => by
    rw [h, norm_zero] at hv; exact zero_ne_one hv
  rw [hFf _ (euclideanNormSq_euclideanSpaceEquiv_unitSphere v), hfdef]
  simp only [ContinuousLinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
    sphereRadialExtension, hv0, ↓reduceDIte]
  congr 1
  ext1
  simp [hv]

/-- **A function monogenic about the sphere is analytic on the sphere manifold**: the trace of
`F`, monogenic on an open `U ⊇ S`, read in coordinates, is `ContMDiff (𝓡 n) 𝓘(ℝ, ·) ω`;
`n + 1 ≥ 2`. -/
theorem contMDiff_sphere_of_smoothMonogenicOnNhd (hn : 2 ≤ n + 1)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hSU : ∀ x, euclideanNormSq x = 1 → x ∈ U) (hF : SmoothMonogenicOnNhd F U) :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ω
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        euclideanCliffordCoordinateEquiv (n + 1) (F (euclideanSpaceEquiv (n + 1) v))) := by
  obtain ⟨hs, hd⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hF
  have hA := analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn hU (hs.cliffordContDiffOn 2) hd
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact (contMDiffOn_iff_contDiffOn.2 (hA.contDiffOn ((hU.preimage
    (euclideanSpaceEquiv (n + 1)).continuous).uniqueDiffOn))).comp_contMDiff contMDiff_coe_sphere
    fun v => hSU _ (euclideanNormSq_euclideanSpaceEquiv_unitSphere v)

/-- **Analytic on the sphere manifold, in the stereographic charts, and traces of monogenic
functions** [BDS82, 28.4–28.5, pp. 215–216], `n ≥ 1`: the trace of `f` on `S^n`, read in
coordinates, is analytic on mathlib's analytic manifold `S^n` exactly when
`IsStereographicAnalytic f` — and so (`isStereographicAnalytic_iff_exists_annulus`) exactly when
`f` agrees on `S^n` with a function monogenic in an annulus about it. -/
theorem contMDiff_sphere_iff_isStereographicAnalytic (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ω
        (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          euclideanCliffordCoordinateEquiv (n + 1) (f (euclideanSpaceEquiv (n + 1) v))) ↔
      IsStereographicAnalytic f := by
  have hS : ∀ x : EuclideanPoint (n + 1), euclideanNormSq x = 1 →
      ∃ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, euclideanSpaceEquiv (n + 1) v = x :=
    fun x hx => ⟨⟨(euclideanSpaceEquiv (n + 1)).symm x, by
      rw [mem_sphere_zero_iff_norm, norm_euclideanSpaceEquiv_symm, euclideanNorm, hx,
        Real.sqrt_one]⟩, by simp⟩
  rw [isStereographicAnalytic_iff_exists_annulus hn]
  constructor
  · intro hg
    obtain ⟨ε, hε0, hε1, F, hF, hFg⟩ := exists_smoothMonogenicOnNhd_annulus_of_contMDiff hn hg
    refine ⟨ε, hε0, hε1, F, hF, fun x hx => ?_⟩
    obtain ⟨v, rfl⟩ := hS x hx
    exact (euclideanCliffordCoordinateEquiv (n + 1)).injective (hFg v)
  · rintro ⟨ε, hε0, -, F, hF, hFf⟩
    have h := contMDiff_sphere_of_smoothMonogenicOnNhd (by omega) (isOpen_euclideanAnnulus _ _ _)
      (fun x hx => by
        have h1 : euclideanNorm (x - 0) = 1 := by rw [sub_zero, euclideanNorm, hx, Real.sqrt_one]
        exact ⟨by rw [h1]; linarith, by rw [h1]; linarith⟩) hF
    convert h using 2 with v
    rw [hFf _ (euclideanNormSq_euclideanSpaceEquiv_unitSphere v)]

/-- **28.7 for functions analytic on the sphere manifold** [BDS82, 28.7, p. 218], `n + 1 ≥ 3`:
the trace of `f` on `S^n` is analytic on mathlib's analytic manifold `S^n` exactly when it is a
series of surface spherical monogenics with geometric bounds. -/
theorem contMDiff_sphere_iff_hasGeometricSphericalMonogenicExpansion (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ω
        (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          euclideanCliffordCoordinateEquiv (n + 1) (f (euclideanSpaceEquiv (n + 1) v))) ↔
      HasGeometricSphericalMonogenicExpansion f := by
  rw [contMDiff_sphere_iff_isStereographicAnalytic (by omega),
    isStereographicAnalytic_iff_hasGeometricSphericalMonogenicExpansion hn]

end CliffordAnalysis

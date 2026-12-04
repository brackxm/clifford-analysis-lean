/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereAnalyticTrace
public import CliffordAnalysis.Spherical.CauchyKernelSingularity

/-!
# The Cauchy–Kowalewski extension for functions analytic at the points of the sphere

[BDS82, 28.4, p. 215; 28.5, p. 216] with `a(S^n)` read in mathlib's terms: a function whose
coordinates are analytic (`AnalyticAt ℝ`) at every point of the unit sphere `S ⊆ ℝ^{n+1}`
agrees on `S` with a function monogenic in an annulus about `S`; `n ≥ 1`. This removes the
chart-based reading `IsStereographicAnalytic` from the hypothesis of
`exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic`.

* `analyticAt_euclideanNormSq`, `analyticAt_inversionMap` — `|x|²` is analytic, and so is
  `x ↦ x/|x|²` off `0`.
* `analyticAt_cliffordCoordinates_of_smoothMonogenicOnNhd` — monogenic functions are analytic
  in coordinates on `EuclideanPoint n`, `n ≥ 2`
  (`analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac` read through `euclideanSpaceEquiv`).
* `analyticAt_cliffordCoordinates_smoothSphereReflection` — the Kelvin reflection in a sphere
  preserves analyticity: the Cauchy kernel factor is analytic off its pole, being monogenic, the
  reflected point is analytic, and the product is a continuous bilinear map in coordinates.
* `isStereographicAnalytic_of_analyticAt` — **analytic at the points of `S` implies analytic in
  the stereographic charts**: the reflection about a pole is analytic on `x₀ = 0`, its `Cl_{0,n}`
  components are linear in it, and analytic functions have multiple power series
  (`hasMultiPowerSeriesAt_of_analyticAt`).
* `IsStereographicAnalytic.congr_sphere` — the chart reading sees only the values on `S`.
* `exists_smoothMonogenicOnNhd_annulus_of_analyticAt` — **the Cauchy–Kowalewski extension**
  [BDS82, 28.4]: if the coordinates of `f` are analytic at every point of `S`, then `f` agrees on
  `S` with a function monogenic on `1 − ε < |x| < 1 + ε`, `0 < ε < 1`.
* `isStereographicAnalytic_iff_exists_analyticAt` — **the readings agree** [BDS82, 28.4–28.5]:
  analytic in the two charts iff equal on `S` to a function analytic at every point of `S`; with
  `isStereographicAnalytic_iff_exists_annulus`, iff equal on `S` to a function monogenic in an
  annulus about `S`.

## Deviations from the source

The source's `a(S^m; A)` consists of the functions locally analytic on the manifold `S^m`. Here the
hypothesis asks for a function on `ℝ^{n+1}` analytic at the points of `S`, which restricts to such a
function; that every function locally analytic on `S^m` is such a restriction, through `x ↦
f(x/|x|)`, is `AnalyticFunctional/SphereManifoldAnalytic.lean`. The two readings of this file and of
`CKSmooth/SphereCKExtension.lean` are proved equivalent. The module structure of 28.5 is
`AnalyticFunctional/SphereAnalyticModule.lean`; its topology is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- A coordinate `x ↦ xⱼ` is analytic. -/
theorem analyticAt_euclideanPoint_apply (y : EuclideanPoint n) (j : Fin n) :
    AnalyticAt ℝ (fun x : EuclideanPoint n => x j) y :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).analyticAt y

/-- `|x|²` is analytic. -/
theorem analyticAt_euclideanNormSq (y : EuclideanPoint n) :
    AnalyticAt ℝ (fun x : EuclideanPoint n => euclideanNormSq x) y := by
  unfold euclideanNormSq
  exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_euclideanPoint_apply y i).pow 2

/-- The inversion `x ↦ x/|x|²` is analytic off the origin. -/
theorem analyticAt_inversionMap {y : EuclideanPoint n} (hy : y ≠ 0) :
    AnalyticAt ℝ inversionMap y :=
  AnalyticAt.pi fun j => (analyticAt_euclideanPoint_apply y j).mul
    ((analyticAt_euclideanNormSq y).inv (euclideanNormSq_ne_zero hy))

/-- **Monogenic functions are analytic**, in coordinates on `EuclideanPoint n`, `n ≥ 2`. -/
theorem analyticAt_cliffordCoordinates_of_smoothMonogenicOnNhd (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothMonogenicOnNhd f Ω) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    AnalyticAt ℝ (cliffordCoordinates f) x := by
  obtain ⟨hs, hd⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  have hA := analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn hΩ (hs.cliffordContDiffOn 2) hd
  have h := (hA ((euclideanSpaceEquiv n).symm x) (by simpa using hx)).comp
    (((euclideanSpaceEquiv n).symm : EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n)).analyticAt x)
  convert h using 1
  funext y
  simp [cliffordCoordinatesL2]

/-- **The reflection in a sphere preserves analyticity**, in coordinates, `N ≥ 2`: if `f` is
analytic at the reflected point `u + R² (z − u)/|z − u|²`, `z ≠ u`, then `R_S f` is analytic
at `z`; the Cauchy kernel factor is analytic, being monogenic. -/
theorem analyticAt_cliffordCoordinates_smoothSphereReflection {N : ℕ} (hN : 2 ≤ N)
    {f : EuclideanPoint N → EuclideanCliffordAlgebra N} {u z : EuclideanPoint N} {R : ℝ}
    (hz : z ≠ u) (hf : AnalyticAt ℝ (cliffordCoordinates f) (u + R ^ 2 • inversionMap (z - u))) :
    AnalyticAt ℝ (cliffordCoordinates (smoothSphereReflection u R f)) z := by
  have hK : AnalyticAt ℝ (cliffordCoordinates fun y => cauchyKernel N (y - u)) z :=
    analyticAt_cliffordCoordinates_of_smoothMonogenicOnNhd hN isOpen_compl_singleton
      (fun x hx => smoothMonogenicAt_cauchyKernel_sub hx) hz
  have hsub : AnalyticAt ℝ (fun y : EuclideanPoint N => y - u) z :=
    analyticAt_id.sub analyticAt_const
  have hJ : AnalyticAt ℝ (fun y : EuclideanPoint N => inversionMap (y - u)) z :=
    AnalyticAt.comp (g := inversionMap) (f := fun y : EuclideanPoint N => y - u)
      (analyticAt_inversionMap (sub_ne_zero.2 hz)) hsub
  have hσ : AnalyticAt ℝ (fun y : EuclideanPoint N => u + R ^ 2 • inversionMap (y - u)) z :=
    analyticAt_const.add (hJ.const_smul (c := R ^ 2))
  have hfσ : AnalyticAt ℝ (fun y => cliffordCoordinates f (u + R ^ 2 • inversionMap (y - u))) z :=
    AnalyticAt.comp (g := cliffordCoordinates f)
      (f := fun y : EuclideanPoint N => u + R ^ 2 • inversionMap (y - u)) hf hσ
  have hB := AnalyticAt.comp
    (g := fun q : EuclideanCliffordCoordinates N × EuclideanCliffordCoordinates N =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := N))) q.1 q.2)
    ((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := N))).analyticAt_bilinear _)
    (hK.prod hfσ)
  have he : cliffordCoordinates (smoothSphereReflection u R f) = fun y => R ^ (N - 1) •
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := N)))
        (cliffordCoordinates (fun y => cauchyKernel N (y - u)) y)
        (cliffordCoordinates f (u + R ^ 2 • inversionMap (y - u))) := by
    funext y
    simp only [cliffordCoordinates_apply, LinearMap.coe_toContinuousLinearMap',
      cliffordCoordinateMul_apply, smoothSphereReflection, map_smul]
  rw [he]
  exact hB.const_smul (c := R ^ (N - 1))

/-- **A function analytic at the points of the sphere is analytic in the stereographic charts**,
`n ≥ 1`: if the coordinates of `f` are analytic, in mathlib's sense, at every point of the unit
sphere, then `IsStereographicAnalytic f`. The Kelvin reflection about a pole is analytic on the
hyperplane `x₀ = 0`, which it maps into the sphere; its `Cl_{0,n}` components are linear in it, and
analytic functions have multiple power series (`hasMultiPowerSeriesAt_of_analyticAt`). -/
theorem isStereographicAnalytic_of_analyticAt (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ∀ x, euclideanNormSq x = 1 → AnalyticAt ℝ (cliffordCoordinates f) x) :
    IsStereographicAnalytic f := by
  intro s hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  -- the components `ψ(b) + ψ(c) e₀`, linearly
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : (EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n) →ₗ[ℝ]
      EuclideanCliffordAlgebra (n + 1), Φ = LinearMap.coprod (ckIdentification n).toLinearMap
        (LinearMap.mulRight ℝ (ckE0 n) ∘ₗ (ckIdentification n).toLinearMap) := ⟨_, rfl⟩
  have hΦ : ∀ q, Φ q = ckIdentification n q.1 + ckIdentification n q.2 * ckE0 n := fun q => by
    rw [hΦdef]; rfl
  have hΦb : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun q hq => ?_, fun a => ?_⟩
    · rw [hΦ] at hq
      obtain ⟨h1, h2⟩ := eq_zero_of_ckIdentification_add_mul_ckE0_eq_zero hq
      exact Prod.ext h1 h2
    · obtain ⟨b, c, hbc⟩ := exists_ckIdentification_add_mul_ckE0 (n := n) a
      exact ⟨(b, c), by rw [hΦ, hbc]⟩
  obtain ⟨L, hLdef⟩ : ∃ L : EuclideanCliffordAlgebra (n + 1) ≃ₗ[ℝ]
      (EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n),
      L = (LinearEquiv.ofBijective Φ hΦb).symm := ⟨_, rfl⟩
  have hL : ∀ a, ckIdentification n (L a).1 + ckIdentification n (L a).2 * ckE0 n = a :=
    fun a => by
      rw [← hΦ, hLdef]
      exact (LinearEquiv.ofBijective Φ hΦb).apply_symm_apply a
  -- the reflection is analytic on the hyperplane
  have hz : ∀ y : EuclideanPoint n, (ckPointEquiv n).symm ((0 : ℝ), y) 0 = 0 := fun y => by
    simp
  have hg : ∀ y : EuclideanPoint n, AnalyticAt ℝ
      (cliffordCoordinates (smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f))
        ((ckPointEquiv n).symm ((0 : ℝ), y)) := fun y => by
    refine analyticAt_cliffordCoordinates_smoothSphereReflection (by omega) (fun h => hs0 ?_)
      (hf _ (euclideanNormSq_sphereReflectionPoint_of_zero hs (hz y)))
    have := congrFun h 0
    rwa [hz y, Pi.single_eq_same, eq_comm] at this
  have hP : ∀ P : (EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n) →ₗ[ℝ]
      EuclideanCliffordAlgebra n, ∀ y, HasMultiPowerSeriesAt (fun y' =>
        P (L (smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f
          ((ckPointEquiv n).symm ((0 : ℝ), y'))))) y := fun P y => by
    refine hasMultiPowerSeriesAt_of_analyticAt ?_
    obtain ⟨T, hT⟩ : ∃ T : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
        EuclideanCliffordCoordinates n, T = LinearMap.toContinuousLinearMap
          ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ P ∘ₗ L.toLinearMap ∘ₗ
            (euclideanCliffordCoordinateEquiv (n + 1)).symm.toLinearMap) := ⟨_, rfl⟩
    have hi : AnalyticAt ℝ (fun y' : EuclideanPoint n => (ckPointEquiv n).symm ((0 : ℝ), y')) y :=
      (((ckPointEquiv n).symm : ℝ × EuclideanPoint n →L[ℝ] EuclideanPoint (n + 1)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n))).analyticAt y
    have h1 : AnalyticAt ℝ (fun y' : EuclideanPoint n => cliffordCoordinates
        (smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f)
          ((ckPointEquiv n).symm ((0 : ℝ), y'))) y :=
      AnalyticAt.comp (g := cliffordCoordinates
          (smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f))
        (f := fun y' : EuclideanPoint n => (ckPointEquiv n).symm ((0 : ℝ), y')) (hg y) hi
    have h := AnalyticAt.comp (g := T) (f := fun y' : EuclideanPoint n => cliffordCoordinates
        (smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f) ((ckPointEquiv n).symm ((0 : ℝ), y')))
      (T.analyticAt _) h1
    convert h using 1
    funext y'
    simp [hT, cliffordCoordinates_apply]
  exact ⟨_, _, hP (LinearMap.fst ℝ _ _), hP (LinearMap.snd ℝ _ _), fun y => (hL _).symm⟩

/-- `IsStereographicAnalytic` sees only the values on the unit sphere. -/
theorem IsStereographicAnalytic.congr_sphere
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : IsStereographicAnalytic g) (hfg : ∀ x, euclideanNormSq x = 1 → g x = f x) :
    IsStereographicAnalytic f := by
  intro s hs
  obtain ⟨h₁, h₂, hh₁, hh₂, hgh⟩ := hg s hs
  refine ⟨h₁, h₂, hh₁, hh₂, fun y => ?_⟩
  rw [← hgh y]
  exact smoothSphereReflection_congr_point (hfg _
    (euclideanNormSq_sphereReflectionPoint_of_zero hs (by simp))).symm

/-- **The Cauchy–Kowalewski extension of an analytic function on the unit sphere** [BDS82, 28.4,
p. 215], `n ≥ 1`, with analyticity in mathlib's sense: if the coordinates of `f` are analytic at
every point of the unit sphere, then `f` agrees on the sphere with a function monogenic in an
annulus `1 − ε < |x| < 1 + ε`, `0 < ε < 1`, unique on the common annulus
(`eqOn_of_sphere_annulus`). -/
theorem exists_smoothMonogenicOnNhd_annulus_of_analyticAt (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ∀ x, euclideanNormSq x = 1 → AnalyticAt ℝ (cliffordCoordinates f) x) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd F (euclideanAnnulus 0 (1 - ε) (1 + ε)) ∧
        ∀ x, euclideanNormSq x = 1 → F x = f x :=
  exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic hn
    (isStereographicAnalytic_of_analyticAt hn hf)

/-- **The three readings of analyticity on the sphere agree** [BDS82, 28.4–28.5, pp. 215–216],
`n ≥ 1`: `f` is analytic in the two stereographic charts exactly when it agrees on the unit sphere
with a function whose coordinates are analytic, in mathlib's sense, at every point of the sphere
— and, by `isStereographicAnalytic_iff_exists_annulus`, exactly when it agrees there with a
function monogenic in an annulus about the sphere. -/
theorem isStereographicAnalytic_iff_exists_analyticAt (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} :
    IsStereographicAnalytic f ↔
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        (∀ x, euclideanNormSq x = 1 → AnalyticAt ℝ (cliffordCoordinates g) x) ∧
          ∀ x, euclideanNormSq x = 1 → g x = f x := by
  refine ⟨fun hf => ?_, fun ⟨g, hg, hgf⟩ =>
    (isStereographicAnalytic_of_analyticAt hn hg).congr_sphere hgf⟩
  obtain ⟨ε, hε0, -, F, hF, hFf⟩ :=
    exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic hn hf
  refine ⟨F, fun x hx => analyticAt_cliffordCoordinates_of_smoothMonogenicOnNhd (by omega)
    (isOpen_euclideanAnnulus _ _ _) hF ?_, hFf⟩
  have h1 : euclideanNorm (x - 0) = 1 := by rw [sub_zero, euclideanNorm, hx, Real.sqrt_one]
  exact ⟨by rw [h1]; linarith, by rw [h1]; linarith⟩

end CliffordAnalysis

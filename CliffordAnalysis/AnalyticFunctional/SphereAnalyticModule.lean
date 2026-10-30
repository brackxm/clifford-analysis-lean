/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereManifoldAnalytic
public import CliffordAnalysis.AnalyticFunctional.SphericalTransformDirac

/-!
# The modules of 28.5: analytic functions on the sphere and monogenic germs

[BDS82, 28.5, p. 216], the algebraic part: `a(S^n)` and
`M(S^n) = lim ind_{ε → 0} M(B(0, 1 + ε) ∖ B̄(0, 1 − ε))` are isomorphic right `A`-modules, here
`A = Cl_{0,n+1}`, `n ≥ 1`; the right action `g ↦ g a` is the action of the opposite algebra
`Aᵐᵒᵖ`. The topology is not formalized.

* `analyticSphereSubmodule` — `a(S^n)`: the functions on the sphere whose coordinates are
  analytic on mathlib's analytic manifold `S^n` (`ContMDiff (𝓡 n) 𝓘(ℝ, ·) ω`), an
  `Aᵐᵒᵖ`-submodule.
* `monogenicAnnulusSubmodule` — the functions monogenic on `1 − ε < |x| < 1 + ε`, an
  `Aᵐᵒᵖ`-submodule (`SmoothMonogenicAt.mul_const`); `monogenicAnnulusSubmodule_anti`.
* `sphereTraceMap` — the trace on the sphere, `Aᵐᵒᵖ`-linear, compatible with restriction
  (`sphereTraceMap_comp_inclusion`); its range lies in `a(S^n)` (`range_sphereTraceMap_le`).
* `mem_ker_sphereTraceMap_iff` — its kernel is the functions vanishing on the annulus, by the
  uniqueness theorem; `sphereGermEquiv` — so the germs on one annulus are isomorphic to their
  traces; `eqOn_of_sphereTraceMap_eq` — two functions on two annuli with the same trace agree on
  the smaller one, so the trace is injective on germs about the sphere.
* `mem_analyticSphereSubmodule_iff`, `analyticSphereSubmodule_eq_iSup` — **the isomorphism**
  [BDS82, 28.5]: `a(S^n)` is the increasing union over `0 < ε < 1` of the traces of the functions
  monogenic on the annuli (`exists_smoothMonogenicOnNhd_annulus_of_contMDiff`), i.e. the image of
  the inductive limit, on which the trace is injective.

## Deviations from the source

Here the inductive limit is represented by its image, the increasing union of the ranges of the
trace maps, together with the injectivity of the trace on germs (`mem_ker_sphereTraceMap_iff`,
`eqOn_of_sphereTraceMap_eq`) and the compatibility with the restriction maps; it is built as a
module, with the isomorphism, in `AnalyticFunctional/SphereGermLimit.lean`. The source's
inductive-limit topology and the topology carried to `a(S^n)` are not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The right `Cl_{0,n+1}`-module `a(S^n)`** of functions on the unit sphere analytic on
mathlib's analytic manifold `S^n`, read in coordinates [BDS82, 28.4, p. 215]; the right action
`g ↦ g a` is the action of the opposite algebra. -/
def analyticSphereSubmodule (n : ℕ) : Submodule (EuclideanCliffordAlgebra (n + 1))ᵐᵒᵖ
    (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanCliffordAlgebra (n + 1)) where
  carrier := {g | ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ω
    fun v => euclideanCliffordCoordinateEquiv (n + 1) (g v)}
  zero_mem' := by
    simp only [mem_ofPred_eq, Pi.zero_apply, map_zero]
    exact contMDiff_const
  add_mem' := fun {g h} hg hh => by
    simp only [mem_ofPred_eq, Pi.add_apply, map_add] at hg hh ⊢
    exact hg.add hh
  smul_mem' := fun c g hg => by
    simp only [mem_ofPred_eq] at hg ⊢
    have h := (cliffordCoordinateMap (LinearMap.mulRight ℝ c.unop)).contMDiff.comp hg
    convert h using 1
    funext v
    simp [cliffordCoordinateMap_apply, MulOpposite.smul_eq_mul_unop]

/-- The right `Cl_{0,n+1}`-module of functions monogenic on the annulus
`1 − ε < |x| < 1 + ε` [BDS82, 28.5, p. 216]. -/
def monogenicAnnulusSubmodule (n : ℕ) (ε : ℝ) : Submodule (EuclideanCliffordAlgebra (n + 1))ᵐᵒᵖ
    (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) where
  carrier := {F | SmoothMonogenicOnNhd F (euclideanAnnulus 0 (1 - ε) (1 + ε))}
  zero_mem' := fun _ _ => smoothMonogenicAt_zero
  add_mem' := fun hF hG x hx => (hF x hx).add (hG x hx)
  smul_mem' := fun c F hF x hx => by
    convert (hF x hx).mul_const c.unop using 1

/-- **The trace on the unit sphere**, right `Cl_{0,n+1}`-linear. -/
def sphereTraceMap (n : ℕ) (ε : ℝ) : monogenicAnnulusSubmodule n ε →ₗ[(EuclideanCliffordAlgebra
    (n + 1))ᵐᵒᵖ] (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanCliffordAlgebra (n + 1))
    where
  toFun F v := (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (euclideanSpaceEquiv (n + 1) v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sphereTraceMap_apply (ε : ℝ) (F : monogenicAnnulusSubmodule n ε)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereTraceMap n ε F v = (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
      (euclideanSpaceEquiv (n + 1) v) := rfl

/-- The unit sphere lies in the annulus `1 − ε < |x| < 1 + ε`, `ε > 0`. -/
theorem mem_euclideanAnnulus_of_euclideanNormSq_eq_one {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x = 1) :
    x ∈ euclideanAnnulus 0 (1 - ε) (1 + ε) := by
  have h1 : euclideanNorm (x - 0) = 1 := by rw [sub_zero, euclideanNorm, hx, Real.sqrt_one]
  exact ⟨by rw [h1]; linarith, by rw [h1]; linarith⟩

/-- Every point of `|x|² = 1` is the image of a point of `S^n`. -/
theorem exists_euclideanSpaceEquiv_sphere_eq {x : EuclideanPoint (n + 1)}
    (hx : euclideanNormSq x = 1) :
    ∃ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, euclideanSpaceEquiv (n + 1) v = x :=
  ⟨⟨(euclideanSpaceEquiv (n + 1)).symm x, by
    rw [mem_sphere_zero_iff_norm, norm_euclideanSpaceEquiv_symm, euclideanNorm, hx,
      Real.sqrt_one]⟩, by simp⟩

/-- **Traces are analytic on the sphere**: the range of the trace lies in `a(S^n)`, `ε > 0`. -/
theorem range_sphereTraceMap_le (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    LinearMap.range (sphereTraceMap n ε) ≤ analyticSphereSubmodule n := by
  rintro g ⟨F, rfl⟩
  exact contMDiff_sphere_of_smoothMonogenicOnNhd (by omega) (isOpen_euclideanAnnulus _ _ _)
    (fun x hx => mem_euclideanAnnulus_of_euclideanNormSq_eq_one hε hx) F.2

/-- **The kernel of the trace** [BDS82, 28.4–28.5, p. 216], `0 < ε ≤ 1`, `n ≥ 1`: a function
monogenic on the annulus has trace `0` exactly when it vanishes on the annulus; so the trace is
injective on germs. -/
theorem mem_ker_sphereTraceMap_iff (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (F : monogenicAnnulusSubmodule n ε) :
    F ∈ LinearMap.ker (sphereTraceMap n ε) ↔
      EqOn (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) 0
        (euclideanAnnulus 0 (1 - ε) (1 + ε)) := by
  constructor
  · intro hF
    have h := eqOn_of_sphere_annulus (by omega) (g := fun _ => 0) (R₁ := 1 - ε) (R₂ := 1 + ε)
      (R₁' := 1 - ε) (R₂' := 1 + ε) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) F.2 (fun _ _ => smoothMonogenicAt_zero)
      (fun x hx => by
        obtain ⟨v, rfl⟩ := exists_euclideanSpaceEquiv_sphere_eq hx
        exact congrFun (LinearMap.mem_ker.1 hF) v)
    simp only [max_self, min_self] at h
    exact h
  · intro hF
    refine LinearMap.mem_ker.2 (funext fun v => ?_)
    exact hF (mem_euclideanAnnulus_of_euclideanNormSq_eq_one hε
      (euclideanNormSq_euclideanSpaceEquiv_unitSphere v))

/-- **The germs on one annulus**: the functions monogenic on `1 − ε < |x| < 1 + ε`, modulo those
vanishing there (`mem_ker_sphereTraceMap_iff`), are right-linearly isomorphic to their traces. -/
def sphereGermEquiv (n : ℕ) (ε : ℝ) :
    (monogenicAnnulusSubmodule n ε ⧸ LinearMap.ker (sphereTraceMap n ε)) ≃ₗ[
      (EuclideanCliffordAlgebra (n + 1))ᵐᵒᵖ] LinearMap.range (sphereTraceMap n ε) :=
  LinearMap.quotKerEquivRange _

/-- Shrinking the annulus enlarges the space of monogenic functions. -/
theorem monogenicAnnulusSubmodule_anti {ε ε' : ℝ} (h : ε' ≤ ε) :
    monogenicAnnulusSubmodule n ε ≤ monogenicAnnulusSubmodule n ε' := fun _ hF x hx =>
  hF x ⟨by have := hx.1; linarith, by have := hx.2; linarith⟩

/-- **The traces are compatible with restriction**: for `ε' ≤ ε`, the trace from the larger
annulus is the trace from the smaller one after restriction. -/
theorem sphereTraceMap_comp_inclusion {ε ε' : ℝ} (h : ε' ≤ ε) :
    sphereTraceMap n ε' ∘ₗ Submodule.inclusion (monogenicAnnulusSubmodule_anti h) =
      sphereTraceMap n ε := rfl

theorem range_sphereTraceMap_anti {ε ε' : ℝ} (h : ε' ≤ ε) :
    LinearMap.range (sphereTraceMap n ε) ≤ LinearMap.range (sphereTraceMap n ε') := by
  rw [← sphereTraceMap_comp_inclusion h]
  exact LinearMap.range_comp_le_range _ _

/-- **`a(S^n)` is the union of the traces** [BDS82, 28.5, p. 216], `n ≥ 1`: a function on the
sphere is analytic exactly when it is the trace of a function monogenic on some annulus
`1 − ε < |x| < 1 + ε`, `0 < ε < 1`. -/
theorem mem_analyticSphereSubmodule_iff (hn : n ≠ 0)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanCliffordAlgebra (n + 1)} :
    g ∈ analyticSphereSubmodule n ↔
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ g ∈ LinearMap.range (sphereTraceMap n ε) := by
  refine ⟨fun hg => ?_, fun ⟨ε, hε, _, hg⟩ => range_sphereTraceMap_le hn hε hg⟩
  obtain ⟨ε, hε0, hε1, F, hF, hFg⟩ := exists_smoothMonogenicOnNhd_annulus_of_contMDiff hn hg
  exact ⟨ε, hε0, hε1, ⟨F, hF⟩, funext fun v =>
    (euclideanCliffordCoordinateEquiv (n + 1)).injective (hFg v)⟩

/-- **`a(S^n)` as the inductive limit of the traces** [BDS82, 28.5, p. 216], `n ≥ 1`, as right
`Cl_{0,n+1}`-modules: `a(S^n) = ⋃_{0 < ε < 1} trace(M(1 − ε < |x| < 1 + ε))`, an increasing
union (`range_sphereTraceMap_anti`) of copies of the germ spaces (`sphereGermEquiv`). -/
theorem analyticSphereSubmodule_eq_iSup (hn : n ≠ 0) :
    analyticSphereSubmodule n =
      ⨆ ε : Ioo (0 : ℝ) 1, LinearMap.range (sphereTraceMap n (ε : ℝ)) := by
  have hdir : Directed (· ≤ ·) fun ε : Ioo (0 : ℝ) 1 =>
      LinearMap.range (sphereTraceMap n (ε : ℝ)) := fun a b =>
    ⟨⟨min a b, lt_min a.2.1 b.2.1, (min_le_left _ _).trans_lt a.2.2⟩,
      range_sphereTraceMap_anti (min_le_left _ _), range_sphereTraceMap_anti (min_le_right _ _)⟩
  have hne : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  ext g
  rw [Submodule.mem_iSup_of_directed _ hdir, mem_analyticSphereSubmodule_iff hn]
  exact ⟨fun ⟨ε, h0, h1, hg⟩ => ⟨⟨ε, h0, h1⟩, hg⟩, fun ⟨ε, hg⟩ => ⟨ε, ε.2.1, ε.2.2, hg⟩⟩

/-- **The trace is injective on germs** [BDS82, 28.5, p. 216], `n ≥ 1`: functions monogenic on
two annuli, `0 < ε ≤ 1`, `0 < ε'`, with the same trace agree on the smaller annulus, so define
the same germ about the sphere. -/
theorem eqOn_of_sphereTraceMap_eq (hn : n ≠ 0) {ε ε' : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε' : 0 < ε') (F : monogenicAnnulusSubmodule n ε)
    (G : monogenicAnnulusSubmodule n ε') (h : sphereTraceMap n ε F = sphereTraceMap n ε' G) :
    EqOn (F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) G
      (euclideanAnnulus 0 (1 - min ε ε') (1 + min ε ε')) := by
  have he := eqOn_of_sphere_annulus (by omega) (R₁ := 1 - ε) (R₂ := 1 + ε) (R₁' := 1 - ε')
    (R₂' := 1 + ε') (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) F.2 G.2
    (fun x hx => by
      obtain ⟨v, rfl⟩ := exists_euclideanSpaceEquiv_sphere_eq hx
      exact congrFun h v)
  intro x hx
  refine he ⟨lt_of_le_of_lt ?_ hx.1, lt_of_lt_of_le hx.2 ?_⟩
  · rcases le_total ε ε' with hle | hle
    · simp [min_eq_left hle, max_eq_left (by linarith : 1 - ε' ≤ 1 - ε)]
    · simp [min_eq_right hle, max_eq_right (by linarith : 1 - ε ≤ 1 - ε')]
  · rcases le_total ε ε' with hle | hle
    · simp [min_eq_left hle, min_eq_left (by linarith : 1 + ε ≤ 1 + ε')]
    · simp [min_eq_right hle, min_eq_right (by linarith : 1 + ε' ≤ 1 + ε)]

end CliffordAnalysis

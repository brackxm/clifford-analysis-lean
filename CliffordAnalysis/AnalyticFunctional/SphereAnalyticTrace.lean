/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.MultiPowerSeriesOfAnalytic
public import CliffordAnalysis.CKSmooth.SphereCKExtension

/-!
# Analytic functions on the sphere are the traces of monogenic functions

[BDS82, 28.5, p. 216]: through the Cauchy–Kowalewski extension of 28.4, the analytic functions
on the unit sphere `S^n ⊆ ℝ^{n+1}` are exactly the traces on `S^n` of the functions monogenic in
an annulus about it; `n ≥ 1`. With `a(S^n)` read as `IsStereographicAnalytic`
(`CKSmooth/SphereCKExtension.lean`), the existence half is
`exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic`; this file proves the converse,
which shows that the reading is not vacuous, and states the equivalence.

* `euclideanNormSq_sphereReflectionPoint_of_zero` — the reflection about a pole `s e₀`, `s² = 1`,
  in the sphere of radius `√2` maps the hyperplane `x₀ = 0` into the unit sphere: on `x₀ = 0` it
  is `(1 − c) s e₀ + c z`, `c = 2/(|z|² + 1)`, of squared length `(1 − c)² + c² |z|² = 1`.
* `isStereographicAnalytic_of_smoothMonogenicOnNhd` — **the trace of a monogenic function is
  analytic**: `f` monogenic on an open set containing `S` is `IsStereographicAnalytic`. The Kelvin
  reflection is monogenic near `x₀ = 0`, its `Cl_{0,n}` components solve `(∂₀ + D) F = 0`, so
  they are analytic (`analyticOnNhd_ckCoordinates`) and their restrictions to `x₀ = 0` have
  multiple power series (`hasMultiPowerSeriesAt_of_analyticAt`,
  `GeneralizedTaylor/MultiPowerSeriesOfAnalytic.lean`).
* `isStereographicAnalytic_iff_exists_annulus` — **`a(S^n)` ≅ traces of monogenic functions**
  [BDS82, 28.5]: `f` is `IsStereographicAnalytic` if and only if it agrees on `S` with a function
  monogenic on `1 − ε < |x| < 1 + ε` for some `0 < ε < 1`; with `eqOn_of_sphere_annulus` that
  function is unique on the common annulus.

## Deviations from the source

`a(S^n)` is `IsStereographicAnalytic`, as in `CKSmooth/SphereCKExtension.lean`; that this is local
analyticity on `S` in the manifold sense is not proved. The source's isomorphism is of right
`A`-modules, `M(S^m) = lim ind M(B(0, 1 + ε) ∖ B̄(0, 1 − ε))`, with the inductive-limit topology;
here only the two classes of functions are identified, on `S`; neither the module structure nor
the topology is formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- `|a s e₀ + b z|² = a² s² + b² |z|²` for `z₀ = 0`. -/
theorem euclideanNormSq_smul_single_add_smul {z : EuclideanPoint (n + 1)} (hz : z 0 = 0)
    (a b s : ℝ) :
    euclideanNormSq (a • Pi.single 0 s + b • z) = a ^ 2 * s ^ 2 + b ^ 2 * euclideanNormSq z := by
  simp only [euclideanNormSq, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, hz, mul_zero, add_zero,
    zero_add, mul_pow]
  rw [← Finset.mul_sum]
  ring

/-- **The inverse stereographic projection**: the reflection about the pole `s e₀`, `s² = 1`, in
the sphere of radius `√2` maps the hyperplane `x₀ = 0` into the unit sphere. -/
theorem euclideanNormSq_sphereReflectionPoint_of_zero {s : ℝ} (hs : s ^ 2 = 1)
    {z : EuclideanPoint (n + 1)} (hz : z 0 = 0) :
    euclideanNormSq (Pi.single 0 s + Real.sqrt 2 ^ 2 • inversionMap (z - Pi.single 0 s)) = 1 := by
  have hD : euclideanNormSq (z - Pi.single 0 s) = euclideanNormSq z + 1 := by
    rw [euclideanNormSq_sub_single, hz, hs]; ring
  have hN := euclideanNormSq_nonneg z
  have hJ : inversionMap (z - Pi.single 0 s) =
      (euclideanNormSq z + 1)⁻¹ • (z - Pi.single 0 s) := by
    funext j
    simp only [inversionMap, hD, Pi.smul_apply, smul_eq_mul, mul_comm]
  have he : Pi.single 0 s + Real.sqrt 2 ^ 2 • inversionMap (z - Pi.single 0 s) =
      (1 - 2 / (euclideanNormSq z + 1)) • Pi.single 0 s + (2 / (euclideanNormSq z + 1)) • z := by
    rw [hJ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), smul_smul, smul_sub, sub_smul, one_smul,
      div_eq_mul_inv]
    abel
  rw [he, euclideanNormSq_smul_single_add_smul hz, hs]
  field_simp
  ring

/-- **The trace of a monogenic function is analytic in the stereographic charts** [BDS82, 28.5,
p. 216], `n ≥ 1`: a function monogenic on an open `U` containing the unit sphere is
`IsStereographicAnalytic`. Its Kelvin reflection about each pole is monogenic near the
hyperplane `x₀ = 0`, which the reflection maps into the sphere; its two `Cl_{0,n}` components
`F₁`, `F₂` solve `(∂₀ + D) F = 0` there, so their coordinates are analytic
(`analyticOnNhd_ckCoordinates`), and so are their restrictions `y ↦ Fᵢ(0, y)`, which therefore
have multiple power series (`hasMultiPowerSeriesAt_of_analyticAt`). -/
theorem isStereographicAnalytic_of_smoothMonogenicOnNhd (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hSU : ∀ x, euclideanNormSq x = 1 → x ∈ U) (hf : SmoothMonogenicOnNhd f U) :
    IsStereographicAnalytic f := by
  intro s hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hσc : ContinuousOn (fun x : EuclideanPoint (n + 1) =>
      Pi.single 0 s + Real.sqrt 2 ^ 2 • inversionMap (x - Pi.single 0 s)) {Pi.single 0 s}ᶜ := by
    intro x hx
    have hx' : x - Pi.single 0 s ≠ 0 := sub_ne_zero.2 (mem_compl_singleton_iff.1 hx)
    have h2 : ContinuousAt (inversionMap (n := n + 1)) (x - Pi.single 0 s) :=
      (contDiffAt_inversionMap hx').continuousAt
    have h4 : ContinuousAt (fun y : EuclideanPoint (n + 1) =>
        Pi.single 0 s + Real.sqrt 2 ^ 2 • inversionMap (y - Pi.single 0 s)) x := by
      fun_prop
    exact h4.continuousWithinAt
  obtain ⟨V, hVdef⟩ : ∃ V : Set (EuclideanPoint (n + 1)), V = {Pi.single 0 s}ᶜ ∩
      (fun x => Pi.single 0 s + Real.sqrt 2 ^ 2 • inversionMap (x - Pi.single 0 s)) ⁻¹' U :=
    ⟨_, rfl⟩
  have hV : IsOpen V := hVdef ▸ hσc.isOpen_inter_preimage isOpen_compl_singleton hU
  have hgV : SmoothMonogenicOnNhd (smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f) V :=
    hVdef ▸ hf.smoothSphereReflection
  have hzV : ∀ z : EuclideanPoint (n + 1), z 0 = 0 → z ∈ V := fun z hz => by
    rw [hVdef]
    refine ⟨fun h => hs0 ?_, hSU _ (euclideanNormSq_sphereReflectionPoint_of_zero hs hz)⟩
    have := congrFun (mem_singleton_iff.1 h) 0
    rwa [hz, Pi.single_eq_same, eq_comm] at this
  obtain ⟨F₁, F₂, hFg⟩ :=
    exists_eq_ckIdentification_add (smoothSphereReflection (Pi.single 0 s) (Real.sqrt 2) f)
  have hΩ : IsOpen ((ckPointEquiv n).symm ⁻¹' V) := hV.preimage (ckPointEquiv n).symm.continuous
  have hΩ' : ckPointEquiv n ⁻¹' ((ckPointEquiv n).symm ⁻¹' V) = V := by
    ext z; simp only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
  have hF := smoothMonogenicOnNhd_ckIdentification_add_iff.1 (by rw [hΩ', ← hFg]; exact hgV)
  have hmem : ∀ y : EuclideanPoint n, ((0 : ℝ), y) ∈ (ckPointEquiv n).symm ⁻¹' V := fun y =>
    hzV _ (by simp)
  have hA : ∀ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd F ((ckPointEquiv n).symm ⁻¹' V) → ∀ y : EuclideanPoint n,
        HasMultiPowerSeriesAt (fun y' => F (0, y')) y := fun F hF y =>
    hasMultiPowerSeriesAt_of_analyticAt
      ((analyticOnNhd_ckCoordinates (by omega) hΩ hF _ (hmem y)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)).analyticAt y))
  refine ⟨fun y => F₁ (0, y), fun y => F₂ (0, y), hA F₁ hF.1, hA F₂ hF.2, fun y => ?_⟩
  rw [hFg]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

/-- **Analytic functions on the sphere are the traces of monogenic functions about it**
[BDS82, 28.5, p. 216], `n ≥ 1`, in the reading `IsStereographicAnalytic` of `a(S^n)`: `f` is
analytic on `S` in the two stereographic charts exactly when it agrees on `S` with a function
monogenic in an annulus `1 − ε < |x| < 1 + ε`, `0 < ε < 1`. Forwards this is the
Cauchy–Kowalewski extension, backwards the previous theorem, the Kelvin reflections on `x₀ = 0`
seeing only the values on `S`. -/
theorem isStereographicAnalytic_iff_exists_annulus (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} :
    IsStereographicAnalytic f ↔ ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd F (euclideanAnnulus 0 (1 - ε) (1 + ε)) ∧
          ∀ x, euclideanNormSq x = 1 → F x = f x := by
  refine ⟨exists_smoothMonogenicOnNhd_annulus_of_isStereographicAnalytic hn, ?_⟩
  rintro ⟨ε, hε0, -, F, hF, hFf⟩
  have hFa := isStereographicAnalytic_of_smoothMonogenicOnNhd hn (isOpen_euclideanAnnulus _ _ _)
    (fun x hx => by
      have h1 : euclideanNorm (x - 0) = 1 := by rw [sub_zero, euclideanNorm, hx, Real.sqrt_one]
      exact ⟨by rw [h1]; linarith, by rw [h1]; linarith⟩) hF
  intro s hs
  obtain ⟨h₁, h₂, hh₁, hh₂, hFh⟩ := hFa s hs
  refine ⟨h₁, h₂, hh₁, hh₂, fun y => ?_⟩
  rw [← hFh y]
  refine smoothSphereReflection_congr_point (hFf _ ?_).symm
  exact euclideanNormSq_sphereReflectionPoint_of_zero hs (by simp)

end CliffordAnalysis

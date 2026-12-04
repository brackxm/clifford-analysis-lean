/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SpinorForms.SpinorFormsCauchySmooth
public import CliffordAnalysis.Harmonic.CauchyBall

/-!
# Residues of monogenic forms at points

[DSS92, IV.6.1–IV.6.2, Theorem 6.1.2, Definition 6.2.2 and Theorem 6.2.3, pp. 383–385] for
singularities at points, `ℝ^m`, `m = n + 1`: the integral of an `(m − 1)`-form over a sphere, the
residue theorem for closed `(m − 1)`-forms around finitely many points of a ball, and for the forms
`μ ∧ ν` of the Cauchy theorem (`Spherical/SpinorForms/SpinorFormsCauchySmooth.lean`), which are closed: the
integral over the boundary of the ball is the sum of the grand residues `Rs_{a_j} μ [ν]`, each the
integral over a small sphere about `a_j`, which does not depend on its radius.

The integrals are fluxes. A family of fields `F = (F₀, …, F_n)` has the flux
`∫_{|y − c| = R} ∑ᵢ νᵢ Fᵢ dσ = R^n ∫_{S^n} ∑ᵢ ωᵢ Fᵢ(c + Rω) dσ(ω)` and the divergence `∑ᵢ ∂ᵢ Fᵢ`; an
`(m − 1)`-form `η = ∑ᵢ η_{[m]∖{i}} dx_{[m]∖{i}}` restricts to the sphere as `∑ᵢ νᵢ Fᵢ dσ` with
`Fᵢ = ε(i, [m] ∖ {i}) η_{[m]∖{i}}`, and its differential is `(∑ᵢ ∂ᵢ Fᵢ) dx_1 ∧ ⋯ ∧ dx_m`.

* `fieldSphereFlux`, `fieldDiv`, `fieldSphereFlux_congr`, `continuousOn_fieldDiv` — the flux and the
  divergence of a field.
* `fieldCLM`, `ballDiv_fieldCLM`, `fieldSphereFlux_eq_integral` — **Stokes' theorem on a ball** for a
  `C¹` field, from the divergence theorem on balls (`ClassicalAnalysis/Sphere/BallDivergence.lean`).
* `fieldSphereFlux_eq_sum` — **the residue theorem for a divergence-free field**: around finitely
  many points `a_j` of the ball surrounded by disjoint closed balls inside it, the flux through
  `|y − c| = R` is the sum of the fluxes through `|y − a_j| = r_j`, through a smooth cutoff
  vanishing near the `a_j` as for `ballFluxMul_eq_sum_ballFluxMul` (`Harmonic/CauchyBall.lean`).
* `formTopField`, `formSphereIntegral`, `fieldDiv_formTopField` — **the integral of an
  `(m − 1)`-form over a sphere**, and the divergence of its field the top coefficient of `dη`.
* `formSphereIntegral_eq_sum` — **Theorem 6.1.2 for points**: for `η` smooth and closed near the
  closed ball minus the points, `∫_{|y−c|=R} η = ∑_j ∫_{|y−a_j|=r_j} η`.
* `dsigmaForm`, `dsigmaForm_erase`, `formDerivTop_dsigmaForm`, `formSphereIntegral_dsigmaForm` —
  the source's `(m − 1)`-forms `dσ f`: `d(dσ f) = (∂_x f) dx_1 ∧ ⋯ ∧ dx_m` and
  `∫_{|y−c|=R} dσ f = ballFluxMul c R 1 f`; `formSphereIntegral_dsigmaForm_eq_sum` — **Theorem 6.1.2
  for points in the source's form**, `ω = dσ f`, `f` left monogenic, through
  `ballFluxMul_eq_sum_ballFluxMul`.
* `formSphereIntegral_formWedgeFun_eq_of_lt` — **the grand residue at a point is well defined**:
  `∫_{|y−a|=r} μ ∧ ν` does not depend on `r`, for `μ` right and `ν` left monogenic of complementary
  degrees near the punctured ball (Definition 6.2.2 at a point).
* `formSphereIntegral_formWedgeFun_eq_sum` — **Theorem 6.2.3 for points**:
  `∫_{|y−c|=R} μ ∧ ν = ∑_j Rs_{a_j} μ [ν]`.
* `exists_isMonogenicForm_isRightMonogenicForm_formSphereIntegral_ne` — **Definition 6.2.2 as
  printed fails**: with `μ` left and `ν` right, on `ℝ³`, `f = y₀ + y₁ e₁e₀` and `ν = ((dx)² ∧ 1)~`
  give `∫_{|y|=r} f ∧ ν = vol(B_r) · 4e₂e₁`, which depends on `r`.

## Deviations from the source

The source's singular sets `Σᵢ` are compact submanifolds of any dimension `q ≤ m − 2`, the residues
those of Leray and Norguet, and `Ω′` any relatively compact subdomain with smooth boundary; here
`Σᵢ` are points, `Ω′` is a ball, and the residue at a point is the integral over a small sphere
about it, the Leray coboundary of a point ([DSS92, IV.6.3, p. 385]). Theorem 6.1.2 is stated for
any closed `(m − 1)`-form, the source's `dσ f`, `f` monogenic, being one; Theorem 6.2.3 asks `ν`
to be monogenic only off the points, the source on all of `Ω`. The grand residue is not given a
name as a functional on the direct limit `M^{m−k−1}_r(Σ)`: its value is the sphere integral, and
its independence of the radius is the statement of well-definedness. Integrals are in the
coordinates of `Cl_{0,m}`. The fields are those of `ℝ^{n+1}`, so `m ≥ 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The flux of a family of fields and Stokes' theorem on balls -/

/-- The flux `∫_{|y − c| = R} ∑ᵢ νᵢ Fᵢ dσ = R^n ∫_{S^n} ∑ᵢ ωᵢ Fᵢ(c + Rω) dσ(ω)` of the field
`(F₀, …, F_n)` through the sphere of centre `c` and radius `R` in `ℝ^{n+1}`. -/
def fieldSphereFlux (c : EuclideanPoint (n + 1)) (R : ℝ) (F : Fin (n + 1) → EuclideanPoint (n + 1) → V) :
    V :=
  ∫ u, R ^ n • ∑ i, (𝔢 u) i • F i (c + R • 𝔢 u) ∂sphereMeasure (n + 1)

/-- The divergence `∑ᵢ ∂ᵢ Fᵢ`. -/
def fieldDiv (F : Fin (n + 1) → EuclideanPoint (n + 1) → V) (x : EuclideanPoint (n + 1)) : V :=
  ∑ i, fderiv ℝ (F i) x (Pi.single i 1)

/-- The field `y ↦ (v ↦ ∑ᵢ vᵢ Fᵢ(y))`, in the coordinates of `EuclideanSpace`. -/
def fieldCLM (F : Fin (n + 1) → EuclideanPoint (n + 1) → V) (y : 𝔼) : 𝔼 →L[ℝ] V :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ 𝔼 V (EuclideanSpace.proj i) (F i (𝔢 y))

theorem fieldCLM_apply (F : Fin (n + 1) → EuclideanPoint (n + 1) → V) (y v : 𝔼) :
    fieldCLM F y v = ∑ i, v i • F i (𝔢 y) := by
  simp [fieldCLM]

theorem contDiffOn_fieldCLM {F : Fin (n + 1) → EuclideanPoint (n + 1) → V}
    {U : Set (EuclideanPoint (n + 1))} (hF : ∀ i, ContDiffOn ℝ 1 (F i) U) :
    ContDiffOn ℝ 1 (fieldCLM F) (𝔢 ⁻¹' U) := by
  refine ContDiffOn.sum fun i _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ 𝔼 V (EuclideanSpace.proj i)).contDiff.comp_contDiffOn
    ((hF i).comp (𝔢).contDiff.contDiffOn fun y hy => hy)

theorem ballDiv_fieldCLM {F : Fin (n + 1) → EuclideanPoint (n + 1) → V} {y : 𝔼}
    (hF : ∀ i, DifferentiableAt ℝ (F i) (𝔢 y)) :
    ballDiv (fieldCLM F) y = fieldDiv F (𝔢 y) := by
  have he : HasFDerivAt (fun y => 𝔢 y) (𝔢).toContinuousLinearMap y :=
    (𝔢).toContinuousLinearMap.hasFDerivAt
  have h : HasFDerivAt (fieldCLM F) (∑ i, (ContinuousLinearMap.smulRightL ℝ 𝔼 V
      (EuclideanSpace.proj i)).comp ((fderiv ℝ (F i) (𝔢 y)).comp (𝔢).toContinuousLinearMap)) y :=
    HasFDerivAt.fun_sum fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ 𝔼 V (EuclideanSpace.proj i)).hasFDerivAt.comp y
        ((hF i).hasFDerivAt.comp y he)
  rw [ballDiv, h.fderiv, fieldDiv]
  simp

/-- **Stokes' theorem on a ball** for a field: `∫_{|y − c| = R} ∑ᵢ νᵢ Fᵢ dσ = ∫_{|y − c| < R} ∑ᵢ ∂ᵢ Fᵢ`
for `F` of class `C¹` near the closed ball. -/
theorem fieldSphereFlux_eq_integral [CompleteSpace V] {c : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) {F : Fin (n + 1) → EuclideanPoint (n + 1) → V} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hF : ∀ i, ContDiffOn ℝ 1 (F i) U) :
    fieldSphereFlux c R F = ∫ x in euclideanBall c R, fieldDiv F x := by
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hball : closedBall ((𝔢).symm c) R ⊆ 𝔢 ⁻¹' U := fun y hy =>
    hsub (mem_euclideanClosedBall_iff.2 hy)
  have h := integral_ball_ballDiv_center (Nat.succ_pos n) hU' (contDiffOn_fieldCLM hF)
    ((𝔢).symm c) hR hball
  have hdiv : ∀ y ∈ ball ((𝔢).symm c) R, ballDiv (fieldCLM F) y = fieldDiv F (𝔢 y) :=
    fun y hy => ballDiv_fieldCLM fun i =>
      ((hF i).contDiffAt (hU.mem_nhds (hball (ball_subset_closedBall hy)))).differentiableAt
        one_ne_zero
  rw [setIntegral_congr_fun measurableSet_ball hdiv] at h
  have hvol : ∫ y in ball ((𝔢).symm c) R, fieldDiv F (𝔢 y) =
      ∫ x in euclideanBall c R, fieldDiv F x := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_indicator (measurableSet_euclideanBall c R), ← integral_euclideanSpaceEquiv]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    by_cases hy : y ∈ ball ((𝔢).symm c) R
    · rw [indicator_of_mem hy, indicator_of_mem (mem_euclideanBall_iff.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (mem_euclideanBall_iff.1 h))]
  rw [← hvol, h, sphereFlux, fieldSphereFlux, Nat.succ_sub_one]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [fieldCLM_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The flux depends only on the field on the sphere. -/
theorem fieldSphereFlux_congr {c : EuclideanPoint (n + 1)} {R : ℝ}
    {F G : Fin (n + 1) → EuclideanPoint (n + 1) → V}
    (h : ∀ i, ∀ u : unitSphere (n + 1), F i (c + R • 𝔢 u) = G i (c + R • 𝔢 u)) :
    fieldSphereFlux c R F = fieldSphereFlux c R G := by
  unfold fieldSphereFlux
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [h _ u]

theorem continuousOn_fieldDiv {F : Fin (n + 1) → EuclideanPoint (n + 1) → V}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hF : ∀ i, ContDiffOn ℝ 1 (F i) U) :
    ContinuousOn (fieldDiv F) U :=
  continuousOn_finsetSum _ fun i _ =>
    ((hF i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

/-- **The residue theorem for a divergence-free field**: for `F` of class `C¹` with `∑ᵢ ∂ᵢ Fᵢ = 0` on a
neighbourhood of the closed ball `|y − c| ≤ R` minus finitely many points `a_j`, surrounded by disjoint
closed balls `|y − a_j| ≤ r_j` inside it, the flux through `|y − c| = R` is the sum of the fluxes
through the spheres `|y − a_j| = r_j`. -/
theorem fieldSphereFlux_eq_sum [CompleteSpace V] {ι : Type*} (s : Finset ι)
    {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R) {a : ι → EuclideanPoint (n + 1)} {r : ι → ℝ}
    (hr : ∀ j ∈ s, 0 < r j) (hin : ∀ j ∈ s, euclideanClosedBall (a j) (r j) ⊆ euclideanBall c R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (euclideanClosedBall (a i) (r i)) (euclideanClosedBall (a j) (r j)))
    {F : Fin (n + 1) → EuclideanPoint (n + 1) → V} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R \ a '' s ⊆ U)
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) U) (hdiv : EqOn (fieldDiv F) 0 U) :
    fieldSphereFlux c R F = ∑ j ∈ s, fieldSphereFlux (a j) (r j) F := by
  classical
  obtain ⟨χ, hχdef⟩ : ∃ χ : EuclideanPoint (n + 1) → ℝ,
      χ = fun y => ∏ j ∈ s, ballCutoff (a j) (r j / 3) (2 * r j / 3) y := ⟨_, rfl⟩
  have hχs : ContDiff ℝ ∞ χ := hχdef ▸ contDiff_prod fun j _ => contDiff_ballCutoff _ _ _
  have hlt : ∀ j ∈ s, r j / 3 < 2 * r j / 3 := fun j hj => by linarith [hr j hj]
  have hnn : ∀ j ∈ s, 0 ≤ r j / 3 := fun j hj => by linarith [hr j hj]
  obtain ⟨Far, hFardef⟩ : ∃ Far : Set (EuclideanPoint (n + 1)),
      Far = ⋂ j ∈ s, {y | 2 * r j / 3 < euclideanNorm (y - a j)} := ⟨_, rfl⟩
  have hFar : IsOpen Far := hFardef ▸ isOpen_biInter_finset fun j _ =>
    isOpen_lt continuous_const (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
  have hχ1 : ∀ y ∈ Far, χ y = 1 := fun y hy => by
    rw [hχdef]
    rw [hFardef] at hy
    exact Finset.prod_eq_one fun j hj =>
      ballCutoff_eq_one (hlt j hj) (hnn j hj) (mem_iInter₂.1 hy j hj).le
  have hχ0 : ∀ j ∈ s, ∀ y ∈ euclideanBall (a j) (r j / 3), χ y = 0 := fun j hj y hy => by
    rw [hχdef]
    exact Finset.prod_eq_zero hj (ballCutoff_eq_zero (hlt j hj) (hnn j hj) (le_of_lt hy))
  obtain ⟨W, hWdef⟩ : ∃ W : Set (EuclideanPoint (n + 1)),
      W = U ∪ ⋃ j ∈ s, euclideanBall (a j) (r j / 3) := ⟨_, rfl⟩
  have hW : IsOpen W := hWdef ▸ hU.union (isOpen_biUnion fun j _ => isOpen_euclideanBall _ _)
  have hBW : euclideanClosedBall c R ⊆ W := fun y hy => by
    rw [hWdef]
    by_cases hya : y ∈ a '' s
    · obtain ⟨j, hj, rfl⟩ := hya
      refine Or.inr (mem_iUnion₂.2 ⟨j, hj, ?_⟩)
      show euclideanNorm (a j - a j) < r j / 3
      rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by simp [euclideanNorm,
        euclideanNormSq]]
      linarith [hr j hj]
    · exact Or.inl (hsub ⟨hy, hya⟩)
  obtain ⟨F', hF'def⟩ : ∃ F' : Fin (n + 1) → EuclideanPoint (n + 1) → V,
      F' = fun i y => χ y • F i y := ⟨_, rfl⟩
  have hF' : ∀ i, ContDiffOn ℝ 1 (F' i) W := fun i y hy => by
    rw [hF'def]
    rw [hWdef] at hy
    rcases hy with hyU | hyB
    · exact ((hχs.contDiffAt.of_le (by simp)).smul
        ((hF i).contDiffAt (hU.mem_nhds hyU))).contDiffWithinAt
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyB
      have hev : (fun y => χ y • F i y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_euclideanBall (a j) (r j / 3)).mem_nhds hyj] with z hz
        rw [hχ0 j hj z hz, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  -- the divergence of `χ F` vanishes off the small balls
  have hzero : ∀ y ∈ euclideanBall c R \ ⋃ j ∈ s, euclideanBall (a j) (r j), fieldDiv F' y = 0 := by
    intro y hy
    have hfar : ∀ j ∈ s, r j ≤ euclideanNorm (y - a j) := fun j hj => by
      by_contra h'
      exact hy.2 (mem_iUnion₂.2 ⟨j, hj, lt_of_not_ge h'⟩)
    have hyFar : y ∈ Far := by
      rw [hFardef]
      exact mem_iInter₂.2 fun j hj => by
        show 2 * r j / 3 < euclideanNorm (y - a j); linarith [hfar j hj, hr j hj]
    have hnear : ∀ᶠ z in 𝓝 y, χ z = 1 := by
      filter_upwards [hFar.mem_nhds hyFar] with z hz using hχ1 z hz
    have hyU : y ∈ U := hsub ⟨euclideanBall_subset_euclideanClosedBall c R hy.1,
      fun ⟨j, hj, hja⟩ => by
        have := hfar j hj
        rw [← hja, sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
          simp [euclideanNorm, euclideanNormSq]] at this
        linarith [hr j hj]⟩
    have hev : ∀ i, F' i =ᶠ[𝓝 y] F i := fun i => hnear.mono fun z hz => by
      simp [hF'def, hz]
    have h0 : fieldDiv F y = 0 := hdiv hyU
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => by rw [(hev i).fderiv_eq]
  have hbig : ∀ u : unitSphere (n + 1), χ (c + R • 𝔢 u) = 1 := fun u => by
    refine hχ1 _ ?_
    rw [hFardef]
    refine mem_iInter₂.2 fun j hj => ?_
    show 2 * r j / 3 < euclideanNorm (c + R • 𝔢 u - a j)
    by_contra h'
    have hin' := hin j hj (show euclideanNorm (c + R • 𝔢 u - a j) ≤ r j by linarith [hr j hj])
    have : euclideanNorm (c + R • 𝔢 u - c) < R := hin'
    rw [euclideanNorm_sphere_point hR.le] at this
    exact lt_irrefl R this
  have hsmall : ∀ j ∈ s, ∀ u : unitSphere (n + 1), χ (a j + r j • 𝔢 u) = 1 := fun j hj u => by
    refine hχ1 _ ?_
    rw [hFardef]
    refine mem_iInter₂.2 fun i hi => ?_
    show 2 * r i / 3 < euclideanNorm (a j + r j • 𝔢 u - a i)
    by_cases hij : i = j
    · subst hij
      rw [euclideanNorm_sphere_point (hr i hi).le]; linarith [hr i hi]
    · by_contra h'
      have hmemj : a j + r j • 𝔢 u ∈ euclideanClosedBall (a j) (r j) :=
        show euclideanNorm _ ≤ r j by rw [euclideanNorm_sphere_point (hr j hj).le]
      have hmemi : a j + r j • 𝔢 u ∈ euclideanClosedBall (a i) (r i) :=
        show euclideanNorm _ ≤ r i by linarith [hr i hi]
      exact Set.disjoint_left.1 (hdisj i hi j hj hij) hmemi hmemj
  have hint : ∀ j ∈ s, IntegrableOn (fieldDiv F') (euclideanBall (a j) (r j)) :=
    fun j hj => (((continuousOn_fieldDiv hW hF').mono ((hin j hj).trans
      ((euclideanBall_subset_euclideanClosedBall c R).trans hBW))).integrableOn_compact
      (isCompact_euclideanClosedBall _ _)).mono_set (euclideanBall_subset_euclideanClosedBall _ _)
  have hpair : Set.Pairwise (↑s) (Function.onFun Disjoint fun j => euclideanBall (a j) (r j)) :=
    fun i hi j hj hij => (hdisj i hi j hj hij).mono (euclideanBall_subset_euclideanClosedBall _ _)
      (euclideanBall_subset_euclideanClosedBall _ _)
  have hUnion : (⋃ j ∈ s, euclideanBall (a j) (r j)) ⊆ euclideanBall c R := iUnion₂_subset fun j hj =>
    (euclideanBall_subset_euclideanClosedBall _ _).trans (hin j hj)
  calc fieldSphereFlux c R F = fieldSphereFlux c R F' :=
        fieldSphereFlux_congr fun i u => by simp [hF'def, hbig u]
    _ = ∫ y in euclideanBall c R, fieldDiv F' y := fieldSphereFlux_eq_integral hR hW hBW hF'
    _ = ∫ y in ⋃ j ∈ s, euclideanBall (a j) (r j), fieldDiv F' y :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_euclideanBall c R) hUnion hzero
    _ = ∑ j ∈ s, ∫ y in euclideanBall (a j) (r j), fieldDiv F' y :=
        integral_biUnion_finset s (fun j _ => measurableSet_euclideanBall _ _) hpair hint
    _ = ∑ j ∈ s, fieldSphereFlux (a j) (r j) F' := Finset.sum_congr rfl fun j hj =>
        (fieldSphereFlux_eq_integral (hr j hj) hW ((hin j hj).trans
          ((euclideanBall_subset_euclideanClosedBall c R).trans hBW)) hF').symm
    _ = ∑ j ∈ s, fieldSphereFlux (a j) (r j) F := Finset.sum_congr rfl fun j hj =>
        fieldSphereFlux_congr fun i u => by simp [hF'def, hsmall j hj u]

/-! ### The integral of an `(m − 1)`-form over a sphere -/

/-- The field of an `(m − 1)`-form `η = ∑ᵢ η_{[m]∖{i}} dx_{[m]∖{i}}`:
`Fᵢ = ε(i, [m] ∖ {i}) η_{[m]∖{i}}`, in coordinates, so that `η` restricted to a sphere is
`∑ᵢ νᵢ Fᵢ dσ` and `dη = (∑ᵢ ∂ᵢ Fᵢ) dx_1 ∧ ⋯ ∧ dx_m`. -/
def formTopField (η : Finset (Fin (n + 1)) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (i : Fin (n + 1)) (y : EuclideanPoint (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  (formSignZ i (Finset.univ.erase i) : ℝ) • cliffordCoordinates (η (Finset.univ.erase i)) y

/-- **The integral of an `(m − 1)`-form over a sphere**, `∫_{|y − c| = R} η`, in coordinates:
`R^n ∫_{S^n} ∑ᵢ ε(i, [m] ∖ {i}) ωᵢ η_{[m]∖{i}}(c + Rω) dσ(ω)`, `m = n + 1`. -/
def formSphereIntegral (c : EuclideanPoint (n + 1)) (R : ℝ)
    (η : Finset (Fin (n + 1)) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  fieldSphereFlux c R (formTopField η)

/-- The divergence of the field of `η` is the coefficient of `dx_1 ∧ ⋯ ∧ dx_m` in `dη`. -/
theorem fieldDiv_formTopField
    {η : Finset (Fin (n + 1)) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {x : EuclideanPoint (n + 1)}
    (hη : ∀ i, DifferentiableAt ℝ (cliffordCoordinates (η (Finset.univ.erase i))) x) :
    fieldDiv (formTopField η) x = cliffordCoordinates (formDerivTop η) x := by
  rw [fieldDiv, cliffordCoordinates_apply, formDerivTop, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : fderiv ℝ (fun y => ((formSignZ i (Finset.univ.erase i) : ℤ) : ℝ) •
      cliffordCoordinates (η (Finset.univ.erase i)) y) x =
      ((formSignZ i (Finset.univ.erase i) : ℤ) : ℝ) •
        fderiv ℝ (cliffordCoordinates (η (Finset.univ.erase i))) x :=
    ((hη i).hasFDerivAt.const_smul ((formSignZ i (Finset.univ.erase i) : ℤ) : ℝ)).fderiv
  rw [show formTopField η i = fun y => ((formSignZ i (Finset.univ.erase i) : ℤ) : ℝ) •
      cliffordCoordinates (η (Finset.univ.erase i)) y from rfl, h, map_zsmul,
    smul_apply, ← standardBasisVector,
    ← cliffordCoordinates_smoothPartial_apply i _ x (hη i), cliffordCoordinates_apply,
    Int.cast_smul_eq_zsmul]

/-- **The residue theorem for a closed `(m − 1)`-form at points** ([DSS92, IV.6.1, Theorem 6.1.2,
p. 383], for `0`-dimensional `Σᵢ` in a ball): for `η` smooth and closed on a neighbourhood of the
closed ball `|y − c| ≤ R` minus finitely many points `a_j`, surrounded by disjoint closed balls
`|y − a_j| ≤ r_j` inside it, `∫_{|y−c|=R} η = ∑_j ∫_{|y−a_j|=r_j} η`. -/
theorem formSphereIntegral_eq_sum {ι : Type*} (s : Finset ι) {c : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) {a : ι → EuclideanPoint (n + 1)} {r : ι → ℝ} (hr : ∀ j ∈ s, 0 < r j)
    (hin : ∀ j ∈ s, euclideanClosedBall (a j) (r j) ⊆ euclideanBall c R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (euclideanClosedBall (a i) (r i)) (euclideanClosedBall (a j) (r j)))
    {η : Finset (Fin (n + 1)) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R \ a '' s ⊆ U)
    (hη : ∀ A, CliffordSmoothOn (η A) U) (hd : EqOn (formDerivTop η) 0 U) :
    formSphereIntegral c R η = ∑ j ∈ s, formSphereIntegral (a j) (r j) η := by
  have hC1 : ∀ i, ContDiffOn ℝ 1 (cliffordCoordinates (η (Finset.univ.erase i))) U := fun i =>
    (hη _).of_le (by exact_mod_cast le_top)
  refine fieldSphereFlux_eq_sum s hR hr hin hdisj hU hsub (fun i => (hC1 i).const_smul _)
    fun x hx => ?_
  rw [fieldDiv_formTopField fun i =>
      ((hC1 i).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero, Pi.zero_apply,
    cliffordCoordinates_apply, hd hx, Pi.zero_apply, map_zero]

/-! ### The grand residue -/

/-- **The grand residue at a point is well defined** ([DSS92, IV.6.2, p. 384, and Definition 6.2.2]):
for `μ` right monogenic of degree `k` and `ν` left monogenic of degree `m − k − 1` on a
neighbourhood of `0 < |y − a| ≤ r₂`, `∫_{|y−a|=r} μ ∧ ν` is the same for every `0 < r ≤ r₂`. -/
theorem formSphereIntegral_formWedgeFun_eq_of_lt {a : EuclideanPoint (n + 1)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : euclideanClosedBall a r₂ \ {a} ⊆ U) (b : Bool) {k : ℕ} (hk : k < n + 1)
    {μ ν : Finset (Fin (n + 1)) → smoothOnSubmodule U} (hμ : IsRightMonogenicFormOn hU b k μ)
    (hν : IsMonogenicFormOn hU (!b) (n + 1 - k - 1) ν) :
    formSphereIntegral a r₂ (formWedgeFun (fun A => (μ A : EuclideanPoint (n + 1) → _))
        (fun A => (ν A : EuclideanPoint (n + 1) → _))) =
      formSphereIntegral a r₁ (formWedgeFun (fun A => (μ A : EuclideanPoint (n + 1) → _))
        (fun A => (ν A : EuclideanPoint (n + 1) → _))) := by
  have h := formSphereIntegral_eq_sum (Finset.univ : Finset Unit) (lt_trans hr₁ hr)
    (a := fun _ => a) (r := fun _ => r₁) (fun _ _ => hr₁)
    (fun _ _ y hy => show euclideanNorm (y - a) < r₂ from lt_of_le_of_lt hy hr)
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij) hU
    (by simpa using hsub) (cliffordSmoothOn_formWedgeFun μ ν)
    (formDerivTop_formWedgeFun_eqOn_zero hU b hk hμ hν)
  simpa using h

/-- **Theorem 6.2.3 for points** ([DSS92, IV.6.2, Theorem 6.2.3, p. 385], `0`-dimensional `Σᵢ` in a
ball): for `μ` right monogenic of degree `k` and `ν` left monogenic of degree `m − k − 1` on a
neighbourhood of the closed ball `|y − c| ≤ R` minus finitely many points `a_j`, surrounded by
disjoint closed balls `|y − a_j| ≤ r_j` inside it, `∫_{|y−c|=R} μ ∧ ν = ∑_j ∫_{|y−a_j|=r_j} μ ∧ ν`:
the integral is the sum of the grand residues `Rs_{a_j} μ [ν]`. -/
theorem formSphereIntegral_formWedgeFun_eq_sum {ι : Type*} (s : Finset ι)
    {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R) {a : ι → EuclideanPoint (n + 1)} {r : ι → ℝ}
    (hr : ∀ j ∈ s, 0 < r j) (hin : ∀ j ∈ s, euclideanClosedBall (a j) (r j) ⊆ euclideanBall c R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (euclideanClosedBall (a i) (r i)) (euclideanClosedBall (a j) (r j)))
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R \ a '' s ⊆ U)
    (b : Bool) {k : ℕ} (hk : k < n + 1) {μ ν : Finset (Fin (n + 1)) → smoothOnSubmodule U}
    (hμ : IsRightMonogenicFormOn hU b k μ) (hν : IsMonogenicFormOn hU (!b) (n + 1 - k - 1) ν) :
    formSphereIntegral c R (formWedgeFun (fun A => (μ A : EuclideanPoint (n + 1) → _))
        (fun A => (ν A : EuclideanPoint (n + 1) → _))) =
      ∑ j ∈ s, formSphereIntegral (a j) (r j) (formWedgeFun
        (fun A => (μ A : EuclideanPoint (n + 1) → _)) (fun A => (ν A : EuclideanPoint (n + 1) → _))) :=
  formSphereIntegral_eq_sum s hR hr hin hdisj hU hsub (cliffordSmoothOn_formWedgeFun μ ν)
    (formDerivTop_formWedgeFun_eqOn_zero hU b hk hμ hν)

/-! ### The forms `dσ f` -/

/-- **The `(m − 1)`-form `dσ f`**, `dσ = ∑ᵢ ε(i, [m] ∖ {i}) eᵢ dx_{[m]∖{i}}`, the source's
`∑ᵢ (−1)^{i−1} eᵢ dx̂ᵢ` ([DSS92, IV.5, p. 380; II.0.2.1]): its coefficient at `[m] ∖ {i}` is
`ε(i, [m] ∖ {i}) eᵢ f`. -/
def dsigmaForm (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (A : Finset (Fin (n + 1))) (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  ∑ i ∈ Finset.univ.filter (fun i => A = Finset.univ.erase i),
    formSignZ i (Finset.univ.erase i) • (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
      (standardBasisVector i) * f x)

theorem dsigmaForm_erase (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (i : Fin (n + 1)) :
    dsigmaForm f (Finset.univ.erase i) = fun x => formSignZ i (Finset.univ.erase i) •
      (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) * f x) := by
  funext x
  have h : Finset.univ.filter (fun i' : Fin (n + 1) => Finset.univ.erase i = Finset.univ.erase i') =
      {i} := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h'
      by_contra hne
      have : i' ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
      rw [h'] at this
      exact Finset.notMem_erase i' _ this
    · rintro rfl
      rfl
  rw [dsigmaForm, h, Finset.sum_singleton]

theorem formSignZ_smul_formSignZ_smul {M : Type*} [AddCommGroup M] (i : Fin (n + 1))
    (A : Finset (Fin (n + 1))) (v : M) : formSignZ i A • formSignZ i A • v = v := by
  rw [smul_smul, formSignZ_mul_self, one_smul]

/-- **`d(dσ f) = (∂_x f) dx_1 ∧ ⋯ ∧ dx_m`**: `dσ f` is closed exactly where `f` is left
monogenic. -/
theorem formDerivTop_dsigmaForm {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    formDerivTop (dsigmaForm f) x = smoothDirac f x := by
  rw [formDerivTop, smoothDirac]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dsigmaForm_erase]
  have h := smoothPartial_comp_linearMap_apply i
    ((formSignZ i (Finset.univ.erase i) : ℝ) • LinearMap.mulLeft ℝ
      (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i))) hf
  simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, Int.cast_smul_eq_zsmul] at h
  rw [h, formSignZ_smul_formSignZ_smul, smul_eq_mul]

/-- **The integral of `dσ f` over a sphere is the flux of `f`**:
`∫_{|y−c|=R} dσ f = ∫_{|y−c|=R} 1 dσ f`, the library's `ballFluxMul c R 1 f`. -/
theorem formSphereIntegral_dsigmaForm (c : EuclideanPoint (n + 1)) (R : ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    formSphereIntegral c R (dsigmaForm f) = ballFluxMul c R 1 f := by
  rw [formSphereIntegral, fieldSphereFlux, ballFluxMul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [formTopField, dsigmaForm_erase, cliffordCoordinates_apply, map_zsmul,
    Int.cast_smul_eq_zsmul, formSignZ_smul_formSignZ_smul]
  congr 1
  rw [Pi.one_apply, one_mul]
  simp_rw [← map_smul (euclideanCliffordCoordinateEquiv (n + 1))]
  rw [← map_sum]
  congr 1
  have hv : (𝔢 u : EuclideanPoint (n + 1)) = ∑ i, (𝔢 u) i • standardBasisVector i := by
    funext j
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  have hι : CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) =
      ∑ i, (𝔢 u) i • CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul]
  rw [hι, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc]

/-- **Theorem 6.1.2 for points, in the source's form** ([DSS92, IV.6.1, Theorem 6.1.2, p. 383]):
for `f` left monogenic of class `C¹` near the closed ball `|y − c| ≤ R` minus finitely many points
`a_j`, surrounded by disjoint closed balls inside it, `∫_{|y−c|=R} dσ f = ∑_j res_{a_j} dσ f`, the
residue at `a_j` being `∫_{|y−a_j|=r_j} dσ f` (Definition 6.1.1); it is the residue theorem
`ballFluxMul_eq_sum_ballFluxMul` with `g = 1`. -/
theorem formSphereIntegral_dsigmaForm_eq_sum {ι : Type*} (s : Finset ι)
    {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R) {a : ι → EuclideanPoint (n + 1)} {r : ι → ℝ}
    (hr : ∀ j ∈ s, 0 < r j) (hin : ∀ j ∈ s, euclideanClosedBall (a j) (r j) ⊆ euclideanBall c R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (euclideanClosedBall (a i) (r i)) (euclideanClosedBall (a j) (r j)))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R \ a '' s ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hDf : EqOn (smoothDirac f) 0 U) :
    formSphereIntegral c R (dsigmaForm f) =
      ∑ j ∈ s, formSphereIntegral (a j) (r j) (dsigmaForm f) := by
  simp only [formSphereIntegral_dsigmaForm]
  refine ballFluxMul_eq_sum_ballFluxMul s hR hr hin hdisj hU hsub
    (cliffordSmoothOn_const 1 U |>.cliffordContDiffOn 1) hf (fun x _ => ?_) hDf
  show smoothRightDirac (fun _ => (1 : EuclideanCliffordAlgebra (n + 1))) x = 0
  simp [smoothRightDirac, smoothPartial_const]

/-! ### The grand residue with left and right swapped -/

section SwappedResidue

local notation "𝐞" i:max => CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i)

/-- `y ↦ y₀ + y₁ e₁e₀` on `ℝ³`. -/
def swappedResidueLinear : EuclideanPoint 3 →ₗ[ℝ] EuclideanCliffordAlgebra 3 :=
  (LinearMap.proj 0).smulRight 1 + (LinearMap.proj 1).smulRight (𝐞 1 * 𝐞 0)

/-- **The left monogenic function** `f = y₀ + y₁ e₁e₀` on `ℝ³`: `∂_x f = e₀ + e₁e₁e₀ = 0`. -/
def swappedResidueLeft : smoothCliffordSubmodule 3 :=
  ⟨fun y => swappedResidueLinear y, contDiff_cliffordCoordinates_linearMap _⟩

/-- The coefficients `ν_{ab} = 2e_be_a`, `a < b`, of `ν = ((dx)² ∧ 1)~`. -/
def swappedResidueCoeff (C : Finset (Fin 3)) : EuclideanCliffordAlgebra 3 :=
  if C = {1, 2} then (2 : ℝ) • (𝐞 2 * 𝐞 1) else if C = {0, 2} then (2 : ℝ) • (𝐞 2 * 𝐞 0)
  else if C = {0, 1} then (2 : ℝ) • (𝐞 1 * 𝐞 0) else 0

/-- **The right monogenic `2`-form** `ν = ((dx)² ∧ 1)~` on `ℝ³`, with constant coefficients. -/
def swappedResidueRight (C : Finset (Fin 3)) : smoothCliffordSubmodule 3 :=
  ⟨fun _ => swappedResidueCoeff C, cliffordSmooth_const _⟩

theorem isMonogenicForm_swappedResidueLeft :
    IsMonogenicForm (smoothPartialLinear 3) false 0 (zeroForm swappedResidueLeft) := by
  rw [isMonogenicForm_zeroForm_iff _ (Or.inl le_rfl)]
  refine Subtype.ext ?_
  rw [euclideanDirac, coe_dirac_smoothPartialLinear]
  funext x
  simp only [smoothDirac, swappedResidueLeft, Fin.sum_univ_three]
  rw [smoothPartial_linearMap, smoothPartial_linearMap, smoothPartial_linearMap]
  have s0 : standardBasisVector (0 : Fin 3) = Pi.single 0 1 := rfl
  have s1 : standardBasisVector (1 : Fin 3) = Pi.single 1 1 := rfl
  have s2 : standardBasisVector (2 : Fin 3) = Pi.single 2 1 := rfl
  have h1 := gen_mul_gen_self (n := 3) 1
  simp only [swappedResidueLinear, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, ZeroMemClass.coe_zero, Pi.zero_apply, s0, s1, s2] at h1 ⊢
  simp [← mul_assoc, h1]

theorem isRightMonogenicForm_swappedResidueRight :
    IsRightMonogenicForm true (3 - 0 - 1) swappedResidueRight := by
  rw [IsRightMonogenicForm, show 3 - 0 - 1 = 3 - 1 from rfl,
    isMonogenicForm_sub_one_iff _ le_rfl]
  refine ⟨⟨fun _ => 1, cliffordSmooth_const _⟩, ?_, ?_⟩
  · refine Subtype.ext ?_
    rw [euclideanDirac, coe_dirac_smoothPartialLinear]
    funext x
    simp [smoothDirac, smoothPartial_const]
  · have hanti : ∀ a b : Fin 3, a ≠ b → 𝐞 a * 𝐞 b = -(𝐞 b * 𝐞 a) := fun a b h =>
      ι_standardBasisVector_mul_comm h
    funext C
    refine Subtype.ext (funext fun x => ?_)
    simp only [coe_smoothReverseForm, smoothReverse, swappedResidueRight, Function.iterate_succ,
      Function.iterate_zero, Function.comp_apply, id, dxWedge, Submodule.coe_sum,
      SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases C <;> simp (config := {decide := true}) [swappedResidueCoeff, zeroForm, formSign]
    all_goals first
      | rw [hanti 1 0 (by decide), neg_neg, two_smul]
      | rw [hanti 2 0 (by decide), neg_neg, two_smul]
      | rw [hanti 2 1 (by decide), neg_neg, two_smul]

/-- The coefficients of `f ∧ ν`, `(f ∧ ν)_C = f ν_C`, linear in `y`. -/
def swappedResidueWedgeLinear (C : Finset (Fin 3)) :
    EuclideanPoint 3 →ₗ[ℝ] EuclideanCliffordAlgebra 3 :=
  LinearMap.mulRight ℝ (swappedResidueCoeff C) ∘ₗ swappedResidueLinear

theorem formWedgeFun_swappedResidue :
    formWedgeFun (fun A => ((zeroForm swappedResidueLeft A : smoothCliffordSubmodule 3) :
          EuclideanPoint 3 → _))
        (fun A => (swappedResidueRight A : EuclideanPoint 3 → _)) =
      fun C x => swappedResidueWedgeLinear C x := by
  funext C x
  rw [formWedgeFun, Finset.sum_eq_single ∅]
  · simp [zeroForm, wedgeSignZ, wedgeExp, swappedResidueLeft, swappedResidueRight,
      swappedResidueWedgeLinear]
  · intro A _ hA
    simp [zeroForm, hA]
  · intro h
    simp at h

theorem formDerivTop_swappedResidue (x : EuclideanPoint 3) :
    formDerivTop (fun C y => swappedResidueWedgeLinear C y) x = (4 : ℝ) • (𝐞 2 * 𝐞 1) := by
  rw [formDerivTop, Fin.sum_univ_three, smoothPartial_linearMap, smoothPartial_linearMap,
    smoothPartial_linearMap]
  have s0 : standardBasisVector (0 : Fin 3) = Pi.single 0 1 := rfl
  have s1 : standardBasisVector (1 : Fin 3) = Pi.single 1 1 := rfl
  have s2 : standardBasisVector (2 : Fin 3) = Pi.single 2 1 := rfl
  simp (config := {decide := true}) [swappedResidueWedgeLinear, swappedResidueLinear,
    swappedResidueCoeff, formSignZ]
  have t00 : standardBasisVector (0 : Fin 3) 0 = 1 := by simp [standardBasisVector]
  have t01 : standardBasisVector (0 : Fin 3) 1 = 0 := by simp [standardBasisVector]
  have t10 : standardBasisVector (1 : Fin 3) 0 = 0 := by simp [standardBasisVector]
  have t11 : standardBasisVector (1 : Fin 3) 1 = 1 := by simp [standardBasisVector]
  have t20 : standardBasisVector (2 : Fin 3) 0 = 0 := by simp [standardBasisVector]
  have t21 : standardBasisVector (2 : Fin 3) 1 = 0 := by simp [standardBasisVector]
  have key : 𝐞 1 * 𝐞 0 * (𝐞 2 * 𝐞 0) = -(𝐞 2 * 𝐞 1) := by
    rw [mul_assoc, ← mul_assoc (𝐞 0), ι_standardBasisVector_mul_comm (by decide : (0 : Fin 3) ≠ 2),
      neg_mul, mul_assoc, gen_mul_gen_self, mul_neg_one, neg_neg,
      ι_standardBasisVector_mul_comm (by decide : (1 : Fin 3) ≠ 2)]
  simp only [t00, t01, t10, t11, t20, t21, one_smul, zero_smul, add_zero, zero_add, one_mul,
    zero_mul, smul_zero, key]
  module

/-- `∫_{|y|=R} f ∧ ν = vol(B_R) · 4e₂e₁` by Stokes: `d(f ∧ ν) = 4e₂e₁ dx₀ ∧ dx₁ ∧ dx₂`. -/
theorem formSphereIntegral_swappedResidue {R : ℝ} (hR : 0 < R) :
    formSphereIntegral (n := 2) 0 R (fun C y => swappedResidueWedgeLinear C y) =
      volume.real (euclideanBall (0 : EuclideanPoint 3) R) •
        euclideanCliffordCoordinateEquiv 3 ((4 : ℝ) • (𝐞 2 * 𝐞 1)) := by
  have hd : ∀ (C : Finset (Fin 3)) (x : EuclideanPoint 3),
      DifferentiableAt ℝ (cliffordCoordinates fun y => swappedResidueWedgeLinear C y) x :=
    fun C x => differentiableAt_cliffordCoordinates_linearMap _ x
  have hF : ∀ i, ContDiffOn ℝ 1 (formTopField (fun C y => swappedResidueWedgeLinear C y) i) univ :=
    fun i => ((contDiff_cliffordCoordinates_linearMap _).const_smul _).contDiffOn.of_le
      (by exact_mod_cast le_top)
  have hdiv : ∀ x, fieldDiv (formTopField (fun C y => swappedResidueWedgeLinear C y)) x =
      euclideanCliffordCoordinateEquiv 3 ((4 : ℝ) • (𝐞 2 * 𝐞 1)) := fun x => by
    rw [fieldDiv_formTopField (η := fun C y => swappedResidueWedgeLinear C y) fun i => hd _ x,
      cliffordCoordinates_apply, formDerivTop_swappedResidue]
  rw [formSphereIntegral, fieldSphereFlux_eq_integral hR isOpen_univ (subset_univ _) hF]
  simp only [hdiv, setIntegral_const]

/-- **The grand residue with left and right swapped depends on the sphere** [DSS92, IV.6.2,
Definition 6.2.2, p. 384]: on `ℝ³`, for the left monogenic `0`-form `f = y₀ + y₁ e₁e₀` and the
right monogenic `2`-form `ν = ((dx)² ∧ 1)~`, `∫_{|y|=1} f ∧ ν ≠ ∫_{|y|=2} f ∧ ν`: `f ∧ ν` is not
closed, `d(f ∧ ν) = 4e₂e₁ dx₀ ∧ dx₁ ∧ dx₂`, while `f ∂_x = 2e₀ ≠ 0`. -/
theorem exists_isMonogenicForm_isRightMonogenicForm_formSphereIntegral_ne :
    ∃ μ ν : Finset (Fin 3) → smoothCliffordSubmodule 3,
      IsMonogenicForm (smoothPartialLinear 3) false 0 μ ∧ IsRightMonogenicForm true (3 - 0 - 1) ν ∧
        formSphereIntegral (n := 2) 0 1 (formWedgeFun (fun A => (μ A : EuclideanPoint 3 → _))
            (fun A => (ν A : EuclideanPoint 3 → _))) ≠
          formSphereIntegral (n := 2) 0 2 (formWedgeFun (fun A => (μ A : EuclideanPoint 3 → _))
            (fun A => (ν A : EuclideanPoint 3 → _))) := by
  refine ⟨zeroForm swappedResidueLeft, swappedResidueRight, isMonogenicForm_swappedResidueLeft,
    isRightMonogenicForm_swappedResidueRight, ?_⟩
  rw [formWedgeFun_swappedResidue, formSphereIntegral_swappedResidue one_pos,
    formSphereIntegral_swappedResidue two_pos, volume_real_euclideanBall (by norm_num) _ zero_le_one,
    volume_real_euclideanBall (by norm_num) _ zero_le_two]
  intro h
  have hσ := sphereMeasure_real_univ_pos (n := 3) (by norm_num)
  have h0 := sub_eq_zero.2 h
  rw [← sub_smul] at h0
  rcases smul_eq_zero.1 h0 with h1 | h1
  · push_cast at h1
    linarith
  · rw [LinearEquiv.map_eq_zero_iff] at h1
    have h2 := congrArg (· * (𝐞 1 * 𝐞 2)) h1
    simp only [smul_mul_assoc, zero_mul] at h2
    rw [mul_assoc, ← mul_assoc (𝐞 1), gen_mul_gen_self, neg_one_mul, mul_neg, gen_mul_gen_self,
      neg_neg] at h2
    apply euclideanClifford_one_ne_zero (n := 3)
    calc (1 : EuclideanCliffordAlgebra 3) = (1 / 4 : ℝ) • ((4 : ℝ) • 1) := by
          rw [smul_smul]; norm_num
      _ = 0 := by rw [h2, smul_zero]

end SwappedResidue

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.QuaternionicRightTransforms

/-!
# Boundary value problems for the quaternionic Hermitean system

[ABBDeSS12d, §3]. On `ℝ^{4n}` (`EuclideanPoint (4 * n + 4)`), for a smooth domain `Ω = Γ⁺` with
boundary `Γ = ∂Γ` and exterior `Ω⁻`:

* **boundary limits** (`QInnerLimit`, `QOuterLimit`: the coordinates of `F(Y)` tend to those of
  `f(U)` as `Y → U ∈ Γ` from `Ω^±`); a function continuous in `Ω⁺` with limits at every point of
  `Γ` is bounded there and its limit function is continuous on `Γ` (`exists_bound_of_tendsto_inner`,
  and from outside, with a limit at infinity, `exists_bound_of_tendsto_outer`);
* **removability across `Γ` for a twisted operator**: a `C¹` function `∂_P`-monogenic in `Ω⁺` and in
  `Ω⁻` (`P` orthogonal of determinant `1`), vanishing at infinity, with the same limits from both
  sides, vanishes (`qEq_zero_of_jump`, from Painlevé's and Liouville's theorems in the form of the
  `H₂` Cauchy formulae of `Hardy/HypersurfaceHolderInvolution.lean`);
* **harmonic uniqueness**: `∂_P`-monogenic functions are harmonic (`QHarmonicOn`,
  `qHarmonicOn_of_qTwistDirac`), and a harmonic function in `Ω^±` with zero limits on `Γ` (and at
  infinity, outside) vanishes (`qEq_zero_of_harmonic_inner`, `qEq_zero_of_harmonic_outer`, from
  the weak maximum principle);
* **the matrix jump problem**: a Q-Hermitean monogenic circulant matrix in `ℝ^{4n} ∖ Γ`, vanishing
  at infinity, without jump across `Γ`, vanishes (`qCol_eq_zero_of_jump`): its Fourier modes are
  `∂_{P_m}`-monogenic (`isQMonogenicAt_iff_qFourierMode`); so the jump problem has at most one
  solution and `C[G]` is the solution for Hölder `G` (`isQJumpSolution_qCauchyCol`,
  `IsQJumpSolution.eq_qCauchyCol`);
* **[ABBDeSS12d, Theorems 6–12]**: the q-Hermitean jump problem (`jump_iff_eq_3`,
  `eq_3_iff_eq_all`), its right version, the Dirichlet problems for `𝒟ᵀ`, `·𝒟ᵀ` (Theorem 8,
  `dirichlet_iff_qHilbertCol`, `rightDirichlet_iff_qRightHilbertCol`), for the q-Hermitean system
  and its right version (Theorems 9–10), and two-sided monogenicity through the Hilbert transforms
  (Theorems 11–12).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis InnerProductSpace
open scoped TensorProduct Quaternion NNReal ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (4 * n + 4))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (4 * n + 4)
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n
local notation "𝕄at" => Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ
local notation "𝕊" => spinGroup (euclideanQuadraticForm (4 * n + 4))

/-! ## Boundary limits -/

section Limits

variable (D : SmoothDomain (4 * n + 4))

/-- **Interior boundary values**: `F(Y) → f(U)` as `Y → U ∈ Γ` from `Ω⁺`, in coordinates. -/
def QInnerLimit (F : 𝔼 → ℍ𝔸) (f : 𝔼₂ → ℍ𝔸) : Prop :=
  ∀ ξ ∈ D.boundary, Tendsto (fun Y => qCoord (F Y)) (𝓝[domainInner D] (𝔢 ξ)) (𝓝 (qCoord (f ξ)))

/-- **Exterior boundary values**: `F(Y) → f(U)` as `Y → U ∈ Γ` from `Ω⁻`, in coordinates. -/
def QOuterLimit (F : 𝔼 → ℍ𝔸) (f : 𝔼₂ → ℍ𝔸) : Prop :=
  ∀ ξ ∈ D.boundary, Tendsto (fun Y => qCoord (F Y)) (𝓝[domainOuter D] (𝔢 ξ)) (𝓝 (qCoord (f ξ)))

variable {D}

private theorem frontier_domainInner : frontier (domainInner D) = domainBoundary D := by
  rw [frontier, (isOpen_domainInner D).interior_eq, closure_domainInner_eq_union]
  ext x
  constructor
  · rintro ⟨hx | hx, hx'⟩
    · exact absurd hx hx'
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, fun h => notMem_domainBoundary_of_mem_domainInner D h hx⟩

private theorem frontier_domainOuter : frontier (domainOuter D) = domainBoundary D := by
  rw [frontier, (isOpen_domainOuter D).interior_eq, closure_domainOuter_eq_union]
  ext x
  constructor
  · rintro ⟨hx | hx, hx'⟩
    · exact absurd hx hx'
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, fun h => notMem_domainBoundary_of_mem_domainOuter D h hx⟩

private theorem eq_e_symm (x : 𝔼) : x = 𝔢 ((𝔢).symm x) := ((𝔢).apply_symm_apply x).symm

private theorem symm_mem_boundary {x : 𝔼} (hx : x ∈ domainBoundary D) :
    (𝔢).symm x ∈ D.boundary := by
  rw [← mem_domainBoundary_euclideanSpaceEquiv (D := D), ContinuousLinearEquiv.apply_symm_apply]
  exact hx

/-- **Bounds from boundary limits, inside**: a function continuous in `Ω⁺` with limits `f(U)` at
every `U ∈ Γ` is bounded in `Ω⁺`, and `f` is continuous on `Γ`. -/
theorem exists_bound_of_tendsto_inner {V : Type*} [NormedAddCommGroup V] {F : 𝔼 → V}
    (hF : ContinuousOn F (domainInner D)) {f : 𝔼₂ → V}
    (hf : ∀ ξ ∈ D.boundary, Tendsto F (𝓝[domainInner D] (𝔢 ξ)) (𝓝 (f ξ))) :
    ContinuousOn f D.boundary ∧ ∃ M, ∀ x ∈ domainInner D, ‖F x‖ ≤ M := by
  set A := domainInner D
  have hlim : ∀ x ∈ closure A, ∃ y, Tendsto F (𝓝[A] x) (𝓝 y) := fun x hx => by
    rw [closure_domainInner_eq_union] at hx
    rcases hx with hx | hx
    · exact ⟨F x, hF x hx⟩
    · refine ⟨f ((𝔢).symm x), ?_⟩
      have h := hf _ (symm_mem_boundary hx)
      rwa [← eq_e_symm] at h
  have hc := continuousOn_extendFrom le_rfl hlim
  have hbd : ∀ ξ ∈ D.boundary, 𝔢 ξ ∈ closure A := fun ξ hξ =>
    domainBoundary_subset_closure_domainInner D ((mem_domainBoundary_euclideanSpaceEquiv D).2 hξ)
  refine ⟨?_, ?_⟩
  · refine (hc.comp (𝔢).continuous.continuousOn hbd).congr fun ξ hξ => ?_
    exact (extendFrom_eq (hbd ξ hξ) (hf ξ hξ)).symm
  · obtain ⟨M, hM⟩ := (isCompact_closure_domainInner D).exists_bound_of_continuousOn hc
    exact ⟨M, fun x hx => (extendFrom_eq (subset_closure hx) (hF x hx)) ▸ hM x (subset_closure hx)⟩

/-- **Bounds from boundary limits, outside**: a function continuous in `Ω⁻` with limits `f(U)` at
every `U ∈ Γ` and vanishing at infinity is bounded in `Ω⁻`, and `f` is continuous on `Γ`. -/
private theorem exists_bound_of_tendsto_outer {V : Type*} [NormedAddCommGroup V] {F : 𝔼 → V}
    (hF : ContinuousOn F (domainOuter D)) {f : 𝔼₂ → V}
    (hf : ∀ ξ ∈ D.boundary, Tendsto F (𝓝[domainOuter D] (𝔢 ξ)) (𝓝 (f ξ)))
    (hl : Tendsto F (cocompact 𝔼) (𝓝 0)) :
    ContinuousOn f D.boundary ∧ ∃ M, ∀ x ∈ domainOuter D, ‖F x‖ ≤ M := by
  set A := domainOuter D
  have hlim : ∀ x ∈ closure A, ∃ y, Tendsto F (𝓝[A] x) (𝓝 y) := fun x hx => by
    rw [closure_domainOuter_eq_union] at hx
    rcases hx with hx | hx
    · exact ⟨F x, hF x hx⟩
    · refine ⟨f ((𝔢).symm x), ?_⟩
      have h := hf _ (symm_mem_boundary hx)
      rwa [← eq_e_symm] at h
  have hc := continuousOn_extendFrom le_rfl hlim
  have hbd : ∀ ξ ∈ D.boundary, 𝔢 ξ ∈ closure A := fun ξ hξ =>
    domainBoundary_subset_closure_domainOuter D ((mem_domainBoundary_euclideanSpaceEquiv D).2 hξ)
  refine ⟨?_, ?_⟩
  · refine (hc.comp (𝔢).continuous.continuousOn hbd).congr fun ξ hξ => ?_
    exact (extendFrom_eq (hbd ξ hξ) (hf ξ hξ)).symm
  · obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 (hl.eventually (Metric.ball_mem_nhds 0 one_pos))
    obtain ⟨M, hM⟩ := (hK.inter_left isClosed_closure).exists_bound_of_continuousOn
      (hc.mono inter_subset_left)
    refine ⟨max M 1, fun x hx => ?_⟩
    by_cases hxK : x ∈ K
    · rw [← extendFrom_eq (subset_closure hx) (hF x hx)]
      exact (hM x ⟨subset_closure hx, hxK⟩).trans (le_max_left _ _)
    · have := hKc hxK
      simp only [mem_ofPred_eq, dist_zero_right] at this
      exact this.le.trans (le_max_right _ _)

/-- The coordinates of the part `w`. -/
private theorem cliffordCoordinates_qPart (F : 𝔼 → ℍ𝔸) (w : Fin 4) :
    cliffordCoordinates (fun y => qPart w (F y)) = fun y => qCoord (F y) w := by
  funext y
  rw [cliffordCoordinates_apply]
  rfl

private theorem QInnerLimit.part {F : 𝔼 → ℍ𝔸} {f : 𝔼₂ → ℍ𝔸} (h : QInnerLimit D F f) (w : Fin 4) :
    ∀ ξ ∈ D.boundary, Tendsto (cliffordCoordinates fun y => qPart w (F y))
      (𝓝[domainInner D] (𝔢 ξ)) (𝓝 (𝔈 (qPart w (f ξ)))) := fun ξ hξ => by
  rw [cliffordCoordinates_qPart]
  exact tendsto_pi_nhds.1 (h ξ hξ) w

private theorem QOuterLimit.part {F : 𝔼 → ℍ𝔸} {f : 𝔼₂ → ℍ𝔸} (h : QOuterLimit D F f) (w : Fin 4) :
    ∀ ξ ∈ D.boundary, Tendsto (cliffordCoordinates fun y => qPart w (F y))
      (𝓝[domainOuter D] (𝔢 ξ)) (𝓝 (𝔈 (qPart w (f ξ)))) := fun ξ hξ => by
  rw [cliffordCoordinates_qPart]
  exact tendsto_pi_nhds.1 (h ξ hξ) w

theorem QInnerLimit.congr {F : 𝔼 → ℍ𝔸} {f f' : 𝔼₂ → ℍ𝔸} (h : QInnerLimit D F f)
    (hf : ∀ ξ ∈ D.boundary, f ξ = f' ξ) : QInnerLimit D F f' := fun ξ hξ => by
  rw [← hf ξ hξ]; exact h ξ hξ

theorem QOuterLimit.congr {F : 𝔼 → ℍ𝔸} {f f' : 𝔼₂ → ℍ𝔸} (h : QOuterLimit D F f)
    (hf : ∀ ξ ∈ D.boundary, f ξ = f' ξ) : QOuterLimit D F f' := fun ξ hξ => by
  rw [← hf ξ hξ]; exact h ξ hξ

theorem QInnerLimit.congr_fun {F F' : 𝔼 → ℍ𝔸} {f : 𝔼₂ → ℍ𝔸} (h : QInnerLimit D F f)
    (hF : ∀ Y ∈ domainInner D, F Y = F' Y) : QInnerLimit D F' f := fun ξ hξ =>
  (h ξ hξ).congr' (eventually_nhdsWithin_of_forall fun Y hY => by rw [hF Y hY])

theorem QOuterLimit.congr_fun {F F' : 𝔼 → ℍ𝔸} {f : 𝔼₂ → ℍ𝔸} (h : QOuterLimit D F f)
    (hF : ∀ Y ∈ domainOuter D, F Y = F' Y) : QOuterLimit D F' f := fun ξ hξ =>
  (h ξ hξ).congr' (eventually_nhdsWithin_of_forall fun Y hY => by rw [hF Y hY])

theorem QInnerLimit.sub {F F' : 𝔼 → ℍ𝔸} {f f' : 𝔼₂ → ℍ𝔸} (h : QInnerLimit D F f)
    (h' : QInnerLimit D F' f') : QInnerLimit D (fun Y => F Y - F' Y) (fun ξ => f ξ - f' ξ) :=
  fun ξ hξ => by simpa only [qCoord_sub] using (h ξ hξ).sub (h' ξ hξ)

theorem QOuterLimit.sub {F F' : 𝔼 → ℍ𝔸} {f f' : 𝔼₂ → ℍ𝔸} (h : QOuterLimit D F f)
    (h' : QOuterLimit D F' f') : QOuterLimit D (fun Y => F Y - F' Y) (fun ξ => f ξ - f' ξ) :=
  fun ξ hξ => by simpa only [qCoord_sub] using (h ξ hξ).sub (h' ξ hξ)

theorem QInnerLimit.add {F F' : 𝔼 → ℍ𝔸} {f f' : 𝔼₂ → ℍ𝔸} (h : QInnerLimit D F f)
    (h' : QInnerLimit D F' f') : QInnerLimit D (fun Y => F Y + F' Y) (fun ξ => f ξ + f' ξ) :=
  fun ξ hξ => by simpa only [qCoord_add] using (h ξ hξ).add (h' ξ hξ)

theorem QOuterLimit.add {F F' : 𝔼 → ℍ𝔸} {f f' : 𝔼₂ → ℍ𝔸} (h : QOuterLimit D F f)
    (h' : QOuterLimit D F' f') : QOuterLimit D (fun Y => F Y + F' Y) (fun ξ => f ξ + f' ξ) :=
  fun ξ hξ => by simpa only [qCoord_add] using (h ξ hξ).add (h' ξ hξ)

theorem QInnerLimit.map (T : ℍ𝔸 →ₗ[ℝ] ℍ𝔸) {F : 𝔼 → ℍ𝔸} {f : 𝔼₂ → ℍ𝔸} (h : QInnerLimit D F f) :
    QInnerLimit D (fun Y => T (F Y)) (fun ξ => T (f ξ)) := fun ξ hξ =>
  tendsto_qCoord_map T (h ξ hξ)

theorem QOuterLimit.map (T : ℍ𝔸 →ₗ[ℝ] ℍ𝔸) {F : 𝔼 → ℍ𝔸} {f : 𝔼₂ → ℍ𝔸} (h : QOuterLimit D F f) :
    QOuterLimit D (fun Y => T (F Y)) (fun ξ => T (f ξ)) := fun ξ hξ =>
  tendsto_qCoord_map T (h ξ hξ)

/-- Limits from `Ω⁺` are unique. -/
theorem QInnerLimit.unique {F : 𝔼 → ℍ𝔸} {f f' : 𝔼₂ → ℍ𝔸} (h : QInnerLimit D F f)
    (h' : QInnerLimit D F f') {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) : f ξ = f' ξ := by
  have hne : (𝓝[domainInner D] (𝔢 ξ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (domainBoundary_subset_closure_domainInner D ((mem_domainBoundary_euclideanSpaceEquiv D).2 hξ))
  exact qCoord_injective (tendsto_nhds_unique (h ξ hξ) (h' ξ hξ))

/-- Limits from `Ω⁻` are unique. -/
theorem QOuterLimit.unique {F : 𝔼 → ℍ𝔸} {f f' : 𝔼₂ → ℍ𝔸} (h : QOuterLimit D F f)
    (h' : QOuterLimit D F f') {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) : f ξ = f' ξ := by
  have hne : (𝓝[domainOuter D] (𝔢 ξ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (domainBoundary_subset_closure_domainOuter D ((mem_domainBoundary_euclideanSpaceEquiv D).2 hξ))
  exact qCoord_injective (tendsto_nhds_unique (h ξ hξ) (h' ξ hξ))

end Limits

/-! ## Removability across `Γ` for a twisted operator -/

section Removability

variable {D : SmoothDomain (4 * n + 4)} {P : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ}
  {s : spinGroup (euclideanQuadraticForm (4 * n + 4))}
  (hs : ∀ v : Fin (4 * n + 4) → ℝ,
    spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (4 * n + 4)) v) = twistVec P v)
include hs

/-- A `C¹` function with `∂_P F = 0` on an open set is, rotated, smooth monogenic there. -/
private theorem smoothMonogenicOnNhd_spinAd_of_twistDirac_of_C1 {F : 𝔼 → 𝔸} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 (cliffordCoordinates F) Ω)
    (hD : ∀ x ∈ Ω, twistDirac P F x = 0) :
    SmoothMonogenicOnNhd (fun x => spinAd (star s) (F x)) Ω := by
  have hC : CliffordContDiffOn 1 (fun x => spinAd (star s) (F x)) Ω := by
    have h := (spinAdCoord (star s)).toContinuousLinearMap.contDiff.comp_contDiffOn hF
    refine h.congr fun x _ => ?_
    simp [cliffordCoordinates_apply, spinAdCoord_apply]
  have hE : EqOn (smoothDirac fun x => spinAd (star s) (F x)) 0 Ω := by
    intro y hy
    have hd : DifferentiableAt ℝ (cliffordCoordinates F) y :=
      (hF.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
    have h := twistDirac_eq_rotDirac hs hd
    rw [hD y hy, rotDirac] at h
    have := congrArg (spinAd (star s)) h
    rwa [spinAd_star_spinAd, map_zero, eq_comm] at this
  exact smoothMonogenicOnNhd_of_cliffordContDiffOn_one (n := 4 * n + 3) (by omega) hΩ hC hE

/-- **Removability across `Γ` for `∂_P`**, Clifford-valued: a function `C¹` and `∂_P`-monogenic in
`Ω⁺` and in `Ω⁻`, vanishing at infinity, with the same limits `f` from both sides, vanishes. -/
private theorem twist_eq_zero_of_jump {F : 𝔼 → 𝔸}
    (hFi : ContDiffOn ℝ 1 (cliffordCoordinates F) (domainInner D))
    (hFo : ContDiffOn ℝ 1 (cliffordCoordinates F) (domainOuter D))
    (hDi : ∀ x ∈ domainInner D, twistDirac P F x = 0)
    (hDo : ∀ x ∈ domainOuter D, twistDirac P F x = 0)
    (hl : Tendsto (cliffordCoordinates F) (cocompact 𝔼) (𝓝 0)) {f : 𝔼₂ → 𝔸}
    (hi : ∀ ξ ∈ D.boundary,
      Tendsto (cliffordCoordinates F) (𝓝[domainInner D] (𝔢 ξ)) (𝓝 (𝔈 (f ξ))))
    (ho : ∀ ξ ∈ D.boundary,
      Tendsto (cliffordCoordinates F) (𝓝[domainOuter D] (𝔢 ξ)) (𝓝 (𝔈 (f ξ))))
    {x : 𝔼} (hx : x ∉ domainBoundary D) : F x = 0 := by
  obtain ⟨hfc, Mi, hMi⟩ := exists_bound_of_tendsto_inner hFi.continuousOn hi
  obtain ⟨-, Mo, hMo⟩ := exists_bound_of_tendsto_outer hFo.continuousOn ho hl
  have hbi := hasInnerBoundaryValue_of_tendsto (F := F) (f := f) (M := Mi) hFi.continuousOn
    (fun y hy => by simpa [cliffordCoordinates_apply] using hMi y hy) hfc hi
  have hbo := hasOuterBoundaryValue_of_tendsto (F := F) (f := f) (M := Mo) hFo.continuousOn
    (fun y hy => by simpa [cliffordCoordinates_apply] using hMo y hy) hfc ho
  exact eq_zero_of_hasInnerBoundaryValue_of_hasOuterBoundaryValue_rot s
    (smoothMonogenicOnNhd_spinAd_of_twistDirac_of_C1 hs (isOpen_domainInner D) hFi hDi)
    (smoothMonogenicOnNhd_spinAd_of_twistDirac_of_C1 hs (isOpen_domainOuter D) hFo hDo) hl hbi hbo
    hx

/-- **Removability across `Γ` for `∂_P`** [ABBDeSS12d, p. 8, Painlevé and Liouville]: an
`ℍ_{4n}`-valued function `C¹` and `∂_P`-monogenic in `Ω⁺` and in `Ω⁻`, vanishing at infinity,
with the same limits `f` from both sides of `Γ`, vanishes off `Γ`. -/
theorem qEq_zero_of_jump {F : 𝔼 → ℍ𝔸} (hFi : QC1 F (domainInner D))
    (hFo : QC1 F (domainOuter D)) (hDi : ∀ x ∈ domainInner D, qTwistDirac P F x = 0)
    (hDo : ∀ x ∈ domainOuter D, qTwistDirac P F x = 0)
    (hl : Tendsto (fun y => qCoord (F y)) (cocompact 𝔼) (𝓝 0)) {f : 𝔼₂ → ℍ𝔸}
    (hi : QInnerLimit D F f) (ho : QOuterLimit D F f) {x : 𝔼} (hx : x ∉ domainBoundary D) :
    F x = 0 := by
  refine qext fun w => ?_
  rw [map_zero]
  have hD : ∀ U : Set 𝔼, (∀ x ∈ U, qTwistDirac P F x = 0) →
      ∀ x ∈ U, twistDirac P (fun y => qPart w (F y)) x = 0 := fun U h x hx => by
    have := congrArg (qPart w) (h x hx)
    rwa [qPart_qTwistDirac, map_zero] at this
  refine twist_eq_zero_of_jump hs (hFi w) (hFo w) (hD _ hDi) (hD _ hDo) ?_ (hi.part w)
    (ho.part w) hx
  rw [cliffordCoordinates_qPart]
  exact tendsto_pi_nhds.1 hl w

end Removability

/-! ## Linear operations on the twisted operators -/

section Linear

private theorem qTwistDirac_sub (P : 𝕄at) {F G : 𝔼 → ℍ𝔸} {x : 𝔼}
    (hF : DifferentiableAt ℝ (fun y => qCoord (F y)) x)
    (hG : DifferentiableAt ℝ (fun y => qCoord (G y)) x) :
    qTwistDirac P (fun y => F y - G y) x = qTwistDirac P F x - qTwistDirac P G x := by
  refine qext fun w => ?_
  simp only [qPart_qTwistDirac, map_sub]
  exact twistDirac_sub_apply P (differentiableAt_qPart hF w) (differentiableAt_qPart hG w)

private theorem qTwistDirac_congr (P : 𝕄at) {F G : 𝔼 → ℍ𝔸} {x : 𝔼} (h : F =ᶠ[𝓝 x] G) :
    qTwistDirac P F x = qTwistDirac P G x := by
  refine qext fun w => ?_
  simp only [qPart_qTwistDirac]
  exact twistDirac_congr_nhds P (h.mono fun y hy => by simp only [hy])

/-- Q-Hermitean monogenicity only depends on the matrix near the point. -/
private theorem IsQMonogenicAt.congr_nhds {Φ Ψ : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼} (h : IsQMonogenicAt Φ x)
    (he : ∀ c, Φ c =ᶠ[𝓝 x] Ψ c) : IsQMonogenicAt Ψ x := by
  have e : ∀ q c, qDiracX q (Ψ c) x = qDiracX q (Φ c) x := fun q c => (qDiracX_congr q (he c)).symm
  unfold IsQMonogenicAt qDiracMatT qDiracZ at h ⊢
  simpa only [e] using h

/-- q-Hermitean monogenicity only depends on the function near the point. -/
private theorem IsQHMonogenicAt.congr_nhds {F G : 𝔼 → ℍ𝔸} {x : 𝔼} (h : IsQHMonogenicAt F x)
    (he : F =ᶠ[𝓝 x] G) : IsQHMonogenicAt G x := by
  rw [isQHMonogenicAt_iff] at h ⊢
  exact fun r => (qDiracX_congr r he).symm.trans (h r)

private theorem qFourierMode_sub (Φ Ψ : Fin 4 → 𝔼 → ℍ𝔸) (m : Fin 4) (y : 𝔼) :
    qFourierMode (fun c y => Φ c y - Ψ c y) m y = qFourierMode Φ m y - qFourierMode Ψ m y := by
  simp only [qFourierMode]
  rw [← Pi.sub_apply, ← map_sub]
  rfl

/-- **`𝒟ᵀ` is subtractive** on matrices differentiable at the point. -/
theorem IsQMonogenicAt.sub {Φ Ψ : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (hΦ : ∀ c, DifferentiableAt ℝ (fun y => qCoord (Φ c y)) x)
    (hΨ : ∀ c, DifferentiableAt ℝ (fun y => qCoord (Ψ c y)) x) (h : IsQMonogenicAt Φ x)
    (h' : IsQMonogenicAt Ψ x) : IsQMonogenicAt (fun c y => Φ c y - Ψ c y) x := by
  have hd : ∀ c, DifferentiableAt ℝ (fun y => qCoord (Φ c y - Ψ c y)) x := fun c => by
    simp only [qCoord_sub]
    exact (hΦ c).sub (hΨ c)
  rw [isQMonogenicAt_iff_qFourierMode hΦ] at h
  rw [isQMonogenicAt_iff_qFourierMode hΨ] at h'
  rw [isQMonogenicAt_iff_qFourierMode hd]
  intro m
  have e : qFourierMode (fun c y => Φ c y - Ψ c y) m =
      fun y => qFourierMode Φ m y - qFourierMode Ψ m y := funext (qFourierMode_sub Φ Ψ m)
  rw [e, qTwistDirac_sub _ (differentiableAt_qFourierMode hΦ m)
    (differentiableAt_qFourierMode hΨ m), h m, h' m, sub_zero]

end Linear

/-! ## Harmonic uniqueness -/

section Harmonic

variable {D : SmoothDomain (4 * n + 4)}

/-- `F` is harmonic in `Ω`, in the coordinates. -/
def QHarmonicOn (F : 𝔼 → ℍ𝔸) (Ω : Set 𝔼) : Prop :=
  HarmonicOnNhd (fun y : 𝔼₂ => qCoord (F (𝔢 y))) (𝔢 ⁻¹' Ω)

theorem QHarmonicOn.sub {F G : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hF : QHarmonicOn F Ω)
    (hG : QHarmonicOn G Ω) : QHarmonicOn (fun y => F y - G y) Ω := by
  have e : (fun y : 𝔼₂ => qCoord (F (𝔢 y) - G (𝔢 y))) =
      (fun y : 𝔼₂ => qCoord (F (𝔢 y))) - fun y => qCoord (G (𝔢 y)) :=
    funext fun y => qCoord_sub _ _
  unfold QHarmonicOn
  rw [e]
  exact HarmonicOnNhd.sub hF hG

theorem QHarmonicOn.add {F G : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hF : QHarmonicOn F Ω)
    (hG : QHarmonicOn G Ω) : QHarmonicOn (fun y => F y + G y) Ω := by
  have e : (fun y : 𝔼₂ => qCoord (F (𝔢 y) + G (𝔢 y))) =
      (fun y : 𝔼₂ => qCoord (F (𝔢 y))) + fun y => qCoord (G (𝔢 y)) :=
    funext fun y => qCoord_add _ _
  unfold QHarmonicOn
  rw [e]
  exact HarmonicOnNhd.add hF hG

theorem QHarmonicOn.map (T : ℍ𝔸 →ₗ[ℝ] ℍ𝔸) {F : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hF : QHarmonicOn F Ω) :
    QHarmonicOn (fun y => T (F y)) Ω := by
  have e : (fun y : 𝔼₂ => qCoord (T (F (𝔢 y)))) =
      (qCoordCLM T) ∘ fun y : 𝔼₂ => qCoord (F (𝔢 y)) :=
    funext fun y => qCoord_map T _
  unfold QHarmonicOn
  rw [e]
  exact hF.comp_CLM _

theorem QHarmonicOn.mono {F : 𝔼 → ℍ𝔸} {Ω Ω' : Set 𝔼} (hF : QHarmonicOn F Ω) (h : Ω' ⊆ Ω) :
    QHarmonicOn F Ω' :=
  HarmonicOnNhd.mono hF (preimage_mono h)

theorem QHarmonicOn.congr {F G : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hF : QHarmonicOn F Ω)
    (h : ∀ y ∈ Ω, G y = F y) : QHarmonicOn G Ω := by
  intro y hy
  have hO : 𝔢 ⁻¹' Ω ∈ 𝓝 y := (hΩ.preimage (𝔢).continuous).mem_nhds hy
  refine (harmonicAt_congr_nhds ?_).1 (hF y hy)
  filter_upwards [hO] with z hz
  simp only [h _ hz]

/-- **`∂_P`-monogenic functions are harmonic**: a `C¹` function with `∂_P F = 0` on an open set,
`P` orthogonal of determinant `1`, is harmonic there. -/
theorem qHarmonicOn_of_qTwistDirac {P : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ}
    {s : spinGroup (euclideanQuadraticForm (4 * n + 4))}
    (hs : ∀ v : Fin (4 * n + 4) → ℝ,
      spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (4 * n + 4)) v) = twistVec P v)
    {F : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hF : QC1 F Ω)
    (hD : ∀ x ∈ Ω, qTwistDirac P F x = 0) : QHarmonicOn F Ω := by
  have hw : ∀ w, HarmonicOnNhd (cliffordCoordinatesL2 fun y => qPart w (F y)) (𝔢 ⁻¹' Ω) :=
    fun w => by
      have hm := smoothMonogenicOnNhd_spinAd_of_twistDirac_of_C1 hs hΩ (hF w) fun x hx => by
        have := congrArg (qPart w) (hD x hx)
        rwa [qPart_qTwistDirac, map_zero] at this
      have hh := (hm.harmonicOnNhd hΩ).comp_CLM (spinAdCoord s).toContinuousLinearMap
      convert hh using 1
      funext y
      simp [cliffordCoordinatesL2, cliffordCoordinates_apply, spinAdCoord_apply,
        spinAd_spinAd_star]
  have e : (fun y : 𝔼₂ => qCoord (F (𝔢 y))) = fun y => ∑ w,
      ContinuousLinearMap.single ℝ (fun _ : Fin 4 => EuclideanCliffordCoordinates (4 * n + 4)) w
        (cliffordCoordinatesL2 (fun z => qPart w (F z)) y) := by
    funext y
    funext w
    simp [qCoord, cliffordCoordinatesL2, cliffordCoordinates_apply, Pi.single_apply]
  unfold QHarmonicOn
  rw [e]
  simp only [Fin.sum_univ_four]
  exact (((hw 0).comp_CLM _).add ((hw 1).comp_CLM _)).add ((hw 2).comp_CLM _) |>.add
    ((hw 3).comp_CLM _)

/-- **Harmonic uniqueness**: a harmonic function in an open `Ω`, tending to `0` at the frontier of
`Ω` and at infinity within `Ω`, vanishes in `Ω` (the weak maximum principle). -/
theorem QHarmonicOn.eq_zero {F : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hF : QHarmonicOn F Ω)
    (hfr : ∀ x ∈ frontier Ω, Tendsto (fun y => qCoord (F y)) (𝓝[Ω] x) (𝓝 0))
    (hinf : Tendsto (fun y => qCoord (F y)) (cocompact 𝔼 ⊓ 𝓟 Ω) (𝓝 0)) {x : 𝔼} (hx : x ∈ Ω) :
    F x = 0 := by
  apply qCoord_injective
  rw [qCoord_zero]
  funext w A
  set ℓ : (Fin 4 → EuclideanCliffordCoordinates (4 * n + 4)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (4 * n + 4)) => ℝ) A).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 => EuclideanCliffordCoordinates (4 * n + 4)) w)
  have hΩ' : IsOpen (𝔢 ⁻¹' Ω) := hΩ.preimage (𝔢).continuous
  have hℓ0 : ℓ 0 = 0 := map_zero ℓ
  have h := eq_zero_of_tendsto_frontier hΩ' (hF.comp_CLM ℓ) ?_ ?_ (x := (𝔢).symm x)
    (by simpa using hx)
  · simpa [ℓ] using h
  · intro ξ hξ
    rw [← IsOpenMap.preimage_frontier_eq_frontier_preimage
      (show IsOpenMap 𝔢 from (𝔢).toHomeomorph.isOpenMap) (𝔢).continuous] at hξ
    have ht : Tendsto (fun y : 𝔼₂ => 𝔢 y) (𝓝[𝔢 ⁻¹' Ω] ξ) (𝓝[Ω] (𝔢 ξ)) :=
      (𝔢).continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ _)
    have := ((ℓ.continuous.tendsto 0).comp ((hfr _ hξ).comp ht))
    rwa [hℓ0] at this
  · have ht : Tendsto (fun y : 𝔼₂ => 𝔢 y) (cocompact 𝔼₂ ⊓ 𝓟 (𝔢 ⁻¹' Ω)) (cocompact 𝔼 ⊓ 𝓟 Ω) :=
      tendsto_inf.2 ⟨((𝔢).toHomeomorph.isClosedEmbedding.tendsto_cocompact).mono_left
        inf_le_left, tendsto_principal.2 (eventually_inf_principal.2
          (Eventually.of_forall fun y hy => hy))⟩
    have := ((ℓ.continuous.tendsto 0).comp (hinf.comp ht))
    rwa [hℓ0] at this

private theorem cocompact_inf_principal_domainInner : cocompact 𝔼 ⊓ 𝓟 (domainInner D) = ⊥ :=
  inf_principal_eq_bot.2 (mem_of_superset (isCompact_closure_domainInner D).compl_mem_cocompact
    (compl_subset_compl.2 subset_closure))

/-- **Harmonic uniqueness inside**: harmonic in `Ω⁺` with zero limits on `Γ` gives `0`. -/
theorem qEq_zero_of_harmonic_inner {F : 𝔼 → ℍ𝔸} (hF : QHarmonicOn F (domainInner D))
    (h : QInnerLimit D F 0) {x : 𝔼} (hx : x ∈ domainInner D) : F x = 0 := by
  refine hF.eq_zero (isOpen_domainInner D) (fun y hy => ?_) ?_ hx
  · rw [frontier_domainInner] at hy
    have := h _ (symm_mem_boundary hy)
    rwa [← eq_e_symm, Pi.zero_apply, qCoord_zero] at this
  · rw [cocompact_inf_principal_domainInner]
    exact tendsto_bot

/-- **Harmonic uniqueness outside**: harmonic in `Ω⁻` with zero limits on `Γ`, vanishing at
infinity, gives `0`. -/
theorem qEq_zero_of_harmonic_outer {F : 𝔼 → ℍ𝔸} (hF : QHarmonicOn F (domainOuter D))
    (h : QOuterLimit D F 0) (hl : Tendsto (fun y => qCoord (F y)) (cocompact 𝔼) (𝓝 0))
    {x : 𝔼} (hx : x ∈ domainOuter D) : F x = 0 := by
  refine hF.eq_zero (isOpen_domainOuter D) (fun y hy => ?_) (hl.mono_left inf_le_left) hx
  rw [frontier_domainOuter] at hy
  have := h _ (symm_mem_boundary hy)
  rwa [← eq_e_symm, Pi.zero_apply, qCoord_zero] at this

end Harmonic

/-! ## The Cauchy integrals of `C_{r,s}` on both sides of `Γ` -/

section Cauchy

variable {D : SmoothDomain (4 * n + 4)}

private theorem notMem_domainInner_of_mem_domainOuter {x : 𝔼} (hx : x ∈ domainOuter D) :
    x ∉ domainInner D := fun h => by
  rw [mem_domainOuter_iff] at hx
  rw [mem_domainInner_iff] at h
  linarith

private theorem domainInner_subset_compl : domainInner D ⊆ (domainBoundary D)ᶜ := fun _ hx =>
  notMem_domainBoundary_of_mem_domainInner D hx

private theorem domainOuter_subset_compl : domainOuter D ⊆ (domainBoundary D)ᶜ := fun _ hx =>
  notMem_domainBoundary_of_mem_domainOuter D hx

/-- `C_{M,N}[g]` is `C¹` off `Γ`. -/
private theorem QC1.qTwistCauchy' (M N : 𝕄at) {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) :
    QC1 (qTwistCauchy D M N g) (domainBoundary D)ᶜ :=
  qc1_iff.2 ((contDiffOn_qCoord_qTwistCauchy M N hg).of_le (by simp))

/-- `C_{r,s} g` is harmonic off `Γ`. -/
private theorem qHarmonicOn_qTwistCauchy (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hsub : Ω ⊆ (domainBoundary D)ᶜ) :
    QHarmonicOn (qTwistCauchy D (𝐌 r) (𝐌 s) g) Ω :=
  qHarmonicOn_of_qTwistDirac (quatSpin_spec r) hΩ ((QC1.qTwistCauchy' _ _ hg).mono hsub)
    fun _ hx => qDiracX_qTwistCauchy_self r s hg (hsub hx)

/-- `C_{r,s} g` vanishes at infinity. -/
private theorem tendsto_qTwistCauchy_cocompact (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) :
    Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g Y)) (cocompact 𝔼) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun w => ?_
  have h := tendsto_twistCauchy_cocompact (quatSpin_spec r) (quatStructure_transpose_mul_self n r)
    (by omega) (𝐌 s) (hg w)
  convert h using 1
  funext Y
  simp only [qCoord, qPart_qTwistCauchy, cliffordCoordinates_apply]

/-- `−n_r n_r g = g` on `Γ`. -/
theorem qTwistDensity_self (r : Fin 4) (g : 𝔼₂ → ℍ𝔸) {ζ : 𝔼₂} (hζ : ζ ∈ D.boundary) :
    qTwistDensity D (𝐌 r) (𝐌 r) g ζ = g ζ := by
  have h := qTwistDensity_add_qTwistDensity (D := D) r r g hζ
  simp only [↓reduceIte] at h
  rw [← two_smul ℝ] at h
  exact smul_right_injective _ two_ne_zero h

variable {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hν hν1

private theorem qInnerLimit_qTwistCauchy (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    QInnerLimit D (qTwistCauchy D (𝐌 r) (𝐌 s) g) (fun ξ => (2 : ℝ)⁻¹ •
      qTwistDensity D (𝐌 r) (𝐌 s) g ξ + (2 : ℝ)⁻¹ • qTwistHilbert D (𝐌 r) (𝐌 s) g ξ) :=
  fun _ hξ => tendsto_qTwistCauchy_domainInner (quatSpin_spec r)
    (quatStructure_transpose_mul_self n r) hν hν1 (𝐌 s) hg hξ

private theorem qOuterLimit_qTwistCauchy (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    QOuterLimit D (qTwistCauchy D (𝐌 r) (𝐌 s) g) (fun ξ => -((2 : ℝ)⁻¹ •
      qTwistDensity D (𝐌 r) (𝐌 s) g ξ) + (2 : ℝ)⁻¹ • qTwistHilbert D (𝐌 r) (𝐌 s) g ξ) :=
  fun _ hξ => tendsto_qTwistCauchy_domainOuter (quatSpin_spec r)
    (quatStructure_transpose_mul_self n r) hν hν1 (𝐌 s) hg hξ

/-- `C_{r,r}⁺ g = ½(g + H_{r,r} g)`. -/
private theorem qInnerLimit_qTwistCauchy_self (r : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    QInnerLimit D (qTwistCauchy D (𝐌 r) (𝐌 r) g)
      (fun ξ => (2 : ℝ)⁻¹ • (g ξ + qTwistHilbert D (𝐌 r) (𝐌 r) g ξ)) :=
  (qInnerLimit_qTwistCauchy hν hν1 r r hg).congr fun ξ hξ => by
    rw [qTwistDensity_self r g hξ, smul_add]

/-- `C_{r,r}⁻ g = ½(H_{r,r} g − g)`. -/
private theorem qOuterLimit_qTwistCauchy_self (r : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    QOuterLimit D (qTwistCauchy D (𝐌 r) (𝐌 r) g)
      (fun ξ => (2 : ℝ)⁻¹ • (qTwistHilbert D (𝐌 r) (𝐌 r) g ξ - g ξ)) :=
  (qOuterLimit_qTwistCauchy hν hν1 r r hg).congr fun ξ hξ => by
    rw [qTwistDensity_self r g hξ, smul_sub]
    abel

/-- **The jump problem for `∂_{X_r}`**: a function `C¹` and `∂_{X_r}`-monogenic in `Ω⁺` and in
`Ω⁻`, vanishing at infinity, with the jump `ψ⁺ − ψ⁻ = g` across `Γ`, is `C_{r,r} g`. -/
theorem eq_qTwistCauchy_of_jump (r : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ψ : 𝔼 → ℍ𝔸}
    (hi : QC1 ψ (domainInner D)) (ho : QC1 ψ (domainOuter D))
    (hDi : ∀ x ∈ domainInner D, qDiracX r ψ x = 0) (hDo : ∀ x ∈ domainOuter D, qDiracX r ψ x = 0)
    (hl : Tendsto (fun Y => qCoord (ψ Y)) (cocompact 𝔼) (𝓝 0)) {ψp ψm : 𝔼₂ → ℍ𝔸}
    (hpi : QInnerLimit D ψ ψp) (hpo : QOuterLimit D ψ ψm)
    (hj : ∀ ξ ∈ D.boundary, ψp ξ - ψm ξ = g ξ) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    ψ Y = qTwistCauchy D (𝐌 r) (𝐌 r) g Y := by
  have hc := hg.qCont hν
  have hC := QC1.qTwistCauchy' (𝐌 r) (𝐌 r) hc
  have hD : ∀ U : Set 𝔼, IsOpen U → U ⊆ (domainBoundary D)ᶜ → QC1 ψ U →
      (∀ x ∈ U, qDiracX r ψ x = 0) →
      ∀ x ∈ U, qTwistDirac (𝐌 r) (fun y => ψ y - qTwistCauchy D (𝐌 r) (𝐌 r) g y) x = 0 :=
    fun U hU hsub hψ hψD x hx => by
      rw [qTwistDirac_sub _ (hψ.differentiableAt hU hx)
        (differentiableAt_qCoord_qTwistCauchy _ _ hc (hsub hx)), ← qDiracX_eq_qTwistDirac,
        ← qDiracX_eq_qTwistDirac, hψD x hx, qDiracX_qTwistCauchy_self r r hc (hsub hx), sub_zero]
  have h0 := qEq_zero_of_jump (quatSpin_spec r) (hi.sub (hC.mono domainInner_subset_compl))
    (ho.sub (hC.mono domainOuter_subset_compl))
    (hD _ (isOpen_domainInner D) domainInner_subset_compl hi hDi)
    (hD _ (isOpen_domainOuter D) domainOuter_subset_compl ho hDo)
    (by simpa only [qCoord_sub, sub_zero] using hl.sub (tendsto_qTwistCauchy_cocompact r r hc))
    (hpi.sub (qInnerLimit_qTwistCauchy_self hν hν1 r hg))
    ((hpo.sub (qOuterLimit_qTwistCauchy_self hν hν1 r hg)).congr fun ξ hξ => by
      have e : ψp ξ = ψm ξ + g ξ := by rw [← hj ξ hξ]; abel
      rw [e]
      module) hY
  exact sub_eq_zero.1 h0

/-- **The Dirichlet problem for `∂_{X_r}`**: if `f` is `C¹` and `∂_{X_r}`-monogenic in `Ω⁺` with
boundary values `g`, then `f = C_{r,r} g` in `Ω⁺`, `C_{r,r} g = 0` in `Ω⁻` and `H_{r,r} g = g`
on `Γ`. -/
theorem dirichlet_qTwistCauchy (r : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {f : 𝔼 → ℍ𝔸}
    (hf : QC1 f (domainInner D)) (hD : ∀ x ∈ domainInner D, qDiracX r f x = 0)
    (hfl : QInnerLimit D f g) :
    (∀ Y ∈ domainInner D, f Y = qTwistCauchy D (𝐌 r) (𝐌 r) g Y) ∧
      (∀ Y ∈ domainOuter D, qTwistCauchy D (𝐌 r) (𝐌 r) g Y = 0) ∧
      ∀ ξ ∈ D.boundary, qTwistHilbert D (𝐌 r) (𝐌 r) g ξ = g ξ := by
  classical
  have hc := hg.qCont hν
  set C := qTwistCauchy D (𝐌 r) (𝐌 r) g
  have hC := QC1.qTwistCauchy' (𝐌 r) (𝐌 r) hc
  set Φ : 𝔼 → ℍ𝔸 := fun Y => if Y ∈ domainInner D then C Y - f Y else C Y
  have hΦi : ∀ Y ∈ domainInner D, Φ Y = C Y - f Y := fun Y hY => by
    simp only [Φ, hY, ↓reduceIte]
  have hΦo : ∀ Y ∈ domainOuter D, Φ Y = C Y := fun Y hY => by
    simp only [Φ, notMem_domainInner_of_mem_domainOuter hY, ↓reduceIte]
  have hO := isOpen_domainInner D
  have hO' := isOpen_domainOuter D
  have h0 : ∀ Y ∉ domainBoundary D, Φ Y = 0 := by
    intro Y hY
    refine qEq_zero_of_jump (quatSpin_spec r)
      (((hC.mono domainInner_subset_compl).sub hf).congr hΦi)
      ((hC.mono domainOuter_subset_compl).congr hΦo) (fun x hx => ?_) (fun x hx => ?_) ?_
      (((qInnerLimit_qTwistCauchy_self hν hν1 r hg).sub hfl).congr_fun fun Y hY => (hΦi Y hY).symm)
      (((qOuterLimit_qTwistCauchy_self hν hν1 r hg).congr_fun fun Y hY =>
        (hΦo Y hY).symm).congr fun ξ _ => by module) hY
    · rw [qTwistDirac_congr _ (Filter.eventuallyEq_of_mem (hO.mem_nhds hx) hΦi),
        qTwistDirac_sub _ (differentiableAt_qCoord_qTwistCauchy _ _ hc
          (domainInner_subset_compl hx)) (hf.differentiableAt hO hx),
        ← qDiracX_eq_qTwistDirac, ← qDiracX_eq_qTwistDirac, hD x hx,
        qDiracX_qTwistCauchy_self r r hc (domainInner_subset_compl hx), sub_zero]
    · rw [qTwistDirac_congr _ (Filter.eventuallyEq_of_mem (hO'.mem_nhds hx) hΦo),
        ← qDiracX_eq_qTwistDirac, qDiracX_qTwistCauchy_self r r hc (domainOuter_subset_compl hx)]
    · refine (tendsto_qTwistCauchy_cocompact r r hc).congr' ?_
      filter_upwards [mem_of_superset (isCompact_closure_domainInner D).compl_mem_cocompact
        (compl_subset_compl.2 subset_closure)] with Y hY
      have hY' : Y ∉ domainInner D := hY
      exact congrArg qCoord (show C Y = Φ Y by simp only [Φ, hY', ↓reduceIte])
  have hfC : ∀ Y ∈ domainInner D, f Y = C Y := fun Y hY => by
    have := h0 Y (domainInner_subset_compl hY)
    rw [hΦi Y hY, sub_eq_zero] at this
    exact this.symm
  refine ⟨hfC, fun Y hY => ?_, fun ξ hξ => ?_⟩
  · rw [← hΦo Y hY]; exact h0 Y (domainOuter_subset_compl hY)
  · have h1 := (hfl.congr_fun hfC).unique (qInnerLimit_qTwistCauchy_self hν hν1 r hg) hξ
    have h2 : (2 : ℝ) • g ξ = g ξ + qTwistHilbert D (𝐌 r) (𝐌 r) g ξ := by
      calc (2 : ℝ) • g ξ = (2 : ℝ) • ((2 : ℝ)⁻¹ • (g ξ + qTwistHilbert D (𝐌 r) (𝐌 r) g ξ)) := by
            rw [← h1]
        _ = g ξ + qTwistHilbert D (𝐌 r) (𝐌 r) g ξ := by rw [smul_smul]; norm_num
    rw [two_smul] at h2
    exact (add_left_cancel h2).symm

end Cauchy

/-! ## The matrix jump problem -/

section MatrixJump

variable {D : SmoothDomain (4 * n + 4)}

private theorem qCoord_qFourierMode (Φ : Fin 4 → 𝔼 → ℍ𝔸) (m : Fin 4) (y : 𝔼) :
    qCoord (qFourierMode Φ m y) = ∑ c, qCoordCLM (jPow qJ (m * c)) (qCoord (Φ c y)) := by
  simp only [qFourierMode, jFourier_apply, qCoord_sum, qCoord_map]

private theorem qc1_qFourierMode {Φ : Fin 4 → 𝔼 → ℍ𝔸} {U : Set 𝔼} (h : ∀ c, QC1 (Φ c) U)
    (m : Fin 4) : QC1 (qFourierMode Φ m) U := by
  rw [qc1_iff]
  simp only [qCoord_qFourierMode]
  exact ContDiffOn.sum fun c _ => (qCoordCLM _).contDiff.comp_contDiffOn (qc1_iff.1 (h c))

private theorem tendsto_qFourierMode {Φ : Fin 4 → 𝔼 → ℍ𝔸} {l : Filter 𝔼} {φ : Fin 4 → ℍ𝔸}
    (h : ∀ c, Tendsto (fun y => qCoord (Φ c y)) l (𝓝 (qCoord (φ c)))) (m : Fin 4) :
    Tendsto (fun y => qCoord (qFourierMode Φ m y)) l (𝓝 (qCoord (jFourier qJ φ m))) := by
  simp only [qCoord_qFourierMode]
  have e : qCoord (jFourier qJ φ m) = ∑ c, qCoordCLM (jPow qJ (m * c)) (qCoord (φ c)) := by
    simp only [jFourier_apply, qCoord_sum, qCoord_map]
  rw [e]
  exact tendsto_finsetSum _ fun c _ => ((qCoordCLM _).continuous.tendsto _).comp (h c)

/-- **Uniqueness for the matrix jump problem** [ABBDeSS12d, p. 8]: a circulant matrix function
`C¹` and Q-Hermitean monogenic in `Ω⁺` and in `Ω⁻`, vanishing at infinity, with the same limits
from both sides of `Γ`, vanishes off `Γ`: its Fourier modes are `∂_{P_m}`-monogenic, so each
vanishes by removability. -/
theorem qCol_eq_zero_of_jump {Φ : Fin 4 → 𝔼 → ℍ𝔸} (hi : ∀ c, QC1 (Φ c) (domainInner D))
    (ho : ∀ c, QC1 (Φ c) (domainOuter D)) (hmi : ∀ x ∈ domainInner D, IsQMonogenicAt Φ x)
    (hmo : ∀ x ∈ domainOuter D, IsQMonogenicAt Φ x)
    (hl : ∀ c, Tendsto (fun y => qCoord (Φ c y)) (cocompact 𝔼) (𝓝 0))
    {φ : Fin 4 → 𝔼₂ → ℍ𝔸} (hli : ∀ c, QInnerLimit D (Φ c) (φ c))
    (hlo : ∀ c, QOuterLimit D (Φ c) (φ c)) {x : 𝔼} (hx : x ∉ domainBoundary D) (c : Fin 4) :
    Φ c x = 0 := by
  have hm : ∀ m, qFourierMode Φ m x = 0 := fun m => by
    refine qEq_zero_of_jump (qPSpin_spec m) (qc1_qFourierMode hi m) (qc1_qFourierMode ho m)
      (fun y hy => ?_) (fun y hy => ?_) ?_ (f := fun ξ => jFourier qJ (fun c => φ c ξ) m)
      (fun ξ hξ => tendsto_qFourierMode (fun c => hli c ξ hξ) m)
      (fun ξ hξ => tendsto_qFourierMode (fun c => hlo c ξ hξ) m) hx
    · exact (isQMonogenicAt_iff_qFourierMode fun c =>
        (hi c).differentiableAt (isOpen_domainInner D) hy).1 (hmi y hy) m
    · exact (isQMonogenicAt_iff_qFourierMode fun c =>
        (ho c).differentiableAt (isOpen_domainOuter D) hy).1 (hmo y hy) m
    · have h := tendsto_qFourierMode (φ := 0) (fun c => by
        simpa only [Pi.zero_apply, qCoord_zero] using hl c) m
      simpa only [map_zero, Pi.zero_apply, qCoord_zero] using h
  rw [eq_sum_qFourierMode Φ c x]
  simp [hm]

/-- **A solution of the matrix jump problem (4)** [ABBDeSS12d, p. 7] for the circulant matrix with
first column `G`: a circulant matrix `Ψ`, `C¹` and Q-Hermitean monogenic in `ℝ^{4n} ∖ Γ`,
vanishing at infinity, with limits `Ψ^±` on `Γ` from `Ω^±` and `Ψ⁺ − Ψ⁻ = G` on `Γ`. -/
def IsQJumpSolution (D : SmoothDomain (4 * n + 4)) (G : Fin 4 → 𝔼₂ → ℍ𝔸)
    (Ψ : Fin 4 → 𝔼 → ℍ𝔸) : Prop :=
  (∀ c, QC1 (Ψ c) (domainBoundary D)ᶜ) ∧ (∀ Y ∉ domainBoundary D, IsQMonogenicAt Ψ Y) ∧
    (∀ c, Tendsto (fun Y => qCoord (Ψ c Y)) (cocompact 𝔼) (𝓝 0)) ∧
    ∃ Ψp Ψm : Fin 4 → 𝔼₂ → ℍ𝔸, ∀ c, QInnerLimit D (Ψ c) (Ψp c) ∧ QOuterLimit D (Ψ c) (Ψm c) ∧
      ∀ ξ ∈ D.boundary, Ψp c ξ - Ψm c ξ = G c ξ

variable {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hν hν1

/-- **`C[G]` solves the matrix jump problem** [ABBDeSS12d, p. 8] for `ν`-Hölder `G`. -/
theorem isQJumpSolution_qCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) :
    IsQJumpSolution D G (qCauchyCol D G) := by
  have hc : ∀ c, QCont D (G c) := fun c => (hG c).qCont hν
  refine ⟨fun c => QC1.qCauchyCol hc c, fun Y hY => isQMonogenicAt_qCauchyCol hc hY,
    fun c => tendsto_qCauchyCol_cocompact hc c,
    fun c ξ => (2 : ℝ)⁻¹ • (qHilbertCol D G c ξ + G c ξ),
    fun c ξ => (2 : ℝ)⁻¹ • (qHilbertCol D G c ξ - G c ξ),
    fun c => ⟨fun ξ hξ => tendsto_qCauchyCol_domainInner hν hν1 hG c hξ,
      fun ξ hξ => tendsto_qCauchyCol_domainOuter hν hν1 hG c hξ, fun ξ _ => by module⟩⟩

/-- **The matrix jump problem has at most one solution** [ABBDeSS12d, p. 8]: every solution is
`C[G]`. -/
theorem IsQJumpSolution.eq_qCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c))
    {Ψ : Fin 4 → 𝔼 → ℍ𝔸} (h : IsQJumpSolution D G Ψ) {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (a : Fin 4) : Ψ a Y = qCauchyCol D G a Y := by
  obtain ⟨h1, hm, hl, Ψp, Ψm, hlim⟩ := h
  obtain ⟨h1', hm', hl', Cp, Cm, hlim'⟩ := isQJumpSolution_qCauchyCol hν hν1 hG
  have hO := (isClosed_domainBoundary D).isOpen_compl
  have hd : ∀ c x, x ∉ domainBoundary D → DifferentiableAt ℝ (fun y => qCoord (Ψ c y)) x :=
    fun c x hx => (h1 c).differentiableAt hO hx
  have hd' : ∀ c x, x ∉ domainBoundary D →
      DifferentiableAt ℝ (fun y => qCoord (qCauchyCol D G c y)) x :=
    fun c x hx => (h1' c).differentiableAt hO hx
  have h0 := qCol_eq_zero_of_jump (D := D) (Φ := fun c y => Ψ c y - qCauchyCol D G c y)
    (fun c => ((h1 c).sub (h1' c)).mono domainInner_subset_compl)
    (fun c => ((h1 c).sub (h1' c)).mono domainOuter_subset_compl)
    (fun x hx => IsQMonogenicAt.sub (fun c => hd c x (domainInner_subset_compl hx))
      (fun c => hd' c x (domainInner_subset_compl hx)) (hm x (domainInner_subset_compl hx))
      (hm' x (domainInner_subset_compl hx)))
    (fun x hx => IsQMonogenicAt.sub (fun c => hd c x (domainOuter_subset_compl hx))
      (fun c => hd' c x (domainOuter_subset_compl hx)) (hm x (domainOuter_subset_compl hx))
      (hm' x (domainOuter_subset_compl hx)))
    (fun c => by simpa only [qCoord_sub, sub_zero] using (hl c).sub (hl' c))
    (φ := fun c ξ => Ψp c ξ - Cp c ξ) (fun c => (hlim c).1.sub (hlim' c).1)
    (fun c => ((hlim c).2.1.sub (hlim' c).2.1).congr fun ξ hξ => by
      have e1 := (hlim c).2.2 ξ hξ
      have e2 := (hlim' c).2.2 ξ hξ
      rw [← sub_eq_zero, ← neg_eq_zero, ← sub_eq_zero.2 (e1.trans e2.symm)]
      abel) hY a
  exact sub_eq_zero.1 h0

end MatrixJump

/-! ## Dirichlet problems for the circulant matrices -/

section MatrixDirichlet

variable {D : SmoothDomain (4 * n + 4)}

/-- **A solution of the Dirichlet problem (7)** [ABBDeSS12d, Theorem 8]: a circulant matrix `F`,
`C¹` and Q-Hermitean monogenic in `Ω`, with boundary values `G` on `Γ`. -/
def IsQDirichletSolution (D : SmoothDomain (4 * n + 4)) (G : Fin 4 → 𝔼₂ → ℍ𝔸)
    (F : Fin 4 → 𝔼 → ℍ𝔸) : Prop :=
  (∀ c, QC1 (F c) (domainInner D)) ∧ (∀ Y ∈ domainInner D, IsQMonogenicAt F Y) ∧
    ∀ c, QInnerLimit D (F c) (G c)

/-- **A solution of the right Dirichlet problem (7)**: `F𝒟ᵀ = O` in `Ω`, `F = G` on `Γ`. -/
def IsQRightDirichletSolution (D : SmoothDomain (4 * n + 4)) (G : Fin 4 → 𝔼₂ → ℍ𝔸)
    (F : Fin 4 → 𝔼 → ℍ𝔸) : Prop :=
  (∀ c, QC1 (F c) (domainInner D)) ∧ (∀ Y ∈ domainInner D, IsQRightMonogenicAt F Y) ∧
    ∀ c, QInnerLimit D (F c) (G c)

variable {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hν hν1

/-- **The Cauchy formula for Dirichlet solutions** [ABBDeSS12d, proof of Theorem 8]: a solution
`F` of the Dirichlet problem with `ν`-Hölder data `G` is `C[G]` in `Ω`, and `H[G] = G` on `Γ`. -/
theorem IsQDirichletSolution.eq_qCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c))
    {F : Fin 4 → 𝔼 → ℍ𝔸} (h : IsQDirichletSolution D G F) :
    (∀ Y ∈ domainInner D, ∀ a, F a Y = qCauchyCol D G a Y) ∧
      ∀ a, ∀ ξ ∈ D.boundary, qHilbertCol D G a ξ = G a ξ := by
  classical
  obtain ⟨hF1, hFm, hFl⟩ := h
  have hc : ∀ c, QCont D (G c) := fun c => (hG c).qCont hν
  set C := qCauchyCol D G
  have hC1 := fun c => QC1.qCauchyCol hc c
  set Φ : Fin 4 → 𝔼 → ℍ𝔸 := fun c Y => if Y ∈ domainInner D then C c Y - F c Y else C c Y
  have hΦi : ∀ c, ∀ Y ∈ domainInner D, Φ c Y = C c Y - F c Y := fun c Y hY => by
    simp only [Φ, hY, ↓reduceIte]
  have hΦo : ∀ c, ∀ Y ∈ domainOuter D, Φ c Y = C c Y := fun c Y hY => by
    simp only [Φ, notMem_domainInner_of_mem_domainOuter hY, ↓reduceIte]
  have hO := isOpen_domainInner D
  have hO' := isOpen_domainOuter D
  have hCi : ∀ c, QInnerLimit D (C c) (fun ξ => (2 : ℝ)⁻¹ • (qHilbertCol D G c ξ + G c ξ)) :=
    fun c _ hξ => tendsto_qCauchyCol_domainInner hν hν1 hG c hξ
  have hCo : ∀ c, QOuterLimit D (C c) (fun ξ => (2 : ℝ)⁻¹ • (qHilbertCol D G c ξ - G c ξ)) :=
    fun c _ hξ => tendsto_qCauchyCol_domainOuter hν hν1 hG c hξ
  have h0 : ∀ Y ∉ domainBoundary D, ∀ c, Φ c Y = 0 := fun Y hY c => by
    refine qCol_eq_zero_of_jump (fun c => (((hC1 c).mono domainInner_subset_compl).sub
      (hF1 c)).congr (hΦi c)) (fun c => ((hC1 c).mono domainOuter_subset_compl).congr (hΦo c))
      (fun x hx => ?_) (fun x hx => ?_) (fun c => ?_)
      (φ := fun c ξ => (2 : ℝ)⁻¹ • (qHilbertCol D G c ξ + G c ξ) - G c ξ)
      (fun c => ((hCi c).sub (hFl c)).congr_fun fun Y hY => (hΦi c Y hY).symm)
      (fun c => ((hCo c).congr_fun fun Y hY => (hΦo c Y hY).symm).congr fun ξ _ => by module) hY c
    · refine (IsQMonogenicAt.sub (fun c => (hC1 c).differentiableAt
        (isClosed_domainBoundary D).isOpen_compl (domainInner_subset_compl hx))
        (fun c => (hF1 c).differentiableAt hO hx)
        (isQMonogenicAt_qCauchyCol hc (domainInner_subset_compl hx)) (hFm x hx)).congr_nhds
        fun c => ?_
      exact Filter.eventuallyEq_of_mem (hO.mem_nhds hx) fun Y hY => (hΦi c Y hY).symm
    · exact (isQMonogenicAt_qCauchyCol hc (domainOuter_subset_compl hx)).congr_nhds fun c =>
        Filter.eventuallyEq_of_mem (hO'.mem_nhds hx) fun Y hY => (hΦo c Y hY).symm
    · refine (tendsto_qCauchyCol_cocompact hc c).congr' ?_
      filter_upwards [mem_of_superset (isCompact_closure_domainInner D).compl_mem_cocompact
        (compl_subset_compl.2 subset_closure)] with Y hY
      have hY' : Y ∉ domainInner D := hY
      exact congrArg qCoord (show C c Y = Φ c Y by simp only [Φ, hY', ↓reduceIte])
  have hFC : ∀ Y ∈ domainInner D, ∀ a, F a Y = C a Y := fun Y hY a => by
    have := h0 Y (domainInner_subset_compl hY) a
    rw [hΦi a Y hY, sub_eq_zero] at this
    exact this.symm
  refine ⟨hFC, fun a ξ hξ => ?_⟩
  have h1 := ((hFl a).congr_fun fun Y hY => hFC Y hY a).unique (hCi a) hξ
  have h2 : (2 : ℝ) • G a ξ = qHilbertCol D G a ξ + G a ξ := by
    calc (2 : ℝ) • G a ξ = (2 : ℝ) • ((2 : ℝ)⁻¹ • (qHilbertCol D G a ξ + G a ξ)) := by
          rw [← h1]
      _ = qHilbertCol D G a ξ + G a ξ := by rw [smul_smul]; norm_num
  rw [two_smul] at h2
  exact (add_right_cancel h2).symm

/-- **[ABBDeSS12d, Theorem 8]**, left: the Dirichlet problem (7) `𝒟ᵀF = O` in `Ω`, `F = G` on
`Γ`, `G ∈ C^{0,ν}(Γ)`, has a solution iff `H[G] = G`. -/
theorem dirichlet_iff_qHilbertCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c)) :
    (∃ F, IsQDirichletSolution D G F) ↔ ∀ a, ∀ ξ ∈ D.boundary, qHilbertCol D G a ξ = G a ξ := by
  refine ⟨fun ⟨F, hF⟩ => (hF.eq_qCauchyCol hν hν1 hG).2, fun h => ⟨qCauchyCol D G, fun c =>
    (QC1.qCauchyCol (fun c => (hG c).qCont hν) c).mono domainInner_subset_compl,
    fun Y hY => isQMonogenicAt_qCauchyCol (fun c => (hG c).qCont hν)
      (domainInner_subset_compl hY), fun c ξ hξ => ?_⟩⟩
  have := tendsto_qCauchyCol_domainInner hν hν1 hG c hξ
  rwa [h c ξ hξ, ← two_smul ℝ (G c ξ), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this

omit hν hν1 in
private theorem differentiableAt_of_qc1 {F : Fin 4 → 𝔼 → ℍ𝔸} (hF : ∀ c, QC1 (F c) (domainInner D))
    {Y : 𝔼} (hY : Y ∈ domainInner D) (c : Fin 4) :
    DifferentiableAt ℝ (fun y => qCoord (F c y)) Y :=
  (hF c).differentiableAt (isOpen_domainInner D) hY

omit hν hν1 in
/-- A right Dirichlet solution for `G` is, through `†`, a left one for `G†`. -/
private theorem isQRightDirichletSolution_iff {G : Fin 4 → 𝔼₂ → ℍ𝔸} {F : Fin 4 → 𝔼 → ℍ𝔸} :
    IsQRightDirichletSolution D G F ↔
      IsQDirichletSolution D (fun c ζ => qDagger (G c ζ)) (fun c y => qDagger (F c y)) := by
  constructor
  · rintro ⟨h1, hm, hl⟩
    exact ⟨fun c => (h1 c).map qDagger, fun Y hY =>
      (isQRightMonogenicAt_iff (differentiableAt_of_qc1 h1 hY)).1 (hm Y hY),
      fun c => (hl c).map qDagger⟩
  · rintro ⟨h1, hm, hl⟩
    have h1' : ∀ c, QC1 (F c) (domainInner D) := fun c => by
      have := (h1 c).map qDagger
      simpa only [qDagger_qDagger] using this
    refine ⟨h1', fun Y hY => (isQRightMonogenicAt_iff (differentiableAt_of_qc1 h1' hY)).2
      (hm Y hY), fun c => ?_⟩
    have := (hl c).map qDagger
    simpa only [qDagger_qDagger] using this

/-- **[ABBDeSS12d, Theorem 8]**, right: the Dirichlet problem (7) `F𝒟ᵀ = O` in `Ω`, `F = G` on
`Γ`, has a solution iff `[G]H = G`. -/
theorem rightDirichlet_iff_qRightHilbertCol {G : Fin 4 → 𝔼₂ → ℍ𝔸}
    (hG : ∀ c, QHolder D ν (G c)) :
    (∃ F, IsQRightDirichletSolution D G F) ↔
      ∀ a, ∀ ξ ∈ D.boundary, qRightHilbertCol D G a ξ = G a ξ := by
  have h := dirichlet_iff_qHilbertCol hν hν1 (G := fun c ζ => qDagger (G c ζ))
    fun c => (hG c).qDagger
  constructor
  · rintro ⟨F, hF⟩ a ξ hξ
    rw [qRightHilbertCol, h.1 ⟨_, isQRightDirichletSolution_iff.1 hF⟩ a ξ hξ, qDagger_qDagger]
  · intro hH
    obtain ⟨F, hF⟩ := h.2 fun a ξ hξ => by
      rw [← hH a ξ hξ, qRightHilbertCol, qDagger_qDagger]
    refine ⟨fun c y => qDagger (F c y), isQRightDirichletSolution_iff.2 ?_⟩
    simpa only [qDagger_qDagger] using hF

end MatrixDirichlet

/-! ## The q-Hermitean jump problem -/

section QJump

variable {D : SmoothDomain (4 * n + 4)}

/-- **A solution of the jump problem (5)** [ABBDeSS12d, Theorem 6]: a function `ψ`, `C¹` and
q-Hermitean monogenic in `ℝ^{4n} ∖ Γ`, vanishing at infinity, with limits `ψ^±` on `Γ` from
`Ω^±` and `ψ⁺ − ψ⁻ = g` on `Γ`. -/
def IsQHJumpSolution (D : SmoothDomain (4 * n + 4)) (g : 𝔼₂ → ℍ𝔸) (ψ : 𝔼 → ℍ𝔸) : Prop :=
  QC1 ψ (domainBoundary D)ᶜ ∧ (∀ Y ∉ domainBoundary D, IsQHMonogenicAt ψ Y) ∧
    Tendsto (fun Y => qCoord (ψ Y)) (cocompact 𝔼) (𝓝 0) ∧
    ∃ ψp ψm : 𝔼₂ → ℍ𝔸, QInnerLimit D ψ ψp ∧ QOuterLimit D ψ ψm ∧
      ∀ ξ ∈ D.boundary, ψp ξ - ψm ξ = g ξ

/-- **A solution of the right jump problem (6)** [ABBDeSS12d, Theorem 7]. -/
def IsQHRightJumpSolution (D : SmoothDomain (4 * n + 4)) (g : 𝔼₂ → ℍ𝔸) (ψ : 𝔼 → ℍ𝔸) : Prop :=
  QC1 ψ (domainBoundary D)ᶜ ∧ (∀ Y ∉ domainBoundary D, IsQHRightMonogenicAt ψ Y) ∧
    Tendsto (fun Y => qCoord (ψ Y)) (cocompact 𝔼) (𝓝 0) ∧
    ∃ ψp ψm : 𝔼₂ → ℍ𝔸, QInnerLimit D ψ ψp ∧ QOuterLimit D ψ ψm ∧
      ∀ ξ ∈ D.boundary, ψp ξ - ψm ξ = g ξ

private theorem qTwistDirac_add (P : 𝕄at) {F G : 𝔼 → ℍ𝔸} {x : 𝔼}
    (hF : DifferentiableAt ℝ (fun y => qCoord (F y)) x)
    (hG : DifferentiableAt ℝ (fun y => qCoord (G y)) x) :
    qTwistDirac P (fun y => F y + G y) x = qTwistDirac P F x + qTwistDirac P G x := by
  refine qext fun w => ?_
  simp only [qPart_qTwistDirac, map_add]
  exact twistDirac_add_apply P (differentiableAt_qPart hF w) (differentiableAt_qPart hG w)

private theorem qDiracX_eq_of_eqOn {r : Fin 4} {F G : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hU : IsOpen U)
    (h : ∀ y ∈ U, F y = G y) {x : 𝔼} (hx : x ∈ U) : qDiracX r F x = qDiracX r G x :=
  qDiracX_congr r (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)

private theorem isOpen_compl_boundary : IsOpen (domainBoundary D)ᶜ :=
  (isClosed_domainBoundary D).isOpen_compl

variable {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hν hν1

/-- [ABBDeSS12d, proof of Theorem 6, (ii) → (iii)]: if the `C_{r,r} g` coincide off `Γ`, then
`C₁₃ g + C₃₁ g` is `∂_{X₁}`-monogenic off `Γ` (Lemma 1), vanishes at infinity and has no jump
(Lemma 3), so `C₁₃ g = −C₃₁ g`. -/
theorem qTwistCauchy_one_three_eq {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    (h13 : ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y = qTwistCauchy D (𝐌 3) (𝐌 3) g Y) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y := by
  have hc := hg.qCont hν
  have hO := isOpen_compl_boundary (D := D)
  have hC := fun r s => QC1.qTwistCauchy' (D := D) (𝐌 r) (𝐌 s) hc
  have hD : ∀ x ∉ domainBoundary D, qTwistDirac (𝐌 1)
      (fun y => qTwistCauchy D (𝐌 1) (𝐌 3) g y + qTwistCauchy D (𝐌 3) (𝐌 1) g y) x = 0 :=
    fun x hx => by
      rw [qTwistDirac_add _ (differentiableAt_qCoord_qTwistCauchy _ _ hc hx)
        (differentiableAt_qCoord_qTwistCauchy _ _ hc hx), ← qDiracX_eq_qTwistDirac,
        ← qDiracX_eq_qTwistDirac, qDiracX_qTwistCauchy_self 1 3 hc hx, zero_add]
      have h := qDiracX_qTwistCauchy_add 1 3 1 hc hx
      rw [qDiracX_eq_of_eqOn hO h13 hx, qDiracX_qTwistCauchy_self 3 3 hc hx, add_zero] at h
      exact h
  have hl : ∀ ξ ∈ D.boundary, (2 : ℝ)⁻¹ • (qTwistHilbert D (𝐌 1) (𝐌 3) g ξ +
      qTwistHilbert D (𝐌 3) (𝐌 1) g ξ) + (if (1 : Fin 4) = 3 then g ξ else 0) =
      (2 : ℝ)⁻¹ • (qTwistHilbert D (𝐌 1) (𝐌 3) g ξ + qTwistHilbert D (𝐌 3) (𝐌 1) g ξ) -
        (if (1 : Fin 4) = 3 then g ξ else 0) := fun ξ _ => by simp
  have hdec := (tendsto_qTwistCauchy_cocompact 1 3 hc).add (tendsto_qTwistCauchy_cocompact 3 1 hc)
  have h0 := qEq_zero_of_jump (quatSpin_spec 1) (((hC 1 3).add (hC 3 1)).mono
    domainInner_subset_compl) (((hC 1 3).add (hC 3 1)).mono domainOuter_subset_compl)
    (fun x hx => hD x (domainInner_subset_compl hx))
    (fun x hx => hD x (domainOuter_subset_compl hx))
    (by simpa only [qCoord_add, add_zero] using hdec)
    (fun _ hξ => tendsto_qTwistCauchy_add_domainInner hν hν1 1 3 hg hξ)
    (QOuterLimit.congr (fun _ hξ => tendsto_qTwistCauchy_add_domainOuter hν hν1 1 3 hg hξ)
      fun ξ hξ => (hl ξ hξ).symm) hY
  exact eq_neg_of_add_eq_zero_left h0

/-- [ABBDeSS12d, Theorem 6, (i) → (iii)]: a solution of the jump problem (5) is `C_{r,r} g` for
every `r`. -/
private theorem IsQHJumpSolution.eq_qTwistCauchy {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ψ : 𝔼 → ℍ𝔸}
    (h : IsQHJumpSolution D g ψ) (r : Fin 4) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    ψ Y = qTwistCauchy D (𝐌 r) (𝐌 r) g Y := by
  obtain ⟨h1, hm, hl, ψp, ψm, hpi, hpo, hj⟩ := h
  exact eq_qTwistCauchy_of_jump hν hν1 r hg (h1.mono domainInner_subset_compl)
    (h1.mono domainOuter_subset_compl)
    (fun x hx => isQHMonogenicAt_iff.1 (hm x (domainInner_subset_compl hx)) r)
    (fun x hx => isQHMonogenicAt_iff.1 (hm x (domainOuter_subset_compl hx)) r) hl hpi hpo hj hY

/-- [ABBDeSS12d, Theorem 6, (iii) → (i)]: if the `C_{r,r} g` coincide off `Γ`, `C₀₀ g` solves
the jump problem (5). -/
private theorem isQHJumpSolution_of_eq {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    (h : ∀ r, ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 r) (𝐌 r) g Y) :
    IsQHJumpSolution D g (qTwistCauchy D (𝐌 0) (𝐌 0) g) := by
  have hc := hg.qCont hν
  refine ⟨QC1.qTwistCauchy' _ _ hc, fun Y hY => isQHMonogenicAt_iff.2 fun r => ?_,
    tendsto_qTwistCauchy_cocompact 0 0 hc, _, _, qInnerLimit_qTwistCauchy_self hν hν1 0 hg,
    qOuterLimit_qTwistCauchy_self hν hν1 0 hg, fun ξ _ => by module⟩
  rw [qDiracX_eq_of_eqOn isOpen_compl_boundary (h r) hY, qDiracX_qTwistCauchy_self r r hc hY]

/-- **[ABBDeSS12d, Theorem 6]**, `g ∈ C^{0,ν}(Γ)`: the jump problem (5) is solvable in terms of
q-Hermitean monogenic functions iff `g` satisfies (3) off `Γ`, iff `C₀₀ g = C₁₁ g = C₂₂ g = C₃₃ g`
off `Γ`. -/
theorem qJump_tfae {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    ((∃ ψ, IsQHJumpSolution D g ψ) ↔ ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) ∧
    ((∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) ↔
      ∀ Y ∉ domainBoundary D,
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 1) (𝐌 1) g Y ∧
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 3) (𝐌 3) g Y) := by
  -- (iii) → (ii)
  have h32 : (∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 1) (𝐌 1) g Y ∧
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 3) (𝐌 3) g Y) →
      ∀ Y ∉ domainBoundary D,
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
        qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
        (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
          qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y := fun h Y hY =>
    ⟨(h Y hY).2.1, qTwistCauchy_one_three_eq hν hν1 hg (fun Z hZ =>
      (h Z hZ).1.symm.trans (h Z hZ).2.2) hY, by rw [two_smul, ← (h Y hY).1, ← (h Y hY).2.2]⟩
  -- (ii) → (iii)
  have h23 : (∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) →
      ∀ Y ∉ domainBoundary D,
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 1) (𝐌 1) g Y ∧
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
        qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 3) (𝐌 3) g Y := fun h => by
    obtain ⟨h1, h3⟩ := qTwistCauchy_eq_of_diag hν hν1 hg (fun Y hY => (h Y hY).2.1)
      (fun Y hY => (h Y hY).2.2)
    exact fun Y hY => ⟨h1 Y hY, (h Y hY).1, h3 Y hY⟩
  refine ⟨⟨fun ⟨ψ, hψ⟩ => h32 fun Y hY => ?_, fun h => ⟨_, isQHJumpSolution_of_eq hν hν1 hg
    fun r Y hY => ?_⟩⟩, h23, h32⟩
  · exact ⟨(hψ.eq_qTwistCauchy hν hν1 hg 0 hY).symm.trans (hψ.eq_qTwistCauchy hν hν1 hg 1 hY),
      (hψ.eq_qTwistCauchy hν hν1 hg 0 hY).symm.trans (hψ.eq_qTwistCauchy hν hν1 hg 2 hY),
      (hψ.eq_qTwistCauchy hν hν1 hg 0 hY).symm.trans (hψ.eq_qTwistCauchy hν hν1 hg 3 hY)⟩
  · have h' := h23 h Y hY
    fin_cases r
    · rfl
    · exact h'.1
    · exact h'.2.1
    · exact h'.2.2

omit hν hν1 in
/-- A right jump solution for `g` is, through `†`, a left one for `g†`. -/
private theorem isQHRightJumpSolution_iff {g : 𝔼₂ → ℍ𝔸} {ψ : 𝔼 → ℍ𝔸} :
    IsQHRightJumpSolution D g ψ ↔
      IsQHJumpSolution D (fun ζ => qDagger (g ζ)) (fun y => qDagger (ψ y)) := by
  have hO := isOpen_compl_boundary (D := D)
  constructor
  · rintro ⟨h1, hm, hl, ψp, ψm, hpi, hpo, hj⟩
    have hl0 : Tendsto (fun Y => qCoord (ψ Y)) (cocompact 𝔼) (𝓝 (qCoord 0)) := by
      simpa only [qCoord_zero] using hl
    have hl' := tendsto_qCoord_map qDagger hl0
    rw [map_zero, qCoord_zero] at hl'
    exact ⟨h1.map qDagger, fun Y hY => (isQHRightMonogenicAt_iff (h1.differentiableAt hO hY)).1
      (hm Y hY), hl', _, _, hpi.map qDagger, hpo.map qDagger,
      fun ξ hξ => by rw [← map_sub, hj ξ hξ]⟩
  · rintro ⟨h1, hm, hl, ψp, ψm, hpi, hpo, hj⟩
    have h1' : QC1 ψ (domainBoundary D)ᶜ := by
      simpa only [qDagger_qDagger] using h1.map qDagger
    have hl0 : Tendsto (fun Y => qCoord (qDagger (ψ Y))) (cocompact 𝔼) (𝓝 (qCoord 0)) := by
      simpa only [qCoord_zero] using hl
    have hl' := tendsto_qCoord_map qDagger hl0
    simp only [map_zero, qCoord_zero, qDagger_qDagger] at hl'
    refine ⟨h1', fun Y hY => (isQHRightMonogenicAt_iff (h1'.differentiableAt hO hY)).2 (hm Y hY),
      hl', _, _,
      by simpa only [qDagger_qDagger] using hpi.map qDagger,
      by simpa only [qDagger_qDagger] using hpo.map qDagger, fun ξ hξ => ?_⟩
    rw [← map_sub, hj ξ hξ, qDagger_qDagger]

/-- **[ABBDeSS12d, Theorem 7]**, `g ∈ C^{0,ν}(Γ)`: the right jump problem (6) is solvable in terms
of right q-Hermitean monogenic functions iff `g C₀₀ = g C₂₂`, `g C₁₃ = −g C₃₁`,
`2 g C₀₀ = g C₁₁ + g C₃₃` off `Γ`, iff `g C₀₀ = g C₁₁ = g C₂₂ = g C₃₃` off `Γ`. -/
theorem qRightJump_tfae {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    ((∃ ψ, IsQHRightJumpSolution D g ψ) ↔ ∀ Y ∉ domainBoundary D,
      qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qRightTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qRightTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qRightTwistCauchy D (𝐌 1) (𝐌 1) g Y + qRightTwistCauchy D (𝐌 3) (𝐌 3) g Y) ∧
    ((∀ Y ∉ domainBoundary D,
      qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qRightTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qRightTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qRightTwistCauchy D (𝐌 1) (𝐌 1) g Y + qRightTwistCauchy D (𝐌 3) (𝐌 3) g Y) ↔
      ∀ Y ∉ domainBoundary D,
        qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 1) (𝐌 1) g Y ∧
        qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
        qRightTwistCauchy D (𝐌 0) (𝐌 0) g Y = qRightTwistCauchy D (𝐌 3) (𝐌 3) g Y) := by
  have h := qJump_tfae hν hν1 (g := fun ζ => qDagger (g ζ)) hg.qDagger
  have e : ∀ {a b : ℍ𝔸}, qDagger a = qDagger b ↔ a = b := qDagger_injective.eq_iff
  simp only [qRightTwistCauchy, e, ← map_neg, ← map_smul, ← map_add]
  refine ⟨⟨fun ⟨ψ, hψ⟩ => h.1.1 ⟨_, isQHRightJumpSolution_iff.1 hψ⟩, fun h' => ?_⟩, h.2⟩
  obtain ⟨ψ, hψ⟩ := h.1.2 h'
  exact ⟨fun y => qDagger (ψ y), isQHRightJumpSolution_iff.2 (by
    simpa only [qDagger_qDagger] using hψ)⟩

end QJump

/-! ## The q-Hermitean Dirichlet problem -/

section QDirichlet

variable {D : SmoothDomain (4 * n + 4)}

/-- **A solution of the Dirichlet problem (8)** [ABBDeSS12d, Theorem 9]: `f`, `C¹` and
q-Hermitean monogenic in `Ω`, with boundary values `g` on `Γ`. -/
def IsQHDirichletSolution (D : SmoothDomain (4 * n + 4)) (g : 𝔼₂ → ℍ𝔸) (f : 𝔼 → ℍ𝔸) : Prop :=
  QC1 f (domainInner D) ∧ (∀ Y ∈ domainInner D, IsQHMonogenicAt f Y) ∧ QInnerLimit D f g

/-- **A solution of the right Dirichlet problem (10)** [ABBDeSS12d, Theorem 10]. -/
def IsQHRightDirichletSolution (D : SmoothDomain (4 * n + 4)) (g : 𝔼₂ → ℍ𝔸) (f : 𝔼 → ℍ𝔸) :
    Prop :=
  QC1 f (domainInner D) ∧ (∀ Y ∈ domainInner D, IsQHRightMonogenicAt f Y) ∧ QInnerLimit D f g

/-- A harmonic function on both sides of `Γ` with zero limits from both sides, vanishing at
infinity, vanishes off `Γ`. -/
private theorem qEq_zero_of_harmonic {F : 𝔼 → ℍ𝔸} (hi : QHarmonicOn F (domainInner D))
    (ho : QHarmonicOn F (domainOuter D)) (hli : QInnerLimit D F 0) (hlo : QOuterLimit D F 0)
    (hl : Tendsto (fun y => qCoord (F y)) (cocompact 𝔼) (𝓝 0)) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) : F Y = 0 := by
  rcases mem_domainInner_or_mem_domainOuter hY with h | h
  · exact qEq_zero_of_harmonic_inner hi hli h
  · exact qEq_zero_of_harmonic_outer ho hlo hl h

/-- A q-Hermitean monogenic function is harmonic. -/
private theorem qHarmonicOn_of_isQHMonogenicAt {f : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hf : QC1 f Ω)
    (hm : ∀ x ∈ Ω, IsQHMonogenicAt f x) : QHarmonicOn f Ω :=
  qHarmonicOn_of_qTwistDirac (quatSpin_spec 0) hΩ hf fun x hx => isQHMonogenicAt_iff.1 (hm x hx) 0

private theorem qInnerLimit_const_zero : QInnerLimit D (fun _ => (0 : ℍ𝔸)) 0 := fun _ _ => by
  simp only [Pi.zero_apply]
  exact tendsto_const_nhds

variable {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hν hν1

omit hν1 in
private theorem harm_inner (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    QHarmonicOn (qTwistCauchy D (𝐌 r) (𝐌 s) g) (domainInner D) :=
  qHarmonicOn_qTwistCauchy r s (hg.qCont hν) (isOpen_domainInner D) domainInner_subset_compl

omit hν1 in
private theorem harm_outer (r s : Fin 4) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    QHarmonicOn (qTwistCauchy D (𝐌 r) (𝐌 s) g) (domainOuter D) :=
  qHarmonicOn_qTwistCauchy r s (hg.qCont hν) (isOpen_domainOuter D) domainOuter_subset_compl

/-- [ABBDeSS12d, proof of Theorem 9, (iii) → (i)]: if `H_{r,r} g = g` for all `r`, the
`C_{r,r} g` coincide in `Ω` (harmonic, with the same boundary values) and vanish in `Ω⁻`. -/
theorem qTwistCauchy_eq_of_qTwistHilbert {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    (h : ∀ r, ∀ ξ ∈ D.boundary, qTwistHilbert D (𝐌 r) (𝐌 r) g ξ = g ξ) (r : Fin 4) :
    (∀ Y ∈ domainInner D,
      qTwistCauchy D (𝐌 r) (𝐌 r) g Y = qTwistCauchy D (𝐌 0) (𝐌 0) g Y) ∧
    ∀ Y ∈ domainOuter D, qTwistCauchy D (𝐌 r) (𝐌 r) g Y = 0 := by
  have hc := hg.qCont hν
  refine ⟨fun Y hY => sub_eq_zero.1 (qEq_zero_of_harmonic_inner ((harm_inner hν r r hg).sub
    (harm_inner hν 0 0 hg)) (((qInnerLimit_qTwistCauchy_self hν hν1 r hg).sub
      (qInnerLimit_qTwistCauchy_self hν hν1 0 hg)).congr fun ξ hξ => ?_) hY), fun Y hY =>
    qEq_zero_of_harmonic_outer (harm_outer hν r r hg)
      ((qOuterLimit_qTwistCauchy_self hν hν1 r hg).congr fun ξ hξ => ?_)
      (tendsto_qTwistCauchy_cocompact r r hc) hY⟩
  · simp [h r ξ hξ, h 0 ξ hξ]
  · simp [h r ξ hξ]

/-- **[ABBDeSS12d, Theorem 9]**, `g ∈ C^{0,ν}(Γ)`: the Dirichlet problem (8) has a solution iff
`H₀₀ g = H₂₂ g = g`, `H₁₃ g = −H₃₁ g`, `H₁₁ g + H₃₃ g = 2g` on `Γ`, iff
`H₀₀ g = H₁₁ g = H₂₂ g = H₃₃ g = g` on `Γ`. -/
theorem qDirichlet_tfae {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    ((∃ f, IsQHDirichletSolution D g f) ↔ ∀ ξ ∈ D.boundary,
      qTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 3) g ξ = -qTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qTwistHilbert D (𝐌 3) (𝐌 3) g ξ = (2 : ℝ) • g ξ) ∧
    ((∀ ξ ∈ D.boundary,
      qTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 3) g ξ = -qTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qTwistHilbert D (𝐌 3) (𝐌 3) g ξ = (2 : ℝ) • g ξ) ↔
      ∀ ξ ∈ D.boundary,
        qTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qTwistHilbert D (𝐌 1) (𝐌 1) g ξ = g ξ ∧
        qTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧ qTwistHilbert D (𝐌 3) (𝐌 3) g ξ = g ξ) := by
  have hc := hg.qCont hν
  have hO := isOpen_domainInner D
  -- (iii) → all `C_{r,r}` agree off `Γ`
  have hall : (∀ ξ ∈ D.boundary, qTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 1) g ξ = g ξ ∧ qTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
      qTwistHilbert D (𝐌 3) (𝐌 3) g ξ = g ξ) →
      (∀ r, ∀ ξ ∈ D.boundary, qTwistHilbert D (𝐌 r) (𝐌 r) g ξ = g ξ) := fun h r ξ hξ => by
    fin_cases r
    exacts [(h ξ hξ).1, (h ξ hξ).2.1, (h ξ hξ).2.2.1, (h ξ hξ).2.2.2]
  have heq : (∀ r, ∀ ξ ∈ D.boundary, qTwistHilbert D (𝐌 r) (𝐌 r) g ξ = g ξ) → ∀ r,
      ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 r) (𝐌 r) g Y := fun h r Y hY => by
    rcases mem_domainInner_or_mem_domainOuter hY with hY' | hY'
    · exact ((qTwistCauchy_eq_of_qTwistHilbert hν hν1 hg h r).1 Y hY').symm
    · rw [(qTwistCauchy_eq_of_qTwistHilbert hν hν1 hg h r).2 Y hY',
        (qTwistCauchy_eq_of_qTwistHilbert hν hν1 hg h 0).2 Y hY']
  -- (iii) → (i)
  have h31 : (∀ r, ∀ ξ ∈ D.boundary, qTwistHilbert D (𝐌 r) (𝐌 r) g ξ = g ξ) → ∃ f,
      IsQHDirichletSolution D g f :=
    fun h => ⟨qTwistCauchy D (𝐌 0) (𝐌 0) g,
        (QC1.qTwistCauchy' _ _ hc).mono domainInner_subset_compl,
      fun Y hY => isQHMonogenicAt_iff.2 fun r => by
        rw [← qDiracX_eq_of_eqOn hO (fun Y hY => (qTwistCauchy_eq_of_qTwistHilbert hν hν1 hg h
          r).1 Y hY) hY, qDiracX_qTwistCauchy_self r r hc (domainInner_subset_compl hY)],
      (qInnerLimit_qTwistCauchy_self hν hν1 0 hg).congr fun ξ hξ => by
        rw [h 0 ξ hξ, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]⟩
  -- (i) → (iii)
  have h13 : (∃ f, IsQHDirichletSolution D g f) → ∀ r, ∀ ξ ∈ D.boundary,
      qTwistHilbert D (𝐌 r) (𝐌 r) g ξ = g ξ :=
    fun ⟨f, h1, hm, hl⟩ r => (dirichlet_qTwistCauchy hν hν1 r hg h1
      (fun x hx => isQHMonogenicAt_iff.1 (hm x hx) r) hl).2.2
  -- (iii) → (ii)
  have h32 : (∀ r, ∀ ξ ∈ D.boundary, qTwistHilbert D (𝐌 r) (𝐌 r) g ξ = g ξ) → ∀ ξ ∈ D.boundary,
      qTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
          qTwistHilbert D (𝐌 1) (𝐌 3) g ξ = -qTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
          qTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qTwistHilbert D (𝐌 3) (𝐌 3) g ξ = (2 : ℝ) • g ξ :=
    fun h ξ hξ => by
      refine ⟨h 0 ξ hξ, h 2 ξ hξ, ?_, by rw [h 1 ξ hξ, h 3 ξ hξ, two_smul]⟩
      have e := heq h
      have h8 : ∀ Y ∈ domainInner D, qTwistCauchy D (𝐌 1) (𝐌 3) g Y +
          qTwistCauchy D (𝐌 3) (𝐌 1) g Y = 0 := fun Y hY =>
        add_eq_zero_iff_eq_neg.2 (qTwistCauchy_one_three_eq hν hν1 hg (fun Z hZ =>
          (e 1 Z hZ).symm.trans (e 3 Z hZ)) (domainInner_subset_compl hY))
      have hl := (QInnerLimit.congr_fun (fun _ hξ' => tendsto_qTwistCauchy_add_domainInner hν hν1 1
        3 hg hξ') h8).unique qInnerLimit_const_zero hξ
      simp only [show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte, add_zero, Pi.zero_apply] at hl
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero_iff_right (by norm_num)).1 hl)
  -- (ii) → (iii)
  have h23 : (∀ ξ ∈ D.boundary, qTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧
      qTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧ qTwistHilbert D (𝐌 1) (𝐌 3) g ξ =
      -qTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qTwistHilbert D (𝐌 3) (𝐌 3) g ξ = (2 : ℝ) • g ξ) → ∀ r,
          ∀ ξ ∈ D.boundary, qTwistHilbert D (𝐌 r) (𝐌 r) g ξ = g ξ := fun h => by
    have hb : ∀ r s, QHarmonicOn (qTwistCauchy D (𝐌 r) (𝐌 s) g) (domainInner D) :=
        fun r s => harm_inner hν r s hg
    have hb' : ∀ r s, QHarmonicOn (qTwistCauchy D (𝐌 r) (𝐌 s) g) (domainOuter D) :=
        fun r s => harm_outer hν r s hg
    have hdec := fun r s => tendsto_qTwistCauchy_cocompact (D := D) r s hc
    have h7 : ∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 2) (𝐌 2) g Y := fun Y hY => sub_eq_zero.1
      (qEq_zero_of_harmonic ((hb 0 0).sub (hb 2 2)) ((hb' 0 0).sub (hb' 2 2))
        (((qInnerLimit_qTwistCauchy_self hν hν1 0 hg).sub
          (qInnerLimit_qTwistCauchy_self hν hν1 2 hg)).congr fun ξ hξ => by
            simp [(h ξ hξ).1, (h ξ hξ).2.1])
        (((qOuterLimit_qTwistCauchy_self hν hν1 0 hg).sub
          (qOuterLimit_qTwistCauchy_self hν hν1 2 hg)).congr fun ξ hξ => by
            simp [(h ξ hξ).1, (h ξ hξ).2.1])
        (by simpa only [qCoord_sub, sub_zero] using (hdec 0 0).sub (hdec 2 2)) hY)
    have h8 : ∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 1) (𝐌 3) g Y =
        -qTwistCauchy D (𝐌 3) (𝐌 1) g Y := fun Y hY => eq_neg_of_add_eq_zero_left
      (qEq_zero_of_harmonic ((hb 1 3).add (hb 3 1)) ((hb' 1 3).add (hb' 3 1))
        (QInnerLimit.congr (fun _ hξ => tendsto_qTwistCauchy_add_domainInner hν hν1 1 3 hg hξ)
          fun ξ hξ => by simp [(h ξ hξ).2.2.1])
        (QOuterLimit.congr (fun _ hξ => tendsto_qTwistCauchy_add_domainOuter hν hν1 1 3 hg hξ)
          fun ξ hξ => by simp [(h ξ hξ).2.2.1])
        (by simpa only [qCoord_add, add_zero] using (hdec 1 3).add (hdec 3 1)) hY)
    have h9 : ∀ Y ∉ domainBoundary D, (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y := fun Y hY => by
      have := qEq_zero_of_harmonic (((hb 0 0).add (hb 0 0)).sub ((hb 1 1).add (hb 3 3)))
        (((hb' 0 0).add (hb' 0 0)).sub ((hb' 1 1).add (hb' 3 3)))
        ((((qInnerLimit_qTwistCauchy_self hν hν1 0 hg).add
          (qInnerLimit_qTwistCauchy_self hν hν1 0 hg)).sub
          ((qInnerLimit_qTwistCauchy_self hν hν1 1 hg).add
            (qInnerLimit_qTwistCauchy_self hν hν1 3 hg))).congr fun ξ hξ => by
              rw [Pi.zero_apply, (h ξ hξ).1, show qTwistHilbert D (𝐌 3) (𝐌 3) g ξ =
                  (2 : ℝ) • g ξ - qTwistHilbert D (𝐌 1) (𝐌 1) g ξ from
                eq_sub_of_add_eq' (h ξ hξ).2.2.2]
              module)
        ((((qOuterLimit_qTwistCauchy_self hν hν1 0 hg).add
          (qOuterLimit_qTwistCauchy_self hν hν1 0 hg)).sub
          ((qOuterLimit_qTwistCauchy_self hν hν1 1 hg).add
            (qOuterLimit_qTwistCauchy_self hν hν1 3 hg))).congr fun ξ hξ => by
              rw [Pi.zero_apply, (h ξ hξ).1, show qTwistHilbert D (𝐌 3) (𝐌 3) g ξ =
                  (2 : ℝ) • g ξ - qTwistHilbert D (𝐌 1) (𝐌 1) g ξ from
                eq_sub_of_add_eq' (h ξ hξ).2.2.2]
              module)
        (by simpa only [qCoord_add, qCoord_sub, add_zero, sub_zero] using
          ((hdec 0 0).add (hdec 0 0)).sub ((hdec 1 1).add (hdec 3 3))) hY
      rw [two_smul]
      exact sub_eq_zero.1 this
    have hall' := ((qJump_tfae hν hν1 hg).2.1 fun Y hY => ⟨h7 Y hY, h8 Y hY, h9 Y hY⟩)
    intro r ξ hξ
    have e : ∀ Y ∈ domainInner D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 r) (𝐌 r) g Y := fun Y hY => by
      have := hall' Y (domainInner_subset_compl hY)
      fin_cases r
      exacts [rfl, this.1, this.2.1, this.2.2]
    have h1 := ((qInnerLimit_qTwistCauchy_self hν hν1 0 hg).congr_fun e).unique
      (qInnerLimit_qTwistCauchy_self hν hν1 r hg) hξ
    rw [(h ξ hξ).1] at h1
    have h2 := congrArg (fun z => (2 : ℝ) • z) h1
    simp only [smul_smul, mul_inv_cancel₀ (two_ne_zero' ℝ), one_smul] at h2
    exact (add_left_cancel h2).symm
  exact ⟨⟨fun hf => h32 (h13 hf), fun h => h31 (h23 h)⟩, ⟨fun h ξ hξ => ⟨(h ξ hξ).1,
    h23 h 1 ξ hξ, (h ξ hξ).2.1, h23 h 3 ξ hξ⟩, fun h => h32 (hall h)⟩⟩

end QDirichlet

/-! ## The right q-Hermitean Dirichlet problem and two-sided monogenicity -/

section TwoSided

variable {D : SmoothDomain (4 * n + 4)}

/-- A right Dirichlet solution for `g` is, through `†`, a left one for `g†`. -/
private theorem isQHRightDirichletSolution_iff {g : 𝔼₂ → ℍ𝔸} {f : 𝔼 → ℍ𝔸} :
    IsQHRightDirichletSolution D g f ↔
      IsQHDirichletSolution D (fun ζ => qDagger (g ζ)) (fun y => qDagger (f y)) := by
  have hO := isOpen_domainInner D
  constructor
  · rintro ⟨h1, hm, hl⟩
    exact ⟨h1.map qDagger, fun Y hY => (isQHRightMonogenicAt_iff (h1.differentiableAt hO hY)).1
      (hm Y hY), hl.map qDagger⟩
  · rintro ⟨h1, hm, hl⟩
    have h1' : QC1 f (domainInner D) := by simpa only [qDagger_qDagger] using h1.map qDagger
    exact ⟨h1', fun Y hY => (isQHRightMonogenicAt_iff (h1'.differentiableAt hO hY)).2 (hm Y hY),
      by simpa only [qDagger_qDagger] using hl.map qDagger⟩

private theorem qDagger_eq_iff {a b : ℍ𝔸} : qDagger a = qDagger b ↔ a = b :=
  qDagger_injective.eq_iff

private theorem qDagger_eq_iff' {a b : ℍ𝔸} : qDagger a = b ↔ a = qDagger b :=
  ⟨fun h => h ▸ (qDagger_qDagger a).symm, fun h => h ▸ qDagger_qDagger b⟩

/-- The right q-Hermitean Dirichlet problem is solvable iff the left one is for `g†`. -/
private theorem exists_right_iff {g : 𝔼₂ → ℍ𝔸} :
    (∃ f, IsQHRightDirichletSolution D g f) ↔
      ∃ f, IsQHDirichletSolution D (fun ζ => qDagger (g ζ)) f := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, isQHRightDirichletSolution_iff.1 hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨fun y => qDagger (f y), isQHRightDirichletSolution_iff.2 (by
      simpa only [qDagger_qDagger] using hf)⟩

/-- `qRightDiracX` only depends on the function near the point. -/
private theorem qRightDiracX_congr (q : Fin 4) {f g : 𝔼 → ℍ𝔸} {Y : 𝔼} (h : f =ᶠ[𝓝 Y] g) :
    qRightDiracX q f Y = qRightDiracX q g Y := by
  have e : ∀ w b, smoothPartial b (fun y => qPart w (f y)) Y =
      smoothPartial b (fun y => qPart w (g y)) Y := fun w b =>
    smoothPartial_congr_of_eventuallyEq b (h.mono fun y hy => by simp only [hy])
  simp only [qRightDiracX, twistRightDirac, e]

/-- Right q-Hermitean monogenicity only depends on the function near the point. -/
private theorem IsQHRightMonogenicAt.congr_nhds {F G : 𝔼 → ℍ𝔸} {x : 𝔼}
    (h : IsQHRightMonogenicAt F x)
    (he : F =ᶠ[𝓝 x] G) : IsQHRightMonogenicAt G x := by
  rw [isQHRightMonogenicAt_iff_qRightDiracX] at h ⊢
  exact fun r => (qRightDiracX_congr r he).symm.trans (h r)

/-- Right Q-Hermitean monogenicity only depends on the matrix near the point. -/
private theorem IsQRightMonogenicAt.congr_nhds {Φ Ψ : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼}
    (h : IsQRightMonogenicAt Φ x) (he : ∀ c, Φ c =ᶠ[𝓝 x] Ψ c) : IsQRightMonogenicAt Ψ x := by
  have e : ∀ q c, qRightDiracX q (Ψ c) x = qRightDiracX q (Φ c) x := fun q c =>
    (qRightDiracX_congr q (he c)).symm
  unfold IsQRightMonogenicAt qRightDiracMatT qRightDiracZ at h ⊢
  simpa only [e] using h

/-- **[ABBDeSS12d, p. 5]**: `G₀` is right Q-Hermitean monogenic iff `g` is right q-Hermitean
monogenic. -/
theorem isQRightMonogenicAt_diagG_iff {g : 𝔼 → ℍ𝔸} {x : 𝔼}
    (hg : DifferentiableAt ℝ (fun y => qCoord (g y)) x) :
    IsQRightMonogenicAt (diagG g) x ↔ IsQHRightMonogenicAt g x := by
  have hd : ∀ c, DifferentiableAt ℝ (fun y => qCoord (diagG g c y)) x := fun c => by
    by_cases hc : c = 0
    · subst hc; simpa [diagG] using hg
    · simp only [diagG, hc, ↓reduceIte, Pi.zero_apply, qCoord_zero]
      exact differentiableAt_const _
  have e : (fun c y => qDagger (diagG g c y)) = diagG (fun y => qDagger (g y)) := by
    funext c y
    by_cases hc : c = 0
    · simp [diagG, hc]
    · simp [diagG, hc]
  rw [isQRightMonogenicAt_iff hd, e, isQMonogenicAt_diagG_iff, isQHRightMonogenicAt_iff hg]

/-- `F` is `ν`-Hölder on `S`, in the coordinates of its parts. -/
def QHolderOn (ν : ℝ≥0) (F : 𝔼 → ℍ𝔸) (S : Set 𝔼) : Prop :=
  ∀ w, ∃ L, HolderOnWith L ν (fun y => 𝔈 (qPart w (F y))) S

/-- The trace on `Γ` of a function `ν`-Hölder on `Ω ∪ Γ` is `ν`-Hölder. -/
private theorem QHolderOn.qHolder_trace {ν : ℝ≥0} {F : 𝔼 → ℍ𝔸}
    (h : QHolderOn ν F (closure (domainInner D))) : QHolder D ν (fun ζ => F (𝔢 ζ)) := fun w => by
  obtain ⟨L, hL⟩ := h w
  have hmaps : MapsTo (fun ζ => 𝔢 ζ) D.boundary (closure (domainInner D)) := fun ζ hζ =>
    domainBoundary_subset_closure_domainInner D ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
  have := hL.comp (holderOnWith_one.2
    ((𝔢 : 𝔼₂ →L[ℝ] 𝔼).lipschitzWith.lipschitzOnWith (s := D.boundary))) hmaps
  simp only [mul_one, Function.comp_def] at this
  exact ⟨_, this⟩

/-- A function `ν`-Hölder on `Ω ∪ Γ` has its trace as boundary values. -/
private theorem QHolderOn.qInnerLimit {ν : ℝ≥0} (hν : 0 < ν) {F : 𝔼 → ℍ𝔸}
    (h : QHolderOn ν F (closure (domainInner D))) : QInnerLimit D F (fun ζ => F (𝔢 ζ)) :=
  fun ξ hξ => by
    have hmem : 𝔢 ξ ∈ closure (domainInner D) :=
      domainBoundary_subset_closure_domainInner D ((mem_domainBoundary_euclideanSpaceEquiv D).2 hξ)
    refine tendsto_pi_nhds.2 fun w => ?_
    obtain ⟨L, hL⟩ := h w
    exact ((hL.continuousOn hν) _ hmem).mono subset_closure

private theorem QHarmonicOn.finset_sum {ι : Type*} (s : Finset ι) {F : ι → 𝔼 → ℍ𝔸} {Ω : Set 𝔼}
    (h : ∀ i ∈ s, QHarmonicOn (F i) Ω) : QHarmonicOn (fun y => ∑ i ∈ s, F i y) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold QHarmonicOn
    simp only [Finset.sum_empty, qCoord_zero]
    exact harmonicOnNhd_const _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The first column of `C[G]` is harmonic off `Γ`. -/
private theorem qHarmonicOn_qCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) (a : Fin 4)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω ⊆ (domainBoundary D)ᶜ) :
    QHarmonicOn (qCauchyCol D G a) Ω := by
  have e : qCauchyCol D G a = fun y => ∑ x : Fin 4 × Fin 4 × Fin 4,
      ((((1 / 4 : ℝ) * (combTab (a - x.1) x.2.1 x.2.2 : ℝ)) •
        LinearMap.mulLeft ℝ (qu (qMulIdx x.2.1 x.2.2))) : ℍ𝔸 →ₗ[ℝ] ℍ𝔸)
          (qTwistCauchy D (𝐌 x.2.1) (𝐌 x.2.2) (G x.1) y) := by
    funext y
    rw [qCauchyCol_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, mul_smul, Int.cast_smul_eq_zsmul]
  rw [e]
  exact QHarmonicOn.finset_sum _ fun x _ =>
    (qHarmonicOn_qTwistCauchy x.2.1 x.2.2 (hG x.1) hΩ hsub).map _

/-- The first column of `[G]C` is harmonic off `Γ`. -/
private theorem qHarmonicOn_qRightCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c))
    (a : Fin 4) {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω ⊆ (domainBoundary D)ᶜ) :
    QHarmonicOn (qRightCauchyCol D G a) Ω :=
  (qHarmonicOn_qCauchyCol (fun c => (hG c).qDagger) a hΩ hsub).map qDagger

variable {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hν hν1

/-- **[ABBDeSS12d, Theorem 10]**, `g ∈ C^{0,ν}(Γ)`: the right Dirichlet problem (10) has a
solution iff `g H₀₀ = g H₂₂ = g`, `g H₁₃ = −g H₃₁`, `g H₁₁ + g H₃₃ = 2g` on `Γ`, iff
`g H₀₀ = g H₁₁ = g H₂₂ = g H₃₃ = g` on `Γ`. -/
theorem qRightDirichlet_tfae {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    ((∃ f, IsQHRightDirichletSolution D g f) ↔ ∀ ξ ∈ D.boundary,
      qRightTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qRightTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 3) g ξ = -qRightTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qRightTwistHilbert D (𝐌 3) (𝐌 3) g ξ =
        (2 : ℝ) • g ξ) ∧
    ((∀ ξ ∈ D.boundary,
      qRightTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qRightTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 3) g ξ = -qRightTwistHilbert D (𝐌 3) (𝐌 1) g ξ ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 1) g ξ + qRightTwistHilbert D (𝐌 3) (𝐌 3) g ξ =
        (2 : ℝ) • g ξ) ↔
      ∀ ξ ∈ D.boundary,
        qRightTwistHilbert D (𝐌 0) (𝐌 0) g ξ = g ξ ∧ qRightTwistHilbert D (𝐌 1) (𝐌 1) g ξ = g ξ ∧
        qRightTwistHilbert D (𝐌 2) (𝐌 2) g ξ = g ξ ∧
        qRightTwistHilbert D (𝐌 3) (𝐌 3) g ξ = g ξ) := by
  have h := qDirichlet_tfae hν hν1 (g := fun ζ => qDagger (g ζ)) hg.qDagger
  simp only [qRightTwistHilbert, ← map_neg, ← map_add, qDagger_eq_iff', map_smul, qDagger_qDagger]
  rw [exists_right_iff]
  exact h

/-- **[ABBDeSS12d, Theorem 11]**: for a circulant `G` with entries `ν`-Hölder on `Ω ∪ Γ`,
`C¹` and with `𝒟ᵀG = O` in `Ω`, `G` is two-sided Q-Hermitean monogenic in `Ω` iff
`H[G|_Γ] = [G|_Γ]H` on `Γ`. -/
theorem twoSided_iff_qHilbertCol {G : Fin 4 → 𝔼 → ℍ𝔸}
    (hH : ∀ c, QHolderOn ν (G c) (closure (domainInner D)))
    (h1 : ∀ c, QC1 (G c) (domainInner D)) (hm : ∀ Y ∈ domainInner D, IsQMonogenicAt G Y) :
    (∀ Y ∈ domainInner D, IsQRightMonogenicAt G Y) ↔
      ∀ a, ∀ ξ ∈ D.boundary, qHilbertCol D (fun c ζ => G c (𝔢 ζ)) a ξ =
        qRightHilbertCol D (fun c ζ => G c (𝔢 ζ)) a ξ := by
  have htr : ∀ c, QHolder D ν (fun ζ => G c (𝔢 ζ)) := fun c => (hH c).qHolder_trace
  have hlim : ∀ c, QInnerLimit D (G c) (fun ζ => G c (𝔢 ζ)) := fun c => (hH c).qInnerLimit hν
  have hL := (IsQDirichletSolution.eq_qCauchyCol hν hν1 htr ⟨h1, hm, hlim⟩)
  constructor
  · intro hr a ξ hξ
    rw [hL.2 a ξ hξ, ((rightDirichlet_iff_qRightHilbertCol hν hν1 htr).1 ⟨G, h1, hr, hlim⟩) a ξ hξ]
  · intro h Y hY
    have hc : ∀ c, QCont D (fun ζ => G c (𝔢 ζ)) := fun c => (htr c).qCont hν
    have hΦ : ∀ a, ∀ Y ∈ domainInner D, qCauchyCol D (fun c ζ => G c (𝔢 ζ)) a Y -
        qRightCauchyCol D (fun c ζ => G c (𝔢 ζ)) a Y = 0 := fun a Y hY =>
      qEq_zero_of_harmonic_inner ((qHarmonicOn_qCauchyCol hc a (isOpen_domainInner D)
        domainInner_subset_compl).sub (qHarmonicOn_qRightCauchyCol hc a (isOpen_domainInner D)
          domainInner_subset_compl))
        (QInnerLimit.congr (QInnerLimit.sub (fun _ hξ =>
          tendsto_qCauchyCol_domainInner hν hν1 htr a hξ)
          (fun _ hξ => tendsto_qRightCauchyCol_domainInner hν hν1 htr a hξ))
          fun ξ hξ => by rw [h a ξ hξ, sub_self, Pi.zero_apply]) hY
    have hG : ∀ c, ∀ Z ∈ domainInner D, G c Z = qRightCauchyCol D (fun c ζ => G c (𝔢 ζ)) c Z :=
      fun c Z hZ => (hL.1 Z hZ c).trans (sub_eq_zero.1 (hΦ c Z hZ))
    exact (isQRightMonogenicAt_qRightCauchyCol hc (domainInner_subset_compl hY)).congr_nhds
      fun c => Filter.eventuallyEq_of_mem ((isOpen_domainInner D).mem_nhds hY) fun Z hZ =>
        (hG c Z hZ).symm

omit hν hν1 in
/-- A left q-Hermitean monogenic `g` on `Ω`, continuous up to `Γ`, is right q-Hermitean monogenic
there as soon as the right Dirichlet problem for its trace is solvable. -/
private theorem isQHRightMonogenicAt_of_exists {g : 𝔼 → ℍ𝔸} (h1 : QC1 g (domainInner D))
    (hm : ∀ Y ∈ domainInner D, IsQHMonogenicAt g Y) {tr : 𝔼₂ → ℍ𝔸}
    (hlim : QInnerLimit D g tr) (hr : ∃ f, IsQHRightDirichletSolution D tr f) {Y : 𝔼}
    (hY : Y ∈ domainInner D) : IsQHRightMonogenicAt g Y := by
  obtain ⟨f, hf⟩ := hr
  have hO := isOpen_domainInner D
  have hf' := isQHRightDirichletSolution_iff.1 hf
  have hfh : QHarmonicOn f (domainInner D) := by
    have := (qHarmonicOn_of_isQHMonogenicAt hO hf'.1 hf'.2.1).map qDagger
    simpa only [qDagger_qDagger] using this
  have hgf : ∀ Z ∈ domainInner D, g Z = f Z := fun Z hZ => sub_eq_zero.1
    (qEq_zero_of_harmonic_inner ((qHarmonicOn_of_isQHMonogenicAt hO h1 hm).sub hfh)
      ((hlim.sub hf.2.2).congr fun ξ _ => by rw [sub_self, Pi.zero_apply]) hZ)
  exact (hf.2.1 Y hY).congr_nhds (Filter.eventuallyEq_of_mem (hO.mem_nhds hY) fun Z hZ =>
    (hgf Z hZ).symm)

/-- **[ABBDeSS12d, Theorem 12]**: for `g` `ν`-Hölder on `Ω ∪ Γ`, `C¹` and left q-Hermitean
monogenic in `Ω`, `g` is two-sided q-Hermitean monogenic in `Ω` iff `H₀₀ g = g H₀₀`,
`H₂₂ g = g H₂₂`, `H₁₃ g + H₃₁ g = g H₁₃ + g H₃₁`, `H₁₁ g + H₃₃ g = g H₁₁ + g H₃₃` on `Γ`, iff
`H_{r,r} g = g H_{r,r}`, `r = 0, …, 3`, on `Γ` (`g` read on `Γ` as its trace). -/
theorem twoSided_q_tfae {g : 𝔼 → ℍ𝔸} (hH : QHolderOn ν g (closure (domainInner D)))
    (h1 : QC1 g (domainInner D)) (hm : ∀ Y ∈ domainInner D, IsQHMonogenicAt g Y) :
    ((∀ Y ∈ domainInner D, IsQHRightMonogenicAt g Y) ↔ ∀ ξ ∈ D.boundary,
      qTwistHilbert D (𝐌 0) (𝐌 0) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 0) (𝐌 0) (fun ζ => g (𝔢 ζ)) ξ ∧
      qTwistHilbert D (𝐌 2) (𝐌 2) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 2) (𝐌 2) (fun ζ => g (𝔢 ζ)) ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ +
          qTwistHilbert D (𝐌 3) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 1) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ +
          qRightTwistHilbert D (𝐌 3) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ ∧
      qTwistHilbert D (𝐌 1) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ +
          qTwistHilbert D (𝐌 3) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 1) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ +
          qRightTwistHilbert D (𝐌 3) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ) ∧
    ((∀ Y ∈ domainInner D, IsQHRightMonogenicAt g Y) ↔ ∀ ξ ∈ D.boundary, ∀ r : Fin 4,
      qTwistHilbert D (𝐌 r) (𝐌 r) (fun ζ => g (𝔢 ζ)) ξ =
        qRightTwistHilbert D (𝐌 r) (𝐌 r) (fun ζ => g (𝔢 ζ)) ξ) := by
  have htr : QHolder D ν (fun ζ => g (𝔢 ζ)) := hH.qHolder_trace
  have hlim : QInnerLimit D g (fun ζ => g (𝔢 ζ)) := hH.qInnerLimit hν
  have hL := qDirichlet_tfae hν hν1 htr
  have hR := qRightDirichlet_tfae hν hν1 htr
  have hL2 := hL.1.1 ⟨g, h1, hm, hlim⟩
  have hL3 := hL.2.1 hL2
  -- (iii)_R → (i)
  have h3i : (∀ ξ ∈ D.boundary,
      qRightTwistHilbert D (𝐌 0) (𝐌 0) (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) ∧
      qRightTwistHilbert D (𝐌 2) (𝐌 2) (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) ∧
      qRightTwistHilbert D (𝐌 3) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ)) →
      ∀ Y ∈ domainInner D, IsQHRightMonogenicAt g Y := fun h Y hY =>
    isQHRightMonogenicAt_of_exists h1 hm hlim (hR.1.2 (hR.2.2 h)) hY
  -- (i) → (iii)_R
  have hi3 : (∀ Y ∈ domainInner D, IsQHRightMonogenicAt g Y) → ∀ ξ ∈ D.boundary,
      qRightTwistHilbert D (𝐌 0) (𝐌 0) (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) ∧
      qRightTwistHilbert D (𝐌 1) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) ∧
      qRightTwistHilbert D (𝐌 2) (𝐌 2) (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) ∧
      qRightTwistHilbert D (𝐌 3) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) := fun h =>
    hR.2.1 (hR.1.1 ⟨g, h1, h, hlim⟩)
  refine ⟨⟨fun h ξ hξ => ?_, fun h => h3i ?_⟩, ⟨fun h ξ hξ r => ?_, fun h => h3i fun ξ hξ =>
    ?_⟩⟩
  · obtain ⟨r0, r1, r2, r3⟩ := hi3 h ξ hξ
    obtain ⟨l0, l1, l2, l3⟩ := hL3 ξ hξ
    exact ⟨l0.trans r0.symm, l2.trans r2.symm, by
      rw [(hL2 ξ hξ).2.2.1, neg_add_cancel]
      have hR2 := (hR.2.2 (hi3 h)) ξ hξ
      rw [hR2.2.2.1, neg_add_cancel], by rw [l1, l3, r1, r3]⟩
  · refine hR.2.1 fun ξ hξ => ?_
    obtain ⟨e0, e2, e13, e11⟩ := h ξ hξ
    obtain ⟨l0, l2, l13, l11⟩ := hL2 ξ hξ
    refine ⟨e0.symm.trans l0, e2.symm.trans l2, ?_, e11.symm.trans l11⟩
    have : qRightTwistHilbert D (𝐌 1) (𝐌 3) (fun ζ => g (𝔢 ζ)) ξ +
        qRightTwistHilbert D (𝐌 3) (𝐌 1) (fun ζ => g (𝔢 ζ)) ξ = 0 := by
      rw [← e13, l13, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left this
  · obtain ⟨r0, r1, r2, r3⟩ := hi3 h ξ hξ
    obtain ⟨l0, l1, l2, l3⟩ := hL3 ξ hξ
    fin_cases r
    exacts [l0.trans r0.symm, l1.trans r1.symm, l2.trans r2.symm, l3.trans r3.symm]
  · obtain ⟨l0, l1, l2, l3⟩ := hL3 ξ hξ
    exact ⟨(h ξ hξ 0).symm.trans l0, (h ξ hξ 1).symm.trans l1, (h ξ hξ 2).symm.trans l2,
      (h ξ hξ 3).symm.trans l3⟩

end TwoSided

end CliffordAnalysis

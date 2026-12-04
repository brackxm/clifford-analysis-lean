/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsSurjective
public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsSphere

/-!
# Analytic functionals on the unit sphere: the Cauchy transform of an abstract functional

[BDS82, 28.6, pp. 217–218]: for a left analytic functional `T ∈ a*_(l)(S^m; A)`, the Cauchy
transform `T̂(x) = −ω_{m+1}⁻¹ ⟨T_ω, (x − ω)‾/|x − ω|^{m+1}⟩` (28.1) is left monogenic in
`ℝ^{m+1} ∖ S^m` and tends to `0` at infinity. `AnalyticFunctional/AnalyticFunctionalsSphere.lean` treats the
converse direction, `f ↦ T_f`; here the abstract one, in the model `ℝ^{n+1}` with `Cl_{0,n+1}`:

* `sphereAnnulus`, `IsSphereGerm` — the annulus `1 − ε < |y| < 1 + ε` and the germs of width `ε`
  at `S^n`: right monogenic of class `C¹` on it (the Cauchy–Kowalewski extensions of the elements
  of `a_(l)(S^m; A)`, [BDS82, 28.5, p. 216]).
* `IsSphereAnalyticFunctional` — **a left analytic functional on `S^n`**, read at the level of
  functions: additive and left `A`-linear on the germs of each width, and bounded on the germs of
  width `ε` by a supremum over a compact subset of the annulus, the continuity on the inductive
  limit of 28.5.
* `IsSphereAnalyticFunctional.isIndicatrixFunctional` — such a `T` is an analytic functional on
  the indicatrices of the complement of each closed annulus (`IsIndicatrixFunctional`): an
  indicatrix off a compact set avoiding the annulus is a germ.
* `sphereCauchyTransform`, `IsSphereAnalyticFunctional.smoothMonogenicOnNhd_sphereCauchyTransform`
  — **`T̂` is monogenic in `|x| ≠ 1`**, from the monogenicity of `a ↦ ⟨𝕋, E(a − ·)⟩` for analytic
  functionals on indicatrices [BDS82, 23.2]
  (`cliffordContDiffOn_smoothDirac_eq_zero_of_isIndicatrixFunctional`) and the regularity of `C¹`
  monogenic functions (`smoothMonogenicOnNhd_of_cliffordContDiffOn_one`).
* `IsSphereAnalyticFunctional.tendsto_sphereCauchyTransform` — **`T̂ → 0` at infinity**: the bound
  of `T` on germs of width `1` and `E → 0` at infinity uniformly on its compact set.

## Deviations from the source

The spaces `a_(l)(S^m; A)`, their inductive limit topology and the dual are not built: a functional
is a map on functions satisfying the linearity and the bound that continuity on each step
`M_(l)(1 − ε < |y| < 1 + ε)` of the inductive limit gives (`IsSphereAnalyticFunctional`), as for
the analytic functionals on indicatrices of `AnalyticFunctional/AnalyticFunctionalsSurjective.lean`; it acts
on germs, not on their classes. `E` is the library's `fundamentalSolution`, the source's kernel
`−ω_{m+1}⁻¹ (x − ω)‾/|x − ω|^{m+1}` up to the normalization of `E`. The sphere is `S^n ⊂ ℝ^{n+1}`,
`n + 1 ≥ 2`, and `|·|` the Euclidean norm.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)

variable (n) in
/-- The open annulus `1 − ε < |y| < 1 + ε` about the unit sphere `S^n ⊂ ℝ^{n+1}`. -/
def sphereAnnulus (ε : ℝ) : Set (EuclideanPoint (n + 1)) :=
  {y | 1 - ε < euclideanNorm y ∧ euclideanNorm y < 1 + ε}

theorem isOpen_sphereAnnulus (ε : ℝ) : IsOpen (sphereAnnulus n ε) :=
  (isOpen_lt continuous_const continuous_euclideanNorm).inter
    (isOpen_lt continuous_euclideanNorm continuous_const)

/-- **A germ of width `ε`** of a right analytic function at `S^n`: right monogenic of class `C¹`
on the annulus `1 − ε < |y| < 1 + ε`, the Cauchy–Kowalewski extensions of the elements of
`a_(l)(S^m; A)` [BDS82, 28.5, p. 216]. -/
def IsSphereGerm (ε : ℝ) (φ : 𝕏 → 𝔸) : Prop :=
  CliffordContDiffOn 1 φ (sphereAnnulus n ε) ∧ ∀ t ∈ sphereAnnulus n ε, smoothRightDirac φ t = 0

/-- **A left analytic functional on `S^n`** [BDS82, 28.6, p. 217], at the level of functions:
additive and left `A`-linear on the germs of each width `ε`, and bounded on them by a supremum
over a compact subset of the annulus — the continuity on the inductive limit
`a_(l)(S^m; A) = lim ind_{ε → 0} M_(l)(1 − ε < |y| < 1 + ε)` of 28.5. -/
structure IsSphereAnalyticFunctional (T : (𝕏 → 𝔸) → ℭ) : Prop where
  map_add : ∀ ε, 0 < ε → ∀ φ ψ, IsSphereGerm ε φ → IsSphereGerm ε ψ →
    T (fun x => φ x + ψ x) = T φ + T ψ
  map_mul_left : ∀ ε, 0 < ε → ∀ φ, IsSphereGerm ε φ → ∀ c : 𝔸,
    T (fun x => c * φ x) = 𝕄 (𝔈 c) (T φ)
  bound : ∀ ε, 0 < ε → ε ≤ 1 → ∃ Q, IsCompact Q ∧ Q ⊆ sphereAnnulus n ε ∧ ∃ C, 0 ≤ C ∧
    ∀ φ, IsSphereGerm ε φ → ∀ M, (∀ x ∈ Q, ‖cliffordCoordinates φ x‖ ≤ M) → ‖T φ‖ ≤ C * M

variable (n) in
/-- The complement of the closed annulus of width `ε`. -/
def sphereAnnulusCompl (ε : ℝ) : Set (EuclideanPoint (n + 1)) :=
  {y | euclideanNorm y < 1 - ε} ∪ {y | 1 + ε < euclideanNorm y}

theorem isOpen_sphereAnnulusCompl (ε : ℝ) : IsOpen (sphereAnnulusCompl n ε) :=
  (isOpen_lt continuous_euclideanNorm continuous_const).union
    (isOpen_lt continuous_const continuous_euclideanNorm)

theorem disjoint_sphereAnnulus_sphereAnnulusCompl (ε : ℝ) :
    Disjoint (sphereAnnulus n ε) (sphereAnnulusCompl n ε) := by
  rw [Set.disjoint_left]
  rintro y ⟨h1, h2⟩ (h | h)
  · exact absurd h (not_lt.2 h1.le)
  · exact absurd h (not_lt.2 h2.le)

/-- **An analytic functional on `S^n` is an analytic functional on the indicatrices** of the
complement of each closed annulus: an indicatrix off a compact set avoiding the annulus is a
germ of that width. -/
theorem IsSphereAnalyticFunctional.isIndicatrixFunctional {T : (𝕏 → 𝔸) → ℭ}
    (hT : IsSphereAnalyticFunctional T) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsIndicatrixFunctional (sphereAnnulusCompl n ε) T := by
  have hgerm : ∀ K : Set 𝕏, K ⊆ sphereAnnulusCompl n ε → ∀ u, IsFantappieIndicatrix K u →
      IsSphereGerm ε u := by
    intro K hK u hu
    have hsub : sphereAnnulus n ε ⊆ Kᶜ := fun y hy hyK =>
      Set.disjoint_left.1 (disjoint_sphereAnnulus_sphereAnnulusCompl ε) hy (hK hyK)
    exact ⟨hu.1.mono hsub, fun t ht => hu.2.1 t (hsub ht)⟩
  refine ⟨fun K _ hK u v hu hv => hT.map_add ε hε u v (hgerm K hK u hu) (hgerm K hK v hv),
    fun K _ hK u hu c => hT.map_mul_left ε hε u (hgerm K hK u hu) c, fun K _ hK => ?_⟩
  obtain ⟨Q, hQ, hQA, C, hC0, hC⟩ := hT.bound ε hε hε1
  refine ⟨Q, hQ, ?_, C, hC0, fun u hu M hM => hC u (hgerm K hK u hu) M hM⟩
  exact Set.disjoint_of_subset_left hQA
    (Set.disjoint_of_subset_right hK (disjoint_sphereAnnulus_sphereAnnulusCompl ε))

/-- The Cauchy transform `T̂(x) = ⟨T, E(x − ·)⟩` of a functional [BDS82, 28.6, (28.1), p. 217],
the source's normalization `−1/ω_{m+1}` absorbed in the library's `E`. -/
def sphereCauchyTransform (T : (𝕏 → 𝔸) → ℭ) (x : 𝕏) : 𝔸 :=
  (𝔈).symm (T fun t => fundamentalSolution (n + 1) (x - t))

/-- **The Cauchy transform of an analytic functional on `S^n` is monogenic off `S^n`**
[BDS82, 28.6, p. 217], `n + 1 ≥ 2`: of class `C¹` with `D T̂ = 0` on `|x| ≠ 1`. -/
theorem IsSphereAnalyticFunctional.smoothMonogenicOnNhd_sphereCauchyTransform (hn : 2 ≤ n + 1)
    {T : (𝕏 → 𝔸) → ℭ} (hT : IsSphereAnalyticFunctional T) :
    SmoothMonogenicOnNhd (sphereCauchyTransform T) {x | euclideanNorm x ≠ 1} := by
  intro x hx
  set ε := min (|euclideanNorm x - 1| / 2) 1 with hεdef
  have hpos : 0 < |euclideanNorm x - 1| := abs_pos.2 (sub_ne_zero.2 hx)
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hxΩ : x ∈ sphereAnnulusCompl n ε := by
    have hle : ε ≤ |euclideanNorm x - 1| / 2 := min_le_left _ _
    rcases lt_or_gt_of_ne hx with h | h
    · left
      rw [abs_of_neg (by linarith)] at hle
      show euclideanNorm x < 1 - ε
      linarith
    · right
      rw [abs_of_pos (by linarith)] at hle
      show 1 + ε < euclideanNorm x
      linarith
  have hΩ := isOpen_sphereAnnulusCompl (n := n) ε
  obtain ⟨hC1, hD⟩ := cliffordContDiffOn_smoothDirac_eq_zero_of_isIndicatrixFunctional hn hΩ
    (hT.isIndicatrixFunctional hε hε1)
  have hmono := smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn hΩ hC1 (fun a ha => hD a ha)
  exact hmono x hxΩ

/-- `E(x − ·)` is a germ of width `ε` at `S^n` when `x` lies off the annulus. -/
theorem isSphereGerm_fundamentalSolution_sub {ε : ℝ} {x : 𝕏} (hx : x ∉ sphereAnnulus n ε) :
    IsSphereGerm ε fun t => fundamentalSolution (n + 1) (x - t) := by
  obtain ⟨h1, h2⟩ := SmoothRightMonogenicOnNhd.cliffordContDiffOn_eqOn (isOpen_sphereAnnulus ε)
    (smoothRightMonogenicOnNhd_fundamentalSolution_sub hx)
  exact ⟨h1, fun t ht => h2 ht⟩

/-- **The Cauchy transform of an analytic functional on `S^n` vanishes at infinity**
[BDS82, 28.6, p. 217], `n + 1 ≥ 2`. -/
theorem IsSphereAnalyticFunctional.tendsto_sphereCauchyTransform (hn : 2 ≤ n + 1)
    {T : (𝕏 → 𝔸) → ℭ} (hT : IsSphereAnalyticFunctional T) :
    Tendsto (cliffordCoordinates (sphereCauchyTransform T)) (cocompact 𝕏) (𝓝 0) := by
  obtain ⟨Q, hQ, hQA, C, hC0, hC⟩ := hT.bound 1 one_pos le_rfl
  obtain ⟨RQ, hRQ⟩ := hQ.isBounded.subset_closedBall 0
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hδ' : 0 < δ / (C + 1) := by positivity
  have hE := (tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn).eventually
    (Metric.ball_mem_nhds 0 hδ')
  obtain ⟨s, hs, hsE⟩ := (Filter.hasBasis_cocompact.eventually_iff).1 hE
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  have hfar : (closedBall (0 : 𝕏) (max (R + RQ) 2))ᶜ ∈ cocompact 𝕏 :=
    (isCompact_closedBall _ _).compl_mem_cocompact
  filter_upwards [hfar] with x hx
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
  have hxA : x ∉ sphereAnnulus n 1 := by
    rintro ⟨-, h2⟩
    have := norm_le_euclideanNorm x
    have : (2 : ℝ) < euclideanNorm x := lt_of_le_of_lt (le_max_right _ _) (hx.trans_le this)
    linarith
  have hbd : ∀ t ∈ Q, ‖cliffordCoordinates (fun t => fundamentalSolution (n + 1) (x - t)) t‖ ≤
      δ / (C + 1) := by
    intro t ht
    have htR : ‖t‖ ≤ RQ := by simpa using hRQ ht
    have hxt : x - t ∉ s := by
      intro h
      have h1 := hR h
      rw [mem_closedBall, dist_zero_right] at h1
      have h2 := norm_sub_norm_le x t
      have h3 : R + RQ < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
      linarith
    have := hsE hxt
    rw [dist_zero_right] at this
    exact this.le
  have hT' := hC _ (isSphereGerm_fundamentalSolution_sub hxA) _ hbd
  rw [dist_zero_right]
  have hcoord : cliffordCoordinates (sphereCauchyTransform T) x =
      T fun t => fundamentalSolution (n + 1) (x - t) := by
    simp [sphereCauchyTransform, cliffordCoordinates_apply]
  rw [hcoord]
  calc ‖T fun t => fundamentalSolution (n + 1) (x - t)‖ ≤ C * (δ / (C + 1)) := hT'
    _ < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

end CliffordAnalysis

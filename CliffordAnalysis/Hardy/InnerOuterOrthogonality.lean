/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.Boundary
public import CliffordAnalysis.CKSmooth.Identification

/-!
# Inner and outer monogenic functions are orthogonal on the sphere

[DSS92, II.1.6.5, Theorem 2, p. 192]: if `f` is monogenic on a ball `B(0, R)`, `R > 1`, and `g` is
monogenic outside a ball `B̄(0, ρ)`, `ρ < 1`, and vanishes at infinity, then
`∫_{S^{n−1}} ḡ(ω) f(ω) dσ(ω) = 0` — the Clifford-valued pairing, not only its scalar part.

## The argument

The trace of `f` on the unit sphere lies in `M²` (the Taylor series converges to it in `L²`,
`tendsto_sphereRestrictL2_sum_cliffordTaylorTerm`) and, for every constant `a`, the trace of `g a`,
again monogenic and vanishing at infinity, lies in `M_{0,2} = (M²)ᗮ`. So the real pairing
`[ā Y]₀ = ⟨g a, f⟩` of `Y = ∫ ḡ f dσ` vanishes for every `a`; with `a = Y`, `[Ȳ Y]₀ = |Y|² = 0`.

## Main results

* `sphereContinuousL2_mem_hardyL2_of_ball` — the trace on the unit sphere of a function monogenic on
  a larger ball lies in `M²`.
* `sphereInner_eq_zero_of_monogenic_inner_outer` — **`∫ ḡ f dσ = 0`**, `n ≥ 3`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The trace on the unit sphere of a function monogenic on a larger ball lies in `M²`**,
`n ≥ 2`: the partial Taylor sums converge to it in `L²`. -/
theorem sphereContinuousL2_mem_hardyL2_of_ball (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ} (hR : 1 < R)
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g ((1 : ℝ) • (ω : 𝔼))) :
    sphereContinuousL2 n F ∈ hardyL2 n := by
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ Ω := hB (mem_ball_self (zero_lt_one.trans hR))
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn hΩ hg hD h0 k
  refine isClosed_hardyL2.mem_of_tendsto
    (tendsto_sphereRestrictL2_sum_cliffordTaylorTerm hn hΩ hg hD hB zero_le_one hR F hF hQ hQT)
    (Eventually.of_forall fun N => ?_)
  simp only [map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (sphericalMonogenicL2_le_hardyL2 k ⟨Q k, hQ k, rfl⟩)

/-- **Inner and outer monogenic functions are orthogonal on the sphere** [DSS92, II.1.6.5, Theorem 2,
p. 192], `n ≥ 3`: for `f` `C²` and monogenic on an open `Ω ⊇ B(0, R)`, `R > 1`, and `g` `C²` and
monogenic on `|y| > ρ`, `ρ < 1`, vanishing at infinity, `∫_{S^{n−1}} ḡ(ω) f(ω) dσ(ω) = 0`. -/
theorem sphereInner_eq_zero_of_monogenic_inner_outer (hn : 3 ≤ n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hDf : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ} (hR : 1 < R)
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hDg : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) :
    sphereInner (fun ω : unitSphere n => g (euclideanSpaceEquiv n (ω : 𝔼)))
      (fun ω : unitSphere n => f (euclideanSpaceEquiv n (ω : 𝔼))) = 0 := by
  have hΩg : IsOpen {y : EuclideanPoint n | ρ < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hω1 : ∀ ω : unitSphere n, euclideanNorm (euclideanSpaceEquiv n (ω : 𝔼)) = 1 := fun ω => by
    rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2]
  have hpt : Continuous fun ω : unitSphere n => euclideanSpaceEquiv n (ω : 𝔼) :=
    (euclideanSpaceEquiv n).continuous.comp continuous_subtype_val
  -- the traces are continuous
  have hFc : Continuous (sphereCoordinates fun ω : unitSphere n => f (euclideanSpaceEquiv n (ω : 𝔼))) :=
    hf.continuousOn.comp_continuous hpt fun ω => hB (by
      rw [mem_ball_zero_iff, mem_unitSphere_iff.1 ω.2]; exact hR)
  have hcoord : ∀ a : EuclideanCliffordAlgebra n, cliffordCoordinates (fun y => g y * a) =
      cliffordCoordinateMap (LinearMap.mulRight ℝ a) ∘ cliffordCoordinates g := fun a => by
    funext y
    simp [cliffordCoordinates_apply, cliffordCoordinateMap_apply]
  -- the real pairing with every `g a` vanishes
  have key : ∀ a : EuclideanCliffordAlgebra n, sphereScalarInner
      (fun ω : unitSphere n => g (euclideanSpaceEquiv n (ω : 𝔼)) * a)
      (fun ω : unitSphere n => f (euclideanSpaceEquiv n (ω : 𝔼))) = 0 := fun a => by
    have hga : CliffordContDiffOn 2 (fun y => g y * a) {y | ρ < euclideanNorm y} := by
      unfold CliffordContDiffOn
      rw [hcoord]
      exact (cliffordCoordinateMap (LinearMap.mulRight ℝ a)).contDiff.comp_contDiffOn hg
    have hDga : Set.EqOn (smoothDirac fun y => g y * a) 0 {y | ρ < euclideanNorm y} :=
      fun y hy => by
        have hd : DifferentiableAt ℝ (cliffordCoordinates g) y :=
          (hg.differentiableOn (by norm_num)).differentiableAt (hΩg.mem_nhds hy)
        rw [smoothDirac_mul_const_apply hd, hDg hy, Pi.zero_apply, zero_mul]
    have hlima : Tendsto (cliffordCoordinates fun y => g y * a) (cocompact _) (𝓝 0) := by
      rw [hcoord]
      simpa using ((cliffordCoordinateMap (LinearMap.mulRight ℝ a)).continuous.tendsto 0).comp hlim
    have hGc : Continuous (sphereCoordinates fun ω : unitSphere n =>
        g (euclideanSpaceEquiv n (ω : 𝔼)) * a) :=
      hga.continuousOn.comp_continuous hpt fun ω => by
        change ρ < euclideanNorm _
        rw [hω1]; exact hρ1
    have hout := sphereContinuousL2_mem_hardyOuterL2 hn hρ hga hDga hlima (r := 1) hρ1
      ⟨_, hGc⟩ fun ω => by simp [cliffordCoordinatesL2, sphereCoordinates_apply]
    have hin := sphereContinuousL2_mem_hardyL2_of_ball (by omega) hΩ hf hDf hR hB ⟨_, hFc⟩
      fun ω => by simp [cliffordCoordinatesL2, sphereCoordinates_apply]
    rw [← orthogonal_hardyL2] at hout
    have h := Submodule.inner_left_of_mem_orthogonal hin hout
    rwa [inner_sphereContinuousL2] at h
  -- conclude through `a = Y`
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = sphereInner (fun ω : unitSphere n => g (euclideanSpaceEquiv n (ω : 𝔼)))
      (fun ω : unitSphere n => f (euclideanSpaceEquiv n (ω : 𝔼))) := ⟨_, rfl⟩
  rw [← hYdef]
  have hGc0 : Continuous (sphereCoordinates fun ω : unitSphere n => g (euclideanSpaceEquiv n (ω : 𝔼))) :=
    hg.continuousOn.comp_continuous hpt fun ω => by
      change ρ < euclideanNorm _
      rw [hω1]; exact hρ1
  have hY : cliffordScalarCoord n (cliffordConj Y * Y) = 0 := by
    have hint := integrable_sphereCoordinates (continuous_sphereCoordinates_cliffordConj_mul hGc0 hFc)
    have hGY : Continuous (sphereCoordinates fun ω : unitSphere n =>
        g (euclideanSpaceEquiv n (ω : 𝔼)) * Y) := by
      have he : (sphereCoordinates fun ω : unitSphere n => g (euclideanSpaceEquiv n (ω : 𝔼)) * Y) =
          fun ω => cliffordCoordinateMap (LinearMap.mulRight ℝ Y) (sphereCoordinates
            (fun ω : unitSphere n => g (euclideanSpaceEquiv n (ω : 𝔼))) ω) := by
        funext ω
        simp [sphereCoordinates_apply, cliffordCoordinateMap_apply]
      rw [he]
      exact (cliffordCoordinateMap (LinearMap.mulRight ℝ Y)).continuous.comp hGc0
    have h := key Y
    rw [sphereScalarInner_eq_cliffordScalarCoord_sphereInner hGY hFc, sphereInner] at h
    rw [← h]
    congr 1
    nth_rewrite 2 [hYdef]
    rw [sphereInner, ← sphereIntegral_mul_left _ hint]
    congr 1
    funext ω
    rw [cliffordConj_mul, mul_assoc]
  rw [cliffordScalarCoord_cliffordConj_mul_self] at hY
  have hz : ∀ S, (euclideanCliffordBasis n).repr Y S = 0 := fun S => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => sq_nonneg
      ((euclideanCliffordBasis n).repr Y S))).1 hY S (Finset.mem_univ S)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  exact (euclideanCliffordBasis n).repr.injective (Finsupp.ext fun S => by simp [hz S])

end CliffordAnalysis

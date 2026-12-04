/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionTaylorBall

/-!
# Normal convergence of the Taylor series of a monogenic function

For `f : ℝ⁴ → ℍ` left monogenic on an open set containing the Euclidean ball `B(0, R)` and
`ρ < R`, the Taylor terms `Dⁿf(0)(u, …, u)/n!` are bounded on `|u| ≤ ρ` by a summable sequence
(`exists_summable_norm_taylor_le`).

## The argument

Through `ℍ ⊂ Cl_{0,3}` and `Φ`, the coordinates of `y ↦ Φ(σ(f(y)))` are harmonic
(`smoothLaplacian_iterate_ckToVector_eqOn_zero`); their expansions in spherical harmonics on a
smaller ball converge normally (`exists_hasSum_homogeneousHarmonic_ball`) and are their Taylor
series (`eval_eq_iteratedFDeriv_of_hasSum`); the left inverse of `Φ ∘ σ` in coordinates brings the
bounds back.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-- `Dⁿ(F ∘ e)(0)(y, …, y) = DⁿF(0)(e y, …, e y)` for the identification `e : 𝔼 → ℝⁿ`. -/
theorem iteratedFDeriv_comp_euclideanSpaceEquiv {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : EuclideanPoint n → F) (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ k (f ∘ euclideanSpaceEquiv n) 0 (fun _ => y) =
      iteratedFDeriv ℝ k f 0 (fun _ => euclideanSpaceEquiv n y) := by
  have h := (euclideanSpaceEquiv n).iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (x := 0) (mem_univ _) k
  simp only [preimage_univ, iteratedFDerivWithin_univ, map_zero] at h
  rw [h]
  rfl

/-- **The Taylor series of a monogenic function converges normally**: for `f` left monogenic on an
open `U ⊇ B(0, R)` and `0 < ρ < R`, the terms `Dⁿf(0)(u, …, u)/n!` are bounded on `|u| ≤ ρ` by a
summable sequence. -/
theorem exists_summable_norm_taylor_le {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hD : EqOn (quaternionDirac f) 0 U) {R ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hB : euclideanBall 0 R ⊆ U) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ n (u : EuclideanPoint 4), euclideanNorm u ≤ ρ →
      ‖(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => u)‖ ≤ C n := by
  set e := euclideanSpaceEquiv 4
  have hD1 : EqOn (quaternionDirac^[1] f) 0 U := hD
  have hs : ContDiffOn ℝ ∞ f U :=
    contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU (k := 1) (by exact_mod_cast hf) hD1
  set G : EuclideanPoint 4 → EuclideanCliffordAlgebra 4 := fun y => ckToVector 3 (quaternionCorner (f y))
  have hGc : cliffordCoordinates G = fun y => quaternionToVectorCoord (f y) := rfl
  have hG : CliffordContDiffOn 2 G U := by
    change ContDiffOn ℝ 2 (cliffordCoordinates G) U
    rw [hGc]
    exact (quaternionToVectorCoord.contDiff.comp_contDiffOn hs).of_le (by simp)
  have hΔ : EqOn (smoothLaplacian G) 0 U := fun y hy =>
    smoothLaplacian_iterate_ckToVector_eqOn_zero (n := 3) (k := 1) hU
      (quaternionCornerCoord.contDiff.comp_contDiffOn hs) (eqOn_ckPointDirac_iterate_quaternionCorner hD1) hy
  have hmemU : ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ < R → e y ∈ U := fun y hy => hB (by
    change euclideanNorm (e y - 0) < R
    rw [sub_zero, euclideanNorm_euclideanSpaceEquiv]; exact hy)
  set R' := (ρ + R) / 2
  have hR' : 0 < R' := by simp only [R']; linarith
  have hρR' : ρ < R' := by simp only [R']; linarith
  have hR'R : R' < R := by simp only [R']; linarith
  -- the coordinates
  have hcoord : ∀ s : Finset (Fin 4), ∃ C : ℕ → ℝ, Summable C ∧ ∀ n (u : EuclideanPoint 4),
      euclideanNorm u ≤ ρ →
        |quaternionToVectorCoord ((n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => u)) s| ≤
          C n := by
    intro s
    set w : EuclideanSpace ℝ (Fin 4) → ℝ := fun y => cliffordCoordinatesL2 G y s
    have hw : InnerProductSpace.HarmonicOnNhd w (ball 0 R) := fun y hy =>
      (harmonicAt_of_smoothLaplacian_eqOn_zero hG hU hΔ
        (hmemU y (by simpa using hy))).comp_CLM (ContinuousLinearMap.proj s)
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 4)) R' ⊆ ball 0 R :=
      closedBall_subset_ball hR'R
    have hc : ContinuousOn w (closedBall 0 R') := fun y hy =>
      (hw y (hsub hy)).1.continuousAt.continuousWithinAt
    have hw' : InnerProductSpace.HarmonicOnNhd w (ball 0 R') := fun y hy =>
      hw y (hsub (ball_subset_closedBall hy))
    obtain ⟨p, hp, hsum, hbound, -⟩ := exists_hasSum_homogeneousHarmonic_ball (by norm_num) hR' hc hw'
    obtain ⟨C, hC, hCb⟩ := hbound ρ hρR'
    refine ⟨C, hC, fun n u hu => ?_⟩
    have hy : e.symm u ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R' := by
      rw [mem_ball_zero_iff, ← euclideanNorm_euclideanSpaceEquiv,
        ContinuousLinearEquiv.apply_symm_apply]
      exact lt_of_le_of_lt hu hρR'
    have hy' : e.symm u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) ρ := by
      rw [mem_closedBall_zero_iff, ← euclideanNorm_euclideanSpaceEquiv,
        ContinuousLinearEquiv.apply_symm_apply]
      exact hu
    have h1 := hCb n _ hy'
    rw [eval_eq_iteratedFDeriv_of_hasSum (by norm_num) isOpen_ball hw (mem_ball_self (by linarith))
      hp hsum (by simpa using hy) n, sub_zero] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1
    -- `w = proj s ∘ quaternionToVectorCoord ∘ f ∘ e`
    have hwf : w = (fun y => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Finset (Fin 4) => ℝ) s ∘L quaternionToVectorCoord) (f y)) ∘ e := by
      funext y; rfl
    rw [hwf, iteratedFDeriv_comp_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply]
    have h0 : (0 : EuclideanPoint 4) ∈ U := hmemU 0 (by simpa using lt_trans hρ hρR)
    have hc0 : ContDiffAt ℝ n f 0 := ((hs.contDiffAt (hU.mem_nhds h0))).of_le
      (by exact_mod_cast le_top)
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin 4) => ℝ) s ∘L
      quaternionToVectorCoord).iteratedFDeriv_comp_left hc0 (le_refl (n : WithTop ℕ∞))
    rw [show (fun y => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin 4) => ℝ) s ∘L
      quaternionToVectorCoord) (f y)) = (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Finset (Fin 4) => ℝ) s ∘L quaternionToVectorCoord) ∘ f from rfl, h2]
    simp [map_smul, smul_eq_mul]
  choose C hC hCb using hcoord
  refine ⟨fun n => ‖quaternionToVectorCoordInv‖ * ∑ s, C s n,
    (summable_sum fun s _ => hC s).mul_left _, fun n u hu => ?_⟩
  set v := (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => u)
  calc ‖v‖ = ‖quaternionToVectorCoordInv (quaternionToVectorCoord v)‖ := by
        rw [quaternionToVectorCoordInv_apply]
    _ ≤ ‖quaternionToVectorCoordInv‖ * ‖quaternionToVectorCoord v‖ :=
        quaternionToVectorCoordInv.le_opNorm _
    _ ≤ ‖quaternionToVectorCoordInv‖ * ∑ s, C s n := by
        gcongr
        refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ =>
          (abs_nonneg _).trans (hCb s n u hu))).2 fun s => ?_
        rw [Real.norm_eq_abs]
        exact (hCb s n u hu).trans (Finset.single_le_sum (f := fun s => C s n)
          (fun s _ => (abs_nonneg _).trans (hCb s n u hu)) (Finset.mem_univ s))

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Reflection
public import CliffordAnalysis.Harmonic.Liouville
public import ClassicalAnalysis.HalfSpace.HarmonicRepresentation

/-!
# Bounded harmonic functions on the closed half space vanishing on the boundary

In the coordinates `(x, z) ∈ ℝⁿ × ℝ` of the half space (`ClassicalAnalysis/HalfSpace/`), plan
item 69:

* `halfSpaceCoordEquiv n` — the coordinates `ℝ^{n+1} ≅ ℝⁿ × ℝ`, `y ↦ ((y₁, …, yₙ), y₀)`;
* `laplacian_comp_halfSpaceCoordEquiv` — **the Laplacian in these coordinates** is
  `halfSpaceLaplacian`, `ΔU = ∂_z²U + ∑ⱼ ∂ⱼ²U`; so a `C²` function valued in a complex inner product
  space with `ΔU = 0` on `z > 0` is harmonic there (`harmonicOnNhd_comp_halfSpaceCoordEquiv`);
* `eq_zero_of_harmonic_halfSpace` — **a bounded harmonic function on `z > 0`, continuous on
  `z ≥ 0` and vanishing on `z = 0`, vanishes**, `n ≥ 1`: its odd reflection is harmonic on
  `ℝ^{n+1}` (`harmonicOnNhd_reflectionExtension`) and bounded, hence constant by Liouville's
  theorem (`eq_const_of_harmonicOnNhd_univ`), and zero on the hyperplane.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace
open scoped Laplacian

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

variable (n) in
/-- **The coordinates `ℝ^{n+1} ≅ ℝⁿ × ℝ`** of the half space: `y ↦ ((y₁, …, yₙ), y₀)`. -/
def halfSpaceCoordEquiv : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (WithLp.toLp 2 fun j => y j.succ, y 0)
      map_add' := fun y y' => by ext <;> simp
      map_smul' := fun c y => by ext <;> simp
      invFun := fun q => WithLp.toLp 2 (Fin.cons q.2 fun j => q.1 j)
      left_inv := fun y => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun q => by ext <;> simp }

@[simp]
theorem halfSpaceCoordEquiv_apply_fst (y : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    (halfSpaceCoordEquiv n y).1 j = y j.succ := rfl

@[simp]
theorem halfSpaceCoordEquiv_apply_snd (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (halfSpaceCoordEquiv n y).2 = y 0 := rfl

private theorem halfSpaceCoordEquiv_single_zero :
    halfSpaceCoordEquiv n (EuclideanSpace.single 0 1) = (0, 1) := by
  ext j <;> simp [Fin.succ_ne_zero]

private theorem halfSpaceCoordEquiv_single_succ (j : Fin n) :
    halfSpaceCoordEquiv n (EuclideanSpace.single j.succ 1) = (EuclideanSpace.single j 1, 0) := by
  ext k <;> simp [PiLp.single_apply, Fin.succ_ne_zero, eq_comm]

/-- `∂_a∂_a U(z) = D²U(z)(a, a)` for `U` of class `C²` at `z`. -/
private theorem fderiv_fderiv_apply_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : E → F} {z : E} (hU : ContDiffAt ℝ 2 U z)
    (a : E) : fderiv ℝ (fun p => fderiv ℝ U p a) z a = iteratedFDeriv ℝ 2 U z ![a, a] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ U) z :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const a)]
  simp

/-- **The Laplacian in the half-space coordinates**: `Δ(U ∘ Φ)(y) = ΔU(Φ y)` with
`ΔU = ∂_z²U + ∑ⱼ ∂ⱼ²U` (`halfSpaceLaplacian`), for `U` of class `C²` at `Φ y`. -/
theorem laplacian_comp_halfSpaceCoordEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {U : EuclideanSpace ℝ (Fin n) × ℝ → F}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hU : ContDiffAt ℝ 2 U (halfSpaceCoordEquiv n y)) :
    Δ (U ∘ halfSpaceCoordEquiv n) y = halfSpaceLaplacian U (halfSpaceCoordEquiv n y) := by
  set Φ := halfSpaceCoordEquiv n
  have hcomp : ∀ a : EuclideanSpace ℝ (Fin (n + 1)),
      iteratedFDeriv ℝ 2 (U ∘ Φ) y ![a, a] = iteratedFDeriv ℝ 2 U (Φ y) ![Φ a, Φ a] := fun a => by
    have h := Φ.iteratedFDerivWithin_comp_right U uniqueDiffOn_univ (Set.mem_univ (Φ y)) 2
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
    rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    ext i : 1
    fin_cases i <;> rfl
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, hcomp, halfSpaceLaplacian, Fin.sum_univ_succ,
    halfSpaceCoordEquiv_single_zero, halfSpaceCoordEquiv_single_succ, Φ]
  rw [fderiv_fderiv_apply_eq hU, Finset.sum_congr rfl fun j _ => fderiv_fderiv_apply_eq hU _]

/-- **`C²` functions with `ΔU = 0` on `z > 0` are harmonic there**, in mathlib's sense, in the
coordinates of `ℝ^{n+1}`, after any real-linear functional; `U` complex-inner-product valued. -/
theorem harmonicOnNhd_comp_halfSpaceCoordEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {U : EuclideanSpace ℝ (Fin n) × ℝ → F}
    (hU : ContDiffOn ℝ 2 U {q | 0 < q.2}) (hΔ : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, 0 < q.2 →
      halfSpaceLaplacian U q = 0) (ℓ : F →L[ℝ] ℝ) :
    HarmonicOnNhd (fun y => ℓ (U (halfSpaceCoordEquiv n y)))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 < y 0} := by
  set Φ := halfSpaceCoordEquiv n
  have hS : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 < q.2} :=
    isOpen_lt continuous_const continuous_snd
  have hS' : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 < y 0} :=
    isOpen_lt continuous_const (by fun_prop)
  have hV : HarmonicOnNhd (U ∘ Φ) {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 < y 0} := by
    intro y hy
    have hc : ∀ y' : EuclideanSpace ℝ (Fin (n + 1)), 0 < y' 0 → ContDiffAt ℝ 2 U (Φ y') :=
      fun y' hy' => hU.contDiffAt (hS.mem_nhds (by simpa [Φ] using hy'))
    refine ⟨(hc y hy).comp y Φ.contDiff.contDiffAt, ?_⟩
    filter_upwards [hS'.mem_nhds hy] with y' hy'
    rw [laplacian_comp_halfSpaceCoordEquiv (hc y' hy'), hΔ _ (by simpa [Φ] using hy')]
    rfl
  exact hV.comp_CLM ℓ

/-- **A bounded harmonic function on the open half space, continuous on the closed one and zero
on its boundary, vanishes**, `n ≥ 1`: the odd reflection is a bounded harmonic function on
`ℝ^{n+1}`, constant by Liouville's theorem. -/
theorem eq_zero_of_harmonic_halfSpace (hn : 1 ≤ n) {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : HarmonicOnNhd (fun y => u (halfSpaceCoordEquiv n y))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 < y 0})
    (hc : ContinuousOn u {q | 0 ≤ q.2}) (h0 : ∀ x, u (x, 0) = 0) {M : ℝ}
    (hM : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, 0 ≤ q.2 → |u q| ≤ M)
    {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : 0 ≤ q.2) : u q = 0 := by
  set Φ := halfSpaceCoordEquiv n
  set w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => u (Φ y)
  set v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hv : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), inner ℝ v y = y 0 := fun y => by
    simp [v, EuclideanSpace.inner_single_left]
  have hn2 : 2 ≤ n + 1 := by omega
  have hext := harmonicOnNhd_reflectionExtension hn2 (v := v) (u := w) isOpen_univ
    (fun _ _ => Set.mem_univ _) (by convert hu using 1; ext y; simp [hv])
    (by
      refine (hc.comp Φ.continuous.continuousOn fun y hy => ?_).mono fun y hy => hy
      simpa [Φ, hv] using hy.2)
    (fun y _ hy => by
      have : Φ y = ((Φ y).1, 0) := Prod.ext rfl (by
        show y 0 = 0
        rw [← hv]; exact hy)
      show u (Φ y) = 0
      rw [this]; exact h0 _)
  have hb : ∀ y, |reflectionExtension v w y| ≤ M := fun y => by
    rcases lt_trichotomy (inner ℝ v y) 0 with h | h | h
    · rw [reflectionExtension_of_neg h, abs_neg]
      refine hM _ ?_
      have := inner_hyperplaneReflection v y
      simp only [Φ, halfSpaceCoordEquiv_apply_snd, ← hv]
      linarith
    · rw [reflectionExtension_of_eq_zero h, abs_zero]
      exact (abs_nonneg _).trans (hM (0, 0) le_rfl)
    · rw [reflectionExtension_of_pos h]
      exact hM _ (by simpa [Φ, hv] using h.le)
  have hconst := eq_const_of_harmonicOnNhd_univ hn2 hext hb (Φ.symm q) 0
  rw [reflectionExtension_of_eq_zero (by simp [hv] : inner ℝ v (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0)]
    at hconst
  have hq' : 0 ≤ inner ℝ v (Φ.symm q) := by
    have : (Φ (Φ.symm q)).2 = (Φ.symm q) 0 := rfl
    rw [hv, ← this, Φ.apply_symm_apply]
    exact hq
  have := reflectionExtension_eqOn (v := v) (u := w) (Ω := Set.univ)
    (fun y _ hy => by
      have : Φ y = ((Φ y).1, 0) := Prod.ext rfl (by
        show y 0 = 0
        rw [← hv]; exact hy)
      show u (Φ y) = 0
      rw [this]; exact h0 _) ⟨Set.mem_univ _, hq'⟩
  rw [hconst] at this
  simpa [w] using this.symm

end CliffordAnalysis

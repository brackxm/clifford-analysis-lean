/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.SmoothRemovableSingularity

/-!
# Derivative bounds near the origin from scaling

Clifford-free: on a finite-dimensional real normed space `E`, if `g(s z) = s^d H(s, z)` for
`s > 0`, `z ≠ 0`, with `H` smooth on `ℝ × (E ∖ 0)` and `g` smooth off `0`, then
`‖Dʲg(x)‖ ≤ M ‖x‖^{d−j}` for `0 < ‖x‖ ≤ 1`, `j ≤ d` (`exists_norm_iteratedFDeriv_le_of_smul_eq`).

## The argument

With `s = ‖x‖`, `y = x/s` on the unit sphere: `z ↦ g(s z)` has `j`-th derivative `sʲ Dʲg(x)` at `y`
(`iteratedFDeriv_comp_smul`), and near `y` it is `s^d H(s, ·)`, whose `j`-th derivative is at most
`s^d ‖DʲH(s, y)‖`, the partial derivative being `DʲH` composed with `z ↦ (0, z)`
(`norm_iteratedFDeriv_partial_le`). On the compact `[0, 1] × S` the continuous `‖DʲH‖` is bounded.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scaling the variable by `s ≠ 0`: `Dʲ(g(s ·))(y) = sʲ Dʲg(s y)`, `g` smooth off `0`. -/
theorem iteratedFDeriv_comp_smul {g : E → F} (hg : ContDiffOn ℝ ∞ g {0}ᶜ) {s : ℝ} (hs : s ≠ 0)
    {y : E} (hy : y ≠ 0) (j : ℕ) :
    iteratedFDeriv ℝ j (fun z => g (s • z)) y = s ^ j • iteratedFDeriv ℝ j g (s • y) := by
  set L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E with hL
  have hpre : L ⁻¹' ({0}ᶜ : Set E) = {0}ᶜ := by
    ext z
    simp [hL, hs]
  have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have h := L.iteratedFDerivWithin_comp_right hg hopen.uniqueDiffOn (by rw [hpre]; exact
    hopen.uniqueDiffOn) (x := y) (by simp [hL, hs, hy]) (i := j) (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_of_isOpen j hopen (by simpa using hy),
    iteratedFDerivWithin_of_isOpen j hopen (by simp [hL, hs, hy])] at h
  change iteratedFDeriv ℝ j (g ∘ L) y = _
  rw [h]
  ext v
  simp [hL, ContinuousMultilinearMap.map_smul_univ]

/-- The partial derivative in the second variable is at most the full one:
`‖Dʲ(H(s, ·))(y)‖ ≤ ‖DʲH(s, y)‖`, `H` smooth on an open `W ∋ (s, y)`. -/
theorem norm_iteratedFDeriv_partial_le {H : ℝ × E → F} {W : Set (ℝ × E)} (hW : IsOpen W)
    (hH : ContDiffOn ℝ ∞ H W) {s : ℝ} {y : E} (hsy : (s, y) ∈ W) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z => H (s, z)) y‖ ≤ ‖iteratedFDeriv ℝ j H (s, y)‖ := by
  set T : ℝ × E → F := fun w => H ((s, 0) + w) with hT
  set W' : Set (ℝ × E) := {w | (s, 0) + w ∈ W} with hW'
  have hW'o : IsOpen W' := hW.preimage (continuous_const.add continuous_id)
  have hT' : ContDiffOn ℝ ∞ T W' := hH.comp (contDiff_const.add contDiff_id).contDiffOn
    fun w hw => hw
  set L : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E with hL
  have hLy : L y ∈ W' := by simpa [hW', hL] using hsy
  have hpre : IsOpen (L ⁻¹' W') := hW'o.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hT' hW'o.uniqueDiffOn hpre.uniqueDiffOn hLy
    (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hpre (show y ∈ L ⁻¹' W' from hLy),
    iteratedFDerivWithin_of_isOpen j hW'o hLy, hT, iteratedFDeriv_comp_add_left] at h
  have hcomp : (fun z => H (s, z)) = T ∘ L := by
    funext z
    simp [hT, hL]
  rw [hcomp, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    simp [hL, Prod.norm_def]
  calc ‖iteratedFDeriv ℝ j H ((s, 0) + L y)‖ * ∏ _i : Fin j, ‖L‖
      ≤ ‖iteratedFDeriv ℝ j H ((s, 0) + L y)‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) hLn
    _ = ‖iteratedFDeriv ℝ j H (s, y)‖ := by simp [hL]

variable [FiniteDimensional ℝ E]

/-- **The scaling bound**: `g(s z) = s^d H(s, z)` for `s > 0`, `z ≠ 0`, with `H` smooth on
`ℝ × (E ∖ 0)` and `g` smooth off `0`, gives `‖Dʲg(x)‖ ≤ M ‖x‖^{d−j}` for `0 < ‖x‖ ≤ 1`, `j ≤ d`. -/
theorem exists_norm_iteratedFDeriv_le_of_smul_eq {H : ℝ × E → F}
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ {z | z ≠ 0})) {g : E → F} (hgs : ContDiffOn ℝ ∞ g {0}ᶜ)
    {d : ℕ} (hg : ∀ s : ℝ, 0 < s → ∀ z : E, z ≠ 0 → g (s • z) = s ^ d • H (s, z))
    (j : ℕ) (hj : j ≤ d) :
    ∃ M, ∀ x : E, x ≠ 0 → ‖x‖ ≤ 1 → ‖iteratedFDeriv ℝ j g x‖ ≤ M * ‖x‖ ^ (d - j) := by
  set W : Set (ℝ × E) := univ ×ˢ {z | z ≠ 0} with hWdef
  have hWo : IsOpen W := isOpen_univ.prod isOpen_compl_singleton
  set K : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : E) 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  have hKW : K ⊆ W := fun q hq => ⟨mem_univ _, by
    have := hq.2
    rw [mem_sphere_zero_iff_norm] at this
    exact fun h => by simp [h] at this⟩
  have hcont : ContinuousOn (fun q => ‖iteratedFDeriv ℝ j H q‖) K :=
    (((hH.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hWo.uniqueDiffOn).congr
      fun q hq => (iteratedFDerivWithin_of_isOpen j hWo hq).symm).norm).mono hKW
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨M, fun x hx hx1 => ?_⟩
  set s := ‖x‖ with hs
  have hs0 : 0 < s := norm_pos_iff.mpr hx
  set y := s⁻¹ • x with hy
  have hsy : s • y = x := by rw [hy, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have hy1 : ‖y‖ = 1 := by
    rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs0.ne']
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy1
  -- `z ↦ g(s z)` is `s^d H(s, ·)` near `y`
  have heq : (fun z => g (s • z)) =ᶠ[𝓝 y] fun z => s ^ d • H (s, z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with z hz
    exact hg s hs0 z hz
  have hsW : (s, y) ∈ W := ⟨mem_univ _, hy0⟩
  have hHs : ContDiffAt ℝ j (fun z => H (s, z)) y :=
    ((hH.contDiffAt (hWo.mem_nhds hsW)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)
  have h1 := iteratedFDeriv_comp_smul hgs hs0.ne' hy0 j
  have heq' : iteratedFDeriv ℝ j (fun z => g (s • z)) y =
      iteratedFDeriv ℝ j (fun z => s ^ d • H (s, z)) y :=
    (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq j).self_of_nhds
  rw [heq', iteratedFDeriv_const_smul_apply' hHs, hsy] at h1
  have h2 := norm_iteratedFDeriv_partial_le hWo hH hsW j
  have hbound : ‖iteratedFDeriv ℝ j H (s, y)‖ ≤ M := by
    have := hM (s, y) ⟨⟨hs0.le, hx1⟩, by rw [mem_sphere_zero_iff_norm]; exact hy1⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
  have hkey : s ^ j * ‖iteratedFDeriv ℝ j g x‖ ≤ s ^ d * M := by
    have := congrArg norm h1
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
      abs_of_pos hs0] at this
    rw [← this]
    exact mul_le_mul_of_nonneg_left (h2.trans hbound) (by positivity)
  have hsplit : s ^ d = s ^ j * s ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [hsplit, mul_assoc] at hkey
  have := le_of_mul_le_mul_left hkey (by positivity)
  linarith [mul_comm M (s ^ (d - j))]

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionAreolarMollification

/-!
# Painlevé's theorem in `ℍ` and Morera's theorem for `Dᵏ` with `f ∈ C_{k−1}`

**Painlevé's theorem across `x₀ = 0`** (`quaternion_painleve`): `g` continuous on an open `U ⊆ ℝ⁴`
and left monogenic of class `C¹` off the hyperplane `x₀ = 0` is smooth and left monogenic on `U`,
transported from `Cl_{0,4}` ([BDS82, 10.6], `Harmonic/Morera.lean`) as Morera's theorem is in
`FunctionTheory/Quaternion/QuaternionBoxFlux.lean`.

**[BraMor, Theorem 3.1]** with `f ∈ C_{k−1}(Ω)` (`quaternionDirac_iterate_eqOn_zero_iff_boxFlux_layer_of_sub_one`):
`f` is left `(k)`-monogenic iff `f ∈ C_{k−1}(Ω)` and `∫_{∂I} dσ ∑_{j<k} ((−1)ʲ/j!) x₀ʲ Dʲf = 0` for
every box `I ⊆ Ω`.

## The argument

The layer `F = ∑_{j<k} ((−x₀)ʲ/j!) Dʲf` is continuous with vanishing fluxes, hence smooth and left
monogenic (Morera). With `F'` the sum over `j < k − 1`, of class `C¹`, `T = F − F' = ((−x₀)^{k−1}/(k−1)!) g`,
`g = D^{k−1}f`, is of class `C¹`, so `g` is of class `C¹` off `x₀ = 0`, and there
`DT = −DF' = −((−x₀)^{k−2}/(k−2)!) g` (`quaternionDirac_layer_eq`) while the product rule gives
`DT = −((−x₀)^{k−2}/(k−2)!) g + ((−x₀)^{k−1}/(k−1)!) Dg`: so `Dg = 0` off `x₀ = 0`, and by Painlevé
on `Ω`. Proposition 3.2 then makes `f` left `(k)`-monogenic.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **Painlevé's theorem across `x₀ = 0`** [BDS82, 10.6]: `g` continuous on an open `U` and left
monogenic of class `C¹` off `x₀ = 0` is smooth and left monogenic on `U`. -/
theorem quaternion_painleve {U : Set (EuclideanPoint 4)} (hU : IsOpen U) {g : EuclideanPoint 4 → ℍ}
    (hg : ContinuousOn g U) (hg1 : ContDiffOn ℝ 1 g (U \ {y | y 0 = 0}))
    (hgD : EqOn (quaternionDirac g) 0 (U \ {y | y 0 = 0})) :
    ContDiffOn ℝ ∞ g U ∧ EqOn (quaternionDirac g) 0 U := by
  have hW : IsOpen (U \ {y : EuclideanPoint 4 | y 0 = 0}) :=
    hU.sdiff (isClosed_eq (continuous_apply 0) continuous_const)
  have hcU : ContinuousOn (cliffordCoordinates (quaternionVectorForm g)) U := by
    rw [cliffordCoordinates_quaternionVectorForm]
    exact quaternionVectorCoord.continuous.comp_continuousOn hg
  have hmW : SmoothMonogenicOnNhd (quaternionVectorForm g) (U \ {y | y 0 = 0}) :=
    smoothMonogenicOnNhd_of_boxFlux_eq_zero (n := 3) (by norm_num) hW (hcU.mono sdiff_subset)
      fun a b hab hsub => by
        rw [cliffordCoordinates_quaternionVectorForm,
          boxFlux_quaternionVectorCoord hab (hg.mono (hsub.trans sdiff_subset)),
          quaternionBoxFlux_eq_zero hab hW hsub hg1 hgD, map_zero]
  have hV := smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane (n := 3) (by norm_num)
    hU 0 0 hcU hmW
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hV
  rw [cliffordSmoothOn_iff, cliffordCoordinates_quaternionVectorForm] at hs
  have hgs : ContDiffOn ℝ ∞ g U :=
    (quaternionVectorCoordInv.contDiff.comp_contDiffOn hs).congr fun y _ => by
      simp [quaternionVectorCoordInv_apply]
  refine ⟨hgs, fun x hx => ?_⟩
  have hdiff : DifferentiableAt ℝ (fun y => 𝔈 3 (quaternionCorner (g y))) x := by
    have := ((quaternionCornerCoord.contDiff.comp_contDiffOn hgs).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    simpa [quaternionCornerCoord_apply] using this
  have h := smoothDirac_ckToVector (n := 3) hdiff
  rw [ckPointDirac_quaternionCorner] at h
  have h0 := hD hx
  change smoothDirac (fun y => ckToVector 3 (quaternionCorner (g y))) x = 0 at h0
  rw [h] at h0
  show quaternionDirac g x = 0
  apply quaternionCorner_injective
  rw [map_zero]
  exact ckVectorAlgHom_injective (by rw [map_zero]; exact h0)

/-- **[BraMor, Theorem 3.1]** with `f ∈ C_{k−1}(U)`: `f` is left `(k)`-monogenic in `U` iff
`f ∈ C_{k−1}(U)` and `∫_{∂I} dσ_x ∑_{j<k} ((−1)ʲ/j!) x₀ʲ Dʲf(x) = 0` for every box `I ⊆ U`. -/
theorem quaternionDirac_iterate_eqOn_zero_iff_boxFlux_layer_of_sub_one {k : ℕ} (hk : 0 < k)
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) {f : EuclideanPoint 4 → ℍ} :
    (ContDiffOn ℝ k f U ∧ EqOn (quaternionDirac^[k] f) 0 U) ↔
      ContDiffOn ℝ (k - 1 : ℕ) f U ∧ ∀ a b, a ≤ b → Icc a b ⊆ U →
        quaternionBoxFlux a b (fun x => ∑ j ∈ Finset.range k,
          ((-1 : ℝ) ^ j / (j.factorial : ℝ)) • ((x 0) ^ j • (quaternionDirac^[j] f) x)) = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨hf, hD⟩
    exact ⟨hf.of_le (by exact_mod_cast Nat.le_succ l),
      (quaternionDirac_iterate_eqOn_zero_iff_boxFlux_layer (by omega) hU hf).1 hD⟩
  rintro ⟨hf, hflux⟩
  have hform : (fun x => ∑ j ∈ Finset.range (l + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) •
      ((x 0) ^ j • (quaternionDirac^[j] f) x)) = fun u => ∑ j ∈ Finset.range (l + 1),
        ((-u 0) ^ j / (j.factorial : ℝ)) • (quaternionDirac^[j] f) u := by
    funext x
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, neg_pow]
    congr 1
    ring
  rw [hform] at hflux
  have hcj : ∀ j ≤ l, ContinuousOn (quaternionDirac^[j] f) U := fun j hj =>
    (contDiffOn_quaternionDirac_iterate (m := 0) j hU
      (hf.of_le (by exact_mod_cast (show 0 + j ≤ l by omega)))).continuousOn
  have hFc : ContinuousOn (fun u => ∑ j ∈ Finset.range (l + 1),
      ((-u 0) ^ j / (j.factorial : ℝ)) • (quaternionDirac^[j] f) u) U :=
    continuousOn_finsetSum _ fun j hj =>
      (by fun_prop : Continuous fun u : EuclideanPoint 4 =>
        (-u 0) ^ j / (j.factorial : ℝ)).continuousOn.smul
        (hcj j (by have := Finset.mem_range.1 hj; omega))
  obtain ⟨hFs, hFD⟩ := quaternion_morera hU hFc hflux
  -- `g = D^{k−1} f` is left monogenic
  have hgm : ContDiffOn ℝ ∞ (quaternionDirac^[l] f) U ∧
      EqOn (quaternionDirac (quaternionDirac^[l] f)) 0 U := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have he : (fun u => ∑ j ∈ Finset.range (0 + 1),
          ((-u 0) ^ j / (j.factorial : ℝ)) • (quaternionDirac^[j] f) u) = f := by
        funext u; simp
      rw [he] at hFs hFD
      exact ⟨hFs, hFD⟩
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    set g := quaternionDirac^[m + 1] f
    set F := fun u => ∑ j ∈ Finset.range (m + 1 + 1),
      ((-u 0) ^ j / (j.factorial : ℝ)) • (quaternionDirac^[j] f) u with hFdef
    set F' := fun u => ∑ j ∈ Finset.range (m + 1),
      ((-u 0) ^ j / (j.factorial : ℝ)) • (quaternionDirac^[j] f) u with hF'def
    set φ : ℝ → ℝ := fun t => axisPower (m + 1) (-t)
    have hF'1 : ContDiffOn ℝ 1 F' U :=
      ContDiffOn.sum fun j hj => ContDiffOn.smul
        (f := fun u : EuclideanPoint 4 => (-u 0) ^ j / (j.factorial : ℝ))
        (g := quaternionDirac^[j] f) (by fun_prop)
        (contDiffOn_quaternionDirac_iterate (m := 1) j hU
          (hf.of_le (by exact_mod_cast (show 1 + j ≤ m + 1 by
            have := Finset.mem_range.1 hj; omega))))
    have hT : ∀ u, φ (u 0) • g u = F u - F' u := fun u => by
      simp only [hFdef, hF'def, Finset.sum_range_succ _ (m + 1), add_sub_cancel_left, φ, axisPower]
      rfl
    have hT1 : ContDiffOn ℝ 1 (fun u => φ (u 0) • g u) U := by
      simp_rw [hT]
      exact (hFs.of_le (by simp)).sub hF'1
    set W := U \ {y : EuclideanPoint 4 | y 0 = 0}
    have hW : IsOpen W := hU.sdiff (isClosed_eq (continuous_apply 0) continuous_const)
    have hφ0 : ∀ y ∈ W, φ (y 0) ≠ 0 := fun y hy => by
      simp only [φ, axisPower]
      exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hy.2)) (by positivity)
    have hg1 : ContDiffOn ℝ 1 g W := by
      have hinv : ContDiffOn ℝ 1 (fun u : EuclideanPoint 4 => (φ (u 0))⁻¹) W :=
        ContDiffOn.inv (by simp only [φ, axisPower]; fun_prop) hφ0
      refine (hinv.smul (hT1.mono sdiff_subset)).congr fun y hy => ?_
      show g y = (φ (y 0))⁻¹ • (φ (y 0) • g y)
      rw [smul_smul, inv_mul_cancel₀ (hφ0 y hy), one_smul]
    have hgD : EqOn (quaternionDirac g) 0 W := fun y hy => by
      have hdg : DifferentiableAt ℝ g y :=
        (hg1.differentiableOn one_ne_zero y hy).differentiableAt (hW.mem_nhds hy)
      have hφd : HasDerivAt φ (axisPower m (-(y 0)) * (-1)) (y 0) :=
        (hasDerivAt_axisPower m (-(y 0))).comp (y 0) (hasDerivAt_neg (y 0))
      have h1 := quaternionDirac_smul_axis hφd hdg
      have hFd : DifferentiableAt ℝ F y :=
        ((hFs.of_le (by simp)).differentiableOn one_ne_zero y hy.1).differentiableAt
          (hU.mem_nhds hy.1)
      have hF'd : DifferentiableAt ℝ F' y :=
        (hF'1.differentiableOn one_ne_zero y hy.1).differentiableAt (hU.mem_nhds hy.1)
      have h2 : quaternionDirac (fun u => φ (u 0) • g u) y =
          quaternionDirac F y - quaternionDirac F' y := by
        rw [show (fun u => φ (u 0) • g u) = fun u => F u - F' u from funext hT]
        exact quaternionDirac_sub_apply hFd hF'd
      have hDF : quaternionDirac F y = 0 := hFD hy.1
      have hDF' := quaternionDirac_layer_eq (k := m) hU hf hy.1
      rw [h2, hDF, zero_sub] at h1
      change -(quaternionDirac F' y) = _ at h1
      rw [hDF'] at h1
      have hm : ((-y 0) ^ m / (m.factorial : ℝ)) = axisPower m (-(y 0)) := rfl
      rw [hm] at h1
      have h3 : φ (y 0) • quaternionDirac g y = 0 := by
        rw [mul_neg_one, neg_smul] at h1
        exact left_eq_add.1 h1
      exact (smul_eq_zero.1 h3).resolve_left (hφ0 y hy)
    exact quaternion_painleve hU (hcj (m + 1) le_rfl) hg1 hgD
  have hgflux : ∀ a b, a ≤ b → Icc a b ⊆ U → quaternionBoxFlux a b (quaternionDirac^[l] f) = 0 :=
    fun a b hab hsub => quaternionBoxFlux_eq_zero hab hU hsub (hgm.1.of_le (by simp)) hgm.2
  have := (quaternionDirac_iterate_eqOn_zero_iff_boxFlux (k := l + 1) (by omega) hU (f := f)).2
    ⟨by simpa using hf, by simpa using hgflux⟩
  exact this

end CliffordAnalysis

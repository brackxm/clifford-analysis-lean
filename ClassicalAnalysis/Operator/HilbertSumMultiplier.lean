/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Operator.InternalHilbertSum

/-!
# Bounded multipliers along an internal Hilbert sum

For an internal Hilbert sum `E = ⨁̂ᵢ Vᵢ` over `𝕜 = ℝ` or `ℂ` and bounded scalars `cᵢ`, the operator
`T_c x = ∑ᵢ cᵢ Pᵢ x` (`Pᵢ` the orthogonal projection onto `Vᵢ`):

* `hilbertSumMultiplier` — `T_c` as a continuous linear map, of norm at most `sup |cᵢ|`
  (`norm_hilbertSumMultiplier_apply_le`); `starProjection_hilbertSumMultiplier` —
  `Pⱼ T_c x = cⱼ Pⱼ x`; `hilbertSumMultiplier_of_mem` — `T_c v = cⱼ v` on `Vⱼ`;
* `hilbertSumMultiplier_mul`, `hilbertSumMultiplier_one`, `hilbertSumMultiplier_comm` —
  `T_c T_d = T_{cd}`, `T_1 = 1`, and the multipliers commute;
* `inner_hilbertSumMultiplier` — `⟪T_c x, y⟫ = ⟪x, T_{c̄} y⟫`;
* `continuousLinearMap_ext_of_isHilbertSum` — two continuous linear maps agreeing on every `Vᵢ`
  agree;
* `hilbertSumMultiplier_comp_of_starProjection` — a continuous linear map `U` sending each `Vᵢ`
  into the closed sum of the `Vⱼ` with `cⱼ = cᵢ` commutes with `T_c`.

The complex counterpart of the real functional calculus of
`ClassicalAnalysis/Operator/DiagonalFunctionalCalculus.lean`, for multipliers indexed by the pieces rather
than by an eigenvalue. Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace ClassicalAnalysis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {V : ι → Submodule 𝕜 E} [∀ i, (V i).HasOrthogonalProjection]

variable (hV : IsHilbertSum 𝕜 (fun i => V i) fun i => (V i).subtypeₗᵢ)
include hV

/-- **Two continuous linear maps agreeing on every `Vᵢ` agree.** -/
theorem continuousLinearMap_ext_of_isHilbertSum {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {S T : E →L[𝕜] F} (h : ∀ i, ∀ v ∈ V i, S v = T v) : S = T := by
  ext x
  have hx := hasSum_starProjection_of_isHilbertSum hV x
  exact (hx.mapL S).unique
    ((hx.mapL T).congr_fun fun i => h i _ (Submodule.starProjection_apply_mem _ _))

variable {c : ι → 𝕜} {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ C)
include hc

theorem summable_smul_starProjection (x : E) : Summable fun i => c i • (V i).starProjection x := by
  have hP := (hasSum_norm_sq_starProjection_of_isHilbertSum hV x).summable
  have h := (hV.OrthogonalFamily.summable_iff_norm_sq_summable fun i =>
    (⟨c i • (V i).starProjection x, Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)⟩ :
      V i)).2
    ((hP.mul_left (C ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun i => by
      show ‖c i • (V i).starProjection x‖ ^ 2 ≤ _
      rw [norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (by positivity))
  simpa using h

theorem hasSum_norm_sq_smul_starProjection (x : E) :
    HasSum (fun i => ‖c i‖ ^ 2 * ‖(V i).starProjection x‖ ^ 2)
      (‖∑' i, c i • (V i).starProjection x‖ ^ 2) := by
  have h := hasSum_norm_sq_starProjection_of_isHilbertSum hV (∑' i, c i • (V i).starProjection x)
  have hp : ∀ j, (V j).starProjection (∑' i, c i • (V i).starProjection x) =
      c j • (V j).starProjection x :=
    starProjection_eq_of_hasSum hV.OrthogonalFamily
      (fun i => Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
      (summable_smul_starProjection hV hc x).hasSum
  simpa only [hp, norm_smul, mul_pow] using h

theorem norm_tsum_smul_starProjection_le (x : E) :
    ‖∑' i, c i • (V i).starProjection x‖ ≤ max C 0 * ‖x‖ := by
  have h1 := hasSum_norm_sq_smul_starProjection hV hc x
  have h2 := (hasSum_norm_sq_starProjection_of_isHilbertSum hV x).mul_left (max C 0 ^ 2)
  have hle : ‖∑' i, c i • (V i).starProjection x‖ ^ 2 ≤ (max C 0 * ‖x‖) ^ 2 := by
    rw [mul_pow]
    exact hasSum_le (fun i => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((hc i).trans (le_max_left _ _)) 2) (by positivity)) h1 h2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hle

/-- **The multiplier** `T_c x = ∑ᵢ cᵢ Pᵢ x` of a bounded family `c`. -/
def hilbertSumMultiplier : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, c i • (V i).starProjection x
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact ((summable_smul_starProjection hV hc x).hasSum.add
          (summable_smul_starProjection hV hc y).hasSum).tsum_eq
      map_smul' := fun a x => by
        simp only [map_smul, RingHom.id_apply]
        rw [← ((summable_smul_starProjection hV hc x).hasSum.const_smul a).tsum_eq]
        exact tsum_congr fun i => smul_comm _ _ _ }
    (max C 0) (norm_tsum_smul_starProjection_le hV hc)

theorem hilbertSumMultiplier_apply (x : E) :
    hilbertSumMultiplier hV hc x = ∑' i, c i • (V i).starProjection x := rfl

theorem hasSum_hilbertSumMultiplier (x : E) :
    HasSum (fun i => c i • (V i).starProjection x) (hilbertSumMultiplier hV hc x) :=
  (summable_smul_starProjection hV hc x).hasSum

/-- **`Pⱼ T_c x = cⱼ Pⱼ x`**. -/
theorem starProjection_hilbertSumMultiplier (x : E) (j : ι) :
    (V j).starProjection (hilbertSumMultiplier hV hc x) = c j • (V j).starProjection x :=
  starProjection_eq_of_hasSum hV.OrthogonalFamily
    (fun _ => Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
    (hasSum_hilbertSumMultiplier hV hc x) j

/-- **`T_c v = cⱼ v`** on `Vⱼ`. -/
theorem hilbertSumMultiplier_of_mem {j : ι} {v : E} (hv : v ∈ V j) :
    hilbertSumMultiplier hV hc v = c j • v := by
  have hs := hasSum_single (f := fun i => c i • (V i).starProjection v) j fun i hij => by
    rw [(Submodule.starProjection_apply_eq_zero_iff _).2
      (orthogonalFamily_iff_pairwise.1 hV.OrthogonalFamily (Ne.symm hij) hv), smul_zero]
  simp only [Submodule.starProjection_eq_self_iff.2 hv] at hs
  exact (hasSum_hilbertSumMultiplier hV hc v).unique hs

theorem norm_hilbertSumMultiplier_apply_le (x : E) :
    ‖hilbertSumMultiplier hV hc x‖ ≤ max C 0 * ‖x‖ :=
  norm_tsum_smul_starProjection_le hV hc x

omit hc in
/-- `T_1 = 1`. -/
theorem hilbertSumMultiplier_one (h1 : ι → ‖(1 : 𝕜)‖ ≤ (1 : ℝ)) :
    hilbertSumMultiplier hV (c := fun _ => (1 : 𝕜)) h1 = ContinuousLinearMap.id 𝕜 E :=
  continuousLinearMap_ext_of_isHilbertSum hV fun i v hv => by
    rw [hilbertSumMultiplier_of_mem hV h1 hv, one_smul, ContinuousLinearMap.id_apply]

variable {d : ι → 𝕜} {D : ℝ} (hd : ∀ i, ‖d i‖ ≤ D)

/-- **`T_c T_d = T_{cd}`**. -/
theorem hilbertSumMultiplier_mul (hcd : ∀ i, ‖c i * d i‖ ≤ C * D) :
    (hilbertSumMultiplier hV hc).comp (hilbertSumMultiplier hV hd) =
      hilbertSumMultiplier hV (c := fun i => c i * d i) hcd :=
  continuousLinearMap_ext_of_isHilbertSum hV fun i v hv => by
    rw [ContinuousLinearMap.comp_apply, hilbertSumMultiplier_of_mem hV hd hv, map_smul,
      hilbertSumMultiplier_of_mem hV hc hv, hilbertSumMultiplier_of_mem hV hcd hv, smul_smul,
      mul_comm]

/-- The multipliers commute. -/
theorem hilbertSumMultiplier_comm :
    (hilbertSumMultiplier hV hc).comp (hilbertSumMultiplier hV hd) =
      (hilbertSumMultiplier hV hd).comp (hilbertSumMultiplier hV hc) :=
  continuousLinearMap_ext_of_isHilbertSum hV fun i v hv => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hilbertSumMultiplier_of_mem hV hd hv, map_smul, hilbertSumMultiplier_of_mem hV hc hv,
      map_smul, hilbertSumMultiplier_of_mem hV hd hv, smul_comm]

omit hd in
/-- **`⟪T_c x, y⟫ = ⟪x, T_{c̄} y⟫`**. -/
theorem inner_hilbertSumMultiplier (hc' : ∀ i, ‖starRingEnd 𝕜 (c i)‖ ≤ C) (x y : E) :
    inner 𝕜 (hilbertSumMultiplier hV hc x) y = inner 𝕜 x (hilbertSumMultiplier hV hc' y) := by
  have h1 := hasSum_inner_starProjection_of_isHilbertSum hV (hilbertSumMultiplier hV hc x) y
  have h2 := hasSum_inner_starProjection_of_isHilbertSum hV x (hilbertSumMultiplier hV hc' y)
  simp only [starProjection_hilbertSumMultiplier, inner_smul_left, inner_smul_right] at h1 h2
  exact h1.unique h2

/-- A continuous linear map `U` which sends each `Vᵢ` into the closed sum of the `Vⱼ` with
`cⱼ = cᵢ` commutes with `T_c`. -/
theorem hilbertSumMultiplier_comp_of_starProjection {U : E →L[𝕜] E}
    (hU : ∀ i, ∀ v ∈ V i, ∀ j, c j ≠ c i → (V j).starProjection (U v) = 0) :
    (hilbertSumMultiplier hV hc).comp U = U.comp (hilbertSumMultiplier hV hc) :=
  continuousLinearMap_ext_of_isHilbertSum hV fun i v hv => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hilbertSumMultiplier_of_mem hV hc hv, map_smul]
    refine (hasSum_hilbertSumMultiplier hV hc (U v)).unique ?_
    have h := (hasSum_starProjection_of_isHilbertSum hV (U v)).const_smul (c i)
    refine h.congr_fun fun j => ?_
    by_cases hj : c j = c i
    · rw [hj]
    · rw [hU i v hv j hj, smul_zero, smul_zero]

end ClassicalAnalysis

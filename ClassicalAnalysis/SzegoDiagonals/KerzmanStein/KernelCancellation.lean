/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialSurfaceMeasure

@[expose] public section

/-!
# Quantitative cancellation of a Kerzman--Stein type numerator

For a parametrization and its normal, the tangent contribution to the
Clifford numerator cancels.  This file gives a quantitative estimate with
explicit constants from bounds on the parametrization, the Lipschitz
constant of its derivative, and the normal.  The constants can therefore
be shared by a parameter family.

The actual radial family also satisfies the explicit chord comparison
proved at the end of the file.  The cancellation estimates do not assert
that the actual radial normals or their parameter derivatives satisfy all
the remaining uniform chart hypotheses.
-/

noncomputable section

open Set
open scoped Topology

namespace ClassicalAnalysis.SzegoDiagonals.ExistingKernelCancellation

variable {X E Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Subtracting a tangent chord removes the entire linear contribution to
the bilinear numerator. -/
theorem bilinear_numerator_eq_remainder (B : E →L[ℝ] E →L[ℝ] Z)
    (d a n₀ n₁ : E) (htangent : B a n₀ + B n₀ a = 0) :
    B d n₀ + B n₁ d =
      B (d - a) n₀ + B n₀ (d - a) + B (n₁ - n₀) d := by
  calc
    B d n₀ + B n₁ d =
        (B (d - a) n₀ + B n₀ (d - a) + B (n₁ - n₀) d) +
          (B a n₀ + B n₀ a) := by
      simp only [map_sub, sub_apply]
      abel
    _ = _ := by rw [htangent, add_zero]

/-- The numerator bound isolates the quadratic chord remainder and the
product of the normal difference with the chord. -/
theorem norm_bilinear_numerator_le_remainder (B : E →L[ℝ] E →L[ℝ] Z)
    (d a n₀ n₁ : E) (htangent : B a n₀ + B n₀ a = 0) :
    ‖B d n₀ + B n₁ d‖ ≤
      ‖B‖ * (2 * ‖n₀‖ * ‖d - a‖ + ‖n₁ - n₀‖ * ‖d‖) := by
  rw [bilinear_numerator_eq_remainder B d a n₀ n₁ htangent]
  calc
    ‖B (d - a) n₀ + B n₀ (d - a) + B (n₁ - n₀) d‖ ≤
        ‖B (d - a) n₀‖ + ‖B n₀ (d - a)‖ + ‖B (n₁ - n₀) d‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖B‖ * ‖d - a‖ * ‖n₀‖ + ‖B‖ * ‖n₀‖ * ‖d - a‖ +
        ‖B‖ * ‖n₁ - n₀‖ * ‖d‖ :=
      add_le_add (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)) (B.le_opNorm₂ _ _)
    _ = _ := by ring

/-- The cancellation may hold only after summing.  This is the form
needed by parameter derivatives of a product. -/
theorem bilinear_sum_numerator_eq_remainder {ι : Type*} (I : Finset ι)
    (B : E →L[ℝ] E →L[ℝ] Z) (d a n₀ n₁ : ι → E)
    (htangent : (∑ i ∈ I, (B (a i) (n₀ i) + B (n₀ i) (a i))) = 0) :
    (∑ i ∈ I, (B (d i) (n₀ i) + B (n₁ i) (d i))) =
      ∑ i ∈ I, (B (d i - a i) (n₀ i) + B (n₀ i) (d i - a i) +
        B (n₁ i - n₀ i) (d i)) := by
  calc
    (∑ i ∈ I, (B (d i) (n₀ i) + B (n₁ i) (d i))) =
        ∑ i ∈ I, ((B (d i - a i) (n₀ i) + B (n₀ i) (d i - a i) +
          B (n₁ i - n₀ i) (d i)) + (B (a i) (n₀ i) + B (n₀ i) (a i))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_sub, sub_apply]
      abel
    _ = _ := by rw [Finset.sum_add_distrib, htangent, add_zero]

theorem norm_bilinear_sum_numerator_le_remainder {ι : Type*} (I : Finset ι)
    (B : E →L[ℝ] E →L[ℝ] Z) (d a n₀ n₁ : ι → E)
    (htangent : (∑ i ∈ I, (B (a i) (n₀ i) + B (n₀ i) (a i))) = 0) :
    ‖∑ i ∈ I, (B (d i) (n₀ i) + B (n₁ i) (d i))‖ ≤
      ‖B‖ * ∑ i ∈ I, (2 * ‖n₀ i‖ * ‖d i - a i‖ + ‖n₁ i - n₀ i‖ * ‖d i‖) := by
  rw [bilinear_sum_numerator_eq_remainder I B d a n₀ n₁ htangent]
  calc
    ‖∑ i ∈ I, (B (d i - a i) (n₀ i) + B (n₀ i) (d i - a i) +
        B (n₁ i - n₀ i) (d i))‖ ≤
        ∑ i ∈ I, ‖B (d i - a i) (n₀ i) + B (n₀ i) (d i - a i) +
          B (n₁ i - n₀ i) (d i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, ‖B‖ * (2 * ‖n₀ i‖ * ‖d i - a i‖ +
        ‖n₁ i - n₀ i‖ * ‖d i‖) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖B (d i - a i) (n₀ i) + B (n₀ i) (d i - a i) + B (n₁ i - n₀ i) (d i)‖ ≤
            ‖B (d i - a i) (n₀ i)‖ + ‖B (n₀ i) (d i - a i)‖ +
              ‖B (n₁ i - n₀ i) (d i)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖B‖ * ‖d i - a i‖ * ‖n₀ i‖ + ‖B‖ * ‖n₀ i‖ * ‖d i - a i‖ +
            ‖B‖ * ‖n₁ i - n₀ i‖ * ‖d i‖ :=
          add_le_add (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
            (B.le_opNorm₂ _ _)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum I _ ‖B‖).symm

/-- A Lipschitz derivative gives a quadratic first-order Taylor remainder
on a convex chart.  The constant is deliberately non-sharp. -/
theorem norm_firstOrder_remainder_le {F : X → E} {F' : X → X →L[ℝ] E}
    {s : Set X} {u v : X} {H : ℝ} (hH : 0 ≤ H) (hs : Convex ℝ s)
    (hu : u ∈ s) (hv : v ∈ s)
    (hF : ∀ x ∈ s, HasFDerivWithinAt F (F' x) s x)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ‖F' x - F' y‖ ≤ H * ‖x - y‖) :
    ‖F u - F v - F' v (u - v)‖ ≤ H * ‖u - v‖ ^ 2 := by
  have hseg := hs.segment_subset hv hu
  have hderiv : ∀ x ∈ segment ℝ v u,
      HasFDerivWithinAt F (F' x) (segment ℝ v u) x :=
    fun x hx => (hF x (hseg hx)).mono hseg
  have hbound : ∀ x ∈ segment ℝ v u, ‖F' x - F' v‖ ≤ H * ‖u - v‖ := by
    intro x hx
    exact (hLip x (hseg hx) v hv).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) hH)
  calc
    ‖F u - F v - F' v (u - v)‖ ≤ (H * ‖u - v‖) * ‖u - v‖ :=
      (convex_segment v u).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        hderiv hbound (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)
    _ = _ := by ring

/-- Tangency forces the first spatial derivative of the numerator to
vanish on the diagonal. -/
theorem hasFDerivAt_numerator_zero (B : E →L[ℝ] E →L[ℝ] Z)
    {F N : X → E} {v : X} {F' N' : X →L[ℝ] E}
    (hF : HasFDerivAt F F' v) (hN : HasFDerivAt N N' v)
    (htangent : ∀ h, B (F' h) (N v) + B (N v) (F' h) = 0) :
    HasFDerivAt (fun u => B (F u - F v) (N v) + B (N u) (F u - F v))
      (0 : X →L[ℝ] Z) v := by
  have hleft := (B.hasFDerivAt.comp v (hF.sub_const (F v))).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (N v) v)
  have hright := (B.hasFDerivAt.comp v hN).clm_apply (hF.sub_const (F v))
  convert hleft.add hright using 1
  · rfl
  · ext h
    simpa using (htangent h).symm

/-- The first parameter derivative of the bilinear numerator, written
as the two pairs that occur in its Leibniz sum. -/
theorem fderiv_parameter_numerator_apply {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (B : E →L[ℝ] E →L[ℝ] Z) {F₀ F₁ N₀ N₁ : P → E} {t : P}
    {F₀' F₁' N₀' N₁' : P →L[ℝ] E}
    (hF₀ : HasFDerivAt F₀ F₀' t) (hF₁ : HasFDerivAt F₁ F₁' t)
    (hN₀ : HasFDerivAt N₀ N₀' t) (hN₁ : HasFDerivAt N₁ N₁' t) (h : P) :
    fderiv ℝ (fun s => B (F₁ s - F₀ s) (N₀ s) + B (N₁ s) (F₁ s - F₀ s)) t h =
      (B (F₁' h - F₀' h) (N₀ t) + B (N₁ t) (F₁' h - F₀' h)) +
        (B (F₁ t - F₀ t) (N₀' h) + B (N₁' h) (F₁ t - F₀ t)) := by
  have hleft := (B.hasFDerivAt.comp t (hF₁.sub hF₀)).clm_apply hN₀
  have hright := (B.hasFDerivAt.comp t hN₁).clm_apply (hF₁.sub hF₀)
  have hd := (hleft.add hright).fderiv
  simp only [Pi.add_def, Pi.sub_def, Function.comp_def] at hd
  rw [hd]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    sub_apply]
  abel

/-- Differentiating the tangent anticommutation identity yields the
summed cancellation required for the first parameter derivative. -/
theorem linearized_tangent_cancellation {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (B : E →L[ℝ] E →L[ℝ] Z) {V N : P → E} {t : P}
    {V' N' : P →L[ℝ] E} (hV : HasFDerivAt V V' t) (hN : HasFDerivAt N N' t)
    (htangent : ∀ᶠ s in 𝓝 t, B (V s) (N s) + B (N s) (V s) = 0) (h : P) :
    (B (V' h) (N t) + B (N t) (V' h)) +
      (B (V t) (N' h) + B (N' h) (V t)) = 0 := by
  have hleft := (B.hasFDerivAt.comp t hV).clm_apply hN
  have hright := (B.hasFDerivAt.comp t hN).clm_apply hV
  have he : (fun s => B (V s) (N s) + B (N s) (V s)) =ᶠ[𝓝 t] fun _ => (0 : Z) :=
    htangent
  have hd := (hleft.add hright).fderiv
  simp only [Pi.add_def, Function.comp_def] at hd
  rw [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply] at hd
  have hh := congrArg (fun L : P →L[ℝ] Z => L h) hd
  simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at hh
  linear_combination (norm := module) -hh

/-- Explicit quadratic cancellation on a convex chart, with constants
that can be chosen uniformly for a family of parametrizations. -/
theorem norm_numerator_le_quadratic (B : E →L[ℝ] E →L[ℝ] Z)
    {F N : X → E} {F' : X → X →L[ℝ] E} {s : Set X} {u v : X}
    {M H L N₀ : ℝ} (_hM : 0 ≤ M) (hH : 0 ≤ H) (hL : 0 ≤ L) (hN₀ : 0 ≤ N₀)
    (hs : Convex ℝ s) (hu : u ∈ s) (hv : v ∈ s)
    (hF : ∀ x ∈ s, HasFDerivWithinAt F (F' x) s x)
    (hFbound : ∀ x ∈ s, ‖F' x‖ ≤ M)
    (hFLip : ∀ x ∈ s, ∀ y ∈ s, ‖F' x - F' y‖ ≤ H * ‖x - y‖)
    (hNbound : ∀ x ∈ s, ‖N x‖ ≤ N₀)
    (hNLip : ∀ x ∈ s, ∀ y ∈ s, ‖N x - N y‖ ≤ L * ‖x - y‖)
    (htangent : ∀ x ∈ s, ∀ h, B (F' x h) (N x) + B (N x) (F' x h) = 0) :
    ‖B (F u - F v) (N v) + B (N u) (F u - F v)‖ ≤
      (‖B‖ * (2 * N₀ * H + L * M)) * ‖u - v‖ ^ 2 := by
  have hrem := norm_firstOrder_remainder_le hH hs hu hv hF hFLip
  have hchord : ‖F u - F v‖ ≤ M * ‖u - v‖ :=
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hFbound hv hu
  calc
    ‖B (F u - F v) (N v) + B (N u) (F u - F v)‖ ≤
        ‖B‖ * (2 * ‖N v‖ * ‖F u - F v - F' v (u - v)‖ +
          ‖N u - N v‖ * ‖F u - F v‖) :=
      norm_bilinear_numerator_le_remainder B _ _ _ _ (htangent v hv (u - v))
    _ ≤ ‖B‖ * (2 * N₀ * (H * ‖u - v‖ ^ 2) +
        (L * ‖u - v‖) * (M * ‖u - v‖)) := by
      gcongr
      · exact hNbound v hv
      · exact hNLip u hu v hv
    _ = _ := by ring

/-- Uniform quadratic cancellation for a finite Leibniz sum.  Only the
sum of its tangent terms is required to vanish; no such claim is made
for an individual parameter-derivative pair. -/
theorem norm_sum_numerator_le_quadratic {ι : Type*} (I : Finset ι)
    (B : E →L[ℝ] E →L[ℝ] Z)
    {F N : ι → X → E} {F' : ι → X → X →L[ℝ] E} {s : Set X} {u v : X}
    {M H L N₀ : ι → ℝ}
    (hM : ∀ i ∈ I, 0 ≤ M i) (hH : ∀ i ∈ I, 0 ≤ H i)
    (hL : ∀ i ∈ I, 0 ≤ L i) (hN₀ : ∀ i ∈ I, 0 ≤ N₀ i)
    (hs : Convex ℝ s) (hu : u ∈ s) (hv : v ∈ s)
    (hF : ∀ i ∈ I, ∀ x ∈ s, HasFDerivWithinAt (F i) (F' i x) s x)
    (hFbound : ∀ i ∈ I, ∀ x ∈ s, ‖F' i x‖ ≤ M i)
    (hFLip : ∀ i ∈ I, ∀ x ∈ s, ∀ y ∈ s, ‖F' i x - F' i y‖ ≤ H i * ‖x - y‖)
    (hNbound : ∀ i ∈ I, ∀ x ∈ s, ‖N i x‖ ≤ N₀ i)
    (hNLip : ∀ i ∈ I, ∀ x ∈ s, ∀ y ∈ s, ‖N i x - N i y‖ ≤ L i * ‖x - y‖)
    (htangent : ∀ x ∈ s, ∀ h,
      (∑ i ∈ I, (B (F' i x h) (N i x) + B (N i x) (F' i x h))) = 0) :
    ‖∑ i ∈ I, (B (F i u - F i v) (N i v) + B (N i u) (F i u - F i v))‖ ≤
      (‖B‖ * ∑ i ∈ I, (2 * N₀ i * H i + L i * M i)) * ‖u - v‖ ^ 2 := by
  calc
    ‖∑ i ∈ I, (B (F i u - F i v) (N i v) + B (N i u) (F i u - F i v))‖ ≤
        ‖B‖ * ∑ i ∈ I, (2 * ‖N i v‖ * ‖F i u - F i v - F' i v (u - v)‖ +
          ‖N i u - N i v‖ * ‖F i u - F i v‖) :=
      norm_bilinear_sum_numerator_le_remainder I B _ _ _ _ (htangent v hv (u - v))
    _ ≤ ‖B‖ * ∑ i ∈ I, ((2 * N₀ i * H i + L i * M i) * ‖u - v‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      apply Finset.sum_le_sum
      intro i hi
      have hMi := hM i hi
      have hHi := hH i hi
      have hLi := hL i hi
      have hN₀i := hN₀ i hi
      have hrem := norm_firstOrder_remainder_le hHi hs hu hv (hF i hi) (hFLip i hi)
      have hchord : ‖F i u - F i v‖ ≤ M i * ‖u - v‖ :=
        hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hF i hi) (hFbound i hi) hv hu
      calc
        2 * ‖N i v‖ * ‖F i u - F i v - F' i v (u - v)‖ +
            ‖N i u - N i v‖ * ‖F i u - F i v‖ ≤
            2 * N₀ i * (H i * ‖u - v‖ ^ 2) + (L i * ‖u - v‖) * (M i * ‖u - v‖) := by
          gcongr
          · exact hNbound i hi v hv
          · exact hNLip i hi u hu v hv
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul]; ring

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
/-- A quadratic numerator and a quantitative lower bound on the chord
give the usual weak-singularity power, with an explicit constant. -/
theorem norm_weighted_numerator_le_rpow {u v : X} {d : E} {z : Z}
    {a c C : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (_hC : 0 ≤ C) (huv : u ≠ v)
    (hchord : c * ‖u - v‖ ≤ ‖d‖) (hnum : ‖z‖ ≤ C * ‖u - v‖ ^ 2) (m : ℕ) :
    ‖(a * ‖d‖ ^ (-(m : ℝ))) • z‖ ≤
      (a * C * c ^ (-(m : ℝ))) * ‖u - v‖ ^ (2 - (m : ℝ)) := by
  have hdist : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hpow : ‖d‖ ^ (-(m : ℝ)) ≤ c ^ (-(m : ℝ)) * ‖u - v‖ ^ (-(m : ℝ)) := by
    calc
      ‖d‖ ^ (-(m : ℝ)) ≤ (c * ‖u - v‖) ^ (-(m : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc hdist) hchord
          (neg_nonpos.mpr (Nat.cast_nonneg m))
      _ = _ := Real.mul_rpow hc.le hdist.le
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ha (Real.rpow_nonneg (norm_nonneg _) _))]
  calc
    (a * ‖d‖ ^ (-(m : ℝ))) * ‖z‖ ≤
        (a * (c ^ (-(m : ℝ)) * ‖u - v‖ ^ (-(m : ℝ)))) *
          (C * ‖u - v‖ ^ 2) := by gcongr
    _ = (a * C * c ^ (-(m : ℝ))) *
        (‖u - v‖ ^ (-(m : ℝ)) * ‖u - v‖ ^ (2 : ℝ)) := by
      rw [Real.rpow_two]
      ring
    _ = _ := by rw [← Real.rpow_add hdist]; congr 2; ring

/-! ## Actual radial chord comparison -/

open ExistingRadialFamily

theorem radialMap_sub_eq {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x y : Ambient m) :
    (1 + P.radialIncrement t x) • x - (1 + P.radialIncrement t y) • y =
      (x - y) + (P.field t x - P.field t y) := by
  rw [P.field_eq_radialIncrement, P.field_eq_radialIncrement]
  simp only [add_smul, one_smul]
  abel

/-- The actual perturbation has a quantitative lower chord bound with
constant `1 - lipSum`; this is positive on the admissible parameter set. -/
theorem norm_radialMap_sub_lower {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x y : Ambient m) :
    (1 - (P.lipSum t : ℝ)) * ‖x - y‖ ≤
      ‖(1 + P.radialIncrement t x) • x - (1 + P.radialIncrement t y) • y‖ := by
  rw [radialMap_sub_eq]
  have hLip := (P.field_lipschitz t).dist_le_mul x y
  simp only [dist_eq_norm] at hLip
  have hreverse := norm_sub_norm_le (x - y) (-(P.field t x - P.field t y))
  simp only [norm_neg, sub_neg_eq_add] at hreverse
  nlinarith

theorem norm_radialMap_sub_upper {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x y : Ambient m) :
    ‖(1 + P.radialIncrement t x) • x - (1 + P.radialIncrement t y) • y‖ ≤
      (1 + (P.lipSum t : ℝ)) * ‖x - y‖ := by
  rw [radialMap_sub_eq]
  have hLip := (P.field_lipschitz t).dist_le_mul x y
  simp only [dist_eq_norm] at hLip
  have htriangle := norm_add_le (x - y) (P.field t x - P.field t y)
  nlinarith

end ClassicalAnalysis.SzegoDiagonals.ExistingKernelCancellation

/-! ## The chord comparison of the sampled sphere maps

The chord comparison of the radial family, restricted to the sampled sphere maps of the
localized families.
-/

open Set
open scoped Topology

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingKernelCancellation

open ClassicalAnalysis
open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialSurfaceMeasure
theorem norm_sphereMap_sub_lower (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (θ η : unitSphere m) :
    (1 - ((profiles m hm k).lipSum t : ℝ)) * ‖θ.1 - η.1‖ ≤
      ‖sphereMap m hm k t θ - sphereMap m hm k t η‖ :=
  norm_radialMap_sub_lower (profiles m hm k) t θ.1 η.1

theorem norm_sphereMap_sub_upper (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (θ η : unitSphere m) :
    ‖sphereMap m hm k t θ - sphereMap m hm k t η‖ ≤
      (1 + ((profiles m hm k).lipSum t : ℝ)) * ‖θ.1 - η.1‖ :=
  norm_radialMap_sub_upper (profiles m hm k) t θ.1 η.1

end ClassicalAnalysis.SzegoDiagonals.ExistingKernelCancellation

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.TeodorescuComponents
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The several complex variables Teodorescu identities and the planar Teodorescu operator

[BDeSLES12b, §§1, 5]. On `ℝ^{2n} ≅ ℂⁿ`, `zⱼ = xⱼ + iyⱼ`, for complex `f` of class `C¹` on an open `Ω`
and integrable there, read off the components `T_α[f]` of `Harmonic/TeodorescuComponents.lean`:

* `sum_fderiv_integral_complexKernel_smul` — `∑ⱼ ∂_{zⱼ} ∫_Ω (2/a_{2n})(zⱼ − wⱼ)/ρ^{2n} f dV = f` and
  its conjugate form, `−∑_α ∂_αT_α[f] = f` and `∂_αT_β[f] = ∂_βT_α[f]` recombined;
* `planarTeodorescu`, `dbar_planarTeodorescu` — the planar operator
  `T[u](z) = −(1/π) ∫_Ω u(ζ)/(ζ − z) dV` with `∂̄T[u] = u`, the case `n = 1`;
  `not_forall_dbar_planarTeodorescu_printed` — the printed constant `1/(2πi)` refuted;
* `not_forall_sphereArea_add_self_eq_two_pow_mul_pi` — the printed `a_{2n} = 2ⁿπ/(n − 1)!` refuted
  (`a_{2n} = 2πⁿ/(n − 1)!` is `sphereArea_add_self`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

namespace ClassicalAnalysis

/-- The printed `a_{2n} = 2ⁿπ/(n − 1)!` fails at `n = 2`, where `a₄ = 2π² ≠ 4π`. -/
theorem not_forall_sphereArea_add_self_eq_two_pow_mul_pi :
    ¬ ∀ n : ℕ, 0 < n → sphereArea (n + n) = 2 ^ n * Real.pi / (n - 1).factorial := by
  intro h
  have h2 := h 2 two_pos
  rw [sphereArea_add_self two_pos] at h2
  norm_num at h2
  nlinarith [Real.pi_gt_three]

/-! ## `a_{2n}` and the several complex variables identities -/

open Complex in
/-- The several complex variables identities with a sign `σ = ±1`:
`∑ⱼ ½(∂_{xⱼ} − σi∂_{yⱼ}) ∫_Ω (2/a_{2n})((xⱼ − ξⱼ) + σi(yⱼ − ηⱼ))/|x − y|^{2n} f(y) dV(y) = f(x)`. -/
theorem sum_fderiv_integral_complexKernel_smul {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {Ω : Set (EuclideanPoint (n + n))} (hΩ : IsOpen Ω) {f : EuclideanPoint (n + n) → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hfi : IntegrableOn f Ω) {x : EuclideanPoint (n + n)} (hx : x ∈ Ω) :
    ∑ j : Fin n, (2 : ℂ)⁻¹ * (fderiv ℝ (fun x' => ∫ y in Ω,
        ((2 / sphereArea (n + n) : ℝ) : ℂ) * (((x' - y) (Fin.castAdd n j) : ℂ) +
          σ * ((x' - y) (Fin.natAdd n j) : ℂ) * I) / ((euclideanNorm (x' - y) ^ (n + n) : ℝ) : ℂ) *
            f y) x (Pi.single (Fin.castAdd n j) 1) -
      σ * I * fderiv ℝ (fun x' => ∫ y in Ω,
        ((2 / sphereArea (n + n) : ℝ) : ℂ) * (((x' - y) (Fin.castAdd n j) : ℂ) +
          σ * ((x' - y) (Fin.natAdd n j) : ℂ) * I) / ((euclideanNorm (x' - y) ^ (n + n) : ℝ) : ℂ) *
            f y) x (Pi.single (Fin.natAdd n j) 1)) = f x := by
  have hm : 0 < n + n := by omega
  set T := fun α => teodorescuComp (n + n) Ω α f with hT
  have hG : ∀ j : Fin n, ∀ x' ∈ Ω, (∫ y in Ω, ((2 / sphereArea (n + n) : ℝ) : ℂ) *
      (((x' - y) (Fin.castAdd n j) : ℂ) + σ * ((x' - y) (Fin.natAdd n j) : ℂ) * I) /
        ((euclideanNorm (x' - y) ^ (n + n) : ℝ) : ℂ) * f y) =
      -2 * (T (Fin.castAdd n j) x' + σ * I * T (Fin.natAdd n j) x') := by
    intro j x' hx'
    have h1 := (differentiableAt_teodorescuComp_and_tendsto hm hΩ hf hfi hx' (Fin.castAdd n j)).1
    have h2 := (differentiableAt_teodorescuComp_and_tendsto hm hΩ hf hfi hx' (Fin.natAdd n j)).1
    simp only [hT, teodorescuComp_eq_integral hΩ.measurableSet]
    rw [← integral_const_mul, ← integral_add h1 (h2.const_mul _), ← integral_const_mul,
      ← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ω
    · simp only [indicator_of_mem hy, fundamentalSolutionComp_eq, Complex.real_smul]
      push_cast
      ring
    · simp [indicator_of_notMem hy]
  have hd : ∀ α, DifferentiableAt ℝ (T α) x := fun α =>
    (differentiableAt_teodorescuComp_and_tendsto hm hΩ hf hfi hx α).2.1
  have hGd : ∀ j : Fin n, ∀ v, fderiv ℝ (fun x' => ∫ y in Ω, ((2 / sphereArea (n + n) : ℝ) : ℂ) *
      (((x' - y) (Fin.castAdd n j) : ℂ) + σ * ((x' - y) (Fin.natAdd n j) : ℂ) * I) /
        ((euclideanNorm (x' - y) ^ (n + n) : ℝ) : ℂ) * f y) x v =
      -2 * (fderiv ℝ (T (Fin.castAdd n j)) x v + σ * I * fderiv ℝ (T (Fin.natAdd n j)) x v) := by
    intro j v
    have hEq := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) (hG j)
    have hH := (((hd (Fin.castAdd n j)).hasFDerivAt.add
      ((hd (Fin.natAdd n j)).hasFDerivAt.const_mul (σ * I))).const_mul (-2))
    rw [(hH.congr_of_eventuallyEq hEq).fderiv]
    simp [smul_eq_mul]
    ring
  have hsum := neg_sum_fderiv_teodorescuComp hm hΩ hf hfi hx
  rw [Fin.sum_univ_add] at hsum
  rw [← hsum, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hGd, hGd, fderiv_teodorescuComp_comm hm hΩ hf hfi hx (Fin.natAdd n j) (Fin.castAdd n j)]
  have hσI : ((σ : ℂ)) ^ 2 * I ^ 2 = -1 := by
    rw [I_sq, ← ofReal_pow, hσ]; simp
  simp only [hT]
  linear_combination (fderiv ℝ (teodorescuComp (n + n) Ω (Fin.natAdd n j) f) x
    (Pi.single (Fin.natAdd n j) 1)) * hσI

open Complex in
/-- **The planar Teodorescu operator** `T[u](x, y) = −(1/π) ∫_Ω u(ζ)/(ζ − z) dV(ξ, η)`,
`ζ = ξ + iη`, `z = x + iy`. -/
def planarTeodorescu (Ω : Set (EuclideanPoint 2)) (u : EuclideanPoint 2 → ℂ)
    (p : EuclideanPoint 2) : ℂ :=
  ∫ q in Ω, -((1 / Real.pi : ℝ) : ℂ) * (u q / ((q 0 + q 1 * I) - (p 0 + p 1 * I)))

open Complex in
/-- **`∂̄ T[u] = u`** in `Ω`, `∂̄ = ½(∂_x + i∂_y)`, for `u` of class `C¹` on an open `Ω ⊆ ℝ²` and
integrable there: the case `n = 1`, `σ = −1` of `sum_fderiv_integral_complexKernel_smul`, the kernel
`(2/a_2)(z − ζ)ᶜ/|z − ζ|² = −1/(π(ζ − z))`. -/
theorem dbar_planarTeodorescu {Ω : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω)
    {u : EuclideanPoint 2 → ℂ} (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω)
    {p : EuclideanPoint 2} (hp : p ∈ Ω) :
    (2 : ℂ)⁻¹ * (fderiv ℝ (planarTeodorescu Ω u) p (Pi.single 0 1) +
      I * fderiv ℝ (planarTeodorescu Ω u) p (Pi.single 1 1)) = u p := by
  have h := sum_fderiv_integral_complexKernel_smul (n := 1) one_pos (σ := -1) (by norm_num) hΩ hu
    hui hp
  have hfun : (fun x' => ∫ y in Ω, ((2 / sphereArea (1 + 1) : ℝ) : ℂ) *
      (((x' - y) (Fin.castAdd 1 (0 : Fin 1)) : ℂ) +
        ((-1 : ℝ) : ℂ) * ((x' - y) (Fin.natAdd 1 (0 : Fin 1)) : ℂ) * I) /
        ((euclideanNorm (x' - y) ^ (1 + 1) : ℝ) : ℂ) * u y) = planarTeodorescu Ω u := by
    funext x'
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have ha : sphereArea (1 + 1) = 2 * Real.pi := by simpa using sphereArea_add_self (k := 1) one_pos
    have hN : euclideanNorm (x' - y) ^ (1 + 1) = (x' 0 - y 0) ^ 2 + (x' 1 - y 1) ^ 2 := by
      rw [show (1 + 1 : ℕ) = 2 from rfl, sq_euclideanNorm, euclideanNormSq, Fin.sum_univ_two]
      rfl
    have hd : ((y 0 : ℂ) + y 1 * I) - (x' 0 + x' 1 * I) =
        -(((x' 0 - y 0 : ℝ) : ℂ) + ((x' 1 - y 1 : ℝ) : ℂ) * I) := by push_cast; ring
    simp only [show Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) from rfl,
      show Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) from rfl, Pi.sub_apply, ha, hN, hd]
    set a := x' 0 - y 0
    set b := x' 1 - y 1
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    by_cases h0 : (a : ℂ) + b * I = 0
    · have ha0 : a = 0 := by simpa using congrArg re h0
      have hb0 : b = 0 := by simpa using congrArg im h0
      simp [ha0, hb0]
    · have hab : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) = ((a : ℂ) + b * I) * ((a : ℂ) - b * I) := by
        push_cast; ring_nf; rw [I_sq]; ring
      have hab0 : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := by
        rw [hab]; refine mul_ne_zero h0 fun h => h0 ?_
        have h1 : a = 0 := by simpa using congrArg re h
        have h2 : b = 0 := by simpa using congrArg im h
        simp [h1, h2]
      rw [hab] at hab0 ⊢
      have h2 := right_ne_zero_of_mul hab0
      field_simp
      push_cast
      ring
  simp only [Fin.sum_univ_one] at h
  rw [hfun] at h
  rw [← h]
  push_cast
  ring_nf

/-! ## Printed forms refuted -/

open Complex in
/-- The printed planar operator `(1/2πi) ∫_Ω u(ζ)/(ζ − z) dV(ξ, η)` is not a right inverse of
`∂̄ = ½(∂_x + i∂_y)`: it is `(i/2) T[u]`, and for `u = 1` on the unit ball `∂̄` of it is `i/2 ≠ 1`. -/
theorem not_forall_dbar_planarTeodorescu_printed :
    ¬ ∀ (Ω : Set (EuclideanPoint 2)) (u : EuclideanPoint 2 → ℂ), IsOpen Ω → ContDiffOn ℝ 1 u Ω →
      IntegrableOn u Ω → ∀ p ∈ Ω,
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun p : EuclideanPoint 2 => ∫ q in Ω,
            1 / (2 * Real.pi * I) * (u q / ((q 0 + q 1 * I) - (p 0 + p 1 * I)))) p (Pi.single 0 1) +
          I * fderiv ℝ (fun p : EuclideanPoint 2 => ∫ q in Ω,
            1 / (2 * Real.pi * I) * (u q / ((q 0 + q 1 * I) - (p 0 + p 1 * I)))) p (Pi.single 1 1)) =
          u p := by
  intro h
  set Ω := ball (0 : EuclideanPoint 2) 1
  have hΩ : IsOpen Ω := isOpen_ball
  have hui : IntegrableOn (fun _ : EuclideanPoint 2 => (1 : ℂ)) Ω :=
    integrableOn_const measure_ball_lt_top.ne
  have hd := dbar_planarTeodorescu hΩ contDiffOn_const hui (mem_ball_self one_pos)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hfun : (fun p : EuclideanPoint 2 => ∫ q in Ω,
      1 / (2 * Real.pi * I) * ((1 : ℂ) / ((q 0 + q 1 * I) - (p 0 + p 1 * I)))) =
      fun p => I / 2 * planarTeodorescu Ω (fun _ => 1) p := by
    funext p
    rw [planarTeodorescu, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    push_cast
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hD : DifferentiableAt ℝ (planarTeodorescu Ω fun _ => (1 : ℂ)) 0 := by
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at hd
    simp at hd
  have h' := h Ω (fun _ => 1) hΩ contDiffOn_const hui 0 (mem_ball_self one_pos)
  have e : ∀ v, fderiv ℝ (fun p => I / 2 * planarTeodorescu Ω (fun _ => (1 : ℂ)) p) 0 v =
      I / 2 * fderiv ℝ (planarTeodorescu Ω fun _ => (1 : ℂ)) 0 v := fun v => by
    rw [fderiv_const_mul hD]; rfl
  rw [hfun, e, e] at h'
  have : I / 2 * ((2 : ℂ)⁻¹ * (fderiv ℝ (planarTeodorescu Ω fun _ => (1 : ℂ)) 0 (Pi.single 0 1) +
      I * fderiv ℝ (planarTeodorescu Ω fun _ => (1 : ℂ)) 0 (Pi.single 1 1))) = 1 := by
    linear_combination h'
  rw [hd] at this
  have := congrArg re this
  simp at this

end ClassicalAnalysis

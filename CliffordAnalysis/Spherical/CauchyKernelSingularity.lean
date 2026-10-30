/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.Inversion
public import CliffordAnalysis.Spherical.DiracSpherical
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Cauchy kernel at a boundary point is not square integrable

[BDS82, 24.9, p. 188]: for `a` on the unit sphere, `E(x − a)` is monogenic in the unit ball but not
square integrable there, `n ≥ 2`. Hence the Bergman space `ML²(B(0, 1))`, closed in `L²`, is not
closed in `M(B(0, 1))`.

## The argument

`|E(z)| ≥ c |z|^{1−n}` (`exists_le_norm_cliffordCoordinatesL2_cauchyKernel`), and the balls
`B((1 − 3rⱼ) a, rⱼ)`, `rⱼ = 2^{−j−2}`, are disjoint, inside `B(0, 1)`, with `2rⱼ < |x − a| < 4rⱼ` on
the `j`-th; there `|E(x − a)|² ≥ c² (4rⱼ)^{2−2n}`, and `(4rⱼ)^{2−2n} vol B(·, rⱼ) ≥ 4^{2−2n} vol B(0, 1)`
since `rⱼ^{2−n} ≥ 1`.

## Main results

* `not_integrableOn_sq_cliffordCoordinatesL2_cauchyKernel_sub` — `|E(x − a)|²` not integrable on the
  ball.
* `smoothDirac_comp_sub_const`, `smoothMonogenicAt_cauchyKernel_sub` — `D` commutes with translation;
  `E(· − a)` is monogenic off `a`.
* `monogenic_and_not_integrableOn_sq_cauchyKernel_sub` — **the counterexample of [BDS82, 24.9]**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `|E(z)| ≥ c |z|^{1−n}`, in coordinates: `w ↦ ι(w)` is injective (`ι(w)² = −|w|²`), hence
antilipschitz on the finite-dimensional `ℝⁿ`. -/
theorem exists_le_norm_cliffordCoordinatesL2_cauchyKernel :
    ∃ c > 0, ∀ z : 𝔼, z ≠ 0 →
      c * ‖z‖ ^ (1 - (n : ℝ)) ≤ ‖cliffordCoordinatesL2 (cauchyKernel n) z‖ := by
  set e := euclideanSpaceEquiv n
  set L : 𝔼 →ₗ[ℝ] EuclideanCliffordCoordinates n :=
    (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ
      e.toLinearMap
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have h1 : CliffordAlgebra.ι (euclideanQuadraticForm n) (e w) = 0 := by
      have : (euclideanCliffordCoordinateEquiv n) (CliffordAlgebra.ι (euclideanQuadraticForm n) (e w)) = 0 := hw
      simpa using this
    have h2 := ι_mul_ι_self_eq_neg_sq_euclideanNorm (e w)
    rw [h1, zero_mul, euclideanNorm_euclideanSpaceEquiv] at h2
    have h3 : ‖w‖ ^ 2 = 0 := by
      have := congrArg (euclideanCliffordCoordinateEquiv n) h2
      by_contra hne
      have h1ne : (1 : EuclideanCliffordAlgebra n) ≠ 0 := one_ne_zero
      have : (-(‖w‖ ^ 2)) • (1 : EuclideanCliffordAlgebra n) ≠ 0 :=
        smul_ne_zero (neg_ne_zero.2 hne) h1ne
      exact this h2.symm
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  obtain ⟨K, hK0, hK⟩ := L.exists_antilipschitzWith hker
  refine ⟨(K : ℝ)⁻¹, by positivity, fun z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hLz : ‖z‖ ≤ K * ‖L z‖ := by
    have := hK.le_mul_dist z 0
    simpa using this
  have hsq : euclideanNormSq (e z) = ‖z‖ ^ 2 := by
    rw [← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv]
  have hE : cliffordCoordinatesL2 (cauchyKernel n) z = (‖z‖ ^ n)⁻¹ • L z := by
    simp only [cliffordCoordinatesL2, cliffordCoordinates, cauchyKernel_eq_smul_ι, map_smul, L,
      LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    congr 1
    rw [show euclideanNormSq ((euclideanSpaceEquiv n) z) = ‖z‖ ^ 2 from hsq,
      ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖z‖ n,
      ← Real.rpow_neg (norm_nonneg _)]
    congr 1
    push_cast; ring
  rw [hE, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpow : ‖z‖ ^ (1 - (n : ℝ)) = ‖z‖ * (‖z‖ ^ n)⁻¹ := by
    rw [Real.rpow_sub hz0, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv]
  rw [hpow]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  calc (K : ℝ)⁻¹ * (‖z‖ * (‖z‖ ^ n)⁻¹) = (‖z‖ ^ n)⁻¹ * ((K : ℝ)⁻¹ * ‖z‖) := by ring
    _ ≤ (‖z‖ ^ n)⁻¹ * ‖L z‖ := by
        gcongr
        rw [inv_mul_le_iff₀ hKpos]; exact hLz

/-- **`|E(x − a)|²` is not integrable over the unit ball** for `|a| = 1`, `n ≥ 2`: on the disjoint balls
`B((1 − 3rⱼ) a, rⱼ) ⊆ B(0, 1)`, `rⱼ = 2^{−j−2}`, `|x − a| < 4rⱼ`, so each contributes at least a fixed
`δ > 0`, `(4rⱼ)^{2−2n} rⱼⁿ ≥ 4^{2−2n}`. -/
theorem not_integrableOn_sq_cliffordCoordinatesL2_cauchyKernel_sub (hn : 2 ≤ n) {a : 𝔼}
    (ha : ‖a‖ = 1) :
    ¬ IntegrableOn (fun x : 𝔼 => ‖cliffordCoordinatesL2 (cauchyKernel n) (x - a)‖ ^ 2) (ball 0 1) := by
  obtain ⟨c, hc0, hc⟩ := exists_le_norm_cliffordCoordinatesL2_cauchyKernel (n := n)
  intro hint
  set F := fun x : 𝔼 => ‖cliffordCoordinatesL2 (cauchyKernel n) (x - a)‖ ^ 2
  have hfin : ∫⁻ x in ball (0 : 𝔼) 1, ‖F x‖ₑ < ⊤ := hint.hasFiniteIntegral
  set r : ℕ → ℝ := fun j => (1 / 2) ^ (j + 2)
  have hr0 : ∀ j, 0 < r j := fun j => by positivity
  have hr1 : ∀ j, r j ≤ 1 / 4 := fun j => by
    simp only [r]
    calc (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  set B : ℕ → Set 𝔼 := fun j => ball ((1 - 3 * r j) • a) (r j)
  -- distances to `a` on `B j`
  have hdist : ∀ j, ∀ x ∈ B j, 2 * r j < ‖x - a‖ ∧ ‖x - a‖ < 4 * r j := fun j x hx => by
    have hx' : ‖x - (1 - 3 * r j) • a‖ < r j := by simpa [B, dist_eq_norm] using hx
    have hca : ‖(1 - 3 * r j) • a - a‖ = 3 * r j := by
      rw [show (1 - 3 * r j) • a - a = (-(3 * r j)) • a by rw [sub_smul, one_smul, neg_smul]; abel, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hr0 j]), ha, mul_one]
    constructor
    · have := norm_sub_norm_le ((1 - 3 * r j) • a - a) (x - a)
      rw [hca, show (1 - 3 * r j) • a - a - (x - a) = -(x - (1 - 3 * r j) • a) by abel, norm_neg] at this
      linarith
    · calc ‖x - a‖ = ‖(x - (1 - 3 * r j) • a) + ((1 - 3 * r j) • a - a)‖ := by congr 1; abel
        _ ≤ ‖x - (1 - 3 * r j) • a‖ + ‖(1 - 3 * r j) • a - a‖ := norm_add_le _ _
        _ < r j + 3 * r j := by rw [hca]; linarith
        _ = 4 * r j := by ring
  have hsub : (⋃ j, B j) ⊆ ball (0 : 𝔼) 1 := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    have hx' : ‖x - (1 - 3 * r j) • a‖ < r j := by simpa [B, dist_eq_norm] using hj
    rw [mem_ball_zero_iff]
    calc ‖x‖ ≤ ‖x - (1 - 3 * r j) • a‖ + ‖(1 - 3 * r j) • a‖ := norm_le_norm_sub_add _ _
      _ < r j + (1 - 3 * r j) := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [hr1 j]), ha, mul_one]; linarith
      _ ≤ 1 := by linarith [hr0 j]
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have hrj : 2 * r j ≤ r i := by
        simp only [r]
        have : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ (i + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h3 : (1 / 2 : ℝ) ^ (i + 3) = (1 / 2) ^ (i + 2) * (1 / 2) := pow_succ _ _
        linarith
      linarith [(hdist i x hxi).1, (hdist j x hxj).2]
    · have hri : 2 * r i ≤ r j := by
        simp only [r]
        have : (1 / 2 : ℝ) ^ (i + 2) ≤ (1 / 2) ^ (j + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h3 : (1 / 2 : ℝ) ^ (j + 3) = (1 / 2) ^ (j + 2) * (1 / 2) := pow_succ _ _
        linarith
      linarith [(hdist j x hxj).1, (hdist i x hxi).2]
  -- the lower bound on each ball
  have hn2 : (2 : ℝ) - 2 * n ≤ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set δ : ENNReal := ENNReal.ofReal (c ^ 2 * 4 ^ (2 - 2 * (n : ℝ))) * volume (ball (0 : 𝔼) 1)
  have hδ : δ ≠ 0 := by
    refine mul_ne_zero ?_ (measure_ball_pos volume 0 one_pos).ne'
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hball : ∀ j, δ ≤ ∫⁻ x in B j, ‖F x‖ₑ := fun j => by
    have hpt : ∀ x ∈ B j, ENNReal.ofReal (c ^ 2 * (4 * r j) ^ (2 - 2 * (n : ℝ))) ≤ ‖F x‖ₑ :=
      fun x hx => by
        obtain ⟨h2, h4⟩ := hdist j x hx
        have hxa : x - a ≠ 0 := by intro h; rw [h, norm_zero] at h2; linarith [hr0 j]
        have hlow := hc (x - a) hxa
        have hFx : F x = ‖cliffordCoordinatesL2 (cauchyKernel n) (x - a)‖ ^ 2 := rfl
        rw [Real.enorm_eq_ofReal (by positivity), hFx]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : 0 < ‖x - a‖ := by linarith [hr0 j]
        have hA : (4 * r j) ^ (2 - 2 * (n : ℝ)) ≤ ‖x - a‖ ^ (2 - 2 * (n : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos h4.le hn2
        have hB : ‖x - a‖ ^ (2 - 2 * (n : ℝ)) = (‖x - a‖ ^ (1 - (n : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast (‖x - a‖ ^ (1 - (n : ℝ))) 2, ← Real.rpow_mul hpos.le]
          congr 1; push_cast; ring
        calc c ^ 2 * (4 * r j) ^ (2 - 2 * (n : ℝ)) ≤ c ^ 2 * (‖x - a‖ ^ (1 - (n : ℝ))) ^ 2 := by
              rw [← hB]; gcongr
          _ = (c * ‖x - a‖ ^ (1 - (n : ℝ))) ^ 2 := by ring
          _ ≤ ‖cliffordCoordinatesL2 (cauchyKernel n) (x - a)‖ ^ 2 := by
              gcongr
    refine le_trans ?_ (setLIntegral_mono' measurableSet_ball hpt)
    rw [setLIntegral_const, Measure.addHaar_ball _ _ (hr0 j).le, finrank_euclideanSpace, Fintype.card_fin,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr ?_ * _
    refine ENNReal.ofReal_le_ofReal ?_
    have hr' : (4 * r j) ^ (2 - 2 * (n : ℝ)) * r j ^ n = 4 ^ (2 - 2 * (n : ℝ)) * r j ^ (2 - (n : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (hr0 j).le, mul_assoc, ← Real.rpow_natCast (r j) n,
        ← Real.rpow_add (hr0 j)]
      congr 2
      ring
    have h1 : 1 ≤ r j ^ (2 - (n : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hr0 j) (by linarith [hr1 j]) (by linarith)
    calc c ^ 2 * 4 ^ (2 - 2 * (n : ℝ)) = c ^ 2 * 4 ^ (2 - 2 * (n : ℝ)) * 1 := by ring
      _ ≤ c ^ 2 * 4 ^ (2 - 2 * (n : ℝ)) * r j ^ (2 - (n : ℝ)) := by gcongr
      _ = c ^ 2 * (4 * r j) ^ (2 - 2 * (n : ℝ)) * r j ^ n := by rw [mul_assoc (c ^ 2) _ (r j ^ n), hr', mul_assoc]
  -- summing
  have htop : ∫⁻ x in ⋃ j, B j, ‖F x‖ₑ = ⊤ := by
    rw [lintegral_iUnion (fun j => measurableSet_ball) hdisj]
    exact eq_top_mono (ENNReal.tsum_le_tsum hball) (ENNReal.tsum_const_eq_top_of_ne_zero hδ)
  exact absurd (lt_of_le_of_lt (htop ▸ lintegral_mono_set hsub) hfin) (lt_irrefl _)

/-- `∂ᵢ` commutes with translation. -/
theorem smoothPartial_comp_sub_const (i : Fin n) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (a x : EuclideanPoint n) :
    smoothPartial i (fun y => f (y - a)) x = smoothPartial i f (x - a) := by
  unfold smoothPartial
  congr 1
  funext s
  have hupd : ∀ t, Function.update x i t - a = Function.update (x - a) i (t - a i) := fun t => by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  simp only [hupd]
  rw [deriv_comp_sub_const (f := fun t => euclideanCliffordCoordinateEquiv n
    (f (Function.update (x - a) i t)) s)]
  rfl

/-- `D` commutes with translation. -/
theorem smoothDirac_comp_sub_const (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (a x : EuclideanPoint n) :
    smoothDirac (fun y => f (y - a)) x = smoothDirac f (x - a) := by
  simp only [smoothDirac, smoothPartial_comp_sub_const]

/-- `E(· − a)` is monogenic off `a`. -/
theorem smoothMonogenicAt_cauchyKernel_sub {a x : EuclideanPoint n} (hx : x ≠ a) :
    SmoothMonogenicAt (fun y => cauchyKernel n (y - a)) x := by
  have hx' : x - a ≠ 0 := sub_ne_zero.2 hx
  refine ⟨?_, ?_⟩
  · have h := cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hx')
    have hc : cliffordCoordinates (fun y => cauchyKernel n (y - a)) =
        fun y => cliffordCoordinates (cauchyKernel n) (y - a) := rfl
    rw [cliffordSmoothAt_iff, hc]
    exact h.comp (g := cliffordCoordinates (cauchyKernel n)) (f := fun y => y - a) x
      ((contDiff_id.sub contDiff_const).contDiffAt)
  · rw [smoothDirac_comp_sub_const, smoothDirac_cauchyKernel hx']

/-- **`E(x − a)`, `|a| = 1`, is monogenic in the unit ball but not square integrable there**
[BDS82, 24.9, p. 188], `n ≥ 2`: so the Bergman space is not closed in the monogenic functions of the
ball for locally uniform convergence, `E(x − a)` being such a limit of inner spherical monogenics
(its Taylor series). -/
theorem monogenic_and_not_integrableOn_sq_cauchyKernel_sub (hn : 2 ≤ n) {a : 𝔼} (ha : ‖a‖ = 1) :
    SmoothMonogenicOnNhd (fun y => cauchyKernel n (y - euclideanSpaceEquiv n a))
      {y | euclideanNorm y < 1} ∧
      ¬ IntegrableOn (fun x : 𝔼 => ‖cliffordCoordinatesL2
        (fun y => cauchyKernel n (y - euclideanSpaceEquiv n a)) x‖ ^ 2) (ball 0 1) := by
  refine ⟨fun x hx => smoothMonogenicAt_cauchyKernel_sub ?_, ?_⟩
  · intro h
    rw [h] at hx
    simp [euclideanNorm_euclideanSpaceEquiv, ha] at hx
  · have heq : (fun x : 𝔼 => ‖cliffordCoordinatesL2
        (fun y => cauchyKernel n (y - euclideanSpaceEquiv n a)) x‖ ^ 2) =
        fun x => ‖cliffordCoordinatesL2 (cauchyKernel n) (x - a)‖ ^ 2 := by
      funext x
      simp [cliffordCoordinatesL2, cliffordCoordinates, map_sub]
    rw [heq]
    exact not_integrableOn_sq_cliffordCoordinatesL2_cauchyKernel_sub hn ha

end CliffordAnalysis

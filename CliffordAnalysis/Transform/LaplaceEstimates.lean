/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceOrientation
public import CliffordAnalysis.Transform.FourierPaleyWienerExistence

/-!
# The estimates of the generalized Laplace transform

[BDS82, 31.3, p. 254; 31.4, pp. 254–255; 31.5, pp. 255–256]. For `φ` a test function (smooth,
compact support) vanishing in `B̄(0, R)`, `R > 0`, the upper and lower Laplace transforms `L₊φ`,
`L₋φ` of `Transform/Laplace.lean`, the left monogenic counterparts of the source's right
monogenic `φL⁻¹` on `x₀ > 0` and `x₀ < 0`, satisfy, `n ≥ 1`,

`|x^β ∂^α (L₊φ)_s(x)| ≤ C e^{(ε − R)|x₀|}` on `x₀ ≥ 0`,
`|x^β ∂^α (L₋φ)_s(x)| ≤ C e^{(ε − R)|x₀|}` on `x₀ ≤ 0`
(`exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceUpper_le`,
`exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceLower_le`),

Lemma 31.3, for every multi-index `β ∈ ℕⁿ`, list of directions (for `∂^α`, `α ∈ ℕ^{n+1}`),
coordinate `s` and `ε > 0`. The boundary values `L₊φ(0, ·)` and `L₋φ(0, ·)` lie in
`S_(r)(ℝⁿ; A)`, their difference is `Fφ` (`cliffordLaplace_boundaryValues`), and they are reached
in the seminorms of `S_(r)` with rate `|x₀|`:
`|x^β (∂^α (L±φ)_s(x₀, x) − ∂^α (L±φ)_s(0, x))| ≤ C |x₀|` for `0 ≤ ±x₀ ≤ 1`
(`exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceUpper_sub_le`,
`exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceLower_sub_le`), Proposition 31.4.

For the converse, Lemma 31.5, on the Fourier side: if `f` is left monogenic on `x₀ > 0` with
`|x^β ∂^α f(x)| ≤ C e^{(ε − R) x₀}` for `0 < ε < R`, then for a continuous `b` vanishing in
`B̄(0, R)`, `F⁻¹(f(x₀, ·))(t) = e^{−|t| x₀} b(t)` and `f(x₀, ·) = F(e^{−|t| x₀} b)` for every
`x₀ > 0` (`exists_boundaryFourierInv_slice_eq_of_monogenic_pos`), and likewise on `x₀ < 0` with
`e^{|t| x₀}` (`exists_boundaryFourierInv_slice_eq_of_monogenic_neg`): `f` is the damped Fourier
transform of a function vanishing in the ball, the shape of `L±` in
`cliffordLaplaceUpper_eq_boundaryFourier`.

## The argument

`L₊φ(x₀, x) = F(e^{−|t| x₀} P₊φ)(x)` (`Transform/LaplaceOrientation.lean`) with `P₊φ` again a test
function vanishing in `B̄(0, R)` (`contDiff_orientationUpper`, `orientationUpper_eq_zero_of_le`).
The decay of `F` on `ℝⁿ` with its constant (`prod_abs_mul_norm_boundaryFourier_le_integral`)
reduces the weights to `∫ ‖D^k (e^{−|t| x₀} P₊φ)‖ = O((1 + |x₀|)ᵏ e^{−R x₀})` on `x₀ ≥ −1`, by
Leibniz and Faà di Bruno off the origin with the derivatives of `|t|` bounded on the support
(`exists_integral_norm_iteratedFDeriv_exp_smul_le`); the polynomial costs the `ε`. The source omits
the proof of 31.3 ("straightforward estimates"); here `∂^α` comes from the interior estimates of
the harmonic coordinates of the entire `L₊φ` on balls of radius `1`, as for 30.10. Proposition 31.4
is the source's mean value argument. For 31.5, not the source's Cauchy theorem and Liouville, but
the equation of `Transform/FourierPaleyWienerExistence.lean` on the half-space: for fixed `t`,
`H(x₀) = F⁻¹(f(x₀, ·))(t)` solves `H'' = |t|² H` on `x₀ > 0`; the decay forces `H' = −|t| H`, so
`H(x₀) = e^{−|t|(x₀ − 1)} H(1)` (`eq_exp_smul_of_hasDerivAt_sq_of_pos`), and `H(1) = 0` for
`|t| < R` (`eq_zero_of_exp_mul_norm_le`), for `|t| = R` by continuity.

Not formalized here: `φ` in `S_(1)(ℝⁿ; A)` rather than a test function in 31.3–31.4 (`L±φ` are then
defined only on their half-spaces); for `u` continuous and integrable, the bound with `α = β = 0`
and the pointwise jump are in `Transform/LaplaceBoundaryValues.lean`. In 31.5 the orientation
relations `b = P₊(b − c)`, `c = −P₋(b − c)` and the source's conclusion `f = φL⁻¹`, `φ = b − c`, are
`Transform/LaplaceConverse.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff Nat
open InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "𝕖₀" =>
  (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))

/-! ## Smoothness off the origin -/

@[deprecated (since := "2026-11-18")] alias continuous_euclideanAbs := continuous_euclideanNorm

@[deprecated (since := "2026-11-18")] alias contDiffAt_euclideanAbs := contDiffAt_euclideanNorm

@[deprecated (since := "2026-11-18")] alias contDiffOn_euclideanAbs := contDiffOn_euclideanNorm

/-- `a • w` is smooth for `a` smooth off the origin and `w` smooth and vanishing near it. -/
theorem contDiff_smul_of_contDiffOn_ne_zero {a : EuclideanPoint n → ℝ}
    (ha : ContDiffOn ℝ ∞ a {t | t ≠ 0}) {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) (h0 : (0 : EuclideanPoint n) ∉ tsupport w) :
    ContDiff ℝ ∞ fun t => a t • w t := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases ht : t = 0
  · subst ht
    refine (contDiffAt_const (c := (0 : EuclideanCliffordCoordinates n))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds h0] with s hs
    rw [image_eq_zero_of_notMem_tsupport hs, smul_zero]
  · exact (ha.contDiffAt (isOpen_ne.mem_nhds ht)).smul hw.contDiffAt

/-- **`Ωφ` is a test function** for `φ` a test function vanishing near the origin. -/
theorem contDiff_orientationOp {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u) :
    ContDiff ℝ ∞ (orientationOp u) := by
  obtain ⟨hK, hK0, hKz⟩ := orientationOp_support huc h0
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases ht : t = 0
  · subst ht
    refine (contDiffAt_const (c := (0 : EuclideanCliffordCoordinates n))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hK0] with s hs
    exact hKz s hs
  · have hs : ContDiff ℝ ∞ fun t : EuclideanPoint n => ∑ j, t j • u (reflectBefore j t) :=
      ContDiff.sum fun j _ => (contDiff_apply ℝ (fun _ => ℝ) j).smul (hu.comp (contDiff_coordReflect _))
    exact ((contDiffAt_euclideanNorm ht).inv (euclideanNorm_ne_zero ht)).smul hs.contDiffAt

theorem contDiff_orientationUpper {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u) :
    ContDiff ℝ ∞ (orientationUpper u) := by
  show ContDiff ℝ ∞ fun t => (1 / 2 : ℝ) • (u t - orientationOp u t)
  exact (hu.sub (contDiff_orientationOp hu huc h0)).const_smul _

theorem contDiff_orientationLower {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u) :
    ContDiff ℝ ∞ (orientationLower u) := by
  show ContDiff ℝ ∞ fun t => (1 / 2 : ℝ) • (u t + orientationOp u t)
  exact (hu.add (contDiff_orientationOp hu huc h0)).const_smul _

/-! ## Vanishing in a ball -/

section Ball

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `Ωφ` vanishes in `B̄(0, R)` with `φ`. -/
theorem orientationOp_eq_zero_of_le {u : EuclideanPoint n → V} {R : ℝ}
    (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) {t : EuclideanPoint n} (ht : euclideanNorm t ≤ R) :
    orientationOp u t = 0 := by
  simp only [orientationOp]
  rw [Finset.sum_eq_zero fun j _ => by
    rw [hR _ (by rwa [euclideanNorm_reflectBefore]), smul_zero], smul_zero]

theorem orientationUpper_eq_zero_of_le {u : EuclideanPoint n → V} {R : ℝ}
    (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) {t : EuclideanPoint n} (ht : euclideanNorm t ≤ R) :
    orientationUpper u t = 0 := by
  simp [orientationUpper, hR t ht, orientationOp_eq_zero_of_le hR ht]

theorem orientationLower_eq_zero_of_le {u : EuclideanPoint n → V} {R : ℝ}
    (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) {t : EuclideanPoint n} (ht : euclideanNorm t ≤ R) :
    orientationLower u t = 0 := by
  simp [orientationLower, hR t ht, orientationOp_eq_zero_of_le hR ht]

end Ball

/-- A function vanishing in `B̄(0, R)` has its support in `|t| ≥ R`. -/
theorem le_euclideanNorm_of_mem_tsupport {W : Type*} [Zero W] {w : EuclideanPoint n → W} {R : ℝ}
    (hR : ∀ t, euclideanNorm t ≤ R → w t = 0) {t : EuclideanPoint n} (ht : t ∈ tsupport w) :
    R ≤ euclideanNorm t := by
  have hcl : IsClosed {t : EuclideanPoint n | R ≤ euclideanNorm t} :=
    isClosed_le continuous_const continuous_euclideanNorm
  refine closure_minimal (fun s hs => ?_) hcl ht
  by_contra h
  exact hs (hR s (not_le.1 h).le)

@[deprecated (since := "2026-11-18")] alias le_euclideanAbs_of_mem_tsupport :=
  le_euclideanNorm_of_mem_tsupport

theorem zero_notMem_tsupport_of_le {W : Type*} [Zero W] {w : EuclideanPoint n → W} {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ t, euclideanNorm t ≤ R → w t = 0) :
    (0 : EuclideanPoint n) ∉ tsupport w := fun h => by
  have := le_euclideanNorm_of_mem_tsupport hR h
  simp [euclideanNorm, euclideanNormSq] at this
  linarith

/-! ## The derivatives of the damped functions `e^{−|t| y} w(t)` -/

/-- The iterated derivatives of `|t|` are bounded on a compact set avoiding the origin. -/
theorem exists_norm_iteratedFDerivWithin_euclideanNorm_le {K : Set (EuclideanPoint n)}
    (hK : IsCompact K) (h0 : (0 : EuclideanPoint n) ∉ K) (k : ℕ) :
    ∃ D, 1 ≤ D ∧ ∀ t ∈ K, ∀ i, 1 ≤ i → i ≤ k →
      ‖iteratedFDerivWithin ℝ i (euclideanNorm (n := n)) {t | t ≠ 0} t‖ ≤ D ^ i := by
  have hU : UniqueDiffOn ℝ {t : EuclideanPoint n | t ≠ 0} := isOpen_ne.uniqueDiffOn
  have hKU : K ⊆ {t | t ≠ 0} := fun t ht h => h0 (h ▸ ht)
  choose C hC using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((contDiffOn_euclideanNorm.continuousOn_iteratedFDerivWithin (m := i)
      (by exact_mod_cast le_top) hU).mono hKU)
  have hS : 0 ≤ ∑ i ∈ Finset.range (k + 1), |C i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), |C i|, by linarith, fun t ht i hi hik => ?_⟩
  calc ‖iteratedFDerivWithin ℝ i (euclideanNorm (n := n)) {t | t ≠ 0} t‖ ≤ |C i| :=
        (hC i t ht).trans (le_abs_self _)
    _ ≤ 1 + ∑ i ∈ Finset.range (k + 1), |C i| := by
        have := Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
        linarith
    _ ≤ (1 + ∑ i ∈ Finset.range (k + 1), |C i|) ^ i := le_self_pow₀ (by linarith) (by omega)

@[deprecated (since := "2026-11-18")] alias exists_norm_iteratedFDerivWithin_euclideanAbs_le :=
  exists_norm_iteratedFDerivWithin_euclideanNorm_le

/-- **The integrals of the derivatives of `e^{−|t| y} w(t)`** are `O((1 + |y|)ᵏ e^{−R y})` on
`y ≥ −1`, for `w` a test function vanishing in `B̄(0, R)`, `R > 0`. -/
theorem exists_integral_norm_iteratedFDeriv_exp_smul_le
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ t, euclideanNorm t ≤ R → w t = 0) (k : ℕ) :
    ∃ K, ∀ y : ℝ, -1 ≤ y → ∫ t, ‖iteratedFDeriv ℝ k
      (fun t => Real.exp (-(euclideanNorm t * y)) • w t) t‖ ≤
        K * (1 + |y|) ^ k * Real.exp (-(R * y)) := by
  have hRt : ∀ t ∈ tsupport w, R ≤ euclideanNorm t := fun t ht =>
    le_euclideanNorm_of_mem_tsupport hR ht
  have h0 : (0 : EuclideanPoint n) ∉ tsupport w := zero_notMem_tsupport_of_le hR0 hR
  obtain ⟨D, hD1, hD⟩ := exists_norm_iteratedFDerivWithin_euclideanNorm_le hwc.isCompact h0 k
  obtain ⟨T, hT⟩ := hwc.isCompact.exists_bound_of_continuousOn
    (continuous_euclideanNorm (n := n)).continuousOn
  have hD0 : 0 ≤ D := by linarith
  set I : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ∫ t, ‖iteratedFDeriv ℝ (k - j) w t‖
  set B : ℝ := k ! * Real.exp T * D ^ k
  refine ⟨B * I, fun y hy => ?_⟩
  set U : Set (EuclideanPoint n) := {t | t ≠ 0}
  have hUo : IsOpen U := isOpen_ne
  have hU : UniqueDiffOn ℝ U := hUo.uniqueDiffOn
  set a : EuclideanPoint n → ℝ := fun t => Real.exp (-(euclideanNorm t * y)) with ha_def
  have hg : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-y * s) := by fun_prop
  have ha_eq : a = (fun s : ℝ => Real.exp (-y * s)) ∘ euclideanNorm := by
    funext t; simp only [ha_def, Function.comp_apply]; ring_nf
  have ha : ContDiffOn ℝ ∞ a U := by
    rw [ha_eq]; exact hg.comp_contDiffOn contDiffOn_euclideanNorm
  set M : ℝ := B * (1 + |y|) ^ k * Real.exp (-(R * y))
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Real.exp_pos _).le) (pow_nonneg hD0 k)) (by positivity)) (Real.exp_pos _).le
  have hda : ∀ t ∈ tsupport w, ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j a U t‖ ≤ M := by
    intro t ht j hj
    have htU : t ∈ U := fun h => h0 (h ▸ ht)
    have hexp : Real.exp (-y * euclideanNorm t) ≤ Real.exp T * Real.exp (-(R * y)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 := hRt t ht
      have h2 : euclideanNorm t ≤ T := by
        have := hT t ht
        rwa [Real.norm_of_nonneg (euclideanNorm_nonneg _)] at this
      rcases le_or_gt 0 y with hy0 | hy0
      · nlinarith
      · nlinarith [euclideanNorm_nonneg t]
    have hC : ∀ i, i ≤ j → ‖iteratedFDerivWithin ℝ i (fun s : ℝ => Real.exp (-y * s)) univ
        (euclideanNorm t)‖ ≤ (1 + |y|) ^ k * (Real.exp T * Real.exp (-(R * y))) := by
      intro i hi
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _), abs_neg]
      refine mul_le_mul ?_ hexp (Real.exp_pos _).le (by positivity)
      calc |y| ^ i ≤ (1 + |y|) ^ i := pow_le_pow_left₀ (abs_nonneg y) (by linarith) i
        _ ≤ (1 + |y|) ^ k := pow_le_pow_right₀ (by linarith [abs_nonneg y]) (hi.trans hj)
    have h := norm_iteratedFDerivWithin_comp_le hg.contDiffOn contDiffOn_euclideanNorm
      (n := j) (by exact_mod_cast le_top) uniqueDiffOn_univ hU (mapsTo_univ _ _) htU hC
      (fun i hi1 hi2 => hD t ht i hi1 (hi2.trans hj))
    rw [← ha_eq] at h
    calc ‖iteratedFDerivWithin ℝ j a U t‖
        ≤ j ! * ((1 + |y|) ^ k * (Real.exp T * Real.exp (-(R * y)))) * D ^ j := h
      _ ≤ k ! * ((1 + |y|) ^ k * (Real.exp T * Real.exp (-(R * y)))) * D ^ k := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj)
            (by positivity)) (pow_le_pow_right₀ hD1 hj) (pow_nonneg hD0 _) (by positivity)
      _ = M := by simp only [M, B]; ring
  have hpt : ∀ t, ‖iteratedFDeriv ℝ k (fun t => a t • w t) t‖ ≤
      M * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ (k - j) w t‖ := by
    intro t
    by_cases ht : t ∈ tsupport w
    · have htU : t ∈ U := fun h => h0 (h ▸ ht)
      rw [← iteratedFDerivWithin_of_isOpen (f := fun t => a t • w t) k hUo htU]
      refine (norm_iteratedFDerivWithin_smul_le ha hw.contDiffOn hU htU
        (by exact_mod_cast le_top)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [iteratedFDerivWithin_of_isOpen (f := w) (k - j) hUo htU]
      have := hda t ht j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      calc (k.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j a U t‖ * ‖iteratedFDeriv ℝ (k - j) w t‖
          ≤ (k.choose j : ℝ) * M * ‖iteratedFDeriv ℝ (k - j) w t‖ := by gcongr
        _ = M * ((k.choose j : ℝ) * ‖iteratedFDeriv ℝ (k - j) w t‖) := by ring
    · have hz : iteratedFDeriv ℝ k (fun t => a t • w t) t = 0 := by
        by_contra hne
        exact ht (tsupport_smul_subset_right a w (support_iteratedFDeriv_subset k hne))
      rw [hz, norm_zero]
      exact mul_nonneg hM (Finset.sum_nonneg fun j _ => by positivity)
  have hint : ∀ j, Integrable fun t => ‖iteratedFDeriv ℝ j w t‖ := fun j =>
    (hw.continuous_iteratedFDeriv (mod_cast le_top)).norm.integrable_of_hasCompactSupport
      (hwc.iteratedFDeriv j).norm
  have hsumint : Integrable fun t =>
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ (k - j) w t‖ :=
    integrable_finsetSum _ fun j _ => (hint (k - j)).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
    (hsumint.const_mul M) (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hint (k - j)).const_mul _]
  simp only [integral_const_mul, M, I]
  ring

/-- `(1 + |y|)^N e^{−R y} ≤ C e^{(ε − R) y}` for `y ≥ −1`. -/
theorem exists_one_add_abs_pow_mul_exp_le (R : ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ C, ∀ y : ℝ, -1 ≤ y →
      (1 + |y|) ^ N * Real.exp (-(R * y)) ≤ C * Real.exp ((ε - R) * y) := by
  obtain ⟨C₁, hC₁⟩ := exists_one_add_pow_le_exp hε N
  set C₂ : ℝ := 2 ^ N * Real.exp (|R| + |ε - R|)
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨|C₁| + C₂, fun y hy => ?_⟩
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0]
    calc (1 + y) ^ N * Real.exp (-(R * y)) ≤ C₁ * Real.exp (ε * y) * Real.exp (-(R * y)) := by
          gcongr; exact hC₁ y hy0
      _ = C₁ * Real.exp ((ε - R) * y) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ (|C₁| + C₂) * Real.exp ((ε - R) * y) := by
          gcongr; linarith [le_abs_self C₁]
  · have hyabs : |y| ≤ 1 := by rw [abs_of_neg hy0]; linarith
    have h1 : (1 + |y|) ^ N ≤ 2 ^ N := by gcongr; linarith
    have ha : -(R * y) ≤ |R| := by
      have h := neg_le_abs (R * y)
      rw [abs_mul] at h
      nlinarith [abs_nonneg R]
    have hb : -((ε - R) * y) ≤ |ε - R| := by
      have h := neg_le_abs ((ε - R) * y)
      rw [abs_mul] at h
      nlinarith [abs_nonneg (ε - R)]
    have h2 : Real.exp (-(R * y)) ≤ Real.exp (|R| + |ε - R|) * Real.exp ((ε - R) * y) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc (1 + |y|) ^ N * Real.exp (-(R * y))
        ≤ 2 ^ N * (Real.exp (|R| + |ε - R|) * Real.exp ((ε - R) * y)) := by gcongr
      _ = C₂ * Real.exp ((ε - R) * y) := by simp only [C₂]; ring
      _ ≤ (|C₁| + C₂) * Real.exp ((ε - R) * y) := by gcongr; linarith [abs_nonneg C₁]

/-- **The decay of the damped transforms**: for `w` a test function vanishing in `B̄(0, R)`,
`R > 0`, every multi-index `β` (a list of coordinates) and `ε > 0`,
`|x^β| ‖F(e^{−|t| y} w)(x)‖ ≤ C e^{(ε − R) y}` for `y ≥ −1`, `F` the transform on `ℝⁿ`. -/
theorem exists_prod_abs_mul_norm_boundaryFourier_exp_smul_le (L : List (Fin n))
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ t, euclideanNorm t ≤ R → w t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ y : ℝ, -1 ≤ y → ∀ x : EuclideanPoint n,
      (L.map fun j => |x j|).prod *
        ‖boundaryFourier (fun t => Real.exp (-(euclideanNorm t * y)) • w t) x‖ ≤
          C * Real.exp ((ε - R) * y) := by
  obtain ⟨K, hK⟩ := exists_integral_norm_iteratedFDeriv_exp_smul_le hw hwc hR0 hR L.length
  obtain ⟨C₁, hC₁⟩ := exists_one_add_abs_pow_mul_exp_le R hε L.length
  obtain ⟨A, hA_def⟩ : ∃ A, A = unitMulBound n ^ L.length *
      (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)) := ⟨_, rfl⟩
  have hA : 0 ≤ A := by
    rw [hA_def]
    have := cliffordExpFactorBound_nonneg (n := n)
    have := unitMulBound_nonneg (n := n)
    positivity
  have h0 : (0 : EuclideanPoint n) ∉ tsupport w := zero_notMem_tsupport_of_le hR0 hR
  refine ⟨A * |K| * C₁, fun y hy x => ?_⟩
  have hexp : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-(s * y)) := by fun_prop
  have hon : ContDiffOn ℝ ∞ (fun t : EuclideanPoint n => Real.exp (-(euclideanNorm t * y)))
      {t | t ≠ 0} := hexp.comp_contDiffOn contDiffOn_euclideanNorm
  have hsm : ContDiff ℝ ∞ fun t => Real.exp (-(euclideanNorm t * y)) • w t :=
    contDiff_smul_of_contDiffOn_ne_zero hon hw h0
  have hsc : HasCompactSupport fun t => Real.exp (-(euclideanNorm t * y)) • w t :=
    hwc.mono fun t ht hw0 => ht (by simp only [hw0, smul_zero])
  have h1 := prod_abs_mul_norm_boundaryFourier_le_integral L
    (u := fun t => Real.exp (-(euclideanNorm t * y)) • w t) hsm hsc x
  rw [← hA_def] at h1
  have hp : 0 ≤ (1 + |y|) ^ L.length * Real.exp (-(R * y)) := by positivity
  have h2 := hK y hy
  have h3 := hC₁ y hy
  have hK' : K * (1 + |y|) ^ L.length * Real.exp (-(R * y)) ≤
      |K| * (C₁ * Real.exp ((ε - R) * y)) := by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self K) h3 hp (abs_nonneg K)
  calc _ ≤ _ := h1
    _ ≤ A * (|K| * (C₁ * Real.exp ((ε - R) * y))) :=
        mul_le_mul_of_nonneg_left (h2.trans hK') hA
    _ = A * |K| * C₁ * Real.exp ((ε - R) * y) := by ring

/-! ## Lemma 31.3 -/

/-- **The decay of `L₊φ`** [BDS82, 31.3, p. 254, the weights `x^β`]: for `φ` a test function
vanishing in `B̄(0, R)`, `R > 0`, every multi-index `β` and `ε > 0`,
`|x^β| ‖L₊φ(x)‖ ≤ C e^{(ε − R) x₀}` for `x₀ ≥ −1`. -/
theorem exists_prod_abs_mul_norm_cliffordLaplaceUpper_le (L : List (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ p : ℝ × EuclideanPoint n, -1 ≤ p.1 →
      (L.map fun j => |p.2 j|).prod * ‖𝔈 (cliffordLaplaceUpper u p)‖ ≤
        C * Real.exp ((ε - R) * p.1) := by
  have h0 : (0 : EuclideanPoint n) ∉ tsupport u := zero_notMem_tsupport_of_le hR0 hR
  obtain ⟨_, hcs, _⟩ := orientationUpper_props hu.continuous huc h0
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_norm_boundaryFourier_exp_smul_le L
    (contDiff_orientationUpper hu huc h0) hcs hR0
    (fun t ht => orientationUpper_eq_zero_of_le hR ht) hε
  refine ⟨C, fun p hp => ?_⟩
  rw [cliffordLaplaceUpper_eq_boundaryFourier hu.continuous huc h0]
  exact hC p.1 hp p.2

/-- **The decay of `L₋φ`** [BDS82, 31.3, p. 254, the weights `x^β`]:
`|x^β| ‖L₋φ(x)‖ ≤ C e^{(ε − R)(−x₀)}` for `x₀ ≤ 1`. -/
theorem exists_prod_abs_mul_norm_cliffordLaplaceLower_le (L : List (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ p : ℝ × EuclideanPoint n, -1 ≤ -p.1 →
      (L.map fun j => |p.2 j|).prod * ‖𝔈 (cliffordLaplaceLower u p)‖ ≤
        C * Real.exp ((ε - R) * -p.1) := by
  have h0 : (0 : EuclideanPoint n) ∉ tsupport u := zero_notMem_tsupport_of_le hR0 hR
  obtain ⟨_, hcs, _⟩ := orientationLower_props hu.continuous huc h0
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_norm_boundaryFourier_exp_smul_le L
    (contDiff_orientationLower hu huc h0) hcs hR0
    (fun t ht => orientationLower_eq_zero_of_le hR ht) hε
  refine ⟨C, fun p hp => ?_⟩
  rw [cliffordLaplaceLower_eq_neg_boundaryFourier hu.continuous huc h0, norm_neg]
  have h := hC (-p.1) hp p.2
  have hfun : (fun t => Real.exp (euclideanNorm t * p.1) • orientationLower u t) =
      fun t => Real.exp (-(euclideanNorm t * -p.1)) • orientationLower u t := by
    funext t; rw [mul_neg, neg_neg]
  rwa [hfun]

/-- The weights `|x^{β'}| ∏_{j ∈ β} (|xⱼ| + 1)` from the weights `x^β`. -/
theorem exists_prod_abs_mul_prod_abs_add_one_mul_le {G e : ℝ × EuclideanPoint n → ℝ}
    {S : Set (ℝ × EuclideanPoint n)}
    (h : ∀ L : List (Fin n), ∃ C, ∀ p ∈ S, (L.map fun j => |p.2 j|).prod * G p ≤ C * e p)
    (L L' : List (Fin n)) :
    ∃ C, ∀ p ∈ S, (L'.map fun j => |p.2 j|).prod * (L.map fun j => |p.2 j| + 1).prod * G p ≤
      C * e p := by
  induction L generalizing L' with
  | nil =>
    obtain ⟨C, hC⟩ := h L'
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  | cons i L ih =>
    obtain ⟨C₁, h₁⟩ := ih (i :: L')
    obtain ⟨C₂, h₂⟩ := ih L'
    refine ⟨C₁ + C₂, fun p hp => ?_⟩
    have e₁ := h₁ p hp
    have e₂ := h₂ p hp
    simp only [List.map_cons, List.prod_cons] at e₁ ⊢
    calc (L'.map fun j => |p.2 j|).prod * ((|p.2 i| + 1) * (L.map fun j => |p.2 j| + 1).prod) *
          G p
        = |p.2 i| * (L'.map fun j => |p.2 j|).prod * (L.map fun j => |p.2 j| + 1).prod * G p +
            (L'.map fun j => |p.2 j|).prod * (L.map fun j => |p.2 j| + 1).prod * G p := by ring
      _ ≤ C₁ * e p + C₂ * e p := add_le_add e₁ e₂
      _ = _ := by ring

/-- **Derivatives from weighted bounds on a half-space**, `n ≥ 1`, by the interior estimates on
balls of radius `1`: for `G` monogenic on `ℝ^{n+1}` with `|x^β| ‖G(x)‖ ≤ C e^{a c x₀}` on
`c x₀ ≥ −1`, `c = ±1`, every coordinate of `x^β ∂^α G` is `O(e^{a c x₀})` on `c x₀ ≥ 0`. -/
theorem exists_prod_abs_mul_abs_iteratedDirDeriv_le_of_halfSpace (hn : 1 ≤ n)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hG : SmoothCKMonogenicOnNhd G univ)
    {c a : ℝ} (hc : |c| = 1)
    (hb : ∀ L : List (Fin n), ∃ C, ∀ p : ℝ × EuclideanPoint n, -1 ≤ c * p.1 →
      (L.map fun j => |p.2 j|).prod * ‖𝔈 (G p)‖ ≤ C * Real.exp (a * (c * p.1)))
    (L : List (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) (s : Finset (Fin n)) :
    ∃ C, ∀ y : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ c * y 0 →
      (L.map fun j => |y j.succ|).prod *
        |iteratedDirDeriv vs (fun y => (ckCoordinates G ∘ ckSpaceEquiv n) y s) y| ≤
          C * Real.exp (a * (c * y 0)) := by
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_prod_abs_add_one_mul_le
    (G := fun p => ‖𝔈 (G p)‖) (e := fun p => Real.exp (a * (c * p.1)))
    (S := {p | -1 ≤ c * p.1}) (fun L => hb L) L []
  set K : ℝ := (((n + 1 : ℕ) : ℝ) * vs.length / 1) ^ vs.length * (vs.map fun v => ‖v‖).prod
  have hK : 0 ≤ K := by
    refine mul_nonneg (by positivity) (List.prod_nonneg fun a ha => ?_)
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 ha; exact norm_nonneg _
  refine ⟨K * (|C| * Real.exp |a|), fun y hy => ?_⟩
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => (ckCoordinates G ∘ ckSpaceEquiv n) y s
  have hg : HarmonicOnNhd g univ := by
    have h := (harmonicOnNhd_ckCoordinates_comp isOpen_univ hG).comp_CLM
      (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)
    exact h
  set w := (L.map fun j => |y j.succ|).prod
  have hw : 0 ≤ w := List.prod_nonneg fun a ha => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
  set B := |C| * Real.exp |a| * Real.exp (a * (c * y 0))
  have hB : ∀ z ∈ Metric.closedBall y 1, w * |g z| ≤ B := fun z hz => by
    have hd : ∀ k, |y k - z k| ≤ 1 := fun k => by
      have h1 := PiLp.norm_apply_le (y - z) k
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hz
      simpa [Real.norm_eq_abs] using h1.trans hz
    have hcz : w ≤ (L.map fun j => |(ckSpaceEquiv n z).2 j| + 1).prod :=
      list_prod_le_prod_of_le (fun _ => abs_nonneg _) fun j => by
        have := hd j.succ
        simp only [ckSpaceEquiv_apply]
        have := abs_sub_abs_le_abs_sub (y j.succ) (z j.succ)
        linarith
    have hgz : |g z| ≤ ‖𝔈 (G (ckSpaceEquiv n z))‖ := by
      simpa [g, ckCoordinates, Real.norm_eq_abs] using
        norm_le_pi_norm (𝔈 (G (ckSpaceEquiv n z))) s
    have hcd : |c * z 0 - c * y 0| ≤ 1 := by
      rw [← mul_sub, abs_mul, hc, one_mul, abs_sub_comm]; exact hd 0
    have hz1 : -1 ≤ c * (ckSpaceEquiv n z).1 := by
      simp only [ckSpaceEquiv_apply]
      have := (abs_le.1 hcd).1
      linarith
    have hz0 : a * (c * (ckSpaceEquiv n z).1) ≤ |a| + a * (c * y 0) := by
      simp only [ckSpaceEquiv_apply]
      have h1 : |a * (c * z 0 - c * y 0)| ≤ |a| := by
        rw [abs_mul]
        nlinarith [abs_nonneg a]
      have := le_abs_self (a * (c * z 0 - c * y 0))
      nlinarith
    have hCz := hC (ckSpaceEquiv n z) hz1
    simp only [List.map_nil, List.prod_nil, one_mul] at hCz
    calc w * |g z| ≤ (L.map fun j => |(ckSpaceEquiv n z).2 j| + 1).prod *
          ‖𝔈 (G (ckSpaceEquiv n z))‖ :=
          mul_le_mul hcz hgz (abs_nonneg _) (hw.trans hcz)
      _ ≤ C * Real.exp (a * (c * (ckSpaceEquiv n z).1)) := hCz
      _ ≤ |C| * Real.exp (|a| + a * (c * y 0)) := by
          gcongr
          exact le_abs_self C
      _ = B := by rw [Real.exp_add]; ring
  rcases hw.lt_or_eq with hwpos | hw0
  · have h := abs_iteratedDirDeriv_le (by omega) hg vs (x := y) (R := 1) (M := B / w) one_pos
      (subset_univ _) fun z hz => by
        rw [le_div_iff₀ hwpos, mul_comm]; exact hB z hz
    calc w * |iteratedDirDeriv vs g y| ≤ w * (K * (B / w)) := by
          gcongr
      _ = K * B := by field_simp
      _ = _ := by simp only [B]; ring
  · rw [← hw0, zero_mul]
    positivity

/-- **Lemma [BDS82, 31.3, p. 254], upper half**, `n ≥ 1`: for `φ` a test function vanishing in
`B̄(0, R)`, `R > 0`, every multi-index `β` (a list of coordinates), every list of directions
`v₁, …, vₖ` of `ℝ^{n+1}` (for `∂^α`, `α ∈ ℕ^{n+1}`, the coordinate directions), every coordinate
`s` and `ε > 0`, `|x^β ∂_{v₁} ⋯ ∂_{vₖ} (L₊φ)_s(x)| ≤ C e^{(ε − R)|x₀|}` on `x₀ ≥ 0`. -/
theorem exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceUpper_le (hn : 1 ≤ n)
    (L : List (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) (s : Finset (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ y : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ y 0 →
      (L.map fun j => |y j.succ|).prod * |iteratedDirDeriv vs
        (fun y => (ckCoordinates (cliffordLaplaceUpper u) ∘ ckSpaceEquiv n) y s) y| ≤
          C * Real.exp ((ε - R) * |y 0|) := by
  have h0 : (0 : EuclideanPoint n) ∉ tsupport u := zero_notMem_tsupport_of_le hR0 hR
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_abs_iteratedDirDeriv_le_of_halfSpace hn
    (smoothCKMonogenicOnNhd_cliffordLaplaceUpper hu.continuous huc h0) (c := 1) (a := ε - R)
    (by simp) (fun L => by
      obtain ⟨C, hC⟩ := exists_prod_abs_mul_norm_cliffordLaplaceUpper_le L hu huc hR0 hR hε
      exact ⟨C, fun p hp => by rw [one_mul] at hp ⊢; exact hC p hp⟩) L vs s
  refine ⟨C, fun y hy => ?_⟩
  have h := hC y (by rwa [one_mul])
  rwa [one_mul, ← abs_of_nonneg hy] at h

/-- **Lemma [BDS82, 31.3, p. 254], lower half**, `n ≥ 1`:
`|x^β ∂_{v₁} ⋯ ∂_{vₖ} (L₋φ)_s(x)| ≤ C e^{(ε − R)|x₀|}` on `x₀ ≤ 0`. -/
theorem exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceLower_le (hn : 1 ≤ n)
    (L : List (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) (s : Finset (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y 0 ≤ 0 →
      (L.map fun j => |y j.succ|).prod * |iteratedDirDeriv vs
        (fun y => (ckCoordinates (cliffordLaplaceLower u) ∘ ckSpaceEquiv n) y s) y| ≤
          C * Real.exp ((ε - R) * |y 0|) := by
  have h0 : (0 : EuclideanPoint n) ∉ tsupport u := zero_notMem_tsupport_of_le hR0 hR
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_abs_iteratedDirDeriv_le_of_halfSpace hn
    (smoothCKMonogenicOnNhd_cliffordLaplaceLower hu.continuous huc h0) (c := -1) (a := ε - R)
    (by simp) (fun L => by
      obtain ⟨C, hC⟩ := exists_prod_abs_mul_norm_cliffordLaplaceLower_le L hu huc hR0 hR hε
      exact ⟨C, fun p hp => by rw [neg_one_mul] at hp ⊢; exact hC p hp⟩) L vs s
  refine ⟨C, fun y hy => ?_⟩
  have h := hC y (by linarith)
  rwa [neg_one_mul, ← abs_of_nonpos hy] at h

/-! ## Proposition 31.4 -/

/-- The transform on `ℝⁿ` of a test function is rapidly decreasing [BDS82, 30.8, p. 248]. -/
theorem isRapidlyDecreasing_boundaryFourier_of_hasCompactSupport
    {v : EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) : IsRapidlyDecreasing (boundaryFourier v) :=
  ⟨contDiff_boundaryFourier_infty fun L =>
      ((continuous_list_prod L fun j _ => continuous_apply j).smul
        hv.continuous).integrable_of_hasCompactSupport
          (hvc.mono fun t ht h0 => ht (by simp [h0])),
    fun A L => exists_prod_abs_mul_norm_coordPartialWord_boundaryFourier_le A L hv hvc⟩

/-- **The boundary values `L₊φ(0, ·)`, `L₋φ(0, ·)` lie in `S_(r)(ℝⁿ; A)` and their difference is
`Fφ`** [BDS82, 31.4, p. 254]: `L₊φ(0, x) = F(P₊φ)(x)`, `L₋φ(0, x) = −F(P₋φ)(x)` and
`L₊φ(0, x) − L₋φ(0, x) = Fφ(x)`, the source's `BV φL⁻¹ = φF⁻¹`. -/
theorem cliffordLaplace_boundaryValues {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u) :
    IsRapidlyDecreasing (fun x => 𝔈 (cliffordLaplaceUpper u (0, x))) ∧
      IsRapidlyDecreasing (fun x => 𝔈 (cliffordLaplaceLower u (0, x))) ∧
      ∀ x, 𝔈 (cliffordLaplaceUpper u (0, x)) - 𝔈 (cliffordLaplaceLower u (0, x)) =
        boundaryFourier u x := by
  obtain ⟨_, hsU, _⟩ := orientationUpper_props hu.continuous huc h0
  obtain ⟨_, hsL, _⟩ := orientationLower_props hu.continuous huc h0
  have hU : (fun x => 𝔈 (cliffordLaplaceUpper u (0, x))) =
      boundaryFourier (orientationUpper u) := by
    funext x
    rw [cliffordLaplaceUpper_eq_boundaryFourier hu.continuous huc h0]
    simp
  have hL : (fun x => 𝔈 (cliffordLaplaceLower u (0, x))) =
      boundaryFourier (fun t => -orientationLower u t) := by
    funext x
    rw [cliffordLaplaceLower_eq_neg_boundaryFourier hu.continuous huc h0]
    simp [boundaryFourier, integral_neg]
  refine ⟨hU ▸ isRapidlyDecreasing_boundaryFourier_of_hasCompactSupport
      (contDiff_orientationUpper hu huc h0) hsU,
    hL ▸ isRapidlyDecreasing_boundaryFourier_of_hasCompactSupport
      (contDiff_orientationLower hu huc h0).neg hsL.neg, fun x => ?_⟩
  rw [← map_sub, ← cliffordFourier_eq_sub hu.continuous huc h0,
    cliffordFourier_zero_fst_eq_boundaryFourier, LinearEquiv.apply_symm_apply]

/-- The derivative of an iterated directional derivative of a harmonic function along `ε₀`. -/
theorem hasDerivAt_iteratedDirDeriv_line (hn : 1 ≤ n) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : HarmonicOnNhd g univ) (vs : List (EuclideanSpace ℝ (Fin (n + 1))))
    (y : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    HasDerivAt (fun r : ℝ => iteratedDirDeriv vs g (y + r • 𝕖₀))
      (iteratedDirDeriv (𝕖₀ :: vs) g
        (y + r • 𝕖₀)) r := by
  have hh := harmonicOnNhd_iteratedDirDeriv (by omega) hg vs
  have hd : DifferentiableAt ℝ (iteratedDirDeriv vs g) (y + r • 𝕖₀) :=
    ((hh _ (mem_univ _)).1).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun r : ℝ => y + r • 𝕖₀)
      (𝕖₀) r := by
    simpa using ((hasDerivAt_id r).smul_const
      (𝕖₀)).const_add y
  exact hd.hasFDerivAt.comp_hasDerivAt r hl

theorem euclideanSpace_add_smul_single_succ (y : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ)
    (j : Fin n) : (y + r • 𝕖₀) j.succ = y j.succ := by
  simp [Fin.succ_ne_zero]

theorem euclideanSpace_add_smul_single_zero (y : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    (y + r • 𝕖₀) 0 = y 0 + r := by
  simp

/-- **The convergence to the boundary values in `S_(r)`** by the mean value theorem: for `G`
monogenic on `ℝ^{n+1}` with `|x^β ∂_{v₁} ⋯ ∂_{vₖ} G_s(x)| ≤ C` on the strip `c x₀ ∈ [0, 1]`,
`c = ±1`, for all `β`, `v`, `s`, the derivatives along `x₀` included,
`|x^β (∂^α G_s(x₀, x) − ∂^α G_s(0, x))| ≤ C |x₀|` there. -/
theorem exists_prod_abs_mul_abs_iteratedDirDeriv_sub_le_of_strip (hn : 1 ≤ n)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hG : SmoothCKMonogenicOnNhd G univ)
    {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hb : ∀ (L : List (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) (s : Finset (Fin n)),
      ∃ C, ∀ y : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ c * y 0 → c * y 0 ≤ 1 →
        (L.map fun j => |y j.succ|).prod *
          |iteratedDirDeriv vs (fun y => (ckCoordinates G ∘ ckSpaceEquiv n) y s) y| ≤ C)
    (L : List (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) (s : Finset (Fin n)) :
    ∃ C, ∀ y : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ c * y 0 → c * y 0 ≤ 1 →
      (L.map fun j => |y j.succ|).prod *
        |iteratedDirDeriv vs (fun y => (ckCoordinates G ∘ ckSpaceEquiv n) y s) y -
          iteratedDirDeriv vs (fun y => (ckCoordinates G ∘ ckSpaceEquiv n) y s)
            (y - y 0 • 𝕖₀)| ≤ C * |y 0| := by
  obtain ⟨C, hC⟩ := hb L (𝕖₀ :: vs) s
  refine ⟨C, fun y hy0 hy1 => ?_⟩
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => (ckCoordinates G ∘ ckSpaceEquiv n) y s
  have hg : HarmonicOnNhd g univ := by
    have h := (harmonicOnNhd_ckCoordinates_comp isOpen_univ hG).comp_CLM
      (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)
    exact h
  set y' := y - y 0 • 𝕖₀
  set w := (L.map fun j => |y j.succ|).prod
  have hw0 : 0 ≤ w := List.prod_nonneg fun a ha => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
  have hw : ∀ r : ℝ, (L.map fun j => |(y' + r • 𝕖₀) j.succ|).prod = w :=
    fun r => by
      simp only [w]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [euclideanSpace_add_smul_single_succ]
      simp [y', Fin.succ_ne_zero]
  have hy'0 : ∀ r, (y' + r • 𝕖₀) 0 = r := fun r => by
    rw [euclideanSpace_add_smul_single_zero]; simp [y']
  have hyy : y' + y 0 • 𝕖₀ = y := by simp [y']
  have hy'y : y' + (0 : ℝ) • 𝕖₀ = y' := by simp
  set f' : ℝ → ℝ := fun r => w * iteratedDirDeriv vs g (y' + r • 𝕖₀)
  have hder : ∀ r, HasDerivAt f' (w * iteratedDirDeriv (𝕖₀ :: vs) g
      (y' + r • 𝕖₀)) r := fun r =>
    (hasDerivAt_iteratedDirDeriv_line hn hg vs y' r).const_mul w
  have hbound : ∀ r, 0 ≤ c * r → c * r ≤ 1 →
      ‖w * iteratedDirDeriv (𝕖₀ :: vs) g
        (y' + r • 𝕖₀)‖ ≤ C := fun r hr0 hr1 => by
    have h := hC (y' + r • 𝕖₀) (by rwa [hy'0]) (by rwa [hy'0])
    rw [hw] at h
    rwa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  have hfin : |f' (y 0) - f' 0| ≤ C * |y 0| := by
    rcases hc with rfl | rfl
    · rw [one_mul] at hy0 hy1
      have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f') (a := 0) (b := y 0)
        (fun r _ => (hder r).hasDerivWithinAt) (fun r hr => hbound r (by linarith [hr.1])
          (by linarith [hr.2])) (y 0) ⟨hy0, le_rfl⟩
      rw [Real.norm_eq_abs, sub_zero] at h
      rwa [abs_of_nonneg hy0]
    · have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f') (a := y 0) (b := 0)
        (fun r _ => (hder r).hasDerivWithinAt) (fun r hr => hbound r (by linarith [hr.2])
          (by linarith [hr.1])) 0 ⟨by linarith, le_rfl⟩
      rw [Real.norm_eq_abs, abs_sub_comm, zero_sub] at h
      rwa [abs_of_nonpos (by linarith : y 0 ≤ 0)]
  simp only [f', hyy, hy'y, ← mul_sub, abs_mul, abs_of_nonneg hw0] at hfin
  exact hfin

/-- **Proposition [BDS82, 31.4, p. 254], upper boundary value**, `n ≥ 1`: for `φ` a test function
vanishing in `B̄(0, R)`, `R > 0`, `L₊φ(x₀, ·) → L₊φ(0, ·)` as `x₀ → 0+` in `S_(r)(ℝⁿ; A)`, with
rate: `|x^β (∂^α (L₊φ)_s(x₀, x) − ∂^α (L₊φ)_s(0, x))| ≤ C x₀` for `0 ≤ x₀ ≤ 1`, every multi-index
`β`, list of directions and coordinate `s`. -/
theorem exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceUpper_sub_le (hn : 1 ≤ n)
    (L : List (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) (s : Finset (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) :
    ∃ C, ∀ y : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ y 0 → y 0 ≤ 1 →
      (L.map fun j => |y j.succ|).prod *
        |iteratedDirDeriv vs (fun y => (ckCoordinates (cliffordLaplaceUpper u) ∘
            ckSpaceEquiv n) y s) y -
          iteratedDirDeriv vs (fun y => (ckCoordinates (cliffordLaplaceUpper u) ∘
            ckSpaceEquiv n) y s) (y - y 0 • 𝕖₀)| ≤ C * y 0 := by
  have h0 : (0 : EuclideanPoint n) ∉ tsupport u := zero_notMem_tsupport_of_le hR0 hR
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_abs_iteratedDirDeriv_sub_le_of_strip hn
    (smoothCKMonogenicOnNhd_cliffordLaplaceUpper hu.continuous huc h0) (c := 1) (Or.inl rfl)
    (fun L vs s => by
      obtain ⟨C, hC⟩ := exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceUpper_le hn L vs s
        hu huc hR0 hR hR0
      exact ⟨C, fun y hy _ => by
        have h := hC y (by rwa [one_mul] at hy)
        rwa [sub_self, zero_mul, Real.exp_zero, mul_one] at h⟩) L vs s
  exact ⟨C, fun y hy0 hy1 => by
    have h := hC y (by rwa [one_mul]) (by rwa [one_mul])
    rwa [abs_of_nonneg hy0] at h⟩

/-- **Proposition [BDS82, 31.4, p. 254], lower boundary value**, `n ≥ 1`:
`|x^β (∂^α (L₋φ)_s(x₀, x) − ∂^α (L₋φ)_s(0, x))| ≤ C |x₀|` for `−1 ≤ x₀ ≤ 0`. -/
theorem exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceLower_sub_le (hn : 1 ≤ n)
    (L : List (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) (s : Finset (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ t, euclideanNorm t ≤ R → u t = 0) :
    ∃ C, ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y 0 ≤ 0 → -1 ≤ y 0 →
      (L.map fun j => |y j.succ|).prod *
        |iteratedDirDeriv vs (fun y => (ckCoordinates (cliffordLaplaceLower u) ∘
            ckSpaceEquiv n) y s) y -
          iteratedDirDeriv vs (fun y => (ckCoordinates (cliffordLaplaceLower u) ∘
            ckSpaceEquiv n) y s) (y - y 0 • 𝕖₀)| ≤ C * |y 0| := by
  have h0 : (0 : EuclideanPoint n) ∉ tsupport u := zero_notMem_tsupport_of_le hR0 hR
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_abs_iteratedDirDeriv_sub_le_of_strip hn
    (smoothCKMonogenicOnNhd_cliffordLaplaceLower hu.continuous huc h0) (c := -1) (Or.inr rfl)
    (fun L vs s => by
      obtain ⟨C, hC⟩ := exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordLaplaceLower_le hn L vs s
        hu huc hR0 hR hR0
      exact ⟨C, fun y hy _ => by
        have h := hC y (by linarith)
        rwa [sub_self, zero_mul, Real.exp_zero, mul_one] at h⟩) L vs s
  exact ⟨C, fun y hy0 hy1 => hC y (by linarith) (by linarith)⟩

/-! ## Lemma 31.5: the converse on the Fourier side -/

theorem isOpen_upperHalf : IsOpen {p : ℝ × EuclideanPoint n | 0 < p.1} :=
  isOpen_lt continuous_const continuous_fst

theorem contDiffOn_ckCoordPartialWord {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    ∀ A : List (Option (Fin n)), ContDiffOn ℝ ∞ (ckCoordPartialWord A G) U
  | [] => hG
  | d :: A => by
    rw [ckCoordPartialWord_cons]
    exact ((contDiffOn_ckCoordPartialWord hU hG A).fderiv_of_isOpen hU (m := ∞) le_rfl).clm_apply
      contDiffOn_const

@[deprecated (since := "2026-11-18")] alias contDiffOn_ckIterDeriv := contDiffOn_ckCoordPartialWord

theorem contDiffAt_ckCoordPartialWord_of_pos {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1}) (A : List (Option (Fin n)))
    {p : ℝ × EuclideanPoint n} (hp : 0 < p.1) : ContDiffAt ℝ ∞ (ckCoordPartialWord A G) p :=
  (contDiffOn_ckCoordPartialWord isOpen_upperHalf hG A).contDiffAt (isOpen_upperHalf.mem_nhds hp)

@[deprecated (since := "2026-11-18")]
alias contDiffAt_ckIterDeriv_of_pos := contDiffAt_ckCoordPartialWord_of_pos

theorem contDiff_slice_of_pos {K : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hK : ContDiffOn ℝ ∞ K {p | 0 < p.1}) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ ∞ fun x : EuclideanPoint n => K (y, x) :=
  hK.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => hy

/-- `coordPartialWord_slice` on the half-space `x₀ > 0`. -/
theorem coordPartialWord_slice_of_pos {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1}) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∀ A : List (Fin n), coordPartialWord A (fun x => G (x₀, x)) =
      fun x => ckCoordPartialWord (A.map some) G (x₀, x)
  | [] => rfl
  | i :: A => by
    funext x
    rw [coordPartialWord_cons, coordPartialWord_slice_of_pos hG hx₀ A]
    have hK := (contDiffAt_ckCoordPartialWord_of_pos hG (A.map some)
      (p := (x₀, x)) hx₀).differentiableAt (by simp)
    have h := hK.hasFDerivAt.comp x (hasFDerivAt_prodMk_right x₀ x)
    show lineDeriv ℝ (ckCoordPartialWord (A.map some) G ∘ Prod.mk x₀) x (standardBasisVector i) = _
    rw [(h.hasLineDerivAt (standardBasisVector i)).lineDeriv]
    rfl

@[deprecated (since := "2026-11-18")]
alias iterLineDeriv_slice_of_pos := coordPartialWord_slice_of_pos

theorem hasDerivAt_ckCoordPartialWord_fst_of_pos
    {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1}) (A : List (Option (Fin n))) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (x : EuclideanPoint n) :
    HasDerivAt (fun y => ckCoordPartialWord A G (y, x)) (ckCoordPartialWord (none :: A) G (x₀, x)) x₀ := by
  have hK := (contDiffAt_ckCoordPartialWord_of_pos hG A (p := (x₀, x)) hx₀).differentiableAt (by simp)
  have hl : HasDerivAt (fun y : ℝ => (y, x)) ((1 : ℝ), (0 : EuclideanPoint n)) x₀ :=
    (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ x)
  exact hK.hasFDerivAt.comp_hasDerivAt x₀ hl

@[deprecated (since := "2026-11-18")]
alias hasDerivAt_ckIterDeriv_fst_of_pos := hasDerivAt_ckCoordPartialWord_fst_of_pos

/-- **Monogenic functions on `x₀ > 0` are harmonic there**, in the coordinates of `ℝ × ℝⁿ`. -/
theorem ckCoordPartialWord_laplacian_eq_zero_of_pos
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f {p | 0 < p.1}) {p : ℝ × EuclideanPoint n} (hp : 0 < p.1) :
    ckCoordPartialWord [none, none] (ckCoordinates f) p +
      ∑ j, ckCoordPartialWord [some j, some j] (ckCoordinates f) p = 0 := by
  have hG := ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_upperHalf).1 hf).1
  have hGp : ContDiffAt ℝ ∞ (ckCoordinates f) p := hG.contDiffAt (isOpen_upperHalf.mem_nhds hp)
  have hH := harmonicOnNhd_ckCoordinates_comp isOpen_upperHalf hf ((ckSpaceEquiv n).symm p)
    (by show 0 < (ckSpaceEquiv n ((ckSpaceEquiv n).symm p)).1
        rw [ContinuousLinearEquiv.apply_symm_apply]; exact hp)
  have h0 := hH.2.self_of_nhds
  rw [laplacian_comp_ckSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply] at h0
  have hS : HasFDerivAt (fderiv ℝ (ckCoordinates f))
      (fderiv ℝ (fderiv ℝ (ckCoordinates f)) p) p :=
    ((hGp.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have hpair : ∀ d, ckCoordPartialWord [d, d] (ckCoordinates f) p =
      fderiv ℝ (fderiv ℝ (ckCoordinates f)) p (ckDir d) (ckDir d) := fun d => by
    have h := (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n)
      (ckDir d)).hasFDerivAt.comp p hS
    show fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) (ckDir d)) ∘
      fderiv ℝ (ckCoordinates f)) p (ckDir d) = _
    rw [h.fderiv]
    rfl
  simp only [hpair]
  exact h0

@[deprecated (since := "2026-11-18")]
alias ckIterDeriv_laplacian_eq_zero_of_pos := ckCoordPartialWord_laplacian_eq_zero_of_pos

/-- From the weights `x^β` to `∏ (1 + xᵢ²)` on a set. -/
theorem exists_prod_one_add_sq_mul_norm_le_on
    {F : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n} {S : Set (ℝ × EuclideanPoint n)}
    {e : ℝ × EuclideanPoint n → ℝ}
    (h : ∀ L : List (Fin n), ∃ C, ∀ p ∈ S, (L.map fun j => |p.2 j|).prod * ‖F p‖ ≤ C * e p) :
    ∃ C, ∀ p ∈ S, (∏ i, (1 + p.2 i ^ 2)) * ‖F p‖ ≤ C * e p := by
  choose C hC using fun S' : Finset (Fin n) => h (S'.toList ++ S'.toList)
  refine ⟨∑ S' ∈ (Finset.univ : Finset (Fin n)).powerset, C S', fun p hp => ?_⟩
  have hexp : ∏ i, (1 + p.2 i ^ 2) =
      ∑ S' ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ S', p.2 i ^ 2 := by
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add]
    simp
  rw [hexp, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun S' _ => ?_
  have hsq : ∏ i ∈ S', p.2 i ^ 2 = ((S'.toList ++ S'.toList).map fun j => |p.2 j|).prod := by
    rw [List.map_append, List.prod_append, Finset.prod_map_toList, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← sq, sq_abs]
  rw [hsq]
  exact hC S' p hp

theorem integrable_slice_of_pos {K : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hK : ContDiffOn ℝ ∞ K {p | 0 < p.1}) {C a : ℝ}
    (hb : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖K p‖ ≤ C * Real.exp (a * p.1)) {y : ℝ} (hy : 0 < y) :
    Integrable fun x => K (y, x) :=
  (integrable_prod_inv_one_add_sq.const_mul (C * Real.exp (a * y))).mono'
    (contDiff_slice_of_pos hK hy).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      have hpos : 0 < ∏ i, (1 + x i ^ 2) := Finset.prod_pos fun i _ => by positivity
      rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hb (y, x) hy)

/-- `hasDerivAt_boundaryFourierInv_slice` on the half-space `x₀ > 0`. -/
theorem hasDerivAt_boundaryFourierInv_slice_of_pos
    {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1}) (A : List (Option (Fin n))) {C a : ℝ}
    (hb0 : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckCoordPartialWord A G p‖ ≤ C * Real.exp (a * p.1))
    (hb1 : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckCoordPartialWord (none :: A) G p‖ ≤ C * Real.exp (a * p.1))
    (t : EuclideanPoint n) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (fun y => boundaryFourierInv (fun x => ckCoordPartialWord A G (y, x)) t)
      (boundaryFourierInv (fun x => ckCoordPartialWord (none :: A) G (x₀, x)) t) x₀ := by
  obtain ⟨B, hB⟩ : ∃ B, B = ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n := ⟨_, rfl⟩
  have hi0 := fun y (hy : 0 < y) =>
    integrable_slice_of_pos (contDiffOn_ckCoordPartialWord isOpen_upperHalf hG A) hb0 hy
  have hi1 := fun y (hy : 0 < y) =>
    integrable_slice_of_pos (contDiffOn_ckCoordPartialWord isOpen_upperHalf hG (none :: A)) hb1 hy
  obtain ⟨M, hM⟩ : ∃ M, M = ‖𝕄‖ * B * (C * Real.exp (|a| * (2 * x₀))) := ⟨_, rfl⟩
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x₀)
    (s := Metric.ball x₀ (x₀ / 2))
    (F := fun y x => 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))
      (ckCoordPartialWord A G (y, x)))
    (F' := fun y x => 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))
      (ckCoordPartialWord (none :: A) G (y, x)))
    (bound := fun x => M * ∏ i, (1 + x i ^ 2)⁻¹) (Metric.ball_mem_nhds x₀ (by linarith))
    ((eventually_gt_nhds hx₀).mono fun y hy => (integrable_invKernel_mul (hi0 y hy) t).1)
    (integrable_invKernel_mul (hi0 x₀ hx₀) t) (integrable_invKernel_mul (hi1 x₀ hx₀) t).1
    (Eventually.of_forall fun x y hy => ?_) (integrable_prod_inv_one_add_sq.const_mul M)
    (Eventually.of_forall fun x y hy => ?_)
  · exact h.2.const_smul ((2 * Real.pi) ^ n)⁻¹
  · rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy' := abs_lt.1 hy
    have hypos : 0 < y := by linarith
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    have hk := norm_cliffordExpProduct_neg_reverse_le t x
    rw [← hB] at hk
    have hpos : 0 < ∏ i, (1 + x i ^ 2) := Finset.prod_pos fun i _ => by positivity
    have hK : ‖ckCoordPartialWord (none :: A) G (y, x)‖ ≤
        C * Real.exp (a * y) * ∏ i, (1 + x i ^ 2)⁻¹ := by
      rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hb1 (y, x) hypos
    have hexp : Real.exp (a * y) ≤ Real.exp (|a| * (2 * x₀)) := by
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_of_pos hypos]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)
    have hC : 0 ≤ C := by
      have := (hb1 (x₀, 0) hx₀).trans' (by positivity)
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    have hP : 0 ≤ ∏ i, (1 + x i ^ 2)⁻¹ := Finset.prod_nonneg fun i _ => by positivity
    have hB0 : 0 ≤ B := by rw [hB]; have := cliffordExpFactorBound_nonneg (n := n); positivity
    rw [hM]
    calc ‖𝕄‖ * ‖𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)‖ *
          ‖ckCoordPartialWord (none :: A) G (y, x)‖
        ≤ ‖𝕄‖ * B * (C * Real.exp (a * y) * ∏ i, (1 + x i ^ 2)⁻¹) := by gcongr
      _ ≤ ‖𝕄‖ * B * (C * Real.exp (|a| * (2 * x₀)) * ∏ i, (1 + x i ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  · rw [Metric.mem_ball, Real.dist_eq] at hy
    have hypos : 0 < y := by linarith [(abs_lt.1 hy).1]
    exact (𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))).hasFDerivAt.comp_hasDerivAt
      y (hasDerivAt_ckCoordPartialWord_fst_of_pos hG A hypos x)

/-- `‖F⁻¹(K(x₀, ·))(t)‖ ≤ C' e^{a x₀}` on `x₀ > 0`. -/
theorem exists_norm_boundaryFourierInv_slice_le_of_pos
    {K : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hK : ContDiffOn ℝ ∞ K {p | 0 < p.1}) {C a : ℝ}
    (hb : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖K p‖ ≤ C * Real.exp (a * p.1)) (t : EuclideanPoint n) :
    ∃ C', ∀ y, 0 < y → ‖boundaryFourierInv (fun x => K (y, x)) t‖ ≤ C' * Real.exp (a * y) := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x : EuclideanPoint n, ∏ i, (1 + x i ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c, c = ((2 * Real.pi) ^ n)⁻¹ *
    (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)) := ⟨_, rfl⟩
  refine ⟨c * (C * I), fun y hy => ?_⟩
  have hi := integrable_slice_of_pos hK hb hy
  have h1 := norm_boundaryFourierInv_le hi t
  have h2 : ∫ x, ‖K (y, x)‖ ≤ C * Real.exp (a * y) * I := by
    rw [hI, ← integral_const_mul]
    refine integral_mono hi.norm (integrable_prod_inv_one_add_sq.const_mul _) fun x => ?_
    have hpos : 0 < ∏ i, (1 + x i ^ 2) := Finset.prod_pos fun i _ => by positivity
    show ‖K (y, x)‖ ≤ C * Real.exp (a * y) * ∏ i, (1 + x i ^ 2)⁻¹
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hb (y, x) hy
  have hc : 0 ≤ c := by
    rw [hc_def]; have := cliffordExpFactorBound_nonneg (n := n); positivity
  calc ‖boundaryFourierInv (fun x => K (y, x)) t‖ ≤ c * ∫ x, ‖K (y, x)‖ :=
        h1.trans_eq (by rw [hc_def]; ring)
    _ ≤ c * (C * Real.exp (a * y) * I) := mul_le_mul_of_nonneg_left h2 hc
    _ = c * (C * I) * Real.exp (a * y) := by ring

/-- A function with `W' = 0` on `x₀ > 0` is constant there. -/
theorem eq_one_of_hasDerivAt_zero_of_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : ℝ → V} (hW : ∀ y, 0 < y → HasDerivAt W 0 y) {y : ℝ} (hy : 0 < y) : W y = W 1 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z hz => (hW z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hW z hz).deriv) hy (Set.mem_Ioi.2 one_pos)

/-- **The solutions of `H'' = s²H` on `y > 0` of growth `e^{a y}`, `a < s`, are
`H(y) = e^{−s(y − 1)} H(1)`**: `e^{−sy}(H' + sH)` is constant and the growth makes it `0`, so
`H' = −sH`. -/
theorem eq_exp_smul_of_hasDerivAt_sq_of_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H H1 : ℝ → V} {s a K : ℝ} (hs : 0 ≤ s) (has : a < s)
    (hH : ∀ y, 0 < y → HasDerivAt H (H1 y) y) (hH1 : ∀ y, 0 < y → HasDerivAt H1 ((s ^ 2) • H y) y)
    (hb : ∀ y, 0 < y → ‖H y‖ ≤ K * Real.exp (a * y))
    (hb1 : ∀ y, 0 < y → ‖H1 y‖ ≤ K * Real.exp (a * y)) {y : ℝ} (hy : 0 < y) :
    H y = Real.exp (-(s * (y - 1))) • H 1 := by
  have hW : ∀ y, 0 < y → Real.exp (-(s * y)) • (H1 y + s • H y) =
      Real.exp (-(s * 1)) • (H1 1 + s • H 1) := fun y hy => by
    refine eq_one_of_hasDerivAt_zero_of_pos
      (W := fun y => Real.exp (-(s * y)) • (H1 y + s • H y)) (fun y hy => ?_) hy
    have he : HasDerivAt (fun y => Real.exp (-(s * y))) (Real.exp (-(s * y)) * -s) y := by
      simpa using ((hasDerivAt_id y).const_mul s).neg.exp
    have h : HasDerivAt (fun y => Real.exp (-(s * y)) • (H1 y + s • H y))
        (Real.exp (-(s * y)) • (s ^ 2 • H y + s • H1 y) +
          (Real.exp (-(s * y)) * -s) • (H1 y + s • H y)) y :=
      he.smul ((hH1 y hy).add ((hH y hy).const_smul s))
    convert h using 1
    module
  have hzero : H1 1 + s • H 1 = 0 := by
    have hle : ∀ y, 0 < y → ‖H1 1 + s • H 1‖ * Real.exp (-(s * 1)) ≤
        (K + s * K) * Real.exp ((a - s) * y) := fun y hy => by
      have h := hW y hy
      have hn : ‖H1 y + s • H y‖ ≤ (K + s * K) * Real.exp (a * y) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hs]
        have := hb y hy; have := hb1 y hy
        nlinarith
      have hnorm := congrArg norm h
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le] at hnorm
      calc ‖H1 1 + s • H 1‖ * Real.exp (-(s * 1))
          = Real.exp (-(s * y)) * ‖H1 y + s • H y‖ := by rw [hnorm, mul_comm]
        _ ≤ Real.exp (-(s * y)) * ((K + s * K) * Real.exp (a * y)) := by gcongr
        _ = (K + s * K) * Real.exp ((a - s) * y) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
    have hlim : Tendsto (fun y => (K + s * K) * Real.exp ((a - s) * y)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => (a - s) * y) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (K + s * K)
    have h0 : ‖H1 1 + s • H 1‖ * Real.exp (-(s * 1)) ≤ 0 :=
      ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hle)
    have hpos := Real.exp_pos (-(s * 1))
    have : ‖H1 1 + s • H 1‖ ≤ 0 := by nlinarith [norm_nonneg (H1 1 + s • H 1)]
    exact norm_le_zero_iff.1 this
  have hH1eq : ∀ y, 0 < y → H1 y = -(s • H y) := fun y hy => by
    have h := hW y hy
    rw [hzero, smul_zero] at h
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h).resolve_left (Real.exp_pos _).ne')
  have hV : Real.exp (s * y) • H y = Real.exp (s * 1) • H 1 := by
    refine eq_one_of_hasDerivAt_zero_of_pos (W := fun y => Real.exp (s * y) • H y)
      (fun y hy => ?_) hy
    have he : HasDerivAt (fun y => Real.exp (s * y)) (Real.exp (s * y) * s) y := by
      simpa using ((hasDerivAt_id y).const_mul s).exp
    have h : HasDerivAt (fun y => Real.exp (s * y) • H y)
        (Real.exp (s * y) • H1 y + (Real.exp (s * y) * s) • H y) y := he.smul (hH y hy)
    rw [hH1eq y hy] at h
    convert h using 1
    module
  calc H y = Real.exp (-(s * y)) • (Real.exp (s * y) • H y) := by
        rw [smul_smul, ← Real.exp_add]; simp
    _ = Real.exp (-(s * y)) • (Real.exp (s * 1) • H 1) := by rw [hV]
    _ = _ := by rw [smul_smul, ← Real.exp_add]; congr 2; ring

/-- A vector with `e^{−s(y−1)} ‖v‖ ≤ K e^{a y}` for all `y > 0`, `a + s < 0`, vanishes. -/
theorem eq_zero_of_exp_mul_norm_le {V : Type*} [NormedAddCommGroup V] {v : V} {s a K : ℝ}
    (has : a + s < 0) (hb : ∀ y, 0 < y → Real.exp (-(s * (y - 1))) * ‖v‖ ≤ K * Real.exp (a * y)) :
    v = 0 := by
  have hle : ∀ y, 0 < y → ‖v‖ ≤ K * Real.exp (-s) * Real.exp ((a + s) * y) := fun y hy => by
    have h := hb y hy
    have he : K * Real.exp (a * y) =
        Real.exp (-(s * (y - 1))) * (K * Real.exp (-s) * Real.exp ((a + s) * y)) := by
      have : Real.exp (a * y) =
          Real.exp (-(s * (y - 1))) * (Real.exp (-s) * Real.exp ((a + s) * y)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [this]; ring
    rw [he] at h
    exact le_of_mul_le_mul_left h (Real.exp_pos _)
  have hlim : Tendsto (fun y => K * Real.exp (-s) * Real.exp ((a + s) * y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => (a + s) * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg has
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (K * Real.exp (-s))
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hle))

@[deprecated (since := "2026-11-18")] alias euclideanAbs_smul := euclideanNorm_smul

/-- **[BDS82, 31.5, proof, p. 255] on the Fourier side, upper half-space**: let `G` be smooth on
`x₀ > 0` with `∂₀²G + ∑ⱼ ∂ⱼ²G = 0` there and, for `0 < ε < R` and all multi-indices `β ∈ ℕⁿ`,
`α ∈ ℕ^{n+1}`, `|x^β ∂^α G(x)| ≤ C e^{(ε − R) x₀}` on `x₀ > 0`, `R > 0`. Then there is a
continuous `b` vanishing in `B̄(0, R)` with, for every `x₀ > 0`, `G(x₀, ·)` rapidly decreasing,
`F⁻¹(G(x₀, ·))(t) = e^{−|t| x₀} b(t)` and `G(x₀, ·) = F(e^{−|t| x₀} b)`. -/
theorem exists_boundaryFourierInv_slice_eq_of_pos
    {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1})
    (hΔ : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      ckCoordPartialWord [none, none] G p + ∑ j, ckCoordPartialWord [some j, some j] G p = 0)
    {R : ℝ} (hR0 : 0 < R)
    (hgrowth : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
        (L.map fun j => |p.2 j|).prod * ‖ckCoordPartialWord A G p‖ ≤ C * Real.exp ((ε - R) * p.1)) :
    ∃ b : EuclideanPoint n → EuclideanCliffordCoordinates n, Continuous b ∧
      (∀ t, euclideanNorm t ≤ R → b t = 0) ∧
      ∀ x₀ : ℝ, 0 < x₀ → IsRapidlyDecreasing (fun x => G (x₀, x)) ∧
        boundaryFourierInv (fun x => G (x₀, x)) =
          (fun t => Real.exp (-(euclideanNorm t * x₀)) • b t) ∧
        (fun x => G (x₀, x)) =
          boundaryFourier (fun t => Real.exp (-(euclideanNorm t * x₀)) • b t) := by
  -- the weighted bounds with `∏ (1 + xᵢ²)`, for each `ε`
  have hprod : ∀ ε, 0 < ε → ε < R → ∀ A : List (Option (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
        (∏ i, (1 + p.2 i ^ 2)) * ‖ckCoordPartialWord A G p‖ ≤ C * Real.exp ((ε - R) * p.1) :=
    fun ε hε hεR A => exists_prod_one_add_sq_mul_norm_le_on (S := {p | 0 < p.1})
      (e := fun p => Real.exp ((ε - R) * p.1)) fun L => hgrowth ε hε hεR A L
  have hslice : ∀ A : List (Option (Fin n)), ∀ y, 0 < y →
      Integrable fun x => ckCoordPartialWord A G (y, x) := fun A y hy => by
    obtain ⟨C, hC⟩ := hprod (R / 2) (by linarith) (by linarith) A
    exact integrable_slice_of_pos (contDiffOn_ckCoordPartialWord isOpen_upperHalf hG A) hC hy
  -- the key step, for fixed `t` and `ε`
  have key : ∀ t : EuclideanPoint n, ∀ ε, 0 < ε → ε < R →
      (∀ y, 0 < y → boundaryFourierInv (fun x => G (y, x)) t =
        Real.exp (-(euclideanNorm t * (y - 1))) • boundaryFourierInv (fun x => G (1, x)) t) ∧
      (ε - R + euclideanNorm t < 0 → boundaryFourierInv (fun x => G (1, x)) t = 0) := by
    intro t ε hε hεR
    choose C hC using hprod ε hε hεR
    set a := ε - R
    have hD : ∀ A A' : List (Option (Fin n)), ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
        (∏ i, (1 + p.2 i ^ 2)) * ‖ckCoordPartialWord A G p‖ ≤
          (|C A| + |C A'|) * Real.exp (a * p.1) := fun A A' p hp =>
      (hC A p hp).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (Real.exp_pos _).le)
    have hD' : ∀ A A' : List (Option (Fin n)), ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
        (∏ i, (1 + p.2 i ^ 2)) * ‖ckCoordPartialWord A' G p‖ ≤
          (|C A| + |C A'|) * Real.exp (a * p.1) := fun A A' p hp =>
      (hC A' p hp).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (Real.exp_pos _).le)
    set s := euclideanNorm t
    have hs : 0 ≤ s := euclideanNorm_nonneg t
    have hH : ∀ y, 0 < y →
        HasDerivAt (fun y => boundaryFourierInv (fun x => ckCoordPartialWord [] G (y, x)) t)
          (boundaryFourierInv (fun x => ckCoordPartialWord [none] G (y, x)) t) y := fun y hy =>
      hasDerivAt_boundaryFourierInv_slice_of_pos hG [] (hD [] [none]) (hD' [] [none]) t hy
    have hH1 : ∀ y, 0 < y →
        HasDerivAt (fun y => boundaryFourierInv (fun x => ckCoordPartialWord [none] G (y, x)) t)
          (boundaryFourierInv (fun x => ckCoordPartialWord [none, none] G (y, x)) t) y := fun y hy =>
      hasDerivAt_boundaryFourierInv_slice_of_pos hG [none] (hD [none] [none, none])
        (hD' [none] [none, none]) t hy
    have hsq : ∀ y, 0 < y → boundaryFourierInv (fun x => ckCoordPartialWord [none, none] G (y, x)) t =
        (s ^ 2) • boundaryFourierInv (fun x => ckCoordPartialWord [] G (y, x)) t := fun y hy => by
      have hv : ContDiff ℝ ∞ fun x => G (y, x) := contDiff_slice_of_pos hG hy
      have hd : ∀ (A : List (Fin n)), coordPartialWord A (fun x => G (y, x)) =
          fun x => ckCoordPartialWord (A.map some) G (y, x) := coordPartialWord_slice_of_pos hG hy
      have hfun : (fun x => ckCoordPartialWord [none, none] G (y, x)) =
          fun x => -∑ j, coordPartialWord [j, j] (fun x => G (y, x)) x := by
        funext x
        simp only [hd, List.map_cons, List.map_nil]
        exact eq_neg_of_add_eq_zero_left (hΔ (y, x) hy)
      rw [hfun, boundaryFourierInv_neg, boundaryFourierInv_sum _ fun j _ => by
        rw [hd]; exact hslice _ y hy]
      have hterm : ∀ j, boundaryFourierInv (coordPartialWord [j, j] (fun x => G (y, x))) t =
          -(t j ^ 2) • boundaryFourierInv (fun x => ckCoordPartialWord [] G (y, x)) t := fun j =>
        boundaryFourierInv_coordPartialWord_two hv j (hslice [] y hy)
          (by rw [hd]; exact hslice _ y hy) (by rw [hd]; exact hslice _ y hy) t
      simp only [hterm, ← Finset.sum_smul, ← neg_smul, Finset.sum_neg_distrib, neg_neg]
      congr 1
      rw [sq_euclideanNorm, euclideanNormSq]
    obtain ⟨K0, hK0⟩ := exists_norm_boundaryFourierInv_slice_le_of_pos
      (contDiffOn_ckCoordPartialWord isOpen_upperHalf hG []) (hC []) t
    obtain ⟨K1, hK1⟩ := exists_norm_boundaryFourierInv_slice_le_of_pos
      (contDiffOn_ckCoordPartialWord isOpen_upperHalf hG [none]) (hC [none]) t
    have hb0 : ∀ y, 0 < y → ‖boundaryFourierInv (fun x => ckCoordPartialWord [] G (y, x)) t‖ ≤
        (|K0| + |K1|) * Real.exp (a * y) := fun y hy => (hK0 y hy).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (le_add_of_nonneg_right (abs_nonneg _))) (Real.exp_pos _).le)
    have has : a < s := by simp only [a]; linarith
    have heq : ∀ y, 0 < y → boundaryFourierInv (fun x => G (y, x)) t =
        Real.exp (-(s * (y - 1))) • boundaryFourierInv (fun x => G (1, x)) t := fun y hy =>
      eq_exp_smul_of_hasDerivAt_sq_of_pos (K := |K0| + |K1|) hs has hH
        (fun y hy => (hsq y hy) ▸ hH1 y hy) hb0
        (fun y hy => (hK1 y hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
          (le_add_of_nonneg_left (abs_nonneg _))) (Real.exp_pos _).le)) hy
    refine ⟨heq, fun hlt => eq_zero_of_exp_mul_norm_le (s := s) (a := a) (K := |K0| + |K1|)
      hlt fun y hy => ?_⟩
    have h := hb0 y hy
    have h' : boundaryFourierInv (fun x => ckCoordPartialWord [] G (y, x)) t =
        Real.exp (-(s * (y - 1))) • boundaryFourierInv (fun x => G (1, x)) t := heq y hy
    rwa [h', norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  -- the function `b`
  set b : EuclideanPoint n → EuclideanCliffordCoordinates n :=
    fun t => Real.exp (euclideanNorm t) • boundaryFourierInv (fun x => G (1, x)) t with hb_def
  have hbc : Continuous b :=
    (Real.continuous_exp.comp continuous_euclideanNorm).smul
      (continuous_boundaryFourierInv_of_integrable (hslice [] 1 one_pos))
  have hlt : ∀ t, euclideanNorm t < R → b t = 0 := fun t ht => by
    have h := (key t ((R - euclideanNorm t) / 2) (by linarith) (by
      linarith [euclideanNorm_nonneg t])).2 (by linarith)
    simp only [hb_def, h, smul_zero]
  have hle : ∀ t, euclideanNorm t ≤ R → b t = 0 := fun t ht => by
    have hcont : Tendsto (fun r : ℝ => b (r • t)) (𝓝[<] 1) (𝓝 (b t)) := by
      have hcr : Continuous fun r : ℝ => r • t := continuous_id.smul continuous_const
      have h := (hbc.comp hcr).tendsto (1 : ℝ)
      simp only [Function.comp_apply, one_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), b (r • t) = 0 := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
      refine hlt _ ?_
      rw [euclideanNorm_smul, abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_left ht hr.1.le).trans_lt (by nlinarith [hr.2])
    exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hev.mono fun r hr => hr.symm))
  refine ⟨b, hbc, hle, fun x₀ hx₀ => ?_⟩
  have hrd : IsRapidlyDecreasing fun x => G (x₀, x) := by
    refine ⟨contDiff_slice_of_pos hG hx₀, fun A L => ?_⟩
    obtain ⟨C, hC⟩ := hgrowth (R / 2) (by linarith) (by linarith) (A.map some) L
    refine ⟨C * Real.exp ((R / 2 - R) * x₀), fun x => ?_⟩
    rw [coordPartialWord_slice_of_pos hG hx₀]
    exact hC (x₀, x) hx₀
  have hinv : boundaryFourierInv (fun x => G (x₀, x)) =
      fun t => Real.exp (-(euclideanNorm t * x₀)) • b t := by
    funext t
    rw [(key t (R / 2) (by linarith) (by linarith)).1 x₀ hx₀, hb_def]
    simp only [smul_smul, ← Real.exp_add]
    congr 2
    ring
  refine ⟨hrd, hinv, ?_⟩
  rw [← hinv, hrd.boundaryFourier_boundaryFourierInv]

/-- **Lemma [BDS82, 31.5, pp. 255–256] on the Fourier side, `x₀ > 0`**: for `f` left monogenic on
`x₀ > 0` with `|x^β ∂^α f(x)| ≤ C e^{(ε − R) x₀}` there for `0 < ε < R`, `R > 0`, and all
multi-indices `β ∈ ℕⁿ`, `α ∈ ℕ^{n+1}`, there is a continuous `b` vanishing in `B̄(0, R)` with
`F⁻¹(f(x₀, ·))(t) = e^{−|t| x₀} b(t)` and `f(x₀, ·) = F(e^{−|t| x₀} b)` for every `x₀ > 0`, the
slices rapidly decreasing. -/
theorem exists_boundaryFourierInv_slice_eq_of_monogenic_pos
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f {p | 0 < p.1}) {R : ℝ} (hR0 : 0 < R)
    (hgrowth : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → (L.map fun j => |p.2 j|).prod *
        ‖ckCoordPartialWord A (ckCoordinates f) p‖ ≤ C * Real.exp ((ε - R) * p.1)) :
    ∃ b : EuclideanPoint n → EuclideanCliffordCoordinates n, Continuous b ∧
      (∀ t, euclideanNorm t ≤ R → b t = 0) ∧
      ∀ x₀ : ℝ, 0 < x₀ → IsRapidlyDecreasing (fun x => 𝔈 (f (x₀, x))) ∧
        boundaryFourierInv (fun x => 𝔈 (f (x₀, x))) =
          (fun t => Real.exp (-(euclideanNorm t * x₀)) • b t) ∧
        (fun x => 𝔈 (f (x₀, x))) =
          boundaryFourier (fun t => Real.exp (-(euclideanNorm t * x₀)) • b t) :=
  exists_boundaryFourierInv_slice_eq_of_pos
    ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_upperHalf).1 hf).1
    (fun _ hp => ckCoordPartialWord_laplacian_eq_zero_of_pos hf hp) hR0 hgrowth

/-- The reflection `(x₀, x) ↦ (−x₀, x)`. -/
def reflectFst (n : ℕ) : (ℝ × EuclideanPoint n) →L[ℝ] ℝ × EuclideanPoint n :=
  (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ (EuclideanPoint n))

@[simp]
theorem reflectFst_apply (p : ℝ × EuclideanPoint n) : reflectFst n p = (-p.1, p.2) := rfl

theorem reflectFst_ckDir (d : Option (Fin n)) :
    reflectFst n (ckDir d) = (if d = none then (-1 : ℝ) else 1) • ckDir d := by
  cases d <;> simp [ckDir]

/-- **Derivatives of the reflection** `G(−x₀, x)`, off `x₀ = 0` on the side where `G` is smooth:
`∂^α (G ∘ ν) = (−1)^{α₀} (∂^α G) ∘ ν`. -/
theorem ckCoordPartialWord_comp_reflectFst {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | p.1 < 0}) :
    ∀ (A : List (Option (Fin n))) (p : ℝ × EuclideanPoint n), 0 < p.1 →
      ckCoordPartialWord A (G ∘ reflectFst n) p =
        ((-1 : ℝ) ^ A.count none) • ckCoordPartialWord A G (reflectFst n p)
  | [] => fun p _ => by simp [ckCoordPartialWord]
  | d :: A => fun p hp => by
    have hU : IsOpen {p : ℝ × EuclideanPoint n | p.1 < 0} := isOpen_lt continuous_fst
      continuous_const
    have hev : ckCoordPartialWord A (G ∘ reflectFst n) =ᶠ[𝓝 p]
        fun q => ((-1 : ℝ) ^ A.count none) • ckCoordPartialWord A G (reflectFst n q) := by
      filter_upwards [isOpen_upperHalf.mem_nhds hp] with q hq
      exact ckCoordPartialWord_comp_reflectFst hG A q hq
    have hp' : reflectFst n p ∈ {p : ℝ × EuclideanPoint n | p.1 < 0} := by
      show (reflectFst n p).1 < 0
      simp only [reflectFst_apply]; linarith
    have hd := (((contDiffOn_ckCoordPartialWord hU hG A).contDiffAt (hU.mem_nhds hp')).differentiableAt
      (by simp)).hasFDerivAt
    have h : HasFDerivAt (fun q => ((-1 : ℝ) ^ A.count none) • ckCoordPartialWord A G (reflectFst n q))
        (((-1 : ℝ) ^ A.count none) •
          (fderiv ℝ (ckCoordPartialWord A G) (reflectFst n p)).comp (reflectFst n)) p :=
      (hd.comp p (reflectFst n).hasFDerivAt).const_smul ((-1 : ℝ) ^ A.count none)
    rw [ckCoordPartialWord_cons, ckCoordPartialWord_cons]
    simp only
    rw [hev.fderiv_eq, h.fderiv]
    simp only [smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, reflectFst_ckDir, map_smul, smul_smul]
    congr 1
    cases d <;> simp [pow_succ]

@[deprecated (since := "2026-11-18")]
alias ckIterDeriv_comp_reflectFst := ckCoordPartialWord_comp_reflectFst

/-- **Lemma [BDS82, 31.5, pp. 255–256] on the Fourier side, `x₀ < 0`**: for `f` left monogenic on
`x₀ < 0` with `|x^β ∂^α f(x)| ≤ C e^{(ε − R)|x₀|}` there for `0 < ε < R`, `R > 0`, and all
multi-indices, there is a continuous `c` vanishing in `B̄(0, R)` with
`F⁻¹(f(x₀, ·))(t) = e^{|t| x₀} c(t)` and `f(x₀, ·) = F(e^{|t| x₀} c)` for every `x₀ < 0`; by the
reflection `x₀ ↦ −x₀`, which keeps the coordinates harmonic. -/
theorem exists_boundaryFourierInv_slice_eq_of_monogenic_neg
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f {p | p.1 < 0}) {R : ℝ} (hR0 : 0 < R)
    (hgrowth : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, p.1 < 0 → (L.map fun j => |p.2 j|).prod *
        ‖ckCoordPartialWord A (ckCoordinates f) p‖ ≤ C * Real.exp ((ε - R) * |p.1|)) :
    ∃ c : EuclideanPoint n → EuclideanCliffordCoordinates n, Continuous c ∧
      (∀ t, euclideanNorm t ≤ R → c t = 0) ∧
      ∀ x₀ : ℝ, x₀ < 0 → IsRapidlyDecreasing (fun x => 𝔈 (f (x₀, x))) ∧
        boundaryFourierInv (fun x => 𝔈 (f (x₀, x))) =
          (fun t => Real.exp (euclideanNorm t * x₀) • c t) ∧
        (fun x => 𝔈 (f (x₀, x))) =
          boundaryFourier (fun t => Real.exp (euclideanNorm t * x₀) • c t) := by
  have hU : IsOpen {p : ℝ × EuclideanPoint n | p.1 < 0} := isOpen_lt continuous_fst
    continuous_const
  obtain ⟨hG, -⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hU).1 hf
  set G := ckCoordinates f
  have hG' : ContDiffOn ℝ ∞ (G ∘ reflectFst n) {p | 0 < p.1} :=
    hG.comp (reflectFst n).contDiff.contDiffOn fun p hp => by
      show (reflectFst n p).1 < 0
      have hp1 : 0 < p.1 := hp
      simp only [reflectFst_apply]; linarith
  have hrefl := ckCoordPartialWord_comp_reflectFst hG
  -- harmonic on `x₀ < 0`, through the reflection of `f`'s domain
  have hΔ : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      ckCoordPartialWord [none, none] (G ∘ reflectFst n) p +
        ∑ j, ckCoordPartialWord [some j, some j] (G ∘ reflectFst n) p = 0 := fun p hp => by
    have hq : (reflectFst n p).1 < 0 := by simp only [reflectFst_apply]; linarith
    have hGq : ContDiffAt ℝ ∞ G (reflectFst n p) := hG.contDiffAt (hU.mem_nhds hq)
    have hH := harmonicOnNhd_ckCoordinates_comp hU hf ((ckSpaceEquiv n).symm (reflectFst n p))
      (by show (ckSpaceEquiv n ((ckSpaceEquiv n).symm (reflectFst n p))).1 < 0
          rw [ContinuousLinearEquiv.apply_symm_apply]; exact hq)
    have h0 := hH.2.self_of_nhds
    rw [laplacian_comp_ckSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply] at h0
    have hS : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (reflectFst n p))
        (reflectFst n p) :=
      ((hGq.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
    have hpair : ∀ d, ckCoordPartialWord [d, d] G (reflectFst n p) =
        fderiv ℝ (fderiv ℝ G) (reflectFst n p) (ckDir d) (ckDir d) := fun d => by
      have h := (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n)
        (ckDir d)).hasFDerivAt.comp (reflectFst n p) hS
      show fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) (ckDir d)) ∘
        fderiv ℝ G) (reflectFst n p) (ckDir d) = _
      rw [h.fderiv]
      rfl
    rw [hrefl _ p hp]
    simp only [fun j => hrefl [some j, some j] p hp, hpair]
    simp only [List.count_cons, List.count_nil, ckDir] at h0 ⊢
    simpa using h0
  have hgrowth' : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → (L.map fun j => |p.2 j|).prod *
        ‖ckCoordPartialWord A (G ∘ reflectFst n) p‖ ≤ C * Real.exp ((ε - R) * p.1) :=
    fun ε hε hεR A L => by
      obtain ⟨C, hC⟩ := hgrowth ε hε hεR A L
      refine ⟨C, fun p hp => ?_⟩
      have h := hC (reflectFst n p) (by simp only [reflectFst_apply]; linarith)
      simp only [reflectFst_apply, abs_neg, abs_of_pos hp] at h
      rw [hrefl A p hp, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact h
  obtain ⟨c, hcc, hc0, hc⟩ := exists_boundaryFourierInv_slice_eq_of_pos hG' hΔ hR0 hgrowth'
  refine ⟨c, hcc, hc0, fun x₀ hx₀ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc (-x₀) (by linarith)
  have hsl : (fun x => (G ∘ reflectFst n) (-x₀, x)) = fun x => 𝔈 (f (x₀, x)) := by
    funext x; simp [G, ckCoordinates]
  have hexp : (fun t => Real.exp (-(euclideanNorm t * -x₀)) • c t) =
      fun t => Real.exp (euclideanNorm t * x₀) • c t := by
    funext t; rw [mul_neg, neg_neg]
  rw [hsl, hexp] at h2 h3
  rw [hsl] at h1
  exact ⟨h1, h2, h3⟩

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockSignDivisionAll

/-!
# The radial coefficients are continuous up to the block axes

For `f` monogenic near `B(0, R)` in `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, the radial coefficients
`G_{σ,i}` of the pieces `x^σ A^σ_{(k)}` ([DSS92, II.2.3.4, p. 239]) are defined at positive radii
(`polySignRadialCoeff`) and are there the sums `∑_d G_{d,i}(s)` of the polynomial radial
coefficients of the Taylor pieces (`polySignRadialCoeff_eq_tsum`). This file bounds the
`G_{d,i}` on the closed orthant, up to the block axes, by `C (d + 2)^m q^d`
(`exists_abs_polySignTaylorValue_le` and a left inverse of the frame,
`exists_abs_eval_le_of_abs_polySignFrame_le`), so that the series
converges uniformly on `{s ≥ 0, √(∑_j s_j) ≤ r}`, `r < R`, and its sum is a continuous extension
of `G_{σ,i}` to `{s ≥ 0, √(∑_j s_j) < R}`.

* `exists_abs_eval_polySignTaylorCoeff_le` — **the bound up to the axes**: for `r < R` there are
  `C ≥ 0`, `0 ≤ q < 1` with `|G_{d,i}(s)| ≤ C (d + 2)^m q^d` for every `d`, `i` and `s` with all
  `s_j ≥ 0`, `√(∑_j s_j) ≤ r`.
* `polySignRadialSeries`, `continuousOn_polySignRadialSeries`,
  `polySignRadialSeries_eq_polySignRadialCoeff` — **the continuous extension**:
  `G̃_{σ,i}(s) = ∑_d G_{d,i}(s)` is continuous on `{s ≥ 0, √(∑_j s_j) < R}` and equals
  `G_{σ,i}` where all `s_j > 0`, by `continuousOn_tsum_eval_of_abs_le` (any series of
  polynomials bounded by `C (d + 2)^M q^d`).

## Deviations from the source

The source does not discuss the regularity of the `A^σ_{(k)}` at the block axes. Only
continuity is proved here; differentiability across `s_j = 0` (needed for
`Polyaxial/Toroidal/ToroidalLaurentOrthant.lean`) requires the same bounds for the derivatives of the
`G_{d,i}`, which are not done.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- **Bounds on polynomial coefficients from bounds on their frame values**: polynomials
`P_{d,i}` whose frame values `ω^σ ∑_i P_{d,i}(ρ²) P_i(ω)` are bounded coordinatewise by
`C (d + 2)^m q^d` for all `ρ_l ≥ 0`, `√(∑_l ρ_l²) ≤ r` have `|P_{d,i}(s)| ≤ C' (d + 2)^m q^d` for
all `s_l ≥ 0`, `√(∑_l s_l) ≤ r`, through a left inverse of the injective frame. -/
theorem exists_abs_eval_le_of_abs_polySignFrame_le (hm : ∀ j, 0 < m j) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (P : ℕ → Fin (polySignDim m k) → MvPolynomial (Fin N) ℝ) {r : ℝ}
    (h : ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (d : ℕ) (s : Finset (Fin (polyDim m)))
      (p : PolySphere m) (ρ : Fin N → ℝ), (∀ l, 0 ≤ ρ l) → Real.sqrt (∑ l, ρ l ^ 2) ≤ r →
      |euclideanCliffordCoordinateEquiv (polyDim m)
        (polySignFrame m σ k (fun i => MvPolynomial.eval (fun l => ρ l ^ 2) (P d i)) p) s| ≤
        C * ((d : ℝ) + 2) ^ polyDim m * q ^ d) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (d : ℕ) (i : Fin (polySignDim m k))
      (s : Fin N → ℝ), (∀ l, 0 ≤ s l) → Real.sqrt (∑ l, s l) ≤ r →
      |MvPolynomial.eval s (P d i)| ≤ C * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := h
  obtain ⟨F, L, hL⟩ := exists_finset_leftInverse _ (polySignFrame_injective hm σ k)
  obtain ⟨L', hL'⟩ : ∃ L' : (F → EuclideanCliffordCoordinates (polyDim m)) →ₗ[ℝ]
      Fin (polySignDim m k) → ℝ, L' = L ∘ₗ LinearMap.pi fun x : F =>
        (euclideanCliffordCoordinateEquiv (polyDim m)).symm.toLinearMap ∘ₗ LinearMap.proj x :=
    ⟨_, rfl⟩
  have hinv : ∀ g : Fin (polySignDim m k) → ℝ, L' (fun x : F =>
      euclideanCliffordCoordinateEquiv (polyDim m) (polySignFrame m σ k g x)) = g := by
    intro g
    conv_rhs => rw [← hL g]
    rw [hL']
    simp only [LinearMap.coe_comp, Function.comp_apply]
    congr 1
    funext x
    simp
  obtain ⟨Lc, hLc⟩ : ∃ Lc : (F → EuclideanCliffordCoordinates (polyDim m)) →L[ℝ]
      Fin (polySignDim m k) → ℝ, ∀ v, Lc v = L' v :=
    ⟨LinearMap.toContinuousLinearMap L', fun v => rfl⟩
  refine ⟨‖Lc‖ * C, q, by positivity, hq0, hq1, fun d i s hs0 hs => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin N → ℝ, ρ = fun l => √(s l) := ⟨_, rfl⟩
  have hρ0 : ∀ l, 0 ≤ ρ l := fun l => by rw [hρ]; exact Real.sqrt_nonneg _
  have hρs : (fun l => ρ l ^ 2) = s := funext fun l => by rw [hρ, Real.sq_sqrt (hs0 l)]
  have hρr : Real.sqrt (∑ l, ρ l ^ 2) ≤ r := by
    rw [show (∑ l, ρ l ^ 2) = ∑ l, s l from congrArg (fun t : Fin N → ℝ => ∑ l, t l) hρs]
    exact hs
  obtain ⟨g, hg⟩ : ∃ g : Fin (polySignDim m k) → ℝ,
      g = fun i => MvPolynomial.eval s (P d i) := ⟨_, rfl⟩
  have hgv : ∀ x : PolySphere m, polySignFrame m σ k g x =
      polySignFrame m σ k (fun i => MvPolynomial.eval (fun l => ρ l ^ 2) (P d i)) x :=
    fun x => by rw [hρs, hg]
  have hM : ‖fun x : F => euclideanCliffordCoordinateEquiv (polyDim m)
      (polySignFrame m σ k g x)‖ ≤ C * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => ?_
    rw [hgv, Real.norm_eq_abs]
    exact hbd d t x ρ hρ0 hρr
  have hgi : |g i| ≤ ‖g‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm g i
  calc |MvPolynomial.eval s (P d i)| = |g i| := by rw [hg]
    _ ≤ ‖g‖ := hgi
    _ = ‖Lc (fun x : F => euclideanCliffordCoordinateEquiv (polyDim m)
          (polySignFrame m σ k g x))‖ := by rw [hLc, hinv]
    _ ≤ ‖Lc‖ * ‖fun x : F => euclideanCliffordCoordinateEquiv (polyDim m)
          (polySignFrame m σ k g x)‖ := Lc.le_opNorm _
    _ ≤ ‖Lc‖ * (C * ((d : ℝ) + 2) ^ polyDim m * q ^ d) :=
          mul_le_mul_of_nonneg_left hM (norm_nonneg _)
    _ = ‖Lc‖ * C * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by ring


section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The polynomial radial coefficients are bounded up to the block axes** ([DSS92, II.2.3.4,
p. 239]): for `r < R` there are `C ≥ 0`, `0 ≤ q < 1` with `|G_{d,i}(s)| ≤ C (d + 2)^m q^d` for
every `d`, `i` and `s` with all `s_j ≥ 0` and `√(∑_j s_j) ≤ r`. -/
theorem exists_abs_eval_polySignTaylorCoeff_le (σ : Fin N → Bool) (k : Fin N → ℕ) {r : ℝ}
    (hr : r < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (d : ℕ) (i : Fin (polySignDim m k))
      (s : Fin N → ℝ), (∀ j, 0 ≤ s j) → Real.sqrt (∑ j, s j) ≤ r →
      |MvPolynomial.eval s (polySignTaylorCoeff m f σ k d i)| ≤
        C * ((d : ℝ) + 2) ^ polyDim m * q ^ d :=
  exists_abs_eval_le_of_abs_polySignFrame_le hm σ k
    (fun d i => polySignTaylorCoeff m f σ k d i)
    (exists_abs_polySignTaylorValue_le hm hn hΩ hf hD hB σ k hr)

end Expansion

/-- **A series of polynomials bounded by `C (d + 2)^M q^d` is continuous up to the axes**: if
for every `r < R` there are `C ≥ 0`, `0 ≤ q < 1` with `|P_d(s)| ≤ C (d + 2)^M q^d` for all
`s_l ≥ 0`, `√(∑_l s_l) ≤ r`, then `s ↦ ∑_d P_d(s)` is continuous on
`{s : s_l ≥ 0, √(∑_l s_l) < R}`, the series converging uniformly on each smaller set. -/
theorem continuousOn_tsum_eval_of_abs_le (M : ℕ) (P : ℕ → MvPolynomial (Fin N) ℝ) {R : ℝ}
    (h : ∀ r < R, ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (d : ℕ) (s : Fin N → ℝ),
      (∀ l, 0 ≤ s l) → Real.sqrt (∑ l, s l) ≤ r →
      |MvPolynomial.eval s (P d)| ≤ C * ((d : ℝ) + 2) ^ M * q ^ d) :
    ContinuousOn (fun s => ∑' d, MvPolynomial.eval s (P d))
      {s | (∀ l, 0 ≤ s l) ∧ Real.sqrt (∑ l, s l) < R} := by
  intro s0 hs0
  obtain ⟨r, hr0, hrR⟩ := exists_between hs0.2
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := h r hrR
  obtain ⟨K, hK⟩ : ∃ K : Set (Fin N → ℝ), K = {s | (∀ l, 0 ≤ s l) ∧ Real.sqrt (∑ l, s l) ≤ r} :=
    ⟨_, rfl⟩
  have hu : Summable fun d : ℕ => C * ((d : ℝ) + 2) ^ M * q ^ d := by
    have h := (summable_add_two_pow_mul_geometric M hq0 hq1).mul_left C
    simpa only [mul_assoc] using h
  have hunif := tendstoUniformlyOn_tsum_nat hu (f := fun d s => MvPolynomial.eval s (P d))
    (s := K) fun d s hs => by
      rw [hK] at hs
      rw [Real.norm_eq_abs]
      exact hbd d s hs.1 hs.2
  have hcont : ContinuousOn (fun s => ∑' d, MvPolynomial.eval s (P d)) K := by
    refine hunif.continuousOn (Eventually.of_forall (fun t => ?_)).frequently
    exact (continuous_finsetSum _ fun d _ =>
      (ClassicalAnalysis.contDiff_eval_mvPolynomial _ (k := 0)).continuous).continuousOn
  have hs0K : s0 ∈ K := by rw [hK]; exact ⟨hs0.1, hr0.le⟩
  refine (hcont s0 hs0K).mono_of_mem_nhdsWithin ?_
  have hopen : IsOpen {s : Fin N → ℝ | Real.sqrt (∑ l, s l) < r} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hr0)] with s hs hsr
  rw [hK]
  exact ⟨hs.1, hsr.le⟩

/-- **The continuous extension of the radial coefficients**: `G̃_{σ,i}(s) = ∑_d G_{d,i}(s)`. -/
def polySignRadialSeries (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (i : Fin (polySignDim m k)) (s : Fin N → ℝ) : ℝ :=
  ∑' d, MvPolynomial.eval s (polySignTaylorCoeff m f σ k d i)

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- `G̃_{σ,i} = G_{σ,i}` where all `s_j > 0`. -/
theorem polySignRadialSeries_eq_polySignRadialCoeff (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) {s : Fin N → ℝ} (hs : ∀ j, 0 < s j)
    (hR : Real.sqrt (∑ j, s j) < R) :
    polySignRadialSeries m f σ k i s = polySignRadialCoeff m f σ k i s :=
  (polySignRadialCoeff_eq_tsum hm hn hΩ hf hD hB σ k i hs hR).symm

/-- **The radial coefficients extend continuously to the block axes** ([DSS92, II.2.3.4,
p. 239]): `G̃_{σ,i}(s) = ∑_d G_{d,i}(s)` is continuous on `{s : s_j ≥ 0, √(∑_j s_j) < R}`, the
series converging uniformly on `{s ≥ 0, √(∑_j s_j) ≤ r}`, `r < R`. -/
theorem continuousOn_polySignRadialSeries (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) :
    ContinuousOn (polySignRadialSeries m f σ k i)
      {s | (∀ j, 0 ≤ s j) ∧ Real.sqrt (∑ j, s j) < R} :=
  continuousOn_tsum_eval_of_abs_le _ (fun d => polySignTaylorCoeff m f σ k d i) fun _ hr => by
    obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
      exists_abs_eval_polySignTaylorCoeff_le hm hn hΩ hf hD hB σ k hr
    exact ⟨C, q, hC, hq0, hq1, fun d => hbd d i⟩

end Expansion

end CliffordAnalysis

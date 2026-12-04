/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialDerivativeBound

/-!
# The radial coefficients are differentiable up to the block axes

For `f` monogenic near `B(0, R)` in `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, the continuous extension
`G̃_{σ,i}(s) = ∑_d G_{d,i}(s)` of the radial coefficients of the pieces `x^σ A^σ_{(k)}`
([DSS92, II.2.3.4, p. 239]; `Polyaxial/Block/BlockRadialCoefficientBound.lean`) has partial derivatives
`D_j G̃_{σ,i}(s) = ∑_d (∂_j G_{d,i})(s)` that are continuous on `{s ≥ 0, √(∑_l s_l) < R}`, and
along the curves `t ↦ (s_1, …, s_j − a² + t², …, s_N)`, `a² ≤ s_j` — the squared radii along
the coordinate lines of `ℝ^m` — `G̃_{σ,i}` has the derivative `2a D_j G̃_{σ,i}(s)` at `t = a`, up to
and on the axes: the series of derivatives converges uniformly
(`exists_abs_eval_pderiv_polySignTaylorCoeff_le`).

* `polySignRadialSeriesDeriv`, `continuousOn_polySignRadialSeriesDeriv` — the partial derivatives
  `D_j G̃_{σ,i} = ∑_d ∂_j G_{d,i}`, continuous on `{s ≥ 0, √(∑_l s_l) < R}`.
* `hasDerivAt_polySignRadialSeries_update` — **the derivative along the squared radii**:
  `d/dt G̃_{σ,i}(…, s_j − a² + t², …) = 2a D_j G̃_{σ,i}(s)` at `t = a`, for `s ≥ 0`,
  `√(∑_l s_l) < R`, `a² ≤ s_j`.

## Deviations from the source

The source does not discuss the regularity of the `A^σ_{(k)}` at the block axes. The
differentiability is stated along the curves of squared radii that the coordinate lines of
`ℝ^m` trace, which is what the computation of `∂ₓ` of a radial sum uses; differentiability in
`s` within the closed orthant in the sense of `fderivWithin` is not stated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- **The partial derivatives of the radial coefficients**:
`D_j G̃_{σ,i}(s) = ∑_d (∂_j G_{d,i})(s)`. -/
def polySignRadialSeriesDeriv (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (i : Fin (polySignDim m k)) (j : Fin N) (s : Fin N → ℝ) : ℝ :=
  ∑' d, MvPolynomial.eval s (MvPolynomial.pderiv j (polySignTaylorCoeff m f σ k d i))

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The partial derivatives are continuous up to the block axes**: `D_j G̃_{σ,i}` is continuous on
`{s : s_l ≥ 0, √(∑_l s_l) < R}`. -/
theorem continuousOn_polySignRadialSeriesDeriv (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) (j : Fin N) :
    ContinuousOn (polySignRadialSeriesDeriv m f σ k i j)
      {s | (∀ l, 0 ≤ s l) ∧ Real.sqrt (∑ l, s l) < R} :=
  continuousOn_tsum_eval_of_abs_le _
    (fun d => MvPolynomial.pderiv j (polySignTaylorCoeff m f σ k d i)) fun _ hr => by
    obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
      exists_abs_eval_pderiv_polySignTaylorCoeff_le hm hn hΩ hf hD hB σ k j hr
    exact ⟨C, q, hC, hq0, hq1, fun d => hbd d i⟩

/-- **The derivative along the squared radii, up to the block axes**: for `s ≥ 0`,
`√(∑_l s_l) < R` and `a² ≤ s_j`, `t ↦ G̃_{σ,i}(…, s_j − a² + t², …)` has derivative
`2a D_j G̃_{σ,i}(s)` at `t = a`. -/
theorem hasDerivAt_polySignRadialSeries_update (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) (j : Fin N) {s : Fin N → ℝ} (hs0 : ∀ l, 0 ≤ s l)
    (hsR : Real.sqrt (∑ l, s l) < R) {a : ℝ} (ha : a ^ 2 ≤ s j) :
    HasDerivAt
      (fun t => polySignRadialSeries m f σ k i (Function.update s j (s j - a ^ 2 + t ^ 2)))
      (2 * a * polySignRadialSeriesDeriv m f σ k i j s) a := by
  obtain ⟨r, hr0, hrR⟩ := exists_between hsR
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ :=
    exists_abs_eval_polySignTaylorCoeff_le hm hn hΩ hf hD hB σ k hrR
  obtain ⟨C', q', hC', hq0', hq1', hbd'⟩ :=
    exists_abs_eval_pderiv_polySignTaylorCoeff_le hm hn hΩ hf hD hB σ k j hrR
  obtain ⟨p, hp⟩ : ∃ p : ℝ → Fin N → ℝ, p = fun t => Function.update s j (s j - a ^ 2 + t ^ 2) :=
    ⟨_, rfl⟩
  have hpj : ∀ t, p t j = s j - a ^ 2 + t ^ 2 := fun t => by
    simp only [hp, Function.update_self]
  have hpl : ∀ t l, l ≠ j → p t l = s l := fun t l hl => by
    simp only [hp]; rw [Function.update_of_ne hl]
  have hsum_p : ∀ t, ∑ l, p t l = ∑ l, s l - a ^ 2 + t ^ 2 := fun t => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _
      (Finset.mem_univ j), hpj, Finset.sum_congr rfl fun l hl => hpl t l
      (Finset.ne_of_mem_erase hl)]
    ring
  have hpa : p a = s := by rw [hp]; simp
  obtain ⟨I, hI⟩ : ∃ I : Set ℝ, I = {t | Real.sqrt (∑ l, p t l) < r} := ⟨_, rfl⟩
  have hpcont : Continuous fun t => ∑ l, p t l := by
    simp only [hsum_p]; fun_prop
  have hIopen : IsOpen I := by rw [hI]; exact isOpen_lt (by fun_prop) continuous_const
  have haI : a ∈ I := by rw [hI, Set.mem_ofPred_eq, hpa]; exact hr0
  have hsa : a ^ 2 ≤ ∑ l, s l :=
    ha.trans (Finset.single_le_sum (fun l _ => hs0 l) (Finset.mem_univ j))
  have hpI : ∀ t ∈ I, (∀ l, 0 ≤ p t l) ∧ Real.sqrt (∑ l, p t l) ≤ r := fun t ht => by
    rw [hI] at ht
    refine ⟨fun l => ?_, ht.le⟩
    by_cases hl : l = j
    · rw [hl, hpj]; nlinarith [sq_nonneg t]
    · rw [hpl t l hl]; exact hs0 l
  have htI : ∀ t ∈ I, |t| ≤ r := fun t ht => by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (by rw [hsum_p]; linarith)).trans (hpI t ht).2
  have hr0' : 0 ≤ r := (Real.sqrt_nonneg _).trans hr0.le
  -- the derivatives of the terms along the curve
  have hterm : ∀ d t, HasDerivAt
      (fun t => MvPolynomial.eval (p t) (polySignTaylorCoeff m f σ k d i))
      (2 * t * MvPolynomial.eval (p t) (MvPolynomial.pderiv j (polySignTaylorCoeff m f σ k d i)))
      t := by
    intro d t
    have h1 := mvPolynomial_hasDerivAt_update (polySignTaylorCoeff m f σ k d i) j (p t)
    have hupd : ∀ u, Function.update (p t) j u = Function.update s j u := fun u => by
      rw [hp]; simp
    simp only [hupd, hpj] at h1
    have h2 : HasDerivAt (fun t : ℝ => s j - a ^ 2 + t ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add (s j - a ^ 2))
    have h3 := h1.comp t h2
    have hfun : (fun t => MvPolynomial.eval (p t) (polySignTaylorCoeff m f σ k d i)) =
        (fun u => MvPolynomial.eval (Function.update s j u) (polySignTaylorCoeff m f σ k d i)) ∘
          (fun t : ℝ => s j - a ^ 2 + t ^ 2) := by
      funext t; rw [hp]; rfl
    rw [hfun]
    convert h3 using 1
    ring
  have hu' : Summable fun d : ℕ => 2 * r * (C' * ((d : ℝ) + 2) ^ polyDim m * q' ^ d) := by
    have h := (summable_add_two_pow_mul_geometric (polyDim m) hq0' hq1').mul_left C'
    exact (by simpa only [mul_assoc] using h : Summable _).mul_left (2 * r)
  have hunif := tendstoUniformlyOn_tsum_nat hu' (s := I) (f := fun d t =>
    2 * t * MvPolynomial.eval (p t) (MvPolynomial.pderiv j (polySignTaylorCoeff m f σ k d i)))
    fun d t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      have h1 := hbd' d i (p t) (hpI t ht).1 (hpI t ht).2
      have hle := mul_le_mul (htI t ht) h1 (abs_nonneg _) hr0'
      linarith
  have hu : Summable fun d : ℕ => C * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by
    have h := (summable_add_two_pow_mul_geometric (polyDim m) hq0 hq1).mul_left C
    simpa only [mul_assoc] using h
  have hconv : ∀ t ∈ I, Tendsto (fun M => ∑ d ∈ Finset.range M,
      MvPolynomial.eval (p t) (polySignTaylorCoeff m f σ k d i)) atTop
      (𝓝 (polySignRadialSeries m f σ k i (p t))) := by
    intro t ht
    refine (Summable.of_norm_bounded hu fun d => ?_).hasSum.tendsto_sum_nat
    rw [Real.norm_eq_abs]
    exact hbd d i (p t) (hpI t ht).1 (hpI t ht).2
  have h := hasDerivAt_of_tendstoUniformlyOn hIopen hunif
    (Eventually.of_forall fun M t _ => HasDerivAt.fun_sum fun d _ => hterm d t) hconv haI
  have hval : (∑' d, 2 * a * MvPolynomial.eval (p a)
      (MvPolynomial.pderiv j (polySignTaylorCoeff m f σ k d i))) =
      2 * a * polySignRadialSeriesDeriv m f σ k i j s := by
    rw [tsum_mul_left, hpa, polySignRadialSeriesDeriv]
  rwa [hval, hp] at h

end Expansion

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.InverseFueter

/-!
# The kernel of the Fueter map

[CPSS14]: for odd `m = 2M + 1`, `Pₖ` homogeneous monogenic of degree `k`, `N = k + M ≥ 1` and
`Ξ` an open set of the upper half plane, the Fueter map `h ↦ Ft[h, Pₖ]` (`fueterMap`) vanishes
exactly on the polynomials with real coefficients of degree at most `2k + m − 2`:

* `fueterMap_aeval_eq_zero` — `Ft[p, Pₖ] = 0` on `Ω̃` for `p ∈ ℝ_{2k+m−2}[z]`;
* `fueterMap_eq_zero_iff` — Corollary 1: for `Pₖ ≠ 0` and `Ξ` connected, `Ft[h, Pₖ] = 0` on `Ω̃`
  exactly when `h` is such a polynomial on `Ξ`;
* `fueterMap_eq_iff` — Remark 3: `Ft[h₁, Pₖ] = Ft[h₂, Pₖ]` exactly when `h₁ − h₂` is.

The inclusion is read off the explicit form (7) on the slices `x₀ = const`, where the real and
imaginary parts of `p(x₀ + ir)` are even and odd polynomials in `r` of degree `< 2N`; the converse
uses the converse of Theorem 3 with `A = B = 0` on one rectangle of `Ξ` and the identity theorem.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex

open ClassicalAnalysis

namespace CliffordAnalysis

variable {M k : ℕ} {P : CliffordPolynomial (2 * M + 1)}

private theorem re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by simp

private theorem im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by simp

private theorem I_mul_pow_two_mul (y : ℝ) (j : ℕ) :
    ((y : ℂ) * I) ^ (2 * j) = (-1) ^ j * (y : ℂ) ^ (2 * j) := by
  rw [mul_pow, pow_mul I, I_sq, mul_comm]

/-- On the slice `x₀ = x`, `p(x + iy) = ∑_{j<N} Cⱼ y^{2j} + i ∑_{j<N} Dⱼ y^{2j+1}` for a real
polynomial `p` of degree `< 2N` (Taylor expansion at `x`). -/
private theorem aeval_add_mul_I_eq {N : ℕ} {p : Polynomial ℝ} (hp : p.natDegree < 2 * N)
    (x : ℝ) : ∃ C D : ℕ → ℝ, ∀ y : ℝ,
      Polynomial.aeval ((x : ℂ) + (y : ℂ) * I) p =
        ((∑ j ∈ Finset.range N, C j * y ^ (2 * j) : ℝ) : ℂ) +
          ((∑ j ∈ Finset.range N, D j * y ^ (2 * j + 1) : ℝ) : ℂ) * I := by
  set q := Polynomial.taylor x p
  have hq : q.natDegree < 2 * N := by rwa [Polynomial.natDegree_taylor]
  refine ⟨fun j => (-1) ^ j * q.coeff (2 * j), fun j => (-1) ^ j * q.coeff (2 * j + 1),
    fun y => ?_⟩
  have e : Polynomial.aeval ((x : ℂ) + (y : ℂ) * I) p = Polynomial.aeval ((y : ℂ) * I) q := by
    simp only [q, Polynomial.taylor_apply, Polynomial.aeval_comp, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C, Complex.coe_algebraMap]
    ring_nf
  rw [e, Polynomial.aeval_eq_sum_range' hq, sum_range_two_mul]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.real_smul, Complex.real_smul, pow_succ, I_mul_pow_two_mul]
  ring

private theorem repeatedPhi_zero (a : ℝ) (n : ℕ) : repeatedPhi 0 a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => funext x; simp [repeatedPhi, ih]

private theorem repeatedPsi_zero (a : ℝ) (n : ℕ) : repeatedPsi 0 a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => funext x; simp [repeatedPsi, ih]

private theorem radialAxialMul_zero_zero (Q : EuclideanPoint (2 * M + 1) →
    EuclideanCliffordAlgebra (2 * M + 1)) : radialAxialMul (2 * M + 1) 0 0 Q = 0 := by
  funext q; simp [radialAxialMul]

private theorem aeval_eq_eval_map (p : Polynomial ℝ) :
    (fun z : ℂ => Polynomial.aeval z p) = fun z => (p.map (algebraMap ℝ ℂ)).eval z := by
  funext z; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private theorem differentiable_aeval (p : Polynomial ℝ) :
    Differentiable ℂ fun z : ℂ => Polynomial.aeval z p := by
  rw [aeval_eq_eval_map]; exact Polynomial.differentiable _

/-- `Ft[h, Pₖ] = 0` on `Ω̃` when `h` agrees on `Ξ` with a real polynomial of degree `< 2N`. -/
private theorem fueterMap_eq_zero_of_eqOn (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hN : 1 ≤ k + M) {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h Ξc) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * k + (2 * M + 1) - 2)
    (hhp : EqOn h (fun z => Polynomial.aeval z p) Ξc) :
    EqOn (fueterMap (2 * M + 1) k h P) 0
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) := by
  set Ξ := planeToC ⁻¹' Ξc
  have hΞ' : IsOpen Ξ := isOpen_preimage_planeToC hΞ
  have hpos : ∀ t ∈ Ξ, 0 < t 1 := fun t ht => by simpa [planeToC] using hΞc _ ht
  have h0 : ∀ t ∈ Ξ, t 1 ≠ 0 := fun t ht => (hpos t ht).ne'
  have key : ∀ t ∈ Ξ, (invCoordDeriv 1)^[k + M] (holPlaneRe h) t = 0 ∧
      (derivInvCoord 1)^[k + M] (holPlaneIm h) t = 0 := by
    intro t ht
    obtain ⟨C, D, hCD⟩ := aeval_add_mul_I_eq (N := k + M) (p := p) (by omega) (t 0)
    have hmem : {y : ℝ | ![t 0, y] ∈ Ξ} ∈ 𝓝 (t 1) := by
      refine (hΞ'.preimage (by fun_prop :
        Continuous fun y : ℝ => (![t 0, y] : Fin 2 → ℝ))).mem_nhds ?_
      simpa [vec_zero_one] using ht
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    have ht1 := hpos t ht
    set δ := min ε (t 1) / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδε : δ < ε := by have := min_le_left ε (t 1); linarith
    have hδt : δ < t 1 := by have := min_le_right ε (t 1); linarith
    have hab : t 1 - δ < t 1 + δ := by linarith
    have hJ : ∀ y ∈ Ioo (t 1 - δ) (t 1 + δ), ![t 0, y] ∈ Ξ := fun y hy =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have hz : (0 : ℝ) ∉ Ioo (t 1 - δ) (t 1 + δ) := fun h => by linarith [h.1]
    have htJ : t 1 ∈ Ioo (t 1 - δ) (t 1 + δ) := ⟨by linarith, by linarith⟩
    have hf : ContinuousOn (0 : ℝ → ℝ) (Icc (t 1 - δ) (t 1 + δ)) := continuousOn_const
    have hpt : ∀ y : ℝ, planeToC ![t 0, y] = (t 0 : ℂ) + (y : ℂ) * I := fun y => by
      simp [planeToC]
    constructor
    · have hg : ∀ y ∈ Ioo (t 1 - δ) (t 1 + δ),
          holPlaneRe h ![t 0, y] = ∑ j ∈ Finset.range (k + M), C j * y ^ (2 * j) :=
        fun y hy => by
          rw [holPlaneRe, hhp (hJ y hy)]
          rw [hpt]; beta_reduce; rw [hCD, re_ofReal_add_mul_I]
      have hsl := invCoordDeriv_iterate_eq hΞ' h0 (contDiffOn_holPlaneRe hΞ hh) isOpen_Ioo hJ hg
        (k + M) (t 1) htJ
      rw [vec_zero_one] at hsl
      rw [hsl, ((invDeriv_iterate_solution_iff hab hf hz (k + M)).2
        ⟨C, fun y _ => by simp [repeatedPhi_zero]⟩).2 htJ]
      rfl
    · have hg : ∀ y ∈ Ioo (t 1 - δ) (t 1 + δ),
          holPlaneIm h ![t 0, y] = ∑ j ∈ Finset.range (k + M), D j * y ^ (2 * j + 1) :=
        fun y hy => by
          rw [holPlaneIm, hhp (hJ y hy)]
          rw [hpt]; beta_reduce; rw [hCD, im_ofReal_add_mul_I]
      have hsl := derivInvCoord_iterate_eq hΞ' h0 (contDiffOn_holPlaneIm hΞ hh) isOpen_Ioo hJ hg
        (k + M) (t 1) htJ
      rw [vec_zero_one] at hsl
      rw [hsl, ((derivInv_iterate_solution_iff hab hf hz (k + M)).2
        ⟨D, fun y _ => by simp [repeatedPsi_zero]⟩).2 htJ]
      rfl
  intro q hq
  rw [fueterMap_eqOn hP hΞ hΞc hh hq, radialAxialMul_congr (Ξ := Ξ) (u' := 0) (v' := 0)
    (fun t ht => by simp [(key t ht).1]) (fun t ht => by simp [(key t ht).2]) _ hq,
    radialAxialMul_zero_zero]

/-- **[CPSS14, p. 9]**, the sentence before Corollary 1, attributed there to its [6, 13]: for
`m = 2M + 1` and `N = k + M ≥ 1`, `Ft[zⁿ, Pₖ] = 0` for `0 ≤ n ≤ 2k + m − 2`, so
`ℝ_{2k+m−2}[z]` lies in the kernel of the Fueter map: `Ft[p, Pₖ] = 0` on `Ω̃`. -/
theorem fueterMap_aeval_eq_zero (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hN : 1 ≤ k + M) {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2 * k + (2 * M + 1) - 2) :
    EqOn (fueterMap (2 * M + 1) k (fun z => Polynomial.aeval z p) P) 0
      (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) :=
  fueterMap_eq_zero_of_eqOn hP hN hΞ hΞc (differentiable_aeval p).differentiableOn hp
    (fun _ _ => rfl)

/-- The real polynomial `∑_{j<N} (−1)ʲ (aⱼ (z − x)^{2j} + bⱼ (z − x)^{2j+1})`. -/
private def slicePoly (N : ℕ) (x : ℝ) (a b : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range N,
    (Polynomial.C ((-1) ^ j * a j) * (Polynomial.X - Polynomial.C x) ^ (2 * j) +
      Polynomial.C ((-1) ^ j * b j) * (Polynomial.X - Polynomial.C x) ^ (2 * j + 1))

private theorem natDegree_slicePoly (N : ℕ) (x : ℝ) (a b : ℕ → ℝ) :
    (slicePoly N x a b).natDegree ≤ 2 * N - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have h1 : ∀ e c, (Polynomial.C c * (Polynomial.X - Polynomial.C x) ^ e).natDegree ≤ e :=
    fun e c => (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_pow_le).trans (by rw [Polynomial.natDegree_X_sub_C, mul_one]))
  exact Polynomial.natDegree_add_le_of_degree_le ((h1 _ _).trans (by omega))
    ((h1 _ _).trans (by omega))

private theorem aeval_slicePoly (N : ℕ) (x : ℝ) (a b : ℕ → ℝ) (s : ℝ) :
    Polynomial.aeval ((x : ℂ) + (s : ℂ) * I) (slicePoly N x a b) =
      ((∑ j ∈ Finset.range N, a j * s ^ (2 * j) : ℝ) : ℂ) +
        ((∑ j ∈ Finset.range N, b j * s ^ (2 * j + 1) : ℝ) : ℂ) * I := by
  simp only [slicePoly, map_sum, map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, Complex.coe_algebraMap]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (x : ℂ) + (s : ℂ) * I - x = (s : ℂ) * I by ring, pow_succ, I_mul_pow_two_mul]
  have hsq : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((a j : ℂ) * (s : ℂ) ^ (2 * j) + (b j : ℂ) * (s : ℂ) ^ (2 * j) * s * I) * hsq

/-- **[CPSS14, Corollary 1], p. 9**: for `m = 2M + 1`, `N = k + M ≥ 1`, `Pₖ ≠ 0` homogeneous
monogenic of degree `k`, and `h` holomorphic on a connected open `Ξ` of the upper half plane,
`Ft[h, Pₖ] = 0` on `Ω̃` exactly when `h` is (on `Ξ`) a polynomial with real coefficients of degree
at most `2k + m − 2`: the kernel of the Fueter map is `ℝ_{2k+m−2}[z]`. -/
theorem fueterMap_eq_zero_iff (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hP0 : P ≠ 0) (hN : 1 ≤ k + M) {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞp : IsPreconnected Ξc)
    (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) :
    EqOn (fueterMap (2 * M + 1) k h P) 0 (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) ↔
      ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * k + (2 * M + 1) - 2 ∧
        EqOn h (fun z => Polynomial.aeval z p) Ξc := by
  refine ⟨fun hFt => ?_, fun ⟨p, hp, hhp⟩ => fueterMap_eq_zero_of_eqOn hP hN hΞ hΞc hh hp hhp⟩
  rcases Ξc.eq_empty_or_nonempty with hE | ⟨z₀, hz₀⟩
  · exact ⟨0, by simp, by simp [hE]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΞ z₀ hz₀
  have hy0 := hΞc z₀ hz₀
  set δ := min ε z₀.im / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : 2 * δ < ε := by have := min_le_left ε z₀.im; linarith
  have hδt : δ < z₀.im := by have := min_le_right ε z₀.im; linarith
  set x₀ := z₀.re
  set a := x₀ - δ
  set b := x₀ + δ
  set c := z₀.im - δ
  set d := z₀.im + δ
  have hrect : planeSet (openRect a b c d) ⊆ Ξc := fun w hw => by
    obtain ⟨h1, h2⟩ := hw
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo] at h1 h2
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [sub_re, sub_im]
    have e1 : |w.re - z₀.re| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have e2 : |w.im - z₀.im| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  have hsub : openRect a b c d ⊆ planeToC ⁻¹' Ξc := fun t ht =>
    hrect (by simpa [planeSet, planeToC_re_im] using ht)
  have hc : 0 < c := by simp only [c]; linarith
  have hcd : c < d := by simp only [c, d]; linarith
  have hd0 : ∀ i : Fin 2, ∀ t, coordDeriv i (0 : (Fin 2 → ℝ) → ℝ) t = 0 := fun i t => by
    simp [coordDeriv]
  obtain ⟨α, β, -, -, -, -, -, hu, hv⟩ := exists_inverseFueterCoeff_of_fueterMap_eq
    (A := 0) (B := 0) hP hP0 hN hc hcd isOpen_univ (subset_univ _) contDiffOn_const
    contDiffOn_const (fun t _ => by simp [hd0]) (fun t _ => by simp [hd0]) (hh.mono hrect)
    (fun q hq => by rw [radialAxialMul_zero_zero]; exact hFt (hsub hq))
  set p := slicePoly (k + M) x₀ (fun j => α j x₀) (fun j => β j x₀)
  have hline : ∀ s ∈ Ioo c d, h ((x₀ : ℂ) + (s : ℂ) * I) =
      Polynomial.aeval ((x₀ : ℂ) + (s : ℂ) * I) p := by
    intro s hs
    have hmem : ![x₀, s] ∈ openRect a b c d :=
      ⟨by simp only [Matrix.cons_val_zero, mem_Ioo, a, b]; constructor <;> linarith,
        by simpa using hs⟩
    have hre := hu hmem
    have him := hv hmem
    simp only [holPlaneRe, holPlaneIm, inverseFueterRe, inverseFueterIm, vekuaIntegralA,
      vekuaIntegralB, Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hre him
    have hpt : planeToC ![x₀, s] = (x₀ : ℂ) + (s : ℂ) * I := by simp [planeToC]
    rw [hpt] at hre him
    rw [aeval_slicePoly, ← Complex.re_add_im (h _), hre, him]
  refine ⟨p, (natDegree_slicePoly _ _ _ _).trans (by omega), ?_⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, h z = Polynomial.aeval z p := by
    have ht : Tendsto (fun s : ℝ => (x₀ : ℂ) + (s : ℂ) * I) (𝓝[≠] z₀.im) (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((by fun_prop : Continuous fun s : ℝ => (x₀ : ℂ) + (s : ℂ) * I).tendsto z₀.im)
        rw [Complex.re_add_im] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs e
        exact hs (by simpa using congrArg Complex.im e)
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show c < z₀.im by linarith)
      (show z₀.im < d by linarith))] with s hs using hline s hs
  exact (hh.analyticOnNhd hΞ).eqOn_of_preconnected_of_frequently_eq
    ((differentiable_aeval p).differentiableOn.analyticOnNhd isOpen_univ |>.mono
      (subset_univ _)) hΞp hz₀ hfreq

/-- **[CPSS14, Remark 3], p. 9**: under the hypotheses of Corollary 1, two holomorphic `h₁`, `h₂`
on `Ξ` have the same Fueter image `Ft[h₁, Pₖ] = Ft[h₂, Pₖ]` on `Ω̃` exactly when `h₁ − h₂` is a
polynomial with real coefficients of degree at most `2k + m − 2` on `Ξ`. -/
theorem fueterMap_eq_iff (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    (hP0 : P ≠ 0) (hN : 1 ≤ k + M) {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞp : IsPreconnected Ξc)
    (hΞc : ∀ z ∈ Ξc, 0 < z.im) {h₁ h₂ : ℂ → ℂ} (hh₁ : DifferentiableOn ℂ h₁ Ξc)
    (hh₂ : DifferentiableOn ℂ h₂ Ξc) :
    EqOn (fueterMap (2 * M + 1) k h₁ P) (fueterMap (2 * M + 1) k h₂ P)
        (radialAxialDomain (2 * M + 1) (planeToC ⁻¹' Ξc)) ↔
      ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * k + (2 * M + 1) - 2 ∧
        EqOn (fun z => h₁ z - h₂ z) (fun z => Polynomial.aeval z p) Ξc := by
  refine Iff.trans ?_ (fueterMap_eq_zero_iff hP hP0 hN hΞ hΞp hΞc (hh₁.sub hh₂))
  have hlin := fueterMap_add_smul hP hΞ hΞc hh₁ hh₂ 1 (-1)
  have hfun : (fun z => ((1 : ℝ) : ℂ) * h₁ z + ((-1 : ℝ) : ℂ) * h₂ z) =
      fun z => h₁ z - h₂ z := by funext z; push_cast; ring
  rw [hfun] at hlin
  refine ⟨fun h q hq => ?_, fun h q hq => ?_⟩
  · rw [hlin hq]
    simp only [Pi.zero_apply, one_smul, neg_one_smul, h hq, add_neg_cancel]
  · have := hlin hq
    simp only [h hq, Pi.zero_apply, one_smul, neg_one_smul] at this
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this.symm)

end CliffordAnalysis

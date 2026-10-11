/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.GCKAppell

/-!
# The Cauchy kernel and the monogenic monomials as generalized CK extensions

[DDG23, Definition 4.3 and Proposition 4.6 (4.3), pp. 10–12]. The Cauchy kernel of `∂₀ + D`,
`x̄/|x|^{n+1} = a(x₀, |x|²) + x b(x₀, |x|²)` with `a = x₀ ρ^{−(n+1)/2}`, `b = −ρ^{−(n+1)/2}`,
`ρ = x₀² + |x|²` (`ckCauchyKernel`), is axial: `(a, b)` solves the axial Cauchy–Riemann system of
weight `n` on `ρ > 0` (`axialCauchyRiemannOn_ckKernel`), so it is monogenic off the origin
(`smoothCKMonogenicOnNhd_ckCauchyKernel`). On the axis it is `sgn(x₀) |x₀|^{−n}`, real-analytic off
`0`, so near every axis point `t₀ ≠ 0` it is the generalized CK extension of these values
(`eqOn_gckAnalytic_ckCauchyKernel`, through `eqOn_gckAnalytic_of_smoothAxial`), and so are its
derivatives in `x₀`, the source's monogenic monomials `P^{(−k)} ∝ ∂₀^{k−1} E`: `∂₀^{k−1} E =
GCK[(sgn(x₀) |x₀|^{−n})^{(k−1)}]` (`eqOn_iterate_smoothCKTimeDerivative_ckCauchyKernel`,
from `iterate_smoothCKTimeDerivative_gckAnalytic`, the Appell property iterated).

The source normalizes `E` by `1/σ_{m+1}`; the factor is left out here. Its explicit form of the
derivatives, `x₀^{−k−m+1}` up to constants and signs, is not written out.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Axial functions with real coefficients near the axis -/

/-- **An axial monogenic function with real coefficients is the generalized CK extension of its
values on the axis**, near every axis point, `n ≥ 1`. -/
theorem eqOn_gckAnalytic_of_smoothAxial (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hG : SmoothCKMonogenicOnNhd (smoothAxial n a b) (axialDomain n U)) {t₀ : ℝ}
    (ht₀ : (t₀, (0 : ℝ)) ∈ U) :
    AnalyticAt ℝ (fun t => 𝔈 (smoothAxial n a b (t, 0))) t₀ ∧
      ∃ ε > 0, EqOn (smoothAxial n a b) (gckAnalytic fun t => 𝔈 (smoothAxial n a b (t, 0)))
        (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  set aS : Finset (Fin n) → ℝ × ℝ → ℝ := fun S => if S = ∅ then a else fun _ => 0
  set bS : Finset (Fin n) → ℝ × ℝ → ℝ := fun S => if S = ∅ then b else fun _ => 0
  have hsum : smoothAxial n a b =
      fun p => ∑ S, smoothAxial n (aS S) (bS S) p * euclideanCliffordBasis n S := by
    funext p
    rw [Finset.sum_eq_single ∅]
    · simp [aS, bS, euclideanCliffordBasis_empty]
    · intro S _ hS
      simp [aS, bS, hS, smoothAxial]
    · simp
  have haS : ∀ S, ContDiffOn ℝ ∞ (aS S) U := fun S => by
    by_cases h : S = ∅
    · simpa [aS, h] using ha
    · simpa [aS, h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ)) _)
  have hbS : ∀ S, ContDiffOn ℝ ∞ (bS S) U := fun S => by
    by_cases h : S = ∅
    · simpa [bS, h] using hb
    · simpa [bS, h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ)) _)
  rw [hsum] at hG ⊢
  exact eqOn_gckAnalytic_of_axial hn hU haS hbS hG ht₀

/-- **The Appell property iterated**: `∂₀ʲ GCK[f₀] = GCK[f₀⁽ʲ⁾]` near `(t₀, 0)`, `n ≥ 1`. -/
theorem iterate_smoothCKTimeDerivative_gckAnalytic (hn : n ≠ 0)
    {f₀ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (hf : AnalyticAt ℝ f₀ t₀) (j : ℕ) :
    ∃ ε > 0, EqOn (smoothCKTimeDerivative^[j] (gckAnalytic f₀)) (gckAnalytic (deriv^[j] f₀))
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  induction j with
  | zero => exact ⟨1, one_pos, fun p _ => by simp only [Function.iterate_zero, id]⟩
  | succ j ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := ih
    have hj : AnalyticAt ℝ (deriv^[j] f₀) t₀ := by
      clear h₁
      induction j with
      | zero => exact hf
      | succ j ihj =>
        rw [Function.iterate_succ_apply']
        exact ihj.deriv
    obtain ⟨ε₂, hε₂, h₂⟩ := smoothCKTimeDerivative_gckAnalytic hn hj
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_⟩
    have hp₁ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₁) :=
      Metric.ball_subset_ball (min_le_left _ _) hp
    have hp₂ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₂) :=
      Metric.ball_subset_ball (min_le_right _ _) hp
    have hopen : IsOpen (axialDomain n (Metric.ball ((t₀, 0) : ℝ × ℝ) ε₁)) :=
      isOpen_axialDomain Metric.isOpen_ball
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      smoothCKTimeDerivative_congr_of_eventuallyEq (by
        filter_upwards [hopen.mem_nhds hp₁] with q hq
        exact h₁ hq), h₂ hp₂]

/-! ## The Cauchy kernel -/

/-- The scalar coefficient `x₀ ρ^{−(n+1)/2}` of `x̄/|x|^{n+1}`, `ρ = x₀² + s`. -/
def ckKernelA (n : ℕ) (q : ℝ × ℝ) : ℝ := q.1 * (q.1 ^ 2 + q.2) ^ (-((n : ℝ) + 1) / 2)

/-- The vector coefficient `−ρ^{−(n+1)/2}` of `x̄/|x|^{n+1}`. -/
def ckKernelB (n : ℕ) (q : ℝ × ℝ) : ℝ := -(q.1 ^ 2 + q.2) ^ (-((n : ℝ) + 1) / 2)

/-- **The Cauchy kernel** `x̄/|x|^{n+1} = (x₀ − x)/(x₀² + |x|²)^{(n+1)/2}` of `∂₀ + D`. -/
def ckCauchyKernel (n : ℕ) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  smoothAxial n (ckKernelA n) (ckKernelB n)

/-- The region `ρ = x₀² + s > 0`. -/
def ckKernelDomain : Set (ℝ × ℝ) := {q | 0 < q.1 ^ 2 + q.2}

theorem isOpen_ckKernelDomain : IsOpen ckKernelDomain :=
  isOpen_lt continuous_const ((continuous_fst.pow 2).add continuous_snd)

theorem contDiffOn_ckKernelRho (r : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2) ^ r) ckKernelDomain :=
  ((contDiffOn_fst.pow 2).add contDiffOn_snd).rpow_const_of_ne
    fun q hq => ne_of_gt (show (0 : ℝ) < q.1 ^ 2 + q.2 from hq)

theorem contDiffOn_ckKernelA : ContDiffOn ℝ ∞ (ckKernelA n) ckKernelDomain :=
  contDiffOn_fst.mul (contDiffOn_ckKernelRho _)

theorem contDiffOn_ckKernelB : ContDiffOn ℝ ∞ (ckKernelB n) ckKernelDomain :=
  (contDiffOn_ckKernelRho _).neg

/-- **The coefficients of the Cauchy kernel solve the axial Cauchy–Riemann system of weight `n`**
on `ρ > 0`. -/
theorem axialCauchyRiemannOn_ckKernel :
    AxialCauchyRiemannOn ((n : ℝ) + 2 * 0) (ckKernelA n) (ckKernelB n) ckKernelDomain := by
  set p : ℝ := -((n : ℝ) + 1) / 2
  have hdA : ∀ q ∈ ckKernelDomain, DifferentiableAt ℝ (ckKernelA n) q := fun q hq =>
    (contDiffOn_ckKernelA.contDiffAt (isOpen_ckKernelDomain.mem_nhds hq)).differentiableAt
      (by simp)
  have hdB : ∀ q ∈ ckKernelDomain, DifferentiableAt ℝ (ckKernelB n) q := fun q hq =>
    (contDiffOn_ckKernelB.contDiffAt (isOpen_ckKernelDomain.mem_nhds hq)).differentiableAt
      (by simp)
  -- the four partial derivatives at `(t, s)`
  have hρt : ∀ t s : ℝ, HasDerivAt (fun t' : ℝ => t' ^ 2 + s) (2 * t) t := fun t s => by
    simpa using (hasDerivAt_pow 2 t).add_const s
  have hρs : ∀ t s : ℝ, HasDerivAt (fun s' : ℝ => t ^ 2 + s') 1 s := fun t s =>
    (hasDerivAt_id s).const_add _
  have hAt : ∀ q ∈ ckKernelDomain, axialTimeDeriv (ckKernelA n) q =
      (q.1 ^ 2 + q.2) ^ p + q.1 * (2 * q.1 * p * (q.1 ^ 2 + q.2) ^ (p - 1)) := by
    rintro ⟨t, s⟩ hq
    have hq' : (0 : ℝ) < t ^ 2 + s := hq
    refine axialTimeDeriv_eq_of_hasDerivAt (hdA _ hq) ?_
    have h := (hasDerivAt_id t).fun_mul ((hρt t s).rpow_const (p := p) (Or.inl hq'.ne'))
    simpa [ckKernelA, p] using h
  have hAs : ∀ q ∈ ckKernelDomain, axialRadialDeriv (ckKernelA n) q =
      q.1 * (1 * p * (q.1 ^ 2 + q.2) ^ (p - 1)) := by
    rintro ⟨t, s⟩ hq
    have hq' : (0 : ℝ) < t ^ 2 + s := hq
    refine axialRadialDeriv_eq_of_hasDerivAt (hdA _ hq) ?_
    have h := ((hρs t s).rpow_const (p := p) (Or.inl hq'.ne')).const_mul t
    simpa [ckKernelA, p] using h
  have hBt : ∀ q ∈ ckKernelDomain, axialTimeDeriv (ckKernelB n) q =
      -(2 * q.1 * p * (q.1 ^ 2 + q.2) ^ (p - 1)) := by
    rintro ⟨t, s⟩ hq
    have hq' : (0 : ℝ) < t ^ 2 + s := hq
    refine axialTimeDeriv_eq_of_hasDerivAt (hdB _ hq) ?_
    have h := ((hρt t s).rpow_const (p := p) (Or.inl hq'.ne')).fun_neg
    simpa [ckKernelB, p] using h
  have hBs : ∀ q ∈ ckKernelDomain, axialRadialDeriv (ckKernelB n) q =
      -(1 * p * (q.1 ^ 2 + q.2) ^ (p - 1)) := by
    rintro ⟨t, s⟩ hq
    have hq' : (0 : ℝ) < t ^ 2 + s := hq
    refine axialRadialDeriv_eq_of_hasDerivAt (hdB _ hq) ?_
    have h := ((hρs t s).rpow_const (p := p) (Or.inl hq'.ne')).fun_neg
    simpa [ckKernelB, p] using h
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have hq' : (0 : ℝ) < q.1 ^ 2 + q.2 := hq
    rw [hAt q hq, hBs q hq]
    have hpow : (q.1 ^ 2 + q.2) ^ p = (q.1 ^ 2 + q.2) * (q.1 ^ 2 + q.2) ^ (p - 1) := by
      rw [Real.rpow_sub_one hq'.ne']
      field_simp
    simp only [ckKernelB]
    rw [hpow]
    have h2p : 2 * p = -((n : ℝ) + 1) := by simp only [p]; ring
    linear_combination (q.1 ^ 2 + q.2) ^ (p - 1) * (q.1 ^ 2 + q.2) * h2p
  · rw [hBt q hq, hAs q hq]
    ring

/-- The constant `1` is smooth monogenic, homogeneous of degree `0`. -/
theorem smoothMonogenic_const_one : SmoothMonogenic (fun _ : EuclideanPoint n =>
    (1 : EuclideanCliffordAlgebra n)) :=
  ⟨cliffordSmooth_const _, by funext x; simp [smoothDirac, smoothPartial_const]⟩

theorem smoothEuler_const_one (x : EuclideanPoint n) :
    smoothEuler (fun _ : EuclideanPoint n => (1 : EuclideanCliffordAlgebra n)) x =
      (0 : ℝ) • (1 : EuclideanCliffordAlgebra n) := by
  simp [smoothEuler, smoothPartial_const]

/-- **The Cauchy kernel is monogenic off the origin.** -/
theorem smoothCKMonogenicOnNhd_ckCauchyKernel :
    SmoothCKMonogenicOnNhd (ckCauchyKernel n) (axialDomain n ckKernelDomain) := by
  have h := smoothCKMonogenicOnNhd_smoothAxialMul (lam := 0) (Q := fun _ => 1)
    (axialCauchyRiemannOn_ckKernel (n := n))
    isOpen_ckKernelDomain contDiffOn_ckKernelA contDiffOn_ckKernelB smoothMonogenic_const_one
    smoothEuler_const_one
  rwa [smoothAxialMul_one] at h

/-- On the axis the Cauchy kernel is `sgn(t) |t|^{−n}`: `t (t²)^{−(n+1)/2}`. -/
theorem ckCauchyKernel_axis (t : ℝ) :
    𝔈 (ckCauchyKernel n (t, 0)) = (t * (t ^ 2) ^ (-((n : ℝ) + 1) / 2)) • 𝔈 1 := by
  simp [ckCauchyKernel, smoothAxial, ckKernelA, euclideanSqNorm, euclideanNormSq, map_smul]

/-- **The Cauchy kernel is the generalized CK extension of `sgn(x₀) |x₀|^{−n}`** near every axis
point `t₀ ≠ 0` [DDG23, Proposition 4.6 (4.3), p. 11, `k = 1`], `n ≥ 1`. -/
theorem eqOn_gckAnalytic_ckCauchyKernel (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    AnalyticAt ℝ (fun t => 𝔈 (ckCauchyKernel n (t, 0))) t₀ ∧
      ∃ ε > 0, EqOn (ckCauchyKernel n) (gckAnalytic fun t => 𝔈 (ckCauchyKernel n (t, 0)))
        (axialDomain n (Metric.ball (t₀, 0) ε)) :=
  eqOn_gckAnalytic_of_smoothAxial hn isOpen_ckKernelDomain contDiffOn_ckKernelA
    contDiffOn_ckKernelB smoothCKMonogenicOnNhd_ckCauchyKernel
    (show (0 : ℝ) < t₀ ^ 2 + 0 by positivity)

/-- **The monogenic monomials `P^{(−k)} ∝ ∂₀^{k−1} E` as generalized CK extensions**
[DDG23, Definition 4.3 and Proposition 4.6 (4.3), pp. 10–12], `n ≥ 1`: near every axis point
`t₀ ≠ 0`, `∂₀ʲ E = GCK[(sgn(x₀) |x₀|^{−n})⁽ʲ⁾]`. -/
theorem eqOn_iterate_smoothCKTimeDerivative_ckCauchyKernel (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (j : ℕ) :
    ∃ ε > 0, EqOn (smoothCKTimeDerivative^[j] (ckCauchyKernel n))
      (gckAnalytic (deriv^[j] fun t => 𝔈 (ckCauchyKernel n (t, 0))))
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨hA, ε₁, hε₁, h₁⟩ := eqOn_gckAnalytic_ckCauchyKernel (n := n) hn ht₀
  obtain ⟨ε₂, hε₂, h₂⟩ := iterate_smoothCKTimeDerivative_gckAnalytic hn hA j
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_⟩
  have hopen : IsOpen (axialDomain n (Metric.ball ((t₀, 0) : ℝ × ℝ) ε₁)) :=
    isOpen_axialDomain Metric.isOpen_ball
  have hp₁ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₁) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hp₂ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₂) :=
    Metric.ball_subset_ball (min_le_right _ _) hp
  -- `∂₀ʲ` only sees the germ
  have hgerm : ∀ i, smoothCKTimeDerivative^[i] (ckCauchyKernel n) =ᶠ[𝓝 p]
      smoothCKTimeDerivative^[i] (gckAnalytic fun t => 𝔈 (ckCauchyKernel n (t, 0))) := by
    intro i
    induction i with
    | zero =>
      filter_upwards [hopen.mem_nhds hp₁] with q hq
      exact h₁ hq
    | succ i ih =>
      have hev : ∀ᶠ q in 𝓝 p, smoothCKTimeDerivative^[i] (ckCauchyKernel n) =ᶠ[𝓝 q]
          smoothCKTimeDerivative^[i] (gckAnalytic fun t => 𝔈 (ckCauchyKernel n (t, 0))) :=
        ih.eventually_nhds
      filter_upwards [hev] with q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        smoothCKTimeDerivative_congr_of_eventuallyEq hq]
  rw [(hgerm j).eq_of_nhds, h₂ hp₂]

end CliffordAnalysis

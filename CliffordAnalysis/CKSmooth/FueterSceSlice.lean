/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.AxialUniqueness
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The Fueter–Sce map on slice functions in the radius

[DDG23, Lemma 4.1, p. 9]. For odd `n = 2m + 1`, a slice function
`F(x₀ + x) = α(x₀, r) + ω β(x₀, r)`, `r = |x|`, `ω = x/r`, whose components solve the axial
Cauchy–Riemann system, has

`Δᵐ F = (n − 1)‼ ((1/r) ∂_r)ᵐ α + ω (n − 1)‼ (∂_r (1/r))ᵐ β`   (`smoothCKLaplacian_iterate_slice`)

off the axis. The library writes axial functions in `s = |x|²`, `F = a(x₀, s) + x b(x₀, s)`, with
`α(x₀, r) = a(x₀, r²)` and `β(x₀, r) = r b(x₀, r²)`, and has `Δᵐ F = 4ᵐ m! (∂_sᵐ a + x ∂_sᵐ b)`
(`smoothCKLaplacian_iterate_smoothAxial_eqOn_odd`); in `r` the two operators of the source are
`(1/r) ∂_r [g(x₀, r²)] = 2 ∂_s g` (`sliceInvMulRadialDeriv_iterate_comp_sq`) and
`∂_r [(1/r) r g(x₀, r²)] = 2r ∂_s g` (`sliceRadialDerivInvMul_iterate_comp_sq`), and
`(2m)‼ = 2ᵐ m!`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff Nat

namespace CliffordAnalysis

variable {n : ℕ}

/-- The operator `(1/r) ∂_r` in `(x₀, r)`. -/
def sliceInvMulRadialDeriv (α : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => q.2⁻¹ * axialRadialDeriv α q

/-- The operator `∂_r (1/r)` in `(x₀, r)`. -/
def sliceRadialDerivInvMul (β : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := axialRadialDeriv fun q => q.2⁻¹ * β q

section Radial

variable {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}

/-- The points `(x₀, r)`, `r ≠ 0`, with `(x₀, r²) ∈ U`. -/
def sliceDomain (U : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {q | q.2 ≠ 0 ∧ (q.1, q.2 ^ 2) ∈ U}

theorem isOpen_sliceDomain (hU : IsOpen U) : IsOpen (sliceDomain U) :=
  (isOpen_ne_fun continuous_snd continuous_const).inter
    (hU.preimage (continuous_fst.prodMk (continuous_snd.pow 2)))

/-- `((1/r) ∂_r)ᵏ [a(x₀, r²)] = 2ᵏ (∂_sᵏ a)(x₀, r²)` off `r = 0`. -/
theorem sliceInvMulRadialDeriv_iterate_comp_sq (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (k : ℕ) :
    EqOn (sliceInvMulRadialDeriv^[k] fun q => a (q.1, q.2 ^ 2))
      (fun q => 2 ^ k * axialRadialDeriv^[k] a (q.1, q.2 ^ 2)) (sliceDomain U) := by
  induction k with
  | zero => intro q _; simp
  | succ k ih =>
    intro q hq
    have hk := contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU k
    have hd : DifferentiableAt ℝ (axialRadialDeriv^[k] a) (q.1, q.2 ^ 2) :=
      (hk.contDiffAt (hU.mem_nhds hq.2)).differentiableAt (by simp)
    rw [Function.iterate_succ_apply', sliceInvMulRadialDeriv,
      axialRadialDeriv_eqOn (isOpen_sliceDomain hU) ih hq]
    have h := axialRadialDeriv_comp_sq (a := fun q => 2 ^ k * axialRadialDeriv^[k] a q)
      (q := q) (hd.const_mul _)
    rw [h, axialRadialDeriv_const_mul_apply hd, Function.iterate_succ_apply' axialRadialDeriv]
    field_simp [hq.1]
    ring

/-- `(∂_r (1/r))ᵏ [r b(x₀, r²)] = r 2ᵏ (∂_sᵏ b)(x₀, r²)` off `r = 0`. -/
theorem sliceRadialDerivInvMul_iterate_comp_sq (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b U) (k : ℕ) :
    EqOn (sliceRadialDerivInvMul^[k] fun q => q.2 * b (q.1, q.2 ^ 2))
      (fun q => q.2 * (2 ^ k * axialRadialDeriv^[k] b (q.1, q.2 ^ 2))) (sliceDomain U) := by
  induction k with
  | zero => intro q _; simp
  | succ k ih =>
    intro q hq
    have hk := contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU k
    have hd : DifferentiableAt ℝ (axialRadialDeriv^[k] b) (q.1, q.2 ^ 2) :=
      (hk.contDiffAt (hU.mem_nhds hq.2)).differentiableAt (by simp)
    have hW := isOpen_sliceDomain hU
    have heq : EqOn
        (fun q' : ℝ × ℝ => q'.2⁻¹ * (sliceRadialDerivInvMul^[k] fun q => q.2 * b (q.1, q.2 ^ 2)) q')
        (fun q' => 2 ^ k * axialRadialDeriv^[k] b (q'.1, q'.2 ^ 2)) (sliceDomain U) := by
      intro q' hq'
      simp only
      rw [ih hq']
      field_simp [hq'.1]
    rw [Function.iterate_succ_apply', sliceRadialDerivInvMul, axialRadialDeriv_eqOn hW heq hq]
    have h := axialRadialDeriv_comp_sq (a := fun q => 2 ^ k * axialRadialDeriv^[k] b q)
      (q := q) (hd.const_mul _)
    rw [h, axialRadialDeriv_const_mul_apply hd, Function.iterate_succ_apply' axialRadialDeriv]
    ring

end Radial

/-- **The Fueter–Sce map on slice functions** [DDG23, Lemma 4.1, p. 9], `n = 2m + 1`: for
`F = a(x₀, |x|²) + x b(x₀, |x|²)` with `(a, b)` solving the axial Cauchy–Riemann system on an open
`U`, at `x ≠ 0`, `Δᵐ F = (n − 1)‼ ((1/r) ∂_r)ᵐ α + ω (n − 1)‼ (∂_r (1/r))ᵐ β` with
`α(x₀, r) = a(x₀, r²)`, `β(x₀, r) = r b(x₀, r²)`, `r = |x|`, `ω = x/r`. -/
theorem smoothCKLaplacian_iterate_slice (m : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : p ∈ axialDomain (2 * m + 1) U) (hp2 : p.2 ≠ 0) :
    smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b) p =
      ((2 * m)‼ * (sliceInvMulRadialDeriv^[m] fun q => a (q.1, q.2 ^ 2))
          (p.1, Real.sqrt (euclideanSqNorm p.2))) • (1 : EuclideanCliffordAlgebra (2 * m + 1)) +
        ((2 * m)‼ * (sliceRadialDerivInvMul^[m] fun q => q.2 * b (q.1, q.2 ^ 2))
          (p.1, Real.sqrt (euclideanSqNorm p.2))) •
          CliffordAlgebra.ι (euclideanQuadraticForm (2 * m + 1))
            ((Real.sqrt (euclideanSqNorm p.2))⁻¹ • p.2) := by
  set r := Real.sqrt (euclideanSqNorm p.2)
  have hs : 0 < euclideanSqNorm p.2 :=
    (euclideanSqNorm_nonneg _).lt_of_ne' fun h => hp2 (euclideanSqNorm_eq_zero_iff.1 h)
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hr2 : r ^ 2 = euclideanSqNorm p.2 := Real.sq_sqrt hs.le
  have hq : ((p.1, r) : ℝ × ℝ) ∈ sliceDomain U := ⟨hr.ne', by
    show (p.1, r ^ 2) ∈ U
    rw [hr2]
    exact hp⟩
  rw [smoothCKLaplacian_iterate_smoothAxial_eqOn_odd m hU ha hb h₀ h₁ hp,
    sliceInvMulRadialDeriv_iterate_comp_sq hU ha m hq,
    sliceRadialDerivInvMul_iterate_comp_sq hU hb m hq]
  simp only [smoothAxial, hr2, map_smul, smul_smul, Nat.doubleFactorial_two_mul]
  have h4 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  congr 2
  · push_cast; rw [h4]; ring
  · field_simp
    push_cast
    rw [h4]; ring

end CliffordAnalysis

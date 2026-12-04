/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.GeneralizedCKCauchyPlaneWave
public import CliffordAnalysis.GeneralizedPower.FueterSceGeneralizedCK

/-!
# The Fueter–Sce map on negative powers

[DDG23, Theorem 4.4, p. 11, `ℓ < 0`], for odd `n = 2m + 1`, near the axis. The Fueter–Sce map sends
the slice function of `z^{−(j+1)}`, the paravector power `(x₀ + x)^{−(j+1)}`
(`smoothAxial_holA_holB_zpow_neg_mul_pow`), to a monogenic monomial of negative order:

`Δᵐ [(x₀ + x)^{−(j+1)}] = (−4)ᵐ (m!)² (−1)ʲ/j! ∂₀ʲ (x̄/|x|^{n+1})`
(`eqOn_smoothCKLaplacian_iterate_zpow_neg`)

near every axis point `t₀ ≠ 0`. Both sides are generalized CK extensions of multiples of
`x₀^{−(j+1)−2m}`: the left one of `γ_m (z^{−(j+1)})⁽²ᵐ⁾`
(`GeneralizedPower/FueterSceGeneralizedCK.lean`), the right one of `(x₀^{−n})⁽ʲ⁾`, the Cauchy kernel
being `GCK[x₀^{−n}]` for odd `n` (`GeneralizedPower/GeneralizedCKCauchyKernel.lean`), and the
generalized CK extension is real-linear (`generalizedCKAnalytic_const_smul`). For `m = 0` this is
`(x₀ + x)^{−(j+1)} = (−1)ʲ/j! ∂₀ʲ (x̄/|x|²)`; for `j = 0` it is `Δᵐ (x₀ + x)^{−1} = (−4)ᵐ (m!)²
x̄/|x|^{n+1}`.

The source states the theorem for every `n` through Qian's Fourier multiplier `τₙ`, with
`P^{(ℓ)}` normalized as in its Definition 4.3; here `n` is odd, `τₙ = Δᵐ`, and the constant is
computed for the unnormalized kernel.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Set ComplexConjugate
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The generalized CK extension is real-linear**: `GCK[c f₀] = c GCK[f₀]`. -/
theorem generalizedCKAnalytic_const_smul (c : ℝ) (f₀ : ℝ → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : generalizedCKAnalytic (fun t => c • f₀ t) p = c •
        generalizedCKAnalytic f₀ p := by
  simp only [generalizedCKAnalytic]
  rw [← map_smul, ← tsum_const_smul'']
  congr 1
  refine tsum_congr fun j => ?_
  rw [iteratedDeriv_fun_const_smul_field, smul_comm, map_smul, mul_smul_comm, map_smul]

/-- `∏_{i<r} (−x − i) = (−1)ʳ ∏_{i<r} (x + i)`. -/
theorem prod_neg_sub_eq (x : ℝ) (r : ℕ) :
    ∏ i ∈ Finset.range r, (-x - i) = (-1) ^ r * ∏ i ∈ Finset.range r, (x + i) := by
  have h : ∀ i : ℕ, -x - i = (-1) * (x + i) := fun i => by ring
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- `a! ∏_{i<r} (a + 1 + i) = (a + r)!`. -/
theorem factorial_mul_prod_add_one_add (a r : ℕ) :
    (a ! : ℝ) * ∏ i ∈ Finset.range r, ((a : ℝ) + 1 + i) = ((a + r) ! : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ]
    push_cast
    ring

/-- The constants of the theorem: `C ∏_{i<j} (−n − i) = γ_m ∏_{i<2m} (−(j + 1) − i)` for
`C = (−4)ᵐ (m!)² (−1)ʲ/j!`, `n = 2m + 1`. -/
theorem fueterSce_zpow_neg_const (m j : ℕ) :
    (-4) ^ m * (m ! : ℝ) ^ 2 * (-1) ^ j / (j ! : ℝ) *
        ∏ i ∈ Finset.range j, (-((2 * m + 1 : ℕ) : ℝ) - i) =
      fueterSceConst m * ∏ i ∈ Finset.range (2 * m), (-((j : ℝ) + 1) - i) := by
  rw [prod_neg_sub_eq, prod_neg_sub_eq, fueterSceConst_eq, pow_mul, neg_one_sq, one_pow, one_mul]
  have hB := factorial_mul_prod_add_one_add (2 * m) j
  have hA := factorial_mul_prod_add_one_add j (2 * m)
  push_cast at hB hA ⊢
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  have hm : ((2 * m) ! : ℝ) ≠ 0 := by positivity
  have key : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hP : ∏ i ∈ Finset.range j, (2 * (m : ℝ) + 1 + i) =
      ((2 * m + j) ! : ℝ) / ((2 * m) ! : ℝ) := by
    rw [eq_div_iff hm, mul_comm]; exact hB
  have hQ : ∏ i ∈ Finset.range (2 * m), ((j : ℝ) + 1 + i) = ((2 * m + j) ! : ℝ) / (j ! : ℝ) := by
    rw [eq_div_iff hj, mul_comm, hA, add_comm]
  rw [hP, hQ]
  calc (-4) ^ m * (m ! : ℝ) ^ 2 * (-1) ^ j / (j ! : ℝ) *
        ((-1) ^ j * (((2 * m + j) ! : ℝ) / ((2 * m) ! : ℝ)))
      = (-4) ^ m * (m ! : ℝ) ^ 2 * ((-1) ^ j * (-1) ^ j) * ((2 * m + j) ! : ℝ) /
          ((j ! : ℝ) * ((2 * m) ! : ℝ)) := by field_simp
    _ = (-4) ^ m * (m ! : ℝ) ^ 2 / ((2 * m) ! : ℝ) * (((2 * m + j) ! : ℝ) / (j ! : ℝ)) := by
      rw [key]; field_simp

/-! ## The two sides on the axis -/

/-- The `2m`-th derivative of `z^{−(j+1)}` on the real axis. -/
theorem iteratedDeriv_zpow_neg_ofReal (j r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun z : ℂ => z ^ (-((j : ℤ) + 1))) (t : ℂ) =
      (((∏ i ∈ Finset.range r, (-((j : ℝ) + 1) - i)) * t ^ (-((j : ℤ) + 1) - r) : ℝ) : ℂ) := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow]
  push_cast
  rfl

/-- The `j`-th derivative of `t^{−N} • 1` at `t ≠ 0`. -/
theorem iteratedDeriv_zpow_neg_smul {N : ℕ} (j : ℕ) {t : ℝ} (ht : t ≠ 0) :
    iteratedDeriv j (fun s : ℝ => s ^ (-(N : ℤ)) • 𝔈 1) t =
      ((∏ i ∈ Finset.range j, (-(N : ℝ) - i)) * t ^ (-(N : ℤ) - j)) • 𝔈 1 := by
  have hc : ContDiffAt ℝ j (fun s : ℝ => s ^ (-(N : ℤ))) t := by
    have h : (fun s : ℝ => s ^ (-(N : ℤ))) = fun s => (s ^ N)⁻¹ := by
      funext s; rw [zpow_neg, zpow_natCast]
    rw [h]
    exact (contDiffAt_id.pow N).inv (pow_ne_zero _ ht)
  rw [iteratedDeriv_smul_const hc, iteratedDeriv_eq_iterate, iter_deriv_zpow]
  push_cast
  rfl

/-- For odd `n` the Cauchy kernel on the axis is `t^{−n}`. -/
theorem ckCauchyKernel_axis_odd (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    euclideanCliffordCoordinateEquiv (2 * m + 1) (ckCauchyKernel (2 * m + 1) (t, 0)) =
      t ^ (-((2 * m + 1 : ℕ) : ℤ)) • euclideanCliffordCoordinateEquiv (2 * m + 1) 1 := by
  rw [ckCauchyKernel_axis, mul_sq_rpow_eq_sign_pow_mul_zpow (t₀ := t) (by simpa using ht)]
  have hs : (SignType.sign t : ℝ) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne ht with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, hs, one_pow, one_mul]

/-- **The slice function of `z^{−(j+1)}` is `(x₀ + x)^{−(j+1)}`**: its product with
`(x₀ + x)^{j+1}` is `1` off the origin. Off the axis both are read through the algebra map
`ℂ → Cl_{0,n}`, `i ↦ x/|x|`. -/
theorem smoothAxial_holA_holB_zpow_neg_mul_pow (j : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    smoothAxial n (holA fun z => z ^ (-((j : ℤ) + 1))) (holB fun z => z ^ (-((j : ℤ) + 1))) p *
      (algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 +
        CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) ^ (j + 1) = 1 := by
  have hz : ∀ z : ℂ, z ≠ 0 → z ^ (-((j : ℤ) + 1)) * z ^ (j + 1) = 1 := fun z hz => by
    rw [show -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ hz)]
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := hp.resolve_right (not_not.2 h2)
    rw [smoothAxial_holA_holB_of_eq_zero _ h2, h2, map_zero, add_zero, ← Complex.ofReal_zpow,
      Complex.ofReal_re, ← Algebra.algebraMap_eq_smul_one, ← map_pow, ← map_mul]
    have h := hz (p.1 : ℂ) (Complex.ofReal_ne_zero.2 h1)
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_eq_one] at h
    rw [h, map_one]
  · set s := euclideanNormSq p.2
    have hs : 0 < s :=
      (euclideanNormSq_nonneg _).lt_of_ne' fun h => h2 (euclideanNormSq_eq_zero_iff.1 h)
    set r := Real.sqrt s
    have hr : 0 < r := Real.sqrt_pos.2 hs
    have hrr : r * r = s := Real.mul_self_sqrt hs.le
    set J := r⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) p.2
    have hJ : J * J = -1 := by
      rw [smul_mul_smul_comm, ι_mul_ι_self, smul_smul]
      have hk : r⁻¹ * r⁻¹ * -euclideanNormSq p.2 = -1 := by
        change r⁻¹ * r⁻¹ * -s = -1
        rw [← hrr]
        field_simp
      rw [hk, neg_smul, one_smul]
    set L := Complex.liftAux J hJ
    set z₀ : ℂ := p.1 + r * I
    have hz₀ : z₀ ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp [z₀] at this
      exact hr.ne' this
    have hc : (fun z : ℂ => z ^ (-((j : ℤ) + 1))) (conj z₀) =
        conj ((fun z : ℂ => z ^ (-((j : ℤ) + 1))) z₀) := (map_zpow₀ (starRingEnd ℂ) z₀ _).symm
    rw [smoothAxial_holA_holB_of_ne h2 hc]
    have hL₀ : ∀ z : ℂ, L z = z.re • (1 : EuclideanCliffordAlgebra n) +
        (z.im / r) • CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
      intro z
      rw [Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one, smul_smul, div_eq_mul_inv]
    have hx : algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 +
        CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 = L z₀ := by
      rw [hL₀]
      simp [z₀, hr.ne', Algebra.algebraMap_eq_smul_one]
    rw [hx, ← hL₀, ← map_pow, ← map_mul, hz z₀ hz₀, map_one]

/-- **The Fueter–Sce map on negative powers** [DDG23, Theorem 4.4, p. 11, `ℓ < 0`], `n = 2m + 1`:
near every axis point `t₀ ≠ 0`, `Δᵐ [(x₀ + x)^{−(j+1)}] = (−4)ᵐ (m!)² (−1)ʲ/j! ∂₀ʲ (x̄/|x|^{n+1})`,
where `(x₀ + x)^{−(j+1)}` is the slice function of `z^{−(j+1)}`. -/
theorem eqOn_smoothCKLaplacian_iterate_zpow_neg (m j : ℕ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ∃ ε > 0, EqOn
      (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ (-((j : ℤ) + 1)))
        (holB fun z => z ^ (-((j : ℤ) + 1)))))
      (fun p => ((-4) ^ m * (m ! : ℝ) ^ 2 * (-1) ^ j / (j ! : ℝ)) •
        (smoothCKTimeDerivative^[j] (ckCauchyKernel (2 * m + 1))) p)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  set N := 2 * m + 1
  set f : ℂ → ℂ := fun z => z ^ (-((j : ℤ) + 1))
  set C : ℝ := (-4) ^ m * (m ! : ℝ) ^ 2 * (-1) ^ j / (j ! : ℝ)
  set A : ℝ := ∏ i ∈ Finset.range (2 * m), (-((j : ℝ) + 1) - i)
  set B : ℝ := ∏ i ∈ Finset.range j, (-(N : ℝ) - i)
  have hCB : C * B = fueterSceConst m * A := fueterSce_zpow_neg_const m j
  have hD : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have hf : DifferentiableOn ℂ f {z : ℂ | z ≠ 0} := fun z hz =>
    (differentiableAt_zpow.2 (Or.inl hz)).differentiableWithinAt
  have hint : ∀ z ∈ {z : ℂ | z ≠ 0}, f (conj z) = conj (f z) := fun z _ =>
    (map_zpow₀ (starRingEnd ℂ) z _).symm
  obtain ⟨ε₁, hε₁, h₁⟩ := eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m
      hD hf hint
    (show (t₀ : ℂ) ≠ 0 from Complex.ofReal_ne_zero.2 ht₀)
  obtain ⟨ε₂, hε₂, h₂⟩ :=
    eqOn_iterate_smoothCKTimeDerivative_ckCauchyKernel (n := N) (by omega) ht₀ j
  have hR : 0 < |t₀| := abs_pos.2 ht₀
  refine ⟨min (min ε₁ ε₂) |t₀|, lt_min (lt_min hε₁ hε₂) hR, fun p hp => ?_⟩
  have hp₁ : p ∈ axialDomain N (Metric.ball (t₀, 0) ε₁) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp
  have hp₂ : p ∈ axialDomain N (Metric.ball (t₀, 0) ε₂) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp
  have hp0 : p.1 ≠ 0 := by
    have hq : dist ((p.1, euclideanNormSq p.2) : ℝ × ℝ) (t₀, 0) < min (min ε₁ ε₂) |t₀| := hp
    rw [Prod.dist_eq, Real.dist_eq] at hq
    have h1 : |p.1 - t₀| < |t₀| := ((le_max_left _ _).trans_lt hq).trans_le (min_le_right _ _)
    rintro h
    rw [h, zero_sub, abs_neg] at h1
    exact lt_irrefl _ h1
  have hnhds : {t : ℝ | t ≠ 0} ∈ 𝓝 p.1 := isOpen_ne.mem_nhds hp0
  set h : ℝ → EuclideanCliffordCoordinates N := fun t =>
    t ^ (-((j : ℤ) + 1) - ((2 * m : ℕ) : ℤ)) • euclideanCliffordCoordinateEquiv N 1
  -- the left side is `γ_m A GCK[h]`
  have hL : smoothCKLaplacian^[m] (smoothAxial N (holA f) (holB f)) p =
      (fueterSceConst m * A) • generalizedCKAnalytic h p := by
    rw [h₁ hp₁, ← generalizedCKAnalytic_const_smul]
    refine generalizedCKAnalytic_congr ?_
    filter_upwards [hnhds] with t _
    rw [iteratedDeriv_zpow_neg_ofReal, Complex.ofReal_re, smul_smul]
    simp only [A, mul_assoc]
    rfl
  -- the right side is `B GCK[h]`
  have hax : (fun t => euclideanCliffordCoordinateEquiv N (ckCauchyKernel N (t, 0))) =ᶠ[𝓝 p.1]
      fun t => t ^ (-(N : ℤ)) • euclideanCliffordCoordinateEquiv N 1 := by
    filter_upwards [hnhds] with t ht
    exact ckCauchyKernel_axis_odd m ht
  have hiter : ∀ i, deriv^[i] (fun t => euclideanCliffordCoordinateEquiv N
      (ckCauchyKernel N (t, 0))) =ᶠ[𝓝 p.1]
      deriv^[i] fun t => t ^ (-(N : ℤ)) • euclideanCliffordCoordinateEquiv N 1 := by
    intro i
    induction i with
    | zero => exact hax
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.deriv
  have hR' : (smoothCKTimeDerivative^[j] (ckCauchyKernel N)) p = B • generalizedCKAnalytic h p := by
    rw [h₂ hp₂, ← generalizedCKAnalytic_const_smul]
    refine generalizedCKAnalytic_congr ?_
    filter_upwards [hiter j, hnhds] with t ht ht0
    rw [ht, ← iteratedDeriv_eq_iterate, iteratedDeriv_zpow_neg_smul j ht0, smul_smul]
    simp only [B]
    congr 2
    simp only [N]
    push_cast
    ring_nf
  show _ = C • _
  rw [hL, hR', smul_smul, hCB]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.Complexification
public import ClassicalAnalysis.Calculus.ElementaryAnalysis
public import Mathlib.Analysis.Complex.AbsMax

/-!
# The Lie ball and the Lie sphere

The Lie norm of `z ∈ ℂ^m` is `L(z) = (|z|² + √(|z|⁴ − |z²|²))^{1/2}`, `|z|² = ∑ⱼ |zⱼ|²`,
`z² = ∑ⱼ zⱼ²`; the **Lie ball** is `LB = {L < 1}` and the **Lie sphere** is
`LS = {e^{iθ}ω : θ ∈ ℝ, ω ∈ S^{m−1}}` [BDSVA, §2, p. 2].  Points of `ℂ^m` are functions
`Fin m → ℂ` (as in `ClassicalAnalysis.Calculus.Complexification`), real vectors live in
`EuclideanSpace ℝ (Fin m)`.

## Main results

* `lieNorm`, `lieBall`, `lieSphere`, `lieSpherePoint` — the definitions; `lieSq` (`z²`),
  `lieNormSq` (`|z|²`), `lieBilin` (the bilinear pairing `⟨z, w⟩ = ∑ zⱼwⱼ`), `complexPoint`
  (`a + ib`).
* `exists_lieDecomposition`, `lieNorm_complexPoint` — every `z` is `e^{iφ}(a + ib)` with real
  orthogonal `a, b`, and then `L(z) = |a| + |b|`; `lieNorm_euclideanRealPoint`: `L(x) = |x|` on
  real points.
* `norm_lieBilin_le_lieNorm`, `exists_isLieDual_lieBilin_eq` — the dual description: `L(z)` is
  the largest `|⟨w, z⟩|` over the `w` with `|⟨w, x⟩| ≤ |x|` for real `x` (`IsLieDual`).
* `lieNorm_add_le`, `lieNorm_smul`, `lieNorm_eq_zero_iff`, `lieSeminorm` — `L` is a norm.
* `sqrt_lieNormSq_le_lieNorm`, `lieNormSq_lt_one_of_mem_lieBall`,
  `norm_lieSq_lt_one_of_mem_lieBall` — `|z| ≤ L(z)`, so `LB` lies in the complex unit ball, which
  lies in `{|z²| < 1}`.
* `isOpen_lieBall`, `convex_lieBall`, `balanced_lieBall`, `closure_lieBall` (`= {L ≤ 1}`),
  `frontier_lieBall` (`= {L = 1}`), `isCompact_closure_lieBall`.
* `lieSphere_eq` — `LS = {L = 1} ∩ {|z| = 1}`; `lieSphere_eq_not_linearIndependent` — the paper's
  description: the points `x + iy` of the complex unit sphere with `x, y` linearly dependent;
  `isCompact_lieSphere`, `lieSphere_subset_frontier_lieBall`, `smul_mem_lieSphere`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Metric Set Filter Topology

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ### The Lie norm -/

/-- The complex square `z² = ∑ⱼ zⱼ²` of `z ∈ ℂ^m`. -/
def lieSq (z : Fin m → ℂ) : ℂ :=
  ∑ j, z j ^ 2

/-- The squared Hermitian norm `|z|² = ∑ⱼ |zⱼ|²` of `z ∈ ℂ^m`. -/
def lieNormSq (z : Fin m → ℂ) : ℝ :=
  ∑ j, ‖z j‖ ^ 2

/-- The bilinear (not Hermitian) pairing `⟨z, w⟩ = ∑ⱼ zⱼ wⱼ` on `ℂ^m`. -/
def lieBilin (z w : Fin m → ℂ) : ℂ :=
  ∑ j, z j * w j

/-- **The Lie norm** [BDSVA, §2, p. 2]: `L(z)² = |z|² + √(|z|⁴ − |z²|²)`. -/
def lieNorm (z : Fin m → ℂ) : ℝ :=
  √(lieNormSq z + √(lieNormSq z ^ 2 - ‖lieSq z‖ ^ 2))

/-- The point `a + ib ∈ ℂ^m` of two real vectors `a, b ∈ ℝ^m`. -/
def complexPoint (a b : EuclideanSpace ℝ (Fin m)) : Fin m → ℂ :=
  fun j => (a j : ℂ) + (b j : ℂ) * I

@[simp]
theorem complexPoint_apply (a b : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    complexPoint a b j = (a j : ℂ) + (b j : ℂ) * I :=
  rfl

theorem complexPoint_zero_right (a : EuclideanSpace ℝ (Fin m)) :
    complexPoint a 0 = euclideanRealPoint a := by
  funext j; simp

theorem lieNormSq_nonneg (z : Fin m → ℂ) : 0 ≤ lieNormSq z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `|z²| ≤ |z|²`. -/
theorem norm_lieSq_le (z : Fin m → ℂ) : ‖lieSq z‖ ≤ lieNormSq z := by
  unfold lieSq lieNormSq
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [norm_pow]

theorem lieNorm_nonneg (z : Fin m → ℂ) : 0 ≤ lieNorm z :=
  Real.sqrt_nonneg _

theorem lieNorm_sq (z : Fin m → ℂ) :
    lieNorm z ^ 2 = lieNormSq z + √(lieNormSq z ^ 2 - ‖lieSq z‖ ^ 2) :=
  Real.sq_sqrt (add_nonneg (lieNormSq_nonneg z) (Real.sqrt_nonneg _))

/-- `|z| ≤ L(z)`. -/
theorem sqrt_lieNormSq_le_lieNorm (z : Fin m → ℂ) : √(lieNormSq z) ≤ lieNorm z :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem lieNormSq_le_lieNorm_sq (z : Fin m → ℂ) : lieNormSq z ≤ lieNorm z ^ 2 := by
  rw [lieNorm_sq]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-- The Lie norm in terms of two numbers `s, t ≥ 0` with `|z|² = s² + t²`, `|z²| = |s² − t²|`:
`L(z) = s + t`. -/
theorem lieNorm_eq_add {z : Fin m → ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : lieNormSq z = s ^ 2 + t ^ 2) (h2 : ‖lieSq z‖ = |s ^ 2 - t ^ 2|) :
    lieNorm z = s + t := by
  have hin : lieNormSq z ^ 2 - ‖lieSq z‖ ^ 2 = (2 * s * t) ^ 2 := by
    rw [h1, h2, sq_abs]; ring
  rw [lieNorm, hin, Real.sqrt_sq (by positivity), h1,
    show s ^ 2 + t ^ 2 + 2 * s * t = (s + t) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem lieNormSq_smul (c : ℂ) (z : Fin m → ℂ) :
    lieNormSq (c • z) = ‖c‖ ^ 2 * lieNormSq z := by
  simp [lieNormSq, mul_pow, Finset.mul_sum]

theorem lieSq_smul (c : ℂ) (z : Fin m → ℂ) : lieSq (c • z) = c ^ 2 * lieSq z := by
  simp [lieSq, mul_pow, Finset.mul_sum]

/-- `L(cz) = |c| L(z)`. -/
theorem lieNorm_smul (c : ℂ) (z : Fin m → ℂ) : lieNorm (c • z) = ‖c‖ * lieNorm z := by
  have hin : lieNormSq (c • z) ^ 2 - ‖lieSq (c • z)‖ ^ 2 =
      (‖c‖ ^ 2) ^ 2 * (lieNormSq z ^ 2 - ‖lieSq z‖ ^ 2) := by
    rw [lieNormSq_smul, lieSq_smul, norm_mul, norm_pow]; ring
  rw [lieNorm, hin, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    lieNormSq_smul, ← mul_add, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg c),
    lieNorm]

theorem lieNorm_zero : lieNorm (0 : Fin m → ℂ) = 0 := by
  simpa using lieNorm_smul 0 (0 : Fin m → ℂ)

theorem lieNorm_neg (z : Fin m → ℂ) : lieNorm (-z) = lieNorm z := by
  rw [← neg_one_smul ℂ z, lieNorm_smul, norm_neg, norm_one, one_mul]

/-! ### Real and complex points -/

/-- `|a + ib|² = |a|² + |b|²`. -/
theorem lieNormSq_complexPoint (a b : EuclideanSpace ℝ (Fin m)) :
    lieNormSq (complexPoint a b) = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib,
    lieNormSq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [complexPoint_apply, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- `(a + ib)² = |a|² − |b|² + 2i⟨a, b⟩`. -/
theorem lieSq_complexPoint (a b : EuclideanSpace ℝ (Fin m)) :
    lieSq (complexPoint a b) =
      ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) + 2 * (inner ℝ a b : ℝ) * I := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    real_inner_euclideanSpace_eq_sum, lieSq]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [complexPoint_apply]
  linear_combination ((b j : ℂ) ^ 2) * I_sq

theorem lieSq_complexPoint_of_inner_eq_zero {a b : EuclideanSpace ℝ (Fin m)}
    (h : inner ℝ a b = 0) : lieSq (complexPoint a b) = ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [lieSq_complexPoint, h]; simp

/-- **`L(a + ib) = |a| + |b|`** for orthogonal real vectors `a, b`. -/
theorem lieNorm_complexPoint {a b : EuclideanSpace ℝ (Fin m)} (h : inner ℝ a b = 0) :
    lieNorm (complexPoint a b) = ‖a‖ + ‖b‖ :=
  lieNorm_eq_add (norm_nonneg a) (norm_nonneg b) (lieNormSq_complexPoint a b)
    (by rw [lieSq_complexPoint_of_inner_eq_zero h, Complex.norm_real, Real.norm_eq_abs])

/-- On real points the Lie norm is the Euclidean norm. -/
theorem lieNorm_euclideanRealPoint (a : EuclideanSpace ℝ (Fin m)) :
    lieNorm (euclideanRealPoint a) = ‖a‖ := by
  rw [← complexPoint_zero_right, lieNorm_complexPoint (inner_zero_right a), norm_zero, add_zero]

theorem lieNormSq_euclideanRealPoint (a : EuclideanSpace ℝ (Fin m)) :
    lieNormSq (euclideanRealPoint a) = ‖a‖ ^ 2 := by
  rw [← complexPoint_zero_right, lieNormSq_complexPoint, norm_zero]; ring

/-- **The Lie decomposition** [BDSVA, §2]: every `z ∈ ℂ^m` is `e^{iφ}(a + ib)` with `a, b ∈ ℝ^m`
orthogonal.  Take `φ = arg(z²)/2`: then `(e^{−iφ}z)² = |z²|` is real, and its imaginary part is
`2⟨a, b⟩`. -/
theorem exists_lieDecomposition (z : Fin m → ℂ) :
    ∃ φ : ℝ, ∃ a b : EuclideanSpace ℝ (Fin m), inner ℝ a b = 0 ∧
      z = Complex.exp (φ * I) • complexPoint a b := by
  set φ : ℝ := arg (lieSq z) / 2
  set w : Fin m → ℂ := Complex.exp (-(φ * I)) • z
  set a : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j => (w j).re
  set b : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j => (w j).im
  have hw : complexPoint a b = w := by
    funext j; simp [a, b, Complex.re_add_im]
  have hsq : lieSq w = ((‖lieSq z‖ : ℝ) : ℂ) := by
    rw [lieSq_smul, ← Complex.exp_nat_mul]
    conv_rhs => rw [← mul_one ((‖lieSq z‖ : ℝ) : ℂ)]
    rw [← Complex.exp_zero]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (lieSq z)]
    rw [show ((2 : ℕ) : ℂ) * -(φ * I) = -(arg (lieSq z) * I) by simp [φ]; ring,
      mul_left_comm, ← Complex.exp_add, neg_add_cancel]
  refine ⟨φ, a, b, ?_, ?_⟩
  · have h := congrArg Complex.im (hw ▸ hsq)
    rw [lieSq_complexPoint, Complex.add_im, Complex.ofReal_im] at h
    simpa using h
  · rw [hw, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-! ### The dual description and the triangle inequality -/

theorem lieBilin_smul_left (c : ℂ) (z w : Fin m → ℂ) :
    lieBilin (c • z) w = c * lieBilin z w := by
  simp [lieBilin, Finset.mul_sum, mul_assoc]

theorem lieBilin_add_right (w z z' : Fin m → ℂ) :
    lieBilin w (z + z') = lieBilin w z + lieBilin w z' := by
  simp [lieBilin, mul_add, Finset.sum_add_distrib]

theorem lieBilin_smul_right (c : ℂ) (w z : Fin m → ℂ) :
    lieBilin w (c • z) = c * lieBilin w z := by
  simp [lieBilin, Finset.mul_sum, mul_left_comm]

theorem lieBilin_comm (z w : Fin m → ℂ) : lieBilin z w = lieBilin w z := by
  simp [lieBilin, mul_comm]

/-- `⟨a + ib, c + id⟩ = ⟨a, c⟩ − ⟨b, d⟩ + i(⟨a, d⟩ + ⟨b, c⟩)`. -/
theorem lieBilin_complexPoint (a b c d : EuclideanSpace ℝ (Fin m)) :
    lieBilin (complexPoint a b) (complexPoint c d) =
      ((inner ℝ a c - inner ℝ b d : ℝ) : ℂ) + ((inner ℝ a d + inner ℝ b c : ℝ) : ℂ) * I := by
  simp only [real_inner_euclideanSpace_eq_sum, lieBilin, complexPoint_apply]
  push_cast
  rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((b j : ℂ) * (d j : ℂ)) * I_sq

/-- `w` is **Lie-dual** when `|⟨w, x⟩| ≤ |x|` for every real `x`: the unit ball of the norm dual
to the Lie norm. -/
def IsLieDual (w : Fin m → ℂ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin m), ‖lieBilin w (euclideanRealPoint x)‖ ≤ ‖x‖

/-- Bessel's inequality for two orthogonal vectors of norm at most one. -/
theorem inner_sq_add_inner_sq_le {u v : EuclideanSpace ℝ (Fin m)} (huv : inner ℝ u v = 0)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u x ^ 2 + inner ℝ v x ^ 2 ≤ ‖x‖ ^ 2 := by
  set s := inner ℝ u x
  set t := inner ℝ v x
  have h := real_inner_self_nonneg (x := x - s • u - t • v)
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hxu : inner ℝ x u = s := real_inner_comm _ _
  have hxv : inner ℝ x v = t := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, huv, hvu, hxu, hxv, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  nlinarith [mul_le_mul_of_nonneg_left hu2 (sq_nonneg s),
    mul_le_mul_of_nonneg_left hv2 (sq_nonneg t)]

theorem norm_inv_norm_smul_le (a : EuclideanSpace ℝ (Fin m)) : ‖‖a‖⁻¹ • a‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne ‖a‖ 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- **The Lie norm dominates its dual pairings**: `|⟨w, z⟩| ≤ L(z)` for Lie-dual `w`. -/
theorem norm_lieBilin_le_lieNorm {w : Fin m → ℂ} (hw : IsLieDual w) (z : Fin m → ℂ) :
    ‖lieBilin w z‖ ≤ lieNorm z := by
  obtain ⟨φ, a, b, hab, rfl⟩ := exists_lieDecomposition z
  have hsplit : complexPoint a b = euclideanRealPoint a + I • euclideanRealPoint b := by
    funext j; simp [mul_comm]
  rw [lieNorm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, lieNorm_complexPoint hab,
    lieBilin_smul_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hsplit,
    lieBilin_add_right, lieBilin_smul_right]
  refine (norm_add_le _ _).trans (add_le_add (hw a) ?_)
  rw [norm_mul, Complex.norm_I, one_mul]
  exact hw b

/-- **The dual description of the Lie norm**: the bound `|⟨w, z⟩| ≤ L(z)` is attained, at
`w = e^{−iφ}(a/|a| − i b/|b|)` for `z = e^{iφ}(a + ib)`. -/
theorem exists_isLieDual_lieBilin_eq (z : Fin m → ℂ) :
    ∃ w, IsLieDual w ∧ lieBilin w z = lieNorm z := by
  obtain ⟨φ, a, b, hab, rfl⟩ := exists_lieDecomposition z
  set u := ‖a‖⁻¹ • a
  set v := -(‖b‖⁻¹ • b)
  have huv : inner ℝ u v = 0 := by simp [u, v, inner_smul_left, inner_smul_right, hab]
  refine ⟨Complex.exp (-(φ * I)) • complexPoint u v, fun x => ?_, ?_⟩
  · rw [lieBilin_smul_left, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    simp only [mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, one_mul]
    rw [← complexPoint_zero_right, lieBilin_complexPoint, inner_zero_right,
      inner_zero_right, sub_zero, zero_add, Complex.norm_add_mul_I]
    exact Real.sqrt_le_sqrt (inner_sq_add_inner_sq_le huv (norm_inv_norm_smul_le a)
      (by rw [norm_neg]; exact norm_inv_norm_smul_le b) x) |>.trans_eq
      (Real.sqrt_sq (norm_nonneg x))
  · rw [lieBilin_smul_left, lieBilin_smul_right, lieNorm_smul, Complex.norm_exp_ofReal_mul_I,
      one_mul, lieNorm_complexPoint hab, lieBilin_complexPoint, ← mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have h1 : inner ℝ u a = ‖a‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      rcases eq_or_ne ‖a‖ 0 with h | h
      · simp [h]
      · field_simp
    have h2 : inner ℝ v b = -‖b‖ := by
      rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rcases eq_or_ne ‖b‖ 0 with h | h
      · simp [h]
      · field_simp
    have h3 : inner ℝ u b = 0 := by rw [real_inner_smul_left, hab, mul_zero]
    have h4 : inner ℝ v a = 0 := by
      rw [inner_neg_left, real_inner_smul_left, real_inner_comm, hab, mul_zero, neg_zero]
    rw [h1, h2, h3, h4]
    push_cast
    ring

/-- **The triangle inequality for the Lie norm.** -/
theorem lieNorm_add_le (z z' : Fin m → ℂ) : lieNorm (z + z') ≤ lieNorm z + lieNorm z' := by
  obtain ⟨w, hw, h⟩ := exists_isLieDual_lieBilin_eq (z + z')
  have h' : lieNorm (z + z') = ‖lieBilin w (z + z')‖ := by
    rw [h, Complex.norm_real, Real.norm_of_nonneg (lieNorm_nonneg _)]
  rw [h', lieBilin_add_right]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_lieBilin_le_lieNorm hw z) (norm_lieBilin_le_lieNorm hw z'))

/-- The Lie norm as a seminorm on `ℂ^m` (it is a norm: `lieNorm_eq_zero_iff`). -/
def lieSeminorm (m : ℕ) : Seminorm ℂ (Fin m → ℂ) :=
  Seminorm.of lieNorm lieNorm_add_le lieNorm_smul

@[simp]
theorem lieSeminorm_apply (z : Fin m → ℂ) : lieSeminorm m z = lieNorm z :=
  rfl

theorem lieNorm_eq_zero_iff {z : Fin m → ℂ} : lieNorm z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ lieNorm_zero⟩
  have h0 : lieNormSq z ≤ 0 := by
    have := lieNormSq_le_lieNorm_sq z; rw [h] at this; simpa using this
  funext j
  have hj : ‖z j‖ ^ 2 ≤ lieNormSq z :=
    Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have : ‖z j‖ = 0 := by nlinarith [norm_nonneg (z j)]
  simpa using this

/-- The sup norm of `ℂ^m` is at most the Lie norm. -/
theorem norm_le_lieNorm (z : Fin m → ℂ) : ‖z‖ ≤ lieNorm z := by
  refine (pi_norm_le_iff_of_nonneg (lieNorm_nonneg z)).2 fun j => ?_
  have hj : ‖z j‖ ^ 2 ≤ lieNormSq z :=
    Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [lieNormSq_le_lieNorm_sq z, norm_nonneg (z j), lieNorm_nonneg z]

theorem continuous_lieNorm : Continuous (lieNorm (m := m)) := by
  unfold lieNorm lieNormSq lieSq
  fun_prop

/-! ### The Lie ball -/

/-- **The Lie ball** `LB(0, 1) = {z ∈ ℂ^m : L(z) < 1}` [BDSVA, §2, p. 2]. -/
def lieBall (m : ℕ) : Set (Fin m → ℂ) :=
  {z | lieNorm z < 1}

theorem mem_lieBall {z : Fin m → ℂ} : z ∈ lieBall m ↔ lieNorm z < 1 :=
  Iff.rfl

theorem isOpen_lieBall : IsOpen (lieBall m) :=
  isOpen_lt continuous_lieNorm continuous_const

theorem lieBall_eq_ball : lieBall m = (lieSeminorm m).ball 0 1 := by
  ext z; simp [mem_lieBall, Seminorm.mem_ball]

theorem convex_lieBall : Convex ℝ (lieBall m) := by
  rw [lieBall_eq_ball]; exact Seminorm.convex_ball _ _ _

theorem balanced_lieBall : Balanced ℂ (lieBall m) := by
  rw [lieBall_eq_ball]; exact Seminorm.balanced_ball_zero _ _

/-- **The Lie ball lies in the complex unit ball**: `|z| ≤ L(z)`. -/
theorem lieNormSq_lt_one_of_mem_lieBall {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    lieNormSq z < 1 := by
  have := lieNormSq_le_lieNorm_sq z
  nlinarith [lieNorm_nonneg z, mem_lieBall.1 hz]

/-- **The complex unit ball lies in `{|z²| < 1}`**, so the Lie ball does. -/
theorem norm_lieSq_lt_one_of_mem_lieBall {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    ‖lieSq z‖ < 1 :=
  (norm_lieSq_le z).trans_lt (lieNormSq_lt_one_of_mem_lieBall hz)

/-- `closure LB = {L ≤ 1}`. -/
theorem closure_lieBall : closure (lieBall m) = {z | lieNorm z ≤ 1} := by
  refine Subset.antisymm (closure_minimal (fun _ hz => Set.mem_ofPred.2 (le_of_lt hz))
    (isClosed_le continuous_lieNorm continuous_const)) fun z hz => ?_
  have ht : Tendsto (fun t : ℝ => (t : ℂ) • z) (𝓝[<] 1) (𝓝 z) := by
    have : Tendsto (fun t : ℝ => (t : ℂ) • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
      ((Complex.continuous_ofReal.smul continuous_const).tendsto 1)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [mem_lieBall, lieNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  calc t * lieNorm z ≤ t * 1 := mul_le_mul_of_nonneg_left hz ht.1.le
    _ < 1 := by linarith [ht.2]

theorem frontier_lieBall : frontier (lieBall m) = {z | lieNorm z = 1} := by
  rw [frontier, closure_lieBall, isOpen_lieBall.interior_eq]
  ext z
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  exact ⟨fun h => le_antisymm h.1 (not_lt.1 h.2), fun h => ⟨h.le, not_lt.2 h.ge⟩⟩

theorem isCompact_closure_lieBall : IsCompact (closure (lieBall m)) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
  rw [closure_lieBall]
  refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℂ)) (r := 1)).subset fun z hz => ?_
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_lieNorm z).trans hz

/-! ### The Lie sphere -/

/-- The point `e^{iθ}ω` of `ℂ^m`. -/
def lieSpherePoint (θ : ℝ) (ω : EuclideanSpace ℝ (Fin m)) : Fin m → ℂ :=
  Complex.exp (θ * I) • euclideanRealPoint ω

@[simp]
theorem lieSpherePoint_apply (θ : ℝ) (ω : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    lieSpherePoint θ ω j = Complex.exp (θ * I) * (ω j : ℂ) :=
  rfl

/-- **The Lie sphere** `LS^{m−1} = {e^{iθ}ω : θ ∈ ℝ, ω ∈ S^{m−1}}` [BDSVA, §2, p. 2]. -/
def lieSphere (m : ℕ) : Set (Fin m → ℂ) :=
  {z | ∃ θ : ℝ, ∃ ω : EuclideanSpace ℝ (Fin m), ‖ω‖ = 1 ∧ z = lieSpherePoint θ ω}

theorem lieNorm_lieSpherePoint (θ : ℝ) {ω : EuclideanSpace ℝ (Fin m)} (hω : ‖ω‖ = 1) :
    lieNorm (lieSpherePoint θ ω) = 1 := by
  rw [lieSpherePoint, lieNorm_smul, Complex.norm_exp_ofReal_mul_I, lieNorm_euclideanRealPoint,
    hω, one_mul]

theorem lieNormSq_lieSpherePoint (θ : ℝ) {ω : EuclideanSpace ℝ (Fin m)} (hω : ‖ω‖ = 1) :
    lieNormSq (lieSpherePoint θ ω) = 1 := by
  rw [lieSpherePoint, lieNormSq_smul, Complex.norm_exp_ofReal_mul_I,
    lieNormSq_euclideanRealPoint, hω]; norm_num

/-- **The Lie sphere is the part of the boundary of the Lie ball on the complex unit sphere**:
`LS = {L(z) = 1} ∩ {|z| = 1}` [BDSVA, §2, p. 2]. -/
theorem lieSphere_eq : lieSphere m = {z | lieNorm z = 1 ∧ lieNormSq z = 1} := by
  ext z
  refine ⟨fun ⟨θ, ω, hω, hz⟩ => hz ▸ ⟨lieNorm_lieSpherePoint θ hω, lieNormSq_lieSpherePoint θ hω⟩,
    fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨φ, a, b, hab, rfl⟩ := exists_lieDecomposition z
  rw [lieNorm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, lieNorm_complexPoint hab] at h1
  rw [lieNormSq_smul, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul,
    lieNormSq_complexPoint] at h2
  have hprod : ‖a‖ * ‖b‖ = 0 := by nlinarith
  rcases mul_eq_zero.1 hprod with ha | hb
  · rw [norm_eq_zero.1 ha, norm_zero, zero_add] at h1
    refine ⟨φ + Real.pi / 2, b, h1, ?_⟩
    funext j
    simp only [Pi.smul_apply, complexPoint_apply, smul_eq_mul, lieSpherePoint_apply,
      norm_eq_zero.1 ha]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    simp
    ring
  · rw [norm_eq_zero.1 hb, norm_zero, add_zero] at h1
    refine ⟨φ, a, h1, ?_⟩
    funext j
    simp [norm_eq_zero.1 hb]

/-- The real and imaginary parts of `z ∈ ℂ^m`, as vectors of `ℝ^m`. -/
def rePart (z : Fin m → ℂ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j => (z j).re

/-- The imaginary part of `z ∈ ℂ^m`. -/
def imPart (z : Fin m → ℂ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j => (z j).im

theorem complexPoint_rePart_imPart (z : Fin m → ℂ) : complexPoint (rePart z) (imPart z) = z := by
  funext j; simp [rePart, imPart, Complex.re_add_im]

/-- Cauchy–Schwarz with equality: `⟨x, y⟩² = |x|²|y|²` iff `x, y` are linearly dependent. -/
theorem inner_sq_eq_iff_not_linearIndependent (x y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x y ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 ↔ ¬ LinearIndependent ℝ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  push Not
  constructor
  · intro h
    rcases eq_or_ne x 0 with hx | hx
    · exact ⟨1, 0, by simp [hx], fun h => absurd h one_ne_zero⟩
    · have hx2 : ‖x‖ ^ 2 ≠ 0 := by positivity
      set c := inner ℝ x y / ‖x‖ ^ 2
      have hy : y - c • x = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul, real_inner_smul_right,
          Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
        have : ‖y‖ ^ 2 - 2 * (c * inner ℝ x y) + c ^ 2 * ‖x‖ ^ 2 =
            (‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2) / ‖x‖ ^ 2 := by
          simp only [c]; field_simp; ring
        rw [this, h, sub_self, zero_div]
      exact ⟨c, -1, by rw [neg_one_smul, ← sub_eq_add_neg, ← neg_sub, hy, neg_zero],
        fun _ => by norm_num⟩
  · rintro ⟨s, t, hst, hne⟩
    by_cases ht : t = 0
    · have hs : s ≠ 0 := fun hs => hne hs ht
      rw [ht, zero_smul, add_zero, smul_eq_zero] at hst
      have hx : x = 0 := hst.resolve_left hs
      simp [hx]
    · have hy : y = -(s / t) • x := by
        have hty : t • y = -(s • x) := eq_neg_iff_add_eq_zero.2 (by rwa [add_comm])
        have : y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [this, hty, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      rw [hy, real_inner_smul_right, norm_smul, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
      ring_nf
      rw [sq_abs]
      ring

theorem continuous_lieNormSq : Continuous (lieNormSq (m := m)) := by
  unfold lieNormSq; fun_prop

theorem lieNormSq_rePart_imPart (z : Fin m → ℂ) :
    lieNormSq z = ‖rePart z‖ ^ 2 + ‖imPart z‖ ^ 2 := by
  conv_lhs => rw [← complexPoint_rePart_imPart z]
  exact lieNormSq_complexPoint _ _

theorem norm_lieSq_sq_rePart_imPart (z : Fin m → ℂ) :
    ‖lieSq z‖ ^ 2 = (‖rePart z‖ ^ 2 - ‖imPart z‖ ^ 2) ^ 2 +
      4 * inner ℝ (rePart z) (imPart z) ^ 2 := by
  conv_lhs => rw [← complexPoint_rePart_imPart z]
  rw [lieSq_complexPoint, Complex.sq_norm,
    show (2 : ℂ) * (inner ℝ (rePart z) (imPart z) : ℝ) =
      ((2 * inner ℝ (rePart z) (imPart z) : ℝ) : ℂ) by push_cast; ring,
    Complex.normSq_add_mul_I]
  ring

/-- **The Lie sphere as the points `x + iy` with `x, y` linearly dependent on the complex unit
sphere** [BDSVA, §2, p. 2]: the boundary points of the Lie ball on the complex unit sphere are
those with linearly dependent real and imaginary parts. -/
theorem lieSphere_eq_not_linearIndependent :
    lieSphere m =
      {z | lieNormSq z = 1 ∧ ¬ LinearIndependent ℝ ![rePart z, imPart z]} := by
  rw [lieSphere_eq]
  ext z
  simp only [mem_ofPred_eq]
  rw [and_comm]
  refine and_congr_right fun hN => ?_
  rw [← inner_sq_eq_iff_not_linearIndependent]
  have hQ := norm_lieSq_sq_rePart_imPart z
  have hN' := lieNormSq_rePart_imPart z
  have hQ1 : ‖lieSq z‖ ^ 2 ≤ 1 := by
    have := norm_lieSq_le z
    rw [hN] at this
    nlinarith [norm_nonneg (lieSq z)]
  constructor
  · intro h1
    have h2 := lieNorm_sq z
    rw [h1, hN] at h2
    have h3 : √(1 ^ 2 - ‖lieSq z‖ ^ 2) = 0 := by linarith
    rw [Real.sqrt_eq_zero'] at h3
    have h4 : ‖lieSq z‖ ^ 2 = 1 := by linarith
    nlinarith
  · intro h
    have h4 : ‖lieSq z‖ ^ 2 = lieNormSq z ^ 2 := by rw [hQ, hN', h]; ring
    rw [lieNorm, h4, sub_self, Real.sqrt_zero, add_zero, hN, Real.sqrt_one]

theorem isCompact_lieSphere : IsCompact (lieSphere m) := by
  rw [lieSphere_eq]
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq continuous_lieNorm continuous_const).inter
      (isClosed_eq continuous_lieNormSq continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℂ)) (r := 1)).subset fun z hz => ?_
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_lieNorm z).trans hz.1.le

theorem lieNorm_eq_one_of_mem_lieSphere {z : Fin m → ℂ} (hz : z ∈ lieSphere m) :
    lieNorm z = 1 := by
  rw [lieSphere_eq] at hz; exact hz.1

/-- **The Lie sphere lies in the boundary of the Lie ball.** -/
theorem lieSphere_subset_frontier_lieBall : lieSphere m ⊆ frontier (lieBall m) := by
  intro z hz
  rw [frontier_lieBall]
  exact lieNorm_eq_one_of_mem_lieSphere hz

theorem lieSphere_subset_closure_lieBall : lieSphere m ⊆ closure (lieBall m) :=
  lieSphere_subset_frontier_lieBall.trans frontier_subset_closure

theorem lieSpherePoint_mem_lieSphere (θ : ℝ) {ω : EuclideanSpace ℝ (Fin m)} (hω : ‖ω‖ = 1) :
    lieSpherePoint θ ω ∈ lieSphere m :=
  ⟨θ, ω, hω, rfl⟩

theorem lieSphere_nonempty (hm : 0 < m) : (lieSphere m).Nonempty :=
  ⟨_, lieSpherePoint_mem_lieSphere 0
    (by simp : ‖EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)‖ = 1)⟩

/-- The Lie sphere is invariant under unimodular scalars. -/
theorem smul_mem_lieSphere {c : ℂ} (hc : ‖c‖ = 1) {z : Fin m → ℂ} (hz : z ∈ lieSphere m) :
    c • z ∈ lieSphere m := by
  rw [lieSphere_eq] at hz ⊢
  exact ⟨by rw [lieNorm_smul, hc, one_mul, hz.1], by rw [lieNormSq_smul, hc, hz.2]; norm_num⟩

end ClassicalAnalysis

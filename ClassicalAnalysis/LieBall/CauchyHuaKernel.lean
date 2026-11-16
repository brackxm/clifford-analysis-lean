/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.LieBall.Maximum
public import ClassicalAnalysis.HarmonicPolynomial
public import ClassicalAnalysis.Gegenbauer.UniformBound

/-!
# The Cauchy–Hua kernel of the Lie ball

The Cauchy–Hua kernel of [BDSVA, §3, p. 3] is
`K₊(z, e^{iθ}ω) = (1 − 2⟨z, w̄⟩ + z² w̄²)^{−m/2}`, `w = e^{iθ}ω` on the Lie sphere,
`1 − 2⟨z, w̄⟩ + z²w̄² = 1 − 2e^{−iθ}⟨z, ω⟩ + e^{−2iθ}z²`.  It is defined here as the series
`∑ₙ e^{−inθ} Q_n(z, ω)` (`cauchyHuaKernel`) of the homogenized Gegenbauer polynomials
`Q_n(z, ω) = ∑_{i ≤ n/2} c_{n,i} ⟨z, ω⟩^{n−2i} (z²)^i` (`cauchyHuaPoly`), `c_{n,i}` the
coefficients of `C_n^{m/2}` (`gegenbauerTermCoeff`, `gegenbauerPolynomial_eval_eq_sum`), so that
`Q_n(rη, ω) = rⁿ C_n^{m/2}(⟨ω, η⟩)` at real points
(`eval_cauchyHuaPoly_euclideanRealPoint_smul`).

## Main results

* `isHomogeneous_cauchyHuaPoly`, `eval_cauchyHuaPoly`, `eval_cauchyHuaPoly_neg` — `Q_n(·, ω)` is
  homogeneous of degree `n`, and `Q_n(z, −ω) = (−1)ⁿ Q_n(z, ω)`.
* `norm_eval_cauchyHuaPoly_le` — **`|Q_n(z, ω)| ≤ C_n^{m/2}(1) L(z)ⁿ`**, `L` the Lie norm: the
  bound `|C_n^{m/2}| ≤ C_n^{m/2}(1)` on `[−1, 1]` (`abs_gegenbauerPolynomial_half_le`, from
  `abs_gegenbauerPolynomial_eval_le_eval_one`) on the real unit ball, extended by
  `norm_eval_le_mul_lieNorm_pow`.
* `hasSum_cauchyHuaKernel`, `summable_norm_cauchyHuaKernel`, `norm_cauchyHuaKernel_le`,
  `continuous_cauchyHuaKernel` — for `z` in the Lie ball the series converges absolutely,
  uniformly on the Lie sphere, to a continuous function of `(θ, ω)` bounded by
  `cauchyHuaBound z = ∑ₙ C_n^{m/2}(1) L(z)ⁿ`.
* `cauchyHuaKernel_euclideanRealPoint` — **the closed form at real points**:
  `K₊(rη, e^{iθ}ω) = (1 − 2re^{−iθ}⟨ω, η⟩ + r²e^{−2iθ})^{−m/2}` (principal branch) for `|r| < 1`,
  from the generating function of the Gegenbauer polynomials on the complex unit disc
  (`hasSum_gegenbauerPolynomial_eval_mul_pow_of_norm_lt_one`).
* `cauchyHuaKernel_add_pi_neg`, `lieSpherePoint_add_pi_neg`, `cauchyHuaKernel_add_two_pi` —
  `e^{i(θ+π)}(−ω) = e^{iθ}ω` and the kernel agrees at the two parameters: it is a function on the
  Lie sphere.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Metric Set Filter Topology Finset

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ### The homogeneous Cauchy–Hua polynomials -/

/-- The polynomial `z² = ∑ⱼ zⱼ²` (`polyRadiusSq ℂ`) evaluates to `lieSq`. -/
theorem eval_polyRadiusSq (z : Fin m → ℂ) : MvPolynomial.eval z (polyRadiusSq ℂ m) = lieSq z := by
  simp [polyRadiusSq, lieSq]

/-- **The homogenized Gegenbauer polynomial**
`Q_n(z, ω) = ∑_{i ≤ n/2} c_{n,i} ⟨z, ω⟩^{n−2i} (z²)^i`, `c_{n,i}` the coefficients of
`C_n^{m/2}`, as a polynomial in `z ∈ ℂ^m`: the complexification of
`x ↦ |x|ⁿ C_n^{m/2}(⟨x/|x|, ω⟩)` (`eval_cauchyHuaPoly_euclideanRealPoint_smul`), the term of
degree `n` of the Cauchy–Hua kernel [BDSVA, §3, p. 3]. -/
def cauchyHuaPoly (n : ℕ) (ω : EuclideanSpace ℝ (Fin m)) : MvPolynomial (Fin m) ℂ :=
  ∑ i ∈ range (n / 2 + 1),
    MvPolynomial.C ((gegenbauerTermCoeff ((m : ℝ) / 2) n i : ℝ) : ℂ) *
      lieBilinPoly (euclideanRealPoint ω) ^ (n - 2 * i) * polyRadiusSq ℂ m ^ i

theorem eval_cauchyHuaPoly (n : ℕ) (ω : EuclideanSpace ℝ (Fin m)) (z : Fin m → ℂ) :
    MvPolynomial.eval z (cauchyHuaPoly n ω) =
      ∑ i ∈ range (n / 2 + 1), ((gegenbauerTermCoeff ((m : ℝ) / 2) n i : ℝ) : ℂ) *
        lieBilin (euclideanRealPoint ω) z ^ (n - 2 * i) * lieSq z ^ i := by
  simp [cauchyHuaPoly, eval_lieBilinPoly, eval_polyRadiusSq]

theorem isHomogeneous_cauchyHuaPoly (n : ℕ) (ω : EuclideanSpace ℝ (Fin m)) :
    (cauchyHuaPoly n ω).IsHomogeneous n := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : 2 * i ≤ n := by
    have := Finset.mem_range.1 hi; omega
  have h := (((isHomogeneous_lieBilinPoly_pow (euclideanRealPoint ω) (n - 2 * i)).C_mul
    ((gegenbauerTermCoeff ((m : ℝ) / 2) n i : ℝ) : ℂ))).mul
    ((isHomogeneous_polyRadiusSq (n := m)).pow i)
  rwa [show n - 2 * i + 2 * i = n by omega] at h

theorem lieBilin_euclideanRealPoint (ω x : EuclideanSpace ℝ (Fin m)) :
    lieBilin (euclideanRealPoint ω) (euclideanRealPoint x) = ((inner ℝ ω x : ℝ) : ℂ) := by
  rw [real_inner_euclideanSpace_eq_sum]; simp [lieBilin]

theorem lieSq_euclideanRealPoint (x : EuclideanSpace ℝ (Fin m)) :
    lieSq (euclideanRealPoint x) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← complexPoint_zero_right, lieSq_complexPoint_of_inner_eq_zero (inner_zero_right x)]
  simp

/-- **`Q_n` at real points**: `Q_n(rη, ω) = rⁿ C_n^{m/2}(⟨ω, η⟩)` for unit `η`. -/
theorem eval_cauchyHuaPoly_euclideanRealPoint_smul (n : ℕ) (ω : EuclideanSpace ℝ (Fin m))
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) (r : ℝ) :
    MvPolynomial.eval (euclideanRealPoint (r • η)) (cauchyHuaPoly n ω) =
      ((r ^ n * (gegenbauerPolynomial ((m : ℝ) / 2) n).eval (inner ℝ ω η) : ℝ) : ℂ) := by
  rw [eval_cauchyHuaPoly, gegenbauerPolynomial_eval_eq_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : 2 * i ≤ n := by have := Finset.mem_range.1 hi; omega
  have hsq : ‖r • η‖ ^ 2 = r ^ 2 := by rw [norm_smul, Real.norm_eq_abs, hη, mul_one, sq_abs]
  rw [lieBilin_euclideanRealPoint, lieSq_euclideanRealPoint, hsq, real_inner_smul_right]
  push_cast
  rw [mul_pow, ← pow_mul]
  have hn : (r : ℂ) ^ n = (r : ℂ) ^ (n - 2 * i) * (r : ℂ) ^ (2 * i) := by
    rw [← pow_add, show n - 2 * i + 2 * i = n by omega]
  rw [hn]
  ring

/-- A unit vector in the direction of `x` (any unit vector if `x = 0`). -/
def sphereDirection (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if x = 0 then EuclideanSpace.single (⟨0, hm⟩ : Fin m) 1 else ‖x‖⁻¹ • x

theorem norm_sphereDirection (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    ‖sphereDirection hm x‖ = 1 := by
  unfold sphereDirection
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem norm_smul_sphereDirection (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ • sphereDirection hm x = x := by
  unfold sphereDirection
  split_ifs with h
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem abs_inner_le_one {ω η : EuclideanSpace ℝ (Fin m)} (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1) :
    |inner ℝ ω η| ≤ 1 := by
  simpa [hω, hη] using abs_real_inner_le_norm ω η

/-- `|C_n^{m/2}(t)| ≤ C_n^{m/2}(1)` on `[−1, 1]`, `m ≥ 1`. -/
theorem abs_gegenbauerPolynomial_half_le {m : ℕ} (hm : 0 < m) (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |(gegenbauerPolynomial ((m : ℝ) / 2) n).eval t| ≤
      (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 :=
  abs_gegenbauerPolynomial_eval_le_eval_one (by positivity) n (abs_le.1 ht)

/-- **The bound on the real unit ball**: `|Q_n(x, ω)| ≤ C_n^{m/2}(1)` for real `|x| ≤ 1`. -/
theorem norm_eval_cauchyHuaPoly_euclideanRealPoint_le (hm : 0 < m) (n : ℕ)
    {ω : EuclideanSpace ℝ (Fin m)} (hω : ‖ω‖ = 1) {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ ≤ 1) :
    ‖MvPolynomial.eval (euclideanRealPoint x) (cauchyHuaPoly n ω)‖ ≤
      (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 := by
  rw [← norm_smul_sphereDirection hm x,
    eval_cauchyHuaPoly_euclideanRealPoint_smul n ω (norm_sphereDirection hm x), Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  have h := abs_gegenbauerPolynomial_half_le hm n (abs_inner_le_one hω (norm_sphereDirection hm x))
  calc ‖x‖ ^ n * |(gegenbauerPolynomial ((m : ℝ) / 2) n).eval (inner ℝ ω (sphereDirection hm x))|
      ≤ 1 * (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg x) hx
    _ = _ := one_mul _

/-- **The Lie norm bound** `|Q_n(z, ω)| ≤ C_n^{m/2}(1) L(z)ⁿ`
(`norm_eval_le_mul_lieNorm_pow`). -/
theorem norm_eval_cauchyHuaPoly_le (hm : 0 < m) (n : ℕ) {ω : EuclideanSpace ℝ (Fin m)}
    (hω : ‖ω‖ = 1) (z : Fin m → ℂ) :
    ‖MvPolynomial.eval z (cauchyHuaPoly n ω)‖ ≤
      (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 * lieNorm z ^ n :=
  norm_eval_le_mul_lieNorm_pow (isHomogeneous_cauchyHuaPoly n ω)
    (fun _ hx => norm_eval_cauchyHuaPoly_euclideanRealPoint_le hm n hω hx) z

theorem euclideanRealPoint_neg (ω : EuclideanSpace ℝ (Fin m)) :
    euclideanRealPoint (-ω) = -euclideanRealPoint ω := by
  funext j; simp

/-- **Parity**: `Q_n(z, −ω) = (−1)ⁿ Q_n(z, ω)`. -/
theorem eval_cauchyHuaPoly_neg (n : ℕ) (ω : EuclideanSpace ℝ (Fin m)) (z : Fin m → ℂ) :
    MvPolynomial.eval z (cauchyHuaPoly n (-ω)) =
      (-1) ^ n * MvPolynomial.eval z (cauchyHuaPoly n ω) := by
  rw [eval_cauchyHuaPoly, eval_cauchyHuaPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : 2 * i ≤ n := by have := Finset.mem_range.1 hi; omega
  rw [euclideanRealPoint_neg, ← neg_one_smul ℂ (euclideanRealPoint ω), lieBilin_smul_left,
    mul_pow]
  have hn : ((-1 : ℂ)) ^ n = (-1) ^ (n - 2 * i) := by
    rw [show n = n - 2 * i + 2 * i by omega, pow_add, pow_mul]
    norm_num
  rw [hn]
  ring

/-! ### The kernel -/

/-- `∑ₙ C_n^{m/2}(1) ρⁿ` converges for `0 ≤ ρ < 1`. -/
theorem summable_gegenbauerPolynomial_eval_one_mul_pow (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    Summable fun n => (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 * ρ ^ n :=
  (hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one _ (by norm_num)
    (by rwa [abs_of_nonneg hρ0])).summable

/-- **The Cauchy–Hua kernel** [BDSVA, §3, p. 3]:
`K₊(z, e^{iθ}ω) = ∑ₙ e^{−inθ} Q_n(z, ω)`, for `z` in the Lie ball and `e^{iθ}ω` on the Lie
sphere.  For real `z` its sum is `(1 − 2e^{−iθ}⟨z, ω⟩ + e^{−2iθ}z²)^{−m/2}`
(`cauchyHuaKernel_euclideanRealPoint`), the paper's `(1 − 2⟨z, w̄⟩ + z² w̄²)^{−m/2}` at
`w = e^{iθ}ω`. -/
def cauchyHuaKernel (z : Fin m → ℂ) (θ : ℝ) (ω : EuclideanSpace ℝ (Fin m)) : ℂ :=
  ∑' n : ℕ, Complex.exp (-((n : ℝ) * θ) * I) * MvPolynomial.eval z (cauchyHuaPoly n ω)

/-- The majorant `∑ₙ C_n^{m/2}(1) L(z)ⁿ` of the Cauchy–Hua kernel. -/
def cauchyHuaBound (z : Fin m → ℂ) : ℝ :=
  ∑' n : ℕ, (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 * lieNorm z ^ n

theorem norm_cauchyHuaKernel_term_le (hm : 0 < m) (z : Fin m → ℂ) (θ : ℝ)
    {ω : EuclideanSpace ℝ (Fin m)} (hω : ‖ω‖ = 1) (n : ℕ) :
    ‖Complex.exp (-((n : ℝ) * θ) * I) * MvPolynomial.eval z (cauchyHuaPoly n ω)‖ ≤
      (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 * lieNorm z ^ n := by
  rw [norm_mul, show -((n : ℝ) * θ) * I = ((-((n : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_eval_cauchyHuaPoly_le hm n hω z

theorem summable_cauchyHuaBound {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    Summable fun n => (gegenbauerPolynomial ((m : ℝ) / 2) n).eval 1 * lieNorm z ^ n :=
  summable_gegenbauerPolynomial_eval_one_mul_pow m (lieNorm_nonneg z) hz

/-- The series of the Cauchy–Hua kernel converges absolutely on `LB × LS`. -/
theorem summable_norm_cauchyHuaKernel (hm : 0 < m) {z : Fin m → ℂ} (hz : z ∈ lieBall m)
    (θ : ℝ) {ω : EuclideanSpace ℝ (Fin m)} (hω : ‖ω‖ = 1) :
    Summable fun n : ℕ =>
      ‖Complex.exp (-((n : ℝ) * θ) * I) * MvPolynomial.eval z (cauchyHuaPoly n ω)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_cauchyHuaKernel_term_le hm z θ hω) (summable_cauchyHuaBound hz)

theorem hasSum_cauchyHuaKernel (hm : 0 < m) {z : Fin m → ℂ} (hz : z ∈ lieBall m) (θ : ℝ)
    {ω : EuclideanSpace ℝ (Fin m)} (hω : ‖ω‖ = 1) :
    HasSum (fun n : ℕ =>
      Complex.exp (-((n : ℝ) * θ) * I) * MvPolynomial.eval z (cauchyHuaPoly n ω))
      (cauchyHuaKernel z θ ω) :=
  (summable_norm_cauchyHuaKernel hm hz θ hω).of_norm.hasSum

/-- **The Cauchy–Hua kernel is bounded**: `|K₊(z, e^{iθ}ω)| ≤ ∑ₙ C_n^{m/2}(1) L(z)ⁿ`. -/
theorem norm_cauchyHuaKernel_le (hm : 0 < m) {z : Fin m → ℂ} (hz : z ∈ lieBall m) (θ : ℝ)
    {ω : EuclideanSpace ℝ (Fin m)} (hω : ‖ω‖ = 1) :
    ‖cauchyHuaKernel z θ ω‖ ≤ cauchyHuaBound z :=
  (norm_tsum_le_tsum_norm (summable_norm_cauchyHuaKernel hm hz θ hω)).trans
    ((summable_norm_cauchyHuaKernel hm hz θ hω).tsum_le_tsum
      (norm_cauchyHuaKernel_term_le hm z θ hω) (summable_cauchyHuaBound hz))

theorem continuous_eval_cauchyHuaPoly (n : ℕ) (z : Fin m → ℂ) :
    Continuous fun ω : EuclideanSpace ℝ (Fin m) =>
      MvPolynomial.eval z (cauchyHuaPoly n ω) := by
  simp only [eval_cauchyHuaPoly, lieBilin, euclideanRealPoint_apply]
  fun_prop

/-- **The Cauchy–Hua kernel is continuous on `ℝ × S^{m−1}`** for fixed `z` in the Lie ball. -/
theorem continuous_cauchyHuaKernel (hm : 0 < m) {z : Fin m → ℂ} (hz : z ∈ lieBall m) :
    Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      cauchyHuaKernel z p.1 p.2 := by
  refine continuous_tsum (fun n => ?_) (summable_cauchyHuaBound hz) fun n p => ?_
  · exact (by fun_prop : Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      Complex.exp (-((n : ℝ) * p.1) * I)).mul
      ((continuous_eval_cauchyHuaPoly n z).comp (continuous_subtype_val.comp continuous_snd))
  · exact norm_cauchyHuaKernel_term_le hm z p.1 (by simp) n

/-- **`K₊(z, ·)` is a function on the Lie sphere**: `e^{i(θ+π)}(−ω) = e^{iθ}ω`, and the kernel
agrees at the two parameters. -/
theorem cauchyHuaKernel_add_pi_neg (z : Fin m → ℂ) (θ : ℝ) (ω : EuclideanSpace ℝ (Fin m)) :
    cauchyHuaKernel z (θ + Real.pi) (-ω) = cauchyHuaKernel z θ ω := by
  unfold cauchyHuaKernel
  congr 1
  funext n
  have e : Complex.exp (-(((n : ℝ) : ℂ) * ((θ + Real.pi : ℝ) : ℂ)) * I) =
      Complex.exp (-((n : ℝ) * θ) * I) * (-1) ^ n := by
    rw [show -(((n : ℝ) : ℂ) * ((θ + Real.pi : ℝ) : ℂ)) * I =
      -((n : ℝ) * θ) * I + (n : ℂ) * (-(Real.pi * I)) by push_cast; ring, Complex.exp_add,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [eval_cauchyHuaPoly_neg, e, mul_assoc, ← mul_assoc ((-1 : ℂ) ^ n), ← mul_pow]
  norm_num

theorem lieSpherePoint_add_pi_neg (θ : ℝ) (ω : EuclideanSpace ℝ (Fin m)) :
    lieSpherePoint (θ + Real.pi) (-ω) = lieSpherePoint θ ω := by
  funext j
  simp only [lieSpherePoint_apply, PiLp.neg_apply, Complex.ofReal_neg]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem cauchyHuaKernel_add_two_pi (z : Fin m → ℂ) (θ : ℝ) (ω : EuclideanSpace ℝ (Fin m)) :
    cauchyHuaKernel z (θ + 2 * Real.pi) ω = cauchyHuaKernel z θ ω := by
  have h := cauchyHuaKernel_add_pi_neg z (θ + Real.pi) (-ω)
  rw [neg_neg, cauchyHuaKernel_add_pi_neg, add_assoc, ← two_mul] at h
  exact h

/-- **The closed form at real points** [BDSVA, §3, p. 3]: for `|r| < 1` and unit `η, ω`,
`K₊(rη, e^{iθ}ω) = (1 − 2re^{−iθ}⟨ω, η⟩ + r²e^{−2iθ})^{−m/2}` (principal branch), the
generating function of the Gegenbauer polynomials `C_n^{m/2}` at `w = re^{−iθ}`. -/
theorem cauchyHuaKernel_euclideanRealPoint {η ω : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1)
    (hω : ‖ω‖ = 1) {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    cauchyHuaKernel (euclideanRealPoint (r • η)) θ ω =
      1 / (1 - 2 * ((inner ℝ ω η : ℝ) : ℂ) * (r * Complex.exp (-(θ * I))) +
        (r * Complex.exp (-(θ * I))) ^ 2) ^ (((m : ℝ) / 2 : ℝ) : ℂ) := by
  have h := hasSum_gegenbauerPolynomial_eval_mul_pow_of_norm_lt_one ((m : ℝ) / 2)
    (abs_inner_le_one hω hη) (w := r * Complex.exp (-(θ * I))) (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        mul_one]
      exact hr)
  rw [gegenbauerGeneratingFunction] at h
  rw [← h.tsum_eq, cauchyHuaKernel]
  congr 1
  funext n
  rw [eval_cauchyHuaPoly_euclideanRealPoint_smul n ω hη r, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

end ClassicalAnalysis

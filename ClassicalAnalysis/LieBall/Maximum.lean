/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.LieBall.Basic
public import ClassicalAnalysis.Calculus.CoordinatePolynomial
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# The Shilov boundary of the Lie ball, polynomial bounds and Siciak's theorem

The statements of [BDSVA, §2, p. 2] on the Lie ball `LB` and the Lie sphere `LS`
(`ClassicalAnalysis/LieBall/Basic.lean`).

## Main results

* `exists_mem_lieSphere_norm_le`, `exists_mem_lieSphere_isMaxOn` — **the Lie sphere is the Shilov
  boundary of the Lie ball**: a function holomorphic in `LB` and continuous on its closure, with
  values in a complex normed space, is bounded in modulus at every point of the closed Lie ball
  by its modulus at a point of `LS`, and the maximum over the closed ball is attained on `LS`.
* `norm_eval_le_mul_lieNorm_pow` — a homogeneous polynomial `R` of degree `k` with `|R| ≤ M` on
  the real closed unit ball satisfies `|R(z)| ≤ M L(z)ᵏ` on `ℂ^m`.
* `normallyConvergentOn_lieBall`, `subset_lieBall_of_normallyConvergentOn` — **Siciak's
  theorem**: a series of homogeneous polynomials `∑ₖ Rₖ` (`deg Rₖ = k`) normally convergent in the
  open real unit ball (`NormallyConvergentOnRealBall`) has its complexification normally
  convergent in `LB` (`NormallyConvergentOn`), and `LB` is the largest set with this property.
  Siciak's theorem is about harmonic series; (i) holds for all homogeneous polynomials.
* `eq_of_forall_eval_euclideanRealPoint_eq` — a complex polynomial on `ℂ^m` is determined by its
  values on `ℝ^m`.

## The route

Write `z = e^{iφ}(a + ib)`, `a ⊥ b`.  If `a` or `b` vanishes, `z` lies on the disc
`{ζu : |ζ| ≤ 1}` through a real unit vector `u`; otherwise on the complex plane spanned by
`u = a/|a|`, `v = b/|b|`, where in null coordinates `w₁ = s + it`, `w₂ = s − it` of `su + tv`
the Lie norm is `max(|w₁|, |w₂|)` (`lieNorm_lieBidiscPoint`): the slice of `LB` is a bidisc whose
torus lies on `LS` (`lieBidiscPoint_mem_lieSphere`).  The one-variable maximum modulus principle
(`exists_norm_eq_one_norm_le`), once on a disc or twice on the bidisc, gives the bound for
functions holomorphic on a larger Lie ball `{L < ρ}`
(`exists_mem_lieSphere_norm_le_of_differentiableOn`); for a function only continuous up to the
boundary apply it to `f(rz)`, `r → 1⁻`, along a sequence, `LS` being compact.  The polynomial
bound is the Shilov bound for `R(z/L(z))`, and `|R(e^{iθ}ω)| = |R(ω)|`; Siciak's maximality
uses `Rₖ(x) = ⟨w, x⟩ᵏ` with `w` Lie-dual and `⟨w, z⟩ = L(z) ≥ 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Metric Set Filter Topology

namespace ClassicalAnalysis

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Polynomials on `ℂ^m` -/

theorem continuous_euclideanRealPoint : Continuous (euclideanRealPoint (N := m)) := by
  unfold euclideanRealPoint; fun_prop

/-! ### The maximum principle on discs -/

/-- **The maximum modulus principle on the unit disc**, with attainment: a function holomorphic on
a disc of radius `ρ > 1` is bounded on the closed unit disc by its value at some point of the
unit circle. -/
theorem exists_norm_eq_one_norm_le {h : ℂ → E} {ρ : ℝ} (hρ : 1 < ρ)
    (hh : DifferentiableOn ℂ h (ball 0 ρ)) {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ ≤ 1) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖h ζ₀‖ ≤ ‖h ζ‖ := by
  have hcont : ContinuousOn h (sphere 0 1) := hh.continuousOn.mono (sphere_subset_ball hρ)
  obtain ⟨ζ, hζ, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.norm
  refine ⟨ζ, by simpa using hζ, ?_⟩
  have hdcc : DiffContOnCl ℂ h (ball 0 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball 0 one_ne_zero]
    exact hh.mono (closedBall_subset_ball hρ)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdcc (fun z hz => ?_) ?_
  · rw [frontier_ball 0 one_ne_zero] at hz
    exact hmax hz
  · rw [closure_ball 0 one_ne_zero, mem_closedBall, dist_zero_right]
    exact hζ₀

theorem euclideanRealPoint_mem_lieSphere {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) :
    euclideanRealPoint u ∈ lieSphere m := by
  refine ⟨0, u, hu, ?_⟩
  rw [lieSpherePoint, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]

/-- The disc through a real unit vector: `‖F(ζ₀ u)‖ ≤ ‖F(w)‖` for some `w` on the Lie sphere. -/
theorem exists_mem_lieSphere_norm_le_smul {F : (Fin m → ℂ) → E} {ρ : ℝ} (hρ : 1 < ρ)
    (hF : DifferentiableOn ℂ F {z | lieNorm z < ρ}) {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1)
    {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ ≤ 1) :
    ∃ w ∈ lieSphere m, ‖F (ζ₀ • euclideanRealPoint u)‖ ≤ ‖F w‖ := by
  have hd : DifferentiableOn ℂ (fun ζ : ℂ => F (ζ • euclideanRealPoint u)) (ball 0 ρ) := by
    refine hF.comp (by fun_prop : Differentiable ℂ fun ζ : ℂ => ζ • euclideanRealPoint u
      ).differentiableOn fun ζ hζ => ?_
    rw [mem_ball, dist_zero_right] at hζ
    simp only [mem_ofPred_eq]
    rw [lieNorm_smul, lieNorm_euclideanRealPoint, hu, mul_one]
    exact hζ
  obtain ⟨ζ, hζ, hle⟩ := exists_norm_eq_one_norm_le hρ hd hζ₀
  exact ⟨_, smul_mem_lieSphere hζ (euclideanRealPoint_mem_lieSphere hu), hle⟩

/-! ### The bidisc in a complex plane -/

theorem norm_sq_smul_add_smul (α β : ℂ) (x y : ℝ) :
    ‖α * (x : ℂ) + β * (y : ℂ)‖ ^ 2 =
      (α.re ^ 2 + α.im ^ 2) * x ^ 2 + (β.re ^ 2 + β.im ^ 2) * y ^ 2 +
        2 * (α.re * β.re + α.im * β.im) * (x * y) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- For orthonormal real `u, v`: `|αu + βv|² = |α|² + |β|²`. -/
theorem lieNormSq_smul_add_smul {u v : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (α β : ℂ) :
    lieNormSq (α • euclideanRealPoint u + β • euclideanRealPoint v) = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  have e : ∀ j, ‖(α • euclideanRealPoint u + β • euclideanRealPoint v) j‖ ^ 2 =
      (α.re ^ 2 + α.im ^ 2) * u j ^ 2 + (β.re ^ 2 + β.im ^ 2) * v j ^ 2 +
        2 * (α.re * β.re + α.im * β.im) * (u j * v j) := fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, euclideanRealPoint_apply, smul_eq_mul]
    exact norm_sq_smul_add_smul α β (u j) (v j)
  rw [lieNormSq]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
    ← real_inner_euclideanSpace_eq_sum, hu, hv, huv,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- For orthonormal real `u, v`: `(αu + βv)² = α² + β²`. -/
theorem lieSq_smul_add_smul {u v : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (α β : ℂ) :
    lieSq (α • euclideanRealPoint u + β • euclideanRealPoint v) = α ^ 2 + β ^ 2 := by
  have e : ∀ j, (α • euclideanRealPoint u + β • euclideanRealPoint v) j ^ 2 =
      α ^ 2 * ((u j ^ 2 : ℝ) : ℂ) + β ^ 2 * ((v j ^ 2 : ℝ) : ℂ) +
        2 * α * β * ((u j * v j : ℝ) : ℂ) := fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, euclideanRealPoint_apply, smul_eq_mul]
    push_cast
    ring
  rw [lieSq]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
    ← real_inner_euclideanSpace_eq_sum, hu, hv, huv]
  push_cast
  ring

/-- The point `((w₁ + w₂)/2) u + ((w₁ − w₂)/(2i)) v` of the complex plane spanned by `u, v`, in the
null coordinates `w₁ = s + it`, `w₂ = s − it` of `su + tv`. -/
def lieBidiscPoint (u v : EuclideanSpace ℝ (Fin m)) (w₁ w₂ : ℂ) : Fin m → ℂ :=
  ((w₁ + w₂) / 2) • euclideanRealPoint u + ((w₁ - w₂) / (2 * I)) • euclideanRealPoint v

/-- **The slice of the Lie ball by a complex plane is a bidisc**: for orthonormal real `u, v`,
`L(lieBidiscPoint u v w₁ w₂) = max |w₁| |w₂|`. -/
theorem lieNorm_lieBidiscPoint {u v : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (w₁ w₂ : ℂ) :
    lieNorm (lieBidiscPoint u v w₁ w₂) = max ‖w₁‖ ‖w₂‖ := by
  set p := ‖w₁‖
  set q := ‖w₂‖
  have h2I : ‖(2 : ℂ) * I‖ = 2 := by simp
  have hpar : ‖w₁ + w₂‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 = 2 * p ^ 2 + 2 * q ^ 2 := by
    simp only [p, q, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  have hN : lieNormSq (lieBidiscPoint u v w₁ w₂) =
      ((p + q) / 2) ^ 2 + (|p - q| / 2) ^ 2 := by
    rw [lieBidiscPoint, lieNormSq_smul_add_smul hu hv huv, norm_div, norm_div, h2I,
      Complex.norm_two, div_pow, div_pow, div_pow, div_pow, sq_abs]
    nlinarith [hpar]
  have hQ : ‖lieSq (lieBidiscPoint u v w₁ w₂)‖ = |((p + q) / 2) ^ 2 - (|p - q| / 2) ^ 2| := by
    rw [lieBidiscPoint, lieSq_smul_add_smul hu hv huv]
    have h : ((w₁ + w₂) / 2) ^ 2 + ((w₁ - w₂) / (2 * I)) ^ 2 = w₁ * w₂ := by
      have hI : (2 * I) ^ 2 = -4 := by rw [mul_pow, I_sq]; norm_num
      rw [div_pow, div_pow, hI]
      ring
    rw [h, norm_mul, div_pow, div_pow, sq_abs,
      show (p + q) ^ 2 / 2 ^ 2 - (p - q) ^ 2 / 2 ^ 2 = p * q by ring,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [lieNorm_eq_add (by positivity) (by positivity) hN hQ]
  rcases le_total p q with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring

/-- **The torus of the bidisc lies on the Lie sphere.** -/
theorem lieBidiscPoint_mem_lieSphere {u v : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1) :
    lieBidiscPoint u v w₁ w₂ ∈ lieSphere m := by
  rw [lieSphere_eq]
  refine ⟨by rw [lieNorm_lieBidiscPoint hu hv huv, h₁, h₂, max_self], ?_⟩
  have h2I : ‖(2 : ℂ) * I‖ = 2 := by simp
  have hpar : ‖w₁ + w₂‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 = 2 * ‖w₁‖ ^ 2 + 2 * ‖w₂‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  rw [lieBidiscPoint, lieNormSq_smul_add_smul hu hv huv, norm_div, norm_div, h2I, Complex.norm_two,
    div_pow, div_pow]
  rw [h₁, h₂] at hpar
  linarith

theorem differentiable_lieBidiscPoint_left (u v : EuclideanSpace ℝ (Fin m)) (w₂ : ℂ) :
    Differentiable ℂ fun w₁ : ℂ => lieBidiscPoint u v w₁ w₂ := by
  unfold lieBidiscPoint; fun_prop

theorem differentiable_lieBidiscPoint_right (u v : EuclideanSpace ℝ (Fin m)) (w₁ : ℂ) :
    Differentiable ℂ fun w₂ : ℂ => lieBidiscPoint u v w₁ w₂ := by
  unfold lieBidiscPoint; fun_prop

/-- **The maximum principle on the bidisc**: for `|w₁|, |w₂| ≤ 1` and a unimodular `c`,
`‖F(c · lieBidiscPoint u v w₁ w₂)‖` is bounded by the value of `‖F‖` at a point of the Lie sphere,
by the one-variable maximum principle in `w₁` and then in `w₂`. -/
theorem exists_mem_lieSphere_norm_le_lieBidiscPoint {F : (Fin m → ℂ) → E} {ρ : ℝ} (hρ : 1 < ρ)
    (hF : DifferentiableOn ℂ F {z | lieNorm z < ρ}) {u v : EuclideanSpace ℝ (Fin m)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) {c : ℂ} (hc : ‖c‖ = 1) {w₁ w₂ : ℂ}
    (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) :
    ∃ w ∈ lieSphere m, ‖F (c • lieBidiscPoint u v w₁ w₂)‖ ≤ ‖F w‖ := by
  have hmem : ∀ a b : ℂ, ‖a‖ < ρ → ‖b‖ < ρ → c • lieBidiscPoint u v a b ∈ {z | lieNorm z < ρ} :=
    fun a b ha hb => by
      simp only [mem_ofPred_eq]
      rw [lieNorm_smul, hc, one_mul, lieNorm_lieBidiscPoint hu hv huv]
      exact max_lt ha hb
  have hd₁ : DifferentiableOn ℂ (fun a => F (c • lieBidiscPoint u v a w₂)) (ball 0 ρ) := by
    refine hF.comp ((differentiable_lieBidiscPoint_left u v w₂).const_smul c).differentiableOn
      fun a ha => hmem a w₂ (by simpa using ha) (by linarith)
  obtain ⟨a, ha, hle₁⟩ := exists_norm_eq_one_norm_le hρ hd₁ h₁
  have hd₂ : DifferentiableOn ℂ (fun b => F (c • lieBidiscPoint u v a b)) (ball 0 ρ) := by
    refine hF.comp ((differentiable_lieBidiscPoint_right u v a).const_smul c).differentiableOn
      fun b hb => hmem a b (by linarith) (by simpa using hb)
  obtain ⟨b, hb, hle₂⟩ := exists_norm_eq_one_norm_le hρ hd₂ h₂
  exact ⟨_, smul_mem_lieSphere hc (lieBidiscPoint_mem_lieSphere hu hv huv ha hb),
    hle₁.trans hle₂⟩

/-! ### The Shilov boundary -/

theorem euclideanRealPoint_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    euclideanRealPoint (c • x) = (c : ℂ) • euclideanRealPoint x := by
  funext j; simp

/-- `x = |x| (x/|x|)` as complex points. -/
theorem euclideanRealPoint_eq_norm_smul (x : EuclideanSpace ℝ (Fin m)) :
    euclideanRealPoint x = (‖x‖ : ℂ) • euclideanRealPoint (‖x‖⁻¹ • x) := by
  rw [euclideanRealPoint_smul, smul_smul]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · rw [norm_eq_zero.1 h]; funext j; simp
  · rw [← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]

/-- **The Shilov boundary, for functions holomorphic on a larger Lie ball**: if `F` is holomorphic
on `{L < ρ}`, `ρ > 1`, every value `‖F(z)‖`, `L(z) ≤ 1`, is bounded by `‖F(w)‖` for some `w` on
the Lie sphere.  Write `z = e^{iφ}(a + ib)`, `a ⊥ b`: if `a` or `b` vanishes, `z` lies on the
disc through a real unit vector; otherwise on the bidisc `lieBidiscPoint (a/|a|) (b/|b|)` at
`(|a| − |b|, |a| + |b|)`. -/
theorem exists_mem_lieSphere_norm_le_of_differentiableOn (hm : 0 < m) {F : (Fin m → ℂ) → E}
    {ρ : ℝ} (hρ : 1 < ρ) (hF : DifferentiableOn ℂ F {z | lieNorm z < ρ}) {z : Fin m → ℂ}
    (hz : lieNorm z ≤ 1) : ∃ w ∈ lieSphere m, ‖F z‖ ≤ ‖F w‖ := by
  obtain ⟨φ, a, b, hab, rfl⟩ := exists_lieDecomposition z
  have hL := hz
  rw [lieNorm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, lieNorm_complexPoint hab] at hL
  have hsplit : complexPoint a b = euclideanRealPoint a + I • euclideanRealPoint b := by
    funext j; simp [mul_comm]
  have hreal0 : euclideanRealPoint (0 : EuclideanSpace ℝ (Fin m)) = 0 := by funext j; simp
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst ha hb
      have h0 : Complex.exp (φ * I) • complexPoint (0 : EuclideanSpace ℝ (Fin m)) 0 =
          (0 : ℂ) • euclideanRealPoint (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) := by
        funext j; simp
      rw [h0]
      exact exists_mem_lieSphere_norm_le_smul hρ hF (by simp) (by simp)
    · have h0 : Complex.exp (φ * I) • complexPoint a b =
          (Complex.exp (φ * I) * I * (‖b‖ : ℂ)) • euclideanRealPoint (‖b‖⁻¹ • b) := by
        rw [hsplit, ha, hreal0, zero_add, euclideanRealPoint_eq_norm_smul b, smul_smul, smul_smul,
          mul_assoc]
      rw [h0]
      refine exists_mem_lieSphere_norm_le_smul hρ hF (norm_smul_inv_norm (𝕜 := ℝ) hb) ?_
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg b)]
      rw [ha, norm_zero, zero_add] at hL
      linarith
  · by_cases hb : b = 0
    · have h0 : Complex.exp (φ * I) • complexPoint a b =
          (Complex.exp (φ * I) * (‖a‖ : ℂ)) • euclideanRealPoint (‖a‖⁻¹ • a) := by
        rw [hsplit, hb, hreal0, smul_zero, add_zero, euclideanRealPoint_eq_norm_smul a, smul_smul]
      rw [h0]
      refine exists_mem_lieSphere_norm_le_smul hρ hF (norm_smul_inv_norm (𝕜 := ℝ) ha) ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg a), one_mul]
      rw [hb, norm_zero, add_zero] at hL
      exact hL
    · have hu := norm_smul_inv_norm (𝕜 := ℝ) ha
      have hv := norm_smul_inv_norm (𝕜 := ℝ) hb
      have huv : inner ℝ (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, hab, mul_zero, mul_zero]
      have h0 : complexPoint a b =
          lieBidiscPoint (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) ((‖a‖ - ‖b‖ : ℝ) : ℂ) ((‖a‖ + ‖b‖ : ℝ) : ℂ) := by
        have hna : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
        have hnb : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
        funext j
        simp only [complexPoint_apply, lieBidiscPoint, Pi.add_apply, Pi.smul_apply,
          euclideanRealPoint_apply, smul_eq_mul, PiLp.smul_apply]
        push_cast
        field_simp
        ring_nf
        rw [I_sq]
        ring
      rw [h0]
      refine exists_mem_lieSphere_norm_le_lieBidiscPoint hρ hF hu hv huv
        (Complex.norm_exp_ofReal_mul_I φ) ?_ ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [norm_nonneg a, norm_nonneg b]
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact hL

/-- **The Lie sphere is the Shilov boundary of the Lie ball** [BDSVA, §2, p. 2]: a function
holomorphic in the Lie ball and continuous up to its boundary is bounded at every point of the
closed Lie ball by its modulus at some point of the Lie sphere.  Apply
`exists_mem_lieSphere_norm_le_of_differentiableOn` to `f(rz)`, `r < 1`, and let `r → 1` along a
sequence, the Lie sphere being compact. -/
theorem exists_mem_lieSphere_norm_le (hm : 0 < m) {f : (Fin m → ℂ) → E}
    (hf : DifferentiableOn ℂ f (lieBall m)) (hfc : ContinuousOn f (closure (lieBall m)))
    {z : Fin m → ℂ} (hz : z ∈ closure (lieBall m)) : ∃ w ∈ lieSphere m, ‖f z‖ ≤ ‖f w‖ := by
  have hz' := hz
  rw [closure_lieBall] at hz'
  set r : ℕ → ℝ := fun k => 1 - 1 / (2 * ((k : ℝ) + 1))
  have hr0 : ∀ k, 0 < r k := fun k => by
    have : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
      gcongr; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [r]; linarith
  have hr1 : ∀ k, r k < 1 := fun k => by
    have : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    simp only [r]; linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ))
    rw [mul_zero] at h
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h'
    refine h'.congr fun k => ?_
    simp only [r]
    field_simp
  have hmem : ∀ k, ∀ y : Fin m → ℂ, lieNorm y ≤ 1 → ((r k : ℝ) : ℂ) • y ∈ lieBall m :=
    fun k y hy => by
      rw [mem_lieBall, lieNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le]
      calc r k * lieNorm y ≤ r k * 1 := mul_le_mul_of_nonneg_left hy (hr0 k).le
        _ < 1 := by rw [mul_one]; exact hr1 k
  have hw : ∀ k, ∃ w ∈ lieSphere m, ‖f (((r k : ℝ) : ℂ) • z)‖ ≤ ‖f (((r k : ℝ) : ℂ) • w)‖ :=
    fun k => by
      have hρ : 1 < (r k)⁻¹ := by rw [lt_inv_comm₀ one_pos (hr0 k), inv_one]; exact hr1 k
      refine exists_mem_lieSphere_norm_le_of_differentiableOn hm
        (F := fun y => f (((r k : ℝ) : ℂ) • y)) hρ ?_ hz'
      refine hf.comp (by fun_prop : Differentiable ℂ fun y : Fin m → ℂ => ((r k : ℝ) : ℂ) • y
        ).differentiableOn fun y hy => ?_
      simp only [mem_ofPred_eq] at hy
      rw [mem_lieBall, lieNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le]
      calc r k * lieNorm y < r k * (r k)⁻¹ := mul_lt_mul_of_pos_left hy (hr0 k)
        _ = 1 := mul_inv_cancel₀ (hr0 k).ne'
  choose w hwS hwle using hw
  obtain ⟨w₀, hw₀, φ, hφ, hlim⟩ := isCompact_lieSphere.tendsto_subseq hwS
  have hrφ : Tendsto (fun k => ((r (φ k) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto 1).comp (hrt.comp hφ.tendsto_atTop)
    rw [Complex.ofReal_one] at this
    exact this
  have hlim₁ : Tendsto (fun k => f (((r (φ k) : ℝ) : ℂ) • z)) atTop (𝓝 (f z)) :=
    (hfc z hz).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨by simpa using hrφ.smul_const z,
        Eventually.of_forall fun k => subset_closure (hmem (φ k) z hz')⟩)
  have hlim₂ : Tendsto (fun k => f (((r (φ k) : ℝ) : ℂ) • w (φ k))) atTop (𝓝 (f w₀)) :=
    (hfc w₀ (lieSphere_subset_closure_lieBall hw₀)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨by simpa using hrφ.smul hlim,
        Eventually.of_forall fun k => subset_closure (hmem (φ k) (w (φ k))
          (lieNorm_eq_one_of_mem_lieSphere (hwS _)).le)⟩)
  exact ⟨w₀, hw₀, le_of_tendsto_of_tendsto' hlim₁.norm hlim₂.norm fun k => hwle (φ k)⟩

/-- **The maximum of the modulus over the closed Lie ball is attained on the Lie sphere.** -/
theorem exists_mem_lieSphere_isMaxOn (hm : 0 < m) {f : (Fin m → ℂ) → E}
    (hf : DifferentiableOn ℂ f (lieBall m)) (hfc : ContinuousOn f (closure (lieBall m))) :
    ∃ w ∈ lieSphere m, IsMaxOn (fun z => ‖f z‖) (closure (lieBall m)) w := by
  obtain ⟨w, hw, hmax⟩ := isCompact_lieSphere.exists_isMaxOn (lieSphere_nonempty hm)
    (hfc.mono lieSphere_subset_closure_lieBall).norm
  refine ⟨w, hw, fun z hz => ?_⟩
  obtain ⟨w', hw', hle⟩ := exists_mem_lieSphere_norm_le hm hf hfc hz
  exact hle.trans (hmax hw')

/-! ### Homogeneous polynomials on the Lie ball -/

/-- **A homogeneous polynomial bounded on the real unit ball is bounded by the Lie norm**: if
`R` is homogeneous of degree `k` with `|R(x)| ≤ M` for real `|x| ≤ 1`, then
`|R(z)| ≤ M L(z)ᵏ` on `ℂ^m`.  For `z ≠ 0`, `R(z) = L(z)ᵏ R(z/L(z))`, and `|R(z/L(z))|` is at most
`|R(e^{iθ}ω)| = |R(ω)| ≤ M` for some `e^{iθ}ω` on the Lie sphere (the Shilov boundary). -/
theorem norm_eval_le_mul_lieNorm_pow {R : MvPolynomial (Fin m) ℂ} {k : ℕ}
    (hR : R.IsHomogeneous k) {M : ℝ}
    (hM : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 →
      ‖MvPolynomial.eval (euclideanRealPoint x) R‖ ≤ M)
    (z : Fin m → ℂ) : ‖MvPolynomial.eval z R‖ ≤ M * lieNorm z ^ k := by
  have hreal0 : euclideanRealPoint (0 : EuclideanSpace ℝ (Fin m)) = 0 := by funext j; simp
  by_cases hz : z = 0
  · subst hz
    rw [lieNorm_zero]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, pow_zero, mul_one, ← hreal0]; exact hM 0 (by simp)
    · have h := eval_smul_of_isHomogeneous hR 0 0
      rw [smul_zero, zero_pow hk.ne', zero_mul] at h
      rw [h, norm_zero, zero_pow hk.ne', mul_zero]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd (Subsingleton.elim z 0) hz
    · exact h
  have hL : 0 < lieNorm z := (lieNorm_nonneg z).lt_of_ne' (by rwa [Ne, lieNorm_eq_zero_iff])
  set z' : Fin m → ℂ := ((lieNorm z : ℂ)⁻¹) • z
  have hz' : lieNorm z' = 1 := by
    rw [lieNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le,
      inv_mul_cancel₀ hL.ne']
  obtain ⟨w, ⟨θ, ω, hω, rfl⟩, hle⟩ := exists_mem_lieSphere_norm_le_of_differentiableOn hm
    (F := fun y => MvPolynomial.eval y R) (ρ := 2) one_lt_two
    (differentiable_eval_mvPolynomial R).differentiableOn hz'.le
  have hzz : z = (lieNorm z : ℂ) • z' := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_smul]
  have hval : MvPolynomial.eval z R = (lieNorm z : ℂ) ^ k * MvPolynomial.eval z' R := by
    conv_lhs => rw [hzz]
    exact eval_smul_of_isHomogeneous hR _ _
  rw [hval, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hL.le, mul_comm M]
  refine mul_le_mul_of_nonneg_left (hle.trans ?_) (pow_nonneg hL.le k)
  rw [lieSpherePoint, eval_smul_of_isHomogeneous hR, norm_mul, norm_pow,
    Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  exact hM ω hω.le

/-! ### Siciak's theorem -/

/-- A series `∑ₖ Rₖ` of complex polynomials on `ℂ^m` **converges normally in the open real unit
ball**: for every `r < 1` the sups `sup_{|x| ≤ r} |Rₖ(x)|` over real points have a summable
majorant. -/
def NormallyConvergentOnRealBall (R : ℕ → MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ r < 1, ∃ M : ℕ → ℝ, Summable M ∧
    ∀ k, ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ r →
      ‖MvPolynomial.eval (euclideanRealPoint x) (R k)‖ ≤ M k

/-- The complexified series `∑ₖ Rₖ(z)` **converges normally in `U ⊆ ℂ^m`**: on every compact
`K ⊆ U` the sups `sup_K |Rₖ|` have a summable majorant. -/
def NormallyConvergentOn (R : ℕ → MvPolynomial (Fin m) ℂ) (U : Set (Fin m → ℂ)) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ M : ℕ → ℝ, Summable M ∧
    ∀ k, ∀ z ∈ K, ‖MvPolynomial.eval z (R k)‖ ≤ M k

/-- **Siciak's theorem (i)** [BDSVA, §2, p. 2]: if a series `∑ₖ Rₖ` of homogeneous polynomials,
`deg Rₖ = k`, converges normally in the open real unit ball, its complexification converges
normally in the Lie ball.  On a compact `K ⊆ LB`, `L ≤ ρ < r < 1`; with `M_k` the sup of `|Rₖ|`
on the real ball of radius `r`, `|Rₖ| ≤ M_k / rᵏ` on the real unit ball, so
`|Rₖ(z)| ≤ M_k (L(z)/r)ᵏ ≤ M_k` on `K` (`norm_eval_le_mul_lieNorm_pow`). -/
theorem normallyConvergentOn_lieBall {R : ℕ → MvPolynomial (Fin m) ℂ}
    (hR : ∀ k, (R k).IsHomogeneous k) (h : NormallyConvergentOnRealBall R) :
    NormallyConvergentOn R (lieBall m) := by
  intro K hK hKc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, summable_zero, fun _ _ hz => absurd hz (Set.notMem_empty _)⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn hne continuous_lieNorm.continuousOn
  have hρ : lieNorm z₀ < 1 := hK hz₀
  set r := (lieNorm z₀ + 1) / 2
  have hr0 : 0 < r := by have := lieNorm_nonneg z₀; simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  obtain ⟨M, hMs, hM⟩ := h r hr1
  refine ⟨M, hMs, fun k z hz => ?_⟩
  have hM0 : 0 ≤ M k := (norm_nonneg _).trans (hM k 0 (by rw [norm_zero]; exact hr0.le))
  have hunit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 →
      ‖MvPolynomial.eval (euclideanRealPoint x) (R k)‖ ≤ M k / r ^ k := fun x hx => by
    have hrx := hM k (r • x) (by rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith)
    rw [euclideanRealPoint_smul, eval_smul_of_isHomogeneous (hR k), norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr0.le] at hrx
    rw [le_div_iff₀ (pow_pos hr0 k), mul_comm]
    exact hrx
  refine (norm_eval_le_mul_lieNorm_pow (hR k) hunit z).trans ?_
  have hLz : lieNorm z ≤ r := by
    have := hmax hz; simp only [mem_ofPred_eq] at this; simp only [r]; linarith
  calc M k / r ^ k * lieNorm z ^ k ≤ M k / r ^ k * r ^ k := by
        gcongr
        exact lieNorm_nonneg z
    _ = M k := div_mul_cancel₀ _ (pow_pos hr0 k).ne'

/-- The linear form `z ↦ ⟨w, z⟩ = ∑ⱼ wⱼ zⱼ` as a polynomial. -/
def lieBilinPoly (w : Fin m → ℂ) : MvPolynomial (Fin m) ℂ :=
  ∑ j, MvPolynomial.C (w j) * MvPolynomial.X j

theorem eval_lieBilinPoly (w z : Fin m → ℂ) :
    MvPolynomial.eval z (lieBilinPoly w) = lieBilin w z := by
  simp [lieBilinPoly, lieBilin]

theorem isHomogeneous_lieBilinPoly_pow (w : Fin m → ℂ) (k : ℕ) :
    ((lieBilinPoly w) ^ k).IsHomogeneous k := by
  have h1 : (lieBilinPoly w).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (MvPolynomial.isHomogeneous_C_mul_X (w j) j)
  simpa using h1.pow k

/-- **Siciak's theorem (ii)** [BDSVA, §2, p. 2]: **the Lie ball is the largest domain of normal
convergence**: a set `U ⊆ ℂ^m` on which the complexification of every series of homogeneous
polynomials normally convergent in the open real unit ball converges normally lies in the Lie
ball.  For `z ∉ LB` take a Lie-dual `w` with `⟨w, z⟩ = L(z) ≥ 1`
(`exists_isLieDual_lieBilin_eq`); the series `∑ₖ ⟨w, x⟩ᵏ` converges normally in the real
ball (`|⟨w, x⟩| ≤ |x|`) but not at `z`. -/
theorem subset_lieBall_of_normallyConvergentOn {U : Set (Fin m → ℂ)}
    (hU : ∀ R : ℕ → MvPolynomial (Fin m) ℂ, (∀ k, (R k).IsHomogeneous k) →
      NormallyConvergentOnRealBall R → NormallyConvergentOn R U) :
    U ⊆ lieBall m := by
  intro z hz
  by_contra hzL
  rw [mem_lieBall, not_lt] at hzL
  obtain ⟨w, hw, hwz⟩ := exists_isLieDual_lieBilin_eq z
  have hreal : NormallyConvergentOnRealBall fun k => (lieBilinPoly w) ^ k := by
    intro r _
    have hr : ∀ r < (1 : ℝ), 0 ≤ max r 0 ∧ max r 0 < 1 := fun r hr =>
      ⟨le_max_right _ _, max_lt hr one_pos⟩
    obtain ⟨h0, h1⟩ := hr r (by assumption)
    refine ⟨fun k => max r 0 ^ k, summable_geometric_of_lt_one h0 h1, fun k x hx => ?_⟩
    rw [map_pow, eval_lieBilinPoly, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hw x).trans (hx.trans (le_max_left _ _))) k
  obtain ⟨M, hMs, hM⟩ := hU _ (isHomogeneous_lieBilinPoly_pow w) hreal {z}
    (Set.singleton_subset_iff.2 hz) isCompact_singleton
  have hge : ∀ k, 1 ≤ M k := fun k => by
    have h := hM k z (Set.mem_singleton z)
    rw [map_pow, eval_lieBilinPoly, hwz, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (lieNorm_nonneg z)] at h
    exact (one_le_pow₀ hzL).trans h
  obtain ⟨k, hk⟩ := (hMs.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
  exact absurd (hge k) (not_le.2 hk)

/-- **A complex polynomial is determined by its values at real points**: if `G` and `H` agree
on `ℝ^m ⊆ ℂ^m` they are equal (the combinatorial Nullstellensatz on the grid `{0, …, d}^m`). -/
theorem eq_of_forall_eval_euclideanRealPoint_eq {G H : MvPolynomial (Fin m) ℂ}
    (h : ∀ x : EuclideanSpace ℝ (Fin m),
      MvPolynomial.eval (euclideanRealPoint x) G = MvPolynomial.eval (euclideanRealPoint x) H) :
    G = H := by
  rw [← sub_eq_zero]
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (G - H)
    (fun _ => (Finset.range ((G - H).totalDegree + 1)).image fun k : ℕ => (k : ℂ))
    (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree (G - H) i)
  · choose k _ hk using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = euclideanRealPoint (WithLp.toLp 2 fun i => (k i : ℝ)) := by
      funext i; simp [← hk i]
    rw [hx', map_sub, h, sub_self]

end ClassicalAnalysis

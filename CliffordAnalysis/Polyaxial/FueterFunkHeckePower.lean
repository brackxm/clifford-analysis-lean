/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.FueterFunkHecke
public import ClassicalAnalysis.Gegenbauer.WeightedIntegral

/-!
# The Fueter–Funk–Hecke mapping on the powers of `z`

The closing discussion of [PS15, pp. 10–11]: the action of `Ft_{p,q}` on `h(z) = zⁿ`.

* `holPlaneRe_pow_two_mul`, `holPlaneIm_pow_two_mul` — `u(rt, ρ)`, `v(rt, ρ)` for `h = z^{2n}`;
* `holPlane_pow_two_mul_mul_gegenbauer_neg`, `funkHecke_pow_two_mul_of_odd` — the parity in `t`,
  and `A = B = 0` for `k` odd;
* `integral_pow_mul_gegenbauer_eq_zero`, `funkHecke_pow_two_mul_eq_sum` — orthogonality and the
  sums `A = ∑ a_μ r^{2μ−k} ρ^{2n−2μ}`, `B = ∑ b_μ r^{2μ−k+1} ρ^{2n−2μ−1}`;
* `funkHecke_pow_eq_sum` — `A − ων B` is a homogeneous polynomial in `x`, `y` with real
  coefficients;
* `fueterFunkHecke_pow_eqOn` — `Ft[zⁿ, Pₖ, Pℓ] = H(x, y) Pₖ(x) Pℓ(y)`, `H` homogeneous of degree
  `n − (k + 2ℓ + q − 1)`, zero unless `k − n` is even and `n ≥ k + 2ℓ + q − 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex MeasureTheory Polynomial
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {p q : ℕ}

/-! ## The moments `∫ tⁱ C_j(t) (1 − t²)^{(p−3)/2} dt` -/

/-- The moment `∫_{−1}^{1} tⁱ C_j(t) (1 − t²)^{(p−3)/2} dt`, `C_j = C_j^{(p−2)/2}`. -/
private def gegMoment (p i j : ℕ) : ℝ :=
  gegenbauerIntegral (((p : ℝ) - 2) / 2) (X ^ i * gegenbauerPolynomial (((p : ℝ) - 2) / 2) j)

private theorem moment_integrand_eq (p i j : ℕ) :
    (fun t : ℝ => t ^ i * (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t *
      (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2)) = fun t => (1 - t ^ 2) ^ (((p : ℝ) - 2) / 2 - 1 / 2) *
        (X ^ i * gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t := by
  funext t
  rw [show ((p : ℝ) - 2) / 2 - 1 / 2 = ((p : ℝ) - 3) / 2 by ring, eval_mul, eval_pow, eval_X]
  ring

private theorem gegMoment_eq (p i j : ℕ) :
    gegMoment p i j = ∫ t in (-1 : ℝ)..1, t ^ i *
      (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t * (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) := by
  rw [moment_integrand_eq]; rfl

private theorem half_lt (hp : 1 < p) : -1 / 2 < ((p : ℝ) - 2) / 2 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

private theorem gegMoment_of_lt (hp : 1 < p) {i j : ℕ} (h : i < j) : gegMoment p i j = 0 :=
  gegenbauerIntegral_mul_gegenbauerPolynomial_eq_zero (half_lt hp) (by simpa using h)

/-- The integral over `[−1, 1]` of an odd function vanishes. -/
private theorem integral_eq_zero_of_odd {g : ℝ → ℝ} (h : ∀ t, g (-t) = -g t) :
    ∫ t in (-1 : ℝ)..1, g t = 0 := by
  have e := intervalIntegral.integral_comp_neg (a := -1) (b := 1) g
  simp only [neg_neg, h, intervalIntegral.integral_neg] at e
  linarith

private theorem gegMoment_of_odd {i j : ℕ} (h : Odd (i + j)) : gegMoment p i j = 0 := by
  rw [gegMoment_eq]
  refine integral_eq_zero_of_odd fun t => ?_
  rw [gegenbauerPolynomial_eval_neg, neg_pow, neg_sq]
  have : (-1 : ℝ) ^ i * (-1) ^ j = -1 := by rw [← pow_add, h.neg_one_pow]
  linear_combination (t ^ i * (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t *
    (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2)) * this

private theorem intervalIntegrable_moment (hp : 1 < p) (i j : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ i * (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t *
      (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2)) volume (-1) 1 := by
  rw [moment_integrand_eq]
  exact intervalIntegrable_gegenbauerIntegrand (half_lt hp) _

/-- The transforms (7), (8) of a sum of monomials. -/
private theorem integral_sum_mul (hp : 1 < p) {ι : Type*} (S : Finset ι) (α : ι → ℝ)
    (e f : ι → ℕ) (r ρ : ℝ) (j : ℕ) :
    ∫ t in (-1 : ℝ)..1, (∑ i ∈ S, α i * (r * t) ^ e i * ρ ^ f i) *
        (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t * (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) =
      ∑ i ∈ S, α i * r ^ e i * ρ ^ f i * gegMoment p (e i) j := by
  simp_rw [gegMoment_eq, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (intervalIntegrable_moment hp (e i) j).const_mul _]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem funkHecke_sum (hp : 1 < p) {ι : Type*} (S : Finset ι) (α : ι → ℝ)
    (e f : ι → ℕ) {j k : ℕ} (hkj : k ≤ j) {r ρ : ℝ} (hr : r ≠ 0 ∨ k = 0) :
    ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval 1)⁻¹ * (r ^ k)⁻¹ *
      ∫ t in (-1 : ℝ)..1, (∑ i ∈ S, α i * (r * t) ^ e i * ρ ^ f i) *
        (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t * (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) =
      ∑ i ∈ S, (((gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval 1)⁻¹ * α i *
        gegMoment p (e i) j) * r ^ (e i - k) * ρ ^ f i := by
  rw [integral_sum_mul hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_ge (e i) k with h | h
  · rw [gegMoment_of_lt hp (lt_of_lt_of_le h hkj)]
    ring
  · have : (r ^ k)⁻¹ * r ^ e i = r ^ (e i - k) := by
      rcases hr with hr | hr
      · rw [pow_sub₀ r hr h]; ring
      · subst hr; simp
    rw [← this]
    ring

/-! ## The powers `zⁿ` -/

/-- A homogeneous polynomial `∑_{i ≤ m} αᵢ sᵢ₀ s₁^{m−i}` in the plane. -/
private def biPoly (m : ℕ) (α : ℕ → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), α i * s 0 ^ i * s 1 ^ (m - i)

/-- The coefficients of `Re zⁿ`. -/
private def reCoeff (n i : ℕ) : ℝ := (n.choose i : ℝ) * (I ^ (n - i)).re

/-- The coefficients of `Im zⁿ`. -/
private def imCoeff (n i : ℕ) : ℝ := (n.choose i : ℝ) * (I ^ (n - i)).im

private theorem pow_planeToC (n : ℕ) (s : Fin 2 → ℝ) :
    planeToC s ^ n = ∑ i ∈ Finset.range (n + 1),
      ((n.choose i * s 0 ^ i * s 1 ^ (n - i) : ℝ) : ℂ) * I ^ (n - i) := by
  rw [planeToC, add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem holPlaneRe_pow (n : ℕ) : holPlaneRe (· ^ n) = biPoly n (reCoeff n) := by
  funext s
  simp only [holPlaneRe, biPoly, reCoeff, pow_planeToC, Complex.re_sum, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem holPlaneIm_pow (n : ℕ) : holPlaneIm (· ^ n) = biPoly n (imCoeff n) := by
  funext s
  simp only [holPlaneIm, biPoly, imCoeff, pow_planeToC, Complex.im_sum, Complex.im_ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem I_pow_two_mul' (j : ℕ) : I ^ (2 * j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
  rw [pow_mul, I_sq]; push_cast; rfl

private theorem I_pow_two_mul_add_one' (j : ℕ) :
    I ^ (2 * j + 1) = (((-1 : ℝ) ^ j : ℝ) : ℂ) * I := by
  rw [pow_succ, I_pow_two_mul']

private theorem re_I_pow_two_mul (j : ℕ) : (I ^ (2 * j)).re = (-1) ^ j := by
  rw [I_pow_two_mul', ofReal_re]

private theorem im_I_pow_two_mul (j : ℕ) : (I ^ (2 * j)).im = 0 := by
  rw [I_pow_two_mul', ofReal_im]

private theorem re_I_pow_two_mul_add_one (j : ℕ) : (I ^ (2 * j + 1)).re = 0 := by
  rw [I_pow_two_mul_add_one', re_ofReal_mul, I_re, mul_zero]

private theorem im_I_pow_two_mul_add_one (j : ℕ) : (I ^ (2 * j + 1)).im = (-1) ^ j := by
  rw [I_pow_two_mul_add_one', im_ofReal_mul, I_im, mul_one]

private theorem even_of_reCoeff_ne_zero {n i : ℕ} (h : reCoeff n i ≠ 0) : Even (n - i) := by
  by_contra h'
  obtain ⟨l, hl⟩ := Nat.not_even_iff_odd.1 h'
  exact h (by rw [reCoeff, hl, re_I_pow_two_mul_add_one, mul_zero])

private theorem odd_of_imCoeff_ne_zero {n i : ℕ} (h : imCoeff n i ≠ 0) : Odd (n - i) := by
  by_contra h'
  obtain ⟨l, hl⟩ := Nat.not_odd_iff_even.1 h'
  exact h (by rw [imCoeff, hl, ← two_mul, im_I_pow_two_mul, mul_zero])

/-- **[PS15, p. 10]**: for `h(z) = z^{2n}`,
`u(rt, ρ) = ∑_{μ=0}^{n} (−1)^{n−μ} (2n choose 2μ) (rt)^{2μ} ρ^{2n−2μ}`. -/
theorem holPlaneRe_pow_two_mul (n : ℕ) (r t ρ : ℝ) :
    holPlaneRe (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) =
      ∑ μ ∈ Finset.range (n + 1), (-1) ^ (n - μ) * ((2 * n).choose (2 * μ) : ℝ) *
        (r * t) ^ (2 * μ) * ρ ^ (2 * n - 2 * μ) := by
  rw [holPlaneRe_pow, biPoly, sum_range_succ_eq_sum_two_mul, show 2 * n / 2 + 1 = n + 1 by omega]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Finset.mem_range] at hμ
  have h0 : reCoeff (2 * n) (2 * μ) = (-1) ^ (n - μ) * ((2 * n).choose (2 * μ) : ℝ) := by
    rw [reCoeff, show 2 * n - 2 * μ = 2 * (n - μ) by omega, re_I_pow_two_mul]; ring
  simp only [radialPlanePoint, Matrix.cons_val_zero, Matrix.cons_val_one, h0]
  split_ifs with h
  · rw [reCoeff, show 2 * n - (2 * μ + 1) = 2 * (n - μ - 1) + 1 by omega,
      re_I_pow_two_mul_add_one]
    ring
  · ring

/-- **[PS15, p. 10]**: for `h(z) = z^{2n}`,
`v(rt, ρ) = ∑_{μ=0}^{n−1} (−1)^{n−μ−1} (2n choose 2μ+1) (rt)^{2μ+1} ρ^{2n−2μ−1}`. -/
theorem holPlaneIm_pow_two_mul (n : ℕ) (r t ρ : ℝ) :
    holPlaneIm (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) =
      ∑ μ ∈ Finset.range n, (-1) ^ (n - μ - 1) * ((2 * n).choose (2 * μ + 1) : ℝ) *
        (r * t) ^ (2 * μ + 1) * ρ ^ (2 * n - 2 * μ - 1) := by
  rw [holPlaneIm_pow, biPoly, sum_range_succ_eq_sum_two_mul, show 2 * n / 2 + 1 = n + 1 by omega,
    Finset.sum_range_succ, ite_eq_right (by omega)]
  have h0 : ∀ μ, imCoeff (2 * n) (2 * μ) = 0 := fun μ => by
    rcases le_or_gt μ n with h | h
    · rw [imCoeff, show 2 * n - 2 * μ = 2 * (n - μ) by omega, im_I_pow_two_mul, mul_zero]
    · rw [imCoeff, Nat.choose_eq_zero_of_lt (by omega)]; simp
  simp only [h0, zero_mul, zero_add, add_zero]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Finset.mem_range] at hμ
  simp only [radialPlanePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ite_eq_left (by omega), imCoeff, show 2 * n - (2 * μ + 1) = 2 * (n - μ - 1) + 1 by omega,
    im_I_pow_two_mul_add_one, show 2 * (n - μ - 1) + 1 = 2 * n - 2 * μ - 1 by omega]
  ring

/-- **[PS15, p. 10]**: `u(rt, ρ) Cₖ(t)` and `v(rt, ρ) C_{k+1}(t)` are even in `t` for `k` even and
odd for `k` odd, for `h(z) = z^{2n}` and any Gegenbauer parameter. -/
theorem holPlane_pow_two_mul_mul_gegenbauer_neg (n k : ℕ) (lam r ρ t : ℝ) :
    holPlaneRe (· ^ (2 * n)) (radialPlanePoint (r * -t) ρ) *
        (gegenbauerPolynomial lam k).eval (-t) =
      (-1) ^ k * (holPlaneRe (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) *
        (gegenbauerPolynomial lam k).eval t) ∧
    holPlaneIm (· ^ (2 * n)) (radialPlanePoint (r * -t) ρ) *
        (gegenbauerPolynomial lam (k + 1)).eval (-t) =
      (-1) ^ k * (holPlaneIm (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) *
        (gegenbauerPolynomial lam (k + 1)).eval t) := by
  have hu : holPlaneRe (· ^ (2 * n)) (radialPlanePoint (r * -t) ρ) =
      holPlaneRe (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) := by
    rw [holPlaneRe_pow_two_mul, holPlaneRe_pow_two_mul]
    exact Finset.sum_congr rfl fun μ _ => by rw [mul_neg, (even_two_mul μ).neg_pow]
  have hv : holPlaneIm (· ^ (2 * n)) (radialPlanePoint (r * -t) ρ) =
      -holPlaneIm (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) := by
    rw [holPlaneIm_pow_two_mul, holPlaneIm_pow_two_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [mul_neg, (odd_two_mul_add_one μ).neg_pow]; ring
  refine ⟨?_, ?_⟩
  · rw [hu, gegenbauerPolynomial_eval_neg]; ring
  · rw [hv, gegenbauerPolynomial_eval_neg, pow_succ]; ring

/-- **[PS15, p. 10]**: for `h(z) = z^{2n}` and `k` odd, `A(r, ρ) = B(r, ρ) = 0`. -/
theorem funkHecke_pow_two_mul_of_odd (n : ℕ) {k : ℕ} (hk : Odd k) (r ρ : ℝ) :
    funkHeckeA p k (holPlaneRe (· ^ (2 * n))) r ρ = 0 ∧
      funkHeckeB p k (holPlaneIm (· ^ (2 * n))) r ρ = 0 := by
  have hpar := fun t => holPlane_pow_two_mul_mul_gegenbauer_neg n k (((p : ℝ) - 2) / 2) r ρ t
  refine ⟨?_, ?_⟩
  · rw [funkHeckeA, integral_eq_zero_of_odd fun t => ?_, mul_zero]
    rw [neg_sq, (hpar t).1, hk.neg_one_pow]; ring
  · rw [funkHeckeB, integral_eq_zero_of_odd fun t => ?_, mul_zero]
    rw [neg_sq, (hpar t).2, hk.neg_one_pow]; ring

/-- **[PS15, p. 10]**, the orthogonality step: `∫_{−1}^{1} t^{2μ} Cₖ(t) (1 − t²)^{(p−3)/2} dt =
∫_{−1}^{1} t^{2μ+1} C_{k+1}(t) (1 − t²)^{(p−3)/2} dt = 0` for `0 ≤ μ < k/2`. -/
theorem integral_pow_mul_gegenbauer_eq_zero (hp : 1 < p) {k μ : ℕ} (h : 2 * μ < k) :
    ∫ t in (-1 : ℝ)..1, t ^ (2 * μ) * (gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval t *
        (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) = 0 ∧
      ∫ t in (-1 : ℝ)..1, t ^ (2 * μ + 1) *
        (gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k + 1)).eval t *
          (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) = 0 :=
  ⟨by rw [← gegMoment_eq]; exact gegMoment_of_lt hp h,
    by rw [← gegMoment_eq]; exact gegMoment_of_lt hp (by omega)⟩

/-- **[PS15, p. 10–11]**: for `h(z) = z^{2n}` and `k` even,
`A(r, ρ) = ∑_{μ=k/2}^{n} a_μ r^{2μ−k} ρ^{2n−2μ}` and
`B(r, ρ) = ∑_{μ=k/2}^{n−1} b_μ r^{2μ−k+1} ρ^{2n−2μ−1}` for real constants `a_μ`, `b_μ`. -/
theorem funkHecke_pow_two_mul_eq_sum (hp : 1 < p) (n : ℕ) {k : ℕ} (hk : Even k) :
    ∃ a b : ℕ → ℝ, ∀ r ρ : ℝ, r ≠ 0 →
      funkHeckeA p k (holPlaneRe (· ^ (2 * n))) r ρ =
          ∑ μ ∈ Finset.Ico (k / 2) (n + 1), a μ * r ^ (2 * μ - k) * ρ ^ (2 * n - 2 * μ) ∧
        funkHeckeB p k (holPlaneIm (· ^ (2 * n))) r ρ =
          ∑ μ ∈ Finset.Ico (k / 2) n, b μ * r ^ (2 * μ - k + 1) * ρ ^ (2 * n - 2 * μ - 1) := by
  obtain ⟨k', rfl⟩ := hk
  refine ⟨fun μ => ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k' + k')).eval 1)⁻¹ *
      ((-1) ^ (n - μ) * ((2 * n).choose (2 * μ) : ℝ)) * gegMoment p (2 * μ) (k' + k'),
    fun μ => ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k' + k' + 1)).eval 1)⁻¹ *
      ((-1) ^ (n - μ - 1) * ((2 * n).choose (2 * μ + 1) : ℝ)) *
        gegMoment p (2 * μ + 1) (k' + k' + 1), fun r ρ hr => ⟨?_, ?_⟩⟩
  · rw [funkHeckeA]
    simp_rw [holPlaneRe_pow_two_mul]
    rw [funkHecke_sum hp _ (fun μ => (-1) ^ (n - μ) * ((2 * n).choose (2 * μ) : ℝ))
      (fun μ => 2 * μ) (fun μ => 2 * n - 2 * μ) le_rfl (Or.inl hr)]
    refine (Finset.sum_subset (fun μ hμ => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hμ ⊢; omega) fun μ hμ hμ' => ?_).symm
    simp only [Finset.mem_Ico, Finset.mem_range] at hμ hμ'
    rw [gegMoment_of_lt hp (by omega)]
    ring
  · rw [funkHeckeB]
    simp_rw [holPlaneIm_pow_two_mul]
    rw [funkHecke_sum hp _ (fun μ => (-1) ^ (n - μ - 1) * ((2 * n).choose (2 * μ + 1) : ℝ))
      (fun μ => 2 * μ + 1) (fun μ => 2 * n - 2 * μ - 1) (Nat.le_succ _) (Or.inl hr)]
    refine (Finset.sum_subset (fun μ hμ => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hμ ⊢; omega) fun μ hμ hμ' => ?_).symm.trans
      (Finset.sum_congr rfl fun μ hμ => ?_)
    · simp only [Finset.mem_Ico, Finset.mem_range] at hμ hμ'
      rw [gegMoment_of_lt hp (by omega)]
      ring
    · simp only [Finset.mem_Ico] at hμ
      rw [show 2 * μ + 1 - (k' + k') = 2 * μ - (k' + k') + 1 by omega]

/-! ## `D(1)` and `D̄(1)` on homogeneous polynomials -/

private theorem coordDeriv_one_sum_monomial (S : Finset ℕ) (α : ℕ → ℝ) (e f : ℕ → ℕ)
    (t : Fin 2 → ℝ) :
    coordDeriv 1 (fun s : Fin 2 → ℝ => ∑ i ∈ S, α i * s 0 ^ e i * s 1 ^ f i) t =
      ∑ i ∈ S, α i * t 0 ^ e i * ((f i : ℝ) * t 1 ^ (f i - 1)) := by
  have h := HasFDerivAt.fun_sum (u := S) fun i _ =>
    (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) t).pow (e i)).const_mul (α i)).mul
      ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) t).pow (f i))
  rw [coordDeriv, show (fun s : Fin 2 → ℝ => ∑ i ∈ S, α i * s 0 ^ e i * s 1 ^ f i) =
    fun a => ∑ c ∈ S, ((fun y : Fin 2 → ℝ => α c * y 0 ^ e c) *
      fun x : Fin 2 → ℝ => x 1 ^ f c) a from rfl,
    h.fderiv]
  simp

private theorem lemmaTwoCoeff_two_mul_eq_zero {b N : ℕ} (h : b < N) :
    lemmaTwoCoeff ((2 * b : ℕ) : ℝ) N = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (by push_cast; ring)

private theorem lemmaTwoCoeff_succ' (c : ℝ) (N : ℕ) :
    lemmaTwoCoeff c (N + 1) = lemmaTwoCoeff c N * (c - 2 * N) := by
  rw [lemmaTwoCoeff, Finset.prod_range_succ]; rfl

/-- One step of `D(1)` on `L(2b, N) t^{2b−2N}`. -/
private theorem inv_step (b N : ℕ) {t : ℝ} (ht : t ≠ 0) :
    t⁻¹ * (lemmaTwoCoeff ((2 * b : ℕ) : ℝ) N *
        (((2 * b - 2 * N : ℕ) : ℝ) * t ^ (2 * b - 2 * N - 1))) =
      lemmaTwoCoeff ((2 * b : ℕ) : ℝ) (N + 1) * t ^ (2 * b - 2 * (N + 1)) := by
  rw [lemmaTwoCoeff_succ']
  rcases lt_trichotomy b N with h | rfl | h
  · rw [lemmaTwoCoeff_two_mul_eq_zero h]; ring
  · simp
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show 2 * (N + c + 1) - 2 * N - 1 = 2 * c + 1 by omega,
      show 2 * (N + c + 1) - 2 * (N + 1) = 2 * c by omega,
      show 2 * (N + c + 1) - 2 * N = 2 * c + 2 by omega]
    push_cast
    field_simp
    ring

/-- One step of `D̄(1)` on `L(2b, N) t^{2b+1−2N}`. -/
private theorem der_step (b N : ℕ) (t : ℝ) :
    lemmaTwoCoeff ((2 * b : ℕ) : ℝ) N *
        (((2 * b + 1 - 2 * N - 1 : ℕ) : ℝ) * t ^ (2 * b + 1 - 2 * N - 1 - 1)) =
      lemmaTwoCoeff ((2 * b : ℕ) : ℝ) (N + 1) * t ^ (2 * b + 1 - 2 * (N + 1)) := by
  rw [lemmaTwoCoeff_succ']
  rcases lt_trichotomy b N with h | rfl | h
  · rw [lemmaTwoCoeff_two_mul_eq_zero h]; ring
  · simp
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show 2 * (N + c + 1) + 1 - 2 * N - 1 - 1 = 2 * c + 1 by omega,
      show 2 * (N + c + 1) + 1 - 2 * (N + 1) = 2 * c + 1 by omega,
      show 2 * (N + c + 1) + 1 - 2 * N - 1 = 2 * c + 2 by omega]
    push_cast
    ring

/-- `L(2b, N) t^{2b+1−2N} / t = L(2b, N) t^{2b−2N}`. -/
private theorem der_div (b N : ℕ) {t : ℝ} (ht : t ≠ 0) :
    lemmaTwoCoeff ((2 * b : ℕ) : ℝ) N * t ^ (2 * b + 1 - 2 * N) / t =
      lemmaTwoCoeff ((2 * b : ℕ) : ℝ) N * t ^ (2 * b + 1 - 2 * N - 1) := by
  rcases lt_or_ge b N with h | h
  · rw [lemmaTwoCoeff_two_mul_eq_zero h]; ring
  · rw [show 2 * b + 1 - 2 * N = 2 * b + 1 - 2 * N - 1 + 1 by omega, pow_succ]
    field_simp
    simp

/-- `D(1)ᴺ` applied to `∑ αᵢ s₀ⁱ s₁^{n−i}`. -/
private def invPoly (n : ℕ) (α : ℕ → ℝ) (N : ℕ) (s : Fin 2 → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    α i * lemmaTwoCoeff ((n - i : ℕ) : ℝ) N * s 0 ^ i * s 1 ^ (n - i - 2 * N)

/-- `D̄(1)ᴺ` applied to `∑ βᵢ s₀ⁱ s₁^{n−i}`. -/
private def derPoly (n : ℕ) (β : ℕ → ℝ) (N : ℕ) (s : Fin 2 → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    β i * lemmaTwoCoeff ((n - i - 1 : ℕ) : ℝ) N * s 0 ^ i * s 1 ^ (n - i - 2 * N)

private theorem invPoly_zero (n : ℕ) (α : ℕ → ℝ) : invPoly n α 0 = biPoly n α := by
  funext s; simp [invPoly, biPoly, lemmaTwoCoeff]

private theorem derPoly_zero (n : ℕ) (β : ℕ → ℝ) : derPoly n β 0 = biPoly n β := by
  funext s; simp [derPoly, biPoly, lemmaTwoCoeff]

private theorem isOpen_ne_coord : IsOpen {s : Fin 2 → ℝ | s 1 ≠ 0} :=
  isOpen_ne_fun (continuous_apply 1) continuous_const

private theorem invPoly_succ (n : ℕ) {α : ℕ → ℝ} (hα : ∀ i, α i ≠ 0 → Even (n - i)) (N : ℕ)
    {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) :
    invCoordDeriv 1 (invPoly n α N) t = invPoly n α (N + 1) t := by
  have h := coordDeriv_one_sum_monomial (Finset.range (n + 1))
    (fun i => α i * lemmaTwoCoeff ((n - i : ℕ) : ℝ) N) (fun i => i) (fun i => n - i - 2 * N) t
  rw [invCoordDeriv]
  erw [h]
  rw [invPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h0 : α i = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := hα i h0
  rw [← two_mul] at hb
  rw [hb]
  linear_combination (α i * t 0 ^ i) * inv_step b N ht

private theorem derPoly_succ (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ i, β i ≠ 0 → Odd (n - i)) (N : ℕ)
    {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) :
    derivInvCoord 1 (derPoly n β N) t = derPoly n β (N + 1) t := by
  have hdiv : EqOn (fun s => derPoly n β N s / s 1)
      (fun s => ∑ i ∈ Finset.range (n + 1), β i * lemmaTwoCoeff ((n - i - 1 : ℕ) : ℝ) N *
        s 0 ^ i * s 1 ^ (n - i - 2 * N - 1)) {s | s 1 ≠ 0} := fun s hs => by
    simp only [derPoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : β i = 0
    · simp [h0]
    obtain ⟨b, hb⟩ := hβ i h0
    rw [hb, Nat.add_sub_cancel]
    linear_combination (β i * s 0 ^ i) * der_div b N hs
  have h := coordDeriv_one_sum_monomial (Finset.range (n + 1))
    (fun i => β i * lemmaTwoCoeff ((n - i - 1 : ℕ) : ℝ) N) (fun i => i)
      (fun i => n - i - 2 * N - 1) t
  rw [derivInvCoord, coordDeriv_congr isOpen_ne_coord 1 hdiv ht, h, derPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h0 : β i = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := hβ i h0
  rw [hb, Nat.add_sub_cancel]
  linear_combination (β i * t 0 ^ i) * der_step b N (t 1)

private theorem iterate_eqOn {U : Set (Fin 2 → ℝ)}
    {op : ((Fin 2 → ℝ) → ℝ) → ((Fin 2 → ℝ) → ℝ)}
    (hop : ∀ F G, EqOn F G U → EqOn (op F) (op G) U) (G : ℕ → (Fin 2 → ℝ) → ℝ)
    (h : ∀ N, EqOn (op (G N)) (G (N + 1)) U) : ∀ N, EqOn (op^[N] (G 0)) (G N) U
  | 0 => fun _ _ => rfl
  | N + 1 => fun t ht => by
    rw [Function.iterate_succ_apply']
    exact (hop _ _ (iterate_eqOn hop G h N) ht).trans (h N ht)

private theorem invCoordDeriv_iterate_pow (n N : ℕ) :
    EqOn ((invCoordDeriv 1)^[N] (holPlaneRe (· ^ n))) (invPoly n (reCoeff n) N)
      {s | s 1 ≠ 0} := by
  rw [holPlaneRe_pow, ← invPoly_zero]
  refine iterate_eqOn (fun F G hFG t ht => ?_) _ (fun N t ht => invPoly_succ n
    (fun i h => even_of_reCoeff_ne_zero h) N ht) N
  simp only [invCoordDeriv]
  rw [coordDeriv_congr isOpen_ne_coord 1 hFG ht]

private theorem derivInvCoord_iterate_pow (n N : ℕ) :
    EqOn ((derivInvCoord 1)^[N] (holPlaneIm (· ^ n))) (derPoly n (imCoeff n) N)
      {s | s 1 ≠ 0} := by
  rw [holPlaneIm_pow, ← derPoly_zero]
  refine iterate_eqOn (fun F G hFG t ht => ?_) _ (fun N t ht => derPoly_succ n
    (fun i h => odd_of_imCoeff_ne_zero h) N ht) N
  simp only [derivInvCoord]
  exact coordDeriv_congr isOpen_ne_coord 1 (fun s hs => by simp only [hFG hs]) ht

/-! ## The factor `A − ων B` as a polynomial in `x`, `y` -/

/-- `r ω = x`, also at `x = 0`. -/
private theorem sqrt_smul_firstBlockUnit (X : EuclideanPoint (p + q)) :
    Real.sqrt (euclideanNormSq (firstBlockPart q X)) • firstBlockUnit q X =
      firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) := by
  rw [firstBlockUnit, smul_smul]
  rcases eq_or_ne (Real.sqrt (euclideanNormSq (firstBlockPart q X))) 0 with h | h
  · rw [firstBlockHom_eq_zero h, smul_zero]
  · rw [mul_inv_cancel₀ h, one_smul]

/-- `ρ ν = y`, also at `y = 0`. -/
private theorem sqrt_smul_secondBlockUnit (X : EuclideanPoint (p + q)) :
    Real.sqrt (euclideanNormSq (secondBlockPart p X)) • secondBlockUnit p X =
      secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) := by
  rw [secondBlockUnit, smul_smul]
  rcases eq_or_ne (Real.sqrt (euclideanNormSq (secondBlockPart p X))) 0 with h | h
  · rw [Real.sqrt_eq_zero (euclideanNormSq_nonneg _), euclideanNormSq_eq_zero_iff] at h
    rw [h, map_zero, map_zero, smul_zero]
  · rw [mul_inv_cancel₀ h, one_smul]

private theorem firstBlockHom_pow_two_mul (X : EuclideanPoint (p + q)) (j : ℕ) :
    firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ (2 * j) =
      ((-1) ^ j * Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ (2 * j)) • 1 := by
  rw [pow_mul, firstBlockHom_sq, _root_.smul_pow, one_pow, neg_pow, pow_mul]

private theorem secondBlockHom_pow_two_mul (X : EuclideanPoint (p + q)) (j : ℕ) :
    secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^ (2 * j) =
      ((-1) ^ j * Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ (2 * j)) • 1 := by
  rw [pow_mul, secondBlockHom_sq, _root_.smul_pow, one_pow, neg_pow, pow_mul]

/-- `rᵃ ρᵇ = ± xᵃ yᵇ`, `rᵃ ρᵇ ων = ± xᵃ yᵇ` for `a`, `b` both even, both odd. -/
private theorem monomial_smul_sub (X : EuclideanPoint (p + q)) {A B : ℝ} {a b : ℕ}
    (hA : A ≠ 0 → Even a ∧ Even b) (hB : B ≠ 0 → Odd a ∧ Odd b) :
    (A * Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ a *
        Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ b) • (1 : EuclideanCliffordAlgebra _) -
      (B * Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ a *
        Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ b) •
          (firstBlockUnit q X * secondBlockUnit p X) =
      ((-1) ^ ((a + b) / 2) * (A + B)) •
        (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ a *
          secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^ b) := by
  set r := Real.sqrt (euclideanNormSq (firstBlockPart q X))
  set ρ := Real.sqrt (euclideanNormSq (secondBlockPart p X))
  by_cases hA0 : A = 0 <;> by_cases hB0 : B = 0
  · simp [hA0, hB0]
  · obtain ⟨⟨j, rfl⟩, ⟨l, rfl⟩⟩ := hB hB0
    have e : ((-1 : ℝ) ^ (j + l)) ^ 2 = 1 := by
      rw [← pow_mul]; exact Even.neg_one_pow ⟨j + l, by ring⟩
    conv_rhs => rw [pow_succ, pow_succ]
    rw [firstBlockHom_pow_two_mul, secondBlockHom_pow_two_mul, smul_one_mul, smul_one_mul,
      ← sqrt_smul_firstBlockUnit, ← sqrt_smul_secondBlockUnit, smul_smul, smul_smul, smul_mul_smul_comm, smul_smul, hA0,
      show (2 * j + 1 + (2 * l + 1)) / 2 = j + l + 1 by omega]
    simp only [zero_mul, zero_smul, zero_sub, zero_add, ← neg_smul]
    congr 1
    linear_combination (B * r ^ (2 * j + 1) * ρ ^ (2 * l + 1)) * e
  · obtain ⟨⟨j, rfl⟩, ⟨l, rfl⟩⟩ := hA hA0
    have e : ((-1 : ℝ) ^ (j + l)) ^ 2 = 1 := by
      rw [← pow_mul]; exact Even.neg_one_pow ⟨j + l, by ring⟩
    rw [← two_mul, ← two_mul, firstBlockHom_pow_two_mul, secondBlockHom_pow_two_mul,
      smul_mul_smul_comm, one_mul, smul_smul, hB0,
      show (2 * j + 2 * l) / 2 = j + l by omega]
    simp only [zero_mul, zero_smul, sub_zero, add_zero]
    congr 1
    linear_combination (-(A * r ^ (2 * j) * ρ ^ (2 * l))) * e
  · exact absurd (hA hA0).1 (Nat.not_even_iff_odd.2 (hB hB0).1)

/-- `(∑ Aᵢ r^{aᵢ} ρ^{bᵢ}) − ων (∑ Bᵢ r^{aᵢ} ρ^{bᵢ}) = ∑ ± (Aᵢ + Bᵢ) x^{aᵢ} y^{bᵢ}`. -/
private theorem sum_smul_sub_sum_smul (X : EuclideanPoint (p + q)) (S : Finset ℕ)
    {A B : ℕ → ℝ} {a b : ℕ → ℕ} (hA : ∀ i, A i ≠ 0 → Even (a i) ∧ Even (b i))
    (hB : ∀ i, B i ≠ 0 → Odd (a i) ∧ Odd (b i)) :
    (∑ i ∈ S, A i * Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ a i *
        Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ b i) •
          (1 : EuclideanCliffordAlgebra _) +
      (-∑ i ∈ S, B i * Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ a i *
        Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ b i) •
          (firstBlockUnit q X * secondBlockUnit p X) =
      ∑ i ∈ S, ((-1) ^ ((a i + b i) / 2) * (A i + B i)) •
        (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ a i *
          secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^ b i) := by
  rw [neg_smul, Finset.sum_smul, Finset.sum_smul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => monomial_smul_sub X (hA i) (hB i)

/-! ## `Ft[zⁿ, Pₖ, Pℓ]` -/

private theorem funkHeckeA_congr {k : ℕ} {F G : (Fin 2 → ℝ) → ℝ} (h : EqOn F G {s | s 1 ≠ 0})
    (r : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : funkHeckeA p k F r ρ = funkHeckeA p k G r ρ := by
  unfold funkHeckeA
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [h (by simpa using hρ)]

private theorem funkHeckeB_congr {k : ℕ} {F G : (Fin 2 → ℝ) → ℝ} (h : EqOn F G {s | s 1 ≠ 0})
    (r : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : funkHeckeB p k F r ρ = funkHeckeB p k G r ρ := by
  unfold funkHeckeB
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [h (by simpa using hρ)]

/-- The coefficients of `A(r, ρ)` for `h(z) = zⁿ`. -/
private def coeffA (p k n N : ℕ) (C : ℝ) (i : ℕ) : ℝ :=
  ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval 1)⁻¹ *
    (C * (reCoeff n i * lemmaTwoCoeff ((n - i : ℕ) : ℝ) N)) * gegMoment p i k

/-- The coefficients of `B(r, ρ)` for `h(z) = zⁿ`. -/
private def coeffB (p k n N : ℕ) (C : ℝ) (i : ℕ) : ℝ :=
  ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k + 1)).eval 1)⁻¹ *
    (C * (imCoeff n i * lemmaTwoCoeff ((n - i - 1 : ℕ) : ℝ) N)) * gegMoment p i (k + 1)

private theorem funkHeckeA_invPoly (hp : 1 < p) (n k N : ℕ) (C : ℝ) {r : ℝ} (ρ : ℝ)
    (hr : r ≠ 0 ∨ k = 0) :
    funkHeckeA p k (fun s => C * invPoly n (reCoeff n) N s) r ρ =
      ∑ i ∈ Finset.range (n + 1), coeffA p k n N C i * r ^ (i - k) * ρ ^ (n - i - 2 * N) := by
  have h : ∀ t, C * invPoly n (reCoeff n) N (radialPlanePoint (r * t) ρ) =
      ∑ i ∈ Finset.range (n + 1), C * (reCoeff n i * lemmaTwoCoeff ((n - i : ℕ) : ℝ) N) *
        (r * t) ^ i * ρ ^ (n - i - 2 * N) := fun t => by
    rw [invPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [radialPlanePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  unfold funkHeckeA
  simp_rw [h]
  exact funkHecke_sum hp _ _ (fun i => i) (fun i => n - i - 2 * N) le_rfl hr

private theorem funkHeckeB_derPoly (hp : 1 < p) (n k N : ℕ) (C : ℝ) {r : ℝ} (ρ : ℝ)
    (hr : r ≠ 0 ∨ k = 0) :
    funkHeckeB p k (fun s => C * derPoly n (imCoeff n) N s) r ρ =
      ∑ i ∈ Finset.range (n + 1), coeffB p k n N C i * r ^ (i - k) * ρ ^ (n - i - 2 * N) := by
  have h : ∀ t, C * derPoly n (imCoeff n) N (radialPlanePoint (r * t) ρ) =
      ∑ i ∈ Finset.range (n + 1), C * (imCoeff n i * lemmaTwoCoeff ((n - i - 1 : ℕ) : ℝ) N) *
        (r * t) ^ i * ρ ^ (n - i - 2 * N) := fun t => by
    rw [derPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [radialPlanePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  unfold funkHeckeB
  simp_rw [h]
  exact funkHecke_sum hp _ _ (fun i => i) (fun i => n - i - 2 * N) (Nat.le_succ k) hr

private theorem parity_coeffA (hp : 1 < p) {k n N : ℕ} {C : ℝ} {i : ℕ}
    (h : coeffA p k n N C i ≠ 0) :
    Even (i - k) ∧ Even (n - i - 2 * N) ∧ k ≤ i ∧ i + 2 * N ≤ n := by
  simp only [coeffA, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨-, -, hα, hL⟩, hG⟩ := h
  have hi : i ≤ n := not_lt.1 fun h' => hα (by rw [reCoeff, Nat.choose_eq_zero_of_lt h']; simp)
  have hki : k ≤ i := not_lt.1 fun h' => hG (gegMoment_of_lt hp h')
  obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.1 fun h' => hG (gegMoment_of_odd h')
  obtain ⟨b, hb⟩ := even_of_reCoeff_ne_zero hα
  rw [← two_mul] at hb
  rw [hb] at hL
  have hbN : N ≤ b := not_lt.1 fun h' => hL (lemmaTwoCoeff_two_mul_eq_zero h')
  exact ⟨⟨c - k, by omega⟩, ⟨b - N, by omega⟩, hki, by omega⟩

private theorem parity_coeffB (hp : 1 < p) {k n N : ℕ} {C : ℝ} {i : ℕ}
    (h : coeffB p k n N C i ≠ 0) :
    Odd (i - k) ∧ Odd (n - i - 2 * N) ∧ k + 1 ≤ i ∧ i + 2 * N + 1 ≤ n := by
  simp only [coeffB, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨-, -, hβ, hL⟩, hG⟩ := h
  have hi : i ≤ n := not_lt.1 fun h' => hβ (by rw [imCoeff, Nat.choose_eq_zero_of_lt h']; simp)
  have hki : k + 1 ≤ i := not_lt.1 fun h' => hG (gegMoment_of_lt hp h')
  obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.1 fun h' => hG (gegMoment_of_odd h')
  obtain ⟨b, hb⟩ := odd_of_imCoeff_ne_zero hβ
  rw [hb, Nat.add_sub_cancel] at hL
  have hbN : N ≤ b := not_lt.1 fun h' => hL (lemmaTwoCoeff_two_mul_eq_zero h')
  exact ⟨⟨c - k - 1, by omega⟩, ⟨b - N, by omega⟩, hki, by omega⟩

/-- Reindexing `∑ᵢ γᵢ v(i − k, n − i − 2N)` to `∑_{a ≤ d} γ_{a+k} v(a, d − a)`,
`d = n − (k + 2N)`. -/
private theorem sum_reindex {E : Type*} [AddCommGroup E] [Module ℝ E] {n k N : ℕ} {γ : ℕ → ℝ}
    (hγ : ∀ i, γ i ≠ 0 → k ≤ i ∧ i + 2 * N ≤ n) (v : ℕ → ℕ → E) :
    ∑ i ∈ Finset.range (n + 1), γ i • v (i - k) (n - i - 2 * N) =
      ∑ a ∈ Finset.range (n - (k + 2 * N) + 1), γ (a + k) • v a (n - (k + 2 * N) - a) := by
  by_cases hd : k + 2 * N ≤ n
  · rw [← Finset.sum_subset (s₁ := Finset.Ico k (n - 2 * N + 1)) (fun i hi => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega) fun i hi hi' => ?_,
      Finset.sum_Ico_eq_sum_range]
    · refine Finset.sum_congr (by congr 1; omega) fun a _ => ?_
      rw [show k + a - k = a by omega, show n - (k + a) - 2 * N = n - (k + 2 * N) - a by omega,
        add_comm k a]
    · by_contra h
      have := hγ i (left_ne_zero_of_smul h)
      simp only [Finset.mem_Ico] at hi'
      omega
  · rw [Finset.sum_eq_zero fun i _ => ?_, Finset.sum_eq_zero fun a _ => ?_]
    · by_contra h
      have := hγ _ (left_ne_zero_of_smul h)
      omega
    · by_contra h
      have := hγ _ (left_ne_zero_of_smul h)
      omega

/-- The coefficients of `A − ων B` as a polynomial in `x`, `y`. -/
private def powCoeff (p k n N : ℕ) (C : ℝ) (i : ℕ) : ℝ :=
  (-1) ^ ((i - k + (n - i - 2 * N)) / 2) * (coeffA p k n N C i + coeffB p k n N C i)

private theorem powCoeff_ne_zero (hp : 1 < p) {k n N : ℕ} {C : ℝ} {i : ℕ}
    (hi : powCoeff p k n N C i ≠ 0) : k ≤ i ∧ i + 2 * N ≤ n ∧ Even (n - k) := by
  have h : coeffA p k n N C i ≠ 0 ∨ coeffB p k n N C i ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (by simp [powCoeff, h.1, h.2])
  rcases h with h | h
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h1, h2⟩ := parity_coeffA hp h
    exact ⟨h1, h2, ⟨a + b + N, by omega⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h1, h2⟩ := parity_coeffB hp h
    exact ⟨by omega, by omega, ⟨a + b + 1 + N, by omega⟩⟩

/-- `A − ων B = ∑_{a ≤ d} c_a xᵃ y^{d−a}`, `d = n − k − 2N`, for the transforms (7), (8) of
`C D(1)ᴺ Re zⁿ`, `C D̄(1)ᴺ Im zⁿ`, `x ≠ 0` or `k = 0`. -/
private theorem factor_eq_sum (hp : 1 < p) (n k N : ℕ) (C : ℝ) (X : EuclideanPoint (p + q))
    (hr : Real.sqrt (euclideanNormSq (firstBlockPart q X)) ≠ 0 ∨ k = 0) :
    funkHeckeA p k (fun s => C * invPoly n (reCoeff n) N s)
        (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
        (Real.sqrt (euclideanNormSq (secondBlockPart p X))) • (1 : EuclideanCliffordAlgebra _) +
      (-funkHeckeB p k (fun s => C * derPoly n (imCoeff n) N s)
        (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
        (Real.sqrt (euclideanNormSq (secondBlockPart p X)))) •
          (firstBlockUnit q X * secondBlockUnit p X) =
      ∑ a ∈ Finset.range (n - (k + 2 * N) + 1), powCoeff p k n N C (a + k) •
        (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ a *
          secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^
            (n - (k + 2 * N) - a)) := by
  rw [funkHeckeA_invPoly hp _ _ _ _ _ hr, funkHeckeB_derPoly hp _ _ _ _ _ hr]
  have key := sum_smul_sub_sum_smul (p := p) (q := q) X (Finset.range (n + 1))
    (A := coeffA p k n N C) (B := coeffB p k n N C) (a := fun i => i - k)
    (b := fun i => n - i - 2 * N)
    (fun i h => ⟨(parity_coeffA hp h).1, (parity_coeffA hp h).2.1⟩)
    (fun i h => ⟨(parity_coeffB hp h).1, (parity_coeffB hp h).2.1⟩)
  beta_reduce at key
  rw [key]
  exact sum_reindex (γ := powCoeff p k n N C)
    (fun i hi => ⟨(powCoeff_ne_zero hp hi).1, (powCoeff_ne_zero hp hi).2.1⟩)
    (fun a b => firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ a *
      secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^ b)

/-- **[PS15, p. 11]**: for `h(z) = zⁿ` (in particular `z^{2n}`), `A(r, ρ) − ων B(r, ρ)` is a
homogeneous polynomial `∑_{a ≤ n−k} c_a xᵃ y^{n−k−a}` of degree `n − k` with real coefficients in
the Clifford vectors `x`, `y`, zero unless `n − k` is even and `k ≤ n`. -/
theorem funkHecke_pow_eq_sum (hp : 1 < p) (n k : ℕ) :
    ∃ c : ℕ → ℝ, (∀ a, c a ≠ 0 → Even (n - k) ∧ k ≤ n) ∧
      ∀ X : EuclideanPoint (p + q), (Real.sqrt (euclideanNormSq (firstBlockPart q X)) ≠ 0 ∨ k = 0) →
        funkHeckeA p k (holPlaneRe (· ^ n)) (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
            (Real.sqrt (euclideanNormSq (secondBlockPart p X))) • (1 : EuclideanCliffordAlgebra _) -
          funkHeckeB p k (holPlaneIm (· ^ n)) (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
            (Real.sqrt (euclideanNormSq (secondBlockPart p X))) •
              (firstBlockUnit q X * secondBlockUnit p X) =
        ∑ a ∈ Finset.range (n - k + 1), c a •
          (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ a *
            secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^ (n - k - a)) := by
  refine ⟨fun a => powCoeff p k n 0 1 (a + k), fun a ha => ?_, fun X hr => ?_⟩
  · obtain ⟨-, h2, h3⟩ := powCoeff_ne_zero hp ha
    exact ⟨h3, by omega⟩
  have hu : holPlaneRe (· ^ n) = fun s => (1 : ℝ) * invPoly n (reCoeff n) 0 s := by
    rw [holPlaneRe_pow, ← invPoly_zero]; simp
  have hv : holPlaneIm (· ^ n) = fun s => (1 : ℝ) * derPoly n (imCoeff n) 0 s := by
    rw [holPlaneIm_pow, ← derPoly_zero]; simp
  rw [hu, hv, sub_eq_add_neg, ← neg_smul, factor_eq_sum hp n k 0 1 X hr]
  simp

/-- **[PS15, p. 11]**, the action on the powers of `z`:
`Ft_{p,q}[zⁿ, Pₖ(x), Pℓ(y)](x, y) = H(x, y) Pₖ(x) Pℓ(y)` on `Ω = {(x, y) : y ≠ 0}`, with
`H(x, y) = ∑_{a ≤ d} c_a xᵃ y^{d−a}` a homogeneous polynomial of degree `d = n − (k + 2ℓ + q − 1)`
with real coefficients in the Clifford vectors `x`, `y`; `H = 0` unless `k − n` is even and
`n ≥ k + 2ℓ + q − 1`. -/
theorem fueterFunkHecke_pow_eqOn (hp : 3 ≤ p) {M ℓ k : ℕ} (hqM : q = 2 * M + 1) (n : ℕ)
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hev : ∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize p Pk x) =
      cliffordPolynomialRealize p Pk x)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    ∃ c : ℕ → ℝ, (∀ a, c a ≠ 0 → Even (n - k) ∧ k + 2 * ℓ + q - 1 ≤ n) ∧
      EqOn (fueterFunkHecke p q ℓ k (· ^ n) Pk Pl)
        (fun X => (∑ a ∈ Finset.range (n - (k + 2 * ℓ + q - 1) + 1), c a •
            (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ a *
              secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^
                (n - (k + 2 * ℓ + q - 1) - a))) *
          firstBlockHom p q (cliffordPolynomialRealize p Pk (firstBlockPart q X)) *
          secondBlockHom p q (cliffordPolynomialRealize q Pl (secondBlockPart p X)))
        (biaxialDomain p q (planeToC ⁻¹' {z | 0 < z.im})) := by
  have hp1 : 1 < p := by omega
  have hd : k + 2 * ℓ + q - 1 = k + 2 * (ℓ + M) := by omega
  rw [hd]
  set C : ℝ := lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M)
  refine ⟨fun a => powCoeff p k n (ℓ + M) C (a + k), fun a ha => ?_, fun X hX => ?_⟩
  · obtain ⟨-, h2, h3⟩ := powCoeff_ne_zero hp1 ha
    exact ⟨h3, by omega⟩
  have hEq := fueterFunkHecke_eqOn hp hqM (isOpen_lt continuous_const continuous_im)
    (fun z hz => hz) (fun z hz a _ => by simpa using hz) (differentiable_pow n).differentiableOn
    hPk hev hPl hX
  rw [hEq]
  simp only [biaxialMul]
  have hρ : Real.sqrt (euclideanNormSq (secondBlockPart p X)) ≠ 0 :=
    (show 0 < Real.sqrt (euclideanNormSq (secondBlockPart p X)) by
      simpa [biaxialDomain, planeToC] using hX).ne'
  by_cases hr : Real.sqrt (euclideanNormSq (firstBlockPart q X)) = 0 ∧ k ≠ 0
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.2
    rw [firstBlockHom_realize_eq_zero hPk hr.1]
    simp
  have hU : EqOn (fun s => C * (invCoordDeriv 1)^[ℓ + M] (holPlaneRe (· ^ n)) s)
      (fun s => C * invPoly n (reCoeff n) (ℓ + M) s) {s | s 1 ≠ 0} := fun s hs => by
    simp only [invCoordDeriv_iterate_pow n (ℓ + M) hs]
  have hV : EqOn (fun s => C * (derivInvCoord 1)^[ℓ + M] (holPlaneIm (· ^ n)) s)
      (fun s => C * derPoly n (imCoeff n) (ℓ + M) s) {s | s 1 ≠ 0} := fun s hs => by
    simp only [derivInvCoord_iterate_pow n (ℓ + M) hs]
  rw [funkHeckeA_congr hU _ hρ, funkHeckeB_congr hV _ hρ, factor_eq_sum hp1 n k _ C X (by tauto)]

end CliffordAnalysis

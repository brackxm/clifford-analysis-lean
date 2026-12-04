/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselGegenbauerIntegral

/-!
# Poisson's and Gegenbauer's integrals

Clifford-free.  The two integrals behind [BDeSS06d, Proposition 2.2] (preprint, pp. 12–13), which
cites [18] for the second:

* **Poisson's integral** (`besselJ_eq_rpow_mul_integral_cexp`): for `ν > −1/2` and `a > 0`,
  `J_ν(a) = (a/2)^ν/(√π Γ(ν + 1/2)) ∫_{−1}^{1} (1 − t²)^{ν−1/2} e^{iat} dt`;
* **Gegenbauer's integral** (`integral_cexp_mul_gegenbauer`): for `λ > 0` and `a > 0`,
  `∫_{−1}^{1} e^{iat} (1 − t²)^{λ−1/2} C_k^λ(t) dt = π 2^{1−λ} Γ(k + 2λ)/(k! Γ(λ)) iᵏ a^{−λ}
  J_{k+λ}(a)`, and its form with `e^{−iat}` (`integral_cexp_neg_mul_gegenbauer`, factor `(−i)ᵏ`);
* **the Chebyshev case** `λ = 0` (`integral_cexp_mul_chebyshev_T`):
  `∫_{−1}^{1} e^{iat} (1 − t²)^{−1/2} T_k(t) dt = π J_k(a) iᵏ`, by one integration by parts from
  the case `λ = 1`, `(1 − t²)^{−1/2} T_k = −(1/k) d/dt [(1 − t²)^{1/2} U_{k−1}]`.

Both are proved by expanding `e^{iat}` in its power series and integrating term by term against an
integrable weight (`hasSum_integral_cexp_mul`, dominated by `e^{|a|} |G|`).  For Poisson's
integral the odd moments of `(1 − t²)^{ν−1/2}` vanish and the even ones are
`integral_one_sub_sq_rpow_mul_pow_two_mul`, with `(2l)! = 4ˡ l! (1/2)_l`.  For Gegenbauer's
integral the moments `∫ t^j/j! C_k^λ(t) (1 − t²)^{λ−1/2} dt` follow from the expansion of `t^j/j!`
in the Gegenbauer basis (`X_pow_div_factorial_eq_sum_gegenbauerPolynomial`), orthogonality and the
norms: they vanish unless `j = k + 2r`, and then equal `(k + λ)/(2^j r! (λ)_{k+r+1}) h_k`
(`integral_pow_div_factorial_mul_gegenbauer_add_two_mul`).

## Main results

* `hasSum_integral_cexp_mul` — the termwise integration of `e^{iat}` against `G`.
* `besselJ_eq_rpow_mul_integral_cexp` — Poisson's integral.
* `integral_pow_div_factorial_mul_gegenbauer_eq_zero`,
  `integral_pow_div_factorial_mul_gegenbauer_add_two_mul` — the Gegenbauer moments.
* `hasSum_integral_cexp_mul_gegenbauer`, `integral_cexp_mul_gegenbauer`,
  `integral_cexp_neg_mul_gegenbauer` — Gegenbauer's integral.
* `integral_cexp_mul_chebyshev_T` — the Chebyshev case.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial Finset
open scoped Nat

namespace ClassicalAnalysis

/-! ## Termwise integration of the exponential series -/

/-- **The exponential series integrated term by term**: for `G` integrable on `[−1, 1]` and real
`a`, `∫_{−1}^{1} e^{iat} G(t) dt = ∑_j (ia)^j ∫_{−1}^{1} t^j/j! G(t) dt`. -/
theorem hasSum_integral_cexp_mul {G : ℝ → ℝ} (hG : IntervalIntegrable G volume (-1) 1) (a : ℝ) :
    HasSum (fun j : ℕ => (Complex.I * a) ^ j *
        ((∫ t in (-1 : ℝ)..1, t ^ j / (j ! : ℝ) * G t : ℝ) : ℂ))
      (∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) * (G t : ℂ)) := by
  have hmeas := (intervalIntegrable_iff.1 hG).aestronglyMeasurable
  have hexp := NormedSpace.expSeries_div_hasSum_exp (|a|)
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (j : ℕ) (t : ℝ) => (Complex.I * a * t) ^ j / (j ! : ℂ) * (G t : ℂ))
    (f := fun t => Complex.exp (Complex.I * a * t) * (G t : ℂ))
    (fun j t => |a| ^ j / (j ! : ℝ) * |G t|)
    (fun j => (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas))
    (fun j => Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have ht1 : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2⟩
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs, mul_pow, one_pow, one_mul]
      have h1 : |a| ^ j * |t| ^ j ≤ |a| ^ j :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg t) ht1)
      gcongr)
    (Eventually.of_forall fun t _ => (hexp.mul_right |G t|).summable)
    (by
      have he : (fun t => ∑' j : ℕ, |a| ^ j / (j ! : ℝ) * |G t|) =
          fun t => NormedSpace.exp (|a|) * |G t| := funext fun t => (hexp.mul_right |G t|).tsum_eq
      rw [he]
      exact hG.abs.const_mul _)
    (Eventually.of_forall fun t _ => by
      have h := NormedSpace.expSeries_div_hasSum_exp (Complex.I * a * t)
      rw [← Complex.exp_eq_exp_ℂ] at h
      exact h.mul_right (G t : ℂ))
  convert key using 1
  funext j
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast
  ring

/-! ## Poisson's integral -/

/-- The odd moments of `(1 − t²)^α` vanish: `∫_{−1}^{1} t^{2l+1}/(2l + 1)! (1 − t²)^α dt = 0`. -/
theorem integral_pow_div_factorial_mul_one_sub_sq_rpow_odd (α : ℝ) (l : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ (2 * l + 1) / ((2 * l + 1) ! : ℝ) * (1 - t ^ 2) ^ α = 0 := by
  have hodd : ∀ t : ℝ, (-t) ^ (2 * l + 1) / ((2 * l + 1) ! : ℝ) * (1 - (-t) ^ 2) ^ α =
      -(t ^ (2 * l + 1) / ((2 * l + 1) ! : ℝ) * (1 - t ^ 2) ^ α) := by
    intro t
    rw [neg_sq, Odd.neg_pow ⟨l, rfl⟩]
    ring
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
    (fun t => t ^ (2 * l + 1) / ((2 * l + 1) ! : ℝ) * (1 - t ^ 2) ^ α)
  simp only [hodd, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- **Poisson's integral** [BDeSS06d, Proposition 2.2] (preprint, p. 13), the case `k = 0` of the
integral cited from [18]: for `ν > −1/2` and `a > 0`,
`J_ν(a) = (a/2)^ν/(√π Γ(ν + 1/2)) ∫_{−1}^{1} (1 − t²)^{ν−1/2} e^{iat} dt`. -/
theorem besselJ_eq_rpow_mul_integral_cexp {ν : ℝ} (hν : -1 / 2 < ν) {a : ℝ} (ha : 0 < a) :
    (besselJ ν a : ℂ) = (((a / 2) ^ ν / (√π * Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
      ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * a * t) := by
  have hα : -1 < ν - 1 / 2 := by linarith
  have h := hasSum_integral_cexp_mul (intervalIntegrable_gegenbauerWeight hα) a
  have hz : ∀ j ∉ Set.range (fun l : ℕ => 2 * l), (Complex.I * a) ^ j *
      ((∫ t in (-1 : ℝ)..1, t ^ j / (j ! : ℝ) * (1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) = 0 := by
    intro j hj
    obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' j
    · exact absurd ⟨l, rfl⟩ hj
    · rw [integral_pow_div_factorial_mul_one_sub_sq_rpow_odd, Complex.ofReal_zero, mul_zero]
  have h2 := ((Function.Injective.hasSum_iff (f := fun j : ℕ => (Complex.I * a) ^ j *
      ((∫ t in (-1 : ℝ)..1, t ^ j / (j ! : ℝ) * (1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ))
    (fun l l' (e : 2 * l = 2 * l') => by omega) hz).2 h)
  have hG : 0 < Gamma (ν + 1 / 2) := Gamma_pos_of_pos (by linarith)
  -- the even terms
  set b : ℕ → ℝ := fun l => √π * Gamma (ν + 1 / 2) *
    ((-1) ^ l / ((l ! : ℝ) * Gamma (l + ν + 1)) * (a / 2) ^ (2 * l)) with hb
  have hterm : ∀ l : ℕ, (Complex.I * a) ^ (2 * l) *
      ((∫ t in (-1 : ℝ)..1, t ^ (2 * l) / ((2 * l) ! : ℝ) * (1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) =
      ((b l : ℝ) : ℂ) := by
    intro l
    have e1 : ∫ t in (-1 : ℝ)..1, t ^ (2 * l) / ((2 * l) ! : ℝ) * (1 - t ^ 2) ^ (ν - 1 / 2) =
        ((2 * l) ! : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * l) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [show (Complex.I * a) ^ (2 * l) = (((-1) ^ l * a ^ (2 * l) : ℝ) : ℂ) by
        push_cast; rw [mul_pow, pow_mul Complex.I, Complex.I_sq], ← Complex.ofReal_mul]
    congr 1
    rw [e1, integral_one_sub_sq_rpow_mul_pow_two_mul hα, factorial_two_mul_eq,
      show ν - 1 / 2 + 1 = ν + 1 / 2 by ring,
      show ν - 1 / 2 + l + 3 / 2 = l + ν + 1 by ring]
    simp only [hb]
    have hP : 0 < (ascPochhammer ℝ l).eval (1 / 2) := ascPochhammer_pos l _ (by norm_num)
    have hGl : 0 < Gamma (l + ν + 1) := Gamma_pos_of_pos (by have := l.cast_nonneg (α := ℝ); linarith)
    have hf : (0 : ℝ) < l ! := by positivity
    rw [div_pow, pow_mul (2 : ℝ)]
    generalize Gamma (ν + 1 / 2) = G at hG ⊢
    field_simp
    norm_num
  simp only [Function.comp_def, hterm] at h2
  have hbs : Summable b := Complex.summable_ofReal.1 h2.summable
  have hJs : Summable fun l : ℕ => (-1) ^ l / ((l ! : ℝ) * Gamma (l + ν + 1)) * (a / 2) ^ (2 * l) :=
    (hbs.mul_left (√π * Gamma (ν + 1 / 2))⁻¹).congr fun l => by
      have := hG.ne'
      have : 0 < √π := Real.sqrt_pos.2 pi_pos
      simp only [hb]
      generalize Gamma (ν + 1 / 2) = G at hG ⊢
      field_simp
  have hsum : HasSum b (√π * Gamma (ν + 1 / 2) * ((a / 2) ^ (-ν) * besselJ ν a)) := by
    have hv : (a / 2) ^ (-ν) * besselJ ν a =
        ∑' l : ℕ, (-1) ^ l / ((l ! : ℝ) * Gamma (l + ν + 1)) * (a / 2) ^ (2 * l) := by
      rw [besselJ_eq_rpow_mul_tsum ha, ← mul_assoc, ← rpow_add (by positivity : (0 : ℝ) < a / 2),
        neg_add_cancel, rpow_zero, one_mul]
    rw [hv]
    exact hJs.hasSum.mul_left _
  have hI := (Complex.hasSum_ofReal.2 hsum).unique h2
  have hcomm : ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * a * t) =
      ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) * (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [hcomm, ← hI, ← Complex.ofReal_mul]
  congr 1
  have h2a : (a / 2) ^ ν * (a / 2) ^ (-ν) = 1 := by
    rw [← rpow_add (by positivity), add_neg_cancel, rpow_zero]
  have hs : 0 < √π := Real.sqrt_pos.2 pi_pos
  generalize Gamma (ν + 1 / 2) = G at hG ⊢
  field_simp
  linear_combination (-besselJ ν a) * h2a

/-! ## The Gegenbauer moments -/

/-- **The moments of `C_k^μ` in the Gegenbauer basis**: for `μ > 0`,
`∫_{−1}^{1} t^j/j! (1 − t²)^{μ−1/2} C_k^μ(t) dt
  = ∑_{r ≤ j/2} (j − 2r + μ)/(2^j r! (μ)_{j−r+1}) ∫_{−1}^{1} (1 − t²)^{μ−1/2} C_{j−2r}^μ C_k^μ dt`. -/
theorem integral_pow_div_factorial_mul_gegenbauer {μ : ℝ} (hμ : 0 < μ) (j k : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ j / (j ! : ℝ) *
        ((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t) =
      ∑ r ∈ range (j / 2 + 1), gegenbauerPowerCoeff μ j r *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) *
          ((gegenbauerPolynomial μ (j - 2 * r)).eval t * (gegenbauerPolynomial μ k).eval t) := by
  have hpt : ∀ t : ℝ, t ^ j / (j ! : ℝ) =
      ∑ r ∈ range (j / 2 + 1), gegenbauerPowerCoeff μ j r *
        (gegenbauerPolynomial μ (j - 2 * r)).eval t := by
    intro t
    have h := congrArg (eval t) (X_pow_div_factorial_eq_sum_gegenbauerPolynomial hμ j)
    simp only [eval_mul, eval_C, eval_pow, eval_X, gegenbauerPowerSum, eval_finsetSum] at h
    rw [div_eq_inv_mul, h]
  have hμ' : -1 / 2 < μ := by linarith
  calc ∫ t in (-1 : ℝ)..1, t ^ j / (j ! : ℝ) *
        ((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t)
      = ∫ t in (-1 : ℝ)..1, ∑ r ∈ range (j / 2 + 1), gegenbauerPowerCoeff μ j r *
          ((1 - t ^ 2) ^ (μ - 1 / 2) *
            ((gegenbauerPolynomial μ (j - 2 * r)).eval t * (gegenbauerPolynomial μ k).eval t)) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hpt, sum_mul]
        exact sum_congr rfl fun r _ => by ring
    _ = _ := by
        rw [intervalIntegral.integral_finsetSum]
        · exact sum_congr rfl fun r _ => intervalIntegral.integral_const_mul _ _
        · intro r _
          refine IntervalIntegrable.const_mul ?_ _
          simpa only [eval_mul] using intervalIntegrable_gegenbauerIntegrand hμ'
            (gegenbauerPolynomial μ (j - 2 * r) * gegenbauerPolynomial μ k)

/-- **The vanishing moments**: for `μ > 0`,
`∫_{−1}^{1} t^j/j! (1 − t²)^{μ−1/2} C_k^μ(t) dt = 0` unless `j = k + 2r` for some `r`. -/
theorem integral_pow_div_factorial_mul_gegenbauer_eq_zero {μ : ℝ} (hμ : 0 < μ) {j k : ℕ}
    (h : ∀ r : ℕ, j ≠ k + 2 * r) :
    ∫ t in (-1 : ℝ)..1, t ^ j / (j ! : ℝ) *
        ((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t) = 0 := by
  rw [integral_pow_div_factorial_mul_gegenbauer hμ]
  refine sum_eq_zero fun r hr => ?_
  rw [Finset.mem_range] at hr
  have hne : j - 2 * r ≠ k := fun e => h r (by omega)
  rw [integral_gegenbauerPolynomial_mul_gegenbauerPolynomial (by linarith) hne, mul_zero]

/-- **The surviving moments**: for `μ > 0`,
`∫_{−1}^{1} t^{k+2r}/(k + 2r)! (1 − t²)^{μ−1/2} C_k^μ(t) dt
  = (k + μ)/(2^{k+2r} r! (μ)_{k+r+1}) · 2^{1−2μ} π Γ(k + 2μ)/((k + μ) Γ(μ)² k!)`. -/
theorem integral_pow_div_factorial_mul_gegenbauer_add_two_mul {μ : ℝ} (hμ : 0 < μ) (k r : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ (k + 2 * r) / ((k + 2 * r) ! : ℝ) *
        ((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t) =
      gegenbauerPowerCoeff μ (k + 2 * r) r * (2 ^ (1 - 2 * μ) * π * Gamma (k + 2 * μ) /
        ((k + μ) * Gamma μ ^ 2 * (k ! : ℝ))) := by
  rw [integral_pow_div_factorial_mul_gegenbauer hμ, sum_eq_single r]
  · rw [show k + 2 * r - 2 * r = k by omega]
    rw [← integral_gegenbauerPolynomial_sq (μ := μ) (by linarith) hμ.ne' k]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [sq]
  · intro s hs hsr
    rw [Finset.mem_range] at hs
    have hne : k + 2 * r - 2 * s ≠ k := fun e => hsr (by omega)
    rw [integral_gegenbauerPolynomial_mul_gegenbauerPolynomial (by linarith) hne, mul_zero]
  · intro hr
    exact absurd (Finset.mem_range.2 (by omega)) hr

/-! ## Gegenbauer's integral -/

/-- **Gegenbauer's integral as a series**: for `μ > 0` and real `a`,
`∫_{−1}^{1} e^{iat} (1 − t²)^{μ−1/2} C_k^μ(t) dt = ∑_r (ia)^{k+2r} (k + μ)/(2^{k+2r} r! (μ)_{k+r+1})
  · 2^{1−2μ} π Γ(k + 2μ)/((k + μ) Γ(μ)² k!)`. -/
theorem hasSum_integral_cexp_mul_gegenbauer {μ : ℝ} (hμ : 0 < μ) (k : ℕ) (a : ℝ) :
    HasSum (fun r : ℕ => (Complex.I * a) ^ (k + 2 * r) *
        ((gegenbauerPowerCoeff μ (k + 2 * r) r * (2 ^ (1 - 2 * μ) * π * Gamma (k + 2 * μ) /
          ((k + μ) * Gamma μ ^ 2 * (k ! : ℝ))) : ℝ) : ℂ))
      (∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) *
        (((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t : ℝ) : ℂ)) := by
  have hG : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (μ - 1 / 2) *
      (gegenbauerPolynomial μ k).eval t) volume (-1) 1 :=
    intervalIntegrable_gegenbauerIntegrand (by linarith) _
  have h := hasSum_integral_cexp_mul hG a
  have hz : ∀ j ∉ Set.range (fun r : ℕ => k + 2 * r), (Complex.I * a) ^ j *
      ((∫ t in (-1 : ℝ)..1, t ^ j / (j ! : ℝ) *
        ((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t) : ℝ) : ℂ) = 0 := by
    intro j hj
    rw [integral_pow_div_factorial_mul_gegenbauer_eq_zero hμ fun r e => hj ⟨r, e.symm⟩,
      Complex.ofReal_zero, mul_zero]
  have h2 := (Function.Injective.hasSum_iff (fun r s (e : k + 2 * r = k + 2 * s) => by omega)
    hz).2 h
  simp only [Function.comp_def, integral_pow_div_factorial_mul_gegenbauer_add_two_mul hμ] at h2
  exact h2

/-- **Gegenbauer's integral** [BDeSS06d, Proposition 2.2] (preprint, p. 13), cited there from
[18]: for `λ > 0` and `a > 0`,
`∫_{−1}^{1} e^{iat} (1 − t²)^{λ−1/2} C_k^λ(t) dt = π 2^{1−λ} Γ(k + 2λ)/(k! Γ(λ)) a^{−λ} J_{k+λ}(a) iᵏ`. -/
theorem integral_cexp_mul_gegenbauer {μ : ℝ} (hμ : 0 < μ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) *
        (((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t : ℝ) : ℂ) =
      ((π * 2 ^ (1 - μ) * Gamma (k + 2 * μ) / ((k ! : ℝ) * Gamma μ) * a ^ (-μ) *
        besselJ (k + μ) a : ℝ) : ℂ) * Complex.I ^ k := by
  rw [← (hasSum_integral_cexp_mul_gegenbauer hμ k a).tsum_eq]
  have e : ∀ r : ℕ, (Complex.I * a) ^ (k + 2 * r) *
      ((gegenbauerPowerCoeff μ (k + 2 * r) r * (2 ^ (1 - 2 * μ) * π * Gamma (k + 2 * μ) /
          ((k + μ) * Gamma μ ^ 2 * (k ! : ℝ))) : ℝ) : ℂ) =
      Complex.I ^ k * ((a ^ (k + 2 * r) * (-1) ^ r *
        (gegenbauerPowerCoeff μ (k + 2 * r) r * (2 ^ (1 - 2 * μ) * π * Gamma (k + 2 * μ) /
          ((k + μ) * Gamma μ ^ 2 * (k ! : ℝ)))) : ℝ) : ℂ) := by
    intro r
    push_cast
    rw [mul_pow, pow_add Complex.I, pow_mul Complex.I, Complex.I_sq]
    ring
  simp_rw [e]
  rw [tsum_mul_left, ← Complex.ofReal_tsum, mul_comm]
  congr 2
  rw [besselJ_eq_rpow_mul_tsum ha, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  have hΓ : Gamma ((r : ℝ) + ((k : ℝ) + μ) + 1) =
      (ascPochhammer ℝ (k + 2 * r - r + 1)).eval μ * Gamma μ := by
    rw [show k + 2 * r - r + 1 = k + r + 1 by omega, ← Gamma_add_nat_eq_ascPochhammer_mul hμ]
    congr 1
    push_cast
    ring
  have hP : 0 < (ascPochhammer ℝ (k + 2 * r - r + 1)).eval μ := ascPochhammer_pos _ μ hμ
  have hG0 : 0 < Gamma μ := Gamma_pos_of_pos hμ
  have hG2 : 0 < Gamma (k + 2 * μ) := Gamma_pos_of_pos (by positivity)
  have hkμ : 0 < (k : ℝ) + μ := by positivity
  have e1 : (2 : ℝ) ^ (1 - 2 * μ) = 2 * ((2 : ℝ) ^ μ)⁻¹ * ((2 : ℝ) ^ μ)⁻¹ := by
    rw [show 1 - 2 * μ = 1 + -μ + -μ by ring, rpow_add (by norm_num), rpow_add (by norm_num),
      rpow_one, rpow_neg (by norm_num)]
  have e2 : (2 : ℝ) ^ (1 - μ) = 2 * ((2 : ℝ) ^ μ)⁻¹ := by
    rw [show 1 - μ = 1 + -μ by ring, rpow_add (by norm_num), rpow_one, rpow_neg (by norm_num)]
  have e3 : (a / 2) ^ ((k : ℝ) + μ) = (a / 2) ^ k * (a ^ μ / (2 : ℝ) ^ μ) := by
    rw [rpow_add (by positivity), rpow_natCast, div_rpow ha.le (by norm_num)]
  rw [hΓ, gegenbauerPowerCoeff, e1, e2, e3, rpow_neg ha.le, div_pow, div_pow]
  have hu : 0 < (2 : ℝ) ^ μ := rpow_pos_of_pos (by norm_num) μ
  have hv : 0 < a ^ μ := rpow_pos_of_pos ha μ
  generalize (2 : ℝ) ^ μ = u at hu ⊢
  generalize a ^ μ = v at hv ⊢
  generalize (ascPochhammer ℝ (k + 2 * r - r + 1)).eval μ = P at hP ⊢
  generalize Gamma (k + 2 * μ) = G2 at hG2 ⊢
  generalize Gamma μ = G0 at hG0 ⊢
  have hkr : (((k + 2 * r : ℕ) : ℝ) - 2 * r + μ) = k + μ := by push_cast; ring
  rw [hkr]
  have hf : (0 : ℝ) < r ! := by positivity
  have hfk : (0 : ℝ) < k ! := by positivity
  field_simp
  ring

/-- **Gegenbauer's integral with `e^{−iat}`**: for `λ > 0` and `a > 0`,
`∫_{−1}^{1} e^{−iat} (1 − t²)^{λ−1/2} C_k^λ(t) dt
  = π 2^{1−λ} Γ(k + 2λ)/(k! Γ(λ)) a^{−λ} J_{k+λ}(a) (−i)ᵏ`, by `t ↦ −t` and
`C_k^λ(−t) = (−1)ᵏ C_k^λ(t)`. -/
theorem integral_cexp_neg_mul_gegenbauer {μ : ℝ} (hμ : 0 < μ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (-(Complex.I * a * t)) *
        (((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t : ℝ) : ℂ) =
      ((π * 2 ^ (1 - μ) * Gamma (k + 2 * μ) / ((k ! : ℝ) * Gamma μ) * a ^ (-μ) *
        besselJ (k + μ) a : ℝ) : ℂ) * (-Complex.I) ^ k := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) fun t : ℝ =>
    Complex.exp (-(Complex.I * a * t)) *
      (((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t : ℝ) : ℂ)
  simp only [neg_neg] at h
  rw [← h]
  have e : ∀ t : ℝ, Complex.exp (-(Complex.I * a * ((-t : ℝ) : ℂ))) *
      (((1 - (-t) ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval (-t) : ℝ) : ℂ) =
      (-1) ^ k * (Complex.exp (Complex.I * a * t) *
        (((1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t : ℝ) : ℂ)) := by
    intro t
    rw [gegenbauerPolynomial_eval_neg, neg_sq]
    push_cast
    ring_nf
  simp only [e, intervalIntegral.integral_const_mul, integral_cexp_mul_gegenbauer hμ k ha]
  rw [neg_pow Complex.I]
  ring

/-! ## The Chebyshev case -/

/-- **The exponential integral of Chebyshev's `T_k`**: for `a > 0`,
`∫_{−1}^{1} e^{iat} (1 − t²)^{−1/2} T_k(t) dt = π J_k(a) iᵏ`.  For `k = 0` it is Poisson's integral
with `ν = 0`; for `k ≥ 1`, `(1 − t²)^{−1/2} T_k = −(1/k) d/dt [(1 − t²)^{1/2} U_{k−1}]` and one
integration by parts gives `(ia/k)` times Gegenbauer's integral with `λ = 1`. -/
theorem integral_cexp_mul_chebyshev_T (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) *
        (((1 - t ^ 2) ^ (-(1 / 2) : ℝ) * (Chebyshev.T ℝ k).eval t : ℝ) : ℂ) =
      ((π * besselJ k a : ℝ) : ℂ) * Complex.I ^ k := by
  have hofR : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume (-1) 1 →
      IntervalIntegrable (fun t => (g t : ℂ)) volume (-1) 1 := fun h => ⟨h.1.ofReal, h.2.ofReal⟩
  rcases k with _ | n
  · have h := besselJ_eq_rpow_mul_integral_cexp (ν := 0) (by norm_num) ha
    rw [rpow_zero, zero_add, Real.Gamma_one_half_eq, Real.mul_self_sqrt pi_pos.le,
      show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num] at h
    have e : ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) *
        (((1 - t ^ 2) ^ (-(1 / 2) : ℝ) * (Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t : ℝ) : ℂ) =
        ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * a * t) :=
      intervalIntegral.integral_congr fun t _ => by simp [mul_comm]
    rw [e]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
    push_cast at h ⊢
    rw [h]
    field_simp
  -- `k = n + 1`
  set U : ℝ[X] := Chebyshev.U ℝ (n : ℤ)
  set T : ℝ[X] := Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)
  have hTU : ∀ t : ℝ, ((n : ℝ) + 1) * T.eval t =
      t * U.eval t - (1 - t ^ 2) * (derivative U).eval t := by
    intro t
    have h := congrArg (eval t) (Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) (n : ℤ))
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_one, eval_pow, eval_intCast] at h
    rw [show T = Chebyshev.T ℝ ((n : ℤ) + 1) by simp [T]]
    simpa using h
  set u : ℝ → ℂ := fun t => (((1 - t ^ 2) ^ (1 / 2 : ℝ) * U.eval t : ℝ) : ℂ) with hu
  set u' : ℝ → ℂ := fun t =>
    ((-((n : ℝ) + 1) * ((1 - t ^ 2) ^ (-(1 / 2) : ℝ) * T.eval t) : ℝ) : ℂ) with hu'
  set v : ℝ → ℂ := fun t => Complex.exp (Complex.I * a * t) with hv
  set v' : ℝ → ℂ := fun t => Complex.I * a * Complex.exp (Complex.I * a * t) with hv'
  have hcont_u : ContinuousOn u (uIcc (-1) 1) := by
    refine (Complex.continuous_ofReal.comp ?_).continuousOn
    exact ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr (by norm_num)).mul
      U.continuous
  have hcont_v : ContinuousOn v (uIcc (-1) 1) := by
    simp only [hv]; fun_prop
  have hderiv_u : ∀ t ∈ Ioo (min (-1 : ℝ) 1) (max (-1) 1), HasDerivWithinAt u (u' t) (Ioi t) t := by
    intro t ht
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at ht
    have hs : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have h2 := (h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs.ne')).mul (U.hasDerivAt t)
    have hval : -(2 * t) * (1 / 2 : ℝ) * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1) * U.eval t +
        (1 - t ^ 2) ^ (1 / 2 : ℝ) * (derivative U).eval t =
        -((n : ℝ) + 1) * ((1 - t ^ 2) ^ (-(1 / 2) : ℝ) * T.eval t) := by
      have e1 : (1 - t ^ 2) ^ (1 / 2 : ℝ) = (1 - t ^ 2) * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) := by
        rw [← rpow_one_add' hs.le (by norm_num)]; norm_num
      rw [e1, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
      linear_combination ((1 - t ^ 2) ^ (-(1 / 2) : ℝ)) * hTU t
    rw [hval] at h2
    exact h2.ofReal_comp.hasDerivWithinAt
  have hderiv_v : ∀ t ∈ Ioo (min (-1 : ℝ) 1) (max (-1) 1), HasDerivWithinAt v (v' t) (Ioi t) t := by
    intro t _
    have h := ((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * a)).cexp
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [hv', id, Complex.ofReal_one, mul_one]
    ring
  have hint_u' : IntervalIntegrable u' volume (-1) 1 := by
    refine hofR (IntervalIntegrable.const_mul ?_ _)
    exact (intervalIntegrable_gegenbauerWeight (by norm_num)).mul_continuousOn
      T.continuous.continuousOn
  have hint_v' : IntervalIntegrable v' volume (-1) 1 := by
    simp only [hv']
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hcont_u hcont_v
    hderiv_u hderiv_v hint_u' hint_v'
  have hu1 : u 1 = 0 := by simp [hu]
  have hum1 : u (-1) = 0 := by simp [hu]
  rw [hu1, hum1, zero_mul, zero_mul, sub_zero, zero_sub] at hparts
  -- the left side is `ia` times Gegenbauer's integral with `λ = 1`
  have hG := integral_cexp_mul_gegenbauer (μ := 1) one_pos n ha
  rw [gegenbauerPolynomial_one_eq_chebyshev_U, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hG
  have hL : ∫ t in (-1 : ℝ)..1, u t * v' t = Complex.I * a *
      ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) *
        (((1 - t ^ 2) ^ (1 / 2 : ℝ) * (Chebyshev.U ℝ n).eval t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hu, hv', U]
    ring
  have hR : ∫ t in (-1 : ℝ)..1, u' t * v t = -(((n : ℝ) + 1 : ℝ) : ℂ) *
      ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) *
        (((1 - t ^ 2) ^ (-(1 / 2) : ℝ) * T.eval t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hu', hv]
    push_cast
    ring
  have hΓ : Real.Gamma ((n : ℝ) + 2 * 1) = ((n + 1) ! : ℝ) := by
    rw [show (n : ℝ) + 2 * 1 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have hG' : ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) *
      (((1 - t ^ 2) ^ (1 / 2 : ℝ) * (Chebyshev.U ℝ n).eval t : ℝ) : ℂ) =
      ((π * ((n : ℝ) + 1) * besselJ ((n : ℝ) + 1) a : ℝ) : ℂ) * (a : ℂ)⁻¹ * Complex.I ^ n := by
    rw [hG, hΓ, Real.Gamma_one, show (1 : ℝ) - 1 = 0 by norm_num, rpow_zero, rpow_neg_one,
      Nat.factorial_succ]
    have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    push_cast
    field_simp
  rw [hL, hR, hG'] at hparts
  have hn : ((n : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
  have hinv : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne')
  push_cast at hparts ⊢
  apply mul_left_cancel₀ hn
  linear_combination (-1 : ℂ) * hparts +
    (((n : ℂ) + 1) * π * (besselJ ((n : ℝ) + 1) a : ℂ) * Complex.I ^ (n + 1)) * hinv

end ClassicalAnalysis

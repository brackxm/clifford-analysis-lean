/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.HalfRangeHermite
public import ClassicalAnalysis.SpecialFunctions.OrthogonalPolynomials

/-!
# The half-range generalized Hermite polynomials: existence and Ball's relations

For `γ > −1` the form `B(p, q) = ∫₀^∞ x^γ e^{−x²} p(x) q(x) dx` (`halfRangeForm`) is symmetric
and positive definite on `ℝ[X]`, with `B(Xp, q) = B(p, Xq)`, so ([BDeSS05, §6], after Ball 2003):

* there are monic orthogonal polynomials `φ_n^γ`, `deg φₙ = n` (`exists_halfRange`);
* any such family satisfies `φ_{n+1} = (x − αₙ)φₙ − βₙφ_{n−1}` (the general three-term recurrence,
  `IsMonicOrthogonal.succ_eq_threeTerm`), with **Ball's relations**
  `β_{n+1} + βₙ + αₙ² = (2n + 1 + γ)/2` (`halfRange_rec_one`) and
  `αₙ α_{n−1} βₙ = ((n + γ/2)/2 − βₙ)² − γ²/16` (`halfRange_rec_two`).

## The argument

On monomials `∫₀^∞ x^γ e^{−x²} xᵏ dx = Γ((γ + k + 1)/2)/2 = μₖ` and `μ_{k+2} = ((γ + k + 1)/2) μₖ`,
which is the identity `(γ + 1) B(p, 1) − 2 B(x²p, 1) + B(xp′, 1) = 0` for every polynomial `p`
(`halfRange_identity`), the integrated form of `(x^{γ+1} e^{−x²} p)′`. With `p = φₙ²`, since
`xφₙ′ = nφₙ + …` and `‖xφₙ‖² = h_{n+1} + αₙ²hₙ + βₙ²h_{n−1}`, it is the first relation. With
`p = φ_{n+1}φₙ`, since `xφ′_{n+1} = (n + 1)φ_{n+1} + (α₀ + ⋯ + αₙ)φₙ + …`, it is the Freud equation
`2β_{n+1}(α_{n+1} + αₙ) = α₀ + ⋯ + αₙ` (`halfRange_freud`). The second relation then holds by
induction: `Qₙ = ((n + γ/2)/2 − βₙ)² − γ²/16 − αₙα_{n−1}βₙ` has `Q₀ = 0`, and
`Q_{n+1} − Qₙ = αₙ²(1/2 − β_{n+1} + βₙ) − αₙ(α_{n+1}β_{n+1} − α_{n−1}βₙ) = 0` by the two.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset MeasureTheory Set

namespace ClassicalAnalysis

variable {γ : ℝ}

/-- The weight times a polynomial is integrable on `(0, ∞)`, `γ > −1`. -/
theorem integrableOn_halfRange_eval (hγ : -1 < γ) (p : ℝ[X]) :
    IntegrableOn (fun x : ℝ => x ^ γ * Real.exp (-x ^ 2) * p.eval x) (Ioi 0) := by
  have e : (fun x : ℝ => x ^ γ * Real.exp (-x ^ 2) * p.eval x) = fun x =>
      ∑ k ∈ range (p.natDegree + 1), p.coeff k * (x ^ γ * Real.exp (-x ^ 2) * x ^ k) := by
    funext x
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [eval_finsetSum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]; ring
  rw [e]
  exact integrable_finsetSum _ fun k _ =>
    (integrableOn_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ k).const_mul _

/-- **The half-range form** `B(p, q) = ∫₀^∞ x^γ e^{−x²} p(x) q(x) dx`, `γ > −1`. -/
def halfRangeForm (hγ : -1 < γ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (p * q).eval x)
    (fun p₁ p₂ q => by
      rw [add_mul, ← integral_add (integrableOn_halfRange_eval hγ _)
        (integrableOn_halfRange_eval hγ _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [eval_add]; ring)
    (fun c p q => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [smul_mul_assoc, eval_smul, smul_eq_mul]; ring)
    (fun p q₁ q₂ => by
      rw [mul_add, ← integral_add (integrableOn_halfRange_eval hγ _)
        (integrableOn_halfRange_eval hγ _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [eval_add]; ring)
    (fun c p q => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [mul_smul_comm, eval_smul, smul_eq_mul]; ring)

theorem halfRangeForm_apply (hγ : -1 < γ) (p q : ℝ[X]) :
    halfRangeForm hγ p q = ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * p.eval x * q.eval x := by
  simp only [halfRangeForm, LinearMap.mk₂_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [eval_mul]; ring

theorem halfRangeForm_mul (hγ : -1 < γ) (p q r : ℝ[X]) :
    halfRangeForm hγ (p * q) r = halfRangeForm hγ p (q * r) := by
  simp only [halfRangeForm, LinearMap.mk₂_apply, mul_assoc]

theorem halfRangeForm_comm (hγ : -1 < γ) (p q : ℝ[X]) :
    halfRangeForm hγ p q = halfRangeForm hγ q p := by
  simp only [halfRangeForm, LinearMap.mk₂_apply, mul_comm p q]

theorem halfRangeForm_X (hγ : -1 < γ) (p q : ℝ[X]) :
    halfRangeForm hγ (X * p) q = halfRangeForm hγ p (X * q) := by
  simp only [halfRangeForm, LinearMap.mk₂_apply]
  rw [show X * p * q = p * (X * q) by ring]

theorem halfRangeForm_eq_one (hγ : -1 < γ) (p q : ℝ[X]) :
    halfRangeForm hγ p q = halfRangeForm hγ (p * q) 1 := by
  rw [halfRangeForm_mul, mul_one]

/-- **The half-range form is positive definite**: `B(p, p) > 0` for `p ≠ 0`. -/
theorem halfRangeForm_pos (hγ : -1 < γ) {p : ℝ[X]} (hp : p ≠ 0) : 0 < halfRangeForm hγ p p := by
  rw [halfRangeForm_apply]
  have hfi : IntegrableOn (fun x : ℝ => x ^ γ * Real.exp (-x ^ 2) * p.eval x * p.eval x) (Ioi 0) :=
    (integrableOn_halfRange_eval hγ (p * p)).congr_fun (fun x _ => by simp only [eval_mul]; ring)
      measurableSet_Ioi
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      have hx : (0 : ℝ) < x := hx
      have : 0 ≤ p.eval x * p.eval x := mul_self_nonneg _
      have h1 : 0 ≤ x ^ γ * Real.exp (-x ^ 2) := by positivity
      simpa [mul_assoc] using mul_nonneg h1 this) hfi]
  have hfin : (p.rootSet ℝ).Finite := p.rootSet_finite ℝ
  have hsub : Ioi (0 : ℝ) \ p.rootSet ℝ ⊆
      Function.support (fun x : ℝ => x ^ γ * Real.exp (-x ^ 2) * p.eval x * p.eval x) ∩ Ioi 0 := by
    intro x ⟨hx, hxr⟩
    have hx0 : (0 : ℝ) < x := hx
    have hev : p.eval x ≠ 0 := fun h => hxr ((mem_rootSet_of_ne hp).2 (by simpa using h))
    exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hx0 _).ne'
      (Real.exp_pos _).ne') hev) hev, hx⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [measure_sdiff_null (hfin.measure_zero volume), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The half-range moments, `B(Xᵏ, 1) = Γ((γ + k + 1)/2)/2`. -/
theorem halfRangeForm_X_pow (hγ : -1 < γ) (k : ℕ) :
    halfRangeForm hγ (X ^ k) 1 = Real.Gamma ((γ + k + 1) / 2) / 2 := by
  rw [halfRangeForm_apply, ← integral_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ k]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp

/-- **The half-range identity** `(γ + 1) B(p, 1) − 2 B(X²p, 1) + B(Xp′, 1) = 0`: on `Xᵏ`,
`μ_{k+2} = ((γ + k + 1)/2) μₖ`. -/
theorem halfRange_identity (hγ : -1 < γ) (p : ℝ[X]) :
    (γ + 1) * halfRangeForm hγ p 1 - 2 * halfRangeForm hγ (X ^ 2 * p) 1 +
      halfRangeForm hγ (X * derivative p) 1 = 0 := by
  set B := halfRangeForm hγ
  set L : ℝ[X] →ₗ[ℝ] ℝ := (γ + 1) • B.flip 1 - (2 : ℝ) • (B.flip 1).comp (LinearMap.mulLeft ℝ (X ^ 2)) +
    ((B.flip 1).comp (LinearMap.mulLeft ℝ X)).comp (derivative : ℝ[X] →ₗ[ℝ] ℝ[X])
  have hL : ∀ q, L q = (γ + 1) * B q 1 - 2 * B (X ^ 2 * q) 1 + B (X * derivative q) 1 := fun q => by
    simp [L]
  rw [← hL]
  have hmono : ∀ k, L (X ^ k) = 0 := fun k => by
    rw [hL]
    have hder : X * derivative (X ^ k : ℝ[X]) = C (k : ℝ) * X ^ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [derivative_X_pow, mul_comm, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    rw [hder, ← pow_add, show 2 + k = k + 2 by ring, apply_C_mul_left, halfRangeForm_X_pow,
      halfRangeForm_X_pow]
    have hg : Real.Gamma ((γ + ((k + 2 : ℕ) : ℝ) + 1) / 2) =
        (γ + k + 1) / 2 * Real.Gamma ((γ + k + 1) / 2) := by
      rw [show (γ + ((k + 2 : ℕ) : ℝ) + 1) / 2 = (γ + k + 1) / 2 + 1 by push_cast; ring,
        Real.Gamma_add_one (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)]
    rw [hg]; ring
  have : L = 0 := by
    refine Polynomial.lhom_ext' fun k => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, monomial_one_right_eq_X_pow, LinearMap.zero_apply]
    exact hmono k
  rw [this, LinearMap.zero_apply]

/-! ## Existence and the recurrence -/

/-- **The half-range generalized Hermite polynomials exist** [BDeSS05, §6], after Ball: for
`γ > −1` there are monic `φ_n^γ` of degree `n`, orthogonal on `(0, ∞)` for `x^γ e^{−x²}`. -/
theorem exists_halfRange (hγ : -1 < γ) :
    ∃ φ : ℕ → ℝ[X], (∀ n, (φ n).Monic) ∧ (∀ n, (φ n).natDegree = n) ∧
      ∀ n n', n ≠ n' →
        ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0 := by
  obtain ⟨h1, h2, h3⟩ := isMonicOrthogonal_gramSchmidtMonic (halfRangeForm_comm hγ)
    (fun p hp => halfRangeForm_pos hγ hp)
  exact ⟨_, h1, h2, fun n n' h => by rw [← halfRangeForm_apply]; exact h3 n n' h⟩

theorem isMonicOrthogonal_halfRange (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    IsMonicOrthogonal (halfRangeForm hγ) φ :=
  ⟨hmon, hdeg, fun n n' h => by rw [halfRangeForm_apply]; exact horth n n' h⟩

/-- `natDegree (X p′) ≤ natDegree p`. -/
theorem natDegree_X_mul_derivative_le (p : ℝ[X]) : (X * derivative p).natDegree ≤ p.natDegree := by
  by_cases h0 : derivative p = 0
  · rw [h0, mul_zero, natDegree_zero]; exact Nat.zero_le _
  · have h1 : 1 ≤ p.natDegree := by
      by_contra h
      exact h0 (by rw [eq_C_of_natDegree_eq_zero (p := p) (by omega), derivative_C])
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    have := natDegree_derivative_le p
    omega

/-- `(X p′)_k = k p_k`. -/
theorem coeff_X_mul_derivative (p : ℝ[X]) (k : ℕ) :
    (X * derivative p).coeff k = k * p.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

section Recurrence

variable (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hφ : IsMonicOrthogonal (halfRangeForm hγ) φ)

local notation "𝔅" => halfRangeForm hγ
local notation "α" => threeTermAlpha (halfRangeForm hγ) φ
local notation "β" => threeTermBeta (halfRangeForm hγ) φ

include hφ

theorem halfRange_h_pos (n : ℕ) : 0 < 𝔅 (φ n) (φ n) := halfRangeForm_pos hγ (hφ.ne_zero n)

theorem halfRange_threeTerm (n : ℕ) :
    φ (n + 1) = (X - C (α n)) * φ n - C (β n) * φ (n - 1) :=
  hφ.succ_eq_threeTerm (halfRangeForm_comm hγ) (fun _ hp => halfRangeForm_pos hγ hp)
    (halfRangeForm_X hγ) n

theorem halfRange_X_mul (n : ℕ) :
    X * φ n = φ (n + 1) + C (α n) * φ n + C (β n) * φ (n - 1) := by
  rw [halfRange_threeTerm hγ hφ n]; ring

theorem halfRange_X_mul_monic (j : ℕ) : (X * φ j).Monic ∧ (X * φ j).natDegree = j + 1 := by
  refine ⟨monic_X.mul (hφ.1 j), ?_⟩
  rw [(monic_X).natDegree_mul (hφ.1 j), natDegree_X, hφ.2.1 j]; ring

theorem halfRange_X_mul_coeff (j : ℕ) : (X * φ j).coeff (j + 1) = 1 := by
  have := (halfRange_X_mul_monic hγ hφ j).1.leadingCoeff
  rwa [leadingCoeff, (halfRange_X_mul_monic hγ hφ j).2] at this

/-- `B(Xφⱼ, φ_{j+1}) = h_{j+1}`. -/
theorem halfRange_X_mul_succ (j : ℕ) : 𝔅 (X * φ j) (φ (j + 1)) = 𝔅 (φ (j + 1)) (φ (j + 1)) := by
  rw [hφ.apply_eq_coeff_mul (halfRange_X_mul_monic hγ hφ j).2.le, halfRange_X_mul_coeff hγ hφ,
    one_mul]

/-- `‖Xφₙ‖² = hₙ (β_{n+1} + αₙ² + βₙ)`. -/
theorem halfRange_norm_X_mul (n : ℕ) :
    𝔅 (X * φ n) (X * φ n) = 𝔅 (φ n) (φ n) * (β (n + 1) + α n ^ 2 + β n) := by
  have hh := (halfRange_h_pos hγ hφ n).ne'
  have e1 : 𝔅 (X * φ n) (φ (n + 1)) = β (n + 1) * 𝔅 (φ n) (φ n) := by
    rw [halfRange_X_mul_succ hγ hφ]; simp only [threeTermBeta]; field_simp
  have e2 : 𝔅 (X * φ n) (φ n) = α n * 𝔅 (φ n) (φ n) := by
    simp only [threeTermAlpha]; field_simp
  have e3 : β n * 𝔅 (X * φ n) (φ (n - 1)) = β n * 𝔅 (φ n) (φ n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [threeTermBeta]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, halfRangeForm_X, halfRangeForm_comm, halfRange_X_mul_succ hγ hφ]
  have e := halfRange_X_mul hγ hφ n
  calc 𝔅 (X * φ n) (X * φ n)
      = 𝔅 (X * φ n) (φ (n + 1) + C (α n) * φ n + C (β n) * φ (n - 1)) := by rw [← e]
    _ = 𝔅 (φ n) (φ n) * (β (n + 1) + α n ^ 2 + β n) := by
      rw [map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, e1, e2]
      linear_combination e3

/-- `B(Xφₙ′, φₙ) = n hₙ`. -/
theorem halfRange_X_mul_derivative_self (n : ℕ) :
    𝔅 (X * derivative (φ n)) (φ n) = n * 𝔅 (φ n) (φ n) := by
  rw [hφ.apply_eq_coeff_mul ((natDegree_X_mul_derivative_le _).trans (hφ.2.1 n).le),
    coeff_X_mul_derivative, hφ.coeff_self, mul_one]

/-- **Ball's first relation** `β_{n+1} + βₙ + αₙ² = (2n + 1 + γ)/2`. -/
theorem halfRange_rec_one (n : ℕ) : β (n + 1) + β n + α n ^ 2 = (2 * n + 1 + γ) / 2 := by
  have hh := halfRange_h_pos hγ hφ n
  have hid := halfRange_identity hγ (φ n * φ n)
  rw [← halfRangeForm_eq_one,
    show X ^ 2 * (φ n * φ n) = (X * φ n) * (X * φ n) by ring, ← halfRangeForm_eq_one,
    halfRange_norm_X_mul hγ hφ, derivative_mul,
    show X * (derivative (φ n) * φ n + φ n * derivative (φ n)) =
      (X * derivative (φ n)) * φ n + (X * derivative (φ n)) * φ n by ring,
    map_add, LinearMap.add_apply, ← halfRangeForm_eq_one,
    halfRange_X_mul_derivative_self hγ hφ] at hid
  have : 𝔅 (φ n) (φ n) * ((γ + 1) - 2 * (β (n + 1) + α n ^ 2 + β n) + 2 * n) = 0 := by
    linear_combination hid
  have h2 := (mul_eq_zero.1 this).resolve_left hh.ne'
  linarith

/-- The subleading coefficient `(φ_{n+1})ₙ = −(α₀ + ⋯ + αₙ)`. -/
theorem halfRange_coeff_succ (n : ℕ) :
    (φ (n + 1)).coeff n = -∑ k ∈ range (n + 1), α k := by
  induction n with
  | zero =>
    rw [halfRange_threeTerm hγ hφ 0, hφ.eq_one_zero]
    simp [threeTermBeta]
  | succ n ih =>
    rw [halfRange_threeTerm hγ hφ (n + 1), Nat.add_sub_cancel, coeff_sub, sub_mul, coeff_sub,
      coeff_X_mul, ih, coeff_C_mul, hφ.coeff_self, coeff_C_mul,
      hφ.coeff_eq_zero (by omega : n < n + 1)]
    simp only [Finset.sum_range_succ]
    ring

/-- **The Freud equation** `2β_{n+1}(α_{n+1} + αₙ) = α₀ + ⋯ + αₙ`. -/
theorem halfRange_freud (n : ℕ) :
    2 * β (n + 1) * (α (n + 1) + α n) = ∑ k ∈ range (n + 1), α k := by
  have hh := halfRange_h_pos hγ hφ n
  have hh1 := halfRange_h_pos hγ hφ (n + 1)
  have hid := halfRange_identity hγ (φ (n + 1) * φ n)
  -- the three terms
  have t1 : 𝔅 (φ (n + 1) * φ n) 1 = 0 := by
    rw [← halfRangeForm_eq_one]; exact hφ.2.2 _ _ (by omega)
  have t2 : 𝔅 (X ^ 2 * (φ (n + 1) * φ n)) 1 =
      (α (n + 1) + α n) * 𝔅 (φ (n + 1)) (φ (n + 1)) := by
    rw [show X ^ 2 * (φ (n + 1) * φ n) = (X * φ (n + 1)) * (X * φ n) by ring,
      ← halfRangeForm_eq_one, halfRange_X_mul hγ hφ n, map_add, map_add, ← smul_eq_C_mul,
      ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have a1 : 𝔅 (X * φ (n + 1)) (φ (n + 1)) = α (n + 1) * 𝔅 (φ (n + 1)) (φ (n + 1)) := by
      simp only [threeTermAlpha]; field_simp
    have a2 : 𝔅 (X * φ (n + 1)) (φ n) = 𝔅 (φ (n + 1)) (φ (n + 1)) := by
      rw [halfRangeForm_X, halfRangeForm_comm, halfRange_X_mul_succ hγ hφ]
    have a3 : β n * 𝔅 (X * φ (n + 1)) (φ (n - 1)) = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [threeTermBeta]
      · rw [halfRangeForm_X, halfRangeForm_comm, hφ.apply_eq_zero_of_natDegree_lt, mul_zero]
        rw [(halfRange_X_mul_monic hγ hφ (n - 1)).2]; omega
    rw [a1, a2, a3]; ring
  have t3 : 𝔅 (X * derivative (φ (n + 1) * φ n)) 1 =
      (∑ k ∈ range (n + 1), α k) * 𝔅 (φ n) (φ n) := by
    rw [derivative_mul, show X * (derivative (φ (n + 1)) * φ n + φ (n + 1) * derivative (φ n)) =
      (X * derivative (φ (n + 1))) * φ n + φ (n + 1) * (X * derivative (φ n)) by ring,
      map_add, LinearMap.add_apply, ← halfRangeForm_eq_one, ← halfRangeForm_eq_one]
    have b2 : 𝔅 (φ (n + 1)) (X * derivative (φ n)) = 0 := by
      rw [halfRangeForm_comm]
      refine hφ.apply_eq_zero_of_natDegree_lt ?_
      exact ((natDegree_X_mul_derivative_le _).trans (hφ.2.1 n).le).trans_lt (by omega)
    set q := X * derivative (φ (n + 1)) - C ((n : ℝ) + 1) * φ (n + 1)
    have hq : q.natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have hN' : n + 1 ≤ N := by exact_mod_cast hN
      rcases hN'.eq_or_lt with rfl | hlt
      · simp only [q, coeff_sub, coeff_X_mul_derivative, coeff_C_mul, hφ.coeff_self]
        push_cast; ring
      · simp only [q, coeff_sub, coeff_C_mul, hφ.coeff_eq_zero hlt, mul_zero, sub_zero]
        exact coeff_eq_zero_of_natDegree_lt
          (((natDegree_X_mul_derivative_le _).trans (hφ.2.1 (n + 1)).le).trans_lt hlt)
    have b1 : 𝔅 (X * derivative (φ (n + 1))) (φ n) =
        (∑ k ∈ range (n + 1), α k) * 𝔅 (φ n) (φ n) := by
      have e : X * derivative (φ (n + 1)) = q + C ((n : ℝ) + 1) * φ (n + 1) := by simp [q]
      rw [e, map_add, LinearMap.add_apply, apply_C_mul_left, hφ.2.2 _ _ (by omega), mul_zero,
        add_zero, hφ.apply_eq_coeff_mul hq]
      simp only [q, coeff_sub, coeff_X_mul_derivative, coeff_C_mul, halfRange_coeff_succ hγ hφ]
      ring
    rw [b1, b2, add_zero]
  rw [t1, t2, t3] at hid
  have hb : β (n + 1) * 𝔅 (φ n) (φ n) = 𝔅 (φ (n + 1)) (φ (n + 1)) := by
    simp only [threeTermBeta]; field_simp
  have : 𝔅 (φ n) (φ n) * (∑ k ∈ range (n + 1), α k - 2 * β (n + 1) * (α (n + 1) + α n)) = 0 := by
    linear_combination hid - 2 * (α (n + 1) + α n) * hb
  have h2 := (mul_eq_zero.1 this).resolve_left hh.ne'
  linarith

/-- **Ball's second relation** `αₙ α_{n−1} βₙ = ((n + γ/2)/2 − βₙ)² − γ²/16` (at `n = 0` both
sides vanish, `β₀ = 0`). -/
theorem halfRange_rec_two (n : ℕ) :
    α n * α (n - 1) * β n = (((n : ℝ) + γ / 2) / 2 - β n) ^ 2 - γ ^ 2 / 16 := by
  induction n with
  | zero => simp [threeTermBeta]; ring
  | succ n ih =>
    have r1 := halfRange_rec_one hγ hφ n
    have f1 := halfRange_freud hγ hφ n
    have f0 : 2 * β n * (α n + α (n - 1)) = ∑ k ∈ range n, α k := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [threeTermBeta]
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        have := halfRange_freud hγ hφ k
        rw [add_comm (α (k + 1))] at this ⊢
        linarith [this]
    have d : 2 * β (n + 1) * (α (n + 1) + α n) - 2 * β n * (α n + α (n - 1)) = α n := by
      rw [f1, f0, sum_range_succ]; ring
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination ih + (1 / 2 - β (n + 1) + β n) * r1 + α n / 2 * d

end Recurrence

/-- **[BDeSS05, §6, (rec_half), (rec1), (rec2)]**, after Ball: a monic orthogonal half-range family
satisfies `φ_{n+1} = (x − αₙ)φₙ − βₙφ_{n−1}`, `φ₁ = (x − α₀)φ₀`, with `β₀ = 0`,
`α₀ = Γ(γ/2 + 1)/Γ((γ + 1)/2)`, `βₙ + β_{n−1} + α_{n−1}² = (2n − 1 + γ)/2` and
`αₙα_{n−1}βₙ = ((n + γ/2)/2 − βₙ)² − γ²/16` for `n ≥ 1`. -/
theorem halfRange_rec_half (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    ∃ α β : ℕ → ℝ, β 0 = 0 ∧ α 0 = Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2) ∧
      φ 1 = (X - C (α 0)) * φ 0 ∧
      (∀ n, φ (n + 2) = (X - C (α (n + 1))) * φ (n + 1) - C (β (n + 1)) * φ n) ∧
      (∀ n : ℕ, 1 ≤ n → β n + β (n - 1) + α (n - 1) ^ 2 = (2 * (n : ℝ) - 1 + γ) / 2) ∧
      ∀ n : ℕ, 1 ≤ n →
        α n * α (n - 1) * β n = (((n : ℝ) + γ / 2) / 2 - β n) ^ 2 - γ ^ 2 / 16 := by
  have hφ := isMonicOrthogonal_halfRange hγ hmon hdeg horth
  refine ⟨threeTermAlpha (halfRangeForm hγ) φ, threeTermBeta (halfRangeForm hγ) φ, rfl, ?_, ?_,
    fun n => ?_, fun n hn => ?_, fun n _ => halfRange_rec_two hγ hφ n⟩
  · have h0 : halfRangeForm hγ 1 1 = Real.Gamma ((γ + 1) / 2) / 2 := by
      have := halfRangeForm_X_pow hγ 0
      simpa using this
    have h1 : halfRangeForm hγ X 1 = Real.Gamma (γ / 2 + 1) / 2 := by
      have := halfRangeForm_X_pow hγ 1
      rw [pow_one] at this
      rw [this]; congr 2; push_cast; ring
    have hg : 0 < Real.Gamma ((γ + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    simp only [threeTermAlpha, hφ.eq_one_zero, mul_one]
    rw [h1, h0]
    field_simp
  · have h := halfRange_threeTerm hγ hφ 0
    simpa [threeTermBeta] using h
  · simpa using halfRange_threeTerm hγ hφ (n + 1)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have := halfRange_rec_one hγ hφ k
    push_cast
    linarith

end ClassicalAnalysis

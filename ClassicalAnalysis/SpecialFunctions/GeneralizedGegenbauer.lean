/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.JacobiPolynomialLine
public import ClassicalAnalysis.SpecialFunctions.OrthogonalPolynomials

/-!
# Weighted forms on `[−1, 1]` and the generalized Gegenbauer polynomials

Clifford-free.

* `weightForm hw` — the form `B_w(p, q) = ∫_{−1}^{1} w(x) p(x) q(x) dx` of a weight `w` integrable
  on `[−1, 1]`; symmetric, with `B_w(Xp, q) = B_w(p, Xq)`, and positive definite when `w > 0` on
  `(−1, 1)` off `0` (`weightForm_pos`).  Monic orthogonal families for it are unique
  (`IsMonicOrthogonal.eq_of_isMonicOrthogonal`).
* `jacobiP_eval_eq_sum_sub_one`, `jacobiP_eval_eq_sum_ascPochhammer`,
  `jacobiP_eval_eq_sum_Gamma` — **the Jacobi polynomials in powers of `(x − 1)/2`**:
  `P_n^{(a,b)}(x) = ∑_{r ≤ n} C(n + a, n − r) C(n + a + b + r, r) ((x − 1)/2)^r
  = ∑_{r ≤ n} C(n, r) (n + a + b + 1)_r (a + r + 1)_{n−r}/n! ((x − 1)/2)^r`, and with Gamma
  functions `Γ(a + n + 1)/(n! Γ(a + b + n + 1)) ∑ C(n, r) Γ(a + b + n + r + 1)/Γ(a + r + 1)
  ((x − 1)/2)^r` for `a > −1`, `a + b + n + 1 > 0`; from the explicit sum by
  `(x + 1)/2 = 1 + (x − 1)/2`, `C(N, M) C(M, K) = C(N, K) C(N − K, M − K)` and Chu–Vandermonde.
* `generalizedGegenbauer α γ n` — **the generalized Gegenbauer polynomials** `S_n^{(α,γ)}` of
  Belmehdi (2001), by the recurrence `S_{n+2} = x S_{n+1} − κ_{n+1} S_n`, `S_0 = 1`, `S_1 = x`,
  `κ_{n+1} = (n + 1 + δₙ)(n + 1 + 2α + δₙ)/(4(n + 1 + α + γ)(n + 2 + α + γ))`,
  `δₙ = (2γ + 1)(1 + (−1)ⁿ)/2`; for `α, γ > −1`, `α + γ + 1 ≠ 0`:
  their **Jacobi forms** `S_{2n} = n!/(n + α + γ + 1)_n P_n^{(α,γ)}(2x² − 1)`,
  `S_{2n+1} = n!/(n + α + γ + 2)_n x P_n^{(α,γ+1)}(2x² − 1)` (`generalizedGegenbauer_two_mul`,
  `generalizedGegenbauer_two_mul_add_one`), and **their orthogonality** on `[−1, 1]` for
  `(1 − x²)^α |x|^{2γ+1}` (`isMonicOrthogonal_generalizedGegenbauer`).  The proof: the Jacobi forms
  are monic and orthogonal (`u = x²`, `t = 2u − 1` turn the integrals into Jacobi ones), hence satisfy
  a three-term recurrence; its first coefficient vanishes by parity, and the second is read off the
  values at `1`, `(α + 1)_n/(n + α + γ + 1)_n` and `(α + 1)_n/(n + α + γ + 2)_n`.  At
  `γ = m/2 − 1`, `S₂, …, S₅` are [BDeSS04d, §6]'s list `G₂, …, G₅`
  (`generalizedGegenbauer_half_sub_one_two`–`…_five`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Set MeasureTheory

namespace ClassicalAnalysis

/-! ### The form of a weight on `[−1, 1]` -/

section WeightForm

variable {w : ℝ → ℝ}

theorem intervalIntegrable_weightFn_mul_eval (hw : IntervalIntegrable w volume (-1) 1) (p : ℝ[X]) :
    IntervalIntegrable (fun x => w x * p.eval x) volume (-1) 1 :=
  hw.mul_continuousOn p.continuous.continuousOn

/-- **The form of a weight** `B_w(p, q) = ∫_{−1}^{1} w(x) p(x) q(x) dx`, `w` integrable on
`[−1, 1]`. -/
def weightForm (hw : IntervalIntegrable w volume (-1) 1) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ∫ x in (-1 : ℝ)..1, w x * (p * q).eval x)
    (fun p₁ p₂ q => by
      rw [← intervalIntegral.integral_add (intervalIntegrable_weightFn_mul_eval hw _)
        (intervalIntegrable_weightFn_mul_eval hw _)]
      congr 1; funext x; simp only [add_mul, eval_add]; ring)
    (fun c p q => by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      congr 1; funext x; simp only [smul_mul_assoc, eval_smul, smul_eq_mul]; ring)
    (fun p q₁ q₂ => by
      rw [← intervalIntegral.integral_add (intervalIntegrable_weightFn_mul_eval hw _)
        (intervalIntegrable_weightFn_mul_eval hw _)]
      congr 1; funext x; simp only [mul_add, eval_add])
    (fun c p q => by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      congr 1; funext x; simp only [mul_smul_comm, eval_smul, smul_eq_mul]; ring)

theorem weightForm_apply (hw : IntervalIntegrable w volume (-1) 1) (p q : ℝ[X]) :
    weightForm hw p q = ∫ x in (-1 : ℝ)..1, w x * p.eval x * q.eval x := by
  simp only [weightForm, LinearMap.mk₂_apply, eval_mul, mul_assoc]

theorem weightForm_comm (hw : IntervalIntegrable w volume (-1) 1) (p q : ℝ[X]) :
    weightForm hw p q = weightForm hw q p := by
  simp only [weightForm, LinearMap.mk₂_apply, mul_comm p q]

private theorem weightForm_X (hw : IntervalIntegrable w volume (-1) 1) (p q : ℝ[X]) :
    weightForm hw (X * p) q = weightForm hw p (X * q) := by
  simp only [weightForm, LinearMap.mk₂_apply]
  rw [show X * p * q = p * (X * q) by ring]

/-- Weights equal on `(−1, 1)` give the same form. -/
theorem weightForm_congr {w' : ℝ → ℝ} (hw : IntervalIntegrable w volume (-1) 1)
    (hw' : IntervalIntegrable w' volume (-1) 1) (h : ∀ x ∈ Ioo (-1 : ℝ) 1, w x = w' x) :
    weightForm hw = weightForm hw' := by
  refine LinearMap.ext₂ fun p q => ?_
  simp only [weightForm, LinearMap.mk₂_apply]
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [h x hx]

/-- **The form is positive definite** when `w ≥ 0` on `(−1, 1)` and `w > 0` there off `0`. -/
theorem weightForm_pos (hw : IntervalIntegrable w volume (-1) 1)
    (hnn : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ w x) (hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 → 0 < w x)
    {p : ℝ[X]} (hp : p ≠ 0) : 0 < weightForm hw p p := by
  rw [weightForm_apply, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have hfi : IntegrableOn (fun x => w x * p.eval x * p.eval x) (Ioo (-1) 1) := by
    have h := (intervalIntegrable_weightFn_mul_eval hw (p * p)).1
    refine (h.mono_set Ioo_subset_Ioc_self).congr_fun (fun x _ => ?_) measurableSet_Ioo
    simp only [eval_mul]; ring
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
      have := mul_nonneg (hnn x hx) (mul_self_nonneg (p.eval x))
      simpa [mul_assoc] using this) hfi]
  have hfin : (insert (0 : ℝ) (p.rootSet ℝ)).Finite := (p.rootSet_finite ℝ).insert 0
  have hsub : Ioo (-1 : ℝ) 1 \ insert 0 (p.rootSet ℝ) ⊆
      Function.support (fun x => w x * p.eval x * p.eval x) ∩ Ioo (-1) 1 := by
    intro x ⟨hx, hxr⟩
    have hx0 : x ≠ 0 := fun h => hxr (Or.inl h)
    have hev : p.eval x ≠ 0 := fun h => hxr (Or.inr ((mem_rootSet_of_ne hp).2 (by simpa using h)))
    exact ⟨mul_ne_zero (mul_ne_zero (hpos x hx hx0).ne' hev) hev, hx⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [measure_sdiff_null (hfin.measure_zero volume), Real.volume_Ioo]
  norm_num

end WeightForm

variable {B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℕ → ℝ[X]}

/-- **Monic orthogonal families are unique** for a symmetric positive definite form. -/
theorem IsMonicOrthogonal.eq_of_isMonicOrthogonal (hφ : IsMonicOrthogonal B φ)
    (hψ : IsMonicOrthogonal B ψ) (hsymm : ∀ p q, B p q = B q p)
    (hpos : ∀ p, p ≠ 0 → 0 < B p p) : φ = ψ := by
  funext n
  rcases n with _ | N
  · rw [hφ.eq_one_zero, hψ.eq_one_zero]
  rw [← sub_eq_zero]
  have hdeg : (φ (N + 1) - ψ (N + 1)).natDegree ≤ N := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk' : N + 1 ≤ k := by exact_mod_cast hk
    rcases hk'.eq_or_lt with rfl | hlt
    · rw [coeff_sub, hφ.coeff_self, hψ.coeff_self, sub_self]
    · rw [coeff_sub, hφ.coeff_eq_zero hlt, hψ.coeff_eq_zero hlt, sub_self]
  refine hφ.eq_zero_of_forall_apply hpos hdeg fun k hk => ?_
  rw [map_sub, LinearMap.sub_apply, hφ.2.2 (N + 1) k (by omega), hsymm (ψ (N + 1)),
    hψ.apply_eq_zero_of_natDegree_lt (by rw [hφ.2.1 k]; omega), sub_self]

/-! ### The Jacobi polynomials in powers of `(x − 1)/2` -/

/-- `∑_{i+j=n} C(n + a, i) C(n + b, j) (X + 1)^i X^j = ∑_{r ≤ n} C(n + a, n − r) C(n + a + b + r, r) X^r`. -/
private theorem sum_jacobiHom_X_add_one (n : ℕ) (a b : ℝ) :
    ∑ q ∈ antidiagonal n, C (Ring.choose ((n : ℝ) + a) q.1 * Ring.choose ((n : ℝ) + b) q.2) *
        ((X + 1) ^ q.1 * X ^ q.2) =
      ∑ r ∈ range (n + 1), C (Ring.choose ((n : ℝ) + a) (n - r) *
        Ring.choose ((n : ℝ) + a + b + r) r) * X ^ r := by
  ext k
  rw [finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (n + 1)) k]
  have hL : ∀ q ∈ antidiagonal n, (C (Ring.choose ((n : ℝ) + a) q.1 *
      Ring.choose ((n : ℝ) + b) q.2) * ((X + 1) ^ q.1 * X ^ q.2)).coeff k =
        Ring.choose ((n : ℝ) + a) q.1 * Ring.choose ((n : ℝ) + b) q.2 *
          (if q.2 ≤ k then ((q.1.choose (k - q.2) : ℕ) : ℝ) else 0) := fun q _ => by
    rw [coeff_C_mul, coeff_mul_X_pow']
    split_ifs <;> simp [coeff_X_add_one_pow]
  rw [Finset.sum_congr rfl hL, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j i => Ring.choose ((n : ℝ) + a) i *
    Ring.choose ((n : ℝ) + b) j * (if j ≤ k then ((i.choose (k - j) : ℕ) : ℝ) else 0))]
  rcases le_or_gt k n with hkn | hkn
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))]
    have hterm : ∀ j ∈ range n.succ, Ring.choose ((n : ℝ) + a) (n - j) *
        Ring.choose ((n : ℝ) + b) j *
          (if j ≤ k then (((n - j).choose (k - j) : ℕ) : ℝ) else 0) =
        if j ≤ k then Ring.choose ((n : ℝ) + a) (n - k) *
          (Ring.choose ((a + k : ℝ)) (k - j) * Ring.choose ((n : ℝ) + b) j) else 0 := by
      intro j hj
      split_ifs with hjk
      · have h := Ring.choose_smul_choose ((n : ℝ) + a) (show n - k ≤ n - j by omega)
        rw [nsmul_eq_mul, show n - j - (n - k) = k - j by omega,
          Nat.cast_sub hkn, show (n : ℝ) + a - (n - k) = a + k by ring] at h
        rw [show (n - j).choose (k - j) = (n - j).choose (n - k) by
          rw [Nat.choose_symm_of_eq_add]; omega]
        linear_combination Ring.choose ((n : ℝ) + b) j * h
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilter : (range n.succ).filter (· ≤ k) = range (k + 1) := by
      ext j; simp; omega
    rw [hfilter, ← Finset.mul_sum]
    congr 1
    have hv := Ring.add_choose_eq (r := (a + k : ℝ)) (s := (n : ℝ) + b) k (Commute.all _ _)
    rw [show (a + k : ℝ) + ((n : ℝ) + b) = (n : ℝ) + a + b + k by ring,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Ring.choose (a + k : ℝ) i *
        Ring.choose ((n : ℝ) + b) j)] at hv
    rw [hv, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := by simp at hj; omega
    rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hin : i ≤ n := by simp at hi; omega
    split_ifs with hj
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · rw [mul_zero]

/-- **The Jacobi polynomials in powers of `(x − 1)/2`**:
`P_n^{(a,b)}(x) = ∑_{r ≤ n} C(n + a, n − r) C(n + a + b + r, r) ((x − 1)/2)^r`. -/
theorem jacobiP_eval_eq_sum_sub_one (n : ℕ) (a b x : ℝ) :
    (jacobiP n a b).eval x = ∑ r ∈ range (n + 1), Ring.choose ((n : ℝ) + a) (n - r) *
      Ring.choose ((n : ℝ) + a + b + r) r * ((x - 1) / 2) ^ r := by
  have h := congrArg (eval ((x - 1) / 2)) (sum_jacobiHom_X_add_one n a b)
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one] at h
  rw [jacobiP_eval, ← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show (x - 1) / 2 + 1 = (x + 1) / 2 by ring]
  ring

/-- `C(n + a, n − r) C(n + a + b + r, r) = C(n, r) (n + a + b + 1)_r (a + r + 1)_{n−r}/n!`. -/
private theorem ringChoose_mul_ringChoose_eq_ascPochhammer {n r : ℕ} (hr : r ≤ n) (a b : ℝ) :
    Ring.choose ((n : ℝ) + a) (n - r) * Ring.choose ((n : ℝ) + a + b + r) r =
      (n.choose r : ℝ) * (ascPochhammer ℝ r).eval ((n : ℝ) + a + b + 1) *
        (ascPochhammer ℝ (n - r)).eval (a + r + 1) / n.factorial := by
  have h1 := ringChoose_mul_factorial ((n : ℝ) + a) (n - r)
  have h2 := ringChoose_mul_factorial ((n : ℝ) + a + b + r) r
  rw [descPochhammer_eval_eq_ascPochhammer, Nat.cast_sub hr,
    show (n : ℝ) + a - (n - r) + 1 = a + r + 1 by ring] at h1
  rw [descPochhammer_eval_eq_ascPochhammer,
    show (n : ℝ) + a + b + r - r + 1 = n + a + b + 1 by ring] at h2
  have hc : (n.choose r : ℝ) * r.factorial * (n - r).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hfr : (r.factorial : ℝ) ≠ 0 := by positivity
  have hfnr : ((n - r).factorial : ℝ) ≠ 0 := by positivity
  have hcr : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  rw [← h1, ← h2, ← hc]
  field_simp

/-- **The Jacobi polynomials in powers of `(x − 1)/2`, with Pochhammer symbols**:
`P_n^{(a,b)}(x) = ∑_{r ≤ n} C(n, r) (n + a + b + 1)_r (a + r + 1)_{n−r}/n! ((x − 1)/2)^r`. -/
theorem jacobiP_eval_eq_sum_ascPochhammer (n : ℕ) (a b x : ℝ) :
    (jacobiP n a b).eval x = ∑ r ∈ range (n + 1), (n.choose r : ℝ) *
      (ascPochhammer ℝ r).eval ((n : ℝ) + a + b + 1) * (ascPochhammer ℝ (n - r)).eval (a + r + 1) /
        n.factorial * ((x - 1) / 2) ^ r := by
  rw [jacobiP_eval_eq_sum_sub_one]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [ringChoose_mul_ringChoose_eq_ascPochhammer (by simp at hr; omega)]

/-- **The Jacobi polynomials in powers of `(x − 1)/2`, with Gamma functions**, for `a > −1` and
`a + b + n + 1 > 0`: `P_n^{(a,b)}(x) = Γ(a + n + 1)/(n! Γ(a + b + n + 1))
∑_{r ≤ n} C(n, r) Γ(a + b + n + r + 1)/Γ(a + r + 1) ((x − 1)/2)^r`. -/
theorem jacobiP_eval_eq_sum_Gamma (n : ℕ) {a b : ℝ} (ha : -1 < a) (hab : 0 < a + b + n + 1)
    (x : ℝ) :
    (jacobiP n a b).eval x = Real.Gamma (a + n + 1) / (n.factorial * Real.Gamma (a + b + n + 1)) *
      ∑ r ∈ range (n + 1), (n.choose r : ℝ) * (Real.Gamma (a + b + n + r + 1) /
        Real.Gamma (a + r + 1)) * ((x - 1) / 2) ^ r := by
  rw [jacobiP_eval_eq_sum_ascPochhammer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := by simp at hr; omega
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have e1 := Gamma_add_nat_eq_mul_ascPochhammer (y := a + r + 1) (n := n - r)
    (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  rw [Nat.cast_sub hrn, show a + r + 1 + (n - r) = a + n + 1 by ring] at e1
  have e2 := Gamma_add_nat_eq_mul_ascPochhammer (y := a + b + n + 1) (n := r)
    (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  rw [show a + b + n + 1 + r = a + b + n + r + 1 by ring] at e2
  have hG1 : Real.Gamma (a + r + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (a + b + n + 1) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [e1, e2, show (n : ℝ) + a + b + 1 = a + b + n + 1 by ring]
  field_simp


/-! ### Even and odd integrands on `[−1, 1]` -/

/-- An even function integrable on `(0, 1)` is integrable on `[−1, 1]`, with twice the integral. -/
private theorem intervalIntegral_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x)
    (hi : IntegrableOn f (Ioo 0 1)) :
    IntervalIntegrable f volume (-1) 1 ∧ ∫ x in (-1 : ℝ)..1, f x = 2 * ∫ x in Ioo (0 : ℝ) 1, f x := by
  have h01 : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  have hfun : (fun x => f (-x)) = f := funext hf
  have h10 : IntervalIntegrable f volume (-1) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := f) (a := 0) (b := 1)).1 h01
    rw [hfun, neg_zero] at this
    exact this.symm
  refine ⟨h10.trans h01, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h10 h01]
  have hneg : ∫ x in (-1 : ℝ)..0, f x = ∫ x in (0 : ℝ)..1, f x := by
    have := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0) f
    rw [hfun, neg_zero, neg_neg] at this
    exact this
  rw [hneg, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  ring

/-- An odd function has integral `0` over `[−1, 1]`. -/
private theorem intervalIntegral_neg_one_one_eq_zero_of_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) :
    ∫ x in (-1 : ℝ)..1, f x = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [hf, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-! ### The generalized Gegenbauer weight and the substitution `t = 2x² − 1` -/

/-- **The generalized Gegenbauer weight** `(1 − x²)^α |x|^{2γ+1}`. -/
def ggWeight (α γ x : ℝ) : ℝ := (1 - x ^ 2) ^ α * |x| ^ (2 * γ + 1)

private theorem ggWeight_neg (α γ x : ℝ) : ggWeight α γ (-x) = ggWeight α γ x := by
  rw [ggWeight, ggWeight, neg_sq, abs_neg]

private theorem ggWeight_nonneg (α γ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 ≤ ggWeight α γ x := by
  have : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  unfold ggWeight
  positivity

private theorem ggWeight_pos (α γ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    0 < ggWeight α γ x := by
  have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact mul_pos (Real.rpow_pos_of_pos this _) (Real.rpow_pos_of_pos (abs_pos.2 hx0) _)

private theorem image_two_mul_sq_sub_one :
    (fun x : ℝ => 2 * x ^ 2 - 1) '' Set.Ioo 0 1 = Set.Ioo (-1) 1 := by
  ext t
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    constructor <;> nlinarith
  · rintro ⟨h0, h1⟩
    refine ⟨Real.sqrt ((1 + t) / 2), ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' one_pos]
      linarith
    · simp only
      rw [Real.sq_sqrt (by linarith)]
      ring

private theorem injOn_two_mul_sq_sub_one : InjOn (fun x : ℝ => 2 * x ^ 2 - 1) (Ioo 0 1) := by
  intro x hx y hy h
  have h2 : x ^ 2 = y ^ 2 := by simp only at h; linarith
  exact (pow_left_inj₀ hx.1.le hy.1.le two_ne_zero).1 h2

private theorem hasDerivWithinAt_two_mul_sq_sub_one (x : ℝ) :
    HasDerivWithinAt (fun x : ℝ => 2 * x ^ 2 - 1) (4 * x) (Ioo 0 1) x := by
  have := ((hasDerivAt_pow 2 x).const_mul 2).sub_const 1
  convert this.hasDerivWithinAt using 1
  push_cast
  ring

private theorem jacobiWeight_two_mul_sq_sub_one {α γ x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |4 * x| * ((1 - (2 * x ^ 2 - 1)) ^ α * (1 + (2 * x ^ 2 - 1)) ^ γ) =
      2 ^ (α + γ + 2) * ggWeight α γ x := by
  obtain ⟨h0, h1⟩ := hx
  have e1 : 1 - (2 * x ^ 2 - 1) = 2 * (1 - x ^ 2) := by ring
  have e2 : 1 + (2 * x ^ 2 - 1) = 2 * x ^ 2 := by ring
  have hq : 0 ≤ 1 - x ^ 2 := by nlinarith
  rw [e1, e2, Real.mul_rpow (by norm_num) hq, Real.mul_rpow (by norm_num) (by positivity),
    abs_of_pos (by positivity : (0 : ℝ) < 4 * x), ggWeight, abs_of_pos h0]
  have hx2 : (x ^ 2) ^ γ = x ^ (2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have hx3 : x ^ (2 * γ + 1) = x ^ (2 * γ) * x := Real.rpow_add_one h0.ne' _
  have h2 : (2 : ℝ) ^ (α + γ + 2) = 2 ^ α * 2 ^ γ * 4 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    norm_num
  rw [hx2, hx3, h2]
  ring

/-- **The substitution `t = 2x² − 1` on `(0, 1)`**: for `h` continuous on `[−1, 1]`,
`(1 − x²)^α x^{2γ+1} h(2x² − 1)` is integrable on `(0, 1)` and its integral is
`2^{−(α+γ+2)} ∫_{−1}^{1} (1 − t)^α (1 + t)^γ h(t) dt`. -/
private theorem ggWeight_comp_Ioo {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-1) 1)) :
    IntegrableOn (fun x => ggWeight α γ x * h (2 * x ^ 2 - 1)) (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, ggWeight α γ x * h (2 * x ^ 2 - 1) =
        2 ^ (-(α + γ + 2)) * ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ γ * h t := by
  set g : ℝ → ℝ := fun t => (1 - t) ^ α * (1 + t) ^ γ * h t with hg_def
  have hg : IntegrableOn g (Ioo (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
      (intervalIntegrable_jacobiWeight_mul hα hγ hh)
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1, |4 * x| • g (2 * x ^ 2 - 1) =
      2 ^ (α + γ + 2) * (ggWeight α γ x * h (2 * x ^ 2 - 1)) := by
    intro x hx
    simp only [g, smul_eq_mul]
    rw [← mul_assoc, jacobiWeight_two_mul_sq_sub_one hx]
    ring
  have hs : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => 2 * x ^ 2 - 1) (4 * x) (Ioo 0 1) x :=
    fun x _ => hasDerivWithinAt_two_mul_sq_sub_one x
  have hI := (integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd
    injOn_two_mul_sq_sub_one g).1 (by rw [image_two_mul_sq_sub_one]; exact hg)
  have hE := integral_image_eq_integral_abs_deriv_smul hs hd injOn_two_mul_sq_sub_one g
  rw [image_two_mul_sq_sub_one] at hE
  have hc : (2 : ℝ) ^ (α + γ + 2) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have h1 : IntegrableOn (fun x => (2 : ℝ) ^ (α + γ + 2) *
        (ggWeight α γ x * h (2 * x ^ 2 - 1))) (Ioo 0 1) := hI.congr_fun hpt hs
    refine IntegrableOn.congr_fun (h1.const_mul ((2 : ℝ) ^ (α + γ + 2))⁻¹) (fun x _ => ?_) hs
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, hE,
      setIntegral_congr_fun hs hpt, integral_const_mul, ← mul_assoc, Real.rpow_neg (by norm_num),
      inv_mul_cancel₀ hc, one_mul]

/-- **The substitution `t = 2x² − 1` on `[−1, 1]`**: for `α, γ > −1` and `h` continuous on
`[−1, 1]`, `∫_{−1}^{1} (1 − x²)^α |x|^{2γ+1} h(2x² − 1) dx =
2^{−(α+γ+1)} ∫_{−1}^{1} (1 − t)^α (1 + t)^γ h(t) dt`, the integrand on the left integrable. -/
theorem integral_ggWeight_mul_comp {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-1) 1)) :
    IntervalIntegrable (fun x => ggWeight α γ x * h (2 * x ^ 2 - 1)) volume (-1) 1 ∧
      ∫ x in (-1 : ℝ)..1, ggWeight α γ x * h (2 * x ^ 2 - 1) =
        2 ^ (-(α + γ + 1)) * ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ γ * h t := by
  obtain ⟨hi, he⟩ := ggWeight_comp_Ioo hα hγ hh
  obtain ⟨hI, hE⟩ := intervalIntegral_of_even
    (f := fun x => ggWeight α γ x * h (2 * x ^ 2 - 1))
    (fun x => by simp only [ggWeight_neg, neg_sq]) hi
  refine ⟨hI, ?_⟩
  rw [hE, he, ← mul_assoc]
  congr 1
  rw [show -(α + γ + 2) = -(α + γ + 1) + -1 by ring, Real.rpow_add (by norm_num),
    Real.rpow_neg_one]
  ring

/-- The generalized Gegenbauer weight is integrable on `[−1, 1]` for `α, γ > −1`. -/
theorem intervalIntegrable_ggWeight {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) :
    IntervalIntegrable (ggWeight α γ) volume (-1) 1 := by
  simpa using (integral_ggWeight_mul_comp hα hγ (h := fun _ => 1) continuousOn_const).1

/-! ### The generalized Gegenbauer polynomials -/

/-- `δₙ = (2γ + 1)(1 + (−1)ⁿ)/2`. -/
def ggDelta (γ : ℝ) (n : ℕ) : ℝ := (2 * γ + 1) * (1 + (-1) ^ n) / 2

/-- **The recurrence coefficient** `κ_{n+1} = (n + 1 + δₙ)(n + 1 + 2α + δₙ)/
(4(n + 1 + α + γ)(n + 2 + α + γ))`. -/
def ggKappa (α γ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1 + ggDelta γ n) * ((n : ℝ) + 1 + 2 * α + ggDelta γ n) /
    (4 * ((n : ℝ) + 1 + α + γ) * ((n : ℝ) + 2 + α + γ))

/-- **The generalized Gegenbauer polynomials** `S_n^{(α,γ)}` [Belmehdi 2001]:
`S_0 = 1`, `S_1 = x`, `S_{n+2} = x S_{n+1} − κ_{n+1} S_n`. -/
def generalizedGegenbauer (α γ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * generalizedGegenbauer α γ (n + 1) - C (ggKappa α γ n) * generalizedGegenbauer α γ n

theorem generalizedGegenbauer_zero (α γ : ℝ) : generalizedGegenbauer α γ 0 = 1 := rfl

theorem generalizedGegenbauer_one (α γ : ℝ) : generalizedGegenbauer α γ 1 = X := rfl

theorem generalizedGegenbauer_add_two (α γ : ℝ) (n : ℕ) :
    generalizedGegenbauer α γ (n + 2) =
      X * generalizedGegenbauer α γ (n + 1) - C (ggKappa α γ n) * generalizedGegenbauer α γ n :=
  rfl

private theorem natDegree_two_mul_X_sq_sub_one : (C (2 : ℝ) * X ^ 2 - 1).natDegree = 2 := by
  rw [show (C (2 : ℝ) * X ^ 2 - 1) = C 2 * X ^ 2 - C 1 by rw [C_1], natDegree_sub_C,
    natDegree_C_mul_X_pow 2 _ (by norm_num)]

private theorem leadingCoeff_two_mul_X_sq_sub_one :
    (C (2 : ℝ) * X ^ 2 - 1).leadingCoeff = 2 := by
  rw [leadingCoeff, natDegree_two_mul_X_sq_sub_one]
  simp [coeff_one]

private theorem eval_two_mul_X_sq_sub_one (x : ℝ) :
    (C (2 : ℝ) * X ^ 2 - 1).eval x = 2 * x ^ 2 - 1 := by
  simp

/-- The normalizing constant `n!/(n + α + γ + 1)_n` of `S_{2n}`. -/
private def ggEvenConst (α γ : ℝ) (n : ℕ) : ℝ :=
  n.factorial / (ascPochhammer ℝ n).eval ((n : ℝ) + α + γ + 1)

/-- The normalizing constant `n!/(n + α + γ + 2)_n` of `S_{2n+1}`. -/
private def ggOddConst (α γ : ℝ) (n : ℕ) : ℝ :=
  n.factorial / (ascPochhammer ℝ n).eval ((n : ℝ) + α + γ + 2)

/-- The Jacobi form of `S_{2n}`: `n!/(n + α + γ + 1)_n P_n^{(α,γ)}(2x² − 1)`. -/
private def ggJacobiEven (α γ : ℝ) (n : ℕ) : ℝ[X] :=
  C (ggEvenConst α γ n) * (jacobiP n α γ).comp (C 2 * X ^ 2 - 1)

/-- The Jacobi form of `S_{2n+1}`: `n!/(n + α + γ + 2)_n x P_n^{(α,γ+1)}(2x² − 1)`. -/
private def ggJacobiOdd (α γ : ℝ) (n : ℕ) : ℝ[X] :=
  C (ggOddConst α γ n) * (X * (jacobiP n α (γ + 1)).comp (C 2 * X ^ 2 - 1))

/-- The Jacobi forms as one family. -/
private def ggJacobi (α γ : ℝ) (n : ℕ) : ℝ[X] :=
  if n % 2 = 0 then ggJacobiEven α γ (n / 2) else ggJacobiOdd α γ (n / 2)

private theorem ggJacobi_two_mul (α γ : ℝ) (n : ℕ) : ggJacobi α γ (2 * n) = ggJacobiEven α γ n := by
  rw [ggJacobi, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show 2 * n / 2 = n by omega]

private theorem ggJacobi_two_mul_add_one (α γ : ℝ) (n : ℕ) :
    ggJacobi α γ (2 * n + 1) = ggJacobiOdd α γ n := by
  rw [ggJacobi, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    show (2 * n + 1) / 2 = n by omega]

/-- `(jacobiP n a b).comp (2X² − 1)` has degree `≤ 2n` and coefficient `(a + b + n + 1)_n/n!`
at `X^{2n}`. -/
private theorem jacobiP_comp_coeff (n : ℕ) (a b : ℝ) :
    ((jacobiP n a b).comp (C 2 * X ^ 2 - 1)).natDegree ≤ 2 * n ∧
      ((jacobiP n a b).comp (C 2 * X ^ 2 - 1)).coeff (2 * n) =
        (ascPochhammer ℝ n).eval (a + b + n + 1) / n.factorial := by
  have hdeg : ((jacobiP n a b).comp (C 2 * X ^ 2 - 1)).natDegree ≤ 2 * n := by
    rw [natDegree_comp, natDegree_two_mul_X_sq_sub_one]
    have := natDegree_jacobiP_le n a b
    nlinarith
  refine ⟨hdeg, ?_⟩
  rcases (natDegree_jacobiP_le n a b).eq_or_lt with hn | hn
  · have h := coeff_comp_degree_mul_degree (p := jacobiP n a b)
      (q := C (2 : ℝ) * X ^ 2 - 1) (by rw [natDegree_two_mul_X_sq_sub_one]; norm_num)
    rw [natDegree_two_mul_X_sq_sub_one, hn, leadingCoeff, hn, leadingCoeff_two_mul_X_sq_sub_one,
      coeff_jacobiP_self_eq_ascPochhammer] at h
    rw [mul_comm 2 n, h]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  · have hc : (jacobiP n a b).coeff n = 0 := coeff_eq_zero_of_natDegree_lt hn
    rw [coeff_jacobiP_self_eq_ascPochhammer] at hc
    have hz : (ascPochhammer ℝ n).eval (a + b + n + 1) = 0 := by
      have hf : (2 : ℝ) ^ n * n.factorial ≠ 0 := by positivity
      exact (div_eq_zero_iff.1 hc).resolve_right hf
    rw [hz, zero_div]
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [natDegree_comp, natDegree_two_mul_X_sq_sub_one]
    omega

variable {α γ : ℝ}

/-- `S_{2n}` in Jacobi form is monic of degree `2n`, for `α, γ > −1`. -/
private theorem ggJacobiEven_monic (hα : -1 < α) (hγ : -1 < γ) (n : ℕ) :
    (ggJacobiEven α γ n).Monic ∧ (ggJacobiEven α γ n).natDegree = 2 * n := by
  obtain ⟨hdeg, hcoeff⟩ := jacobiP_comp_coeff n α γ
  have hpos : 0 < (ascPochhammer ℝ n).eval ((n : ℝ) + α + γ + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact ascPochhammer_pos n _ (by linarith)
  have hc : (ggJacobiEven α γ n).coeff (2 * n) = 1 := by
    rw [ggJacobiEven, coeff_C_mul, hcoeff, ggEvenConst,
      show α + γ + (n : ℝ) + 1 = n + α + γ + 1 by ring]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hd : (ggJacobiEven α γ n).natDegree ≤ 2 * n :=
    (natDegree_C_mul_le _ _).trans hdeg
  have hm := monic_of_natDegree_le_of_coeff_eq_one (2 * n) hd hc
  exact ⟨hm, natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; norm_num)⟩

/-- `S_{2n+1}` in Jacobi form is monic of degree `2n + 1`, for `α, γ > −1`. -/
private theorem ggJacobiOdd_monic (hα : -1 < α) (hγ : -1 < γ) (n : ℕ) :
    (ggJacobiOdd α γ n).Monic ∧ (ggJacobiOdd α γ n).natDegree = 2 * n + 1 := by
  obtain ⟨hdeg, hcoeff⟩ := jacobiP_comp_coeff n α (γ + 1)
  have hpos : 0 < (ascPochhammer ℝ n).eval ((n : ℝ) + α + γ + 2) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact ascPochhammer_pos n _ (by linarith)
  have hc : (ggJacobiOdd α γ n).coeff (2 * n + 1) = 1 := by
    rw [ggJacobiOdd, coeff_C_mul, coeff_X_mul, hcoeff, ggOddConst,
      show α + (γ + 1) + (n : ℝ) + 1 = n + α + γ + 2 by ring]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hd : (ggJacobiOdd α γ n).natDegree ≤ 2 * n + 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
    rw [natDegree_X]
    omega
  have hm := monic_of_natDegree_le_of_coeff_eq_one (2 * n + 1) hd hc
  exact ⟨hm, natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; norm_num)⟩

private theorem ggJacobi_monic (hα : -1 < α) (hγ : -1 < γ) (n : ℕ) :
    (ggJacobi α γ n).Monic ∧ (ggJacobi α γ n).natDegree = n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ggJacobi_two_mul]; exact ggJacobiEven_monic hα hγ k
  · rw [ggJacobi_two_mul_add_one]; exact ggJacobiOdd_monic hα hγ k

private theorem ggJacobiEven_eval (n : ℕ) (x : ℝ) :
    (ggJacobiEven α γ n).eval x = ggEvenConst α γ n * (jacobiP n α γ).eval (2 * x ^ 2 - 1) := by
  rw [ggJacobiEven, eval_mul, eval_C, eval_comp, eval_two_mul_X_sq_sub_one]

private theorem ggJacobiOdd_eval (n : ℕ) (x : ℝ) :
    (ggJacobiOdd α γ n).eval x =
      ggOddConst α γ n * (x * (jacobiP n α (γ + 1)).eval (2 * x ^ 2 - 1)) := by
  rw [ggJacobiOdd, eval_mul, eval_C, eval_mul, eval_X, eval_comp, eval_two_mul_X_sq_sub_one]

/-- **Parity**: `S_n(−x) = (−1)ⁿ S_n(x)` for the Jacobi forms. -/
private theorem ggJacobi_eval_neg (n : ℕ) (x : ℝ) :
    (ggJacobi α γ n).eval (-x) = (-1) ^ n * (ggJacobi α γ n).eval x := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ggJacobi_two_mul, ggJacobiEven_eval, ggJacobiEven_eval, neg_sq,
      Even.neg_one_pow ⟨k, two_mul k⟩, one_mul]
  · rw [ggJacobi_two_mul_add_one, ggJacobiOdd_eval, ggJacobiOdd_eval, neg_sq,
      Odd.neg_one_pow ⟨k, rfl⟩]
    ring

/-- The weighted form of the generalized Gegenbauer weight. -/
def ggForm (hα : -1 < α) (hγ : -1 < γ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  weightForm (intervalIntegrable_ggWeight hα hγ)

theorem ggForm_comm (hα : -1 < α) (hγ : -1 < γ) (p q : ℝ[X]) :
    ggForm hα hγ p q = ggForm hα hγ q p :=
  weightForm_comm _ p q

private theorem ggForm_pos (hα : -1 < α) (hγ : -1 < γ) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < ggForm hα hγ p p :=
  weightForm_pos _ (fun _ hx => ggWeight_nonneg α γ hx) (fun _ hx hx0 => ggWeight_pos α γ hx hx0) hp

/-- **The Jacobi forms are orthogonal** for `(1 − x²)^α |x|^{2γ+1}` on `[−1, 1]`. -/
private theorem ggForm_ggJacobi (hα : -1 < α) (hγ : -1 < γ) {n k : ℕ} (hnk : n ≠ k) :
    ggForm hα hγ (ggJacobi α γ n) (ggJacobi α γ k) = 0 := by
  rw [ggForm, weightForm_apply]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n <;> obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · -- even, even
    have hij : i ≠ j := by omega
    simp only [ggJacobi_two_mul, ggJacobiEven_eval]
    have h := (integral_ggWeight_mul_comp hα hγ (h := fun t => ggEvenConst α γ i *
      (jacobiP i α γ).eval t * (ggEvenConst α γ j * (jacobiP j α γ).eval t))
      (by fun_prop)).2
    rw [show (fun x => ggWeight α γ x * (ggEvenConst α γ i * (jacobiP i α γ).eval (2 * x ^ 2 - 1)) *
        (ggEvenConst α γ j * (jacobiP j α γ).eval (2 * x ^ 2 - 1))) = fun x =>
          ggWeight α γ x * (ggEvenConst α γ i * (jacobiP i α γ).eval (2 * x ^ 2 - 1) *
            (ggEvenConst α γ j * (jacobiP j α γ).eval (2 * x ^ 2 - 1))) from
        funext fun x => by ring, h]
    have hj := integral_jacobiP_mul_jacobiP hα hγ i j
    rw [ite_eq_right_of_eq_false _ _ (eq_false hij)] at hj
    have : ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ γ * (ggEvenConst α γ i *
        (jacobiP i α γ).eval t * (ggEvenConst α γ j * (jacobiP j α γ).eval t)) =
          ggEvenConst α γ i * ggEvenConst α γ j * ∫ t in (-1 : ℝ)..1,
            (jacobiP i α γ).eval t * (jacobiP j α γ).eval t * ((1 - t) ^ α * (1 + t) ^ γ) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    rw [this, hj]
    ring
  · -- even, odd
    refine intervalIntegral_neg_one_one_eq_zero_of_odd fun x => ?_
    rw [ggWeight_neg, ggJacobi_eval_neg, ggJacobi_eval_neg, Even.neg_one_pow ⟨i, two_mul i⟩,
      Odd.neg_one_pow ⟨j, rfl⟩]
    ring
  · -- odd, even
    refine intervalIntegral_neg_one_one_eq_zero_of_odd fun x => ?_
    rw [ggWeight_neg, ggJacobi_eval_neg, ggJacobi_eval_neg, Even.neg_one_pow ⟨j, two_mul j⟩,
      Odd.neg_one_pow ⟨i, rfl⟩]
    ring
  · -- odd, odd
    have hij : i ≠ j := by omega
    simp only [ggJacobi_two_mul_add_one, ggJacobiOdd_eval]
    have h := (integral_ggWeight_mul_comp hα hγ (h := fun t => ggOddConst α γ i *
      ggOddConst α γ j * ((1 + t) / 2) * ((jacobiP i α (γ + 1)).eval t *
        (jacobiP j α (γ + 1)).eval t)) (by fun_prop)).2
    rw [show (fun x => ggWeight α γ x * (ggOddConst α γ i * (x * (jacobiP i α (γ + 1)).eval
        (2 * x ^ 2 - 1))) * (ggOddConst α γ j * (x * (jacobiP j α (γ + 1)).eval
          (2 * x ^ 2 - 1)))) = fun x => ggWeight α γ x * (ggOddConst α γ i * ggOddConst α γ j *
            ((1 + (2 * x ^ 2 - 1)) / 2) * ((jacobiP i α (γ + 1)).eval (2 * x ^ 2 - 1) *
              (jacobiP j α (γ + 1)).eval (2 * x ^ 2 - 1))) from funext fun x => by ring, h]
    have hj := integral_jacobiP_mul_jacobiP hα (by linarith : -1 < γ + 1) i j
    rw [ite_eq_right_of_eq_false _ _ (eq_false hij)] at hj
    have : ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ γ * (ggOddConst α γ i *
        ggOddConst α γ j * ((1 + t) / 2) * ((jacobiP i α (γ + 1)).eval t *
          (jacobiP j α (γ + 1)).eval t)) =
          ggOddConst α γ i * ggOddConst α γ j / 2 * ∫ t in (-1 : ℝ)..1,
            (jacobiP i α (γ + 1)).eval t * (jacobiP j α (γ + 1)).eval t *
              ((1 - t) ^ α * (1 + t) ^ (γ + 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [Real.rpow_add_one' (by linarith [ht.1]) (by linarith)]
      ring
    rw [this, hj]
    ring

private theorem isMonicOrthogonal_ggJacobi (hα : -1 < α) (hγ : -1 < γ) :
    IsMonicOrthogonal (ggForm hα hγ) (ggJacobi α γ) :=
  ⟨fun n => (ggJacobi_monic hα hγ n).1, fun n => (ggJacobi_monic hα hγ n).2,
    fun _ _ h => ggForm_ggJacobi hα hγ h⟩


/-! ### The values at `1` and the recurrence -/

/-- `x (x + 1)_n = (x)_n (x + n)`. -/
private theorem mul_ascPochhammer_eval_add_one (x : ℝ) (n : ℕ) :
    x * (ascPochhammer ℝ n).eval (x + 1) = (ascPochhammer ℝ n).eval x * (x + n) := by
  rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add,
    eval_X, eval_one]

/-- `C(n + α, n) n! = (α + 1)_n`. -/
private theorem ringChoose_add_self (α : ℝ) (n : ℕ) :
    Ring.choose ((n : ℝ) + α) n = (ascPochhammer ℝ n).eval (α + 1) / n.factorial := by
  have h := ringChoose_mul_factorial ((n : ℝ) + α) n
  rw [descPochhammer_eval_eq_ascPochhammer, show (n : ℝ) + α - n + 1 = α + 1 by ring] at h
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [← h]
  field_simp

private theorem ggJacobiEven_eval_one (n : ℕ) :
    (ggJacobiEven α γ n).eval 1 =
      (ascPochhammer ℝ n).eval (α + 1) / (ascPochhammer ℝ n).eval ((n : ℝ) + α + γ + 1) := by
  rw [ggJacobiEven_eval, show 2 * (1 : ℝ) ^ 2 - 1 = 1 by norm_num, jacobiP_eval_one,
    ringChoose_add_self, ggEvenConst]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem ggJacobiOdd_eval_one (n : ℕ) :
    (ggJacobiOdd α γ n).eval 1 =
      (ascPochhammer ℝ n).eval (α + 1) / (ascPochhammer ℝ n).eval ((n : ℝ) + α + γ + 2) := by
  rw [ggJacobiOdd_eval, show 2 * (1 : ℝ) ^ 2 - 1 = 1 by norm_num, jacobiP_eval_one,
    ringChoose_add_self, ggOddConst]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem ggDelta_two_mul (γ : ℝ) (k : ℕ) : ggDelta γ (2 * k) = 2 * γ + 1 := by
  rw [ggDelta, pow_mul]; norm_num

theorem ggDelta_two_mul_add_one (γ : ℝ) (k : ℕ) : ggDelta γ (2 * k + 1) = 0 := by
  rw [ggDelta, pow_succ, pow_mul]; norm_num

/-- The rational identity behind the even step of `ggJacobi_eval_one_add_two`. -/
private theorem ggEven_identity (A D k α γ : ℝ) (hD0 : D ≠ 0) (h1 : 2 * k + α + γ + 2 ≠ 0)
    (h2kc : 2 * k + α + γ + 1 ≠ 0) (hkc : k + α + γ + 1 ≠ 0) :
    A * (α + 1 + k) / (D * (2 * k + α + γ + 2)) =
    A / D -
      (2 * k + 1 + (2 * γ + 1)) * (2 * k + 1 + 2 * α + (2 * γ + 1)) /
          (4 * (2 * k + 1 + α + γ) * (2 * k + 2 + α + γ)) *
        (A / ((k + α + γ + 1) * D / (2 * k + α + γ + 1))) := by
  rw [show 2 * k + 1 + α + γ = 2 * k + α + γ + 1 by ring,
    show 2 * k + 2 + α + γ = 2 * k + α + γ + 2 by ring]
  rw [div_div_eq_mul_div, div_mul_div_comm, div_sub_div _ _ hD0
    (mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero h2kc) h1) (mul_ne_zero hkc hD0)),
    div_eq_div_iff (mul_ne_zero hD0 h1) (mul_ne_zero hD0
    (mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero h2kc) h1) (mul_ne_zero hkc hD0)))]
  ring

/-- The rational identity behind the odd step of `ggJacobi_eval_one_add_two`. -/
private theorem ggOdd_identity (A D k α γ : ℝ) (hD0 : D ≠ 0) (h1 : 2 * k + α + γ + 2 ≠ 0)
    (h6 : 2 * k + α + γ + 3 ≠ 0) :
    A * (α + 1 + k) / (D * (2 * k + α + γ + 2) * (2 * k + α + γ + 3) / (k + α + γ + 2)) =
    A * (α + 1 + k) / (D * (2 * k + α + γ + 2)) -
      (2 * k + 1 + 1 + 0) * (2 * k + 1 + 1 + 2 * α + 0) /
        (4 * (2 * k + 1 + 1 + α + γ) * (2 * k + 1 + 2 + α + γ)) * (A / D) := by
  rw [show 2 * k + 1 + 1 + α + γ = 2 * k + α + γ + 2 by ring,
    show 2 * k + 1 + 2 + α + γ = 2 * k + α + γ + 3 by ring, div_div_eq_mul_div,
    div_mul_div_comm, div_sub_div _ _ (mul_ne_zero hD0 h1)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero h1) h6) hD0),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hD0 h1) h6) (mul_ne_zero (mul_ne_zero hD0 h1)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero h1) h6) hD0))]
  ring

/-- The values at `1` are positive, for `α, γ > −1`. -/
private theorem ggJacobi_eval_one_pos (hα : -1 < α) (hγ : -1 < γ) (n : ℕ) :
    0 < (ggJacobi α γ n).eval 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ggJacobi_two_mul, ggJacobiEven_eval_one]
    refine div_pos (ascPochhammer_pos k _ (by linarith)) ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact ascPochhammer_pos k _ (by linarith)
  · rw [ggJacobi_two_mul_add_one, ggJacobiOdd_eval_one]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_pos (ascPochhammer_pos k _ (by linarith)) (ascPochhammer_pos k _ (by linarith))

/-- **The values at `1` satisfy the recurrence**:
`S_{N+2}(1) = S_{N+1}(1) − κ_{N+1} S_N(1)`, for `α, γ > −1`, `α + γ + 1 ≠ 0`. -/
private theorem ggJacobi_eval_one_add_two (hα : -1 < α) (hγ : -1 < γ) (hc : α + γ + 1 ≠ 0) (N : ℕ) :
    (ggJacobi α γ (N + 2)).eval 1 =
      (ggJacobi α γ (N + 1)).eval 1 - ggKappa α γ N * (ggJacobi α γ N).eval 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [show 2 * k + 2 = 2 * (k + 1) by ring, ggJacobi_two_mul, ggJacobi_two_mul_add_one,
      ggJacobi_two_mul, ggJacobiEven_eval_one, ggJacobiOdd_eval_one, ggJacobiEven_eval_one,
      ggKappa, ggDelta_two_mul]
    set A := (ascPochhammer ℝ k).eval (α + 1)
    set D := (ascPochhammer ℝ k).eval ((k : ℝ) + α + γ + 2)
    set E := (ascPochhammer ℝ k).eval ((k : ℝ) + α + γ + 1)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hD : 0 < D := ascPochhammer_pos k _ (by linarith)
    have hkc : (k : ℝ) + α + γ + 1 ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simpa using hc
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
        linarith
    have h2kc : 2 * (k : ℝ) + α + γ + 1 ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simpa using hc
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
        linarith
    have hE : ((k : ℝ) + α + γ + 1) * D = E * (2 * k + α + γ + 1) := by
      have := mul_ascPochhammer_eval_add_one ((k : ℝ) + α + γ + 1) k
      rw [show (k : ℝ) + α + γ + 1 + 1 = k + α + γ + 2 by ring] at this
      rw [this]; ring
    have hE0 : E ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hE
      exact (mul_ne_zero hkc hD.ne') hE
    have hA1 : (ascPochhammer ℝ (k + 1)).eval (α + 1) = A * (α + 1 + k) :=
      ascPochhammer_succ_eval k (α + 1)
    have hF : (ascPochhammer ℝ (k + 1)).eval (((k + 1 : ℕ) : ℝ) + α + γ + 1) =
        D * (2 * k + α + γ + 2) := by
      rw [ascPochhammer_succ_eval, show ((k + 1 : ℕ) : ℝ) + α + γ + 1 = k + α + γ + 2 by
        push_cast; ring]
      ring
    rw [hA1, hF]
    push_cast
    have h1 : 2 * (k : ℝ) + α + γ + 2 ≠ 0 := by linarith
    have h1' : 2 * (k : ℝ) + 2 + α + γ ≠ 0 := by linarith
    have h2' : 2 * (k : ℝ) + 1 + α + γ ≠ 0 := by intro h0; exact h2kc (by linarith)
    have hEe : E = ((k : ℝ) + α + γ + 1) * D / (2 * k + α + γ + 1) := by
      rw [hE]; field_simp
    rw [hEe]
    exact ggEven_identity A D k α γ hD.ne' h1 h2kc hkc
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, ggJacobi_two_mul_add_one,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, ggJacobi_two_mul, ggJacobi_two_mul_add_one,
      ggJacobiOdd_eval_one, ggJacobiEven_eval_one, ggJacobiOdd_eval_one, ggKappa,
      ggDelta_two_mul_add_one]
    set A := (ascPochhammer ℝ k).eval (α + 1)
    set D := (ascPochhammer ℝ k).eval ((k : ℝ) + α + γ + 2)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hD : 0 < D := ascPochhammer_pos k _ (by linarith)
    have hA1 : (ascPochhammer ℝ (k + 1)).eval (α + 1) = A * (α + 1 + k) :=
      ascPochhammer_succ_eval k (α + 1)
    have hF : (ascPochhammer ℝ (k + 1)).eval (((k + 1 : ℕ) : ℝ) + α + γ + 1) =
        D * (2 * k + α + γ + 2) := by
      rw [ascPochhammer_succ_eval, show ((k + 1 : ℕ) : ℝ) + α + γ + 1 = k + α + γ + 2 by
        push_cast; ring]
      ring
    have hG : ((k : ℝ) + α + γ + 2) * (ascPochhammer ℝ (k + 1)).eval
        (((k + 1 : ℕ) : ℝ) + α + γ + 2) = D * (2 * k + α + γ + 2) * (2 * k + α + γ + 3) := by
      have := mul_ascPochhammer_eval_add_one ((k : ℝ) + α + γ + 2) (k + 1)
      rw [show (k : ℝ) + α + γ + 2 + 1 = ((k + 1 : ℕ) : ℝ) + α + γ + 2 by push_cast; ring,
        show ((k : ℝ) + α + γ + 2) = ((k + 1 : ℕ) : ℝ) + α + γ + 1 by push_cast; ring, hF] at this
      rw [show ((k + 1 : ℕ) : ℝ) + α + γ + 1 = (k : ℝ) + α + γ + 2 by push_cast; ring] at this
      rw [this]; push_cast; ring
    set G := (ascPochhammer ℝ (k + 1)).eval (((k + 1 : ℕ) : ℝ) + α + γ + 2)
    have hk2 : (k : ℝ) + α + γ + 2 ≠ 0 := by linarith
    have hG0 : G ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hG
      have h1 : 2 * (k : ℝ) + α + γ + 2 ≠ 0 := by linarith
      have h2 : 2 * (k : ℝ) + α + γ + 3 ≠ 0 := by linarith
      exact (mul_ne_zero (mul_ne_zero hD.ne' h1) h2) hG.symm
    rw [hA1, hF]
    push_cast
    have h1 : 2 * (k : ℝ) + α + γ + 2 ≠ 0 := by linarith
    have h3 : 2 * (k : ℝ) + 1 + 2 + α + γ ≠ 0 := by linarith
    have h4 : 2 * (k : ℝ) + 1 + 1 + α + γ ≠ 0 := by linarith
    have h5 : 2 * ((k : ℝ) + 1) + α + γ + 2 ≠ 0 := by linarith
    have h6 : 2 * (k : ℝ) + α + γ + 3 ≠ 0 := by linarith
    have hGe : G = D * (2 * k + α + γ + 2) * (2 * k + α + γ + 3) / ((k : ℝ) + α + γ + 2) := by
      rw [← hG]; field_simp
    rw [hGe]
    exact ggOdd_identity A D k α γ hD.ne' h1 h6

/-- `B(X S_n, S_n) = 0`: the integrand is odd. -/
private theorem ggForm_X_mul_self (hα : -1 < α) (hγ : -1 < γ) (n : ℕ) :
    ggForm hα hγ (X * ggJacobi α γ n) (ggJacobi α γ n) = 0 := by
  rw [ggForm, weightForm_apply]
  refine intervalIntegral_neg_one_one_eq_zero_of_odd fun x => ?_
  simp only [eval_mul, eval_X, ggWeight_neg, ggJacobi_eval_neg]
  have : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination -(ggWeight α γ x * x * (ggJacobi α γ n).eval x * (ggJacobi α γ n).eval x) *
    this

/-- **The three-term recurrence of the Jacobi forms**:
`S_{N+2} = x S_{N+1} − κ_{N+1} S_N`, for `α, γ > −1`, `α + γ + 1 ≠ 0`. -/
private theorem ggJacobi_add_two (hα : -1 < α) (hγ : -1 < γ) (hc : α + γ + 1 ≠ 0) (N : ℕ) :
    ggJacobi α γ (N + 2) = X * ggJacobi α γ (N + 1) - C (ggKappa α γ N) * ggJacobi α γ N := by
  have hφ := isMonicOrthogonal_ggJacobi hα hγ
  have hsymm : ∀ p q, ggForm hα hγ p q = ggForm hα hγ q p := weightForm_comm _
  have hX : ∀ p q, ggForm hα hγ (X * p) q = ggForm hα hγ p (X * q) := weightForm_X _
  have h := hφ.succ_eq_threeTerm hsymm (fun _ hp => ggForm_pos hα hγ hp) hX (N + 1)
  have ha : threeTermAlpha (ggForm hα hγ) (ggJacobi α γ) (N + 1) = 0 := by
    rw [threeTermAlpha, ggForm_X_mul_self, zero_div]
  rw [ha, C_0, sub_zero, show N + 1 - 1 = N by omega] at h
  have hb : threeTermBeta (ggForm hα hγ) (ggJacobi α γ) (N + 1) = ggKappa α γ N := by
    have e := congrArg (eval 1) h
    simp only [eval_sub, eval_mul, eval_X, eval_C, one_mul] at e
    have e2 := ggJacobi_eval_one_add_two hα hγ hc N
    have hpos := ggJacobi_eval_one_pos hα hγ N
    have : (threeTermBeta (ggForm hα hγ) (ggJacobi α γ) (N + 1) - ggKappa α γ N) *
        (ggJacobi α γ N).eval 1 = 0 := by linear_combination e - e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hpos.ne')
  rw [h, hb]

/-- **The generalized Gegenbauer polynomials in Jacobi form**: `S_n^{(α,γ)}` is the Jacobi form
`ggJacobi α γ n`, for `α, γ > −1`, `α + γ + 1 ≠ 0`. -/
private theorem generalizedGegenbauer_eq_ggJacobi (hα : -1 < α) (hγ : -1 < γ) (hc : α + γ + 1 ≠ 0) :
    ∀ n, generalizedGegenbauer α γ n = ggJacobi α γ n
  | 0 => by
    rw [generalizedGegenbauer_zero, show 0 = 2 * 0 by rfl, ggJacobi_two_mul, ggJacobiEven,
      ggEvenConst]
    simp [jacobiP]
  | 1 => by
    rw [generalizedGegenbauer_one, show 1 = 2 * 0 + 1 by rfl, ggJacobi_two_mul_add_one, ggJacobiOdd,
      ggOddConst]
    simp [jacobiP]
  | n + 2 => by
    rw [generalizedGegenbauer_add_two, generalizedGegenbauer_eq_ggJacobi hα hγ hc (n + 1),
      generalizedGegenbauer_eq_ggJacobi hα hγ hc n, ggJacobi_add_two hα hγ hc]

/-- **[Belmehdi 2001] The generalized Gegenbauer polynomials are monic orthogonal** on `[−1, 1]`
for `(1 − x²)^α |x|^{2γ+1}`, `α, γ > −1`, `α + γ + 1 ≠ 0`. -/
theorem isMonicOrthogonal_generalizedGegenbauer (hα : -1 < α) (hγ : -1 < γ)
    (hc : α + γ + 1 ≠ 0) : IsMonicOrthogonal (ggForm hα hγ) (generalizedGegenbauer α γ) := by
  rw [funext (generalizedGegenbauer_eq_ggJacobi hα hγ hc)]
  exact isMonicOrthogonal_ggJacobi hα hγ

/-- `S_{2n}^{(α,γ)}(x) = n!/(n + α + γ + 1)_n P_n^{(α,γ)}(2x² − 1)`. -/
theorem generalizedGegenbauer_two_mul (hα : -1 < α) (hγ : -1 < γ) (hc : α + γ + 1 ≠ 0) (n : ℕ)
    (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n)).eval x =
      n.factorial / (ascPochhammer ℝ n).eval ((n : ℝ) + α + γ + 1) *
        (jacobiP n α γ).eval (2 * x ^ 2 - 1) := by
  rw [generalizedGegenbauer_eq_ggJacobi hα hγ hc, ggJacobi_two_mul, ggJacobiEven_eval, ggEvenConst]

/-- `S_{2n+1}^{(α,γ)}(x) = n!/(n + α + γ + 2)_n x P_n^{(α,γ+1)}(2x² − 1)`. -/
theorem generalizedGegenbauer_two_mul_add_one (hα : -1 < α) (hγ : -1 < γ) (hc : α + γ + 1 ≠ 0)
    (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n + 1)).eval x =
      n.factorial / (ascPochhammer ℝ n).eval ((n : ℝ) + α + γ + 2) *
        (x * (jacobiP n α (γ + 1)).eval (2 * x ^ 2 - 1)) := by
  rw [generalizedGegenbauer_eq_ggJacobi hα hγ hc, ggJacobi_two_mul_add_one, ggJacobiOdd_eval,
    ggOddConst]

/-- `n!/(n + c)_n = n! Γ(n + c)/Γ(2n + c)` for `c > 0`. -/
private theorem factorial_div_ascPochhammer_eq_Gamma (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (n.factorial : ℝ) / (ascPochhammer ℝ n).eval ((n : ℝ) + c) =
      n.factorial * Real.Gamma ((n : ℝ) + c) / Real.Gamma (2 * n + c) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e := Gamma_add_nat_eq_mul_ascPochhammer (y := (n : ℝ) + c) (n := n)
    (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  rw [show (n : ℝ) + c + n = 2 * n + c by ring] at e
  have hG : Real.Gamma ((n : ℝ) + c) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hP : (ascPochhammer ℝ n).eval ((n : ℝ) + c) ≠ 0 := (ascPochhammer_pos n _ (by linarith)).ne'
  rw [e]
  field_simp

/-- **[Belmehdi 2001] in the paper's form**: for `α, γ > −1` with `α + γ + 1 > 0`,
`S_{2n}^{(α,γ)}(x) = n! Γ(n + α + γ + 1)/Γ(2n + α + γ + 1) P_n^{(α,γ)}(2x² − 1)`. -/
theorem generalizedGegenbauer_two_mul_Gamma (hα : -1 < α) (hγ : -1 < γ) (hc : 0 < α + γ + 1)
    (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n)).eval x =
      n.factorial * Real.Gamma (n + α + γ + 1) / Real.Gamma (2 * n + α + γ + 1) *
        (jacobiP n α γ).eval (2 * x ^ 2 - 1) := by
  rw [generalizedGegenbauer_two_mul hα hγ hc.ne', show (n : ℝ) + α + γ + 1 = n + (α + γ + 1) by
    ring, factorial_div_ascPochhammer_eq_Gamma n hc]
  ring_nf

/-- **[Belmehdi 2001] in the paper's form**: for `α, γ > −1` with `α + γ + 1 > 0`,
`S_{2n+1}^{(α,γ)}(x) = n! Γ(n + α + γ + 2)/Γ(2n + α + γ + 2) x P_n^{(α,γ+1)}(2x² − 1)`. -/
theorem generalizedGegenbauer_two_mul_add_one_Gamma (hα : -1 < α) (hγ : -1 < γ)
    (hc : 0 < α + γ + 1) (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n + 1)).eval x =
      n.factorial * Real.Gamma (n + α + γ + 2) / Real.Gamma (2 * n + α + γ + 2) *
        (x * (jacobiP n α (γ + 1)).eval (2 * x ^ 2 - 1)) := by
  rw [generalizedGegenbauer_two_mul_add_one hα hγ hc.ne', show (n : ℝ) + α + γ + 2 =
    n + (α + γ + 2) by ring, factorial_div_ascPochhammer_eq_Gamma n (by linarith)]
  ring_nf

/-- **The explicit expression of `S_{2n}`** (first form): for `α + γ + 1 > 0`,
`S_{2n}(x) = n! Γ(n + α + γ + 1)/Γ(2n + α + γ + 1) ∑_{r ≤ n} C(n + α, r) C(n + γ, n − r)
x^{2r} (x² − 1)^{n−r}`. -/
theorem generalizedGegenbauer_two_mul_eq_sum (hα : -1 < α) (hγ : -1 < γ) (hc : 0 < α + γ + 1)
    (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n)).eval x =
      n.factorial * Real.Gamma (n + α + γ + 1) / Real.Gamma (2 * n + α + γ + 1) *
        ∑ r ∈ range (n + 1), Ring.choose ((n : ℝ) + α) r * Ring.choose ((n : ℝ) + γ) (n - r) *
          x ^ (2 * r) * (x ^ 2 - 1) ^ (n - r) := by
  rw [generalizedGegenbauer_two_mul_Gamma hα hγ hc, jacobiP_eval,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Ring.choose ((n : ℝ) + α) i *
      Ring.choose ((n : ℝ) + γ) j * ((2 * x ^ 2 - 1 + 1) / 2) ^ i * ((2 * x ^ 2 - 1 - 1) / 2) ^ j)]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (2 * x ^ 2 - 1 + 1) / 2 = x ^ 2 by ring, show (2 * x ^ 2 - 1 - 1) / 2 = x ^ 2 - 1 by ring,
    ← pow_mul]

/-- **The explicit expression of `S_{2n}`** (second form): for `α + γ + 1 > 0`,
`S_{2n}(x) = Γ(α + n + 1)/Γ(2n + α + γ + 1) ∑_{r ≤ n} C(n, r) Γ(α + γ + n + r + 1)/Γ(α + r + 1)
(x² − 1)^r`. -/
theorem generalizedGegenbauer_two_mul_eq_sum_Gamma (hα : -1 < α) (hγ : -1 < γ)
    (hc : 0 < α + γ + 1) (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n)).eval x =
      Real.Gamma (α + n + 1) / Real.Gamma (2 * n + α + γ + 1) *
        ∑ r ∈ range (n + 1), (n.choose r : ℝ) * (Real.Gamma (α + γ + n + r + 1) /
          Real.Gamma (α + r + 1)) * (x ^ 2 - 1) ^ r := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [generalizedGegenbauer_two_mul_Gamma hα hγ hc,
    jacobiP_eval_eq_sum_Gamma n hα (by linarith : 0 < α + γ + n + 1),
    show (2 * x ^ 2 - 1 - 1) / 2 = x ^ 2 - 1 by ring]
  have hG : Real.Gamma (α + γ + n + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show (n : ℝ) + α + γ + 1 = α + γ + n + 1 by ring]
  field_simp

/-- **The explicit expression of `S_{2n+1}`** (first form): for `α + γ + 1 > 0`,
`S_{2n+1}(x) = n! Γ(n + α + γ + 2)/Γ(2n + α + γ + 2) ∑_{r ≤ n} C(n + α, r) C(n + γ + 1, n − r)
x^{2r+1} (x² − 1)^{n−r}`. -/
theorem generalizedGegenbauer_two_mul_add_one_eq_sum (hα : -1 < α) (hγ : -1 < γ)
    (hc : 0 < α + γ + 1) (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n + 1)).eval x =
      n.factorial * Real.Gamma (n + α + γ + 2) / Real.Gamma (2 * n + α + γ + 2) *
        ∑ r ∈ range (n + 1), Ring.choose ((n : ℝ) + α) r * Ring.choose ((n : ℝ) + γ + 1) (n - r) *
          x ^ (2 * r + 1) * (x ^ 2 - 1) ^ (n - r) := by
  rw [generalizedGegenbauer_two_mul_add_one_Gamma hα hγ hc, jacobiP_eval,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Ring.choose ((n : ℝ) + α) i *
      Ring.choose ((n : ℝ) + (γ + 1)) j * ((2 * x ^ 2 - 1 + 1) / 2) ^ i *
        ((2 * x ^ 2 - 1 - 1) / 2) ^ j)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (2 * x ^ 2 - 1 + 1) / 2 = x ^ 2 by ring, show (2 * x ^ 2 - 1 - 1) / 2 = x ^ 2 - 1 by ring,
    show (n : ℝ) + (γ + 1) = (n : ℝ) + γ + 1 by ring, pow_succ x (2 * r), pow_mul x 2 r]
  ring

/-- **The explicit expression of `S_{2n+1}`** (second form): for `α + γ + 1 > 0`,
`S_{2n+1}(x) = Γ(α + n + 1)/Γ(2n + α + γ + 2) ∑_{r ≤ n} C(n, r) Γ(α + γ + 2 + n + r)/Γ(α + r + 1)
x (x² − 1)^r`. -/
theorem generalizedGegenbauer_two_mul_add_one_eq_sum_Gamma (hα : -1 < α) (hγ : -1 < γ)
    (hc : 0 < α + γ + 1) (n : ℕ) (x : ℝ) :
    (generalizedGegenbauer α γ (2 * n + 1)).eval x =
      Real.Gamma (α + n + 1) / Real.Gamma (2 * n + α + γ + 2) *
        ∑ r ∈ range (n + 1), (n.choose r : ℝ) * (Real.Gamma (α + γ + 2 + n + r) /
          Real.Gamma (α + r + 1)) * (x * (x ^ 2 - 1) ^ r) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [generalizedGegenbauer_two_mul_add_one_Gamma hα hγ hc,
    jacobiP_eval_eq_sum_Gamma n hα (by linarith : 0 < α + (γ + 1) + n + 1),
    show (2 * x ^ 2 - 1 - 1) / 2 = x ^ 2 - 1 by ring]
  have hG : Real.Gamma (α + (γ + 1) + n + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show (n : ℝ) + α + γ + 2 = α + (γ + 1) + n + 1 by ring]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show α + (γ + 1) + (n : ℝ) + (r : ℝ) + 1 = α + γ + 2 + (n : ℝ) + (r : ℝ) by ring]
  field_simp

/-- **[BDeSS04d, §6]**, `G₂` as printed: `S₂^{(α, m/2−1)}`, from the recurrence. -/
theorem generalizedGegenbauer_half_sub_one_two (hα : -1 < α) {m : ℕ} (hm : 2 ≤ m) :
    generalizedGegenbauer α ((m : ℝ) / 2 - 1) 2 = X ^ 2 - C (m / (2 * α + m + 2)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (2 * α + m + 2 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 2 by linarith).ne'
  have hg : ggKappa α ((m : ℝ) / 2 - 1) 0 = m / (2 * α + m + 2) := by
    rw [ggKappa, ggDelta, div_eq_div_iff
      (mul_pos (mul_pos four_pos (by push_cast; linarith)) (by push_cast; linarith)).ne'
      (h1)]
    push_cast; ring
  have e0 : ((-(m / (2 * α + m + 2))) : ℝ) =
      0 - ggKappa α ((m : ℝ) / 2 - 1) 0 * 1 := by
    rw [hg]; field_simp; ring
  replace e0 := congrArg (C : ℝ → ℝ[X]) e0
  simp only [map_sub, map_mul, map_neg, map_one, map_zero] at e0
  rw [generalizedGegenbauer_add_two α _ 0, generalizedGegenbauer_one, generalizedGegenbauer_zero]
  linear_combination (-1 : ℝ[X]) * e0

/-- **[BDeSS04d, §6]**, `G₃` as printed: `S₃^{(α, m/2−1)}`, from the recurrence. -/
theorem generalizedGegenbauer_half_sub_one_three (hα : -1 < α) {m : ℕ} (hm : 2 ≤ m) :
    generalizedGegenbauer α ((m : ℝ) / 2 - 1) 3 = X ^ 3 - C ((m + 2) / (2 * α + m + 4)) * X := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (2 * α + m + 2 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 2 by linarith).ne'
  have h2 : (2 * α + m + 4 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 4 by linarith).ne'
  have hg : ggKappa α ((m : ℝ) / 2 - 1) 1 = 4 * (α + 1) / ((2 * α + m + 2) * (2 * α + m + 4)) := by
    rw [ggKappa, ggDelta, div_eq_div_iff
      (mul_pos (mul_pos four_pos (by push_cast; linarith)) (by push_cast; linarith)).ne'
      (mul_ne_zero h1 h2)]
    push_cast; ring
  have e1 : ((-((m + 2) / (2 * α + m + 4))) : ℝ) =
      (-(m / (2 * α + m + 2))) -
      ggKappa α ((m : ℝ) / 2 - 1) 1 * 1 := by
    rw [hg]; field_simp; ring
  replace e1 := congrArg (C : ℝ → ℝ[X]) e1
  simp only [map_sub, map_mul, map_neg, map_one] at e1
  rw [generalizedGegenbauer_add_two α _ 1, generalizedGegenbauer_half_sub_one_two hα hm,
      generalizedGegenbauer_one]
  linear_combination (-1 : ℝ[X]) * (X * e1)

/-- **[BDeSS04d, §6]**, `G₄` as printed: `S₄^{(α, m/2−1)}`, from the recurrence. -/
theorem generalizedGegenbauer_half_sub_one_four (hα : -1 < α) {m : ℕ} (hm : 2 ≤ m) :
    generalizedGegenbauer α ((m : ℝ) / 2 - 1) 4 = X ^ 4 - C ((m + 2) / (α + m / 2 + 3)) * X ^ 2 +
        C (((m - 2) * (m + 4) + 8) / ((2 * α + m + 6) * (2 * α + m + 4))) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (2 * α + m + 2 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 2 by linarith).ne'
  have h2 : (2 * α + m + 4 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 4 by linarith).ne'
  have h3 : (2 * α + m + 6 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 6 by linarith).ne'
  have hc3 : (m + 2 : ℝ) / (α + m / 2 + 3) = 2 * (m + 2) / (2 * α + m + 6) := by
    rw [div_eq_div_iff (show (0 : ℝ) < α + m / 2 + 3 by linarith).ne' (by linarith)]; ring
  have hg : ggKappa α ((m : ℝ) / 2 - 1) 2 =
      (m + 2) * (2 * α + m + 2) / ((2 * α + m + 4) * (2 * α + m + 6)) := by
    rw [ggKappa, ggDelta, div_eq_div_iff
      (mul_pos (mul_pos four_pos (by push_cast; linarith)) (by push_cast; linarith)).ne'
      (mul_ne_zero h2 h3)]
    push_cast; ring
  have e0 : ((((m - 2) * (m + 4) + 8) / ((2 * α + m + 6) * (2 * α + m + 4))) : ℝ) =
      0 - ggKappa α ((m : ℝ) / 2 - 1) 2 * (-(m / (2 * α + m + 2))) := by
    rw [hg]; field_simp; ring
  have e2 : ((-((m + 2) / (α + m / 2 + 3))) : ℝ) =
      (-((m + 2) / (2 * α + m + 4))) -
      ggKappa α ((m : ℝ) / 2 - 1) 2 * 1 := by
    rw [hg]; rw [hc3]; field_simp; ring
  replace e0 := congrArg (C : ℝ → ℝ[X]) e0
  replace e2 := congrArg (C : ℝ → ℝ[X]) e2
  simp only [map_sub, map_mul, map_neg, map_one, map_zero] at e0 e2
  rw [generalizedGegenbauer_add_two α _ 2, generalizedGegenbauer_half_sub_one_three hα hm,
      generalizedGegenbauer_half_sub_one_two hα hm]
  linear_combination (-1 : ℝ[X]) * (e0 + X ^ 2 * e2)

/-- **[BDeSS04d, §6]**, `G₅` as printed: `S₅^{(α, m/2−1)}`, from the recurrence. -/
theorem generalizedGegenbauer_half_sub_one_five (hα : -1 < α) {m : ℕ} (hm : 2 ≤ m) :
    generalizedGegenbauer α ((m : ℝ) / 2 - 1) 5 = X ^ 5 - C ((m + 4) / (α + m / 2 + 4)) * X ^ 3 +
        C (((m - 2) * (m + 8) + 24) / ((2 * α + m + 8) * (2 * α + m + 6))) * X := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (2 * α + m + 2 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 2 by linarith).ne'
  have h2 : (2 * α + m + 4 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 4 by linarith).ne'
  have h3 : (2 * α + m + 6 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 6 by linarith).ne'
  have h4 : (2 * α + m + 8 : ℝ) ≠ 0 := (show (0 : ℝ) < 2 * α + m + 8 by linarith).ne'
  have hc3 : (m + 2 : ℝ) / (α + m / 2 + 3) = 2 * (m + 2) / (2 * α + m + 6) := by
    rw [div_eq_div_iff (show (0 : ℝ) < α + m / 2 + 3 by linarith).ne' (by linarith)]; ring
  have hc4 : (m + 4 : ℝ) / (α + m / 2 + 4) = 2 * (m + 4) / (2 * α + m + 8) := by
    rw [div_eq_div_iff (show (0 : ℝ) < α + m / 2 + 4 by linarith).ne' (by linarith)]; ring
  have hg : ggKappa α ((m : ℝ) / 2 - 1) 3 = 8 * (α + 2) / ((2 * α + m + 6) * (2 * α + m + 8)) := by
    rw [ggKappa, ggDelta, div_eq_div_iff
      (mul_pos (mul_pos four_pos (by push_cast; linarith)) (by push_cast; linarith)).ne'
      (mul_ne_zero h3 h4)]
    push_cast; ring
  have e1 : ((((m - 2) * (m + 8) + 24) / ((2 * α + m + 8) * (2 * α + m + 6))) : ℝ) =
      (((m - 2) * (m + 4) + 8) / ((2 * α + m + 6) * (2 * α + m + 4))) -
      ggKappa α ((m : ℝ) / 2 - 1) 3 * (-((m + 2) / (2 * α + m + 4))) := by
    rw [hg]; field_simp; ring
  have e3 : ((-((m + 4) / (α + m / 2 + 4))) : ℝ) =
      (-((m + 2) / (α + m / 2 + 3))) -
      ggKappa α ((m : ℝ) / 2 - 1) 3 * 1 := by
    rw [hg]; rw [hc3]; rw [hc4]; field_simp; ring
  replace e1 := congrArg (C : ℝ → ℝ[X]) e1
  replace e3 := congrArg (C : ℝ → ℝ[X]) e3
  simp only [map_sub, map_mul, map_neg, map_one] at e1 e3
  rw [generalizedGegenbauer_add_two α _ 3, generalizedGegenbauer_half_sub_one_four hα hm,
      generalizedGegenbauer_half_sub_one_three hα hm]
  linear_combination (-1 : ℝ[X]) * (X * e1 + X ^ 3 * e3)

end ClassicalAnalysis

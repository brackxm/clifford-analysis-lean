/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.HankelLaguerre
public import ClassicalAnalysis.HermiteTransform.HermiteTransformPowerSeries

/-!
# Kummer sums of `₂F₂` and the Gamma bookkeeping of the cylindrical spectrum

Clifford-free.  The one-variable identities behind the Kummer forms of the cylindrical Fourier
spectrum of the generalized Clifford–Hermite functions [BDeSS09b, §6.3.1–6.3.5, pp. 83–92]:

* `hyp2F2_self_left`, `hyp2F2_add_one_left`, `hyp2F2_succ_left_eq`, `hyp2F2_add_nat_left` —
  [BDeSS09b, Lemma 6.2, (6.12)], p. 91: `₂F₂(a, b; a, c; z) = ₁F₁(b; c; z)`,
  `₂F₂(a + 1, b; a, c; z) = ₁F₁(b; c; z) + b/(ac) z ₁F₁(b + 1; c + 1; z)`, the recurrence
  `₂F₂(A + 1, b; a, c; z) = ₂F₂(A, b; a, c; z) + bz/(ac) ₂F₂(A + 1, b + 1; a + 1, c + 1; z)` and
  `₂F₂(a + n, b; a, c; z) = ∑ᵤ C(n, u) (b)ᵤ zᵘ/((a)ᵤ (c)ᵤ) ₁F₁(b + u; c + u; z)`;
* `sum_Ico_choose_mul_choose_mul_neg_two_pow` — the identity
  `∑_{n=u}^{p} C(p, n) C(n, u) (−2)ⁿ = 2ᵘ (−1)ᵖ C(p, u)` of [BDeSS09b, p. 92] ("using the symbolic
  software Maple");
* `sum_choose_mul_neg_two_pow_mul_hyp2F2` — [BDeSS09b, Proposition 6.3], p. 92, both forms;
* `hasDerivAt_kummerM` — `d/dz ₁F₁(a; c; z) = (a/c) ₁F₁(a + 1; c + 1; z)` [BDeSS09b, Remark 6.4],
  and its radial form `hasDerivAt_kummerM_neg_sq_div_two`;
* `physHermite_two_mul_eq_kummerM`, `physHermite_two_mul_add_one_eq_kummerM` — the Hermite
  polynomials as terminating Kummer functions [BDeSS09b, §6.3.1], p. 83;
* `ascPochhammer_eval_neg_nat` and `terminating2F1_eq_sum_Gamma` — the terminating `₂F₁` [BDeSS09b,
  §6.3.5], p. 90;
* `hasSum_cylSpectrum_even_closed`, `hasSum_cylSpectrum_odd_closed` — the closed forms of the
  series over `ℓ` of [BDeSS09b, §6.3.5], pp. 90 and 94, through Legendre's duplication formula.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-- `(x)_{n+1} = x (x + 1)_n`. -/
theorem ascPochhammer_eval_succ_left (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval x = x * (ascPochhammer ℝ n).eval (x + 1) := by
  rw [ascPochhammer_succ_left]
  simp [eval_comp]

/-! ## Lemma 6.2 -/

/-- **[BDeSS09b, Lemma 6.2], `n = 0`**: `₂F₂(a, b; a, c; z) = ₁F₁(b; c; z)`, `a, c > 0`. -/
theorem hyp2F2_self_left {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b z : ℝ) :
    hyp2F2 a b a c z = kummerM b c z := by
  rw [hyp2F2, kummerM]
  refine tsum_congr fun n => ?_
  have h := (ascPochhammer_pos n a ha).ne'
  have h2 := (ascPochhammer_pos n c hc).ne'
  have h3 : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The recurrence of [BDeSS09b, Lemma 6.2]**: for `a, c > 0` and every `A`,
`₂F₂(A + 1, b; a, c; z) = ₂F₂(A, b; a, c; z) + bz/(ac) ₂F₂(A + 1, b + 1; a + 1, c + 1; z)`. -/
theorem hyp2F2_succ_left_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (A b z : ℝ) :
    hyp2F2 (A + 1) b a c z =
      hyp2F2 A b a c z + b * z / (a * c) * hyp2F2 (A + 1) (b + 1) (a + 1) (c + 1) z := by
  set t : ℝ → ℕ → ℝ := fun A n => (ascPochhammer ℝ n).eval A * (ascPochhammer ℝ n).eval b /
    ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval c * (n ! : ℝ)) * z ^ n with ht
  have h1 : HasSum (t A) (hyp2F2 A b a c z) := hasSum_hyp2F2 A b ha hc z
  have h2 := (hasSum_hyp2F2 (A + 1) (b + 1) (by linarith : 0 < a + 1) (by linarith : 0 < c + 1)
    z).mul_left (b * z / (a * c))
  have h4 : HasSum (fun n => t (A + 1) n - t A n)
      (b * z / (a * c) * hyp2F2 (A + 1) (b + 1) (a + 1) (c + 1) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ht, ascPochhammer_zero, eval_one, Nat.factorial_zero,
      Nat.cast_one, pow_zero, sub_self, sub_zero]
    refine h2.congr_fun fun j => ?_
    have ha1 := (ascPochhammer_pos j (a + 1) (by linarith)).ne'
    have hc1 := (ascPochhammer_pos j (c + 1) (by linarith)).ne'
    have hj : (j ! : ℝ) ≠ 0 := by positivity
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval j (A + 1), ascPochhammer_eval_succ_left A,
      ascPochhammer_eval_succ_left b, ascPochhammer_eval_succ_left a,
      ascPochhammer_eval_succ_left c, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  exact (hasSum_hyp2F2 (A + 1) b ha hc z).unique
    ((h1.add h4).congr_fun fun n => by ring)

/-- **[BDeSS09b, Lemma 6.2], `n = 1`**:
`₂F₂(a + 1, b; a, c; z) = ₁F₁(b; c; z) + b/(ac) z ₁F₁(b + 1; c + 1; z)`, `a, c > 0`. -/
theorem hyp2F2_add_one_left {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b z : ℝ) :
    hyp2F2 (a + 1) b a c z = kummerM b c z + b / (a * c) * z * kummerM (b + 1) (c + 1) z := by
  rw [hyp2F2_succ_left_eq ha hc, hyp2F2_self_left ha hc,
    hyp2F2_self_left (by linarith : 0 < a + 1) (by linarith : 0 < c + 1)]
  ring

/-- Pascal's rule for a binomial sum:
`∑_{u ≤ n} C(n, u) f(u) + ∑_{u ≤ n} C(n, u) f(u + 1) = ∑_{u ≤ n+1} C(n + 1, u) f(u)`. -/
theorem sum_choose_add_sum_choose_succ (n : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ range (n + 1), (n.choose u : ℝ) * f u + ∑ u ∈ range (n + 1), (n.choose u : ℝ) * f (u + 1) =
      ∑ u ∈ range (n + 2), ((n + 1).choose u : ℝ) * f u := by
  rw [sum_range_succ' (fun u => (((n + 1).choose u : ℕ) : ℝ) * f u)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib]
  rw [sum_range_succ (fun u => ((n.choose (u + 1) : ℕ) : ℝ) * f (u + 1)), Nat.choose_succ_self,
    sum_range_succ' (fun u => ((n.choose u : ℕ) : ℝ) * f u)]
  simp only [Nat.choose_zero_right, Nat.cast_zero, zero_mul, add_zero]
  ring

/-- **[BDeSS09b, Lemma 6.2, (6.12)]**, p. 91: for `a, c > 0`,
`₂F₂(a + n, b; a, c; z) = ∑_{u ≤ n} C(n, u) (b)ᵤ zᵘ/((a)ᵤ (c)ᵤ) ₁F₁(b + u; c + u; z)`. -/
theorem hyp2F2_add_nat_left (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b z : ℝ) :
    hyp2F2 (a + n) b a c z = ∑ u ∈ range (n + 1), (n.choose u : ℝ) *
      ((ascPochhammer ℝ u).eval b * z ^ u /
        ((ascPochhammer ℝ u).eval a * (ascPochhammer ℝ u).eval c) *
      kummerM (b + u) (c + u) z) := by
  induction n generalizing a b c with
  | zero => simp [hyp2F2_self_left ha hc]
  | succ n ih =>
    have ha1 : 0 < a + 1 := by linarith
    have hc1 : 0 < c + 1 := by linarith
    rw [show a + ((n + 1 : ℕ) : ℝ) = a + n + 1 by push_cast; ring, hyp2F2_succ_left_eq ha hc,
      ih ha hc, show a + n + 1 = a + 1 + n by ring, ih ha1 hc1, mul_sum]
    have e : ∀ u ∈ range (n + 1), b * z / (a * c) * ((n.choose u : ℝ) *
        ((ascPochhammer ℝ u).eval (b + 1) * z ^ u /
          ((ascPochhammer ℝ u).eval (a + 1) * (ascPochhammer ℝ u).eval (c + 1)) *
        kummerM (b + 1 + u) (c + 1 + u) z)) =
        (n.choose u : ℝ) * ((ascPochhammer ℝ (u + 1)).eval b * z ^ (u + 1) /
          ((ascPochhammer ℝ (u + 1)).eval a * (ascPochhammer ℝ (u + 1)).eval c) *
        kummerM (b + ((u + 1 : ℕ) : ℝ)) (c + ((u + 1 : ℕ) : ℝ)) z) := fun u _ => by
      have h1 := (ascPochhammer_pos u (a + 1) ha1).ne'
      have h2 := (ascPochhammer_pos u (c + 1) hc1).ne'
      rw [ascPochhammer_eval_succ_left b, ascPochhammer_eval_succ_left a,
        ascPochhammer_eval_succ_left c, show b + ((u + 1 : ℕ) : ℝ) = b + 1 + u by push_cast; ring,
        show c + ((u + 1 : ℕ) : ℝ) = c + 1 + u by push_cast; ring]
      field_simp
      ring
    rw [sum_congr rfl e]
    exact sum_choose_add_sum_choose_succ n (fun u => (ascPochhammer ℝ u).eval b * z ^ u /
        ((ascPochhammer ℝ u).eval a * (ascPochhammer ℝ u).eval c) *
      kummerM (b + u) (c + u) z)

/-! ## Proposition 6.3 -/

/-- **[BDeSS09b, p. 92]**, the identity found "using the symbolic software Maple":
`∑_{n=u}^{p} C(p, n) C(n, u) (−2)ⁿ = 2ᵘ (−1)ᵖ C(p, u)`. -/
theorem sum_Ico_choose_mul_choose_mul_neg_two_pow (p u : ℕ) :
    ∑ n ∈ Ico u (p + 1), (p.choose n : ℝ) * (n.choose u : ℝ) * (-2) ^ n =
      2 ^ u * (-1) ^ p * (p.choose u : ℝ) := by
  rcases le_or_gt u p with h | h
  · rw [sum_Ico_eq_sum_range, show p + 1 - u = (p - u) + 1 by omega]
    have e : ∀ i ∈ range (p - u + 1), (p.choose (u + i) : ℝ) * ((u + i).choose u : ℝ) *
        (-2 : ℝ) ^ (u + i) = (p.choose u : ℝ) * (-2) ^ u *
          ((-2) ^ i * 1 ^ (p - u - i) * ((p - u).choose i : ℝ)) := fun i _ => by
      have hc := Nat.choose_mul (n := p) (k := u + i) (s := u) (by omega)
      rw [show u + i - u = i by omega] at hc
      rw [← Nat.cast_mul, hc, Nat.cast_mul, pow_add, one_pow]
      ring
    rw [sum_congr rfl e, ← mul_sum, ← add_pow, show (-2 : ℝ) + 1 = -1 by norm_num,
      show (-2 : ℝ) ^ u = (-1) ^ u * 2 ^ u by rw [← mul_pow]; norm_num]
    have h1 : (-1 : ℝ) ^ u * (-1) ^ (p - u) = (-1) ^ p := by rw [← pow_add, Nat.add_sub_cancel' h]
    linear_combination (p.choose u : ℝ) * 2 ^ u * h1
  · rw [Ico_eq_empty (by omega), sum_empty, Nat.choose_eq_zero_of_lt h]
    simp

/-- The identity of [BDeSS09b, p. 92] summed over `n ≤ p` (the terms `n < u` vanish). -/
theorem sum_range_choose_mul_choose_mul_neg_two_pow (p u : ℕ) :
    ∑ n ∈ range (p + 1), (p.choose n : ℝ) * (n.choose u : ℝ) * (-2) ^ n =
      2 ^ u * (-1) ^ p * (p.choose u : ℝ) := by
  rw [← sum_Ico_choose_mul_choose_mul_neg_two_pow]
  refine (sum_subset (fun n hn => ?_) fun n hn hn' => ?_).symm
  · simp only [mem_Ico, mem_range] at hn ⊢; omega
  · simp only [mem_Ico, mem_range, not_and, not_lt] at hn hn'
    rw [Nat.choose_eq_zero_of_lt (n := n) (k := u)
      (by by_contra h'; rw [not_lt] at h'; exact absurd (hn' h') (by omega))]
    simp

/-- The exchange of the two sums in the proof of [BDeSS09b, Proposition 6.3]: for every `F`,
`∑_{n ≤ p} C(p, n) (−2)ⁿ ∑_{u ≤ n} C(n, u) F(u) = (−1)ᵖ ∑_{u ≤ p} C(p, u) 2ᵘ F(u)`. -/
theorem sum_choose_mul_neg_two_pow_mul_sum_choose (p : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ range (p + 1), (p.choose n : ℝ) * (-2) ^ n *
        ∑ u ∈ range (n + 1), (n.choose u : ℝ) * F u =
      (-1) ^ p * ∑ u ∈ range (p + 1), (p.choose u : ℝ) * 2 ^ u * F u := by
  have h1 : ∀ n ∈ range (p + 1), (p.choose n : ℝ) * (-2) ^ n *
      ∑ u ∈ range (n + 1), (n.choose u : ℝ) * F u =
      ∑ u ∈ range (p + 1), (p.choose n : ℝ) * (n.choose u : ℝ) * (-2) ^ n * F u := by
    intro n hn
    rw [mem_range] at hn
    rw [mul_sum]
    refine (sum_subset (range_subset_range.2 (by omega)) fun u hu hu' => ?_).trans
      (sum_congr rfl fun u _ => by ring)
    rw [mem_range, not_lt] at hu'
    rw [Nat.choose_eq_zero_of_lt (n := n) (k := u) (by omega)]
    simp
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_mul, sum_range_choose_mul_choose_mul_neg_two_pow]
  ring

/-- **[BDeSS09b, Proposition 6.3]**, p. 92: for `a, c > 0`,
`∑_{n ≤ p} C(p, n) (−2)ⁿ ₂F₂(a + n, b; a, c; z)
= (−1)ᵖ ∑_{u ≤ p} C(p, u) 2ᵘ (b)ᵤ zᵘ/((a)ᵤ (c)ᵤ) ₁F₁(b + u; c + u; z)
= (−1)ᵖ ∑_{u ≤ p} C(p, u) 2ᵘ (b)ᵤ zᵘ/((a)ᵤ (c)ᵤ) ₁F₁(c − b; c + u; −z) eᶻ`. -/
theorem sum_choose_mul_neg_two_pow_mul_hyp2F2 (p : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (b z : ℝ) :
    ∑ n ∈ range (p + 1), (p.choose n : ℝ) * (-2) ^ n * hyp2F2 (a + n) b a c z =
      (-1) ^ p * ∑ u ∈ range (p + 1), (p.choose u : ℝ) * 2 ^ u *
        ((ascPochhammer ℝ u).eval b * z ^ u /
          ((ascPochhammer ℝ u).eval a * (ascPochhammer ℝ u).eval c) *
        kummerM (b + u) (c + u) z) ∧
    ∑ n ∈ range (p + 1), (p.choose n : ℝ) * (-2) ^ n * hyp2F2 (a + n) b a c z =
      (-1) ^ p * ∑ u ∈ range (p + 1), (p.choose u : ℝ) * 2 ^ u *
        ((ascPochhammer ℝ u).eval b * z ^ u /
          ((ascPochhammer ℝ u).eval a * (ascPochhammer ℝ u).eval c) *
        (kummerM (c - b) (c + u) (-z) * Real.exp z)) := by
  have h1 : ∑ n ∈ range (p + 1), (p.choose n : ℝ) * (-2) ^ n * hyp2F2 (a + n) b a c z =
      (-1) ^ p * ∑ u ∈ range (p + 1), (p.choose u : ℝ) * 2 ^ u *
        ((ascPochhammer ℝ u).eval b * z ^ u /
          ((ascPochhammer ℝ u).eval a * (ascPochhammer ℝ u).eval c) *
        kummerM (b + u) (c + u) z) := by
    simp only [hyp2F2_add_nat_left _ ha hc]
    exact sum_choose_mul_neg_two_pow_mul_sum_choose p _
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  refine sum_congr rfl fun u _ => ?_
  have hK := exp_neg_mul_kummerM (b + u) (by positivity : 0 < c + u) z
  rw [show c + u - (b + u) = c - b by ring] at hK
  rw [← hK, Real.exp_neg]
  field_simp

/-! ## The derivative of Kummer's function -/

/-- **[BDeSS09b, Remark 6.4], p. 85** ([MOS]): `d/dz ₁F₁(a; c; z) = (a/c) ₁F₁(a + 1; c + 1; z)`,
`c > 0`. -/
theorem hasDerivAt_kummerM (a : ℝ) {c : ℝ} (hc : 0 < c) (z : ℝ) :
    HasDerivAt (kummerM a c) (a / c * kummerM (a + 1) (c + 1) z) z := by
  set b : ℕ → ℝ := fun n => (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c * (n ! : ℝ))
    with hbdef
  have hb : ∀ r : ℝ, 0 ≤ r → Summable fun n => |b n| * r ^ n := fun r hr => by
    refine (summable_norm_kummerM a hc r).congr fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr]
  have h := hasDerivAt_tsum_mul_pow hb z
  have hf : (fun s => ∑' n, b n * s ^ n) = kummerM a c := rfl
  rw [hf] at h
  convert h using 1
  rw [kummerM, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h1 := (ascPochhammer_pos n (c + 1) (by linarith)).ne'
  have h2 : (n ! : ℝ) ≠ 0 := by positivity
  simp only [powerSeriesDerivCoeff, hbdef]
  rw [ascPochhammer_eval_succ_left a, ascPochhammer_eval_succ_left c, Nat.factorial_succ]
  push_cast
  field_simp

/-- The radial form of `hasDerivAt_kummerM` used in [BDeSS09b, Remark 6.4], p. 85:
`d/dρ ₁F₁(a; c; −ρ²/2) = −ρ (a/c) ₁F₁(a + 1; c + 1; −ρ²/2)`, `c > 0`. -/
theorem hasDerivAt_kummerM_neg_sq_div_two (a : ℝ) {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    HasDerivAt (fun ρ : ℝ => kummerM a c (-ρ ^ 2 / 2))
      (-ρ * (a / c) * kummerM (a + 1) (c + 1) (-ρ ^ 2 / 2)) ρ := by
  have h := (hasDerivAt_kummerM a hc (-ρ ^ 2 / 2)).comp ρ ((hasDerivAt_pow 2 ρ).neg.div_const 2)
  convert h using 1
  · funext x; simp [Function.comp, neg_div]
  · push_cast; ring

/-! ## The terminating `₂F₁` -/

/-- **[BDeSS09b, §6.3.5], p. 90**: `(−s)_ℓ = 0` for `ℓ > s`, `(−s)_ℓ = (−1)^ℓ s!/(s − ℓ)!` for
`ℓ ≤ s`. -/
theorem ascPochhammer_eval_neg_nat (s l : ℕ) :
    (s < l → (ascPochhammer ℝ l).eval (-(s : ℝ)) = 0) ∧
      (l ≤ s → (ascPochhammer ℝ l).eval (-(s : ℝ)) = (-1) ^ l * ((s ! : ℝ) / ((s - l)! : ℝ))) := by
  refine ⟨fun h => ascPochhammer_eval_neg_natCast_of_lt h, fun h => ?_⟩
  have e := ascPochhammer_eval_neg_nat_div_factorial s l
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  have hsl : ((s - l)! : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hl] at e
  rw [e, ← Nat.choose_mul_factorial_mul_factorial h]
  push_cast
  field_simp

/-- **[BDeSS09b, §6.3.5], p. 90**: `₂F₁(−s, b; c; z) = ∑_{ℓ ≤ s} (−1)^ℓ C(s, ℓ) (b)_ℓ/(c)_ℓ z^ℓ`. -/
theorem terminating2F1_eq_sum_neg_one_pow (s : ℕ) (b c z : ℝ) :
    terminating2F1 s b c z = ∑ l ∈ range (s + 1), (-1) ^ l * (s.choose l : ℝ) *
      ((ascPochhammer ℝ l).eval b / (ascPochhammer ℝ l).eval c) * z ^ l := by
  rw [terminating2F1_eq_sum_choose]
  refine sum_congr rfl fun l _ => ?_
  rw [neg_pow]
  ring

/-- **[BDeSS09b, §6.3.5], p. 90**: for `b, c > 0`,
`₂F₁(−s, b; c; z) = ∑_{ℓ ≤ s} (−1)^ℓ C(s, ℓ) Γ(b + ℓ) Γ(c)/(Γ(b) Γ(c + ℓ)) z^ℓ`. -/
theorem terminating2F1_eq_sum_Gamma (s : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (z : ℝ) :
    terminating2F1 s b c z = ∑ l ∈ range (s + 1), (-1) ^ l * (s.choose l : ℝ) *
      (Gamma (b + l) * Gamma c / (Gamma b * Gamma (c + l))) * z ^ l := by
  rw [terminating2F1_eq_sum_neg_one_pow]
  refine sum_congr rfl fun l _ => ?_
  rw [(ascPochhammer_eval_eq_Gamma_div hb l).2, (ascPochhammer_eval_eq_Gamma_div hc l).2]
  have h1 := (Gamma_pos_of_pos hb).ne'
  have h2 := (Gamma_pos_of_pos hc).ne'
  have h3 := (Gamma_pos_of_pos (by positivity : 0 < c + l)).ne'
  field_simp

/-! ## The Hermite polynomials as terminating Kummer functions -/

/-- Splitting `∑_{k ≤ 2n}` into the even and the odd `k`. -/
theorem sum_range_two_mul_add_one_eq (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (2 * n + 1), f k =
      ∑ i ∈ range (n + 1), f (2 * i) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    simp only [sum_range_succ]
    ring_nf

/-- **[BDeSS09b, §6.3.1], p. 83**: the Hermite polynomial of even degree as a terminating Kummer
function, `H_{2n}(u) = (−1)ⁿ (2n)!/n! ₁F₁(−n; 1/2; u²)`. -/
theorem physHermite_two_mul_eq_kummerM (n : ℕ) (u : ℝ) :
    physHermite (2 * n) u =
      (-1) ^ n * (((2 * n)! : ℝ) / (n ! : ℝ)) * kummerM (-(n : ℝ)) (1 / 2) (u ^ 2) := by
  rw [physHermite, aeval_eq_sum_range, natDegree_hermite, sum_range_two_mul_add_one_eq,
    kummerM_neg_nat]
  have hodd : ∀ i ∈ range n, (hermite (2 * n)).coeff (2 * i + 1) • (√2 * u) ^ (2 * i + 1) = 0 :=
    fun i _ => by
      rw [coeff_hermite_of_odd_add (by rw [Nat.odd_add']; simp [parity_simps]), zero_smul]
  rw [sum_eq_zero hodd, add_zero, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  obtain ⟨l, rfl⟩ : ∃ l, n = l + i := ⟨n - i, by omega⟩
  have hc := coeff_hermite_of_even_add (n := 2 * (l + i)) (k := 2 * i) (by simp [parity_simps])
  rw [show (2 * (l + i) - 2 * i) / 2 = l by omega, show 2 * (l + i) - 2 * i - 1 = 2 * l - 1 by omega]
    at hc
  rw [hc, zsmul_eq_mul]
  push_cast
  have s2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hC : ((2 * (l + i)).choose (2 * i) : ℝ) =
      ((2 * (l + i))! : ℝ) / (((2 * i)! : ℝ) * ((2 * l)! : ℝ)) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * (l + i)) (k := 2 * i) (by omega)
    rw [show 2 * (l + i) - 2 * i = 2 * l by omega] at this
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast this
  have hD : (((2 * l - 1)‼ : ℕ) : ℝ) = ((2 * l)! : ℝ) / (2 ^ l * (l ! : ℝ)) := by
    rw [eq_div_iff (by positivity), factorial_two_mul_eq_doubleFactorial]
    ring
  have hP : (ascPochhammer ℝ i).eval (1 / 2) = ((2 * i)! : ℝ) / (4 ^ i * (i ! : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    have := factorial_two_mul_eq i
    rw [this]; ring
  have hN : ((l + i).choose i : ℝ) = ((l + i)! : ℝ) / ((i ! : ℝ) * (l ! : ℝ)) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := l + i) (k := i) (by omega)
    rw [show l + i - i = l by omega] at this
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast this
  rw [hC, hD, hP, hN, mul_pow, pow_mul, pow_mul, s2, ← pow_mul, pow_add (-1 : ℝ) l i,
    pow_add (2 : ℝ) l i, show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
  field_simp
  ring_nf
  simp [pow_mul']

/-- **[BDeSS09b, §6.3.1], p. 83**: the Hermite polynomial of odd degree as a terminating Kummer
function, `H_{2n+1}(u) = (−1)ⁿ (2n + 1)!/n! 2u ₁F₁(−n; 3/2; u²)`. -/
theorem physHermite_two_mul_add_one_eq_kummerM (n : ℕ) (u : ℝ) :
    physHermite (2 * n + 1) u =
      (-1) ^ n * (((2 * n + 1)! : ℝ) / (n ! : ℝ)) * (2 * u) *
        kummerM (-(n : ℝ)) (3 / 2) (u ^ 2) := by
  rw [physHermite, aeval_eq_sum_range, natDegree_hermite, sum_range_succ,
    sum_range_two_mul_add_one_eq, kummerM_neg_nat]
  have heven : ∀ i ∈ range (n + 1),
      (hermite (2 * n + 1)).coeff (2 * i) • (√2 * u) ^ (2 * i) = 0 := fun i _ => by
    rw [coeff_hermite_of_odd_add (by rw [Nat.odd_add]; simp [parity_simps]), zero_smul]
  rw [sum_eq_zero heven, zero_add, ← sum_range_succ (fun i =>
    (hermite (2 * n + 1)).coeff (2 * i + 1) • (√2 * u) ^ (2 * i + 1)), mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  obtain ⟨l, rfl⟩ : ∃ l, n = l + i := ⟨n - i, by omega⟩
  have hc := coeff_hermite_of_even_add (n := 2 * (l + i) + 1) (k := 2 * i + 1)
    (by simp [parity_simps])
  rw [show (2 * (l + i) + 1 - (2 * i + 1)) / 2 = l by omega,
    show 2 * (l + i) + 1 - (2 * i + 1) - 1 = 2 * l - 1 by omega] at hc
  rw [hc, zsmul_eq_mul]
  push_cast
  have s2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hC : ((2 * (l + i) + 1).choose (2 * i + 1) : ℝ) =
      ((2 * (l + i) + 1)! : ℝ) / (((2 * i + 1)! : ℝ) * ((2 * l)! : ℝ)) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * (l + i) + 1) (k := 2 * i + 1)
      (by omega)
    rw [show 2 * (l + i) + 1 - (2 * i + 1) = 2 * l by omega] at this
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast this
  have hD : (((2 * l - 1)‼ : ℕ) : ℝ) = ((2 * l)! : ℝ) / (2 ^ l * (l ! : ℝ)) := by
    rw [eq_div_iff (by positivity), factorial_two_mul_eq_doubleFactorial]
    ring
  have hP : (ascPochhammer ℝ i).eval (3 / 2) = ((2 * i + 1)! : ℝ) / (4 ^ i * (i ! : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    have := factorial_two_mul_add_one_eq i
    rw [this]; ring
  have hN : ((l + i).choose i : ℝ) = ((l + i)! : ℝ) / ((i ! : ℝ) * (l ! : ℝ)) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := l + i) (k := i) (by omega)
    rw [show l + i - i = l by omega] at this
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast this
  rw [hC, hD, hP, hN, mul_pow, pow_succ, pow_succ, pow_mul, pow_mul, s2, ← pow_mul,
    pow_add (-1 : ℝ) l i, pow_add (2 : ℝ) l i,
    show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
  field_simp
  ring_nf
  simp [pow_mul', s2]
  ring

/-! ## The closed forms of the series of §6.3.5 -/

/-- **[BDeSS09b, §6.3.5 A)], p. 90**, `k = 2j` even, the closed form of the series over `ℓ`:
`∑_ℓ (−2)^ℓ (ℓ + k/2)! Γ((2ℓ + k + m − 1)/2) Γ((2ℓ + 2k + 2u + m)/2)/((2ℓ + k)! ℓ!
Γ((2ℓ + 2k + m)/2)) |ξ|^{2ℓ} = 2^{−k} √π Γ((m − 1 + k)/2) Γ((2k + m + 2u)/2)/(Γ((k + 1)/2)
Γ((2k + m)/2)) ₂F₂((2k + m + 2u)/2, (m − 1 + k)/2; (2k + m)/2, (k + 1)/2; −|ξ|²/2)`. -/
theorem hasSum_cylSpectrum_even_closed {m : ℕ} (hm : 2 ≤ m) {k j : ℕ} (hk : k = 2 * j) (u : ℕ)
    (y : ℝ) :
    HasSum (fun l : ℕ => (-2 : ℝ) ^ l * ((l + j)! : ℝ) * Gamma ((2 * l + k + m - 1) / 2) *
        Gamma ((2 * l + 2 * k + 2 * u + m) / 2) /
        (((2 * l + k)! : ℝ) * (l ! : ℝ) * Gamma ((2 * l + 2 * k + m) / 2)) * y ^ (2 * l))
      (((2 : ℝ) ^ k)⁻¹ * √π * Gamma ((m - 1 + k) / 2) * Gamma ((2 * k + m + 2 * u) / 2) /
        (Gamma ((k + 1) / 2) * Gamma ((2 * k + m) / 2)) *
        hyp2F2 ((2 * k + m + 2 * u) / 2) ((m - 1 + k) / 2) ((2 * k + m) / 2) ((k + 1) / 2)
          (-y ^ 2 / 2)) := by
  subst hk
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have hA : 0 < ((m : ℝ) - 1 + ((2 * j : ℕ) : ℝ)) / 2 := by push_cast; linarith
  have hB : 0 < (2 * ((2 * j : ℕ) : ℝ) + m + 2 * u) / 2 := by push_cast; linarith
  have hC : 0 < (2 * ((2 * j : ℕ) : ℝ) + m) / 2 := by push_cast; linarith
  have hD : 0 < (((2 * j : ℕ) : ℝ) + 1) / 2 := by push_cast; linarith
  refine ((hasSum_hyp2F2 _ _ hC hD (-y ^ 2 / 2)).mul_left _).congr_fun fun l => ?_
  have e1 : Gamma ((2 * (l : ℝ) + ((2 * j : ℕ) : ℝ) + m - 1) / 2) = (ascPochhammer ℝ l).eval
      (((m : ℝ) - 1 + ((2 * j : ℕ) : ℝ)) / 2) * Gamma (((m : ℝ) - 1 + ((2 * j : ℕ) : ℝ)) / 2) := by
    rw [← Gamma_add_nat_eq_ascPochhammer_mul hA]; congr 1; ring
  have e2 : Gamma ((2 * (l : ℝ) + 2 * ((2 * j : ℕ) : ℝ) + 2 * u + m) / 2) =
      (ascPochhammer ℝ l).eval ((2 * ((2 * j : ℕ) : ℝ) + m + 2 * u) / 2) *
        Gamma ((2 * ((2 * j : ℕ) : ℝ) + m + 2 * u) / 2) := by
    rw [← Gamma_add_nat_eq_ascPochhammer_mul hB]; congr 1; ring
  have e3 : Gamma ((2 * (l : ℝ) + 2 * ((2 * j : ℕ) : ℝ) + m) / 2) =
      (ascPochhammer ℝ l).eval ((2 * ((2 * j : ℕ) : ℝ) + m) / 2) *
        Gamma ((2 * ((2 * j : ℕ) : ℝ) + m) / 2) := by
    rw [← Gamma_add_nat_eq_ascPochhammer_mul hC]; congr 1; ring
  have e5 : (((2 * j : ℕ) : ℝ) + 1) / 2 = 1 / 2 + j := by push_cast; ring
  have e4 : Gamma (1 / 2 + (j : ℝ)) = (ascPochhammer ℝ j).eval (1 / 2) * √π := by
    rw [Gamma_add_nat_eq_ascPochhammer_mul (by norm_num : (0 : ℝ) < 1 / 2), Real.Gamma_one_half_eq]
  have e6 : ((2 * l + 2 * j)! : ℝ) = 4 ^ (j + l) * ((j + l)! : ℝ) *
      ((ascPochhammer ℝ j).eval (1 / 2) * (ascPochhammer ℝ l).eval (1 / 2 + (j : ℝ))) := by
    rw [show 2 * l + 2 * j = 2 * (j + l) by ring, factorial_two_mul_eq, ascPochhammer_eval_add]
  rw [e1, e2, e3, e5, e4, e6, add_comm l j]
  have p1 := (ascPochhammer_pos j (1 / 2 : ℝ) (by norm_num)).ne'
  have p2 := (ascPochhammer_pos l (1 / 2 + (j : ℝ)) (by positivity)).ne'
  have p3 := (ascPochhammer_pos l _ hC).ne'
  have g1 := (Gamma_pos_of_pos hC).ne'
  have hpi : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  rw [show (-2 : ℝ) ^ l = (-1) ^ l * 2 ^ l by rw [← mul_pow]; norm_num,
    show (-y ^ 2 / 2) ^ l = (-1) ^ l * y ^ (2 * l) / 2 ^ l by
      rw [div_pow, neg_pow, ← pow_mul],
    show (4 : ℝ) ^ (j + l) = 2 ^ (2 * j) * 2 ^ l * 2 ^ l by
      rw [pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, pow_mul']; ring]
  push_cast
  field_simp

/-- **[BDeSS09b, §6.3.5 B)], p. 94**, `k = 2j + 1` odd, the closed form of the series over `ℓ`:
`∑_ℓ (−2)^ℓ (ℓ + k/2 − 1/2)! Γ((2ℓ + k + m)/2) Γ((2ℓ + 2k + m + 2u)/2)/((2ℓ + k)! ℓ!
Γ((2ℓ + 2k + m)/2)) |ξ|^{2ℓ} = 2^{−k} √π Γ((k + m)/2) Γ((2k + m + 2u)/2)/(Γ((k + 2)/2)
Γ((2k + m)/2)) ₂F₂((2k + m + 2u)/2, (k + m)/2; (2k + m)/2, (k + 2)/2; −|ξ|²/2)`. -/
theorem hasSum_cylSpectrum_odd_closed {m : ℕ} (hm : 2 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1) (u : ℕ)
    (y : ℝ) :
    HasSum (fun l : ℕ => (-2 : ℝ) ^ l * ((l + j)! : ℝ) * Gamma ((2 * l + k + m) / 2) *
        Gamma ((2 * l + 2 * k + m + 2 * u) / 2) /
        (((2 * l + k)! : ℝ) * (l ! : ℝ) * Gamma ((2 * l + 2 * k + m) / 2)) * y ^ (2 * l))
      (((2 : ℝ) ^ k)⁻¹ * √π * Gamma ((k + m) / 2) * Gamma ((2 * k + m + 2 * u) / 2) /
        (Gamma ((k + 2) / 2) * Gamma ((2 * k + m) / 2)) *
        hyp2F2 ((2 * k + m + 2 * u) / 2) ((k + m) / 2) ((2 * k + m) / 2) ((k + 2) / 2)
          (-y ^ 2 / 2)) := by
  subst hk
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have hA : 0 < (((2 * j + 1 : ℕ) : ℝ) + m) / 2 := by push_cast; linarith
  have hB : 0 < (2 * ((2 * j + 1 : ℕ) : ℝ) + m + 2 * u) / 2 := by push_cast; linarith
  have hC : 0 < (2 * ((2 * j + 1 : ℕ) : ℝ) + m) / 2 := by push_cast; linarith
  have hD : 0 < (((2 * j + 1 : ℕ) : ℝ) + 2) / 2 := by push_cast; linarith
  refine ((hasSum_hyp2F2 _ _ hC hD (-y ^ 2 / 2)).mul_left _).congr_fun fun l => ?_
  have e1 : Gamma ((2 * (l : ℝ) + ((2 * j + 1 : ℕ) : ℝ) + m) / 2) = (ascPochhammer ℝ l).eval
      ((((2 * j + 1 : ℕ) : ℝ) + m) / 2) * Gamma ((((2 * j + 1 : ℕ) : ℝ) + m) / 2) := by
    rw [← Gamma_add_nat_eq_ascPochhammer_mul hA]; congr 1; ring
  have e2 : Gamma ((2 * (l : ℝ) + 2 * ((2 * j + 1 : ℕ) : ℝ) + m + 2 * u) / 2) =
      (ascPochhammer ℝ l).eval ((2 * ((2 * j + 1 : ℕ) : ℝ) + m + 2 * u) / 2) *
        Gamma ((2 * ((2 * j + 1 : ℕ) : ℝ) + m + 2 * u) / 2) := by
    rw [← Gamma_add_nat_eq_ascPochhammer_mul hB]; congr 1; ring
  have e3 : Gamma ((2 * (l : ℝ) + 2 * ((2 * j + 1 : ℕ) : ℝ) + m) / 2) =
      (ascPochhammer ℝ l).eval ((2 * ((2 * j + 1 : ℕ) : ℝ) + m) / 2) *
        Gamma ((2 * ((2 * j + 1 : ℕ) : ℝ) + m) / 2) := by
    rw [← Gamma_add_nat_eq_ascPochhammer_mul hC]; congr 1; ring
  have e5 : (((2 * j + 1 : ℕ) : ℝ) + 2) / 2 = 3 / 2 + j := by push_cast; ring
  have e4 : Gamma (3 / 2 + (j : ℝ)) = (ascPochhammer ℝ j).eval (3 / 2) * (√π / 2) := by
    rw [Gamma_add_nat_eq_ascPochhammer_mul (by norm_num : (0 : ℝ) < 3 / 2),
      show Gamma (3 / 2) = Gamma (1 / 2 + 1) by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have e6 : ((2 * l + (2 * j + 1))! : ℝ) = 4 ^ (j + l) * ((j + l)! : ℝ) *
      ((ascPochhammer ℝ j).eval (3 / 2) * (ascPochhammer ℝ l).eval (3 / 2 + (j : ℝ))) := by
    rw [show 2 * l + (2 * j + 1) = 2 * (j + l) + 1 by ring, factorial_two_mul_add_one_eq,
      ascPochhammer_eval_add]
  rw [e1, e2, e3, e5, e4, e6, add_comm l j]
  have p1 := (ascPochhammer_pos j (3 / 2 : ℝ) (by norm_num)).ne'
  have p2 := (ascPochhammer_pos l (3 / 2 + (j : ℝ)) (by positivity)).ne'
  have p3 := (ascPochhammer_pos l _ hC).ne'
  have g1 := (Gamma_pos_of_pos hC).ne'
  have hpi : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  rw [show (-2 : ℝ) ^ l = (-1) ^ l * 2 ^ l by rw [← mul_pow]; norm_num,
    show (-y ^ 2 / 2) ^ l = (-1) ^ l * y ^ (2 * l) / 2 ^ l by
      rw [div_pow, neg_pow, ← pow_mul],
    show (4 : ℝ) ^ (j + l) = 2 ^ (2 * j) * 2 ^ l * 2 ^ l by
      rw [pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, pow_mul']; ring,
    pow_succ]
  push_cast
  field_simp

end ClassicalAnalysis

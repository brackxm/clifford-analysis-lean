/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.ODE.BesselRegularSolution
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The solutions of the Clifford–Fourier system polynomial in `s`

Clifford-free.  [DBDS11, §4.1, pp. 10–12, and §5.1, pp. 21–22].  The scalar form (4.2) of the
Clifford–Fourier system for `K⁺ = f(s, t) + (x ∧ y) g(s, t)`, `a = ±1`, is, on `t > 0`,

`∂_s f + t ∂_t g + (m − 1) g = a f(−s, t)`,  `∂_s g − (1/t) ∂_t f = a g(−s, t)`
(`IsCFSystemSolution`).  For `f = ∑_{p<N} sᵖ F_p(t)`, `g = ∑_{p<N} sᵖ G_p(t)` it is equivalent to
the
coefficient system (4.3)–(4.4) (`cfSystem_coeff`, indexed by the power `p = k − j` of `s`), and its
solutions with coefficients regular at `t = 0` (continuous on `[0, ∞)`) are exactly the
combinations `∑_{i<N} cᵢ (f^i, g^i)` (`eq_sum_cfClass_of_isCFSystemSolution`), with, `ν = (m −
3)/2`,

`f^i = −i H^{i−1}_ν(s, t²) + a (−1)ⁱ H^i_ν(s, t²)`,  `g^i = H^i_{ν+1}(s, t²)`

(`cfClassF`, `cfSolG`; `f^i_m`, `g^i_m` of p. 12, independent of `k`), for `N ≤ m − 1` — the range
`k ≤ m − 2` of the paper.  The proof: the top coefficients `(G_{N−1}, F_{N−1})` solve the Bessel
system of `ClassicalAnalysis/ODE/BesselRegularSolution.lean`, hence are `c (J̃_{ν+1}, α J̃_ν)`,
the top coefficients of `c (g^{N−1}, f^{N−1})`; subtracting lowers the degree.

The odd-dimensional system (5.2) for `U + I V`, `Z + I T` is the pair of systems of the even form
for
`(U + V, Z + T)` with `a` and `(U − V, Z − T)` with `−a` (`isCFOddSystemSolution_iff`), whence its
general solution `U + I V = ∑ (eᵢ f̃^i + I ēᵢ a (−1)ⁱ f̂^i)`, `Z + I T = ∑ eᵢ g^i`, `eᵢ ∈ ℂ`
(`eq_sum_cfClassOdd_of_isCFOddSystemSolution`).

## Main results

* `isCFSystemSolution_cfClass` — `(f^i, g^i)` solves (4.2), `i ≤ m − 2`.
* `cfSystem_coeff` — **(4.3), (4.4)** for a polynomial solution.
* `besselODE_besselRatio` — `t h″ + m h′ + t h = (2b − m + 1) t J̃_{b+1}(t)` for `h = J̃_b`;
  `cfSystem_secondOrder` — **(4.5)**.
* `eq_sum_cfClass_of_isCFSystemSolution` — **the general solution of §4.1**.
* `isCFOddSystemSolution_iff`, `isCFOddSystemSolution_cfClassOdd`,
  `eq_sum_cfClassOdd_of_isCFOddSystemSolution` — **§5.1**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Finset Filter Topology
open scoped Nat ComplexConjugate

namespace ClassicalAnalysis

/-! ## The class `(f^i, g^i)` -/

/-- **`f^i(s, t) = −i H^{i−1}_ν(s, t²) + a (−1)ⁱ H^i_ν(s, t²)`**, `ν = (m − 3)/2` [DBDS11, p. 12].
-/
def cfClassF (a : ℝ) (m i : ℕ) (s t : ℝ) : ℝ :=
  -(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) s (t ^ 2) +
    a * (-1) ^ i * besselRatioProfile i (((m : ℝ) - 3) / 2) s (t ^ 2)

/-- **`g^i(s, t) = H^i_{ν+1}(s, t²)`**, `ν = (m − 3)/2` [DBDS11, p. 12]. -/
def cfSolG (m i : ℕ) (s t : ℝ) : ℝ := besselRatioProfile i (((m : ℝ) - 3) / 2 + 1) s (t ^ 2)

/-- **The system (4.2)** on `t > 0`: `∂_s f + t ∂_t g + (m − 1) g = a f(−s, t)`,
`∂_s g − (1/t) ∂_t f = a g(−s, t)`, the partial derivatives existing. -/
def IsCFSystemSolution (m : ℕ) (a : ℝ) (f g : ℝ → ℝ → ℝ) : Prop :=
  ∀ s, ∀ t > 0, ∃ fs ft gs gt : ℝ, HasDerivAt (fun s => f s t) fs s ∧
    HasDerivAt (fun t => f s t) ft t ∧ HasDerivAt (fun s => g s t) gs s ∧
    HasDerivAt (fun t => g s t) gt t ∧
    fs + t * gt + ((m : ℝ) - 1) * g s t = a * f (-s) t ∧ gs - 1 / t * ft = a * g (-s) t

/-- The solutions form a real vector space: `(f − c f', g − c g')`. -/
theorem IsCFSystemSolution.sub_smul {m : ℕ} {a : ℝ} {f g f' g' : ℝ → ℝ → ℝ}
    (h : IsCFSystemSolution m a f g) (h' : IsCFSystemSolution m a f' g') (c : ℝ) :
    IsCFSystemSolution m a (fun s t => f s t - c * f' s t) (fun s t => g s t - c * g' s t) := by
  intro s t ht
  obtain ⟨fs, ft, gs, gt, h1, h2, h3, h4, e1, e2⟩ := h s t ht
  obtain ⟨fs', ft', gs', gt', h1', h2', h3', h4', e1', e2'⟩ := h' s t ht
  exact ⟨fs - c * fs', ft - c * ft', gs - c * gs', gt - c * gt', h1.sub (h1'.const_mul c),
    h2.sub (h2'.const_mul c), h3.sub (h3'.const_mul c), h4.sub (h4'.const_mul c),
    by linear_combination e1 - c * e1', by linear_combination e2 - c * e2'⟩

/-- Scaling of a solution. -/
theorem IsCFSystemSolution.smul {m : ℕ} {a : ℝ} {f g : ℝ → ℝ → ℝ}
    (h : IsCFSystemSolution m a f g) (c : ℝ) :
    IsCFSystemSolution m a (fun s t => c * f s t) (fun s t => c * g s t) := by
  intro s t ht
  obtain ⟨fs, ft, gs, gt, h1, h2, h3, h4, e1, e2⟩ := h s t ht
  exact ⟨c * fs, c * ft, c * gs, c * gt, h1.const_mul c, h2.const_mul c, h3.const_mul c,
    h4.const_mul c, by linear_combination c * e1, by linear_combination c * e2⟩

/-- Sums of solutions. -/
theorem IsCFSystemSolution.add {m : ℕ} {a : ℝ} {f g f' g' : ℝ → ℝ → ℝ}
    (h : IsCFSystemSolution m a f g) (h' : IsCFSystemSolution m a f' g') :
    IsCFSystemSolution m a (fun s t => f s t + f' s t) (fun s t => g s t + g' s t) := by
  intro s t ht
  obtain ⟨fs, ft, gs, gt, h1, h2, h3, h4, e1, e2⟩ := h s t ht
  obtain ⟨fs', ft', gs', gt', h1', h2', h3', h4', e1', e2'⟩ := h' s t ht
  exact ⟨fs + fs', ft + ft', gs + gs', gt + gt', h1.add h1', h2.add h2', h3.add h3', h4.add h4',
    by linear_combination e1 + e1', by linear_combination e2 + e2'⟩

theorem div_two_lt_of_le_sub_two {m i : ℕ} (hm : 2 ≤ m) (hi : i ≤ m - 2) :
    ((i / 2 : ℕ) : ℝ) < ((m : ℝ) - 3) / 2 + 1 := by
  have h : 2 * (i / 2) ≤ m - 2 := (Nat.mul_div_le i 2).trans hi
  have h' : (2 : ℝ) * ((i / 2 : ℕ) : ℝ) ≤ (m : ℝ) - 2 := by
    have := (Nat.cast_le (α := ℝ)).2 h; push_cast [Nat.cast_sub hm] at this; linarith
  linarith

/-- `t ↦ H^n_μ(s, t²)` has the derivative `−t H^n_{μ+1}(s, t²)`. -/
theorem hasDerivAt_besselRatioProfile_sq {n : ℕ} {μ : ℝ} (hμ : ((n / 2 : ℕ) : ℝ) < μ + 1)
    (s t : ℝ) :
    HasDerivAt (fun t => besselRatioProfile n μ s (t ^ 2))
      (-(t * besselRatioProfile n (μ + 1) s (t ^ 2))) t := by
  have h := (hasDerivAt_besselRatioProfile_q_div_two hμ s (t ^ 2)).comp t (hasDerivAt_pow 2 t)
  exact h.congr_deriv (by push_cast; ring)

private theorem neg_one_pow_sub_one_mul' (i : ℕ) (r : ℝ) :
    (-1 : ℝ) ^ (i - 1) * (-(i : ℝ) * r) = -((-1) ^ i * (-(i : ℝ) * r)) := by
  rcases i with _ | i
  · simp
  · rw [show i + 1 - 1 = i by omega, pow_succ]; ring

/-- **The class solves (4.2)**: `(f^i, g^i)` for `i ≤ m − 2`, `a² = 1`. -/
theorem isCFSystemSolution_cfClass {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ^ 2 = 1) {i : ℕ}
    (hi : i ≤ m - 2) : IsCFSystemSolution m a (cfClassF a m i) (cfSolG m i) := by
  set ν := ((m : ℝ) - 3) / 2 with hν
  have hi2 := div_two_lt_of_le_sub_two hm hi
  have hi1 : (((i - 1) / 2 : ℕ) : ℝ) < ν + 1 :=
    lt_of_le_of_lt (by exact_mod_cast Nat.div_le_div_right (Nat.sub_le i 1)) hi2
  intro s t ht
  refine ⟨-(i : ℝ) * (((i - 1 : ℕ) : ℝ) * besselRatioProfile (i - 1 - 1) ν s (t ^ 2)) +
      a * (-1) ^ i * ((i : ℝ) * besselRatioProfile (i - 1) ν s (t ^ 2)),
    -(i : ℝ) * -(t * besselRatioProfile (i - 1) (ν + 1) s (t ^ 2)) +
      a * (-1) ^ i * -(t * besselRatioProfile i (ν + 1) s (t ^ 2)),
    (i : ℝ) * besselRatioProfile (i - 1) (ν + 1) s (t ^ 2),
    -(t * besselRatioProfile i (ν + 1 + 1) s (t ^ 2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_besselRatioProfile_s (i - 1) ν (t ^ 2) s).const_mul _).add
      ((hasDerivAt_besselRatioProfile_s i ν (t ^ 2) s).const_mul _)
  · exact ((hasDerivAt_besselRatioProfile_sq hi1 s t).const_mul _).add
      ((hasDerivAt_besselRatioProfile_sq hi2 s t).const_mul _)
  · exact hasDerivAt_besselRatioProfile_s i (ν + 1) (t ^ 2) s
  · exact hasDerivAt_besselRatioProfile_sq (by linarith) s t
  · have hr := besselRatioProfile_recurrence hi2 s (t ^ 2)
    have e : (i : ℝ) * ((i - 1 : ℕ) : ℝ) = (i : ℝ) * ((i : ℝ) - 1) := by
      rcases i with _ | i
      · simp
      · push_cast; ring
    have hn := neg_one_pow_sub_one_mul' i (besselRatioProfile (i - 1) ν s (t ^ 2))
    have hp : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [cfClassF, cfSolG, besselRatioProfile_neg, ← hν]
    rw [show i - 1 - 1 = i - 2 by omega, show ν + 1 + 1 = ν + 2 by ring,
      show (m : ℝ) - 1 = 2 * (ν + 1) by rw [hν]; ring]
    linear_combination hr - besselRatioProfile (i - 2) ν s (t ^ 2) * e - a * hn -
      besselRatioProfile i ν s (t ^ 2) * ha - a ^ 2 * besselRatioProfile i ν s (t ^ 2) * hp
  · simp only [cfSolG, besselRatioProfile_neg, ← hν]
    field_simp
    ring

/-! ## Polynomial solutions: the coefficient system -/

/-- `∑_{p ≤ N} p s^{p−1} c_p = ∑_{p ≤ N} sᵖ (p + 1) c_{p+1}`, the top term being `0`. -/
theorem sum_range_succ_deriv_pow (N : ℕ) (s : ℝ) (c : ℕ → ℝ) :
    ∑ p ∈ range (N + 1), (p : ℝ) * s ^ (p - 1) * c p =
      ∑ p ∈ range (N + 1), s ^ p * (if p < N then ((p : ℝ) + 1) * c (p + 1) else 0) := by
  rw [sum_range_succ', sum_range_succ]
  simp only [Nat.cast_zero, zero_mul, add_zero, lt_self_iff_false, ↓reduceIte, mul_zero]
  refine sum_congr rfl fun p hp => ?_
  rw [show p + 1 - 1 = p by omega]; simp only [mem_range.1 hp, ↓reduceIte]; push_cast; ring

/-- A polynomial vanishing on `ℝ` has zero coefficients. -/
theorem eq_zero_of_forall_sum_pow_eq_zero {N : ℕ} {A : ℕ → ℝ}
    (h : ∀ s : ℝ, ∑ p ∈ range N, s ^ p * A p = 0) : ∀ p < N, A p = 0 := by
  set P : Polynomial ℝ := ∑ p ∈ range N, Polynomial.C (A p) * Polynomial.X ^ p with hPdef
  have hP : P = 0 := Polynomial.funext fun s => by
    simp only [hPdef, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    rw [← h s]; exact sum_congr rfl fun p _ => mul_comm _ _
  intro p hp
  have := congrArg (fun P : Polynomial ℝ => P.coeff p) hP
  simp only [hPdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rw [sum_ite_eq] at this
  simpa [mem_range.2 hp] using this

private theorem hasDerivAt_sum_pow_s (N : ℕ) (H : ℕ → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∑ p ∈ range N, s ^ p * H p)
      (∑ p ∈ range N, (p : ℝ) * s ^ (p - 1) * H p) s := by
  have h := HasDerivAt.sum (u := range N) (fun p _ => (hasDerivAt_pow p s).mul_const (H p))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [Finset.sum_apply]

private theorem hasDerivAt_sum_pow_t {N : ℕ} {H : ℕ → ℝ → ℝ} {t : ℝ}
    (hH : ∀ p, DifferentiableAt ℝ (H p) t) (s : ℝ) :
    HasDerivAt (fun t => ∑ p ∈ range N, s ^ p * H p t)
      (∑ p ∈ range N, s ^ p * deriv (H p) t) t := by
  have h := HasDerivAt.sum (u := range N) (fun p _ => (hH p).hasDerivAt.const_mul (s ^ p))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [Finset.sum_apply]

/-- **(4.3), (4.4)**: for a solution `f = ∑_{p≤N} sᵖ F_p(t)`, `g = ∑_{p≤N} sᵖ G_p(t)` of (4.2), with
`p = k − j` the power of `s` and `F_{N+1} = G_{N+1} = 0`:
`(p + 1) F_{p+1} + t G_p′ + (m − 1) G_p = a (−1)ᵖ F_p`, `(p + 1) G_{p+1} − (1/t) F_p′ = a (−1)ᵖ
G_p`. -/
theorem cfSystem_coeff {m : ℕ} {a : ℝ} {N : ℕ} {f g : ℝ → ℝ → ℝ} {F G : ℕ → ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hF : ∀ p, DifferentiableAt ℝ (F p) t) (hG : ∀ p, DifferentiableAt ℝ (G p) t)
    (hf : ∀ s, ∀ t > 0, f s t = ∑ p ∈ range (N + 1), s ^ p * F p t)
    (hg : ∀ s, ∀ t > 0, g s t = ∑ p ∈ range (N + 1), s ^ p * G p t)
    (h : IsCFSystemSolution m a f g) :
    ∀ p ≤ N, (if p < N then ((p : ℝ) + 1) * F (p + 1) t else 0) + t * deriv (G p) t +
        ((m : ℝ) - 1) * G p t = a * (-1) ^ p * F p t ∧
      (if p < N then ((p : ℝ) + 1) * G (p + 1) t else 0) - 1 / t * deriv (F p) t =
        a * (-1) ^ p * G p t := by
  have hev : ∀ (w : ℝ → ℝ → ℝ) (H : ℕ → ℝ → ℝ),
      (∀ s, ∀ t > 0, w s t = ∑ p ∈ range (N + 1), s ^ p * H p t) → ∀ s,
        (fun t => w s t) =ᶠ[𝓝 t] fun t => ∑ p ∈ range (N + 1), s ^ p * H p t :=
    fun w H hw s => eventually_of_mem (Ioi_mem_nhds ht) fun t' ht' => hw s t' ht'
  have hS : ∀ (w : ℝ → ℝ → ℝ) (H : ℕ → ℝ → ℝ),
      (∀ s, ∀ t > 0, w s t = ∑ p ∈ range (N + 1), s ^ p * H p t) → ∀ s,
        HasDerivAt (fun s => w s t) (∑ p ∈ range (N + 1), (p : ℝ) * s ^ (p - 1) * H p t) s :=
    fun w H hw s => by
      have e : (fun s => w s t) = fun s => ∑ p ∈ range (N + 1), s ^ p * H p t :=
        funext fun s => hw s t ht
      rw [e]; exact hasDerivAt_sum_pow_s (N + 1) (fun p => H p t) s
  have key : ∀ s, ∃ fs ft gs gt : ℝ, fs = ∑ p ∈ range (N + 1), (p : ℝ) * s ^ (p - 1) * F p t ∧
      ft = ∑ p ∈ range (N + 1), s ^ p * deriv (F p) t ∧
      gs = ∑ p ∈ range (N + 1), (p : ℝ) * s ^ (p - 1) * G p t ∧
      gt = ∑ p ∈ range (N + 1), s ^ p * deriv (G p) t ∧
      fs + t * gt + ((m : ℝ) - 1) * g s t = a * f (-s) t ∧ gs - 1 / t * ft = a * g (-s) t := by
    intro s
    obtain ⟨fs, ft, gs, gt, h1, h2, h3, h4, e1, e2⟩ := h s t ht
    exact ⟨fs, ft, gs, gt, h1.unique (hS f F hf s),
      h2.unique ((hasDerivAt_sum_pow_t hF s).congr_of_eventuallyEq (hev f F hf s)),
      h3.unique (hS g G hg s),
      h4.unique ((hasDerivAt_sum_pow_t hG s).congr_of_eventuallyEq (hev g G hg s)), e1, e2⟩
  have hneg : ∀ (H : ℕ → ℝ → ℝ) (s : ℝ), ∑ p ∈ range (N + 1), (-s) ^ p * H p t =
      ∑ p ∈ range (N + 1), s ^ p * ((-1) ^ p * H p t) :=
    fun H s => sum_congr rfl fun p _ => by rw [neg_pow]; ring
  have hA := eq_zero_of_forall_sum_pow_eq_zero (N := N + 1)
    (A := fun p => (if p < N then ((p : ℝ) + 1) * F (p + 1) t else 0) + t * deriv (G p) t +
      ((m : ℝ) - 1) * G p t - a * ((-1) ^ p * F p t)) fun s => by
    obtain ⟨fs, ft, gs, gt, rfl, rfl, rfl, rfl, e1, -⟩ := key s
    rw [hg s t ht, hf (-s) t ht, hneg, sum_range_succ_deriv_pow] at e1
    have : ∑ p ∈ range (N + 1), s ^ p * ((if p < N then ((p : ℝ) + 1) * F (p + 1) t else 0) +
        t * deriv (G p) t + ((m : ℝ) - 1) * G p t - a * ((-1) ^ p * F p t)) =
        ∑ p ∈ range (N + 1), s ^ p * (if p < N then ((p : ℝ) + 1) * F (p + 1) t else 0) +
          t * ∑ p ∈ range (N + 1), s ^ p * deriv (G p) t +
          ((m : ℝ) - 1) * ∑ p ∈ range (N + 1), s ^ p * G p t -
          a * ∑ p ∈ range (N + 1), s ^ p * ((-1) ^ p * F p t) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [this]; linarith
  have hB := eq_zero_of_forall_sum_pow_eq_zero (N := N + 1)
    (A := fun p => (if p < N then ((p : ℝ) + 1) * G (p + 1) t else 0) - 1 / t * deriv (F p) t -
      a * ((-1) ^ p * G p t)) fun s => by
    obtain ⟨fs, ft, gs, gt, rfl, rfl, rfl, rfl, -, e2⟩ := key s
    rw [hg (-s) t ht, hneg, sum_range_succ_deriv_pow] at e2
    have : ∑ p ∈ range (N + 1), s ^ p * ((if p < N then ((p : ℝ) + 1) * G (p + 1) t else 0) -
        1 / t * deriv (F p) t - a * ((-1) ^ p * G p t)) =
        ∑ p ∈ range (N + 1), s ^ p * (if p < N then ((p : ℝ) + 1) * G (p + 1) t else 0) -
          1 / t * ∑ p ∈ range (N + 1), s ^ p * deriv (F p) t -
          a * ∑ p ∈ range (N + 1), s ^ p * ((-1) ^ p * G p t) := by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [this]; linarith
  intro p hp
  have a1 := hA p (by omega)
  have b1 := hB p (by omega)
  exact ⟨by linarith, by linarith⟩

/-! ## The coefficients of the profiles -/

/-- The coefficient of `sᵖ` in `H^n_μ(s, q)`. -/
def besselRatioProfileSCoeff (n : ℕ) (μ : ℝ) (p : ℕ) (q : ℝ) : ℝ :=
  ∑ l ∈ range (n / 2 + 1), if n - 2 * l = p then
    (n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ)) * besselRatio (μ - l) q else 0

theorem besselRatioProfile_eq_sum_coeff (n : ℕ) (μ s q : ℝ) {M : ℕ} (hM : n < M) :
    besselRatioProfile n μ s q = ∑ p ∈ range M, s ^ p * besselRatioProfileSCoeff n μ p q := by
  simp only [besselRatioProfileSCoeff, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  unfold besselRatioProfile
  refine sum_congr rfl fun l _ => ?_
  rw [sum_ite_eq]
  simp only [Finset.mem_range, show n - 2 * l < M by omega, ↓reduceIte]
  ring

theorem besselRatioProfileSCoeff_of_lt {n p : ℕ} (μ q : ℝ) (h : n < p) :
    besselRatioProfileSCoeff n μ p q = 0 :=
  sum_eq_zero fun l _ => by simp only [show ¬(n - 2 * l = p) by omega, ↓reduceIte]

theorem besselRatioProfileSCoeff_self (n : ℕ) (μ q : ℝ) :
    besselRatioProfileSCoeff n μ n q = besselRatio μ q := by
  unfold besselRatioProfileSCoeff
  rw [sum_eq_single 0]
  · have : (n ! : ℝ) ≠ 0 := by positivity
    simp [this]
  · intro l hl hl0
    have : 2 * l ≤ n := by have := mem_range.1 hl; omega
    simp only [show ¬(n - 2 * l = n) by omega, ↓reduceIte]
  · simp

theorem differentiable_besselRatioProfileCoeff {n : ℕ} {μ : ℝ} (hμ : ((n / 2 : ℕ) : ℝ) < μ + 1)
    (p : ℕ) : Differentiable ℝ fun t => besselRatioProfileSCoeff n μ p (t ^ 2) := by
  unfold besselRatioProfileSCoeff
  refine Differentiable.fun_sum fun l hl => ?_
  have hl' : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
  have hd := differentiable_besselRatio (μ := μ - l) (by linarith)
  split_ifs
  · fun_prop
  · fun_prop

/-- The coefficient of `sᵖ` in `f^i`. -/
def cfClassFCoeff (a : ℝ) (m i p : ℕ) (t : ℝ) : ℝ :=
  -(i : ℝ) * besselRatioProfileSCoeff (i - 1) (((m : ℝ) - 3) / 2) p (t ^ 2) +
    a * (-1) ^ i * besselRatioProfileSCoeff i (((m : ℝ) - 3) / 2) p (t ^ 2)

/-- **The class as polynomials in `s`**: `f^i = ∑_{p≤i} sᵖ Φ_p(t)`. -/
theorem cfClassF_eq_sum (a : ℝ) (m i : ℕ) (s t : ℝ) :
    cfClassF a m i s t = ∑ p ∈ range (i + 1), s ^ p * cfClassFCoeff a m i p t := by
  rw [cfClassF, besselRatioProfile_eq_sum_coeff (i - 1) _ s _ (M := i + 1) (by omega),
    besselRatioProfile_eq_sum_coeff i _ s _ (M := i + 1) (by omega), mul_sum, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by rw [cfClassFCoeff]; ring

theorem cfSolG_eq_sum (m i : ℕ) (s t : ℝ) :
    cfSolG m i s t = ∑ p ∈ range (i + 1),
      s ^ p * besselRatioProfileSCoeff i (((m : ℝ) - 3) / 2 + 1) p (t ^ 2) :=
  besselRatioProfile_eq_sum_coeff i _ s _ (by omega)

/-- The top coefficient of `f^i` is `a (−1)ⁱ J̃_ν(t)`. -/
theorem cfClassFCoeff_self (a : ℝ) (m i : ℕ) (t : ℝ) :
    cfClassFCoeff a m i i t = a * (-1) ^ i * besselRatio (((m : ℝ) - 3) / 2) (t ^ 2) := by
  rw [cfClassFCoeff, besselRatioProfileSCoeff_self]
  rcases i with _ | i
  · simp
  · rw [besselRatioProfileSCoeff_of_lt _ _ (by omega)]; ring

theorem differentiable_cfClassFCoeff (a : ℝ) {m i : ℕ} (hm : 2 ≤ m) (hi : i ≤ m - 2) (p : ℕ) :
    Differentiable ℝ (cfClassFCoeff a m i p) := by
  have hi2 := div_two_lt_of_le_sub_two hm hi
  have hi1 : (((i - 1) / 2 : ℕ) : ℝ) < ((m : ℝ) - 3) / 2 + 1 :=
    lt_of_le_of_lt (by exact_mod_cast Nat.div_le_div_right (Nat.sub_le i 1)) hi2
  have h1 := differentiable_besselRatioProfileCoeff hi1 p
  have h2 := differentiable_besselRatioProfileCoeff hi2 p
  unfold cfClassFCoeff
  fun_prop

/-! ## The general solution -/

/-- **Polynomials in `s` of degree `< N` with coefficients regular at `t = 0`**: continuous on
`[0, ∞)` and differentiable on `t > 0`. -/
def IsRegularPolyPair (N : ℕ) (f g : ℝ → ℝ → ℝ) : Prop :=
  ∃ F G : ℕ → ℝ → ℝ, (∀ p, ContinuousOn (F p) (Ici 0) ∧ ContinuousOn (G p) (Ici 0) ∧
    ∀ t > 0, DifferentiableAt ℝ (F p) t ∧ DifferentiableAt ℝ (G p) t) ∧
    ∀ s, ∀ t > 0, f s t = ∑ p ∈ range N, s ^ p * F p t ∧ g s t = ∑ p ∈ range N, s ^ p * G p t

theorem eq_one_or_eq_neg_one_of_sq {a : ℝ} (ha : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  have : (a - 1) * (a + 1) = 0 := by linear_combination ha
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- **[DBDS11, §4.1, p. 12]: the general solution.**  For `m ≥ 2`, `a = ±1` and `N ≤ m − 1`, a
solution `(f, g)` of (4.2), polynomial in `s` of degree `< N` with coefficients regular at
`t = 0`, is `∑_{i<N} cᵢ (f^i, g^i)` on `t > 0`. -/
theorem eq_sum_cfClass_of_isCFSystemSolution {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ^ 2 = 1) :
    ∀ N ≤ m - 1, ∀ f g, IsRegularPolyPair N f g → IsCFSystemSolution m a f g →
      ∃ c : ℕ → ℝ, ∀ s, ∀ t > 0, f s t = ∑ i ∈ range N, c i * cfClassF a m i s t ∧
        g s t = ∑ i ∈ range N, c i * cfSolG m i s t := by
  intro N
  induction N with
  | zero =>
    rintro - f g ⟨F, G, -, hrep⟩ -
    exact ⟨0, fun s t ht => by simpa using hrep s t ht⟩
  | succ N ih =>
    rintro hN f g ⟨F, G, hreg, hrep⟩ hsol
    set ν := ((m : ℝ) - 3) / 2 with hν
    set α := a * (-1) ^ N with hα
    have hα1 : |α| = 1 := by
      rcases eq_one_or_eq_neg_one_of_sq ha with rfl | rfl <;> simp [hα]
    have htop : ∀ t > 0, ((m : ℝ) - 1) * G N t + t * deriv (G N) t = α * F N t ∧
        deriv (F N) t = -(α * t * G N t) := by
      intro t ht
      have hc := cfSystem_coeff ht (fun p => ((hreg p).2.2 t ht).1)
        (fun p => ((hreg p).2.2 t ht).2) (fun s t ht => (hrep s t ht).1)
        (fun s t ht => (hrep s t ht).2) hsol N le_rfl
      simp only [lt_self_iff_false, ↓reduceIte, zero_add, zero_sub] at hc
      refine ⟨by rw [hα]; linarith [hc.1], ?_⟩
      have h2 := hc.2
      field_simp at h2
      rw [hα]; linarith
    have h0 := eq_besselRatio_of_besselSystem hm hα1 (u := G N) (v := F N)
      (du := fun t => deriv (G N) t) (dv := fun t => deriv (F N) t) (hreg N).2.1 (hreg N).1
      (fun t ht => ((hreg N).2.2 t ht).2.hasDerivAt)
      (fun t ht => ((hreg N).2.2 t ht).1.hasDerivAt) (fun t ht => (htop t ht).1)
      (fun t ht => (htop t ht).2)
    set c₀ := α * F N 0 / besselRatio ν 0 with hc₀
    have hNm : N ≤ m - 2 := by omega
    have hsol' := hsol.sub_smul (isCFSystemSolution_cfClass hm ha hNm) c₀
    have hdG := differentiable_besselRatioProfileCoeff (n := N) (μ := ν + 1)
      (by have := div_two_lt_of_le_sub_two hm hNm; linarith)
    have hrep' : ∀ s, ∀ t > 0, f s t - c₀ * cfClassF a m N s t =
        ∑ p ∈ range N, s ^ p * (F p t - c₀ * cfClassFCoeff a m N p t) ∧
        g s t - c₀ * cfSolG m N s t =
        ∑ p ∈ range N, s ^ p * (G p t - c₀ * besselRatioProfileSCoeff N (ν + 1) p (t ^ 2)) := by
      intro s t ht
      constructor
      · rw [(hrep s t ht).1, cfClassF_eq_sum, mul_sum, ← sum_sub_distrib, sum_range_succ,
          cfClassFCoeff_self, (h0 t ht).2,
          sum_congr rfl fun p _ => show s ^ p * F p t - c₀ * (s ^ p * cfClassFCoeff a m N p t) =
            s ^ p * (F p t - c₀ * cfClassFCoeff a m N p t) by ring]
        ring
      · rw [(hrep s t ht).2, cfSolG_eq_sum, mul_sum, ← sum_sub_distrib, sum_range_succ,
          besselRatioProfileSCoeff_self, (h0 t ht).1,
          sum_congr rfl fun p _ => show s ^ p * G p t -
            c₀ * (s ^ p * besselRatioProfileSCoeff N (ν + 1) p (t ^ 2)) =
            s ^ p * (G p t - c₀ * besselRatioProfileSCoeff N (ν + 1) p (t ^ 2)) by ring]
        ring
    obtain ⟨c', hc'⟩ := ih (by omega) _ _ ⟨fun p t => F p t - c₀ * cfClassFCoeff a m N p t,
      fun p t => G p t - c₀ * besselRatioProfileSCoeff N (ν + 1) p (t ^ 2),
      fun p => ⟨(hreg p).1.sub (continuousOn_const.mul
          (differentiable_cfClassFCoeff a hm hNm p).continuous.continuousOn),
        (hreg p).2.1.sub (continuousOn_const.mul (hdG p).continuous.continuousOn),
        fun t ht => ⟨((hreg p).2.2 t ht).1.sub
          ((differentiable_cfClassFCoeff a hm hNm p t).const_mul c₀),
          ((hreg p).2.2 t ht).2.sub ((hdG p t).const_mul c₀)⟩⟩, hrep'⟩ hsol'
    refine ⟨fun i => if i = N then c₀ else c' i, fun s t ht => ⟨?_, ?_⟩⟩
    · have := (hc' s t ht).1
      have hs : ∑ i ∈ range N, (if i = N then c₀ else c' i) * cfClassF a m i s t =
          ∑ i ∈ range N, c' i * cfClassF a m i s t :=
        sum_congr rfl fun i hi => by simp [(Finset.mem_range.1 hi).ne]
      rw [sum_range_succ, hs, ← this]
      simp only [↓reduceIte]
      ring
    · have := (hc' s t ht).2
      have hs : ∑ i ∈ range N, (if i = N then c₀ else c' i) * cfSolG m i s t =
          ∑ i ∈ range N, c' i * cfSolG m i s t :=
        sum_congr rfl fun i hi => by simp [(Finset.mem_range.1 hi).ne]
      rw [sum_range_succ, hs, ← this]
      simp only [↓reduceIte]
      ring

/-! ## The second-order equations of p. 11 -/

/-- **The Bessel identity of p. 11**: `h = J̃_b` satisfies
`t h″ + m h′ + t h = (2b − m + 1) t J̃_{b+1}(t)`, `t J̃_{b+1}(t) = t^{−b} J_{b+1}(t)` for `t > 0`.
-/
theorem besselODE_besselRatio {b : ℝ} (hb : -1 < b) (m t : ℝ) :
    HasDerivAt (fun t => besselRatio b (t ^ 2)) (-(t * besselRatio (b + 1) (t ^ 2))) t ∧
      HasDerivAt (fun t => -(t * besselRatio (b + 1) (t ^ 2)))
        (-besselRatio (b + 1) (t ^ 2) + t ^ 2 * besselRatio (b + 2) (t ^ 2)) t ∧
      t * (-besselRatio (b + 1) (t ^ 2) + t ^ 2 * besselRatio (b + 2) (t ^ 2)) +
          m * -(t * besselRatio (b + 1) (t ^ 2)) + t * besselRatio b (t ^ 2) =
        (2 * b - m + 1) * (t * besselRatio (b + 1) (t ^ 2)) ∧
      (0 < t → t * besselRatio (b + 1) (t ^ 2) = t ^ (-b) * besselJ (b + 1) t) := by
  refine ⟨hasDerivAt_besselRatio_sq hb t, ?_, ?_, fun ht => ?_⟩
  · have h := ((hasDerivAt_id t).mul (hasDerivAt_besselRatio_sq (μ := b + 1) (by linarith) t)).neg
    refine h.congr_deriv ?_
    rw [show b + 1 + 1 = b + 2 by ring]; simp; ring
  · have hr := besselRatio_recurrence hb (t ^ 2)
    linear_combination t * hr
  · rw [besselRatio_sq_eq _ ht, show -b = 1 + -(b + 1) by ring, rpow_add ht, rpow_one]; ring

/-- **(4.5)**: from (4.3) near `t` and (4.4) at `p` and `p + 1` (with `p = k − j`), the coefficient
`G_p` solves `t G_p″ + m G_p′ + t G_p = −(p + 1)(p + 2) t G_{p+2}`. -/
theorem cfSystem_secondOrder {m : ℕ} {a : ℝ} (ha : a ^ 2 = 1) {F G F' G' G'' : ℕ → ℝ → ℝ}
    {p : ℕ} {t : ℝ} (ht : 0 < t)
    (h1 : ∀ t > 0, ((p : ℝ) + 1) * F (p + 1) t + t * G' p t + ((m : ℝ) - 1) * G p t =
      a * (-1) ^ p * F p t)
    (h2 : ((p : ℝ) + 1) * G (p + 1) t - 1 / t * F' p t = a * (-1) ^ p * G p t)
    (h2' : ((p : ℝ) + 2) * G (p + 2) t - 1 / t * F' (p + 1) t = a * (-1) ^ (p + 1) * G (p + 1) t)
    (hFp : HasDerivAt (F p) (F' p t) t) (hFp1 : HasDerivAt (F (p + 1)) (F' (p + 1) t) t)
    (hGp : HasDerivAt (G p) (G' p t) t) (hG'p : HasDerivAt (fun t => G' p t) (G'' p t) t) :
    t * G'' p t + m * G' p t + t * G p t = -(((p : ℝ) + 1) * ((p : ℝ) + 2)) * t * G (p + 2) t := by
  have hL := ((hFp1.const_mul ((p : ℝ) + 1)).add ((hasDerivAt_id t).mul hG'p)).add
    (hGp.const_mul ((m : ℝ) - 1))
  have hR := hFp.const_mul (a * (-1) ^ p)
  have heq : (fun t => ((p : ℝ) + 1) * F (p + 1) t + id t * G' p t + ((m : ℝ) - 1) * G p t) =ᶠ[𝓝 t]
      fun t => a * (-1) ^ p * F p t :=
    eventually_of_mem (Ioi_mem_nhds ht) fun t' ht' => h1 t' ht'
  have hu := (hL.congr_of_eventuallyEq heq.symm).unique hR
  simp only [id] at hu
  have ht0 : t ≠ 0 := ht.ne'
  have e1 : F' p t = t * (((p : ℝ) + 1) * G (p + 1) t - a * (-1) ^ p * G p t) := by
    field_simp at h2; linarith
  have e2 : F' (p + 1) t = t * (((p : ℝ) + 2) * G (p + 2) t - a * (-1) ^ (p + 1) * G (p + 1) t) :=
      by
    field_simp at h2'; linarith
  have hp : ((-1 : ℝ) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [e1, e2] at hu
  linear_combination hu - t * G p t * ha - t * G p t * a ^ 2 * hp

/-! ## Odd dimension: the system (5.2) -/

/-- **The system (5.2)** on `t > 0`, for `U + I V` and `Z + I T`:
`∂_s U + t ∂_t Z + (m − 1) Z = a V(−s, t)`, `∂_s V + t ∂_t T + (m − 1) T = a U(−s, t)`,
`∂_s Z − (1/t) ∂_t U = a T(−s, t)`, `∂_s T − (1/t) ∂_t V = a Z(−s, t)`. -/
def IsCFOddSystemSolution (m : ℕ) (a : ℝ) (U V Z T : ℝ → ℝ → ℝ) : Prop :=
  ∀ s, ∀ t > 0, ∃ Us Ut Vs Vt Zs Zt Ts Tt : ℝ,
    HasDerivAt (fun s => U s t) Us s ∧ HasDerivAt (fun t => U s t) Ut t ∧
    HasDerivAt (fun s => V s t) Vs s ∧ HasDerivAt (fun t => V s t) Vt t ∧
    HasDerivAt (fun s => Z s t) Zs s ∧ HasDerivAt (fun t => Z s t) Zt t ∧
    HasDerivAt (fun s => T s t) Ts s ∧ HasDerivAt (fun t => T s t) Tt t ∧
    Us + t * Zt + ((m : ℝ) - 1) * Z s t = a * V (-s) t ∧
    Vs + t * Tt + ((m : ℝ) - 1) * T s t = a * U (-s) t ∧
    Zs - 1 / t * Ut = a * T (-s) t ∧ Ts - 1 / t * Vt = a * Z (-s) t

/-- **(5.2) is two systems (4.2)**: for `(U + V, Z + T)` with `a` and `(U − V, Z − T)` with `−a`. -/
theorem isCFOddSystemSolution_iff {m : ℕ} {a : ℝ} {U V Z T : ℝ → ℝ → ℝ} :
    IsCFOddSystemSolution m a U V Z T ↔
      IsCFSystemSolution m a (fun s t => U s t + V s t) (fun s t => Z s t + T s t) ∧
        IsCFSystemSolution m (-a) (fun s t => U s t - V s t) (fun s t => Z s t - T s t) := by
  constructor
  · intro h
    refine ⟨fun s t ht => ?_, fun s t ht => ?_⟩ <;>
      obtain ⟨Us, Ut, Vs, Vt, Zs, Zt, Ts, Tt, h1, h2, h3, h4, h5, h6, h7, h8, e1, e2, e3, e4⟩ :=
        h s t ht
    · exact ⟨Us + Vs, Ut + Vt, Zs + Ts, Zt + Tt, h1.add h3, h2.add h4, h5.add h7, h6.add h8,
        by linear_combination e1 + e2, by linear_combination e3 + e4⟩
    · exact ⟨Us - Vs, Ut - Vt, Zs - Ts, Zt - Tt, h1.sub h3, h2.sub h4, h5.sub h7, h6.sub h8,
        by linear_combination e1 - e2, by linear_combination e3 - e4⟩
  · rintro ⟨hp, hm⟩ s t ht
    obtain ⟨fs, ft, gs, gt, h1, h2, h3, h4, e1, e2⟩ := hp s t ht
    obtain ⟨fs', ft', gs', gt', h1', h2', h3', h4', e1', e2'⟩ := hm s t ht
    have hU : ∀ s t, U s t = ((U s t + V s t) + (U s t - V s t)) / 2 := fun _ _ => by ring
    have hV : ∀ s t, V s t = ((U s t + V s t) - (U s t - V s t)) / 2 := fun _ _ => by ring
    have hZ : ∀ s t, Z s t = ((Z s t + T s t) + (Z s t - T s t)) / 2 := fun _ _ => by ring
    have hT : ∀ s t, T s t = ((Z s t + T s t) - (Z s t - T s t)) / 2 := fun _ _ => by ring
    refine ⟨(fs + fs') / 2, (ft + ft') / 2, (fs - fs') / 2, (ft - ft') / 2, (gs + gs') / 2,
      (gt + gt') / 2, (gs - gs') / 2, (gt - gt') / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_⟩
    · rw [funext fun s => hU s t]; exact (h1.add h1').div_const 2
    · rw [funext fun t => hU s t]; exact (h2.add h2').div_const 2
    · rw [funext fun s => hV s t]; exact (h1.sub h1').div_const 2
    · rw [funext fun t => hV s t]; exact (h2.sub h2').div_const 2
    · rw [funext fun s => hZ s t]; exact (h3.add h3').div_const 2
    · rw [funext fun t => hZ s t]; exact (h4.add h4').div_const 2
    · rw [funext fun s => hT s t]; exact (h3.sub h3').div_const 2
    · rw [funext fun t => hT s t]; exact (h4.sub h4').div_const 2
    · linear_combination e1 / 2 + e1' / 2
    · linear_combination e1 / 2 - e1' / 2
    · linear_combination e2 / 2 + e2' / 2
    · linear_combination e2 / 2 - e2' / 2

/-- **The class of (5.3)**, `U + I V = e f̃^i + I ē a (−1)ⁱ H^i_ν`, `f̃^i = −i H^{i−1}_ν`. -/
def cfClassOddF (a : ℝ) (m i : ℕ) (e : ℂ) (s t : ℝ) : ℂ :=
  e * ((-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) s (t ^ 2) : ℝ) : ℂ) +
    Complex.I * conj e * ((a * (-1) ^ i * besselRatioProfile i (((m : ℝ) - 3) / 2) s (t ^ 2) : ℝ) :
        ℂ)

/-- `Z + I T = e g^i`. -/
def cfClassOddG (m i : ℕ) (e : ℂ) (s t : ℝ) : ℂ := e * (cfSolG m i s t : ℂ)

theorem cfClassOddF_re (a : ℝ) (m i : ℕ) (e : ℂ) (s t : ℝ) :
    (cfClassOddF a m i e s t).re =
      e.re * (-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) s (t ^ 2)) +
        e.im * (a * (-1) ^ i * besselRatioProfile i (((m : ℝ) - 3) / 2) s (t ^ 2)) := by
  simp only [cfClassOddF, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

theorem cfClassOddF_im (a : ℝ) (m i : ℕ) (e : ℂ) (s t : ℝ) :
    (cfClassOddF a m i e s t).im =
      e.im * (-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) s (t ^ 2)) +
        e.re * (a * (-1) ^ i * besselRatioProfile i (((m : ℝ) - 3) / 2) s (t ^ 2)) := by
  simp only [cfClassOddF, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **The class solves (5.2)**: `U + I V = e f̃^i + I ē f̂^i`, `Z + I T = e g^i`, any `e ∈ ℂ`,
`i ≤ m − 2`, `a² = 1`. -/
theorem isCFOddSystemSolution_cfClassOdd {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ^ 2 = 1) {i : ℕ}
    (hi : i ≤ m - 2) (e : ℂ) :
    IsCFOddSystemSolution m a (fun s t => (cfClassOddF a m i e s t).re)
      (fun s t => (cfClassOddF a m i e s t).im) (fun s t => (cfClassOddG m i e s t).re)
      (fun s t => (cfClassOddG m i e s t).im) := by
  rw [isCFOddSystemSolution_iff]
  have h1 := (isCFSystemSolution_cfClass hm ha hi).smul (e.re + e.im)
  have h2 := (isCFSystemSolution_cfClass hm (a := -a) (by rw [neg_sq]; exact ha) hi).smul
    (e.re - e.im)
  constructor
  · convert h1 using 2 <;> ext <;> simp [cfClassOddF_re, cfClassOddF_im, cfClassOddG, cfClassF] <;>
      ring
  · convert h2 using 2 <;> ext <;> simp [cfClassOddF_re, cfClassOddF_im, cfClassOddG, cfClassF] <;>
      ring

theorem IsRegularPolyPair.add_smul {N : ℕ} {f g f' g' : ℝ → ℝ → ℝ} (h : IsRegularPolyPair N f g)
    (h' : IsRegularPolyPair N f' g') (σ : ℝ) :
    IsRegularPolyPair N (fun s t => f s t + σ * f' s t) (fun s t => g s t + σ * g' s t) := by
  obtain ⟨F, G, hr, hp⟩ := h
  obtain ⟨F', G', hr', hp'⟩ := h'
  refine ⟨fun p t => F p t + σ * F' p t, fun p t => G p t + σ * G' p t, fun p => ⟨?_, ?_, ?_⟩,
    fun s t ht => ⟨?_, ?_⟩⟩
  · exact (hr p).1.add (continuousOn_const.mul (hr' p).1)
  · exact (hr p).2.1.add (continuousOn_const.mul (hr' p).2.1)
  · exact fun t ht => ⟨((hr p).2.2 t ht).1.add (((hr' p).2.2 t ht).1.const_mul σ),
      ((hr p).2.2 t ht).2.add (((hr' p).2.2 t ht).2.const_mul σ)⟩
  · show f s t + σ * f' s t = ∑ p ∈ range N, s ^ p * (F p t + σ * F' p t)
    rw [(hp s t ht).1, (hp' s t ht).1, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  · show g s t + σ * g' s t = ∑ p ∈ range N, s ^ p * (G p t + σ * G' p t)
    rw [(hp s t ht).2, (hp' s t ht).2, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring

/-- **[DBDS11, §5.1, pp. 21–22]: the general solution in odd dimension.**  For `m ≥ 2`, `a = ±1`
and `N ≤ m − 1`, a solution `(U, V, Z, T)` of (5.2), polynomial in `s` of degree `< N` with
coefficients regular at `t = 0`, is `U + I V = ∑_{i<N} (eᵢ f̃^i + I ēᵢ f̂^i)`,
`Z + I T = ∑_{i<N} eᵢ g^i`, `eᵢ ∈ ℂ`, on `t > 0`. -/
theorem eq_sum_cfClassOdd_of_isCFOddSystemSolution {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ^ 2 = 1)
    {N : ℕ} (hN : N ≤ m - 1) {U V Z T : ℝ → ℝ → ℝ} (hUZ : IsRegularPolyPair N U Z)
    (hVT : IsRegularPolyPair N V T) (h : IsCFOddSystemSolution m a U V Z T) :
    ∃ e : ℕ → ℂ, ∀ s, ∀ t > 0,
      (U s t : ℂ) + Complex.I * V s t = ∑ i ∈ range N, cfClassOddF a m i (e i) s t ∧
        (Z s t : ℂ) + Complex.I * T s t = ∑ i ∈ range N, cfClassOddG m i (e i) s t := by
  rw [isCFOddSystemSolution_iff] at h
  have hp1 : IsRegularPolyPair N (fun s t => U s t + V s t) (fun s t => Z s t + T s t) := by
    simpa using hUZ.add_smul hVT 1
  have hp2 : IsRegularPolyPair N (fun s t => U s t - V s t) (fun s t => Z s t - T s t) := by
    simpa [sub_eq_add_neg] using hUZ.add_smul hVT (-1)
  obtain ⟨c, hc⟩ := eq_sum_cfClass_of_isCFSystemSolution hm ha N hN _ _ hp1 h.1
  obtain ⟨d, hd⟩ := eq_sum_cfClass_of_isCFSystemSolution hm (a := -a) (by rw [neg_sq]; exact ha)
    N hN _ _ hp2 h.2
  refine ⟨fun i => (((c i + d i) / 2 : ℝ) : ℂ) + Complex.I * (((c i - d i) / 2 : ℝ) : ℂ),
    fun s t ht => ⟨?_, ?_⟩⟩
  · have e1 := (hc s t ht).1
    have e2 := (hd s t ht).1

    have hU' : U s t = ∑ i ∈ range N, ((c i + d i) / 2 *
        (-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) s (t ^ 2)) + (c i - d i) / 2 *
        (a * (-1) ^ i * besselRatioProfile i (((m : ℝ) - 3) / 2) s (t ^ 2))) := by
      rw [show U s t = ((U s t + V s t) + (U s t - V s t)) / 2 by ring, e1, e2,
        ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i _ => by simp only [cfClassF]; ring
    have hV' : V s t = ∑ i ∈ range N, ((c i - d i) / 2 *
        (-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) s (t ^ 2)) + (c i + d i) / 2 *
        (a * (-1) ^ i * besselRatioProfile i (((m : ℝ) - 3) / 2) s (t ^ 2))) := by
      rw [show V s t = ((U s t + V s t) - (U s t - V s t)) / 2 by ring, e1, e2,
        ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun i _ => by simp only [cfClassF]; ring
    apply Complex.ext
    · rw [Complex.re_sum]
      simp only [cfClassOddF_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      rw [hU']
      simp
    · rw [Complex.im_sum]
      simp only [cfClassOddF_im, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      rw [hV']
      simp
  · have e1 := (hc s t ht).2
    have e2 := (hd s t ht).2

    have hZ' : Z s t = ∑ i ∈ range N, (c i + d i) / 2 * cfSolG m i s t := by
      rw [show Z s t = ((Z s t + T s t) + (Z s t - T s t)) / 2 by ring, e1, e2,
        ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i _ => by ring
    have hT' : T s t = ∑ i ∈ range N, (c i - d i) / 2 * cfSolG m i s t := by
      rw [show T s t = ((Z s t + T s t) - (Z s t - T s t)) / 2 by ring, e1, e2,
        ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun i _ => by ring
    apply Complex.ext
    · rw [Complex.re_sum]
      simp only [cfClassOddG, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      rw [hZ']
      simp
    · rw [Complex.im_sum]
      simp only [cfClassOddG, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      rw [hT']
      simp

/-! ## Linear independence -/

theorem cfClassF_eq_sum_of_lt (a : ℝ) (m : ℕ) {i M : ℕ} (hi : i < M) (s t : ℝ) :
    cfClassF a m i s t = ∑ p ∈ range M, s ^ p * cfClassFCoeff a m i p t := by
  rw [cfClassF, besselRatioProfile_eq_sum_coeff (i - 1) _ s _ (M := M) (by omega),
    besselRatioProfile_eq_sum_coeff i _ s _ (M := M) hi, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by rw [cfClassFCoeff]; ring

theorem cfClassFCoeff_of_lt (a : ℝ) (m : ℕ) {i p : ℕ} (h : i < p) (t : ℝ) :
    cfClassFCoeff a m i p t = 0 := by
  rw [cfClassFCoeff, besselRatioProfileSCoeff_of_lt _ _ (by omega),
    besselRatioProfileSCoeff_of_lt _ _ h]; ring

/-- **The `f^i` are linearly independent** (already on the line `t = 0`): a combination
`∑_{i<M} cᵢ f^i(s, 0)` vanishing for all `s`, `M ≤ m − 1`, `a ≠ 0`, has `cᵢ = 0`. -/
theorem eq_zero_of_sum_cfClassF_eq_zero {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : a ≠ 0) :
    ∀ M ≤ m - 1, ∀ c : ℕ → ℝ, (∀ s, ∑ i ∈ range M, c i * cfClassF a m i s 0 = 0) →
      ∀ i < M, c i = 0 := by
  intro M
  induction M with
  | zero => intros; omega
  | succ M ih =>
    intro hM c h
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hR := besselRatio_zero_pos (μ := ((m : ℝ) - 3) / 2) (by linarith)
    have hsum : ∀ s, ∑ p ∈ range (M + 1), s ^ p *
        (∑ i ∈ range (M + 1), c i * cfClassFCoeff a m i p 0) = 0 := fun s => by
      refine Eq.trans ?_ (h s)
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [cfClassF_eq_sum_of_lt a m (M := M + 1) (mem_range.1 hi), mul_sum]
      exact sum_congr rfl fun p _ => by ring
    have htop := eq_zero_of_forall_sum_pow_eq_zero hsum M (by omega)
    rw [sum_range_succ, sum_eq_zero fun i hi => by
      rw [cfClassFCoeff_of_lt a m (mem_range.1 hi)]; ring, zero_add, cfClassFCoeff_self] at htop
    have hcM : c M = 0 := by
      have hne : a * (-1) ^ M * besselRatio (((m : ℝ) - 3) / 2) (0 ^ 2) ≠ 0 := by
        rw [show (0 : ℝ) ^ 2 = 0 by norm_num]
        exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ (by norm_num))) hR.ne'
      exact (mul_eq_zero.1 htop).resolve_right hne
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · refine ih (by omega) c (fun s => ?_) i hi
      have := h s
      rwa [sum_range_succ, hcM, zero_mul, add_zero] at this
    · exact hcM

end ClassicalAnalysis

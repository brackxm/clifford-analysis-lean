/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.CliffordHermite

/-!
# Clifford–Gegenbauer polynomials

[DSS92, III.1.1.3–1.1.4, pp. 285–290] defines, for real `α > −1`, the operator
`D_α f = (1 + x²)^{−α} ∂ₓ((1 + x²)^{α+1} f)` (1.5), reads it off as
`D_α = −2(α + 1) x + (1 + x²) ∂ₓ` (1.6), and puts
`C^α_{n,m}(P_k) = D_α D_{α+1} ⋯ D_{α+n−1} P_k` (1.7) for an inner spherical monogenic `P_k`.
Here `m = n`, the Gegenbauer index is `s`, and the definition is the algebraic one:
`cliffordGegenbauerStep α` is `D_α` in its form (1.6), with `x² = −|x|²` the square of the position
operator, and `C^α_{s+1}(f) = D_α C^{α+1}_s(f)` (`cliffordGegenbauer`), which is (1.7) and the
source's Theorem 2 (i) (1.11), p. 288.  The weight `(1 + x²)^α = (1 − |x|²)^α` and the inner
product on the unit ball are in `Ball/CliffordGegenbauerOrthogonality.lean`.

What is proved, for `M` homogeneous monogenic of degree `k` and `N = n + 2k`:

* **The closed form** (`cliffordGegenbauer_eq_gegenbauerSum`):
  `C^α_{2p}(M) = ∑_{i ≤ p} e_{α,N}(p, i) x^{2i} M` and
  `C^α_{2p+1}(M) = ∑_{i ≤ p} o_{α,N}(p, i) x^{2i+1} M`, with
  `e_{α,N}(p, i) = ρ(2α + 2p + 2, p) · c_N(p, i) · ρ(2α + 2p + N, i)` and
  `o_{α,N}(p, i) = −ρ(2α + 2p + 2, p + 1) · c_{N+2}(p, i) · ρ(2α + 2p + N + 2, i)`, where
  `ρ(y, j) = ∏_{l < j} (y + 2l) = 2^j (y/2)_j` (`gegenbauerRise`) and
  `c_N(p, i) = C(p, i) ∏_{i ≤ l < p} (N + 2l)` is the Clifford–Hermite coefficient `hermiteCoeff`.
  So `C^α_s(M)` is a polynomial in `x` of degree `s` and parity `s` times `M`, with real
  coefficients depending on `n` and `k` only through `N` — the source's (1.8) — and leading
  coefficients `2^{2p} (α + p + N/2)_p (α + p + 1)_p` and
  `−2^{2p+1} (α + p + 1 + N/2)_p (α + p + 1)_{p+1}`, the source's (1.15).
* **The dimension shift** `C^α_{s,n,k} = C^α_{s,n+2k,0}` (the Corollary (1.10) and (1.14),
  pp. 287–289): `C^α_s(M) = g(x) M` with `g = gegenbauerRadial α (n + 2k) s`, the real polynomial
  with `C^α_s(1) = g(x) · 1` in `ℝ^{n+2k}` (`cliffordGegenbauer_eq_aeval_gegenbauerRadial`,
  `cliffordGegenbauer_ofClifford_one`).  The source derives it from Rodrigues' formula; here it
  is read off the closed form, whose coefficients are functions of `N`.
* **The Dirac derivative** `∂ C^α_{s+1}(M) = K_α(s + 1) C^{α+1}_s(M)` with
  `K_α(t) = t (2α + t + N)` for even `t` and `(2α + t + 1)(t + N − 1)` for odd `t`
  (`polynomialDirac_cliffordGegenbauer_succ`; the source's (1.18) with the constants (1.22),
  p. 294), and with it **the differential equation** `D_α ∂ C^α_s(M) = K_α(s) C^α_s(M)`
  (Theorem 4, p. 291).  The source obtains (1.18) from orthogonality and the Corollary to
  Theorem 3; here it is a coefficient identity.
* **The coefficients as Pochhammer symbols** (`gegenbauerEvenCoeff_eq_ascPochhammer`,
  `gegenbauerOddCoeff_eq_ascPochhammer`): `e_{α,N}(p, i) =
  2^{2p} (α + p + 1)_p C(p, i) (N/2 + i)_{p−i} (α + p + N/2)_i`, the coefficient of `x^{2i}` in
  `2^{2p} (α + p + 1)_p (N/2)_p ₂F₁(−p, p + α + N/2; N/2; −x²)`, and
  `o_{α,N}(p, i) = −2^{2p+1} (α + p + 1)_{p+1} C(p, i) (N/2 + 1 + i)_{p−i} (α + p + 1 + N/2)_i`,
  the coefficient of `x^{2i+1}` in
  `−2^{2p+1} (α + p + 1)_{p+1} (N/2 + 1)_p x ₂F₁(−p, p + α + 1 + N/2; N/2 + 1; −x²)`.
  With `P^{(a,b)}_p(1 − 2t) = ((a + 1)_p / p!) ₂F₁(−p, p + a + b + 1; a + 1; t)` [DLMF, (18.5.7)]
  and `t = −x²`, these are `C^α_{2p} = 2^{2p} p! (α + p + 1)_p P^{(N/2−1, α)}_p(1 + 2x²)` and
  `C^α_{2p+1} = −2^{2p+1} p! (α + p + 1)_{p+1} x P^{(N/2, α)}_p(1 + 2x²)`.

**Two misprints in the source.**  [DSS92, III.1.1.4, Theorem 5, p. 294] (and its proof,
pp. 295–296) has an extra factor `(−1)^p` in both parts: it writes
`C^α_{2p,m,0}(x) = 2^{2p} (α + p + 1)_p (−1)^p p! P_p^{(m/2−1, α)}(1 + 2x²)` and `(−1)^{p+1}` in
place of `−1` in part (ii).  The factor comes from the step "`u_p((1 − s)/2) = 2^p (α + p + m/2)_p
(α + p + 1)_p (−1)^p s^p + …`" of the proof, which drops the sign of `x^{2p} = (−1)^p r^{2p}`.
At `p = 1` the printed formula is `−C^α_2`, contradicting the source's own
`C^α_{2,m,0} = 2(α + 2)(2α + 2 + m) x² + 2(α + 2) m` on p. 290, which the definition confirms
(`cliffordGegenbauer_two`, `gegenbauerEvenCoeff_one_zero_ne_printed`).  Second, the
recurrence for the leading coefficients on p. 288 prints `−(2(α + 1) + (n − m − 1))` for odd `n`
where `D_α` gives `−(2(α + 1) + (n + m − 1))` (`gegenbauerEvenCoeff_succ_self`,
`gegenbauerEvenCoeff_one_one_ne_printedRecurrence`); the closed form (1.13) drawn from it is
right (`gegenbauerEvenCoeff_self`, `gegenbauerOddCoeff_self`).  The closed forms here are derived
from the definition, not transcribed.

The proofs are the coefficient bookkeeping of `Polynomial/CliffordHermite.lean`: `D_α` sends
`x^j M` to `−(2(α + 1) + κ(j)) x^{j+1} M − κ(j) x^{j−1} M` with the position-power constants `κ`
of `Polynomial/PositionPowerDirac.lean`, and the coefficients satisfy the matching identities
(`gegenbauerOddCoeff_eq`, `gegenbauerEvenCoeff_succ_zero`, `gegenbauerEvenCoeff_succ_succ`),
which reduce to the Clifford–Hermite ones and `hermiteCoeff_mul_sub`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open Finset

variable {n : ℕ}

/-! ### The coefficients -/

/-- The rising product with step two, `ρ(y, j) = ∏_{l < j} (y + 2l) = 2^j (y/2)_j`. -/
def gegenbauerRise (y : ℝ) (j : ℕ) : ℝ := ∏ l ∈ range j, (y + 2 * l)

@[simp]
theorem gegenbauerRise_zero (y : ℝ) : gegenbauerRise y 0 = 1 := by simp [gegenbauerRise]

/-- `ρ(y, j + 1) = ρ(y, j) (y + 2j)`. -/
theorem gegenbauerRise_succ (y : ℝ) (j : ℕ) :
    gegenbauerRise y (j + 1) = gegenbauerRise y j * (y + 2 * j) := by
  rw [gegenbauerRise, prod_range_succ]; rfl

/-- `ρ(y, j + 1) = y ρ(y + 2, j)`. -/
theorem gegenbauerRise_succ_left (y : ℝ) (j : ℕ) :
    gegenbauerRise y (j + 1) = y * gegenbauerRise (y + 2) j := by
  rw [gegenbauerRise, prod_range_succ', gegenbauerRise]
  simp only [CharP.cast_eq_zero, mul_zero, add_zero]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  push_cast; ring

/-- The rise is `2^j` times the Pochhammer symbol `(y/2)_j`. -/
theorem gegenbauerRise_eq_ascPochhammer (y : ℝ) (j : ℕ) :
    gegenbauerRise y j = 2 ^ j * (ascPochhammer ℝ j).eval (y / 2) := by
  rw [gegenbauerRise, ClassicalAnalysis.ascPochhammer_eval_eq_prod_range, ← card_range j,
    ← prod_const,
    card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  ring

/-- The coefficient of `x^{2i}` in `C^α_{2p}` on a monogenic of degree `k` in `ℝⁿ`, as a function
of `N = n + 2k`: `ρ(2α + 2p + 2, p) c_N(p, i) ρ(2α + 2p + N, i)`. -/
def gegenbauerEvenCoeff (α : ℝ) (N p i : ℕ) : ℝ :=
  gegenbauerRise (2 * α + 2 * p + 2) p * hermiteCoeff N 0 p i *
    gegenbauerRise (2 * α + 2 * p + N) i

/-- The coefficient of `x^{2i+1}` in `C^α_{2p+1}`, as a function of `N = n + 2k`:
`−ρ(2α + 2p + 2, p + 1) c_{N+2}(p, i) ρ(2α + 2p + N + 2, i)`. -/
def gegenbauerOddCoeff (α : ℝ) (N p i : ℕ) : ℝ :=
  -(gegenbauerRise (2 * α + 2 * p + 2) (p + 1) * hermiteCoeff N 1 p i *
    gegenbauerRise (2 * α + 2 * p + N + 2) i)

/-- `(p − i) c_k(p, i) = (i + 1) a_i c_k(p, i + 1)`, `a_i = 2i + 2k + n`. -/
theorem hermiteCoeff_mul_sub (n k p i : ℕ) :
    hermiteCoeff n k p i * ((p : ℝ) - i) =
      ((i : ℝ) + 1) * hermiteFactor n k i * hermiteCoeff n k p (i + 1) := by
  rcases lt_trichotomy i p with h | rfl | h
  · simp only [hermiteCoeff]
    rw [prod_eq_prod_Ico_succ_bot h]
    have hc : ((p.choose (i + 1) : ℕ) : ℝ) * (i + 1) = (p.choose i : ℝ) * ((p - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq p i
    rw [Nat.cast_sub h.le] at hc
    linear_combination (-(hermiteFactor n k i * ∏ l ∈ Ico (i + 1) p, hermiteFactor n k l)) * hc
  · rw [hermiteCoeff_of_lt (Nat.lt_succ_self i)]
    ring
  · rw [hermiteCoeff_of_lt h, hermiteCoeff_of_lt (by omega)]
    ring

/-- `a_i` in `ℝ^N` at `k = 0` is `N + 2i`. -/
theorem hermiteFactor_zero_eq (N i : ℕ) : hermiteFactor N 0 i = (N : ℝ) + 2 * i := by
  simp only [hermiteFactor]; push_cast; ring

/-- `a_i` in `ℝ^N` at `k = 1` is `N + 2i + 2`. -/
theorem hermiteFactor_one_eq (N i : ℕ) : hermiteFactor N 1 i = (N : ℝ) + 2 * i + 2 := by
  simp only [hermiteFactor]; push_cast; ring

/-- Even to odd: `o_α(p, i) = −(2α + 2 + 2i) e_{α+1}(p, i) − (2i + 2) e_{α+1}(p, i + 1)`. -/
theorem gegenbauerOddCoeff_eq (α : ℝ) (N p i : ℕ) :
    gegenbauerOddCoeff α N p i =
      -(2 * α + 2 + 2 * i) * gegenbauerEvenCoeff (α + 1) N p i -
        (2 * i + 2) * gegenbauerEvenCoeff (α + 1) N p (i + 1) := by
  simp only [gegenbauerOddCoeff, gegenbauerEvenCoeff]
  have e1 : gegenbauerRise (2 * α + 2 * p + 2) (p + 1) =
      (2 * α + 2 * p + 2) * gegenbauerRise (2 * (α + 1) + 2 * p + 2) p := by
    rw [gegenbauerRise_succ_left]; congr 2; ring
  have e2 : gegenbauerRise (2 * (α + 1) + 2 * p + N) (i + 1) =
      gegenbauerRise (2 * α + 2 * p + N + 2) i * (2 * α + 2 * p + N + 2 + 2 * i) := by
    rw [gegenbauerRise_succ]; congr 2 <;> ring
  have e3 : gegenbauerRise (2 * (α + 1) + 2 * p + N) i =
      gegenbauerRise (2 * α + 2 * p + N + 2) i := by congr 1; ring
  rw [e1, e2, e3, hermiteCoeff_succ_k]
  have hL := hermiteCoeff_mul_sub N 0 p i
  rw [hermiteFactor_zero_eq] at hL
  linear_combination (-2 * gegenbauerRise (2 * (α + 1) + 2 * p + 2) p *
    gegenbauerRise (2 * α + 2 * p + N + 2) i) * hL

/-- Odd to even, the constant term: `e_α(p + 1, 0) = −N o_{α+1}(p, 0)`. -/
theorem gegenbauerEvenCoeff_succ_zero (α : ℝ) (N p : ℕ) :
    gegenbauerEvenCoeff α N (p + 1) 0 = -(N : ℝ) * gegenbauerOddCoeff (α + 1) N p 0 := by
  simp only [gegenbauerOddCoeff, gegenbauerEvenCoeff, gegenbauerRise_zero, mul_one,
    hermiteCoeff_succ_zero, hermiteFactor_zero_eq]
  have e : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + 2) (p + 1) =
      gegenbauerRise (2 * (α + 1) + 2 * p + 2) (p + 1) := by congr 1; push_cast; ring
  rw [e]
  ring

/-- Odd to even: `e_α(p + 1, i + 1) =
−(2α + 2i + 2 + N) o_{α+1}(p, i) − (2i + 2 + N) o_{α+1}(p, i + 1)`. -/
theorem gegenbauerEvenCoeff_succ_succ (α : ℝ) (N p i : ℕ) :
    gegenbauerEvenCoeff α N (p + 1) (i + 1) =
      -(2 * α + 2 * i + 2 + N) * gegenbauerOddCoeff (α + 1) N p i -
        (2 * i + 2 + N) * gegenbauerOddCoeff (α + 1) N p (i + 1) := by
  simp only [gegenbauerOddCoeff, gegenbauerEvenCoeff]
  have e1 : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + 2) (p + 1) =
      gegenbauerRise (2 * (α + 1) + 2 * p + 2) (p + 1) := by congr 1; push_cast; ring
  have e2 : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + N) (i + 1) =
      (2 * α + 2 * p + 2 + N) * gegenbauerRise (2 * (α + 1) + 2 * p + N + 2) i := by
    rw [gegenbauerRise_succ_left]; congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have e3 : gegenbauerRise (2 * (α + 1) + 2 * p + N + 2) (i + 1) =
      gegenbauerRise (2 * (α + 1) + 2 * p + N + 2) i * (2 * α + 2 * p + N + 4 + 2 * i) := by
    rw [gegenbauerRise_succ]; congr 1; ring
  rw [e1, e2, e3, hermiteCoeff_succ_succ, hermiteFactor_zero_eq, zero_add]
  have hL := hermiteCoeff_mul_sub N 1 p i
  rw [hermiteFactor_one_eq] at hL
  push_cast
  linear_combination (2 * gegenbauerRise (2 * (α + 1) + 2 * p + 2) (p + 1) *
    gegenbauerRise (2 * (α + 1) + 2 * p + N + 2) i) * hL

/-- The leading even coefficient `e_α(p, p) = ρ(2α + 2p + 2, p) ρ(2α + 2p + N, p)`, i.e.
`2^{2p} (α + p + 1)_p (α + p + N/2)_p` ([DSS92, III.1.1.4, (1.15) (i), p. 289]). -/
theorem gegenbauerEvenCoeff_self (α : ℝ) (N p : ℕ) :
    gegenbauerEvenCoeff α N p p =
      gegenbauerRise (2 * α + 2 * p + 2) p * gegenbauerRise (2 * α + 2 * p + N) p := by
  simp [gegenbauerEvenCoeff, hermiteCoeff_self]

/-- The leading odd coefficient `o_α(p, p) = −ρ(2α + 2p + 2, p + 1) ρ(2α + 2p + N + 2, p)`, i.e.
`−2^{2p+1} (α + p + 1)_{p+1} (α + p + 1 + N/2)_p` ([DSS92, III.1.1.4, (1.15) (ii), p. 289]). -/
theorem gegenbauerOddCoeff_self (α : ℝ) (N p : ℕ) :
    gegenbauerOddCoeff α N p p =
      -(gegenbauerRise (2 * α + 2 * p + 2) (p + 1) * gegenbauerRise (2 * α + 2 * p + N + 2) p) := by
  simp [gegenbauerOddCoeff, hermiteCoeff_self]

theorem gegenbauerEvenCoeff_of_lt {α : ℝ} {N p i : ℕ} (h : p < i) :
    gegenbauerEvenCoeff α N p i = 0 := by
  simp [gegenbauerEvenCoeff, hermiteCoeff_of_lt h]

theorem gegenbauerOddCoeff_of_lt {α : ℝ} {N p i : ℕ} (h : p < i) :
    gegenbauerOddCoeff α N p i = 0 := by
  simp [gegenbauerOddCoeff, hermiteCoeff_of_lt h]

/-- **The recurrence of the leading coefficients**, even to odd:
`o_α(p, p) = −(2(α + 1) + 2p) e_{α+1}(p, p)` — the source's
`a(n + 1, m, α, 0) = −(2(α + 1) + n) a(n, m, α + 1, 0)` for even `n = 2p`
([DSS92, III.1.1.4, p. 288]). -/
theorem gegenbauerOddCoeff_self_eq (α : ℝ) (N p : ℕ) :
    gegenbauerOddCoeff α N p p = -(2 * (α + 1) + 2 * p) * gegenbauerEvenCoeff (α + 1) N p p := by
  rw [gegenbauerOddCoeff_eq, gegenbauerEvenCoeff_of_lt (Nat.lt_succ_self p)]
  ring

/-- **The recurrence of the leading coefficients**, odd to even:
`e_α(p + 1, p + 1) = −(2(α + 1) + (2p + 1) + N − 1) o_{α+1}(p, p)` — for odd `n = 2p + 1` the
recurrence is `a(n + 1, m, α, 0) = −(2(α + 1) + (n + m − 1)) a(n, m, α + 1, 0)`, `m = N`. -/
theorem gegenbauerEvenCoeff_succ_self (α : ℝ) (N p : ℕ) :
    gegenbauerEvenCoeff α N (p + 1) (p + 1) =
      -(2 * (α + 1) + ((2 * p + 1 : ℕ) + N - 1)) * gegenbauerOddCoeff (α + 1) N p p := by
  rw [gegenbauerEvenCoeff_succ_succ, gegenbauerOddCoeff_of_lt (Nat.lt_succ_self p)]
  push_cast
  ring

/-- **The misprint in [DSS92, III.1.1.4, p. 288]**: the recurrence for odd `n` is printed with
`(n − m − 1)` for `(n + m − 1)`.  At `n = 1` the printed form would give
`a(2, m, α, 0) = −(2(α + 1) − m) a(1, m, α + 1, 0)`, which is not the leading coefficient of `C^α_2`
for `α > −1` and `m > 0` (the source's own `2(α + 2)(2α + 2 + m)` on p. 290 is the true one). -/
theorem gegenbauerEvenCoeff_one_one_ne_printedRecurrence {α : ℝ} (hα : -1 < α) {N : ℕ}
    (hN : 0 < N) :
    gegenbauerEvenCoeff α N 1 1 ≠
      -(2 * (α + 1) + ((1 : ℕ) - (N : ℝ) - 1)) * gegenbauerOddCoeff (α + 1) N 0 0 := by
  have ho : gegenbauerOddCoeff (α + 1) N 0 0 = -(2 * α + 4) := by
    simp [gegenbauerOddCoeff, gegenbauerRise, hermiteCoeff]
    ring
  rw [gegenbauerEvenCoeff_succ_self, ho]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro h
  push_cast at h
  nlinarith

/-- **The even coefficients as Pochhammer symbols**:
`e_{α,N}(p, i) = 2^{2p} (α + p + 1)_p C(p, i) (N/2 + i)_{p−i} (α + p + N/2)_i`, the coefficient of
`x^{2i}` in `2^{2p} (α + p + 1)_p (N/2)_p ₂F₁(−p, p + α + N/2; N/2; −x²)`. -/
theorem gegenbauerEvenCoeff_eq_ascPochhammer (α : ℝ) (N p i : ℕ) :
    gegenbauerEvenCoeff α N p i =
      2 ^ (2 * p) * (ascPochhammer ℝ p).eval (α + p + 1) * (p.choose i : ℝ) *
        (ascPochhammer ℝ (p - i)).eval ((N : ℝ) / 2 + i) *
          (ascPochhammer ℝ i).eval (α + p + (N : ℝ) / 2) := by
  rcases le_or_gt i p with h | h
  · rw [gegenbauerEvenCoeff, hermiteCoeff_eq_ascPochhammer, gegenbauerRise_eq_ascPochhammer,
      gegenbauerRise_eq_ascPochhammer]
    have h2 : (2 : ℝ) ^ (2 * p) = 2 ^ p * 2 ^ (p - i) * 2 ^ i := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h2]
    have a1 : (2 * α + 2 * p + 2) / 2 = α + p + 1 := by ring
    have a2 : (2 * α + 2 * p + N) / 2 = α + p + (N : ℝ) / 2 := by ring
    have a3 : ((N : ℝ) / 2 + (0 : ℕ) + i) = (N : ℝ) / 2 + i := by simp
    rw [a1, a2, a3]
    ring
  · rw [gegenbauerEvenCoeff_of_lt h, Nat.choose_eq_zero_of_lt h]
    simp

/-- **The odd coefficients as Pochhammer symbols**: `o_{α,N}(p, i) =
−2^{2p+1} (α + p + 1)_{p+1} C(p, i) (N/2 + 1 + i)_{p−i} (α + p + 1 + N/2)_i`, the coefficient of
`x^{2i+1}` in `−2^{2p+1} (α + p + 1)_{p+1} (N/2 + 1)_p x ₂F₁(−p, p + α + 1 + N/2; N/2 + 1; −x²)`. -/
theorem gegenbauerOddCoeff_eq_ascPochhammer (α : ℝ) (N p i : ℕ) :
    gegenbauerOddCoeff α N p i =
      -(2 ^ (2 * p + 1) * (ascPochhammer ℝ (p + 1)).eval (α + p + 1) * (p.choose i : ℝ) *
        (ascPochhammer ℝ (p - i)).eval ((N : ℝ) / 2 + 1 + i) *
          (ascPochhammer ℝ i).eval (α + p + 1 + (N : ℝ) / 2)) := by
  rcases le_or_gt i p with h | h
  · rw [gegenbauerOddCoeff, hermiteCoeff_eq_ascPochhammer, gegenbauerRise_eq_ascPochhammer,
      gegenbauerRise_eq_ascPochhammer]
    have h2 : (2 : ℝ) ^ (2 * p + 1) = 2 ^ (p + 1) * 2 ^ (p - i) * 2 ^ i := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h2]
    have a1 : (2 * α + 2 * p + 2) / 2 = α + p + 1 := by ring
    have a2 : (2 * α + 2 * p + N + 2) / 2 = α + p + 1 + (N : ℝ) / 2 := by ring
    have a3 : ((N : ℝ) / 2 + (1 : ℕ) + i) = (N : ℝ) / 2 + 1 + i := by simp
    rw [a1, a2, a3]
    ring
  · rw [gegenbauerOddCoeff_of_lt h, Nat.choose_eq_zero_of_lt h]
    simp

/-! ### The operator `D_α` -/

/-- **The operator `D_α = −2(α + 1) x + (1 + x²) ∂ₓ`** ([DSS92, III.1.1.3, (1.5)–(1.6),
pp. 285–286]), with `x` the position operator and `x² = −|x|²`. -/
def cliffordGegenbauerStep (α : ℝ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  (-(2 * (α + 1))) • polynomialPositionLinearMap + polynomialDiracLinearMap +
    polynomialPositionLinearMap ∘ₗ polynomialPositionLinearMap ∘ₗ polynomialDiracLinearMap

/-- `D_α f = −2(α + 1) x f + ∂f + x² ∂f`. -/
theorem cliffordGegenbauerStep_apply (α : ℝ) (f : CliffordPolynomial n) :
    cliffordGegenbauerStep α f =
      -(2 * (α + 1)) • polynomialPosition f + polynomialDirac f +
        polynomialPosition (polynomialPosition (polynomialDirac f)) := by
  simp only [cliffordGegenbauerStep, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, polynomialDiracLinearMap_apply]
  rfl

/-- **The Clifford–Gegenbauer polynomial** `C^α_s(f)`: `C^α_0(f) = f` and
`C^α_{s+1}(f) = D_α C^{α+1}_s(f)`, i.e. `C^α_s = D_α D_{α+1} ⋯ D_{α+s−1}` ([DSS92, III.1.1.4,
(1.7), p. 286, and Theorem 2 (i), p. 288]). -/
def cliffordGegenbauer : ℝ → ℕ → CliffordPolynomial n → CliffordPolynomial n
  | _, 0, f => f
  | α, s + 1, f => cliffordGegenbauerStep α (cliffordGegenbauer (α + 1) s f)

@[simp]
theorem cliffordGegenbauer_zero (α : ℝ) (f : CliffordPolynomial n) :
    cliffordGegenbauer α 0 f = f := rfl

/-- **The recurrence** `C^α_{s+1} = D_α C^{α+1}_s` ([DSS92, III.1.1.4, Theorem 2 (i), p. 288]). -/
theorem cliffordGegenbauer_succ (α : ℝ) (s : ℕ) (f : CliffordPolynomial n) :
    cliffordGegenbauer α (s + 1) f = cliffordGegenbauerStep α (cliffordGegenbauer (α + 1) s f) :=
  rfl

/-- `C^α_s` is real-linear. -/
theorem cliffordGegenbauer_add (α : ℝ) (s : ℕ) (f g : CliffordPolynomial n) :
    cliffordGegenbauer α s (f + g) = cliffordGegenbauer α s f + cliffordGegenbauer α s g := by
  induction s generalizing α with
  | zero => rfl
  | succ s ih => rw [cliffordGegenbauer_succ, ih, map_add]; rfl

theorem cliffordGegenbauer_smul (α : ℝ) (s : ℕ) (c : ℝ) (f : CliffordPolynomial n) :
    cliffordGegenbauer α s (c • f) = c • cliffordGegenbauer α s f := by
  induction s generalizing α with
  | zero => rfl
  | succ s ih => rw [cliffordGegenbauer_succ, ih, map_smul]; rfl

/-- `∑_{i ≤ p} e_{α,N}(p, i) x^{2i} M`, `N = n + 2k`. -/
def gegenbauerEvenSum (α : ℝ) (k p : ℕ) (M : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ i ∈ range (p + 1), gegenbauerEvenCoeff α (n + 2 * k) p i • polynomialPositionPower (2 * i) M

/-- `∑_{i ≤ p} o_{α,N}(p, i) x^{2i+1} M`, `N = n + 2k`. -/
def gegenbauerOddSum (α : ℝ) (k p : ℕ) (M : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ i ∈ range (p + 1), gegenbauerOddCoeff α (n + 2 * k) p i • polynomialPositionPower (2 * i + 1) M

variable (n) in
/-- The constant `K_α(t)` of `∂ C^α_t(M) = K_α(t) C^{α+1}_{t−1}(M)`, for `M` of degree `k`:
`t (2α + t + 2k + n)` for even `t`, `(2α + t + 1)(t + 2k + n − 1)` for odd `t`
([DSS92, III.1.1.4, (1.22), p. 294], with `m = n`). -/
def gegenbauerDiracConstant (α : ℝ) (k t : ℕ) : ℝ :=
  if Even t then t * (2 * α + t + 2 * k + n) else (2 * α + t + 1) * (t + 2 * k + n - 1)

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hmono : PolynomialMonogenic M)
include hM hmono

/-- `D_α x^{2i} M = −(2α + 2 + 2i) x^{2i+1} M − 2i x^{2i−1} M`, uniformly in `i` (at `i = 0`
the second term is `0`). -/
theorem cliffordGegenbauerStep_polynomialPositionPower_two_mul (α : ℝ) (i : ℕ) :
    cliffordGegenbauerStep α (polynomialPositionPower (2 * i) M) =
      (-(2 * α + 2 + 2 * i)) • polynomialPositionPower (2 * i + 1) M -
        (2 * i : ℝ) • polynomialPositionPower (2 * i - 1) M := by
  have hx : ∀ (c : ℝ) (f : CliffordPolynomial n),
      polynomialPosition (-(c • f)) = -(c • polynomialPosition f) :=
    polynomialPosition_neg_smul
  rcases i with _ | i
  · have hD : polynomialDirac M = 0 := hmono
    rw [cliffordGegenbauerStep_apply, Nat.mul_zero, polynomialPositionPower_zero, hD]
    have h0 : polynomialPosition (0 : CliffordPolynomial n) = 0 :=
      map_zero polynomialPositionLinearMap
    rw [h0, h0]
    simp only [add_zero, Nat.cast_zero, mul_zero, zero_smul, sub_zero,
      polynomialPositionPower_succ, polynomialPositionPower_zero, zero_add]
    module
  · rw [show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 - 1 = 2 * i + 1 by omega,
      cliffordGegenbauerStep_apply, polynomialDirac_polynomialPositionPower_even hM hmono i, hx, hx]
    have e2 : polynomialPosition (polynomialPositionPower (2 * i + 2) M) =
        polynomialPositionPower (2 * i + 2 + 1) M := rfl
    have e3 : polynomialPosition (polynomialPosition (polynomialPositionPower (2 * i + 1) M)) =
        polynomialPositionPower (2 * i + 2 + 1) M := rfl
    rw [e2, e3]
    push_cast
    module

/-- `D_α x^{2i+1} M = −(2α + 2 + a_i) x^{2i+2} M − a_i x^{2i} M`, `a_i = N + 2i`,
`N = n + 2k`. -/
theorem cliffordGegenbauerStep_polynomialPositionPower_two_mul_add_one (α : ℝ) (i : ℕ) :
    cliffordGegenbauerStep α (polynomialPositionPower (2 * i + 1) M) =
      (-(2 * α + 2 + (((n + 2 * k : ℕ) : ℝ) + 2 * i))) • polynomialPositionPower (2 * i + 2) M -
        (((n + 2 * k : ℕ) : ℝ) + 2 * i) • polynomialPositionPower (2 * i) M := by
  have hx : ∀ (c : ℝ) (f : CliffordPolynomial n),
      polynomialPosition (-(c • f)) = -(c • polynomialPosition f) :=
    polynomialPosition_neg_smul
  rw [cliffordGegenbauerStep_apply, polynomialDirac_polynomialPositionPower_odd hM hmono i, hx, hx]
  have e2 : polynomialPosition (polynomialPositionPower (2 * i + 1) M) =
      polynomialPositionPower (2 * i + 2) M := rfl
  have e3 : polynomialPosition (polynomialPosition (polynomialPositionPower (2 * i) M)) =
      polynomialPositionPower (2 * i + 2) M := rfl
  have ha : ((2 * k + n + 2 * i : ℕ) : ℝ) = ((n + 2 * k : ℕ) : ℝ) + 2 * i := by
    push_cast; ring
  rw [e2, e3, ha]
  module

/-- `D_α` on an even sum `∑_{i ≤ p} c_i x^{2i} M` with `c_{p+1} = 0`. -/
theorem cliffordGegenbauerStep_sum_even (α : ℝ) (p : ℕ) (c : ℕ → ℝ) (hc : c (p + 1) = 0) :
    cliffordGegenbauerStep α (∑ i ∈ range (p + 1), c i • polynomialPositionPower (2 * i) M) =
      ∑ i ∈ range (p + 1), (-(2 * α + 2 + 2 * i) * c i - (2 * i + 2) * c (i + 1)) •
        polynomialPositionPower (2 * i + 1) M := by
  rw [map_sum]
  simp only [map_smul, cliffordGegenbauerStep_polynomialPositionPower_two_mul hM hmono, smul_sub,
    sum_sub_distrib, smul_smul]
  have hR : ∑ i ∈ range (p + 1), (-(2 * α + 2 + 2 * i) * c i - (2 * i + 2) * c (i + 1)) •
        polynomialPositionPower (2 * i + 1) M =
      ∑ i ∈ range (p + 1), (c i * -(2 * α + 2 + 2 * i)) • polynomialPositionPower (2 * i + 1) M -
        ∑ i ∈ range (p + 1), ((2 * (i : ℝ) + 2) * c (i + 1)) •
          polynomialPositionPower (2 * i + 1) M := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by module
  rw [hR]
  congr 1
  rw [sum_range_succ' (fun i => (c i * (2 * (i : ℝ))) • polynomialPositionPower (2 * i - 1) M),
    sum_range_succ (fun i => ((2 * (i : ℝ) + 2) * c (i + 1)) •
      polynomialPositionPower (2 * i + 1) M), hc]
  simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
  push_cast
  congr 1
  ring

/-- `D_α` on an odd sum `∑_{i ≤ p} c_i x^{2i+1} M` with `c_{p+1} = 0`. -/
theorem cliffordGegenbauerStep_sum_odd (α : ℝ) (p : ℕ) (c : ℕ → ℝ) (hc : c (p + 1) = 0) :
    cliffordGegenbauerStep α (∑ i ∈ range (p + 1), c i • polynomialPositionPower (2 * i + 1) M) =
      ∑ i ∈ range (p + 1), (-(2 * α + 2 * i + 2 + (n + 2 * k : ℕ)) * c i -
          (2 * i + 2 + (n + 2 * k : ℕ)) * c (i + 1)) • polynomialPositionPower (2 * (i + 1)) M +
        (-((n + 2 * k : ℕ) : ℝ) * c 0) • polynomialPositionPower (2 * 0) M := by
  rw [map_sum]
  simp only [map_smul, cliffordGegenbauerStep_polynomialPositionPower_two_mul_add_one hM hmono,
    smul_sub, sum_sub_distrib, smul_smul]
  have hR : ∑ i ∈ range (p + 1), (-(2 * α + 2 * i + 2 + (n + 2 * k : ℕ)) * c i -
          (2 * i + 2 + (n + 2 * k : ℕ)) * c (i + 1)) • polynomialPositionPower (2 * (i + 1)) M =
      ∑ i ∈ range (p + 1), (-(2 * α + 2 * i + 2 + (n + 2 * k : ℕ)) * c i) •
          polynomialPositionPower (2 * (i + 1)) M -
        ∑ i ∈ range (p + 1), ((2 * (i : ℝ) + 2 + (n + 2 * k : ℕ)) * c (i + 1)) •
          polynomialPositionPower (2 * (i + 1)) M := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by module
  rw [hR]
  rw [sum_range_succ' (fun i => (c i * (((n + 2 * k : ℕ) : ℝ) + 2 * i)) •
      polynomialPositionPower (2 * i) M),
    sum_range_succ (fun i => ((2 * (i : ℝ) + 2 + (n + 2 * k : ℕ)) * c (i + 1)) •
      polynomialPositionPower (2 * (i + 1)) M), hc]
  simp only [mul_zero, zero_smul, add_zero, Nat.cast_zero]
  have h1 : ∑ i ∈ range (p + 1), (c i * -(2 * α + 2 + (((n + 2 * k : ℕ) : ℝ) + 2 * i))) •
      polynomialPositionPower (2 * i + 2) M =
      ∑ i ∈ range (p + 1), (-(2 * α + 2 * i + 2 + (n + 2 * k : ℕ)) * c i) •
        polynomialPositionPower (2 * (i + 1)) M :=
    sum_congr rfl fun i _ => by rw [show 2 * (i + 1) = 2 * i + 2 by ring]; congr 1; ring
  have h2 : ∑ i ∈ range p, (c (i + 1) * (((n + 2 * k : ℕ) : ℝ) + 2 * ((i + 1 : ℕ) : ℝ))) •
      polynomialPositionPower (2 * (i + 1)) M =
      ∑ i ∈ range p, ((2 * (i : ℝ) + 2 + (n + 2 * k : ℕ)) * c (i + 1)) •
        polynomialPositionPower (2 * (i + 1)) M :=
    sum_congr rfl fun i _ => by congr 1; push_cast; ring
  rw [h1, h2]
  have h3 : (c 0 * ((n + 2 * k : ℕ) : ℝ)) • polynomialPositionPower 0 M =
      -((-((n + 2 * k : ℕ) : ℝ) * c 0) • polynomialPositionPower 0 M) := by
    module
  rw [h3]
  abel

/-- `D_α` from the even sum of order `p` (at `α + 1`) to the odd sum of order `p`. -/
theorem cliffordGegenbauerStep_gegenbauerEvenSum (α : ℝ) (p : ℕ) :
    cliffordGegenbauerStep α (gegenbauerEvenSum (α + 1) k p M) = gegenbauerOddSum α k p M := by
  rw [gegenbauerEvenSum, cliffordGegenbauerStep_sum_even hM hmono α p _
    (gegenbauerEvenCoeff_of_lt (Nat.lt_succ_self p)), gegenbauerOddSum]
  exact sum_congr rfl fun i _ => by rw [gegenbauerOddCoeff_eq]

/-- `D_α` from the odd sum of order `p` (at `α + 1`) to the even sum of order `p + 1`. -/
theorem cliffordGegenbauerStep_gegenbauerOddSum (α : ℝ) (p : ℕ) :
    cliffordGegenbauerStep α (gegenbauerOddSum (α + 1) k p M) =
      gegenbauerEvenSum α k (p + 1) M := by
  rw [gegenbauerOddSum, cliffordGegenbauerStep_sum_odd hM hmono α p _
    (gegenbauerOddCoeff_of_lt (Nat.lt_succ_self p)), gegenbauerEvenSum]
  conv_rhs => rw [sum_range_succ', gegenbauerEvenCoeff_succ_zero]
  congr 1
  exact sum_congr rfl fun i _ => by rw [gegenbauerEvenCoeff_succ_succ]

/-- **The closed form of the Clifford–Gegenbauer polynomials**: for `M` homogeneous monogenic of
degree `k` and every real `α`, `C^α_{2p}(M) = ∑_{i ≤ p} e_{α,n+2k}(p, i) x^{2i} M` and
`C^α_{2p+1}(M) = ∑_{i ≤ p} o_{α,n+2k}(p, i) x^{2i+1} M` ([DSS92, III.1.1.4, (1.8), p. 287]). -/
theorem cliffordGegenbauer_eq_gegenbauerSum (p : ℕ) (α : ℝ) :
    cliffordGegenbauer α (2 * p) M = gegenbauerEvenSum α k p M ∧
      cliffordGegenbauer α (2 * p + 1) M = gegenbauerOddSum α k p M := by
  induction p generalizing α with
  | zero =>
      have h0 : ∀ β : ℝ, cliffordGegenbauer β 0 M = gegenbauerEvenSum β k 0 M := by
        intro β
        simp [gegenbauerEvenSum, gegenbauerEvenCoeff, hermiteCoeff]
      refine ⟨h0 α, ?_⟩
      rw [cliffordGegenbauer_succ, h0, cliffordGegenbauerStep_gegenbauerEvenSum hM hmono]
  | succ p ih =>
      have he : ∀ β : ℝ, cliffordGegenbauer β (2 * (p + 1)) M =
          gegenbauerEvenSum β k (p + 1) M := by
        intro β
        rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, cliffordGegenbauer_succ, (ih (β + 1)).2,
          cliffordGegenbauerStep_gegenbauerOddSum hM hmono]
      refine ⟨he α, ?_⟩
      rw [cliffordGegenbauer_succ, he, cliffordGegenbauerStep_gegenbauerEvenSum hM hmono]

/-! ### The Dirac derivative -/

/-- `∂` on the odd sum: `∂ O_α(p) = (2α + 2p + 2)(2p + N) E_{α+1}(p)`. -/
theorem polynomialDirac_gegenbauerOddSum (α : ℝ) (p : ℕ) :
    polynomialDirac (gegenbauerOddSum α k p M) =
      ((2 * α + 2 * p + 2) * (2 * p + (n + 2 * k : ℕ))) • gegenbauerEvenSum (α + 1) k p M := by
  rw [← polynomialDiracLinearMap_apply, gegenbauerOddSum, gegenbauerEvenSum, map_sum, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, polynomialDiracLinearMap_apply,
    polynomialDirac_polynomialPositionPower_odd hM hmono i, smul_neg, smul_smul, smul_smul,
    ← neg_smul]
  congr 1
  simp only [gegenbauerOddCoeff, gegenbauerEvenCoeff]
  have e1 : gegenbauerRise (2 * α + 2 * p + 2) (p + 1) =
      (2 * α + 2 * p + 2) * gegenbauerRise (2 * (α + 1) + 2 * p + 2) p := by
    rw [gegenbauerRise_succ_left]; congr 2; ring
  have e3 : gegenbauerRise (2 * (α + 1) + 2 * p + ((n + 2 * k : ℕ) : ℝ)) i =
      gegenbauerRise (2 * α + 2 * p + ((n + 2 * k : ℕ) : ℝ) + 2) i := by congr 1; ring
  have hc := hermiteCoeff_succ_k_mul_hermiteFactor (n + 2 * k) 0 p i
  rw [hermiteFactor_zero_eq, hermiteFactor_zero_eq, zero_add] at hc
  rw [e1, e3]
  have ha : ((2 * k + n + 2 * i : ℕ) : ℝ) = ((n + 2 * k : ℕ) : ℝ) + 2 * i := by
    push_cast; ring
  rw [ha]
  linear_combination (gegenbauerRise (2 * (α + 1) + 2 * p + 2) p *
    gegenbauerRise (2 * α + 2 * p + ((n + 2 * k : ℕ) : ℝ) + 2) i * (2 * α + 2 * p + 2)) * hc

/-- `∂` on the even sum: `∂ E_α(p + 1) = (2p + 2)(2α + 2p + 2 + N) O_{α+1}(p)`. -/
theorem polynomialDirac_gegenbauerEvenSum_succ (α : ℝ) (p : ℕ) :
    polynomialDirac (gegenbauerEvenSum α k (p + 1) M) =
      ((2 * p + 2) * (2 * α + 2 * p + 2 + (n + 2 * k : ℕ))) •
        gegenbauerOddSum (α + 1) k p M := by
  rw [← polynomialDiracLinearMap_apply, gegenbauerEvenSum, map_sum,
    sum_range_succ' (fun i => polynomialDiracLinearMap _), gegenbauerOddSum, smul_sum]
  have hD : polynomialDirac M = 0 := hmono
  simp only [map_smul, polynomialDiracLinearMap_apply, Nat.mul_zero, polynomialPositionPower_zero,
    hD, smul_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, polynomialDirac_polynomialPositionPower_even hM hmono i,
    smul_neg, smul_smul, smul_smul, ← neg_smul]
  congr 1
  simp only [gegenbauerOddCoeff, gegenbauerEvenCoeff]
  have e1 : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + 2) (p + 1) =
      gegenbauerRise (2 * (α + 1) + 2 * p + 2) (p + 1) := by congr 1; push_cast; ring
  have e2 : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + ((n + 2 * k : ℕ) : ℝ)) (i + 1) =
      (2 * α + 2 * p + 2 + ((n + 2 * k : ℕ) : ℝ)) *
        gegenbauerRise (2 * (α + 1) + 2 * p + ((n + 2 * k : ℕ) : ℝ) + 2) i := by
    rw [gegenbauerRise_succ_left]; congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have hc := hermiteCoeff_succ_succ_mul (n + 2 * k) 0 p i
  rw [zero_add] at hc
  rw [e1, e2, show ((2 * i + 2 : ℕ) : ℝ) = 2 * i + 2 by push_cast; ring]
  linear_combination (-(gegenbauerRise (2 * (α + 1) + 2 * p + 2) (p + 1) *
    gegenbauerRise (2 * (α + 1) + 2 * p + ((n + 2 * k : ℕ) : ℝ) + 2) i *
      (2 * α + 2 * p + 2 + ((n + 2 * k : ℕ) : ℝ)))) * hc

/-- **The Dirac derivative of a Clifford–Gegenbauer polynomial**:
`∂ C^α_{s+1}(M) = K_α(s + 1) C^{α+1}_s(M)` ([DSS92, III.1.1.4, Remark (2) and (1.18), p. 293,
with the constants (1.22), p. 294]). -/
theorem polynomialDirac_cliffordGegenbauer_succ (α : ℝ) (s : ℕ) :
    polynomialDirac (cliffordGegenbauer α (s + 1) M) =
      gegenbauerDiracConstant n α k (s + 1) • cliffordGegenbauer (α + 1) s M := by
  rcases Nat.even_or_odd s with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [show p + p + 1 = 2 * p + 1 by ring, show p + p = 2 * p by ring,
      (cliffordGegenbauer_eq_gegenbauerSum hM hmono p α).2,
      (cliffordGegenbauer_eq_gegenbauerSum hM hmono p (α + 1)).1,
      polynomialDirac_gegenbauerOddSum hM hmono]
    have hodd : ¬ Even (2 * p + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one p)
    simp only [gegenbauerDiracConstant, hodd, ↓reduceIte]
    push_cast
    congr 1
    ring
  · rw [show 2 * p + 1 + 1 = 2 * (p + 1) by ring,
      (cliffordGegenbauer_eq_gegenbauerSum hM hmono _ α).1,
      (cliffordGegenbauer_eq_gegenbauerSum hM hmono p (α + 1)).2,
      polynomialDirac_gegenbauerEvenSum_succ hM hmono]
    have heven : Even (2 * (p + 1)) := even_two_mul _
    simp only [gegenbauerDiracConstant, heven, ↓reduceIte]
    push_cast
    congr 1
    ring

/-- **The differential equation** `D_α ∂ C^α_s(M) = K_α(s) C^α_s(M)`, i.e.
`(1 + x²) ∂² C − 2(α + 1) x ∂ C = K_α(s) C` ([DSS92, III.1.1.4, Theorem 4 and (1.19),
pp. 291–292]); for `s = 0` both sides vanish, `K_α(0) = 0`. -/
theorem cliffordGegenbauerStep_polynomialDirac_cliffordGegenbauer (α : ℝ) (s : ℕ) :
    cliffordGegenbauerStep α (polynomialDirac (cliffordGegenbauer α s M)) =
      gegenbauerDiracConstant n α k s • cliffordGegenbauer α s M := by
  rcases s with _ | s
  · have hD : polynomialDirac M = 0 := hmono
    simp [hD, gegenbauerDiracConstant]
  · rw [polynomialDirac_cliffordGegenbauer_succ hM hmono, map_smul, cliffordGegenbauer_succ]

end Monogenic

/-! ### The dimension shift `C^α_{s,n,k} = C^α_{s,n+2k,0}` -/

/-- **The radial Gegenbauer polynomial** of `ℝ^N`: the real polynomial `g` with
`C^α_s(1) = g(x) · 1` in `ℝ^N`, namely `∑_{i ≤ p} e_{α,N}(p, i) t^{2i}` for `s = 2p` and
`∑_{i ≤ p} o_{α,N}(p, i) t^{2i+1}` for `s = 2p + 1` (the source's `C^α_{s,N,0}`). -/
def gegenbauerRadial (α : ℝ) (N s : ℕ) : Polynomial ℝ :=
  ∑ i ∈ range (s / 2 + 1),
    Polynomial.C (if s % 2 = 0 then gegenbauerEvenCoeff α N (s / 2) i
      else gegenbauerOddCoeff α N (s / 2) i) * Polynomial.X ^ (2 * i + s % 2)

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hmono : PolynomialMonogenic M)
include hM hmono

/-- **The dimension shift** ([DSS92, III.1.1.4, Corollary (1.10), p. 287, and (1.14), p. 289]:
`C^α_{n,m}(P_k)(x) = [C^α_{n,m+2k,0}(x)]^{rest}`): for `M` homogeneous monogenic of degree `k`
in `ℝⁿ`, `C^α_s(M) = g(x) M` with `g` the radial Gegenbauer polynomial of `ℝ^{n+2k}`. -/
theorem cliffordGegenbauer_eq_aeval_gegenbauerRadial (α : ℝ) (s : ℕ) :
    cliffordGegenbauer α s M =
      Polynomial.aeval (polynomialPositionLinearMap (n := n))
        (gegenbauerRadial α (n + 2 * k) s) M := by
  rw [gegenbauerRadial, aeval_polynomialPosition_sum]
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · rw [(cliffordGegenbauer_eq_gegenbauerSum hM hmono p α).1, gegenbauerEvenSum,
      show 2 * p / 2 = p by omega, show 2 * p % 2 = 0 by omega]
    simp
  · rw [(cliffordGegenbauer_eq_gegenbauerSum hM hmono p α).2, gegenbauerOddSum,
      show (2 * p + 1) / 2 = p by omega, show (2 * p + 1) % 2 = 1 by omega]
    simp

end Monogenic

/-- **The radial polynomial is that of `C^α_s(1)`**: in `ℝ^N`, `C^α_s(1) = g(x) · 1` with
`g = gegenbauerRadial α N s`.  With `cliffordGegenbauer_eq_aeval_gegenbauerRadial` this is the
source's corollary: the polynomial attached to `P_k` in `ℝⁿ` is the one attached to `1` in
`ℝ^{n+2k}`. -/
theorem cliffordGegenbauer_ofClifford_one (α : ℝ) (N s : ℕ) :
    cliffordGegenbauer α s (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra N)) =
      Polynomial.aeval (polynomialPositionLinearMap (n := N)) (gegenbauerRadial α N s)
        (CliffordPolynomial.ofClifford 1) := by
  simpa using cliffordGegenbauer_eq_aeval_gegenbauerRadial
    (CliffordPolynomial.ofClifford_mem_degree_zero 1) (polynomialDirac_ofClifford 1) α s

/-! ### The first even polynomial, and the sign of the source's Theorem 5 -/

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hmono : PolynomialMonogenic M)
include hM hmono

/-- **`C^α_2(M) = 2(α + 2)(2α + 2 + N) x² M + 2(α + 2) N M`**, `N = n + 2k`: the source's
`C^α_{2,m,0}` on p. 290 of [DSS92, III.1.1.4], at `k = 0`, `m = n`. -/
theorem cliffordGegenbauer_two (α : ℝ) :
    cliffordGegenbauer α 2 M =
      (2 * (α + 2) * (2 * α + 2 + (n + 2 * k : ℕ))) • polynomialPositionPower 2 M +
        (2 * (α + 2) * (n + 2 * k : ℕ)) • M := by
  rw [show 2 = 2 * 1 by rfl, (cliffordGegenbauer_eq_gegenbauerSum hM hmono 1 α).1,
    gegenbauerEvenSum, sum_range_succ, sum_range_one]
  simp only [gegenbauerEvenCoeff, gegenbauerRise, hermiteCoeff, hermiteFactor]
  simp only [range_one, prod_singleton, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero,
    Nat.choose_self, Nat.choose_zero_right, Ico_self, prod_empty, mul_one,
    polynomialPositionPower_zero, range_zero]
  rw [add_comm]
  congr 1
  · congr 1; push_cast; ring
  · rw [show Ico 0 1 = {0} by rfl, prod_singleton]
    congr 1; push_cast; ring

end Monogenic

/-- **The sign in [DSS92, III.1.1.4, Theorem 5 (i), p. 294]** is wrong.  Theorem 5 (i) states
`C^α_{2p,m,0} = 2^{2p} (α + p + 1)_p (−1)^p p! P^{(m/2−1, α)}_p(1 + 2x²)`, i.e. `(−1)^p` times the
closed form `e_{α,m}` (`gegenbauerEvenCoeff_eq_ascPochhammer` and [DLMF, (18.5.7)]); at `p = 1` its
constant term is `−2(α + 2) m`, while the definition gives `+2(α + 2) m`
(`cliffordGegenbauer_two`, and the source's own p. 290).  For `α > −1` and `m > 0` the two differ. -/
theorem gegenbauerEvenCoeff_one_zero_ne_printed {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 0 < m) :
    (-1 : ℝ) ^ 1 * gegenbauerEvenCoeff α m 1 0 ≠ gegenbauerEvenCoeff α m 1 0 := by
  have h : gegenbauerEvenCoeff α m 1 0 = 2 * (α + 2) * m := by
    rw [gegenbauerEvenCoeff, hermiteCoeff, show Ico 0 1 = {0} by rfl, prod_singleton,
      hermiteFactor]
    simp only [gegenbauerRise, range_one, prod_singleton, range_zero, prod_empty,
      Nat.choose_zero_right]
    push_cast
    ring
  rw [h]
  have : (0 : ℝ) < 2 * (α + 2) * m := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < α + 2 := by linarith
    positivity
  intro h'
  linarith

end CliffordAnalysis

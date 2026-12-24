/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedCKBessel
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# The generalized CK extensions of `e^{x₀}` and `e^{−x₀²/2}`

[DG26, §3, Examples, p. 12] quotes two generalized CK extensions, from [17, Remark 2.1] and [17].
The source's `m` is the library's `n ≥ 1`; `J̃_ν(ρ) = ρ^{−ν} J_ν(ρ)`, `J_ν = besselJ ν`.

* **(3.15)** `GCK[e^{x₀}] = Γ(n/2) 2^{n/2−1} (J̃_{n/2−1}(|x|) + J̃_{n/2}(|x|) x) e^{x₀}`, for
  `|x| > 0` (`generalizedCKAnalytic_exp_eq_besselTilde`): `generalizedCKAnalytic_exp_eq_bessel` at
  `s = 1`, with `Γ(n/2)(z/2)^{−n/2}(z/2) J_{n/2−1}(z) = Γ(n/2) 2^{n/2−1} J̃_{n/2−1}(z)` and
  `Γ(n/2)(z/2)^{−n/2} J_{n/2}(z)/2 = Γ(n/2) 2^{n/2−1} J̃_{n/2}(z)`. At `x = 0` the formula is
  formal (`J̃_ν(0)` is the limit `2^{−ν}/Γ(ν + 1)`), and the extension is `e^{x₀}` there
  (`generalizedCKAnalytic_axis`).
* **(3.16)** for `f₀(x₀) = e^{−x₀²/2}`, with `H_k` the probabilists' Hermite polynomials
  (`Polynomial.hermite`, the source's `H_k(x₀) = k! ∑ᵢ (−1)ⁱ x₀^{k−2i}/(i! 2ⁱ (k − 2i)!)`),

  `GCK[f₀](x₀, x) = Γ(n/2) (∑_ℓ (−1)^ℓ |x|^{2ℓ} H_{2ℓ}(x₀)/(Γ(n/2 + ℓ) 2^{2ℓ} ℓ!)) e^{−x₀²/2}
    − Γ(n/2) x (∑_ℓ (−1)^ℓ |x|^{2ℓ} H_{2ℓ+1}(x₀)/(Γ(n/2 + ℓ + 1) 2^{2ℓ+1} ℓ!)) e^{−x₀²/2}`

  on all of `ℝ^{n+1}` (`generalizedCKAnalytic_gaussian_eq`). The source writes the second term
  with `|x|^{2ℓ+1} ω`, `ω = x/|x|`, which is `|x|^{2ℓ} x` off the axis; here it is `x` times the
  series, defined on the axis too. The series of the extension converges everywhere
  (`summable_generalizedCKAxisTerm_gaussian`): `|H_k(t)| ≤ (|t| + 1)ᵏ √(k!)`
  (`abs_aeval_hermite_le`), from the three-term recurrence `H_{k+2} = t H_{k+1} − (k + 1) H_k`
  (`aeval_hermite_add_two`), and `P(k) ≥ k!`.

## Departures from the source

* **The second example applies (3.16) to the wrong function.** The source takes
  `A₁(x₀) = −2x₀ e^{−x₀²}`, with primitive `𝒜₁(x₀) = e^{−x₀²}`, and substitutes (3.16) for
  `GCK[𝒜₁]`; but (3.16) is the extension of `e^{−x₀²/2}`, and the two extensions differ already on
  the axis (`generalizedCKAnalytic_gaussian_ne`), where each restricts to its datum
  (`generalizedCKAnalytic_axis`). The two `HGCK` displays built on it are therefore those of
  `A₁(x₀) = −x₀ e^{−x₀²/2}`, resp. `A₀(x₀) = e^{−x₀²/2}`, not of the printed initial functions.
* The data are Clifford-valued, `f₀(x₀) = e^{x₀} v`, `e^{−x₀²/2} v` with `v` in coordinates; the
  source's are real.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Real Polynomial

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## (3.15): `GCK[e^{x₀}]` -/

/-- `(z/2)^{−n/2} = z^{−n/2} 2^{n/2}`. -/
private theorem div_two_rpow_neg {z : ℝ} (hz : 0 < z) :
    (z / 2) ^ (-((n : ℝ) / 2)) = z ^ (-((n : ℝ) / 2)) * 2 ^ ((n : ℝ) / 2) := by
  rw [div_rpow hz.le (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]

/-- `Γ(n/2)(z/2)^{−n/2}(z/2) J_{n/2−1}(z) = Γ(n/2) 2^{n/2−1} J̃_{n/2−1}(z)`,
`J̃_ν(z) = z^{−ν} J_ν(z)`. -/
theorem generalizedCKBesselEven_eq_besselTilde {z : ℝ} (hz : 0 < z) :
    generalizedCKBesselEven n z = Gamma (n / 2) * 2 ^ ((n : ℝ) / 2 - 1) *
      (z ^ (-((n : ℝ) / 2 - 1)) * besselJ ((n : ℝ) / 2 - 1) z) := by
  have h2 : z ^ (-((n : ℝ) / 2 - 1)) = z ^ (-((n : ℝ) / 2)) * z := by
    rw [show -((n : ℝ) / 2 - 1) = -((n : ℝ) / 2) + 1 by ring, rpow_add hz, rpow_one]
  rw [generalizedCKBesselEven, div_two_rpow_neg hz, h2, rpow_sub_one (by norm_num)]
  ring

/-- `Γ(n/2)(z/2)^{−n/2} J_{n/2}(z)/2 = Γ(n/2) 2^{n/2−1} J̃_{n/2}(z)`. -/
theorem generalizedCKBesselOdd_eq_besselTilde {z : ℝ} (hz : 0 < z) :
    generalizedCKBesselOdd n z = Gamma (n / 2) * 2 ^ ((n : ℝ) / 2 - 1) *
      (z ^ (-((n : ℝ) / 2)) * besselJ ((n : ℝ) / 2) z) := by
  rw [generalizedCKBesselOdd, div_two_rpow_neg hz, rpow_sub_one (by norm_num)]
  ring

/-- **[DG26, §3, Example, (3.15), p. 12]**, `n ≥ 1`, `|x| > 0`: for `f₀(x₀) = e^{x₀} v`,

`GCK[f₀](x₀, x) = Γ(n/2) 2^{n/2−1} (J̃_{n/2−1}(|x|) + J̃_{n/2}(|x|) x) e^{x₀} v`,

`J̃_ν(ρ) = ρ^{−ν} J_ν(ρ)`, in coordinates. -/
theorem generalizedCKAnalytic_exp_eq_besselTilde (hn : n ≠ 0) (v : EuclideanCliffordCoordinates n)
    (t : ℝ) {x : EuclideanPoint n} (hx : 0 < euclideanNorm x) :
    𝔈 (generalizedCKAnalytic (fun u => exp u • v) (t, x)) =
      (Gamma (n / 2) * 2 ^ ((n : ℝ) / 2 - 1) * exp t) •
        ((euclideanNorm x ^ (-((n : ℝ) / 2 - 1)) *
            besselJ ((n : ℝ) / 2 - 1) (euclideanNorm x)) • v +
          (euclideanNorm x ^ (-((n : ℝ) / 2)) * besselJ ((n : ℝ) / 2) (euclideanNorm x)) •
            𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * (𝔈).symm v)) := by
  have h := generalizedCKAnalytic_exp_eq_bessel hn one_pos v t hx
  simp only [one_mul, mul_one] at h
  rw [h, generalizedCKBesselEven_eq_besselTilde hx, generalizedCKBesselOdd_eq_besselTilde hx]
  module

/-! ## Hermite polynomials -/

/-- `H_{k+1}' = (k + 1) H_k`. -/
private theorem derivative_hermite_succ (k : ℕ) :
    derivative (hermite (k + 1)) = ((k + 1 : ℕ) : ℤ[X]) * hermite k := by
  induction k with
  | zero => simp [hermite_zero]
  | succ k ih =>
    have e := hermite_succ k
    rw [hermite_succ (k + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_natCast, zero_mul, zero_add, e]
    push_cast
    ring

/-- **The three-term recurrence** `H_{k+2}(t) = t H_{k+1}(t) − (k + 1) H_k(t)`. -/
theorem aeval_hermite_add_two (t : ℝ) (k : ℕ) :
    aeval t (hermite (k + 2)) = t * aeval t (hermite (k + 1)) - (k + 1) * aeval t (hermite k) := by
  rw [hermite_succ (k + 1), derivative_hermite_succ]
  simp [map_sub, map_mul]

/-- **`|H_k(t)| ≤ (|t| + 1)ᵏ √(k!)`**, by the three-term recurrence. -/
theorem abs_aeval_hermite_le (t : ℝ) (k : ℕ) :
    |aeval t (hermite k)| ≤ (|t| + 1) ^ k * √(k.factorial : ℝ) := by
  set c := |t| + 1 with hc
  have hc1 : 1 ≤ c := by rw [hc]; linarith [abs_nonneg t]
  have key : ∀ k, |aeval t (hermite k)| ≤ c ^ k * √(k.factorial : ℝ) ∧
      |aeval t (hermite (k + 1))| ≤ c ^ (k + 1) * √((k + 1).factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp [hc]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h0, h1⟩ := ih
      set s := √(k.factorial : ℝ)
      set a := √((k : ℝ) + 1)
      set b := √((k : ℝ) + 2)
      have hs : 0 ≤ s := Real.sqrt_nonneg _
      have ha1 : 1 ≤ a := Real.one_le_sqrt.2 (by linarith [k.cast_nonneg (α := ℝ)])
      have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
      have haa : a * a = k + 1 := Real.mul_self_sqrt (by positivity)
      have hs1 : √((k + 1).factorial : ℝ) = a * s := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
        push_cast
        ring
      have hs2 : √((k + 1 + 1).factorial : ℝ) = b * (a * s) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), hs1,
          show (((k + 1 + 1 : ℕ)) : ℝ) = (k : ℝ) + 2 by push_cast; ring]
      rw [hs1] at h1
      rw [hs2, show k + 1 + 1 = k + 2 by ring, aeval_hermite_add_two]
      have hck : 0 ≤ c ^ k := by positivity
      have hineq : |t| * c + a ≤ c ^ 2 * b := by
        have : c ^ 2 * b = |t| * c * b + c * b := by rw [hc]; ring
        have e1 : |t| * c ≤ |t| * c * b :=
          le_mul_of_one_le_right (by positivity) (ha1.trans hab)
        have e2 : a ≤ c * b := hab.trans (le_mul_of_one_le_left (by positivity) hc1)
        linarith
      calc |t * aeval t (hermite (k + 1)) - (k + 1) * aeval t (hermite k)|
          ≤ |t| * |aeval t (hermite (k + 1))| + (k + 1) * |aeval t (hermite k)| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
        _ ≤ |t| * (c ^ (k + 1) * (a * s)) + (a * a) * (c ^ k * s) := by
            rw [haa]
            gcongr
        _ = c ^ k * a * s * (|t| * c + a) := by ring
        _ ≤ c ^ k * a * s * (c ^ 2 * b) := by gcongr
        _ = c ^ (k + 2) * (b * (a * s)) := by ring
  exact (key k).1

/-- `aʲ/√(j!)` is summable: `2 aʲ/√(j!) ≤ (4a²)ʲ/j! + (1/4)ʲ`. -/
private theorem summable_pow_div_sqrt_factorial {a : ℝ} (ha : 0 ≤ a) :
    Summable fun j : ℕ => a ^ j / √(j.factorial : ℝ) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (((Real.summable_pow_div_factorial (4 * a ^ 2)).add
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))).div_const 2)
  have hs : 0 < √(j.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hss : √(j.factorial : ℝ) ^ 2 = j.factorial := Real.sq_sqrt (by positivity)
  set u := (2 * a) ^ j / √(j.factorial : ℝ)
  set w := (1 / 2 : ℝ) ^ j
  have h1 : a ^ j / √(j.factorial : ℝ) = u * w := by
    simp only [u, w, div_pow, mul_pow, one_pow]
    field_simp
  have h2 : (4 * a ^ 2) ^ j / (j.factorial : ℝ) = u ^ 2 := by
    simp only [u, div_pow, mul_pow, hss, ← pow_mul]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  have h3 : (1 / 4 : ℝ) ^ j = w ^ 2 := by
    rw [← pow_mul, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm]
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (u - w)]

/-! ## (3.16): `GCK[e^{−x₀²/2}]` -/

/-- The derivatives of `e^{−u²/2} v`: `(−1)ᵏ H_k(t) e^{−t²/2} v`. -/
theorem iteratedDeriv_gaussian_smul (v : EuclideanCliffordCoordinates n) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun u => exp (-(u ^ 2 / 2)) • v) t =
      ((-1) ^ k * aeval t (hermite k) * exp (-(t ^ 2 / 2))) • v := by
  rw [iteratedDeriv_smul_const (by fun_prop : ContDiffAt ℝ k (fun u => exp (-(u ^ 2 / 2))) t),
    iteratedDeriv_eq_iterate, deriv_gaussian_eq_hermite_mul_gaussian]

/-- `rʲ |H_j(t)|/P(j) ≤ (r(|t| + 1))ʲ/√(j!)` for `r ≥ 0`, `n ≥ 1`. -/
private theorem hermite_div_le (hn : n ≠ 0) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    r ^ j * |aeval t (hermite j)| / appellDenominator n j ≤
      (r * (|t| + 1)) ^ j / √(j.factorial : ℝ) := by
  have hf : (0 : ℝ) < j.factorial := by positivity
  have hP := factorial_le_appellDenominator hn j
  have hs : 0 < √(j.factorial : ℝ) := Real.sqrt_pos.2 hf
  have hss : √(j.factorial : ℝ) * √(j.factorial : ℝ) = j.factorial := Real.mul_self_sqrt hf.le
  calc r ^ j * |aeval t (hermite j)| / appellDenominator n j
      ≤ r ^ j * ((|t| + 1) ^ j * √(j.factorial : ℝ)) / j.factorial := by
        gcongr
        exact abs_aeval_hermite_le t j
    _ = (r * (|t| + 1)) ^ j / √(j.factorial : ℝ) := by
        set q := √(j.factorial : ℝ)
        rw [← hss, mul_pow]
        field_simp

/-- **The series of `GCK[e^{−x₀²/2} v]` converges on all of `ℝ^{n+1}`**, `n ≥ 1`. -/
theorem summable_generalizedCKAxisTerm_gaussian (hn : n ≠ 0) (v : EuclideanCliffordCoordinates n)
    (t : ℝ) (x : EuclideanPoint n) :
    Summable (generalizedCKAxisTerm (fun u => exp (-(u ^ 2 / 2)) • v) t x) := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  have hP : ∀ j, 0 < appellDenominator n j := fun j =>
    (Nat.cast_pos.2 (Nat.factorial_pos j)).trans_le (factorial_le_appellDenominator hn j)
  refine Summable.of_norm_bounded ((summable_pow_div_sqrt_factorial (mul_nonneg
    (euclideanNorm_nonneg x) (by positivity : (0 : ℝ) ≤ |t| + 1))).mul_left
      (K * exp (-(t ^ 2 / 2)) * ‖v‖)) fun j => ?_
  rw [generalizedCKAxisTerm]
  refine (norm_ι_pow_mul_le hK hKx x _ j).trans ?_
  rw [LinearEquiv.apply_symm_apply, iteratedDeriv_gaussian_smul, smul_smul, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_inv, abs_of_pos (hP j), abs_of_pos (exp_pos _)]
  have h := hermite_div_le hn t (euclideanNorm_nonneg x) j
  have hK0 : 0 ≤ K := by linarith
  calc K * euclideanNorm x ^ j * ((appellDenominator n j)⁻¹ *
        (|aeval t (hermite j)| * exp (-(t ^ 2 / 2))) * ‖v‖)
      = K * exp (-(t ^ 2 / 2)) * ‖v‖ *
          (euclideanNorm x ^ j * |aeval t (hermite j)| / appellDenominator n j) := by
        field_simp
    _ ≤ _ := by gcongr

/-- `Γ(n/2 + ℓ) 2^{2ℓ} ℓ! = Γ(n/2) P(2ℓ)`. -/
private theorem gamma_mul_eq_even (hn : n ≠ 0) (ℓ : ℕ) :
    Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial =
      Gamma (n / 2) * appellDenominator n (2 * ℓ) := by
  rw [← four_pow_mul_factorial_mul_Gamma hn, pow_mul, add_comm]
  norm_num
  ring

/-- `Γ(n/2 + ℓ + 1) 2^{2ℓ+1} ℓ! = Γ(n/2) P(2ℓ + 1)`. -/
private theorem gamma_mul_eq_odd (hn : n ≠ 0) (ℓ : ℕ) :
    Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial =
      Gamma (n / 2) * appellDenominator n (2 * ℓ + 1) := by
  rw [← two_mul_four_pow_mul_factorial_mul_Gamma hn, pow_succ, pow_mul,
    show (n : ℝ) / 2 + ℓ + 1 = ℓ + n / 2 + 1 by ring]
  norm_num
  ring

/-- The scalar series `∑ⱼ rʲ H_j(t) cⱼ/P(j)` along `j = 2ℓ + i`, with `|cⱼ| ≤ 1`, converges. -/
private theorem summable_hermite_sub (hn : n ≠ 0) (t r : ℝ) (i : ℕ) (c : ℕ → ℝ)
    (hc : ∀ ℓ, |c ℓ| ≤ 1) :
    Summable fun ℓ : ℕ => c ℓ * r ^ (2 * ℓ) * aeval t (hermite (2 * ℓ + i)) /
      appellDenominator n (2 * ℓ + i) := by
  have hP : ∀ j, 0 < appellDenominator n j := fun j =>
    (Nat.cast_pos.2 (Nat.factorial_pos j)).trans_le (factorial_le_appellDenominator hn j)
  have hR : 0 ≤ |r| + 1 := by positivity
  have hb := (summable_pow_div_sqrt_factorial (mul_nonneg hR
    (by positivity : (0 : ℝ) ≤ |t| + 1))).comp_injective
      (show Function.Injective fun ℓ : ℕ => 2 * ℓ + i from fun a b h => by simpa using h)
  refine Summable.of_norm_bounded hb fun ℓ => ?_
  have h := hermite_div_le hn t hR (2 * ℓ + i)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (hP _), abs_pow]
  simp only [Function.comp_apply]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    (hP _).le) h
  calc |c ℓ| * |r| ^ (2 * ℓ) ≤ 1 * (|r| + 1) ^ (2 * ℓ) := by
        gcongr
        · exact hc ℓ
        · linarith
    _ ≤ (|r| + 1) ^ (2 * ℓ + i) := by
        rw [one_mul]
        exact pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by omega)

/-- **[DG26, §3, Example, (3.16), p. 12]**, `n ≥ 1`: for `f₀(x₀) = e^{−x₀²/2} v`, on all of
`ℝ^{n+1}`,

`GCK[f₀](x₀, x) = Γ(n/2) (∑_ℓ (−1)^ℓ |x|^{2ℓ} H_{2ℓ}(x₀)/(Γ(n/2 + ℓ) 2^{2ℓ} ℓ!)) e^{−x₀²/2} v
  − Γ(n/2) (∑_ℓ (−1)^ℓ |x|^{2ℓ} H_{2ℓ+1}(x₀)/(Γ(n/2 + ℓ + 1) 2^{2ℓ+1} ℓ!)) e^{−x₀²/2} x v`,

in coordinates, `H_k = Polynomial.hermite k`. The source writes `|x|^{2ℓ+1} ω` for `|x|^{2ℓ} x`. -/
theorem generalizedCKAnalytic_gaussian_eq (hn : n ≠ 0) (v : EuclideanCliffordCoordinates n)
    (t : ℝ) (x : EuclideanPoint n) :
    𝔈 (generalizedCKAnalytic (fun u => exp (-(u ^ 2 / 2)) • v) (t, x)) =
      (Gamma (n / 2) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ)) / (Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial)) *
          exp (-(t ^ 2 / 2))) • v -
        (Gamma (n / 2) * (∑' ℓ : ℕ, (-1) ^ ℓ * euclideanNorm x ^ (2 * ℓ) *
          aeval t (hermite (2 * ℓ + 1)) /
            (Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial)) * exp (-(t ^ 2 / 2))) •
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * (𝔈).symm v) := by
  set g : ℝ → EuclideanCliffordCoordinates n := fun u => exp (-(u ^ 2 / 2)) • v
  set r := euclideanNorm x
  have hG : 0 < Gamma ((n : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hc : ∀ ℓ : ℕ, |((-1 : ℝ) ^ ℓ)| ≤ 1 := fun ℓ => by simp
  have h := tsum_generalizedCK_eq_bessel g t x (summable_generalizedCKAxisTerm_gaussian hn v t x)
  rw [generalizedCKAnalytic, LinearEquiv.apply_symm_apply]
  change ∑' j, generalizedCKAxisTerm g t x j = _
  rw [h, generalizedCKBesselEvenOp, generalizedCKBesselOddOp]
  have hE : ∑' k, (generalizedCKEvenCoeff n k * r ^ (2 * k)) • iteratedDeriv (2 * k) g t =
      (Gamma (n / 2) * (∑' ℓ : ℕ, (-1) ^ ℓ * r ^ (2 * ℓ) * aeval t (hermite (2 * ℓ)) /
        (Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial)) * exp (-(t ^ 2 / 2))) • v := by
    have hterm : ∀ ℓ : ℕ, Gamma (n / 2) * ((-1) ^ ℓ * r ^ (2 * ℓ) * aeval t (hermite (2 * ℓ)) /
        (Gamma (n / 2 + ℓ) * 2 ^ (2 * ℓ) * ℓ.factorial)) * exp (-(t ^ 2 / 2)) =
        exp (-(t ^ 2 / 2)) * ((-1) ^ ℓ * r ^ (2 * ℓ) * aeval t (hermite (2 * ℓ + 0)) /
          appellDenominator n (2 * ℓ + 0)) := fun ℓ => by
      rw [gamma_mul_eq_even hn, add_zero]
      field_simp
    have hs := ((summable_hermite_sub hn t r 0 _ hc).mul_left (exp (-(t ^ 2 / 2)))).congr
      fun ℓ => (hterm ℓ).symm
    rw [← tsum_mul_left, ← tsum_mul_right, ← hs.tsum_smul_const]
    refine tsum_congr fun ℓ => ?_
    rw [iteratedDeriv_gaussian_smul, smul_smul, hterm, generalizedCKEvenCoeff, add_zero]
    congr 1
    rw [pow_mul (-1 : ℝ), neg_one_sq, one_pow]
    field_simp
  have hO : ∑' k, (generalizedCKOddCoeff n k * r ^ (2 * k)) • iteratedDeriv (2 * k) (deriv g) t =
      -((Gamma (n / 2) * (∑' ℓ : ℕ, (-1) ^ ℓ * r ^ (2 * ℓ) * aeval t (hermite (2 * ℓ + 1)) /
        (Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial)) * exp (-(t ^ 2 / 2))) • v) := by
    have hterm : ∀ ℓ : ℕ, -(Gamma (n / 2) * ((-1) ^ ℓ * r ^ (2 * ℓ) *
        aeval t (hermite (2 * ℓ + 1)) / (Gamma (n / 2 + ℓ + 1) * 2 ^ (2 * ℓ + 1) * ℓ.factorial)) *
          exp (-(t ^ 2 / 2))) =
        -exp (-(t ^ 2 / 2)) * ((-1) ^ ℓ * r ^ (2 * ℓ) * aeval t (hermite (2 * ℓ + 1)) /
          appellDenominator n (2 * ℓ + 1)) := fun ℓ => by
      rw [gamma_mul_eq_odd hn]
      field_simp
    have hs := ((summable_hermite_sub hn t r 1 _ hc).mul_left (-exp (-(t ^ 2 / 2)))).congr
      fun ℓ => (hterm ℓ).symm
    rw [← neg_smul, ← tsum_mul_left, ← tsum_mul_right, ← tsum_neg, ← hs.tsum_smul_const]
    refine tsum_congr fun ℓ => ?_
    rw [← iteratedDeriv_succ', iteratedDeriv_gaussian_smul, smul_smul, hterm,
      generalizedCKOddCoeff]
    congr 1
    rw [pow_succ (-1 : ℝ), pow_mul (-1 : ℝ), neg_one_sq, one_pow]
    field_simp
  rw [hE, hO, map_neg, mul_neg, map_neg, map_smul, mul_smul_comm, map_smul, sub_eq_add_neg]

/-- **The second example of [DG26, §3, p. 12] substitutes the wrong extension**: for `v ≠ 0` the
generalized CK extensions of `e^{−x₀²} v` and `e^{−x₀²/2} v` differ, already at `(1, 0)` on the
axis (`generalizedCKAnalytic_axis`). The source uses (3.16), the extension of `e^{−x₀²/2}`, as
`GCK[𝒜₁]` for `𝒜₁(x₀) = e^{−x₀²}`. -/
theorem generalizedCKAnalytic_gaussian_ne {v : EuclideanCliffordCoordinates n} (hv : v ≠ 0) :
    generalizedCKAnalytic (fun u => exp (-u ^ 2) • v) ≠
      generalizedCKAnalytic (fun u => exp (-(u ^ 2 / 2)) • v) := by
  intro h
  have h1 := congrArg (fun F => 𝔈 (F ((1 : ℝ), (0 : EuclideanPoint n)))) h
  simp only [generalizedCKAnalytic_axis] at h1
  have h2 : (exp (-1) - exp (-(1 / 2))) • v = 0 := by
    rw [sub_smul, sub_eq_zero]
    simpa using h1
  rcases smul_eq_zero.1 h2 with h3 | h3
  · have : exp (-1) < exp (-(1 / 2)) := exp_lt_exp.2 (by norm_num)
    linarith
  · exact hv h3

end CliffordAnalysis

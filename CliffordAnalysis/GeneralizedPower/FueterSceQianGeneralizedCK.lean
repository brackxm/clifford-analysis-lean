/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterScePositivePower

/-!
# The Fueter–Sce–Qian map on powers as a generalized CK extension, every dimension

[DDG23, §4.2, pp. 10–13]. For every `n ≥ 1`, odd or even, with the source's normalization
`λₙ = 2^{n−1} Γ((n + 1)/2)²` (`qianLambda`), the monogenic monomials of Definition 4.3, p. 10,

`P^{(−(j+1))} = ((−1)ʲ λₙ/j!) ∂₀ʲ (x̄/|x|^{n+1})`, `P^{(j)} = I[P^{(−(j+1))}]`
(`monogenicMonomialNeg`, `monogenicMonomialPos`, `monogenicMonomial`),

the Cauchy kernel `E = x̄/(σ_{n+1} |x|^{n+1})` of the source having its `σ_{n+1}` cancelled, are
generalized CK extensions near every axis point `t₀ ≠ 0`, Proposition 4.6, pp. 11–12:

`P^{(−(j+1))} = λₙ (n+j−1)!/(j! (n−1)!) sgn(x₀)^{n−1} GCK[x₀^{−n−j}]`   (4.3)
`P^{(j)} = λₙ (n+j−1)!/(j! (n−1)!) GCK[x₀ʲ]`   (4.4)
`P^{(−(j+1))} = λₙ/(n−1)! sgn(−x₀)^{n−1} GCK[∂₀^{n−1} x₀^{−(j+1)}]`   (4.5)
`P^{(j)} = λₙ/(n−1)! GCK[∂₀^{n−1} x₀^{n+j−1}]`   (4.6)

(`eqOn_monogenicMonomialNeg_generalizedCKAnalytic`,
`eqOn_monogenicMonomialPos_generalizedCKAnalytic`,
`eqOn_monogenicMonomialNeg_generalizedCKAnalytic_iterate_deriv`,
`eqOn_monogenicMonomialPos_generalizedCKAnalytic_iterate_deriv`). The proofs are the source's: the
Cauchy kernel and its `x₀`-derivatives are generalized CK extensions of their axis values
(`GeneralizedPower/GeneralizedCKCauchyKernel.lean`), and so are their Kelvin inversions
(`GeneralizedPower/GeneralizedCKKelvin.lean`).

For even `n` the source's Fueter–Sce–Qian map `τₙ` is defined in (3.3), p. 8, through the
Fourier multiplier `(−Δ)^{(n−1)/2} = F⁻¹ (2π|·|)^{n−1} F` of (3.1) and the Kelvin inversion, and
its values on the powers of the paravector are Theorem 4.4, p. 11, which the source cites from
its [25, 29]: up to the factor `(−1)^{(1−n)/2}`,

`τₙ[xˡ] = sgn(−x₀)^{n−1} P^{(ℓ)}` for `ℓ < 0`, `0` for `0 ≤ ℓ ≤ n − 2`, `P^{(ℓ+1−n)}` for
`ℓ ≥ n − 1`.

The Fourier transform of `x^{−k}` that this needs is not formalized here; the right-hand side of
Theorem 4.4 is taken as the definition (`fueterSceQianPow`). With it, the source's proof of
Theorem 4.7, p. 12 (proof on p. 13), is formalized on the powers `xˡ`, `ℓ ∈ ℤ`,

`τₙ[xˡ] = λₙ/(n−1)! GCK[∂₀^{n−1} x₀ˡ]`   (`eqOn_fueterSceQianPow_generalizedCKAnalytic`),

and, extending `τₙ` linearly, on the Laurent polynomials `f(z) = ∑_{ℓ∈S} a_ℓ zˡ` with real
coefficients and `S ⊆ ℤ` finite,

`∑_ℓ a_ℓ τₙ[xˡ] = λₙ/(n−1)! GCK[∂₀^{n−1} f(x₀)]`
  (`eqOn_sum_fueterSceQianPow_generalizedCKAnalytic`),

near every axis point `t₀ ≠ 0`, every `n ≥ 1`. The step from the monomials to their sums is the
additivity of the generalized CK extension near a point where the summands are real-analytic
(`eqOn_generalizedCKAnalytic_add`, `eqOn_generalizedCKAnalytic_sum`). For odd `n = 2m + 1`, where
`τₙ = Δᵐ`, the definition agrees with the Fueter–Sce map of
`GeneralizedPower/FueterSceGeneralizedCK.lean`: `Δᵐ [(x₀ + x)ˡ] = (−1)ᵐ τₙ[xˡ]`
(`eqOn_smoothCKLaplacian_iterate_zpow_fueterSceQianPow`), the `(−1)ᵐ` being the factor
`(−1)^{(1−n)/2}` left out, and `λₙ/(n−1)! = (−1)ᵐ γ_m` (`qianLambda_div_factorial_odd`, [DDG23,
Remark 4.8, p. 13]).

Not formalized: the source's passage to holomorphic `f` through Laurent series, with its claim
that `τₙ` commutes with them (cited from its [25]); and the factor `(−1)^{(1−n)/2}` of Theorem 4.4
and (4.7), common to both sides and, for even `n`, not a real number.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The monogenic monomials -/

/-- **The constant `λₙ = 2^{n−1} Γ((n + 1)/2)²`** [DDG23, Definition 4.3, pp. 10–11]. -/
def qianLambda (n : ℕ) : ℝ := 2 ^ (n - 1) * Real.Gamma (((n : ℝ) + 1) / 2) ^ 2

/-- **The monogenic monomial of negative order** `P^{(−(j+1))} = ((−1)ʲ λₙ/j!) ∂₀ʲ (x̄/|x|^{n+1})`
[DDG23, Definition 4.3, p. 10, `k = j + 1`]; the source's `σ_{n+1} E` is `x̄/|x|^{n+1}`. -/
def monogenicMonomialNeg (n j : ℕ) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  ((-1) ^ j * qianLambda n / (j ! : ℝ)) • smoothCKTimeDerivative^[j] (ckCauchyKernel n)

/-- **The monogenic monomial of nonnegative order** `P^{(j)} = I[P^{(−(j+1))}]`
[DDG23, Definition 4.3, p. 10, `k = j + 1`]. -/
def monogenicMonomialPos (n j : ℕ) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  ckInversion (monogenicMonomialNeg n j)

/-- **The monogenic monomials** `P^{(ℓ)}`, `ℓ ∈ ℤ` [DDG23, Definition 4.3, p. 10]. -/
def monogenicMonomial (n : ℕ) : ℤ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n
  | Int.ofNat j => monogenicMonomialPos n j
  | Int.negSucc j => monogenicMonomialNeg n j

/-- **The Fueter–Sce–Qian map on `xˡ`, as computed in [DDG23, Theorem 4.4, p. 11]**, without its
factor `(−1)^{(1−n)/2}`: `sgn(−x₀)^{n−1} P^{(ℓ)}` for `ℓ < 0`, `0` for `0 ≤ ℓ ≤ n − 2`, and
`P^{(ℓ+1−n)}` for `ℓ ≥ n − 1`. The source defines `τₙ[xˡ]` in (3.3), p. 8, through the Fourier
multiplier `(−Δ)^{(n−1)/2}` and cites Theorem 4.4 from its [25, 29]. -/
def fueterSceQianPow (n : ℕ) (ℓ : ℤ) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  if ℓ < 0 then ((SignType.sign (-p.1) : ℝ) ^ (n - 1)) • monogenicMonomial n ℓ p
  else if ℓ ≤ (n : ℤ) - 2 then 0 else monogenicMonomial n (ℓ + 1 - n) p

/-! ## Signs, derivatives of powers and constants -/

theorem abs_fst_sub_lt_of_mem_axialDomain {t₀ ε : ℝ} (hε : ε ≤ |t₀|)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialDomain n (Metric.ball (t₀, 0) ε)) :
    |p.1 - t₀| < |t₀| := by
  have hq : dist ((p.1, euclideanNormSq p.2) : ℝ × ℝ) (t₀, 0) < ε := hp
  rw [Prod.dist_eq, Real.dist_eq] at hq
  exact ((le_max_left _ _).trans_lt hq).trans_le hε

theorem sign_eq_of_abs_sub_lt {s t₀ : ℝ} (h : |s - t₀| < |t₀|) :
    SignType.sign s = SignType.sign t₀ := by
  rcases lt_trichotomy t₀ 0 with ht | ht | ht
  · rw [abs_of_neg ht] at h
    have := (abs_lt.1 h).2
    rw [sign_neg ht, sign_neg (by linarith)]
  · rw [ht, sub_zero, abs_zero] at h
    exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos ht] at h
    have := (abs_lt.1 h).1
    rw [sign_pos ht, sign_pos (by linarith)]

theorem ne_zero_of_abs_sub_lt {s t₀ : ℝ} (h : |s - t₀| < |t₀|) : s ≠ 0 := by
  rintro rfl
  rw [zero_sub, abs_neg] at h
  exact lt_irrefl _ h

theorem sign_sq_of_ne_zero {t : ℝ} (ht : t ≠ 0) : (SignType.sign t : ℝ) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne ht with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

theorem contDiffAt_zpow_of_ne_zero (ℓ : ℤ) (r : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ r (fun s : ℝ => s ^ ℓ) t := by
  cases ℓ with
  | ofNat k =>
    have h : (fun s : ℝ => s ^ (Int.ofNat k)) = fun s => s ^ k := funext fun s => zpow_natCast s k
    rw [h]
    exact (contDiff_id.pow k).contDiffAt
  | negSucc j =>
    have h : (fun s : ℝ => s ^ (Int.negSucc j)) = fun s => (s ^ (j + 1))⁻¹ :=
      funext fun s => zpow_negSucc s j
    rw [h]
    exact (contDiffAt_id.pow (j + 1)).inv (pow_ne_zero _ ht)

/-- The derivatives of `t ↦ tˡ v`, `ℓ ∈ ℤ`, at `t ≠ 0`. -/
theorem iterate_deriv_zpow_smul (ℓ : ℤ) (r : ℕ) (v : EuclideanCliffordCoordinates n) {t : ℝ}
    (ht : t ≠ 0) :
    deriv^[r] (fun s : ℝ => s ^ ℓ • v) t =
      ((∏ i ∈ Finset.range r, ((ℓ : ℝ) - i)) * t ^ (ℓ - r)) • v := by
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_smul_const (contDiffAt_zpow_of_ne_zero ℓ r ht),
    iteratedDeriv_eq_iterate, iter_deriv_zpow]

/-- The derivatives of a Laurent polynomial `∑_ℓ a_ℓ tˡ v` at `t ≠ 0`, termwise. -/
theorem iterate_deriv_sum_zpow_smul (S : Finset ℤ) (a : ℤ → ℝ) (r : ℕ)
    (v : EuclideanCliffordCoordinates n) {t : ℝ} (ht : t ≠ 0) :
    deriv^[r] (fun s : ℝ => ∑ ℓ ∈ S, a ℓ • (s ^ ℓ • v)) t =
      ∑ ℓ ∈ S, a ℓ • deriv^[r] (fun s : ℝ => s ^ ℓ • v) t := by
  have hc : ∀ ℓ ∈ S, ContDiffAt ℝ r (fun s : ℝ => a ℓ • (s ^ ℓ • v)) t := fun ℓ _ =>
    ((contDiffAt_zpow_of_ne_zero ℓ r ht).smul (contDiffAt_const (c := v))).const_smul (a ℓ)
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_fun_sum_apply hc,
    sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_fun_const_smul_field,
    iteratedDeriv_eq_iterate]

/-- The derivatives of `t ↦ tᴺ v`. -/
theorem iterate_deriv_pow_smul (N r : ℕ) (v : EuclideanCliffordCoordinates n) :
    (deriv^[r] fun s : ℝ => s ^ N • v) =
      fun t => ((∏ i ∈ Finset.range r, ((N : ℝ) - i)) * t ^ (N - r)) • v := by
  funext t
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_smul_const (contDiff_id.pow N).contDiffAt,
    iteratedDeriv_eq_iterate, iter_deriv_pow]

/-- `a! ∏_{i<r} (a + r − i) = (a + r)!`. -/
theorem factorial_mul_prod_add_sub (a r : ℕ) :
    (a ! : ℝ) * ∏ i ∈ Finset.range r, ((a : ℝ) + r - i) = ((a + r) ! : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ']
    have h : ∀ i ∈ Finset.range r, ((a : ℝ) + ((r + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) =
        (a : ℝ) + r - i := fun i _ => by push_cast; ring
    rw [Finset.prod_congr rfl h, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ]
    push_cast
    ring

/-- `(−1)ʲ ∏_{i<j} (−(m + 1) − i) = (m + j)!/m!`. -/
theorem neg_one_pow_mul_prod_neg_sub (m j : ℕ) :
    (-1 : ℝ) ^ j * ∏ i ∈ Finset.range j, (-((m + 1 : ℕ) : ℝ) - i) = ((m + j) ! : ℝ) / m ! := by
  rw [prod_neg_sub_eq, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    eq_div_iff (by positivity), mul_comm, ← factorial_mul_prod_add_one_add m j]
  push_cast
  rfl

/-! ## Proposition 4.6 -/

/-- **The monogenic monomials of negative order as generalized CK extensions**
[DDG23, Proposition 4.6 (4.3), p. 12], `n ≥ 1`: near every axis point `t₀ ≠ 0`,
`P^{(−(j+1))} = λₙ (n+j−1)!/(j! (n−1)!) sgn(x₀)^{n−1} GCK[x₀^{−n−j}]`. -/
theorem eqOn_monogenicMonomialNeg_generalizedCKAnalytic (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (j : ℕ) :
    ∃ ε > 0, ε ≤ |t₀| ∧ EqOn (monogenicMonomialNeg n j)
      (fun p => (qianLambda n * (n + j - 1)! / (j ! * (n - 1)!) *
          (SignType.sign p.1 : ℝ) ^ (n - 1)) •
        generalizedCKAnalytic (fun t => t ^ (-(n : ℤ) - j) • 𝔈 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨ε, hε, h⟩ := eqOn_iterate_smoothCKTimeDerivative_ckCauchyKernel (n := n) hn ht₀ j
  refine ⟨min ε |t₀|, lt_min hε (abs_pos.2 ht₀), min_le_right _ _, fun p hp => ?_⟩
  have hp1 := abs_fst_sub_lt_of_mem_axialDomain (min_le_right _ _) hp
  have hpε : p ∈ axialDomain n (Metric.ball (t₀, 0) ε) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  set c : ℝ := (SignType.sign t₀ : ℝ) ^ (n + 1) * ∏ i ∈ Finset.range j, (-(n : ℝ) - i)
  have hcongr : generalizedCKAnalytic (deriv^[j] fun t => 𝔈 (ckCauchyKernel n (t, 0))) p =
      generalizedCKAnalytic (fun t => c • (t ^ (-(n : ℤ) - j) • 𝔈 1)) p := by
    refine generalizedCKAnalytic_congr ?_
    have hopen : IsOpen {t : ℝ | |t - t₀| < |t₀|} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hp1] with t ht
    rw [iterate_deriv_ckCauchyKernel_axis (ne_zero_of_abs_sub_lt ht), sign_eq_of_abs_sub_lt ht,
      smul_smul, mul_assoc]
  simp only [monogenicMonomialNeg, Pi.smul_apply]
  rw [h hpε, hcongr, generalizedCKAnalytic_const_smul, smul_smul, sign_eq_of_abs_sub_lt hp1]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs := sign_sq_of_ne_zero ht₀
  have hprod := neg_one_pow_mul_prod_neg_sub m j
  simp only [c, Nat.add_sub_cancel, show m + 1 + j - 1 = m + j by omega]
  rw [show m + 1 + 1 = m + 2 by ring, pow_add (SignType.sign t₀ : ℝ) m 2, hs, mul_one]
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  field_simp
  rw [eq_div_iff hm] at hprod
  linear_combination (qianLambda (m + 1) * (SignType.sign t₀ : ℝ) ^ m) * hprod

/-- **The monogenic monomials of negative order through `∂₀^{n−1}`**
[DDG23, Proposition 4.6 (4.5), p. 12], `n ≥ 1`: near every axis point `t₀ ≠ 0`,
`P^{(−(j+1))} = λₙ/(n−1)! sgn(−x₀)^{n−1} GCK[∂₀^{n−1} x₀^{−(j+1)}]`. -/
theorem eqOn_monogenicMonomialNeg_generalizedCKAnalytic_iterate_deriv (hn : n ≠ 0) {t₀ : ℝ}
    (ht₀ : t₀ ≠ 0)
    (j : ℕ) :
    ∃ ε > 0, ε ≤ |t₀| ∧ EqOn (monogenicMonomialNeg n j)
      (fun p => (qianLambda n / (n - 1)! * (SignType.sign (-p.1) : ℝ) ^ (n - 1)) •
        generalizedCKAnalytic (deriv^[n - 1] fun t => t ^ (-((j : ℤ) + 1)) • 𝔈 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨ε, hε, hεt, h⟩ := eqOn_monogenicMonomialNeg_generalizedCKAnalytic hn ht₀ j
  refine ⟨ε, hε, hεt, fun p hp => ?_⟩
  have hp1 := abs_fst_sub_lt_of_mem_axialDomain hεt hp
  rw [h hp]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 1 + j - 1 = m + j by omega]
  have hcongr : generalizedCKAnalytic (deriv^[m] fun t => t ^ (-((j : ℤ) + 1)) •
        euclideanCliffordCoordinateEquiv (m + 1) 1) p =
      generalizedCKAnalytic (fun t => (∏ i ∈ Finset.range m, (-(((j + 1 : ℕ) : ℝ)) - i)) •
        (t ^ (-((m + 1 : ℕ) : ℤ) - j) • euclideanCliffordCoordinateEquiv (m + 1) 1)) p := by
    refine generalizedCKAnalytic_congr ?_
    filter_upwards [isOpen_ne.mem_nhds (ne_zero_of_abs_sub_lt hp1)] with t ht
    rw [iterate_deriv_zpow_smul _ _ _ ht, smul_smul]
    congr 1
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
    · congr 1
      push_cast
      ring
  rw [hcongr, generalizedCKAnalytic_const_smul, smul_smul]
  congr 1
  -- the constants
  have h3 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hc : ∏ i ∈ Finset.range m, (-(((j + 1 : ℕ) : ℝ)) - i) =
      (-1) ^ m * ((j + m) ! / j ! : ℝ) := by
    have h2 := neg_one_pow_mul_prod_neg_sub j m
    calc _ = ((-1 : ℝ) ^ m) ^ 2 * ∏ i ∈ Finset.range m, (-(((j + 1 : ℕ) : ℝ)) - i) := by
          rw [h3, one_mul]
      _ = (-1) ^ m * ((j + m) ! / j ! : ℝ) := by rw [sq, mul_assoc, h2]
  rw [hc, Left.sign_neg, SignType.coe_neg, neg_pow, show m + j = j + m by ring]
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  linear_combination (-(qianLambda (m + 1) * ((j + m) ! : ℝ) / ((j ! : ℝ) * m !) *
    (SignType.sign p.1 : ℝ) ^ m)) * h3

/-- **The monogenic monomials of nonnegative order as generalized CK extensions**
[DDG23, Proposition 4.6 (4.4), p. 12], `n ≥ 1`: near every axis point `t₀ ≠ 0`,
`P^{(j)} = λₙ (n+j−1)!/(j! (n−1)!) GCK[x₀ʲ]`. -/
theorem eqOn_monogenicMonomialPos_generalizedCKAnalytic (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (j : ℕ) :
    ∃ ε > 0, EqOn (monogenicMonomialPos n j)
      (fun p => (qianLambda n * (n + j - 1)! / (j ! * (n - 1)!)) •
        generalizedCKAnalytic (fun t => t ^ j • 𝔈 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨ε, hε, h⟩ := eqOn_ckInversion_iterate_ckCauchyKernel (n := n) hn ht₀ j
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hI : monogenicMonomialPos n j p = ((-1) ^ j * qianLambda n / (j ! : ℝ)) •
      ckInversion (smoothCKTimeDerivative^[j] (ckCauchyKernel n)) p := by
    simp only [monogenicMonomialPos, monogenicMonomialNeg, ckInversion, Pi.smul_apply,
      mul_smul_comm]
  rw [hI, h hp, smul_smul]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 1 + j - 1 = m + j by omega]
  have hprod := neg_one_pow_mul_prod_neg_sub m j
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  push_cast at hprod ⊢
  rw [show ((-1 : ℝ) ^ j * qianLambda (m + 1) / j !) *
      ∏ i ∈ Finset.range j, (-((m : ℝ) + 1) - i) =
      qianLambda (m + 1) / j ! * ((-1) ^ j * ∏ i ∈ Finset.range j, (-((m : ℝ) + 1) - i)) by ring,
    hprod]
  field_simp

/-- **The monogenic monomials of nonnegative order through `∂₀^{n−1}`**
[DDG23, Proposition 4.6 (4.6), p. 12], `n ≥ 1`: near every axis point `t₀ ≠ 0`,
`P^{(j)} = λₙ/(n−1)! GCK[∂₀^{n−1} x₀^{n+j−1}]`. -/
theorem eqOn_monogenicMonomialPos_generalizedCKAnalytic_iterate_deriv (hn : n ≠ 0) {t₀ : ℝ}
    (ht₀ : t₀ ≠ 0)
    (j : ℕ) :
    ∃ ε > 0, EqOn (monogenicMonomialPos n j)
      (fun p => (qianLambda n / (n - 1)!) •
        generalizedCKAnalytic (deriv^[n - 1] fun t => t ^ (n + j - 1) • 𝔈 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨ε, hε, h⟩ := eqOn_monogenicMonomialPos_generalizedCKAnalytic hn ht₀ j
  refine ⟨ε, hε, fun p hp => ?_⟩
  rw [h hp, iterate_deriv_pow_smul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 1 + j - 1 = m + j by omega,
    show m + j - m = j by omega]
  simp only [mul_smul, generalizedCKAnalytic_const_smul]
  rw [smul_smul]
  congr 1
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  have hP : ∏ x ∈ Finset.range m, (((m + j : ℕ) : ℝ) - x) = ((m + j) ! : ℝ) / j ! := by
    rw [eq_div_iff hj, mul_comm, show m + j = j + m by ring, ← factorial_mul_prod_add_sub j m]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by push_cast; ring
  rw [hP]
  field_simp

/-! ## Theorem 4.7 on the powers of `x` -/

/-- **The Fueter–Sce–Qian map on `xˡ` as a generalized CK extension, every dimension**
[DDG23, Theorem 4.7, p. 12, on `f(z) = zˡ`, with Theorem 4.4, p. 11, and Proposition 4.6, p. 12],
`n ≥ 1`, `ℓ ∈ ℤ`: near every axis point `t₀ ≠ 0`, the right-hand side `τₙ[xˡ]` of Theorem 4.4
(without its factor `(−1)^{(1−n)/2}`) is `λₙ/(n−1)! GCK[∂₀^{n−1} x₀ˡ]`. -/
theorem eqOn_fueterSceQianPow_generalizedCKAnalytic (hn : n ≠ 0) (ℓ : ℤ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ∃ ε > 0, EqOn (fueterSceQianPow n ℓ)
      (fun p => (qianLambda n / (n - 1)!) •
        generalizedCKAnalytic (deriv^[n - 1] fun t => t ^ ℓ • 𝔈 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  cases ℓ with
  | negSucc j =>
    obtain ⟨ε, hε, hεt, h⟩ := eqOn_monogenicMonomialNeg_generalizedCKAnalytic_iterate_deriv hn ht₀ j
    refine ⟨ε, hε, fun p hp => ?_⟩
    have hp1 := abs_fst_sub_lt_of_mem_axialDomain hεt hp
    have hneg : Int.negSucc j = -((j : ℤ) + 1) := Int.negSucc_eq j
    simp only [fueterSceQianPow, Int.negSucc_lt_zero j, ↓reduceIte, monogenicMonomial]
    rw [h hp, smul_smul, hneg]
    congr 1
    have hs : (SignType.sign (-p.1) : ℝ) ^ 2 = 1 :=
      sign_sq_of_ne_zero (neg_ne_zero.2 (ne_zero_of_abs_sub_lt hp1))
    rw [← mul_assoc, mul_comm _ (qianLambda n / _), mul_assoc, ← pow_add, ← two_mul, pow_mul, hs,
      one_pow, mul_one]
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]
    have hk0 : ¬ ((k : ℤ) < 0) := by omega
    by_cases hk : (k : ℤ) ≤ (n : ℤ) - 2
    · refine ⟨1, one_pos, fun p _ => ?_⟩
      simp only [fueterSceQianPow, hk0, hk, ↓reduceIte]
      have hfun : (deriv^[n - 1] fun t : ℝ => t ^ (k : ℤ) • 𝔈 1) =
          fun t => (0 : ℝ) • (((∏ i ∈ Finset.range (n - 1), ((k : ℝ) - i)) * t ^ (k - (n - 1)))
            • 𝔈 1) := by
        have h0 : ∏ i ∈ Finset.range (n - 1), ((k : ℝ) - i) = 0 :=
          Finset.prod_eq_zero (i := k) (Finset.mem_range.2 (by omega)) (sub_self _)
        have hz : (fun t : ℝ => t ^ (k : ℤ) • 𝔈 1) = fun t => t ^ k • 𝔈 1 :=
          funext fun t => by rw [zpow_natCast]
        rw [hz, iterate_deriv_pow_smul, h0]
        simp
      rw [hfun, generalizedCKAnalytic_const_smul, zero_smul, smul_zero]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + (n - 1) := ⟨k - (n - 1), by omega⟩
      obtain ⟨ε, hε, h⟩ := eqOn_monogenicMonomialPos_generalizedCKAnalytic_iterate_deriv hn ht₀ j
      refine ⟨ε, hε, fun p hp => ?_⟩
      simp only [fueterSceQianPow, hk0, hk, ↓reduceIte]
      have hidx : ((j + (n - 1) : ℕ) : ℤ) + 1 - n = (j : ℤ) := by omega
      have hz : (fun t : ℝ => t ^ ((j + (n - 1) : ℕ) : ℤ) • 𝔈 1) =
          fun t => t ^ (n + j - 1) • 𝔈 1 :=
        funext fun t => by rw [zpow_natCast, show j + (n - 1) = n + j - 1 by omega]
      rw [hidx, hz]
      exact h hp

/-! ## Linearity of the generalized CK extension -/

/-- **The generalized CK extension is additive** near every axis point `t₀` where both functions
are real-analytic, `n ≥ 1`: there both are the series `∑ₖ Q_k(x₀ − t₀, x) cₖ` of their power
series at `t₀`, which converge absolutely. -/
theorem eqOn_generalizedCKAnalytic_add (hn : n ≠ 0) {f g : ℝ → EuclideanCliffordCoordinates n}
    {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) (hg : AnalyticAt ℝ g t₀) :
    ∃ ε > 0, EqOn (generalizedCKAnalytic fun t => f t + g t)
        (fun p => generalizedCKAnalytic f p + generalizedCKAnalytic g p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨R₁, hR₁, c, hc, hfc⟩ := exists_powSeries_of_analyticAt hf
  obtain ⟨R₂, hR₂, d, hd, hgd⟩ := exists_powSeries_of_analyticAt hg
  set R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hcd : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k + d k)‖ * r ^ k := by
    intro r hr hrR
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((hc r hr (hrR.trans_le (min_le_left _ _))).add (hd r hr (hrR.trans_le (min_le_right _ _))))
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  have hser : ∀ (e : ℕ → EuclideanCliffordAlgebra n) (R' : ℝ),
      (∀ r, 0 ≤ r → r < R' → Summable fun k => ‖𝔈 (e k)‖ * r ^ k) →
      ∀ s : ℝ, |s - t₀| < R' → Summable fun k => (s - t₀) ^ k • 𝔈 (e k) := by
    intro e R' he s hs
    refine Summable.of_norm_bounded (he _ (abs_nonneg _) hs) fun k => ?_
    rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
  have hfgcd : ∀ s, |s - t₀| < R → f s + g s = ∑' k, (s - t₀) ^ k • 𝔈 (c k + d k) := by
    intro s hs
    have hs₁ : |s - t₀| < R₁ := hs.trans_le (min_le_left _ _)
    have hs₂ : |s - t₀| < R₂ := hs.trans_le (min_le_right _ _)
    rw [hfc s hs₁, hgd s hs₂, ← Summable.tsum_add (hser c R₁ hc s hs₁) (hser d R₂ hd s hs₂)]
    simp only [map_add, smul_add]
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  have hterm : ∀ (e : ℕ → EuclideanCliffordAlgebra n) (R' : ℝ),
      (∀ r, 0 ≤ r → r < R' → Summable fun k => ‖𝔈 (e k)‖ * r ^ k) →
      ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < R' →
        Summable fun k => 𝔈 (generalizedCKTerm t₀ (e k) k p) := by
    intro e R' he p hp
    have h0 : 0 ≤ |p.1 - t₀| + euclideanNorm p.2 :=
      add_nonneg (abs_nonneg _) (euclideanNorm_nonneg _)
    refine Summable.of_norm_bounded ((he _ h0 hp).mul_left K) fun k => ?_
    calc _ ≤ K * ‖𝔈 (e k)‖ * (|p.1 - t₀| + euclideanNorm p.2) ^ k :=
          norm_generalizedCKTerm_le hn hK hKx t₀ (e k) k p
      _ = _ := by ring
  refine ⟨generalizedCKRadius R, generalizedCKRadius_pos hR, fun p hp => ?_⟩
  have hpR := abs_add_euclideanNorm_lt_of_mem hR le_rfl hp
  have hp₁ : |p.1 - t₀| + euclideanNorm p.2 < R₁ := hpR.trans_le (min_le_left _ _)
  have hp₂ : |p.1 - t₀| + euclideanNorm p.2 < R₂ := hpR.trans_le (min_le_right _ _)
  show generalizedCKAnalytic (fun t => f t + g t) p = generalizedCKAnalytic f p +
      generalizedCKAnalytic g p
  rw [← generalizedCKSeries_eq_generalizedCKAnalytic (f₀ := fun t => f t + g t) hn hcd hfgcd hpR,
    ← generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc hp₁,
        ← generalizedCKSeries_eq_generalizedCKAnalytic hn hd hgd hp₂]
  simp only [generalizedCKSeries]
  rw [← map_add, ← Summable.tsum_add (hterm c R₁ hc p hp₁) (hterm d R₂ hd p hp₂)]
  congr 1
  refine tsum_congr fun k => ?_
  rw [generalizedCKTerm, generalizedCKTerm, generalizedCKTerm, mul_add, map_add]

/-- **The generalized CK extension of a finite sum** is the sum of the extensions near every axis
point `t₀` where all summands are real-analytic, `n ≥ 1`. -/
theorem eqOn_generalizedCKAnalytic_sum (hn : n ≠ 0) {ι : Type*} (S : Finset ι)
    {f : ι → ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (hf : ∀ i ∈ S, AnalyticAt ℝ (f i) t₀) :
    ∃ ε > 0, EqOn (generalizedCKAnalytic fun t => ∑ i ∈ S, f i t)
        (fun p => ∑ i ∈ S, generalizedCKAnalytic (f i) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun p _ => ?_⟩
    have h0 := generalizedCKAnalytic_const_smul (0 : ℝ)
        (fun _ => (0 : EuclideanCliffordCoordinates n)) p
    simp only [zero_smul] at h0
    simpa using h0
  | insert a S ha ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hS : AnalyticAt ℝ (fun t => ∑ i ∈ S, f i t) t₀ := by
      have := S.analyticAt_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_fn] using this
    obtain ⟨ε₂, hε₂, h₂⟩ := eqOn_generalizedCKAnalytic_add hn (hf a (Finset.mem_insert_self a S)) hS
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_⟩
    have hp₁ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₁) :=
      Metric.ball_subset_ball (min_le_left _ _) hp
    have hp₂ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₂) :=
      Metric.ball_subset_ball (min_le_right _ _) hp
    have hfun : (fun t => ∑ i ∈ insert a S, f i t) = fun t => f a t + ∑ i ∈ S, f i t := by
      funext t
      rw [Finset.sum_insert ha]
    show generalizedCKAnalytic (fun t => ∑ i ∈ insert a S, f i t) p = ∑ i ∈ insert a S,
        generalizedCKAnalytic (f i) p
    rw [hfun, h₂ hp₂, Finset.sum_insert ha]
    exact congrArg _ (h₁ hp₁)

/-! ## Theorem 4.7 on Laurent polynomials -/

/-- **The Fueter–Sce–Qian map on a Laurent polynomial as a generalized CK extension, every
dimension** [DDG23, Theorem 4.7, p. 12, and its proof, p. 13, for `f(z) = ∑_{ℓ∈S} a_ℓ zˡ` with
`a_ℓ ∈ ℝ`, `S ⊆ ℤ` finite], `n ≥ 1`: near every axis point `t₀ ≠ 0`, `τₙ` extended linearly from
the right-hand sides of Theorem 4.4 (without their factor `(−1)^{(1−n)/2}`) gives
`∑_ℓ a_ℓ τₙ[xˡ] = λₙ/(n−1)! GCK[∂₀^{n−1} f(x₀)]`. -/
theorem eqOn_sum_fueterSceQianPow_generalizedCKAnalytic (hn : n ≠ 0) (S : Finset ℤ) (a : ℤ → ℝ)
    {t₀ : ℝ}
    (ht₀ : t₀ ≠ 0) :
    ∃ ε > 0, EqOn (fun p => ∑ ℓ ∈ S, a ℓ • fueterSceQianPow n ℓ p)
      (fun p => (qianLambda n / (n - 1)!) •
        generalizedCKAnalytic (deriv^[n - 1] fun t => ∑ ℓ ∈ S, a ℓ • (t ^ ℓ • 𝔈 1)) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  classical
  set v : ℤ → ℝ → EuclideanCliffordCoordinates n := fun ℓ => deriv^[n - 1] fun t => t ^ ℓ • 𝔈 1
  -- each `∂₀^{n−1} x₀ˡ` is analytic off `0`
  have hv : ∀ ℓ, AnalyticAt ℝ (v ℓ) t₀ := by
    intro ℓ
    have hA : AnalyticAt ℝ (fun t : ℝ => ((∏ i ∈ Finset.range (n - 1), ((ℓ : ℝ) - i)) *
        t ^ (ℓ - ((n - 1 : ℕ) : ℤ))) • 𝔈 1) t₀ :=
      (analyticAt_const.mul (analyticAt_id.zpow ht₀)).smul analyticAt_const
    refine hA.congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht₀] with t ht
    exact (iterate_deriv_zpow_smul ℓ (n - 1) _ ht).symm
  obtain ⟨ε₀, hε₀, h₀⟩ := eqOn_generalizedCKAnalytic_sum hn S (f := fun ℓ t => a ℓ • v ℓ t)
      (t₀ := t₀)
    fun ℓ _ => (analyticAt_const (v := a ℓ)).smul (hv ℓ)
  -- the monomial identities, on a common neighbourhood
  have hmono : ∀ ℓ, ∃ ε > 0, EqOn (fueterSceQianPow n ℓ)
      (fun p => (qianLambda n / (n - 1)!) • generalizedCKAnalytic (v ℓ) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := fun ℓ =>
    eqOn_fueterSceQianPow_generalizedCKAnalytic hn ℓ ht₀
  choose ε hε h using hmono
  have hδ : ∀ T : Finset ℤ, ∃ δ > 0, ∀ ℓ ∈ T, δ ≤ ε ℓ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun ℓ hℓ => absurd hℓ (Finset.notMem_empty ℓ)⟩
    | insert b T _ ih =>
      obtain ⟨δ, hδ, hδT⟩ := ih
      refine ⟨min δ (ε b), lt_min hδ (hε b), fun ℓ hℓ => ?_⟩
      rcases Finset.mem_insert.1 hℓ with rfl | hℓ
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hδT ℓ hℓ)
  obtain ⟨δ, hδ, hδS⟩ := hδ S
  refine ⟨min (min ε₀ |t₀|) δ, lt_min (lt_min hε₀ (abs_pos.2 ht₀)) hδ, fun p hp => ?_⟩
  have hp₀ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₀) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp
  have hp1 := abs_fst_sub_lt_of_mem_axialDomain ((min_le_left _ _).trans (min_le_right _ _)) hp
  have hpℓ : ∀ ℓ ∈ S, p ∈ axialDomain n (Metric.ball (t₀, 0) (ε ℓ)) := fun ℓ hℓ =>
    Metric.ball_subset_ball ((min_le_right _ _).trans (hδS ℓ hℓ)) hp
  have hcongr : generalizedCKAnalytic (deriv^[n - 1] fun t => ∑ ℓ ∈ S, a ℓ • (t ^ ℓ • 𝔈 1)) p =
      generalizedCKAnalytic (fun t => ∑ ℓ ∈ S, a ℓ • v ℓ t) p := by
    refine generalizedCKAnalytic_congr ?_
    filter_upwards [isOpen_ne.mem_nhds (ne_zero_of_abs_sub_lt hp1)] with t ht
    exact iterate_deriv_sum_zpow_smul S a (n - 1) _ ht
  beta_reduce
  rw [hcongr, h₀ hp₀, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [h ℓ (hpℓ ℓ hℓ), generalizedCKAnalytic_const_smul, smul_comm]


/-! ## Odd dimensions -/

/-- `λ_{2m+1}/(2m)! = (−1)ᵐ γ_m`, `γ_m` the constant of Theorem 4.2 [DDG23, Remark 4.8, p. 13]. -/
theorem qianLambda_div_factorial_odd (m : ℕ) :
    qianLambda (2 * m + 1) / ((2 * m + 1 - 1) ! : ℝ) = (-1) ^ m * fueterSceConst m := by
  have h1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [fueterSceConst_eq_Gamma, qianLambda, Nat.add_sub_cancel]
  linear_combination (-(2 ^ (2 * m) / ((2 * m) ! : ℝ) *
    Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2)) * h1

/-- The `r`-th derivative of `zˡ` on the real axis, `ℓ ∈ ℤ`. -/
theorem iteratedDeriv_zpow_ofReal (ℓ : ℤ) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun z : ℂ => z ^ ℓ) (t : ℂ) =
      (((∏ i ∈ Finset.range r, ((ℓ : ℝ) - i)) * t ^ (ℓ - r) : ℝ) : ℂ) := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow]
  push_cast
  rfl

/-- **For odd `n` the map of Theorem 4.4 is the Fueter–Sce map up to its unit factor**
[DDG23, (3.3) and the remark after it, p. 8; Theorem 4.4, p. 11]: for `n = 2m + 1`, `ℓ ∈ ℤ` and
every axis point `t₀ ≠ 0`, `Δᵐ [(x₀ + x)ˡ] = (−1)ᵐ τₙ[xˡ]` near `(t₀, 0)`, with `τₙ[xˡ]` the
right-hand side of Theorem 4.4 without its factor `(−1)^{(1−n)/2} = (−1)ᵐ`. -/
theorem eqOn_smoothCKLaplacian_iterate_zpow_fueterSceQianPow (m : ℕ) (ℓ : ℤ) {t₀ : ℝ}
    (ht₀ : t₀ ≠ 0) :
    ∃ ε > 0, EqOn
      (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA fun z => z ^ ℓ) (holB fun z => z ^ ℓ)))
      (fun p => ((-1 : ℝ) ^ m) • fueterSceQianPow (2 * m + 1) ℓ p)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  have hD : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have hf : DifferentiableOn ℂ (fun z : ℂ => z ^ ℓ) {z : ℂ | z ≠ 0} := fun z hz =>
    (differentiableAt_zpow.2 (Or.inl hz)).differentiableWithinAt
  have hint : ∀ z ∈ {z : ℂ | z ≠ 0}, (fun z : ℂ => z ^ ℓ) (starRingEnd ℂ z) =
      starRingEnd ℂ ((fun z : ℂ => z ^ ℓ) z) := fun z _ => (map_zpow₀ (starRingEnd ℂ) z _).symm
  obtain ⟨ε₁, hε₁, h₁⟩ := eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m
      hD hf hint
    (show (t₀ : ℂ) ≠ 0 from Complex.ofReal_ne_zero.2 ht₀)
  obtain ⟨ε₂, hε₂, h₂⟩ := eqOn_fueterSceQianPow_generalizedCKAnalytic (n := 2 * m + 1)
      (by omega) ℓ ht₀
  refine ⟨min (min ε₁ ε₂) |t₀|, lt_min (lt_min hε₁ hε₂) (abs_pos.2 ht₀), fun p hp => ?_⟩
  have hp₁ : p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε₁) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp
  have hp₂ : p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε₂) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp
  have hp1 := abs_fst_sub_lt_of_mem_axialDomain (min_le_right _ _) hp
  rw [h₁ hp₁]
  show _ = ((-1 : ℝ) ^ m) • fueterSceQianPow (2 * m + 1) ℓ p
  rw [h₂ hp₂, smul_smul, qianLambda_div_factorial_odd, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul, ← generalizedCKAnalytic_const_smul]
  refine generalizedCKAnalytic_congr ?_
  filter_upwards [isOpen_ne.mem_nhds (ne_zero_of_abs_sub_lt hp1)] with t ht
  rw [iteratedDeriv_zpow_ofReal, Complex.ofReal_re, show 2 * m + 1 - 1 = 2 * m by omega,
    iterate_deriv_zpow_smul _ _ _ ht, smul_smul]

end CliffordAnalysis

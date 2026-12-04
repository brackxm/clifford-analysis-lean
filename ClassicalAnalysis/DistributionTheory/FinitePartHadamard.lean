/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.FinitePart

/-!
# The finite part `Fp x₊^μ` for vector-valued functions, and Hadamard limits

[BDKS05, §1] for functions `Φ : ℝ → E` with values in a real Banach space and decaying at infinity
instead of compactly supported, and with the exponent allowed to be the negative integer
`μ = −n − 1` when the Taylor coefficient `Φ^{(n)}(0)` vanishes, the case without a logarithmic
term:

* `taylorAtZeroE`, `finitePartE` — `∑_{j<n} xʲ/j! Φ^{(j)}(0)` and
  `⟨Fp x₊^μ, Φ⟩ = ∫₀^∞ x^μ (Φ(x) − ∑_{j<n} Φ^{(j)}(0) xʲ/j!) dx`; `finitePartE_eq_finitePart` — for real
  `Φ` this is the library's `finitePart`; `finitePartE_const_mul` — `ℂ`-linearity;
* `integrableOn_finitePartE`, `tendsto_finitePartE` — the integrand is integrable on `(0, ∞)` and
  `∫_ε^∞ x^μ Φ + ∑_{j<n} ε^{μ+j+1}/(μ + j + 1)/j! Φ^{(j)}(0) → ⟨Fp x₊^μ, Φ⟩` as `ε → 0⁺`
  [BDKS05, (1.1)], for `−n − 1 < μ < −n`, for `n = 0 < μ + 1`, and for `μ = −n − 1` with
  `Φ^{(n)}(0) = 0`;
* `HasHadamardLimit` — `f(ε) + ∑_{k<K} ε^{−k−1} b_k → c` as `ε → 0⁺` for some `K` and `b`: `c` is
  the constant term of an expansion in negative integer powers of `ε`, Hadamard's *partie finie*;
  `HasHadamardLimit.unique` — **the constant term is unique** (`eq_zero_of_tendsto_sum_inv_pow_smul`:
  a finite sum `∑ ε^{−k−1} b_k` with a limit has limit `0`), `HasHadamardLimit.add`, `.neg`,
  `.congr'`, `.of_tendsto`;
* `hasHadamardLimit_integral_Ioi` — `ε ↦ ∫_ε^∞ x^μ Φ` has the Hadamard limit `⟨Fp x₊^μ, Φ⟩` at the
  integer exponents `μ = −n − 1` with `Φ^{(n)}(0) = 0` (and for `μ > −1`);
  `hasHadamardLimit_rpow_smul` — `ε ↦ ε^μ Ψ(ε)` has the Hadamard limit `0` for `μ > 0`, and for
  `μ = −N` when `Ψ^{(N)}(0) = 0`;
* `iteratedDeriv_eq_zero_of_neg` — **parity**: if `Φ(−r) = (−1)^p Φ(r)`, then `Φ^{(N)}(0) = 0` for
  `N + p` odd, the vanishing that removes the logarithmic terms.

`ClassicalAnalysis/RadialDistribution/FinitePartHomogeneous.lean` applies these to the radial finite
parts of homogeneous distributions on `ℝᵈ`, `d` odd.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Topology
open scoped ContDiff

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The finite part -/

/-- The Taylor polynomial of degree `< n` of `Φ : ℝ → E` at `0`, `∑_{j<n} xʲ/j! Φ^{(j)}(0)`. -/
def taylorAtZeroE (Φ : ℝ → E) (n : ℕ) (x : ℝ) : E :=
  ∑ j ∈ Finset.range n, (x ^ j / (j.factorial : ℝ)) • iteratedDeriv j Φ 0

/-- **The finite part** `⟨Fp x₊^μ, Φ⟩ = ∫₀^∞ x^μ (Φ(x) − ∑_{j<n} Φ^{(j)}(0) xʲ/j!) dx` [BDKS05, (1.1)] of
a vector-valued `Φ`, meant for `−n − 1 < μ < −n`, for `n = 0` and `μ > −1`, and for `μ = −n − 1` with
`Φ^{(n)}(0) = 0`. -/
def finitePartE (n : ℕ) (μ : ℝ) (Φ : ℝ → E) : E :=
  ∫ x in Ioi 0, x ^ μ • (Φ x - taylorAtZeroE Φ n x)

/-- For real `Φ`, `finitePartE` is the library's `finitePart`. -/
theorem finitePartE_eq_finitePart (n : ℕ) (μ : ℝ) (φ : ℝ → ℝ) :
    finitePartE n μ φ = finitePart n μ φ := by
  have h : ∀ x, taylorAtZeroE φ n x = taylorAtZero φ n x := fun x => by
    simp only [taylorAtZeroE, taylorAtZero, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [finitePartE, finitePart, h, smul_eq_mul]

/-- The finite part is `ℂ`-linear in a complex-valued `Φ`. -/
theorem finitePartE_const_mul (n : ℕ) (μ : ℝ) (c : ℂ) (Φ : ℝ → ℂ) :
    finitePartE n μ (fun x => c * Φ x) = c * finitePartE n μ Φ := by
  have hT : ∀ x, taylorAtZeroE (fun x => c * Φ x) n x = c * taylorAtZeroE Φ n x := fun x => by
    have hd : ∀ j, iteratedDeriv j (fun x => c * Φ x) 0 = c * iteratedDeriv j Φ 0 := fun j => by
      have := iteratedDeriv_const_smul_field (𝕜 := ℝ) (x := 0) (n := j) c Φ
      simpa only [Pi.smul_def, smul_eq_mul] using this
    simp only [taylorAtZeroE, hd, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [finitePartE, finitePartE, ← smul_eq_mul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hT, Complex.real_smul, smul_eq_mul]
  ring

theorem taylorAtZeroE_succ_of_eq_zero {Φ : ℝ → E} {n : ℕ} (h : iteratedDeriv n Φ 0 = 0) :
    taylorAtZeroE Φ (n + 1) = taylorAtZeroE Φ n := by
  funext x
  simp [taylorAtZeroE, Finset.sum_range_succ, h]

/-- mathlib's Taylor polynomial `taylorWithinEval` of degree `n` on `[0, b]` at `0` is
`taylorAtZeroE` with `n + 1` terms. -/
theorem taylorWithinEval_Icc_eq_taylorAtZeroE {Φ : ℝ → E} (hΦ : ContDiff ℝ ∞ Φ) {b : ℝ}
    (hb : 0 < b) (n : ℕ) (x : ℝ) :
    taylorWithinEval Φ n (Icc 0 b) 0 x = taylorAtZeroE Φ (n + 1) x := by
  rw [taylor_within_apply, taylorAtZeroE]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
    (hΦ.contDiffAt.of_le (mod_cast le_top)) (left_mem_Icc.2 hb.le), sub_zero]
  congr 1
  ring

/-- **Taylor's bound at `0`**: `‖Φ(x) − ∑_{j<n} Φ^{(j)}(0)xʲ/j!‖ ≤ C xⁿ` on `[0, 1]`. -/
theorem exists_norm_sub_taylorAtZeroE_le {Φ : ℝ → E} (hΦ : ContDiff ℝ ∞ Φ) (n : ℕ) :
    ∃ C, ∀ x ∈ Icc (0 : ℝ) 1, ‖Φ x - taylorAtZeroE Φ n x‖ ≤ C * x ^ n := by
  rcases n with _ | k
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := Φ)
      (s := Icc (0 : ℝ) 1) hΦ.continuous.continuousOn
    exact ⟨C, fun x hx => by simpa [taylorAtZeroE] using hC x hx⟩
  · obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (f := Φ) (n := k)
      ((hΦ.of_le (mod_cast le_top)).contDiffOn)
    refine ⟨C, fun x hx => ?_⟩
    have := hC x hx
    rwa [taylorWithinEval_Icc_eq_taylorAtZeroE hΦ zero_lt_one, sub_zero] at this

/-- **The finite-part integrand is integrable** on `(0, ∞)`: near `0` by Taylor's bound, of order
`xⁿ`, or `x^{n+1}` when `Φ^{(n)}(0) = 0`; beyond `1` by the integrability of `x^μ Φ` there and of
`x^{μ+j}`, `μ + j < −1`. -/
theorem integrableOn_finitePartE {Φ : ℝ → E} (hΦ : ContDiff ℝ ∞ Φ) {n : ℕ} {μ : ℝ}
    (hinf : IntegrableOn (fun x => x ^ μ • Φ x) (Ioi 1))
    (h1 : -(n : ℝ) - 1 < μ ∨ (-(n : ℝ) - 2 < μ ∧ iteratedDeriv n Φ 0 = 0))
    (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    IntegrableOn (fun x => x ^ μ • (Φ x - taylorAtZeroE Φ n x)) (Ioi 0) := by
  have hcont : ContinuousOn (fun x => x ^ μ • (Φ x - taylorAtZeroE Φ n x)) (Ioi 0) := by
    refine ContinuousOn.smul (fun x hx => (continuousAt_rpow_const x μ
      (Or.inl (ne_of_gt hx))).continuousWithinAt) ?_
    refine (hΦ.continuous.sub ?_).continuousOn
    unfold taylorAtZeroE
    fun_prop
  obtain ⟨p, hp, C, hC⟩ : ∃ p : ℕ, -1 < μ + p ∧ ∃ C, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖Φ x - taylorAtZeroE Φ n x‖ ≤ C * x ^ p := by
    rcases h1 with h1 | ⟨h1, h0⟩
    · exact ⟨n, by linarith, exists_norm_sub_taylorAtZeroE_le hΦ n⟩
    · refine ⟨n + 1, by push_cast; linarith, ?_⟩
      rw [← taylorAtZeroE_succ_of_eq_zero h0]
      exact exists_norm_sub_taylorAtZeroE_le hΦ (n + 1)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun x : ℝ => |C| * x ^ (μ + p)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    refine hint.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
    rw [norm_smul, Real.norm_of_nonneg (rpow_pos_of_pos hx.1 μ).le,
      ← rpow_mul_pow_eq_rpow_add hx.1, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hC x (Ioc_subset_Icc_self hx)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hx.1.le p)))
      (rpow_nonneg hx.1.le μ)
  · have hpoly : IntegrableOn (fun x => ∑ j ∈ Finset.range n,
        (x ^ (μ + j) / (j.factorial : ℝ)) • iteratedDeriv j Φ 0) (Ioi 1) := by
      refine integrable_finsetSum _ fun j hj => ?_
      refine Integrable.smul_const ?_ _
      refine (integrableOn_Ioi_rpow_of_lt ?_ zero_lt_one).div_const _
      rcases h2 with h2 | h2
      · simp [h2] at hj
      · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
        linarith
    refine (hinf.sub hpoly).congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
    simp only [Pi.sub_apply, taylorAtZeroE, smul_sub, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← rpow_mul_pow_eq_rpow_add hx0, mul_div_assoc]

/-- **The `ε`-limit form of the finite part** [BDKS05, (1.1), second line]:
`∫_ε^∞ x^μ Φ + ∑_{j<n} ε^{μ+j+1}/(μ + j + 1)/j! Φ^{(j)}(0) → ⟨Fp x₊^μ, Φ⟩` as `ε → 0⁺`. -/
theorem tendsto_finitePartE [CompleteSpace E] {Φ : ℝ → E} (hΦ : ContDiff ℝ ∞ Φ) {n : ℕ} {μ : ℝ}
    (hinf : IntegrableOn (fun x => x ^ μ • Φ x) (Ioi 1))
    (h1 : -(n : ℝ) - 1 < μ ∨ (-(n : ℝ) - 2 < μ ∧ iteratedDeriv n Φ 0 = 0))
    (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ • Φ x) + ∑ j ∈ Finset.range n,
        (ε ^ (μ + j + 1) / (μ + j + 1) / (j.factorial : ℝ)) • iteratedDeriv j Φ 0)
      (𝓝[>] 0) (𝓝 (finitePartE n μ Φ)) := by
  set F := fun x : ℝ => x ^ μ • (Φ x - taylorAtZeroE Φ n x) with hF
  have hFi := integrableOn_finitePartE hΦ hinf h1 h2
  have hlt : ∀ j ∈ Finset.range n, μ + j < -1 := fun j hj => by
    rcases h2 with h2 | h2
    · simp [h2] at hj
    · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
      linarith
  have heq : ∀ ε : ℝ, 0 < ε → (∫ x in Ioi ε, x ^ μ • Φ x) + ∑ j ∈ Finset.range n,
      (ε ^ (μ + j + 1) / (μ + j + 1) / (j.factorial : ℝ)) • iteratedDeriv j Φ 0 =
        ∫ x in Ioi ε, F x := by
    intro ε hε
    have hFε : IntegrableOn F (Ioi ε) := hFi.mono_set (Ioi_subset_Ioi hε.le)
    have hpoly : ∀ j ∈ Finset.range n,
        IntegrableOn (fun x => (x ^ (μ + j) / (j.factorial : ℝ)) • iteratedDeriv j Φ 0) (Ioi ε) :=
      fun j hj => ((integrableOn_Ioi_rpow_of_lt (hlt j hj) hε).div_const _).smul_const _
    have hsplit : EqOn (fun x => x ^ μ • Φ x) (fun x => F x + ∑ j ∈ Finset.range n,
        (x ^ (μ + j) / (j.factorial : ℝ)) • iteratedDeriv j Φ 0) (Ioi ε) := fun x hx => by
      have hx0 : 0 < x := hε.trans hx
      simp only [hF, taylorAtZeroE, smul_sub, Finset.smul_sum, smul_smul]
      have : ∀ j ∈ Finset.range n, (x ^ μ * (x ^ j / (j.factorial : ℝ))) • iteratedDeriv j Φ 0 =
          (x ^ (μ + j) / (j.factorial : ℝ)) • iteratedDeriv j Φ 0 := fun j _ => by
        rw [← rpow_mul_pow_eq_rpow_add hx0, mul_div_assoc]
      rw [Finset.sum_congr rfl this]
      abel
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hFε
      (integrable_finsetSum _ hpoly), integral_finsetSum _ hpoly, add_assoc,
      ← Finset.sum_add_distrib]
    convert add_zero _ using 2
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_smul_const, integral_div, integral_Ioi_rpow_of_lt (hlt j hj) hε, ← add_smul]
    convert zero_smul ℝ (iteratedDeriv j Φ 0) using 2
    ring
  have hprim : Tendsto (fun ε => ∫ x in (0 : ℝ)..ε, F x) (𝓝[>] 0) (𝓝 0) := by
    have hcw : ContinuousWithinAt (fun ε => ∫ x in (0 : ℝ)..ε, F x) (Icc 0 1) 0 := by
      have := intervalIntegral.continuousOn_primitive_interval' (a := 0) (b₁ := 0) (b₂ := 1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
          (hFi.mono_set Ioc_subset_Ioi_self)) left_mem_uIcc
      rw [uIcc_of_le zero_le_one] at this
      exact this 0 (left_mem_Icc.2 zero_le_one)
    have := hcw.tendsto
    rw [intervalIntegral.integral_same] at this
    exact this.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      Ioo_subset_Icc_self))
  have hsum : ∀ ε : ℝ, 0 < ε → ∫ x in Ioi ε, F x = finitePartE n μ Φ - ∫ x in (0 : ℝ)..ε, F x := by
    intro ε hε
    rw [finitePartE, ← hF, ← Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hFi.mono_set Ioc_subset_Ioi_self) (hFi.mono_set (Ioi_subset_Ioi hε.le)),
      intervalIntegral.integral_of_le hε.le]
    abel
  have := (tendsto_const_nhds (x := finitePartE n μ Φ)).sub hprim
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [heq ε hε, hsum ε hε]

/-! ## Hadamard limits -/

/-- **A finite sum `∑_{k<K} ε^{−k−1} b_k` with a limit as `ε → 0⁺` has limit `0`** (and all `b_k`
vanish): multiplied by `ε^K`, it tends to `0` and to `b_{K−1}`. -/
theorem eq_zero_of_tendsto_sum_inv_pow_smul (K : ℕ) (b : ℕ → E) {c : E}
    (h : Tendsto (fun ε : ℝ => ∑ k ∈ Finset.range K, (ε ^ (k + 1))⁻¹ • b k) (𝓝[>] 0) (𝓝 c)) :
    c = 0 := by
  induction K generalizing c with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  | succ K ih =>
    have h1 : Tendsto (fun ε : ℝ => ε ^ (K + 1) • ∑ k ∈ Finset.range (K + 1),
        (ε ^ (k + 1))⁻¹ • b k) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (K + 1) • c)) :=
      (((continuous_pow (K + 1)).tendsto 0).mono_left nhdsWithin_le_nhds).smul h
    rw [zero_pow (Nat.succ_ne_zero K), zero_smul] at h1
    have hpoly : Continuous fun ε : ℝ => ∑ k ∈ Finset.range K, ε ^ (K - k) • b k + b K := by
      fun_prop
    have h0 : (∑ k ∈ Finset.range K, (0 : ℝ) ^ (K - k) • b k + b K) = b K := by
      rw [Finset.sum_eq_zero fun k hk => by
        rw [zero_pow (by have := Finset.mem_range.1 hk; omega), zero_smul], zero_add]
    have h2 : Tendsto (fun ε : ℝ => ε ^ (K + 1) • ∑ k ∈ Finset.range (K + 1),
        (ε ^ (k + 1))⁻¹ • b k) (𝓝[>] 0) (𝓝 (b K)) := by
      have := (hpoly.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [h0] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := ne_of_gt hε
      rw [Finset.sum_range_succ, smul_add, Finset.smul_sum, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero _ hε0), one_smul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkK := Finset.mem_range.1 hk
      rw [smul_smul]
      congr 1
      rw [show K + 1 = (K - k) + (k + 1) by omega, pow_add,
        mul_inv_cancel_right₀ (pow_ne_zero _ hε0)]
    have hbK : b K = 0 := tendsto_nhds_unique h2 h1
    apply ih
    have : (fun ε : ℝ => ∑ k ∈ Finset.range (K + 1), (ε ^ (k + 1))⁻¹ • b k) =
        fun ε => ∑ k ∈ Finset.range K, (ε ^ (k + 1))⁻¹ • b k := by
      funext ε
      rw [Finset.sum_range_succ, hbK, smul_zero, add_zero]
    rwa [this] at h

/-- Padding with zero coefficients: the sum over `k < K` is the sum over `k < K'`, `K ≤ K'`, of the
coefficients extended by `0`. -/
theorem sum_range_inv_pow_smul_pad {K K' : ℕ} (hK : K ≤ K') (b : ℕ → E) (ε : ℝ) :
    ∑ k ∈ Finset.range K', (ε ^ (k + 1))⁻¹ • (if k < K then b k else 0) =
      ∑ k ∈ Finset.range K, (ε ^ (k + 1))⁻¹ • b k := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hK) (fun k _ hk => by
    simp only [Finset.mem_range] at hk
    simp [hk])]
  exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.1 hk]

/-- **`f` has the Hadamard limit `c` at `0⁺`**: `f(ε) + ∑_{k<K} ε^{−k−1} b_k → c` as `ε → 0⁺` for some
`K` and `b`; `c` is the constant term of an expansion of `f` in negative integer powers of `ε`, its
*partie finie*. -/
def HasHadamardLimit (f : ℝ → E) (c : E) : Prop :=
  ∃ (K : ℕ) (b : ℕ → E), Tendsto (fun ε : ℝ => f ε + ∑ k ∈ Finset.range K, (ε ^ (k + 1))⁻¹ • b k)
    (𝓝[>] 0) (𝓝 c)

namespace HasHadamardLimit

variable {f g : ℝ → E} {c c' : E}

theorem of_tendsto (h : Tendsto f (𝓝[>] 0) (𝓝 c)) : HasHadamardLimit f c :=
  ⟨0, fun _ => 0, by simpa using h⟩

theorem congr' (hf : HasHadamardLimit f c) (hfg : f =ᶠ[𝓝[>] 0] g) : HasHadamardLimit g c := by
  obtain ⟨K, b, h⟩ := hf
  refine ⟨K, b, h.congr' ?_⟩
  filter_upwards [hfg] with ε hε
  rw [hε]

theorem neg (hf : HasHadamardLimit f c) : HasHadamardLimit (fun ε => -f ε) (-c) := by
  obtain ⟨K, b, h⟩ := hf
  refine ⟨K, fun k => -b k, h.neg.congr fun ε => ?_⟩
  simp only [smul_neg, Finset.sum_neg_distrib, neg_add]

theorem add (hf : HasHadamardLimit f c) (hg : HasHadamardLimit g c') :
    HasHadamardLimit (fun ε => f ε + g ε) (c + c') := by
  obtain ⟨K₁, b₁, h₁⟩ := hf
  obtain ⟨K₂, b₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, fun k => (if k < K₁ then b₁ k else 0) + (if k < K₂ then b₂ k else 0),
    (h₁.add h₂).congr fun ε => ?_⟩
  simp only [smul_add, Finset.sum_add_distrib,
    sum_range_inv_pow_smul_pad (Nat.le_add_right K₁ K₂) b₁,
    sum_range_inv_pow_smul_pad (Nat.le_add_left K₂ K₁) b₂]
  abel

/-- **The Hadamard limit is unique.** -/
theorem unique (hf : HasHadamardLimit f c) (hf' : HasHadamardLimit f c') : c = c' := by
  obtain ⟨K₁, b₁, h₁⟩ := hf
  obtain ⟨K₂, b₂, h₂⟩ := hf'
  have h := eq_zero_of_tendsto_sum_inv_pow_smul (K₁ + K₂)
    (fun k => (if k < K₁ then b₁ k else 0) - (if k < K₂ then b₂ k else 0)) (c := c - c')
    ((h₁.sub h₂).congr fun ε => by
      simp only [smul_sub, Finset.sum_sub_distrib,
        sum_range_inv_pow_smul_pad (Nat.le_add_right K₁ K₂) b₁,
        sum_range_inv_pow_smul_pad (Nat.le_add_left K₂ K₁) b₂]
      abel)
  exact sub_eq_zero.1 h

end HasHadamardLimit

/-- **`∫_ε^∞ x^μ Φ` has the Hadamard limit `⟨Fp x₊^μ, Φ⟩`** for `μ > −1` (`n = 0`) and at the integer
exponent `μ = −n − 1` when `Φ^{(n)}(0) = 0`: the counterterms `ε^{μ+j+1}`, `j < n`, are the powers
`ε^{−(n−j)}`. -/
theorem hasHadamardLimit_integral_Ioi [CompleteSpace E] {Φ : ℝ → E} (hΦ : ContDiff ℝ ∞ Φ) {n : ℕ}
    {μ : ℝ} (hinf : IntegrableOn (fun x => x ^ μ • Φ x) (Ioi 1))
    (h : (n = 0 ∧ -1 < μ) ∨ (μ = -(n : ℝ) - 1 ∧ iteratedDeriv n Φ 0 = 0)) :
    HasHadamardLimit (fun ε => ∫ x in Ioi ε, x ^ μ • Φ x) (finitePartE n μ Φ) := by
  rcases h with ⟨rfl, hμ⟩ | ⟨hμ, h0⟩
  · refine HasHadamardLimit.of_tendsto ?_
    simpa using tendsto_finitePartE hΦ hinf (Or.inl (by simpa using hμ)) (Or.inl rfl)
  · have ht := tendsto_finitePartE hΦ hinf (Or.inr ⟨by linarith, h0⟩)
      (Or.inr (by linarith))
    refine ⟨n, fun k => (1 / (-((k : ℝ) + 1)) / ((n - 1 - k).factorial : ℝ)) •
      iteratedDeriv (n - 1 - k) Φ 0, ht.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn := Finset.mem_range.1 hj
    obtain ⟨i, rfl⟩ : ∃ i, n = j + 1 + i := ⟨n - j - 1, by omega⟩
    rw [show j + 1 + i - 1 - j = i by omega, smul_smul]
    congr 1
    have he : μ + i + 1 = -((j + 1 : ℕ) : ℝ) := by rw [hμ]; push_cast; ring
    rw [he, Real.rpow_neg (le_of_lt hε), Real.rpow_natCast]
    push_cast
    field_simp

/-- **`ε^μ Ψ(ε)` has the Hadamard limit `0`** for `μ > 0`, and for `μ = −N` when `Ψ^{(N)}(0) = 0`: its
Taylor expansion has only negative powers of `ε` and a vanishing remainder. -/
theorem hasHadamardLimit_rpow_smul {Ψ : ℝ → E} (hΨ : ContDiff ℝ ∞ Ψ) {N : ℕ} {μ : ℝ}
    (h : 0 < μ ∨ (μ = -(N : ℝ) ∧ iteratedDeriv N Ψ 0 = 0)) :
    HasHadamardLimit (fun ε => ε ^ μ • Ψ ε) 0 := by
  rcases h with hμ | ⟨hμ, h0⟩
  · refine HasHadamardLimit.of_tendsto ?_
    have hc : ContinuousAt (fun ε : ℝ => ε ^ μ • Ψ ε) 0 :=
      (Real.continuousAt_rpow_const 0 μ (Or.inr hμ.le)).smul hΨ.continuous.continuousAt
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow hμ.ne', zero_smul] at this
  · refine ⟨N, fun k => -((1 / ((N - 1 - k).factorial : ℝ)) • iteratedDeriv (N - 1 - k) Ψ 0), ?_⟩
    obtain ⟨C, hC⟩ := exists_norm_sub_taylorAtZeroE_le hΨ (N + 1)
    rw [taylorAtZeroE_succ_of_eq_zero h0] at hC
    -- the expression is `ε^{−N} (Ψ(ε) − ∑_{j<N} Ψ^{(j)}(0) εʲ/j!)`, of norm at most `C ε`
    have heq : ∀ ε : ℝ, 0 < ε → ε ^ μ • Ψ ε + ∑ k ∈ Finset.range N, (ε ^ (k + 1))⁻¹ •
        -((1 / ((N - 1 - k).factorial : ℝ)) • iteratedDeriv (N - 1 - k) Ψ 0) =
          ε ^ μ • (Ψ ε - taylorAtZeroE Ψ N ε) := by
      intro ε hε
      rw [smul_sub, sub_eq_add_neg, taylorAtZeroE, Finset.smul_sum, ← Finset.sum_neg_distrib]
      congr 1
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN := Finset.mem_range.1 hj
      obtain ⟨i, rfl⟩ : ∃ i, N = j + 1 + i := ⟨N - j - 1, by omega⟩
      rw [show j + 1 + i - 1 - j = i by omega, show j + 1 + i - 1 - i = j by omega, smul_neg,
        smul_smul, smul_smul]
      congr 2
      rw [hμ, Real.rpow_neg (le_of_lt hε), Real.rpow_natCast]
      have hε0 : ε ≠ 0 := ne_of_gt hε
      field_simp
      ring
    have hbound : ∀ ε ∈ Ioc (0 : ℝ) 1, ‖ε ^ μ • (Ψ ε - taylorAtZeroE Ψ N ε)‖ ≤ C * ε := by
      intro ε hε
      have hε0 := hε.1
      rw [norm_smul, Real.norm_of_nonneg (rpow_pos_of_pos hε0 μ).le]
      calc ε ^ μ * ‖Ψ ε - taylorAtZeroE Ψ N ε‖ ≤ ε ^ μ * (C * ε ^ (N + 1)) :=
            mul_le_mul_of_nonneg_left (hC ε (Ioc_subset_Icc_self hε)) (rpow_pos_of_pos hε0 μ).le
        _ = C * ε := by
            rw [hμ, Real.rpow_neg hε0.le, Real.rpow_natCast, pow_succ]
            field_simp
    have hlim : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_const_mul C).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine (squeeze_zero_norm' (f := fun ε : ℝ => ε ^ μ • (Ψ ε - taylorAtZeroE Ψ N ε))
      ?_ hlim).congr' ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      exact hbound ε hε
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (heq ε hε).symm

/-! ## Parity -/

/-- **Parity kills Taylor coefficients**: if `Φ(−r) = (−1)^p Φ(r)`, then `Φ^{(N)}(0) = 0` for `N + p`
odd. -/
theorem iteratedDeriv_eq_zero_of_neg {Φ : ℝ → E} {p N : ℕ}
    (hΦ : ∀ r, Φ (-r) = (-1 : ℝ) ^ p • Φ r) (hN : Odd (N + p)) : iteratedDeriv N Φ 0 = 0 := by
  have h1 := iteratedDeriv_comp_neg N Φ 0
  have h2 : (fun x => Φ (-x)) = ((-1 : ℝ) ^ p) • Φ := funext fun x => by simp [hΦ]
  rw [h2, iteratedDeriv_const_smul_field, neg_zero] at h1
  have hs : ((-1 : ℝ) ^ p) = -((-1 : ℝ) ^ N) := by
    have e : (-1 : ℝ) ^ N * (-1) ^ p = -1 := by rw [← pow_add]; exact hN.neg_one_pow
    have hsq : (-1 : ℝ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-((-1 : ℝ) ^ p)) * hsq + (-1 : ℝ) ^ N * e
  rw [hs, neg_smul] at h1
  have h3 : (2 : ℝ) • ((-1 : ℝ) ^ N • iteratedDeriv N Φ 0) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left two_ne_zero)).resolve_left
    (pow_ne_zero _ (by norm_num))

end ClassicalAnalysis

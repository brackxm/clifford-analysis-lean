/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DeltaSignumCalculus
public import CliffordAnalysis.Distribution.FundamentalSolutionComponents
public import CliffordAnalysis.Distribution.TemperedRadialFamilies

/-!
# The fundamental solutions of the natural powers of the Dirac operator

[Bra24c, §§21–22, 24, (38), (39)]. With `T_λ`, `U_λ` of `Distribution/RadialFamilies.lean`:

* `fundEvenD m l` — `E_{2l+2} = T_{−m+2l+2}/(2ˡl!(m − 2)(m − 4)⋯(m − 2l − 2)a_m)`, and
  `diracD_iterate_fundEvenD`: **`∂^{2l+2}E_{2l+2} = δ`** whenever `(m − 2)⋯(m − 2l − 2) ≠ 0`, i.e. for
  odd `m` and every `l`, for even `m` as long as `2l + 2 < m`;
* `fundOddD m l` — `E_{2l+1} = −U_{−m+2l+1}/(2ˡl!(m − 2)⋯(m − 2l)a_m)`, and `diracD_iterate_fundOddD`:
  **`∂^{2l+1}E_{2l+1} = δ`** under the same condition;
* `fundEvenCoeff_inv_eq_gamma`, `fundOddCoeff_inv_eq_gamma` — the constants as
  `Γ(m/2 − l − 1)/(2^{2l+2}l!π^{m/2})` and `Γ(m/2 − l)/(2^{2l+1}l!π^{m/2})`;
* `sDirac_iterate_omegaD` — `Dⁿ(ωT) = ω∂ⁿT`, so that `Dⁿ(ωEₙ) = ωδ`;
* `dirac_pow_two_mul_eq`, `dirac_pow_two_mul_add_one_eq`, `dirac_pow_neg_two_mul_sub_two_eq`,
  `dirac_pow_neg_two_mul_sub_one_eq` — [Bra24c, §24]: (50) at the integers, `∂^{2l}δ`, `∂^{2l+1}δ`,
  `E_{2l+2}` and `E_{2l+1}` through `T*_λ`, `U*_λ`; `not_forall_printed_dirac_neg_odd`, the printed
  exponent of `π` at `μ = −2l − 1` refuted.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- `∂^{2n} = (−Δ)ⁿ`. -/
theorem diracD_iterate_two_mul (n : ℕ) (T : CliffordDist m) :
    diracD^[2 * n] T = ((-1 : ℂ) ^ n) • lapD^[n] T := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, Function.iterate_add_apply, ih,
      show diracD^[2] T = diracD (diracD T) from rfl, diracD_diracD, iterate_map_neg,
      ← Function.iterate_succ_apply, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- `Δʲ T_{−m+2j+2} = ∏_{i<j} (2i + 4 − m)(2i + 2) T_{−m+2}`. -/
theorem lapD_iterate_distT (j : ℕ) :
    lapD^[j] (distT m (2 * ((j : ℂ) + 1) - m)) =
      (∏ i ∈ Finset.range j, ((2 * ((i : ℂ) + 2) - m) * (2 * ((i : ℂ) + 1)))) •
        distT m (2 - m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : ∀ l : ℕ, 2 * (((j + 1 : ℕ) : ℂ) + 1) - m ≠ -(m : ℂ) - 2 * l + 2 := fun l h => by
      have := congrArg Complex.re h; push_cast at this; simp at this
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    rw [Function.iterate_succ_apply, lapD_distT hs, linearMap_iterate_smul,
      show 2 * (((j + 1 : ℕ) : ℂ) + 1) - m - 2 = 2 * ((j : ℂ) + 1) - m by push_cast; ring, ih,
      smul_smul, Finset.prod_range_succ]
    congr 1; push_cast; ring

variable (m) in
/-- The constant `2ˡl!(m − 2)(m − 4)⋯(m − 2l − 2)a_m` of `E_{2l+2}`. -/
def fundEvenCoeff (l : ℕ) : ℂ :=
  2 ^ l * l.factorial * (∏ i ∈ Finset.range (l + 1), ((m : ℂ) - 2 * (i + 1))) *
    ((sphereArea m : ℝ) : ℂ)

variable (m) in
/-- **`E_{2l+2} = T_{−m+2l+2}/(2ˡl!(m − 2)⋯(m − 2l − 2)a_m)`** [Bra24c, (38)]. -/
def fundEvenD (l : ℕ) : CliffordDist m := (fundEvenCoeff m l)⁻¹ • distT m (2 * ((l : ℂ) + 1) - m)

/-- **`∂^{2l+2}T_{−m+2l+2} = 2ˡl!(m − 2)⋯(m − 2l − 2)a_m δ`**. -/
theorem diracD_iterate_distT (l : ℕ) :
    diracD^[2 * (l + 1)] (distT m (2 * ((l : ℂ) + 1) - m)) = fundEvenCoeff m l • deltaD m := by
  rw [diracD_iterate_two_mul, Function.iterate_succ_apply', lapD_iterate_distT, map_smul,
    lapD_distT_two_sub, smul_smul, smul_smul, fundEvenCoeff]
  congr 1
  have h : ∏ i ∈ Finset.range l, ((2 * ((i : ℂ) + 2) - m) * (2 * ((i : ℂ) + 1))) =
      ((-1) ^ l * ∏ i ∈ Finset.range l, ((m : ℂ) - 2 * ((i + 1 : ℕ) + 1))) *
        (2 ^ l * l.factorial) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.prod_range_succ, ih, Finset.prod_range_succ, Nat.factorial_succ, pow_succ,
        pow_succ]
      push_cast; ring
  rw [h, Finset.prod_range_succ' (fun i : ℕ => (m : ℂ) - 2 * (i + 1))]
  push_cast
  rcases neg_one_pow_eq_or ℂ l with h1 | h1 <;> rw [pow_succ, h1] <;> ring

/-- **`∂^{2l+2}E_{2l+2} = δ`** [Bra24c, (38)], whenever `(m − 2)⋯(m − 2l − 2) ≠ 0`. -/
theorem diracD_iterate_fundEvenD (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range (l + 1), ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    diracD^[2 * (l + 1)] (fundEvenD m l) = deltaD m := by
  rw [fundEvenD, linearMap_iterate_smul, diracD_iterate_distT, smul_smul, inv_mul_cancel₀,
    one_smul]
  rw [fundEvenCoeff]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) ?_) h) ?_
  · exact_mod_cast Nat.factorial_ne_zero l
  · exact_mod_cast (sphereArea_pos hm).ne'

/-- The constants do not vanish for odd `m`. -/
theorem prod_sub_two_mul_ne_zero_of_odd (hm : Odd m) (n : ℕ) :
    ∏ i ∈ Finset.range n, ((m : ℂ) - 2 * (i + 1)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ h => by
    obtain ⟨k, rfl⟩ := hm
    have := congrArg Complex.re h; push_cast at this; simp at this
    have h2 : (2 * (k : ℝ) + 1) = 2 * (i + 1) := by linarith
    have h3 : 2 * k + 1 = 2 * (i + 1) := by exact_mod_cast h2
    omega

/-- The constants do not vanish as long as `2n < m`. -/
theorem prod_sub_two_mul_ne_zero_of_lt {n : ℕ} (hn : 2 * n < m) :
    ∏ i ∈ Finset.range n, ((m : ℂ) - 2 * (i + 1)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i hi h => by
    rw [Finset.mem_range] at hi
    have := congrArg Complex.re h; simp at this
    have h2 : (m : ℝ) = 2 * (i + 1) := by linarith
    have h3 : m = 2 * (i + 1) := by exact_mod_cast h2
    omega

variable (m) in
/-- The constant `2ˡl!(m − 2)⋯(m − 2l)a_m` of `E_{2l+1}`. -/
def fundOddCoeff (l : ℕ) : ℂ :=
  2 ^ l * l.factorial * (∏ i ∈ Finset.range l, ((m : ℂ) - 2 * (i + 1))) * ((sphereArea m : ℝ) : ℂ)

variable (m) in
/-- **`E_{2l+1} = −U_{−m+2l+1}/(2ˡl!(m − 2)⋯(m − 2l)a_m)`** [Bra24c, (39)]. -/
def fundOddD (l : ℕ) : CliffordDist m := -(fundOddCoeff m l)⁻¹ • distU m (2 * (l : ℂ) + 1 - m)

/-- **`∂^{2l+1}U_{−m+2l+1} = −2ˡl!(m − 2)⋯(m − 2l)a_m δ`**. -/
theorem diracD_iterate_distU (l : ℕ) :
    diracD^[2 * l + 1] (distU m (2 * (l : ℂ) + 1 - m)) = -fundOddCoeff m l • deltaD m := by
  rcases l with _ | l
  · simp only [Nat.cast_zero, mul_zero, zero_add, Function.iterate_one, fundOddCoeff, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, Finset.range_zero, Finset.prod_empty, one_mul]
    rw [show (1 : ℂ) - m = 1 - m from rfl, diracD_distU_one_sub]
  · have hs : ∀ j : ℕ, 2 * ((l + 1 : ℕ) : ℂ) + 1 - m ≠ -(m : ℂ) - 2 * j + 1 := fun j h => by
      have := congrArg Complex.re h; push_cast at this; simp at this
      linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [Function.iterate_succ_apply, diracD_distU hs, linearMap_iterate_smul,
      show 2 * ((l + 1 : ℕ) : ℂ) + 1 - m - 1 = 2 * ((l : ℂ) + 1) - m by push_cast; ring,
      diracD_iterate_distT, smul_smul, fundEvenCoeff, fundOddCoeff]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast; ring

/-- **`∂^{2l+1}E_{2l+1} = δ`** [Bra24c, (39)], whenever `(m − 2)⋯(m − 2l) ≠ 0`. -/
theorem diracD_iterate_fundOddD (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range l, ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    diracD^[2 * l + 1] (fundOddD m l) = deltaD m := by
  rw [fundOddD, linearMap_iterate_smul, diracD_iterate_distU, smul_smul, neg_mul_neg,
    inv_mul_cancel₀, one_smul]
  rw [fundOddCoeff]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) ?_) h) ?_
  · exact_mod_cast Nat.factorial_ne_zero l
  · exact_mod_cast (sphereArea_pos hm).ne'

/-- **`Dⁿ(ωT) = ω∂ⁿT`**: in particular `Dⁿ(ωEₙ) = ωδ` [Bra24c, §22]. -/
theorem sDirac_iterate_omegaD (n : ℕ) (T : CliffordDist m) :
    sDirac^[n] (omegaD T) = omegaD (diracD^[n] T) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', omegaD,
      sDirac_vee]; rfl

/-- `Γ(x) = Γ(x − n)(x − 1)(x − 2)⋯(x − n)` when no `x − i` vanishes. -/
theorem gamma_eq_gamma_sub_mul_prod {x : ℝ} {n : ℕ} (h : ∀ i < n, x - (i + 1) ≠ 0) :
    Real.Gamma x = Real.Gamma (x - n) * ∏ i ∈ Finset.range n, (x - (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih fun i hi => h i (by omega), Finset.prod_range_succ,
      show x - (n : ℝ) = x - (n + 1) + 1 by ring, Real.Gamma_add_one (h n (by omega))]
    push_cast; ring

theorem prod_sub_two_mul_eq (n : ℕ) :
    ∏ i ∈ Finset.range n, ((m : ℂ) - 2 * (i + 1)) =
      (((2 : ℝ) ^ n * ∏ i ∈ Finset.range n, ((m : ℝ) / 2 - (i + 1)) : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Finset.prod_range_succ, pow_succ]; push_cast; ring

/-- The real form of `Γ(m/2) = Γ(m/2 − n)(m/2 − 1)⋯(m/2 − n)` from the complex hypothesis. -/
theorem gamma_half_eq {n : ℕ} (h : ∏ i ∈ Finset.range n, ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    Real.Gamma ((m : ℝ) / 2) =
        Real.Gamma ((m : ℝ) / 2 - n) * ∏ i ∈ Finset.range n, ((m : ℝ) / 2 - (i + 1)) ∧
      ∏ i ∈ Finset.range n, ((m : ℝ) / 2 - (i + 1)) ≠ 0 := by
  have hp : ∏ i ∈ Finset.range n, ((m : ℝ) / 2 - (i + 1)) ≠ 0 := by
    intro h0; apply h; rw [prod_sub_two_mul_eq, h0]; simp
  refine ⟨gamma_eq_gamma_sub_mul_prod fun i hi h0 => hp ?_, hp⟩
  exact Finset.prod_eq_zero (Finset.mem_range.2 hi) h0

/-- **[Bra24c, (38)]**: `1/(2ˡl!(m − 2)⋯(m − 2l − 2)a_m) = Γ(m/2 − l − 1)/(2^{2l+2}l!π^{m/2})`. -/
theorem fundEvenCoeff_inv_eq_gamma (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range (l + 1), ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    (fundEvenCoeff m l)⁻¹ = ((Real.Gamma ((m : ℝ) / 2 - (l + 1)) /
      (2 ^ (2 * (l + 1)) * l.factorial * Real.pi ^ ((m : ℝ) / 2)) : ℝ) : ℂ) := by
  obtain ⟨hG, hp⟩ := gamma_half_eq h
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  have hg' : Real.Gamma ((m : ℝ) / 2 - ((l + 1 : ℕ) : ℝ)) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hG; exact hg.ne' hG
  have hπ := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)
  have : (l.factorial : ℝ) ≠ 0 := by positivity
  have key : ((2 : ℝ) ^ l * l.factorial * (2 ^ (l + 1) *
      ∏ i ∈ Finset.range (l + 1), ((m : ℝ) / 2 - (i + 1))) *
        (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)))⁻¹ =
      Real.Gamma ((m : ℝ) / 2 - (l + 1)) /
        (2 ^ (2 * (l + 1)) * l.factorial * Real.pi ^ ((m : ℝ) / 2)) := by
    rw [hG]; push_cast at hg' ⊢
    generalize ∏ i ∈ Finset.range (l + 1), ((m : ℝ) / 2 - (i + 1)) = P at *
    field_simp
    ring
  rw [fundEvenCoeff, prod_sub_two_mul_eq, sphereArea, sphereMeasure_real_univ_eq_two_mul,
    ClassicalAnalysis.sqrt_pi_pow, ← key]
  push_cast; ring

/-- **[Bra24c, (39)]**: `1/(2ˡl!(m − 2)⋯(m − 2l)a_m) = Γ(m/2 − l)/(2^{2l+1}l!π^{m/2})`. -/
theorem fundOddCoeff_inv_eq_gamma (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range l, ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    (fundOddCoeff m l)⁻¹ = ((Real.Gamma ((m : ℝ) / 2 - l) /
      (2 ^ (2 * l + 1) * l.factorial * Real.pi ^ ((m : ℝ) / 2)) : ℝ) : ℂ) := by
  obtain ⟨hG, hp⟩ := gamma_half_eq h
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  have hg' : Real.Gamma ((m : ℝ) / 2 - l) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hG; exact hg.ne' hG
  have hπ := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)
  have : (l.factorial : ℝ) ≠ 0 := by positivity
  have key : ((2 : ℝ) ^ l * l.factorial * (2 ^ l *
      ∏ i ∈ Finset.range l, ((m : ℝ) / 2 - (i + 1))) *
        (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)))⁻¹ =
      Real.Gamma ((m : ℝ) / 2 - l) / (2 ^ (2 * l + 1) * l.factorial * Real.pi ^ ((m : ℝ) / 2)) := by
    rw [hG]
    generalize ∏ i ∈ Finset.range l, ((m : ℝ) / 2 - (i + 1)) = P at *
    field_simp
    ring
  rw [fundOddCoeff, prod_sub_two_mul_eq, sphereArea, sphereMeasure_real_univ_eq_two_mul,
    ClassicalAnalysis.sqrt_pi_pow, ← key]
  push_cast; ring

/-! ## §24: the natural values of (50) -/

theorem cpow_ofReal_eq {x : ℝ} (hx : 0 < x) (z : ℂ) (y : ℝ) (h : z = y) :
    (x : ℂ) ^ z = ((x ^ y : ℝ) : ℂ) := by
  rw [h, Complex.ofReal_cpow hx.le]

theorem two_cpow_ofReal_eq (z : ℂ) (y : ℝ) (h : z = y) : (2 : ℂ) ^ z = (((2 : ℝ) ^ y : ℝ) : ℂ) := by
  rw [h, Complex.ofReal_cpow two_pos.le]; norm_num

theorem complexGamma_eq {z : ℂ} (y : ℝ) (h : z = y) :
    Complex.Gamma z = ((Real.Gamma y : ℝ) : ℂ) := by
  rw [h, Complex.Gamma_ofReal]

/-- **[Bra24c, §24], p. 5322**: at `μ = 2ℓ`, (50) is `2^{2ℓ}Γ((m + 2ℓ)/2)/π^{(m−2ℓ)/2} T*_{−m−2ℓ} =
∂^{2ℓ}δ`. -/
theorem dirac_pow_two_mul_eq (hm : 0 < m) (l : ℕ) :
    ((2 : ℂ) ^ (2 * (l : ℂ)) * Complex.Gamma (((m : ℂ) + 2 * l) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) - 2 * l) / 2))⁻¹) • distTStar m (-(m : ℂ) - 2 * l) =
        diracDeltaPow m (2 * l) := by
  rw [distTStar_exceptional, smul_smul]
  convert one_smul ℂ (diracDeltaPow m (2 * l))
  rw [complexGamma_eq ((m : ℝ) / 2 + l) (by push_cast; ring),
    cpow_ofReal_eq Real.pi_pos _ ((m : ℝ) / 2 - l) (by push_cast; ring),
    two_cpow_ofReal_eq _ (2 * l) (by push_cast; ring), tStarDeltaCoeff]
  norm_cast
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 + l by positivity)
  have hp := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2 - l)
  push_cast
  field_simp

/-- **[Bra24c, §24], p. 5322**: at `μ = 2ℓ + 1`, (50) is
`−2^{2ℓ+1}Γ((m + 2ℓ + 2)/2)/π^{(m−2ℓ)/2} U*_{−m−2ℓ−1} = ∂^{2ℓ+1}δ`. -/
theorem dirac_pow_two_mul_add_one_eq (hm : 0 < m) (l : ℕ) :
    (-((2 : ℂ) ^ (2 * (l : ℂ) + 1) * Complex.Gamma (((m : ℂ) + 2 * l + 2) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) - 2 * l) / 2))⁻¹)) • distUStar m (-(m : ℂ) - 2 * l - 1) =
        diracDeltaPow m (2 * l + 1) := by
  rw [distUStar_exceptional, smul_smul]
  convert one_smul ℂ (diracDeltaPow m (2 * l + 1))
  rw [complexGamma_eq ((m : ℝ) / 2 + l + 1) (by push_cast; ring),
    cpow_ofReal_eq Real.pi_pos _ ((m : ℝ) / 2 - l) (by push_cast; ring),
    two_cpow_ofReal_eq _ (2 * l + 1) (by push_cast; ring), uStarDeltaCoeff]
  norm_cast
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 + l + 1 by positivity)
  have hp := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2 - l)
  push_cast
  field_simp

/-- **[Bra24c, §24], p. 5323**: at `μ = −2ℓ − 2`, (50) is
`2^{−2ℓ−2}Γ((m − 2ℓ − 2)/2)/π^{(m+2ℓ+2)/2} T*_{−m+2ℓ+2} = E_{2ℓ+2}`, whenever
`(m − 2)⋯(m − 2ℓ − 2) ≠ 0`. -/
theorem dirac_pow_neg_two_mul_sub_two_eq (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range (l + 1), ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    ((2 : ℂ) ^ (-(2 * (l : ℂ) + 2)) * Complex.Gamma (((m : ℂ) - 2 * l - 2) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * l + 2) / 2))⁻¹) • distTStar m (2 * ((l : ℂ) + 1) - m) =
        fundEvenD m l := by
  have hs : ∀ j : ℕ, 2 * ((l : ℂ) + 1) - m ≠ -(m : ℂ) - 2 * j := fun j h' => by
    have := congrArg Complex.re h'; simp at this
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [distTStar_of_ne hs, smul_smul, fundEvenD, fundEvenCoeff_inv_eq_gamma hm h,
    show (2 * ((l : ℂ) + 1) - m + m) / 2 = (((l + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
    piCpowGammaInv_ofReal, complexGamma_eq ((m : ℝ) / 2 - (l + 1)) (by push_cast; ring),
    cpow_ofReal_eq Real.pi_pos _ ((m : ℝ) / 2 + (l + 1)) (by push_cast; ring),
    two_cpow_ofReal_eq _ (-(2 * (l + 1))) (by push_cast; ring)]
  congr 1
  norm_cast
  rw [zpow_neg, zpow_natCast, Real.rpow_add Real.pi_pos, Real.rpow_natCast,
    Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hp := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)
  push_cast
  have : (l.factorial : ℝ) ≠ 0 := by positivity
  have := Real.pi_pos
  field_simp

/-- **[Bra24c, §24], p. 5322**, with the exponent of (50): at `μ = −2ℓ − 1`,
`−2^{−2ℓ−1}Γ((m − 2ℓ)/2)/π^{(m+2ℓ+2)/2} U*_{−m+2ℓ+1} = E_{2ℓ+1}`, whenever
`(m − 2)⋯(m − 2ℓ) ≠ 0`. -/
theorem dirac_pow_neg_two_mul_sub_one_eq (hm : 0 < m) {l : ℕ}
    (h : ∏ i ∈ Finset.range l, ((m : ℂ) - 2 * (i + 1)) ≠ 0) :
    (-((2 : ℂ) ^ (-(2 * (l : ℂ) + 1)) * Complex.Gamma (((m : ℂ) - 2 * l) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * l + 2) / 2))⁻¹)) • distUStar m (2 * (l : ℂ) + 1 - m) =
        fundOddD m l := by
  have hs : ∀ j : ℕ, 2 * (l : ℂ) + 1 - m ≠ -(m : ℂ) - 2 * j - 1 := fun j h' => by
    have := congrArg Complex.re h'; simp at this
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [distUStar_of_ne hs, smul_smul, fundOddD, fundOddCoeff_inv_eq_gamma hm h,
    show (2 * (l : ℂ) + 1 - m + m + 1) / 2 = (((l + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
    piCpowGammaInv_ofReal, complexGamma_eq ((m : ℝ) / 2 - l) (by push_cast; ring),
    cpow_ofReal_eq Real.pi_pos _ ((m : ℝ) / 2 + (l + 1)) (by push_cast; ring),
    two_cpow_ofReal_eq _ (-(2 * l + 1)) (by push_cast; ring)]
  congr 1
  norm_cast
  rw [zpow_negSucc, Real.rpow_add Real.pi_pos, Real.rpow_natCast,
    Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hp := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)
  push_cast
  have : (l.factorial : ℝ) ≠ 0 := by positivity
  have := Real.pi_pos
  field_simp

/-- **[Bra24c, Definition 30]**: `−⟨δ, E₁ ⋆ φ⟩ = −∫E₁(−y)φ(y) dy = ∫E₁(y)φ(y) dy`, in each component
`E₁ⱼ(y) = −(1/a_m) yⱼ/|y|^m`, `E₁` being odd. -/
theorem neg_integral_fundamentalSolution_comp_neg (j : Fin m) (φ : EuclideanPoint m → ℝ) :
    -(∫ y, -(1 / sphereArea m) * ((0 - y) j / euclideanNorm (0 - y) ^ m) * φ y) =
      ∫ y, -(1 / sphereArea m) * (y j / euclideanNorm y ^ m) * φ y := by
  rw [← MeasureTheory.integral_neg]
  congr 1; funext y
  rw [zero_sub, euclideanNorm_neg, Pi.neg_apply]; ring

/-- **[Bra24c, §24], p. 5322, as printed**: at `μ = −2ℓ − 1`, (50) would read
`∂^{−2ℓ−1}δ = −2^{−2ℓ−1}Γ((m − 2ℓ)/2)/π^{(m+2ℓ+1)/2} U*_{−m+2ℓ+1} = E_{2ℓ+1}`. It fails at `ℓ = 0`:
there `U*_{−m+1} = πU_{−m+1}`, the left side is `π^{1/2}` times `E₁ = −(1/a_m)U_{−m+1}`; the exponent
of (50) is `(m − μ + 1)/2 = (m + 2ℓ + 2)/2`. -/
theorem not_forall_printed_dirac_neg_odd (hm : 0 < m) :
    ¬ ∀ l : ℕ, (-((2 : ℂ) ^ (-(2 * (l : ℂ) + 1)) * Complex.Gamma (((m : ℂ) - 2 * l) / 2) *
      ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * l + 1) / 2))⁻¹)) • distUStar m (2 * (l : ℂ) + 1 - m) =
        fundOddD m l := by
  intro h
  have h0 := h 0
  simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero, add_zero] at h0
  rw [(distUStar_one_sub_eq_pi_smul_distU (m := m) 0).1, fundOddD, smul_smul,
    show (2 * ((0 : ℕ) : ℂ) + 1 - m) = 1 - m by simp] at h0
  have hU : distU m (1 - m) ≠ 0 := fun h' => by
    have := diracD_distU_one_sub (m := m)
    rw [h', map_zero, eq_comm, smul_eq_zero] at this
    rcases this with h'' | h''
    · exact (sphereArea_pos hm).ne' (by exact_mod_cast neg_eq_zero.1 h'')
    · exact deltaD_ne_zero h''
  have hc := smul_left_injective ℂ hU h0
  simp only [fundOddCoeff, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    Finset.range_zero, Finset.prod_empty, one_mul] at hc
  rw [sphereArea, sphereMeasure_real_univ_eq_two_mul, ClassicalAnalysis.sqrt_pi_pow] at hc
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  have hπ := Real.pi_pos
  -- move everything to real numbers
  have e1 : Complex.Gamma ((m : ℂ) / 2) = ((Real.Gamma ((m : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have e2 : (Real.pi : ℂ) ^ (((m : ℂ) + 1) / 2) = ((Real.pi ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hπ.le]; push_cast; rfl
  have e3 : (2 : ℂ) ^ (-(1 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.cpow_neg_one]; push_cast; ring
  rw [e1, e2, e3] at hc
  have hr : -((1 / 2 : ℝ) * Real.Gamma ((m : ℝ) / 2) * (Real.pi ^ (((m : ℝ) + 1) / 2))⁻¹) *
      Real.pi = -(2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))⁻¹ := by
    exact_mod_cast hc
  have hp2 := Real.rpow_pos_of_pos hπ ((m : ℝ) / 2)
  have hs := Real.rpow_pos_of_pos hπ (1 / 2 : ℝ)
  have hP : Real.pi ^ (((m : ℝ) + 1) / 2) = Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hπ]; ring_nf
  have hss : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) = Real.pi := by
    rw [← Real.rpow_add hπ]; norm_num
  rw [hP] at hr
  field_simp at hr
  have h1 : Real.pi ^ (1 / 2 : ℝ) = 1 := by nlinarith
  have := Real.pi_gt_three
  nlinarith

/-! ## Definitions 33–34: `∂^{−n} = Eₙ ∗` is no right inverse of `∂ⁿ` on all of `𝓢′` -/

/-- `∂ⱼ1 = 0`. -/
theorem coordDerivD_oneD (hm : 0 < m) (j : Fin m) : coordDerivD j (oneD m) = 0 := by
  have hs : ∀ l : ℕ, (0 : ℂ) ≠ -(m : ℂ) - 2 * l := fun l h => by
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith [(l.cast_nonneg : (0 : ℝ) ≤ l)]
  rw [← distT_zero_eq_oneD hm, coordDerivD_distT hs, zero_smul]

theorem oneD_ne_zero : oneD m ≠ 0 := fun h =>
  deltaD_ne_zero (by
    rw [← fourierD_oneD, h, ← zero_smul ℂ (0 : CliffordDist m),
      fourierD_smul (by rw [← map_zero restrictT]; exact isTemperedD_restrictT 0), zero_smul, zero_smul])

/-- **[Bra24c, Definition 33, p. 5318], as printed: "Definition 33 applies to all tempered
distributions"**, read as the existence of an operator `∂⁻¹` on the tempered distributions that
commutes with the partial derivatives, as every convolution operator `E₁ ∗ ·` does, and is a right
inverse of `∂`. It fails at `T = 1`: `∂ⱼ(∂⁻¹1) = ∂⁻¹(∂ⱼ1) = 0` for all `j`, so `∂(∂⁻¹1) = 0 ≠ 1`. -/
theorem not_exists_commuting_right_inverse_diracD (hm : 0 < m) :
    ¬ ∃ A : CliffordDist m →ₗ[ℂ] CliffordDist m,
      (∀ j T, coordDerivD j (A T) = A (coordDerivD j T)) ∧
        ∀ T, IsTemperedD T → diracD (A T) = T := by
  rintro ⟨A, hA, h⟩
  apply oneD_ne_zero (m := m)
  rw [← h _ isTemperedD_oneD, diracD_apply]
  simp [hA, coordDerivD_oneD hm]

/-- **[Bra24c, Definition 34], the diagram**: `∂ⁿW = T` gives `Dⁿ(ωW) = ωT`, so `ωEₙ ∗ T` is
`D^{−n}(ωT)` when `Eₙ ∗ T` is `∂^{−n}T`. -/
theorem sDirac_iterate_omegaD_of_diracD_iterate {n : ℕ} {W T : CliffordDist m}
    (h : diracD^[n] W = T) : sDirac^[n] (omegaD W) = omegaD T := by
  rw [sDirac_iterate_omegaD, h]

/-! ## Definition 33: `∂⁻¹φ = E₁ ⋆ φ` is not a test function in general -/

/-- The component `(E₁ ⋆ φ)ⱼ(x) = ∫ E₁ⱼ(x − y)φ(y) dy`, `E₁ⱼ(y) = −(1/a_m)yⱼ/|y|^m`, of the
convolution of `E₁` with a real function. -/
def fundamentalConvComp (φ : EuclideanPoint m → ℝ) (j : Fin m) (x : EuclideanPoint m) : ℝ :=
  ∫ y, -(1 / sphereArea m) * ((x - y) j / euclideanNorm (x - y) ^ m) * φ y

/-- `⟨x, x − y⟩ > 0` for `|y| < |x|`. -/
theorem sum_mul_sub_pos {x y : EuclideanPoint m} (h : euclideanNorm y < euclideanNorm x) :
    0 < ∑ j, x j * (x - y) j := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have hx2 : ∑ j, x j * x j = euclideanNorm x * euclideanNorm x := by
    rw [← sq, sq_euclideanNorm, euclideanNormSq]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e : ∑ j, x j * (x - y) j = ∑ j, x j * x j - ∑ j, x j * y j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
  rw [e, hx2]
  have hy0 := euclideanNorm_nonneg y
  have : ∑ j, x j * y j ≤ euclideanNorm x * euclideanNorm y := hcs
  nlinarith

/-- **The far field of `E₁ ⋆ φ`**: for `φ ≥ 0` continuous, vanishing outside `|y| < R` and positive
somewhere, `⟨x, (E₁ ⋆ φ)(x)⟩ < 0` for every `|x| > 2R`. -/
theorem sum_mul_fundamentalConvComp_neg (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφc : Continuous φ) (hφ0 : ∀ y, 0 ≤ φ y) {R : ℝ}
    (hR : ∀ y, R ≤ euclideanNorm y → φ y = 0) (hpos : ∃ y, 0 < φ y) {x : EuclideanPoint m}
    (hx : 2 * R < euclideanNorm x) :
    ∑ j, x j * fundamentalConvComp φ j x < 0 := by
  have ha := sphereArea_pos hm
  obtain ⟨y₀, hy₀⟩ := hpos
  have hR0 : 0 < R := by
    by_contra h
    exact hy₀.ne' (hR y₀ (le_trans (not_lt.1 h) (euclideanNorm_nonneg y₀)))
  have hxR : R < euclideanNorm x := by linarith
  -- `φ` vanishes near `x`
  have hnear : ∀ᶠ y in nhds x, φ y = 0 :=
    Filter.eventually_of_mem ((continuous_euclideanNorm.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show x ∈ euclideanNorm ⁻¹' Set.Ioi R from hxR)) fun y hy => hR y (le_of_lt hy)
  set h : Fin m → EuclideanPoint m → ℝ := fun j y =>
    -(1 / sphereArea m) * ((x - y) j / euclideanNorm (x - y) ^ m) * φ y with hh
  have hcont : ∀ j, Continuous (h j) := fun j => continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y = x
    · subst hy
      refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
      filter_upwards [hnear] with z hz
      simp [hh, hz]
    · have hne : euclideanNorm (x - y) ^ m ≠ 0 :=
        pow_ne_zero _ (euclideanNorm_ne_zero (sub_ne_zero.2 (Ne.symm hy)))
      refine ((continuousAt_const.mul (((continuous_apply j).comp
        (continuous_const.sub continuous_id)).continuousAt.div
        (((continuous_euclideanNorm.comp (continuous_const.sub continuous_id)).pow m).continuousAt)
          hne)).mul hφc.continuousAt)
  have hsupp : ∀ j, HasCompactSupport (h j) := fun j =>
    HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanPoint m) R) fun y hy => by
      have : R ≤ euclideanNorm y := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        exact (hy.le.trans (norm_le_euclideanNorm y))
      simp [hh, hR y this]
  have hint : ∀ j, MeasureTheory.Integrable (h j) := fun j =>
    (hcont j).integrable_of_hasCompactSupport (hsupp j)
  set G : EuclideanPoint m → ℝ := fun y => ∑ j, x j * h j y with hG
  have hsum : ∑ j, x j * fundamentalConvComp φ j x = ∫ y, G y := by
    rw [hG, MeasureTheory.integral_finsetSum _ fun j _ => (hint j).const_mul (x j)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [MeasureTheory.integral_const_mul]; rfl
  have hGeq : ∀ y, G y = -(1 / sphereArea m) * ((∑ j, x j * (x - y) j) /
      euclideanNorm (x - y) ^ m) * φ y := fun y => by
    simp only [hG, hh, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- `G ≤ 0`, and `G < 0` where `φ > 0`
  have hneg : ∀ y, 0 < φ y → G y < 0 := fun y hy => by
    have hyR : euclideanNorm y < R := by
      by_contra h'; exact hy.ne' (hR y (not_lt.1 h'))
    have hyx : y ≠ x := fun e => by rw [e] at hyR; linarith
    have hd : 0 < euclideanNorm (x - y) ^ m :=
      pow_pos (euclideanNorm_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hyx))) m
    have hs := sum_mul_sub_pos (x := x) (y := y) (by linarith)
    rw [hGeq]
    have : 0 < (∑ j, x j * (x - y) j) / euclideanNorm (x - y) ^ m * φ y :=
      mul_pos (div_pos hs hd) hy
    have h1 : 0 < 1 / sphereArea m := by positivity
    nlinarith
  have hle : ∀ y, G y ≤ 0 := fun y => by
    rcases (hφ0 y).lt_or_eq with hy | hy
    · exact (hneg y hy).le
    · rw [hGeq, ← hy, mul_zero]
  have hGint : MeasureTheory.Integrable G :=
    MeasureTheory.integrable_finsetSum _ fun j _ => (hint j).const_mul (x j)
  have hpos' : 0 < ∫ y, -G y := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => neg_nonneg.2 (hle y))
      hGint.neg]
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (s := {y | 0 < φ y}) fun y hy =>
      (neg_ne_zero.2 (hneg y hy).ne))
    exact (isOpen_lt continuous_const hφc).measure_pos _ ⟨y₀, hy₀⟩
  rw [hsum]
  rw [MeasureTheory.integral_neg] at hpos'
  linarith

/-- **[Bra24c, Definition 33, p. 5318]: `∂⁻¹φ = E₁ ⋆ φ ∉ 𝒟(ℝᵐ)` in general**: for the test function
`φ(y) = ψ(1 − |y|²)`, `ψ` the smooth transition, `E₁ ⋆ φ` is not compactly supported. -/
theorem exists_not_hasCompactSupport_fundamentalConvComp (hm : 0 < m) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ¬ HasCompactSupport (fun x => fun j => fundamentalConvComp φ j x) := by
  set φ : EuclideanPoint m → ℝ := fun y => Real.smoothTransition (1 - euclideanNormSq y) with hφ
  have hφR : ∀ y, 1 ≤ euclideanNorm y → φ y = 0 := fun y hy => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 1 ≤ euclideanNorm y ^ 2 := by nlinarith
    rw [sq_euclideanNorm] at this; linarith
  refine ⟨φ, (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub contDiff_euclideanNormSq), ?_, fun hc => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanPoint m) 1) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact hφR y (hy.le.trans (norm_le_euclideanNorm y))
  · obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanPoint m)).1
      hc.isCompact.isBounded
    set i : Fin m := ⟨0, hm⟩
    set t : ℝ := max r 2 + 1
    set x : EuclideanPoint m := t • Pi.single i 1
    have ht : 0 < t := by positivity
    have hnx : euclideanNorm x = t := by
      rw [euclideanNorm_smul, abs_of_pos ht, euclideanNorm, euclideanNormSq,
        Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have hxK : x ∉ tsupport (fun x => fun j => fundamentalConvComp φ j x) := fun hx => by
      have := hr hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      have h1 : ‖x‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, Pi.norm_single, norm_one, mul_one]
      have : t ≤ r := h1 ▸ this
      have : r < t := by
        have := le_max_left r 2
        simp only [t]; linarith
      linarith
    have h0 := image_eq_zero_of_notMem_tsupport hxK
    have hneg := sum_mul_fundamentalConvComp_neg hm (φ := φ)
      ((Real.smoothTransition.contDiff (n := 0)).continuous.comp
        (continuous_const.sub continuous_euclideanNormSq))
      (fun y => Real.smoothTransition.nonneg _) hφR
      ⟨0, by simp [φ, euclideanNormSq, Real.smoothTransition.one_of_one_le]⟩
      (x := x) (by
        rw [hnx]
        have := le_max_right r 2
        simp only [t]; linarith)
    have : ∀ j, fundamentalConvComp φ j x = 0 := fun j => congrFun h0 j
    simp [this] at hneg

/-- **[Bra24c, p. 5318], as printed: "for each test function `φ`, `∂⁻¹φ = E₁ ⋆ φ ∉ 𝒟(ℝᵐ)`"** fails:
for `φ = 0`, `E₁ ⋆ φ = 0` is a test function. -/
theorem not_forall_not_hasCompactSupport_fundamentalConvComp :
    ¬ ∀ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ¬ HasCompactSupport (fun x => fun j => fundamentalConvComp φ j x) := fun h => by
  refine h 0 contDiff_const HasCompactSupport.zero ?_
  have : (fun x => fun j => fundamentalConvComp (0 : EuclideanPoint m → ℝ) j x) = 0 := by
    funext x j; simp [fundamentalConvComp]
  rw [this]; exact HasCompactSupport.zero

end CliffordAnalysis

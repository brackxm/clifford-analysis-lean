/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.DiracPowerFundamental

/-!
# The fundamental solutions with a logarithm, even dimension

[BDKDE04, §6.2]: in even dimension `m`, the fundamental solutions of `∂^{m+2k} = (−Δ)^{m/2+k}` carry
`ln r`.  They come from differentiating `(−Δ)ⁿ T*_s = (4π)ⁿ ∏_{j<n}(j − s/2) T*_{s−2n}` in `s` at
`s = 2k`, where the product vanishes: `d/ds ⟨T*_s, ψ⟩ = N′(s)∫|x|^sψ + N(s)∫|x|^s ln|x| ψ`.

* `hasDerivAt_tStar_apply` — the derivative of `s ↦ ⟨T*_s, ψ⟩` on `Re s > −m`;
* `integral_log_mul_negLaplacian_iterate` — `∫ |x|^{2k} ln|x| (−Δ)^{m/2+k}φ =
  −(4π)^{m/2+k}(−1)ᵏ k! π^{m/2}/(2N(2k)) φ(0)`;
* `fundamental_even_dim_log` — **`E_{m+2k} = (p ln r + q) T*_{2k}`**, `p = (−1/(4π))ᵏ p₀/k!`,
  `p₀ = −1/(2^{m−1}π^m)`, any `q`: `⟨E_{m+2k}, (−Δ)^{m/2+k}φ⟩ = φ(0)`; at `k = 0`, `E_m = p₀N(0) ln r =
  −1/(2^{m−1}π^{m/2}Γ(m/2)) ln r`;
* `fundamental_even_dim_log_odd`, `fundamental_even_dim_log_odd_bivector` — **`E_{m+2k+1} =
  (p ln r + q) U*_{2k+1}`**, `p = 2(−1/(4π))^{k+1}p₀/k!`, any `q`: the scalar and bivector parts of
  `∂E`, from the derivative of `⟨U*_s, ∂ψ⟩ = −2π⟨T*_{s−1}, ψ⟩` and of `∂_uU*_{s,v} = ∂_vU*_{s,u}`;
* `neg_integral_log_mul_lineDerivOp` — `∂ ln r = (2/a_m) U*_{−1}`;
* `pEven_qEven_succ`, `pOdd_qOdd` — the recurrences (6.19), (6.20) for the closed forms (6.18).

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- **The derivative of `s ↦ ⟨T*_s, ψ⟩`** on `Re s > −d`: `N′(s)∫|x|^sψ + N(s)∫|x|^s ln|x| ψ`. -/
theorem hasDerivAt_tStar_apply (ψ : 𝓢(V, ℂ)) {s0 : ℂ} (hs0 : -(finrank ℝ V : ℝ) < s0.re) :
    ∃ c : ℂ, HasDerivAt (fun s => tStar V s ψ)
      (c * (∫ x, (‖x‖ : ℂ) ^ s0 * ψ x) +
        radialNormalizer V s0 * ∫ x, (‖x‖ : ℂ) ^ s0 * Complex.log ‖x‖ * ψ x) s0 := by
  have hI := hasDerivAt_integral_cpow_mul Module.finrank_pos ψ.continuous.aestronglyMeasurable
    (fun σ hσ => integrable_norm_rpow_mul_schwartz ψ hσ) hs0
  have hN := ((differentiable_radialNormalizer (V := V)) s0).hasDerivAt
  have hU : IsOpen {s : ℂ | -(finrank ℝ V : ℝ) < s.re} := isOpen_lt continuous_const
    Complex.continuous_re
  have hE : (fun s => tStar V s ψ) =ᶠ[𝓝 s0]
      (radialNormalizer V * fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ s * ψ x) := by
    filter_upwards [hU.mem_nhds hs0] with s hs
    rw [tStar_apply_of_lt hs, radialPowerFunctional_apply hs]; rfl
  exact ⟨_, (hN.mul hI).congr_of_eventuallyEq hE⟩

/-- **[BDKDE04, §6.2], the logarithmic integral**: with `n = k + 1 + r`,
`N(2k)∫|x|^{2k} ln|x| (−Δ)ⁿφ = −(4π)ⁿ/2 (−1)ᵏ k! r! ⟨T*_{−2r−2}, φ⟩`. -/
theorem integral_log_mul_negLaplacian_iterate (k r : ℕ) (φ : 𝓢(V, ℂ)) :
    radialNormalizer V (2 * k) * ∫ x, (‖x‖ : ℂ) ^ (2 * k : ℂ) * Complex.log ‖x‖ *
        ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + r] φ) x =
      -(4 * π) ^ (k + 1 + r) / 2 * ((-1) ^ k * k.factorial * r.factorial) *
        tStar V (-2 * r - 2) φ := by
  set n := k + 1 + r
  set ψ := (fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[n] φ
  have hd := finrank_pos_real (V := V)
  have hk : -(finrank ℝ V : ℝ) < (2 * (k : ℂ)).re := by
    simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨c, hA⟩ := hasDerivAt_tStar_apply (V := V) ψ hk
  set R1 : ℂ → ℂ := fun s => ∏ j ∈ Finset.range k, ((j : ℂ) - s / 2)
  set R2 : ℂ → ℂ := fun s => ∏ i ∈ Finset.range r, (((k + 1 + i : ℕ) : ℂ) - s / 2)
  have hP : ∀ s : ℂ, pochC (-s / 2) n = R1 s * ((k : ℂ) - s / 2) * R2 s :=
    fun s => by
      rw [pochC_eq_prod_range, show ∏ j ∈ Finset.range n, (-s / 2 + j) =
        ∏ j ∈ Finset.range n, ((j : ℂ) - s / 2) from Finset.prod_congr rfl fun j _ => by ring]
      simp only [n, R1, R2]
      rw [Finset.prod_range_add, Finset.prod_range_succ]
  have hAB : ∀ s : ℂ, tStar V s ψ = (4 * π) ^ n * (R1 s * ((k : ℂ) - s / 2) * R2 s) *
      tStar V (s - 2 * n) φ := fun s => by
    have := congrArg (fun T : 𝓢'(V, ℂ) => T φ) (negLaplacian_iterate_tStar (V := V) n s)
    simp only [negLaplacian_iterate_apply, smul_apply, smul_eq_mul] at this
    rw [this, hP]
  have hR1 : DifferentiableAt ℂ R1 (2 * k) :=
    DifferentiableAt.fun_finsetProd fun j _ => (differentiableAt_const _).sub
      (differentiableAt_id.div_const 2)
  have hR2 : DifferentiableAt ℂ R2 (2 * k) :=
    DifferentiableAt.fun_finsetProd fun j _ => (differentiableAt_const _).sub
      (differentiableAt_id.div_const 2)
  have hL : HasDerivAt (fun s : ℂ => (k : ℂ) - s / 2) (-(1 / 2)) (2 * k) := by
    simpa using ((hasDerivAt_id (2 * (k : ℂ))).div_const 2).const_sub (k : ℂ)
  have hT := (differentiable_tStar (V := V) φ).comp (differentiable_id.sub_const (2 * (n : ℂ)))
  have hB := (((hR1.hasDerivAt.mul hL).mul hR2.hasDerivAt).const_mul ((4 * π : ℂ) ^ n)).mul
    (hT (2 * k)).hasDerivAt
  have hA' : HasDerivAt (fun s => tStar V s ψ) _ (2 * (k : ℂ)) := hA
  rw [show (fun s => tStar V s ψ) = fun s => (4 * π) ^ n * (R1 s * ((k : ℂ) - s / 2) * R2 s) *
    tStar V (s - 2 * n) φ from funext hAB] at hA'
  have hu := hA'.unique hB
  have h0 : ∫ x, (‖x‖ : ℂ) ^ (2 * k : ℂ) * ψ x = 0 := by
    have h1 := hAB (2 * k)
    rw [tStar_apply_of_lt hk, radialPowerFunctional_apply hk,
      show (k : ℂ) - 2 * k / 2 = 0 by ring, mul_zero, zero_mul, mul_zero, zero_mul] at h1
    have hN0 : radialNormalizer V (2 * k) ≠ 0 := by
      rw [radialNormalizer_two_mul]
      exact mul_ne_zero (mul_ne_zero (pi_cpow_ne_zero _) (pow_ne_zero _ (by exact_mod_cast
        pi_ne_zero))) (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)))
    exact (mul_eq_zero.1 h1).resolve_left hN0
  rw [h0, mul_zero, zero_add] at hu
  rw [hu]
  simp only [Pi.mul_apply, Function.comp_apply, id, show (k : ℂ) - 2 * k / 2 = 0 by ring,
    mul_zero, zero_mul, add_zero, zero_add]
  have e1 : R1 (2 * k) = (-1) ^ k * k.factorial := by
    simp only [R1, show 2 * (k : ℂ) / 2 = k by ring]
    rw [show ∏ j ∈ Finset.range k, ((j : ℂ) - k) = pochC (-(k : ℂ)) k by
      rw [pochC_eq_prod_range]; exact Finset.prod_congr rfl fun j _ => by ring]
    exact pochC_neg_natCast_self k
  have e2 : R2 (2 * k) = r.factorial := by
    simp only [R2]
    rw [show ∏ i ∈ Finset.range r, (((k + 1 + i : ℕ) : ℂ) - 2 * k / 2) =
      ∏ i ∈ Finset.range r, ((i + 1 : ℕ) : ℂ) from Finset.prod_congr rfl fun i _ => by
        push_cast; ring, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [e1, e2, show (2 * (k : ℂ)) - 2 * n = -2 * r - 2 by simp only [n]; push_cast; ring]
  ring

/-- `⟨T*_{2k}, (−Δ)^{k+1+r}φ⟩ = 0`: the polynomial `T*_{2k}` is annihilated. -/
theorem tStar_two_mul_negLaplacian_iterate (k r : ℕ) (φ : 𝓢(V, ℂ)) :
    tStar V (2 * k) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + r] φ) = 0 := by
  have := congrArg (fun T : 𝓢'(V, ℂ) => T φ) (negLaplacian_iterate_tStar (V := V) (k + 1 + r)
    (2 * k))
  simp only [negLaplacian_iterate_apply, smul_apply, smul_eq_mul] at this
  rw [this, show -(2 * (k : ℂ)) / 2 = -(k : ℂ) by ring,
    pochC_neg_natCast_eq_zero (by omega), mul_zero, zero_mul]

/-- `p₀ = −1/(2^{m−1}π^m)`, the constant of [BDKDE04, Proposition 6.1] read with `E_m = (p₀ ln r)
T*_0`. -/
def pZero (m : ℕ) : ℂ := -1 / (2 ^ (m - 1) * (π : ℂ) ^ m)

/-- `p_{2k} = (−1/(4π))ᵏ p₀/k!` [BDKDE04, (6.18)]. -/
def pEven (m k : ℕ) : ℂ := (-1 / (4 * π)) ^ k * pZero m / k.factorial

/-- **[BDKDE04, Proposition 6.1], (6.17), even `m = 2(j + 1)`**: `E_{m+2k} = (p_{2k} ln r + q)
T*_{2k}` is a fundamental solution of `∂^{m+2k} = (−Δ)^{m/2+k}` for every `q`:
`⟨E_{m+2k}, (−Δ)^{m/2+k}φ⟩ = φ(0)`, the pairing written out,
`p_{2k} N(2k) ∫|x|^{2k} ln|x| ψ + q⟨T*_{2k}, ψ⟩`. -/
theorem fundamental_even_dim_log {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) (q : ℂ)
    (φ : 𝓢(V, ℂ)) :
    pEven (finrank ℝ V) k * (radialNormalizer V (2 * k) * ∫ x, (‖x‖ : ℂ) ^ (2 * k : ℂ) *
        Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ) x) +
      q * tStar V (2 * k) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ) = φ 0 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [tStar_two_mul_negLaplacian_iterate, mul_zero, add_zero, integral_log_mul_negLaplacian_iterate,
    show (-2 * (j : ℂ) - 2) = -(finrank ℝ V : ℂ) by rw [hm]; push_cast; ring, tStar_neg_finrank_eq,
    smul_apply, TemperedDistribution.delta_apply, smul_eq_mul]
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2) = j.factorial := by
    rw [show (finrank ℝ V : ℂ) / 2 = ((j : ℕ) : ℂ) + 1 by rw [hm]; push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hP : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) = π ^ (j + 1) := by
    rw [show (finrank ℝ V : ℂ) / 2 = ((j + 1 : ℕ) : ℂ) by rw [hm]; push_cast; ring,
      Complex.cpow_natCast]
  rw [hG, hP, pEven, pZero, hm, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp
  rw [show k + 1 + j = k + (j + 1) by ring, pow_add]
  have e : (-(1 / (4 * (π : ℂ)))) ^ k * (4 * π) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow, ← mul_pow, show -(1 / (4 * (π : ℂ))) * (4 * π) * -1 = 1 by field_simp, one_pow]
  have e4 : (4 * (π : ℂ)) ^ (j + 1) * π ^ (j + 1) = 2 ^ (2 * j + 1) * (π ^ 2) ^ (j + 1) * 2 := by
    rw [← mul_pow, show (4 * (π : ℂ)) * π = 2 ^ 2 * π ^ 2 by ring, mul_pow, ← pow_mul,
      show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ]
    ring
  linear_combination ((4 * (π : ℂ)) ^ (j + 1) * π ^ (j + 1) * φ 0) * e + φ 0 * e4

/-- **[BDKDE04, §6.2], even `m = 2(j + 1)`**: `E_m = −1/(2^{m−1}π^{m/2}Γ(m/2)) ln r` is a fundamental
solution of `∂^m = (−Δ)^{m/2}` (printed without `π^{m/2}`, `fundamental_even_dim_m_printed`):
`⟨E_m, (−Δ)^{m/2}φ⟩ = φ(0)`. -/
theorem fundamental_even_dim_m {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) (φ : 𝓢(V, ℂ)) :
    -1 / (2 ^ (finrank ℝ V - 1) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
        Complex.Gamma ((finrank ℝ V : ℂ) / 2)) *
      ∫ x, Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1] φ) x = φ 0 := by
  have h := fundamental_even_dim_log (V := V) hm 0 0 φ
  rw [show 0 + 1 + j = j + 1 by ring] at h
  simp only [Nat.cast_zero, mul_zero, Complex.cpow_zero, one_mul, zero_mul, add_zero] at h
  rw [← h, pEven, pZero, radialNormalizer, zero_add, ← mul_assoc]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hP : (π : ℂ) ^ (finrank ℝ V) = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_natCast]; ring_nf
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  have := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  rw [hP]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  field_simp

/-- **Erratum to [BDKDE04, §6.2], p. 13**, as printed: `E_m = −1/(2^{m−1}Γ(m/2)) ln r` is not a
fundamental solution of `∂^m`, `m = 2(j + 1)`: it gives `π^{m/2}δ` (`fundamental_even_dim_m`). -/
theorem fundamental_even_dim_m_printed {j : ℕ} (hm : finrank ℝ V = 2 * (j + 1)) :
    ¬ ∀ φ : 𝓢(V, ℂ), -1 / (2 ^ (finrank ℝ V - 1) * Complex.Gamma ((finrank ℝ V : ℂ) / 2)) *
      ∫ x, Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1] φ) x = φ 0 := by
  intro h
  have h1 := h (bumpSchwartz V 0)
  have h2 := fundamental_even_dim_m (V := V) hm (bumpSchwartz V 0)
  rw [bumpSchwartz_self] at h1 h2
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  have hp := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  set I := ∫ x, Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1] (bumpSchwartz V 0)) x
  have h3 : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) = 1 := by
    have e : -1 / (2 ^ (finrank ℝ V - 1) * Complex.Gamma ((finrank ℝ V : ℂ) / 2)) * I =
        (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (-1 / (2 ^ (finrank ℝ V - 1) *
          (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma ((finrank ℝ V : ℂ) / 2)) * I) := by
      field_simp
    rw [h1, h2, mul_one] at e
    exact e.symm
  rw [show (finrank ℝ V : ℂ) / 2 = ((j + 1 : ℕ) : ℂ) by rw [hm]; push_cast; ring,
    Complex.cpow_natCast] at h3
  have h4 : (π : ℝ) ^ (j + 1) = 1 := by exact_mod_cast h3
  have h5 : (1 : ℝ) < π ^ (j + 1) := one_lt_pow₀ (by linarith [pi_gt_three]) (by omega)
  linarith

/-- **The plane, `m = 2`**: `θ = ln|x|/(2π)` is the fundamental solution of the Laplacian,
`⟨θ, Δφ⟩ = φ(0)` (`fundamental_even_dim_m` at `j = 0`). -/
theorem integral_log_norm_div_mul_laplacian (hm : finrank ℝ V = 2) (φ : 𝓢(V, ℂ)) :
    ∫ x, Complex.log ‖x‖ / (2 * π) * (Δ φ) x = φ 0 := by
  have h := fundamental_even_dim_m (V := V) (j := 0) (by rw [hm]) φ
  simp only [hm, zero_add, Function.iterate_one] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h2 : ∫ x, Complex.log ‖x‖ * (-Δ φ) x = -∫ x, Complex.log ‖x‖ * (Δ φ) x := by
    rw [← integral_neg]; congr 1; funext x; simp [mul_neg]
  have h3 : ∫ x, Complex.log ‖x‖ / (2 * π) * (Δ φ) x =
      (2 * π : ℂ)⁻¹ * ∫ x, Complex.log ‖x‖ * (Δ φ) x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [h2] at h
  rw [h3]
  norm_num at h
  field_simp at h ⊢
  linear_combination h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **The fundamental solution of the plane is unbounded at the origin**: `ln|x|/(2π)` is not
`O(1)` as `x → 0`, `x ≠ 0`, i.e. not bounded on any punctured neighbourhood of `0` (in any
dimension; in the plane it is the fundamental solution, `integral_log_norm_div_mul_laplacian`). -/
theorem not_isBigO_log_norm_div_one :
    ¬ (fun x : V => Real.log ‖x‖ / (2 * π)) =O[𝓝[≠] 0] fun _ => (1 : ℝ) := by
  have ht : Tendsto (fun x : V => ‖Real.log ‖x‖ / (2 * π)‖) (𝓝[≠] 0) atTop := by
    have h1 : Tendsto (fun x : V => Real.log ‖x‖) (𝓝[≠] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
    exact (tendsto_abs_atBot_atTop.comp (h1.atBot_div_const (by positivity))).congr fun x =>
      (Real.norm_eq_abs _).symm
  rw [Asymptotics.isBigO_one_iff]
  exact not_isBoundedUnder_of_tendsto_atTop ht

/-- The printed `p₀ = −1/(2^{m−1}Γ(m/2))` of [BDKDE04, Proposition 6.1]. -/
def pZeroPrinted (m : ℕ) : ℂ := -1 / (2 ^ (m - 1) * Complex.Gamma ((m : ℂ) / 2))

/-- **Erratum to [BDKDE04, Proposition 6.1], p. 13**, as printed: with `p₀ = −1/(2^{m−1}Γ(m/2))`,
`E_{m+2} = (p₂ ln r + q) T*_2` is not a fundamental solution of `∂^{m+2}`; in dimension `m = 2` it gives
`π²δ` (`fundamental_even_dim_log`, `p₀ = −1/(2^{m−1}π^m)`). -/
theorem fundamental_even_dim_log_printed (hm : finrank ℝ V = 2) (q : ℂ) :
    ¬ ∀ φ : 𝓢(V, ℂ), (-1 / (4 * π)) ^ 1 * pZeroPrinted (finrank ℝ V) / (Nat.factorial 1) *
        (radialNormalizer V (2 * ((1 : ℕ) : ℂ)) * ∫ x, (‖x‖ : ℂ) ^ (2 * ((1 : ℕ) : ℂ)) *
          Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[1 + 1 + 0] φ) x) +
      q * tStar V (2 * ((1 : ℕ) : ℂ)) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[1 + 1 + 0] φ) = φ 0 := by
  intro h
  have h1 := h (bumpSchwartz V 0)
  have h2 := fundamental_even_dim_log (V := V) (j := 0) (by rw [hm]) 1 q (bumpSchwartz V 0)
  rw [tStar_two_mul_negLaplacian_iterate, mul_zero, add_zero, bumpSchwartz_self] at h1 h2
  set X := radialNormalizer V (2 * ((1 : ℕ) : ℂ)) * ∫ x, (‖x‖ : ℂ) ^ (2 * ((1 : ℕ) : ℂ)) *
    Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[1 + 1 + 0] (bumpSchwartz V 0)) x
  have hX : X ≠ 0 := by rintro hX; rw [hX, mul_zero] at h2; exact zero_ne_one h2
  have he := mul_right_cancel₀ hX (h1.trans h2.symm)
  rw [pEven, pZero, pZeroPrinted, hm] at he
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  norm_num [Complex.Gamma_one] at he
  field_simp at he
  have h4 : (π : ℝ) ^ 2 = 1 := by
    have : (π : ℂ) ^ 2 = 1 := he
    exact_mod_cast this
  nlinarith [pi_gt_three]

/-- The derivative of `s ↦ ⟨T*_s, (−Δ)^{k+1+r}φ⟩` at `s = 2k`. -/
theorem hasDerivAt_tStar_negLaplacian_iterate (k r : ℕ) (φ : 𝓢(V, ℂ)) :
    HasDerivAt (fun s => tStar V s ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + r] φ))
      (-(4 * π) ^ (k + 1 + r) / 2 * ((-1) ^ k * k.factorial * r.factorial) *
        tStar V (-2 * r - 2) φ) (2 * k) := by
  have hd := finrank_pos_real (V := V)
  have hk : -(finrank ℝ V : ℝ) < (2 * (k : ℂ)).re := by
    simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨c, hA⟩ := hasDerivAt_tStar_apply (V := V)
    ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + r] φ) hk
  have h0 := tStar_two_mul_negLaplacian_iterate (V := V) k r φ
  rw [tStar_apply_of_lt hk, radialPowerFunctional_apply hk] at h0
  have hN0 : radialNormalizer V (2 * k) ≠ 0 := by
    rw [radialNormalizer_two_mul]
    exact mul_ne_zero (mul_ne_zero (pi_cpow_ne_zero _) (pow_ne_zero _ (by exact_mod_cast
      pi_ne_zero))) (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)))
  rw [(mul_eq_zero.1 h0).resolve_left hN0, mul_zero, zero_add,
    integral_log_mul_negLaplacian_iterate] at hA
  exact hA

/-- `p_{2k+1} = 2(−1/(4π))^{k+1} p₀/k!` [BDKDE04, (6.18)]. -/
def pOdd (m k : ℕ) : ℂ := 2 * (-1 / (4 * π)) ^ (k + 1) * pZero m / k.factorial

/-- `∑ᵢ ⟨U*_{s,bᵢ}, ∂_{bᵢ}ψ⟩ = −2π⟨T*_{s−1}, ψ⟩` (`∂U*_s = −2πT*_{s−1}`). -/
theorem sum_uStar_lineDerivOp {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ)
    (ψ : 𝓢(V, ℂ)) :
    ∑ i, uStar V (b i) s (∂_{b i} ψ) = -(2 * π) * tStar V (s - 1) ψ := by
  have := congrArg (fun T : 𝓢'(V, ℂ) => T ψ) (sum_lineDerivOp_uStar (V := V) b s)
  simp only [sum_apply, TemperedDistribution.lineDerivOp_apply_apply, map_neg, smul_apply,
    smul_eq_mul, Finset.sum_neg_distrib] at this
  linear_combination -this

/-- **[BDKDE04, Proposition 6.1], (6.16), even `m = 2(j + 1)`**: `E_{m+2k+1} = (p_{2k+1} ln r + q)
U*_{2k+1}` is a fundamental solution of `∂^{m+2k+1}` for every `q`, its scalar part:
`⟨−∑ᵢ∂ᵢE_{m+2k+1,i}, (−Δ)^{m/2+k}φ⟩ = ∑ᵢ⟨E_{m+2k+1,i}, ∂ᵢ(−Δ)^{m/2+k}φ⟩ = φ(0)`, the pairing written
out, `p N(2k + 2) ∫ |x|^{2k+1} ln|x| ⟨ω, bᵢ⟩ ∂ᵢψ + q⟨U*_{2k+1}, ∂ᵢψ⟩`. -/
theorem fundamental_even_dim_log_odd {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : finrank ℝ V = 2 * (j + 1)) (k : ℕ) (q : ℂ) (φ : 𝓢(V, ℂ)) :
    pOdd (finrank ℝ V) k * (radialNormalizer V (2 * k + 1 + 1) * ∑ i, ∫ x,
        (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ)) x)) +
      q * ∑ i, uStar V (b i) (2 * k + 1) (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ)) =
        φ 0 := by
  set ψ := (fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[k + 1 + j] φ
  have hd := finrank_pos_real (V := V)
  have hs0 : -(finrank ℝ V : ℝ) < (2 * (k : ℂ) + 1).re := by
    simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  -- the `q` term vanishes
  rw [sum_uStar_lineDerivOp, show (2 * (k : ℂ) + 1 - 1) = 2 * k by ring,
    tStar_two_mul_negLaplacian_iterate, mul_zero, mul_zero, add_zero]
  -- the derivative of `G(s) = ∑ᵢ ⟨U*_{s,bᵢ}, ∂ᵢψ⟩ = −2π⟨T*_{s−1}, ψ⟩` at `2k + 1`
  have hG : HasDerivAt (fun s => ∑ i, uStar V (b i) s (∂_{b i} ψ))
      (-(2 * π) * (-(4 * π) ^ (k + 1 + j) / 2 * ((-1) ^ k * k.factorial * j.factorial) *
        tStar V (-2 * j - 2) φ)) (2 * k + 1) := by
    have h0 := hasDerivAt_tStar_negLaplacian_iterate (V := V) k j φ
    rw [show (2 * (k : ℂ)) = 2 * k + 1 - 1 by ring] at h0
    have h1 := h0.comp_sub_const (2 * (k : ℂ) + 1) 1
    refine ((h1.const_mul (-(2 * π) : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => sum_uStar_lineDerivOp b s ψ)).congr_deriv (by ring)
  -- the same derivative from the functions
  have hI : ∀ i, HasDerivAt (fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ s *
      (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{b i} ψ) x))
      (∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) * Complex.log ‖x‖ *
        (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{b i} ψ) x)) (2 * k + 1) := fun i =>
    hasDerivAt_integral_cpow_mul Module.finrank_pos
      ((aestronglyMeasurable_inner_div_norm (b i)).mul (∂_{b i} ψ).continuous.aestronglyMeasurable)
      (fun σ hσ => ((integrable_norm_rpow_mul_schwartz (∂_{b i} ψ) hσ).const_mul ‖b i‖).mono'
        ((measurable_norm.pow_const σ).aestronglyMeasurable.mul
          ((aestronglyMeasurable_inner_div_norm (b i)).mul
            (∂_{b i} ψ).continuous.aestronglyMeasurable).norm)
        (Eventually.of_forall fun x => by
          simp only [Pi.mul_apply]
          rw [Real.norm_of_nonneg (by positivity), norm_mul]
          nlinarith [mul_le_mul_of_nonneg_right (norm_inner_div_norm_le x (b i))
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) σ) (norm_nonneg ((∂_{b i} ψ) x)))])) hs0
  have hN := ((differentiable_radialNormalizer (V := V)).comp (differentiable_id.add_const 1)
    (2 * k + 1)).hasDerivAt
  have hF := HasDerivAt.sum (u := Finset.univ) fun i _ => hN.mul (hI i)
  have hU : IsOpen {s : ℂ | -(finrank ℝ V : ℝ) < s.re} := isOpen_lt continuous_const
    Complex.continuous_re
  have hE : (fun s => ∑ i, uStar V (b i) s (∂_{b i} ψ)) =ᶠ[𝓝 (2 * (k : ℂ) + 1)]
      ∑ i, ((radialNormalizer V ∘ fun y => id y + 1) * fun s : ℂ => ∫ x,
        (‖x‖ : ℂ) ^ s * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{b i} ψ) x)) := by
    filter_upwards [hU.mem_nhds hs0] with s hs
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [uStar_apply_of_lt _ hs, radialDirFunctional_apply _ hs]
    simp only [Pi.mul_apply, Function.comp_apply, id]
    congr 1; congr 1; funext x; ring
  have hu := hG.unique (hF.congr_of_eventuallyEq hE)
  simp only [Function.comp_apply, id] at hu
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hu
  have hz : ∑ i, ∫ x, (‖x‖ : ℂ) ^ (2 * (k : ℂ) + 1) *
      (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{b i} ψ) x) = 0 := by
    have h1 := sum_uStar_lineDerivOp (V := V) b (2 * k + 1) ψ
    rw [show (2 * (k : ℂ) + 1 - 1) = 2 * k by ring, tStar_two_mul_negLaplacian_iterate,
      mul_zero] at h1
    simp_rw [uStar_apply_of_lt _ hs0, radialDirFunctional_apply _ hs0] at h1
    rw [← Finset.mul_sum] at h1
    have hN0 : radialNormalizer V (2 * k + 1 + 1) ≠ 0 := by
      rw [show (2 * (k : ℂ) + 1 + 1) = 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
        radialNormalizer_two_mul]
      exact mul_ne_zero (mul_ne_zero (pi_cpow_ne_zero _) (pow_ne_zero _ (by exact_mod_cast
        pi_ne_zero))) (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)))
    rw [← (mul_eq_zero.1 h1).resolve_left hN0]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  rw [hz, mul_zero, zero_add] at hu
  rw [← hu, show (-2 * (j : ℂ) - 2) = -(finrank ℝ V : ℂ) by rw [hm]; push_cast; ring,
    tStar_neg_finrank_eq, smul_apply, TemperedDistribution.delta_apply, smul_eq_mul]
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2) = j.factorial := by
    rw [show (finrank ℝ V : ℂ) / 2 = ((j : ℕ) : ℂ) + 1 by rw [hm]; push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hP : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) = π ^ (j + 1) := by
    rw [show (finrank ℝ V : ℂ) / 2 = ((j + 1 : ℕ) : ℂ) by rw [hm]; push_cast; ring,
      Complex.cpow_natCast]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [hG, hP, pOdd, pZero, hm, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp
  rw [show k + 1 + j = k + (j + 1) by ring, pow_add (4 * (π : ℂ)) k (j + 1), pow_succ _ k]
  have e : (-(1 / (4 * (π : ℂ)))) ^ k * (4 * π) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow, ← mul_pow, show -(1 / (4 * (π : ℂ))) * (4 * π) * -1 = 1 by field_simp, one_pow]
  have e4 : (4 : ℂ) ^ (j + 1) = 2 ^ (2 * j + 1) * 2 := by
    rw [← pow_succ, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  rw [show 2 * (j + 1) = j + 1 + (j + 1) by ring, pow_add]
  have e2 : -(2 * (π : ℂ) * (-(1 / (4 * π)))) = 1 / 2 := by field_simp; ring
  linear_combination (-(2 * (π : ℂ) * (-(1 / (4 * π)))) * 4 ^ (j + 1) * (π ^ (j + 1) *
      π ^ (j + 1) * φ 0)) * e + 4 ^ (j + 1) * (π ^ (j + 1) * π ^ (j + 1) * φ 0) * e2 +
    1 / 2 * (π ^ (j + 1) * π ^ (j + 1) * φ 0) * e4

/-- **The derivative of `s ↦ ⟨⟨U*_s⟩_v, ψ⟩`** on `Re s > −d`:
`N′(s + 1)∫|x|^s⟨ω, v⟩ψ + N(s + 1)∫|x|^s ln|x| ⟨ω, v⟩ψ`. -/
theorem hasDerivAt_uStar_apply (v : V) (ψ : 𝓢(V, ℂ)) {s0 : ℂ}
    (hs0 : -(finrank ℝ V : ℝ) < s0.re) :
    HasDerivAt (fun s => uStar V v s ψ)
      (deriv (radialNormalizer V ∘ fun y => id y + 1) s0 *
          (∫ x, (‖x‖ : ℂ) ^ s0 * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x)) +
        radialNormalizer V (s0 + 1) *
          ∫ x, (‖x‖ : ℂ) ^ s0 * Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ψ x)) s0 := by
  have hI := hasDerivAt_integral_cpow_mul Module.finrank_pos
      ((aestronglyMeasurable_inner_div_norm v).mul ψ.continuous.aestronglyMeasurable)
      (fun σ hσ => ((integrable_norm_rpow_mul_schwartz ψ hσ).const_mul ‖v‖).mono'
        ((measurable_norm.pow_const σ).aestronglyMeasurable.mul
          ((aestronglyMeasurable_inner_div_norm v).mul
            ψ.continuous.aestronglyMeasurable).norm)
        (Eventually.of_forall fun x => by
          simp only [Pi.mul_apply]
          rw [Real.norm_of_nonneg (by positivity), norm_mul]
          nlinarith [mul_le_mul_of_nonneg_right (norm_inner_div_norm_le x v)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) σ) (norm_nonneg (ψ x)))])) hs0
  have hN := ((differentiable_radialNormalizer (V := V)).comp (differentiable_id.add_const 1)
    s0).hasDerivAt
  have hU : IsOpen {s : ℂ | -(finrank ℝ V : ℝ) < s.re} := isOpen_lt continuous_const
    Complex.continuous_re
  refine (hN.mul hI).congr_of_eventuallyEq ?_ |>.congr_deriv (by simp only [Pi.mul_apply]; rfl)
  filter_upwards [hU.mem_nhds hs0] with s hs
  rw [uStar_apply_of_lt _ hs, radialDirFunctional_apply _ hs]
  simp only [Pi.mul_apply, Function.comp_apply, id]
  congr 1; congr 1; funext x; ring

/-- **The logarithmic integrals are symmetric**: `∫|x|^{2k+1} ln|x| ⟨ω, v⟩∂_uψ =
∫|x|^{2k+1} ln|x| ⟨ω, u⟩∂_vψ`, the derivative in `s` of `⟨⟨U*_s⟩_v, ∂_uψ⟩ = ⟨⟨U*_s⟩_u, ∂_vψ⟩`. -/
theorem integral_log_inner_lineDerivOp_comm (u v : V) (k : ℕ) (ψ : 𝓢(V, ℂ)) :
    ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
        (∂_{u} ψ) x) =
      ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, u⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
        (∂_{v} ψ) x) := by
  have hd := finrank_pos_real (V := V)
  have hs0 : -(finrank ℝ V : ℝ) < (2 * (k : ℂ) + 1).re := by
    simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hc : ∀ s, uStar V v s (∂_{u} ψ) = uStar V u s (∂_{v} ψ) := fun s => by
    have := congrArg (fun T : 𝓢'(V, ℂ) => T ψ) (lineDerivOp_uStar_comm (V := V) u v s)
    simpa only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, neg_inj] using this
  have h1 := hasDerivAt_uStar_apply v (∂_{u} ψ) hs0
  have h2 := hasDerivAt_uStar_apply u (∂_{v} ψ) hs0
  rw [show (fun s => uStar V v s (∂_{u} ψ)) = fun s => uStar V u s (∂_{v} ψ) from
    funext hc] at h1
  have hu := h1.unique h2
  have hN0 : radialNormalizer V (2 * k + 1 + 1) ≠ 0 := by
    rw [show (2 * (k : ℂ) + 1 + 1) = 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      radialNormalizer_two_mul]
    exact mul_ne_zero (mul_ne_zero (pi_cpow_ne_zero _) (pow_ne_zero _ (by exact_mod_cast
      pi_ne_zero))) (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)))
  have hA : ∫ x, (‖x‖ : ℂ) ^ (2 * (k : ℂ) + 1) * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{u} ψ) x) =
      ∫ x, (‖x‖ : ℂ) ^ (2 * (k : ℂ) + 1) * (((⟪x, u⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{v} ψ) x) := by
    have := hc (2 * k + 1)
    rw [uStar_apply_of_lt _ hs0, radialDirFunctional_apply _ hs0, uStar_apply_of_lt _ hs0,
      radialDirFunctional_apply _ hs0] at this
    have := mul_left_cancel₀ hN0 this
    convert this using 2 <;> funext x <;> ring
  rw [hA] at hu
  exact mul_left_cancel₀ hN0 (add_left_cancel hu)

/-- **[BDKDE04, Proposition 6.1], (6.16), even `m = 2(j + 1)`, the bivector part**: `∂_uE_v =
∂_vE_u` for `E = (p ln r + q) U*_{2k+1}`, the pairing written out. -/
theorem fundamental_even_dim_log_odd_bivector (u v : V) (k : ℕ) (p q : ℂ) (ψ : 𝓢(V, ℂ)) :
    p * (radialNormalizer V (2 * k + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) *
        Complex.log ‖x‖ * (((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{u} ψ) x)) +
      q * uStar V v (2 * k + 1) (∂_{u} ψ) =
    p * (radialNormalizer V (2 * k + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * k + 1 : ℂ) *
        Complex.log ‖x‖ * (((⟪x, u⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (∂_{v} ψ) x)) +
      q * uStar V u (2 * k + 1) (∂_{v} ψ) := by
  have := congrArg (fun T : 𝓢'(V, ℂ) => T ψ) (lineDerivOp_uStar_comm (V := V) u v (2 * k + 1))
  simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, neg_inj] at this
  rw [integral_log_inner_lineDerivOp_comm u v k ψ, this]

/-- **[BDKDE04, §6.2], p. 12: `∂ ln r = (2/a_m) U*_{−1}`**, `a_m = 2π^{m/2}/Γ(m/2)`, in the direction
`v`: `⟨∂_v ln r, ψ⟩ = −∫ ln|x| ∂_vψ = (2/a_m)⟨⟨U*_{−1}⟩_v, ψ⟩`; the derivative in `s` at `0` of
`∂_vT*_s = sU*_{s−1}`. -/
theorem neg_integral_log_mul_lineDerivOp (v : V) (ψ : 𝓢(V, ℂ)) :
    -∫ x, Complex.log ‖x‖ * (∂_{v} ψ) x =
      (2 / (2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) / Complex.Gamma ((finrank ℝ V : ℂ) / 2))) *
        uStar V v (-1) ψ := by
  have hd := finrank_pos_real (V := V)
  have hs0 : -(finrank ℝ V : ℝ) < (0 : ℂ).re := by simp only [Complex.zero_re]; linarith
  obtain ⟨c, h1⟩ := hasDerivAt_tStar_apply (∂_{v} ψ) hs0
  have hc : ∀ s, tStar V s (∂_{v} ψ) = -(s * uStar V v (s - 1) ψ) := fun s => by
    have := congrArg (fun T : 𝓢'(V, ℂ) => T ψ) (lineDerivOp_tStar (V := V) v s)
    simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, smul_apply,
      smul_eq_mul] at this
    rw [← this, neg_neg]
  have h2 : HasDerivAt (fun s => tStar V s (∂_{v} ψ)) (-(1 * uStar V v (0 - 1) ψ + 0 *
      (deriv (fun s => uStar V v (s - 1) ψ) 0))) 0 := by
    rw [show (fun s => tStar V s (∂_{v} ψ)) = fun s => -(s * uStar V v (s - 1) ψ) from funext hc]
    exact ((hasDerivAt_id 0).mul (((differentiable_uStar v ψ).comp
      (differentiable_id.sub_const (1 : ℂ))) 0).hasDerivAt).neg
  have hu := h1.unique h2
  have h0 : ∫ x, (‖x‖ : ℂ) ^ (0 : ℂ) * (∂_{v} ψ) x = 0 := by
    have := hc 0
    rw [zero_mul, neg_zero, tStar_apply_of_lt hs0, radialPowerFunctional_apply hs0] at this
    have hN : radialNormalizer V 0 ≠ 0 := by
      rw [radialNormalizer]
      exact mul_ne_zero (pi_cpow_ne_zero _) (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos
        (by simp; exact Module.finrank_pos)))
    exact (mul_eq_zero.1 this).resolve_left hN
  simp only [Complex.cpow_zero, one_mul] at hu h0
  rw [h0, mul_zero, zero_add, zero_sub, zero_mul, add_zero] at hu
  rw [radialNormalizer, zero_add] at hu
  have hG : Complex.Gamma ((finrank ℝ V : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; exact Module.finrank_pos)
  have hp := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  rw [show uStar V v (-1) ψ = -(-(uStar V v (-1)) ψ) by ring, ← hu]
  field_simp

/-- `q_{2k} = −(−1/(4π))ᵏ p₀/k! ∑_{j=1}^k [1/(m + 2k − 2j) + 1/(2k − 2j + 2)]` [BDKDE04, (6.18)]. -/
def qEven (m k : ℕ) : ℂ :=
  -((-1 / (4 * π)) ^ k * pZero m / k.factorial) *
    ∑ j ∈ Finset.range k, (1 / ((m : ℂ) + 2 * k - 2 * (j + 1)) + 1 / (2 * (k : ℂ) - 2 * (j + 1) + 2))

/-- `q_{2k+1} = −2(−1/(4π))^{k+1} p₀/k! {∑_{j=1}^k [1/(m + 2k − 2j) + 1/(2k − 2j + 2)] + 1/(m + 2k)}`
[BDKDE04, (6.18)]. -/
def qOdd (m k : ℕ) : ℂ :=
  -(2 * (-1 / (4 * π)) ^ (k + 1) * pZero m / k.factorial) *
    (∑ j ∈ Finset.range k, (1 / ((m : ℂ) + 2 * k - 2 * (j + 1)) + 1 / (2 * (k : ℂ) - 2 * (j + 1) + 2)) +
      1 / ((m : ℂ) + 2 * k))

/-- **[BDKDE04, (6.19)], p. 14**: the closed forms (6.18) satisfy the recurrence
`p_{2k} = p_{2k−1}/(2k)`, `q_{2k} = (q_{2k−1} − p_{2k−1}/(2k))/(2k)`, `k ≥ 1`. -/
theorem pEven_qEven_succ (m k : ℕ) :
    pEven m (k + 1) = pOdd m k / (2 * (k + 1 : ℕ)) ∧
      qEven m (k + 1) = (qOdd m k - pOdd m k / (2 * (k + 1 : ℕ))) / (2 * (k + 1 : ℕ)) := by
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  refine ⟨?_, ?_⟩
  · rw [pEven, pOdd, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  · rw [qEven, qOdd, pOdd, Nat.factorial_succ, Nat.cast_mul, Finset.sum_range_succ']
    push_cast
    field_simp
    ring_nf

/-- **[BDKDE04, (6.20)], p. 14**: the closed forms (6.18) satisfy the recurrence
`p_{2k+1} = −p_{2k}/(2π)`, `q_{2k+1} = −(q_{2k} − p_{2k}/(m + 2k))/(2π)`. -/
theorem pOdd_qOdd (m k : ℕ) :
    pOdd m k = -(1 / (2 * π)) * pEven m k ∧
      qOdd m k = -(1 / (2 * π)) * (qEven m k - pEven m k / ((m : ℂ) + 2 * k)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [pOdd, pEven, pow_succ]
    field_simp
    ring
  · rw [qOdd, qEven, pEven, pow_succ]
    field_simp
    ring

/-- **The starting values** `p₀ = −1/(2^{m−1}π^m)`, `q₀ = 0` [BDeBDeS15, Proposition 2.1]. -/
theorem pEven_zero_qEven_zero (m : ℕ) :
    pEven m 0 = -1 / (2 ^ (m - 1) * (π : ℂ) ^ m) ∧ qEven m 0 = 0 := by
  simp [pEven, pZero, qEven]

end ClassicalAnalysis

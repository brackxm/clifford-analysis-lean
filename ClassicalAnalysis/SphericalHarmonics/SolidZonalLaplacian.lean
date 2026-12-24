/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.SolidGegenbauerHarmonic
public import ClassicalAnalysis.Gegenbauer.ParameterRaising

/-!
# Iterated Laplacians on solid Gegenbauer functions

[ADW21, §3, pp. 12–14]: on a finite-dimensional real inner product space `E` of dimension `N`,
with `w = ⟨x, y⟩/(|x||y|)`:

* `laplacianXY_iterate_solidGegenbauer` — **Theorem 3.4**: for `λ > 0` and `N = 2(λ + m) + 2`,
  `(Δ_y Δ_x)^m [(|x||y|)^{k+2m} C_{k+2m}^λ(w)] = β_k^{m,λ} (|x||y|)ᵏ C_k^{λ+m}(w)` with
  `β_k^{m,λ} = (−1)^m 4^{2m} Γ(m + 1)² Γ(λ + m)/Γ(λ) Γ(λ + k + 2m + 1)/Γ(λ + k + m + 1)`, and
  `laplacianXY_iterate_solidGegenbauer_coeff_eq`: `β_k^{m,λ} = α_m^{m,λ} (c^{2(λ+m)+2}_{m,m,k})²`;
* `laplacianXY_iterate_solidZonal_half` — **Corollary 3.5**, `N = 2m + 3`:
  `(Δ_y Δ_x)^m Z_{k+2m}^{1/2} = β̃_k^m Z_k^{1/2+m}`;
* `laplacianXY_iterate_two_mul_solidChebyshev` — **Corollary 3.6**, `N = 2m + 2`, `m ≥ 1`:
  `(Δ_y Δ_x)^m Z_{k+2m}^0 = β̂_k^m Z_k^m`, `Z_p^0 = 2T_p(w)(|x||y|)^p`, with (3.2) as printed;
* `laplacian_iterate_solidGegenbauer`, `laplacian_iterate_solidZonal_half`,
  `laplacian_iterate_two_mul_solidChebyshev` — **Remark 3.7**: the three formulas for `Δ_x^m`
  alone at `|y| = 1`.

The proof is the paper's: Lemma 3.1 (`exists_gegenbauerPolynomial_eq_sum_add_nat`) writes
`(|x||y|)^{k+2m} C_{k+2m}^λ(w) = ∑_j α_j (|x|²|y|²)ʲ (|x||y|)^{k+2(m−j)} C_{k+2(m−j)}^{λ+m}(w)`,
each `(|x||y|)ⁿ C_n^{λ+m}(w)` is harmonic in `x` and in `y` in dimension `2(λ + m) + 2`
(`laplacian_solidGegenbauer_left`), and Lemma 3.3 (`laplacian_const_mul_normSq_pow_mul`) lowers
`|x|^{2j}` and `|y|^{2j}`; the terms `j < m` are killed.

## Errata

* **Theorem 3.4**: the printed `β_k^{m,λ}` has `Γ(m − 1)²` where `α_m^{m,λ}(c_{m,m,k})²` gives
  `Γ(m + 1)²` (`c_{m,m,k} = 4^m m! Γ(λ + k + 2m + 1)/Γ(λ + k + m + 1)`); the printed formula fails
  for every `m ≥ 1` (`not_forall_laplacianXY_iterate_solidGegenbauer_printed`; at `m = 1`
  Mathlib's `Γ(0) = 0` makes it `0`, at `m ≥ 2` it is `1/(m(m − 1))²` times the true value).
* **Corollary 3.5**: the printed `β̃_k^m` is the true coefficient divided by
  `2(k + 2m)(2k + 4m + 1)²` (e.g. `m = 1`, `k = 0`: printed `−1`, true `−100`); the corrected
  coefficient is `(2k + 4m + 1)(2m + 1)/(2k + 2m + 1) β_k^{m,1/2}`, consistent with Remark 3.7
  (`not_forall_laplacianXY_iterate_solidZonal_half_printed`).

Both were checked with sympy on the closed forms and against the proof of Theorem 3.4.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace Polynomial Finset

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The decomposition of Lemma 3.1 at the level of functions -/

omit [FiniteDimensional ℝ E] in
/-- A polynomial identity `p = ∑_j α_j C_{k+2(m−j)}^ν` gives
`p(w)(|x||y|)^{k+2m} = ∑_j α_j |x|^{2j}|y|^{2j} (|x||y|)^{k+2(m−j)} C_{k+2(m−j)}^ν(w)`. -/
private theorem eval_mul_pow_eq_sum_solidGegenbauer {p : ℝ[X]} {ν : ℝ} {α : ℕ → ℝ} {k m : ℕ}
    (hp : p = ∑ j ∈ range (m + 1), C (α j) * gegenbauerPolynomial ν (k + 2 * (m - j)))
    (x y : E) :
    p.eval (inner ℝ x y / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) ^ (k + 2 * m) =
      ∑ j ∈ range (m + 1), α j *
        ((‖x‖ ^ 2) ^ j * (‖y‖ ^ 2) ^ j * solidGegenbauer ν (k + 2 * (m - j)) x y) := by
  rw [hp, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [eval_mul, eval_C, solidGegenbauer, show k + 2 * m = (k + 2 * (m - j)) + 2 * j by omega,
    pow_add, pow_mul, mul_pow]
  ring

/-! ## The two-point Laplacian on `|x|^{2ℓ}|y|^{2ℓ} (|x||y|)ⁿ C_n^ν(w)` -/

/-- `Δ_x` of `c|x|^{2ℓ}|y'|^{2ℓ} S_n(x, y')`, `S_n = (|x||y|)ⁿ C_n^ν(w)`, in dimension `2ν + 2`. -/
private theorem laplacian_left_normSq_pow_mul_solidGegenbauer {ν : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * ν + 2) (c : ℝ) (ℓ n : ℕ) (x y' : E) :
    Δ (fun x' => c * ((‖x'‖ ^ 2) ^ ℓ * (‖y'‖ ^ 2) ^ ℓ * solidGegenbauer ν n x' y')) x =
      c * (2 * ℓ * (2 * n + 2 * ℓ + Module.finrank ℝ E - 2)) * (‖x‖ ^ 2) ^ (ℓ - 1) *
        ((‖y'‖ ^ 2) ^ ℓ * solidGegenbauer ν n x y') := by
  have h := congrFun (laplacian_const_mul_normSq_pow_mul (H := fun z => solidGegenbauer ν n z y')
    (contDiff_solidGegenbauer_left ν n y') (fun z => laplacian_solidGegenbauer_left hN n z y')
    (fun t z => solidGegenbauer_smul_left ν n t z y') (c * (‖y'‖ ^ 2) ^ ℓ) ℓ) x
  rw [show (fun x' => c * ((‖x'‖ ^ 2) ^ ℓ * (‖y'‖ ^ 2) ^ ℓ * solidGegenbauer ν n x' y')) =
    fun x' => c * (‖y'‖ ^ 2) ^ ℓ * ((‖x'‖ ^ 2) ^ ℓ * solidGegenbauer ν n x' y') from
      funext fun _ => by ring, h]
  ring

/-- `Δ_y` of `c|y|^{2ℓ} S_n(x, y)` in dimension `2ν + 2`. -/
private theorem laplacian_right_normSq_pow_mul_solidGegenbauer {ν : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * ν + 2) (c : ℝ) (ℓ n : ℕ) (x y : E) :
    Δ (fun y' => c * ((‖y'‖ ^ 2) ^ ℓ * solidGegenbauer ν n x y')) y =
      c * (2 * ℓ * (2 * n + 2 * ℓ + Module.finrank ℝ E - 2)) *
        ((‖y‖ ^ 2) ^ (ℓ - 1) * solidGegenbauer ν n x y) := by
  have hcd : ContDiff ℝ 2 (fun z => solidGegenbauer ν n x z) := by
    simp_rw [solidGegenbauer_comm ν n x]
    exact contDiff_solidGegenbauer_left ν n x
  exact congrFun (laplacian_const_mul_normSq_pow_mul (H := fun z => solidGegenbauer ν n x z) hcd
    (fun z => laplacian_solidGegenbauer_right hN n x z)
    (fun t z => by rw [solidGegenbauer_comm, solidGegenbauer_smul_left, solidGegenbauer_comm])
    c ℓ) y

/-- **Lemma 3.3 in both variables, for finite sums**: in dimension `N = 2ν + 2`,
`(Δ_y Δ_x)^r ∑ᵢ cᵢ |x|^{2ℓᵢ}|y|^{2ℓᵢ} S_{nᵢ} = ∑ᵢ cᵢ (c^N_{r,ℓᵢ,nᵢ})² |x|^{2ℓᵢ−2r}|y|^{2ℓᵢ−2r}
S_{nᵢ}`, `S_n = (|x||y|)ⁿ C_n^ν(w)`. -/
theorem laplacianXY_iterate_sum_normSq_pow_mul_solidGegenbauer {ν : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * ν + 2) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (ℓ n : ι → ℕ) (r : ℕ) :
    laplacianXY^[r] (fun (x y : E) => ∑ i ∈ s,
        c i * ((‖x‖ ^ 2) ^ ℓ i * (‖y‖ ^ 2) ^ ℓ i * solidGegenbauer ν (n i) x y)) =
      fun (x y : E) => ∑ i ∈ s,
        c i * laplacianNormSqPowCoeff (Module.finrank ℝ E) (n i) r (ℓ i) ^ 2 *
          ((‖x‖ ^ 2) ^ (ℓ i - r) * (‖y‖ ^ 2) ^ (ℓ i - r) * solidGegenbauer ν (n i) x y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x y
    set N : ℝ := (Module.finrank ℝ E : ℝ)
    set a : ι → ℝ := fun i => c i * laplacianNormSqPowCoeff N (n i) r (ℓ i) ^ 2
    set st : ι → ℝ := fun i => 2 * ((ℓ i - r : ℕ) : ℝ) * (2 * n i + 2 * ((ℓ i - r : ℕ) : ℝ) + N - 2)
    have hin : (fun y' : E => Δ (fun x' : E => ∑ i ∈ s, a i * ((‖x'‖ ^ 2) ^ (ℓ i - r) *
        (‖y'‖ ^ 2) ^ (ℓ i - r) * solidGegenbauer ν (n i) x' y')) x) = fun y' =>
          ∑ i ∈ s, a i * st i * (‖x‖ ^ 2) ^ (ℓ i - r - 1) *
            ((‖y'‖ ^ 2) ^ (ℓ i - r) * solidGegenbauer ν (n i) x y') := by
      funext y'
      rw [laplacian_finsetSum (f := fun i x' => a i * ((‖x'‖ ^ 2) ^ (ℓ i - r) *
          (‖y'‖ ^ 2) ^ (ℓ i - r) * solidGegenbauer ν (n i) x' y')) s fun i _ =>
        (contDiff_const.mul ((((contDiff_norm_sq ℝ).pow _).mul contDiff_const).mul
          (contDiff_solidGegenbauer_left ν (n i) y'))).contDiffAt]
      exact sum_congr rfl fun i _ => laplacian_left_normSq_pow_mul_solidGegenbauer hN _ _ _ x y'
    simp only [laplacianXY]
    rw [hin, laplacian_finsetSum (f := fun i y' => a i * st i * (‖x‖ ^ 2) ^ (ℓ i - r - 1) *
        ((‖y'‖ ^ 2) ^ (ℓ i - r) * solidGegenbauer ν (n i) x y')) s fun i _ => by
      have hcd : ContDiff ℝ 2 (fun z => solidGegenbauer ν (n i) x z) := by
        simp_rw [solidGegenbauer_comm ν (n i) x]
        exact contDiff_solidGegenbauer_left ν (n i) x
      exact (contDiff_const.mul (((contDiff_norm_sq ℝ).pow _).mul hcd)).contDiffAt]
    refine sum_congr rfl fun i _ => ?_
    rw [laplacian_right_normSq_pow_mul_solidGegenbauer hN, laplacianNormSqPowCoeff_succ,
      Nat.sub_sub]
    simp only [a, st, N]
    ring

/-- **The one-variable form for finite sums**: in dimension `2ν + 2`,
`Δ_x^r ∑ᵢ cᵢ |x|^{2ℓᵢ} S_{nᵢ}(x, y) = ∑ᵢ cᵢ c^N_{r,ℓᵢ,nᵢ} |x|^{2ℓᵢ−2r} S_{nᵢ}(x, y)`. -/
theorem laplacian_iterate_sum_normSq_pow_mul_solidGegenbauer {ν : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * ν + 2) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (ℓ n : ι → ℕ) (r : ℕ) (y : E) :
    laplacian^[r] (fun x => ∑ i ∈ s, c i * ((‖x‖ ^ 2) ^ ℓ i * solidGegenbauer ν (n i) x y)) =
      fun x => ∑ i ∈ s, c i * laplacianNormSqPowCoeff (Module.finrank ℝ E) (n i) r (ℓ i) *
        ((‖x‖ ^ 2) ^ (ℓ i - r) * solidGegenbauer ν (n i) x y) :=
  laplacian_iterate_sum_normSq_pow_mul s c ℓ n (fun i x => solidGegenbauer ν (n i) x y)
    (fun i => contDiff_solidGegenbauer_left ν (n i) y)
    (fun i x => laplacian_solidGegenbauer_left hN (n i) x y)
    (fun i t x => solidGegenbauer_smul_left ν (n i) t x y) r

/-! ## The general statement behind Theorem 3.4 and its corollaries -/

/-- If `p = ∑_{j ≤ m} α_j C_{k+2(m−j)}^ν` and `N = 2ν + 2`, then
`(Δ_y Δ_x)^m [c p(w)(|x||y|)^{k+2m}] = c α_m (c^N_{m,m,k})² (|x||y|)ᵏ C_k^ν(w)`. -/
private theorem laplacianXY_iterate_eval_mul_pow {p : ℝ[X]} {ν : ℝ} {α : ℕ → ℝ} {k m : ℕ}
    (hp : p = ∑ j ∈ range (m + 1), C (α j) * gegenbauerPolynomial ν (k + 2 * (m - j)))
    (hN : (Module.finrank ℝ E : ℝ) = 2 * ν + 2) (c : ℝ) (x y : E) :
    (laplacianXY^[m] (fun x y => c * (p.eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        (‖x‖ * ‖y‖) ^ (k + 2 * m)))) x y =
      c * (α m * laplacianNormSqPowCoeff (Module.finrank ℝ E) k m m ^ 2) *
        solidGegenbauer ν k x y := by
  have hdec : (fun x y => c * (p.eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
      (‖x‖ * ‖y‖) ^ (k + 2 * m))) = fun x y : E => ∑ j ∈ range (m + 1), c * α j *
        ((‖x‖ ^ 2) ^ j * (‖y‖ ^ 2) ^ j * solidGegenbauer ν (k + 2 * (m - j)) x y) := by
    funext x y
    rw [eval_mul_pow_eq_sum_solidGegenbauer hp, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hdec, laplacianXY_iterate_sum_normSq_pow_mul_solidGegenbauer hN (range (m + 1))
    (fun j => c * α j) (fun j => j) (fun j => k + 2 * (m - j)) m]
  beta_reduce
  rw [sum_eq_single m (fun j hj hjm => by
      rw [laplacianNormSqPowCoeff_of_lt _ _ (by rw [mem_range] at hj; omega)]
      ring) (fun h => absurd (mem_range.mpr (Nat.lt_succ_self m)) h)]
  simp only [Nat.sub_self, mul_zero, add_zero, pow_zero, one_mul]
  ring

/-- The one-variable form: `Δ_x^m [c p(w)(|x||y|)^{k+2m}] = c α_m c^N_{m,m,k} |y|^{2m}
(|x||y|)ᵏ C_k^ν(w)`. -/
private theorem laplacian_iterate_eval_mul_pow {p : ℝ[X]} {ν : ℝ} {α : ℕ → ℝ} {k m : ℕ}
    (hp : p = ∑ j ∈ range (m + 1), C (α j) * gegenbauerPolynomial ν (k + 2 * (m - j)))
    (hN : (Module.finrank ℝ E : ℝ) = 2 * ν + 2) (c : ℝ) (x y : E) :
    (laplacian^[m] (fun x => c * (p.eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        (‖x‖ * ‖y‖) ^ (k + 2 * m)))) x =
      c * (α m * laplacianNormSqPowCoeff (Module.finrank ℝ E) k m m) * (‖y‖ ^ 2) ^ m *
        solidGegenbauer ν k x y := by
  have hdec : (fun x => c * (p.eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
      (‖x‖ * ‖y‖) ^ (k + 2 * m))) = fun x : E => ∑ j ∈ range (m + 1),
        c * α j * (‖y‖ ^ 2) ^ j * ((‖x‖ ^ 2) ^ j * solidGegenbauer ν (k + 2 * (m - j)) x y) := by
    funext x
    rw [eval_mul_pow_eq_sum_solidGegenbauer hp, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hdec, laplacian_iterate_sum_normSq_pow_mul_solidGegenbauer hN (range (m + 1))
    (fun j => c * α j * (‖y‖ ^ 2) ^ j) (fun j => j) (fun j => k + 2 * (m - j)) m]
  beta_reduce
  rw [sum_eq_single m (fun j hj hjm => by
      rw [laplacianNormSqPowCoeff_of_lt _ _ (by rw [mem_range] at hj; omega)]
      ring) (fun h => absurd (mem_range.mpr (Nat.lt_succ_self m)) h)]
  simp only [Nat.sub_self, mul_zero, add_zero, pow_zero, one_mul]
  ring

/-! ## Theorem 3.4 -/

/-- **The coefficient of Theorem 3.4** [ADW21, Theorem 3.4, p. 13], corrected:
`(−1)^m 4^{2m} Γ(m + 1)² Γ(λ + m)/Γ(λ) Γ(λ + k + 2m + 1)/Γ(λ + k + m + 1)
= α_m^{m,λ} (c^{2(λ+m)+2}_{m,m,k})²`, with `α_m^{m,λ}` of Lemma 3.1 and `c` of Lemma 3.3. -/
theorem laplacianXY_iterate_solidGegenbauer_coeff_eq {μ : ℝ} (hμ : 0 < μ) (m k : ℕ) :
    (-1) ^ m * 4 ^ (2 * m) * Real.Gamma (m + 1) ^ 2 * Real.Gamma (μ + m) / Real.Gamma μ *
        Real.Gamma (μ + k + 2 * m + 1) / Real.Gamma (μ + k + m + 1) =
      (-1) ^ m * Real.Gamma (μ + m) * Real.Gamma (μ + k + m + 1) /
          (Real.Gamma μ * Real.Gamma (μ + k + 2 * m + 1)) *
        laplacianNormSqPowCoeff (2 * (μ + m) + 2) k m m ^ 2 := by
  rw [laplacianNormSqPowCoeff_of_le (by positivity) k le_rfl, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, div_one,
    show (k : ℝ) + m + (2 * (μ + m) + 2) / 2 = μ + k + 2 * m + 1 by ring,
    show (k : ℝ) + m - m + (2 * (μ + m) + 2) / 2 = μ + k + m + 1 by ring,
    Real.Gamma_nat_eq_factorial]
  have h1 := (Real.Gamma_pos_of_pos hμ).ne'
  have h2 := (Real.Gamma_pos_of_pos (by positivity : 0 < μ + k + m + 1)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by positivity : 0 < μ + k + 2 * m + 1)).ne'
  field_simp
  ring

/-- **Theorem 3.4** [ADW21, Theorem 3.4, p. 13], with the corrected coefficient: for `λ > 0`
and `N = 2(λ + m) + 2`,
`(Δ_y Δ_x)^m [(|x||y|)^{k+2m} C_{k+2m}^λ(w)] = β_k^{m,λ} (|x||y|)ᵏ C_k^{λ+m}(w)`,
`β_k^{m,λ} = (−1)^m 4^{2m} Γ(m + 1)² Γ(λ + m)/Γ(λ) Γ(λ + k + 2m + 1)/Γ(λ + k + m + 1)`, for all
`x`, `y`. -/
theorem laplacianXY_iterate_solidGegenbauer {μ : ℝ} (hμ : 0 < μ) {m : ℕ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * (μ + m) + 2) (k : ℕ) (x y : E) :
    (laplacianXY^[m] (solidGegenbauer μ (k + 2 * m))) x y =
      (-1) ^ m * 4 ^ (2 * m) * Real.Gamma (m + 1) ^ 2 * Real.Gamma (μ + m) / Real.Gamma μ *
        Real.Gamma (μ + k + 2 * m + 1) / Real.Gamma (μ + k + m + 1) *
          solidGegenbauer (μ + m) k x y := by
  obtain ⟨α, hα, hαm⟩ := exists_gegenbauerPolynomial_eq_sum_add_nat hμ k m
  have h := laplacianXY_iterate_eval_mul_pow hα hN 1 x y
  simp only [one_mul] at h
  rw [show solidGegenbauer μ (k + 2 * m) = fun x y : E =>
      (gegenbauerPolynomial μ (k + 2 * m)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        (‖x‖ * ‖y‖) ^ (k + 2 * m) from rfl, h, hαm, hN,
    laplacianXY_iterate_solidGegenbauer_coeff_eq hμ]

/-- **The printed coefficient of Theorem 3.4 is wrong** [ADW21, Theorem 3.4, p. 13]: with
`Γ(m − 1)²` in place of `Γ(m + 1)²` the formula fails in dimension `2(λ + m) + 2` for every
`λ > 0`, `m ≥ 1` (at `k = 0`, `x = y = 0`). -/
theorem not_forall_laplacianXY_iterate_solidGegenbauer_printed {μ : ℝ} (hμ : 0 < μ) {m : ℕ}
    (hm : 1 ≤ m) (hN : (Module.finrank ℝ E : ℝ) = 2 * (μ + m) + 2) :
    ¬ ∀ (k : ℕ) (x y : E), (laplacianXY^[m] (solidGegenbauer μ (k + 2 * m))) x y =
      (-1) ^ m * 4 ^ (2 * m) * Real.Gamma ((m : ℝ) - 1) ^ 2 * Real.Gamma (μ + m) /
        Real.Gamma μ * Real.Gamma (μ + k + 2 * m + 1) / Real.Gamma (μ + k + m + 1) *
          solidGegenbauer (μ + m) k x y := by
  intro h
  have h0 := h 0 0 0
  rw [laplacianXY_iterate_solidGegenbauer hμ hN] at h0
  have hS : solidGegenbauer (μ + m) 0 (0 : E) 0 = 1 := by simp [solidGegenbauer]
  simp only [hS, mul_one, Nat.cast_zero, add_zero] at h0
  have hlt : Real.Gamma ((m : ℝ) - 1) ^ 2 < Real.Gamma ((m : ℝ) + 1) ^ 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rcases j with _ | j
    · norm_num [Real.Gamma_zero, Real.Gamma_two]
    · rw [show ((j + 1 + 1 : ℕ) : ℝ) - 1 = (j : ℝ) + 1 by push_cast; ring,
        show ((j + 1 + 1 : ℕ) : ℝ) + 1 = ((j + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
      have hf : (j.factorial : ℝ) < ((j + 2).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        have h0 : (0 : ℝ) < j.factorial := by positivity
        have h2 : (1 : ℝ) < ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1) := by
          nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        push_cast
        nlinarith [mul_lt_mul_of_pos_right h2 h0]
      exact pow_lt_pow_left₀ hf (by positivity) two_ne_zero
  have hF : (-1) ^ m * 4 ^ (2 * m) * Real.Gamma (μ + m) / Real.Gamma μ *
      Real.Gamma (μ + 2 * m + 1) / Real.Gamma (μ + m + 1) ≠ 0 := by
    have h1 := (Real.Gamma_pos_of_pos hμ).ne'
    have h2 := (Real.Gamma_pos_of_pos (by positivity : 0 < μ + m)).ne'
    have h3 := (Real.Gamma_pos_of_pos (by positivity : 0 < μ + m + 1)).ne'
    have h4 := (Real.Gamma_pos_of_pos (by positivity : 0 < μ + 2 * m + 1)).ne'
    simp [h1, h2, h3, h4]
  have key : ((-1) ^ m * 4 ^ (2 * m) * Real.Gamma (μ + m) / Real.Gamma μ *
      Real.Gamma (μ + 2 * m + 1) / Real.Gamma (μ + m + 1)) *
        (Real.Gamma ((m : ℝ) + 1) ^ 2 - Real.Gamma ((m : ℝ) - 1) ^ 2) = 0 := by
    linear_combination h0
  rcases mul_eq_zero.mp key with h' | h'
  · exact hF h'
  · linarith

/-! ## Corollary 3.5 -/

/-- `Γ(n + 1/2) 4ⁿ n! = (2n)! Γ(1/2)`. -/
private theorem Gamma_nat_add_half_mul (n : ℕ) :
    Real.Gamma (n + 1 / 2) * (4 ^ n * n.factorial) = (2 * n).factorial * Real.Gamma (1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n]
    push_cast
    linear_combination (4 * ((n : ℝ) + 1) * (n + 1 / 2)) * ih

/-- `Γ(n + 1/2) = (2n)! Γ(1/2)/(4ⁿ n!)`. -/
private theorem Gamma_nat_add_half (n : ℕ) :
    Real.Gamma (n + 1 / 2) = (2 * n).factorial * Real.Gamma (1 / 2) / (4 ^ n * n.factorial) :=
  eq_div_of_mul_eq (by positivity) (Gamma_nat_add_half_mul n)

/-- `Γ(n + 1) = n!` in the form used below. -/
private theorem Gamma_natCast_add_one (n : ℕ) : Real.Gamma ((n : ℝ) + 1) = n.factorial :=
  Real.Gamma_nat_eq_factorial n

/-- The coefficient of Corollary 3.5 from Theorem 3.4:
`(2k + 4m + 1) β_k^{m,1/2} = β̃_k^m (k + m + 1/2)/(m + 1/2)`. -/
private theorem solidZonal_half_coeff_eq (m k : ℕ) :
    (((k + 2 * m : ℕ) : ℝ) + 1 / 2) / (1 / 2) *
      ((-1) ^ m * 4 ^ (2 * m) * Real.Gamma (m + 1) ^ 2 * Real.Gamma (1 / 2 + m) /
        Real.Gamma (1 / 2) * Real.Gamma (1 / 2 + k + 2 * m + 1) / Real.Gamma (1 / 2 + k + m + 1)) =
      (-1) ^ m * Real.Gamma (m + 1) * Real.Gamma (2 * m + 2) * Real.Gamma (k + m + 1) *
          Real.Gamma (2 * k + 4 * m + 1) * (2 * k + 4 * m + 1) ^ 2 /
        ((2 * k + 2 * m + 1) ^ 2 * Real.Gamma (k + 2 * m + 1) * Real.Gamma (2 * k + 2 * m + 1)) *
        (((k : ℝ) + (1 / 2 + m)) / (1 / 2 + m)) := by
  rw [show (1 / 2 : ℝ) + m = (m : ℝ) + 1 / 2 by ring, Gamma_nat_add_half,
    show (1 / 2 : ℝ) + k + 2 * m + 1 = ((k + 2 * m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    Gamma_nat_add_half,
    show (1 / 2 : ℝ) + k + m + 1 = ((k + m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    Gamma_nat_add_half, Gamma_natCast_add_one,
    show (2 : ℝ) * m + 2 = ((2 * m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Gamma_natCast_add_one,
    show (k : ℝ) + m + 1 = ((k + m : ℕ) : ℝ) + 1 by push_cast; ring, Gamma_natCast_add_one,
    show (2 : ℝ) * k + 4 * m + 1 = ((2 * k + 4 * m : ℕ) : ℝ) + 1 by push_cast; ring,
    Gamma_natCast_add_one,
    show (k : ℝ) + 2 * m + 1 = ((k + 2 * m : ℕ) : ℝ) + 1 by push_cast; ring, Gamma_natCast_add_one,
    show (2 : ℝ) * k + 2 * m + 1 = ((2 * k + 2 * m : ℕ) : ℝ) + 1 by push_cast; ring,
    Gamma_natCast_add_one,
    show 2 * (k + 2 * m + 1) = 2 * k + 4 * m + 1 + 1 by ring,
    show 2 * (k + m + 1) = 2 * k + 2 * m + 1 + 1 by ring,
    Nat.factorial_succ (2 * k + 4 * m + 1), Nat.factorial_succ (2 * k + 4 * m),
    Nat.factorial_succ (2 * k + 2 * m + 1), Nat.factorial_succ (2 * k + 2 * m),
    show k + 2 * m + 1 = (k + 2 * m) + 1 by ring, Nat.factorial_succ (k + 2 * m),
    show k + m + 1 = (k + m) + 1 by ring, Nat.factorial_succ (k + m),
    Nat.factorial_succ (2 * m)]
  have hΓ := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have := Nat.factorial_pos m
  have := Nat.factorial_pos (2 * m)
  have := Nat.factorial_pos (k + m)
  have := Nat.factorial_pos (k + 2 * m)
  have := Nat.factorial_pos (2 * k + 2 * m)
  have := Nat.factorial_pos (2 * k + 4 * m)
  push_cast
  field_simp
  ring

/-- **Corollary 3.5** [ADW21, Corollary 3.5, p. 14], with the corrected coefficient: in
dimension `N = 2m + 3`, `(Δ_y Δ_x)^m Z_{k+2m}^{1/2} = β̃_k^m Z_k^{1/2+m}` with
`β̃_k^m = (−1)^m Γ(m + 1) Γ(2m + 2) Γ(k + m + 1) Γ(2k + 4m + 1) (2k + 4m + 1)²/
((2k + 2m + 1)² Γ(k + 2m + 1) Γ(2k + 2m + 1))`, i.e. `(2k + 4m + 1)(2m + 1)/(2k + 2m + 1)
β_k^{m,1/2}`. -/
theorem laplacianXY_iterate_solidZonal_half {m : ℕ} (hN : Module.finrank ℝ E = 2 * m + 3)
    (k : ℕ) (x y : E) :
    (laplacianXY^[m] (solidZonal (1 / 2) (k + 2 * m))) x y =
      (-1) ^ m * Real.Gamma (m + 1) * Real.Gamma (2 * m + 2) * Real.Gamma (k + m + 1) *
          Real.Gamma (2 * k + 4 * m + 1) * (2 * k + 4 * m + 1) ^ 2 /
        ((2 * k + 2 * m + 1) ^ 2 * Real.Gamma (k + 2 * m + 1) * Real.Gamma (2 * k + 2 * m + 1)) *
        solidZonal (1 / 2 + m) k x y := by
  have hN' : (Module.finrank ℝ E : ℝ) = 2 * (1 / 2 + m) + 2 := by rw [hN]; push_cast; ring
  obtain ⟨α, hα, hαm⟩ :=
    exists_gegenbauerPolynomial_eq_sum_add_nat (by norm_num : (0 : ℝ) < 1 / 2) k m
  have h := laplacianXY_iterate_eval_mul_pow hα hN' ((((k + 2 * m : ℕ) : ℝ) + 1 / 2) / (1 / 2)) x y
  rw [show solidZonal (1 / 2) (k + 2 * m) = fun x y : E =>
      (((k + 2 * m : ℕ) : ℝ) + 1 / 2) / (1 / 2) *
        ((gegenbauerPolynomial (1 / 2) (k + 2 * m)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (‖x‖ * ‖y‖) ^ (k + 2 * m)) from rfl, h, hαm, hN',
    ← laplacianXY_iterate_solidGegenbauer_coeff_eq (by norm_num : (0 : ℝ) < 1 / 2),
    solidZonal, ← mul_assoc, ← solidZonal_half_coeff_eq]

/-- **The printed coefficient of Corollary 3.5 is wrong** [ADW21, Corollary 3.5, p. 14]: the
printed `β̃_k^m = (−1)^m Γ(m + 1)Γ(2m + 2)Γ(k + m + 1)Γ(2k + 4m + 1)/(2(k + 2m)(2k + 2m + 1)²
Γ(k + 2m + 1)Γ(2k + 2m + 1))` is the true one divided by `2(k + 2m)(2k + 4m + 1)²`; the printed
formula fails in dimension `2m + 3` for every `m ≥ 1` (at `k = 0`, `x = y = 0`). -/
theorem not_forall_laplacianXY_iterate_solidZonal_half_printed {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 3) :
    ¬ ∀ (k : ℕ) (x y : E), (laplacianXY^[m] (solidZonal (1 / 2) (k + 2 * m))) x y =
      (-1) ^ m * Real.Gamma (m + 1) * Real.Gamma (2 * m + 2) * Real.Gamma (k + m + 1) *
          Real.Gamma (2 * k + 4 * m + 1) /
        (2 * (k + 2 * m) * (2 * k + 2 * m + 1) ^ 2 * Real.Gamma (k + 2 * m + 1) *
          Real.Gamma (2 * k + 2 * m + 1)) * solidZonal (1 / 2 + m) k x y := by
  intro h
  have h0 := h 0 0 0
  rw [laplacianXY_iterate_solidZonal_half hN] at h0
  have hZ : solidZonal (1 / 2 + m) 0 (0 : E) 0 = 1 := by
    have : (2 : ℝ)⁻¹ + m ≠ 0 := by positivity
    simp [solidZonal, solidGegenbauer, this]
  simp only [hZ, mul_one, Nat.cast_zero, mul_zero, zero_add] at h0
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < m + 1)).ne'
  have h2 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 2 * m + 2)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 4 * m + 1)).ne'
  have h4 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 2 * m + 1)).ne'
  have h5 : (2 * (m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  have h6 : (2 : ℝ) * (2 * m) ≠ 0 := by positivity
  have h7 : ((-1 : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp at h0
  nlinarith

/-! ## Corollary 3.6 -/

/-- The coefficient of Corollary 3.6: `α̂_m (c^{2m+2}_{m,m,k})² = β̂_k^m (k + m)/m`. -/
private theorem two_mul_solidChebyshev_coeff_eq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (-1) ^ m * Real.Gamma m * Real.Gamma (k + m + 1) / Real.Gamma (k + 2 * m) *
        laplacianNormSqPowCoeff (2 * m + 2) k m m ^ 2 =
      (-1) ^ m * 4 ^ (2 * m) * (k + 2 * m) * Real.Gamma (m + 1) ^ 3 * Real.Gamma (k + 2 * m + 1) /
          ((k + m) * Real.Gamma (k + m + 1)) * (((k : ℝ) + m) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [laplacianNormSqPowCoeff_of_le (by positivity) k le_rfl, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, div_one,
    show (k : ℝ) + m + (2 * m + 2) / 2 = k + 2 * m + 1 by ring,
    show (k : ℝ) + m - m + (2 * m + 2) / 2 = k + m + 1 by ring,
    ← Gamma_natCast_add_one, Real.Gamma_add_one hm'.ne',
    Real.Gamma_add_one (by positivity : (k : ℝ) + 2 * m ≠ 0)]
  have h1 := (Real.Gamma_pos_of_pos hm').ne'
  have h2 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + 2 * m)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + m + 1)).ne'
  have h4 : (k : ℝ) + m ≠ 0 := by positivity
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- `2(|x||y|)^p T_p(w)` as a polynomial evaluation, `Z_p^0` of (1.14). -/
private theorem two_mul_solidChebyshev_eq (p : ℕ) (x y : E) :
    2 * solidChebyshev p x y = (2 * Chebyshev.T ℝ (p : ℤ)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
      (‖x‖ * ‖y‖) ^ p := by
  rw [solidChebyshev, eval_mul, eval_ofNat]
  ring

/-- **Corollary 3.6** [ADW21, Corollary 3.6 and (3.2), p. 14]: in dimension `N = 2m + 2`,
`m ≥ 1`, `(Δ_y Δ_x)^m Z_{k+2m}^0 = β̂_k^m Z_k^m`, `Z_p^0 = 2T_p(w)(|x||y|)^p`, with
`β̂_k^m = (−1)^m 4^{2m} (k + 2m) Γ(m + 1)³ Γ(k + 2m + 1)/((k + m) Γ(k + m + 1))`. -/
theorem laplacianXY_iterate_two_mul_solidChebyshev {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 2) (k : ℕ) (x y : E) :
    (laplacianXY^[m] (fun x y => 2 * solidChebyshev (k + 2 * m) x y)) x y =
      (-1) ^ m * 4 ^ (2 * m) * (k + 2 * m) * Real.Gamma (m + 1) ^ 3 * Real.Gamma (k + 2 * m + 1) /
          ((k + m) * Real.Gamma (k + m + 1)) * solidZonal m k x y := by
  have hN' : (Module.finrank ℝ E : ℝ) = 2 * (m : ℝ) + 2 := by rw [hN]; push_cast; ring
  obtain ⟨α, hα, hαm⟩ := exists_two_mul_chebyshev_T_eq_sum k hm
  have h := laplacianXY_iterate_eval_mul_pow hα hN' 1 x y
  rw [show (fun x y : E => 2 * solidChebyshev (k + 2 * m) x y) = fun x y : E =>
      1 * ((2 * Chebyshev.T ℝ ((k + 2 * m : ℕ) : ℤ)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        (‖x‖ * ‖y‖) ^ (k + 2 * m)) from funext₂ fun x y => by
      rw [two_mul_solidChebyshev_eq, one_mul], h, hαm, hN', two_mul_solidChebyshev_coeff_eq hm,
    solidZonal]
  ring

/-- **Corollary 3.6 for `Z_p^0/2`**: in dimension `N = 2m + 2`, `m ≥ 1`,
`(Δ_y Δ_x)^m [(|x||y|)^{k+2m} T_{k+2m}(w)] = ½ β̂_k^m Z_k^m`, the form used for
[ADW21, Theorem 4.5, (4.5), p. 18]. -/
theorem laplacianXY_iterate_solidChebyshev {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 2) (k : ℕ) (x y : E) :
    (laplacianXY^[m] (fun x y => solidChebyshev (k + 2 * m) x y)) x y =
      1 / 2 * ((-1) ^ m * 4 ^ (2 * m) * (k + 2 * m) * Real.Gamma (m + 1) ^ 3 *
        Real.Gamma (k + 2 * m + 1) / ((k + m) * Real.Gamma (k + m + 1))) * solidZonal m k x y := by
  have hN' : (Module.finrank ℝ E : ℝ) = 2 * (m : ℝ) + 2 := by rw [hN]; push_cast; ring
  obtain ⟨α, hα, hαm⟩ := exists_two_mul_chebyshev_T_eq_sum k hm
  have h := laplacianXY_iterate_eval_mul_pow hα hN' (1 / 2) x y
  rw [show (fun x y : E => solidChebyshev (k + 2 * m) x y) = fun x y : E =>
      1 / 2 * ((2 * Chebyshev.T ℝ ((k + 2 * m : ℕ) : ℤ)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        (‖x‖ * ‖y‖) ^ (k + 2 * m)) from funext₂ fun x y => by
      rw [← two_mul_solidChebyshev_eq]; ring, h, hαm, hN', two_mul_solidChebyshev_coeff_eq hm,
    solidZonal]
  ring

/-! ## Remark 3.7: `Δ_x^m` alone at `|y| = 1` -/

/-- **Remark 3.7, first formula** [ADW21, Remark 3.7, p. 14]: for `λ > 0`, `N = 2(λ + m) + 2`
and `|y| = 1`, `Δ_x^m [|x|^{k+2m} C_{k+2m}^λ(w)] = (−1)^m 4^m Γ(λ + m)/Γ(λ) Γ(m + 1)
|x|ᵏ C_k^{λ+m}(w)`. -/
theorem laplacian_iterate_solidGegenbauer {μ : ℝ} (hμ : 0 < μ) {m : ℕ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * (μ + m) + 2) (k : ℕ) {y : E} (hy : ‖y‖ = 1) (x : E) :
    (laplacian^[m] (fun x => solidGegenbauer μ (k + 2 * m) x y)) x =
      (-1) ^ m * 4 ^ m * Real.Gamma (μ + m) / Real.Gamma μ * Real.Gamma (m + 1) *
        solidGegenbauer (μ + m) k x y := by
  obtain ⟨α, hα, hαm⟩ := exists_gegenbauerPolynomial_eq_sum_add_nat hμ k m
  have h := laplacian_iterate_eval_mul_pow hα hN 1 x y
  simp only [one_mul] at h
  rw [show (fun x => solidGegenbauer μ (k + 2 * m) x y) = fun x =>
      (gegenbauerPolynomial μ (k + 2 * m)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        (‖x‖ * ‖y‖) ^ (k + 2 * m) from rfl, h, hαm, hN, hy,
    laplacianNormSqPowCoeff_of_le (by positivity) k le_rfl, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, div_one,
    show (k : ℝ) + m + (2 * (μ + m) + 2) / 2 = μ + k + 2 * m + 1 by ring,
    show (k : ℝ) + m - m + (2 * (μ + m) + 2) / 2 = μ + k + m + 1 by ring,
    Gamma_natCast_add_one]
  have h1 := (Real.Gamma_pos_of_pos hμ).ne'
  have h2 := (Real.Gamma_pos_of_pos (by positivity : 0 < μ + k + m + 1)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by positivity : 0 < μ + k + 2 * m + 1)).ne'
  field_simp
  ring

/-- **Remark 3.7, second formula** [ADW21, Remark 3.7, p. 14]: in dimension `N = 2m + 3`, for
`|y| = 1`, `Δ_x^m Z_{k+2m}^{1/2}(·, y) = (−1)^m (2k + 4m + 1)/(2k + 2m + 1) Γ(2m + 2)
Z_k^{1/2+m}(·, y)`. -/
theorem laplacian_iterate_solidZonal_half {m : ℕ} (hN : Module.finrank ℝ E = 2 * m + 3)
    (k : ℕ) {y : E} (hy : ‖y‖ = 1) (x : E) :
    (laplacian^[m] (fun x => solidZonal (1 / 2) (k + 2 * m) x y)) x =
      (-1) ^ m * ((2 * k + 4 * m + 1) / (2 * k + 2 * m + 1)) * Real.Gamma (2 * m + 2) *
        solidZonal (1 / 2 + m) k x y := by
  have hN' : (Module.finrank ℝ E : ℝ) = 2 * (1 / 2 + m) + 2 := by rw [hN]; push_cast; ring
  obtain ⟨α, hα, hαm⟩ :=
    exists_gegenbauerPolynomial_eq_sum_add_nat (by norm_num : (0 : ℝ) < 1 / 2) k m
  have h := laplacian_iterate_eval_mul_pow hα hN' ((((k + 2 * m : ℕ) : ℝ) + 1 / 2) / (1 / 2)) x y
  rw [show (fun x => solidZonal (1 / 2) (k + 2 * m) x y) = fun x =>
      (((k + 2 * m : ℕ) : ℝ) + 1 / 2) / (1 / 2) *
        ((gegenbauerPolynomial (1 / 2) (k + 2 * m)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (‖x‖ * ‖y‖) ^ (k + 2 * m)) from rfl, h, hαm, hN', hy, solidZonal,
    laplacianNormSqPowCoeff_of_le (by positivity) k le_rfl, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, div_one,
    show (k : ℝ) + m + (2 * (1 / 2 + m) + 2) / 2 = ((k + 2 * m + 1 : ℕ) : ℝ) + 1 / 2 by
      push_cast; ring,
    show (k : ℝ) + m - m + (2 * (1 / 2 + m) + 2) / 2 = ((k + m + 1 : ℕ) : ℝ) + 1 / 2 by
      push_cast; ring,
    show (1 / 2 : ℝ) + k + m + 1 = ((k + m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    show (1 / 2 : ℝ) + k + 2 * m + 1 = ((k + 2 * m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    show (1 / 2 : ℝ) + m = (m : ℝ) + 1 / 2 by ring,
    show (2 : ℝ) * m + 2 = ((2 * m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Gamma_natCast_add_one,
    Gamma_nat_add_half m, Nat.factorial_succ (2 * m)]
  have hΓ1 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hA := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((k + m + 1 : ℕ) : ℝ) + 1 / 2)).ne'
  have hB := (Real.Gamma_pos_of_pos
    (by positivity : (0 : ℝ) < ((k + 2 * m + 1 : ℕ) : ℝ) + 1 / 2)).ne'
  have := Nat.factorial_pos m
  have := Nat.factorial_pos (2 * m)
  have : (2 : ℝ) * k + 2 * m + 1 ≠ 0 := by positivity
  have : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Remark 3.7, third formula** [ADW21, Remark 3.7, p. 14]: in dimension `N = 2m + 2`,
`m ≥ 1`, for `|y| = 1`, `Δ_x^m Z_{k+2m}^0(·, y) = (−1)^m 4^m (k + 2m)/(k + m) (m!)² Z_k^m(·, y)`,
`Z_p^0 = 2T_p(w)(|x||y|)^p`. -/
theorem laplacian_iterate_two_mul_solidChebyshev {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 2) (k : ℕ) {y : E} (hy : ‖y‖ = 1) (x : E) :
    (laplacian^[m] (fun x => 2 * solidChebyshev (k + 2 * m) x y)) x =
      (-1) ^ m * 4 ^ m * ((k + 2 * m) / (k + m)) * (m.factorial : ℝ) ^ 2 *
        solidZonal m k x y := by
  have hN' : (Module.finrank ℝ E : ℝ) = 2 * (m : ℝ) + 2 := by rw [hN]; push_cast; ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨α, hα, hαm⟩ := exists_two_mul_chebyshev_T_eq_sum k hm
  have h := laplacian_iterate_eval_mul_pow hα hN' 1 x y
  rw [show (fun x => 2 * solidChebyshev (k + 2 * m) x y) = fun x =>
      1 * ((2 * Chebyshev.T ℝ ((k + 2 * m : ℕ) : ℤ)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        (‖x‖ * ‖y‖) ^ (k + 2 * m)) from funext fun x => by
      rw [two_mul_solidChebyshev_eq, one_mul], h, hαm, hN', hy, solidZonal,
    laplacianNormSqPowCoeff_of_le (by positivity) k le_rfl, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, div_one,
    show (k : ℝ) + m + (2 * m + 2) / 2 = k + 2 * m + 1 by ring,
    show (k : ℝ) + m - m + (2 * m + 2) / 2 = k + m + 1 by ring,
    Real.Gamma_add_one (by positivity : (k : ℝ) + 2 * m ≠ 0), ← Gamma_natCast_add_one,
    Real.Gamma_add_one hm'.ne']
  have h1 := (Real.Gamma_pos_of_pos hm').ne'
  have h2 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + 2 * m)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + m + 1)).ne'
  have h4 : (k : ℝ) + m ≠ 0 := by positivity
  field_simp
  ring

/-- **Remark 3.7, third formula, for `Z_p^0/2`**: in dimension `N = 2m + 2`, `m ≥ 1`, `|y| = 1`,
`Δ_x^m [(|x||y|)^{k+2m} T_{k+2m}(w)] = ½ (−1)^m 4^m (k + 2m)/(k + m) (m!)² Z_k^m(·, y)`, the form
used for [ADW21, Remark 4.6, p. 18]. -/
theorem laplacian_iterate_solidChebyshev {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 2) (k : ℕ) {y : E} (hy : ‖y‖ = 1) (x : E) :
    (laplacian^[m] (fun x => solidChebyshev (k + 2 * m) x y)) x =
      1 / 2 * ((-1) ^ m * 4 ^ m * ((k + 2 * m) / (k + m)) * (m.factorial : ℝ) ^ 2) *
        solidZonal m k x y := by
  have hN' : (Module.finrank ℝ E : ℝ) = 2 * (m : ℝ) + 2 := by rw [hN]; push_cast; ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨α, hα, hαm⟩ := exists_two_mul_chebyshev_T_eq_sum k hm
  have h := laplacian_iterate_eval_mul_pow hα hN' (1 / 2) x y
  rw [show (fun x => solidChebyshev (k + 2 * m) x y) = fun x =>
      1 / 2 * ((2 * Chebyshev.T ℝ ((k + 2 * m : ℕ) : ℤ)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        (‖x‖ * ‖y‖) ^ (k + 2 * m)) from funext fun x => by
      rw [← two_mul_solidChebyshev_eq]; ring, h, hαm, hN', hy, solidZonal,
    laplacianNormSqPowCoeff_of_le (by positivity) k le_rfl, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, div_one,
    show (k : ℝ) + m + (2 * m + 2) / 2 = k + 2 * m + 1 by ring,
    show (k : ℝ) + m - m + (2 * m + 2) / 2 = k + m + 1 by ring,
    Real.Gamma_add_one (by positivity : (k : ℝ) + 2 * m ≠ 0), ← Gamma_natCast_add_one,
    Real.Gamma_add_one hm'.ne']
  have h1 := (Real.Gamma_pos_of_pos hm').ne'
  have h2 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + 2 * m)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + m + 1)).ne'
  have h4 : (k : ℝ) + m ≠ 0 := by positivity
  field_simp
  ring

end ClassicalAnalysis

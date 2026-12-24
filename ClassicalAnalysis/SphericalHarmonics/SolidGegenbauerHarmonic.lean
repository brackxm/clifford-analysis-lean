/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.SolidGegenbauer
public import ClassicalAnalysis.PotentialTheory.PolyharmonicOperators

/-!
# Harmonicity of the solid Gegenbauer functions, and `Δʲ(|x|^{2ℓ} H_k)`

On a finite-dimensional real inner product space `E` of dimension `N`:

* `laplacian_normSq_pow` — `Δ |x|^{2β} = 2β(2β + N − 2)|x|^{2β−2}`;
* `laplacian_weightedHomogenization_add_two` — for `f ∈ ℝ[X]`, the Laplacian in `x` of
  `H_{n+2} f(⟨x, y⟩, |x|²|y|²)` is `|y|² H_n(L f)(⟨x, y⟩, |x|²|y|²)` with the Gegenbauer operator
  `L f = (1 − t²) f'' − (N − 1) t f' + (n + 2)(n + N) f`;
* `laplacian_solidGegenbauer_left`, `laplacian_solidGegenbauer_right` — in dimension
  `N = 2ν + 2`, `(|x||y|)ⁿ C_n^ν(w)` is harmonic in `x` and in `y` [ADW21, proof of Theorem 3.4,
  p. 13]; with `solidGegenbauer_comm`, `solidGegenbauer_smul_left`, `contDiff_solidGegenbauer_left`;
* `laplacianNormSqPowCoeff` — the coefficient `c^N_{j,ℓ,k}` of [ADW21, Lemma 3.3, p. 13], as the
  product `∏_{i<j} 2(ℓ − i)(2k + 2(ℓ − i) + N − 2)`, with its closed forms
  `laplacianNormSqPowCoeff_of_lt` (`0` for `j > ℓ`) and `laplacianNormSqPowCoeff_of_le`
  (`4ʲ ℓ!/(ℓ − j)! Γ(k + ℓ + N/2)/Γ(k + ℓ − j + N/2)` for `j ≤ ℓ`);
* `laplacian_iterate_normSq_pow_mul` — **Lemma 3.3** [ADW21, Lemma 3.3, p. 13]: for `H` harmonic
  and homogeneous of degree `k`, `Δʲ(|x|^{2ℓ} H) = c^N_{j,ℓ,k} |x|^{2ℓ−2j} H`;
  `laplacian_iterate_sum_normSq_pow_mul` — the same for finite sums.

## Departures

Lemma 3.3 is stated for every `C²` function `H` that is harmonic and homogeneous of degree `k`
(`H(tx) = tᵏ H(x)` for all real `t`), which are the spherical harmonics of degree `k` of the
source. The closed form of `c^N_{j,ℓ,k}` for `j ≤ ℓ` assumes `N > 0` (at `N = k = ℓ = j = 0` the
quotient `Γ(0)/Γ(0)` is `0` in Mathlib).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace Polynomial Finset

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Laplacians of `⟨x, y⟩^α |x|^{2β}` -/

/-- `Δ(c f) = c Δf`. -/
private theorem laplacian_const_mul_apply (c : ℝ) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : Δ (fun z => c * f z) x = c * Δ f x :=
  laplacian_smul c hf

omit [FiniteDimensional ℝ E] in
/-- The derivative of `|x|^{2β}`. -/
theorem hasFDerivAt_normSq_pow (β : ℕ) (x : E) :
    HasFDerivAt (fun z : E => (‖z‖ ^ 2) ^ β)
      ((2 * (β : ℝ) * (‖x‖ ^ 2) ^ (β - 1)) • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.pow β
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  ring

/-- **`Δ |x|^{2β} = 2β(2β + N − 2)|x|^{2β−2}`**, `N = dim E`. -/
theorem laplacian_normSq_pow (β : ℕ) (x : E) :
    Δ (fun z : E => (‖z‖ ^ 2) ^ β) x =
      2 * β * (2 * β + Module.finrank ℝ E - 2) * (‖x‖ ^ 2) ^ (β - 1) := by
  induction β with
  | zero => simp
  | succ β ih =>
    have hu : ContDiffAt ℝ 2 (fun z : E => (‖z‖ ^ 2) ^ β) x :=
      ((contDiff_norm_sq ℝ).pow β).contDiffAt
    rw [show (fun z : E => (‖z‖ ^ 2) ^ (β + 1)) = fun z => ‖z‖ ^ 2 * (‖z‖ ^ 2) ^ β from
      funext fun z => pow_succ' _ _, laplacian_normSq_mul hu, ih,
      (hasFDerivAt_normSq_pow β x).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, Nat.add_sub_cancel]
    rcases β with _ | β
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

/-- **`Δ(⟨x, y⟩^α |x|^{2β}) = α(α − 1)|y|² ⟨x, y⟩^{α−2}|x|^{2β}
+ β(4α + 4β + 2N − 4)⟨x, y⟩^α |x|^{2β−2}`**. -/
theorem laplacian_inner_pow_mul_normSq_pow (y : E) (α β : ℕ) (x : E) :
    Δ (fun z => inner ℝ z y ^ α * (‖z‖ ^ 2) ^ β) x =
      (α : ℝ) * ((α : ℝ) - 1) * ‖y‖ ^ 2 * inner ℝ x y ^ (α - 2) * (‖x‖ ^ 2) ^ β +
        (β : ℝ) * (4 * α + 4 * β + 2 * Module.finrank ℝ E - 4) * inner ℝ x y ^ α *
          (‖x‖ ^ 2) ^ (β - 1) := by
  have hφ : ContDiffAt ℝ 2 (fun z => inner ℝ y z ^ α) x :=
    ((innerSL ℝ y).contDiff.pow α).contDiffAt
  have hu : ContDiffAt ℝ 2 (fun z : E => (‖z‖ ^ 2) ^ β) x :=
    ((contDiff_norm_sq ℝ).pow β).contDiffAt
  rw [show (fun z => inner ℝ z y ^ α * (‖z‖ ^ 2) ^ β) =
      fun z => inner ℝ y z ^ α * (‖z‖ ^ 2) ^ β from funext fun z => by rw [real_inner_comm],
    laplacian_mul (stdOrthonormalBasis ℝ E) hφ hu, laplacian_inner_pow y α x,
    laplacian_normSq_pow β x, (hasFDerivAt_inner_pow y α x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  rw [sum_inner_mul_apply, (hasFDerivAt_normSq_pow β x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_comm x y]
  rcases α with _ | _ | α
  · simp
    ring
  · simp
    ring
  · simp only [Nat.add_sub_cancel, show α + 1 + 1 - 2 = α by omega, pow_succ]
    push_cast
    ring

/-! ## The Laplacian of the homogenized polynomials -/

/-- **The Laplacian of `H_{n+2} f(⟨x, y⟩, |x|²|y|²)` in `x`**: `|y|² H_n(L f)` with
`L f = (1 − t²) f'' − (N − 1) t f' + (n + 2)(n + N) f`. -/
theorem laplacian_weightedHomogenization_add_two (f : ℝ[X]) (n : ℕ) (x y : E) :
    Δ (fun z => weightedHomogenization (n + 2) f (inner ℝ z y) (‖z‖ ^ 2 * ‖y‖ ^ 2)) x =
      ‖y‖ ^ 2 * weightedHomogenization n ((1 - X ^ 2) * derivative (derivative f) -
          C ((Module.finrank ℝ E : ℝ) - 1) * X * derivative f +
          C (((n : ℝ) + 2) * (n + Module.finrank ℝ E)) * f) (inner ℝ x y) (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ) with hN
  set b : ℝ := ‖y‖ ^ 2
  have hfun : (fun z => weightedHomogenization (n + 2) f (inner ℝ z y) (‖z‖ ^ 2 * b)) =
      fun z => ∑ j ∈ range (n / 2 + 1 + 1), (f.coeff (n + 2 - 2 * j) * b ^ j) *
        (inner ℝ z y ^ (n + 2 - 2 * j) * (‖z‖ ^ 2) ^ j) := by
    funext z
    rw [weightedHomogenization, show (n + 2) / 2 + 1 = n / 2 + 1 + 1 by omega]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  have hg : ∀ a j : ℕ, ContDiff ℝ 2 (fun z : E => inner ℝ z y ^ a * (‖z‖ ^ 2) ^ j) :=
    fun a j => ((contDiff_id.inner ℝ contDiff_const).pow a).mul ((contDiff_norm_sq ℝ).pow j)
  set T1 : ℕ → ℝ := fun j => f.coeff (n + 2 - 2 * j) * b ^ j *
    (((n + 2 - 2 * j : ℕ) : ℝ) * (((n + 2 - 2 * j : ℕ) : ℝ) - 1) * b *
      inner ℝ x y ^ (n + 2 - 2 * j - 2) * (‖x‖ ^ 2) ^ j)
  set T2 : ℕ → ℝ := fun j => f.coeff (n + 2 - 2 * j) * b ^ j *
    ((j : ℝ) * (4 * ((n + 2 - 2 * j : ℕ) : ℝ) + 4 * j + 2 * N - 4) *
      inner ℝ x y ^ (n + 2 - 2 * j) * (‖x‖ ^ 2) ^ (j - 1))
  have hterm : ∀ j, Δ (fun z => (f.coeff (n + 2 - 2 * j) * b ^ j) *
      (inner ℝ z y ^ (n + 2 - 2 * j) * (‖z‖ ^ 2) ^ j)) x = T1 j + T2 j := fun j => by
    rw [laplacian_const_mul_apply _ (hg _ j).contDiffAt, laplacian_inner_pow_mul_normSq_pow]
    simp only [T1, T2]
    ring
  rw [hfun, laplacian_finsetSum _ fun j _ => (contDiff_const.mul (hg _ j)).contDiffAt,
    sum_congr rfl fun j _ => hterm j, sum_add_distrib, sum_range_succ T1 (n / 2 + 1),
    sum_range_succ' T2 (n / 2 + 1)]
  have hT1 : T1 (n / 2 + 1) = 0 := by
    simp only [T1]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show n + 2 - 2 * (n / 2 + 1) = 0 by omega]
      simp
    · rw [show n + 2 - 2 * (n / 2 + 1) = 1 by omega]
      simp
  have hT2 : T2 0 = 0 := by simp [T2]
  rw [hT1, hT2, add_zero, add_zero, ← sum_add_distrib, weightedHomogenization, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * i + d := ⟨n - 2 * i, by omega⟩
  rw [coeff_gegenbauerOperator]
  simp only [T1, T2, show 2 * i + d + 2 - 2 * i = d + 2 by omega,
    show 2 * i + d + 2 - 2 * (i + 1) = d by omega, show 2 * i + d - 2 * i = d by omega,
    show d + 2 - 2 = d by omega, Nat.add_sub_cancel]
  push_cast
  ring

/-! ## The solid Gegenbauer functions: symmetry, homogeneity, smoothness, harmonicity -/

omit [FiniteDimensional ℝ E] in
/-- `(|x||y|)ᵏ C_k^μ(w)` is symmetric in `x` and `y`. -/
theorem solidGegenbauer_comm (μ : ℝ) (k : ℕ) (x y : E) :
    solidGegenbauer μ k x y = solidGegenbauer μ k y x := by
  rw [solidGegenbauer, solidGegenbauer, real_inner_comm, mul_comm ‖x‖]

omit [FiniteDimensional ℝ E] in
/-- `(|x||y|)ᵏ C_k^μ(w)` is homogeneous of degree `k` in `x`, for every real factor. -/
theorem solidGegenbauer_smul_left (μ : ℝ) (k : ℕ) (t : ℝ) (x y : E) :
    solidGegenbauer μ k (t • x) y = t ^ k * solidGegenbauer μ k x y := by
  rw [solidGegenbauer_eq_weightedHomogenization, solidGegenbauer_eq_weightedHomogenization,
    real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc,
    weightedHomogenization_mul_mul_sq]

omit [FiniteDimensional ℝ E] in
/-- `x ↦ (|x||y|)ᵏ C_k^μ(w)` is smooth (a polynomial). -/
theorem contDiff_solidGegenbauer_left (μ : ℝ) (k : ℕ) (y : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => solidGegenbauer μ k x y) := by
  simp_rw [solidGegenbauer_eq_weightedHomogenization]
  unfold weightedHomogenization
  exact ContDiff.sum fun j _ =>
    (contDiff_const.mul ((contDiff_id.inner ℝ contDiff_const).pow _)).mul
      (((contDiff_norm_sq ℝ).mul contDiff_const).pow _)

/-- **Harmonicity in `x`** [ADW21, proof of Theorem 3.4, p. 13]: in dimension `N = 2ν + 2`,
`x ↦ (|x||y|)ⁿ C_n^ν(w)` is harmonic. -/
theorem laplacian_solidGegenbauer_left {ν : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * ν + 2) (n : ℕ) (x y : E) :
    Δ (fun z => solidGegenbauer ν n z y) x = 0 := by
  simp_rw [solidGegenbauer_eq_weightedHomogenization]
  rcases n with _ | _ | n
  · simp [weightedHomogenization]
  · have h := laplacian_inner_pow_mul_normSq_pow y 1 0 x
    simp only [weightedHomogenization, Nat.reduceDiv, zero_add, range_one, sum_singleton,
      mul_zero, Nat.sub_zero, pow_one, pow_zero, mul_one]
    rw [laplacian_const_mul_apply _ (show ContDiffAt ℝ 2 (fun z : E => inner ℝ z y) x from
      (contDiff_id.inner ℝ contDiff_const).contDiffAt)]
    simp only [pow_one, pow_zero, mul_one] at h
    rw [h]
    simp
  · rw [laplacian_weightedHomogenization_add_two]
    have hL := gegenbauerPolynomial_differentialEquation ν (n + 2)
    rw [show (Module.finrank ℝ E : ℝ) - 1 = 2 * ν + 1 by rw [hN]; ring,
      show ((n : ℝ) + 2) * (n + Module.finrank ℝ E) = ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) + 2 * ν) by
        rw [hN]; push_cast; ring, hL, weightedHomogenization_zero, mul_zero]

/-- **Harmonicity in `y`**: in dimension `N = 2ν + 2`, `y ↦ (|x||y|)ⁿ C_n^ν(w)` is harmonic. -/
theorem laplacian_solidGegenbauer_right {ν : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * ν + 2) (n : ℕ) (x y : E) :
    Δ (fun z => solidGegenbauer ν n x z) y = 0 := by
  simp_rw [solidGegenbauer_comm ν n x]
  exact laplacian_solidGegenbauer_left hN n y x

/-! ## Lemma 3.3: `Δʲ(|x|^{2ℓ} H_k)` -/

/-- **The coefficient `c^N_{j,ℓ,k}` of [ADW21, Lemma 3.3, p. 13]**:
`∏_{i<j} 2(ℓ − i)(2k + 2(ℓ − i) + N − 2)`; it vanishes for `j > ℓ`
(`laplacianNormSqPowCoeff_of_lt`) and is `4ʲ ℓ!/(ℓ − j)! Γ(k + ℓ + N/2)/Γ(k + ℓ − j + N/2)` for
`j ≤ ℓ` (`laplacianNormSqPowCoeff_of_le`). -/
def laplacianNormSqPowCoeff (N : ℝ) (k j ℓ : ℕ) : ℝ :=
  ∏ i ∈ range j, 2 * ((ℓ : ℝ) - i) * (2 * k + 2 * ((ℓ : ℝ) - i) + N - 2)

@[simp]
theorem laplacianNormSqPowCoeff_zero (N : ℝ) (k ℓ : ℕ) : laplacianNormSqPowCoeff N k 0 ℓ = 1 := by
  simp [laplacianNormSqPowCoeff]

/-- `c^N_{j,ℓ,k} = 0` for `j > ℓ`. -/
theorem laplacianNormSqPowCoeff_of_lt (N : ℝ) (k : ℕ) {j ℓ : ℕ} (h : ℓ < j) :
    laplacianNormSqPowCoeff N k j ℓ = 0 :=
  prod_eq_zero (mem_range.mpr h) (by simp)

/-- One more step: `c^N_{j+1,ℓ,k} = c^N_{j,ℓ,k} · 2(ℓ − j)(2k + 2(ℓ − j) + N − 2)`, with the
natural subtraction `ℓ − j` (both sides vanish for `j ≥ ℓ`). -/
theorem laplacianNormSqPowCoeff_succ (N : ℝ) (k j ℓ : ℕ) :
    laplacianNormSqPowCoeff N k (j + 1) ℓ = laplacianNormSqPowCoeff N k j ℓ *
      (2 * ((ℓ - j : ℕ) : ℝ) * (2 * k + 2 * ((ℓ - j : ℕ) : ℝ) + N - 2)) := by
  rw [laplacianNormSqPowCoeff, prod_range_succ, ← laplacianNormSqPowCoeff]
  rcases le_or_gt j ℓ with h | h
  · rw [Nat.cast_sub h]
  · rw [laplacianNormSqPowCoeff_of_lt N k h, Nat.sub_eq_zero_of_le h.le]
    simp

/-- The closed form with `ℓ = j + d`. -/
private theorem laplacianNormSqPowCoeff_add {N : ℝ} (hN : 0 < N) (k : ℕ) :
    ∀ j d : ℕ, laplacianNormSqPowCoeff N k j (j + d) =
      4 ^ j * ((j + d).factorial : ℝ) / (d.factorial : ℝ) *
        Real.Gamma (k + (j + d : ℕ) + N / 2) / Real.Gamma (k + d + N / 2)
  | 0, d => by
    have : Real.Gamma (k + d + N / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    simp only [laplacianNormSqPowCoeff_zero, pow_zero, zero_add, one_mul]
    field_simp
  | j + 1, d => by
    rw [laplacianNormSqPowCoeff_succ, show j + 1 + d = j + (d + 1) by ring,
      laplacianNormSqPowCoeff_add hN k j (d + 1), show j + (d + 1) - j = d + 1 by omega]
    have h1 : Real.Gamma (k + ((d + 1 : ℕ) : ℝ) + N / 2) =
        (k + d + N / 2) * Real.Gamma (k + d + N / 2) := by
      rw [show (k : ℝ) + ((d + 1 : ℕ) : ℝ) + N / 2 = (k + d + N / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have h2 : Real.Gamma (k + d + N / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [h1, Nat.factorial_succ d]
    have : (d.factorial : ℝ) ≠ 0 := by positivity
    have : (k : ℝ) + d + N / 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **The closed form of `c^N_{j,ℓ,k}`** [ADW21, Lemma 3.3, p. 13], `N > 0`, `j ≤ ℓ`:
`4ʲ ℓ!/(ℓ − j)! Γ(k + ℓ + N/2)/Γ(k + ℓ − j + N/2)`. -/
theorem laplacianNormSqPowCoeff_of_le {N : ℝ} (hN : 0 < N) (k : ℕ) {j ℓ : ℕ} (h : j ≤ ℓ) :
    laplacianNormSqPowCoeff N k j ℓ =
      4 ^ j * (ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ) *
        Real.Gamma (k + ℓ + N / 2) / Real.Gamma (k + ℓ - j + N / 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = j + d := ⟨ℓ - j, by omega⟩
  rw [laplacianNormSqPowCoeff_add hN, Nat.add_sub_cancel_left]
  push_cast
  rw [show (k : ℝ) + (j + d) - j + N / 2 = k + d + N / 2 by ring]

omit [FiniteDimensional ℝ E] in
/-- Euler's identity `DH(x)x = k H(x)` for `H` homogeneous of degree `k`. -/
private theorem fderiv_apply_self_of_homogeneous {H : E → ℝ} {k : ℕ} {x : E}
    (hH : DifferentiableAt ℝ H x) (hhom : ∀ t : ℝ, H (t • x) = t ^ k * H x) :
    fderiv ℝ H x x = k * H x := by
  have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => H (t • x)) (fderiv ℝ H x x) 1 := by
    have hH' : HasFDerivAt H (fderiv ℝ H x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact hH.hasFDerivAt
    exact hH'.comp_hasDerivAt 1 hl
  simp only [hhom] at h1
  have h2 : HasDerivAt (fun t : ℝ => t ^ k * H x) ((k : ℝ) * 1 ^ (k - 1) * H x) 1 := by
    simpa using (hasDerivAt_pow k (1 : ℝ)).mul_const (H x)
  rw [h1.unique h2, one_pow, mul_one]

/-- **One step of Lemma 3.3**: for `H` harmonic and homogeneous of degree `k`,
`Δ(c|x|^{2ℓ} H) = c · 2ℓ(2k + 2ℓ + N − 2) |x|^{2ℓ−2} H`. -/
theorem laplacian_const_mul_normSq_pow_mul {H : E → ℝ} {k : ℕ} (hH : ContDiff ℝ 2 H)
    (hΔ : ∀ x, Δ H x = 0) (hhom : ∀ (t : ℝ) x, H (t • x) = t ^ k * H x) (c : ℝ) (ℓ : ℕ) :
    Δ (fun z => c * ((‖z‖ ^ 2) ^ ℓ * H z)) = fun z =>
      c * (2 * ℓ * (2 * k + 2 * ℓ + Module.finrank ℝ E - 2)) * ((‖z‖ ^ 2) ^ (ℓ - 1) * H z) := by
  funext x
  have hφ : ContDiffAt ℝ 2 (fun z : E => (‖z‖ ^ 2) ^ ℓ) x :=
    ((contDiff_norm_sq ℝ).pow ℓ).contDiffAt
  rw [laplacian_const_mul_apply _ (hφ.mul hH.contDiffAt),
    laplacian_mul (stdOrthonormalBasis ℝ E) hφ hH.contDiffAt, hΔ, laplacian_normSq_pow,
    (hasFDerivAt_normSq_pow ℓ x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [sum_inner_mul_apply, fderiv_apply_self_of_homogeneous (hH.differentiable (by norm_num) x)
    (fun t => hhom t x)]
  ring

/-- **Lemma 3.3 for finite sums**: for `Hᵢ` harmonic and homogeneous of degree `nᵢ`,
`Δʳ ∑ᵢ cᵢ |x|^{2ℓᵢ} Hᵢ = ∑ᵢ cᵢ c^N_{r,ℓᵢ,nᵢ} |x|^{2ℓᵢ−2r} Hᵢ`. -/
theorem laplacian_iterate_sum_normSq_pow_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (ℓ n : ι → ℕ) (H : ι → E → ℝ) (hH : ∀ i, ContDiff ℝ 2 (H i)) (hΔ : ∀ i x, Δ (H i) x = 0)
    (hhom : ∀ i (t : ℝ) x, H i (t • x) = t ^ n i * H i x) (r : ℕ) :
    laplacian^[r] (fun z => ∑ i ∈ s, c i * ((‖z‖ ^ 2) ^ ℓ i * H i z)) = fun z =>
      ∑ i ∈ s, c i * laplacianNormSqPowCoeff (Module.finrank ℝ E) (n i) r (ℓ i) *
        ((‖z‖ ^ 2) ^ (ℓ i - r) * H i z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    have hcd : ∀ i, ContDiff ℝ 2 (fun z => c i *
        laplacianNormSqPowCoeff (Module.finrank ℝ E) (n i) r (ℓ i) *
          ((‖z‖ ^ 2) ^ (ℓ i - r) * H i z)) := fun i =>
      contDiff_const.mul (((contDiff_norm_sq ℝ).pow _).mul (hH i))
    rw [laplacian_finsetSum (f := fun i z => c i *
        laplacianNormSqPowCoeff (Module.finrank ℝ E) (n i) r (ℓ i) *
          ((‖z‖ ^ 2) ^ (ℓ i - r) * H i z)) s fun i _ => (hcd i).contDiffAt]
    refine sum_congr rfl fun i _ => ?_
    rw [laplacian_const_mul_normSq_pow_mul (hH i) (hΔ i) (hhom i), laplacianNormSqPowCoeff_succ,
      Nat.sub_sub]
    ring

/-- **Lemma 3.3** [ADW21, Lemma 3.3, p. 13]: for `H` harmonic and homogeneous of degree `k`
(a spherical harmonic of degree `k`), `Δʲ(|x|^{2ℓ} H) = c^N_{j,ℓ,k} |x|^{2ℓ−2j} H`, with
`c^N_{j,ℓ,k} = 0` for `j > ℓ` and `4ʲ ℓ!/(ℓ − j)! Γ(k + ℓ + N/2)/Γ(k + ℓ − j + N/2)` for `j ≤ ℓ`
(`laplacianNormSqPowCoeff_of_lt`, `laplacianNormSqPowCoeff_of_le`). -/
theorem laplacian_iterate_normSq_pow_mul {H : E → ℝ} {k : ℕ} (hH : ContDiff ℝ 2 H)
    (hΔ : ∀ x, Δ H x = 0) (hhom : ∀ (t : ℝ) x, H (t • x) = t ^ k * H x) (j ℓ : ℕ) (x : E) :
    (laplacian^[j] (fun z => (‖z‖ ^ 2) ^ ℓ * H z)) x =
      laplacianNormSqPowCoeff (Module.finrank ℝ E) k j ℓ * ((‖x‖ ^ 2) ^ (ℓ - j) * H x) := by
  have h := congrFun (laplacian_iterate_sum_normSq_pow_mul {()} (fun _ => 1) (fun _ => ℓ)
    (fun _ => k) (fun _ => H) (fun _ => hH) (fun _ => hΔ) (fun _ => hhom) j) x
  simpa using h

end ClassicalAnalysis

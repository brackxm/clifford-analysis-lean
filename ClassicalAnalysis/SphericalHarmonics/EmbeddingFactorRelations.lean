/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.EmbeddingFactor

/-!
# Relations between the embedding factors `F^{(s)}_{m,j}` for neighbouring `j`

The monogenic embedding factors `X^{(s)}_{m,j} = F^{(s)}_{m,j} + (j + 1)/(m + 2j − 1)
F^{(s−1)}_{m,j+1} x̲ e_m` of [BDeSL12, (5), p. 305] combine the factors `F^{(s)}_{m,j}` of
`SphericalHarmonics/EmbeddingFactor.lean` for `j` and `j + 1`.  Their monogenicity
(`CliffordAnalysis/Polynomial/MonogenicEmbeddingFactor.lean`) rests on three scalar facts proved here,
`m = n + 1`, `c = (j + 1)/(m + 2j − 1) = (j + 1)/(n + 2j)`, and `m − 2 + 2j = n − 1 + 2j > 0`:

* `isHomogeneous_harmonicEmbeddingFactor`: `F^{(s)}_{m,j}` is homogeneous of degree `s`;
* `pderiv_harmonicEmbeddingFactor_add_two_of_ne`: for a coordinate `xᵢ` other than `x_m`,
  `∂ᵢ F^{(s+2)}_{m,j} = −c (s + 2 + j) xᵢ F^{(s)}_{m,j+1}` (and `∂ᵢ F^{(s)}_{m,j} = 0` for `s ≤ 1`):
  `F` depends on `x̲` only through `|x|²`, and `∂_{|x|²}(|x|^s C_s^μ(x_m/|x|)) = −μ |x|^{s−2}
  C_{s−2}^{μ+1}(x_m/|x|)`;
* `harmonicEmbeddingFactor_contiguous`: `(s + 2 + j)(F^{(s+1)}_{m,j} + c x_m F^{(s)}_{m,j+1})
  = c (s + 1 + n + 2j) F^{(s+1)}_{m,j+1}`, the homogenized form of the contiguous relation
  `(2μ + s) C_s^μ(t) + 2μ t C_{s−1}^{μ+1}(t) = 2μ C_s^{μ+1}(t)`.

With `|x̲|² = x₁² + ⋯ + x_{m−1}²` (`lowerRadiusSq`) and Euler's identity split at `x_m`
(`lowerRadiusSq_mul_add_of_isHomogeneous`) they give the two scalar relations that make
`∂(X^{(s+1)}_{m,j} Q)` vanish (`harmonicEmbeddingFactor_dirac_relations`).

All three are proved on the coefficients `gegenbauerCoeff μ s l` of `C_s^μ`
(`gegenbauerCoeff_succ_succ_mul`, `gegenbauerCoeff_contiguous`) and on the normalizations
(`embeddingNorm_succ_eq`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ClassicalAnalysis

open Finset MvPolynomial

/-! ### Coefficient identities -/

/-- `(l + 1) c_{l+1}(μ, s + 2) = −μ c_l(μ + 1, s)` for the coefficients of the Gegenbauer
polynomials: the `|x|²`-derivative of `|x|^{s+2} C_{s+2}^μ(x_m/|x|)`. -/
theorem gegenbauerCoeff_succ_succ_mul (μ : ℝ) (s l : ℕ) :
    ((l : ℝ) + 1) * gegenbauerCoeff μ (s + 2) (l + 1) = -μ * gegenbauerCoeff (μ + 1) s l := by
  rcases le_or_gt (2 * l) s with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, s = 2 * l + a := ⟨s - 2 * l, by omega⟩
    rw [gegenbauerCoeff_of_le (by omega), gegenbauerCoeff_of_le h,
      show 2 * l + a + 2 - (l + 1) = (l + a) + 1 by omega,
      show 2 * l + a + 2 - 2 * (l + 1) = a by omega, show 2 * l + a - l = l + a by omega,
      show 2 * l + a - 2 * l = a by omega, eval_ascPochhammer_succ_eq_mul_eval_add_one,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [gegenbauerCoeff_of_lt h, gegenbauerCoeff_of_lt (by omega)]
    ring

/-- **The contiguous relation** `(2μ + s + 1) c_l(μ, s + 1) + 2μ c_l(μ + 1, s) = 2μ c_l(μ + 1, s + 1)`
on the coefficients: `(2μ + s) C_s^μ + 2μ t C_{s−1}^{μ+1} = 2μ C_s^{μ+1}`. -/
theorem gegenbauerCoeff_contiguous (μ : ℝ) (s l : ℕ) :
    (2 * μ + s + 1) * gegenbauerCoeff μ (s + 1) l + 2 * μ * gegenbauerCoeff (μ + 1) s l =
      2 * μ * gegenbauerCoeff (μ + 1) (s + 1) l := by
  rcases le_or_gt (2 * l) s with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, s = 2 * l + a := ⟨s - 2 * l, by omega⟩
    rw [gegenbauerCoeff_of_le (by omega), gegenbauerCoeff_of_le h, gegenbauerCoeff_of_le (by omega),
      show 2 * l + a + 1 - l = (l + a) + 1 by omega,
      show 2 * l + a + 1 - 2 * l = a + 1 by omega, show 2 * l + a - l = l + a by omega,
      show 2 * l + a - 2 * l = a by omega, eval_ascPochhammer_succ_eq_mul_eval_add_one,
      ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
    · -- `2l = s + 1`
      obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
      have hs : s = 2 * p + 1 := by omega
      subst hs
      rw [gegenbauerCoeff_of_le (by omega), gegenbauerCoeff_of_lt h, gegenbauerCoeff_of_le (by omega),
        show 2 * p + 1 + 1 - (p + 1) = p + 1 by omega,
        show 2 * p + 1 + 1 - 2 * (p + 1) = 0 by omega, eval_ascPochhammer_succ_eq_mul_eval_add_one,
        ascPochhammer_succ_eval]
      push_cast
      ring
    · rw [gegenbauerCoeff_of_lt h, gegenbauerCoeff_of_lt (by omega), gegenbauerCoeff_of_lt (by omega)]
      ring

/-! ### The normalizations -/

/-- `μ_{j+1} = μ_j + 1` for the Gegenbauer index `μ_j = m/2 + j − 1`. -/
private theorem embeddingIndex_succ (n j : ℕ) : embeddingIndex n (j + 1) = embeddingIndex n j + 1 := by
  simp only [embeddingIndex]
  push_cast
  ring

/-- `2μ_j = m − 2 + 2j`. -/
private theorem two_mul_embeddingIndex (n j : ℕ) : 2 * embeddingIndex n j = (n : ℝ) - 1 + 2 * j := by
  simp only [embeddingIndex]
  ring

/-- The Pochhammer identity behind `embeddingNorm_succ_eq`. -/
private theorem pochhammer_ratio_succ {x : ℝ} (hx : 0 < x) (y : ℝ) (s : ℕ) :
    x * ((ascPochhammer ℝ (s + 1)).eval (y + 1) / (ascPochhammer ℝ (s + 1)).eval x) =
      (y + 1) / (x + 1) * (x + 1 + s) *
        ((ascPochhammer ℝ s).eval (y + 1 + 1) / (ascPochhammer ℝ s).eval (x + 1 + 1)) := by
  rw [eval_ascPochhammer_succ_eq_mul_eval_add_one, eval_ascPochhammer_succ_eq_mul_eval_add_one s x]
  have hA : 0 < (ascPochhammer ℝ s).eval (x + 1) := ascPochhammer_pos s _ (by linarith)
  have hB : 0 < (ascPochhammer ℝ s).eval (x + 1 + 1) := ascPochhammer_pos s _ (by linarith)
  have hrel : (ascPochhammer ℝ s).eval (x + 1) * (x + 1 + s) =
      (x + 1) * (ascPochhammer ℝ s).eval (x + 1 + 1) := by
    rw [← ascPochhammer_succ_eval, eval_ascPochhammer_succ_eq_mul_eval_add_one]
  have hx1 : x + 1 ≠ 0 := by linarith
  field_simp
  linear_combination -(y + 1) * (ascPochhammer ℝ s).eval (y + 1 + 1) * hrel

/-- **The normalizations for `j` and `j + 1`**: `(m − 2 + 2j) N^j_{s+1} = c (m − 1 + 2j + s) N^{j+1}_s`,
`N^j_s = (j + 1)_s/(m − 2 + 2j)_s`, `c = (j + 1)/(m − 1 + 2j)`, for `m − 2 + 2j > 0`. -/
theorem embeddingNorm_succ_eq {n j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (s : ℕ) :
    ((n : ℝ) - 1 + 2 * j) * embeddingNorm n j (s + 1) =
      ((j : ℝ) + 1) / (n + 2 * j) * ((n : ℝ) + 2 * j + s) * embeddingNorm n (j + 1) s := by
  have e1 : (n : ℝ) - 1 + 2 * ((j + 1 : ℕ) : ℝ) = (n - 1 + 2 * j) + 1 + 1 := by push_cast; ring
  have e2 : (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 1 + 1 := by push_cast; ring
  have e3 : (n : ℝ) + 2 * j = (n - 1 + 2 * j) + 1 := by ring
  simp only [embeddingNorm]
  rw [e1, e2, e3]
  exact pochhammer_ratio_succ h _ s

/-- `(m − 2 + 2j) N^j_{s+2} = c (s + 2 + j) N^{j+1}_s`. -/
private theorem embeddingNorm_add_two_eq {n j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (s : ℕ) :
    ((n : ℝ) - 1 + 2 * j) * embeddingNorm n j (s + 2) =
      ((j : ℝ) + 1) / (n + 2 * j) * ((s : ℝ) + 2 + j) * embeddingNorm n (j + 1) s := by
  have h1 := embeddingNorm_succ_eq h (s + 1)
  have h' : 0 < (n : ℝ) - 1 + 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 := embeddingNorm_succ h' s
  push_cast at h1 h2
  rw [h1, show (n : ℝ) + 2 * j + (s + 1) = (n : ℝ) - 1 + 2 * (j + 1) + s by ring, mul_assoc, h2]
  ring

/-! ### The polynomial identities -/

/-- `∂ᵢ |x|^{2l} = 2l xᵢ |x|^{2(l−1)}`. -/
private theorem pderiv_polyRadiusSq_pow (n : ℕ) (i : Fin (n + 1)) (l : ℕ) :
    pderiv i (polyRadiusSq ℝ (n + 1) ^ (l + 1)) =
      X i * (C (2 * ((l : ℝ) + 1)) * polyRadiusSq ℝ (n + 1) ^ l) := by
  rw [pderiv_pow, pderiv_polyRadiusSq]
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_one, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel]
  ring

/-- `F^{(1)}_{m,j}` is a multiple of `x_m`. -/
private theorem harmonicEmbeddingFactor_one (n j : ℕ) :
    harmonicEmbeddingFactor ℝ n j 1 =
      C (embeddingNorm n j 1 * gegenbauerCoeff (embeddingIndex n j) 1 0) * X (Fin.last n) := by
  simp [harmonicEmbeddingFactor, sum_range_succ, gegenbauerCoeff_of_lt (show 1 < 2 * 1 by omega)]

/-- `∂ᵢ F^{(1)}_{m,j} = 0` for `i ≠ m`. -/
private theorem pderiv_harmonicEmbeddingFactor_one_of_ne (n j : ℕ) {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    pderiv i (harmonicEmbeddingFactor ℝ n j 1) = 0 := by
  rw [harmonicEmbeddingFactor_one, pderiv_C_mul, pderiv_X_of_ne (Ne.symm hi), mul_zero]

/-- **The transversal derivative**: for `i ≠ m` and `m − 2 + 2j > 0`,
`∂ᵢ F^{(s+2)}_{m,j} = −c (s + 2 + j) xᵢ F^{(s)}_{m,j+1}`, `c = (j + 1)/(m − 1 + 2j)`. -/
theorem pderiv_harmonicEmbeddingFactor_add_two_of_ne {n j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j)
    (s : ℕ) {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    pderiv i (harmonicEmbeddingFactor ℝ n j (s + 2)) =
      X i * (C (-(((j : ℝ) + 1) / (n + 2 * j) * ((s : ℝ) + 2 + j))) *
        harmonicEmbeddingFactor ℝ n (j + 1) s) := by
  set μ := embeddingIndex n j with hμ
  have hN := embeddingNorm_add_two_eq h s
  have h2μ : 2 * μ = (n : ℝ) - 1 + 2 * j := two_mul_embeddingIndex n j
  have hterm : ∀ l, pderiv i (C (embeddingNorm n j (s + 2) * gegenbauerCoeff μ (s + 2) (l + 1)) *
      X (Fin.last n) ^ (s + 2 - 2 * (l + 1)) * polyRadiusSq ℝ (n + 1) ^ (l + 1)) =
      X i * (C (-(((j : ℝ) + 1) / (n + 2 * j) * ((s : ℝ) + 2 + j))) *
        (C (embeddingNorm n (j + 1) s * gegenbauerCoeff (embeddingIndex n (j + 1)) s l) *
          X (Fin.last n) ^ (s - 2 * l) * polyRadiusSq ℝ (n + 1) ^ l)) := by
    intro l
    have hX : pderiv i (X (Fin.last n) ^ (s + 2 - 2 * (l + 1)) : MvPolynomial (Fin (n + 1)) ℝ) = 0 := by
      rw [pderiv_pow, pderiv_X_of_ne (Ne.symm hi)]; simp
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, hX, pderiv_polyRadiusSq_pow,
      show s + 2 - 2 * (l + 1) = s - 2 * l by omega]
    simp only [mul_zero, add_zero, smul_eq_mul]
    have hc := gegenbauerCoeff_succ_succ_mul μ s l
    rw [embeddingIndex_succ]
    have key : embeddingNorm n j (s + 2) * gegenbauerCoeff μ (s + 2) (l + 1) * (2 * ((l : ℝ) + 1)) =
        -(((j : ℝ) + 1) / (n + 2 * j) * ((s : ℝ) + 2 + j)) *
          (embeddingNorm n (j + 1) s * gegenbauerCoeff (μ + 1) s l) := by
      linear_combination 2 * embeddingNorm n j (s + 2) * hc - gegenbauerCoeff (μ + 1) s l * hN
        - embeddingNorm n j (s + 2) * gegenbauerCoeff (μ + 1) s l * h2μ
    rw [← hμ]
    calc _ = X i * (C (embeddingNorm n j (s + 2) * gegenbauerCoeff μ (s + 2) (l + 1) *
          (2 * ((l : ℝ) + 1))) * X (Fin.last n) ^ (s - 2 * l) * polyRadiusSq ℝ (n + 1) ^ l) := by
          simp only [map_mul, map_add, map_ofNat, map_natCast, map_one]; ring
      _ = _ := by rw [key, map_mul, map_mul]; ring
  simp only [harmonicEmbeddingFactor, Algebra.algebraMap_self, RingHom.id_apply, ← hμ]
  rw [map_sum, sum_range_succ', sum_range_succ,
    gegenbauerCoeff_of_lt (show s + 2 < 2 * (s + 1 + 1) by omega)]
  simp only [hterm, mul_zero, map_zero, zero_mul, pow_zero, mul_one, pderiv_C_mul, pderiv_pow,
    pderiv_X_of_ne (Ne.symm hi), add_zero, ← mul_sum]

/-- The coefficient form of `harmonicEmbeddingFactor_contiguous`. -/
private theorem contiguous_coeff {n j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (s l : ℕ) :
    ((s : ℝ) + 2 + j) * (embeddingNorm n j (s + 1) * gegenbauerCoeff (embeddingIndex n j) (s + 1) l +
      ((j : ℝ) + 1) / (n + 2 * j) *
        (embeddingNorm n (j + 1) s * gegenbauerCoeff (embeddingIndex n (j + 1)) s l)) =
      ((j : ℝ) + 1) / (n + 2 * j) * ((n : ℝ) + 2 * j + s + 1) *
        (embeddingNorm n (j + 1) (s + 1) * gegenbauerCoeff (embeddingIndex n (j + 1)) (s + 1) l) := by
  have hC := gegenbauerCoeff_contiguous (embeddingIndex n j) s l
  have hN0 := embeddingNorm_succ_eq h s
  have h' : 0 < (n : ℝ) - 1 + 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hN1 := embeddingNorm_succ h' s
  push_cast at hN1
  rw [two_mul_embeddingIndex] at hC
  rw [embeddingIndex_succ]
  set x : ℝ := (n : ℝ) - 1 + 2 * j with hx
  set c : ℝ := ((j : ℝ) + 1) / (n + 2 * j)
  refine mul_left_cancel₀ h.ne' ?_
  linear_combination ((s : ℝ) + 2 + j) * c * embeddingNorm n (j + 1) s * hC +
    ((s : ℝ) + 2 + j) * gegenbauerCoeff (embeddingIndex n j) (s + 1) l * hN0 -
    c * x * gegenbauerCoeff (embeddingIndex n j + 1) (s + 1) l * hN1

/-- **The contiguous relation of the embedding factors**: for `m − 2 + 2j > 0`,
`(s + 2 + j)(F^{(s+1)}_{m,j} + c x_m F^{(s)}_{m,j+1}) = c (m + 2j + s) F^{(s+1)}_{m,j+1}`,
`c = (j + 1)/(m − 1 + 2j)`, `m = n + 1`. -/
theorem harmonicEmbeddingFactor_contiguous {n j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (s : ℕ) :
    C ((s : ℝ) + 2 + j) * (harmonicEmbeddingFactor ℝ n j (s + 1) +
      C (((j : ℝ) + 1) / (n + 2 * j)) * X (Fin.last n) * harmonicEmbeddingFactor ℝ n (j + 1) s) =
      C (((j : ℝ) + 1) / (n + 2 * j) * ((n : ℝ) + 2 * j + s + 1)) *
        harmonicEmbeddingFactor ℝ n (j + 1) (s + 1) := by
  simp only [harmonicEmbeddingFactor, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [sum_range_succ _ (s + 1), gegenbauerCoeff_of_lt (show s + 1 < 2 * (s + 1) by omega),
    mul_zero, map_zero, zero_mul, add_zero, mul_sum, ← sum_add_distrib, mul_add]
  refine sum_congr rfl fun l hl => ?_
  have hc := contiguous_coeff h s l
  rcases le_or_gt (2 * l) s with h2 | h2
  · rw [show s + 1 - 2 * l = s - 2 * l + 1 by omega]
    calc _ = C (((s : ℝ) + 2 + j) * (embeddingNorm n j (s + 1) *
          gegenbauerCoeff (embeddingIndex n j) (s + 1) l + ((j : ℝ) + 1) / (n + 2 * j) *
            (embeddingNorm n (j + 1) s * gegenbauerCoeff (embeddingIndex n (j + 1)) s l))) *
          X (Fin.last n) ^ (s - 2 * l + 1) * polyRadiusSq ℝ (n + 1) ^ l := by
          simp only [map_mul, map_add]; ring
      _ = _ := by rw [hc, map_mul]; ring_nf
  · rw [gegenbauerCoeff_of_lt h2]
    have hz : ((s : ℝ) + 2 + j) * (embeddingNorm n j (s + 1) *
        gegenbauerCoeff (embeddingIndex n j) (s + 1) l) =
        ((j : ℝ) + 1) / (n + 2 * j) * ((n : ℝ) + 2 * j + s + 1) *
          (embeddingNorm n (j + 1) (s + 1) * gegenbauerCoeff (embeddingIndex n (j + 1)) (s + 1) l) := by
      rw [gegenbauerCoeff_of_lt h2] at hc
      linear_combination hc
    calc _ = C (((s : ℝ) + 2 + j) * (embeddingNorm n j (s + 1) *
          gegenbauerCoeff (embeddingIndex n j) (s + 1) l)) * X (Fin.last n) ^ (s + 1 - 2 * l) *
            polyRadiusSq ℝ (n + 1) ^ l := by
          simp only [map_mul, map_zero, mul_zero, zero_mul, add_zero]; ring
      _ = _ := by rw [hz, map_mul]; ring_nf

/-! ### The two relations behind the monogenicity of `X^{(s)}_{m,j}` -/

/-- `|x̲|² = x₁² + ⋯ + x_{m−1}²`, the squared radius of the first `m − 1 = n` coordinates. -/
def lowerRadiusSq (n : ℕ) : MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ i : Fin n, X (Fin.castSucc i) ^ 2

/-- **Euler's identity split at `x_m`**: if `p` is homogeneous of degree `s` and
`∂ᵢ p = xᵢ g` for every `i ≠ m`, then `|x̲|² g + x_m ∂_m p = s p`. -/
theorem lowerRadiusSq_mul_add_of_isHomogeneous {n s : ℕ} {p g : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : p.IsHomogeneous s) (hg : ∀ i, i ≠ Fin.last n → pderiv i p = X i * g) :
    lowerRadiusSq n * g + X (Fin.last n) * pderiv (Fin.last n) p = C (s : ℝ) * p := by
  have hE := hp.sum_X_mul_pderiv
  rw [Fin.sum_univ_castSucc] at hE
  rw [lowerRadiusSq, sum_mul, show (C (s : ℝ) : MvPolynomial (Fin (n + 1)) ℝ) * p = s • p by
    rw [nsmul_eq_mul, map_natCast], ← hE]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hg _ (Fin.castSucc_lt_last i).ne]
  ring

/-- `∂ᵢ F^{(s)}_{m,j} = xᵢ g` for every `i ≠ m`, with one `g` for all `i`. -/
private theorem exists_pderiv_harmonicEmbeddingFactor_eq {n j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (s : ℕ) :
    ∃ g, ∀ i, i ≠ Fin.last n → pderiv i (harmonicEmbeddingFactor ℝ n j s) = X i * g := by
  rcases s with _ | _ | s
  · exact ⟨0, fun i _ => by simp⟩
  · exact ⟨0, fun i hi => by rw [pderiv_harmonicEmbeddingFactor_one_of_ne n j hi, mul_zero]⟩
  · exact ⟨_, fun i hi => pderiv_harmonicEmbeddingFactor_add_two_of_ne h s hi⟩

/-- **The two scalar relations of `X^{(s+1)}_{m,j}`**: with `F = F^{(s+1)}_{m,j}`,
`G = F^{(s)}_{m,j+1}`, `c = (j + 1)/(m − 1 + 2j)`, `∂ᵢ F = xᵢ g_F` and `∂ᵢ G = xᵢ g_G` (`i ≠ m`):
`g_F + c ∂_m G = 0` and `∂_m F − c |x̲|² g_G − c (m − 1 + 2j) G = 0`.  These are the coefficients of
`x̲ Q` and `e_m Q` in `∂(X^{(s+1)}_{m,j} Q)`. -/
theorem harmonicEmbeddingFactor_dirac_relations {n j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (s : ℕ) :
    ∃ gF gG : MvPolynomial (Fin (n + 1)) ℝ,
      (∀ i, i ≠ Fin.last n → pderiv i (harmonicEmbeddingFactor ℝ n j (s + 1)) = X i * gF) ∧
      (∀ i, i ≠ Fin.last n → pderiv i (harmonicEmbeddingFactor ℝ n (j + 1) s) = X i * gG) ∧
      gF + C (((j : ℝ) + 1) / (n + 2 * j)) *
          pderiv (Fin.last n) (harmonicEmbeddingFactor ℝ n (j + 1) s) = 0 ∧
      pderiv (Fin.last n) (harmonicEmbeddingFactor ℝ n j (s + 1)) -
          C (((j : ℝ) + 1) / (n + 2 * j)) * (lowerRadiusSq n * gG) -
          C (((j : ℝ) + 1) / (n + 2 * j) * (n + 2 * j)) * harmonicEmbeddingFactor ℝ n (j + 1) s = 0 := by
  have h' : 0 < (n : ℝ) - 1 + 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hnj : (n : ℝ) + 2 * j ≠ 0 := by linarith
  obtain ⟨gG, hgG⟩ := exists_pderiv_harmonicEmbeddingFactor_eq h' s
  have hEul := lowerRadiusSq_mul_add_of_isHomogeneous
    (isHomogeneous_harmonicEmbeddingFactor n (j + 1) s) hgG
  set c : ℝ := ((j : ℝ) + 1) / (n + 2 * j) with hc
  have hc1 : c * (n + 2 * j) = (j : ℝ) + 1 := by rw [hc, div_mul_cancel₀ _ hnj]
  have hρ := eq_sub_of_add_eq hEul
  rcases s with _ | s
  · refine ⟨0, gG, fun i hi => ?_, hgG, by simp, ?_⟩
    · rw [pderiv_harmonicEmbeddingFactor_one_of_ne n j hi, mul_zero]
    · simp only [harmonicEmbeddingFactor_zero, pderiv_one, mul_zero, sub_zero, mul_one] at hρ
      rw [pderiv_last_harmonicEmbeddingFactor_succ (𝕜 := ℝ) h 0, harmonicEmbeddingFactor_zero,
        harmonicEmbeddingFactor_zero, hρ, hc1]
      simp only [mul_one, Nat.cast_zero, map_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one,
        map_add, map_one, map_natCast]
      ring
  · refine ⟨_, gG, fun i hi => pderiv_harmonicEmbeddingFactor_add_two_of_ne h s hi, hgG, ?_, ?_⟩
    · rw [pderiv_last_harmonicEmbeddingFactor_succ (𝕜 := ℝ) h' s, ← hc]
      simp only [map_neg, map_mul, map_add, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_one]
      ring
    · have hcont := harmonicEmbeddingFactor_contiguous h s
      rw [← hc] at hcont
      rw [hρ, pderiv_last_harmonicEmbeddingFactor_succ (𝕜 := ℝ) h' s,
        pderiv_last_harmonicEmbeddingFactor_succ (𝕜 := ℝ) h (s + 1)]
      simp only [map_mul, map_add, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
        at hcont ⊢
      linear_combination hcont

end ClassicalAnalysis

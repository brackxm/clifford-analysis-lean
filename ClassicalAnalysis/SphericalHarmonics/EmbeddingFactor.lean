/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.Basic
public import ClassicalAnalysis.PotentialTheory.HarmonicPolynomial

/-!
# The Euclidean embedding factors `F^{(s)}_{m,j}`

The embedding factors of the branching `H_k(ℝ^m) = ⨁_{j ≤ k} F^{(k−j)}_{m,j} H_j(ℝ^{m−1})` of the
spherical harmonics ([GM91, p. 171], recalled in [BDeSL12, (2), p. 305]) are the polynomials

`F^{(s)}_{m,j}(x) = (j + 1)_s/(m − 2 + 2j)_s |x|^s C_s^{m/2+j−1}(x_m/|x|)`,

`C_s^μ` the Gegenbauer polynomial, `x_m` the last coordinate.  Here `m = n + 1`, the last
coordinate is `X (Fin.last n)`, and `F^{(s)}_{m,j}` is `harmonicEmbeddingFactor 𝕜 n j s`, written
through the coefficients `gegenbauerCoeff μ s l` of `C_s^μ` as
`∑_l (j + 1)_s/(m − 2 + 2j)_s c_l x_m^{s−2l} |x|^{2l}` with `μ = (n − 1)/2 + j`
(`embeddingIndex`), over any commutative `ℝ`-algebra `𝕜` of coefficients (`ℝ` for the Clifford
theory, `ℂ` for the complex-valued harmonics).

* `harmonicEmbeddingFactor_zero`: `F^{(0)}_{m,j} = 1`;
* `pderiv_last_harmonicEmbeddingFactor_succ`: the Appell property
  `∂_{x_m} F^{(s+1)}_{m,j} = (s + 1 + j) F^{(s)}_{m,j}`, for `m − 2 + 2j > 0`, from
  `∂_{x_m} (|x|^{s+1} C_{s+1}^μ(x_m/|x|)) = (s + 2μ) |x|^s C_s^μ(x_m/|x|)`;
* `eval_harmonicEmbeddingFactor`: at a real point `x ≠ 0` the factor is the printed
  `(j + 1)_s/(m − 2 + 2j)_s |x|^s C_s^μ(x_m/|x|)`.

The normalization is undefined for `m = 2`, `j = 0`, `s ≥ 1` (the denominator `(0)_s = 0`); the
lemmas that divide by it assume `m − 2 + 2j > 0`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ClassicalAnalysis

open Finset MvPolynomial

variable (𝕜 : Type*) [CommRing 𝕜] [Algebra ℝ 𝕜]

/-- The Gegenbauer index `μ = m/2 + j − 1 = (n − 1)/2 + j` of `F^{(s)}_{m,j}`, `m = n + 1`. -/
def embeddingIndex (n j : ℕ) : ℝ := ((n : ℝ) - 1) / 2 + j

/-- The normalization `(j + 1)_s/(m − 2 + 2j)_s` of `F^{(s)}_{m,j}`, `m = n + 1`. -/
def embeddingNorm (n j s : ℕ) : ℝ :=
  (ascPochhammer ℝ s).eval ((j : ℝ) + 1) / (ascPochhammer ℝ s).eval ((n : ℝ) - 1 + 2 * j)

/-- `m − 2 + 2j > 0` for `m = n + 1 ≥ 3`: the denominator of `embeddingNorm` does not vanish. -/
theorem sub_one_add_two_mul_pos {n : ℕ} (hn : 2 ≤ n) (j : ℕ) : 0 < (n : ℝ) - 1 + 2 * j := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  linarith

/-- **The embedding factor** `F^{(s)}_{m,j}(x) = (j + 1)_s/(m − 2 + 2j)_s |x|^s C_s^μ(x_m/|x|)`,
`m = n + 1`, `μ = m/2 + j − 1`, as the polynomial
`∑_l (j + 1)_s/(m − 2 + 2j)_s c_l x_m^{s−2l} |x|^{2l}` in `m` variables, `x_m = X (Fin.last n)`. -/
def harmonicEmbeddingFactor (n j s : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜 :=
  ∑ l ∈ range (s + 1), C (algebraMap ℝ 𝕜 (embeddingNorm n j s * gegenbauerCoeff (embeddingIndex n j) s l)) *
    X (Fin.last n) ^ (s - 2 * l) * polyRadiusSq 𝕜 (n + 1) ^ l

variable {𝕜}

/-- `F^{(0)}_{m,j} = 1`. -/
@[simp]
theorem harmonicEmbeddingFactor_zero (n j : ℕ) : harmonicEmbeddingFactor 𝕜 n j 0 = 1 := by
  simp [harmonicEmbeddingFactor, embeddingNorm, gegenbauerCoeff]

omit [Algebra ℝ 𝕜] in
/-- `∂_{x_m} |x|² = 2 x_m`. -/
private theorem pderiv_last_polyRadiusSq (n : ℕ) :
    pderiv (Fin.last n) (polyRadiusSq 𝕜 (n + 1)) = 2 * X (Fin.last n) := by
  classical
  simp only [polyRadiusSq, map_sum, pderiv_pow, pderiv_X, Pi.single_apply]
  rw [Finset.sum_eq_single (Fin.last n) (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte]
  push_cast
  ring

omit [Algebra ℝ 𝕜] in
/-- `∂_{x_m} (x_m^a |x|^{2l}) = a x_m^{a−1} |x|^{2l} + 2l x_m^{a+1} |x|^{2(l−1)}`. -/
private theorem pderiv_last_monomial (n a l : ℕ) :
    pderiv (Fin.last n) (X (Fin.last n) ^ a * polyRadiusSq 𝕜 (n + 1) ^ l) =
      (a : MvPolynomial (Fin (n + 1)) 𝕜) * X (Fin.last n) ^ (a - 1) * polyRadiusSq 𝕜 (n + 1) ^ l +
        2 * (l : MvPolynomial (Fin (n + 1)) 𝕜) * X (Fin.last n) ^ (a + 1) *
          polyRadiusSq 𝕜 (n + 1) ^ (l - 1) := by
  rw [Derivation.leibniz, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_last_polyRadiusSq,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The homogenized Gegenbauer polynomial `|x|^s C_s^μ(x_m/|x|)` in `m = n + 1` variables. -/
private def lastGegenbauer (μ : ℝ) (n s : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜 :=
  ∑ l ∈ range (s + 1), C (algebraMap ℝ 𝕜 (gegenbauerCoeff μ s l)) * X (Fin.last n) ^ (s - 2 * l) *
    polyRadiusSq 𝕜 (n + 1) ^ l

private theorem harmonicEmbeddingFactor_eq (n j s : ℕ) :
    harmonicEmbeddingFactor 𝕜 n j s =
      C (algebraMap ℝ 𝕜 (embeddingNorm n j s)) * lastGegenbauer (embeddingIndex n j) n s := by
  simp only [harmonicEmbeddingFactor, lastGegenbauer, mul_sum, map_mul]
  refine sum_congr rfl fun l _ => ?_
  ring

/-- `∂_{x_m} G_{s+1}^μ = (s + 2μ) G_s^μ` for the homogenized Gegenbauer polynomials. -/
private theorem pderiv_last_lastGegenbauer_succ (μ : ℝ) (n s : ℕ) :
    pderiv (Fin.last n) (lastGegenbauer (𝕜 := 𝕜) μ n (s + 1)) =
      C (algebraMap ℝ 𝕜 (s + 2 * μ)) * lastGegenbauer μ n s := by
  have hterm : ∀ l, pderiv (Fin.last n)
      (C (algebraMap ℝ 𝕜 (gegenbauerCoeff μ (s + 1) l)) * X (Fin.last n) ^ (s + 1 - 2 * l) *
        polyRadiusSq 𝕜 (n + 1) ^ l) =
      C (algebraMap ℝ 𝕜 (gegenbauerCoeff μ (s + 1) l * ((s + 1 : ℕ) - 2 * l : ℝ))) *
          X (Fin.last n) ^ (s - 2 * l) * polyRadiusSq 𝕜 (n + 1) ^ l +
        C (algebraMap ℝ 𝕜 (2 * l * gegenbauerCoeff μ (s + 1) l)) *
          X (Fin.last n) ^ (s + 2 - 2 * l) * polyRadiusSq 𝕜 (n + 1) ^ (l - 1) := by
    intro l
    rcases le_or_gt (2 * l) (s + 1) with h | h
    · obtain ⟨a, ha⟩ : ∃ a, s + 1 = 2 * l + a := ⟨s + 1 - 2 * l, by omega⟩
      have e1 : s + 1 - 2 * l = a := by omega
      have e3 : s + 2 - 2 * l = a + 1 := by omega
      have ecast : ((s + 1 : ℕ) : ℝ) - 2 * l = a := by rw [ha]; push_cast; ring
      rw [e1, e3, ecast, mul_assoc, pderiv_C_mul, pderiv_last_monomial]
      rcases a with _ | a
      · simp only [map_mul, map_natCast, map_ofNat, Nat.cast_zero, zero_mul, map_zero, zero_add,
          mul_zero]
        ring
      · rw [show s - 2 * l = a by omega, Nat.add_sub_cancel]
        simp only [map_mul, map_natCast, map_ofNat]
        ring
    · have h0 : gegenbauerCoeff μ (s + 1) l = 0 := gegenbauerCoeff_of_lt h
      simp only [h0, map_zero, zero_mul, mul_zero, zero_add]
  rw [lastGegenbauer, map_sum]
  simp_rw [hterm]
  rw [sum_add_distrib, sum_range_succ,
    sum_range_succ' (fun l => C (algebraMap ℝ 𝕜 (2 * (l : ℝ) * gegenbauerCoeff μ (s + 1) l)) *
      X (Fin.last n) ^ (s + 2 - 2 * l) * polyRadiusSq 𝕜 (n + 1) ^ (l - 1)),
    show gegenbauerCoeff μ (s + 1) (s + 1) = 0 from gegenbauerCoeff_of_lt (by omega)]
  simp only [zero_mul, map_zero, CharP.cast_eq_zero, mul_zero, add_zero]
  rw [lastGegenbauer, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [show s + 2 - 2 * (l + 1) = s - 2 * l by omega, Nat.add_sub_cancel]
  have hcoef := gegenbauerCoeff_succ μ s l
  have : C (algebraMap ℝ 𝕜 (gegenbauerCoeff μ (s + 1) l * ((s + 1 : ℕ) - 2 * l : ℝ))) +
      C (algebraMap ℝ 𝕜 (2 * ((l + 1 : ℕ) : ℝ) * gegenbauerCoeff μ (s + 1) (l + 1))) =
      (C (algebraMap ℝ 𝕜 (s + 2 * μ)) * C (algebraMap ℝ 𝕜 (gegenbauerCoeff μ s l)) :
        MvPolynomial (Fin (n + 1)) 𝕜) := by
    rw [← map_add, ← map_add, ← map_mul, ← map_mul, ← hcoef]
    push_cast
    ring_nf
  rw [← mul_assoc, ← mul_assoc, ← this]
  ring

/-- `(m − 2 + 2j + s) N_{s+1} = (j + 1 + s) N_s` for the normalization `N_s = (j + 1)_s/(m − 2 + 2j)_s`,
when `m − 2 + 2j > 0`. -/
theorem embeddingNorm_succ {n j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (s : ℕ) :
    ((n : ℝ) - 1 + 2 * j + s) * embeddingNorm n j (s + 1) = ((j : ℝ) + 1 + s) * embeddingNorm n j s := by
  have hpos : 0 < (ascPochhammer ℝ s).eval ((n : ℝ) - 1 + 2 * j) := ascPochhammer_pos s _ h
  have hs : 0 < (n : ℝ) - 1 + 2 * j + s := by positivity
  simp only [embeddingNorm, ascPochhammer_succ_eval]
  field_simp

/-- **The Appell property of the embedding factors**: `∂_{x_m} F^{(s+1)}_{m,j} = (s + 1 + j) F^{(s)}_{m,j}`,
for `m − 2 + 2j > 0`. -/
theorem pderiv_last_harmonicEmbeddingFactor_succ {n j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (s : ℕ) :
    pderiv (Fin.last n) (harmonicEmbeddingFactor 𝕜 n j (s + 1)) =
      ((s + 1 + j : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜) * harmonicEmbeddingFactor 𝕜 n j s := by
  rw [harmonicEmbeddingFactor_eq, harmonicEmbeddingFactor_eq, pderiv_C_mul,
    pderiv_last_lastGegenbauer_succ, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  have key : embeddingNorm n j (s + 1) * (s + 2 * embeddingIndex n j) =
      ((s + 1 + j : ℕ) : ℝ) * embeddingNorm n j s := by
    have := embeddingNorm_succ h s
    simp only [embeddingIndex]
    push_cast
    linarith
  rw [key, map_mul, map_mul, map_natCast, map_natCast]

/-- **`F^{(s)}_{m,j}` is the printed `(j + 1)_s/(m − 2 + 2j)_s |x|^s C_s^μ(x_m/|x|)`** at a real point
with `|x| = r > 0`. -/
theorem eval_harmonicEmbeddingFactor (n j s : ℕ) (y : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 < r)
    (hR : ∑ v, y v ^ 2 = r ^ 2) :
    MvPolynomial.eval y (harmonicEmbeddingFactor ℝ n j s) =
      embeddingNorm n j s * (r ^ s * (gegenbauerPolynomial (embeddingIndex n j) s).eval
        (y (Fin.last n) / r)) := by
  rw [harmonicEmbeddingFactor_eq, map_mul, eval_C, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  rw [lastGegenbauer, gegenbauerPolynomial_eq_sum_gegenbauerCoeff, Polynomial.eval_finsetSum,
    mul_sum, map_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [map_mul, map_pow, eval_C, eval_X, polyRadiusSq, map_sum, hR, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Algebra.algebraMap_self,
    RingHom.id_apply]
  rcases le_or_gt (2 * l) s with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, s = 2 * l + a := ⟨s - 2 * l, by omega⟩
    rw [show 2 * l + a - 2 * l = a by omega, div_pow]
    field_simp
    ring
  · simp [gegenbauerCoeff_of_lt h]

/-- **`F^{(s)}_{m,j}` is homogeneous of degree `s`.** -/
theorem isHomogeneous_harmonicEmbeddingFactor (n j s : ℕ) :
    (harmonicEmbeddingFactor 𝕜 n j s).IsHomogeneous s := by
  refine IsHomogeneous.sum _ _ _ fun l _ => ?_
  rcases le_or_gt (2 * l) s with h | h
  · have := ((isHomogeneous_C (Fin (n + 1)) (algebraMap ℝ 𝕜 (embeddingNorm n j s *
      gegenbauerCoeff (embeddingIndex n j) s l))).mul (isHomogeneous_X_pow (Fin.last n)
        (s - 2 * l))).mul ((isHomogeneous_polyRadiusSq (𝕜 := 𝕜) (n := n + 1)).pow l)
    convert this using 1
    omega
  · rw [gegenbauerCoeff_of_lt h, mul_zero, map_zero, map_zero, zero_mul, zero_mul]
    exact isHomogeneous_zero _ _ _

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialLaurentConverse

/-!
# The Laurent equations of separately monogenic functions

[DSS92, II.3.4.1, pp. 248–249] takes a function separately monogenic in a
`Spin(m₁) × ⋯ × Spin(m_n)`-invariant domain, writes its pieces `Π_{(k)} f = ∑_σ ω^σ A^σ_{(k)}` as
for polyaxially monogenic functions (§2.3.4), and observes that `∂_{x_j} Π_{(k)} f = 0` for every
block separately, instead of the single equation `∂ₓ Π_{(k)} f = 0`, splits the Laurent equations
(2.9) into one equation for every block `j` and every `σ`:

`(∂_{r_j} + (1/r_j)((−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1))) A^{(σ₁, …, 1 − σ_j, …, σ_n)}_{(k)} = 0`, (3.4)

each solution of (3.4) being a solution of (2.9). This file proves the polynomial form, in the
setting of `Polynomial/PolyaxialLaurent.lean`: blocks `M_j`, `P` separately monogenic and
homogeneous of degree `k_j` in each block, and building blocks `G_σ(r_1², …, r_N²) x^σ P`.

* `blockDirac_polyaxialSum` — **`∂_{x_j}` of a polyaxial sum**:
  `∂_{x_j} ∑_σ G_σ(r²) x^σ P = ∑_τ (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j})(r²) x^τ P`, `c_j` the
  `polyaxialLaurentCoeff`; the summand of `j` in `polynomialDirac_polyaxialSum`.
* `separatelyMonogenic_polyaxialSum_iff` — **the system (3.4)**: for disjoint nonempty blocks and
  `P ≠ 0`, `∑_σ G_σ(r²) x^σ P` is annihilated by every block Dirac operator iff
  `c_j(G_σ) = 0` for every `j` and every `σ`, that is `∂_j G_σ = 0` for `σ_j = 0` and
  `(2k_j + m_j) G_σ + 2 s_j ∂_j G_σ = 0` for `σ_j = 1`, `s_j = r_j²`.
* `polyaxialLaurentPoly_eq_zero_of_separately` — **each solution of (3.4) solves (2.9)**: every
  `B_τ = ∑_j ± c_j(G_{τ ± e_j})` then vanishes.

## Conventions and deviations

`c_j` is the source's operator of (3.4) in the reading `A^σ_{(k)} = r^{σ+k} G_σ(r²) P(ω)` of
`Polynomial/PolyaxialLaurent.lean`: on `r_j^{σ_j + k_j} G(r_j²)`,
`∂_{r_j} + (1/r_j)((−1)^{σ_j+1} k_j + σ_j (m_j − 1))` is `r_j^{1 − σ_j + k_j}` times `c_j(G)`
up to a sign, and the source's (3.4) is indexed by the flipped `σ`. The coordinates are covered by
the blocks only for the corollary on (2.9). The source works on a `Spin`-invariant domain with the
pieces `Π_{(k)} f` of Theorem 2.3.3; here the statement is the algebraic one for each piece.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

variable {n N : ℕ}

/-- **`∂_{x_j}` of a polyaxial sum** ([DSS92, II.3.4.1, p. 249]):
`∂_{x_j} ∑_σ G_σ(r²) x^σ P = ∑_τ (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j})(r²) x^τ P`. -/
theorem blockDirac_polyaxialSum (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ) {P : CliffordPolynomial n}
    (hD : ∀ j, blockDirac (M j) P = 0) (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ) (j : Fin N) :
    blockDirac (M j) (∑ s, polynomialScalarMul (blockRadial M (G s))
        (blockPositionMonomial M s P)) =
      ∑ t, polynomialScalarMul (blockRadial M (((-1 : ℝ) ^ blockSignExponent t j) •
          polyaxialLaurentCoeff M k j (!t j) (G (Function.update t j (!t j)))))
        (blockPositionMonomial M t P) := by
  simp only [map_sum, blockDirac_blockRadial_blockPositionMonomial M hdisj k hD hE]
  refine Fintype.sum_equiv (blockFlip j) _ _ fun s => ?_
  simp only [blockFlip_apply, blockSignExponent_update_self, Function.update_self,
    Bool.not_not, Function.update_idem, Function.update_eq_self, blockRadial, map_smul,
    polynomialScalarMul_smul]

/-- **The Laurent equations of a separately monogenic polyaxial sum** ([DSS92, II.3.4.1, (3.4),
p. 249]): for disjoint nonempty blocks, `P ≠ 0` separately monogenic and homogeneous of degree
`k_j` in each block, `∑_σ G_σ(r²) x^σ P` is annihilated by every `∂_{x_j}` iff
`c_j(G_σ) = 0` for every block `j` and every `σ ∈ {0, 1}ᴺ`. -/
theorem separatelyMonogenic_polyaxialSum_iff (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (k : Fin N → ℕ) {P : CliffordPolynomial n} (hP : P ≠ 0) (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ) :
    (∀ j, blockDirac (M j) (∑ s, polynomialScalarMul (blockRadial M (G s))
        (blockPositionMonomial M s P)) = 0) ↔
      ∀ j s, polyaxialLaurentCoeff M k j (s j) (G s) = 0 := by
  constructor
  · intro h j s
    have h0 := blockRadial_eq_zero_of_sum_eq_zero M hdisj hne k hP hE _
      ((blockDirac_polyaxialSum M hdisj k hD hE G j).symm.trans (h j)) (blockFlip j s)
    simp only [blockFlip_apply, Function.update_self, Bool.not_not, Function.update_idem,
      Function.update_eq_self] at h0
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))
  · intro h j
    rw [blockDirac_polyaxialSum M hdisj k hD hE G j]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h0 := h j (Function.update t j (!t j))
    simp only [Function.update_self] at h0
    simp [h0, blockRadial, polynomialScalarMul_zero]

/-- **Each solution of (3.4) solves (2.9)** ([DSS92, II.3.4.1, p. 249]): if `c_j(G_σ) = 0` for
every block and every `σ`, every Laurent polynomial `B_τ` vanishes. -/
theorem polyaxialLaurentPoly_eq_zero_of_separately (M : Fin N → Finset (Fin n)) (k : Fin N → ℕ)
    (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ)
    (h : ∀ j s, polyaxialLaurentCoeff M k j (s j) (G s) = 0) (t : Fin N → Bool) :
    polyaxialLaurentPoly M k G t = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 := h j (Function.update t j (!t j))
  simp only [Function.update_self] at h0
  rw [h0, smul_zero]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialLaurentConverse

/-!
# The toroidal Laurent equations

[DSS92, II.2.4, p. 240] calls a monogenic function on `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_n}` with
`m_1 = ⋯ = m_n = 2` *toroidally monogenic*, and [DSS92, II.2.4.3, p. 242] rewrites the Laurent
equations (2.9) of that case in a new notation: with `γ_j = (−1)^{σ_j} k_j − σ_j ∈ ℤ` the building
block `A^{(σ_1, …, 1 − σ_j, …, σ_n)}_{(k)}` becomes `A_{(γ_1, …, −γ_j − 1, …, γ_n)}`, and (2.9)
takes the form

`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_n)} = 0`.   (2.14)

This file states (2.9) and (2.14) as the source writes them, as first order operators in the radii
`r_1, …, r_N` acting on real functions of `r`, and proves:

* **the reindexing** ([DSS92, II.2.4.3, p. 242]): `(σ, (k)) ↦ γ` is a bijection
  `{0, 1}ᴺ × ℕᴺ ≃ ℤᴺ` (`toroidalIndexEquiv`), so the `A_γ`, `γ ∈ ℤᴺ`, are exactly the building
  blocks of all orders; the flip `σ_j ↦ 1 − σ_j` is `γ_j ↦ −γ_j − 1` (`toroidalIndex_blockFlip`),
  `(−1)^{σ_1 + ⋯ + σ_j} = ∏_{l ≤ j} sgn γ_l` (`prod_toroidalSign_toroidalIndex`), and for
  `m_j = 2` the coefficient `(−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1)` of (2.9) is `γ_j + 1`;
* **(2.14) is (2.9) for blocks of size 2** (`polyaxialLaurentRadial_two_eq_toroidalLaurent`), for
  any family of functions of the radii;
* **(2.9) in the source's form is the library's `B_τ`** (`polyaxialLaurentRadial_radialBlock`):
  for `A^σ_{(k)}(r) = r^{σ + k} G_σ(r_1², …, r_N²)` and positive radii, the left side of (2.9) at
  `τ` is `−r^{τ + k} B_τ(r²)`, `B_τ = polyaxialLaurentPoly`; so a polynomial
  `∑_σ G_σ(r²) x^σ P` is monogenic iff (2.9) holds on `(0, ∞)ᴺ`
  (`polynomialMonogenic_polyaxialSum_iff_laurentRadial`);
* **toroidally monogenic iff (2.14)** (`polynomialMonogenic_toroidalSum_iff`): for blocks of size
  2 and `A_γ(r) = r^{|γ|} H_γ(r²)`, `∑_σ H_{γ(σ, (k))}(r²) x^σ P` is monogenic iff (2.14) holds
  on `(0, ∞)ᴺ` at every `γ = γ(τ, (k))`.

## Conventions and deviations

The setting is that of `Polynomial/PolyaxialLaurent.lean`: blocks `M_j` of a splitting of the
coordinates, `P ≠ 0` separately monogenic and homogeneous of degree `k_j` in each block, and the
reading `A^σ_{(k)} = r^{σ + k} G_σ(r²) P(ω)` with real polynomials `G_σ`; the real function
`r ↦ r^{σ + k} G_σ(r²)` stands for the source's `A^σ_{(k)}`, `P(ω)` being a common factor.
`∂_{r_j}` is the derivative along the `j`-th coordinate line (`radialPartial`). In the toroidal
notation the exponent `σ_j + k_j` is `|γ_j|`. The source does not say what `sgn 0` is; (2.14) is
(2.9) only with `sgn 0 = 1` (`γ_j = 0` is `σ_j = 0`, `k_j = 0`, where the sign of (2.9) is `+1`),
and `toroidalSign` uses that convention, not `Int.sign 0 = 0`. Section 2.4.3 ends with (2.14): it
gives no solutions of the equations; the subsection 3.4.2 it points to is
`Smooth/SeparatelyMonogenicPlanar.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### The Laurent equations (2.9) as first order equations in the radii -/

/-- The partial derivative `∂_{r_j} F(r)` along the `j`-th coordinate line. -/
def radialPartial {N : ℕ} (j : Fin N) (F : (Fin N → ℝ) → ℝ) (r : Fin N → ℝ) : ℝ :=
  deriv (fun t => F (Function.update r j t)) (r j)

/-- **The left side of the Laurent equations (2.9)** ([DSS92, II.2.3.4, (2.9), p. 239]), for
block sizes `m_j`, order `(k)` and building blocks `A^σ`, `σ ∈ {0, 1}ᴺ`, functions of the radii:

`∑_j (−1)^{σ_1 + ⋯ + σ_j} (∂_{r_j} + ((−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1))/r_j)
  A^{(σ_1, …, 1 − σ_j, …, σ_N)}`. -/
def polyaxialLaurentRadial {N : ℕ} (m k : Fin N → ℕ)
    (A : (Fin N → Bool) → (Fin N → ℝ) → ℝ) (s : Fin N → Bool) (r : Fin N → ℝ) : ℝ :=
  ∑ j, (-1 : ℝ) ^ (blockSignExponent s j + (s j).toNat) *
    (radialPartial j (A (blockFlip j s)) r +
      ((-1 : ℝ) ^ (s j).toNat * k j + (1 - ((s j).toNat : ℝ)) * ((m j : ℝ) - 1)) / r j *
        A (blockFlip j s) r)

/-! ### The toroidal index -/

/-- **The toroidal index** ([DSS92, II.2.4.3, p. 242]): `γ_j = (−1)^{σ_j} k_j − σ_j`. -/
def toroidalIndex {N : ℕ} (s : Fin N → Bool) (k : Fin N → ℕ) : Fin N → ℤ :=
  fun j => (-1 : ℤ) ^ (s j).toNat * k j - (s j).toNat

/-- `γ_j = k_j` for `σ_j = 0`. -/
theorem toroidalIndex_of_false {N : ℕ} {s : Fin N → Bool} {j : Fin N} (hs : s j = false)
    (k : Fin N → ℕ) : toroidalIndex s k j = k j := by
  simp [toroidalIndex, hs]

/-- `γ_j = −k_j − 1` for `σ_j = 1`. -/
theorem toroidalIndex_of_true {N : ℕ} {s : Fin N → Bool} {j : Fin N} (hs : s j = true)
    (k : Fin N → ℕ) : toroidalIndex s k j = -(k j : ℤ) - 1 := by
  simp [toroidalIndex, hs]

/-- `γ_j < 0` iff `σ_j = 1`. -/
theorem toroidalIndex_neg_iff {N : ℕ} (s : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N) :
    toroidalIndex s k j < 0 ↔ s j = true := by
  cases hs : s j
  · rw [toroidalIndex_of_false hs]; simp
  · rw [toroidalIndex_of_true hs]; simp; omega

/-- `|γ_j| = σ_j + k_j`, the exponent of `r_j` in `A^σ_{(k)}`. -/
theorem natAbs_toroidalIndex {N : ℕ} (s : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N) :
    (toroidalIndex s k j).natAbs = (s j).toNat + k j := by
  cases hs : s j
  · rw [toroidalIndex_of_false hs]; simp
  · rw [toroidalIndex_of_true hs]; simp; omega

/-- **The flip is `γ_j ↦ −γ_j − 1`** ([DSS92, II.2.4.3, p. 242]): the index of
`A^{(σ_1, …, 1 − σ_j, …, σ_N)}_{(k)}` is `(γ_1, …, −γ_j − 1, …, γ_N)`. -/
theorem toroidalIndex_blockFlip {N : ℕ} (s : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N) :
    toroidalIndex (blockFlip j s) k =
      Function.update (toroidalIndex s k) j (-toroidalIndex s k j - 1) := by
  funext l
  by_cases hl : l = j
  · subst hl
    rw [Function.update_self, blockFlip_apply]
    cases hs : s l
    · rw [toroidalIndex_of_true (by simp), toroidalIndex_of_false hs]
    · rw [toroidalIndex_of_false (by simp), toroidalIndex_of_true hs]; ring
  · rw [Function.update_of_ne hl, toroidalIndex, toroidalIndex, blockFlip_apply,
      Function.update_of_ne hl]

/-- One coordinate of the reindexing: `(b, k) ↦ (−1)^b k − b` is a bijection `{0, 1} × ℕ ≃ ℤ`,
with inverse `γ ↦ (γ < 0, γ for γ ≥ 0, −γ − 1 for γ < 0)`. -/
def boolProdNatEquivInt : Bool × ℕ ≃ ℤ where
  toFun p := (-1 : ℤ) ^ p.1.toNat * p.2 - p.1.toNat
  invFun z := (decide (z < 0), if z < 0 then (-z - 1).toNat else z.toNat)
  left_inv p := by
    obtain ⟨b, k⟩ := p
    cases b
    · simp
    · simp only [Bool.toNat_true, pow_one, Nat.cast_one, neg_mul, one_mul, Prod.mk.injEq]
      constructor
      · simp; omega
      · split_ifs <;> omega
  right_inv z := by
    by_cases hz : z < 0
    · simp [hz]
    · simp [hz]; omega

@[deprecated (since := "2026-11-18")] alias toroidalIndexEquivAux := boolProdNatEquivInt

/-- **The toroidal reindexing is a bijection** ([DSS92, II.2.4.3, p. 242]):
`(σ, (k)) ↦ γ` maps `{0, 1}ᴺ × ℕᴺ` bijectively onto `ℤᴺ`, so the `A_γ`, `γ ∈ ℤᴺ`, are the
building blocks `A^σ_{(k)}` of all orders, each once. -/
def toroidalIndexEquiv (N : ℕ) : (Fin N → Bool) × (Fin N → ℕ) ≃ (Fin N → ℤ) :=
  (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Bool) (fun _ => ℕ)).symm.trans
    (Equiv.piCongrRight fun _ => boolProdNatEquivInt)

/-- The bijection `toroidalIndexEquiv` is `toroidalIndex`. -/
@[simp]
theorem toroidalIndexEquiv_apply {N : ℕ} (p : (Fin N → Bool) × (Fin N → ℕ)) :
    toroidalIndexEquiv N p = toroidalIndex p.1 p.2 := rfl

/-- **The source's `sgn`** ([DSS92, II.2.4.3, (2.14), p. 242]) with `sgn 0 = 1`: `−1` on
negative integers and `1` otherwise. -/
def toroidalSign (z : ℤ) : ℝ :=
  if z < 0 then -1 else 1

/-- `sgn γ_j = (−1)^{σ_j}`. -/
theorem toroidalSign_toroidalIndex {N : ℕ} (s : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N) :
    toroidalSign (toroidalIndex s k j) = (-1 : ℝ) ^ (s j).toNat := by
  rw [toroidalSign]
  cases hs : s j
  · simp [(toroidalIndex_neg_iff s k j).not.mpr (by simp [hs])]
  · simp [(toroidalIndex_neg_iff s k j).mpr hs]

/-- **The sign of (2.14)** ([DSS92, II.2.4.3, p. 242]):
`∏_{l ≤ j} sgn γ_l = (−1)^{σ_1 + ⋯ + σ_j}`, the sign of (2.9). -/
theorem prod_toroidalSign_toroidalIndex {N : ℕ} (s : Fin N → Bool) (k : Fin N → ℕ)
    (j : Fin N) :
    ∏ l ∈ Finset.univ.filter (· ≤ j), toroidalSign (toroidalIndex s k l) =
      (-1 : ℝ) ^ (blockSignExponent s j + (s j).toNat) := by
  have hle : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
    ext l
    simp [le_iff_lt_or_eq, or_comm]
  have hj : j ∉ Finset.univ.filter (· < j) := by simp
  simp only [toroidalSign_toroidalIndex, Finset.prod_pow_eq_pow_sum, hle,
    Finset.sum_insert hj, blockSignExponent, add_comm]

/-- **The coefficient of (2.14)** ([DSS92, II.2.4.3, p. 242]): for `m_j = 2`,
`(−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1) = γ_j + 1`. -/
theorem laurentCoeff_two_eq_toroidalIndex_add_one {N : ℕ} (s : Fin N → Bool) (k : Fin N → ℕ)
    (j : Fin N) :
    (-1 : ℝ) ^ (s j).toNat * k j + (1 - ((s j).toNat : ℝ)) * (((2 : ℕ) : ℝ) - 1) =
      (toroidalIndex s k j : ℝ) + 1 := by
  cases hs : s j
  · rw [toroidalIndex_of_false hs]; norm_num
  · rw [toroidalIndex_of_true hs]; push_cast; norm_num

/-! ### The toroidal Laurent equations (2.14) -/

/-- **The left side of the toroidal Laurent equations (2.14)** ([DSS92, II.2.4.3, p. 242]), for
building blocks `A_γ`, `γ ∈ ℤᴺ`, functions of the radii:

`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N)}`. -/
def toroidalLaurent {N : ℕ} (A : (Fin N → ℤ) → (Fin N → ℝ) → ℝ) (γ : Fin N → ℤ)
    (r : Fin N → ℝ) : ℝ :=
  ∑ j, (∏ l ∈ Finset.univ.filter (· ≤ j), toroidalSign (γ l)) *
    (radialPartial j (A (Function.update γ j (-γ j - 1))) r +
      ((γ j : ℝ) + 1) / r j * A (Function.update γ j (-γ j - 1)) r)

/-- **(2.14) is (2.9) for blocks of size 2** ([DSS92, II.2.4.3, p. 242]): with all `m_j = 2` and
`A^σ_{(k)} = A_{γ(σ, (k))}`, the left side of (2.9) at `σ` is the left side of (2.14) at
`γ(σ, (k))`, for any functions `A_γ` of the radii. -/
theorem polyaxialLaurentRadial_two_eq_toroidalLaurent {N : ℕ} (k : Fin N → ℕ)
    (A : (Fin N → ℤ) → (Fin N → ℝ) → ℝ) (s : Fin N → Bool) (r : Fin N → ℝ) :
    polyaxialLaurentRadial (fun _ => 2) k (fun s' => A (toroidalIndex s' k)) s r =
      toroidalLaurent A (toroidalIndex s k) r := by
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [prod_toroidalSign_toroidalIndex, toroidalIndex_blockFlip,
    laurentCoeff_two_eq_toroidalIndex_add_one]

/-! ### Radial building blocks -/

/-- A radial building block `r ↦ r^e G(r_1², …, r_N²)`, `r^e = ∏_j r_j^{e_j}`, the source's
`A^σ_{(k)}` for `e = σ + (k)` in the reading of `Polynomial/PolyaxialLaurent.lean`. -/
def radialBlock {N : ℕ} (e : Fin N → ℕ) (G : MvPolynomial (Fin N) ℝ) (r : Fin N → ℝ) : ℝ :=
  (∏ j, r j ^ e j) * MvPolynomial.eval (fun j => r j ^ 2) G

/-- `r^e G(r²)` along the `j`-th coordinate line, as `C t^{e_j} G(…, t², …)`. -/
theorem radialBlock_update {N : ℕ} (e : Fin N → ℕ) (G : MvPolynomial (Fin N) ℝ)
    (r : Fin N → ℝ) (j : Fin N) (t : ℝ) :
    radialBlock e G (Function.update r j t) =
      (∏ l ∈ Finset.univ.erase j, r l ^ e l) *
        (t ^ e j * MvPolynomial.eval (Function.update (fun l => r l ^ 2) j (t ^ 2)) G) := by
  rw [radialBlock, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  have hprod : ∏ l ∈ Finset.univ.erase j, Function.update r j t l ^ e l =
      ∏ l ∈ Finset.univ.erase j, r l ^ e l :=
    Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hsq : (fun l => Function.update r j t l ^ 2) =
      Function.update (fun l => r l ^ 2) j (t ^ 2) := by
    funext l
    by_cases hl : l = j
    · subst hl; simp
    · simp [Function.update_of_ne hl]
  rw [hprod, hsq]
  ring

/-- **`∂_{r_j}` of a radial building block**: the derivative of `t ↦ r^e G(r²)` along the `j`-th
coordinate line is `C (e_j r_j^{e_j − 1} G(r²) + r_j^{e_j} · 2 r_j (∂_j G)(r²))`,
`C = ∏_{l ≠ j} r_l^{e_l}`. -/
theorem hasDerivAt_radialBlock_update {N : ℕ} (e : Fin N → ℕ) (G : MvPolynomial (Fin N) ℝ)
    (r : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun t => radialBlock e G (Function.update r j t))
      ((∏ l ∈ Finset.univ.erase j, r l ^ e l) *
        ((e j : ℝ) * r j ^ (e j - 1) * MvPolynomial.eval (fun l => r l ^ 2) G +
          r j ^ e j * (2 * r j * MvPolynomial.eval (fun l => r l ^ 2)
            (MvPolynomial.pderiv j G)))) (r j) := by
  simp only [radialBlock_update]
  have hG : HasDerivAt (fun t : ℝ => MvPolynomial.eval
      (Function.update (fun l => r l ^ 2) j (t ^ 2)) G)
      (MvPolynomial.eval (fun l => r l ^ 2) (MvPolynomial.pderiv j G) * (2 * r j)) (r j) := by
    have h1 := mvPolynomial_hasDerivAt_update G j (fun l => r l ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r j) (r j) := by
      simpa using hasDerivAt_pow 2 (r j)
    have h1' : HasDerivAt (fun u : ℝ => MvPolynomial.eval
        (Function.update (fun l => r l ^ 2) j u) G)
        (MvPolynomial.eval (fun l => r l ^ 2) (MvPolynomial.pderiv j G)) (r j ^ 2) := h1
    exact HasDerivAt.comp (h := fun t : ℝ => t ^ 2) (r j) h1' h2
  have hp := (hasDerivAt_pow (e j) (r j)).mul hG
  convert! hp.const_mul (∏ l ∈ Finset.univ.erase j, r l ^ e l) using 1
  rw [show Function.update (fun l => r l ^ 2) j (r j ^ 2) = fun l => r l ^ 2 from
    Function.update_eq_self j _]
  ring

/-- `∂_{r_j}` of a radial building block, `radialPartial` form. -/
theorem radialPartial_radialBlock {N : ℕ} (e : Fin N → ℕ) (G : MvPolynomial (Fin N) ℝ)
    (r : Fin N → ℝ) (j : Fin N) :
    radialPartial j (radialBlock e G) r =
      (∏ l ∈ Finset.univ.erase j, r l ^ e l) *
        ((e j : ℝ) * r j ^ (e j - 1) * MvPolynomial.eval (fun l => r l ^ 2) G +
          r j ^ e j * (2 * r j * MvPolynomial.eval (fun l => r l ^ 2)
            (MvPolynomial.pderiv j G))) :=
  (hasDerivAt_radialBlock_update e G r j).deriv

/-- `r^e G(r²) = r_j^{e_j} (∏_{l ≠ j} r_l^{e_l}) G(r²)`. -/
theorem radialBlock_eq_mul_prod_erase {N : ℕ} (e : Fin N → ℕ) (G : MvPolynomial (Fin N) ℝ)
    (r : Fin N → ℝ) (j : Fin N) :
    radialBlock e G r = r j ^ e j * (∏ l ∈ Finset.univ.erase j, r l ^ e l) *
      MvPolynomial.eval (fun l => r l ^ 2) G := by
  rw [radialBlock, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

/-- The exponents `σ_l + k_l` of `A^{σ ± e_j}` and of `A^σ` agree off `j`. -/
theorem prod_erase_blockFlip {N : ℕ} (k : Fin N → ℕ) (s : Fin N → Bool) (j : Fin N)
    (r : Fin N → ℝ) :
    ∏ l ∈ Finset.univ.erase j, r l ^ ((blockFlip j s l).toNat + k l) =
      ∏ l ∈ Finset.univ.erase j, r l ^ ((s l).toNat + k l) :=
  Finset.prod_congr rfl fun l hl => by
    rw [blockFlip_apply, Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- **(2.9) in the source's form is `−r^{τ + k} B_τ(r²)`** ([DSS92, II.2.3.4, (2.9), p. 239]):
for building blocks `A^σ_{(k)}(r) = r^{σ + k} G_σ(r²)` and positive radii, the left side of the
Laurent equations at `τ`, with `m_j = #M_j`, is `−r^{τ + k} B_τ(r²)`,
`B_τ = polyaxialLaurentPoly M k G τ`. -/
theorem polyaxialLaurentRadial_radialBlock {n N : ℕ} (M : Fin N → Finset (Fin n))
    (k : Fin N → ℕ) (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ) (t : Fin N → Bool)
    {r : Fin N → ℝ} (hr : ∀ j, 0 < r j) :
    polyaxialLaurentRadial (fun j => (M j).card) k
        (fun s => radialBlock (fun j => (s j).toNat + k j) (G s)) t r =
      -radialBlock (fun j => (t j).toNat + k j) (polyaxialLaurentPoly M k G t) r := by
  have hlin : ∀ (e : Fin N → ℕ) (f : Fin N → MvPolynomial (Fin N) ℝ),
      radialBlock e (∑ j, f j) r = ∑ j, radialBlock e (f j) r := by
    intro e f
    simp [radialBlock, map_sum, Finset.mul_sum]
  have hsm : ∀ (e : Fin N → ℕ) (c : ℝ) (B : MvPolynomial (Fin N) ℝ),
      radialBlock e (c • B) r = c * radialBlock e B r := by
    intro e c B
    simp only [radialBlock, MvPolynomial.smul_eval]
    ring
  rw [polyaxialLaurentRadial, polyaxialLaurentPoly, hlin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsm]
  simp only [radialPartial_radialBlock, radialBlock_eq_mul_prod_erase _ _ r j]
  simp only [prod_erase_blockFlip]
  have hx : r j ≠ 0 := (hr j).ne'
  have hfl : blockFlip j t j = !t j := by rw [blockFlip_apply, Function.update_self]
  simp only [hfl, blockFlip_apply]
  set C := ∏ l ∈ Finset.univ.erase j, r l ^ ((t l).toNat + k l)
  cases ht : t j
  · simp [polyaxialLaurentCoeff, MvPolynomial.smul_eval]
    field_simp
    ring
  · rcases Nat.eq_zero_or_pos (k j) with hk | hk
    · simp [polyaxialLaurentCoeff, MvPolynomial.smul_eval, hk]
      ring
    · obtain ⟨k', hk'⟩ : ∃ k', k j = k' + 1 := ⟨k j - 1, by omega⟩
      simp [polyaxialLaurentCoeff, MvPolynomial.smul_eval, hk']
      field_simp
      ring

/-- A real polynomial vanishing at every point with positive coordinates is zero. -/
theorem mvPolynomial_eq_zero_of_eval_pos {N : ℕ} {B : MvPolynomial (Fin N) ℝ}
    (h : ∀ x : Fin N → ℝ, (∀ j, 0 < x j) → MvPolynomial.eval x B = 0) : B = 0 :=
  MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite 0)
    fun x hx => by simpa using h x fun j => hx j (Set.mem_univ j)

/-- `B(r²) r^e = 0` for all positive radii forces `B = 0`. -/
theorem eq_zero_of_radialBlock_eq_zero {N : ℕ} (e : Fin N → ℕ) {B : MvPolynomial (Fin N) ℝ}
    (h : ∀ r : Fin N → ℝ, (∀ j, 0 < r j) → radialBlock e B r = 0) : B = 0 := by
  refine mvPolynomial_eq_zero_of_eval_pos fun x hx => ?_
  have hr : ∀ j, 0 < Real.sqrt (x j) := fun j => Real.sqrt_pos.mpr (hx j)
  have h0 := h (fun j => Real.sqrt (x j)) hr
  rw [radialBlock] at h0
  have hsq : (fun j => Real.sqrt (x j) ^ 2) = x := by
    funext j
    exact Real.sq_sqrt (hx j).le
  rw [hsq] at h0
  exact (mul_eq_zero.mp h0).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hr j).ne')

/-- **Monogenic iff (2.9) holds** ([DSS92, II.2.3.4, (2.9), pp. 238–239]): for a splitting into
disjoint nonempty blocks covering the coordinates, `P ≠ 0` separately monogenic and homogeneous
of degree `k_j` in each block, `∑_σ G_σ(r²) x^σ P` is monogenic iff the Laurent equations (2.9),
in the source's form, hold for `A^σ_{(k)}(r) = r^{σ + k} G_σ(r²)` at every `τ ∈ {0, 1}ᴺ` and all
positive radii. -/
theorem polynomialMonogenic_polyaxialSum_iff_laurentRadial {n N : ℕ}
    (M : Fin N → Finset (Fin n)) (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    (hcover : ∀ i, ∃ j, i ∈ M j) (hne : ∀ j, (M j).Nonempty) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hP : P ≠ 0) (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ) :
    PolynomialMonogenic (∑ s, polynomialScalarMul (blockRadial M (G s))
        (blockPositionMonomial M s P)) ↔
      ∀ t, ∀ r : Fin N → ℝ, (∀ j, 0 < r j) →
        polyaxialLaurentRadial (fun j => (M j).card) k
          (fun s => radialBlock (fun j => (s j).toNat + k j) (G s)) t r = 0 := by
  rw [polynomialMonogenic_polyaxialSum_iff M hdisj hcover hne k hP hD hE G]
  refine ⟨fun h t r hr => ?_, fun h t => ?_⟩
  · rw [polyaxialLaurentRadial_radialBlock M k G t hr, h t]
    simp [radialBlock]
  · refine eq_zero_of_radialBlock_eq_zero (fun j => (t j).toNat + k j) fun r hr => ?_
    rw [← neg_eq_zero, ← polyaxialLaurentRadial_radialBlock M k G t hr]
    exact h t r hr

/-- **Toroidally monogenic iff (2.14) holds** ([DSS92, II.2.4, p. 240; II.2.4.3, (2.14),
p. 242]): for a splitting into disjoint blocks of size 2 covering the coordinates, `P ≠ 0`
separately monogenic and homogeneous of degree `k_j` in each block, and polynomials `H_γ`,
`γ ∈ ℤᴺ`, the toroidal sum `∑_σ H_{γ(σ, (k))}(r²) x^σ P` is monogenic iff the toroidal Laurent
equations (2.14) hold for `A_γ(r) = r^{|γ|} H_γ(r²)` at every `γ = γ(τ, (k))`, `τ ∈ {0, 1}ᴺ`,
and all positive radii. -/
theorem polynomialMonogenic_toroidalSum_iff {n N : ℕ}
    (M : Fin N → Finset (Fin n)) (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    (hcover : ∀ i, ∃ j, i ∈ M j) (htwo : ∀ j, (M j).card = 2) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hP : P ≠ 0) (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (H : (Fin N → ℤ) → MvPolynomial (Fin N) ℝ) :
    PolynomialMonogenic (∑ s, polynomialScalarMul (blockRadial M (H (toroidalIndex s k)))
        (blockPositionMonomial M s P)) ↔
      ∀ t, ∀ r : Fin N → ℝ, (∀ j, 0 < r j) →
        toroidalLaurent (fun γ => radialBlock (fun j => (γ j).natAbs) (H γ))
          (toroidalIndex t k) r = 0 := by
  have hne : ∀ j, (M j).Nonempty := fun j => Finset.card_pos.mp (by rw [htwo j]; norm_num)
  rw [polynomialMonogenic_polyaxialSum_iff_laurentRadial M hdisj hcover hne k hP hD hE]
  have hm : (fun j => (M j).card) = fun _ => 2 := funext htwo
  have hA : (fun s : Fin N → Bool => radialBlock (fun j => (s j).toNat + k j)
      (H (toroidalIndex s k))) = fun s => (fun γ : Fin N → ℤ =>
        radialBlock (fun j => (γ j).natAbs) (H γ)) (toroidalIndex s k) := by
    funext s
    simp only [natAbs_toroidalIndex]
  simp only [hm, hA]
  refine forall_congr' fun t => forall_congr' fun r => imp_congr_right fun _ => ?_
  exact Iff.of_eq (congrArg (· = (0 : ℝ)) (polyaxialLaurentRadial_two_eq_toroidalLaurent k
    (fun γ => radialBlock (fun j => (γ j).natAbs) (H γ)) t r))

end CliffordAnalysis

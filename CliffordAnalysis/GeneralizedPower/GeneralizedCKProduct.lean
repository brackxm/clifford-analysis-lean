/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterSceElementary

/-!
# The generalized CK product

[DDG23b, Definitions 3.13–3.14, Lemma 3.15, Lemma 5.5, Proposition 6.7, pp. 13–26]. For functions
`A`, `B` of `x = (x₀, x)`, the product `A ⊙ B = GCK[A(x₀, 0) B(x₀, 0)]` (`gckProduct`) and the
inverse `A^{−⊙} = GCK[A(x₀, 0)⁻¹]` (`gckInverse`, the inverse in `Cl_{0,n}`, `0` where `A(x₀, 0)` is
not invertible), `GCK` the generalized CK extension of the axis values (`generalizedCKAnalytic`).

* `gckProduct_ckAppellPolynomial` — **`P_ℓ ⊙ P_k = P_{k+ℓ}`** (Lemma 5.5), since `P_k = GCK[x₀ᵏ]`.
* `gckProduct_monogenicCos_add_gckProduct_monogenicSin`,
  `gckProduct_monogenicCosh_sub_gckProduct_monogenicSinh` — **`COS ⊙ COS + SIN ⊙ SIN = γₙ²`** and
  **`COSH ⊙ COSH − SINH ⊙ SINH = γₙ²`** (Lemma 3.15), through the series of `cos²`, `sin²`,
  `cosh²`, `sinh²` in `cos 2x₀`, `cosh 2x₀`.
* `gckProduct_gckInverse_ckAppellPolynomial` — **`P₁^{−⊙} ⊙ P_k = P_{k−1}`** for `k ≥ 1`
  (Proposition 6.7), at `x₀ ≠ 0` for `k = 1`, where `x₀⁻¹ x₀ = 1`.
* `gckProduct_gckInverse_one_axis` — `P₁^{−⊙} ⊙ P₀ = GCK[x₀⁻¹]`, which is `x₀⁻¹` on the axis: it is
  not `0`, against (6.6) as printed.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset Filter Topology

open scoped Nat

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The generalized CK product** [DDG23b, Definition 3.13, (3.12), p. 13]:
`A ⊙ B = GCK[A(x₀, 0) B(x₀, 0)]`. -/
def gckProduct (A B : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  generalizedCKAnalytic fun t => 𝔈 (A (t, 0) * B (t, 0))

/-- **The generalized CK inverse** [DDG23b, Definition 3.14, p. 13]: `A^{−⊙} = GCK[1/A(x₀, 0)]`,
the inverse in `Cl_{0,n}` (`Ring.inverse`, `0` where `A(x₀, 0)` is not invertible). -/
def gckInverse (A : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  generalizedCKAnalytic fun t => 𝔈 (Ring.inverse (A (t, 0)))

/-- `∑ₖ P_k(x) cₖ + ∑ₖ P_k(x) dₖ = ∑ₖ P_k(x) (cₖ + dₖ)` where both converge absolutely. -/
theorem generalizedCKSeries_add (hn : n ≠ 0) {c d : ℕ → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hc : Summable fun k => ‖𝔈 (c k)‖ * ckNorm p ^ k)
    (hd : Summable fun k => ‖𝔈 (d k)‖ * ckNorm p ^ k) :
    generalizedCKSeries 0 c p + generalizedCKSeries 0 d p = generalizedCKSeries 0 (c + d) p := by
  have hcd : Summable fun k => ‖𝔈 ((c + d) k)‖ * ckNorm p ^ k :=
    (hc.add hd).of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg (ckNorm_nonneg p) _)) fun k => by
      rw [Pi.add_apply, map_add, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (ckNorm_nonneg p) k)
  apply (𝔈).injective
  rw [map_add]
  refine ((hasSum_generalizedCKSeries_zero hn hc).add (hasSum_generalizedCKSeries_zero hn hd)).unique
    ?_
  convert hasSum_generalizedCKSeries_zero hn hcd using 2 with k
  rw [Pi.add_apply, mul_add, map_add]

/-- `∑ₖ P_k(x) cₖ = a` when `c₀ = a` and `cₖ = 0` for `k ≥ 1`. -/
theorem generalizedCKSeries_ite_zero (hn : n ≠ 0) (a : EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) :
    generalizedCKSeries 0 (fun k => if k = 0 then a else 0) p = a := by
  rw [generalizedCKSeries, tsum_eq_single 0 fun k hk => by rw [generalizedCKTerm_zero, ite_eq_right hk,
    mul_zero, map_zero], generalizedCKTerm_zero, ite_eq_left rfl, ckRealize_ckAppellPolynomial_zero hn,
    one_mul, LinearEquiv.symm_apply_apply]

/-! ## Lemma 5.5 -/

/-- **`P_ℓ ⊙ P_k = P_{k+ℓ}`** [DDG23b, Lemma 5.5, (5.3), p. 22]. -/
theorem gckProduct_ckAppellPolynomial (hn : n ≠ 0) (ℓ k : ℕ) :
    gckProduct (ckRealize n (ckAppellPolynomial n ℓ)) (ckRealize n (ckAppellPolynomial n k)) =
      ckRealize n (ckAppellPolynomial n (k + ℓ)) := by
  funext p
  rw [gckProduct, ← generalizedCKAnalytic_pow_smul_one hn]
  congr 1
  funext t
  rw [ckRealize_ckAppellPolynomial_axis, ckRealize_ckAppellPolynomial_axis, smul_mul_smul_comm,
    one_mul, map_smul, ← pow_add, add_comm]

/-! ## Lemma 3.15 -/

/-- `c + d g(2t) = ∑ₖ (c δ_{k0} + d bₖ 2ᵏ) tᵏ` for `g(t) = ∑ₖ bₖ tᵏ`. -/
private theorem hasSum_const_add_two_mul {b : ℕ → ℝ} {g : ℝ → ℝ} (c d : ℝ)
    (hb : ∀ t, HasSum (fun k => b k * t ^ k) (g t)) (t : ℝ) :
    HasSum (fun k => ((if k = 0 then c else 0) + d * (b k * 2 ^ k)) * t ^ k)
      (c + d * g (2 * t)) := by
  have h1 : HasSum (fun k : ℕ => (if k = 0 then c else 0) * t ^ k) c := by
    convert hasSum_ite_eq 0 c using 1
    funext k
    split_ifs with h <;> simp [h]
  convert h1.add ((hb (2 * t)).mul_left d) using 1
  funext k
  rw [mul_pow]
  ring

private theorem summable_const_add_two_mul {b : ℕ → ℝ} (c d : ℝ)
    (hs : ∀ r, 0 ≤ r → Summable fun k => |b k| * r ^ k) :
    ∀ r, 0 ≤ r →
      Summable fun k => |(if k = 0 then c else 0) + d * (b k * 2 ^ k)| * r ^ k := fun r hr => by
  have h1 : Summable fun k : ℕ => |(if k = 0 then c else 0)| * r ^ k :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      rw [Finset.mem_singleton] at hk
      rw [ite_eq_right hk, abs_zero, zero_mul]
  have h2 := (hs (2 * r) (by linarith)).mul_left |d|
  refine (h1.add h2).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  calc |(if k = 0 then c else 0) + d * (b k * 2 ^ k)| * r ^ k
      ≤ (|(if k = 0 then c else 0)| + |d| * (|b k| * 2 ^ k)) * r ^ k := by
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (le_of_eq ?_)) (by positivity)
        rw [abs_mul, abs_mul, abs_pow, abs_two]
    _ = |(if k = 0 then c else 0)| * r ^ k + |d| * (|b k| * (2 * r) ^ k) := by
        rw [mul_pow]
        ring

private theorem axis_mul_self {m : ℕ}
    {F : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)} {c : ℝ} {f : ℝ → ℝ}
    (hF : ∀ p, F p = c • generalizedCKAnalytic (fun t => f t • euclideanCliffordCoordinateEquiv (2 * m + 1) 1) p) (t : ℝ) :
    euclideanCliffordCoordinateEquiv (2 * m + 1) (F (t, 0) * F (t, 0)) = (c ^ 2 * f t ^ 2) • euclideanCliffordCoordinateEquiv (2 * m + 1) 1 := by
  rw [monogenic_axis hF, smul_mul_smul_comm, one_mul, map_smul]
  ring_nf

private theorem neg_one_pow_sq (m : ℕ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- **`COS ⊙ COS + SIN ⊙ SIN = γₙ²`** [DDG23b, Lemma 3.15, p. 13], on `ℝ^{n+1}`. -/
theorem gckProduct_monogenicCos_add_gckProduct_monogenicSin (m : ℕ)
    (p : ℝ × EuclideanPoint (2 * m + 1)) :
    gckProduct (monogenicCos m) (monogenicCos m) p + gckProduct (monogenicSin m) (monogenicSin m) p =
      fueterSceConst m ^ 2 • 1 := by
  have hn : 2 * m + 1 ≠ 0 := Nat.succ_ne_zero _
  have hs := summable_const_add_two_mul (fueterSceConst m ^ 2 / 2) (fueterSceConst m ^ 2 / 2)
    summable_cosCoeff
  have hs' := summable_const_add_two_mul (fueterSceConst m ^ 2 / 2) (-(fueterSceConst m ^ 2 / 2))
    summable_cosCoeff
  rw [gckProduct, gckProduct, ← generalizedCKSeries_ite_zero hn (fueterSceConst m ^ 2 • 1) p]
  rw [show (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
      (monogenicCos m (t, 0) * monogenicCos m (t, 0))) = fun t =>
      (fueterSceConst m ^ 2 / 2 + fueterSceConst m ^ 2 / 2 * Real.cos (2 * t)) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1 from funext fun t => by
      rw [axis_mul_self (monogenicCos_eq_generalizedCKAnalytic m), mul_pow, neg_one_pow_sq,
        Real.cos_sq]
      congr 1
      ring,
    show (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
      (monogenicSin m (t, 0) * monogenicSin m (t, 0))) = fun t =>
      (fueterSceConst m ^ 2 / 2 + -(fueterSceConst m ^ 2 / 2) * Real.cos (2 * t)) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1 from funext fun t => by
      rw [axis_mul_self (monogenicSin_eq_generalizedCKAnalytic m), mul_pow, neg_one_pow_sq,
        Real.sin_sq, Real.cos_sq]
      congr 1
      ring,
    generalizedCKAnalytic_eq_generalizedCKSeries_of_hasSum hn hs
      (hasSum_const_add_two_mul _ _ hasSum_cosCoeff_real),
    generalizedCKAnalytic_eq_generalizedCKSeries_of_hasSum hn hs'
      (hasSum_const_add_two_mul _ _ hasSum_cosCoeff_real),
    generalizedCKSeries_add hn (summable_coeff_smul_one hs _ (ckNorm_nonneg p))
      (summable_coeff_smul_one hs' _ (ckNorm_nonneg p))]
  congr 1
  funext k
  rw [Pi.add_apply, ← add_smul, show ((if k = 0 then fueterSceConst m ^ 2 / 2 else 0) +
      fueterSceConst m ^ 2 / 2 * (cosCoeff k * 2 ^ k) + ((if k = 0 then fueterSceConst m ^ 2 / 2
        else 0) + -(fueterSceConst m ^ 2 / 2) * (cosCoeff k * 2 ^ k))) =
      if k = 0 then fueterSceConst m ^ 2 else 0 by split_ifs <;> ring]
  split_ifs <;> simp

/-- **`COSH ⊙ COSH − SINH ⊙ SINH = γₙ²`** [DDG23b, Lemma 3.15, p. 13], on `ℝ^{n+1}`. -/
theorem gckProduct_monogenicCosh_sub_gckProduct_monogenicSinh (m : ℕ)
    (p : ℝ × EuclideanPoint (2 * m + 1)) :
    gckProduct (monogenicCosh m) (monogenicCosh m) p -
        gckProduct (monogenicSinh m) (monogenicSinh m) p = fueterSceConst m ^ 2 • 1 := by
  have hn : 2 * m + 1 ≠ 0 := Nat.succ_ne_zero _
  have hs := summable_const_add_two_mul (fueterSceConst m ^ 2 / 2) (fueterSceConst m ^ 2 / 2)
    summable_coshCoeff
  have hs' := summable_const_add_two_mul (-(fueterSceConst m ^ 2 / 2)) (fueterSceConst m ^ 2 / 2)
    summable_coshCoeff
  have hcosh : ∀ t, Real.cosh t ^ 2 = 1 / 2 + Real.cosh (2 * t) / 2 := fun t => by
    rw [Real.cosh_two_mul, Real.sinh_sq]; ring
  have hsinh : ∀ t, Real.sinh t ^ 2 = -(1 / 2) + Real.cosh (2 * t) / 2 := fun t => by
    rw [Real.cosh_two_mul, Real.cosh_sq]; ring
  rw [gckProduct, gckProduct, ← generalizedCKSeries_ite_zero hn (fueterSceConst m ^ 2 • 1) p,
    sub_eq_add_neg, ← neg_one_smul ℝ (generalizedCKAnalytic _ p)]
  rw [show (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
      (monogenicCosh m (t, 0) * monogenicCosh m (t, 0))) = fun t =>
      (fueterSceConst m ^ 2 / 2 + fueterSceConst m ^ 2 / 2 * Real.cosh (2 * t)) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1 from funext fun t => by
      rw [axis_mul_self (fun q => by rw [monogenicCosh_eq_generalizedCKAnalytic]), hcosh]
      congr 1
      ring,
    show (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
      (monogenicSinh m (t, 0) * monogenicSinh m (t, 0))) = fun t =>
      (-(fueterSceConst m ^ 2 / 2) + fueterSceConst m ^ 2 / 2 * Real.cosh (2 * t)) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1 from funext fun t => by
      rw [axis_mul_self (fun q => by rw [monogenicSinh_eq_generalizedCKAnalytic]), hsinh]
      congr 1
      ring,
    generalizedCKAnalytic_eq_generalizedCKSeries_of_hasSum hn hs
      (hasSum_const_add_two_mul _ _ hasSum_coshCoeff_real),
    generalizedCKAnalytic_eq_generalizedCKSeries_of_hasSum hn hs'
      (hasSum_const_add_two_mul _ _ hasSum_coshCoeff_real), ← generalizedCKSeries_smul,
    generalizedCKSeries_add hn (summable_coeff_smul_one hs _ (ckNorm_nonneg p))
      ((summable_coeff_smul_one (n := 2 * m + 1) hs' _ (ckNorm_nonneg p)).congr fun k => by
        simp only [smul_smul, map_smul, norm_smul, neg_one_mul, norm_neg])]
  congr 1
  funext k
  rw [Pi.add_apply, smul_smul, ← add_smul, show ((if k = 0 then fueterSceConst m ^ 2 / 2 else 0) +
      fueterSceConst m ^ 2 / 2 * (coshCoeff k * 2 ^ k) + -1 * ((if k = 0 then
        -(fueterSceConst m ^ 2 / 2) else 0) + fueterSceConst m ^ 2 / 2 * (coshCoeff k * 2 ^ k))) =
      if k = 0 then fueterSceConst m ^ 2 else 0 by split_ifs <;> ring]
  split_ifs <;> simp

/-! ## Proposition 6.7 -/

/-- `(t·1)⁻¹ = t⁻¹·1` in `Cl_{0,n}`, `0` at `t = 0`. -/
theorem ring_inverse_smul_one (t : ℝ) :
    Ring.inverse (t • (1 : EuclideanCliffordAlgebra n)) = t⁻¹ • 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · let u : (EuclideanCliffordAlgebra n)ˣ :=
      ⟨t • 1, t⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ ht, one_mul, one_smul],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ ht, one_mul, one_smul]⟩
    exact Ring.inverse_unit u

/-- `P₁^{−⊙}` on the axis is `x₀⁻¹`. -/
theorem gckInverse_ckAppellPolynomial_one_axis (t : ℝ) :
    gckInverse (ckRealize n (ckAppellPolynomial n 1)) (t, 0) = t⁻¹ • 1 := by
  apply (𝔈).injective
  rw [gckInverse, generalizedCKAnalytic_axis, ckRealize_ckAppellPolynomial_axis, pow_one,
    ring_inverse_smul_one]

/-- **`P₁^{−⊙} ⊙ P_k = P_{k−1}`** [DDG23b, Proposition 6.7, (6.5), p. 25], `k ≥ 1`; for `k = 1` off
the hyperplane `x₀ = 0`, where `x₀⁻¹ x₀ = 1`. -/
theorem gckProduct_gckInverse_ckAppellPolynomial (hn : n ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ × EuclideanPoint n} (hp : 2 ≤ k ∨ p.1 ≠ 0) :
    gckProduct (gckInverse (ckRealize n (ckAppellPolynomial n 1)))
      (ckRealize n (ckAppellPolynomial n k)) p = ckRealize n (ckAppellPolynomial n (k - 1)) p := by
  have hf : (fun t => 𝔈 (gckInverse (ckRealize n (ckAppellPolynomial n 1)) (t, 0) *
      ckRealize n (ckAppellPolynomial n k) (t, 0))) = fun t => (t⁻¹ * t ^ k) • 𝔈 1 := by
    funext t
    rw [gckInverse_ckAppellPolynomial_one_axis, ckRealize_ckAppellPolynomial_axis,
      smul_mul_smul_comm, one_mul, map_smul]
  rw [gckProduct, hf, ← generalizedCKAnalytic_pow_smul_one hn]
  rcases hp with hk2 | hp1
  · congr 1
    funext t
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · rw [zero_pow (by omega), zero_pow (by omega), mul_zero]
    · rw [pow_sub₀ _ ht hk, pow_one, mul_comm]
  · apply generalizedCKAnalytic_congr
    filter_upwards [isOpen_ne.mem_nhds hp1] with t ht
    rw [pow_sub₀ _ ht hk, pow_one, mul_comm]

/-- **`P₁^{−⊙} ⊙ P₀ = GCK[x₀⁻¹]`** [DDG23b, Definition 6.6 and (6.6), p. 25]: at `(x₀, 0)` with
`x₀ ≠ 0` it is `x₀⁻¹`, not `0`. -/
theorem gckProduct_gckInverse_one_axis (t : ℝ) :
    gckProduct (gckInverse (ckRealize n (ckAppellPolynomial n 1))) (fun _ => 1) (t, 0) =
      t⁻¹ • 1 := by
  apply (𝔈).injective
  rw [gckProduct, generalizedCKAnalytic_axis, mul_one, gckInverse_ckAppellPolynomial_one_axis]

end CliffordAnalysis

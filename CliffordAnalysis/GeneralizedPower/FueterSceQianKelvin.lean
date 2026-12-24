/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterSceGlobal
public import CliffordAnalysis.GeneralizedPower.FueterSceQianFourier
public import CliffordAnalysis.GeneralizedPower.AppellEstimate

/-!
# Qian's form of the Fueter theorem through the Clifford inversion, odd dimension

[ADW21, Theorem 1.2, p. 5], after Qian (the source's [29]), for odd `n = 2h + 1`, where
`Δ^{(n−1)/2} = Δʰ` is the `h`-th power of the Laplacian `Δ = Δ_{x,n+1}` (`smoothCKLaplacian`);
for even `n` the source uses
the fractional Laplacian, not treated here. `xᵏ`, `k ∈ ℤ`, is the slice function of `zᵏ`
(`smoothAxial (holA zᵏ) (holB zᵏ)`, `GeneralizedPower/FueterSceGlobal.lean`), and the Clifford
inversion `𝔎[f](x) = (x₀ − x)/|x|^{n+1} f((x₀ − x)/|x|²)` is `ckInversion`, an involution off the
origin, `𝔎² = 1` (`ckInversion_ckInversion`, [ADW21, p. 5]). For `k ≥ 1`:

* (1) `Δʰ (x⁻ᵏ)` is monogenic on `ℝ^{n+1} ∖ {0}`
  (`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_zpow_neg`) and homogeneous of degree
  `1 − n − k` (`smoothCKLaplacian_iterate_zpow_neg_smul`);
* (2) `𝔎[Δʰ (x⁻ᵏ)]` is monogenic there (`smoothCKMonogenicOnNhd_ckInversion_zpow_neg`) and
  homogeneous of degree `k − 1` (`ckInversion_smoothCKLaplacian_iterate_zpow_neg_smul`);
* (3) `𝔎[Δʰ (x⁻ᵏ)] = Δʰ x^{n+k−2}` off the origin
  (`eqOn_ckInversion_smoothCKLaplacian_iterate_zpow_neg`), the library's
  `eqOn_smoothCKLaplacian_iterate_pow_ckInversion` [DDG23, (3.3)] read from the other side.

On the way, `x⁻ᵏ = (xᶜ)ᵏ/|x|^{2k}` off the origin (`smoothAxial_holA_holB_zpow_neg_eq_conj_pow`,
[ADW21, p. 16]) and the Clifford–Appell polynomials are homogeneous
(`ckRealize_ckAppellPolynomial_smul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **`x⁻ᵏ = (xᶜ)ᵏ/|x|^{2k}`** [ADW21, proof of Lemma 4.4, p. 16]: off the origin the slice
function of `z⁻ᵏ`, `k ≥ 1`, is `(x₀ − x)ᵏ/|x|^{2k}`. -/
theorem smoothAxial_holA_holB_zpow_neg_eq_conj_pow {k : ℕ} (hk : 0 < k)
    {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    smoothAxial n (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))) p =
      ((ckNormSq p) ^ k)⁻¹ • ckParavectorConj p ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : -(((j + 1 : ℕ)) : ℤ) = -((j : ℤ) + 1) := by push_cast; ring
  rw [e, smoothAxial_holA_holB_zpow_neg_eq hp, ckParavectorInv, smul_pow, inv_pow]

/-- **The Clifford–Appell polynomials are homogeneous**: `Q_j(c x) = cʲ Q_j(x)`, `n ≥ 1`. -/
theorem ckRealize_ckAppellPolynomial_smul (hn : n ≠ 0) (j : ℕ) (c : ℝ)
    (q : ℝ × EuclideanPoint n) :
    ckRealize n (ckAppellPolynomial n j) (c • q) =
      c ^ j • ckRealize n (ckAppellPolynomial n j) q := by
  have h₁ : ckParavector (c • q) = c • ckParavector q := by
    simp [ckParavector, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  have h₂ : ckParavectorConj (c • q) = c • ckParavectorConj q := by
    simp [ckParavectorConj, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
  rw [ckRealize_ckAppellPolynomial_eq_sum hn, ckRealize_ckAppellPolynomial_eq_sum hn,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [h₁, h₂, smul_pow, smul_pow, smul_mul_smul_comm, ← pow_add, Nat.sub_add_cancel hi',
    smul_comm]

/-- `Δʰ x^{2h+j}` is homogeneous of degree `j` on `ℝ^{n+1}`, `n = 2h + 1`. -/
private theorem smoothCKLaplacian_iterate_pow_smul (h j : ℕ) (c : ℝ)
    (q : ℝ × EuclideanPoint (2 * h + 1)) :
    smoothCKLaplacian^[h] (smoothAxial (2 * h + 1) (holA fun z => z ^ (2 * h + j))
        (holB fun z => z ^ (2 * h + j))) (c • q) =
      c ^ ((j : ℕ) : ℝ) • smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (2 * h + j)) (holB fun z => z ^ (2 * h + j))) q := by
  rw [smoothCKLaplacian_iterate_pow_add_eq]
  simp only
  rw [ckRealize_ckAppellPolynomial_smul (by omega), smul_comm, Real.rpow_natCast]

/-- **Theorem 1.2 (1), monogenicity** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`: `Δʰ (x⁻ᵏ)` is
monogenic on `ℝ^{n+1} ∖ {0}`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_zpow_neg (h k : ℕ) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
      (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))))) {p | p ≠ 0} := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => z ^ (-(k : ℤ))) {z : ℂ | z ≠ 0} :=
    fun z hz => (differentiableAt_zpow.2 (Or.inl hz)).differentiableWithinAt
  have hint : ∀ z ∈ {z : ℂ | z ≠ 0}, (fun z : ℂ => z ^ (-(k : ℤ))) (conj z) =
      conj ((fun z : ℂ => z ^ (-(k : ℤ))) z) := fun z _ => (map_zpow₀ (starRingEnd ℂ) z _).symm
  exact (smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic h isOpen_ne hf
    hint).mono fun p (hp : p ∈ {p | p ≠ 0}) => mem_axialDomain_holDomain_ne_zero hp

private theorem ckInversionMap_ne_zero {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    ckInversionMap p ≠ 0 := by
  intro h0
  have h := ckNormSq_ckInversionMap p
  rw [h0] at h
  have : ckNormSq (0 : ℝ × EuclideanPoint n) = 0 := by
    simp [ckNormSq, euclideanNormSq]
  rw [this] at h
  exact (inv_ne_zero (ckNormSq_pos hp).ne') h.symm

/-- **Theorem 1.2 (2), monogenicity** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`: `𝔎[Δʰ (x⁻ᵏ)]` is
monogenic on `ℝ^{n+1} ∖ {0}`. -/
theorem smoothCKMonogenicOnNhd_ckInversion_zpow_neg (h k : ℕ) :
    SmoothCKMonogenicOnNhd (ckInversion (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
      (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ)))))) {p | p ≠ 0} :=
  (smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_zpow_neg h k).ckInversion.mono
    fun _ hp => ⟨hp, ckInversionMap_ne_zero hp⟩

/-- **Theorem 1.2 (3)** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`, `k ≥ 1`:
`𝔎[Δʰ (x⁻ᵏ)] = Δʰ x^{n+k−2}` off the origin. -/
theorem eqOn_ckInversion_smoothCKLaplacian_iterate_zpow_neg (h : ℕ) {k : ℕ} (hk : 0 < k) :
    EqOn (ckInversion (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))))))
      (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1) (holA fun z => z ^ (2 * h + 1 + k - 2))
        (holB fun z => z ^ (2 * h + 1 + k - 2)))) {p | p ≠ 0} := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e₁ : -(((j + 1 : ℕ)) : ℤ) = -((j : ℤ) + 1) := by push_cast; ring
  have e₂ : 2 * h + 1 + (j + 1) - 2 = j + 2 * h := by omega
  rw [e₁, e₂]
  exact (eqOn_smoothCKLaplacian_iterate_pow_ckInversion h j).symm

/-- **Theorem 1.2 (2), homogeneity** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`, `k ≥ 1`:
`𝔎[Δʰ (x⁻ᵏ)]` is homogeneous of degree `k − 1`, `𝔎[Δʰ (x⁻ᵏ)](c x) = c^{k−1} 𝔎[Δʰ (x⁻ᵏ)](x)` for
`c > 0`, `x ≠ 0`. -/
theorem ckInversion_smoothCKLaplacian_iterate_zpow_neg_smul (h : ℕ) {k : ℕ} (hk : 0 < k)
    {c : ℝ} (hc : 0 < c) {p : ℝ × EuclideanPoint (2 * h + 1)} (hp : p ≠ 0) :
    ckInversion (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))))) (c • p) =
      c ^ (k - 1) • ckInversion (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))))) p := by
  have hcp : c • p ≠ 0 := smul_ne_zero hc.ne' hp
  rw [eqOn_ckInversion_smoothCKLaplacian_iterate_zpow_neg h hk hcp,
    eqOn_ckInversion_smoothCKLaplacian_iterate_zpow_neg h hk hp]
  have e : 2 * h + 1 + k - 2 = 2 * h + (k - 1) := by omega
  rw [e, smoothCKLaplacian_iterate_pow_smul h (k - 1) c, Real.rpow_natCast]

/-- **Theorem 1.2 (1), homogeneity** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`, `k ≥ 1`:
`Δʰ (x⁻ᵏ)` is homogeneous of degree `1 − n − k`, `Δʰ (x⁻ᵏ)(c x) = c^{1−n−k} Δʰ (x⁻ᵏ)(x)` for
`c > 0`, `x ≠ 0`. -/
theorem smoothCKLaplacian_iterate_zpow_neg_smul (h : ℕ) {k : ℕ} (hk : 0 < k) {c : ℝ}
    (hc : 0 < c) {p : ℝ × EuclideanPoint (2 * h + 1)} (hp : p ≠ 0) :
    smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ)))) (c • p) =
      c ^ (1 - ((2 * h + 1 : ℕ) : ℝ) - k) • smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ)))) p := by
  set X := smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
    (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))))
  set P := smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
    (holA fun z => z ^ (2 * h + (k - 1))) (holB fun z => z ^ (2 * h + (k - 1))))
  have e : 2 * h + 1 + k - 2 = 2 * h + (k - 1) := by omega
  -- off the origin `X = 𝔎[P]`, since `𝔎² = 1`
  have hXP : ∀ q : ℝ × EuclideanPoint (2 * h + 1), q ≠ 0 → X q = ckInversion P q := by
    intro q hq
    rw [← ckInversion_ckInversion X hq]
    simp only [ckInversion]
    congr 1
    have h3 := eqOn_ckInversion_smoothCKLaplacian_iterate_zpow_neg h hk
      (show ckInversionMap q ∈ {p | p ≠ 0} from ckInversionMap_ne_zero hq)
    rw [e] at h3
    exact h3
  have hP : ∀ c : ℝ, 0 < c → ∀ q, P (c • q) = c ^ ((k - 1 : ℕ) : ℝ) • P q :=
    fun c _ q => smoothCKLaplacian_iterate_pow_smul h (k - 1) c q
  rw [hXP _ (smul_ne_zero hc.ne' hp), hXP _ hp, ckInversion_smul hP hc]
  congr 1
  congr 1
  rw [Nat.cast_sub hk]
  push_cast
  ring

end CliffordAnalysis

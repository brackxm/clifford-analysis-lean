/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Discrete.Dirac
public import ClassicalAnalysis.Grid.MetricMatrix

/-!
# The metric of the forward and backward basis vectors

[BDeSSV09b, §§2, 4, 7]: the metric scalars, the square of `∂` written as in the overview, and the
metric tensors `M` of `(e₁⁺, …, eₘ⁺, e₁⁻, …, eₘ⁻)` and `M̃` of `(e₁, …, eₘ, B₁, …, Bₘ)`. Here:

* `metric_scalars` — with `2Mⱼⱼ = −(eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺)`, `−2Mⱼₖ = eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺`, the three
  assumptions force **`λ + μ = ½` and `g + M = 0`** (p. 59);
* `discreteDirac_sq_overview` — **`∂² = −λ∑ⱼ (Δⱼ⁺Δⱼ⁺ + Δⱼ⁻Δⱼ⁻) + (2λ − 1)∑ⱼ Δⱼ⁺Δⱼ⁻ +
  g ∑_{j≠k} (2Δⱼ⁺Δₖ⁻ − Δⱼ⁻Δₖ⁻ − Δⱼ⁺Δₖ⁺)`** (p. 60); `discreteDirac_sq_mixed` — for `λ = 0`,
  **`∂² = −∑ⱼ Δⱼ⁺Δⱼ⁻ + g ∑_{j≠k} (Δⱼ⁺Δₖ⁻ + Δₖ⁺Δⱼ⁻ − Δⱼ⁻Δₖ⁻ − Δⱼ⁺Δₖ⁺)`** ((3), p. 61);
  `mixedLaplacian_eq_zero` — a function discrete monogenic in all of `ℤᵐ` is annihilated by the
  mixed Laplacian of (3), by the star Laplacian for `g = 0` (p. 63);
* `fbMetric` — **the metric tensor `M`** (p. 61); `anticomm_eq_fbMetric` — its entries are the dot
  products `eᵤ • eᵥ = ½{eᵤ, eᵥ}`; `det_fbMetric` — **`det M = (−1)ᵐ(1 + 4g)ᵐ⁻¹(1 − 4(m − 1)g)/4ᵐ`**;
* `curvMetric` — **the metric tensor `M̃`** (p. 69); `anticomm_eq_curvMetric`, `det_curvMetric` —
  **`det M̃ = (−1)ᵐ(1 + 4g)ᵐ⁻¹(1 − 4(m − 1)g)`**; `rank_curvMetric_quarter`,
  `rank_curvMetric_critical` — **`rank M̃ = m + 1` for `g = −1/4`, `2m − 1` for
  `g = 1/(4(m − 1))`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis Matrix Finset

namespace CliffordAnalysis

variable {m : ℕ} {A : Type*} [Ring A]

/-! ## The metric scalars -/

/-- **[BDeSSV09b, §2], p. 59**: under Assumptions 1–3, with `(eⱼ^±)² = −λ`,
`eⱼ⁺eⱼ⁻ + eⱼ⁻eⱼ⁺ = −2μ` and `eⱼ⁺eₖ⁻ + eₖ⁻eⱼ⁺ = −2M` (`j ≠ k`), one has `λ + μ = ½` and
`g + M = 0`. -/
theorem metric_scalars {R : Type*} [CommRing R] [Algebra R A] [Invertible (2 : R)]
    (hinj : Function.Injective (algebraMap R A)) {g l μ M : R} {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hrefl : ∀ j k, j ≠ k → ep j * em k + em k * ep j = ep k * em j + em j * ep k)
    (he : ∀ j, (ep j + em j) * (ep j + em j) = -1)
    (hee : ∀ j k, j ≠ k → (ep j + em j) * (ep k + em k) + (ep k + em k) * (ep j + em j) = 0)
    (hμ : ∀ j, ep j * em j + em j * ep j = algebraMap R A (-2 * μ))
    (hM : ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (-2 * M)) :
    (∀ _ : Fin m, l + μ = ⅟2) ∧ ∀ j k : Fin m, j ≠ k → g + M = 0 := by
  obtain ⟨h1, h2⟩ := anticomm_of_isotropy hp hm hpp hmm hrefl he hee
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · have := hinj ((h1 j).symm.trans (hμ j))
    exact (invOf_eq_right_inv (by linear_combination this : (2 : R) * (l + μ) = 1)).symm
  · have := hinj ((h2 j k hjk).symm.trans (hM j k hjk))
    rw [← invOf_mul_cancel_left (2 : R) (g + M), (by linear_combination this :
      (2 : R) * (g + M) = 0), mul_zero]

/-! ## The square of `∂` -/

section Square

variable {R : Type*} [CommRing R] [Algebra R A]

/-- **[BDeSSV09b, §2], p. 60**: with `(eⱼ^±)² = −λ`,
`∂² = −λ∑ⱼ (Δⱼ⁺Δⱼ⁺ + Δⱼ⁻Δⱼ⁻) + (2λ − 1)∑ⱼ Δⱼ⁺Δⱼ⁻ + g ∑_{j≠k} (2Δⱼ⁺Δₖ⁻ − Δⱼ⁻Δₖ⁻ − Δⱼ⁺Δₖ⁺)`. -/
theorem discreteDirac_sq_overview {g l : R} {ep em : Fin m → A}
    (hp : ∀ j, ep j * ep j = algebraMap R A (-l)) (hm : ∀ j, em j * em j = algebraMap R A (-l))
    (hpm : ∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * l - 1))
    (hpp : ∀ j k, j ≠ k → ep j * ep k + ep k * ep j = algebraMap R A (-2 * g))
    (hmm : ∀ j k, j ≠ k → em j * em k + em k * em j = algebraMap R A (-2 * g))
    (hpmne : ∀ j k, j ≠ k → ep j * em k + em k * ep j = algebraMap R A (2 * g))
    (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      (-l) • ∑ j, (gridFwd j (gridFwd j f) x + gridBwd j (gridBwd j f) x) +
        (2 * l - 1) • ∑ j, gridFwd j (gridBwd j f) x +
        g • ∑ j, ∑ k ∈ univ.erase j, ((2 : R) • gridFwd j (gridBwd k f) x -
          gridBwd j (gridBwd k f) x - gridFwd j (gridFwd k f) x) := by
  simp_rw [← compl_singleton]
  rw [discreteDirac_sq_general hp hm hpm hpp hmm hpmne, sum_add_distrib, smul_sum, smul_sum,
    ← sum_sum_Ioi_add_eq_sum_sum_off_diag, smul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [gridFwd_comm k j, gridBwd_comm k j, gridFwd_gridBwd_comm k j]
  module

/-- **[BDeSSV09b, (3)], p. 61**: for the forward and backward basis (`λ = 0`),
`∂² = −∑ⱼ Δⱼ⁺Δⱼ⁻ + g ∑_{j≠k} (Δⱼ⁺Δₖ⁻ + Δₖ⁺Δⱼ⁻ − Δⱼ⁻Δₖ⁻ − Δⱼ⁺Δₖ⁺)`. -/
theorem discreteDirac_sq_mixed {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em)
    (f : (Fin m → ℤ) → A) (x : Fin m → ℤ) :
    discreteDirac ep em (discreteDirac ep em f) x =
      -∑ j, gridFwd j (gridBwd j f) x +
        g • ∑ j, ∑ k ∈ univ.erase j, (gridFwd j (gridBwd k f) x + gridFwd k (gridBwd j f) x -
          gridBwd j (gridBwd k f) x - gridFwd j (gridFwd k f) x) := by
  have hp : ∀ j, ep j * ep j = algebraMap R A (-0) := fun j => by
    rw [h.ep_mul_self, neg_zero, map_zero]
  have hm : ∀ j, em j * em j = algebraMap R A (-0) := fun j => by
    rw [h.em_mul_self, neg_zero, map_zero]
  have hpm : ∀ j, ep j * em j + em j * ep j = algebraMap R A (2 * 0 - 1) := fun j => by
    rw [h.ep_em, mul_zero, zero_sub, map_neg, map_one]
  simp_rw [← compl_singleton]
  rw [discreteDirac_sq_general hp hm hpm h.ep_ep h.em_em h.ep_em_ne,
    ← sum_sum_Ioi_add_eq_sum_sum_off_diag]
  simp only [neg_zero, zero_smul, zero_add, mul_zero, zero_sub, neg_one_smul, sum_neg_distrib]
  congr 1
  rw [Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [gridFwd_comm k j, gridBwd_comm k j, gridFwd_gridBwd_comm k j, gridFwd_gridBwd_comm j k]
  module

/-- **[BDeSSV09b, §4], p. 63**: discrete monogenicity refines discrete harmonicity: a function
discrete monogenic in all of `ℤᵐ` is annihilated by the mixed Laplacian of (3),
`((4(m − 1)g − 1)Δ* − 2g ∑_{j<k} Δ̃ⱼₖ)f = 0`. -/
theorem mixedLaplacian_eq_zero {g : R} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em Set.univ f) (x : Fin m → ℤ) :
    (4 * ((m : R) - 1) * g - 1) • gridStarLaplacian f x -
      (2 * g) • ∑ j, ∑ k ∈ Ioi j, gridCrossLaplacian j k f x = 0 := by
  rw [← discreteDirac_sq h]
  have h0 : discreteDirac ep em f = 0 := funext fun y =>
    (isDiscreteMonogenicOn_iff ep em _ f).1 hf y (Set.mem_univ y)
  rw [h0]
  simp [discreteDirac_apply, gridFwd, gridBwd]

/-- **[BDeSSV09b, §4], p. 63**: for `g = 0` a function discrete monogenic in all of `ℤᵐ` is star
harmonic. -/
theorem starLaplacian_eq_zero {ep em : Fin m → A} (h : IsForwardBackwardBasis (0 : R) ep em)
    {f : (Fin m → ℤ) → A} (hf : IsDiscreteMonogenicOn ep em Set.univ f) (x : Fin m → ℤ) :
    gridStarLaplacian f x = 0 := by
  have := mixedLaplacian_eq_zero h hf x
  simpa using this

end Square

/-! ## The metric tensors -/

section Metric

variable {F : Type*} [Field F] [CharZero F] [Algebra F A]

/-- **The metric tensor `M`** of `(e₁⁺, …, eₘ⁺, e₁⁻, …, eₘ⁻)` [BDeSSV09b, §2, p. 61]: diagonal
blocks `0` on the diagonal and `−g` off it, off-diagonal blocks `−½` on the diagonal and `g` off
it. -/
def fbMetric (m : ℕ) (g : F) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F :=
  fromBlocks (g • 1 + (-g) • onesMatrix m) ((-1 / 2 - g) • 1 + g • onesMatrix m)
    ((-1 / 2 - g) • 1 + g • onesMatrix m) (g • 1 + (-g) • onesMatrix m)

omit [CharZero F] in
theorem fbMetric_apply (g : F) (j k : Fin m) :
    fbMetric m g (Sum.inl j) (Sum.inl k) = (if j = k then 0 else -g) ∧
      fbMetric m g (Sum.inl j) (Sum.inr k) = (if j = k then -1 / 2 else g) ∧
      fbMetric m g (Sum.inr j) (Sum.inl k) = (if j = k then -1 / 2 else g) ∧
      fbMetric m g (Sum.inr j) (Sum.inr k) = (if j = k then 0 else -g) := by
  by_cases h : j = k <;> simp [fbMetric, onesMatrix, h]

/-- **The entries of `M` are the dot products** `eᵤ • eᵥ = ½(eᵤeᵥ + eᵥeᵤ)`
[BDeSSV09b, §2, p. 60]. -/
theorem anticomm_eq_fbMetric {g : F} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em)
    (a b : Fin m ⊕ Fin m) :
    Sum.elim ep em a * Sum.elim ep em b + Sum.elim ep em b * Sum.elim ep em a =
      algebraMap F A (2 * fbMetric m g a b) := by
  have hM := fbMetric_apply (m := m) g
  have h2 : (2 : F) * (-1 / 2) = -1 := by field_simp
  rcases a with j | j <;> rcases b with k | k <;> by_cases hjk : j = k
  · subst hjk; simp [(hM j j).1, h.ep_mul_self]
  · simp [(hM j k).1, hjk, h.ep_ep j k hjk]
  · subst hjk; simp [(hM j j).2.1, h.ep_em, h2]
  · simp [(hM j k).2.1, hjk, h.ep_em_ne j k hjk]
  · subst hjk; simp [(hM j j).2.2.1, h.em_ep, h2]
  · simp [(hM j k).2.2.1, hjk, h.em_ep_ne hjk]
  · subst hjk; simp [(hM j j).2.2.2, h.em_mul_self]
  · simp [(hM j k).2.2.2, hjk, h.em_em j k hjk]

/-- **`det M = (−1)ᵐ(1 + 4g)ᵐ⁻¹(1 − 4(m − 1)g)/4ᵐ`** [BDeSSV09b, §2, p. 61] (`m ≥ 1`). -/
theorem det_fbMetric (hm : 0 < m) (g : F) :
    (fbMetric m g).det =
      (-1) ^ m * (1 + 4 * g) ^ (m - 1) * (1 - 4 * ((m : F) - 1) * g) / 4 ^ m := by
  rw [fbMetric, det_fromBlocks_self]
  have e1 : (g • (1 : Matrix (Fin m) (Fin m) F) + (-g) • onesMatrix m) +
      ((-1 / 2 - g) • 1 + g • onesMatrix m) = (-1 / 2 : F) • 1 + (0 : F) • onesMatrix m := by
    rw [zero_smul, add_zero]; module
  have e2 : (g • (1 : Matrix (Fin m) (Fin m) F) + (-g) • onesMatrix m) -
      ((-1 / 2 - g) • 1 + g • onesMatrix m) =
        (1 / 2 + 2 * g : F) • 1 + (-2 * g) • onesMatrix m := by
    module
  rw [e1, e2, det_smul_one_add_smul_onesMatrix, det_smul_one_add_smul_onesMatrix]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have key : (-1 / 2 : F) ^ n * (1 / 2 + 2 * g) ^ n * 4 ^ n = (-1) ^ n * (1 + 4 * g) ^ n := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
  simp only [Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp
  linear_combination (16 * (n : F) * g - 4) * key

/-- **The metric tensor `M̃`** of `(e₁, …, eₘ, B₁, …, Bₘ)` [BDeSSV09b, §7, p. 69]: `−1` on the
first block, `1` on the diagonal and `−4g` off it on the second. -/
def curvMetric (m : ℕ) (g : F) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F :=
  fromBlocks (-1) 0 0 ((1 + 4 * g) • 1 + (-4 * g) • onesMatrix m)

omit [CharZero F] in
/-- **The entries of `M̃` are the dot products of `eⱼ = eⱼ⁺ + eⱼ⁻` and `Bⱼ = eⱼ⁺ − eⱼ⁻`**
[BDeSSV09b, §7, (10)–(11), p. 68]. -/
theorem anticomm_eq_curvMetric {g : F} {ep em : Fin m → A} (h : IsForwardBackwardBasis g ep em)
    (a b : Fin m ⊕ Fin m) :
    Sum.elim (ep + em) (ep - em) a * Sum.elim (ep + em) (ep - em) b +
        Sum.elim (ep + em) (ep - em) b * Sum.elim (ep + em) (ep - em) a =
      algebraMap F A (2 * curvMetric m g a b) := by
  rcases a with j | j <;> rcases b with k | k <;> by_cases hjk : j = k
  · subst hjk
    simp [curvMetric, h.sum_mul_self]
    rw [map_ofNat]; norm_num
  · simp [curvMetric, hjk, h.sum_anticomm hjk]
  · subst hjk; simp [curvMetric, h.sum_curv_anticomm]
  · simp [curvMetric, h.sum_curv_anticomm]
  · subst hjk; simp [curvMetric, add_comm, h.sum_curv_anticomm]
  · simp [curvMetric, add_comm, h.sum_curv_anticomm]
  · subst hjk; simp [curvMetric, onesMatrix, h.curv_mul_self]
    rw [map_ofNat]; norm_num
  · simp [curvMetric, onesMatrix, hjk, h.curv_anticomm hjk]
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring

omit [CharZero F] in
/-- **`det M̃ = (−1)ᵐ(1 + 4g)ᵐ⁻¹(1 − 4(m − 1)g)`** [BDeSSV09b, §7, p. 69] (`m ≥ 1`). -/
theorem det_curvMetric (hm : 0 < m) (g : F) :
    (curvMetric m g).det = (-1) ^ m * (1 + 4 * g) ^ (m - 1) * (1 - 4 * ((m : F) - 1) * g) := by
  rw [curvMetric, det_fromBlocks_zero₂₁, det_smul_one_add_smul_onesMatrix, det_neg, det_one,
    Fintype.card_fin, mul_one]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  push_cast
  ring

/-- **For `g = −1/4`, `rank M̃ = m + 1`** [BDeSSV09b, §7, p. 69] (`m ≥ 1`). -/
theorem rank_curvMetric_quarter (hm : 0 < m) : (curvMetric m (-1 / 4 : F)).rank = m + 1 := by
  rw [curvMetric, rank_fromBlocks_neg_one]
  have : (1 + 4 * (-1 / 4 : F)) • (1 : Matrix (Fin m) (Fin m) F) +
      (-4 * (-1 / 4 : F)) • onesMatrix m = onesMatrix m := by
    rw [show (1 + 4 * (-1 / 4 : F)) = 0 by ring, show (-4 * (-1 / 4 : F)) = 1 by ring]
    simp
  rw [this, rank_onesMatrix hm]

/-- **For `g = 1/(4(m − 1))`, `rank M̃ = 2m − 1`** [BDeSSV09b, §7, p. 69] (`m ≥ 2`). -/
theorem rank_curvMetric_critical (hm : 2 ≤ m) :
    (curvMetric m (1 / (4 * ((m : F) - 1)))).rank = 2 * m - 1 := by
  have hm1 : ((m : F) - 1) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : m ≠ 1))
  have hc : 1 + 4 * (1 / (4 * ((m : F) - 1))) = m / (m - 1) := by field_simp; ring
  rw [curvMetric, rank_fromBlocks_neg_one, rank_smul_one_add_smul_onesMatrix]
  · omega
  · rw [hc]; exact div_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) hm1
  · field_simp
    ring

end Metric

end CliffordAnalysis

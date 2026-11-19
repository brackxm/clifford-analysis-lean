/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HessianTraceCoordMul
public import ClassicalAnalysis.SpecialFunctions.ComplexPochhammer

/-!
# The powers of `x` against the powers of the Dirac operator on `δ`

[BDeS04b, Lemma 3.1 and Remark 3.2]. With `∂² = −Δ`, the distributions `∂^{2l}δ` and `∂^{2l+1}δ` act on a
real test function by `⟨∂^{2l}δ, φ⟩ = ((−Δ)ˡφ)(0)` and `⟨∂^{2l+1}δ, φ⟩ = −∑ⱼ eⱼ ∂ⱼ(−Δ)ˡφ(0)`, and
`x^{2k} = (−1)ᵏ|x|^{2k}`, `x^{2k+1} = (−1)ᵏ|x|^{2k} x`; so the lemma is a statement about
`Δˡ(|y|^{2k} φ)`, `Δˡ(|y|^{2k} yⱼ φ)` and their first derivatives at the origin. Everything rests on
the three first-power identities of the source's proof,

* `hessianTrace_iterate_coord_mul_zero` (`Spherical/HessianTraceCoordMul.lean`) — `Δˡ(yₐψ)(0) = 2l ∂ₐΔ^{l−1}ψ(0)` (`x∂^{2l}δ = 2l∂^{2l−1}δ`);
* `sum_coordDeriv_iterate_hessianTrace_coord_mul_zero` — `∑ₐ ∂ₐΔˡ(yₐψ)(0) = (m + 2l)Δˡψ(0)` (the
  scalar part of `x∂^{2l+1}δ = (m + 2l)∂^{2l}δ`);
* `coordDeriv_iterate_hessianTrace_coord_mul_zero_comm` — `∂ₐΔˡ(y_bψ)(0) = ∂_bΔˡ(yₐψ)(0)` (its
  bivector part, and `x∂^{2l+1}δ = ∂^{2l+1}δ x`),

through `|y|²χ = ∑ₐ yₐ(yₐχ)`:

* `iterate_hessianTrace_normSq_mul_zero` — `Δ^{l+1}(|y|²χ)(0) = 2(l + 1)(m + 2l)Δˡχ(0)`;
* `coordDeriv_iterate_hessianTrace_normSq_mul_zero` —
  `∂ⱼΔ^{l+1}(|y|²χ)(0) = 2(l + 1)(m + 2l + 2)∂ⱼΔˡχ(0)`;
* `iterate_hessianTrace_normSqPow_mul_zero`, …,
  `sum_coordDeriv_iterate_hessianTrace_normSqPow_mul_coord_mul_zero` — the four formulas of
  Lemma 3.1 with their products;
  `iterate_hessianTrace_normSqPow_self_mul_zero`,
  `sum_coordDeriv_iterate_hessianTrace_normSqPow_self_mul_coord_mul_zero`,
  `iterate_hessianTrace_normSqPow_self_mul_coord_mul_zero`,
  `coordDeriv_iterate_hessianTrace_normSqPow_succ_self_mul_zero` — Remark 3.2.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-- `|y|^{2k} = (∑ᵢ yᵢ²)ᵏ` as a function on `EuclideanPoint m`. -/
def normSqPow (m k : ℕ) (y : EuclideanPoint m) : ℝ := (∑ i, y i ^ 2) ^ k

theorem contDiff_normSqPow (k : ℕ) : ContDiff ℝ ∞ (normSqPow m k) := by
  unfold normSqPow
  exact (ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).pow 2).pow k

theorem contDiff_coord_mul {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (a : Fin m) :
    ContDiff ℝ ∞ (fun y => y a * ψ y) :=
  (contDiff_apply ℝ (fun _ => ℝ) a).mul hψ

/-- `Δ` of a finite sum. -/
theorem hessianTrace_fin_sum {f : Fin m → EuclideanPoint m → ℝ} (hf : ∀ a, ContDiff ℝ ∞ (f a)) :
    hessianTrace (fun y => ∑ a, f a y) = fun y => ∑ a, hessianTrace (f a) y := by
  rw [hessianTrace_eq_sum_coordDeriv (ContDiff.sum fun a _ => hf a)]
  simp_rw [coordDeriv_sum hf]
  have h : ∀ x : Fin m, coordDeriv x (fun y => ∑ i, coordDeriv x (f i) y) =
      fun y => ∑ i, coordDeriv x (coordDeriv x (f i)) y := fun x =>
    coordDeriv_sum (fun i => contDiff_coordDeriv (hf i) x) x
  simp only [h]
  funext y
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hessianTrace_eq_sum_coordDeriv (hf a)]

/-- `Δˡ` of a finite sum. -/
theorem iterate_hessianTrace_sum {f : Fin m → EuclideanPoint m → ℝ} (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (l : ℕ) : hessianTrace^[l] (fun y => ∑ a, f a y) = fun y => ∑ a, hessianTrace^[l] (f a) y := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih,
      hessianTrace_fin_sum fun a => contDiff_hessianTrace_iterate (hf a) l]
    funext y
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.iterate_succ_apply']

/-- `∂ᵢΔˡ(yₐψ)(0) = δᵢₐ Δˡψ(0) + 2l ∂ᵢ∂ₐΔ^{l−1}ψ(0)`. -/
theorem coordDeriv_iterate_hessianTrace_coord_mul_zero {ψ : EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (i a : Fin m) (l : ℕ) :
    coordDeriv i (hessianTrace^[l + 1] (fun y => y a * ψ y)) 0 =
      (if a = i then 1 else 0) * hessianTrace^[l + 1] ψ 0 +
        2 * (l + 1 : ℕ) * coordDeriv i (coordDeriv a (hessianTrace^[l] ψ)) 0 := by
  have hA := contDiff_hessianTrace_iterate hψ (l + 1)
  have hB := contDiff_coordDeriv (contDiff_hessianTrace_iterate hψ l) a
  rw [hessianTrace_iterate_coord_mul hψ a l, coordDeriv_add_const_mul
    (contDiff_coord_mul hA a) hB, coordDeriv_coord_mul hA]
  simp

/-- **The scalar part of `x ∂^{2l+1}δ = (m + 2l) ∂^{2l}δ`**: `∑ₐ ∂ₐΔˡ(yₐψ)(0) = (m + 2l)Δˡψ(0)`. -/
theorem sum_coordDeriv_iterate_hessianTrace_coord_mul_zero {ψ : EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (l : ℕ) :
    ∑ a, coordDeriv a (hessianTrace^[l] (fun y => y a * ψ y)) 0 =
      (m + 2 * l : ℝ) * hessianTrace^[l] ψ 0 := by
  rcases l with _ | l
  · simp only [Function.iterate_zero, id, Nat.cast_zero, mul_zero, add_zero]
    simp_rw [coordDeriv_coord_mul hψ]
    simp
  · simp_rw [coordDeriv_iterate_hessianTrace_coord_mul_zero hψ]
    have hsum : (∑ a : Fin m, coordDeriv a (coordDeriv a (hessianTrace^[l] ψ)) 0) =
        hessianTrace^[l + 1] ψ 0 := by
      rw [Function.iterate_succ_apply',
        hessianTrace_eq_sum_coordDeriv (contDiff_hessianTrace_iterate hψ l)]
    have h2 : ∑ x : Fin m, 2 * ((l + 1 : ℕ) : ℝ) * coordDeriv x (coordDeriv x (hessianTrace^[l] ψ)) 0 =
        2 * ((l + 1 : ℕ) : ℝ) * hessianTrace^[l + 1] ψ 0 := by
      rw [← Finset.mul_sum, hsum]
    rw [Finset.sum_add_distrib, h2]
    simp only [ite_true, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring_nf

/-- **The bivector part of `x ∂^{2l+1}δ`, and `x ∂^{2l+1}δ = ∂^{2l+1}δ x`**:
`∂ₐΔˡ(y_bψ)(0) = ∂_bΔˡ(yₐψ)(0)`. -/
theorem coordDeriv_iterate_hessianTrace_coord_mul_zero_comm {ψ : EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (a b : Fin m) (l : ℕ) :
    coordDeriv a (hessianTrace^[l] (fun y => y b * ψ y)) 0 =
      coordDeriv b (hessianTrace^[l] (fun y => y a * ψ y)) 0 := by
  rcases l with _ | l
  · simp only [Function.iterate_zero, id]
    rw [coordDeriv_coord_mul hψ, coordDeriv_coord_mul hψ]
    simp [eq_comm]
  · rw [coordDeriv_iterate_hessianTrace_coord_mul_zero hψ, coordDeriv_iterate_hessianTrace_coord_mul_zero hψ,
      coordDeriv_comm (contDiff_hessianTrace_iterate hψ l)]
    simp [eq_comm]

/-- `|y|^{2k+2}χ = ∑ₐ yₐ(yₐ|y|^{2k}χ)`. -/
theorem normSqPow_succ_mul (k : ℕ) (χ : EuclideanPoint m → ℝ) :
    (fun y => normSqPow m (k + 1) y * χ y) =
      fun y => ∑ a, y a * (y a * (normSqPow m k y * χ y)) := by
  funext y
  simp only [normSqPow, pow_succ, ← mul_assoc, ← Finset.sum_mul]
  ring_nf

/-- **`Δ^{l+1}(|y|²χ)(0) = 2(l + 1)(m + 2l)Δˡχ(0)`** (`x² ∂^{2l+2}δ` through the first powers). -/
theorem iterate_hessianTrace_normSq_mul_zero {χ : EuclideanPoint m → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (l : ℕ) :
    hessianTrace^[l + 1] (fun y => normSqPow m 1 y * χ y) 0 =
      2 * (l + 1 : ℕ) * (m + 2 * l : ℝ) * hessianTrace^[l] χ 0 := by
  rw [normSqPow_succ_mul 0, iterate_hessianTrace_sum fun a =>
    contDiff_coord_mul (contDiff_coord_mul ((contDiff_normSqPow 0).mul hχ) a) a]
  simp_rw [hessianTrace_iterate_coord_mul_zero (contDiff_coord_mul ((contDiff_normSqPow 0).mul hχ) _)]
  rw [← Finset.mul_sum]
  simp only [normSqPow, pow_zero, one_mul]
  rw [sum_coordDeriv_iterate_hessianTrace_coord_mul_zero hχ]
  ring_nf

/-- **`∂ⱼΔ^{l+1}(|y|²χ)(0) = 2(l + 1)(m + 2l + 2)∂ⱼΔˡχ(0)`**. -/
theorem coordDeriv_iterate_hessianTrace_normSq_mul_zero {χ : EuclideanPoint m → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (j : Fin m) (l : ℕ) :
    coordDeriv j (hessianTrace^[l + 1] (fun y => normSqPow m 1 y * χ y)) 0 =
      2 * (l + 1 : ℕ) * (m + 2 * (l + 1) : ℝ) * coordDeriv j (hessianTrace^[l] χ) 0 := by
  have hfun : (fun y => normSqPow m 1 y * χ y) = fun y => ∑ a, y a * (y a * χ y) := by
    funext y
    simp only [normSqPow, pow_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring_nf
  have hs : ∀ a, ContDiff ℝ ∞ (fun y : EuclideanPoint m => y a * (y a * χ y)) := fun a =>
    contDiff_coord_mul (contDiff_coord_mul hχ a) a
  rw [hfun, iterate_hessianTrace_sum hs,
    coordDeriv_sum (fun a => contDiff_hessianTrace_iterate (hs a) (l + 1))]
  have hswap : ∀ a, coordDeriv j (hessianTrace^[l + 1] (fun y => y a * (y a * χ y))) 0 =
      coordDeriv a (hessianTrace^[l + 1] (fun y => y a * (y j * χ y))) 0 := fun a => by
    rw [coordDeriv_iterate_hessianTrace_coord_mul_zero_comm (contDiff_coord_mul hχ a) j a]
    congr 3
    funext y; ring
  simp_rw [hswap]
  rw [sum_coordDeriv_iterate_hessianTrace_coord_mul_zero (contDiff_coord_mul hχ j),
    hessianTrace_iterate_coord_mul_zero hχ]
  push_cast
  ring_nf

theorem normSqPow_succ_mul' (k : ℕ) (χ : EuclideanPoint m → ℝ) :
    (fun y => normSqPow m (k + 1) y * χ y) =
      fun y => normSqPow m 1 y * (normSqPow m k y * χ y) := by
  funext y
  simp only [normSqPow, pow_succ]
  ring_nf

theorem normSqPow_zero_mul (χ : EuclideanPoint m → ℝ) :
    (fun y => normSqPow m 0 y * χ y) = χ := by
  funext y; simp [normSqPow]

variable {φ : EuclideanPoint m → ℝ}

/-- **[BDeS04b, Lemma 3.1 (i)], the identity behind `x^{2k}∂^{2l}δ`**:
`Δˡ(|y|^{2k}φ)(0) = (2l)(2l − 2)⋯(2l − 2k + 2)(m + 2l − 2)⋯(m + 2l − 2k) Δ^{l−k}φ(0)`. -/
theorem iterate_hessianTrace_normSqPow_mul_zero (hφ : ContDiff ℝ ∞ φ) :
    ∀ k l : ℕ, k ≤ l → hessianTrace^[l] (fun y => normSqPow m k y * φ y) 0 =
      evenDescProd l k * shiftDescProd (m + 2 * l - 2) k * hessianTrace^[l - k] φ 0
  | 0, l, _ => by simp [normSqPow_zero_mul, evenDescProd, shiftDescProd]
  | k + 1, l, hkl => by
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [normSqPow_succ_mul', iterate_hessianTrace_normSq_mul_zero
      ((contDiff_normSqPow k).mul hφ), iterate_hessianTrace_normSqPow_mul_zero hφ k l (by omega),
          evenDescProd_succ,
      show (m : ℝ) + 2 * ((l + 1 : ℕ) : ℝ) - 2 = (m + 2 * l - 2) + 2 by push_cast; ring,
      shiftDescProd_succ, show l + 1 - (k + 1) = l - k by omega]
    ring_nf

@[deprecated (since := "2026-11-18")] alias lemma_3_1_i_core :=
  iterate_hessianTrace_normSqPow_mul_zero

/-- **[BDeS04b, Lemma 3.1 (ii)], the identity behind `x^{2k−1}∂^{2l}δ`**, `k ≥ 1`:
`Δˡ(|y|^{2k−2}yⱼφ)(0) = (2l)⋯(2l − 2k + 2)(m + 2l − 2)⋯(m + 2l − 2k + 2) ∂ⱼΔ^{l−k}φ(0)`. -/
theorem iterate_hessianTrace_normSqPow_mul_coord_mul_zero (hφ : ContDiff ℝ ∞ φ) (j : Fin m) :
    ∀ k l : ℕ, k + 1 ≤ l → hessianTrace^[l] (fun y => normSqPow m k y * (y j * φ y)) 0 =
      evenDescProd l (k + 1) * shiftDescProd (m + 2 * l - 2) k *
        coordDeriv j (hessianTrace^[l - (k + 1)] φ) 0
  | 0, l, hl => by
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [normSqPow_zero_mul, hessianTrace_iterate_coord_mul_zero hφ]
    simp [evenDescProd, shiftDescProd]
  | k + 1, l, hkl => by
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [normSqPow_succ_mul', iterate_hessianTrace_normSq_mul_zero
      ((contDiff_normSqPow k).mul (contDiff_coord_mul hφ j)),
          iterate_hessianTrace_normSqPow_mul_coord_mul_zero hφ j k l (by omega),
      evenDescProd_succ,
      show (m : ℝ) + 2 * ((l + 1 : ℕ) : ℝ) - 2 = (m + 2 * l - 2) + 2 by push_cast; ring,
      shiftDescProd_succ, show l + 1 - (k + 1 + 1) = l - (k + 1) by omega]
    ring_nf

@[deprecated (since := "2026-11-18")] alias lemma_3_1_ii_core :=
  iterate_hessianTrace_normSqPow_mul_coord_mul_zero

/-- **[BDeS04b, Lemma 3.1 (iii)], the identity behind `x^{2k}∂^{2l+1}δ`**:
`∂ⱼΔˡ(|y|^{2k}φ)(0) = (2l)⋯(2l − 2k + 2)(m + 2l)(m + 2l − 2)⋯(m + 2l − 2k + 2) ∂ⱼΔ^{l−k}φ(0)`. -/
theorem coordDeriv_iterate_hessianTrace_normSqPow_mul_zero (hφ : ContDiff ℝ ∞ φ) (j : Fin m) :
    ∀ k l : ℕ, k ≤ l → coordDeriv j (hessianTrace^[l] (fun y => normSqPow m k y * φ y)) 0 =
      evenDescProd l k * shiftDescProd (m + 2 * l) k * coordDeriv j (hessianTrace^[l - k] φ) 0
  | 0, l, _ => by simp [normSqPow_zero_mul, evenDescProd, shiftDescProd]
  | k + 1, l, hkl => by
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [normSqPow_succ_mul', coordDeriv_iterate_hessianTrace_normSq_mul_zero
      ((contDiff_normSqPow k).mul hφ), coordDeriv_iterate_hessianTrace_normSqPow_mul_zero hφ j k l
          (by omega), evenDescProd_succ,
      show (m : ℝ) + 2 * ((l + 1 : ℕ) : ℝ) = (m + 2 * l) + 2 by push_cast; ring,
      shiftDescProd_succ, show l + 1 - (k + 1) = l - k by omega]
    push_cast
    ring_nf

@[deprecated (since := "2026-11-18")] alias lemma_3_1_iii_core :=
  coordDeriv_iterate_hessianTrace_normSqPow_mul_zero

/-- **[BDeS04b, Lemma 3.1 (iv)], the identity behind `x^{2k+1}∂^{2l+1}δ`, scalar part**:
`∑ₐ ∂ₐΔˡ(|y|^{2k}yₐφ)(0) = (2l)⋯(2l − 2k + 2)(m + 2l)(m + 2l − 2)⋯(m + 2l − 2k) Δ^{l−k}φ(0)`. -/
theorem sum_coordDeriv_iterate_hessianTrace_normSqPow_mul_coord_mul_zero (hφ : ContDiff ℝ ∞ φ)
    (k l : ℕ) (hkl : k ≤ l) :
    ∑ a, coordDeriv a (hessianTrace^[l] (fun y => normSqPow m k y * (y a * φ y))) 0 =
      evenDescProd l k * shiftDescProd (m + 2 * l) (k + 1) * hessianTrace^[l - k] φ 0 := by
  have h : ∀ a : Fin m, (fun y => normSqPow m k y * (y a * φ y)) =
      fun y => y a * (normSqPow m k y * φ y) := fun a => by funext y; ring
  simp_rw [h]
  rw [sum_coordDeriv_iterate_hessianTrace_coord_mul_zero ((contDiff_normSqPow k).mul hφ),
    iterate_hessianTrace_normSqPow_mul_zero hφ k l hkl,
    show (m : ℝ) + 2 * l = (m + 2 * l - 2) + 2 by ring,
    shiftDescProd_succ]
  ring_nf

@[deprecated (since := "2026-11-18")] alias lemma_3_1_iv_core :=
  sum_coordDeriv_iterate_hessianTrace_normSqPow_mul_coord_mul_zero

/-- **[BDeS04b, Lemma 3.1 (iv)], bivector part, and `x^{2k+1}∂^{2l+1}δ = ∂^{2l+1}δ x^{2k+1}`**:
`∂ₐΔˡ(|y|^{2k}y_bφ)(0) = ∂_bΔˡ(|y|^{2k}yₐφ)(0)`. -/
theorem coordDeriv_iterate_hessianTrace_normSqPow_mul_coord_mul_zero_comm (hφ : ContDiff ℝ ∞ φ)
    (k l : ℕ) (a b : Fin m) :
    coordDeriv a (hessianTrace^[l] (fun y => normSqPow m k y * (y b * φ y))) 0 =
      coordDeriv b (hessianTrace^[l] (fun y => normSqPow m k y * (y a * φ y))) 0 := by
  have h : ∀ c : Fin m, (fun y => normSqPow m k y * (y c * φ y)) =
      fun y => y c * (normSqPow m k y * φ y) := fun c => by funext y; ring
  rw [h, h, coordDeriv_iterate_hessianTrace_coord_mul_zero_comm ((contDiff_normSqPow k).mul hφ)]

@[deprecated (since := "2026-11-18")] alias lemma_3_1_iv_comm :=
  coordDeriv_iterate_hessianTrace_normSqPow_mul_coord_mul_zero_comm

/-- **[BDeS04b, Remark 3.2]: `x^{2l}∂^{2l}δ = 2^{2l} l! Γ(m/2 + l)/Γ(m/2) δ`**:
`Δˡ(|y|^{2l}φ)(0) = 2^{2l} l! Γ(m/2 + l)/Γ(m/2) φ(0)`. -/
theorem iterate_hessianTrace_normSqPow_self_mul_zero (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (l : ℕ) :
    hessianTrace^[l] (fun y => normSqPow m l y * φ y) 0 =
      2 ^ (2 * l) * l.factorial * (Real.Gamma (m / 2 + l) / Real.Gamma (m / 2)) * φ 0 := by
  rw [iterate_hessianTrace_normSqPow_mul_zero hφ l l le_rfl, evenDescProd_self,
      shiftDescProd_eq_Gamma hm, Nat.sub_self,
    Function.iterate_zero, id, show (2 : ℝ) ^ (2 * l) = 2 ^ l * 2 ^ l by rw [two_mul, pow_add]]
  ring_nf

@[deprecated (since := "2026-11-18")] alias remark_3_2_even :=
  iterate_hessianTrace_normSqPow_self_mul_zero

/-- **[BDeS04b, Remark 3.2]: `x^{2l+1}∂^{2l+1}δ = 2^{2l+1} l! Γ(m/2 + l + 1)/Γ(m/2) δ`**, scalar part. -/
theorem sum_coordDeriv_iterate_hessianTrace_normSqPow_self_mul_coord_mul_zero (hm : 0 < m)
    (hφ : ContDiff ℝ ∞ φ) (l : ℕ) :
    ∑ a, coordDeriv a (hessianTrace^[l] (fun y => normSqPow m l y * (y a * φ y))) 0 =
      2 ^ (2 * l + 1) * l.factorial * (Real.Gamma (m / 2 + l + 1) / Real.Gamma (m / 2)) * φ 0 := by
  rw [sum_coordDeriv_iterate_hessianTrace_normSqPow_mul_coord_mul_zero hφ l l le_rfl,
      evenDescProd_self,
    show (m : ℝ) + 2 * l = m + 2 * ((l + 1 : ℕ) : ℝ) - 2 by push_cast; ring,
    shiftDescProd_eq_Gamma hm, Nat.sub_self, Function.iterate_zero, id]
  push_cast
  ring_nf

@[deprecated (since := "2026-11-18")] alias remark_3_2_odd :=
  sum_coordDeriv_iterate_hessianTrace_normSqPow_self_mul_coord_mul_zero

/-- **[BDeS04b, Remark 3.2]: `x^{2l+1}∂^{2l}δ = 0`**, coordinatewise:
`Δˡ(|y|^{2l}yⱼφ)(0) = 0`. -/
theorem iterate_hessianTrace_normSqPow_self_mul_coord_mul_zero (hφ : ContDiff ℝ ∞ φ) (j : Fin m) :
    ∀ l : ℕ, hessianTrace^[l] (fun y => normSqPow m l y * (y j * φ y)) 0 = 0
  | 0 => by simp [normSqPow]
  | l + 1 => by
    rw [normSqPow_succ_mul', iterate_hessianTrace_normSq_mul_zero
      ((contDiff_normSqPow l).mul (contDiff_coord_mul hφ j)),
          iterate_hessianTrace_normSqPow_self_mul_coord_mul_zero hφ j l,
      mul_zero]

@[deprecated (since := "2026-11-18")] alias remark_3_2_vanish_even :=
  iterate_hessianTrace_normSqPow_self_mul_coord_mul_zero

/-- **[BDeS04b, Remark 3.2]: `x^{2l+2}∂^{2l+1}δ = 0`**, coordinatewise:
`∂ⱼΔˡ(|y|^{2l+2}φ)(0) = 0`. -/
theorem coordDeriv_iterate_hessianTrace_normSqPow_succ_self_mul_zero (hφ : ContDiff ℝ ∞ φ)
    (j : Fin m) :
    ∀ l : ℕ, coordDeriv j (hessianTrace^[l] (fun y => normSqPow m (l + 1) y * φ y)) 0 = 0
  | 0 => by
    simp only [Function.iterate_zero, id]
    rw [normSqPow_succ_mul 0, coordDeriv_sum fun a =>
      contDiff_coord_mul (contDiff_coord_mul ((contDiff_normSqPow 0).mul hφ) a) a]
    simp_rw [coordDeriv_coord_mul (contDiff_coord_mul ((contDiff_normSqPow 0).mul hφ) _)]
    simp
  | l + 1 => by
    rw [normSqPow_succ_mul', coordDeriv_iterate_hessianTrace_normSq_mul_zero
      ((contDiff_normSqPow (l + 1)).mul hφ),
          coordDeriv_iterate_hessianTrace_normSqPow_succ_self_mul_zero hφ j l, mul_zero]

@[deprecated (since := "2026-11-18")] alias remark_3_2_vanish_odd :=
  coordDeriv_iterate_hessianTrace_normSqPow_succ_self_mul_zero

end CliffordAnalysis

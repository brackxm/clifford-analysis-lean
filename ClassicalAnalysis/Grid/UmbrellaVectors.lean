/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Grid.MetricMatrix
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Umbrellas of unit vectors

`m` unit vectors with a common pairwise inner product `cos α = −4g`, the curvature vectors of
[BDeSSV09, §2, p. 5] and [BDeSSV09b, §7, pp. 68–69]. Here:

* `exists_umbrella` — **for `−1/4 ≤ g ≤ 1/(4(m − 1))` such vectors exist in `ℝᵐ`**:
  `bⱼ = √(1 + 4g) eⱼ + β(1, …, 1)`; `umbrella_bounds` — **only then**, in any real inner
  product space, `m ≥ 2`; `not_exists_umbrella_three`, `not_umbrella_printed` — none for `m = 3`,
  `g = 1/4`, which refutes the printed range `]−1/4, 1/4]`;
* `angle_umbrella` — the angle between two of them is `arccos(−4g)`, `π/2` for `g = 0`;
* `umbrella_eq_of_quarter`, `finrank_span_umbrella_quarter` — for `g = −1/4` they coincide
  and span a line; `angle_umbrella_critical_three` — for `m = 3`, `g = 1/8` the angle is
  `2π/3`; `sum_umbrella_eq_zero` — for
  `g = 1/(4(m − 1))` they sum to zero, and `finrank_span_umbrella` — span an `(m − 1)`-dimensional
  space.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace ClassicalAnalysis

variable {m : ℕ}

/-- The umbrella `bⱼ = √(1 + 4g) eⱼ + β(1, …, 1)`, `β = (√(1 − 4(m − 1)g) − √(1 + 4g))/m`. -/
def umbrella (m : ℕ) (g : ℝ) (j : Fin m) : EuclideanSpace ℝ (Fin m) :=
  √(1 + 4 * g) • EuclideanSpace.single j 1 +
    ((√(1 - 4 * ((m : ℝ) - 1) * g) - √(1 + 4 * g)) / m) • WithLp.toLp 2 (fun _ => (1 : ℝ))

theorem inner_umbrella (hm : 0 < m) {g : ℝ} (hg1 : -1 / 4 ≤ g) (hg2 : 4 * ((m : ℝ) - 1) * g ≤ 1)
    (j k : Fin m) :
    inner ℝ (umbrella m g j) (umbrella m g k) = if j = k then 1 else -4 * g := by
  set a := √(1 + 4 * g) with ha
  set s := √(1 - 4 * ((m : ℝ) - 1) * g) with hs
  have ha2 : a ^ 2 = 1 + 4 * g := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = 1 - 4 * ((m : ℝ) - 1) * g := Real.sq_sqrt (by linarith)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set b := (s - a) / m
  have hb : (m : ℝ) * b ^ 2 + 2 * a * b = -4 * g := by
    simp only [b]; field_simp; nlinarith [ha2, hs2]
  have key : inner ℝ (umbrella m g j) (umbrella m g k) =
      a ^ 2 * (if j = k then 1 else 0) + (m * b ^ 2 + 2 * a * b) := by
    simp only [umbrella, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    by_cases h : j = k
    · subst h
      simp [Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_ite_eq']
      ring
    · simp [h, Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_ite_eq']
      ring
  rw [key, hb]
  split_ifs <;> linarith

/-- **The umbrella exists** [BDeSSV09b, §7, p. 68]: for `−1/4 ≤ g ≤ 1/(4(m − 1))` there are `m`
unit vectors of `ℝᵐ` with pairwise inner products `−4g`. -/
theorem exists_umbrella (hm : 0 < m) {g : ℝ} (hg1 : -1 / 4 ≤ g)
    (hg2 : 4 * ((m : ℝ) - 1) * g ≤ 1) :
    ∃ B : Fin m → EuclideanSpace ℝ (Fin m), (∀ j, ‖B j‖ = 1) ∧
      ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g := by
  refine ⟨umbrella m g, fun j => ?_, fun j k hjk => ?_⟩
  · have := inner_umbrella hm hg1 hg2 j j
    simp only [ite_true, real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (umbrella m g j)]
  · rw [inner_umbrella hm hg1 hg2]; simp [hjk]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The umbrella** [BDeSSV09, §2, p. 5]: `m ≥ 2` unit vectors of a real inner product space
with `⟨Bⱼ, Bₖ⟩ = cos α = −4g` for `j ≠ k` exist only for `−1/4 ≤ g ≤ 1/(4(m − 1))`. -/
theorem umbrella_bounds (hm : 2 ≤ m) {g : ℝ} (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g) :
    -1 / 4 ≤ g ∧ 4 * ((m : ℝ) - 1) * g ≤ 1 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  constructor
  · have := abs_real_inner_le_norm (B i0) (B i1)
    rw [h2 i0 i1 hne, h1, h1, mul_one] at this
    linarith [(abs_le.1 this).2]
  · have hS := real_inner_self_nonneg (x := ∑ j, B j)
    have hrow : ∀ j, inner ℝ (B j) (∑ k, B k) = 1 + ((m : ℝ) - 1) * (-4 * g) := by
      intro j
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        real_inner_self_eq_norm_sq, h1, Finset.sum_congr rfl fun k hk =>
          h2 j k (Finset.ne_of_mem_erase hk).symm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega)]
      simp
    rw [sum_inner, Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hS
    have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    nlinarith

/-- **Refutation of the printed range** for `m = 3`: `g = 1/4` lies in `]−1/4, 1/4]` and differs
from `1/(4(m − 1)) = 1/8`, yet no three unit vectors have pairwise inner product `−4g = −1`. -/
theorem not_exists_umbrella_three :
    ¬ ∃ B : Fin 3 → EuclideanSpace ℝ (Fin 3), (∀ j, ‖B j‖ = 1) ∧
      ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * (1 / 4 : ℝ) := by
  rintro ⟨B, h1, h2⟩
  have := (umbrella_bounds (by norm_num) B h1 h2).2
  norm_num at this

/-- **Refutation of the printed range** [BDeSSV09, §2, p. 5]: the umbrella is printed as
possible for `g ∈ ]−1/4, 1/4]`, `g ≠ 1/(4(m − 1))`; for `m = 3` and `g = 1/4` these hold, yet no
three unit vectors with pairwise inner product `−4g` exist. -/
theorem not_umbrella_printed :
    ¬ ∀ g : ℝ, -1 / 4 < g → g ≤ 1 / 4 → g ≠ 1 / (4 * ((3 : ℕ) - 1 : ℝ)) →
      ∃ B : Fin 3 → EuclideanSpace ℝ (Fin 3), (∀ j, ‖B j‖ = 1) ∧
        ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * g := by
  intro H
  exact not_exists_umbrella_three (H (1 / 4) (by norm_num) le_rfl (by norm_num))

/-- **The angle of the umbrella** [BDeSSV09b, §7, p. 68]: `cos α = −4g`. -/
theorem angle_umbrella {g : ℝ} {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℝ x y = -4 * g) : InnerProductGeometry.angle x y = Real.arccos (-4 * g) := by
  rw [InnerProductGeometry.angle, hxy, hx, hy, mul_one, div_one]

/-- **For `g = 0` the umbrella is orthogonal**: `α = π/2` [BDeSSV09b, §7, p. 68]. -/
theorem angle_umbrella_zero {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = -4 * 0) :
    InnerProductGeometry.angle x y = π / 2 := by
  rw [angle_umbrella hx hy hxy, mul_zero, Real.arccos_zero]

/-- **For `g = −1/4` the umbrella closes** [BDeSSV09b, §7, p. 69]: the vectors coincide. -/
theorem umbrella_eq_of_quarter {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℝ x y = -4 * (-1 / 4)) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff (a := ‖x - y‖), norm_sub_sq_real, hx, hy,
    hxy]
  ring

/-- **For `g = 1/(4(m − 1))` the umbrella sums to zero** [BDeSSV09b, §7, p. 69]. -/
theorem sum_umbrella_eq_zero (hm : 2 ≤ m) (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * (1 / (4 * ((m : ℝ) - 1)))) :
    ∑ j, B j = 0 := by
  have hm1 : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hrow : ∀ j, inner ℝ (B j) (∑ k, B k) = 0 := by
    intro j
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq,
      h1, Finset.sum_congr rfl fun k hk => h2 j k (Finset.ne_of_mem_erase hk).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
    field_simp
    ring
  rw [← inner_self_eq_zero (𝕜 := ℝ), sum_inner]
  exact Finset.sum_eq_zero fun j _ => hrow j

/-- **For `g = 1/(4(m − 1))` the umbrella spans an `(m − 1)`-dimensional space**
[BDeSSV09b, §7, p. 69]. -/
theorem finrank_span_umbrella (hm : 2 ≤ m) (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * (1 / (4 * ((m : ℝ) - 1)))) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range B)) = m - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hgram : Matrix.gram ℝ (B ∘ Fin.castSucc) =
      (1 + 4 * (1 / (4 * ((n + 1 : ℕ) - 1 : ℝ)))) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (-4 * (1 / (4 * ((n + 1 : ℕ) - 1 : ℝ)))) • onesMatrix n := by
    ext i j
    simp only [Matrix.gram_apply, Function.comp_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, onesMatrix, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [real_inner_self_eq_norm_sq, h1]; simp
    · rw [h2 _ _ (fun h => hij (Fin.castSucc_injective _ h))]; simp [hij]
  have hli : LinearIndependent ℝ (B ∘ Fin.castSucc) := by
    refine Matrix.linearIndependent_of_det_gram_ne_zero ?_
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have e : (((n + 1 : ℕ) : ℝ) - 1) = n := by push_cast; ring
    rw [hgram, e]
    refine det_smul_one_add_smul_onesMatrix_ne_zero ?_ ?_
    · have : (0 : ℝ) < n := by linarith
      positivity
    · field_simp
      ring_nf
      norm_num
      omega
  have hspan : Submodule.span ℝ (Set.range B) = Submodule.span ℝ (Set.range (B ∘ Fin.castSucc)) :=
    by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun i => Submodule.subset_span ⟨i, rfl⟩) j
      have hs := sum_umbrella_eq_zero (by omega) B h1 h2
      rw [Fin.sum_univ_castSucc, add_eq_zero_iff_eq_neg] at hs
      rw [SetLike.mem_coe, ← neg_neg (B (Fin.last n)), ← hs]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin, Nat.add_sub_cancel]

/-- **For `g = −1/4` the umbrella spans a line** [BDeSSV09b, §7, p. 69] (`m ≥ 1`). -/
theorem finrank_span_umbrella_quarter (hm : 0 < m) (B : Fin m → V) (h1 : ∀ j, ‖B j‖ = 1)
    (h2 : ∀ j k, j ≠ k → inner ℝ (B j) (B k) = -4 * (-1 / 4)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range B)) = 1 := by
  have hr : Set.range B = {B ⟨0, hm⟩} := by
    ext v
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = ⟨0, hm⟩
      · rw [hj]
      · exact umbrella_eq_of_quarter (h1 j) (h1 _) (h2 j _ hj)
    · rintro rfl; exact ⟨_, rfl⟩
  rw [hr, finrank_span_singleton]
  intro h0
  have := h1 ⟨0, hm⟩
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- **For `m = 3` and `g = 1/(4(m − 1)) = 1/8` the umbrella has angle `2π/3`**
[BDeSSV09b, §7, p. 69]. -/
theorem angle_umbrella_critical_three {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℝ x y = -4 * (1 / (4 * ((3 : ℕ) - 1 : ℝ)))) :
    InnerProductGeometry.angle x y = 2 * π / 3 := by
  rw [angle_umbrella hx hy hxy, show -4 * (1 / (4 * ((3 : ℕ) - 1 : ℝ))) = -(1 / 2) by norm_num,
    Real.arccos_neg, ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

end ClassicalAnalysis

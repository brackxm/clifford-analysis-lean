/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Algebra.CliffordLipschitz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `Pin(p, q)` with norm `±1`

[DSS92, I.1.10.2, pp. 71–73] defines `Pin(p, q)` as the elements `s` of the Clifford group with
`N(s) = s̄ s = ±1`, the products of vectors with `Q(v) = ±1`.  mathlib's `pinGroup Q` asks
`s̄ s = 1`; for an indefinite form the two differ (a vector with `Q(v) = −1` has `N = 1`, one with
`Q(v) = 1` has `N = −1`).  Here, for any real quadratic module:

* `pinSigned` — **the source's `Pin`**: the subgroup of the Lipschitz group with `N(s) = ±1`;
  `star_inv_mul_inv_of_star_mul_self` — `N(s⁻¹) = N(s)` for `N(s) = ±1`.
* `mem_pinSigned_of_ι` — a vector with `Q(v) = ±1` lies in it; `pinGroup_le_pinSigned` — it
  contains mathlib's `pinGroup`.
* `exists_pos_smul_mem_pinSigned` — **every element of the Lipschitz group is `r s` with `r > 0`
  and `s ∈ Pin`**: normalize by `|N(s)|^{−1/2}`.

## Deviations from the source

Over `ℝ` for any quadratic module; the Clifford group is mathlib's Lipschitz group (see
`Algebra/CliffordLipschitz.lean`).  `Spin(p, q)`, the even part, is `spinSigned`
(`Algebra/CliffordSpinSigned.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}

/-- `N(s⁻¹) = N(s)` when `N(s) = s̄ s = ±1`. -/
theorem star_inv_mul_inv_of_star_mul_self {x : (CliffordAlgebra Q)ˣ} {s : ℝ} (hs : s * s = 1)
    (hx : star (x : CliffordAlgebra Q) * x = s • 1) :
    star ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ↑x⁻¹ = s • 1 := by
  have hstar : star (x : CliffordAlgebra Q) = s • ↑x⁻¹ := by
    rw [← smul_one_mul, ← hx, mul_assoc, Units.mul_inv, mul_one]
  have hinv : (↑x⁻¹ : CliffordAlgebra Q) = s • star ↑x := by
    rw [hstar, smul_smul, hs, one_smul]
  have hinvstar : star (↑x⁻¹ : CliffordAlgebra Q) = s • ↑x := by
    rw [hinv, CliffordAlgebra.star_smul, star_star]
  rw [hinvstar, hinv, smul_mul_smul_comm, hs, one_smul, hstar, mul_smul_comm, Units.mul_inv]

/-- **The source's `Pin`**: elements of the Lipschitz group with `N(s) = s̄ s = ±1`
[DSS92, I.1.10.2, p. 71]. -/
def pinSigned (Q : QuadraticForm ℝ M) : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {x | x ∈ lipschitzGroup Q ∧
    (star (x : CliffordAlgebra Q) * x = 1 ∨ star (x : CliffordAlgebra Q) * x = -1)}
  one_mem' := ⟨one_mem _, Or.inl (by simp)⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨mul_mem hx hy, ?_⟩
    have key : ∀ s t : ℝ, star (x : CliffordAlgebra Q) * x = s • 1 →
        star (y : CliffordAlgebra Q) * y = t • 1 →
        star ((x * y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ↑(x * y) = (s * t) • 1 :=
      fun s t hs ht => by
        rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc (star (x : CliffordAlgebra Q)), hs,
          smul_mul_assoc, one_mul, mul_smul_comm, ht, smul_smul, mul_comm]
    rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2
    · left; simpa using key 1 1 (by simpa using h1) (by simpa using h2)
    · right; simpa using key 1 (-1) (by simpa using h1) (by simpa using h2)
    · right; simpa using key (-1) 1 (by simpa using h1) (by simpa using h2)
    · left; simpa using key (-1) (-1) (by simpa using h1) (by simpa using h2)
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨inv_mem hx, ?_⟩
    rcases hx' with h | h
    · left; simpa using star_inv_mul_inv_of_star_mul_self (s := 1) (by norm_num) (by simpa using h)
    · right
      simpa using star_inv_mul_inv_of_star_mul_self (s := -1) (by norm_num) (by simpa using h)

/-- mathlib's `pinGroup` (`N = 1`) lies in the source's `Pin`. -/
theorem pinGroup_le_pinSigned {x : (CliffordAlgebra Q)ˣ}
    (hx : (x : CliffordAlgebra Q) ∈ pinGroup Q) :
    x ∈ pinSigned Q :=
  ⟨pinGroup.units_mem_lipschitzGroup hx, Or.inl (pinGroup.star_mul_self_of_mem hx)⟩

/-- A vector with `Q(v) = ±1` lies in `Pin`. -/
theorem mem_pinSigned_of_ι {x : (CliffordAlgebra Q)ˣ} {v : M}
    (hv : (x : CliffordAlgebra Q) = ι Q v) (hQ : Q v = 1 ∨ Q v = -1) : x ∈ pinSigned Q := by
  refine ⟨Subgroup.subset_closure ⟨v, hv.symm⟩, ?_⟩
  rw [hv, star_ι, neg_mul, ι_sq_scalar]
  rcases hQ with h | h <;> rw [h] <;> simp

/-- **Every element of the Lipschitz group is `r s` with `r > 0` and `s ∈ Pin`**
[DSS92, I.1.10.2, p. 71]: normalize by `|N(s)|^{−1/2}`. -/
theorem exists_pos_smul_mem_pinSigned {x : (CliffordAlgebra Q)ˣ} (hx : x ∈ lipschitzGroup Q) :
    ∃ r : ℝ, 0 < r ∧ ∃ y ∈ pinSigned Q, (x : CliffordAlgebra Q) = r • (y : CliffordAlgebra Q) := by
  obtain ⟨c, hc⟩ := exists_star_mul_self_of_mem_lipschitzGroup hx
  have hc0 : (c : ℝ) ≠ 0 := c.ne_zero
  set r : ℝ := Real.sqrt |(c : ℝ)| with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (abs_pos.2 hc0)
  have hrr : r * r = |(c : ℝ)| := Real.mul_self_sqrt (abs_nonneg _)
  set u : ℝˣ := Units.mk0 r hr0.ne'
  set y : (CliffordAlgebra Q)ˣ := (Units.map (algebraMap ℝ (CliffordAlgebra Q)).toMonoidHom u⁻¹) * x
  have hy : (y : CliffordAlgebra Q) = r⁻¹ • (x : CliffordAlgebra Q) := by
    simp [y, u, Algebra.smul_def]
  have hyL : y ∈ lipschitzGroup Q := by
    obtain ⟨l, hl, hxl⟩ := (mem_lipschitzGroup_iff_eq_prod x).1 hx
    rcases l with _ | ⟨v, l⟩
    · have hx1 : (x : CliffordAlgebra Q) = 1 := by simpa using hxl
      have hc1 : (c : ℝ) = 1 := cliffordAlgebraMap_injective Q (by
        rw [← hc, hx1, star_one, one_mul, map_one])
      have hr1 : r = 1 := by rw [hr, hc1, abs_one, Real.sqrt_one]
      have : y = 1 := Units.ext (by rw [hy, hr1, inv_one, one_smul, hx1, Units.val_one])
      rw [this]; exact one_mem _
    · refine mem_lipschitzGroup_of_eq_prod (l := (r⁻¹ • v) :: l) (fun w hw => ?_) y ?_
      · rcases List.mem_cons.1 hw with rfl | hw
        · rw [QuadraticMap.map_smul, smul_eq_mul]
          exact ((isUnit_iff_ne_zero.2 (inv_ne_zero hr0.ne')).mul
            (isUnit_iff_ne_zero.2 (inv_ne_zero hr0.ne'))).mul (hl v (by simp))
        · exact hl w (by simp [hw])
      · rw [hy, hxl, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_smul,
          smul_mul_assoc]
  refine ⟨r, hr0, y, ⟨hyL, ?_⟩, ?_⟩
  · rw [hy, CliffordAlgebra.star_smul, smul_mul_smul_comm, hc]
    rcases lt_or_gt_of_ne hc0 with h | h
    · right
      rw [abs_of_neg h] at hrr
      rw [Algebra.algebraMap_eq_smul_one, smul_smul,
        show r⁻¹ * r⁻¹ * (c : ℝ) = -1 by field_simp; linarith]
      simp
    · left
      rw [abs_of_pos h] at hrr
      rw [Algebra.algebraMap_eq_smul_one, smul_smul,
        show r⁻¹ * r⁻¹ * (c : ℝ) = 1 by field_simp; linarith]
      simp
  · rw [hy, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]

end CliffordAnalysis

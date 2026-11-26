/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.MultiPowerSeries
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# A Banach algebra of weighted power series in space and time

Power series in the variables `Option (Fin n)` are read as series in a time variable `t = X none`
and space variables `xⱼ = X (some j)`. A monomial `x^μ t^b` with `|μ| = a` gets the weight
`W(μ, b) = |s|^a |ρ|^b / C(a + b, b)` (`ckWeight`). The binomial coefficient in the denominator
makes the weight submultiplicative, `W(m + m') ≤ W(m) W(m')` (Vandermonde), so the series with
`∑_m |c_m| W(m) < ∞` form a subalgebra (`ckWeighted`), a commutative Banach algebra for this norm
when `s, ρ > 0`. It sits between convergent series: a series converging on a ball of radius
`r > |s|, |ρ|` belongs to it (`PSConv.mem_ckWeighted`), and its members converge on the ball of
radius `min(s, ρ)/2` (`ckWeighted_psConv`), where evaluation is a continuous algebra homomorphism
of norm at most one (`ckEvalHom`). This is the space of the contraction argument of
Cauchy–Kowalevski: integration in time gains the factor `ρ` and pays for a space derivative with
`1/s` (`ClassicalAnalysis/PDE/TimeIntegral.lean`).

* `spaceDeg`, `timeDeg`, `ckWeight` — the degrees and the weight.
* `ckWeight_add_le` — submultiplicativity; `ckWeight_le`, `le_ckWeight`, `ckWeight_mono`.
* `ckWeighted`, `mem_ckWeighted` — the subalgebra.
* `norm_ckWeighted` — `‖c‖ = ∑_m |c_m| W(m)`; the instances `NormedCommRing`, `NormedAlgebra ℝ`,
  `NormOneClass`, `CompleteSpace` (for `Fact (0 < s)`, `Fact (0 < ρ)`).
* `norm_X_some`, `norm_X_none`, `norm_C` — `‖xⱼ‖ = s`, `‖t‖ = ρ`, `‖a‖ = |a|`.
* `ckWeighted_mono`, `norm_le_of_mono` — monotonicity in `s` and `ρ`.
* `PSConv.mem_ckWeighted`, `norm_le_of_psConv`, `norm_sub_C_le`, `ckWeighted_psConv` — the
  comparison with convergent series.
* `ckEvalHom`, `ckEvalHom_apply`, `abs_ckEvalHom_le` — evaluation.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## Degrees and the weight -/

/-- The space degree `|μ| = ∑ⱼ m (some j)` of an exponent. -/
def spaceDeg (m : Option (Fin n) →₀ ℕ) : ℕ := ∑ j, m (some j)

/-- The time degree `m none` of an exponent. -/
def timeDeg (m : Option (Fin n) →₀ ℕ) : ℕ := m none

/-- The total degree is the space degree plus the time degree. -/
theorem degree_eq_spaceDeg_add_timeDeg (m : Option (Fin n) →₀ ℕ) :
    m.degree = spaceDeg m + timeDeg m := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option, spaceDeg, timeDeg, add_comm]

/-- The space degree is additive. -/
theorem spaceDeg_add (m m' : Option (Fin n) →₀ ℕ) :
    spaceDeg (m + m') = spaceDeg m + spaceDeg m' := by
  simp [spaceDeg, Finset.sum_add_distrib]

/-- The time degree is additive. -/
theorem timeDeg_add (m m' : Option (Fin n) →₀ ℕ) : timeDeg (m + m') = timeDeg m + timeDeg m' :=
  rfl

/-- The weight `W(m) = |s|^a |ρ|^b / C(a + b, b)` of the monomial `x^μ t^b`, `a = |μ|`. -/
def ckWeight (s ρ : ℝ) (m : Option (Fin n) →₀ ℕ) : ℝ :=
  |s| ^ spaceDeg m * |ρ| ^ timeDeg m / ((spaceDeg m + timeDeg m).choose (timeDeg m) : ℝ)

/-- `C(a + b, b) > 0` in `ℝ`. -/
theorem choose_pos_real (a b : ℕ) : (0 : ℝ) < ((a + b).choose b : ℝ) :=
  Nat.cast_pos.2 (Nat.choose_pos (Nat.le_add_left _ _))

/-- Weights are nonnegative. -/
theorem ckWeight_nonneg (s ρ : ℝ) (m : Option (Fin n) →₀ ℕ) : 0 ≤ ckWeight s ρ m := by
  unfold ckWeight
  positivity

/-- Weights are positive for `s, ρ ≠ 0`. -/
theorem ckWeight_pos {s ρ : ℝ} (hs : s ≠ 0) (hρ : ρ ≠ 0) (m : Option (Fin n) →₀ ℕ) :
    0 < ckWeight s ρ m :=
  div_pos (mul_pos (pow_pos (abs_pos.2 hs) _) (pow_pos (abs_pos.2 hρ) _)) (choose_pos_real _ _)

/-- The constant monomial has weight `1`. -/
@[simp] theorem ckWeight_zero (s ρ : ℝ) : ckWeight s ρ (0 : Option (Fin n) →₀ ℕ) = 1 := by
  simp [ckWeight, spaceDeg, timeDeg]

/-- A space variable has weight `|s|`. -/
theorem ckWeight_single_some (s ρ : ℝ) (j : Fin n) :
    ckWeight s ρ (Finsupp.single (some j) 1) = |s| := by
  classical
  have h1 : spaceDeg (Finsupp.single (some j) 1 : Option (Fin n) →₀ ℕ) = 1 := by
    simp [spaceDeg, Finsupp.single_apply]
  have h2 : timeDeg (Finsupp.single (some j) 1 : Option (Fin n) →₀ ℕ) = 0 := by
    simp [timeDeg]
  simp [ckWeight, h1, h2]

/-- The time variable has weight `|ρ|`. -/
theorem ckWeight_single_none (s ρ : ℝ) :
    ckWeight s ρ (Finsupp.single none 1 : Option (Fin n) →₀ ℕ) = |ρ| := by
  have h1 : spaceDeg (Finsupp.single none 1 : Option (Fin n) →₀ ℕ) = 0 := by
    simp [spaceDeg]
  have h2 : timeDeg (Finsupp.single none 1 : Option (Fin n) →₀ ℕ) = 1 := by
    simp [timeDeg]
  simp [ckWeight, h1, h2]

/-- One term of Vandermonde's identity:
`C(a + b, b) C(a' + b', b') ≤ C(a + b + a' + b', b + b')`. -/
theorem choose_mul_choose_le_choose_add (a b a' b' : ℕ) :
    (a + b).choose b * (a' + b').choose b' ≤ (a + b + (a' + b')).choose (b + b') := by
  rw [Nat.add_choose_eq (a + b) (a' + b')]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => (a + b).choose ij.1 * (a' + b').choose ij.2)
    (a := (b, b')) (fun _ _ => Nat.zero_le _) (Finset.mem_antidiagonal.2 rfl)

/-- **Submultiplicativity of the weight**: `W(m + m') ≤ W(m) W(m')`. -/
theorem ckWeight_add_le (s ρ : ℝ) (m m' : Option (Fin n) →₀ ℕ) :
    ckWeight s ρ (m + m') ≤ ckWeight s ρ m * ckWeight s ρ m' := by
  unfold ckWeight
  rw [spaceDeg_add, timeDeg_add, div_mul_div_comm]
  set a := spaceDeg m
  set b := timeDeg m
  set a' := spaceDeg m'
  set b' := timeDeg m'
  have hnum : |s| ^ (a + a') * |ρ| ^ (b + b') = |s| ^ a * |ρ| ^ b * (|s| ^ a' * |ρ| ^ b') := by
    ring
  rw [hnum]
  refine div_le_div_of_nonneg_left (by positivity)
    (mul_pos (choose_pos_real _ _) (choose_pos_real _ _)) ?_
  have h := choose_mul_choose_le_choose_add a b a' b'
  rw [show a + b + (a' + b') = a + a' + (b + b') by ring] at h
  exact_mod_cast h

/-- `W(m) ≤ |s|^a |ρ|^b`. -/
theorem ckWeight_le (s ρ : ℝ) (m : Option (Fin n) →₀ ℕ) :
    ckWeight s ρ m ≤ |s| ^ spaceDeg m * |ρ| ^ timeDeg m :=
  div_le_self (by positivity) (by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _))

/-- `(|s|/2)^a (|ρ|/2)^b ≤ W(m)`. -/
theorem le_ckWeight (s ρ : ℝ) (m : Option (Fin n) →₀ ℕ) :
    (|s| / 2) ^ spaceDeg m * (|ρ| / 2) ^ timeDeg m ≤ ckWeight s ρ m := by
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]
  refine div_le_div_of_nonneg_left (by positivity) (choose_pos_real _ _) ?_
  exact_mod_cast Nat.choose_le_two_pow _ _

/-- The weight is monotone in `|s|` and `|ρ|`. -/
theorem ckWeight_mono {s ρ s' ρ' : ℝ} (hs : |s'| ≤ |s|) (hρ : |ρ'| ≤ |ρ|)
    (m : Option (Fin n) →₀ ℕ) : ckWeight s' ρ' m ≤ ckWeight s ρ m :=
  div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs _)
    (pow_le_pow_left₀ (abs_nonneg _) hρ _) (by positivity) (by positivity)) (by positivity)

/-! ## The subalgebra of weighted series -/

/-- The terms of the weighted norm of a product are dominated by the Cauchy product of those of
the factors. -/
theorem abs_coeff_mul_mul_ckWeight_le (s ρ : ℝ) (c d : MvPowerSeries (Option (Fin n)) ℝ)
    (m : Option (Fin n) →₀ ℕ) :
    |MvPowerSeries.coeff m (c * d)| * ckWeight s ρ m ≤
      ∑ q ∈ Finset.antidiagonal m, |MvPowerSeries.coeff q.1 c| * ckWeight s ρ q.1 *
        (|MvPowerSeries.coeff q.2 d| * ckWeight s ρ q.2) := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
    (ckWeight_nonneg _ _ _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  rw [abs_mul, show |MvPowerSeries.coeff q.1 c| * ckWeight s ρ q.1 *
      (|MvPowerSeries.coeff q.2 d| * ckWeight s ρ q.2) = |MvPowerSeries.coeff q.1 c| *
      |MvPowerSeries.coeff q.2 d| * (ckWeight s ρ q.1 * ckWeight s ρ q.2) by ring]
  exact mul_le_mul_of_nonneg_left (hq ▸ ckWeight_add_le s ρ q.1 q.2) (by positivity)

/-- Summability of the weighted terms of a product, with the bound of the norm. -/
theorem summable_mul_ckWeight {s ρ : ℝ} {c d : MvPowerSeries (Option (Fin n)) ℝ}
    (hc : Summable fun m => |MvPowerSeries.coeff m c| * ckWeight s ρ m)
    (hd : Summable fun m => |MvPowerSeries.coeff m d| * ckWeight s ρ m) :
    (Summable fun m => |MvPowerSeries.coeff m (c * d)| * ckWeight s ρ m) ∧
      ∑' m, |MvPowerSeries.coeff m (c * d)| * ckWeight s ρ m ≤
        (∑' m, |MvPowerSeries.coeff m c| * ckWeight s ρ m) *
          ∑' m, |MvPowerSeries.coeff m d| * ckWeight s ρ m := by
  have h0 : ∀ (e : MvPowerSeries (Option (Fin n)) ℝ) m,
      0 ≤ |MvPowerSeries.coeff m e| * ckWeight s ρ m := fun e m =>
    mul_nonneg (abs_nonneg _) (ckWeight_nonneg _ _ _)
  have hfg := hc.mul_of_nonneg hd (fun m => h0 c m) (fun m => h0 d m)
  have hS := summable_sum_mul_antidiagonal_of_summable_mul
    (f := fun m => |MvPowerSeries.coeff m c| * ckWeight s ρ m)
    (g := fun m => |MvPowerSeries.coeff m d| * ckWeight s ρ m) hfg
  have hsum : Summable fun m => |MvPowerSeries.coeff m (c * d)| * ckWeight s ρ m :=
    Summable.of_nonneg_of_le (fun m => h0 _ m) (abs_coeff_mul_mul_ckWeight_le s ρ c d) hS
  refine ⟨hsum, ?_⟩
  rw [hc.tsum_mul_tsum_eq_tsum_sum_antidiagonal hd hfg]
  exact hsum.tsum_le_tsum (abs_coeff_mul_mul_ckWeight_le s ρ c d) hS

/-- A series with finitely many nonzero coefficients is weighted-summable. -/
theorem summable_ckWeight_of_finite {s ρ : ℝ} {c : MvPowerSeries (Option (Fin n)) ℝ}
    (hc : (Function.support fun m => MvPowerSeries.coeff m c).Finite) :
    Summable fun m => |MvPowerSeries.coeff m c| * ckWeight s ρ m :=
  summable_of_ne_finset_zero (s := hc.toFinset) fun m hm => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
    rw [hm, abs_zero, zero_mul]

variable (n) in
/-- The subalgebra of power series with `∑_m |c_m| W(m) < ∞`. -/
def ckWeighted (s ρ : ℝ) : Subalgebra ℝ (MvPowerSeries (Option (Fin n)) ℝ) where
  carrier := {c | Summable fun m => |MvPowerSeries.coeff m c| * ckWeight s ρ m}
  mul_mem' hc hd := (summable_mul_ckWeight hc hd).1
  add_mem' {c d} hc hd := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (ckWeight_nonneg _ _ _))
      (fun m => ?_) (Summable.add hc hd)
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (ckWeight_nonneg _ _ _)
  algebraMap_mem' r := by
    classical
    refine summable_ckWeight_of_finite ((Set.finite_singleton 0).subset fun m hm => ?_)
    by_contra h
    exact hm (by simp_all [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C])

/-- Membership in the weighted subalgebra. -/
theorem mem_ckWeighted {s ρ : ℝ} {c : MvPowerSeries (Option (Fin n)) ℝ} :
    c ∈ ckWeighted n s ρ ↔ Summable fun m => |MvPowerSeries.coeff m c| * ckWeight s ρ m :=
  Iff.rfl

/-- Constants are weighted series. -/
theorem C_mem_ckWeighted (s ρ a : ℝ) :
    (MvPowerSeries.C a : MvPowerSeries (Option (Fin n)) ℝ) ∈ ckWeighted n s ρ := by
  simpa [MvPowerSeries.algebraMap_apply] using (ckWeighted n s ρ).algebraMap_mem a

/-- Variables are weighted series. -/
theorem X_mem_ckWeighted (s ρ : ℝ) (i : Option (Fin n)) :
    (MvPowerSeries.X i : MvPowerSeries (Option (Fin n)) ℝ) ∈ ckWeighted n s ρ := by
  classical
  refine summable_ckWeight_of_finite
    ((Set.finite_singleton (Finsupp.single i 1)).subset fun m hm => ?_)
  by_contra h
  exact hm (show MvPowerSeries.coeff m (MvPowerSeries.X i) = 0 by simp_all [MvPowerSeries.coeff_X])

/-- Monotonicity: the subalgebra grows as `|s|` and `|ρ|` decrease. -/
theorem ckWeighted_mono {s ρ s' ρ' : ℝ} (hs : |s'| ≤ |s|) (hρ : |ρ'| ≤ |ρ|) :
    ckWeighted n s ρ ≤ ckWeighted n s' ρ' := fun _ hc =>
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (ckWeight_nonneg _ _ _))
    (fun m => mul_le_mul_of_nonneg_left (ckWeight_mono hs hρ m) (abs_nonneg _)) hc

/-! ## The norm -/

section Norm

variable {s ρ : ℝ} [hs : Fact (0 < s)] [hρ : Fact (0 < ρ)]

/-- The weighted `ℓ¹` norm `∑_m |c_m| W(m)` as an additive group norm. -/
def ckAddGroupNorm : AddGroupNorm (ckWeighted n s ρ) where
  toFun c := ∑' m, |MvPowerSeries.coeff m (c : MvPowerSeries (Option (Fin n)) ℝ)| *
    ckWeight s ρ m
  map_zero' := by simp
  add_le' c d := by
    rw [← Summable.tsum_add c.2 d.2]
    refine Summable.tsum_le_tsum (fun m => ?_) (c + d).2 (Summable.add c.2 d.2)
    rw [Subalgebra.coe_add, map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (ckWeight_nonneg _ _ _)
  neg' c := by simp
  eq_zero_of_map_eq_zero' c h := by
    have h0 := (hasSum_zero_iff_of_nonneg
      (fun m => mul_nonneg (abs_nonneg _) (ckWeight_nonneg _ _ _))).1
      (h ▸ (mem_ckWeighted.1 c.2).hasSum)
    refine Subtype.ext (MvPowerSeries.ext fun m => ?_)
    have := congrFun h0 m
    rcases mul_eq_zero.1 this with h1 | h1
    · simpa using h1
    · exact absurd h1 (ckWeight_pos hs.out.ne' hρ.out.ne' m).ne'

/-- The weighted norm. -/
instance : NormedAddCommGroup (ckWeighted n s ρ) := ckAddGroupNorm.toNormedAddCommGroup

/-- **The weighted norm**: `‖c‖ = ∑_m |c_m| W(m)`. -/
theorem norm_ckWeighted (c : ckWeighted n s ρ) :
    ‖c‖ = ∑' m, |MvPowerSeries.coeff m (c : MvPowerSeries (Option (Fin n)) ℝ)| *
      ckWeight s ρ m := rfl

/-- The weighted subalgebra is a normed commutative ring. -/
instance : NormedCommRing (ckWeighted n s ρ) :=
  { (inferInstance : NormedAddCommGroup (ckWeighted n s ρ)),
    (inferInstance : CommRing (ckWeighted n s ρ)) with
    norm_mul_le c d := by
      rw [norm_ckWeighted, norm_ckWeighted, norm_ckWeighted, Subalgebra.coe_mul]
      exact (summable_mul_ckWeight c.2 d.2).2 }

/-- The weighted subalgebra is a normed algebra. -/
instance : NormedAlgebra ℝ (ckWeighted n s ρ) where
  norm_smul_le r c := by
    rw [norm_ckWeighted, norm_ckWeighted, Real.norm_eq_abs, ← tsum_mul_left]
    refine le_of_eq (tsum_congr fun m => ?_)
    rw [Subalgebra.coe_smul, map_smul, smul_eq_mul, abs_mul, mul_assoc]

/-- The norm of a constant is its absolute value. -/
theorem norm_C (a : ℝ) :
    ‖(⟨MvPowerSeries.C a, C_mem_ckWeighted s ρ a⟩ : ckWeighted n s ρ)‖ = |a| := by
  classical
  rw [norm_ckWeighted, tsum_eq_single 0 fun m hm => by simp [MvPowerSeries.coeff_C, hm]]
  simp [MvPowerSeries.coeff_C]

/-- The norm of `1` is `1`. -/
instance : NormOneClass (ckWeighted n s ρ) where
  norm_one := by
    have h := norm_C (n := n) (s := s) (ρ := ρ) 1
    rw [abs_one] at h
    rw [← h]
    congr 1

/-- The norm of a space variable is `s`. -/
theorem norm_X_some (j : Fin n) :
    ‖(⟨MvPowerSeries.X (some j), X_mem_ckWeighted s ρ _⟩ : ckWeighted n s ρ)‖ = s := by
  classical
  rw [norm_ckWeighted, tsum_eq_single (Finsupp.single (some j) 1) fun m hm => by
    simp [MvPowerSeries.coeff_X, hm]]
  simp [ckWeight_single_some, abs_of_pos hs.out]

/-- The norm of the time variable is `ρ`. -/
theorem norm_X_none :
    ‖(⟨MvPowerSeries.X none, X_mem_ckWeighted s ρ _⟩ : ckWeighted n s ρ)‖ = ρ := by
  classical
  rw [norm_ckWeighted, tsum_eq_single (Finsupp.single none 1) fun m hm => by
    simp [MvPowerSeries.coeff_X, hm]]
  simp [ckWeight_single_none, abs_of_pos hρ.out]

/-- The weighted coefficients `c_m W(m)` of a weighted series, as an element of `ℓ¹`. -/
def ckToLp (c : ckWeighted n s ρ) :
    lp (fun _ : Option (Fin n) →₀ ℕ => ℝ) 1 :=
  ⟨fun m => MvPowerSeries.coeff m (c : MvPowerSeries (Option (Fin n)) ℝ) * ckWeight s ρ m, by
    refine (memℓp_gen_iff (by simp)).2 ((mem_ckWeighted.1 c.2).congr fun m => ?_)
    simp [abs_of_nonneg (ckWeight_nonneg s ρ m)]⟩

/-- The map to `ℓ¹` preserves norms. -/
theorem norm_ckToLp (c : ckWeighted n s ρ) : ‖ckToLp c‖ = ‖c‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp), norm_ckWeighted]
  simp [ckToLp, abs_of_nonneg (ckWeight_nonneg s ρ _)]

/-- The map to `ℓ¹` is an isometry. -/
theorem isometry_ckToLp : Isometry (ckToLp (n := n) (s := s) (ρ := ρ)) := by
  refine Isometry.of_dist_eq fun c d => ?_
  rw [dist_eq_norm, dist_eq_norm, ← norm_ckToLp]
  congr 1
  ext m
  rw [lp.coeFn_sub]
  simp [ckToLp, sub_mul]

/-- The map to `ℓ¹` is onto. -/
theorem surjective_ckToLp : Function.Surjective (ckToLp (n := n) (s := s) (ρ := ρ)) := by
  intro f
  have hW := ckWeight_pos (n := n) hs.out.ne' hρ.out.ne'
  let e : MvPowerSeries (Option (Fin n)) ℝ := fun m => f m / ckWeight s ρ m
  have he : ∀ m, MvPowerSeries.coeff m e = f m / ckWeight s ρ m := fun _ => rfl
  have hmem : e ∈ ckWeighted n s ρ := by
    have hf := (memℓp_gen_iff (p := 1) (by simp)).1 f.2
    refine (mem_ckWeighted).2 (hf.congr fun m => ?_)
    rw [he, abs_div, abs_of_pos (hW m), div_mul_cancel₀ _ (hW m).ne']
    simp
  refine ⟨⟨e, hmem⟩, Subtype.ext (funext fun m => ?_)⟩
  change MvPowerSeries.coeff m e * ckWeight s ρ m = f m
  rw [he, div_mul_cancel₀ _ (hW m).ne']

/-- The weighted subalgebra is complete. -/
instance : CompleteSpace (ckWeighted n s ρ) := by
  rw [completeSpace_iff_isComplete_range isometry_ckToLp.isUniformInducing,
    surjective_ckToLp.range_eq]
  exact isComplete_univ

/-- Monotonicity of the norm in `|s|` and `|ρ|`. -/
theorem norm_le_of_mono {s' ρ' : ℝ} [Fact (0 < s')] [Fact (0 < ρ')] (hs' : |s'| ≤ |s|)
    (hρ' : |ρ'| ≤ |ρ|) {c : MvPowerSeries (Option (Fin n)) ℝ} (hc : c ∈ ckWeighted n s ρ) :
    ‖(⟨c, ckWeighted_mono hs' hρ' hc⟩ : ckWeighted n s' ρ')‖ ≤
      ‖(⟨c, hc⟩ : ckWeighted n s ρ)‖ :=
  Summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left (ckWeight_mono hs' hρ' m)
    (abs_nonneg _)) (ckWeighted_mono hs' hρ' hc) hc

end Norm

/-! ## Comparison with convergent series -/

/-- A series converging on a ball of radius `r > |s|, |ρ|` is a weighted series. -/
theorem PSConv.mem_ckWeighted {c : MvPowerSeries (Option (Fin n)) ℝ} {r s ρ : ℝ}
    (hc : PSConv c r) (hs : |s| < r) (hρ : |ρ| < r) : c ∈ ckWeighted n s ρ := by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (ckWeight_nonneg _ _ _))
    (fun m => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (hc (max |s| |ρ|) (le_max_of_le_left (abs_nonneg _)) (max_lt hs hρ))
  refine (ckWeight_le s ρ m).trans ?_
  rw [degree_eq_spaceDeg_add_timeDeg, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)

/-- For `0 < ρ ≤ s ≤ s₁` and `m ≠ 0`: `W(m) ≤ (s/s₁) s₁^{|m|}`. -/
theorem ckWeight_le_div_mul_pow {s ρ s₁ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) (hs₁ : s ≤ s₁)
    {m : Option (Fin n) →₀ ℕ} (hm : m ≠ 0) : ckWeight s ρ m ≤ s / s₁ * s₁ ^ m.degree := by
  have hs : 0 < s := hρ.trans_le hρs
  have hs1 : 0 < s₁ := hs.trans_le hs₁
  refine (ckWeight_le s ρ m).trans ?_
  rw [abs_of_pos hs, abs_of_pos hρ]
  have hd : m.degree ≠ 0 := fun h => hm ((Finsupp.degree_eq_zero_iff m).1 h)
  calc s ^ spaceDeg m * ρ ^ timeDeg m ≤ s ^ spaceDeg m * s ^ timeDeg m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρs _) (by positivity)
    _ = s * s ^ (m.degree - 1) := by
        rw [← pow_add, ← degree_eq_spaceDeg_add_timeDeg, ← pow_succ']
        congr 1
        omega
    _ ≤ s * s₁ ^ (m.degree - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hs₁ _) hs.le
    _ = s / s₁ * s₁ ^ m.degree := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        congr 1
        rw [eq_div_iff hs1.ne', ← pow_succ]
        congr 1
        omega

section Norm

variable {s ρ : ℝ} [hs : Fact (0 < s)] [hρ : Fact (0 < ρ)]

/-- The norm of a convergent series: `‖c‖ ≤ |c₀| + (s/s₁) ∑_m |c_m| s₁^{|m|}` for
`ρ ≤ s ≤ s₁ < r`. -/
theorem norm_le_of_psConv {c : MvPowerSeries (Option (Fin n)) ℝ} {r s₁ : ℝ} (hc : PSConv c r)
    (hρs : ρ ≤ s) (hs₁ : s ≤ s₁) (hs₁r : s₁ < r) (hm : c ∈ ckWeighted n s ρ) :
    ‖(⟨c, hm⟩ : ckWeighted n s ρ)‖ ≤ |MvPowerSeries.coeff 0 c| +
      s / s₁ * ∑' m, |MvPowerSeries.coeff m c| * s₁ ^ m.degree := by
  classical
  have hs1 : 0 < s₁ := hs.out.trans_le hs₁
  have hsum := hc s₁ hs1.le hs₁r
  rw [norm_ckWeighted, ← tsum_ite_eq (0 : Option (Fin n) →₀ ℕ)
    (fun _ => |MvPowerSeries.coeff 0 c|), ← tsum_mul_left,
    ← Summable.tsum_add (summable_of_ne_finset_zero (s := {0}) fun m hm => by
      simp_all) (hsum.mul_left _)]
  refine Summable.tsum_le_tsum (fun m => ?_) hm
    ((summable_of_ne_finset_zero (s := {0}) fun m hm => by simp_all).add (hsum.mul_left _))
  by_cases h : m = 0
  · subst h
    simp only [ckWeight_zero, mul_one, ite_true]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hs.out.le hs1.le) (by positivity))
  · simp only [h, ite_false, zero_add]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ckWeight_le_div_mul_pow hρ.out hρs hs₁ h) (abs_nonneg _)

/-- The norm of a convergent series without its constant term is at most
`(s/s₁) ∑_m |c_m| s₁^{|m|}` for `ρ ≤ s ≤ s₁ < r`. -/
theorem norm_sub_C_le {c : MvPowerSeries (Option (Fin n)) ℝ} {r s₁ : ℝ} (hc : PSConv c r)
    (hρs : ρ ≤ s) (hs₁ : s ≤ s₁) (hs₁r : s₁ < r)
    (hm : c - MvPowerSeries.C (MvPowerSeries.coeff 0 c) ∈ ckWeighted n s ρ) :
    ‖(⟨c - MvPowerSeries.C (MvPowerSeries.coeff 0 c), hm⟩ : ckWeighted n s ρ)‖ ≤
      s / s₁ * ∑' m, |MvPowerSeries.coeff m c| * s₁ ^ m.degree := by
  classical
  have hs1 : 0 < s₁ := hs.out.trans_le hs₁
  have hsum := hc s₁ hs1.le hs₁r
  rw [norm_ckWeighted, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun m => ?_) hm (hsum.mul_left _)
  by_cases h : m = 0
  · subst h
    simp only [map_sub, MvPowerSeries.coeff_zero_C, sub_self, abs_zero, zero_mul]
    exact mul_nonneg (div_nonneg hs.out.le hs1.le) (by positivity)
  · simp only [map_sub, MvPowerSeries.coeff_C, h, ite_false, sub_zero]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ckWeight_le_div_mul_pow hρ.out hρs hs₁ h) (abs_nonneg _)

end Norm

/-- Weighted series converge on the ball of radius `min(s, ρ)/2`. -/
theorem ckWeighted_psConv {c : MvPowerSeries (Option (Fin n)) ℝ} {s ρ : ℝ}
    (hc : c ∈ ckWeighted n s ρ) (hs : 0 < s) (hρ : 0 < ρ) : PSConv c (min s ρ / 2) :=
  fun r' h0 h1 => by
  refine Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun m => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hc
  refine le_trans ?_ (le_ckWeight s ρ m)
  rw [degree_eq_spaceDeg_add_timeDeg, pow_add, abs_of_pos hs, abs_of_pos hρ]
  have h1s : r' ≤ s / 2 := h1.le.trans (by linarith [min_le_left s ρ])
  have h1ρ : r' ≤ ρ / 2 := h1.le.trans (by linarith [min_le_right s ρ])
  exact mul_le_mul (pow_le_pow_left₀ h0 h1s _) (pow_le_pow_left₀ h0 h1ρ _) (by positivity)
    (by positivity)

/-! ## Evaluation -/

/-- On `|xⱼ| ≤ s/2`, `|t| ≤ ρ/2` a monomial is bounded by its weight. -/
theorem abs_prod_pow_le_ckWeight {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) {p : Option (Fin n) → ℝ}
    (hpx : ∀ j, |p (some j)| ≤ s / 2) (hpt : |p none| ≤ ρ / 2) (m : Option (Fin n) →₀ ℕ) :
    |∏ i, p i ^ m i| ≤ ckWeight s ρ m := by
  refine le_trans ?_ (le_ckWeight s ρ m)
  rw [Finset.abs_prod, Fintype.prod_option, abs_of_pos hs, abs_of_pos hρ, mul_comm, spaceDeg,
    timeDeg, ← Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_) ?_
    (by positivity) (by positivity)
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpx j) _
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hpt _

/-- The evaluation series of a weighted series converges absolutely on `|xⱼ| ≤ s/2`,
`|t| ≤ ρ/2`. -/
theorem summable_abs_eval_of_mem_ckWeighted {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    {p : Option (Fin n) → ℝ} (hpx : ∀ j, |p (some j)| ≤ s / 2) (hpt : |p none| ≤ ρ / 2)
    {c : MvPowerSeries (Option (Fin n)) ℝ} (hc : c ∈ ckWeighted n s ρ) :
    Summable fun m => |MvPowerSeries.coeff m c * ∏ i, p i ^ m i| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_prod_pow_le_ckWeight hs hρ hpx hpt m) (abs_nonneg _)) hc

/-- `|psEval c p| ≤ ∑_m |c_m| W(m)` on `|xⱼ| ≤ s/2`, `|t| ≤ ρ/2`. -/
theorem abs_psEval_le_of_mem_ckWeighted {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    {p : Option (Fin n) → ℝ} (hpx : ∀ j, |p (some j)| ≤ s / 2) (hpt : |p none| ≤ ρ / 2)
    {c : MvPowerSeries (Option (Fin n)) ℝ} (hc : c ∈ ckWeighted n s ρ) :
    |psEval c p| ≤ ∑' m, |MvPowerSeries.coeff m c| * ckWeight s ρ m := by
  rw [psEval_def]
  have h := summable_abs_eval_of_mem_ckWeighted hs hρ hpx hpt hc
  have h1 := norm_tsum_le_tsum_norm (f := fun m => MvPowerSeries.coeff m c * ∏ i, p i ^ m i)
    (by simpa only [Real.norm_eq_abs] using h)
  simp only [Real.norm_eq_abs] at h1
  refine h1.trans (h.tsum_le_tsum (fun m => ?_) hc)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_prod_pow_le_ckWeight hs hρ hpx hpt m) (abs_nonneg _)

/-- Evaluation of weighted series is multiplicative on `|xⱼ| ≤ s/2`, `|t| ≤ ρ/2`. -/
theorem psEval_mul_of_mem_ckWeighted {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    {p : Option (Fin n) → ℝ} (hpx : ∀ j, |p (some j)| ≤ s / 2) (hpt : |p none| ≤ ρ / 2)
    {c d : MvPowerSeries (Option (Fin n)) ℝ} (hc : c ∈ ckWeighted n s ρ)
    (hd : d ∈ ckWeighted n s ρ) : psEval (c * d) p = psEval c p * psEval d p := by
  classical
  have hca := summable_abs_eval_of_mem_ckWeighted hs hρ hpx hpt hc
  have hda := summable_abs_eval_of_mem_ckWeighted hs hρ hpx hpt hd
  have h12 : Summable fun x : (Option (Fin n) →₀ ℕ) × (Option (Fin n) →₀ ℕ) =>
      (MvPowerSeries.coeff x.1 c * ∏ i, p i ^ x.1 i) *
        (MvPowerSeries.coeff x.2 d * ∏ i, p i ^ x.2 i) :=
    summable_mul_of_summable_norm (R := ℝ)
      (f := fun m => MvPowerSeries.coeff m c * ∏ i, p i ^ m i)
      (g := fun m => MvPowerSeries.coeff m d * ∏ i, p i ^ m i)
      (by simpa only [Real.norm_eq_abs] using hca) (by simpa only [Real.norm_eq_abs] using hda)
  rw [psEval_def c, psEval_def d, (Summable.of_abs hca).tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (Summable.of_abs hda) h12, psEval_def]
  congr 1
  funext m
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  rw [← hq]
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

section Eval

variable {s ρ : ℝ} [hs : Fact (0 < s)] [hρ : Fact (0 < ρ)]

/-- Evaluation at a point with `|xⱼ| ≤ s/2`, `|t| ≤ ρ/2`, an algebra homomorphism on the weighted
series. -/
def ckEvalAlgHom (p : Option (Fin n) → ℝ) (hpx : ∀ j, |p (some j)| ≤ s / 2)
    (hpt : |p none| ≤ ρ / 2) : ckWeighted n s ρ →ₐ[ℝ] ℝ :=
  AlgHom.ofLinearMap
    { toFun := fun c => psEval (c : MvPowerSeries (Option (Fin n)) ℝ) p
      map_add' := fun c d => by
        have hca := summable_abs_eval_of_mem_ckWeighted hs.out hρ.out hpx hpt c.2
        have hda := summable_abs_eval_of_mem_ckWeighted hs.out hρ.out hpx hpt d.2
        rw [Subalgebra.coe_add, psEval_def, psEval_def, psEval_def]
        simp only [map_add, add_mul]
        exact ((Summable.of_abs hca).hasSum.add (Summable.of_abs hda).hasSum).tsum_eq
      map_smul' := fun a c => by
        rw [Subalgebra.coe_smul, psEval_smul, RingHom.id_apply, smul_eq_mul] }
    (by simpa using psEval_one p)
    (fun c d => psEval_mul_of_mem_ckWeighted hs.out hρ.out hpx hpt c.2 d.2)

/-- **Evaluation** at a point with `|xⱼ| ≤ s/2`, `|t| ≤ ρ/2`, a continuous algebra homomorphism
on the weighted series. -/
def ckEvalHom (p : Option (Fin n) → ℝ) (hpx : ∀ j, |p (some j)| ≤ s / 2)
    (hpt : |p none| ≤ ρ / 2) : ckWeighted n s ρ →A[ℝ] ℝ where
  toAlgHom := ckEvalAlgHom p hpx hpt
  cont := AddMonoidHomClass.continuous_of_bound (ckEvalAlgHom p hpx hpt) 1 fun c => by
    rw [one_mul, Real.norm_eq_abs]
    exact abs_psEval_le_of_mem_ckWeighted hs.out hρ.out hpx hpt c.2

/-- `ckEvalHom p c = psEval c p`. -/
theorem ckEvalHom_apply (p : Option (Fin n) → ℝ) (hpx : ∀ j, |p (some j)| ≤ s / 2)
    (hpt : |p none| ≤ ρ / 2) (c : ckWeighted n s ρ) :
    ckEvalHom p hpx hpt c = psEval (c : MvPowerSeries (Option (Fin n)) ℝ) p := rfl

/-- Evaluation has norm at most one: `|c(p)| ≤ ‖c‖`. -/
theorem abs_ckEvalHom_le (p : Option (Fin n) → ℝ) (hpx : ∀ j, |p (some j)| ≤ s / 2)
    (hpt : |p none| ≤ ρ / 2) (c : ckWeighted n s ρ) : |ckEvalHom p hpx hpt c| ≤ ‖c‖ :=
  abs_psEval_le_of_mem_ckWeighted hs.out hρ.out hpx hpt c.2

end Eval

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionFueterBasis

/-!
# The second Taylor expansion is unique

[Bra76a, Remark after Theorem 9.2, p. 24]: if near `a` a function `f : ℝ⁴ → ℍ` is the sum
`∑ₙ ∑_{m} ∑_{r} ((x₀ − a₀)ᵐ/m!) (n−m)!P_r(x − a) c_{n,m,r}` in two ways, `m < min(k, n + 1)` and `r`
running over the combinations with repetition of `{1, 2, 3}`, the coefficients agree
(`basic_series_coeff_unique`).

## The argument

The degree-`n` terms `dₙ` of the difference are homogeneous, `dₙ(th) = tⁿdₙ(h)`, and
`∑ₙ dₙ(h) = 0` for small `h`. For fixed `h`, `t ↦ ∑ₙ tⁿ dₙ(h)` is then a power series in one real
variable summing to `0` near `t = 0`, so its coefficients `dₙ(h)` vanish
(`eq_zero_of_hasSum_homogeneous`, by `HasFPowerSeriesAt.eq_zero`). Each `dₙ` is then a vanishing
combination of basic polynomials of degree `n`, and their freedom ([Bra76a, Lemma 7.3]) gives the
coefficients.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-- A sequence of homogeneous maps, `dₙ(th) = tⁿdₙ(h)`, whose sum vanishes near `0` vanishes. -/
theorem eq_zero_of_hasSum_homogeneous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ → E → F}
    (hd : ∀ n (t : ℝ) h, d n (t • h) = t ^ n • d n h) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ∀ h, ‖h‖ < ρ → HasSum (fun n => d n h) 0) (n : ℕ) (h : E) : d n h = 0 := by
  set r : NNReal := ⟨ρ / (2 * (‖h‖ + 1)), by positivity⟩
  have hr : (r : ℝ) * ‖h‖ < ρ := by
    change ρ / (2 * (‖h‖ + 1)) * ‖h‖ < ρ
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg h]
  have hr0 : (0 : ℝ) < r := by change 0 < ρ / (2 * (‖h‖ + 1)); positivity
  let p : FormalMultilinearSeries ℝ ℝ F := fun n =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (d n h)
  have hpy : ∀ (n : ℕ) (y : ℝ), (p n fun _ => y) = d n (y • h) := fun n y => by
    simp [p, hd]
  have hp : HasFPowerSeriesOnBall (fun _ : ℝ => (0 : F)) p 0 r := by
    refine ⟨p.le_radius_of_tendsto (l := 0) ?_, by exact_mod_cast hr0, fun {y} hy => ?_⟩
    · have h1 := ((hs ((r : ℝ) • h) (by
        rw [norm_smul, NNReal.norm_eq]; exact hr)).summable.tendsto_atTop_zero).norm
      rw [norm_zero] at h1
      refine h1.congr fun n => ?_
      change _ = ‖ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (d n h)‖ * (r : ℝ) ^ n
      rw [hd, norm_smul, norm_pow, NNReal.norm_eq, ContinuousMultilinearMap.norm_mkPiRing, mul_comm]
    · simp only [hpy]
      refine hs _ ?_
      rw [norm_smul]
      have : ‖y‖ < r := by simpa using hy
      calc ‖y‖ * ‖h‖ ≤ r * ‖h‖ := mul_le_mul_of_nonneg_right this.le (norm_nonneg h)
        _ < ρ := hr
  have h0 := hp.hasFPowerSeriesAt.eq_zero
  have h1 := hpy n 1
  rw [one_smul, h0] at h1
  exact h1.symm

theorem quaternionZ_smul (l : Fin 3) (t : ℝ) (x : EuclideanPoint 4) :
    quaternionZ l (t • x) = t • quaternionZ l x := by
  simp only [quaternionZ, Pi.smul_apply, smul_eq_mul, Quaternion.coe_mul, smul_sub,
    Quaternion.coe_mul_eq_smul, smul_mul_assoc]

theorem fueterProduct_smul : ∀ {d : ℕ} (s : Fin d → Fin 3) (t : ℝ) (x : EuclideanPoint 4),
    fueterProduct s (t • x) = t ^ d • fueterProduct s x
  | 0, s, t, x => by simp [fueterProduct]
  | d + 1, s, t, x => by
    rw [← Fin.cons_self_tail s, fueterProduct_cons, fueterProduct_cons, quaternionZ_smul,
      fueterProduct_smul, smul_mul_smul_comm, pow_succ']

theorem fueterSym_smul {d : ℕ} (s : Fin d → Fin 3) (t : ℝ) (x : EuclideanPoint 4) :
    fueterSym s (t • x) = t ^ d • fueterSym s x := by
  simp only [fueterSym, fueterProduct_smul, Finset.smul_sum]

/-- **[Bra76a, Remark after Theorem 9.2, p. 24]**: the expansion of a function near `a` in the
basic polynomials `((x₀ − a₀)ᵐ/m!) (n−m)!P_r(x − a)`, `r` a combination, has unique coefficients. -/
theorem basic_series_coeff_unique {k : ℕ} {f : EuclideanPoint 4 → ℍ} {a : EuclideanPoint 4}
    {V : Set (EuclideanPoint 4)} (hV : V ∈ 𝓝 a)
    (c c' : (n : ℕ) → (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ)
    (hc : ∀ x ∈ V, HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        axisPower m (x 0 - a 0) • (fueterSym r (x - a) * c n m r)) (f x))
    (hc' : ∀ x ∈ V, HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        axisPower m (x 0 - a 0) • (fueterSym r (x - a) * c' n m r)) (f x)) :
    ∀ n, ∀ m < min k (n + 1), ∀ r : Fin (n - m) → Fin 3, Monotone r → c n m r = c' n m r := by
  set d : ℕ → EuclideanPoint 4 → ℍ := fun n h => ∑ m ∈ Finset.range (min k (n + 1)),
    ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
      axisPower m (h 0) • (fueterSym r h * (c n m r - c' n m r)) with hd
  have hhom : ∀ n (t : ℝ) h, d n (t • h) = t ^ n • d n h := fun n t h => by
    simp only [hd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r _ => ?_
    have hmn : m ≤ n := by
      have := Finset.mem_range.1 hm; omega
    rw [Pi.smul_apply, smul_eq_mul, fueterSym_smul, smul_mul_assoc, smul_smul, smul_smul]
    congr 1
    simp only [axisPower, mul_pow]
    rw [show t ^ n = t ^ (n - m) * t ^ m by rw [← pow_add, Nat.sub_add_cancel hmn]]
    ring
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hs : ∀ h : EuclideanPoint 4, ‖h‖ < ρ → HasSum (fun n => d n h) 0 := fun h hh => by
    have hx : a + h ∈ V := hball (by simpa [dist_eq_norm] using hh)
    have := (hc _ hx).sub (hc' _ hx)
    rw [sub_self] at this
    refine this.congr_fun fun n => ?_
    simp only [hd, add_sub_cancel_left, Pi.add_apply, mul_sub, smul_sub, Finset.sum_sub_distrib]
  intro n m hm r hr
  have h0 := eq_zero_of_hasSum_homogeneous hhom hρ hs n
  exact sub_eq_zero.1 (eq_zero_of_sum_basic_eq_zero (k := min k (n + 1)) (n := n)
    (fun m r => c n m r - c' n m r) h0 m hm r hr)

end CliffordAnalysis

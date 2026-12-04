/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BaileySummation

/-!
# The Ferrers function `P_ν^μ` on `(−1, 1)`

Clifford-free.  [BDeSS04, §4, p. 10] calls the associated Legendre function of the first kind

`P_ν^μ(x) = (1/Γ(1 − μ)) ((1 + x)/(1 − x))^{μ/2} ₂F₁(−ν, ν + 1; 1 − μ; (1 − x)/2)`,   `−1 < x < 1`

(`ferrersP`), the Ferrers function of the cut `(−1, 1)`.  This file proves:

* `analyticAt_ferrersP` — `P_ν^μ` is real-analytic on `(−1, 1)` when `1 − μ` is not a nonpositive
  integer (through `analyticAt_rpow_const_of_pos`, `f^r = exp(r log f)` for `f > 0`);
* `tendsto_ferrersP_div` — **the behaviour near `+1`** [BDeSS04, §5, p. 13]: for
  `μ ≠ 1, 2, 3, …`, `P_ν^μ(x)/(2^{μ/2} (1 − x)^{−μ/2}/Γ(1 − μ)) → 1` as `x → 1⁻`;
* `exists_ferrersP_ne_zero`, `continuousOn_ferrersP_one_add_sq` — `ρ ↦ P_ν^μ((1 + ρ²)^{−1/2})` is
  continuous on `(0, ∞)` and not identically `0` there, `μ < 1` (used for [BDeSS04, §§4–5]);
* `ferrersP_zero` — `P_ν^μ(0) = 2^μ √π/(Γ((1 − ν − μ)/2) Γ(1 + (ν − μ)/2))` for `μ < 1` and every
  `ν`, Lean's `Γ` read as `0` at its poles (Bailey's theorem `ordinaryHypergeometric_bailey`);
* `ferrersP_zero_eq_cos` — **the printed value** [BDeSS04, §5, p. 13]
  `P_ν^μ(0) = 2^μ π^{−1/2} cos(π(ν + μ)/2) Γ(1/2 + (ν + μ)/2)/Γ(1 + (ν − μ)/2)` for `μ < 1` and
  `ν + μ ∉ {−1, −3, −5, …}` (Euler's reflection formula);
* `ferrersP_zero_of_odd` — at `ν + μ = −(2k + 1)` the printed product
  `cos(π(ν + μ)/2) Γ(1/2 + (ν + μ)/2)` is `0 · ∞`; the value there is
  `2^μ √π/(k! Γ(1 + (ν − μ)/2))`, nonzero for `ν − μ > −2` (`ferrersP_zero_of_odd_ne_zero`), so
  the printed form is read off these points (in Lean it would be `0`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Filter Topology Set
open scoped Nat

namespace ClassicalAnalysis

/-- **The Ferrers function** (associated Legendre function of the first kind on the cut)
[BDeSS04, §4, p. 10]:
`P_ν^μ(x) = (1/Γ(1 − μ)) ((1 + x)/(1 − x))^{μ/2} ₂F₁(−ν, ν + 1; 1 − μ; (1 − x)/2)`, meant for
`−1 < x < 1`. -/
def ferrersP (ν μ x : ℝ) : ℝ :=
  1 / Gamma (1 - μ) * ((1 + x) / (1 - x)) ^ (μ / 2) *
    ₂F₁ (-ν) (ν + 1) (1 - μ) ((1 - x) / 2)

/-- `x ↦ f(x)^r` is real-analytic where `f` is and `f > 0`. -/
theorem analyticAt_rpow_const_of_pos {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (h : 0 < f x)
    (r : ℝ) : AnalyticAt ℝ (fun y => f y ^ r) x := by
  have h1 : AnalyticAt ℝ (fun y => Real.exp (Real.log (f y) * r)) x :=
    analyticAt_rexp.comp ((hf.log h).mul analyticAt_const)
  refine h1.congr ?_
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds h)] with y hy
  exact (rpow_def_of_pos hy r).symm

/-- A positive `c` is not a nonpositive integer. -/
theorem ne_neg_nat_of_pos {c : ℝ} (hc : 0 < c) : ∀ n : ℕ, (n : ℝ) ≠ -c := fun n h => by
  have := n.cast_nonneg (α := ℝ)
  linarith

/-- `P_ν^μ` is real-analytic on `(−1, 1)` when `1 − μ` is not a nonpositive integer. -/
theorem analyticAt_ferrersP (ν : ℝ) {μ : ℝ} (hμ : ∀ n : ℕ, (n : ℝ) ≠ -(1 - μ)) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) : AnalyticAt ℝ (ferrersP ν μ) x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have hq : AnalyticAt ℝ (fun y : ℝ => (1 + y) / (1 - y)) x :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) h2.ne'
  have hF : AnalyticAt ℝ (fun y : ℝ => ₂F₁ (-ν) (ν + 1) (1 - μ) ((1 - y) / 2)) x := by
    refine (analyticAt_ordinaryHypergeometric (-ν) (ν + 1) hμ ?_).comp
      ((analyticAt_const.sub analyticAt_id).div_const)
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  exact (analyticAt_const.mul (analyticAt_rpow_const_of_pos hq (div_pos h1 h2) _)).mul hF

/-! ### The behaviour near `+1` -/

/-- **The behaviour of `P_ν^μ` near `+1`** [BDeSS04, §5, p. 13]: for `μ ≠ 1, 2, 3, …`,
`P_ν^μ(x) ∼ 2^{μ/2} (1 − x)^{−μ/2}/Γ(1 − μ)` as `x → 1⁻`, i.e. the ratio tends to `1`. -/
theorem tendsto_ferrersP_div (ν : ℝ) {μ : ℝ} (hμ : ∀ n : ℕ, (n : ℝ) ≠ -(1 - μ)) :
    Tendsto (fun x => ferrersP ν μ x / (2 ^ (μ / 2) * (1 - x) ^ (-μ / 2) / Gamma (1 - μ)))
      (𝓝[<] 1) (𝓝 1) := by
  have hΓ := Gamma_ne_zero_of_ne_neg_nat hμ
  set g : ℝ → ℝ := fun x => ((1 + x) / 2) ^ (μ / 2) * ₂F₁ (-ν) (ν + 1) (1 - μ) ((1 - x) / 2)
    with hg
  have hgc : ContinuousAt g 1 := by
    have hF : ContinuousAt (fun y : ℝ => ₂F₁ (-ν) (ν + 1) (1 - μ) ((1 - y) / 2)) 1 := by
      refine ContinuousAt.comp (g := ₂F₁ (-ν) (ν + 1) (1 - μ)) ?_ (by fun_prop)
      exact (analyticAt_ordinaryHypergeometric (-ν) (ν + 1) hμ (by norm_num)).continuousAt
    refine ContinuousAt.mul ?_ hF
    exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
  have hg1 : g 1 = 1 := by
    simp only [hg]
    norm_num
  have h := hgc.tendsto
  rw [hg1] at h
  refine (tendsto_nhdsWithin_of_tendsto_nhds h).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  simp only [hg, ferrersP]
  rw [div_rpow h1.le h2.le, div_rpow h1.le (by norm_num),
    show -μ / 2 = -(μ / 2) by ring, rpow_neg h2.le]
  have : 0 < (1 - x) ^ (μ / 2) := rpow_pos_of_pos h2 _
  have : 0 < (2 : ℝ) ^ (μ / 2) := by positivity
  field_simp

/-! ### The value at `0` -/

/-- **`P_ν^μ(0) = 2^μ √π/(Γ((1 − ν − μ)/2) Γ(1 + (ν − μ)/2))`** for `μ < 1` and every real `ν`,
with Lean's `Γ` read as `0` at its poles and `x/0 = 0` (Bailey's theorem). -/
theorem ferrersP_zero (ν : ℝ) {μ : ℝ} (hμ : μ < 1) :
    ferrersP ν μ 0 = 2 ^ μ * √π / (Gamma ((1 - ν - μ) / 2) * Gamma (1 + (ν - μ) / 2)) := by
  have hc : 0 < 1 - μ := by linarith
  have hB := ordinaryHypergeometric_bailey hc (-ν)
  rw [show 1 - -ν = ν + 1 by ring] at hB
  rw [ferrersP, show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num, hB,
    show (1 + (0 : ℝ)) / (1 - 0) = 1 by norm_num, one_rpow, mul_one,
    show 1 - (1 - μ) = μ by ring, show (-ν + (1 - μ)) / 2 = (1 - ν - μ) / 2 by ring,
    show (1 + (1 - μ) - -ν) / 2 = 1 + (ν - μ) / 2 by ring]
  have := (Gamma_pos_of_pos hc).ne'
  field_simp

/-- `1/Γ((1 − ν − μ)/2) = Γ(1/2 + (ν + μ)/2) cos(π(ν + μ)/2)/π` unless `ν + μ` is one of
`−1, −3, −5, …` (Euler's reflection formula). -/
theorem inv_Gamma_eq_Gamma_mul_cos {s : ℝ} (hs : ∀ k : ℕ, s ≠ -(2 * k + 1)) :
    (Gamma ((1 - s) / 2))⁻¹ = Gamma (1 / 2 + s / 2) * Real.cos (π * s / 2) / π := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 2 + s / 2)
  rw [show 1 - (1 / 2 + s / 2) = (1 - s) / 2 by ring,
    show π * (1 / 2 + s / 2) = π * s / 2 + π / 2 by ring, Real.sin_add_pi_div_two] at hrefl
  by_cases h0 : Gamma ((1 - s) / 2) = 0
  · -- `(1 − s)/2` is a pole: `s` is an odd positive integer and `cos(πs/2) = 0`
    obtain ⟨m, hm⟩ := (Real.Gamma_eq_zero_iff _).mp h0
    have hs' : s = 2 * m + 1 := by linarith
    rw [h0, inv_zero, hs', show π * (2 * (m : ℝ) + 1) / 2 = (m : ℝ) * π + π / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero, zero_div]
  · have hcos : Real.cos (π * s / 2) ≠ 0 := by
      intro hc
      rw [hc, div_zero, mul_eq_zero] at hrefl
      rcases hrefl with h | h
      · obtain ⟨m, hm⟩ := (Real.Gamma_eq_zero_iff _).mp h
        exact hs m (by linarith)
      · exact h0 h
    refine inv_eq_of_mul_eq_one_right ?_
    rw [show Gamma ((1 - s) / 2) * (Gamma (1 / 2 + s / 2) * Real.cos (π * s / 2) / π) =
      Gamma (1 / 2 + s / 2) * Gamma ((1 - s) / 2) * Real.cos (π * s / 2) / π by ring, hrefl]
    field_simp

/-- **The printed value at `0`** [BDeSS04, §5, p. 13]:
`P_ν^μ(0) = 2^μ π^{−1/2} cos(π(ν + μ)/2) Γ(1/2 + (ν + μ)/2)/Γ(1 + (ν − μ)/2)` for `μ < 1` and
`ν + μ ∉ {−1, −3, −5, …}`. -/
theorem ferrersP_zero_eq_cos (ν : ℝ) {μ : ℝ} (hμ : μ < 1)
    (hνμ : ∀ k : ℕ, ν + μ ≠ -(2 * k + 1)) :
    ferrersP ν μ 0 = 2 ^ μ * π ^ (-(1 / 2 : ℝ)) * Real.cos (π / 2 * (ν + μ)) *
      Gamma (1 / 2 + (ν + μ) / 2) / Gamma (1 + (ν - μ) / 2) := by
  have h := inv_Gamma_eq_Gamma_mul_cos hνμ
  rw [show (1 - (ν + μ)) / 2 = (1 - ν - μ) / 2 by ring] at h
  rw [ferrersP_zero ν hμ, div_eq_mul_inv, mul_inv, ← mul_assoc, h,
    show π / 2 * (ν + μ) = π * (ν + μ) / 2 by ring, rpow_neg pi_pos.le, ← Real.sqrt_eq_rpow]
  have hπ : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  have : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have e : √π * π⁻¹ = (√π)⁻¹ := by
    calc √π * π⁻¹ = √π * (√π * √π)⁻¹ := by rw [hπ]
      _ = (√π)⁻¹ := by field_simp
  rw [← e]
  ring

/-- At `ν + μ = −(2k + 1)`, where the printed product `cos(π(ν + μ)/2) Γ(1/2 + (ν + μ)/2)` is
`0 · ∞`: `P_ν^μ(0) = 2^μ √π/(k! Γ(1 + (ν − μ)/2))`. -/
theorem ferrersP_zero_of_odd (ν : ℝ) {μ : ℝ} (hμ : μ < 1) {k : ℕ}
    (hk : ν + μ = -(2 * k + 1)) :
    ferrersP ν μ 0 = 2 ^ μ * √π / ((k ! : ℝ) * Gamma (1 + (ν - μ) / 2)) := by
  rw [ferrersP_zero ν hμ, show (1 - ν - μ) / 2 = (k : ℝ) + 1 by linarith,
    Real.Gamma_nat_eq_factorial]

/-- The value at `ν + μ = −(2k + 1)` is nonzero for `ν − μ > −2`: the printed form, which Lean
would evaluate to `0` there, is read off these points. -/
theorem ferrersP_zero_of_odd_ne_zero (ν : ℝ) {μ : ℝ} (hμ : μ < 1) {k : ℕ}
    (hk : ν + μ = -(2 * k + 1)) (hνμ : -2 < ν - μ) : ferrersP ν μ 0 ≠ 0 := by
  rw [ferrersP_zero_of_odd ν hμ hk]
  have := Gamma_pos_of_pos (show 0 < 1 + (ν - μ) / 2 by linarith)
  have : 0 < √π := Real.sqrt_pos.mpr pi_pos
  positivity

/-- `P_ν^μ((1 + ρ²)^{−1/2})` does not vanish for some `ρ > 0`, `μ < 1`: near `x = 1` it behaves like
`2^{μ/2}(1 − x)^{−μ/2}/Γ(1 − μ)` (`tendsto_ferrersP_div`). -/
theorem exists_ferrersP_ne_zero (ν : ℝ) {μ : ℝ} (hμ : μ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ferrersP ν μ ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) ≠ 0 := by
  have ht := tendsto_ferrersP_div ν (ne_neg_nat_of_pos (by linarith : 0 < 1 - μ))
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), ferrersP ν μ x ≠ 0 :=
    (ht.eventually (eventually_ne_nhds one_ne_zero)).mono fun x hx h0 => hx (by rw [h0, zero_div])
  have hg : Tendsto (fun ρ : ℝ => (1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun ρ : ℝ => (1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) 0 :=
        ((continuous_const.add (continuous_pow 2)).continuousAt).rpow_const (Or.inl (by norm_num))
      have h1 := hc.tendsto
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_rpow] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact Real.rpow_lt_one_of_one_lt_of_neg (by have : (0 : ℝ) < ρ := hρ; nlinarith) (by norm_num)
  obtain ⟨ρ, hne, hρ⟩ := ((hg.eventually hev).and self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ, hne⟩

/-- `(1 + ρ²)^{−1/2} ∈ (−1, 1)` for `ρ > 0`. -/
theorem one_add_sq_rpow_neg_half_mem_Ioo {ρ : ℝ} (hρ : 0 < ρ) :
    (1 + ρ ^ 2) ^ (-(1 / 2 : ℝ)) ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + ρ ^ 2) (-(1 / 2 : ℝ))],
    Real.rpow_lt_one_of_one_lt_of_neg (by nlinarith) (by norm_num)⟩

/-- `ρ ↦ P_ν^μ((1 + ρ²)^{−1/2})` is continuous on `(0, ∞)`, `μ < 1`. -/
theorem continuousOn_ferrersP_one_add_sq (ν : ℝ) {μ : ℝ} (hμ : μ < 1) :
    ContinuousOn (fun ρ : ℝ => ferrersP ν μ ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ)))) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun ρ hρ => ?_
  have hc : ContinuousAt (fun ρ : ℝ => (1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) ρ :=
    ((continuous_const.add (continuous_pow 2)).continuousAt).rpow_const
      (Or.inl (ne_of_gt (show (0 : ℝ) < 1 + ρ ^ 2 by positivity)))
  exact ContinuousAt.comp (f := fun ρ : ℝ => (1 + ρ ^ 2) ^ (-(1 / 2 : ℝ)))
    ((analyticAt_ferrersP ν (ne_neg_nat_of_pos (by linarith))
      (one_add_sq_rpow_neg_half_mem_Ioo hρ)).continuousAt) hc

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Meromorphic.Complex
public import CliffordAnalysis.GeneralizedPower.IntegralContinuation

/-!
# The Beta constants in complex `α`: holomorphy and the order of the poles

[DSS92, III.3.2, (3.6)–(3.7), pp. 334–335]. The source takes `α ∈ ℂ`, `−1 < Re α < 2k + m − 1`,
defines `σ_{m,k}(α) = (1/A_{m+1}) ∫₀^∞ tᵅ (1 + t²)^{−k−(m+1)/2} dt
= (1/(2A_{m+1})) B((2k + m − α)/2, (α + 1)/2)` (3.6), and states that "as holomorphic functions
in `α`, `σ_{m,k}(α)` and `Λ^±_{α,k}(x) Pₖ(x)` have first order poles belonging to, respectively,
the sets `{−1, −3, −5, …} ∪ {2k + m, 2k + m + 2, …}` and `{−1, −2, …} ∪ {2k + m − 1, 2k + m, …}`"
[DSS92, III.3.2, p. 335]. The library's `σ(β) = Γ((β+1)/2) Γ(a − (β+1)/2)/(2 Γ(a))`,
`a = (n + 1)/2 + k`, `m = n` (`betaHalf`, without the factor `1/A_{m+1}`), is real; here it is
read over `ℂ` through Mathlib's complex `Γ`, meromorphic on `ℂ` with `1/Γ` entire:

* `betaHalfComplex`, `betaHalfComplex_ofReal`, `integral_rpow_mul_one_add_sq_rpow_neg_eq` — the
  complex Beta constants, equal to `σ` and to the integral (3.6) at real `α`, `−1 < α < 2a − 1`;
* `meromorphic_betaHalfComplex`, `analyticOnNhd_betaHalfComplex` — `σ` is meromorphic on `ℂ` and
  holomorphic off `betaHalfPoles a = {−2l − 1} ∪ {2a − 1 + 2l}`, `l ∈ ℕ`; for `a = (n+1)/2 + k`
  this is the source's first set (`betaHalfPoles_generalizedPower`);
* `eqOn_betaHalfComplex` — the uniqueness of the continuation: a function holomorphic off
  `betaHalfPoles a` equal to the integral (3.6) on `−1 < α < 2a − 1` is `σ` there;
* `tendsto_mul_betaHalfComplex_neg`, `tendsto_mul_betaHalfComplex_upper` — the residues
  `(α + 2l + 1) σ(α) → ρₗ` and `(α − (2a − 1 + 2l)) σ(α) → −ρₗ` over punctured complex
  neighbourhoods, `ρₗ = (−1)ˡ Γ(a + l)/(l! Γ(a)) ≠ 0` (`betaHalfResidue`), from the residues
  `(s + l) Γ(s) → (−1)ˡ/l!` of the complex `Γ` (`tendsto_add_mul_complexGamma_nhdsNE`);
* `not_tendsto_mul_betaHalf_neg_and_upper` — **the printed `σₗ` fails**: no number is both
  residues of `σ`, which the source's definition of `σₗ` (III.3.2, p. 335) requires;
* `meromorphicOrderAt_betaHalfComplex` — **the pole order**: `σ` has order `−1`, a first order
  pole, at every point of `betaHalfPoles a` (`meromorphicOrderAt_eq_neg_one_of_tendsto`);
* `analyticOnNhd_betaHalfComplex_generalizedPower`,
  `meromorphicOrderAt_betaHalfComplex_generalizedPower` — the coefficients `σ(α + 1)` and `σ(α)` of
  (3.7) are holomorphic off `generalizedPowerPoles n k = {−1, −2, …} ∪ {n + 2k − 1, n + 2k, …}`, the
  source's second set, and for `n ≥ 1` at each of its points one of them has a first order pole and
  the other is holomorphic (`not_mem_betaHalfPoles_and`: the two families of poles are disjoint);
* `generalizedPowerZeroInnerCoeff`, `generalizedPowerZeroOuterCoeff`,
  `generalizedPowerIntegral_zero_fst_eq_re`, `meromorphicOrderAt_generalizedPowerZeroCoeff` — on
  `x₀ = 0`, `Λ_α(0, x) = c₁(α) Pₖ(x) − c₂(α) x Pₖ(x)` with `c₁(α) = |x|^{α+1−n−2k} σ(α + 1)` and
  `c₂(α) = |x|^{α−n−2k} σ(α)` (the computation on p. 334): these complex coefficients are
  holomorphic in `α` off `generalizedPowerPoles n k`, for `n ≥ 1` at each of its points one has a
  first order pole and the other is holomorphic, and at real `α`, `−1 < α < n + 2k − 1`, their real
  parts give the library's `Λ_α(0, x)` (`generalizedPowerIntegral`).

The Clifford algebra is real, so `Λ_α` itself is not defined for complex `α`; its dependence on
`α` in (3.7) and on `x₀ = 0` is through the scalar coefficients above, and that is the part of the
source's statement on `Λ` formalized here. The source's `σₗ` and the residues of `Λ` as limits on
the cone are `GeneralizedPower/IntegralContinuation.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace CliffordAnalysis

/-! ## The order of a simple pole -/

/-- A meromorphic `f` with `(z − p) f(z) → c ≠ 0` as `z → p`, `z ≠ p`, has order `−1` at `p`: a
first order pole. -/
theorem meromorphicOrderAt_eq_neg_one_of_tendsto {f : ℂ → ℂ} {p c : ℂ} (hf : MeromorphicAt f p)
    (hc : c ≠ 0) (h : Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 c)) :
    meromorphicOrderAt f p = -1 := by
  have hlin : MeromorphicAt (fun z : ℂ => z - p) p := (MeromorphicAt.id p).sub (.const p p)
  have h0 : meromorphicOrderAt (fun z => (z - p) * f z) p = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hlin.mul hf)).1 ⟨c, hc, h⟩
  have h1 : meromorphicOrderAt (fun z : ℂ => z - p) p = 1 := by
    rw [show (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl,
      meromorphicOrderAt_eq_int_iff hlin]
    exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z => by simp⟩
  rw [show (fun z => (z - p) * f z) = (fun z : ℂ => z - p) * f from rfl,
    meromorphicOrderAt_mul hlin hf, h1] at h0
  cases hO : meromorphicOrderAt f p with
  | top => rw [hO] at h0; simp at h0
  | coe m =>
    rw [hO, ← WithTop.coe_one, ← WithTop.coe_add] at h0
    have : 1 + m = 0 := by exact_mod_cast h0
    rw [show m = -1 by omega]
    rfl

/-! ## The residues of the complex Gamma function -/

/-- An affine map `z ↦ c z + d`, `c ≠ 0`, maps punctured neighbourhoods in `ℂ` to punctured
neighbourhoods. -/
theorem tendsto_affine_nhdsNE_complex {c : ℂ} (hc : c ≠ 0) (d z₀ : ℂ) :
    Tendsto (fun z => c * z + d) (𝓝[≠] z₀) (𝓝[≠] (c * z₀ + d)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact (by fun_prop : Continuous fun z : ℂ => c * z + d).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    intro h
    apply hz
    simp only [mem_singleton_iff] at h ⊢
    exact mul_left_cancel₀ hc (add_right_cancel h)

/-- `Γ` is holomorphic off its poles: `Γ = 1/(1/Γ)` with `1/Γ` entire. -/
theorem analyticAt_complexGamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    AnalyticAt ℂ Complex.Gamma s := by
  have h : AnalyticAt ℂ (fun s : ℂ => ((Complex.Gamma s)⁻¹)⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.analyticAt s).inv
      (inv_ne_zero (Complex.Gamma_ne_zero hs))
  simpa only [inv_inv] using h

/-- **The residues of the complex `Γ`**: `(s + l) Γ(s) → (−1)ˡ/l!` as `s → −l`, `s ≠ −l`. -/
theorem tendsto_add_mul_complexGamma_nhdsNE (l : ℕ) :
    Tendsto (fun s : ℂ => (s + l) * Complex.Gamma s) (𝓝[≠] (-(l : ℂ)))
      (𝓝 ((-1) ^ l / l.factorial)) := by
  induction l with
  | zero => simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ l ih =>
    have hshift : Tendsto (fun s : ℂ => 1 * s + 1) (𝓝[≠] (-((l + 1 : ℕ) : ℂ)))
        (𝓝[≠] (-(l : ℂ))) := by
      have h := tendsto_affine_nhdsNE_complex (one_ne_zero) 1 (-((l + 1 : ℕ) : ℂ))
      rwa [show 1 * -((l + 1 : ℕ) : ℂ) + 1 = -(l : ℂ) by push_cast; ring] at h
    have hden : Tendsto (fun s : ℂ => s) (𝓝[≠] (-((l + 1 : ℕ) : ℂ)))
        (𝓝 (-((l + 1 : ℕ) : ℂ))) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hne : (-((l + 1 : ℕ) : ℂ)) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero l))
    have h := (ih.comp hshift).div hden hne
    have hval : (-1 : ℂ) ^ l / l.factorial / (-((l + 1 : ℕ) : ℂ)) =
        (-1) ^ (l + 1) / ((l + 1).factorial : ℕ) := by
      rw [Nat.factorial_succ]
      push_cast
      have : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l)
      have : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
      field_simp
      ring
    rw [hval] at h
    refine h.congr' ?_
    have hev : ∀ᶠ s in 𝓝[≠] (-((l + 1 : ℕ) : ℂ)), s ≠ 0 :=
      (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev] with s hs
    simp only [Pi.div_apply, Function.comp_apply, one_mul]
    rw [Complex.Gamma_add_one s hs]
    push_cast
    field_simp
    ring

/-! ## The complex Beta constants -/

/-- **The Beta constants for complex `α`** [DSS92, III.3.2, (3.6), p. 335]:
`σ(α) = Γ((α + 1)/2) Γ(a − (α + 1)/2)/(2 Γ(a))`, the source's `σ_{m,k}(α)` for `a = (m + 1)/2 + k`
without its factor `1/A_{m+1}`. -/
def betaHalfComplex (α : ℂ) (a : ℝ) : ℂ :=
  Complex.Gamma ((α + 1) / 2) * Complex.Gamma (a - (α + 1) / 2) / (2 * Complex.Gamma a)

/-- At real `α` the complex Beta constants are the real ones. -/
theorem betaHalfComplex_ofReal (β a : ℝ) : betaHalfComplex β a = (betaHalf β a : ℂ) := by
  simp only [betaHalfComplex, betaHalf]
  rw [show ((β : ℂ) + 1) / 2 = (((β + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    show (a : ℂ) - (((β + 1) / 2 : ℝ) : ℂ) = ((a - (β + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast
  ring

/-- **The integral (3.6)** [DSS92, III.3.2, (3.6), p. 335]: for real `−1 < β < 2a − 1`,
`∫₀^∞ t^β (1 + t²)^{−a} dt = σ(β)`. -/
theorem integral_rpow_mul_one_add_sq_rpow_neg_eq {β a : ℝ} (hβ : -1 < β) (hβa : β < 2 * a - 1) :
    ((∫ t in Ioi (0 : ℝ), t ^ β * (1 + t ^ 2) ^ (-a) : ℝ) : ℂ) = betaHalfComplex β a := by
  rw [betaHalfComplex_ofReal, (integral_rpow_mul_one_add_sq_rpow_neg hβ (by linarith)).2]
  rfl

/-- The poles `{−2l − 1} ∪ {2a − 1 + 2l}`, `l ∈ ℕ`, of the two Gamma factors of `σ`. -/
def betaHalfPoles (a : ℝ) : Set ℂ :=
  {α | ∃ l : ℕ, α = -(2 * l + 1) ∨ α = 2 * a - 1 + 2 * l}

/-- The poles of `σ` form a countable set. -/
theorem betaHalfPoles_countable (a : ℝ) : (betaHalfPoles a).Countable :=
  ((countable_range fun l : ℕ => -(2 * (l : ℂ) + 1)).union
    (countable_range fun l : ℕ => 2 * (a : ℂ) - 1 + 2 * l)).mono fun _ ⟨l, h⟩ =>
      h.imp (fun h => ⟨l, h.symm⟩) fun h => ⟨l, h.symm⟩

/-- Off `betaHalfPoles a` neither Gamma factor of `σ` has a pole. -/
theorem betaHalf_args_ne {α : ℂ} {a : ℝ} (hα : α ∉ betaHalfPoles a) :
    (∀ m : ℕ, (α + 1) / 2 ≠ -m) ∧ ∀ m : ℕ, (a : ℂ) - (α + 1) / 2 ≠ -m := by
  refine ⟨fun m h => hα ⟨m, Or.inl ?_⟩, fun m h => hα ⟨m, Or.inr ?_⟩⟩
  · linear_combination 2 * h
  · linear_combination -2 * h

/-- `Γ(a) ≠ 0` for `a > 0`. -/
theorem complexGamma_ofReal_ne_zero {a : ℝ} (ha : 0 < a) : Complex.Gamma a ≠ 0 := by
  rw [Complex.Gamma_ofReal]
  exact Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos ha).ne'

/-- **`σ` is meromorphic on `ℂ`** [DSS92, III.3.2, p. 335]. -/
theorem meromorphic_betaHalfComplex (a : ℝ) : Meromorphic fun α : ℂ => betaHalfComplex α a := by
  intro α
  have h₁ : MeromorphicAt (fun α : ℂ => Complex.Gamma ((α + 1) / 2)) α :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  have h₂ : MeromorphicAt (fun α : ℂ => Complex.Gamma (a - (α + 1) / 2)) α :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  exact (h₁.mul h₂).div (.const _ _)

/-- **`σ` is holomorphic off its poles** [DSS92, III.3.2, p. 335]: for `a > 0`, `σ` is analytic at
every `α ∉ betaHalfPoles a`. -/
theorem analyticOnNhd_betaHalfComplex {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (fun α : ℂ => betaHalfComplex α a) (betaHalfPoles a)ᶜ := by
  intro α hα
  obtain ⟨h₁, h₂⟩ := betaHalf_args_ne hα
  have c₁ : AnalyticAt ℂ (fun α : ℂ => Complex.Gamma ((α + 1) / 2)) α :=
    (analyticAt_complexGamma h₁).comp (f := fun α : ℂ => (α + 1) / 2) (by fun_prop)
  have c₂ : AnalyticAt ℂ (fun α : ℂ => Complex.Gamma (a - (α + 1) / 2)) α :=
    (analyticAt_complexGamma h₂).comp (f := fun α : ℂ => a - (α + 1) / 2) (by fun_prop)
  exact (c₁.mul c₂).div analyticAt_const
    (mul_ne_zero two_ne_zero (complexGamma_ofReal_ne_zero ha))

/-- **The holomorphic continuation of (3.6) is unique** [DSS92, III.3.2, (3.6), p. 335]: for
`a > 0`, a function `F` holomorphic off `betaHalfPoles a` with
`F(β) = ∫₀^∞ t^β (1 + t²)^{−a} dt` for real `−1 < β < 2a − 1` is `σ` off `betaHalfPoles a`. -/
theorem eqOn_betaHalfComplex {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (betaHalfPoles a)ᶜ)
    (h : ∀ β : ℝ, -1 < β → β < 2 * a - 1 →
      F β = ((∫ t in Ioi (0 : ℝ), t ^ β * (1 + t ^ 2) ^ (-a) : ℝ) : ℂ)) :
    EqOn F (fun α => betaHalfComplex α a) (betaHalfPoles a)ᶜ := by
  have hconn : IsPreconnected (betaHalfPoles a)ᶜ :=
    ((betaHalfPoles_countable a).isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hmem : ((a - 1 : ℝ) : ℂ) ∈ (betaHalfPoles a)ᶜ := by
    rintro ⟨l, hl | hl⟩ <;>
    · have := congrArg Complex.re hl
      simp at this
      have : (0 : ℝ) ≤ l := l.cast_nonneg
      linarith
  refine hF.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_betaHalfComplex ha) hconn hmem
    ?_
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] (a - 1), F x = betaHalfComplex x a := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show -1 < a - 1 by linarith)
      (show a - 1 < 2 * a - 1 by linarith))] with x hx
    rw [h x hx.1 hx.2, integral_rpow_mul_one_add_sq_rpow_neg_eq hx.1 hx.2]
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (a - 1)) (𝓝[≠] ((a - 1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by
      simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
      exact hx
  exact ht.frequently hev.frequently

/-! ## The residues and the order of the poles -/

/-- **The residues of `σ` at `−2l − 1`** [DSS92, III.3.2, p. 335]: for `a > 0`,
`(α + 2l + 1) σ(α) → (−1)ˡ Γ(a + l)/(l! Γ(a))` as `α → −2l − 1` in `ℂ`. -/
theorem tendsto_mul_betaHalfComplex_neg (l : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun α : ℂ => (α + (2 * l + 1)) * betaHalfComplex α a) (𝓝[≠] (-(2 * l + 1 : ℂ)))
      (𝓝 (betaHalfResidue l a)) := by
  have hmap : Tendsto (fun α : ℂ => (1 / 2) * α + 1 / 2) (𝓝[≠] (-(2 * l + 1 : ℂ)))
      (𝓝[≠] (-(l : ℂ))) := by
    have h := tendsto_affine_nhdsNE_complex (c := 1 / 2) (by norm_num) (1 / 2)
      (-(2 * l + 1 : ℂ))
    rwa [show 1 / 2 * -(2 * l + 1 : ℂ) + 1 / 2 = -(l : ℂ) by ring] at h
  have h₁ := (tendsto_add_mul_complexGamma_nhdsNE l).comp hmap
  have hpole : ∀ m : ℕ, (a : ℂ) - (-(2 * l + 1 : ℂ) + 1) / 2 ≠ -m := by
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ l := l.cast_nonneg
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hc : ContinuousAt (fun α : ℂ => Complex.Gamma (a - (α + 1) / 2)) (-(2 * l + 1 : ℂ)) :=
    ((analyticAt_complexGamma hpole).comp
      (f := fun α : ℂ => a - (α + 1) / 2) (by fun_prop)).continuousAt
  have h₂ := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-(2 * l + 1 : ℂ))}ᶜ))
  have h := ((h₁.const_mul 2).mul h₂).div_const (2 * Complex.Gamma a)
  have hval : 2 * ((-1) ^ l / l.factorial) * Complex.Gamma (a - (-(2 * l + 1 : ℂ) + 1) / 2) /
      (2 * Complex.Gamma a) = (betaHalfResidue l a : ℂ) := by
    rw [betaHalfResidue, show (a : ℂ) - (-(2 * l + 1 : ℂ) + 1) / 2 = ((a + l : ℝ) : ℂ) by
      push_cast; ring, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    have : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l)
    push_cast
    field_simp
  rw [hval] at h
  refine h.congr fun α => ?_
  simp only [Function.comp_apply, betaHalfComplex]
  rw [show 1 / 2 * α + 1 / 2 = (α + 1) / 2 by ring]
  ring

/-- The symmetry `σ(2a − 2 − α) = σ(α)` in complex `α`. -/
theorem betaHalfComplex_symm (α : ℂ) (a : ℝ) :
    betaHalfComplex (2 * a - 2 - α) a = betaHalfComplex α a := by
  simp only [betaHalfComplex]
  rw [show (2 * (a : ℂ) - 2 - α + 1) / 2 = a - (α + 1) / 2 by ring,
    show (a : ℂ) - (a - (α + 1) / 2) = (α + 1) / 2 by ring]
  ring

/-- **The residues of `σ` at `2a − 1 + 2l`** [DSS92, III.3.2, p. 335]: for `a > 0`,
`(α − (2a − 1 + 2l)) σ(α) → −(−1)ˡ Γ(a + l)/(l! Γ(a))` as `α → 2a − 1 + 2l` in `ℂ`. -/
theorem tendsto_mul_betaHalfComplex_upper (l : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun α : ℂ => (α - (2 * a - 1 + 2 * l)) * betaHalfComplex α a)
      (𝓝[≠] (2 * a - 1 + 2 * l : ℂ)) (𝓝 (-(betaHalfResidue l a : ℂ))) := by
  have hmap : Tendsto (fun α : ℂ => (-1) * α + (2 * a - 2)) (𝓝[≠] (2 * a - 1 + 2 * l : ℂ))
      (𝓝[≠] (-(2 * l + 1 : ℂ))) := by
    have h := tendsto_affine_nhdsNE_complex (c := -1) (by norm_num) (2 * a - 2)
      (2 * a - 1 + 2 * l : ℂ)
    rwa [show -1 * (2 * a - 1 + 2 * l : ℂ) + (2 * a - 2) = -(2 * l + 1 : ℂ) by ring] at h
  have h := ((tendsto_mul_betaHalfComplex_neg l ha).comp hmap).neg
  refine h.congr fun α => ?_
  simp only [Function.comp_apply]
  rw [show (-1) * α + (2 * a - 2) = 2 * a - 2 - α by ring, betaHalfComplex_symm]
  ring

/-- The residue `ρₗ = (−1)ˡ Γ(a + l)/(l! Γ(a))` is not `0` for `a > 0`. -/
theorem betaHalfResidue_ne_zero (l : ℕ) {a : ℝ} (ha : 0 < a) : betaHalfResidue l a ≠ 0 := by
  have h1 : Real.Gamma (a + l) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2 : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h3 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l)
  simp only [betaHalfResidue]
  exact div_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) h3) h1) h2

/-- **The printed residues fail** [DSS92, III.3.2, p. 335]: the source defines
`σₗ = Res(σ_{m,k}(α), −2l − 1) = Res(σ_{m,k}(α), 2(k + l) + m)`, but the two residues of
`σ(β) = Γ((β+1)/2) Γ(a − (β+1)/2)/(2 Γ(a))`, `a = (m + 1)/2 + k`, are `ρₗ` and `−ρₗ`, `ρₗ ≠ 0`
(`tendsto_mul_betaHalf_neg`, `tendsto_mul_betaHalf_upper`), so no `σₗ` is both. -/
theorem not_tendsto_mul_betaHalf_neg_and_upper (l k m : ℕ) (c : ℝ) :
    ¬ (Tendsto (fun β => (β + (2 * l + 1)) * betaHalf β (((m : ℝ) + 1) / 2 + k))
          (𝓝[≠] (-(2 * l + 1 : ℝ))) (𝓝 c) ∧
        Tendsto (fun β => (β - (2 * (k + l) + m)) * betaHalf β (((m : ℝ) + 1) / 2 + k))
          (𝓝[≠] (2 * (k + l) + m : ℝ)) (𝓝 c)) := by
  rintro ⟨h₁, h₂⟩
  have ha : (0 : ℝ) < ((m : ℝ) + 1) / 2 + k := by positivity
  rw [show (2 * (k + l) + m : ℝ) = 2 * (((m : ℝ) + 1) / 2 + k) - 1 + 2 * l by ring] at h₂
  have e₁ := tendsto_nhds_unique h₁ (tendsto_mul_betaHalf_neg l ha)
  have e₂ := tendsto_nhds_unique h₂ (tendsto_mul_betaHalf_upper l ha)
  exact betaHalfResidue_ne_zero l ha (by linarith)

/-- **`σ` has first order poles at `betaHalfPoles a`** [DSS92, III.3.2, p. 335]: for `a > 0`
and `p ∈ {−2l − 1} ∪ {2a − 1 + 2l}`, the order of `σ` at `p` is `−1`. -/
theorem meromorphicOrderAt_betaHalfComplex {a : ℝ} (ha : 0 < a) {p : ℂ}
    (hp : p ∈ betaHalfPoles a) : meromorphicOrderAt (fun α : ℂ => betaHalfComplex α a) p = -1 := by
  obtain ⟨l, rfl | rfl⟩ := hp
  · refine meromorphicOrderAt_eq_neg_one_of_tendsto (meromorphic_betaHalfComplex a _)
      (Complex.ofReal_ne_zero.2 (betaHalfResidue_ne_zero l ha)) ?_
    exact (tendsto_mul_betaHalfComplex_neg l ha).congr fun α => by ring
  · exact meromorphicOrderAt_eq_neg_one_of_tendsto (meromorphic_betaHalfComplex a _)
      (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (betaHalfResidue_ne_zero l ha)))
      (tendsto_mul_betaHalfComplex_upper l ha)

/-! ## The coefficients of (3.7) -/

/-- The poles `{−1, −2, …} ∪ {n + 2k − 1, n + 2k, …}` of `Λ_α Pₖ` [DSS92, III.3.2, p. 335]. -/
def generalizedPowerPoles (n k : ℕ) : Set ℂ :=
  {α | ∃ l : ℕ, α = -(l + 1) ∨ α = n + 2 * k - 1 + l}

/-- For `a = (n + 1)/2 + k`, the poles of `σ` are the source's first set
`{−1, −3, …} ∪ {n + 2k, n + 2k + 2, …}`. -/
theorem betaHalfPoles_generalizedPower (n k : ℕ) :
    betaHalfPoles (((n : ℝ) + 1) / 2 + k) =
      {α : ℂ | ∃ l : ℕ, α = -(2 * l + 1) ∨ α = n + 2 * k + 2 * l} := by
  ext α
  simp only [betaHalfPoles, mem_ofPred_eq]
  push_cast
  constructor <;> rintro ⟨l, h | h⟩ <;>
    exact ⟨l, by first | exact Or.inl h | exact Or.inr (by rw [h]; ring)⟩

/-- `α + 1 ∈ betaHalfPoles a` or `α ∈ betaHalfPoles a` exactly on `generalizedPowerPoles n k`, for
`a = (n + 1)/2 + k`. -/
theorem mem_generalizedPowerPoles_iff {n k : ℕ} {α : ℂ} :
    α ∈ generalizedPowerPoles n k ↔ α + 1 ∈ betaHalfPoles (((n : ℝ) + 1) / 2 + k) ∨
      α ∈ betaHalfPoles (((n : ℝ) + 1) / 2 + k) := by
  simp only [generalizedPowerPoles, betaHalfPoles, mem_ofPred_eq]
  push_cast
  constructor
  · rintro ⟨l, h | h⟩
    · rcases Nat.even_or_odd l with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inr ⟨j, Or.inl (by rw [h]; push_cast; ring)⟩
      · exact Or.inl ⟨j, Or.inl (by rw [h]; push_cast; ring)⟩
    · rcases Nat.even_or_odd l with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨j, Or.inr (by rw [h]; push_cast; ring)⟩
      · exact Or.inr ⟨j, Or.inr (by rw [h]; push_cast; ring)⟩
  · rintro (⟨j, h | h⟩ | ⟨j, h | h⟩)
    · refine ⟨2 * j + 1, Or.inl ?_⟩
      push_cast
      linear_combination h
    · refine ⟨2 * j, Or.inr ?_⟩
      push_cast
      linear_combination h
    · exact ⟨2 * j, Or.inl (by rw [h]; push_cast; ring)⟩
    · exact ⟨2 * j + 1, Or.inr (by rw [h]; push_cast; ring)⟩

/-- The two families of poles of the coefficients are disjoint for `n ≥ 1`: `σ(α + 1)` and `σ(α)`
do not have a pole at the same `α` (for `n = k = 0` both have one at `α = −1`). -/
theorem not_mem_betaHalfPoles_and {n k : ℕ} (hn : 0 < n) {α : ℂ}
    (h₁ : α + 1 ∈ betaHalfPoles (((n : ℝ) + 1) / 2 + k))
    (h₀ : α ∈ betaHalfPoles (((n : ℝ) + 1) / 2 + k)) : False := by
  rw [betaHalfPoles_generalizedPower] at h₁ h₀
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hi₀ := Nat.cast_nonneg (α := ℝ)
  obtain ⟨i, hi | hi⟩ := h₁ <;> obtain ⟨j, hj | hj⟩ := h₀ <;> rw [hj] at hi <;>
    have := congrArg Complex.re hi <;> simp at this
  · have h' : ((2 * i + 2 : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h'
    omega
  · linarith [hi₀ i, hi₀ j, hi₀ k]
  · linarith [hi₀ i, hi₀ j, hi₀ k]
  · have h' : ((2 * i : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h'
    omega

/-- **The coefficients of (3.7) are holomorphic off `generalizedPowerPoles n k`** [DSS92, III.3.2,
p. 335]: with `a = (n + 1)/2 + k`, `α ↦ σ(α + 1)` and `α ↦ σ(α)` are analytic at every
`α ∉ {−1, −2, …} ∪ {n + 2k − 1, n + 2k, …}`. -/
theorem analyticOnNhd_betaHalfComplex_generalizedPower (n k : ℕ) :
    AnalyticOnNhd ℂ (fun α : ℂ => betaHalfComplex (α + 1) (((n : ℝ) + 1) / 2 + k))
        (generalizedPowerPoles n k)ᶜ ∧
      AnalyticOnNhd ℂ (fun α : ℂ => betaHalfComplex α (((n : ℝ) + 1) / 2 + k))
        (generalizedPowerPoles n k)ᶜ := by
  have ha : (0 : ℝ) < ((n : ℝ) + 1) / 2 + k := by positivity
  refine ⟨fun α hα => ?_, fun α hα => ?_⟩
  · have h : α + 1 ∉ betaHalfPoles (((n : ℝ) + 1) / 2 + k) := fun h =>
      hα (mem_generalizedPowerPoles_iff.2 (Or.inl h))
    exact (analyticOnNhd_betaHalfComplex ha _ h).comp (f := fun α : ℂ => α + 1) (by fun_prop)
  · exact analyticOnNhd_betaHalfComplex ha _ fun h =>
      hα (mem_generalizedPowerPoles_iff.2 (Or.inr h))

/-- **The coefficients of (3.7) have first order poles at `generalizedPowerPoles n k`** [DSS92,
III.3.2, p. 335]: with `a = (n + 1)/2 + k`, `n ≥ 1`, at each
`p ∈ {−1, −2, …} ∪ {n + 2k − 1, n + 2k, …}` one of `α ↦ σ(α + 1)`, `α ↦ σ(α)` has order `−1` and the
other is analytic. -/
theorem meromorphicOrderAt_betaHalfComplex_generalizedPower {n k : ℕ} (hn : 0 < n) {p : ℂ}
    (hp : p ∈ generalizedPowerPoles n k) :
    (meromorphicOrderAt (fun α : ℂ => betaHalfComplex (α + 1) (((n : ℝ) + 1) / 2 + k)) p = -1 ∧
        AnalyticAt ℂ (fun α : ℂ => betaHalfComplex α (((n : ℝ) + 1) / 2 + k)) p) ∨
      (AnalyticAt ℂ (fun α : ℂ => betaHalfComplex (α + 1) (((n : ℝ) + 1) / 2 + k)) p ∧
        meromorphicOrderAt (fun α : ℂ => betaHalfComplex α (((n : ℝ) + 1) / 2 + k)) p = -1) := by
  set a : ℝ := ((n : ℝ) + 1) / 2 + k
  have ha : 0 < a := by positivity
  rcases mem_generalizedPowerPoles_iff.1 hp with h | h
  · refine Or.inl ⟨?_, analyticOnNhd_betaHalfComplex ha _ fun h₀ =>
      not_mem_betaHalfPoles_and hn h h₀⟩
    exact (meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt
      (f := fun α : ℂ => betaHalfComplex α a) (c := 1) (x := p)).trans
      (meromorphicOrderAt_betaHalfComplex ha h)
  · refine Or.inr ⟨?_, meromorphicOrderAt_betaHalfComplex ha h⟩
    have h₁ : p + 1 ∉ betaHalfPoles a := fun h₁ => not_mem_betaHalfPoles_and hn h₁ h
    exact (analyticOnNhd_betaHalfComplex ha _ h₁).comp (f := fun α : ℂ => α + 1) (by fun_prop)

/-! ## The coefficients of `Λ_α` on `x₀ = 0` -/

/-- The coefficient `c₁(α) = σ(α + 1) ρ^{(α+1−n−2k)/2}` of `Pₖ(x)` in `Λ_α(0, x)`, `ρ = |x|²`
[DSS92, III.3.2, p. 334]. -/
def generalizedPowerZeroInnerCoeff (n k : ℕ) (ρ : ℝ) (α : ℂ) : ℂ :=
  betaHalfComplex (α + 1) (((n : ℝ) + 1) / 2 + k) * (ρ : ℂ) ^ ((α + (1 - n - 2 * k)) / 2)

/-- The coefficient `c₂(α) = σ(α) ρ^{(α−n−2k)/2}` of `x Pₖ(x)` in `−Λ_α(0, x)`, `ρ = |x|²`
[DSS92, III.3.2, p. 334]. -/
def generalizedPowerZeroOuterCoeff (n k : ℕ) (ρ : ℝ) (α : ℂ) : ℂ :=
  betaHalfComplex α (((n : ℝ) + 1) / 2 + k) * (ρ : ℂ) ^ ((α + (-n - 2 * k)) / 2)

/-- At real `α` the coefficient `c₁` is real. -/
theorem generalizedPowerZeroInnerCoeff_ofReal (n k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ) :
    generalizedPowerZeroInnerCoeff n k ρ α =
      ((betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k) * ρ ^ ((α + 1 - n - 2 * k) / 2) : ℝ) : ℂ) := by
  rw [generalizedPowerZeroInnerCoeff, Complex.ofReal_mul, Complex.ofReal_cpow hρ,
    ← betaHalfComplex_ofReal]
  push_cast
  ring_nf

/-- At real `α` the coefficient `c₂` is real. -/
theorem generalizedPowerZeroOuterCoeff_ofReal (n k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ) :
    generalizedPowerZeroOuterCoeff n k ρ α =
      ((betaHalf α (((n : ℝ) + 1) / 2 + k) * ρ ^ ((α - n - 2 * k) / 2) : ℝ) : ℂ) := by
  rw [generalizedPowerZeroOuterCoeff, Complex.ofReal_mul, Complex.ofReal_cpow hρ,
    ← betaHalfComplex_ofReal]
  push_cast
  ring_nf

section ZeroFst

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **`Λ_α(0, x)` through the complex coefficients** [DSS92, III.3.2, p. 334]: for real
`−1 < α < n + 2k − 1` and `x ≠ 0`, `Λ_α(0, x) = Re c₁(α) Pₖ(x) − Re c₂(α) x Pₖ(x)`, `c₁(α)`,
`c₂(α)` being real there. -/
theorem generalizedPowerIntegral_zero_fst_eq_re {α : ℝ} {k : ℕ} (hα : -1 < α)
    (hαn : α < n + 2 * k - 1) (P : CliffordPolynomial n) {x : EuclideanPoint n}
    (hx : 0 < euclideanSqNorm x) :
    generalizedPowerIntegral α k P (0, x) =
      (generalizedPowerZeroInnerCoeff n k (euclideanSqNorm x) α).re •
          cliffordPolynomialRealize n P x -
        (generalizedPowerZeroOuterCoeff n k (euclideanSqNorm x) α).re •
          (ιₙ x * cliffordPolynomialRealize n P x) := by
  rw [generalizedPowerIntegral_zero_fst hα hαn P hx,
      generalizedPowerZeroInnerCoeff_ofReal n k hx.le,
    generalizedPowerZeroOuterCoeff_ofReal n k hx.le, Complex.ofReal_re, Complex.ofReal_re,
        smul_smul,
    smul_smul]

end ZeroFst

/-- `α ↦ ρ^{(α + c)/2}` is analytic for `ρ > 0`. -/
theorem analyticAt_ofReal_cpow {ρ : ℝ} (hρ : 0 < ρ) (c α : ℂ) :
    AnalyticAt ℂ (fun α : ℂ => (ρ : ℂ) ^ ((α + c) / 2)) α :=
  analyticAt_const.cpow (by fun_prop) (Complex.ofReal_mem_slitPlane.2 hρ)

/-- `ρ^z ≠ 0` for `ρ > 0`. -/
theorem ofReal_cpow_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : (ρ : ℂ) ^ z ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')]
  exact Complex.exp_ne_zero _

/-- **The coefficients of `Λ_α(0, x)` are holomorphic off `generalizedPowerPoles n k`** [DSS92,
III.3.2, p. 335]: for `ρ > 0`, `c₁` and `c₂` are analytic at every
`α ∉ {−1, −2, …} ∪ {n + 2k − 1, n + 2k, …}`. -/
theorem analyticOnNhd_generalizedPowerZeroCoeff (n k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    AnalyticOnNhd ℂ (generalizedPowerZeroInnerCoeff n k ρ) (generalizedPowerPoles n k)ᶜ ∧
      AnalyticOnNhd ℂ (generalizedPowerZeroOuterCoeff n k ρ) (generalizedPowerPoles n k)ᶜ := by
  obtain ⟨h₁, h₀⟩ := analyticOnNhd_betaHalfComplex_generalizedPower n k
  exact ⟨fun α hα => (h₁ α hα).mul (analyticAt_ofReal_cpow hρ _ α),
    fun α hα => (h₀ α hα).mul (analyticAt_ofReal_cpow hρ _ α)⟩

/-- **The coefficients of `Λ_α(0, x)` have first order poles at `generalizedPowerPoles n k`**
[DSS92, III.3.2, p. 335]: for `n ≥ 1`, `ρ > 0` and each
`p ∈ {−1, −2, …} ∪ {n + 2k − 1, n + 2k, …}`, one of `c₁`, `c₂` has order `−1` at `p` and the other
is analytic there. -/
theorem meromorphicOrderAt_generalizedPowerZeroCoeff {n k : ℕ} (hn : 0 < n) {ρ : ℝ}
    (hρ : 0 < ρ) {p : ℂ}
    (hp : p ∈ generalizedPowerPoles n k) :
    (meromorphicOrderAt (generalizedPowerZeroInnerCoeff n k ρ) p = -1 ∧
        AnalyticAt ℂ (generalizedPowerZeroOuterCoeff n k ρ) p) ∨
      (AnalyticAt ℂ (generalizedPowerZeroInnerCoeff n k ρ) p ∧
        meromorphicOrderAt (generalizedPowerZeroOuterCoeff n k ρ) p = -1) := by
  have e₁ : generalizedPowerZeroInnerCoeff n k ρ =
      (fun α : ℂ => (ρ : ℂ) ^ ((α + (1 - n - 2 * k)) / 2)) *
      fun α : ℂ => betaHalfComplex (α + 1) (((n : ℝ) + 1) / 2 + k) := by
    funext α
    simp only [generalizedPowerZeroInnerCoeff, Pi.mul_apply]
    ring
  have e₀ : generalizedPowerZeroOuterCoeff n k ρ =
      (fun α : ℂ => (ρ : ℂ) ^ ((α + (-n - 2 * k)) / 2)) *
      fun α : ℂ => betaHalfComplex α (((n : ℝ) + 1) / 2 + k) := by
    funext α
    simp only [generalizedPowerZeroOuterCoeff, Pi.mul_apply]
    ring
  have o₁ : meromorphicOrderAt (generalizedPowerZeroInnerCoeff n k ρ) p =
      meromorphicOrderAt (fun α : ℂ => betaHalfComplex (α + 1) (((n : ℝ) + 1) / 2 + k)) p := by
    rw [e₁]
    exact meromorphicOrderAt_mul_of_ne_zero (analyticAt_ofReal_cpow hρ _ p)
      (ofReal_cpow_ne_zero hρ _)
  have o₀ : meromorphicOrderAt (generalizedPowerZeroOuterCoeff n k ρ) p =
      meromorphicOrderAt (fun α : ℂ => betaHalfComplex α (((n : ℝ) + 1) / 2 + k)) p := by
    rw [e₀]
    exact meromorphicOrderAt_mul_of_ne_zero (analyticAt_ofReal_cpow hρ _ p)
      (ofReal_cpow_ne_zero hρ _)
  rw [o₁, o₀]
  rcases meromorphicOrderAt_betaHalfComplex_generalizedPower hn hp with ⟨h₁, h₀⟩ | ⟨h₁, h₀⟩
  · exact Or.inl ⟨h₁, h₀.mul (analyticAt_ofReal_cpow hρ _ p)⟩
  · exact Or.inr ⟨h₁.mul (analyticAt_ofReal_cpow hρ _ p), h₀⟩

end CliffordAnalysis

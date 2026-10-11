/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.GenPowerPlaneWaveNegInteger
import CliffordAnalysis.Hardy.GenPowerContinuation

/-!
# The continuation in `α` of the Cauchy type integrals of the generalized powers

[DSS92, III.3.2, (3.4)–(3.7), pp. 334–335]. The Cauchy type integral
`Λ_α(x) = ∫₀^∞ tᵅ Eₖ(x₀ + t, x) dt` of `Hardy/GenPowerIntegral.lean` converges for
`−1 < α < n + 2k − 1` and satisfies `∂₀ Λ_{α+1} = −(α + 1) Λ_α`. The source: "the expression
(3.5) may thus be used to extend" `Λ_α` holomorphically to every `α ∉ {−1, −2, …}` with
`Re α < 2k + m − 1`, and the residues at the poles of (3.7) are, up to the constants `σₗ`, the
inner and outer generalized powers. Here, for real `α`, `n ≥ 2`:

* `genPowerIntegralCont` — the continuation `Λ_α = ∂₀ʲ Λ_{α+j}/((−(α + j)) ⋯ (−(α + 1)))`,
  `j = ⌈−α⌉`, (3.5) iterated down from `α + j ∈ [0, 1)`; it is monogenic off the half line
  `{(x₀, 0) : x₀ ≤ 0}` (`smoothCKMonogenicOnNhd_genPowerIntegralCont`), is the integral for
  `−1 < α < n + 2k − 1` (`eqOn_genPowerIntegralCont`), and satisfies the recursion formula
  `∂₀ Λ_{α+1} = −(α + 1) Λ_α`, i.e. (3.5) `Λ_α = −∂₀ Λ_{α+1}/(α + 1)`, for every
  `α ∉ {−1, −2, …}`, `α + 1 < n + 2k − 1` (`eqOn_smoothCKTimeDerivative_genPowerIntegralCont`,
  `eqOn_genPowerIntegralCont_smoothCKTimeDerivative`): both sides are monogenic on the connected
  set off the half line (`isPreconnected_negHalfAxis_compl`) and agree on the cone;
* `genPowerClosed`, `eqOn_genPowerIntegralCont_genPowerClosed` — (3.7) for the continuation: on
  `{|x₀| < |x|}`, `Λ_α = σ(α + 1) CK(|x|^{α+1−n−2k} Pₖ) − σ(α) CK(x |x|^{α−n−2k} Pₖ)` with the
  Beta constants `σ(β) = Γ((β+1)/2) Γ(a − (β+1)/2)/(2 Γ(a))`, `a = (n + 1)/2 + k`, read through
  `Γ` for every real `β`; the closed form obeys `∂₀ Φ_α = −α Φ_{α−1}` for `α ∉ {0, n + 2k − 1}`
  (`eqOn_smoothCKTimeDerivative_genPowerClosed`, from `betaHalf_add_one_mul_of_ne`);
* the residues of `σ`: `(β + 2l + 1) σ(β) → ρₗ` as `β → −2l − 1` and
  `(β − (n + 2k + 2l)) σ(β) → −ρₗ` as `β → n + 2k + 2l`, `ρₗ = (−1)ˡ Γ(a + l)/(l! Γ(a))`
  (`tendsto_mul_betaHalf_neg`, `tendsto_mul_betaHalf_upper`, `betaHalfResidue`; from
  `(s + l) Γ(s) → (−1)ˡ/l!`, `tendsto_add_mul_Gamma_nhdsNE`, and `σ(n + 2k − 1 − β) = σ(β)`);
* the residues of `Λ` at `p ∈ {|x₀| < |x|}`, as limits in coordinates over punctured
  neighbourhoods of the pole:

  `(α + 2l + 1) Λ_α → −ρₗ CK(x |x|^{−n−2k−2l−1} Pₖ)`   (`tendsto_mul_genPowerIntegralCont_odd`),
  `(α + 2l + 2) Λ_α → ρₗ CK(|x|^{−n−2k−2l−1} Pₖ)`   (`tendsto_mul_genPowerIntegralCont_even`),

  and of the closed form (3.7) above the range of the integral,

  `(α − (n + 2k + 2l − 1)) Φ_α → −ρₗ CK(|x|^{2l} Pₖ)`   (`tendsto_mul_genPowerClosed_upper_odd`),
  `(α − (n + 2k + 2l)) Φ_α → ρₗ CK(x |x|^{2l} Pₖ)`   (`tendsto_mul_genPowerClosed_upper_even`),

  the generalized powers being continuous in the exponent
  (`continuousAt_innerGenPower_exponent`, `continuousAt_outerGenPower_exponent`).

The source's `σₗ` is defined as `Res(σ_{m,k}(α), −2l − 1) = Res(σ_{m,k}(α), 2(k + l) + m)` and
printed as `(1/(2A_{m+1})) (−1)ˡ/l! · Γ((2(k+l)+m+1)/2)/Γ((2k+m+1)/2)`. The two residues are
opposite, `σ(2k + m − 1 − α) = σ(α)` reversing the orientation, and the residue at `−2l − 1` is
twice the printed value: `Γ((α+1)/2)` has residue `2 Res(Γ, −l)` in `α`. With `σₗ` the residue at
`−2l − 1` (`ρₗ/A_{m+1}`), the first two residue formulas of the source hold for the `+` integral
and the last two hold with the opposite sign. The holomorphy in complex `α` is `Hardy/GenPowerIntegralPoles.lean`.

See the reference key in `references.md`.
-/

noncomputable section

open Set Filter Topology Real

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The residues of the Gamma function and of the Beta constants -/

/-- `Γ` is continuous off its poles. -/
theorem continuousAt_Gamma_of_ne {s : ℝ} (hs : ∀ m : ℕ, s ≠ -m) : ContinuousAt Gamma s :=
  (differentiableAt_Gamma hs).continuousAt

/-- A positive real is not a pole of `Γ`. -/
theorem ne_neg_natCast_of_pos {s : ℝ} (hs : 0 < s) (m : ℕ) : s ≠ -m := by
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  intro h; linarith

/-- A half-integer is not a pole of `Γ`. -/
theorem ne_neg_natCast_of_add_half (j : ℤ) (m : ℕ) : (j : ℝ) + 1 / 2 ≠ -m := by
  intro h
  have h2 : ((2 * (j + m) : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : 2 * (j + m) = -1 := by exact_mod_cast h2
  omega

/-- An affine map `x ↦ c x + d`, `c ≠ 0`, maps punctured neighbourhoods to punctured
neighbourhoods. -/
theorem tendsto_affine_nhdsNE {c : ℝ} (hc : c ≠ 0) (d x₀ : ℝ) :
    Tendsto (fun x => c * x + d) (𝓝[≠] x₀) (𝓝[≠] (c * x₀ + d)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    intro h
    apply hx
    simp only [mem_singleton_iff] at h ⊢
    exact mul_left_cancel₀ hc (by linarith)

/-- **The residues of `Γ`**: `(s + l) Γ(s) → (−1)ˡ/l!` as `s → −l`. -/
theorem tendsto_add_mul_Gamma_nhdsNE (l : ℕ) :
    Tendsto (fun s : ℝ => (s + l) * Gamma s) (𝓝[≠] (-(l : ℝ)))
      (𝓝 ((-1) ^ l / l.factorial)) := by
  induction l with
  | zero =>
    simp only [CharP.cast_eq_zero, add_zero, neg_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    have hc : ContinuousAt (fun s : ℝ => Gamma (s + 1)) 0 := by
      have h1 := continuousAt_Gamma_of_ne (s := 1) (ne_neg_natCast_of_pos one_pos)
      exact ContinuousAt.comp (g := Gamma) (f := fun s : ℝ => s + 1) (by simpa using h1)
        (by fun_prop)
    have h1 : Tendsto (fun s : ℝ => Gamma (s + 1)) (𝓝[≠] 0) (𝓝 1) := by
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using this
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Gamma_add_one hs
  | succ l ih =>
    have hshift : Tendsto (fun s : ℝ => s + 1) (𝓝[≠] (-((l + 1 : ℕ) : ℝ))) (𝓝[≠] (-(l : ℝ))) := by
      have h := tendsto_affine_nhdsNE (one_ne_zero) 1 (-((l + 1 : ℕ) : ℝ))
      simp only [one_mul] at h
      rwa [show -((l + 1 : ℕ) : ℝ) + 1 = -(l : ℝ) by push_cast; ring] at h
    have hden : Tendsto (fun s : ℝ => s) (𝓝[≠] (-((l + 1 : ℕ) : ℝ))) (𝓝 (-((l + 1 : ℕ) : ℝ))) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hne : (-((l + 1 : ℕ) : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
      linarith
    have h := (ih.comp hshift).div hden hne
    have hval : (-1 : ℝ) ^ l / l.factorial / (-((l + 1 : ℕ) : ℝ)) =
        (-1) ^ (l + 1) / ((l + 1).factorial : ℕ) := by
      rw [Nat.factorial_succ]
      push_cast
      have : (l.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hval] at h
    refine h.congr' ?_
    have hev : ∀ᶠ s in 𝓝[≠] (-((l + 1 : ℕ) : ℝ)), s ≠ 0 :=
      (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev] with s hs
    simp only [Pi.div_apply, Function.comp_apply]
    rw [Gamma_add_one hs]
    push_cast
    field_simp
    ring

/-- The residue `(−1)ˡ Γ(a + l)/(l! Γ(a))` of the Beta constants at `−2l − 1`. -/
def betaHalfResidue (l : ℕ) (a : ℝ) : ℝ := (-1) ^ l / l.factorial * Gamma (a + l) / Gamma a

/-- The Beta constants are continuous in `β` off the poles of the two Gamma factors. -/
theorem continuousAt_betaHalf {β a : ℝ} (h₁ : ∀ m : ℕ, (β + 1) / 2 ≠ -m)
    (h₂ : ∀ m : ℕ, a - (β + 1) / 2 ≠ -m) : ContinuousAt (fun β => betaHalf β a) β := by
  unfold betaHalf
  have c₁ : ContinuousAt (fun β : ℝ => Gamma ((β + 1) / 2)) β :=
    (continuousAt_Gamma_of_ne h₁).comp (f := fun β : ℝ => (β + 1) / 2) (by fun_prop)
  have c₂ : ContinuousAt (fun β : ℝ => Gamma (a - (β + 1) / 2)) β :=
    (continuousAt_Gamma_of_ne h₂).comp (f := fun β : ℝ => a - (β + 1) / 2) (by fun_prop)
  exact (c₁.mul c₂).div_const _

/-- **The residues of the Beta constants at `−2l − 1`** [DSS92, III.3.2, p. 335]:
`(β + 2l + 1) σ(β) → (−1)ˡ Γ(a + l)/(l! Γ(a))` as `β → −2l − 1`, `a > 0`. -/
theorem tendsto_mul_betaHalf_neg (l : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun β => (β + (2 * l + 1)) * betaHalf β a) (𝓝[≠] (-(2 * l + 1 : ℝ)))
      (𝓝 (betaHalfResidue l a)) := by
  have hmap : Tendsto (fun β : ℝ => (1 / 2) * β + 1 / 2) (𝓝[≠] (-(2 * l + 1 : ℝ)))
      (𝓝[≠] (-(l : ℝ))) := by
    have h := tendsto_affine_nhdsNE (c := 1 / 2) (by norm_num) (1 / 2) (-(2 * l + 1 : ℝ))
    rwa [show 1 / 2 * -(2 * l + 1 : ℝ) + 1 / 2 = -(l : ℝ) by ring] at h
  have h₁ := (tendsto_add_mul_Gamma_nhdsNE l).comp hmap
  have hc : ContinuousAt (fun β : ℝ => Gamma (a - (β + 1) / 2)) (-(2 * l + 1 : ℝ)) :=
    (continuousAt_Gamma_of_ne (s := a - (-(2 * l + 1 : ℝ) + 1) / 2)
      (ne_neg_natCast_of_pos (by have : (0 : ℝ) ≤ l := l.cast_nonneg; linarith))).comp
      (f := fun β : ℝ => a - (β + 1) / 2) (by fun_prop)
  have h₂ := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-(2 * l + 1 : ℝ))}ᶜ))
  have h := ((h₁.const_mul 2).mul h₂).div_const (2 * Gamma a)
  have hval : 2 * ((-1) ^ l / l.factorial) * Gamma (a - (-(2 * l + 1 : ℝ) + 1) / 2) /
      (2 * Gamma a) = betaHalfResidue l a := by
    rw [betaHalfResidue, show a - (-(2 * l + 1 : ℝ) + 1) / 2 = a + l by ring]
    have : Gamma a ≠ 0 := (Gamma_pos_of_pos ha).ne'
    field_simp
  rw [hval] at h
  refine h.congr fun β => ?_
  simp only [Function.comp_apply, betaHalf]
  rw [show 1 / 2 * β + 1 / 2 = (β + 1) / 2 by ring]
  ring

/-- **The residues of the Beta constants at `2a − 1 + 2l`** [DSS92, III.3.2, p. 335]: by the
symmetry `σ(2a − 2 − β) = σ(β)`, `(β − (2a − 1 + 2l)) σ(β) → −(−1)ˡ Γ(a + l)/(l! Γ(a))`, the
negative of the residue at `−2l − 1`. -/
theorem tendsto_mul_betaHalf_upper (l : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun β => (β - (2 * a - 1 + 2 * l)) * betaHalf β a) (𝓝[≠] (2 * a - 1 + 2 * l))
      (𝓝 (-betaHalfResidue l a)) := by
  have hmap : Tendsto (fun β : ℝ => (-1) * β + (2 * a - 2)) (𝓝[≠] (2 * a - 1 + 2 * l))
      (𝓝[≠] (-(2 * l + 1 : ℝ))) := by
    have h := tendsto_affine_nhdsNE (c := -1) (by norm_num) (2 * a - 2) (2 * a - 1 + 2 * l)
    rwa [show -1 * (2 * a - 1 + 2 * l) + (2 * a - 2) = -(2 * l + 1 : ℝ) by ring] at h
  have h := ((tendsto_mul_betaHalf_neg l ha).comp hmap).neg
  refine h.congr fun β => ?_
  simp only [Function.comp_apply]
  rw [show (-1) * β + (2 * a - 2) = 2 * a - 2 - β by ring, betaHalf_symm]
  ring

/-! ## The closed form for every exponent -/

/-- **The closed form of the Cauchy type integrals** [DSS92, III.3.2, (3.7), p. 335], for every
real `α`: `σ(α + 1) CK(|x|^{α+1−n−2k} Pₖ) − σ(α) CK(x |x|^{α−n−2k} Pₖ)`, the Beta constants
`σ` read through `Γ` for every `α` (`0` at the poles, Mathlib's `Γ` vanishing there). -/
def genPowerClosed (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k) • innerGenPower (α + 1 - n - 2 * k) k P p -
    betaHalf α (((n : ℝ) + 1) / 2 + k) • outerGenPower (α - n - 2 * k) k P p

/-- The closed form is monogenic on `{|x₀| < |x|}` for every `α`. -/
theorem smoothCKMonogenicOnNhd_genPowerClosed {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (α : ℝ) :
    SmoothCKMonogenicOnNhd (genPowerClosed α k P) (axialDomain n genPowDomain) := by
  have hΩ : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  exact ((smoothCKMonogenicOnNhd_innerGenPower _ hP).const_smul hΩ _).sub hΩ
    ((smoothCKMonogenicOnNhd_outerGenPower _ hP).const_smul hΩ _)

/-- The Beta constants: `σ(α + 1)(n + 2k − 1 − α) = α σ(α − 1)` for `α ≠ 0`,
`α ≠ n + 2k − 1`: `Γ(s + 1) = s Γ(s)` for `s ≠ 0`. -/
theorem betaHalf_add_one_mul_of_ne {α a : ℝ} (hα : α ≠ 0) (ha : a - (α + 2) / 2 ≠ 0)
    (hΓ : Gamma a ≠ 0) :
    betaHalf (α + 1) a * (2 * (a - (α + 2) / 2)) = α * betaHalf (α - 1) a := by
  have h1 : Gamma ((α + 1 + 1) / 2) = α / 2 * Gamma (α / 2) := by
    rw [show (α + 1 + 1) / 2 = α / 2 + 1 by ring, Gamma_add_one (div_ne_zero hα two_ne_zero)]
  have h2 : Gamma (a - α / 2) = (a - (α + 2) / 2) * Gamma (a - (α + 2) / 2) := by
    rw [show a - α / 2 = (a - (α + 2) / 2) + 1 by ring, Gamma_add_one ha]
  simp only [betaHalf]
  rw [h1, show a - (α + 1 + 1) / 2 = a - (α + 2) / 2 by ring, show (α - 1 + 1) / 2 = α / 2 by ring,
    h2]
  field_simp

/-- **`∂₀ Φ_α = −α Φ_{α−1}`** for the closed form on `{|x₀| < |x|}`, `n ≥ 2`, `α ≠ 0`,
`α ≠ n + 2k − 1` [DSS92, III.3.2, p. 334, the recursion formula before (3.5)]. -/
theorem eqOn_smoothCKTimeDerivative_genPowerClosed (hn : 2 ≤ n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : α ≠ 0)
    (hαn : α ≠ n + 2 * k - 1) :
    EqOn (smoothCKTimeDerivative (genPowerClosed α k P))
      (fun p => (-α) • genPowerClosed (α - 1) k P p) (axialDomain n genPowDomain) := by
  intro p hp
  set a : ℝ := ((n : ℝ) + 1) / 2 + k
  have hI := (smoothCKMonogenicOnNhd_innerGenPower (α + 1 - n - 2 * k) hP) p hp
  have hO := (smoothCKMonogenicOnNhd_outerGenPower (α - n - 2 * k) hP) p hp
  have hdI : DifferentiableAt ℝ (ckCoordinates fun q =>
      betaHalf (α + 1) a • innerGenPower (α + 1 - n - 2 * k) k P q) p := by
    have h := hI.1.differentiableAt (by simp)
    have he : ckCoordinates
        (fun q => betaHalf (α + 1) a • innerGenPower (α + 1 - n - 2 * k) k P q) =
        betaHalf (α + 1) a • ckCoordinates (innerGenPower (α + 1 - n - 2 * k) k P) := by
      funext q; simp [ckCoordinates]
    rw [he]; exact h.const_smul _
  have hdO : DifferentiableAt ℝ (ckCoordinates fun q =>
      betaHalf α a • outerGenPower (α - n - 2 * k) k P q) p := by
    have h := hO.1.differentiableAt (by simp)
    have he : ckCoordinates (fun q => betaHalf α a • outerGenPower (α - n - 2 * k) k P q) =
        betaHalf α a • ckCoordinates (outerGenPower (α - n - 2 * k) k P) := by
      funext q; simp [ckCoordinates]
    rw [he]; exact h.const_smul _
  have hfun : genPowerClosed α k P = fun q =>
      betaHalf (α + 1) a • innerGenPower (α + 1 - n - 2 * k) k P q -
        betaHalf α a • outerGenPower (α - n - 2 * k) k P q := rfl
  rw [hfun, smoothCKTimeDerivative_sub_apply hdI hdO, smoothCKTimeDerivative_const_smul,
    smoothCKTimeDerivative_const_smul,
    eqOn_smoothCKTimeDerivative_innerGenPower hn _ hP hp,
    eqOn_smoothCKTimeDerivative_outerGenPower hn _ hP hp]
  dsimp only
  simp only [genPowerClosed]
  have e1 : α - 1 + 1 = α := by ring
  have e3 : α + 1 - n - 2 * k - 2 = α - 1 - n - 2 * k := by ring
  have e4 : (n : ℝ) + 2 * k + (α - n - 2 * k) = α := by ring
  simp only [e1, e3, e4]
  have hΓ : Gamma a ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hrec := betaHalf_add_one_mul_of_ne (a := a) hα
    (by simp only [a]; intro h; apply hαn; linarith) hΓ
  have hc : -(α + 1 - n - 2 * k) = 2 * (a - (α + 2) / 2) := by simp only [a]; ring
  rw [smul_smul, smul_smul, hc, hrec]
  simp only [smul_sub, smul_smul]
  module

/-! ## Iterated derivatives -/

/-- The factor `(−β)(−(β − 1)) ⋯ (−(β − j + 1))` of `∂₀ʲ`. -/
def genPowerContFactor (j : ℕ) (β : ℝ) : ℝ := ∏ i ∈ Finset.range j, (-(β - i))

/-- **`∂₀ʲ Φ_β = (−β)(−(β − 1)) ⋯ (−(β − j + 1)) Φ_{β−j}`** on `{|x₀| < |x|}`, `n ≥ 2`, when no
`β − i`, `i < j`, is `0` or `n + 2k − 1`. -/
theorem eqOn_iterate_smoothCKTimeDerivative_genPowerClosed (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {β : ℝ} (j : ℕ)
    (hβ : ∀ i < j, β - i ≠ 0 ∧ β - i ≠ n + 2 * k - 1) :
    EqOn (smoothCKTimeDerivative^[j] (genPowerClosed β k P))
      (fun p => genPowerContFactor j β • genPowerClosed (β - j) k P p)
      (axialDomain n genPowDomain) := by
  have hΩ : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  induction j with
  | zero => intro p _; simp [genPowerContFactor]
  | succ j ih =>
    intro p hp
    have ih' := ih fun i hi => hβ i (by omega)
    rw [Function.iterate_succ_apply',
      smoothCKTimeDerivative_congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) ih'),
      smoothCKTimeDerivative_const_smul,
      eqOn_smoothCKTimeDerivative_genPowerClosed hn hP (hβ j (by omega)).1 (hβ j (by omega)).2 hp]
    simp only [genPowerContFactor, Finset.prod_range_succ, smul_smul]
    rw [show β - j - 1 = β - ((j + 1 : ℕ) : ℝ) by push_cast; ring]

/-! ## The continuation -/

/-- **The continuation of the Cauchy type integral in `α`** [DSS92, III.3.2, (3.5), p. 334]: with
`j = ⌈−α⌉`, `Λ_α = ∂₀ʲ Λ_{α+j}/((−(α + j)) ⋯ (−(α + 1)))`, the recursion formula iterated from the
exponent `α + j ∈ [0, 1)`, where the integral converges. For `α ∈ {−1, −2, …}` the factor vanishes
and the expression is `0`. -/
def genPowerIntegralCont (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (genPowerContFactor ⌈-α⌉₊ (α + ⌈-α⌉₊))⁻¹ •
    smoothCKTimeDerivative^[⌈-α⌉₊] (genPowerIntegral (α + ⌈-α⌉₊) k P) p

/-- The shifted exponent `α + ⌈−α⌉` lies in the range of convergence `(−1, n + 2k − 1)`. -/
theorem genPowerCont_shift_mem (hn : 2 ≤ n) {k : ℕ} {α : ℝ} (hαn : α < n + 2 * k - 1) :
    -1 < α + ⌈-α⌉₊ ∧ α + ⌈-α⌉₊ < n + 2 * k - 1 := by
  have h0 := Nat.le_ceil (-α)
  refine ⟨by linarith, ?_⟩
  by_cases h : -α ≤ 0
  · rw [Nat.ceil_eq_zero.2 h]; simpa using hαn
  · have h1 := Nat.ceil_lt_add_one (le_of_lt (not_le.1 h))
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith

/-- For `α ∉ {−1, −2, …}` and `i < j`, `α + j − i ≠ 0`. -/
theorem add_sub_ne_zero_of_ne {α : ℝ} (hα : ∀ m : ℕ, α ≠ -(m + 1)) {i j : ℕ} (hij : i < j) :
    α + j - i ≠ 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  intro h
  apply hα d
  push_cast at h
  linarith

/-- The exponents `α + ⌈−α⌉ − i`, `i < ⌈−α⌉`, met by the iterated recursion avoid `0` and
`n + 2k − 1`. -/
theorem genPowerCont_hyp (hn : 2 ≤ n) {k : ℕ} {α : ℝ} (hα : ∀ m : ℕ, α ≠ -(m + 1))
    (hαn : α < n + 2 * k - 1) :
    ∀ i < ⌈-α⌉₊, α + ⌈-α⌉₊ - i ≠ 0 ∧ α + ⌈-α⌉₊ - i ≠ n + 2 * k - 1 := by
  intro i hi
  refine ⟨add_sub_ne_zero_of_ne hα hi, ?_⟩
  have := (genPowerCont_shift_mem hn hαn).2
  have : (0 : ℝ) ≤ i := i.cast_nonneg
  intro h; linarith

/-- The factor of `∂₀ʲ` is nonzero when no `β − i`, `i < j`, vanishes. -/
theorem genPowerContFactor_ne_zero {j : ℕ} {β : ℝ} (h : ∀ i < j, β - i ≠ 0) :
    genPowerContFactor j β ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i hi => neg_ne_zero.2 (h i (Finset.mem_range.1 hi))

/-- **The continuation is monogenic off the half line** `{(x₀, 0) : x₀ ≤ 0}` [DSS92, III.3.2,
p. 334], `n ≥ 2`, `α < n + 2k − 1`. -/
theorem smoothCKMonogenicOnNhd_genPowerIntegralCont (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hαn : α < n + 2 * k - 1) :
    SmoothCKMonogenicOnNhd (genPowerIntegralCont α k P) (negHalfAxis n)ᶜ := by
  obtain ⟨h1, h2⟩ := genPowerCont_shift_mem hn hαn
  exact ((smoothCKMonogenicOnNhd_genPowerIntegral (by omega) hP h1
    h2).iterate_smoothCKTimeDerivative (by omega) isOpen_negHalfAxis_compl _).const_smul
    isOpen_negHalfAxis_compl _

/-- **The closed form (3.7) for the continuation** [DSS92, III.3.2, (3.7), p. 335]: on
`{|x₀| < |x|}`, `n ≥ 2`, `α < n + 2k − 1`, `α ∉ {−1, −2, …}`,
`Λ_α = σ(α + 1) CK(|x|^{α+1−n−2k} Pₖ) − σ(α) CK(x |x|^{α−n−2k} Pₖ)`. -/
theorem eqOn_genPowerIntegralCont_genPowerClosed (hn : 2 ≤ n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : ∀ m : ℕ, α ≠ -(m + 1))
    (hαn : α < n + 2 * k - 1) :
    EqOn (genPowerIntegralCont α k P) (genPowerClosed α k P) (axialDomain n genPowDomain) := by
  intro p hp
  have hΩ : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  obtain ⟨h1, h2⟩ := genPowerCont_shift_mem hn (k := k) hαn
  have hyp := genPowerCont_hyp hn hα hαn
  have hrep : EqOn (genPowerIntegral (α + ⌈-α⌉₊) k P) (genPowerClosed (α + ⌈-α⌉₊) k P)
      (axialDomain n genPowDomain) := eqOn_genPowerIntegral hn hP h1 h2
  have hne := genPowerContFactor_ne_zero fun i hi => (hyp i hi).1
  simp only [genPowerIntegralCont]
  rw [iterate_smoothCKTimeDerivative_congr_of_eqOn hΩ hrep _ hp,
    eqOn_iterate_smoothCKTimeDerivative_genPowerClosed hn hP _ hyp hp, smul_smul,
    inv_mul_cancel₀ hne, one_smul, add_sub_cancel_right]

/-! ## Uniqueness off the half line -/

/-- The complement of the half line `{(x₀, 0) : x₀ ≤ 0}` is connected for `n ≥ 2`. -/
theorem isPreconnected_negHalfAxis_compl (hn : 2 ≤ n) : IsPreconnected (negHalfAxis n)ᶜ := by
  set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
  have he : e ≠ 0 := fun h0 => by
    have := congrFun h0 ⟨0, by omega⟩
    simp [e] at this
  have hset : (negHalfAxis n)ᶜ = {p : ℝ × EuclideanPoint n | p.2 ≠ 0} ∪ Ioi 0 ×ˢ univ := by
    ext p
    simp only [negHalfAxis, mem_compl_iff, mem_ofPred_eq, not_and, not_le, mem_union, mem_prod,
      mem_Ioi, mem_univ, and_true]
    tauto
  rw [hset]
  exact (isPreconnected_compl_axis hn).union ((1 : ℝ), e) he (by simp)
    (isPreconnected_Ioi.prod isPreconnected_univ)

/-- **Uniqueness off the half line**, `n ≥ 2`: functions monogenic off `{(x₀, 0) : x₀ ≤ 0}` that
agree on `{|x₀| < |x|}` agree off the half line. -/
theorem eqOn_negHalfAxis_compl_of_eqOn_genPowDomain (hn : 2 ≤ n)
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F (negHalfAxis n)ᶜ)
    (hG : SmoothCKMonogenicOnNhd G (negHalfAxis n)ᶜ)
    (h : EqOn F G (axialDomain n genPowDomain)) : EqOn F G (negHalfAxis n)ᶜ := by
  have hC : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have hp₀ := genPowDomain_point_mem (n := n) (by omega)
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) isOpen_negHalfAxis_compl
    (isPreconnected_negHalfAxis_compl hn) hF hG
    (axialDomain_genPowDomain_subset_negHalfAxis_compl hp₀)
    (Filter.eventuallyEq_of_mem (hC.mem_nhds hp₀) h)

/-- **The continuation extends the integral** [DSS92, III.3.2, p. 334]: for
`−1 < α < n + 2k − 1`, `n ≥ 2`, the continuation is `∫₀^∞ tᵅ Eₖ(x₀ + t, x) dt` off the half line. -/
theorem eqOn_genPowerIntegralCont (hn : 2 ≤ n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : -1 < α)
    (hαn : α < n + 2 * k - 1) :
    EqOn (genPowerIntegralCont α k P) (genPowerIntegral α k P) (negHalfAxis n)ᶜ := by
  have hα' : ∀ m : ℕ, α ≠ -(m + 1) := fun m h => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  refine eqOn_negHalfAxis_compl_of_eqOn_genPowDomain hn
    (smoothCKMonogenicOnNhd_genPowerIntegralCont hn hP hαn)
    (smoothCKMonogenicOnNhd_genPowerIntegral (by omega) hP hα hαn) fun p hp => ?_
  rw [eqOn_genPowerIntegralCont_genPowerClosed hn hP hα' hαn hp,
    eqOn_genPowerIntegral hn hP hα hαn hp]
  rfl

/-- **The recursion formula for the continuation** [DSS92, III.3.2, p. 334, before (3.5)]: for
`α ∉ {−1, −2, …}`, `α + 1 < n + 2k − 1`, `n ≥ 2`, `∂₀ Λ_{α+1} = −(α + 1) Λ_α` off the half line
`{(x₀, 0) : x₀ ≤ 0}`. -/
theorem eqOn_smoothCKTimeDerivative_genPowerIntegralCont (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : ∀ m : ℕ, α ≠ -(m + 1)) (hαn : α + 1 < n + 2 * k - 1) :
    EqOn (smoothCKTimeDerivative (genPowerIntegralCont (α + 1) k P))
      (fun p => (-(α + 1)) • genPowerIntegralCont α k P p) (negHalfAxis n)ᶜ := by
  have hO := isOpen_negHalfAxis_compl (n := n)
  have hC : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have hα1 : ∀ m : ℕ, α + 1 ≠ -(m + 1) := fun m h => hα (m + 1) (by push_cast; linarith)
  refine eqOn_negHalfAxis_compl_of_eqOn_genPowDomain hn
    ((smoothCKMonogenicOnNhd_genPowerIntegralCont hn hP hαn).smoothCKTimeDerivative (by omega) hO)
    ((smoothCKMonogenicOnNhd_genPowerIntegralCont hn hP (by linarith)).const_smul hO _)
    fun p hp => ?_
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hC.mem_nhds hp)
      (eqOn_genPowerIntegralCont_genPowerClosed hn hP hα1 hαn)),
    eqOn_smoothCKTimeDerivative_genPowerClosed hn hP (fun h => hα 0 (by simp; linarith))
      (by intro h; linarith) hp]
  dsimp only
  rw [add_sub_cancel_right, eqOn_genPowerIntegralCont_genPowerClosed hn hP hα (by linarith) hp]

/-- **(3.5) in its `∂₀` form** [DSS92, III.3.2, (3.5), p. 334]: for `α ∉ {−1, −2, …}`,
`α + 1 < n + 2k − 1`, `n ≥ 2`, `Λ_α = −∂₀ Λ_{α+1}/(α + 1)` off the half line: the expression
that continues `Λ_α` to every such `α`. -/
theorem eqOn_genPowerIntegralCont_smoothCKTimeDerivative (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : ∀ m : ℕ, α ≠ -(m + 1)) (hαn : α + 1 < n + 2 * k - 1) :
    EqOn (genPowerIntegralCont α k P)
      (fun p => (-(α + 1))⁻¹ • smoothCKTimeDerivative (genPowerIntegralCont (α + 1) k P) p)
      (negHalfAxis n)ᶜ := by
  intro p hp
  have hne : -(α + 1) ≠ 0 := fun h => hα 0 (by simp; linarith)
  show _ = (-(α + 1))⁻¹ • smoothCKTimeDerivative (genPowerIntegralCont (α + 1) k P) p
  rw [eqOn_smoothCKTimeDerivative_genPowerIntegralCont hn hP hα hαn hp, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-! ## The residues -/

/-- Off `{−1, −2, …}` near `−(j + 1)`, and below `n + 2k − 1`. -/
theorem eventually_genPowerCont_good (hn : 2 ≤ n) (k j : ℕ) :
    ∀ᶠ α : ℝ in 𝓝[≠] (-((j : ℝ) + 1)), (∀ m : ℕ, α ≠ -(m + 1)) ∧ α < n + 2 * k - 1 := by
  have h1 : Ioo (-((j : ℝ) + 2)) (-(j : ℝ)) ∈ 𝓝 (-((j : ℝ) + 1)) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with α hα hne
  obtain ⟨ha, hb⟩ := hα
  refine ⟨fun m hm => ?_, ?_⟩
  · subst hm
    have h3 : (m : ℝ) < j + 1 := by linarith
    have h4 : (j : ℝ) < m + 1 := by linarith
    have h3' : m < j + 1 := by exact_mod_cast h3
    have h4' : j < m + 1 := by exact_mod_cast h4
    obtain rfl : m = j := by omega
    exact hne rfl
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith

/-- In coordinates, `c(α) Φ_α(p) → L₁ CK(|x|^{α₀+1−n−2k} Pₖ)(p) − L₂ CK(x |x|^{α₀−n−2k} Pₖ)(p)`
as `α → α₀`, `p ∈ {|x₀| < |x|}`, when `c(α) σ(α + 1) → L₁` and `c(α) σ(α) → L₂`: the generalized
powers are continuous in the exponent. -/
theorem tendsto_smul_genPowerClosed {k : ℕ} (P : CliffordPolynomial n)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialDomain n genPowDomain) {α₀ L₁ L₂ : ℝ} {c : ℝ → ℝ}
    (h₁ : Tendsto (fun α => c α * betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k)) (𝓝[≠] α₀) (𝓝 L₁))
    (h₂ : Tendsto (fun α => c α * betaHalf α (((n : ℝ) + 1) / 2 + k)) (𝓝[≠] α₀) (𝓝 L₂)) :
    Tendsto (fun α => 𝔈 (c α • genPowerClosed α k P p)) (𝓝[≠] α₀)
      (𝓝 (𝔈 (L₁ • innerGenPower (α₀ + 1 - n - 2 * k) k P p -
        L₂ • outerGenPower (α₀ - n - 2 * k) k P p))) := by
  have hI : Tendsto (fun α : ℝ => 𝔈 (innerGenPower (α + 1 - n - 2 * k) k P p)) (𝓝[≠] α₀)
      (𝓝 (𝔈 (innerGenPower (α₀ + 1 - n - 2 * k) k P p))) :=
    ((continuousAt_innerGenPower_exponent k P hp _).comp
      (f := fun α : ℝ => α + 1 - n - 2 * k) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have hO : Tendsto (fun α : ℝ => 𝔈 (outerGenPower (α - n - 2 * k) k P p)) (𝓝[≠] α₀)
      (𝓝 (𝔈 (outerGenPower (α₀ - n - 2 * k) k P p))) :=
    ((continuousAt_outerGenPower_exponent k P hp _).comp
      (f := fun α : ℝ => α - n - 2 * k) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have h := (h₁.smul hI).sub (h₂.smul hO)
  simp only [map_sub, map_smul]
  refine h.congr fun α => ?_
  simp only [genPowerClosed, smul_sub, map_sub, map_smul, smul_smul]

/-- `c(α) σ(α + s) → 0` as `α → α₀` when `c(α) → 0` and `σ` is continuous at `α₀ + s`. -/
theorem tendsto_mul_betaHalf_zero {a α₀ s : ℝ} {c : ℝ → ℝ} (hc : Tendsto c (𝓝 α₀) (𝓝 0))
    (h₁ : ∀ m : ℕ, (α₀ + s + 1) / 2 ≠ -m) (h₂ : ∀ m : ℕ, a - (α₀ + s + 1) / 2 ≠ -m) :
    Tendsto (fun α => c α * betaHalf (α + s) a) (𝓝[≠] α₀) (𝓝 0) := by
  have hb := (continuousAt_betaHalf h₁ h₂).comp (f := fun α : ℝ => α + s) (by fun_prop)
  simpa using (hc.mul hb.tendsto).mono_left nhdsWithin_le_nhds

/-- `α + c → 0` as `α → −c`. -/
theorem tendsto_add_nhds_zero (c : ℝ) : Tendsto (fun α : ℝ => α + c) (𝓝 (-c)) (𝓝 0) := by
  simpa using (tendsto_id (x := 𝓝 (-c))).add_const c

/-- **The residues at `−2l − 1` give the outer powers** [DSS92, III.3.2, p. 335]: for `n ≥ 2` and
`p ∈ {|x₀| < |x|}`, `(α + 2l + 1) Λ_α(p) → −ρₗ CK(x |x|^{−n−2k−2l−1} Pₖ)(p)` as `α → −2l − 1`,
`ρₗ = (−1)ˡ Γ(a + l)/(l! Γ(a))`, `a = (n + 1)/2 + k`. -/
theorem tendsto_mul_genPowerIntegralCont_odd (hn : 2 ≤ n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (l : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n genPowDomain) :
    Tendsto (fun α : ℝ => 𝔈 ((α + (2 * l + 1)) • genPowerIntegralCont α k P p))
      (𝓝[≠] (-(2 * l + 1 : ℝ)))
      (𝓝 (𝔈 (-betaHalfResidue l (((n : ℝ) + 1) / 2 + k) •
        outerGenPower (-(n + 2 * k + 2 * l + 1 : ℝ)) k P p))) := by
  set a : ℝ := ((n : ℝ) + 1) / 2 + k with ha_def
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have ha : 0 < a := by positivity
  have h₁ : Tendsto (fun α : ℝ => (α + (2 * l + 1)) * betaHalf (α + 1) a)
      (𝓝[≠] (-(2 * l + 1 : ℝ))) (𝓝 0) :=
    tendsto_mul_betaHalf_zero (tendsto_add_nhds_zero _)
      (fun m => by
        rw [show (-(2 * l + 1 : ℝ) + 1 + 1) / 2 = ((-l : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
        exact ne_neg_natCast_of_add_half _ m)
      (ne_neg_natCast_of_pos (by rw [ha_def]; linarith))
  have h := tendsto_smul_genPowerClosed (c := fun α : ℝ => α + (2 * l + 1)) P hp h₁
    (tendsto_mul_betaHalf_neg l ha)
  rw [show -(2 * l + 1 : ℝ) - n - 2 * k = -(n + 2 * k + 2 * l + 1 : ℝ) by ring, zero_smul,
    zero_sub] at h
  rw [neg_smul]
  have hev := eventually_genPowerCont_good hn k (2 * l)
  rw [show ((2 * l : ℕ) : ℝ) + 1 = 2 * l + 1 by push_cast; ring] at hev
  refine h.congr' ?_
  filter_upwards [hev] with α hα
  rw [eqOn_genPowerIntegralCont_genPowerClosed hn hP hα.1 hα.2 hp]

/-- **The residues at `−2l − 2` give the inner powers** [DSS92, III.3.2, p. 335]: for `n ≥ 2` and
`p ∈ {|x₀| < |x|}`, `(α + 2l + 2) Λ_α(p) → ρₗ CK(|x|^{−n−2k−2l−1} Pₖ)(p)` as `α → −2l − 2`. -/
theorem tendsto_mul_genPowerIntegralCont_even (hn : 2 ≤ n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (l : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n genPowDomain) :
    Tendsto (fun α : ℝ => 𝔈 ((α + (2 * l + 2)) • genPowerIntegralCont α k P p))
      (𝓝[≠] (-(2 * l + 2 : ℝ)))
      (𝓝 (𝔈 (betaHalfResidue l (((n : ℝ) + 1) / 2 + k) •
        innerGenPower (-(n + 2 * k + 2 * l + 1 : ℝ)) k P p))) := by
  set a : ℝ := ((n : ℝ) + 1) / 2 + k with ha_def
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have ha : 0 < a := by positivity
  have hmap : Tendsto (fun α : ℝ => α + 1) (𝓝[≠] (-(2 * l + 2 : ℝ))) (𝓝[≠] (-(2 * l + 1 : ℝ))) := by
    have h := tendsto_affine_nhdsNE one_ne_zero 1 (-(2 * l + 2 : ℝ))
    simp only [one_mul] at h
    rwa [show -(2 * l + 2 : ℝ) + 1 = -(2 * l + 1) by ring] at h
  have h₁ : Tendsto (fun α : ℝ => (α + (2 * l + 2)) * betaHalf (α + 1) a)
      (𝓝[≠] (-(2 * l + 2 : ℝ))) (𝓝 (betaHalfResidue l a)) := by
    refine ((tendsto_mul_betaHalf_neg l ha).comp hmap).congr fun α => ?_
    simp only [Function.comp_apply]
    rw [show α + 1 + (2 * l + 1) = α + (2 * l + 2) by ring]
  have h₂ : Tendsto (fun α : ℝ => (α + (2 * l + 2)) * betaHalf α a)
      (𝓝[≠] (-(2 * l + 2 : ℝ))) (𝓝 0) := by
    have h := tendsto_mul_betaHalf_zero (a := a) (s := 0) (tendsto_add_nhds_zero (2 * l + 2 : ℝ))
      (fun m => by
        rw [show (-(2 * l + 2 : ℝ) + 0 + 1) / 2 = ((-l - 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
        exact ne_neg_natCast_of_add_half _ m)
      (ne_neg_natCast_of_pos (by rw [ha_def]; linarith))
    simpa only [add_zero, id] using h
  have h := tendsto_smul_genPowerClosed (c := fun α : ℝ => α + (2 * l + 2)) P hp h₁ h₂
  rw [show -(2 * l + 2 : ℝ) + 1 - n - 2 * k = -(n + 2 * k + 2 * l + 1 : ℝ) by ring, zero_smul,
    sub_zero] at h
  have hev := eventually_genPowerCont_good hn k (2 * l + 1)
  rw [show ((2 * l + 1 : ℕ) : ℝ) + 1 = 2 * l + 2 by push_cast; ring] at hev
  refine h.congr' ?_
  filter_upwards [hev] with α hα
  rw [eqOn_genPowerIntegralCont_genPowerClosed hn hP hα.1 hα.2 hp]

/-- **The residues of the closed form at `n + 2k + 2l − 1`** [DSS92, III.3.2, p. 335]: for
`n ≥ 2` and `p ∈ {|x₀| < |x|}`, `(α − (n + 2k + 2l − 1)) Φ_α(p) → −ρₗ CK(|x|^{2l} Pₖ)(p)`; the
source prints `+σₗ p_{2l+k,k,m}`, its `σₗ` claimed equal to the residue of `σ` at `2(k + l) + m`,
which is `−ρₗ`. -/
theorem tendsto_mul_genPowerClosed_upper_odd (hn : 2 ≤ n) {k : ℕ} (P : CliffordPolynomial n)
    (l : ℕ) {p : ℝ × EuclideanPoint n} (hp : p ∈ axialDomain n genPowDomain) :
    Tendsto (fun α : ℝ => 𝔈 ((α - (n + 2 * k + 2 * l - 1)) • genPowerClosed α k P p))
      (𝓝[≠] (n + 2 * k + 2 * l - 1 : ℝ))
      (𝓝 (𝔈 (-betaHalfResidue l (((n : ℝ) + 1) / 2 + k) •
        innerGenPower (2 * l : ℝ) k P p))) := by
  set a : ℝ := ((n : ℝ) + 1) / 2 + k with ha_def
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have ha : 0 < a := by positivity
  have hmap : Tendsto (fun α : ℝ => α + 1) (𝓝[≠] (n + 2 * k + 2 * l - 1 : ℝ))
      (𝓝[≠] (2 * a - 1 + 2 * l)) := by
    have h := tendsto_affine_nhdsNE one_ne_zero 1 (n + 2 * k + 2 * l - 1 : ℝ)
    simp only [one_mul] at h
    rwa [show (n + 2 * k + 2 * l - 1 : ℝ) + 1 = 2 * a - 1 + 2 * l by rw [ha_def]; ring] at h
  have h₁ : Tendsto (fun α : ℝ => (α - (n + 2 * k + 2 * l - 1)) * betaHalf (α + 1) a)
      (𝓝[≠] (n + 2 * k + 2 * l - 1 : ℝ)) (𝓝 (-betaHalfResidue l a)) := by
    refine ((tendsto_mul_betaHalf_upper l ha).comp hmap).congr fun α => ?_
    simp only [Function.comp_apply]
    rw [show α + 1 - (2 * a - 1 + 2 * l) = α - (n + 2 * k + 2 * l - 1) by rw [ha_def]; ring]
  have h₂ : Tendsto (fun α : ℝ => (α - (n + 2 * k + 2 * l - 1)) * betaHalf α a)
      (𝓝[≠] (n + 2 * k + 2 * l - 1 : ℝ)) (𝓝 0) := by
    have h := tendsto_mul_betaHalf_zero (a := a) (s := 0)
      (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 (n + 2 * k + 2 * l - 1 : ℝ))))
      (ne_neg_natCast_of_pos (by linarith))
      (fun m => by
        rw [show a - ((n + 2 * k + 2 * l - 1 : ℝ) + 0 + 1) / 2 = ((-l : ℤ) : ℝ) + 1 / 2 by
          rw [ha_def]; push_cast; ring]
        exact ne_neg_natCast_of_add_half _ m)
    simpa only [add_zero, id] using h
  have h := tendsto_smul_genPowerClosed (c := fun α : ℝ => α - (n + 2 * k + 2 * l - 1)) P hp h₁ h₂
  rwa [show (n + 2 * k + 2 * l - 1 : ℝ) + 1 - n - 2 * k = 2 * l by ring, zero_smul,
    sub_zero] at h

/-- **The residues of the closed form at `n + 2k + 2l`** [DSS92, III.3.2, p. 335]: for `n ≥ 2`
and `p ∈ {|x₀| < |x|}`, `(α − (n + 2k + 2l)) Φ_α(p) → ρₗ CK(x |x|^{2l} Pₖ)(p)`; the source prints
`∓σₗ q_{2l+k+1,k,m}`, `−σₗ` for the `+` integral. -/
theorem tendsto_mul_genPowerClosed_upper_even (hn : 2 ≤ n) {k : ℕ} (P : CliffordPolynomial n)
    (l : ℕ) {p : ℝ × EuclideanPoint n} (hp : p ∈ axialDomain n genPowDomain) :
    Tendsto (fun α : ℝ => 𝔈 ((α - (n + 2 * k + 2 * l)) • genPowerClosed α k P p))
      (𝓝[≠] (n + 2 * k + 2 * l : ℝ))
      (𝓝 (𝔈 (betaHalfResidue l (((n : ℝ) + 1) / 2 + k) •
        outerGenPower (2 * l : ℝ) k P p))) := by
  set a : ℝ := ((n : ℝ) + 1) / 2 + k with ha_def
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have ha : 0 < a := by positivity
  have h₁ : Tendsto (fun α : ℝ => (α - (n + 2 * k + 2 * l)) * betaHalf (α + 1) a)
      (𝓝[≠] (n + 2 * k + 2 * l : ℝ)) (𝓝 0) :=
    tendsto_mul_betaHalf_zero (a := a) (s := 1)
      (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 (n + 2 * k + 2 * l : ℝ))))
      (ne_neg_natCast_of_pos (by linarith))
      (fun m => by
        rw [show a - ((n + 2 * k + 2 * l : ℝ) + 1 + 1) / 2 = ((-l - 1 : ℤ) : ℝ) + 1 / 2 by
          rw [ha_def]; push_cast; ring]
        exact ne_neg_natCast_of_add_half _ m)
  have h₂ : Tendsto (fun α : ℝ => (α - (n + 2 * k + 2 * l)) * betaHalf α a)
      (𝓝[≠] (n + 2 * k + 2 * l : ℝ)) (𝓝 (-betaHalfResidue l a)) := by
    have h := tendsto_mul_betaHalf_upper l ha
    rwa [show 2 * a - 1 + 2 * l = (n + 2 * k + 2 * l : ℝ) by rw [ha_def]; ring] at h
  have h := tendsto_smul_genPowerClosed (c := fun α : ℝ => α - (n + 2 * k + 2 * l)) P hp h₁ h₂
  rwa [show (n + 2 * k + 2 * l : ℝ) - n - 2 * k = 2 * l by ring, zero_smul, zero_sub, neg_smul,
    neg_neg] at h

end CliffordAnalysis

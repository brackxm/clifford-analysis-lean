/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.IntegralInversion

/-!
# The generalized powers as Cauchy type integrals, off the axis

[DSS92, III.3.2, (3.4)–(3.7), pp. 334–335]. On `{|x₀| < |x|}` the Cauchy type integrals
`Λ^±_β(x) = ∫₀^∞ t^β Eₖ(x₀ ± t, x) dt` are
`±σ(β + 1) CK(|x|^{β+1−n−2k} Pₖ) − σ(β) CK(x |x|^{β−n−2k} Pₖ)` (`GeneralizedPower/Integral.lean`,
`GeneralizedPower/IntegralInversion.lean`), so their difference and sum isolate the two generalized
powers:

`CK(|x|^{β+1−n−2k} Pₖ) = (Λ⁺_β − Λ⁻_β)/(2σ(β + 1))`,
`CK(x |x|^{β−n−2k} Pₖ) = −(Λ⁺_β + Λ⁻_β)/(2σ(β))`,

`−1 < β < n + 2k − 1`, `n ≥ 2`. The right sides are monogenic wherever both half-line integrals are,
that is off the axis `{x = 0}`: the generalized powers `CK(|x|^γ Pₖ)`, `−n − 2k < γ < 0`, and `CK(x
|x|^γ Pₖ)`, `−n − 2k − 1 < γ < −1`, defined by their axial series on the cone, continue
monogenically to `ℝ^{n+1} ∖ {x = 0}` (`exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower`,
`exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower`). Downwards by
`∂₀² CK(|x|^α Pₖ) = −α (n + 2k + α − 2) CK(|x|^{α−2} Pₖ)`, the inner powers continue for every
`γ < 0` outside `{−n − 2k − 2i}`
(`exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_neg`), and by
`∂₀ CK(|x|^{β+2} Pₖ) = −(β + 2) CK(x |x|^β Pₖ)` the outer ones for every `β < −1` outside
`{−n − 2k − 2 − 2i}` (`exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_lt`). The
inversion `J`, which exchanges them, `J[CK(|x|^α Pₖ)] = −CK(x |x|^{−n−1−α−2k} Pₖ)`
(`GeneralizedPower/Kelvin.lean`), and keeps `{x ≠ 0}`, carries these to the positive exponents:
every inner power off `{−n − 2k − 2i} ∪ {2i + 1}` and every outer power off
`{−n − 2k − 2 − 2i} ∪ {2i − 1}` continues
(`exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_ne`,
`exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_ne`), and the continuations are unique,
`{x ≠ 0}` being connected (`eqOn_compl_axis_of_eqOn_generalizedPowerDomain`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- Off the axis both half-line integrals are monogenic. -/
theorem compl_axis_subset_negHalfAxis_compl {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) :
    p ∈ (negHalfAxis n)ᶜ ∧ -p ∈ (negHalfAxis n)ᶜ :=
  ⟨fun h => hp h.1, fun h => hp (by simpa using h.1)⟩

/-- The Beta constants are positive inside the range: `σ(β) > 0` for `−1 < β < n + 2k`. -/
theorem betaHalf_pos_of_mem {k : ℕ} {β : ℝ} (hβ : -1 < β) (hβn : β < n + 2 * k) :
    0 < betaHalf β (((n : ℝ) + 1) / 2 + k) := by
  unfold betaHalf
  have h1 := Real.Gamma_pos_of_pos (show 0 < (β + 1) / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) + 1) / 2 + k - (β + 1) / 2 by linarith)
  have h3 := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) + 1) / 2 + k by positivity)
  positivity

/-- **The inner generalized powers as Cauchy type integrals** [DSS92, III.3.2, (3.7), p. 335],
`n ≥ 2`, `−1 < β < n + 2k − 1`: on `{|x₀| < |x|}`,
`CK(|x|^{β+1−n−2k} Pₖ) = (Λ⁺_β − Λ⁻_β)/(2σ(β + 1))`. -/
theorem eqOn_innerGeneralizedPower_generalizedPowerIntegral_sub (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {β : ℝ} (hβ : -1 < β)
    (hβn : β < n + 2 * k - 1) :
    EqOn (innerGeneralizedPower (β + 1 - n - 2 * k) k P)
      (fun p => (2 * betaHalf (β + 1) (((n : ℝ) + 1) / 2 + k))⁻¹ •
        (generalizedPowerIntegral β k P p - generalizedPowerIntegralNeg β k P p))
      (axialDomain n generalizedPowerDomain) := by
  intro p hp
  have hσ := betaHalf_pos_of_mem (n := n) (k := k) (show -1 < β + 1 by linarith)
    (show β + 1 < n + 2 * k by linarith)
  dsimp only
  rw [eqOn_generalizedPowerIntegral hn hP hβ hβn hp,
      eqOn_generalizedPowerIntegralNeg hn hP hβ hβn hp]
  dsimp only
  set I := innerGeneralizedPower (β + 1 - n - 2 * k) k P p
  set O := outerGeneralizedPower (β - n - 2 * k) k P p
  set σ₁ := betaHalf (β + 1) (((n : ℝ) + 1) / 2 + k)
  set σ₀ := betaHalf β (((n : ℝ) + 1) / 2 + k)
  rw [show (σ₁ • I - σ₀ • O) - (-(σ₁ • I) - σ₀ • O) = (2 * σ₁) • I by module, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- **The outer generalized powers as Cauchy type integrals** [DSS92, III.3.2, (3.7), p. 335],
`n ≥ 2`, `−1 < β < n + 2k − 1`: on `{|x₀| < |x|}`,
`CK(x |x|^{β−n−2k} Pₖ) = −(Λ⁺_β + Λ⁻_β)/(2σ(β))`. -/
theorem eqOn_outerGeneralizedPower_generalizedPowerIntegral_add (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {β : ℝ} (hβ : -1 < β)
    (hβn : β < n + 2 * k - 1) :
    EqOn (outerGeneralizedPower (β - n - 2 * k) k P)
      (fun p => (-(2 * betaHalf β (((n : ℝ) + 1) / 2 + k))⁻¹) •
        (generalizedPowerIntegral β k P p + generalizedPowerIntegralNeg β k P p))
      (axialDomain n generalizedPowerDomain) := by
  intro p hp
  have hσ := betaHalf_pos_of_mem (n := n) (k := k) hβ (show β < n + 2 * k by linarith)
  dsimp only
  rw [eqOn_generalizedPowerIntegral hn hP hβ hβn hp,
      eqOn_generalizedPowerIntegralNeg hn hP hβ hβn hp]
  dsimp only
  set I := innerGeneralizedPower (β + 1 - n - 2 * k) k P p
  set O := outerGeneralizedPower (β - n - 2 * k) k P p
  set σ₁ := betaHalf (β + 1) (((n : ℝ) + 1) / 2 + k)
  set σ₀ := betaHalf β (((n : ℝ) + 1) / 2 + k)
  rw [show (σ₁ • I - σ₀ • O) + (-(σ₁ • I) - σ₀ • O) = (-(2 * σ₀)) • O by module, smul_smul,
    neg_mul_neg, inv_mul_cancel₀ (by positivity), one_smul]

/-- The half-line integrals and their sums are monogenic off the axis. -/
theorem smoothCKMonogenicOnNhd_generalizedPowerIntegral_smul_add (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {β : ℝ}
    (hβ : -1 < β) (hβn : β < n + 2 * k - 1) (c d : ℝ) :
    SmoothCKMonogenicOnNhd (fun p => c • generalizedPowerIntegral β k P p + d •
        generalizedPowerIntegralNeg β k P p)
      {p : ℝ × EuclideanPoint n | p.2 ≠ 0} := by
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have h1 := (smoothCKMonogenicOnNhd_generalizedPowerIntegral (by omega) hP hβ hβn).mono
    fun p (hp : p ∈ {p : ℝ × EuclideanPoint n | p.2 ≠ 0}) =>
      (compl_axis_subset_negHalfAxis_compl hp).1
  have h2 := (smoothCKMonogenicOnNhd_generalizedPowerIntegralNeg (by omega) hP hβ hβn).mono
    fun p (hp : p ∈ {p : ℝ × EuclideanPoint n | p.2 ≠ 0}) =>
      (compl_axis_subset_negHalfAxis_compl hp).2
  exact (h1.const_smul hO c).add hO (h2.const_smul hO d)

/-- **The inner generalized powers continue off the axis** [DSS92, III.3.2, pp. 334–335], `n ≥ 2`,
`−n − 2k < γ < 0`: `CK(|x|^γ Pₖ)`, given on `{|x₀| < |x|}`, is the restriction of a function
monogenic on `{x ≠ 0}`, `(Λ⁺_β − Λ⁻_β)/(2σ(β + 1))` with `β = γ + n + 2k − 1`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {γ : ℝ}
    (hγ : -(n : ℝ) - 2 * k < γ) (hγ0 : γ < 0) :
    ∃ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0} ∧
        EqOn G (innerGeneralizedPower γ k P) (axialDomain n generalizedPowerDomain) := by
  set β := γ + n + 2 * k - 1
  have hβ : -1 < β := by simp only [β]; linarith
  have hβn : β < n + 2 * k - 1 := by simp only [β]; linarith
  set c := (2 * betaHalf (β + 1) (((n : ℝ) + 1) / 2 + k))⁻¹
  refine ⟨fun p => c • generalizedPowerIntegral β k P p + (-c) •
      generalizedPowerIntegralNeg β k P p,
    smoothCKMonogenicOnNhd_generalizedPowerIntegral_smul_add hn hP hβ hβn c (-c), fun p hp => ?_⟩
  have h := eqOn_innerGeneralizedPower_generalizedPowerIntegral_sub hn hP hβ hβn hp
  rw [show β + 1 - n - 2 * k = γ by simp only [β]; ring] at h
  rw [h]
  dsimp only
  rw [neg_smul, ← sub_eq_add_neg, smul_sub]

/-- **The outer generalized powers continue off the axis** [DSS92, III.3.2, pp. 334–335], `n ≥ 2`,
`−n − 2k − 1 < γ < −1`: `CK(x |x|^γ Pₖ)`, given on `{|x₀| < |x|}`, is the restriction of a function
monogenic on `{x ≠ 0}`, `−(Λ⁺_β + Λ⁻_β)/(2σ(β))` with `β = γ + n + 2k`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {γ : ℝ}
    (hγ : -(n : ℝ) - 2 * k - 1 < γ) (hγ0 : γ < -1) :
    ∃ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0} ∧
        EqOn G (outerGeneralizedPower γ k P) (axialDomain n generalizedPowerDomain) := by
  set β := γ + n + 2 * k
  have hβ : -1 < β := by simp only [β]; linarith
  have hβn : β < n + 2 * k - 1 := by simp only [β]; linarith
  set c := -(2 * betaHalf β (((n : ℝ) + 1) / 2 + k))⁻¹
  refine ⟨fun p => c • generalizedPowerIntegral β k P p + c • generalizedPowerIntegralNeg β k P p,
    smoothCKMonogenicOnNhd_generalizedPowerIntegral_smul_add hn hP hβ hβn c c, fun p hp => ?_⟩
  have h := eqOn_outerGeneralizedPower_generalizedPowerIntegral_add hn hP hβ hβn hp
  rw [show β - n - 2 * k = γ by simp only [β]; ring] at h
  rw [h]
  dsimp only
  rw [smul_add]

/-! ## Every negative exponent, by `∂₀²` -/

/-- **One step down**: if `CK(|x|^α Pₖ)` continues off the axis, so does `CK(|x|^{α−2} Pₖ)`,
`∂₀² CK(|x|^α Pₖ) = −α (n + 2k + α − 2) CK(|x|^{α−2} Pₖ)`, for `α ≠ 0`, `n + 2k + α − 2 ≠ 0`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_sub_two (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα0 : α ≠ 0) (hαN : (n : ℝ) + 2 * k + (α - 2) ≠ 0)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0})
    (hGeq : EqOn G (innerGeneralizedPower α k P) (axialDomain n generalizedPowerDomain)) :
    ∃ G' : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd G' {p | p.2 ≠ 0} ∧
        EqOn G' (innerGeneralizedPower (α - 2) k P) (axialDomain n generalizedPowerDomain) := by
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have hC : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  set c : ℝ := (-α * ((n : ℝ) + 2 * k + (α - 2)))⁻¹
  have hG2 := ((hG.smoothCKTimeDerivative (by omega) hO).smoothCKTimeDerivative (by omega) hO)
  refine ⟨fun p => c • smoothCKTimeDerivative (smoothCKTimeDerivative G) p,
    hG2.const_smul hO c, fun p hp => ?_⟩
  have hev1 : smoothCKTimeDerivative G =ᶠ[𝓝 p] fun q => (-α) •
      outerGeneralizedPower (α - 2) k P q := by
    filter_upwards [hC.mem_nhds hp] with q hq
    rw [smoothCKTimeDerivative_congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hC.mem_nhds hq) hGeq)]
    exact eqOn_smoothCKTimeDerivative_innerGeneralizedPower hn α hP hq
  dsimp only
  have hc : c * -α * ((n : ℝ) + 2 * k + (α - 2)) = 1 := by
    rw [mul_assoc]; exact inv_mul_cancel₀ (mul_ne_zero (neg_ne_zero.2 hα0) hαN)
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq hev1, smoothCKTimeDerivative_const_smul,
    eqOn_smoothCKTimeDerivative_outerGeneralizedPower hn (α - 2) hP hp, smul_smul, smul_smul, hc,
    one_smul]

/-- **The inner generalized powers continue off the axis for every negative exponent** [DSS92,
III.2.3, (2.9), p. 320], `n ≥ 2`: for `γ < 0` outside `{−n − 2k − 2i : i ∈ ℕ}`, `CK(|x|^γ Pₖ)`,
given on `{|x₀| < |x|}`, is the restriction of a function monogenic on `{x ≠ 0}` — from
`−n − 2k < γ < 0` by the Cauchy type integrals, and downwards by `∂₀²`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_neg (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {γ : ℝ}
    (hγ : γ < 0) (hγN : ∀ i : ℕ, γ ≠ -(n : ℝ) - 2 * k - 2 * i) :
    ∃ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0} ∧
        EqOn G (innerGeneralizedPower γ k P) (axialDomain n generalizedPowerDomain) := by
  have hN : (2 : ℝ) ≤ n + 2 * k := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  suffices H : ∀ j : ℕ, ∀ γ : ℝ, γ < 0 → -(n : ℝ) - 2 * k - 2 * j < γ →
      (∀ i : ℕ, γ ≠ -(n : ℝ) - 2 * k - 2 * i) →
      ∃ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0} ∧
          EqOn G (innerGeneralizedPower γ k P) (axialDomain n generalizedPowerDomain) by
    obtain ⟨j, hj⟩ := exists_nat_gt ((-γ - n - 2 * k) / 2)
    exact H j γ hγ (by linarith) hγN
  intro j
  induction j with
  | zero =>
    intro γ hγ hγj _
    exact exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower hn hP (by simpa using hγj) hγ
  | succ j ih =>
    intro γ hγ hγj hγN
    rcases lt_or_ge (-(n : ℝ) - 2 * k - 2 * j) γ with h | h
    · exact ih γ hγ h hγN
    have hlt : γ < -(n : ℝ) - 2 * k - 2 * j := lt_of_le_of_ne h (hγN j)
    have hγ2 : γ + 2 < 0 := by linarith
    obtain ⟨G, hGm, hGeq⟩ := ih (γ + 2) hγ2 (by push_cast at hγj; linarith)
      (fun i hi => hγN (i + 1) (by push_cast; linarith))
    have hγ2' : γ + 2 - 2 = γ := by ring
    obtain ⟨G', hG'm, hG'eq⟩ :=
        exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_sub_two hn hP
      (α := γ + 2) hγ2.ne (by
        have := hγN 0
        push_cast at this
        intro h0; apply this; linarith) hGm hGeq
    rw [hγ2'] at hG'eq
    exact ⟨G', hG'm, hG'eq⟩

/-- **The outer generalized powers continue off the axis for every exponent below `−1`** [DSS92,
III.2.3, (2.10), p. 322], `n ≥ 2`: for `β < −1` outside `{−n − 2k − 2 − 2i : i ∈ ℕ}`,
`CK(x |x|^β Pₖ)` continues monogenically to `{x ≠ 0}` — by the Cauchy type integrals for
`−n − 2k − 1 < β`, and below as `−∂₀ CK(|x|^{β+2} Pₖ)/(β + 2)`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_lt (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {β : ℝ}
    (hβ : β < -1) (hβN : ∀ i : ℕ, β ≠ -(n : ℝ) - 2 * k - 2 - 2 * i) :
    ∃ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0} ∧
        EqOn G (outerGeneralizedPower β k P) (axialDomain n generalizedPowerDomain) := by
  have hN : (2 : ℝ) ≤ n + 2 * k := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  rcases lt_or_ge (-(n : ℝ) - 2 * k - 1) β with h | h
  · exact exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower hn hP h hβ
  have hγ : β + 2 < 0 := by linarith
  obtain ⟨G, hGm, hGeq⟩ := exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_neg hn hP hγ
    (fun i hi => hβN i (by linarith))
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have hC : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  refine ⟨fun p => (-(β + 2))⁻¹ • smoothCKTimeDerivative G p,
    (hGm.smoothCKTimeDerivative (by omega) hO).const_smul hO _, fun p hp => ?_⟩
  dsimp only
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hC.mem_nhds hp) hGeq),
    eqOn_smoothCKTimeDerivative_innerGeneralizedPower hn _ hP hp, smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.2 hγ.ne), one_smul, show β + 2 - 2 = β by ring]

/-! ## Positive exponents, by the inversion -/

/-- The inversion `J f(x) = x̄/|x|^{n+1} f(−x̄/|x|²)` keeps monogenicity off the axis. -/
theorem smoothCKMonogenicOnNhd_ckReflectedInversion_compl_axis
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F {p | p.2 ≠ 0}) :
    SmoothCKMonogenicOnNhd (ckInversion fun q => F (-q)) {p | p.2 ≠ 0} := by
  intro p (hp : p.2 ≠ 0)
  have hp0 : p ≠ 0 := fun h => hp (by rw [h]; rfl)
  refine SmoothCKMonogenicAt.ckInversion hp0 (SmoothCKMonogenicAt.comp_neg (hF _ ?_))
  show (-ckInversionMap p).2 ≠ 0
  have hρ : 0 < ckNormSq p := ckNormSq_pos hp0
  simp only [ckInversionMap, ckConjMap, Prod.snd_neg, Prod.smul_snd,
    ContinuousLinearMap.prod_apply, neg_apply,
    ContinuousLinearMap.coe_snd', smul_neg, neg_neg]
  exact smul_ne_zero (inv_ne_zero hρ.ne') hp

/-- The inversion of a continuation is the inversion of the function on the cone. -/
theorem eqOn_ckReflectedInversion_of_eqOn {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (h : EqOn F G (axialDomain n generalizedPowerDomain)) :
    EqOn (ckInversion fun q => F (-q)) (ckInversion fun q => G (-q))
      (axialDomain n generalizedPowerDomain) := fun p hp => by
  simp only [ckInversion]
  rw [h (neg_ckInversionMap_mem_generalizedPowerDomain hp)]

/-- **The outer generalized powers continue off the axis for every exponent above `−n − 2k − 1`**
[DSS92, III.2.3, (2.10)–(2.11), pp. 322–323], `n ≥ 2`: for `β > −n − 2k − 1` outside
`{2i − 1 : i ∈ ℕ}`, `CK(x |x|^β Pₖ) = −J[CK(|x|^{−n−1−β−2k} Pₖ)]` continues monogenically to
`{x ≠ 0}`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_gt (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {β : ℝ}
    (hβ : -(n : ℝ) - 2 * k - 1 < β) (hβN : ∀ i : ℕ, β ≠ 2 * i - 1) :
    ∃ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0} ∧
        EqOn G (outerGeneralizedPower β k P) (axialDomain n generalizedPowerDomain) := by
  set γ := -((n : ℝ) + 1) - β - 2 * k
  obtain ⟨G, hGm, hGeq⟩ := exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_neg hn hP
    (γ := γ) (by simp only [γ]; linarith) (fun i hi => hβN i (by simp only [γ] at hi; linarith))
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  refine ⟨fun p => (-1 : ℝ) • ckInversion (fun q => G (-q)) p,
    (smoothCKMonogenicOnNhd_ckReflectedInversion_compl_axis hGm).const_smul hO (-1),
    fun p hp => ?_⟩
  dsimp only
  rw [eqOn_ckReflectedInversion_of_eqOn hGeq hp, eqOn_ckReflectedInversion_innerGeneralizedPower hn
      γ hP hp,
    show -((n : ℝ) + 1) - γ - 2 * k = β by simp only [γ]; ring, smul_neg, neg_one_smul, neg_neg]

/-- **The inner generalized powers continue off the axis for every exponent above `−n − 2k`**
[DSS92, III.2.3, (2.9), (2.11), pp. 320–323], `n ≥ 2`: for `γ > −n − 2k` outside
`{2i + 1 : i ∈ ℕ}`, `CK(|x|^γ Pₖ) = J[CK(x |x|^{−n−1−γ−2k} Pₖ)]` continues monogenically to
`{x ≠ 0}`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_gt (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {γ : ℝ}
    (hγ : -(n : ℝ) - 2 * k < γ) (hγN : ∀ i : ℕ, γ ≠ 2 * i + 1) :
    ∃ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0} ∧
        EqOn G (innerGeneralizedPower γ k P) (axialDomain n generalizedPowerDomain) := by
  set β := -((n : ℝ) + 1) - γ - 2 * k
  obtain ⟨G, hGm, hGeq⟩ := exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_lt hn hP
    (β := β) (by simp only [β]; linarith) (fun i hi => hγN i (by simp only [β] at hi; linarith))
  refine ⟨ckInversion (fun q => G (-q)),
    smoothCKMonogenicOnNhd_ckReflectedInversion_compl_axis hGm, fun p hp => ?_⟩
  rw [eqOn_ckReflectedInversion_of_eqOn hGeq hp, eqOn_ckReflectedInversion_outerGeneralizedPower hn
      β hP hp,
    show -((n : ℝ) + 1) - β - 2 * k = γ by simp only [β]; ring]

/-- **The inner generalized powers off the axis** [DSS92, III.2.3, (2.9), p. 320], `n ≥ 2`: for
every real `γ` outside `{−n − 2k − 2i} ∪ {2i + 1}`, `i ∈ ℕ`, `CK(|x|^γ Pₖ)` continues monogenically
from `{|x₀| < |x|}` to `{x ≠ 0}`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_ne (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {γ : ℝ}
    (h₁ : ∀ i : ℕ, γ ≠ -(n : ℝ) - 2 * k - 2 * i) (h₂ : ∀ i : ℕ, γ ≠ 2 * i + 1) :
    ∃ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0} ∧
        EqOn G (innerGeneralizedPower γ k P) (axialDomain n generalizedPowerDomain) := by
  rcases lt_or_ge γ 0 with h | h
  · exact exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_neg hn hP h h₁
  · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_gt hn hP (by linarith) h₂

/-- **The outer generalized powers off the axis** [DSS92, III.2.3, (2.10), p. 322], `n ≥ 2`: for
every real `β` outside `{−n − 2k − 2 − 2i} ∪ {2i − 1}`, `i ∈ ℕ`, `CK(x |x|^β Pₖ)` continues
monogenically from `{|x₀| < |x|}` to `{x ≠ 0}`. -/
theorem exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_ne (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {β : ℝ}
    (h₁ : ∀ i : ℕ, β ≠ -(n : ℝ) - 2 * k - 2 - 2 * i) (h₂ : ∀ i : ℕ, β ≠ 2 * i - 1) :
    ∃ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0} ∧
        EqOn G (outerGeneralizedPower β k P) (axialDomain n generalizedPowerDomain) := by
  rcases lt_or_ge β (-1) with h | h
  · exact exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_lt hn hP h h₁
  · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_gt hn hP (by linarith) h₂

/-! ## Uniqueness -/

/-- The complement of the axis, `ℝ × (ℝⁿ ∖ {0})`, is connected for `n ≥ 2`. -/
theorem isPreconnected_compl_axis (hn : 2 ≤ n) :
    IsPreconnected {p : ℝ × EuclideanPoint n | p.2 ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (EuclideanPoint n) := by
    rw [rank_fin_fun]; exact_mod_cast hn
  have h := (isPreconnected_univ (α := ℝ)).prod
    (isConnected_compl_singleton_of_one_lt_rank hrank (0 : EuclideanPoint n)).isPreconnected
  convert h using 1
  ext p
  simp

/-- **The continuations off the axis are unique**, `n ≥ 2`: two functions monogenic on `{x ≠ 0}`
that agree on `{|x₀| < |x|}` agree everywhere there, so each generalized power has at most one
continuation. -/
theorem eqOn_compl_axis_of_eqOn_generalizedPowerDomain (hn : 2 ≤ n)
    {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F {p | p.2 ≠ 0}) (hG : SmoothCKMonogenicOnNhd G {p | p.2 ≠ 0})
    (h : EqOn F G (axialDomain n generalizedPowerDomain)) : EqOn F G {p | p.2 ≠ 0} := by
  have hO : IsOpen {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have hC : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
  have he : euclideanNormSq e = 1 := by
    simp only [e, euclideanNormSq]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hp₀ : (((0 : ℝ), e) : ℝ × EuclideanPoint n) ∈ axialDomain n generalizedPowerDomain := by
    rw [mem_axialDomain_generalizedPowerDomain, he]; norm_num
  have hp₀' : (((0 : ℝ), e) : ℝ × EuclideanPoint n) ∈ {p : ℝ × EuclideanPoint n | p.2 ≠ 0} :=
    fun h0 => by
      have := congrFun h0 ⟨0, by omega⟩
      simp [e] at this
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hO (isPreconnected_compl_axis hn)
    hF hG hp₀' (Filter.eventuallyEq_of_mem (hC.mem_nhds hp₀) h)

end CliffordAnalysis

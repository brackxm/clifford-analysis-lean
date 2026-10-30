/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.Integral

/-!
# The reflected generalized power integrals and the inversion

[DSS92, III.3.2, pp. 334–336]. Beside `Λ⁺_α(x) = ∫₀^∞ tᵅ Eₖ(x₀ + t, x) dt` of
`GeneralizedPower/Integral.lean` the source integrates along the other half line,

`Λ⁻_α(x) = ∫₀^∞ tᵅ Eₖ(x₀ − t, x) dt`   (`generalizedPowerIntegralNeg`).

Since `Eₖ(−y) = (−1)^{k+1} Eₖ(y)`, `Λ⁻_α(x) = (−1)^{k+1} Λ⁺_α(−x)`
(`generalizedPowerIntegralNeg_eq`), so `Λ⁻_α` is monogenic off `{(x₀, 0) : x₀ ≥ 0}` for
`−1 < α < n + 2k − 1`, and since the generalized powers have parity
`CK(|x|^γ Pₖ)(−x) = (−1)ᵏ CK(|x|^γ Pₖ)(x)`, `CK(x |x|^γ Pₖ)(−x) = (−1)^{k+1} CK(x |x|^γ Pₖ)(x)`, for
`n ≥ 2`, on `{|x₀| < |x|}`,

`Λ⁻_α = −σ(α + 1) CK(|x|^{α+1−n−2k} Pₖ) − σ(α) CK(x |x|^{α−n−2k} Pₖ)`
  (`eqOn_generalizedPowerIntegralNeg`),

the source's (3.7) with the lower signs. With the inversion `J` of `GeneralizedPower/Kelvin.lean`,
its relations (2.11) and the symmetry `σ(n − 1 + 2k − β) = σ(β)` (`betaHalf_symm`), this gives the
closing remark of III.3.2 (p. 336):

`Λ⁻_{n−2+2k−α} = J Λ⁺_α`   on `{|x₀| < |x|}`
  (`eqOn_generalizedPowerIntegralNeg_ckReflectedInversion`),

the source's `A⁻_{m−2+2k−α,k} Pₖ = ∓J(A⁺_{α,k} Pₖ)`, whose `∓` is the sign `±1/A_{m+1}` it puts in
front of `A^±`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Parity -/

theorem cliffordPolynomialRealize_neg_of_mem {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n P (-x) = ((-1 : ℝ) ^ k) • cliffordPolynomialRealize n P x := by
  obtain ⟨hhom, -⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  rw [← cliffordPolynomialRealize_smul_of_mem_homogeneous hhom, neg_one_smul]

theorem euclideanSqNorm_neg (x : EuclideanPoint n) : euclideanSqNorm (-x) = euclideanSqNorm x := by
  simp [euclideanSqNorm, euclideanNormSq]

/-- **`Eₖ(−y) = (−1)^{k+1} Eₖ(y)`**. -/
theorem generalizedCauchyKernel_neg {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (q : ℝ × EuclideanPoint n) :
    generalizedCauchyKernel k P (-q) = ((-1 : ℝ) ^ (k + 1)) • generalizedCauchyKernel k P q := by
  have h1 : ckSqNorm (-q) = ckSqNorm q := by simp [ckSqNorm, euclideanSqNorm_neg]
  have h2 : ckParavectorConj (-q) = -ckParavectorConj q := by
    simp only [ckParavectorConj, Prod.fst_neg, Prod.snd_neg, map_neg]
    abel
  simp only [generalizedCauchyKernel, h1, h2, Prod.snd_neg, cliffordPolynomialRealize_neg_of_mem hP,
    neg_mul, mul_smul_comm, smul_neg, pow_succ, mul_neg_one, neg_smul]
  congr 1
  exact smul_comm _ _ _

/-- An axial function with `a` even and `b` odd in `x₀` is even. -/
theorem smoothAxial_neg_of_even_odd {a b : ℝ × ℝ → ℝ} (ha : ∀ t s, a (-t, s) = a (t, s))
    (hb : ∀ t s, b (-t, s) = -b (t, s)) (p : ℝ × EuclideanPoint n) :
    smoothAxial n a b (-p) = smoothAxial n a b p := by
  simp only [smoothAxial, Prod.fst_neg, Prod.snd_neg, euclideanSqNorm_neg, ha, hb, map_neg,
    neg_smul, smul_neg, neg_neg]

/-- An axial function with `a` odd and `b` even in `x₀` is odd. -/
theorem smoothAxial_neg_of_odd_even {a b : ℝ × ℝ → ℝ} (ha : ∀ t s, a (-t, s) = -a (t, s))
    (hb : ∀ t s, b (-t, s) = b (t, s)) (p : ℝ × EuclideanPoint n) :
    smoothAxial n a b (-p) = -smoothAxial n a b p := by
  simp only [smoothAxial, Prod.fst_neg, Prod.snd_neg, euclideanSqNorm_neg, ha, hb, map_neg,
    neg_smul, smul_neg, neg_add]

/-- **`CK(|x|^γ Pₖ)(−x) = (−1)ᵏ CK(|x|^γ Pₖ)(x)`**. -/
theorem innerGeneralizedPower_neg (γ : ℝ) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (p : ℝ × EuclideanPoint n) :
    innerGeneralizedPower γ k P (-p) = ((-1 : ℝ) ^ k) • innerGeneralizedPower γ k P p := by
  simp only [innerGeneralizedPower, smoothAxialMul, Prod.snd_neg,
      cliffordPolynomialRealize_neg_of_mem hP,
    mul_smul_comm]
  rw [smoothAxial_neg_of_even_odd (fun t s => by simp [generalizedPowerA])
    (fun t s => by simp [generalizedPowerB])]

/-- **`CK(x |x|^γ Pₖ)(−x) = (−1)^{k+1} CK(x |x|^γ Pₖ)(x)`**. -/
theorem outerGeneralizedPower_neg (γ : ℝ) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (p : ℝ × EuclideanPoint n) :
    outerGeneralizedPower γ k P (-p) = ((-1 : ℝ) ^ (k + 1)) • outerGeneralizedPower γ k P p := by
  simp only [outerGeneralizedPower, smoothAxialMul, Prod.snd_neg,
      cliffordPolynomialRealize_neg_of_mem hP,
    mul_smul_comm]
  rw [smoothAxial_neg_of_odd_even (fun t s => by simp [generalizedPowerOuterA])
    (fun t s => by simp [generalizedPowerA]), pow_succ, mul_neg_one, neg_smul, neg_mul,
        smul_neg]

/-! ## The integral along the other half line -/

/-- **The integral along the other half line** [DSS92, III.3.2, (3.4), p. 334, lower sign]:
`Λ⁻_α(x) = ∫₀^∞ tᵅ Eₖ(x₀ − t, x) dt`. -/
def generalizedPowerIntegralNeg (α : ℝ) (k : ℕ) (P : CliffordPolynomial n)
    (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∫ t in Ioi (0 : ℝ), t ^ α • ckCoordinates (generalizedCauchyKernel k P) (p.1 - t, p.2))

/-- **`Λ⁻_α(x) = (−1)^{k+1} Λ⁺_α(−x)`**. -/
theorem generalizedPowerIntegralNeg_eq (α : ℝ) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (p : ℝ × EuclideanPoint n) :
    generalizedPowerIntegralNeg α k P p = ((-1 : ℝ) ^ (k + 1)) •
        generalizedPowerIntegral α k P (-p) := by
  simp only [generalizedPowerIntegralNeg, generalizedPowerIntegral, ← map_smul, ← integral_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hq : ((-p).1 + t, (-p).2) = -((p.1 - t, p.2) : ℝ × EuclideanPoint n) := by
    ext <;> simp; ring
  have hc : ((-1 : ℝ) ^ (k + 1)) * (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  simp only [ckCoordinates, hq, generalizedCauchyKernel_neg hP, map_smul, smul_smul]
  congr 1
  linear_combination (-(t ^ α)) * hc

/-- **`Λ⁻_α` is monogenic off `{(x₀, 0) : x₀ ≥ 0}`** [DSS92, III.3.2, p. 334], for
`−1 < α < n + 2k − 1`. -/
theorem smoothCKMonogenicOnNhd_generalizedPowerIntegralNeg (hn : 1 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαn : α < n + 2 * k - 1) :
    SmoothCKMonogenicOnNhd (generalizedPowerIntegralNeg α k P)
        ((fun p => -p) ⁻¹' (negHalfAxis n)ᶜ) := by
  have hΩ : IsOpen ((fun p : ℝ × EuclideanPoint n => -p) ⁻¹' (negHalfAxis n)ᶜ) :=
    isOpen_negHalfAxis_compl.preimage continuous_neg
  have he : generalizedPowerIntegralNeg α k P =
      fun p => ((-1 : ℝ) ^ (k + 1)) • generalizedPowerIntegral α k P (-p) :=
    funext (generalizedPowerIntegralNeg_eq α hP)
  rw [he]
  refine SmoothCKMonogenicOnNhd.const_smul hΩ (fun p hp => ?_) _
  exact SmoothCKMonogenicAt.comp_neg
    (smoothCKMonogenicOnNhd_generalizedPowerIntegral hn hP hα hαn _ hp)

theorem neg_mem_axialDomain_generalizedPowerDomain {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n generalizedPowerDomain) : -p ∈
        axialDomain n generalizedPowerDomain := by
  rw [mem_axialDomain_generalizedPowerDomain] at hp ⊢
  simpa [euclideanSqNorm_neg, neg_sq] using hp

/-- **The representation of `Λ⁻_α`** [DSS92, III.3.2, (3.7), p. 335, lower signs], `n ≥ 2`,
`−1 < α < n + 2k − 1`: on `{|x₀| < |x|}`,
`Λ⁻_α = −σ(α + 1) CK(|x|^{α+1−n−2k} Pₖ) − σ(α) CK(x |x|^{α−n−2k} Pₖ)`. -/
theorem eqOn_generalizedPowerIntegralNeg (hn : 2 ≤ n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : -1 < α)
    (hαn : α < n + 2 * k - 1) :
    EqOn (generalizedPowerIntegralNeg α k P)
      (fun p => -(betaHalf (α + 1) (((n : ℝ) + 1) / 2 + k) •
          innerGeneralizedPower (α + 1 - n - 2 * k) k P p) -
        betaHalf α (((n : ℝ) + 1) / 2 + k) • outerGeneralizedPower (α - n - 2 * k) k P p)
      (axialDomain n generalizedPowerDomain) := by
  intro p hp
  rw [generalizedPowerIntegralNeg_eq α hP, eqOn_generalizedPowerIntegral hn hP hα hαn
    (neg_mem_axialDomain_generalizedPowerDomain hp)]
  simp only [innerGeneralizedPower_neg _ hP, outerGeneralizedPower_neg _ hP, pow_succ]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> module

/-! ## The inversion -/

/-- **`σ(n − 1 + 2k − β) = σ(β)`**: the Beta constants are symmetric about `(n + 2k − 2)/2`. -/
theorem betaHalf_symm (β a : ℝ) : betaHalf (2 * a - 2 - β) a = betaHalf β a := by
  simp only [betaHalf]
  rw [show (2 * a - 2 - β + 1) / 2 = a - (β + 1) / 2 by ring,
    show a - (a - (β + 1) / 2) = (β + 1) / 2 by ring]
  ring

/-- `J (c f − d g) = c J f − d J g`. -/
theorem ckInversion_smul_sub_smul (c d : ℝ)
    (f g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    ckInversion (fun q => c • f q - d • g q) p = c • ckInversion f p - d • ckInversion g p := by
  simp only [ckInversion, mul_sub, mul_smul_comm]

/-- **`Λ⁻_{n−2+2k−α} = J Λ⁺_α`** [DSS92, III.3.2, p. 336], `n ≥ 2`, `−1 < α < n + 2k − 1`: on
`{|x₀| < |x|}` the inversion `J f(x) = x̄/|x|^{n+1} f(−x̄/|x|²)` carries the integral along one half
line to the integral along the other, through the representations, the inversion of the
generalized powers (2.11) and `σ(n − 1 + 2k − β) = σ(β)`. -/
theorem eqOn_generalizedPowerIntegralNeg_ckReflectedInversion (hn : 2 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαn : α < n + 2 * k - 1) :
    EqOn (generalizedPowerIntegralNeg (n - 2 + 2 * k - α) k P)
      (ckInversion fun q => generalizedPowerIntegral α k P (-q))
          (axialDomain n generalizedPowerDomain) := by
  intro p hp
  set a : ℝ := ((n : ℝ) + 1) / 2 + k
  have hrep := eqOn_generalizedPowerIntegral hn hP hα hαn
  have hJ : ckInversion (fun q => generalizedPowerIntegral α k P (-q)) p =
      ckInversion (fun q => betaHalf (α + 1) a • innerGeneralizedPower (α + 1 - n - 2 * k) k
          P (-q) -
        betaHalf α a • outerGeneralizedPower (α - n - 2 * k) k P (-q)) p := by
    simp only [ckInversion]
    rw [hrep (neg_ckInversionMap_mem_generalizedPowerDomain hp)]
  rw [hJ, ckInversion_smul_sub_smul,
    eqOn_ckReflectedInversion_innerGeneralizedPower hn _ hP hp,
    eqOn_ckReflectedInversion_outerGeneralizedPower hn _ hP hp,
    eqOn_generalizedPowerIntegralNeg hn hP (by linarith) (by linarith) hp]
  have e1 : (n : ℝ) - 2 + 2 * k - α + 1 = 2 * a - 2 - α := by simp only [a]; ring
  have e2 : (n : ℝ) - 2 + 2 * k - α = 2 * a - 2 - (α + 1) := by simp only [a]; ring
  have e3 : (n : ℝ) - 2 + 2 * k - α + 1 - n - 2 * k = -((n : ℝ) + 1) - (α - n - 2 * k) - 2 * k := by
    ring
  have e4 : (n : ℝ) - 2 + 2 * k - α - n - 2 * k = -((n : ℝ) + 1) - (α + 1 - n - 2 * k) - 2 * k := by
    ring
  rw [e3, e4, e1, e2]
  rw [betaHalf_symm, betaHalf_symm]
  simp only [smul_neg]
  abel

end CliffordAnalysis

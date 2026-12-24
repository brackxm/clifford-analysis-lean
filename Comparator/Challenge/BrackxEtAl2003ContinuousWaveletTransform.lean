/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Fourier.WaveletAdmissibility
public import CliffordAnalysis.Transform.CliffordWaveletNormalization
public import CliffordAnalysis.Transform.CliffordHermiteCombinedCWT

/-!
# The comparator challenge: [BDeSS03b]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2003ContinuousWaveletTransform.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Filter Topology Real Set

open scoped RealInnerProductSpace ENNReal Convolution

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSS03b

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "V" => CliffordCoordVec 1

/-! ## §I: the one-dimensional CWT (p. 1) -/

/-- **[BDeSS03b, §I]**, p. 1: an admissible `ψ ∈ L¹` has `∫ ψ = 0`. -/
theorem section_I_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 := sorry

/-- **[BDeSS03b, §I]**, p. 1: `ψ` is an oscillating function. -/
theorem section_I_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} := sorry

/-- **[BDeSS03b, §I]**, p. 1: with vanishing moments up to degree `N` the CWT filters out polynomial
behaviour of the signal up to degree `N`. -/
theorem section_I_moments {g : SchwartzMap E V} {N : ℕ}
    (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0) {q : E → ℝ} (hq : q ∈ polyBelow 1 (N + 1)) (c : V)
    {a : ℝ} (ha : 0 < a) (b : E) : cliffordWaveletTransform g (fun x => q x • c) a b = 0 := sorry

/-- **[BDeSS03b, §I]**, p. 1: the admissibility constant, `C_ψ = ∫ |ψ̂(u)|²/|u| du = 2C`. -/
theorem section_I_constant {g : SchwartzMap E V} {C : ℝ} (hg : CliffordWaveletAdmissible g C) :
    ∫ u : E, ‖cliffordHat g u‖ ^ 2 / ‖u‖ ^ 1 = 2 * C := sorry

/-- **[BDeSS03b, §I]**, p. 1: the Parseval formula `[F, G] = ⟨f, g⟩`, with the corrected constant
`C = C_ψ/2`. -/
theorem section_I_parseval {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0)
    (f g : SchwartzMap E V) :
    cliffordWaveletBracket C (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      ∫ x, cliffordPairingC 1 (f x) (g x) := sorry

/-- **[BDeSS03b, §I]**, p. 1: the CWT is an isometry, `∫₀^∞ ∫ |F(a, b)|² db da/a² = C ∫ |f|²`. -/
theorem section_I_isometry {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (f : SchwartzMap E V) :
    ∫ a in Ioi (0 : ℝ), (a ^ (1 + 1))⁻¹ * ∫ b, ‖cliffordWaveletTransform ψ f a b‖ ^ 2 = C * ∫ x, ‖f x‖ ^ 2 := sorry

/-! ## §II: Clifford analysis (pp. 1–2) -/

/-- **[BDeSS03b, §II]**, p. 1: `eⱼ² = −1` and `eⱼeₖ + eₖeⱼ = 0`, `j ≠ k`. -/
theorem section_II_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 := sorry

/-- **[BDeSS03b, §II]**, p. 1: the conjugation `ēⱼ = −eⱼ`. -/
theorem section_II_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j := sorry

/-- **[BDeSS03b, §II]**, p. 1: in `ℂ_m`, `ī = −i`: the conjugation is conjugate linear. -/
theorem section_II_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v := sorry

/-- **[BDeSS03b, §II]**, p. 2: a real-analytic function has a monogenic (CK) extension, near `{0} × Ω`. -/
theorem section_II_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U : Set (ℝ × EuclideanPoint m), IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x := sorry

/-- **[BDeSS03b, §II]**, p. 2: the CK extension is unique. -/
theorem section_II_ck_unique {m : ℕ} (hm : 1 ≤ m) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω W : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (h₁ : SmoothCKMonogenicOnNhd F₁ Ω)
    (h₂ : SmoothCKMonogenicOnNhd F₂ Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω) {p₀ : ℝ × EuclideanPoint m} (hp₀W : p₀ ∈ W)
    (hp₀ : p₀.1 = 0) (h : ∀ p ∈ W, p.1 = 0 → F₁ p = F₂ p) : Set.EqOn F₁ F₂ Ω := sorry

/-! ## §III.B: the associated CWT (pp. 2–3) -/

section Section3

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin m)
local notation "Vₘ" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BDeSS03b, §III.B]**, p. 2: `ψ^{a,b,s}(x) = a^{−m/2} s ψ(s̄ (x − b) s / a) s̄`. -/
theorem section_III_family (ψ : Eₘ → Vₘ) (a : ℝ) (b : Eₘ) (s : Spin) (x : Eₘ) :
    cliffordSpinWaveletFamily ψ a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s (ψ (a⁻¹ • (spinSandwich s).symm (x - b))) := sorry

/-- **[BDeSS03b, (1)]**, p. 2: `F_ψ(a, b, s) = a^{m/2}/(2π)ᵐ F(s F(ψ)‾(a s̄ξs) s̄ F(f)(ξ))(−b)`. -/
theorem equation_1 (ψ f : SchwartzMap Eₘ Vₘ) {a : ℝ} (ha : 0 < a) (b : Eₘ) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s =
      ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordHat (fun ξ =>
        cliffordCoordMul (cliffordSpinConj s (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))
          (cliffordHat f ξ)) (-b) := sorry

/-- **[BDeSS03b, (2)]**, p. 2: `[F_ψ, G_ψ] = (C_ψ (2π)ᵐ)^{−1} ∫ F(f)‾ (∫_{Spin(m)} ∫₀^∞ s F(ψ)(a s̄ξs)
F(ψ)‾(a s̄ξs) s̄ da/a ds) F(g) dV(ξ)`, under (3) and (4), `m ≥ 2`. -/
theorem equation_2 (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (hC : cliffordSpinAdmissibility m ψ ≠ 0)
    (f g : SchwartzMap Eₘ Vₘ) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinWaveletTransform ψ f)
        (cliffordSpinWaveletTransform ψ g) =
      ((cliffordSpinAdmissibility m ψ * (2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m (cliffordHat f ξ)
        (cliffordCoordMul (∫ s, (∫ a in Ioi (0 : ℝ), a⁻¹ • cliffordSpinConj s
          (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
            (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) ∂spinHaar m) (cliffordHat g ξ)) := sorry

/-- **[BDeSS03b, §III.B]**, p. 2: under (3), the integral between brackets in (2) is the constant
`C_ψ` of (4), for every `ξ ≠ 0`. -/
theorem section_III_bracket (hm : 2 ≤ m) (ψ : SchwartzMap Eₘ Vₘ)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) {ξ : Eₘ} (hξ : ξ ≠ 0) :
    ∫ s, (∫ a in Ioi (0 : ℝ), a⁻¹ • cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
        (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) ∂spinHaar m =
      cliffordSpinAdmissibility m ψ • cliffordC m 1 := sorry

/-- **[BDeSS03b, §III.B]**, p. 2: `s̄ ω s ∈ S^{m−1}` for `ω ∈ S^{m−1}`. -/
theorem section_III_sphere (s : Spin) (ω : Eₘ) : ‖(spinSandwich s).symm ω‖ = ‖ω‖ := sorry

/-- **[BDeSS03b, §III.B]**, p. 2: the substitution `ξ = (r/a) ω`: for `ξ ≠ 0`, `m ≥ 2`,
`∫_{Spin(m)} ∫₀^∞ |F(ψ)(a s̄ξs)|² da/a ds = ∫₀^∞ ∫_{S^{m−1}} |F(ψ)(rη)|² dη dr/r = ∫ |F(ψ)(u)|²/|u|ᵐ du`. -/
theorem section_III_admissibility (hm : 2 ≤ m) (ψ : SchwartzMap Eₘ Vₘ) {ξ : Eₘ} (hξ : ξ ≠ 0) :
    ∫⁻ s, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * ‖cliffordHat ψ (a • (spinSandwich s).symm ξ)‖ ^ 2)) ∂spinHaar m =
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : Eₘ))‖ ^ 2) ∂sphereMeasure m ∧
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : Eₘ))‖ ^ 2) ∂sphereMeasure m =
        ∫⁻ u, ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) := sorry

/-- **[BDeSS03b, (4)]**, p. 3: `C_ψ = ∫ F(ψ)(u) F(ψ)‾(u) dV(u)/|u|ᵐ`. -/
theorem equation_4 (ψ : SchwartzMap Eₘ Vₘ) :
    cliffordSpinAdmissibility m ψ = ∫ u : Eₘ, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m := sorry

/-- **[BDeSS03b, §III.B]**, p. 3: with (3) and (4) the Parseval formula `⟨f, g⟩ = [F_ψ, G_ψ]` holds. -/
theorem section_III_parseval (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (hC : cliffordSpinAdmissibility m ψ ≠ 0)
    (f g : SchwartzMap Eₘ Vₘ) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinWaveletTransform ψ f)
      (cliffordSpinWaveletTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) := sorry

/-- **[BDeSS03b, §III.B]**, p. 3: the CWT is an isometry between the two `L²`-spaces. -/
theorem section_III_isometry (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (f : SchwartzMap Eₘ Vₘ) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ * ∫ x, ‖f x‖ ^ 2) := sorry

end Section3

/-! ## Errata -/

/-- **[BDeSS03b, §I]**, p. 1, the Parseval formula as printed, `C_ψ^{−1} ∫∫ F‾G da/a² db = ⟨f, g⟩` with
`C_ψ = ∫ |ψ̂(u)|²/|u| du = 2C`, is false: the integral is `(C_ψ/2) ⟨f, g⟩` (for `C > 0`). -/
theorem section_I_parseval_printed {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) (hC : 0 < C) :
    ¬ ∀ f g : SchwartzMap E V, cliffordWaveletBracket (2 * C) (cliffordWaveletTransform ψ f)
      (cliffordWaveletTransform ψ g) = ∫ x, cliffordPairingC 1 (f x) (g x) := sorry

end CliffordAnalysis.Comparator.BDeSS03b

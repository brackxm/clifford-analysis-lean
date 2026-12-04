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
# [BDeSS03b]: The continuous wavelet transform in Clifford analysis (the short paper)

F. Brackx, N. De Schepper and F. Sommen, "The Continuous Wavelet Transform in Clifford Analysis,"
manuscript, Ghent University, 2003 (a three-page paper in a two-column conference format, PDF of
2003-10-01; filed as a technical report; no publication found under its title in Crossref or zbMATH).
It is a separate paper, not a version of [BS01]: other authors, other text, and a summary of the
general construction of Clifford wavelets from orthogonal polynomials, citing the generalized
Clifford–Hermite (2001), Clifford–Gegenbauer and Clifford–Laguerre transforms.  Read in full.
§I, p. 1: the one-dimensional CWT.  §II, pp. 1–2: Clifford analysis and the CK extension.  §III.A,
p. 2: the construction of generalized polynomials from a weight function.  §III.B, pp. 2–3: the
associated CWT, (1)–(4).  §IV, p. 3: specific Clifford CWTs (citations only).

The setting and the readings are those of [BS01] (`Literature/BrackxSommen2001ContinuousWaveletTransform.lean`):
the one-dimensional CWT is the case `m = 1` of the Clifford transform, its admissibility
`CliffordWaveletAdmissible ψ C`; the Fourier transform `F(f)` is the source's `f̂ = cliffordHat f`
(the factors `(2π)^{−m}` of (1) and (2) fix this normalization), so `C_ψ = ∫ |ψ̂(u)|²/|u| du = 2C`
(`section_I_constant`); `Spin(m)` carries the Haar measure `spinHaar m` of total mass `σ(S^{m−1})`,
`m ≥ 2`; the mother wavelet and the signals are Schwartz functions; (3) is
`∃ r : ℝ, ψ̂ ψ̂† = r`; the isometry is the equality of the iterated `L²` norms.

Where the formal statement departs from the paper, beyond the readings of [BS01]: the real-analytic
function of §II has its CK extension near `{0} × Ω` (a global extension in an `x₀`-normal
neighbourhood need not exist); the substitution `ξ = (r/a) ω` of p. 2 is the chain of
`section_III_admissibility`.

Not stated: §III.A and the first paragraph of §III.B (a recurrence relation, a Rodrigues formula and an
orthogonality relation "are obtained" for unspecified weight functions, and the wavelets derived from
them have zero momentum: no formula is given; the specific families are the subject of the papers
cited in §IV); the remarks on applications; the definitions (Dirac and Cauchy–Riemann operators,
`x₀`-normal neighbourhoods, the inner products).

The section *Errata* states the printed form that the library refutes (`decisions.md` D25).

This file is [BDeSS03b]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped RealInnerProductSpace ENNReal Convolution
open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS03b

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "V" => CliffordCoordVec 1

/-! ## §I: the one-dimensional CWT (p. 1) -/

/-- **[BDeSS03b, §I]**, p. 1: an admissible `ψ ∈ L¹` has `∫ ψ = 0`. -/
theorem section_I_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BDeSS03b, §I]**, p. 1: `ψ` is an oscillating function. -/
theorem section_I_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BDeSS03b, §I]**, p. 1: with vanishing moments up to degree `N` the CWT filters out polynomial
behaviour of the signal up to degree `N`. -/
theorem section_I_moments {g : SchwartzMap E V} {N : ℕ}
    (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0) {q : E → ℝ} (hq : q ∈ polyBelow 1 (N + 1)) (c : V)
    {a : ℝ} (ha : 0 < a) (b : E) : cliffordWaveletTransform g (fun x => q x • c) a b = 0 :=
  cliffordWaveletTransform_polyBelow_eq_zero hg hq c ha b

/-- **[BDeSS03b, §I]**, p. 1: the admissibility constant, `C_ψ = ∫ |ψ̂(u)|²/|u| du = 2C`. -/
theorem section_I_constant {g : SchwartzMap E V} {C : ℝ} (hg : CliffordWaveletAdmissible g C) :
    ∫ u : E, ‖cliffordHat g u‖ ^ 2 / ‖u‖ ^ 1 = 2 * C :=
  (integral_norm_sq_unitary_cliffordHat_div_one hg).1

/-- **[BDeSS03b, §I]**, p. 1: the Parseval formula `[F, G] = ⟨f, g⟩`, with the corrected constant
`C = C_ψ/2`. -/
theorem section_I_parseval {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0)
    (f g : SchwartzMap E V) :
    cliffordWaveletBracket C (cliffordWaveletTransform ψ f) (cliffordWaveletTransform ψ g) =
      ∫ x, cliffordPairingC 1 (f x) (g x) :=
  cliffordWaveletBracket_eq (m := 1) one_pos hψ hC f g

/-- **[BDeSS03b, §I]**, p. 1: the CWT is an isometry, `∫₀^∞ ∫ |F(a, b)|² db da/a² = C ∫ |f|²`. -/
theorem section_I_isometry {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (f : SchwartzMap E V) :
    ∫ a in Ioi (0 : ℝ), (a ^ (1 + 1))⁻¹ * ∫ b, ‖cliffordWaveletTransform ψ f a b‖ ^ 2 = C * ∫ x, ‖f x‖ ^ 2 :=
  integral_inv_mul_integral_norm_sq_cliffordWaveletTransform (m := 1) one_pos hψ f

/-! ## §II: Clifford analysis (pp. 1–2) -/

/-- **[BDeSS03b, §II]**, p. 1: `eⱼ² = −1` and `eⱼeₖ + eₖeⱼ = 0`, `j ≠ k`. -/
theorem section_II_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeSS03b, §II]**, p. 1: the conjugation `ēⱼ = −eⱼ`. -/
theorem section_II_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BDeSS03b, §II]**, p. 1: in `ℂ_m`, `ī = −i`: the conjugation is conjugate linear. -/
theorem section_II_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BDeSS03b, §II]**, p. 2: a real-analytic function has a monogenic (CK) extension, near `{0} × Ω`. -/
theorem section_II_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U : Set (ℝ × EuclideanPoint m), IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hm hf

/-- **[BDeSS03b, §II]**, p. 2: the CK extension is unique. -/
theorem section_II_ck_unique {m : ℕ} (hm : 1 ≤ m) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω W : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (h₁ : SmoothCKMonogenicOnNhd F₁ Ω)
    (h₂ : SmoothCKMonogenicOnNhd F₂ Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω) {p₀ : ℝ × EuclideanPoint m} (hp₀W : p₀ ∈ W)
    (hp₀ : p₀.1 = 0) (h : ∀ p ∈ W, p.1 = 0 → F₁ p = F₂ p) : Set.EqOn F₁ F₂ Ω :=
  eqOn_of_smoothCKMonogenicOnNhd hm hΩ hΩc h₁ h₂ hW hWΩ hp₀W hp₀ h

/-! ## §III.B: the associated CWT (pp. 2–3) -/

section Section3

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin m)
local notation "Vₘ" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- **[BDeSS03b, §III.B]**, p. 2: `ψ^{a,b,s}(x) = a^{−m/2} s ψ(s̄ (x − b) s / a) s̄`. -/
theorem section_III_family (ψ : Eₘ → Vₘ) (a : ℝ) (b : Eₘ) (s : Spin) (x : Eₘ) :
    cliffordSpinWaveletFamily ψ a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s (ψ (a⁻¹ • (spinSandwich s).symm (x - b))) :=
  cliffordSpinWaveletFamily_apply ψ a b s x

/-- **[BDeSS03b, (1)]**, p. 2: `F_ψ(a, b, s) = a^{m/2}/(2π)ᵐ F(s F(ψ)‾(a s̄ξs) s̄ F(f)(ξ))(−b)`. -/
theorem equation_1 (ψ f : SchwartzMap Eₘ Vₘ) {a : ℝ} (ha : 0 < a) (b : Eₘ) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s =
      ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordHat (fun ξ =>
        cliffordCoordMul (cliffordSpinConj s (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))
          (cliffordHat f ξ)) (-b) :=
  (cliffordSpinWaveletTransform_eq_cliffordHat ψ f ha b s).2.2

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
            (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) ∂spinHaar m) (cliffordHat g ξ)) :=
  cliffordSpinWaveletBracket_eq_integral_cliffordHat hm hi hii hC f g

/-- **[BDeSS03b, §III.B]**, p. 2: under (3), the integral between brackets in (2) is the constant
`C_ψ` of (4), for every `ξ ≠ 0`. -/
theorem section_III_bracket (hm : 2 ≤ m) (ψ : SchwartzMap Eₘ Vₘ)
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) {ξ : Eₘ} (hξ : ξ ≠ 0) :
    ∫ s, (∫ a in Ioi (0 : ℝ), a⁻¹ • cliffordSpinConj s (cliffordCoordMul (cliffordHat ψ (a • (spinSandwich s).symm ξ))
        (cliffordDagger m (cliffordHat ψ (a • (spinSandwich s).symm ξ))))) ∂spinHaar m =
      cliffordSpinAdmissibility m ψ • cliffordC m 1 :=
  integral_cliffordSpinConj_cliffordHat_mul_dagger hm ψ hi hii hξ

/-- **[BDeSS03b, §III.B]**, p. 2: `s̄ ω s ∈ S^{m−1}` for `ω ∈ S^{m−1}`. -/
theorem section_III_sphere (s : Spin) (ω : Eₘ) : ‖(spinSandwich s).symm ω‖ = ‖ω‖ :=
  LinearIsometryEquiv.norm_map _ ω

/-- **[BDeSS03b, §III.B]**, p. 2: the substitution `ξ = (r/a) ω`: for `ξ ≠ 0`, `m ≥ 2`,
`∫_{Spin(m)} ∫₀^∞ |F(ψ)(a s̄ξs)|² da/a ds = ∫₀^∞ ∫_{S^{m−1}} |F(ψ)(rη)|² dη dr/r = ∫ |F(ψ)(u)|²/|u|ᵐ du`. -/
theorem section_III_admissibility (hm : 2 ≤ m) (ψ : SchwartzMap Eₘ Vₘ) {ξ : Eₘ} (hξ : ξ ≠ 0) :
    ∫⁻ s, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * ‖cliffordHat ψ (a • (spinSandwich s).symm ξ)‖ ^ 2)) ∂spinHaar m =
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : Eₘ))‖ ^ 2) ∂sphereMeasure m ∧
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ η, ENNReal.ofReal (r⁻¹ * ‖cliffordHat ψ (r • (η : Eₘ))‖ ^ 2) ∂sphereMeasure m =
        ∫⁻ u, ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) :=
  lintegral_cliffordHat_chain hm ψ hξ

/-- **[BDeSS03b, (4)]**, p. 3: `C_ψ = ∫ F(ψ)(u) F(ψ)‾(u) dV(u)/|u|ᵐ`. -/
theorem equation_4 (ψ : SchwartzMap Eₘ Vₘ) :
    cliffordSpinAdmissibility m ψ = ∫ u : Eₘ, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m :=
  cliffordSpinAdmissibility_eq_cliffordHat ψ

/-- **[BDeSS03b, §III.B]**, p. 3: with (3) and (4) the Parseval formula `⟨f, g⟩ = [F_ψ, G_ψ]` holds. -/
theorem section_III_parseval (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (hC : cliffordSpinAdmissibility m ψ ≠ 0)
    (f g : SchwartzMap Eₘ Vₘ) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m ψ) (cliffordSpinWaveletTransform ψ f)
      (cliffordSpinWaveletTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_eq hm (cliffordSpinAdmissible_of_cliffordHat ψ hi hii) hC f g

/-- **[BDeSS03b, §III.B]**, p. 3: the CWT is an isometry between the two `L²`-spaces. -/
theorem section_III_isometry (hm : 2 ≤ m) {ψ : SchwartzMap Eₘ Vₘ}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1)
    (hii : Integrable fun u : Eₘ => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m) (f : SchwartzMap Eₘ Vₘ) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m ψ * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform hm (cliffordSpinAdmissible_of_cliffordHat ψ hi hii) f

end Section3

/-! ## Errata -/

/-- **[BDeSS03b, §I]**, p. 1, the Parseval formula as printed, `C_ψ^{−1} ∫∫ F‾G da/a² db = ⟨f, g⟩` with
`C_ψ = ∫ |ψ̂(u)|²/|u| du = 2C`, is false: the integral is `(C_ψ/2) ⟨f, g⟩` (for `C > 0`). -/
theorem section_I_parseval_printed {ψ : SchwartzMap E V} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C) (hC : 0 < C) :
    ¬ ∀ f g : SchwartzMap E V, cliffordWaveletBracket (2 * C) (cliffordWaveletTransform ψ f)
      (cliffordWaveletTransform ψ g) = ∫ x, cliffordPairingC 1 (f x) (g x) :=
  not_forall_cliffordWaveletBracket_eq_of_ne (m := 1) one_pos hψ hC (two_mul_ne_self hC)

end CliffordAnalysis.BDeSS03b

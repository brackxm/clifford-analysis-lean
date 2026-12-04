/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordLaguerreAdmissibility

/-!
# The Clifford–Laguerre continuous wavelet transform

[BDeSS04, §5, p. 12]: for `m ≥ 2`, `l ≥ 1` and `α > −m/2`, the **Clifford–Laguerre CWT** of a signal
`f` is

`T_{l,m,α} f(a, b, s) = F_{l,m,α}(a, b, s) = ⟨ψ^{a,b,s}_{l,m,α}, f⟩ = ∫ (ψ^{a,b,s}_{l,m,α}(x))† f(x) dx`,

`ψ^{a,b,s}_{l,m,α}(x) = a^{−m/2} s ψ_{l,m,α}(s̄(x − b)s/a) s̄` (`laguerreCWT`, `laguerreCWT_eq`,
`laguerreWaveletFamily_apply`), the transform `cliffordSpinWaveletTransform` of
`Transform/CliffordWaveletRotation.lean` with the mother wavelet `ψ_{l,m,α}` (`laguerreWaveletC`).

* **The admissibility** (`cliffordHatAdmissible_laguerreWaveletC`): `ψ_{l,m,α} ∈ L¹`, `𝓕ψ (𝓕ψ)‾` is
  real valued and `|𝓕ψ|²/|u|ᵐ` is integrable (`Transform/CliffordLaguerreAdmissibility.lean`), and the
  constant of `Transform/CliffordWaveletRotationParsevalL2.lean` is the paper's
  `C_{l,m,α} = ∫ 𝓕ψ (𝓕ψ)‾ dV(u)/|u|ᵐ` (`laguerreAdmissibility`), with the paper's Fourier transform
  `𝓕f(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` (`cliffordHat`).
* **The Parseval formula** (`cliffordSpinWaveletBracket_laguerreCWT`): for Schwartz signals `f`, `g`,
  `⟨f, g⟩ = [F_{l,m,α}, G_{l,m,α}]` with the inner product
  `[F, G] = C_{l,m,α}^{−1} ∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F(a, b, s)† G(a, b, s) da/a^{m+1} dV(b) ds`
  (`cliffordSpinWaveletBracket`), in the paper's order of integration; equivalently
  `∫∫∫ F† G da/a^{m+1} db ds = C_{l,m,α} ∫ f† g` (`integral_integral_laguerreCWT_pairing`).
* **The isometry** (`lintegral_norm_sq_laguerreCWT`):
  `∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ |F(a, b, s)|² da/a^{m+1} db ds = C_{l,m,α} ∫ |f|²`.

The paper takes `f ∈ L²`; the statements here are for Schwartz signals, as in [BS01, §4].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory SchwartzMap
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

variable (m) in
/-- **The Clifford–Laguerre CWT** [BDeSS04, §5, p. 12]:
`T_{l,m,α} f(a, b, s) = F_{l,m,α}(a, b, s) = ∫ (ψ^{a,b,s}_{l,m,α}(x))† f(x) dx`. -/
def laguerreCWT (l : ℕ) (α : ℝ) (f : E → V) (a : ℝ) (b : E) (s : Spin) : V :=
  cliffordSpinWaveletTransform (laguerreWaveletC m l α) f a b s

/-- **The CLCWT** [BDeSS04, §5, p. 12]: `F_{l,m,α}(a, b, s) = ⟨ψ^{a,b,s}_{l,m,α}, f⟩
= ∫ (ψ^{a,b,s}_{l,m,α}(x))† f(x) dV(x)`. -/
theorem laguerreCWT_eq (l : ℕ) (α : ℝ) (f : E → V) (a : ℝ) (b : E) (s : Spin) :
    laguerreCWT m l α f a b s =
      ∫ x, cliffordPairingC m (cliffordSpinWaveletFamily (laguerreWaveletC m l α) a b s x) (f x) := rfl

/-- **The continuous family of wavelets** [BDeSS04, §5, p. 12]:
`ψ^{a,b,s}_{l,m,α}(x) = a^{−m/2} s ψ_{l,m,α}(s̄(x − b)s/a) s̄`. -/
theorem laguerreWaveletFamily_apply (l : ℕ) (α : ℝ) (a : ℝ) (b : E) (s : Spin) (x : E) :
    cliffordSpinWaveletFamily (laguerreWaveletC m l α) a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s (laguerreWaveletC m l α (a⁻¹ • (spinSandwich s).symm (x - b))) :=
  cliffordSpinWaveletFamily_apply _ a b s x

/-- **The Clifford–Laguerre wavelets are admissible** [BDeSS04, §5, p. 12]: for `m ≥ 2`, `l ≥ 1`,
`α > −m/2`, `ψ_{l,m,α} ∈ L¹`, `𝓕ψ (𝓕ψ)‾` is real valued and `|𝓕ψ|²/|u|ᵐ` is integrable. -/
theorem cliffordHatAdmissible_laguerreWaveletC (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ}
    (hα : -(m : ℝ) / 2 < α) : CliffordHatAdmissible (laguerreWaveletC m l α) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hα' : -(m : ℝ) < α := by linarith
  exact ⟨integrable_laguerreWaveletC (by omega) l hα', exists_cliffordHat_laguerreWaveletC_mul_dagger_eq hm l hα',
    integrable_norm_sq_cliffordHat_laguerreWaveletC_div hm hl hα⟩

/-- The constant of the general Parseval formula is the paper's `C_{l,m,α}` [BDeSS04, §5, p. 12]. -/
theorem cliffordHatAdmissibility_laguerreWaveletC (l : ℕ) (α : ℝ) :
    cliffordHatAdmissibility m (laguerreWaveletC m l α) = laguerreAdmissibility m l α := rfl

/-- **The CLCWT as an inverse Fourier integral**: for `α > −m`, Schwartz `f` and `a > 0`,
`F_{l,m,α}(a, b, s) = a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} (s 𝓕ψ_{l,m,α}(a s̄ξs) s̄)† 𝓕f(ξ) dξ`. -/
theorem laguerreCWT_eq_integral_cexp (hm : 0 < m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) (f : 𝓢(E, V)) {a : ℝ}
    (ha : 0 < a) (b : E) (s : Spin) :
    laguerreCWT m l α f a b s = (a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ) •
      ∫ ξ, Complex.exp (Complex.I * ⟪b, ξ⟫) • cliffordSpinHatSymbol m (laguerreWaveletC m l α) f a s ξ :=
  cliffordSpinWaveletTransform_eq_integral_cexp (integrable_laguerreWaveletC hm l hα) f ha b s

/-- **The Parseval formula of the CLCWT, unnormalized** [BDeSS04, §5, p. 12]: for `m ≥ 2`, `l ≥ 1`,
`α > −m/2` and Schwartz `f`, `g`,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F_{l,m,α}(a, b, s)† G_{l,m,α}(a, b, s) da/a^{m+1} dV(b) ds
= C_{l,m,α} ∫ f† g`. -/
theorem integral_integral_laguerreCWT_pairing (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ}
    (hα : -(m : ℝ) / 2 < α) (f g : 𝓢(E, V)) :
    ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (laguerreCWT m l α f a b s)
        (laguerreCWT m l α g a b s)) ∂spinHaar m =
      laguerreAdmissibility m l α • ∫ x, cliffordPairingC m (f x) (g x) :=
  integral_integral_cliffordSpinWaveletTransform_pairing_of_integrable hm
    (cliffordHatAdmissible_laguerreWaveletC hm hl hα) f g

/-- **The Parseval formula of the CLCWT** [BDeSS04, §5, p. 12]: for `m ≥ 2`, `l ≥ 1`, `α > −m/2` and
Schwartz `f`, `g`, `⟨f, g⟩ = [F_{l,m,α}, G_{l,m,α}]`, with
`[F, G] = C_{l,m,α}^{−1} ∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F(a, b, s)† G(a, b, s) da/a^{m+1} dV(b) ds` and
`C_{l,m,α} = ∫ 𝓕ψ (𝓕ψ)‾ dV(u)/|u|ᵐ`. -/
theorem cliffordSpinWaveletBracket_laguerreCWT (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ}
    (hα : -(m : ℝ) / 2 < α) (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (laguerreAdmissibility m l α) (laguerreCWT m l α f) (laguerreCWT m l α g) =
      ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_eq_of_integrable hm (cliffordHatAdmissible_laguerreWaveletC hm hl hα)
    (laguerreAdmissibility_pos hm hl hα).ne' f g

/-- **The CLCWT is an isometry** [BDeSS04, §5, p. 12]: for `m ≥ 2`, `l ≥ 1`, `α > −m/2` and a
Schwartz signal, `∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ |F_{l,m,α}(a, b, s)|² da/a^{m+1} dV(b) ds = C_{l,m,α} ∫ |f|²`. -/
theorem lintegral_norm_sq_laguerreCWT (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α)
    (f : 𝓢(E, V)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖laguerreCWT m l α f a b s‖ ^ 2))
        ∂spinHaar m =
      ENNReal.ofReal (laguerreAdmissibility m l α * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform_of_integrable hm (cliffordHatAdmissible_laguerreWaveletC hm hl hα) f

end CliffordAnalysis

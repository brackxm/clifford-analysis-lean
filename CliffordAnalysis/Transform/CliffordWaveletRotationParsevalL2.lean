/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordBesselParseval

/-!
# The Parseval formula of the Clifford wavelet transform with rotations for integrable wavelets

The Parseval formula of `Transform/CliffordWaveletRotationParseval.lean` [BS01, §4] for a mother
wavelet `ψ ∈ L¹(ℝᵐ)` instead of a Schwartz one, with the conditions in the source's Fourier transform
`ψ̂(u) = ∫ e^{−i⟨x, u⟩} ψ(x) dx` (`cliffordHat`):

(i) `ψ̂ ψ̂†` real valued, and (ii) `∫ |ψ̂(u)|²/|u|ᵐ du < ∞` (`CliffordHatAdmissible`).

For `m ≥ 2` and Schwartz signals `f`, `g`,

`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ (T_ψ f(a, b, s))† T_ψ g(a, b, s) da/a^{m+1} db ds = C_ψ ∫ f† g`,

`C_ψ = ∫ |ψ̂(u)|²/|u|ᵐ du` (`cliffordHatAdmissibility`).  This is the form needed by wavelets which are
not Schwartz functions, as the Clifford–Laguerre wavelets of [BDeSS04].

## The argument

Since `ψ ∈ L¹`, `ψ̂` is bounded and continuous, and for Schwartz `f`, by Fourier inversion and
Fubini, `⟨w, f⟩ = (2π)^{−m} ⟨ŵ, f̂⟩` for every integrable `w`
(`integral_cliffordPairingC_eq_cliffordHat`).  For the family `ψ^{a,b,s}` this gives
`T_ψ f(a, b, s) = a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} u_{a,s}(ξ) dξ` with
`u_{a,s}(ξ) = (s ψ̂(a s̄ξs) s̄)† f̂(ξ)` in `L¹ ∩ L²` (`cliffordSpinWaveletTransform_eq_integral_cexp`).
Plancherel for the inverse Fourier integral (`integral_cliffordPairingC_integral_cexp_smul`) and (i)
give, for every `a > 0`, `s ∈ Spin(m)`,
`a^{−(m+1)} ∫ (T_ψ f)† T_ψ g db = (2π)^{−m} ∫ k(s, a, ξ) f̂(ξ)† ĝ(ξ) dξ`,
`k(R, a, ξ) = a⁻¹ |ψ̂(a R⁻¹ ξ)|²` (`cliffordHatSpinKernel`); the rotation average of
`Axial/SpecialOrthogonalHaar.lean` and `(2π)^{−m} ∫ f̂† ĝ = ∫ f† g` finish the proof as in the
Schwartz case.

## Main results

* `integral_cliffordPairingC_eq_cliffordHat` — `∫ w† f = (2π)^{−m} ∫ ŵ† f̂`, `w ∈ L¹`, `f ∈ 𝓢`;
* `cliffordSpinWaveletTransform_eq_integral_cexp` — the transform as an inverse Fourier integral;
* `integral_cliffordSpinWaveletTransform_pairing_of_integrable` — the Parseval formula, `a` outside `b`;
* `integral_integral_cliffordSpinWaveletTransform_pairing_of_integrable` — in the source's order;
* `cliffordSpinWaveletBracket_eq_of_integrable` — `[F_ψ, G_ψ] = ⟨f, g⟩`;
* `lintegral_norm_sq_cliffordSpinWaveletTransform_of_integrable` — the isometry.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform Set
open scoped RealInnerProductSpace ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-! ## The Fourier transform of an integrable function -/

/-- `|ψ̂(u)| ≤ ∫ |ψ|`. -/
theorem norm_cliffordHat_le_integral_norm (ψ : E → V) (u : E) : ‖cliffordHat ψ u‖ ≤ ∫ x, ‖ψ x‖ := by
  rw [cliffordHat]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_smul, norm_cexp_neg_I_mul, one_mul]

/-- `ψ̂` is continuous for `ψ ∈ L¹`. -/
theorem continuous_cliffordHat_of_integrable {ψ : E → V} (hψ : Integrable ψ) : Continuous (cliffordHat ψ) := by
  have hc : ∀ x : E, Continuous fun u : E => Complex.exp (-(Complex.I * ⟪x, u⟫)) :=
    fun x => Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).neg
  refine continuous_of_dominated (bound := fun x => ‖ψ x‖) (fun u => ?_) (fun u => ?_) hψ.norm ?_
  · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).neg).aestronglyMeasurable).smul hψ.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by rw [norm_smul, norm_cexp_neg_I_mul, one_mul]
  · exact Filter.Eventually.of_forall fun x => (hc x).smul continuous_const

/-- **`∫ w† f = (2π)^{−m} ∫ ŵ† f̂`** for an integrable `w` and a Schwartz `f`. -/
theorem integral_cliffordPairingC_eq_cliffordHat {w : E → V} (hw : Integrable w) (f : 𝓢(E, V)) :
    ∫ x, cliffordPairingC m (w x) (f x) =
      (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m (cliffordHat w ξ) (cliffordHat f ξ) := by
  have hdw : AEStronglyMeasurable (fun x => cliffordDagger m (w x)) volume :=
    (cliffordDaggerCLE m).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hpt : ∀ x, cliffordPairingC m (w x) (f x) = (((2 * π) ^ m)⁻¹ : ℝ) •
      ∫ ξ, Complex.exp (Complex.I * ⟪ξ, x⟫) • (cliffordCoordMulL m) (cliffordDagger m (w x)) (cliffordHat f ξ) := by
    intro x
    have hfx : f x = (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪ξ, x⟫) • cliffordHat f ξ := by
      rw [integral_cexp_smul_cliffordHat, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [cliffordPairingC_apply, hfx]
    change (cliffordCoordMulL m) _ _ = _
    rw [ContinuousLinearMap.map_smul_of_tower,
      ← ((cliffordCoordMulL m) (cliffordDagger m (w x))).integral_comp_comm (integrable_cexp_smul_cliffordHat f x)]
    simp only [map_smul]
  have hint : Integrable (fun p : E × E => Complex.exp (Complex.I * ⟪p.2, p.1⟫) •
      (cliffordCoordMulL m) (cliffordDagger m (w p.1)) (cliffordHat f p.2)) ((volume : Measure E).prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : E × E => Complex.exp (Complex.I * ⟪p.2, p.1⟫) •
        (cliffordCoordMulL m) (cliffordDagger m (w p.1)) (cliffordHat f p.2)) ((volume : Measure E).prod volume) := by
      refine ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_snd.inner continuous_fst)))).aestronglyMeasurable).smul ?_
      have hc : Continuous fun q : V × V => cliffordCoordMulL m q.1 q.2 := (cliffordCoordMulL m).continuous₂
      exact hc.comp_aestronglyMeasurable (f := fun p : E × E => (cliffordDagger m (w p.1), cliffordHat f p.2))
        (hdw.comp_fst.prodMk (continuous_cliffordHat f).aestronglyMeasurable.comp_snd)
    refine Integrable.mono' ((hw.norm.mul_prod (integrable_cliffordHat f).norm).const_mul ‖cliffordCoordMulL m‖) hmeas
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
    calc ‖(cliffordCoordMulL m) (cliffordDagger m (w p.1)) (cliffordHat f p.2)‖
        ≤ ‖cliffordCoordMulL m‖ * ‖cliffordDagger m (w p.1)‖ * ‖cliffordHat f p.2‖ :=
          (cliffordCoordMulL m).le_opNorm₂ _ _
      _ = ‖cliffordCoordMulL m‖ * (‖w p.1‖ * ‖cliffordHat f p.2‖) := by rw [norm_cliffordDagger]; ring
  simp_rw [hpt]
  rw [integral_smul, integral_integral_swap hint]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hi : Integrable fun x => Complex.exp (Complex.I * ⟪ξ, x⟫) • cliffordDagger m (w x) :=
    Integrable.mono' hw.norm (((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable).smul hdw)
      (Filter.Eventually.of_forall fun x => by rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_cliffordDagger])
  have hdag : cliffordDagger m (cliffordHat w ξ) =
      ∫ x, Complex.exp (Complex.I * ⟪ξ, x⟫) • cliffordDagger m (w x) := by
    rw [cliffordHat, cliffordDagger_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [cliffordDagger_smul, ← Complex.exp_conj, real_inner_comm ξ x]
    congr 2
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  dsimp only
  rw [cliffordPairingC_apply, hdag]
  change _ = (cliffordCoordMulL m) (∫ x, _) (cliffordHat f ξ)
  rw [← ContinuousLinearMap.flip_apply, ← ((cliffordCoordMulL m).flip (cliffordHat f ξ)).integral_comp_comm hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_smul, ContinuousLinearMap.flip_apply]

/-- The family of an integrable wavelet is integrable. -/
theorem integrable_cliffordSpinWaveletFamily {ψ : E → V} (hψ : Integrable ψ) {a : ℝ} (ha : 0 < a) (b : E)
    (s : Spin) : Integrable (cliffordSpinWaveletFamily ψ a b s) := by
  have h1 : Integrable (cliffordSpinRotate s ψ) := by
    have h := memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hψ).comp_measurePreserving
      (spinSandwich s).symm.measurePreserving)
    exact (cliffordSpinConj s).integrable_comp h
  have h2 : Integrable fun x : E => cliffordSpinRotate s ψ (a⁻¹ • (x - b)) :=
    (h1.comp_smul (inv_ne_zero ha.ne')).comp_sub_right b
  exact h2.smul (a ^ (-(m : ℝ) / 2))

/-! ## The transform as an inverse Fourier integral -/

variable (m) in
/-- The symbol `u_{a,s}(ξ) = (s ψ̂(a s̄ξs) s̄)† f̂(ξ)` of the transform as an inverse Fourier integral
in `b`. -/
def cliffordSpinHatSymbol (ψ f : E → V) (a : ℝ) (s : Spin) (ξ : E) : V :=
  cliffordPairingC m (cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ))) (cliffordHat f ξ)

theorem cliffordPairingC_real_smul_left (r : ℝ) (x y : V) :
    cliffordPairingC m (r • x) y = r • cliffordPairingC m x y := by
  simpa using cliffordPairingC_real_smul r 1 x y

/-- **The transform as an inverse Fourier integral**: for `ψ ∈ L¹`, Schwartz `f` and `a > 0`,
`T_ψ f(a, b, s) = a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} (s ψ̂(a s̄ξs) s̄)† f̂(ξ) dξ`. -/
theorem cliffordSpinWaveletTransform_eq_integral_cexp {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V)) {a : ℝ}
    (ha : 0 < a) (b : E) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s = (a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ) •
      ∫ ξ, Complex.exp (Complex.I * ⟪b, ξ⟫) • cliffordSpinHatSymbol m ψ f a s ξ := by
  rw [cliffordSpinWaveletTransform_eq,
    integral_cliffordPairingC_eq_cliffordHat (integrable_cliffordSpinWaveletFamily hψ ha b s) f]
  have hpt : ∀ ξ, cliffordPairingC m (cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ) (cliffordHat f ξ) =
      (a ^ ((m : ℝ) / 2)) • (Complex.exp (Complex.I * ⟪b, ξ⟫) • cliffordSpinHatSymbol m ψ f a s ξ) := by
    intro ξ
    rw [(cliffordHat_cliffordSpinWaveletFamily ψ ha b s ξ).2.2.2, cliffordPairingC_smul_left,
      cliffordPairingC_real_smul_left, ← Complex.exp_conj, smul_comm, cliffordSpinHatSymbol, real_inner_comm b ξ]
    congr 3
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  simp_rw [hpt]
  rw [integral_smul, smul_smul]
  congr 1
  ring

/-- `|u_{a,s}(ξ)| ≤ 2ᵐ ‖ψ‖₁ |f̂(ξ)|`. -/
theorem norm_cliffordSpinHatSymbol_le (ψ f : E → V) (a : ℝ) (s : Spin) (ξ : E) :
    ‖cliffordSpinHatSymbol m ψ f a s ξ‖ ≤ (2 ^ m * ∫ x, ‖ψ x‖) * ‖cliffordHat f ξ‖ := by
  refine (norm_cliffordPairingC_le _ _).trans ?_
  rw [norm_cliffordSpinConj]
  have h := norm_cliffordHat_le_integral_norm ψ (a • (spinSandwich s).symm ξ)
  have h2 : (0 : ℝ) ≤ 2 ^ m := by positivity
  calc 2 ^ m * ‖cliffordHat ψ (a • (spinSandwich s).symm ξ)‖ * ‖cliffordHat f ξ‖
      ≤ 2 ^ m * (∫ x, ‖ψ x‖) * ‖cliffordHat f ξ‖ := by gcongr
    _ = _ := by ring

theorem continuous_cliffordSpinHatSymbol {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V)) (s : Spin) :
    Continuous fun p : ℝ × E => cliffordSpinHatSymbol m ψ f p.1 s p.2 := by
  have h1 : Continuous fun p : ℝ × E => cliffordSpinConj s (cliffordHat ψ (p.1 • (spinSandwich s).symm p.2)) :=
    (cliffordSpinConj s).continuous.comp ((continuous_cliffordHat_of_integrable hψ).comp
      (continuous_fst.smul ((spinSandwich s).symm.continuous.comp continuous_snd)))
  exact Continuous.comp (g := fun q : V × V => cliffordPairingC m q.1 q.2)
    (f := fun p : ℝ × E => (cliffordSpinConj s (cliffordHat ψ (p.1 • (spinSandwich s).symm p.2)), cliffordHat f p.2))
    continuous_cliffordPairingC (h1.prodMk ((continuous_cliffordHat f).comp continuous_snd))

theorem measurable_cliffordSpinHatSymbol {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V)) (a : ℝ) (s : Spin) :
    Measurable (cliffordSpinHatSymbol m ψ f a s) :=
  ((continuous_cliffordSpinHatSymbol hψ f s).comp (continuous_const.prodMk continuous_id)).measurable

theorem integrable_cliffordSpinHatSymbol {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V)) (a : ℝ) (s : Spin) :
    Integrable (cliffordSpinHatSymbol m ψ f a s) :=
  Integrable.mono' ((integrable_cliffordHat f).norm.const_mul _)
    (measurable_cliffordSpinHatSymbol hψ f a s).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_cliffordSpinHatSymbol_le ψ f a s))

theorem memLp_two_cliffordSpinHatSymbol {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V)) (a : ℝ) (s : Spin) :
    MemLp (cliffordSpinHatSymbol m ψ f a s) 2 :=
  (memLp_two_cliffordHat f).of_le_mul (measurable_cliffordSpinHatSymbol hψ f a s).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_cliffordSpinHatSymbol_le ψ f a s))

/-! ## Admissibility -/

/-- **The admissibility conditions** [BS01, §4] for an integrable mother wavelet, in the source's
Fourier transform: `ψ ∈ L¹`, (i) `ψ̂ ψ̂†` is real valued, (ii) `|ψ̂(u)|²/|u|ᵐ` is integrable. -/
structure CliffordHatAdmissible (ψ : E → V) : Prop where
  integrable : Integrable ψ
  real : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) = (r : ℂ) • cliffordC m 1
  integrable_div : Integrable fun u : E => ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m

variable (m) in
/-- **The admissibility constant** `C_ψ = ∫ |ψ̂(u)|²/|u|ᵐ du` in the source's Fourier transform. -/
def cliffordHatAdmissibility (ψ : E → V) : ℝ := ∫ u : E, ‖cliffordHat ψ u‖ ^ 2 / ‖u‖ ^ m

theorem cliffordHatAdmissibility_nonneg (ψ : E → V) : 0 ≤ cliffordHatAdmissibility m ψ :=
  integral_nonneg fun u => by positivity

/-- For a Schwartz wavelet the constant is `cliffordSpinAdmissibility`. -/
theorem cliffordHatAdmissibility_eq_cliffordSpinAdmissibility (ψ : 𝓢(E, V)) :
    cliffordHatAdmissibility m ψ = cliffordSpinAdmissibility m ψ :=
  (cliffordSpinAdmissibility_eq_cliffordHat ψ).symm

/-- A real `v v†` is `|v|²`. -/
theorem cliffordCoordMul_dagger_eq_norm_sq_smul {v : V}
    (h : ∃ r : ℝ, cliffordCoordMul v (cliffordDagger m v) = (r : ℂ) • cliffordC m 1) :
    cliffordCoordMul v (cliffordDagger m v) = ((‖v‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
  obtain ⟨r, hr⟩ := h
  have h := congrArg (fun w : V => w ∅) hr
  simp only [cliffordCoordMul_dagger_self_empty, PiLp.smul_apply, smul_eq_mul, cliffordC_one_empty,
    mul_one] at h
  rw [hr, ← h]

/-- **`u_{a,s}^f(ξ)† u_{a,s}^g(ξ) = |ψ̂(a s̄ξs)|² f̂(ξ)† ĝ(ξ)`** under (i). -/
theorem cliffordPairingC_cliffordSpinHatSymbol {ψ : E → V}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) =
      (r : ℂ) • cliffordC m 1) (f g : E → V) (a : ℝ) (s : Spin) (ξ : E) :
    cliffordPairingC m (cliffordSpinHatSymbol m ψ f a s ξ) (cliffordSpinHatSymbol m ψ g a s ξ) =
      ‖cliffordHat ψ (a • (spinSandwich s).symm ξ)‖ ^ 2 • cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ) := by
  set D := cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ))
  change cliffordPairingC m (cliffordCoordMul (cliffordDagger m D) (cliffordHat f ξ))
    (cliffordCoordMul (cliffordDagger m D) (cliffordHat g ξ)) = _
  rw [cliffordPairingC_mul_mul, cliffordDagger_cliffordDagger, cliffordDagger_cliffordSpinConj,
    cliffordCoordMul_cliffordSpinConj, cliffordCoordMul_dagger_eq_norm_sq_smul (hi _), map_smul, cliffordSpinConj_one,
    cliffordCoordMul_real_smul_one, ContinuousLinearMap.map_smul_of_tower]

/-- `|u_{a,s}^f(ξ)|² = |ψ̂(a s̄ξs)|² |f̂(ξ)|²` under (i). -/
theorem norm_sq_cliffordSpinHatSymbol {ψ : E → V}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) =
      (r : ℂ) • cliffordC m 1) (f : E → V) (a : ℝ) (s : Spin) (ξ : E) :
    ‖cliffordSpinHatSymbol m ψ f a s ξ‖ ^ 2 =
      ‖cliffordHat ψ (a • (spinSandwich s).symm ξ)‖ ^ 2 * ‖cliffordHat f ξ‖ ^ 2 := by
  have h := congrArg (fun w : V => w ∅) (cliffordPairingC_cliffordSpinHatSymbol hi f f a s ξ)
  simp only [cliffordPairingC_self_empty, PiLp.smul_apply, Complex.real_smul] at h
  exact_mod_cast h

/-! ## Plancherel in `b` -/

variable (m) in
/-- The inverse Fourier integral `a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} u_{a,s}(ξ) dξ`, equal to the transform
for `a > 0`. -/
def cliffordSpinHatTransform (ψ f : E → V) (a : ℝ) (b : E) (s : Spin) : V :=
  (a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪b, ξ⟫) • cliffordSpinHatSymbol m ψ f a s ξ

theorem cliffordSpinWaveletTransform_eq_cliffordSpinHatTransform {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) :
    cliffordSpinWaveletTransform ψ f a b s = cliffordSpinHatTransform m ψ f a b s :=
  cliffordSpinWaveletTransform_eq_integral_cexp hψ f ha b s

theorem stronglyMeasurable_cliffordSpinHatTransform {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V)) (s : Spin) :
    StronglyMeasurable fun p : ℝ × E => cliffordSpinHatTransform m ψ f p.1 p.2 s := by
  have he : Continuous fun q : (ℝ × E) × E => Complex.exp (Complex.I * ⟪q.1.2, q.2⟫) := by fun_prop
  have hs : Continuous fun q : (ℝ × E) × E => cliffordSpinHatSymbol m ψ f q.1.1 s q.2 :=
    Continuous.comp (g := fun p : ℝ × E => cliffordSpinHatSymbol m ψ f p.1 s p.2)
      (f := fun q : (ℝ × E) × E => (q.1.1, q.2)) (continuous_cliffordSpinHatSymbol hψ f s)
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hH : Continuous fun q : (ℝ × E) × E =>
      Complex.exp (Complex.I * ⟪q.1.2, q.2⟫) • cliffordSpinHatSymbol m ψ f q.1.1 s q.2 := he.smul hs
  have hI := hH.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E))
  have hc : Measurable fun p : ℝ × E => p.1 ^ ((m : ℝ) / 2) / (2 * π) ^ m :=
    (measurable_fst.pow_const _).div_const _
  unfold cliffordSpinHatTransform
  exact StronglyMeasurable.smul (f := fun p : ℝ × E => p.1 ^ ((m : ℝ) / 2) / (2 * π) ^ m)
    (g := fun p : ℝ × E => ∫ ξ, Complex.exp (Complex.I * ⟪p.2, ξ⟫) • cliffordSpinHatSymbol m ψ f p.1 s ξ)
    hc.stronglyMeasurable hI

/-- For `a > 0` the transform is square integrable in `b`. -/
theorem memLp_two_cliffordSpinWaveletTransform {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a)
    (s : Spin) : MemLp (fun b => cliffordSpinWaveletTransform ψ f a b s) 2 := by
  have h := (memLp_integral_cexp_smul (measurable_cliffordSpinHatSymbol hψ f a s)
    (integrable_cliffordSpinHatSymbol hψ f a s) (memLp_two_cliffordSpinHatSymbol hψ f a s)).1
  refine (h.const_smul (a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)).ae_eq (Filter.Eventually.of_forall fun b => ?_)
  show _ = cliffordSpinWaveletTransform ψ f a b s
  rw [cliffordSpinWaveletTransform_eq_integral_cexp hψ f ha]
  rfl

theorem cliffordHatSpinKernel_spinRotation (ψ : E → V) (s : Spin) (a : ℝ) (ξ : E) :
    cliffordHatSpinKernel ψ (spinRotation s) a ξ = a⁻¹ * ‖cliffordHat ψ (a • (spinSandwich s).symm ξ)‖ ^ 2 := rfl

theorem two_pi_pow_rpow_identity {a : ℝ} (ha : 0 < a) :
    (a ^ (m + 1))⁻¹ * (a ^ ((m : ℝ) / 2) / (2 * π) ^ m * (a ^ ((m : ℝ) / 2) / (2 * π) ^ m) * (2 * π) ^ m) =
      ((2 * π) ^ m)⁻¹ * a⁻¹ := by
  have hc : a ^ ((m : ℝ) / 2) * a ^ ((m : ℝ) / 2) = a ^ m := by
    rw [← Real.rpow_add ha, add_halves, Real.rpow_natCast]
  rw [div_mul_div_comm, hc, pow_succ]
  have : (0 : ℝ) < (2 * π) ^ m := by positivity
  field_simp

/-- **Plancherel in `b`** for an integrable wavelet: for `a > 0` and `s ∈ Spin(m)`,
`a^{−(m+1)} ∫ (T_ψ f(a, b, s))† T_ψ g(a, b, s) db = (2π)^{−m} ∫ k(s, a, ξ) f̂(ξ)† ĝ(ξ) dξ`. -/
theorem smul_integral_cliffordPairingC_cliffordSpinWaveletTransform_of_integrable {ψ : E → V}
    (hψ : CliffordHatAdmissible ψ) (f g : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (s : Spin) :
    ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m (cliffordSpinWaveletTransform ψ f a b s)
        (cliffordSpinWaveletTransform ψ g a b s) =
      (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordHatSpinKernel ψ (spinRotation s) a ξ •
        cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ) := by
  have h1 := hψ.integrable
  simp_rw [cliffordSpinWaveletTransform_eq_integral_cexp h1 f ha, cliffordSpinWaveletTransform_eq_integral_cexp h1 g ha,
    cliffordPairingC_real_smul]
  rw [integral_smul, integral_cliffordPairingC_integral_cexp_smul (measurable_cliffordSpinHatSymbol h1 f a s)
    (integrable_cliffordSpinHatSymbol h1 f a s) (memLp_two_cliffordSpinHatSymbol h1 f a s)
    (measurable_cliffordSpinHatSymbol h1 g a s) (integrable_cliffordSpinHatSymbol h1 g a s)
    (memLp_two_cliffordSpinHatSymbol h1 g a s)]
  simp_rw [cliffordPairingC_cliffordSpinHatSymbol hψ.real, cliffordHatSpinKernel_spinRotation, mul_smul]
  rw [integral_smul (a⁻¹ : ℝ)]
  simp only [smul_smul]
  congr 1
  linear_combination two_pi_pow_rpow_identity (m := m) ha

/-- **Plancherel in `b`, the norms**: `a^{−(m+1)} ∫ |T_ψ f(a, b, s)|² db = (2π)^{−m} ∫ k(s, a, ξ) |f̂(ξ)|² dξ`. -/
theorem mul_integral_norm_sq_cliffordSpinWaveletTransform_of_integrable {ψ : E → V} (hψ : CliffordHatAdmissible ψ)
    (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (s : Spin) :
    (a ^ (m + 1))⁻¹ * ∫ b, ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2 =
      ((2 * π) ^ m)⁻¹ * ∫ ξ, cliffordHatSpinKernel ψ (spinRotation s) a ξ * ‖cliffordHat f ξ‖ ^ 2 := by
  have h1 := hψ.integrable
  have hP := (memLp_integral_cexp_smul (measurable_cliffordSpinHatSymbol h1 f a s)
    (integrable_cliffordSpinHatSymbol h1 f a s) (memLp_two_cliffordSpinHatSymbol h1 f a s)).2
  have hn : ∀ b, ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2 =
      (a ^ ((m : ℝ) / 2) / (2 * π) ^ m * (a ^ ((m : ℝ) / 2) / (2 * π) ^ m)) *
        ‖∫ ξ, Complex.exp (Complex.I * ⟪b, ξ⟫) • cliffordSpinHatSymbol m ψ f a s ξ‖ ^ 2 := fun b => by
    rw [cliffordSpinWaveletTransform_eq_integral_cexp h1 f ha, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq]
  have hk : ∀ ξ, cliffordHatSpinKernel ψ (spinRotation s) a ξ * ‖cliffordHat f ξ‖ ^ 2 =
      a⁻¹ * ‖cliffordSpinHatSymbol m ψ f a s ξ‖ ^ 2 := fun ξ => by
    rw [norm_sq_cliffordSpinHatSymbol hψ.real, cliffordHatSpinKernel_spinRotation, mul_assoc]
  simp_rw [hn, hk]
  rw [integral_const_mul, hP, integral_const_mul]
  linear_combination (∫ ξ, ‖cliffordSpinHatSymbol m ψ f a s ξ‖ ^ 2) * two_pi_pow_rpow_identity (m := m) ha

/-! ## The kernel `k(R, a, ξ) = a⁻¹ |ψ̂(a R⁻¹ ξ)|²` -/

theorem measurable_cliffordHatSpinKernel_of_integrable {ψ : E → V} (hψ : Integrable ψ) :
    Measurable fun p : (SpecialOrthogonal m × ℝ) × E => cliffordHatSpinKernel ψ p.1.1 p.1.2 p.2 := by
  have h0 : Continuous fun p : (SpecialOrthogonal m × ℝ) × E => (p.1.1, p.2) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have h1 := continuous_rotationAct_symm.comp h0
  have h2 := (continuous_snd.comp continuous_fst).smul h1
  have h3 : Measurable fun p : (SpecialOrthogonal m × ℝ) × E => (p.1.2)⁻¹ := (measurable_snd.comp measurable_fst).inv
  have h4 : Measurable fun p : (SpecialOrthogonal m × ℝ) × E =>
      ‖cliffordHat ψ (p.1.2 • (rotationAct p.1.1).symm p.2)‖ ^ 2 :=
    (((continuous_cliffordHat_of_integrable hψ).comp h2).norm.pow 2).measurable
  exact h3.mul h4

theorem cliffordHatSpinKernel_nonneg (ψ : E → V) (R : SpecialOrthogonal m) {a : ℝ} (ha : 0 ≤ a) (ξ : E) :
    0 ≤ cliffordHatSpinKernel ψ R a ξ :=
  mul_nonneg (inv_nonneg.2 ha) (by positivity)

/-- **The rotation average of the kernel**: `∫_{SO(m)} ∫₀^∞ k(R, a, ξ) da dR = C_ψ`, `ξ ≠ 0`, `m ≥ 2`. -/
theorem lintegral_cliffordHatSpinKernel (hm : 2 ≤ m) {ψ : E → V} (hψ : CliffordHatAdmissible ψ) {ξ : E}
    (hξ : ξ ≠ 0) :
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ)) ∂rotationHaar m =
      ENNReal.ofReal (cliffordHatAdmissibility m ψ) := by
  have hmeas : Measurable fun u : E => ENNReal.ofReal (‖cliffordHat ψ u‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((continuous_cliffordHat_of_integrable hψ.integrable).norm.pow 2).measurable
  have h := lintegral_rotationHaar_Ioi hm hmeas hξ
  have hl : ∀ R : SpecialOrthogonal m, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) =
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * ENNReal.ofReal (‖cliffordHat ψ (a • (rotationAct R).symm ξ)‖ ^ 2) :=
    fun R => setLIntegral_congr_fun measurableSet_Ioi fun a ha =>
      ENNReal.ofReal_mul (inv_nonneg.2 (le_of_lt ha))
  simp_rw [hl]
  rw [h, cliffordHatAdmissibility, ofReal_integral_eq_lintegral_ofReal hψ.integrable_div
    (Filter.Eventually.of_forall fun u => by positivity)]
  refine lintegral_congr fun u => ?_
  rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

/-- **The weighted rotation average**: `∫_{SO(m)} ∫₀^∞ ∫ k(R, a, ξ) w(ξ) dξ da dR = C_ψ ∫ w`. -/
theorem lintegral_cliffordHatSpinKernel_mul (hm : 2 ≤ m) {ψ : E → V} (hψ : CliffordHatAdmissible ψ)
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) * w ξ) ∂rotationHaar m =
      ENNReal.ofReal (cliffordHatAdmissibility m ψ) * ∫⁻ ξ, w ξ := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hk := measurable_cliffordHatSpinKernel_of_integrable hψ.integrable
  have hF : Measurable fun p : (SpecialOrthogonal m × ℝ) × E =>
      ENNReal.ofReal (cliffordHatSpinKernel ψ p.1.1 p.1.2 p.2) * w p.2 :=
    (ENNReal.measurable_ofReal.comp hk).mul (hw.comp measurable_snd)
  have h1 : ∀ R : SpecialOrthogonal m, ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) * w ξ =
      ∫⁻ ξ, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) * w ξ := fun R =>
    lintegral_lintegral_swap ((hF.comp (measurable_const.prodMk measurable_fst |>.prodMk measurable_snd)).aemeasurable)
  simp_rw [h1]
  have hG : Measurable fun q : SpecialOrthogonal m × E =>
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ q.1 a q.2) * w q.2 :=
    (hF.comp ((measurable_fst.comp measurable_fst |>.prodMk measurable_snd) |>.prodMk
      (measurable_snd.comp measurable_fst))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hG.aemeasurable]
  rw [← lintegral_const_mul _ hw]
  refine lintegral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
  have h2 : ∀ R : SpecialOrthogonal m, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) * w ξ =
      (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ)) * w ξ := fun R =>
    lintegral_mul_const _ ((ENNReal.measurable_ofReal.comp hk).comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  simp_rw [h2]
  have hM : Measurable fun R : SpecialOrthogonal m =>
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) := by
    have h3 : Measurable fun q : SpecialOrthogonal m × ℝ => ENNReal.ofReal (cliffordHatSpinKernel ψ q.1 q.2 ξ) :=
      (ENNReal.measurable_ofReal.comp hk).comp ((measurable_fst.prodMk measurable_snd).prodMk measurable_const)
    exact h3.lintegral_prod_right'
  rw [lintegral_mul_const _ hM, lintegral_cliffordHatSpinKernel hm hψ hξ]

/-! ## The triple integral over `SO(m) × (0, ∞) × ℝᵐ` -/

theorem continuous_cliffordPairingC_cliffordHat (f g : 𝓢(E, V)) :
    Continuous fun ξ : E => cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ) :=
  Continuous.comp (g := fun p : V × V => cliffordPairingC m p.1 p.2) (f := fun ξ => (cliffordHat f ξ, cliffordHat g ξ))
    continuous_cliffordPairingC ((continuous_cliffordHat f).prodMk (continuous_cliffordHat g))

/-- **`k f̂† ĝ` is integrable on `SO(m) × (0, ∞) × ℝᵐ`**, `m ≥ 2`. -/
theorem integrable_cliffordHatSpinKernel_smul (hm : 2 ≤ m) {ψ : E → V} (hψ : CliffordHatAdmissible ψ)
    (f g : 𝓢(E, V)) :
    Integrable (fun p : (SpecialOrthogonal m × ℝ) × E =>
      cliffordHatSpinKernel ψ p.1.1 p.1.2 p.2 • cliffordPairingC m (cliffordHat f p.2) (cliffordHat g p.2))
      ((rotationScaleMeasure m).prod volume) := by
  have hk := measurable_cliffordHatSpinKernel_of_integrable hψ.integrable
  have hP := continuous_cliffordPairingC_cliffordHat f g
  have hF : Measurable fun p : (SpecialOrthogonal m × ℝ) × E =>
      ENNReal.ofReal (cliffordHatSpinKernel ψ p.1.1 p.1.2 p.2) *
        ‖cliffordPairingC m (cliffordHat f p.2) (cliffordHat g p.2)‖ₑ :=
    (ENNReal.measurable_ofReal.comp hk).mul (hP.comp continuous_snd).eNorm.measurable
  have hpos : ∀ᵐ p ∂(rotationScaleMeasure m).prod (volume : Measure E), 0 < p.1.2 :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := rotationScaleMeasure m)
      (ν := (volume : Measure E))) ae_rotationScaleMeasure_pos
  have hae : ∀ᵐ p ∂(rotationScaleMeasure m).prod volume,
      ‖cliffordHatSpinKernel ψ p.1.1 p.1.2 p.2 • cliffordPairingC m (cliffordHat f p.2) (cliffordHat g p.2)‖ₑ =
        ENNReal.ofReal (cliffordHatSpinKernel ψ p.1.1 p.1.2 p.2) *
          ‖cliffordPairingC m (cliffordHat f p.2) (cliffordHat g p.2)‖ₑ := by
    filter_upwards [hpos] with p hp
    rw [eNorm_smul, Real.eNorm_eq_ofReal (cliffordHatSpinKernel_nonneg ψ _ hp.le _)]
  have hfin : ∫⁻ p, ‖cliffordHatSpinKernel ψ p.1.1 p.1.2 p.2 •
      cliffordPairingC m (cliffordHat f p.2) (cliffordHat g p.2)‖ₑ ∂(rotationScaleMeasure m).prod volume < ∞ := by
    rw [lintegral_congr_ae hae, lintegral_prod _ hF.aemeasurable, rotationScaleMeasure,
      lintegral_prod _ hF.lintegral_prod_right'.aemeasurable,
      lintegral_cliffordHatSpinKernel_mul hm hψ (hP.eNorm.measurable)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (integrable_cliffordPairingC_of_memLp (memLp_two_cliffordHat f) (memLp_two_cliffordHat g)).2
  exact ⟨(hk.stronglyMeasurable.smul (hP.comp continuous_snd).stronglyMeasurable).aestronglyMeasurable, hfin⟩

/-- **The triple integral**: `∫_{SO(m)} ∫₀^∞ ∫ k(R, a, ξ) f̂† ĝ dξ da dR = C_ψ ∫ f̂† ĝ`, `m ≥ 2`. -/
theorem integral_cliffordHatSpinKernel_smul (hm : 2 ≤ m) {ψ : E → V} (hψ : CliffordHatAdmissible ψ)
    (f g : 𝓢(E, V)) :
    ∫ R, (∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordHatSpinKernel ψ R a ξ •
        cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ)) ∂rotationHaar m =
      cliffordHatAdmissibility m ψ • ∫ ξ, cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hQ := integrable_cliffordHatSpinKernel_smul hm hψ f g
  have h1 := integral_prod (fun q : SpecialOrthogonal m × ℝ =>
    ∫ ξ, cliffordHatSpinKernel ψ q.1 q.2 ξ • cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ))
    hQ.integral_prod_left
  rw [← h1]
  rw [show (rotationHaar m).prod (volume.restrict (Ioi (0 : ℝ))) = rotationScaleMeasure m from rfl,
    integral_integral_swap hQ, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
  rw [integral_smul_const]
  congr 1
  have hk := measurable_cliffordHatSpinKernel_of_integrable hψ.integrable
  have hkm : Measurable fun q : SpecialOrthogonal m × ℝ => cliffordHatSpinKernel ψ q.1 q.2 ξ :=
    hk.comp (measurable_id.prodMk measurable_const)
  have hnn : ∀ᵐ q ∂rotationScaleMeasure m, 0 ≤ cliffordHatSpinKernel ψ q.1 q.2 ξ :=
    ae_rotationScaleMeasure_pos.mono fun q hq => cliffordHatSpinKernel_nonneg ψ _ hq.le ξ
  rw [integral_eq_lintegral_of_nonneg_ae hnn hkm.aestronglyMeasurable,
    lintegral_prod (fun q : SpecialOrthogonal m × ℝ => ENNReal.ofReal (cliffordHatSpinKernel ψ q.1 q.2 ξ))
      (ENNReal.measurable_ofReal.comp hkm).aemeasurable, lintegral_cliffordHatSpinKernel hm hψ hξ,
    ENNReal.toReal_ofReal (cliffordHatAdmissibility_nonneg ψ)]

/-! ## The Parseval formula -/

/-- **The Parseval formula** for an integrable wavelet, `a` outside `b`: for `m ≥ 2` and Schwartz `f`,
`g`, `∫_{Spin(m)} ∫₀^∞ (∫ (T_ψ f)† T_ψ g db) da/a^{m+1} ds = C_ψ ∫ f† g`. -/
theorem integral_cliffordSpinWaveletTransform_pairing_of_integrable (hm : 2 ≤ m) {ψ : E → V}
    (hψ : CliffordHatAdmissible ψ) (f g : 𝓢(E, V)) :
    ∫ s, (∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m (cliffordSpinWaveletTransform ψ f a b s)
        (cliffordSpinWaveletTransform ψ g a b s)) ∂spinHaar m =
      cliffordHatAdmissibility m ψ • ∫ x, cliffordPairingC m (f x) (g x) := by
  have h1 : ∀ s : Spin, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • ∫ b, cliffordPairingC m
      (cliffordSpinWaveletTransform ψ f a b s) (cliffordSpinWaveletTransform ψ g a b s) =
        (((2 * π) ^ m)⁻¹ : ℝ) • ∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordHatSpinKernel ψ (spinRotation s) a ξ •
          cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ) := fun s => by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun a ha =>
      smul_integral_cliffordPairingC_cliffordSpinWaveletTransform_of_integrable hψ f g ha s
  simp_rw [h1]
  rw [integral_smul]
  have hG : AEStronglyMeasurable (fun R : SpecialOrthogonal m =>
      ∫ a in Ioi (0 : ℝ), ∫ ξ, cliffordHatSpinKernel ψ R a ξ •
        cliffordPairingC m (cliffordHat f ξ) (cliffordHat g ξ)) (rotationHaar m) :=
    (integrable_cliffordHatSpinKernel_smul hm hψ f g).integral_prod_left.aestronglyMeasurable.integral_prod_right'
  rw [integral_spinHaar_comp hG, integral_cliffordHatSpinKernel_smul hm hψ f g, smul_comm,
    integral_cliffordPairingC_cliffordHat]

/-- `k |f̂|²` is integrable in `ξ`, `a > 0`. -/
theorem integrable_cliffordHatSpinKernel_mul_norm_sq {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V))
    (R : SpecialOrthogonal m) {a : ℝ} (ha : 0 < a) :
    Integrable fun ξ => cliffordHatSpinKernel ψ R a ξ * ‖cliffordHat f ξ‖ ^ 2 := by
  have hL : Integrable (fun ξ : E => ‖cliffordHat f ξ‖ ^ 2) :=
    (memLp_two_cliffordHat f).integrable_norm_pow two_ne_zero
  refine (hL.const_mul (a⁻¹ * (∫ x, ‖ψ x‖) ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (((measurable_cliffordHatSpinKernel_of_integrable hψ).comp ((measurable_const.prodMk measurable_const).prodMk
      measurable_id)).mul ((continuous_cliffordHat f).norm.pow 2).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cliffordHatSpinKernel_nonneg ψ R ha.le ξ) (by positivity)),
      cliffordHatSpinKernel]
    have hb := norm_cliffordHat_le_integral_norm ψ (a • (rotationAct R).symm ξ)
    have ha0 : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
    gcongr

/-- **The `(a, b)`-norm of the transform for one rotation**:
`∫₀^∞ ∫ a^{−(m+1)} |T_ψ f(a, b, s)|² db da = ∫₀^∞ ∫ k(s, a, ξ) (2π)^{−m} |f̂(ξ)|² dξ da`. -/
theorem lintegral_lintegral_norm_sq_cliffordSpinWaveletTransform_of_integrable {ψ : E → V}
    (hψ : CliffordHatAdmissible ψ) (f : 𝓢(E, V)) (s : Spin) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordHatSpinKernel ψ (spinRotation s) a ξ) *
        ENNReal.ofReal (((2 * π) ^ m)⁻¹ * ‖cliffordHat f ξ‖ ^ 2) := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have ha' : (0 : ℝ) < a := ha
  have hI : Integrable fun b => (a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2 :=
    ((memLp_two_cliffordSpinWaveletTransform hψ.integrable f ha' s).integrable_norm_pow two_ne_zero).const_mul _
  have hJ : Integrable fun ξ => ((2 * π) ^ m)⁻¹ *
      (cliffordHatSpinKernel ψ (spinRotation s) a ξ * ‖cliffordHat f ξ‖ ^ 2) :=
    (integrable_cliffordHatSpinKernel_mul_norm_sq hψ.integrable f _ ha').const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun b => by positivity),
    integral_const_mul, mul_integral_norm_sq_cliffordSpinWaveletTransform_of_integrable hψ f ha' s,
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hJ (Filter.Eventually.of_forall fun ξ =>
      mul_nonneg (by positivity) (mul_nonneg (cliffordHatSpinKernel_nonneg ψ _ ha'.le ξ) (by positivity)))]
  refine lintegral_congr fun ξ => ?_
  rw [mul_left_comm, ENNReal.ofReal_mul (cliffordHatSpinKernel_nonneg ψ _ ha'.le ξ)]

theorem measurable_lintegral_cliffordHatSpinKernel_mul {ψ : E → V} (hψ : Integrable ψ) {w : E → ℝ≥0∞}
    (hw : Measurable w) :
    Measurable fun R : SpecialOrthogonal m => ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ,
      ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) * w ξ := by
  have hF : Measurable fun p : (SpecialOrthogonal m × ℝ) × E =>
      ENNReal.ofReal (cliffordHatSpinKernel ψ p.1.1 p.1.2 p.2) * w p.2 :=
    (ENNReal.measurable_ofReal.comp (measurable_cliffordHatSpinKernel_of_integrable hψ)).mul (hw.comp measurable_snd)
  exact hF.lintegral_prod_right'.lintegral_prod_right'

theorem measurable_ofReal_inv_mul_norm_sq_cliffordHat (f : 𝓢(E, V)) :
    Measurable fun ξ : E => ENNReal.ofReal (((2 * π) ^ m)⁻¹ * ‖cliffordHat f ξ‖ ^ 2) :=
  ENNReal.measurable_ofReal.comp (((continuous_cliffordHat f).norm.pow 2).measurable.const_mul _)

theorem lintegral_ofReal_inv_mul_norm_sq_cliffordHat (f : 𝓢(E, V)) :
    ∫⁻ ξ : E, ENNReal.ofReal (((2 * π) ^ m)⁻¹ * ‖cliffordHat f ξ‖ ^ 2) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (((memLp_two_cliffordHat f).integrable_norm_pow two_ne_zero).const_mul _)
    (Filter.Eventually.of_forall fun ξ => by positivity), integral_const_mul, integral_norm_sq_cliffordHat,
    inv_mul_cancel_left₀ (by positivity)]

/-- `∫₀^∞ ∫ … db da = ∫ ∫₀^∞ … da db` for the norms of the transform. -/
theorem lintegral_lintegral_swap_norm_sq_cliffordSpinWaveletTransform {ψ : E → V} (hψ : Integrable ψ)
    (f : 𝓢(E, V)) (s : Spin) :
    ∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) := by
  have hT := stronglyMeasurable_cliffordSpinHatTransform hψ f s
  have h1 : ∀ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) =
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinHatTransform m ψ f a b s‖ ^ 2) := fun b =>
    setLIntegral_congr_fun measurableSet_Ioi fun a ha => by
      rw [cliffordSpinWaveletTransform_eq_cliffordSpinHatTransform hψ f ha]
  have h2 : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b, ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinHatTransform m ψ f a b s‖ ^ 2) :=
    setLIntegral_congr_fun measurableSet_Ioi fun a ha => lintegral_congr fun b => by
      rw [cliffordSpinWaveletTransform_eq_cliffordSpinHatTransform hψ f ha]
  have hM : Measurable fun p : E × ℝ => ENNReal.ofReal ((p.2 ^ (m + 1))⁻¹ *
      ‖cliffordSpinHatTransform m ψ f p.2 p.1 s‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (((measurable_snd.pow_const _).inv).mul
      ((hT.measurable.comp measurable_swap).norm.pow_const 2))
  simp_rw [h1]
  rw [h2]
  exact lintegral_lintegral_swap hM.aemeasurable

/-- **The isometry** for an integrable wavelet: for `m ≥ 2` and a Schwartz signal,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ |T_ψ f(a, b, s)|² da/a^{m+1} db ds = C_ψ ∫ |f|²`. -/
theorem lintegral_norm_sq_cliffordSpinWaveletTransform_of_integrable (hm : 2 ≤ m) {ψ : E → V}
    (hψ : CliffordHatAdmissible ψ) (f : 𝓢(E, V)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordHatAdmissibility m ψ * ∫ x, ‖f x‖ ^ 2) := by
  simp_rw [lintegral_lintegral_swap_norm_sq_cliffordSpinWaveletTransform hψ.integrable f,
    lintegral_lintegral_norm_sq_cliffordSpinWaveletTransform_of_integrable hψ f]
  rw [lintegral_spinHaar_comp (measurable_lintegral_cliffordHatSpinKernel_mul hψ.integrable
      (measurable_ofReal_inv_mul_norm_sq_cliffordHat f)),
    lintegral_cliffordHatSpinKernel_mul hm hψ (measurable_ofReal_inv_mul_norm_sq_cliffordHat f),
    lintegral_ofReal_inv_mul_norm_sq_cliffordHat, ← ENNReal.ofReal_mul (cliffordHatAdmissibility_nonneg ψ)]

/-- For almost every rotation the `(a, b)`-norm of the transform is finite. -/
theorem ae_lintegral_norm_sq_cliffordSpinWaveletTransform_lt_top_of_integrable (hm : 2 ≤ m) {ψ : E → V}
    (hψ : CliffordHatAdmissible ψ) (f : 𝓢(E, V)) :
    ∀ᵐ s ∂spinHaar m, ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b,
      ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) < ∞ := by
  have hw := measurable_ofReal_inv_mul_norm_sq_cliffordHat f
  have hN := measurable_lintegral_cliffordHatSpinKernel_mul hψ.integrable hw
  have htot : ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (cliffordHatSpinKernel ψ R a ξ) *
      ENNReal.ofReal (((2 * π) ^ m)⁻¹ * ‖cliffordHat f ξ‖ ^ 2)) ∂rotationHaar m ≠ ∞ := by
    rw [lintegral_cliffordHatSpinKernel_mul hm hψ hw, lintegral_ofReal_inv_mul_norm_sq_cliffordHat]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h := ae_lt_top hN htot
  rw [← map_spinRotation_spinHaar] at h
  filter_upwards [ae_of_ae_map measurable_spinRotation.aemeasurable h] with s hs
  rw [lintegral_lintegral_norm_sq_cliffordSpinWaveletTransform_of_integrable hψ f s]
  exact hs

theorem aestronglyMeasurable_cliffordSpinWaveletTransform {ψ : E → V} (hψ : Integrable ψ) (f : 𝓢(E, V))
    (s : Spin) :
    AEStronglyMeasurable (fun p : ℝ × E => cliffordSpinWaveletTransform ψ f p.1 p.2 s)
      ((volume.restrict (Ioi 0)).prod volume) := by
  refine (stronglyMeasurable_cliffordSpinHatTransform hψ f s).aestronglyMeasurable.congr ?_
  filter_upwards [ae_pos_fst] with p hp
  exact (cliffordSpinWaveletTransform_eq_cliffordSpinHatTransform hψ f hp p.2 s).symm

/-- For a rotation with finite `(a, b)`-norm, `a^{−(m+1)} |T_ψ f(·, ·, s)|²` is integrable. -/
theorem integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform_of_integrable {ψ : E → V} (hψ : Integrable ψ)
    {f : 𝓢(E, V)} {s : Spin}
    (h : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b,
      ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f a b s‖ ^ 2) < ∞) :
    Integrable (fun p : ℝ × E => (p.1 ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f p.1 p.2 s‖ ^ 2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hM : AEStronglyMeasurable (fun p : ℝ × E => (p.1 ^ (m + 1))⁻¹ *
      ‖cliffordSpinWaveletTransform ψ f p.1 p.2 s‖ ^ 2) ((volume.restrict (Ioi 0)).prod volume) :=
    ((measurable_fst.pow_const _).inv.aestronglyMeasurable).mul
      ((aestronglyMeasurable_cliffordSpinWaveletTransform hψ f s).norm.pow 2)
  have hae : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E),
      ‖(p.1 ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f p.1 p.2 s‖ ^ 2‖ₑ =
        ENNReal.ofReal ((p.1 ^ (m + 1))⁻¹ * ‖cliffordSpinWaveletTransform ψ f p.1 p.2 s‖ ^ 2) := by
    filter_upwards [ae_pos_fst] with p hp
    exact Real.eNorm_eq_ofReal (by positivity)
  refine ⟨hM, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae hae, lintegral_prod _ hM.aemeasurable.ennreal_ofReal]
  exact h

/-- `a^{−(m+1)} F† G` is integrable when `a^{−(m+1)} |F|²` and `a^{−(m+1)} |G|²` are. -/
theorem integrable_smul_cliffordPairingC_of_aestronglyMeasurable {μ : Measure (ℝ × E)} {F G : ℝ × E → V}
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) (hpos : ∀ᵐ p ∂μ, 0 < p.1)
    (hf : Integrable (fun p => (p.1 ^ (m + 1))⁻¹ * ‖F p‖ ^ 2) μ)
    (hg : Integrable (fun p => (p.1 ^ (m + 1))⁻¹ * ‖G p‖ ^ 2) μ) :
    Integrable (fun p => ((p.1 ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (F p) (G p)) μ := by
  refine ((hf.add hg).const_mul (2 ^ m)).mono' ?_ (hpos.mono fun p hp => ?_)
  · have h1 : AEStronglyMeasurable (fun p : ℝ × E => ((p.1 ^ (m + 1))⁻¹ : ℝ)) μ :=
      (measurable_fst.pow_const _).inv.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p => cliffordPairingC m (F p) (G p)) μ :=
      continuous_cliffordPairingC.comp_aestronglyMeasurable (f := fun p => (F p, G p)) (hF.prodMk hG)
    exact h1.smul h2
  · show ‖((p.1 ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (F p) (G p)‖ ≤
      2 ^ m * ((p.1 ^ (m + 1))⁻¹ * ‖F p‖ ^ 2 + (p.1 ^ (m + 1))⁻¹ * ‖G p‖ ^ 2)
    have h0 : 0 ≤ (p.1 ^ (m + 1))⁻¹ := inv_nonneg.2 (pow_nonneg hp.le _)
    have h1 := norm_cliffordPairingC_le (F p) (G p)
    have hxy : ‖F p‖ * ‖G p‖ ≤ ‖F p‖ ^ 2 + ‖G p‖ ^ 2 := by nlinarith [norm_nonneg (F p), norm_nonneg (G p)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    calc (p.1 ^ (m + 1))⁻¹ * ‖cliffordPairingC m (F p) (G p)‖
        ≤ (p.1 ^ (m + 1))⁻¹ * (2 ^ m * ‖F p‖ * ‖G p‖) := mul_le_mul_of_nonneg_left h1 h0
      _ = 2 ^ m * ((p.1 ^ (m + 1))⁻¹ * (‖F p‖ * ‖G p‖)) := by ring
      _ ≤ 2 ^ m * ((p.1 ^ (m + 1))⁻¹ * (‖F p‖ ^ 2 + ‖G p‖ ^ 2)) := by gcongr
      _ = _ := by ring

/-- **The Parseval formula in the source's order** for an integrable wavelet: for `m ≥ 2` and
Schwartz `f`, `g`,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ (T_ψ f(a, b, s))† T_ψ g(a, b, s) da/a^{m+1} db ds = C_ψ ∫ f† g`. -/
theorem integral_integral_cliffordSpinWaveletTransform_pairing_of_integrable (hm : 2 ≤ m) {ψ : E → V}
    (hψ : CliffordHatAdmissible ψ) (f g : 𝓢(E, V)) :
    ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (cliffordSpinWaveletTransform ψ f a b s)
        (cliffordSpinWaveletTransform ψ g a b s)) ∂spinHaar m =
      cliffordHatAdmissibility m ψ • ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [← integral_cliffordSpinWaveletTransform_pairing_of_integrable hm hψ f g]
  refine integral_congr_ae ?_
  filter_upwards [ae_lintegral_norm_sq_cliffordSpinWaveletTransform_lt_top_of_integrable hm hψ f,
    ae_lintegral_norm_sq_cliffordSpinWaveletTransform_lt_top_of_integrable hm hψ g] with s hsf hsg
  have hF := integrable_smul_cliffordPairingC_of_aestronglyMeasurable
    (aestronglyMeasurable_cliffordSpinWaveletTransform hψ.integrable f s)
    (aestronglyMeasurable_cliffordSpinWaveletTransform hψ.integrable g s) ae_pos_fst
    (integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform_of_integrable hψ.integrable hsf)
    (integrable_inv_mul_norm_sq_cliffordSpinWaveletTransform_of_integrable hψ.integrable hsg)
  have h := integral_integral_swap (f := fun (a : ℝ) (b : E) => ((a ^ (m + 1))⁻¹ : ℝ) •
    cliffordPairingC m (cliffordSpinWaveletTransform ψ f a b s) (cliffordSpinWaveletTransform ψ g a b s)) hF
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  rw [integral_smul]

/-- **The Parseval formula** `[F_ψ, G_ψ] = ⟨f, g⟩` for an integrable wavelet, `m ≥ 2`, `C_ψ ≠ 0`. -/
theorem cliffordSpinWaveletBracket_eq_of_integrable (hm : 2 ≤ m) {ψ : E → V} (hψ : CliffordHatAdmissible ψ)
    (hC : cliffordHatAdmissibility m ψ ≠ 0) (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (cliffordHatAdmissibility m ψ) (cliffordSpinWaveletTransform ψ f)
      (cliffordSpinWaveletTransform ψ g) = ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [cliffordSpinWaveletBracket, integral_integral_cliffordSpinWaveletTransform_pairing_of_integrable hm hψ f g,
    smul_smul, inv_mul_cancel₀ hC, one_smul]

end CliffordAnalysis

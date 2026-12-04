/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteCombinedCWT
public import CliffordAnalysis.Transform.GeneralizedCliffordHermiteTransformSystem
public import ClassicalAnalysis.Calculus.ParametricSmoothTranslate

/-!
# The phase wavelets `Ψ_n^{a,b,c} = e^{inc} ψ_n^{a,b}` and their transform

The new continuous wavelet transforms of [BSch, §3.3].  For a mother wavelet `ψ ∈ 𝓢(ℝᵐ; ℂ_m)` and
`n ∈ ℕ`, the phase wavelets `Ψ^{a,b,c}(x) = e^{inc} ψ^{a,b}(x)`, `c ∈ [0, 2π[`
(`cliffordPhaseWavelet`), and the transform `𝒯 f(a, b, c) = ∫ (Ψ^{a,b,c})† f = e^{−inc} T_ψ f(a, b)`
(`cliffordPhaseTransform`, `cliffordPhaseTransform_eq`):

* `cliffordPhaseBracket_eq` — **the Parseval formula** `{𝒯 f, 𝒯 g} = ⟨f, g⟩` for the inner product
  `{F, G} = (2π)^{−1} ∫₀^{2π} [F(·, ·, c), G(·, ·, c)] dc`;
* `cliffordPhaseL2`, `isClosed_range_cliffordPhaseL2` — the isometry of `L²(ℝᵐ; ℂ_m)` into
  `L²([0, 2π[ × ℝ₊ × ℝᵐ, (2π)^{−1} C^{−1} a^{−(m+1)})` and its closed image;
* `cliffordPhaseKernel_eq`, `cliffordPhaseTransform_eq_cliffordPhaseBracket_kernel` — the reproducing
  kernel `𝒦(a, b, c; ã, b̃, c̃) = e^{in(c − c̃)} K(a, b; ã, b̃)` and the reproducing property;
  `not_forall_cliffordPhaseReproducing_printed` — the kernel `e^{in(c̃ − c)} K` does not reproduce;
* `cliffordPhaseTransform_reconstruction` — the inversion formula, weakly.

For the Clifford–Hermite wavelets: `Ψ_n^{√(2t),b,c}` solves the wavelet equation
`(∂_t − Δ_b + (i/(2t)) ∂_c − m/(4t)) Ψ = 0` (`hasDerivAt_cliffordHermitePhaseWavelet`), and
`e^{n x₀} ψ_n^{√(2t),b}` the real form `(∂_t − Δ_b) Φ = (1/(4t))(m + 2∂_{x₀}) Φ`; their transforms
`𝓕_n(√(2t), b, c) = e^{−inc} F_n(√(2t), b)` of signals with values in `ℝ_{0,m}` and integrable
coordinates solve `(∂_t − Δ_b − (i/(2t)) ∂_c − m/(4t)) 𝓕 = 0`
(`hasDerivAt_cliffordHermitePhaseRealTransform`), not the wavelet equation
(`not_forall_hasDerivAt_cliffordHermitePhaseRealTransform_printed`); the transform is `C^∞` in `b`
(`cliffordSmooth_genCliffordHermiteSpinTransform`), so `Δ_b F_n = −a^{−2} F_{n+2}`.  The combined
wavelet `Ψ^{a,b,c} = ∑_{n ≥ 1} Ψ_n^{a,b,c}/n!` is `a^{−m/2} [G₀(e^{ic}, ·) − G₀(0, ·)]` at
`(x − b)/a` (`hasSum_cliffordHermiteCombinedPhaseWavelet`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology SchwartzMap FourierTransform
open scoped ENNReal Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "Cl" => EuclideanCliffordAlgebra m

/-! ## Unimodular phases -/

theorem natCast_mul_ofReal_mul_I (n : ℕ) (c : ℝ) : (n : ℂ) * c * Complex.I = ((n * c : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

/-- `(e^{inc})‾ = e^{−inc}`. -/
theorem conj_exp_nat_mul_I (n : ℕ) (c : ℝ) :
    (starRingEnd ℂ) (Complex.exp (n * c * Complex.I)) = Complex.exp (-(n * c * Complex.I)) := by
  rw [natCast_mul_ofReal_mul_I, conj_exp_mul_I]

/-- `(e^{−inc})‾ e^{−inc} = 1`. -/
theorem conj_exp_neg_mul_self (n : ℕ) (c : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(n * c * Complex.I))) * Complex.exp (-(n * c * Complex.I)) = 1 := by
  rw [show -((n : ℂ) * c * Complex.I) = ((-(n * c) : ℝ) : ℂ) * Complex.I by push_cast; ring, conj_exp_mul_I,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- `∫₀^{2π} e^{ikc} dc = 0` for an integer `k ≠ 0`. -/
theorem intervalIntegral_exp_int_mul_I {k : ℤ} (hk : k ≠ 0) :
    ∫ c in (0 : ℝ)..(2 * π), Complex.exp (k * Complex.I * c) = 0 := by
  have hkI : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  rw [integral_exp_mul_complex hkI]
  have h2 : Complex.exp ((k : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show (k : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h2]
  simp

/-! ## The phase wavelets and their transform -/

/-- **The phase wavelets** `Ψ^{a,b,c}(x) = e^{inc} ψ^{a,b}(x)`. -/
def cliffordPhaseWavelet (ψ : E → V) (n : ℕ) (a : ℝ) (b : E) (c : ℝ) (x : E) : V :=
  Complex.exp (n * c * Complex.I) • cliffordWaveletFamily ψ a b x

/-- **The phase transform** `𝒯 f(a, b, c) = ⟨Ψ^{a,b,c}, f⟩ = ∫ (Ψ^{a,b,c}(x))† f(x) dx`. -/
def cliffordPhaseTransform (ψ f : E → V) (n : ℕ) (a : ℝ) (b : E) (c : ℝ) : V :=
  ∫ x, cliffordPairingC m (cliffordPhaseWavelet ψ n a b c x) (f x)

/-- **`𝒯 f(a, b, c) = e^{−inc} T_ψ f(a, b)`**. -/
theorem cliffordPhaseTransform_eq (ψ f : E → V) (n : ℕ) (a : ℝ) (b : E) (c : ℝ) :
    cliffordPhaseTransform ψ f n a b c = Complex.exp (-(n * c * Complex.I)) • cliffordWaveletTransform ψ f a b := by
  rw [cliffordPhaseTransform, cliffordWaveletTransform, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cliffordPhaseWavelet]
  rw [cliffordPairingC_smul_left, conj_exp_nat_mul_I]

/-- `[z F, w G] = z̄ w [F, G]`. -/
theorem cliffordWaveletBracket_smul_smul (C : ℝ) (z w : ℂ) (F G : ℝ → E → V) :
    cliffordWaveletBracket C (fun a b => z • F a b) (fun a b => w • G a b) =
      ((starRingEnd ℂ) z * w) • cliffordWaveletBracket C F G := by
  have h : ∀ a b, ((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (z • F a b) (w • G a b) =
      ((starRingEnd ℂ) z * w) • (((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (F a b) (G a b)) := fun a b => by
    rw [cliffordPairingC_smul_left, ContinuousLinearMap.map_smul, smul_smul, smul_comm]
  simp only [cliffordWaveletBracket, h, integral_smul]
  rw [smul_comm]

/-- **The inner product** `{F, G} = (2π)^{−1} C^{−1} ∫₀^{2π} ∫_{ℝᵐ} ∫₀^∞ F(a, b, c)† G(a, b, c)
da/a^{m+1} db dc`. -/
def cliffordPhaseBracket (C : ℝ) (F G : ℝ → E → ℝ → V) : V :=
  ((2 * π)⁻¹ : ℝ) • ∫ c in (0 : ℝ)..(2 * π), cliffordWaveletBracket C (fun a b => F a b c) (fun a b => G a b c)

theorem cliffordPhaseBracket_const (C : ℝ) (F G : ℝ → E → ℝ → V) (X : V)
    (h : ∀ c, cliffordWaveletBracket C (fun a b => F a b c) (fun a b => G a b c) = X) :
    cliffordPhaseBracket C F G = X := by
  simp only [cliffordPhaseBracket, h, intervalIntegral.integral_const, sub_zero, smul_smul]
  rw [inv_mul_cancel₀ (by positivity), one_smul]

/-- **The Parseval formula** `{𝒯 f, 𝒯 g} = ⟨f, g⟩` for Schwartz signals, `C ≠ 0`. -/
theorem cliffordPhaseBracket_eq (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (hC : C ≠ 0) (n : ℕ) (f g : 𝓢(E, V)) :
    cliffordPhaseBracket C (cliffordPhaseTransform ψ f n) (cliffordPhaseTransform ψ g n) =
      ∫ x, cliffordPairingC m (f x) (g x) := by
  refine cliffordPhaseBracket_const _ _ _ _ fun c => ?_
  simp only [cliffordPhaseTransform_eq]
  rw [cliffordWaveletBracket_smul_smul, conj_exp_neg_mul_self, one_smul]
  exact cliffordWaveletBracket_eq hm hψ hC f g

/-- **The reproducing kernel** `𝒦(a, b, c; ã, b̃, c̃) = 𝒯 Ψ^{a,b,c}(ã, b̃, c̃)`. -/
def cliffordPhaseKernel (ψ : E → V) (n : ℕ) (a : ℝ) (b : E) (c : ℝ) : ℝ → E → ℝ → V :=
  cliffordPhaseTransform ψ (cliffordPhaseWavelet ψ n a b c) n

/-- **`𝒦(a, b, c; ã, b̃, c̃) = e^{in(c − c̃)} K(a, b; ã, b̃)`**. -/
theorem cliffordPhaseKernel_eq (ψ : E → V) (n : ℕ) (a : ℝ) (b : E) (c a' : ℝ) (b' : E) (c' : ℝ) :
    cliffordPhaseKernel ψ n a b c a' b' c' =
      Complex.exp (n * (c - c') * Complex.I) • cliffordWaveletKernelFunction ψ a b a' b' := by
  have e : cliffordPhaseWavelet ψ n a b c = fun x => Complex.exp (n * c * Complex.I) • cliffordWaveletFamily ψ a b x :=
    rfl
  rw [cliffordPhaseKernel, cliffordPhaseTransform_eq, cliffordWaveletKernelFunction, e,
    cliffordWaveletTransform_const_smul, smul_smul, ← Complex.exp_add]
  congr 2
  ring

/-- **The reproducing property** `𝒯 f(a, b, c) = {𝒦(a, b, c; ·), 𝒯 f}` for a Schwartz signal. -/
theorem cliffordPhaseTransform_eq_cliffordPhaseBracket_kernel (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0) (n : ℕ) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E)
    (c : ℝ) :
    cliffordPhaseTransform ψ f n a b c = cliffordPhaseBracket C (cliffordPhaseKernel ψ n a b c) (cliffordPhaseTransform ψ f n) := by
  symm
  refine cliffordPhaseBracket_const _ _ _ _ fun c' => ?_
  simp only [cliffordPhaseKernel_eq, cliffordPhaseTransform_eq]
  rw [cliffordWaveletBracket_smul_smul, ← cliffordWaveletTransform_eq_cliffordWaveletBracket_kernel hm hψ hC f ha b]
  congr 1
  rw [show (n : ℂ) * (c - c') * Complex.I = ((n * (c - c') : ℝ) : ℂ) * Complex.I by push_cast; ring,
    conj_exp_mul_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The printed kernel `e^{in(c̃ − c)} K` does not reproduce**, `n ≥ 1`: with it, `{𝒦, 𝒯 f}` vanishes,
the `c̃`-integral of `e^{−2inc̃}` being `0`, while `𝒯 ψ(1, 0, 0) ≠ 0`. -/
theorem not_forall_cliffordPhaseReproducing_printed (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : 0 < C) {n : ℕ} (hn : n ≠ 0) :
    ¬ ∀ (f : 𝓢(E, V)) (a : ℝ), 0 < a → ∀ (b : E) (c : ℝ), cliffordPhaseTransform ψ f n a b c =
      cliffordPhaseBracket C (fun a' b' c' => Complex.exp (n * (c' - c) * Complex.I) •
        cliffordWaveletKernelFunction ψ a b a' b') (cliffordPhaseTransform ψ f n) := by
  intro h
  have h1 := h ψ 1 one_pos 0 0
  have hslice : ∀ c' : ℝ, cliffordWaveletBracket C
      (fun a' b' => Complex.exp (n * ((c' : ℂ) - ((0 : ℝ) : ℂ)) * Complex.I) • cliffordWaveletKernelFunction ψ 1 0 a' b')
      (fun a' b' => cliffordPhaseTransform ψ ψ n a' b' c') =
        Complex.exp (((-(2 * n) : ℤ) : ℂ) * Complex.I * c') • cliffordWaveletTransform ψ ψ 1 0 := fun c' => by
    simp only [cliffordPhaseTransform_eq]
    rw [cliffordWaveletBracket_smul_smul, ← cliffordWaveletTransform_eq_cliffordWaveletBracket_kernel hm hψ hC.ne' ψ
      one_pos 0]
    congr 1
    rw [show (n : ℂ) * ((c' : ℂ) - ((0 : ℝ) : ℂ)) * Complex.I = ((n * c' : ℝ) : ℂ) * Complex.I by push_cast; ring,
      conj_exp_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [cliffordPhaseBracket] at h1
  simp only [hslice] at h1
  rw [intervalIntegral.integral_smul_const,
    intervalIntegral_exp_int_mul_I (by exact_mod_cast (by omega : -(2 * (n : ℤ)) ≠ 0)), zero_smul, smul_zero,
    cliffordPhaseTransform_eq] at h1
  have h0 : cliffordWaveletTransform ψ ψ 1 0 ∅ ≠ 0 := by
    have hT : cliffordWaveletTransform ψ ψ 1 0 = ∫ x, cliffordPairingC m (ψ x) (ψ x) := by
      simp [cliffordWaveletTransform, cliffordWaveletFamily]
    rw [hT]; exact integral_cliffordPairingC_self_empty_ne_zero (hψ.ne_zero hm hC.ne')
  have h2 := congrArg (fun v : V => v ∅) h1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul, PiLp.zero_apply] at h2
  exact h0 h2

/-- **The inversion formula, weak form**: for Schwartz signals `f`, `g` and `C ≠ 0`,
`(2π)^{−1} C^{−1} ∫₀^{2π} ∫∫ (∫ g† Ψ^{a,b,c}) 𝒯 f(a, b, c) da/a^{m+1} db dc = ∫ g† f`. -/
theorem cliffordPhaseTransform_reconstruction (hm : 0 < m) {ψ : 𝓢(E, V)} {C : ℝ}
    (hψ : CliffordWaveletAdmissible ψ C) (hC : C ≠ 0) (n : ℕ) (f g : 𝓢(E, V)) :
    ((2 * π)⁻¹ : ℝ) • ∫ c in (0 : ℝ)..(2 * π), C⁻¹ • ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordPhaseWavelet ψ n a b c x))
          (cliffordPhaseTransform ψ f n a b c) =
      ∫ x, cliffordPairingC m (g x) (f x) := by
  have hslice : ∀ c : ℝ, C⁻¹ • ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
      cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x)) (cliffordPhaseWavelet ψ n a b c x))
        (cliffordPhaseTransform ψ f n a b c) = ∫ x, cliffordPairingC m (g x) (f x) := fun c => by
    rw [← cliffordWaveletTransform_reconstruction hm hψ hC f g]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    simp only [cliffordPhaseWavelet, cliffordPhaseTransform_eq, cliffordCoordMul_smul_right, integral_smul,
      cliffordCoordMul_smul_left, smul_smul]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
  simp only [hslice, intervalIntegral.integral_const, sub_zero, smul_smul]
  rw [inv_mul_cancel₀ (by positivity), one_smul]

/-! ## The transform on `L²` -/

/-- The normalized measure `(2π)^{−1} dc` on `[0, 2π[`. -/
def phaseCircleMeasure : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ico 0 (2 * π))

instance : IsProbabilityMeasure phaseCircleMeasure := by
  constructor
  rw [phaseCircleMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ico, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

variable (m) in
/-- **The measure** `(2π)^{−1} C^{−1} a^{−(m+1)} dc da db` on `[0, 2π[ × ℝ₊ × ℝᵐ`. -/
def cliffordPhaseMeasure (C : ℝ) : Measure (ℝ × (ℝ × E)) := phaseCircleMeasure.prod (cliffordWaveletMeasure m C)

section Lift

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem memLp_phaseLift (n : ℕ) (G : Lp V 2 μ) :
    MemLp (fun p : ℝ × X => Complex.exp (-(n * p.1 * Complex.I)) • G p.2) 2 (phaseCircleMeasure.prod μ) := by
  have hG : MemLp (fun p : ℝ × X => G p.2) 2 (phaseCircleMeasure.prod μ) :=
    (Lp.memLp G).comp_measurePreserving (measurePreserving_snd (μ := phaseCircleMeasure) (ν := μ))
  refine hG.congr_norm ?_ (Eventually.of_forall fun p => ?_)
  · exact (((by fun_prop : Continuous fun c : ℝ => Complex.exp (-(n * c * Complex.I))).measurable.comp
      measurable_fst).aestronglyMeasurable).smul hG.aestronglyMeasurable
  · rw [norm_smul, natCast_mul_ofReal_mul_I, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      one_mul]

/-- `G ↦ ((c, p) ↦ e^{−inc} G(p))` on `L²`. -/
def phaseLift (n : ℕ) : Lp V 2 μ →ₗᵢ[ℂ] Lp V 2 (phaseCircleMeasure.prod μ) where
  toFun G := (memLp_phaseLift n G).toLp _
  map_add' G H := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    have h := (measurePreserving_snd (μ := phaseCircleMeasure) (ν := μ)).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add G H)
    filter_upwards [h] with p hp
    simp only [Function.comp_apply, Pi.add_apply] at hp ⊢
    rw [hp, smul_add]
  map_smul' z G := by
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    have h := (measurePreserving_snd (μ := phaseCircleMeasure) (ν := μ)).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul z G)
    filter_upwards [h] with p hp
    simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply] at hp ⊢
    rw [hp, smul_comm]
  norm_map' G := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_norm_ae (g := fun p : ℝ × X => G p.2) (memLp_phaseLift n G).aestronglyMeasurable
      ((Lp.memLp G).comp_measurePreserving (measurePreserving_snd (μ := phaseCircleMeasure) (ν := μ))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)]
    · exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable G) (measurePreserving_snd (μ := phaseCircleMeasure) (ν := μ))
    · rw [norm_smul, natCast_mul_ofReal_mul_I, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
        one_mul]

theorem phaseLift_ae_eq (n : ℕ) (G : Lp V 2 μ) :
    phaseLift n G =ᵐ[phaseCircleMeasure.prod μ] fun p => Complex.exp (-(n * p.1 * Complex.I)) • G p.2 :=
  (memLp_phaseLift n G).coeFn_toLp

end Lift

/-- **The phase transform on `L²(ℝᵐ; ℂ_m)`**: the linear isometry into
`L²([0, 2π[ × ℝ₊ × ℝᵐ, (2π)^{−1} C^{−1} a^{−(m+1)})`, `f ↦ e^{−inc} T_ψ f(a, b)`. -/
def cliffordPhaseL2 {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C) (hψ : CliffordWaveletAdmissible ψ C) (n : ℕ) :
    Lp V 2 (volume : Measure E) →ₗᵢ[ℂ] Lp V 2 (cliffordPhaseMeasure m C) :=
  (phaseLift n).comp (cliffordWaveletL2 hm hC hψ)

/-- The phase transform on `L²` is given by the integral almost everywhere. -/
theorem cliffordPhaseL2_ae_eq {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C) (hψ : CliffordWaveletAdmissible ψ C)
    (n : ℕ) (f : Lp V 2 (volume : Measure E)) :
    cliffordPhaseL2 hm hC hψ n f =ᵐ[cliffordPhaseMeasure m C]
      fun p => cliffordPhaseTransform ψ f n p.2.1 p.2.2 p.1 := by
  have h1 := phaseLift_ae_eq (μ := cliffordWaveletMeasure m C) n (cliffordWaveletL2 hm hC hψ f)
  have h2 := (measurePreserving_snd (μ := phaseCircleMeasure) (ν := cliffordWaveletMeasure m C)).quasiMeasurePreserving.ae_eq_comp
    (cliffordWaveletL2_ae_eq hm hC hψ f)
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [Function.comp_apply] at hp2
  change ((phaseLift n (cliffordWaveletL2 hm hC hψ f) : Lp V 2 _) : ℝ × (ℝ × E) → V) p = _
  rw [hp1, hp2, cliffordPhaseTransform_eq]

/-- **The image of `L²` is closed**. -/
theorem isClosed_range_cliffordPhaseL2 {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (n : ℕ) : IsClosed (Set.range (cliffordPhaseL2 hm hC hψ n)) :=
  (cliffordPhaseL2 hm hC hψ n).isometry.isUniformInducing.isComplete_range.isClosed

/-! ## The Clifford–Hermite phase wavelets and the wavelet equation -/

/-- **The Clifford–Hermite phase wavelets** `Ψ_n^{a,b,c}(x) = e^{inc} ψ_n^{a,b}(x)` in `ℂ_m`. -/
def cliffordHermitePhaseWavelet (n : ℕ) (a : ℝ) (b : EuclideanPoint m) (c : ℝ) (x : EuclideanPoint m) : V :=
  Complex.exp (n * c * Complex.I) • cliffordC m (cliffordHermiteWaveletFamily n a b x)

/-- `∂_c Ψ_n^{a,b,c} = in Ψ_n^{a,b,c}`. -/
theorem hasDerivAt_cliffordHermitePhaseWavelet_c (n : ℕ) (a : ℝ) (b : EuclideanPoint m) (c : ℝ) (x : EuclideanPoint m) :
    HasDerivAt (fun c' => cliffordHermitePhaseWavelet n a b c' x) ((n * Complex.I) • cliffordHermitePhaseWavelet n a b c x) c :=
  hasDerivAt_exp_smul n _ c

/-- **The wavelet equation** `(∂_t − Δ_b + (i/(2t)) ∂_c − m/(4t)) Ψ_n^{√(2t),b,c}(x) = 0`, `t > 0`:
`∂_t Ψ = e^{inc} Δ_b ψ_n^{√(2t),b}(x) − (i/(2t)) ∂_c Ψ + (m/(4t)) Ψ`. -/
theorem hasDerivAt_cliffordHermitePhaseWavelet (n : ℕ) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) (c : ℝ)
    (x : EuclideanPoint m) :
    HasDerivAt (fun s => cliffordHermitePhaseWavelet n √(2 * s) b c x)
      (Complex.exp (n * c * Complex.I) • cliffordC m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b) -
        (Complex.I / (2 * t)) • ((n * Complex.I) • cliffordHermitePhaseWavelet n √(2 * t) b c x) +
        ((m : ℂ) / (4 * t)) • cliffordHermitePhaseWavelet n √(2 * t) b c x) t := by
  refine (hasDerivAt_exp_smul_cliffordHermiteWaveletFamily n c ht b x).congr_deriv ?_
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set X := cliffordC m (cliffordHermiteWaveletFamily n √(2 * t) b x)
  set e := Complex.exp (n * c * Complex.I)
  have hs : ((1 / (4 * t) : ℝ) : ℂ) * m - ((1 / (4 * t) : ℝ) : ℂ) * (2 * Complex.I) * (n * Complex.I) -
      (-(Complex.I / (2 * t)) * (n * Complex.I) + (m : ℂ) / (4 * t)) = 0 := by
    push_cast; field_simp; ring_nf
  simp only [cliffordHermitePhaseWavelet]
  rw [← sub_eq_zero]
  calc _ = (((1 / (4 * t) : ℝ) : ℂ) * m - ((1 / (4 * t) : ℝ) : ℂ) * (2 * Complex.I) * (n * Complex.I) -
        (-(Complex.I / (2 * t)) * (n * Complex.I) + (m : ℂ) / (4 * t))) • (e • X) := by module
    _ = 0 := by rw [hs, zero_smul]

/-- **The real form** (`x₀` real): `Φ = e^{n x₀} ψ_n^{√(2t),b}(x)` has `∂_{x₀} Φ = n Φ` and
`(∂_t − Δ_b) Φ = (1/(4t)) (m Φ + 2 ∂_{x₀} Φ)`, `t > 0`. -/
theorem hasDerivAt_exp_smul_cliffordHermiteWaveletFamily_real (n : ℕ) (x₀ : ℝ) {t : ℝ} (ht : 0 < t)
    (b x : EuclideanPoint m) :
    HasDerivAt (fun y => 𝔈 (Real.exp (n * y) • cliffordHermiteWaveletFamily n √(2 * t) b x))
        (𝔈 ((n : ℝ) • (Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b x))) x₀ ∧
      HasDerivAt (fun s => 𝔈 (Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * s) b x))
        (𝔈 (smoothLaplacian (fun b' => Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b' x) b +
          (1 / (4 * t)) • ((m : ℝ) • (Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b x) +
            (2 : ℝ) • ((n : ℝ) • (Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b x))))) t := by
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id x₀).const_mul (n : ℝ)).exp.smul_const (𝔈 (cliffordHermiteWaveletFamily n √(2 * t) b x))
    simp only [map_smul, smul_smul]
    convert h using 1
    · funext y; simp
    · simp only [id, mul_one]; ring_nf
  · have h := (hasDerivAt_cliffordHermiteWaveletFamily_sqrt n ht b x).const_smul (Real.exp (n * x₀))
    have hψ : CliffordSmooth fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x :=
      show CliffordSmooth fun b' => ((√(2 * t)) ^ (-(m : ℝ) / 2)) •
          cliffordHermiteWavelet m n ((√(2 * t))⁻¹ • (x - b')) from
        ((cliffordSmooth_cliffordHermiteWavelet (m := m) n).comp_smul_sub ((√(2 * t))⁻¹) x).real_smul _
    have hL : smoothLaplacian (fun b' => Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b' x) b =
        Real.exp (n * x₀) • smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b := by
      rw [show (fun b' => Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b' x) =
        Real.exp (n * x₀) • (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) from rfl,
        smoothLaplacian_real_smul hψ, Pi.smul_apply]
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [map_smul])).congr_deriv ?_
    rw [hL, ← map_smul]
    congr 1
    have ht' : (t : ℝ) ≠ 0 := ht.ne'
    rw [smul_add, smul_smul]
    congr 1
    simp only [smul_smul, ← add_smul]
    congr 1
    field_simp

/-! ## The transforms of signals with values in `ℝ_{0,m}` -/

theorem spinPointRotation_one (y : EuclideanPoint m) :
    spinPointRotation (1 : spinGroup (euclideanQuadraticForm m)) y = y := by
  simp [spinPointRotation, spinSandwich_one]

/-- `(ψ^{a,b,1}_{n,0})‾ = ψ_n^{a,b}` for `P₀ = 1`. -/
theorem cliffordConj_genCliffordHermiteSpinFamily_one (n : ℕ) (a : ℝ) (b x : EuclideanPoint m) :
    cliffordConj (genCliffordHermiteSpinFamily (CliffordPolynomial.ofClifford 1) 0 n a b 1 x) =
      cliffordHermiteWaveletFamily n a b x := by
  rw [cliffordConj_genCliffordHermiteSpinFamily_apply, spinPointRotation_one, genCliffordHermiteWavelet_one]
  simp [cliffordHermiteWaveletFamily]

/-- `(ψ_n^{a,b})‾ = (−1)ⁿ ψ_n^{a,b}`. -/
theorem cliffordConj_cliffordHermiteWaveletFamily (n : ℕ) (a : ℝ) (b x : EuclideanPoint m) :
    cliffordConj (cliffordHermiteWaveletFamily n a b x) = ((-1 : ℝ) ^ n) • cliffordHermiteWaveletFamily n a b x := by
  rw [cliffordHermiteWaveletFamily, cliffordConj.map_smul, cliffordConj_cliffordHermiteWavelet, cliffordHermiteWavelet,
    cliffordHermiteWavelet, euclideanNormSq_neg, cliffordHermiteRadial_neg]
  module

/-- **The Clifford–Hermite transform of a signal with values in `ℝ_{0,m}`**,
`F_n(a, b) = ∫ (ψ_n^{a,b}(x))‾ f(x) dx`. -/
def cliffordHermiteRealTransform (n : ℕ) (f : EuclideanPoint m → Cl) (a : ℝ) (b : EuclideanPoint m) : Cl :=
  cliffordIntegral fun x => cliffordConj (cliffordHermiteWaveletFamily n a b x) * f x

theorem cliffordHermiteRealTransform_eq (n : ℕ) (f : EuclideanPoint m → Cl) (a : ℝ) (b : EuclideanPoint m) :
    cliffordHermiteRealTransform n f a b =
      ((-1 : ℝ) ^ n) • genCliffordHermiteSpinTransform (CliffordPolynomial.ofClifford 1) 0 n f a b 1 := by
  rw [cliffordHermiteRealTransform, genCliffordHermiteSpinTransform, ← cliffordIntegral_real_smul]
  congr 1
  funext x
  rw [cliffordConj_genCliffordHermiteSpinFamily_one, cliffordConj_cliffordHermiteWaveletFamily, smul_mul_assoc]

section Smooth

variable {k : ℕ} {P : CliffordPolynomial m}

/-- **The transform is `C^∞` in `b`**, for `f` with integrable coordinates. -/
theorem cliffordSmooth_genCliffordHermiteSpinTransform (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {f : EuclideanPoint m → Cl} (hf : Integrable (cliffordCoordinates f))
    (a : ℝ) (s : spinGroup (euclideanQuadraticForm m)) :
    CliffordSmooth fun b => genCliffordHermiteSpinTransform P k n f a b s := by
  have hK := boundedSmoothKernel_schwartz_comp (genCliffordHermiteWaveletSchwartz m P k n)
    ((a ^ (-(m : ℝ) / 2)) • (cliffordMulCoord m (𝔈 (s : Cl))).comp cliffordReCoords)
    ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
      ((spinPointRotation s : EuclideanPoint m →L[ℝ] EuclideanPoint m).comp
        (a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanPoint m))))
  rw [← cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily hP hPm] at hK
  have h := contDiff_integral_comp_sub hK hf (cliffordMulCoord m)
  unfold CliffordSmooth
  convert h using 1
  funext b
  simp only [genCliffordHermiteSpinTransform, euclideanCliffordCoordinateEquiv_cliffordIntegral, cliffordCoordinates]
  congr 1
  funext x
  rw [genCliffordHermiteSpinFamily_sub, cliffordMulCoord_apply]

/-- **`Δ_b F_{n,k}(a, b, s) = −a^{−2} F_{n+2,k}(a, b, s)`**, for `f` with integrable coordinates. -/
theorem smoothLaplacian_genCliffordHermiteSpinTransform (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {f : EuclideanPoint m → Cl} (hf : Integrable (cliffordCoordinates f))
    (a : ℝ) (b : EuclideanPoint m) (s : spinGroup (euclideanQuadraticForm m)) :
    smoothLaplacian (fun b' => genCliffordHermiteSpinTransform P k n f a b' s) b =
      -((a⁻¹ * a⁻¹) • genCliffordHermiteSpinTransform P k (n + 2) f a b s) := by
  have hsq := congrFun (smoothDirac_sq (cliffordSmooth_genCliffordHermiteSpinTransform hP hPm n hf a s)) b
  have hD : smoothDirac (fun b' => genCliffordHermiteSpinTransform P k n f a b' s) =
      a⁻¹ • fun b' => genCliffordHermiteSpinTransform P k (n + 1) f a b' s :=
    funext fun b' => smoothDirac_genCliffordHermiteSpinTransform hP hPm n hf a b' s
  rw [hD, smoothDirac_real_smul, Pi.smul_apply, smoothDirac_genCliffordHermiteSpinTransform hP hPm (n + 1) hf,
    smul_smul, Pi.neg_apply] at hsq
  rw [← neg_neg (smoothLaplacian _ b), ← hsq]

/-- **The heat-type equation of the transforms**:
`∂_t F_{n,k}(√(2t), b, s) = Δ_b F_{n,k}(√(2t), b, s) + (m + 2(n + k))/(4t) F_{n,k}(√(2t), b, s)`, `t > 0`. -/
theorem hasDerivAt_genCliffordHermiteSpinTransform_sqrt (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) {f : EuclideanPoint m → Cl} (hf : Integrable (cliffordCoordinates f))
    (s : spinGroup (euclideanQuadraticForm m)) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (genCliffordHermiteSpinTransform P k n f √(2 * r) b s))
      (𝔈 (smoothLaplacian (fun b' => genCliffordHermiteSpinTransform P k n f √(2 * t) b' s) b +
        (((m : ℝ) + 2 * (n + k)) / (4 * t)) • genCliffordHermiteSpinTransform P k n f √(2 * t) b s)) t := by
  refine (hasDerivAt_genCliffordHermiteSpinTransform_system hP hPm n hf s ht b).congr_deriv ?_
  rw [smoothDirac_genCliffordHermiteSpinTransform hP hPm (n + 1) hf, smoothLaplacian_genCliffordHermiteSpinTransform hP hPm n hf,
    smul_smul]

end Smooth

theorem ofClifford_one_mem_homogeneousCliffordSubmodule :
    CliffordPolynomial.ofClifford (1 : Cl) ∈ homogeneousCliffordSubmodule m 0 :=
  ((mem_homogeneousMonogenicSubmodule _).1 CliffordAnalysis.ofClifford_one_mem_homogeneousMonogenicSubmodule).1

theorem polynomialMonogenic_ofClifford_one : PolynomialMonogenic (CliffordPolynomial.ofClifford (1 : Cl)) :=
  ((mem_homogeneousMonogenicSubmodule _).1 CliffordAnalysis.ofClifford_one_mem_homogeneousMonogenicSubmodule).2

/-- **`∂_t F_n(√(2t), b) = Δ_b F_n(√(2t), b) + (m + 2n)/(4t) F_n(√(2t), b)`**, `t > 0`. -/
theorem hasDerivAt_cliffordHermiteRealTransform_sqrt (n : ℕ) {f : EuclideanPoint m → Cl}
    (hf : Integrable (cliffordCoordinates f)) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) :
    HasDerivAt (fun r => 𝔈 (cliffordHermiteRealTransform n f √(2 * r) b))
      (𝔈 (smoothLaplacian (fun b' => cliffordHermiteRealTransform n f √(2 * t) b') b +
        (((m : ℝ) + 2 * n) / (4 * t)) • cliffordHermiteRealTransform n f √(2 * t) b)) t := by
  have h := (hasDerivAt_genCliffordHermiteSpinTransform_sqrt ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one n hf 1 ht b).const_smul ((-1 : ℝ) ^ n)
  simp only [cliffordHermiteRealTransform_eq]
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [map_smul])).congr_deriv ?_
  rw [← map_smul]
  congr 1
  rw [show (fun b' => ((-1 : ℝ) ^ n) • genCliffordHermiteSpinTransform (CliffordPolynomial.ofClifford 1) 0 n f
      √(2 * t) b' 1) = ((-1 : ℝ) ^ n) • (fun b' => genCliffordHermiteSpinTransform (CliffordPolynomial.ofClifford 1)
        0 n f √(2 * t) b' 1) from rfl,
    smoothLaplacian_real_smul (cliffordSmooth_genCliffordHermiteSpinTransform
      ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one n hf _ 1), Pi.smul_apply]
  simp only [Nat.cast_zero, add_zero]
  module

/-- **The phase transforms** `𝓕_n(a, b, c) = e^{−inc} F_n(a, b)` of a signal with values in `ℝ_{0,m}`. -/
def cliffordHermitePhaseRealTransform (n : ℕ) (f : EuclideanPoint m → Cl) (a : ℝ) (b : EuclideanPoint m) (c : ℝ) : V :=
  Complex.exp (-(n * c * Complex.I)) • cliffordC m (cliffordHermiteRealTransform n f a b)

/-- **The equation of the phase transforms**, `t > 0`:
`∂_c 𝓕_n = −in 𝓕_n` and `∂_t 𝓕_n = e^{−inc} Δ_b F_n + (i/(2t)) ∂_c 𝓕_n + (m/(4t)) 𝓕_n`, that is
`(∂_t − Δ_b − (i/(2t)) ∂_c − m/(4t)) 𝓕_n(√(2t), b, c) = 0`. -/
theorem hasDerivAt_cliffordHermitePhaseRealTransform (n : ℕ) {f : EuclideanPoint m → Cl}
    (hf : Integrable (cliffordCoordinates f)) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) (c : ℝ) :
    HasDerivAt (fun c' => cliffordHermitePhaseRealTransform n f √(2 * t) b c')
        ((-(n * Complex.I)) • cliffordHermitePhaseRealTransform n f √(2 * t) b c) c ∧
      HasDerivAt (fun s => cliffordHermitePhaseRealTransform n f √(2 * s) b c)
        (Complex.exp (-(n * c * Complex.I)) •
            cliffordC m (smoothLaplacian (fun b' => cliffordHermiteRealTransform n f √(2 * t) b') b) +
          (Complex.I / (2 * t)) • ((-(n * Complex.I)) • cliffordHermitePhaseRealTransform n f √(2 * t) b c) +
          ((m : ℂ) / (4 * t)) • cliffordHermitePhaseRealTransform n f √(2 * t) b c) t := by
  refine ⟨?_, ?_⟩
  · have h : HasDerivAt (fun c' : ℝ => Complex.exp (-(n * c' * Complex.I)))
        (Complex.exp (-(n * c * Complex.I)) * (-(n * Complex.I))) c := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := c)).const_mul (n : ℂ)).mul_const Complex.I).neg.cexp
      simpa using this
    refine (h.smul_const (cliffordC m (cliffordHermiteRealTransform n f √(2 * t) b))).congr_deriv ?_
    simp only [cliffordHermitePhaseRealTransform, smul_smul, mul_comm]
  · have h := (hasDerivAt_cliffordC (hasDerivAt_cliffordHermiteRealTransform_sqrt n hf ht b)).const_smul
      (Complex.exp (-(n * c * Complex.I)))
    refine h.congr_deriv ?_
    simp only [cliffordHermitePhaseRealTransform, map_add, map_smul, smul_add, smul_smul]
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [add_assoc]
    congr 1
    rw [← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- A signal with values in `ℝ_{0,m}` and integrable coordinates whose transform `F_n(1, 0)` does not
vanish, by indicator signals. -/
theorem exists_cliffordHermiteRealTransform_ne_zero (hm : 0 < m) (n : ℕ) :
    ∃ f : EuclideanPoint m → Cl, Integrable (cliffordCoordinates f) ∧
      cliffordHermiteRealTransform n f √(2 * (1 / 2)) 0 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hP := ofClifford_one_mem_homogeneousCliffordSubmodule (m := m)
  have hPm := polynomialMonogenic_ofClifford_one (m := m)
  have hzero : ∀ f : EuclideanPoint m → Cl, Integrable (cliffordCoordinates f) →
      genCliffordHermiteSpinTransform (CliffordPolynomial.ofClifford 1) 0 n f √(2 * (1 / 2)) 0 1 = 0 := fun f hf => by
    have h := hcon f hf
    rw [cliffordHermiteRealTransform_eq] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
  set G : EuclideanPoint m → Cl :=
    fun x => cliffordConj (genCliffordHermiteSpinFamily (CliffordPolynomial.ofClifford 1) 0 n √(2 * (1 / 2)) 0 1 x)
  have hGc : Continuous (cliffordCoordinates G) :=
    continuous_cliffordCoordinates_cliffordConj_genCliffordHermiteSpinFamily hP hPm n _ 0 1
  obtain ⟨C, hC⟩ := exists_bound_mul_genCliffordHermiteWavelet hP hPm n 1
  have hGb : ∀ x, ‖cliffordCoordinates G x‖ ≤ (√(2 * (1 / 2))) ^ (-(m : ℝ) / 2) * C := fun x =>
    norm_cliffordConj_genCliffordHermiteSpinFamily_le n 1 hC (Real.sqrt_nonneg _) 0 x
  have hae : cliffordCoordinates G =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun S hS hSf => ?_) (fun S hS hSf => ?_)
    · exact (integrableOn_const hSf.ne).mono' hGc.aestronglyMeasurable (Eventually.of_forall hGb)
    · have hind : cliffordCoordinates (S.indicator fun _ => (1 : Cl)) = S.indicator fun _ => 𝔈 1 := by
        funext x; by_cases hx : x ∈ S <;> simp [cliffordCoordinates, hx]
      have hfi : Integrable (cliffordCoordinates (S.indicator fun _ => (1 : Cl))) := by
        rw [hind]; exact (integrableOn_const hSf.ne).integrable_indicator hS
      have h0 := congrArg 𝔈 (hzero _ hfi)
      rw [genCliffordHermiteSpinTransform, euclideanCliffordCoordinateEquiv_cliffordIntegral, map_zero] at h0
      rw [← integral_indicator hS, ← h0]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ S <;> simp [cliffordCoordinates, hx, G]
  have hG0 := (Continuous.ae_eq_iff_eq volume hGc continuous_const).1 hae
  obtain ⟨z, hz⟩ := exists_cliffordHermiteWavelet_ne_zero hm n
  have hx := congrFun hG0 z
  apply hz
  have h1 := (𝔈).injective (hx.trans (map_zero 𝔈).symm)
  simpa [G, cliffordConj_genCliffordHermiteSpinFamily_one, cliffordHermiteWaveletFamily] using h1

/-- **The printed wavelet equation of the transforms is false**, `m ≥ 1`, `n ≥ 1`:
`(∂_t − Δ_b + (i/(2t)) ∂_c − m/(4t)) 𝓕_n(√(2t), b, c) = 0` fails for some signal, the left side being
`(n/t) 𝓕_n`. -/
theorem not_forall_hasDerivAt_cliffordHermitePhaseRealTransform_printed (hm : 0 < m) {n : ℕ} (hn : n ≠ 0) :
    ¬ ∀ f : EuclideanPoint m → Cl, Integrable (cliffordCoordinates f) → ∀ t : ℝ, 0 < t → ∀ (b : EuclideanPoint m) (c : ℝ),
      HasDerivAt (fun s => cliffordHermitePhaseRealTransform n f √(2 * s) b c)
        (Complex.exp (-(n * c * Complex.I)) •
            cliffordC m (smoothLaplacian (fun b' => cliffordHermiteRealTransform n f √(2 * t) b') b) -
          (Complex.I / (2 * t)) • deriv (fun c' => cliffordHermitePhaseRealTransform n f √(2 * t) b c') c +
          ((m : ℂ) / (4 * t)) • cliffordHermitePhaseRealTransform n f √(2 * t) b c) t := by
  intro h
  obtain ⟨f, hf, hne⟩ := exists_cliffordHermiteRealTransform_ne_zero hm n
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hc, htd⟩ := hasDerivAt_cliffordHermitePhaseRealTransform n hf ht 0 0
  have h1 := (h f hf (1 / 2) ht 0 0).unique htd
  rw [hc.deriv] at h1
  set X := cliffordHermitePhaseRealTransform n f √(2 * (1 / 2)) 0 0
  have h3 : (Complex.I / (2 * ((1 / 2 : ℝ) : ℂ))) • (-(n * Complex.I)) • X +
      (Complex.I / (2 * ((1 / 2 : ℝ) : ℂ))) • (-(n * Complex.I)) • X = 0 := by
    rw [← sub_eq_zero.2 h1.symm]; abel
  have hsc : (2 * (Complex.I / (2 * ((1 / 2 : ℝ) : ℂ))) * (-(n * Complex.I))) = 2 * n := by
    rw [show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, div_one]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2 : ((2 : ℂ) * n) • X = 0 := by
    rw [← hsc, ← h3]; module
  have hX : X = 0 :=
    (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero (by exact_mod_cast hn))
  apply hne
  have h3 : cliffordC m (cliffordHermiteRealTransform n f √(2 * (1 / 2)) 0) = 0 := by
    simpa [X, cliffordHermitePhaseRealTransform, Complex.exp_ne_zero] using hX
  exact cliffordC_injective (h3.trans (map_zero _).symm)

/-! ## The wavelets of the second line and of the display -/

/-- **The second form of `Ψ_n^{a,b,c}` as printed is false**, `m, n ≥ 1`: it drops the phase,
`e^{inc} ψ_n^{a,b}(x) = a^{−m/2} e^{−|x − b|²/(2a²)} H_n((x − b)/a)` fails at `c = π/n`. -/
theorem not_forall_cliffordHermitePhaseWavelet_eq_printed (hm : 0 < m) {n : ℕ} (hn : n ≠ 0) :
    ¬ ∀ (a : ℝ), 0 < a → ∀ (b : EuclideanPoint m) (c : ℝ) (x : EuclideanPoint m),
      cliffordHermitePhaseWavelet n a b c x = cliffordC m ((a ^ (-(m : ℝ) / 2) *
        Real.exp (-euclideanNormSq (x - b) / (2 * a ^ 2))) • cliffordHermiteRadial m 0 n (a⁻¹ • (x - b))) := by
  intro h
  obtain ⟨z, hz⟩ := exists_cliffordHermiteWavelet_ne_zero hm n
  have h1 := h 1 one_pos 0 (π / n) z
  have he : Complex.exp (n * ((π / n : ℝ) : ℂ) * Complex.I) = -1 := by
    have : (n : ℂ) * ((π / n : ℝ) : ℂ) * Complex.I = π * Complex.I := by
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  rw [cliffordHermitePhaseWavelet, he, neg_one_smul] at h1
  have hfam : cliffordHermiteWaveletFamily n 1 0 z = cliffordHermiteWavelet m n z := by
    simp [cliffordHermiteWaveletFamily]
  have hw : cliffordC m (((1 : ℝ) ^ (-(m : ℝ) / 2) * Real.exp (-euclideanNormSq (z - 0) / (2 * (1 : ℝ) ^ 2))) •
      cliffordHermiteRadial m 0 n ((1 : ℝ)⁻¹ • (z - 0))) = cliffordC m (cliffordHermiteWavelet m n z) := by
    rw [Real.one_rpow, one_mul, one_pow, mul_one, sub_zero, inv_one, one_smul, cliffordHermiteWavelet]
  rw [hfam, hw] at h1
  have h2 : (2 : ℂ) • cliffordC m (cliffordHermiteWavelet m n z) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; rw [neg_add_cancel]
  exact hz (cliffordC_injective (((smul_eq_zero.1 h2).resolve_left two_ne_zero).trans (map_zero _).symm))

/-- **The second line of the display of §3.2 as printed is false** when `m + n` is odd: with `(−1)ᵐ`
for `(−1)ⁿ`, `∂ⁿ h_t(x − b) = (−1)ᵐ 2^{−(2m+n)/2} π^{−m/2} t^{−(m+n)/2} ψ_n((x − b)/√(2t))` fails. -/
theorem iterate_smoothDirac_euclideanHeatKernel_sign_printed (hm : 0 < m) {n : ℕ} (hmn : Odd (m + n)) :
    ¬ ∀ t : ℝ, 0 < t → ∀ b x : EuclideanPoint m,
      smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : Cl)) x =
        ((-1) ^ m * (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + n) / 2)) •
          cliffordHermiteWavelet m n (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) := by
  intro h
  obtain ⟨z, hz⟩ := exists_cliffordHermiteWavelet_ne_zero hm n
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := (h (1 / 2) ht 0 z).symm.trans (iterate_smoothDirac_euclideanHeatKernel n ht 0 z).2
  have hy : ((2 * (1 / 2 : ℝ)) ^ (-(1 : ℝ) / 2)) • (z - 0) = z := by norm_num
  rw [hy, ← sub_eq_zero, ← sub_smul] at h1
  have hsign : (-1 : ℝ) ^ m = -(-1) ^ n := by
    have h3 : (-1 : ℝ) ^ (m + n) = -1 := hmn.neg_one_pow
    have h2 : (-1 : ℝ) ^ m = (-1) ^ (m + n) * (-1) ^ n := by
      rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [h2, h3, neg_one_mul]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · rw [hsign] at h2
    have hK : (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) * (1 / 2 : ℝ) ^ (-((m : ℝ) + n) / 2) ≠ 0 := by
      positivity
    have h3 : ((-1 : ℝ) ^ n * 2) * ((2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) *
        (1 / 2 : ℝ) ^ (-((m : ℝ) + n) / 2)) = 0 := by
      rw [← neg_eq_zero, ← h2]; ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (mul_ne_zero (pow_ne_zero _ (by norm_num)) two_ne_zero)
    · exact hK h4
  · exact hz h2

/-! ## The combined wavelet -/

/-- **The combined wavelet** `Ψ^{a,b,c} = ∑_{n ≥ 1} Ψ_n^{a,b,c}/n!`, and
`a^{−m/2} G₀(e^{ic}, (x − b)/a) = a^{−m/2} ψ₀((x − b)/a) + Ψ^{a,b,c}(x)` with
`G₀(0, (x − b)/a) = ψ₀((x − b)/a)`, `G₀(e^{ic}, ·)` read as its generating series. -/
theorem hasSum_cliffordHermiteCombinedPhaseWavelet (hm : 1 ≤ m) (a : ℝ) (b : EuclideanPoint m) (c : ℝ)
    (x : EuclideanPoint m) :
    Summable (fun n : ℕ => (1 / (n + 1)! : ℂ) • cliffordHermitePhaseWavelet (n + 1) a b c x) ∧
      (a ^ (-(m : ℝ) / 2) : ℝ) • ∑' n : ℕ, ((Complex.exp (c * Complex.I)) ^ n / n !) •
          cliffordC m (cliffordHermiteWavelet m n (a⁻¹ • (x - b))) =
        (a ^ (-(m : ℝ) / 2) : ℝ) • cliffordC m (cliffordHermiteWavelet m 0 (a⁻¹ • (x - b))) +
          ∑' n : ℕ, (1 / (n + 1)! : ℂ) • cliffordHermitePhaseWavelet (n + 1) a b c x ∧
      cliffordHermiteGenerating m (0, a⁻¹ • (x - b)) = cliffordHermiteWavelet m 0 (a⁻¹ • (x - b)) := by
  obtain ⟨hs, he⟩ := summable_exp_smul_cliffordHermiteWavelet hm c (a⁻¹ • (x - b))
  have hterm : ∀ n : ℕ, (1 / (n + 1)! : ℂ) • cliffordHermitePhaseWavelet (n + 1) a b c x =
      (a ^ (-(m : ℝ) / 2) : ℝ) • ((1 / (n + 1)! : ℂ) • (Complex.exp ((n + 1 : ℕ) * c * Complex.I) •
        cliffordC m (cliffordHermiteWavelet m (n + 1) (a⁻¹ • (x - b))))) := fun n => by
    rw [cliffordHermitePhaseWavelet, cliffordHermiteWaveletFamily, map_smul,
      smul_comm (Complex.exp _) ((a ^ (-(m : ℝ) / 2)) : ℝ), smul_comm ((1 / (n + 1)! : ℂ)) ((a ^ (-(m : ℝ) / 2)) : ℝ)]
  have hsc : ∀ n : ℕ, (Complex.exp (c * Complex.I)) ^ (n + 1) / ((n + 1)! : ℂ) =
      (1 / ((n + 1)! : ℂ)) * Complex.exp (((n + 1 : ℕ) : ℂ) * c * Complex.I) := fun n => by
    rw [← Complex.exp_nat_mul]; field_simp
  have hs1 : Summable (fun n : ℕ => (1 / (n + 1)! : ℂ) • (Complex.exp ((n + 1 : ℕ) * c * Complex.I) •
      cliffordC m (cliffordHermiteWavelet m (n + 1) (a⁻¹ • (x - b))))) := by
    have := (summable_nat_add_iff 1).2 hs
    refine this.congr fun n => ?_
    rw [smul_smul, hsc]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hterm]; exact hs1.const_smul _
  · rw [he, smul_add]
    congr 1
    simp only [hterm]
    rw [hs1.tsum_const_smul]
  · rw [(cliffordHermiteGenerating_zero_fst hm _).1, cliffordHermiteWavelet, (cliffordHermiteRadial_le_four _).1]

/-! ## The combined transform -/

theorem integrable_cliffordHat (f : 𝓢(E, V)) : Integrable (cliffordHat f) := by
  have h : cliffordHat f = fun u => 𝓕 f ((2 * π)⁻¹ • u) := funext fun u => by
    rw [fourier_eq_cliffordHat, smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]
  rw [h]
  exact (𝓕 f).integrable.comp_smul (inv_ne_zero (by positivity))

/-- **`|f(x)| ≤ (2π)^{−m} ∫ |f̂|`** for a Schwartz `f`, by Fourier inversion. -/
theorem norm_le_integral_norm_cliffordHat (f : 𝓢(E, V)) (x : E) :
    ‖f x‖ ≤ ((2 * π) ^ m)⁻¹ * ∫ u, ‖cliffordHat f u‖ := by
  have h0 : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
  have h := congrArg (fun χ : 𝓢(E, V) => χ x) h0
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg] at h
  rw [← h]
  refine (Real.norm_fourier_le_integral_norm _ _).trans (le_of_eq ?_)
  have hc : ∀ ξ : E, ‖(𝓕 f) ξ‖ = ‖cliffordHat f ((2 * π) • ξ)‖ := fun ξ => by rw [fourier_eq_cliffordHat]
  simp_rw [hc]
  rw [Measure.integral_comp_smul volume (fun u => ‖cliffordHat f u‖) (2 * π), finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), smul_eq_mul]

/-- **`∑ₙ ∫ |ψ̂_n|/n! < ∞`**: `∫ |ψ̂_n| = (2π)^{m/2} ∫ e^{−|u|²/2} |u|ⁿ du` and
`∑ₙ |u|ⁿ/n! = e^{|u|}`, with `e^{|u| − |u|²/2} ≤ e^{1 − |u|²/4}` integrable. -/
theorem summable_integral_norm_cliffordHat_cliffordHermiteWaveletC_div (hm : 0 < m) :
    Summable fun n : ℕ => (∫ u, ‖cliffordHat (cliffordHermiteWaveletC m n) u‖) / n ! := by
  set G : E → ℝ := fun u => (2 * π) ^ ((m : ℝ) / 2) * (Real.exp (-‖u‖ ^ 2 / 2) * Real.exp ‖u‖)
  have hgauss : Integrable fun u : E => Real.exp (1 - ‖u‖ ^ 2 / 4) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (1 / 4 : ℂ)) (by norm_num) (0 : ℂ) (0 : E)).norm.const_mul
      (Real.exp 1)
    refine h.congr (Eventually.of_forall fun u => ?_)
    simp only [Complex.norm_exp, zero_mul, add_zero]
    rw [← Real.exp_add]
    congr 1
    simp only [Complex.neg_re, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    ring
  have hG : Integrable G := by
    refine (hgauss.const_mul ((2 * π) ^ ((m : ℝ) / 2))).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [G]
    gcongr
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (‖u‖ / 2 - 1)]
  refine summable_of_sum_range_le (c := ∫ u, G u) (fun n => by positivity) fun N => ?_
  have hint : ∀ n : ℕ, Integrable fun u => ‖cliffordHat (cliffordHermiteWaveletC m n) u‖ / n ! :=
    fun n => (integrable_cliffordHat _).norm.div_const _
  simp_rw [← integral_div]
  rw [← integral_finsetSum _ fun n _ => hint n]
  refine integral_mono (integrable_finsetSum _ fun n _ => hint n) hG fun u => ?_
  simp only [norm_cliffordHat_cliffordHermiteWaveletC hm, G]
  calc ∑ n ∈ Finset.range N, (2 * π) ^ ((m : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) * ‖u‖ ^ n / n !
      = (2 * π) ^ ((m : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) * ∑ n ∈ Finset.range N, ‖u‖ ^ n / n ! := by
        rw [Finset.mul_sum]; congr 1; funext n; ring
    _ ≤ (2 * π) ^ ((m : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) * Real.exp ‖u‖ := by
        gcongr; exact Real.sum_le_exp_of_nonneg (norm_nonneg u) N
    _ = _ := by ring

/-- **The combined Clifford–Hermite wavelet** `Ψ^{a,b,c} = ∑_{n ≥ 1} Ψ_n^{a,b,c}/n!` in `𝓢(ℝᵐ; ℂ_m)`
form, `Ψ_n^{a,b,c} = e^{inc} ψ_n^{a,b}`. -/
def cliffordHermiteCombinedWavelet (a : ℝ) (b : E) (c : ℝ) (x : E) : V :=
  ∑' n : ℕ, (1 / (n + 1)! : ℂ) • cliffordPhaseWavelet (cliffordHermiteWaveletC m (n + 1)) (n + 1) a b c x

/-- **The combined transform** `𝒯 f(a, b, c) = ∫ (Ψ^{a,b,c}(x))† f(x) dx`. -/
def cliffordHermiteCombinedTransform (f : E → V) (a : ℝ) (b : E) (c : ℝ) : V :=
  ∫ x, cliffordPairingC m (cliffordHermiteCombinedWavelet a b c x) (f x)

theorem aestronglyMeasurable_cliffordPairingC {W f : E → V} (hW : Continuous W)
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun x => cliffordPairingC m (W x) (f x)) volume := by
  have h := (continuous_cliffordPairingC (m := m)).comp_aestronglyMeasurable (hW.aestronglyMeasurable.prodMk hf)
  dsimp only at h
  exact h

/-- `|Ψ_{n+1}^{a,b,c}(x)|/(n + 1)! ≤ a^{−m/2} (2π)^{−m} ∫ |ψ̂_{n+1}|/(n + 1)!`. -/
theorem norm_smul_cliffordPhaseWavelet_cliffordHermiteWaveletC_le {a : ℝ} (ha : 0 < a) (b : E) (c : ℝ) (n : ℕ)
    (x : E) :
    ‖(1 / (n + 1)! : ℂ) • cliffordPhaseWavelet (cliffordHermiteWaveletC m (n + 1)) (n + 1) a b c x‖ ≤
      a ^ (-(m : ℝ) / 2) * (((2 * π) ^ m)⁻¹ * ∫ u, ‖cliffordHat (cliffordHermiteWaveletC m (n + 1)) u‖) /
        (n + 1)! := by
  have h1 := norm_le_integral_norm_cliffordHat (cliffordHermiteWaveletC m (n + 1)) (a⁻¹ • (x - b))
  have he : ‖Complex.exp (((n + 1 : ℕ) : ℂ) * c * Complex.I)‖ = 1 := by
    rw [natCast_mul_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  have hf : ‖(1 / (n + 1)! : ℂ)‖ = 1 / (n + 1)! := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [cliffordPhaseWavelet, cliffordWaveletFamily, norm_smul, norm_smul, norm_smul, he, hf,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), one_mul, one_div, ← div_eq_inv_mul]
  gcongr

/-- **`𝒯 f = ∑_{n ≥ 1} 𝓕_n/n! = ∑_{n ≥ 1} e^{−inc} F_n/n!`** for an integrable signal, the series and the
integral exchanged: `|Ψ_n^{a,b,c}| ≤ a^{−m/2} (2π)^{−m} ∫ |ψ̂_n|` and `∑ₙ ∫ |ψ̂_n|/n! < ∞`. -/
theorem cliffordHermiteCombinedTransform_eq (hm : 0 < m) {f : E → V} (hf : Integrable f) {a : ℝ} (ha : 0 < a)
    (b : E) (c : ℝ) :
    cliffordHermiteCombinedTransform f a b c =
        ∑' n : ℕ, (1 / (n + 1)! : ℂ) • cliffordPhaseTransform (cliffordHermiteWaveletC m (n + 1)) f (n + 1) a b c ∧
      cliffordHermiteCombinedTransform f a b c =
        ∑' n : ℕ, (1 / (n + 1)! : ℂ) • (Complex.exp (-((n + 1 : ℕ) * c * Complex.I)) •
          cliffordWaveletTransform (cliffordHermiteWaveletC m (n + 1)) f a b) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → ℝ, B = fun n => a ^ (-(m : ℝ) / 2) * (((2 * π) ^ m)⁻¹ *
      ∫ u, ‖cliffordHat (cliffordHermiteWaveletC m (n + 1)) u‖) / (n + 1)! := ⟨_, rfl⟩
  have hB : Summable B := by
    have h := ((summable_nat_add_iff 1).2 (summable_integral_norm_cliffordHat_cliffordHermiteWaveletC_div hm)).mul_left
      ((a ^ (-(m : ℝ) / 2)) * ((2 * π) ^ m)⁻¹)
    refine h.congr fun n => ?_
    rw [hBdef]
    ring
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → E → V, W = fun n x =>
      (1 / (n + 1)! : ℂ) • cliffordPhaseWavelet (cliffordHermiteWaveletC m (n + 1)) (n + 1) a b c x := ⟨_, rfl⟩
  have hW : ∀ n x, ‖W n x‖ ≤ B n := fun n x => by
    rw [hWdef, hBdef]; exact norm_smul_cliffordPhaseWavelet_cliffordHermiteWaveletC_le ha b c n x
  have hsW : ∀ x, Summable fun n => W n x := fun x => Summable.of_norm_bounded hB fun n => hW n x
  have hWc : ∀ n, Continuous (W n) := fun n => by
    have hψ := (cliffordHermiteWaveletC m (n + 1)).continuous
    rw [hWdef]
    simp only [cliffordPhaseWavelet, cliffordWaveletFamily]
    fun_prop
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → E → V, F = fun n x => cliffordPairingC m (W n x) (f x) := ⟨_, rfl⟩
  have hF : ∀ n x, ‖F n x‖ ≤ 2 ^ m * B n * ‖f x‖ := fun n x => by
    rw [hFdef]
    exact (norm_cliffordPairingC_le _ _).trans (by gcongr; exact hW n x)
  have hFi : ∀ n, Integrable (F n) := fun n => by
    refine (hf.norm.const_mul (2 ^ m * B n)).mono' ?_ (Eventually.of_forall fun x => hF n x)
    rw [hFdef]
    exact aestronglyMeasurable_cliffordPairingC (hWc n) hf.1
  have hFs : Summable fun n => ∫ x, ‖F n x‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
      (fun n => integral_mono (hFi n).norm (hf.norm.const_mul (2 ^ m * B n)) fun x => hF n x) ?_
    simp_rw [integral_const_mul]
    exact (hB.mul_left (2 ^ m)).mul_right _
  have h1 : cliffordHermiteCombinedTransform f a b c = ∑' n, ∫ x, F n x := by
    rw [integral_tsum_of_summable_integral_norm hFi hFs, cliffordHermiteCombinedTransform]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hx : cliffordPairingC m (∑' n, W n x) (f x) = ∑' n, cliffordPairingC m (W n x) (f x) := by
      rw [(cliffordPairingC m).map_tsum (hsW x)]
      exact (ContinuousLinearMap.apply ℂ V (f x)).map_tsum ((cliffordPairingC m).summable (hsW x))
    have hW' : cliffordHermiteCombinedWavelet a b c x = ∑' n, W n x := by rw [hWdef]; rfl
    show cliffordPairingC m (cliffordHermiteCombinedWavelet a b c x) (f x) = ∑' i, F i x
    rw [hW', hx, hFdef]
  have h2 : ∀ n, ∫ x, F n x = (1 / (n + 1)! : ℂ) •
      cliffordPhaseTransform (cliffordHermiteWaveletC m (n + 1)) f (n + 1) a b c := fun n => by
    rw [hFdef, hWdef, cliffordPhaseTransform, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [cliffordPairingC_smul_left, one_div, map_inv₀, map_natCast]
  refine ⟨h1.trans (tsum_congr h2), h1.trans (tsum_congr fun n => ?_)⟩
  rw [h2, cliffordPhaseTransform_eq]

end CliffordAnalysis

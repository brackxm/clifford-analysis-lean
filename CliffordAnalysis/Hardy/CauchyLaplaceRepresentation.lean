/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorCauchyL2
public import ClassicalAnalysis.HalfSpace.FourierLaplacePolar

/-!
# The Cauchy integral on `L²(ℝᵐ; ℂ_{m+1})` as Laplace transforms on rays

[BDKD10, §2.3]: the monogenic extensions of the Cauchy transforms `C^±f` through the Fourier
transform (the Cauchy–Kowalewski technique of [BDKD10, (43)]) and polar coordinates. With
`ψ+ = cauchyPlusSymbol`, `−ψ− = cauchyMinusSymbol` (the symbols of `C⁺`, `C⁻`) and the Fourier
transform `e^{−2πi⟨x, ξ⟩}`, `m ≥ 1`:

* `cauchyTransformL2_eq_fourierInv` — **(43), (45)**: `C[f](x₀, x) = 𝓕⁻(e^{−2π|ξ|x₀} ψ+(ξ)𝓕f(ξ))(x)`
  for `x₀ > 0`;
* `cauchyTransformL2_eq_halfSpaceExt_of_neg`, `cauchyTransformL2_eq_fourierInv_of_neg` — for
  `x₀ < 0`, `C[f](x₀, x) = 𝓕⁻(e^{−2π|ξ||x₀|} 𝓕[C⁻f])(x) = −𝓕⁻(e^{−2π|ξ||x₀|} ψ−(ξ)𝓕f(ξ))(x)`, from
  `C[f](x̲, x₀) = −C[f(−·)](−x̲, −x₀)` and `C⁺[f(−·)] = −(C⁻f)(−·)`;
* `cauchyTransformL2_eq_integral_sphere`, `cauchyTransformL2_eq_integral_sphere_of_neg` — **(44),
  (46)–(48)**: `C[f](x₀, x) = ∫_{S^{m−1}} ψ+(ω) 𝓛[ρ^{m−1}𝓕f(ρω)](2π(x₀ − i⟨x, ω⟩)) dσ(ω)` for
  `x₀ > 0`, and `= −∫_{S^{m−1}} ψ−(ω) 𝓛[ρ^{m−1}𝓕f(ρω)](2π(−x₀ − i⟨x, ω⟩)) dσ(ω)` for `x₀ < 0`
  (the survey's (48) prints the second without the sign);
* `cauchyTransformL2_cauchyPlusL2_of_pos`, `cauchyTransformL2_neg_cauchyMinusL2_of_neg` — `C[C⁺f] = C[f]`
  in `ℝ₊^{m+1}` and `C[−C⁻f] = C[f]` in `ℝ₋^{m+1}`, the other halves of (38)–(39);
* `exists_cauchyTransformL2_ne_zero_of_neg` — some `C[f]` does not vanish in `ℝ₋^{m+1}`: else
  `C` would vanish on `H²(ℝᵐ) ∋ C⁺f`, so `ē₀H = −1` on `L²`, which is absurd;
* `fourierInv_exp_smul_cauchyPlusSymbol` — **(60), (62)**: the Cauchy–Kowalewski extension of
  `C⁺[δ] = 𝓕⁻[ψ+]`, `𝓕⁻(e^{−2π|ξ|x₀}ψ+)(x) = (m − 1)!/(2π)^m ∫_{S^{m−1}} (x₀ − i⟨x, ω⟩)^{−m}ψ+(ω) dσ(ω)`,
  `x₀ > 0`, and **(61), (63)** for `−C⁻[δ]`, `ψ−` and `x₀ < 0`;
* `integral_ι_mul_planeWaveHom_eq_zero` — **(66)**, in the CK model (`ē₀` read as the identity, as in
  [BDKD10, (67)–(68)]): `∫_{S^{m−1}} ω (x₀ + ⟨x, ω⟩ω)^{−m} dσ(ω) = 0`, the integrand being odd in `ω`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real ClassicalAnalysis
open scoped FourierTransform InnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

local notation "L2" => Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## The symbols on rays -/

private theorem cauchyPlusSymbol_smul_of_pos {ρ : ℝ} (hρ : 0 < ρ) (ξ : 𝔼) :
    cauchyPlusSymbol m (ρ • ξ) = cauchyPlusSymbol m ξ := by
  rw [cauchyPlusSymbol, cauchyPlusSymbol, hilbertSymbol_smul_of_pos hρ]

private theorem cauchyMinusSymbol_smul_of_pos {ρ : ℝ} (hρ : 0 < ρ) (ξ : 𝔼) :
    cauchyMinusSymbol m (ρ • ξ) = cauchyMinusSymbol m ξ := by
  rw [cauchyMinusSymbol, cauchyMinusSymbol, hilbertSymbol_smul_of_pos hρ]

private theorem coeFn_fourier_cauchyPlusL2' (f : L2) :
    ((𝓕 (cauchyPlusL2 m f) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => cauchyPlusSymbol m ξ (((𝓕 f : L2) : 𝔼 → CliffordC m) ξ) := by
  rw [fourier_cauchyPlusL2]
  exact coeFn_opSymbolMulL2 isL2Symbol_cauchyPlusSymbol _

private theorem coeFn_fourier_cauchyMinusL2' (f : L2) :
    ((𝓕 (cauchyMinusL2 m f) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => cauchyMinusSymbol m ξ (((𝓕 f : L2) : 𝔼 → CliffordC m) ξ) := by
  rw [fourier_cauchyMinusL2]
  exact coeFn_opSymbolMulL2 isL2Symbol_cauchyMinusSymbol _

/-! ## The Cauchy integral through the Fourier transform -/

/-- **[BDKD10, (43), (45)]**: `C[f](x₀, x) = 𝓕⁻(e^{−2π|ξ|x₀} ψ+(ξ)𝓕f(ξ))(x)`, `x₀ > 0`. -/
theorem cauchyTransformL2_eq_fourierInv (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m f q = 𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * q.2)) •
      cauchyPlusSymbol m ξ (((𝓕 f : L2) : 𝔼 → CliffordC m) ξ)) q.1 := by
  rw [cauchyTransformL2_eq_halfSpaceExt f hq, halfSpaceExt_congr_ae (coeFn_fourier_cauchyPlusL2' f)]
  rfl

private theorem halfSpaceExt_neg_reflect (G : 𝔼 → CliffordC m) (x : 𝔼) (z : ℝ) :
    halfSpaceExt (fun ξ => -G (-ξ)) (-x, z) = -halfSpaceExt G (x, z) := by
  simp only [halfSpaceExt, Real.fourierInv_eq']
  rw [← integral_neg, ← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [inner_neg_left, inner_neg_right, neg_neg, norm_neg, smul_neg]

/-- **`x₀ < 0`**: `C[f](x₀, x) = 𝓕⁻(e^{−2π|ξ||x₀|} 𝓕[C⁻f])(x)`. -/
theorem cauchyTransformL2_eq_halfSpaceExt_of_neg (f : L2) {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    cauchyTransformL2 m f q =
      halfSpaceExt ((𝓕 (cauchyMinusL2 m f) : L2) : 𝔼 → CliffordC m) (q.1, -q.2) := by
  have hq' : 0 < (-q).2 := by rw [Prod.snd_neg]; linarith
  have hF : ((𝓕 (cauchyPlusL2 m (reflectL2 f)) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => -((𝓕 (cauchyMinusL2 m f) : L2) : 𝔼 → CliffordC m) (-ξ) := by
    rw [cauchyPlusL2_reflectL2, reflectL2_eq_reflectionL2,
      show 𝓕 (-reflectionL2 (cauchyMinusL2 m f)) = -𝓕 (reflectionL2 (cauchyMinusL2 m f)) from
        (Lp.fourierTransformₗᵢ 𝔼 (CliffordC m)).map_neg _, fourier_reflectionL2]
    filter_upwards [Lp.coeFn_neg (reflectionL2 (𝓕 (cauchyMinusL2 m f))),
      coeFn_reflectionL2 (𝓕 (cauchyMinusL2 m f))] with ξ h1 h2
    rw [h1, Pi.neg_apply, h2]
  rw [cauchyTransformL2_eq_neg_reflect, cauchyTransformL2_eq_halfSpaceExt _ hq',
    halfSpaceExt_congr_ae hF, show -q = (-q.1, -q.2) from rfl, halfSpaceExt_neg_reflect, neg_neg]

/-- **`x₀ < 0`**: `C[f](x₀, x) = −𝓕⁻(e^{−2π|ξ||x₀|} ψ−(ξ)𝓕f(ξ))(x)`, `−ψ− = cauchyMinusSymbol`. -/
theorem cauchyTransformL2_eq_fourierInv_of_neg (f : L2) {q : 𝔼 × ℝ} (hq : q.2 < 0) :
    cauchyTransformL2 m f q = 𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * -q.2)) •
      cauchyMinusSymbol m ξ (((𝓕 f : L2) : 𝔼 → CliffordC m) ξ)) q.1 := by
  rw [cauchyTransformL2_eq_halfSpaceExt_of_neg f hq,
    halfSpaceExt_congr_ae (coeFn_fourier_cauchyMinusL2' f)]
  rfl

/-- **[BDKD10, (44), (46), (47)]**: for `x₀ > 0`,
`C[f](x₀, x) = ∫_{S^{m−1}} ψ+(ω) ∫₀^∞ ρ^{m−1} e^{−2π(x₀ − i⟨x, ω⟩)ρ} 𝓕f(ρω) dρ dσ(ω)`, `m ≥ 1`. -/
theorem cauchyTransformL2_eq_integral_sphere (hm : 0 < m) (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m f q = ∫ ω, cauchyPlusSymbol m ω (∫ ρ in Ioi (0 : ℝ), ((ρ : ℂ) ^ (m - 1) *
      Complex.exp (-(2 * π * ((q.2 : ℂ) - ⟪q.1, (ω : 𝔼)⟫_ℝ * Complex.I)) * ρ)) •
        ((𝓕 f : L2) : 𝔼 → CliffordC m) (ρ • (ω : 𝔼))) ∂sphereMeasure m := by
  obtain ⟨C, hC⟩ := (isL2Symbol_cauchyPlusSymbol (m := m)).bdd
  rw [cauchyTransformL2_eq_fourierInv f hq]
  exact fourierInv_exp_smul_clm_eq_integral_sphere hm isL2Symbol_cauchyPlusSymbol.aestronglyMeasurable hC
    (fun ρ hρ ξ => cauchyPlusSymbol_smul_of_pos hρ ξ) (Lp.memLp _) hq q.1

/-- **[BDKD10, (48)]**, with its sign: for `x₀ < 0`,
`C[f](x₀, x) = −∫_{S^{m−1}} ψ−(ω) ∫₀^∞ ρ^{m−1} e^{−2π(−x₀ − i⟨x, ω⟩)ρ} 𝓕f(ρω) dρ dσ(ω)`,
`ψ− = −cauchyMinusSymbol`, `m ≥ 1`. -/
theorem cauchyTransformL2_eq_integral_sphere_of_neg (hm : 0 < m) (f : L2) {q : 𝔼 × ℝ}
    (hq : q.2 < 0) :
    cauchyTransformL2 m f q = -∫ ω, (-cauchyMinusSymbol m ω) (∫ ρ in Ioi (0 : ℝ),
      ((ρ : ℂ) ^ (m - 1) * Complex.exp (-(2 * π * (((-q.2 : ℝ) : ℂ) - ⟪q.1, (ω : 𝔼)⟫_ℝ * Complex.I)) * ρ)) •
        ((𝓕 f : L2) : 𝔼 → CliffordC m) (ρ • (ω : 𝔼))) ∂sphereMeasure m := by
  obtain ⟨C, hC⟩ := (isL2Symbol_cauchyMinusSymbol (m := m)).bdd
  have hq' : 0 < -q.2 := by linarith
  simp only [neg_apply, integral_neg, neg_neg]
  rw [cauchyTransformL2_eq_fourierInv_of_neg f hq]
  exact fourierInv_exp_smul_clm_eq_integral_sphere hm isL2Symbol_cauchyMinusSymbol.aestronglyMeasurable
    hC (fun ρ hρ ξ => cauchyMinusSymbol_smul_of_pos hρ ξ) (Lp.memLp _) hq' q.1

/-! ## The other halves of (38)–(39) -/

/-- **[BDKD10, (38)]**: `C[C⁺f] = C[f]` in `ℝ₊^{m+1}`, `m ≥ 1`. -/
theorem cauchyTransformL2_cauchyPlusL2_of_pos (hm : 0 < m) (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m (cauchyPlusL2 m f) q = cauchyTransformL2 m f q := by
  rw [cauchyTransformL2_eq_halfSpaceExt _ hq, cauchyTransformL2_eq_halfSpaceExt _ hq,
    cauchyPlusL2_cauchyPlusL2 hm]

/-- **[BDKD10, (39)]**: `C[−C⁻f] = C[f]` in `ℝ₋^{m+1}`, `m ≥ 1`. -/
theorem cauchyTransformL2_neg_cauchyMinusL2_of_neg (hm : 0 < m) (f : L2) {q : 𝔼 × ℝ}
    (hq : q.2 < 0) : cauchyTransformL2 m (-cauchyMinusL2 m f) q = cauchyTransformL2 m f q := by
  have h := neg_cauchyMinusL2_neg_cauchyMinusL2 hm f
  rw [cauchyTransformL2_eq_halfSpaceExt_of_neg _ hq, cauchyTransformL2_eq_halfSpaceExt_of_neg _ hq,
    neg_inj.1 h]

/-- **Some Cauchy integral does not vanish in `ℝ₋^{m+1}`**, `m ≥ 1`. -/
theorem exists_cauchyTransformL2_ne_zero_of_neg (hm : 0 < m) :
    ∃ (f : L2) (q : 𝔼 × ℝ), q.2 < 0 ∧ cauchyTransformL2 m f q ≠ 0 := by
  by_contra! h
  have hup : ∀ (g : L2) (q : 𝔼 × ℝ), 0 < q.2 → cauchyTransformL2 m g q = 0 := fun g q hq => by
    rw [cauchyTransformL2_eq_neg_reflect, h _ _ (by rw [Prod.snd_neg]; linarith), neg_zero]
  have hH : ∀ g ∈ euclideanHardyL2 m, g = 0 := fun g hg =>
    (cauchyTransformL2_hardy_iso hm).2.2 g hg 0 (Submodule.zero_mem _)
      fun q hq => by rw [hup g q hq, hup 0 q hq]
  have hfix : ∀ g : L2, cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g) = -g := fun g => by
    have h1 := hH _ (cauchyPlusL2_mem_euclideanHardyL2 hm g)
    rw [cauchyPlusL2_apply, smul_eq_zero] at h1
    exact eq_neg_of_add_eq_zero_right (h1.resolve_left (by norm_num))
  have h0 : ∀ g : L2, g = 0 := fun g => by
    have h1 := hfix (cliffordL2 m (conjGenZeroOp m) g)
    rw [hilbertL2_conjGenZeroL2, map_neg, conjGenZeroL2_conjGenZeroL2, neg_neg] at h1
    have h2 := hfix g
    rw [h1, map_neg, conjGenZeroL2_conjGenZeroL2, neg_neg] at h2
    have h3 : (2 : ℂ) • g = 0 := by
      rw [two_smul]; nth_rewrite 2 [h2]; exact add_neg_cancel g
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hb : volume (Metric.ball (0 : 𝔼) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hb0 : volume (Metric.ball (0 : 𝔼) 1) ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  obtain ⟨c, hc⟩ := exists_ne (0 : CliffordC m)
  have := h0 (indicatorConstLp 2 measurableSet_ball hb c)
  rw [← norm_eq_zero, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top] at this
  rcases mul_eq_zero.1 this with h3 | h3
  · exact hc (norm_eq_zero.1 h3)
  · exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hb0 hb) _).ne' h3

/-- **[BDKD10, (48)], as printed, fails**: without the sign, `C[f] = ∫ ψ− 𝓛[ρ^{m−1}𝓕f(ρω)](−x₀ − i⟨x, ω⟩)`
on `x₀ < 0` would make `C[f] = −C[f]` there, while some `C[f]` does not vanish in `ℝ₋^{m+1}` (`m = 1`). -/
theorem not_forall_cauchyTransformL2_eq_integral_sphere_of_neg_printed :
    ¬ ∀ (m : ℕ), 0 < m → ∀ (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (q : EuclideanSpace ℝ (Fin m) × ℝ), q.2 < 0 →
      cauchyTransformL2 m f q = ∫ ω, (-cauchyMinusSymbol m ω) (∫ ρ in Ioi (0 : ℝ),
        ((ρ : ℂ) ^ (m - 1) * Complex.exp (-(2 * π * (((-q.2 : ℝ) : ℂ) -
          ⟪q.1, (ω : EuclideanSpace ℝ (Fin m))⟫_ℝ * Complex.I)) * ρ)) •
          ((𝓕 f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
            EuclideanSpace ℝ (Fin m) → CliffordC m) (ρ • (ω : EuclideanSpace ℝ (Fin m))))
        ∂sphereMeasure m := by
  intro h
  obtain ⟨f, q, hq, hne⟩ := exists_cauchyTransformL2_ne_zero_of_neg (m := 1) one_pos
  have h1 := h 1 one_pos f q hq
  have h2 := cauchyTransformL2_eq_integral_sphere_of_neg one_pos f hq
  rw [← h1] at h2
  apply hne
  have h3 : (2 : ℂ) • cauchyTransformL2 1 f q = 0 := by
    rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-! ## Example 1: the Cauchy–Kowalewski extensions of `C^±[δ]` -/

/-- **[BDKD10, (60)–(63)]**: the Cauchy–Kowalewski extension of `C⁺[δ] = 𝓕⁻[ψ+]` to `x₀ > 0`,
`𝓕⁻(e^{−2π|ξ|x₀}ψ+)(x) = ∫_{S^{m−1}} 𝓛[ρ^{m−1}](2π(x₀ − i⟨x, ω⟩))ψ+(ω) dσ(ω)
= (m − 1)!/(2π)^m ∫_{S^{m−1}} (x₀ − i⟨x, ω⟩)^{−m}ψ+(ω) dσ(ω)`, applied to `w ∈ ℂ_{m+1}`, and that of
`−C⁻[δ] = 𝓕⁻[ψ−]` to `x₀ < 0`, with `−x₀ − i⟨x, ω⟩`, `ψ− = −cauchyMinusSymbol`, `m ≥ 1`. -/
theorem fourierInv_exp_smul_cauchyPlusSymbol (hm : 0 < m) (w : CliffordC m) (x : 𝔼) {x₀ : ℝ}
    (hx₀ : 0 < x₀) :
    (𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * x₀)) • cauchyPlusSymbol m ξ w) x =
        ∫ ω, (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (m - 1) *
          Complex.exp (-(2 * π * ((x₀ : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I)) * ρ)) •
            cauchyPlusSymbol m ω w ∂sphereMeasure m ∧
      𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * x₀)) • cauchyPlusSymbol m ξ w) x =
        (((m - 1).factorial / (2 * π) ^ m : ℝ) : ℂ) • ∫ ω, ((x₀ : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I) ^
          (-(m : ℤ)) • cauchyPlusSymbol m ω w ∂sphereMeasure m) ∧
    (𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * x₀)) • (-cauchyMinusSymbol m ξ) w) x =
        ∫ ω, (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (m - 1) *
          Complex.exp (-(2 * π * ((x₀ : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I)) * ρ)) •
            (-cauchyMinusSymbol m ω) w ∂sphereMeasure m ∧
      𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * x₀)) • (-cauchyMinusSymbol m ξ) w) x =
        (((m - 1).factorial / (2 * π) ^ m : ℝ) : ℂ) • ∫ ω, ((x₀ : ℂ) - ⟪x, (ω : 𝔼)⟫_ℝ * Complex.I) ^
          (-(m : ℤ)) • (-cauchyMinusSymbol m ω) w ∂sphereMeasure m) := by
  obtain ⟨C, hC⟩ := (isL2Symbol_cauchyPlusSymbol (m := m)).bdd
  obtain ⟨D, hD⟩ := (isL2Symbol_cauchyMinusSymbol (m := m)).bdd
  refine ⟨fourierInv_exp_smul_homogeneous hm
      (isL2Symbol_cauchyPlusSymbol.aestronglyMeasurable.apply_continuousLinearMap w)
      (fun ξ => (cauchyPlusSymbol m ξ).le_of_opNorm_le (hC ξ) w)
      (fun ρ hρ ξ => by rw [cauchyPlusSymbol_smul_of_pos hρ]) hx₀ x,
    fourierInv_exp_smul_homogeneous hm
      (isL2Symbol_cauchyMinusSymbol.aestronglyMeasurable.neg.apply_continuousLinearMap w)
      (fun ξ => (-cauchyMinusSymbol m ξ).le_of_opNorm_le (by rw [norm_neg]; exact hD ξ) w)
      (fun ρ hρ ξ => by rw [Pi.neg_apply, Pi.neg_apply, cauchyMinusSymbol_smul_of_pos hρ]) hx₀ x⟩

/-! ## (66): the odd plane wave integral -/

section planeWave

variable {n : ℕ}

private theorem planeWaveHom_neg (η : unitSphere n) (z : ℂ) :
    planeWaveHom (linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ) η) z =
      planeWaveHom η ((starRingEnd ℂ) z) := by
  rw [planeWaveHom_apply, planeWaveHom_apply]
  simp [linearIsometrySphereHomeomorph, map_neg, Complex.conj_re, Complex.conj_im, sub_eq_add_neg]

/-- **[BDKD10, (66)]**, in the CK model: `∫_{S^{n−1}} ω (x₀ + ⟨x, ω⟩ω)^{−n} dσ(ω) = 0`, the factor
`(x₀ + ⟨x, ω⟩ω)^{−n}` read as `ψ_ω((x₀ − i⟨x, ω⟩)^{−n})` as in [BDKD10, (67)–(68)]: the integrand is
odd under `ω ↦ −ω`. -/
theorem integral_ι_mul_planeWaveHom_eq_zero (p : ℝ × EuclideanPoint n) :
    ∫ η, euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (spherePoint η) * planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * Complex.I) ^
          (-(n : ℤ)))) ∂sphereMeasure n = 0 := by
  set F : unitSphere n → EuclideanCliffordCoordinates n := fun η =>
    euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n)
      (spherePoint η) * planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * Complex.I) ^
        (-(n : ℤ))))
  have hsp : ∀ η : unitSphere n,
      spherePoint (linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ) η) =
      -spherePoint η := fun η => by
    simp [spherePoint, linearIsometrySphereHomeomorph]
  have hodd : ∀ η : unitSphere n, F (linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ) η) = -F η := by
    intro η
    simp only [F]
    rw [hsp, planeWaveHom_neg, map_neg, neg_mul, map_neg]
    congr 4
    rw [map_zpow₀, map_sub, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I,
      dotProduct_neg, Complex.ofReal_neg, neg_mul_neg]
  have h := integral_comp_linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ) F
  simp only [hodd, integral_neg] at h
  exact neg_eq_self.1 h

end planeWave

end CliffordAnalysis

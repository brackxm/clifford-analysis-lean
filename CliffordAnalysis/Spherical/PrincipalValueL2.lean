/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HarmonicKernelFourier
public import ClassicalAnalysis.Fourier.MultiplierReflection

/-!
# Principal value kernels with bounded symbols on `L²`

[BDKD10, (94)]: a principal value kernel `Pv Ω(ω)/r^m` whose tempered extension `K` has the Fourier
symbol `σ(ξ/|ξ|)` with `σ` continuous (`HasPrincipalValueFourier`) acts on `L²(ℝᵐ)` as the Fourier
multiplier `T_σ`: `T_σ f = K ∗ f` on Schwartz functions, `‖T_σ g‖ ≤ C‖g‖`, and `T_σ` commutes with
translations and dilations (`HasPrincipalValueFourier.l2`, from
`fourierMultiplierL2_temperedConvolve`). For the generalized Hilbert kernels of [BDKD05b],
`T_{−m−p,p} = Pv P_p(ω)/r^m`, `U_{−m−p,p} = Pv ωP_p(ω)/r^m`, `V_{−m−p,p} = Pv P_p(ω)ω/r^m`,
`W_{−m−p,p} = Pv ωP_p(ω)ω/r^m`, read through every functional `ℓ`, the symbols of [BDKD10, (90)–(93)]
are continuous, whence `T_{−m−p,p} ∗ f`, …, `W_{−m−p,p} ∗ f` are bounded on `L²` with the analogues of
P(1)–P(3) (`IsVectorMonogenicHomogeneous.l2_T`, `l2_U`, `l2_V`, `l2_W`). Of [BDKD10, §3.1]'s remarks:
"it will not be unitary" fails at `m = 2`, `p = 1` (`not_forall_not_unitary_hilbertT_printed`), and
"neither does it commute with the Dirac operator" holds: the symbol `P_p(ω)` does not commute with `ω`
unless `P_p = 0` (`IsVectorMonogenicHomogeneous.exists_mul_ι_ne`, from Lagrange's identity, `∂·P_p = 0`
and Euler's identity).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology ClassicalAnalysis
open scoped ContDiff SchwartzMap FourierTransform

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)
local notation "𝐠" => euclideanCliffordGenerator
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **A principal value kernel with a continuous symbol on `L²`** [BDKD10, (94)]: if
`F[Pv Ω(ω)/r^m] = σ(ξ/|ξ|)` with `σ` continuous, its tempered extension `K` gives, with the symbol
`σ(ξ/|ξ|)`, the Fourier multiplier `T` on `L²(ℝᵐ)`: `Tf = K ∗ f` for Schwartz `f`, `T` bounded,
translation and dilation invariant. -/
theorem HasPrincipalValueFourier.l2 {Ω : EuclideanPoint m → ℝ} {σ : EuclideanPoint m → ℂ}
    (h : HasPrincipalValueFourier m Ω σ) (hσ : Continuous σ) :
    ∃ K : 𝓢'(𝔼, ℂ),
      (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
            euclideanNorm y ^ (-(m : ℝ)) * (Ω ((euclideanNorm y)⁻¹ • y) * φ y) : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
      (∀ f : 𝓢(𝔼, ℂ), (fourierMultiplierL2 (fun ξ => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)))
        (f.toLp 2) : 𝔼 → ℂ) =ᵐ[volume] temperedConvolve K f) ∧
      (∃ C, ∀ g : Lp ℂ 2 (volume : Measure 𝔼),
        ‖fourierMultiplierL2 (fun ξ => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) g‖ ≤ C * ‖g‖) ∧
      (∀ (a : 𝔼) (g : Lp ℂ 2 (volume : Measure 𝔼)),
        fourierMultiplierL2 (fun ξ => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) (translateL2 a g) =
          translateL2 a (fourierMultiplierL2 (fun ξ => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) g)) ∧
      ∀ {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure 𝔼)),
        fourierMultiplierL2 (fun ξ => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) (dilationL2 𝔼 ℂ ha g) =
          dilationL2 𝔼 ℂ ha (fourierMultiplierL2 (fun ξ => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) g) := by
  obtain ⟨K, hpv, hF⟩ := h
  have hσe : Continuous fun y : 𝔼 => σ (euclideanSpaceEquiv m y) :=
    hσ.comp (euclideanSpaceEquiv m).continuous
  have hsm : Measurable fun ξ : 𝔼 => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) :=
    hσe.measurable.comp (measurable_norm.inv.smul measurable_id)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔼) 1).exists_bound_of_continuousOn hσe.continuousOn
  have hsC : ∀ ξ : 𝔼, ‖σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))‖ ≤ C := fun ξ => hC _ (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)])
  have hK : IsFunctionDist (𝓕 K) fun ξ : 𝔼 => σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) := fun ψ =>
    ⟨ψ.integrable.bdd_mul hsm.aestronglyMeasurable (Eventually.of_forall hsC),
      (TemperedDistribution.fourier_apply K ψ).trans (hF ψ)⟩
  have hh : ∀ t : ℝ, 0 < t → ∀ ξ : 𝔼,
      σ (euclideanSpaceEquiv m (‖t • ξ‖⁻¹ • (t • ξ))) = σ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) :=
    fun t ht ξ => by
      rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv, mul_comm t⁻¹, mul_assoc,
        inv_mul_cancel₀ ht.ne', mul_one]
  obtain ⟨h1, h2, h3, h4⟩ := fourierMultiplierL2_temperedConvolve hsm hsC hK
  exact ⟨K, hpv, h1, ⟨C, h2⟩, h3, h4 hh⟩

private theorem continuous_dual_of_cliffordSmooth {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Continuous fun x => ℓ (f x) := by
  have h := (LinearMap.continuous_of_finiteDimensional
    (ℓ ∘ₗ (euclideanCliffordCoordinateEquiv m).symm.toLinearMap)).comp hf.continuous
  convert h using 1
  funext x
  simp

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **[BDKD10, (90), (94)]**: `T_{−m−p,p} ∗ f` is bounded on `L²` and keeps P(1)–P(2), `p ≥ 1`, read
through `ℓ`. -/
theorem l2_T (hm : 0 < m) (hp : 1 ≤ p) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ K : 𝓢'(𝔼, ℂ),
      (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
            euclideanNorm y ^ (-(m : ℝ)) * (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • 𝐠 k) * φ y) :
              ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
      (∀ f : 𝓢(𝔼, ℂ), (fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) (f.toLp 2) : 𝔼 → ℂ) =ᵐ[volume]
          temperedConvolve K f) ∧
      (∃ C, ∀ g : Lp ℂ 2 (volume : Measure 𝔼), ‖fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) g‖ ≤ C * ‖g‖) ∧
      (∀ (a : 𝔼) (g : Lp ℂ 2 (volume : Measure 𝔼)), fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) (translateL2 a g) =
        translateL2 a (fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) g)) ∧
      ∀ {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure 𝔼)), fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) (dilationL2 𝔼 ℂ ha g) =
        dilationL2 𝔼 ℂ ha (fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) g) := by
  exact (hP.hasPrincipalValueFourier_T hm hp ℓ).l2
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_dual_of_cliffordSmooth hP.cliffordSmooth_vector ℓ)))

/-- **[BDKD10, (91), (94)]**: `U_{−m−p,p} ∗ f` is bounded on `L²` and keeps P(1)–P(2), read through
`ℓ`. -/
theorem l2_U (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ K : 𝓢'(𝔼, ℂ),
      (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
            euclideanNorm y ^ (-(m : ℝ)) * (ℓ (ιₘ ((euclideanNorm y)⁻¹ • y) *
              ∑ k, P k ((euclideanNorm y)⁻¹ • y) • 𝐠 k) * φ y) : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
      (∀ f : 𝓢(𝔼, ℂ), (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k))
          (f.toLp 2) : 𝔼 → ℂ) =ᵐ[volume] temperedConvolve K f) ∧
      (∃ C, ∀ g : Lp ℂ 2 (volume : Measure 𝔼), ‖fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k))
          g‖ ≤ C * ‖g‖) ∧
      (∀ (a : 𝔼) (g : Lp ℂ 2 (volume : Measure 𝔼)), fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k))
          (translateL2 a g) =
        translateL2 a (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k))
          g)) ∧
      ∀ {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure 𝔼)), fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k))
          (dilationL2 𝔼 ℂ ha g) =
        dilationL2 𝔼 ℂ ha (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k))
          g) := by
  have h := hP.hasPrincipalValueFourier_U hm ℓ
  rw [← horvathConst_add_one] at h
  exact h.l2 (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_dual_of_cliffordSmooth (CliffordSmooth.mul cliffordSmooth_ι hP.cliffordSmooth_vector) ℓ)))

/-- **[BDKD10, (92), (94)]**: `V_{−m−p,p} ∗ f` is bounded on `L²` and keeps P(1)–P(2), read through
`ℓ`. -/
theorem l2_V (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ K : 𝓢'(𝔼, ℂ),
      (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
            euclideanNorm y ^ (-(m : ℝ)) * (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • 𝐠 k) *
              ιₘ ((euclideanNorm y)⁻¹ • y)) * φ y) : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
      (∀ f : 𝓢(𝔼, ℂ), (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          (f.toLp 2) : 𝔼 → ℂ) =ᵐ[volume] temperedConvolve K f) ∧
      (∃ C, ∀ g : Lp ℂ 2 (volume : Measure 𝔼), ‖fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          g‖ ≤ C * ‖g‖) ∧
      (∀ (a : 𝔼) (g : Lp ℂ 2 (volume : Measure 𝔼)), fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          (translateL2 a g) =
        translateL2 a (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          g)) ∧
      ∀ {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure 𝔼)), fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          (dilationL2 𝔼 ℂ ha g) =
        dilationL2 𝔼 ℂ ha (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          g) := by
  have h := hP.hasPrincipalValueFourier_V hm ℓ
  rw [← horvathConst_add_one] at h
  exact h.l2 (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_dual_of_cliffordSmooth (CliffordSmooth.mul hP.cliffordSmooth_vector cliffordSmooth_ι) ℓ)))

/-- **[BDKD10, (93), (94)]**: `W_{−m−p,p} ∗ f` is bounded on `L²` and keeps P(1)–P(2), `p ≥ 1`, read
through `ℓ`. -/
theorem l2_W (hm : 0 < m) (hp : 1 ≤ p) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ K : 𝓢'(𝔼, ℂ),
      (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
            euclideanNorm y ^ (-(m : ℝ)) * (ℓ (ιₘ ((euclideanNorm y)⁻¹ • y) *
              (∑ k, P k ((euclideanNorm y)⁻¹ • y) • 𝐠 k) * ιₘ ((euclideanNorm y)⁻¹ • y)) * φ y) :
                ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
      (∀ f : 𝓢(𝔼, ℂ), (fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) (f.toLp 2) : 𝔼 → ℂ)
          =ᵐ[volume] temperedConvolve K f) ∧
      (∃ C, ∀ g : Lp ℂ 2 (volume : Measure 𝔼), ‖fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) g‖ ≤ C * ‖g‖) ∧
      (∀ (a : 𝔼) (g : Lp ℂ 2 (volume : Measure 𝔼)), fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) (translateL2 a g) =
        translateL2 a (fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) g)) ∧
      ∀ {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure 𝔼)), fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) (dilationL2 𝔼 ℂ ha g) =
        dilationL2 𝔼 ℂ ha (fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k) * ιₘ (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • 𝐠 k)) g) := by
  have hc : Continuous fun x => ℓ ((-(p : ℝ)) • (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x) +
      ((m : ℝ) - 2) • ∑ k, P k x • 𝐠 k) := by
    simp only [map_add, map_smul, smul_eq_mul]
    exact (continuous_const.mul (continuous_dual_of_cliffordSmooth hP.cliffordSmooth_sandwich ℓ)).add
      (continuous_const.mul (continuous_dual_of_cliffordSmooth hP.cliffordSmooth_vector ℓ))
  exact (hP.hasPrincipalValueFourier_W hm hp ℓ).l2
    (continuous_const.mul (Complex.continuous_ofReal.comp hc))

end IsVectorMonogenicHomogeneous

/-- **[BDKD10, §3.1, p. 17], "it will not be unitary", fails** (the claim of [BDKD05bb] after (5.5)):
the symbol `σ = c i^{−p}π^{m/2}Γ(p/2)/Γ((m + p)/2) P_p(ω)` of `cT_{−m−p,p} ∗` (from (90)) satisfies
`σ^†σ = |c h|² P̄_p(ω)P_p(ω) = 1` on the sphere for `m = 2`, `p = 1`, `P = x₂e₁ + x₁e₂` and
`c = h⁻¹`: then `|P(ω)| = 1` and the multiplier is unitary on `L²(ℝ²; ℂ ⊗ ℝ_{0,2})`. -/
theorem not_forall_not_unitary_hilbertT_printed :
    ¬ ∀ (m p : ℕ) (P : Fin m → EuclideanPoint m → ℝ), IsVectorMonogenicHomogeneous p P → 0 < m →
      1 ≤ p → ¬ ∃ c : ℂ, c ≠ 0 ∧ ∀ x : EuclideanPoint m, euclideanNorm x = 1 →
        ‖c * horvathConst m p‖ ^ 2 • (cliffordConj (∑ k, P k x • euclideanCliffordGenerator k) *
          ∑ k, P k x • euclideanCliffordGenerator k) = 1 := by
  intro h
  have hne : horvathConst 2 1 ≠ 0 := by
    unfold horvathConst
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)) (Complex.ofReal_ne_zero.2 ?_)
    have h1 : 0 < Real.Gamma (((1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have h2 : 0 < Real.Gamma ((((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  refine h 2 1 gradientProductPlane isVectorMonogenicHomogeneous_gradientProductPlane two_pos le_rfl
    ⟨(horvathConst 2 1)⁻¹, inv_ne_zero hne, fun x hx => ?_⟩
  rw [inv_mul_cancel₀ hne, norm_one, one_pow, one_smul]
  have hv : ∑ k, gradientProductPlane k x • euclideanCliffordGenerator k =
      CliffordAlgebra.ι (euclideanQuadraticForm 2) ![x 1, x 0] := by
    rw [ι_eq_sum_smul_generator]
    simp [Fin.sum_univ_two, gradientProductPlane, euclideanCliffordGenerator]
  have hs : ∑ k, (![x 1, x 0] : Fin 2 → ℝ) k ^ 2 = 1 := by
    have := euclideanNormSq_eq_one hx
    simp only [euclideanNormSq, Fin.sum_univ_two] at this
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  rw [hv, cliffordConj_ι, neg_mul, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, hs,
    map_neg, map_one, neg_neg]

/-- Lagrange's identity, with both indices running over all of `Fin m`. -/
private theorem sum_sum_sub_sq (u x : Fin m → ℝ) :
    ∑ i, ∑ j, (u i * x j - u j * x i) ^ 2 =
      2 * ((∑ i, u i ^ 2) * (∑ j, x j ^ 2) - (∑ i, u i * x i) ^ 2) := by
  have e : ∀ i j, (u i * x j - u j * x i) ^ 2 =
      u i ^ 2 * x j ^ 2 + u j ^ 2 * x i ^ 2 - 2 * ((u i * x i) * (u j * x j)) := fun i j => by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  ring

/-- Two commuting vectors of `ℝ_{0,m}` are parallel: `uv = vu` gives `uᵢvⱼ = uⱼvᵢ`. -/
private theorem coord_mul_eq_of_ι_mul_comm {u v : Fin m → ℝ} (h : ιₘ u * ιₘ v = ιₘ v * ιₘ u) (i j : Fin m) :
    u i * v j = u j * v i := by
  have h1 := ι_mul_ι_add_ι_mul_ι u v
  rw [← h, ← two_mul] at h1
  have huv : ιₘ u * ιₘ v = algebraMap ℝ _ (-(u ⬝ᵥ v)) := by
    have h2 : (2 : ℝ) • (ιₘ u * ιₘ v) = (2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra m) (-(u ⬝ᵥ v)) := by
      rw [two_smul, ← two_mul, h1, two_smul, ← map_add]
      congr 1; ring
    exact smul_right_injective _ two_ne_zero h2
  have hsq : ∀ w : Fin m → ℝ, ιₘ w * ιₘ w = algebraMap ℝ _ (-∑ k, w k ^ 2) := fun w => by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum]
  have key : algebraMap ℝ (EuclideanCliffordAlgebra m) ((∑ k, u k ^ 2) * (∑ k, v k ^ 2)) =
      algebraMap ℝ _ ((u ⬝ᵥ v) ^ 2) := by
    have e1 : (ιₘ u * ιₘ v) * (ιₘ v * ιₘ u) = algebraMap ℝ _ ((∑ k, u k ^ 2) * (∑ k, v k ^ 2)) := by
      rw [mul_assoc, ← mul_assoc (ιₘ v), hsq v, Algebra.commutes, ← mul_assoc, hsq u, ← map_mul]
      congr 1; ring
    have e2 : (ιₘ u * ιₘ v) * (ιₘ v * ιₘ u) = algebraMap ℝ _ ((u ⬝ᵥ v) ^ 2) := by
      rw [← h, huv, ← map_mul]; congr 1; ring
    rw [← e1, e2]
  have key' : (∑ k, u k ^ 2) * (∑ k, v k ^ 2) = (∑ k, u k * v k) ^ 2 := by
    have := (algebraMap ℝ (EuclideanCliffordAlgebra m)).injective key
    simpa [dotProduct] using this
  have hz := sum_sum_sub_sq u v
  rw [key', sub_self, mul_zero] at hz
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg (u i * v j - u j * v i))).1 hz i (Finset.mem_univ _)
  have h00 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u i * v j - u j * v i))).1 h0 j
    (Finset.mem_univ _)
  nlinarith [sq_nonneg (u i * v j - u j * v i)]

private theorem coordDeriv_mul_apply {f g : EuclideanPoint m → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin m) (y : EuclideanPoint m) :
    coordDeriv i (fun y => f y * g y) y = coordDeriv i f y * g y + f y * coordDeriv i g y := by
  rw [coordDeriv, fderiv_fun_mul (hf y) (hg y)]
  simp [coordDeriv]
  ring

/-- **[BDKD10, §3.1, p. 17]**: `T_{−m−p,p} ∗` does not commute with the Dirac operator: its symbol
`P_p(ω)` (90) does not commute with the symbol `ω` of `∂`, `P_p ≠ 0`, `p + m ≥ 2`. Else `P_p(x) ∥ x`,
`Pᵢxⱼ = Pⱼxᵢ`, and differentiating, with `∑ₖ ∂ₖPₖ = 0` and Euler's `∑ᵢ xᵢ∂ᵢPₖ = pPₖ`, `Pₖ = (p + m)Pₖ`. -/
theorem IsVectorMonogenicHomogeneous.exists_mul_ι_ne {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (hpm : 2 ≤ p + m) (hne : ∃ k x, P k x ≠ 0) :
    ∃ x : EuclideanPoint m, (∑ k, P k x • 𝐠 k) * ιₘ x ≠ ιₘ x * ∑ k, P k x • 𝐠 k := by
  by_contra! h
  have hpar : ∀ x i j, P i x * x j = P j x * x i := fun x i j => by
    have hx := h x
    rw [show (∑ k, P k x • 𝐠 k) = ιₘ (fun k => P k x) from (ι_eq_sum_smul_generator _).symm] at hx
    exact coord_mul_eq_of_ι_mul_comm hx i j
  have hdiv : ∀ x, ∑ k, coordDeriv k (P k) x = 0 := fun x => by
    have hs := congrArg₂ (· + ·) (hP.left_coord x) (hP.right_coord x)
    simp only [add_zero, ← Finset.sum_add_distrib, ← smul_add, euclideanCliffordGenerator,
      ι_mul_ι_add_ι_mul_ι, Algebra.algebraMap_eq_smul_one, smul_smul, ← Finset.sum_smul] at hs
    have h0 := (smul_eq_zero.1 hs).resolve_right euclideanClifford_one_ne_zero
    have hd : ∀ j k : Fin m, standardBasisVector j ⬝ᵥ standardBasisVector k = if j = k then 1 else 0 :=
      fun j k => by simp [standardBasisVector, dotProduct, Pi.single_apply, eq_comm]
    simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h0
    rw [← Finset.sum_mul] at h0
    linarith
  have key : ∀ k x, ((p : ℝ) + m - 1) * P k x = 0 := fun k x => by
    have hd : ∀ i, Differentiable ℝ (P i) := fun i => (hP.contDiff i).differentiable (by simp)
    have hc : ∀ j, Differentiable ℝ (fun y : EuclideanPoint m => y j) := fun j => differentiable_apply j
    have hder : ∀ i, coordDeriv i (fun y => P i y * y k) x = coordDeriv i (fun y => P k y * y i) x :=
      fun i => by rw [show (fun y => P i y * y k) = fun y => P k y * y i from funext fun y => hpar y i k]
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hder i
    simp only [coordDeriv_mul_apply (hd _) (hc _), coordDeriv_apply_coord, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul,
      hdiv x, zero_mul, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have he := euler_of_homogeneous (hd k) (hP.homogeneous k) x
    simp only [mul_comm (x _)] at he
    rw [he] at hsum
    linarith
  obtain ⟨k, x, hkx⟩ := hne
  have h2 : (2 : ℝ) ≤ p + m := by exact_mod_cast hpm
  exact hkx ((mul_eq_zero.1 (key k x)).resolve_left (by linarith))

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.EvenCliffordFourierKernel
public import CliffordAnalysis.Transform.CliffordHermiteMonogenicOperators
public import ClassicalAnalysis.DiracWeyl.DiracWeylFourierPair

/-!
# The Clifford–Fourier pair `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ))`: spectrum and operational calculus

[BDeSS09b, §4.4, pp. 41–46] normalizes the Clifford–Fourier transform as
`𝓕_{𝓗^±} = exp(−iπ/2 𝓗^±)` with `𝓗^+ = O₁ = 𝓗 + Γ` and `𝓗^− = O₂ − m = 𝓗 − Γ`, the operator
`evenCliffordFourierL2 hm (±1)` of `Transform/EvenCliffordFourierOperators.lean` on `L²(ℝᵐ; ℂ_m)`
and `evenCliffordFourierSeries m (±1)` on the span `𝒟` of the Clifford–Hermite functions; the
transform of [BDeSS05b] (`cliffordFourierPlus`, `cliffordFourierMinus`, with `O_{1,2} − m/2`) is
`e^{±iπm/4}` times it.  This module carries the results of [BDeSS05b] over to this
normalization, in which they read as the survey prints them:

* **the spectrum** — `oscillatorEigen_add_gamma`, `oscillatorEigen_sub_gamma`: the eigenvalues
  `C^+_{s,k} = C_{s,k}` and `C^−_{s,k} = C_{s+1,k} − m` (`s + 2k` for even `s`, `s + 1 − m` for
  odd `s`, `positionPowerDiracConstant_succ_sub_natCast`) of `𝓗 ± Γ`;
  `opTwo_sub_natCast_cliffordHermiteFunction`; `evenCliffordFourierEigen_one`, `_neg_one`, and the
  eigenvalue equations `evenCliffordFourierL2_one_cliffordHermiteFunction`, … (Corollary 4.1);
  `hasSum_evenCliffordFourierL2_one`, `_neg_one` — the series representation;
* **(4.13)** — `evenCliffordFourierL2_eq_comp`: `𝓕_{𝓗^±} = exp(∓iπ/2 Γ) 𝓕 = 𝓕 exp(∓iπ/2 Γ)`;
  `evenCliffordFourierL2_toLp` — the integral representation; `cliffordFourierSqrtL2` —
  `√𝓕_{𝓗^±} = exp(−iπ/4 𝓗^±)` and the factorization `𝓕 = √𝓕_{𝓗^+} √𝓕_{𝓗^−}`
  (`cliffordFourierSqrtL2_comp`); `evenCliffordFourierL2_inverse` — the inversion;
  `evenCliffordFourierL2_diagram` — the diagram;
* **the relation with [BDeSS05b]** — `evenCliffordFourierL2_one_eq_smul`, `_neg_one_eq_smul`
  (`𝓕_{𝓗^±} = e^{∓iπm/4} 𝓕^{[BDeSS05b]}_{𝓗^±}`) and their power-series forms
  `evenCliffordFourierSeries_one_eq_smul`, `_neg_one_eq_smul`;
* **Proposition 4.7** — linearity with right Clifford coefficients
  (`evenCliffordFourierL2_rightMul`), the change of scale (`evenCliffordFourierL2_dilationL2`),
  the multiplication, differentiation and mixed product rules on `𝒟`, with the factors `(∓i)ᵐ`
  (`evenCliffordFourierSeries_pos`, `_dirac`, `_pos_pow_two_mul`, …); the (anti-)invariance of
  `Γ − m/2` and `E + m/2` (`evenCliffordFourierSeries_gammaShift`, `_eulerShift`);
  `evenCliffordFourierSeries_eq_opExpSeries` — (4.13) as power series on `𝒟`;
  `opExpSeries_natCast_sub_one_sub_gamma` — `exp(−it(m − 1 − Γ)) = e^{−it(m−1)} exp(itΓ)` on `𝒟`;
* **Proposition 4.8** — `evenCliffordFourierL2_of_isRadial`: `𝓕_{𝓗^±}[f] = 𝓕[f]` for radial `f`;
  `cliffordFourierGammaDist` — `exp(∓iπ/2 Γ) 𝓕[T]` on tempered distributions, with
  `𝓕_{𝓗^±}[δ] = (2π)^{−m/2}` and `𝓕_{𝓗^±}[1] = (2π)^{m/2} δ`;
* **Proposition 4.6** — `inner_toLp_map_eq_of_eigen`, `inner_toLp_map_self_nonneg_of_eigen`: an
  operator of `𝓢(ℝᵐ; ℂ_m)` diagonal on the `φ_{s,P}` with real eigenvalues is symmetric on `𝒟` for
  the `L²` inner product, and nonnegative when the eigenvalues are.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## The spectrum of `𝓗^± = 𝓗 ± Γ` -/

/-- **`C^+_{s,k} = C_{s,k}`**: `(s + k) + γ_{s,k} = C_{s,m,k}`. -/
theorem oscillatorEigen_add_gamma (s k : ℕ) :
    oscillatorEigen (s, k) + cliffordHermiteGammaEigenvalue m k s = positionPowerDiracConstant m k s := by
  unfold oscillatorEigen cliffordHermiteGammaEigenvalue positionPowerDiracConstant
  by_cases hs : Even s <;> simp only [hs, ↓reduceIte] <;> push_cast <;> ring

/-- **`C^−_{s,k} = C_{s+1,k} − m`**: `(s + k) − γ_{s,k} = C_{s+1,m,k} − m`. -/
theorem oscillatorEigen_sub_gamma (s k : ℕ) :
    oscillatorEigen (s, k) - cliffordHermiteGammaEigenvalue m k s =
      positionPowerDiracConstant m k (s + 1) - m := by
  unfold oscillatorEigen cliffordHermiteGammaEigenvalue positionPowerDiracConstant
  by_cases hs : Even s <;> simp only [hs, Nat.even_add_one, not_true_eq_false, not_false_eq_true,
    ↓reduceIte] <;> push_cast <;> ring

/-- **`C_{s+1,k} − m = s + 2k` for even `s`, `s + 1 − m` for odd `s`**. -/
theorem positionPowerDiracConstant_succ_sub_natCast (s k : ℕ) :
    positionPowerDiracConstant m k (s + 1) - m =
      if Even s then (s : ℝ) + 2 * k else (s : ℝ) + 1 - m := by
  unfold positionPowerDiracConstant
  by_cases hs : Even s <;> simp only [hs, Nat.even_add_one, not_true_eq_false, not_false_eq_true,
    ↓reduceIte] <;> push_cast <;> ring

/-- **`(O₂ − m) φ_{s,P} = (C_{s+1,k} − m) φ_{s,P}`**. -/
theorem opTwo_sub_natCast_cliffordHermiteFunction {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    ((schwartzDiracWeyl m).opTwo - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m s P) =
      ((positionPowerDiracConstant m k (s + 1) - m : ℝ) : ℂ) • cliffordHermiteFunction m s P := by
  rw [LinearMap.sub_apply, opTwo_cliffordHermiteFunction hP hPm,
    DiracWeylSystem.natCast_eq_smul_one (Module.End ℂ (CliffordSchwartz m)), LinearMap.smul_apply,
    one_apply_eq_self, ← sub_smul]
  push_cast; rfl

/-- **The eigenvalue of `𝓕_{𝓗^+}`**: `exp(−iπ/2 C^+_{s,k})`, `C^+_{s,k} = C_{s,k}`. -/
theorem evenCliffordFourierEigen_one (s k : ℕ) :
    evenCliffordFourierEigen m 1 s k =
      Complex.exp (-(Complex.I * ((π / 2 * positionPowerDiracConstant m k s : ℝ) : ℂ))) := by
  rw [evenCliffordFourierEigen, one_mul, oscillatorEigen_add_gamma]

/-- **The eigenvalue of `𝓕_{𝓗^−}`**: `exp(−iπ/2 C^−_{s,k})`, `C^−_{s,k} = C_{s+1,k} − m`. -/
theorem evenCliffordFourierEigen_neg_one (s k : ℕ) :
    evenCliffordFourierEigen m (-1) s k = Complex.exp (-(Complex.I *
      ((π / 2 * (positionPowerDiracConstant m k (s + 1) - m) : ℝ) : ℂ))) := by
  rw [evenCliffordFourierEigen, neg_one_mul, ← sub_eq_add_neg, oscillatorEigen_sub_gamma]

/-- **Corollary 4.1 for `𝓕_{𝓗^+}`** in `L²`: `𝓕_{𝓗^+}[φ_{s,P}] = exp(−iπ/2 C^+_{s,k}) φ_{s,P}`. -/
theorem evenCliffordFourierL2_one_cliffordHermiteFunction (hm : 0 < m) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm 1 ((cliffordHermiteFunction m s P).toLp 2) =
      Complex.exp (-(Complex.I * ((π / 2 * positionPowerDiracConstant m k s : ℝ) : ℂ))) •
        (cliffordHermiteFunction m s P).toLp 2 := by
  rw [evenCliffordFourierL2_cliffordHermiteFunction hm 1 hP, evenCliffordFourierEigen_one]

/-- **Corollary 4.1 for `𝓕_{𝓗^−}`** in `L²`: `𝓕_{𝓗^−}[φ_{s,P}] = exp(−iπ/2 C^−_{s,k}) φ_{s,P}`. -/
theorem evenCliffordFourierL2_neg_one_cliffordHermiteFunction (hm : 0 < m) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm (-1) ((cliffordHermiteFunction m s P).toLp 2) =
      Complex.exp (-(Complex.I * ((π / 2 * (positionPowerDiracConstant m k (s + 1) - m) : ℝ) : ℂ))) •
        (cliffordHermiteFunction m s P).toLp 2 := by
  rw [evenCliffordFourierL2_cliffordHermiteFunction hm (-1) hP, evenCliffordFourierEigen_neg_one]

/-- **Corollary 4.1 for `𝓕_{𝓗^+}`**, the power series. -/
theorem evenCliffordFourierSeries_one_cliffordHermiteFunction {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierSeries m 1 (cliffordHermiteFunction m s P) =
      Complex.exp (-(Complex.I * ((π / 2 * positionPowerDiracConstant m k s : ℝ) : ℂ))) •
        cliffordHermiteFunction m s P := by
  rw [evenCliffordFourierSeries_cliffordHermiteFunction 1 hP, evenCliffordFourierEigen_one]

/-- **Corollary 4.1 for `𝓕_{𝓗^−}`**, the power series. -/
theorem evenCliffordFourierSeries_neg_one_cliffordHermiteFunction {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierSeries m (-1) (cliffordHermiteFunction m s P) =
      Complex.exp (-(Complex.I * ((π / 2 * (positionPowerDiracConstant m k (s + 1) - m) : ℝ) : ℂ))) •
        cliffordHermiteFunction m s P := by
  rw [evenCliffordFourierSeries_cliffordHermiteFunction (-1) hP, evenCliffordFourierEigen_neg_one]

/-- **The series representation of `𝓕_{𝓗^+}`**:
`𝓕_{𝓗^+}[f] = ∑_{s,k} exp(−iπ/2 C^+_{s,k}) P_{s,k} f`. -/
theorem hasSum_evenCliffordFourierL2_one (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I * ((π / 2 * positionPowerDiracConstant m i.2 i.1 : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (evenCliffordFourierL2 hm 1 f) := by
  rw [evenCliffordFourierL2, cliffordSpectralExp_congr hm
    (ν := fun i => positionPowerDiracConstant m i.2 i.1) (t' := π / 2)
    fun i => by rw [one_mul, oscillatorEigen_add_gamma]]
  exact hasSum_cliffordSpectralExp hm _ _ f

/-- **The series representation of `𝓕_{𝓗^−}`**:
`𝓕_{𝓗^−}[f] = ∑_{s,k} exp(−iπ/2 C^−_{s,k}) P_{s,k} f`. -/
theorem hasSum_evenCliffordFourierL2_neg_one (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I *
      ((π / 2 * (positionPowerDiracConstant m i.2 (i.1 + 1) - m) : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (evenCliffordFourierL2 hm (-1) f) := by
  rw [evenCliffordFourierL2, cliffordSpectralExp_congr hm
    (ν := fun i => positionPowerDiracConstant m i.2 (i.1 + 1) - m) (t' := π / 2)
    fun i => by rw [neg_one_mul, ← sub_eq_add_neg, oscillatorEigen_sub_gamma]]
  exact hasSum_cliffordSpectralExp hm _ _ f

/-! ## (4.13), the integral representation, the square roots, the inversion, the diagram -/

/-- **(4.13)**: `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ)) = exp(∓iπ/2 Γ) 𝓕 = 𝓕 exp(∓iπ/2 Γ)`, `σ = ±1`. -/
theorem evenCliffordFourierL2_eq_comp (hm : 0 < m) (σ : ℝ) :
    evenCliffordFourierL2 hm σ = (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1)
        (σ * (π / 2))).comp (fourierL2 m) ∧
      evenCliffordFourierL2 hm σ = (fourierL2 m).comp (cliffordSpectralExp hm
        (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (σ * (π / 2))) := by
  rw [fourierL2_eq_oscillatorExp hm]
  exact ⟨(cliffordSpectralExp_oscillator_add_gamma hm σ).2, (cliffordSpectralExp_oscillator_add_gamma hm σ).1⟩

/-- **The integral representation**, read through (4.13):
`𝓕_{𝓗^±}[f] = exp(∓iπ/2 Γ)[ξ ↦ (2π)^{−m/2} ∫ e^{−i⟨x, ξ⟩} f(x) dx]`, `f ∈ 𝓢(ℝᵐ; ℂ_m)`. -/
theorem evenCliffordFourierL2_toLp (hm : 0 < m) (σ : ℝ) (f : CliffordSchwartz m) :
    evenCliffordFourierL2 hm σ (f.toLp 2) = cliffordSpectralExp hm
        (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (σ * (π / 2)) ((unitaryFourier _ _ f).toLp 2) ∧
      ∀ ξ, unitaryFourier _ _ f ξ = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
        ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • f x := by
  refine ⟨?_, (cliffordFourierPlus_toLp hm f).2⟩
  rw [(evenCliffordFourierL2_eq_comp hm σ).1, ContinuousLinearMap.comp_apply, fourierL2_apply,
    unitaryFourierL2_toLp]

/-- **The square root `√𝓕_{𝓗^±} = exp(−iπ/4 𝓗^±) = exp(−iπ/4 (𝓗 ± Γ))`** on `L²(ℝᵐ; ℂ_m)`,
`σ = ±1`. -/
def cliffordFourierSqrtL2 (hm : 0 < m) (σ : ℝ) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 4)

/-- **The square roots**: `√𝓕_{𝓗^+} √𝓕_{𝓗^−} = √𝓕_{𝓗^−} √𝓕_{𝓗^+} = exp(−iπ/4 (𝓗^+ + 𝓗^−))
= exp(−iπ/2 𝓗) = 𝓕`, and `(√𝓕_{𝓗^±})² = 𝓕_{𝓗^±}`. -/
theorem cliffordFourierSqrtL2_comp (hm : 0 < m) (σ : ℝ) :
    (cliffordFourierSqrtL2 hm 1).comp (cliffordFourierSqrtL2 hm (-1)) =
        cliffordSpectralExp hm (fun i => (oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1) +
          (oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)) (π / 4) ∧
      (cliffordFourierSqrtL2 hm (-1)).comp (cliffordFourierSqrtL2 hm 1) =
        cliffordSpectralExp hm (fun i => (oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1) +
          (oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)) (π / 4) ∧
      cliffordSpectralExp hm (fun i => (oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1) +
          (oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)) (π / 4) = fourierL2 m ∧
      (cliffordFourierSqrtL2 hm σ).comp (cliffordFourierSqrtL2 hm σ) = evenCliffordFourierL2 hm σ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cliffordFourierSqrtL2, cliffordFourierSqrtL2, cliffordSpectralExp_comp hm (t'' := π / 4)
      (κ := fun i => (oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1) +
        (oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)) fun i => by ring]
  · rw [cliffordFourierSqrtL2, cliffordFourierSqrtL2, cliffordSpectralExp_comp hm (t'' := π / 4)
      (κ := fun i => (oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1) +
        (oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)) fun i => by ring]
  · rw [fourierL2_eq_oscillatorExp hm, oscillatorExp]
    exact cliffordSpectralExp_congr hm fun i => by ring
  · rw [cliffordFourierSqrtL2, evenCliffordFourierL2, cliffordSpectralExp_comp hm (t'' := π / 2)
      (κ := fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1) fun i => by ring]

/-- **The inversion**: `(𝓕_{𝓗^±})^{−1} = exp(iπ/2 𝓗^±) = exp(±iπ/2 Γ) 𝓕^{−1}`, `σ = ±1`. -/
theorem evenCliffordFourierL2_inverse (hm : 0 < m) (σ : ℝ) :
    (evenCliffordFourierL2 hm σ).comp (cliffordSpectralExp hm
        (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1) (-(π / 2))) =
        ContinuousLinearMap.id ℂ _ ∧
      (cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (-(π / 2))).comp (evenCliffordFourierL2 hm σ) = ContinuousLinearMap.id ℂ _ ∧
      ∀ f, cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
          (-(π / 2)) f = cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1)
            (-(σ * (π / 2))) ((unitaryFourierL2 _ _).symm f) := by
  refine ⟨?_, ?_, fun f => ?_⟩
  · rw [evenCliffordFourierL2, cliffordSpectralExp_comp hm (t'' := 0) fun i => by ring,
      cliffordSpectralExp_zero]
  · rw [evenCliffordFourierL2, cliffordSpectralExp_comp hm (t'' := 0) fun i => by ring,
      cliffordSpectralExp_zero]
  · have hF : fourierL2 m ((unitaryFourierL2 _ _).symm f) = f :=
      (unitaryFourierL2 _ _).apply_symm_apply f
    conv_lhs => rw [← hF]
    rw [← ContinuousLinearMap.comp_apply, fourierL2_eq_oscillatorExp hm, oscillatorExp,
      cliffordSpectralExp_comp hm
        (κ := fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (t'' := -(σ * (π / 2)))
        fun i => by ring]

/-- **The diagram** of §4.4.1, with `𝒯_T = exp(−iπ/2 T)`: `𝒯_Γ 𝓕 = 𝓕_{𝓗^+}`,
`𝒯_{−Γ} 𝓕 = 𝓕_{𝓗^−}`, `𝒯_{−Γ} 𝓕_{𝓗^+} = 𝓕`, `𝒯_Γ 𝓕_{𝓗^−} = 𝓕`, and
`𝓕 𝓕 = 𝓕_{𝓗^−} 𝓕_{𝓗^+} = 𝓕_{𝓗^+} 𝓕_{𝓗^−}`; the edges `𝓕^{1/2}_{𝓗^±}` are
`cliffordFourierSqrtL2_comp`. -/
theorem evenCliffordFourierL2_diagram (hm : 0 < m) :
    (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 2)).comp
        (fourierL2 m) = evenCliffordFourierL2 hm 1 ∧
      (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (-(π / 2))).comp
        (fourierL2 m) = evenCliffordFourierL2 hm (-1) ∧
      (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (-(π / 2))).comp
        (evenCliffordFourierL2 hm 1) = fourierL2 m ∧
      (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 2)).comp
        (evenCliffordFourierL2 hm (-1)) = fourierL2 m ∧
      (evenCliffordFourierL2 hm (-1)).comp (evenCliffordFourierL2 hm 1) =
        (fourierL2 m).comp (fourierL2 m) ∧
      (evenCliffordFourierL2 hm 1).comp (evenCliffordFourierL2 hm (-1)) =
        (fourierL2 m).comp (fourierL2 m) := by
  refine ⟨?_, ?_, ?_, ?_, (evenCliffordFourierL2_comp hm).2, (evenCliffordFourierL2_comp hm).1⟩
  · rw [(evenCliffordFourierL2_eq_comp hm 1).1, one_mul]
  · rw [(evenCliffordFourierL2_eq_comp hm (-1)).1, neg_one_mul]
  · rw [fourierL2_eq_oscillatorExp hm, evenCliffordFourierL2, oscillatorExp,
      cliffordSpectralExp_comp hm (κ := oscillatorEigen) (t'' := π / 2) fun i => by ring]
  · rw [fourierL2_eq_oscillatorExp hm, evenCliffordFourierL2, oscillatorExp,
      cliffordSpectralExp_comp hm (κ := oscillatorEigen) (t'' := π / 2) fun i => by ring]

/-! ## The relation with the normalization of [BDeSS05b] -/

/-- **`𝓕_{𝓗^+} = e^{−iπm/4} 𝓕^{[BDeSS05b]}_{𝓗^+}`** on `L²(ℝᵐ; ℂ_m)`. -/
theorem evenCliffordFourierL2_one_eq_smul (hm : 0 < m) :
    evenCliffordFourierL2 hm 1 =
      Complex.exp (-(Complex.I * ((π * m / 4 : ℝ) : ℂ))) • cliffordFourierPlus hm :=
  continuousLinearMap_ext_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) fun i v hv => by
    rw [evenCliffordFourierL2, smul_apply, cliffordFourierPlus,
      cliffordSpectralExp_of_mem hm _ _ hv, cliffordSpectralExp_of_mem hm _ _ hv, smul_smul,
      ← Complex.exp_add, hPlusEigen_eq, gammaShiftEigen]
    congr 2
    push_cast; ring

/-- **`𝓕_{𝓗^−} = e^{iπm/4} 𝓕^{[BDeSS05b]}_{𝓗^−}`** on `L²(ℝᵐ; ℂ_m)`. -/
theorem evenCliffordFourierL2_neg_one_eq_smul (hm : 0 < m) :
    evenCliffordFourierL2 hm (-1) =
      Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) • cliffordFourierMinus hm :=
  continuousLinearMap_ext_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) fun i v hv => by
    rw [evenCliffordFourierL2, smul_apply, cliffordFourierMinus,
      cliffordSpectralExp_of_mem hm _ _ hv, cliffordSpectralExp_of_mem hm _ _ hv, smul_smul,
      ← Complex.exp_add, hMinusEigen_eq, gammaShiftEigen]
    congr 2
    push_cast; ring

/-! ## Proposition 4.7 (i), (ii) and Proposition 4.8 on `L²` -/

/-- **Proposition 4.7 (i)**: `𝓕_{𝓗^±}[fλ + gμ] = 𝓕_{𝓗^±}[f]λ + 𝓕_{𝓗^±}[g]μ`, `λ, μ ∈ ℂ_m`. -/
theorem evenCliffordFourierL2_rightMul (hm : 0 < m) (lam mu : CliffordCoordVec m)
    (f g : ComplexCliffordL2 m) :
    evenCliffordFourierL2 hm 1 (rightMulL2 lam f + rightMulL2 mu g) =
        rightMulL2 lam (evenCliffordFourierL2 hm 1 f) + rightMulL2 mu (evenCliffordFourierL2 hm 1 g) ∧
      evenCliffordFourierL2 hm (-1) (rightMulL2 lam f + rightMulL2 mu g) =
        rightMulL2 lam (evenCliffordFourierL2 hm (-1) f) +
          rightMulL2 mu (evenCliffordFourierL2 hm (-1) g) := by
  rw [evenCliffordFourierL2_one_eq_smul hm, evenCliffordFourierL2_neg_one_eq_smul hm]
  refine ⟨?_, ?_⟩ <;> simp only [smul_apply, (cliffordFourier_rightMul hm lam mu f g).1,
    (cliffordFourier_rightMul hm lam mu f g).2, smul_add, map_smul]

/-- **Proposition 4.7 (ii)**, the change of scale: `𝓕_{𝓗^±}[f(a·)](ξ) = a^{−m} 𝓕_{𝓗^±}[f](ξ/a)`,
`a > 0`. -/
theorem evenCliffordFourierL2_dilationL2 (hm : 0 < m) {a : ℝ} (ha : 0 < a) (u : ComplexCliffordL2 m) :
    evenCliffordFourierL2 hm 1 (dilationL2 _ _ ha u) =
        (((a ^ m)⁻¹ : ℝ) : ℂ) • dilationL2 _ _ (inv_pos.2 ha) (evenCliffordFourierL2 hm 1 u) ∧
      evenCliffordFourierL2 hm (-1) (dilationL2 _ _ ha u) =
        (((a ^ m)⁻¹ : ℝ) : ℂ) • dilationL2 _ _ (inv_pos.2 ha) (evenCliffordFourierL2 hm (-1) u) := by
  rw [evenCliffordFourierL2_one_eq_smul hm, evenCliffordFourierL2_neg_one_eq_smul hm]
  refine ⟨?_, ?_⟩ <;> simp only [smul_apply, (cliffordFourierPlus_dilationL2 hm ha u).1,
    (cliffordFourierPlus_dilationL2 hm ha u).2, map_smul, smul_comm (Complex.exp _)]

/-- **Proposition 4.8**: for a radial Schwartz function `f`, `𝓕_{𝓗^±}[f] = 𝓕[f]`. -/
theorem evenCliffordFourierL2_of_isRadial (hm : 0 < m) {f : CliffordSchwartz m} (hf : IsRadial f) :
    evenCliffordFourierL2 hm 1 (f.toLp 2) = fourierL2 m (f.toLp 2) ∧
      evenCliffordFourierL2 hm (-1) (f.toLp 2) = fourierL2 m (f.toLp 2) := by
  rw [evenCliffordFourierL2_one_eq_smul hm, evenCliffordFourierL2_neg_one_eq_smul hm,
    smul_apply, smul_apply,
    (cliffordFourier_of_isRadial hm hf).1, (cliffordFourier_of_isRadial hm hf).2, smul_smul,
    smul_smul, ← Complex.exp_add, ← Complex.exp_add]
  constructor
  · rw [show -(Complex.I * ((π * m / 4 : ℝ) : ℂ)) + Complex.I * (π / 4 * m) = 0 by push_cast; ring,
      Complex.exp_zero, one_smul]
  · rw [show Complex.I * ((π * m / 4 : ℝ) : ℂ) + -(Complex.I * (π / 4 * m)) = 0 by push_cast; ring,
      Complex.exp_zero, one_smul]

/-! ## The power series on `𝒟` -/

/-- `e^{−iπm/4} = (−i)ᵐ e^{iπm/4}` and `e^{iπm/4} = iᵐ e^{−iπm/4}`. -/
theorem cexp_pi_mul_div_four_relations (m : ℕ) :
    Complex.exp (-(Complex.I * ((π * m / 4 : ℝ) : ℂ))) =
        (-Complex.I) ^ m * Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) ∧
      Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) =
        Complex.I ^ m * Complex.exp (-(Complex.I * ((π * m / 4 : ℝ) : ℂ))) := by
  have h1 : Complex.exp (-(Complex.I * ((π * m / 4 : ℝ) : ℂ))) =
      (-Complex.I) ^ m * Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) := by
    rw [← cexp_neg_I_pi_div_two_mul_nat, ← Complex.exp_add]
    congr 1; push_cast; ring
  refine ⟨h1, ?_⟩
  rw [h1, ← mul_assoc, ← mul_pow, show Complex.I * -Complex.I = 1 by
    rw [mul_neg, Complex.I_mul_I, neg_neg], one_pow, one_mul]

/-- **`𝓕_{𝓗^+} = e^{−iπm/4} 𝓕^{[BDeSS05b]}_{𝓗^+}`** on `𝒟`, the power series. -/
theorem evenCliffordFourierSeries_one_eq_smul {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 f =
      Complex.exp (-(Complex.I * ((π * m / 4 : ℝ) : ℂ))) • cliffordFourierPlusSeries m f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    rw [evenCliffordFourierSeries_cliffordHermiteFunction 1 hP,
      cliffordFourierPlusSeries_cliffordHermiteFunction hP, smul_smul, evenCliffordFourierEigen, cfExp,
      ← Complex.exp_add, hPlusEigen_eq, gammaShiftEigen]
    congr 2
    simp only [oscillatorEigen]
    push_cast; ring
  | zero =>
    rw [evenCliffordFourierSeries_zero]
    simp [cliffordFourierPlusSeries, opExpSeries]
  | add x y hx hy ihx ihy =>
    rw [evenCliffordFourierSeries_add 1 hx hy, cliffordFourierPlusSeries_add hx hy, ihx, ihy, smul_add]
  | smul a x hx ihx =>
    rw [evenCliffordFourierSeries_smul 1 a hx, cliffordFourierPlusSeries_smul a hx, ihx, smul_comm]

/-- **`𝓕_{𝓗^−} = e^{iπm/4} 𝓕^{[BDeSS05b]}_{𝓗^−}`** on `𝒟`, the power series. -/
theorem evenCliffordFourierSeries_neg_one_eq_smul {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m (-1) f =
      Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) • cliffordFourierMinusSeries m f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    rw [evenCliffordFourierSeries_cliffordHermiteFunction (-1) hP,
      cliffordFourierMinusSeries_cliffordHermiteFunction hP, smul_smul, evenCliffordFourierEigen, cfExp,
      ← Complex.exp_add, hMinusEigen_eq, gammaShiftEigen]
    congr 2
    simp only [oscillatorEigen]
    push_cast; ring
  | zero =>
    rw [evenCliffordFourierSeries_zero]
    simp [cliffordFourierMinusSeries, opExpSeries]
  | add x y hx hy ihx ihy =>
    rw [evenCliffordFourierSeries_add (-1) hx hy, cliffordFourierMinusSeries_add hx hy, ihx, ihy, smul_add]
  | smul a x hx ihx =>
    rw [evenCliffordFourierSeries_smul (-1) a hx, cliffordFourierMinusSeries_smul a hx, ihx, smul_comm]

/-- `𝒟` is invariant under the powers of an operator leaving it invariant. -/
theorem pow_apply_mem_cliffordHermiteSpan {L : Module.End ℂ (CliffordSchwartz m)}
    (hL : ∀ g ∈ cliffordHermiteSpan m, L g ∈ cliffordHermiteSpan m) (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) : (L ^ n) f ∈ cliffordHermiteSpan m := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hL _ ih

/-- The operator relations of [BDeSS05b] carry over: if `𝓕^{05}_{𝓗^±}[L f] = a R 𝓕^{05}_{𝓗^±}[f]`
on `𝒟` (the same sign on both sides), then `𝓕_{𝓗^±}[L f] = a R 𝓕_{𝓗^±}[f]`. -/
theorem evenCliffordFourierSeries_map_of_same {L R : Module.End ℂ (CliffordSchwartz m)} {a : ℂ}
    (hL : ∀ g ∈ cliffordHermiteSpan m, L g ∈ cliffordHermiteSpan m)
    (hP : ∀ g ∈ cliffordHermiteSpan m,
      cliffordFourierPlusSeries m (L g) = a • R (cliffordFourierPlusSeries m g))
    (hM : ∀ g ∈ cliffordHermiteSpan m,
      cliffordFourierMinusSeries m (L g) = a • R (cliffordFourierMinusSeries m g))
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (L f) = a • R (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1) (L f) = a • R (evenCliffordFourierSeries m (-1) f) := by
  rw [evenCliffordFourierSeries_one_eq_smul (hL f hf), evenCliffordFourierSeries_one_eq_smul hf,
    evenCliffordFourierSeries_neg_one_eq_smul (hL f hf), evenCliffordFourierSeries_neg_one_eq_smul hf,
    hP f hf, hM f hf, map_smul, map_smul, smul_comm a, smul_comm a]
  exact ⟨rfl, rfl⟩

/-- The crossed relations of [BDeSS05b] carry over: if `𝓕^{05}_{𝓗^+}[L f] = a R 𝓕^{05}_{𝓗^−}[f]`
and `𝓕^{05}_{𝓗^−}[L f] = b R 𝓕^{05}_{𝓗^+}[f]` on `𝒟`, then
`𝓕_{𝓗^+}[L f] = a(−i)ᵐ R 𝓕_{𝓗^−}[f]` and `𝓕_{𝓗^−}[L f] = b iᵐ R 𝓕_{𝓗^+}[f]`. -/
theorem evenCliffordFourierSeries_map_of_cross {L R : Module.End ℂ (CliffordSchwartz m)} {a b : ℂ}
    (hL : ∀ g ∈ cliffordHermiteSpan m, L g ∈ cliffordHermiteSpan m)
    (hP : ∀ g ∈ cliffordHermiteSpan m,
      cliffordFourierPlusSeries m (L g) = a • R (cliffordFourierMinusSeries m g))
    (hM : ∀ g ∈ cliffordHermiteSpan m,
      cliffordFourierMinusSeries m (L g) = b • R (cliffordFourierPlusSeries m g))
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (L f) =
        (a * (-Complex.I) ^ m) • R (evenCliffordFourierSeries m (-1) f) ∧
      evenCliffordFourierSeries m (-1) (L f) =
        (b * Complex.I ^ m) • R (evenCliffordFourierSeries m 1 f) := by
  rw [evenCliffordFourierSeries_one_eq_smul (hL f hf), evenCliffordFourierSeries_one_eq_smul hf,
    evenCliffordFourierSeries_neg_one_eq_smul (hL f hf), evenCliffordFourierSeries_neg_one_eq_smul hf,
    hP f hf, hM f hf, map_smul, map_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  constructor
  · rw [(cexp_pi_mul_div_four_relations m).1]
    congr 1; ring
  · rw [(cexp_pi_mul_div_four_relations m).2]
    congr 1; ring

/-- **Proposition 4.7 (iii)**, the multiplication rule: `𝓕_{𝓗^±}[x f] = ∓(∓i)ᵐ ∂ 𝓕_{𝓗^∓}[f]` on
`𝒟`. -/
theorem evenCliffordFourierSeries_pos {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((schwartzDiracWeyl m).pos f) =
        -((-Complex.I) ^ m • (schwartzDiracWeyl m).dirac (evenCliffordFourierSeries m (-1) f)) ∧
      evenCliffordFourierSeries m (-1) ((schwartzDiracWeyl m).pos f) =
        Complex.I ^ m • (schwartzDiracWeyl m).dirac (evenCliffordFourierSeries m 1 f) := by
  obtain ⟨h1, h2⟩ := evenCliffordFourierSeries_map_of_cross (a := -1) (b := 1)
    (R := (schwartzDiracWeyl m).dirac) (fun _ hg => pos_mem_cliffordHermiteSpan hg)
    (fun _ hg => by rw [(cliffordFourierSeries_pos hg).1, neg_one_smul])
    (fun _ hg => by rw [(cliffordFourierSeries_pos hg).2, one_smul]) hf
  rw [h1, h2, neg_one_mul, neg_smul, one_mul]
  exact ⟨rfl, rfl⟩

/-- **Proposition 4.7 (iv)**, the differentiation rule: `𝓕_{𝓗^±}[∂ f] = ∓(∓i)ᵐ ξ 𝓕_{𝓗^∓}[f]`
on `𝒟`. -/
theorem evenCliffordFourierSeries_dirac {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((schwartzDiracWeyl m).dirac f) =
        -((-Complex.I) ^ m • (schwartzDiracWeyl m).pos (evenCliffordFourierSeries m (-1) f)) ∧
      evenCliffordFourierSeries m (-1) ((schwartzDiracWeyl m).dirac f) =
        Complex.I ^ m • (schwartzDiracWeyl m).pos (evenCliffordFourierSeries m 1 f) := by
  obtain ⟨h1, h2⟩ := evenCliffordFourierSeries_map_of_cross (a := -1) (b := 1)
    (R := (schwartzDiracWeyl m).pos) (fun _ hg => dirac_mem_cliffordHermiteSpan hg)
    (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).1, neg_one_smul])
    (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).2, one_smul]) hf
  rw [h1, h2, neg_one_mul, neg_smul, one_mul]
  exact ⟨rfl, rfl⟩

/-- **Proposition 4.7 (iii)**: `𝓕_{𝓗^±}[x^{2n} f] = (−1)ⁿ ∂^{2n} 𝓕_{𝓗^±}[f]` on `𝒟`. -/
theorem evenCliffordFourierSeries_pos_pow_two_mul (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).pos ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • ((schwartzDiracWeyl m).dirac ^ (2 * n)) (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).pos ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • ((schwartzDiracWeyl m).dirac ^ (2 * n)) (evenCliffordFourierSeries m (-1) f) :=
  evenCliffordFourierSeries_map_of_same
    (fun _ hg => pow_apply_mem_cliffordHermiteSpan (fun _ => pos_mem_cliffordHermiteSpan) _ hg)
    (fun _ hg => (cliffordFourierSeries_pos_pow_two_mul n hg).1)
    (fun _ hg => (cliffordFourierSeries_pos_pow_two_mul n hg).2) hf

/-- **Proposition 4.7 (iii)**: `𝓕_{𝓗^±}[x^{2n+1} f] = ∓(−1)ⁿ(∓i)ᵐ ∂^{2n+1} 𝓕_{𝓗^∓}[f]` on `𝒟`. -/
theorem evenCliffordFourierSeries_pos_pow_two_mul_add_one (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) f) =
        (-(-1 : ℂ) ^ n * (-Complex.I) ^ m) •
          ((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) (evenCliffordFourierSeries m (-1) f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) f) =
        ((-1 : ℂ) ^ n * Complex.I ^ m) •
          ((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) (evenCliffordFourierSeries m 1 f) :=
  evenCliffordFourierSeries_map_of_cross
    (fun _ hg => pow_apply_mem_cliffordHermiteSpan (fun _ => pos_mem_cliffordHermiteSpan) _ hg)
    (fun _ hg => (cliffordFourierSeries_pos_pow_two_mul_add_one n hg).1)
    (fun _ hg => (cliffordFourierSeries_pos_pow_two_mul_add_one n hg).2) hf

/-- **Proposition 4.7 (iv)**: `𝓕_{𝓗^±}[∂^{2n} f] = (−1)ⁿ ξ^{2n} 𝓕_{𝓗^±}[f]` on `𝒟`. -/
theorem evenCliffordFourierSeries_dirac_pow_two_mul (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).dirac ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • ((schwartzDiracWeyl m).pos ^ (2 * n)) (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).dirac ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • ((schwartzDiracWeyl m).pos ^ (2 * n)) (evenCliffordFourierSeries m (-1) f) :=
  evenCliffordFourierSeries_map_of_same
    (fun _ hg => pow_apply_mem_cliffordHermiteSpan (fun _ => dirac_mem_cliffordHermiteSpan) _ hg)
    (fun _ hg => (cliffordFourierSeries_dirac_pow_two_mul n hg).1)
    (fun _ hg => (cliffordFourierSeries_dirac_pow_two_mul n hg).2) hf

/-- **Proposition 4.7 (iv)**: `𝓕_{𝓗^±}[∂^{2n+1} f] = ∓(−1)ⁿ(∓i)ᵐ ξ^{2n+1} 𝓕_{𝓗^∓}[f]` on `𝒟`. -/
theorem evenCliffordFourierSeries_dirac_pow_two_mul_add_one (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) f) =
        (-(-1 : ℂ) ^ n * (-Complex.I) ^ m) •
          ((schwartzDiracWeyl m).pos ^ (2 * n + 1)) (evenCliffordFourierSeries m (-1) f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) f) =
        ((-1 : ℂ) ^ n * Complex.I ^ m) •
          ((schwartzDiracWeyl m).pos ^ (2 * n + 1)) (evenCliffordFourierSeries m 1 f) :=
  evenCliffordFourierSeries_map_of_cross
    (fun _ hg => pow_apply_mem_cliffordHermiteSpan (fun _ => dirac_mem_cliffordHermiteSpan) _ hg)
    (fun _ hg => (cliffordFourierSeries_dirac_pow_two_mul_add_one n hg).1)
    (fun _ hg => (cliffordFourierSeries_dirac_pow_two_mul_add_one n hg).2) hf

/-- `𝒟` is invariant under `x∂`. -/
theorem pos_mul_dirac_mem_cliffordHermiteSpan {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    ((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) f ∈ cliffordHermiteSpan m := by
  rw [mul_apply_eq_comp]
  exact pos_mem_cliffordHermiteSpan (dirac_mem_cliffordHermiteSpan hf)

/-- `𝒟` is invariant under `∂x`. -/
theorem dirac_mul_pos_mem_cliffordHermiteSpan {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) f ∈ cliffordHermiteSpan m := by
  rw [mul_apply_eq_comp]
  exact dirac_mem_cliffordHermiteSpan (pos_mem_cliffordHermiteSpan hf)

/-- **Proposition 4.7 (v)**, the mixed product rule: `𝓕_{𝓗^±}[(x∂)ⁿ f] = (−1)ⁿ (∂ξ)ⁿ 𝓕_{𝓗^±}[f]`
on `𝒟`. -/
theorem evenCliffordFourierSeries_pos_mul_dirac_pow (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n)
          (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1)
          ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n)
          (evenCliffordFourierSeries m (-1) f) :=
  evenCliffordFourierSeries_map_of_same
    (fun _ hg => pow_apply_mem_cliffordHermiteSpan (fun _ => pos_mul_dirac_mem_cliffordHermiteSpan) _ hg)
    (fun _ hg => (cliffordFourierSeries_pos_mul_dirac_pow n hg).1)
    (fun _ hg => (cliffordFourierSeries_pos_mul_dirac_pow n hg).2) hf

/-- **Proposition 4.7 (v)**, the mixed product rule: `𝓕_{𝓗^±}[(∂x)ⁿ f] = (−1)ⁿ (ξ∂)ⁿ 𝓕_{𝓗^±}[f]`
on `𝒟`. -/
theorem evenCliffordFourierSeries_dirac_mul_pos_pow (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n)
          (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1)
          ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n)
          (evenCliffordFourierSeries m (-1) f) :=
  evenCliffordFourierSeries_map_of_same
    (fun _ hg => pow_apply_mem_cliffordHermiteSpan (fun _ => dirac_mul_pos_mem_cliffordHermiteSpan) _ hg)
    (fun _ hg => (cliffordFourierSeries_dirac_mul_pos_pow n hg).1)
    (fun _ hg => (cliffordFourierSeries_dirac_mul_pos_pow n hg).2) hf

/-- **`Γ − m/2` is invariant under `𝓕_{𝓗^±}`** on `𝒟`. -/
theorem evenCliffordFourierSeries_gammaShift (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) f) =
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) f) =
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) (evenCliffordFourierSeries m (-1) f) := by
  obtain ⟨h1, h2⟩ := evenCliffordFourierSeries_map_of_same (a := 1)
    (R := (schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1)
    (fun _ hg => sub_mem (gamma_mem_cliffordHermiteSpan hg) (Submodule.smul_mem _ _ hg))
    (fun _ hg => by rw [one_smul]; exact (cliffordFourierSeries_gammaShift hm hg).1)
    (fun _ hg => by rw [one_smul]; exact (cliffordFourierSeries_gammaShift hm hg).2) hf
  rw [one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- **`E + m/2` is anti-invariant under `𝓕_{𝓗^±}`** on `𝒟`. -/
theorem evenCliffordFourierSeries_eulerShift (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) f) =
        -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) (evenCliffordFourierSeries m 1 f)) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) f) =
        -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) (evenCliffordFourierSeries m (-1) f)) := by
  obtain ⟨h1, h2⟩ := evenCliffordFourierSeries_map_of_same (a := -1)
    (R := (schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1)
    (fun _ hg => add_mem (euler_mem_cliffordHermiteSpan hg) (Submodule.smul_mem _ _ hg))
    (fun _ hg => by rw [neg_one_smul]; exact (cliffordFourierSeries_eulerShift hm hg).1)
    (fun _ hg => by rw [neg_one_smul]; exact (cliffordFourierSeries_eulerShift hm hg).2) hf
  rw [neg_one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- `𝒟` consists of finite sums of eigenfunctions of `Γ`. -/
theorem cliffordHermiteSpan_le_eigenSpan_gamma :
    cliffordHermiteSpan m ≤ eigenSpan m (schwartzDiracWeyl m).gamma :=
  cliffordHermiteSpan_le_eigenSpan fun _ _ _ hP => ⟨_, gamma_cliffordHermiteFunction_of_mem hP⟩

/-- **(4.13) as power series on `𝒟`**: `𝓕_{𝓗^±}[f] = exp(∓iπ/2 Γ) 𝓕[f]
= ∑ₖ (1/k!)(∓iπ/2)ᵏ Γᵏ 𝓕[f]`, `σ = ±1`. -/
theorem evenCliffordFourierSeries_eq_opExpSeries (hm : 0 < m) (σ : ℝ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m σ f =
      opExpSeries (schwartzDiracWeyl m).gamma (σ * (π / 2)) (unitaryFourier _ _ f) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    rw [evenCliffordFourierSeries_cliffordHermiteFunction σ hP,
      unitaryFourier_cliffordHermiteFunction_of_mem hm hP,
      opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_gamma (cliffordHermiteFunction_mem_span hP)),
      opExpSeries_of_eigen _ (gamma_cliffordHermiteFunction_of_mem hP), smul_smul,
      ← cexp_neg_I_pi_div_two_mul_nat, ← Complex.exp_add, evenCliffordFourierEigen]
    congr 2
    simp only [oscillatorEigen]
    push_cast; ring
  | zero =>
    rw [evenCliffordFourierSeries_zero]
    simp [opExpSeries]
  | add x y hx hy ihx ihy =>
    rw [evenCliffordFourierSeries_add σ hx hy, map_add,
      opExpSeries_add _ (cliffordHermiteSpan_le_eigenSpan_gamma (unitaryFourier_mem_cliffordHermiteSpan hm hx))
        (cliffordHermiteSpan_le_eigenSpan_gamma (unitaryFourier_mem_cliffordHermiteSpan hm hy)), ihx, ihy]
  | smul a x hx ihx =>
    rw [evenCliffordFourierSeries_smul σ a hx, map_smul,
      opExpSeries_smul _ _
        (cliffordHermiteSpan_le_eigenSpan_gamma (unitaryFourier_mem_cliffordHermiteSpan hm hx)), ihx]

/-- **The first step of the multiplication rule**: `𝓕_{𝓗^+}[x f] = i exp(−iπ/2 Γ) ∂ 𝓕[f]` on
`𝒟`. -/
theorem evenCliffordFourierSeries_pos_eq (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((schwartzDiracWeyl m).pos f) = Complex.I •
      opExpSeries (schwartzDiracWeyl m).gamma (π / 2)
        ((schwartzDiracWeyl m).dirac (unitaryFourier _ _ f)) := by
  have h : unitaryFourier _ _ ((schwartzDiracWeyl m).pos f) =
      Complex.I • (schwartzDiracWeyl m).dirac (unitaryFourier _ _ f) :=
    LinearMap.congr_fun (schwartzDiracWeylFourier m).F_pos f
  rw [evenCliffordFourierSeries_eq_opExpSeries hm 1 (pos_mem_cliffordHermiteSpan hf), one_mul, h,
    opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_gamma
      (dirac_mem_cliffordHermiteSpan (unitaryFourier_mem_cliffordHermiteSpan hm hf)))]

/-- `(m − 1 − Γ) φ_{s,P} = (m − 1 − γ_{s,k}) φ_{s,P}`. -/
theorem natCast_sub_one_sub_gamma_cliffordHermiteFunction {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma)
        (cliffordHermiteFunction m s P) =
      ((m : ℂ) - 1 - cliffordHermiteGammaEigenvalue m k s) • cliffordHermiteFunction m s P := by
  rw [DiracWeylSystem.natCast_eq_smul_one (Module.End ℂ (CliffordSchwartz m)), LinearMap.sub_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    gamma_cliffordHermiteFunction_of_mem hP, sub_smul, sub_smul, one_smul]

/-- **`exp(−it(m − 1 − Γ)) = e^{−it(m−1)} exp(itΓ)`** on `𝒟`; at `t = π/2`,
`exp(−iπ/2 (m − 1 − Γ)) = e^{−iπm/2} i exp(iπ/2 Γ)`. -/
theorem opExpSeries_natCast_sub_one_sub_gamma (t : ℝ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    opExpSeries ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma) t f =
      Complex.exp (-(Complex.I * t) * ((m : ℂ) - 1)) •
        opExpSeries (schwartzDiracWeyl m).gamma (-t) f := by
  have hA : cliffordHermiteSpan m ≤
      eigenSpan m ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma) :=
    cliffordHermiteSpan_le_eigenSpan fun _ _ _ hP =>
      ⟨_, natCast_sub_one_sub_gamma_cliffordHermiteFunction hP⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    rw [opExpSeries_of_eigen _ (natCast_sub_one_sub_gamma_cliffordHermiteFunction hP),
      opExpSeries_of_eigen _ (gamma_cliffordHermiteFunction_of_mem hP), smul_smul, ← Complex.exp_add]
    congr 2
    push_cast; ring
  | zero => simp [opExpSeries]
  | add x y hx hy ihx ihy =>
    rw [opExpSeries_add _ (hA hx) (hA hy), opExpSeries_add _ (cliffordHermiteSpan_le_eigenSpan_gamma hx)
      (cliffordHermiteSpan_le_eigenSpan_gamma hy), ihx, ihy, smul_add]
  | smul a x hx ihx =>
    rw [opExpSeries_smul _ _ (hA hx), opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_gamma hx),
      ihx, smul_comm]

/-! ## Proposition 4.8 for `δ` and `1` -/

section Distribution

open scoped SchwartzMap

variable (m) in
/-- **`exp(∓iπ/2 Γ) 𝓕[T]`** for a scalar tempered distribution `T`, the operator exponential as
its power series `∑ₙ (1/n!)(∓iπ/2)ⁿ Γⁿ 𝓕[T]`, `σ = ±1`: the Clifford–Fourier transform `𝓕_{𝓗^±}[T]`
through (4.13). -/
def cliffordFourierGammaDist (σ : ℝ) (T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) :=
  ∑' n : ℕ, ((-(Complex.I * (σ * (π / 2) : ℝ))) ^ n / n.factorial : ℂ) •
    ((distGamma m ^ n : 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) →L[ℂ]
        𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) (distScalar m (unitaryFourierDist _ ℂ T)))

/-- The power series of `exp(−itΓ)` on a distribution annihilated by `Γ` is the distribution. -/
theorem tsum_distGamma_pow_of_eq_zero {T : 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)}
    (hT : distGamma m T = 0) (θ : ℂ) :
    ∑' n : ℕ, (θ ^ n / n.factorial : ℂ) •
      ((distGamma m ^ n : 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) →L[ℂ]
        𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) T) = T := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    rw [pow_succ (distGamma m), mul_apply_eq_comp, hT, map_zero]
    exact smul_zero (M := ℂ) (A := 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) _

/-- **Proposition 4.8, `δ`**: `𝓕_{𝓗^±}[δ] = (2π)^{−m/2}`. -/
theorem cliffordFourierGammaDist_delta (σ : ℝ) :
    cliffordFourierGammaDist m σ (TemperedDistribution.delta 0) = distScalar m
      ((((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) •
        (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution) := by
  rw [cliffordFourierGammaDist, unitaryFourierDist_delta, finrank_euclideanSpace_fin]
  exact tsum_distGamma_pow_of_eq_zero (distGamma_distScalar_volume _) _

/-- **Proposition 4.8, `1`**: `𝓕_{𝓗^±}[1] = (2π)^{m/2} δ`. -/
theorem cliffordFourierGammaDist_one (σ : ℝ) :
    cliffordFourierGammaDist m σ (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution =
      distScalar m ((((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) • TemperedDistribution.delta 0) := by
  rw [cliffordFourierGammaDist, unitaryFourierDist_one, finrank_euclideanSpace_fin]
  exact tsum_distGamma_pow_of_eq_zero (distGamma_distScalar_delta _) _

end Distribution

/-! ## Proposition 4.6: symmetry and nonnegativity on `𝒟` -/

/-- The `L²` class of an element of `𝓜_{s,k}` lies in `𝒱_{s,k}`. -/
theorem toLp_mem_cliffordHermitePiece {i : ℕ × ℕ} {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpanPiece m i) : f.toLp 2 volume ∈ cliffordHermitePiece m i := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact cliffordHermiteFunctionL2_mem_piece (s := i.1) hP
  | zero =>
    have h0 := toLp_two_smul (0 : ℂ) (0 : CliffordSchwartz m)
    rw [zero_smul, zero_smul] at h0
    rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [toLp_two_add]; exact add_mem hx hy
  | smul a x _ hx => rw [toLp_two_smul]; exact Submodule.smul_mem _ _ hx

/-- Elements of distinct pieces `𝓜_{s,k}` are orthogonal in `L²`. -/
theorem inner_toLp_eq_zero_of_ne (hm : 0 < m) {i j : ℕ × ℕ} (hij : i ≠ j) {f g : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpanPiece m i) (hg : g ∈ cliffordHermiteSpanPiece m j) :
    inner ℂ (f.toLp 2) (g.toLp 2) = 0 :=
  (cliffordHermitePiece_isHilbertSum hm).OrthogonalFamily hij ⟨_, toLp_mem_cliffordHermitePiece hf⟩
    ⟨_, toLp_mem_cliffordHermitePiece hg⟩

/-- The `L²` class of a finite sum. -/
theorem toLp_finset_sum {ι : Type*} (s : Finset ι) (g : ι → CliffordSchwartz m) :
    (∑ i ∈ s, g i).toLp 2 = ∑ i ∈ s, (g i).toLp 2 :=
  map_sum (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) 2 volume) _ _

/-- **Proposition 4.6 (i)**: an operator `A` of `𝓢(ℝᵐ; ℂ_m)` with `A φ_{s,P} = μ_{s,k} φ_{s,P}`,
`μ` real, is symmetric on `𝒟` for the `L²` inner product: `⟪A f, g⟫ = ⟪f, A g⟫`. -/
theorem inner_toLp_map_eq_of_eigen (hm : 0 < m) {A : Module.End ℂ (CliffordSchwartz m)}
    {μ : ℕ × ℕ → ℝ} (hA : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      A (cliffordHermiteFunction m s P) = (μ (s, k) : ℂ) • cliffordHermiteFunction m s P)
    {f g : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) (hg : g ∈ cliffordHermiteSpan m) :
    inner ℂ ((A f).toLp 2) (g.toLp 2) = inner ℂ (f.toLp 2) ((A g).toLp 2) := by
  rw [cliffordHermiteSpan_eq_iSup, Submodule.mem_iSup_iff_exists_finsupp] at hf hg
  obtain ⟨c, hc, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  have hAc : ∀ (e : ℕ × ℕ →₀ CliffordSchwartz m), (∀ i, e i ∈ cliffordHermiteSpanPiece m i) →
      A (e.sum fun _ x => x) = e.sum fun i x => (μ i : ℂ) • x := fun e he => by
    rw [Finsupp.sum, map_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => piece_eigen (fun P hP => hA i.1 i.2 P hP) (he i)
  rw [hAc c hc, hAc d hd]
  simp only [Finsupp.sum, toLp_finset_sum]
  simp only [sum_inner, inner_sum, toLp_two_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · rw [hij]
  · rw [inner_toLp_eq_zero_of_ne hm hij (hc i) (hd j), mul_zero, mul_zero]

/-- **Proposition 4.6 (ii)**: if moreover `μ ≥ 0`, then `[⟪A f, f⟫]₀ ≥ 0` on `𝒟`: the inner product
is real and nonnegative. -/
theorem inner_toLp_map_self_nonneg_of_eigen (hm : 0 < m) {A : Module.End ℂ (CliffordSchwartz m)}
    {μ : ℕ × ℕ → ℝ} (hA : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      A (cliffordHermiteFunction m s P) = (μ (s, k) : ℂ) • cliffordHermiteFunction m s P)
    (hμ : ∀ i, 0 ≤ μ i) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    0 ≤ (inner ℂ ((A f).toLp 2) (f.toLp 2)).re ∧ (inner ℂ ((A f).toLp 2) (f.toLp 2)).im = 0 := by
  rw [cliffordHermiteSpan_eq_iSup, Submodule.mem_iSup_iff_exists_finsupp] at hf
  obtain ⟨c, hc, rfl⟩ := hf
  have hAc : A (c.sum fun _ x => x) = c.sum fun i x => (μ i : ℂ) • x := by
    rw [Finsupp.sum, map_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => piece_eigen (fun P hP => hA i.1 i.2 P hP) (hc i)
  have hsum : inner ℂ ((A (c.sum fun _ x => x)).toLp 2) ((c.sum fun _ x => x).toLp 2) =
      ∑ i ∈ c.support, ((μ i * ‖(c i).toLp 2‖ ^ 2 : ℝ) : ℂ) := by
    rw [hAc]
    simp only [Finsupp.sum, toLp_finset_sum]
    simp only [sum_inner, inner_sum, toLp_two_smul, inner_smul_left, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => by
      rw [inner_toLp_eq_zero_of_ne hm (Ne.symm hji) (hc i) (hc j), mul_zero],
      inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [hsum, Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_nonneg fun i _ => by
    rw [Complex.ofReal_re]; exact mul_nonneg (hμ i) (sq_nonneg _),
    Finset.sum_eq_zero fun i _ => Complex.ofReal_im _⟩

end CliffordAnalysis

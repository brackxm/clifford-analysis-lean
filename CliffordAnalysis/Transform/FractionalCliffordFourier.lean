/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordFractionalFourier
public import CliffordAnalysis.Transform.EvenCliffordFourierKernel

/-!
# The fractional Clifford–Fourier transform `F_{α,β}`

De Bie and De Schepper's two-parameter family, as [BHS13, (2.19)] recalls it,
`F_{α,β} = exp(iαm/2) exp(iβΓ) exp(iα/2 (Δ − r²))`, on `L²(ℝᵐ; ℂ_m)`, with the operator
exponentials the multipliers of the Hilbert sum `⨁̂ 𝒱_{s,k}` (`cliffordSpectralExp`):

* `harmonicOscExp t = exp(it(Δ − r²))`, the multiplier `e^{−it(2(s + k) + m)}`, `Δ − r²` having
  the eigenvalue `−(2(s + k) + m)` on `𝒱_{s,k}`; `gammaRotExp t = exp(itΓ)`;
* `fractionalCliffordFourier α β = F_{α,β}`; `fractionalCliffordFourier_eq` — it is
  `exp(iβΓ) exp(−iα𝓗)`, one multiplier;
* `fractionalCliffordFourier_comp`, `fractionalCliffordFourier_zero` — the group law
  `F_{α,β} F_{α',β'} = F_{α+α',β+β'}` and `F_{0,0} = I`;
* `fractionalCliffordFourier_zero_right` — `F_{α,0}` is the fractional Fourier transform
  `exp(−iα𝓗)` (`cliffordFractionalFourier`), so `F_{π/2,0} = 𝓕` (`fractionalCliffordFourier_pi_div_two_zero`);
* `fractionalCliffordFourier_pi_div_two` — `F_{π/2,∓π/2}` is the Clifford–Fourier transform
  `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ))` (`evenCliffordFourierL2`);
* `fourierL2_eq_harmonicOscExp` — `𝓕 = exp(iπm/4) exp(iπ/4 (Δ − r²))`, and
  `evenCliffordFourierL2_eq_exp` — `𝓕_{𝓗^±} = exp(iπm/4) exp(∓iπ/2 Γ) exp(iπ/4 (Δ − r²))`;
* `CliffordAnalysis.evenCliffordFourierL2_comp` — `𝓕_{𝓗^+} 𝓕_{𝓗^−} = 𝓕_{𝓗^−} 𝓕_{𝓗^+} = 𝓕²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ} (hm : 0 < m)

/-- **`exp(it(Δ − r²))`** on `L²(ℝᵐ; ℂ_m)`: the multiplier `e^{−it(2(s + k) + m)}` on `𝒱_{s,k}`. -/
def harmonicOscExp (t : ℝ) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  cliffordSpectralExp hm (fun i => 2 * oscillatorEigen i + m) t

/-- **`exp(itΓ)`** on `L²(ℝᵐ; ℂ_m)`: the multiplier `e^{itγ_{s,k}}` on `𝒱_{s,k}`. -/
def gammaRotExp (t : ℝ) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (-t)

/-- **The fractional Clifford–Fourier transform**
`F_{α,β} = exp(iαm/2) exp(iβΓ) exp(iα/2 (Δ − r²))` on `L²(ℝᵐ; ℂ_m)`. -/
def fractionalCliffordFourier (α β : ℝ) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  Complex.exp (Complex.I * ((α * m / 2 : ℝ) : ℂ)) •
    (gammaRotExp hm β).comp (harmonicOscExp hm (α / 2))

/-- **`F_{α,β} = exp(iβΓ) exp(−iα𝓗)`**, the multiplier `e^{−i(α(s + k) − βγ_{s,k})}`. -/
theorem fractionalCliffordFourier_eq (α β : ℝ) :
    fractionalCliffordFourier hm α β = cliffordSpectralExp hm
      (fun i => α * oscillatorEigen i - β * cliffordHermiteGammaEigenvalue m i.2 i.1) 1 :=
  continuousLinearMap_ext_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) fun i v hv => by
    rw [fractionalCliffordFourier, gammaRotExp, harmonicOscExp, smul_apply,
      ContinuousLinearMap.comp_apply, cliffordSpectralExp_of_mem hm _ _ hv, map_smul,
      cliffordSpectralExp_of_mem hm _ _ hv, cliffordSpectralExp_of_mem hm _ _ hv, smul_smul,
      smul_smul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast; ring

/-- **The group law** `F_{α,β} F_{α',β'} = F_{α+α',β+β'}`. -/
theorem fractionalCliffordFourier_comp (α β α' β' : ℝ) :
    (fractionalCliffordFourier hm α β).comp (fractionalCliffordFourier hm α' β') =
      fractionalCliffordFourier hm (α + α') (β + β') := by
  rw [fractionalCliffordFourier_eq, fractionalCliffordFourier_eq, fractionalCliffordFourier_eq,
    cliffordSpectralExp_comp hm (t'' := 1)
      (κ := fun i => (α + α') * oscillatorEigen i - (β + β') * cliffordHermiteGammaEigenvalue m i.2 i.1)
      fun i => by ring]

/-- **`F_{0,0} = I`**. -/
theorem fractionalCliffordFourier_zero :
    fractionalCliffordFourier hm 0 0 = ContinuousLinearMap.id ℂ _ := by
  rw [fractionalCliffordFourier_eq, ← cliffordSpectralExp_zero hm (fun _ => (0 : ℝ))]
  exact cliffordSpectralExp_congr hm fun i => by ring

/-- **`F_{α,0}` is the fractional Fourier transform** `exp(−iα𝓗)`. -/
theorem fractionalCliffordFourier_zero_right (α : ℝ) :
    fractionalCliffordFourier hm α 0 = cliffordFractionalFourier hm α := by
  rw [fractionalCliffordFourier_eq, cliffordFractionalFourier]
  exact cliffordSpectralExp_congr hm fun i => by ring

/-- **`F_{π/2,0} = 𝓕`**. -/
theorem fractionalCliffordFourier_pi_div_two_zero :
    fractionalCliffordFourier hm (π / 2) 0 = fourierL2 m := by
  rw [fractionalCliffordFourier_zero_right, fourierL2_eq_oscillatorExp hm]
  rfl

/-- **`F_{π/2,∓π/2}` is the Clifford–Fourier transform** `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ))`
(`σ = ±1`). -/
theorem fractionalCliffordFourier_pi_div_two (σ : ℝ) :
    fractionalCliffordFourier hm (π / 2) (-(σ * (π / 2))) = evenCliffordFourierL2 hm σ := by
  rw [fractionalCliffordFourier_eq, evenCliffordFourierL2]
  exact cliffordSpectralExp_congr hm fun i => by ring

/-- **`𝓕 = exp(−iπ/2 𝓗) = exp(iπm/4) exp(iπ/4 (Δ − r²))`**. -/
theorem fourierL2_eq_harmonicOscExp :
    fourierL2 m = Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) • harmonicOscExp hm (π / 4) := by
  rw [← fractionalCliffordFourier_pi_div_two_zero hm, fractionalCliffordFourier, gammaRotExp,
    neg_zero, cliffordSpectralExp_zero, ContinuousLinearMap.id_comp,
    show π / 2 * m / 2 = π * m / 4 by ring, show π / 2 / 2 = π / 4 by ring]

/-- **`𝓕_{𝓗^±} = exp(iπm/4) exp(∓iπ/2 Γ) exp(iπ/4 (Δ − r²))`** (`σ = ±1`). -/
theorem evenCliffordFourierL2_eq_exp (σ : ℝ) :
    evenCliffordFourierL2 hm σ = Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) •
      (gammaRotExp hm (-(σ * (π / 2)))).comp (harmonicOscExp hm (π / 4)) := by
  rw [← fractionalCliffordFourier_pi_div_two hm σ, fractionalCliffordFourier,
    show π / 2 * m / 2 = π * m / 4 by ring, show π / 2 / 2 = π / 4 by ring]

end CliffordAnalysis

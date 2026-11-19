/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselSpectrum
public import CliffordAnalysis.Transform.PlaneCliffordFourier
public import ClassicalAnalysis.SpecialFunctions.EvenDimensionGammaProducts

/-!
# The operators of the even-dimensional Clifford–Fourier kernel

[BDeSS10, §§3, 5–6, pp. 720–726].  The objects in which [BDeSS10] expresses the Clifford–Fourier
transform through the Fourier–Bessel transform:

* `evenCliffordFourierL2` — **the Clifford–Fourier transform of [BDeSS10]**,
  `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ))` on `L²(ℝᵐ; ℂ_m)`, `σ = ±1`, the multiplier
  `exp(−iπ/2 (s + k ± γ_{s,k}))` of the Clifford–Hermite Hilbert sum (in the plane it is
  [BDeSS06]'s `planeCliffordFourierL2`); `evenCliffordFourierSeries` — the same operator
  exponential as a power series on the span `𝒟` of the Clifford–Hermite functions;
* `smoothOddShift n c` — **`Q(−Γ + c)`**, `Q(k) = (k + 1)(k + 3) ⋯ (k + 2n − 1)`, on smooth
  functions, and `smoothEvenPart`, `smoothOddPart` — `(I ± S)/2`;
* `kernelGamma` — `Γ_ξ` acting on a kernel `k(x, ξ)` in its second variable; `kernelOddShift`,
  `kernelEvenPart`, `kernelOddPart` — `Q(−Γ_ξ + c)` and `(I ± S)/2` on kernels;
* `evenCliffordFourierKernel m σ` — **the kernel (10) of Theorem 1**,
  `c_m {Q(−Γ_ξ) (I+S)/2 [J(x ∧ ξ)] ∓ Q(−Γ_ξ + I) (I−S)/2 [J(x ∧ ξ)]}`, `Q` of degree `m/2 − 1`,
  `c_m = √π/(2^{m/2−1} Γ((m − 1)/2))` (`evenDimConstant`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The Clifford–Fourier transform `exp(−iπ/2 (𝓗 ± Γ))` -/

/-- **The Clifford–Fourier transform of [BDeSS10]** `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ))` on
`L²(ℝᵐ; ℂ_m)`, `σ = ±1`: the multiplier `exp(−iπ/2 (s + k + σ γ_{s,k}))` on `𝒱_{s,k}`. -/
def evenCliffordFourierL2 (hm : 0 < m) (σ : ℝ) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
    (π / 2)

/-- In the plane, [BDeSS06]'s two-dimensional transform. -/
theorem evenCliffordFourierL2_two (σ : ℝ) :
    evenCliffordFourierL2 two_pos σ = planeCliffordFourierL2 σ := rfl

variable (m) in
/-- **`𝓕_{𝓗^±} = ∑ₙ (1/n!)(−iπ/2)ⁿ (𝓗 ± Γ)ⁿ`**, the power series, on `𝒟`. -/
def evenCliffordFourierSeries (σ : ℝ) : CliffordSchwartz m → CliffordSchwartz m :=
  opExpSeries ((schwartzDiracWeyl m).oscillator + (σ : ℂ) • (schwartzDiracWeyl m).gamma) (π / 2)

/-! ## `Q(−Γ + c)` and `(I ± S)/2` on smooth functions -/

variable (m) in
/-- **`Q(−Γ + c)`** on smooth functions, `Q(k) = ∏_{j<n} (k + 2j + 1)`. -/
def smoothOddShift : ℕ → ℝ → Module.End ℂ (cliffordSmoothFun m)
  | 0, _ => 1
  | n + 1, c => (-(smoothDiracWeylC m).gamma + ((c + 2 * n + 1 : ℝ) : ℂ) • 1) * smoothOddShift n c

variable (m) in
/-- `(I + S)/2` on smooth functions. -/
def smoothEvenPart : Module.End ℂ (cliffordSmoothFun m) := (1 / 2 : ℂ) • (1 + smoothReflectC)

variable (m) in
/-- `(I − S)/2` on smooth functions. -/
def smoothOddPart : Module.End ℂ (cliffordSmoothFun m) := (1 / 2 : ℂ) • (1 - smoothReflectC)

/-! ## The operators on kernels `k(x, ξ)` -/

/-- **`Γ_ξ` on a kernel** `k(x, ξ)`, acting on the second variable:
`−∑_{i<j} eᵢeⱼ (ξᵢ ∂_{ξⱼ} − ξⱼ ∂_{ξᵢ}) k`. -/
def kernelGamma (k : E × E → CliffordCoordVec m) (p : E × E) : CliffordCoordVec m :=
  -∑ i, ∑ j ∈ Finset.Ioi i,
    cliffordMulC (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
      (((p.2 i : ℝ) : ℂ) • fderiv ℝ k p (0, unitVec j) -
        ((p.2 j : ℝ) : ℂ) • fderiv ℝ k p (0, unitVec i))

/-- **`Q(−Γ_ξ + c)` on kernels**, `Q(k) = ∏_{j<n} (k + 2j + 1)`. -/
def kernelOddShift : ℕ → ℝ → (E × E → CliffordCoordVec m) → E × E → CliffordCoordVec m
  | 0, _, k => k
  | n + 1, c, k => fun p =>
      -kernelGamma (kernelOddShift n c k) p + (c + 2 * n + 1 : ℝ) • kernelOddShift n c k p

/-- `(I + S)/2` on kernels, `S` acting on `ξ`. -/
def kernelEvenPart (k : E × E → CliffordCoordVec m) (p : E × E) : CliffordCoordVec m :=
  (1 / 2 : ℝ) • (k p + k (p.1, -p.2))

/-- `(I − S)/2` on kernels, `S` acting on `ξ`. -/
def kernelOddPart (k : E × E → CliffordCoordVec m) (p : E × E) : CliffordCoordVec m :=
  (1 / 2 : ℝ) • (k p - k (p.1, -p.2))

variable (m) in
/-- **The kernel (10) of the Clifford–Fourier transform `𝓕_{𝓗^σ}` in even dimension**,
`c_m {Q(−Γ_ξ) (I+S)/2 [J(x ∧ ξ)] − σ Q(−Γ_ξ + I) (I−S)/2 [J(x ∧ ξ)]}`, `Q` with `m/2 − 1`
factors. -/
def evenCliffordFourierKernel (σ : ℝ) (p : E × E) : CliffordCoordVec m :=
  evenDimConstant m • (kernelOddShift (m / 2 - 1) 0 (kernelEvenPart (fourierBesselKernel m)) p -
    σ • kernelOddShift (m / 2 - 1) 1 (kernelOddPart (fourierBesselKernel m)) p)

variable (m) in
/-- **The integral transform with the kernel (10)**,
`(2π)^{−m/2} ∫ K_σ(x, ξ) f(x) dx`. -/
def evenCliffordFourierIntegral (σ : ℝ) (f : E → CliffordCoordVec m) (ξ : E) :
    CliffordCoordVec m :=
  fourierBesselConst m • ∫ x, cliffordCoordMul (evenCliffordFourierKernel m σ (x, ξ)) (f x)

end CliffordAnalysis

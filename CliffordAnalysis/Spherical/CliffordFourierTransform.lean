/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteL2
public import ClassicalAnalysis.Operator.HilbertSumMultiplier

/-!
# The Clifford–Fourier transform

[BDeSS05b]. On `L²(ℝᵐ; ℂ_m) = ⨁̂_{s,k} 𝒱_{s,k}`, the Hilbert sum of the generalized Clifford–Hermite
functions `φ_{s,P}` (`Spherical/CliffordHermiteL2.lean`), every operator `A` of
`Spherical/CliffordHermiteFunctions.lean` with eigenvalue `μ_{s,k}` on `𝒱_{s,k}` has the operator
exponential `exp(−i t A) = ∑_{s,k} e^{−i t μ_{s,k}} P_{s,k}` (`cliffordSpectralExp`), a unitary
multiplier of the Hilbert sum (`ClassicalAnalysis/Operator/HilbertSumMultiplier.lean`):

* `oscillatorExp` — `exp(−iπ/2 𝓗)`, eigenvalue `s + k`; `fourierL2_eq_oscillatorExp` —
  **the Fourier transform is `exp(−iπ/2 𝓗)` on `L²`**;
* `cliffordFourierPlus`, `cliffordFourierMinus` — **the Clifford–Fourier transform**
  `𝓕_{𝓗^±} = exp(−iπ/2 𝓗^±)`, eigenvalues `C^± = C(s) − m/2`, `C(s + 1) − m/2`;
* `gammaExp` — `exp(−i t (Γ − m/2))`, eigenvalue `γ_{s,k} − m/2`;
  `cliffordFourierPlus_eq`, `cliffordFourierMinus_eq` — **`𝓕_{𝓗^±} = exp(∓iπ/2 (Γ − m/2)) 𝓕`**;
* `cliffordFourierPlus_comp_cliffordFourierMinus` — `𝓕_{𝓗^+} 𝓕_{𝓗^−} = 𝓕² = ` parity; the
  inversion, the diagram, linearity for right Clifford coefficients (`cliffordFourier_rightMul`),
  the change of scale (`cliffordFourierPlus_dilationL2`) and the radial case
  (`cliffordFourier_of_isRadial`);
* `cliffordFourierHDist_delta`, `cliffordFourierHDist_one` — `𝓕_{𝓗^±}[δ]`, `𝓕_{𝓗^±}[1]` on tempered
  distributions.

On the span `𝒟` of the `φ_{s,P}` in `𝓢(ℝᵐ; ℂ_m)` (`cliffordHermiteSpan`) the exponentials are the
power series `∑ₙ (1/n!)(−it)ⁿAⁿ` (`opExpSeries`), convergent on finite sums of eigenfunctions:

* `opExpSeries_oscillator` — `exp(−iπ/2 𝓗) = 𝓕` on `𝒟`; `cliffordFourierPlusSeries`,
  `cliffordFourierMinusSeries` — `𝓕_{𝓗^±}` on `𝒟`, equal there to the `L²` operators
  (`toLp_cliffordFourierPlusSeries`) and to `exp(∓iπ/2 (Γ − m/2)) 𝓕` (`cliffordFourierSeries_eq`);
* `cliffordFourierPlusSeries_dirac_add_pos` and its three siblings — the creation and annihilation
  operators `∂ ∓ x` intertwine `𝓕_{𝓗^+}` and `𝓕_{𝓗^−}`; hence the multiplication and
  differentiation rules `cliffordFourierSeries_pos`, `cliffordFourierSeries_dirac`, their powers
  and the mixed products (`map_pow_mul_of_cliffordHermiteSpan`);
* `opExpSeries_gamma_dirac_pos` — `exp(−itΓ) ∂ = ∂ exp(−it(m − 1 − Γ))`, likewise for `x`;
  `cliffordFourierSeries_map_of_fourier` — operators (anti-)invariant under `𝓕` and commuting with
  `Γ` are (anti-)invariant under `𝓕_{𝓗^±}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Real LineDeriv
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## Operator exponentials of diagonal operators -/

variable (hm : 0 < m)

/-- **`exp(−i t A)`** for the diagonal operator `A` with eigenvalue `μ_{s,k}` on `𝒱_{s,k}`:
the multiplier `e^{−i t μ_{s,k}}` of the Hilbert sum `L²(ℝᵐ; ℂ_m) = ⨁̂ 𝒱_{s,k}`. -/
def cliffordSpectralExp (μ : ℕ × ℕ → ℝ) (t : ℝ) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  hilbertSumMultiplier (cliffordHermitePiece_isHilbertSum hm)
    (c := fun i => Complex.exp (-(Complex.I * ((t * μ i : ℝ) : ℂ)))) (C := 1)
    fun _ => (norm_cexp_neg_I_mul _).le

theorem cliffordSpectralExp_of_mem (μ : ℕ × ℕ → ℝ) (t : ℝ) {i : ℕ × ℕ} {v : ComplexCliffordL2 m}
    (hv : v ∈ cliffordHermitePiece m i) :
    cliffordSpectralExp hm μ t v = Complex.exp (-(Complex.I * ((t * μ i : ℝ) : ℂ))) • v :=
  hilbertSumMultiplier_of_mem _ _ hv

theorem cliffordSpectralExp_cliffordHermiteFunctionL2 (μ : ℕ × ℕ → ℝ) (t : ℝ) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordSpectralExp hm μ t (cliffordHermiteFunctionL2 m s P) =
      Complex.exp (-(Complex.I * ((t * μ (s, k) : ℝ) : ℂ))) • cliffordHermiteFunctionL2 m s P :=
  cliffordSpectralExp_of_mem hm μ t (cliffordHermiteFunctionL2_mem_piece hP)

/-- **Composition**: `exp(−i t A) exp(−i t' B) = exp(−i t'' C)` when `t μ_A + t' μ_B = t'' μ_C`. -/
theorem cliffordSpectralExp_comp {μ ν κ : ℕ × ℕ → ℝ} {t t' t'' : ℝ}
    (h : ∀ i, t * μ i + t' * ν i = t'' * κ i) :
    (cliffordSpectralExp hm μ t).comp (cliffordSpectralExp hm ν t') = cliffordSpectralExp hm κ t'' :=
  continuousLinearMap_ext_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) fun i v hv => by
    rw [ContinuousLinearMap.comp_apply, cliffordSpectralExp_of_mem hm _ _ hv, map_smul,
      cliffordSpectralExp_of_mem hm _ _ hv, cliffordSpectralExp_of_mem hm _ _ hv, smul_smul,
      ← Complex.exp_add, ← h i]
    congr 2
    push_cast; ring

/-- `exp(−i·0·A) = 1`. -/
theorem cliffordSpectralExp_zero (μ : ℕ × ℕ → ℝ) :
    cliffordSpectralExp hm μ 0 = ContinuousLinearMap.id ℂ _ :=
  continuousLinearMap_ext_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) fun i v hv => by
    rw [cliffordSpectralExp_of_mem hm _ _ hv]
    simp

/-- Two multipliers agree when their phases do: `t μ_i = t' ν_i` for every `i`. -/
theorem cliffordSpectralExp_congr {μ ν : ℕ × ℕ → ℝ} {t t' : ℝ} (h : ∀ i, t * μ i = t' * ν i) :
    cliffordSpectralExp hm μ t = cliffordSpectralExp hm ν t' :=
  continuousLinearMap_ext_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) fun i v hv => by
    rw [cliffordSpectralExp_of_mem hm _ _ hv, cliffordSpectralExp_of_mem hm _ _ hv, h i]

/-- Two diagonal exponentials commute. -/
theorem cliffordSpectralExp_comm (μ ν : ℕ × ℕ → ℝ) (t t' : ℝ) :
    (cliffordSpectralExp hm μ t).comp (cliffordSpectralExp hm ν t') =
      (cliffordSpectralExp hm ν t').comp (cliffordSpectralExp hm μ t) :=
  hilbertSumMultiplier_comm _ _ _

/-! ## The eigenvalues -/

/-- The eigenvalue `s + k` of `𝓗` on `𝒱_{s,k}`. -/
def oscillatorEigen (i : ℕ × ℕ) : ℝ := (i.1 + i.2 : ℕ)

variable (m) in
/-- The eigenvalue of `Γ − m/2` on `𝒱_{s,k}`. -/
def gammaShiftEigen (i : ℕ × ℕ) : ℝ := cliffordHermiteGammaEigenvalue m i.2 i.1 - m / 2

variable (m) in
/-- The eigenvalue `C^+_{s,m,k} = C_{s,m,k} − m/2` of `𝓗^+` on `𝒱_{s,k}`. -/
def hPlusEigen (i : ℕ × ℕ) : ℝ := positionPowerDiracConstant m i.2 i.1 - m / 2

variable (m) in
/-- The eigenvalue `C^-_{s,m,k} = C_{s+1,m,k} − m/2` of `𝓗^−` on `𝒱_{s,k}`. -/
def hMinusEigen (i : ℕ × ℕ) : ℝ := positionPowerDiracConstant m i.2 (i.1 + 1) - m / 2

/-- `C^+ = (s + k) + (γ − m/2)`. -/
theorem hPlusEigen_eq (i : ℕ × ℕ) : hPlusEigen m i = oscillatorEigen i + gammaShiftEigen m i := by
  rcases i with ⟨s, k⟩
  simp only [hPlusEigen, oscillatorEigen, gammaShiftEigen, cliffordHermiteGammaEigenvalue,
    positionPowerDiracConstant]
  by_cases hs : Even s <;> simp only [hs, ↓reduceIte] <;> push_cast <;> ring

/-- `C^− = (s + k) − (γ − m/2)`. -/
theorem hMinusEigen_eq (i : ℕ × ℕ) : hMinusEigen m i = oscillatorEigen i - gammaShiftEigen m i := by
  rcases i with ⟨s, k⟩
  simp only [hMinusEigen, oscillatorEigen, gammaShiftEigen, cliffordHermiteGammaEigenvalue,
    positionPowerDiracConstant]
  by_cases hs : Even s <;> simp only [hs, Nat.even_add_one, not_true_eq_false, not_false_eq_true,
    ↓reduceIte] <;> push_cast <;> ring

/-- **`C^+_{s,m,k}`**: `s − m/2` for even `s`, `s − 1 + m/2 + 2k` for odd `s`. -/
theorem hPlusEigen_eq_ite (s k : ℕ) :
    hPlusEigen m (s, k) = if Even s then (s : ℝ) - m / 2 else (s : ℝ) - 1 + m / 2 + 2 * k := by
  simp only [hPlusEigen, positionPowerDiracConstant]
  split_ifs <;> ring

/-- **`C^−_{s,m,k}`**: `s + m/2 + 2k` for even `s`, `s + 1 − m/2` for odd `s`. -/
theorem hMinusEigen_eq_ite (s k : ℕ) :
    hMinusEigen m (s, k) = if Even s then (s : ℝ) + m / 2 + 2 * k else (s : ℝ) + 1 - m / 2 := by
  simp only [hMinusEigen, positionPowerDiracConstant, Nat.even_add_one]
  by_cases hs : Even s <;> simp only [hs, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
    push_cast <;> ring

/-! ## The operators -/

/-- **`exp(−iπ/2 𝓗)`** on `L²(ℝᵐ; ℂ_m)`. -/
def oscillatorExp : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  cliffordSpectralExp hm oscillatorEigen (π / 2)

/-- **`exp(−i t (Γ − m/2))`** on `L²(ℝᵐ; ℂ_m)`; `t = ±π/2` gives the paper's
`𝒯_{±(Γ − m/2)} = exp(∓iπ/2 (Γ − m/2))`. -/
def gammaExp (t : ℝ) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  cliffordSpectralExp hm (gammaShiftEigen m) t

/-- **The Clifford–Fourier transform `𝓕_{𝓗^+} = exp(−iπ/2 𝓗^+)`** on `L²(ℝᵐ; ℂ_m)`. -/
def cliffordFourierPlus : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  cliffordSpectralExp hm (hPlusEigen m) (π / 2)

/-- **The Clifford–Fourier transform `𝓕_{𝓗^−} = exp(−iπ/2 𝓗^−)`** on `L²(ℝᵐ; ℂ_m)`. -/
def cliffordFourierMinus : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  cliffordSpectralExp hm (hMinusEigen m) (π / 2)

/-! ## `φ_{s,P}` as an eigenfunction, for `P ∈ homogeneousMonogenicSubmodule m k` -/

theorem hPlus_cliffordHermiteFunction_of_mem {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    (schwartzDiracWeyl m).hPlus (cliffordHermiteFunction m s P) =
      ((hPlusEigen m (s, k) : ℝ) : ℂ) • cliffordHermiteFunction m s P :=
  have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
  hPlus_cliffordHermiteFunction hP'.1 hP'.2 s

theorem hMinus_cliffordHermiteFunction_of_mem {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    (schwartzDiracWeyl m).hMinus (cliffordHermiteFunction m s P) =
      ((hMinusEigen m (s, k) : ℝ) : ℂ) • cliffordHermiteFunction m s P :=
  have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
  hMinus_cliffordHermiteFunction hP'.1 hP'.2 s

theorem gamma_cliffordHermiteFunction_of_mem {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    (schwartzDiracWeyl m).gamma (cliffordHermiteFunction m s P) =
      (cliffordHermiteGammaEigenvalue m k s : ℂ) • cliffordHermiteFunction m s P :=
  have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
  gamma_cliffordHermiteFunction hP'.1 hP'.2 s

include hm in
theorem unitaryFourier_cliffordHermiteFunction_of_mem {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    unitaryFourier _ _ (cliffordHermiteFunction m s P) =
      (-Complex.I) ^ (s + k) • cliffordHermiteFunction m s P :=
  have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
  unitaryFourier_cliffordHermiteFunction hP'.1 hP'.2 hm s

/-! ## Continuous linear maps agreeing on the `φ_{s,P}` -/

include hm in
/-- Two continuous linear maps of `L²(ℝᵐ; ℂ_m)` agreeing on every `φ_{s,P}` are equal. -/
theorem ext_cliffordHermiteFunctionL2 {S T : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m}
    (h : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      S (cliffordHermiteFunctionL2 m s P) = T (cliffordHermiteFunctionL2 m s P)) : S = T :=
  continuousLinearMap_ext_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) fun i _ hv =>
    LinearMap.eqOn_span (f := (S : ComplexCliffordL2 m →ₗ[ℂ] ComplexCliffordL2 m)) (g := T)
      (by rintro _ ⟨P, hP, rfl⟩; exact h i.1 i.2 P hP) hv

include hm in
/-- **`F[φ_{s,P}] = (−i)^{s+k} φ_{s,P}` in `L²`**. -/
theorem unitaryFourierL2_cliffordHermiteFunctionL2 {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    unitaryFourierL2 _ _ (cliffordHermiteFunctionL2 m s P) =
      (-Complex.I) ^ (s + k) • cliffordHermiteFunctionL2 m s P := by
  rw [cliffordHermiteFunctionL2_apply, unitaryFourierL2_toLp,
    unitaryFourier_cliffordHermiteFunction_of_mem hm hP, toLp_two_smul]

variable (m) in
/-- The Fourier transform of `L²(ℝᵐ; ℂ_m)` as a continuous linear map. -/
def fourierL2 : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  (unitaryFourierL2 (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)).toContinuousLinearEquiv

theorem fourierL2_apply (u : ComplexCliffordL2 m) : fourierL2 m u = unitaryFourierL2 _ _ u := rfl

/-- **(5): `F = exp(−iπ/2 𝓗)` on `L²(ℝᵐ; ℂ_m)`**. -/
theorem fourierL2_eq_oscillatorExp : fourierL2 m = oscillatorExp hm :=
  ext_cliffordHermiteFunctionL2 hm fun s k P hP => by
    rw [fourierL2_apply, unitaryFourierL2_cliffordHermiteFunctionL2 hm hP, oscillatorExp,
      cliffordSpectralExp_cliffordHermiteFunctionL2 hm _ _ hP, oscillatorEigen,
      cexp_neg_I_pi_div_two_mul_nat]

/-! ## Corollary 1, the series representation and (6) -/

/-- **Corollary 1**: `𝓕_{𝓗^+}[φ_{s,P}] = exp(−iπ/2 C^+_{s,m,k}) φ_{s,P}`. -/
theorem cliffordFourierPlus_cliffordHermiteFunctionL2 {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFourierPlus hm (cliffordHermiteFunctionL2 m s P) =
      Complex.exp (-(Complex.I * ((π / 2 * hPlusEigen m (s, k) : ℝ) : ℂ))) •
        cliffordHermiteFunctionL2 m s P :=
  cliffordSpectralExp_cliffordHermiteFunctionL2 hm _ _ hP

/-- **Corollary 1**: `𝓕_{𝓗^−}[φ_{s,P}] = exp(−iπ/2 C^−_{s,m,k}) φ_{s,P}`. -/
theorem cliffordFourierMinus_cliffordHermiteFunctionL2 {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFourierMinus hm (cliffordHermiteFunctionL2 m s P) =
      Complex.exp (-(Complex.I * ((π / 2 * hMinusEigen m (s, k) : ℝ) : ℂ))) •
        cliffordHermiteFunctionL2 m s P :=
  cliffordSpectralExp_cliffordHermiteFunctionL2 hm _ _ hP

/-- **The series representation**: `exp(−i t A) f = ∑_{s,k} e^{−i t μ_{s,k}} P_{s,k} f`. -/
theorem hasSum_cliffordSpectralExp (μ : ℕ × ℕ → ℝ) (t : ℝ) (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I * ((t * μ i : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (cliffordSpectralExp hm μ t f) :=
  hasSum_hilbertSumMultiplier _ _ f

include hm in
/-- **The series expansion of `𝓕[f]`**: `𝓕[f] = ∑_{s,k} exp(−i(s + k)π/2) P_{s,k} f`. -/
theorem hasSum_fourierL2 (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I * ((π / 2 * oscillatorEigen i : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (fourierL2 m f) := by
  rw [fourierL2_eq_oscillatorExp hm]
  exact hasSum_cliffordSpectralExp hm _ _ f

/-- **`exp(∓iπ/2 (Γ − m/2)) = e^{±iπm/4} exp(∓iπ/2 Γ)`**. -/
theorem gammaExp_eq_smul (t : ℝ) :
    gammaExp hm t = Complex.exp (Complex.I * ((t * (m / 2) : ℝ) : ℂ)) •
      cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) t :=
  ext_cliffordHermiteFunctionL2 hm fun s k P hP => by
    rw [gammaExp, cliffordSpectralExp_cliffordHermiteFunctionL2 hm _ _ hP,
      smul_apply, cliffordSpectralExp_cliffordHermiteFunctionL2 hm _ _ hP,
      smul_smul, ← Complex.exp_add, gammaShiftEigen]
    congr 2
    push_cast; ring

/-- **(6)**: `𝓕_{𝓗^+} = exp(−iπ/2 (Γ − m/2)) 𝓕`. -/
theorem cliffordFourierPlus_eq : cliffordFourierPlus hm = (gammaExp hm (π / 2)).comp (fourierL2 m) := by
  rw [fourierL2_eq_oscillatorExp hm, gammaExp, oscillatorExp, cliffordFourierPlus,
    cliffordSpectralExp_comp hm (κ := hPlusEigen m) (t'' := π / 2)
      fun i => by rw [hPlusEigen_eq]; ring]

/-- **(6)**: `𝓕_{𝓗^−} = exp(iπ/2 (Γ − m/2)) 𝓕`. -/
theorem cliffordFourierMinus_eq :
    cliffordFourierMinus hm = (gammaExp hm (-(π / 2))).comp (fourierL2 m) := by
  rw [fourierL2_eq_oscillatorExp hm, gammaExp, oscillatorExp, cliffordFourierMinus,
    cliffordSpectralExp_comp hm (κ := hMinusEigen m) (t'' := π / 2)
      fun i => by rw [hMinusEigen_eq]; ring]

/-- `exp(−iπ/2 (𝓗 ± Γ)) = exp(−iπ/2 𝓗) exp(∓iπ/2 Γ) = exp(∓iπ/2 Γ) exp(−iπ/2 𝓗)`: `𝓗` and `Γ`
commute. -/
theorem cliffordSpectralExp_oscillator_add_gamma (σ : ℝ) :
    cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 2) =
      (oscillatorExp hm).comp
        (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (σ * (π / 2))) ∧
    cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 2) =
      (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (σ * (π / 2))).comp
        (oscillatorExp hm) := by
  constructor
  · rw [oscillatorExp, cliffordSpectralExp_comp hm
      (κ := fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
      (t'' := π / 2) fun i => by ring]
  · rw [oscillatorExp, cliffordSpectralExp_comp hm
      (κ := fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
      (t'' := π / 2) fun i => by ring]

/-- **`𝓕_{𝓗^+} 𝓕_{𝓗^−} = 𝓕_{𝓗^−} 𝓕_{𝓗^+} = 𝓕²`**, the parity operator `f ↦ f(−·)`. -/
theorem cliffordFourierPlus_comp_cliffordFourierMinus :
    (cliffordFourierPlus hm).comp (cliffordFourierMinus hm) = (fourierL2 m).comp (fourierL2 m) ∧
    (cliffordFourierMinus hm).comp (cliffordFourierPlus hm) = (fourierL2 m).comp (fourierL2 m) ∧
    ∀ f, (fourierL2 m).comp (fourierL2 m) f = parityL2 _ _ f := by
  refine ⟨?_, ?_, fun f => unitaryFourierL2_unitaryFourierL2 f⟩
  · rw [fourierL2_eq_oscillatorExp hm, oscillatorExp, cliffordFourierPlus, cliffordFourierMinus,
      cliffordSpectralExp_comp hm (κ := fun i => 2 * oscillatorEigen i) (t'' := π / 2)
        fun i => by rw [hPlusEigen_eq, hMinusEigen_eq]; ring,
      cliffordSpectralExp_comp hm (κ := fun i => 2 * oscillatorEigen i) (t'' := π / 2)
        fun i => by ring]
  · rw [fourierL2_eq_oscillatorExp hm, oscillatorExp, cliffordFourierPlus, cliffordFourierMinus,
      cliffordSpectralExp_comp hm (κ := fun i => 2 * oscillatorEigen i) (t'' := π / 2)
        fun i => by rw [hPlusEigen_eq, hMinusEigen_eq]; ring,
      cliffordSpectralExp_comp hm (κ := fun i => 2 * oscillatorEigen i) (t'' := π / 2)
        fun i => by ring]

/-- **The inversion**: `(𝓕_{𝓗^±})^{−1} = exp(iπ/2 𝓗^±) = exp(±iπ/2 (Γ − m/2)) 𝓕^{−1}`. -/
theorem cliffordFourierPlus_inverse :
    (cliffordFourierPlus hm).comp (cliffordSpectralExp hm (hPlusEigen m) (-(π / 2))) =
        ContinuousLinearMap.id ℂ _ ∧
      (cliffordSpectralExp hm (hPlusEigen m) (-(π / 2))).comp (cliffordFourierPlus hm) =
        ContinuousLinearMap.id ℂ _ ∧
      ∀ f, cliffordSpectralExp hm (hPlusEigen m) (-(π / 2)) f =
        gammaExp hm (-(π / 2)) ((unitaryFourierL2 _ _).symm f) := by
  refine ⟨?_, ?_, fun f => ?_⟩
  · rw [cliffordFourierPlus, cliffordSpectralExp_comp hm (κ := hPlusEigen m) (t'' := 0)
      fun i => by ring, cliffordSpectralExp_zero]
  · rw [cliffordFourierPlus, cliffordSpectralExp_comp hm (κ := hPlusEigen m) (t'' := 0)
      fun i => by ring, cliffordSpectralExp_zero]
  · have hF : fourierL2 m ((unitaryFourierL2 _ _).symm f) = f :=
      (unitaryFourierL2 _ _).apply_symm_apply f
    conv_lhs => rw [← hF]
    rw [← ContinuousLinearMap.comp_apply, fourierL2_eq_oscillatorExp hm, oscillatorExp,
      cliffordSpectralExp_comp hm (κ := gammaShiftEigen m) (t'' := -(π / 2))
        fun i => by rw [hPlusEigen_eq]; ring]
    rfl

/-- **The inversion**: `(𝓕_{𝓗^−})^{−1} = exp(iπ/2 𝓗^−) = exp(−iπ/2 (Γ − m/2)) 𝓕^{−1}`. -/
theorem cliffordFourierMinus_inverse :
    (cliffordFourierMinus hm).comp (cliffordSpectralExp hm (hMinusEigen m) (-(π / 2))) =
        ContinuousLinearMap.id ℂ _ ∧
      (cliffordSpectralExp hm (hMinusEigen m) (-(π / 2))).comp (cliffordFourierMinus hm) =
        ContinuousLinearMap.id ℂ _ ∧
      ∀ f, cliffordSpectralExp hm (hMinusEigen m) (-(π / 2)) f =
        gammaExp hm (π / 2) ((unitaryFourierL2 _ _).symm f) := by
  refine ⟨?_, ?_, fun f => ?_⟩
  · rw [cliffordFourierMinus, cliffordSpectralExp_comp hm (κ := hMinusEigen m) (t'' := 0)
      fun i => by ring, cliffordSpectralExp_zero]
  · rw [cliffordFourierMinus, cliffordSpectralExp_comp hm (κ := hMinusEigen m) (t'' := 0)
      fun i => by ring, cliffordSpectralExp_zero]
  · have hF : fourierL2 m ((unitaryFourierL2 _ _).symm f) = f :=
      (unitaryFourierL2 _ _).apply_symm_apply f
    conv_lhs => rw [← hF]
    rw [← ContinuousLinearMap.comp_apply, fourierL2_eq_oscillatorExp hm, oscillatorExp,
      cliffordSpectralExp_comp hm (κ := gammaShiftEigen m) (t'' := π / 2)
        fun i => by rw [hMinusEigen_eq]; ring]
    rfl

/-- **The diagram** of §4.2, with `𝒯_T = exp(−iπ/2 T)`: `𝒯_{Γ−m/2} 𝓕 = 𝓕_{𝓗^+}`,
`𝒯_{−Γ+m/2} 𝓕 = 𝓕_{𝓗^−}`, `𝒯_{−Γ+m/2} 𝓕_{𝓗^+} = 𝓕`, `𝒯_{Γ−m/2} 𝓕_{𝓗^−} = 𝓕`, and
`𝓕 𝓕 = 𝓕_{𝓗^−} 𝓕_{𝓗^+} = 𝓕_{𝓗^+} 𝓕_{𝓗^−}`. -/
theorem cliffordFourier_diagram :
    (gammaExp hm (π / 2)).comp (fourierL2 m) = cliffordFourierPlus hm ∧
    (gammaExp hm (-(π / 2))).comp (fourierL2 m) = cliffordFourierMinus hm ∧
    (gammaExp hm (-(π / 2))).comp (cliffordFourierPlus hm) = fourierL2 m ∧
    (gammaExp hm (π / 2)).comp (cliffordFourierMinus hm) = fourierL2 m ∧
    (cliffordFourierMinus hm).comp (cliffordFourierPlus hm) = (fourierL2 m).comp (fourierL2 m) ∧
    (cliffordFourierPlus hm).comp (cliffordFourierMinus hm) = (fourierL2 m).comp (fourierL2 m) := by
  refine ⟨(cliffordFourierPlus_eq hm).symm, (cliffordFourierMinus_eq hm).symm, ?_, ?_,
    (cliffordFourierPlus_comp_cliffordFourierMinus hm).2.1,
    (cliffordFourierPlus_comp_cliffordFourierMinus hm).1⟩
  · rw [fourierL2_eq_oscillatorExp hm, gammaExp, cliffordFourierPlus, oscillatorExp,
      cliffordSpectralExp_comp hm (κ := oscillatorEigen) (t'' := π / 2)
        fun i => by rw [hPlusEigen_eq]; ring]
  · rw [fourierL2_eq_oscillatorExp hm, gammaExp, cliffordFourierMinus, oscillatorExp,
      cliffordSpectralExp_comp hm (κ := oscillatorEigen) (t'' := π / 2)
        fun i => by rw [hMinusEigen_eq]; ring]

/-- **The integral representation**, read through (6):
`𝓕_{𝓗^±}[f] = exp(∓iπ/2 (Γ − m/2))[y ↦ (2π)^{−m/2} ∫ e^{−i⟨x, y⟩} f(x) dx]` for `f ∈ 𝓢(ℝᵐ; ℂ_m)`. -/
theorem cliffordFourierPlus_toLp (f : CliffordSchwartz m) :
    cliffordFourierPlus hm (f.toLp 2) = gammaExp hm (π / 2) ((unitaryFourier _ _ f).toLp 2) ∧
      ∀ y, unitaryFourier _ _ f y = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
        ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x := by
  refine ⟨?_, fun y => ?_⟩
  · rw [cliffordFourierPlus_eq hm, ContinuousLinearMap.comp_apply, fourierL2_apply,
      unitaryFourierL2_toLp]
  · rw [unitaryFourier_apply, finrank_euclideanSpace_fin]

/-- The integral representation of `𝓕_{𝓗^−}`. -/
theorem cliffordFourierMinus_toLp (f : CliffordSchwartz m) :
    cliffordFourierMinus hm (f.toLp 2) = gammaExp hm (-(π / 2)) ((unitaryFourier _ _ f).toLp 2) := by
  rw [cliffordFourierMinus_eq hm, ContinuousLinearMap.comp_apply, fourierL2_apply,
    unitaryFourierL2_toLp]

/-! ## Operators commuting with `Γ` commute with `exp(−i t (Γ − m/2))` -/

/-- A Schwartz eigenfunction of `Γ` with eigenvalue `c` is orthogonal to the pieces on which
`Γ` has another eigenvalue: `Γ` is formally symmetric. -/
theorem starProjection_toLp_eq_zero_of_gamma {g : CliffordSchwartz m} {c : ℝ}
    (hg : (schwartzDiracWeyl m).gamma g = (c : ℂ) • g) {i : ℕ × ℕ}
    (hi : cliffordHermiteGammaEigenvalue m i.2 i.1 ≠ c) :
    (cliffordHermitePiece m i).starProjection (g.toLp 2) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    have h := isSchwartzAdjoint_gamma (cliffordHermiteFunction m i.1 P) g
    rw [gamma_cliffordHermiteFunction_of_mem hP, hg, toLp_two_smul, toLp_two_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    have hne : ((cliffordHermiteGammaEigenvalue m i.2 i.1 : ℝ) : ℂ) - c ≠ 0 :=
      sub_ne_zero.2 (by exact_mod_cast hi)
    have h0 : (((cliffordHermiteGammaEigenvalue m i.2 i.1 : ℝ) : ℂ) - c) *
        inner ℂ ((cliffordHermiteFunction m i.1 P).toLp 2) (g.toLp 2) = 0 := by
      rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.1 h0).resolve_left hne
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- **An operator commuting with `Γ` on Schwartz functions commutes with `exp(−i t (Γ − m/2))`**
on `L²`. -/
theorem gammaExp_comp_of_commute {U : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m}
    {U' : Module.End ℂ (CliffordSchwartz m)} (hU : ∀ f, U (f.toLp 2) = (U' f).toLp 2)
    (hΓ : ∀ f, (schwartzDiracWeyl m).gamma (U' f) = U' ((schwartzDiracWeyl m).gamma f)) (t : ℝ) :
    (gammaExp hm t).comp U = U.comp (gammaExp hm t) := by
  unfold gammaExp cliffordSpectralExp
  refine hilbertSumMultiplier_comp_of_starProjection _ _ fun i v hv j hj => ?_
  have hγ : cliffordHermiteGammaEigenvalue m j.2 j.1 ≠ cliffordHermiteGammaEigenvalue m i.2 i.1 := by
    intro h
    exact hj (by simp only [gammaShiftEigen, h])
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    rw [cliffordHermiteFunctionL2_apply, hU]
    refine starProjection_toLp_eq_zero_of_gamma ?_ hγ
    rw [hΓ, gamma_cliffordHermiteFunction_of_mem hP, map_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, map_smul, hx, smul_zero]

/-! ## Proposition 3 (ii): the change of scale -/

/-- **`Γ` commutes with the dilations**: `Γ[f(a ·)] = (Γ f)(a ·)`, `Γ` being homogeneous of degree
zero. -/
theorem gamma_schwartzDilation {a : ℝ} (ha : a ≠ 0) (f : CliffordSchwartz m) :
    (schwartzDiracWeyl m).gamma (schwartzDilation _ _ a ha f) =
      schwartzDilation _ _ a ha ((schwartzDiracWeyl m).gamma f) := by
  set Sa : Module.End ℂ (CliffordSchwartz m) := (schwartzDilation _ _ a ha).toLinearMap
  set S := schwartzDiracWeyl m
  have hD : ∀ j, S.D j * Sa = (a : ℂ) • (Sa * S.D j) := fun j => LinearMap.ext fun g => by
    change ∂_{unitVec j} (schwartzDilation _ _ a ha g) = (a : ℂ) • schwartzDilation _ _ a ha (∂_{unitVec j} g)
    rw [schwartzDilation_lineDerivOp, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast ha), one_smul]
  have hX : ∀ j, S.X j * Sa = ((a⁻¹ : ℝ) : ℂ) • (Sa * S.X j) := fun j => LinearMap.ext fun g =>
    SchwartzMap.ext fun x => by
      change schwartzCoordOp j (schwartzDilation _ _ a ha g) x =
        ((a⁻¹ : ℝ) : ℂ) • schwartzDilation _ _ a ha (schwartzCoordOp j g) x
      rw [schwartzCoordOp_apply, schwartzDilation_apply, schwartzDilation_apply, schwartzCoordOp_apply,
        smul_smul, PiLp.smul_apply, smul_eq_mul]
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      congr 1
      push_cast
      field_simp
  have hG : ∀ j, S.G j * Sa = Sa * S.G j := fun j => LinearMap.ext fun g => SchwartzMap.ext fun x => rfl
  have hXD : ∀ i j, S.X i * S.D j * Sa = Sa * (S.X i * S.D j) := fun i j => by
    rw [mul_assoc, hD, mul_smul_comm, ← mul_assoc, hX, smul_mul_assoc, smul_smul, mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast ha), one_smul]
  exact congrArg (fun T : Module.End ℂ (CliffordSchwartz m) => T f) (S.gamma_mul_of_commute hG hXD)

/-- **Proposition 3 (ii), the change of scale**: `𝓕_{𝓗^±}[f(a ·)](y) = a^{−m} 𝓕_{𝓗^±}[f](y/a)`,
`a > 0`, on `L²(ℝᵐ; ℂ_m)`. -/
theorem cliffordFourierPlus_dilationL2 {a : ℝ} (ha : 0 < a) (u : ComplexCliffordL2 m) :
    cliffordFourierPlus hm (dilationL2 _ _ ha u) =
        (((a ^ m)⁻¹ : ℝ) : ℂ) • dilationL2 _ _ (inv_pos.2 ha) (cliffordFourierPlus hm u) ∧
      cliffordFourierMinus hm (dilationL2 _ _ ha u) =
        (((a ^ m)⁻¹ : ℝ) : ℂ) • dilationL2 _ _ (inv_pos.2 ha) (cliffordFourierMinus hm u) := by
  have hcomm : ∀ t, (gammaExp hm t).comp (dilationL2 _ (CliffordCoordVec m) (inv_pos.2 ha)) =
      (dilationL2 _ _ (inv_pos.2 ha)).comp (gammaExp hm t) := fun t =>
    gammaExp_comp_of_commute hm (U' := (schwartzDilation _ _ a⁻¹ (inv_pos.2 ha).ne').toLinearMap)
      (fun f => dilationL2_toLp (inv_pos.2 ha) f)
      (fun f => gamma_schwartzDilation (inv_pos.2 ha).ne' f) t
  have hF := unitaryFourierL2_dilationL2 (V := EuclideanSpace ℝ (Fin m)) (H := CliffordCoordVec m) ha u
  rw [finrank_euclideanSpace_fin] at hF
  constructor
  · rw [cliffordFourierPlus_eq hm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fourierL2_apply, fourierL2_apply, hF, map_smul, ← ContinuousLinearMap.comp_apply, hcomm]
    rfl
  · rw [cliffordFourierMinus_eq hm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fourierL2_apply, fourierL2_apply, hF, map_smul, ← ContinuousLinearMap.comp_apply, hcomm]
    rfl

/-! ## Proposition 3 (i): linearity with right Clifford coefficients -/

/-- Right multiplication by `λ ∈ ℂ_m` on `𝓢(ℝᵐ; ℂ_m)`. -/
def schwartzRightMulOp (lam : CliffordCoordVec m) : Module.End ℂ (CliffordSchwartz m) :=
  (postcompCLM (cliffordMulRightCC lam) : CliffordSchwartz m →L[ℂ] CliffordSchwartz m).toLinearMap

/-- **Right multiplication `f ↦ f λ` by `λ ∈ ℂ_m` on `L²(ℝᵐ; ℂ_m)`**. -/
def rightMulL2 (lam : CliffordCoordVec m) : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m :=
  (cliffordMulRightCC lam).compLpL 2 volume

theorem rightMulL2_toLp (lam : CliffordCoordVec m) (f : CliffordSchwartz m) :
    rightMulL2 lam (f.toLp 2) = (schwartzRightMulOp lam f).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) (cliffordMulRightCC lam)
    (f.toLp 2), f.coeFn_toLp 2 volume, (schwartzRightMulOp lam f).coeFn_toLp 2 volume]
    with x h1 h2 h3
  rw [rightMulL2, h1, h2, h3]
  rfl

theorem gamma_schwartzRightMulOp (lam : CliffordCoordVec m) (f : CliffordSchwartz m) :
    (schwartzDiracWeyl m).gamma (schwartzRightMulOp lam f) =
      schwartzRightMulOp lam ((schwartzDiracWeyl m).gamma f) := by
  set S := schwartzDiracWeyl m
  have hG : ∀ i, S.G i * schwartzRightMulOp lam = schwartzRightMulOp lam * S.G i := fun i =>
    LinearMap.ext fun g => SchwartzMap.ext fun x => by
      change cliffordMulC _ (cliffordMulRightCC lam (g x)) = cliffordMulRightCC lam (cliffordMulC _ (g x))
      rw [← ContinuousLinearMap.comp_apply, cliffordMulC_comm_cliffordMulRightCC,
        ContinuousLinearMap.comp_apply]
  have hX : ∀ i, S.X i * schwartzRightMulOp lam = schwartzRightMulOp lam * S.X i := fun i =>
    LinearMap.ext fun g => SchwartzMap.ext fun x => by
      change schwartzCoordOp i (schwartzRightMulOp lam g) x =
        cliffordMulRightCC lam (schwartzCoordOp i g x)
      rw [schwartzCoordOp_apply, schwartzCoordOp_apply, map_smul]
      rfl
  have hD : ∀ j, S.D j * schwartzRightMulOp lam = schwartzRightMulOp lam * S.D j := fun j =>
    LinearMap.ext fun g => lineDerivOp_postcompCLM _ _ g
  have hXD : ∀ i j, S.X i * S.D j * schwartzRightMulOp lam =
      schwartzRightMulOp lam * (S.X i * S.D j) := fun i j => by
    rw [mul_assoc, hD, ← mul_assoc, hX, mul_assoc]
  exact congrArg (fun T : Module.End ℂ (CliffordSchwartz m) => T f) (S.gamma_mul_of_commute hG hXD)

include hm in
/-- The Fourier transform commutes with the right multiplications. -/
theorem fourierL2_comp_rightMulL2 (lam : CliffordCoordVec m) :
    (fourierL2 m).comp (rightMulL2 lam) = (rightMulL2 lam).comp (fourierL2 m) :=
  ext_cliffordHermiteFunctionL2 hm fun s k P hP => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cliffordHermiteFunctionL2_apply,
      rightMulL2_toLp, fourierL2_apply, unitaryFourierL2_toLp, fourierL2_apply, unitaryFourierL2_toLp,
      rightMulL2_toLp]
    congr 1
    exact unitaryFourier_postcompCLM _ _

/-- **Proposition 3 (i)**: `𝓕_{𝓗^±}[f λ + g μ] = 𝓕_{𝓗^±}[f] λ + 𝓕_{𝓗^±}[g] μ`, `λ, μ ∈ ℂ_m`. -/
theorem cliffordFourier_rightMul (lam mu : CliffordCoordVec m) (f g : ComplexCliffordL2 m) :
    cliffordFourierPlus hm (rightMulL2 lam f + rightMulL2 mu g) =
        rightMulL2 lam (cliffordFourierPlus hm f) + rightMulL2 mu (cliffordFourierPlus hm g) ∧
      cliffordFourierMinus hm (rightMulL2 lam f + rightMulL2 mu g) =
        rightMulL2 lam (cliffordFourierMinus hm f) + rightMulL2 mu (cliffordFourierMinus hm g) := by
  have hR : ∀ (lam : CliffordCoordVec m) (t : ℝ) (u : ComplexCliffordL2 m),
      (gammaExp hm t).comp (fourierL2 m) (rightMulL2 lam u) =
        rightMulL2 lam ((gammaExp hm t).comp (fourierL2 m) u) := by
    intro lam t u
    have h1 := gammaExp_comp_of_commute hm (U' := schwartzRightMulOp lam) (rightMulL2_toLp lam)
      (gamma_schwartzRightMulOp lam) t
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (fourierL2 m),
      fourierL2_comp_rightMulL2 hm, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      h1]
    rfl
  constructor
  · rw [cliffordFourierPlus_eq hm, map_add, hR, hR]
  · rw [cliffordFourierMinus_eq hm, map_add, hR, hR]

/-! ## Proposition 4: radial functions -/

/-- A radial Schwartz function is annihilated by the angular derivatives `xᵢ ∂ⱼ − xⱼ ∂ᵢ`. -/
theorem angular_eq_zero_of_isRadial {f : CliffordSchwartz m} (hf : IsRadial f) (i j : Fin m) :
    ((schwartzDiracWeyl m).X i * (schwartzDiracWeyl m).D j -
      (schwartzDiracWeyl m).X j * (schwartzDiracWeyl m).D i) f = 0 := by
  ext1 x
  set v : EuclideanSpace ℝ (Fin m) := x i • unitVec j - x j • unitVec i
  have hxv : ⟪x, v⟫ = 0 := by
    simp only [v, inner_sub_right, inner_smul_right, inner_unitVec]; ring
  have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hpn : HasDerivAt (fun t : ℝ => x + (-t) • v) (-v) 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).smul_const v).const_add x
  have hg := (f.hasFDerivAt (x + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ) hp
  have hgn := (f.hasFDerivAt (x + (-(0 : ℝ)) • v)).comp_hasDerivAt (0 : ℝ) hpn
  simp only [zero_smul, add_zero, neg_zero] at hg hgn
  have heq : (⇑f ∘ fun t : ℝ => x + (-t) • v) = ⇑f ∘ fun t => x + t • v := by
    funext t
    refine hf _ _ ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_add_sq_real,
      inner_smul_right, inner_smul_right, hxv, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg]
    ring
  rw [heq] at hgn
  have h0 : fderiv ℝ f x v = 0 := by
    have h1 := hg.unique hgn
    rw [map_neg] at h1
    have h2 : (2 : ℝ) • fderiv ℝ f x v = 0 := by
      rw [two_smul]; nth_rewrite 2 [h1]; exact add_neg_cancel (fderiv ℝ f x v)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_apply, zero_apply]
  change schwartzCoordOp i (∂_{unitVec j} f) x - schwartzCoordOp j (∂_{unitVec i} f) x = 0
  rw [schwartzCoordOp_apply, schwartzCoordOp_apply, lineDerivOp_apply_eq_fderiv,
    lineDerivOp_apply_eq_fderiv, Complex.coe_smul, Complex.coe_smul, ← map_smul, ← map_smul,
    ← map_sub]
  exact h0

/-- **`Γ` does not affect radial functions**: `Γ f = 0` for `f` radial. -/
theorem gamma_eq_zero_of_isRadial {f : CliffordSchwartz m} (hf : IsRadial f) :
    (schwartzDiracWeyl m).gamma f = 0 := by
  rw [DiracWeylSystem.gamma, LinearMap.neg_apply, LinearMap.sum_apply]
  simp only [LinearMap.sum_apply, mul_apply_eq_comp, angular_eq_zero_of_isRadial hf, map_zero,
    Finset.sum_const_zero, neg_zero]

/-- `exp(−i t (Γ − m/2))` acts on an `L²` class annihilated by `Γ` (in the Schwartz sense) as
`e^{i t m/2}`. -/
theorem gammaExp_toLp_of_gamma_eq_zero {g : CliffordSchwartz m}
    (hg : (schwartzDiracWeyl m).gamma g = 0) (t : ℝ) :
    gammaExp hm t (g.toLp 2) = Complex.exp (Complex.I * ((t * (m / 2) : ℝ) : ℂ)) • g.toLp 2 := by
  have hg' : (schwartzDiracWeyl m).gamma g = ((0 : ℝ) : ℂ) • g := by rw [hg, Complex.ofReal_zero,
    zero_smul]
  have h1 := hasSum_cliffordSpectralExp hm (gammaShiftEigen m) t (g.toLp 2)
  have h2 := (hasSum_starProjection_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm)
    (g.toLp 2)).const_smul (Complex.exp (Complex.I * ((t * (m / 2) : ℝ) : ℂ)))
  refine h1.unique (h2.congr_fun fun i => ?_)
  by_cases hi : cliffordHermiteGammaEigenvalue m i.2 i.1 = 0
  · rw [gammaShiftEigen, hi]
    congr 2
    push_cast; ring
  · rw [starProjection_toLp_eq_zero_of_gamma hg' hi, smul_zero, smul_zero]

/-- **Proposition 4**: for a radial `f`, `𝓕_{𝓗^±}[f] = exp(±iπm/4) 𝓕[f]`. -/
theorem cliffordFourier_of_isRadial {f : CliffordSchwartz m} (hf : IsRadial f) :
    cliffordFourierPlus hm (f.toLp 2) =
        Complex.exp (Complex.I * (π / 4 * m)) • fourierL2 m (f.toLp 2) ∧
      cliffordFourierMinus hm (f.toLp 2) =
        Complex.exp (-(Complex.I * (π / 4 * m))) • fourierL2 m (f.toLp 2) := by
  have hΓ := gamma_eq_zero_of_isRadial (isRadial_unitaryFourier hf)
  constructor
  · rw [(cliffordFourierPlus_toLp hm f).1, gammaExp_toLp_of_gamma_eq_zero hm hΓ, fourierL2_apply,
      unitaryFourierL2_toLp]
    congr 2
    push_cast; ring
  · rw [cliffordFourierMinus_toLp hm f, gammaExp_toLp_of_gamma_eq_zero hm hΓ, fourierL2_apply,
      unitaryFourierL2_toLp]
    congr 2
    push_cast; ring

/-! ## Proposition 4: `δ` and `1` -/

section Distribution

open scoped SchwartzMap

variable (m) in
/-- Multiplication of `ℂ_m`-valued tempered distributions by `xⱼ`. -/
def distCoordOp (j : Fin m) :
    𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) →L[ℂ]
      𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) :=
  TemperedDistribution.smulLeftCLM _ fun x : EuclideanSpace ℝ (Fin m) => ((⟪x, unitVec j⟫ : ℝ) : ℂ)

variable (m) in
/-- `∂ⱼ` on `ℂ_m`-valued tempered distributions. -/
def distDerivOp (j : Fin m) :
    𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) →L[ℂ]
      𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) :=
  lineDerivOpCLM ℂ _ (unitVec j)

variable (m) in
/-- **The angular Dirac operator on `ℂ_m`-valued tempered distributions**,
`Γ = −∑_{i<j} eᵢeⱼ (xᵢ∂ⱼ − xⱼ∂ᵢ)`. -/
def distGamma :
    𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) →L[ℂ]
      𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) :=
  -∑ i, ∑ j ∈ Finset.Ioi i,
    (PointwiseConvergenceCLM.postcomp 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
      (cliffordMulC (euclideanCliffordGenerator i * euclideanCliffordGenerator j))).comp
      ((distCoordOp m i).comp (distDerivOp m j) - (distCoordOp m j).comp (distDerivOp m i))

variable (m) in
/-- A scalar tempered distribution as a `ℂ_m`-valued one. -/
def distScalar :
    𝓢'(EuclideanSpace ℝ (Fin m), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) :=
  PointwiseConvergenceCLM.postcomp _ ((ContinuousLinearMap.id ℂ ℂ).smulRight (cliffordC m 1))

variable (m) in
/-- **The Clifford–Fourier transform of a scalar tempered distribution**, through (6) with the
operator exponential as its power series:
`𝓕_{𝓗^±}[T] = ∑ₙ (1/n!) (∓iπ/2)ⁿ (Γ − m/2)ⁿ 𝓕[T]`, `σ = ±1`. -/
def cliffordFourierHDist (σ : ℝ) (T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) :=
  ∑' n : ℕ, ((-(Complex.I * (σ * (π / 2) : ℝ))) ^ n / n.factorial : ℂ) •
    (((distGamma m - ((m : ℂ) / 2) •
        ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) ^ n :
      𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) →L[ℂ]
        𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m))
      (distScalar m (unitaryFourierDist _ ℂ T)))

/-- `xᵢ∂ⱼ` annihilates a constant times `1`: `∫ ∂ⱼ(xᵢ φ) = 0`. -/
theorem distCoordOp_distDerivOp_distScalar_volume (c : ℂ) (i j : Fin m) :
    distCoordOp m i (distDerivOp m j (distScalar m (c • (volume :
      Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution))) = 0 := by
  ext1 φ
  have hu : (fun y : EuclideanSpace ℝ (Fin m) => ((⟪y, unitVec i⟫ : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  change distScalar m (c • (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution)
    (-∂_{unitVec j} (SchwartzMap.smulLeftCLM ℂ _ φ)) = 0
  change (c • ∫ x, (-∂_{unitVec j} (SchwartzMap.smulLeftCLM ℂ
    (fun x : EuclideanSpace ℝ (Fin m) => ((⟪x, unitVec i⟫ : ℝ) : ℂ)) φ)) x) • cliffordC m 1 = 0
  simp only [neg_apply, integral_neg, integral_lineDerivOp_eq_zero, neg_zero, smul_zero, zero_smul]

/-- `xᵢ∂ⱼ − xⱼ∂ᵢ` annihilates a constant times `δ`: `∂ⱼ(xᵢ φ)(0) = δᵢⱼ φ(0)`. -/
theorem distAngular_distScalar_delta (c : ℂ) (i j : Fin m) :
    ((distCoordOp m i).comp (distDerivOp m j) - (distCoordOp m j).comp (distDerivOp m i))
      (distScalar m (c • TemperedDistribution.delta 0)) = 0 := by
  ext1 φ
  have hL : ∀ a b : Fin m, (distCoordOp m a (distDerivOp m b (distScalar m
      (c • TemperedDistribution.delta 0)))) φ =
        (c * -((⟪unitVec a, unitVec b⟫ : ℝ) * φ 0)) • cliffordC m 1 := by
    intro a b
    change (c • -(∂_{unitVec b} (SchwartzMap.smulLeftCLM ℂ
      (fun x : EuclideanSpace ℝ (Fin m) => ((⟪x, unitVec a⟫ : ℝ) : ℂ)) φ)) 0) • cliffordC m 1 = _
    rw [lineDerivOp_smulLeftCLM_inner, add_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), inner_zero_left]
    simp
  change (distCoordOp m i (distDerivOp m j _)) φ - (distCoordOp m j (distDerivOp m i _)) φ = 0
  rw [hL, hL, real_inner_comm, sub_self]

theorem distGamma_distScalar_of_angular {T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    (h : ∀ i j, ((distCoordOp m i).comp (distDerivOp m j) - (distCoordOp m j).comp (distDerivOp m i))
      (distScalar m T) = 0) :
    distGamma m (distScalar m T) = 0 := by
  simp only [distGamma, neg_apply, sum_apply, ContinuousLinearMap.comp_apply, h, map_zero,
    Finset.sum_const_zero, neg_zero]

/-- **`Γ 1 = 0`**. -/
theorem distGamma_distScalar_volume (c : ℂ) :
    distGamma m (distScalar m (c • (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution))
      = 0 :=
  distGamma_distScalar_of_angular fun i j => by
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      distCoordOp_distDerivOp_distScalar_volume, distCoordOp_distDerivOp_distScalar_volume, sub_self]

/-- **`Γ δ = 0`**. -/
theorem distGamma_distScalar_delta (c : ℂ) :
    distGamma m (distScalar m (c • TemperedDistribution.delta 0)) = 0 :=
  distGamma_distScalar_of_angular fun i j => distAngular_distScalar_delta c i j

/-- The operator exponential series of `Γ − m/2` on a distribution annihilated by `Γ`:
`∑ₙ (1/n!) θⁿ (Γ − m/2)ⁿ T = e^{−θ m/2} T`. -/
theorem hasSum_distGamma_series {T : 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)}
    (hT : distGamma m T = 0) (θ : ℂ) :
    HasSum (fun n : ℕ => (θ ^ n / n.factorial : ℂ) •
      (((distGamma m - ((m : ℂ) / 2) •
        ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) ^ n :
        𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) →L[ℂ]
          𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) T))
      (Complex.exp (θ * (-((m : ℂ) / 2))) • T) := by
  have hpow : ∀ n : ℕ, (((distGamma m - ((m : ℂ) / 2) •
      ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) ^ n :
        𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) →L[ℂ]
          𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) T) = (-((m : ℂ) / 2)) ^ n • T := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, show ∀ (F G : 𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m) →L[ℂ]
          𝓢'(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) x, (F * G) x = F (G x) from
          fun _ _ _ => rfl,
        sub_apply, smul_apply, ContinuousLinearMap.id_apply, hT, zero_sub, map_neg, map_smul, ih]
      module
  simp_rw [hpow, smul_smul]
  have he := NormedSpace.expSeries_div_hasSum_exp (θ * (-((m : ℂ) / 2)))
  rw [← Complex.exp_eq_exp_ℂ] at he
  unfold HasSum
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  have hφ := he.smul_const (T φ)
  have hev : ∀ (u : Finset ℕ), (∑ n ∈ u, ((θ ^ n / n.factorial) * (-((m : ℂ) / 2)) ^ n) • T) φ =
      ∑ n ∈ u, ((θ ^ n / n.factorial) * (-((m : ℂ) / 2)) ^ n) • T φ := fun u =>
    map_sum (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) (CliffordCoordVec m) φ) _ u
  simp only [hev]
  have hc : (fun n : ℕ => ((θ * -((m : ℂ) / 2)) ^ n / n.factorial) • T φ) =
      fun n => ((θ ^ n / n.factorial) * (-((m : ℂ) / 2)) ^ n) • T φ := by
    funext n; rw [mul_pow, div_mul_eq_mul_div]
  rw [hc] at hφ
  exact hφ

/-- **Proposition 4, `δ`**: `𝓕_{𝓗^±}[δ] = exp(±iπm/4) (2π)^{−m/2}`. -/
theorem cliffordFourierHDist_delta (σ : ℝ) :
    cliffordFourierHDist m σ (TemperedDistribution.delta 0) =
      Complex.exp (Complex.I * (σ * (π / 4 * m) : ℝ)) • distScalar m
        ((((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) • (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution) := by
  rw [cliffordFourierHDist, unitaryFourierDist_delta, finrank_euclideanSpace_fin]
  refine ((hasSum_distGamma_series (distGamma_distScalar_volume _) _).tsum_eq).trans ?_
  congr 2
  push_cast; ring

/-- **Proposition 4, `1`**: `𝓕_{𝓗^±}[1] = exp(±iπm/4) (2π)^{m/2} δ`. -/
theorem cliffordFourierHDist_one (σ : ℝ) :
    cliffordFourierHDist m σ (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution =
      Complex.exp (Complex.I * (σ * (π / 4 * m) : ℝ)) • distScalar m
        ((((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) • TemperedDistribution.delta 0) := by
  rw [cliffordFourierHDist, unitaryFourierDist_one, finrank_euclideanSpace_fin]
  refine ((hasSum_distGamma_series (distGamma_distScalar_delta _) _).tsum_eq).trans ?_
  congr 2
  push_cast; ring

end Distribution

/-! ## The operator exponentials as power series on finite sums of eigenfunctions -/

/-- **The operator exponential `exp(−i t A) = ∑ₙ (1/n!) (−i t)ⁿ Aⁿ`** of an operator `A` on
`𝓢(ℝᵐ; ℂ_m)`, as a power series; it converges on the finite sums of eigenfunctions of `A`
(`hasSum_opExpSeries`), in particular on the span of the Clifford–Hermite functions. -/
def opExpSeries (A : Module.End ℂ (CliffordSchwartz m)) (t : ℝ) (f : CliffordSchwartz m) :
    CliffordSchwartz m :=
  ∑' n : ℕ, ((-(Complex.I * t)) ^ n / n.factorial : ℂ) • (A ^ n) f

variable (m) in
/-- The finite sums of eigenfunctions of `A`. -/
def eigenSpan (A : Module.End ℂ (CliffordSchwartz m)) : Submodule ℂ (CliffordSchwartz m) :=
  Submodule.span ℂ {f | ∃ c : ℂ, A f = c • f}

theorem hasSum_opExpSeries_of_eigen {A : Module.End ℂ (CliffordSchwartz m)} (t : ℝ)
    {f : CliffordSchwartz m} {c : ℂ} (h : A f = c • f) :
    HasSum (fun n : ℕ => ((-(Complex.I * t)) ^ n / n.factorial : ℂ) • (A ^ n) f)
      (Complex.exp (-(Complex.I * t) * c) • f) := by
  have hpow : ∀ n : ℕ, (A ^ n) f = c ^ n • f := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ, mul_comm]
  simp_rw [hpow, smul_smul]
  have he := NormedSpace.expSeries_div_hasSum_exp (-(Complex.I * t) * c)
  rw [← Complex.exp_eq_exp_ℂ] at he
  convert he.smul_const f using 2 with n
  rw [mul_pow, div_mul_eq_mul_div]

theorem summable_opExpSeries {A : Module.End ℂ (CliffordSchwartz m)} (t : ℝ) {f : CliffordSchwartz m}
    (hf : f ∈ eigenSpan m A) :
    Summable fun n : ℕ => ((-(Complex.I * t)) ^ n / n.factorial : ℂ) • (A ^ n) f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc⟩ := hx
    exact (hasSum_opExpSeries_of_eigen t hc).summable
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add, smul_add] using hx.add hy
  | smul a x _ hx => simpa only [map_smul, smul_comm _ a] using hx.const_smul a

theorem hasSum_opExpSeries {A : Module.End ℂ (CliffordSchwartz m)} (t : ℝ) {f : CliffordSchwartz m}
    (hf : f ∈ eigenSpan m A) :
    HasSum (fun n : ℕ => ((-(Complex.I * t)) ^ n / n.factorial : ℂ) • (A ^ n) f)
      (opExpSeries A t f) :=
  (summable_opExpSeries t hf).hasSum

theorem opExpSeries_of_eigen {A : Module.End ℂ (CliffordSchwartz m)} (t : ℝ)
    {f : CliffordSchwartz m} {c : ℂ} (h : A f = c • f) :
    opExpSeries A t f = Complex.exp (-(Complex.I * t) * c) • f :=
  (hasSum_opExpSeries_of_eigen t h).tsum_eq

theorem opExpSeries_add {A : Module.End ℂ (CliffordSchwartz m)} (t : ℝ) {f g : CliffordSchwartz m}
    (hf : f ∈ eigenSpan m A) (hg : g ∈ eigenSpan m A) :
    opExpSeries A t (f + g) = opExpSeries A t f + opExpSeries A t g := by
  refine HasSum.tsum_eq ?_
  simpa only [map_add, smul_add] using (hasSum_opExpSeries t hf).add (hasSum_opExpSeries t hg)

theorem opExpSeries_smul {A : Module.End ℂ (CliffordSchwartz m)} (t : ℝ) (a : ℂ)
    {f : CliffordSchwartz m} (hf : f ∈ eigenSpan m A) :
    opExpSeries A t (a • f) = a • opExpSeries A t f := by
  refine HasSum.tsum_eq ?_
  simpa only [map_smul, smul_comm _ a] using (hasSum_opExpSeries t hf).const_smul a

variable (m) in
/-- **The span `𝒟` of the Clifford–Hermite functions** in `𝓢(ℝᵐ; ℂ_m)`: the finite sums
`∑ φ_{s,k,j} a_{s,k,j}`. -/
def cliffordHermiteSpan : Submodule ℂ (CliffordSchwartz m) :=
  Submodule.span ℂ {f | ∃ s k, ∃ P ∈ homogeneousMonogenicSubmodule m k,
    f = cliffordHermiteFunction m s P}

theorem cliffordHermiteFunction_mem_span {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordHermiteFunction m s P ∈ cliffordHermiteSpan m :=
  Submodule.subset_span ⟨s, k, P, hP, rfl⟩

/-- `𝒟` consists of finite sums of eigenfunctions of `A` as soon as every `φ_{s,P}` is one. -/
theorem cliffordHermiteSpan_le_eigenSpan {A : Module.End ℂ (CliffordSchwartz m)}
    (h : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      ∃ c : ℂ, A (cliffordHermiteFunction m s P) = c • cliffordHermiteFunction m s P) :
    cliffordHermiteSpan m ≤ eigenSpan m A :=
  Submodule.span_le.2 fun _ ⟨s, k, P, hP, hf⟩ => hf ▸ Submodule.subset_span (h s k P hP)

/-- A linear map sending every `φ_{s,P}` into `𝒟` leaves `𝒟` invariant. -/
theorem map_mem_cliffordHermiteSpan {L : Module.End ℂ (CliffordSchwartz m)}
    (h : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      L (cliffordHermiteFunction m s P) ∈ cliffordHermiteSpan m)
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) : L f ∈ cliffordHermiteSpan m :=
  (Submodule.span_le (p := (cliffordHermiteSpan m).comap L)).2
    (by rintro _ ⟨s, k, P, hP, rfl⟩; exact h s k P hP) hf

/-! ## `𝓕_{𝓗^±}` on `𝒟` as power series -/

variable (m) in
/-- **`𝓕_{𝓗^+} = exp(−iπ/2 𝓗^+) = ∑ₙ (1/n!) (−iπ/2)ⁿ (𝓗^+)ⁿ`**, the power series, on `𝒟`. -/
def cliffordFourierPlusSeries : CliffordSchwartz m → CliffordSchwartz m :=
  opExpSeries (schwartzDiracWeyl m).hPlus (π / 2)

variable (m) in
/-- **`𝓕_{𝓗^−} = exp(−iπ/2 𝓗^−) = ∑ₙ (1/n!) (−iπ/2)ⁿ (𝓗^−)ⁿ`**, the power series, on `𝒟`. -/
def cliffordFourierMinusSeries : CliffordSchwartz m → CliffordSchwartz m :=
  opExpSeries (schwartzDiracWeyl m).hMinus (π / 2)

/-- `e^±_s = exp(−iπ/2 C^±_{s,m,k})`. -/
abbrev cfExp (c : ℝ) : ℂ := Complex.exp (-(Complex.I * ((π / 2 : ℝ) : ℂ)) * (c : ℂ))

theorem cliffordHermiteSpan_le_eigenSpan_hPlus :
    cliffordHermiteSpan m ≤ eigenSpan m (schwartzDiracWeyl m).hPlus :=
  cliffordHermiteSpan_le_eigenSpan fun _ _ _ hP => ⟨_, hPlus_cliffordHermiteFunction_of_mem hP⟩

theorem cliffordHermiteSpan_le_eigenSpan_hMinus :
    cliffordHermiteSpan m ≤ eigenSpan m (schwartzDiracWeyl m).hMinus :=
  cliffordHermiteSpan_le_eigenSpan fun _ _ _ hP => ⟨_, hMinus_cliffordHermiteFunction_of_mem hP⟩

/-- **Corollary 1 for the power series**: `𝓕_{𝓗^+}[φ_{s,P}] = exp(−iπ/2 C^+) φ_{s,P}`. -/
theorem cliffordFourierPlusSeries_cliffordHermiteFunction {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFourierPlusSeries m (cliffordHermiteFunction m s P) =
      cfExp (hPlusEigen m (s, k)) • cliffordHermiteFunction m s P :=
  opExpSeries_of_eigen _ (hPlus_cliffordHermiteFunction_of_mem hP)

/-- **Corollary 1 for the power series**: `𝓕_{𝓗^−}[φ_{s,P}] = exp(−iπ/2 C^−) φ_{s,P}`. -/
theorem cliffordFourierMinusSeries_cliffordHermiteFunction {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFourierMinusSeries m (cliffordHermiteFunction m s P) =
      cfExp (hMinusEigen m (s, k)) • cliffordHermiteFunction m s P :=
  opExpSeries_of_eigen _ (hMinus_cliffordHermiteFunction_of_mem hP)

/-- The power series and the spectral definition agree: `𝓕_{𝓗^+}` on `𝒟`. -/
theorem toLp_cliffordFourierPlusSeries {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    (cliffordFourierPlusSeries m f).toLp 2 = cliffordFourierPlus hm (f.toLp 2) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    rw [cliffordFourierPlusSeries_cliffordHermiteFunction hP, toLp_two_smul,
      ← cliffordHermiteFunctionL2_apply, cliffordFourierPlus_cliffordHermiteFunctionL2 hm hP]
    congr 1
    rw [cfExp]; congr 1; push_cast; ring
  | zero =>
    simp only [cliffordFourierPlusSeries, opExpSeries, map_zero, smul_zero, tsum_zero]
    have h0 := toLp_two_smul (0 : ℂ) (0 : CliffordSchwartz m)
    rw [zero_smul, zero_smul] at h0
    rw [h0, map_zero]
  | add x y hx hy ihx ihy =>
    rw [cliffordFourierPlusSeries, opExpSeries_add _ (cliffordHermiteSpan_le_eigenSpan_hPlus hx)
      (cliffordHermiteSpan_le_eigenSpan_hPlus hy), toLp_two_add, toLp_two_add, map_add, ← ihx, ← ihy]
    rfl
  | smul a x hx ihx =>
    rw [cliffordFourierPlusSeries, opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_hPlus hx),
      toLp_two_smul, toLp_two_smul, map_smul, ← ihx]
    rfl

/-- The power series and the spectral definition agree: `𝓕_{𝓗^−}` on `𝒟`. -/
theorem toLp_cliffordFourierMinusSeries {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    (cliffordFourierMinusSeries m f).toLp 2 = cliffordFourierMinus hm (f.toLp 2) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    rw [cliffordFourierMinusSeries_cliffordHermiteFunction hP, toLp_two_smul,
      ← cliffordHermiteFunctionL2_apply, cliffordFourierMinus_cliffordHermiteFunctionL2 hm hP]
    congr 1
    rw [cfExp]; congr 1; push_cast; ring
  | zero =>
    simp only [cliffordFourierMinusSeries, opExpSeries, map_zero, smul_zero, tsum_zero]
    have h0 := toLp_two_smul (0 : ℂ) (0 : CliffordSchwartz m)
    rw [zero_smul, zero_smul] at h0
    rw [h0, map_zero]
  | add x y hx hy ihx ihy =>
    rw [cliffordFourierMinusSeries, opExpSeries_add _ (cliffordHermiteSpan_le_eigenSpan_hMinus hx)
      (cliffordHermiteSpan_le_eigenSpan_hMinus hy), toLp_two_add, toLp_two_add, map_add, ← ihx, ← ihy]
    rfl
  | smul a x hx ihx =>
    rw [cliffordFourierMinusSeries, opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_hMinus hx),
      toLp_two_smul, toLp_two_smul, map_smul, ← ihx]
    rfl

/-! ## Proposition 3 (iii)–(v) on `𝒟` -/

theorem hMinusEigen_succ (s k : ℕ) : hMinusEigen m (s + 1, k) = hPlusEigen m (s, k) + 2 := by
  rw [hMinusEigen, hPlusEigen, show s + 1 + 1 = s + 2 from rfl, positionPowerDiracConstant_add_two]
  ring

theorem cfExp_add_two (c : ℝ) : cfExp (c + 2) = -cfExp c := by
  rw [cfExp, cfExp, show -(Complex.I * ((π / 2 : ℝ) : ℂ)) * ((c + 2 : ℝ) : ℂ) =
    -(Complex.I * ((π / 2 : ℝ) : ℂ)) * (c : ℂ) + -(π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- `𝒟` is invariant under the creation operator `∂ − x`. -/
theorem dirac_sub_pos_mem_cliffordHermiteSpan {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) f ∈ cliffordHermiteSpan m :=
  map_mem_cliffordHermiteSpan (fun s _ P hP => by
    rw [dirac_sub_pos_cliffordHermiteFunction]
    exact neg_mem (Submodule.smul_mem _ _ (cliffordHermiteFunction_mem_span hP))) hf

/-- `𝒟` is invariant under the annihilation operator `∂ + x`. -/
theorem dirac_add_pos_mem_cliffordHermiteSpan {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) f ∈ cliffordHermiteSpan m :=
  map_mem_cliffordHermiteSpan (fun _ _ P hP => by
    have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
    rw [dirac_add_pos_cliffordHermiteFunction hP'.1 hP'.2]
    exact neg_mem (Submodule.smul_mem _ _ (cliffordHermiteFunction_mem_span hP))) hf

theorem pos_eq_half_smul (f : CliffordSchwartz m) :
    (schwartzDiracWeyl m).pos f = (2 : ℂ)⁻¹ •
      (((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) f -
        ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) f) := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  module

theorem dirac_eq_half_smul (f : CliffordSchwartz m) :
    (schwartzDiracWeyl m).dirac f = (2 : ℂ)⁻¹ •
      (((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) f +
        ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) f) := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  module

/-- `𝒟` is invariant under `x`. -/
theorem pos_mem_cliffordHermiteSpan {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    (schwartzDiracWeyl m).pos f ∈ cliffordHermiteSpan m := by
  rw [pos_eq_half_smul]
  exact Submodule.smul_mem _ _ (sub_mem (dirac_add_pos_mem_cliffordHermiteSpan hf)
    (dirac_sub_pos_mem_cliffordHermiteSpan hf))

/-- `𝒟` is invariant under `∂`. -/
theorem dirac_mem_cliffordHermiteSpan {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    (schwartzDiracWeyl m).dirac f ∈ cliffordHermiteSpan m := by
  rw [dirac_eq_half_smul]
  exact Submodule.smul_mem _ _ (add_mem (dirac_add_pos_mem_cliffordHermiteSpan hf)
    (dirac_sub_pos_mem_cliffordHermiteSpan hf))

theorem opExpSeries_sub {A : Module.End ℂ (CliffordSchwartz m)} (t : ℝ) {f g : CliffordSchwartz m}
    (hf : f ∈ eigenSpan m A) (hg : g ∈ eigenSpan m A) :
    opExpSeries A t (f - g) = opExpSeries A t f - opExpSeries A t g := by
  refine HasSum.tsum_eq ?_
  simpa only [map_sub, smul_sub] using (hasSum_opExpSeries t hf).sub (hasSum_opExpSeries t hg)

/-- An identity `exp(−itA) L = R exp(−itB)` holds on `𝒟` once it holds on every `φ_{s,P}`. -/
theorem opExpSeries_map_eq {A B : Module.End ℂ (CliffordSchwartz m)} {t : ℝ}
    {L R : Module.End ℂ (CliffordSchwartz m)}
    (hA : cliffordHermiteSpan m ≤ eigenSpan m A) (hB : cliffordHermiteSpan m ≤ eigenSpan m B)
    (hL : ∀ f ∈ cliffordHermiteSpan m, L f ∈ cliffordHermiteSpan m)
    (h : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      opExpSeries A t (L (cliffordHermiteFunction m s P)) =
        R (opExpSeries B t (cliffordHermiteFunction m s P)))
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    opExpSeries A t (L f) = R (opExpSeries B t f) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    exact h s k P hP
  | zero => simp [opExpSeries]
  | add x y hx hy ihx ihy =>
    rw [map_add, opExpSeries_add _ (hA (hL x hx)) (hA (hL y hy)), opExpSeries_add _ (hB hx) (hB hy),
      map_add, ihx, ihy]
  | smul a x hx ihx =>
    rw [map_smul, opExpSeries_smul _ _ (hA (hL x hx)), opExpSeries_smul _ _ (hB hx), map_smul, ihx]

theorem cliffordFourierPlusSeries_smul (a : ℂ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (a • f) = a • cliffordFourierPlusSeries m f :=
  opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_hPlus hf)

theorem cliffordFourierMinusSeries_smul (a : ℂ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierMinusSeries m (a • f) = a • cliffordFourierMinusSeries m f :=
  opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_hMinus hf)

/-- `𝓕_{𝓗^+}[(∂ + x) f] = −(∂ + x) 𝓕_{𝓗^−}[f]` on `𝒟`. -/
theorem cliffordFourierPlusSeries_dirac_add_pos {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) f) =
      -(((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos)
        (cliffordFourierMinusSeries m f)) := by
  refine opExpSeries_map_eq (R := -((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos))
    cliffordHermiteSpan_le_eigenSpan_hPlus cliffordHermiteSpan_le_eigenSpan_hMinus
    (fun _ => dirac_add_pos_mem_cliffordHermiteSpan) ?_ hf
  intro s k P hP
  have h1 := ((mem_homogeneousMonogenicSubmodule _).mp hP).1
  have h2 := ((mem_homogeneousMonogenicSubmodule _).mp hP).2
  rw [show opExpSeries (schwartzDiracWeyl m).hMinus (π / 2) = cliffordFourierMinusSeries m from rfl,
    show opExpSeries (schwartzDiracWeyl m).hPlus (π / 2) = cliffordFourierPlusSeries m from rfl]
  rw [LinearMap.neg_apply]
  rw [cliffordFourierMinusSeries_cliffordHermiteFunction hP, map_smul]
  rcases s with _ | t
  · rw [dirac_add_pos_cliffordHermiteFunction_zero h2, smul_zero, neg_zero]
    simp [cliffordFourierPlusSeries, opExpSeries]
  · rw [dirac_add_pos_cliffordHermiteFunction_succ h1 h2, ← neg_smul,
      cliffordFourierPlusSeries_smul _ (cliffordHermiteFunction_mem_span hP),
      cliffordFourierPlusSeries_cliffordHermiteFunction hP, hMinusEigen_succ, cfExp_add_two]
    module

/-- `𝓕_{𝓗^+}[(∂ − x) f] = (∂ − x) 𝓕_{𝓗^−}[f]` on `𝒟`. -/
theorem cliffordFourierPlusSeries_dirac_sub_pos {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) f) =
      ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos)
        (cliffordFourierMinusSeries m f) := by
  refine opExpSeries_map_eq cliffordHermiteSpan_le_eigenSpan_hPlus
    cliffordHermiteSpan_le_eigenSpan_hMinus (fun _ => dirac_sub_pos_mem_cliffordHermiteSpan) ?_ hf
  intro s k P hP
  rw [show opExpSeries (schwartzDiracWeyl m).hMinus (π / 2) = cliffordFourierMinusSeries m from rfl,
    show opExpSeries (schwartzDiracWeyl m).hPlus (π / 2) = cliffordFourierPlusSeries m from rfl]
  rw [cliffordFourierMinusSeries_cliffordHermiteFunction hP, map_smul,
    dirac_sub_pos_cliffordHermiteFunction, ← neg_smul,
    cliffordFourierPlusSeries_smul _ (cliffordHermiteFunction_mem_span hP),
    cliffordFourierPlusSeries_cliffordHermiteFunction hP,
    show hPlusEigen m (s + 1, k) = hMinusEigen m (s, k) from rfl]
  module

/-- `𝓕_{𝓗^−}[(∂ + x) f] = (∂ + x) 𝓕_{𝓗^+}[f]` on `𝒟`. -/
theorem cliffordFourierMinusSeries_dirac_add_pos {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierMinusSeries m (((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) f) =
      ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos)
        (cliffordFourierPlusSeries m f) := by
  refine opExpSeries_map_eq cliffordHermiteSpan_le_eigenSpan_hMinus
    cliffordHermiteSpan_le_eigenSpan_hPlus (fun _ => dirac_add_pos_mem_cliffordHermiteSpan) ?_ hf
  intro s k P hP
  have h1 := ((mem_homogeneousMonogenicSubmodule _).mp hP).1
  have h2 := ((mem_homogeneousMonogenicSubmodule _).mp hP).2
  rw [show opExpSeries (schwartzDiracWeyl m).hMinus (π / 2) = cliffordFourierMinusSeries m from rfl,
    show opExpSeries (schwartzDiracWeyl m).hPlus (π / 2) = cliffordFourierPlusSeries m from rfl]
  rw [cliffordFourierPlusSeries_cliffordHermiteFunction hP, map_smul]
  rcases s with _ | t
  · rw [dirac_add_pos_cliffordHermiteFunction_zero h2, smul_zero]
    simp [cliffordFourierMinusSeries, opExpSeries]
  · rw [dirac_add_pos_cliffordHermiteFunction_succ h1 h2, ← neg_smul,
      cliffordFourierMinusSeries_smul _ (cliffordHermiteFunction_mem_span hP),
      cliffordFourierMinusSeries_cliffordHermiteFunction hP,
      show hPlusEigen m (t + 1, k) = hMinusEigen m (t, k) from rfl]
    module

/-- `𝓕_{𝓗^−}[(∂ − x) f] = −(∂ − x) 𝓕_{𝓗^+}[f]` on `𝒟`. -/
theorem cliffordFourierMinusSeries_dirac_sub_pos {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierMinusSeries m (((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) f) =
      -(((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos)
        (cliffordFourierPlusSeries m f)) := by
  refine opExpSeries_map_eq (R := -((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos))
    cliffordHermiteSpan_le_eigenSpan_hMinus cliffordHermiteSpan_le_eigenSpan_hPlus
    (fun _ => dirac_sub_pos_mem_cliffordHermiteSpan) ?_ hf
  intro s k P hP
  rw [show opExpSeries (schwartzDiracWeyl m).hMinus (π / 2) = cliffordFourierMinusSeries m from rfl,
    show opExpSeries (schwartzDiracWeyl m).hPlus (π / 2) = cliffordFourierPlusSeries m from rfl]
  rw [LinearMap.neg_apply]
  rw [cliffordFourierPlusSeries_cliffordHermiteFunction hP, map_smul,
    dirac_sub_pos_cliffordHermiteFunction, ← neg_smul,
    cliffordFourierMinusSeries_smul _ (cliffordHermiteFunction_mem_span hP),
    cliffordFourierMinusSeries_cliffordHermiteFunction hP, hMinusEigen_succ, cfExp_add_two]
  module

theorem cliffordFourierPlusSeries_sub {f g : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m)
    (hg : g ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (f - g) = cliffordFourierPlusSeries m f - cliffordFourierPlusSeries m g :=
  opExpSeries_sub _ (cliffordHermiteSpan_le_eigenSpan_hPlus hf) (cliffordHermiteSpan_le_eigenSpan_hPlus hg)

theorem cliffordFourierPlusSeries_add {f g : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m)
    (hg : g ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (f + g) = cliffordFourierPlusSeries m f + cliffordFourierPlusSeries m g :=
  opExpSeries_add _ (cliffordHermiteSpan_le_eigenSpan_hPlus hf) (cliffordHermiteSpan_le_eigenSpan_hPlus hg)

theorem cliffordFourierMinusSeries_sub {f g : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m)
    (hg : g ∈ cliffordHermiteSpan m) :
    cliffordFourierMinusSeries m (f - g) =
      cliffordFourierMinusSeries m f - cliffordFourierMinusSeries m g :=
  opExpSeries_sub _ (cliffordHermiteSpan_le_eigenSpan_hMinus hf)
    (cliffordHermiteSpan_le_eigenSpan_hMinus hg)

theorem cliffordFourierMinusSeries_add {f g : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m)
    (hg : g ∈ cliffordHermiteSpan m) :
    cliffordFourierMinusSeries m (f + g) =
      cliffordFourierMinusSeries m f + cliffordFourierMinusSeries m g :=
  opExpSeries_add _ (cliffordHermiteSpan_le_eigenSpan_hMinus hf)
    (cliffordHermiteSpan_le_eigenSpan_hMinus hg)

/-- **Proposition 3 (iii), the multiplication rule** on `𝒟`:
`𝓕_{𝓗^±}[x f] = ∓ ∂ 𝓕_{𝓗^∓}[f]`. -/
theorem cliffordFourierSeries_pos {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m ((schwartzDiracWeyl m).pos f) =
        -((schwartzDiracWeyl m).dirac (cliffordFourierMinusSeries m f)) ∧
      cliffordFourierMinusSeries m ((schwartzDiracWeyl m).pos f) =
        (schwartzDiracWeyl m).dirac (cliffordFourierPlusSeries m f) := by
  have ha := dirac_add_pos_mem_cliffordHermiteSpan hf
  have hb := dirac_sub_pos_mem_cliffordHermiteSpan hf
  constructor
  · rw [pos_eq_half_smul, cliffordFourierPlusSeries_smul _ (sub_mem ha hb),
      cliffordFourierPlusSeries_sub ha hb, cliffordFourierPlusSeries_dirac_add_pos hf,
      cliffordFourierPlusSeries_dirac_sub_pos hf]
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    module
  · rw [pos_eq_half_smul, cliffordFourierMinusSeries_smul _ (sub_mem ha hb),
      cliffordFourierMinusSeries_sub ha hb, cliffordFourierMinusSeries_dirac_add_pos hf,
      cliffordFourierMinusSeries_dirac_sub_pos hf]
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    module

/-- **Proposition 3 (iv), the differentiation rule** on `𝒟`:
`𝓕_{𝓗^±}[∂ f] = ∓ x 𝓕_{𝓗^∓}[f]`. -/
theorem cliffordFourierSeries_dirac {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m ((schwartzDiracWeyl m).dirac f) =
        -((schwartzDiracWeyl m).pos (cliffordFourierMinusSeries m f)) ∧
      cliffordFourierMinusSeries m ((schwartzDiracWeyl m).dirac f) =
        (schwartzDiracWeyl m).pos (cliffordFourierPlusSeries m f) := by
  have ha := dirac_add_pos_mem_cliffordHermiteSpan hf
  have hb := dirac_sub_pos_mem_cliffordHermiteSpan hf
  constructor
  · rw [dirac_eq_half_smul, cliffordFourierPlusSeries_smul _ (add_mem ha hb),
      cliffordFourierPlusSeries_add ha hb, cliffordFourierPlusSeries_dirac_add_pos hf,
      cliffordFourierPlusSeries_dirac_sub_pos hf]
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    module
  · rw [dirac_eq_half_smul, cliffordFourierMinusSeries_smul _ (add_mem ha hb),
      cliffordFourierMinusSeries_add ha hb, cliffordFourierMinusSeries_dirac_add_pos hf,
      cliffordFourierMinusSeries_dirac_sub_pos hf]
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    module

/-- Iterating a pair of rules `Φ[L₁ g] = a R₁ Ψ[g]`, `Ψ[L₂ g] = b R₂ Φ[g]` on `𝒟`:
`Φ[(L₁L₂)ⁿ f] = (ab)ⁿ (R₁R₂)ⁿ Φ[f]`. -/
theorem map_pow_mul_of_cliffordHermiteSpan {Φ Ψ : CliffordSchwartz m → CliffordSchwartz m}
    {L₁ L₂ R₁ R₂ : Module.End ℂ (CliffordSchwartz m)} {a b : ℂ}
    (hL₁ : ∀ g ∈ cliffordHermiteSpan m, L₁ g ∈ cliffordHermiteSpan m)
    (hL₂ : ∀ g ∈ cliffordHermiteSpan m, L₂ g ∈ cliffordHermiteSpan m)
    (hΦ : ∀ g ∈ cliffordHermiteSpan m, Φ (L₁ g) = a • R₁ (Ψ g))
    (hΨ : ∀ g ∈ cliffordHermiteSpan m, Ψ (L₂ g) = b • R₂ (Φ g)) (n : ℕ)
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    Φ (((L₁ * L₂) ^ n) f) = (a * b) ^ n • ((R₁ * R₂) ^ n) (Φ f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (f := (L₁ * L₂) f) (hL₁ _ (hL₂ _ hf)), mul_apply_eq_comp,
      hΦ _ (hL₂ _ hf),
      hΨ _ hf, pow_succ (R₁ * R₂), mul_apply_eq_comp, mul_apply_eq_comp,
      map_smul, map_smul, map_smul, pow_succ]
    module

/-- **Proposition 3 (iii)** for even powers on `𝒟`:
`𝓕_{𝓗^±}[x^{2n} f] = (−1)ⁿ ∂^{2n} 𝓕_{𝓗^±}[f]`. -/
theorem cliffordFourierSeries_pos_pow_two_mul (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).pos ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).dirac ^ (2 * n)) (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).pos ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).dirac ^ (2 * n)) (cliffordFourierMinusSeries m f)) := by
  simp only [pow_mul, sq]
  constructor
  · simpa using map_pow_mul_of_cliffordHermiteSpan (a := -1) (b := 1) (Φ := cliffordFourierPlusSeries m) (Ψ := cliffordFourierMinusSeries m)
      (L₁ := (schwartzDiracWeyl m).pos) (L₂ := (schwartzDiracWeyl m).pos) (R₁ := (schwartzDiracWeyl m).dirac) (R₂ := (schwartzDiracWeyl m).dirac)
      (fun _ => pos_mem_cliffordHermiteSpan) (fun _ => pos_mem_cliffordHermiteSpan)
      (fun _ hg => by rw [(cliffordFourierSeries_pos hg).1, neg_one_smul])
      (fun _ hg => by rw [(cliffordFourierSeries_pos hg).2, one_smul]) n hf
  · simpa using map_pow_mul_of_cliffordHermiteSpan (a := 1) (b := -1) (Φ := cliffordFourierMinusSeries m) (Ψ := cliffordFourierPlusSeries m)
      (L₁ := (schwartzDiracWeyl m).pos) (L₂ := (schwartzDiracWeyl m).pos) (R₁ := (schwartzDiracWeyl m).dirac) (R₂ := (schwartzDiracWeyl m).dirac)
      (fun _ => pos_mem_cliffordHermiteSpan) (fun _ => pos_mem_cliffordHermiteSpan)
      (fun _ hg => by rw [(cliffordFourierSeries_pos hg).2, one_smul])
      (fun _ hg => by rw [(cliffordFourierSeries_pos hg).1, neg_one_smul]) n hf

/-- **Proposition 3 (iii)** for odd powers on `𝒟`:
`𝓕_{𝓗^±}[x^{2n+1} f] = (∓1)(−1)ⁿ ∂^{2n+1} 𝓕_{𝓗^∓}[f]`. -/
theorem cliffordFourierSeries_pos_pow_two_mul_add_one (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) f) =
        (-(-1 : ℂ) ^ n) •
          (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) (cliffordFourierMinusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) f) =
        (-1 : ℂ) ^ n •
          (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) (cliffordFourierPlusSeries m f)) := by
  have hx := pos_mem_cliffordHermiteSpan hf
  simp only [pow_succ _ (2 * n), mul_apply_eq_comp]
  rw [(cliffordFourierSeries_pos_pow_two_mul n hx).1, (cliffordFourierSeries_pos_pow_two_mul n hx).2,
    (cliffordFourierSeries_pos hf).1, (cliffordFourierSeries_pos hf).2, map_neg]
  constructor <;> module

/-- **Proposition 3 (iv)** for even powers on `𝒟`:
`𝓕_{𝓗^±}[∂^{2n} f] = (−1)ⁿ x^{2n} 𝓕_{𝓗^±}[f]`. -/
theorem cliffordFourierSeries_dirac_pow_two_mul (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).dirac ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).pos ^ (2 * n)) (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).dirac ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).pos ^ (2 * n)) (cliffordFourierMinusSeries m f)) := by
  simp only [pow_mul, sq]
  constructor
  · simpa using map_pow_mul_of_cliffordHermiteSpan (a := -1) (b := 1) (Φ := cliffordFourierPlusSeries m) (Ψ := cliffordFourierMinusSeries m)
      (L₁ := (schwartzDiracWeyl m).dirac) (L₂ := (schwartzDiracWeyl m).dirac) (R₁ := (schwartzDiracWeyl m).pos) (R₂ := (schwartzDiracWeyl m).pos)
      (fun _ => dirac_mem_cliffordHermiteSpan) (fun _ => dirac_mem_cliffordHermiteSpan)
      (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).1, neg_one_smul])
      (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).2, one_smul]) n hf
  · simpa using map_pow_mul_of_cliffordHermiteSpan (a := 1) (b := -1) (Φ := cliffordFourierMinusSeries m) (Ψ := cliffordFourierPlusSeries m)
      (L₁ := (schwartzDiracWeyl m).dirac) (L₂ := (schwartzDiracWeyl m).dirac) (R₁ := (schwartzDiracWeyl m).pos) (R₂ := (schwartzDiracWeyl m).pos)
      (fun _ => dirac_mem_cliffordHermiteSpan) (fun _ => dirac_mem_cliffordHermiteSpan)
      (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).2, one_smul])
      (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).1, neg_one_smul]) n hf

/-- **Proposition 3 (iv)** for odd powers on `𝒟`:
`𝓕_{𝓗^±}[∂^{2n+1} f] = (∓1)(−1)ⁿ x^{2n+1} 𝓕_{𝓗^∓}[f]`. -/
theorem cliffordFourierSeries_dirac_pow_two_mul_add_one (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) f) =
        (-(-1 : ℂ) ^ n) •
          (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) (cliffordFourierMinusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) f) =
        (-1 : ℂ) ^ n •
          (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) (cliffordFourierPlusSeries m f)) := by
  have hx := dirac_mem_cliffordHermiteSpan hf
  simp only [pow_succ _ (2 * n), mul_apply_eq_comp]
  rw [(cliffordFourierSeries_dirac_pow_two_mul n hx).1,
    (cliffordFourierSeries_dirac_pow_two_mul n hx).2, (cliffordFourierSeries_dirac hf).1,
    (cliffordFourierSeries_dirac hf).2, map_neg]
  constructor <;> module

/-- **Proposition 3 (v), the mixed product rule** on `𝒟`:
`𝓕_{𝓗^±}[(x∂)ⁿ f] = (−1)ⁿ (∂x)ⁿ 𝓕_{𝓗^±}[f]`. -/
theorem cliffordFourierSeries_pos_mul_dirac_pow (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n) f) =
        (-1 : ℂ) ^ n • ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n)
          (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m
          ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n) f) =
        (-1 : ℂ) ^ n • ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n)
          (cliffordFourierMinusSeries m f)) := by
  constructor
  · simpa using map_pow_mul_of_cliffordHermiteSpan (a := -1) (b := 1) (Φ := cliffordFourierPlusSeries m) (Ψ := cliffordFourierMinusSeries m)
      (L₁ := (schwartzDiracWeyl m).pos) (L₂ := (schwartzDiracWeyl m).dirac) (R₁ := (schwartzDiracWeyl m).dirac) (R₂ := (schwartzDiracWeyl m).pos)
      (fun _ => pos_mem_cliffordHermiteSpan) (fun _ => dirac_mem_cliffordHermiteSpan)
      (fun _ hg => by rw [(cliffordFourierSeries_pos hg).1, neg_one_smul])
      (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).2, one_smul]) n hf
  · simpa using map_pow_mul_of_cliffordHermiteSpan (a := 1) (b := -1) (Φ := cliffordFourierMinusSeries m) (Ψ := cliffordFourierPlusSeries m)
      (L₁ := (schwartzDiracWeyl m).pos) (L₂ := (schwartzDiracWeyl m).dirac) (R₁ := (schwartzDiracWeyl m).dirac) (R₂ := (schwartzDiracWeyl m).pos)
      (fun _ => pos_mem_cliffordHermiteSpan) (fun _ => dirac_mem_cliffordHermiteSpan)
      (fun _ hg => by rw [(cliffordFourierSeries_pos hg).2, one_smul])
      (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).1, neg_one_smul]) n hf

/-- **Proposition 3 (v), the mixed product rule** on `𝒟`:
`𝓕_{𝓗^±}[(∂x)ⁿ f] = (−1)ⁿ (x∂)ⁿ 𝓕_{𝓗^±}[f]`. -/
theorem cliffordFourierSeries_dirac_mul_pos_pow (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n) f) =
        (-1 : ℂ) ^ n • ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n)
          (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m
          ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n) f) =
        (-1 : ℂ) ^ n • ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n)
          (cliffordFourierMinusSeries m f)) := by
  constructor
  · simpa using map_pow_mul_of_cliffordHermiteSpan (a := -1) (b := 1) (Φ := cliffordFourierPlusSeries m) (Ψ := cliffordFourierMinusSeries m)
      (L₁ := (schwartzDiracWeyl m).dirac) (L₂ := (schwartzDiracWeyl m).pos) (R₁ := (schwartzDiracWeyl m).pos) (R₂ := (schwartzDiracWeyl m).dirac)
      (fun _ => dirac_mem_cliffordHermiteSpan) (fun _ => pos_mem_cliffordHermiteSpan)
      (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).1, neg_one_smul])
      (fun _ hg => by rw [(cliffordFourierSeries_pos hg).2, one_smul]) n hf
  · simpa using map_pow_mul_of_cliffordHermiteSpan (a := 1) (b := -1) (Φ := cliffordFourierMinusSeries m) (Ψ := cliffordFourierPlusSeries m)
      (L₁ := (schwartzDiracWeyl m).dirac) (L₂ := (schwartzDiracWeyl m).pos) (R₁ := (schwartzDiracWeyl m).pos) (R₂ := (schwartzDiracWeyl m).dirac)
      (fun _ => dirac_mem_cliffordHermiteSpan) (fun _ => pos_mem_cliffordHermiteSpan)
      (fun _ hg => by rw [(cliffordFourierSeries_dirac hg).2, one_smul])
      (fun _ hg => by rw [(cliffordFourierSeries_pos hg).1, neg_one_smul]) n hf

/-! ## The operator exponentials of `𝓗` and `Γ` on `𝒟` -/

/-- An operator `L` intertwining `A` and `B`, `A L = L B`, intertwines their exponentials on `𝒟`:
`exp(−itA) L = L exp(−itB)`. -/
theorem opExpSeries_map_of_mul_eq {A B L : Module.End ℂ (CliffordSchwartz m)} (t : ℝ)
    (hAL : A * L = L * B) (hA : cliffordHermiteSpan m ≤ eigenSpan m A)
    (hL : ∀ f ∈ cliffordHermiteSpan m, L f ∈ cliffordHermiteSpan m)
    (hB : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      ∃ c : ℂ, B (cliffordHermiteFunction m s P) = c • cliffordHermiteFunction m s P)
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    opExpSeries A t (L f) = L (opExpSeries B t f) := by
  refine opExpSeries_map_eq hA (cliffordHermiteSpan_le_eigenSpan hB) hL (fun s k P hP => ?_) hf
  obtain ⟨c, hc⟩ := hB s k P hP
  have hc' : A (L (cliffordHermiteFunction m s P)) = c • L (cliffordHermiteFunction m s P) := by
    rw [← mul_apply_eq_comp, hAL, mul_apply_eq_comp, hc, map_smul]
  rw [opExpSeries_of_eigen t hc', opExpSeries_of_eigen t hc, map_smul]

theorem oscillator_eigen {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    ∃ c : ℂ, (schwartzDiracWeyl m).oscillator (cliffordHermiteFunction m s P) =
      c • cliffordHermiteFunction m s P :=
  ⟨_, oscillator_cliffordHermiteFunction ((mem_homogeneousMonogenicSubmodule _).mp hP).1
    ((mem_homogeneousMonogenicSubmodule _).mp hP).2 s⟩

/-- Every `φ_{s,P}` is an eigenfunction of `a + b Γ`. -/
theorem smul_one_add_smul_gamma_eigen (a b : ℂ) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    ∃ c : ℂ, (a • 1 + b • (schwartzDiracWeyl m).gamma) (cliffordHermiteFunction m s P) =
      c • cliffordHermiteFunction m s P :=
  ⟨a + b * cliffordHermiteGammaEigenvalue m k s, by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self,
      gamma_cliffordHermiteFunction_of_mem hP, smul_smul, ← add_smul]⟩

/-- `𝒟` is invariant under the Fourier transform. -/
theorem unitaryFourier_mem_cliffordHermiteSpan (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    unitaryFourier _ _ f ∈ cliffordHermiteSpan m :=
  map_mem_cliffordHermiteSpan (L := (unitaryFourier _ _).toLinearMap) (fun _ _ P hP => by
    rw [LinearEquiv.coe_coe, unitaryFourier_cliffordHermiteFunction_of_mem hm hP]
    exact Submodule.smul_mem _ _ (cliffordHermiteFunction_mem_span hP)) hf

/-- **(5) as a power series on `𝒟`**: `𝓕[f] = ∑ₙ (1/n!) (−iπ/2)ⁿ 𝓗ⁿ[f]`. -/
theorem opExpSeries_oscillator (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    opExpSeries (schwartzDiracWeyl m).oscillator (π / 2) f = unitaryFourier _ _ f := by
  have hA : cliffordHermiteSpan m ≤ eigenSpan m (schwartzDiracWeyl m).oscillator :=
    cliffordHermiteSpan_le_eigenSpan fun _ _ _ hP => oscillator_eigen hP
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
    rw [opExpSeries_of_eigen _ (oscillator_cliffordHermiteFunction hP'.1 hP'.2 s),
      unitaryFourier_cliffordHermiteFunction_of_mem hm hP, ← cexp_neg_I_pi_div_two_mul_nat]
    congr 2
    push_cast; ring
  | zero => simp [opExpSeries]
  | add x y hx hy ihx ihy => rw [opExpSeries_add _ (hA hx) (hA hy), ihx, ihy, map_add]
  | smul a x hx ihx => rw [opExpSeries_smul _ _ (hA hx), ihx, map_smul]

/-- **(5) on `𝒟`**: `∑ₙ (1/n!) (−iπ/2)ⁿ 𝓗ⁿ[f]` converges to `𝓕[f]`. -/
theorem hasSum_oscillator_unitaryFourier (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    HasSum (fun n : ℕ => ((-(Complex.I * ((π / 2 : ℝ) : ℂ))) ^ n / n.factorial : ℂ) •
      ((schwartzDiracWeyl m).oscillator ^ n) f) (unitaryFourier _ _ f) :=
  opExpSeries_oscillator hm hf ▸ hasSum_opExpSeries _
    (cliffordHermiteSpan_le_eigenSpan (fun _ _ _ hP => oscillator_eigen hP) hf)

/-- **`exp(−iπ/2 𝓗)` is Fourier invariant** on `𝒟`. -/
theorem unitaryFourier_opExpSeries_oscillator (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    unitaryFourier _ _ (opExpSeries (schwartzDiracWeyl m).oscillator (π / 2) f) =
      opExpSeries (schwartzDiracWeyl m).oscillator (π / 2) (unitaryFourier _ _ f) := by
  rw [opExpSeries_oscillator hm hf, opExpSeries_oscillator hm (unitaryFourier_mem_cliffordHermiteSpan hm hf)]

/-- **`exp(−itΓ) ∂ = ∂ exp(−it(m − 1 − Γ))`** and **`exp(−itΓ) x = x exp(−it(m − 1 − Γ))`**
on `𝒟`. -/
theorem opExpSeries_gamma_dirac_pos (t : ℝ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    opExpSeries (schwartzDiracWeyl m).gamma t ((schwartzDiracWeyl m).dirac f) =
        (schwartzDiracWeyl m).dirac
          (opExpSeries ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma) t f) ∧
      opExpSeries (schwartzDiracWeyl m).gamma t ((schwartzDiracWeyl m).pos f) =
        (schwartzDiracWeyl m).pos
          (opExpSeries ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma) t f) := by
  have hA : cliffordHermiteSpan m ≤ eigenSpan m (schwartzDiracWeyl m).gamma :=
    cliffordHermiteSpan_le_eigenSpan fun _ _ _ hP => ⟨_, gamma_cliffordHermiteFunction_of_mem hP⟩
  have hQ : (m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma =
      ((m : ℂ) - 1) • 1 + (-1 : ℂ) • (schwartzDiracWeyl m).gamma := by
    rw [DiracWeylSystem.natCast_eq_smul_one (Module.End ℂ (CliffordSchwartz m)), sub_smul, one_smul,
      neg_one_smul, sub_eq_add_neg]
  rw [hQ]
  exact ⟨opExpSeries_map_of_mul_eq t (by rw [← hQ]; exact (schwartzDiracWeyl m).gamma_mul_dirac) hA
      (fun _ => dirac_mem_cliffordHermiteSpan) (fun _ _ _ hP => smul_one_add_smul_gamma_eigen _ _ hP) hf,
    opExpSeries_map_of_mul_eq t (by rw [← hQ]; exact (schwartzDiracWeyl m).gamma_mul_pos) hA
      (fun _ => pos_mem_cliffordHermiteSpan) (fun _ _ _ hP => smul_one_add_smul_gamma_eigen _ _ hP) hf⟩

theorem gammaShift_eigen {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) (cliffordHermiteFunction m s P) =
      ((gammaShiftEigen m (s, k) : ℝ) : ℂ) • cliffordHermiteFunction m s P := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, gamma_cliffordHermiteFunction_of_mem hP, ← sub_smul]
  congr 1
  simp [gammaShiftEigen]

theorem cliffordHermiteSpan_le_eigenSpan_gammaShift :
    cliffordHermiteSpan m ≤ eigenSpan m ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) :=
  cliffordHermiteSpan_le_eigenSpan fun _ _ _ hP => ⟨_, gammaShift_eigen hP⟩

/-- `exp(−it(Γ − m/2)) 𝓕[φ_{s,P}] = exp(−it(γ − m/2)) (−i)^{s+k} φ_{s,P}`. -/
theorem opExpSeries_gammaShift_unitaryFourier (hm : 0 < m) (t : ℝ) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    opExpSeries ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) t
        (unitaryFourier _ _ (cliffordHermiteFunction m s P)) =
      (Complex.exp (-(Complex.I * t) * (gammaShiftEigen m (s, k) : ℝ)) *
        Complex.exp (-(Complex.I * ((π / 2 * oscillatorEigen (s, k) : ℝ) : ℂ)))) •
        cliffordHermiteFunction m s P := by
  rw [unitaryFourier_cliffordHermiteFunction_of_mem hm hP,
    opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_gammaShift
      (cliffordHermiteFunction_mem_span hP)), opExpSeries_of_eigen _ (gammaShift_eigen hP),
    smul_smul, oscillatorEigen, cexp_neg_I_pi_div_two_mul_nat, mul_comm]

/-- **(6) on `𝒟`**: `𝓕_{𝓗^±} = exp(∓iπ/2 (Γ − m/2)) 𝓕`, the exponentials as power series. -/
theorem cliffordFourierSeries_eq (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m f = opExpSeries ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1)
        (π / 2) (unitaryFourier _ _ f) ∧
      cliffordFourierMinusSeries m f = opExpSeries ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1)
        (-(π / 2)) (unitaryFourier _ _ f) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    rw [cliffordFourierPlusSeries_cliffordHermiteFunction hP,
      cliffordFourierMinusSeries_cliffordHermiteFunction hP, opExpSeries_gammaShift_unitaryFourier hm _ hP,
      opExpSeries_gammaShift_unitaryFourier hm _ hP, ← Complex.exp_add, ← Complex.exp_add, cfExp, cfExp,
      hPlusEigen_eq, hMinusEigen_eq]
    constructor <;> (congr 2; push_cast; ring)
  | zero => simp [cliffordFourierPlusSeries, cliffordFourierMinusSeries, opExpSeries]
  | add x y hx hy ihx ihy =>
    have hx' := cliffordHermiteSpan_le_eigenSpan_gammaShift (unitaryFourier_mem_cliffordHermiteSpan hm hx)
    have hy' := cliffordHermiteSpan_le_eigenSpan_gammaShift (unitaryFourier_mem_cliffordHermiteSpan hm hy)
    rw [cliffordFourierPlusSeries_add hx hy, cliffordFourierMinusSeries_add hx hy, map_add,
      opExpSeries_add _ hx' hy', opExpSeries_add _ hx' hy', ihx.1, ihx.2, ihy.1, ihy.2]
    exact ⟨rfl, rfl⟩
  | smul a x hx ihx =>
    have hx' := cliffordHermiteSpan_le_eigenSpan_gammaShift (unitaryFourier_mem_cliffordHermiteSpan hm hx)
    rw [cliffordFourierPlusSeries_smul _ hx, cliffordFourierMinusSeries_smul _ hx, map_smul,
      opExpSeries_smul _ _ hx', opExpSeries_smul _ _ hx', ihx.1, ihx.2]
    exact ⟨rfl, rfl⟩

/-- **The invariance remark of §4.2**: an operator `T` of `𝓢(ℝᵐ; ℂ_m)` leaving `𝒟` invariant,
commuting with `Γ` and with `𝓕 T = σ T 𝓕`, satisfies `𝓕_{𝓗^±} T = σ T 𝓕_{𝓗^±}` on `𝒟`. -/
theorem cliffordFourierSeries_map_of_fourier (hm : 0 < m) {T : Module.End ℂ (CliffordSchwartz m)}
    {σ : ℂ} (hT : ∀ f ∈ cliffordHermiteSpan m, T f ∈ cliffordHermiteSpan m)
    (hΓ : (schwartzDiracWeyl m).gamma * T = T * (schwartzDiracWeyl m).gamma)
    (hF : (schwartzDiracWeylFourier m).F * T = σ • (T * (schwartzDiracWeylFourier m).F))
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (T f) = σ • T (cliffordFourierPlusSeries m f) ∧
      cliffordFourierMinusSeries m (T f) = σ • T (cliffordFourierMinusSeries m f) := by
  have hFf := unitaryFourier_mem_cliffordHermiteSpan hm hf
  have hTF : unitaryFourier _ _ (T f) = σ • T (unitaryFourier _ _ f) := by
    simpa [schwartzDiracWeylFourier_F_apply] using LinearMap.congr_fun hF f
  have hGT : ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) * T =
      T * ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) := by
    rw [sub_mul, mul_sub, hΓ, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [(cliffordFourierSeries_eq hm (hT f hf)).1, (cliffordFourierSeries_eq hm (hT f hf)).2,
    (cliffordFourierSeries_eq hm hf).1, (cliffordFourierSeries_eq hm hf).2, hTF,
    opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_gammaShift (hT _ hFf)),
    opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_gammaShift (hT _ hFf)),
    opExpSeries_map_of_mul_eq _ hGT cliffordHermiteSpan_le_eigenSpan_gammaShift hT
      (fun _ _ _ hP => ⟨_, gammaShift_eigen hP⟩) hFf,
    opExpSeries_map_of_mul_eq _ hGT cliffordHermiteSpan_le_eigenSpan_gammaShift hT
      (fun _ _ _ hP => ⟨_, gammaShift_eigen hP⟩) hFf]
  exact ⟨rfl, rfl⟩

/-- `𝒟` is invariant under `Γ`. -/
theorem gamma_mem_cliffordHermiteSpan {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    (schwartzDiracWeyl m).gamma f ∈ cliffordHermiteSpan m :=
  map_mem_cliffordHermiteSpan (fun _ _ P hP => by
    rw [gamma_cliffordHermiteFunction_of_mem hP]
    exact Submodule.smul_mem _ _ (cliffordHermiteFunction_mem_span hP)) hf

/-- `𝒟` is invariant under the Euler operator `E = −x∂ − Γ`. -/
theorem euler_mem_cliffordHermiteSpan {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    (schwartzDiracWeyl m).euler f ∈ cliffordHermiteSpan m := by
  have h : (schwartzDiracWeyl m).euler =
      -((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) - (schwartzDiracWeyl m).gamma := by
    rw [(schwartzDiracWeyl m).gamma_eq_neg_pos_mul_dirac_sub_euler]; abel
  rw [h, LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp]
  exact sub_mem (neg_mem (pos_mem_cliffordHermiteSpan (dirac_mem_cliffordHermiteSpan hf)))
    (gamma_mem_cliffordHermiteSpan hf)

/-- **`Γ − m/2` is invariant under the Clifford–Fourier transform** on `𝒟`. -/
theorem cliffordFourierSeries_gammaShift (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) f) =
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) (cliffordFourierPlusSeries m f) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) f) =
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) (cliffordFourierMinusSeries m f) := by
  simpa using cliffordFourierSeries_map_of_fourier hm (σ := 1)
    (T := (schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1)
    (fun _ hg => sub_mem (gamma_mem_cliffordHermiteSpan hg) (Submodule.smul_mem _ _ hg))
    (by rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
    (by rw [one_smul]; exact (schwartzDiracWeylFourier m).F_gamma_sub) hf

/-- **`E + m/2` is anti-invariant under the Clifford–Fourier transform** on `𝒟`. -/
theorem cliffordFourierSeries_eulerShift (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) f) =
        -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) f) =
        -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) (cliffordFourierMinusSeries m f)) := by
  obtain ⟨h1, h2⟩ := cliffordFourierSeries_map_of_fourier hm (σ := -1)
    (T := (schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1)
    (fun _ hg => add_mem (euler_mem_cliffordHermiteSpan hg) (Submodule.smul_mem _ _ hg))
    (by rw [mul_add, add_mul, (schwartzDiracWeyl m).gamma_commute_euler, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul])
    (by rw [neg_one_smul]; exact (schwartzDiracWeylFourier m).F_euler_add) hf
  rw [neg_one_smul] at h1 h2
  exact ⟨h1, h2⟩

end CliffordAnalysis

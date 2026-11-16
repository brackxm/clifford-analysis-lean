/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.EvenCliffordFourierOperators

/-!
# The kernel of the Clifford–Fourier transform in even dimension

[BDeSS10, §5, pp. 722–726; §6, Theorem 1, p. 726].  For even `m ≥ 2`, `n = m/2 − 1` and
`σ = ±1`, the Clifford–Fourier transform `𝓕_{𝓗^σ} = exp(−iπ/2 (𝓗 + σΓ))` of
`Transform/EvenCliffordFourierOperators.lean` is expressed through the Fourier–Bessel transform,

`𝓕_{𝓗^σ} = c_m {Q(−Γ) (I+S)/2 − σ Q(−Γ + 1) (I−S)/2} 𝓕_bes`,  `Q(k) = (k + 1)(k + 3)⋯(k + 2n − 1)`,

and hence (Theorem 1) is the integral transform with the kernel (10).

* **The spectrum** — `evenCliffordFourierEigen`, the multiplier `exp(−iπ/2 (s + k + σγ_{s,k}))`
  on `φ_{s,P}`; its values `(−1)ᵖ`, `(−1)^{p+k}` for `s = 2p` and `(−1)^{p+k}(−i)ᵐ`,
  `(−1)^{p+1}iᵐ` for `s = 2p + 1` (`evenCliffordFourierEigen_one_two_mul` and siblings), in `L²`
  (`evenCliffordFourierL2_one_two_mul`, …) and for the power series
  (`evenCliffordFourierSeries_one_two_mul`, …); `toLp_evenCliffordFourierSeries` — the series and
  the `L²` operator agree on `𝒟`; `evenCliffordFourierL2_comp` — `𝓕_{𝓗^+}𝓕_{𝓗^−} = 𝓕²`.
* **The kernel calculus** — `kernelIntegralSmooth`, the kernel integral `ξ ↦ ∫ k(x, ξ) f(x) dx` of a
  Schwartz function as a smooth function; `kernelIntegralSmooth_kernelGamma`,
  `kernelIntegralSmooth_kernelOddShift`, `kernelIntegralSmooth_kernelEvenPart`,
  `kernelIntegralSmooth_kernelOddPart` — `Γ_ξ`, `Q(−Γ_ξ + c)`, `(I ± S)/2` on the kernel are the
  same operators on the integral;
  `evenCliffordFourierIntegral_eq` — the integral transform with the kernel (10) is
  `c_m {Q(−Γ) (I+S)/2 − σ Q(−Γ + 1) (I−S)/2} 𝓕_bes` on `𝓢(ℝᵐ; ℂ_m)`.
* **§5 on the basis** — `smoothOddShift_cliffordHermiteFunction` (`Q(−Γ + c)φ = Q(c − γ)φ`), the
  parity projections, `evenCliffordFourierBessel` (the right-hand side of (8)–(9)) on `φ_{s,P}`;
  `evenDimConstant_mul_fourierBesselEigenBase_even`, `_odd` — `μ_k = 1/(c_m Q(k))` for even `k`,
  `μ_k = −1/(c_m Q(k + 1))` for odd `k`; `evenCliffordFourierEigen_eq_of_even`, `_of_odd` — **the
  scalar identity** `c_m μ_{s,k} Q(−γ) = exp(−iπ/2 (s + k + σγ))` for `s + k` even and
  `−σ c_m μ_{s,k} Q(1 − γ) = exp(−iπ/2 (s + k + σγ))` for `s + k` odd, from
  `Q(−(k + m − 1)) = (−1)ⁿQ(k + 1)`, `Q(−k − m + 2) = (−1)ⁿQ(k)` and `(±i)ᵐ = (−1)^{m/2}`;
  `toSmoothC_evenCliffordFourierSeries_of_even`, `_of_odd` — §§5.1–5.4.
* **(8) and (9)** — `toSmoothC_evenCliffordFourierSeries` (with `toSmoothC_..._one`,
  `toSmoothC_..._neg_one`), on `𝒟`.
* **Theorem 1** — `evenCliffordFourierSeries_apply_eq_integral`,
  `evenCliffordFourierL2_toLp_eq_integral`: on `𝒟`, `𝓕_{𝓗^σ}[f](ξ) =
  (2π)^{−m/2} ∫ K_σ(x, ξ) f(x) dx`.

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

/-! ## The eigenvalues of `𝓕_{𝓗^±}` -/

variable (m) in
/-- The eigenvalue `exp(−iπ/2 (s + k + σ γ_{s,k}))` of `𝓕_{𝓗^σ}` on `φ_{s,P}`, `P` of
degree `k`. -/
def evenCliffordFourierEigen (σ : ℝ) (s k : ℕ) : ℂ :=
  Complex.exp (-(Complex.I *
    ((π / 2 * (oscillatorEigen (s, k) + σ * cliffordHermiteGammaEigenvalue m k s) : ℝ) : ℂ)))

/-- **`𝓕_{𝓗^+}` on `φ_{2p,P}`**: the eigenvalue `(−1)ᵖ`. -/
theorem evenCliffordFourierEigen_one_two_mul (p k : ℕ) :
    evenCliffordFourierEigen m 1 (2 * p) k = (-1) ^ p := by
  rw [evenCliffordFourierEigen, show π / 2 * (oscillatorEigen (2 * p, k) +
      1 * cliffordHermiteGammaEigenvalue m k (2 * p)) = π / 2 * ((2 * p : ℕ) : ℝ) by
    simp only [oscillatorEigen, cliffordHermiteGammaEigenvalue, even_two_mul, ite_true]
    push_cast; ring, cexp_neg_I_pi_div_two_mul_nat, neg_I_pow_two_mul]

/-- **`𝓕_{𝓗^−}` on `φ_{2p,P}`**: the eigenvalue `(−1)^{p+k}`. -/
theorem evenCliffordFourierEigen_neg_one_two_mul (p k : ℕ) :
    evenCliffordFourierEigen m (-1) (2 * p) k = (-1) ^ (p + k) := by
  rw [evenCliffordFourierEigen, show π / 2 * (oscillatorEigen (2 * p, k) +
      -1 * cliffordHermiteGammaEigenvalue m k (2 * p)) = π / 2 * ((2 * (p + k) : ℕ) : ℝ) by
    simp only [oscillatorEigen, cliffordHermiteGammaEigenvalue, even_two_mul, ite_true]
    push_cast; ring, cexp_neg_I_pi_div_two_mul_nat, neg_I_pow_two_mul]

/-- **`𝓕_{𝓗^+}` on `φ_{2p+1,P}`**: the eigenvalue `(−1)^{p+k} (−i)ᵐ`. -/
theorem evenCliffordFourierEigen_one_two_mul_add_one (p k : ℕ) :
    evenCliffordFourierEigen m 1 (2 * p + 1) k = (-1) ^ (p + k) * (-Complex.I) ^ m := by
  have ho : ¬Even (2 * p + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one p)
  rw [evenCliffordFourierEigen, show π / 2 * (oscillatorEigen (2 * p + 1, k) +
      1 * cliffordHermiteGammaEigenvalue m k (2 * p + 1)) = π / 2 * ((2 * (p + k) + m : ℕ) : ℝ) by
    simp only [oscillatorEigen, cliffordHermiteGammaEigenvalue, ho, ite_false]
    push_cast; ring, cexp_neg_I_pi_div_two_mul_nat, pow_add, neg_I_pow_two_mul]

/-- **`𝓕_{𝓗^−}` on `φ_{2p+1,P}`**: the eigenvalue `(−1)^{p+1} iᵐ`. -/
theorem evenCliffordFourierEigen_neg_one_two_mul_add_one (p k : ℕ) :
    evenCliffordFourierEigen m (-1) (2 * p + 1) k = (-1) ^ (p + 1) * Complex.I ^ m := by
  have ho : ¬Even (2 * p + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one p)
  rw [evenCliffordFourierEigen, show π / 2 * (oscillatorEigen (2 * p + 1, k) +
      -1 * cliffordHermiteGammaEigenvalue m k (2 * p + 1)) =
      π / 2 * (((2 * (p + 1) : ℕ) : ℝ) - (m : ℕ)) by
    simp only [oscillatorEigen, cliffordHermiteGammaEigenvalue, ho, ite_false]
    push_cast; ring, cexp_neg_I_pi_div_two_mul_nat_sub, neg_I_pow_two_mul]

/-- **`𝓕_{𝓗^σ} φ_{s,P} = exp(−iπ/2 (s + k + σγ_{s,k})) φ_{s,P}` in `L²`**. -/
theorem evenCliffordFourierL2_cliffordHermiteFunction (hm : 0 < m) (σ : ℝ) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm σ ((cliffordHermiteFunction m s P).toLp 2) =
      evenCliffordFourierEigen m σ s k • (cliffordHermiteFunction m s P).toLp 2 :=
  cliffordSpectralExp_cliffordHermiteFunctionL2 hm _ _ hP

/-- `(𝓗 + σΓ) φ_{s,P} = (s + k + σγ_{s,k}) φ_{s,P}`. -/
theorem oscillator_add_gamma_cliffordHermiteFunction (σ : ℝ) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    ((schwartzDiracWeyl m).oscillator + (σ : ℂ) • (schwartzDiracWeyl m).gamma)
        (cliffordHermiteFunction m s P) =
      ((oscillatorEigen (s, k) + σ * cliffordHermiteGammaEigenvalue m k s : ℝ) : ℂ) •
        cliffordHermiteFunction m s P := by
  have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
  rw [LinearMap.add_apply, LinearMap.smul_apply, oscillator_cliffordHermiteFunction hP'.1 hP'.2,
    gamma_cliffordHermiteFunction_of_mem hP, smul_smul, ← add_smul, oscillatorEigen]
  push_cast
  rfl

/-- **`𝓕_{𝓗^σ} φ_{s,P} = exp(−iπ/2 (s + k + σγ_{s,k})) φ_{s,P}`** for the power series. -/
theorem evenCliffordFourierSeries_cliffordHermiteFunction (σ : ℝ) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierSeries m σ (cliffordHermiteFunction m s P) =
      evenCliffordFourierEigen m σ s k • cliffordHermiteFunction m s P := by
  rw [evenCliffordFourierSeries, opExpSeries_of_eigen _
    (oscillator_add_gamma_cliffordHermiteFunction σ hP), evenCliffordFourierEigen]
  congr 2
  push_cast
  ring

/-- **`𝓕_{𝓗^+} φ_{2p,P} = (−1)ᵖ φ_{2p,P}`** in `L²`. -/
theorem evenCliffordFourierL2_one_two_mul (hm : 0 < m) (p : ℕ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm 1 ((cliffordHermiteFunction m (2 * p) P).toLp 2) =
      ((-1 : ℂ) ^ p) • (cliffordHermiteFunction m (2 * p) P).toLp 2 := by
  rw [evenCliffordFourierL2_cliffordHermiteFunction hm 1 hP, evenCliffordFourierEigen_one_two_mul]

/-- **`𝓕_{𝓗^−} φ_{2p,P} = (−1)^{p+k} φ_{2p,P}`** in `L²`. -/
theorem evenCliffordFourierL2_neg_one_two_mul (hm : 0 < m) (p : ℕ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm (-1) ((cliffordHermiteFunction m (2 * p) P).toLp 2) =
      ((-1 : ℂ) ^ (p + k)) • (cliffordHermiteFunction m (2 * p) P).toLp 2 := by
  rw [evenCliffordFourierL2_cliffordHermiteFunction hm (-1) hP,
    evenCliffordFourierEigen_neg_one_two_mul]

/-- **`𝓕_{𝓗^+} φ_{2p+1,P} = (−1)^{p+k} (−i)ᵐ φ_{2p+1,P}`** in `L²`. -/
theorem evenCliffordFourierL2_one_two_mul_add_one (hm : 0 < m) (p : ℕ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm 1 ((cliffordHermiteFunction m (2 * p + 1) P).toLp 2) =
      ((-1 : ℂ) ^ (p + k) * (-Complex.I) ^ m) •
        (cliffordHermiteFunction m (2 * p + 1) P).toLp 2 := by
  rw [evenCliffordFourierL2_cliffordHermiteFunction hm 1 hP,
    evenCliffordFourierEigen_one_two_mul_add_one]

/-- **`𝓕_{𝓗^−} φ_{2p+1,P} = (−1)^{p+1} iᵐ φ_{2p+1,P}`** in `L²`. -/
theorem evenCliffordFourierL2_neg_one_two_mul_add_one (hm : 0 < m) (p : ℕ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm (-1) ((cliffordHermiteFunction m (2 * p + 1) P).toLp 2) =
      ((-1 : ℂ) ^ (p + 1) * Complex.I ^ m) • (cliffordHermiteFunction m (2 * p + 1) P).toLp 2 := by
  rw [evenCliffordFourierL2_cliffordHermiteFunction hm (-1) hP,
    evenCliffordFourierEigen_neg_one_two_mul_add_one]

/-- **`𝓕_{𝓗^+} φ_{2p,P} = (−1)ᵖ φ_{2p,P}`** for the power series. -/
theorem evenCliffordFourierSeries_one_two_mul (p : ℕ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierSeries m 1 (cliffordHermiteFunction m (2 * p) P) =
      ((-1 : ℂ) ^ p) • cliffordHermiteFunction m (2 * p) P := by
  rw [evenCliffordFourierSeries_cliffordHermiteFunction 1 hP, evenCliffordFourierEigen_one_two_mul]

/-- **`𝓕_{𝓗^−} φ_{2p,P} = (−1)^{p+k} φ_{2p,P}`** for the power series. -/
theorem evenCliffordFourierSeries_neg_one_two_mul (p : ℕ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierSeries m (-1) (cliffordHermiteFunction m (2 * p) P) =
      ((-1 : ℂ) ^ (p + k)) • cliffordHermiteFunction m (2 * p) P := by
  rw [evenCliffordFourierSeries_cliffordHermiteFunction (-1) hP,
    evenCliffordFourierEigen_neg_one_two_mul]

/-- **`𝓕_{𝓗^+} φ_{2p+1,P} = (−1)^{p+k} (−i)ᵐ φ_{2p+1,P}`** for the power series. -/
theorem evenCliffordFourierSeries_one_two_mul_add_one (p : ℕ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierSeries m 1 (cliffordHermiteFunction m (2 * p + 1) P) =
      ((-1 : ℂ) ^ (p + k) * (-Complex.I) ^ m) • cliffordHermiteFunction m (2 * p + 1) P := by
  rw [evenCliffordFourierSeries_cliffordHermiteFunction 1 hP,
    evenCliffordFourierEigen_one_two_mul_add_one]

/-- **`𝓕_{𝓗^−} φ_{2p+1,P} = (−1)^{p+1} iᵐ φ_{2p+1,P}`** for the power series. -/
theorem evenCliffordFourierSeries_neg_one_two_mul_add_one (p : ℕ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierSeries m (-1) (cliffordHermiteFunction m (2 * p + 1) P) =
      ((-1 : ℂ) ^ (p + 1) * Complex.I ^ m) • cliffordHermiteFunction m (2 * p + 1) P := by
  rw [evenCliffordFourierSeries_cliffordHermiteFunction (-1) hP,
    evenCliffordFourierEigen_neg_one_two_mul_add_one]

/-- `𝒟` consists of finite sums of eigenfunctions of `𝓗 + σΓ`. -/
theorem cliffordHermiteSpan_le_eigenSpan_oscillator_add_gamma (σ : ℝ) :
    cliffordHermiteSpan m ≤
      eigenSpan m ((schwartzDiracWeyl m).oscillator + (σ : ℂ) • (schwartzDiracWeyl m).gamma) :=
  cliffordHermiteSpan_le_eigenSpan fun _ _ _ hP =>
    ⟨_, oscillator_add_gamma_cliffordHermiteFunction σ hP⟩

/-- `𝓕_{𝓗^σ}` is additive on `𝒟`. -/
theorem evenCliffordFourierSeries_add (σ : ℝ) {f g : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) (hg : g ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m σ (f + g) =
      evenCliffordFourierSeries m σ f + evenCliffordFourierSeries m σ g :=
  opExpSeries_add _ (cliffordHermiteSpan_le_eigenSpan_oscillator_add_gamma σ hf)
    (cliffordHermiteSpan_le_eigenSpan_oscillator_add_gamma σ hg)

/-- `𝓕_{𝓗^σ}` is homogeneous on `𝒟`. -/
theorem evenCliffordFourierSeries_smul (σ : ℝ) (a : ℂ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m σ (a • f) = a • evenCliffordFourierSeries m σ f :=
  opExpSeries_smul _ _ (cliffordHermiteSpan_le_eigenSpan_oscillator_add_gamma σ hf)

/-- `𝓕_{𝓗^σ} 0 = 0`. -/
theorem evenCliffordFourierSeries_zero (σ : ℝ) : evenCliffordFourierSeries m σ 0 = 0 := by
  simp only [evenCliffordFourierSeries, opExpSeries, map_zero, smul_zero, tsum_zero]

/-- **The power series and the spectral definition agree**: `𝓕_{𝓗^σ}` on `𝒟`. -/
theorem toLp_evenCliffordFourierSeries (hm : 0 < m) (σ : ℝ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    (evenCliffordFourierSeries m σ f).toLp 2 = evenCliffordFourierL2 hm σ (f.toLp 2) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    rw [evenCliffordFourierSeries_cliffordHermiteFunction σ hP, toLp_two_smul,
      evenCliffordFourierL2_cliffordHermiteFunction hm σ hP]
  | zero =>
    rw [evenCliffordFourierSeries_zero]
    have h0 := toLp_two_smul (0 : ℂ) (0 : CliffordSchwartz m)
    rw [zero_smul, zero_smul] at h0
    rw [h0, map_zero]
  | add x y hx hy ihx ihy =>
    rw [evenCliffordFourierSeries_add σ hx hy, toLp_two_add, toLp_two_add, map_add, ihx, ihy]
  | smul a x hx ihx =>
    rw [evenCliffordFourierSeries_smul σ a hx, toLp_two_smul, toLp_two_smul, map_smul, ihx]

/-- **`𝓕_{𝓗^+} 𝓕_{𝓗^−} = 𝓕_{𝓗^−} 𝓕_{𝓗^+} = 𝓕²`** [BDeSS10, p. 722]: the Fourier transform is the
geometric mean of the two Clifford–Fourier transforms. -/
theorem evenCliffordFourierL2_comp (hm : 0 < m) :
    (evenCliffordFourierL2 hm 1).comp (evenCliffordFourierL2 hm (-1)) =
        (fourierL2 m).comp (fourierL2 m) ∧
      (evenCliffordFourierL2 hm (-1)).comp (evenCliffordFourierL2 hm 1) =
        (fourierL2 m).comp (fourierL2 m) := by
  constructor <;>
  · rw [fourierL2_eq_oscillatorExp hm, oscillatorExp, evenCliffordFourierL2, evenCliffordFourierL2,
      cliffordSpectralExp_comp hm (κ := fun i => 2 * oscillatorEigen i) (t'' := π / 2)
        fun i => by ring,
      cliffordSpectralExp_comp hm (κ := fun i => 2 * oscillatorEigen i) (t'' := π / 2)
        fun i => by ring]

/-! ## The operators on kernels and the kernel integral -/

/-- `Γ_ξ` of a kernel of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_kernelGamma {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) : (kernelGamma k).HasTemperateGrowth := by
  have hc : ∀ i : Fin m, (fun p : E × E => p.2 i).HasTemperateGrowth := fun i =>
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ E E)).hasTemperateGrowth
  have hs : ∀ i j, (fun p : E × E =>
      ((p.2 i : ℝ) : ℂ) • fderiv ℝ k p (0, unitVec j)).HasTemperateGrowth := fun i j => by
    simp_rw [Complex.coe_smul]
    exact (hc i).fun_smul (hasTemperateGrowth_fderiv_apply hk _)
  have hb : ∀ i j, (fun p : E × E => cliffordMulC
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
      (((p.2 i : ℝ) : ℂ) • fderiv ℝ k p (0, unitVec j) -
        ((p.2 j : ℝ) : ℂ) • fderiv ℝ k p (0, unitVec i))).HasTemperateGrowth := fun i j =>
    ((cliffordMulC _).restrictScalars ℝ).hasTemperateGrowth.comp ((hs i j).fun_sub (hs j i))
  exact (Function.HasTemperateGrowth.sum fun i _ =>
    Function.HasTemperateGrowth.sum fun j _ => hb i j).fun_neg

/-- The kernel integral `ξ ↦ ∫ k(x, ξ) f(x) dx` of a Schwartz function against a kernel of
temperate growth, as a smooth function. -/
def kernelIntegralSmooth {k : E × E → CliffordCoordVec m} (hk : k.HasTemperateGrowth)
    (f : CliffordSchwartz m) : cliffordSmoothFun m :=
  ⟨kernelIntegral (cliffordCoordMulR m) k f,
    mem_cliffordSmoothFun.2 (contDiff_kernelIntegral _ hk f)⟩

/-- The values of `kernelIntegralSmooth`. -/
theorem coe_kernelIntegralSmooth {k : E × E → CliffordCoordVec m} (hk : k.HasTemperateGrowth)
    (f : CliffordSchwartz m) :
    (kernelIntegralSmooth hk f : E → CliffordCoordVec m) =
      kernelIntegral (cliffordCoordMulR m) k f :=
  rfl

/-- **`Γ_ξ` on the kernel is `Γ` on the kernel integral**:
`∫ Γ_ξ k(x, ξ) f(x) dx = Γ_ξ ∫ k(x, ξ) f(x) dx`. -/
theorem kernelIntegralSmooth_kernelGamma {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) (f : CliffordSchwartz m) :
    kernelIntegralSmooth (hasTemperateGrowth_kernelGamma hk) f =
      (smoothDiracWeylC m).gamma (kernelIntegralSmooth hk f) := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  set g : Fin m → E → CliffordCoordVec m :=
    fun j x => cliffordCoordMul (fderiv ℝ k (x, ξ) (0, unitVec j)) (f x) with hg
  have hint : ∀ j, Integrable (g j) := fun j => by
    simpa only [cliffordCoordMulR_apply] using integrable_kernel (cliffordCoordMulR m)
      (hasTemperateGrowth_fderiv_apply hk (0, unitVec j)) f ξ
  have hd : ∀ j, fderiv ℝ (kernelIntegralSmooth hk f) ξ (unitVec j) = ∫ x, g j x := fun j => by
    rw [coe_kernelIntegralSmooth, fderiv_kernelIntegral_apply _ hk f]
    rfl
  have hpt : ∀ x, cliffordCoordMul (kernelGamma k (x, ξ)) (f x) =
      -∑ i, ∑ j ∈ Finset.Ioi i, cliffordMulC
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
        (((ξ i : ℝ) : ℂ) • g j x - ((ξ j : ℝ) : ℂ) • g i x) := fun x => by
    simp only [kernelGamma, hg, ← cliffordCoordMulL_apply, map_neg, map_sum, map_sub, map_smul,
      neg_apply, FunLike.coe_sum, Finset.sum_apply, sub_apply,
      FunLike.coe_smul, Pi.smul_apply]
    simp only [cliffordCoordMulL_apply, cliffordMulC_cliffordCoordMul]
  have hint2 : ∀ i j, Integrable fun x => cliffordMulC
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
      (((ξ i : ℝ) : ℂ) • g j x - ((ξ j : ℝ) : ℂ) • g i x) := fun i j => by
    have h : Integrable fun x => ((ξ i : ℝ) : ℂ) • g j x - ((ξ j : ℝ) : ℂ) • g i x :=
      ((hint j).smul ((ξ i : ℝ) : ℂ)).sub ((hint i).smul ((ξ j : ℝ) : ℂ))
    exact (cliffordMulC _).integrable_comp h
  change kernelIntegral (cliffordCoordMulR m) (kernelGamma k) f ξ = _
  rw [smoothDiracWeylC_gamma_apply]
  simp_rw [hd]
  simp only [kernelIntegral, cliffordCoordMulR_apply, hpt]
  rw [integral_neg, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint2 i j]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint2 i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : Integrable fun x => ((ξ i : ℝ) : ℂ) • g j x := (hint j).fun_smul _
  have h2 : Integrable fun x => ((ξ j : ℝ) : ℂ) • g i x := (hint i).fun_smul _
  have h : Integrable fun x => ((ξ i : ℝ) : ℂ) • g j x - ((ξ j : ℝ) : ℂ) • g i x := h1.sub h2
  rw [(cliffordMulC _).integral_comp_comm h, integral_sub h1 h2, integral_smul,
    integral_smul]


/-- `Q(−Γ_ξ + c)` of a kernel of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_kernelOddShift (n : ℕ) (c : ℝ) {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) : (kernelOddShift n c k).HasTemperateGrowth := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    rw [kernelOddShift]
    exact (hasTemperateGrowth_kernelGamma ih).fun_neg.fun_add
      ((Function.HasTemperateGrowth.const (c + 2 * n + 1 : ℝ)).fun_smul ih)

/-- **`Q(−Γ_ξ + c)` on the kernel is `Q(−Γ + c)` on the kernel integral**. -/
theorem kernelIntegralSmooth_kernelOddShift (n : ℕ) (c : ℝ) {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) (f : CliffordSchwartz m) :
    kernelIntegralSmooth (hasTemperateGrowth_kernelOddShift n c hk) f =
      smoothOddShift m n c (kernelIntegralSmooth hk f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hK := hasTemperateGrowth_kernelOddShift n c hk
    rw [smoothOddShift, Module.End.mul_apply, ← ih, LinearMap.add_apply, LinearMap.neg_apply,
      ← kernelIntegralSmooth_kernelGamma hK, LinearMap.smul_apply, Module.End.one_apply]
    refine cliffordSmoothFun.ext fun ξ => ?_
    have i1 : Integrable fun x =>
        -cliffordCoordMulR m (kernelGamma (kernelOddShift n c k) (x, ξ)) (f x) :=
      (integrable_kernel _ (hasTemperateGrowth_kernelGamma hK) f ξ).neg
    have i2 : Integrable fun x =>
        (c + 2 * n + 1 : ℝ) • cliffordCoordMulR m (kernelOddShift n c k (x, ξ)) (f x) :=
      (integrable_kernel _ hK f ξ).fun_smul _
    change ∫ x, cliffordCoordMulR m (kernelOddShift (n + 1) c k (x, ξ)) (f x) =
      -(∫ x, cliffordCoordMulR m (kernelGamma (kernelOddShift n c k) (x, ξ)) (f x)) +
        ((c + 2 * n + 1 : ℝ) : ℂ) • ∫ x, cliffordCoordMulR m (kernelOddShift n c k (x, ξ)) (f x)
    simp only [kernelOddShift, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply]
    rw [integral_add i1 i2, integral_neg, integral_smul, Complex.coe_smul]

/-- `p ↦ k(p₁, −p₂)` has temperate growth. -/
theorem hasTemperateGrowth_comp_neg_snd {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) : (fun p : E × E => k (p.1, -p.2)).HasTemperateGrowth :=
  hk.comp ((ContinuousLinearMap.id ℝ E).prodMap (-ContinuousLinearMap.id ℝ E)).hasTemperateGrowth

/-- `(I + S)/2` of a kernel of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_kernelEvenPart {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) : (kernelEvenPart k).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (1 / 2 : ℝ)).fun_smul
    (hk.fun_add (hasTemperateGrowth_comp_neg_snd hk))

/-- `(I − S)/2` of a kernel of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_kernelOddPart {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) : (kernelOddPart k).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (1 / 2 : ℝ)).fun_smul
    (hk.fun_sub (hasTemperateGrowth_comp_neg_snd hk))

/-- **`(I + S)/2` on the kernel is `(I + S)/2` on the kernel integral**: the integral against
`k(x, −ξ)` is the reflected integral. -/
theorem kernelIntegralSmooth_kernelEvenPart {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) (f : CliffordSchwartz m) :
    kernelIntegralSmooth (hasTemperateGrowth_kernelEvenPart hk) f =
      smoothEvenPart m (kernelIntegralSmooth hk f) := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  have i1 := integrable_kernel (cliffordCoordMulR m) hk f ξ
  have i2 := integrable_kernel (cliffordCoordMulR m) hk f (-ξ)
  change ∫ x, cliffordCoordMulR m (kernelEvenPart k (x, ξ)) (f x) =
    (1 / 2 : ℂ) • ((∫ x, cliffordCoordMulR m (k (x, ξ)) (f x)) +
      ∫ x, cliffordCoordMulR m (k (x, -ξ)) (f x))
  simp only [kernelEvenPart, map_add, map_smul, add_apply, smul_apply]
  rw [integral_smul, integral_add i1 i2, ← Complex.coe_smul]
  norm_num

/-- **`(I − S)/2` on the kernel is `(I − S)/2` on the kernel integral**. -/
theorem kernelIntegralSmooth_kernelOddPart {k : E × E → CliffordCoordVec m}
    (hk : k.HasTemperateGrowth) (f : CliffordSchwartz m) :
    kernelIntegralSmooth (hasTemperateGrowth_kernelOddPart hk) f =
      smoothOddPart m (kernelIntegralSmooth hk f) := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  have i1 := integrable_kernel (cliffordCoordMulR m) hk f ξ
  have i2 := integrable_kernel (cliffordCoordMulR m) hk f (-ξ)
  change ∫ x, cliffordCoordMulR m (kernelOddPart k (x, ξ)) (f x) =
    (1 / 2 : ℂ) • ((∫ x, cliffordCoordMulR m (k (x, ξ)) (f x)) -
      ∫ x, cliffordCoordMulR m (k (x, -ξ)) (f x))
  simp only [kernelOddPart, map_sub, map_smul, sub_apply, smul_apply]
  rw [integral_smul, integral_sub i1 i2, ← Complex.coe_smul]
  norm_num

/-- `𝓕_bes f = (2π)^{−m/2} ∫ J(x ∧ ξ) f(x) dx` as a kernel integral. -/
theorem fourierBesselC_eq_kernelIntegralSmooth (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    fourierBesselC hm f = ((fourierBesselConst m : ℝ) : ℂ) •
      kernelIntegralSmooth (hasTemperateGrowth_fourierBesselKernel hm) f :=
  cliffordSmoothFun.ext fun ξ => by
    rw [fourierBesselC_apply, fourierBessel_eq_kernelIntegral, cliffordSmoothFun.smul_apply,
      Complex.coe_smul]
    rfl

/-- **The integral transform with the kernel (10) through `𝓕_bes`**: for a Schwartz function,
`(2π)^{−m/2} ∫ K_σ(x, ξ) f(x) dx = c_m {Q(−Γ) (I+S)/2 − σ Q(−Γ + 1) (I−S)/2} 𝓕_bes[f](ξ)`. -/
theorem evenCliffordFourierIntegral_eq (hm : 2 ≤ m) (σ : ℝ) (f : CliffordSchwartz m) :
    evenCliffordFourierIntegral m σ f = ⇑(((evenDimConstant m : ℝ) : ℂ) •
      (smoothOddShift m (m / 2 - 1) 0 (smoothEvenPart m (fourierBesselC hm f)) -
        (σ : ℂ) • smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f)))) := by
  have hJ := hasTemperateGrowth_fourierBesselKernel (m := m) hm
  have h0 := hasTemperateGrowth_kernelOddShift (m / 2 - 1) 0 (hasTemperateGrowth_kernelEvenPart hJ)
  have h1 := hasTemperateGrowth_kernelOddShift (m / 2 - 1) 1 (hasTemperateGrowth_kernelOddPart hJ)
  have e0 :=
    kernelIntegralSmooth_kernelOddShift (m / 2 - 1) 0 (hasTemperateGrowth_kernelEvenPart hJ) f
  have e1 :=
    kernelIntegralSmooth_kernelOddShift (m / 2 - 1) 1 (hasTemperateGrowth_kernelOddPart hJ) f
  rw [kernelIntegralSmooth_kernelEvenPart hJ] at e0
  rw [kernelIntegralSmooth_kernelOddPart hJ] at e1
  funext ξ
  rw [fourierBesselC_eq_kernelIntegralSmooth hm, map_smul, map_smul, map_smul, map_smul, ← e0, ← e1]
  have i0 := integrable_kernel (cliffordCoordMulR m) h0 f ξ
  have i1 : Integrable fun x => σ • cliffordCoordMulR m
      (kernelOddShift (m / 2 - 1) 1 (kernelOddPart (fourierBesselKernel m)) (x, ξ)) (f x) :=
    (integrable_kernel (cliffordCoordMulR m) h1 f ξ).fun_smul σ
  simp only [cliffordSmoothFun.smul_apply, cliffordSmoothFun.sub_apply, coe_kernelIntegralSmooth,
    kernelIntegral, evenCliffordFourierIntegral, evenCliffordFourierKernel,
    ← cliffordCoordMulR_apply, map_smul, map_sub, smul_apply, sub_apply]
  rw [integral_smul, integral_sub i0 i1, integral_smul]
  simp only [Complex.coe_smul]
  module

/-! ## §5: the operators on the Clifford–Hermite functions -/

/-- **`Q(−Γ + c) g = Q(c − γ) g`** for an eigenfunction `Γg = γg`. -/
theorem smoothOddShift_of_gamma_eq {g : cliffordSmoothFun m} {γ : ℝ}
    (h : (smoothDiracWeylC m).gamma g = (γ : ℂ) • g) (n : ℕ) (c : ℝ) :
    smoothOddShift m n c g = ((oddShiftProduct n (c - γ) : ℝ) : ℂ) • g := by
  induction n with
  | zero => simp [smoothOddShift]
  | succ n ih =>
    rw [smoothOddShift, Module.End.mul_apply, ih, map_smul, LinearMap.add_apply,
      LinearMap.neg_apply, h, LinearMap.smul_apply, Module.End.one_apply, oddShiftProduct_succ]
    push_cast
    module

/-- `Γ φ_{s,P} = γ_{s,k} φ_{s,P}` on the smooth side. -/
theorem gamma_toSmoothC_cliffordHermiteFunction {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    (smoothDiracWeylC m).gamma (toSmoothC (cliffordHermiteFunction m s P)) =
      (cliffordHermiteGammaEigenvalue m k s : ℂ) • toSmoothC (cliffordHermiteFunction m s P) := by
  rw [← toSmoothC_gamma, gamma_cliffordHermiteFunction_of_mem hP, map_smul]

/-- **`Q(−Γ + c) φ_{s,P} = Q(c − γ_{s,k}) φ_{s,P}`**. -/
theorem smoothOddShift_cliffordHermiteFunction (n : ℕ) (c : ℝ) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    smoothOddShift m n c (toSmoothC (cliffordHermiteFunction m s P)) =
      ((oddShiftProduct n (c - cliffordHermiteGammaEigenvalue m k s) : ℝ) : ℂ) •
        toSmoothC (cliffordHermiteFunction m s P) :=
  smoothOddShift_of_gamma_eq (gamma_toSmoothC_cliffordHermiteFunction hP) n c

/-- `S φ_{s,P} = (−1)^{s+k} φ_{s,P}` on the smooth side. -/
theorem smoothReflectC_cliffordHermiteFunction {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    smoothReflectC (toSmoothC (cliffordHermiteFunction m s P)) =
      ((-1 : ℂ) ^ (s + k)) • toSmoothC (cliffordHermiteFunction m s P) := by
  rw [← toSmoothC_schwartzReflect,
    schwartzReflect_cliffordHermiteFunction ((mem_homogeneousMonogenicSubmodule P).1 hP).1,
    map_smul]

/-- `(I + S)/2 g = g` for an even `g`. -/
theorem smoothEvenPart_of_reflect_eq {g : cliffordSmoothFun m} (h : smoothReflectC g = g) :
    smoothEvenPart m g = g := by
  rw [smoothEvenPart, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, h]
  module

/-- `(I − S)/2 g = 0` for an even `g`. -/
theorem smoothOddPart_of_reflect_eq {g : cliffordSmoothFun m} (h : smoothReflectC g = g) :
    smoothOddPart m g = 0 := by
  rw [smoothOddPart, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, h, sub_self,
    smul_zero]

/-- `(I + S)/2 g = 0` for an odd `g`. -/
theorem smoothEvenPart_of_reflect_eq_neg {g : cliffordSmoothFun m} (h : smoothReflectC g = -g) :
    smoothEvenPart m g = 0 := by
  rw [smoothEvenPart, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, h,
    add_neg_cancel, smul_zero]

/-- `(I − S)/2 g = g` for an odd `g`. -/
theorem smoothOddPart_of_reflect_eq_neg {g : cliffordSmoothFun m} (h : smoothReflectC g = -g) :
    smoothOddPart m g = g := by
  rw [smoothOddPart, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, h]
  module

/-- `S φ_{s,P} = φ_{s,P}` when `s + k` is even. -/
theorem smoothReflectC_cliffordHermiteFunction_of_even {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (h : Even (s + k)) :
    smoothReflectC (toSmoothC (cliffordHermiteFunction m s P)) =
      toSmoothC (cliffordHermiteFunction m s P) := by
  rw [smoothReflectC_cliffordHermiteFunction hP, h.neg_one_pow, one_smul]

/-- `S φ_{s,P} = −φ_{s,P}` when `s + k` is odd. -/
theorem smoothReflectC_cliffordHermiteFunction_of_odd {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (h : Odd (s + k)) :
    smoothReflectC (toSmoothC (cliffordHermiteFunction m s P)) =
      -toSmoothC (cliffordHermiteFunction m s P) := by
  rw [smoothReflectC_cliffordHermiteFunction hP, h.neg_one_pow]
  exact neg_one_smul ℂ (toSmoothC (cliffordHermiteFunction m s P))

/-- **The right-hand side of (8)–(9)**:
`c_m {Q(−Γ) (I+S)/2 − σ Q(−Γ + 1) (I−S)/2} 𝓕_bes`, `Q` with `m/2 − 1` factors. -/
def evenCliffordFourierBessel (hm : 2 ≤ m) (σ : ℝ) : CliffordSchwartz m →ₗ[ℂ] cliffordSmoothFun m :=
  (((evenDimConstant m : ℝ) : ℂ) • (smoothOddShift m (m / 2 - 1) 0 * smoothEvenPart m -
    (σ : ℂ) • (smoothOddShift m (m / 2 - 1) 1 * smoothOddPart m))) ∘ₗ fourierBesselC hm

/-- The values of `evenCliffordFourierBessel`. -/
theorem evenCliffordFourierBessel_apply (hm : 2 ≤ m) (σ : ℝ) (f : CliffordSchwartz m) :
    evenCliffordFourierBessel hm σ f = ((evenDimConstant m : ℝ) : ℂ) •
      (smoothOddShift m (m / 2 - 1) 0 (smoothEvenPart m (fourierBesselC hm f)) -
        (σ : ℂ) • smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f))) :=
  rfl

/-- **§5 for `s + k` even**: `c_m Q(−Γ)(I+S)/2 𝓕_bes φ_{s,P} = c_m μ_{s,k} Q(−γ_{s,k}) φ_{s,P}`. -/
theorem evenCliffordFourierBessel_cliffordHermiteFunction_of_even (hm : 2 ≤ m) (σ : ℝ)
    {s k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (h : Even (s + k)) :
    evenCliffordFourierBessel hm σ (cliffordHermiteFunction m s P) =
      ((evenDimConstant m * fourierBesselEigen m s k *
        oddShiftProduct (m / 2 - 1) (0 - cliffordHermiteGammaEigenvalue m k s) : ℝ) : ℂ) •
        toSmoothC (cliffordHermiteFunction m s P) := by
  rw [evenCliffordFourierBessel_apply, fourierBesselC_cliffordHermiteFunction hm hP]
  simp only [map_smul,
    smoothEvenPart_of_reflect_eq (smoothReflectC_cliffordHermiteFunction_of_even hP h),
    smoothOddPart_of_reflect_eq (smoothReflectC_cliffordHermiteFunction_of_even hP h),
    smoothOddShift_cliffordHermiteFunction _ _ hP, smul_zero, map_zero, sub_zero, smul_smul]
  congr 1
  push_cast
  ring

/-- **§5 for `s + k` odd**:
`−σ c_m Q(−Γ + 1)(I−S)/2 𝓕_bes φ_{s,P} = −σ c_m μ_{s,k} Q(1 − γ_{s,k}) φ_{s,P}`. -/
theorem evenCliffordFourierBessel_cliffordHermiteFunction_of_odd (hm : 2 ≤ m) (σ : ℝ)
    {s k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (h : Odd (s + k)) :
    evenCliffordFourierBessel hm σ (cliffordHermiteFunction m s P) =
      ((-σ * (evenDimConstant m * fourierBesselEigen m s k *
        oddShiftProduct (m / 2 - 1) (1 - cliffordHermiteGammaEigenvalue m k s)) : ℝ) : ℂ) •
        toSmoothC (cliffordHermiteFunction m s P) := by
  rw [evenCliffordFourierBessel_apply, fourierBesselC_cliffordHermiteFunction hm hP]
  simp only [map_smul,
    smoothEvenPart_of_reflect_eq_neg (smoothReflectC_cliffordHermiteFunction_of_odd hP h),
    smoothOddPart_of_reflect_eq_neg (smoothReflectC_cliffordHermiteFunction_of_odd hP h),
    smoothOddShift_cliffordHermiteFunction _ _ hP, smul_zero, map_zero, zero_sub,
    smul_smul, ← neg_smul]
  congr 1
  push_cast
  ring

/-! ## The scalar identity: `c_m μ_{s,k} Q(·)` is the eigenvalue of `𝓕_{𝓗^σ}` -/

/-- **`μ_{2q} = 1/(c_m Q(2q))`** for even `m ≥ 2`. -/
theorem evenDimConstant_mul_fourierBesselEigenBase_even (hme : Even m) (hm : 2 ≤ m) (q : ℕ) :
    evenDimConstant m * fourierBesselEigenBase m (2 * q) *
      oddShiftProduct (m / 2 - 1) (2 * q : ℝ) = 1 := by
  have h1 := eigenvalue_pochhammer_even hm q
  have h2 := eigenvalue_even_even hme hm (k := 2 * q) (even_two_mul q)
  rw [Nat.mul_div_cancel_left q two_pos] at h2
  push_cast at h2
  rw [h2, ← fourierBesselEigenBase_even, ← inv_evenDimConstant] at h1
  rw [← h1]
  have hc := (evenDimConstant_pos hm).ne'
  have hq := q.cast_nonneg (α := ℝ)
  have hQ := (oddShiftProduct_pos (m / 2 - 1) (k := 2 * q) (by linarith)).ne'
  field_simp

/-- **`μ_{2q+1} = −1/(c_m Q(2q + 2))`** for even `m ≥ 2`. -/
theorem evenDimConstant_mul_fourierBesselEigenBase_odd (hme : Even m) (hm : 2 ≤ m) (q : ℕ) :
    evenDimConstant m * fourierBesselEigenBase m (2 * q + 1) *
      oddShiftProduct (m / 2 - 1) (2 * q + 1 + 1 : ℝ) = -1 := by
  have h1 := eigenvalue_pochhammer_odd hm q
  have h2 := eigenvalue_even_odd hme hm (k := 2 * q + 1) (odd_two_mul_add_one q)
  rw [show (2 * q + 1 - 1) / 2 = q by omega] at h2
  push_cast at h2
  rw [h2, ← fourierBesselEigenBase_odd, ← inv_evenDimConstant] at h1
  rw [← h1]
  have hc := (evenDimConstant_pos hm).ne'
  have hq := q.cast_nonneg (α := ℝ)
  have hQ := (oddShiftProduct_pos (m / 2 - 1) (k := 2 * q + 1 + 1) (by linarith)).ne'
  field_simp

/-- **The scalar identity for `s + k` even** [BDeSS10, §5, pp. 723–725]: for even `m ≥ 2` and
`σ = ±1`, `c_m μ_{s,k} Q(−γ_{s,k})` is the eigenvalue of `𝓕_{𝓗^σ}` on `φ_{s,P}`. -/
theorem evenCliffordFourierEigen_eq_of_even (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s k : ℕ} (h : Even (s + k)) :
    evenCliffordFourierEigen m σ s k =
      ((evenDimConstant m * fourierBesselEigen m s k *
        oddShiftProduct (m / 2 - 1) (0 - cliffordHermiteGammaEigenvalue m k s) : ℝ) : ℂ) := by
  obtain ⟨n, hn⟩ : ∃ n, m = 2 * n + 2 := ⟨m / 2 - 1, exists_eq_two_mul_add_two hme hm⟩
  have hmR : (m : ℝ) = 2 * n + 2 := by rw [hn]; push_cast; ring
  have hn' : m / 2 - 1 = n := by omega
  have hm2 : m / 2 = n + 1 := by omega
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · have key := evenDimConstant_mul_fourierBesselEigenBase_even hme hm q
    rw [hn'] at key
    have hR : evenDimConstant m * fourierBesselEigen m (2 * p) (2 * q) *
        oddShiftProduct n (0 - cliffordHermiteGammaEigenvalue m (2 * q) (2 * p)) = (-1) ^ p := by
      rw [fourierBesselEigen, fourierBesselSign_two_mul]
      simp only [cliffordHermiteGammaEigenvalue, even_two_mul, ite_true]
      push_cast
      rw [show (0 : ℝ) - -(2 * q) = 2 * q by ring]
      linear_combination (-1 : ℝ) ^ p * key
    rw [hn', hR]
    rcases hσ with rfl | rfl
    · rw [evenCliffordFourierEigen_one_two_mul]
      push_cast
      ring
    · rw [evenCliffordFourierEigen_neg_one_two_mul, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      push_cast
      ring
  · exfalso
    obtain ⟨r, hr⟩ := h
    omega
  · exfalso
    obtain ⟨r, hr⟩ := h
    omega
  · have key := evenDimConstant_mul_fourierBesselEigenBase_odd hme hm q
    rw [hn'] at key
    have ho : ¬Even (2 * p + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one p)
    have hQ : oddShiftProduct n (0 - ((m : ℝ) - 1 + (2 * q + 1))) =
        (-1) ^ n * oddShiftProduct n (2 * q + 1 + 1) := by
      rw [← oddShiftProduct_reflect_succ]
      congr 1
      rw [hmR]
      ring
    have hR : evenDimConstant m * fourierBesselEigen m (2 * p + 1) (2 * q + 1) *
        oddShiftProduct n (0 - cliffordHermiteGammaEigenvalue m (2 * q + 1) (2 * p + 1)) =
          (-1) ^ (p + n) := by
      rw [fourierBesselEigen, fourierBesselSign_two_mul_add_one_of_odd p (odd_two_mul_add_one q)]
      simp only [cliffordHermiteGammaEigenvalue, ho, ite_false]
      push_cast
      rw [hQ]
      linear_combination (-1 : ℝ) ^ (p + 1) * (-1) ^ n * key
    rw [hn', hR]
    rcases hσ with rfl | rfl
    · rw [evenCliffordFourierEigen_one_two_mul_add_one, complex_neg_I_pow_of_even hme, hm2,
        show p + (2 * q + 1) = p + 1 + 2 * q by ring, pow_add _ (p + 1), pow_mul, neg_one_sq,
        one_pow, mul_one]
      push_cast
      ring
    · rw [evenCliffordFourierEigen_neg_one_two_mul_add_one, complex_I_pow_of_even hme, hm2]
      push_cast
      ring

/-- **The scalar identity for `s + k` odd** [BDeSS10, §5, pp. 723–725]: for even `m ≥ 2` and
`σ = ±1`, `−σ c_m μ_{s,k} Q(1 − γ_{s,k})` is the eigenvalue of `𝓕_{𝓗^σ}` on `φ_{s,P}`. -/
theorem evenCliffordFourierEigen_eq_of_odd (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s k : ℕ} (h : Odd (s + k)) :
    evenCliffordFourierEigen m σ s k =
      ((-σ * (evenDimConstant m * fourierBesselEigen m s k *
        oddShiftProduct (m / 2 - 1) (1 - cliffordHermiteGammaEigenvalue m k s)) : ℝ) : ℂ) := by
  obtain ⟨n, hn⟩ : ∃ n, m = 2 * n + 2 := ⟨m / 2 - 1, exists_eq_two_mul_add_two hme hm⟩
  have hmR : (m : ℝ) = 2 * n + 2 := by rw [hn]; push_cast; ring
  have hn' : m / 2 - 1 = n := by omega
  have hm2 : m / 2 = n + 1 := by omega
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · exfalso
    obtain ⟨r, hr⟩ := h
    omega
  · have key := evenDimConstant_mul_fourierBesselEigenBase_odd hme hm q
    rw [hn'] at key
    have hR : evenDimConstant m * fourierBesselEigen m (2 * p) (2 * q + 1) *
        oddShiftProduct n (1 - cliffordHermiteGammaEigenvalue m (2 * q + 1) (2 * p)) =
          -(-1) ^ p := by
      rw [fourierBesselEigen, fourierBesselSign_two_mul]
      simp only [cliffordHermiteGammaEigenvalue, even_two_mul, ite_true]
      push_cast
      rw [show (1 : ℝ) - -(2 * q + 1) = 2 * q + 1 + 1 by ring]
      linear_combination (-1 : ℝ) ^ p * key
    rw [hn', hR]
    rcases hσ with rfl | rfl
    · rw [evenCliffordFourierEigen_one_two_mul]
      push_cast
      ring
    · rw [evenCliffordFourierEigen_neg_one_two_mul, pow_add, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul]
      push_cast
      ring
  · have key := evenDimConstant_mul_fourierBesselEigenBase_even hme hm q
    rw [hn'] at key
    have ho : ¬Even (2 * p + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one p)
    have hQ : oddShiftProduct n (1 - ((m : ℝ) - 1 + 2 * q)) =
        (-1) ^ n * oddShiftProduct n (2 * q) := by
      rw [← oddShiftProduct_reflect]
      congr 1
      rw [hmR]
      ring
    have hR : evenDimConstant m * fourierBesselEigen m (2 * p + 1) (2 * q) *
        oddShiftProduct n (1 - cliffordHermiteGammaEigenvalue m (2 * q) (2 * p + 1)) =
          (-1) ^ (p + n) := by
      rw [fourierBesselEigen, fourierBesselSign_two_mul_add_one_of_even p (even_two_mul q)]
      simp only [cliffordHermiteGammaEigenvalue, ho, ite_false]
      push_cast
      rw [hQ]
      linear_combination (-1 : ℝ) ^ p * (-1) ^ n * key
    rw [hn', hR]
    rcases hσ with rfl | rfl
    · rw [evenCliffordFourierEigen_one_two_mul_add_one, complex_neg_I_pow_of_even hme, hm2,
        pow_add (-1 : ℂ) p, pow_mul, neg_one_sq, one_pow, mul_one]
      push_cast
      ring
    · rw [evenCliffordFourierEigen_neg_one_two_mul_add_one, complex_I_pow_of_even hme, hm2]
      push_cast
      ring
  · exfalso
    obtain ⟨r, hr⟩ := h
    omega

/-! ## (8) and (9) on `𝒟` -/

/-- **§5, the four cases** [BDeSS10, §§5.1–5.4, pp. 723–725]: for even `m ≥ 2` and `σ = ±1`,
`𝓕_{𝓗^σ} φ_{s,P} = c_m {Q(−Γ) (I+S)/2 − σ Q(−Γ + 1) (I−S)/2} 𝓕_bes φ_{s,P}`. -/
theorem toSmoothC_evenCliffordFourierSeries_cliffordHermiteFunction (hme : Even m) (hm : 2 ≤ m)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    toSmoothC (evenCliffordFourierSeries m σ (cliffordHermiteFunction m s P)) =
      evenCliffordFourierBessel hm σ (cliffordHermiteFunction m s P) := by
  rw [evenCliffordFourierSeries_cliffordHermiteFunction σ hP, map_smul]
  rcases Nat.even_or_odd (s + k) with h | h
  · rw [evenCliffordFourierBessel_cliffordHermiteFunction_of_even hm σ hP h,
      evenCliffordFourierEigen_eq_of_even hme hm hσ h]
  · rw [evenCliffordFourierBessel_cliffordHermiteFunction_of_odd hm σ hP h,
      evenCliffordFourierEigen_eq_of_odd hme hm hσ h]

/-- **§§5.1, 5.4**: for `s + k` even, `𝓕_{𝓗^σ} φ_{s,P} = c_m Q(−Γ) 𝓕_bes φ_{s,P}`. -/
theorem toSmoothC_evenCliffordFourierSeries_of_even (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (h : Even (s + k)) :
    toSmoothC (evenCliffordFourierSeries m σ (cliffordHermiteFunction m s P)) =
      ((evenDimConstant m : ℝ) : ℂ) •
        smoothOddShift m (m / 2 - 1) 0 (fourierBesselC hm (cliffordHermiteFunction m s P)) := by
  rw [toSmoothC_evenCliffordFourierSeries_cliffordHermiteFunction hme hm hσ hP,
    evenCliffordFourierBessel_cliffordHermiteFunction_of_even hm σ hP h,
    fourierBesselC_cliffordHermiteFunction hm hP, map_smul,
    smoothOddShift_cliffordHermiteFunction _ _ hP, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **§§5.2, 5.3**: for `s + k` odd, `𝓕_{𝓗^σ} φ_{s,P} = −σ c_m Q(−Γ + 1) 𝓕_bes φ_{s,P}`. -/
theorem toSmoothC_evenCliffordFourierSeries_of_odd (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (h : Odd (s + k)) :
    toSmoothC (evenCliffordFourierSeries m σ (cliffordHermiteFunction m s P)) =
      ((-σ * evenDimConstant m : ℝ) : ℂ) •
        smoothOddShift m (m / 2 - 1) 1 (fourierBesselC hm (cliffordHermiteFunction m s P)) := by
  rw [toSmoothC_evenCliffordFourierSeries_cliffordHermiteFunction hme hm hσ hP,
    evenCliffordFourierBessel_cliffordHermiteFunction_of_odd hm σ hP h,
    fourierBesselC_cliffordHermiteFunction hm hP, map_smul,
    smoothOddShift_cliffordHermiteFunction _ _ hP, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **(8) and (9) on `𝒟`**: for even `m ≥ 2`, `σ = ±1` and `f ∈ 𝒟`,
`𝓕_{𝓗^σ}[f] = c_m {Q(−Γ) (I+S)/2 − σ Q(−Γ + 1) (I−S)/2} 𝓕_bes[f]`. -/
theorem toSmoothC_evenCliffordFourierSeries (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    toSmoothC (evenCliffordFourierSeries m σ f) = evenCliffordFourierBessel hm σ f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, k, P, hP, rfl⟩ := hx
    exact toSmoothC_evenCliffordFourierSeries_cliffordHermiteFunction hme hm hσ hP
  | zero => rw [evenCliffordFourierSeries_zero, map_zero, map_zero]
  | add x y hx hy ihx ihy =>
    rw [evenCliffordFourierSeries_add σ hx hy, map_add, map_add, ihx, ihy]
  | smul a x hx ihx => rw [evenCliffordFourierSeries_smul σ a hx, map_smul, map_smul, ihx]

/-- **(8)**: `𝓕_{𝓗^+}[f] = c_m {Q(−Γ) (I+S)/2 − Q(−Γ + 1) (I−S)/2} 𝓕_bes[f]` on `𝒟`. -/
theorem toSmoothC_evenCliffordFourierSeries_one (hme : Even m) (hm : 2 ≤ m)
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    toSmoothC (evenCliffordFourierSeries m 1 f) = ((evenDimConstant m : ℝ) : ℂ) •
      (smoothOddShift m (m / 2 - 1) 0 (smoothEvenPart m (fourierBesselC hm f)) -
        smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f))) := by
  rw [toSmoothC_evenCliffordFourierSeries hme hm (Or.inl rfl) hf, evenCliffordFourierBessel_apply,
    Complex.ofReal_one, one_smul]

/-- **(9)**: `𝓕_{𝓗^−}[f] = c_m {Q(−Γ) (I+S)/2 + Q(−Γ + 1) (I−S)/2} 𝓕_bes[f]` on `𝒟`. -/
theorem toSmoothC_evenCliffordFourierSeries_neg_one (hme : Even m) (hm : 2 ≤ m)
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    toSmoothC (evenCliffordFourierSeries m (-1) f) = ((evenDimConstant m : ℝ) : ℂ) •
      (smoothOddShift m (m / 2 - 1) 0 (smoothEvenPart m (fourierBesselC hm f)) +
        smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f))) := by
  rw [toSmoothC_evenCliffordFourierSeries hme hm (Or.inr rfl) hf, evenCliffordFourierBessel_apply,
    Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_smul ℂ (smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f))),
    sub_neg_eq_add]

/-! ## Theorem 1 -/

/-- **[BDeSS10, §6, Theorem 1, p. 726]**: for even `m ≥ 2` and `σ = ±1`, on `𝒟` the
Clifford–Fourier transform `𝓕_{𝓗^σ} = exp(−iπ/2 (𝓗 + σΓ))` is the integral transform
`(2π)^{−m/2} ∫ K_σ(x, ξ) f(x) dx` with the kernel (10). -/
theorem evenCliffordFourierSeries_apply_eq_integral (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) (ξ : E) :
    evenCliffordFourierSeries m σ f ξ = evenCliffordFourierIntegral m σ f ξ := by
  rw [← toSmoothC_apply, toSmoothC_evenCliffordFourierSeries hme hm hσ hf,
    evenCliffordFourierIntegral_eq hm, evenCliffordFourierBessel_apply]

/-- **[BDeSS10, §6, Theorem 1, p. 726], the `L²` form**: for even `m ≥ 2`, `σ = ±1` and `f ∈ 𝒟`,
`𝓕_{𝓗^σ}[f]` is the Schwartz function `ξ ↦ (2π)^{−m/2} ∫ K_σ(x, ξ) f(x) dx`. -/
theorem evenCliffordFourierL2_toLp_eq_integral (hme : Even m) (hm : 2 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    ∃ ψ : CliffordSchwartz m, (ψ : E → CliffordCoordVec m) = evenCliffordFourierIntegral m σ f ∧
      evenCliffordFourierL2 (two_pos.trans_le hm) σ (f.toLp 2) = ψ.toLp 2 :=
  ⟨evenCliffordFourierSeries m σ f,
    funext (evenCliffordFourierSeries_apply_eq_integral hme hm hσ hf),
    (toLp_evenCliffordFourierSeries _ σ hf).symm⟩

/-! ## The Fourier–Bessel spectrum in the paper's Gamma form -/

/-- `k` even: `μ_k = (−1)^{k/2} √π Γ((m−1)/2) / (Γ((−k+1)/2) Γ((k+m−1)/2))`. -/
theorem fourierBesselEigenBase_eq_of_even (hm : 2 ≤ m) {k : ℕ} (hk : Even k) :
    fourierBesselEigenBase m k = (-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
      (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) := by
  obtain ⟨j, rfl⟩ := hk
  have h := eigenvalue_pochhammer_even hm j
  rw [show j + j = 2 * j by ring, fourierBesselEigenBase_even, ← h,
    Nat.mul_div_cancel_left j two_pos]
  push_cast
  ring_nf

/-- `k` odd: `μ_k = (−1)^{(k−1)/2} √π Γ((m−1)/2) / (Γ(−k/2) Γ((k+m)/2))`. -/
theorem fourierBesselEigenBase_eq_of_odd (hm : 2 ≤ m) {k : ℕ} (hk : Odd k) :
    fourierBesselEigenBase m k = (-1) ^ ((k - 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
      (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) := by
  obtain ⟨j, rfl⟩ := hk
  have h := eigenvalue_pochhammer_odd hm j
  rw [fourierBesselEigenBase_odd, ← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left j two_pos]
  push_cast
  ring_nf

/-- `k` odd: `−μ_k = (−1)^{(k+1)/2} √π Γ((m−1)/2) / (Γ(−k/2) Γ((k+m)/2))`. -/
theorem neg_fourierBesselEigenBase_eq_of_odd (hm : 2 ≤ m) {k : ℕ} (hk : Odd k) :
    -fourierBesselEigenBase m k = (-1) ^ ((k + 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
      (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) := by
  rw [fourierBesselEigenBase_eq_of_odd hm hk]
  obtain ⟨j, rfl⟩ := hk
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left j two_pos,
    show (2 * j + 1 + 1) / 2 = j + 1 by omega, pow_succ]
  ring

/-- **[BDeSS10, §4, p. 722]**, `k` even, `s = 2p`:
`𝓕_bes[H_{2p,k} P_k e^{−|x|²/2}] = (−1)^{k/2} √π Γ((m−1)/2)/(Γ((−k+1)/2) Γ((k+m−1)/2)) (−1)^p
H_{2p,k} P_k e^{−|ξ|²/2}`. -/
theorem fourierBesselC_two_mul_of_even (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Even k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p) P) =
      (((-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) * (-1) ^ p : ℝ) :
          ℂ) • toSmoothC (cliffordHermiteFunction m (2 * p) P) := by
  rw [← fourierBesselEigenBase_eq_of_even hm hk]
  exact fourierBesselC_cliffordHermiteFunction_even_even hm hP hk p

/-- **[BDeSS10, §4, p. 722]**, `k` even, `s = 2p + 1`: the same eigenvalue. -/
theorem fourierBesselC_two_mul_add_one_of_even (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Even k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p + 1) P) =
      (((-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) * (-1) ^ p : ℝ) :
          ℂ) • toSmoothC (cliffordHermiteFunction m (2 * p + 1) P) := by
  rw [← fourierBesselEigenBase_eq_of_even hm hk]
  exact fourierBesselC_cliffordHermiteFunction_even_odd hm hP hk p

/-- **[BDeSS10, §4, p. 722]**, `k` odd, `s = 2p`:
`(−1)^{(k−1)/2} √π Γ((m−1)/2)/(Γ(−k/2) Γ((k+m)/2)) (−1)^p`. -/
theorem fourierBesselC_two_mul_of_odd (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Odd k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p) P) =
      (((-1) ^ ((k - 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) * (-1) ^ p : ℝ) : ℂ) •
          toSmoothC (cliffordHermiteFunction m (2 * p) P) := by
  rw [← fourierBesselEigenBase_eq_of_odd hm hk]
  exact fourierBesselC_cliffordHermiteFunction_odd_even hm hP hk p

/-- **[BDeSS10, §4, p. 722]**, `k` odd, `s = 2p + 1`:
`(−1)^{(k+1)/2} √π Γ((m−1)/2)/(Γ(−k/2) Γ((k+m)/2)) (−1)^p`. -/
theorem fourierBesselC_two_mul_add_one_of_odd (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Odd k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p + 1) P) =
      (((-1) ^ ((k + 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) * (-1) ^ p : ℝ) : ℂ) •
          toSmoothC (cliffordHermiteFunction m (2 * p + 1) P) := by
  rw [← neg_fourierBesselEigenBase_eq_of_odd hm hk, fourierBesselC_cliffordHermiteFunction_odd_odd
    hm hP hk p, pow_succ]
  congr 2
  ring

/-- **The even and odd parts** `f = ½(I + S) f + ½(I − S) f` on smooth functions. -/
theorem smoothEvenPart_add_smoothOddPart (g : cliffordSmoothFun m) :
    smoothEvenPart m g + smoothOddPart m g = g := by
  simp only [smoothEvenPart, smoothOddPart, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Module.End.one_apply, ← smul_add]
  rw [add_add_sub_cancel, ← two_smul ℂ g, smul_smul]
  norm_num
/-! ## §5.5: the even and odd halves of (8)–(9) -/

theorem schwartzReflect_schwartzReflect (f : CliffordSchwartz m) :
    schwartzReflect m (schwartzReflect m f) = f :=
  SchwartzMap.ext fun x => by rw [schwartzReflect_apply, schwartzReflect_apply, neg_neg]

/-- `𝒟` is invariant under the antipodal map. -/
theorem schwartzReflect_mem_cliffordHermiteSpan {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) : schwartzReflect m f ∈ cliffordHermiteSpan m :=
  map_mem_cliffordHermiteSpan (L := (schwartzReflect m).toLinearMap) (fun s k P hP => by
    change schwartzReflect m (cliffordHermiteFunction m s P) ∈ _
    rw [schwartzReflect_cliffordHermiteFunction ((mem_homogeneousMonogenicSubmodule _).1 hP).1]
    exact Submodule.smul_mem _ _ (cliffordHermiteFunction_mem_span hP)) hf

/-- The even part `f^e = ½(I + S) f` of a Schwartz function. -/
def schwartzEvenPart (f : CliffordSchwartz m) : CliffordSchwartz m :=
  (1 / 2 : ℂ) • (f + schwartzReflect m f)

/-- The odd part `f^o = ½(I − S) f` of a Schwartz function. -/
def schwartzOddPart (f : CliffordSchwartz m) : CliffordSchwartz m :=
  (1 / 2 : ℂ) • (f - schwartzReflect m f)

theorem schwartzEvenPart_add_schwartzOddPart (f : CliffordSchwartz m) :
    schwartzEvenPart f + schwartzOddPart f = f := by
  rw [schwartzEvenPart, schwartzOddPart, ← smul_add, add_add_sub_cancel, ← two_smul ℂ f,
    smul_smul]
  norm_num

theorem schwartzEvenPart_mem {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    schwartzEvenPart f ∈ cliffordHermiteSpan m :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ hf (schwartzReflect_mem_cliffordHermiteSpan hf))

theorem schwartzOddPart_mem {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    schwartzOddPart f ∈ cliffordHermiteSpan m :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ hf (schwartzReflect_mem_cliffordHermiteSpan hf))

/-- `𝓕_bes ½(I ± S) = ½(I ± S) 𝓕_bes`. -/
theorem fourierBesselC_schwartzEvenPart (hm : 2 ≤ m) (f : CliffordSchwartz m) :
    fourierBesselC hm (schwartzEvenPart f) = smoothEvenPart m (fourierBesselC hm f) ∧
      fourierBesselC hm (schwartzOddPart f) = smoothOddPart m (fourierBesselC hm f) := by
  constructor <;>
  simp only [schwartzEvenPart, schwartzOddPart, smoothEvenPart, smoothOddPart, map_smul, map_add,
    map_sub, fourierBesselC_reflect, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Module.End.one_apply]

theorem smoothOddPart_smoothEvenPart (g : cliffordSmoothFun m) :
    smoothOddPart m (smoothEvenPart m g) = 0 ∧ smoothEvenPart m (smoothEvenPart m g) =
      smoothEvenPart m g ∧ smoothEvenPart m (smoothOddPart m g) = 0 ∧
        smoothOddPart m (smoothOddPart m g) = smoothOddPart m g := by
  have hS := smoothReflectC_smoothReflectC g
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine cliffordSmoothFun.ext fun ξ => ?_
    simp only [smoothEvenPart, smoothOddPart, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, Module.End.one_apply, map_smul, map_add, map_sub, hS,
      cliffordSmoothFun.smul_apply, cliffordSmoothFun.add_apply, cliffordSmoothFun.sub_apply,
      cliffordSmoothFun.zero_apply]
    module

/-- **[BDeSS10, §5.5, pp. 725–726]**: on `𝒟`,
`𝓕_{𝓗^+} ½(I+S) = c_m Q(−Γ) 𝓕_bes ½(I+S) = c_m Q(−Γ) ½(I+S) 𝓕_bes`, and the same for `𝓕_{𝓗^−}`. -/
theorem toSmoothC_evenCliffordFourierSeries_schwartzEvenPart (hme : Even m) (hm : 2 ≤ m)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    toSmoothC (evenCliffordFourierSeries m σ (schwartzEvenPart f)) =
        ((evenDimConstant m : ℝ) : ℂ) •
          smoothOddShift m (m / 2 - 1) 0 (fourierBesselC hm (schwartzEvenPart f)) ∧
      toSmoothC (evenCliffordFourierSeries m σ (schwartzEvenPart f)) =
        ((evenDimConstant m : ℝ) : ℂ) •
          smoothOddShift m (m / 2 - 1) 0 (smoothEvenPart m (fourierBesselC hm f)) := by
  have h := toSmoothC_evenCliffordFourierSeries hme hm hσ (schwartzEvenPart_mem hf)
  rw [evenCliffordFourierBessel_apply, (fourierBesselC_schwartzEvenPart hm f).1,
    (smoothOddPart_smoothEvenPart _).1, (smoothOddPart_smoothEvenPart _).2.1, map_zero,
    smul_zero, sub_zero] at h
  rw [(fourierBesselC_schwartzEvenPart hm f).1]
  exact ⟨h, h⟩

/-- **[BDeSS10, §5.5, pp. 725–726]**: on `𝒟`,
`𝓕_{𝓗^±} ½(I−S) = ∓c_m Q(−Γ+I) 𝓕_bes ½(I−S) = ∓c_m Q(−Γ+I) ½(I−S) 𝓕_bes`, `σ = ±1`. -/
theorem toSmoothC_evenCliffordFourierSeries_schwartzOddPart (hme : Even m) (hm : 2 ≤ m)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    toSmoothC (evenCliffordFourierSeries m σ (schwartzOddPart f)) =
        ((-σ * evenDimConstant m : ℝ) : ℂ) •
          smoothOddShift m (m / 2 - 1) 1 (fourierBesselC hm (schwartzOddPart f)) ∧
      toSmoothC (evenCliffordFourierSeries m σ (schwartzOddPart f)) =
        ((-σ * evenDimConstant m : ℝ) : ℂ) •
          smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f)) := by
  have h := toSmoothC_evenCliffordFourierSeries hme hm hσ (schwartzOddPart_mem hf)
  rw [evenCliffordFourierBessel_apply, (fourierBesselC_schwartzEvenPart hm f).2,
    (smoothOddPart_smoothEvenPart _).2.2.1, (smoothOddPart_smoothEvenPart _).2.2.2, map_zero,
    zero_sub, smul_neg, smul_smul] at h
  rw [(fourierBesselC_schwartzEvenPart hm f).2]
  have e : ((-σ * evenDimConstant m : ℝ) : ℂ) • smoothOddShift m (m / 2 - 1) 1
      (smoothOddPart m (fourierBesselC hm f)) =
      -((((evenDimConstant m : ℝ) : ℂ) * (σ : ℂ)) •
        smoothOddShift m (m / 2 - 1) 1 (smoothOddPart m (fourierBesselC hm f))) := by
    refine cliffordSmoothFun.ext fun ξ => ?_
    simp only [cliffordSmoothFun.smul_apply, cliffordSmoothFun.neg_apply]
    push_cast
    module
  rw [e]
  exact ⟨h, h⟩
end CliffordAnalysis
